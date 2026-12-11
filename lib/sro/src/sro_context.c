/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <atomics.h>
#include <cpuid.h>
#include <memory.h>
#include <smc-rmi.h>
#include <spinlock.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <sro_private.h>
#include <stdint.h>
#include <string.h>

/* Per-CPU references to the context claimed for the current RMI call. */
struct sro_cpu_ctx_ref {
	/* NULL if no SRO context is assigned to the CPU. */
	struct sro_protocol *protocol;
	/*
	 * Exactly one owner pointer below is non-NULL while a context is attached;
	 * all are NULL when detached.
	 */
	struct sro_context *ctx;
	struct sro_aux_object *aux_object;
	struct sro_smmu_object *smmu_object;
	/* Global pool index when ctx is non-NULL. */
	unsigned int op_handler;
};

/*
 * Global pool for SROs that do not store their context in an owning object.
 * sro_ctx_init() binds it to runtime-supplied storage, preserved across
 * firmware activation so unfinished operations can resume.
 */
static struct sro_ctx_pool *pool;
/*
 * Persistent count of unfinished Object-bound SROs. sro_ctx_is_idle() checks
 * this count to block RMM deactivation until these operations finish.
 */
static unsigned long *object_context_count;

/*
 * Per-CPU references to the pool context or Object-bound owner claimed for
 * the current RMI call. Detached on yield or completion; saved operation
 * state remains in the pool or owner between calls.
 */
static struct sro_cpu_ctx_ref cpu_sro_ctx[MAX_CPUS];

/* Spinlock protecting access to the global SRO context pool. */
static spinlock_t sro_spinlock;

/*
 * Check for unfinished operations, including sealed contexts between RMI calls.
 * The global pool lock protects the pool scan; the Object-bound count is read
 * atomically. The caller must exclude RMI entry to keep the idle state stable
 * afterwards.
 */
bool sro_ctx_is_idle(void)
{
	bool idle = true;

	assert((pool != NULL) && pool->init);
	assert(object_context_count != NULL);
	spinlock_acquire(&sro_spinlock);
	/* Pair with the release decrement after Object-bound SRO cleanup. */
	idle = SCA_READ64_ACQUIRE(object_context_count) == 0UL;
	for (unsigned long i = 0UL; i < pool->ctx_count; i++) {
		if (pool->ctxs[i].protocol.state != SRO_STATE_FREE) {
			idle = false;
			break;
		}
	}
	spinlock_release(&sro_spinlock);

	return idle;
}

static inline void sro_ctx_zero(unsigned int cpuid)
{
	struct sro_context *ctx = cpu_sro_ctx[cpuid].ctx;

	assert(cpuid < MAX_CPUS);
	assert(ctx != NULL);

	(void)memset((void *)ctx, 0, sizeof(struct sro_context));
}

/* The caller holds sro_spinlock and has selected a FREE context. */
static void sro_ctx_assign(unsigned int cpuid, unsigned long index,
			   unsigned long command, unsigned long xfer, bool can_cancel,
			   bool is_contig, unsigned long expected_fid)
{
	struct sro_context *ctx = &pool->ctxs[index];

	cpu_sro_ctx[cpuid].ctx = ctx;
	cpu_sro_ctx[cpuid].protocol = &ctx->protocol;
	cpu_sro_ctx[cpuid].op_handler = (unsigned int)index;
	sro_ctx_zero(cpuid);
	ctx->protocol.state = SRO_STATE_RESERVED;
	ctx->protocol.init_command = command;
	ctx->protocol.can_cancel = can_cancel;
	ctx->protocol.is_contig = is_contig;
	ctx->protocol.transfer_req = xfer;
	ctx->protocol.expected_fid = expected_fid;
	ctx->protocol.reclaim_res = SRO_INVALID_RESULT;
}

/* Bind the persistent SRO pool. Initialize its slots only on first boot. */
void sro_ctx_init(uintptr_t va, size_t sz, unsigned long *object_count)
{
	assert(pool == NULL);
	assert(object_context_count == NULL);
	assert(va != 0UL);
	assert(sz != (size_t)0);
	assert(object_count != NULL);

	(void)sz;

	pool = (struct sro_ctx_pool *)va;
	/* Rebind the persistent count without resetting unfinished operations. */
	object_context_count = object_count;

	if (pool->init) {
		return;
	}

	pool->ctx_count = MAX_CPUS * SRO_CTX_PER_CPU;

	/* The sro_context array follows the pool header in memory */
	pool->ctxs = (struct sro_context *)(va + sizeof(*pool));

	assert((uintptr_t)(&pool->ctxs[pool->ctx_count]) <= (va + sz));

	/* Initialize all context states to free */
	for (unsigned long i = 0UL; i < pool->ctx_count; i++) {
		pool->ctxs[i].protocol.state = SRO_STATE_FREE;
	}

	pool->init = true;
}

void sro_ctx_reset(void)
{
	/* Clear per-CPU context references */
	(void)memset(cpu_sro_ctx, 0, sizeof(cpu_sro_ctx));

	/* Preserve backing data for tests that simulate firmware activation. */
	pool = NULL;
	object_context_count = NULL;
}

/*
 * Assign a free slot to the current CPU under the pool lock. If the pool
 * is full, return BLOCKED when all slots are sealed and BUSY otherwise.
 */
unsigned long sro_ctx_reserve(unsigned long command, unsigned long xfer,
			      bool can_cancel, bool is_contig,
			      unsigned long expected_fid)
{
	unsigned long sealed = 0UL;
	unsigned int cpuid = my_cpuid();
	unsigned long ret = RMI_BUSY;

	assert((pool != NULL) && pool->init);
	assert(cpu_sro_ctx[cpuid].protocol == NULL);

	spinlock_acquire(&sro_spinlock);
	for (unsigned long i = 0UL; i < pool->ctx_count; i++) {
		if (pool->ctxs[i].protocol.state == SRO_STATE_FREE) {
			sro_ctx_assign(cpuid, i, command, xfer, can_cancel, is_contig,
				       expected_fid);
			ret = RMI_SUCCESS;
			break;
		}
		if (pool->ctxs[i].protocol.state == SRO_STATE_SEALED) {
			sealed++;
		}
	}

	if (sealed == pool->ctx_count) {
		ret = RMI_BLOCKED;
	}
	spinlock_release(&sro_spinlock);
	return ret;
}

/* Return true if the current CPU has an AUX owner's SRO context attached. */
bool sro_ctx_is_aux(void)
{
	return my_sro_aux_object() != NULL;
}

/* Return the AUX owner's SRO context attached to the current CPU, if any. */
struct sro_aux_object *my_sro_aux_object(void)
{
	return cpu_sro_ctx[my_cpuid()].aux_object;
}

/* Begin an Object-bound operation without allocating a global pool entry. */
static void sro_ctx_begin_object(struct sro_protocol *protocol, unsigned long command)
{
	unsigned int cpuid = my_cpuid();

	assert(object_context_count != NULL);
	assert(cpu_sro_ctx[cpuid].protocol == NULL);

	/* Clear the Object-bound SRO protocol record for the new command. */
	(void)memset(protocol, 0, sizeof(*protocol));
	protocol->state = SRO_STATE_RESERVED;
	protocol->init_command = command;
	protocol->reclaim_res = SRO_INVALID_RESULT;
	cpu_sro_ctx[cpuid].protocol = protocol;

	/* Persist only the quiescence count, including across firmware activation. */
	atomic_add_64(object_context_count, 1UL);
}

/*
 * Initialize an AUX owner's SRO context and attach it to the current CPU.
 */
void sro_ctx_begin_aux(struct granule *g_object, struct sro_aux_object *object,
		       unsigned long command)
{
	assert(cpu_sro_ctx[my_cpuid()].protocol == NULL);

	object->g_object = g_object;
	object->phase = SRO_AUX_DONATE;
	sro_ctx_begin_object(&object->protocol, command);
	cpu_sro_ctx[my_cpuid()].aux_object = object;
}

/* Initialize an SMMU object's SRO context and attach it to the current CPU. */
void sro_ctx_begin_smmu(struct sro_smmu_object *object, unsigned long command)
{
	sro_ctx_begin_object(&object->protocol, command);
	cpu_sro_ctx[my_cpuid()].smmu_object = object;
}

/* Load an SMMU object's SRO context and attach it to the current CPU. */
void sro_ctx_load_smmu(struct sro_smmu_object *object)
{
	unsigned int cpuid = my_cpuid();

	assert(cpu_sro_ctx[cpuid].protocol == NULL);
	assert(object->protocol.state == SRO_STATE_RESERVED);
	cpu_sro_ctx[cpuid].protocol = &object->protocol;
	cpu_sro_ctx[cpuid].smmu_object = object;
}

/* Return the SMMU object currently attached to the CPU's SRO context. */
struct sro_smmu_object *sro_ctx_smmu_object(void)
{
	return cpu_sro_ctx[my_cpuid()].smmu_object;
}

/*
 * Load an AUX owner's SRO context and attach it to the current CPU.
 * The CPU must have no SRO context attached. The caller holds the owner lock
 * and keeps the object mapped until the CPU is detached.
 *
 * Args:
 *  object - mapped common AUX header in the owner.
 */
void sro_ctx_load_aux(struct sro_aux_object *object)
{
	unsigned int cpuid = my_cpuid();

	assert(cpu_sro_ctx[cpuid].protocol == NULL);
	assert(object->protocol.state == SRO_STATE_RESERVED);

	cpu_sro_ctx[cpuid].aux_object = object;
	cpu_sro_ctx[cpuid].protocol = &object->protocol;
}

/*
 * Detach the current CPU from its SRO context, clearing all attached objects.
 * The CPU must have no active SRO operation.
 */
void sro_ctx_detach_object(void)
{
	unsigned int cpuid = my_cpuid();

	assert(cpu_sro_ctx[cpuid].protocol != NULL);
	assert(cpu_sro_ctx[cpuid].ctx == NULL);

	cpu_sro_ctx[cpuid].protocol = NULL;
	cpu_sro_ctx[cpuid].aux_object = NULL;
	cpu_sro_ctx[cpuid].smmu_object = NULL;
}

/*
 * Seal the current CPU's pool context and return its handle.
 */
unsigned int sro_ctx_seal(void)
{
	unsigned int cpuid = my_cpuid();
	struct sro_cpu_ctx_ref *current_cpu_ctx = &cpu_sro_ctx[cpuid];
	struct sro_context *ctx = current_cpu_ctx->ctx;

	assert((pool != NULL) && pool->init);
	assert(ctx != NULL);
	assert(!sro_ctx_is_aux());

	spinlock_acquire(&sro_spinlock);
	assert(ctx->protocol.state == SRO_STATE_RESERVED);

	ctx->protocol.state = SRO_STATE_SEALED;
	spinlock_release(&sro_spinlock);

	current_cpu_ctx->ctx = NULL;
	current_cpu_ctx->protocol = NULL;

	return current_cpu_ctx->op_handler;
}

/*
 * Finds the SRO context that matches the input identifier, transition it
 * from SRO_STATE_SEALED to SRO_STATE_RESERVED and assign it to the
 * current CPU.
 */
bool sro_ctx_find(unsigned long op_handle)
{
	bool ret;
	unsigned int cpuid = my_cpuid();
	struct sro_cpu_ctx_ref *current_cpu_ctx = &cpu_sro_ctx[cpuid];

	assert((pool != NULL) && pool->init);
	assert(current_cpu_ctx->protocol == NULL);

	spinlock_acquire(&sro_spinlock);

	if (op_handle >= pool->ctx_count) {
		ret = false;
		goto out;

	}

	if (pool->ctxs[op_handle].protocol.state != SRO_STATE_SEALED) {
		ret = false;
		goto out;
	}

	pool->ctxs[op_handle].protocol.state = SRO_STATE_RESERVED;
	current_cpu_ctx->ctx = &pool->ctxs[op_handle];
	current_cpu_ctx->protocol = &pool->ctxs[op_handle].protocol;
	current_cpu_ctx->op_handler = (unsigned int)op_handle;
	ret = true;
out:
	spinlock_release(&sro_spinlock);
	return ret;
}

/*
 * Returns pointer to the CPU's command context.
 */
struct sro_context *my_sro_ctx(void)
{
	unsigned int cpuid = my_cpuid();

	assert(cpu_sro_ctx[cpuid].ctx != NULL);
	return cpu_sro_ctx[cpuid].ctx;
}

/* Return the SRO protocol associated with the current CPU's context. */
struct sro_protocol *my_sro_protocol(void)
{
	struct sro_protocol *protocol = cpu_sro_ctx[my_cpuid()].protocol;

	assert(protocol != NULL);
	return protocol;
}

/* Return the address list associated with the current CPU's context. */
struct addr_list *sro_ctx_addr_list(void)
{
	struct sro_smmu_object *object = sro_ctx_smmu_object();
	struct sro_context *ctx;

	if (sro_ctx_is_aux()) {
		struct sro_aux_object *aux = my_sro_aux_object();

		aux->addr_list.range_desc = aux->range_desc;
		return &aux->addr_list;
	}
	if (object != NULL) {
		object->addr_list.range_desc = object->range_desc;
		return &object->addr_list;
	}
	ctx = my_sro_ctx();
	ctx->addr_list.range_desc = ctx->range_desc;
	return &ctx->addr_list;
}

/* Return the SMMU context associated with the current CPU's context. */
struct sro_smmu_ctx *sro_ctx_smmu(void)
{
	struct sro_smmu_object *object = sro_ctx_smmu_object();

	assert(object != NULL);
	return &object->ctx;
}

/* Return the handle of the current CPU's SRO context. */
unsigned int sro_ctx_my_handle(void)
{
	unsigned int cpuid = my_cpuid();

	assert((pool != NULL) && pool->init);
	assert(cpu_sro_ctx[cpuid].ctx != NULL);
	assert(!sro_ctx_is_aux());
	return cpu_sro_ctx[cpuid].op_handler;
}

/*
 * Release the current CPU's command context. For a pool context, publish
 * the free slot under the pool lock.
 */
void sro_ctx_release(void)
{
	unsigned int cpuid = my_cpuid();
	struct sro_cpu_ctx_ref *current_cpu_ctx = &cpu_sro_ctx[cpuid];
	bool object_bound = current_cpu_ctx->ctx == NULL;

	assert(current_cpu_ctx->protocol != NULL);

	/* Determine if the current CPU's context is bound to an object. */
	if (object_bound) {
		assert(object_context_count != NULL);
		if (sro_ctx_is_aux()) {
			/* The runtime has completed the Object-bound owner's lifetime. */
			assert(my_sro_aux_object()->g_object == NULL);
		} else {
			assert(current_cpu_ctx->smmu_object != NULL);
			assert(current_cpu_ctx->smmu_object->binding.handle_plus_one == 0UL);
		}
	} else {
		assert((pool != NULL) && pool->init);
		spinlock_acquire(&sro_spinlock);
		assert(current_cpu_ctx->protocol->state == SRO_STATE_RESERVED);
	}

	/* Release the current CPU's context and update the protocol state. */
	current_cpu_ctx->protocol->state = SRO_STATE_FREE;
	current_cpu_ctx->aux_object = NULL;
	current_cpu_ctx->smmu_object = NULL;
	current_cpu_ctx->ctx = NULL;
	current_cpu_ctx->protocol = NULL;

	if (object_bound) {
		/* Publish completed cleanup before the idle check can observe zero. */
		uint64_t old_count = atomic_load_add_release_64(object_context_count,
							      UINT64_MAX);

		assert(old_count != 0UL);
		(void)old_count;
	} else {
		spinlock_release(&sro_spinlock);
	}
}
