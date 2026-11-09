/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <buffer.h>
#include <debug.h>
#include <dev_assign_ide.h>
#include <dev_assign_pdev.h>
#include <errno.h>
#include <granule.h>
#include <rmm_el3_ifc.h>
#include <spinlock.h>
#include <stddef.h>

/*
 * Queue entry lifecycle from reservation through EL3 polling to completion.
 * SUBMITTING and POLLING prevent reuse while the queue lock is released.
 */
enum ide_km_op_state {
	IDE_KM_OP_FREE,
	IDE_KM_OP_SUBMITTING,
	IDE_KM_OP_PENDING,
	IDE_KM_OP_POLLING,
	IDE_KM_OP_COMPLETED
};

/*
 * Structure to track one asynchronous IDE request and retain its result for
 * the owning PDEV.
 */
struct ide_km_op {
	unsigned long owner_id;
	unsigned long ecam_addr;
	unsigned long keyset_id;
	unsigned long handle;
	enum ide_km_op_state state;
	int result;
	bool orphan;
};

/*
 * Select pending requests for polling or completed responses for delivery.
 * Only the fields associated with the selected state are used.
 */
struct ide_km_op_filter {
	enum ide_km_op_state state;
	/* Used only when selecting PENDING entries. */
	unsigned long ecam_addr;
	unsigned long skip_nonce;
	bool same_ecam;
	/* Used only when selecting COMPLETED entries. */
	unsigned long exclude_owner;
};

static struct ide_km_op ide_km_ops[DEV_ASSIGN_IDE_OP_MAX];
static spinlock_t ide_km_ops_lock;
/* Keep nonce order consistent with submission order without waiting on EL3. */
static spinlock_t ide_km_submit_lock;
/*
 * Handle 0 indicates that the caller does not use the handle
 * to track an asynchronous IDE key management operation.
 * Also use the handle as the PDEV request nonce. Never wrap or reuse it.
 */
static unsigned long ide_km_next_handle = 1UL;

/* Find a live request by nonce. The caller holds ide_km_ops_lock. */
static struct ide_km_op *ide_km_op_find_locked(unsigned long nonce)
{
	for (unsigned int i = 0U; i < DEV_ASSIGN_IDE_OP_MAX; i++) {
		if ((ide_km_ops[i].state != IDE_KM_OP_FREE) &&
		    (ide_km_ops[i].handle == nonce)) {
			return &ide_km_ops[i];
		}
	}
	return NULL;
}

/*
 * Reserve request and response storage before submitting to EL3. The caller
 * holds the lock of the PDEV at pdev_addr containing ctx and the submission
 * lock. Return OK on reservation, BUSY for a full queue or orphan keyset
 * conflict, or OP_CONFLICT for owned work. Panic on nonce exhaustion.
 */
static int ide_km_op_alloc(struct dev_assign_ide_ctx *ctx,
			   unsigned long pdev_addr,
			   unsigned long ecam_addr,
			   unsigned long keyset_id,
			   struct ide_km_op **op)
{
	int rc = E_RMM_BUSY;

	assert((ctx != NULL) && (op != NULL));
	*op = NULL;

	/*
	 * Defensive check: the normal flow will yield the app and resume.
	 * So a nonzero nonce is not expected here.
	 */
	if (ctx->nonce != 0UL) {
		return E_RMM_OP_CONFLICT;
	}

	spinlock_acquire(&ide_km_ops_lock);
	/* Nonce reuse could make a stale completion match a new request. */
	if (ide_km_next_handle == 0UL) {
		ERROR("IDE-KM request nonce space exhausted\n");
		panic();
	}

	/* Allow only one outstanding request per ECAM/keyset pair. */
	for (unsigned int i = 0U; i < DEV_ASSIGN_IDE_OP_MAX; i++) {
		struct ide_km_op *candidate = &ide_km_ops[i];

		if ((candidate->state != IDE_KM_OP_FREE) &&
		    (candidate->ecam_addr == ecam_addr) &&
		    (candidate->keyset_id == keyset_id)) {
			rc = candidate->orphan ?
				E_RMM_BUSY : E_RMM_OP_CONFLICT;
			goto out;
		}
	}

	/* Reserve a free entry and link it to the PDEV context with a unique nonce. */
	for (unsigned int i = 0U; i < DEV_ASSIGN_IDE_OP_MAX; i++) {
		if (ide_km_ops[i].state == IDE_KM_OP_FREE) {
			*op = &ide_km_ops[i];
			(*op)->state = IDE_KM_OP_SUBMITTING;
			(*op)->owner_id = pdev_addr;
			(*op)->ecam_addr = ecam_addr;
			(*op)->keyset_id = keyset_id;
			(*op)->handle = ide_km_next_handle++;
			(*op)->orphan = false;
			ctx->nonce = (*op)->handle;
			ctx->ecam_addr = ecam_addr;
			ctx->keyset_id = keyset_id;
			ctx->completed = false;
			rc = E_RMM_OK;
			break;
		}
	}
out:
	spinlock_release(&ide_km_ops_lock);
	return rc;
}

/*
 * Retain accepted asynchronous work only on E_RMM_IN_PROGRESS. Other submission
 * outcomes release both the queue entry and PDEV request slot. The caller holds
 * the PDEV lock.
 */
static void ide_km_op_submit_done(struct ide_km_op *op,
				  struct dev_assign_ide_ctx *ctx, int rc)
{
	spinlock_acquire(&ide_km_ops_lock);
	assert(op->state == IDE_KM_OP_SUBMITTING);
	op->state = (rc == E_RMM_IN_PROGRESS) ? IDE_KM_OP_PENDING : IDE_KM_OP_FREE;
	if (rc != E_RMM_IN_PROGRESS) {
		ctx->nonce = 0UL;
	}
	spinlock_release(&ide_km_ops_lock);
}

/* BUSY and INCOMPLETE retain accepted work; all other poll results terminate it. */
static bool ide_km_poll_is_terminal(int rc)
{
	return (rc != E_RMM_IN_PROGRESS) && (rc != E_RMM_BUSY);
}

/*
 * Poll an entry already reserved as POLLING under the queue lock. No queue
 * lock is held across EL3. Abort may mark the entry orphaned, but cannot reuse
 * the entry until this call returns. Cache a terminal status in the entry,
 * or discard it for an orphan. Return the firmware status as an RMM errno.
 */
static int ide_km_op_poll(struct ide_km_op *op)
{
	unsigned long returned_handle = 0UL;
	int rc;

	rc = rmm_el3_ifc_ide_poll(op->ecam_addr, op->keyset_id, &returned_handle);
	if ((rc == E_RMM_OK) && (returned_handle != op->handle)) {
		ERROR("EL3 returned an unexpected IDE-KM handle\n");
		rc = E_RMM_FAULT;
	}
	spinlock_acquire(&ide_km_ops_lock);
	assert(op->state == IDE_KM_OP_POLLING);
	if (ide_km_poll_is_terminal(rc)) {
		op->result = rc;
		op->state = op->orphan ? IDE_KM_OP_FREE : IDE_KM_OP_COMPLETED;
	} else {
		op->state = IDE_KM_OP_PENDING;
	}
	spinlock_release(&ide_km_ops_lock);
	return rc;
}

/*
 * Find the oldest matching PENDING or COMPLETED entry after `after_nonce`,
 * or return NULL if none exists. The caller holds ide_km_ops_lock through
 * selection and the subsequent reservation or snapshot return.
 */
static struct ide_km_op *ide_km_next_locked(unsigned long after_nonce,
					 const struct ide_km_op_filter *filter)
{
	struct ide_km_op *op = NULL;

	assert((filter->state == IDE_KM_OP_PENDING) ||
	       (filter->state == IDE_KM_OP_COMPLETED));

	for (unsigned int i = 0U; i < DEV_ASSIGN_IDE_OP_MAX; i++) {
		struct ide_km_op *candidate = &ide_km_ops[i];

		/*
		 * The handle is the request nonce. Skip non-matching states and
		 * nonces <= `after_nonce`. Once op is set, skip nonces >=
		 * `op->handle`, ie, select the oldest eligible request first (FIFO).
		 * Newer entries remain available for later scans.
		 */
		if ((candidate->state != filter->state) ||
		    (candidate->handle <= after_nonce) ||
		    ((op != NULL) && (candidate->handle >= op->handle))) {
			continue;
		}
		if (filter->state == IDE_KM_OP_PENDING) {
			if ((candidate->handle == filter->skip_nonce) ||
			    ((candidate->ecam_addr == filter->ecam_addr) !=
			     filter->same_ecam)) {
				continue;
			}
		} else if (candidate->owner_id == filter->exclude_owner) {
			continue;
		}
		op = candidate;
	}
	return op;
}

/*
 * Claim the oldest pending request after after_nonce in the selected ECAM
 * class, or return NULL if none exists. Skip a request already directly polled
 * by this caller. The queue lock protects selection and the POLLING reservation;
 * no PDEV is accessed.
 */
static struct ide_km_op *ide_km_next_pending(unsigned long ecam_addr,
					     bool same_ecam,
					     unsigned long after_nonce,
					     unsigned long skip_nonce)
{
	const struct ide_km_op_filter filter = {
		.state = IDE_KM_OP_PENDING,
		.ecam_addr = ecam_addr,
		.skip_nonce = skip_nonce,
		.same_ecam = same_ecam
	};
	struct ide_km_op *op;

	spinlock_acquire(&ide_km_ops_lock);
	op = ide_km_next_locked(after_nonce, &filter);
	if (op != NULL) {
		op->state = IDE_KM_OP_POLLING;
	}
	spinlock_release(&ide_km_ops_lock);
	return op;
}

/*
 * Run at most one collection pass per communication, sharing its three-poll
 * budget with direct owner polling. Prefer the caller's ECAM, then other
 * ECAMs, in submission order. Give the last query to another ECAM if local
 * queries have not completed: an older remote response may block a shared EL3
 * FIFO. Stop after one terminal response. The caller holds its PDEV context
 * lock; collection acquires no PDEV locks.
 */
static void ide_km_collect(struct dev_assign_ide_ctx *ctx,
			   unsigned long ecam_addr, unsigned long skip_nonce)
{
	unsigned long after_nonce = 0UL;
	bool same_ecam = true;

	if (ctx->collected) {
		return;
	}
	ctx->collected = true;
	while (ctx->polls_remaining != 0U) {
		struct ide_km_op *op = NULL;
		int rc;

		/* Leave a path to a shared FIFO's head even if local work fills the budget. */
		if (same_ecam && (ctx->polls_remaining == 1U)) {
			op = ide_km_next_pending(ecam_addr, false, 0UL, skip_nonce);
		}
		if (op == NULL) {
			op = ide_km_next_pending(ecam_addr, same_ecam, after_nonce, skip_nonce);
		}
		if (op == NULL) {
			if (!same_ecam) {
				break;
			}
			same_ecam = false;
			after_nonce = 0UL;
			continue;
		}
		after_nonce = op->handle;
		ctx->polls_remaining--;
		rc = ide_km_op_poll(op);
		if (ide_km_poll_is_terminal(rc)) {
			break;
		}
	}
}

/*
 * Submit an IDE command through the EL3 abstraction:
 * 1. For legacy firmware, submit synchronously and return its status.
 * 2. For FIRME, try to take the submission lock and reserve a queue entry.
 *    Submit to EL3 only if reservation succeeds. On IN_PROGRESS, mark the entry
 *    PENDING to track the accepted command until its completion is collected;
 *    otherwise release the entry. Release the submission lock before collection.
 *    Lock contention is treated as BUSY.
 * 3. On IN_PROGRESS, collect responses within the remaining budget and return.
 *    The command was accepted and must not be resubmitted.
 * 4. On BUSY, use the communication's single retry if still available:
 *    collect responses, then repeat step 2. Otherwise return BUSY.
 * 5. Return any other result immediately.
 *
 * The PDEV at pdev_addr contains ctx; the caller holds its lock. Collection
 * and retry budgets are shared across app services in this communication.
 */
static int ide_km_submit(struct dev_assign_ide_ctx *ctx, unsigned long pdev_addr,
			 unsigned long ecam_addr,
			 const struct rmm_el3_ide_keyset *keyset,
			 enum rmm_el3_ide_command command,
			 const struct el3_ifc_rp_ide_key *key,
			 const struct el3_ifc_rp_ide_iv *iv)
{
	unsigned long keyset_id;

	if (!rmm_el3_ifc_ide_firme_supported()) {
		return rmm_el3_ifc_ide_submit(ecam_addr, keyset, command, key, iv, 0UL);
	}

	keyset_id = rmm_el3_ifc_ide_keyset_id(keyset);
	while (true) {
		struct ide_km_op *op;
		int rc = E_RMM_BUSY;

		if (spinlock_try_acquire(&ide_km_submit_lock)) {
			rc = ide_km_op_alloc(ctx, pdev_addr, ecam_addr, keyset_id, &op);
			if (rc == E_RMM_OK) {
				rc = rmm_el3_ifc_ide_submit(ecam_addr, keyset,
						command, key, iv, op->handle);
				ide_km_op_submit_done(op, ctx, rc);
			}
			spinlock_release(&ide_km_submit_lock);
		}
		if (rc == E_RMM_IN_PROGRESS) {
			ide_km_collect(ctx, ecam_addr, 0UL);
		}
		if ((rc != E_RMM_BUSY) || ctx->retried) {
			return rc;
		}
		ctx->retried = true;

		/* Only BUSY reaches here; collect before retrying the submission. */
		ide_km_collect(ctx, ecam_addr, 0UL);
	}
}

/* Submit PROGRAM for the locked PDEV at pdev_addr containing ctx; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			    unsigned long kslot, unsigned long kdir,
			    unsigned long ide_sub_sid,
			    unsigned long ide_sid,
			    struct el3_ifc_rp_ide_key *key,
			    struct el3_ifc_rp_ide_iv *iv,
			    struct dev_assign_ide_ctx *ctx,
			    unsigned long pdev_addr)
{
	struct rmm_el3_ide_keyset keyset = {
		.rp_id = rp_id,
		.kslot = kslot,
		.kdir = kdir,
		.ide_sub_sid = ide_sub_sid,
		.ide_sid = ide_sid
	};

	return ide_km_submit(ctx, pdev_addr, ecam_addr, &keyset,
			     RMM_EL3_IDE_KEY_PROG, key, iv);
}

/* Activate a keyset for the locked PDEV at pdev_addr containing ctx; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_set_go(unsigned long ecam_addr, unsigned long rp_id,
			      unsigned long kslot, unsigned long kdir,
			      unsigned long ide_sub_sid,
			      unsigned long ide_sid, struct dev_assign_ide_ctx *ctx,
			      unsigned long pdev_addr)
{
	struct rmm_el3_ide_keyset keyset = {
		.rp_id = rp_id,
		.kslot = kslot,
		.kdir = kdir,
		.ide_sub_sid = ide_sub_sid,
		.ide_sid = ide_sid
	};

	return ide_km_submit(ctx, pdev_addr, ecam_addr, &keyset,
			     RMM_EL3_IDE_KEY_SET_GO, NULL, NULL);
}

/* Stop a keyset for the locked PDEV at pdev_addr containing ctx; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_set_stop(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid, struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr)
{
	struct rmm_el3_ide_keyset keyset = {
		.rp_id = rp_id,
		.kslot = kslot,
		.kdir = kdir,
		.ide_sub_sid = ide_sub_sid,
		.ide_sid = ide_sid
	};

	return ide_km_submit(ctx, pdev_addr, ecam_addr, &keyset,
			     RMM_EL3_IDE_KEY_SET_STOP, NULL, NULL);
}

/* Reset communication-local work budgets under the PDEV lock. */
/* cppcheck-suppress misra-c2012-8.7 */
void dev_assign_ide_km_begin(struct dev_assign_ide_ctx *ctx)
{
	ctx->polls_remaining = DEV_ASSIGN_IDE_POLL_MAX;
	ctx->collected = false;
	ctx->retried = false;
}

/*
 * Return the oldest collected response after after_nonce, excluding the
 * current PDEV. Selection and snapshot copying share the queue lock; no owner
 * lock is taken. Return false if none is available; otherwise the drain must
 * revalidate this snapshot under the owner lock.
 */
/* cppcheck-suppress misra-c2012-8.7 */
bool dev_assign_ide_km_next_completed(unsigned long after_nonce,
				      unsigned long exclude_owner,
				      struct dev_assign_ide_request *request)
{
	const struct ide_km_op_filter filter = {
		.state = IDE_KM_OP_COMPLETED,
		.exclude_owner = exclude_owner
	};
	struct ide_km_op *op;

	assert(request != NULL);
	spinlock_acquire(&ide_km_ops_lock);
	op = ide_km_next_locked(after_nonce, &filter);
	if (op != NULL) {
		request->owner_id = op->owner_id;
		request->nonce = op->handle;
	}
	spinlock_release(&ide_km_ops_lock);
	return op != NULL;
}

/*
 * Copy a collected result into ctx in the locked PDEV at pdev_addr and free
 * the queue entry. The caller must supply request->owner_id as pdev_addr;
 * assert this precondition.
 * Return false for a stale snapshot, an already delivered result, or an entry
 * still pending/polling. The nonce prevents delivery after PDEV or entry reuse.
 * Assert that a completed entry found by the current nonce has the same owner,
 * ECAM and keyset while the PDEV and queue locks protect their identity.
 */
bool dev_assign_ide_km_deliver(const struct dev_assign_ide_request *request,
			       struct dev_assign_ide_ctx *ctx,
			       unsigned long pdev_addr)
{
	struct ide_km_op *op;
	bool delivered = false;

	/* The PDEV address is only used by assertions. */
	(void)pdev_addr;
	assert(pdev_addr == request->owner_id);

	/*
	 * A drain snapshots the request before locking the PDEV. In that gap,
	 * another CPU may abort or consume it, then submit a replacement request.
	 */
	if ((ctx->nonce != request->nonce) || ctx->completed) {
		return false;
	}

	spinlock_acquire(&ide_km_ops_lock);
	/* Locate the operation corresponding to the request nonce. */
	op = ide_km_op_find_locked(request->nonce);

	/* A direct owner poll may reach this helper before the operation completes. */
	if ((op != NULL) && (op->state == IDE_KM_OP_COMPLETED)) {
		assert(op->owner_id == pdev_addr);
		assert(op->ecam_addr == ctx->ecam_addr);
		assert(op->keyset_id == ctx->keyset_id);

		ctx->result = op->result;
		ctx->completed = true;
		/* Mark the queue entry as free */
		op->state = IDE_KM_OP_FREE;
		delivered = true;
	}
	spinlock_release(&ide_km_ops_lock);

	return delivered;
}

/*
 * Poll the current PDEV's outstanding IDE request:
 * 1. Use a result already cached in the PDEV context or its completed queue entry.
 * 2. Otherwise, if the entry is pending and budget remains, mark it POLLING
 *    under the queue lock, then poll EL3 after releasing the lock.
 * 3. If still incomplete, busy or being polled elsewhere, collect other requests,
 *    excluding the current request.
 * 4. Recheck the current request's queue entry for a result, including one
 *    collected by another CPU.
 *
 * Return a terminal result once, BUSY if the firmware poll was busy, or IN_PROGRESS
 * while still pending, being polled elsewhere or out of budget. The caller holds
 * the lock of the PDEV at pdev_addr containing ctx and supplies the original
 * keyset parameters.
 */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_set_poll(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid,
				struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr)
{
	struct rmm_el3_ide_keyset keyset = {
		.rp_id = rp_id,
		.kslot = kslot,
		.kdir = kdir,
		.ide_sub_sid = ide_sub_sid,
		.ide_sid = ide_sid
	};
	unsigned long keyset_id;
	struct dev_assign_ide_request request;
	int rc = E_RMM_IN_PROGRESS;
	bool delivered;

	assert(ctx != NULL);

	/* Only FIRME supports poll() */
	if (!rmm_el3_ifc_ide_firme_supported()) {
		return E_RMM_NOTSUP;
	}

	keyset_id = rmm_el3_ifc_ide_keyset_id(&keyset);

	/* EL0 supplies the poll parameters; reject absent or mismatched requests. */
	if ((ctx->nonce == 0UL) || (ctx->ecam_addr != ecam_addr) ||
	    (ctx->keyset_id != keyset_id)) {
		return E_RMM_INVAL;
	}

	request.owner_id = pdev_addr;
	request.nonce = ctx->nonce;

	/* The context flag covers both a new delivery and an earlier drain. */
	(void)dev_assign_ide_km_deliver(&request, ctx, pdev_addr);
	if (!ctx->completed) {
		struct ide_km_op *op;

		spinlock_acquire(&ide_km_ops_lock);
		op = ide_km_op_find_locked(ctx->nonce);
		if ((op != NULL) && (op->state == IDE_KM_OP_PENDING) &&
		    (ctx->polls_remaining != 0U)) {
			op->state = IDE_KM_OP_POLLING;
			ctx->polls_remaining--;
		} else {
			op = NULL;
		}
		spinlock_release(&ide_km_ops_lock);

		/* Poll the current PDEV's outstanding request */
		if (op != NULL) {
			rc = ide_km_op_poll(op);
		}

		/* Collect other responses within the remaining shared poll budget. */
		if (!ide_km_poll_is_terminal(rc)) {
			ide_km_collect(ctx, ecam_addr, ctx->nonce);
		}

		/* Another collector may have completed our reserved request. */
		delivered = dev_assign_ide_km_deliver(&request, ctx, pdev_addr);
		if (!delivered) {
			return rc;
		}
	}
	rc = ctx->result;
	ctx->nonce = 0UL;
	ctx->completed = false;
	return rc;
}

/*
 * Detach accepted work after the app unwinds. The caller holds the lock of
 * the PDEV at pdev_addr containing ctx. Completed entries can be freed
 * immediately. An in-flight poll keeps its reservation and discards its
 * result on return; pending work remains eligible to collect.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void dev_assign_ide_km_orphan_owner(struct dev_assign_ide_ctx *ctx,
				    unsigned long pdev_addr)
{
	struct ide_km_op *op;

	assert(ctx != NULL);
	spinlock_acquire(&ide_km_ops_lock);
	op = ide_km_op_find_locked(ctx->nonce);
	if ((op != NULL) && (op->owner_id == pdev_addr)) {
		/*
		 * The entry may be PENDING, POLLING on another CPU, or COMPLETED
		 * awaiting delivery.
		 */
		assert(op->state != IDE_KM_OP_SUBMITTING);

		op->orphan = true;
		if (op->state == IDE_KM_OP_COMPLETED) {
			op->state = IDE_KM_OP_FREE;
		}
	}
	ctx->nonce = 0UL;
	ctx->completed = false;
	spinlock_release(&ide_km_ops_lock);
}

/*
 * Deliver at most one cached result to a PDEV other than current_owner.
 * The caller holds no granule locks or slot mappings. Scan completed entries
 * in nonce order, skipping locked or unavailable destinations. Selection never
 * holds the queue lock while acquiring a PDEV lock. Revalidate the nonce under
 * both locks before copying; abort, owner consumption and other drains may
 * have changed the entry since the snapshot. No firmware calls are made here.
 */
void dev_assign_ide_km_drain(unsigned long current_owner)
{
	unsigned long after_nonce = 0UL;

	for (unsigned int i = 0U; i < DEV_ASSIGN_IDE_OP_MAX; i++) {
		struct dev_assign_ide_request request;
		struct granule *g_pdev;
		struct pdev *pd;
		bool delivered;
		unsigned long rc;

		if (!dev_assign_ide_km_next_completed(after_nonce,
						      current_owner, &request)) {
			break;
		}
		after_nonce = request.nonce;
		rc = tr_find_trylock_granule(request.owner_id, GRANULE_STATE_PDEV, &g_pdev);
		if (rc != RMI_SUCCESS) {
			continue;
		}
		pd = buffer_granule_map(g_pdev, SLOT_PDEV);
		if (pd == NULL) {
			granule_unlock(g_pdev);
			continue;
		}
		delivered = dev_assign_ide_km_deliver(&request, &pd->ide_km,
						    tr_granule_addr(pd->g_pdev));
		buffer_unmap(pd);
		granule_unlock(g_pdev);
		if (delivered) {
			break;
		}
	}
}
