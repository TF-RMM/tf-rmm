/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 */

#include <assert.h>
#include <feature.h>
#include <granule.h>
#include <psmmu.h>
#include <smmuv3_psmmu.h>
#include <sro.h>
#include <sro_context.h>
#include <sro_smmu.h>
#include <status.h>

COMPILER_ASSERT(SRO_SMMU_RANGES == (unsigned int)PSMMU_MEM_RANGE_NUM);

/* List of handlers that can be invoked from here */
static const sro_handle_cb sro_smmu_callbacks[SRO_SMMU_NUM_STATES] = {
	[SRO_ACTIVATE_START] = psmmu_activate_start,
	[SRO_ACTIVATE_FINISH] = psmmu_activate_finish,
	[SRO_DEACTIVATE_START] = psmmu_deactivate_start,
	[SRO_DEACTIVATE_FINISH] = psmmu_deactivate_finish,
	[SRO_CREATE_L2_START] = psmmu_create_l2_start,
	[SRO_CREATE_L2_FINISH] = psmmu_create_l2_finish,
	[SRO_DESTROY_L2_START] = psmmu_destroy_l2_start,
	[SRO_DESTROY_L2_FINISH] = psmmu_destroy_l2_finish,
	[SRO_RECLAIM_START] = smmu_reclaim_start,
	[SRO_RECLAIM_FINISH] = smmu_reclaim_finish
};

/* Return whether the saved command manages an L2 stream table. */
static bool sro_smmu_is_l2(const struct sro_smmu_object *object)
{
	return (object->protocol.init_command == SMC_RMI_PSMMU_ST_L2_CREATE) ||
	       (object->protocol.init_command == SMC_RMI_PSMMU_ST_L2_DESTROY);
}

/*
 * Object-bound PSMMU handles identify the registered Non-secure SMMU base PA.
 * Resolve that identity through the driver before accessing any SRO record:
 *
 *   handle -> registered PSMMU -> lock -> validate binding -> claim record
 *
 * A Host-provided address is never dereferenced. The PSMMU lock serializes
 * SEALED/RESERVED transitions, including competing claims on another CPU.
 */
bool sro_smmu_resume(unsigned long handle)
{
	struct smmuv3_dev *smmu;
	struct sro_smmu_object *object;
	unsigned int state;
	bool found = false;

	/* Check the PSMMU handle encoding before using its PA for lookup. */
	if (!is_rmi_feat_da_enabled() ||
	    ((handle & SRO_OBJECT_HANDLE_FLAG_BIT) == 0UL) ||
	    (EXTRACT(SRO_OBJECT_HANDLE_TYPE, handle) != SRO_OBJECT_HANDLE_TYPE_PSMMU) ||
	    (EXTRACT(SRO_OBJECT_HANDLE_RES0, handle) != 0UL)) {
		return false;
	}

	smmu = smmuv3_psmmu_find(handle & MASK(SRO_OBJECT_HANDLE_PA));
	if (smmu == NULL) {
		return false;
	}

	object = smmuv3_psmmu_sro_lock(smmu, &state);
	/* L2 table operations keep the PSMMU ACTIVE during a sealed SRO. */
	if ((state == (sro_smmu_is_l2(object) ? PSMMU_ACTIVE : PSMMU_BUSY)) &&
	    (object->binding.handle_plus_one == handle + 1UL) &&
	    (object->ctx.smmu_ptr == smmu) &&
	    (object->protocol.state == SRO_STATE_SEALED) &&
	    ((object->protocol.init_command == SMC_RMI_PSMMU_ACTIVATE) ||
	     (object->protocol.init_command == SMC_RMI_PSMMU_DEACTIVATE) ||
	     sro_smmu_is_l2(object))) {
		/* Claim the sealed binding for this CPU before releasing the lock. */
		object->protocol.state = SRO_STATE_RESERVED;
		sro_ctx_load_smmu(object);
		found = true;
	}

	smmuv3_psmmu_sro_unlock(smmu, state);
	return found;
}

/*
 * Seal the SRO and detach it from this CPU. The handle stays bound to the
 * PSMMU so another CPU can resume the operation.
 */
unsigned long sro_smmu_yield(void)
{
	struct sro_smmu_object *object = sro_ctx_smmu_object();
	struct smmuv3_dev *smmu = object->ctx.smmu_ptr;
	unsigned int state;
	unsigned long handle;
	struct sro_smmu_object *locked __unused = smmuv3_psmmu_sro_lock(smmu, &state);

	assert(locked == object);
	assert(state == (sro_smmu_is_l2(object) ? PSMMU_ACTIVE : PSMMU_BUSY));
	assert(object->protocol.state == SRO_STATE_RESERVED);
	assert(sro_object_is_incomplete(&object->binding));

	handle = object->binding.handle_plus_one - 1UL;
	object->protocol.state = SRO_STATE_SEALED;
	sro_ctx_detach_object();
	smmuv3_psmmu_sro_unlock(smmu, state);
	return handle;
}

/* Clear the binding and publish the final device state under the PSMMU lock. */
void sro_smmu_release(unsigned long result)
{
	struct sro_smmu_object *object = sro_ctx_smmu_object();
	struct smmuv3_dev *smmu = object->ctx.smmu_ptr;
	unsigned int state;
	struct sro_smmu_object *locked __unused = smmuv3_psmmu_sro_lock(smmu, &state);

	assert(locked == object);
	assert(state == (sro_smmu_is_l2(object) ? PSMMU_ACTIVE : PSMMU_BUSY));
	assert(object->protocol.state == SRO_STATE_RESERVED);
	assert(sro_object_is_incomplete(&object->binding));
	assert((object->protocol.init_command == SMC_RMI_PSMMU_ACTIVATE) ||
	       (object->protocol.init_command == SMC_RMI_PSMMU_DEACTIVATE) ||
	       sro_smmu_is_l2(object));

	/* Activation and deactivation leave BUSY. L2 operations stay ACTIVE. */
	if (object->protocol.init_command == SMC_RMI_PSMMU_ACTIVATE) {
		/* Successful cancellation completes reclaim without activating hardware. */
		state = ((result == RMI_SUCCESS) &&
			 (object->ctx.cb_id == (unsigned int)SRO_ACTIVATE_FINISH)) ?
			PSMMU_ACTIVE : PSMMU_INACTIVE;
	} else if (object->protocol.init_command == SMC_RMI_PSMMU_DEACTIVATE) {
		/* An unsuccessful deactivate has not disabled the device. */
		state = (result == RMI_SUCCESS) ? PSMMU_INACTIVE : PSMMU_ACTIVE;
	}

	object->binding.handle_plus_one = 0UL;
	sro_ctx_release();
	smmuv3_psmmu_sro_unlock(smmu, state);
}

/*
 * Dispatch to the saved stage. Cancellation skips to reclaim if the host
 * has donated memory, or to the finish stage if it has donated none.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smmu_continue_handler(unsigned long fid, struct smc_result *res)
{
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();

	assert(ctx->cb_id < (unsigned int)SRO_SMMU_NUM_STATES);

	if (fid == SMC_RMI_OP_CANCEL) {
		/* Only activation and L2 table creation can be cancelled during donation. */
		assert(my_sro_protocol()->can_cancel);
		assert(my_sro_protocol()->expected_fid == SMC_RMI_OP_MEM_DONATE);
		assert((ctx->cb_id == (unsigned int)SRO_ACTIVATE_START) ||
		       (ctx->cb_id == (unsigned int)SRO_CREATE_L2_START));
		/* Donated pages can go straight to reclaim before hardware registration. */
		smmu_prepare_reclaim((ctx->total_transferred == 0UL) ?
			SRO_RECLAIM_FINISH : SRO_RECLAIM_START, RMI_SUCCESS, false, res);
		if (ctx->total_transferred == 0UL) {
			/* With no pages to reclaim, OP_CONTINUE finishes cancellation. */
			res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE,
							      RMI_OP_CANNOT_CANCEL);
		}
		res->x[1] = 0UL;
		return;
	}
	sro_smmu_callbacks[ctx->cb_id](fid, res);
}

/* Request the first donation range and return the sealed SRO handle to the host. */
void smmu_prepare_donate(enum smmu_sro_stage stage_id,
			 struct smc_result *res)
{
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	unsigned long contig = ctx->smmu_range[0].contig;
	unsigned long requested = ctx->smmu_range[0].requested;

	ctx->cb_id = (unsigned int)stage_id;

	/* Initialize the SRO context for the command */
	ctx->range_idx = 0U;
	ctx->requested = requested;
	ctx->transferred = 0UL;
	ctx->total_transferred = 0UL;
	my_sro_protocol()->can_cancel = true;

	/* RmiResult with RmiResultDataIncomplete */
	res->x[0] = pack_return_code_incomplete(
			RMI_OP_MEM_REQ_DONATE, SRO_CAN_CANCEL_FLAG(my_sro_protocol()));

	/* RmiOpMemDonateReq */
	res->x[2] = rmi_op_donate_req_encode(requested * GRANULE_SIZE,
					     contig,
					     RMI_OP_MEM_DELEGATED);

	/* Seal the SRO context and get its handle */
	res->x[1] = sro_smmu_yield();
}

/* This function is called to start a memory reclaim of the memory donated */
void smmu_prepare_reclaim(enum smmu_sro_stage stage_id,
			  unsigned long err_code, bool seal_ctx, struct smc_result *res)
{
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();

	/* Setup the callback for the next stage */
	ctx->cb_id = (unsigned int)stage_id;

	/* Log the error code */
	ctx->ret_err = err_code;
	my_sro_protocol()->can_cancel = false;

	/* RmiResult with RmiResultDataIncomplete */
	res->x[0] = pack_return_code_incomplete(
			RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	/*
	 * Seal the SRO context if requested, this happens
	 * when reclaim is started by top level SMC handler.
	 */
	if (seal_ctx) {
		res->x[1] = sro_smmu_yield();
	}
	res->x[2] = 0UL;
}

/*
 * Process a single memory donation from the host for the current range.
 *
 * For contiguous donations (RMI_OP_MEM_CONTIG) the host supplies the entire
 * range as a single addr_list entry which may contain multiple blocks.
 * For non-contiguous donations (RMI_OP_MEM_NON_CONTIG) the host supplies
 * exactly one granule per addr_list.
 *
 * Each donated granule is transitioned from DELEGATED to INTERNAL state.
 * On failure mid-range the already-transitioned granules within that range
 * are rolled back inline (they cannot be tracked via smmu_range[].base for later
 * reclaim). This INTERNAL prefix remains SRO-owned through any rollback.
 *
 * On success the base PA is recorded in smmu_range[range_idx].base and the
 * transferred / total_transferred counters are updated.
 *
 * Parameters:
 *   res - SMC result structure. On return:
 *         res->x[1] = number of granules donated this call.
 *         res->x[0], res->x[2] set when requesting more memory.
 *
 * Return:
 *    1  - All requested memory for this range has been donated.
 *    0  - Host sent an empty donation; RMM requests more via res->x[0..2].
 *   -1  - Granule transition failed; caller must trigger reclaim for all
 *         previously donated ranges.
 */
int smmu_memory_donate(struct smc_result *res)
{
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	unsigned long granule_pa, st;
	unsigned long num_grans, requested;
	unsigned long contig, pa;

	contig = ctx->smmu_range[ctx->range_idx].contig;

	/*
	 * For a contiguous donation the host may supply the range as
	 * multiple blocks in single addr_list entry. Consume the whole
	 * contiguous range at once. For non-contiguous donations, the
	 * RMM requests one page per donation. So we expect to get only
	 * one page per addr_list.
	 */
	if (contig == RMI_OP_MEM_CONTIG) {
		unsigned long total_size;

		if (!addr_list_reduce_contig_block(sro_ctx_addr_list(),
						   &granule_pa,
						   &total_size,
						   &st)) {
			res->x[1] = 0UL;
			goto check_pending;
		}
		num_grans = total_size / GRANULE_SIZE;
	} else {
		int block_level;

		if (!addr_list_reduce_first_block(sro_ctx_addr_list(),
						  &granule_pa,
						  &block_level,
						  &st)) {
			res->x[1] = 0UL;
			goto check_pending;
		}
		num_grans = XLAT_BLOCK_SIZE(block_level) / GRANULE_SIZE;
	}

	assert(st == RMI_OP_MEM_DELEGATED);

	pa = granule_pa;

	/* Transition each granule within the range */
	for (unsigned long g = 0UL; g < num_grans; g++) {
		struct granule *donated_gr;
		unsigned long ret;

		ret = tr_find_lock_granule(pa, GRANULE_SIZE,
					   GRANULE_STATE_DELEGATED, &donated_gr);
		if (ret != RMI_SUCCESS) {
			/*
			 * Roll back granules already transitioned within this range.
			 * A partial range cannot be tracked for reclaim.
			 */
			unsigned long rpa = granule_pa;

			for (unsigned long r = 0UL; r < g; r++) {
				struct granule *gr;

				/* The donated prefix is already owned in INTERNAL state. */
				gr = tr_addr_to_granule(rpa);
				granule_lock(gr, GRANULE_STATE_INTERNAL);
				granule_unlock_transition_to_delegated(gr);
				rpa += GRANULE_SIZE;
			}

			/* Preserve the granule lookup failure for the Host. */
			ctx->ret_err = ret;

			/* Trigger reclaim for all granules donated so far. */
			return -1;
		}

		granule_unlock_transition(donated_gr, GRANULE_STATE_INTERNAL);

		/* Next granule */
		pa += GRANULE_SIZE;
	}

	/*
	 * Record the first PA as the base of the current range.
	 * The host donates the entire range in a single call
	 * (contig: whole block; non-contig: single granule),
	 * so transferred is always 0 here.
	 */
	assert(ctx->transferred == 0UL);
	ctx->smmu_range[ctx->range_idx].base = granule_pa;

	res->x[1] = num_grans;
	ctx->transferred += num_grans;
	ctx->total_transferred += num_grans;

check_pending:
	requested = ctx->requested;

	/*
	 * A contiguous donation must deliver all requested memory in one go.
	 * If any granules were donated, the full amount must have arrived.
	 */
	assert((contig == RMI_OP_MEM_NON_CONTIG) ||
	       (ctx->transferred == 0UL) ||
	       (ctx->transferred == requested));

	if (ctx->transferred < requested) {
		/* We need to request more granules */
		unsigned long pending = requested - ctx->transferred;

		res->x[0] = pack_return_code_incomplete(
				RMI_OP_MEM_REQ_DONATE, SRO_CAN_CANCEL_FLAG(my_sro_protocol()));

		/* RmiOpMemDonateReq */
		res->x[2] = rmi_op_donate_req_encode(pending * GRANULE_SIZE,
						     contig,
						     RMI_OP_MEM_DELEGATED);
		return 0;
	}

	/* All the memory has been donated */
	return 1;
}

/*
 * Start reclaim of the INTERNAL pages owned by the assigned SMMU SRO.
 * Ownership pins each granule until it is returned to DELEGATED, even
 * during a pending tracking transition. Report progress through @res.
 */
void smmu_memory_reclaim(enum smmu_sro_stage stage_id, struct smc_result *res)
{
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	unsigned long total, remaining;


	total = ctx->total_transferred;
	remaining = total;

	/*
	 * Reconstruct individual granule PAs from the base PA and size of each
	 * donated range, and transition each granule back to DELEGATED state.
	 * Use total_transferred to handle partial donations on the last range.
	 */
	for (unsigned int r = 0U; r <= ctx->range_idx; r++) {
		unsigned long count = ctx->smmu_range[r].requested;
		uintptr_t granule_pa = ctx->smmu_range[r].base;

		if (count > remaining) {
			count = remaining;
		}

		for (unsigned long j = 0UL; j < count; j++) {
			struct granule *gr;
			bool add_ret __unused;

			gr = tr_addr_to_granule(granule_pa);
			granule_lock(gr, GRANULE_STATE_INTERNAL);
			granule_unlock_transition_to_delegated(gr);

			add_ret = addr_list_add_block(
					sro_ctx_addr_list(), granule_pa,
					XLAT_TABLE_LEVEL_MAX,
					RMI_OP_MEM_DELEGATED);
			assert(add_ret);
			granule_pa += GRANULE_SIZE;
		}

		remaining -= count;
		if (remaining == 0UL) {
			break;
		}
	}

	/* Setup the callback for the next stage */
	ctx->cb_id = (unsigned int)stage_id;

	/* RmiResult with RmiResultDataIncomplete */
	res->x[0] = pack_return_code_incomplete(
			RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	res->x[1] = total;
	res->x[2] = 0UL;
}

void smmu_reclaim_start(unsigned long fid, struct smc_result *res)
{
	(void)fid;

	/* Validate that this was invoked from RMI_OP_RECLAIM */
	assert(fid == SMC_RMI_OP_MEM_RECLAIM);
	smmu_memory_reclaim(SRO_RECLAIM_FINISH, res);
}

/* Report the saved command result on the final RMI_OP_CONTINUE after reclaim. */
void smmu_reclaim_finish(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();

	/* Validate that this was invoked from RMI_OP_CONTINUE */
	assert(fid == SMC_RMI_OP_CONTINUE);

	res->x[0] = ctx->ret_err;
	res->x[2] = 0UL;
}
