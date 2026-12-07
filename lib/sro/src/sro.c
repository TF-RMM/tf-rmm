/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <addr_list.h>
#include <assert.h>
#include <sro.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <sro_private.h>
#include <status.h>
#include <utils_def.h>

/*
 * Call the command callback and update the SRO protocol from its result.
 * A busy or invalid DONATE leaves the same request pending for retry.
 *
 * The context must be assigned to the current PE. The caller must seal or
 * release it before return to the Host. Check can_cancel before cancellation.
 */
void sro_dispatch(unsigned long fid, sro_handle_cb callback,
		  struct smc_result *res)
{
	struct sro_protocol *sro = my_sro_protocol();
	return_code_t return_code;

	assert(sro != NULL);
	assert(callback != NULL);

	assert((fid == SMC_RMI_OP_CANCEL) || (sro->expected_fid == fid));
	callback(fid, res);

	return_code = unpack_return_code(res->x[0]);

	if ((fid == SMC_RMI_OP_MEM_DONATE) && ((return_code.status == RMI_ERROR_INPUT) ||
	    (return_code.status == RMI_BUSY))) {
		return;
	}

	if (return_code.status == RMI_INCOMPLETE) {
		unsigned long mem_op = return_code.data.incomplete.mem;

		/* Update the memory flags on the SRO context if needed */
		sro->can_cancel = (return_code.data.incomplete.cancel ==
								RMI_OP_CAN_CANCEL);

		if (mem_op == RMI_OP_MEM_REQ_DONATE) {
			sro->transfer_req = RMI_OP_DONATE_TRANSFER_SIZE(res->x[2]);
			sro->is_contig =
				(EXTRACT(RMI_OP_DONATE_MEM_CONTIG, res->x[2]) ==
							RMI_OP_MEM_CONTIG);

			sro->mem_state = EXTRACT(RMI_OP_DONATE_MEM_STATE,
						     res->x[2]);
			assert(sro->mem_state <= RMI_OP_MEM_CONDITIONAL);
		}

		/*
		 * Derive expected_fid from the callback result.
		 * This must happen before saving prev_exp_fid so
		 * the saved value reflects the post-operation intent.
		 */
		if (mem_op == RMI_OP_MEM_REQ_DONATE) {
			sro->expected_fid = SMC_RMI_OP_MEM_DONATE;
		} else if (mem_op == RMI_OP_MEM_REQ_RECLAIM) {
			sro->expected_fid = SMC_RMI_OP_MEM_RECLAIM;
		} else {
			assert(mem_op == RMI_OP_MEM_REQ_NONE);
			sro->expected_fid = SMC_RMI_OP_CONTINUE;
		}

		if ((mem_op == RMI_OP_MEM_REQ_RECLAIM) ||
		    ((fid == SMC_RMI_OP_MEM_RECLAIM) && !addr_list_is_empty(sro_ctx_addr_list()))) {

			assert((mem_op == RMI_OP_MEM_REQ_RECLAIM) ||
			       (mem_op == RMI_OP_MEM_REQ_NONE));

			/*
			 * Reclaim cb result. Also handle the case where
			 * all entries fit in one batch (MEM_REQ_NONE) but
			 * still need to be copied to NS memory.
			 */
			sro->reclaim_res = res->x[0];
			sro->prev_exp_fid = sro->expected_fid;
		}
	} else {
		/* BUSY or terminal (SUCCESS, ERROR) → expect CONTINUE */
		sro->expected_fid = SMC_RMI_OP_CONTINUE;
	}
}

/*
 * Check a Host donation list and pass it to the command callback. A contiguous
 * request requires exactly one entry in the Host's list (DEN0137 RTFSKF).
 *
 * The context must be assigned to the current PE and its storage mapped.
 * The caller must seal or release it before return to the Host.
 */
void sro_mem_donate(unsigned long list_addr, unsigned long list_count,
		    sro_handle_cb callback, struct smc_result *res)
{
	struct sro_protocol *sro = my_sro_protocol();
	struct addr_list *list = sro_ctx_addr_list();
	unsigned int capacity = sro_ctx_is_aux() ? MAX_SRO_AUX_GRANULES :
		(unsigned int)ADDR_LIST_MAX_RANGES;
	unsigned long list_offset;
	unsigned long total_mem = 0UL;
	unsigned long mem_req = RMI_OP_MEM_REQ_NONE;
	return_code_t rc;

	assert(sro != NULL);

	/* Check the contiguous request's single entry before clipping to the page. */
	if (sro->is_contig && (list_count != 1UL)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (sro->expected_fid != SMC_RMI_OP_MEM_DONATE) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (!ALIGNED(list_addr, sizeof(unsigned long))) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * The list can start at any place inside a given granule (provided
	 * that is aligned to 8 bytes).
	 *
	 * Calculate the offset of the first entry with regards to the start
	 * of the granule where the list is.
	 */
	list_offset = (list_addr & ~GRANULE_MASK) / sizeof(unsigned long);

	/*
	 * Limit the number of entries to not cross granules.
	 * The command will terminate with INCOMPLETE if there is a granule cross.
	 * Cap list_count before the addition to prevent integer overflow.
	 */
	list_count = MIN(list_count, ADDR_LIST_MAX_RANGES);
	list_count = (((list_count + list_offset) > ADDR_LIST_MAX_RANGES) ?
				(ADDR_LIST_MAX_RANGES - list_offset) : list_count);

	addr_list_init(list, list->range_desc, LIST_TYPE_INPUT, capacity);

	if (!addr_list_copy_from_host(list, list_addr, (unsigned int)list_count)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Validate the copied addr_list */
	if (!addr_list_validate(list, sro->is_contig, &total_mem, sro->mem_state)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (total_mem > sro->transfer_req) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * A contiguous donation has no per-granule re-request path: the
	 * callback consumes the block in one go. Allow an empty list (no
	 * progress), but reject any partial delivery.
	 */
	if (sro->is_contig && (total_mem != 0UL) &&
	    (total_mem != sro->transfer_req)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	sro->range_desc_count = MIN(list_count, capacity);
	sro_dispatch(SMC_RMI_OP_MEM_DONATE, callback, res);

	rc = unpack_return_code(res->x[0]);
	if (rc.status == RMI_INCOMPLETE) {
		mem_req = rc.data.incomplete.mem;
	}

	/*
	 * When the callback switches to MEM_REQ_RECLAIM after a failed
	 * donation, x[1] reports the total memory to reclaim (accumulated
	 * across earlier ranges), not granules consumed from this donation.
	 */
	if (mem_req != RMI_OP_MEM_REQ_RECLAIM) {
		assert((res->x[1] * GRANULE_SIZE) <= total_mem);
	}
}

/*
 * Copy reclaim descriptors into the space available on the Host's output page.
 * Call the callback for new descriptors only when none are pending and
 * list_count is nonzero.
 *
 * The context must be assigned to the current PE and its storage mapped.
 * The caller must seal or release it before return to the Host.
 */
void sro_mem_reclaim(unsigned long list_addr, unsigned long list_count,
		     sro_handle_cb callback, struct smc_result *res)
{
	unsigned long list_offset;
	struct sro_protocol *sro = my_sro_protocol();
	struct addr_list *list = sro_ctx_addr_list();
	unsigned int capacity = sro_ctx_is_aux() ? MAX_SRO_AUX_GRANULES :
		(unsigned int)ADDR_LIST_MAX_RANGES;
	bool ret;

	assert(sro != NULL);

	/*
	 * The list can start at any place inside a given granule (provided
	 * that is aligned to 8 bytes).
	 *
	 * Calculate the offset of the first entry with regards to the start
	 * of the granule where the list is. We will use this to find out if
	 * we can cross granules when walking the list.
	 */
	list_offset = (list_addr & ~GRANULE_MASK) / sizeof(unsigned long);

	/*
	 * Limit the number of entries to not cross granules.
	 * The command will terminate with INCOMPLETE if there is a granule cross.
	 * Cap list_count before the addition to prevent integer overflow.
	 */
	list_count = MIN(list_count, ADDR_LIST_MAX_RANGES);
	list_count = (((list_count + list_offset) > ADDR_LIST_MAX_RANGES) ?
				(ADDR_LIST_MAX_RANGES - list_offset) : list_count);

	if (!ALIGNED(list_addr, sizeof(unsigned long))) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (sro->expected_fid != SMC_RMI_OP_MEM_RECLAIM) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (list_count == 0UL) {
		res->x[0] = pack_return_code_incomplete(
				RMI_OP_MEM_REQ_RECLAIM, SRO_CAN_CANCEL_FLAG(sro));
		res->x[1] = 0UL;
		return;
	}

	/*
	 * If the addr_list is empty or not of type RECLAIM, initialize it
	 * for a new reclaim operation. If the addr_list is not empty, it
	 * means that we have a pending reclaim operation with some entries
	 * that need to be copied. The type != OUTPUT check
	 * is when a DONATE call failure triggers a reclaim in the same SRO context, so we need
	 * to re-initialize the list for RECLAIM.
	 */
	if (addr_list_is_empty(list) || (list->type != LIST_TYPE_OUTPUT)) {
		sro->range_desc_count = MIN(list_count, capacity);
		addr_list_init(list, list->range_desc, LIST_TYPE_OUTPUT, capacity);
		sro_dispatch(SMC_RMI_OP_MEM_RECLAIM, callback, res);
	}

	if (!addr_list_is_empty(list)) {
		unsigned int copied = 0U;

		assert(unpack_return_code(sro->reclaim_res).status == RMI_INCOMPLETE);

		/*
		 * If the addr_list is not empty, it means that we have a
		 * pending reclaim operation with some entries that
		 * need to be processed. In case of error, we need to return
		 * back to the caller with OP_MEM_RECLAIM.
		 */
		sro->expected_fid = SMC_RMI_OP_MEM_RECLAIM;

		ret = addr_list_partial_copy_to_host(list,
					list_addr, (unsigned int)list_count, &copied);
		if (!ret) {
			res->x[0] = RMI_ERROR_INPUT;
			res->x[1] = 0UL;
			return;
		}

		if (addr_list_is_empty(list)) {
			/* All pending entries have been processed, return the result */
			res->x[0] = sro->reclaim_res;
			res->x[1] = copied;
			sro->expected_fid = sro->prev_exp_fid;
		} else {
			/* Still pending entries, return INCOMPLETE */
			res->x[0] = pack_return_code_incomplete(
					RMI_OP_MEM_REQ_RECLAIM, SRO_CAN_CANCEL_FLAG(sro));
			res->x[1] = copied;
		}
	}
}
