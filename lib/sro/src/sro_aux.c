/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <granule.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <sro_private.h>
#include <status.h>
#include <string.h>
#include <utils_def.h>

/* Encode the current transfer's contiguity in its next donation request. */
#define SRO_CONTIG_FLAG(_sro)				\
	(((_sro)->is_contig) ? RMI_OP_MEM_CONTIG : RMI_OP_MEM_NON_CONTIG)

/*
 * Return an auxiliary granule owned by this SRO to DELEGATED. Its auxiliary
 * state pins fine metadata until this transition, including while SET_TRACKING
 * is pending. @aux_granule_state must match the state recorded at donation.
 */
static void sro_aux_granule_return_to_delegated(unsigned long granule_pa,
						unsigned char aux_granule_state)
{
	struct granule *gr;

	gr = tr_addr_to_granule(granule_pa);
	granule_lock(gr, aux_granule_state);
	granule_unlock_transition_to_delegated(gr);
}

/*
 * SRO handle callback for RMI_OP_MEM_RECLAIM.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void sro_obj_memory_reclaim(unsigned long fid, struct smc_result *res)
{
	struct sro_protocol *sro = my_sro_protocol();
	struct sro_aux_object *object = my_sro_aux_object();
	unsigned long to_reclaim;

	assert(sro != NULL);
	assert(object != NULL);
	assert(fid == SMC_RMI_OP_MEM_RECLAIM);

	(void)fid;

	to_reclaim = MIN(object->requested_aux_granules,
			sro_ctx_range_desc_count(sro));

	for (unsigned long i = 0UL; i < to_reclaim; i++) {
		bool ret __unused;

		unsigned long granule_idx = i + object->total_transferred;

		assert(granule_idx < ARRAY_SIZE(object->aux_granules_pa));
		unsigned long granule_pa = object->aux_granules_pa[granule_idx];

		/* Transition the granule */
		sro_aux_granule_return_to_delegated(granule_pa, object->aux_granule_state);

		/* Add the entry to the SRO addr list */
		ret = addr_list_add_block(sro_ctx_addr_list(), granule_pa, 3, RMI_OP_MEM_DELEGATED);
		assert(ret);
	}

	object->requested_aux_granules -= to_reclaim;
	object->total_transferred += to_reclaim;

	if (object->requested_aux_granules == 0UL) {
		object->phase = SRO_AUX_COMPLETE;
	}
	res->x[0] = pack_return_code_incomplete(
		(object->requested_aux_granules == 0UL) ? RMI_OP_MEM_REQ_NONE :
		RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);

	res->x[1] = to_reclaim;
	res->x[2] = 0UL;
}

/*
 * SRO handle callback for RMI_OP_MEM_DONATE during object creation.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void sro_obj_memory_donate(unsigned long fid, struct smc_result *res)
{
	struct sro_protocol *sro = my_sro_protocol();
	struct sro_aux_object *object = my_sro_aux_object();
	unsigned long donated_granules = 0UL;
	unsigned long granule_pa;
	int block_level;
	unsigned long st;

	assert(sro != NULL);
	assert(object != NULL);
	(void)fid;

	/* Validate that this was invoked from RMI_OP_MEM_DONATE */
	assert(fid == SMC_RMI_OP_MEM_DONATE);

	while (addr_list_reduce_first_block(sro_ctx_addr_list(),
						      &granule_pa,
						      &block_level,
						      &st)) {
		struct granule *donated_gr;
		unsigned long ret;

		/* This is checked by the SRO framework, assert the same. */
		assert(st == RMI_OP_MEM_DELEGATED);
		/*
		 * Since we requested for granules which can be donated via
		 * L3 granules, assert the same. The SRO framework would have
		 * checked that total donated memory is <= requested memory.
		 */
		assert(block_level == 3);

		/* Try to transition the donated granule */
		ret = tr_find_lock_granule(granule_pa, GRANULE_SIZE,
					   GRANULE_STATE_DELEGATED,
					   &donated_gr);

		if (ret != RMI_SUCCESS) {
			if (donated_granules == 0UL) {
				/*
				 * The first donor failed, so this call made no progress.
				 * Let the Host retry invalid input; other lookup errors
				 * abort creation and reclaim pages from earlier calls.
				 */
				if (ret == RMI_ERROR_INPUT) {
					res->x[0] = ret;
					res->x[1] = 0UL;
				} else {
					sro_aux_start_reclaim(res, ret);
				}
				return;
			}
			/* Keep the accepted prefix and request the remaining pages below. */
			break;
		}

		granule_unlock_transition(donated_gr, object->aux_granule_state);

		assert((donated_granules + object->total_transferred) <
			ARRAY_SIZE(object->aux_granules_pa));
		object->aux_granules_pa[
			donated_granules + object->total_transferred] = granule_pa;

		donated_granules++;
	}


	/* Record the number of granules we have so far */
	object->total_transferred += donated_granules;

	if (object->total_transferred <
			object->requested_aux_granules) {
		/* We need to request more granules */
		unsigned long pending = object->requested_aux_granules
					- object->total_transferred;

		 /* RmiResult with RmiResultDataIncomplete */
		res->x[0] = pack_return_code_incomplete(
				RMI_OP_MEM_REQ_DONATE, SRO_CAN_CANCEL_FLAG(sro));

		/* RmiOpMemDonateReq */
		res->x[2] = rmi_op_donate_req_encode(
					pending * GRANULE_SIZE,
					SRO_CONTIG_FLAG(sro),
					RMI_OP_MEM_DELEGATED);

		object->phase = SRO_AUX_DONATE;
	} else {
		/* All memory has arrived; creation can no longer be cancelled. */

		/* RmiResult with RmiResultDataIncomplete */
		res->x[0] = pack_return_code_incomplete(
				RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);

		res->x[2] = 0UL;

		/* Advance the AUX phase. */
		object->phase = SRO_AUX_CREATE;
	}

	res->x[1] = donated_granules;
}

/* Start rollback using the accepted AUX addresses already retained in the owner. */
void sro_aux_start_reclaim(struct smc_result *res, unsigned long err_code)
{
	struct sro_aux_object *object = my_sro_aux_object();
	unsigned long count;

	assert(object != NULL);
	count = object->total_transferred;

	/* Discard any unaccepted input tail; no reclaim output exists yet. */
	addr_list_init(sro_ctx_addr_list(), object->range_desc,
		      LIST_TYPE_OUTPUT, MAX_SRO_AUX_GRANULES);

	/* Save the error and reset progress to reclaim all accepted granules. */
	object->ret_err = err_code;
	object->requested_aux_granules = count;
	object->total_transferred = 0UL;

	/* Disable cancellation; skip reclaim if no granules were accepted. */
	my_sro_protocol()->can_cancel = false;

	object->phase = (count == 0UL) ? SRO_AUX_COMPLETE : SRO_AUX_RECLAIM;

	res->x[0] = pack_return_code_incomplete((count == 0UL) ?
		RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	res->x[1] = 0UL;
	res->x[2] = 0UL;
}
