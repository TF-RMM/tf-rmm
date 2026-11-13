/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <debug.h>
#include <host_rmi_wrappers.h>
#include <host_sro.h>
#include <smc-rmi.h>
#include <status.h>
#include <stdbool.h>
#include <string.h>
#include <xlat_defs.h>

#define IS_RMI_RESULT_SUCCESS(_r)	((_r).x[0] == RMI_SUCCESS)

/* Return whether TRACKING_GET reports all of [@base, @end) as fine tracked. */
static bool host_sro_range_is_fine(uintptr_t base, uintptr_t end)
{
	struct smc_result result;

	host_rmi_granule_tracking_get(base, end, &result);
	return IS_RMI_RESULT_SUCCESS(result) &&
	       (result.x[2] == RMI_TRACKING_FINE) &&
	       (result.x[3] == end);
}

/*
 * Prepare a donated range in one of the architected donor states. A
 * conditional request accepts either state, so prefer delegated memory once
 * its granules are fine tracked; otherwise leave it NS for a self-describing
 * tracking-metadata donation. Return zero with @donor_state selected, or -1
 * for an invalid requested state or a failed delegation.
 */
static int host_sro_prepare_donation(uintptr_t base, uintptr_t end,
				     unsigned long requested_state,
				     unsigned long *donor_state)
{
	bool delegate;

	assert(donor_state != NULL);
	switch (requested_state) {
	case RMI_OP_MEM_DELEGATED:
		delegate = true;
		*donor_state = RMI_OP_MEM_DELEGATED;
		break;
	case RMI_OP_MEM_UNDELEGATED:
		delegate = false;
		*donor_state = RMI_OP_MEM_UNDELEGATED;
		break;
	case RMI_OP_MEM_CONDITIONAL:
		delegate = host_sro_range_is_fine(base, end);
		*donor_state = delegate ? RMI_OP_MEM_DELEGATED :
						RMI_OP_MEM_UNDELEGATED;
		break;
	default:
		return -1;
	}

	if (delegate) {
		uintptr_t delegated_end = host_granule_range_transition(base, end, true);

		if (delegated_end != end) {
			if (host_granule_range_transition(base, delegated_end, false) != delegated_end) {
				ERROR("SRO: failed to undelegate prepared prefix\n");
			}
			return -1;
		}
	}

	return 0;
}

/*
 * Drive a generic SRO (Split RMI Operation) flow to completion.
 *
 * Handles:
 *  - MEM_REQ_DONATE: Allocates granules (aligned if contiguous), prepares the
 *    requested donor state, builds the address list, and calls OP_MEM_DONATE.
 *  - MEM_REQ_RECLAIM: Issues OP_MEM_RECLAIM and undelegates returned memory.
 *  - MEM_REQ_NONE: Issues OP_CONTINUE to finalize the operation.
 *
 * Parameters:
 *  - handle: SRO operation handle (from x[1] of the initiating RMI call)
 *  - ret_status: Full return code (x[0] of the initiating RMI call)
 *  - donate_req: Donation requirements (x[2] of the initiating RMI call)
 *
 * The caller must initialize the Host RMI environment and exclusively own the
 * operation. The Host variant supplies the granule allocator hooks declared
 * in host_sro.h. Returns 0 on success, -1 on failure.
 */
int host_sro_drive(unsigned long handle, unsigned long ret_status,
		   unsigned long donate_req)
{
	struct smc_result result;
	unsigned long mem_req;
	unsigned long consumed_entries;
	uintptr_t *addr_list;
	bool cancelled = false;

	addr_list = (uintptr_t *)allocate_granule(1U);

	while (unpack_return_code(ret_status).status == RMI_INCOMPLETE) {
		return_code_t return_code = unpack_return_code(ret_status);

		mem_req = return_code.data.incomplete.mem;

		if (mem_req == RMI_OP_MEM_REQ_NONE) {
			unsigned long wrapper_handle = handle;

			host_rmi_op_continue(&wrapper_handle, 0UL, &donate_req,
					     &result);
			ret_status = result.x[0];
			continue;
		}

		if (mem_req == RMI_OP_MEM_REQ_RECLAIM) {
			host_rmi_op_mem_reclaim(handle, addr_list,
						GRANULE_SIZE / sizeof(uintptr_t),
						&consumed_entries, &result);
			/* Every returned batch is Host-owned, including the last. */
			if ((consumed_entries != 0UL) &&
			    (host_sro_release_reclaimed(addr_list,
						consumed_entries) != 0)) {
				ERROR("SRO: failed to release reclaimed memory\n");
				return -1;
			}
			ret_status = result.x[0];
			continue;
		}

		if (mem_req != RMI_OP_MEM_REQ_DONATE) {
			ERROR("SRO: unexpected mem_req %lu\n", mem_req);
			return -1;
		}

		/* Handle donate request */
		{
			unsigned long blk_sz = EXTRACT(RMI_OP_DONATE_BLK_SIZE,
						       donate_req);
			unsigned long blk_count = EXTRACT(
						RMI_OP_DONATE_BLK_COUNT,
						donate_req);
			unsigned long contig = EXTRACT(
						RMI_OP_DONATE_MEM_CONTIG,
						donate_req);
			unsigned long requested_state = EXTRACT(
						RMI_OP_DONATE_MEM_STATE,
						donate_req);
			unsigned long donor_state;
			unsigned long blk_size_bytes =
				XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX -
						(int)blk_sz);
			unsigned long num_granules =
				(blk_count * blk_size_bytes) / GRANULE_SIZE;
			unsigned long list_count;
			uintptr_t base, end;

			if (contig == RMI_OP_MEM_CONTIG) {
				base = (uintptr_t)allocate_granule_aligned(
						(unsigned int)num_granules);
			} else {
				base = (uintptr_t)allocate_granule(
						(unsigned int)num_granules);
			}

			end = base + num_granules * GRANULE_SIZE;
			if (host_sro_prepare_donation(base, end,
					requested_state, &donor_state) != 0) {
				ERROR("SRO: failed to prepare donated memory\n");
				goto cancel_donation;
			}

			if (contig == RMI_OP_MEM_CONTIG) {
				addr_list[0] =
					INPLACE(RMI_ADDR_RDESC_4K_SZ, blk_sz) |
					INPLACE(RMI_ADDR_RDESC_4K_CNT,
						blk_count) |
					INPLACE(RMI_ADDR_RDESC_4K_ADDR,
						base >> GRANULE_SHIFT) |
					INPLACE(RMI_ADDR_RDESC_4K_ST,
						donor_state);
				list_count = 1UL;
			} else {
				for (unsigned long i = 0; i < num_granules;
				     i++) {
					addr_list[i] =
						INPLACE(RMI_ADDR_RDESC_4K_SZ,
							RMI_PAGE_L3) |
						INPLACE(RMI_ADDR_RDESC_4K_CNT,
							1UL) |
						INPLACE(RMI_ADDR_RDESC_4K_ADDR,
							(base + i *
							 GRANULE_SIZE) >>
							GRANULE_SHIFT) |
						INPLACE(RMI_ADDR_RDESC_4K_ST,
							donor_state);
				}
				list_count = num_granules;
			}

			host_rmi_op_mem_donate(handle, addr_list, list_count,
					       &donate_req, &consumed_entries,
					       &result);

			ret_status = result.x[0];
			if ((ret_status == RMI_ERROR_INPUT) && (consumed_entries == 0UL)) {
				/* This batch is still host-owned, even after delegation. */
				if ((donor_state == RMI_OP_MEM_DELEGATED) &&
				    (host_granule_range_transition(base, end, false) != end)) {
					ERROR("SRO: failed to undelegate rejected donation\n");
				}
				goto cancel_donation;
			}
			if (unpack_return_code(ret_status).status !=
							RMI_INCOMPLETE) {
				ERROR("SRO: donate returned 0x%lx\n",
				      ret_status);
				return -1;
			}
		}
		continue;

cancel_donation:
		if (return_code.data.incomplete.cancel != RMI_OP_CAN_CANCEL) {
			return -1;
		}
		/* Drain earlier donations on the original handle before returning failure. */
		host_rmi_op_cancel(handle, &result);
		cancelled = true;
		ret_status = result.x[0];
	}

	if (ret_status != RMI_SUCCESS) {
		ERROR("SRO: final status 0x%lx\n", ret_status);
		return -1;
	}

	return cancelled ? -1 : 0;
}
