/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <addr_list.h>
#include <assert.h>
#include <gpt_private.h>
#include <sro_context.h>
#include <tracking_region.h>

/* EL3 validates backing suitability; RMM checks its bookkeeping range. */
static bool gpt_backing_range_valid(unsigned long base,
				   const struct firme_gpt_geometry *geometry)
{
	unsigned long limit = firme_gpt_pa_limit(geometry);
	unsigned long size = firme_gpt_l1_size(geometry);

	return (base != 0UL) && ALIGNED(base, size) && (base < limit) &&
	       (size <= (limit - base));
}

/* Add a validated table to an empty output list at the block size requested by CREATE. */
static void gpt_add_backing(struct addr_list *list, unsigned long base, unsigned long size)
{
	unsigned long request = rmi_op_donate_req_encode(size, RMI_OP_MEM_CONTIG,
							 RMI_OP_MEM_UNDELEGATED);
	int level = (int)XLAT_LVL_FROM_ADR_LIST_SZ(EXTRACT(RMI_OP_DONATE_BLK_SIZE, request));
	unsigned long block_size = XLAT_BLOCK_SIZE(level);

	/* The adjacent blocks of every supported table fit in one descriptor. */
	for (unsigned long offset = 0UL; offset < size; offset += block_size) {
		bool added __unused = addr_list_add_block(list, base + offset, level,
							  RMI_OP_MEM_UNDELEGATED);

		assert(added);
	}
	assert(list->count == 1U);
}

/* Check every span in [base, top) against the boot memory map, even before tracking starts. */
static bool gpt_range_is_dram(unsigned long base, unsigned long top)
{
	while (base < top) {
		unsigned long category, region_top;
		enum tr_state tracking;

		if (!tracking_region_get_info(base, top, &category, &tracking, &region_top) ||
		    (category != RMI_MEM_CATEGORY_CONVENTIONAL)) {
			return false;
		}
		base = region_top;
	}
	return true;
}

/* Check the donor's L0 descriptor. EL3 owns any platform-managed backfill. */
static unsigned long gpt_check_donor(unsigned long donor, unsigned long par_size)
{
	unsigned long state;
	unsigned long ret = gpt_query_par(donor, par_size, &state);

	if (ret != RMI_SUCCESS) {
		return ret;
	}

	/*
	 * An L0 block covers the whole donor PAR. Report its base so the Host
	 * can create its L1 table before this donation can progress.
	 */
	return (state == FIRME_GM_GPT_INFO_HOST_BLOCK) ?
		pack_return_code_level_addr(RMI_ERROR_GPT, 0U, donor) : RMI_SUCCESS;
}

/*
 * Prepare the Host's offer of backing memory for the current PE's CREATE SRO
 * in the READY phase.
 * SRO validates the contiguous donation's total size and memory state.
 * Check that the whole range is conventional DRAM even before tracking is
 * active. If the backing lies in another PAR, check its L0 descriptor too.
 * FIRME CREATE validates the PAS of the backing.
 *
 * On RMI_SUCCESS, @backing contains the offered base PA. The donation is
 * consumed only if EL3 accepts it.
 */
unsigned long gpt_prepare_donation(struct sro_context *sro,
				   const struct firme_gpt_geometry *geometry,
				   unsigned long *backing)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	unsigned long par_size = firme_gpt_par_size(geometry);
	unsigned long base, offered_size, state, donor_par, ret;

	assert(sro_is_gpt(&sro->protocol));
	assert(sro->protocol.init_command == SMC_RMI_GPT_L1_CREATE);
	assert(ctx->phase == SRO_GPT_READY);
	assert(ctx->backing_base == 0UL);

	/* A DONATE retry reloads the input list from the Host. */
	if (!addr_list_reduce_contig_block(&sro->addr_list, &base, &offered_size, &state) ||
	    !gpt_backing_range_valid(base, geometry)) {
		return RMI_ERROR_INPUT;
	}

	assert(state == RMI_OP_MEM_UNDELEGATED);
	assert(offered_size == firme_gpt_l1_size(geometry));

	if (!gpt_range_is_dram(base, base + offered_size)) {
		return RMI_ERROR_INPUT;
	}

	donor_par = round_down(base, par_size);
	if (donor_par != ctx->par_base) {
		ret = gpt_check_donor(donor_par, par_size);
		if (ret != RMI_SUCCESS) {
			return ret;
		}
	}

	*backing = base;
	return RMI_SUCCESS;
}

/* Save the PA returned by EL3 so the Host can reclaim the table descriptor. */
void gpt_destroy_returned(struct sro_context *sro, unsigned long backing,
			  const struct firme_gpt_geometry *geometry __unused)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;

	assert(sro_is_gpt(&sro->protocol));
	assert(sro->protocol.init_command == SMC_RMI_GPT_L1_DESTROY);
	assert((ctx->phase == SRO_GPT_READY) || (ctx->phase == SRO_GPT_EL3_ACTIVE));
	assert(ctx->final_result == SRO_INVALID_RESULT);
	assert(gpt_backing_range_valid(backing, geometry));
	ctx->final_result = RMI_SUCCESS;
	sro->protocol.can_cancel = false;
	ctx->backing_base = backing;
	ctx->phase = SRO_GPT_FINAL;
}

/* Queue one descriptor for the entire table in the empty reclaim list. */
void gpt_memory_reclaim(struct sro_context *sro, const struct firme_gpt_geometry *geometry,
			struct smc_result *res)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;

	assert(sro_is_gpt(&sro->protocol));
	assert(ctx->phase == SRO_GPT_FINAL);
	assert(sro_result_is_terminal(ctx->final_result));
	assert(ctx->backing_base != 0UL);
	assert(sro->addr_list.type == LIST_TYPE_OUTPUT);
	assert(sro->addr_list.max_count != 0U);
	assert(sro->addr_list.count == 0U);
	assert(sro_ctx_range_desc_count(&sro->protocol) != 0UL);

	gpt_add_backing(&sro->addr_list, ctx->backing_base, firme_gpt_l1_size(geometry));
	res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE,
						RMI_OP_CANNOT_CANCEL);
}
