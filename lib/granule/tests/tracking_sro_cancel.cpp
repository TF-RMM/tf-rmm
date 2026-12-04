/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <granule_types.h>
#include <host_utils.h>
#include <sro.h>
#include <sro_context.h>
#include <status.h>
#include <test_helpers.h>
#include <tracking_region.h>
#include <tracking_region_pvt.h>
}

/* A fresh process leaves tracking unactivated, allowing the larger region size. */
TEST_GROUP(tracking_sro_cancel) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start_for_tracking_sro(true);
		CHECK_EQUAL(0, tracking_region_configure(TRACKING_REGION_MAX_SIZE));
		tracking_region_activate(trs_coarse);
		test_helpers_expect_assert_fail(false);
	}
};

/*
 * TC1: Cancel tracking setup before and after one donation.
 *
 * Public APIs tested:
 *   tracking_region_set_sro(), sro_mem_donate(), sro_dispatch(),
 *   sro_mem_reclaim(), sro_ctx_release().
 *
 * Aim:
 *   Verify cancellation of fine-tracking setup with zero or one accepted page
 *   from the region being tracked, retaining its pending transition marker
 *   until terminal release.
 *
 * Method:
 *   Set aside existing metadata backing in a maximum-size region. Start fine
 *   tracking twice, first without donations and then with one undelegated
 *   page from the same region. Cancel each operation, reclaim the donor when
 *   present, continue and release the context. Check the region state and
 *   metadata mappings before restoring the original backing.
 *
 * Expected results:
 *   Cancellation returns RMI_INCOMPLETE, disables further cancellation and
 *   requests RECLAIM only after a donation. Reclamation returns the original
 *   donor as UNDELEGATED. The transition remains pending until successful
 *   terminal continuation and context release restore trs_none, leave all
 *   metadata pages unmapped and return the system to idle.
 */
TEST(tracking_sro_cancel, cancel_empty_and_partial_self_describing_donation)
{
	const size_t max_pages = (TRACKING_REGION_MAX_SIZE / GRANULE_SIZE) *
		(sizeof(struct granule) + sizeof(struct dev_granule)) / GRANULE_SIZE;
	uintptr_t base = round_down(host_util_get_granule_base(), tracking_region_get_size());
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	uintptr_t donor = test_helpers_allocate_granules(1U);
	struct tracking_region *tr;
	unsigned long tr_idx;
	uintptr_t metadata_va[max_pages];
	uintptr_t boot_pa[max_pages];
	size_t metadata_count = 0U;
	const enum tr_mem_type types[] = { TR_MEM_TYPE_CONV, TR_MEM_TYPE_DEV };
	struct smc_result res = {};

	CHECK_TRUE(tracking_region_set_tracking_find(base, RMI_MEM_CATEGORY_CONVENTIONAL,
						    &tr_idx, &tr));
	CHECK_TRUE(donor < base + tracking_region_get_size());
	/* Set aside optional boot backing so this region needs Host donations. */
	for (enum tr_mem_type type : types) {
		uintptr_t va;
		unsigned long pages;

		if (!tracking_region_fine_page_range(tr_idx, type, &va, &pages)) {
			continue;
		}
		for (unsigned long i = 0UL; i < pages; i++, va += GRANULE_SIZE) {
			uintptr_t pa = tracking_region_page_is_mapped(va) ?
				tracking_region_page_to_pa(va) : 0UL;

			CHECK_TRUE(metadata_count < max_pages);
			metadata_va[metadata_count] = va;
			boot_pa[metadata_count++] = pa;
			if (pa != 0UL) {
				CHECK_EQUAL(0, tracking_region_page_depopulate(va));
			}
		}
	}
	CHECK_TRUE(metadata_count > 1U);
	for (unsigned int count = 0U; count <= 1U; count++) {
		tracking_region_set_sro(base, RMI_MEM_CATEGORY_CONVENTIONAL,
					RMI_TRACKING_FINE, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		unsigned long handle = res.x[1];

		if (count != 0U) {
			*(unsigned long *)list_pa = INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
				INPLACE(RMI_ADDR_RDESC_4K_CNT, 1UL) |
				INPLACE(RMI_ADDR_RDESC_4K_ADDR, donor >> GRANULE_SHIFT) |
				INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);
			CHECK_TRUE(sro_ctx_find(handle));
			sro_mem_donate(list_pa, 1UL, tracking_region_sro_handler, &res);
			(void)sro_ctx_seal();
			CHECK_EQUAL(1UL, res.x[1]);
			CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		}
		CHECK_TRUE(sro_ctx_find(handle));
		sro_dispatch(SMC_RMI_OP_CANCEL, tracking_region_sro_handler, &res);
		(void)sro_ctx_seal();
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(count == 0U ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		CHECK_TRUE(tracking_region_transition_pending(tr));
		if (count != 0U) {
			CHECK_TRUE(sro_ctx_find(handle));
			sro_mem_reclaim(list_pa, 1UL, tracking_region_sro_handler, &res);
			(void)sro_ctx_seal();
			CHECK_EQUAL(1UL, res.x[1]);
			CHECK_EQUAL(donor, RMI_ADDR_RDESC_4K_GET_ADDR(*(unsigned long *)list_pa));
			CHECK_EQUAL(RMI_OP_MEM_UNDELEGATED,
				    EXTRACT(RMI_ADDR_RDESC_4K_ST, *(unsigned long *)list_pa));
		}
		CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_TRUE(tracking_region_transition_pending(tr));
		CHECK_TRUE(sro_ctx_find(handle));
		sro_dispatch(SMC_RMI_OP_CONTINUE, tracking_region_sro_handler, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		sro_ctx_release();
		CHECK_FALSE(tracking_region_transition_pending(tr));
		CHECK_EQUAL(trs_none, tracking_region_get_state(tr));
		CHECK_TRUE(sro_ctx_is_idle());
		for (size_t i = 0U; i < metadata_count; i++) {
			CHECK_FALSE(tracking_region_page_is_mapped(metadata_va[i]));
		}
	}
	for (size_t i = 0U; i < metadata_count; i++) {
		if (boot_pa[i] != 0UL) {
			CHECK_EQUAL(0, tracking_region_page_populate(metadata_va[i], boot_pa[i]));
		}
	}
}
