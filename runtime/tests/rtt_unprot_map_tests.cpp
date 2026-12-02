/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include "rtt_test_helpers.h"

TEST_GROUP(rtt_unprot_map_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
	}
};

/*
 * Encode one undelegated block at pa. The size argument is the RMI block
 * size encoding. Return the descriptor for the unprotected map command.
 */
static unsigned long ns_range(unsigned long pa, unsigned long size)
{
	return INPLACE(RMI_ADDR_RDESC_4K_ADDR, pa >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, 1UL) |
	       INPLACE(RMI_ADDR_RDESC_4K_SZ, size) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);
}

/*
 * Map the IPA range [base, top) in the test Realm with one PA descriptor.
 * Store the command result in res so the test can check status and progress.
 */
static void map_ns_range(const struct test_rtt_ctx *ctx, unsigned long base,
			 unsigned long top, unsigned long pa, unsigned long size,
			 struct smc_result *res)
{
	smc_rtt_unprot_map(ctx->rd, base, top,
			   make_map_flags(RMI_ADDR_TYPE_SINGLE, 0UL, 0UL),
			   ns_range(pa, size), res);
}

/*
 * TC1: Map a 2 MiB unprotected range through an existing L3 table.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_map().
 *
 * Aim:
 *   Check that one PA descriptor supplies all 512 L3 entries.
 *
 * Method:
 *   Create an empty L3 table. Request a 2 MiB mapping with one descriptor
 *   starting at TEST_NS_PA.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with out_top at the end of the range. All 512
 *   L3 pages map consecutive PAs starting at TEST_NS_PA.
 */
TEST(rtt_unprot_map_tests, l2_descriptor_maps_existing_l3_table)
{
	struct test_rtt_ctx ctx;
	struct smc_result res = {};
	unsigned long top = TEST_PAGE_BASE + TEST_L2_BLOCK_SIZE;

	CHECK_TRUE(create_rtt_tree_ctx(&ctx));
	map_ns_range(&ctx, TEST_PAGE_BASE, top, TEST_NS_PA, RMI_BLOCK_L2, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(top, res.x[1]);
	for (unsigned long offset = 0UL; offset < TEST_L2_BLOCK_SIZE; offset += GRANULE_SIZE) {
		expect_ipa_mapped_ns_to_pa(&ctx, TEST_PAGE_BASE + offset,
					   TEST_NS_PA + offset, S2TT_PAGE_LEVEL);
	}
}

/*
 * TC2: Stop at an L3 page that maps a different PA.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_map().
 *
 * Aim:
 *   Check partial progress when the second page conflicts with the request.
 *
 * Method:
 *   Map the second page to TEST_NS_PA_ALT. Then request a 2 MiB mapping
 *   starting at TEST_NS_PA.
 *
 * Expected results:
 *   The range call returns RMI_SUCCESS and maps the first page. out_top equals
 *   the IPA of the second page. That page keeps its original PA. The third
 *   page stays unmapped.
 */
TEST(rtt_unprot_map_tests, l2_descriptor_stops_at_conflicting_l3_page)
{
	struct test_rtt_ctx ctx;
	struct smc_result res = {};
	unsigned long conflict = TEST_PAGE_BASE + GRANULE_SIZE;

	CHECK_TRUE(create_rtt_tree_ctx(&ctx));
	map_ns_range(&ctx, conflict, conflict + GRANULE_SIZE, TEST_NS_PA_ALT, RMI_PAGE_L3, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	map_ns_range(&ctx, TEST_PAGE_BASE, TEST_PAGE_BASE + TEST_L2_BLOCK_SIZE,
		     TEST_NS_PA, RMI_BLOCK_L2, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(conflict, res.x[1]);
	expect_ipa_mapped_ns_to_pa(&ctx, TEST_PAGE_BASE, TEST_NS_PA, S2TT_PAGE_LEVEL);
	expect_ipa_mapped_ns_to_pa(&ctx, conflict, TEST_NS_PA_ALT, S2TT_PAGE_LEVEL);
	expect_ipa_unmapped_ns(&ctx, conflict + GRANULE_SIZE);
}

/*
 * TC3: Use the block size of an existing L2 entry.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_map().
 *
 * Aim:
 *   Check the minimum IPA range that can fill an empty L2 entry.
 *
 * Method:
 *   Request a 4 KiB mapping at the block base. Retry at the same IPA with a 2
 *   MiB descriptor and range.
 *
 * Expected results:
 *   The first call returns RMI_ERROR_RTT at L2 and leaves the entry unmapped.
 *   The retry returns RMI_SUCCESS, maps an L2 block at TEST_NS_PA and sets
 *   out_top to the end of the block.
 */
TEST(rtt_unprot_map_tests, map_size_follows_existing_l2_entry)
{
	struct test_rtt_ctx ctx;
	struct smc_result res = {};

	CHECK_TRUE(create_rtt_tree_ctx(&ctx));
	map_ns_range(&ctx, TEST_L2_BLOCK_BASE, TEST_L2_BLOCK_BASE + GRANULE_SIZE,
		     TEST_NS_PA, RMI_PAGE_L3, &res);
	CHECK_EQUAL(pack_return_code_level(RMI_ERROR_RTT, 2U), res.x[0]);
	expect_ipa_unmapped_ns(&ctx, TEST_L2_BLOCK_BASE);

	map_ns_range(&ctx, TEST_L2_BLOCK_BASE, TEST_L2_BLOCK_TOP,
		     TEST_NS_PA, RMI_BLOCK_L2, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(TEST_L2_BLOCK_TOP, res.x[1]);
	expect_ipa_mapped_ns_to_pa(&ctx, TEST_L2_BLOCK_BASE, TEST_NS_PA, 2L);
}

/*
 * TC4: Stop a mixed descriptor list at the L3 table boundary.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_map().
 *
 * Aim:
 *   Check that an empty descriptor consumes no IPA space and that progress
 *   stops at the end of the table.
 *
 * Method:
 *   Start three pages before the boundary. Supply a 4 KiB descriptor
 *   and a 2 MiB descriptor. Put an empty slot before each descriptor.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with out_top at the boundary. The 4 KiB
 *   descriptor supplies one page and the 2 MiB descriptor supplies two.
 *   The page at the boundary stays unmapped.
 */
TEST(rtt_unprot_map_tests, mixed_descriptor_list_stops_at_l3_table_boundary)
{
	struct test_rtt_ctx ctx;
	struct smc_result res = {};
	unsigned long end = TEST_PAGE_BASE + TEST_L2_BLOCK_SIZE;
	unsigned long base = end - 3UL * GRANULE_SIZE;
	unsigned long list[] = {0UL, ns_range(TEST_NS_PA_ALT, RMI_PAGE_L3),
				0UL,
				ns_range(TEST_NS_PA, RMI_BLOCK_L2)};
	uintptr_t list_pa = reserve_list_granule();

	CHECK_TRUE(create_rtt_tree_ctx(&ctx));
	CHECK_TRUE(ns_buffer_write_addr(SLOT_NS, list_pa, 0U, sizeof(list), list));
	smc_rtt_unprot_map(ctx.rd, base, base + GRANULE_SIZE + TEST_L2_BLOCK_SIZE,
			   make_map_flags_with_list_count(RMI_ADDR_TYPE_LIST, ARRAY_SIZE(list),
							  0UL, 0UL),
			   list_pa, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(end, res.x[1]);
	expect_ipa_mapped_ns_to_pa(&ctx, base, TEST_NS_PA_ALT, S2TT_PAGE_LEVEL);
	expect_ipa_mapped_ns_to_pa(&ctx, base + GRANULE_SIZE, TEST_NS_PA, S2TT_PAGE_LEVEL);
	expect_ipa_mapped_ns_to_pa(&ctx, end - GRANULE_SIZE,
				   TEST_NS_PA + GRANULE_SIZE, S2TT_PAGE_LEVEL);
	expect_ipa_unmapped_ns(&ctx, end);
}
