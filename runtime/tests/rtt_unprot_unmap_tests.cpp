/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

#include "rtt_test_helpers.h"

extern "C" {
#include <sro_context.h>
}

/* The reported range lies in the unprotected half of a 33-bit IPA space. */
#define UNPROT_UNMAP_BASE	0x180400000UL
#define UNPROT_UNMAP_TOP		0x180410000UL

/*
 * Each test creates a Realm with a 33-bit IPA space, a level-1 root RTT and
 * a level-2 RTT covering UNPROT_UNMAP_BASE. The unprotected entries start
 * unmapped; tests that need a live mapping install one level-2 NS block.
 */
TEST_GROUP(rtt_unprot_unmap_tests) {
	struct test_rtt_ctx ctx;

	TEST_SETUP()
	{
		struct rmi_test_realm realm;
		struct rmi_realm_params *params;
		struct smc_result res = {};

		test_helpers_init();
		test_helpers_rmm_start(false);
		reset_granule_allocation();
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		ctx = {};

		rmi_test_realm_prepare(&realm, allocate_rtt_granules);
		params = (struct rmi_realm_params *)realm.params;
		params->s2sz = 33U;
		params->rtt_level_start = 1L;
		rmi_test_realm_create(&realm);
		ctx.rd = realm.rd;
		ctx.rtt_l1 = realm.rtt;
		ctx.rtt_l2 = reserve_delegated_granules(1U);
		smc_rtt_create(ctx.rd, ctx.rtt_l2,
			       round_down(UNPROT_UNMAP_BASE, XLAT_BLOCK_SIZE(1)),
			       2UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	}
};

static void map_l2_block(const struct test_rtt_ctx *ctx, unsigned long ipa)
{
	struct smc_result res = {};
	unsigned long desc =
		INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_BLOCK_L2) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, 1UL) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, TEST_NS_PA >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);

	smc_rtt_unprot_map(ctx->rd, ipa, ipa + TEST_L2_BLOCK_SIZE,
			   make_map_flags(RMI_ADDR_TYPE_SINGLE, 0UL, 0UL),
			   desc, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_ipa_mapped_ns_to_pa(ctx, ipa, TEST_NS_PA, 2L);
}

static void expect_empty_unmap_result(struct smc_result res, unsigned long top)
{
	res = sro_complete_operation(res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(top, res.x[1]);
	CHECK_EQUAL(0UL, res.x[2]);
	CHECK_EQUAL(0UL, res.x[3]);
}

/*
 * TC1: Accept a partial empty block in every output address mode.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that mapping-size alignment is required only for live mappings,
 *   including when SINGLE or LIST output is requested.
 *
 * Method:
 *   Unmap the 64KB range [UNPROT_UNMAP_BASE, UNPROT_UNMAP_TOP) within an
 *   empty level-2 entry using NONE, SINGLE and LIST modes. Supply a valid
 *   one-entry output list for LIST mode and complete any staged operation.
 *
 * Expected results:
 *   Every call returns RMI_SUCCESS with x[1] equal to UNPROT_UNMAP_TOP.
 *   Both x[2] and x[3] are zero because no mapping is removed.
 */
TEST(rtt_unprot_unmap_tests, reported_empty_range_returns_success)
{
	const unsigned long types[] = {
		RMI_ADDR_TYPE_NONE, RMI_ADDR_TYPE_SINGLE, RMI_ADDR_TYPE_LIST
	};

	for (unsigned long type : types) {
		struct smc_result res = {};
		unsigned long count = (type == RMI_ADDR_TYPE_LIST) ? 1UL : 0UL;
		uintptr_t list = (count != 0UL) ? reserve_list_granule() : 0UL;

		smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE, UNPROT_UNMAP_TOP,
				     make_unmap_flags(type, count), list, &res);
		expect_empty_unmap_result(res, UNPROT_UNMAP_TOP);
	}
}

/*
 * TC2: Skip empty entries with a base and top inside their blocks.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that a range spanning two empty level-2 entries need only be
 *   Granule-aligned at each end.
 *
 * Method:
 *   Start one Granule after UNPROT_UNMAP_BASE and request a 2MB range in
 *   NONE mode. Both ends lie inside empty level-2 entries. Complete any
 *   staged operation before checking the result.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with x[1] equal to the requested top.
 *   Both x[2] and x[3] are zero.
 */
TEST(rtt_unprot_unmap_tests, empty_entries_allow_unaligned_base_and_top)
{
	struct smc_result res = {};
	unsigned long base = UNPROT_UNMAP_BASE + GRANULE_SIZE;
	unsigned long top = base + TEST_L2_BLOCK_SIZE;

	smc_rtt_unprot_unmap(ctx.rd, base, top,
			     make_unmap_flags_none(), 0UL, &res);
	expect_empty_unmap_result(res, top);
}

/*
 * TC3: Accept a partial empty level-1 entry without a level-2 table.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that skipping a partial non-live entry also works when the RTT
 *   walk stops at level 1.
 *
 * Method:
 *   Select a 64KB range one level-1 block beyond UNPROT_UNMAP_BASE, where
 *   no level-2 table exists. Check that the walk stops at level 1, then
 *   unmap the range in NONE mode and complete any staged operation.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with x[1] equal to the requested top.
 *   Both x[2] and x[3] are zero.
 */
TEST(rtt_unprot_unmap_tests, partial_non_live_l1_entry_returns_success)
{
	struct smc_result res = {};
	unsigned long base = UNPROT_UNMAP_BASE + TEST_L1_BLOCK_SIZE;
	unsigned long top = base + (UNPROT_UNMAP_TOP - UNPROT_UNMAP_BASE);

	expect_rtt_hierarchy_valid(&ctx, base, 1L);
	smc_rtt_unprot_unmap(ctx.rd, base, top,
			     make_unmap_flags_none(), 0UL, &res);
	expect_empty_unmap_result(res, top);
}

/*
 * TC4: Reject an unmap starting inside a live level-2 block.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that accepting partial empty entries does not relax the base
 *   alignment requirement for a live mapping.
 *
 * Method:
 *   Map a level-2 NS block at UNPROT_UNMAP_BASE to TEST_NS_PA. Request a
 *   2MB unmap in NONE mode starting one Granule into the mapped block.
 *
 * Expected results:
 *   The call returns RMI_ERROR_RTT with error level 2. The original
 *   level-2 mapping to TEST_NS_PA remains intact.
 */
TEST(rtt_unprot_unmap_tests, mapped_block_rejects_unaligned_base)
{
	struct smc_result res = {};
	unsigned long base = UNPROT_UNMAP_BASE + GRANULE_SIZE;
	return_code_t rc;

	map_l2_block(&ctx, UNPROT_UNMAP_BASE);
	smc_rtt_unprot_unmap(ctx.rd, base, base + TEST_L2_BLOCK_SIZE,
			     make_unmap_flags_none(), 0UL, &res);

	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_RTT, rc.status);
	CHECK_EQUAL(2U, rc.data.level.level);
	expect_ipa_mapped_ns_to_pa(&ctx, UNPROT_UNMAP_BASE, TEST_NS_PA, 2L);
}

/*
 * TC5: Reject a range that covers only part of a live level-2 block.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that a live mapping must fit entirely within the requested
 *   range, even when the base is aligned to its block size.
 *
 * Method:
 *   Map a level-2 NS block at UNPROT_UNMAP_BASE to TEST_NS_PA. Request
 *   only the first 64KB of that 2MB block in NONE mode.
 *
 * Expected results:
 *   The call returns RMI_ERROR_RTT with error level 2. The original
 *   level-2 mapping to TEST_NS_PA remains intact.
 */
TEST(rtt_unprot_unmap_tests, mapped_block_rejects_short_range)
{
	struct smc_result res = {};
	return_code_t rc;

	map_l2_block(&ctx, UNPROT_UNMAP_BASE);
	smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE, UNPROT_UNMAP_TOP,
			     make_unmap_flags_none(), 0UL, &res);

	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_RTT, rc.status);
	CHECK_EQUAL(2U, rc.data.level.level);
	expect_ipa_mapped_ns_to_pa(&ctx, UNPROT_UNMAP_BASE, TEST_NS_PA, 2L);
}

/*
 * TC6: Report empty-prefix progress before a partial live block.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that skipping an empty prefix counts as progress, while a
 *   subsequent live mapping must still fit entirely within the range.
 *
 * Method:
 *   Map the next level-2 block after UNPROT_UNMAP_BASE to TEST_NS_PA.
 *   Start one Granule into the preceding empty block and end one Granule
 *   into the mapped block. Use SINGLE mode and complete any staged work.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with x[1] at the mapped block's base.
 *   Both x[2] and x[3] are zero. The level-2 mapping to TEST_NS_PA remains
 *   intact so the host can retry from the reported boundary.
 */
TEST(rtt_unprot_unmap_tests, empty_prefix_stops_before_partial_mapped_block)
{
	struct smc_result res = {};
	unsigned long mapped_ipa = UNPROT_UNMAP_BASE + TEST_L2_BLOCK_SIZE;

	map_l2_block(&ctx, mapped_ipa);
	smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE + GRANULE_SIZE,
			     mapped_ipa + GRANULE_SIZE,
			     make_unmap_flags_single(), 0UL, &res);

	expect_empty_unmap_result(res, mapped_ipa);
	expect_ipa_mapped_ns_to_pa(&ctx, mapped_ipa, TEST_NS_PA, 2L);
}

/*
 * TC7: Preserve a live block at the exclusive end of an empty range.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that skipping an empty entry stops at the requested top and
 *   does not process a mapping immediately beyond the range.
 *
 * Method:
 *   Map the next level-2 block after UNPROT_UNMAP_BASE to TEST_NS_PA.
 *   Unmap from one Granule into the preceding empty block up to the
 *   mapped block's base in NONE mode. Complete any staged operation.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with x[1] equal to the requested top.
 *   Both x[2] and x[3] are zero. The following level-2 mapping to
 *   TEST_NS_PA remains intact.
 */
TEST(rtt_unprot_unmap_tests, empty_range_stops_at_top_before_mapped_block)
{
	struct smc_result res = {};
	unsigned long mapped_ipa = UNPROT_UNMAP_BASE + TEST_L2_BLOCK_SIZE;

	map_l2_block(&ctx, mapped_ipa);
	smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE + GRANULE_SIZE,
			     mapped_ipa, make_unmap_flags_none(), 0UL, &res);

	expect_empty_unmap_result(res, mapped_ipa);
	expect_ipa_mapped_ns_to_pa(&ctx, mapped_ipa, TEST_NS_PA, 2L);
}

/*
 * TC8: Unmap a full live block after a partial empty entry.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap().
 *
 * Aim:
 *   Verify that a base inside an empty entry does not prevent unmapping
 *   a fully covered live block later in the same leaf table.
 *
 * Method:
 *   Map the next level-2 block after UNPROT_UNMAP_BASE to TEST_NS_PA.
 *   Start one Granule into the preceding empty block and end immediately
 *   after the mapped block. Use SINGLE mode and complete any staged work.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with x[1] equal to the requested top.
 *   The descriptor in x[2] contains TEST_NS_PA, count 1 and size
 *   RMI_BLOCK_L2; x[3] is zero. The mapped entry becomes unassigned NS.
 */
TEST(rtt_unprot_unmap_tests, unaligned_empty_prefix_before_full_mapped_block)
{
	struct smc_result res = {};
	unsigned long mapped_ipa = UNPROT_UNMAP_BASE + TEST_L2_BLOCK_SIZE;
	unsigned long top = mapped_ipa + TEST_L2_BLOCK_SIZE;

	map_l2_block(&ctx, mapped_ipa);
	smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE + GRANULE_SIZE,
			     top, make_unmap_flags_single(), 0UL, &res);
	res = sro_complete_operation(res);

	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(top, res.x[1]);
	CHECK_EQUAL(TEST_NS_PA, decode_single_oaddr_pa(res.x[2]));
	CHECK_EQUAL(1UL, EXTRACT(RMI_ADDR_RDESC_4K_CNT, res.x[2]));
	CHECK_EQUAL(RMI_BLOCK_L2, EXTRACT(RMI_ADDR_RDESC_4K_SZ, res.x[2]));
	CHECK_EQUAL(0UL, res.x[3]);
	expect_ipa_unmapped_ns(&ctx, mapped_ipa);
}

#ifdef RMM_RTT_MAP_UNMAP_CHECK_ISR_EL1
static unsigned long observed_leaf_base_ipa;

/* Capture the TLBI coordinates and inject one IRQ before deferred work. */
static u_register_t unmap_isr_read(u_register_t *reg)
{
	u_register_t value = *reg;

	observed_leaf_base_ipa = my_sro_ctx()->unmap_ctx.leaf_base_ipa;
	*reg = 0UL;
	return value;
}

static void unmap_isr_write(u_register_t value, u_register_t *reg)
{
	*reg = value;
}

/*
 * TC9: Resume deferred unmap work after a partial empty entry.
 *
 * Public APIs tested:
 *   smc_rtt_unprot_unmap(), smc_op_continue().
 *
 * Aim:
 *   Verify that deferred work retains the correct leaf-table IPA base
 *   when the request starts inside an empty level-2 entry.
 *
 * Method:
 *   With RMM_RTT_MAP_UNMAP_CHECK_ISR_EL1 enabled, map the next level-2
 *   block after UNPROT_UNMAP_BASE to TEST_NS_PA. Install an ISR_EL1
 *   callback that captures leaf_base_ipa, reports one pending IRQ and
 *   clears it. Unmap in SINGLE mode from one Granule into the preceding
 *   empty block through the full mapped block. Inspect the yielded
 *   state, then resume through sro_complete_operation().
 *
 * Expected results:
 *   The initial call returns RMI_INCOMPLETE. The captured leaf_base_ipa
 *   equals UNPROT_UNMAP_BASE rounded down to a 1GB boundary, and the
 *   mapped entry has both drain-pending and TLBI-pending markers set.
 *   Completion returns RMI_SUCCESS with x[1] equal to the requested top
 *   and TEST_NS_PA in the x[2] descriptor. Both markers are cleared and
 *   the entry is unassigned NS.
 */
TEST(rtt_unprot_unmap_tests, deferred_unmap_after_unaligned_empty_prefix)
{
	struct smc_result res = {};
	unsigned long mapped_ipa = UNPROT_UNMAP_BASE + TEST_L2_BLOCK_SIZE;
	unsigned long top = mapped_ipa + TEST_L2_BLOCK_SIZE;
	unsigned long s2tte;
	long level;
	int ret;

	map_l2_block(&ctx, mapped_ipa);
	observed_leaf_base_ipa = ~0UL;
	ret = host_util_set_sysreg_cb("isr_el1", unmap_isr_read,
				      unmap_isr_write, 1UL);
	CHECK_EQUAL(0, ret);
	smc_rtt_unprot_unmap(ctx.rd, UNPROT_UNMAP_BASE + GRANULE_SIZE,
			     top, make_unmap_flags_single(), 0UL, &res);

	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(round_down(UNPROT_UNMAP_BASE, TEST_L1_BLOCK_SIZE),
		    observed_leaf_base_ipa);
	CHECK_TRUE(read_ipa_s2tte(&ctx, mapped_ipa, &s2tte, &level));
	CHECK_TRUE(s2tte_drain_pending(s2tte));
	CHECK_TRUE(s2tte_tlbi_pending(s2tte));

	res = sro_complete_operation(res);

	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(top, res.x[1]);
	CHECK_EQUAL(TEST_NS_PA, decode_single_oaddr_pa(res.x[2]));
	CHECK_TRUE(read_ipa_s2tte(&ctx, mapped_ipa, &s2tte, &level));
	CHECK_FALSE(s2tte_drain_pending(s2tte));
	CHECK_FALSE(s2tte_tlbi_pending(s2tte));
	expect_ipa_unmapped_ns(&ctx, mapped_ipa);
}
#endif
