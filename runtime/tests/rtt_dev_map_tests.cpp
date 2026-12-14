/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include "rtt_data_test_helpers.h"

extern "C" {
#include <dev.h>
#include <dev_granule.h>
}

/* Check the state of the device granule at pa. */
static void expect_dev_granule_state(uintptr_t pa, unsigned char state)
{
	struct dev_granule *g;
	enum dev_coh_type type;
	unsigned long size;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_active_dev_granule(pa, state, &g, &type, &size));
	dev_granule_unlock(g);
}

TEST_GROUP(rtt_dev_map_tests) {
	struct test_data_ctx ctx;
	uintptr_t vdev_pa;

	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		CHECK_TRUE(create_data_rtt_ctx(&ctx));
		vdev_pa = reserve_delegated_granules(1U);
	}

	/*
	 * Attach the test VDEV to the Realm. Give it one page at pa and a
	 * second range [second, end). The test controls the gap between them.
	 */
	void set_vdev_ranges(uintptr_t pa, uintptr_t second, uintptr_t end) const
	{
		struct granule *g = tr_find_fine_granule(vdev_pa);
		struct vdev *vd;

		granule_lock(g, GRANULE_STATE_DELEGATED);
		vd = (struct vdev *)buffer_granule_map(g, SLOT_VDEV);
		vd->g_rd = tr_find_fine_granule(ctx.rd);
		vd->num_addr_range = 2UL;
		vd->addr_range[0].base = pa;
		vd->addr_range[0].top = pa + GRANULE_SIZE;
		vd->addr_range[1].base = second;
		vd->addr_range[1].top = end;
		buffer_unmap(vd);
		granule_unlock_transition(g, GRANULE_STATE_VDEV);
	}

	/*
	 * Delegate the requested number of device pages starting at pa.
	 * Map them with desc across two adjacent VDEV ranges. Check out_top,
	 * each L3 output PA and the MAPPED state of each device granule.
	 */
	void check_map(uintptr_t pa, unsigned int pages, unsigned long desc) const
	{
		struct smc_result res = {};
		unsigned long size = (unsigned long)pages * GRANULE_SIZE;
		struct s2tt_context s2_ctx;

		set_vdev_ranges(pa, pa + GRANULE_SIZE, pa + size);
		rmi_test_delegate(pa, pages);
		smc_rtt_dev_map(ctx.rd, vdev_pa, TEST_DATA_IPA_BASE, TEST_DATA_IPA_BASE + size,
				make_data_map_flags(RMI_ADDR_TYPE_SINGLE), desc, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		CHECK_EQUAL(TEST_DATA_IPA_BASE + size, res.x[1]);
		init_data_s2_ctx(&ctx, &s2_ctx);
		for (unsigned long off = 0UL; off < size; off += GRANULE_SIZE) {
			unsigned long entry;
			long level;

			expect_dev_granule_state(pa + off, DEV_GRANULE_STATE_MAPPED);
			CHECK_TRUE(read_data_ipa_s2tte(&ctx, TEST_DATA_IPA_BASE + off,
						       &entry, &level));
			CHECK_EQUAL(S2TT_PAGE_LEVEL, level);
			CHECK_TRUE(s2tte_is_assigned_dev_empty(&s2_ctx, entry, level));
			CHECK_EQUAL(pa + off, s2tte_pa(&s2_ctx, entry, level));
		}
	}
};

/*
 * TC1: Map device pages across adjacent VDEV ranges.
 *
 * Public APIs tested:
 *   smc_rtt_dev_map().
 *
 * Aim:
 *   Check the L3 entries and device granule states on both sides of a VDEV
 *   range boundary.
 *
 * Method:
 *   Use two adjacent VDEV ranges. Map one aligned 2 MiB block if the host
 *   device bank can hold it. Otherwise, map two 4 KiB pages.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS with out_top at the end of the range. Each L3
 *   entry maps the expected device PA with RIPAS EMPTY. Each device granule
 *   enters MAPPED state.
 */
TEST(rtt_dev_map_tests, maps_device_range_through_existing_l3_table)
{
	uintptr_t bank = host_util_get_dev_granule_base();
	uintptr_t aligned = round_up(bank, TEST_DATA_L2_BLOCK_SIZE);

	if (aligned + TEST_DATA_L2_BLOCK_SIZE <= bank + HOST_NCOH_DEV_SIZE) {
		check_map(aligned, S2TTES_PER_S2TT, make_data_map_desc(1UL, aligned, RMI_BLOCK_L2));
	} else {
		check_map(bank, 2U, make_data_map_desc(2UL, bank));
	}
}

/*
 * TC2: Reject a device mapping that crosses a VDEV range gap.
 *
 * Public APIs tested:
 *   smc_rtt_dev_map().
 *
 * Aim:
 *   Check that the command detects the gap before mapping the first page.
 *
 * Method:
 *   Delegate three pages. Give the VDEV the first and third pages, then
 *   request a mapping for all three.
 *
 * Expected results:
 *   The call returns RMI_ERROR_INPUT. The first device granule stays
 *   DELEGATED.
 */
TEST(rtt_dev_map_tests, gap_in_vdev_ranges_rejects_request_before_first_mapping)
{
	uintptr_t pa = host_util_get_dev_granule_base();
	struct smc_result res = {};

	set_vdev_ranges(pa, pa + 2UL * GRANULE_SIZE, pa + 3UL * GRANULE_SIZE);
	rmi_test_delegate(pa, 3U);
	smc_rtt_dev_map(ctx.rd, vdev_pa, TEST_DATA_IPA_BASE,
			TEST_DATA_IPA_BASE + 3UL * GRANULE_SIZE,
			make_data_map_flags(RMI_ADDR_TYPE_SINGLE),
			make_data_map_desc(3UL, pa), &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_dev_granule_state(pa, DEV_GRANULE_STATE_DELEGATED);
}

/*
 * TC3: Report the L3 level for a device mapping over RAM.
 *
 * Public APIs tested:
 *   smc_rtt_dev_map().
 *
 * Aim:
 *   Check which level the command reports when the first page has RIPAS RAM.
 *
 * Method:
 *   Set RIPAS to RAM on the first L3 page. Give the VDEV the full PA range and
 *   request a 2 MiB mapping with one descriptor.
 *
 * Expected results:
 *   The call returns RMI_ERROR_RTT with level 3.
 */
TEST(rtt_dev_map_tests, l2_descriptor_reports_ripas_ram_at_level_three)
{
	uintptr_t pa = TEST_NS_PA;
	struct smc_result res = {};

	CHECK_TRUE(init_ripas_range(&ctx, TEST_DATA_IPA_BASE, TEST_DATA_PAGE_TOP));
	set_vdev_ranges(pa, pa + GRANULE_SIZE, pa + TEST_DATA_L2_BLOCK_SIZE);
	smc_rtt_dev_map(ctx.rd, vdev_pa, TEST_DATA_IPA_BASE, TEST_DATA_L2_BLOCK_TOP,
			make_data_map_flags(RMI_ADDR_TYPE_SINGLE),
			make_data_map_desc(1UL, pa, RMI_BLOCK_L2), &res);
	CHECK_EQUAL(pack_return_code_level(RMI_ERROR_RTT, 3U), res.x[0]);
}

/*
 * TC4: Fill a hole between two matching device mappings.
 *
 * Public APIs tested:
 *   smc_rtt_dev_map().
 *
 * Aim:
 *   Count matching pages as progress and preserve their RIPAS and permissions.
 *
 * Method:
 *   Map the first and third pages. Set the third entry to RIPAS DEV.
 *   Map the full three-page range twice.
 *
 * Expected results:
 *   Both range calls return RMI_SUCCESS with out_top at the end. The middle
 *   page maps its expected PA. The other entries keep their original values.
 *   Only the new mapping adds a reference to the L3 table.
 */
TEST(rtt_dev_map_tests, matching_entries_around_a_hole)
{
	struct smc_result res = {};
	struct s2tt_context s2_ctx;
	const uintptr_t pa = host_util_get_dev_granule_base();
	const unsigned long ipa = TEST_DATA_IPA_BASE;
	const unsigned long last = 2UL * GRANULE_SIZE;
	const unsigned long top = ipa + 3UL * GRANULE_SIZE;
	const unsigned long flags = make_data_map_flags(RMI_ADDR_TYPE_SINGLE);
	struct granule *leaf = tr_find_fine_granule(ctx.rtt_l3);

	set_vdev_ranges(pa, pa + GRANULE_SIZE, pa + 3UL * GRANULE_SIZE);
	rmi_test_delegate(pa, 3U);
	smc_rtt_dev_map(ctx.rd, vdev_pa, ipa, ipa + GRANULE_SIZE,
			flags, make_data_map_desc(1UL, pa), &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_rtt_dev_map(ctx.rd, vdev_pa, ipa + last, top,
			flags, make_data_map_desc(1UL, pa + last), &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(install_assigned_dev_mapping(&ctx, ipa + last, pa + last, S2TT_PAGE_LEVEL));
	unsigned long first_entry = read_data_ipa_raw_s2tte(&ctx, ipa);
	unsigned long last_entry = read_data_ipa_raw_s2tte(&ctx, ipa + last);
	unsigned long refs = granule_refcount_read(leaf);

	init_data_s2_ctx(&ctx, &s2_ctx);

	for (unsigned int attempt = 0U; attempt < 2U; attempt++) {
		smc_rtt_dev_map(ctx.rd, vdev_pa, ipa, top, flags,
				make_data_map_desc(3UL, pa), &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		CHECK_EQUAL(top, res.x[1]);
		CHECK_EQUAL(first_entry, read_data_ipa_raw_s2tte(&ctx, ipa));
		CHECK_EQUAL(last_entry, read_data_ipa_raw_s2tte(&ctx, ipa + last));
		unsigned long middle = read_data_ipa_raw_s2tte(&ctx, ipa + GRANULE_SIZE);

		CHECK_TRUE(s2tte_is_assigned_dev_empty(&s2_ctx, middle, S2TT_PAGE_LEVEL));
		CHECK_EQUAL(pa + GRANULE_SIZE, s2tte_pa(&s2_ctx, middle, S2TT_PAGE_LEVEL));
		expect_dev_granule_state(pa + GRANULE_SIZE, DEV_GRANULE_STATE_MAPPED);
		CHECK_EQUAL(refs + 1UL, granule_refcount_read(leaf));
	}
}

/*
 * TC5: Stop at a device mapping with a different PA.
 *
 * Public APIs tested:
 *   smc_rtt_dev_map().
 *
 * Aim:
 *   Check the progress address and error level for a conflicting mapping.
 *
 * Method:
 *   Map the second IPA to a different device PA. Map both pages, then
 *   retry at the IPA returned in out_top.
 *
 * Expected results:
 *   The first range call returns RMI_SUCCESS with out_top at the second
 *   page. The retry returns RMI_ERROR_RTT at L3. The second page keeps
 *   its original mapping and the requested granule stays DELEGATED.
 */
TEST(rtt_dev_map_tests, conflicting_pa_stops_range)
{
	struct smc_result res = {};
	const uintptr_t pa = host_util_get_dev_granule_base();
	const unsigned long ipa = TEST_DATA_IPA_BASE;
	const unsigned long second = ipa + GRANULE_SIZE;
	const unsigned long top = second + GRANULE_SIZE;
	const unsigned long flags = make_data_map_flags(RMI_ADDR_TYPE_SINGLE);

	set_vdev_ranges(pa, pa + GRANULE_SIZE, pa + 3UL * GRANULE_SIZE);
	rmi_test_delegate(pa, 3U);
	smc_rtt_dev_map(ctx.rd, vdev_pa, second, top, flags,
			make_data_map_desc(1UL, pa + 2UL * GRANULE_SIZE), &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	unsigned long original = read_data_ipa_raw_s2tte(&ctx, second);

	smc_rtt_dev_map(ctx.rd, vdev_pa, ipa, top, flags, make_data_map_desc(2UL, pa), &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(second, res.x[1]);
	smc_rtt_dev_map(ctx.rd, vdev_pa, res.x[1], top, flags,
			make_data_map_desc(1UL, pa + GRANULE_SIZE), &res);
	CHECK_EQUAL(pack_return_code_level(RMI_ERROR_RTT, 3U), res.x[0]);
	CHECK_EQUAL(original, read_data_ipa_raw_s2tte(&ctx, second));
	expect_dev_granule_state(pa + GRANULE_SIZE, DEV_GRANULE_STATE_DELEGATED);
}
