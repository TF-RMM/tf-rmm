/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <arch_features.h>
#include <firme.h>
#include <gpt_geometry.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <test_helpers.h>
#include <tracking_region.h>
#include <utils_def.h>
}

/* At the default PAR size this is Kohei Enju's reported layout (21 October 2026). */
#define TEST_L0GPTSZ		(1UL << (30UL + RMM_EL3_COMPAT_L0GPTSZ))
#define TEST_PAR_BASE		round_down(TEST_RAM_BASE, TEST_L0GPTSZ)
#define TEST_RAM_BASE		UL(0x800dc400000)
/* Keep a full RAM-backed PAR after the leading hole for every configured size. */
#define TEST_RAM_TOP		MAX(round_up(UL(0x83000000000), TEST_L0GPTSZ),	\
				    TEST_PAR_BASE + 2UL * TEST_L0GPTSZ)
#define TEST_PAR_TOP		(TEST_PAR_BASE + TEST_L0GPTSZ)
#define TEST_DEV_PAR_BASE	TEST_L0GPTSZ
#define TEST_DEV_BASE		(TEST_DEV_PAR_BASE + TEST_L0GPTSZ - GRANULE_SIZE)
#define TEST_SMALL_RAM_BASE	(TEST_RAM_TOP + TEST_L0GPTSZ)

/*
 * DEN0137 2.0-bet3 A2.3.9.1 defines a PAR as the range covered by one
 * L0GPT entry. Platform-reserved means that memory in the PAR is not
 * delegable; B4.5.7 queries the PAR's GPT allocation state.
 * This fixture uses the boot-manifest fallback. INFO reports one PAR
 * per call. A PAR containing any RAM or device memory is platform-managed.
 * A PAR containing only holes is reserved.
 *
 * Install the reported memory bank through the real tracking-index code.
 * Neither the GPT handler nor the memory-category lookup is mocked. Only
 * metadata VA is reserved: none of the reported physical addresses is
 * dereferenced or needs backing on the development host. Querying GPT state
 * does not require tracking activation (A2.3.9.1 RYCFKS/XBJLCS).
 *
 * All cases share one synthetic tracking layout in the group's CTest process.
 * They only query it, so no reset is needed between cases. Do not combine this
 * group with tests which boot the normal host platform in the same process.
 */
TEST_GROUP(gpt_info_tests) {

	u_register_t saved_mmfr0;

	TEST_SETUP()
	{
		static unsigned char tracking_data[TRACKING_REGION_DATA_SIZE]
			__aligned(GRANULE_SIZE);
		static const struct plat_memory_bank ram[] = {
			{TEST_RAM_BASE, TEST_RAM_TOP - TEST_RAM_BASE},
			{TEST_SMALL_RAM_BASE, GRANULE_SIZE}
		};
		static const struct plat_memory_bank dev[] = {
			{TEST_DEV_BASE, GRANULE_SIZE}
		};

		test_helpers_init();
		test_helpers_expect_assert_fail(false);
		saved_mmfr0 = cached_idreg.id_aa64mmfr0_el1;
		cached_idreg.id_aa64mmfr0_el1 =
			INPLACE(ID_AA64MMFR0_EL1_PARANGE, 5UL);
		CHECK_EQUAL(48U, arch_feat_get_pa_width());
		CHECK_EQUAL(0, tracking_region_indices_init(
			(uintptr_t)tracking_data, sizeof(tracking_data),
			ram, ARRAY_SIZE(ram), dev, ARRAY_SIZE(dev), NULL, 0UL));
	}

	TEST_TEARDOWN()
	{
		cached_idreg.id_aa64mmfr0_el1 = saved_mmfr0;
	}
};

/*
 * TC1: Report PLAT for a PAR with a hole before RAM.
 *
 * Public APIs tested:
 *   smc_granule_tracking_get(), smc_gpt_info().
 *
 * Aim:
 *   Verify that RAM later in a PAR makes the PAR platform-managed even when its
 *   first granule is a memory hole, as in the reported Linux memory layout.
 *
 * Method:
 *   Check that rounding TEST_RAM_BASE down to a PAR boundary gives
 *   TEST_PAR_BASE. Query tracking from TEST_PAR_BASE and
 *   TEST_RAM_BASE to TEST_PAR_TOP, then query GPT state for
 *   the complete PAR. Use the group's synthetic RAM bank without activating
 *   tracking.
 *
 * Expected results:
 *   All calls report RMI_SUCCESS. Tracking reports RMI_MEM_CATEGORY_NONE
 *   through TEST_RAM_BASE, then RMI_MEM_CATEGORY_CONVENTIONAL through
 *   TEST_PAR_TOP. GPT INFO returns TEST_PAR_TOP and RMI_GPT_PAR_PLAT.
 */
TEST(gpt_info_tests, hole_before_ram_in_same_par)
{
	struct smc_result res = {};

	UNSIGNED_LONGS_EQUAL(TEST_PAR_BASE,
			    round_down(TEST_RAM_BASE, TEST_L0GPTSZ));
	smc_granule_tracking_get(TEST_PAR_BASE, TEST_PAR_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_NONE, res.x[1]);
	UNSIGNED_LONGS_EQUAL(TEST_RAM_BASE, res.x[3]);

	res = {};
	smc_granule_tracking_get(TEST_RAM_BASE, TEST_PAR_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_CONVENTIONAL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_TOP, res.x[3]);

	res = {};
	smc_gpt_info(TEST_PAR_BASE, TEST_PAR_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_TOP, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);
}

/*
 * TC2: Query multiple PARs when the first PAR starts with a memory hole.
 *
 * Public APIs tested:
 *   smc_gpt_info().
 *
 * Aim:
 *   Verify that a query extending past the mixed PAR stops at its boundary.
 *
 * Method:
 *   Query GPT state from TEST_PAR_BASE to TEST_RAM_TOP using the group's
 *   synthetic RAM bank, which starts at TEST_RAM_BASE inside the first PAR.
 *
 * Expected results:
 *   The call returns RMI_SUCCESS, TEST_PAR_TOP and RMI_GPT_PAR_PLAT.
 */
TEST(gpt_info_tests, multi_par_query_with_leading_hole)
{
	struct smc_result res = {};

	smc_gpt_info(TEST_PAR_BASE, TEST_RAM_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_TOP, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);
}

/*
 * TC3: Report PLAT for a PAR ending in device memory.
 *
 * Public APIs tested:
 *   smc_granule_tracking_get(), smc_gpt_info().
 *
 * Aim:
 *   Verify that a device bank occupying only the final granule makes its
 *   PAR platform-managed despite the preceding memory hole.
 *
 * Method:
 *   Use the group's one-granule device bank at TEST_DEV_BASE. Query tracking
 *   from TEST_DEV_PAR_BASE and TEST_DEV_BASE to TEST_DEV_PAR_BASE +
 *   TEST_L0GPTSZ, then query GPT state for the complete PAR.
 *
 * Expected results:
 *   All calls report RMI_SUCCESS. Tracking reports RMI_MEM_CATEGORY_NONE
 *   through TEST_DEV_BASE, then RMI_MEM_CATEGORY_DEV_NCOH through the PAR
 *   top. GPT INFO returns that same top and RMI_GPT_PAR_PLAT.
 */
TEST(gpt_info_tests, hole_before_device_at_par_end)
{
	struct smc_result res = {};
	unsigned long top = TEST_DEV_PAR_BASE + TEST_L0GPTSZ;

	smc_granule_tracking_get(TEST_DEV_PAR_BASE, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_NONE, res.x[1]);
	UNSIGNED_LONGS_EQUAL(TEST_DEV_BASE, res.x[3]);

	res = {};
	smc_granule_tracking_get(TEST_DEV_BASE, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_DEV_NCOH, res.x[1]);
	UNSIGNED_LONGS_EQUAL(top, res.x[3]);

	res = {};
	smc_gpt_info(TEST_DEV_PAR_BASE, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(top, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);
}

/*
 * TC4: Report PLAT for a PAR wholly within RAM.
 *
 * Public APIs tested:
 *   smc_gpt_info().
 *
 * Aim:
 *   Verify that INFO reports a platform-managed table for a full PAR of RAM.
 *
 * Method:
 *   Query GPT state from TEST_PAR_TOP to TEST_PAR_TOP + TEST_L0GPTSZ,
 *   covering the PAR immediately after the one containing the RAM start.
 *
 * Expected results:
 *   The call reports RMI_SUCCESS and progress ends at TEST_PAR_TOP +
 *   TEST_L0GPTSZ. The allocation state is RMI_GPT_PAR_PLAT.
 */
TEST(gpt_info_tests, ram_at_par_base)
{
	struct smc_result res = {};

	smc_gpt_info(TEST_PAR_TOP, TEST_PAR_TOP + TEST_L0GPTSZ, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_TOP + TEST_L0GPTSZ, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);
}

/*
 * TC5: Resume a two-PAR query at the boundary between a hole and a mixed PAR.
 *
 * Public APIs tested:
 *   smc_gpt_info().
 *
 * Aim:
 *   Verify that memory in the second PAR cannot change the first PAR's state.
 *
 * Method:
 *   Query both the empty PAR before TEST_PAR_BASE and the following PAR
 *   containing RAM. Use the returned out_top as the base of the second call.
 *
 * Expected results:
 *   Both calls succeed. The first returns RESERVED and TEST_PAR_BASE.
 *   The second returns PLAT and TEST_PAR_TOP.
 */
TEST(gpt_info_tests, hole_only_par_before_ram)
{
	struct smc_result res = {};

	smc_gpt_info(TEST_PAR_BASE - TEST_L0GPTSZ, TEST_PAR_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_BASE, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_RESERVED, res.x[2]);

	smc_gpt_info(res.x[1], TEST_PAR_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(TEST_PAR_TOP, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);
}

/*
 * TC6: Stop tracking progress at the RAM start when querying a memory hole.
 *
 * Public APIs tested:
 *   smc_granule_tracking_get().
 *
 * Aim:
 *   Verify that tracking reports the leading hole as reserved and stops at
 *   the RAM bank boundary even when the query extends through RAM.
 *
 * Method:
 *   Query tracking from TEST_PAR_BASE to TEST_RAM_TOP using the group's
 *   synthetic RAM bank, which starts at TEST_RAM_BASE after the hole.
 *
 * Expected results:
 *   The call reports RMI_SUCCESS, memory category RMI_MEM_CATEGORY_NONE and
 *   tracking state RMI_TRACKING_RESERVED. Progress ends at TEST_RAM_BASE.
 */
TEST(gpt_info_tests, tracking_get_stops_at_ram_start)
{
	struct smc_result res = {};

	smc_granule_tracking_get(TEST_PAR_BASE, TEST_RAM_TOP, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_NONE, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_TRACKING_RESERVED, res.x[2]);
	UNSIGNED_LONGS_EQUAL(TEST_RAM_BASE, res.x[3]);
}

/*
 * TC7: Stop tracking progress at the RAM end before reporting the next hole.
 *
 * Public APIs tested:
 *   smc_granule_tracking_get().
 *
 * Aim:
 *   Verify that tracking stops at the RAM bank end and a subsequent query
 *   reports the following memory hole.
 *
 * Method:
 *   Query tracking from TEST_RAM_TOP - GRANULE_SIZE to TEST_RAM_TOP +
 *   GRANULE_SIZE, spanning the last RAM granule and first hole granule.
 *   Query again from TEST_RAM_TOP with the same top.
 *
 * Expected results:
 *   Both calls report RMI_SUCCESS. The first reports memory category
 *   RMI_MEM_CATEGORY_CONVENTIONAL with progress ending at TEST_RAM_TOP.
 *   The second reports RMI_MEM_CATEGORY_NONE with progress ending at
 *   TEST_RAM_TOP + GRANULE_SIZE.
 */
TEST(gpt_info_tests, tracking_get_stops_at_ram_end)
{
	struct smc_result res = {};
	unsigned long top = TEST_RAM_TOP + GRANULE_SIZE;

	smc_granule_tracking_get(TEST_RAM_TOP - GRANULE_SIZE, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_CONVENTIONAL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(TEST_RAM_TOP, res.x[3]);

	res = {};
	smc_granule_tracking_get(TEST_RAM_TOP, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_NONE, res.x[1]);
	UNSIGNED_LONGS_EQUAL(top, res.x[3]);
}

/*
 * TC8: Bound manifest-based INFO by the compatibility PPS and CPU PA width.
 *
 * Public APIs tested:
 *   firme_init(), smc_gpt_info().
 *
 * Aim:
 *   Check both upper bounds when EL3 supplies no geometry.
 *
 * Method:
 *   On 32-bit and 52-bit PA systems, query the last complete PAR that fits
 *   within both the CPU and compatibility PPS, then query beyond that limit.
 *
 * Expected results:
 *   The last complete PAR returns SUCCESS and its exclusive end. A PAR
 *   beyond the limit returns ERROR_INPUT with zero outputs.
 */
TEST(gpt_info_tests, compat_info_checks_pps_and_cpu_pa_width)
{
	const struct firme_gpt_geometry compat = FIRME_GPT_COMPAT_GEOMETRY;
	const unsigned long paranges[] = {0UL, 6UL};

	CHECK_TRUE(firme_init());
	for (unsigned long parange : paranges) {
		struct smc_result res = {};

		cached_idreg.id_aa64mmfr0_el1 = INPLACE(ID_AA64MMFR0_EL1_PARANGE, parange) |
			INPLACE(ID_AA64MMFR0_EL1_TGRAN4, ID_AA64MMFR0_EL1_TGRAN4_LPA2);
		const unsigned long end = firme_gpt_pa_limit(&compat);
		const unsigned long above = MAX(end, TEST_L0GPTSZ);

		if (end >= TEST_L0GPTSZ) {
			smc_gpt_info(end - TEST_L0GPTSZ, end, &res);
			UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
			UNSIGNED_LONGS_EQUAL(end, res.x[1]);
		}
		smc_gpt_info(above, above + TEST_L0GPTSZ, &res);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
	}
}

/*
 * TC9: Resume from a PAR with one RAM granule into an empty PAR.
 *
 * Public APIs tested:
 *   smc_gpt_info().
 *
 * Aim:
 *   Check that a trailing hole leaves the first PAR platform-managed and
 *   that its RAM does not affect the next PAR.
 *
 * Method:
 *   Query two PARs starting at TEST_SMALL_RAM_BASE, where only the first
 *   granule is RAM. Resume from the returned out_top with the original top.
 *
 * Expected results:
 *   Both calls succeed. The first returns PLAT and the boundary after one
 *   PAR. The second returns RESERVED and the original top.
 */
TEST(gpt_info_tests, ram_then_hole_followed_by_empty_par)
{
	const unsigned long boundary = TEST_SMALL_RAM_BASE + TEST_L0GPTSZ;
	const unsigned long top = boundary + TEST_L0GPTSZ;
	struct smc_result res = {};

	smc_gpt_info(TEST_SMALL_RAM_BASE, top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(boundary, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_PLAT, res.x[2]);

	smc_gpt_info(res.x[1], top, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(top, res.x[1]);
	UNSIGNED_LONGS_EQUAL(RMI_GPT_PAR_RESERVED, res.x[2]);
}
