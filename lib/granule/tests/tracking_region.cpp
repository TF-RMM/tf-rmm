/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <test_helpers.h>
#include <tracking_region.h>
}

/* Run with a private bank layout before tracking activation. */
TEST_GROUP(tracking_region) {};

/*
 * TC1: Stop at the DRAM-to-device boundary within an inactive tracking region.
 *
 * Public APIs tested:
 *   tracking_region_get_info().
 * Aim:
 *   Check the category and exclusive end on both sides of an internal bank boundary.
 * Method:
 *   Query the last DRAM page, first ending at the boundary and then extending one
 *   page into the two-page device bank. Resume the second query at its returned end.
 * Expected results:
 *   Both DRAM queries stop at the boundary. The resumed query returns DEV_NCOH
 *   and stops at the caller's limit inside the device bank. Tracking is NONE throughout.
 */
TEST(tracking_region, tracking_info_stops_at_device_boundary)
{
	static unsigned char tracking_data[TRACKING_REGION_DATA_SIZE] __aligned(GRANULE_SIZE);
	const unsigned long boundary = TRACKING_REGION_MAX_SIZE / 2UL;
	const struct plat_memory_bank ram = {boundary - GRANULE_SIZE, GRANULE_SIZE};
	const struct plat_memory_bank dev = {boundary, 2UL * GRANULE_SIZE};
	const unsigned long base = boundary - GRANULE_SIZE;
	const unsigned long limit = boundary + GRANULE_SIZE;
	const unsigned long limits[] = {boundary, limit};
	unsigned long category, top;
	enum tr_state state;

	test_helpers_init();
	test_helpers_expect_assert_fail(false);
	CHECK_EQUAL(0, tracking_region_indices_init((uintptr_t)tracking_data, sizeof(tracking_data),
						    &ram, 1UL, &dev, 1UL, NULL, 0UL));

	for (size_t i = 0U; i < ARRAY_SIZE(limits); i++) {
		CHECK_TRUE(tracking_region_get_info(base, limits[i], &category, &state, &top));
		UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_CONVENTIONAL, category);
		CHECK_EQUAL(trs_none, state);
		UNSIGNED_LONGS_EQUAL(boundary, top);
	}
	CHECK_TRUE(tracking_region_get_info(top, limit, &category, &state, &top));
	UNSIGNED_LONGS_EQUAL(RMI_MEM_CATEGORY_DEV_NCOH, category);
	CHECK_EQUAL(trs_none, state);
	UNSIGNED_LONGS_EQUAL(limit, top);
}
