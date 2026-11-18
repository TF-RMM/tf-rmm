/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <dev_assign_ide_test_helpers.h>

extern "C" {
#include <glob_data.h>
#include <rmm_el3_ifc.h>
}

TEST_GROUP_BASE(glob_data_ide_tests, dev_assign_ide_test_fixture) {};

/*
 * TC1: Boot caps EL3's advertised capacity to fit in one page.
 *
 * Public APIs tested:
 *   rmm_el3_ifc_get_root_port_count(), glob_data_get_ide_state(),
 *   rmm_el3_ifc_ide_max_ops(), glob_data_init().
 *
 * Aim:
 *   Prefer EL3's capacity over the manifest budget while limiting storage.
 *
 * Method:
 *   Boot with an advertised capacity of 128 and a manifest with two ports.
 *
 * Expected results:
 *   85 entries in a separate one-page allocation; repeating global
 *   initialization preserves the queue binding.
 */
TEST(glob_data_ide_tests, firmware_sizes_separate_retained_queue)
{
	struct dev_assign_ide_state *state = glob_data_get_ide_state();
	size_t ports = 0UL;
	uintptr_t glob_pa = glob_data_init(NULL);

	CHECK_EQUAL(0, rmm_el3_ifc_get_root_port_count(&ports));
	UNSIGNED_LONGS_EQUAL(2UL, ports);
	UNSIGNED_LONGS_EQUAL(128UL, rmm_el3_ifc_ide_max_ops());
	UNSIGNED_LONGS_EQUAL(85UL, state->header.num_ops);
	CHECK_TRUE(GRANULE_ALIGNED((uintptr_t)state));
	UNSIGNED_LONGS_EQUAL(GRANULE_SIZE, ((struct glob_data *)glob_pa)->ide_km_sz);
	CHECK_TRUE(((uintptr_t)state < glob_pa) ||
		   ((uintptr_t)state >= glob_pa + GLOB_DATA_MAX_SIZE));
	POINTERS_EQUAL(state, glob_data_get_ide_state());
}
