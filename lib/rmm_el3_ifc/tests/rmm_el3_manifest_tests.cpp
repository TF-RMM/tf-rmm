/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <arch_helpers.h>
#include <host_utils.h>
#include <rmm_el3_ifc.h>
#include <string.h>
}

TEST_GROUP(rmm_el3_manifest) {};

/*
 * TC1: Read and retain two consecutive v0.5 SMMU records.
 *
 * Public APIs tested:
 *   rmm_el3_ifc_init(), rmm_el3_ifc_get_cached_smmu_list_pa().
 *
 * Aim:
 *   Preserve both base addresses and default IRQs to disabled for older TF-A.
 *
 * Method:
 *   Populate a v0.5 manifest with base pairs 0x10000/0x30000 and
 *   0x50000/0x70000. Initialize the interface and clear the source records
 *   before accessing the cache with the MMU enabled.
 *
 * Expected results:
 *   Both API calls succeed. Both cached address pairs match the input, and
 *   all interrupt flags, wired interrupt numbers and reserved bytes are zero.
 */
TEST(rmm_el3_manifest, caches_v0_5_smmus)
{
	struct smmu_info_v0_5 source[] = {{0x10000UL, 0x30000UL}, {0x50000UL, 0x70000UL}};
	struct smmu_list *list = NULL;
	uintptr_t shared = (uintptr_t)host_util_get_el3_rmm_shared_buffer();
	struct rmm_core_manifest *manifest = (struct rmm_core_manifest *)shared;

	host_util_setup_sysreg_and_boot_manifest();
	manifest->version = RMM_EL3_MANIFEST_MAKE_VERSION(0U, 5U);
	manifest->plat_smmu.num_smmus = ARRAY_SIZE(source);
	manifest->plat_smmu.smmus_v0_5 = source;
	CHECK_EQUAL(0, rmm_el3_ifc_init(0UL, RMM_EL3_IFC_MAKE_VERSION(2U, 0U),
					1UL, shared, shared));
	(void)memset(source, 0, sizeof(source));
	write_sctlr_el2(read_sctlr_el2() | SCTLR_ELx_M_BIT);
	CHECK_EQUAL(E_RMM_BOOT_SUCCESS, rmm_el3_ifc_get_cached_smmu_list_pa(&list));
	CHECK_TRUE(list != NULL);
	UNSIGNED_LONGS_EQUAL(ARRAY_SIZE(source), list->num_smmus);
	for (size_t i = 0UL; i < ARRAY_SIZE(source); i++) {
		struct smmu_info expected = {};

		expected.smmu_base = 0x10000UL + i * 0x40000UL;
		expected.smmu_r_base = expected.smmu_base + 0x20000UL;
		MEMCMP_EQUAL(&expected, &list->smmus[i], sizeof(expected));
	}
}
