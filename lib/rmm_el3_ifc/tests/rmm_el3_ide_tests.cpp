/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <dev_assign_ide_test_helpers.h>

extern "C" {
#include <rmm_el3_ifc.h>
}

TEST_GROUP_BASE(rmm_el3_ide_tests, dev_assign_ide_test_fixture) {};

/*
 * TC1: Encode PROGRAM, GO and STOP commands for FIRME.
 *
 * Public APIs tested:
 *   rmm_el3_ifc_ide_submit(), rmm_el3_ifc_ide_keyset_id().
 *
 * Aim:
 *   Preserve FIRME command IDs, key material, keyset identity and handle.
 *
 * Method:
 *   Submit PROGRAM, GO and STOP using Root Port 0x1234, slot 1, direction 1,
 *   substream 2, stream 0x56 and handle 77. Supply key words 0x11, 0x22, 0x33
 *   and 0x44, and make each FIRME submission return SUCCESS.
 *
 * Expected results:
 *   Each call returns E_RMM_OK after one submission and no polls. Each SMC
 *   has the matching FIRME command ID, TEST_ECAM, zero flags, keyset
 *   0x048d158b and handle 77. PROGRAM also sends all four key words.
 */
TEST(rmm_el3_ide_tests, abstraction_encodes_firme_commands)
{
	const enum rmm_el3_ide_command commands[] = {
		RMM_EL3_IDE_KEY_PROG, RMM_EL3_IDE_KEY_SET_GO, RMM_EL3_IDE_KEY_SET_STOP
	};
	const unsigned long firme_ids[] = {
		SMC_FIRME_IDE_KEYSET_PROG, SMC_FIRME_IDE_KEYSET_GO, SMC_FIRME_IDE_KEYSET_STOP
	};
	struct rmm_el3_ide_keyset keyset = { 0x1234UL, 1UL, 1UL, 2UL, 0x56UL };
	struct el3_ifc_rp_ide_key key = { 0x11UL, 0x22UL, 0x33UL, 0x44UL };
	struct el3_ifc_rp_ide_iv iv = {};

	submit_status = FIRME_SUCCESS;
	UNSIGNED_LONGS_EQUAL(0x048d158bUL, rmm_el3_ifc_ide_keyset_id(&keyset));
	for (unsigned int i = 0U; i < ARRAY_SIZE(commands); i++) {
		reset_counts();
		CHECK_EQUAL(E_RMM_OK, rmm_el3_ifc_ide_submit(TEST_ECAM, &keyset,
			commands[i], &key, &iv, 77UL));
		CHECK_EQUAL(1U, submit_count);
		CHECK_EQUAL(0U, poll_count);
		UNSIGNED_LONGS_EQUAL(firme_ids[i], last_ide_id);
		UNSIGNED_LONGS_EQUAL(TEST_ECAM, last_ide_args.v[0]);
		UNSIGNED_LONGS_EQUAL(0UL, last_ide_args.v[1]);
		UNSIGNED_LONGS_EQUAL(0x048d158bUL, last_ide_args.v[2]);
		if (commands[i] == RMM_EL3_IDE_KEY_PROG) {
			UNSIGNED_LONGS_EQUAL(0x11UL, last_ide_args.v[3]);
			UNSIGNED_LONGS_EQUAL(0x22UL, last_ide_args.v[4]);
			UNSIGNED_LONGS_EQUAL(0x33UL, last_ide_args.v[5]);
			UNSIGNED_LONGS_EQUAL(0x44UL, last_ide_args.v[6]);
		}
		UNSIGNED_LONGS_EQUAL(77UL, last_ide_args.v[(i == 0U) ? 7U : 3U]);
	}
}
