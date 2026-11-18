/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_IDE_TEST_HELPERS_H
#define DEV_ASSIGN_IDE_TEST_HELPERS_H

#include <CppUTest/TestHarness.h>

extern "C" {
#include <dev_assign_pdev.h>
#include <firme.h>
#include <host_harness.h>
}

/* EL3 advertises 128 slots; the one-page RMM queue holds 85 entries. */
#define TEST_EL3_IDE_OPS	U(128)
#define TEST_IDE_OPS	U(85)
#define TEST_PDEVS	(TEST_IDE_OPS + 8U)
#define TEST_ECAM	UL(0x40000000)

struct firmware_request {
	unsigned long ecam;
	unsigned long keyset;
	unsigned long nonce;
	unsigned long status;
	/* Firmware arrival order is independent of the RMM-supplied nonce. */
	unsigned int sequence;
};

/* Shared FIRME model for component tests and high-level PDEV tests. */
struct dev_assign_ide_test_fixture : public Utest {
	struct pdev *pdevs[TEST_PDEVS] = {};
	struct firmware_request firmware[TEST_IDE_OPS] = {};
	unsigned int capacity = 0U;
	unsigned int poll_count = 0U;
	unsigned int submit_count = 0U;
	unsigned int accepted_count = 0U;
	unsigned int retired_count = 0U;
	unsigned long last_retired_nonce = 0UL;
	unsigned long poll_nonces[512] = {};
	unsigned long submit_status = 0UL;
	unsigned long initial_status = 0UL;
	unsigned long last_ide_id = 0UL;
	struct smc_args last_ide_args = {};
	bool model_enabled = false;
	bool wrong_handle = false;
	unsigned long ide_feature_reg1 = TEST_EL3_IDE_OPS;
	bool ide_feature_reg1_present = true;
	void (*during_poll)(struct dev_assign_ide_test_fixture *fixture) = NULL;

	struct dev_assign_ide_state reloaded_ide;
	bool ide_rebound = false;

	void setup(void) override;
	void teardown(void) override;
	void reload_ide_state(void);
	bool monitor_call(unsigned long id, struct smc_args *args, struct smc_result *res);
	int submit(unsigned int owner, unsigned int kind = 0U, unsigned long ecam = TEST_ECAM);
	int consume(unsigned int owner, bool begin = true, unsigned long ecam = TEST_ECAM);
	void respond(unsigned int owner, unsigned long status = FIRME_SUCCESS);
	unsigned long firmware_step(unsigned int response_slots = 1U);
	void reset_counts(void);
};

#endif /* DEV_ASSIGN_IDE_TEST_HELPERS_H */
