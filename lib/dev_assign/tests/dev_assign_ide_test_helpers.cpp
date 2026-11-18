/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
}

#include <dev_assign_ide_test_helpers.h>

extern "C" {
#include <glob_data.h>
#include <granule.h>
#include <host_utils.h>
#include <rmm_el3_ifc.h>
#include <string.h>
#include <test_helpers.h>
}

/* Host unit tests execute one fixture at a time. */
static struct dev_assign_ide_test_fixture *active_fixture;

/*
 * Forward to the active fixture while its callback is registered. Return true
 * for a modeled IDE call, or false to use the standard host monitor model.
 */
static bool ide_monitor_call(unsigned long id, struct smc_args *args,
			     struct smc_result *res)
{
	return active_fixture->monitor_call(id, args, res);
}

/*
 * Model a replacement image binding retained IDE storage and rediscovering
 * FIRME. Clear the old backing so continued work must use the retained copy.
 * No operation may be in an EL3 call; teardown restores the boot-time binding.
 */
void dev_assign_ide_test_fixture::reload_ide_state(void)
{
	struct dev_assign_ide_state *old_state = glob_data_get_ide_state();

	CHECK_FALSE(ide_rebound);
	CHECK_EQUAL(TEST_IDE_OPS, old_state->header.num_ops);
	(void)memcpy(&reloaded_ide, old_state, sizeof(reloaded_ide));
	(void)memset(old_state, 0, sizeof(*old_state));
	dev_assign_ide_km_init(&reloaded_ide);
	ide_rebound = true;
	CHECK_TRUE(firme_init());
}

/*
 * Model discovery and finite FIRME slots retained until terminal specific-keyset
 * polling. Capture submission arguments to check FIRME command encoding, and
 * advertise IDE capacity even during initial boot.
 * Count accepted requests and terminal polls independently of per-call counts.
 * A callback at the poll boundary models another CPU consuming or aborting
 * the owner while collection has reserved its queue entry.
 * Return true after handling an IDE call, or false without changing its
 * arguments or results to let the standard host model handle other calls.
 */
bool dev_assign_ide_test_fixture::monitor_call(unsigned long id, struct smc_args *args,
					       struct smc_result *res)
{
	bool poll = id == SMC_FIRME_IDE_KEYSET_POLL;
	bool submit_op = (id == SMC_FIRME_IDE_KEYSET_PROG) ||
		(id == SMC_FIRME_IDE_KEYSET_GO) || (id == SMC_FIRME_IDE_KEYSET_STOP);

	if ((id == SMC_FIRME_SERVICE_FEATURES) &&
	    (args->v[0] == FIRME_IDE_SERVICE_ID) && (args->v[1] == 1UL)) {
		res->x[0] = ide_feature_reg1_present ? FIRME_SUCCESS : FIRME_NOT_SUPPORTED;
		res->x[1] = ide_feature_reg1;
		return true;
	}
	if (!model_enabled || (!poll && !submit_op)) {
		return false;
	}
	UNSIGNED_LONGS_EQUAL(0UL, args->v[1]);
	if (submit_op) {
		submit_count++;
		last_ide_id = id;
		last_ide_args = *args;
		res->x[0] = submit_status;
		if (submit_status != FIRME_INCOMPLETE) {
			return true;
		}
		res->x[0] = FIRME_BUSY;
		for (unsigned int i = 0U; i < capacity; i++) {
			if (firmware[i].nonce == 0UL) {
				firmware[i].ecam = args->v[0];
				firmware[i].keyset = args->v[2];
				firmware[i].nonce = args->v[
					(id == SMC_FIRME_IDE_KEYSET_PROG) ? 7U : 3U];
				firmware[i].status = initial_status;
				accepted_count++;
				firmware[i].sequence = accepted_count;
				CHECK_TRUE(firmware[i].nonce != 0UL);
				res->x[0] = FIRME_INCOMPLETE;
				return true;
			}
		}
		return true;
	}
	CHECK_TRUE(poll_count < ARRAY_SIZE(poll_nonces));
	res->x[0] = FIRME_DENIED;
	res->x[1] = ~0UL;
	for (unsigned int i = 0U; i < capacity; i++) {
		if ((firmware[i].nonce != 0UL) && (firmware[i].ecam == args->v[0]) &&
		    (firmware[i].keyset == args->v[2])) {
			poll_nonces[poll_count++] = firmware[i].nonce;
			if (during_poll != NULL) {
				void (*callback)(struct dev_assign_ide_test_fixture *fixture) =
					during_poll;

				during_poll = NULL;
				callback(this);
			}
			res->x[0] = firmware[i].status;
			if (res->x[0] == FIRME_SUCCESS) {
				res->x[1] = firmware[i].nonce + (wrong_handle ? 1UL : 0UL);
			}
			if ((res->x[0] != FIRME_BUSY) && (res->x[0] != FIRME_INCOMPLETE)) {
				last_retired_nonce = firmware[i].nonce;
				retired_count++;
				firmware[i].nonce = 0UL;
			}
			return true;
		}
	}
	FAIL("Polling a request absent from firmware");
	return true;
}

/* Submit PROG, GO or STOP with the PA derived from the locked owner; return an RMM errno. */
int dev_assign_ide_test_fixture::submit(unsigned int owner, unsigned int kind, unsigned long ecam)
{
	struct dev_assign_ide_ctx *ctx = &pdevs[owner]->ide_km;
	struct el3_ifc_rp_ide_key key = {};
	struct el3_ifc_rp_ide_iv iv = {};
	unsigned long pdev_addr;
	int rc;

	granule_lock(pdevs[owner]->g_pdev, GRANULE_STATE_PDEV);
	pdev_addr = tr_granule_addr(pdevs[owner]->g_pdev);
	dev_assign_ide_km_begin(ctx);
	if (kind == 0U) {
		rc = dev_assign_ide_key_prog(ecam, 0UL, 0UL, 0UL, 0UL,
			owner, &key, &iv, ctx, pdev_addr);
	} else if (kind == 1U) {
		rc = dev_assign_ide_key_set_go(ecam, 0UL, 0UL, 0UL,
			0UL, owner, ctx, pdev_addr);
	} else {
		rc = dev_assign_ide_key_set_stop(ecam, 0UL, 0UL, 0UL,
			0UL, owner, ctx, pdev_addr);
	}
	granule_unlock(pdevs[owner]->g_pdev);
	return rc;
}

/* Poll with the locked owner's PA, optionally retaining its budget; return an RMM errno. */
int dev_assign_ide_test_fixture::consume(unsigned int owner, bool begin, unsigned long ecam)
{
	int rc;

	granule_lock(pdevs[owner]->g_pdev, GRANULE_STATE_PDEV);
	if (begin) {
		dev_assign_ide_km_begin(&pdevs[owner]->ide_km);
	}
	rc = dev_assign_ide_key_set_poll(ecam, 0UL, 0UL, 0UL,
		0UL, owner, &pdevs[owner]->ide_km, tr_granule_addr(pdevs[owner]->g_pdev));
	granule_unlock(pdevs[owner]->g_pdev);
	return rc;
}

/* Set the firmware response for an accepted request without changing RMM state. */
void dev_assign_ide_test_fixture::respond(unsigned int owner, unsigned long status)
{
	for (unsigned int i = 0U; i < capacity; i++) {
		if (firmware[i].nonce == pdevs[owner]->ide_km.nonce) {
			firmware[i].status = status;
			return;
		}
	}
	FAIL("No firmware request for owner");
}

/*
 * Advance firmware independently of Host calls: complete the oldest unfinished
 * request only if its bounded response buffer has space. Completed requests
 * retain their firmware slot until a terminal poll. Return the completed nonce,
 * or zero if idle or blocked by uncollected responses. Tests call this without
 * concurrent model access; no RMM state is inspected or changed.
 */
unsigned long dev_assign_ide_test_fixture::firmware_step(unsigned int response_slots)
{
	struct firmware_request *oldest = NULL;
	unsigned int ready = 0U;

	CHECK_TRUE(response_slots > 0U);
	for (unsigned int i = 0U; i < capacity; i++) {
		struct firmware_request *request = &firmware[i];

		if (request->nonce == 0UL) {
			continue;
		}
		if ((request->status != FIRME_INCOMPLETE) && (request->status != FIRME_BUSY)) {
			ready++;
		} else if ((oldest == NULL) || (request->sequence < oldest->sequence)) {
			oldest = request;
		}
	}
	if ((oldest == NULL) || (ready >= response_slots)) {
		return 0UL;
	}
	oldest->status = FIRME_SUCCESS;
	return oldest->nonce;
}

/* Start measuring after fixture submissions have exercised their initial collection. */
void dev_assign_ide_test_fixture::reset_counts(void)
{
	poll_count = 0U;
	submit_count = 0U;
	(void)memset(poll_nonces, 0, sizeof(poll_nonces));
}

/* Install discovery overrides before boot, then initialize the IDE model. */
void dev_assign_ide_test_fixture::setup(void)
{
	uintptr_t base;
	union test_harness_cbs cb;

	active_fixture = this;
	test_helpers_init();
	cb.monitor_call = ide_monitor_call;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	test_helpers_rmm_start(false);
	test_helpers_allocate_reset();
	host_util_set_cpuid(0U);
	test_helpers_expect_assert_fail(false);
	CHECK_TRUE(firme_init());
	CHECK_TRUE(firme_supports_ide_service());
	CHECK_EQUAL(TEST_IDE_OPS, glob_data_get_ide_state()->header.num_ops);
	base = test_helpers_allocate_granules(TEST_PDEVS);
	for (unsigned int i = 0U; i < TEST_PDEVS; i++) {
		uintptr_t addr = base + i * GRANULE_SIZE;
		struct granule *g = tr_addr_to_granule(addr);

		pdevs[i] = (struct pdev *)addr;
		granule_lock(g, GRANULE_STATE_NS);
		(void)memset(pdevs[i], 0, sizeof(*pdevs[i]));
		pdevs[i]->g_pdev = g;
		pdevs[i]->da_app_data.app_id = RMM_DEV_ASSIGN_APP_ID;
		pdevs[i]->rmi_flags = INPLACE(RMI_PDEV_FLAGS_CATEGORY,
			RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP);
		granule_unlock_transition(g, GRANULE_STATE_PDEV);
	}
	(void)memset(firmware, 0, sizeof(firmware));
	reset_counts();
	capacity = 1U;
	submit_status = FIRME_INCOMPLETE;
	initial_status = FIRME_INCOMPLETE;
	wrong_handle = false;
	during_poll = NULL;
	model_enabled = true;
	ide_rebound = false;
}

/* Drain model requests before unregistering and restoring normal discovery. */
void dev_assign_ide_test_fixture::teardown(void)
{
	ide_feature_reg1 = TEST_EL3_IDE_OPS;
	ide_feature_reg1_present = true;
	if (ide_rebound) {
		struct dev_assign_ide_state *state = glob_data_get_ide_state();

		(void)memcpy(state, &reloaded_ide, sizeof(reloaded_ide));
		dev_assign_ide_km_init(state);
		ide_rebound = false;
	}
	for (unsigned int i = 0U; i < TEST_PDEVS; i++) {
		granule_lock(pdevs[i]->g_pdev, GRANULE_STATE_PDEV);
		dev_assign_ide_km_orphan_owner(&pdevs[i]->ide_km,
			tr_granule_addr(pdevs[i]->g_pdev));
		granule_unlock(pdevs[i]->g_pdev);
	}
	for (unsigned int i = 0U; i < capacity; i++) {
		firmware[i].status = FIRME_SUCCESS;
	}
	/* Rejected submissions collect one orphan each without adding work. */
	submit_status = FIRME_BUSY;
	wrong_handle = false;
	during_poll = NULL;
	reset_counts();
	for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
		CHECK_EQUAL(E_RMM_BUSY, submit(TEST_PDEVS - 1U));
	}
	for (unsigned int i = 0U; i < capacity; i++) {
		UNSIGNED_LONGS_EQUAL(0UL, firmware[i].nonce);
	}
	model_enabled = false;
	CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
	active_fixture = NULL;
	CHECK_TRUE(firme_init());
}
