/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <dev.h>
}

#include <dev_assign_ide_test_helpers.h>

extern "C" {
#include <glob_data.h>
#include <host_da.h>
#include <host_sro.h>
#include <host_utils_pci.h>
#include <smc-handler.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
}

/* Model the owner's abort on another CPU while its collector is in EL3. */
static void abort_owner(struct dev_assign_ide_test_fixture *fixture)
{
	struct smc_result res = {};

	smc_pdev_abort((uintptr_t)fixture->pdevs[0], &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
}

TEST_GROUP_BASE(pdev_ide_tests, dev_assign_ide_test_fixture) {
	/* Initialize the model and put PDEV communication in the active state. */
	TEST_SETUP()
	{
		this->dev_assign_ide_test_fixture::setup();
		for (unsigned int i = 0U; i < TEST_PDEVS; i++) {
			pdevs[i]->dev_comm_state = DEV_COMM_ACTIVE;
		}
	}
};

/*
 * TC1: Own consumption is independent of the communication-exit drain.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_set_poll(), smc_pdev_communicate().
 *
 * Aim:
 *   Read an own result and still deliver one other result at communication
 *   exit.
 *
 * Method:
 *   Cache responses for owners 0 and 1, consume 0, then communicate with idle
 *   owner 0 to exercise the common unlocked exit.
 *
 * Expected results:
 *   Own read succeeds, the RMI call returns ERROR_DEVICE and delivers owner 1's
 *   result, with no additional EL3 polls.
 */
TEST(pdev_ide_tests, own_read_and_exit_drain)
{
	struct smc_result res = {};

	initial_status = FIRME_SUCCESS;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	reset_counts();
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	pdevs[0]->dev_comm_state = DEV_COMM_IDLE;
	smc_pdev_communicate((uintptr_t)pdevs[0], 0UL, &res);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_DEVICE, res.x[0]);
	CHECK_TRUE(pdevs[1]->ide_km.completed);
	CHECK_EQUAL(0U, poll_count);
}

/*
 * TC2: Ordinary communication does not collect firmware responses.
 *
 * Public APIs tested:
 *   smc_pdev_communicate().
 *
 * Aim:
 *   Restrict collection to IDE submission and poll paths.
 *
 * Method:
 *   Leave owner 0 ready in EL3 and communicate with idle owner 1.
 *
 * Expected results:
 *   ERROR_DEVICE, no firmware poll and no saved response.
 */
TEST(pdev_ide_tests, ordinary_communication_only_drains)
{
	struct smc_result res = {};

	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	respond(0U);
	reset_counts();
	pdevs[1]->dev_comm_state = DEV_COMM_IDLE;
	smc_pdev_communicate((uintptr_t)pdevs[1], 0UL, &res);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_DEVICE, res.x[0]);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(0U, poll_count);
}

/*
 * TC3: A stale snapshot cannot overwrite a newer request in the same PDEV.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_next_completed(), dev_assign_ide_km_deliver(),
 *   smc_pdev_abort().
 *
 * Aim:
 *   Validate the nonce again under the destination lock.
 *
 * Method:
 *   Snapshot owner 0's cached result, abort, submit again and attempt delivery
 *   using the old snapshot and PDEV 0's PA before reading the new completion.
 *
 * Expected results:
 *   The new nonce differs; stale delivery fails and the new result is consumed
 *   successfully without further firmware polling.
 */
TEST(pdev_ide_tests, stale_delivery_after_abort_and_reuse)
{
	struct dev_assign_ide_request request;
	struct smc_result res = {};

	initial_status = FIRME_SUCCESS;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_TRUE(dev_assign_ide_km_next_completed(0UL, 0UL, &request));
	smc_pdev_abort((uintptr_t)pdevs[0], &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_TRUE(request.nonce != pdevs[0]->ide_km.nonce);
	granule_lock(pdevs[0]->g_pdev, GRANULE_STATE_PDEV);
	CHECK_FALSE(dev_assign_ide_km_deliver(&request, &pdevs[0]->ide_km,
		tr_granule_addr(pdevs[0]->g_pdev)));
	granule_unlock(pdevs[0]->g_pdev);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(2U, poll_count);
}

/*
 * TC4: Abort can detach an owner while another thread polls its request.
 *
 * Public APIs tested:
 *   smc_pdev_abort(), dev_assign_ide_key_prog().
 *
 * Aim:
 *   Preserve the in-flight reservation and discard the orphaned completion.
 *
 * Method:
 *   Collect owner 0 during a BUSY submission by owner 1; invoke abort from the
 *   firmware poll callback before its successful response returns.
 *
 * Expected results:
 *   Abort succeeds, owner 0 has no result or nonce, and owner 1 is accepted on
 *   retry. The orphan poll occurs exactly once.
 */
TEST(pdev_ide_tests, abort_during_collection)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	respond(0U);
	reset_counts();
	during_poll = abort_owner;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	CHECK_EQUAL(1U, poll_count);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
	CHECK_EQUAL(E_RMM_INVAL, consume(0U));
}

/*
 * TC5: FIFO selection includes orphans and survives queue-slot reuse.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll(), smc_pdev_abort().
 *
 * Aim:
 *   Select by nonce rather than array index, with no separate orphan policy.
 *
 * Method:
 *   Submit 0, 1, 2; consume 0 and submit 3 into its freed slot. Orphan 1,
 *   complete 1, 2, 3, then trigger collection with three more submissions.
 *
 * Expected results:
 *   Exactly three collection polls occur in order 1, 2, 3; the orphan has no
 *   saved result, and each new submission is accepted.
 */
TEST(pdev_ide_tests, fifo_with_orphan_and_slot_reuse)
{
	struct smc_result res = {};
	unsigned long nonces[3];

	capacity = 3U;
	for (unsigned int i = 0U; i < capacity; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	respond(0U);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(3U));
	for (unsigned int i = 1U; i <= 3U; i++) {
		nonces[i - 1U] = pdevs[i]->ide_km.nonce;
		respond(i);
	}
	smc_pdev_abort((uintptr_t)pdevs[1], &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	reset_counts();
	for (unsigned int i = 4U; i <= 6U; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	CHECK_EQUAL(3U, poll_count);
	for (unsigned int i = 0U; i < 3U; i++) {
		UNSIGNED_LONGS_EQUAL(nonces[i], poll_nonces[i]);
	}
	CHECK_FALSE(pdevs[1]->ide_km.completed);
	CHECK_EQUAL(E_RMM_INVAL, consume(1U));
}

/*
 * TC6: Neither pending nor saved owner results can be overwritten.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_km_drain(), smc_pdev_abort().
 *
 * Aim:
 *   Retain one request/result per PDEV through both response storage locations.
 *
 * Method:
 *   Resubmit while pending, after collection and after drain, then abort.
 *
 * Expected results:
 *   Every resubmission returns OP_CONFLICT without an EL3 SMC; abort discards
 *   the saved result and a subsequent submission is accepted.
 */
TEST(pdev_ide_tests, reject_overwrite_and_abort_saved_result)
{
	struct smc_result res = {};

	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	reset_counts();
	CHECK_EQUAL(E_RMM_OP_CONFLICT, submit(0U));
	respond(0U);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	reset_counts();
	CHECK_EQUAL(E_RMM_OP_CONFLICT, submit(0U));
	dev_assign_ide_km_drain((uintptr_t)pdevs[1]);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_OP_CONFLICT, submit(0U));
	smc_pdev_abort((uintptr_t)pdevs[0], &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(0U, poll_count);
	respond(1U);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
}

/*
 * TC7: A nonterminal poll preserves an orphan detached during the SMC.
 *
 * Public APIs tested:
 *   smc_pdev_abort(), dev_assign_ide_key_prog().
 *
 * Aim:
 *   Keep firmware work tracked after abort races with an incomplete poll.
 *
 * Method:
 *   Abort owner 0 from owner 1's collection callback while its response is
 *   INCOMPLETE; mark it ready and reschedule owner 1.
 *
 * Expected results:
 *   First submission returns BUSY with no owner 0 nonce; the next collects the
 *   orphan once and accepts owner 1 without stale delivery.
 */
TEST(pdev_ide_tests, orphan_survives_incomplete_inflight_poll)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	reset_counts();
	during_poll = abort_owner;
	CHECK_EQUAL(E_RMM_BUSY, submit(1U));
	CHECK_EQUAL(1U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
	CHECK_TRUE(firmware[0].nonce != 0UL);
	firmware[0].status = FIRME_SUCCESS;
	reset_counts();
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	CHECK_EQUAL(1U, poll_count);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
}

/*
 * TC8: Orphan cleanup and keyset exclusion survive image replacement.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), dev_assign_ide_key_prog(),
 *   dev_assign_ide_key_set_poll(), smc_pdev_abort().
 *
 * Aim:
 *   Retain detached firmware work until its terminal response is collected.
 *
 * Method:
 *   Abort an incomplete request, rebind storage, retry the same keyset while
 *   incomplete, then complete the orphan and submit a replacement.
 *
 * Expected results:
 *   BUSY without a submission until orphan completion; the replacement is
 *   accepted with a newer nonce and completes normally.
 */
TEST(pdev_ide_tests, lfa_preserves_orphan_conflicts)
{
	unsigned long nonce;

	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	nonce = pdevs[0]->ide_km.nonce;
	abort_owner(this);
	reload_ide_state();
	reset_counts();
	CHECK_EQUAL(E_RMM_BUSY, submit(0U));
	CHECK_EQUAL(0U, submit_count);
	firmware[0].status = FIRME_SUCCESS;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_EQUAL(1U, submit_count);
	CHECK_TRUE(pdevs[0]->ide_km.nonce > nonce);
	respond(0U);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
}

/* Create an endpoint at its delegated PA using NS parameters and auxiliary donation. */
static void create_endpoint(struct pdev *pd, struct rmi_pdev_params *params)
{
	struct smc_result res = {};

	smc_pdev_create((uintptr_t)pd, (uintptr_t)params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(0, host_sro_drive(res.x[1], res.x[0], res.x[2]));
	CHECK_EQUAL(GRANULE_STATE_PDEV, granule_unlocked_state(pd->g_pdev));
	CHECK_EQUAL(RMI_PDEV_STATE_NEW, pd->rmi_state);
}

/*
 * Abort accepted work, fail STOP transport until the app exits, and destroy
 * the endpoint through RMI/SRO. No firmware step runs during this sequence,
 * so an orphaned IDE request remains in EL3 after the PDEV is destroyed.
 */
static void destroy_endpoint(struct pdev *pd, struct rmi_dev_comm_data *comm)
{
	struct smc_result res = {};
	unsigned long addr = (uintptr_t)pd;

	smc_pdev_abort(addr, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_pdev_stop(addr, &res);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	for (unsigned int attempt = 0U; attempt < 16U; attempt++) {
		smc_pdev_communicate(addr, (uintptr_t)comm, &res);
		UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
		if (pd->rmi_state == RMI_PDEV_STATE_STOPPED) {
			break;
		}
		comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
	}
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pd->rmi_state);
	smc_pdev_destroy(addr, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(0, host_sro_drive(res.x[1], res.x[0], res.x[2]));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		granule_unlocked_state(tr_addr_to_granule(addr)));
}

TEST_GROUP_BASE(pdev_ide_lifecycle_tests, dev_assign_ide_test_fixture) {
	struct rmi_pdev_params *params = NULL;
	struct rmi_dev_comm_data *comm = NULL;
	bool endpoint_live = false;

	/* Replace fixture owner 0 with a real endpoint at PCIe 01:00.0. */
	TEST_SETUP()
	{
		struct granule *g;

		this->dev_assign_ide_test_fixture::setup();
		params = (struct rmi_pdev_params *)test_helpers_allocate_granules(1U);
		(void)memset(params, 0, sizeof(*params));
		params->flags = INPLACE(RMI_PDEV_FLAGS_SPDM, RMI_PDEV_SPDM_TRUE) |
			INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP);
		params->hb_base = host_utils_pci_get_ecam_base();
		params->pdev_id = 0x100UL;
		params->rid_base = 0x100U;
		params->rid_top = 0x101U;
		params->hash_algo = RMI_HASH_SHA_256;
		comm = (struct rmi_dev_comm_data *)test_helpers_allocate_granules(1U);
		(void)memset(comm, 0, sizeof(*comm));
		comm->enter.req_addr = test_helpers_allocate_granules(1U);
		comm->enter.resp_addr = test_helpers_allocate_granules(1U);
		g = pdevs[0]->g_pdev;
		granule_lock(g, GRANULE_STATE_PDEV);
		granule_unlock_transition_to_delegated(g);
		create_endpoint(pdevs[0], params);
		endpoint_live = true;
	}

	/* Reclaim the real app before restoring owner 0 for common model cleanup. */
	TEST_TEARDOWN()
	{
		struct granule *g;

		if (endpoint_live) {
			destroy_endpoint(pdevs[0], comm);
			endpoint_live = false;
		}
		g = tr_addr_to_granule((uintptr_t)pdevs[0]);
		granule_lock(g, GRANULE_STATE_DELEGATED);
		(void)memset(pdevs[0], 0, sizeof(*pdevs[0]));
		pdevs[0]->g_pdev = g;
		granule_unlock_transition(g, GRANULE_STATE_PDEV);
		this->dev_assign_ide_test_fixture::teardown();
	}
};

/*
 * TC9: Destroying and recreating an owner cannot strand finite EL3 capacity.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_pdev_abort(), smc_pdev_stop(),
 *   smc_pdev_communicate(), smc_pdev_destroy(), dev_assign_ide_key_prog(),
 *   dev_assign_ide_key_set_go(), dev_assign_ide_key_set_stop(),
 *   dev_assign_ide_key_set_poll(), dev_assign_ide_km_drain().
 *
 * Aim:
 *   Reclaim orphaned firmware work and reject stale completion after real
 *   endpoint destruction and reuse of the same PDEV address and IDE keyset.
 *
 * Method:
 *   Use two EL3 slots and one completion buffer. For six cycles, seed IDE work
 *   through the component API for a real endpoint and a second owner. Reject
 *   premature destroy, then ABORT, STOP and destroy the endpoint through RMI,
 *   completing auxiliary-memory reclaim. Recreate it at the same address and
 *   retry its keyset before and after FIFO execution completes the orphan.
 *   Finish the other owner's request and the replacement request by polling
 *   only the recreated endpoint, then consume the other owner's saved result.
 *
 * Expected results:
 *   Premature destroy returns ERROR_DEVICE and preserves the request. Valid
 *   destroy returns its PDEV granule to DELEGATED. Recreation has no old result;
 *   its first submission is BUSY without an EL3 submit. Orphan collection allows
 *   IN_PROGRESS with a newer nonce, and the late result never completes the new work.
 *   All 18 accepted requests retire, successful results are consumed once, and
 *   each IDE call uses at most two submissions and three polls.
 */
TEST(pdev_ide_lifecycle_tests, fifo_progress_after_destroy_and_address_reuse)
{
	struct smc_result res = {};
	unsigned long addr = (uintptr_t)pdevs[0];

	capacity = 2U;
	for (unsigned int cycle = 0U; cycle < 6U; cycle++) {
		unsigned long orphan_nonce;
		unsigned long replacement_nonce;

		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U, cycle % 3U));
		CHECK_EQUAL(1U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		orphan_nonce = pdevs[0]->ide_km.nonce;
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
		CHECK_EQUAL(1U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		smc_pdev_destroy(addr, &res);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_DEVICE, res.x[0]);
		UNSIGNED_LONGS_EQUAL(orphan_nonce, pdevs[0]->ide_km.nonce);
		destroy_endpoint(pdevs[0], comm);
		endpoint_live = false;
		CHECK_EQUAL(2U, accepted_count - retired_count);
		create_endpoint(pdevs[0], params);
		endpoint_live = true;
		UNSIGNED_LONGS_EQUAL(addr, tr_granule_addr(pdevs[0]->g_pdev));
		UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
		CHECK_FALSE(pdevs[0]->ide_km.completed);
		reset_counts();
		CHECK_EQUAL(E_RMM_BUSY, submit(0U, cycle % 3U));
		CHECK_EQUAL(0U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		UNSIGNED_LONGS_EQUAL(orphan_nonce, firmware_step());
		UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U, cycle % 3U));
		CHECK_EQUAL(1U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		UNSIGNED_LONGS_EQUAL(orphan_nonce, last_retired_nonce);
		replacement_nonce = pdevs[0]->ide_km.nonce;
		CHECK_TRUE(replacement_nonce > orphan_nonce);
		CHECK_FALSE(pdevs[0]->ide_km.completed);
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(0U));
		CHECK_EQUAL(0U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		UNSIGNED_LONGS_EQUAL(pdevs[1]->ide_km.nonce, firmware_step());
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(0U));
		dev_assign_ide_km_drain(addr);
		CHECK_EQUAL(0U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		UNSIGNED_LONGS_EQUAL(replacement_nonce, firmware_step());
		reset_counts();
		CHECK_EQUAL(E_RMM_OK, consume(0U));
		CHECK_EQUAL(E_RMM_INVAL, consume(0U));
		CHECK_EQUAL(E_RMM_OK, consume(1U));
		CHECK_EQUAL(E_RMM_INVAL, consume(1U));
		CHECK_EQUAL(1U, poll_count);
		CHECK_EQUAL(0U, submit_count);
		CHECK_EQUAL(accepted_count, retired_count);
		for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
			CHECK_EQUAL(IDE_KM_OP_FREE, glob_data_get_ide_state()->ops[i].state);
		}
	}
	CHECK_EQUAL(18U, accepted_count);
	for (unsigned int i = 0U; i < capacity; i++) {
		UNSIGNED_LONGS_EQUAL(0UL, firmware[i].nonce);
	}
}
