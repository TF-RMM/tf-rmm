/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <app_common.h>
#include <app_services.h>
}

#include <dev_assign_ide_test_helpers.h>

extern "C" {
#include <glob_data.h>
#include <granule.h>
#include <rmm_el3_ifc.h>
#include <test_helpers.h>
}

/* Model an owner polling while another CPU has reserved its request. */
static void poll_reserved_owner(struct dev_assign_ide_test_fixture *fixture)
{
	unsigned int before = fixture->poll_count;

	CHECK_EQUAL(E_RMM_IN_PROGRESS, fixture->consume(0U));
	CHECK_EQUAL(before, fixture->poll_count);
}

/* Check that sizing returns one page and preserves the expected usable count. */
static void check_ide_alloc_size(size_t root_ports, uint16_t el3_capacity, size_t expected_ops)
{
	size_t num_ops = SIZE_MAX;

	UNSIGNED_LONGS_EQUAL(GRANULE_SIZE,
		dev_assign_ide_alloc_size(root_ports, el3_capacity, &num_ops));
	UNSIGNED_LONGS_EQUAL(expected_ops, num_ops);
}

TEST_GROUP_BASE(dev_assign_ide_km_tests, dev_assign_ide_test_fixture) {};

/*
 * TC1: A blocked submission collects without locking the other owner.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_go(),
 *   dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Reclaim an unscheduled owner's EL3 slot without acquiring its PDEV lock.
 *
 * Method:
 *   Fill one slot with PDEV 0, make its result ready, hold its lock, and submit
 *   GO for PDEV 1. Then consume both results.
 *
 * Expected results:
 *   Two submission SMCs and one collection poll accept GO; PDEV 0 is untouched
 *   until its own read. Each result is consumed once.
 */
TEST(dev_assign_ide_km_tests, busy_collects_locked_owner_and_retries)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	respond(0U);
	reset_counts();
	granule_lock(pdevs[0]->g_pdev, GRANULE_STATE_PDEV);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U, 1U));
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	granule_unlock(pdevs[0]->g_pdev);
	CHECK_EQUAL(2U, submit_count);
	CHECK_EQUAL(1U, poll_count);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(E_RMM_INVAL, consume(0U));
	CHECK_EQUAL(1U, poll_count);
	respond(1U);
	CHECK_EQUAL(E_RMM_OK, consume(1U));
	CHECK_EQUAL(2U, poll_count);
}

/*
 * TC2: An accepted submission also triggers collection.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Cache an immediately available response in the reserved queue entry.
 *
 * Method:
 *   Submit with an immediately ready asynchronous response, then read it.
 *
 * Expected results:
 *   IN_PROGRESS, one submit and poll, no PDEV copy during collection, then OK without
 *   another EL3 call and INVAL on a second read.
 */
TEST(dev_assign_ide_km_tests, incomplete_collects_without_resubmission)
{
	initial_status = FIRME_SUCCESS;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(E_RMM_INVAL, consume(0U));
	CHECK_EQUAL(1U, submit_count);
	CHECK_EQUAL(1U, poll_count);
}

/*
 * TC3: BUSY recovery remains bounded for PROGRAM, GO and STOP.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_go(),
 *   dev_assign_ide_key_set_stop().
 *
 * Aim:
 *   Permit one immediate retry and at most three collection polls per call.
 *
 * Method:
 *   Fill three EL3 slots with incomplete requests; attempt each command for a
 *   fourth owner across five reschedules.
 *
 * Expected results:
 *   Every call returns BUSY after two submits and three polls; no rejected
 *   submission leaves a nonce, including after the third retry.
 */
TEST(dev_assign_ide_km_tests, busy_work_is_bounded_across_reschedules)
{
	capacity = 3U;
	for (unsigned int i = 0U; i < capacity; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	for (unsigned int kind = 0U; kind < 3U; kind++) {
		for (unsigned int pass = 0U; pass < 5U; pass++) {
			reset_counts();
			CHECK_EQUAL(E_RMM_BUSY, submit(4U, kind));
			CHECK_EQUAL(2U, submit_count);
			CHECK_EQUAL(3U, poll_count);
			UNSIGNED_LONGS_EQUAL(0UL, pdevs[4]->ide_km.nonce);
		}
	}
}

/*
 * TC4: Owner polling and collection share one invocation's query budget.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_set_poll(), dev_assign_ide_km_begin().
 *
 * Aim:
 *   Avoid querying the owner twice or restarting collection within one call.
 *
 * Method:
 *   Submit four incomplete requests, poll owner 3 twice without resetting the
 *   budget between reads, then make owner 3 ready and start a new call.
 *
 * Expected results:
 *   First call polls 3, 0, 1 once each and returns IN_PROGRESS on both reads. The
 *   next call retrieves owner 3 with one additional poll.
 */
TEST(dev_assign_ide_km_tests, owner_poll_shares_budget)
{
	capacity = 4U;
	for (unsigned int i = 0U; i < capacity; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	reset_counts();
	CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(3U));
	CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(3U, false));
	CHECK_EQUAL(3U, poll_count);
	UNSIGNED_LONGS_EQUAL(pdevs[3]->ide_km.nonce, poll_nonces[0]);
	UNSIGNED_LONGS_EQUAL(pdevs[0]->ide_km.nonce, poll_nonces[1]);
	UNSIGNED_LONGS_EQUAL(pdevs[1]->ide_km.nonce, poll_nonces[2]);
	respond(3U);
	CHECK_EQUAL(E_RMM_OK, consume(3U));
	CHECK_EQUAL(4U, poll_count);
}

/*
 * TC5: Collection prefers the caller's ECAM and stops after one response.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog().
 *
 * Aim:
 *   Recover capacity in the relevant ECAM before older work elsewhere.
 *
 * Method:
 *   Submit owner 0 in another ECAM, then owners 1 and 2 locally. Make all ready
 *   and submit owner 3 to the full firmware model.
 *
 * Expected results:
 *   Only owner 1 is polled, owner 3 is accepted on retry, and owner 0's older
 *   result remains in EL3.
 */
TEST(dev_assign_ide_km_tests, ecam_priority_and_first_completion)
{
	capacity = 3U;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U, 0U, TEST_ECAM + GRANULE_SIZE));
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(2U));
	for (unsigned int i = 0U; i < capacity; i++) {
		respond(i);
	}
	reset_counts();
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(3U));
	CHECK_EQUAL(1U, poll_count);
	CHECK_EQUAL(2U, submit_count);
	UNSIGNED_LONGS_EQUAL(pdevs[1]->ide_km.nonce, poll_nonces[0]);
	UNSIGNED_LONGS_EQUAL(pdevs[0]->ide_km.nonce, firmware[0].nonce);
}

/*
 * TC6: A full RMM queue needs delivery before another owned submission fits.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_km_drain().
 *
 * Aim:
 *   Trigger recovery for local BUSY without relying on an EL3 BUSY return.
 *
 * Method:
 *   Fill all 85 queue entries, complete owner 0, attempt owner 85, drain, then
 *   retry owner 85 on another communication.
 *
 * Expected results:
 *   First attempt polls once and returns BUSY without submitting; drain saves
 *   owner 0, and the next attempt is accepted.
 */
TEST(dev_assign_ide_km_tests, full_pending_queue_collects_then_drains)
{
	capacity = TEST_IDE_OPS;
	for (unsigned int i = 0U; i < capacity; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	respond(0U);
	reset_counts();
	CHECK_EQUAL(E_RMM_BUSY, submit(TEST_IDE_OPS));
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(1U, poll_count);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	dev_assign_ide_km_drain((uintptr_t)pdevs[TEST_IDE_OPS]);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(TEST_IDE_OPS));
	CHECK_EQUAL(E_RMM_OK, consume(0U));
}

/*
 * TC7: Collected responses occupy queue capacity until delivered.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_km_drain().
 *
 * Aim:
 *   Retain every accepted response without a separate response allocation.
 *
 * Method:
 *   Fill the RMM queue using ready responses and one EL3 slot, then submit
 *   owner 85, drain one response and retry.
 *
 * Expected results:
 *   Local BUSY makes no SMC when all entries are completed; one delivery frees
 *   capacity and the next submission is accepted.
 */
TEST(dev_assign_ide_km_tests, full_completed_queue_requires_drain)
{
	initial_status = FIRME_SUCCESS;
	for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	reset_counts();
	CHECK_EQUAL(E_RMM_BUSY, submit(TEST_IDE_OPS));
	CHECK_EQUAL(0U, poll_count);
	CHECK_EQUAL(0U, submit_count);
	dev_assign_ide_km_drain((uintptr_t)pdevs[TEST_IDE_OPS]);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(TEST_IDE_OPS));
	CHECK_EQUAL(1U, submit_count);
	CHECK_EQUAL(1U, poll_count);
}

/*
 * TC8: Drain skips locked owners and copies only one other result.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_drain().
 *
 * Aim:
 *   Bound copying without waiting for a PDEV lock or blocking later results.
 *
 * Method:
 *   Cache three responses, hold owner 0's lock, and drain for owner 2. Unlock
 *   owner 0 and drain twice more while excluding it on the first call.
 *
 * Expected results:
 *   Owners 1, 2 and 0 receive results in that order, at most one per call. No
 *   firmware polling occurs during drain.
 */
TEST(dev_assign_ide_km_tests, drain_skips_locked_and_current_owner)
{
	initial_status = FIRME_SUCCESS;
	for (unsigned int i = 0U; i < 3U; i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
	}
	reset_counts();
	granule_lock(pdevs[0]->g_pdev, GRANULE_STATE_PDEV);
	dev_assign_ide_km_drain((uintptr_t)pdevs[2]);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	CHECK_TRUE(pdevs[1]->ide_km.completed);
	CHECK_FALSE(pdevs[2]->ide_km.completed);
	granule_unlock(pdevs[0]->g_pdev);
	dev_assign_ide_km_drain((uintptr_t)pdevs[0]);
	CHECK_FALSE(pdevs[0]->ide_km.completed);
	CHECK_TRUE(pdevs[2]->ide_km.completed);
	dev_assign_ide_km_drain((uintptr_t)pdevs[3]);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(0U, poll_count);
}

/*
 * TC9: An owner cannot duplicate an in-flight collection poll.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Share the POLLING reservation between owner and collector.
 *
 * Method:
 *   During owner 1's collection of owner 0, invoke owner 0's poll from the
 *   firmware callback, then consume the completed response afterward.
 *
 * Expected results:
 *   The overlapping read returns IN_PROGRESS without another SMC; the later read
 *   succeeds. Total polls remains one.
 */
TEST(dev_assign_ide_km_tests, concurrent_owner_poll_uses_reservation)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	respond(0U);
	reset_counts();
	during_poll = poll_reserved_owner;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(1U, poll_count);
}

/*
 * TC10: Nonterminal polls retain the request and terminal failures reach its owner.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Preserve BUSY/INCOMPLETE and validate the successful response handle.
 *
 * Method:
 *   Poll one request through BUSY, INCOMPLETE and ABORTED. Submit again and
 *   return SUCCESS with an incorrect nonce.
 *
 * Expected results:
 *   BUSY leaves the nonce set and the next poll returns IN_PROGRESS. The terminal
 *   ABORTED and FAULT results each clear the nonce. The first three polls
 *   make three SMCs; the incorrect-nonce poll makes one SMC.
 */
TEST(dev_assign_ide_km_tests, poll_status_and_nonce_validation)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	reset_counts();
	respond(0U, FIRME_BUSY);
	CHECK_EQUAL(E_RMM_BUSY, consume(0U));
	CHECK_TRUE(pdevs[0]->ide_km.nonce != 0UL);
	respond(0U, FIRME_INCOMPLETE);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(0U));
	respond(0U, FIRME_ABORTED);
	CHECK_EQUAL(E_RMM_ABORTED, consume(0U));
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
	CHECK_EQUAL(3U, poll_count);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	reset_counts();
	respond(0U);
	wrong_handle = true;
	CHECK_EQUAL(E_RMM_FAULT, consume(0U));
	CHECK_EQUAL(1U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
}

static int call_ide_service(unsigned long service, struct app_data_cfg *app)
{
	struct app_service_result result;

	call_app_service(service, app, 0UL, 0UL, 0UL, 0UL, &result);
	return (int)result.x0;
}

/*
 * TC11: EL0 cannot select another PDEV's request/result context.
 *
 * Public APIs tested:
 *   call_app_service().
 *
 * Aim:
 *   Bind all IDE services to the PDEV containing the current DA app.
 *
 * Method:
 *   Call PROGRAM, GO, STOP and POLL from owner 0's app naming owner 1.
 *
 * Expected results:
 *   Each returns EINVAL with no firmware calls or nonce.
 */
TEST(dev_assign_ide_km_tests, reject_foreign_owner)
{
	struct service_rp_ide_op_struct params = {};
	struct app_data_cfg *app = &pdevs[0]->da_app_data;
	const unsigned long services[] = {
		APP_SERVICE_RP_IDE_KEY_PROGRAM, APP_SERVICE_RP_IDE_KEY_SET_GO,
		APP_SERVICE_RP_IDE_KEY_SET_STOP, APP_SERVICE_RP_IDE_KEY_SET_POLL
	};

	params.owner_id = (uintptr_t)pdevs[1];
	app->el2_shared_page = &params;
	granule_lock(pdevs[0]->g_pdev, GRANULE_STATE_PDEV);
	for (unsigned long service : services) {
		CHECK_EQUAL(-EINVAL, call_ide_service(service, app));
	}
	granule_unlock(pdevs[0]->g_pdev);
	app->el2_shared_page = NULL;
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(0U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
}

/*
 * TC12: Non-DA apps cannot interpret their storage as a PDEV IDE context.
 *
 * Public APIs tested:
 *   call_app_service().
 *
 * Aim:
 *   Reject other apps before deriving a containing PDEV.
 *
 * Method:
 *   Call all four IDE services with a standalone random-app configuration and
 *   owner 0's valid PDEV address.
 *
 * Expected results:
 *   Every call returns EINVAL without a firmware call or nonce.
 */
TEST(dev_assign_ide_km_tests, reject_non_da_app)
{
	struct service_rp_ide_op_struct params = {};
	struct app_data_cfg app = {};
	const unsigned long services[] = {
		APP_SERVICE_RP_IDE_KEY_PROGRAM, APP_SERVICE_RP_IDE_KEY_SET_GO,
		APP_SERVICE_RP_IDE_KEY_SET_STOP, APP_SERVICE_RP_IDE_KEY_SET_POLL
	};

	params.owner_id = (uintptr_t)pdevs[0];
	app.app_id = RMM_RANDOM_APP_ID;
	app.el2_shared_page = &params;
	for (unsigned long service : services) {
		CHECK_EQUAL(-EINVAL, call_ide_service(service, &app));
	}
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(0U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
}

/*
 * TC13: All IDE services use the containing PDEV's context and cached result.
 *
 * Public APIs tested:
 *   call_app_service(), dev_assign_ide_km_begin().
 *
 * Aim:
 *   Preserve the service ABI without adding a pointer to generic app data.
 *
 * Method:
 *   Leave app ownership NULL and use the PDEV's embedded IDE context. Submit
 *   PROGRAM, GO and STOP with immediately ready responses from owner 1's app,
 *   attempt each submission again, then consume its result through POLL.
 *
 * Expected results:
 *   Each submit returns -EINPROGRESS and each poll succeeds without another
 *   firmware call. Duplicate submissions return -EALREADY without extra calls; a
 *   second read returns EINVAL. Owner 0 stays empty and app ownership remains
 *   NULL throughout.
 */
TEST(dev_assign_ide_km_tests, app_services_use_pdev_context)
{
	struct service_rp_ide_op_struct params = {};
	struct app_data_cfg *app = &pdevs[1]->da_app_data;
	const unsigned long services[] = {
		APP_SERVICE_RP_IDE_KEY_PROGRAM, APP_SERVICE_RP_IDE_KEY_SET_GO,
		APP_SERVICE_RP_IDE_KEY_SET_STOP
	};

	initial_status = FIRME_SUCCESS;
	params.owner_id = (uintptr_t)pdevs[1];
	params.ecam_addr = TEST_ECAM;
	app->el2_shared_page = &params;
	granule_lock(pdevs[1]->g_pdev, GRANULE_STATE_PDEV);
	POINTERS_EQUAL(NULL, pdevs[1]->da_app_owner);
	for (unsigned long service : services) {
		dev_assign_ide_km_begin(&pdevs[1]->ide_km);
		CHECK_EQUAL(-EINPROGRESS, call_ide_service(service, app));
		CHECK_FALSE(pdevs[1]->ide_km.completed);
		CHECK_EQUAL(-EALREADY, call_ide_service(service, app));
		CHECK_EQUAL(0, call_ide_service(APP_SERVICE_RP_IDE_KEY_SET_POLL, app));
		CHECK_EQUAL(-EINVAL, call_ide_service(APP_SERVICE_RP_IDE_KEY_SET_POLL, app));
		POINTERS_EQUAL(NULL, pdevs[1]->da_app_owner);
	}
	granule_unlock(pdevs[1]->g_pdev);
	app->el2_shared_page = NULL;
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
	CHECK_EQUAL(3U, submit_count);
	CHECK_EQUAL(3U, poll_count);
}

/*
 * TC14: Terminal submission failures do not trigger retry or collection.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_go(),
 *   dev_assign_ide_key_set_stop().
 *
 * Aim:
 *   Keep unbounded Host retries restricted to retryable BUSY outcomes.
 *
 * Method:
 *   Return FIRME_INVALID_PARAMETERS and FIRME_OP_CONFLICT for fresh PROGRAM, GO
 *   and STOP submissions.
 *
 * Expected results:
 *   INVAL and OP_CONFLICT respectively, each with one FIRME submission,
 *   zero polls and no retained nonce.
 */
TEST(dev_assign_ide_km_tests, terminal_submission_error)
{
	const unsigned long statuses[] = { FIRME_INVALID_PARAMETERS, FIRME_OP_CONFLICT };
	const int expected[] = { E_RMM_INVAL, E_RMM_OP_CONFLICT };

	for (unsigned int kind = 0U; kind < 3U; kind++) {
		for (unsigned int i = 0U; i < ARRAY_SIZE(statuses); i++) {
			reset_counts();
			submit_status = statuses[i];
			CHECK_EQUAL(expected[i], submit(0U, kind));
			CHECK_EQUAL(1U, submit_count);
			CHECK_EQUAL(0U, poll_count);
			UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
		}
	}
}

/*
 * TC15: Multiple services within one invocation share the immediate retry limit.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_begin(), dev_assign_ide_key_set_go().
 *
 * Aim:
 *   Avoid restarting retry work before the app yields to the Host.
 *
 * Method:
 *   Return BUSY to two consecutive GO service calls under one budget, then
 *   reset the budget to model a Host reschedule and call GO again.
 *
 * Expected results:
 *   The calls return BUSY with two, one and two submission SMCs respectively,
 *   and no accepted request or firmware polls.
 */
TEST(dev_assign_ide_km_tests, retry_budget_is_shared_between_services)
{
	struct dev_assign_ide_ctx *ctx = &pdevs[0]->ide_km;

	submit_status = FIRME_BUSY;
	granule_lock(pdevs[0]->g_pdev, GRANULE_STATE_PDEV);
	dev_assign_ide_km_begin(ctx);
	for (unsigned int i = 0U; i < 2U; i++) {
		CHECK_EQUAL(E_RMM_BUSY, dev_assign_ide_key_set_go(
			TEST_ECAM, 0UL, 0UL, 0UL, 0UL, 0UL, ctx,
		tr_granule_addr(pdevs[0]->g_pdev)));
		CHECK_EQUAL(2U + i, submit_count);
	}
	dev_assign_ide_km_begin(ctx);
	CHECK_EQUAL(E_RMM_BUSY, dev_assign_ide_key_set_go(
		TEST_ECAM, 0UL, 0UL, 0UL, 0UL, 0UL, ctx,
		tr_granule_addr(pdevs[0]->g_pdev)));
	granule_unlock(pdevs[0]->g_pdev);
	CHECK_EQUAL(5U, submit_count);
	CHECK_EQUAL(0U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, ctx->nonce);
}

/*
 * TC16: Completion delivery requires the request owner's PDEV address.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_deliver().
 *
 * Aim:
 *   Diagnose a caller supplying a destination PA different from the request
 *   owner.
 *
 * Method:
 *   Pass a request naming PDEV 0 with PDEV 1's PA and a local empty context.
 *   The address precondition must fail before any PDEV or queue state is
 *   accessed.
 *
 * Expected results:
 *   The pdev_addr == request->owner_id assertion fires.
 */
ASSERT_TEST(dev_assign_ide_km_tests, delivery_checks_explicit_pdev_address)
{
	struct dev_assign_ide_ctx ctx = {};
	struct dev_assign_ide_request request = {};
	char check[] = "pdev_addr == request->owner_id";

	request.owner_id = (uintptr_t)pdevs[0];
	test_helpers_expect_assert_fail_with_check(true, check);
	(void)dev_assign_ide_km_deliver(&request, &ctx, (uintptr_t)pdevs[1]);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC17: Pending PROGRAM, GO and STOP requests survive image replacement.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), dev_assign_ide_key_prog(),
 *   dev_assign_ide_key_set_go(), dev_assign_ide_key_set_stop(),
 *   dev_assign_ide_key_set_poll(), glob_data_get_ide_state().
 *
 * Aim:
 *   Continue accepted firmware work without resubmitting it after LFA.
 *
 * Method:
 *   Submit three incomplete requests, rebind retained storage, poll while
 *   incomplete, then make all firmware responses successful and consume them.
 *
 * Expected results:
 *   IN_PROGRESS while pending, then OK for each original nonce, with no new
 *   submissions and exactly three polls to consume ready results.
 */
TEST(dev_assign_ide_km_tests, lfa_continues_pending_commands)
{
	unsigned long nonces[3];

	capacity = 3U;
	for (unsigned int i = 0U; i < ARRAY_SIZE(nonces); i++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i, i));
		nonces[i] = pdevs[i]->ide_km.nonce;
	}
	reload_ide_state();
	reset_counts();
	for (unsigned int i = 0U; i < ARRAY_SIZE(nonces); i++) {
		UNSIGNED_LONGS_EQUAL(nonces[i], pdevs[i]->ide_km.nonce);
		CHECK_EQUAL(E_RMM_IN_PROGRESS, consume(i));
	}
	CHECK_EQUAL(0U, submit_count);
	for (unsigned int i = 0U; i < ARRAY_SIZE(nonces); i++) {
		respond(i);
	}
	reset_counts();
	for (unsigned int i = 0U; i < ARRAY_SIZE(nonces); i++) {
		CHECK_EQUAL(E_RMM_OK, consume(i));
		UNSIGNED_LONGS_EQUAL(nonces[i], poll_nonces[i]);
	}
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(3U, poll_count);
}

/*
 * TC18: Completions in both storage locations survive image replacement.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), dev_assign_ide_key_prog(),
 *   dev_assign_ide_km_drain(), dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Preserve results already removed from firmware across LFA.
 *
 * Method:
 *   Cache PDEV 0's result in its context and PDEV 1's result in the queue,
 *   rebind retained storage, and read each result twice.
 *
 * Expected results:
 *   Each first read returns OK and each second read returns INVAL, without a
 *   firmware poll or submission after rebinding.
 */
TEST(dev_assign_ide_km_tests, lfa_preserves_cached_completions)
{
	capacity = 2U;
	initial_status = FIRME_SUCCESS;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	dev_assign_ide_km_drain((uintptr_t)pdevs[1]);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(1U));
	CHECK_FALSE(pdevs[1]->ide_km.completed);
	reload_ide_state();
	reset_counts();
	for (unsigned int i = 0U; i < 2U; i++) {
		CHECK_EQUAL(E_RMM_OK, consume(i));
		CHECK_EQUAL(E_RMM_INVAL, consume(i));
	}
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(0U, poll_count);
}

/*
 * TC19: An empty queue does not permit nonce reuse after image replacement.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), dev_assign_ide_key_prog(),
 *   dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Preserve the allocation sequence even after all work has been consumed.
 *
 * Method:
 *   Submit and consume a request, rebind its now-empty retained queue, then
 *   submit again for the same PDEV and keyset.
 *
 * Expected results:
 *   The new submission returns IN_PROGRESS with a strictly newer nonce and completes
 *   successfully.
 */
TEST(dev_assign_ide_km_tests, lfa_preserves_nonce_after_queue_empties)
{
	unsigned long nonce;

	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	nonce = pdevs[0]->ide_km.nonce;
	respond(0U);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	reload_ide_state();
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	CHECK_TRUE(pdevs[0]->ide_km.nonce > nonce);
	respond(0U);
	CHECK_EQUAL(E_RMM_OK, consume(0U));
}

/*
 * TC20: Image replacement requires all firmware polls to have returned.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init().
 *
 * Aim:
 *   Diagnose a violation of LFA quiescence before binding retained storage.
 *
 * Method:
 *   Bind a local table containing an entry still reserved as POLLING.
 *
 * Expected results:
 *   The entry-state assertion fires before changing the binding.
 */
ASSERT_TEST(dev_assign_ide_km_tests, lfa_requires_quiescent_queue)
{
	struct dev_assign_ide_state state = {};

	state.header.num_ops = 1UL;
	state.ops[0].state = IDE_KM_OP_POLLING;
	test_helpers_expect_assert_fail(true);
	dev_assign_ide_km_init(&state);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC21: A manifest-sized queue with no entries cannot accept asynchronous work.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), dev_assign_ide_key_prog().
 *
 * Aim:
 *   Handle the zero-Root-Port case without accessing a nonexistent entry.
 *
 * Method:
 *   Bind an empty queue header, submit PROGRAM and restore boot storage.
 *
 * Expected results:
 *   BUSY without any firmware submission or poll; no PDEV nonce.
 */
TEST(dev_assign_ide_km_tests, empty_queue_rejects_work)
{
	struct dev_assign_ide_state empty = {};
	int rc;

	empty.header.next_handle = 1UL;
	dev_assign_ide_km_init(&empty);
	rc = submit(0U);
	dev_assign_ide_km_init(glob_data_get_ide_state());
	CHECK_EQUAL(E_RMM_BUSY, rc);
	CHECK_EQUAL(0U, submit_count);
	CHECK_EQUAL(0U, poll_count);
	UNSIGNED_LONGS_EQUAL(0UL, pdevs[0]->ide_km.nonce);
}

/*
 * TC22: An unspecified EL3 capacity falls back to the capped Root Port budget.
 *
 * Public APIs tested:
 *   dev_assign_ide_alloc_size().
 *
 * Aim:
 *   Bound and align the allocation without adding entries for padding.
 *
 * Method:
 *   With EL3 capacity zero, size queues for 0, 2, 10, 11 and SIZE_MAX Root
 *   Ports. The 16-byte header and 48-byte entries allow 85 entries per page.
 *
 * Expected results:
 *   Each allocation is one page, with usable capacities of 0, 16, 80, 85 and 85
 *   respectively; even an empty queue needs its header page.
 */
TEST(dev_assign_ide_km_tests, unspecified_capacity_uses_capped_manifest_budget)
{
	check_ide_alloc_size(0UL, 0U, 0UL);
	check_ide_alloc_size(2UL, 0U, 16UL);
	check_ide_alloc_size(10UL, 0U, 80UL);
	check_ide_alloc_size(11UL, 0U, 85UL);
	check_ide_alloc_size(SIZE_MAX, 0U, 85UL);
}

/*
 * TC23: Nonzero advertised capacities override the manifest, capped to one page.
 *
 * Public APIs tested:
 *   firme_init(), rmm_el3_ifc_ide_max_ops(), dev_assign_ide_alloc_size().
 *
 * Aim:
 *   Decode the 16-bit field and align storage without inflating usable
 *   capacity.
 *
 * Method:
 *   Advertise 1, 8, 84, 85, 86 and 65535 with unused bits set, then size queues
 *   for zero, two and SIZE_MAX Root Ports after each discovery.
 *
 * Expected results:
 *   Decoded limits match the advertised counts. Each allocation is one page
 *   with 1, 8, 84, 85, 85 or 85 usable entries, irrespective of unused bits or
 *   Root Port count.
 */
TEST(dev_assign_ide_km_tests, advertised_capacity_is_capped_at_one_page)
{
	const struct {
		uint16_t advertised;
		size_t expected;
	} limits[] = {
		{1U, 1UL}, {8U, 8UL}, {84U, 84UL},
		{85U, 85UL}, {86U, 85UL}, {UINT16_MAX, 85UL}
	};

	for (unsigned int i = 0U; i < ARRAY_SIZE(limits); i++) {
		uint16_t limit;

		ide_feature_reg1 = (~0UL << 16U) | limits[i].advertised;
		CHECK_TRUE(firme_init());
		limit = rmm_el3_ifc_ide_max_ops();
		UNSIGNED_LONGS_EQUAL(limits[i].advertised, limit);
		check_ide_alloc_size(0UL, limit, limits[i].expected);
		check_ide_alloc_size(2UL, limit, limits[i].expected);
		check_ide_alloc_size(SIZE_MAX, limit, limits[i].expected);
	}
}

/*
 * TC24: Missing or zero capacity discovery selects the manifest fallback.
 *
 * Public APIs tested:
 *   firme_init(), rmm_el3_ifc_ide_max_ops(), dev_assign_ide_alloc_size().
 *
 * Aim:
 *   Avoid retaining an obsolete advertised limit after rediscovery.
 *
 * Method:
 *   Discover capacity 7, then return NOT_SUPPORTED for register 1, and finally
 *   return SUCCESS with only unused bits set and the count field zero.
 *
 * Expected results:
 *   IDE remains supported; both later discoveries return zero capacity and two
 *   Root Ports yield a one-page allocation with 16 usable entries.
 */
TEST(dev_assign_ide_km_tests, missing_or_zero_capacity_uses_manifest)
{
	ide_feature_reg1 = 7UL;
	CHECK_TRUE(firme_init());
	UNSIGNED_LONGS_EQUAL(7UL, rmm_el3_ifc_ide_max_ops());
	ide_feature_reg1_present = false;
	CHECK_TRUE(firme_init());
	CHECK_TRUE(rmm_el3_ifc_ide_firme_supported());
	UNSIGNED_LONGS_EQUAL(0UL, rmm_el3_ifc_ide_max_ops());
	check_ide_alloc_size(2UL, rmm_el3_ifc_ide_max_ops(), 16UL);
	ide_feature_reg1_present = true;
	ide_feature_reg1 = ~0UL << 16U;
	CHECK_TRUE(firme_init());
	CHECK_TRUE(rmm_el3_ifc_ide_firme_supported());
	UNSIGNED_LONGS_EQUAL(0UL, rmm_el3_ifc_ide_max_ops());
	check_ide_alloc_size(2UL, rmm_el3_ifc_ide_max_ops(), 16UL);
}

/*
 * TC25: LFA reuses retained queue capacity rather than resizing pending work.
 *
 * Public APIs tested:
 *   dev_assign_ide_km_init(), rmm_el3_ifc_ide_max_ops(),
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll().
 *
 * Aim:
 *   Restrict queue sizing to cold boot.
 *
 * Method:
 *   Submit a pending request in the 85-entry queue, advertise capacity 4,
 *   rebind retained storage, then complete the original firmware request.
 *
 * Expected results:
 *   Discovery reports 4 but storage retains 85 entries; polling returns OK
 *   without resubmitting the request.
 */
TEST(dev_assign_ide_km_tests, lfa_keeps_retained_capacity)
{
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U));
	ide_feature_reg1 = 4UL;
	reload_ide_state();
	UNSIGNED_LONGS_EQUAL(4UL, rmm_el3_ifc_ide_max_ops());
	UNSIGNED_LONGS_EQUAL(85UL, reloaded_ide.header.num_ops);
	respond(0U);
	reset_counts();
	CHECK_EQUAL(E_RMM_OK, consume(0U));
	CHECK_EQUAL(0U, submit_count);
}

/*
 * TC26: New owners make progress through full request and response queues.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_go(),
 *   dev_assign_ide_key_set_stop(), dev_assign_ide_key_set_poll(),
 *   dev_assign_ide_km_drain().
 *
 * Aim:
 *   Recover capacity despite a Host that keeps submitting new requests and
 *   never schedules older owners to consume their responses during submission.
 *
 * Method:
 *   Use EL3 capacities 1, 4 and 85 with one completion buffer and 85 RMM slots.
 *   Fill EL3, then submit from each remaining owner up to 93. First retry with
 *   EL3 stalled, then let FIFO execution complete one request. Drain once per
 *   invocation and allow at most two invocations to accept the new request.
 *   Finally schedule only the newest owner until firmware empties, then check
 *   all saved results. Firmware advances between Host calls, not inside polls.
 *
 * Expected results:
 *   Stalled retries return BUSY without retaining a nonce. Each ready response
 *   is collected in FIFO order and new work returns IN_PROGRESS within two calls.
 *   No call exceeds two submissions or three polls. All 279 accepted requests
 *   retire exactly once, reads return OK then INVAL, and every RMM slot is free.
 */
TEST(dev_assign_ide_km_tests, fifo_progress_under_continuous_new_owners)
{
	const unsigned int capacities[] = { 1U, 4U, TEST_IDE_OPS };
	unsigned long previous_nonce = 0UL;

	for (unsigned int slots : capacities) {
		capacity = slots;
		for (unsigned int owner = 0U; owner < capacity; owner++) {
			reset_counts();
			CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(owner, owner % 3U));
			CHECK_TRUE(submit_count <= 2U);
			CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		}
		for (unsigned int owner = capacity; owner < TEST_PDEVS; owner++) {
			unsigned long completed;
			int rc;

			reset_counts();
			CHECK_EQUAL(E_RMM_BUSY, submit(owner, owner % 3U));
			CHECK_TRUE(submit_count <= 2U);
			CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
			UNSIGNED_LONGS_EQUAL(0UL, pdevs[owner]->ide_km.nonce);
			completed = firmware_step();
			CHECK_TRUE(completed > previous_nonce);
			previous_nonce = completed;
			/* A full completion buffer stops EL3 until RMM retrieves it. */
			UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
			reset_counts();
			rc = submit(owner, owner % 3U);
			CHECK_EQUAL(capacity == TEST_IDE_OPS ? E_RMM_BUSY : E_RMM_IN_PROGRESS, rc);
			CHECK_TRUE(submit_count <= 2U);
			CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
			dev_assign_ide_km_drain((uintptr_t)pdevs[owner]);
			if (rc == E_RMM_BUSY) {
				/* Local response storage must be delivered before retrying. */
				reset_counts();
				rc = submit(owner, owner % 3U);
				dev_assign_ide_km_drain((uintptr_t)pdevs[owner]);
				CHECK_TRUE(submit_count <= 2U);
				CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
			}
			CHECK_EQUAL(E_RMM_IN_PROGRESS, rc);
			UNSIGNED_LONGS_EQUAL(completed, last_retired_nonce);
		}
		for (unsigned int owner = TEST_PDEVS - capacity; owner < TEST_PDEVS; owner++) {
			unsigned long completed = firmware_step();
			int expected = owner == TEST_PDEVS - 1U ? E_RMM_OK : E_RMM_IN_PROGRESS;

			UNSIGNED_LONGS_EQUAL(pdevs[owner]->ide_km.nonce, completed);
			CHECK_TRUE(completed > previous_nonce);
			previous_nonce = completed;
			reset_counts();
			CHECK_EQUAL(expected, consume(TEST_PDEVS - 1U));
			dev_assign_ide_km_drain((uintptr_t)pdevs[TEST_PDEVS - 1U]);
			UNSIGNED_LONGS_EQUAL(completed, last_retired_nonce);
			CHECK_EQUAL(0U, submit_count);
			CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		}
		reset_counts();
		for (unsigned int owner = 0U; owner < TEST_PDEVS - 1U; owner++) {
			CHECK_TRUE(pdevs[owner]->ide_km.completed);
			CHECK_EQUAL(E_RMM_OK, consume(owner));
			CHECK_EQUAL(E_RMM_INVAL, consume(owner));
		}
		CHECK_EQUAL(E_RMM_INVAL, consume(TEST_PDEVS - 1U));
		CHECK_EQUAL(0U, poll_count);
		CHECK_EQUAL(accepted_count, retired_count);
		UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
		for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
			CHECK_EQUAL(IDE_KM_OP_FREE, glob_data_get_ide_state()->ops[i].state);
			UNSIGNED_LONGS_EQUAL(0UL, firmware[i].nonce);
		}
	}
	CHECK_EQUAL(3U * TEST_PDEVS, accepted_count);
}

/*
 * TC27: Scheduling only the newest owner cannot strand older FIFO work.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_go(),
 *   dev_assign_ide_key_set_stop(), dev_assign_ide_key_set_poll(),
 *   dev_assign_ide_km_drain().
 *
 * Aim:
 *   Let one scheduled PDEV reclaim finite firmware capacity while every other
 *   owner withholds reads, without losing their saved results.
 *
 * Method:
 *   Fill 85 EL3 and RMM slots. With one EL3 completion buffer, finish one FIFO
 *   entry per step and poll only owner 84, draining once at each call's exit.
 *   Leave owners 0..83 unread and run another 170 PROGRAM/GO/STOP requests
 *   exclusively for owner 84.
 *
 * Expected results:
 *   Owner 84 returns IN_PROGRESS for the first 84 steps, then OK. All older owners
 *   retain successful results. Every later request returns IN_PROGRESS then OK;
 *   255 requests retire, each call uses at most three polls, and no RMM or
 *   firmware queue entry remains occupied despite the 84 unread PDEV results.
 */
TEST(dev_assign_ide_km_tests, fifo_progress_with_only_one_scheduled_owner)
{
	const unsigned int owner = TEST_IDE_OPS - 1U;

	capacity = TEST_IDE_OPS;
	for (unsigned int i = 0U; i < capacity; i++) {
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(i));
		CHECK_EQUAL(1U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
	}
	for (unsigned int i = 0U; i < capacity; i++) {
		unsigned long completed = firmware_step();

		UNSIGNED_LONGS_EQUAL(pdevs[i]->ide_km.nonce, completed);
		UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
		reset_counts();
		CHECK_EQUAL(i == owner ? E_RMM_OK : E_RMM_IN_PROGRESS, consume(owner));
		dev_assign_ide_km_drain((uintptr_t)pdevs[owner]);
		UNSIGNED_LONGS_EQUAL(completed, last_retired_nonce);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		CHECK_EQUAL(0U, submit_count);
	}
	for (unsigned int i = 0U; i < 2U * TEST_IDE_OPS; i++) {
		reset_counts();
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(owner, i % 3U));
		CHECK_EQUAL(1U, submit_count);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		UNSIGNED_LONGS_EQUAL(pdevs[owner]->ide_km.nonce, firmware_step());
		reset_counts();
		CHECK_EQUAL(E_RMM_OK, consume(owner));
		dev_assign_ide_km_drain((uintptr_t)pdevs[owner]);
		CHECK_EQUAL(1U, poll_count);
		CHECK_EQUAL(0U, submit_count);
	}
	for (unsigned int i = 0U; i < owner; i++) {
		CHECK_TRUE(pdevs[i]->ide_km.completed);
		CHECK_EQUAL(E_RMM_OK, pdevs[i]->ide_km.result);
	}
	CHECK_EQUAL(3U * TEST_IDE_OPS, accepted_count);
	CHECK_EQUAL(accepted_count, retired_count);
	for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
		CHECK_EQUAL(IDE_KM_OP_FREE, glob_data_get_ide_state()->ops[i].state);
		UNSIGNED_LONGS_EQUAL(0UL, firmware[i].nonce);
	}
}

/*
 * TC28: A shared EL3 FIFO must progress when the Host switches ECAMs.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll(),
 *   dev_assign_ide_km_drain().
 *
 * Aim:
 *   Prevent newer work on the scheduled ECAM from hiding the older response
 *   that blocks a shared firmware completion buffer on another ECAM.
 *
 * Method:
 *   Fill four EL3 slots: owner 0 on another ECAM, then owners 1..3 locally.
 *   Complete only owner 0 in a one-response FIFO. Repeatedly submit owner 4
 *   locally, never scheduling owner 0, and drain once per call.
 *
 * Expected results:
 *   Owner 4 is accepted within two calls, each bounded by two submissions and
 *   three polls. Owner 0's result is retired and delivered, freeing the shared
 *   firmware buffer so the next FIFO entry can execute.
 */
TEST(dev_assign_ide_km_tests, fifo_progress_when_host_switches_ecam)
{
	unsigned long completed;
	int rc = E_RMM_BUSY;

	capacity = 4U;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U, 0U, TEST_ECAM + GRANULE_SIZE));
	for (unsigned int owner = 1U; owner < capacity; owner++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(owner));
	}
	completed = firmware_step();
	UNSIGNED_LONGS_EQUAL(pdevs[0]->ide_km.nonce, completed);
	UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
	for (unsigned int attempt = 0U; attempt < 2U && rc == E_RMM_BUSY; attempt++) {
		reset_counts();
		rc = submit(4U);
		dev_assign_ide_km_drain((uintptr_t)pdevs[4]);
		CHECK_TRUE(submit_count <= 2U);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
	}
	CHECK_EQUAL(E_RMM_IN_PROGRESS, rc);
	UNSIGNED_LONGS_EQUAL(completed, last_retired_nonce);
	CHECK_TRUE(pdevs[0]->ide_km.completed);
	CHECK_EQUAL(E_RMM_OK, consume(0U, true, TEST_ECAM + GRANULE_SIZE));
	UNSIGNED_LONGS_EQUAL(pdevs[1]->ide_km.nonce, firmware_step());
}

/*
 * TC29: Owner polling reserves collection budget for a blocked remote FIFO head.
 *
 * Public APIs tested:
 *   dev_assign_ide_key_prog(), dev_assign_ide_key_set_poll(),
 *   dev_assign_ide_km_drain().
 *
 * Aim:
 *   Recover a shared firmware completion buffer across ECAMs even after the
 *   caller's own poll has consumed one of the three available queries.
 *
 * Method:
 *   Fill four EL3 slots with owner 0 on another ECAM followed by local owners
 *   1..3. Complete the FIFO head into the only response buffer, then poll only
 *   owner 3, advancing firmware once and draining once per invocation.
 *
 * Expected results:
 *   The first call polls owner 3, local owner 1 and remote owner 0, returning
 *   IN_PROGRESS and freeing the response buffer. Subsequent calls collect owners 1
 *   and 2 before owner 3 returns OK. All four accepted requests retire and the
 *   RMM queue empties without scheduling owners 0..2 or exceeding three polls.
 */
TEST(dev_assign_ide_km_tests, fifo_progress_when_only_foreign_owner_is_polled)
{
	capacity = 4U;
	CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(0U, 0U, TEST_ECAM + GRANULE_SIZE));
	for (unsigned int owner = 1U; owner < capacity; owner++) {
		CHECK_EQUAL(E_RMM_IN_PROGRESS, submit(owner));
	}
	for (unsigned int owner = 0U; owner < capacity; owner++) {
		unsigned long completed = firmware_step();

		UNSIGNED_LONGS_EQUAL(pdevs[owner]->ide_km.nonce, completed);
		UNSIGNED_LONGS_EQUAL(0UL, firmware_step());
		reset_counts();
		CHECK_EQUAL(owner == 3U ? E_RMM_OK : E_RMM_IN_PROGRESS, consume(3U));
		dev_assign_ide_km_drain((uintptr_t)pdevs[3]);
		CHECK_TRUE(poll_count <= DEV_ASSIGN_IDE_POLL_MAX);
		CHECK_EQUAL(0U, submit_count);
		UNSIGNED_LONGS_EQUAL(completed, last_retired_nonce);
		if (owner == 0U) {
			CHECK_EQUAL(3U, poll_count);
			UNSIGNED_LONGS_EQUAL(pdevs[3]->ide_km.nonce, poll_nonces[0]);
			UNSIGNED_LONGS_EQUAL(pdevs[1]->ide_km.nonce, poll_nonces[1]);
			UNSIGNED_LONGS_EQUAL(completed, poll_nonces[2]);
		}
	}
	CHECK_EQUAL(4U, accepted_count);
	CHECK_EQUAL(accepted_count, retired_count);
	for (unsigned int owner = 0U; owner < 3U; owner++) {
		CHECK_TRUE(pdevs[owner]->ide_km.completed);
		CHECK_EQUAL(E_RMM_OK, pdevs[owner]->ide_km.result);
	}
	for (unsigned int i = 0U; i < TEST_IDE_OPS; i++) {
		CHECK_EQUAL(IDE_KM_OP_FREE, glob_data_get_ide_state()->ops[i].state);
		UNSIGNED_LONGS_EQUAL(0UL, firmware[i].nonce);
	}
}
