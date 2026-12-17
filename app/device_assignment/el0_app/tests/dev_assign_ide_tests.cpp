/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <app_common.h>
#include <dev_assign_private.h>
#include <el0_app_helpers.h>
#include <errno.h>
#include <library/pci_ide_km_requester_lib.h>
#include <library/spdm_crypt_lib.h>
#include <string.h>
}

static unsigned char heap[HEAP_PAGE_COUNT * GRANULE_SIZE] __aligned(GRANULE_SIZE);
static unsigned char shared[GRANULE_SIZE] __aligned(GRANULE_SIZE);
static struct dev_assign_info *info;
static int replies[16];
static size_t reply_count;
static size_t reply_index;
static unsigned long services[64];
static size_t service_count;
static unsigned int random_calls;
static unsigned int endpoint_prog;
static unsigned int endpoint_go;
static unsigned int endpoint_stop;
static unsigned int queries;
static unsigned int unlocks;
static unsigned int deinits;
static unsigned int fail_endpoint_stop;
static unsigned long defer_service;
static bool in_flight;
static bool stream_locked;
static unsigned int yields;
static unsigned int abort_at_yield;
static unsigned int fail_random_call;
static void (*check_wait)(void);

/* Provide isolated heap and shared memory to the real app entry point. */
extern "C" void *get_heap_start(void)
{
	return heap;
}
/* Supply the private app/core shared page for every entry. */
extern "C" void *get_shared_mem_start(void)
{
	return shared;
}

/* Tests inspect status directly; production error logging is intentionally quiet. */
extern "C" void rmm_log(const char *, ...)
{
}

/* Check the firmware RSP_WAIT exit, then model a normal or abort Host resume. */
extern "C" void el0_app_yield(void)
{
	struct dev_comm_exit_shared *output = (struct dev_comm_exit_shared *)shared;
	struct rmi_dev_comm_exit *exit_args = (struct rmi_dev_comm_exit *)shared;
	struct rmi_dev_comm_enter *enter_args = (struct rmi_dev_comm_enter *)shared;

	CHECK_EQUAL(RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT, exit_args->flags);
	CHECK_EQUAL(0UL, exit_args->req_len);
	CHECK_EQUAL(0U, exit_args->timeout);
	CHECK_EQUAL(0U, output->cached_digest.len);
	CHECK_EQUAL(CACHE_TYPE_NONE, output->cached_digest_type);
	CHECK_EQUAL(DEV_ASSIGN_OP_PARAMS_NONE, output->dev_assign_op_params.param_type);
	yields++;
	CHECK_TRUE(yields <= 16U);
	if (check_wait != NULL) {
		check_wait();
	}
	/* Shared service arguments must be rebuilt after every yield. */
	(void)memset(shared, 0xff, sizeof(shared));
	(void)memset(enter_args, 0, sizeof(*enter_args));
	if (yields == abort_at_yield) {
		enter_args->status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
	}
}

/* Generate distinguishable RX/TX keys. */
extern "C" bool libspdm_get_random_number(size_t size, uint8_t *out)
{
	CHECK_TRUE(random_calls < 2U);
	random_calls++;
	(void)memset(out, (int)(random_calls * 0x11U), size);
	return random_calls != fail_random_call;
}

/*
 * Model one outstanding EL3 operation, with explicit submit-versus-poll checks.
 * A deferred submission and its first poll both return INCOMPLETE to force a wait.
 */
extern "C" unsigned long el0_app_service_call(unsigned long service,
		unsigned long slot, unsigned long rx, unsigned long substream, unsigned long)
{
	struct service_rp_ide_op_struct *params = (struct service_rp_ide_op_struct *)shared;
	int rc = 0;

	CHECK_TRUE(substream < 3UL);
	CHECK_TRUE(slot <= 1UL);
	UNSIGNED_LONGS_EQUAL(info->ecam_addr, params->ecam_addr);
	UNSIGNED_LONGS_EQUAL(info->rp_id, params->rp_id);
	UNSIGNED_LONGS_EQUAL(info->ide_sid, params->ide_sid);
	UNSIGNED_LONGS_EQUAL((uintptr_t)info->dev_handle, params->owner_id);
	CHECK_EQUAL(service == APP_SERVICE_RP_IDE_KEY_SET_POLL, in_flight);
	if (service == APP_SERVICE_RP_IDE_KEY_PROGRAM) {
		unsigned char expected[32];

		(void)memset(expected, (rx != 0UL) ? 0x11 : 0x22, sizeof(expected));
		MEMCMP_EQUAL(expected, params->key, sizeof(expected));
	}
	CHECK_TRUE(service_count < ARRAY_SIZE(services));
	services[service_count++] = service;
	if (reply_index < reply_count) {
		rc = replies[reply_index++];
	} else if (service == defer_service) {
		rc = -EINPROGRESS;
		defer_service = (service == APP_SERVICE_RP_IDE_KEY_SET_POLL) ?
			0UL : APP_SERVICE_RP_IDE_KEY_SET_POLL;
	}
	if (rc == -EINPROGRESS) {
		in_flight = true;
	} else if ((service == APP_SERVICE_RP_IDE_KEY_SET_POLL) && (rc != -EBUSY)) {
		in_flight = false;
	}
	return (unsigned long)(long)rc;
}

extern "C" void el0_app_service_call4(unsigned long, unsigned long,
		unsigned long, unsigned long, unsigned long, struct app_service_result *)
{
	FAIL("Unexpected four-result app service call");
}

/* Model successful DVSEC setup and count teardown so pending work cannot release it. */
extern "C" int dvsec_init(struct dev_assign_info *)
{
	return 0;
}
/* Model a successfully locked stream. */
extern "C" int dvsec_stream_lock(struct dev_assign_info *)
{
	return 0;
}
/* Supply the stream state checked before refresh starts. */
extern "C" bool dvsec_is_stream_locked(struct dev_assign_info *)
{
	return stream_locked;
}
/* Count stream unlocks to detect premature cleanup. */
extern "C" int dvsec_stream_unlock(struct dev_assign_info *)
{
	unlocks++;
	return 0;
}
/* Count DVSEC releases after teardown. */
extern "C" int dvsec_deinit(struct dev_assign_info *)
{
	deinits++;
	return 0;
}
/* Provide the unrelated TDISP service dependency. */
extern "C" int dvsec_tdisp_enable(struct dev_assign_info *)
{
	return 0;
}
/* Provide the unrelated TDISP status dependency. */
extern "C" bool dvsec_is_tdisp_enabled(struct dev_assign_info *)
{
	return true;
}

/* Endpoint calls complete synchronously here, before the root-port wait boundary. */
extern "C" libspdm_return_t pci_ide_km_query(const void *, void *, const uint32_t *,
		uint8_t, uint8_t *, uint8_t *, uint8_t *, uint8_t *, uint32_t *, uint32_t *)
{
	queries++;
	return LIBSPDM_STATUS_SUCCESS;
}
/* Acknowledge endpoint key programming without an SPDM transport. */
extern "C" libspdm_return_t pci_ide_km_key_prog(const void *, void *, const uint32_t *,
		uint8_t, uint8_t, uint8_t, const pci_ide_km_aes_256_gcm_key_buffer_t *,
		uint8_t *ack)
{
	endpoint_prog++;
	*ack = PCI_IDE_KM_KP_ACK_STATUS_SUCCESS;
	return LIBSPDM_STATUS_SUCCESS;
}
/* Count completed endpoint GO exchanges. */
extern "C" libspdm_return_t pci_ide_km_key_set_go(const void *, void *, const uint32_t *,
		uint8_t, uint8_t, uint8_t)
{
	endpoint_go++;
	return LIBSPDM_STATUS_SUCCESS;
}
/* Count endpoint STOP exchanges and optionally fail a selected request. */
extern "C" libspdm_return_t pci_ide_km_key_set_stop(const void *, void *, const uint32_t *,
		uint8_t, uint8_t, uint8_t)
{
	endpoint_stop++;
	return (endpoint_stop == fail_endpoint_stop) ?
		LIBSPDM_STATUS_SEND_FAIL : LIBSPDM_STATUS_SUCCESS;
}

/* Replace the firmware reply script without changing the outstanding operation. */
static void queue_replies(const int *results, size_t count)
{
	CHECK_TRUE(count <= ARRAY_SIZE(replies));
	(void)memcpy(replies, results, count * sizeof(*results));
	reply_count = count;
	reply_index = 0U;
}

/* Run the app on one stack and check that completion clears the firmware wait flag. */
static int enter(unsigned long command, unsigned char status = RMI_DEV_COMM_ENTER_STATUS_NONE)
{
	struct dev_comm_enter_shared *args = (struct dev_comm_enter_shared *)shared;
	struct dev_comm_exit_shared *output = (struct dev_comm_exit_shared *)shared;
	int rc;

	(void)memset(shared, 0, sizeof(shared));
	args->rmi_dev_comm_enter.status = status;
	rc = (int)el0_app_entry_func(command, 0UL, 0UL, 0UL, 0UL);
	CHECK_EQUAL(0UL, output->rmi_dev_comm_exit.flags & RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT);
	return rc;
}

/* Setup waits after programming the keys and before issuing GO. */
static void check_setup_wait(void)
{
	CHECK_EQUAL(6U, endpoint_prog);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_EQUAL(2U, random_calls);
	CHECK_FALSE(info->ide_active);
}

/* A pending RX GO must not commit the next key slot or begin endpoint TX GO. */
static void check_go_wait(void)
{
	CHECK_EQUAL(0U, info->ide_kslot_cur);
	CHECK_EQUAL(3U, endpoint_go);
}

/* A pending TX STOP must not start RX STOP or release DVSEC resources. */
static void check_stop_wait(void)
{
	CHECK_EQUAL(3U, endpoint_stop);
	CHECK_EQUAL(0U, unlocks);
	CHECK_EQUAL(0U, deinits);
}

/* An endpoint TX failure must remain pending while root-port RX STOP waits. */
static void check_failed_stop_wait(void)
{
	CHECK_EQUAL(4U, endpoint_stop);
	CHECK_EQUAL(0U, unlocks);
	CHECK_EQUAL(0U, deinits);
}

TEST_GROUP(dev_assign_ide_tests) {
	TEST_SETUP()
	{
		(void)memset(heap, 0, sizeof(heap));
		info = heap_start_to_dev_assign_info((uintptr_t)heap);
		info->shared_buf = shared;
		info->has_ide = true;
		info->ecam_addr = 0x10000000UL;
		info->rp_id = 0x100U;
		info->ide_sid = 7UL;
		info->dev_handle = (void *)0x20000000UL;
		reply_count = reply_index = service_count = 0U;
		random_calls = endpoint_prog = endpoint_go = endpoint_stop = queries = 0U;
		unlocks = deinits = fail_endpoint_stop = 0U;
		defer_service = 0UL;
		in_flight = false;
		stream_locked = true;
		yields = abort_at_yield = fail_random_call = 0U;
		check_wait = NULL;
	}
};

/*
 * TC1: Resume FIRME submissions and polls on the suspended stack.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Preserve progress and keys across BUSY and INCOMPLETE yields.
 *
 * Method:
 *   Return BUSY, INCOMPLETE, BUSY, INCOMPLETE, SUCCESS; resume each yield with
 *   NONE, overwriting shared service parameters between calls.
 *
 * Expected results:
 *   Setup returns DEV_ASSIGN_STATUS_SUCCESS after three yields and 16 service
 *   calls. The first root-port PROGRAM takes two submissions and three polls.
 *   Setup makes six endpoint PROGs and six GOs, one query and two generated
 *   keys. IDE is active. Each wait sets only RSP_WAIT,
 *   with zero request length and timeout, and no digest or parameter output.
 *   Completion clears RSP_WAIT.
 */
TEST(dev_assign_ide_tests, setup_resumes_submission_and_poll)
{
	const int results[] = {-EBUSY, -EINPROGRESS, -EBUSY, -EINPROGRESS, 0};

	queue_replies(results, ARRAY_SIZE(results));
	check_wait = check_setup_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(3U, yields);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_PROGRAM, services[0]);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_PROGRAM, services[1]);
	for (unsigned int i = 2U; i < 5U; i++) {
		CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[i]);
	}
	CHECK_EQUAL(16U, service_count);
	CHECK_EQUAL(1U, queries);
	CHECK_EQUAL(6U, endpoint_go);
	CHECK_TRUE(info->ide_active);
}

/*
 * TC2: Commit the refreshed key slot after GO completion.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_REFRESH).
 *
 * Aim:
 *   Preserve the active slot while a root-port GO is pending.
 *
 * Method:
 *   Return INCOMPLETE for the first root-port GO and its first poll, check K0
 *   at the yield, then complete the next poll and the remaining GOs.
 *
 * Expected results:
 *   Refresh returns DEV_ASSIGN_STATUS_SUCCESS after one yield, with K1 active,
 *   six endpoint PROGs and GOs, and two generated keys.
 */
TEST(dev_assign_ide_tests, refresh_waits_for_go)
{
	defer_service = APP_SERVICE_RP_IDE_KEY_SET_GO;
	check_wait = check_go_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(1U, info->ide_kslot_cur);
	CHECK_EQUAL(6U, endpoint_prog);
	CHECK_EQUAL(6U, endpoint_go);
	CHECK_EQUAL(2U, random_calls);
}

/*
 * TC3: Keep teardown ordered across yields.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_DISCONNECT).
 *
 * Aim:
 *   Defer RX STOP and DVSEC cleanup until TX STOP completes.
 *
 * Method:
 *   Return INCOMPLETE then BUSY then SUCCESS for the first TX STOP.
 *
 * Expected results:
 *   One yield with three endpoint STOPs and no cleanup. Disconnect returns
 *   DEV_ASSIGN_STATUS_SUCCESS after six endpoint STOPs and exactly one DVSEC
 *   unlock and deinit.
 */
TEST(dev_assign_ide_tests, teardown_waits_before_rx_and_cleanup)
{
	const int results[] = {-EINPROGRESS, -EBUSY, 0};

	info->ide_active = true;
	queue_replies(results, ARRAY_SIZE(results));
	check_wait = check_stop_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(6U, endpoint_stop);
	CHECK_EQUAL(1U, unlocks);
	CHECK_EQUAL(1U, deinits);
}

/*
 * TC4: Abort before firmware accepts a submission.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Unwind a BUSY wait through the ordinary error path.
 *
 * Method:
 *   Return BUSY for PROG and resume the first yield with ERROR.
 *
 * Expected results:
 *   ERROR, one yield and submission, no outstanding firmware operation or GO.
 */
TEST(dev_assign_ide_tests, abort_busy_submission)
{
	const int results[] = {-EBUSY};

	queue_replies(results, ARRAY_SIZE(results));
	abort_at_yield = 1U;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(1U, service_count);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_FALSE(in_flight);
}

/*
 * TC5: Submission retries remain possible after repeated Host reschedules.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Keep PROGRAM retries possible across more than three Host reschedules
 *   while preserving keys.
 *
 * Method:
 *   Return BUSY five times for PROGRAM, then let setup finish.
 *
 * Expected results:
 *   Five yields followed by SUCCESS, 17 service calls, six endpoint PROGs and
 *   GOs, and two generated keys.
 */
TEST(dev_assign_ide_tests, busy_submission_survives_reschedules)
{
	const int results[] = {-EBUSY, -EBUSY, -EBUSY, -EBUSY, -EBUSY};

	queue_replies(results, ARRAY_SIZE(results));
	check_wait = check_setup_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(5U, yields);
	CHECK_EQUAL(17U, service_count);
	CHECK_EQUAL(6U, endpoint_prog);
	CHECK_EQUAL(6U, endpoint_go);
	CHECK_EQUAL(2U, random_calls);
	CHECK_FALSE(in_flight);
}

/*
 * TC6: Abort after firmware accepts a submission.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Unwind without discarding accepted EL3 work or polling after an abort.
 *
 * Method:
 *   Return INCOMPLETE for PROG and its first poll, then resume with ERROR.
 *
 * Expected results:
 *   ERROR, one yield, one submission and one poll, no GO, and
 *   firmware work still outstanding for EL2 orphan recovery.
 */
TEST(dev_assign_ide_tests, abort_incomplete_submission)
{
	const int results[] = {-EINPROGRESS, -EINPROGRESS};

	queue_replies(results, ARRAY_SIZE(results));
	abort_at_yield = 1U;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(2U, service_count);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[1]);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_TRUE(in_flight);
}

/*
 * TC7: Stop on a terminal poll error.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Distinguish a failed firmware operation from a retryable poll.
 *
 * Method:
 *   Accept PROG asynchronously, then return ECANCELED from POLL.
 *
 * Expected results:
 *   ERROR without yielding, one submit and one poll, no GO, and inactive IDE.
 */
TEST(dev_assign_ide_tests, terminal_poll_error_does_not_advance)
{
	const int results[] = {-EINPROGRESS, -ECANCELED};

	queue_replies(results, ARRAY_SIZE(results));
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(0U, yields);
	CHECK_EQUAL(2U, service_count);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[1]);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_FALSE(info->ide_active);
}

/*
 * TC8: Preserve the first teardown failure across a yield.
 *
 * Public APIs tested:
 *   dev_assing_ide_teardown().
 *
 * Aim:
 *   Finish cleanup while returning the original endpoint failure.
 *
 * Method:
 *   Fail endpoint TX STOP, return INCOMPLETE for root-port RX STOP and its
 *   first poll, then finish the next poll after yielding.
 *
 * Expected results:
 *   SEND_FAIL, one yield with no cleanup, four endpoint STOPs without
 *   repetition, and exactly one final DVSEC unlock and deinit.
 */
TEST(dev_assign_ide_tests, teardown_preserves_first_error_across_yield)
{
	info->ide_active = true;
	fail_endpoint_stop = 1U;
	defer_service = APP_SERVICE_RP_IDE_KEY_SET_STOP;
	check_wait = check_failed_stop_wait;
	CHECK_EQUAL(LIBSPDM_STATUS_SEND_FAIL, dev_assing_ide_teardown(info));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(4U, endpoint_stop);
	CHECK_EQUAL(1U, unlocks);
	CHECK_EQUAL(1U, deinits);
}

/*
 * TC9: Abort teardown while a firmware STOP is pending.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_DISCONNECT).
 *
 * Aim:
 *   Unwind through DVSEC cleanup without starting RX STOP.
 *
 * Method:
 *   Return INCOMPLETE for TX STOP and its first poll, then resume with ERROR.
 *
 * Expected results:
 *   Best-effort disconnect returns SUCCESS after one yield; one submit and
 *   poll, three endpoint STOPs, one unlock/deinit, and accepted firmware work
 *   remains outstanding for EL2 orphan cleanup.
 */
TEST(dev_assign_ide_tests, teardown_abort_cleans_up)
{
	info->ide_active = true;
	defer_service = APP_SERVICE_RP_IDE_KEY_SET_STOP;
	abort_at_yield = 1U;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(2U, service_count);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[1]);
	CHECK_EQUAL(3U, endpoint_stop);
	CHECK_EQUAL(1U, unlocks);
	CHECK_EQUAL(1U, deinits);
	CHECK_TRUE(in_flight);
}

/*
 * TC10: Reject refresh before modifying an unlocked stream.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_REFRESH).
 *
 * Aim:
 *   Validate the stream before starting work.
 *
 * Method:
 *   Start refresh with stream_locked=false.
 *
 * Expected results:
 *   ERROR without yielding, generating keys or calling firmware; the current
 *   key slot remains K0.
 */
TEST(dev_assign_ide_tests, refresh_rejects_unlocked_stream)
{
	stream_locked = false;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH));
	CHECK_EQUAL(0U, service_count);
	CHECK_EQUAL(0U, yields);
	CHECK_EQUAL(0U, random_calls);
	CHECK_EQUAL(0U, info->ide_kslot_cur);
}

/*
 * TC11: Abort while an accepted operation's poll is busy.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_REFRESH).
 *
 * Aim:
 *   Preserve pending EL3 work and the active slot while unwinding.
 *
 * Method:
 *   Return INCOMPLETE for PROG, BUSY for POLL, then ERROR at the first yield.
 *
 * Expected results:
 *   ERROR, one yield, one submission and one poll, K0 retained, no GO, and
 *   firmware work still outstanding.
 */
TEST(dev_assign_ide_tests, abort_busy_poll)
{
	const int results[] = {-EINPROGRESS, -EBUSY};

	queue_replies(results, ARRAY_SIZE(results));
	abort_at_yield = 1U;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH));
	CHECK_EQUAL(1U, yields);
	CHECK_EQUAL(2U, service_count);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[1]);
	CHECK_EQUAL(0U, info->ide_kslot_cur);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_TRUE(in_flight);
}

/*
 * TC12: Stop setup when key generation fails.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Cover the early error path before endpoint programming.
 *
 * Method:
 *   Generate RX, then fail TX random generation after writing its buffer.
 *
 * Expected results:
 *   ERROR, two random calls, no endpoint PROG or firmware call.
 */
TEST(dev_assign_ide_tests, key_generation_failure_stops_setup)
{
	fail_random_call = 2U;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(2U, random_calls);
	CHECK_EQUAL(0U, endpoint_prog);
	CHECK_EQUAL(0U, service_count);
}

/*
 * TC13: GO submissions also survive more than three BUSY reschedules.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_REFRESH).
 *
 * Aim:
 *   Keep the previous key slot active while GO waits for capacity.
 *
 * Method:
 *   Complete six PROGRAM calls, then return BUSY four times for GO.
 *
 * Expected results:
 *   Four yields, SUCCESS, K1 committed, six endpoint GOs and 16 service calls.
 */
TEST(dev_assign_ide_tests, go_busy_survives_reschedules)
{
	const int results[] = {0, 0, 0, 0, 0, 0, -EBUSY, -EBUSY, -EBUSY, -EBUSY};

	queue_replies(results, ARRAY_SIZE(results));
	check_wait = check_go_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH));
	CHECK_EQUAL(4U, yields);
	CHECK_EQUAL(16U, service_count);
	CHECK_EQUAL(1U, info->ide_kslot_cur);
	CHECK_EQUAL(6U, endpoint_go);
}

/*
 * TC14: STOP submissions keep teardown pending across repeated BUSY returns.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_DISCONNECT).
 *
 * Aim:
 *   Avoid releasing stream resources while a STOP has not been accepted.
 *
 * Method:
 *   Return BUSY four times on the first root-port STOP, then succeed.
 *
 * Expected results:
 *   Four yields without RX STOP or DVSEC cleanup. Disconnect returns
 *   DEV_ASSIGN_STATUS_SUCCESS after six endpoint STOPs, one unlock, one
 *   deinit and ten service calls.
 */
TEST(dev_assign_ide_tests, stop_busy_survives_reschedules)
{
	const int results[] = {-EBUSY, -EBUSY, -EBUSY, -EBUSY};

	info->ide_active = true;
	queue_replies(results, ARRAY_SIZE(results));
	check_wait = check_stop_wait;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT));
	CHECK_EQUAL(4U, yields);
	CHECK_EQUAL(10U, service_count);
	CHECK_EQUAL(6U, endpoint_stop);
	CHECK_EQUAL(1U, unlocks);
	CHECK_EQUAL(1U, deinits);
}

/*
 * TC15: Consume an immediately available result without a Host round trip.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Poll accepted work immediately and continue when its result is ready.
 *
 * Method:
 *   Return INCOMPLETE for the first PROGRAM and SUCCESS for its first poll;
 *   complete all remaining submissions synchronously.
 *
 * Expected results:
 *   SUCCESS without yielding, PROGRAM followed by POLL, 13 service calls,
 *   active IDE and no pending operation.
 */
TEST(dev_assign_ide_tests, ready_result_does_not_yield)
{
	const int results[] = {-EINPROGRESS, 0};

	queue_replies(results, ARRAY_SIZE(results));
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(0U, yields);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_PROGRAM, services[0]);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_SET_POLL, services[1]);
	CHECK_EQUAL(13U, service_count);
	CHECK_TRUE(info->ide_active);
	CHECK_FALSE(in_flight);
}

/*
 * TC16: A conflicting submission fails without retrying or polling.
 *
 * Public APIs tested:
 *   el0_app_entry_func(IDE_SETUP).
 *
 * Aim:
 *   Reject the command without yielding or polling for completion.
 *
 * Method:
 *   Return EALREADY from the first Root Port PROGRAM service call.
 *
 * Expected results:
 *   ERROR, one PROGRAM call, no yields or GO commands, no pending operation,
 *   and inactive IDE.
 */
TEST(dev_assign_ide_tests, conflicting_submission_does_not_retry_or_poll)
{
	const int results[] = {-EALREADY};

	queue_replies(results, ARRAY_SIZE(results));
	CHECK_EQUAL(DEV_ASSIGN_STATUS_DEVICE_ERROR, enter(DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP));
	CHECK_EQUAL(1U, service_count);
	CHECK_EQUAL(APP_SERVICE_RP_IDE_KEY_PROGRAM, services[0]);
	CHECK_EQUAL(0U, yields);
	CHECK_EQUAL(0U, endpoint_go);
	CHECK_FALSE(in_flight);
	CHECK_FALSE(info->ide_active);
}

/* Run the isolated app tests with mocked device and firmware interfaces. */
int main(int argc, char **argv)
{
	return CommandLineTestRunner::RunAllTests(argc, argv);
}
