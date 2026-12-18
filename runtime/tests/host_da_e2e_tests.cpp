/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <buffer.h>
#include <dev.h>
#include <dev_granule.h>
#include <firme.h>
#include <granule.h>
#include <host_da.h>
#include <host_rmi_wrappers.h>
#include <host_sro.h>
#include <host_utils.h>
#include <platform_api.h>
#include <realm.h>
#include <rec.h>
#include <smmuv3.h>
#include <vdev_test.h>
}

#include <rmi_test_helpers.h>

static unsigned int ide_submissions;
static unsigned int ide_polls;
static unsigned long ide_nonce;
static struct smc_args ide_submit_args;

/* Firmware waits request another Host call without SPDM transport or a response. */
static void check_ide_wait(const struct rmi_dev_comm_data *comm)
{
	UNSIGNED_LONGS_EQUAL(RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT, comm->exit.flags);
	UNSIGNED_LONGS_EQUAL(0UL, comm->exit.req_len);
	UNSIGNED_LONGS_EQUAL(0UL, comm->exit.timeout);
	CHECK_EQUAL(RMI_DEV_COMM_ENTER_STATUS_NONE, comm->enter.status);
	UNSIGNED_LONGS_EQUAL(0UL, comm->enter.resp_len);
}

/*
 * Reject the first PROGRAM twice, then defer its accepted result for five
 * polls. Check that the real Host loop resumes RSP_WAIT with no response and
 * does not resubmit accepted work. Other calls use the normal model.
 */
static bool delay_ide_program(unsigned long id, struct smc_args *args,
			      struct smc_result *res)
{
	struct rmi_dev_comm_data *comm = host_pdev_comm_data(host_pdev_current());

	if ((id == SMC_FIRME_IDE_KEYSET_PROG) && (ide_polls < 6U)) {
		CHECK_TRUE(ide_submissions < 3U);
		if (ide_submissions == 0U) {
			ide_submit_args = *args;
			CHECK_TRUE((comm->exit.flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
		} else {
			/* Each rejected submission can allocate a fresh nonce. */
			MEMCMP_EQUAL(ide_submit_args.v, args->v, 7U * sizeof(args->v[0]));
			if (ide_submissions == 2U) {
				check_ide_wait(comm);
			}
		}
		ide_submissions++;
		res->x[0] = FIRME_BUSY;
		if (ide_submissions == 3U) {
			ide_nonce = args->v[7];
			CHECK_TRUE(ide_nonce != 0UL);
			res->x[0] = FIRME_INCOMPLETE;
		}
		return true;
	}
	if ((id == SMC_FIRME_IDE_KEYSET_POLL) && (ide_nonce != 0UL)) {
		UNSIGNED_LONGS_EQUAL(ide_submit_args.v[0], args->v[0]);
		UNSIGNED_LONGS_EQUAL(ide_submit_args.v[2], args->v[2]);
		check_ide_wait(comm);
		ide_polls++;
		CHECK_TRUE(ide_polls <= 6U);
		res->x[0] = ((ide_polls % 2U) == 0U) ? FIRME_BUSY : FIRME_INCOMPLETE;
		if (ide_polls == 6U) {
			res->x[0] = FIRME_SUCCESS;
			res->x[1] = ide_nonce;
			ide_nonce = 0UL;
		}
		return true;
	}
	return false;
}

/*
 * Run each DA case in its own process because the emulator has a fixed port
 * and the RMM test model retains some device and app state across resets.
 * The responder and DA app are real host child processes in these tests.
 *
 * An operation call queues work as PENDING. COMMUNICATE drives that work;
 * operations needing device exchanges start the DA app through this call.
 * A yield keeps communication ACTIVE, and completion makes it IDLE. The RMI
 * device state changes only at completion, so a pending or active LOCK can
 * still be UNLOCKED even after the Host receives its first device request.
 * Raw RMI wrappers let tests stop at these boundaries. host_dev_communicate()
 * handles the request/response transport until the requested stopping point.
 * A fatal error in TDISP unlock communication allows VDEV destruction.
 * Tests which cannot recover intentionally retain the VDEV and
 * its parents until their isolated process exits.
 */
TEST_GROUP(host_da_e2e_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		host_util_pas_enable(true);
		test_helpers_allocate_reset();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		test_helpers_spdm_responder_start(false);
	}

	TEST_TEARDOWN()
	{
		(void)test_helpers_unregister_cb(CB_MONITOR_CALL);
		host_da_test_cleanup();
		host_util_stop_spdm_responder();
		host_util_pas_enable(false);
	}
};

/*
 * TC2: Keep communicating while endpoint RSP_WAIT reports pending EL3 work.
 *
 * Public APIs tested:
 *   host_pdev_probe_and_setup(), host_dev_communicate(), RMI_PDEV_COMMUNICATE.
 *
 * Aim:
 *   Keep a real SPDM/IDE operation progressing across successful RSP_WAIT exits
 *   without interpreting them as completion or replaying a device response.
 *
 * Method:
 *   Create the endpoint and root port using the real app and responder. Return
 *   FIRME_BUSY for two PROGRAM submissions, then FIRME_INCOMPLETE. Alternate
 *   INCOMPLETE and BUSY for five polls before completing the accepted nonce.
 *   Check the Host entry and exit flags at subsequent firmware calls, and finish
 *   stream setup and key refresh through the ordinary Host communication loop.
 *
 * Expected results:
 *   Setup succeeds after three submissions and six polls of the first PROGRAM.
 *   Wait exits set only RSP_WAIT, with no request or timeout. The Host resumes
 *   with status NONE and zero response length; accepted work is never
 *   resubmitted. Both PDEVs reach READY, communication is IDLE with no app owner
 *   or suspended stack, and the final successful exit has zero flags. Normal
 *   disconnect, STOP and destruction succeed for both PDEVs.
 */
TEST(host_da_e2e_tests, pdev_ide_rsp_wait)
{
	union test_harness_cbs cb = {};
	struct host_pdev *pdev;
	struct granule *g_pdev;
	struct pdev *pd;
	int pdev_id;

	ide_submissions = ide_polls = 0U;
	ide_nonce = 0UL;
	cb.monitor_call = delay_ide_program;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(3U, ide_submissions);
	CHECK_EQUAL(6U, ide_polls);
	UNSIGNED_LONGS_EQUAL(0UL, ide_nonce);
	pdev = host_pdev_current();
	for (unsigned int i = 0U; i < 2U; i++) {
		g_pdev = tr_addr_to_granule((uintptr_t)host_pdev_ptr(pdev, i != 0U));
		granule_lock(g_pdev, GRANULE_STATE_PDEV);
		pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
		CHECK_TRUE(pd != NULL);
		UNSIGNED_LONGS_EQUAL(RMI_PDEV_STATE_READY, pd->rmi_state);
		CHECK_EQUAL(DEV_COMM_IDLE, pd->dev_comm_state);
		POINTERS_EQUAL(NULL, pd->da_app_owner);
		CHECK_TRUE(pd->da_app_data.exit_flag != APP_EXIT_SVC_YIELD_FLAG);
		buffer_unmap(pd);
		granule_unlock(g_pdev);
	}
	UNSIGNED_LONGS_EQUAL(0UL, host_pdev_comm_data(pdev)->exit.flags);
	CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
}

/* Query the state of an existing PDEV through the Host RMI dispatcher. */
static unsigned long pdev_state(void *pdev)
{
	struct smc_result result = {};

	host_rmi_pdev_get_state(pdev, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	return result.x[1];
}

/*
 * TC4: Establish a PDEV session with a secured FINISH exchange.
 *
 * Public APIs tested:
 *   host_pdev_probe_and_setup(), host_rmi_pdev_get_state(), host_pdev_reclaim().
 *
 * Aim:
 *   Verify that the DA app accepts FINISH_RSP while the session is handshaking.
 *
 * Method:
 *   Start a responder without HANDSHAKE_IN_THE_CLEAR. Set up an endpoint
 *   through the host driver, which must exchange FINISH inside the session.
 *   Query the endpoint state and reclaim both devices.
 *
 * Expected results:
 *   Setup returns a positive endpoint ID, the endpoint reaches
 *   RMI_PDEV_STATE_READY and both reclaim calls return zero.
 */
TEST(host_da_e2e_tests, pdev_secured_finish)
{
	host_util_stop_spdm_responder();
	test_helpers_spdm_responder_start(true);

	int pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	UNSIGNED_LONGS_EQUAL(RMI_PDEV_STATE_READY,
			     pdev_state(host_pdev_ptr(host_pdev_current(), true)));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
}

/* Query the state of an existing VDEV through the Host RMI dispatcher. */
static unsigned long vdev_state(void *vdev)
{
	struct smc_result result = {};

	host_rmi_vdev_get_state(vdev, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	return result.x[1];
}

struct vdev_operation_snapshot {
	unsigned long op;
	uint32_t comm_state;
	struct dev_meas_params meas_params;
};

/* Read operation and communication state under the VDEV lock. */
static struct vdev_operation_snapshot vdev_operation_state(void *vdev_addr)
{
	struct granule *g_vdev = tr_addr_to_granule((uintptr_t)vdev_addr);
	struct vdev *vd;
	struct vdev_operation_snapshot snapshot;

	granule_lock(g_vdev, GRANULE_STATE_VDEV);
	vd = (struct vdev *)buffer_granule_map(g_vdev, SLOT_VDEV);
	CHECK_TRUE(vd != NULL);
	snapshot.op = vd->op;
	snapshot.comm_state = vd->comm_state;
	snapshot.meas_params = vd->op_params.meas_params;
	buffer_unmap(vd);
	granule_unlock(g_vdev);

	return snapshot;
}

/* Copy freshness from an existing VDEV under its granule lock. */
static struct vdev_freshness vdev_freshness(void *vdev_addr)
{
	struct granule *g_vdev = tr_addr_to_granule((uintptr_t)vdev_addr);
	struct vdev *vd;
	struct vdev_freshness freshness;

	granule_lock(g_vdev, GRANULE_STATE_VDEV);
	vd = (struct vdev *)buffer_granule_map(g_vdev, SLOT_VDEV);
	CHECK_TRUE(vd != NULL);
	freshness = vd->freshness;
	buffer_unmap(vd);
	granule_unlock(g_vdev);

	return freshness;
}

/* Read the Realm-wide lock counter from an existing RD under its lock. */
static uint64_t realm_vdev_lock_sequence(uintptr_t rd_addr)
{
	struct granule *g_rd = tr_addr_to_granule(rd_addr);
	struct rd *rd;
	uint64_t sequence;

	granule_lock(g_rd, GRANULE_STATE_RD);
	rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);
	CHECK_TRUE(rd != NULL);
	sequence = rd->last_vdev_lock_seq;
	buffer_unmap(rd);
	granule_unlock(g_rd);

	return sequence;
}

/*
 * Save a completed VDEV operation's freshness and IPA range in an existing
 * REC under its lock, modeling a Realm's pending device mapping request.
 */
static void set_pending_vdev_mapping(uintptr_t rec_addr,
				     const struct vdev_freshness *freshness,
				     unsigned long ipa)
{
	struct granule *g_rec = tr_addr_to_granule(rec_addr);
	struct rec *rec;

	granule_lock(g_rec, GRANULE_STATE_REC);
	rec = (struct rec *)buffer_granule_map(g_rec, SLOT_REC);
	CHECK_TRUE(rec != NULL);
	rec->dev_mem.base = ipa;
	rec->dev_mem.addr = ipa;
	rec->dev_mem.top = ipa + GRANULE_SIZE;
	rec->vdev_id_1 = HOST_DA_VDEV_ID;
	rec->vdev_freshness_1 = *freshness;
	buffer_unmap(rec);
	granule_unlock(g_rec);
}

/*
 * Fail yielded STOP exchanges until the endpoint is STOPPED. The first
 * exchange must send a fresh request after the earlier abort or failure.
 */
static void complete_failed_stop(void *pdev, struct rmi_dev_comm_data *comm)
{
	struct smc_result result = {};

	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	for (unsigned int attempt = 0U; attempt < 16U; attempt++) {
		host_rmi_pdev_communicate(pdev, comm, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		if (attempt == 0U) {
			CHECK_TRUE((comm->exit.flags &
				RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
		}
		if (pdev_state(pdev) == RMI_PDEV_STATE_STOPPED) {
			return;
		}
		/* Feed a transport failure back into the app's next resume. */
		comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
		comm->enter.resp_len = 0U;
	}

	FAIL_TEST("PDEV STOP did not complete after 16 exchanges");
}

/*
 * Drive endpoint initialization recovery, STOP and destroy through the RMI ABI.
 * Abort while the app is yielded if abort_while_yielded is true. Otherwise,
 * complete initialization with a device error and verify that ABORT rejects
 * the resulting idle communication channel without preventing STOP.
 */
static void initial_abort_stop(bool abort_while_yielded)
{
	struct host_pdev *pdev = host_pdev_current();
	struct rmi_dev_comm_data *comm;
	struct smc_result result = {};
	void *endpoint;

	/* Create queues initialization; do not complete the SPDM session yet. */
	CHECK_EQUAL(0, host_pdev_setup(pdev));
	CHECK_EQUAL(0, host_pdev_create(pdev, true));
	endpoint = host_pdev_ptr(pdev, true);
	comm = host_pdev_comm_data(pdev);

	/* Start GET_VERSION and stop when the app asks the Host to send it. */
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	host_rmi_pdev_communicate(endpoint, comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_TRUE((comm->exit.flags &
		RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);

	if (!abort_while_yielded) {
		/* Unwind initialization through its error path before attempting ABORT. */
		comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
		comm->enter.resp_len = 0U;
		host_rmi_pdev_communicate(endpoint, comm, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pdev_state(endpoint));
	}

	/* ABORT can unwind yielded work, but rejects an already idle channel. */
	host_rmi_pdev_abort(endpoint, &result);
	CHECK_EQUAL(abort_while_yielded ? RMI_SUCCESS : RMI_ERROR_DEVICE,
		    result.x[0]);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pdev_state(endpoint));
	/* Recovery must start fresh STOP work after either initialization failure. */
	host_rmi_pdev_stop(endpoint, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	complete_failed_stop(endpoint, comm);
	/* STOPPED releases the endpoint for destruction and Host buffer cleanup. */
	CHECK_EQUAL(0, host_pdev_destroy(pdev, true));
	host_pdev_cleanup(pdev, true);
	host_pdev_cleanup(pdev, false);
}

/*
 * Verify that aborting the first yielded SPDM exchange allows STOP to finish.
 *
 * Setup: Boot the host RMM, start the responder, and create an endpoint PDEV
 * through the RMI/DA app path. Leave GET_VERSION yielded before any response.
 * Action: Abort the yielded communication, start STOP, return device errors
 * to its reset exchange, then destroy the PDEV.
 * Expected: Abort enters ERROR; STOP reaches STOPPED; destroy releases the
 * PDEV without a stale SPDM request assertion or a stranded app instance.
 */
TEST(host_da_e2e_tests, pdev_yielded_abort_stop)
{
	initial_abort_stop(true);
}

/*
 * Verify recovery after the first SPDM request fails and app work unwinds.
 *
 * Setup: Create an endpoint PDEV and yield its initial GET_VERSION exchange.
 * Action: Return a device error to initialization, attempt ABORT on its idle
 * channel, start STOP, fail the reset exchange, then destroy the PDEV.
 * Expected: Initialization enters ERROR; ABORT returns RMI_ERROR_DEVICE;
 * STOP reaches STOPPED and destroy completes without an active DA app or
 * stale request.
 */
TEST(host_da_e2e_tests, pdev_failed_abort_stop)
{
	initial_abort_stop(false);
}

/*
 * TC3: Finish endpoint STOP with RP_READY cached from a stream operation.
 *
 * Public APIs tested:
 *   RMI_PDEV_STOP, RMI_PDEV_COMMUNICATE, RMI_PDEV_GET_STATE.
 *
 * Aim:
 *   Complete STOP independently of the previous stream handshake.
 *
 * Method:
 *   Disconnect a READY endpoint, cache RP_READY under its PDEV lock, then
 *   request STOP and answer its SPDM requests using the host responder.
 *
 * Expected results:
 *   STOP and COMMUNICATE return RMI_SUCCESS. Every exit clears STREAM_WAIT
 *   and the final exit has zero flags with the endpoint in STOPPED.
 */
TEST(host_da_e2e_tests, pdev_stop_cached_rp_ready)
{
	struct host_pdev *pdev;
	struct rmi_dev_comm_data *comm;
	struct smc_result result = {};
	struct granule *g_pdev;
	struct pdev *pd;
	void *endpoint;

	CHECK_TRUE(host_pdev_probe_and_setup() > 0);
	pdev = host_pdev_current();
	CHECK_EQUAL(0, host_pdev_stream_disconnect(pdev));
	endpoint = host_pdev_ptr(pdev, true);
	g_pdev = tr_addr_to_granule((uintptr_t)endpoint);
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	pd->op.stream_op_state = STREAM_OP_STATE_RP_READY;
	buffer_unmap(pd);
	granule_unlock(g_pdev);

	host_rmi_pdev_stop(endpoint, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	comm = host_pdev_comm_data(pdev);
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	do {
		host_rmi_pdev_communicate(endpoint, comm, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, comm->exit.flags &
				     RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT);
		comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
		comm->enter.resp_len = 0U;
		if ((comm->exit.flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U) {
			CHECK_EQUAL(0, host_pdev_spdm_rsp_communicate(pdev, &comm->enter,
								     &comm->exit));
		}
	} while (comm->exit.flags != 0U);
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pdev_state(endpoint));
	CHECK_EQUAL(0, host_pdev_destroy(pdev, true));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	host_pdev_cleanup(pdev, true);
}

/*
 * TC1: Reject an unsupported public-key length before the first key read.
 *
 * Public APIs tested:
 *   RMI_PDEV_SET_PUBKEY and RMI_PDEV_GET_STATE.
 *
 * Aim:
 *   Distinguish a length rejected in EL2 from a supported length passed to EL0.
 *
 * Method:
 *   Negotiate an endpoint into NEEDS_KEY. Arm a fault on the NS key granule,
 *   submit lengths 64 and 65, then submit 65 zero bytes with the fault disabled.
 *
 * Expected results:
 *   All calls return RMI_ERROR_INPUT. Only the second consumes the fault.
 *   The final malformed key leaves the endpoint in NEEDS_KEY.
 */
TEST(host_da_e2e_tests, pdev_pubkey_input_validation)
{
	struct host_pdev *pdev = host_pdev_current();
	auto *params = (struct rmi_public_key_params *)allocate_granule(1U);
	auto *key = (unsigned char *)allocate_granule(1U);
	struct smc_result result = {};
	void *endpoint;

	CHECK_EQUAL(0, host_pdev_setup(pdev));
	CHECK_EQUAL(0, host_pdev_create(pdev, true));
	CHECK_EQUAL(0, host_dev_communicate(NULL, pdev, true, NULL,
					    RMI_PDEV_STATE_NEEDS_KEY, false));
	endpoint = host_pdev_ptr(pdev, true);
	(void)memset(params, 0, sizeof(*params));
	(void)memset(key, 0, RMI_ALGORITHM_ECDSA_P256_LEN);
	params->key_addr = (uintptr_t)key;
	params->key_len = 64UL;
	host_da_test_fail_ns_map(params->key_addr, 1U);
	host_rmi_pdev_set_pubkey(endpoint, params, &result);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	CHECK_FALSE(host_da_test_ns_map_faulted());
	params->key_len = RMI_ALGORITHM_ECDSA_P256_LEN;
	host_rmi_pdev_set_pubkey(endpoint, params, &result);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	CHECK_TRUE(host_da_test_ns_map_faulted());
	host_da_test_fail_ns_map(0UL, 0U);
	host_rmi_pdev_set_pubkey(endpoint, params, &result);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_PDEV_STATE_NEEDS_KEY, pdev_state(endpoint));

	host_rmi_pdev_stop(endpoint, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	complete_failed_stop(endpoint, host_pdev_comm_data(pdev));
	CHECK_EQUAL(0, host_pdev_destroy(pdev, true));
	host_pdev_cleanup(pdev, true);
	host_pdev_cleanup(pdev, false);
}

/*
 * Verify that failed DevCommExit copyout still releases a stopped PDEV.
 *
 * Setup: Establish a real SPDM session and IDE stream for the endpoint and
 * root port, then disconnect the stream before STOP.
 * Action: Fail the second NS map of the communication page, after the DA app
 * has run but before DevCommExit can be copied to the Host.
 * Expected: PDEV_COMMUNICATE reports RMI_ERROR_INPUT; the endpoint is STOPPED;
 * the injected fault was consumed; both PDEV objects can be destroyed.
 */
TEST(host_da_e2e_tests, pdev_stop_copyout)
{
	struct host_pdev *pdev;
	struct rmi_dev_comm_data *comm;
	struct smc_result result = {};
	void *endpoint;
	bool map_failed;
	int pdev_id;

	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	pdev = host_pdev_current();
	endpoint = host_pdev_ptr(pdev, true);
	comm = host_pdev_comm_data(pdev);
	/* Disconnect IDE before asking STOP to tear down the established session. */
	CHECK_EQUAL(0, host_pdev_stream_disconnect(pdev));
	/* Queue STOP; its app work runs only in the following COMMUNICATE call. */
	host_rmi_pdev_stop(endpoint, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);

	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	/* Allow input copyin, then fault output copyout after STOP has completed. */
	host_da_test_fail_ns_map((unsigned long)comm, 2U);
	host_rmi_pdev_communicate(endpoint, comm, &result);
	map_failed = host_da_test_ns_map_faulted();
	/* Disarm the injection before querying state or reclaiming either PDEV. */
	host_da_test_fail_ns_map(0UL, 0U);
	CHECK_TRUE(map_failed);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	/* The copyout error must not roll back STOP or retain the app instance. */
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pdev_state(endpoint));
	CHECK_EQUAL(0, host_pdev_destroy(pdev, true));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	host_pdev_cleanup(pdev, true);
}

/*
 * TC1: Retry VDEV creation and complete the pending INIT operation.
 *
 * Public APIs tested:
 *   smc_vdev_create(), smc_vdev_communicate(), smc_vdev_get_state().
 *
 * Aim:
 *   Verify that stream configuration failure leaves the VDEV ID available
 *   and that INIT completes only after valid Host communication.
 *
 * Method:
 *   Create VDEV ID 0 before PSMMU setup. Activate the PSMMU, create its L2
 *   stream table and retry ID 0. Send an unsolicited one-byte RESPONSE, then
 *   send NONE with stale request flags and length in the exit structure.
 *
 * Expected results:
 *   The first create helper returns -1 and the retry returns ID 0. RESPONSE
 *   returns RMI_ERROR_DEVICE and leaves the VDEV NEW with INIT pending.
 *   NONE succeeds, clears the exit flags and request length, and leaves the
 *   VDEV UNLOCKED with no operation and idle communication.
 */
TEST(host_da_e2e_tests, vdev_init_operation)
{
	struct rmi_test_realm realm;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct smc_result result = {};
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	struct rmi_dev_comm_data *comm;
	struct vdev_operation_snapshot snapshot;
	void *endpoint;
	void *vdev_obj;
	int pdev_id;
	int vdev_id;

	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE while the PSMMU is still inactive. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	/* A stream configuration failure must leave the VDEV ID free to retry. */
	CHECK_EQUAL(-1, host_vdev_create_pending(&host_realm, (unsigned long)pdev_id));
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	/* Leave CREATE at NEW/PENDING so INIT can be tested before completion. */
	vdev_id = host_vdev_create_pending(&host_realm, (unsigned long)pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, vdev_id);
	pdev = host_pdev_current();
	vdev = host_vdev_current();
	endpoint = host_pdev_ptr(pdev, true);
	vdev_obj = host_vdev_ptr(vdev);
	comm = host_vdev_comm_data(vdev);

	CHECK_EQUAL(RMI_VDEV_STATE_NEW, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_INIT, snapshot.op);
	CHECK_EQUAL(DEV_COMM_PENDING, snapshot.comm_state);

	/* No request has been sent yet, so a Host response must be rejected. */
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_RESPONSE;
	comm->enter.resp_len = 1U;
	host_rmi_vdev_communicate(host_realm.rd, endpoint, vdev_obj, comm, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_NEW, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_INIT, snapshot.op);
	CHECK_EQUAL(DEV_COMM_PENDING, snapshot.comm_state);

	/* INIT needs no device exchange; seed stale output to check it is cleared. */
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	comm->exit.flags = RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT;
	comm->exit.req_len = 1UL;
	host_rmi_vdev_communicate(host_realm.rd, endpoint, vdev_obj, comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, comm->exit.flags);
	UNSIGNED_LONGS_EQUAL(0UL, comm->exit.req_len);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_NONE, snapshot.op);
	CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);

	/* INIT is now IDLE/UNLOCKED and the VDEV can be destroyed directly. */
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	/* Reclaim root port ID 0 and the endpoint after dropping VDEV references. */
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	rmi_test_realm_destroy(&realm);
}

/*
 * TC2: Reject a duplicate VDEV ID within one Realm.
 *
 * Public APIs tested:
 *   smc_vdev_create().
 *
 * Aim:
 *   Verify that a duplicate VDEV ID is rejected even when the Realm has a
 *   free VDEV slot and the requested RID is available.
 *
 * Method:
 *   Reserve two VDEV slots in one Realm and two endpoint Requester IDs (RIDs).
 *   Assign VDEV ID 0 on the first RID, then request VDEV ID 0 on the adjacent
 *   RID. Retry on the same granule and RID with VDEV ID 1.
 *
 * Expected results:
 *   The duplicate returns RMI_ERROR_INPUT. The retry returns RMI_SUCCESS,
 *   and both VDEVs are reclaimable.
 */
TEST(host_da_e2e_tests, vdev_duplicate_id)
{
	struct rmi_test_realm realm;
	struct host_realm host_realm = {};
	struct smc_result result = {};
	struct rmi_realm_params *params;
	struct rmi_vdev_params *vdev_params;
	struct rmi_dev_comm_data *comm;
	void *endpoint;
	void *second_vdev;
	int pdev_id;

	/* Leave a free VDEV slot so capacity cannot explain the rejection. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 2UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Both endpoint RIDs share an L2 stream table. Assign the first to VDEV ID 0. */
	pdev_id = host_pdev_probe_and_setup_rids(2U);
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	CHECK_EQUAL(HOST_DA_VDEV_ID, host_vdev_assign(&host_realm, (unsigned long)pdev_id));
	endpoint = host_pdev_ptr(host_pdev_current(), true);

	/* Use a fresh granule and the unused RID so only the Realm's VDEV ID collides. */
	second_vdev = allocate_granule(1U);
	rmi_test_delegate((uintptr_t)second_vdev, 1U);
	vdev_params = (struct rmi_vdev_params *)allocate_granule(1U);
	(void)memset(vdev_params, 0, sizeof(*vdev_params));
	vdev_params->vdev_id = HOST_DA_VDEV_ID;
	vdev_params->tdi_id = (unsigned long)pdev_id + 1UL;

	host_rmi_vdev_create(host_realm.rd, endpoint, second_vdev, vdev_params, &result);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);

	/* Change only the VDEV ID to confirm the same granule and RID can be used. */
	vdev_params->vdev_id = HOST_DA_VDEV_ID + 1UL;
	host_rmi_vdev_create(host_realm.rd, endpoint, second_vdev, vdev_params, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);

	/* Complete the second VDEV's pending INIT before destroying it. */
	comm = host_vdev_comm_data(host_vdev_current());
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	host_rmi_vdev_communicate(host_realm.rd, endpoint, second_vdev, comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_vdev_destroy(host_realm.rd, endpoint, second_vdev, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_granule_range_undelegate(second_vdev, (char *)second_vdev + GRANULE_SIZE, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, HOST_DA_VDEV_ID));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	rmi_test_realm_destroy(&realm);
}

/*
 * TC4: Reject Realm termination while a VDEV remains allocated.
 *
 * Public APIs tested:
 *   smc_realm_terminate().
 *
 * Aim:
 *   Verify that termination returns RMI_ERROR_REALM when the Realm's VDEV
 *   count is nonzero, even if the assigned VDEV is UNLOCKED.
 *
 * Method:
 *   Create and activate a DA-enabled Realm with one VDEV slot. Set up the
 *   endpoint and PSMMU, assign a VDEV, then attempt to terminate the Realm
 *   while the VDEV remains allocated and UNLOCKED.
 *
 * Expected results:
 *   Termination returns RMI_ERROR_REALM. After reclaiming the VDEV,
 *   termination and Realm destruction succeed.
 */
TEST(host_da_e2e_tests, realm_terminate_rejects_nonzero_vdev_count)
{
	struct rmi_test_realm realm;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct smc_result result = {};
	int pdev_id;
	int vdev_id;
	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE and bind a VDEV to the Realm. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	smc_realm_terminate(realm.rd, &result);
	CHECK_EQUAL(RMI_ERROR_REALM, result.x[0]);
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));

	/* Reclaim root port ID 0 and the endpoint after dropping VDEV references. */
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	rmi_test_realm_destroy(&realm);
}

/*
 * Check rejection with an NS granule in each object slot and with unrelated parents.
 * The caller supplies an idle, unlocked VDEV owned by rd_addr and endpoint,
 * plus another existing PDEV. Hold no granule locks. Repeated calls and the
 * final snapshot also check that rejected lookups release locks and mappings.
 */
static void check_vdev_validation(unsigned long rd_addr, void *endpoint,
				  void *other_pdev, void *vdev_obj)
{
	const struct {
		void (*call)(unsigned long rd, unsigned long pdev,
			     unsigned long vdev, struct smc_result *res);
		unsigned long wrong_rd_status;
	} handlers[] = {
		{ smc_vdev_lock, RMI_ERROR_INPUT },
		{ smc_vdev_start, RMI_ERROR_INPUT },
		{ smc_vdev_abort, RMI_ERROR_INPUT },
		{ smc_vdev_destroy, RMI_ERROR_INPUT },
		{ smc_vdev_get_interface_report, RMI_ERROR_INPUT },
		{ smc_vdev_unlock, RMI_ERROR_INPUT }
	};
	struct rmi_test_realm other_realm;
	struct rmi_vdev_measure_params *measure_params;
	struct smc_result result = {};
	struct vdev_operation_snapshot snapshot;
	unsigned long addrs[] = { rd_addr, (uintptr_t)endpoint, (uintptr_t)vdev_obj };

	/* A valid but unrelated RD distinguishes ownership from granule errors. */
	rmi_test_realm_prepare(&other_realm);
	rmi_test_realm_create(&other_realm);
	for (unsigned int i = 0U; i < ARRAY_SIZE(handlers); i++) {
		for (unsigned int j = 0U; j < ARRAY_SIZE(addrs); j++) {
			addrs[j]++;
			handlers[i].call(addrs[0], addrs[1], addrs[2], &result);
			CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
			addrs[j]--;
		}

		/* The Realm parameter page is aligned, NS and distinct from all three objects. */
		handlers[i].call(other_realm.params, addrs[1], addrs[2], &result);
		CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
		handlers[i].call(addrs[0], other_realm.params, addrs[2], &result);
		CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
		handlers[i].call(addrs[0], addrs[1], other_realm.params, &result);
		CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);

		/* Preserve each RMI's RD error and RD-before-PDEV precedence. */
		handlers[i].call(other_realm.rd, addrs[1], addrs[2], &result);
		CHECK_EQUAL(handlers[i].wrong_rd_status, result.x[0]);
		handlers[i].call(other_realm.rd, (uintptr_t)other_pdev, addrs[2], &result);
		CHECK_EQUAL(handlers[i].wrong_rd_status, result.x[0]);
		handlers[i].call(addrs[0], (uintptr_t)other_pdev, addrs[2], &result);
		CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	}

	/* GET_MEASUREMENTS has an extra input and preserves distinct parent errors. */
	measure_params = (struct rmi_vdev_measure_params *)allocate_granule(1U);
	(void)memset(measure_params, 0, sizeof(*measure_params));
	smc_vdev_get_measurements(other_realm.rd, (uintptr_t)endpoint,
				 (uintptr_t)vdev_obj, (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	smc_vdev_get_measurements(other_realm.rd, (uintptr_t)other_pdev,
				 (uintptr_t)vdev_obj, (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	smc_vdev_get_measurements(rd_addr, (uintptr_t)other_pdev,
				 (uintptr_t)vdev_obj, (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);

	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_NONE, snapshot.op);
	CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);
	rmi_test_realm_destroy(&other_realm);
}

/*
 * TC3: Reject invalid VDEV inputs before and during LOCK.
 *
 * Public APIs tested:
 *   smc_vdev_lock(), smc_vdev_start(), smc_vdev_abort(), smc_vdev_destroy(),
 *   smc_vdev_get_interface_report(), smc_vdev_unlock(), smc_vdev_get_measurements(),
 *   smc_vdev_communicate() and smc_vdev_get_state().
 * Aim:
 *   Check object validation on an idle VDEV and preserve a pending LOCK on rejection.
 * Method:
 *   On an assigned VDEV, pass a misaligned PA and then a distinct NS page in each
 *   object slot. Try unrelated parents and an idle ABORT. Start LOCK, retry ABORT
 *   with unrelated parents, then submit an unsolicited RESPONSE before driving LOCK.
 * Expected results:
 *   Invalid object PAs, granule states and unrelated RDs return RMI_ERROR_INPUT.
 *   An unrelated PDEV with the owning RD, idle ABORT and unsolicited RESPONSE return
 *   RMI_ERROR_DEVICE. LOCK reaches LOCKED and the device and Realm teardown succeeds.
 */
TEST(host_da_e2e_tests, vdev_pending_input)
{
	struct rmi_test_realm realm;
	struct rmi_test_realm other_realm;
	struct vdev_operation_snapshot snapshot;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct smc_result result = {};
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	struct rmi_dev_comm_data *comm;
	void *endpoint;
	void *vdev_obj;
	int pdev_id;
	int vdev_id;

	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE and a PSMMU stream table for the Realm device. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	/* Unlike create_pending(), assign also completes INIT to IDLE/UNLOCKED. */
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_TRUE(vdev_id >= 0);
	pdev = host_pdev_current();
	vdev = host_vdev_current();
	endpoint = host_pdev_ptr(pdev, true);
	vdev_obj = host_vdev_ptr(vdev);
	comm = host_vdev_comm_data(vdev);

	check_vdev_validation(realm.rd, endpoint, host_pdev_ptr(pdev, false), vdev_obj);

	/* With no operation in progress, ABORT must leave the VDEV usable. */
	host_rmi_vdev_abort(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	/* LOCK only queues work; a RESPONSE before its first request is invalid. */
	host_rmi_vdev_lock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);

	/* Ownership errors must not abort the pending LOCK operation. */
	rmi_test_realm_prepare(&other_realm);
	rmi_test_realm_create(&other_realm);
	smc_vdev_abort(other_realm.rd, (uintptr_t)endpoint,
		       (uintptr_t)vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	smc_vdev_abort(other_realm.rd, (uintptr_t)host_pdev_ptr(pdev, false),
		       (uintptr_t)vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_INPUT, result.x[0]);
	smc_vdev_abort(realm.rd, (uintptr_t)host_pdev_ptr(pdev, false),
		       (uintptr_t)vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_LOCK, snapshot.op);
	CHECK_EQUAL(DEV_COMM_PENDING, snapshot.comm_state);
	rmi_test_realm_destroy(&other_realm);

	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_RESPONSE;
	comm->enter.resp_len = 1U;
	host_rmi_vdev_communicate(host_realm.rd, endpoint, vdev_obj, comm, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	/* Retry from status NONE and transport real responses until LOCK completes. */
	CHECK_EQUAL(0, host_dev_communicate(&host_realm, pdev, true, vdev,
					RMI_VDEV_STATE_LOCKED, false));
	/* Reclaim unlocks the LOCKED VDEV before destroying it. */
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	/* Reclaim root port ID 0 and the endpoint after dropping VDEV references. */
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	rmi_test_realm_destroy(&realm);
}

/*
 * VDEV_LOCK leaves an unlocked VDEV with pending communication. Destroying it
 * before the DA app runs must release the VDEV and its parent references.
 */
TEST(host_da_e2e_tests, vdev_destroy_pending_lock)
{
	struct rmi_test_realm realm;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct smc_result result = {};
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	int pdev_id;
	int vdev_id;

	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE and a PSMMU stream table for the Realm device. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_TRUE(vdev_id >= 0);
	pdev = host_pdev_current();
	vdev = host_vdev_current();

	/* Queue LOCK without COMMUNICATE: the app has not acquired ownership yet. */
	host_rmi_vdev_lock(host_realm.rd, host_pdev_ptr(pdev, true),
			   host_vdev_ptr(vdev), &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(host_vdev_ptr(vdev)));
	/* Still UNLOCKED, the VDEV can discard pending LOCK work during destroy. */
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	/* Reclaim root port ID 0 and the endpoint after dropping VDEV references. */
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	rmi_test_realm_destroy(&realm);
}

/*
 * TC1: Preserve a yielded VDEV owner until abort unwinds its app.
 *
 * Public APIs tested:
 *   smc_vdev_get_measurements(), smc_vdev_lock(), smc_vdev_communicate(),
 *   smc_vdev_destroy(), smc_vdev_abort() through the host RMI wrappers where
 *   applicable.
 *
 * Aim:
 *   Admit measurements according to VDEV communication state, preserve pending
 *   and active LOCK operations on rejection, and retain the yielded app's
 *   owner until ABORT can unwind it.
 *
 * Method:
 *   Create a DA Realm with one assigned VDEV. Request raw measurements with
 *   nonce bytes i + 1 while PDEV communication is PENDING, ACTIVE and ERROR;
 *   restore PDEV IDLE before completing each exchange. Queue LOCK and retry
 *   measurements both before and after COMMUNICATE yields the app. Attempt
 *   DESTROY while LOCK is active, then ABORT and inspect ownership.
 *
 * Expected results:
 *   Initial measurement requests return RMI_SUCCESS, retain the raw flag and
 *   nonce, and leave PDEV communication unchanged. Each exchange completes
 *   with VDEV communication IDLE. Measurements during LOCK and DESTROY of its
 *   yielded owner return RMI_ERROR_DEVICE without replacing LOCK or its
 *   communication state. The VDEV stays UNLOCKED and owns the yielded app.
 *   ABORT returns RMI_SUCCESS, sets the VDEV to ERROR with communication IDLE,
 *   exits the app and clears ownership. The PDEV still has one VDEV.
 *   DESTROY after ABORT returns RMI_ERROR_DEVICE and retains the VDEV.
 */
TEST(host_da_e2e_tests, vdev_destroy_yielded_owner)
{
	const unsigned int pdev_comm_states[] = {
		DEV_COMM_PENDING, DEV_COMM_ACTIVE, DEV_COMM_ERROR
	};
	struct rmi_test_realm realm;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct rmi_vdev_measure_params *measure_params;
	struct rmi_dev_comm_data *comm;
	struct vdev_operation_snapshot snapshot;
	struct smc_result result = {};
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	struct granule *g_pdev;
	struct granule *g_vdev;
	struct pdev *pd;
	void *endpoint;
	void *vdev_obj;
	int pdev_id;
	int vdev_id;

	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE and a PSMMU stream table for the Realm device. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, vdev_id);
	pdev = host_pdev_current();
	vdev = host_vdev_current();
	endpoint = host_pdev_ptr(pdev, true);
	vdev_obj = host_vdev_ptr(vdev);
	g_pdev = tr_addr_to_granule((uintptr_t)endpoint);
	g_vdev = tr_addr_to_granule((uintptr_t)vdev_obj);
	comm = host_vdev_comm_data(vdev);
	/* Supply valid parameters so rejection tests busy communication alone. */
	measure_params = (struct rmi_vdev_measure_params *)allocate_granule(1U);
	(void)memset(measure_params, 0, sizeof(*measure_params));
	measure_params->flags = INPLACE(RMI_VDEV_MEASURE_FLAGS_RAW, 1UL);
	for (unsigned int i = 0U; i < VDEV_MEAS_PARAM_NONCE_LEN; i++) {
		measure_params->nonce[i] = (unsigned char)(i + 1U);
	}

	/*
	 * Model each non-idle PDEV communication state without starting PDEV app
	 * work. An idle VDEV must still accept measurements. Restore the fixture's
	 * PDEV state before driving the real measurement exchanges to completion.
	 */
	for (unsigned int i = 0U; i < ARRAY_SIZE(pdev_comm_states); i++) {
		granule_lock(g_pdev, GRANULE_STATE_PDEV);
		pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
		CHECK_EQUAL(DEV_COMM_IDLE, pd->dev_comm_state);
		pd->dev_comm_state = pdev_comm_states[i];
		buffer_unmap(pd);
		granule_unlock(g_pdev);

		smc_vdev_get_measurements(realm.rd, (uintptr_t)endpoint, (uintptr_t)vdev_obj,
					 (uintptr_t)measure_params, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		snapshot = vdev_operation_state(vdev_obj);
		CHECK_EQUAL(VDEV_OP_GET_MEAS, snapshot.op);
		CHECK_EQUAL(DEV_COMM_PENDING, snapshot.comm_state);
		CHECK_TRUE(snapshot.meas_params.raw);
		MEMCMP_EQUAL(measure_params->nonce, snapshot.meas_params.nonce,
			     VDEV_MEAS_PARAM_NONCE_LEN);

		granule_lock(g_pdev, GRANULE_STATE_PDEV);
		pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
		CHECK_EQUAL(pdev_comm_states[i], pd->dev_comm_state);
		pd->dev_comm_state = DEV_COMM_IDLE;
		buffer_unmap(pd);
		granule_unlock(g_pdev);
		CHECK_EQUAL(0, host_dev_communicate(&host_realm, pdev, true, vdev,
						RMI_VDEV_STATE_UNLOCKED, false));
		snapshot = vdev_operation_state(vdev_obj);
		CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);
	}

	/* Pending LOCK must not be replaced before its first COMMUNICATE call. */
	host_rmi_vdev_lock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	smc_vdev_get_measurements(realm.rd, (uintptr_t)endpoint, (uintptr_t)vdev_obj,
				 (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_LOCK, snapshot.op);
	CHECK_EQUAL(DEV_COMM_PENDING, snapshot.comm_state);

	/* Start LOCK and leave its app yielded at the first device request. */
	comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	comm->enter.resp_len = 0U;
	host_rmi_vdev_communicate(host_realm.rd, endpoint, vdev_obj, comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	CHECK_TRUE((comm->exit.flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_LOCK, snapshot.op);
	CHECK_EQUAL(DEV_COMM_ACTIVE, snapshot.comm_state);

	/* Active LOCK must also retain its operation and resume state on rejection. */
	smc_vdev_get_measurements(realm.rd, (uintptr_t)endpoint, (uintptr_t)vdev_obj,
				 (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_LOCK, snapshot.op);
	CHECK_EQUAL(DEV_COMM_ACTIVE, snapshot.comm_state);

	/* A yielded LOCK still owns the VDEV even though its RMI state is UNLOCKED. */
	host_rmi_vdev_destroy(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_LOCK, snapshot.op);
	CHECK_EQUAL(DEV_COMM_ACTIVE, snapshot.comm_state);
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	CHECK_EQUAL(APP_EXIT_SVC_YIELD_FLAG, pd->da_app_data.exit_flag);
	POINTERS_EQUAL(g_vdev, pd->da_app_owner);
	CHECK_EQUAL(1U, pd->num_vdevs);
	buffer_unmap(pd);
	granule_unlock(g_pdev);

	/* Failed reclamation must retain Host buffers for ABORT and a retry. */
	CHECK_EQUAL(-1, host_vdev_reclaim(&host_realm, vdev_id));
	POINTERS_EQUAL(vdev_obj, host_vdev_ptr(vdev));
	POINTERS_EQUAL(comm, host_vdev_comm_data(vdev));

	/* ABORT unwinds LOCK without proving that the device is unlocked. */
	host_rmi_vdev_abort(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(RMI_VDEV_STATE_ERROR, vdev_state(vdev_obj));
	snapshot = vdev_operation_state(vdev_obj);
	CHECK_EQUAL(VDEV_OP_NONE, snapshot.op);
	CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	CHECK_EQUAL(APP_EXIT_SVC_EXIT_FLAG, pd->da_app_data.exit_flag);
	POINTERS_EQUAL(NULL, pd->da_app_owner);
	CHECK_EQUAL(1U, pd->num_vdevs);
	buffer_unmap(pd);
	granule_unlock(g_pdev);

	/* DESTROY must preserve ownership while the VDEV is in ERROR. */
	host_rmi_vdev_destroy(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	POINTERS_EQUAL(vdev_obj, host_vdev_ptr(vdev));
	POINTERS_EQUAL(comm, host_vdev_comm_data(vdev));
}

/* Common endpoint and Realm resources for isolated communication failures. */
struct vdev_abort_fixture {
	struct rmi_test_realm realm;
	struct host_realm host;
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	struct rmi_dev_comm_data *comm;
	void *endpoint;
	void *object;
	int pdev_id;
	int vdev_id;
};

/* Create a DA-enabled Realm and finish VDEV INIT, leaving it idle and UNLOCKED. */
static void prepare_abort_fixture(struct vdev_abort_fixture *fixture)
{
	struct rmi_realm_params *params;
	struct smc_result result = {};

	rmi_test_realm_prepare(&fixture->realm);
	params = (struct rmi_realm_params *)fixture->realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&fixture->realm);
	smc_realm_activate(fixture->realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	fixture->host.rd = (void *)fixture->realm.rd;
	fixture->pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(fixture->pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)fixture->pdev_id));
	fixture->vdev_id = host_vdev_assign(&fixture->host, (unsigned long)fixture->pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, fixture->vdev_id);
	fixture->pdev = host_pdev_current();
	fixture->vdev = host_vdev_current();
	fixture->endpoint = host_pdev_ptr(fixture->pdev, true);
	fixture->object = host_vdev_ptr(fixture->vdev);
	fixture->comm = host_vdev_comm_data(fixture->vdev);
}

/*
 * Check that a failed or aborted operation has unwound, but cannot release
 * VDEV ownership. Do not queue UNLOCK here: the caller chooses how to recover.
 */
static void check_vdev_error(struct vdev_abort_fixture *fixture)
{
	struct smc_result result = {};
	struct vdev_operation_snapshot snapshot;
	struct granule *g_rd = tr_addr_to_granule(fixture->realm.rd);
	struct granule *g_pdev = tr_addr_to_granule((uintptr_t)fixture->endpoint);
	struct granule *g_vdev = tr_addr_to_granule((uintptr_t)fixture->object);
	struct rd *rd;
	struct pdev *pd;
	struct vdev *vd;

	CHECK_EQUAL(RMI_VDEV_STATE_ERROR, vdev_state(fixture->object));
	host_rmi_vdev_lock(fixture->host.rd, fixture->endpoint, fixture->object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	smc_vdev_start(fixture->realm.rd, (uintptr_t)fixture->endpoint,
			(uintptr_t)fixture->object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	smc_vdev_get_interface_report(fixture->realm.rd, (uintptr_t)fixture->endpoint,
				     (uintptr_t)fixture->object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	host_rmi_vdev_communicate(fixture->host.rd, fixture->endpoint, fixture->object,
				fixture->comm, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	host_rmi_vdev_abort(fixture->host.rd, fixture->endpoint, fixture->object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	host_rmi_vdev_destroy(fixture->host.rd, fixture->endpoint, fixture->object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);

	/* Rejected commands cannot release the app's former owner or its parents. */
	CHECK_EQUAL(RMI_VDEV_STATE_ERROR, vdev_state(fixture->object));
	snapshot = vdev_operation_state(fixture->object);
	CHECK_EQUAL(VDEV_OP_NONE, snapshot.op);
	CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);
	granule_lock(g_rd, GRANULE_STATE_RD);
	rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);
	CHECK_EQUAL(1UL, rd_vdev_refcount_get(rd));
	buffer_unmap(rd);
	granule_unlock(g_rd);
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	granule_lock(g_vdev, GRANULE_STATE_VDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	vd = (struct vdev *)buffer_granule_map(g_vdev, SLOT_VDEV);
	CHECK_EQUAL(APP_EXIT_SVC_EXIT_FLAG, pd->da_app_data.exit_flag);
	POINTERS_EQUAL(NULL, pd->da_app_owner);
	CHECK_EQUAL(1U, pd->num_vdevs);
	CHECK_TRUE(vdev_test_pdev_vdev_range_slot_is_active(pd, vd->pdev_slot));
	buffer_unmap(vd);
	buffer_unmap(pd);
	granule_unlock(g_vdev);
	granule_unlock(g_pdev);
}

/* Destroy the VDEV and its parents, proving app ownership and references are gone. */
static void reclaim_abort_fixture(struct vdev_abort_fixture *fixture)
{
	struct granule *g_pdev = tr_addr_to_granule((uintptr_t)fixture->endpoint);
	struct pdev *pd;

	CHECK_EQUAL(0, host_vdev_reclaim(&fixture->host, fixture->vdev_id));
	POINTERS_EQUAL(NULL, host_vdev_ptr(fixture->vdev));
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	CHECK_EQUAL(APP_EXIT_SVC_EXIT_FLAG, pd->da_app_data.exit_flag);
	POINTERS_EQUAL(NULL, pd->da_app_owner);
	CHECK_EQUAL(0U, pd->num_vdevs);
	buffer_unmap(pd);
	granule_unlock(g_pdev);
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(fixture->pdev_id));
	rmi_test_realm_destroy(&fixture->realm);
}

/*
 * TC5: Disable a valid STE at UNLOCK and DESTROY despite cached DMA_DISABLED.
 *
 * Public APIs tested:
 *   smc_vdev_unlock() and smc_vdev_destroy() through the Host wrappers.
 *
 * Aim:
 *   Verify the STE is disabled before device communication and again before release.
 *
 * Method:
 *   Lock the VDEV and enable its STE directly, leaving cached DMA disabled.
 *   Queue UNLOCK, enable the STE again before the first COMMUNICATE, then
 *   complete UNLOCK and reclaim the VDEV.
 *
 * Expected results:
 *   UNLOCK succeeds. The second enable succeeds because UNLOCK cleared STE.V.
 *   Reclamation releases the VDEV, both PDEVs and the Realm.
 */
TEST(host_da_e2e_tests, vdev_destroy_valid_ste)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};
	struct granule *g_vdev;
	struct vdev *vd;
	unsigned int smmu_idx, sid;

	prepare_abort_fixture(&fixture);
	host_rmi_vdev_lock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true,
					    fixture.vdev, RMI_VDEV_STATE_LOCKED, false));
	g_vdev = tr_addr_to_granule((uintptr_t)fixture.object);
	granule_lock(g_vdev, GRANULE_STATE_VDEV);
	vd = (struct vdev *)buffer_granule_map(g_vdev, SLOT_VDEV);
	CHECK_EQUAL(RMI_VDEV_DMA_DISABLED, vd->dma_state);
	smmu_idx = vd->smmu_idx;
	sid = vd->sid;
	buffer_unmap(vd);
	granule_unlock(g_vdev);

	CHECK_EQUAL(0, smmuv3_enable_ste(smmu_idx, sid));
	host_rmi_vdev_unlock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, smmuv3_enable_ste(smmu_idx, sid));
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true,
					    fixture.vdev, RMI_VDEV_STATE_UNLOCKED, false));
	reclaim_abort_fixture(&fixture);
}

/* Queue LOCK and stop when its first COMMUNICATE publishes a device request. */
static void yield_lock_request(struct vdev_abort_fixture *fixture)
{
	struct smc_result result = {};

	host_rmi_vdev_lock(fixture->host.rd, fixture->endpoint, fixture->object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	fixture->comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	fixture->comm->enter.resp_len = 0U;
	host_rmi_vdev_communicate(fixture->host.rd, fixture->endpoint, fixture->object,
				fixture->comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_TRUE((fixture->comm->exit.flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
}

/* Feed transport errors into a yielded VDEV exchange until its app exits. */
static void fail_vdev_exchange(struct vdev_abort_fixture *fixture)
{
	struct smc_result result = {};

	for (unsigned int attempt = 0U; attempt < 16U; attempt++) {
		fixture->comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
		fixture->comm->enter.resp_len = 0U;
		host_rmi_vdev_communicate(fixture->host.rd, fixture->endpoint, fixture->object,
					fixture->comm, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		if (vdev_operation_state(fixture->object).comm_state == DEV_COMM_IDLE) {
			UNSIGNED_LONGS_EQUAL(0UL, fixture->comm->exit.flags);
			return;
		}
	}
	FAIL_TEST("VDEV app did not exit after 16 failed exchanges");
}

/*
 * TC4: Recover an interface that never received its LOCK request.
 *
 * Public APIs tested:
 *   smc_vdev_lock(), smc_vdev_abort(), smc_vdev_unlock(),
 *   smc_vdev_communicate() and smc_vdev_destroy().
 *
 * Aim:
 *   Allow reclamation once the device confirms the interface is already unlocked.
 *
 * Method:
 *   Abort a pending LOCK before sending its first request. Check the VDEV in
 *   ERROR, then drive UNLOCK and reclamation against the real TDISP responder.
 *
 * Expected results:
 *   ABORT succeeds and immediate DESTROY returns RMI_ERROR_DEVICE. UNLOCK
 *   completes with its range slot active and clear of quarantine. Reclamation
 *   releases the VDEV, both PDEVs and the Realm.
 */
TEST(host_da_e2e_tests, vdev_abort_pending_lock)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};
	struct granule *g_pdev;
	struct pdev *pd;
	struct pdev_vdev_range_slot *slots;

	prepare_abort_fixture(&fixture);
	host_rmi_vdev_lock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_vdev_abort(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	check_vdev_error(&fixture);

	host_rmi_vdev_unlock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true,
					    fixture.vdev, RMI_VDEV_STATE_UNLOCKED, false));

	/* Fatal UNLOCK errors also reach UNLOCKED, but quarantine the fixture's first slot. */
	g_pdev = tr_addr_to_granule((uintptr_t)fixture.endpoint);
	granule_lock(g_pdev, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pdev, SLOT_PDEV);
	slots = (struct pdev_vdev_range_slot *)buffer_granule_map(pd->g_vdevs_ranges_aux[0],
								 SLOT_PDEV_VDEV_RANGE);
	CHECK_TRUE(slots[0].active);
	CHECK_FALSE(slots[0].quarantined);
	buffer_unmap(slots);
	buffer_unmap(pd);
	granule_unlock(g_pdev);
	reclaim_abort_fixture(&fixture);
}

/*
 * A yielded LOCK request may have reached the device. ABORT must unwind the
 * app without allowing destruction based solely on the Host's error report.
 */
TEST(host_da_e2e_tests, vdev_abort_after_lock_request)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};

	prepare_abort_fixture(&fixture);
	yield_lock_request(&fixture);
	host_rmi_vdev_abort(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	check_vdev_error(&fixture);
}

/* Failed TDISP lock communication leaves VDEV_ERROR. */
TEST(host_da_e2e_tests, vdev_failed_lock_retained)
{
	struct vdev_abort_fixture fixture = {};

	prepare_abort_fixture(&fixture);
	yield_lock_request(&fixture);
	fail_vdev_exchange(&fixture);
	check_vdev_error(&fixture);
}

/*
 * TC5: Retain an errored VDEV's parents until recovery and reclamation.
 *
 * Public APIs tested:
 *   smc_pdev_stop(), smc_realm_terminate(), smc_vdev_unlock(),
 *   smc_vdev_communicate(), smc_vdev_destroy() and smc_realm_destroy().
 *
 * Aim:
 *   Verify that a failed LOCK keeps both parents pinned and that UNLOCK
 *   permits VDEV destruction before Realm teardown.
 *
 * Method:
 *   Disconnect IDE and fail a pending LOCK exchange. Attempt endpoint STOP
 *   and Realm termination, then unlock the VDEV and reclaim it and its parents.
 *
 * Expected results:
 *   STOP returns RMI_ERROR_DEVICE and termination returns RMI_ERROR_REALM.
 *   The VDEV reaches UNLOCKED and can be destroyed. Both PDEVs can then
 *   be reclaimed and the Realm can be terminated and destroyed.
 */
TEST(host_da_e2e_tests, vdev_error_retains_parents)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};

	prepare_abort_fixture(&fixture);
	CHECK_EQUAL(0, host_pdev_stream_disconnect(fixture.pdev));
	yield_lock_request(&fixture);
	fail_vdev_exchange(&fixture);
	check_vdev_error(&fixture);

	host_rmi_pdev_stop(fixture.endpoint, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	smc_realm_terminate(fixture.realm.rd, &result);
	CHECK_EQUAL(RMI_ERROR_REALM, result.x[0]);

	host_rmi_vdev_unlock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true, fixture.vdev,
					    RMI_VDEV_STATE_UNLOCKED, false));
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(fixture.object));
	reclaim_abort_fixture(&fixture);
}

/*
 * Failed TDISP interface report communication leaves VDEV_ERROR and keeps
 * the VDEV references.
 */
TEST(host_da_e2e_tests, vdev_failed_report_retained)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};

	prepare_abort_fixture(&fixture);
	host_rmi_vdev_lock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true, fixture.vdev,
					RMI_VDEV_STATE_LOCKED, false));
	/* Disconnect IDE while SPDM still works, before deliberately breaking it. */
	CHECK_EQUAL(0, host_pdev_stream_disconnect(fixture.pdev));
	smc_vdev_get_interface_report(fixture.realm.rd, (uintptr_t)fixture.endpoint,
				     (uintptr_t)fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	fixture.comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	fixture.comm->enter.resp_len = 0U;
	host_rmi_vdev_communicate(fixture.host.rd, fixture.endpoint, fixture.object,
				fixture.comm, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_TRUE((fixture.comm->exit.flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
	fail_vdev_exchange(&fixture);
	check_vdev_error(&fixture);
}

enum unlock_completion {
	UNLOCK_COMPLETE,
	UNLOCK_FAIL,
	UNLOCK_ABORT
};

/*
 * Complete LOCK before aborting a later operation, then attempt UNLOCK from
 * ERROR. Completion or a fatal TDISP unlock communication error permits
 * VDEV destruction. RMI_VDEV_ABORT retains the VDEV and its parent references.
 */
static void vdev_error_unlock(enum unlock_completion completion)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};

	prepare_abort_fixture(&fixture);
	host_rmi_vdev_lock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true, fixture.vdev,
					RMI_VDEV_STATE_LOCKED, false));
	/* Abort pending REPORT before touching SPDM, preserving a usable session. */
	smc_vdev_get_interface_report(fixture.realm.rd, (uintptr_t)fixture.endpoint,
				     (uintptr_t)fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_vdev_abort(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	check_vdev_error(&fixture);

	host_rmi_vdev_unlock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	if (completion == UNLOCK_COMPLETE) {
		/* This path transports the actual STOP and GET_STATE responses. */
		CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true,
						fixture.vdev, RMI_VDEV_STATE_UNLOCKED, false));
	} else {
		fixture.comm->enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
		fixture.comm->enter.resp_len = 0U;
		host_rmi_vdev_communicate(fixture.host.rd, fixture.endpoint, fixture.object,
					fixture.comm, &result);
		CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		CHECK_TRUE((fixture.comm->exit.flags &
			    RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U);
		if (completion == UNLOCK_FAIL) {
			fail_vdev_exchange(&fixture);
		} else {
			host_rmi_vdev_abort(fixture.host.rd, fixture.endpoint,
					    fixture.object, &result);
			CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
		}
	}
	if (completion == UNLOCK_ABORT) {
		check_vdev_error(&fixture);
	} else {
		struct vdev_operation_snapshot snapshot = vdev_operation_state(fixture.object);

		CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED, vdev_state(fixture.object));
		CHECK_EQUAL(DEV_COMM_IDLE, snapshot.comm_state);
		CHECK_EQUAL(VDEV_OP_NONE, snapshot.op);
		reclaim_abort_fixture(&fixture);
	}
}

/* A real STOP and CONFIG_UNLOCKED response allow recovery and destruction. */
TEST(host_da_e2e_tests, vdev_error_unlock_success)
{
	vdev_error_unlock(UNLOCK_COMPLETE);
}

/* A fatal TDISP unlock communication error permits VDEV destruction. */
TEST(host_da_e2e_tests, vdev_error_unlock_failure)
{
	vdev_error_unlock(UNLOCK_FAIL);
}

/* ABORT releases the yielded app, but destruction still requires a new UNLOCK. */
TEST(host_da_e2e_tests, vdev_error_unlock_abort)
{
	vdev_error_unlock(UNLOCK_ABORT);
}

/*
 * A mapped range prevents UNLOCK even after ABORT. Unmapping alone must not
 * permit destruction. Complete the TDISP unlock request before destroying the VDEV.
 */
TEST(host_da_e2e_tests, vdev_error_unlock_mapped)
{
	struct vdev_abort_fixture fixture = {};
	struct smc_result result = {};
	const struct plat_memory_bank *banks;
	struct granule *g_vdev;
	struct dev_granule *g_dev;
	struct vdev *vd;
	enum dev_coh_type type;
	unsigned long count;
	unsigned long size;
	uintptr_t pa;

	prepare_abort_fixture(&fixture);
	host_rmi_vdev_lock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	CHECK_EQUAL(0, host_dev_communicate(&fixture.host, fixture.pdev, true, fixture.vdev,
					RMI_VDEV_STATE_LOCKED, false));
	banks = plat_get_mem_banks(RMI_MEM_CATEGORY_DEV_NCOH, &count);
	CHECK_TRUE(count > 0UL);
	pa = banks[0].base;
	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_active_dev_granule(pa,
		DEV_GRANULE_STATE_NS, &g_dev, &type, &size));
	dev_granule_unlock_transition(g_dev, DEV_GRANULE_STATE_MAPPED);
	/* The emulator fixture has no MMIO ranges; model ownership of this page. */
	g_vdev = tr_addr_to_granule((uintptr_t)fixture.object);
	granule_lock(g_vdev, GRANULE_STATE_VDEV);
	vd = (struct vdev *)buffer_granule_map(g_vdev, SLOT_VDEV);
	vd->num_addr_range = 1UL;
	vd->addr_range[0].base = pa;
	vd->addr_range[0].top = pa + GRANULE_SIZE;
	buffer_unmap(vd);
	granule_unlock(g_vdev);

	smc_vdev_get_interface_report(fixture.realm.rd, (uintptr_t)fixture.endpoint,
				     (uintptr_t)fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_vdev_abort(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_rmi_vdev_destroy(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	host_rmi_vdev_unlock(fixture.host.rd, fixture.endpoint, fixture.object, &result);
	CHECK_EQUAL(RMI_ERROR_GRANULE, result.x[0]);
	UNSIGNED_LONGS_EQUAL(pa, result.x[1]);
	CHECK_EQUAL(-1, host_vdev_reclaim(&fixture.host, fixture.vdev_id));
	POINTERS_EQUAL(fixture.object, host_vdev_ptr(fixture.vdev));
	dev_granule_lock(g_dev, DEV_GRANULE_STATE_MAPPED);
	dev_granule_unlock_transition(g_dev, DEV_GRANULE_STATE_NS);
	check_vdev_error(&fixture);
	reclaim_abort_fixture(&fixture);
}

/*
 * Verify freshness across completed device requests, relock and replacement.
 * RMI_RTT_DEV_VALIDATE must reject a pending request after each freshness
 * change, including recreation of the same VDEV ID.
 */
TEST(host_da_e2e_tests, vdev_freshness_lifecycle)
{
	struct rmi_test_realm realm;
	struct rmi_test_rec rec;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct rmi_vdev_measure_params *measure_params;
	struct vdev_freshness freshness;
	struct smc_result result = {};
	struct host_pdev *pdev;
	struct host_vdev *vdev;
	void *endpoint;
	void *vdev_obj;
	const unsigned long ipa = 0x400000UL;
	int pdev_id;
	int vdev_id;
	int rc;

	/* Enable DA and reserve one VDEV slot before creating the Realm. */
	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	rmi_test_rec_create(&realm, &rec);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	/* Establish SPDM/IDE and a PSMMU stream table for the Realm device. */
	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, vdev_id);
	pdev = host_pdev_current();
	vdev = host_vdev_current();
	endpoint = host_pdev_ptr(pdev, true);
	vdev_obj = host_vdev_ptr(vdev);

	/* INIT leaves all freshness counters at zero; no lock epoch exists yet. */
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.report_seq);
	UNSIGNED_LONGS_EQUAL(0UL, realm_vdev_lock_sequence(realm.rd));

	/* Complete the first LOCK and snapshot epoch 1 in a pending REC mapping. */
	host_rmi_vdev_lock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true, vdev,
				  RMI_VDEV_STATE_LOCKED, false);
	CHECK_EQUAL(0, rc);
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.report_seq);
	UNSIGNED_LONGS_EQUAL(1UL, realm_vdev_lock_sequence(realm.rd));
	set_pending_vdev_mapping(rec.rec, &freshness, ipa);

	/* Measurements advance meas_seq and invalidate the REC's earlier snapshot. */
	measure_params = (struct rmi_vdev_measure_params *)allocate_granule(1U);
	(void)memset(measure_params, 0, sizeof(*measure_params));
	smc_vdev_get_measurements(realm.rd, (uintptr_t)endpoint,
				  (uintptr_t)vdev_obj, (uintptr_t)measure_params, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true, vdev,
				  RMI_VDEV_STATE_LOCKED, false);
	CHECK_EQUAL(0, rc);
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.report_seq);
	smc_rtt_dev_validate(realm.rd, rec.rec, ipa, ipa + GRANULE_SIZE, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	set_pending_vdev_mapping(rec.rec, &freshness, ipa);

	/* Advance report_seq against the REC snapshot saved after measurements. */
	smc_vdev_get_interface_report(realm.rd, (uintptr_t)endpoint,
				      (uintptr_t)vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true, vdev,
				  RMI_VDEV_STATE_LOCKED, false);
	CHECK_EQUAL(0, rc);
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(1UL, freshness.report_seq);
	smc_rtt_dev_validate(realm.rd, rec.rec, ipa, ipa + GRANULE_SIZE, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);
	set_pending_vdev_mapping(rec.rec, &freshness, ipa);

	/* Relock advances lock_seq and resets measurement/report freshness to zero. */
	host_rmi_vdev_unlock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true, vdev,
				  RMI_VDEV_STATE_UNLOCKED, false);
	CHECK_EQUAL(0, rc);
	host_rmi_vdev_lock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true, vdev,
				  RMI_VDEV_STATE_LOCKED, false);
	CHECK_EQUAL(0, rc);
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(2UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.report_seq);
	UNSIGNED_LONGS_EQUAL(2UL, realm_vdev_lock_sequence(realm.rd));
	smc_rtt_dev_validate(realm.rd, rec.rec, ipa, ipa + GRANULE_SIZE, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);

	/* Reuse the VDEV ID: its next lock must get a new Realm-wide epoch. */
	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, vdev_id);
	vdev_obj = host_vdev_ptr(host_vdev_current());
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(2UL, realm_vdev_lock_sequence(realm.rd));
	host_rmi_vdev_lock(host_realm.rd, endpoint, vdev_obj, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	rc = host_dev_communicate(&host_realm, pdev, true,
				  host_vdev_current(), RMI_VDEV_STATE_LOCKED, false);
	CHECK_EQUAL(0, rc);
	freshness = vdev_freshness(vdev_obj);
	UNSIGNED_LONGS_EQUAL(3UL, freshness.lock_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.meas_seq);
	UNSIGNED_LONGS_EQUAL(0UL, freshness.report_seq);
	UNSIGNED_LONGS_EQUAL(3UL, realm_vdev_lock_sequence(realm.rd));
	smc_rtt_dev_validate(realm.rd, rec.rec, ipa, ipa + GRANULE_SIZE, &result);
	CHECK_EQUAL(RMI_ERROR_DEVICE, result.x[0]);

	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	/* Reclaim root port ID 0 and the endpoint after dropping VDEV references. */
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	/* REC destruction returns its auxiliary granules for reclamation. */
	result = {};
	smc_rec_destroy(rec.rec, &result);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(result.x[0]).status);
	rmi_test_reclaim(result.x[1], realm.addr_list, rec.num_aux);
	rmi_test_realm_destroy(&realm);
}

/* An assigned but UNLOCKED VDEV cannot validate a Realm device mapping. */
TEST(host_da_e2e_tests, vdev_validate_mapping_rejects_unlocked)
{
	struct rmi_test_realm realm;
	struct rmi_test_rec created_rec;
	struct host_realm host_realm = {};
	struct rmi_realm_params *params;
	struct smc_result result = {};
	struct rsi_result rsi_result = {};
	struct rmi_rec_exit rec_exit = {};
	struct granule *g_rec;
	struct rec *live_rec;
	struct rec rec_copy;
	const unsigned long ipa = 0x400000UL;
	const unsigned long pa = 0x800000UL;
	int pdev_id;
	int vdev_id;

	rmi_test_realm_prepare(&realm);
	params = (struct rmi_realm_params *)realm.params;
	params->flags0 = INPLACE(RMI_REALM_FLAGS0_DA, RMI_FEATURE_TRUE);
	params->max_num_vdevs = 1UL;
	rmi_test_realm_create(&realm);
	rmi_test_rec_create(&realm, &created_rec);
	smc_realm_activate(realm.rd, &result);
	CHECK_EQUAL(RMI_SUCCESS, result.x[0]);
	host_realm.rd = (void *)realm.rd;

	pdev_id = host_pdev_probe_and_setup();
	CHECK_TRUE(pdev_id > 0);
	CHECK_EQUAL(0, host_psmmu_setup(0U, (unsigned long)pdev_id));
	vdev_id = host_vdev_assign(&host_realm, (unsigned long)pdev_id);
	CHECK_EQUAL(HOST_DA_VDEV_ID, vdev_id);
	CHECK_EQUAL(RMI_VDEV_STATE_UNLOCKED,
		    vdev_state(host_vdev_ptr(host_vdev_current())));

	/*
	 * Copy the initialized REC, then release its lock before the handler
	 * claims the RD and VDEV in its normal lock order.
	 */
	g_rec = tr_addr_to_granule(created_rec.rec);
	granule_lock(g_rec, GRANULE_STATE_REC);
	live_rec = (struct rec *)buffer_granule_map(g_rec, SLOT_REC);
	CHECK_TRUE(live_rec != NULL);
	(void)memcpy(&rec_copy, live_rec, sizeof(rec_copy));
	buffer_unmap(live_rec);
	granule_unlock(g_rec);

	CHECK_TRUE(rec_copy.da_enabled);
	CHECK_TRUE(rec_is_plane_0_active(&rec_copy));
	rec_copy.plane[PLANE_0_ID].regs[1U] = (unsigned long)vdev_id;
	rec_copy.plane[PLANE_0_ID].regs[2U] = ipa;
	rec_copy.plane[PLANE_0_ID].regs[3U] = ipa + GRANULE_SIZE;
	rec_copy.plane[PLANE_0_ID].regs[4U] = pa;
	rec_copy.plane[PLANE_0_ID].regs[5U] = 0UL;
	rec_copy.plane[PLANE_0_ID].regs[6U] = 0UL;
	rec_copy.plane[PLANE_0_ID].regs[7U] = 0UL;
	rec_copy.plane[PLANE_0_ID].regs[8U] = 0UL;

	handle_rsi_vdev_validate_mapping(&rec_copy, &rec_exit, &rsi_result);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_DEVICE, rsi_result.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, rsi_result.action);
	UNSIGNED_LONGS_EQUAL(0UL, rec_copy.dev_mem.base);
	UNSIGNED_LONGS_EQUAL(0UL, rec_copy.dev_mem.top);
	UNSIGNED_LONGS_EQUAL(0UL, rec_copy.dev_mem.addr);
	UNSIGNED_LONGS_EQUAL(0UL, rec_copy.dev_mem.pa);
	UNSIGNED_LONGS_EQUAL(0UL, rec_copy.vdev_id_1);
	UNSIGNED_LONGS_EQUAL(0UL, rec_exit.exit_reason);

	CHECK_EQUAL(0, host_vdev_reclaim(&host_realm, vdev_id));
	CHECK_EQUAL(0, host_pdev_reclaim(0));
	CHECK_EQUAL(0, host_pdev_reclaim(pdev_id));
	result = {};
	smc_rec_destroy(created_rec.rec, &result);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(result.x[0]).status);
	rmi_test_reclaim(result.x[1], realm.addr_list, created_rec.num_aux);
	rmi_test_realm_destroy(&realm);
}
