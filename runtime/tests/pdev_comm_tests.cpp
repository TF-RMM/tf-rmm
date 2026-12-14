/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <dev.h>
#include <pdev_comm.h>
#include <string.h>
}

/*
 * Exercise PDEV state transitions directly. Device-assignment app outcomes
 * are represented by the app status and app_unwound arguments supplied to
 * pdev_comm_complete(); these tests perform no SPDM or device communication.
 */
TEST_GROUP(pdev_comm_tests) {
	struct pdev pd;

	TEST_SETUP()
	{
		(void)memset(&pd, 0, sizeof(pd));
		pd.rmi_flags = INPLACE(RMI_PDEV_FLAGS_CATEGORY,
				       RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP);
		pdev_comm_init(&pd);
	}
};

/* Verify endpoint initialization and secure-session establishment. */
TEST(pdev_comm_tests, connection_and_session_completion)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	CHECK_EQUAL(RMI_PDEV_STATE_NEEDS_KEY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);

	pdev_comm_begin_key(&pd);
	CHECK_EQUAL(RMI_PDEV_STATE_HAS_KEY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_PENDING, pd.dev_comm_state);

	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD, false);
	CHECK_EQUAL(DEV_COMM_ACTIVE, pd.dev_comm_state);
	CHECK_EQUAL(RMI_PDEV_STATE_HAS_KEY, pd.rmi_state);

	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	CHECK_EQUAL(RMI_PDEV_STATE_READY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Verify that a root port reaches READY without key setup. */
TEST(pdev_comm_tests, root_port_connection_completes_ready)
{
	pd.rmi_flags = INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ROOTPORT);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	CHECK_EQUAL(RMI_PDEV_STATE_READY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
}

/* Verify that a failed initial exchange remains stoppable. */
TEST(pdev_comm_tests, failed_initial_connection_can_stop)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, true);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);

	pdev_comm_begin(&pd, PDEV_OP_STOP);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, true);
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_ERROR, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Any negative app status must complete communication as a failure. */
TEST(pdev_comm_tests, other_negative_status_fails_connection)
{
	pdev_comm_complete(&pd, -2, true);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Any negative STOP status must keep a yielded app resumable until exit. */
TEST(pdev_comm_tests, other_negative_stop_status_waits_for_app_exit)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin(&pd, PDEV_OP_STOP);
	pdev_comm_complete(&pd, -2, false);
	CHECK_EQUAL(RMI_PDEV_STATE_NEEDS_KEY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_ACTIVE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_STOP, pd.op.curr);

	pdev_comm_complete(&pd, -2, true);
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_ERROR, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Verify that interrupted session setup can be aborted and stopped. */
TEST(pdev_comm_tests, aborted_session_setup_can_stop)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin_key(&pd);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD, false);
	pdev_comm_abort(&pd);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);

	pdev_comm_begin(&pd, PDEV_OP_STOP);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
}

/* Verify that STOP does not publish STOPPED while the app is yielded. */
TEST(pdev_comm_tests, failed_stop_waits_for_yielded_app)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin(&pd, PDEV_OP_STOP);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD, false);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, false);
	CHECK_EQUAL(RMI_PDEV_STATE_NEEDS_KEY, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_ACTIVE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_STOP, pd.op.curr);

	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, true);
	CHECK_EQUAL(RMI_PDEV_STATE_STOPPED, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_ERROR, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Verify that stream communication and stream completion remain distinct. */
TEST(pdev_comm_tests, stream_completion_remains_explicit)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin_key(&pd);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin(&pd, PDEV_OP_CONNECT);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	CHECK_EQUAL(PDEV_OP_STREAM_COMPLETE, pd.op.curr);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);

	pdev_comm_stream_complete(&pd);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Verify beta-3 stream-error completion and abort behavior. */
TEST(pdev_comm_tests, stream_failure_remains_completable)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin_key(&pd);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin(&pd, PDEV_OP_DISCONNECT);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, true);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_STREAM_COMPLETE, pd.op.curr);

	pdev_comm_stream_complete(&pd);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/* Verify that the current-base stream-abort transition is preserved. */
TEST(pdev_comm_tests, stream_abort_remains_completable)
{
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin_key(&pd);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_SUCCESS, true);
	pdev_comm_begin(&pd, PDEV_OP_DISCONNECT);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD, false);
	pdev_comm_abort(&pd);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_STREAM_COMPLETE, pd.op.curr);

	pdev_comm_stream_complete(&pd);
	CHECK_EQUAL(PDEV_OP_NONE, pd.op.curr);
}

/*
 * TC1: Preserve the yielded app when aborting a different owner.
 *
 * Public APIs tested:
 *   dev_abort_app_if_owner().
 *
 * Aim:
 *   Keep a VDEV's suspended app intact when another VDEV or the PDEV aborts.
 *
 * Method:
 *   Set the first VDEV as the app owner with APP_EXIT_SVC_YIELD_FLAG. Call
 *   dev_abort_app_if_owner() for the second VDEV and then the PDEV. Leave
 *   the app uninitialized so an attempt to enter its abort path fails.
 *
 * Expected results:
 *   Both calls return DEV_ASSIGN_STATUS_SUCCESS. The first VDEV remains
 *   the owner and the app retains APP_EXIT_SVC_YIELD_FLAG.
 */
TEST(pdev_comm_tests, abort_non_owner_preserves_yielded_app)
{
	struct granule first_vdev = {};
	struct granule second_vdev = {};
	struct granule pdev_granule = {};

	pd.g_pdev = &pdev_granule;
	pd.da_app_owner = &first_vdev;
	pd.da_app_data.exit_flag = APP_EXIT_SVC_YIELD_FLAG;

	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS,
		    dev_abort_app_if_owner(&pd, &second_vdev));
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS,
		    dev_abort_app_if_owner(&pd, &pdev_granule));
	POINTERS_EQUAL(&first_vdev, pd.da_app_owner);
	CHECK_EQUAL(APP_EXIT_SVC_YIELD_FLAG, pd.da_app_data.exit_flag);
}

/*
 * TC2: Keep the stream handshake active after the app returns.
 *
 * Public APIs tested:
 *   pdev_comm_complete().
 *
 * Aim:
 *   Preserve a pending CONNECT handshake when the app exits without yielding.
 *
 * Method:
 *   Set the PDEV state to READY and the current operation to CONNECT. Call
 *   pdev_comm_complete() with DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD
 *   and app_unwound=true.
 *
 * Expected results:
 *   Communication becomes DEV_COMM_ACTIVE. The operation remains
 *   PDEV_OP_CONNECT and the PDEV state remains RMI_PDEV_STATE_READY.
 */
TEST(pdev_comm_tests, stream_wait_remains_active)
{
	pd.rmi_state = RMI_PDEV_STATE_READY;
	pd.op.curr = PDEV_OP_CONNECT;
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD, true);
	CHECK_EQUAL(DEV_COMM_ACTIVE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_CONNECT, pd.op.curr);
	CHECK_EQUAL(RMI_PDEV_STATE_READY, pd.rmi_state);
}

/*
 * TC3: Wait for app cancellation before completing a failed stream operation.
 *
 * Public APIs tested:
 *   pdev_comm_complete().
 *
 * Aim:
 *   Prevent an error from publishing IDLE before app cancellation finishes.
 *
 * Method:
 *   Set the PDEV state to READY and the operation to CONNECT. Call
 *   pdev_comm_complete() with DEV_ASSIGN_STATUS_DEVICE_ERROR and app_unwound=false,
 *   then repeat with app_unwound=true.
 *
 * Expected results:
 *   The first call leaves communication ACTIVE and the operation CONNECT.
 *   The second sets DEV_COMM_IDLE, RMI_PDEV_STATE_ERROR and
 *   PDEV_OP_STREAM_COMPLETE after the app has exited.
 */
TEST(pdev_comm_tests, failed_stream_waits_for_app_cancellation)
{
	pd.rmi_state = RMI_PDEV_STATE_READY;
	pd.op.curr = PDEV_OP_CONNECT;
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, false);
	CHECK_EQUAL(DEV_COMM_ACTIVE, pd.dev_comm_state);
	CHECK_EQUAL(PDEV_OP_CONNECT, pd.op.curr);
	pdev_comm_complete(&pd, DEV_ASSIGN_STATUS_DEVICE_ERROR, true);
	CHECK_EQUAL(DEV_COMM_IDLE, pd.dev_comm_state);
	CHECK_EQUAL(RMI_PDEV_STATE_ERROR, pd.rmi_state);
	CHECK_EQUAL(PDEV_OP_STREAM_COMPLETE, pd.op.curr);
}

/*
 * TC4: Preserve stream ownership when aborting another granule.
 *
 * Public APIs tested:
 *   dev_abort_app_if_owner().
 *
 * Aim:
 *   Preserve ownership while the stream handshake has no suspended app stack.
 *
 * Method:
 *   Record an owner granule with APP_EXIT_SVC_EXIT_FLAG, then call
 *   dev_abort_app_if_owner() for a different granule. Leave the app
 *   uninitialized so an attempt to enter its abort path fails.
 *
 * Expected results:
 *   The call returns DEV_ASSIGN_STATUS_SUCCESS. The owner pointer and
 *   APP_EXIT_SVC_EXIT_FLAG remain unchanged.
 */
TEST(pdev_comm_tests, abort_non_owner_preserves_stream_wait)
{
	struct granule owner = {};
	struct granule other = {};

	pd.da_app_owner = &owner;
	pd.da_app_data.exit_flag = APP_EXIT_SVC_EXIT_FLAG;
	CHECK_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, dev_abort_app_if_owner(&pd, &other));
	POINTERS_EQUAL(&owner, pd.da_app_owner);
	CHECK_EQUAL(APP_EXIT_SVC_EXIT_FLAG, pd.da_app_data.exit_flag);
}
