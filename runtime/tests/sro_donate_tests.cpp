/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <host_utils.h>
#include <smc-handler.h>
#include <sro.h>
#include <sro_context.h>
#include <status.h>
#include <test_helpers.h>

/* Test-only API defined in runtime/rmi/sro.c */
sro_handle_cb sro_install_test_handler(unsigned long command, sro_handle_cb cb);
}

/*
 * Helper to encode an RmiAddrRangeDesc4KB entry.
 */
static unsigned long encode_addr_desc(uintptr_t base, unsigned long count,
				      unsigned long state)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, base >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}

/*
 * Reserve 'n' contiguous granules and return the base PA.
 */
static uintptr_t reserve_granules(unsigned int n)
{
	return test_helpers_allocate_granules(n);
}

/*
 * Callback that signals SRO completion (SUCCESS).
 * Used by continue / cancel tests where the handler finishes.
 */
static void success_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	res->x[0] = RMI_SUCCESS;
}

/*
 * Callback that returns INCOMPLETE with no MEM_REQ.
 * Used to exercise seal-after-cancel paths.
 */
static void incomplete_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	res->x[0] = RMI_INCOMPLETE;
}

/*
 * Callback that returns INCOMPLETE with MEM_REQ_DONATE,
 * requesting 1 L3 page.  Sets next expected FID to MEM_DONATE.
 */
static void incomplete_donate_req_cb(unsigned long fid,
				     struct smc_result *res)
{
	(void)fid;
	res->x[0] = RMI_INCOMPLETE |
		    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_DONATE) |
		    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CAN_CANCEL);
	res->x[1] = 0UL;
	res->x[2] = INPLACE(RMI_OP_DONATE_BLK_SIZE, RMI_PAGE_L3) |
		    INPLACE(RMI_OP_DONATE_BLK_COUNT, 1UL);
}

/*
 * Find a sealed SRO context and release it.
 */
static void release_ctx(unsigned long handle)
{
	if (sro_ctx_find(handle)) {
		sro_ctx_release();
	}
}

/*
 * Create SRO context expecting OP_CONTINUE.
 */
static unsigned long create_continue_ctx(bool can_cancel)
{
	unsigned long ret = sro_ctx_reserve(SMC_RMI_REC_CREATE, 0UL,
					    can_cancel, false,
					    SMC_RMI_OP_CONTINUE);

	CHECK_EQUAL(RMI_SUCCESS, ret);
	return (unsigned long)sro_ctx_seal();
}

/* ================================================================
 * Test Group for RMI entrypoint validation and SRO context lifetime
 * (donate, continue, reclaim, cancel).
 *
 * Uses lightweight test callbacks installed in the SRO dispatch table
 * so that RMI entry points can be exercised without full REC_CREATE /
 * REC_DESTROY flows. The runtime seals or releases each context.
 * ================================================================
 */
TEST_GROUP(sro_donate_tests) {
	sro_handle_cb m_orig;

	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);

		/* Install the test callback in the REC_CREATE slot */
		m_orig = sro_install_test_handler(SMC_RMI_REC_CREATE,
						  success_cb);
	}
	TEST_TEARDOWN()
	{
		/* Restore the original handler */
		sro_install_test_handler(SMC_RMI_REC_CREATE, m_orig);
	}
};

/* ----------------------------------------------------------------
 * TC_DONATE_01: Invalid (bogus) handle → ERROR_INPUT.
 *
 *  sro_ctx_find() fails before any input validation.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, donate_invalid_handle)
{
	uintptr_t ns_buf = reserve_granules(1U);
	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};
	smc_op_mem_donate(0xDEADBEEFUL, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ================================================================
 * smc_op_continue() tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_CONTINUE_01: Invalid handle → ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, continue_invalid_handle)
{
	struct smc_result res = {};

	smc_op_continue(0xDEADBEEFUL, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_CONTINUE_02: Happy path — handler returns SUCCESS,
 *                 context is released.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, continue_happy_path_success)
{
	sro_handle_cb prev = sro_install_test_handler(SMC_RMI_REC_CREATE,
						      success_cb);
	unsigned long handle = create_continue_ctx(false);

	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Context was released — a second find must fail */
	CHECK_FALSE(sro_ctx_find(handle));

	sro_install_test_handler(SMC_RMI_REC_CREATE, prev);
}

/* ----------------------------------------------------------------
 * TC_CONTINUE_05: Wrong FID — send OP_CONTINUE when
 *                 MEM_DONATE is expected.  The handler returns
 *                 RMI_ERROR_INPUT and the context is sealed
 *                 (not released) so the host can retry with
 *                 the correct command.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, continue_wrong_fid_replay)
{
	sro_handle_cb prev = sro_install_test_handler(SMC_RMI_REC_CREATE,
						      incomplete_donate_req_cb);
	unsigned long handle = create_continue_ctx(false);

	/* First call gets INCOMPLETE | MEM_REQ_DONATE */
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);

	/*
	 * Now the SRO expects MEM_DONATE, but we call OP_CONTINUE
	 * again — wrong FID.  Returns RMI_ERROR_INPUT, context
	 * remains sealed for retry.
	 */
	struct smc_result res2 = {};

	smc_op_continue(handle, 0UL, &res2);

	CHECK_EQUAL(RMI_ERROR_INPUT, res2.x[0]);

	/* Context still sealed — host should retry with correct FID */
	release_ctx(handle);

	sro_install_test_handler(SMC_RMI_REC_CREATE, prev);
}

/* ================================================================
 * smc_op_cancel() tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_CANCEL_01: Invalid handle → ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, cancel_invalid_handle)
{
	struct smc_result res = {};

	smc_op_cancel(0xDEADBEEFUL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_CANCEL_02: can_cancel == false → ERROR_INPUT, context
 *               stays sealed (not released).
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, cancel_not_cancellable)
{
	sro_handle_cb prev = sro_install_test_handler(SMC_RMI_REC_CREATE,
						      success_cb);
	/* can_cancel = false */
	unsigned long handle = create_continue_ctx(false);

	struct smc_result res = {};
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/* Context must still exist (sealed, not released) */
	release_ctx(handle);

	sro_install_test_handler(SMC_RMI_REC_CREATE, prev);
}

/* ----------------------------------------------------------------
 * TC_CANCEL_03: can_cancel == true, handler returns SUCCESS →
 *               context is released.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, cancel_happy_path)
{
	sro_handle_cb prev = sro_install_test_handler(SMC_RMI_REC_CREATE,
						      success_cb);
	/* can_cancel = true */
	unsigned long handle = create_continue_ctx(true);

	struct smc_result res = {};
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Context was released */
	CHECK_FALSE(sro_ctx_find(handle));

	sro_install_test_handler(SMC_RMI_REC_CREATE, prev);
}

/* ----------------------------------------------------------------
 * TC_CANCEL_05: Handler returns INCOMPLETE → context is sealed
 *               (not released).
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, cancel_handler_returns_incomplete)
{
	sro_handle_cb prev = sro_install_test_handler(SMC_RMI_REC_CREATE,
						      incomplete_cb);
	unsigned long handle = create_continue_ctx(true);

	struct smc_result res = {};
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);

	/* Context must still exist (sealed, not released) */
	release_ctx(handle);

	sro_install_test_handler(SMC_RMI_REC_CREATE, prev);
}

/* ================================================================
 * smc_op_mem_reclaim() tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_RECLAIM_01: Invalid handle → ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(sro_donate_tests, reclaim_invalid_handle)
{
	uintptr_t ns_buf = reserve_granules(1U);
	struct smc_result res = {};

	smc_op_mem_reclaim(0xDEADBEEFUL, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}
