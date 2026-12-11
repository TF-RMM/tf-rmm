/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <granule.h>
#include <host_utils.h>
#include <sro.h>
#include <sro_context.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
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
 * Encode an RmiAddrRangeDesc4KB with an explicit block size field.
 */
static unsigned long encode_addr_desc_blk(uintptr_t base, unsigned long count,
					  unsigned long state,
					  unsigned long blk_sz)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, blk_sz) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, base >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}

/*
 * Helper to get a granule physical address by index.
 */
static uintptr_t tr_granule_addr(unsigned int idx)
{
	return host_util_get_granule_base() + (uintptr_t)idx * GRANULE_SIZE;
}

/*
 * Reserve 'n' contiguous granules and return the base PA.
 */
static uintptr_t reserve_granules(unsigned int n)
{
	return test_helpers_allocate_granules(n);
}

/*
 * Minimal callback: accept the donation and signal success.
 * sro_mem_donate asserts "(res->x[1] * GRANULE_SIZE) <= total_mem"
 * after the callback, so x[1] must be the total number of granules
 * described by the addr_list (not the number of range descriptors).
 */
static void noop_donate_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_context *sro = my_sro_ctx();
	unsigned long total_granules = 0UL;

	for (unsigned int i = 0U; i < sro->addr_list.count; i++) {
		unsigned long desc = sro->addr_list.range_desc[i];
		unsigned long cnt = EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc);
		unsigned long sz = EXTRACT(RMI_ADDR_RDESC_4K_SZ, desc);

		total_granules += cnt *
			(XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX -
					 (int)sz) / GRANULE_SIZE);
	}

	res->x[0] = RMI_SUCCESS;
	res->x[1] = total_granules;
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
 * Number of reclaim entries the reclaim_entries_cb callback should
 * produce, and the base address to use for the descriptors.
 */
static unsigned long g_reclaim_count;
static uintptr_t g_reclaim_base;

/*
 * Reclaim callback: fills the context address list with
 * g_reclaim_count entries and returns INCOMPLETE | MEM_REQ_RECLAIM.
 */
static void reclaim_entries_cb(unsigned long fid,
			       struct smc_result *res)
{
	(void)fid;
	struct sro_context *sro = my_sro_ctx();

	addr_list_init(&sro->addr_list, sro->range_desc, LIST_TYPE_OUTPUT, ADDR_LIST_MAX_RANGES);
	for (unsigned long i = 0UL; i < g_reclaim_count; i++) {
		sro->addr_list.range_desc[i] = encode_addr_desc(
				g_reclaim_base + i * GRANULE_SIZE,
				1UL, RMI_OP_MEM_DELEGATED);
	}
	sro->addr_list.count = g_reclaim_count;
	res->x[0] = RMI_INCOMPLETE |
		    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_RECLAIM) |
		    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CANNOT_CANCEL);
	res->x[1] = g_reclaim_count;
}

/*
 * Reserve an SRO context for RTT_DATA_MAP and configure it to expect
 * OP_MEM_DONATE. Leave it assigned to the caller for direct library calls.
 *
 * @xfer     : transfer_req — maximum total memory that can be donated.
 * @is_contig: whether donated memory must be contiguous.
 */
static void create_donate_ctx(unsigned long xfer, bool is_contig)
{
	CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
		xfer, false, is_contig, SMC_RMI_OP_MEM_DONATE));
}

/*
 * Create SRO context expecting OP_CONTINUE.
 */
static void create_continue_ctx(bool can_cancel)
{
	CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
		0UL, can_cancel, false, SMC_RMI_OP_CONTINUE));
}

/*
 * Create SRO context expecting OP_MEM_RECLAIM.
 */
static void create_reclaim_ctx(void)
{
	CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
		0UL, false, false, SMC_RMI_OP_MEM_RECLAIM));
}

/* Change tracking state only; architectural NS buffer access must still work. */
static void mark_tracking_delegated(uintptr_t pa)
{
	struct granule *g = tr_find_fine_granule(pa);

	granule_lock(g, GRANULE_STATE_NS);
	granule_unlock_transition(g, GRANULE_STATE_DELEGATED);
}

/* ================================================================
 * Test Group for shared SRO protocol validation (donate, continue,
 * reclaim, cancel).
 *
 * Uses lightweight callbacks passed directly to the library API so that
 * protocol handling can be exercised without full command flows.
 * Context ownership and release remain the caller's responsibility.
 * ================================================================
 */
TEST_GROUP(lib_sro_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		CHECK_TRUE(sro_ctx_is_idle());
	}

	TEST_TEARDOWN()
	{
		/* The library leaves context lifetime to its caller. */
		sro_ctx_release();
		CHECK_TRUE(sro_ctx_is_idle());
	}
};

/*
 * Per-test call counters for flow integration callbacks.
 * Static so they are accessible from named callback functions below.
 */
static int g_flow_donate_cnt;
static int g_flow_reclaim_cnt;
static int g_flow_cancel_cnt;
static int g_flow_l2_cnt;

/* Callback for flow_donate_continue_success */
static void flow_donate_phase_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	g_flow_donate_cnt++;
	if (g_flow_donate_cnt == 1) {
		/* First continue -> request donation */
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_DONATE) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CAN_CANCEL);
		res->x[1] = 0UL;
		res->x[2] = INPLACE(RMI_OP_DONATE_BLK_SIZE, RMI_PAGE_L3) |
			    INPLACE(RMI_OP_DONATE_BLK_COUNT, 1UL);
	} else if (g_flow_donate_cnt == 2) {
		/* Donate received -> accept */
		res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE,
						      RMI_OP_CANNOT_CANCEL);
		res->x[1] = my_sro_ctx()->addr_list.count;
	} else {
		/* Final continue -> done */
		res->x[0] = RMI_SUCCESS;
	}
}

/* Callback for flow_reclaim_continue_success */
static void flow_reclaim_phase_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	g_flow_reclaim_cnt++;
	if (g_flow_reclaim_cnt == 1) {
		/*
		 * First continue -> request reclaim.
		 * Do NOT populate entries yet; the real handler
		 * only returns the request here.
		 */
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_RECLAIM) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CANNOT_CANCEL);
		res->x[1] = 0UL;
	} else if (g_flow_reclaim_cnt == 2) {
		/*
		 * MEM_RECLAIM dispatch -> populate entries.
		 * Use non-contiguous addresses to prevent
		 * merging into a single descriptor.
		 * All 4 entries fit in one batch so return
		 * MEM_REQ_NONE (like the real handler).
		 */
		struct sro_context *sro = my_sro_ctx();

		addr_list_add_block(&sro->addr_list,
			tr_granule_addr(50U), 3U, RMI_OP_MEM_DELEGATED);
		addr_list_add_block(&sro->addr_list,
			tr_granule_addr(60U), 3U, RMI_OP_MEM_DELEGATED);
		addr_list_add_block(&sro->addr_list,
			tr_granule_addr(70U), 3U, RMI_OP_MEM_DELEGATED);
		addr_list_add_block(&sro->addr_list,
			tr_granule_addr(80U), 3U, RMI_OP_MEM_DELEGATED);
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_NONE) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CANNOT_CANCEL);
		res->x[1] = 4UL;
	} else {
		/* CONTINUE after drain -> done */
		res->x[0] = RMI_SUCCESS;
	}
}

/* Callback for flow_cancel_mid_donate */
static void flow_cancel_phase_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	g_flow_cancel_cnt++;
	if (g_flow_cancel_cnt == 1) {
		/* Continue -> request donation */
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_DONATE) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CAN_CANCEL);
		res->x[1] = 0UL;
		res->x[2] = INPLACE(RMI_OP_DONATE_BLK_SIZE, RMI_PAGE_L3) |
			    INPLACE(RMI_OP_DONATE_BLK_COUNT, 1UL);
	} else if (g_flow_cancel_cnt == 2) {
		CHECK_EQUAL(SMC_RMI_OP_CANCEL, fid);
		res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE,
						      RMI_OP_CANNOT_CANCEL);
		res->x[1] = 0UL;
	} else {
		CHECK_EQUAL(SMC_RMI_OP_CONTINUE, fid);
		res->x[0] = RMI_SUCCESS;
	}
}

/* Callback for flow_l2_block_donate_and_reclaim */
static void flow_l2_phase_cb(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	g_flow_l2_cnt++;
	if (g_flow_l2_cnt == 1) {
		/*
		 * First continue -> request donation:
		 * 1 * L2 block, non-contiguous, delegate state.
		 */
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_DONATE) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CAN_CANCEL);
		res->x[1] = 0UL;
		res->x[2] = INPLACE(RMI_OP_DONATE_BLK_SIZE, RMI_BLOCK_L2) |
			    INPLACE(RMI_OP_DONATE_BLK_COUNT, 1UL) |
			    INPLACE(RMI_OP_DONATE_MEM_CONTIG, RMI_OP_MEM_NON_CONTIG);
	} else if (g_flow_l2_cnt == 2) {
		/*
		 * Donate accepted -> request reclaim.
		 * Do NOT populate entries; the real handler
		 * returns MEM_REQ_RECLAIM here without entries.
		 */
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_RECLAIM) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CANNOT_CANCEL);
		res->x[1] = my_sro_ctx()->addr_list.count;
	} else if (g_flow_l2_cnt == 3) {
		/*
		 * MEM_RECLAIM dispatch -> populate a single
		 * reclaim entry.  All entries fit so return
		 * MEM_REQ_NONE (like the real handler).
		 */
		struct sro_context *sro = my_sro_ctx();

		addr_list_add_block(&sro->addr_list,
			tr_granule_addr(100U), 3U, RMI_OP_MEM_DELEGATED);
		res->x[0] = RMI_INCOMPLETE |
			    INPLACE(RMI_OP_MEM_REQ, RMI_OP_MEM_REQ_NONE) |
			    INPLACE(RMI_OP_CAN_CANCEL_BIT, RMI_OP_CANNOT_CANCEL);
		res->x[1] = 1UL;
	} else {
		/* CONTINUE after drain -> done */
		res->x[0] = RMI_SUCCESS;
	}
}

/* ================================================================
 * sro_mem_donate() tests
 * ================================================================
 */

/* Leave the offer unconsumed so the Host can retry the same donation. */
static void busy_donate_cb(unsigned long fid, struct smc_result *res)
{
	CHECK_EQUAL(SMC_RMI_OP_MEM_DONATE, fid);
	res->x[0] = RMI_BUSY;
	res->x[1] = 0UL;
}

/*
 * TC1: Retry a busy non-contiguous donation.
 *
 * Public APIs tested:
 *   sro_mem_donate().
 * Aim:
 *   Preserve the outstanding donation request when its callback returns BUSY.
 * Method:
 *   Offer one delegated page twice on the same context, first to a busy
 *   callback and then to one that accepts the page.
 * Expected results:
 *   The first call returns BUSY and consumes zero pages. The retry succeeds
 *   and consumes one page.
 */
TEST(lib_sro_tests, retry_busy_donation)
{
	create_donate_ctx(GRANULE_SIZE, false);
	uintptr_t list = reserve_granules(1U);
	struct smc_result res = {};

	*(unsigned long *)list = encode_addr_desc(reserve_granules(1U), 1UL, RMI_OP_MEM_DELEGATED);
	sro_mem_donate(list, 1UL, busy_donate_cb, &res);
	CHECK_EQUAL(RMI_BUSY, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	sro_mem_donate(list, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(1UL, res.x[1]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_02: Unaligned list_addr → ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_unaligned_list_addr)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);

	uintptr_t ns_buf = reserve_granules(1U);
	/* Misalign by 3 bytes */
	uintptr_t bad_addr = ns_buf + 3UL;

	struct smc_result res = {};

	sro_mem_donate(bad_addr, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_04: Contiguous context with list_count > 1 → ERROR_INPUT.
 *
 *  is_contig=true requires a single entry in the list.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_contig_multi_entry)
{
	unsigned long xfer = 2UL * GRANULE_SIZE;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);
	list[1] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 2UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_05: List access does not depend on its tracking granule.
 *
 *  Architectural NS access is authoritative, so a non-NS tracking state
 *  does not reject the list before it is accessed.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_list_ignores_tracking_state)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);

	uintptr_t del_buf = reserve_granules(1U);

	mark_tracking_delegated(del_buf);

	struct smc_result res = {};

	sro_mem_donate(del_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_06: Entry with CNT == 0 is skipped during validation.
 *
 *  Zero-count entries are allowed and silently skipped.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_zero_cnt_entry)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;
	/* CNT = 0 */
	list[0] = encode_addr_desc(ns_buf, 0UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_07: Mixed valid/zero-count entries — valid entries
 *               are processed, zero-count entries are skipped.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_mixed_zero_cnt)
{
	unsigned long xfer = 2UL * GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);
	list[1] = encode_addr_desc(ns_buf, 0UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 2UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_08: Total transfer exceeds transfer_req → ERROR_INPUT.
 *
 *  Context allows 1 × GRANULE_SIZE; donation list claims 2.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_transfer_exceeds_req)
{
	/* Allow only 1 granule worth of transfer */
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;
	/* Two entries, each CNT=1 -> total = 2 * GRANULE_SIZE > xfer */
	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);
	list[1] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 2UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_09: Entry address not aligned to block size → ERROR_INPUT.
 *
 *  Encode an entry with L2 (2 MB) block size.  The minimum alignment
 *  becomes 2 MB, but the entry address is only 4 KB-aligned.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_entry_addr_unaligned_to_blk_size)
{
	/* L2 block size = 2 MB; allow enough transfer */
	unsigned long l2_blk_sz = 1UL;  /* blk_sz field 1 -> XLAT level 2 */
	unsigned long l2_size = XLAT_BLOCK_SIZE(XLAT_TABLE_LEVEL_MAX -
						(int)l2_blk_sz);
	unsigned long xfer = l2_size;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	/*
	 * The granule address is 4 KB-aligned but almost certainly
	 * not 2 MB-aligned, so the check will fail.  Guard against
	 * the unlikely case that it happens to be aligned.
	 */
	uintptr_t entry_addr = ns_buf;

	if (ALIGNED(entry_addr, l2_size)) {
		/* Shift by one granule to break 2 MB alignment */
		entry_addr += GRANULE_SIZE;
	}
	CHECK_FALSE(ALIGNED(entry_addr, l2_size));

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc_blk(entry_addr, 1UL,
				       RMI_OP_MEM_DELEGATED, l2_blk_sz);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_10: Happy path — single valid L3 entry → SUCCESS.
 *
 *  The donation reaches the noop test callback which returns
 *  RMI_SUCCESS.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_happy_path_single_entry)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	uintptr_t donor = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(1UL, res.x[1]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11: Happy path — contiguous, single entry → SUCCESS.
 *
 *  is_contig=true with exactly one entry should pass.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_happy_path_contig_single)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	uintptr_t donor = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC11: Reject padding in a contiguous donation list.
 *
 * Public APIs tested:
 *   sro_mem_donate().
 * Aim:
 *   Check the Host's list length before empty descriptors are skipped.
 * Method:
 *   Offer one delegated page between two zero-count descriptors.
 * Expected results:
 *   DONATE returns RMI_ERROR_INPUT and consumes zero granules.
 */
TEST(lib_sro_tests, donate_contig_valid_plus_zero_cnt)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	uintptr_t donor = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;
	/* Zero-count entry (skipped) */
	list[0] = encode_addr_desc(ns_buf, 0UL, RMI_OP_MEM_DELEGATED);
	/* Valid single entry */
	list[1] = encode_addr_desc(donor, 1UL, RMI_OP_MEM_DELEGATED);
	/* Another zero-count entry (skipped) */
	list[2] = encode_addr_desc(ns_buf, 0UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 3UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11c: Contiguous donation where two valid entries exist
 *                among zero-count padding → ERROR_INPUT.
 *
 *  Even when separated by zero-count entries, having more than
 *  one valid descriptor is rejected in contiguous mode.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_contig_two_valid_with_zeros)
{
	unsigned long xfer = 2UL * GRANULE_SIZE;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);
	list[1] = encode_addr_desc(ns_buf, 0UL, RMI_OP_MEM_DELEGATED);
	list[2] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 3UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11d: Contiguous donation with multi-granule power-of-2
 *                block, properly aligned → SUCCESS.
 *
 *  Single entry: 2 × L3 (4K) = 8 KB, power of 2, addr aligned
 *  to 8 KB.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_contig_multi_granule_aligned)
{
	unsigned long cnt = 2UL;
	unsigned long total_size = cnt * GRANULE_SIZE; /* 8 KB */
	unsigned long xfer = total_size;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	/*
	 * Find a donor address that is aligned to total_size (8 KB).
	 * Reserve enough granules and pick an aligned base.
	 */
	uintptr_t pool = reserve_granules(4U);
	uintptr_t donor = round_up(pool, total_size);

	CHECK_TRUE(ALIGNED(donor, total_size));

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, cnt, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11e: Contiguous donation with non-power-of-2 total
 *                size → ERROR_INPUT.
 *
 *  3 × GRANULE_SIZE = 12 KB is not a power of 2.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_contig_non_power_of_two)
{
	unsigned long cnt = 3UL;
	unsigned long total_size = cnt * GRANULE_SIZE; /* 12 KB */
	unsigned long xfer = total_size;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	/*
	 * Even with a naturally aligned address, the non-power-of-2
	 * total size causes validation to fail.
	 */
	uintptr_t donor = reserve_granules(4U);

	donor = round_up(donor, total_size);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, cnt, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11f: Contiguous donation — total is power-of-2 but
 *                addr not aligned to total size → ERROR_INPUT.
 *
 *  2 × 4K = 8 KB (power of 2). Address is 4 KB-aligned (valid
 *  for non-contig L3) but not 8 KB-aligned.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_contig_addr_not_aligned_to_total)
{
	unsigned long cnt = 2UL;
	unsigned long total_size = cnt * GRANULE_SIZE; /* 8 KB */
	unsigned long xfer = total_size;

	create_donate_ctx(xfer, true);
	uintptr_t ns_buf = reserve_granules(1U);

	/*
	 * Find a donor address that IS 4 KB-aligned (block-aligned)
	 * but NOT 8 KB-aligned (total-size-aligned).
	 */
	uintptr_t pool = reserve_granules(4U);
	uintptr_t aligned = round_up(pool, total_size);
	uintptr_t donor = aligned + GRANULE_SIZE; /* 4K-aligned, not 8K */

	CHECK_TRUE(ALIGNED(donor, GRANULE_SIZE));
	CHECK_FALSE(ALIGNED(donor, total_size));

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, cnt, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11g: Descriptor with wrong memory state → ERROR_INPUT.
 *
 *  Context expects DELEGATE, but descriptor says UNDELEGATE.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_wrong_state)
{
	unsigned long xfer = GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, 1UL, RMI_OP_MEM_UNDELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_11h: Maximum descriptor block count exceeds transfer_req
 *                → ERROR_INPUT.
 *
 *  For a 4K granule, CNT is a 10-bit field (max 1023). Encode that
 *  maximum count with a transfer_req allowing only one granule.
 *  The donation must be rejected because its total size is too large.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_total_exceeds_transfer_req_large_cnt)
{
	/*
	 * Allow only 1 granule of transfer, but request a descriptor
	 * with the maximum possible block count (1023 * 4K = ~4 MB).
	 */
	unsigned long max_cnt = (1UL << RMI_ADDR_RDESC_4K_CNT_WIDTH) - 1UL;
	unsigned long xfer = GRANULE_SIZE; /* much less than max_cnt pages */

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, max_cnt, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_12: list_count is clamped to ADDR_LIST_MAX_RANGES.
 *
 *  Pass a huge list_count. The framework silently clamps it
 *  before reading from the NS buffer.  Verify the donation
 *  still succeeds (with the noop callback) and consumed count
 *  does not exceed ADDR_LIST_MAX_RANGES.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_list_count_clamped)
{
	/*
	 * Allow a large transfer_req so the total-mem check passes
	 * even after clamping to ADDR_LIST_MAX_RANGES entries.
	 */
	unsigned long xfer = ADDR_LIST_MAX_RANGES * GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	/* Fill the entire NS page with valid descriptors */
	unsigned long *list = (unsigned long *)ns_buf;

	for (unsigned long i = 0; i < ADDR_LIST_MAX_RANGES; i++) {
		uintptr_t fake_addr = ns_buf + i * GRANULE_SIZE;

		list[i] = encode_addr_desc(fake_addr, 1UL,
					   RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};
	/* Request far more than ADDR_LIST_MAX_RANGES */
	sro_mem_donate(ns_buf,
			  ADDR_LIST_MAX_RANGES + 100UL, noop_donate_cb, &res);

	/* Should succeed, and consumed must not exceed the maximum */
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(res.x[1] <= ADDR_LIST_MAX_RANGES);
}

/* ----------------------------------------------------------------
 * TC_DONATE_13: list starts mid-granule, count clamped to avoid
 *               crossing the granule boundary.
 *
 *  Place the list at an 8-byte-aligned offset inside an NS
 *  granule.  Verify that the framework caps list_count so the
 *  operation doesn't cross the granule boundary.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_mid_granule_boundary_clamp)
{
	unsigned long xfer = ADDR_LIST_MAX_RANGES * GRANULE_SIZE;

	create_donate_ctx(xfer, false);
	uintptr_t ns_buf = reserve_granules(1U);

	/*
	 * Start the list 8 bytes (one entry) into the granule.
	 * The maximum number of 8-byte entries that fit without
	 * crossing the granule boundary is ADDR_LIST_MAX_RANGES - 1.
	 */
	uintptr_t list_addr = ns_buf + sizeof(unsigned long);
	unsigned long *list = (unsigned long *)list_addr;

	for (unsigned long i = 0; i < ADDR_LIST_MAX_RANGES - 1UL; i++) {
		uintptr_t fake_addr = ns_buf + i * GRANULE_SIZE;

		list[i] = encode_addr_desc(fake_addr, 1UL,
					   RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	sro_mem_donate(list_addr, ADDR_LIST_MAX_RANGES, noop_donate_cb, &res);

	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	/* Maximum entries that fit: ADDR_LIST_MAX_RANGES - 1 */
	CHECK_TRUE(res.x[1] <= (ADDR_LIST_MAX_RANGES - 1UL));
}

/* ================================================================
 * sro_dispatch() continue tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_CONTINUE_03: Handler returns INCOMPLETE with MEM_REQ_DONATE.
 *
 *  Dispatch updates the expected FID and donation contract, including
 *  transfer size, memory state, contiguity and cancellation permission.
 *  The caller retains ownership of the context.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, continue_incomplete_donate_req)
{
	create_continue_ctx(false);

	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, incomplete_donate_req_cb, &res);

	unsigned long status = unpack_return_code(res.x[0]).status;

	CHECK_EQUAL(RMI_INCOMPLETE, status);

	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);

	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);
	CHECK_EQUAL(SMC_RMI_OP_MEM_DONATE, my_sro_protocol()->expected_fid);
	CHECK_EQUAL(GRANULE_SIZE, my_sro_protocol()->transfer_req);
	CHECK_EQUAL(RMI_OP_MEM_DELEGATED, my_sro_protocol()->mem_state);
	CHECK_FALSE(my_sro_protocol()->is_contig);
	CHECK_TRUE(my_sro_protocol()->can_cancel);
}

/* ----------------------------------------------------------------
 * TC_CONTINUE_04: Handler returns INCOMPLETE with MEM_REQ_RECLAIM.
 *
 *  Dispatch records the reclaim result and next expected FID, and
 *  disables cancellation. The caller retains ownership of the context.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, continue_incomplete_reclaim_req)
{
	g_reclaim_count = 3UL;
	g_reclaim_base = tr_granule_addr(10U);

	create_continue_ctx(false);

	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, reclaim_entries_cb, &res);

	unsigned long status = unpack_return_code(res.x[0]).status;

	CHECK_EQUAL(RMI_INCOMPLETE, status);

	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);

	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, mem_req);
	CHECK_EQUAL(SMC_RMI_OP_MEM_RECLAIM, my_sro_protocol()->expected_fid);
	CHECK_EQUAL(SMC_RMI_OP_MEM_RECLAIM, my_sro_protocol()->prev_exp_fid);
	CHECK_EQUAL(res.x[0], my_sro_protocol()->reclaim_res);
	CHECK_FALSE(my_sro_protocol()->can_cancel);
}

/* ================================================================
 * sro_dispatch() cancel tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_CANCEL_04: Cancel bypasses expected-FID check.
 *
 *  Put the context into INCOMPLETE | MEM_REQ_DONATE state
 *  (expected_fid = MEM_DONATE).  Cancel should still succeed
 *  because sro_dispatch does not enforce FID match for cancel.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, cancel_bypasses_expected_fid)
{
	create_continue_ctx(false);

	/* Drive to INCOMPLETE|MEM_DONATE -> expected_fid = MEM_DONATE */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, incomplete_donate_req_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);

	/* The donation response enabled cancellation despite expecting MEM_DONATE. */
	struct smc_result cres = {};

	sro_dispatch(SMC_RMI_OP_CANCEL, success_cb, &cres);
	CHECK_EQUAL(RMI_SUCCESS, cres.x[0]);

	/* Dispatch leaves release to the caller. */
	CHECK_EQUAL(SRO_STATE_RESERVED, my_sro_protocol()->state);
}

/* ================================================================
 * sro_mem_reclaim() tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_RECLAIM_02: Unaligned list_addr → ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_unaligned_list_addr)
{
	create_reclaim_ctx();

	uintptr_t ns_buf = reserve_granules(1U);
	uintptr_t bad_addr = ns_buf + 3UL; /* misaligned */

	struct smc_result res = {};

	sro_mem_reclaim(bad_addr, 1UL, success_cb, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_RECLAIM_03: Handler produces reclaim entries, host drains
 *                them in a single OP_MEM_RECLAIM call.
 *
 *  The reclaim_entries_cb fills the context address list.
 *  sro_mem_reclaim dispatches the callback and copies the entries
 *  to NS memory in the same call.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_drain_single_batch)
{
	uintptr_t ns_buf = reserve_granules(2U);

	g_reclaim_count = 3UL;
	g_reclaim_base = tr_granule_addr(10U);

	create_reclaim_ctx();

	/* The callback produces three descriptors for the library to copy to NS. */
	struct smc_result res = {};

	sro_mem_reclaim(ns_buf, 10UL, reclaim_entries_cb, &res);

	/* All three entries drained in one shot. */
	CHECK_EQUAL(3UL, res.x[1]);
}

/* ----------------------------------------------------------------
 * TC_RECLAIM_04: Reclaim with more pending entries than list_count →
 *                returns INCOMPLETE | MEM_REQ_RECLAIM, memmoves
 *                remaining entries, then second call drains rest.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_multi_batch_memmove)
{
	uintptr_t ns_buf = reserve_granules(2U);

	g_reclaim_count = 5UL;
	g_reclaim_base = tr_granule_addr(20U);

	create_reclaim_ctx();

	/* First call: host requests only 2 entries from 5 pending */
	struct smc_result res = {};

	sro_mem_reclaim(ns_buf, 2UL, reclaim_entries_cb, &res);

	unsigned long status = unpack_return_code(res.x[0]).status;

	CHECK_EQUAL(RMI_INCOMPLETE, status);
	CHECK_EQUAL(2UL, res.x[1]);

	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);

	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, mem_req);

	/* Second call: drain the remaining 3 entries */
	struct smc_result res2 = {};

	sro_mem_reclaim(ns_buf, 10UL, reclaim_entries_cb, &res2);
	CHECK_EQUAL(3UL, res2.x[1]);
}

/* ----------------------------------------------------------------
 * TC_RECLAIM_05: Reclaim output does not depend on tracking state.
 *
 *  Pending entries can be copied through a buffer whose tracking granule
 *  is delegated because architectural NS access is authoritative.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_copy_ignores_tracking_state)
{
	uintptr_t del_buf = reserve_granules(1U);

	mark_tracking_delegated(del_buf);

	g_reclaim_count = 2UL;
	g_reclaim_base = tr_granule_addr(30U);

	create_reclaim_ctx();

	/*
	 * First call with a valid NS buffer to trigger the handler
	 * and populate pending descriptors.  Request only 1 of 2 so there
	 * are still pending entries.
	 */
	uintptr_t ns_buf = reserve_granules(1U);
	struct smc_result res = {};

	sro_mem_reclaim(ns_buf, 1UL, reclaim_entries_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(1UL, res.x[1]);

	/* Second call: the delegated tracking granule does not gate the copy. */
	struct smc_result res2 = {};

	sro_mem_reclaim(del_buf, 1UL, reclaim_entries_cb, &res2);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res2.x[0]).status);
	CHECK_EQUAL(1UL, res2.x[1]);
}

/* ----------------------------------------------------------------
 * TC_RECLAIM_06: list_count clamped to ADDR_LIST_MAX_RANGES.
 *
 *  Pass a huge list_count to sro_mem_reclaim; verify it
 *  is silently capped and does not cause OOB access.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_list_count_clamped)
{
	uintptr_t ns_buf = reserve_granules(1U);

	g_reclaim_count = 4UL;
	g_reclaim_base = tr_granule_addr(40U);

	create_reclaim_ctx();

	struct smc_result res = {};

	sro_mem_reclaim(ns_buf, ADDR_LIST_MAX_RANGES + 100UL, reclaim_entries_cb, &res);

	/* Should drain all 4 entries (list_count capped >= 4) */
	CHECK_EQUAL(4UL, res.x[1]);
}

/* ----------------------------------------------------------------
 * TC_RECLAIM_07: Reclaim when context expects
 *               MEM_DONATE returns RMI_ERROR_INPUT.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, reclaim_zero_list_count_wrong_fid)
{
	create_continue_ctx(false);

	/* CONTINUE -> INCOMPLETE | MEM_REQ_DONATE */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, incomplete_donate_req_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Now send MEM_RECLAIM (wrong FID) */
	uintptr_t ns_buf = reserve_granules(1U);
	struct smc_result rres = {};

	sro_mem_reclaim(ns_buf, 0UL, incomplete_donate_req_cb, &rres);

	/* Wrong FID -> RMI_ERROR_INPUT */
	CHECK_EQUAL(RMI_ERROR_INPUT, rres.x[0]);
}

/* ================================================================
 * Full SRO flow integration tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_FLOW_01: Full donate flow — CONTINUE → INCOMPLETE|DONATE →
 *             MEM_DONATE → CONTINUE → SUCCESS.
 *
 *  Models the programming model from the spec:
 *    result = RMI_OP_CONTINUE(handle)
 *    if result.mem == DONATE: result = donate_mem(...)
 *    result = RMI_OP_CONTINUE(handle)
 *    → SUCCESS → done
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, flow_donate_continue_success)
{
	g_flow_donate_cnt = 0;

	create_continue_ctx(false);

	/* Phase 1: CONTINUE -> INCOMPLETE | MEM_REQ_DONATE */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_donate_phase_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Phase 2: MEM_DONATE */
	uintptr_t ns_buf = reserve_granules(1U);
	uintptr_t donor = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(donor, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result dres = {};

	sro_mem_donate(ns_buf, 1UL, flow_donate_phase_cb, &dres);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(dres.x[0]).status);
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, my_sro_protocol()->expected_fid);
	CHECK_FALSE(my_sro_protocol()->can_cancel);

	/* Phase 3: CONTINUE returns the terminal result. */
	struct smc_result fres = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_donate_phase_cb, &fres);
	CHECK_EQUAL(RMI_SUCCESS, fres.x[0]);

	/* The caller still owns the context after terminal dispatch. */
	CHECK_EQUAL(SRO_STATE_RESERVED, my_sro_protocol()->state);
}

/* ----------------------------------------------------------------
 * TC_FLOW_02: Full reclaim flow — CONTINUE → INCOMPLETE|RECLAIM →
 *             MEM_RECLAIM (multi-batch) → CONTINUE → SUCCESS.
 *
 *  After reclaim entries are drained, expected_fid reverts to
 *  CONTINUE so the host finishes with OP_CONTINUE → SUCCESS.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, flow_reclaim_continue_success)
{
	g_flow_reclaim_cnt = 0;

	create_continue_ctx(false);

	/* Phase 1: CONTINUE -> INCOMPLETE | MEM_REQ_RECLAIM */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_reclaim_phase_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Phase 2: MEM_RECLAIM batch 1 (2 of 4 entries) */
	uintptr_t ns_buf = reserve_granules(1U);
	struct smc_result rres = {};

	sro_mem_reclaim(ns_buf, 2UL, flow_reclaim_phase_cb, &rres);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(rres.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    EXTRACT(RMI_OP_MEM_REQ, rres.x[0]));
	CHECK_EQUAL(2UL, rres.x[1]);

	/* Phase 2 continued: MEM_RECLAIM batch 2 (remaining 2 entries) */
	struct smc_result rres2 = {};

	sro_mem_reclaim(ns_buf, 10UL, flow_reclaim_phase_cb, &rres2);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(rres2.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    EXTRACT(RMI_OP_MEM_REQ, rres2.x[0]));
	CHECK_EQUAL(2UL, rres2.x[1]);

	/* Phase 3: All entries drained -> CONTINUE -> SUCCESS */
	struct smc_result fres = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_reclaim_phase_cb, &fres);
	CHECK_EQUAL(RMI_SUCCESS, fres.x[0]);

	CHECK_EQUAL(SRO_STATE_RESERVED, my_sro_protocol()->state);
}

/* ----------------------------------------------------------------
 * TC_FLOW_03: Cancel mid-flow — CONTINUE → INCOMPLETE|DONATE →
 *             OP_CANCEL → INCOMPLETE|NONE → CONTINUE → SUCCESS.
 *
 *  The cancel callback disables cancellation and requests continuation.
 *  The final CONTINUE completes the operation; the caller retains
 *  ownership of the context.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, flow_cancel_mid_donate)
{
	g_flow_cancel_cnt = 0;

	/* can_cancel = true */
	create_continue_ctx(true);

	/* Phase 1: CONTINUE -> INCOMPLETE | MEM_REQ_DONATE */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_cancel_phase_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);

	/* Host decides to cancel instead of donating */
	struct smc_result cres = {};

	sro_dispatch(SMC_RMI_OP_CANCEL, flow_cancel_phase_cb, &cres);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(cres.x[0]).status);
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, my_sro_protocol()->expected_fid);
	CHECK_FALSE(my_sro_protocol()->can_cancel);
	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_cancel_phase_cb, &cres);
	CHECK_EQUAL(RMI_SUCCESS, cres.x[0]);

	/* The caller still owns the context after terminal dispatch. */
	CHECK_EQUAL(SRO_STATE_RESERVED, my_sro_protocol()->state);
}

/* ================================================================
 * L2-block / max-block-count donation and reclaim tests
 * ================================================================
 */

/* ----------------------------------------------------------------
 * TC_FLOW_04: Donate 512 L3 granules as a single L2 block
 *             descriptor, followed by reclaim.
 *
 *  The SRO callback requests 1 × L2 block (2 MB = 512 × L3).
 *  The host satisfies this with a single L2 descriptor (cnt=1,
 *  blk_sz=RMI_BLOCK_L2).  After donation the callback returns
 *  INCOMPLETE | MEM_REQ_RECLAIM with 1 reclaim entry, which the
 *  host drains via MEM_RECLAIM, then CONTINUE → SUCCESS.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, flow_l2_block_donate_and_reclaim)
{
	g_flow_l2_cnt = 0;

	/*
	 * L2 block size = XLAT_BLOCK_SIZE(2) = 2 MB.
	 * In the 4K-granule descriptor format, SZ=1 -> L2.
	 */
	const unsigned long l2_blk_sz_enc = RMI_BLOCK_L2;
	const unsigned long l2_block_size =
		XLAT_BLOCK_SIZE((int)(XLAT_TABLE_LEVEL_MAX -
				      (int)l2_blk_sz_enc));

	create_continue_ctx(false);

	/* Phase 1: CONTINUE -> INCOMPLETE | MEM_REQ_DONATE */
	struct smc_result res = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_l2_phase_cb, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Verify the requested block params in res.x[2] */
	CHECK_EQUAL(RMI_BLOCK_L2,
		    EXTRACT(RMI_OP_DONATE_BLK_SIZE, res.x[2]));
	CHECK_EQUAL(1UL,
		    EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));

	/*
	 * Phase 2: MEM_DONATE - supply a single L2 descriptor.
	 * Need a 2 MB-aligned range of 512 granules.  Reserve extra
	 * granules to guarantee alignment.
	 */
	uintptr_t ns_buf = reserve_granules(1U);
	unsigned int l2_granules = (unsigned int)(l2_block_size / GRANULE_SIZE);
	uintptr_t pool = reserve_granules(2U * l2_granules);
	uintptr_t donor = round_up(pool, l2_block_size);

	CHECK_TRUE(ALIGNED(donor, l2_block_size));

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc_blk(donor, 1UL,
				       RMI_OP_MEM_DELEGATED, l2_blk_sz_enc);

	struct smc_result dres = {};

	sro_mem_donate(ns_buf, 1UL, flow_l2_phase_cb, &dres);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(dres.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    EXTRACT(RMI_OP_MEM_REQ, dres.x[0]));

	/* Phase 3: MEM_RECLAIM - drain the single reclaim entry */
	struct smc_result rres = {};

	sro_mem_reclaim(ns_buf, 10UL, flow_l2_phase_cb, &rres);
	CHECK_EQUAL(1UL, rres.x[1]);

	/* Phase 4: All entries drained -> CONTINUE -> SUCCESS */
	struct smc_result fres = {};

	sro_dispatch(SMC_RMI_OP_CONTINUE, flow_l2_phase_cb, &fres);
	CHECK_EQUAL(RMI_SUCCESS, fres.x[0]);

	CHECK_EQUAL(SRO_STATE_RESERVED, my_sro_protocol()->state);
}

/* ----------------------------------------------------------------
 * TC_DONATE_MAX_BLK: Donate a single descriptor with the maximum
 *                    block count (1023 × L3 = 1023 × 4K) → SUCCESS.
 *
 *  Verifies that the addr_list validator accepts descriptors at
 *  the maximum allowed count boundary.
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_max_block_count)
{
	unsigned long max_cnt =
		(1UL << RMI_ADDR_RDESC_4K_CNT_WIDTH) - 1UL; /* 1023 */
	unsigned long total_size = max_cnt * GRANULE_SIZE;

	create_donate_ctx(total_size, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;

	list[0] = encode_addr_desc(ns_buf, max_cnt, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/* ----------------------------------------------------------------
 * TC_DONATE_MAX_BLK_PLUS_ONE: Donate a descriptor whose block
 *                             count exceeds the 10-bit field
 *                             maximum → handled gracefully.
 *
 *  Mask CNT = max_cnt + 1 = 1024 to the 10-bit CNT field, yielding 0.
 *  A zero-count entry is silently skipped during validation,
 *  so the donate succeeds with total_mem = 0 (no memory
 *  actually transferred).
 * ----------------------------------------------------------------
 */
TEST(lib_sro_tests, donate_max_block_count_plus_one_wraps)
{
	unsigned long max_cnt =
		(1UL << RMI_ADDR_RDESC_4K_CNT_WIDTH) - 1UL; /* 1023 */
	unsigned long total_size = GRANULE_SIZE; /* small enough */

	create_donate_ctx(total_size, false);
	uintptr_t ns_buf = reserve_granules(1U);

	unsigned long *list = (unsigned long *)ns_buf;
	/*
	 * max_cnt + 1 = 1024, which overflows the 10-bit CNT field to 0.
	 * INPLACE does not mask, so we must mask the count ourselves
	 * to avoid corrupting adjacent descriptor fields.
	 */
	unsigned long cnt_mask = (1UL << RMI_ADDR_RDESC_4K_CNT_WIDTH) - 1UL;

	list[0] = encode_addr_desc(ns_buf, (max_cnt + 1UL) & cnt_mask,
				   RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	sro_mem_donate(ns_buf, 1UL, noop_donate_cb, &res);
	/*
	 * The entry has CNT=0 after truncation, so it is skipped.
	 * total_mem = 0 ≤ transfer_req, validation passes.
	 */
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}
