/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <firme.h>
#include <granule.h>
#include <host_harness_default.h>
#include <host_utils.h>
#include <smc-handler.h>
#include <sro_context.h>
#include <status.h>
#include <test_helpers.h>
#include <tracking_region_test.h>
}

static struct plat_memory_bank dram, device;
static uintptr_t pause_donor;
static const unsigned long gpi_cookie = 0x534fUL;

/* Put conventional and device memory in one region so it needs two metadata pages. */
static bool tracking_mem_banks(unsigned long category, unsigned long *count,
			       const struct plat_memory_bank **banks)
{
	if ((category != RMI_MEM_CATEGORY_CONVENTIONAL) &&
	    (category != RMI_MEM_CATEGORY_DEV_NCOH)) {
		return false;
	}
	*banks = category == RMI_MEM_CATEGORY_CONVENTIONAL ? &dram : &device;
	*count = 1UL;
	return true;
}

/* Defer the selected donor's real PAS change until EL3 receives its cookie. */
static bool pause_gpi_delegation(unsigned long fid, struct smc_args *args, struct smc_result *res)
{
	if ((fid == SMC_FIRME_GM_GPI_SET) && (args->v[0] == pause_donor)) {
		CHECK_EQUAL(1UL, args->v[1]);
		CHECK_EQUAL(GPT_GPI_REALM, args->v[2]);
		res->x[0] = FIRME_INCOMPLETE;
		res->x[2] = gpi_cookie;
		return true;
	}
	if (fid == SMC_FIRME_GM_GPI_OP_CONTINUE) {
		struct smc_args set = SMC_ARGS_3(pause_donor, 1UL, GPT_GPI_REALM);

		CHECK_EQUAL(gpi_cookie, args->v[0]);
		host_monitor_call_default(SMC_FIRME_GM_GPI_SET, &set, res);
		return true;
	}
	return false;
}

struct tracking_operation {
	unsigned long handle;
	uintptr_t list;
	struct tracking_region_test_page pages[2];
	struct tracking_region *tr;
};

static void expect_backing(const struct tracking_region_test_page *page, uintptr_t expected)
{
	uintptr_t pa;

	CHECK_TRUE(tracking_region_test_page_mapped(page, &pa));
	CHECK_EQUAL(expected, pa);
}

static void expect_request(unsigned long status, unsigned long request, unsigned long cancellable)
{
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(status).status);
	CHECK_EQUAL(request, EXTRACT(RMI_OP_MEM_REQ, status));
	CHECK_EQUAL(cancellable, EXTRACT(RMI_OP_CAN_CANCEL_BIT, status));
}

static struct smc_result donate(const struct tracking_operation *op, uintptr_t pa,
				unsigned long state)
{
	struct smc_result res = {};

	*(unsigned long *)op->list = INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, 1UL) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, pa >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, state);
	smc_op_mem_donate(op->handle, op->list, 1UL, &res);
	CHECK_EQUAL(1UL, res.x[1]);
	return res;
}

static void cancel_and_reclaim(const struct tracking_operation *op, uintptr_t pa,
			       unsigned long state)
{
	struct smc_result res = {};

	smc_op_cancel(op->handle, &res);
	expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	smc_op_mem_reclaim(op->handle, op->list, 1UL, &res);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	CHECK_EQUAL(1UL, res.x[1]);
	unsigned long desc = *(unsigned long *)op->list;

	CHECK_EQUAL(pa, RMI_ADDR_RDESC_4K_GET_ADDR(desc));
	CHECK_EQUAL(1UL, EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc));
	CHECK_EQUAL(state, EXTRACT(RMI_ADDR_RDESC_4K_ST, desc));
	CHECK_FALSE(tracking_region_test_page_mapped(&op->pages[0], NULL));
	CHECK_TRUE(tracking_region_test_has_state(op->tr, trs_none, true));
	smc_op_continue(op->handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(tracking_region_test_has_state(op->tr, trs_none, false));
	CHECK_TRUE(sro_ctx_is_idle());
}

TEST_GROUP(tracking_cancel_tests) {
	struct tracking_operation op;
	struct smc_result res;
	uintptr_t target;
	size_t saved_pages;

	TEST_SETUP()
	{
		const unsigned long size = TRACKING_REGION_MIN_SIZE;
		union test_harness_cbs cb;
		unsigned long idx;
		const enum tr_mem_type types[] = {TR_MEM_TYPE_CONV, TR_MEM_TYPE_DEV};

		saved_pages = 0U;
		test_helpers_init();
		dram.base = host_util_get_granule_base();
		target = round_up(dram.base + size, size);
		dram.size = target + 2UL * GRANULE_SIZE - dram.base;
		device = {target + 2UL * GRANULE_SIZE, GRANULE_SIZE};
		CHECK_TRUE(device.base + device.size <= dram.base + HOST_DRAM_SIZE);
		cb.get_mem_banks = tracking_mem_banks;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_GET_MEM_BANKS));
		test_helpers_rmm_start(false);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_GET_MEM_BANKS));
		test_helpers_expect_assert_fail(false);
		op.list = test_helpers_allocate_granules(1U);
		res = {};

		/* Set aside the fixture's fine backing for this host-funded transition. */
		CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(target,
				RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_NONE));
		CHECK_TRUE(tracking_region_test_set_tracking_find(target,
				RMI_MEM_CATEGORY_CONVENTIONAL, &idx, &op.tr));
		for (size_t i = 0U; i < ARRAY_SIZE(types); i++) {
			CHECK_TRUE(tracking_region_test_save_page(idx, types[i], &op.pages[i]));
			saved_pages++;
		}
		tracking_region_set_sro(target, RMI_MEM_CATEGORY_CONVENTIONAL,
					RMI_TRACKING_FINE, &res);
		expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
		CHECK_EQUAL(2UL, EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));
		op.handle = res.x[1];
	}

	TEST_TEARDOWN()
	{
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_GET_MEM_BANKS));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
		for (size_t i = 0U; i < saved_pages; i++) {
			CHECK_TRUE(tracking_region_test_restore_page(&op.pages[i]));
		}
	}
};

/*
 * TC1: Cancel after a pending self-describing donation resumes.
 *
 * Public APIs tested:
 *   smc_op_mem_donate(), smc_op_cancel(), smc_op_continue(), smc_op_mem_reclaim().
 *
 * Aim:
 *   Verify the change in cancellation eligibility across an EL3 continuation.
 *
 * Method:
 *   Pause EL3 delegation of the first donor. Attempt cancellation, resume with
 *   the original handle, then cancel while the second page is outstanding.
 *
 * Expected results:
 *   The pending donor stays unmapped and cancellation returns RMI_ERROR_INPUT.
 *   Continuation maps the donor and enables cancellation. Rollback returns the
 *   donor as UNDELEGATED and restores the original tracking state.
 */
TEST(tracking_cancel_tests, cancel_after_el3_delegation_resumes)
{
	union test_harness_cbs cb;

	pause_donor = target;
	cb.monitor_call = pause_gpi_delegation;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	res = donate(&op, target, RMI_OP_MEM_UNDELEGATED);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	smc_op_cancel(op.handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_FALSE(tracking_region_test_page_mapped(&op.pages[0], NULL));
	CHECK_TRUE(tracking_region_test_has_state(op.tr, trs_none, true));
	smc_op_continue(op.handle, 0UL, &res);
	CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
	expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
	CHECK_EQUAL(1UL, EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));
	expect_backing(&op.pages[0], target);
	cancel_and_reclaim(&op, target, RMI_OP_MEM_UNDELEGATED);
}

/*
 * TC2: Cancel after accepting an external delegated page.
 *
 * Public APIs tested:
 *   smc_granule_range_delegate(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify rollback restores the granule state of external metadata.
 *
 * Method:
 *   Delegate a page in another region, donate it, cancel and reclaim it.
 *
 * Expected results:
 *   Donation changes the page to INTERNAL. Reclaim returns its original PA
 *   as DELEGATED, restores the delegated granule and removes the mapping.
 */
TEST(tracking_cancel_tests, cancel_returns_external_page_delegated)
{
	uintptr_t donor = test_helpers_allocate_granules(1U);
	struct granule *g = tr_find_fine_granule(donor);

	CHECK_TRUE(donor < target);
	smc_granule_range_delegate(donor, donor + GRANULE_SIZE, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	res = donate(&op, donor, RMI_OP_MEM_DELEGATED);
	expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
	CHECK_EQUAL(GRANULE_STATE_INTERNAL, granule_unlocked_state(g));
	expect_backing(&op.pages[0], donor);
	cancel_and_reclaim(&op, donor, RMI_OP_MEM_DELEGATED);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(g));
	smc_granule_range_undelegate(donor, donor + GRANULE_SIZE, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC3: Reject cancellation after accepting the last tracking page.
 *
 * Public APIs tested:
 *   smc_op_mem_donate(), smc_op_cancel(), smc_op_continue().
 *
 * Aim:
 *   Verify a rejected cancellation preserves the completed donation.
 *
 * Method:
 *   Donate both requested pages, attempt cancellation and continue.
 *
 * Expected results:
 *   Cancellation returns RMI_ERROR_INPUT. Continuation installs fine tracking,
 *   retains both backing pages as INTERNAL and releases the operation.
 */
TEST(tracking_cancel_tests, reject_cancel_after_final_donation)
{
	res = donate(&op, target, RMI_OP_MEM_UNDELEGATED);
	expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
	res = donate(&op, target + GRANULE_SIZE, RMI_OP_MEM_UNDELEGATED);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	smc_op_cancel(op.handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(op.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(tracking_region_test_has_state(op.tr, trs_fine, false));
	for (size_t i = 0U; i < ARRAY_SIZE(op.pages); i++) {
		uintptr_t donor = target + i * GRANULE_SIZE;

		expect_backing(&op.pages[i], donor);
		CHECK_EQUAL(GRANULE_STATE_INTERNAL,
			    granule_unlocked_state(tr_find_fine_granule(donor)));
	}
	CHECK_TRUE(sro_ctx_is_idle());

	/* Return the self-describing donors before restoring the fixture backing. */
	tracking_region_set_sro(target, RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_NONE, &res);
	expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	op.handle = res.x[1];
	smc_op_mem_reclaim(op.handle, op.list, ARRAY_SIZE(op.pages), &res);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	smc_op_continue(op.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}
