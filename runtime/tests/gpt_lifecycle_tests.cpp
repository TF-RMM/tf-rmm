/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <arch_features.h>
#include <firme.h>
#include <glob_data.h>
#include <gpt.h>
#include <gpt_geometry.h>
#include <granule.h>
#include <host_harness_default.h>
#include <host_utils.h>
#include <platform_api.h>
#include <sizes.h>
#include <sro_context.h>
#include <status.h>
#include <test_helpers.h>
#include <tracking_region.h>

/* Non-secure entry point used by the host RMI wrappers. */
void handle_ns_smc(unsigned int fid, unsigned long x1, unsigned long x2,
		   unsigned long x3, unsigned long x4, unsigned long x5,
		   unsigned long x6, unsigned long x7, struct smc_result *res);
}

static const unsigned int table_pages = 32U;
static const unsigned long table_size = table_pages * GRANULE_SIZE;
static const unsigned long gm_features = FIRME_GM_FR0_GPI_SET_BIT | FIRME_GM_FR0_GPT_INFO_BIT |
	FIRME_GM_FR0_L1_GPT_CREATE_BIT | FIRME_GM_FR0_L1_GPT_DESTROY_BIT;
static unsigned long gm_fr0 = gm_features;
static unsigned long pgs = RMI_PGS_4KB;
static unsigned long l0gptsz = RMI_L0GPTSZ_30BITS;
static unsigned long pps = RMI_PPS_48BITS;
static bool gm_fr1_present = true;
static struct {
	unsigned long fid, x1, x2, status, out1, out2;
} el3, next_el3;

/* Queue firmware replies in order. A single DONATE can query a donor and start CREATE. */
static void expect_el3(unsigned long fid, unsigned long x1, unsigned long x2,
		       unsigned long status, unsigned long out1 = 0UL, unsigned long out2 = 0UL)
{
	auto *call = (el3.fid == 0UL) ? &el3 : &next_el3;

	UNSIGNED_LONGS_EQUAL(0UL, call->fid);
	*call = {fid, x1, x2, status, out1, out2};
}

/*
 * Advertise the fixture's GM features and check expected GPT calls. Exercise
 * W0 status decoding at all three feature-register reads during discovery.
 * Pass queued SERVICE_VERSION replies through with the full X0 value.
 * Return false to pass unrelated calls to the default host firmware.
 */
static bool monitor_call_gpt(unsigned long fid, struct smc_args *args, struct smc_result *res)
{
	const unsigned long upper_bits = 1UL << 32;
	const bool version_reply = (fid == SMC_FIRME_SERVICE_VERSION) &&
				   (el3.fid == fid) && (el3.x1 == args->v[0]);

	if ((fid == SMC_FIRME_SERVICE_FEATURES) && (args->v[0] == FIRME_BASE_SERVICE_ID)) {
		host_monitor_call_default(fid, args, res);
		res->x[0] |= upper_bits;
		return true;
	}
	if ((fid == SMC_FIRME_SERVICE_FEATURES) && (args->v[0] == FIRME_GM_SERVICE_ID)) {
		res->x[0] = FIRME_SUCCESS;
		if (args->v[1] == 0UL) {
			res->x[1] = gm_fr0;
		} else {
			CHECK_EQUAL(1UL, args->v[1]);
			res->x[0] = gm_fr1_present ? FIRME_SUCCESS : FIRME_NOT_SUPPORTED;
			res->x[1] = INPLACE(FIRME_GM_FR1_PPS, pps) |
				INPLACE(FIRME_GM_FR1_PGS, pgs) |
				INPLACE(FIRME_GM_FR1_L0GPTSZ, l0gptsz);
		}
		res->x[0] |= upper_bits;
		return true;
	}
	if ((fid != SMC_FIRME_GM_GPT_INFO) && (fid != SMC_FIRME_GM_L1_GPT_CREATE) &&
	    (fid != SMC_FIRME_GM_L1_GPT_DESTROY) && !version_reply) {
		return false;
	}
	UNSIGNED_LONGS_EQUAL(el3.fid, fid);
	UNSIGNED_LONGS_EQUAL(el3.x1, args->v[0]);
	UNSIGNED_LONGS_EQUAL(el3.x2, args->v[1]);
	res->x[0] = version_reply ? el3.status : (uint32_t)el3.status;
	res->x[1] = el3.out1;
	res->x[2] = el3.out2;
	el3 = next_el3;
	next_el3 = {};
	return true;
}

/* Send an architectural RMI call and return the registers observed by the Host. */
static struct smc_result rmi(unsigned int fid, unsigned long x1 = 0UL,
		unsigned long x2 = 0UL, unsigned long x3 = 0UL)
{
	struct smc_result res = {};

	handle_ns_smc(fid, x1, x2, x3, 0UL, 0UL, 0UL, 0UL, &res);
	return res;
}

/* Verify both the status and the memory and cancellation fields in X0. */
static void expect_request(unsigned long status, unsigned long mem, unsigned long cancel)
{
	UNSIGNED_LONGS_EQUAL(pack_return_code_incomplete(mem, cancel), status);
}

/* Set up a firmware query whose uniform prefix covers this one PAR. */
static void expect_par(unsigned long par, unsigned long state)
{
	expect_el3(SMC_FIRME_GM_GPT_INFO, par, par + SZ_1G, FIRME_SUCCESS, par + SZ_1G, state);
}

/* Check the published GPT address geometry independently of command availability. */
static void expect_feature_geometry(unsigned long expected_l0, unsigned long expected_pps)
{
	struct smc_result res = rmi(SMC_RMI_FEATURES, 1UL);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(expected_l0, EXTRACT(RMI_FEATURE_REGISTER_1_L0GPTSZ, res.x[1]));
	UNSIGNED_LONGS_EQUAL(expected_pps, EXTRACT(RMI_FEATURE_REGISTER_1_PPS, res.x[1]));
}

/* Check the exclusive end and state of a successful Host INFO query. */
static void expect_info(unsigned long base, unsigned long top,
			unsigned long prefix_top, unsigned long state)
{
	struct smc_result res = rmi(SMC_RMI_GPT_INFO, base, top);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, res.x[0]);
	UNSIGNED_LONGS_EQUAL(prefix_top, res.x[1]);
	UNSIGNED_LONGS_EQUAL(state, res.x[2]);
}

/* The host allocator can place the donor above a narrow compatibility PPS. */
static void expect_manifest_donor_info(unsigned long base, unsigned long top, unsigned long size)
{
	if (top > firme_gpt_pa_limit(firme_get_gpt_geometry())) {
		struct smc_result res = rmi(SMC_RMI_GPT_INFO, base, top);

		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
	} else {
		expect_info(base, top, base + size, RMI_GPT_PAR_PLAT);
	}
}

/* Check that both lifecycle commands reject base and leave the pool idle. */
static void expect_lifecycle_error(unsigned long base, unsigned long status)
{
	UNSIGNED_LONGS_EQUAL(status, rmi(SMC_RMI_GPT_L1_CREATE, base).x[0]);
	UNSIGNED_LONGS_EQUAL(status, rmi(SMC_RMI_GPT_L1_DESTROY, base).x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
}

/* Return the one eligible contiguous descriptor for a 1 GiB PAR and 4 KiB granules. */
static unsigned long descriptor(unsigned long pa)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, table_pages) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, pa >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);
}

TEST_GROUP(gpt_lifecycle_tests) {
	unsigned long backing, par, list;

	TEST_SETUP()
	{
		union test_harness_cbs cb;

		test_helpers_init();
		el3 = {};
		next_el3 = {};
		cb.monitor_call = monitor_call_gpt;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
		test_helpers_rmm_start(false);
		test_helpers_expect_assert_fail(false);
		test_helpers_allocate_reset();
		host_util_pas_enable(true);
		backing = test_helpers_allocate_granules_aligned(table_pages);
		list = test_helpers_allocate_granules(1U);
		par = round_down(backing, SZ_1G);
		*(unsigned long *)list = descriptor(backing);
	}

	TEST_TEARDOWN()
	{
		if ((l0gptsz != RMI_L0GPTSZ_30BITS) || (pgs != RMI_PGS_4KB) ||
		    (gm_fr0 != gm_features) || (pps != RMI_PPS_48BITS) || !gm_fr1_present) {
			l0gptsz = RMI_L0GPTSZ_30BITS;
			pgs = RMI_PGS_4KB;
			gm_fr0 = gm_features;
			pps = RMI_PPS_48BITS;
			gm_fr1_present = true;
			CHECK_TRUE(firme_init());
		}
		host_util_pas_enable(false);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
		UNSIGNED_LONGS_EQUAL(0UL, el3.fid);
		CHECK_TRUE(sro_ctx_is_idle());
	}
};

/* Start CREATE and check the exact donation contract the Host will satisfy. */
static unsigned long create(unsigned long target)
{
	expect_par(target, FIRME_GM_GPT_INFO_HOST_BLOCK);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_CREATE, target);

	expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
	UNSIGNED_LONGS_EQUAL(rmi_op_donate_req_encode(table_size, RMI_OP_MEM_CONTIG,
						     RMI_OP_MEM_UNDELEGATED), res.x[2]);
	return res.x[1];
}

/* A DONATE reaching EL3 requests CONTINUE and consumes the whole offer or zero pages. */
static struct smc_result donate(unsigned long handle, unsigned long list, unsigned long target,
				unsigned long backing, unsigned long status = FIRME_SUCCESS,
				unsigned int pages = table_pages)
{
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, backing, status);
	struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL);

	UNSIGNED_LONGS_EQUAL(0UL, el3.fid);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	if ((status == FIRME_SUCCESS) || (status == FIRME_INCOMPLETE)) {
		UNSIGNED_LONGS_EQUAL(pages, res.x[1]);
	} else {
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	}
	return res;
}

/* Check the terminal status returned by the next CONTINUE. */
static void finish(unsigned long handle, unsigned long expected = RMI_SUCCESS)
{
	UNSIGNED_LONGS_EQUAL(expected, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/* Check that a one-entry list receives the whole table on the first reclaim. */
static void reclaim(unsigned long handle, unsigned long list, unsigned long expected_desc)
{
	*(unsigned long *)list = 0UL;
	struct smc_result res = rmi(SMC_RMI_OP_MEM_RECLAIM, handle, list, 1UL);

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(1UL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(expected_desc, *(unsigned long *)list);
}

/*
 * TC1: Forward the firmware's uniform prefix and report invalid inputs.
 *
 * Public APIs tested:
 *   RMI_GPT_INFO.
 *
 * Aim:
 *   Check all four firmware states and input errors.
 *
 * Method:
 *   Query three PARs, return a two-PAR prefix in each state, then present
 *   a misaligned range, a top one PAR beyond the PA limit and an EL3 parameter error.
 *
 * Expected results:
 *   X1 and X2 exactly match each successful firmware response.
 *   Invalid queries return ERROR_INPUT with zero output registers.
 */
TEST(gpt_lifecycle_tests, info_forwards_the_observed_prefix)
{
	const unsigned long top = par + 3UL * SZ_1G;
	const unsigned long prefix = top - SZ_1G;
	const unsigned long states[] = {RMI_GPT_PAR_RESERVED, RMI_GPT_PAR_PLAT,
					RMI_GPT_PAR_HOST_NOT_CREATED, RMI_GPT_PAR_HOST_CREATED};

	for (unsigned long state : states) {
		expect_el3(SMC_FIRME_GM_GPT_INFO, par, top, FIRME_SUCCESS, prefix, state);
		expect_info(par, top, prefix, state);
	}
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_GPT_INFO, par + 1UL, top).x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_GPT_INFO, par, (1UL << 48) + SZ_1G).x[0]);
	expect_el3(SMC_FIRME_GM_GPT_INFO, par, top, FIRME_INVALID_PARAMETERS, ~0UL, ~0UL);
	struct smc_result res = rmi(SMC_RMI_GPT_INFO, par, top);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
}

/*
 * TC2: Create and destroy a table using the public SRO protocol.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_GPT_L1_DESTROY, RMI_OP_CONTINUE,
 *   RMI_OP_MEM_DONATE, RMI_OP_MEM_RECLAIM and RMI_OP_CANCEL.
 *
 * Aim:
 *   Verify firmware resume arguments and the lifetime of the target and returned backing.
 *
 * Method:
 *   Interrupt CREATE, inspect its fine descriptors and resume it. Pause DESTROY,
 *   offer disjoint backing for another PAR, then offer the held backing for a third. Have
 *   EL3 reject that overlap. Finish the conflicting CREATE and start a new
 *   one. Fault the reclaim copy, start CREATE on the DESTROY target, retry
 *   reclaim and re-offer the returned backing.
 *
 * Expected results:
 *   All 32 fine descriptors stay NS during CREATE, which resumes with zero backing.
 *   While DESTROY is paused, the disjoint donation consumes 32 pages.
 *   The conflicting donation consumes zero and
 *   requests CONTINUE, which returns BLOCKED and invalidates the handle.
 *   Reclaim returns the original backing on retry. The new CREATE accepts it.
 *   The same-target CREATE has a distinct handle and can be cancelled independently.
 */
TEST(gpt_lifecycle_tests, table_lifetime_includes_reclaim_and_final_continue)
{
	unsigned long target = par ^ SZ_1G;
	unsigned long handle = create(target);

	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(handle, list, target, backing, FIRME_INCOMPLETE);
	for (unsigned int i = 0U; i < table_pages; i++) {
		struct granule *g = tr_find_fine_granule(backing + i * GRANULE_SIZE);

		CHECK_TRUE(g != NULL);
		CHECK_EQUAL(GRANULE_STATE_NS, granule_unlocked_state(g));
	}
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, 0UL, FIRME_SUCCESS);
	finish(handle);

	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_INCOMPLETE, 0UL, ~0UL);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	handle = res.x[1];

	unsigned long distinct = test_helpers_allocate_granules_aligned(table_pages);
	const unsigned long distinct_par = round_down(distinct, SZ_1G);
	const unsigned long disjoint_target = par ^ (3UL * SZ_1G);
	const unsigned long disjoint = create(disjoint_target);

	*(unsigned long *)list = descriptor(distinct);
	if (distinct_par != disjoint_target) {
		expect_par(distinct_par, FIRME_GM_GPT_INFO_HOST_TABLE);
	}
	donate(disjoint, list, disjoint_target, distinct);
	finish(disjoint);

	const unsigned long other_target = par ^ (2UL * SZ_1G);
	unsigned long other = create(other_target);

	*(unsigned long *)list = descriptor(backing);
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	res = donate(other, list, other_target, backing, FIRME_OP_CONFLICT);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(RMI_BLOCKED, rmi(SMC_RMI_OP_CONTINUE, other).x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, other).x[0]);
	other = create(other_target);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, backing);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);

	CHECK_TRUE(host_util_pas_set(list, 1UL, true));
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_MEM_RECLAIM, handle, list, 1UL).x[0]);
	CHECK_TRUE(host_util_pas_set(list, 1UL, false));
	const unsigned long same_target = create(target);

	CHECK_TRUE(same_target != handle);

	*(unsigned long *)list = 0UL;
	res = rmi(SMC_RMI_OP_MEM_RECLAIM, handle, list, 1UL);
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(1UL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(descriptor(backing), *(unsigned long *)list);
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(other, list, other_target, backing);
	finish(handle);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	finish(other);
	expect_request(rmi(SMC_RMI_OP_CANCEL, same_target).x[0],
		       RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	finish(same_target);
}

/*
 * TC3: Report an EL3 rejection of CREATE on the final CONTINUE.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Identify the failing PAR and release the handle before retrying CREATE.
 *
 * Method:
 *   Start an external CREATE with an uncreated target and a created donor. Return
 *   NOT_FOUND from firmware and complete the handle.
 *   Repeat with ALREADY_EXISTS, then try a platform-managed donor for which
 *   firmware cannot allocate a table and returns NOT_FOUND. Also return DENIED,
 *   INVALID_PARAMETERS and NOT_SUPPORTED for a Host-managed donor. Finally,
 *   return NOT_FOUND when the backing lies in the target PAR itself.
 *
 * Expected results:
 *   DONATE consumes zero and requests CONTINUE. A second donation is rejected.
 *   NOT_FOUND identifies the donor, and DENIED and INVALID_PARAMETERS yield
 *   ERROR_INPUT. CONTINUE reports level-zero ERROR_GPT for the existing target
 *   and ERROR_NOT_SUPPORTED for NOT_SUPPORTED. For a self-describing
 *   table, NOT_FOUND reports level-zero ERROR_GPT for the target PAR. The handle expires.
 */
TEST(gpt_lifecycle_tests, report_target_and_donor_errors)
{
	const unsigned long target = par ^ SZ_1G;
	const struct {
		unsigned long donor_state;
		unsigned long status;
		unsigned long result;
	} failures[] = {
		{FIRME_GM_GPT_INFO_HOST_TABLE, FIRME_NOT_FOUND,
		 pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par)},
		{FIRME_GM_GPT_INFO_HOST_TABLE, FIRME_ALREADY_EXISTS,
		 pack_return_code_level_addr(RMI_ERROR_GPT, 0U, target)},
		{FIRME_GM_GPT_INFO_EL3_BLOCK, FIRME_NOT_FOUND,
		 pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par)},
		{FIRME_GM_GPT_INFO_HOST_TABLE, FIRME_DENIED, RMI_ERROR_INPUT},
		{FIRME_GM_GPT_INFO_HOST_TABLE, FIRME_INVALID_PARAMETERS, RMI_ERROR_INPUT},
		{FIRME_GM_GPT_INFO_HOST_TABLE, FIRME_NOT_SUPPORTED, RMI_ERROR_NOT_SUPPORTED},
	};

	for (const auto failure : failures) {
		unsigned long handle = create(target);

		expect_par(par, failure.donor_state);
		donate(handle, list, target, backing, failure.status);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT,
				     rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL).x[0]);
		finish(handle, failure.result);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	}

	const unsigned long handle = create(par);

	donate(handle, list, par, backing, FIRME_NOT_FOUND);
	finish(handle, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par));
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC4: Let EL3 validate the PAS of the donated backing.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Forward the offer to EL3 even when the last backing granule is outside the NS PAS.
 *
 * Method:
 *   Deny NS access to the last of 32 pages and have FIRME CREATE return DENIED.
 *
 * Expected results:
 *   EL3 receives the backing PA. DONATE consumes zero pages and requests CONTINUE.
 *   CONTINUE returns ERROR_INPUT and releases the handle.
 */
TEST(gpt_lifecycle_tests, reject_protected_page)
{
	unsigned long handle = create(par);
	unsigned long last = backing + table_size - GRANULE_SIZE;

	CHECK_TRUE(host_util_pas_set(last, 1UL, true));
	donate(handle, list, par, backing, FIRME_DENIED);
	CHECK_TRUE(host_util_pas_set(last, 1UL, false));
	finish(handle, RMI_ERROR_INPUT);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC5: Supply GPT backing before tracking activation.
 *
 * Public APIs tested:
 *   RMI_RMM_DEACTIVATE, RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE,
 *   RMI_OP_CONTINUE and RMI_RMM_ACTIVATE.
 *
 * Aim:
 *   Verify CREATE can complete in INIT using untracked conventional memory.
 *
 * Method:
 *   Deactivate the RMM, create a self-describing table and reactivate it.
 *
 * Expected results:
 *   The entire table is accepted, EL3 receives its PA and both
 *   the GPT operation and reactivation complete successfully.
 */
TEST(gpt_lifecycle_tests, create_before_tracking_activation)
{
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, rmi(SMC_RMI_RMM_DEACTIVATE).x[0]);
	unsigned long handle = create(par);

	donate(handle, list, par, backing);
	finish(handle);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, rmi(SMC_RMI_RMM_ACTIVATE).x[0]);
}

/* Split one aligned table across adjacent boot banks and leave a page hole in the next. */
static bool donation_boot_banks(unsigned long category, unsigned long *count,
				const struct plat_memory_bank **banks)
{
	static struct plat_memory_bank dram[3];
	unsigned long base = host_util_get_granule_base();
	unsigned long split = round_up(base + table_size, table_size) + (table_size / 2U);
	unsigned long hole = split + table_size;

	if (category != RMI_MEM_CATEGORY_CONVENTIONAL) {
		return false;
	}
	dram[0] = {base, split - base};
	dram[1] = {split, hole - split};
	dram[2] = {hole + GRANULE_SIZE, (base + HOST_DRAM_SIZE) - (hole + GRANULE_SIZE)};
	*banks = dram;
	*count = ARRAY_SIZE(dram);
	return true;
}

/* Boot a separate host test process with the split bank map and leave the RMM in INIT. */
TEST_GROUP(gpt_donation_boot_tests) {
	TEST_SETUP()
	{
		union test_harness_cbs cb;

		test_helpers_init();
		cb.get_mem_banks = donation_boot_banks;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_GET_MEM_BANKS));
		cb.monitor_call = monitor_call_gpt;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
		test_helpers_rmm_start_for_tracking_sro(false);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_GET_MEM_BANKS));
		host_util_pas_enable(true);
	}

	TEST_TEARDOWN()
	{
		host_util_pas_enable(false);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_MONITOR_CALL));
		UNSIGNED_LONGS_EQUAL(0UL, el3.fid);
		CHECK_TRUE(sro_ctx_is_idle());
	}
};

/*
 * TC1: Validate donation against the boot bank map in INIT.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 * Aim:
 *   Accept adjacent conventional banks and reject an interior hole before activation.
 * Method:
 *   Offer a 32-page table with a hole at page 16. Retry on the same handle with
 *   a table whose two 16-page halves lie in adjacent conventional banks.
 * Expected results:
 *   The first DONATE returns ERROR_INPUT with zero pages consumed. The second
 *   passes the backing PA to EL3, consumes 32 pages and completes on CONTINUE.
 */
TEST(gpt_donation_boot_tests, validate_full_donation_in_init)
{
	unsigned long backing = round_up(host_util_get_granule_base() + table_size, table_size);
	unsigned long par = round_down(backing, SZ_1G);
	unsigned long list = test_helpers_allocate_granules(1U);
	unsigned long handle = create(par);

	CHECK_EQUAL(RMM_STATE_INIT, glob_data_get_rmm_state());
	*(unsigned long *)list = descriptor(backing + table_size);
	struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	*(unsigned long *)list = descriptor(backing);
	donate(handle, list, par, backing);
	finish(handle);
}

/*
 * TC6: Distinguish an absent L1 table from a table EL3 cannot remove.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_DESTROY and sro_ctx_is_idle().
 *
 * Aim:
 *   Report the walk level and allow the Host to restart a rejected DESTROY.
 *
 * Method:
 *   First query a Host-managed block. On the same PAR, have EL3 report a
 *   table and return BUSY, NO_MEMORY, OP_CONFLICT and DENIED on successive starts.
 *
 * Expected results:
 *   The block fails at level zero. BUSY returns RMI_BUSY. NO_MEMORY and OP_CONFLICT
 *   return RMI_BLOCKED. All three clear X1 and X2 and leave the pool idle.
 *   DENIED reports the PA at level one.
 */
TEST(gpt_lifecycle_tests, destroy_reports_the_failing_level)
{
	const struct {
		unsigned long status, expected;
	} retry[] = {
		{FIRME_BUSY, RMI_BUSY},
		{FIRME_NO_MEMORY, RMI_BLOCKED},
		{FIRME_OP_CONFLICT, RMI_BLOCKED}
	};

	expect_par(par, FIRME_GM_GPT_INFO_HOST_BLOCK);
	UNSIGNED_LONGS_EQUAL(pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par),
			    rmi(SMC_RMI_GPT_L1_DESTROY, par).x[0]);
	for (size_t i = 0U; i < ARRAY_SIZE(retry); i++) {
		expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
		expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, retry[i].status);
		struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, par);

		UNSIGNED_LONGS_EQUAL(retry[i].expected, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
		CHECK_TRUE(sro_ctx_is_idle());
	}
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_DENIED);
	UNSIGNED_LONGS_EQUAL(pack_return_code_level_addr(RMI_ERROR_GPT, 1U, par),
			     rmi(SMC_RMI_GPT_L1_DESTROY, par).x[0]);
}

/*
 * TC7: Request the correct L1 table for every PAR size with a 4 KiB PGS.
 *
 * Public APIs tested:
 *   FIRME discovery, RMI_FEATURES, RMI_GPT_L1_CREATE, RMI_OP_CANCEL and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Match the reported L0GPTSZ to the size and encoding of a CREATE donation.
 *
 * Method:
 *   Advertise each L0GPTSZ encoding, read feature register one, start CREATE
 *   on an aligned PAR and cancel before donating.
 *
 * Expected results:
 *   1, 16, 64 and 512 GiB PARs request 32 pages, one L2 block, four L2
 *   blocks and 32 L2 blocks respectively. Each request is contiguous and
 *   cancellable, and feature register one reports the advertised L0GPTSZ.
 */
TEST(gpt_lifecycle_tests, table_size_for_each_par_with_4k_pgs)
{
	const struct {
		unsigned long l0, par_size, block, count;
	} cases[] = {
		{RMI_L0GPTSZ_30BITS, SZ_1G, RMI_PAGE_L3, 32UL},
		{RMI_L0GPTSZ_34BITS, 16UL * SZ_1G, RMI_BLOCK_L2, 1UL},
		{RMI_L0GPTSZ_36BITS, 64UL * SZ_1G, RMI_BLOCK_L2, 4UL},
		{RMI_L0GPTSZ_39BITS, 512UL * SZ_1G, RMI_BLOCK_L2, 32UL}
	};

	for (const auto c : cases) {
		unsigned long target = round_down(par, c.par_size);

		l0gptsz = c.l0;
		CHECK_TRUE(firme_init());
		expect_feature_geometry(c.l0, RMI_PPS_48BITS);
		expect_el3(SMC_FIRME_GM_GPT_INFO, target, target + c.par_size, FIRME_SUCCESS,
			   target + c.par_size, FIRME_GM_GPT_INFO_HOST_BLOCK);
		struct smc_result res = rmi(SMC_RMI_GPT_L1_CREATE, target);

		expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
		UNSIGNED_LONGS_EQUAL(c.block, EXTRACT(RMI_OP_DONATE_BLK_SIZE, res.x[2]));
		UNSIGNED_LONGS_EQUAL(c.count, EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));
		UNSIGNED_LONGS_EQUAL(RMI_OP_MEM_CONTIG,
				     EXTRACT(RMI_OP_DONATE_MEM_CONTIG, res.x[2]));
		unsigned long handle = res.x[1];

		expect_request(rmi(SMC_RMI_OP_CANCEL, handle).x[0],
			       RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
		finish(handle);
	}
}

/*
 * TC8: Backfill an external donor and retry the original CREATE (DEN0137 A2.3.9.3).
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Exercise the four Host-allocated target/donor outcomes in one Host flow.
 *
 * Method:
 *   Allocate two distinct table-sized ranges in one donor PAR. Offer the second
 *   to an uncreated external target while the donor has no table. Use the first
 *   range to create the donor's self-describing table. Issue a fresh CREATE
 *   for the original target, finish it, then request the target again.
 *
 * Expected results:
 *   The first donation consumes zero granules. CONTINUE returns level-zero
 *   ERROR_GPT identifying the donor and releases the SRO. EL3 receives the
 *   donor and its self-backing, then the external target and the original
 *   backing. Both CREATEs succeed. The duplicate CREATE returns level-zero
 *   ERROR_GPT identifying the target.
 */
TEST(gpt_lifecycle_tests, backfill_donor_then_retry_original_create)
{
	/* Pair alignment keeps both 128 KiB tables in one 1 GiB PAR even at a PAR boundary. */
	unsigned long self_backing = test_helpers_allocate_granules_aligned(2U * table_pages);
	const unsigned long external_backing = self_backing + table_size;
	const unsigned long donor = round_down(self_backing, SZ_1G);
	const unsigned long target = donor ^ SZ_1G;
	unsigned long original = create(target);

	*(unsigned long *)list = descriptor(external_backing);
	expect_par(donor, FIRME_GM_GPT_INFO_HOST_BLOCK);
	struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, original, list, 1UL);

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	finish(original, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, donor));
	CHECK_TRUE(sro_ctx_is_idle());

	unsigned long backfill = create(donor);

	*(unsigned long *)list = descriptor(self_backing);
	donate(backfill, list, donor, self_backing);
	finish(backfill);

	original = create(target);
	*(unsigned long *)list = descriptor(external_backing);
	expect_par(donor, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(original, list, target, external_backing);
	finish(original);

	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	res = rmi(SMC_RMI_GPT_L1_CREATE, target);
	UNSIGNED_LONGS_EQUAL(pack_return_code_level_addr(RMI_ERROR_GPT, 0U, target), res.x[0]);
}

/*
 * TC9: Distinguish platform-managed targets from platform-managed external donors.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Enforce platform ownership of the target while allowing EL3 to manage
 *   the donor's table.
 *
 * Method:
 *   Try a platform-managed PAR as the target with an L0 block and with an L0
 *   table descriptor. In each state, use separate backing in that PAR for a
 *   Host-managed external target and have EL3 accept the CREATE.
 *
 * Expected results:
 *   Both platform-target requests return ERROR_GLOBAL before donation. Both
 *   external creates consume the full donation and pass the requested target
 *   and backing to EL3. Both operations finish with SUCCESS.
 */
TEST(gpt_lifecycle_tests, platform_managed_target_and_external_donor)
{
	unsigned long pair = test_helpers_allocate_granules_aligned(2U * table_pages);
	const unsigned long donor = round_down(pair, SZ_1G);
	const unsigned long states[] = {FIRME_GM_GPT_INFO_EL3_BLOCK, FIRME_GM_GPT_INFO_EL3_TABLE};

	for (unsigned int i = 0U; i < ARRAY_SIZE(states); i++) {
		const unsigned long target = donor ^ ((i + 1UL) * SZ_1G);
		const unsigned long table = pair + i * table_size;

		expect_par(donor, states[i]);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_GLOBAL, rmi(SMC_RMI_GPT_L1_CREATE, donor).x[0]);
		unsigned long handle = create(target);

		*(unsigned long *)list = descriptor(table);
		expect_par(donor, states[i]);
		donate(handle, list, target, table);
		finish(handle);
	}
}

/*
 * TC10: Create a table for the last PAR in the protected address space.
 *
 * Public APIs tested:
 *   RMI_GPT_INFO, RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Verify that the Host can query and create the last PAR.
 *
 * Method:
 *   With a 48-bit address space and 1 GiB PARs, query the last PAR with an
 *   exclusive top of 2^48. Start CREATE at its base, donate external backing
 *   from a created donor PAR and complete the operation.
 *
 * Expected results:
 *   INFO returns HOST_NOT_CREATED and a top of 2^48. CREATE queries EL3 up to
 *   2^48, accepts the donation and installs the table at the requested PAR.
 */
TEST(gpt_lifecycle_tests, create_in_last_par)
{
	const unsigned long limit = 1UL << 48;
	const unsigned long target = limit - SZ_1G;

	expect_par(target, FIRME_GM_GPT_INFO_HOST_BLOCK);
	expect_info(target, limit, limit, RMI_GPT_PAR_HOST_NOT_CREATED);

	unsigned long handle = create(target);

	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(handle, list, target, backing);
	finish(handle);
}

/*
 * TC11: Reject invalid targets and release the SRO on preflight failure.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE and RMI_GPT_L1_DESTROY.
 *
 * Aim:
 *   Check the address bounds and release the context if GPT_INFO rejects the request.
 *
 * Method:
 *   Pass an unaligned PA and the exclusive 48-bit limit to each command. At
 *   a valid PA return NOT_SUPPORTED from GPT_INFO, then report an EL3 table.
 *
 * Expected results:
 *   Invalid PAs return ERROR_INPUT without an EL3 call. At the valid PA both
 *   commands return ERROR_NOT_SUPPORTED, then ERROR_GLOBAL. The pool is idle.
 */
TEST(gpt_lifecycle_tests, invalid_target_leaves_pool_idle)
{
	const unsigned int commands[] = {SMC_RMI_GPT_L1_CREATE, SMC_RMI_GPT_L1_DESTROY};

	for (unsigned int command : commands) {
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(command, par + GRANULE_SIZE).x[0]);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(command, 1UL << 48).x[0]);
		expect_el3(SMC_FIRME_GM_GPT_INFO, par, par + SZ_1G, FIRME_NOT_SUPPORTED);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_NOT_SUPPORTED, rmi(command, par).x[0]);
		expect_par(par, FIRME_GM_GPT_INFO_EL3_TABLE);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_GLOBAL, rmi(command, par).x[0]);
		CHECK_TRUE(sro_ctx_is_idle());
	}
}

/*
 * TC12: Use compatibility geometry when EL3's PGS differs from the RMI granule.
 *
 * Public APIs tested:
 *   firme_init(), RMI_FEATURES, RMI_GPT_INFO, RMI_GPT_L1_CREATE and RMI_GPT_L1_DESTROY.
 *
 * Aim:
 *   Check that INFO and lifecycle commands use the same geometry source.
 *
 * Method:
 *   Advertise all lifecycle ABIs and a 16 KiB, 64 KiB or reserved PGS.
 *   Query two compatibility PARs starting with the donor's PAR, then try
 *   CREATE and DESTROY at PAs zero and one.
 *
 * Expected results:
 *   FEATURES reports the configured L0GPTSZ and PPS. INFO returns one PLAT
 *   PAR from the manifest, or ERROR_INPUT if the donor range exceeds PPS.
 *   CREATE and DESTROY return ERROR_GLOBAL at PA zero
 *   if a PAR fits, otherwise ERROR_INPUT. PA one always yields ERROR_INPUT.
 */
TEST(gpt_lifecycle_tests, incompatible_pgs_uses_compat_geometry)
{
	const struct firme_gpt_geometry compat = FIRME_GPT_COMPAT_GEOMETRY;
	const unsigned long encodings[] = {RMI_PGS_16KB, RMI_PGS_64KB, 3UL};
	const unsigned long size = firme_gpt_par_size(&compat);
	const unsigned long base = round_down(backing, size);
	const unsigned long status = size <= firme_gpt_pa_limit(&compat) ?
		RMI_ERROR_GLOBAL : RMI_ERROR_INPUT;

	l0gptsz = RMI_L0GPTSZ_36BITS;
	pps = RMI_PPS_52BITS;
	for (unsigned long encoding : encodings) {
		pgs = encoding;
		CHECK_TRUE(firme_init());
		CHECK_FALSE(firme_get_gpt_geometry()->from_el3);
		expect_feature_geometry(RMM_EL3_COMPAT_L0GPTSZ, RMM_EL3_COMPAT_PPS);
		expect_manifest_donor_info(base, base + 2UL * size, size);
		expect_lifecycle_error(0UL, status);
		expect_lifecycle_error(1UL, RMI_ERROR_INPUT);
	}
}

/*
 * TC13: Retry a rejected donation on the same CREATE handle.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Enforce the original list length and the contiguous table descriptor.
 *
 * Method:
 *   Put the descriptor in the last list slot. Advertise zero and two entries,
 *   then offer one descriptor with reserved bits, wrong state, wrong count,
 *   a misaligned base, a zero base or a base at the PA limit. Retry correctly.
 *
 * Expected results:
 *   Every rejected call returns ERROR_INPUT and zero consumed pages. The
 *   original handle subsequently accepts 32 pages and completes CREATE.
 */
TEST(gpt_lifecycle_tests, invalid_donations_preserve_the_request)
{
	const unsigned long handle = create(par);
	const unsigned long slot = list + GRANULE_SIZE - sizeof(unsigned long);
	const unsigned long good = descriptor(backing);
	const unsigned long bad[] = {
		good | (1UL << 52),
		(good & ~MASK(RMI_ADDR_RDESC_4K_ST)) |
			INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_DELEGATED),
		(good & ~MASK(RMI_ADDR_RDESC_4K_CNT)) | INPLACE(RMI_ADDR_RDESC_4K_CNT, 16U),
		descriptor(backing + GRANULE_SIZE), descriptor(0UL), descriptor(1UL << 48)
	};
	const unsigned long counts[] = {0UL, 2UL};

	*(unsigned long *)slot = good;
	for (unsigned long count : counts) {
		struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, handle, slot, count);

		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	}
	for (unsigned long desc : bad) {
		*(unsigned long *)slot = desc;
		struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, handle, slot, 1UL);

		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	}
	*(unsigned long *)slot = good;
	donate(handle, slot, par, backing);
	finish(handle);
}

/*
 * TC14: Restart CREATE with different backing after EL3 rejects the first offer.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Check that a rejected start leaves both ranges NS and releases the handle.
 *
 * Method:
 *   Offer two adjacent 128 KiB tables on successive CREATEs for the same PAR.
 *   Have EL3 reject the first with DENIED. Return BUSY for the second table,
 *   then retry the same donation on the same handle with OP_CONFLICT.
 *
 * Expected results:
 *   DENIED yields ERROR_INPUT on CONTINUE. The busy DONATE returns RMI_BUSY
 *   with zero consumed. The conflict consumes zero and yields BLOCKED on
 *   CONTINUE. Both tables stay NS and the handle expires.
 */
TEST(gpt_lifecycle_tests, restart_create_after_rejected_donation)
{
	unsigned long first = test_helpers_allocate_granules_aligned(2U * table_pages);
	const unsigned long second = first + table_size;
	const unsigned long target = round_down(first, SZ_1G);
	unsigned long handle = create(target);

	*(unsigned long *)list = descriptor(first);
	donate(handle, list, target, first, FIRME_DENIED);
	finish(handle, RMI_ERROR_INPUT);
	for (unsigned int i = 0U; i < table_pages; i++) {
		struct granule *g = tr_find_fine_granule(first + i * GRANULE_SIZE);

		CHECK_TRUE(g != NULL);
		CHECK_EQUAL(GRANULE_STATE_NS, granule_unlocked_state(g));
	}
	*(unsigned long *)list = descriptor(second);
	handle = create(target);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, second, FIRME_BUSY);
	struct smc_result res = rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL);

	UNSIGNED_LONGS_EQUAL(RMI_BUSY, res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	donate(handle, list, target, second, FIRME_OP_CONFLICT);
	finish(handle, RMI_BLOCKED);
	for (unsigned int i = 0U; i < table_pages; i++) {
		struct granule *g = tr_find_fine_granule(second + i * GRANULE_SIZE);

		CHECK_TRUE(g != NULL);
		CHECK_EQUAL(GRANULE_STATE_NS, granule_unlocked_state(g));
	}
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC15: Preserve the CREATE start or resume arguments across firmware retries.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE, RMI_OP_CONTINUE, RMI_OP_CANCEL
 *   and RMI_OP_MEM_RECLAIM.
 *
 * Aim:
 *   Retain the table across BUSY and handle firmware rollback after an interruption.
 *
 * Method:
 *   Return NO_MEMORY on start, finish the handle and restart CREATE. Interrupt it, try CANCEL,
 *   return INCOMPLETE again on resume, then BUSY and DENIED.
 *   Reclaim the original donation.
 *
 * Expected results:
 *   NO_MEMORY consumes zero and CONTINUE returns BLOCKED. The fresh CREATE
 *   accepts 32 pages. Resume retries pass zero. A second interruption
 *   requests CONTINUE with zero additional pages consumed. BUSY returns
 *   RMI_BUSY on the same handle. CANCEL returns
 *   ERROR_INPUT. Reclaim returns all 32 pages before the final ERROR_INPUT.
 */
TEST(gpt_lifecycle_tests, retry_create_and_reclaim_after_resumed_denial)
{
	unsigned long handle = create(par);

	donate(handle, list, par, backing, FIRME_NO_MEMORY);
	finish(handle, RMI_BLOCKED);
	handle = create(par);
	donate(handle, list, par, backing, FIRME_INCOMPLETE);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CANCEL, handle).x[0]);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, par, 0UL, FIRME_INCOMPLETE);
	struct smc_result res = rmi(SMC_RMI_OP_CONTINUE, handle);

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, par, 0UL, FIRME_BUSY);
	UNSIGNED_LONGS_EQUAL(RMI_BUSY, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, par, 0UL, FIRME_DENIED);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	reclaim(handle, list, descriptor(backing));
	CHECK_FALSE(sro_ctx_is_idle());
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC16: Release the DESTROY context on a terminal firmware rejection.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_DESTROY and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Distinguish a vanished table from a rejected or unsupported request.
 *
 * Method:
 *   Inject each error at DESTROY start and again on CONTINUE after an interrupted
 *   start. Supply junk for the backing PA and try to continue the expired handle.
 *
 * Expected results:
 *   NOT_FOUND and DENIED report GPT errors at levels zero and one. CONFLICT and
 *   NO_MEMORY report BLOCKED at start and on resume. Every terminal
 *   result releases the context, returns no backing, and leaves the pool idle.
 */
TEST(gpt_lifecycle_tests, destroy_terminal_errors_release_context)
{
	const struct {
		unsigned long status, result;
	} failures[] = {
		{FIRME_NOT_FOUND, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par)},
		{FIRME_DENIED, pack_return_code_level_addr(RMI_ERROR_GPT, 1U, par)},
		{FIRME_INVALID_PARAMETERS, RMI_ERROR_INPUT},
		{FIRME_NOT_SUPPORTED, RMI_ERROR_NOT_SUPPORTED},
		{FIRME_OP_CONFLICT, RMI_BLOCKED},
		{FIRME_NO_MEMORY, RMI_BLOCKED}
	};

	for (unsigned int i = 0U; i < ARRAY_SIZE(failures); i++) {
		expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
		expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, failures[i].status, 0UL, ~0UL);
		struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, par);

		UNSIGNED_LONGS_EQUAL(failures[i].result, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
		CHECK_TRUE(sro_ctx_is_idle());

		expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
		expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_INCOMPLETE);
		res = rmi(SMC_RMI_GPT_L1_DESTROY, par);
		expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
		const unsigned long handle = res.x[1];

		expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, failures[i].status, 0UL, ~0UL);
		res = rmi(SMC_RMI_OP_CONTINUE, handle);
		UNSIGNED_LONGS_EQUAL(failures[i].result, res.x[0]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
		UNSIGNED_LONGS_EQUAL(0UL, res.x[2]);
		CHECK_TRUE(sro_ctx_is_idle());
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	}
}

/*
 * TC17: Resume DESTROY in INIT and reclaim a large L1 table.
 *
 * Public APIs tested:
 *   RMI_RMM_DEACTIVATE, RMI_GPT_L1_DESTROY, RMI_OP_CONTINUE, RMI_OP_CANCEL,
 *   RMI_OP_MEM_RECLAIM and RMI_RMM_ACTIVATE.
 *
 * Aim:
 *   Keep the operation live after an interrupted DESTROY until EL3 returns its PA.
 *
 * Method:
 *   In INIT, advertise a 512 GiB PAR with a Host table. Interrupt DESTROY,
 *   then return BUSY on resume before succeeding with a
 *   64 MiB-aligned PA. Probe reclaim with zero capacity, then with one slot.
 *
 * Expected results:
 *   DESTROY returns a handle. A busy resume yields RMI_BUSY on that handle. Cancellation
 *   fails. Only the one-slot reclaim writes the descriptor for 32 L2 blocks.
 *   Final CONTINUE and reactivation succeed.
 */
TEST(gpt_lifecycle_tests, destroy_in_init_retries_and_reclaims_large_table)
{
	const unsigned long par_size = 1UL << 39;
	const unsigned long target = round_down(par, par_size);
	const unsigned long table = 64UL * SZ_1M;
	const unsigned long desc = INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_BLOCK_L2) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, 32U) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, table >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, rmi(SMC_RMI_RMM_DEACTIVATE).x[0]);
	l0gptsz = RMI_L0GPTSZ_39BITS;
	CHECK_TRUE(firme_init());
	expect_el3(SMC_FIRME_GM_GPT_INFO, target, target + par_size, FIRME_SUCCESS,
		   target + par_size, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_INCOMPLETE);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);
	const unsigned long handle = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_BUSY);
	UNSIGNED_LONGS_EQUAL(RMI_BUSY, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CANCEL, handle).x[0]);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, table);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	res = rmi(SMC_RMI_OP_MEM_RECLAIM, handle, list, 0UL);
	expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	UNSIGNED_LONGS_EQUAL(descriptor(backing), *(unsigned long *)list);
	reclaim(handle, list, desc);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, rmi(SMC_RMI_RMM_ACTIVATE).x[0]);
}

/*
 * TC18: Accept an equal-sized contiguous donation under coarse tracking.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Check the unit of donated_count for a large table and allow its tracking
 *   representation to change while FIRME CREATE is interrupted.
 *
 * Method:
 *   Advertise a 16 GiB PAR and set its aligned 2 MiB donor region to COARSE.
 *   Offer the requested L2 block, have EL3 return BUSY, then offer the same
 *   memory as 512 contiguous L3 pages. Interrupt CREATE during the second DONATE,
 *   switch the region to FINE and resume firmware with a zero backing PA.
 *
 * Expected results:
 *   The first DONATE returns BUSY and consumes zero. The retry reports 512 granules.
 *   The tracking change and the final CREATE succeed.
 */
TEST(gpt_lifecycle_tests, create_from_coarse_region_with_equal_sized_donation)
{
	const unsigned int pages = SZ_2M / GRANULE_SIZE;
	unsigned long table = test_helpers_allocate_granules_aligned(pages);
	const unsigned long par_size = 1UL << 34;
	const unsigned long target = round_down(table, par_size);

	UNSIGNED_LONGS_EQUAL(SZ_2M, tracking_region_get_size());
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(table,
			     RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_COARSE));
	l0gptsz = RMI_L0GPTSZ_34BITS;
	CHECK_TRUE(firme_init());
	expect_el3(SMC_FIRME_GM_GPT_INFO, target, target + par_size, FIRME_SUCCESS,
		   target + par_size, FIRME_GM_GPT_INFO_HOST_BLOCK);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_CREATE, target);
	const unsigned long handle = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
	UNSIGNED_LONGS_EQUAL(RMI_BLOCK_L2, EXTRACT(RMI_OP_DONATE_BLK_SIZE, res.x[2]));
	UNSIGNED_LONGS_EQUAL(1UL, EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));
	UNSIGNED_LONGS_EQUAL(RMI_OP_MEM_CONTIG, EXTRACT(RMI_OP_DONATE_MEM_CONTIG, res.x[2]));
	*(unsigned long *)list = INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_BLOCK_L2) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, 1UL) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, table >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, table, FIRME_BUSY);
	res = rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL);
	UNSIGNED_LONGS_EQUAL(RMI_BUSY, res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	*(unsigned long *)list = INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
		INPLACE(RMI_ADDR_RDESC_4K_CNT, pages) |
		INPLACE(RMI_ADDR_RDESC_4K_ADDR, table >> GRANULE_SHIFT) |
		INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_UNDELEGATED);
	donate(handle, list, target, table, FIRME_INCOMPLETE, pages);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(table,
			     RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_FINE));
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, 0UL, FIRME_SUCCESS);
	finish(handle);
}

static struct {
	unsigned long create_handle, destroy_target, list, backing;
} peer;

/* Retry the initiating DESTROY on PE 1 and check the failed level-zero walk. */
static void retry_peer_destroy(void)
{
	expect_par(peer.destroy_target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, peer.destroy_target, 0UL, FIRME_NOT_FOUND);
	UNSIGNED_LONGS_EQUAL(pack_return_code_level_addr(RMI_ERROR_GPT, 0U, peer.destroy_target),
			     rmi(SMC_RMI_GPT_L1_DESTROY, peer.destroy_target).x[0]);
}

/* Have EL3 reject a competing CREATE on PE 1 while PE 0 resumes DESTROY. */
static bool contend_during_destroy(unsigned long fid, struct smc_args *args, struct smc_result *res)
{
	union test_harness_cbs cb;
	const unsigned long target = args->v[0];

	if (fid != SMC_FIRME_GM_L1_GPT_DESTROY) {
		return monitor_call_gpt(fid, args, res);
	}
	monitor_call_gpt(fid, args, res);
	cb.monitor_call = monitor_call_gpt;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	host_util_set_cpuid(1U);
	const unsigned long same = create(target);

	expect_par(round_down(peer.backing, SZ_1G), FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(same, peer.list, target, peer.backing, FIRME_OP_CONFLICT);
	finish(same, RMI_BLOCKED);
	donate(peer.create_handle, peer.list, round_down(peer.backing, SZ_1G), peer.backing);
	retry_peer_destroy();

	host_util_set_cpuid(0U);
	return true;
}

/*
 * TC19: Run independent DESTROY calls on two PEs.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_GPT_L1_DESTROY, RMI_OP_CONTINUE and RMI_OP_MEM_DONATE.
 *
 * Aim:
 *   Let EL3 arbitrate requests for the same target while PE 0 is in EL3.
 *
 * Method:
 *   Interrupt the initial DESTROY on PE 0. On PE 1 start CREATE and a DESTROY
 *   that EL3 reports as BUSY. During PE 0's firmware resume, run PE 1's same-target CREATE,
 *   reject its donation with OP_CONFLICT, accept a disjoint 32-page table and
 *   retry DESTROY on the original target. Return backing to PE 0 for reclaim.
 *
 * Expected results:
 *   The disjoint donation consumes 32 pages. The same-target donation consumes
 *   zero pages and its final CONTINUE returns BLOCKED.
 *   PE 1's DESTROY reaches EL3 and reports level-zero ERROR_GPT.
 *   PE 0 reclaims the distinct table and completes its DESTROY.
 */
TEST(gpt_lifecycle_tests, parallel_destroys_across_pes)
{
	const unsigned long target = par ^ SZ_1G;
	const unsigned long returned = test_helpers_allocate_granules_aligned(table_pages);
	union test_harness_cbs cb;

	test_helpers_rmm_start(TEST_HELPERS_SECONDARIES);
	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_INCOMPLETE, 0UL, ~0UL);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);
	const unsigned long handle = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	host_util_set_cpuid(1U);
	peer.create_handle = create(par);
	peer.list = list;
	peer.backing = backing;
	peer.destroy_target = target;
	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_BUSY);
	res = rmi(SMC_RMI_GPT_L1_DESTROY, target);
	UNSIGNED_LONGS_EQUAL(RMI_BUSY, res.x[0]);
	host_util_set_cpuid(0U);
	cb.monitor_call = contend_during_destroy;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, returned);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	host_util_set_cpuid(1U);
	finish(peer.create_handle);
	host_util_set_cpuid(0U);
	reclaim(handle, list, descriptor(returned));
	finish(handle);
}

/*
 * TC20: Report the saved DESTROY backing if the Host reuses it before reclaim.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_DESTROY, RMI_GPT_L1_CREATE, RMI_OP_CONTINUE,
 *   RMI_OP_MEM_DONATE and RMI_OP_MEM_RECLAIM.
 *
 * Aim:
 *   Verify that reclaim reports the PA returned by EL3 even after a new donation.
 *
 * Method:
 *   Start CREATE for a different target. Have EL3 complete DESTROY on its first
 *   call. Try CONTINUE, let EL3 accept the returned PA for CREATE, then reclaim
 *   with NS access to all 32 backing pages disabled.
 *
 * Expected results:
 *   DESTROY requests RECLAIM immediately. Premature CONTINUE returns ERROR_INPUT.
 *   The donation consumes all 32 pages. Reclaim returns the original descriptor.
 *   Both operations finish successfully.
 */
TEST(gpt_lifecycle_tests, reclaim_reports_backing_reused_by_host)
{
	const unsigned long target = par ^ SZ_1G;
	const unsigned long create_target = par ^ (2UL * SZ_1G);
	const unsigned long create_handle = create(create_target);

	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, backing);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);
	const unsigned long destroy_handle = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, destroy_handle).x[0]);
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(create_handle, list, create_target, backing);
	CHECK_TRUE(host_util_pas_set(backing, table_pages, true));
	reclaim(destroy_handle, list, descriptor(backing));
	CHECK_TRUE(host_util_pas_set(backing, table_pages, false));
	finish(create_handle);
	finish(destroy_handle);
}

static struct {
	unsigned long handle, list;
} pending_destroy;

/* Complete PE 1's DESTROY as PE 0 reads the Host's donation descriptor. */
static void *destroy_on_donation_list(unsigned int slot, unsigned long addr)
{
	if (addr == pending_destroy.list) {
		host_util_set_cpuid(1U);
		struct smc_result res = rmi(SMC_RMI_OP_CONTINUE, pending_destroy.handle);

		host_util_set_cpuid(0U);
		expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	}
	return host_util_slot_map(slot, addr);
}

/*
 * TC21: Complete DESTROY during validation of a donation for another target.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_GPT_L1_DESTROY, RMI_OP_MEM_DONATE, RMI_OP_CONTINUE
 *   and RMI_OP_MEM_RECLAIM.
 *
 * Aim:
 *   Check EL3's rejection of a donation while a DESTROY descriptor awaits reclaim.
 *
 * Method:
 *   Interrupt DESTROY on PE 1 and offer 32 pages on PE 0. During the list read, let PE 1 finish
 *   DESTROY with the offered PA. Have EL3 deny CREATE, finish it and reclaim on PE 1.
 *
 * Expected results:
 *   FIRME CREATE returns DENIED. DONATE consumes zero and CONTINUE returns ERROR_INPUT.
 *   All 32 pages are NS on return from DONATE.
 *   DESTROY returns the original descriptor and completes successfully.
 */
TEST(gpt_lifecycle_tests, destroy_completes_during_donor_validation)
{
	const unsigned long target = par ^ SZ_1G;
	union test_harness_cbs cb;

	test_helpers_rmm_start(TEST_HELPERS_SECONDARIES);
	host_util_set_cpuid(1U);
	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_INCOMPLETE);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	pending_destroy.handle = res.x[1];
	pending_destroy.list = list;
	host_util_set_cpuid(0U);
	const unsigned long handle = create(par);

	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, backing);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, par, backing, FIRME_DENIED);
	cb.buffer_map = destroy_on_donation_list;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
	res = rmi(SMC_RMI_OP_MEM_DONATE, handle, list, 1UL);
	CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	UNSIGNED_LONGS_EQUAL(0UL, res.x[1]);
	for (unsigned int i = 0U; i < table_pages; i++) {
		struct granule *g = tr_find_fine_granule(backing + i * GRANULE_SIZE);

		CHECK_TRUE(g != NULL);
		CHECK_EQUAL(GRANULE_STATE_NS, granule_unlocked_state(g));
	}
	finish(handle, RMI_ERROR_INPUT);
	host_util_set_cpuid(1U);
	reclaim(pending_destroy.handle, list, descriptor(backing));
	finish(pending_destroy.handle);
	host_util_set_cpuid(0U);
}

static struct {
	unsigned long handle, list;
	bool attempted;
} pending_cancel;

/* Try CANCEL on PE 1 while PE 0 reads the Host's donation descriptor. */
static void *cancel_on_donation_list(unsigned int slot, unsigned long addr)
{
	if (addr == pending_cancel.list) {
		host_util_set_cpuid(1U);
		struct smc_result res = rmi(SMC_RMI_OP_CANCEL, pending_cancel.handle);

		host_util_set_cpuid(0U);
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		pending_cancel.attempted = true;
	}
	return host_util_slot_map(slot, addr);
}

/*
 * TC22: Reject concurrent cancellation during a single contiguous donation.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE, RMI_OP_CANCEL and RMI_OP_CONTINUE.
 *
 * Aim:
 *   Verify cancellation cannot interrupt DONATE or undo an accepted table.
 *
 * Method:
 *   Offer 32 pages on PE 0. Try CANCEL on PE 1 during the donation list read.
 *   Have EL3 accept START, retry CANCEL on PE 0, then finish CREATE.
 *
 * Expected results:
 *   Both CANCEL calls return ERROR_INPUT. The single DONATE consumes all 32
 *   pages and requests non-cancellable CONTINUE. The fine descriptors are NS
 *   after completion, and the handle is invalid.
 */
TEST(gpt_lifecycle_tests, cannot_cancel_an_executing_or_accepted_donation)
{
	union test_harness_cbs cb;

	test_helpers_rmm_start(TEST_HELPERS_SECONDARIES);
	const unsigned long handle = create(par);

	pending_cancel = {handle, list, false};
	cb.buffer_map = cancel_on_donation_list;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
	donate(handle, list, par, backing);

	CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
	CHECK_TRUE(pending_cancel.attempted);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CANCEL, handle).x[0]);
	finish(handle);
	for (unsigned int i = 0U; i < table_pages; i++) {
		struct granule *g = tr_find_fine_granule(backing + i * GRANULE_SIZE);

		CHECK_TRUE(g != NULL);
		CHECK_EQUAL(GRANULE_STATE_NS, granule_unlocked_state(g));
	}
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC23: Answer INFO from the manifest when firmware geometry is missing or malformed.
 *
 * Public APIs tested:
 *   firme_init(), RMI_FEATURES, RMI_GPT_INFO, RMI_GPT_L1_CREATE and RMI_GPT_L1_DESTROY.
 *
 * Aim:
 *   Preserve platform-managed queries with missing or malformed address geometry.
 *
 * Method:
 *   Omit GM register one with and without the GPT ABIs, then advertise
 *   reserved L0GPTSZ or PPS values. Query the donor PAR and try CREATE and DESTROY.
 *
 * Expected results:
 *   INFO returns one PLAT PAR, or ERROR_INPUT if the donor range exceeds PPS.
 *   FEATURES reports the compatibility settings. A valid lifecycle target yields ERROR_GLOBAL.
 *   Misaligned targets or PARs exceeding the PA space yield ERROR_INPUT.
 *   Neither command starts an operation.
 */
TEST(gpt_lifecycle_tests, missing_and_malformed_gpt_geometry)
{
	const struct firme_gpt_geometry compat = FIRME_GPT_COMPAT_GEOMETRY;
	const unsigned long compat_size = firme_gpt_par_size(&compat);
	const unsigned long compat_base = round_down(backing, compat_size);
	const unsigned long compat_status = compat_size <= firme_gpt_pa_limit(&compat) ?
		RMI_ERROR_GLOBAL : RMI_ERROR_INPUT;
	const unsigned long abi_masks[] = { FIRME_GM_FR0_GPI_SET_BIT, gm_features };
	const struct {
		unsigned long l0, pps;
	} invalid[] = {
		{1UL, RMI_PPS_48BITS},
		{RMI_L0GPTSZ_30BITS, 7UL}
	};

	gm_fr1_present = false;
	for (unsigned long abis : abi_masks) {
		gm_fr0 = abis;
		CHECK_TRUE(firme_init());
		CHECK_FALSE(firme_get_gpt_geometry()->from_el3);
		expect_feature_geometry(RMM_EL3_COMPAT_L0GPTSZ, RMM_EL3_COMPAT_PPS);
		expect_manifest_donor_info(compat_base, compat_base + compat_size, compat_size);
		expect_lifecycle_error(0UL, compat_status);
		expect_lifecycle_error(1UL, RMI_ERROR_INPUT);
	}
	gm_fr0 = gm_features;
	gm_fr1_present = true;
	for (const auto c : invalid) {
		l0gptsz = c.l0;
		pps = c.pps;
		CHECK_TRUE(firme_init());
		expect_feature_geometry(RMM_EL3_COMPAT_L0GPTSZ, RMM_EL3_COMPAT_PPS);
		expect_manifest_donor_info(compat_base, compat_base + 2UL * compat_size,
					   compat_size);
		expect_lifecycle_error(0UL, compat_status);
		expect_lifecycle_error(1UL, RMI_ERROR_INPUT);
	}
}

/*
 * TC24: Discover a successful all-zero GM feature register 1.
 *
 * Public APIs tested:
 *   firme_init(), RMI_FEATURES, RMI_GPT_INFO.
 *
 * Aim:
 *   Honor the 32-bit PPS when firmware supplies zero geometry bits in X1
 *   and returns success in W0 with bit 32 of X0 set.
 *
 * Method:
 *   Advertise 4 KiB granules, 1 GiB PARs and a 32-bit PPS on a 48-bit CPU.
 *   Query the first PAR, the last PAR and a PAR starting at 4 GiB.
 *
 * Expected results:
 *   FEATURES reports the 1 GiB PAR and 32-bit PPS encodings. INFO returns
 *   HOST_NOT_CREATED for the first and last PARs and ERROR_INPUT beyond 4 GiB.
 */
TEST(gpt_lifecycle_tests, discover_zero_gm_geometry)
{
	const unsigned long limit = 1UL << 32;

	pps = RMI_PPS_32BITS;
	CHECK_TRUE(firme_init());
	expect_feature_geometry(RMI_L0GPTSZ_30BITS, RMI_PPS_32BITS);
	expect_par(0UL, FIRME_GM_GPT_INFO_HOST_BLOCK);
	expect_info(0UL, SZ_1G, SZ_1G, RMI_GPT_PAR_HOST_NOT_CREATED);
	expect_par(limit - SZ_1G, FIRME_GM_GPT_INFO_HOST_BLOCK);
	expect_info(limit - SZ_1G, limit, limit, RMI_GPT_PAR_HOST_NOT_CREATED);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_GPT_INFO, limit, limit + SZ_1G).x[0]);
}

/*
 * TC25: Enforce the DESTROY wrapper's ABI support precondition.
 *
 * Public APIs tested:
 *   firme_init(), RMI_GPT_L1_DESTROY, rmm_el3_ifc_gpt_l1_destroy().
 * Aim:
 *   Reject an unavailable DESTROY at RMI admission and detect a direct caller
 *   that bypasses admission.
 * Method:
 *   Omit GM register one and DESTROY, then call RMI and the wrapper at PA zero.
 * Expected results:
 *   RMI returns ERROR_GLOBAL. The direct call asserts before issuing an SMC.
 */
ASSERT_TEST(gpt_lifecycle_tests, destroy_requires_advertised_abi)
{
	unsigned long returned_base;

	gm_fr1_present = false;
	gm_fr0 &= ~FIRME_GM_FR0_L1_GPT_DESTROY_BIT;
	CHECK_TRUE(firme_init());
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_GLOBAL, rmi(SMC_RMI_GPT_L1_DESTROY, 0UL).x[0]);
	test_helpers_expect_assert_fail(true);
	(void)rmm_el3_ifc_gpt_l1_destroy(0UL, &returned_base);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC26: Enforce the CREATE wrapper's ABI support precondition.
 *
 * Public APIs tested:
 *   firme_init(), RMI_GPT_L1_CREATE, rmm_el3_ifc_gpt_l1_create().
 * Aim:
 *   Check CREATE admission and the wrapper when EL3 omits CREATE.
 * Method:
 *   Omit GM register one and CREATE, then call both interfaces at PA zero.
 * Expected results:
 *   RMI returns ERROR_GLOBAL and the direct wrapper call asserts.
 */
ASSERT_TEST(gpt_lifecycle_tests, create_requires_advertised_abi)
{
	gm_fr1_present = false;
	gm_fr0 &= ~FIRME_GM_FR0_L1_GPT_CREATE_BIT;
	CHECK_TRUE(firme_init());
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_GLOBAL, rmi(SMC_RMI_GPT_L1_CREATE, 0UL).x[0]);
	test_helpers_expect_assert_fail(true);
	(void)rmm_el3_ifc_gpt_l1_create(0UL, backing);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC27: Enforce the INFO wrapper's ABI support precondition.
 *
 * Public APIs tested:
 *   firme_init(), RMI_GPT_INFO, rmm_el3_ifc_gpt_info().
 * Aim:
 *   Keep manifest-based INFO available when EL3 omits INFO.
 * Method:
 *   Omit GM register one and INFO, then query through RMI and the direct wrapper.
 * Expected results:
 *   RMI uses the manifest and compatibility limits. The direct wrapper call asserts.
 */
ASSERT_TEST(gpt_lifecycle_tests, info_requires_advertised_abi)
{
	unsigned long out_top, state;
	const struct firme_gpt_geometry compat = FIRME_GPT_COMPAT_GEOMETRY;
	unsigned long size = firme_gpt_par_size(&compat);
	unsigned long base = round_down(backing, size);

	gm_fr1_present = false;
	gm_fr0 &= ~FIRME_GM_FR0_GPT_INFO_BIT;
	CHECK_TRUE(firme_init());
	expect_manifest_donor_info(base, base + size, size);
	test_helpers_expect_assert_fail(true);
	(void)rmm_el3_ifc_gpt_info(par, par + SZ_1G, &out_top, &state);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC28: Detect firmware advertising a PPS wider than the CPU supports.
 *
 * Public APIs tested:
 *   firme_init().
 * Aim:
 *   Catch invalid EL3 geometry before publishing it to the Host.
 * Method:
 *   Advertise a 52-bit PPS with the fixture's 48-bit CPU and rediscover GM.
 * Expected results:
 *   Firmware discovery asserts.
 */
ASSERT_TEST(gpt_lifecycle_tests, pps_exceeds_cpu_pa_range)
{
	pps = RMI_PPS_52BITS;
	test_helpers_expect_assert_fail(true);
	(void)firme_init();
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC29: Assert that a successful GPT_INFO response advances the query.
 *
 * Public APIs tested:
 *   gpt_get_info().
 * Aim:
 *   Detect an empty prefix returned by EL3 in an assertion-enabled build.
 * Method:
 *   Query [0, 1 GiB) and have EL3 return SUCCESS with an exclusive top of zero.
 * Expected results:
 *   The query triggers an assertion.
 */
ASSERT_TEST(gpt_lifecycle_tests, info_asserts_on_empty_prefix)
{
	unsigned long out_top, state;

	expect_el3(SMC_FIRME_GM_GPT_INFO, 0UL, SZ_1G, FIRME_SUCCESS, 0UL,
		   FIRME_GM_GPT_INFO_HOST_BLOCK);
	test_helpers_expect_assert_fail(true);
	(void)gpt_get_info(0UL, SZ_1G, &out_top, &state);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC30: Enforce boot-time GPT_INFO advertisement on a Host query.
 *
 * Public APIs tested:
 *   gpt_get_info().
 * Aim:
 *   Detect firmware declining an INFO call that it advertised at boot.
 * Method:
 *   Query [0, 1 GiB) and have EL3 return NOT_SUPPORTED.
 * Expected results:
 *   The query triggers an assertion.
 */
ASSERT_TEST(gpt_lifecycle_tests, info_asserts_if_advertised_call_is_unsupported)
{
	unsigned long out_top, state;

	expect_el3(SMC_FIRME_GM_GPT_INFO, 0UL, SZ_1G, FIRME_NOT_SUPPORTED);
	test_helpers_expect_assert_fail(true);
	(void)gpt_get_info(0UL, SZ_1G, &out_top, &state);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC31: Use EL3 geometry independently of the available GPT commands.
 *
 * Public APIs tested:
 *   firme_init(), RMI_FEATURES, RMI_GPT_INFO, RMI_GPT_L1_CREATE and RMI_GPT_L1_DESTROY.
 * Aim:
 *   Boot with TF-A's GPI_SET-only configuration and gate each RMI path on its prerequisites.
 * Method:
 *   Supply 1 GiB PARs and a 40-bit PPS. Advertise GPI_SET alone, INFO alone with
 *   GPI_SET, or omit one GPT ABI at a time. Query the last PAR and try both lifecycle calls.
 * Expected results:
 *   FEATURES retains the EL3 geometry. INFO returns RESERVED from the manifest
 *   or HOST_NOT_CREATED from EL3, and rejects a range above 40 bits. Both
 *   lifecycle commands return ERROR_GLOBAL for PA zero and leave the pool idle.
 */
TEST(gpt_lifecycle_tests, el3_geometry_with_partial_gpt_support)
{
	const unsigned long limit = 1UL << 40;
	const unsigned long base = limit - SZ_1G;
	const unsigned long masks[] = {
		FIRME_GM_FR0_GPI_SET_BIT,
		FIRME_GM_FR0_GPI_SET_BIT | FIRME_GM_FR0_GPT_INFO_BIT,
		gm_features & ~FIRME_GM_FR0_GPT_INFO_BIT,
		gm_features & ~FIRME_GM_FR0_L1_GPT_CREATE_BIT,
		gm_features & ~FIRME_GM_FR0_L1_GPT_DESTROY_BIT
	};

	pps = RMI_PPS_40BITS;
	for (unsigned int i = 0U; i < ARRAY_SIZE(masks); i++) {
		gm_fr0 = masks[i];
		CHECK_TRUE(firme_init());
		CHECK_TRUE(firme_get_gpt_geometry()->from_el3);
		expect_feature_geometry(RMI_L0GPTSZ_30BITS, RMI_PPS_40BITS);
		if ((gm_fr0 & FIRME_GM_FR0_GPT_INFO_BIT) != 0UL) {
			expect_par(base, FIRME_GM_GPT_INFO_HOST_BLOCK);
			expect_info(base, limit, limit, RMI_GPT_PAR_HOST_NOT_CREATED);
		} else {
			expect_info(base, limit, limit, RMI_GPT_PAR_RESERVED);
		}
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT,
				     rmi(SMC_RMI_GPT_INFO, limit, limit + SZ_1G).x[0]);
		expect_lifecycle_error(0UL, RMI_ERROR_GLOBAL);
	}
}

/* Run PE 1's operations while PE 0 is in FIRME CREATE. */
static bool donate_during_create(unsigned long fid, struct smc_args *args, struct smc_result *res)
{
	union test_harness_cbs cb;
	const unsigned long target = args->v[0] ^ SZ_1G;

	if (fid != SMC_FIRME_GM_L1_GPT_CREATE) {
		return monitor_call_gpt(fid, args, res);
	}
	monitor_call_gpt(fid, args, res);
	cb.monitor_call = monitor_call_gpt;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	host_util_set_cpuid(1U);
	retry_peer_destroy();
	expect_par(round_down(args->v[1], SZ_1G), FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, args->v[1], FIRME_BUSY);
	struct smc_result offer = rmi(SMC_RMI_OP_MEM_DONATE, peer.create_handle, peer.list, 1UL);

	UNSIGNED_LONGS_EQUAL(RMI_BUSY, offer.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, offer.x[1]);
	*(unsigned long *)peer.list = descriptor(peer.backing);
	if (round_down(peer.backing, SZ_1G) != target) {
		expect_par(round_down(peer.backing, SZ_1G), FIRME_GM_GPT_INFO_HOST_TABLE);
	}
	donate(peer.create_handle, peer.list, target, peer.backing);
	host_util_set_cpuid(0U);
	return true;
}

/*
 * TC32: Forward concurrent CREATE offers for different PARs to EL3.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE, RMI_GPT_L1_DESTROY and RMI_OP_CONTINUE.
 * Aim:
 *   Check that EL3 arbitrates reuse of the same backing by concurrent CREATEs.
 * Method:
 *   During PE 0's CREATE, reissue a busy GPT_L1_DESTROY on PE 1, then donate the same and
 *   then a disjoint 32-page range to another CREATE. Return BUSY from EL3 for
 *   the overlapping offer. Return DENIED to PE 0 and
 *   finish its handle and retry GPT_L1_CREATE. Complete the new CREATE and PE 1's CREATE.
 * Expected results:
 *   DESTROY reaches EL3 and reports level-zero ERROR_GPT. The overlapping donation
 *   returns BUSY with zero consumed. The disjoint CREATE accepts 32 pages. PE 0
 *   consumes zero on DENIED and reports ERROR_INPUT on CONTINUE. Its fresh CREATE accepts all 32.
 */
TEST(gpt_lifecycle_tests, parallel_creates_across_pes)
{
	const unsigned long destroy_target = par ^ (2UL * SZ_1G);
	union test_harness_cbs cb;

	test_helpers_rmm_start(TEST_HELPERS_SECONDARIES);
	unsigned long handle = create(par);

	host_util_set_cpuid(1U);
	peer.create_handle = create(par ^ SZ_1G);
	peer.destroy_target = destroy_target;
	peer.list = test_helpers_allocate_granules(1U);
	peer.backing = test_helpers_allocate_granules_aligned(table_pages);
	*(unsigned long *)peer.list = descriptor(backing);
	expect_par(destroy_target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, destroy_target, 0UL, FIRME_BUSY);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, destroy_target);

	UNSIGNED_LONGS_EQUAL(RMI_BUSY, res.x[0]);
	host_util_set_cpuid(0U);
	cb.monitor_call = donate_during_create;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_MONITOR_CALL));
	donate(handle, list, par, backing, FIRME_DENIED);
	finish(handle, RMI_ERROR_INPUT);
	handle = create(par);
	donate(handle, list, par, backing);
	finish(handle);
	host_util_set_cpuid(1U);
	finish(peer.create_handle);
	host_util_set_cpuid(0U);
}

/*
 * TC33: Resume saved GPT donation and reclaim handles after firmware activation.
 *
 * Public APIs tested:
 *   sro_ctx_init(), RMI_GPT_L1_CREATE, RMI_GPT_L1_DESTROY, RMI_OP_MEM_DONATE,
 *   RMI_OP_MEM_RECLAIM and RMI_OP_CONTINUE.
 * Aim:
 *   Preserve outstanding Host actions when rebinding the SRO pool.
 * Method:
 *   Start a CREATE waiting for donation and a DESTROY awaiting reclaim.
 *   Rebind the pool, reclaim the returned backing and donate it to CREATE.
 * Expected results:
 *   Reclaim returns the original descriptor, CREATE accepts 32 granules, and
 *   both handles finish.
 */
TEST(gpt_lifecycle_tests, rebind_saved_donation_and_reclaim_phases)
{
	const unsigned long create_handle = create(par);
	const unsigned long target = par ^ SZ_1G;
	size_t pool_size;
	uintptr_t pool_va = glob_data_get_sro_ctx_va(&pool_size);

	expect_par(target, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, target, 0UL, FIRME_SUCCESS, 0UL, backing);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, target);
	const unsigned long destroy_handle = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	sro_ctx_reset();
	sro_ctx_init(pool_va, pool_size, glob_data_get_sro_object_count());

	reclaim(destroy_handle, list, descriptor(backing));
	donate(create_handle, list, par, backing);
	finish(create_handle);
	finish(destroy_handle);
}

/*
 * TC34: Reclaim an accepted CREATE donation after EL3 returns NOT_SUPPORTED.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE, RMI_OP_CONTINUE and RMI_OP_MEM_RECLAIM.
 * Aim:
 *   Return the accepted backing before reporting the firmware error to the Host.
 * Method:
 *   Have EL3 interrupt CREATE after a 32-page donation and return NOT_SUPPORTED
 *   on resume. Fault the reclaim copy and offer the same backing to another CREATE.
 *   Have EL3 accept the second CREATE, then retry reclaim on the first handle.
 * Expected results:
 *   The second CREATE accepts all 32 pages. The reclaim retry returns the
 *   original descriptor even with Non-secure access to the backing disabled.
 *   The final CONTINUE returns ERROR_NOT_SUPPORTED and the expired handle returns ERROR_INPUT.
 */
TEST(gpt_lifecycle_tests, reclaim_after_unsupported_create_resume)
{
	const unsigned long handle = create(par);

	donate(handle, list, par, backing, FIRME_INCOMPLETE);
	expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, par, 0UL, FIRME_NOT_SUPPORTED);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	const unsigned long other_target = par ^ SZ_1G;
	const unsigned long other = create(other_target);

	CHECK_TRUE(host_util_pas_set(list, 1UL, true));
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_MEM_RECLAIM, handle, list, 1UL).x[0]);
	CHECK_TRUE(host_util_pas_set(list, 1UL, false));
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(other, list, other_target, backing);
	finish(other);
	CHECK_TRUE(host_util_pas_set(backing, table_pages, true));
	reclaim(handle, list, descriptor(backing));
	CHECK_TRUE(host_util_pas_set(backing, table_pages, false));
	finish(handle, RMI_ERROR_NOT_SUPPORTED);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
}

/*
 * TC35: Unwind an interrupted CREATE on a terminal EL3 error.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE, RMI_OP_CONTINUE and RMI_OP_MEM_RECLAIM.
 * Aim:
 *   Return the accepted donation before reporting the error and releasing the handle.
 * Method:
 *   Donate 32 pages from a different PAR, interrupt CREATE, then inject each
 *   terminal status on resume. Reclaim the backing and continue the handle twice.
 * Expected results:
 *   NOT_FOUND identifies the donor and ALREADY_EXISTS identifies the target.
 *   DENIED and INVALID_PARAMETERS yield ERROR_INPUT. OP_CONFLICT and NO_MEMORY
 *   yield BLOCKED. NOT_SUPPORTED yields ERROR_NOT_SUPPORTED. Each reclaim returns
 *   the original descriptor, and final CONTINUE releases the handle.
 */
TEST(gpt_lifecycle_tests, create_resume_errors_reclaim_and_release_handle)
{
	const unsigned long target = par ^ SZ_1G;
	const struct {
		unsigned long status, result;
	} failures[] = {
		{FIRME_NOT_FOUND, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par)},
		{FIRME_ALREADY_EXISTS, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, target)},
		{FIRME_DENIED, RMI_ERROR_INPUT},
		{FIRME_INVALID_PARAMETERS, RMI_ERROR_INPUT},
		{FIRME_OP_CONFLICT, RMI_BLOCKED},
		{FIRME_NO_MEMORY, RMI_BLOCKED},
		{FIRME_NOT_SUPPORTED, RMI_ERROR_NOT_SUPPORTED}
	};

	for (unsigned int i = 0U; i < ARRAY_SIZE(failures); i++) {
		const unsigned long handle = create(target);

		expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
		donate(handle, list, target, backing, FIRME_INCOMPLETE);
		expect_el3(SMC_FIRME_GM_L1_GPT_CREATE, target, 0UL, failures[i].status);
		expect_request(rmi(SMC_RMI_OP_CONTINUE, handle).x[0],
			       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
		reclaim(handle, list, descriptor(backing));
		finish(handle, failures[i].result);
		CHECK_TRUE(sro_ctx_is_idle());
		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, handle).x[0]);
	}
}

/*
 * TC36: Resume two DESTROY handles for the same PAR.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_DESTROY, RMI_OP_CONTINUE and RMI_OP_MEM_RECLAIM.
 * Aim:
 *   Return the backing once when EL3 completes DESTROY on the second handle.
 * Method:
 *   Interrupt both DESTROY calls on the same PAR. Resume the second with
 *   SUCCESS and the first with NOT_FOUND, then reclaim on the second handle.
 * Expected results:
 *   The handles differ. The first reports a level-zero GPT error and expires.
 *   The second returns the 32-page descriptor and completes successfully.
 */
TEST(gpt_lifecycle_tests, same_par_destroy_reclaims_only_on_success)
{
	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_INCOMPLETE);
	struct smc_result res = rmi(SMC_RMI_GPT_L1_DESTROY, par);
	const unsigned long first = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);

	expect_par(par, FIRME_GM_GPT_INFO_HOST_TABLE);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_INCOMPLETE);
	res = rmi(SMC_RMI_GPT_L1_DESTROY, par);
	const unsigned long second = res.x[1];

	expect_request(res.x[0], RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	CHECK_TRUE(first != second);

	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_SUCCESS, 0UL, backing);
	expect_request(rmi(SMC_RMI_OP_CONTINUE, second).x[0],
		       RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	expect_el3(SMC_FIRME_GM_L1_GPT_DESTROY, par, 0UL, FIRME_NOT_FOUND);
	finish(first, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par));
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, first).x[0]);
	reclaim(second, list, descriptor(backing));
	finish(second);
}

/*
 * TC37: Race two CREATE handles for the same target PAR.
 *
 * Public APIs tested:
 *   RMI_GPT_L1_CREATE, RMI_OP_MEM_DONATE and RMI_OP_CONTINUE.
 * Aim:
 *   Report an existing table to the losing handle while the winner awaits CONTINUE.
 * Method:
 *   Open both handles before either donation. Offer distinct 32-page tables from
 *   the same donor PAR. Have EL3 install the first and return ALREADY_EXISTS for
 *   the second. Finish the losing handle first.
 * Expected results:
 *   The winner consumes 32 pages and completes successfully. The loser consumes
 *   zero and reports a level-zero GPT error for the target PAR on CONTINUE.
 *   Each handle expires after its own final CONTINUE.
 */
TEST(gpt_lifecycle_tests, same_par_create_reports_already_exists)
{
	unsigned long first_table = test_helpers_allocate_granules_aligned(2U * table_pages);
	const unsigned long second_table = first_table + table_size;
	const unsigned long donor = round_down(first_table, SZ_1G);
	const unsigned long target = donor ^ SZ_1G;

	test_helpers_rmm_start(TEST_HELPERS_SECONDARIES);
	const unsigned long first = create(target);

	host_util_set_cpuid(1U);
	const unsigned long second = create(target);

	CHECK_TRUE(first != second);

	host_util_set_cpuid(0U);
	*(unsigned long *)list = descriptor(first_table);
	expect_par(donor, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(first, list, target, first_table, FIRME_SUCCESS);

	host_util_set_cpuid(1U);
	*(unsigned long *)list = descriptor(second_table);
	expect_par(donor, FIRME_GM_GPT_INFO_HOST_TABLE);
	donate(second, list, target, second_table, FIRME_ALREADY_EXISTS);
	finish(second, pack_return_code_level_addr(RMI_ERROR_GPT, 0U, target));
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, second).x[0]);

	host_util_set_cpuid(0U);
	finish(first);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, rmi(SMC_RMI_OP_CONTINUE, first).x[0]);
}

/*
 * TC38: Decode the base and GM service versions from W0.
 *
 * Public APIs tested:
 *   firme_init(), firme_get_version(), get_present_abis().
 * Aim:
 *   Detect NOT_SUPPORTED for either service regardless of the upper bits of X0.
 * Method:
 *   Return -1 in W0 with zero and all ones in the upper bits of X0. Repeat for
 *   the base service and for GM. Finally return valid versions with bit 32 set.
 * Expected results:
 *   An absent base service stops discovery. An absent GM service has no ABIs.
 *   Neither error is cached as a version. Valid versions enable the GM ABIs.
 */
TEST(gpt_lifecycle_tests, service_version_uses_signed_w0)
{
	const unsigned long errors[] = {UINT32_MAX, FIRME_NOT_SUPPORTED};
	const unsigned long upper_bits = 1UL << 32;

	for (unsigned int i = 0U; i < ARRAY_SIZE(errors); i++) {
		expect_el3(SMC_FIRME_SERVICE_VERSION, FIRME_BASE_SERVICE_ID, 0UL, errors[i]);
		CHECK_FALSE(firme_init());
		UNSIGNED_LONGS_EQUAL(SUPPORTED_FIRME_BASE_VERSION,
				     firme_get_version(FIRME_BASE_SERVICE_ID));

		expect_el3(SMC_FIRME_SERVICE_VERSION, FIRME_GM_SERVICE_ID, 0UL, errors[i]);
		CHECK_TRUE(firme_init());
		UNSIGNED_LONGS_EQUAL(0UL, get_present_abis(FIRME_GM_SERVICE_ID));
		UNSIGNED_LONGS_EQUAL(SUPPORTED_FIRME_GM_VERSION,
				     firme_get_version(FIRME_GM_SERVICE_ID));
	}

	expect_el3(SMC_FIRME_SERVICE_VERSION, FIRME_BASE_SERVICE_ID, 0UL,
		   upper_bits | SUPPORTED_FIRME_BASE_VERSION);
	expect_el3(SMC_FIRME_SERVICE_VERSION, FIRME_GM_SERVICE_ID, 0UL,
		   upper_bits | SUPPORTED_FIRME_GM_VERSION);
	CHECK_TRUE(firme_init());
	UNSIGNED_LONGS_EQUAL(gm_features, get_present_abis(FIRME_GM_SERVICE_ID));
}
