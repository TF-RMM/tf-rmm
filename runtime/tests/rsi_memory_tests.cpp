/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <rec.h>
#include <ripas.h>
#include <rsi-handler.h>
#include <s2ap_ind.h>
#include <smc-rmi.h>
#include <smc-rsi.h>
#include <string.h>
}

#include "rtt_data_test_helpers.h"

TEST_GROUP(rsi_memory_tests) {
	struct test_data_ctx ctx;

	TEST_SETUP()
	{
		ctx = {};
		test_helpers_init();
		test_helpers_rmm_start(false);
		reset_data_granule_allocation();
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
	}
};

/*
 * Initialize valid RSI_MEM_SET_PERM_VALUE inputs for the single auxiliary
 * Plane in @rec.  Tests replace one input at a time to exercise validation.
 */
static void init_set_perm_value_inputs(struct rec *rec, struct rsi_result *res)
{
	(void)memset(rec, 0, sizeof(*rec));
	(void)memset(res, 0, sizeof(*res));

	/* One auxiliary Plane makes Plane 1 a valid command target. */
	rec->realm_info.num_aux_planes = 1U;
	rec->plane[PLANE_0_ID].regs[1U] = 1UL;
	rec->plane[PLANE_0_ID].regs[2U] =
		S2AP_NUM_PERM_OVERLAY_INDICES - 1U;
	rec->plane[PLANE_0_ID].regs[3U] = S2AP_IND_PERM_RW_upX;
}

/*
 * TC1: Enforce the permission value field width.
 *
 * Public APIs tested:
 *   s2ap_is_perm_value_valid().
 *
 * Aim:
 *   Verify that the shared S2AP validator accepts values within the four-bit
 *   permission field and rejects a value beyond it.
 *
 * Method:
 *   Call s2ap_is_perm_value_valid() with S2AP_IND_PERM_COUNT - 1 and
 *   S2AP_IND_PERM_COUNT, the values immediately below and at the field limit.
 *
 * Expected results:
 *   The largest representable permission value is accepted. The first value
 *   outside the field is rejected.
 */
TEST(rsi_memory_tests, perm_value_validator_enforces_field_width)
{
	CHECK_TRUE(s2ap_is_perm_value_valid(S2AP_IND_PERM_COUNT - 1U));
	CHECK_FALSE(s2ap_is_perm_value_valid(S2AP_IND_PERM_COUNT));
}

/*
 * TC2: Reject an oversized permission value.
 *
 * Public APIs tested:
 *   handle_rsi_mem_set_perm_value().
 *
 * Aim:
 *   Verify that RSI_MEM_SET_PERM_VALUE rejects a permission value wider than
 *   the S2AP permission-indirection field before accessing the RD.
 *
 * Method:
 *   Initialize valid inputs for auxiliary Plane 1, replace the permission
 *   value with 0xF0, and call the handler. Leave the REC without an RD backing
 *   pointer so an attempted RD access would fail.
 *
 * Expected results:
 *   X0 is RSI_ERROR_INPUT and the action is UPDATE_REC_RETURN_TO_REALM.
 */
TEST(rsi_memory_tests, set_perm_value_rejects_out_of_range_permission)
{
	struct rec rec;
	struct rsi_result res;

	init_set_perm_value_inputs(&rec, &res);
	rec.plane[PLANE_0_ID].regs[3U] = 0xF0UL;

	handle_rsi_mem_set_perm_value(&rec, &res);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
}

/*
 * TC3: Reject a permission update targeting Plane 0.
 *
 * Public APIs tested:
 *   handle_rsi_mem_set_perm_value().
 *
 * Aim:
 *   Verify that RSI_MEM_SET_PERM_VALUE accepts only auxiliary Planes as
 *   command targets.
 *
 * Method:
 *   Initialize otherwise valid inputs, select PLANE_0_ID as the target, and
 *   call the handler.
 *
 * Expected results:
 *   X0 is RSI_ERROR_INPUT and the action is UPDATE_REC_RETURN_TO_REALM.
 */
TEST(rsi_memory_tests, set_perm_value_rejects_primary_plane)
{
	struct rec rec;
	struct rsi_result res;

	init_set_perm_value_inputs(&rec, &res);
	rec.plane[PLANE_0_ID].regs[1U] = PLANE_0_ID;

	handle_rsi_mem_set_perm_value(&rec, &res);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
}

/*
 * TC4: Reject a Plane ID outside the Realm.
 *
 * Public APIs tested:
 *   handle_rsi_mem_set_perm_value().
 *
 * Aim:
 *   Verify that the first Plane ID beyond the Realm's configured Plane count
 *   is rejected.
 *
 * Method:
 *   Configure one auxiliary Plane, set the target Plane ID to num_aux_planes +
 *   1, and call the handler with otherwise valid inputs.
 *
 * Expected results:
 *   X0 is RSI_ERROR_INPUT and the action is UPDATE_REC_RETURN_TO_REALM.
 */
TEST(rsi_memory_tests, set_perm_value_rejects_out_of_range_plane)
{
	struct rec rec;
	struct rsi_result res;

	init_set_perm_value_inputs(&rec, &res);
	rec.plane[PLANE_0_ID].regs[1U] = rec.realm_info.num_aux_planes + 1U;

	handle_rsi_mem_set_perm_value(&rec, &res);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
}

/*
 * TC5: Reject an invalid permission overlay index.
 *
 * Public APIs tested:
 *   handle_rsi_mem_set_perm_value().
 *
 * Aim:
 *   Verify that an overlay index equal to the number of supported indices
 *   cannot be updated.
 *
 * Method:
 *   Initialize valid inputs for auxiliary Plane 1, set the index to
 *   S2AP_NUM_PERM_OVERLAY_INDICES, and call the handler.
 *
 * Expected results:
 *   X0 is RSI_ERROR_INPUT and the action is UPDATE_REC_RETURN_TO_REALM.
 */
TEST(rsi_memory_tests, set_perm_value_rejects_out_of_range_permission_index)
{
	struct rec rec;
	struct rsi_result res;

	init_set_perm_value_inputs(&rec, &res);
	rec.plane[PLANE_0_ID].regs[2U] = S2AP_NUM_PERM_OVERLAY_INDICES;

	handle_rsi_mem_set_perm_value(&rec, &res);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
}

/*
 * RSI_IPA_STATE_SET input fields.
 *
 * DEN0137 2.0-bet3 B5.4.7.1.1: ripas is X3[7:0] (RsiRipas, X3[63:8] SBZ) and
 * flags is X4 of type RsiRipasChangeFlags, whose only field is destroyed in
 * bit 0 (B5.5.22, B5.5.23; X4[63:1] Reserved SBZ). B5.4.7.2 ripas_valid
 * looks at the ripas field only. The handler must therefore record
 * flags.destroyed from bit 0 alone, so that the RMM's subsequent
 * DESTROYED to RAM decision (B4.5.71.1.2 walk_top_pre) does not depend on
 * reserved bits, and must accept a ripas value whose reserved bits are set.
 */
static void init_ipa_state_set_inputs(struct rec *rec,
				      struct rmi_rec_exit *rec_exit,
				      struct rsi_result *res,
				      struct test_data_ctx *ctx)
{
	(void)memset(rec, 0, sizeof(*rec));
	(void)memset(rec_exit, 0, sizeof(*rec_exit));
	(void)memset(res, 0, sizeof(*res));

	/* Use real RTTs: valid SET inputs now inspect the current RIPAS. */
	CHECK_TRUE(create_data_rtt_ctx_l2_only(ctx));
	init_data_s2_ctx(ctx, &rec->realm_info.primary_s2_ctx);
	rec_exit->exit_reason = ~0UL;
	rec->plane[PLANE_0_ID].regs[1U] = TEST_DATA_IPA_BASE;
	rec->plane[PLANE_0_ID].regs[2U] = TEST_DATA_PAGE_TOP;
	rec->plane[PLANE_0_ID].regs[3U] = (unsigned long)RIPAS_RAM;
	rec->plane[PLANE_0_ID].regs[4U] = RSI_CHANGE_DESTROYED;
}

/*
 * TC6: Record permission to change DESTROYED memory.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that a RAM request with flags.destroyed set records
 *   CHANGE_DESTROYED for Host processing.
 *
 * Method:
 *   Use the default EMPTY L2 entry, request RAM for its first page, and set X4
 *   to RSI_CHANGE_DESTROYED with all reserved bits clear.
 *
 * Expected results:
 *   X0 is RSI_SUCCESS and the action is UPDATE_REC_EXIT_TO_HOST with
 *   RMI_EXIT_RIPAS_CHANGE. The pending request records RIPAS_RAM and
 *   CHANGE_DESTROYED.
 */
TEST(rsi_memory_tests, ipa_state_set_records_destroyed_flag)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	UNSIGNED_LONGS_EQUAL(RMI_EXIT_RIPAS_CHANGE, rec_exit.exit_reason);
	CHECK_EQUAL(RIPAS_RAM, rec.set_ripas.ripas_val);
	CHECK_EQUAL(CHANGE_DESTROYED, rec.set_ripas.change_destroyed);
}

/*
 * TC7: Ignore a reserved flag bit when destroyed is clear.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that reserved flag bits do not grant permission to change DESTROYED
 *   memory.
 *
 * Method:
 *   Request RAM for an EMPTY page with X4 set to 0x2, setting reserved bit 1
 *   while leaving flags.destroyed in bit 0 clear.
 *
 * Expected results:
 *   X0 is RSI_SUCCESS and the pending request records NO_CHANGE_DESTROYED.
 */
TEST(rsi_memory_tests, ipa_state_set_reserved_bit_without_destroyed)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[4U] = 0x2UL;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	CHECK_EQUAL(NO_CHANGE_DESTROYED, rec.set_ripas.change_destroyed);
}

/*
 * TC8: Preserve destroyed permission with a reserved bit set.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that flags.destroyed is extracted from bit 0 independently of
 *   reserved bit 1.
 *
 * Method:
 *   Request RAM for an EMPTY page with X4 set to 0x3, setting both
 *   flags.destroyed and reserved bit 1.
 *
 * Expected results:
 *   X0 is RSI_SUCCESS and the pending request records CHANGE_DESTROYED.
 */
TEST(rsi_memory_tests, ipa_state_set_reserved_bit_keeps_destroyed_flag)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[4U] = 0x3UL;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	CHECK_EQUAL(CHANGE_DESTROYED, rec.set_ripas.change_destroyed);
}

/*
 * TC9: Ignore high reserved bits when extracting destroyed.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that reserved flag bits above the low 32 bits do not affect
 *   extraction of flags.destroyed.
 *
 * Method:
 *   Request RAM for an EMPTY page with X4 set to 0x100000001, setting bit 32
 *   and flags.destroyed in bit 0.
 *
 * Expected results:
 *   X0 is RSI_SUCCESS and the pending request records CHANGE_DESTROYED.
 */
TEST(rsi_memory_tests, ipa_state_set_high_reserved_bit_keeps_destroyed_flag)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[4U] = 0x100000001UL;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	CHECK_EQUAL(CHANGE_DESTROYED, rec.set_ripas.change_destroyed);
}

/*
 * TC10: Reject DESTROYED as a requested RIPAS value.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that RSI_IPA_STATE_SET rejects a requested RIPAS other than EMPTY
 *   or RAM.
 *
 * Method:
 *   Initialize a valid page range, set X3 to RIPAS_DESTROYED, and call the
 *   handler.
 *
 * Expected results:
 *   X0 is RSI_ERROR_INPUT and the action is UPDATE_REC_RETURN_TO_REALM.
 */
TEST(rsi_memory_tests, ipa_state_set_rejects_invalid_ripas)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[3U] = (unsigned long)RIPAS_DESTROYED;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
}

/*
 * TC11: Extract the requested RIPAS from X3 bits 7:0.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that a set bit above the RIPAS field does not change a valid RAM
 *   request.
 *
 * Method:
 *   Request RAM for an EMPTY page with X3 set to 0x100 OR RIPAS_RAM, setting
 *   reserved bit 8 above the RIPAS field.
 *
 * Expected results:
 *   X0 is RSI_SUCCESS and the pending request records RIPAS_RAM.
 */
TEST(rsi_memory_tests, ipa_state_set_ripas_field_ignores_upper_bits)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[3U] = 0x100UL | (unsigned long)RIPAS_RAM;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	CHECK_EQUAL(RIPAS_RAM, rec.set_ripas.ripas_val);
}

/*
 * RSI_IPA_STATE_SET fast-path coverage.
 *
 * The default fixture provides EMPTY entries down to level 2 and requests RAM
 * for one page at TEST_DATA_IPA_BASE. Individual tests change the requested
 * RIPAS or install level 3 tables and mappings to exercise the walk boundaries.
 *
 * A matching prefix must return RSI_SUCCESS, its exclusive end in X1, and
 * RSI_ACCEPT directly to the Realm. The shared assertion helper also checks
 * that the Host exit sentinel is untouched and no RIPAS request remains for
 * complete_set_ripas() to process on a later REC entry.
 */
static void expect_ipa_state_set_complete(struct rec *rec,
					  struct rmi_rec_exit *rec_exit,
					  struct rsi_result *res,
					  unsigned long next)
{
	handle_rsi_ipa_state_set(rec, rec_exit, res);

	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res->action);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res->smc_res.x[0U]);
	UNSIGNED_LONGS_EQUAL(next, res->smc_res.x[1U]);
	UNSIGNED_LONGS_EQUAL(RSI_ACCEPT, res->smc_res.x[2U]);
	UNSIGNED_LONGS_EQUAL(0UL, rec->set_ripas.base);
	UNSIGNED_LONGS_EQUAL(0UL, rec->set_ripas.top);
	UNSIGNED_LONGS_EQUAL(~0UL, rec_exit->exit_reason);
}

/*
 * Set the RIPAS of the unassigned entry covering @ipa under the leaf RTT lock.
 * When @pending is true, stamp a synthetic drain-pending marker to model the
 * entry state visible during deferred map/unmap work. This helper does not
 * start an SRO; the tests exercise how SET and GET interpret the marked entry.
 */
static void install_ipa_state_entry(const struct test_data_ctx *ctx,
				    unsigned long ipa, enum ripas ripas,
				    bool pending)
{
	struct s2tt_context s2_ctx;
	struct s2tt_walk wi;
	unsigned long *table;
	unsigned long entry;

	init_data_s2_ctx(ctx, &s2_ctx);
	granule_lock(s2_ctx.g_rtt, GRANULE_STATE_RTT);
	s2tt_walk_lock_unlock(&s2_ctx, ipa, S2TT_PAGE_LEVEL, &wi);
	table = (unsigned long *)buffer_granule_mecid_map(wi.g_llt, SLOT_RTT,
							  s2_ctx.mecid);
	CHECK_TRUE(table != NULL);
	entry = s2tte_read(&table[wi.index]);

	switch (ripas) {
	case RIPAS_EMPTY:
		entry = s2tte_create_unassigned_empty(&s2_ctx, entry);
		break;
	case RIPAS_RAM:
		entry = s2tte_create_unassigned_ram(&s2_ctx, entry);
		break;
	case RIPAS_DESTROYED:
		entry = s2tte_create_unassigned_destroyed(&s2_ctx, entry);
		break;
	default:
		FAIL("Unsupported test RIPAS");
	}
	if (pending) {
		entry = s2tte_set_drain_pending(entry, 1U);
	}
	s2tte_write(&table[wi.index], entry);
	buffer_unmap(table);
	granule_unlock(wi.g_llt);
}

/*
 * TC12: Clip a matching EMPTY block to an interior page range.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that direct completion reports the requested top when both
 *   endpoints lie inside a larger matching RTT entry.
 *
 * Method:
 *   Keep an L2 block EMPTY and request EMPTY for its second 4KB page. Check
 *   the direct-return outputs, pending-request fields and Host exit sentinel.
 *
 * Expected results:
 *   The action is UPDATE_REC_RETURN_TO_REALM, X0 is RSI_SUCCESS, X1 is the
 *   requested page end, and X2 is RSI_ACCEPT. No pending RIPAS request or Host
 *   exit is recorded.
 */
TEST(rsi_memory_tests, ipa_state_set_matching_empty_clips_partial_block)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.plane[PLANE_0_ID].regs[1U] += GRANULE_SIZE;
	rec.plane[PLANE_0_ID].regs[2U] += GRANULE_SIZE;
	rec.plane[PLANE_0_ID].regs[3U] = RIPAS_EMPTY;

	expect_ipa_state_set_complete(&rec, &rec_exit, &res,
				      TEST_DATA_PAGE_TOP + GRANULE_SIZE);
}

/*
 * TC13: Clip a matching RAM block to the requested page end.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify clipping when the request starts at a block boundary and ends
 *   inside an already matching RAM block.
 *
 * Method:
 *   Initialize a complete L2 block to RAM, then request RAM for its first 4KB
 *   page. Check the direct-return outputs and pending-request state.
 *
 * Expected results:
 *   The handler returns directly to the Realm with RSI_SUCCESS, X1 equal to
 *   the requested page end, and RSI_ACCEPT in X2. No pending RIPAS request or
 *   Host exit is recorded.
 */
TEST(rsi_memory_tests, ipa_state_set_matching_ram_clips_partial_block)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(init_ripas_range(&ctx, TEST_DATA_IPA_BASE, TEST_DATA_L2_BLOCK_TOP));

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, TEST_DATA_PAGE_TOP);
}

/*
 * TC14: Preserve an already matching assigned RAM mapping.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that requesting RAM for an existing DATA mapping completes directly
 *   and preserves the descriptor, including its PA and attributes.
 *
 * Method:
 *   Create an L3 table, initialize one page to RAM, and map a delegated DATA
 *   granule. Save its descriptor, request RAM for the page again, and read the
 *   descriptor after the call.
 *
 * Expected results:
 *   The handler returns directly with RSI_SUCCESS, the page end in X1, and
 *   RSI_ACCEPT in X2. No pending RIPAS request or Host exit is recorded, and
 *   the descriptor is unchanged.
 */
TEST(rsi_memory_tests, ipa_state_set_matching_assigned_ram_preserves_mapping)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;
	unsigned long before, after;
	long level;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_IPA_BASE));
	CHECK_TRUE(init_ripas_range(&ctx, TEST_DATA_IPA_BASE, TEST_DATA_PAGE_TOP));
	CHECK_TRUE(map_data_page(&ctx, TEST_DATA_IPA_BASE,
				 reserve_delegated_granules(1U)));
	CHECK_TRUE(read_data_ipa_s2tte(&ctx, TEST_DATA_IPA_BASE, &before, &level));

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, TEST_DATA_PAGE_TOP);

	CHECK_TRUE(read_data_ipa_s2tte(&ctx, TEST_DATA_IPA_BASE, &after, &level));
	UNSIGNED_LONGS_EQUAL(before, after);
}

/*
 * TC15: Complete a matching prefix before requesting a change.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that matching pages complete directly and a subsequent retry
 *   requests Host processing for exactly the remaining mismatching range.
 *
 * Method:
 *   Create three L3 pages, initialize only the first two to RAM, and request
 *   RAM for all three. Retry the same request with its base advanced to the
 *   first call's X1.
 *
 * Expected results:
 *   The first call returns RSI_SUCCESS and RSI_ACCEPT directly, with X1 at the
 *   third page and no pending request. The retry exits with
 *   RMI_EXIT_RIPAS_CHANGE for only that page and records its base as the next
 *   address to update.
 */
TEST(rsi_memory_tests, ipa_state_set_returns_matching_page_prefix)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;
	unsigned long next = TEST_DATA_IPA_BASE + 2UL * GRANULE_SIZE;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_IPA_BASE));
	CHECK_TRUE(init_ripas_range(&ctx, TEST_DATA_IPA_BASE, next));
	rec.plane[PLANE_0_ID].regs[2U] = next + GRANULE_SIZE;

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, next);

	/* The retry now requires a real transition and must exit to the Host. */
	rec.plane[PLANE_0_ID].regs[1U] = next;
	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);
	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	UNSIGNED_LONGS_EQUAL(RMI_EXIT_RIPAS_CHANGE, rec_exit.exit_reason);
	UNSIGNED_LONGS_EQUAL(next, rec_exit.ripas_base);
	UNSIGNED_LONGS_EQUAL(next + GRANULE_SIZE, rec_exit.ripas_top);
	UNSIGNED_LONGS_EQUAL(next, rec.set_ripas.addr);
}

/*
 * TC16: Complete matching pages across an RTT boundary by retrying.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that each scan is bounded to one RTT while matching ranges on
 *   either side of its boundary can complete without a Host exit.
 *
 * Method:
 *   Request EMPTY for the last page covered by an L3 RTT and the first page
 *   covered by the following EMPTY L2 entry. Retry with the base set to the
 *   first call's progress address.
 *
 * Expected results:
 *   Both calls return directly with RSI_SUCCESS and RSI_ACCEPT, leaving no
 *   pending request or Host exit. The first X1 is the L3 table boundary; the
 *   second X1 is the requested top inside the following L2 block.
 */
TEST(rsi_memory_tests, ipa_state_set_retries_across_leaf_rtt_boundary)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;
	unsigned long top = TEST_DATA_L2_BLOCK_TOP + GRANULE_SIZE;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_IPA_BASE));
	rec.plane[PLANE_0_ID].regs[1U] = TEST_DATA_L2_BLOCK_TOP - GRANULE_SIZE;
	rec.plane[PLANE_0_ID].regs[2U] = top;
	rec.plane[PLANE_0_ID].regs[3U] = RIPAS_EMPTY;

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, TEST_DATA_L2_BLOCK_TOP);
	rec.plane[PLANE_0_ID].regs[1U] = TEST_DATA_L2_BLOCK_TOP;
	expect_ipa_state_set_complete(&rec, &rec_exit, &res, top);
}

/*
 * TC17: Stop a parent-table scan before a child RTT.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that a child RTT descriptor is not interpreted as an EMPTY entry or
 *   traversed during the same parent-table scan.
 *
 * Method:
 *   Place an L3 RTT after an EMPTY L2 entry, then request EMPTY for the first
 *   L2 block and one page covered by the child table.
 *
 * Expected results:
 *   The handler returns directly with RSI_SUCCESS and RSI_ACCEPT, with X1 at
 *   the child RTT's base. No pending RIPAS request or Host exit is recorded.
 */
TEST(rsi_memory_tests, ipa_state_set_stops_before_child_rtt)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_L2_BLOCK_TOP));
	rec.plane[PLANE_0_ID].regs[2U] =
		TEST_DATA_L2_BLOCK_TOP + GRANULE_SIZE;
	rec.plane[PLANE_0_ID].regs[3U] = RIPAS_EMPTY;

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, TEST_DATA_L2_BLOCK_TOP);
}

/*
 * TC18: Defer a matching EMPTY entry with pending work.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that a matching architectural RIPAS does not permit direct
 *   completion while deferred work owns the first entry.
 *
 * Method:
 *   Stamp the first EMPTY L2 entry with a synthetic drain-pending marker and
 *   request EMPTY for its first page. No SRO is started; the marker models the
 *   entry state seen during deferred work.
 *
 * Expected results:
 *   The action is UPDATE_REC_EXIT_TO_HOST with RMI_EXIT_RIPAS_CHANGE. The
 *   pending request address remains at the original base.
 */
TEST(rsi_memory_tests, ipa_state_set_matching_pending_empty_exits_to_host)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	install_ipa_state_entry(&ctx, TEST_DATA_IPA_BASE, RIPAS_EMPTY, true);
	rec.plane[PLANE_0_ID].regs[3U] = RIPAS_EMPTY;

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	UNSIGNED_LONGS_EQUAL(RMI_EXIT_RIPAS_CHANGE, rec_exit.exit_reason);
	UNSIGNED_LONGS_EQUAL(TEST_DATA_IPA_BASE, rec.set_ripas.addr);
}

/*
 * TC19: Defer a matching RAM entry with pending work.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that a RAM match is subject to the same pending-work restriction as
 *   an EMPTY match.
 *
 * Method:
 *   Install an unassigned RAM entry with a synthetic drain-pending marker and
 *   request RAM for its first page.
 *
 * Expected results:
 *   The action is UPDATE_REC_EXIT_TO_HOST and the exit reason is
 *   RMI_EXIT_RIPAS_CHANGE.
 */
TEST(rsi_memory_tests, ipa_state_set_matching_pending_ram_exits_to_host)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	install_ipa_state_entry(&ctx, TEST_DATA_IPA_BASE, RIPAS_RAM, true);

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	UNSIGNED_LONGS_EQUAL(RMI_EXIT_RIPAS_CHANGE, rec_exit.exit_reason);
}

/*
 * TC20: Stop SET at pending work while preserving GET semantics.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set(), handle_rsi_ipa_state_get().
 *
 * Aim:
 *   Verify that SET can complete a matching prefix before a pending entry
 *   while GET continues to report its architectural RIPAS.
 *
 * Method:
 *   Create three EMPTY L3 pages and stamp only the third with a synthetic
 *   drain-pending marker. Request EMPTY for all three, then call GET over the
 *   original range.
 *
 * Expected results:
 *   SET returns RSI_SUCCESS and RSI_ACCEPT directly, with X1 at the third
 *   page, no pending request and no Host exit. GET returns RSI_SUCCESS and
 *   RIPAS_EMPTY for the entire three-page range.
 */
TEST(rsi_memory_tests, ipa_state_set_stops_before_pending_entry)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;
	unsigned long next = TEST_DATA_IPA_BASE + 2UL * GRANULE_SIZE;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_IPA_BASE));
	install_ipa_state_entry(&ctx, next, RIPAS_EMPTY, true);
	rec.plane[PLANE_0_ID].regs[2U] = next + GRANULE_SIZE;
	rec.plane[PLANE_0_ID].regs[3U] = RIPAS_EMPTY;

	expect_ipa_state_set_complete(&rec, &rec_exit, &res, next);

	/* GET still reports architectural RIPAS, including the pending entry. */
	handle_rsi_ipa_state_get(&rec, &res);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0U]);
	UNSIGNED_LONGS_EQUAL(next + GRANULE_SIZE, res.smc_res.x[1U]);
	UNSIGNED_LONGS_EQUAL(RIPAS_EMPTY, res.smc_res.x[2U]);
}

/*
 * TC21: Request Host processing for a DESTROYED-to-RAM transition.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that permission to change DESTROYED memory does not make its
 *   current RIPAS satisfy a RAM request.
 *
 * Method:
 *   Install a DESTROYED entry and request RAM for a page in it with
 *   RSI_CHANGE_DESTROYED set.
 *
 * Expected results:
 *   The action is UPDATE_REC_EXIT_TO_HOST and the pending request preserves
 *   CHANGE_DESTROYED.
 */
TEST(rsi_memory_tests, ipa_state_set_destroyed_still_exits_to_host)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	install_ipa_state_entry(&ctx, TEST_DATA_IPA_BASE, RIPAS_DESTROYED, false);

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	CHECK_EQUAL(CHANGE_DESTROYED, rec.set_ripas.change_destroyed);
}

/*
 * TC22: Request Host processing for device memory.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify that an assigned device mapping with RIPAS_DEV cannot satisfy a RAM
 *   request merely because it represents a valid translation.
 *
 * Method:
 *   Create an L3 table, install a device mapping for one page, and request RAM
 *   for the same page.
 *
 * Expected results:
 *   The action is UPDATE_REC_EXIT_TO_HOST and the exit reason is
 *   RMI_EXIT_RIPAS_CHANGE.
 */
TEST(rsi_memory_tests, ipa_state_set_device_memory_still_exits_to_host)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	CHECK_TRUE(create_data_l3_rtt(&ctx, TEST_DATA_IPA_BASE));
	CHECK_TRUE(install_assigned_dev_mapping(&ctx, TEST_DATA_IPA_BASE,
						reserve_delegated_granules(1U),
						S2TT_PAGE_LEVEL));

	handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);
	UNSIGNED_LONGS_EQUAL(RMI_EXIT_RIPAS_CHANGE, rec_exit.exit_reason);
}

/*
 * TC23: Validate the requested range before accessing the RTT.
 *
 * Public APIs tested:
 *   handle_rsi_ipa_state_set().
 *
 * Aim:
 *   Verify rejection of misaligned endpoints, empty and reversed ranges, and
 *   ranges crossing or outside the protected IPA limit before any table walk.
 *
 * Method:
 *   Clear the REC's g_rtt pointer so an attempted walk would fail. Call the
 *   handler for each of the six invalid ranges and inspect the result, return
 *   action and Host exit sentinel.
 *
 * Expected results:
 *   Every call returns RSI_ERROR_INPUT directly to the Realm with
 *   UPDATE_REC_RETURN_TO_REALM. The Host exit sentinel remains untouched.
 */
TEST(rsi_memory_tests, ipa_state_set_rejects_invalid_ranges_before_walking)
{
	struct rec rec;
	struct rmi_rec_exit rec_exit;
	struct rsi_result res;
	const unsigned long invalid_ranges[][2] = {
		{TEST_DATA_IPA_BASE + 1UL, TEST_DATA_PAGE_TOP},
		{TEST_DATA_IPA_BASE, TEST_DATA_PAGE_TOP + 1UL},
		{TEST_DATA_IPA_BASE, TEST_DATA_IPA_BASE},
		{TEST_DATA_PAGE_TOP, TEST_DATA_IPA_BASE},
		{TEST_PAR_SIZE - GRANULE_SIZE, TEST_PAR_SIZE + GRANULE_SIZE},
		{TEST_PAR_SIZE, TEST_PAR_SIZE + GRANULE_SIZE},
	};

	init_ipa_state_set_inputs(&rec, &rec_exit, &res, &ctx);
	rec.realm_info.primary_s2_ctx.g_rtt = NULL;
	for (unsigned int i = 0U; i < ARRAY_SIZE(invalid_ranges); i++) {
		rec.plane[PLANE_0_ID].regs[1U] = invalid_ranges[i][0];
		rec.plane[PLANE_0_ID].regs[2U] = invalid_ranges[i][1];

		handle_rsi_ipa_state_set(&rec, &rec_exit, &res);

		CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
		UNSIGNED_LONGS_EQUAL(RSI_ERROR_INPUT, res.smc_res.x[0U]);
		UNSIGNED_LONGS_EQUAL(~0UL, rec_exit.exit_reason);
	}
}
