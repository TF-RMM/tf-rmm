/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <attest_defs.h>
#include <glob_data.h>
#include <rec.h>
#include <rsi-handler.h>
#include <smc-rsi.h>
}

#include "rtt_data_test_helpers.h"

/*
 * Exercise the real host attestation app through the RSI handlers, with an
 * RMI-created Realm and mapped output page. A stale token sequence models the
 * LFA decision boundary; host apps do not emulate replacement of the binary.
 */
TEST_GROUP(attest_stream_tests) {
	struct rec rec;
	struct rec_attest_data attest;

	STRUCT_TYPE sysreg_state sysregs[1];
	unsigned char *output;

	TEST_SETUP()
	{
		struct test_data_ctx data;
		struct rd *rd;
		uintptr_t data_pa;
		uintptr_t cookie_pa;

		test_helpers_init();
		test_helpers_rmm_start(false);
		reset_data_granule_allocation();
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		prime_isr_no_pending_irq();

		CHECK_TRUE(create_data_rtt_ctx(&data));
		CHECK_TRUE(init_ripas_range(&data, TEST_DATA_IPA_BASE,
					    TEST_DATA_PAGE_TOP));
		data_pa = reserve_delegated_granules(1U);
		CHECK_TRUE(map_data_page(&data, TEST_DATA_IPA_BASE, data_pa));
		output = (unsigned char *)data_pa;

		(void)memset(&rec, 0, sizeof(rec));
		(void)memset(&attest, 0, sizeof(attest));
		(void)memset(sysregs, 0, sizeof(sysregs));
		rec.aux_data.attest_data = &attest;
		rec.aux_data.sysregs = sysregs;
		rec.realm_info.g_rd = tr_find_fine_granule(data.rd);
		CHECK_TRUE(rec.realm_info.g_rd != NULL);
		granule_lock(rec.realm_info.g_rd, GRANULE_STATE_RD);
		rd = (struct rd *)buffer_granule_map(rec.realm_info.g_rd, SLOT_RD);
		rec.realm_info.primary_s2_ctx = rd->s2_ctx[PRIMARY_S2_CTX_ID];
		rec.realm_info.algorithm = rd->algorithm;
		/* Direct RSI calls must model the Realm MECID installed by REC_ENTER. */
		write_vmecid_p_el2(rec.realm_info.primary_s2_ctx.mecid);
		buffer_unmap(rd);
		granule_unlock(rec.realm_info.g_rd);

		/* Only the tracked address is needed as the signing-response cookie. */
		cookie_pa = reserve_delegated_granules(1U);
		rec.g_rec = tr_find_fine_granule(cookie_pa);
		CHECK_TRUE(rec.g_rec != NULL);
		/* Fake-host instances allocate their own backing instead of AUX pages. */
		LONGS_EQUAL(0, app_new_instance(&rec.attest_app_data,
				ATTESTATION_APP_ID, true, NULL, 0U, NULL, 0UL));
	}

	TEST_TEARDOWN()
	{
		LONGS_EQUAL(0, attest_app_delete(&rec.attest_app_data));
	}

	void init_token(unsigned char challenge);
	struct rsi_result continue_token(size_t size);
	void expect_lfa_failure(void);
	size_t finish_token(unsigned char *token, size_t capacity, size_t length = 0U);
};

/* Start a new operation with an easily recognizable challenge. */
void TEST_GROUP_CppUTestGroupattest_stream_tests::init_token(unsigned char challenge)
{
	struct rsi_result res = {};

	(void)memset(&rec.plane[0].regs[1], challenge, ATTEST_CHALLENGE_SIZE);
	handle_rsi_attest_token_init(&rec, &res);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0]);
	CHECK_TRUE(attest.rmm_cca_token_challenge_set);
	UNSIGNED_LONGS_EQUAL(glob_data_get_fw_img_sequence(), attest.fw_img_sequence);
}

/* Request one chunk, allowing the handler to finish signing internally. */
struct rsi_result TEST_GROUP_CppUTestGroupattest_stream_tests::continue_token(size_t size)
{
	struct rsi_result res = {};
	struct rmi_rec_exit rec_exit = {};

	rec.plane[0].regs[1] = TEST_DATA_IPA_BASE;
	rec.plane[0].regs[2] = 0UL;
	rec.plane[0].regs[3] = size;
	handle_rsi_attest_token_continue(&rec, &rec_exit, &res);
	CHECK_EQUAL(UPDATE_REC_RETURN_TO_REALM, res.action);
	return res;
}

/* Reject repeated stale continuations without changing memory or progress. */
void TEST_GROUP_CppUTestGroupattest_stream_tests::expect_lfa_failure(void)
{
	unsigned char sentinel[64U];
	unsigned long sequence = attest.fw_img_sequence - 1UL;
	size_t realm_token_len = attest.rmm_realm_token_len;

	attest.fw_img_sequence = sequence;
	(void)memset(sentinel, 0xa5, sizeof(sentinel));
	(void)memcpy(output, sentinel, sizeof(sentinel));
	for (unsigned int i = 0U; i < 2U; i++) {
		struct rsi_result res = continue_token(i == 0U ? 0U : sizeof(sentinel));

		UNSIGNED_LONGS_EQUAL(RSI_ERROR_UNKNOWN, res.smc_res.x[0]);
		UNSIGNED_LONGS_EQUAL(sequence, attest.fw_img_sequence);
		UNSIGNED_LONGS_EQUAL(realm_token_len, attest.rmm_realm_token_len);
		CHECK_TRUE(attest.rmm_cca_token_challenge_set);
		MEMCMP_EQUAL(sentinel, output, sizeof(sentinel));
	}
}

/* Collect the remaining stream with changing buffer sizes into @token. */
size_t TEST_GROUP_CppUTestGroupattest_stream_tests::finish_token(
	unsigned char *token, size_t capacity, size_t length)
{
	for (size_t i = 0U; i < GRANULE_SIZE; i++) {
		size_t size = (i % 3U == 0U) ? 1U : ((i % 3U == 1U) ? 64U : 257U);
		struct rsi_result res = continue_token(size);

		CHECK_TRUE((res.smc_res.x[0] == RSI_INCOMPLETE) ||
			   (res.smc_res.x[0] == RSI_SUCCESS));
		CHECK_TRUE(res.smc_res.x[1] > 0UL);
		CHECK_TRUE(res.smc_res.x[1] <= size);
		CHECK_TRUE(length + res.smc_res.x[1] <= capacity);
		(void)memcpy(token + length, output, res.smc_res.x[1]);
		length += res.smc_res.x[1];
		if (res.smc_res.x[0] == RSI_SUCCESS) {
			CHECK_FALSE(attest.rmm_cca_token_challenge_set);
			return length;
		}
	}
	FAIL("Attestation stream did not complete");
	return 0U;
}

/*
 * TC1: Check the advertised CCA token size bound.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init().
 *
 * Aim:
 *   Allow room for CBOR framing around the platform and Realm tokens.
 *
 * Method:
 *   Call INIT and compare the size in x1 with the sum of
 *   ATTEST_PLAT_TOKEN_SIZE and RMM_REALM_TOKEN_BUF_SIZE.
 *
 * Expected results:
 *   INIT returns RSI_SUCCESS and x1 is strictly greater than the sum.
 */
TEST(attest_stream_tests, init_bounds_both_token_payloads)
{
	struct rsi_result res = {};

	handle_rsi_attest_token_init(&rec, &res);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0]);
	CHECK_TRUE(res.smc_res.x[1] > ATTEST_PLAT_TOKEN_SIZE + RMM_REALM_TOKEN_BUF_SIZE);
}

/* Check that the token contains the complete original or replacement challenge. */
static bool contains_challenge(const unsigned char *token, size_t length,
			       unsigned char value)
{
	unsigned char challenge[ATTEST_CHALLENGE_SIZE];

	(void)memset(challenge, value, sizeof(challenge));
	for (size_t i = 0U; i + sizeof(challenge) <= length; i++) {
		if (memcmp(token + i, challenge, sizeof(challenge)) == 0) {
			return true;
		}
	}
	return false;
}

/*
 * TC2: Reject a stale token before its first CONTINUE.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Check that live firmware activation (LFA) invalidates a token operation
 *   even before signing starts.
 *
 * Method:
 *   Call INIT, decrement the saved firmware image sequence, and fill the
 *   output with a sentinel. Request zero bytes, then 64 bytes.
 *
 * Expected results:
 *   Both calls return RSI_ERROR_UNKNOWN. The sentinel, saved sequence,
 *   Realm token length and challenge-set flag retain their prior values.
 */
TEST(attest_stream_tests, lfa_before_delivery_requires_fresh_init)
{
	init_token(0x3cU);
	expect_lfa_failure();
}

/*
 * TC3: Reject a stale token after a zero-byte CONTINUE.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Check the LFA boundary after signing completes but before delivery.
 *
 * Method:
 *   Request zero bytes after INIT and inspect the signed Realm token
 *   length. Mark the saved image sequence stale and retry with zero-byte
 *   and 64-byte requests.
 *
 * Expected results:
 *   The first CONTINUE returns RSI_INCOMPLETE with a nonzero Realm token
 *   length. Both stale calls return RSI_ERROR_UNKNOWN and preserve the
 *   output sentinel, token length, saved sequence and challenge-set flag.
 */
TEST(attest_stream_tests, lfa_after_zero_size_requires_fresh_init)
{
	struct rsi_result res;

	init_token(0x3cU);
	res = continue_token(0U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	CHECK_TRUE(attest.rmm_realm_token_len > 0U);
	expect_lfa_failure();
}

/*
 * TC4: Restart with a fresh challenge after LFA interrupts delivery.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Check that an interrupted token can be replaced after its first byte
 *   has reached the Realm.
 *
 * Method:
 *   Start with challenge 0x3c and request one byte. Mark the saved image
 *   sequence stale and try zero-byte and 64-byte requests. Call INIT with
 *   challenge 0xc3 and collect the replacement token.
 *
 * Expected results:
 *   The first call to CONTINUE returns one byte and RSI_INCOMPLETE. Both
 *   stale calls return RSI_ERROR_UNKNOWN and preserve the output sentinel.
 *   The completed token contains the full 0xc3 challenge and excludes the
 *   original 0x3c challenge.
 */
TEST(attest_stream_tests, lfa_after_delivery_requires_fresh_init)
{
	unsigned char token[2U * GRANULE_SIZE];
	struct rsi_result res;
	size_t length;

	init_token(0x3cU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(1UL, res.smc_res.x[1]);
	expect_lfa_failure();

	init_token(0xc3U);
	length = finish_token(token, sizeof(token));
	CHECK_TRUE(contains_challenge(token, length, 0xc3U));
	CHECK_FALSE(contains_challenge(token, length, 0x3cU));
}

/*
 * TC5: Restart a yielded attestation app on the same instance.
 *
 * Public APIs tested:
 *   app_abort(), app_run().
 *
 * Aim:
 *   Verify that aborting a suspended token stream leaves the instance ready
 *   to start a fresh call at the app entry point.
 *
 * Method:
 *   Save the instance handle, start a token stream, and request one byte.
 *   Check that the app yielded, abort it, then use app_run() to initialize
 *   a new signing context on the same instance.
 *
 * Expected results:
 *   The one-byte request returns RSI_INCOMPLETE with APP_EXIT_SVC_YIELD_FLAG.
 *   Abort preserves the handle and sets APP_EXIT_SVC_EXIT_FLAG. The fresh
 *   call returns ATTEST_TOKEN_ERR_SUCCESS with APP_EXIT_SVC_EXIT_FLAG.
 */
TEST(attest_stream_tests, app_abort_restarts_yielded_instance)
{
	struct app_data_cfg *app = &rec.attest_app_data;
	uintptr_t inst_id = app->inst_id;

	init_token(0x3cU);
	struct rsi_result res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_YIELD_FLAG, app->exit_flag);

	app_abort(app);
	UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_EXIT_FLAG, app->exit_flag);
	UNSIGNED_LONGS_EQUAL(inst_id, app->inst_id);
	UNSIGNED_LONGS_EQUAL(ATTEST_TOKEN_ERR_SUCCESS,
		app_run(app, ATTESTATION_APP_FUNC_ID_TOKEN_CTX_INIT,
			tr_granule_addr(rec.g_rec), 0UL, 0UL, 0UL));
	UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_EXIT_FLAG, app->exit_flag);
}

/*
 * TC6: Replace a yielded stream with a new INIT.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Check that INIT can start a new token while the encoder is suspended
 *   in the current firmware image.
 *
 * Method:
 *   Start with challenge 0x3c and request one byte. Call INIT with
 *   challenge 0xc3 and collect the new token through successive CONTINUEs.
 *
 * Expected results:
 *   The first CONTINUE returns RSI_INCOMPLETE. The second INIT succeeds,
 *   and the completed token contains the 0xc3 challenge and excludes the
 *   0x3c challenge.
 */
TEST(attest_stream_tests, init_aborts_yielded_stream)
{
	unsigned char token[2U * GRANULE_SIZE];
	struct rsi_result res;
	size_t length;

	init_token(0x3cU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	init_token(0xc3U);
	length = finish_token(token, sizeof(token));
	CHECK_TRUE(contains_challenge(token, length, 0xc3U));
	CHECK_FALSE(contains_challenge(token, length, 0x3cU));
}

/*
 * TC7: Preserve stream progress across a zero-byte request.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Check that a zero-byte CONTINUE leaves a yielded stream resumable.
 *
 * Method:
 *   Save the first byte, request zero bytes, then append the remaining
 *   chunks to the saved byte.
 *
 * Expected results:
 *   The zero-byte request returns RSI_INCOMPLETE with a byte count of zero
 *   and preserves the first output byte. The stream completes with the
 *   original challenge.
 */
TEST(attest_stream_tests, zero_size_between_chunks_preserves_progress)
{
	unsigned char token[2U * GRANULE_SIZE];
	struct rsi_result res;
	size_t length;

	init_token(0x3cU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(1UL, res.smc_res.x[1]);
	token[0] = output[0];
	res = continue_token(0U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, res.smc_res.x[1]);
	BYTES_EQUAL(token[0], output[0]);
	length = finish_token(token, sizeof(token), 1U);
	CHECK_TRUE(contains_challenge(token, length, 0x3cU));
}

/*
 * TC8: Extend a Realm measurement between token chunks.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *   handle_rsi_measurement_extend().
 *
 * Aim:
 *   Check that measurement extension can run while the REC has a suspended
 *   token stream.
 *
 * Method:
 *   Save the first token byte and the value of measurement slot 1. Extend
 *   that slot with the byte 0x42, compare its value, then collect the
 *   remaining token chunks.
 *
 * Expected results:
 *   The extension returns RSI_SUCCESS and changes slot 1. The stream
 *   completes with the original challenge.
 */
TEST(attest_stream_tests, measurement_extend_between_chunks)
{
	unsigned char token[2U * GRANULE_SIZE];
	unsigned char before[MAX_MEASUREMENT_SIZE];
	struct rsi_result res;
	struct rd *rd;
	size_t length;

	init_token(0x3cU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	token[0] = output[0];
	granule_lock(rec.realm_info.g_rd, GRANULE_STATE_RD);
	rd = (struct rd *)buffer_granule_map(rec.realm_info.g_rd, SLOT_RD);
	(void)memcpy(before, rd->measurement[1], sizeof(before));
	buffer_unmap(rd);
	granule_unlock(rec.realm_info.g_rd);

	rec.plane[0].regs[1] = 1UL;
	rec.plane[0].regs[2] = 1UL;
	rec.plane[0].regs[3] = 0x42UL;
	handle_rsi_measurement_extend(&rec, &res);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0]);
	granule_lock(rec.realm_info.g_rd, GRANULE_STATE_RD);
	rd = (struct rd *)buffer_granule_map(rec.realm_info.g_rd, SLOT_RD);
	CHECK_TRUE(memcmp(before, rd->measurement[1], sizeof(before)) != 0);
	buffer_unmap(rd);
	granule_unlock(rec.realm_info.g_rd);

	length = finish_token(token, sizeof(token), 1U);
	CHECK_TRUE(contains_challenge(token, length, 0x3cU));
}

/*
 * TC9: Destroy an attestation app with a yielded stream.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *   attest_app_delete().
 *
 * Aim:
 *   Check that teardown can delete the instance while the encoder is
 *   suspended.
 *
 * Method:
 *   Request one byte after INIT and leave the rest of the stream pending.
 *   The fixture calls attest_app_delete() during teardown.
 *
 * Expected results:
 *   CONTINUE returns RSI_INCOMPLETE and a byte count of one. Deleting the
 *   instance returns zero.
 */
TEST(attest_stream_tests, destroy_yielded_stream)
{
	struct rsi_result res;

	init_token(0x3cU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(1UL, res.smc_res.x[1]);
}

#if ATTEST_EL3_TOKEN_SIGN
/*
 * TC10: Route a real EL3 reply to an interrupted REC.
 *
 * Public APIs tested:
 *   handle_rsi_attest_token_init(), handle_rsi_attest_token_continue().
 *
 * Aim:
 *   Let a second REC poll and route the first REC's outstanding signature.
 *
 * Method:
 *   Interrupt the owner after submission, then let another REC sign its
 *   own token. Resume the owner after the other REC has returned.
 *
 * Expected results:
 *   Both RECs make progress. After remote delivery, the owner's next
 *   CONTINUE completes signing and starts streaming.
 */
TEST(attest_stream_tests, another_rec_delivers_response_to_owner)
{
	struct rec_attest_data owner_attest = {};
	struct rsi_result res = {};
	struct rmi_rec_exit rec_exit = {};
	uintptr_t pa = reserve_delegated_granules(1U);
	struct granule *g = tr_find_fine_granule(pa);
	struct rec *owner = (struct rec *)pa;

	CHECK_TRUE(g != NULL);
	granule_lock(g, GRANULE_STATE_DELEGATED);
	(void)memset(owner, 0, sizeof(*owner));
	owner->g_rec = g;
	owner->realm_info = rec.realm_info;
	owner->aux_data.sysregs = sysregs;
	owner->aux_data.attest_data = &owner_attest;
	granule_unlock_transition(g, GRANULE_STATE_REC);
	LONGS_EQUAL(0, app_new_instance(&owner->attest_app_data, ATTESTATION_APP_ID,
					true, NULL, 0U, NULL, 0UL));

	handle_rsi_attest_token_init(owner, &res);
	UNSIGNED_LONGS_EQUAL(RSI_SUCCESS, res.smc_res.x[0]);
	owner->plane[0].regs[1] = TEST_DATA_IPA_BASE;
	owner->plane[0].regs[2] = 0UL;
	owner->plane[0].regs[3] = 1UL;
	prime_isr_pending_irq();
	handle_rsi_attest_token_continue(owner, &rec_exit, &res);
	prime_isr_no_pending_irq();
	CHECK_EQUAL(UPDATE_REC_EXIT_TO_HOST, res.action);

	/*
	 * Switch to the fixture REC (rec). While signing its own token,
	 * continue_token() polls EL3 and routes the owner's response to
	 * the owner's attestation app using the response cookie.
	 */
	init_token(0x5aU);
	res = continue_token(1U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(0UL, owner_attest.rmm_realm_token_len);

	handle_rsi_attest_token_continue(owner, &rec_exit, &res);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	UNSIGNED_LONGS_EQUAL(1UL, res.smc_res.x[1]);
	LONGS_EQUAL(0, attest_app_delete(&owner->attest_app_data));
	granule_lock(g, GRANULE_STATE_REC);
	granule_unlock_transition_to_delegated(g);
}
#endif
