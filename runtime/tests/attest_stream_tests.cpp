/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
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

/* The advertised bound must cover both payloads and their CBOR framing. */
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

/* LFA requires a fresh INIT even before signing or delivering any bytes. */
TEST(attest_stream_tests, lfa_before_delivery_requires_fresh_init)
{
	init_token(0x3cU);
	expect_lfa_failure();
}

/* Completing signing without returning bytes does not permit an LFA restart. */
TEST(attest_stream_tests, lfa_after_zero_size_requires_fresh_init)
{
	struct rsi_result res;

	init_token(0x3cU);
	res = continue_token(0U);
	UNSIGNED_LONGS_EQUAL(RSI_INCOMPLETE, res.smc_res.x[0]);
	CHECK_TRUE(attest.rmm_realm_token_len > 0U);
	expect_lfa_failure();
}

/* Reject every stale continuation after delivery, leaving Realm memory intact. */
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

/* INIT can discard a current-image yielded stream before context initialization. */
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

/* A zero-sized request must retain the yielded continuation. */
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

/* Measurement extension uses another app instance and preserves stream progress. */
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

/* Teardown must also destroy an instance suspended inside the encoder callback. */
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
