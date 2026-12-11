/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <app_common.h>
#include <debug.h>
#include <dev_assign_private.h>
#include <el0_app_helpers.h>
#include <industry_standard/pci_tdisp.h>
#include <industry_standard/pcidoe.h>
#include <internal/libspdm_common_lib.h>
#include <internal/libspdm_secured_message_lib.h>
#include <smc-rmi.h>
#include <string.h>

extern const libspdm_secured_message_callbacks_t cma_spdm_sec_msg_cbs;
}

static unsigned char app_heap[HEAP_PAGE_COUNT * GRANULE_SIZE] __aligned(GRANULE_SIZE);
static unsigned char shared_buf[GRANULE_SIZE] __aligned(GRANULE_SIZE);
static unsigned char cached_request[GRANULE_SIZE] __aligned(GRANULE_SIZE);
static unsigned char cached_response[GRANULE_SIZE] __aligned(GRANULE_SIZE);
static struct dev_comm_exit_shared cache_exit;
static unsigned int cache_writes;
static unsigned int cache_yields;
static bool abort_on_yield;

static struct dev_assign_info *info;
static libspdm_context_t *context;
static libspdm_secured_message_context_t *secured;
static unsigned char response[1024];
static unsigned char request[MAX_SPDM_REQUEST_SIZE];
static size_t request_len;

/* Malformed input tests deliberately trigger app error logging. */
extern "C" void rmm_log(const char *fmt, ...)
{
	(void)fmt;
}

/* Supply the instance heap to the production app and its Mbed TLS allocator. */
extern "C" void *get_heap_start(void)
{
	return app_heap;
}

/* Supply the shared parameters used by the app's public entry point. */
extern "C" void *get_shared_mem_start(void)
{
	return shared_buf;
}

/*
 * Model the service's eight-byte NS writes from the granule-aligned app heap.
 * Zero the padding and return the payload's offset in x1 (zero for an empty write).
 */
extern "C" void el0_app_service_call4(unsigned long service,
		unsigned long source, unsigned long offset, unsigned long destination,
		unsigned long length, struct app_service_result *result)
{
	unsigned char *dst = (unsigned char *)destination;
	size_t padding = (length == 0U) ? 0U : offset % 8U;

	UNSIGNED_LONGS_EQUAL(APP_SERVICE_WRITE_TO_NS_BUF, service);
	UNSIGNED_LONGS_EQUAL(APP_SERVICE_RW_NS_BUF_HEAP, source);
	CHECK_TRUE(offset <= sizeof(app_heap));
	CHECK_TRUE(length <= sizeof(app_heap) - offset);
	CHECK_TRUE((destination == (uintptr_t)cached_request) ||
		   (destination == (uintptr_t)cached_response));
	CHECK_TRUE(length <= GRANULE_SIZE - padding);
	(void)memset(dst, 0, round_up(padding + length, 8U));
	(void)memcpy(dst + padding, app_heap + offset, length);
	*result = {};
	result->x1 = padding;
	cache_writes++;
}

extern "C" unsigned long el0_app_service_call(unsigned long service,
		unsigned long source, unsigned long offset, unsigned long destination,
		unsigned long length)
{
	struct app_service_result result;

	el0_app_service_call4(service, source, offset, destination, length, &result);
	return result.x0;
}

/*
 * Capture the exit request, then resume normally or with an abort status.
 * An abort leaves invalid entry parameters to detect reads of the exit layout.
 */
extern "C" void el0_app_yield(void)
{
	struct dev_comm_enter_shared *shared = (struct dev_comm_enter_shared *)shared_buf;

	cache_exit = *(struct dev_comm_exit_shared *)shared_buf;
	cache_yields++;
	if (!abort_on_yield) {
		(void)memset(shared_buf, 0, sizeof(shared_buf));
		return;
	}
	(void)memset(&shared->dev_assign_op_params, 0xff,
		     sizeof(shared->dev_assign_op_params));
	shared->dev_assign_op_params.param_type = DEV_ASSIGN_OP_PARAMS_TDISP;
	shared->rmi_dev_comm_enter.status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
}


/* Start a fresh exchange with a running hash and mark untouched NS bytes with 0xcc. */
static void reset_cache(void)
{
	LONGS_EQUAL(PSA_SUCCESS, psa_hash_abort(&info->psa_hash_op));
	LONGS_EQUAL(PSA_SUCCESS, psa_hash_abort(&info->spdm_cert_chain_hash_op));
	LONGS_EQUAL(PSA_SUCCESS, psa_hash_setup(&info->psa_hash_op, PSA_ALG_SHA_384));
	info->cached_digest_type = CACHE_TYPE_NONE;
	info->cached_digest.len = 0U;
	info->spdm_request_len = 0U;
	info->spdm_cert_chain_len = 0U;
	info->cache_tdisp_if_report = false;
	info->enter_args.req_addr = (uintptr_t)cached_request;
	info->enter_args.resp_addr = (uintptr_t)cached_response;
	(void)memset(&info->exit_args, 0, sizeof(info->exit_args));
	(void)memset(&cache_exit, 0, sizeof(cache_exit));
	(void)memset(cached_request, 0xcc, sizeof(cached_request));
	(void)memset(cached_response, 0xcc, sizeof(cached_response));
	(void)memset(response, 0, sizeof(response));
	(void)memset(request, 0, sizeof(request));
	cache_writes = 0U;
	cache_yields = 0U;
	abort_on_yield = false;
	request_len = 0U;
}

/* Encode a saved request through the production callback, without sending it. */
static void save_request(void)
{
	size_t size = sizeof(cached_request);
	void *message = info->send_recv_buffer;

	LONGS_EQUAL(PSA_SUCCESS, psa_hash_abort(&info->psa_hash_op));
	UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS,
		context->transport_encode_message(context, NULL, false, true,
			request_len, request, &size, &message));
}

/*
 * Encrypt the supplied plaintext with a matching responder session. The
 * transport is deliberately larger than its plaintext, as in the regression.
 */
static libspdm_return_t decode(size_t length, bool encrypted = true)
{
	unsigned char plaintext[sizeof(response) + 64U];
	libspdm_secured_message_context_t responder = *secured;
	void *transport = info->send_recv_buffer;
	size_t transport_size = PRIV_LIBSPDM_SEND_RECV_BUF_SIZE;
	void *message = info->scratch_buffer;
	size_t message_size = PRIV_LIBSPDM_SCRATCH_BUF_SIZE;
	uint32_t *session_id = NULL;
	bool is_app = false;
	libspdm_return_t status;

	CHECK_TRUE(length <= sizeof(response));
	info->is_msg_sspdm = encrypted;
	if (encrypted) {
		/* libspdm writes a cipher header immediately before the plaintext. */
		(void)memcpy(plaintext + 64U, response, length);
		UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS,
			libspdm_encode_secured_message(&responder, info->session_id, false,
				length, plaintext + 64U, &transport_size, transport,
				&cma_spdm_sec_msg_cbs));
		CHECK_TRUE(transport_size > length);
	} else {
		(void)memcpy(transport, response, length);
		transport_size = length;
	}
	status = context->transport_decode_message(context, &session_id, &is_app,
			false, transport_size, transport, &message_size, &message);
	if (cache_yields == 0U) {
		cache_exit.rmi_dev_comm_exit = info->exit_args;
		cache_exit.cached_digest = info->cached_digest;
	}
	return status;
}

/* Malformed responses must fail before publishing or copying cached bytes. */
static void expect_rejected(size_t length, bool encrypted = true)
{
	UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_RECEIVE_FAIL, decode(length, encrypted));
	UNSIGNED_LONGS_EQUAL(0U, cache_writes);
	UNSIGNED_LONGS_EQUAL(0U, cache_yields);
	UNSIGNED_LONGS_EQUAL(0UL, info->exit_args.flags);
	UNSIGNED_LONGS_EQUAL(CACHE_TYPE_NONE, info->cached_digest_type);
}

/* Build a response with records, nonce, opaque data, and optional signature. */
static size_t measurements(bool signed_response, uint8_t version)
{
	spdm_message_header_t *req = (spdm_message_header_t *)request;
	spdm_measurements_response_t *rsp = (spdm_measurements_response_t *)response;
	size_t length = sizeof(*rsp) + 3U + SPDM_NONCE_SIZE;

	req->spdm_version = version;
	req->request_response_code = SPDM_GET_MEASUREMENTS;
	req->param2 = SPDM_GET_MEASUREMENTS_REQUEST_MEASUREMENT_OPERATION_ALL_MEASUREMENTS;
	request_len = sizeof(*req);
	if (signed_response) {
		req->param1 = SPDM_GET_MEASUREMENTS_REQUEST_ATTRIBUTES_GENERATE_SIGNATURE;
		request_len = sizeof(spdm_get_measurements_request_t);
	}
	if (version >= SPDM_MESSAGE_VERSION_13) {
		request_len += SPDM_REQ_CONTEXT_SIZE;
	}
	save_request();
	rsp->header.spdm_version = version;
	rsp->header.request_response_code = SPDM_MEASUREMENTS;
	rsp->number_of_blocks = 1U;
	libspdm_write_uint24(rsp->measurement_record_length, 3U);
	libspdm_write_uint16(response + length, 5U);
	length += sizeof(uint16_t) + 5U;
	if (version >= SPDM_MESSAGE_VERSION_13) {
		length += SPDM_REQ_CONTEXT_SIZE;
	}
	if (signed_response) {
		length += 96U;
	}
	return length;
}

/* Build the PCI-SIG vendor header and an interface report portion. */
static size_t interface_report(uint16_t portion_length)
{
	pci_doe_spdm_vendor_defined_response_t *vdm =
		(pci_doe_spdm_vendor_defined_response_t *)response;
	pci_tdisp_device_interface_report_response_t *report =
		(pci_tdisp_device_interface_report_response_t *)(response + sizeof(*vdm));

	vdm->spdm_header.request_response_code = SPDM_VENDOR_DEFINED_RESPONSE;
	vdm->pci_doe_vendor_header.standard_id = SPDM_STANDARD_ID_PCISIG;
	vdm->pci_doe_vendor_header.vendor_id = SPDM_VENDOR_ID_PCISIG;
	vdm->pci_doe_vendor_header.pci_protocol.protocol_id = PCI_PROTOCOL_ID_TDISP;
	report->header.message_type = PCI_TDISP_DEVICE_INTERFACE_REPORT;
	report->portion_length = portion_length;
	return sizeof(*vdm) + sizeof(*report) + portion_length;
}

/*
 * Exercise the callbacks registered by the real app initialization. Only EL2
 * services are replaced; SPDM encoding, decoding, and hashing use production
 * code. The fixture supplies a deterministic session without a device handshake.
 */
TEST_GROUP(dev_assign_response_tests) {
	/* Initialize the app and an established session with fixed test keys. */
	TEST_SETUP()
	{
		struct dev_assign_params *params = (struct dev_assign_params *)shared_buf;

		(void)memset(app_heap, 0, sizeof(app_heap));
		(void)memset(shared_buf, 0, sizeof(shared_buf));
		params->rmi_hash_algo = RMI_HASH_SHA_384;
		UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS,
			el0_app_entry_func(DEVICE_ASSIGN_APP_FUNC_ID_INIT,
					   sizeof(app_heap), 0UL, 0UL, 0UL));
		info = heap_start_to_dev_assign_info((uintptr_t)app_heap);
		context = (libspdm_context_t *)info->libspdm_ctx;
		context->connection_info.version = SPDM_MESSAGE_VERSION_12 <<
			SPDM_VERSION_NUMBER_SHIFT_BIT;
		context->connection_info.secured_message_version = SECURED_SPDM_VERSION_11 <<
			SPDM_VERSION_NUMBER_SHIFT_BIT;
		context->connection_info.capability.flags = context->local_context.capability.flags;
		context->connection_info.algorithm.base_hash_algo =
			SPDM_ALGORITHMS_BASE_HASH_ALGO_TPM_ALG_SHA_384;
		context->connection_info.algorithm.base_asym_algo =
			SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P384;
		context->connection_info.algorithm.dhe_named_group =
			SPDM_ALGORITHMS_DHE_NAMED_GROUP_SECP_384_R1;
		context->connection_info.algorithm.aead_cipher_suite =
			SPDM_ALGORITHMS_AEAD_CIPHER_SUITE_AES_256_GCM;
		context->connection_info.algorithm.key_schedule =
			SPDM_ALGORITHMS_KEY_SCHEDULE_HMAC_HASH;
		info->session_id = 0x12345678U;
		CHECK_TRUE(libspdm_assign_session_id(context, info->session_id, false) != NULL);
		secured = (libspdm_secured_message_context_t *)
			libspdm_get_secured_message_context_via_session_id(context, info->session_id);
		CHECK_TRUE(secured != NULL);
		libspdm_secured_message_set_session_state(secured,
						LIBSPDM_SESSION_STATE_ESTABLISHED);
		libspdm_secured_message_set_session_type(secured, LIBSPDM_SESSION_TYPE_ENC_MAC);
		reset_cache();
	}

	/* Release pending hashes before destroying the app's private allocator. */
	TEST_TEARDOWN()
	{
		LONGS_EQUAL(PSA_SUCCESS, psa_hash_abort(&info->psa_hash_op));
		LONGS_EQUAL(PSA_SUCCESS, psa_hash_abort(&info->spdm_cert_chain_hash_op));
		UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS,
			el0_app_entry_func(DEVICE_ASSIGN_APP_FUNC_ID_DEINIT, 0UL, 0UL, 0UL, 0UL));
		mbedtls_memory_buffer_alloc_free();
	}
};

/*
 * TC1: Reject incomplete SPDM headers in both transport forms.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Validate the decoded plaintext length even when the encrypted transport
 *   is large enough to contain an SPDM header.
 *
 * Method:
 *   Use the fixture's established ENC_MAC session. For each plaintext length
 *   from 0 to 3 bytes, reset the cache state and invoke the decode callback
 *   with both unsecured and encrypted responses.
 *
 * Expected results:
 *   Every decode returns LIBSPDM_STATUS_RECEIVE_FAIL. No cache writes or
 *   yields occur, exit flags remain zero, and cached_digest_type remains
 *   CACHE_TYPE_NONE.
 */
TEST(dev_assign_response_tests, short_spdm_headers)
{
	for (unsigned int encrypted = 0U; encrypted < 2U; encrypted++) {
		for (size_t length = 0U; length < sizeof(spdm_message_header_t); length++) {
			reset_cache();
			expect_rejected(length, encrypted != 0U);
		}
	}
}

/*
 * TC2: Reject incomplete secured-message headers.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Reject a secured message before accessing an incomplete session-ID field.
 *
 * Method:
 *   Mark the incoming message as secured and invoke the decode callback
 *   directly with transport lengths from 0 through
 *   sizeof(spdm_secured_message_a_data_header1_t) - 1.
 *
 * Expected results:
 *   Every decode returns LIBSPDM_STATUS_RECEIVE_FAIL, and no cache writes occur.
 */
TEST(dev_assign_response_tests, short_secured_headers)
{
	for (size_t length = 0U; length < sizeof(spdm_secured_message_a_data_header1_t);
	     length++) {
		uint32_t *session_id = NULL;
		bool is_app = false;
		void *message = info->scratch_buffer;
		size_t message_size = PRIV_LIBSPDM_SCRATCH_BUF_SIZE;

		info->is_msg_sspdm = true;
		UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_RECEIVE_FAIL,
			context->transport_decode_message(context, &session_id, &is_app, false,
				length, response, &message_size, &message));
	}
	UNSIGNED_LONGS_EQUAL(0U, cache_writes);
}

/*
 * TC3: Reject incomplete outgoing SPDM headers.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_encode_message callback it registers.
 *
 * Aim:
 *   Reject an outgoing request before accessing an incomplete SPDM header.
 *
 * Method:
 *   Invoke the encode callback with no session and request lengths from
 *   0 to 3 bytes, using the app's send/receive buffer for transport output.
 *
 * Expected results:
 *   Every encode returns LIBSPDM_STATUS_INVALID_PARAMETER, and
 *   spdm_request_len remains zero.
 */
TEST(dev_assign_response_tests, short_request_headers)
{
	for (size_t length = 0U; length < sizeof(spdm_message_header_t); length++) {
		void *transport = info->send_recv_buffer;
		size_t transport_size = PRIV_LIBSPDM_SEND_RECV_BUF_SIZE;

		UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_INVALID_PARAMETER,
			context->transport_encode_message(context, NULL, false, true,
				length, request, &transport_size, &transport));
	}
	UNSIGNED_LONGS_EQUAL(0U, info->spdm_request_len);
}

/*
 * TC4: Validate the fixed fields and declared entries of VERSION responses.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Require the VERSION response to contain every declared version entry
 *   before publishing cache metadata.
 *
 * Method:
 *   Declare one version entry and decode unsecured responses with lengths
 *   from four bytes through the fixed response size plus one version entry.
 *   Reset cache state before each decode.
 *
 * Expected results:
 *   Truncated responses return LIBSPDM_STATUS_RECEIVE_FAIL without cache
 *   writes or yields; exit flags stay zero and the digest type stays
 *   CACHE_TYPE_NONE.
 *   The complete response returns LIBSPDM_STATUS_SUCCESS and reports the
 *   fixed response size plus one entry as cache_rsp_len.
 */
TEST(dev_assign_response_tests, version_lengths)
{
	const size_t complete = sizeof(spdm_version_response_t) + sizeof(spdm_version_number_t);

	for (size_t length = sizeof(spdm_message_header_t); length <= complete; length++) {
		spdm_version_response_t *rsp = (spdm_version_response_t *)response;

		reset_cache();
		rsp->header.request_response_code = SPDM_VERSION;
		rsp->version_number_entry_count = 1U;
		if (length < complete) {
			expect_rejected(length, false);
		} else {
			UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(length, false));
			UNSIGNED_LONGS_EQUAL(complete, cache_exit.rmi_dev_comm_exit.cache_rsp_len);
		}
	}
}

/*
 * TC5: Require the full SPDM 1.2 CAPABILITIES response layout.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Include both transfer-size fields when validating the response length.
 *
 * Method:
 *   Decode unsecured CAPABILITIES responses with lengths from four bytes
 *   through sizeof(spdm_capabilities_response_t), resetting cache state
 *   before each decode.
 *
 * Expected results:
 *   Short responses return LIBSPDM_STATUS_RECEIVE_FAIL without cache writes
 *   or yields; exit flags stay zero and the digest type stays CACHE_TYPE_NONE.
 *   The full response returns LIBSPDM_STATUS_SUCCESS with cache_rsp_len equal to
 *   sizeof(spdm_capabilities_response_t).
 */
TEST(dev_assign_response_tests, capabilities_lengths)
{
	for (size_t length = sizeof(spdm_message_header_t);
	     length <= sizeof(spdm_capabilities_response_t); length++) {
		reset_cache();
		((spdm_message_header_t *)response)->request_response_code = SPDM_CAPABILITIES;
		if (length < sizeof(spdm_capabilities_response_t)) {
			expect_rejected(length, false);
		} else {
			UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(length, false));
			UNSIGNED_LONGS_EQUAL(length, cache_exit.rmi_dev_comm_exit.cache_rsp_len);
		}
	}
}

/*
 * TC6: Validate the declared ALGORITHMS response length.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Require the fixed header and all bytes declared by the length field.
 *
 * Method:
 *   Declare sizeof(spdm_algorithms_response_t) + 12 bytes and decode unsecured
 *   buffers from four bytes through that length. Reset cache state for each
 *   decode. Also supply a full buffer with a declared length one byte smaller
 *   than sizeof(spdm_algorithms_response_t).
 *
 * Expected results:
 *   Truncated buffers and the undersized declared length return
 *   LIBSPDM_STATUS_RECEIVE_FAIL without cache writes or yields; exit flags
 *   stay zero and the digest type stays CACHE_TYPE_NONE. The complete response
 *   returns LIBSPDM_STATUS_SUCCESS with cache_rsp_len equal to the declared
 *   length.
 */
TEST(dev_assign_response_tests, algorithms_lengths)
{
	const size_t complete = sizeof(spdm_algorithms_response_t) + 12U;

	for (size_t length = sizeof(spdm_message_header_t); length <= complete; length++) {
		spdm_algorithms_response_t *rsp = (spdm_algorithms_response_t *)response;

		reset_cache();
		rsp->header.request_response_code = SPDM_ALGORITHMS;
		rsp->length = (uint16_t)complete;
		if (length < complete) {
			expect_rejected(length, false);
		} else {
			UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(length, false));
			UNSIGNED_LONGS_EQUAL(complete, cache_exit.rmi_dev_comm_exit.cache_rsp_len);
		}
	}
	reset_cache();
	((spdm_algorithms_response_t *)response)->header.request_response_code = SPDM_ALGORITHMS;
	((spdm_algorithms_response_t *)response)->length = sizeof(spdm_algorithms_response_t) - 1U;
	expect_rejected(complete, false);
}

/*
 * TC7: Validate CERTIFICATE portions against the decoded plaintext length.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Prevent encrypted transport overhead from satisfying certificate length
 *   checks, and reject a complete chain with no certificate bytes to cache.
 *
 * Method:
 *   Build a first portion containing spdm_cert_chain_t, a 48-byte root hash
 *   and three certificate bytes. Encrypt and decode each prefix from four
 *   bytes through the full response, resetting cache state each time. Also
 *   decode a portion containing only the chain header and root hash.
 *
 * Expected results:
 *   The complete response returns LIBSPDM_STATUS_SUCCESS, performs one cache
 *   write and reports three cached bytes. Truncated responses and the portion
 *   without certificate bytes return LIBSPDM_STATUS_RECEIVE_FAIL with no
 *   cache writes or yields, zero exit flags and digest type CACHE_TYPE_NONE.
 */
TEST(dev_assign_response_tests, certificate_plaintext_lengths)
{
	const size_t chain_header = sizeof(spdm_cert_chain_t) + 48U;
	const size_t complete = sizeof(spdm_certificate_response_t) + chain_header + 3U;

	for (size_t length = sizeof(spdm_message_header_t); length <= complete; length++) {
		spdm_certificate_response_t *rsp = (spdm_certificate_response_t *)response;

		reset_cache();
		rsp->header.request_response_code = SPDM_CERTIFICATE;
		rsp->portion_length = (uint16_t)(chain_header + 3U);
		if (length < complete) {
			expect_rejected(length);
		} else {
			UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(length));
			UNSIGNED_LONGS_EQUAL(3U, cache_exit.rmi_dev_comm_exit.cache_rsp_len);
			UNSIGNED_LONGS_EQUAL(1U, cache_writes);
		}
	}
	reset_cache();
	((spdm_certificate_response_t *)response)->header.request_response_code = SPDM_CERTIFICATE;
	((spdm_certificate_response_t *)response)->portion_length = (uint16_t)chain_header;
	expect_rejected(sizeof(spdm_certificate_response_t) + chain_header);
}

/*
 * TC8: Validate TDISP interface-report headers and portion length.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_decode_message callback it registers.
 *
 * Aim:
 *   Require complete vendor, TDISP and report headers and a nonempty report
 *   portion within the decoded plaintext.
 *
 * Method:
 *   Build a PCI-SIG TDISP interface-report response with an eight-byte portion.
 *   Encrypt and decode each prefix from four bytes through the full response,
 *   resetting cache state each time. Also decode a zero-length portion.
 *
 * Expected results:
 *   The full response returns LIBSPDM_STATUS_SUCCESS, performs one cache write
 *   and reports eight cached bytes. Truncated responses and the empty portion
 *   return LIBSPDM_STATUS_RECEIVE_FAIL with no cache writes or yields, zero
 *   exit flags and digest type CACHE_TYPE_NONE. Truncation leaves
 *   cache_tdisp_if_report false.
 */
TEST(dev_assign_response_tests, interface_report_plaintext_lengths)
{
	const size_t complete = interface_report(8U);

	for (size_t length = sizeof(spdm_message_header_t); length <= complete; length++) {
		reset_cache();
		(void)interface_report(8U);
		if (length < complete) {
			expect_rejected(length);
			CHECK_FALSE(info->cache_tdisp_if_report);
		} else {
			UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(length));
			UNSIGNED_LONGS_EQUAL(8U, cache_exit.rmi_dev_comm_exit.cache_rsp_len);
			UNSIGNED_LONGS_EQUAL(1U, cache_writes);
		}
	}
	reset_cache();
	expect_rejected(interface_report(0U));
}

/*
 * TC9: Reject truncated signed and unsigned MEASUREMENTS responses.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_encode_message and
 *   transport_decode_message callbacks it registers.
 *
 * Aim:
 *   Require all response fields selected by the saved request's version
 *   and signature attribute.
 *
 * Method:
 *   For SPDM 1.2 and 1.3, save GET_MEASUREMENTS requests with and without
 *   signatures. Build responses with three record bytes, a 32-byte nonce,
 *   five opaque bytes, RequesterContext for 1.3 and a 96-byte signature when
 *   requested. Encrypt and decode every prefix from four bytes to one byte
 *   short of completion, resetting cache state and saving the request again.
 *
 * Expected results:
 *   Every decode returns LIBSPDM_STATUS_RECEIVE_FAIL. No cache writes or
 *   yields occur, exit flags remain zero, and cached_digest_type remains
 *   CACHE_TYPE_NONE.
 */
TEST(dev_assign_response_tests, measurements_truncated)
{
	for (uint8_t version = SPDM_MESSAGE_VERSION_12; version <= SPDM_MESSAGE_VERSION_13;
	     version++) {
		for (unsigned int sign = 0U; sign < 2U; sign++) {
			size_t complete;

			reset_cache();
			complete = measurements(sign != 0U, version);
			for (size_t length = sizeof(spdm_message_header_t); length < complete;
			     length++) {
				reset_cache();
				(void)measurements(sign != 0U, version);
				expect_rejected(length);
			}
		}
	}
}

/*
 * Check the host-visible offset and payload, the zero padding in the first
 * and last eight-byte writes, and the sentinel just beyond the written span.
 */
static void check_cached_message(const unsigned char *cached, size_t reported_offset,
				 size_t expected_offset, const unsigned char *message, size_t len)
{
	const unsigned char zeros[8] = {};
	size_t end = expected_offset + len;
	const size_t aligned_end = round_up(end, 8U);

	UNSIGNED_LONGS_EQUAL(expected_offset, reported_offset);
	MEMCMP_EQUAL(zeros, cached, expected_offset);
	MEMCMP_EQUAL(message, cached + reported_offset, len);
	MEMCMP_EQUAL(zeros, cached + end, aligned_end - end);
	UNSIGNED_LONGS_EQUAL(0xccU, cached[aligned_end]);
}

/*
 * TC10: Cache and hash only the complete MEASUREMENTS exchange.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_encode_message and
 *   transport_decode_message callbacks it registers.
 *
 * Aim:
 *   Exclude trailing plaintext bytes from the cached response and transcript
 *   digest for SPDM 1.2 and 1.3 responses, with and without signatures.
 *
 * Method:
 *   Save each request and build a response with three record bytes, a 32-byte
 *   nonce, five opaque bytes and the applicable context and signature fields.
 *   Compute a reference SHA-384 digest of the request and complete response.
 *   Append zero through seven bytes of 0xa5, then encrypt and decode. The
 *   decrypted response starts after a two-byte cipher header in aligned
 *   scratch memory. Prefill both NS buffers with 0xcc before each exchange.
 *
 * Expected results:
 *   Every decode returns LIBSPDM_STATUS_SUCCESS with exactly two cache writes
 *   and one yield. The reported response offset is two and the request offset
 *   matches the saved request's alignment modulo eight. Each reported range
 *   contains the complete message, with zero padding out to the enclosing
 *   eight-byte boundaries and 0xcc in the next byte. The digest length and
 *   value match the reference SHA-384 digest.
 */
TEST(dev_assign_response_tests, measurements_cache_exact_response)
{
	const size_t response_offset = sizeof(spdm_secured_message_cipher_header_t);
	const size_t request_offset = (uintptr_t)info->spdm_request % 8U;
	const struct rmi_dev_comm_exit *exit_args = &cache_exit.rmi_dev_comm_exit;

	for (uint8_t version = SPDM_MESSAGE_VERSION_12; version <= SPDM_MESSAGE_VERSION_13;
	     version++) {
		for (unsigned int sign = 0U; sign < 2U; sign++) {
			for (size_t padding = 0U; padding < 8U; padding++) {
				unsigned char transcript[sizeof(request) + sizeof(response)];
				unsigned char digest[48];
				size_t digest_len;
				size_t complete;

				reset_cache();
				complete = measurements(sign != 0U, version);
				(void)memcpy(transcript, request, request_len);
				(void)memcpy(transcript + request_len, response, complete);
				LONGS_EQUAL(PSA_SUCCESS, psa_hash_compute(PSA_ALG_SHA_384, transcript,
					request_len + complete, digest, sizeof(digest), &digest_len));
				(void)memset(response + complete, 0xa5, padding);
				UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(complete + padding));
				UNSIGNED_LONGS_EQUAL(complete, exit_args->cache_rsp_len);
				UNSIGNED_LONGS_EQUAL(request_len, exit_args->cache_req_len);
				UNSIGNED_LONGS_EQUAL(2U, cache_writes);
				UNSIGNED_LONGS_EQUAL(1U, cache_yields);
				check_cached_message(cached_response, exit_args->cache_rsp_offset,
						     response_offset, response, complete);
				check_cached_message(cached_request, exit_args->cache_req_offset,
						     request_offset, request, request_len);
				UNSIGNED_LONGS_EQUAL(digest_len, cache_exit.cached_digest.len);
				MEMCMP_EQUAL(digest, cache_exit.cached_digest.value, digest_len);
			}
		}
	}
}

/*
 * TC11: Reject invalid MEASUREMENTS lengths and saved-request metadata.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the transport_encode_message and
 *   transport_decode_message callbacks it registers.
 *
 * Aim:
 *   Reject impossible response lengths and missing or inconsistent request
 *   metadata before publishing cached data.
 *
 * Method:
 *   For each case, reset cache state, save a signed SPDM 1.2 GET_MEASUREMENTS
 *   request and build its response. Independently set the record length to
 *   0xffffff, set the opaque length to SPDM_MAX_OPAQUE_DATA_SIZE + 1, clear
 *   spdm_request_len, change the saved request code to SPDM_GET_VERSION, or
 *   change the response version to 1.3. Encrypt and decode the full response.
 *
 * Expected results:
 *   Every decode returns LIBSPDM_STATUS_RECEIVE_FAIL. No cache writes or
 *   yields occur, exit flags remain zero, and cached_digest_type remains
 *   CACHE_TYPE_NONE.
 */
TEST(dev_assign_response_tests, measurements_invalid_fields)
{
	for (unsigned int invalid = 0U; invalid < 5U; invalid++) {
		spdm_measurements_response_t *rsp = (spdm_measurements_response_t *)response;
		size_t complete;

		reset_cache();
		complete = measurements(true, SPDM_MESSAGE_VERSION_12);
		switch (invalid) {
		case 0U:
			libspdm_write_uint24(rsp->measurement_record_length, 0xffffffU);
			break;
		case 1U:
			libspdm_write_uint16(response + sizeof(*rsp) + 3U + SPDM_NONCE_SIZE,
				SPDM_MAX_OPAQUE_DATA_SIZE + 1U);
			break;
		case 2U:
			info->spdm_request_len = 0U;
			break;
		case 3U:
			((spdm_message_header_t *)info->spdm_request)->request_response_code =
				SPDM_GET_VERSION;
			break;
		default:
			rsp->header.spdm_version = SPDM_MESSAGE_VERSION_13;
			break;
		}
		expect_rejected(complete);
	}
}

/*
 * TC12: Preserve private operation parameters when an error resumes a yield.
 *
 * Public APIs tested:
 *   el0_app_entry_func() and the send_message callback it registers.
 *
 * Aim:
 *   Unwind an aborted exchange without interpreting stale shared output as
 *   entry parameters or reading invalid boolean representations.
 *
 * Method:
 *   Seed private TDISP parameters with TDI 0x1234, a valid input nonce filled
 *   with 0x5a, and nonce_is_output false. Send eight bytes, then resume the
 *   yield with ERROR and a shared TDISP parameter payload filled with 0xff.
 *
 * Expected results:
 *   One copyout and one yield occur. The send returns LIBSPDM_STATUS_SEND_FAIL,
 *   the saved status is ERROR, exit flags are cleared, and private operation
 *   parameters are unchanged. UBSAN reports no invalid boolean load.
 */
TEST(dev_assign_response_tests, abort_preserves_operation_params)
{
	struct dev_assign_op_params saved;

	info->dev_assign_op_params.param_type = DEV_ASSIGN_OP_PARAMS_TDISP;
	info->dev_assign_op_params.tdisp_params.tdi_id = 0x1234U;
	info->dev_assign_op_params.tdisp_params.nonce_ptr_is_valid = true;
	info->dev_assign_op_params.tdisp_params.nonce_is_output = false;
	(void)memset(info->dev_assign_op_params.tdisp_params.start_interface_nonce_buffer,
		     0x5a, RDEV_START_INTERFACE_NONCE_SIZE);
	saved = info->dev_assign_op_params;
	(void)memset(info->send_recv_buffer, 0xa5, 8U);
	abort_on_yield = true;

	UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SEND_FAIL,
		context->send_message(context, 8U, info->send_recv_buffer, 10UL));
	UNSIGNED_LONGS_EQUAL(1U, cache_writes);
	UNSIGNED_LONGS_EQUAL(1U, cache_yields);
	UNSIGNED_LONGS_EQUAL(RMI_DEV_COMM_ENTER_STATUS_ERROR, info->enter_args.status);
	UNSIGNED_LONGS_EQUAL(0UL, info->exit_args.flags);
	MEMCMP_EQUAL(&saved, &info->dev_assign_op_params, sizeof(saved));
}

/*
 * TC13: Import a fresh START nonce after a previous LOCK.
 *
 * Public APIs tested:
 *   el0_app_entry_func().
 *
 * Aim:
 *   A new TDISP START must consume its supplied nonce even if the previous
 *   command marked its nonce as output.
 *
 * Method:
 *   Leave the shared and private output flags set. Supply a nonce filled
 *   with 0x5a and enter START with the fixture's root port unconfigured.
 *
 * Expected results:
 *   START returns a device error while enabling TDISP. Its private nonce
 *   matches the supplied bytes and the returned output flag is clear.
 */
TEST(dev_assign_response_tests, start_imports_input_nonce)
{
	struct dev_comm_enter_shared *entry = (struct dev_comm_enter_shared *)shared_buf;
	struct dev_comm_exit_shared *exit_args = (struct dev_comm_exit_shared *)shared_buf;
	struct dev_assign_tdisp_params *params = &entry->dev_assign_op_params.tdisp_params;
	uint8_t nonce[RDEV_START_INTERFACE_NONCE_SIZE];

	(void)memset(nonce, 0x5a, sizeof(nonce));
	entry->rmi_dev_comm_enter.status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	entry->dev_assign_op_params.param_type = DEV_ASSIGN_OP_PARAMS_TDISP;
	params->nonce_ptr_is_valid = true;
	params->nonce_is_output = true;
	(void)memcpy(params->start_interface_nonce_buffer, nonce, sizeof(nonce));
	info->dev_assign_op_params.tdisp_params.nonce_is_output = true;

	UNSIGNED_LONGS_EQUAL(INT_TO_ULONG(DEV_ASSIGN_STATUS_DEVICE_ERROR),
		el0_app_entry_func(DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_START, 0UL, 0UL, 0UL, 0UL));
	MEMCMP_EQUAL(nonce, info->dev_assign_op_params.tdisp_params.start_interface_nonce_buffer,
		     sizeof(nonce));
	CHECK_FALSE(exit_args->dev_assign_op_params.tdisp_params.nonce_is_output);
}

/*
 * TC14: Preserve a generated LOCK nonce across a normal SPDM yield.
 *
 * Public APIs tested:
 *   The send_message callback registered by el0_app_entry_func().
 *
 * Aim:
 *   Keep the generated nonce available while LOCK checks the interface state.
 *
 * Method:
 *   Mark a private nonce filled with 0x5a as output. Send eight bytes and
 *   resume with the fixture's cleared shared entry page.
 *
 * Expected results:
 *   The send succeeds and yields once. Both the captured exit and the private
 *   state after resume contain the generated nonce marked as TDISP output.
 */
TEST(dev_assign_response_tests, resume_preserves_output_nonce)
{
	struct dev_assign_op_params *params = &info->dev_assign_op_params;
	const struct dev_assign_op_params *exit_params = &cache_exit.dev_assign_op_params;
	uint8_t nonce[RDEV_START_INTERFACE_NONCE_SIZE];

	(void)memset(nonce, 0x5a, sizeof(nonce));
	params->param_type = DEV_ASSIGN_OP_PARAMS_TDISP;
	params->tdisp_params.nonce_ptr_is_valid = true;
	params->tdisp_params.nonce_is_output = true;
	(void)memcpy(params->tdisp_params.start_interface_nonce_buffer, nonce, sizeof(nonce));

	UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS,
		context->send_message(context, 8U, info->send_recv_buffer, 10UL));
	UNSIGNED_LONGS_EQUAL(1U, cache_yields);
	LONGS_EQUAL(DEV_ASSIGN_OP_PARAMS_TDISP, exit_params->param_type);
	CHECK_TRUE(exit_params->tdisp_params.nonce_is_output);
	MEMCMP_EQUAL(nonce, exit_params->tdisp_params.start_interface_nonce_buffer, sizeof(nonce));
	LONGS_EQUAL(DEV_ASSIGN_OP_PARAMS_TDISP, params->param_type);
	CHECK_TRUE(params->tdisp_params.nonce_is_output);
	MEMCMP_EQUAL(nonce, params->tdisp_params.start_interface_nonce_buffer, sizeof(nonce));
}

/* Accept only the unsecured GET_VERSION request that resets the connection. */
static libspdm_return_t expect_get_version(void *, size_t size, const void *message, uint64_t)
{
	const spdm_get_version_request_t expected = {
		{ SPDM_MESSAGE_VERSION_10, SPDM_GET_VERSION, 0U, 0U }
	};

	UNSIGNED_LONGS_EQUAL(sizeof(expected), size);
	MEMCMP_EQUAL(&expected, message, size);
	UNSIGNED_LONGS_EQUAL(0U, info->session_id);
	return LIBSPDM_STATUS_SUCCESS;
}

/* Reply to GET_VERSION with the single version supported by the DA app. */
static libspdm_return_t reply_version(void *, size_t *size, void **message, uint64_t)
{
	spdm_version_response_t rsp = {};
	spdm_version_number_t version = CMA_SPDM_VERSION << SPDM_VERSION_NUMBER_SHIFT_BIT;

	rsp.header.spdm_version = SPDM_MESSAGE_VERSION_10;
	rsp.header.request_response_code = SPDM_VERSION;
	rsp.version_number_entry_count = 1U;
	CHECK_TRUE(*size >= sizeof(rsp) + sizeof(version));
	(void)memcpy(*message, &rsp, sizeof(rsp));
	libspdm_write_uint16((uint8_t *)*message + sizeof(rsp), version);
	*size = sizeof(rsp) + sizeof(version);
	return LIBSPDM_STATUS_SUCCESS;
}

/*
 * TC15: Stop a connection after libspdm discards the secure session.
 *
 * Public APIs tested:
 *   el0_app_entry_func() with DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION.
 *
 * Aim:
 *   A stale app session ID must allow an ordinary successful connection reset.
 *
 * Method:
 *   Free session 0x12345678 in the negotiated libspdm context while leaving the
 *   app's ID intact. Invoke STOP and answer GET_VERSION with SPDM version 1.2.
 *
 * Expected results:
 *   The app clears the ID before sending GET_VERSION. STOP returns success,
 *   and the connection reaches AFTER_VERSION with the cached ID still zero.
 */
TEST(dev_assign_response_tests, stop_after_discarded_session)
{
	struct dev_comm_enter_shared *entry = (struct dev_comm_enter_shared *)shared_buf;

	context->connection_info.connection_state = LIBSPDM_CONNECTION_STATE_NEGOTIATED;
	libspdm_free_session_id(context, info->session_id);
	libspdm_register_device_io_func(context, expect_get_version, reply_version);
	entry->rmi_dev_comm_enter.req_addr = (uintptr_t)cached_request;

	UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS,
		el0_app_entry_func(DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION, 0UL, 0UL, 0UL, 0UL));
	UNSIGNED_LONGS_EQUAL(LIBSPDM_CONNECTION_STATE_AFTER_VERSION,
			     context->connection_info.connection_state);
	UNSIGNED_LONGS_EQUAL(0U, info->session_id);
}

/*
 * Submit the shared key parameters through the app entry point and return
 * its register-sized status code.
 */
static unsigned long set_public_key(void)
{
	return el0_app_entry_func(DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY, 0UL, 0UL, 0UL, 0UL);
}

static const unsigned long key_input_error = (unsigned long)DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR;

/*
 * TC15: Reject empty, off-by-one, cross-algorithm, and oversized key lengths.
 *
 * Public APIs tested:
 *   el0_app_entry_func() with DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY.
 *
 * Aim:
 *   Ensure each supported signature algorithm accepts only its exact public
 *   key length.
 *
 * Method:
 *   Select ECDSA-256, ECDSA-384, and RSA-3072 in turn. For each:
 *    - submit zero,
 *    - one,
 *    - off-by-one,
 *    - other algorithms' valid lengths,
 *    - and oversized lengths.
 *   Skipping the selected algorithm's valid length.
 *
 * Expected results:
 *   Every call returns DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR, and the public
 *   key context remains uninitialised.
 */
TEST(dev_assign_response_tests, public_key_rejects_wrong_lengths)
{
	struct public_key_params *params = (struct public_key_params *)shared_buf;
	const struct {
		uint32_t algorithm;
		unsigned long length;
	} cases[] = {
		{ SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P256,
		  RMI_ALGORITHM_ECDSA_P256_LEN },
		{ SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P384,
		  RMI_ALGORITHM_ECDSA_P384_LEN },
		{ SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_RSASSA_3072,
		  RMI_ALGORITHM_RSASSA_3072_LEN },
	};

	for (const auto test_case : cases) {
		context->connection_info.algorithm.base_asym_algo = test_case.algorithm;
		params->metadata_len =
			(test_case.length == RMI_ALGORITHM_RSASSA_3072_LEN) ? 1U : 0U;
		params->metadata[0] = 3U;
		for (unsigned long length : { 0UL, 1UL,
					      test_case.length - 1UL,
					      test_case.length + 1UL,
					      (unsigned long)RMI_ALGORITHM_ECDSA_P256_LEN,
					      (unsigned long)RMI_ALGORITHM_ECDSA_P384_LEN,
					      (unsigned long)RMI_ALGORITHM_RSASSA_3072_LEN,
					      (unsigned long)PUBKEY_PARAM_KEY_LEN_MAX + 1UL,
					      ULONG_MAX }) {
			if (length == test_case.length) {
				continue;
			}
			params->key_len = length;
			UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
			UNSIGNED_LONGS_EQUAL(0U, info->pk_ctx.sig_algo);
		}
	}
}

/*
 * TC16: Validate ECDSA public points and metadata on both supported curves.
 *
 * Public APIs tested:
 *   el0_app_entry_func() with DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY.
 *
 * Aim:
 *   Accept valid P-256 and P-384 points only with empty metadata.
 *
 * Method:
 *   Submit (0, 0), then each curve's uncompressed generator with one byte of
 *   metadata, then with zero metadata bytes.
 *
 * Expected results:
 *   The first two calls return a key validation error. The last succeeds and
 *   records the installed algorithm for teardown.
 */
TEST(dev_assign_response_tests, public_key_accepts_ec_lengths)
{
	struct public_key_params *params = (struct public_key_params *)shared_buf;
	const struct {
		uint32_t algorithm;
		mbedtls_ecp_group_id group_id;
		unsigned long length;
	} cases[] = {
		{ SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P256,
		  MBEDTLS_ECP_DP_SECP256R1, RMI_ALGORITHM_ECDSA_P256_LEN },
		{ SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P384,
		  MBEDTLS_ECP_DP_SECP384R1, RMI_ALGORITHM_ECDSA_P384_LEN },
	};

	for (const auto test_case : cases) {
		mbedtls_ecp_group group;
		size_t written = 0U;

		context->connection_info.algorithm.base_asym_algo = test_case.algorithm;
		params->key_len = test_case.length;
		params->metadata_len = 0UL;
		(void)memset(params->key, 0, params->key_len);
		params->key[0] = 0x04U;
		UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());

		mbedtls_ecp_group_init(&group);
		LONGS_EQUAL(0, mbedtls_ecp_group_load(&group, test_case.group_id));
		LONGS_EQUAL(0, mbedtls_ecp_point_write_binary(&group, &group.G,
			MBEDTLS_ECP_PF_UNCOMPRESSED, &written, params->key,
			sizeof(params->key)));
		mbedtls_ecp_group_free(&group);
		UNSIGNED_LONGS_EQUAL(test_case.length, written);
		params->metadata_len = 1UL;
		UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
		params->metadata_len = 0UL;
		UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, set_public_key());
		UNSIGNED_LONGS_EQUAL(test_case.algorithm, info->pk_ctx.sig_algo);
		dev_assign_unset_pubkey(info);
	}
}

/* Put a 3072-bit modulus and exponent 65537 in the shared input page. */
static void prepare_rsa_key(struct public_key_params *params)
{
	(void)memset(params->key, 0xff, RMI_ALGORITHM_RSASSA_3072_LEN);
	params->key_len = RMI_ALGORITHM_RSASSA_3072_LEN;
	params->metadata[0] = 0x01U;
	params->metadata[1] = 0x00U;
	params->metadata[2] = 0x01U;
	params->metadata_len = 3UL;
}

/*
 * TC17: Validate the RSA modulus and public exponent.
 *
 * Public APIs tested:
 *   el0_app_entry_func() with DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY.
 *
 * Aim:
 *   Check RSA-3072 key material before installing the key.
 *
 * Method:
 *   Submit empty and oversized metadata, exponent 65536, and a 3071-bit
 *   modulus in a 384-byte buffer. Then submit a 3072-bit modulus with 65537.
 *
 * Expected results:
 *   Each malformed input returns a key validation error. The final call succeeds.
 */
TEST(dev_assign_response_tests, public_key_validates_rsa_parameters)
{
	struct public_key_params *params = (struct public_key_params *)shared_buf;
	const uint32_t rsa = SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_RSASSA_3072;

	context->connection_info.algorithm.base_asym_algo = rsa;
	prepare_rsa_key(params);
	params->metadata_len = 0UL;
	UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
	params->metadata_len = sizeof(params->metadata) + 1UL;
	UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
	params->metadata_len = 3UL;
	params->metadata[2] = 0U;
	UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
	params->metadata[2] = 1U;
	params->key[0] = 0x7fU;
	UNSIGNED_LONGS_EQUAL(key_input_error, set_public_key());
	params->key[0] = 0xffU;
	UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, set_public_key());
	UNSIGNED_LONGS_EQUAL(rsa, info->pk_ctx.sig_algo);
	dev_assign_unset_pubkey(info);
}

/*
 * TC18: Retry a failed key install on the negotiated connection.
 *
 * Public APIs tested:
 *   el0_app_entry_func() with DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY.
 *
 * Aim:
 *   Preserve the connection algorithm when rolling back an imported key.
 *
 * Method:
 *   Select RSA-3072, decode a P-256 ALGORITHMS message without renegotiation,
 *   and attempt to install an RSA key with PSA_ALG_NONE as the digest algorithm.
 *   Restore SHA-384 and resubmit the same key.
 *
 * Expected results:
 *   The failed digest returns a device error and clears the registered key.
 *   The retry succeeds with RSA-3072 and returns a 48-byte digest.
 */
TEST(dev_assign_response_tests, public_key_retries_after_digest_failure)
{
	const uint32_t rsa = SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_RSASSA_3072;
	spdm_algorithms_response_t *rsp = (spdm_algorithms_response_t *)response;
	const struct dev_set_pubkey_exit_shared *result =
		(const struct dev_set_pubkey_exit_shared *)shared_buf;
	const auto *slot = &context->connection_info.peer_used_cert_chain[info->cert_slot_id];

	context->connection_info.algorithm.base_asym_algo = rsa;
	rsp->header.request_response_code = SPDM_ALGORITHMS;
	rsp->length = sizeof(*rsp);
	rsp->base_asym_sel = SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P256;
	UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(sizeof(*rsp), false));

	prepare_rsa_key((struct public_key_params *)shared_buf);
	info->psa_hash_algo = PSA_ALG_NONE;
	UNSIGNED_LONGS_EQUAL((unsigned long)DEV_ASSIGN_STATUS_DEVICE_ERROR, set_public_key());
	UNSIGNED_LONGS_EQUAL(0U, info->pk_ctx.sig_algo);
	POINTERS_EQUAL(NULL, slot->leaf_cert_public_key);
	info->psa_hash_algo = PSA_ALG_SHA_384;
	UNSIGNED_LONGS_EQUAL(DEV_ASSIGN_STATUS_SUCCESS, set_public_key());
	UNSIGNED_LONGS_EQUAL(rsa, info->pk_ctx.sig_algo);
	UNSIGNED_LONGS_EQUAL(48U, result->pubkey_digest.len);
	dev_assign_unset_pubkey(info);
}

/*
 * TC19: Retrieve certificates with a split SPDM chain prefix.
 *
 * Public APIs tested:
 *   The transport_decode_message callback registered by el0_app_entry_func().
 *
 * Aim:
 *   Include the chain header and root hash in the SPDM digest while excluding
 *   them from the host's cached identity and its digest.
 *
 * Method:
 *   Split a SHA-384 chain with three certificate bytes after each of the first
 *   1 through 52 prefix bytes. Decode both portions as unsecured responses and
 *   compare both digests against one-shot hashes.
 *
 * Expected results:
 *   Both portions succeed. The first requests no caching. The final cache
 *   range contains exactly the three certificate bytes and both digests match.
 */
TEST(dev_assign_response_tests, certificate_split_prefix)
{
	const size_t prefix_len = sizeof(spdm_cert_chain_t) + 48U;
	unsigned char chain[prefix_len + 3U];
	unsigned char chain_digest[48], cert_digest[48];
	size_t chain_digest_len, cert_digest_len;
	spdm_certificate_response_t *rsp = (spdm_certificate_response_t *)response;

	for (size_t i = 0U; i < sizeof(chain); i++) {
		chain[i] = (unsigned char)i;
	}
	LONGS_EQUAL(PSA_SUCCESS, psa_hash_compute(PSA_ALG_SHA_384, chain, sizeof(chain),
			chain_digest, sizeof(chain_digest), &chain_digest_len));
	LONGS_EQUAL(PSA_SUCCESS, psa_hash_compute(PSA_ALG_SHA_384, chain + prefix_len, 3U,
			cert_digest, sizeof(cert_digest), &cert_digest_len));

	for (size_t split = 1U; split <= prefix_len; split++) {
		const size_t remaining = sizeof(chain) - split;

		reset_cache();
		rsp->header.request_response_code = SPDM_CERTIFICATE;
		rsp->portion_length = (uint16_t)split;
		rsp->remainder_length = (uint16_t)remaining;
		(void)memcpy(rsp + 1, chain, split);
		UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS, decode(sizeof(*rsp) + split, false));
		UNSIGNED_LONGS_EQUAL(0U, info->exit_args.flags);
		UNSIGNED_LONGS_EQUAL(CACHE_TYPE_NONE, info->cached_digest_type);

		rsp->portion_length = (uint16_t)remaining;
		rsp->remainder_length = 0U;
		(void)memcpy(rsp + 1, chain + split, remaining);
		UNSIGNED_LONGS_EQUAL(LIBSPDM_STATUS_SUCCESS,
				     decode(sizeof(*rsp) + remaining, false));
		UNSIGNED_LONGS_EQUAL(RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT, info->exit_args.flags);
		UNSIGNED_LONGS_EQUAL(3U, info->exit_args.cache_rsp_len);
		UNSIGNED_LONGS_EQUAL(sizeof(*rsp) + prefix_len - split,
				     info->exit_args.cache_rsp_offset);
		MEMCMP_EQUAL(chain + prefix_len, response + info->exit_args.cache_rsp_offset, 3U);
		UNSIGNED_LONGS_EQUAL(chain_digest_len, info->spdm_cert_chain_digest_length);
		MEMCMP_EQUAL(chain_digest, info->spdm_cert_chain_digest, chain_digest_len);
		UNSIGNED_LONGS_EQUAL(cert_digest_len, info->cached_digest.len);
		MEMCMP_EQUAL(cert_digest, info->cached_digest.value, cert_digest_len);
	}
}

/* Run independently of the RMM executable and its app service implementation. */
int main(int argc, char *argv[])
{
	return CommandLineTestRunner::RunAllTests(argc, argv);
}
