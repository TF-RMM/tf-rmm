/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app_common.h>
#include <debug.h>
#include <dev_assign_helper.h>
#include <dev_assign_private.h>
#include <el0_app_helpers.h>
#include <industry_standard/pci_tdisp.h>
#include <industry_standard/pcidoe.h>
#include <internal/libspdm_common_lib.h>
#include <library/spdm_crypt_lib.h>
#include <mbedtls/memory_buffer_alloc.h>
#include <psa/crypto.h>
#include <psa/crypto_struct.h>
#include <smc-rmi.h>
#include <string.h>

static int app_write_to_ns_buf(unsigned long app_buf_id,
			       unsigned long app_buf_offset,
			       unsigned long ns_addr, unsigned long buf_len,
			       size_t *ns_buf_offset)
{
	struct app_service_result result;

	el0_app_service_call4(APP_SERVICE_WRITE_TO_NS_BUF, app_buf_id,
			      app_buf_offset, ns_addr, buf_len, &result);
	if (ns_buf_offset != NULL) {
		/* coverity[uninit_use:SUPPRESS] */
		*ns_buf_offset = result.x1;
	}

	/* coverity[uninit_use:SUPPRESS] */
	return (int)result.x0;
}

/*
 * Copy communication inputs and clear exit flags for an exclusively owned app
 * instance with a valid shared buffer, both on command entry and after a yield.
 */
static void copy_enter_args_from_shared(struct dev_assign_info *info)
{
	struct dev_comm_enter_shared *shared = (struct dev_comm_enter_shared *)info->shared_buf;

	assert(shared != NULL);
	info->enter_args = shared->rmi_dev_comm_enter;
	(void)memset(&info->exit_args, 0, sizeof(info->exit_args));
}

/*
 * Import the operation parameters from a new command's shared entry buffer.
 * The app keeps its private copy across yields, including a nonce produced
 * by TDISP LOCK before its final interface state check.
 */
static void copy_op_params_from_shared(struct dev_assign_info *info)
{
	const struct dev_comm_enter_shared *shared = info->shared_buf;

	info->dev_assign_op_params.param_type = shared->dev_assign_op_params.param_type;
	if (shared->dev_assign_op_params.param_type == DEV_ASSIGN_OP_PARAMS_TDISP) {
		const struct dev_assign_tdisp_params *shared_tdisp_params =
			&shared->dev_assign_op_params.tdisp_params;
		struct dev_assign_tdisp_params *info_tdisp_params =
			&info->dev_assign_op_params.tdisp_params;

		info_tdisp_params->nonce_ptr_is_valid = shared_tdisp_params->nonce_ptr_is_valid;
		info_tdisp_params->tdi_id = shared_tdisp_params->tdi_id;
		/* Only a completed LOCK response marks the nonce as output. */
		info_tdisp_params->nonce_is_output = false;
		if (shared_tdisp_params->nonce_ptr_is_valid) {
			(void)memcpy(info_tdisp_params->start_interface_nonce_buffer,
				shared_tdisp_params->start_interface_nonce_buffer,
				RDEV_START_INTERFACE_NONCE_SIZE);
		}
	} else if (shared->dev_assign_op_params.param_type == DEV_ASSIGN_OP_PARAMS_MEAS) {
		/* Copy over measurement parameters */
		info->dev_assign_op_params.meas_params = shared->dev_assign_op_params.meas_params;
	}
}

/* Publish exit data and operation outputs in the mapped app shared page. */
static void copy_back_exit_args_to_shared(struct dev_assign_info *info)
{
	struct dev_comm_exit_shared *shared;

	assert(info->shared_buf != NULL);
	shared = (struct dev_comm_exit_shared *)info->shared_buf;
	shared->rmi_dev_comm_exit = info->exit_args;
	shared->cached_digest.len = info->cached_digest.len;

	if (info->cached_digest.len != 0U) {
		shared->cached_digest_type = info->cached_digest_type;
		shared->cached_digest.len = info->cached_digest.len;
		(void)memcpy(shared->cached_digest.value, info->cached_digest.value,
			     info->cached_digest.len);
		info->cached_digest.len = 0;
	} else {
		shared->cached_digest_type = CACHE_TYPE_NONE;
	}
	info->cached_digest_type = CACHE_TYPE_NONE;

	shared->dev_assign_op_params.param_type = info->dev_assign_op_params.param_type;
	if (info->dev_assign_op_params.param_type == DEV_ASSIGN_OP_PARAMS_TDISP) {
		struct dev_assign_tdisp_params *shared_tdisp_params =
			&shared->dev_assign_op_params.tdisp_params;
		struct dev_assign_tdisp_params *info_tdisp_params =
			&info->dev_assign_op_params.tdisp_params;

		shared_tdisp_params->nonce_is_output = info_tdisp_params->nonce_is_output;
		if (info_tdisp_params->nonce_is_output) {
			(void)memcpy(shared_tdisp_params->start_interface_nonce_buffer,
				info_tdisp_params->start_interface_nonce_buffer,
				RDEV_START_INTERFACE_NONCE_SIZE);
		}
	}
}

static libspdm_return_t spdm_send_message(void *spdm_context,
					      size_t request_size,
					      const void *request,
					      uint64_t timeout)
{
	struct dev_assign_info *info;
	int rc;
	size_t ns_buf_offset;
	uintptr_t buf_offset;

	info = spdm_to_dev_assign_info(spdm_context);
	assert(info->shared_buf != NULL);

	if ((uintptr_t)info->send_recv_buffer > (uintptr_t)request) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	/*
	 * The request buffer can be allocated from either send_recv buffer or
	 * scratch buffer. Since both these buffers are next to each other,
	 * we can perform a sanity check.
	 */
	buf_offset = (uintptr_t)request - (uintptr_t)info->send_recv_buffer;

	size_t request_size_align = round_up(request_size, 8U);

	if ((buf_offset + request_size_align)
		> (PRIV_LIBSPDM_SEND_RECV_BUF_SIZE + PRIV_LIBSPDM_SCRATCH_BUF_SIZE)) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	/* Clear out any extra bytes due to rounding up of request_size */
	(void)memset((void *)((uintptr_t)request + request_size),
		0, request_size_align - request_size);

	/*
	 * Sending the message. Device communication request is written to the
	 * NS buffer.
	 */
	rc = app_write_to_ns_buf(APP_SERVICE_RW_NS_BUF_HEAP,
		(unsigned long)buf_offset, info->enter_args.req_addr,
		request_size_align, &ns_buf_offset);
	/* NS start offset is expected to be 0. */
	if (ns_buf_offset != 0U) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	if (rc != 0) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	info->exit_args.flags |= RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT;
	info->exit_args.timeout = timeout;
	if (!info->is_msg_sspdm) {
		info->exit_args.protocol = (unsigned char)RMI_DEV_COMM_PROTOCOL_SPDM;
	} else {
		info->exit_args.protocol = (unsigned char)RMI_DEV_COMM_PROTOCOL_SECURE_SPDM;
	}
	info->exit_args.req_len = request_size;

	/* Copy back the exit args to shared buf */
	copy_back_exit_args_to_shared(info);

	el0_app_yield();

	copy_enter_args_from_shared(info);

	if (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	return LIBSPDM_STATUS_SUCCESS;
}

static libspdm_return_t spdm_receive_message(void *spdm_context,
						 size_t *response_size,
						 void **response,
						 uint64_t timeout)
{
	struct dev_assign_info *info = spdm_to_dev_assign_info(spdm_context);
	int rc;
	uintptr_t buf_offset;
	unsigned long resp_len = info->enter_args.resp_len;

	(void)timeout;

	info = spdm_to_dev_assign_info(spdm_context);

	if ((uintptr_t)info->send_recv_buffer > (uintptr_t)*response) {
		return LIBSPDM_STATUS_RECEIVE_FAIL;
	}

	buf_offset = (uintptr_t)*response - (uintptr_t)info->send_recv_buffer;

	size_t resp_len_align = round_up(resp_len, 8U);

	if ((buf_offset + resp_len_align)
			> (PRIV_LIBSPDM_SEND_RECV_BUF_SIZE + PRIV_LIBSPDM_SCRATCH_BUF_SIZE)) {
		return LIBSPDM_STATUS_RECEIVE_FAIL;
	}

	assert(info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_RESPONSE);

	/*
	 * Sending the message. Device communication request is written to the
	 * NS buffer.
	 */
	rc = (int)el0_app_service_call(APP_SERVICE_READ_FROM_NS_BUF_ALIGNED,
		APP_SERVICE_RW_NS_BUF_HEAP, (unsigned long)buf_offset,
		info->enter_args.resp_addr, resp_len_align);

	if (rc != 0) {
		return LIBSPDM_STATUS_RECEIVE_FAIL;
	}

	*response_size = resp_len;

	return LIBSPDM_STATUS_SUCCESS;
}

/* Get sequence number in an SPDM secure message. */
static uint8_t cma_spdm_get_sequence_number(uint64_t sequence_number,
					    uint8_t *sequence_number_buffer)
{
	/* Sequence number not required as no transport is used */
	(void)sequence_number;
	(void)sequence_number_buffer;
	return 0U;
}

/* Return max random number count in an SPDM secure message. */
static uint32_t cma_spdm_get_max_rand_num_cnt(void)
{
	/* Sequence number not required as no transport is used */
	return 0U;
}

/*
 * This function translates the negotiated secured_message_version to a DSP0277
 * version.
 */
static spdm_version_number_t cma_spdm_get_secured_spdm_version(
	spdm_version_number_t secured_message_version)
{
	/*
	 * In the currently used version of libspdm the caller is doing the
	 * translation, so returning the version parameter without change here.
	 */
	return secured_message_version;
}

/* cppcheck-suppress [misra-c2012-8.4] */
/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
const libspdm_secured_message_callbacks_t cma_spdm_sec_msg_cbs = {
	.version = LIBSPDM_SECURED_MESSAGE_CALLBACKS_VERSION,
	.get_sequence_number = cma_spdm_get_sequence_number,
	.get_max_random_number_count = cma_spdm_get_max_rand_num_cnt,
	.get_secured_spdm_version = cma_spdm_get_secured_spdm_version,
};

/*
 * This function is used to save an spdm request in the app data so that it can
 * be sent out for caching along with the response.
 */
static void save_spdm_req(struct dev_assign_info *info, void *request, size_t request_len)
{
	assert(info->spdm_request_len == 0U);
	assert(request_len <= sizeof(info->spdm_request));
	(void)memcpy((void *)info->spdm_request, request, request_len);
	info->spdm_request_len = request_len;
}

/*
 * Set cache flags in DevCommExit and compute digest of cached data.
 *
 * The function works differently for requests and responses:
 * Requests:
 *     - Update the cached digest based on hash_op_flags
 *     - Save the request in info
 *
 * Responses:
 *     - Update the cached digest based on hash_op_flags
 *     - if there is a Saved request
 *       - overwrite the request buffer with it.
 *       - set req_cache, req_cache_offset, req_cache_len in comm_exit
 *     - in case of sspdm, overwrite the response buffer with the unencrypted
 *       response.
 *     - set rsp_cache, rsp_cache_offset, rsp_cache_len in comm_exit
 *     - return back to Host early, in case there is request to be cached.
 */
static int dev_assign_dev_comm_set_cache(struct dev_assign_info *info, void *cache_buf,
				  size_t cache_offset, size_t cache_len,
				  uint8_t cache_type, uint8_t comm_dir, uint8_t hash_op_flags)
{
	const size_t digest_size = DEV_OBJ_DIGEST_MAX;
	size_t ns_rsp_buf_cache_offset;
	size_t ns_req_buf_cache_offset;
	void *cache_src;
	int rc;
	bool request_host_caching_early = false;

	assert(cache_len > 0U);

	cache_src = (void *)((unsigned long)cache_buf + cache_offset);

	/*
	 * If 'is_msg_sspdm' is true, then overwrite the NS response buffer with the
	 * decrypted data. Else use the existing content to be cached by the
	 * NS host.
	 */
	if (comm_dir == CACHE_COMM_DIR_RESP) {
		assert(info->cached_digest_type == CACHE_TYPE_NONE);
		info->cached_digest_type = cache_type;

		if ((info->is_msg_sspdm)) {
			/*
			 * In case of secure message the NS buffer is overwritten with
			 * the decrypted data.
			 */
			rc = app_write_to_ns_buf(APP_SERVICE_RW_NS_BUF_HEAP,
				(uintptr_t)cache_src - (uintptr_t)info->send_recv_buffer,
				info->enter_args.resp_addr, cache_len,
				&ns_rsp_buf_cache_offset);
			if (rc != 0) {
				return -1;
			}
			assert(ns_rsp_buf_cache_offset < 8U);
		} else {
			/*
			 * In case of non-secure message the existing content in the NS
			 * buffer is used for caching.
			 */
			ns_rsp_buf_cache_offset = cache_offset;
		}
		info->exit_args.flags |= RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT;
		info->exit_args.cache_rsp_offset = ns_rsp_buf_cache_offset;
		info->exit_args.cache_rsp_len = cache_len;

		if (cache_type == CACHE_TYPE_VCA) {
			info->exit_args.cache_obj_id =
				(unsigned char)RMI_DEV_COMM_OBJECT_PROTOCOL_DATA;
		} else if (cache_type == CACHE_TYPE_CERT) {
			info->exit_args.cache_obj_id =
				(unsigned char)RMI_DEV_COMM_OBJECT_IDENTITY;
		} else if (cache_type == CACHE_TYPE_MEAS) {
			info->exit_args.cache_obj_id =
				(unsigned char)RMI_DEV_COMM_OBJECT_MEASUREMENTS;
		} else if (cache_type == CACHE_TYPE_INTERFACE_REPORT) {
			info->exit_args.cache_obj_id =
				(unsigned char)RMI_DEV_COMM_OBJECT_INTERFACE_REPORT;
		}

		if (info->spdm_request_len != 0U) {
			/*
			 * In case a request is pending for caching, overwrite the request buffer
			 * with the decrypted data.
			 */
			rc = app_write_to_ns_buf(APP_SERVICE_RW_NS_BUF_HEAP,
				(uintptr_t)info->spdm_request -
					(uintptr_t)info->send_recv_buffer,
				info->enter_args.req_addr, info->spdm_request_len,
				&ns_req_buf_cache_offset);
			if (rc != 0) {
				return -1;
			}
			assert(ns_req_buf_cache_offset < 8U);
			info->exit_args.flags |= RMI_DEV_COMM_EXIT_FLAGS_REQ_CACHE_BIT;
			info->exit_args.cache_req_offset = ns_req_buf_cache_offset;
			info->exit_args.cache_req_len = info->spdm_request_len;
			info->spdm_request_len = 0;

			/*
			 * Return to the host, so if there are further requests
			 * to be sent they don't overwrite this cached request
			 * in the request buffer
			 */
			request_host_caching_early = true;
		}
	} else {
		assert(comm_dir == CACHE_COMM_DIR_REQ);
		save_spdm_req(info, cache_src, cache_len);
	}

	rc = dev_assign_hash_extend(info->psa_hash_algo, &info->psa_hash_op,
				    hash_op_flags, cache_src, cache_len,
				    info->cached_digest.value, digest_size,
				    &info->cached_digest.len);
	if (rc != 0) {
		return -1;
	}

	if (request_host_caching_early) {
		copy_back_exit_args_to_shared(info);
		el0_app_yield();
		copy_enter_args_from_shared(info);
	}

	return 0;
}

static int dev_assign_cache_spdm_req(struct dev_assign_info *info,
				     uint8_t cache_type,
				     uint8_t hash_op_flags,
				     void *req_message,
				     size_t message_size)
{
	if ((hash_op_flags & HASH_OP_FLAG_SETUP) != 0U) {
		info->psa_hash_op = psa_hash_operation_init();
	}

	return dev_assign_dev_comm_set_cache(info, req_message, 0U,
				  message_size, cache_type, CACHE_COMM_DIR_REQ, hash_op_flags);

}

static libspdm_return_t
spdm_transport_encode_message(void *spdm_context, const uint32_t *session_id,
				  bool is_app_message, bool is_request_message,
				  size_t message_size, void *message,
				  size_t *transport_message_size,
				  void **transport_message)
{
	libspdm_return_t status;
	struct dev_assign_info *info;
	uint8_t *sec_msg;
	size_t sec_msg_size;
	void *sec_msg_ctx;
	spdm_message_header_t *spdm_header;
	int rc;

	(void)is_app_message;
	info = spdm_to_dev_assign_info(spdm_context);

	if (message_size < sizeof(spdm_message_header_t)) {
		return LIBSPDM_STATUS_INVALID_PARAMETER;
	}
	spdm_header = message;

	if (spdm_header->request_response_code == U(SPDM_GET_VERSION)) {
		/*
		 * TODO: During RMI_PDEV_STOP libspdm_get_version is called, to
		 * reset the SPDM connection. This unnecessarily sends a cache
		 * request to the host. This should not happen.
		 */
		rc = dev_assign_cache_spdm_req(info, CACHE_TYPE_VCA,
					     HASH_OP_FLAG_SETUP | HASH_OP_FLAG_UPDATE,
					     spdm_header, message_size);
	} else if (spdm_header->request_response_code == U(SPDM_GET_CAPABILITIES)) {
		rc = dev_assign_cache_spdm_req(info, CACHE_TYPE_VCA,
					     HASH_OP_FLAG_UPDATE,
					     spdm_header, message_size);
	} else if (spdm_header->request_response_code == U(SPDM_NEGOTIATE_ALGORITHMS)) {
		rc = dev_assign_cache_spdm_req(info, CACHE_TYPE_VCA,
					     HASH_OP_FLAG_UPDATE,
					     spdm_header, message_size);
	} else if (spdm_header->request_response_code == U(SPDM_GET_MEASUREMENTS)) {
		rc = dev_assign_cache_spdm_req(info, CACHE_TYPE_MEAS,
					     HASH_OP_FLAG_SETUP | HASH_OP_FLAG_UPDATE,
					     spdm_header, message_size);
	} else {
		rc = 0;
	}

	if (rc != 0) {
		return LIBSPDM_STATUS_CRYPTO_ERROR;
	}

	/* Message send outside the secure session */
	if (session_id == NULL) {
		info->is_msg_sspdm = false;

		*transport_message_size = message_size;
		*transport_message = message;
		return LIBSPDM_STATUS_SUCCESS;
	}

	sec_msg_ctx = libspdm_get_secured_message_context_via_session_id(
		spdm_context, *session_id);
	if (sec_msg_ctx == NULL) {
		return LIBSPDM_STATUS_UNSUPPORTED_CAP;
	}

	/* convert message to secured message */
	sec_msg = (uint8_t *)*transport_message;
	sec_msg_size = *transport_message_size;
	status = libspdm_encode_secured_message(sec_msg_ctx, *session_id,
						is_request_message,
						message_size, message,
						&sec_msg_size, sec_msg,
						&cma_spdm_sec_msg_cbs);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		ERROR("cma_spdm: encode_secured_message failed\n");
		return status;
	}

	info->is_msg_sspdm = true;

	/* No transport header are used */
	*transport_message_size = sec_msg_size;
	*transport_message = (void *)sec_msg;

	return LIBSPDM_STATUS_SUCCESS;
}

static psa_algorithm_t spdm_to_psa_hash_algo(uint32_t spdm_hash_algo)
{
	if (spdm_hash_algo ==
	    (uint32_t)SPDM_ALGORITHMS_BASE_HASH_ALGO_TPM_ALG_SHA_256) {
		return PSA_ALG_SHA_256;
	} else if (spdm_hash_algo ==
		   (uint32_t)SPDM_ALGORITHMS_BASE_HASH_ALGO_TPM_ALG_SHA_384) {
		return PSA_ALG_SHA_384;
	}

	return PSA_ALG_NONE;
}

/*
 * Hash a bounds-checked certificate portion in chain order and cache its
 * certificate bytes for the host. Return zero on success, -1 on failure.
 */
static int cma_spdm_cache_certificate(struct dev_assign_info *info,
				      spdm_certificate_response_t *cert_rsp)
{
	size_t cache_offset, cache_len, prefix_len;
	size_t skip = 0U;
	uint8_t hash_op_flags = 0;
	uint8_t *hash_src;
	int rc;

	/* Start of certificate chain */
	if (info->spdm_cert_chain_len == 0U) {
		libspdm_return_t status;
		libspdm_data_parameter_t param;
		uint32_t spdm_hash_algo = 0U;
		size_t data_sz;
		psa_algorithm_t spdm_cert_chain_algo;

		(void)memset(&param, 0, sizeof(libspdm_data_parameter_t));
		param.location = LIBSPDM_DATA_LOCATION_CONNECTION;
		data_sz = sizeof(uint32_t);
		status = libspdm_get_data(info->libspdm_ctx,
					  LIBSPDM_DATA_BASE_HASH_ALGO,
					  &param, &spdm_hash_algo,
					  &data_sz);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			return -1;
		}

		spdm_cert_chain_algo = spdm_to_psa_hash_algo(spdm_hash_algo);
		if (spdm_cert_chain_algo == PSA_ALG_NONE) {
			return -1;
		}

		/* Set SPDM cert_chain hash algo */
		info->spdm_cert_chain_algo = spdm_cert_chain_algo;
		hash_op_flags = HASH_OP_FLAG_SETUP;
		info->spdm_cert_chain_hash_op = psa_hash_operation_init();
		info->psa_hash_op = psa_hash_operation_init();
	}

	/* Exclude the chain header and root hash even when they span portions. */
	prefix_len = sizeof(spdm_cert_chain_t) + PSA_HASH_LENGTH(info->spdm_cert_chain_algo);
	if (info->spdm_cert_chain_len < prefix_len) {
		skip = MIN((size_t)cert_rsp->portion_length, prefix_len - info->spdm_cert_chain_len);
	}
	cache_offset = sizeof(*cert_rsp) + skip;
	cache_len = cert_rsp->portion_length - skip;

	hash_op_flags |= HASH_OP_FLAG_UPDATE;
	if (cert_rsp->remainder_length == 0U) {
		hash_op_flags |= HASH_OP_FLAG_FINISH;
	}
	if ((cert_rsp->portion_length == 0U) ||
	    ((cache_len == 0U) && (cert_rsp->remainder_length == 0U))) {
		return -1;
	}

	/*
	 * Compute the hash for the entire spdm_certificate_response. This hash
	 * will be later used to set it in SPDM connection. It need to be set
	 * instead of letting libspdm calculate it, because the whole
	 * certificate chain is not stored in RMM memory.
	 */
	hash_src = (uint8_t *)((unsigned long)cert_rsp +
			       sizeof(spdm_certificate_response_t));
	rc = dev_assign_hash_extend(info->spdm_cert_chain_algo,
				 &info->spdm_cert_chain_hash_op, hash_op_flags,
				 hash_src, cert_rsp->portion_length,
				 info->spdm_cert_chain_digest,
				 sizeof(info->spdm_cert_chain_digest),
				 &info->spdm_cert_chain_digest_length);
	if (rc != 0) {
		return -1;
	}

	if (cache_len != 0U) {
		/* Start the host hash with the first certificate byte. */
		if (info->spdm_cert_chain_len <= prefix_len) {
			hash_op_flags |= HASH_OP_FLAG_SETUP;
		}
		rc = dev_assign_dev_comm_set_cache(info, cert_rsp, cache_offset, cache_len,
					CACHE_TYPE_CERT, CACHE_COMM_DIR_RESP, hash_op_flags);
	}

	info->spdm_cert_chain_len += cert_rsp->portion_length;

	return rc;
}

/* Process device version response */
static int dev_assign_cache_versions_rsp(struct dev_assign_info *info,
					 spdm_version_response_t *version_rsp,
					 size_t message_size)
{
	size_t version_entry_count;
	size_t cache_offset, cache_len;
	uint8_t hash_op_flags;

	if (message_size < sizeof(spdm_version_response_t)) {
		return -1;
	}
	version_entry_count = version_rsp->version_number_entry_count;

	if (version_entry_count > (size_t)LIBSPDM_MAX_VERSION_COUNT) {
		ERROR("Version entry count is larger than expected.\n");
		return -1;
	}

	/* VCA contains the SPDM headers as well */
	cache_offset = 0U;
	cache_len = sizeof(spdm_version_response_t) +
		(version_entry_count * sizeof(spdm_version_number_t));
	if (cache_len > message_size) {
		return -1;
	}
	hash_op_flags = (HASH_OP_FLAG_UPDATE);

	return dev_assign_dev_comm_set_cache(info, version_rsp, cache_offset,
				  cache_len, CACHE_TYPE_VCA, CACHE_COMM_DIR_RESP, hash_op_flags);
}

/* Process device capabilities response */
static int dev_assign_cache_capabilities_rsp(struct dev_assign_info *info,
					     spdm_capabilities_response_t *capabilities_rsp,
					     size_t message_size)
{
	uint8_t hash_op_flags;
	size_t cache_offset, cache_len;

	hash_op_flags = HASH_OP_FLAG_UPDATE;

	/* VCA contains the SPDM headers as well */
	cache_offset = 0U;
	cache_len = sizeof(spdm_capabilities_response_t);
	if (cache_len > message_size) {
		return -1;
	}
	return dev_assign_dev_comm_set_cache(info, capabilities_rsp, cache_offset,
				  cache_len, CACHE_TYPE_VCA, CACHE_COMM_DIR_RESP, hash_op_flags);
}

/* Cache the bounded ALGORITHMS response in the VCA transcript. Return 0 on success. */
static int dev_assign_cache_algorithms_rsp(struct dev_assign_info *info,
					    spdm_algorithms_response_t *algorithms_rsp,
					    size_t message_size)
{
	uint8_t hash_op_flags;
	size_t cache_offset, cache_len;

	if (message_size < sizeof(spdm_algorithms_response_t)) {
		return -1;
	}

	/* VCA contains the SPDM headers as well */
	cache_offset = 0U;
	cache_len = algorithms_rsp->length;
	if ((cache_len < sizeof(spdm_algorithms_response_t)) ||
	    (cache_len > message_size)) {
		return -1;
	}

	hash_op_flags = (HASH_OP_FLAG_UPDATE | HASH_OP_FLAG_FINISH);

	return dev_assign_dev_comm_set_cache(info, algorithms_rsp, cache_offset,
				  cache_len, CACHE_TYPE_VCA, CACHE_COMM_DIR_RESP, hash_op_flags);
}

/*
 * Calculate the MEASUREMENTS response length within the decoded message_size.
 * info must retain the pending GET_MEASUREMENTS request, which determines the
 * response layout. On success, store the length in response_len and return 0.
 * Return -1 for inconsistent or truncated messages, or if the negotiated
 * signature size cannot be determined.
 */
static int dev_assign_measurements_rsp_len(struct dev_assign_info *info,
					   spdm_measurements_response_t *meas_rsp,
					   size_t message_size, size_t *response_len)
{
	const spdm_message_header_t *meas_req;
	const uint8_t *rsp_data = (const uint8_t *)meas_rsp;
	libspdm_data_parameter_t param = { 0 };
	libspdm_return_t status;
	size_t length;
	size_t data_size;
	uint32_t base_asym_algo;
	uint16_t opaque_len;

	/* The saved request supplies the version and signature requirement. */
	if (info->spdm_request_len < sizeof(spdm_message_header_t)) {
		return -1;
	}
	meas_req = (const spdm_message_header_t *)info->spdm_request;
	/* Require matching request metadata before interpreting the response. */
	if ((meas_req->request_response_code != (uint8_t)SPDM_GET_MEASUREMENTS) ||
	    (message_size < sizeof(*meas_rsp)) ||
	    (meas_rsp->header.spdm_version != meas_req->spdm_version)) {
		return -1;
	}

	length = sizeof(*meas_rsp) +
		(size_t)libspdm_read_uint24(meas_rsp->measurement_record_length);
	/*
	 * Check the record boundary first to avoid unsigned underflow. Both
	 * signed and unsigned responses carry the nonce and opaque-length field.
	 */
	if ((length > message_size) ||
	    ((message_size - length) < (U(SPDM_NONCE_SIZE) + sizeof(opaque_len)))) {
		return -1;
	}

	length += U(SPDM_NONCE_SIZE);
	opaque_len = libspdm_read_uint16(&rsp_data[length]);
	/* Apply SPDM's opaque-data limit even if more bytes were received. */
	if (opaque_len > U(SPDM_MAX_OPAQUE_DATA_SIZE)) {
		return -1;
	}
	length += sizeof(opaque_len) + (size_t)opaque_len;

	/* SPDM 1.3 adds RequesterContext to signed and unsigned responses. */
	if (meas_req->spdm_version >= U(SPDM_MESSAGE_VERSION_13)) {
		length += U(SPDM_REQ_CONTEXT_SIZE);
	}
	/*
	 * A signature is present only when requested; its size follows the
	 * negotiated BaseAsymAlgo.
	 */
	if ((meas_req->param1 &
	     U(SPDM_GET_MEASUREMENTS_REQUEST_ATTRIBUTES_GENERATE_SIGNATURE)) != 0u) {
		param.location = LIBSPDM_DATA_LOCATION_CONNECTION;
		data_size = sizeof(base_asym_algo);
		status = libspdm_get_data(info->libspdm_ctx, LIBSPDM_DATA_BASE_ASYM_ALGO,
					  &param, &base_asym_algo, &data_size);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			return -1;
		}
		/* coverity[uninit_use_in_call:SUPPRESS] */
		data_size = libspdm_get_asym_signature_size(base_asym_algo);
		/* An unsupported algorithm must not be treated as no signature. */
		if (data_size == 0U) {
			return -1;
		}
		length += data_size;
	}
	/* Require the complete response, while excluding any trailing bytes. */
	if (length > message_size) {
		return -1;
	}
	*response_len = length;

	return 0;
}

/* Cache the complete MEASUREMENTS response described by the saved request. */
static int dev_assign_cache_measurements(struct dev_assign_info *info,
					 spdm_measurements_response_t *meas_rsp,
					 size_t message_size)
{
	size_t cache_offset, cache_len;
	uint8_t hash_op_flags = HASH_OP_FLAG_UPDATE | HASH_OP_FLAG_FINISH;

	if (dev_assign_measurements_rsp_len(info, meas_rsp, message_size, &cache_len) != 0) {
		return -1;
	}
	cache_offset = 0U;

	return dev_assign_dev_comm_set_cache(info, meas_rsp, cache_offset,
				  cache_len, CACHE_TYPE_MEAS, CACHE_COMM_DIR_RESP, hash_op_flags);
}

/*
 * Cache TDISP interface-report data from a decoded SPDM VDM response bounded by
 * message_size. Return 0 on success or if the response is not an interface
 * report, and -1 for truncated data, an invalid report portion or a cache error.
 */
static int cache_spdm_vdm_response(struct dev_assign_info *info,
				   void *spdm_response,
				   size_t message_size)
{
	pci_doe_spdm_vendor_defined_response_t *doe_vdm_rsp;
	pci_doe_spdm_vendor_defined_header_t *doe_vdm_hdr;
	pci_tdisp_device_interface_report_response_t *ifc_rsp;
	size_t cache_offset, cache_len;
	uint8_t hash_op_flags;
	int rc;

	if (message_size < sizeof(pci_doe_spdm_vendor_defined_response_t)) {
		return -1;
	}

	doe_vdm_rsp = (pci_doe_spdm_vendor_defined_response_t *)spdm_response;

	/* Check if VDM is TDISP protocol */
	doe_vdm_hdr = &doe_vdm_rsp->pci_doe_vendor_header;
	if ((doe_vdm_hdr->standard_id != (uint16_t)SPDM_STANDARD_ID_PCISIG) ||
	    (doe_vdm_hdr->vendor_id != (uint16_t)SPDM_VENDOR_ID_PCISIG) ||
	    (doe_vdm_hdr->pci_protocol.protocol_id != (uint8_t)PCI_PROTOCOL_ID_TDISP)) {
		INFO("Skipping cache for non-TDISP VDM response.\n");
		return 0;
	}
	if ((message_size - sizeof(pci_doe_spdm_vendor_defined_response_t)) <
	    sizeof(pci_tdisp_header_t)) {
		return -1;
	}

	ifc_rsp = (pci_tdisp_device_interface_report_response_t *)
		((uintptr_t)doe_vdm_rsp +
		 sizeof(pci_doe_spdm_vendor_defined_response_t));

	/* Check if TDISP message is TDISP_DEVICE_INTERFACE_REPORT */
	if (ifc_rsp->header.message_type != (uint8_t)PCI_TDISP_DEVICE_INTERFACE_REPORT) {
		return 0;
	}
	if ((message_size - sizeof(pci_doe_spdm_vendor_defined_response_t)) <
	    sizeof(*ifc_rsp)) {
		return -1;
	}

	cache_offset = sizeof(pci_doe_spdm_vendor_defined_response_t) +
		sizeof(pci_tdisp_device_interface_report_response_t);
	cache_len = ifc_rsp->portion_length;
	if ((cache_len == 0U) || (cache_len > message_size) ||
	    (cache_offset > (message_size - cache_len))) {
		ERROR("Invalid cache_offset or cache_len.\n");
		return -1;
	}

	/* Set hash flags based on start of cache response */
	if (!info->cache_tdisp_if_report) {
		hash_op_flags = HASH_OP_FLAG_SETUP | HASH_OP_FLAG_UPDATE;
		info->psa_hash_op = psa_hash_operation_init();
		info->cache_tdisp_if_report = true;
	} else {
		hash_op_flags = HASH_OP_FLAG_UPDATE;
	}

	if (ifc_rsp->remainder_length == 0U) {
		hash_op_flags |= HASH_OP_FLAG_FINISH;
		/*
		 * Reset the cache_tdisp_if_report to allow a fresh
		 * get_interface_report
		 */
		info->cache_tdisp_if_report = false;
	}

	rc = dev_assign_dev_comm_set_cache(info, spdm_response, cache_offset,
				  cache_len, CACHE_TYPE_INTERFACE_REPORT, CACHE_COMM_DIR_RESP,
				  hash_op_flags);

	return rc;
}

/*
 * Return true if FINISH and its response are exchanged inside the
 * session, that is, unless the requester and the responder both support
 * HANDSHAKE_IN_THE_CLEAR. Return false if the capabilities cannot be read.
 */
static bool spdm_handshake_is_encrypted(void *spdm_context)
{
	libspdm_data_parameter_t param;
	uint32_t req_flags = 0U;
	uint32_t rsp_flags = 0U;
	size_t data_sz;

	(void)memset(&param, 0, sizeof(param));

	param.location = LIBSPDM_DATA_LOCATION_LOCAL;
	data_sz = sizeof(req_flags);
	if (libspdm_get_data(spdm_context, LIBSPDM_DATA_CAPABILITY_FLAGS,
			     &param, &req_flags, &data_sz) !=
	    LIBSPDM_STATUS_SUCCESS) {
		return false;
	}

	param.location = LIBSPDM_DATA_LOCATION_CONNECTION;
	data_sz = sizeof(rsp_flags);
	if (libspdm_get_data(spdm_context, LIBSPDM_DATA_CAPABILITY_FLAGS,
			     &param, &rsp_flags, &data_sz) !=
	    LIBSPDM_STATUS_SUCCESS) {
		return false;
	}

	return ((req_flags &
		 SPDM_GET_CAPABILITIES_REQUEST_FLAGS_HANDSHAKE_IN_THE_CLEAR_CAP) == 0U) ||
	       ((rsp_flags &
		 SPDM_GET_CAPABILITIES_RESPONSE_FLAGS_HANDSHAKE_IN_THE_CLEAR_CAP) == 0U);
}

static libspdm_return_t
spdm_transport_decode_secured_message(struct dev_assign_info *info,
				      void *spdm_context, uint32_t **session_id,
				      bool is_request_message,
				      size_t transport_message_size,
				      void *transport_message,
				      size_t *message_size, void **message)
{
	libspdm_return_t status;
	spdm_secured_message_a_data_header1_t *sec_msg_hdr1;
	libspdm_error_struct_t spdm_error;
	void *sec_msg_ctx;
	uint8_t *sec_msg;
	size_t sec_msg_size;
	uint32_t sec_session_id;

	/* No transport headers, set secured message and its size */
	sec_msg = transport_message;
	sec_msg_size = transport_message_size;
	if (sec_msg_size < sizeof(spdm_secured_message_a_data_header1_t)) {
		return LIBSPDM_STATUS_RECEIVE_FAIL;
	}

	/*
	 * Last message was sent inside session, get session ID from the
	 * encrypted message received. libspdm compares the ID returned from
	 * here with the session ID of the request.
	 *
	 * Once a session is established, also check the ID against the
	 * session id in CMA SPDM context. That one is 0 until
	 * libspdm_start_session() returns, so it cannot be used for the
	 * FINISH response, which is sent inside the session when the
	 * responder does not support HANDSHAKE_IN_THE_CLEAR.
	 */
	sec_msg_hdr1 = (spdm_secured_message_a_data_header1_t *)sec_msg;
	sec_session_id = sec_msg_hdr1->session_id;
	if ((sec_session_id == 0U) ||
	    ((info->session_id != 0U) && (sec_session_id != info->session_id))) {
		return LIBSPDM_STATUS_UNSUPPORTED_CAP;
	}

	/* Get secured message context from session id */
	sec_msg_ctx = libspdm_get_secured_message_context_via_session_id(
		spdm_context, sec_session_id);
	if (sec_msg_ctx == NULL) {
		spdm_error.error_code = SPDM_ERROR_CODE_INVALID_SESSION;
		spdm_error.session_id = sec_session_id;
		libspdm_set_last_spdm_error_struct(spdm_context, &spdm_error);
		return LIBSPDM_STATUS_UNSUPPORTED_CAP;
	}

	/*
	 * Until the CMA SPDM context has the session ID, accept a message
	 * inside a session only for the case above: the session is in its
	 * handshake, and the handshake is not in the clear.
	 */
	if ((info->session_id == 0U) &&
	    (!spdm_handshake_is_encrypted(spdm_context) ||
	     (libspdm_secured_message_get_session_state(sec_msg_ctx) !=
	      LIBSPDM_SESSION_STATE_HANDSHAKING))) {
		return LIBSPDM_STATUS_UNSUPPORTED_CAP;
	}

	/* Convert secured mssage to normal message */
	status = libspdm_decode_secured_message(sec_msg_ctx, sec_session_id,
						is_request_message,
						sec_msg_size, sec_msg,
						message_size, message,
						&cma_spdm_sec_msg_cbs);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		libspdm_secured_message_get_last_spdm_error_struct(
			sec_msg_ctx, &spdm_error);
		libspdm_set_last_spdm_error_struct(spdm_context, &spdm_error);
		return status;
	}

	*session_id = &sec_msg_hdr1->session_id;

	return LIBSPDM_STATUS_SUCCESS;
}

static libspdm_return_t
spdm_transport_decode_message(void *spdm_context, uint32_t **session_id,
			      bool *is_app_message, bool is_request_message,
			      size_t transport_message_size,
			      void *transport_message,
			      size_t *message_size, void **message)
{
	struct dev_assign_info *info;
	spdm_message_header_t *spdm_hdr;
	int rc;

	(void)is_app_message;
	info = spdm_to_dev_assign_info(spdm_context);

	/*
	 * As no transport headers are available, the type of the received
	 * message is SPDM or SECURED_SPDM based on last sent request type.
	 */
	if (!info->is_msg_sspdm) {
		*session_id = NULL;
		*message_size = transport_message_size;
		*message = transport_message;
	} else {
		libspdm_return_t status;

		status = spdm_transport_decode_secured_message(info, spdm_context, session_id,
				is_request_message, transport_message_size, transport_message,
				message_size, message);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			return status;
		}
	}

	if (*message_size < sizeof(spdm_message_header_t)) {
		return LIBSPDM_STATUS_RECEIVE_FAIL;
	}
	spdm_hdr = (spdm_message_header_t *)*message;

	/*
	 * Cache device objects like VCA, certificate, interface_report,
	 * measurements once the message is decrypted.
	 */
	if (spdm_hdr->request_response_code == (uint8_t)SPDM_VERSION) {
		rc = dev_assign_cache_versions_rsp(info,
			(spdm_version_response_t *)spdm_hdr, *message_size);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	} else if (spdm_hdr->request_response_code == (uint8_t)SPDM_CAPABILITIES) {
		rc = dev_assign_cache_capabilities_rsp(info,
			(spdm_capabilities_response_t *)spdm_hdr, *message_size);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	} else if (spdm_hdr->request_response_code == (uint8_t)SPDM_ALGORITHMS) {
		rc = dev_assign_cache_algorithms_rsp(info,
			(spdm_algorithms_response_t *)spdm_hdr, *message_size);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	} else if (spdm_hdr->request_response_code == (uint8_t)SPDM_CERTIFICATE) {
		spdm_certificate_response_t *cert_rsp;

		if (*message_size < sizeof(spdm_certificate_response_t)) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
		cert_rsp = (spdm_certificate_response_t *)spdm_hdr;

		/* Make sure portion length is in bounds of the message size. */
		if (cert_rsp->portion_length  >
			(*message_size - sizeof(spdm_certificate_response_t))) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}

		rc = cma_spdm_cache_certificate(info, cert_rsp);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	} else if (spdm_hdr->request_response_code == (uint8_t)SPDM_MEASUREMENTS) {
		spdm_measurements_response_t *meas_rsp;

		meas_rsp = (spdm_measurements_response_t *)spdm_hdr;
		rc = dev_assign_cache_measurements(info, meas_rsp, *message_size);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	} else if (spdm_hdr->request_response_code == (uint8_t)SPDM_VENDOR_DEFINED_RESPONSE) {
		rc = cache_spdm_vdm_response(info, (void *)spdm_hdr, *message_size);
		if (rc != 0) {
			return LIBSPDM_STATUS_RECEIVE_FAIL;
		}
	}

	return LIBSPDM_STATUS_SUCCESS;
}

static libspdm_return_t spdm_acquire_sender_buffer(void *spdm_context,
						       void **msg_buf_ptr)
{
	struct dev_assign_info *info __unused;

	info = spdm_to_dev_assign_info(spdm_context);
	*msg_buf_ptr = info->send_recv_buffer;

	return LIBSPDM_STATUS_SUCCESS;
}

static void spdm_release_sender_buffer(void *spdm_context,
					   const void *msg_buf_ptr)
{
	struct dev_assign_info *info __unused;

	(void)msg_buf_ptr;
	info = spdm_to_dev_assign_info(spdm_context);
	assert(info->send_recv_buffer == msg_buf_ptr);
	/* Nothing to do */
}

static libspdm_return_t spdm_acquire_receiver_buffer(void *spdm_context,
							 void **msg_buf_ptr)
{
	struct dev_assign_info *info;

	info = spdm_to_dev_assign_info(spdm_context);
	*msg_buf_ptr = info->send_recv_buffer;

	return LIBSPDM_STATUS_SUCCESS;
}

static void spdm_release_receiver_buffer(void *spdm_context,
					     const void *msg_buf_ptr)
{
	struct dev_assign_info *info __unused;

	(void)msg_buf_ptr;
	info = spdm_to_dev_assign_info(spdm_context);
	assert(info->send_recv_buffer == msg_buf_ptr);
	/* Nothing to do */
}

static bool cma_spdm_verify_cert_chain(void *spdm_context, uint8_t slot_id,
				       size_t cert_chain_size,
				       const void *cert_chain,
				       const void **trust_anchor,
				       size_t *trust_anchor_size)
{
	(void)spdm_context;
	(void)slot_id;
	(void)cert_chain_size;
	(void)cert_chain;
	(void)trust_anchor;
	(void)trust_anchor_size;
	assert(cert_chain == NULL);

	/*
	 * The certificate is not stored by RMM, so this function is
	 * intentionally left empty.
	 *
	 * Certificate verification is the responsibility of the realm the
	 * device is assigned to.
	 */
	return true;
}

/*
 * Release the installed key and clear the libspdm slot. Connection reset may
 * already have discarded the negotiated algorithm, so use the installed type.
 */
void dev_assign_unset_pubkey(struct dev_assign_info *info)
{
	libspdm_data_parameter_t parameter;
	void *data_ptr;

	if (info->pk_ctx.sig_algo != 0U) {
		uint32_t sig_algo = info->pk_ctx.sig_algo;

		if ((sig_algo == SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P256) ||
		    (sig_algo == SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P384)) {
			mbedtls_ecdh_free(&info->pk_ctx.ecdh);
		} else {
			assert(sig_algo == SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_RSASSA_3072);
			mbedtls_rsa_free(&info->pk_ctx.rsa);
		}
		info->pk_ctx.sig_algo = 0U;
	}

	/* Set LIBSPDM_DATA_PEER_USED_CERT_CHAIN_PUBLIC_KEY in spdm connection */
	(void)memset(&parameter, 0, sizeof(parameter));
	parameter.location = LIBSPDM_DATA_LOCATION_CONNECTION;
	parameter.additional_data[0] = info->cert_slot_id;
	data_ptr = NULL;
	(void)libspdm_set_data(info->libspdm_ctx,
			       LIBSPDM_DATA_PEER_USED_CERT_CHAIN_PUBLIC_KEY,
			       &parameter, (void *)&data_ptr, sizeof(data_ptr));
}

/*
 * Compute the digest of the public key data followed by the public key
 * metadata, using the PDEV hash algorithm. Return DEV_ASSIGN_STATUS_SUCCESS
 * on success or DEV_ASSIGN_STATUS_DEVICE_ERROR with a zero length on failure.
 */
static int dev_assign_pubkey_digest(struct dev_assign_info *info,
				    const struct public_key_params *params,
				    struct dev_obj_digest *digest)
{
	psa_hash_operation_t op = PSA_HASH_OPERATION_INIT;
	int rc;

	digest->len = 0U;

	rc = dev_assign_hash_extend(info->psa_hash_algo, &op,
				    HASH_OP_FLAG_SETUP | HASH_OP_FLAG_UPDATE,
				    params->key, params->key_len, NULL, 0U,
				    NULL);
	if (rc != 0) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	if (params->metadata_len != 0UL) {
		rc = dev_assign_hash_extend(info->psa_hash_algo, &op,
					    HASH_OP_FLAG_UPDATE,
					    params->metadata,
					    params->metadata_len, NULL, 0U,
					    NULL);
		if (rc != 0) {
			return DEV_ASSIGN_STATUS_DEVICE_ERROR;
		}
	}

	rc = dev_assign_hash_extend(info->psa_hash_algo, &op,
				    HASH_OP_FLAG_FINISH, NULL, 0U,
				    digest->value, sizeof(digest->value),
				    &digest->len);
	if (rc != 0) {
		digest->len = 0U;
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Import an uncompressed point for the negotiated curve. Invalid key material
 * returns KEY_VALIDATION_ERROR. Library setup or allocation failures return
 * DEVICE_ERROR. Only a successful import leaves an initialized context.
 */
static int import_ec_key(mbedtls_ecdh_context *ecdh, mbedtls_ecp_group_id curve,
			 size_t key_len, const struct public_key_params *params)
{
	mbedtls_ecp_keypair kp;
	mbedtls_ecp_group grp;
	mbedtls_ecp_point pt;
	int rc;

	if ((params->key_len != key_len) || (params->metadata_len != 0UL)) {
		return DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR;
	}

	mbedtls_ecdh_init(ecdh);
	mbedtls_ecp_keypair_init(&kp);
	mbedtls_ecp_group_init(&grp);
	mbedtls_ecp_point_init(&pt);

	rc = mbedtls_ecp_group_load(&grp, curve);
	if (rc != 0) {
		goto out;
	}
	rc = mbedtls_ecp_point_read_binary(&grp, &pt, params->key, key_len);
	if (rc != 0) {
		goto out;
	}
	rc = mbedtls_ecp_check_pubkey(&grp, &pt);
	if (rc != 0) {
		goto out;
	}
	rc = mbedtls_ecp_set_public_key(curve, &kp, &pt);
	if (rc == 0) {
		rc = mbedtls_ecdh_get_params(ecdh, &kp, MBEDTLS_ECDH_OURS);
	}

out:
	mbedtls_ecp_point_free(&pt);
	mbedtls_ecp_group_free(&grp);
	mbedtls_ecp_keypair_free(&kp);
	if (rc == 0) {
		return DEV_ASSIGN_STATUS_SUCCESS;
	}
	mbedtls_ecdh_free(ecdh);
	if ((rc == MBEDTLS_ERR_ECP_BAD_INPUT_DATA) || (rc == MBEDTLS_ERR_ECP_INVALID_KEY)) {
		return DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR;
	}
	return DEV_ASSIGN_STATUS_DEVICE_ERROR;
}

/*
 * Import the RSA-3072 modulus and its public exponent. Only a valid key leaves
 * an initialized context. Report malformed input separately from import failure.
 */
static int import_rsa_key(mbedtls_rsa_context *rsa, const struct public_key_params *params)
{
	int rc;

	if ((params->key_len != RMI_ALGORITHM_RSASSA_3072_LEN) ||
	    (params->metadata_len == 0UL) || (params->metadata_len > sizeof(params->metadata))) {
		return DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR;
	}

	mbedtls_rsa_init(rsa);
	rc = mbedtls_rsa_import_raw(rsa, params->key, params->key_len, NULL, 0, NULL, 0,
				    NULL, 0, params->metadata, params->metadata_len);
	if (rc != 0) {
		mbedtls_rsa_free(rsa);
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	/* Import reads integers. Check the actual modulus width and exponent. */
	if ((mbedtls_rsa_get_bitlen(rsa) != 3072U) || (mbedtls_rsa_check_pubkey(rsa) != 0)) {
		mbedtls_rsa_free(rsa);
		return DEV_ASSIGN_STATUS_KEY_VALIDATION_ERROR;
	}
	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Install the shared-page key using this connection's negotiated algorithm.
 * Success replaces the input with its digest. Invalid key material returns
 * KEY_VALIDATION_ERROR. Setup and hashing failures return DEVICE_ERROR and
 * leave the negotiated connection available for a retry.
 */
static int dev_assign_set_pubkey(uintptr_t heap)
{
	libspdm_data_parameter_t parameter = { .location = LIBSPDM_DATA_LOCATION_CONNECTION };
	struct dev_assign_info *info = heap_start_to_dev_assign_info(heap);
	const struct public_key_params *params =
		(const struct public_key_params *)get_shared_mem_start();
	struct dev_set_pubkey_exit_shared *shared_ret;
	struct dev_obj_digest pubkey_digest;
	uint32_t sig_algo = 0U;
	size_t size = sizeof(sig_algo);
	libspdm_return_t status;
	void *data_ptr;
	int rc;

	if (info->pk_ctx.sig_algo != 0U) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	status = libspdm_get_data(info->libspdm_ctx, LIBSPDM_DATA_BASE_ASYM_ALGO,
				  &parameter, &sig_algo, &size);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	switch (sig_algo) {
	case SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P256:
		rc = import_ec_key(&info->pk_ctx.ecdh, MBEDTLS_ECP_DP_SECP256R1,
				   RMI_ALGORITHM_ECDSA_P256_LEN, params);
		break;
	case SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_ECDSA_ECC_NIST_P384:
		rc = import_ec_key(&info->pk_ctx.ecdh, MBEDTLS_ECP_DP_SECP384R1,
				   RMI_ALGORITHM_ECDSA_P384_LEN, params);
		break;
	case SPDM_ALGORITHMS_BASE_ASYM_ALGO_TPM_ALG_RSASSA_3072:
		rc = import_rsa_key(&info->pk_ctx.rsa, params);
		break;
	default:
		ERROR("PDEV_SET_PUBKEY: Invalid Signature algorithm: %u\n", sig_algo);
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}
	if (rc != DEV_ASSIGN_STATUS_SUCCESS) {
		return rc;
	}

	info->pk_ctx.sig_algo = sig_algo;
	parameter.additional_data[0] = info->cert_slot_id;
	data_ptr = (void *)&info->pk_ctx;
	status = libspdm_set_data(info->libspdm_ctx,
				  LIBSPDM_DATA_PEER_USED_CERT_CHAIN_PUBLIC_KEY,
				  &parameter, (void *)&data_ptr, sizeof(data_ptr));
	if (status != LIBSPDM_STATUS_SUCCESS) {
		dev_assign_unset_pubkey(info);
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	/*
	 * Return the digest of the public key, so that the Realm can check that
	 * the key used to authenticate the device is the key in the device
	 * certificate. The shared page holds the input parameters, which are
	 * not used after this point.
	 */
	rc = dev_assign_pubkey_digest(info, params, &pubkey_digest);
	if (rc != DEV_ASSIGN_STATUS_SUCCESS) {
		dev_assign_unset_pubkey(info);
		return rc;
	}
	shared_ret = (struct dev_set_pubkey_exit_shared *)get_shared_mem_start();
	(void)memcpy(&shared_ret->pubkey_digest, &pubkey_digest,
		     sizeof(shared_ret->pubkey_digest));

	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Returns the min heap size. This include libspdm context, libspdm secured
 * message context, libspdm scratch space, libspdm send recv buffer and
 * MbedTLS heap.
 */
static size_t get_min_heap_size(void)
{
	size_t total;

	/*
	 * As libspdm public headers do not export the type of libsdpm_context.
	 * RMM reserves 8192 bytes and check at runtime if the size is enough.
	 */
	assert(libspdm_get_context_size() <= PRIV_LIBSPDM_CONTEXT_SIZE);

	total = sizeof(struct dev_assign_info) +
		PRIV_LIBSPDM_SEND_RECV_BUF_SIZE +
		PRIV_LIBSPDM_CONTEXT_SIZE +
		PRIV_LIBSPDM_SCRATCH_BUF_SIZE +
		PRIV_LIBSPDM_MBEDTLS_HEAP_SIZE;

	return total;
}

static inline psa_algorithm_t rmi_to_psa_hash_algo(uint8_t rmi_hash_algo)
{
	if (rmi_hash_algo == RMI_HASH_SHA_256) {
		return PSA_ALG_SHA_256;
	} else if (rmi_hash_algo == RMI_HASH_SHA_512) {
		return PSA_ALG_SHA_512;
	} else if (rmi_hash_algo == RMI_HASH_SHA_384) {
		return PSA_ALG_SHA_384;
	}

	return PSA_ALG_NONE;
}

/* coverity[misra_c_2012_rule_5_8_violation:SUPPRESS] */
void *mbedtls_app_get_heap(void)
{
	struct dev_assign_info *info;

	info = heap_start_to_dev_assign_info((uintptr_t)get_heap_start());
	return &(info->mbedtls_heap_ctx);
}

/*
 * Clear all assigned buffers address that are used by CMA SPDM and call
 * libspdm_deinit_context to freeup the memory of contexts within the SPDM
 * context.
 */
static int dev_assign_deinit(uintptr_t heap)
{
	void *spdm_ctx;
	struct dev_assign_info *info;

	info = heap_start_to_dev_assign_info(heap);

	info->send_recv_buffer = NULL;
	info->scratch_buffer = NULL;
	info->mbedtls_heap_buf = NULL;

	/* Connection state related cleanup is handled by connection_deinit */
	spdm_ctx = info->libspdm_ctx;
	libspdm_deinit_context(spdm_ctx);
	return DEV_ASSIGN_STATUS_SUCCESS;
}

static int
dev_assign_set_pdev_stream_data(uintptr_t heap, unsigned long ide_sid, unsigned long rp_id)
{
	struct dev_assign_info *info;

	if (rp_id > (unsigned long)(UINT16_MAX)) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	info = heap_start_to_dev_assign_info(heap);
	info->ide_sid = ide_sid;
	info->rp_id = (uint16_t)rp_id;
	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Assigns buffers to various objects as mentioned in the below mapping starting
 * from start of EL0 heap. Note that send_recv_buffer must be first and
 * libspdm_context must be just before struct dsm as this is assumed in
 * spdm_to_dev_assign_info() macro.
 *
 *       --------------------------------
 *      |      send_recv_buffer          | PRIV_LIBSPDM_SEND_RECV_BUF_SIZE
 *      |--------------------------------|
 *      |    libspdm scratch_buffer      | PRIV_LIBSPDM_SCRATCH_BUF_SIZE
 *      |--------------------------------|
 *      |      MbedTLS heap buffer       | PRIV_LIBSPDM_MBEDTLS_HEAP_SIZE
 *      |--------------------------------|
 *      |  |     libspdm_context     |   | PRIV_DATA_LIBSPMD_CONTEXT_SIZE
 *      |--|                         |---|
 *      |  | struct dev_assign_info  |   | sizeof(struct dev_assign_info)
 *       --------------------------------
 *
 * Inits libspdm context using libspdm helper routines and registers send/recv
 * buffer acquire/release routines. Registers device send/recv callback handlers.
 *
 * This function suppresses few MISRA rule 10.1 violations, as the macros that
 * causes these violations are not declared as unsigned type and these macros
 * are from libspdm header files.
 */
static int dev_assign_init(uintptr_t el0_heap, size_t heap_size, struct dev_assign_params *params)
{
	libspdm_return_t status __unused;
	spdm_version_number_t cma_spdm_version;
	spdm_version_number_t cma_sspdm_version;
	libspdm_data_parameter_t parameter;
	struct dev_assign_info *info;
	void *spdm_ctx;
	uint32_t data32;
	uint16_t data16;
	uint8_t data8;
	size_t sb_size;

	if (heap_size < get_min_heap_size()) {
		ERROR("Min heap size 0x%lx expected. Current heap size = 0x%lx\n",
			get_min_heap_size(), heap_size);
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	if (params->cert_slot_id >= (uint8_t)SPDM_MAX_SLOT_COUNT) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	info = heap_start_to_dev_assign_info(el0_heap);

	info->send_recv_buffer = (void *)el0_heap;
	info->scratch_buffer =  (void *)((uintptr_t)info->send_recv_buffer +
			PRIV_LIBSPDM_SEND_RECV_BUF_SIZE);
	info->mbedtls_heap_buf = (void *)((uintptr_t)info->scratch_buffer +
			PRIV_LIBSPDM_SCRATCH_BUF_SIZE);
	info->libspdm_ctx = (void *)((uintptr_t)info->mbedtls_heap_buf +
			PRIV_LIBSPDM_MBEDTLS_HEAP_SIZE);
	info->cached_digest.len = 0U;
	info->cached_digest_type = CACHE_TYPE_NONE;

	assert((uintptr_t)spdm_to_dev_assign_info(info->libspdm_ctx) == (uintptr_t)info);

	VERBOSE("dev assign send_recv buf: 0x%p\n", info->send_recv_buffer);
	VERBOSE("dev assign scratch_buffer: 0x%p\n", info->scratch_buffer);
	VERBOSE("dev assign libspdm_ctx: 0x%p\n", info->libspdm_ctx);
	VERBOSE("dev assign info: 0x%p\n", (void *)info);


	/* Initialize the mbedTLS heap */
	mbedtls_memory_buffer_alloc_init(info->mbedtls_heap_buf, PRIV_LIBSPDM_MBEDTLS_HEAP_SIZE);

	/* Initialize DSM */
	info->dev_handle = params->dev_handle;
	info->cert_slot_id = params->cert_slot_id;
	info->has_ide = params->has_ide;
	info->bdf = params->bdf;
	if (info->has_ide) {
		info->ecam_addr = params->ecam_addr;
		/* Rootport ID and IDE SID is set on pdev stream connect */
	}
	info->spdm_cert_chain_digest_length = 0;
	info->spdm_request_len = 0;
	info->pk_ctx.sig_algo = 0U;
	info->session_id = 0U;

	info->psa_hash_algo = rmi_to_psa_hash_algo(params->rmi_hash_algo);

	/*
	 * Initialize SPDM and Secure SPDM context. 'spdm_ctx' is a combination
	 * of both SPDM context and secured message context.
	 */
	spdm_ctx = info->libspdm_ctx;
	status = libspdm_init_context(spdm_ctx);
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* Register device send/recv handlers */
	libspdm_register_device_io_func(spdm_ctx, spdm_send_message,
					spdm_receive_message);

	/*
	 * No transport encodings used as this is handled by NS host. So the
	 * transport_header_size and transport_tail_size are passed as 0.
	 */
	libspdm_register_transport_layer_func(spdm_ctx,
					      (uint32_t)CMA_MAX_SPDM_MSG_SIZE,
					      0U, /* transport_header_size */
					      0U, /* transport_tail_size */
					      spdm_transport_encode_message,
					      spdm_transport_decode_message);

	/* Register send/recv buffer acquire/release functions */
	libspdm_register_device_buffer_func(spdm_ctx,
					    (uint32_t)CMA_SENDER_BUFFER_SIZE,
					    (uint32_t)CMA_RECEIVER_BUFFER_SIZE,
					    spdm_acquire_sender_buffer,
					    spdm_release_sender_buffer,
					    spdm_acquire_receiver_buffer,
					    spdm_release_receiver_buffer);

	/* Set scratch buffer size */
	sb_size = libspdm_get_sizeof_required_scratch_buffer(spdm_ctx);

	VERBOSE("libspdm_context_size: 0x%lx\n", libspdm_get_context_size());
	VERBOSE("libspdm_scratch_buffer_size: 0x%lx\n", sb_size);
	VERBOSE("struct dev_assign_info size: 0x%lx\n", sizeof(struct dev_assign_info));

	assert(sb_size <= PRIV_LIBSPDM_SCRATCH_BUF_SIZE);
	libspdm_set_scratch_buffer(spdm_ctx, info->scratch_buffer, sb_size);

	/* Check libspdm context */
	if (!libspdm_check_context(spdm_ctx)) {
		assert(false);
	}

	/* Set SPDM version */
	(void)memset(&parameter, 0, sizeof(parameter));
	parameter.location = LIBSPDM_DATA_LOCATION_LOCAL;
	cma_spdm_version = (spdm_version_number_t)CMA_SPDM_VERSION <<
		SPDM_VERSION_NUMBER_SHIFT_BIT;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_SPDM_VERSION,
				  &parameter, &cma_spdm_version,
				  sizeof(cma_spdm_version));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* Set secured message version */
	(void)memset(&parameter, 0, sizeof(parameter));
	parameter.location = LIBSPDM_DATA_LOCATION_LOCAL;
	cma_sspdm_version = (spdm_version_number_t)CMA_SECURED_SPDM_VERSION <<
		SPDM_VERSION_NUMBER_SHIFT_BIT;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_SECURED_MESSAGE_VERSION,
				  &parameter, &cma_sspdm_version,
				  sizeof(cma_sspdm_version));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/*
	 * Set GET_CAPABILITY fields
	 * Note: DataTransferSize and MaxSPDMmsgSize is automatically set by
	 * libspdm during init connection based on CMA_SPDM_SENDER_BUFFER_SIZE
	 * and CMA_SPDM_MSG_SIZE_MAX respectivelky.
	 */
	(void)memset(&parameter, 0, sizeof(parameter));
	parameter.location = LIBSPDM_DATA_LOCATION_LOCAL;
	data8 = CMA_SPDM_GET_CAPABILITY_CT_EXPONENT;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_CAPABILITY_CT_EXPONENT,
				  &parameter, &data8, sizeof(data8));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data32 = CMA_SPDM_GET_CAPABILITIES_REQUEST_FLAGS;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_CAPABILITY_FLAGS,
				  &parameter, &data32, sizeof(data32));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* Set NEGOTIATE_ALGORITHMS fields */
	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data8 = CMA_SPDM_ALGORITHMS_MEASUREMENT_SPEC;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_MEASUREMENT_SPEC,
				  &parameter, &data8, sizeof(data8));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data8 = CMA_SPDM_ALGORITHMS_OTHER_PARAMS_SUPPORT;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_OTHER_PARAMS_SUPPORT,
				  &parameter, &data8, sizeof(data8));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data32 = CMA_SPDM_ALGORITHMS_BASE_ASYM_ALGOS;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_BASE_ASYM_ALGO,
				  &parameter, &data32, sizeof(data32));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data32 = CMA_SPDM_ALGORITHMS_BASE_HASH_ALGOS;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_BASE_HASH_ALGO,
				  &parameter, &data32, sizeof(data32));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data16 = CMA_SPDM_ALGORITHMS_DHE_GROUPS;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_DHE_NAME_GROUP,
				  &parameter, &data16, sizeof(data16));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data16 = CMA_SPDM_ALGORITHMS_AEAD_CIPHER_SUITES;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_AEAD_CIPHER_SUITE,
				  &parameter, &data16, sizeof(data16));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data16 = CMA_SPDM_ALGORITHMS_KEY_SCHEDULE;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_KEY_SCHEDULE,
				  &parameter, &data16, sizeof(data16));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/* coverity[misra_c_2012_rule_10_1_violation:SUPPRESS] */
	data16 = CMA_SPDM_ALGORITHMS_REQ_BASE_ASYM_ALGOS;
	status = libspdm_set_data(spdm_ctx, LIBSPDM_DATA_REQ_BASE_ASYM_ALG,
				  &parameter, &data16, sizeof(data16));
	assert(status == LIBSPDM_STATUS_SUCCESS);

	/*
	 * RMM does not maintain full certificate chain. Register function
	 * handler to skip certificate verification.
	 */
	libspdm_register_verify_spdm_cert_chain_func(spdm_ctx,
						     cma_spdm_verify_cert_chain);

	/* Assign the shared_buf. This serves as a marker that init is done. */
	info->shared_buf = (void *)params;

	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Run a communication command for the initialized instance at heap. The
 * caller owns the instance across yields. Return the command status after
 * publishing the final exit arguments.
 */
static unsigned long dev_assign_communicate_cmd_cmn(unsigned long func_id, uintptr_t heap)
{
	struct dev_assign_info *info = heap_start_to_dev_assign_info(heap);
	int ret;

	void *shared_buf = info->shared_buf;

	if (shared_buf == NULL) {
		ERROR("Dev_assign cmds called without init\n");
		return INT_TO_ULONG(DEV_ASSIGN_STATUS_DEVICE_ERROR);
	}

	copy_enter_args_from_shared(info);
	copy_op_params_from_shared(info);

	switch (func_id) {
	case DEVICE_ASSIGN_APP_FUNC_ID_CONNECT_INIT:
		ret = dev_assign_cmd_init_connection_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_SECURE_SESSION:
		ret = dev_assign_cmd_start_session_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP:
		ret = dev_assign_cmd_ide_setup(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT:
		ret = dev_assign_cmd_ide_disconnect(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION:
		ret = dev_assign_cmd_stop_connection_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_GET_MEASUREMENTS:
		ret = dev_assign_cmd_get_measurements_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_LOCK:
		ret = dev_tdisp_lock_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_REPORT:
		ret = dev_tdisp_report_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_START:
		ret = dev_tdisp_start_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_STOP:
		ret = dev_tdisp_stop_main(info);
		break;
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH:
		ret = dev_assign_ide_refresh_main(info);
		break;
	default:
		assert(false);
		return INT_TO_ULONG(DEV_ASSIGN_STATUS_DEVICE_ERROR);
	}

	/* Reset the exit flag on error */
	if (ret != 0) {
		info->exit_args.flags = 0;
	}

	/* Copy back the exit args to shared buf */
	copy_back_exit_args_to_shared(info);

	if ((info->exit_args.flags &
		(RMI_DEV_COMM_EXIT_FLAGS_REQ_CACHE_BIT |
		 RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT |
		 RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT |
		 RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT |
		 RMI_DEV_COMM_EXIT_FLAGS_RSP_RESET_BIT)) != 0U) {
		/*
		 * In case not all exit flags are zero then do an extra yield
		 * here, so the app can return with empty flags on the next
		 * communicate call, signalling to the host that the operation
		 * is finished
		 */
		assert((info->exit_args.flags & (RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT)) == 0U);
		el0_app_yield();
		copy_enter_args_from_shared(info);
		copy_back_exit_args_to_shared(info);
	}

	assert((info->exit_args.flags & (~RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT)) == 0U);

	return INT_TO_ULONG(ret);
}

/* coverity[misra_c_2012_rule_5_8_violation:SUPPRESS] */
unsigned long el0_app_entry_func(
	unsigned long func_id,
	unsigned long arg_0,
	unsigned long arg_1,
	unsigned long arg_2,
	unsigned long arg_3)
{
	uintptr_t heap = (uintptr_t)get_heap_start();

	(void)arg_1;
	(void)arg_2;
	(void)arg_3;

	switch (func_id) {
	case DEVICE_ASSIGN_APP_FUNC_ID_INIT:
	{
		uintptr_t shared = (uintptr_t)get_shared_mem_start();

		return (unsigned long)dev_assign_init(heap, arg_0,
			(struct dev_assign_params *)shared);
	}
	case DEVICE_ASSIGN_APP_FUNC_ID_CONNECT_INIT:
	case DEVICE_ASSIGN_APP_FUNC_ID_SECURE_SESSION:
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP:
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT:
	case DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION:
	case DEVICE_ASSIGN_APP_FUNC_ID_GET_MEASUREMENTS:
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_LOCK:
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_REPORT:
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_START:
	case DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_STOP:
	case DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH:
		return dev_assign_communicate_cmd_cmn(func_id, heap);
	case DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY:
		return (unsigned long)dev_assign_set_pubkey(heap);
	case DEVICE_ASSIGN_APP_FUNC_ID_DEINIT:
		return (unsigned long)dev_assign_deinit(heap);
	case DEVICE_ASSIGN_APP_FUNC_SET_PDEV_STREAM_DATA:
		return (unsigned long)dev_assign_set_pdev_stream_data(heap, arg_0, arg_1);
	default:
		assert(false);
		return (unsigned long)DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}
}
