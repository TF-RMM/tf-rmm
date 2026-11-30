/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <debug.h>
#include <host_realm.h>
#include <host_rhi.h>
#include <host_utils.h>
#include <mbedtls/sha256.h>
#include <mbedtls/sha512.h>
#include <minicoro.h>
#include <smc-rsi.h>
#include <string.h>

/* Unassigned vdev_id to validate VdevIdIsFree() failure handling. */
#define HOST_DA_FREE_VDEV_ID	(HOST_DA_VDEV_ID + 1UL)

static int realm_da_host_call(mco_coro *co, struct rsi_host_call *call)
{
	call->imm = 0U;
	g_rec_regs[0] = SMC_RSI_HOST_CALL;
	g_rec_regs[1] = REALM_BUFFER_IPA;
	realm_rsi_call(co);
	if (g_rec_regs[0] != RSI_SUCCESS) {
		ERROR("Realm DA RSI_HOST_CALL failed: 0x%lx\n", g_rec_regs[0]);
		return -1;
	}
	return 0;
}

static int realm_da_discover(mco_coro *co)
{
	struct rsi_host_call *call =
		(struct rsi_host_call *)host_realm_get_realm_data_1();
	const unsigned long required = RHI_DA_FEATURE_OBJECT_SIZE |
				       RHI_DA_FEATURE_OBJECT_READ |
				       RHI_DA_FEATURE_VDEV_GET_MEASUREMENTS;

	(void)memset(call, 0, sizeof(*call));
	call->gprs[0] = RHI_DA_VERSION;
	if ((realm_da_host_call(co, call) != 0) ||
	    (call->gprs[0] != RHI_DA_VERSION_1_0)) {
		ERROR("Realm: RHI DA version 1.0 is unavailable\n");
		return -1;
	}
	(void)memset(call, 0, sizeof(*call));
	call->gprs[0] = RHI_DA_FEATURES;
	if ((realm_da_host_call(co, call) != 0) ||
	    (call->gprs[0] == SMC_NOT_SUPPORTED) ||
	    ((call->gprs[0] & required) != required)) {
		ERROR("Realm: required RHI DA calls are unavailable\n");
		return -1;
	}
	INFO(" > Realm: RHI DA v1.0 discovered (features=0x%lx)\n", call->gprs[0]);
	return 0;
}

/* Request fresh measurements through the fake-host RHI. */
static int realm_da_request_measurements(mco_coro *co, unsigned long vdev_id,
					const unsigned char nonce[VDEV_MEAS_PARAM_NONCE_LEN])
{
	struct rsi_host_call *call =
		(struct rsi_host_call *)host_realm_get_realm_data_1();
	struct rhi_vdev_get_measurement_params *params = host_realm_get_rhi_buffer();

	(void)memset(params, 0, sizeof(*params));
	(void)memcpy(params->nonce, nonce, sizeof(params->nonce));
	(void)memset(call, 0, sizeof(*call));
	call->gprs[0] = RHI_DA_VDEV_GET_MEASUREMENTS;
	call->gprs[1] = vdev_id;
	call->gprs[2] = (uintptr_t)params;
	if (realm_da_host_call(co, call) != 0) {
		return -1;
	}
	if (call->gprs[0] != RHI_DA_SUCCESS) {
		ERROR("Realm measurement retrieval failed: %lu\n", call->gprs[0]);
		return -1;
	}
	return 0;
}

/* Read one cached object that fits in the shared page. */
static int realm_da_read_cache(mco_coro *co, unsigned long vdev_id,
			      unsigned long object, unsigned char *buffer,
			      size_t capacity, size_t *length)
{
	struct rsi_host_call *call =
		(struct rsi_host_call *)host_realm_get_realm_data_1();
	const void *shared = host_realm_get_rhi_buffer();
	size_t total;

	*length = 0U;
	(void)memset(call, 0, sizeof(*call));
	call->gprs[0] = RHI_DA_OBJECT_SIZE;
	call->gprs[1] = vdev_id;
	call->gprs[2] = object;
	if ((realm_da_host_call(co, call) != 0) ||
	    (call->gprs[0] != RHI_DA_SUCCESS)) {
		ERROR("Realm: RHI_DA_OBJECT_SIZE failed\n");
		return -1;
	}
	total = call->gprs[1];
	if ((total == 0U) || (total > capacity) || (total > GRANULE_SIZE)) {
		ERROR("Invalid cached device object length\n");
		return -1;
	}

	/* Read the entire object from offset zero. */
	(void)memset(call, 0, sizeof(*call));
	call->gprs[0] = RHI_DA_OBJECT_READ;
	call->gprs[1] = vdev_id;
	call->gprs[2] = object;
	call->gprs[3] = (uintptr_t)shared;
	call->gprs[4] = total;
	if ((realm_da_host_call(co, call) != 0) ||
	    (call->gprs[0] != RHI_DA_SUCCESS)) {
		ERROR("Realm: RHI_DA_OBJECT_READ failed\n");
		return -1;
	}
	if (call->gprs[1] != total) {
		ERROR("Invalid cached device object read length\n");
		return -1;
	}
	(void)memcpy(buffer, shared, total);

	*length = total;
	return 0;
}

/* Fetch cached plaintext through the RHI and check the RMM-provided digest. */
static int realm_da_validate_cache(mco_coro *co, unsigned long vdev_id,
				   unsigned long object, unsigned char hash_algo,
				   const unsigned char *expected_digest)
{
	unsigned char cache[GRANULE_SIZE];
	unsigned char digest[RSI_VDEV_MEAS_DIGEST_LEN];
	size_t total;
	size_t digest_len;
	int rc;

	if (realm_da_read_cache(co, vdev_id, object, cache, sizeof(cache),
			       &total) != 0) {
		return -1;
	}

	switch (hash_algo) {
	case RSI_HASH_SHA_256:
		digest_len = 32U;
		rc = mbedtls_sha256(cache, total, digest, 0);
		break;
	case RSI_HASH_SHA_384:
		digest_len = 48U;
		rc = mbedtls_sha512(cache, total, digest, 1);
		break;
	case RSI_HASH_SHA_512:
		digest_len = 64U;
		rc = mbedtls_sha512(cache, total, digest, 0);
		break;
	default:
		ERROR("Unsupported device hash algorithm: %u\n", hash_algo);
		return -1;
	}
	if ((rc != 0) || (memcmp(digest, expected_digest, digest_len) != 0)) {
		ERROR("Cached device object %lu digest mismatch\n", object);
		return -1;
	}
	INFO(" > Realm: verified device object %lu (%zu bytes)\n", object, total);
	return 0;
}

/* Retrieve measurements twice to check cache replacement and freshness. */
void realm_da_measurements_coro(mco_coro *co)
{
	const void *realm_buffer = (const void *)host_realm_get_realm_data_1();
	struct rsi_vdev_info info;
	unsigned char nonce[VDEV_MEAS_PARAM_NONCE_LEN];
	unsigned long meas_seq;
	unsigned long lock_seq;

	if (realm_da_discover(co) != 0) {
		goto out_error;
	}

	/* Snapshot freshness independently of the earlier GET_INFO exercise. */
	g_rec_regs[0] = SMC_RSI_VDEV_GET_INFO;
	g_rec_regs[1] = HOST_DA_VDEV_ID;
	g_rec_regs[2] = REALM_BUFFER_IPA;
	realm_rsi_call(co);
	if (g_rec_regs[0] != RSI_SUCCESS) {
		ERROR("RSI_VDEV_GET_INFO before measurements failed: 0x%lx\n",
		      g_rec_regs[0]);
		goto out_error;
	}
	(void)memcpy(&info, realm_buffer, sizeof(info));
	meas_seq = info.meas_seq;
	lock_seq = info.lock_seq;

	for (unsigned int round = 0U; round < 2U; round++) {
		/* Distinct deterministic nonces for this fake-host exercise. */
		for (size_t i = 0U; i < sizeof(nonce); i++) {
			nonce[i] = (unsigned char)(round * sizeof(nonce) + i + 1U);
		}
		INFO(" > Realm: measurement nonce (round %u):", round + 1U);
		for (size_t i = 0U; i < sizeof(nonce); i++) {
			INFO(" %02x", (unsigned int)nonce[i]);
		}
		INFO("\n");

		if (realm_da_request_measurements(co, HOST_DA_VDEV_ID, nonce) != 0) {
			goto out_error;
		}

		g_rec_regs[0] = SMC_RSI_VDEV_GET_INFO;
		g_rec_regs[1] = HOST_DA_VDEV_ID;
		g_rec_regs[2] = REALM_BUFFER_IPA;
		realm_rsi_call(co);
		if (g_rec_regs[0] != RSI_SUCCESS) {
			ERROR("RSI_VDEV_GET_INFO after measurements failed: 0x%lx\n",
			      g_rec_regs[0]);
			goto out_error;
		}
		/* Preserve the digests before reusing the page for host calls. */
		(void)memcpy(&info, realm_buffer, sizeof(info));
		INFO("info.meas_seq: 0x%lx\n", info.meas_seq);
		INFO("meas_seq: 0x%lx\n", meas_seq);
		if ((info.meas_seq != meas_seq + 1UL) ||
		    (info.lock_seq != lock_seq) ||
		    (info.state != RSI_VDEV_STATE_LOCKED)) {
			ERROR("Unexpected VDEV state or measurement sequence\n");
			goto out_error;
		}
		meas_seq = info.meas_seq;

		if ((realm_da_validate_cache(co, HOST_DA_VDEV_ID,
					     RHI_DA_DEV_VCA,
					     info.hash_algo, info.vca_digest) != 0) ||
		    (realm_da_validate_cache(co, HOST_DA_VDEV_ID,
					     RHI_DA_DEV_MEASUREMENTS,
					     info.hash_algo, info.meas_digest) != 0)) {
			goto out_error;
		}
		INFO(" > Realm: SPDM measurement retrieval verified (meas_seq=%lu)\n",
		     meas_seq);
	}
	g_realm_ret = ARM_EXCEPTION_FIQ_LEL;
	return;

out_error:
	g_realm_ret = ARM_EXCEPTION_SYNC_LEL;
}

/*
 * DA RSI coroutine.
 * Uses shared g_rec_regs/g_realm_ret from host_realm_attest_rsi.c.
 */
void realm_da_rsi_coro(mco_coro *co)
{
	const struct rsi_vdev_info *vdev_info;
	unsigned long vsmmu;

	INFO("###########################\n");
	INFO("# Hello World from a Realm!\n");
	INFO("###########################\n");

	/*
	 * Call 1: RSI_VDEV_GET_INFO with free VDEV id.
	 * Should return RSI_ERROR_INPUT
	 */
	INFO(" > Realm: Calling RSI_VDEV_GET_INFO: invalid vdev_id & valid IPA\n");
	g_rec_regs[0] = SMC_RSI_VDEV_GET_INFO;
	g_rec_regs[1] = HOST_DA_FREE_VDEV_ID;		/* Invalid vdev_id */
	g_rec_regs[2] = REALM_BUFFER_IPA;		/* Valid IPA */
	realm_rsi_call(co);

	if (g_rec_regs[0] != RSI_ERROR_INPUT) {
		ERROR("Expected RSI_ERROR_INPUT for free VDEV id, got 0x%lx\n",
		      g_rec_regs[0]);
		g_realm_ret = ARM_EXCEPTION_SYNC_LEL;
		return;
	}

	/*
	 * Call 2: RSI_VDEV_GET_INFO with valid VDEV id but invalid IPA.
	 * Should return RSI_ERROR_INPUT
	 */
	INFO(" > Realm: Calling RSI_VDEV_GET_INFO: valid vdev_id & invalid IPA\n");
	g_rec_regs[0] = SMC_RSI_VDEV_GET_INFO;
	g_rec_regs[1] = HOST_DA_VDEV_ID;		/* Valid vdev_id */
	g_rec_regs[2] = REALM_BUFFER_IPA_2;		/* Invalid IPA */
	realm_rsi_call(co);

	if (g_rec_regs[0] != RSI_ERROR_INPUT) {
		ERROR("Expected RSI_ERROR_INPUT for EMPTY RIPAS, got 0x%lx\n",
		      g_rec_regs[0]);
		g_realm_ret = ARM_EXCEPTION_SYNC_LEL;
		return;
	}

	/*
	 * Call 3: RSI_VDEV_GET_INFO with valid VDEV id and valid IPA.
	 * Should return RSI_SUCCESS
	 */
	INFO(" > Realm: Calling RSI_VDEV_GET_INFO: valid vdev_id & valid IPA\n");
	g_rec_regs[0] = SMC_RSI_VDEV_GET_INFO;
	g_rec_regs[1] = HOST_DA_VDEV_ID;		/* Valid vdev_id */
	g_rec_regs[2] = REALM_BUFFER_IPA;		/* Valid IPA */
	realm_rsi_call(co);

	INFO(" > Realm: RSI_VDEV_GET_INFO with valid arg completed\n");
	if (g_rec_regs[0] != RSI_SUCCESS) {
		ERROR("RSI_VDEV_GET_INFO failed 0x%lx\n", g_rec_regs[0]);
		g_realm_ret = ARM_EXCEPTION_SYNC_LEL;
		return;
	}

	vdev_info = (const struct rsi_vdev_info *)host_realm_get_realm_data_1();
	assert(vdev_info != NULL);

	vsmmu = EXTRACT(RSI_VDEV_FLAGS_VSMMU, vdev_info->flags);
	INFO("=================================================\n");
	INFO(" vdev_info (IPA=0x%lx, VA=0x%lx)\n",
	     (unsigned long)REALM_BUFFER_IPA, (unsigned long)vdev_info);
	INFO(" flags=0x%lx (vsmmu=%lu)\n", vdev_info->flags, vsmmu);
	INFO(" cert_id=0x%lx\n", vdev_info->cert_id);
	INFO(" hash_algo=%u\n", (unsigned int)vdev_info->hash_algo);
	INFO(" lock_seq=0x%lx\n", vdev_info->lock_seq);
	INFO(" meas_seq=0x%lx\n", vdev_info->meas_seq);
	INFO(" report_seq=0x%lx\n", vdev_info->report_seq);
	INFO(" format_type=%u\n", (unsigned int)vdev_info->format_type);
	INFO(" format_version=0x%lx\n", vdev_info->format_version);
	INFO(" state=%u\n", (unsigned int)vdev_info->state);
	INFO(" vsmmu_addr=0x%lx\n", vdev_info->vsmmu_addr);
	INFO(" vsmmu_vsid=0x%lx\n", vdev_info->vsmmu_vsid);

	VERBOSE(" vca_digest (%u bytes):", RSI_VDEV_VCA_DIGEST_LEN);
	print_buf(vdev_info->vca_digest, RSI_VDEV_VCA_DIGEST_LEN);
	VERBOSE(" cert_digest (%u bytes):", RSI_VDEV_CERT_DIGEST_LEN);
	print_buf(vdev_info->cert_digest, RSI_VDEV_CERT_DIGEST_LEN);
	VERBOSE(" pubkey_digest (%u bytes):", RSI_VDEV_PUBKEY_DIGEST_LEN);
	print_buf(vdev_info->pubkey_digest, RSI_VDEV_PUBKEY_DIGEST_LEN);
	VERBOSE(" meas_digest (%u bytes):", RSI_VDEV_MEAS_DIGEST_LEN);
	print_buf(vdev_info->meas_digest, RSI_VDEV_MEAS_DIGEST_LEN);
	VERBOSE(" report_digest (%u bytes):", RSI_VDEV_REPORT_DIGEST_LEN);
	print_buf(vdev_info->report_digest, RSI_VDEV_REPORT_DIGEST_LEN);

	INFO("=================================================\n");
	g_realm_ret = ARM_EXCEPTION_FIQ_LEL;
}
