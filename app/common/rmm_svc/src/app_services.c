/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app.h>
#include <app_common.h>
#include <app_services.h>
#include <assert.h>
#include <attest_services.h>
#include <buffer.h>
#include <console.h>
#include <cpuid.h>
#include <debug.h>
#include <dev_assign_ide.h>
#include <dev_assign_pdev.h>
#include <errno.h>
#include <granule.h>
#include <random_app.h>
#include <rmm_el3_ifc.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

typedef void (*app_service_func)(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result);

struct ns_rw_data {
	uintptr_t app_buf;
	unsigned long ns_addr;
	bool valid;
};

/* Save messages for logging to prevent interleaving */
struct log_message_buf {
	size_t len;
	char message[GRANULE_SIZE - sizeof(size_t)];
};

COMPILER_ASSERT(sizeof(struct log_message_buf) == GRANULE_SIZE);
static struct log_message_buf log_messages[MAX_CPUS];


/*
 * This service buffers the characters in a per-cpu basis until
 * a terminating character, newline character or the flush flag
 * is set. Then the contents are flushed to the console. If the
 * flush flag is set, content in arg0 is ignored.
 *
 * Arguments:
 *  - arg0: The character to be printed/buffered
 *  - arg1: Flag to flush the buffered message
*/
static void app_service_print(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	char character = (char)arg0;
	unsigned int cpuid = my_cpuid();
	struct log_message_buf *buf = &log_messages[cpuid];
	size_t message_max = sizeof(buf->message);

	(void)app_data;
	(void)arg2;
	(void)arg3;
	(void)result;

	/* Flush buffer if flag is set or terminating character */
	if ((arg1 != 0U) || (character == '\0') || (character == '\n')) {
		/* Check if buffer is empty */
		if ((buf->len == 0U) && (character != '\n')) {
			return;
		}

		/* Append the newline character if exists */
		if ((character == '\n') && (buf->len < (message_max - 2U))) {
			buf->message[buf->len] = '\n';
			buf->len++;
		}

		/* Null terminate the message */
		buf->message[buf->len] = '\0';

		/* Flush the buffered message to console */
		rmm_log("%s", buf->message);

		/* Clear the buffer for next message */
		buf->len = 0;
		return;
	}

	/* Only continue writing the message if under buffer size */
	if (buf->len < (message_max - 1U)) {
		buf->message[buf->len] = character;
		buf->len++;
	} else {
		/*
		 * Dump truncated message on first overflow, then mark buffer
		 * as overflowed (len == message_max) to suppress repeated
		 * truncation messages for subsequent characters.
		 */
		if (buf->len == (message_max - 1U)) {
			buf->message[buf->len] = '\0';
			rmm_log("Message truncated on CPU %u: %s\n", cpuid, buf->message);
			buf->len = message_max;
		}
	}
}

static void app_service_get_random(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	size_t len = arg0;
	int ret;
	bool unmap_shared_page = false;

	(void)arg1;
	(void)arg2;
	(void)arg3;

	if (len >= GRANULE_SIZE) {
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}

	/* TODO: The random app generates the random values to the shared memory between
	 * RMM and random app. that gets copied to buf. That's gets copied to the shared
	 * memory between RMM and calling app. This should be optimised.
	 */

	struct app_data_cfg *random_app_data = random_app_get_data_cfg();

	if (app_data->el2_shared_page == NULL) {
		app_map_shared_page(app_data);
		unmap_shared_page = true;
	}

	/* Pass the caller app's shared page as buf to the random app stub. */
	assert(app_data->el2_shared_page != NULL);
	ret = random_app_prng_get_random(random_app_data, app_data->el2_shared_page, len);

	if (unmap_shared_page) {
		app_unmap_shared_page(app_data);
	}

	result->x0 = ret;
}

static void app_service_get_realm_attestation_key(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	uintptr_t buf;
	size_t attest_key_size;
	struct service_get_realm_attestation_key_struct *shared_page;

	(void)arg0;
	(void)arg1;
	(void)arg2;
	(void)arg3;

	/*
	 * Get the realm attestation key. The key is retrieved in raw format.
	 */
	buf = rmm_el3_ifc_get_shared_buf_locked();

	if (rmm_el3_ifc_get_realm_attest_key(buf,
				rmm_el3_ifc_get_shared_buf_size(),
				&attest_key_size,
				ATTEST_KEY_CURVE_ECC_SECP384R1) != 0) {
		rmm_el3_ifc_release_shared_buf();
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}

	if (attest_key_size >= APP_MAX_ATTEST_KEY_SIZE) {
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}

	shared_page = app_data->el2_shared_page;
	assert(shared_page != NULL);
	shared_page->attest_key_buf_size = attest_key_size;
	(void)memcpy((void *)shared_page->attest_key_buf,
		     (void *)buf, shared_page->attest_key_buf_size);

	/* Clear the private key from the buffer */
	(void)memset((uint8_t *)buf, 0, attest_key_size);

	rmm_el3_ifc_release_shared_buf();
}

static void app_service_get_platform_token(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	size_t current_hunk_len = 0;
	size_t bytes_remaining = 0;
	size_t hash_size = arg0;
	int ret;
	uintptr_t shared_buf;
	void *shared_page_void;
	struct service_get_platform_token_struct *shared_page_get_plat_token;

	size_t service_token_buf_len = sizeof(shared_page_get_plat_token->token_hunk_buf);

	(void)arg1;
	(void)arg2;
	(void)arg3;

	if (hash_size >= GRANULE_SIZE) {
		result->x0 =  (uint64_t)(-EINVAL);
		return;
	}

	shared_buf = rmm_el3_ifc_get_shared_buf_locked();

	shared_page_void = app_data->el2_shared_page;
	assert(shared_page_void != NULL);
	(void)memcpy((void *)shared_buf, shared_page_void, hash_size);

	do {
		ret = rmm_el3_ifc_get_platform_token(
			shared_buf,
			service_token_buf_len,
			hash_size,
			&current_hunk_len,
			&bytes_remaining);
	} while (ret == E_RMM_AGAIN);

	if (ret != E_RMM_OK) {
		assert(ret != 0);
		rmm_el3_ifc_release_shared_buf();
		result->x0 = (uint64_t)ret;
		return;
	}

	shared_page_get_plat_token = app_data->el2_shared_page;
	assert(shared_page_get_plat_token != NULL);
	assert(current_hunk_len <= GRANULE_SIZE);
	assert(current_hunk_len <= sizeof(shared_page_get_plat_token->token_hunk_buf));
	/* coverity[misra_c_2012_rule_21_18_violation:SUPPRESS] */
	(void)memcpy((void *)shared_page_get_plat_token->token_hunk_buf, (void *)shared_buf, current_hunk_len);
	rmm_el3_ifc_release_shared_buf();

	shared_page_get_plat_token->token_hunk_len = current_hunk_len;
	shared_page_get_plat_token->remaining_len = bytes_remaining;
}

#if ATTEST_EL3_TOKEN_SIGN
static void app_service_get_realm_attest_pub_key_from_el3(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	uintptr_t buf;
	size_t attest_key_size;
	struct service_get_realm_attestation_pub_key_struct *shared_page;

	(void)arg0;
	(void)arg1;
	(void)arg2;
	(void)arg3;

	/*
	 * Get the realm attestation key. The key is retrieved in raw format.
	 */
	buf = rmm_el3_ifc_get_shared_buf_locked();

	/* When EL3 service is used for attestation, EL3 returns public key in raw format */
	if (rmm_el3_ifc_get_realm_attest_pub_key_from_el3(buf,
			rmm_el3_ifc_get_shared_buf_size(),
			&attest_key_size,
			ATTEST_KEY_CURVE_ECC_SECP384R1) != 0) {
		rmm_el3_ifc_release_shared_buf();
		result->x0 = -EINVAL;
		return;
	}

	shared_page = app_data->el2_shared_page;
	assert(attest_key_size <= sizeof(shared_page->attest_pub_key_buf));
	shared_page->attest_pub_key_buf_size = attest_key_size;
	memcpy((void *)&(shared_page->attest_pub_key_buf), (const void *)buf, attest_key_size);
	rmm_el3_ifc_release_shared_buf();
}

static void app_service_el3_token_sign_queue_try_enqueue(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	struct service_el3_token_sign_request *request = app_data->el2_shared_page;

	(void)arg0;
	(void)arg1;
	(void)arg2;
	(void)arg3;

	result->x0 = el3_token_sign_queue_try_enqueue(request);
}

static void app_service_el3_ifc_el3_token_sign_supported(struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	(void)app_data;
	(void)arg0;
	(void)arg1;
	(void)arg2;
	(void)arg3;

	result->x0 = rmm_el3_ifc_el3_token_sign_supported();
}
#endif

static struct ns_rw_data validate_and_get_ns_rw_data(struct app_data_cfg *app_data,
	unsigned long app_buf_id,
	unsigned long app_buf_offset,
	unsigned long ns_addr,
	unsigned long buf_len,
	bool force_alignment)
{
	struct ns_rw_data rw_data = { 0U, 0UL, false };
	uintptr_t app_buf = 0;

	if ((app_buf_id != APP_SERVICE_RW_NS_BUF_SHARED) &&
	    (app_buf_id != APP_SERVICE_RW_NS_BUF_HEAP)) {
		ERROR("%s called with invalid app_buf_id 0x%lx\n", __func__, app_buf_id);
		return rw_data;
	}

	/* Based on app_buf_id, work out the size of app buffer */
	unsigned long app_buf_size = (app_buf_id == APP_SERVICE_RW_NS_BUF_SHARED) ?
		GRANULE_SIZE : app_data->heap_size;

	if ((app_buf_offset > app_buf_size) ||
	    ((app_buf_size - app_buf_offset) < buf_len)) {
		ERROR("%s called with invalid buf offset 0x%lx or len 0x%lx\n",
				__func__, app_buf_offset, buf_len);
		return rw_data;
	}

	if (force_alignment) {
		if ((!ALIGNED(buf_len, 8U)) ||
		    (!ALIGNED(app_buf_offset, 8U))) {
			ERROR("%s called with unaligned buf offset 0x%lx or len 0x%lx\n",
					__func__, app_buf_offset, buf_len);
			return rw_data;
		}
	}

	if (app_buf_id == APP_SERVICE_RW_NS_BUF_SHARED) {
		app_buf = (uintptr_t)app_data->el2_shared_page + app_buf_offset;
	} else {
		app_buf = (uintptr_t)app_get_heap_ptr(app_data) + app_buf_offset;
	}

	unsigned long ns_addr_offset = ns_addr & ~GRANULE_MASK;

	/* The data rw should not cross page boundary as only the single NS page
	 * is mapped.
	 */
	if (((ns_addr_offset + buf_len) > SZ_4K) || (!ALIGNED(ns_addr_offset, 8U))) {
		ERROR("%s called with invalid ns addr 0x%lx.\n",
				__func__, ns_addr);
		return rw_data;
	}

	rw_data.app_buf = app_buf;
	rw_data.ns_addr = ns_addr;
	rw_data.valid = true;
	return rw_data;
}

/*
 * Service to write to NS Address from app shared page or shared heap
 * with specified offset and length.
 *
 * Arguments:
 *	arg0 - App Buffer identifier (one of APP_SERVICE_RW_NS_BUF_*)
 *	arg1 - App Buffer offset.
 *	arg2 - NS buf physical address (must be 8 byte aligned)
 *	arg3 - Length to write
 *
 * The App buffer offset + Length must be either less that PAGE_SIZE or heap_size,
 * depending on App Buffer identifier. This is a sanity check to ensure that
 * buffer is in App VA space. Similarly the NS Address write must be within the
 * page. It is assumed that app buffer is already mapped in RMM S1 MMU.
 * The aligned offset is returned back to the caller in the shared page.
 *
 * Return:
 *	0	- Success
 *	-EINVAL	- Failure
 */
static void app_service_write_to_ns_buf(struct app_data_cfg *app_data,
	unsigned long app_buf_id,
	unsigned long app_buf_offset,
	unsigned long ns_addr,
	unsigned long buf_len,
	struct app_service_result *result)
{
	bool ns_access_ok;
	size_t gr_offset;
	size_t *shared_page;
	struct ns_rw_data rw_data = validate_and_get_ns_rw_data(app_data, app_buf_id,
		app_buf_offset, ns_addr, buf_len, false);

	if (!rw_data.valid) {
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}

	ns_access_ok = ns_buffer_write_unaligned_addr(SLOT_NS,
		rw_data.ns_addr & GRANULE_MASK,
		(unsigned int)rw_data.ns_addr, buf_len,
		(void *)rw_data.app_buf, &gr_offset);
	if (!ns_access_ok) {
		ERROR("%s ns buffer read failed for ns addr 0x%lx and app_buf 0x%lx\n",
				__func__, ns_addr, rw_data.app_buf);
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}
	shared_page = (size_t *)app_data->el2_shared_page;
	assert(shared_page != NULL);
	/* coverity[misra_c_2012_rule_9_1_violation:SUPPRESS] */
	*shared_page = gr_offset;
}

/*
 * Service to read from NS Address to app shared page or shared heap
 * with specified offset and length.
 *
 * Arguments:
 *	arg0 - App Buffer identifier (one of APP_SERVICE_RW_NS_BUF_*)
 *	arg1 - App Buffer offset (must be 8 byte aligned).
 *	arg2 - NS buf physical address (must be 8 byte aligned)
 *	arg3 - Length to read (must be 8 byte aligned)
 *
 * The App buffer offset + Length must be either less that PAGE_SIZE or heap_size,
 * depending on App Buffer identifier. This is a sanity check to ensure that
 * buffer is in App VA space. Similarly the NS Address read must be within the
 * page. It is assumed that app buffer is already mapped in RMM S1 MMU.
 *
 * Return:
 *	0	- Success
 *	-EINVAL	- Failure
 */
static void app_service_read_from_ns_buf_aligned(struct app_data_cfg *app_data,
	unsigned long app_buf_id,
	unsigned long app_buf_offset,
	unsigned long ns_addr,
	unsigned long buf_len,
	struct app_service_result *result)
{
	bool ns_access_ok;
	struct ns_rw_data rw_data = validate_and_get_ns_rw_data(app_data, app_buf_id,
		app_buf_offset, ns_addr, buf_len, true);

	if (!rw_data.valid) {
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}

	ns_access_ok = ns_buffer_read_addr(SLOT_NS, rw_data.ns_addr & GRANULE_MASK,
		(unsigned int)rw_data.ns_addr, buf_len,
		(void *)rw_data.app_buf);
	if (!ns_access_ok) {
		ERROR("%s ns buffer read failed for ns addr 0x%lx and app_buf 0x%lx\n",
				__func__, ns_addr, rw_data.app_buf);
		result->x0 = (uint64_t)(-EINVAL);
		return;
	}
}

/*
 * Recover the locked, mapped PDEV from its embedded DA app configuration.
 * Other apps need not have a containing PDEV, so reject them before deriving
 * the enclosing object. Return NULL if the app is not a DA app or owner_id
 * differs from the PA represented by the PDEV's fine granule. The caller
 * keeps that granule locked throughout lookup and use of the returned context.
 */
static struct dev_assign_ide_ctx *app_service_ide_ctx(struct app_data_cfg *app_data,
						      unsigned long owner_id)
{
	struct pdev *pd;

	if (app_data->app_id != RMM_DEV_ASSIGN_APP_ID) {
		return NULL;
	}

	pd = (struct pdev *)((uintptr_t)app_data -
			    offsetof(struct pdev, da_app_data));
	return (tr_granule_addr(pd->g_pdev) == owner_id) ? &pd->ide_km : NULL;
}

/*
 * Program an IDE key and IV using the locked, mapped PDEV context.
 * Validate EL0's PDEV address against its granule before passing it to the IDE library.
 * Return a generic errno; EL2 retains pending work and collected results.
 */
static void app_service_rp_ide_key_program(struct app_data_cfg *app_data,
				      unsigned long kslot,
				      unsigned long is_rx,
				      unsigned long sub_stream,
				      unsigned long arg3,
				      struct app_service_result *result)
{
	struct service_rp_ide_op_struct *params;
	struct dev_assign_ide_ctx *ctx;
	unsigned long pdev_addr;
	struct el3_ifc_rp_ide_iv iv;
	int rc;

	(void)arg3;

	assert(app_data->el2_shared_page != NULL);
	params = (struct service_rp_ide_op_struct *)app_data->el2_shared_page;
	pdev_addr = params->owner_id;
	ctx = app_service_ide_ctx(app_data, pdev_addr);
	if (ctx == NULL) {
		result->x0 = (uint64_t)-EINVAL;
		return;
	}

	/* pci_ide_km_aes_256_gcm_key_buffer_t uses 8 bytes for IV */
	iv.iq_w0 = (unsigned long)params->iv[0] |
		  ((unsigned long)params->iv[1] << 32U);
	iv.iq_w1 = 0U;

	assert(sizeof(params->key) == sizeof(struct el3_ifc_rp_ide_key));
	rc = dev_assign_ide_key_prog(params->ecam_addr, params->rp_id,
				     kslot, ((is_rx != 0U) ? 1U : 0U),
				     sub_stream, params->ide_sid,
				     (struct el3_ifc_rp_ide_key *)&params->key,
				     &iv, ctx, pdev_addr);

	result->x0 = (uint64_t)rmm_errno_to_generic_errno(rc);
}

/*
 * Activate an IDE keyset using the locked, mapped PDEV context.
 * Validate EL0's PDEV address against its granule before passing it to the IDE library.
 * Return a generic errno; EL2 retains pending work and collected results.
 */
static void app_service_rp_ide_key_set_go(struct app_data_cfg *app_data,
				      unsigned long kslot,
				      unsigned long is_rx,
				      unsigned long sub_stream,
				      unsigned long arg3,
				      struct app_service_result *result)
{
	struct service_rp_ide_op_struct *params;
	struct dev_assign_ide_ctx *ctx;
	unsigned long pdev_addr;
	int rc;

	(void)arg3;

	assert(app_data->el2_shared_page != NULL);
	params = (struct service_rp_ide_op_struct *)app_data->el2_shared_page;
	pdev_addr = params->owner_id;
	ctx = app_service_ide_ctx(app_data, pdev_addr);
	if (ctx == NULL) {
		result->x0 = (uint64_t)-EINVAL;
		return;
	}

	rc = dev_assign_ide_key_set_go(params->ecam_addr, params->rp_id,
				       kslot, ((is_rx != 0U) ? 1U : 0U),
				       sub_stream, params->ide_sid,
				       ctx, pdev_addr);

	result->x0 = (uint64_t)rmm_errno_to_generic_errno(rc);
}

/*
 * Stop an IDE keyset using the locked, mapped PDEV context.
 * Validate EL0's PDEV address against its granule before passing it to the IDE library.
 * Return a generic errno; EL2 retains pending work and collected results.
 */
static void app_service_rp_ide_key_set_stop(struct app_data_cfg *app_data,
				      unsigned long kslot,
				      unsigned long is_rx,
				      unsigned long sub_stream,
				      unsigned long arg3,
				      struct app_service_result *result)
{
	struct service_rp_ide_op_struct *params;
	struct dev_assign_ide_ctx *ctx;
	unsigned long pdev_addr;
	int rc;

	(void)arg3;

	assert(app_data->el2_shared_page != NULL);
	params = (struct service_rp_ide_op_struct *)app_data->el2_shared_page;
	pdev_addr = params->owner_id;
	ctx = app_service_ide_ctx(app_data, pdev_addr);
	if (ctx == NULL) {
		result->x0 = (uint64_t)-EINVAL;
		return;
	}

	rc = dev_assign_ide_key_set_stop(params->ecam_addr, params->rp_id,
					 kslot, ((is_rx != 0U) ? 1U : 0U),
					 sub_stream, params->ide_sid,
					 ctx, pdev_addr);

	result->x0 = (uint64_t)rmm_errno_to_generic_errno(rc);
}

/*
 * Return the pending or saved IDE-KM result using the locked, mapped PDEV context.
 * Validate EL0's PDEV address against its granule before passing it to the IDE library.
 * Return a generic errno; EL2 retains pending work and collected results.
 */
static void app_service_rp_ide_key_set_poll(struct app_data_cfg *app_data,
						unsigned long kslot,
						unsigned long is_rx,
						unsigned long sub_stream,
						unsigned long arg3,
						struct app_service_result *result)
{
	int rc;
	struct service_rp_ide_op_struct *params;
	struct dev_assign_ide_ctx *ctx;
	unsigned long pdev_addr;

	(void)arg3;

	assert(app_data->el2_shared_page != NULL);
	params = (struct service_rp_ide_op_struct *)app_data->el2_shared_page;
	pdev_addr = params->owner_id;
	ctx = app_service_ide_ctx(app_data, pdev_addr);
	if (ctx == NULL) {
		result->x0 = (uint64_t)-EINVAL;
		return;
	}

	rc = dev_assign_ide_key_set_poll(params->ecam_addr, params->rp_id,
					 kslot, ((is_rx != 0U) ? 1U : 0U),
					 sub_stream, params->ide_sid,
					 ctx, pdev_addr);

	result->x0 = (uint64_t)rmm_errno_to_generic_errno(rc);
}

static void app_service_ns_mmio_read_4(struct app_data_cfg *app_data,
			  unsigned long mmio_addr,
			  unsigned long offset,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	(void)arg2;
	(void)arg3;

	assert(offset <= UINT32_MAX);
	assert(app_data->el2_shared_page != NULL);
	result->x0 = (uint64_t)ns_mmio_read_4(mmio_addr, (unsigned int)offset,
					(uint32_t *)app_data->el2_shared_page);
}

static void app_service_realm_mmio_write_4(struct app_data_cfg *app_data,
			  unsigned long mmio_addr,
			  unsigned long offset,
			  unsigned long data,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	(void)app_data;
	(void)arg3;

	assert(offset <= UINT32_MAX);
	result->x0 = (uint64_t)realm_mmio_write_4(mmio_addr, (unsigned int)offset,
						    (uint32_t)data);
}

static app_service_func service_functions[APP_SERVICE_COUNT] = {
	[APP_SERVICE_PRINT] = app_service_print,
	[APP_SERVICE_RANDOM] = app_service_get_random,
	[APP_SERVICE_GET_REALM_ATTESTATION_KEY] = app_service_get_realm_attestation_key,
	[APP_SERVICE_GET_PLATFORM_TOKEN] = app_service_get_platform_token,
#if ATTEST_EL3_TOKEN_SIGN
	[APP_SERVICE_GET_REALM_ATTEST_PUB_KEY_FROM_EL3] = app_service_get_realm_attest_pub_key_from_el3,
	[APP_SERVICE_EL3_TOKEN_SIGN_QUEUE_TRY_ENQUEUE] = app_service_el3_token_sign_queue_try_enqueue,
	[APP_SERVICE_EL3_IFC_EL3_TOKEN_SIGN_SUPPORTED] = app_service_el3_ifc_el3_token_sign_supported,
#endif /* ATTEST_EL3_TOKEN_SIGN */
	[APP_SERVICE_WRITE_TO_NS_BUF] = app_service_write_to_ns_buf,
	[APP_SERVICE_READ_FROM_NS_BUF_ALIGNED] = app_service_read_from_ns_buf_aligned,
	[APP_SERVICE_RP_IDE_KEY_PROGRAM] = app_service_rp_ide_key_program,
	[APP_SERVICE_RP_IDE_KEY_SET_GO] = app_service_rp_ide_key_set_go,
	[APP_SERVICE_RP_IDE_KEY_SET_STOP] = app_service_rp_ide_key_set_stop,
	[APP_SERVICE_NS_MMIO_READ_4] = app_service_ns_mmio_read_4,
	[APP_SERVICE_REALM_MMIO_WRITE_4] = app_service_realm_mmio_write_4,
	[APP_SERVICE_RP_IDE_KEY_SET_POLL] = app_service_rp_ide_key_set_poll
};

void call_app_service(unsigned long service_id,
			  struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result)
{
	assert(service_id < APP_SERVICE_COUNT);
	assert(service_functions[service_id] != NULL);
	assert(result != NULL);

	*result = (struct app_service_result){ 0 };

	service_functions[service_id](app_data, arg0, arg1, arg2, arg3, result);
}
