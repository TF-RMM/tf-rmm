/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app_common.h>
#include <debug.h>
#include <dev_assign_private.h>
#include <dev_assign_structs.h>
#include <el0_app_helpers.h>
#include <errno.h>
#include <library/pci_ide_km_requester_lib.h>
#include <library/spdm_crypt_lib.h>
#include <mbedtls/platform_util.h>
#include <string.h>

/* SUB_STREAM_PR, SUB_STREAM_NPR, SUB_STREAM_CPL */
#define IDE_SUBSTREAM_MAX		((unsigned char)3)

/*
 * PortIndex used in IDE_KM requests. An Endpoint Upstream Port that supports
 * the IDE_KM responder role responds to a PortIndex of 00h (PCIe Base
 * Specification, section 6.33.3).
 */
#define IDE_KM_EP_PORT_INDEX		((uint8_t)0)

static bool ide_init_key_buffer(pci_ide_km_aes_256_gcm_key_buffer_t *key_buffer)
{
	bool got_rand_number;

	(void)memset(key_buffer, 0, sizeof(pci_ide_km_aes_256_gcm_key_buffer_t));
	got_rand_number = libspdm_get_random_number(sizeof(key_buffer->key),
						    (void *)key_buffer->key);
	if (got_rand_number) {
		/* Initialization Vector (IV) */
		key_buffer->iv[0] = 0;
		key_buffer->iv[1] = 1;
	}

	return got_rand_number;
}

/*
 * Yield the owned app while EL3 work is busy or incomplete, preserving IDE
 * progress on its stack. Set RSP_WAIT on the endpoint communication exit so
 * the Host keeps calling COMMUNICATE with status NONE while no endpoint
 * message needs transport. The caller retains app ownership and rebuilds
 * shared service data after resuming. The timeout is not a polling interval.
 * Return -ECANCELED on an error resume, otherwise zero.
 */
static int rmm_ide_op_delay(struct dev_assign_info *info)
{
	struct dev_comm_exit_shared *ex_shared;
	struct dev_comm_enter_shared *en_shared;

	(void)memset(&info->exit_args, 0, sizeof(info->exit_args));
	/* Zero flags would report completion while EL3 work still needs progress. */
	info->exit_args.flags = RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT;

	/* Copy back the exit args to shared buf */
	assert(info->shared_buf != NULL);
	ex_shared = (struct dev_comm_exit_shared *)info->shared_buf;
	ex_shared->rmi_dev_comm_exit = info->exit_args;
	/* FIRME waits carry no SPDM digest or operation-parameter output. */
	ex_shared->cached_digest.len = 0U;
	ex_shared->cached_digest_type = CACHE_TYPE_NONE;
	ex_shared->dev_assign_op_params.param_type = DEV_ASSIGN_OP_PARAMS_NONE;

	el0_app_yield();

	/* Error resumes supply only the entry header; retain private parameters. */
	assert(info->shared_buf != NULL);
	en_shared = (struct dev_comm_enter_shared *)info->shared_buf;
	info->enter_args = en_shared->rmi_dev_comm_enter;
	(void)memset(&info->exit_args, 0, sizeof(info->exit_args));

	if (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		return -ECANCELED;
	}

	return 0;
}

/*
 * Poll an asynchronous FIRME IDE key management operation immediately, then
 * yield between retries until completion. A cached result needs no Host wait.
 *
 * FIRME 1.0 ALP4, S0223 and R0226: INCOMPLETE means that the operation
 * has not completed, while BUSY means that the polling service is temporarily
 * unavailable. Neither status establishes completion of the pending operation.
 * Their app statuses, -EINPROGRESS and -EBUSY, both yield before another poll.
 * The caller owns the app across yields. Return zero on completion or a negative
 * error; an error resume leaves accepted work tracked by EL2 for recovery.
 */
static int rmm_rp_ide_poll(struct dev_assign_info *info, uint8_t kslot,
			   uint8_t sub_stream, uint8_t key_direction)
{
	struct service_rp_ide_op_struct *service_params;
	int svc_rc;
	bool is_rx;

	is_rx = (key_direction == U(PCI_IDE_KM_KEY_DIRECTION_RX));
	service_params = get_shared_mem_start();

	while (true) {
		/* A yield may overwrite shared service parameters; rebuild them. */
		service_params->ecam_addr = info->ecam_addr;
		service_params->rp_id = info->rp_id;
		service_params->ide_sid = info->ide_sid;
		service_params->owner_id = (uint64_t)info->dev_handle;

		svc_rc = (int)el0_app_service_call(APP_SERVICE_RP_IDE_KEY_SET_POLL,
						   kslot, (is_rx ? 1U : 0U),
						   sub_stream, 0);
		if ((svc_rc != -EBUSY) && (svc_rc != -EINPROGRESS)) {
			/* Propagate the return status code */
			return svc_rc;
		}

		/*
		 * FIRME_BUSY indicates that the polling service is busy,
		 * while FIRME_INCOMPLETE indicates that the operation has
		 * not completed. Neither status is terminal, so yield to
		 * the Host before retrying.
		 */
		if (rmm_ide_op_delay(info) != 0) {
			return -ECANCELED;
		}
	}
}

/*
 * Program a Root Port key, preserving parameters across Host reschedules.
 * For FIRME, EL2 collects and retries once on BUSY. Yield on BUSY without
 * a lifetime retry limit. On -EINPROGRESS, poll accepted work without
 * resubmitting it. Return zero on completion or an error on terminal failure
 * or an error resume.
 */
static int rmm_rp_ide_key_prog(struct dev_assign_info *info,
			       pci_ide_km_aes_256_gcm_key_buffer_t *key_buf,
			       uint8_t kslot, uint8_t sub_stream,
			       uint8_t key_direction)
{
	struct service_rp_ide_op_struct *service_params;
	bool is_rx;
	int svc_rc;

	if (key_direction == U(PCI_IDE_KM_KEY_DIRECTION_RX)) {
		is_rx = true;
	} else {
		is_rx = false;
	}

	service_params = get_shared_mem_start();
	assert(sizeof(service_params->key) == sizeof(key_buf->key));
	assert(sizeof(service_params->iv) == sizeof(key_buf->iv));

	/* Try and complete IDE key programming at the RootPort */
	do {
		/*
		 * For each iteration init service_params as the loop may do
		 * app yield.
		 */
		(void)memcpy(service_params->key, key_buf->key,
			     sizeof(service_params->key));
		(void)memcpy(service_params->iv, key_buf->iv,
			     sizeof(service_params->iv));

		service_params->ecam_addr = info->ecam_addr;
		service_params->rp_id = info->rp_id;
		service_params->ide_sid = info->ide_sid;
		service_params->owner_id = (uint64_t)info->dev_handle;

		svc_rc = (int)el0_app_service_call(APP_SERVICE_RP_IDE_KEY_PROGRAM,
						   kslot, (is_rx ? 1U : 0U),
						   sub_stream, 0);

		if (svc_rc == -EBUSY) {
			/* Yield to the NS Host before retrying */
			if (rmm_ide_op_delay(info) != 0) {
				svc_rc = -1;
				break;
			}
		}
	} while (svc_rc == -EBUSY);

	/* Poll for completion */
	if (svc_rc == -EINPROGRESS) {
		svc_rc = rmm_rp_ide_poll(info, kslot, sub_stream, key_direction);
		if (svc_rc != 0) {
			svc_rc = -1;
		}
	}

	return svc_rc;
}

/*
 * Activate a Root Port keyset, preserving parameters across Host reschedules.
 * For FIRME, EL2 collects and retries once on BUSY. Yield on BUSY without
 * a lifetime retry limit. On -EINPROGRESS, poll accepted work without
 * resubmitting it. Return zero on completion or an error on terminal failure
 * or an error resume.
 */
static int rmm_rp_ide_key_set_go(struct dev_assign_info *info, uint8_t kslot,
				 uint8_t sub_stream, uint8_t key_direction)
{
	struct service_rp_ide_op_struct *service_params;
	bool is_rx;
	int svc_rc;

	if (key_direction == U(PCI_IDE_KM_KEY_DIRECTION_RX)) {
		is_rx = true;
	} else {
		is_rx = false;
	}

	service_params = get_shared_mem_start();

	/* Try and complete IDE key GO at the RootPort */
	do {
		/*
		 * For each iteration init service_params as the loop may do
		 * app yield.
		 */
		service_params->ecam_addr = info->ecam_addr;
		service_params->rp_id = info->rp_id;
		service_params->ide_sid = info->ide_sid;
		service_params->owner_id = (uint64_t)info->dev_handle;

		svc_rc = (int)el0_app_service_call(APP_SERVICE_RP_IDE_KEY_SET_GO,
						   kslot, (is_rx ? 1U : 0U),
						   sub_stream, 0);

		if (svc_rc == -EBUSY) {
			/* Yield to the NS Host before retrying. */
			if (rmm_ide_op_delay(info) != 0) {
				svc_rc = -1;
				break;
			}
		}
	} while (svc_rc == -EBUSY);

	/* Poll for completion */
	if (svc_rc == -EINPROGRESS) {
		svc_rc = rmm_rp_ide_poll(info, kslot, sub_stream, key_direction);
		if (svc_rc != 0) {
			svc_rc = -1;
		}
	}

	return svc_rc;
}

/*
 * Stop a Root Port keyset, preserving parameters across Host reschedules.
 * For FIRME, EL2 collects and retries once on BUSY. Yield on BUSY without
 * a lifetime retry limit. On -EINPROGRESS, poll accepted work without
 * resubmitting it. Return zero on completion or an error on terminal failure
 * or an error resume.
 */
static int rmm_rp_ide_key_set_stop(struct dev_assign_info *info,
				   uint8_t sub_stream, uint8_t key_direction)
{
	struct service_rp_ide_op_struct *service_params;
	bool is_rx;
	int svc_rc;

	if (key_direction == U(PCI_IDE_KM_KEY_DIRECTION_RX)) {
		is_rx = true;
	} else {
		is_rx = false;
	}

	service_params = get_shared_mem_start();

	/* Try and complete IDE key stop at the RootPort */
	do {
		/*
		 * For each iteration init service_params as the loop may do
		 * app yield.
		 */
		service_params->ecam_addr = info->ecam_addr;
		service_params->rp_id = info->rp_id;
		service_params->ide_sid = info->ide_sid;
		service_params->owner_id = (uint64_t)info->dev_handle;

		svc_rc = (int)el0_app_service_call(APP_SERVICE_RP_IDE_KEY_SET_STOP,
						   info->ide_kslot_cur,
						   (is_rx ? 1U : 0U),
						   sub_stream, 0);

		if (svc_rc == -EBUSY) {
			/* Yield to the NS Host before retrying. */
			if (rmm_ide_op_delay(info) != 0) {
				svc_rc = -1;
				break;
			}
		}
	} while (svc_rc == -EBUSY);

	/* Poll for completion */
	if (svc_rc == -EINPROGRESS) {
		svc_rc = rmm_rp_ide_poll(info, info->ide_kslot_cur, sub_stream, key_direction);
		if (svc_rc != 0) {
			svc_rc = -1;
		}
	}

	return svc_rc;
}

static libspdm_return_t
ide_km_endpoint_rp_key_set_stop(struct dev_assign_info *info, uint8_t key_direction)
{
	libspdm_return_t status;
	uint8_t sub_stream;
	uint8_t port_index;
	uint8_t stream_id;

	stream_id = (uint8_t)info->ide_sid;

	port_index = IDE_KM_EP_PORT_INDEX;

	/* IDE_KM_KEY_SET_STOP: upstream port */
	INFO("IDE_KM_KEY_SET_STOP: Endpoint dir: %d id/sub_id: %d/[0-%d]\n",
		key_direction, stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		uint8_t key_sub_stream;

		key_sub_stream = (info->ide_kslot_cur | key_direction |
				  (sub_stream << 4));

		status = pci_ide_km_key_set_stop(NULL,
						 info->libspdm_ctx,
						 &info->session_id, stream_id,
						 key_sub_stream, port_index);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			ERROR("IDE_KM_KEY_SET_STOP Failed: Endpoint dir: %d id/sub_id: %d/%d\n",
				key_direction, stream_id, sub_stream);
			return status;
		}
	}

	/* EL3_IDE_KEY_SET_STOP to rootport */
	INFO("EL3_IDE_KEY_SET_STOP: rootport dir: %d id/sub_id: %d/[0-%d]\n",
		key_direction, stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		int rc;

		rc = rmm_rp_ide_key_set_stop(info, sub_stream, key_direction);
		if (rc != 0) {
			ERROR("EL3_IDE_KEY_SET_STOP Failed: rootport dir: %d id/sub_id: %d/%d\n",
				key_direction, stream_id, sub_stream);
			return (libspdm_return_t)-1;
		}
	}

	return status;
}

static libspdm_return_t
ide_km_endpoint_rp_key_set_go(struct dev_assign_info *info, uint8_t kslot,
			      uint8_t key_direction)
{
	libspdm_return_t status;
	uint8_t sub_stream;
	uint8_t port_index;
	uint8_t stream_id;

	stream_id = (uint8_t)info->ide_sid;
	port_index = IDE_KM_EP_PORT_INDEX;

	/* IDE_KM_KEY_SET_GO: upstream port */
	INFO("IDE_KM_KEY_SET_GO: Endpoint dir: %d id/sub_id: %d/[0-%d]\n",
		key_direction, stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		uint8_t key_sub_stream;

		key_sub_stream = (kslot | key_direction | (sub_stream << 4));

		status = pci_ide_km_key_set_go(NULL,
					       info->libspdm_ctx,
					       &info->session_id, stream_id,
					       key_sub_stream, port_index);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			ERROR("IDE_KM_KEY_SET_GO Failed: Endpoint dir: %d id/sub_id: %d/%d\n",
				key_direction, stream_id, sub_stream);
			return status;
		}
	}

	/* EL3_IDE_KEY_SET_GO to rootport */
	INFO("EL3_IDE_KEY_SET_GO: rootport dir: %d id/sub_id: %d/[0-%d]\n",
		key_direction, stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		int rc;

		rc = rmm_rp_ide_key_set_go(info, kslot, sub_stream,
					   key_direction);
		if (rc != 0) {
			ERROR("EL3_IDE_KEY_SET_GO Failed: rootport dir: %d id/sub_id: %d/%d\n",
			     key_direction, stream_id, sub_stream);
			return (libspdm_return_t)-1;
		}
	}

	return status;
}

/*
 * Generate and program RX/TX keys on the exclusively owned app. Stack keys
 * survive all yields and are erased before returning success or any failure.
 */
static libspdm_return_t
ide_km_endpoint_rp_key_prog(struct dev_assign_info *info, uint8_t kslot)
{
	libspdm_return_t status;
	pci_ide_km_aes_256_gcm_key_buffer_t rx_key_buffer;
	pci_ide_km_aes_256_gcm_key_buffer_t tx_key_buffer;
	uint8_t sub_stream;
	uint8_t port_index;
	uint8_t kp_ack_status;
	uint8_t stream_id;
	bool result;

	port_index = IDE_KM_EP_PORT_INDEX;
	stream_id = (uint8_t)info->ide_sid;

	result = ide_init_key_buffer(&rx_key_buffer);
	if (!result) {
		status = LIBSPDM_STATUS_LOW_ENTROPY;
		goto out_erase_keys;
	}

	result = ide_init_key_buffer(&tx_key_buffer);
	if (!result) {
		status = LIBSPDM_STATUS_LOW_ENTROPY;
		goto out_erase_keys;
	}

	/* IDE_KM_KEY_PROG: upstream port RX/TX */
	INFO("IDE_KM_KEY_PROG: Endpoint RX/TX id/sub_id: %d/[0-%d]\n",
		stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		status = pci_ide_km_key_prog(NULL, info->libspdm_ctx,
					     &info->session_id, stream_id,
					     (uint8_t)(kslot |
					      U(PCI_IDE_KM_KEY_DIRECTION_RX) |
					      (sub_stream << 4U)), port_index,
					     &rx_key_buffer, &kp_ack_status);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			ERROR("IDE_KM_KEY_PROG Failed: Endpoint RX id/sub_id: %d/%d\n",
				stream_id, sub_stream);
			goto out_erase_keys;
		}

		/* coverity[uninit_use:SUPPRESS] */
		if (kp_ack_status != U(PCI_IDE_KM_KP_ACK_STATUS_SUCCESS)) {
			ERROR("IDE_KM_KEY_PROG Ack failed: Endpoint RX id/sub_id: %d/%d\n",
				stream_id, sub_stream);
			status = LIBSPDM_STATUS_INVALID_MSG_FIELD;
			goto out_erase_keys;
		}

		status = pci_ide_km_key_prog(NULL, info->libspdm_ctx,
					     &info->session_id, stream_id,
					     (uint8_t)(kslot |
					      U(PCI_IDE_KM_KEY_DIRECTION_TX) |
					      (sub_stream << 4U)), port_index,
					     &tx_key_buffer, &kp_ack_status);
		if (status != LIBSPDM_STATUS_SUCCESS) {
			ERROR("IDE_KM_KEY_PROG Failed: Endpoint TX id/sub_id: %d/%d\n",
			     stream_id, sub_stream);
			goto out_erase_keys;
		}

		if (kp_ack_status != U(PCI_IDE_KM_KP_ACK_STATUS_SUCCESS)) {
			ERROR("IDE_KM_KEY_PROG Ack failed: Endpoint TX id/sub_id: %d/%d\n",
			     stream_id, sub_stream);
			status = LIBSPDM_STATUS_INVALID_MSG_FIELD;
			goto out_erase_keys;
		}
	}

	/* EL3_IDE_KEY_PROG: program rootport RX/TX */
	INFO("EL3_IDE_KEY_PROG: Root Port RX/TX id/sub_id: %d/[0-%d]\n",
		stream_id, IDE_SUBSTREAM_MAX - 1U);
	for (sub_stream = 0; sub_stream < IDE_SUBSTREAM_MAX; sub_stream++) {
		int rc;

		rc = rmm_rp_ide_key_prog(info, &rx_key_buffer, kslot, sub_stream,
					 PCI_IDE_KM_KEY_DIRECTION_RX);
		if (rc != 0) {
			ERROR("EL3_IDE_KEY_PROG Failed: Root Port RX id/sub_id: %d/%d\n",
				stream_id, sub_stream);
			status = LIBSPDM_STATUS_SEND_FAIL;
			goto out_erase_keys;
		}

		rc = rmm_rp_ide_key_prog(info, &tx_key_buffer, kslot, sub_stream,
					 PCI_IDE_KM_KEY_DIRECTION_TX);
		if (rc != 0) {
			ERROR("EL3_IDE_KEY_PROG Failed: Root Port TX id/sub_id: %d/%d\n",
				stream_id, sub_stream);
			status = LIBSPDM_STATUS_SEND_FAIL;
			goto out_erase_keys;
		}
	}

out_erase_keys:
	mbedtls_platform_zeroize(&rx_key_buffer, sizeof(rx_key_buffer));
	mbedtls_platform_zeroize(&tx_key_buffer, sizeof(tx_key_buffer));
	return status;
}

/* Key program and set_go Endpoint and Root Port */
static libspdm_return_t dev_assign_ide_refresh(struct dev_assign_info *info, uint8_t kslot)
{
	libspdm_return_t status;

	/* Step 1 & 2: Key program upstream port and root port */
	status = ide_km_endpoint_rp_key_prog(info, kslot);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		goto krefresh_err_out;
	}

	/* Step 3 & 4: Trigger IDE at upstream port and root port for RX */
	status = ide_km_endpoint_rp_key_set_go(info, kslot,
					       PCI_IDE_KM_KEY_DIRECTION_RX);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		goto krefresh_err_out;
	}

	/* Step 5 & 6: Trigger IDE at upstream port and root port for TX */
	status = ide_km_endpoint_rp_key_set_go(info, kslot,
					       PCI_IDE_KM_KEY_DIRECTION_TX);

	/* Update the in use key slot */
	if (status == LIBSPDM_STATUS_SUCCESS) {
		INFO("IDE Refresh: Current active key slot: %d\n", kslot);
		info->ide_kslot_cur = kslot;
	}

krefresh_err_out:
	return status;
}

/*
 * Start IDM Key programming both at Upsream port and at Root port. Programming
 * IDE keys to both Upsream port and at Root port is handled in one function.
 *
 * The sequence mentioned by PCI spec is
 * 1. Distribute keys to Upstream Port for each Sub-Stream & Rx/Tx
 * 2. Use internal interface to program keys to Root Port for each Sub-Stream
 *    & Rx/Tx
 * 3. Trigger IDE at Upstream Port for Rx for each Sub-Stream
 * 4. Use internal interface to trigger IDE at Root Port for Rx for each
 *    Sub-Stream
 * 5. Trigger IDE at Upstream Port for Tx for each Sub-Stream**
 * 6. Use internal interface to trigger IDE at Root Port for Tx for each
 *    Sub-Stream
 *
 * Programming the keys to Upstream port uses SSPDM/DOE communication by NS
 * host and programming the keys to Root Port uses EL3 interface. The Root Port
 * programming ABIs in EL3 is platform dependent and the communication to the
 * Root Port could be blocking or non-blocking.
 * The app remains exclusively owned across yields. Return the setup status;
 * an error resume unwinds without starting another IDE step.
 */
libspdm_return_t dev_assign_ide_setup(struct dev_assign_info *info)
{
	libspdm_return_t status;
	/* cppcheck-suppress misra-c2012-12.1 */
	uint32_t ide_reg_block[PCI_IDE_KM_IDE_REG_BLOCK_SUPPORTED_COUNT];
	uint32_t ide_reg_block_count;
	uint8_t dev_func_num;
	uint8_t bus_num;
	uint8_t segment;
	uint8_t max_port_index;
	int rc;

	if (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		return LIBSPDM_STATUS_SEND_FAIL;
	}

	rc = dvsec_init(info);
	if (rc != 0) {
		ERROR("IDE Setup: dvsec init failed\n");
		return (libspdm_return_t)-1;
	}

	rc = dvsec_stream_lock(info);
	if (rc != 0) {
		ERROR("IDE Setup: dvsec stream lock failed\n");
		return (libspdm_return_t)-1;
	}

	/*
	 * todo:
	 * 1. Read stream config from RP IDE Extended Capability registers
	 * 2. Check against dsm stream id
	 */

	/* Transmit IDE_KM_QUERY */
	/* cppcheck-suppress misra-c2012-12.1 */
	/* coverity[misra_c_2012_rule_12_1_violation:SUPPRESS] */
	ide_reg_block_count = PCI_IDE_KM_IDE_REG_BLOCK_SUPPORTED_COUNT;
	status = pci_ide_km_query(NULL, info->libspdm_ctx,
				  &info->session_id, IDE_KM_EP_PORT_INDEX,
				  &dev_func_num,
				  &bus_num, &segment, &max_port_index,
				  ide_reg_block, &ide_reg_block_count);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		goto out_set_cmd_rc;
	}

	/*
	 * todo:
	 * From IDE_KM_RESP, check EP capability matches with Extended Capability
	 */

	/* Step 1-6: Setup IDE in Endpoint and at RootPort using key slot 0 */
	status = dev_assign_ide_refresh(info, PCI_IDE_KM_KEY_SET_K0);

	/* Test DVSEC status */
	assert(dvsec_is_stream_locked(info));

out_set_cmd_rc:
	INFO("%s: ret: 0x%x\n", __func__, status);
	return status;
}

static libspdm_return_t update_teardown_status(libspdm_return_t old_status,
					       libspdm_return_t new_status)
{
	if (old_status == LIBSPDM_STATUS_SUCCESS) {
		return new_status;
	}
	return old_status;
}

/*
 * Teardown IDE Key programming both at Upstream port and at Root port.
 *
 * 1. Stop IDE at Upstream Port for Tx for each Sub-Stream
 * 2. Use internal interface to stop IDE at Root Port for Tx for each
 *    Sub-Stream
 * 3. Stop IDE at Upstream Port for Rx for each Sub-Stream
 * 4. Use internal interface to stop IDE at Root Port for Rx for each
 *    Sub-Stream
 * The app remains exclusively owned across yields. Return the first failure,
 * including an error resume; always attempt DVSEC unlock and deinitialization.
 */
libspdm_return_t dev_assing_ide_teardown(struct dev_assign_info *info)
{
	int rc;
	libspdm_return_t status;
	libspdm_return_t next_status;

	status = LIBSPDM_STATUS_SEND_FAIL;
	if (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		goto out_cleanup;
	}

	/* Step 1 & 2: Stop IDE at upstream port and root port for TX */
	status = ide_km_endpoint_rp_key_set_stop(info,
						 PCI_IDE_KM_KEY_DIRECTION_TX);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		ERROR("IDE Teardown: Setting stop for TX failed, status=0x%x\n", status);
		/* Do not return, attempt to continue teardown */
	}

	/* Abort must leave accepted EL3 work for recovery without starting RX. */
	if (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		goto out_cleanup;
	}

	/* Step 3 & 4: Stop IDE at upstream port and root port for RX */
	next_status = ide_km_endpoint_rp_key_set_stop(info,
						 PCI_IDE_KM_KEY_DIRECTION_RX);
	if (next_status != LIBSPDM_STATUS_SUCCESS) {
		ERROR("IDE Teardown: Setting stop for RX failed, status=0x%x\n", next_status);
		/* Do not return, attempt to continue teardown */
	}
	status = update_teardown_status(status, next_status);

out_cleanup:
	/* DVSEC unlock stream */
	rc = dvsec_stream_unlock(info);
	if (rc != 0) {
		ERROR("IDE Teardown: dvsec unlock failed\n");
		status = update_teardown_status(status, (libspdm_return_t)-1);
		/* Do not return, attempt to continue teardown */
	}

	/* DVSEC deinit */
	rc = dvsec_deinit(info);
	if (rc != 0) {
		ERROR("IDE Teardown: dvsec deinit failed\n");
		status = update_teardown_status(status, (libspdm_return_t)-1);
	}

	INFO("%s: ret: 0x%x\n", __func__, status);
	return status;
}

/*
 * Refresh IDM Key programming both at Upstream port and at Root port using the
 * next key slot.
 *
 * 1. Transmit IDE_KM QUERY
 * 2. Receive IDE_KM QUERY_RESP
 * 3. Check EP IDE stream is in Secure state, Enabled and is using dsm->kslot_cur
 * 4. Read the Root port IDE capabilities in config space and ensure that IDE
 *    Stream is in Secure state and enabled.
 * 5. Ensure that the stream is still locked (RMEDA_CTL2.SEL_STR_LOCK==1)
 * 6. Switch the keyslot and call refresh to EP and RP
 * The app remains exclusively owned across yields. Return SUCCESS only after
 * the complete refresh, otherwise ERROR with the current slot unchanged.
 */
int dev_assign_ide_refresh_main(struct dev_assign_info *info)
{
	libspdm_return_t status;
	uint8_t kslot_next;

	if (!info->has_ide ||
	    (info->enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR)) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	/*
	 * todo:
	 * Step 1 to 4
	 */

	/* Step 5: Ensure that the stream is still locked */
	if (!dvsec_is_stream_locked(info)) {
		ERROR("IDE Refresh: dvsec stream not locked\n");
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	/* 6. Switch the keyslot and call refresh to EP and RP */
	if (info->ide_kslot_cur == U(PCI_IDE_KM_KEY_SET_K0)) {
		kslot_next = PCI_IDE_KM_KEY_SET_K1;
	} else {
		kslot_next = PCI_IDE_KM_KEY_SET_K0;
	}

	status = dev_assign_ide_refresh(info, kslot_next);
	INFO("%s: ret: 0x%x\n", __func__, status);
	if (status != LIBSPDM_STATUS_SUCCESS) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	return DEV_ASSIGN_STATUS_SUCCESS;
}
