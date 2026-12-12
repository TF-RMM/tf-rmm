/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch_helpers.h>
#include <assert.h>
#include <debug.h>
#include <errno.h>
#include <host_crypto_utils.h>
#include <host_da.h>
#include <host_rhi.h>
#include <host_rmi_wrappers.h>
#include <host_spdm_rsp_ifc.h>
#include <host_utils.h>
#include <host_utils_pci.h>
#include <platform_api.h>
#include <rmm_el3_ifc.h>
#include <smc-rmi.h>
#include <status.h>
#include <stdlib.h>
#include <string.h>

#define IS_RMI_RESULT_SUCCESS(_r)	((_r).x[0] == RMI_SUCCESS)

COMPILER_ASSERT(offsetof(struct rhi_vdev_get_measurement_params, flags) == 0U);
COMPILER_ASSERT(offsetof(struct rhi_vdev_get_measurement_params, nonce) == 0x100U);
COMPILER_ASSERT(RHI_VDEV_MEASUREMENT_NONCE_LEN == VDEV_MEAS_PARAM_NONCE_LEN);

/* SPDM_MAX_CERTIFICATE_CHAIN_SIZE is 64KB */
#define HOST_PDEV_CERT_LEN_MAX		(64U * 1024U)

/* A single page for storing VCA should be enough */
#define HOST_PDEV_VCA_LEN_MAX		(4U * 1024U)
#define HOST_VDEV_MEAS_LEN_MAX		(4U * 1024U)

#define HOST_VDEV_IFC_REPORT_LEN_MAX	(8U * 1024U)

/* PCIe endpoint at 01:00.0 behind the root port 00:00.0. */
#define HOST_PDEV_SEGMENT_ID		0U
#define HOST_PDEV_BUS			1U
#define HOST_PDEV_DEV			0U
#define HOST_PDEV_FUNC			0U
#define HOST_ROOT_PORT_ID		0U
#define HOST_PDEV_IDE_SID		0U

#define HOST_CREATE_BDF(_bus, _dev, _func) \
	((((unsigned long)(_bus) & 0xffUL) << 8U) | \
	 (((unsigned long)(_dev) & 0x1fUL) << 3U) | \
	 ((unsigned long)(_func) & 0x7UL))

struct host_pdev {
	/* PDEV related fields */
	void *ep_pdev_ptr;
	void *rp_pdev_ptr;
	unsigned long stream_handle;

	/* SPDM responder transport handle */
	int spdm_rsp_id;

	/* PCIe device identity exposed to RMM/Realm */
	unsigned long ep_pdev_id;
	uint16_t segment_id;
	struct rmi_dev_comm_data *dev_comm_data;

	/* Algorithm used to generate device digests */
	uint8_t hash_algo;

	/* Certificate, public key fields */
	uint8_t cert_slot_id;
	uint8_t *cert_chain;
	size_t cert_chain_len;
	uint8_t *vca;
	size_t vca_len;
	void *public_key;
	size_t public_key_len;
	void *public_key_metadata;
	size_t public_key_metadata_len;
	unsigned char public_key_sig_algo;

	/* Root Port ID and ECAM_SPACE */
	unsigned long rp_pdev_id;
	unsigned int rid_base;
	unsigned int rid_top;
	uint8_t ide_sid;
	unsigned long ecam_addr;
};

struct host_vdev {
	void *vdev_ptr;
	void *pdev_ptr;

	/*
	 * NS host assigns the vdev_id, and this same id is used by Realm when
	 * it enumerates the PCI devices
	 */
	unsigned long vdev_id;

	/*
	 * The TEE device interface ID. Currently NS host assigns the whole
	 * device, this value is same as PDEV's ID (bdf).
	 */
	unsigned long tdi_id;

	unsigned long flags;

	void *vdev_aux[VDEV_PARAM_AUX_GRANULES_MAX];
	uint32_t vdev_aux_num;

	struct rmi_dev_comm_data *dev_comm_data;

	/* Fields related to cached device measurements. */
	uint8_t *meas;
	size_t meas_len;

	/* Reusable NS parameter granule for RMI_VDEV_GET_MEASUREMENTS. */
	struct rmi_vdev_measure_params *meas_params;

	/* Fields related to cached interface report. */
	uint8_t *ifc_report;
	size_t ifc_report_len;
};

static struct host_pdev gbl_host_pdev = { .spdm_rsp_id = -1 };
static struct host_vdev gbl_host_vdev;

/* Return the singleton PDEV context; callers serialize Host DA operations. */
struct host_pdev *host_pdev_current(void)
{
	return &gbl_host_pdev;
}

/* Return the singleton VDEV context; callers serialize Host DA operations. */
struct host_vdev *host_vdev_current(void)
{
	return &gbl_host_vdev;
}

/* Return the selected RMI object address, possibly NULL before PDEV setup. */
void *host_pdev_ptr(struct host_pdev *pdev, bool endpoint)
{
	assert(pdev != NULL);
	return endpoint ? pdev->ep_pdev_ptr : pdev->rp_pdev_ptr;
}

/* Return the NS PDEV communication page, possibly NULL before setup. */
struct rmi_dev_comm_data *host_pdev_comm_data(struct host_pdev *pdev)
{
	assert(pdev != NULL);
	return pdev->dev_comm_data;
}

/* Return the VDEV RMI object address, possibly NULL before VDEV setup. */
void *host_vdev_ptr(struct host_vdev *vdev)
{
	assert(vdev != NULL);
	return vdev->vdev_ptr;
}

/* Return the NS VDEV communication page, possibly NULL before setup. */
struct rmi_dev_comm_data *host_vdev_comm_data(struct host_vdev *vdev)
{
	assert(vdev != NULL);
	return vdev->dev_comm_data;
}

/* Close the Host responder connection and free the endpoint caches. */
static void host_pdev_release_resources(struct host_pdev *dev)
{
	if (dev->spdm_rsp_id >= 0) {
		(void)host_spdm_rsp_deinit(dev->spdm_rsp_id);
		dev->spdm_rsp_id = -1;
	}

	free(dev->cert_chain);
	dev->cert_chain = NULL;
	dev->cert_chain_len = 0;

	free(dev->vca);
	dev->vca = NULL;
	dev->vca_len = 0;
}

/*
 * Release Host resources when the selected RMI PDEV object is absent, either
 * because creation has not completed or teardown has finished. No RMM locks
 * may be held.
 */
void host_pdev_cleanup(struct host_pdev *dev, bool ep_pdev)
{
	struct smc_result result;
	unsigned long *pdev_id;
	void **pdev_ptr;

	pdev_id = ep_pdev ? &dev->ep_pdev_id : &dev->rp_pdev_id;
	pdev_ptr = ep_pdev ? &dev->ep_pdev_ptr : &dev->rp_pdev_ptr;
	*pdev_id = 0UL;

	if (ep_pdev) {
		dev->stream_handle = 0UL;
		host_pdev_release_resources(dev);
	}

	if (*pdev_ptr != NULL) {
		host_rmi_granule_range_undelegate(*pdev_ptr,
						(*pdev_ptr + GRANULE_SIZE),
						&result);
		*pdev_ptr = NULL;
	}

}

/* Free the Host copies of the VDEV measurements and interface report. */
static void host_vdev_release_cache(struct host_vdev *dev)
{
	free(dev->meas);
	dev->meas = NULL;
	dev->meas_len = 0;

	free(dev->ifc_report);
	dev->ifc_report = NULL;
	dev->ifc_report_len = 0;
}

/* Release Host resources for an absent VDEV and undelegate any allocated granule. */
void host_vdev_cleanup(struct host_vdev *dev)
{
	struct smc_result result;

	host_vdev_release_cache(dev);

	if (dev->vdev_ptr != NULL) {
		host_rmi_granule_range_undelegate(dev->vdev_ptr,
						(dev->vdev_ptr + GRANULE_SIZE),
						&result);
		dev->vdev_ptr = NULL;
	}
	dev->dev_comm_data = NULL;
}

/* Release the Host caches and responder connection at isolated test teardown. */
void host_da_test_cleanup(void)
{
	host_vdev_release_cache(&gbl_host_vdev);
	host_pdev_release_resources(&gbl_host_pdev);
}

static const char *const pdev_state_str[] = {
	"PDEV_STATE_NEW",
	"PDEV_STATE_NEEDS_KEY",
	"PDEV_STATE_HAS_KEY",
	"PDEV_STATE_READY",
	"PDEV_STATE_IDE_RESETTING",
	"PDEV_STATE_COMMUNICATING",
	"PDEV_STATE_STOPPING",
	"PDEV_STATE_STOPPED",
	"RMI_PDEV_STATE_ERROR"
};

#define PDEV_STATE_STR_COUNT	(ARRAY_SIZE(pdev_state_str))

static const char *get_pdev_state_str(unsigned char state)
{
	if (state < PDEV_STATE_STR_COUNT) {
		return pdev_state_str[state];
	}
	return "UNKNOWN_STATE";
}

static int host_pdev_get_state(struct host_pdev *dev, bool ep_pdev, unsigned char *state)
{
	struct smc_result result;
	void **pdev_ptr;

	pdev_ptr = ep_pdev ? &dev->ep_pdev_ptr : &dev->rp_pdev_ptr;

	host_rmi_pdev_get_state(*pdev_ptr, &result);
	if (result.x[0] != RMI_SUCCESS) {
		return -1;
	}

	*state = (unsigned char)result.x[1];

	return 0;
}

static bool is_host_pdev_state(struct host_pdev *dev, bool ep_pdev, unsigned char exp_state)
{
	unsigned char cur_state;

	if (host_pdev_get_state(dev, ep_pdev, &cur_state) != 0) {
		return false;
	}

	if (cur_state != exp_state) {
		return false;
	}

	return true;
}

static struct host_pdev *get_host_pdev_from_ptr(void *pdev_ptr)
{
	if ((gbl_host_pdev.ep_pdev_ptr == pdev_ptr) ||
	    (gbl_host_pdev.rp_pdev_ptr == pdev_ptr)) {
		return &gbl_host_pdev;
	}

	return NULL;
}

static struct host_vdev *get_host_vdev_from_ptr(void *vdev_ptr)
{
	if (gbl_host_vdev.vdev_ptr == vdev_ptr) {
		return &gbl_host_vdev;
	}

	return NULL;
}

static void *host_find_vdev_from_id(unsigned long vdev_id)
{
	struct host_vdev *h_vdev;

	h_vdev = &gbl_host_vdev;
	if (h_vdev->vdev_id == vdev_id) {
		return h_vdev->vdev_ptr;
	}

	return NULL;
}

static void *host_find_pdev_from_vdev(void *vdev_ptr)
{
	struct host_vdev *h_vdev;

	h_vdev = &gbl_host_vdev;
	if (h_vdev->vdev_ptr == vdev_ptr) {
		return h_vdev->pdev_ptr;
	}

	return NULL;
}

static int host_da_lookup_device(unsigned long vdev_id, struct host_vdev **h_vdev,
				 struct host_pdev **h_pdev)
{
	void *vdev_ptr = host_find_vdev_from_id(vdev_id);

	if (vdev_ptr == NULL) {
		return -ENOENT;
	}
	*h_vdev = get_host_vdev_from_ptr(vdev_ptr);
	*h_pdev = get_host_pdev_from_ptr(host_find_pdev_from_vdev(vdev_ptr));
	if ((*h_vdev == NULL) || (*h_pdev == NULL)) {
		return -ENODEV;
	}
	return 0;
}

static int host_vdev_get_state(struct host_vdev *h_vdev, unsigned char *state)
{
	struct smc_result result;

	host_rmi_vdev_get_state(h_vdev->vdev_ptr, &result);
	if (result.x[0] != RMI_SUCCESS) {
		return -1;
	}

	*state = (unsigned char)result.x[1];

	return 0;
}

/*
 * Create a prepared endpoint or root-port PDEV through RMI. The PDEV granule
 * must already be delegated. Use the prepared RID range and drive endpoint
 * donation. Return zero on success or -1 on an RMI/SRO failure.
 */
int host_pdev_create(struct host_pdev *h_pdev, bool ep_pdev)
{
	struct rmi_pdev_params *pdev_params;
	struct smc_result result;
	void *pdev;

	pdev_params = allocate_granule(1U);
	memset(pdev_params, 0, GRANULE_SIZE);

	pdev_params->flags =
		INPLACE(RMI_PDEV_FLAGS_SPDM, RMI_PDEV_SPDM_TRUE);

	if (ep_pdev) {
		/* Create EP pdev */
		pdev_params->flags |=
			INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP);
		pdev_params->hb_base = h_pdev->ecam_addr;
		pdev_params->pdev_id = h_pdev->ep_pdev_id;
		pdev = h_pdev->ep_pdev_ptr;
	} else {
		/* Create RP pdev */
		pdev_params->flags |=
			INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ROOTPORT);
		pdev_params->hb_base = h_pdev->ecam_addr;
		pdev_params->pdev_id = h_pdev->rp_pdev_id;
		pdev = h_pdev->rp_pdev_ptr;
	}

	pdev_params->routing_id = h_pdev->segment_id;
	pdev_params->id_index = h_pdev->cert_slot_id;
	pdev_params->rid_base = h_pdev->rid_base;
	pdev_params->rid_top = h_pdev->rid_top;
	pdev_params->hash_algo = h_pdev->hash_algo;

	host_rmi_pdev_create(pdev, pdev_params, &result);

	if (ep_pdev &&
	    (unpack_return_code(result.x[0]).status == RMI_INCOMPLETE)) {
		u_register_t create_handle = 0UL;
		u_register_t donate_req = 0UL;

		create_handle = result.x[1];
		donate_req = result.x[2];
		if (host_sro_drive(create_handle, result.x[0], donate_req) != 0) {
			return -1;
		}
		result.x[0] = RMI_SUCCESS;
	}
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("PDEV create failed: %lu\n", result.x[0]);
		return -1;
	}

	return 0;
}

static int host_pdev_set_key(struct host_pdev *dev)
{
	struct rmi_public_key_params *pubkey_params;
	struct smc_result result;

	pubkey_params = allocate_granule(1U);
	memset(pubkey_params, 0, GRANULE_SIZE);

	pubkey_params->key_addr = (uintptr_t)dev->public_key;
	pubkey_params->metadata_addr = (uintptr_t)dev->public_key_metadata;
	pubkey_params->key_len = dev->public_key_len;
	pubkey_params->metadata_len = dev->public_key_metadata_len;

	host_rmi_pdev_set_pubkey(dev->ep_pdev_ptr, pubkey_params, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	return 0;
}

static int host_pdev_stop(struct host_pdev *dev, bool ep_pdev)
{
	struct smc_result result;
	void **pdev_ptr;

	pdev_ptr = ep_pdev ? &dev->ep_pdev_ptr : &dev->rp_pdev_ptr;
	host_rmi_pdev_stop(*pdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	return 0;
}

static int host_pdev_abort(struct host_pdev *dev, bool ep_pdev)
{
	void **pdev_ptr;
	struct smc_result result;

	pdev_ptr = ep_pdev ? &dev->ep_pdev_ptr : &dev->rp_pdev_ptr;
	host_rmi_pdev_abort(*pdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	return 0;
}

/*
 * Destroy a STOPPED endpoint or root-port PDEV through RMI. Drive endpoint
 * reclaim and return zero on success or -1 on an RMI/SRO failure.
 */
int host_pdev_destroy(struct host_pdev *dev, bool ep_pdev)
{
	struct smc_result result;
	u_register_t destroy_handle = 0UL;
	u_register_t donate_req = 0UL;
	void **pdev_ptr;

	pdev_ptr = ep_pdev ? &dev->ep_pdev_ptr : &dev->rp_pdev_ptr;
	host_rmi_pdev_destroy(*pdev_ptr, &result);
	if (ep_pdev &&
	    (unpack_return_code(result.x[0]).status == RMI_INCOMPLETE)) {
		destroy_handle = result.x[1];
		donate_req = result.x[2];
		if (host_sro_drive(destroy_handle, result.x[0], donate_req) != 0) {
			return -1;
		}
		result.x[0] = RMI_SUCCESS;
	}
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	return 0;
}

static int host_dev_get_state(struct host_pdev *h_pdev,
			      bool ep_pdev,
			      struct host_vdev *h_vdev,
			      unsigned char *state)
{
	if (h_vdev) {
		return host_vdev_get_state(h_vdev, state);
	} else {
		return host_pdev_get_state(h_pdev, ep_pdev, state);
	}
}

static unsigned long host_rmi_dev_communicate(struct host_realm *realm,
					      struct host_pdev *h_pdev,
					      bool ep_pdev,
					      struct host_vdev *h_vdev)
{
	struct smc_result result;

	if (h_vdev) {
		assert(realm != NULL);
		host_rmi_vdev_communicate(realm->rd,
					  h_vdev->pdev_ptr,
					  h_vdev->vdev_ptr,
					  h_vdev->dev_comm_data,
					  &result);
	} else {
		void **pdev_ptr;

		pdev_ptr = ep_pdev ? &h_pdev->ep_pdev_ptr : &h_pdev->rp_pdev_ptr;
		host_rmi_pdev_communicate(*pdev_ptr,
					  h_pdev->dev_comm_data,
					  &result);
	}

	return result.x[0];
}

static int host_pdev_cache_device_object(struct host_pdev *h_pdev,
					 uint8_t dev_obj_id,
					 const uint8_t *dev_obj_buf,
					 unsigned long dev_obj_buf_len)
{
	int rc = -1;

	/*
	 * During PDEV communicate device object of type certificate or VCA is
	 * cached
	 */
	if (dev_obj_id == RMI_DEV_COMM_OBJECT_IDENTITY) {
		if ((h_pdev->cert_chain_len + dev_obj_buf_len) >
		    (size_t)HOST_PDEV_CERT_LEN_MAX) {
			return -1;
		}

		INFO("%s: cache_cert: offset: 0x%lx, len: 0x%lx\n",
		     __func__,
		     h_pdev->cert_chain_len,
		     dev_obj_buf_len);

		memcpy((void *)(h_pdev->cert_chain + h_pdev->cert_chain_len),
		       dev_obj_buf,
		       dev_obj_buf_len);
		h_pdev->cert_chain_len += dev_obj_buf_len;
		rc = 0;
	} else if (dev_obj_id == RMI_DEV_COMM_OBJECT_PROTOCOL_DATA) {
		if ((h_pdev->vca_len + dev_obj_buf_len) >
		    (size_t)HOST_PDEV_VCA_LEN_MAX) {
			return -1;
		}

		INFO("%s: vca: offset: 0x%lx, len: 0x%lx\n",
		     __func__,
		     h_pdev->vca_len,
		     dev_obj_buf_len);

		memcpy((void *)(h_pdev->vca + h_pdev->vca_len),
		       dev_obj_buf,
		       dev_obj_buf_len);
		h_pdev->vca_len += dev_obj_buf_len;
		rc = 0;
	}

	return rc;
}

/*
 * Append a VDEV measurement or interface-report fragment to the Host cache.
 * Return 0 on success, or -1 for an unsupported object or exhausted cache.
 */
static int host_vdev_cache_device_object(struct host_vdev *h_vdev,
					 uint8_t dev_obj_id,
					 const uint8_t *dev_obj_buf,
					 unsigned long dev_obj_buf_len)
{
	uint8_t *cache;
	size_t *cache_len;
	size_t cache_max_len;

	if (dev_obj_id == RMI_DEV_COMM_OBJECT_MEASUREMENTS) {
		cache = h_vdev->meas;
		cache_len = &h_vdev->meas_len;
		cache_max_len = (size_t)HOST_VDEV_MEAS_LEN_MAX;
	} else if (dev_obj_id == RMI_DEV_COMM_OBJECT_INTERFACE_REPORT) {
		cache = h_vdev->ifc_report;
		cache_len = &h_vdev->ifc_report_len;
		cache_max_len = (size_t)HOST_VDEV_IFC_REPORT_LEN_MAX;
	} else {
		return -1;
	}

	if ((cache == NULL) || (*cache_len > cache_max_len) ||
	    (dev_obj_buf_len > cache_max_len - *cache_len)) {
		return -1;
	}

	(void)memcpy(cache + *cache_len, dev_obj_buf, dev_obj_buf_len);
	*cache_len += dev_obj_buf_len;
	return 0;
}

static int host_dev_cache_device_object(struct host_pdev *h_pdev,
					struct host_vdev *h_vdev,
					uint8_t *dev_obj_buf,
					unsigned char cache_obj_id,
					size_t cache_offset,
					size_t cache_len)
{
	int rc;

	if ((cache_len == 0) ||
	    ((cache_offset + cache_len) > GRANULE_SIZE)) {
		INFO("Invalid cache offset/length\n");
		return -1;
	}

	dev_obj_buf = dev_obj_buf + cache_offset;

	if (h_vdev) {
		rc = host_vdev_cache_device_object(h_vdev,
						   cache_obj_id,
						   dev_obj_buf,
						   cache_len);
	} else {
		rc = host_pdev_cache_device_object(h_pdev,
						   cache_obj_id,
						   dev_obj_buf,
						   cache_len);
	}

	if (rc != 0) {
		INFO("%s: failed\n", __func__);
	}

	return rc;
}

static int host_dev_cache_dev_req_resp(struct host_pdev *h_pdev,
				       struct host_vdev *h_vdev,
				       struct rmi_dev_comm_enter *dcomm_enter,
				       struct rmi_dev_comm_exit *dcomm_exit)
{
	int rc;

	rc = 0;

	if ((dcomm_exit->flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_CACHE_BIT) != 0U) {
		rc = host_dev_cache_device_object(h_pdev,
						  h_vdev,
						  (uint8_t *)dcomm_enter->req_addr,
						  dcomm_exit->cache_obj_id,
						  dcomm_exit->cache_req_offset,
						  dcomm_exit->cache_req_len);
		if (rc != 0) {
			INFO("host_dev_cache_device_object REQ failed\n");
			return -1;
		}
	}

	if ((dcomm_exit->flags & RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT) != 0U) {
		rc = host_dev_cache_device_object(h_pdev,
						  h_vdev,
						  (uint8_t *)dcomm_enter->resp_addr,
						  dcomm_exit->cache_obj_id,
						  dcomm_exit->cache_rsp_offset,
						  dcomm_exit->cache_rsp_len);
		if (rc != 0) {
			INFO("host_dev_cache_device_object RSP failed\n");
			return -1;
		}
	}

	return rc;
}

int host_pdev_spdm_rsp_communicate(struct host_pdev *h_pdev,
					  struct rmi_dev_comm_enter *dcomm_enter,
					  struct rmi_dev_comm_exit *dcomm_exit)
{
	bool is_sspdm;
	size_t resp_len;
	int rc;

	/* todo: validate DevCommExit flags */
	if (dcomm_exit->protocol == RMI_DEV_COMM_PROTOCOL_SPDM) {
		is_sspdm = false;
	} else if (dcomm_exit->protocol == RMI_DEV_COMM_PROTOCOL_SECURE_SPDM) {
		is_sspdm = true;
	} else {
		INFO("Invalid dev_comm_exit.protocol\n");
		return -1;
	}

	resp_len = 0UL;
	assert(h_pdev->spdm_rsp_id >= 0);
	rc = host_spdm_rsp_communicate(h_pdev->spdm_rsp_id,
				       (void *)dcomm_enter->req_addr,
				       dcomm_exit->req_len,
				       (void *)dcomm_enter->resp_addr,
				       &resp_len,
				       is_sspdm);

	/*
	 * Set IoEnter args for next pdev_communicate. Upon
	 * success or error call pdev_communicate
	 */
	if (rc == 0) {
		dcomm_enter->status = RMI_DEV_COMM_ENTER_STATUS_RESPONSE;
		dcomm_enter->resp_len = resp_len;
	} else {
		dcomm_enter->status = RMI_DEV_COMM_ENTER_STATUS_ERROR;
		dcomm_enter->resp_len = 0;
		rc = -1;
	}

	return rc;
}

/*
 * Drive PDEV or VDEV communication to the target state and, if requested,
 * the STREAM_WAIT exit. Return zero on completion or -1 on failure.
 * Resume a firmware RSP_WAIT with status NONE and no device response.
 * UNLOCK can begin in ERROR, so continue its yielded exchanges until
 * the exit flags report completion before treating ERROR as a failure.
 */
int host_dev_communicate(struct host_realm *realm,
			 struct host_pdev *h_pdev,
			 bool ep_pdev,
			 struct host_vdev *h_vdev,
			 unsigned char target_state,
			bool go_until_wait_flag_set)
{
	int rc;
	unsigned char state;
	u_register_t error_state;
	u_register_t ret;
	struct rmi_dev_comm_enter *dcomm_enter;
	struct rmi_dev_comm_exit *dcomm_exit;
	bool recovering_vdev;
	bool stop;

	if (h_vdev) {
		if (h_vdev->dev_comm_data == NULL) {
			return -1;
		}

		dcomm_enter = &h_vdev->dev_comm_data->enter;
		dcomm_exit = &h_vdev->dev_comm_data->exit;

		error_state = RMI_VDEV_STATE_ERROR;
	} else {
		if (h_pdev->dev_comm_data == NULL) {
			return -1;
		}

		dcomm_enter = &h_pdev->dev_comm_data->enter;
		dcomm_exit = &h_pdev->dev_comm_data->exit;

		error_state = RMI_PDEV_STATE_ERROR;
	}

	dcomm_enter->status = RMI_DEV_COMM_ENTER_STATUS_NONE;
	dcomm_enter->resp_len = 0;

	rc = host_dev_get_state(h_pdev, ep_pdev, h_vdev, &state);
	if (rc != 0) {
		return rc;
	}

	/* A VDEV can remain in ERROR until the unlock exchange completes. */
	recovering_vdev = (h_vdev != NULL) && (state == RMI_VDEV_STATE_ERROR) &&
			  (target_state == RMI_VDEV_STATE_UNLOCKED);
	stop = false;
	do {
		ret = host_rmi_dev_communicate(realm, h_pdev, ep_pdev, h_vdev);
		if (ret != RMI_SUCCESS) {
			ERROR("host_rmi_dev_communicate failed\n");
			rc = -1;
			break;
		}

		/*
		 * If cache is set, then the corresponding buffer(s) has the
		 * device object to be cached.
		 */
		if ((dcomm_exit->flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_CACHE_BIT) != 0U ||
		    (dcomm_exit->flags & RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT) != 0U) {
			rc = host_dev_cache_dev_req_resp(h_pdev,
							 h_vdev,
							 dcomm_enter,
							 dcomm_exit);
			if (rc != 0) {
				ERROR("host_dev_cache_dev_req_resp failed\n");
				break;
			}
		}

		/* Send request to PDEV's DOE and get response */
		if ((dcomm_exit->flags & RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT) != 0U) {
			rc = host_pdev_spdm_rsp_communicate(h_pdev, dcomm_enter, dcomm_exit);
			if (rc != 0) {
				ERROR("host_pdev_doe_communicate failed\n");
				break;
			}
		} else {
			dcomm_enter->status = RMI_DEV_COMM_ENTER_STATUS_NONE;
			dcomm_enter->resp_len = 0UL;
		}

		rc = host_dev_get_state(h_pdev, ep_pdev, h_vdev, &state);
		if (rc != 0) {
			break;
		}
		if (state == target_state) {
			/*
			 * The target state was reached, but for some
			 * transitions this is not enough, need to continue
			 * calling it till certain flags are cleared, or wait
			 * flag is set in the exit. wait for that to happen.
			 */
			if (go_until_wait_flag_set) {
				stop = ((dcomm_exit->flags &
					 RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT) != 0U);
			} else {
				stop = dcomm_exit->flags == 0;
			}
		} else if ((state == error_state) &&
			   (!recovering_vdev || (dcomm_exit->flags == 0U))) {
			ERROR("Failed to reach target_state %u instead of %u\n",
			      state,
			      (unsigned int)target_state);
			rc = -1;
			stop = true;
		}
	} while (!stop);

	return rc;
}

static int host_pdev_communicate_till_wait(struct host_pdev *h_pdev, bool ep_pdev)
{
	int rc;
	unsigned char state;

	rc = host_dev_get_state(h_pdev, ep_pdev, NULL, &state);
	if (rc != 0) {
		return rc;
	}

	rc = host_dev_communicate(NULL, h_pdev, ep_pdev, NULL, state, true);
	if (rc != 0) {
		ERROR("pdev_state_transition: failed\n");
	}
	return rc;
}

/*
 * Invoke RMI handler to transition PDEV state to 'to_state'
 */
static int host_pdev_transition(struct host_pdev *h_pdev, bool ep_pdev, unsigned char to_state)
{
	int rc;

	switch (to_state) {
	case RMI_PDEV_STATE_NEW:
		rc = host_pdev_create(h_pdev, ep_pdev);
		break;
	case RMI_PDEV_STATE_NEEDS_KEY:
		rc = host_dev_communicate(NULL, h_pdev, ep_pdev,
					  NULL, RMI_PDEV_STATE_NEEDS_KEY, false);
		break;
	case RMI_PDEV_STATE_HAS_KEY:
		rc = host_pdev_set_key(h_pdev);
		break;
	case RMI_PDEV_STATE_READY:
		rc = host_dev_communicate(NULL, h_pdev, ep_pdev, NULL, RMI_PDEV_STATE_READY, false);
		break;
	case RMI_PDEV_STATE_STOPPED:
		/* Abort communication in case the device's comm state is not idle */
		INFO("Abort communication, may return RMI_RMI_ERROR_DEVICE\n");
		(void)host_pdev_abort(h_pdev, ep_pdev);

		rc = host_pdev_stop(h_pdev, ep_pdev);
		if (rc != 0) {
			break;
		}
		rc = host_dev_communicate(NULL, h_pdev, ep_pdev,
					  NULL, RMI_PDEV_STATE_STOPPED, false);
		break;
	default:
		rc = -1;
	}

	if (rc != 0) {
		INFO("RMI command failed\n");
		return -1;
	}

	if (!is_host_pdev_state(h_pdev, ep_pdev, to_state)) {
		ERROR("PDEV state not [%s]\n", get_pdev_state_str(to_state));
		return -1;
	}

	return 0;
}

static int host_pdev_stream_complete(struct host_pdev *h_pdev)
{
	int rc;
	struct smc_result result;


	/* Now we need to call pdev_communicate on the devices until the wait flag is set */
	rc = host_pdev_communicate_till_wait(h_pdev, false);
	if (rc != 0) {
		ERROR("PDEV TSM connect rp_pdev_connect: failed\n");
		return -1;
	}

	rc = host_pdev_communicate_till_wait(h_pdev, true);
	if (rc != 0) {
		ERROR("PDEV TSM connect ep_pdev_connect: failed\n");
		return -1;
	}

	/* call pdev communicate to let both pdevs reach PDEV_OP_STREAM_COMPLETE */
	rc = host_pdev_transition(h_pdev, false, RMI_PDEV_STATE_READY);
	if (rc != 0) {
		ERROR("PDEV TSM connect state transitions complete for rp_pdev: failed\n");
		return -1;
	}

	rc = host_pdev_transition(h_pdev, true, RMI_PDEV_STATE_READY);
	if (rc != 0) {
		ERROR("PDEV TSM connect state transitions complete for ep_pdev: failed\n");
		return -1;
	}

	/* Finally complete the stream operation */
	host_rmi_pdev_stream_complete(
		h_pdev->ep_pdev_ptr,
		h_pdev->rp_pdev_ptr,
		h_pdev->stream_handle, &result);

	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("PDEV TSM connect stream complete: failed\n");
		return -1;
	}

	return 0;
}

static int host_pdev_stream_connect(struct host_pdev *pdev)
{
	struct rmi_pdev_stream_params *stream_params;
	struct smc_result result;
	int rc;

	stream_params = allocate_granule(1U);
	memset(stream_params, 0, GRANULE_SIZE);
	stream_params->flags = 0UL;
	stream_params->stream_type = RMI_PDEV_STREAM_NCOH;
	stream_params->pdev_1 = (unsigned long)pdev->ep_pdev_ptr;
	stream_params->pdev_2 = (unsigned long)pdev->rp_pdev_ptr;
	stream_params->ide_sid = pdev->ide_sid;
	stream_params->num_addr_range = 0UL;

	INFO("%s: issue connect\n", __func__);
	host_rmi_pdev_stream_connect(stream_params, &pdev->stream_handle, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		rc = -1;
		goto out_free;
	}

	rc = host_pdev_stream_complete(pdev);

out_free:
	/* allocate_granule is a bump allocator; nothing to free */
	return rc;
}

/*
 * Disconnect and complete the active PDEV stream. Return zero if no stream
 * exists or after successful completion; return -1 on an RMI/DA failure.
 */
int host_pdev_stream_disconnect(struct host_pdev *pdev)
{
	struct smc_result result;

	if (pdev->stream_handle == 0UL) {
		return 0;
	}

	host_rmi_pdev_stream_disconnect(pdev->ep_pdev_ptr, pdev->rp_pdev_ptr,
					pdev->stream_handle, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	if (host_pdev_stream_complete(pdev) != 0) {
		return -1;
	}

	pdev->stream_handle = 0UL;
	return 0;
}

static int host_pdev_stream_key_refresh(struct host_pdev *pdev)
{
	struct smc_result result;

	INFO("%s: issue refresh\n", __func__);
	host_rmi_pdev_stream_key_refresh(pdev->ep_pdev_ptr, pdev->rp_pdev_ptr,
					 pdev->stream_handle, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	return host_pdev_stream_complete(pdev);
}

static int host_pdev_do_ide_ops(struct host_pdev *pdev)
{
	/*
	 * Establish the NCOH stream between the RP and EP PDEV pair first, then
	 * exercise the IDE key refresh flow on that connected stream.
	 */
	if (host_pdev_stream_connect(pdev) != 0) {
		INFO("PDEV stream connect failed\n");
		return -1;
	}

	if (host_pdev_stream_key_refresh(pdev) != 0) {
		INFO("PDEV stream key refresh failed\n");
		return -1;
	}

	return 0;
}

/*
 * Connect the responder and allocate Host resources for one endpoint pair.
 * No RMI PDEV object is created here. Return zero on success or -1 after
 * cleaning up a failed setup. The caller must have booted an active RMM.
 */
int host_pdev_setup(struct host_pdev *dev)
{
	struct smc_result result;
	int rc = -1;
	int spdm_rsp_id = -1;

	memset(dev, 0, sizeof(struct host_pdev));
	dev->spdm_rsp_id = -1;

	/* Connect with SPDM responder emu */
	rc = host_spdm_rsp_connect(&spdm_rsp_id);
	if (rc != 0) {
		INFO("Connect to SPDM responder failed.\n");
		return -1;
	}
	dev->spdm_rsp_id = spdm_rsp_id;

	/*
	 * Expose stable PCIe identifiers to RMM/Realm. The SPDM responder ID is
	 * only used to route DOE traffic from fake host to the emulator.
	 */
	dev->segment_id = HOST_PDEV_SEGMENT_ID;
	dev->ep_pdev_id = HOST_CREATE_BDF(HOST_PDEV_BUS, HOST_PDEV_DEV,
					 HOST_PDEV_FUNC);
	dev->rid_base = (unsigned int)dev->ep_pdev_id;
	dev->rid_top = dev->rid_base + 1U;
	dev->ide_sid = HOST_PDEV_IDE_SID;

	/* Allocate granule for EP_PDEV and delegate */
	dev->ep_pdev_ptr = allocate_granule(1U);
	memset(dev->ep_pdev_ptr, 0, GRANULE_SIZE);
	host_rmi_granule_range_delegate(dev->ep_pdev_ptr,
			dev->ep_pdev_ptr + GRANULE_SIZE,
			&result);
	/* Allocate granule for RP_PDEV and delegate */
	dev->rp_pdev_ptr = allocate_granule(1U);
	memset(dev->rp_pdev_ptr, 0, GRANULE_SIZE);
	host_rmi_granule_range_delegate(dev->rp_pdev_ptr,
			dev->rp_pdev_ptr + GRANULE_SIZE,
			&result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		rc = -1;
		goto out_cleanup;
	}

	/* Create a extended capability DVSEC in Root Port config space */
	dev->rp_pdev_id = HOST_ROOT_PORT_ID;
	dev->ecam_addr = host_utils_pci_get_ecam_base();

	INFO("dev->ecam_addr = %lx\n", dev->ecam_addr);
	assert((dev->ecam_addr & (SZ_256M - 1U)) == 0U);

	rc = host_utils_pci_rp_dvsec_setup(dev->rp_pdev_id);
	if (rc != 0) {
		INFO("pci_rp_dvsec_setup failed.\n");
		rc = -1;
		goto out_cleanup;
	}

	/* Allocate dev_comm_data and send/recv buffer for Dev communication */
	dev->dev_comm_data = (struct rmi_dev_comm_data *)allocate_granule(1U);
	memset(dev->dev_comm_data, 0, sizeof(struct rmi_dev_comm_data));
	dev->dev_comm_data->enter.req_addr = (unsigned long)allocate_granule(1U);
	dev->dev_comm_data->enter.resp_addr = (unsigned long)allocate_granule(1U);

	/* Allocate buffer to cache device certificate */
	dev->cert_slot_id = 0;
	dev->cert_chain = (uint8_t *)malloc((size_t)HOST_PDEV_CERT_LEN_MAX);
	dev->cert_chain_len = 0;
	if (dev->cert_chain == NULL) {
		rc = -1;
		goto out_cleanup;
	}

	/* Allocate buffer to cache device VCA */
	dev->vca = (uint8_t *)malloc((size_t)HOST_PDEV_VCA_LEN_MAX);
	dev->vca_len = 0;
	if (dev->vca == NULL) {
		rc = -1;
		goto out_cleanup;
	}

	/* Allocate buffer to store extracted public key */
	dev->public_key = allocate_granule(1U);
	if (dev->public_key == NULL) {
		rc = -1;
		goto out_cleanup;
	}
	dev->public_key_len = GRANULE_SIZE;

	/* Allocate buffer to store public key metadata */
	dev->public_key_metadata = allocate_granule(1U);
	if (dev->public_key_metadata == NULL) {
		rc = -1;
		goto out_cleanup;
	}
	dev->public_key_metadata_len = GRANULE_SIZE;

	/* Set algorithm to use for device digests */
	dev->hash_algo = RMI_HASH_SHA_512;

	return 0;

out_cleanup:
	host_pdev_cleanup(dev, true);
	host_pdev_cleanup(dev, false);
	return rc;
}

/*
 * Activate the PSMMU for the given SMMU index and create the L2 stream
 * table entry for the specified SID.
 *
 * Returns 0 on success, -1 on failure.
 */
int host_psmmu_setup(unsigned int smmu_idx, unsigned long sid)
{
	unsigned long psmmu_ptr;
	unsigned long handle;
	unsigned long donate_req;
	struct smc_result result;
	void *params_ptr;

	psmmu_ptr = host_util_get_smmu_ns_base(smmu_idx);

	/* Allocate params granule (psmmu_params = all zeros is valid) */
	params_ptr = allocate_granule(1U);
	memset(params_ptr, 0, GRANULE_SIZE);

	/* Step 1: PSMMU_ACTIVATE */
	host_rmi_psmmu_activate(psmmu_ptr, params_ptr,
				&handle, &donate_req, &result);
	if (unpack_return_code(result.x[0]).status != RMI_INCOMPLETE) {
		ERROR("PSMMU activate failed: 0x%lx\n", result.x[0]);
		return -1;
	}

	if (host_sro_drive(handle, result.x[0], donate_req) != 0) {
		ERROR("PSMMU activate SRO failed\n");
		return -1;
	}

	INFO("PSMMU[%u] activated\n", smmu_idx);

	/* Step 2: PSMMU_ST_L2_CREATE for the required SID */
	host_rmi_psmmu_st_l2_create(psmmu_ptr, sid,
				    &handle, &donate_req, &result);
	if (unpack_return_code(result.x[0]).status != RMI_INCOMPLETE) {
		ERROR("PSMMU ST_L2_CREATE failed: 0x%lx\n", result.x[0]);
		return -1;
	}

	if (host_sro_drive(handle, result.x[0], donate_req) != 0) {
		ERROR("PSMMU ST_L2_CREATE SRO failed\n");
		return -1;
	}

	INFO("PSMMU[%u] L2 stream table created for SID 0x%lx\n", smmu_idx, sid);
	return 0;
}

/*
 * Create an endpoint with num_rids consecutive requester IDs starting at its
 * BDF, then establish its secure session. RMI validates the endpoint RID range.
 *
 * Returns:
 *	0	- No device found or DA is disabled in RMI features
 *	-1	- Error during device setup
 *	int	- Value other than 0 or -1 corresponds to the device id
 */
int host_pdev_probe_and_setup_rids(uint16_t num_rids)
{
	unsigned long feat_reg2;
	struct smc_result result;
	struct host_pdev *pdev;
	uint8_t public_key_algo;
	int rc;

	pdev = &gbl_host_pdev;

	/* Check if DA enabled in RMI features */
	host_rmi_features(RMI_FEATURE_REGISTER_2_INDEX, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}
	feat_reg2 = result.x[1];

	if (EXTRACT(RMI_FEATURE_REGISTER_2_DA_EN, feat_reg2) ==
	    RMI_FEATURE_FALSE) {
		INFO("RMI FEAT DA not enabled. Skipping DA ABIs\n");
		return 0;
	}

	/* Allocate granules. Skip DA ABIs if host_pdev_setup fails */
	rc = host_pdev_setup(pdev);
	if (rc == -1) {
		INFO("host_pdev_setup failed. skipping DA ABIs...\n");
		return 0;
	}
	pdev->rid_top = pdev->rid_base + num_rids;

	/* Setup RP_PDEV */

	/* Call rmi_pdev_create to transition PDEV to STATE_NEW */
	rc = host_pdev_transition(pdev, false, RMI_PDEV_STATE_NEW);
	if (rc != 0) {
		ERROR("PDEV transition: NULL -> STATE_NEW failed\n");
		host_pdev_cleanup(pdev, false);
		return -1;
	}

	/* Call rmi_pdev_communicate to transition PDEV to READY state */
	rc = host_pdev_transition(pdev, false, RMI_PDEV_STATE_READY);
	if (rc != 0) {
		INFO("PDEV transition: PDEV_HAS_KEY -> PDEV_READY failed\n");
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	/* Setup EP_PDEV */

	/* Call rmi_pdev_create to transition PDEV to STATE_NEW */
	rc = host_pdev_transition(pdev, true, RMI_PDEV_STATE_NEW);
	if (rc != 0) {
		ERROR("PDEV transition: NULL -> STATE_NEW failed\n");
		host_pdev_cleanup(pdev, true);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	/* Call rmi_pdev_communicate to transition PDEV to NEEDS_KEY */
	rc = host_pdev_transition(pdev, true, RMI_PDEV_STATE_NEEDS_KEY);
	if (rc != 0) {
		ERROR("PDEV transition: PDEV_NEW -> PDEV_NEEDS_KEY failed\n");
		(void)host_pdev_reclaim((int)pdev->ep_pdev_id);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	/* Get public key. Verifying cert_chain not done by host but by Realm? */
	rc = host_get_public_key_from_cert_chain(pdev->cert_chain,
						 pdev->cert_chain_len,
						 pdev->public_key,
						 &pdev->public_key_len,
						 pdev->public_key_metadata,
						 &pdev->public_key_metadata_len,
						 &public_key_algo);
	if (rc != 0) {
		ERROR("Get public key failed\n");
		(void)host_pdev_reclaim((int)pdev->ep_pdev_id);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	if (public_key_algo == PUBLIC_KEY_ALGO_ECDSA_ECC_NIST_P256) {
		pdev->public_key_sig_algo = RMI_SIGNATURE_ALGORITHM_ECDSA_P256;
	} else if (public_key_algo == PUBLIC_KEY_ALGO_ECDSA_ECC_NIST_P384) {
		pdev->public_key_sig_algo = RMI_SIGNATURE_ALGORITHM_ECDSA_P384;
	} else {
		pdev->public_key_sig_algo = RMI_SIGNATURE_ALGORITHM_RSASSA_3072;
	}
	INFO("DEV public key len/sig_algo: %ld/%d\n",
	     pdev->public_key_len,
	     pdev->public_key_sig_algo);

	/* Call rmi_pdev_set_key transition PDEV to HAS_KEY */
	rc = host_pdev_transition(pdev, true, RMI_PDEV_STATE_HAS_KEY);
	if (rc != 0) {
		INFO("PDEV transition: PDEV_NEEDS_KEY -> PDEV_HAS_KEY failed\n");
		(void)host_pdev_reclaim((int)pdev->ep_pdev_id);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	/* Call rmi_pdev_communicate to transition PDEV to READY state */
	rc = host_pdev_transition(pdev, true, RMI_PDEV_STATE_READY);
	if (rc != 0) {
		INFO("PDEV transition: PDEV_HAS_KEY -> PDEV_READY failed\n");
		(void)host_pdev_reclaim((int)pdev->ep_pdev_id);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	/* do host_pdev IDE key refresh and IDE reset */
	rc = host_pdev_do_ide_ops(pdev);
	if (rc != 0) {
		INFO("PDEV IDE refresh, reset failed\n");
		(void)host_pdev_reclaim((int)pdev->ep_pdev_id);
		(void)host_pdev_reclaim((int)pdev->rp_pdev_id);
		return -1;
	}

	return (int)pdev->ep_pdev_id;
}

/* Probe a single-RID endpoint, returning its ID or the probe status. */
int host_pdev_probe_and_setup(void)
{
	return host_pdev_probe_and_setup_rids(1U);
}

/*
 * Stop PDEV and terminate secure session and call PDEV destroy
 */
int host_pdev_reclaim(int host_pdev_id)
{
	struct host_pdev *pdev;
	int rc;
	bool ep_pdev;

	pdev = &gbl_host_pdev;
	if (pdev->ep_pdev_id == (unsigned long)host_pdev_id) {
		ep_pdev = true;
	} else if (pdev->rp_pdev_id == (unsigned long)host_pdev_id) {
		ep_pdev = false;
	} else {
		return -1;
	}

	rc = 0;

	if (pdev->stream_handle != 0UL) {
		if (host_pdev_stream_disconnect(pdev) != 0) {
			INFO("PDEV stream disconnect failed\n");
			rc = -1;
		}
	}

	/* Do pdev_communicate to terminate secure session */
	if (host_pdev_transition(pdev, ep_pdev, RMI_PDEV_STATE_STOPPED) != 0) {
		INFO("PDEV transition: to PDEV_STATE_STOPPED failed\n");
		rc = -1;
	}

	if (host_pdev_destroy(pdev, ep_pdev) != 0) {
		INFO("PDEV transition: to STATE_NULL failed\n");
		rc = -1;
	}

	host_pdev_cleanup(pdev, ep_pdev);
	return rc;
}

/*
 * Allocate granules needed for a VDEV object like device communication data,
 * response buffer, VDEV AUX granules and memory required to device
 * measurements, interface report.
 */
static int host_vdev_setup(struct host_pdev *h_pdev,
			   struct host_vdev *h_vdev,
			   unsigned long vdev_tdi_id)
{
	struct smc_result result;
	int rc;

	memset(h_vdev, 0, sizeof(struct host_vdev));

	/*
	 * Currently assigning one device is supported, for more than one device
	 * the VMM view of vdev_id and Realm view of device_id must match
	 */
	h_vdev->vdev_id = HOST_DA_VDEV_ID;

	/* This is TDI id, this must be same as PDEV ID */
	assert(h_pdev->ep_pdev_id == vdev_tdi_id);
	h_vdev->tdi_id = vdev_tdi_id;

	h_vdev->flags = 0UL;
	h_vdev->pdev_ptr = h_pdev->ep_pdev_ptr;

	/* Allocate granule for VDEV and delegate */
	h_vdev->vdev_ptr = allocate_granule(1U);
	memset(h_vdev->vdev_ptr, 0, GRANULE_SIZE);
	host_rmi_granule_range_delegate(h_vdev->vdev_ptr,
					(h_vdev->vdev_ptr + GRANULE_SIZE),
					&result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		rc = -1;
		goto out_cleanup;
	}

	/* Allocate dev_comm_data and send/recv buffer for Dev communication */
	h_vdev->dev_comm_data = (struct rmi_dev_comm_data *)allocate_granule(1U);
	memset(h_vdev->dev_comm_data, 0, sizeof(struct rmi_dev_comm_data));
	h_vdev->dev_comm_data->enter.req_addr = (unsigned long)
			allocate_granule(1U);
	h_vdev->dev_comm_data->enter.resp_addr = (unsigned long)
			allocate_granule(1U);

	/* Allocate buffer to cache device measurements */
	h_vdev->meas = (uint8_t *)malloc((size_t)HOST_VDEV_MEAS_LEN_MAX);
	h_vdev->meas_len = 0;
	if (h_vdev->meas == NULL) {
		rc = -1;
		goto out_cleanup;
	}

	/* Allocate buffer to cache device interface report */
	h_vdev->ifc_report = (uint8_t *)malloc((size_t)HOST_VDEV_IFC_REPORT_LEN_MAX);
	h_vdev->ifc_report_len = 0;
	if (h_vdev->ifc_report == NULL) {
		rc = -1;
		goto out_cleanup;
	}

	return (int)h_vdev->vdev_id;

out_cleanup:
	host_vdev_cleanup(h_vdev);
	return rc;
}

/*
 * Bind a VDEV to the Realm and leave its INIT operation pending. Return the
 * VDEV ID on success, or -1 if setup or RMI_VDEV_CREATE fails.
 */
int host_vdev_create_pending(struct host_realm *realm, unsigned long host_vdev_tdi_id)
{
	struct rmi_vdev_params *vdev_params;
	struct smc_result result;
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	int host_vdev_id;

	h_pdev = &gbl_host_pdev;
	h_vdev = &gbl_host_vdev;

	/*
	 * Set up host VDEV. Allocate vdev granules and vdev communication
	 * data
	 */
	host_vdev_id = host_vdev_setup(h_pdev, h_vdev, host_vdev_tdi_id);
	if (host_vdev_id < 0) {
		INFO("host_vdev_setup failed\n");
		return -1;
	}

	/* Create vdev and bind it to the Realm */
	vdev_params = allocate_granule(1U);
	memset(vdev_params, 0, GRANULE_SIZE);

	vdev_params->vdev_id = h_vdev->vdev_id;
	vdev_params->tdi_id = h_vdev->tdi_id;
	vdev_params->flags = h_vdev->flags;

	host_rmi_vdev_create(realm->rd,
			     h_pdev->ep_pdev_ptr,
			     h_vdev->vdev_ptr,
			     vdev_params,
			     &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		host_vdev_cleanup(h_vdev);
		return -1;
	}
	return host_vdev_id;
}

/*
 * Create a VDEV and complete its initial communication. Return the VDEV ID
 * on success, or -1 if creation or communication fails.
 */
int host_vdev_assign(struct host_realm *realm, unsigned long host_vdev_tdi_id)
{
	int host_vdev_id;

	host_vdev_id = host_vdev_create_pending(realm, host_vdev_tdi_id);
	if (host_vdev_id < 0) {
		return -1;
	}

	/*
	 * Drive VDEV communication once after create so VDEV/PDEV communication
	 * state is settled.
	 */
	if (host_dev_communicate(realm, &gbl_host_pdev, true, &gbl_host_vdev,
				 RMI_VDEV_STATE_UNLOCKED, false) != 0) {
		ERROR("VDEV create -> UNLOCKED transition failed\n");
		host_vdev_cleanup(&gbl_host_vdev);
		return -1;
	}
	return host_vdev_id;
}

/*
 * Issue VDEV_LOCK and drive SPDM communication until the VDEV is LOCKED
 * and exit flags are clear.
 */
int host_vdev_lock(struct host_realm *realm, int host_vdev_id)
{
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	struct smc_result result;
	int rc;

	assert(realm != NULL);
	assert(host_vdev_id >= 0);

	if (host_da_lookup_device((unsigned long)host_vdev_id, &h_vdev, &h_pdev) != 0) {
		return -1;
	}

	host_rmi_vdev_lock(realm->rd, h_vdev->pdev_ptr, h_vdev->vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_LOCK failed: %lu\n", result.x[0]);
		return -1;
	}

	rc = host_dev_communicate(realm, h_pdev, true, h_vdev,
				  RMI_VDEV_STATE_LOCKED, false);
	if (rc != 0) {
		ERROR("VDEV lock -> LOCKED communication failed\n");
		return rc;
	}

	INFO("VDEV lock -> LOCKED communication completed\n");
	return 0;
}

int host_vdev_start(struct host_realm *realm, int host_vdev_id)
{
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	struct smc_result result;

	assert(realm != NULL);
	assert(host_vdev_id >= 0);

	if (host_da_lookup_device((unsigned long)host_vdev_id, &h_vdev, &h_pdev) != 0) {
		return -1;
	}

	host_rmi_vdev_start(realm->rd, h_vdev->pdev_ptr, h_vdev->vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_START failed: %lu\n", result.x[0]);
		return -1;
	}

	return host_dev_communicate(realm, h_pdev, true, h_vdev,
				    RMI_VDEV_STATE_STARTED, false);
}

/* Complete the SPDM exchange before returning to the Realm. */
static unsigned long host_vdev_get_measurements(
	struct host_realm *realm, struct host_pdev *h_pdev, struct host_vdev *h_vdev,
	const struct rhi_vdev_get_measurement_params *params)
{
	struct smc_result result;
	unsigned char state;

	if ((host_dev_get_state(h_pdev, true, h_vdev, &state) != 0) ||
	    (state == RMI_VDEV_STATE_ERROR)) {
		return RHI_DA_ERROR_DEVICE;
	}

	if (h_vdev->meas_params == NULL) {
		h_vdev->meas_params = allocate_granule(1U);
	}
	(void)memset(h_vdev->meas_params, 0, sizeof(*h_vdev->meas_params));
	h_vdev->meas_params->flags = params->flags;
	(void)memcpy(h_vdev->meas_params->nonce, params->nonce,
		     sizeof(h_vdev->meas_params->nonce));
	host_rmi_vdev_get_measurements(realm->rd, h_vdev->pdev_ptr,
				       h_vdev->vdev_ptr, h_vdev->meas_params, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_GET_MEASUREMENTS failed: %lu\n", result.x[0]);
		return RHI_DA_ERROR_DEVICE;
	}

	/* Each retrieval replaces the previous request/response transcript. */
	h_vdev->meas_len = 0U;
	if ((host_dev_communicate(realm, h_pdev, true, h_vdev, state, false) != 0) ||
	    (h_vdev->meas_len == 0U)) {
		h_vdev->meas_len = 0U;
		ERROR("VDEV measurement communication failed\n");
		return RHI_DA_ERROR_DEVICE;
	}

	INFO("VDEV measurements cached: %zu bytes\n", h_vdev->meas_len);
	return RHI_DA_SUCCESS;
}

int host_vdev_get_interface_report(struct host_realm *realm, int host_vdev_id)
{
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	struct smc_result result;
	unsigned char state;

	assert(realm != NULL);
	assert(host_vdev_id >= 0);

	if ((host_da_lookup_device((unsigned long)host_vdev_id, &h_vdev, &h_pdev) != 0) ||
	    (host_vdev_get_state(h_vdev, &state) != 0)) {
		return -1;
	}

	host_rmi_vdev_get_interface_report(realm->rd, h_vdev->pdev_ptr,
					   h_vdev->vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_GET_INTERFACE_REPORT failed: %lu\n", result.x[0]);
		return -1;
	}

	h_vdev->ifc_report_len = 0U;
	if ((host_dev_communicate(realm, h_pdev, true, h_vdev, state, false) != 0) ||
	    (h_vdev->ifc_report_len == 0U)) {
		h_vdev->ifc_report_len = 0U;
		ERROR("VDEV interface report retrieval failed\n");
		return -1;
	}

	INFO("VDEV interface report cached: %zu bytes\n", h_vdev->ifc_report_len);
	return 0;
}

int host_vdev_abort_pending_report(struct host_realm *realm, int host_vdev_id)
{
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	struct smc_result result;
	unsigned char state;

	assert(realm != NULL);
	assert(host_vdev_id >= 0);

	if (host_da_lookup_device((unsigned long)host_vdev_id, &h_vdev, &h_pdev) != 0) {
		return -1;
	}

	/* Queue the report and abort it before sending the request to the device. */
	host_rmi_vdev_get_interface_report(realm->rd, h_vdev->pdev_ptr,
					   h_vdev->vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_GET_INTERFACE_REPORT failed: %lu\n", result.x[0]);
		return -1;
	}

	host_rmi_vdev_abort(realm->rd, h_vdev->pdev_ptr, h_vdev->vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		ERROR("RMI_VDEV_ABORT failed: %lu\n", result.x[0]);
		return -1;
	}

	if ((host_vdev_get_state(h_vdev, &state) != 0) ||
	    (state != RMI_VDEV_STATE_ERROR)) {
		ERROR("VDEV failed to reach ERROR after abort\n");
		return -1;
	}

	return 0;
}

/*
 * Unlock when necessary, destroy the VDEV, then release Host buffers. ERROR
 * permits an UNLOCK retry. Abort failed transport to unwind any yielded app.
 * Return -1 with Host ownership intact if cleanup or destruction cannot complete.
 */
int host_vdev_reclaim(struct host_realm *realm, int host_vdev_id)
{
	void *rd_ptr;
	void *pdev_ptr;
	void *vdev_ptr;
	struct host_pdev *h_pdev;
	struct host_vdev *h_vdev;
	struct smc_result result;
	unsigned char state;

	assert(host_vdev_id >= 0);

	vdev_ptr = host_find_vdev_from_id(host_vdev_id);
	pdev_ptr = host_find_pdev_from_vdev(vdev_ptr);

	h_pdev = get_host_pdev_from_ptr(pdev_ptr);
	h_vdev = get_host_vdev_from_ptr(vdev_ptr);

	assert(vdev_ptr != NULL);
	assert(pdev_ptr != NULL);
	assert(h_pdev != NULL);
	assert(h_vdev != NULL);

	rd_ptr = realm->rd;

	if (host_vdev_get_state(h_vdev, &state) != 0) {
		return -1;
	}

	if ((state == RMI_VDEV_STATE_LOCKED) || (state == RMI_VDEV_STATE_STARTED) ||
	    (state == RMI_VDEV_STATE_ERROR)) {
		host_rmi_vdev_unlock(rd_ptr, pdev_ptr, vdev_ptr, &result);
		if (!IS_RMI_RESULT_SUCCESS(result)) {
			return -1;
		}

		if (host_dev_communicate(realm, h_pdev, true, h_vdev,
					 RMI_VDEV_STATE_UNLOCKED, false) != 0) {
			/* A failed transport may leave the app yielded in UNLOCK. */
			host_rmi_vdev_abort(rd_ptr, pdev_ptr, vdev_ptr, &result);
			if (host_vdev_get_state(h_vdev, &state) != 0 ||
			    state != RMI_VDEV_STATE_UNLOCKED) {
				return -1;
			}
		}
	}

	host_rmi_vdev_destroy(rd_ptr, pdev_ptr, vdev_ptr, &result);
	if (!IS_RMI_RESULT_SUCCESS(result)) {
		return -1;
	}

	host_vdev_cleanup(h_vdev);
	return 0;
}

/* Resolve an RHI object ID without relying on RMI object encodings. */
static unsigned long host_da_cached_object(struct host_pdev *h_pdev,
					   struct host_vdev *h_vdev,
					   unsigned long object,
					   const uint8_t **cache, size_t *length)
{
	switch (object) {
	case RHI_DA_DEV_VCA:
		*cache = h_pdev->vca;
		*length = h_pdev->vca_len;
		break;
	case RHI_DA_DEV_CERTIFICATE:
		*cache = h_pdev->cert_chain;
		*length = h_pdev->cert_chain_len;
		break;
	case RHI_DA_DEV_MEASUREMENTS:
		*cache = h_vdev->meas;
		*length = h_vdev->meas_len;
		break;
	case RHI_DA_DEV_INTERFACE_REPORT:
		*cache = h_vdev->ifc_report;
		*length = h_vdev->ifc_report_len;
		break;
	default:
		return RHI_DA_ERROR_INVALID_OBJECT;
	}
	if ((*cache == NULL) || (*length == 0U)) {
		return RHI_DA_ERROR_DATA_NOT_AVAILABLE;
	}
	return RHI_DA_SUCCESS;
}

/* Validate a fake IPA range within the shared Host buffer. */
static void *host_da_shared_buffer(struct host_realm *realm, uintptr_t ipa,
				   size_t length)
{
	uintptr_t offset;

	if ((realm->rhi_shared == 0UL) || (ipa < realm->rhi_shared)) {
		return NULL;
	}
	offset = ipa - realm->rhi_shared;
	if ((offset > GRANULE_SIZE) || (length > GRANULE_SIZE - offset)) {
		return NULL;
	}
	return (void *)ipa;
}

static unsigned long host_da_rhi_lookup_device(unsigned long vdev_id,
					       struct host_vdev **h_vdev,
					       struct host_pdev **h_pdev)
{
	int rc = host_da_lookup_device(vdev_id, h_vdev, h_pdev);

	if (rc == 0) {
		return RHI_DA_SUCCESS;
	}
	return (rc == -ENOENT) ? RHI_DA_ERROR_INVALID_VDEV_ID : RHI_DA_ERROR_DEVICE;
}

static unsigned long host_da_rhi_get_measurements(struct host_realm *realm)
{
	const struct rmi_rec_exit *exit = &realm->rec_run->exit;
	struct rhi_vdev_get_measurement_params params;
	struct host_vdev *h_vdev;
	struct host_pdev *h_pdev;
	unsigned long status;
	const void *buffer;

	status = host_da_rhi_lookup_device(exit->gprs[1], &h_vdev, &h_pdev);
	if (status != RHI_DA_SUCCESS) {
		return status;
	}
	buffer = host_da_shared_buffer(realm, exit->gprs[2], sizeof(params));
	if (buffer == NULL) {
		return RHI_DA_ERROR_ACCESS_FAILED;
	}
	(void)memcpy(&params, buffer, sizeof(params));
	if ((params.flags & ~RHI_VDEV_MEASUREMENT_FLAGS_RAW) != 0UL) {
		return RHI_DA_ERROR_INPUT;
	}
	return host_vdev_get_measurements(realm, h_pdev, h_vdev, &params);
}

/* Decode the implemented DEN0148 1.0-bet3 DA calls. */
static unsigned long host_da_rhi_call(struct host_realm *realm)
{
	const struct rmi_rec_exit *exit = &realm->rec_run->exit;
	struct rmi_rec_enter *enter = &realm->rec_run->enter;
	struct host_vdev *h_vdev;
	struct host_pdev *h_pdev;
	uint32_t function_id = (uint32_t)exit->gprs[0];
	const uint8_t *cache;
	size_t cache_len;
	size_t length;
	void *buffer;
	unsigned long status;

	switch (function_id) {
	case RHI_DA_VERSION:
		return RHI_DA_VERSION_1_0;
	case RHI_DA_FEATURES:
		return RHI_DA_FEATURE_OBJECT_SIZE | RHI_DA_FEATURE_OBJECT_READ |
		       RHI_DA_FEATURE_VDEV_GET_MEASUREMENTS;
	case RHI_DA_VDEV_GET_MEASUREMENTS:
		return host_da_rhi_get_measurements(realm);
	case RHI_DA_OBJECT_SIZE:
	case RHI_DA_OBJECT_READ:
		break;
	default:
		return SMC_NOT_SUPPORTED;
	}
	status = host_da_rhi_lookup_device(exit->gprs[1], &h_vdev, &h_pdev);
	if (status != RHI_DA_SUCCESS) {
		return status;
	}

	status = host_da_cached_object(h_pdev, h_vdev, exit->gprs[2], &cache, &cache_len);
	if (status != RHI_DA_SUCCESS) {
		return status;
	}
	if (function_id == RHI_DA_OBJECT_SIZE) {
		enter->gprs[1] = cache_len;
		return RHI_DA_SUCCESS;
	}
	/* gprs[5] is an offset in the cached object, not in the output buffer. */
	if (exit->gprs[5] >= cache_len) {
		return RHI_DA_ERROR_INVALID_OFFSET;
	}
	buffer = host_da_shared_buffer(realm, exit->gprs[3], exit->gprs[4]);
	if (buffer == NULL) {
		return RHI_DA_ERROR_ACCESS_FAILED;
	}
	length = MIN(cache_len - exit->gprs[5], exit->gprs[4]);
	(void)memcpy(buffer, cache + exit->gprs[5], length);
	enter->gprs[1] = length;
	return RHI_DA_SUCCESS;
}

/* Protocol errors are returned to the Realm in the next REC_ENTER. */
static void host_da_host_call(struct host_realm *realm)
{
	const struct rmi_rec_exit *exit = &realm->rec_run->exit;
	struct rmi_rec_enter *enter = &realm->rec_run->enter;

	(void)memset(enter, 0, sizeof(*enter));
	enter->gprs[0] = (exit->imm == 0U) ? host_da_rhi_call(realm) : SMC_NOT_SUPPORTED;
}

/* Run the next DA coroutine phase, serving host calls until its FIQ exit. */
static int host_realm_run_da_flow(struct host_realm *realm, const char *flow)
{
	struct smc_result result;
	unsigned long exit_reason;

	/* Enter the next Realm phase registered by the fake-host entry point. */
	memset(realm->rec_run, 0, sizeof(*realm->rec_run));
	do {
		host_rmi_rec_enter(realm->rec, realm->rec_run, &result);
		if (!IS_RMI_RESULT_SUCCESS(result)) {
			ERROR("%s REC_ENTER failed: %lu\n", flow, result.x[0]);
			return -1;
		}
		exit_reason = realm->rec_run->exit.exit_reason;
		if (exit_reason == RMI_EXIT_HOST_CALL) {
			host_da_host_call(realm);
		}
	} while (exit_reason == RMI_EXIT_HOST_CALL);

	if (exit_reason == RMI_EXIT_FIQ) {
		INFO("Realm executed %s successfully\n", flow);
		return 0;
	}
	ERROR("Unexpected REC exit reason during %s: %lu\n", flow, exit_reason);
	return -1;
}

int host_realm_run_da(struct host_realm *realm)
{
	return host_realm_run_da_flow(realm, "DA RSI");
}

int host_realm_run_da_measurements(struct host_realm *realm)
{
	return host_realm_run_da_flow(realm, "SPDM measurement retrieval");
}
