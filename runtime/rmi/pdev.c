/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app.h>
#include <arch.h>
#include <arch_features.h>
#include <buffer.h>
#include <debug.h>
#include <dev.h>
#include <dev_assign_app.h>
#include <dev_assign_ide.h>
#include <feature.h>
#include <granule.h>
#include <pcpu_data.h>
#include <pdev_comm.h>
#include <rmm_el3_ifc.h>
#include <sizes.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <string.h>
#include <utils_def.h>

#define RMI_PDEV_FLAGS_VALID_MASK  (MASK(RMI_PDEV_FLAGS_SPDM) | MASK(RMI_PDEV_FLAGS_CATEGORY))
#define PCIE_BDF_VALID_MASK		((unsigned long)UINT16_MAX)

struct pdev_stream_aux {
	struct pdev_stream streams[RMI_PDEV_STREAM_TYPE_COUNT];
};

static inline unsigned long pack_stream_handle(unsigned long pd1_addr,
					       unsigned char stream_type) {
	assert(GRANULE_ALIGNED(pd1_addr));
	assert(stream_type < RMI_PDEV_STREAM_TYPE_COUNT);
	return pd1_addr + stream_type;
}

/* Returns false on unpack failure. Returns true on success. */
static inline bool unpack_stream_handle(unsigned long handle,
					unsigned long *pd1_addr,
					unsigned char *stream_type) {
	unsigned long st;

	st = handle & (~GRANULE_MASK);

	if (st >= RMI_PDEV_STREAM_TYPE_COUNT) {
		return false;
	}

	*pd1_addr = handle & GRANULE_MASK;
	*stream_type = (unsigned char)st;

	return true;
}

struct pdev_stream (*pdev_streams_granules_lock_map(struct granule *g_streams))
	[RMI_PDEV_STREAM_TYPE_COUNT]
{
	struct pdev_stream_aux *stream_aux;

	assert(g_streams != NULL);
	granule_lock(g_streams, GRANULE_STATE_PDEV_AUX);

	stream_aux = buffer_granule_map(g_streams, SLOT_PDEV_STREAM);
	if (stream_aux == NULL) {
		granule_unlock(g_streams);
		return NULL;
	}

	return &stream_aux->streams;
}

struct pdev_stream *pdev_stream_granules_lock_map(struct granule *g_streams,
						  unsigned char stream_type)
{
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT];

	assert(stream_type < RMI_PDEV_STREAM_TYPE_COUNT);

	streams = pdev_streams_granules_lock_map(g_streams);
	if (streams == NULL) {
		return NULL;
	}

	return &(*streams)[stream_type];
}

void pdev_streams_granules_unmap_unlock(
	struct granule *g_streams,
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT])
{
	struct pdev_stream_aux *stream_aux;

	assert(streams != NULL);

	stream_aux = (struct pdev_stream_aux *)(
		(uintptr_t)streams - offsetof(struct pdev_stream_aux, streams));
	assert(GRANULE_ALIGNED(stream_aux));

	buffer_unmap(stream_aux);
	granule_unlock(g_streams);
}

void pdev_stream_granules_unmap_unlock(struct granule *g_streams,
				       struct pdev_stream *stream,
				       unsigned char stream_type)
{
	struct pdev_stream_aux *stream_aux;
	uintptr_t pdev_streams_addr;

	assert(stream_type < RMI_PDEV_STREAM_TYPE_COUNT);
	assert(stream != NULL);

	pdev_streams_addr = (uintptr_t)stream - (stream_type * sizeof(struct pdev_stream));
	stream_aux = (struct pdev_stream_aux *)(
		pdev_streams_addr - offsetof(struct pdev_stream_aux, streams));

	pdev_streams_granules_unmap_unlock(g_streams, &stream_aux->streams);
}

static bool pdev_routing_id_is_valid(unsigned long hb_base,
				     unsigned long routing_id)
{
	return rmm_el3_ifc_is_pci_segment_valid(hb_base, routing_id);
}

static bool pdev_pci_id_is_valid(unsigned long hb_base,
				 unsigned long bdf,
				 unsigned long flags)
{
	if ((bdf & ~PCIE_BDF_VALID_MASK) != 0UL) {
		return false;
	}

	if (PDEV_CATEGORY_FROM_FLAGS(flags) == RMI_PDEV_ROOTPORT) {
		return rmm_el3_ifc_is_root_port_id_valid(hb_base, (unsigned int)bdf);
	}

	return rmm_el3_ifc_is_bdf_valid(hb_base, (unsigned int)bdf);
}

static unsigned int pdev_get_max_num_vdevs(unsigned int rid_base,
					   unsigned int rid_top)
{
	return rid_top - rid_base;
}

/*
 * For an integrated PDEV the range [pdev.rid_base, pdev.rid_top) falls within the
 * platform-assigned RID range for the corresponding device.
 */
static bool pdev_rid_range_is_valid(unsigned long hb_base,
				    unsigned int rid_base,
				    unsigned int rid_top)
{
	/* rid_top is exclusive, so it may be one past the last 16-bit RID. */
	if ((rid_base >= rid_top) ||
	    (rid_top > ((unsigned int)UINT16_MAX + 1U))) {
		return false;
	}

	if (pdev_get_max_num_vdevs(rid_base, rid_top) >
	    PDEV_MAX_VDEVS(MAX_VDEVS_ORDER_PER_PDEV)) {
		return false;
	}

	return rmm_el3_ifc_is_rid_range_valid(hb_base, rid_base, rid_top);
}

/*
 * - The hb_base, routing_id, pdev_id are valid for the platform.
 * - If communication with the device does not use SPDM, id_index is 0.
 * - The parameters are consistent with the PDEV invariants.
 *
 * - hb_base: Base address of the host bridge. For PCIe devices, this is the CPU-visible
 *	      physical base address of the host bridge ECAM configuration window
 * - routing_id: PCIe segment identifier
 * - pdev_id: Device id. For PCIe devices this is the BDF id.
 * For RootPort devices hash_algo, rid_base and rid_top ignored,
 * check only for endpoint devices.
 */
static unsigned long validate_rmi_pdev_params(struct rmi_pdev_params *pd_params)
{
	if ((PDEV_CATEGORY_FROM_FLAGS(pd_params->flags) != RMI_PDEV_ROOTPORT)) {
		if (!pdev_rid_range_is_valid(pd_params->hb_base,
					     pd_params->rid_base,
					     pd_params->rid_top)) {
			return RMI_ERROR_INPUT;
		}

		/* Validate hash algorithm */
		/* coverity[uninit_use:SUPPRESS] */
		if ((pd_params->hash_algo != RMI_HASH_SHA_256) &&
		    (pd_params->hash_algo != RMI_HASH_SHA_512) &&
		    (pd_params->hash_algo != RMI_HASH_SHA_384)) {
			return RMI_ERROR_INPUT;
		}
	}

	if ((pd_params->flags & ~RMI_PDEV_FLAGS_VALID_MASK) != 0U) {
		return RMI_ERROR_INPUT;
	}

	if ((EXTRACT(RMI_PDEV_FLAGS_SPDM, pd_params->flags) ==
	     RMI_PDEV_SPDM_FALSE) && (pd_params->id_index != 0UL)) {
		return RMI_ERROR_INPUT;
	}

	/*
	 * This implementation supports Root Ports and off-chip accelerator
	 * endpoints. Off-chip endpoints require SPDM; on-chip endpoints are
	 * not supported.
	 */
	/* coverity[uninit_use:SUPPRESS] */
	if ((PDEV_CATEGORY_FROM_FLAGS(pd_params->flags) == RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP)) {
		if ((EXTRACT(RMI_PDEV_FLAGS_SPDM, pd_params->flags) != RMI_PDEV_SPDM_TRUE)) {
			return RMI_ERROR_INPUT;
		}
	} else if (PDEV_CATEGORY_FROM_FLAGS(pd_params->flags) != RMI_PDEV_ROOTPORT) {
		return RMI_ERROR_INPUT;
	}

	if (!pdev_routing_id_is_valid(pd_params->hb_base,
				      pd_params->routing_id) ||
	    !pdev_pci_id_is_valid(pd_params->hb_base, pd_params->pdev_id,
				  pd_params->flags)) {
		return RMI_ERROR_INPUT;
	}

	return RMI_SUCCESS;
}

static unsigned long pdev_get_app_aux_count_from_flags(unsigned long pdev_flags)
{
	(void)pdev_flags;

	/*
	 * The current implementation requires that RMI_PDEV_SPDM_TRUE
	 * is set in the flags.
	 */
	assert(EXTRACT(RMI_PDEV_FLAGS_SPDM, pdev_flags) == RMI_PDEV_SPDM_TRUE);

	/*
	 * Currently, the number of pages required to instantiate an app is
	 * hardcoded in the app header. In this implementation, aux_count
	 * does not depend on the flags set in pdev_flags. The worst case
	 * (i.e., the most granules) is assumed.
	 */
	return app_get_required_granule_count(RMM_DEV_ASSIGN_APP_ID);
}

static unsigned int pdev_get_vdev_range_aux_count(unsigned int max_num_vdevs)
{
	assert(max_num_vdevs <= PDEV_MAX_VDEVS(MAX_VDEVS_ORDER_PER_PDEV));

	return (unsigned int)PDEV_VDEV_RANGE_AUX_COUNT_FROM_SLOT_COUNT(max_num_vdevs);
}

static unsigned long
pdev_create_continue_rp(unsigned long pdev_addr, struct rmi_pdev_params *pdev_params);

/*
 * smc_pdev_create
 *
 * pdev_addr		- PA of the PDEV
 * pdev_params_addr	- PA of PDEV parameters
 */
void smc_pdev_create(unsigned long pdev_addr,
		     unsigned long pdev_params_addr,
		     struct smc_result *res)
{
	struct pdev *pd;
	struct granule *gr;
	struct rmi_pdev_params pdev_params; /* this consumes 4k of stack */
	bool ns_access_ok;
	unsigned long ret;
	unsigned int max_num_vdevs;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(pdev_params_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Map and copy PDEV parameters. */
	ns_access_ok = ns_buffer_read_addr(SLOT_NS, pdev_params_addr, 0U,
				      sizeof(struct rmi_pdev_params),
				      &pdev_params);
	if (!ns_access_ok) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* cppcheck-suppress knownConditionTrueFalse */
	/* coverity[uninit_use_in_call:SUPPRESS] */
	ret = validate_rmi_pdev_params(&pdev_params);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	/* No SRO is needed in case of rootport */
	if ((PDEV_CATEGORY_FROM_FLAGS(pdev_params.flags) == RMI_PDEV_ROOTPORT)) {
		res->x[0] = pdev_create_continue_rp(pdev_addr, &pdev_params);
		return;
	}

	/*
	 * Granules for the app, one page for stream
	 * objects, and enough pages to cache VDEV ranges for the RID span.
	 */
	max_num_vdevs = pdev_get_max_num_vdevs(pdev_params.rid_base,
						 pdev_params.rid_top);
	const size_t aux_count = pdev_get_app_aux_count_from_flags(pdev_params.flags) +
		MAX_PDEV_STREAM_AUX_COUNT +
		pdev_get_vdev_range_aux_count(max_num_vdevs);
	if (aux_count > MAX_PDEV_PARAM_AUX_GRANULES) {
		/*
		 * The PDEV cannot hold enough granules for this configuration.
		 * Increase MAX_PDEV_PARAM_AUX_GRANULES
		 */
		ERROR("PDEV object can hold at most %u aux granules (%lu required)\n",
			MAX_PDEV_PARAM_AUX_GRANULES, aux_count);
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	ret = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				   GRANULE_STATE_DELEGATED, &gr);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	pd = buffer_granule_map_zeroed(gr, SLOT_PDEV);
	ret = sro_aux_begin(gr, &pd->sro, SMC_RMI_PDEV_CREATE);
	if (ret != RMI_SUCCESS) {
		buffer_unmap(pd);
		granule_unlock(gr);
		res->x[0] = ret;
		return;
	}

	/* Snapshot immutable device configuration before requesting AUX pages. */
	pd->g_pdev = gr;
	pd->rmi_flags = pdev_params.flags;
	pd->rmi_hash_algo = pdev_params.hash_algo;
	pd->max_num_vdevs = max_num_vdevs;
	pd->dev.bdf = pdev_params.pdev_id;
	pd->dev.ecam_addr = pdev_params.hb_base;
	pd->dev.segment_id = (uint16_t)pdev_params.routing_id;
	pd->dev.cert_slot_id = pdev_params.id_index;
	pd->dev.rid_base = pdev_params.rid_base;
	pd->dev.rid_top = pdev_params.rid_top;
	sro_aux_init_create(&pd->sro, (unsigned int)aux_count, res);
	buffer_unmap(pd);
	granule_unlock_transition(gr, GRANULE_STATE_PARTIAL_SRO);
	res->x[1] = sro_aux_yield();
}

/*
 * Complete PDEV creation after donation and report the RMI result via @res.
 * The assigned SRO owns the PARTIAL_SRO PDEV and its PDEV_AUX pages, keeping
 * their fine struct granule objects alive until publication or rollback.
 */
void pdev_create_continue_ep(unsigned long fid, struct smc_result *res)
{
	struct granule *g_pdev;
	struct granule *all_aux_granules[MAX_PDEV_PARAM_AUX_GRANULES];
	uintptr_t *all_aux_granule_pas;
	struct pdev *pd;
	unsigned long ecam_addr;
	unsigned long bdf;
	struct dev_assign_params dparams;
	unsigned long smc_rc;
	int rc;
	unsigned int num_aux_granules;
	void *aux_mapped_addr;
	unsigned int num_app_aux_granules;
	unsigned int num_vdev_range_aux_granules;
	unsigned int app_aux_start_idx;
	unsigned int max_num_vdevs;

	assert(fid == SMC_RMI_OP_CONTINUE);

	(void)fid;

	/* Ensure all requested aux granules have been transferred */
	assert(my_sro_aux_object()->total_transferred ==
		my_sro_aux_object()->requested_aux_granules);

	num_aux_granules = (unsigned int)my_sro_aux_object()->requested_aux_granules;
	all_aux_granule_pas = my_sro_aux_object()->aux_granules_pa;
	for (unsigned int i = 0U; i < num_aux_granules; i++) {
		unsigned long addr = all_aux_granule_pas[i];

		all_aux_granules[i] = tr_addr_to_granule(addr);

		/* The granules should have been transitioned during donation */
		assert(all_aux_granules[i] != NULL);
		assert(granule_unlocked_state(all_aux_granules[i]) == GRANULE_STATE_PDEV_AUX);
	}

	/* The SRO-owned PARTIAL_SRO state pins the fine struct granule. */
	g_pdev = my_sro_aux_object()->g_object;
	granule_lock(g_pdev, GRANULE_STATE_PARTIAL_SRO);

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	max_num_vdevs = pd->max_num_vdevs;
	num_vdev_range_aux_granules = pdev_get_vdev_range_aux_count(max_num_vdevs);
	app_aux_start_idx = PDEV_VDEV_RANGES_AUX_GRANULE_IDX +
		num_vdev_range_aux_granules;

	/* The initial handler computed this count from the validated parameters. */
	assert(num_aux_granules >= app_aux_start_idx);

	num_app_aux_granules = num_aux_granules - app_aux_start_idx;
	assert(num_app_aux_granules <= ARRAY_SIZE(pd->g_app_aux));

	ecam_addr = pd->dev.ecam_addr;
	bdf = pd->dev.bdf;

	/* Call init routine to initialize device class specific state */
	/* Use stable object identity, never a transient mapped PDEV pointer */
	dparams.dev_handle = (void *)tr_granule_addr(g_pdev);
	dparams.rmi_hash_algo = pd->rmi_hash_algo;
	dparams.cert_slot_id = (uint8_t)pd->dev.cert_slot_id;
	dparams.bdf = bdf;

	if (PDEV_CATEGORY_FROM_FLAGS(pd->rmi_flags) == RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP) {
		dparams.has_ide = true;
		dparams.ecam_addr = ecam_addr;
	} else {
		dparams.has_ide = false;
	}

	/* Map and initialise the stream granule */
	/* NOLINTNEXTLINE(clang-analyzer-core.CallAndMessage) */
	aux_mapped_addr = buffer_granule_map_zeroed(
				all_aux_granules[PDEV_STREAM_AUX_GRANULE_IDX],
				SLOT_PDEV_STREAM);
	assert(aux_mapped_addr != NULL);

	buffer_unmap(aux_mapped_addr);

	for (unsigned int i = 0U; i < num_vdev_range_aux_granules; i++) {
		/* NOLINTNEXTLINE(clang-analyzer-core.CallAndMessage) */
		aux_mapped_addr = buffer_granule_map_zeroed(
			all_aux_granules[PDEV_VDEV_RANGES_AUX_GRANULE_IDX + i],
			SLOT_PDEV_VDEV_RANGE);
		assert(aux_mapped_addr != NULL);

		buffer_unmap(aux_mapped_addr);
	}

	/*
	 * Map app aux granules separately from the reserved aux granules so
	 * they occupy SLOT_PDEV_APP_AUX0 and above, matching the VA layout used
	 * during app execution.
	 */
	/* coverity[overrun-buffer-val:SUPPRESS] */
	aux_mapped_addr = buffer_pdev_app_aux_map_zeroed(
				&all_aux_granules[app_aux_start_idx],
				num_app_aux_granules);
	assert(aux_mapped_addr != NULL);

	rc = dev_assign_app_init(&pd->da_app_data,
		&all_aux_granule_pas[app_aux_start_idx],
		num_app_aux_granules,
		aux_mapped_addr,
		&dparams);

	if (rc == DEV_ASSIGN_STATUS_SUCCESS) {
		/* Initialize PDEV */
		pdev_comm_init(pd);
		pd->g_pdev = g_pdev;
		pd->num_vdevs = 0;
		pd->max_num_vdevs = (uint32_t)max_num_vdevs;
		pd->num_app_aux = num_app_aux_granules;
		pd->g_stream_aux = all_aux_granules[PDEV_STREAM_AUX_GRANULE_IDX];
		(void)memcpy((void *)pd->g_vdevs_ranges_aux,
			     (void *)(&all_aux_granules[PDEV_VDEV_RANGES_AUX_GRANULE_IDX]),
			     num_vdev_range_aux_granules * sizeof(struct granule *));
		(void)memcpy((void *)pd->g_app_aux,
			     (void *)(&all_aux_granules[app_aux_start_idx]),
			     pd->num_app_aux * sizeof(struct granule *));

		smc_rc = RMI_SUCCESS;
	} else {
		smc_rc = RMI_ERROR_INPUT;
	}

	buffer_pdev_app_aux_unmap(aux_mapped_addr, num_app_aux_granules);

	buffer_unmap(pd);
	/* The terminal handler clears the binding before publishing the PDEV. */
	granule_unlock(g_pdev);

	if (smc_rc != RMI_SUCCESS) {
		/*
		 * The command failed, so request the host to reclaim the
		 * donated memory and return.
		 */
		sro_aux_start_reclaim(res, smc_rc);
	} else {
		/* Finish the command with SUCCESS */
		res->x[0] = smc_rc;
		assert(res->x[2] == 0UL);
		assert(res->x[1] == 0UL);
	}
}

static unsigned long pdev_create_continue_rp(unsigned long pdev_addr,
					     struct rmi_pdev_params *pdev_params)
{
	struct granule *g_pdev;
	struct pdev *pd;
	unsigned long ecam_addr;
	unsigned long bdf;
	unsigned long ret;

	/* Lock pdev granule and map it */
	ret = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				   GRANULE_STATE_DELEGATED, &g_pdev);
	if (ret != RMI_SUCCESS) {
		return ret;
	}

	pd = buffer_granule_map_zeroed(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	ecam_addr = pdev_params->hb_base;
	bdf = pdev_params->pdev_id;

	/* Initialize PDEV */
	pdev_comm_init(pd);
	pd->g_pdev = g_pdev;
	pd->rmi_flags = pdev_params->flags;
	pd->num_vdevs = 0U;
	pd->max_num_vdevs = 0U;
	pd->rmi_hash_algo = RMI_HASH_SHA_256; /* Not used */

	/* Initialize PDEV pcie device */
	pd->dev.bdf = bdf;
	pd->dev.segment_id = (uint16_t)pdev_params->routing_id;
	pd->dev.ecam_addr = ecam_addr;
	pd->dev.cert_slot_id = pdev_params->id_index;
	pd->dev.rid_base = pdev_params->rid_base;
	pd->dev.rid_top = pdev_params->rid_top;

	/*
	 * Unlock and transit the PDEV granule state to GRANULE_STATE_PDEV.
	 */
	buffer_unmap(pd);
	granule_unlock_transition(g_pdev, GRANULE_STATE_PDEV);

	return RMI_SUCCESS;
}

void sro_pdev_release(bool created)
{
	struct granule *g_pdev = my_sro_aux_object()->g_object;
	struct pdev *pd;

	granule_lock(g_pdev, GRANULE_STATE_PARTIAL_SRO);
	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	sro_aux_finish(&pd->sro);
	buffer_unmap(pd);
	if (created) {
		granule_unlock_transition(g_pdev, GRANULE_STATE_PDEV);
	} else {
		granule_unlock_transition_to_delegated(g_pdev);
	}
}

/*
 * Copy and validate the Host's RmiDevCommEnter before device processing.
 * Return RMI_ERROR_INPUT for invalid arguments or inaccessible NS buffers,
 * RMI_ERROR_DEVICE for an unexpected status while communication is pending,
 * or RMI_SUCCESS. NS-access checks do not require fine tracking or pin the PAS.
 */
static unsigned long copyin_and_validate_dev_comm_enter(
				  unsigned long dev_comm_data_addr,
				  struct rmi_dev_comm_enter *enter_args,
				  unsigned int dev_comm_state)
{
	bool ns_access_ok;
	uint64_t probe;

	ns_access_ok = ns_buffer_read_addr(SLOT_NS, dev_comm_data_addr,
				      RMI_DEV_COMM_ENTER_OFFSET,
				      sizeof(struct rmi_dev_comm_enter),
				      enter_args);
	if (!ns_access_ok) {
		return RMI_ERROR_INPUT;
	}

	if (enter_args->status > RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		return RMI_ERROR_INPUT;
	}

	if (!GRANULE_ALIGNED(enter_args->req_addr) ||
	    !GRANULE_ALIGNED(enter_args->resp_addr) ||
	    (enter_args->resp_len > GRANULE_SIZE)) {
		return RMI_ERROR_INPUT;
	}

	if ((enter_args->status == RMI_DEV_COMM_ENTER_STATUS_RESPONSE) &&
		(enter_args->resp_len == 0U)) {
		return RMI_ERROR_INPUT;
	}

	/*
	 * Probe both buffers even if this call will not use them, so an NS-access
	 * failure is reported before entering the app. Accessibility can still
	 * change after these checks; subsequent accesses must remain fault-contained.
	 */
	ns_access_ok = ns_buffer_read_addr(SLOT_NS, enter_args->req_addr,
					 0U, sizeof(probe), &probe);
	if (!ns_access_ok) {
		return RMI_ERROR_INPUT;
	}

	ns_access_ok = ns_buffer_read_addr(SLOT_NS, enter_args->resp_addr,
					 0U, sizeof(probe), &probe);
	if (!ns_access_ok) {
		return RMI_ERROR_INPUT;
	}

	if ((dev_comm_state == DEV_COMM_PENDING) &&
	    (enter_args->status != RMI_DEV_COMM_ENTER_STATUS_NONE)) {
		return RMI_ERROR_DEVICE;
	}
	return RMI_SUCCESS;
}

/*
 * copyout DevCommExitArgs
 */
static unsigned long copyout_dev_comm_exit(unsigned long dev_comm_data_addr,
					   struct rmi_dev_comm_exit *exit_args)
{
	bool ns_access_ok;

	ns_access_ok = ns_buffer_write_addr(SLOT_NS, dev_comm_data_addr,
				       RMI_DEV_COMM_EXIT_OFFSET,
				       sizeof(struct rmi_dev_comm_exit),
				       exit_args);
	if (!ns_access_ok) {
		return RMI_ERROR_INPUT;
	}

	return RMI_SUCCESS;
}

static int copy_cached_digest(struct dev_comm_exit_shared *shared_ret,
			      struct dev_obj_digest *comm_digest_ptr)
{
	size_t digest_len = shared_ret->cached_digest.len;

	if ((digest_len == 0U) || (comm_digest_ptr == NULL) ||
	    (digest_len > sizeof(comm_digest_ptr->value))) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	(void)memcpy(comm_digest_ptr->value, shared_ret->cached_digest.value,
		     digest_len);
	comm_digest_ptr->len = digest_len;

	return DEV_ASSIGN_STATUS_SUCCESS;
}

static int copy_pdev_cached_digest(struct pdev *pdev, struct app_data_cfg *app_data)
{
	struct dev_comm_exit_shared *shared_ret;

	assert(app_data->el2_shared_page != NULL);
	shared_ret = app_data->el2_shared_page;

	if (shared_ret->cached_digest_type == CACHE_TYPE_VCA) {
		return copy_cached_digest(shared_ret, &(pdev->vca_digest));
	} else if (shared_ret->cached_digest_type == CACHE_TYPE_CERT) {
		return copy_cached_digest(shared_ret, &(pdev->cert_digest));
	} else if (shared_ret->cached_digest_type == CACHE_TYPE_NONE) {
		return DEV_ASSIGN_STATUS_SUCCESS;
	}
	assert(false);
	return DEV_ASSIGN_STATUS_DEVICE_ERROR;
}

static int copy_vdev_cached_digest(struct vdev *vdev, struct app_data_cfg *app_data)
{
	struct dev_comm_exit_shared *shared_ret;

	assert(app_data->el2_shared_page != NULL);
	shared_ret = app_data->el2_shared_page;

	if (shared_ret->cached_digest_type == CACHE_TYPE_MEAS) {
		return copy_cached_digest(shared_ret, &(vdev->meas_digest));
	} else if (shared_ret->cached_digest_type == CACHE_TYPE_INTERFACE_REPORT) {
		return copy_cached_digest(shared_ret, &(vdev->ifc_report_digest));
	} else if (shared_ret->cached_digest_type == CACHE_TYPE_NONE) {
		return DEV_ASSIGN_STATUS_SUCCESS;
	}
	assert(false);
	return DEV_ASSIGN_STATUS_DEVICE_ERROR;
}

static int pdev_dispatch_cmd_ready_rp(struct pdev *pd,
	struct rmi_dev_comm_enter *enter_args, struct rmi_dev_comm_exit *exit_args)
{
	/*
	 * Assert that we have an active stream operation in progress (not NONE
	 * or already RP_CONNECTED).
	 */
	assert((pd->op.stream_op_state != STREAM_OP_STATE_NONE) &&
	       (pd->op.stream_op_state != STREAM_OP_STATE_RP_CONNECTED));

	if (enter_args->status == RMI_DEV_COMM_ENTER_STATUS_ERROR) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	if (pd->op.stream_op_state == STREAM_OP_STATE_START) {
		/*
		 * RP_PDEV is first, but nothing to do so set ready, and wait
		 * for EP_PDEV.
		 */
		pd->op.stream_op_state = STREAM_OP_STATE_RP_READY;
		exit_args->flags |= RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT;
		return DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD;
	} else if (pd->op.stream_op_state == STREAM_OP_STATE_RP_READY) {
		/* If RP_PDEV is ready, wait for EP_PDEV. */
		exit_args->flags |= RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT;
		return DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD;
	} else if (pd->op.stream_op_state == STREAM_OP_STATE_EP_READY) {
		/*
		 * If EP_PDEV is ready, return success to allow the RP_PDEV op
		 * change to PDEV_OP_STREAM_COMPLETE.
		 */
		pd->op.stream_op_state = STREAM_OP_STATE_RP_CONNECTED;
		return DEV_ASSIGN_STATUS_SUCCESS;
	}

	assert(false);
	return DEV_ASSIGN_STATUS_DEVICE_ERROR;
}

static int pdev_dispatch_cmd_ready_ep(struct pdev *pd, struct rmi_dev_comm_enter *enter_args,
		struct rmi_dev_comm_exit *exit_args)
{
	/* Following are not possible EP_PDEV comm_state should be idle */
	assert((pd->op.stream_op_state != STREAM_OP_STATE_NONE));

	if ((pd->op.stream_op_state == STREAM_OP_STATE_START) ||
	    (pd->op.stream_op_state == STREAM_OP_STATE_EP_READY)) {
		/* wait for RP_PDEV to be ready/complete. */
		(void)memset(exit_args, 0, sizeof(*exit_args));
		exit_args->flags |= RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT;
		return DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD;
	}

	if (pd->op.stream_op_state == STREAM_OP_STATE_RP_READY) {
		if (pd->op.curr == PDEV_OP_CONNECT) {
			return dev_assign_dev_communicate(&pd->da_app_data, enter_args,
				exit_args, NULL, NULL,
				DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP);
		} else if (pd->op.curr == PDEV_OP_DISCONNECT) {
			return dev_assign_dev_communicate(&pd->da_app_data, enter_args,
				exit_args, NULL, NULL,
				DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT);
		} else if (pd->op.curr == PDEV_OP_KEY_REFRESH) {
			return dev_assign_dev_communicate(&pd->da_app_data, enter_args,
				exit_args, NULL, NULL,
				DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH);
		}
		assert(false);
	}

	if (pd->op.stream_op_state == STREAM_OP_STATE_RP_CONNECTED) {
		/*
		 * If RP_PDEV is complete, return success to allow the EP_PDEV
		 * op change to PDEV_OP_STREAM_COMPLETE.
		 */
		(void)memset(exit_args, 0, sizeof(*exit_args));
		return DEV_ASSIGN_STATUS_SUCCESS;
	}

	assert(false);
	return DEV_ASSIGN_STATUS_DEVICE_ERROR;
}

/*
 * Dispatch or resume endpoint communication with the PDEV locked; return an
 * app status. Only an active stream operation uses
 * the cached stream state to advance the peer handshake.
 */
static int pdev_dispatch_cmd_ep(struct pdev *pd, struct rmi_dev_comm_enter *enter_args,
		struct rmi_dev_comm_exit *exit_args)
{
	int rc;
	bool copy_cached_digest_if_any = true;

	app_map_shared_page(&pd->da_app_data);

	if (pd->da_app_data.exit_flag == APP_EXIT_SVC_YIELD_FLAG) {
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, NULL, NULL, DEVICE_ASSIGN_APP_FUNC_ID_RESUME);
		goto out_handle_app_ret;
	}

	if (pd->op.curr == PDEV_OP_STOP) {
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, NULL, NULL,
			DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION);
		goto out_handle_app_ret;

	}

	switch (pd->rmi_state) {
	case RMI_PDEV_STATE_NEW:
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, NULL, NULL,
			DEVICE_ASSIGN_APP_FUNC_ID_CONNECT_INIT);
		break;
	case RMI_PDEV_STATE_HAS_KEY:
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, NULL, NULL,
			DEVICE_ASSIGN_APP_FUNC_ID_SECURE_SESSION);
		break;
	case RMI_PDEV_STATE_READY:
		rc = pdev_dispatch_cmd_ready_ep(pd, enter_args, exit_args);
		copy_cached_digest_if_any = false;
		break;
	default:
		assert(false);
		rc = -1;
	}

out_handle_app_ret:
	/* Normal IDE returns need the same stream handshake as resumed commands. */
	if ((rc == DEV_ASSIGN_STATUS_SUCCESS) &&
	    (pd->rmi_state == RMI_PDEV_STATE_READY) &&
	    pdev_comm_operation_is_stream(pd->op.curr) &&
	    (pd->op.stream_op_state == STREAM_OP_STATE_RP_READY)) {
		exit_args->flags |= RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT;
		rc = DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD;
		pd->op.stream_op_state = STREAM_OP_STATE_EP_READY;
	}
	if (rc < 0) {
		goto out;
	}

	if (copy_cached_digest_if_any &&
	    (copy_pdev_cached_digest(pd, &pd->da_app_data) != DEV_ASSIGN_STATUS_SUCCESS)) {
		rc = DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

out:
	app_unmap_shared_page(&pd->da_app_data);
	return rc;
}

static int pdev_dispatch_cmd_rp(struct pdev *pd, struct rmi_dev_comm_enter *enter_args,
		struct rmi_dev_comm_exit *exit_args)
{
	(void)memset(exit_args, 0, sizeof(*exit_args));

	if (pd->op.curr == PDEV_OP_STOP) {
		/* Nothing to do in this case. */
		return DEV_ASSIGN_STATUS_SUCCESS;
	}

	if (pd->rmi_state == RMI_PDEV_STATE_READY) {
		return pdev_dispatch_cmd_ready_rp(pd, enter_args, exit_args);
	}

	assert(pd->rmi_state == RMI_PDEV_STATE_NEW);
	return DEV_ASSIGN_STATUS_SUCCESS;
}

static int pdev_dispatch_cmd(struct pdev *pd, struct rmi_dev_comm_enter *enter_args,
		struct rmi_dev_comm_exit *exit_args)
{
	if (PDEV_CATEGORY(pd) == RMI_PDEV_ROOTPORT) {
		return pdev_dispatch_cmd_rp(pd, enter_args, exit_args);
	}
	return pdev_dispatch_cmd_ep(pd, enter_args, exit_args);
}

/* Dispatch a command to VDEV based on the VDEV state */
static int vdev_dispatch_cmd(struct pdev *pd, struct vdev *vd,
	struct rmi_dev_comm_enter *enter_args,
	struct rmi_dev_comm_exit *exit_args)
{
	int rc;
	struct dev_meas_params *meas_params_ptr = NULL;
	struct dev_tdisp_params *tdisp_params_ptr;

	if (vd->op == VDEV_OP_GET_MEAS) {
		meas_params_ptr = &vd->op_params.meas_params;
	} else {
		meas_params_ptr = NULL;
	}

	if ((vd->op == VDEV_OP_LOCK) ||
	    (vd->op == VDEV_OP_GET_REPORT) ||
	    (vd->op == VDEV_OP_START) ||
	    (vd->op == VDEV_OP_UNLOCK)) {
		tdisp_params_ptr = &vd->op_params.tdisp_params;
	} else {
		tdisp_params_ptr = NULL;
	}

	app_map_shared_page(&pd->da_app_data);

	if (vd->comm_state == DEV_COMM_ACTIVE) {
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args, exit_args,
			tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_RESUME);
		if (rc < 0) {
			goto out;
		}
		if (copy_vdev_cached_digest(vd, &pd->da_app_data) != DEV_ASSIGN_STATUS_SUCCESS) {
			rc = DEV_ASSIGN_STATUS_DEVICE_ERROR;
		}
		goto out;
	}

	switch (vd->op) {
	case VDEV_OP_GET_MEAS:
		/*
		 * In this VDEV op, the device measurement is retrieved and its
		 * hash needs to be calculated during device communication
		 */
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args, exit_args,
			tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_GET_MEASUREMENTS);
		break;
	case VDEV_OP_LOCK:
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_LOCK);
		break;
	case VDEV_OP_INIT:
		/* no need to communicate to the device, return success */
		(void)memset(exit_args, 0, sizeof(*exit_args));
		rc = DEV_ASSIGN_STATUS_SUCCESS;
		goto out;
	case VDEV_OP_UNLOCK:
		assert((vd->rmi_state == RMI_VDEV_STATE_STARTED) ||
		       (vd->rmi_state == RMI_VDEV_STATE_LOCKED) ||
		       (vd->rmi_state == RMI_VDEV_STATE_ERROR));
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_STOP);
		break;
	case VDEV_OP_GET_REPORT:
		/*
		 * In this RDEV op, the device interface report is retrieved and
		 * its hash needs to be calculated during device communication
		 */
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_REPORT);
		break;
	case VDEV_OP_START:
		rc = dev_assign_dev_communicate(&pd->da_app_data, enter_args,
			exit_args, tdisp_params_ptr, meas_params_ptr,
			DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_START);
		break;
	default:
		assert(false);
		rc = -1;
	}

	if (rc < 0) {
		goto out;
	}

	if (copy_vdev_cached_digest(vd, &pd->da_app_data) != DEV_ASSIGN_STATUS_SUCCESS) {
		rc = DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

out:
	app_unmap_shared_page(&pd->da_app_data);
	return rc;
}

/* Update VDEV communication state after a dispatched command. */
static void vdev_set_comm_state(int rc, bool app_unwound, uint32_t *comm_state)
{
	if (IS_DEV_ASSIGN_STATUS_COMM_BLOCKED(rc)) {
		assert(!app_unwound);
		*comm_state = DEV_COMM_ACTIVE;
	} else if (rc < 0) {
		if (app_unwound) {
			*comm_state = DEV_COMM_ERROR;
		} else {
			*comm_state = DEV_COMM_ACTIVE;
		}
	} else if (rc == DEV_ASSIGN_STATUS_SUCCESS) {
		assert(app_unwound);
		*comm_state = DEV_COMM_IDLE;
	} else {
		assert(false);
	}
}

/*
 * Abort the shared DA app only when its pending operation belongs to owner.
 * The caller holds the PDEV lock and any VDEV lock for owner. Return a DA app
 * status; a failed unwind leaves the owner recorded for a later retry.
 * Keep the PDEV mapped while the app unwinds so IDE services can access it.
 */
int dev_abort_app_if_owner(struct pdev *pd, struct granule *owner)
{
	void *aux_mapped_addr = NULL;
	int rc;

	assert((pd != NULL) && (owner != NULL));

	if (PDEV_CATEGORY(pd) == RMI_PDEV_ROOTPORT) {
		pd->da_app_owner = NULL;
		return DEV_ASSIGN_STATUS_SUCCESS;
	}
	if (pd->da_app_owner != owner) {
		return DEV_ASSIGN_STATUS_SUCCESS;
	}

	if (pd->num_app_aux > 0U) {
		/* coverity[overrun-buffer-val:SUPPRESS] */
		aux_mapped_addr = buffer_pdev_app_aux_map(pd->g_app_aux, pd->num_app_aux);
	}

	rc = dev_assign_abort_app_operation(&pd->da_app_data);

	if (aux_mapped_addr != NULL) {
		buffer_pdev_app_aux_unmap(aux_mapped_addr, pd->num_app_aux);
	}
	if (rc == DEV_ASSIGN_STATUS_SUCCESS) {
		pd->da_app_owner = NULL;
	}

	return rc;
}

/*
 * Dispatch PDEV or VDEV communication and complete its state transition.
 * The caller holds the PDEV granule lock and, for a VDEV, its granule lock.
 * g_vdev is that locked VDEV granule, or NULL for PDEV communication. Return
 * RMI_BUSY if a different operation owns the app, otherwise an RMI
 * status for host buffer access. The app result updates state separately.
 * Keep the PDEV mapped throughout app execution for IDE service access.
 * Its fine granule supplies the PDEV identity for IDE services and cleanup.
 * Reset shared IDE work budgets before dispatching PDEV communication.
 */
unsigned long dev_communicate(struct pdev *pd,
			      struct vdev *vd, struct granule *g_vdev,
			      unsigned long dev_comm_data_addr)
{
	struct rmi_dev_comm_enter enter_args;
	struct rmi_dev_comm_exit exit_args;
	struct granule *owner;
	unsigned long comm_rc;
	int rc;
	bool app_unwound;
	void *aux_mapped_addr = NULL;

	assert(pd != NULL);
	assert((vd == NULL) == (g_vdev == NULL));
	owner = (vd == NULL) ? pd->g_pdev : g_vdev;
	assert(owner != NULL);

	if (vd == NULL) {
		assert(pd->dev_comm_state != DEV_COMM_IDLE);
		assert(pd->dev_comm_state != DEV_COMM_ERROR);
	} else {
		assert(vd->comm_state != DEV_COMM_IDLE);
		assert(vd->comm_state != DEV_COMM_ERROR);
	}

	/* Validate RmiDevCommEnter arguments in DevCommData */
	/* coverity[uninit_use_in_call:SUPPRESS] */
	comm_rc = copyin_and_validate_dev_comm_enter(dev_comm_data_addr, &enter_args,
		(vd == NULL) ? pd->dev_comm_state : vd->comm_state);
	if (comm_rc != RMI_SUCCESS) {
		return comm_rc;
	}
	if ((pd->da_app_owner != NULL) &&
	    (pd->da_app_owner != owner)) {
		return RMI_BUSY;
	}

	/* Map app PDEV aux granules to slot starting SLOT_PDEV_APP_AUX0 */
	/* coverity[overrun-buffer-val:SUPPRESS] */
	if (pd->num_app_aux > 0U) {
		aux_mapped_addr = buffer_pdev_app_aux_map(pd->g_app_aux, pd->num_app_aux);
	}

	if (vd == NULL) {
		/* Initialize IDE bounds across DA app service in this communication call. */
		dev_assign_ide_km_begin(&pd->ide_km);
		rc = pdev_dispatch_cmd(pd, &enter_args, &exit_args);
	} else {
		rc = vdev_dispatch_cmd(pd, vd, &enter_args, &exit_args);
	}
	app_unwound = (PDEV_CATEGORY(pd) == RMI_PDEV_ROOTPORT) ||
		(pd->da_app_data.exit_flag != APP_EXIT_SVC_YIELD_FLAG);

	comm_rc = copyout_dev_comm_exit(dev_comm_data_addr,
				       &exit_args);
	if (comm_rc != RMI_SUCCESS) {
		/*
		 * Communication to device has happened, but failed to copy out
		 * to exit args. If a VDEV operation yielded, unwind the app before
		 * publishing the VDEV as error/idle. Otherwise VDEV_ABORT rejects
		 * the idle channel and VDEV_UNLOCK attempts to start a new command
		 * while the app is still yielded. Unwind PDEV operations too,
		 * before making the channel idle.
		 */
		bool unwind;

		if (vd != NULL) {
			unwind = !app_unwound;
		} else {
			/* Unwind any PDEV command before releasing its ownership. */
			unwind = PDEV_CATEGORY(pd) != RMI_PDEV_ROOTPORT;
		}
		if (unwind) {
			int abort_rc = dev_assign_abort_app_operation(&pd->da_app_data);

			app_unwound = abort_rc == DEV_ASSIGN_STATUS_SUCCESS;
		}
		rc = DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	if (aux_mapped_addr != NULL) {
		buffer_pdev_app_aux_unmap(aux_mapped_addr, pd->num_app_aux);
	}
	pd->da_app_owner = (!app_unwound || IS_DEV_ASSIGN_STATUS_COMM_BLOCKED(rc)) ?
		owner : NULL;
	if ((vd == NULL) && app_unwound &&
	    ((rc < 0) ||
	     (enter_args.status == RMI_DEV_COMM_ENTER_STATUS_ERROR))) {
		/* An error cannot discard firmware work accepted before the app exit. */
		dev_assign_ide_km_orphan_owner(&pd->ide_km,
						 tr_granule_addr(pd->g_pdev));
	}

	/* A rejected input returned above has no state transition. */
	if (vd == NULL) {
		pdev_comm_complete(pd, rc, app_unwound);
	} else {
		vdev_set_comm_state(rc, app_unwound, &vd->comm_state);
	}

	return comm_rc;
}

/*
 * smc_pdev_communicate
 *
 * pdev_addr	- PA of the PDEV
 * data_addr	- PA of the communication data structure
 * res		- RMI status; RMI_BUSY if another operation owns the DA app
 *
 * After releasing all granule locks and mappings, try to deliver one cached
 * result to another PDEV.
 */
void smc_pdev_communicate(unsigned long pdev_addr,
			  unsigned long dev_comm_data_addr,
			  struct smc_result *res)
{
	struct granule *g_pdev;
	struct pdev *pd;
	struct pdev_stream *stream = NULL;
	unsigned long rmi_rc;
	bool update_stream_op_state = false;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr) || !GRANULE_ALIGNED(dev_comm_data_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* TODO_ALP17: Ensure PdevIsBusy == False */

	/* Lock pdev granule and map it */
	rmi_rc = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_PDEV, &g_pdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	assert(pd->g_pdev == g_pdev);

	/*
	 * Reject before calling dev_communicate() so that the completion
	 * handling below cannot mistake an existing communication error for the
	 * result of this call and change the PDEV state.
	 */
	if ((pd->dev_comm_state == DEV_COMM_IDLE) ||
	    (pd->dev_comm_state == DEV_COMM_ERROR)) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	if ((pd->op.curr == PDEV_OP_CONNECT) ||
	    (pd->op.curr == PDEV_OP_DISCONNECT) ||
	    (pd->op.curr == PDEV_OP_STREAM_COMPLETE) ||
	    (pd->op.curr == PDEV_OP_KEY_PURGE) ||
	    (pd->op.curr == PDEV_OP_KEY_REFRESH)) {
		stream = pdev_stream_granules_lock_map(pd->g_stream_aux, pd->op.op_stream_type);
		assert(stream != NULL);
		pd->op.stream_op_state = stream->op_state;
		update_stream_op_state = true;
	}

	rmi_rc = dev_communicate(pd, NULL, NULL, dev_comm_data_addr);

	if (update_stream_op_state) {
		stream->op_state = pd->op.stream_op_state;
		pdev_stream_granules_unmap_unlock(pd->g_stream_aux, stream, pd->op.op_stream_type);
	}

out:
	buffer_unmap(pd);
	granule_unlock(g_pdev);
	dev_assign_ide_km_drain(pdev_addr);

	res->x[0] = rmi_rc;
}

/*
 * smc_pdev_get_state
 *
 * Get state of a PDEV.
 *
 * pdev_addr	- PA of the PDEV
 * res		- SMC result
 */
void smc_pdev_get_state(unsigned long pdev_addr, struct smc_result *res)
{
	struct granule *g_pdev;
	struct pdev *pd;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr)) {
		goto out_err_input;
	}

	/* Lock pdev granule and map it */
	ret = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				   GRANULE_STATE_PDEV, &g_pdev);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	if (pd == NULL) {
		granule_unlock(g_pdev);
		goto out_err_input;
	}

	assert(pd->g_pdev == g_pdev);
	assert(pd->rmi_state <= RMI_PDEV_STATE_ERROR);
	res->x[0] = RMI_SUCCESS;
	res->x[1] = pd->rmi_state;

	buffer_unmap(pd);
	granule_unlock(g_pdev);

	return;

out_err_input:
	res->x[0] = RMI_ERROR_INPUT;
}

static unsigned long algo_from_key_len(unsigned long key_len)
{
	switch (key_len) {
	case RMI_ALGORITHM_ECDSA_P256_LEN:
		return RMI_SIGNATURE_ALGORITHM_ECDSA_P256;
	case RMI_ALGORITHM_ECDSA_P384_LEN:
		return RMI_SIGNATURE_ALGORITHM_ECDSA_P384;
	default:
		assert(key_len == RMI_ALGORITHM_RSASSA_3072_LEN);
		return RMI_SIGNATURE_ALGORITHM_RSASSA_3072;
	}
}

static bool public_key_len_valid(unsigned long key_len)
{
	return (key_len == RMI_ALGORITHM_ECDSA_P256_LEN) ||
	       (key_len == RMI_ALGORITHM_ECDSA_P384_LEN) ||
	       (key_len == RMI_ALGORITHM_RSASSA_3072_LEN);
}

/*
 * Copy a public key data range from Non-secure memory.
 *
 * The source range may start at any byte offset and span multiple granules.
 * Copy each source granule portion using the address-based Non-secure access
 * helper, which validates the PAS through the trapped access.
 *
 * Arguments:
 *   - src_addr:    Source PA of the data to copy.
 *   - size:        Number of bytes to copy.
 *   - dst:         Destination buffer in RMM memory.
 *
 * Returns:
 *   - true if the complete range was copied successfully.
 *   - false if any source granule is invalid, is not in the NS state, or
 *     cannot be accessed.
 */
static bool ns_pubkey_buffer_read(unsigned long src_addr, size_t size,
				  void *dst)
{
	unsigned char *dst_bytes = dst;
	unsigned long addr = src_addr;
	size_t remaining = size;
	size_t dst_offset = 0U;
	unsigned long ns_granule_addr;
	unsigned int offset;
	size_t copy_size;

	assert(dst != NULL);

	while (remaining != 0UL) {
		ns_granule_addr = addr & GRANULE_MASK;
		offset = (unsigned int)(addr & (GRANULE_SIZE - 1UL));

		/* Limit the requested data to the current granule. */
		copy_size = MIN(remaining, (size_t)GRANULE_SIZE - (size_t)offset);

		if (!ns_buffer_read_unaligned_addr(SLOT_NS, ns_granule_addr,
						   offset, copy_size,
						   &dst_bytes[dst_offset])) {
			return false;
		}

		addr += copy_size;
		dst_offset += copy_size;
		remaining -= copy_size;
	}

	return true;
}

/*
 * Provide public key associated with a PDEV.
 *
 * pdev_addr		- PA of the PDEV
 * pubkey_params_addr	- PA of the pubkey parameters
 */
void smc_pdev_set_pubkey(unsigned long pdev_addr,
			 unsigned long pubkey_params_addr,
			 struct smc_result *res)
{
	struct granule *g_pdev;
	bool ns_access_ok;
	struct pdev *pd;
	struct rmi_public_key_params rmi_pubkey_params;
	struct public_key_params pubkey_params = { 0 };
	unsigned long smc_rc;
	int rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr) || !GRANULE_ALIGNED(pubkey_params_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Map and copy public key parameter. */
	ns_access_ok = ns_buffer_read_addr(SLOT_NS, pubkey_params_addr, 0U,
				      sizeof(struct rmi_public_key_params),
				      &rmi_pubkey_params);
	if (!ns_access_ok) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Check key_len with supported algorithm values.
	 */
	if (!public_key_len_valid(rmi_pubkey_params.key_len)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Check metadata_len with max value.
	 */
	if (rmi_pubkey_params.metadata_len > PUBKEY_PARAM_METADATA_LEN_MAX) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	pubkey_params.key_len = rmi_pubkey_params.key_len;
	pubkey_params.metadata_len = rmi_pubkey_params.metadata_len;
	pubkey_params.algo =
		(unsigned char)algo_from_key_len(rmi_pubkey_params.key_len);

	/* Copy public key data from NS memory */
	if (!ns_pubkey_buffer_read(
				rmi_pubkey_params.key_addr,
				rmi_pubkey_params.key_len,
				pubkey_params.key)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Copy public key metadata from NS memory */
	if (rmi_pubkey_params.metadata_len != 0UL) {
		if (!ns_pubkey_buffer_read(
					rmi_pubkey_params.metadata_addr,
					rmi_pubkey_params.metadata_len,
					pubkey_params.metadata)) {
			res->x[0] = RMI_ERROR_INPUT;
			return;
		}
	}

	/* Lock pdev granule and map it */
	smc_rc = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_PDEV, &g_pdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	if (pd == NULL) {
		granule_unlock(g_pdev);
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	assert(pd->g_pdev == g_pdev);

	if (pd->rmi_state != RMI_PDEV_STATE_NEEDS_KEY) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_pdev_buf_unmap;
	}

	pd->pubkey_digest.len = 0U;
	rc = dev_assign_set_public_key(&pd->da_app_data, &pubkey_params,
				       &pd->pubkey_digest);
	if (rc == DEV_ASSIGN_STATUS_SUCCESS) {
		pdev_comm_begin_key(pd);
		smc_rc = RMI_SUCCESS;
	} else {
		smc_rc = RMI_ERROR_DEVICE;
	}

out_pdev_buf_unmap:
	buffer_unmap(pd);

	granule_unlock(g_pdev);

	res->x[0] = smc_rc;
}

/*
 * Stop the PDEV. This sets the PDEV state to STOPPING, and a PDEV communicate
 * call can do device specific cleanup like terminating a secure session.
 *
 * pdev_addr	- PA of the PDEV
 */
void smc_pdev_stop(unsigned long pdev_addr, struct smc_result *res)
{
	struct granule *g_pdev;
	unsigned long smc_rc;
	struct pdev *pd;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Lock pdev granule and map it */
	smc_rc = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_PDEV, &g_pdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	if (pd == NULL) {
		granule_unlock(g_pdev);
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if ((pd->rmi_state != RMI_PDEV_STATE_NEEDS_KEY) &&
	    (pd->rmi_state != RMI_PDEV_STATE_READY) &&
	    (pd->rmi_state != RMI_PDEV_STATE_ERROR)) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_pdev_buf_unmap;
	}

	if ((pd->dev_comm_state != DEV_COMM_IDLE) ||
	    (pd->associated_stream_count > 0U) ||
	    (pd->num_vdevs != 0U)) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_pdev_buf_unmap;
	}

	pdev_comm_begin(pd, PDEV_OP_STOP);
	smc_rc = RMI_SUCCESS;

out_pdev_buf_unmap:
	buffer_unmap(pd);

	granule_unlock(g_pdev);

	res->x[0] = smc_rc;
}

/*
 * Abort PDEV communication and make it idle after its app exits. A yielded
 * operation owned by a child VDEV is left running.
 * Successful abort detaches pending IDE work or discards its saved result.
 * Derive the IDE owner PA from the locked PDEV after app ownership is cleared.
 *
 * pdev_addr	- PA of the PDEV
 * res		- RMI status; RMI_ERROR_DEVICE if the app remains yielded
 */
void smc_pdev_abort(unsigned long pdev_addr, struct smc_result *res)
{
	int rc;
	struct granule *g_pdev;
	unsigned long smc_rc;
	struct pdev *pd;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Lock pdev granule and map it */
	smc_rc = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_PDEV, &g_pdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	if (pd == NULL) {
		granule_unlock(g_pdev);
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (pd->dev_comm_state == DEV_COMM_IDLE) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_pdev_buf_unmap;
	}

	/*
	 * Abort the owning DA application before orphaning its IDE-KM
	 * operations. If the abort fails, preserve the pending operations
	 * so that the application can be resumed or the abort retried.
	 */
	rc = dev_abort_app_if_owner(pd, g_pdev);
	if (rc != DEV_ASSIGN_STATUS_SUCCESS) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_pdev_buf_unmap;
	}

	/*
	 * Detach pending IDE-KM operations from the aborted PDEV while
	 * keeping them tracked for subsequent polling and EL3 cleanup.
	 */
	dev_assign_ide_km_orphan_owner(&pd->ide_km,
					 tr_granule_addr(pd->g_pdev));

	pdev_comm_abort(pd);

	smc_rc = RMI_SUCCESS;

out_pdev_buf_unmap:
	buffer_unmap(pd);

	granule_unlock(g_pdev);

	res->x[0] = smc_rc;
}

/*
 * Destroy a PDEV. Host can reclaim PDEV resources when the PDEV state is STOPPED
 * using RMI PDEV_DESTROY.
 *
 * pdev_addr	- PA of the PDEV
 */
void smc_pdev_destroy(unsigned long pdev_addr, struct smc_result *res)
{
	int rc __unused;
	struct granule *g_pdev;
	struct pdev *pd;
	struct granule *g_aux[MAX_PDEV_PARAM_AUX_GRANULES];
	unsigned long ret;
	size_t num_vdev_range_aux_granules;
	size_t app_aux_start_idx;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Lock pdev granule and map it */
	ret = tr_find_lock_granule(pdev_addr, GRANULE_SIZE,
				   GRANULE_STATE_PDEV, &g_pdev);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	if ((pd->rmi_state != RMI_PDEV_STATE_STOPPED) || (pd->num_vdevs != 0U)) {
		buffer_unmap(pd);
		granule_unlock(g_pdev);
		res->x[0] = RMI_ERROR_DEVICE;
		return;
	}

	/* No SRO is needed in case of rootport */
	if ((PDEV_CATEGORY(pd) == RMI_PDEV_ROOTPORT)) {
		buffer_unmap(pd);
		/* Move the PDEV granule from PDEV to delegated state */
		granule_unlock_transition_to_delegated(g_pdev);
		res->x[0] = RMI_SUCCESS;
		return;
	}

	ret = sro_aux_begin(g_pdev, &pd->sro, SMC_RMI_PDEV_DESTROY);
	if (ret != RMI_SUCCESS) {
		buffer_unmap(pd);
		granule_unlock(g_pdev);
		res->x[0] = ret;
		return;
	}

	/* Deinit the DSM context state */
	rc = (int)app_run(&pd->da_app_data, DEVICE_ASSIGN_APP_FUNC_ID_DEINIT,
				0, 0, 0, 0);
	assert(rc == DEV_ASSIGN_STATUS_SUCCESS);

	/* Clean up the device assignment app instance */
	(void)dev_assign_app_delete(&pd->da_app_data);

	/* Memory to reclaim */
	num_vdev_range_aux_granules = PDEV_VDEV_RANGE_AUX_COUNT_FROM_SLOT_COUNT(pd->max_num_vdevs);
	app_aux_start_idx = PDEV_VDEV_RANGES_AUX_GRANULE_IDX +
		num_vdev_range_aux_granules;

	g_aux[PDEV_STREAM_AUX_GRANULE_IDX] = pd->g_stream_aux;
	for (unsigned int i = 0U; i < num_vdev_range_aux_granules; i++) {
		g_aux[PDEV_VDEV_RANGES_AUX_GRANULE_IDX + i] = pd->g_vdevs_ranges_aux[i];
	}
	for (unsigned int i = 0U; i < pd->num_app_aux; i++) {
		g_aux[app_aux_start_idx + i] = pd->g_app_aux[i];
	}
	sro_aux_init_destroy(&pd->sro, g_aux,
			     (unsigned int)app_aux_start_idx + pd->num_app_aux, res);

	buffer_unmap(pd);

	granule_unlock_transition(g_pdev, GRANULE_STATE_PARTIAL_SRO);

	res->x[1] = sro_aux_yield();
}

/*
 * Initiate key refresh of a PDEV stream.
 *
 * pdev1_addr		- PA of the first PDEV object
 * pdev2_addr		- PA of the second PDEV object
 * stream_handle	- Stream handle
 */
void smc_pdev_stream_key_refresh(unsigned long pdev1_addr,
				 unsigned long pdev2_addr,
				 unsigned long stream_handle,
				 struct smc_result *res)
{
	struct granule *g_pdev1;
	struct granule *g_pdev2;
	struct pdev_stream *stream;
	struct pdev *pd1;
	struct pdev *pd2;
	unsigned long rmi_rc;
	unsigned char stream_type = RMI_PDEV_STREAM_TYPE_COUNT;
	unsigned long handle_pdev1_addr;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev1_addr) ||
	    !GRANULE_ALIGNED(pdev2_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rmi_rc = tr_find_lock_two_fine_granules(pdev1_addr,
				GRANULE_STATE_PDEV,
				&g_pdev1,
				pdev2_addr,
				GRANULE_STATE_PDEV,
				&g_pdev2);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	pd1 = buffer_granule_map(g_pdev1, SLOT_PDEV);
	if (pd1 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_pdevs;
	}

	if ((!unpack_stream_handle(stream_handle, &handle_pdev1_addr, &stream_type)) ||
	    (handle_pdev1_addr != pdev1_addr)) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pdev1;
	}

	stream = pdev_stream_granules_lock_map(pd1->g_stream_aux, stream_type);
	assert(stream != NULL);

	if (!stream->taken) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pd1_aux;
	}

	if (stream->pd2_addr != pdev2_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pd1_aux;
	}

	pd2 = buffer_granule_map(g_pdev2, SLOT_PDEV2);
	if (pd2 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pd1_aux;
	}

	if ((pd1->rmi_state != RMI_PDEV_STATE_READY) ||
	    (pd1->op.curr != PDEV_OP_NONE) ||
	    (pd1->dev_comm_state != DEV_COMM_IDLE) ||
	    (pd2->rmi_state != RMI_PDEV_STATE_READY) ||
	    (pd2->op.curr != PDEV_OP_NONE) ||
	    (pd2->dev_comm_state != DEV_COMM_IDLE)) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pdev2;
	}

	if ((stream_type == RMI_PDEV_STREAM_NCOH_SYS) ||
	    (stream_type == RMI_PDEV_STREAM_COH_SYS) ||
	    (stream->state != PDEV_STREAM_CONNECTED)) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto unmap_pdev2;
	}

	stream->state = PDEV_STREAM_KEY_REFRESHING;
	stream->op_state = STREAM_OP_STATE_START;
	pdev_comm_begin(pd1, PDEV_OP_KEY_REFRESH);
	pd1->op.op_stream_type = stream_type;
	pdev_comm_begin(pd2, PDEV_OP_KEY_REFRESH);
	pd2->g_stream_aux = pd1->g_stream_aux;
	pd2->op.op_stream_type = stream_type;

	rmi_rc = RMI_SUCCESS;

unmap_pdev2:
	buffer_unmap(pd2);
unmap_pd1_aux:
	pdev_stream_granules_unmap_unlock(pd1->g_stream_aux, stream, stream_type);
unmap_pdev1:
	buffer_unmap(pd1);

unlock_pdevs:
	granule_unlock(g_pdev1);
	granule_unlock(g_pdev2);

	res->x[0] = rmi_rc;
}

static unsigned long validate_pdev_stream_params(struct rmi_pdev_stream_params *stream_params)
{
	if (stream_params->num_addr_range > RMI_PDEV_STREAM_ADDR_RANGE_CNT) {
		return RMI_ERROR_INPUT;
	}

	if (stream_params->stream_type != RMI_PDEV_STREAM_NCOH) {
		return RMI_ERROR_NOT_SUPPORTED;
	}

	/* TODO: Check:
	 *
	 * - The IDE stream identifier is valid
	 * - The base and top of every address range is aligned to the size of a Granule
	 * - Every address range falls within a memory range permitted by the system
	 * - None of the address ranges overlaps another address range for this PDEV stream
	 * - None of the address ranges overlaps an address range of any other PDEV stream
	 * - A stream between the specified PDEV(s) is supported by the implementation
	 */

	return RMI_SUCCESS;
}

/*
 * Initiate connection of a PDEV stream.
 * Reject an endpoint with an owned app operation before updating its stream data.
 *
 * stream_params_addr	- PA of PDEV stream parameters
 *
 * ret1			- PDEV stream handle
 */
void smc_pdev_stream_connect(unsigned long stream_params_addr, struct smc_result *res)
{
	struct granule *g_pdev1;
	struct granule *g_pdev2;
	struct rmi_pdev_stream_params stream_params;
	struct pdev *pd1;
	struct pdev *pd2;
	struct pdev_stream *stream;
	bool ns_access_ok;
	unsigned long params_res;
	__unused int rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(stream_params_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Map and copy Stream parameters. */
	ns_access_ok = ns_buffer_read_addr(SLOT_NS, stream_params_addr, 0U,
				      sizeof(struct rmi_pdev_stream_params),
				      &stream_params);
	if (!ns_access_ok) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* coverity[uninit_use_in_call:SUPPRESS] */
	params_res = validate_pdev_stream_params(&stream_params);
	if (params_res != RMI_SUCCESS) {
		res->x[0] = params_res;
		return;
	}

	/* coverity[uninit_use:SUPPRESS] */
	if (!GRANULE_ALIGNED(stream_params.pdev_1) ||
	    !GRANULE_ALIGNED(stream_params.pdev_2)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	params_res = tr_find_lock_two_fine_granules(stream_params.pdev_1,
				GRANULE_STATE_PDEV,
				&g_pdev1,
				stream_params.pdev_2,
				GRANULE_STATE_PDEV,
				&g_pdev2);
	if (params_res != RMI_SUCCESS) {
		res->x[0] = params_res;
		return;
	}

	pd1 = buffer_granule_map(g_pdev1, SLOT_PDEV);
	if (pd1 == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		goto unlock_pdevs;
	}

	pd2 = buffer_granule_map(g_pdev2, SLOT_PDEV2);
	if (pd2 == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		goto unmap_pdev1;
	}

	if ((((PDEV_CATEGORY(pd1) != RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP))) ||
	    (pd1->da_app_owner != NULL) ||
	    (pd1->rmi_state != RMI_PDEV_STATE_READY) ||
	    (pd1->op.curr != PDEV_OP_NONE) ||
	    (pd1->dev_comm_state != DEV_COMM_IDLE) ||
	    (PDEV_CATEGORY(pd2) != RMI_PDEV_ROOTPORT) ||
	    (pd2->rmi_state != RMI_PDEV_STATE_READY) ||
	    (pd2->op.curr != PDEV_OP_NONE) ||
	    (pd2->dev_comm_state != DEV_COMM_IDLE)) {
		res->x[0] = RMI_ERROR_INPUT;
		goto unmap_pdev2;
	}

	stream = pdev_stream_granules_lock_map(pd1->g_stream_aux, stream_params.stream_type);
	assert(stream != NULL);

	if (stream->taken) {
		res->x[0] = RMI_ERROR_INPUT;
		goto unmap_pd1_aux;
	}

	pdev_comm_begin(pd1, PDEV_OP_CONNECT);
	pd1->op.op_stream_type = stream_params.stream_type;
	pd1->associated_stream_count += 1U;
	pdev_comm_begin(pd2, PDEV_OP_CONNECT);
	pd2->op.op_stream_type = stream_params.stream_type;
	pd2->associated_stream_count += 1U;
	pd2->g_stream_aux = pd1->g_stream_aux;

	rc = (int)app_run(&pd1->da_app_data, DEVICE_ASSIGN_APP_FUNC_SET_PDEV_STREAM_DATA,
		      stream_params.ide_sid, pd2->dev.bdf, 0, 0);
	assert(rc == DEV_ASSIGN_STATUS_SUCCESS);

	/* Set stream properties */
	stream->state = PDEV_STREAM_CONNECTING;
	stream->ide_sid = stream_params.ide_sid;
	stream->num_addr_range = stream_params.num_addr_range;
	stream->pd1_addr = stream_params.pdev_1;
	stream->pd2_addr = stream_params.pdev_2;
	stream->refresh_count = 0U;
	stream->purge_count = 0U;
	stream->op_state = STREAM_OP_STATE_START;
	(void)memcpy(stream->addr_range,
		     stream_params.addr_range,
		     stream->num_addr_range * sizeof(struct rmi_address_range));
	stream->taken = true;

	res->x[0] = RMI_SUCCESS;
	res->x[1] = pack_stream_handle(stream_params.pdev_1, stream_params.stream_type);
unmap_pd1_aux:
	pdev_stream_granules_unmap_unlock(pd1->g_stream_aux, stream, stream_params.stream_type);
unmap_pdev2:
	buffer_unmap(pd2);
unmap_pdev1:
	buffer_unmap(pd1);

unlock_pdevs:
	granule_unlock(g_pdev1);
	granule_unlock(g_pdev2);
}

/*
 * Initiate disconnection of a PDEV stream.
 *
 * pdev1_addr		- PA of the first PDEV object
 * pdev2_addr		- PA of the second PDEV object
 * stream_handle	- Stream handle
 */
void smc_pdev_stream_disconnect(unsigned long pdev1_addr,
				unsigned long pdev2_addr,
				unsigned long stream_handle,
				struct smc_result *res)
{
	struct granule *g_pdev1;
	struct granule *g_pdev2;
	struct pdev_stream *stream;
	struct pdev *pd1;
	struct pdev *pd2;
	unsigned long rmi_rc;
	unsigned char stream_type = RMI_PDEV_STREAM_TYPE_COUNT;
	unsigned long handle_pdev1_addr;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev1_addr) ||
	    !GRANULE_ALIGNED(pdev2_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if ((!unpack_stream_handle(stream_handle, &handle_pdev1_addr, &stream_type)) ||
	    (handle_pdev1_addr != pdev1_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rmi_rc = tr_find_lock_two_fine_granules(pdev1_addr,
				GRANULE_STATE_PDEV,
				&g_pdev1,
				pdev2_addr,
				GRANULE_STATE_PDEV,
				&g_pdev2);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	pd1 = buffer_granule_map(g_pdev1, SLOT_PDEV);
	if (pd1 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_pdevs;
	}

	stream = pdev_stream_granules_lock_map(pd1->g_stream_aux, stream_type);
	assert(stream != NULL);

	if (!stream->taken) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	if (stream->state != PDEV_STREAM_CONNECTED) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto unlock_stream;
	}

	if (stream->pd2_addr != pdev2_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	pd2 = buffer_granule_map(g_pdev2, SLOT_PDEV2);
	if (pd2 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	if (((pd1->rmi_state != RMI_PDEV_STATE_READY) &&
	     (pd1->rmi_state != RMI_PDEV_STATE_ERROR)) ||
	    (pd1->dev_comm_state != DEV_COMM_IDLE) ||
	    ((pd2->rmi_state != RMI_PDEV_STATE_READY) &&
	     (pd2->rmi_state != RMI_PDEV_STATE_ERROR)) ||
	    (pd2->dev_comm_state != DEV_COMM_IDLE)) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unmap_pdev2;
	}

	stream->state = PDEV_STREAM_DISCONNECTING;
	stream->op_state = STREAM_OP_STATE_START;
	pdev_comm_begin(pd1, PDEV_OP_DISCONNECT);
	pd1->op.op_stream_type = stream_type;
	pdev_comm_begin(pd2, PDEV_OP_DISCONNECT);
	pd2->op.op_stream_type = stream_type;
	pd2->g_stream_aux = pd1->g_stream_aux;

	rmi_rc = RMI_SUCCESS;

unmap_pdev2:
	buffer_unmap(pd2);
unlock_stream:
	pdev_stream_granules_unmap_unlock(pd1->g_stream_aux, stream, stream_type);
	buffer_unmap(pd1);

unlock_pdevs:
	granule_unlock(g_pdev1);
	granule_unlock(g_pdev2);

	res->x[0] = rmi_rc;
}

/* Release the PDEV stream and its PA range quarantine with both PDEVs locked. */
static void release_stream(struct pdev_stream *stream,
			   struct pdev *pd1,
			   struct pdev *pd2,
			   unsigned char stream_type)
{
	pdev_release_vdev_ranges(pd1, stream_type);
	stream->state = PDEV_STREAM_DISCONNECTED;
	stream->taken = false;
	pd1->associated_stream_count -= 1U;
	pd2->associated_stream_count -= 1U;
}

/*
 * Complete an operation on a PDEV stream.
 *
 * pdev1_addr		- PA of the first PDEV object
 * pdev2_addr		- PA of the second PDEV object
 * stream_handle	- Stream handle
 *
 * Lock both PDEV granules before their stream auxiliary granule. Complete
 * the stream transition once both PDEVs have completed or aborted their
 * operations. Report the RMI result in res->x[0] with all mappings and locks
 * released.
 */
void smc_pdev_stream_complete(unsigned long pdev1_addr,
			      unsigned long pdev2_addr,
			      unsigned long stream_handle,
			      struct smc_result *res)
{
	struct granule *g_pdev1;
	struct granule *g_pdev2;
	struct pdev_stream *stream;
	struct pdev *pd1;
	struct pdev *pd2;
	unsigned long rmi_rc;
	unsigned long pdev1_addr_handle = 0UL;
	unsigned char stream_type = RMI_PDEV_STREAM_TYPE_COUNT;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(pdev1_addr) ||
	    !GRANULE_ALIGNED(pdev2_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if ((!unpack_stream_handle(stream_handle, &pdev1_addr_handle, &stream_type)) ||
	    (pdev1_addr_handle != pdev1_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rmi_rc = tr_find_lock_two_fine_granules(pdev1_addr,
				GRANULE_STATE_PDEV,
				&g_pdev1,
				pdev2_addr,
				GRANULE_STATE_PDEV,
				&g_pdev2);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;

	}

	pd1 = buffer_granule_map(g_pdev1, SLOT_PDEV);
	if (pd1 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_pdevs;
	}

	stream = pdev_stream_granules_lock_map(pd1->g_stream_aux, stream_type);
	assert(stream != NULL);

	if (!stream->taken) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	if (stream->pd2_addr != pdev2_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	pd2 = buffer_granule_map(g_pdev2, SLOT_PDEV2);
	if (pd2 == NULL) {
		rmi_rc = RMI_ERROR_INPUT;
		goto unlock_stream;
	}

	if (pd1->rmi_state != RMI_PDEV_STATE_ERROR) {
		if ((pd1->rmi_state != RMI_PDEV_STATE_READY) ||
		    (pd1->dev_comm_state != DEV_COMM_IDLE)) {
			rmi_rc = RMI_ERROR_INPUT;
			goto unmap_pdev2;
		}
	}

	if (pd2->rmi_state != RMI_PDEV_STATE_ERROR) {
		if ((pd2->rmi_state != RMI_PDEV_STATE_READY) ||
		    (pd2->dev_comm_state != DEV_COMM_IDLE)) {
			rmi_rc = RMI_ERROR_INPUT;
			goto unmap_pdev2;
		}
	}

	if (((pd1->op.curr != PDEV_OP_STREAM_COMPLETE) &&
	     (pd1->op.curr != PDEV_OP_STREAM_ABORTED)) ||
	    ((pd2->op.curr != PDEV_OP_STREAM_COMPLETE) &&
	     (pd2->op.curr != PDEV_OP_STREAM_ABORTED))) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto unmap_pdev2;
	}

	switch (stream->state) {
	case PDEV_STREAM_CONNECTING:
		if ((pd1->rmi_state == RMI_PDEV_STATE_READY) &&
		(pd1->op.curr == PDEV_OP_STREAM_COMPLETE) &&
		(pd2->rmi_state == RMI_PDEV_STATE_READY) &&
		(pd2->op.curr == PDEV_OP_STREAM_COMPLETE)) {
			stream->state = PDEV_STREAM_CONNECTED;
		} else {
			release_stream(stream, pd1, pd2, stream_type);
		}
		break;
	case PDEV_STREAM_KEY_PURGING:
		stream->state = PDEV_STREAM_CONNECTED;
		if ((pd1->rmi_state != RMI_PDEV_STATE_ERROR) &&
		    (pd1->op.curr == PDEV_OP_STREAM_COMPLETE) &&
		    (pd2->rmi_state != RMI_PDEV_STATE_ERROR) &&
		    (pd2->op.curr == PDEV_OP_STREAM_COMPLETE)) {
			stream->purge_count += 1U;
		}
		break;
	case PDEV_STREAM_KEY_REFRESHING:
		stream->state = PDEV_STREAM_CONNECTED;
		if ((pd1->rmi_state != RMI_PDEV_STATE_ERROR) &&
		    (pd1->op.curr == PDEV_OP_STREAM_COMPLETE) &&
		    (pd2->rmi_state != RMI_PDEV_STATE_ERROR) &&
		    (pd2->op.curr == PDEV_OP_STREAM_COMPLETE)) {
			stream->refresh_count += 1U;
		}
		break;
	case PDEV_STREAM_DISCONNECTING:
		if (((pd1->rmi_state == RMI_PDEV_STATE_ERROR) ||
		    ((pd2->rmi_state == RMI_PDEV_STATE_ERROR)))) {
			release_stream(stream, pd1, pd2, stream_type);
		} else {
			if ((pd1->op.curr == PDEV_OP_STREAM_ABORTED) &&
			    (pd2->op.curr == PDEV_OP_STREAM_ABORTED)) {
				stream->state = PDEV_STREAM_CONNECTED;
			} else {
				assert(pd1->op.curr == PDEV_OP_STREAM_COMPLETE);
				assert(pd2->op.curr == PDEV_OP_STREAM_COMPLETE);
				release_stream(stream, pd1, pd2, stream_type);
			}
		}
		break;
	default:
		rmi_rc = RMI_ERROR_DEVICE;
		goto unmap_pdev2;
	}

	stream->op_state = STREAM_OP_STATE_NONE;
	pdev_comm_stream_complete(pd1);
	pdev_comm_stream_complete(pd2);
	pd2->g_stream_aux = NULL;

	rmi_rc = RMI_SUCCESS;

unmap_pdev2:
	buffer_unmap(pd2);
unlock_stream:
	pdev_stream_granules_unmap_unlock(pd1->g_stream_aux, stream, stream_type);
	buffer_unmap(pd1);

unlock_pdevs:
	granule_unlock(g_pdev1);
	granule_unlock(g_pdev2);

	res->x[0] = rmi_rc;
}

/*
 * Initiate purge of inactive keys from a PDEV stream.
 *
 * pdev1_addr		- PA of the first PDEV object
 * pdev2_addr		- PA of the second PDEV object
 * stream_handle	- Stream handle
 */
void smc_pdev_stream_key_purge(unsigned long pdev1_addr,
			       unsigned long pdev2_addr,
			       unsigned long stream_handle,
			       struct smc_result *res)
{
	(void)pdev1_addr;
	(void)pdev2_addr;
	(void)stream_handle;
	res->x[0] = RMI_ERROR_NOT_SUPPORTED;
}

/* Translate a valid internal stream state to its RMI ABI encoding. */
static unsigned long pdev_stream_state_to_rmi(unsigned long state)
{
	switch (state) {
	case PDEV_STREAM_DISCONNECTED:
		return RMI_PDEV_STREAM_DISCONNECTED;
	case PDEV_STREAM_CONNECTING:
		return RMI_PDEV_STREAM_CONNECTING;
	case PDEV_STREAM_CONNECTED:
		return RMI_PDEV_STREAM_CONNECTED;
	case PDEV_STREAM_DISCONNECTING:
		return RMI_PDEV_STREAM_DISCONNECTING;
	case PDEV_STREAM_KEY_REFRESHING:
		return RMI_PDEV_STREAM_KEY_REFRESHING;
	case PDEV_STREAM_KEY_PURGING:
		return RMI_PDEV_STREAM_KEY_PURGING;
	default:
		assert(false);
		return 0UL;
	}
}

/*
 * Return information about a PDEV stream.
 *
 * pdev1_addr		- PA of the first PDEV object
 * pdev2_addr		- PA of the second PDEV object, when required
 * stream_handle	- Stream handle
 *
 * System streams ignore pdev2_addr. Acquire the required PDEV granules in
 * global lock order before locking their owned stream auxiliary granule.
 * Return the input or tracking error in res->x[0], or RMI_SUCCESS with
 * stream state/type in res->x[1:2] and placeholder zero key-operation counts
 * in res->x[3:4]. No mappings or locks remain held on return.
 */
void smc_pdev_stream_info(unsigned long pdev1_addr,
			  unsigned long pdev2_addr,
			  unsigned long stream_handle,
			  struct smc_result *res)
{
	struct granule *g_pdev1;
	struct granule *g_pdev2 = NULL;
	struct pdev_stream *stream;
	struct pdev *pd1;
	unsigned long pdev1_addr_handle;
	unsigned long rmi_rc;
	unsigned char stream_type = RMI_PDEV_STREAM_TYPE_COUNT;
	bool pdev2_required;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if ((!unpack_stream_handle(stream_handle, &pdev1_addr_handle, &stream_type)) ||
	    (pdev1_addr_handle != pdev1_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* System streams have no second PDEV to validate or lock. */
	pdev2_required = (stream_type != RMI_PDEV_STREAM_NCOH_SYS) &&
			 (stream_type != RMI_PDEV_STREAM_COH_SYS);
	if (pdev2_required) {
		rmi_rc = tr_find_lock_two_fine_granules(pdev1_addr, GRANULE_STATE_PDEV,
						      &g_pdev1, pdev2_addr,
						      GRANULE_STATE_PDEV, &g_pdev2);
	} else {
		rmi_rc = tr_find_lock_granule(pdev1_addr, GRANULE_SIZE,
					      GRANULE_STATE_PDEV, &g_pdev1);
	}
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	rmi_rc = RMI_ERROR_INPUT;
	pd1 = buffer_granule_map(g_pdev1, SLOT_PDEV);
	if (pd1 == NULL) {
		goto out_unlock;
	}

	stream = pdev_stream_granules_lock_map(pd1->g_stream_aux, stream_type);
	if (stream == NULL) {
		goto out_unmap;
	}

	if (!stream->taken ||
	    (stream->pd1_addr != pdev1_addr) ||
	    (pdev2_required && (stream->pd2_addr != pdev2_addr))) {
		goto out_stream;
	}

	rmi_rc = RMI_SUCCESS;
	res->x[1] = pdev_stream_state_to_rmi(stream->state);
	res->x[2] = stream_type;
	/* TODO: Track and return the successful key refresh and purge counts. */
	res->x[3] = 0UL;
	res->x[4] = 0UL;

out_stream:
	pdev_stream_granules_unmap_unlock(pd1->g_stream_aux, stream, stream_type);
out_unmap:
	buffer_unmap(pd1);
out_unlock:
	granule_unlock(g_pdev1);
	if (g_pdev2 != NULL) {
		granule_unlock(g_pdev2);
	}
	res->x[0] = rmi_rc;
}
