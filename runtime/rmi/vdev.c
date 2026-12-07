/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch.h>
#include <arch_features.h>
#include <buffer.h>
#include <debug.h>
#include <dev.h>
#include <dev_assign_app.h>
#include <dev_granule.h>
#include <errno.h>
#include <feature.h>
#include <granule.h>
#include <realm.h>
#include <sizes.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc-rsi.h>
#include <smmuv3.h>
#include <string.h>
#include <utils_def.h>
#include <vdev_test.h>

int vdev_find_lock_map(struct granule *g_rd, struct rd *rd,
		       unsigned long vdev_id, struct granule **g_vdev,
		       struct vdev **vd)
{
	const struct vdev_map *vdev_map;
	struct granule *g;
	struct rd_aux *rd_aux;
	struct vdev *vdev;
	unsigned long vdev_addr;

	assert((g_rd != NULL) && LOCKED(g_rd));
	assert(granule_get_state(g_rd) == GRANULE_STATE_RD);
	assert((rd != NULL) && (g_vdev != NULL) && (vd != NULL));

	*g_vdev = NULL;
	*vd = NULL;

	/* The caller's RD lock keeps the VDEV ID mapping stable. */
	rd_aux = buffer_rd_aux_granules_map(&rd->aux_granules[0], rd->num_rd_aux);
	assert(rd_aux != NULL);
	vdev_map = sarray_lookup_vdev_map(&rd_aux->vdev_map_hnd, vdev_id);
	if (vdev_map == NULL) {
		buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
		return -ENOENT;
	}
	vdev_addr = (unsigned long)vdev_map->vdev;
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);

	/* The locked RD pins the mapped VDEV and its fine tracking metadata. */
	g = tr_addr_to_granule(vdev_addr);
	granule_lock(g, GRANULE_STATE_VDEV);
	vdev = buffer_granule_map(g, SLOT_VDEV);
	assert(vdev != NULL);

	/* Verify that the resolved VDEV belongs to this Realm and matches the saved ID.
	 * The RD lock and map invariants should already guarantee both properties. */
	if ((vdev->g_rd != g_rd) || (vdev->id != vdev_id)) {
		buffer_unmap(vdev);
		granule_unlock(g);
		return -EINVAL;
	}

	*g_vdev = g;
	*vd = vdev;
	return 0;
}

static bool rmi_addr_ranges_valid(struct rmi_address_range *addr_range,
				  unsigned long addr_range_cnt)
{
	unsigned long last_top = 0U;
	unsigned long i;

	for (i = 0; i < addr_range_cnt; ++i) {

		if ((addr_range[i].base >= addr_range[i].top) ||
		    (addr_range[i].base < last_top)) {
			return false;
		}
		last_top = addr_range[i].top;
	}
	return true;
}

static bool rmi_addr_ranges_overlap(const struct rmi_address_range *range1,
				    unsigned long range1_cnt,
				    const struct rmi_address_range *range2,
				    unsigned long range2_cnt)
{
	unsigned long range1_idx = 0U;
	unsigned long range2_idx = 0U;

	/*
	 * We can assume that the ranges are sorted, because that is already
	 * checked by rmi_addr_ranges_valid which is called early in
	 * smc_vdev_create.
	 */
	while ((range1_idx < range1_cnt) && (range2_idx < range2_cnt)) {
		if ((range1[range1_idx].base < range2[range2_idx].top) &&
		    (range2[range2_idx].base < range1[range1_idx].top)) {
			return true;
		}

		if (range1[range1_idx].top <= range2[range2_idx].base) {
			range1_idx++;
		} else {
			range2_idx++;
		}
	}

	return false;
}

/*
 * Return the number of aux pages allocated to cover this PDEV's VDEV slot
 * capacity.
 */
static size_t pdev_vdev_ranges_allocated_page_count(const struct pdev *pd)
{
	return (size_t)PDEV_VDEV_RANGE_AUX_COUNT_FROM_SLOT_COUNT(pd->max_num_vdevs);
}

static size_t pdev_vdev_ranges_count_on_page(const struct pdev *pd, size_t page_idx)
{
	size_t slot_base;
	size_t slot_count;

	slot_base = page_idx * VDEV_RANGE_SLOTS_PER_GRANULE;
	assert(slot_base < (size_t)pd->max_num_vdevs);

	slot_count = (size_t)pd->max_num_vdevs - slot_base;

	return min(slot_count, (size_t)VDEV_RANGE_SLOTS_PER_GRANULE);
}

static struct pdev_vdev_range_slot *pdev_vdev_ranges_map_page(const struct pdev *pd,
							      size_t page_idx)
{
	assert(page_idx < pdev_vdev_ranges_allocated_page_count(pd));
	assert(page_idx < ARRAY_SIZE(pd->g_vdevs_ranges_aux));
	assert(pd->g_vdevs_ranges_aux[page_idx] != NULL);

	return buffer_granule_map(pd->g_vdevs_ranges_aux[page_idx],
				  SLOT_PDEV_VDEV_RANGE);
}

static struct pdev_vdev_range_slot *pdev_vdev_range_slot_map(const struct pdev *pd,
							     uint32_t slot_idx,
							     struct pdev_vdev_range_slot **slots)
{
	const size_t page_idx = slot_idx / VDEV_RANGE_SLOTS_PER_GRANULE;
	const size_t page_slot_idx = slot_idx % VDEV_RANGE_SLOTS_PER_GRANULE;

	assert(slot_idx < pd->max_num_vdevs);
	assert(slots != NULL);

	*slots = pdev_vdev_ranges_map_page(pd, page_idx);
	assert(*slots != NULL);

	return &(*slots)[page_slot_idx];
}

static bool pdev_vdev_ranges_on_a_page_overlap(const struct pdev *pd,
					       size_t page_idx,
					       const struct rmi_address_range *addr_range,
					       unsigned long addr_range_cnt)
{
	struct pdev_vdev_range_slot *slots;
	const size_t slot_count = pdev_vdev_ranges_count_on_page(pd, page_idx);
	bool overlap = false;

	slots = pdev_vdev_ranges_map_page(pd, page_idx);
	assert(slots != NULL);

	for (size_t i = 0U; i < slot_count; ++i) {
		const struct pdev_vdev_range_slot *slot = &slots[i];

		if (!slot->active) {
			continue;
		}

		if (rmi_addr_ranges_overlap(slot->addr_range, slot->num_addr_range,
					    addr_range, addr_range_cnt)) {
			overlap = true;
			break;
		}
	}

	buffer_unmap(slots);

	return overlap;
}

/*
 * Check whether the address range specified by a VDEV_CREATE overlaps the
 * address range of any existing VDEV of this PDEV.
 * Note that the VDEV state is not considered when checking overlap, which means
 * VDEVs in error state are checked as well. The ranges of a VDEV are only
 * cleared from PDEV in case of VDEV_DESTROY.
 */
static bool pdev_vdev_ranges_overlap(const struct pdev *pd,
				     const struct rmi_address_range *addr_range,
				     unsigned long addr_range_cnt)
{
	const size_t page_count = pdev_vdev_ranges_allocated_page_count(pd);

	assert(page_count <= ARRAY_SIZE(pd->g_vdevs_ranges_aux));
	for (size_t page_idx = 0U; page_idx < page_count; ++page_idx) {
		if (pdev_vdev_ranges_on_a_page_overlap(pd, page_idx,
						       addr_range,
						       addr_range_cnt)) {
			return true;
		}
	}

	return false;
}

static uint32_t pdev_find_free_vdev_slot(const struct pdev *pd)
{
	const size_t page_count = pdev_vdev_ranges_allocated_page_count(pd);

	assert(page_count <= ARRAY_SIZE(pd->g_vdevs_ranges_aux));
	for (size_t page_idx = 0U; page_idx < page_count; ++page_idx) {
		struct pdev_vdev_range_slot *slots;
		const size_t slot_count = pdev_vdev_ranges_count_on_page(pd, page_idx);

		slots = pdev_vdev_ranges_map_page(pd, page_idx);
		assert(slots != NULL);

		for (size_t i = 0U; i < slot_count; ++i) {
			if (!slots[i].active) {
				buffer_unmap(slots);
				return (uint32_t)((page_idx * VDEV_RANGE_SLOTS_PER_GRANULE) + i);
			}
		}

		buffer_unmap(slots);
	}

	return PDEV_VDEV_SLOT_INVALID;
}

static void pdev_set_vdev_ranges(struct pdev *pd, uint32_t slot_idx,
				 const struct rmi_address_range *addr_range,
				 unsigned long addr_range_cnt)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot;

	assert(slot_idx < pd->max_num_vdevs);
	assert(addr_range_cnt <= RMI_VDEV_PARAMS_ADDR_RANGE_MAX);

	slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);
	slot->num_addr_range = addr_range_cnt;
	slot->active = true;
	(void)memcpy(slot->addr_range, addr_range,
		     addr_range_cnt * sizeof(addr_range[0]));
	buffer_unmap(slots);
}

static void pdev_clear_vdev_ranges(struct pdev *pd, uint32_t slot_idx)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot;

	assert(slot_idx < pd->max_num_vdevs);

	slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);
	slot->active = false;
	slot->num_addr_range = 0U;
	(void)memset(slot->addr_range, 0, sizeof(slot->addr_range));
	/* coverity[uninit_use_in_call:SUPPRESS] */
	buffer_unmap(slots);
}

static bool pdev_vdev_range_slot_is_active(const struct pdev *pd, uint32_t slot_idx)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot;
	bool active;

	assert(slot_idx < pd->max_num_vdevs);

	slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);
	active = slot->active;
	/* coverity[uninit_use_in_call:SUPPRESS] */
	buffer_unmap(slots);

	return active;
}

/*
 * Test-only wrappers — declarations are in tests/vdev_test.h.
 */
void vdev_test_pdev_set_vdev_ranges(struct pdev *pd, uint32_t slot_idx,
				    const struct rmi_address_range *addr_range,
				    unsigned long addr_range_cnt)
{
	pdev_set_vdev_ranges(pd, slot_idx, addr_range, addr_range_cnt);
}

void vdev_test_pdev_clear_vdev_ranges(struct pdev *pd, uint32_t slot_idx)
{
	pdev_clear_vdev_ranges(pd, slot_idx);
}

bool vdev_test_pdev_vdev_range_slot_is_active(const struct pdev *pd,
					      uint32_t slot_idx)
{
	return pdev_vdev_range_slot_is_active(pd, slot_idx);
}

uint32_t vdev_test_pdev_find_free_vdev_slot(const struct pdev *pd)
{
	return pdev_find_free_vdev_slot(pd);
}

bool vdev_test_pdev_vdev_ranges_overlap(
	const struct pdev *pd,
	const struct rmi_address_range *addr_range,
	unsigned long addr_range_cnt)
{
	return pdev_vdev_ranges_overlap(pd, addr_range, addr_range_cnt);
}

static unsigned long validate_vdev_params(
	const struct pdev *pd,
	unsigned long vdev_params_addr,
	struct rmi_vdev_params *vdev_params)
{
	/* Map and copy VDEV parameters. */
	if (!ns_buffer_read_addr(SLOT_NS, vdev_params_addr, 0U,
			    sizeof(struct rmi_vdev_params), vdev_params)) {
		return RMI_ERROR_INPUT;
	}

	if ((vdev_params->flags != 0U) ||
	    (vdev_params->num_addr_range > RMI_VDEV_PARAMS_ADDR_RANGE_MAX) ||
	    !rmi_addr_ranges_valid(vdev_params->addr_range, vdev_params->num_addr_range)) {
		return RMI_ERROR_INPUT;
	}

	if ((vdev_params->tdi_id < pd->dev.rid_base) ||
	    (vdev_params->tdi_id >= pd->dev.rid_top)) {
		return RMI_ERROR_INPUT;
	}

	/* TODO: Verify VSMMU related parameters */

	/* TODO: Verify tdi_id is unique for the associated PDEV segment */

	return RMI_SUCCESS;
}

static bool addr_is_within(unsigned long addr,
			   unsigned long base,
			   unsigned long top)
{
	return (addr >= base) && (addr < top);
}

/*
 * Return true if one PDEV stream covers the complete VDEV address range.
 * The stream data must remain stable for this check. Stream ranges retain
 * Host order, so each pass finds the range that extends coverage farthest
 * from the first uncovered address. Each successful pass advances past a
 * range end, requiring at most num_addr_range passes.
 */
static bool vdev_range_within_pdev_stream(const struct rmi_address_range *range,
					  const struct pdev_stream *stream)
{
	unsigned long covered_top = range->base;

	if (covered_top >= range->top) {
		return true;
	}

	for (size_t i = 0U; i < stream->num_addr_range; ++i) {
		unsigned long next_top = covered_top;

		for (size_t j = 0U; j < stream->num_addr_range; ++j) {
			const struct rmi_address_range *stream_range = &stream->addr_range[j];

			if (addr_is_within(covered_top, stream_range->base, stream_range->top) &&
			    (stream_range->top > next_top)) {
				next_top = stream_range->top;
			}
		}

		if (next_top == covered_top) {
			return false;
		}
		if (next_top >= range->top) {
			return true;
		}
		covered_top = next_top;
	}

	return false;
}

static bool vdev_addr_range_in_pdev_streams(
	const struct rmi_address_range *range,
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT])
{
	assert(streams != NULL);

	if ((*streams)[RMI_PDEV_STREAM_NCOH].taken &&
	    vdev_range_within_pdev_stream(range, &(*streams)[RMI_PDEV_STREAM_NCOH])) {
		return true;
	}

	if ((*streams)[RMI_PDEV_STREAM_COH].taken &&
	    vdev_range_within_pdev_stream(range, &(*streams)[RMI_PDEV_STREAM_COH])) {
		return true;
	}

	return false;
}

static bool vdev_addr_ranges_in_pdev_streams(
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT],
	const struct rmi_address_range *addr_range,
	unsigned long num_addr_range)
{
	assert(num_addr_range <= 8U);
	assert(streams != NULL);

	for (size_t i = 0; i < num_addr_range; ++i) {
		if (!vdev_addr_range_in_pdev_streams(&addr_range[i], streams)) {
			return false;
		}
	}
	return true;
}

/*
 * Exercise the VDEV_CREATE coverage rule using test-owned PDEV stream data.
 * Return true when each VDEV range is covered by one taken stream. The caller
 * keeps the stream data stable and passes a valid VDEV range count.
 */
bool vdev_test_addr_ranges_in_pdev_streams(
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT],
	const struct rmi_address_range *addr_range,
	unsigned long num_addr_range)
{
	return vdev_addr_ranges_in_pdev_streams(streams, addr_range, num_addr_range);
}

/*
 * Create a VDEV and return its RMI status in res->x[0].
 * The RD lock protects the map until stream configuration commits creation;
 * remove the temporary map entry if configuration fails.
 *
 * rd_addr		- PA of RD
 * pdev_addr		- PA of the PDEV
 * vdev_addr		- PA of the VDEV
 * vdev_params_addr	- PA of VDEV parameters
 */
void smc_vdev_create(unsigned long rd_addr, unsigned long pdev_addr,
		     unsigned long vdev_addr,
		     unsigned long vdev_params_addr,
		     struct smc_result *res)
{
	struct rmi_vdev_params vdev_params; /* this consumes 4KB of stack */
	struct granule *g_rd;
	struct granule *g_pdev;
	struct granule *g_vdev = NULL;
	struct rd *rd;
	struct rd_aux *rd_aux;
	struct pdev *pd;
	struct vdev *vd;
	struct s2tt_context *plane_0_s2_context;
	struct smmu_stg2_config s2_cfg;
	unsigned int sid, smmu_idx;
	unsigned long rc;
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT];
	struct pdev_stream *stream;
	uint32_t vdev_slot;
	struct vdev_map vdev_map;
	int ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr) || !GRANULE_ALIGNED(vdev_params_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
				      pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
				      vdev_addr, GRANULE_STATE_DELEGATED, &g_vdev);
	if (rc != RMI_SUCCESS) {
		res->x[0] = rc;
		return;
	}

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	if (!rd->da_enabled) {
		rc = RMI_ERROR_REALM;
		goto out_unmap_rd;
	}

	if (rd->max_num_vdevs == rd_vdev_refcount_get(rd)) {
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_rd;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	/* coverity[uninit_use_in_call:SUPPRESS] */
	rc = validate_vdev_params(pd, vdev_params_addr, &vdev_params);
	if (rc != RMI_SUCCESS) {
		goto out_unmap_pd;
	}

	if ((PDEV_CATEGORY(pd) != RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP) &&
	    (PDEV_CATEGORY(pd) != RMI_PDEV_ENDPOINT_ACCEL_ON_CHIP)) {
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_pd;
	}

	if ((pd->rmi_state != RMI_PDEV_STATE_READY) ||
	    (pd->max_num_vdevs == pd->num_vdevs)) {
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_pd;
	}

	if (pdev_vdev_ranges_overlap(pd, vdev_params.addr_range,
				     vdev_params.num_addr_range)) {
		rc = RMI_ERROR_INPUT;
		goto out_unmap_pd;
	}

	vdev_slot = pdev_find_free_vdev_slot(pd);
	if (vdev_slot == PDEV_VDEV_SLOT_INVALID) {
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_pd;
	}

	streams = pdev_streams_granules_lock_map(pd->g_stream_aux);
	assert(streams != NULL);
	stream = &(*streams)[RMI_PDEV_STREAM_NCOH];

	if (!stream->taken ||
	    (stream->state != PDEV_STREAM_CONNECTED)) {
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_stream;
	}

	if (!vdev_addr_ranges_in_pdev_streams(streams, vdev_params.addr_range,
					      vdev_params.num_addr_range)) {
		rc = RMI_ERROR_INPUT;
		goto out_unmap_stream;
	}

	vd = buffer_granule_map_zeroed(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	/* Initialize immutable VDEV fields before inserting into the vdev map */
	vd->g_rd = g_rd;
	vd->g_pdev = g_pdev;
	vd->id = vdev_params.vdev_id;
	vd->tdi_id = vdev_params.tdi_id;

	/* insert vdev to the vdev_map */
	rd_aux = buffer_rd_aux_granules_map(&rd->aux_granules[0], rd->num_rd_aux);
	assert(rd_aux != NULL);
	vdev_map.vdev = vdev_addr;
	ret = sarray_insert_vdev_map(&rd_aux->vdev_map_hnd, vd->id, &vdev_map);
	if (ret != 0) { /* error if vdev_id exists or no-space */
		rc = RMI_ERROR_INPUT;
		goto out_unmap_rd_aux;
	}

	plane_0_s2_context = plane_to_s2_context(rd, PLANE_0_ID);

	s2_cfg.s2ttb = tr_granule_addr(plane_0_s2_context->g_rtt) & MASK(TTBRx_EL2_BADDR);
	s2_cfg.vtcr = realm_vtcr(rd);
	s2_cfg.vmid = plane_0_s2_context->vmid;
	s2_cfg.mecid = plane_0_s2_context->mecid;

	/* If the TDI is already in use, this call would fail */
	if (smmuv3_configure_stream(pd->dev.ecam_addr,
				   (unsigned int)vdev_params.tdi_id,
				   &s2_cfg, &sid, &smmu_idx) != 0) {
		ret = sarray_delete_vdev_map(&rd_aux->vdev_map_hnd, vd->id, NULL);
		assert(ret == 0);
		rc = RMI_ERROR_DEVICE;
		goto out_unmap_rd_aux;
	}

	/* increment the epoch to accommodate the new change to the map */
	inc_rd_obj_map_epoch(rd);

	vd->rmi_state = RMI_VDEV_STATE_NEW;
	vd->dma_state = RMI_VDEV_DMA_DISABLED;
	vd->op = VDEV_OP_INIT;
	vd->comm_state = DEV_COMM_PENDING;
	vd->freshness = (struct vdev_freshness){ 0 };

	vd->sid = sid;
	vd->smmu_idx = smmu_idx;

	vd->num_addr_range = vdev_params.num_addr_range;
	(void)memcpy(vd->addr_range,
		     vdev_params.addr_range,
		     vdev_params.num_addr_range * sizeof(vdev_params.addr_range[0]));
	vd->pdev_slot = vdev_slot;

	/* Update Realm */
	rd_vdev_refcount_inc(rd);

	/* Update PDEV */
	pdev_set_vdev_ranges(pd, vdev_slot, vdev_params.addr_range,
			     vdev_params.num_addr_range);
	pd->num_vdevs++;

out_unmap_rd_aux:
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
	buffer_unmap(vd);
out_unmap_stream:
	pdev_streams_granules_unmap_unlock(pd->g_stream_aux, streams);
out_unmap_pd:
	buffer_unmap(pd);
out_unmap_rd:
	buffer_unmap(rd);

	if (rc == RMI_SUCCESS) {
		assert(g_vdev != NULL);
		granule_unlock_transition(g_vdev, GRANULE_STATE_VDEV);
	} else if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}
	granule_unlock(g_pdev);
	granule_unlock(g_rd);

	res->x[0] = rc;
}

/*
 * Validate a host-supplied parent PA before taking any other object lock.
 * Return its tracking-aware lookup result and retain no granule pointer or
 * lock. Later identity checks use the parents pinned by the locked VDEV.
 */
static unsigned long vdev_check_parent(unsigned long addr, unsigned char state)
{
	struct granule *g;
	unsigned long ret;

	ret = tr_find_lock_granule(addr, GRANULE_SIZE, state, &g);
	if (ret == RMI_SUCCESS) {
		granule_unlock(g);
	}
	return ret;
}

/*
 * smc_vdev_lock
 *
 * Validate parent states under their locks, then release those locks before
 * acquiring the operation locks. The locked VDEV pins the parents used for
 * identity checks. Report the RMI result through @res with all locks released.
 *
 * rd_addr		- PA of RD
 * pdev_addr		- PA of the PDEV
 * vdev_addr		- PA of the VDEV
 */
void smc_vdev_lock(unsigned long rd_addr, unsigned long pdev_addr,
		   unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_vdev;
	struct vdev *vdev;
	unsigned long rmi_rc;
	struct dev_tdisp_params *tdisp_params;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rmi_rc = vdev_check_parent(rd_addr, GRANULE_STATE_RD);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	rmi_rc = vdev_check_parent(pdev_addr, GRANULE_STATE_PDEV);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	rmi_rc = tr_find_lock_granule(vdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_VDEV, &g_vdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	vdev = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vdev != NULL);

	if (tr_granule_addr(vdev->g_rd) != rd_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto out;
	}

	if ((tr_granule_addr(vdev->g_pdev) != pdev_addr) ||
	    (vdev->rmi_state != RMI_VDEV_STATE_UNLOCKED) ||
	    (vdev->comm_state != DEV_COMM_IDLE)) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	/* Set TDISP parameters */
	tdisp_params = &vdev->op_params.tdisp_params;
	(void)memset(tdisp_params, 0, sizeof(struct dev_tdisp_params));
	(void)memset(vdev->start_interface_nonce, 0,
		     sizeof(vdev->start_interface_nonce));

	tdisp_params->tdi_id = (uint32_t)(vdev->tdi_id & 0xffffUL);
	tdisp_params->start_interface_nonce = vdev->start_interface_nonce;

	vdev->op = VDEV_OP_LOCK;
	vdev->comm_state = DEV_COMM_PENDING;
	rmi_rc = RMI_SUCCESS;

out:
	buffer_unmap(vdev);
	granule_unlock(g_vdev);

	res->x[0] = rmi_rc;
}

/*
 * smc_vdev_start
 *
 * Validate parent states under their locks, then release those locks before
 * acquiring the operation locks. The locked VDEV pins the parents used for
 * identity checks. Report the RMI result through @res with all locks released.
 *
 * rd_addr		- PA of RD
 * pdev_addr		- PA of the PDEV
 * vdev_addr		- PA of the VDEV
 */
void smc_vdev_start(unsigned long rd_addr, unsigned long pdev_addr,
		    unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_vdev;
	struct vdev *vdev;
	unsigned long rmi_rc;
	struct dev_tdisp_params *tdisp_params;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	rmi_rc = vdev_check_parent(rd_addr, GRANULE_STATE_RD);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	rmi_rc = vdev_check_parent(pdev_addr, GRANULE_STATE_PDEV);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	rmi_rc = tr_find_lock_granule(vdev_addr, GRANULE_SIZE,
				      GRANULE_STATE_VDEV, &g_vdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	vdev = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vdev != NULL);

	if (tr_granule_addr(vdev->g_rd) != rd_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto out;
	}

	if ((tr_granule_addr(vdev->g_pdev) != pdev_addr) ||
	    (vdev->rmi_state != RMI_VDEV_STATE_LOCKED) ||
	    (vdev->comm_state != DEV_COMM_IDLE)) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	/* Set TDISP parameters */
	tdisp_params = &vdev->op_params.tdisp_params;
	(void)memset(tdisp_params, 0, sizeof(struct dev_tdisp_params));

	tdisp_params->tdi_id = (uint32_t)(vdev->tdi_id & 0xffffUL);
	tdisp_params->start_interface_nonce = vdev->start_interface_nonce;

	vdev->op = VDEV_OP_START;
	vdev->comm_state = DEV_COMM_PENDING;
	rmi_rc = RMI_SUCCESS;

out:
	buffer_unmap(vdev);
	granule_unlock(g_vdev);

	res->x[0] = rmi_rc;
}

static bool vdev_seq_increment(uint64_t *seq)
{
	assert(seq != NULL);

	if (*seq == UINT64_MAX) {
		return false;
	}

	*seq += 1U;

	return true;
}

/*
 * smc_vdev_communicate
 *
 * Lock RD, PDEV and VDEV in type order and retain their locks while running
 * device communication and updating VDEV freshness. Report the RMI result
 * through @res after releasing all locks, including RMI_BUSY when another
 * device operation owns the yielded DA app.
 *
 * rd_addr		- PA of the RD
 * pdev_addr		- PA of the PDEV
 * vdev_addr		- PA of the VDEV
 * dev_comm_data_addr	- PA of the communication data structure
 */
void smc_vdev_communicate(unsigned long rd_addr,
			  unsigned long pdev_addr,
			  unsigned long vdev_addr,
			  unsigned long dev_comm_data_addr,
			  struct smc_result *res)
{
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct granule *g_rd = NULL;
	struct rd *rd = NULL;
	struct pdev *pd = NULL;
	struct vdev *vd = NULL;
	unsigned long rmi_rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr) || !GRANULE_ALIGNED(dev_comm_data_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Lock RD, PDEV and VDEV. */
	rmi_rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
						  pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
						  vdev_addr, GRANULE_STATE_VDEV, &g_vdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	/* Map RD, PDEV and VDEV. */
	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if (tr_granule_addr(vd->g_rd) != rd_addr) {
		rmi_rc = RMI_ERROR_INPUT;
		goto out;
	}

	if (vd->g_pdev != g_pdev) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	/*
	 * Reject before calling dev_communicate() so that the completion
	 * handling below cannot process an existing communication state as the
	 * result of this call.
	 */
	if ((vd->comm_state == DEV_COMM_IDLE) ||
	    (vd->comm_state == DEV_COMM_ERROR)) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	/*
	 * Check that a new freshness value can be allocated before
	 * communicating with the device. Once communication has taken place the
	 * device operation may have completed, so discovering exhaustion
	 * afterwards could leave the device and the VDEV in inconsistent
	 * states.
	 */
	if (((vd->op == VDEV_OP_LOCK) &&
	     (rd->last_vdev_lock_seq == UINT64_MAX)) ||
	    ((vd->op == VDEV_OP_GET_MEAS) &&
	     (vd->freshness.meas_seq == UINT64_MAX)) ||
	    ((vd->op == VDEV_OP_GET_REPORT) &&
	     (vd->freshness.report_seq == UINT64_MAX))) {
		rmi_rc = RMI_ERROR_DEVICE;
		goto out;
	}

	/* TODO_ALP17: if PdevIsBusy(pdev) then ResultEqual(result, RMI_BUSY) */

	rmi_rc = dev_communicate(pd, vd, g_vdev, dev_comm_data_addr);
	/* Do not return early here in case of error. Instead do the state
	 * transition below based on vd->comm_state set by dev_communicate.
	 */

	/*
	 * Transistion VDEV state based on device communication state.
	 */
	if (vd->comm_state == DEV_COMM_IDLE) {
		switch (vd->op) {
		case VDEV_OP_UNLOCK:
			assert((vd->rmi_state == RMI_VDEV_STATE_LOCKED) ||
			    (vd->rmi_state == RMI_VDEV_STATE_STARTED) ||
			    (vd->rmi_state == RMI_VDEV_STATE_ERROR));
			vd->rmi_state = RMI_VDEV_STATE_UNLOCKED;
			break;
		case VDEV_OP_INIT:
			assert(vd->rmi_state == RMI_VDEV_STATE_NEW);
			vd->rmi_state = RMI_VDEV_STATE_UNLOCKED;
			break;
		case VDEV_OP_LOCK:
			if (!vdev_seq_increment(&rd->last_vdev_lock_seq)) {
				rmi_rc = RMI_ERROR_DEVICE;
				vd->rmi_state = RMI_VDEV_STATE_ERROR;
				break;
			}
			vd->rmi_state = RMI_VDEV_STATE_LOCKED;
			vd->freshness.lock_seq = rd->last_vdev_lock_seq;
			vd->freshness.meas_seq = 0U;
			vd->freshness.report_seq = 0U;
			break;
		case VDEV_OP_START:
			vd->rmi_state = RMI_VDEV_STATE_STARTED;
			break;
		case VDEV_OP_GET_MEAS:
			/* The get measurement operation doesn't change the VDEV's state */
			if (!vdev_seq_increment(&vd->freshness.meas_seq)) {
				rmi_rc = RMI_ERROR_DEVICE;
				vd->rmi_state = RMI_VDEV_STATE_ERROR;
			}
			break;
		case VDEV_OP_GET_REPORT:
			/* The get if report operation doesn't change the VDEV's state */
			if (!vdev_seq_increment(&vd->freshness.report_seq)) {
				rmi_rc = RMI_ERROR_DEVICE;
				vd->rmi_state = RMI_VDEV_STATE_ERROR;
			}
			break;
		case VDEV_OP_NONE:
			/* No state transition if no operation is active */
			assert(rmi_rc == RMI_ERROR_DEVICE);
			break;
		default:
			assert(false);
		}
		vd->op = VDEV_OP_NONE;
	} else if (vd->comm_state == DEV_COMM_ERROR) {
		vd->rmi_state = RMI_VDEV_STATE_ERROR;
		vd->comm_state = DEV_COMM_IDLE;
	}

out:
	if (vd != NULL) {
		buffer_unmap(vd);
	}
	if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}
	if (pd != NULL) {
		buffer_unmap(pd);
	}
	if (rd != NULL) {
		buffer_unmap(rd);
	}
	granule_unlock(g_pdev);
	granule_unlock(g_rd);

	res->x[0] = rmi_rc;
}

/*
 * smc_vdev_get_state
 *
 * Get state of a VDEV.
 *
 * vdev_addr	- PA of the VDEV
 * res		- SMC result
 */
void smc_vdev_get_state(unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_vdev;
	struct vdev *vd;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(vdev_addr)) {
		goto out_err_input;
	}

	/* Lock vdev granule and map it */
	ret = tr_find_lock_granule(vdev_addr, GRANULE_SIZE,
				   GRANULE_STATE_VDEV, &g_vdev);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	res->x[0] = RMI_SUCCESS;
	res->x[1] = vd->rmi_state;

	buffer_unmap(vd);
	granule_unlock(g_vdev);

	return;

out_err_input:
	res->x[0] = RMI_ERROR_INPUT;
}

/*
 * smc_vdev_abort
 *
 * Validate parent states under their locks, then release those locks before
 * acquiring the operation locks. The locked VDEV pins the parents used for
 * identity checks. Unwind the shared DA app only if this VDEV owns its yielded
 * operation. Report the RMI result through @res with all locks released.
 *
 * rd_addr	- PA of RD
 * pdev_addr	- PA of the PDEV
 * vdev_addr	- PA of the VDEV
 */
void smc_vdev_abort(unsigned long rd_addr,
		    unsigned long pdev_addr,
		    unsigned long vdev_addr,
		    struct smc_result *res)
{
	int rc;
	struct granule *g_pdev;
	struct granule *g_vdev;
	unsigned long smc_rc;
	struct pdev *pd;
	struct vdev *vd;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if ((!GRANULE_ALIGNED(rd_addr)) ||
	    (!GRANULE_ALIGNED(pdev_addr)) ||
	    (!GRANULE_ALIGNED(vdev_addr))) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Validate the supplied RD before acquiring PDEV and VDEV. Its PA is
	 * compared with the parent pinned by VDEV once that object is locked.
	 */
	smc_rc = vdev_check_parent(rd_addr, GRANULE_STATE_RD);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	smc_rc = tr_find_lock_two_fine_granules(pdev_addr,
						GRANULE_STATE_PDEV, &g_pdev,
						vdev_addr, GRANULE_STATE_VDEV,
						&g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if (vd->comm_state == DEV_COMM_IDLE) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_vdev_buf_unmap;
	}

	if (tr_granule_addr(vd->g_rd) != rd_addr) {
		smc_rc = RMI_ERROR_INPUT;
		goto out_vdev_buf_unmap;
	}

	if (vd->g_pdev != g_pdev) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_vdev_buf_unmap;
	}

	rc = dev_abort_app_if_owner(pd, g_vdev);
	if (rc != DEV_ASSIGN_STATUS_SUCCESS) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_vdev_buf_unmap;
	}

	if ((vd->rmi_state == RMI_VDEV_STATE_KEY_REFRESH) ||
	    (vd->rmi_state == RMI_VDEV_STATE_KEY_PURGE)) {
		vd->rmi_state = RMI_VDEV_STATE_LOCKED;
	} else {
		vd->rmi_state = RMI_VDEV_STATE_ERROR;
	}
	vd->comm_state = DEV_COMM_IDLE;
	smc_rc = RMI_SUCCESS;

out_vdev_buf_unmap:
	buffer_unmap(vd);
	granule_unlock(g_vdev);
	buffer_unmap(pd);
	granule_unlock(g_pdev);

	res->x[0] = smc_rc;
}

/*
 * smc_vdev_destroy
 *
 * Destroy an unlocked VDEV which does not own a yielded DA app operation,
 * including one whose communication is pending. The caller supplies the RD
 * and PDEV that own this VDEV; all three are locked while checking state and
 * app ownership and releasing resources. Return the RMI result via res,
 * with RMI_ERROR_DEVICE if the VDEV still owns a yielded app operation.
 *
 * rd_addr	- PA of RD
 * pdev_addr	- PA of the PDEV
 * vdev_addr	- PA of the VDEV
 */
void smc_vdev_destroy(unsigned long rd_addr, unsigned long pdev_addr,
		      unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_rd = NULL;
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct rd *rd = NULL;
	struct pdev *pd = NULL;
	struct vdev *vd = NULL;
	struct rd_aux *rd_aux = NULL;
	unsigned long smc_rc;
	uint32_t vdev_slot;
	int ret __unused;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	smc_rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
				      pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
				      vdev_addr, GRANULE_STATE_VDEV, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	pd = buffer_granule_map(g_pdev, SLOT_PDEV);
	assert(pd != NULL);

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if ((vd->g_rd != g_rd)) {
		smc_rc = RMI_ERROR_INPUT;
		goto out_err_input;
	}

	if (vd->g_pdev != g_pdev) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	if ((vd->rmi_state != RMI_VDEV_STATE_UNLOCKED) ||
	    ((vd->comm_state != DEV_COMM_IDLE) &&
	     (vd->comm_state != DEV_COMM_PENDING))) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	/* A pending communication state can still belong to a yielded app. */
	if ((pd->da_app_data.exit_flag == APP_EXIT_SVC_YIELD_FLAG) &&
	    (pd->da_app_yield_owner == g_vdev)) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	/*
	 * The VDEV state machine enforces DMA-off before reaching a destroyable
	 * state. In particular, smc_vdev_unlock() disables the STE before the
	 * VDEV can transition to RMI_VDEV_STATE_UNLOCKED.
	 */
	assert(vd->dma_state == RMI_VDEV_DMA_DISABLED);

	vdev_slot = vd->pdev_slot;
	assert((vdev_slot < pd->max_num_vdevs) &&
	       (pdev_vdev_range_slot_is_active(pd, vdev_slot)));

	if (smmuv3_release_ste(vd->smmu_idx, vd->sid) != 0) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	rd_aux = buffer_rd_aux_granules_map(&rd->aux_granules[0], rd->num_rd_aux);
	assert(rd_aux != NULL);
	ret = sarray_delete_vdev_map(&rd_aux->vdev_map_hnd, vd->id, NULL);
	assert(ret == 0);
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);

	/* next epoch with the vdev removed */
	inc_rd_obj_map_epoch(rd);

	/* Update Realm */
	rd_vdev_refcount_dec(rd);

	/* Update PDEV. */
	/*
	 * The ranges of a VDEV are only cleared from a pdev on VDEV_DESTROY.
	 * This is true for VDEVS that are in error state, regardless whether
	 * they got into error state because of a failed VDEV_COMMUNICATE or a
	 * VDEV_ABORT. To destroy a VDEV in error state, VDEV_UNLOCK must be
	 * called on it before VDEV_DESTROY.
	 */
	pdev_clear_vdev_ranges(pd, vdev_slot);
	pd->num_vdevs -= 1U;

	buffer_unmap(vd);

	/* Move the VDEV granule from VDEV to delegated state */
	granule_unlock_transition_to_delegated(g_vdev);
	vd = NULL;
	g_vdev = NULL;
	smc_rc = RMI_SUCCESS;

	/* No aux granules allocated */

out_err_input:
	if (vd != NULL) {
		buffer_unmap(vd);
	}
	if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}

	if (pd != NULL) {
		buffer_unmap(pd);
	}
	if (g_pdev != NULL) {
		granule_unlock(g_pdev);
	}

	if (rd != NULL) {
		buffer_unmap(rd);
	}
	granule_unlock(g_rd);

	res->x[0] = smc_rc;
}

static unsigned long validate_vdev_get_measurements_params(
	unsigned long params_addr,
	struct rmi_vdev_measure_params *measurement_params)
{
	if (!GRANULE_ALIGNED(params_addr)) {
		return RMI_ERROR_INPUT;
	}

	/* Map and copy VDEV parameters. */
	if (!ns_buffer_read_addr(SLOT_NS, params_addr, 0U,
			    sizeof(struct rmi_vdev_measure_params), measurement_params)) {
		return RMI_ERROR_INPUT;
	}

	return RMI_SUCCESS;
}

/*
 * Queue measurements for an idle VDEV independently of PDEV communication.
 * rd_addr, pdev_addr and vdev_addr are PAs of the owning RD, PDEV and VDEV;
 * params_addr is the PA of Non-secure measurement parameters. The handler
 * validates and locks all three objects before checking VDEV ownership and
 * communication state. Return the RMI status in res->x[0], with success
 * leaving the measurement operation pending for VDEV_COMMUNICATE.
 */
void smc_vdev_get_measurements(unsigned long rd_addr, unsigned long pdev_addr,
			       unsigned long vdev_addr, unsigned long params_addr,
			       struct smc_result *res)
{
	struct granule *g_rd = NULL;
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct dev_meas_params *spdm_meas_params;
	struct rmi_vdev_measure_params measurement_params;
	struct vdev *vd = NULL;

	unsigned long smc_rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	smc_rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
				      pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
				      vdev_addr, GRANULE_STATE_VDEV, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if (vd->g_rd != g_rd) {
		smc_rc = RMI_ERROR_INPUT;
		goto out_err_input;
	}

	if ((vd->g_pdev != g_pdev) ||
	    (vd->comm_state != DEV_COMM_IDLE)) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	smc_rc = validate_vdev_get_measurements_params(params_addr, &measurement_params);
	if (smc_rc != RMI_SUCCESS) {
		goto out_err_input;
	}

	spdm_meas_params = &vd->op_params.meas_params;

	(void)memset(spdm_meas_params, 0, sizeof(struct dev_meas_params));

	if (EXTRACT(RMI_VDEV_MEASURE_FLAGS_RAW, measurement_params.flags) != 0U) {
		spdm_meas_params->raw = true;
	} else {
		spdm_meas_params->raw = false;
	}
	(void)memcpy(spdm_meas_params->nonce, measurement_params.nonce,
		     sizeof(spdm_meas_params->nonce));

	vd->op = VDEV_OP_GET_MEAS;
	vd->comm_state = DEV_COMM_PENDING;

out_err_input:
	if (vd != NULL) {
		buffer_unmap(vd);
	}
	if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}

	if (g_pdev != NULL) {
		granule_unlock(g_pdev);
	}

	granule_unlock(g_rd);

	res->x[0] = smc_rc;
}

void smc_vdev_get_interface_report(unsigned long rd_addr, unsigned long pdev_addr,
				   unsigned long vdev_addr,
				   struct smc_result *res)
{
	struct granule *g_rd = NULL;
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct dev_tdisp_params *tdisp_params;
	struct vdev *vd = NULL;

	unsigned long smc_rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	smc_rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
				      pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
				      vdev_addr, GRANULE_STATE_VDEV, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if (vd->g_rd != g_rd) {
		smc_rc = RMI_ERROR_INPUT;
		goto out_err_input;
	}

	if (vd->g_pdev != g_pdev) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	if ((vd->rmi_state != RMI_VDEV_STATE_LOCKED) &&
	    (vd->rmi_state != RMI_VDEV_STATE_STARTED)) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	if (vd->comm_state != DEV_COMM_IDLE) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	/* Set TDISP parameters */
	tdisp_params = &vd->op_params.tdisp_params;
	(void)memset(tdisp_params, 0, sizeof(struct dev_tdisp_params));
	tdisp_params->tdi_id = (uint32_t)(vd->tdi_id & 0xffffUL);

	vd->op = VDEV_OP_GET_REPORT;
	vd->comm_state = DEV_COMM_PENDING;

	smc_rc = RMI_SUCCESS;

out_err_input:
	if (vd != NULL) {
		buffer_unmap(vd);
	}
	if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}

	if (g_pdev != NULL) {
		granule_unlock(g_pdev);
	}

	granule_unlock(g_rd);

	res->x[0] = smc_rc;
}

void smc_vdev_unlock(unsigned long rd_addr, unsigned long pdev_addr,
		     unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_rd = NULL;
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct dev_tdisp_params *tdisp_params;
	struct vdev *vd = NULL;
	unsigned long smc_rc;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		res->x[1] = 0U;
		return;
	}

	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		res->x[1] = 0U;
		return;
	}

	smc_rc = tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
				      pdev_addr, GRANULE_STATE_PDEV, &g_pdev,
				      vdev_addr, GRANULE_STATE_VDEV, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		res->x[1] = 0U;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	if (vd->g_rd != g_rd) {
		res->x[0] = RMI_ERROR_INPUT;
		res->x[1] = 0U;
		goto out_unlock;
	}

	if (vd->g_pdev != g_pdev) {
		res->x[0] = RMI_ERROR_DEVICE;
		res->x[1] = 0U;
		goto out_unlock;
	}

	if ((vd->rmi_state != RMI_VDEV_STATE_LOCKED) &&
	    (vd->rmi_state != RMI_VDEV_STATE_STARTED) &&
	    (vd->rmi_state != RMI_VDEV_STATE_ERROR)) {
		res->x[0] = RMI_ERROR_DEVICE;
		res->x[1] = 0U;
		goto out_unlock;
	}

	if (vd->comm_state != DEV_COMM_IDLE) {
		ERROR("vd(%p)->comm_state(%u) != DEV_COMM_IDLE\n", (void *)vd, vd->comm_state);
		res->x[0] = RMI_ERROR_DEVICE;
		res->x[1] = 0U;
		goto out_unlock;
	}

	/*
	 * Make sure that no dev granules are mapped in the address ranges of
	 * this VDEV
	 */
	for (unsigned long i = 0U; i < vd->num_addr_range; ++i) {
		unsigned long base = vd->addr_range[i].base;
		unsigned long top = vd->addr_range[i].top;

		for (unsigned long addr = base; addr < top; addr += GRANULE_SIZE) {
			enum dev_coh_type type;
			struct dev_granule *g;
			unsigned long tracking_size;
			unsigned long ret;

			ret = tr_find_lock_active_dev_granule(
					addr, DEV_GRANULE_STATE_MAPPED,
					&g, &type, &tracking_size);

			/*
			 * Probing any address in a coarse granule must detect a
			 * mapping owned by this VDEV range.
			 *
			 * TODO: Optimize to check state and extent under the same region
			 * read lock, then skip to the end of an unmapped unit, capped at top.
			 * Addr may start inside a coarse unit, so simply adding tracking_size
			 * is unsafe.
			 */
			if (ret == RMI_SUCCESS) {
				dev_granule_unlock(g);
				res->x[0] = RMI_ERROR_GRANULE;
				res->x[1] = addr;
				goto out_unlock;
			}
			/* A blocked lookup cannot establish that the range is unmapped. */
			if (ret != RMI_ERROR_INPUT) {
				res->x[0] = ret;
				res->x[1] = addr;
				goto out_unlock;
			}
		}
	}

	/*
	 * Disable the STE (CFGI_STE and CMD_SYNC) early on to stop device from
	 * DMAing to realm memory. This is especially important when we
	 * implement the forced-refresh as part of the UNLOCK().
	 */
	if (vd->dma_state == RMI_VDEV_DMA_ENABLED) {
		if (smmuv3_disable_ste(vd->smmu_idx, vd->sid) != 0) {
			res->x[0] = RMI_ERROR_DEVICE;
			res->x[1] = 0U;
			goto out_unlock;
		}
		vd->dma_state = RMI_VDEV_DMA_DISABLED;
	}

	/* Set TDISP parameters */
	tdisp_params = &vd->op_params.tdisp_params;
	(void)memset(tdisp_params, 0, sizeof(struct dev_tdisp_params));
	tdisp_params->tdi_id = (uint32_t)(vd->tdi_id & 0xffffUL);

	vd->op = VDEV_OP_UNLOCK;
	vd->comm_state = DEV_COMM_PENDING;

	res->x[0] = RMI_SUCCESS;
	res->x[1] = 0U;

out_unlock:
	if (vd != NULL) {
		buffer_unmap(vd);
	}
	if (g_vdev != NULL) {
		granule_unlock(g_vdev);
	}

	if (g_pdev != NULL) {
		granule_unlock(g_pdev);
	}

	granule_unlock(g_rd);
}
