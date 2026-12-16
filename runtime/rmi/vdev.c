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

		if (!slot->active && !slot->quarantined) {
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
 * address range of any existing VDEV of this PDEV or a quarantined PA range.
 * Note that the VDEV state is not considered when checking overlap, which means
 * VDEVs in error state are checked as well.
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

/* Return the index of an unused range slot with the PDEV granule lock held. */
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
			if (!slots[i].active && !slots[i].quarantined) {
				buffer_unmap(slots);
				return (uint32_t)((page_idx * VDEV_RANGE_SLOTS_PER_GRANULE) + i);
			}
		}

		buffer_unmap(slots);
	}

	return PDEV_VDEV_SLOT_INVALID;
}

/*
 * Store the VDEV PA ranges and their PDEV stream types in a free slot.
 * The caller holds the PDEV granule lock.
 */
static void pdev_set_vdev_ranges(struct pdev *pd, uint32_t slot_idx,
				 const struct rmi_address_range *addr_range,
				 unsigned long addr_range_cnt,
				 const unsigned char *stream_type)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot;

	assert(slot_idx < pd->max_num_vdevs);
	assert(addr_range_cnt <= RMI_VDEV_PARAMS_ADDR_RANGE_MAX);

	slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);
	slot->num_addr_range = (uint32_t)addr_range_cnt;
	slot->active = true;
	(void)memcpy(slot->addr_range, addr_range,
		     addr_range_cnt * sizeof(addr_range[0]));
	(void)memcpy(slot->stream_type, stream_type, addr_range_cnt);
	buffer_unmap(slots);
}

/*
 * Keep only quarantined PA ranges whose PDEV streams still exist.
 * The caller holds the PDEV granule lock and has mapped the slot.
 */
static void pdev_vdev_range_slot_remove_released(struct pdev_vdev_range_slot *slot)
{
	uint32_t count = 0U;

	assert(!slot->active);
	if (slot->quarantined) {
		for (uint32_t i = 0U; i < slot->num_addr_range; ++i) {
			if (slot->stream_type[i] != RMI_PDEV_STREAM_TYPE_COUNT) {
				slot->addr_range[count] = slot->addr_range[i];
				slot->stream_type[count] = slot->stream_type[i];
				count++;
			}
		}
	}

	if (count == 0U) {
		(void)memset(slot, 0, sizeof(*slot));
	} else {
		slot->num_addr_range = count;
	}
}

/* Release the VDEV allocation with the PDEV granule lock held. */
static void pdev_clear_vdev_ranges(struct pdev *pd, uint32_t slot_idx)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);

	slot->active = false;
	pdev_vdev_range_slot_remove_released(slot);
	buffer_unmap(slots);
}

/* Mark the VDEV PA ranges as quarantined with the PDEV granule lock held. */
static void pdev_quarantine_vdev_ranges(struct pdev *pd, uint32_t slot_idx)
{
	struct pdev_vdev_range_slot *slots;
	struct pdev_vdev_range_slot *slot = pdev_vdev_range_slot_map(pd, slot_idx, &slots);

	assert(slot->active);
	slot->quarantined = true;
	buffer_unmap(slots);
}

/*
 * Remove the association with a released PDEV stream. Keep the PA ranges of
 * each live VDEV allocated until RMI_VDEV_DESTROY. The caller holds the
 * granule lock of the PDEV that owns the range slots and the PDEV stream.
 */
void pdev_release_vdev_ranges(struct pdev *pd, unsigned char stream_type)
{
	const size_t page_count = pdev_vdev_ranges_allocated_page_count(pd);

	for (size_t page_idx = 0U; page_idx < page_count; ++page_idx) {
		const size_t slot_count = pdev_vdev_ranges_count_on_page(pd, page_idx);
		struct pdev_vdev_range_slot *slots = pdev_vdev_ranges_map_page(pd, page_idx);

		assert(slots != NULL);
		for (size_t i = 0U; i < slot_count; ++i) {
			struct pdev_vdev_range_slot *slot = &slots[i];

			for (uint32_t j = 0U; j < slot->num_addr_range; ++j) {
				if (slot->stream_type[j] == stream_type) {
					slot->stream_type[j] = RMI_PDEV_STREAM_TYPE_COUNT;
				}
			}
			if (!slot->active && slot->quarantined) {
				pdev_vdev_range_slot_remove_released(slot);
			}
		}
		buffer_unmap(slots);
	}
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
	unsigned char stream_type[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];

	(void)memset(stream_type, RMI_PDEV_STREAM_NCOH, sizeof(stream_type));

	pdev_set_vdev_ranges(pd, slot_idx, addr_range, addr_range_cnt, stream_type);
}

void vdev_test_pdev_quarantine_vdev_ranges(struct pdev *pd, uint32_t slot_idx)
{
	pdev_quarantine_vdev_ranges(pd, slot_idx);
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

/* Return the type of the PDEV stream that covers this PA range. */
static unsigned char vdev_addr_range_pdev_stream_type(
	const struct rmi_address_range *range,
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT])
{
	assert(streams != NULL);

	if ((*streams)[RMI_PDEV_STREAM_NCOH].taken &&
	    vdev_range_within_pdev_stream(range, &(*streams)[RMI_PDEV_STREAM_NCOH])) {
		return RMI_PDEV_STREAM_NCOH;
	}

	if ((*streams)[RMI_PDEV_STREAM_COH].taken &&
	    vdev_range_within_pdev_stream(range, &(*streams)[RMI_PDEV_STREAM_COH])) {
		return RMI_PDEV_STREAM_COH;
	}

	return RMI_PDEV_STREAM_TYPE_COUNT;
}

/*
 * Record the PDEV stream type for each VDEV PA range. Return false if a PA
 * range has no covering PDEV stream. The caller keeps the PDEV stream data
 * stable and supplies space for num_addr_range types.
 */
static bool vdev_addr_ranges_in_pdev_streams(
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT],
	const struct rmi_address_range *addr_range,
	unsigned long num_addr_range,
	unsigned char *stream_type)
{
	assert(num_addr_range <= RMI_VDEV_PARAMS_ADDR_RANGE_MAX);
	assert(streams != NULL);

	for (size_t i = 0; i < num_addr_range; ++i) {
		stream_type[i] = vdev_addr_range_pdev_stream_type(&addr_range[i], streams);
		if (stream_type[i] == RMI_PDEV_STREAM_TYPE_COUNT) {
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
	unsigned char stream_type[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];

	return vdev_addr_ranges_in_pdev_streams(streams, addr_range, num_addr_range,
					      stream_type);
}

/*
 * Validate the DA feature gate and the common object PAs before any lookup.
 * Return RMI_ERROR_NOT_SUPPORTED before address errors when DA is unavailable;
 * callers validate any additional parameter or communication buffer PA.
 */
static unsigned long vdev_validate_addrs(unsigned long rd_addr,
					 unsigned long pdev_addr,
					 unsigned long vdev_addr)
{
	if (!is_rmi_feat_da_enabled()) {
		return RMI_ERROR_NOT_SUPPORTED;
	}
	if (!GRANULE_ALIGNED(rd_addr) || !GRANULE_ALIGNED(pdev_addr) ||
	    !GRANULE_ALIGNED(vdev_addr)) {
		return RMI_ERROR_INPUT;
	}
	return RMI_SUCCESS;
}

/*
 * Validate the common RMI inputs, then lock RD, PDEV and VDEV in type order.
 * No object lock may be held on entry. Return the validation or tracking
 * error with no locks held, or RMI_SUCCESS with all output granules locked.
 */
static unsigned long vdev_lock_granules(unsigned long rd_addr,
					unsigned long pdev_addr,
					unsigned long vdev_addr,
					struct granule **g_rd,
					struct granule **g_pdev,
					struct granule **g_vdev)
{
	unsigned long ret;

	ret = vdev_validate_addrs(rd_addr, pdev_addr, vdev_addr);
	if (ret != RMI_SUCCESS) {
		return ret;
	}
	return tr_find_lock_three_fine_granules(rd_addr, GRANULE_STATE_RD, g_rd,
					      pdev_addr, GRANULE_STATE_PDEV, g_pdev,
					      vdev_addr, GRANULE_STATE_VDEV, g_vdev);
}

/*
 * Check parent identity under the VDEV lock, which pins both parents.
 * Return RMI_ERROR_INPUT for a different RD, RMI_ERROR_DEVICE for a different
 * PDEV, or RMI_SUCCESS. Handlers preserve these distinct ownership errors.
 */
static unsigned long vdev_check_ownership(const struct vdev *vd,
					 unsigned long rd_addr,
					 unsigned long pdev_addr)
{
	if (tr_granule_addr(vd->g_rd) != rd_addr) {
		return RMI_ERROR_INPUT;
	}
	if (tr_granule_addr(vd->g_pdev) != pdev_addr) {
		return RMI_ERROR_DEVICE;
	}
	return RMI_SUCCESS;
}

/*
 * Create a VDEV and return its RMI status in res->x[0].
 * The RD lock protects the map until stream configuration commits creation;
 * remove the temporary map entry if configuration fails.
 * Validate object and parameter PAs before locking RD, PDEV and the delegated
 * VDEV granule in type order. Return the RMI status in res with locks released.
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
	unsigned char stream_type[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];
	struct vdev_map vdev_map;

	rc = vdev_validate_addrs(rd_addr, pdev_addr, vdev_addr);
	if (rc != RMI_SUCCESS) {
		res->x[0] = rc;
		return;
	}

	if (!GRANULE_ALIGNED(vdev_params_addr)) {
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
					      vdev_params.num_addr_range, stream_type)) {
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
	if (sarray_insert_vdev_map(&rd_aux->vdev_map_hnd, vd->id, &vdev_map) != 0) {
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
		int ret __unused;

		/* The RD lock still protects the entry inserted above. */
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
			     vdev_params.num_addr_range, stream_type);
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
 * Validate the common RMI inputs and find a VDEV needing only its own lock.
 * No object lock may be held on entry. Validate parent states without
 * retaining their locks before locking VDEV, then check parent identity.
 * On success return a locked granule and mapped VDEV through the outputs;
 * on any lookup or ownership error retain no lock or buffer mapping.
 */
static unsigned long vdev_lock_map(unsigned long rd_addr,
				   unsigned long pdev_addr,
				   unsigned long vdev_addr,
				   struct granule **g_vdev,
				   struct vdev **vd)
{
	struct granule *g;
	struct vdev *vdev;
	unsigned long ret;

	ret = vdev_validate_addrs(rd_addr, pdev_addr, vdev_addr);
	if (ret != RMI_SUCCESS) {
		return ret;
	}
	ret = vdev_check_parent(rd_addr, GRANULE_STATE_RD);
	if (ret != RMI_SUCCESS) {
		return ret;
	}
	ret = vdev_check_parent(pdev_addr, GRANULE_STATE_PDEV);
	if (ret != RMI_SUCCESS) {
		return ret;
	}
	ret = tr_find_lock_granule(vdev_addr, GRANULE_SIZE, GRANULE_STATE_VDEV, &g);
	if (ret != RMI_SUCCESS) {
		return ret;
	}
	vdev = buffer_granule_map(g, SLOT_VDEV);
	assert(vdev != NULL);

	ret = vdev_check_ownership(vdev, rd_addr, pdev_addr);
	if (ret != RMI_SUCCESS) {
		buffer_unmap(vdev);
		granule_unlock(g);
		return ret;
	}
	*g_vdev = g;
	*vd = vdev;
	return RMI_SUCCESS;
}

/*
 * Check for device mappings under the VDEV lock. Return an RMI error and the
 * first mapped or uncheckable PA through addr, or success with addr zero.
 * The caller must not queue UNLOCK while mappings remain.
 */
static unsigned long vdev_check_unmapped(const struct vdev *vd, unsigned long *addr)
{
	*addr = 0UL;
	for (unsigned long i = 0U; i < vd->num_addr_range; i++) {
		for (unsigned long pa = vd->addr_range[i].base;
		     pa < vd->addr_range[i].top; pa += GRANULE_SIZE) {
			struct dev_granule *g;
			enum dev_coh_type type;
			unsigned long tracking_size;
			unsigned long ret;

			/*
			 * Also detect coarse mappings at an interior PA.
			 * TODO: Check state and extent under one region read lock,
			 * then skip unmapped units, capped at the VDEV range's top.
			 */
			ret = tr_find_lock_active_dev_granule(pa, DEV_GRANULE_STATE_MAPPED,
							    &g, &type, &tracking_size);
			if (ret == RMI_SUCCESS) {
				dev_granule_unlock(g);
				*addr = pa;
				return RMI_ERROR_GRANULE;
			}
			if (ret != RMI_ERROR_INPUT) {
				*addr = pa;
				return ret;
			}
		}
	}
	return RMI_SUCCESS;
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

	rmi_rc = vdev_lock_map(rd_addr, pdev_addr, vdev_addr, &g_vdev, &vdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	if ((vdev->rmi_state != RMI_VDEV_STATE_UNLOCKED) ||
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

	rmi_rc = vdev_lock_map(rd_addr, pdev_addr, vdev_addr, &g_vdev, &vdev);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	if ((vdev->rmi_state != RMI_VDEV_STATE_LOCKED) ||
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
 * device operation owns the yielded DA app. On a fatal error in TDISP unlock
 * communication, quarantine the VDEV PA ranges before setting VDEV_UNLOCKED.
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

	rmi_rc = vdev_validate_addrs(rd_addr, pdev_addr, vdev_addr);
	if (rmi_rc != RMI_SUCCESS) {
		res->x[0] = rmi_rc;
		return;
	}

	if (!GRANULE_ALIGNED(dev_comm_data_addr)) {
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

	rmi_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (rmi_rc != RMI_SUCCESS) {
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
		if (vd->op == VDEV_OP_UNLOCK) {
			pdev_quarantine_vdev_ranges(pd, vd->pdev_slot);
			vd->rmi_state = RMI_VDEV_STATE_UNLOCKED;
		} else {
			vd->rmi_state = RMI_VDEV_STATE_ERROR;
		}
		vd->comm_state = DEV_COMM_IDLE;
		vd->op = VDEV_OP_NONE;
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
 * Aborting communication does not prove that the device stopped or cleared
 * Realm secrets. An aborted TDISP unlock request leaves the VDEV in VDEV_ERROR.
 * Leave DMA state unchanged; RMI_VDEV_UNLOCK disables DMA before queuing
 * device cleanup.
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

	smc_rc = vdev_validate_addrs(rd_addr, pdev_addr, vdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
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

	smc_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		goto out_vdev_buf_unmap;
	}

	if (vd->comm_state == DEV_COMM_IDLE) {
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
	vd->op = VDEV_OP_NONE;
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
 * Destroy an unlocked VDEV which does not own a pending DA app operation,
 * including one whose communication is pending. The caller supplies the RD
 * and PDEV that own this VDEV; all three are locked while checking state and
 * app ownership, disabling DMA and releasing resources. Return the RMI result
 * via res, with RMI_ERROR_DEVICE if the VDEV still owns a pending app operation.
 * Keep quarantined PA ranges until their PDEV streams are released.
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

	smc_rc = vdev_lock_granules(rd_addr, pdev_addr, vdev_addr,
				    &g_rd, &g_pdev, &g_vdev);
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

	smc_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		goto out_err_input;
	}

	if ((vd->rmi_state != RMI_VDEV_STATE_UNLOCKED) ||
	    ((vd->comm_state != DEV_COMM_IDLE) &&
	     (vd->comm_state != DEV_COMM_PENDING))) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	/* A pending operation must release app ownership before destruction. */
	if (pd->da_app_owner == g_vdev) {
		smc_rc = RMI_ERROR_DEVICE;
		goto out_err_input;
	}

	/*
	 * The Realm can re-enable DMA while UNLOCK communication is pending
	 * and the VDEV is still STARTED. Disable DMA under the VDEV lock
	 * before releasing the STE.
	 */
	if (vd->dma_state == RMI_VDEV_DMA_ENABLED) {
		if (smmuv3_disable_ste(vd->smmu_idx, vd->sid) != 0) {
			smc_rc = RMI_ERROR_DEVICE;
			goto out_err_input;
		}
		vd->dma_state = RMI_VDEV_DMA_DISABLED;
	}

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
	/* Release the VDEV PA range allocation after releasing the STE. */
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
 * Queue device measurements for the VDEV owned by the supplied RD and PDEV.
 * All address parameters are granule-aligned PAs; params_addr holds the
 * Non-secure measurement parameters. Validate ownership and require idle
 * VDEV communication under the RD, PDEV and VDEV granule locks before queuing.
 * Shared DA app contention is handled by VDEV_COMMUNICATE. Return the RMI
 * status in res->x[0] with all locks released. Busy VDEV communication returns
 * RMI_ERROR_DEVICE without changing the existing operation.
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

	smc_rc = vdev_lock_granules(rd_addr, pdev_addr, vdev_addr,
				    &g_rd, &g_pdev, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	smc_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		goto out_err_input;
	}

	if (vd->comm_state != DEV_COMM_IDLE) {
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

/*
 * Queue an interface report only for a usable locked or started VDEV. Hold
 * RD, PDEV and VDEV locks through validation; ERROR rejects report retrieval.
 * Return the RMI status through res after releasing every lock and mapping.
 */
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

	smc_rc = vdev_lock_granules(rd_addr, pdev_addr, vdev_addr,
				    &g_rd, &g_pdev, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	smc_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		goto out_err_input;
	}

	if ((vd->comm_state != DEV_COMM_IDLE) ||
	    ((vd->rmi_state != RMI_VDEV_STATE_LOCKED) &&
	     (vd->rmi_state != RMI_VDEV_STATE_STARTED))) {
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

/*
 * Queue cleanup under RD, PDEV and VDEV locks after proving all device ranges
 * unmapped and disabling DMA. A VDEV in ERROR may retry UNLOCK. Report the
 * first mapped PA in res->x[1].
 */
void smc_vdev_unlock(unsigned long rd_addr, unsigned long pdev_addr,
		     unsigned long vdev_addr, struct smc_result *res)
{
	struct granule *g_rd = NULL;
	struct granule *g_pdev = NULL;
	struct granule *g_vdev = NULL;
	struct dev_tdisp_params *tdisp_params;
	struct vdev *vd = NULL;
	unsigned long smc_rc;

	smc_rc = vdev_lock_granules(rd_addr, pdev_addr, vdev_addr,
				    &g_rd, &g_pdev, &g_vdev);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		res->x[1] = 0U;
		return;
	}

	vd = buffer_granule_map(g_vdev, SLOT_VDEV);
	assert(vd != NULL);

	smc_rc = vdev_check_ownership(vd, rd_addr, pdev_addr);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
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

	smc_rc = vdev_check_unmapped(vd, &res->x[1]);
	if (smc_rc != RMI_SUCCESS) {
		res->x[0] = smc_rc;
		goto out_unlock;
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
