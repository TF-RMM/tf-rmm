/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 */

#include <arch_helpers.h>
#include <assert.h>
#include <errno.h>
#include <granule.h>
#include <memory.h>
#include <rmm_el3_ifc.h>
#include <smc-rmi.h>
#include <smmuv3_arch.h>
#include <smmuv3_priv.h>
#include <smmuv3_psmmu.h>
#include <status.h>
#include <string.h>
#include <xlat_tables.h>

struct smmuv3_dev *smmuv3_psmmu_find(unsigned long psmmu_ptr)
{
	struct smmuv3_driv *driv = get_smmuv3_driver();

	assert(driv != NULL);

	for (unsigned long i = 0UL; i < driv->num_smmus; i++) {
		struct smmuv3_dev *smmu = &driv->smmuv3_devs[i];

		if (psmmu_ptr == smmu->ns_base_pa) {
			return smmu;
		}
	}

	return NULL;
}

static bool msi_addr_is_valid(unsigned long addr, unsigned int pa_size)
{
	/* IRQ_CFG0.ADDR bits above SMMU_IDR5.OAS are RES0. */
	return (addr != 0UL) && ALIGNED(addr, sizeof(uint32_t)) &&
	       ((addr >> pa_size) == 0UL);
}

/*
 * Validate and cache @params while the caller holds the lock on an inactive
 * PSMMU and has checked that no incomplete SRO owns the device.
 * Return true after caching valid parameters, or false without changing them.
 * Both pointers must be non-NULL.
 *
 * MSI configuration is accepted when it was advertised by the boot manifest
 * and implemented by the Realm SMMU. In MSI mode, validate the GERROR and
 * EVENTQ addresses and, if the Host requests PRI, the PRIQ address.
 */
bool smmuv3_psmmu_validate_params(struct smmuv3_dev *smmu, const struct psmmu_params *params)
{
	unsigned long flags;
	unsigned long irq_cfg;
	bool cmdq_sync_irq_wired;
	bool ats;
	bool pri;

	assert(smmu != NULL);
	assert(params != NULL);
	assert(smmu->state == PSMMU_INACTIVE);

	flags = params->flags;

	if ((flags & ~PSMMU_VALID_FLAGS_MASK) != 0UL) {
		return false;
	}

	irq_cfg = EXTRACT(RMI_PSMMU_FLAGS_IRQ_CFG, flags);
	cmdq_sync_irq_wired = (flags & RMI_PSMMU_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT) != 0UL;
	ats = (flags & RMI_PSMMU_FLAGS_ATS_BIT) != 0UL;
	pri = (flags & RMI_PSMMU_FLAGS_PRI_BIT) != 0UL;

	if (irq_cfg != (unsigned long)smmu->irq_cfg) {
		return false;
	}

	if (cmdq_sync_irq_wired !=
	    (smmu->cmdq_sync_irq_wired == RMI_FEATURE_TRUE)) {
		return false;
	}

	if ((irq_cfg == RMI_IRQ_MSI) &&
	    (((smmu->config.features & FEAT_MSI) == 0U) ||
	     !msi_addr_is_valid(params->gerr_addr, smmu->config.pa_size) ||
	     !msi_addr_is_valid(params->eventq_addr, smmu->config.pa_size) ||
	     (pri && !msi_addr_is_valid(params->priq_addr, smmu->config.pa_size)))) {
		return false;
	}

	/* PRI and ATS are not supported yet. */
	if (pri) {
		return false;
	}

	if (ats) {
		return false;
	}

	(void)memcpy(&smmu->params, params, sizeof(struct psmmu_params));

	return true;
}

/* Copy the interrupt configuration established by the boot manifest. */
void smmuv3_psmmu_get_info(struct smmuv3_dev *smmu, struct rmi_psmmu_info *info)
{
	assert(smmu != NULL);
	assert(info != NULL);

	info->flags = INPLACE(RMI_PSMMU_INFO_FLAGS_IRQ_CFG, smmu->irq_cfg);
	if (smmu->cmdq_sync_irq_wired == RMI_FEATURE_TRUE) {
		info->flags |= RMI_PSMMU_INFO_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT;
	}
	info->gerror_intr_num = smmu->gerror_intr_num;
	info->eventq_intr_num = smmu->eventq_intr_num;
	info->priq_intr_num = smmu->priq_intr_num;
	info->cmdq_sync_intr_num = smmu->cmdq_sync_intr_num;
}

struct sro_smmu_object *smmuv3_psmmu_sro_lock(struct smmuv3_dev *smmu,
					   unsigned int *state)
{
	assert(smmu != NULL);
	assert(state != NULL);
	spinlock_acquire(&smmu->lock);
	*state = smmu->state;
	return &smmu->sro;
}

void smmuv3_psmmu_sro_unlock(struct smmuv3_dev *smmu, unsigned int state)
{
	assert(smmu != NULL);
	assert((state == PSMMU_ACTIVE) || (state == PSMMU_INACTIVE) ||
	       (state == PSMMU_BUSY));

	/* The SRO owner may read the state without holding the lock. */
	if (smmu->state != state) {
		/* Transitions between ACTIVE and INACTIVE must pass through BUSY. */
		assert((smmu->state == PSMMU_BUSY) || (state == PSMMU_BUSY));
		smmu->state = state;
	}

	spinlock_release(&smmu->lock);
}

size_t smmuv3_psmmu_cmdq_alloc_size(struct smmuv3_dev *smmu)
{
	assert(smmu != NULL);
	return smmu->cmdq_size;
}

size_t smmuv3_psmmu_evtq_alloc_size(struct smmuv3_dev *smmu)
{
	assert(smmu != NULL);
	return smmu->evtq_size;
}

size_t smmuv3_psmmu_strtab_size(struct smmuv3_dev *smmu)
{
	assert(smmu != NULL);
	return smmu->strtab_size;
}

int smmuv3_psmmu_activate(struct smmuv3_dev *smmu)
{
	int ret;

	assert(smmu != NULL);
	assert(smmu->state == PSMMU_BUSY);
	assert(smmu->l1_refcnt == 0U);

	ret = smmu_on(smmu);
	if (ret != 0) {
		SMMU_ERROR(smmu, "Failed to switch %s\n", "on");
		return ret;
	}

	/* Terminal SRO release publishes ACTIVE together with the idle binding. */

	SMMU_DEBUG("PSMMU 0x%lx activated\n", smmu->ns_base_pa);
	return 0;
}

void decommit_depopulate(uintptr_t va, size_t size)
{
	int ret __unused;

	ret = smmuv3_arch_decommit(va, size);
	assert(ret == 0);
	ret = smmuv3_arch_depopulate(va, size);
	assert(ret == 0);
}

void smmuv3_psmmu_unmap(struct smmuv3_dev *smmu)
{
	uintptr_t va;
	size_t size;

	assert(smmu != NULL);

	/* Decommit and depopulate Event queue */
	if (smmu_va_is_committed(smmu->evtq.q_base)) {
		va = smmu->evtq.q_base;
		size = smmu->evtq_size;
		decommit_depopulate(va, size);
		smmu->evtq.q_base = smmu_va_mark_reserved(va);
	}

	/* Decommit and depopulate Command queue */
	if (smmu_va_is_committed(smmu->cmdq.q_base)) {
		va = smmu->cmdq.q_base;
		size = smmu->cmdq_size;
		decommit_depopulate(va, size);
		smmu->cmdq.q_base = smmu_va_mark_reserved(va);
	}

	/* Decommit and depopulate L1 Stream Table */
	if (smmu_va_is_committed(smmu->strtab_base)) {
		va = (uintptr_t)smmu->strtab_base;
		size = smmu->strtab_size;
		decommit_depopulate(va, size);
		smmu->strtab_base = (uint64_t *)smmu_va_mark_reserved(va);
	}
}

int smmuv3_psmmu_deactivate(struct smmuv3_dev *smmu)
{
	assert(smmu != NULL);

	/* Check the L1 Stream Table refcount */
	if (smmu->l1_refcnt != 0U) {
		SMMU_ERROR(smmu, "Cannot deactivate PSMMU with non-zero L1 refcount\n");
		return -EBUSY;
	}

	/*
	 * Best-effort deactivation: log errors but continue through
	 * all steps to fully tear down the SMMU.
	 */

	smmu_off(smmu);

	/* Unmap allocated memory */
	smmuv3_psmmu_unmap(smmu);

	SMMU_DEBUG("PSMMU 0x%lx deactivated\n", smmu->ns_base_pa);
	return 0;
}

/*
 * Reset the PSMMU state.
 *
 * This function is currently used only by the fake_host test
 * environment. On real hardware it is a dummy wrapper around the
 * architecture-specific implementation and has no functional effect.
 */
void smmuv3_psmmu_reset(struct smmuv3_dev *smmu)
{
	smmuv3_arch_psmmu_reset(smmu);
}

bool smmuv3_psmmu_validate_sid(struct smmuv3_dev *smmu, unsigned long sid)
{
	assert(smmu != NULL);

	/*
	 * Validate that the SID is properly aligned
	 * and within the expected boundary.
	 */
	if (((sid & (STRTAB_L1_STE_MAX - 1UL)) != 0UL) ||
		(sid >= (1UL << smmu->strtab_sid_bits))) {
		return false;
	}

	return true;
}

/*
 * Validate the PSMMU state and the L1 Stream Table Descriptor.
 *
 * When l2tab_pa is NULL, verify that the L2 Stream Table does not
 * exist, in preparation for creation.
 *
 * When l2tab_pa is non-NULL, verify that the L2 Stream Table exists
 * and contains no configured STEs, and return its physical address
 * in preparation for destruction.
 *
 * Return:
 *   RMI_SUCCESS
 *       Validation completed successfully.
 *
 *   RMI_ERROR_INPUT
 *       The PSMMU is not active.
 *
 *   RMI_ERROR_PSMMU_ST, level 1
 *       Destruction found no L2 Stream Table.
 *
 *   RMI_ERROR_PSMMU_ST, level 2
 *       Creation found an existing L2 Stream Table, or destruction
 *       found configured STEs in it.
 *
 * The caller must hold smmu->lock, which pins the published L2
 * Stream Table and its fine metadata even while a tracking
 * transition is pending.
 */
static unsigned long validate_st_l2(struct smmuv3_dev *smmu, unsigned long l1_idx,
				    unsigned long sid, uintptr_t *l2tab_pa)
{
	struct granule *g_l2tab;
	uintptr_t pa;
	unsigned short refcount;

	/* Check PSMMU state */
	if (smmu->state != PSMMU_ACTIVE) {
		return RMI_ERROR_INPUT;
	}

	assert(smmu_va_is_committed(smmu->strtab_base));

	if (l2tab_pa == NULL) {
		/*
		 * Verify that the L2 Stream Table has not already been
		 * populated in L1STD.
		 * L1STD must be zero.
		 */
		if (smmu->strtab_base[l1_idx] != 0UL) {
			SMMU_ERROR(smmu, "L2 StrTab for SID 0x%lx is already created\n",
					sid);
			return pack_return_code_level(RMI_ERROR_PSMMU_ST, 2U);
		}
	} else {
		/*
		 * Verify that the L2 Stream Table was populated in L1STD.
		 * L1STD must be non-zero.
		 */
		if (smmu->strtab_base[l1_idx] == 0UL) {
			SMMU_ERROR(smmu, "L2 StrTab for SID 0x%lx not found\n",
					sid);
			return pack_return_code_level(RMI_ERROR_PSMMU_ST, 1U);
		}

		pa = smmu_l1std_l2tab_pa(smmu, l1_idx);
		g_l2tab = tr_addr_to_granule(pa);
		granule_lock(g_l2tab, GRANULE_STATE_PSMMU_ST_L2);

		refcount = granule_refcount_read(g_l2tab);
		granule_unlock(g_l2tab);

		/* Verify that the number of configured STEs is zero */
		if (refcount != 0U) {
			SMMU_ERROR(smmu, "L2 StrTab for SID 0x%lx has %u STEs\n",
					sid, refcount);
			return pack_return_code_level(RMI_ERROR_PSMMU_ST, 2U);
		}

		/* Extract physical address of L2 Stream Table */
		*l2tab_pa = pa;
	}

	return RMI_SUCCESS;
}

void smmuv3_psmmu_get_donated(struct smmuv3_dev *smmu, uintptr_t *range_base,
				unsigned long *range_size)
{
	assert(smmu != NULL);

	range_base[(unsigned int)PSMMU_MEM_RANGE_L1_ST] = smmu->l1_st_pa;
	/* Number of granules in L1 Stream Table */
	range_size[(unsigned int)PSMMU_MEM_RANGE_L1_ST] = smmu->strtab_size / GRANULE_SIZE;

	range_base[(unsigned int)PSMMU_MEM_RANGE_CMDQ] = smmu->cmdq_pa;
	/* Number of CMDQ granules */
	range_size[(unsigned int)PSMMU_MEM_RANGE_CMDQ] = smmu->cmdq_size / GRANULE_SIZE;

	range_base[(unsigned int)PSMMU_MEM_RANGE_EVTQ] = smmu->evtq_pa;
	/* Number of EVTQ granules */
	range_size[(unsigned int)PSMMU_MEM_RANGE_EVTQ] = smmu->evtq_size / GRANULE_SIZE;
}

/*
 * Map and clear the donated L1 stream table at @l1_st_pa, then publish it.
 * The activation SRO owns the backing and keeps the PSMMU in PSMMU_BUSY;
 * this function takes no lock. Return 0 on success or -ENOMEM after undoing
 * a failed mapping or commit. Depopulation of an uncommitted mapping must
 * succeed, and its result is checked in assertion-enabled builds.
 */
int smmuv3_psmmu_register_st_l1(struct smmuv3_dev *smmu, uintptr_t l1_st_pa)
{
	uintptr_t l1_va;
	size_t size;
	int ret;

	assert(smmu != NULL);

	/* Size of L1 Stream Table */
	size = smmu->strtab_size;

	/* Pre-reserved VA from boot (clear tag to get actual VA) */
	l1_va = smmu_va_get_reserved(smmu->strtab_base);

	assert(ALIGNED(l1_st_pa, size));

	ret = smmuv3_arch_populate(l1_va, l1_st_pa, size, MT_RW_DATA | MT_REALM);
	if (ret != 0) {
		return -ENOMEM;
	}

	ret = smmuv3_arch_commit_clear(l1_va, size);
	if (ret != 0) {
		int cleanup_ret __unused = smmuv3_arch_depopulate(l1_va, size);

		assert(cleanup_ret == 0);
		return -ENOMEM;
	}

	/* Store base PA for reclaim during deactivation */
	smmu->l1_st_pa = l1_st_pa;

	/* Clear the tag: store VA (bit 0 clear) */
	smmu->strtab_base = (uint64_t *)l1_va;

	configure_strtab(smmu, l1_st_pa);

	SMMU_DEBUG("%s: PA 0x%lx VA 0x%lx size 0x%lx\n", "L1 StrTab",
			l1_st_pa, (uintptr_t)smmu->strtab_base, size);
	return 0;
}

/*
 * Install the SRO-owned INTERNAL page @l2tab_pa as an L2 stream table.
 * The donation pins its struct granule before publication; smmu->lock protects
 * the published table and rollback. Return an RMI status, with walk level 2
 * if the SID already has an L2 table.
 * Depopulation after a failed commit must succeed; only assertion-enabled
 * builds inspect that cleanup result.
 */
unsigned long smmuv3_psmmu_register_st_l2(struct smmuv3_dev *smmu,
					  unsigned long sid, uintptr_t l2tab_pa)
{
	unsigned long l1_idx;
	struct granule *g_l2tab;
	uintptr_t l2tab_va;
	unsigned long ret;

	assert(smmu != NULL);

	/* L1STD index in L1 table */
	l1_idx = L1STD_IDX(sid);

	spinlock_acquire(&smmu->lock);

	ret = validate_st_l2(smmu, l1_idx, sid, NULL);
	if (ret != RMI_SUCCESS) {
		spinlock_release(&smmu->lock);
		return ret;
	}

	/* Compute L2 table VA from the reserved pool */
	l2tab_va = smmu_l2tab_va(smmu, l1_idx);

	/* Populate and commit the reserved VA with the L2 table PA */
	if (smmuv3_arch_populate(l2tab_va, l2tab_pa, GRANULE_SIZE,
				 MT_RW_DATA | MT_REALM) != 0) {
		spinlock_release(&smmu->lock);
		return RMI_ERROR_INPUT;
	}

	if (smmuv3_arch_commit_clear(l2tab_va, GRANULE_SIZE) != 0) {
		int cleanup_ret __unused = smmuv3_arch_depopulate(l2tab_va, GRANULE_SIZE);

		assert(cleanup_ret == 0);
		spinlock_release(&smmu->lock);
		return RMI_ERROR_INPUT;
	}

	g_l2tab = tr_addr_to_granule(l2tab_pa);
	granule_lock(g_l2tab, GRANULE_STATE_INTERNAL);
	granule_unlock_transition(g_l2tab, GRANULE_STATE_PSMMU_ST_L2);

	SMMU_DEBUG("smmu->strtab_base[%lu] 0x%lx @0x%lx\n",
			l1_idx, smmu->strtab_base[l1_idx],
			(uintptr_t)&smmu->strtab_base[l1_idx]);

	/* Write L1STD */
	smmu->strtab_base[l1_idx] =
		COMPOSE(STRTAB_L1_DESC_SPAN, (SMMU_STRTAB_SPLIT + 1U)) |
		(l2tab_pa & MASK(STRTAB_L1_DESC_L2PTR));
	dsb(ish);

	/* Invalidate configuration structure */
	if (inval_cached_ste(smmu, sid, false) != 0) {
		/* Clear L1STD */
		smmu->strtab_base[l1_idx] = 0UL;
		dsb(ish);

		/* smmu->lock retains ownership after removing the L1 entry. */
		granule_lock(g_l2tab, GRANULE_STATE_PSMMU_ST_L2);
		granule_unlock_transition(g_l2tab, GRANULE_STATE_INTERNAL);

		/* Decommit and depopulate L2 Stream Table */
		decommit_depopulate(l2tab_va, GRANULE_SIZE);
		spinlock_release(&smmu->lock);

		return RMI_ERROR_DEVICE;
	}

	/* Increment L1 Stream Table refcount */
	smmu->l1_refcnt++;

	spinlock_release(&smmu->lock);

	/* coverity[null_field:SUPPRESS] */
	SMMU_DEBUG("L1STD[%lu] 0x%lx for SID 0x%lx: L2 table VA 0x%lx PA 0x%lx\n",
		   l1_idx, smmu->strtab_base[l1_idx], sid,
		   l2tab_va, l2tab_pa);
	return RMI_SUCCESS;
}

/*
 * Remove an unused L2 stream table, returning its PA through @l2tab_pa.
 * smmu->lock pins the table until invalidation succeeds and the page can
 * transition back to INTERNAL. On failure the table remains registered.
 *
 * Return an RMI status code, including the Stream Table walk level
 * for RMI_ERROR_PSMMU_ST.
 */
unsigned long smmuv3_psmmu_release_st_l2(struct smmuv3_dev *smmu,
					 unsigned long sid, uintptr_t *l2tab_pa)
{
	unsigned long l1_idx;
	struct granule *g_l2tab;
	uintptr_t l2tab_va;
	uint64_t l1std;
	unsigned long ret;

	assert(smmu != NULL);
	assert(l2tab_pa != NULL);

	/* L1STD index in L1 table */
	l1_idx = L1STD_IDX(sid);

	spinlock_acquire(&smmu->lock);

	ret = validate_st_l2(smmu, l1_idx, sid, l2tab_pa);
	if (ret != RMI_SUCCESS) {
		spinlock_release(&smmu->lock);
		return ret;
	}

	/* Compute L2 table VA from the reserved pool */
	l2tab_va = smmu_l2tab_va(smmu, l1_idx);

	/* Unlink before invalidating so a new walk cannot cache this table. */
	l1std = smmu->strtab_base[l1_idx];
	smmu->strtab_base[l1_idx] = 0UL;
	dsb(ish);

	if (inval_cached_ste(smmu, sid, false) != 0) {
		/* Restore the same empty table while its backing is still pinned. */
		smmu->strtab_base[l1_idx] = l1std;
		dsb(ish);
		spinlock_release(&smmu->lock);
		return RMI_ERROR_DEVICE;
	}

	/* Decrement L1 Stream Table refcount */
	assert(smmu->l1_refcnt != 0U);
	smmu->l1_refcnt--;

	/* Decommit and depopulate L2 Stream Table */
	decommit_depopulate(l2tab_va, GRANULE_SIZE);

	g_l2tab = tr_addr_to_granule(*l2tab_pa);
	granule_lock(g_l2tab, GRANULE_STATE_PSMMU_ST_L2);
	assert(granule_refcount_read(g_l2tab) == 0U);
	granule_unlock_transition(g_l2tab, GRANULE_STATE_INTERNAL);

	/* coverity[null_field:SUPPRESS] */
	SMMU_DEBUG("L1STD[%lu] 0x%lx for SID 0x%lx\n",
		   l1_idx, smmu->strtab_base[l1_idx], sid);
	spinlock_release(&smmu->lock);
	return RMI_SUCCESS;
}

/*
 * Map and clear the donated command and event queues, then publish them.
 * The activation SRO owns @cmdq_pa and @evtq_pa and keeps the PSMMU in
 * PSMMU_BUSY; no lock is acquired here. Return 0 on success or -ENOMEM
 * after undoing the mappings created by this call. Depopulation of the
 * uncommitted queue must succeed; its result is used only by assertions.
 */
int smmuv3_psmmu_register_queues(struct smmuv3_dev *smmu, uintptr_t cmdq_pa,
				 uintptr_t evtq_pa)
{
	uintptr_t granules_pa[2];
	uintptr_t granules_va[2];
	size_t granules_sz[2];

	assert(smmu != NULL);

	/* Physical address of Command queue and size */
	granules_pa[0] = cmdq_pa;
	granules_sz[0] = smmu->cmdq_size;

	/* Physical address of Event queue and size */
	granules_pa[1] = evtq_pa;
	granules_sz[1] = smmu->evtq_size;

	/* Pre-reserved VAs from boot (clear tag to get actual VA) */
	granules_va[0] = smmu_va_get_reserved(smmu->cmdq.q_base);
	granules_va[1] = smmu_va_get_reserved(smmu->evtq.q_base);

	for (unsigned int i = 0U; i < 2U; i++) {
		int ret = smmuv3_arch_populate(granules_va[i], granules_pa[i],
						granules_sz[i], MT_RW_DATA | MT_REALM);
		if (ret != 0) {
			/* Undo previously committed entries */
			for (unsigned int j = 0U; j < i; j++) {
				decommit_depopulate(granules_va[j], granules_sz[j]);
			}
			return -ENOMEM;
		}

		ret = smmuv3_arch_commit_clear(granules_va[i], granules_sz[i]);
		if (ret != 0) {
			int cleanup_ret __unused;

			/* Current entry is populated only - depopulate */
			cleanup_ret = smmuv3_arch_depopulate(granules_va[i],
							   granules_sz[i]);
			assert(cleanup_ret == 0);

			/* Previous entries are committed - decommit + depopulate */
			for (unsigned int j = 0U; j < i; j++) {
				decommit_depopulate(granules_va[j], granules_sz[j]);
			}
			return -ENOMEM;
		}
	}

	/* Store base PAs for reclaim during deactivation */
	smmu->cmdq_pa = cmdq_pa;
	smmu->evtq_pa = evtq_pa;

	smmu->cmdq.q_base = granules_va[0];
	configure_queue(smmu, CMDQ, granules_pa[0]);

	smmu->evtq.q_base = granules_va[1];
	configure_queue(smmu, EVTQ, granules_pa[1]);

	SMMU_DEBUG("%s: PA 0x%lx VA 0x%lx\n", "CMDQ",
			granules_pa[0], smmu->cmdq.q_base);
	SMMU_DEBUG("%s: PA 0x%lx VA 0x%lx\n", "EVTQ",
			granules_pa[1], smmu->evtq.q_base);
	return 0;
}
