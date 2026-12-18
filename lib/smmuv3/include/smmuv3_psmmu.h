/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 */

#ifndef SMMUV3_PSMMU_H
#define SMMUV3_PSMMU_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * Indices into psmmu_range[] identifying the different memory ranges
 * donated by the host during RMI_PSMMU_ACTIVATE.
 */
/* cppcheck-suppress misra-c2012-2.4 */
enum psmmu_l1_mem_range {
	/* L1 Stream Table */
	PSMMU_MEM_RANGE_L1_ST = 0U,
	/* SMMUv3 Command queue */
	PSMMU_MEM_RANGE_CMDQ,
	/* SMMUv3 Event queue */
	PSMMU_MEM_RANGE_EVTQ,
	/* Total number of memory ranges */
	PSMMU_MEM_RANGE_NUM
};

struct smmuv3_dev;
struct psmmu_params;
struct rmi_psmmu_info;
struct sro_smmu_object;

struct smmuv3_dev *smmuv3_psmmu_find(unsigned long psmmu_ptr);
/* Caller holds the inactive PSMMU's lock while validating and saving parameters. */
bool smmuv3_psmmu_validate_params(struct smmuv3_dev *smmu, const struct psmmu_params *params);
void smmuv3_psmmu_get_info(struct smmuv3_dev *smmu, struct rmi_psmmu_info *info);
bool smmuv3_psmmu_validate_sid(struct smmuv3_dev *smmu, unsigned long sid);

/* Lock the PSMMU and return its Object-bound SRO and current device state. */
struct sro_smmu_object *smmuv3_psmmu_sro_lock(struct smmuv3_dev *smmu,
					   unsigned int *state);
/* Publish the new state and release the lock after updating the binding. */
void smmuv3_psmmu_sro_unlock(struct smmuv3_dev *smmu, unsigned int state);

/* Allocation sizes depend only on configuration established at boot. */
size_t smmuv3_psmmu_cmdq_alloc_size(struct smmuv3_dev *smmu);
size_t smmuv3_psmmu_evtq_alloc_size(struct smmuv3_dev *smmu);
size_t smmuv3_psmmu_strtab_size(struct smmuv3_dev *smmu);

/*
 * These functions are called during RMI_PSMMU_ACTIVATE while
 * in the PSMMU_BUSY state. They do not acquire or release the lock.
 */
int smmuv3_psmmu_register_st_l1(struct smmuv3_dev *smmu, uintptr_t l1_st_pa);
int smmuv3_psmmu_register_queues(struct smmuv3_dev *smmu, uintptr_t cmdq_pa,
				 uintptr_t evtq_pa);
int smmuv3_psmmu_activate(struct smmuv3_dev *smmu);

/*
 * These functions are called during RMI_PSMMU_DEACTIVATE while
 * in the PSMMU_BUSY state. They do not acquire or release the lock.
 */
int smmuv3_psmmu_deactivate(struct smmuv3_dev *smmu);
void smmuv3_psmmu_get_donated(struct smmuv3_dev *smmu, uintptr_t *range_base,
				unsigned long *range_size);

/*
 * Called during RMI_PSMMU_DEACTIVATE and RMI_PSMMU_ACTIVATE
 * if an error occurs.
 */
void smmuv3_psmmu_unmap(struct smmuv3_dev *smmu);

/*
 * Register an L2 Stream Table for the specified StreamID.
 *
 * Map and clear the supplied L2 Stream Table, install the corresponding
 * Level 1 Stream Table Descriptor (L1STD), and invalidate the cached
 * SMMU configuration.
 *
 * Called during RMI_PSMMU_ST_L2_CREATE.
 *
 * Parameters:
 *   smmu     - Pointer to the SMMU instance.
 *   sid      - StreamID identifying the L1 Stream Table Descriptor.
 *   l2tab_pa - Physical address of the L2 Stream Table.
 *
 * Return:
 *   RMI_SUCCESS
 *       The L2 Stream Table was successfully registered.
 *
 *   RMI_ERROR_INPUT
 *       The PSMMU is not active, or the L2 Stream Table could not
 *       be mapped or initialized.
 *
 *   RMI_ERROR_PSMMU_ST, level 2
 *       An L2 Stream Table is already registered for the
 *       specified StreamID.
 *
 *   RMI_ERROR_DEVICE
 *       SMMU configuration invalidation failed.
 *
 * If configuration invalidation fails, the L1STD installation
 * and L2 Stream Table registration are rolled back.
 */
unsigned long smmuv3_psmmu_register_st_l2(struct smmuv3_dev *smmu,
					  unsigned long sid, uintptr_t l2tab_pa);

/*
 * Release the L2 Stream Table associated with the specified StreamID.
 *
 * The L2 Stream Table must contain no configured STEs. Clear the
 * corresponding Level 1 Stream Table Descriptor (L1STD) and invalidate
 * the cached SMMU configuration before releasing the L2 table mapping.
 *
 * Called during RMI_PSMMU_ST_L2_DESTROY.
 *
 * Parameters:
 *   smmu     - Pointer to the SMMU instance.
 *   sid      - StreamID identifying the L1 Stream Table Descriptor.
 *   l2tab_pa - Pointer to return the physical address of the
 *              released L2 Stream Table.
 *
 * Return:
 *   RMI_SUCCESS
 *       The L2 Stream Table was successfully released.
 *
 *   RMI_ERROR_INPUT
 *       The PSMMU is not active.
 *
 *   RMI_ERROR_PSMMU_ST, level 1
 *       The required L2 Stream Table does not exist.
 *
 *   RMI_ERROR_PSMMU_ST, level 2
 *       The L2 Stream Table still contains configured STEs.
 *
 *   RMI_ERROR_DEVICE
 *       SMMU configuration invalidation failed. The table remains
 *       registered and destruction can be retried.
 *
 * The returned physical address is valid on success.
 */
unsigned long smmuv3_psmmu_release_st_l2(struct smmuv3_dev *smmu,
					 unsigned long sid, uintptr_t *l2tab_pa);

/*
 * Reset the PSMMU to post-init state (PSMMU_INACTIVE).
 * Intended for unit test teardown.
 */
void smmuv3_psmmu_reset(struct smmuv3_dev *smmu);

#endif /* SMMUV3_PSMMU_H */
