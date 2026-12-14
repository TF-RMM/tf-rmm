/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 * Copyright 2021 The Hafnium Authors.
 * SPDX-FileCopyrightText: Copyright (c) 2025 NVIDIA CORPORATION & AFFILIATES. All rights reserved.
 */

#ifndef SMMUV3_H
#define SMMUV3_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <utils_def.h>

/* Compatibility reservation bound, checked against the private layouts. */
#define SMMUV3_DRIVER_MAX_SIZE(num_smmus) \
	((1UL + 2UL * (num_smmus)) * GRANULE_SIZE)

struct smmu_list;

struct smmu_stg2_config {
	unsigned long s2ttb;
	unsigned long vtcr;
	unsigned int vmid;
	unsigned int mecid;
};

/*
 * CMD_SYNC completion state supplied by a caller that issues an SMMU TLB
 * invalidation. Each non-BTM SMMU writes its completion word through MSI.
 *
 * Call smmuv3_cmd_sync_init() before passing this object to an invalidation
 * interface. Its members are driver-private after initialization.
 */
struct smmuv3_cmd_sync {
	uintptr_t completion_pa;
	unsigned int completion[RMM_MAX_SMMUS];
	bool init;
};

/*
 * Initialize CMD_SYNC completion state.
 *
 * Parameters:
 *   cmd_sync	 - Completion state to initialize.
 *   cmd_sync_pa	 - Non-zero physical address of cmd_sync in the SMMU's
 * 		   physical address space.
 *
 * Return:
 *   0		 - success.
 *   -EINVAL	 - cmd_sync or its physical address is invalid.
 */
int smmuv3_cmd_sync_init(struct smmuv3_cmd_sync *cmd_sync,
			 uintptr_t cmd_sync_pa);

/*
 * Check whether all CMD_SYNC commands submitted with @cmd_sync have
 * completed.
 *
 * Return:
 *   true	- no CMD_SYNC completion word is pending.
 *   false	- at least one CMD_SYNC completion word is pending.
 */
bool smmuv3_cmd_sync_is_complete(struct smmuv3_cmd_sync *cmd_sync);

/*
 * Wait for an event associated with the outstanding CMD_SYNC commands.
 *
 * This executes WFE only when every SMMU supports event notification.
 * Otherwise it returns immediately so the caller can continue polling.
 * Wake-up events can be spurious; the caller must recheck
 * smmuv3_cmd_sync_is_complete().
 */
void smmuv3_cmd_sync_wait(void);

/*
 * Set up the SMMU driver and allocate resources for the SMMU instances.
 *
 * Parameters:
 *   plat_smmu_list - Pointer to the platform SMMU list containing SMMU configuration.
 *   out_pa	    - Output parameter for the physical address of allocated resources.
 *   out_sz	    - Output parameter for the size of allocated resources.
 *
 * Return:
 *   Base virtual address of the driver handle on success.
 */
uintptr_t smmuv3_driver_setup(struct smmu_list *plat_smmu_list,
				uintptr_t *out_pa, size_t *out_sz);

/*
 * Initialize all SMMU instances.
 *
 * This function walks the SMMU layout installed by smmuv3_driver_setup(),
 * disables each SMMU, probes capabilities, initializes queues, creates
 * stream tables, and finally enables Realm translation.
 *
 * Parameters:
 *   driv_hdl	- Base VA of the driver handle.
 *   hdl_sz	- Size of the driver handle.
 *
 * Return:
 *   0		- success.
 *   -EINVAL	- invalid driv_hdl or hdl_sz.
 *   -ENOMEM	- memory mapping or allocation failure.
 *   -ENODEV	- no SMMUs are defined in the layout.
 *   -ENOTSUP	- a required hardware feature is not supported, including an
 *		  SMMU output address size narrower than the CPU PA range, or
 *		  lack of MSI support on an SMMU without BTM.
 *   -ETIMEDOUT	- SMMU command timeout.
 *   -EIO	- internal SMMU error while issuing commands.
 *
 * On -ENODEV and -ENOTSUP error, no STEs are programmed and the driver's
 * internal state remains unchanged.
 */
int smmuv3_init(uintptr_t driv_hdl, size_t hdl_sz);

/*
 * Configure a Stream Table Entry (STE) for the specified TDI.
 *
 * Derive the StreamID and select the SMMU instance using the ECAM
 * base address and TDI identifier. Configure the corresponding STE
 * with the supplied stage-2 translation parameters.
 *
 * Parameters:
 *   ecam_addr	- ECAM base address identifying the Root Complex.
 *   tdi_id	- TDI identifier whose Stream Table Entry (STE) is to be populated.
 *   s2_cfg	- Pointer to the stage-2 configuration containing VTCR, VMID,
 *		  and the base address of the stage-2 translation table.
 *   sid_ptr	- Pointer to return the derived StreamID on the selected SMMU
 *		  instance from the RequesterID (TDI identifier).
 *   idx_ptr	- Pointer to return the index of the SMMU instance in the
 *		  platform SMMU list.
 *
 * Return:
 *   RMI_SUCCESS
 *       The STE was successfully configured.
 *
 *   RMI_ERROR_INPUT
 *       The ECAM address, TDI identifier or derived StreamID is
 *       invalid, or the selected PSMMU is not active.
 *
 *   RMI_ERROR_PSMMU_ST, level 1
 *       The required L2 Stream Table does not exist.
 *
 *   RMI_ERROR_PSMMU_ST, level 2
 *       The STE is already configured.
 *
 *   RMI_ERROR_DEVICE
 *       SMMU configuration invalidation failed.
 *
 * The StreamID and SMMU instance index are returned only on success.
 * If configuration invalidation fails, the STE configuration and
 * L2 Stream Table refcount update are rolled back.
 *
 * On RMI_ERROR_INPUT or RMI_ERROR_PSMMU_ST, the STE and the driver's
 * internal state remain unchanged.
 */
unsigned long smmuv3_configure_stream(unsigned long ecam_addr, unsigned int tdi_id,
					struct smmu_stg2_config *s2_cfg,
					unsigned int *sid_ptr, unsigned int *idx_ptr);

/*
 * Enable a previously configured Stream Table Entry (STE) for the given
 * StreamID.
 *
 * Parameters:
 *   smmu_idx	- Index of the SMMU instance.
 *   sid	- StreamID whose STE must be enabled.
 *
 * Return:
 *   0		- success.
 *   -EINVAL	- invalid smmu_idx or sid, inactive SMMU, missing L2 table,
 *		  or an unconfigured or already enabled STE.
 *		  No data structures are modified and no STE update occurs.
 *   -ETIMEDOUT	- command timeout while updating the STE.
 *   -EIO	- SMMU queue or command interface error.
 *
 * On -EINVAL error, no Stream Table Entry (STE) is programmed and the driver's
 * internal state remains unchanged.
 */
int smmuv3_enable_ste(unsigned int smmu_idx, unsigned int sid);

/*
 * Disable a configured Stream Table Entry for the given StreamID.
 * Repeat invalidation and synchronization if the entry is already disabled,
 * so callers can retry after a failed attempt cleared STE.V.
 *
 * Parameters:
 *   smmu_idx	- Index of the SMMU instance.
 *   sid	- StreamID whose STE must be disabled.
 *
 * Return:
 *   0		- success.
 *   -EINVAL	- invalid smmu_idx or sid, inactive SMMU, missing L2 table, or
 *                unconfigured STE.
 *                No shared driver structures or STEs are updated.
 *   -ETIMEDOUT	- command timeout.
 *   -EIO	- SMMU command or queue interface error.
 *
 * On -EINVAL error, no STEs are programmed and the driver's internal state
 * remains unchanged.
 */
int smmuv3_disable_ste(unsigned int smmu_idx, unsigned int sid);

/*
 * Release a previously configured Stream Table Entry (STE).
 *
 * The STE must be disabled before it can be released. Clear the STE,
 * decrement the L2 Stream Table refcount and invalidate the cached
 * configuration.
 *
 * Parameters:
 *   smmu_idx	- Index of the SMMU instance.
 *   sid	- StreamID whose STE must be removed.
 *
 * Return:
 *   RMI_SUCCESS
 *       The STE was successfully released.
 *
 *   RMI_ERROR_INPUT
 *       The SMMU index or StreamID is invalid, or the PSMMU
 *       is not active.
 *
 *   RMI_ERROR_PSMMU_ST, level 1
 *       The required L2 Stream Table does not exist.
 *
 *   RMI_ERROR_PSMMU_ST, level 2
 *       The L2 Stream Table contains no configured STEs,
 *       or the specified STE is still valid.
 *
 *   RMI_ERROR_DEVICE
 *       SMMU configuration invalidation failed.
 *
 * On RMI_ERROR_INPUT or RMI_ERROR_PSMMU_ST, the STE and the driver's
 * internal state remain unchanged.
 *
 * Releasing the last STE leaves the L2 Stream Table registered
 * until it is explicitly released.
 */
unsigned long smmuv3_release_ste(unsigned int smmu_idx, unsigned int sid);

/*
 * Perform a context-wide invalidation for all SMMUs that do not support
 * broadcast TLB maintenance.
 *
 * Parameters:
 *   cmd_sync	 - Initialized CMD_SYNC completion state. Each non-BTM SMMU
 *		   writes its corresponding completion word through MSI when
 *		   CMD_SYNC completes.
 *
 * Return:
 *   0		 - success, or when broadcast TLB maintenance is supported
 *                 on all SMMUs and no local invalidation is required.
 *   -ETIMEDOUT	 - timeout during command processing.
 *   -EIO	 - internal SMMU error.
 */
int smmuv3_inv(struct smmuv3_cmd_sync *cmd_sync);

/*
 * Invalidate all TLB entries at all implemented stages for a VMID on a single SMMU.
 *
 * Parameters:
 *   smmu_idx	 - Index of SMMU instance.
 *   vmid	 - Virtual Machine Identifier.
 *   cmd_sync	 - Initialized CMD_SYNC completion state.
 *
 * Return:
 *   0		 - success, or when broadcast TLB maintenance is supported
 *                 on SMMU and no local invalidation is required.
 *   -EINVAL	 - invalid smmu_idx, no actions taken.
 *   -ETIMEDOUT	 - timeout during invalidation.
 *   -EIO	 - hardware or queue processing error.
 */
int smmuv3_inv_entries(unsigned int smmu_idx, unsigned int vmid,
			struct smmuv3_cmd_sync *cmd_sync);

/*
 * Invalidate @num_entrs TLB entries within a block region for VMID.
 *
 * Parameters:
 *   vmid	 - Virtual Machine Identifier.
 *   addr	 - Base address of the block.
 *   level	 - RTT mapped level.
 *   num_entrs	 - Number of entries to invalidate.
 *   leaf	 - If 'true', invalidate leaf entries, using a TTL hint
 *		   for levels 1-3. Otherwise invalidate all walk levels
 *		   without a TTL hint.
 *   cmd_sync	 - Initialized CMD_SYNC completion state.
 *
 * Return:
 *   0		 - success, or when broadcast TLB maintenance is supported
 *		   on all SMMUs and no local invalidation is required.
 *   -ETIMEDOUT	 - timeout in TLB invalidation command.
 *   -EIO	 - SMMU command/queue error.
 */
int smmuv3_inv_at_level(unsigned int vmid, unsigned long addr, long level,
			unsigned long num_entrs, bool leaf,
			struct smmuv3_cmd_sync *cmd_sync);

/*
 * Submit invalidations for @vmid_list without waiting for CMD_SYNC completion.
 *
 * The caller must not reuse @cmd_sync until
 * smmuv3_cmd_sync_is_complete() returns true.
 * When every SMMU supports event notification, the submission also arranges
 * for smmuv3_cmd_sync_wait() to use WFE safely.
 *
 * Parameters:
 *   vmid_list	 - Pointer to an array of VMIDs to invalidate for.
 *   addr	 - Base address of the block.
 *   level	 - RTT mapped level.
 *   num_entrs	 - Number of entries to invalidate.
 *   leaf	 - If 'true', invalidate leaf entries, using a TTL hint
 *		   for levels 1-3. Otherwise invalidate all walk levels
 *		   without a TTL hint.
 *   cmd_sync	 - Initialized CMD_SYNC completion state.
 *
 * Return:
 *   0		 - commands submitted, or no local invalidation is required.
 *   -ETIMEDOUT	 - timeout submitting a command to an SMMU queue.
 *   -EIO	 - SMMU command or queue error.
 */
int smmuv3_inv_at_level_per_vmids_submit(unsigned int *vmid_list,
					 unsigned int nvmids,
					 unsigned long addr, long level,
					 unsigned long num_entrs, bool leaf,
					 struct smmuv3_cmd_sync *cmd_sync);

/*
 * Invalidate @num_entrs TLB entries mapped within block entry for a list of VMIDs.
 *
 * Parameters:
 *   vmid_list	 - Pointer to an array of VMIDs to invalidate for.
 *   addr	 - Base address of the block.
 *   level	 - RTT mapped level.
 *   num_entrs	 - Number of entries to invalidate.
 *   leaf	 - If 'true', invalidate leaf entries, using a TTL hint
 *		   for levels 1-3. Otherwise invalidate all walk levels
 *		   without a TTL hint.
 *   cmd_sync	 - Initialized CMD_SYNC completion state.
 *
 * Return:
 *   0		 - success, or when broadcast TLB maintenance is supported
 *                 on all SMMUs and no local invalidation is required.
 *   -ETIMEDOUT	 - timeout in TLB invalidation command.
 *   -EIO	 - SMMU command or queue error.
 */
int smmuv3_inv_at_level_per_vmids(unsigned int *vmid_list, unsigned int nvmids,
				  unsigned long addr, long level,
				  unsigned long num_entrs, bool leaf,
				  struct smmuv3_cmd_sync *cmd_sync);

#endif /* SMMUV3_H */
