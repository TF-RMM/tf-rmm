/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SMMUV3_SRO_H
#define SMMUV3_SRO_H

#include <addr_list.h>
#include <sro_object.h>

/*
 * Number of memory ranges to donate for PSMMU activation:
 *   - L1 Stream Table
 *   - SMMUv3 Command queue
 *   - SMMUv3 Event queue
 */
#define SRO_SMMU_RANGES		3U

/*
 * Data structures with the information to continue a SMMU related operation.
 */
struct smmuv3_dev;

struct sro_smmu_range {
	/* Number of granules in block to donate during SMMU SRO operation */
	unsigned long requested;

	/* Contiguous flag */
	unsigned long contig;

	/*
	 * Base physical address of the donated range.
	 */
	uintptr_t base;
};

struct sro_smmu_ctx {
	/* Pointer to the SMMUv3 driver structure */
	struct smmuv3_dev *smmu_ptr;

	/* SID */
	unsigned long sid;

	/* Index of the callback to invoke */
	unsigned int cb_id;

	/* Index of the range to donate in smmu_range[] */
	unsigned int range_idx;

	/* Number of granules requested in the current range */
	unsigned long requested;

	/* Number of granules donated or reclaimed in the current range */
	unsigned long transferred;

	/* Number of granules donated or reclaimed so far */
	unsigned long total_transferred;

	/* Donation ranges */
	struct sro_smmu_range smmu_range[SRO_SMMU_RANGES];

	/* Error condition in case operation fails */
	unsigned long ret_err;
};

/* Object-bound SRO for PSMMU and L2 table operations, allocated at boot. */
struct sro_smmu_object {
	struct sro_object binding;
	struct sro_protocol protocol;
	struct sro_smmu_ctx ctx;
	struct addr_list addr_list;
	unsigned long range_desc[ADDR_LIST_MAX_RANGES];
};

#endif /* SMMUV3_SRO_H */
