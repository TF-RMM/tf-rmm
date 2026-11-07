/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 */

#ifndef SRO_SMMU_H
#define SRO_SMMU_H

#include <stdbool.h>

/*
 * Possible states of the SRO flow for
 * - RMI_PSMMU_ACTIVATE
 * - RMI_PSMMU_DEACTIVATE
 * - RMI_PSMMU_ST_L2_CREATE
 * - RMI_PSMMU_ST_L2_DESTROY
 */
enum smmu_sro_stage {
	SRO_ACTIVATE_START,
	SRO_ACTIVATE_FINISH,
	SRO_DEACTIVATE_START,
	SRO_DEACTIVATE_FINISH,
	SRO_CREATE_L2_START,
	SRO_CREATE_L2_FINISH,
	SRO_DESTROY_L2_START,
	SRO_DESTROY_L2_FINISH,
	SRO_RECLAIM_START,
	SRO_RECLAIM_FINISH,
	SRO_SMMU_NUM_STATES
};

/* Claim, seal or finish the Object-bound record under the PSMMU lock. */
bool sro_smmu_resume(unsigned long handle);
unsigned long sro_smmu_yield(void);
void sro_smmu_release(unsigned long result);
void smmu_continue_handler(unsigned long fid, struct smc_result *res);
void smmu_prepare_donate(enum smmu_sro_stage stage_id,
			 struct smc_result *res);
void smmu_prepare_reclaim(enum smmu_sro_stage stage_id,
			  unsigned long err_code, bool seal_ctx, struct smc_result *res);
int smmu_memory_donate(struct smc_result *res);
void smmu_reclaim_start(unsigned long fid, struct smc_result *res);
void smmu_memory_reclaim(enum smmu_sro_stage stage_id, struct smc_result *res);
void smmu_reclaim_finish(unsigned long fid, struct smc_result *res);

#endif /* SRO_SMMU_H */
