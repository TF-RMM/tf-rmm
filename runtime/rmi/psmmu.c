/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 */

#include <buffer.h>
#include <debug.h>
#include <feature.h>
#include <psmmu.h>
#include <smmuv3_psmmu.h>
#include <sro_context.h>
#include <sro_smmu.h>
#include <status.h>
#include <string.h>
#include <xlat_defs.h>

/*
 * Return PSMMU information.
 *
 * Parameters:
 *   psmmu_ptr	- Physical address of PSMMU identified by the base physical address of
 *		  SMMUv3_PAGE_0 for the Non-secure SMMU instance.
 *   info_ptr	- Physical address of PSMMU info structure.
 *   res	- Pointer to a structure where the command result will be stored.
 *
 * Return:
 *		- Command result.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_psmmu_info(unsigned long psmmu_ptr, unsigned long info_ptr,
		    struct smc_result *res)
{
	struct rmi_psmmu_info info = { 0 };
	struct smmuv3_dev *smmu;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	smmu = smmuv3_psmmu_find(psmmu_ptr);
	if (smmu == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (!GRANULE_ALIGNED(info_ptr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	smmuv3_psmmu_get_info(smmu, &info);

	if (!ns_buffer_write_addr(SLOT_NS, info_ptr, 0U,
				  sizeof(info), &info)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	res->x[0] = RMI_SUCCESS;
}

/* Begin an Object-bound SRO while holding the PSMMU lock. */
static unsigned long psmmu_sro_begin(struct smmuv3_dev *smmu, unsigned long psmmu_ptr,
				     unsigned long command,
				     unsigned long transfer, const struct psmmu_params *params)
{
	bool activating = command == SMC_RMI_PSMMU_ACTIVATE;
	bool l2 = (command == SMC_RMI_PSMMU_ST_L2_CREATE) ||
		  (command == SMC_RMI_PSMMU_ST_L2_DESTROY);
	bool donating = activating || (command == SMC_RMI_PSMMU_ST_L2_CREATE);
	unsigned int expected = activating ? PSMMU_INACTIVE : PSMMU_ACTIVE;
	unsigned int state;
	struct sro_smmu_object *object;
	unsigned long ret = RMI_ERROR_INPUT;

	assert(activating || (command == SMC_RMI_PSMMU_DEACTIVATE) || l2);
	object = smmuv3_psmmu_sro_lock(smmu, &state);
	/* A sealed operation awaits the host. A reserved one belongs to a CPU. */
	if (sro_object_is_incomplete(&object->binding)) {
		ret = (object->protocol.state == SRO_STATE_SEALED) ? RMI_BLOCKED : RMI_BUSY;
		goto out;
	}
	if (state != expected) {
		goto out;
	}
	/* A rejected activation must not replace a running operation's parameters. */
	if (activating && !smmuv3_psmmu_validate_params(smmu, params)) {
		goto out;
	}
	assert((psmmu_ptr & ~MASK(SRO_OBJECT_HANDLE_PA)) == 0UL);

	/* Store the handle plus one so zero denotes an unbound PSMMU. */
	(void)memset(object, 0, sizeof(*object));
	object->binding.handle_plus_one = (SRO_OBJECT_HANDLE_FLAG_BIT | psmmu_ptr |
		INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_PSMMU)) + 1UL;
	object->ctx.smmu_ptr = smmu;
	object->ctx.sid = UL(-1);

	/* Attach the SRO to this CPU and set up the first memory transfer. */
	sro_ctx_begin_smmu(object, command);
	object->protocol.transfer_req = transfer;
	object->protocol.is_contig = true;
	object->protocol.expected_fid = donating ?
		SMC_RMI_OP_MEM_DONATE : SMC_RMI_OP_MEM_RECLAIM;

	ret = RMI_SUCCESS;
	/* L2 operations keep the hardware active while holding the SRO binding. */
	if (!l2) {
		state = PSMMU_BUSY;
	}
out:
	smmuv3_psmmu_sro_unlock(smmu, state);
	return ret;
}

/*
 * Activate a PSMMU.
 *
 * Parameters:
 *   psmmu_ptr	- Physical address of PSMMU identified by the base physical address of
 *		  SMMUv3_PAGE_0 for the Non-secure SMMU instance.
 *   params_ptr	- Granule-aligned Non-secure physical address of PSMMU parameters.
 *   res	- Receives the command result and any memory donation request.
 *
 * Store parameters under the inactive PSMMU's lock before binding the
 * activation SRO. The SRO retains ownership across returns to the Host.
 *
 * Returns RMI_INCOMPLETE through @res when donations are required, or the
 * applicable RMI error when validation or resource allocation fails.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_psmmu_activate(unsigned long psmmu_ptr, unsigned long params_ptr,
			struct smc_result *res)
{
	struct psmmu_params params;
	struct smmuv3_dev *smmu;
	struct sro_smmu_ctx *ctx;
	unsigned long cmdq_grans, evtq_grans, l1st_grans;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}
	if (!GRANULE_ALIGNED(params_ptr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	smmu = smmuv3_psmmu_find(psmmu_ptr);
	if (smmu == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (!ns_buffer_read_addr(SLOT_NS, params_ptr, 0U,
				sizeof(struct psmmu_params), &params)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Calculate the number of granules required for CMDQ, EVTQ
	 * and the L1 Stream Table.
	 */
	cmdq_grans = smmuv3_psmmu_cmdq_alloc_size(smmu) / GRANULE_SIZE;
	evtq_grans = smmuv3_psmmu_evtq_alloc_size(smmu) / GRANULE_SIZE;
	l1st_grans = smmuv3_psmmu_strtab_size(smmu) / GRANULE_SIZE;

	/*
	 * Reserve an SRO context handle.
	 * The donation phase can be cancelled.
	 * The requested memory is contiguous.
	 */
	/* coverity[uninit_use_in_call:SUPPRESS] */
	ret = psmmu_sro_begin(smmu, psmmu_ptr, SMC_RMI_PSMMU_ACTIVATE,
			      l1st_grans * GRANULE_SIZE, &params);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	ctx = sro_ctx_smmu();

	/* Prepare memory donation ranges */

	/* L1 Stream Table */
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_L1_ST].requested = l1st_grans;
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_L1_ST].contig =
									RMI_OP_MEM_CONTIG;
	/* Command queue */
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_CMDQ].requested = cmdq_grans;
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_CMDQ].contig =
									RMI_OP_MEM_CONTIG;
	/* Event queue */
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_EVTQ].requested = evtq_grans;
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_EVTQ].contig =
									RMI_OP_MEM_CONTIG;
	smmu_prepare_donate(SRO_ACTIVATE_START, res);
}

/**************************************************************************
 * Set of handler callbacks for RMI_PSMMU_ACTIVATE.
 *
 * The following set of functions implement a state machine for
 * RMI_PSMMU_ACTIVATE and SRO support.
 **************************************************************************/
/*
 * SRO handle callback for RMI_OP_MEM_DONATE during RMI_PSMMU_ACTIVATE.
 */
void psmmu_activate_start(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	unsigned int range_idx;
	int ret;

	/* Validate that this was invoked from RMI_OP_MEM_DONATE */
	assert(fid == SMC_RMI_OP_MEM_DONATE);

	ret = smmu_memory_donate(res);
	if (ret == 0) {
		/* Empty donation; request more memory from the host */
		return;
	}

	if (ret < 0) {
		/*
		 * The command failed, so request the host to reclaim
		 * the donated memory and return.
		 */
		smmu_prepare_reclaim(SRO_RECLAIM_START,
				     ctx->ret_err, false, res);
		return;
	}

	/* Index of the range to donate */
	range_idx = ctx->range_idx;

	if (++range_idx < (unsigned int)PSMMU_MEM_RANGE_NUM) {
		/* Next memory range */
		unsigned long requested = ctx->smmu_range[range_idx].requested;
		unsigned long contig = ctx->smmu_range[range_idx].contig;

		ctx->range_idx = range_idx;

		/* Initialize the SRO context for the next interation */
		ctx->requested = requested;
		ctx->transferred = 0UL;

		/* RmiResult with RmiResultDataIncomplete */
		res->x[0] = pack_return_code_incomplete(
				RMI_OP_MEM_REQ_DONATE, SRO_CAN_CANCEL_FLAG(my_sro_protocol()));

		/* RmiOpMemDonateReq */
		res->x[2] = rmi_op_donate_req_encode(
					requested * GRANULE_SIZE,
					contig,
					RMI_OP_MEM_DELEGATED);
		return;
	}

	/* Setup the callback for the next stage */
	ctx->cb_id = (unsigned int)SRO_ACTIVATE_FINISH;

	/* RmiResult with RmiResultDataIncomplete */
	res->x[0] = pack_return_code_incomplete(
			RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	res->x[2] = 0UL;
}

/*
 * SRO handle callback for SMC_RMI_OP_CONTINUE during RMI_PSMMU_ACTIVATE.
 */
void psmmu_activate_finish(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	struct smmuv3_dev *smmu;
	int ret;

	/* Validate that this was invoked from RMI_OP_CONTINUE */
	assert(fid == SMC_RMI_OP_CONTINUE);

	smmu = ctx->smmu_ptr;
	assert(smmu != NULL);

	res->x[2] = 0UL;

	ret = smmuv3_psmmu_register_st_l1(smmu,
			ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_L1_ST].base);
	if (ret != 0) {
		goto unmap_reclaim;
	}

	ret = smmuv3_psmmu_register_queues(smmu,
			ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_CMDQ].base,
			ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_EVTQ].base);
	if (ret != 0) {
		goto unmap_reclaim;
	}

	/*
	 * Initialize and enable the SMMUv3 device.
	 * Terminal SRO release will publish PSMMU_ACTIVE.
	 */
	ret = smmuv3_psmmu_activate(smmu);
	if (ret == 0) {
		res->x[0] = RMI_SUCCESS;
		return;
	}

unmap_reclaim:
	smmuv3_psmmu_unmap(smmu);
	smmu_prepare_reclaim(SRO_RECLAIM_START, RMI_ERROR_INPUT, false, res);
}

/*
 * Deactivate a PSMMU.
 *
 * Parameters:
 *   psmmu_ptr	- Physical address of PSMMU identified by the base physical address of
 *		  SMMUv3_PAGE_0 for the Non-secure SMMU instance.
 *
 * Return:
 *		- Command result.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_psmmu_deactivate(unsigned long psmmu_ptr, struct smc_result *res)
{
	struct smmuv3_dev *smmu;
	struct sro_smmu_ctx *ctx;
	uintptr_t bases[SRO_SMMU_RANGES];
	unsigned long sizes[SRO_SMMU_RANGES];
	unsigned long total = 0UL;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	smmu = smmuv3_psmmu_find(psmmu_ptr);
	if (smmu == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Reserve an SRO context handle.
	 * The operaton cannot be cancelled.
	 */
	ret = psmmu_sro_begin(smmu, psmmu_ptr, SMC_RMI_PSMMU_DEACTIVATE, 0UL, NULL);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	if (smmuv3_psmmu_deactivate(smmu) != 0) {
		sro_smmu_release(RMI_ERROR_INPUT);
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	ctx = sro_ctx_smmu();

	/*
	 * Retrieve the base PA and size of each donated range from the
	 * driver. memory_reclaim() will reconstruct individual granule
	 * PAs from these ranges.
	 */
	smmuv3_psmmu_get_donated(smmu, bases, sizes);

	for (unsigned int i = 0U; i < (unsigned int)PSMMU_MEM_RANGE_NUM; i++) {
		ctx->smmu_range[i].base = bases[i];
		ctx->smmu_range[i].requested = sizes[i];
		total += sizes[i];
	}

	/* Set contig flags for reclaim path */
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_L1_ST].contig =
								RMI_OP_MEM_CONTIG;
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_CMDQ].contig =
								RMI_OP_MEM_CONTIG;
	ctx->smmu_range[(unsigned int)PSMMU_MEM_RANGE_EVTQ].contig =
								RMI_OP_MEM_CONTIG;

	ctx->total_transferred = total;
	ctx->range_idx = (unsigned int)PSMMU_MEM_RANGE_NUM - 1U;

	smmu_prepare_reclaim(SRO_DEACTIVATE_START, RMI_SUCCESS, true, res);
}

/**************************************************************************
 * Set of handler callbacks for RMI_PSMMU_DEACTIVATE.
 *
 * The following set of functions implement a state machine for
 * RMI_PSMMU_DEACTIVATE and SRO support.
 **************************************************************************/
/*
 * SRO handle callback for SMC_RMI_OP_MEM_RECLAIM during RMI_PSMMU_DEACTIVATE.
 */
void psmmu_deactivate_start(unsigned long fid, struct smc_result *res)
{
	(void)fid;

	assert(fid == SMC_RMI_OP_MEM_RECLAIM);
	smmu_memory_reclaim(SRO_DEACTIVATE_FINISH, res);
}

/*
 * SRO handle callback for SMC_RMI_OP_CONTINUE during RMI_PSMMU_DEACTIVATE.
 */
void psmmu_deactivate_finish(unsigned long fid, struct smc_result *res)
{
	(void)fid;

	/* Validate that this was invoked from RMI_OP_CONTINUE */
	assert(fid == SMC_RMI_OP_CONTINUE);
	res->x[0] = RMI_SUCCESS;
}

/*
 * Create a PSMMU Level 2 Stream Table.
 *
 * Parameters:
 *   psmmu_ptr	- Physical address of PSMMU identified by the base physical address of
 *		  SMMUv3_PAGE_0 for the Non-secure SMMU instance.
 *   sid	- Base of StreamID range described by the Level 2 Stream Table.
 *
 * Return:
 *		- Command result.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_psmmu_st_l2_create(unsigned long psmmu_ptr, unsigned long sid,
				struct smc_result *res)
{
	struct smmuv3_dev *smmu;
	struct sro_smmu_ctx *ctx;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	smmu = smmuv3_psmmu_find(psmmu_ptr);
	if (smmu == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (!smmuv3_psmmu_validate_sid(smmu, sid)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/*
	 * Reserve an SRO context handle.
	 * The donation phase can be cancelled.
	 * The requested memory is contiguous.
	 */
	ret = psmmu_sro_begin(smmu, psmmu_ptr, SMC_RMI_PSMMU_ST_L2_CREATE,
			      GRANULE_SIZE, NULL);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	ctx = sro_ctx_smmu();

	ctx->sid = sid;

	/* Prepare memory donation block for L2 Stream Table */
	ctx->smmu_range[0].requested = 1UL;
	ctx->smmu_range[0].contig = RMI_OP_MEM_CONTIG;

	smmu_prepare_donate(SRO_CREATE_L2_START, res);
}

/**************************************************************************
 * Set of handler callbacks for RMI_PSMMU_CREATE_ST_L2.
 *
 * The following set of functions implement a state machine for
 * RMI_PSMMU_CREATE_ST_L2 and SRO support.
 **************************************************************************/
/*
 * SRO handle callback for RMI_OP_MEM_DONATE during RMI_PSMMU_CREATE_ST_L2.
 */
void psmmu_create_l2_start(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	int ret;

	/* Validate that this was invoked from RMI_OP_MEM_DONATE */
	assert(fid == SMC_RMI_OP_MEM_DONATE);

	ret = smmu_memory_donate(res);
	if (ret == 0) {
		/* Empty donation; request more memory from the host */
		return;
	}

	/* Return an error if memory donation fails */
	if (ret < 0) {
		/*
		 * smmu_memory_donate() has recorded the error in smmu_ctx.ret_err.
		 * Setup the callback for the next stage.
		 * There is nothing to reclaim, exit command with an error.
		 */
		ctx->cb_id = (unsigned int)SRO_RECLAIM_FINISH;
		res->x[1] = 0UL;
	} else {
		/* Setup the callback for the next stage */
		ctx->cb_id = (unsigned int)SRO_CREATE_L2_FINISH;
	}

	/* RmiResult with RmiResultDataIncomplete */
	res->x[0] = pack_return_code_incomplete(
			RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	res->x[2] = 0UL;
}

/*
 * SRO handle callback for RMI_OP_CONTINUE during RMI_PSMMU_ST_L2_CREATE.
 *
 * This callback is executed after all the necessary memory has been donated.
 */
void psmmu_create_l2_finish(unsigned long fid, struct smc_result *res)
{
	(void)fid;
	struct sro_smmu_ctx *ctx = sro_ctx_smmu();
	struct smmuv3_dev *smmu;
	unsigned long sid, ret;

	/* Validate that this was invoked from RMI_OP_CONTINUE */
	assert(fid == SMC_RMI_OP_CONTINUE);

	smmu = ctx->smmu_ptr;
	assert(smmu != NULL);

	sid = ctx->sid;

	ret = smmuv3_psmmu_register_st_l2(smmu, sid, ctx->smmu_range[0].base);
	if (ret == RMI_SUCCESS) {
		/* Finish the command with SUCCESS */
		res->x[0] = RMI_SUCCESS;
		return;
	}

	/*
	 * The command failed, so request the host to reclaim
	 * the donated memory and return.
	 */
	smmu_prepare_reclaim(SRO_RECLAIM_START, ret, false, res);
}

/*
 * Destroy a PSMMU Level 2 Stream Table.
 *
 * Parameters:
 *   psmmu_ptr	- Physical address of PSMMU identified by the base physical address of
 *		  SMMUv3_PAGE_0 for the Non-secure SMMU instance.
 *   sid	- Base of StreamID range described by the Level 2 Stream Table.
 *
 * Return:
 *		- Command result.
 */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_psmmu_st_l2_destroy(unsigned long psmmu_ptr, unsigned long sid,
				struct smc_result *res)
{
	struct smmuv3_dev *smmu;
	struct sro_smmu_ctx *ctx;
	uintptr_t l2tab_pa;
	unsigned long ret;

	if (!is_rmi_feat_da_enabled()) {
		res->x[0] = RMI_ERROR_NOT_SUPPORTED;
		return;
	}

	smmu = smmuv3_psmmu_find(psmmu_ptr);
	if (smmu == NULL) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	if (!smmuv3_psmmu_validate_sid(smmu, sid)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}
	/*
	 * Reserve an SRO context handle.
	 * The operaton cannot be cancelled.
	 */
	ret = psmmu_sro_begin(smmu, psmmu_ptr, SMC_RMI_PSMMU_ST_L2_DESTROY,
			      0UL, NULL);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	ret = smmuv3_psmmu_release_st_l2(smmu, sid, &l2tab_pa);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		sro_smmu_release(ret);
		return;
	}

	ctx = sro_ctx_smmu();

	ctx->sid = sid;
	ctx->smmu_range[0].requested = 1UL;
	ctx->smmu_range[0].base = l2tab_pa;
	ctx->range_idx = 0U;
	ctx->total_transferred = 1UL;

	smmu_prepare_reclaim(SRO_DESTROY_L2_START, RMI_SUCCESS, true, res);
}

/**************************************************************************
 * Set of handler callbacks for RMI_PSMMU_DESTROY_ST_L2.
 *
 * The following set of functions implement a state machine for
 * RMI_PSMMU_DESTROY_ST_L2 with SRO support.
 **************************************************************************/
/*
 * SRO handle callback for RMI_OP_MEM_RECLAIM.
 */
void psmmu_destroy_l2_start(unsigned long fid, struct smc_result *res)
{
	(void)fid;

	assert(fid == SMC_RMI_OP_MEM_RECLAIM);
	smmu_memory_reclaim(SRO_DESTROY_L2_FINISH, res);
}

/*
 * SRO handle callback for RMI_OP_CONTINUE during RMI_PSMMU_ST_L2_DESTROY.
 *
 * This callback is executed after all the necessary memory has been reclaimed.
 */
void psmmu_destroy_l2_finish(unsigned long fid, struct smc_result *res)
{
	(void)fid;

	/* Validate that this was invoked from RMI_OP_CONTINUE */
	assert(fid == SMC_RMI_OP_CONTINUE);
	res->x[0] = RMI_SUCCESS;
}
