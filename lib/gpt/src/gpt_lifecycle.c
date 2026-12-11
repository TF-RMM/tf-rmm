/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <debug.h>
#include <gpt_private.h>
#include <sro_context.h>

/* Report the saved result once any pending reclaim output has been copied. */
static void gpt_finish(struct sro_context *sro, struct smc_result *res)
{
	assert(sro->gpt_ctx.phase == SRO_GPT_FINAL);
	assert(sro->protocol.expected_fid == SMC_RMI_OP_CONTINUE);
	assert(sro_result_is_terminal(sro->gpt_ctx.final_result));
	assert((sro->addr_list.type != LIST_TYPE_OUTPUT) || (sro->addr_list.count == 0U));
	res->x[0] = sro->gpt_ctx.final_result;
}

/* EL3 has started changing PAS. Subsequent calls must finish the same operation. */
static void gpt_mark_incomplete(struct sro_context *sro)
{
	assert(sro_is_gpt(&sro->protocol));
	assert((sro->gpt_ctx.phase == SRO_GPT_READY) || (sro->gpt_ctx.phase == SRO_GPT_EL3_ACTIVE));
	sro->protocol.can_cancel = false;

	sro->gpt_ctx.phase = SRO_GPT_EL3_ACTIVE;
}

/* EL3 owns the installed table. The final CONTINUE reports success. */
static void gpt_create_installed(struct sro_context *sro)
{
	sro->gpt_ctx.final_result = RMI_SUCCESS;
	sro->protocol.can_cancel = false;
	sro->gpt_ctx.backing_base = 0UL;
	sro->gpt_ctx.phase = SRO_GPT_FINAL;
}

/* Query one PAR at admission. EL3 revalidates the descriptor when changing it. */
static unsigned long gpt_l1_validate_target(unsigned long par_base, unsigned long par_size,
					    bool create)
{
	unsigned long state;
	unsigned long ret = gpt_query_par(par_base, par_size, &state);

	if (ret != RMI_SUCCESS) {
		return ret;
	}

	/* EL3_BLOCK and EL3_TABLE both identify a PAR managed by firmware. */
	if (state <= FIRME_GM_GPT_INFO_EL3_TABLE) {
		return RMI_ERROR_GLOBAL;
	}

	/* CREATE requires a host-managed block and DESTROY requires a host-managed table. */
	if (create == (state == FIRME_GM_GPT_INFO_HOST_TABLE)) {
		return pack_return_code_level_addr(RMI_ERROR_GPT, 0U, par_base);
	}

	return RMI_SUCCESS;
}

/*
 * Save the CREATE result on error or cancellation. If EL3 returns error after
 * accepting the donation, return RMI_INCOMPLETE with RMI_OP_MEM_REQ_RECLAIM
 * to request RMI_OP_MEM_RECLAIM.
 * Otherwise, go straight to the final CONTINUE, which reports the saved
 * result and releases the handle.
 */
static unsigned long gpt_create_unwind(struct sro_context *sro, unsigned long result)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	unsigned long mem_req = (ctx->backing_base != 0UL) ?
				RMI_OP_MEM_REQ_RECLAIM : RMI_OP_MEM_REQ_NONE;

	assert(sro_result_is_terminal(result));
	assert((ctx->phase == SRO_GPT_READY) || (ctx->phase == SRO_GPT_EL3_ACTIVE));
	assert((ctx->phase == SRO_GPT_EL3_ACTIVE) == (ctx->backing_base != 0UL));
	assert(ctx->final_result == SRO_INVALID_RESULT);
	ctx->final_result = result;
	ctx->phase = SRO_GPT_FINAL;
	sro->protocol.can_cancel = false;
	return pack_return_code_incomplete(mem_req, RMI_OP_CANNOT_CANCEL);
}

/*
 * Translate terminal FIRME L1 errors to RMI. CREATE supplies the offered
 * or previously accepted backing PA so NOT_FOUND can identify the donor PAR.
 * DESTROY reports errors against the target PAR and ignores backing.
 * NO_MEMORY and OP_CONFLICT terminate either operation with RMI_BLOCKED.
 */
static unsigned long gpt_l1_error(const struct sro_context *sro,
				  unsigned long status, unsigned long backing)
{
	const struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	bool create = sro->protocol.init_command == SMC_RMI_GPT_L1_CREATE;
	unsigned long donor_par;

	assert(sro_is_gpt(&sro->protocol));

	switch (status) {
	case FIRME_NO_MEMORY:
	case FIRME_OP_CONFLICT:
		return RMI_BLOCKED;
	case FIRME_DENIED:
		if (!create) {
			/*
			 * DESTROY is denied when the target's L1 GPI entries
			 * prevent table removal (FIRME R0184).
			 */
			return pack_return_code_level_addr(RMI_ERROR_GPT, 1U, ctx->par_base);
		}
		return RMI_ERROR_INPUT;
	case FIRME_INVALID_PARAMETERS:
		return RMI_ERROR_INPUT;
	case FIRME_NOT_FOUND:
		if (!create) {
			/* The target table may already be gone when DESTROY resumes. */
			return pack_return_code_level_addr(RMI_ERROR_GPT, 0U, ctx->par_base);
		}
		donor_par = round_down(backing, firme_gpt_par_size(firme_get_gpt_geometry()));
		if (donor_par == ctx->par_base) {
			/* A self-describing table needs no separate donor table (FIRME R0167). */
			ERROR("GPT CREATE: self-describing table 0x%lx in PAR 0x%lx: NOT_FOUND\n",
			      backing, donor_par);
		}
		return pack_return_code_level_addr(RMI_ERROR_GPT, 0U, donor_par);
	case FIRME_ALREADY_EXISTS:
		if (create) {
			/*
			 * The target PAR's L0 descriptor already points to an
			 * L1 table (FIRME R0167).
			 */
			return pack_return_code_level_addr(RMI_ERROR_GPT, 0U, ctx->par_base);
		}
		break;
	case FIRME_NOT_SUPPORTED:
		return RMI_ERROR_NOT_SUPPORTED;
	default:
		break;
	}

	ERROR("GPT %s: unexpected EL3 status %ld, phase %u, target 0x%lx, backing 0x%lx\n",
	      create ? "CREATE" : "DESTROY", (long)status, (unsigned int)ctx->phase,
	      ctx->par_base, backing);
	panic();
}

/* Validate the Host's donation and start FIRME CREATE with the offered backing. */
static void gpt_create_donate(struct sro_context *sro, const struct firme_gpt_geometry *geometry,
			      struct smc_result *res)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	unsigned long backing, result, status;

	result = gpt_prepare_donation(sro, geometry, &backing);
	if ((result == RMI_ERROR_INPUT) || (result == RMI_BUSY)) {
		res->x[0] = result;
		return;
	}

	/*
	 * ERROR_INPUT and BUSY let the Host retry DONATE on the same handle.
	 * Any other validation error ends CREATE, so report it on the final
	 * CONTINUE when the handle is released.
	 */
	if (result != RMI_SUCCESS) {
		res->x[0] = gpt_create_unwind(sro, result);
		return;
	}

	status = rmm_el3_ifc_gpt_l1_create(ctx->par_base, backing);

	switch (status) {
	case FIRME_SUCCESS:
		gpt_create_installed(sro);
		break;
	case FIRME_INCOMPLETE:
		ctx->backing_base = backing;
		gpt_mark_incomplete(sro);
		break;
	case FIRME_BUSY:
		res->x[0] = RMI_BUSY;
		return;

	default:
		result = gpt_l1_error(sro, status, backing);
		res->x[0] = gpt_create_unwind(sro, result);
		return;
	}

	/* Both SUCCESS and INCOMPLETE accept the full donation and require CONTINUE. */
	res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	res->x[1] = firme_gpt_l1_size(geometry) / GRANULE_SIZE;
}

/*
 * Resume the CREATE interrupted in EL3 with the same PAR and zero backing.
 * On terminal failure, return the accepted donation through reclaim.
 */
static void gpt_create_resume(struct sro_context *sro, struct smc_result *res)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	unsigned long result, status;

	assert(ctx->phase == SRO_GPT_EL3_ACTIVE);
	assert(ctx->backing_base != 0UL);

	status = rmm_el3_ifc_gpt_l1_create(ctx->par_base, 0UL);
	switch (status) {
	case FIRME_SUCCESS:
		gpt_create_installed(sro);
		gpt_finish(sro, res);
		return;
	case FIRME_INCOMPLETE:
		res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
		return;
	case FIRME_BUSY:
		res->x[0] = RMI_BUSY;
		return;
	default:
		result = gpt_l1_error(sro, status, ctx->backing_base);
		res->x[0] = gpt_create_unwind(sro, result);
		return;
	}
}

/* Cancel a pending donation, validate the offer or resume an interrupted FIRME CREATE. */
static void gpt_create_continue(struct sro_context *sro, unsigned long fid,
				const struct firme_gpt_geometry *geometry,
				struct smc_result *res)
{
	if (fid == SMC_RMI_OP_CANCEL) {
		assert(sro->gpt_ctx.phase == SRO_GPT_READY);
		assert(sro->gpt_ctx.backing_base == 0UL);
		res->x[0] = gpt_create_unwind(sro, RMI_SUCCESS);
		return;
	}

	if (fid == SMC_RMI_OP_MEM_DONATE) {
		assert(sro->gpt_ctx.phase == SRO_GPT_READY);
		gpt_create_donate(sro, geometry, res);
		return;
	}

	assert(fid == SMC_RMI_OP_CONTINUE);
	gpt_create_resume(sro, res);
}

/* Both lifecycle commands query the target PAR and require the EL3 lifecycle pair. */
static unsigned long gpt_l1_validate_request(unsigned long addr,
					    const struct firme_gpt_geometry *geometry)
{
	if (!firme_gpt_target_valid(addr, geometry)) {
		return RMI_ERROR_INPUT;
	}

	if (!geometry->from_el3 || !firme_supports_gpt_info() ||
	    !firme_supports_l1_gpt_create() || !firme_supports_l1_gpt_destroy()) {
		return RMI_ERROR_GLOBAL;
	}

	return RMI_SUCCESS;
}

/*
 * Run one FIRME DESTROY step for this handle's target and return its RMI result.
 * Only success supplies backing to reclaim. A terminal error on resume
 * completes CONTINUE, which releases the handle.
 */
static unsigned long gpt_destroy_step(struct sro_context *sro,
				     const struct firme_gpt_geometry *geometry)
{
	struct sro_gpt_ctx *ctx = &sro->gpt_ctx;
	unsigned long backing = 0UL;
	unsigned long status;

	assert((ctx->phase == SRO_GPT_READY) || (ctx->phase == SRO_GPT_EL3_ACTIVE));
	assert(ctx->backing_base == 0UL);
	assert(ctx->final_result == SRO_INVALID_RESULT);

	status = rmm_el3_ifc_gpt_l1_destroy(ctx->par_base, &backing);
	switch (status) {
	case FIRME_SUCCESS:
		gpt_destroy_returned(sro, backing, geometry);
		return pack_return_code_incomplete(RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	case FIRME_INCOMPLETE:
		gpt_mark_incomplete(sro);
		return pack_return_code_incomplete(RMI_OP_MEM_REQ_NONE, RMI_OP_CANNOT_CANCEL);
	case FIRME_BUSY:
		return RMI_BUSY;
	default:
		return gpt_l1_error(sro, status, 0UL);
	}
}

/* Only an INCOMPLETE start issues a handle, with the next Host step in the result. */
void gpt_l1_start(unsigned long command, unsigned long addr, struct smc_result *res)
{
	const struct firme_gpt_geometry *geometry = firme_get_gpt_geometry();
	struct sro_context *sro;
	return_code_t rc;
	unsigned long size, ret;
	bool create = command == SMC_RMI_GPT_L1_CREATE;

	assert((command == SMC_RMI_GPT_L1_CREATE) || (command == SMC_RMI_GPT_L1_DESTROY));

	res->x[1] = 0UL;
	res->x[2] = 0UL;

	ret = gpt_l1_validate_request(addr, geometry);

	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	size = firme_gpt_l1_size(geometry);

	/* Each request has its own handle. EL3 arbitrates operations on the same PAR. */
	ret = sro_ctx_reserve(command, create ? size : 0UL, create, true,
			      create ? SMC_RMI_OP_MEM_DONATE : SMC_RMI_OP_CONTINUE);

	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	sro = my_sro_ctx();

	sro->protocol.mem_state = RMI_OP_MEM_UNDELEGATED;
	sro->gpt_ctx.par_base = addr;
	sro->gpt_ctx.phase = SRO_GPT_READY;
	sro->gpt_ctx.final_result = SRO_INVALID_RESULT;

	ret = gpt_l1_validate_target(addr, firme_gpt_par_size(geometry), create);

	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		sro_ctx_release();
		return;
	}

	if (create) {
		res->x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_DONATE, RMI_OP_CAN_CANCEL);
		res->x[1] = sro_ctx_seal();
		res->x[2] = rmi_op_donate_req_encode(size, RMI_OP_MEM_CONTIG,
						     RMI_OP_MEM_UNDELEGATED);
		return;
	}

	/* Only DESTROY reaches this point. CREATE has returned to request backing. */
	res->x[0] = gpt_destroy_step(sro, geometry);
	rc = unpack_return_code(res->x[0]);
	if (rc.status != RMI_INCOMPLETE) {
		/* Even BUSY on the initial call requires a fresh DESTROY. */
		sro_ctx_release();
		return;
	}

	if (rc.data.incomplete.mem == RMI_OP_MEM_REQ_RECLAIM) {
		assert(sro->gpt_ctx.phase == SRO_GPT_FINAL);
		assert(sro->gpt_ctx.final_result == RMI_SUCCESS);
		/* EL3 returned the backing PA. Keep the handle for Host reclaim. */
		sro->protocol.expected_fid = SMC_RMI_OP_MEM_RECLAIM;
	}
	res->x[1] = sro_ctx_seal();
}

/* Advance the attached GPT SRO from its saved phase and return the result in res. */
void gpt_l1_continue(unsigned long fid, struct smc_result *res)
{
	const struct firme_gpt_geometry *geometry = firme_get_gpt_geometry();
	struct sro_context *sro = my_sro_ctx();

	assert(sro != NULL);
	assert(sro_is_gpt(&sro->protocol));

	res->x[1] = 0UL;
	res->x[2] = 0UL;

	if (fid == SMC_RMI_OP_MEM_RECLAIM) {
		gpt_memory_reclaim(sro, geometry, res);
	} else if ((fid == SMC_RMI_OP_CONTINUE) && (sro->gpt_ctx.phase == SRO_GPT_FINAL)) {
		gpt_finish(sro, res);
	} else if (sro->protocol.init_command == SMC_RMI_GPT_L1_CREATE) {
		assert((fid == SMC_RMI_OP_MEM_DONATE) || (fid == SMC_RMI_OP_CONTINUE) ||
		       (fid == SMC_RMI_OP_CANCEL));
		gpt_create_continue(sro, fid, geometry, res);
	} else {
		assert(sro->protocol.init_command == SMC_RMI_GPT_L1_DESTROY);
		assert(fid == SMC_RMI_OP_CONTINUE);
		res->x[0] = gpt_destroy_step(sro, geometry);
	}
}
