/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app.h>
#include <arch.h>
#include <arch_features.h>
#include <buffer.h>
#include <debug.h>
#include <gic.h>
#include <granule.h>
#include <measurement.h>
#include <pcpu_data.h>
#include <planes.h>
#include <psci.h>
#include <realm.h>
#include <rec.h>
#include <s2tt.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>

static void init_rec_sysregs(STRUCT_TYPE sysreg_state *sysregs,
			     unsigned long mpidr)
{
	/* Set non-zero values only */
	sysregs->pp_sysregs.sctlr_el1 = SCTLR_EL1_FLAGS;
	sysregs->pp_sysregs.mdscr_el1 = MDSCR_EL1_TDCC_BIT;
	sysregs->vmpidr_el2 = rec_mpidr_to_mpidr(mpidr) | VMPIDR_EL2_RES1;
	sysregs->cnthctl_el2 = CNTHCTL_EL2_NO_TRAPS;
	sysregs->cptr_el2 = CPTR_EL2_VHE_INIT;
}

/*
 * Starting level of the stage 2 translation
 * lookup to VTCR_EL2.SL0[7:6].
 */
static const unsigned long sl0_val[] = {
	VTCR_SL0_4K_LM1,
	VTCR_SL0_4K_L0,
	VTCR_SL0_4K_L1,
	VTCR_SL0_4K_L2,
	VTCR_SL0_4K_L3
};

static unsigned long realm_vtcr_ps(unsigned long s2oa_limit)
{
	if (s2oa_limit > (UL(1) << 48)) {
		return VTCR_PS_52;
	}

	if (s2oa_limit > (UL(1) << 44)) {
		return VTCR_PS_48;
	}

	if (s2oa_limit > (UL(1) << 42)) {
		return VTCR_PS_44;
	}

	if (s2oa_limit > (UL(1) << 40)) {
		return VTCR_PS_42;
	}

	if (s2oa_limit > (UL(1) << 36)) {
		return VTCR_PS_40;
	}

	if (s2oa_limit > (UL(1) << 32)) {
		return VTCR_PS_36;
	}

	/* Default */
	return VTCR_PS_32;
}

unsigned long realm_vtcr(struct rd *rd)
{
	unsigned long t0sz, sl0;
	unsigned long vtcr = is_feat_vmid16_present() ?
				(VTCR_FLAGS | VTCR_VS) : VTCR_FLAGS;
	int s2_starting_level = realm_rtt_starting_level(rd);
	bool lpa2 = s2tt_lpa2_enabled(&rd->s2_ctx[PRIMARY_S2_CTX_ID]);

	assert(((!lpa2) && (s2_starting_level >= S2TT_MIN_STARTING_LEVEL)) ||
	       ((lpa2) && (s2_starting_level >= S2TT_MIN_STARTING_LEVEL_LPA2)));
	assert(s2_starting_level <= S2TT_PAGE_LEVEL);

	/*
	 * sl_starting_level can be -1, so add an offset to compensate for that
	 * to index sl0_val.
	 */
	sl0 = sl0_val[s2_starting_level + 1];

	t0sz = 64UL - realm_ipa_bits(rd);
	t0sz &= MASK(VTCR_T0SZ);

	vtcr |= t0sz;
	vtcr |= sl0;
	vtcr |= realm_vtcr_ps(rd->s2_ctx[PRIMARY_S2_CTX_ID].s2oa_limit);

	if (lpa2 == true) {
		if (s2_starting_level == -1) {
			vtcr |= VTCR_SL2_4K_LM1;
		}
		vtcr |= VTCR_DS_52BIT;
	}

	/* Enable S2PIE and S2POE */
	if (rd->rtt_s2ap_encoding == S2AP_INDIRECT_ENC) {
		vtcr |= VTCR_S2PIE | VTCR_S2POE;
	}

	return vtcr;
}

static void init_common_sysregs(struct rec *rec, struct rd *rd)
{
	unsigned long mdcr_el2_val = read_mdcr_el2();

	/* Set non-zero values only */
	rec->common_sysregs.hcr_el2 = HCR_EL2_REALM;
	rec->common_sysregs.vtcr_el2 = realm_vtcr(rd);

	/* Control trapping of accesses to PMU registers */
	if (rd->pmu_enabled) {
		mdcr_el2_val &= ~(MDCR_EL2_TPM_BIT | MDCR_EL2_TPMCR_BIT);

		/*
		 * Set MDCR_EL2.HPMN to assign event counters into
		 * the first range
		 */
		mdcr_el2_val &= ~MASK(MDCR_EL2_HPMN);
		mdcr_el2_val |= INPLACE(MDCR_EL2_HPMN, rd->pmu_num_ctrs);
	} else {
		mdcr_el2_val |= (MDCR_EL2_TPM_BIT | MDCR_EL2_TPMCR_BIT);

		/*
		 * Set HPMN to 0 so all counters are in the second
		 * (host-owned) range, making none visible to the
		 * Realm. HPMN=0 requires FEAT_HPMN0.
		 */
		if (is_feat_hpmn0_present()) {
			mdcr_el2_val &= ~MASK(MDCR_EL2_HPMN);
		}
	}

	rec->common_sysregs.mdcr_el2 = mdcr_el2_val;

}

/*
 * Function to initialize sysregs.vttbr_el2 for each plane.
 *
 * This function expects that the aux granules are mapped and initialized.
 */
static void init_vttbr(struct rec *rec, struct rd *rd)
{
	for (unsigned int i = 0U; i < realm_num_planes(rd); i++) {
		struct s2tt_context *s2_ctx = plane_to_s2_context(rd, i);
		bool lpa2 = s2tt_lpa2_enabled(s2_ctx);
		STRUCT_TYPE sysreg_state *sysregs = REC_GET_SYSREGS_FROM_AUX(rec, i);

		sysregs->vttbr_el2 =
			(tr_granule_addr(s2_ctx->g_rtt) & MASK(TTBRx_EL2_BADDR));
		if (lpa2 == true) {
			sysregs->vttbr_el2 =
				TTBRx_EL2_SET_MSB_LPA2((tr_granule_addr(s2_ctx->g_rtt)),
							(sysregs->vttbr_el2));
		}

		sysregs->vttbr_el2 |= INPLACE(VTTBR_EL2_VMID, s2_ctx->vmid);
	}
}

/* Initialize the per-plane system registers stored in donated REC AUX memory. */
static void init_rec_aux_regs(struct rec *rec, struct rd *rd)
{
	void *rec_aux = buffer_rec_aux_granules_map(rec->g_aux, rec->num_rec_aux);

	for (unsigned int i = 0U; i < rec_num_planes(rec); i++) {
		STRUCT_TYPE sysreg_state *sysregs = REC_GET_SYSREGS_FROM_AUX(rec, i);

		init_rec_sysregs(sysregs, rec->mpidr);
	}
	init_vttbr(rec, rd);
	buffer_rec_aux_unmap(rec_aux, rec->num_rec_aux);
}

/* Initialize rec SIMD state */
static void rec_simd_state_init(struct rec *r)
{
	int __unused retval;

	retval = simd_context_init(SIMD_OWNER_REL1, r->aux_data.simd_ctx,
				   &r->realm_info.simd_cfg);
	assert(retval == 0);
}

/* Initialize rec PMU state */
static void rec_pmu_state_init(struct rec *r)
{
	unsigned int num_planes = rec_num_planes(r);

	for (unsigned int i = 0U; i < num_planes; i++) {
		STRUCT_TYPE sysreg_state *sysregs =
			REC_GET_SYSREGS_FROM_AUX(r, i);
		assert(sysregs->pmu != NULL);

		sysregs->pmu->pmcr_el0 = r->realm_info.pmu_enabled ?
					PMCR_EL0_INIT_RESET : PMCR_EL0_INIT;
	}
}

/*
 * Initializes granule pages that are used for attestation heap, PMU and SIMD.
 * As part of initialization this function maps and unmaps the rec aux granules.
 */
static void rec_aux_granules_init(struct rec *r)
{
	void *rec_aux;
	struct rec_aux_data *aux_data;
	int ret;
	struct pmu_state *pmu;
	uintptr_t granule_pas[MAX_REC_AUX_GRANULES];
	size_t granule_pa_count;
	size_t used_aux_pages;
	unsigned int num_planes;

	/* Map auxiliary granules */
	/* coverity[overrun-buffer-val:SUPPRESS] */
	rec_aux = buffer_rec_aux_granules_map_zeroed(r->g_aux, r->num_rec_aux);
	assert(rec_aux != NULL);

	/*
	 * Ensure we have enough aux granules for use by REC:
	 * - REC_PMU_PAGES for PMU state
	 * - REC_SIMD_PAGES for SIMD state
	 * - REC_ATTEST_PAGES for 'rec_attest_data' structure
	 * - REC_SYSREGS_PAGES to store sysregs per plane
	 * - REC_ATTEST_BUFFER_PAGES for attestation buffer
	 */
	assert(r->num_rec_aux >= REC_NUM_PAGES);

	/*
	 * Assign base address for attestation heap, PMU, SIMD, attestation
	 * data, buffer and sysregs.
	 */
	aux_data = &r->aux_data;
	pmu = (struct pmu_state *)rec_aux;
	aux_data->simd_ctx = (struct simd_context *)
		((uintptr_t)pmu + REC_PMU_SIZE);
	aux_data->attest_data = (struct rec_attest_data *)
		((uintptr_t)aux_data->simd_ctx + REC_SIMD_SIZE);
	aux_data->sysregs = (STRUCT_TYPE sysreg_state *)
		((uintptr_t)aux_data->attest_data + REC_ATTEST_SIZE);
	used_aux_pages =
		((uintptr_t)aux_data->sysregs + REC_SYSREGS_SIZE -
			(uintptr_t)rec_aux) / GRANULE_SIZE;

	assert(used_aux_pages < r->num_rec_aux);

	/* Associate the PMU state of each plane with its sysregs structure */
	num_planes = rec_num_planes(r);
	for (unsigned int i = 0U; i < num_planes; i++) {
		aux_data->sysregs[i].pmu = &pmu[i];
	}

	rec_simd_state_init(r);
	rec_pmu_state_init(r);

	/* Use the rest of the aux pages for the app */
	granule_pa_count = r->num_rec_aux - used_aux_pages;

	for (size_t i = 0UL; i < granule_pa_count; ++i) {
		granule_pas[i] = tr_granule_addr(r->g_aux[used_aux_pages + i]);
	}

	ret = app_new_instance(&r->attest_app_data,
		ATTESTATION_APP_ID,
		true, /* reset_on_lfa */
		granule_pas,
		granule_pa_count,
		(void *)(SLOT_BUFFER_BASE_VA +
			(((unsigned long)SLOT_REC_AUX0 + used_aux_pages) * GRANULE_SIZE)),
		0);
	if (ret != 0) {
		panic();
	}

	/* Unmap auxiliary granules */
	buffer_rec_aux_unmap(rec_aux, r->num_rec_aux);
}

void rec_set_pending_op(struct rec *rec, unsigned int pending_op)
{
	/*
	 * Make sure that a pending operation can only be set if there is no
	 * operation pending currently
	 */
	assert((pending_op == REC_PENDING_NONE) || (rec->pending_op == REC_PENDING_NONE));

	rec->pending_op = pending_op;
}

void rec_update_pending_op(struct rec *rec, unsigned int pending_op)
{
	/*
	 * Make sure that a pending operation is already set, and
	 * REC_PENDING_NONE is not being set
	 */
	assert((pending_op != REC_PENDING_NONE) && (rec->pending_op != REC_PENDING_NONE));

	rec->pending_op = pending_op;
}

static unsigned long get_rsi_feature_register_0(struct rd *rd)
{
	unsigned long rsi_feat_reg0 = 0UL;

	if (rd->da_enabled) {
		rsi_feat_reg0 |= INPLACE(RSI_FEATURE_REGISTER_0_DA,
					 RSI_FEATURE_TRUE);
	}

	return rsi_feat_reg0;
}

static bool rec_mpidr_taken(struct mpidr_rec_map *mpidr_rec_map, unsigned long mpidr)
{
	return map_mpidr_to_rec(mpidr_rec_map, mpidr) != NULL;
}

static void rd_add_rec(struct rd *rd, unsigned long mpidr,
			uintptr_t rec_addr, struct rd_aux *rd_aux)
{
	int ret __unused;
	struct rec_map rec_map;

	rec_map.rec = rec_addr;

	ret = sarray_insert_rec_map(&rd_aux->mpidr_rec_map.rec_map_hnd, mpidr, &rec_map);
	assert(ret == 0);

	inc_rd_obj_map_epoch(rd);
}

/*
 * Begin a REC create or destroy SRO and attach it to the current CPU.
 * The caller supplies the mapped REC and RD with both locks held; the locks
 * remain held on return.
 * On success, increment num_rec_sros to block Realm activation until
 * sro_rec_release() completes the operation.
 *
 * Return RMI_SUCCESS on attachment, RMI_ERROR_REALM if the RD reference count
 * would overflow during creation, or RMI_BLOCKED/RMI_BUSY for an unfinished SRO.
 */
static unsigned long sro_rec_begin(struct granule *g_rec, struct rec *rec,
				  struct granule *g_rd, struct rd *rd, bool creating)
{
	unsigned long ret;

	assert(LOCKED(g_rec) && LOCKED(g_rd));

	if (creating && (granule_refcount_read(g_rd) == REFCOUNT_MAX)) {
		return RMI_ERROR_REALM;
	}

	ret = sro_aux_begin(g_rec, &rec->sro,
		creating ? SMC_RMI_REC_CREATE : SMC_RMI_REC_DESTROY);
	if (ret != RMI_SUCCESS) {
		return ret;
	}

	/* Destruction inherits the reference held by the live REC. */
	if (creating) {
		atomic_granule_get(g_rd);
	}

	rec->realm_info.g_rd = g_rd;
	rd->num_rec_sros++;
	return RMI_SUCCESS;
}

/*
 * Finish the REC SRO and update the parent RD's reference and SRO counts.
 * Publish the REC if created; otherwise return its granule to DELEGATED.
 */
void sro_rec_release(bool created)
{
	struct rec *rec = (struct rec *)my_sro_aux_object();
	struct granule *g_rec = my_sro_aux_object()->g_object;
	struct granule *g_rd = rec->realm_info.g_rd;
	struct rd *rd;

	/*
	 * The RD reference and RESERVED SRO keep both granules stable.
	 * The helper enforces lock order without a fresh tracking lookup.
	 */
	granule_lock_two(g_rd, GRANULE_STATE_RD,
			 g_rec, GRANULE_STATE_PARTIAL_SRO);

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd->num_rec_sros != 0U);
	rd->num_rec_sros--;

	/* Undo the MPIDR reservation if creation failed or was cancelled. */
	if (!created && (rec->sro.protocol.init_command == SMC_RMI_REC_CREATE)) {
		struct rd_aux *rd_aux = buffer_rd_aux_granules_map(rd->aux_granules,
							       rd->num_rd_aux);
		int ret __unused;

		/* Release the MPIDR reserved before donation, including on cancellation. */
		ret = sarray_delete_rec_map(&rd_aux->mpidr_rec_map.rec_map_hnd,
					   rec->mpidr, NULL);
		assert(ret == 0);
		inc_rd_obj_map_epoch(rd);
		buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
	}
	/* Finish the SRO and release the REC granule. */
	sro_aux_finish(&rec->sro);
	buffer_unmap(rd);
	/* A successful creation transfers the reference to the completed REC. */
	if (!created) {
		atomic_granule_put_release(g_rd);
	}


	granule_unlock(g_rd);
	if (created) {
		granule_unlock_transition(g_rec, GRANULE_STATE_REC);
	} else {
		granule_unlock_transition_to_delegated(g_rec);
	}
}

/*
 * SRO handle callback for RMI_OP_CONTINUE during RMI_REC_CREATE.
 *
 * This callback is executed after all the necessary memory has been donated.
 * The assigned SRO owns its REC_AUX pages, keeping their fine granules
 * usable during pending tracking transitions. Report the RMI result via @res.
 */
void rec_create_continue(unsigned long fid, struct smc_result *res)
{
	struct granule *g_rec = my_sro_aux_object()->g_object;
	struct rec *rec = (struct rec *)my_sro_aux_object();
	struct granule *g_rd = rec->realm_info.g_rd;
	struct rd *rd;
	unsigned long ret = RMI_SUCCESS;

	assert(fid == SMC_RMI_OP_CONTINUE);
	(void)fid;
	assert(my_sro_aux_object()->total_transferred ==
	       my_sro_aux_object()->requested_aux_granules);

	/* The parent reference pins the RD, and the reserved SRO pins the REC. */
	granule_lock_two(g_rd, GRANULE_STATE_RD,
			 g_rec, GRANULE_STATE_PARTIAL_SRO);

	/* Map the RD granule to access its metadata. */
	rd = buffer_granule_map(g_rd, SLOT_RD);
	if (get_rd_state_locked(rd) != REALM_NEW) {
		ret = RMI_ERROR_REALM;
		goto out;
	}

	/* Map the REC granule to access its metadata. */
	rec = buffer_granule_map(g_rec, SLOT_REC);
	assert(rec->num_rec_aux == my_sro_aux_object()->requested_aux_granules);

	/* Initialize the REC's AUX granules based on the requested AUX granules. */
	for (unsigned int i = 0U; i < rec->num_rec_aux; i++) {
		unsigned long addr = my_sro_aux_object()->aux_granules_pa[i];

		rec->g_aux[i] = tr_addr_to_granule(addr);
		assert(rec->g_aux[i] != NULL);
		assert(granule_unlocked_state(rec->g_aux[i]) == GRANULE_STATE_REC_AUX);
	}

	/* Only RECs created with the RUNNABLE flag contribute their boot parameters to the RIM. */
	if (rec->runnable) {
		struct rmi_rec_params params = {0};
		struct rec_plane *plane = rec_plane_0(rec);

		params.flags = rec->create_flags;
		params.pc = plane->pc;
		for (unsigned int i = 0U; i < REC_CREATE_NR_GPRS; i++) {
			params.gprs[i] = plane->regs[i];
		}
		measurement_rec_params_measure(rd->measurement[RIM_MEASUREMENT_SLOT],
					       rd->algorithm, &params);
	}

	rec->create_flags = 0UL;

	rec_aux_granules_init(rec);
	init_rec_aux_regs(rec, rd);
	buffer_unmap(rec);

out:
	buffer_unmap(rd);
	granule_unlock(g_rec);
	granule_unlock(g_rd);

	if (ret != RMI_SUCCESS) {
		sro_aux_start_reclaim(res, ret);
	} else {
		res->x[0] = RMI_SUCCESS;
		assert(res->x[1] == 0UL);
		assert(res->x[2] == 0UL);
	}
}

/* Initialize Plane 0's boot registers from validated creation parameters. */
static void init_rec_plane_0(struct rec *rec, const struct rmi_rec_params *params)
{
	struct rec_plane *plane = rec_plane_0(rec);

	for (unsigned int i = 0U; i < REC_CREATE_NR_GPRS; i++) {
		plane->regs[i] = params->gprs[i];
	}
	plane->pc = params->pc;
	plane->pstate = SPSR_EL2_MODE_EL1h | SPSR_EL2_nRW_AARCH64 |
			SPSR_EL2_F_BIT | SPSR_EL2_I_BIT | SPSR_EL2_A_BIT | SPSR_EL2_D_BIT;
}

/*
 * Create a REC identified by its address.
 *
 * @rd_addr: The address of the parent RD.
 * @rec_addr: The address of the REC to create.
 * @rec_params_addr: The address of the REC creation parameters from the Host.
 * @res: Pointer to the structure to store the result of the operation.
 *
 * This function validates the REC creation parameters, locks and maps the RD and REC
 * granules, checks for MPIDR conflicts, and initializes the REC's state and auxiliary
 * granules. The caller must check the result in @res to determine success or failure.
 */
void smc_rec_create(unsigned long rd_addr,
		    unsigned long rec_addr,
		    unsigned long rec_params_addr,
		    struct smc_result *res)
{
	struct granule *g_rd, *g_rec;
	struct rec *rec;
	struct rd *rd;
	struct rd_aux *rd_aux;
	struct rmi_rec_params rec_params;
	unsigned long ret;

	/* Validate REC creation parameters from the Host. */
	if (!GRANULE_ALIGNED(rec_params_addr) ||
	    !ns_buffer_read_addr(SLOT_NS, rec_params_addr, 0U,
				 sizeof(rec_params), &rec_params) ||
	    !rec_mpidr_is_valid(rec_params.mpidr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	/* Find and lock the RD and REC granules. */
	ret = tr_find_lock_two_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
					   rec_addr, GRANULE_STATE_DELEGATED, &g_rec);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	/* Map the RD granule for access. */
	rd = buffer_granule_map(g_rd, SLOT_RD);
	if (get_rd_state_locked(rd) != REALM_NEW) {
		ret = RMI_ERROR_REALM;
		goto out;
	}

	/* Map the RD auxiliary granules for access. */
	rd_aux = buffer_rd_aux_granules_map(rd->aux_granules, rd->num_rd_aux);
	/* Check if the requested MPIDR is already taken in the RD auxiliary mapping. */
	if (rec_mpidr_taken(&rd_aux->mpidr_rec_map, rec_params.mpidr)) {
		ret = RMI_ERROR_INPUT;
		goto out_aux;
	}

	/* Map the REC granule for access and zero it. */
	rec = buffer_granule_map_zeroed(g_rec, SLOT_REC);
	/* Begin the REC creation process with the SRO. */
	ret = sro_rec_begin(g_rec, rec, g_rd, rd, true);
	if (ret != RMI_SUCCESS) {
		buffer_unmap(rec);
		goto out_aux;
	}

	rec->g_rec = g_rec;
	rec->mpidr = rec_params.mpidr;

	rec->realm_info.num_aux_planes = rd->num_aux_planes;

	/* REC always boots in PLANE_0_ID plane */
	rec->active_plane_id = PLANE_0_ID;

	rec->num_rec_aux = rd->num_rec_aux;
	/* Initialize the REC pending operation to none. */
	rec_set_pending_op(rec, REC_PENDING_NONE);

	rec->realm_info.primary_s2_ctx = rd->s2_ctx[PRIMARY_S2_CTX_ID];
	rec->realm_info.pmu_enabled = rd->pmu_enabled;
	rec->realm_info.cached_rsi_feature_reg0 = get_rsi_feature_register_0(rd);
	rec->realm_info.pmu_num_ctrs = rd->pmu_num_ctrs;
	rec->realm_info.algorithm = rd->algorithm;
	rec->realm_info.simd_cfg = rd->simd_cfg;
	rec->realm_info.rtt_tree_pp = rd->rtt_tree_pp;
	rec->realm_info.rtt_s2ap_encoding = rd->rtt_s2ap_encoding;
	rec->da_enabled = rd->da_enabled;

	rec->create_flags = rec_params.flags;
	rec->runnable = (rec_params.flags & REC_PARAMS_FLAG_RUNNABLE) != 0UL;
	/* Initialize the REC plane 0 and common system registers. */
	init_rec_plane_0(rec, &rec_params);
	init_common_sysregs(rec, rd);

	/* REALM_NEW and num_rec_sros keep this reservation hidden from running RECs. */
	rd_add_rec(rd, rec->mpidr, rec_addr, rd_aux);
	sro_aux_init_create(&rec->sro, rd->num_rec_aux, res);

	buffer_unmap(rec);
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);

	buffer_unmap(rd);
	granule_unlock(g_rd);

	granule_unlock_transition(g_rec, GRANULE_STATE_PARTIAL_SRO);
	res->x[1] = sro_aux_yield();

	return;
out_aux:
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
out:
	buffer_unmap(rd);
	granule_unlock(g_rec);
	granule_unlock(g_rd);
	res->x[0] = ret;
}

/*
 * Destroy a REC identified by its address.
 *
 * @rec_addr: The address of the REC to destroy.
 * @res: Pointer to the structure to store the result of the operation.
 *
 * This function locks and maps the REC and its parent RD, performs the
 * necessary cleanup, and transitions the REC granule to the PARTIAL_SRO state.
 * The caller must check the result in @res to determine success or failure.
 */
void smc_rec_destroy(unsigned long rec_addr, struct smc_result *res)
{
	struct granule *g_rec, *g_rd;
	struct rec *rec;
	struct rd *rd;
	struct rd_aux *rd_aux;
	int ret __unused;
	unsigned long rd_addr, status;

	/* REC should not be destroyed if refcount != 0 */
	status = tr_find_lock_granule(rec_addr, GRANULE_SIZE,
				  GRANULE_STATE_REC, &g_rec);
	if (status != RMI_SUCCESS) {
		res->x[0] = status;
		return;
	}

	/* Check if the REC has a non-zero reference count */
	if (granule_refcount_read_acquire(g_rec) != 0U) {
		granule_unlock(g_rec);
		res->x[0] = RMI_ERROR_REC;
		return;
	}

	rec = buffer_granule_map(g_rec, SLOT_REC);
	rd_addr = tr_granule_addr(rec->realm_info.g_rd);

	buffer_unmap(rec);
	granule_unlock(g_rec);

	/*
	 * The REC refcount is visible to PSCI as execution state. Keep only
	 * the parent PA across the unlock and look up both granules afresh.
	 */
	status = tr_find_lock_two_fine_granules(rd_addr, GRANULE_STATE_RD, &g_rd,
					       rec_addr, GRANULE_STATE_REC, &g_rec);
	if (status != RMI_SUCCESS) {
		res->x[0] = status;
		return;
	}

	/* REC_ENTER or another lifecycle operation may have won the race. */
	if (granule_refcount_read_acquire(g_rec) != 0U) {
		status = RMI_ERROR_REC;
		goto out_unlock;
	}
	rec = buffer_granule_map(g_rec, SLOT_REC);
	if (rec->realm_info.g_rd != g_rd) {
		status = RMI_ERROR_INPUT;
		goto out_unmap_rec;
	}
	rd = buffer_granule_map(g_rd, SLOT_RD);
	status = sro_rec_begin(g_rec, rec, g_rd, rd, false);
	if (status != RMI_SUCCESS) {
		buffer_unmap(rd);
		goto out_unmap_rec;
	}

	/* Perform REC-specific cleanup, including deleting the attestation app and auxiliary data. */
	(void)attest_app_delete(&rec->attest_app_data);
	sro_aux_init_destroy(&rec->sro, rec->g_aux, rec->num_rec_aux, res);
	rd_aux = buffer_rd_aux_granules_map(rd->aux_granules, rd->num_rd_aux);
	ret = sarray_delete_rec_map(&rd_aux->mpidr_rec_map.rec_map_hnd,
				   rec->mpidr, NULL);
	assert(ret == 0);
	inc_rd_obj_map_epoch(rd);

	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
	buffer_unmap(rd);
	buffer_unmap(rec);

	granule_unlock(g_rd);
	granule_unlock_transition(g_rec, GRANULE_STATE_PARTIAL_SRO);

	res->x[1] = sro_aux_yield();
	return;

out_unmap_rec:
	buffer_unmap(rec);
out_unlock:
	granule_unlock(g_rec);
	granule_unlock(g_rd);
	res->x[0] = status;
}

/*
 * Lock and map a calling REC with a pending PSCI request.
 *
 * On success, return RMI_SUCCESS and populate @calling_rec and
 * @g_calling_rec. The caller must unmap the REC and unlock its Granule.
 * Lookup failures, including encoded tracking errors, are returned unchanged;
 * a busy REC or one without a pending PSCI request returns RMI_ERROR_INPUT.
 */
static unsigned long find_lock_map_psci_calling_rec(
					unsigned long calling_rec_addr,
					struct granule **g_calling_rec,
					struct rec **calling_rec)
{
	struct granule *g_rec;
	struct rec *rec;
	unsigned long ret;

	assert((g_calling_rec != NULL) && (calling_rec != NULL));
	*g_calling_rec = NULL;
	*calling_rec = NULL;

	ret = tr_find_lock_granule(calling_rec_addr, GRANULE_SIZE,
				   GRANULE_STATE_REC, &g_rec);
	if (ret != RMI_SUCCESS) {
		return ret;
	}

	/* Synchronize with REC exit before accessing mutable REC state. */
	if (granule_refcount_read_acquire(g_rec) != 0U) {
		granule_unlock(g_rec);
		return RMI_ERROR_INPUT;
	}

	rec = buffer_granule_map(g_rec, SLOT_REC);
	assert(rec != NULL);

	/* The cached target address is valid only for a pending PSCI request. */
	if (rec->pending_op != REC_PENDING_PSCI_COMPLETE) {
		buffer_unmap(rec);
		granule_unlock(g_rec);
		return RMI_ERROR_INPUT;
	}

	*g_calling_rec = g_rec;
	*calling_rec = rec;
	return RMI_SUCCESS;
}

/*
 * Complete a denied PSCI request when the target REC no longer exists at the
 * address cached by the calling REC.
 */
static unsigned long smc_psci_complete_denied(unsigned long calling_rec_addr)
{
	struct granule *g_calling_rec;
	struct rec *calling_rec;
	unsigned long ret;

	ret = find_lock_map_psci_calling_rec(calling_rec_addr,
					     &g_calling_rec, &calling_rec);
	if (ret != RMI_SUCCESS) {
		return ret;
	}

	ret = psci_complete_denied_request(calling_rec);

	buffer_unmap(calling_rec);
	granule_unlock(g_calling_rec);

	return ret;
}

void smc_psci_complete(unsigned long calling_rec_addr,
		       unsigned long status,
		       struct smc_result *res)
{
	struct granule *g_calling_rec, *g_target_rec;
	struct rec  *calling_rec, *target_rec;
	unsigned long target_rec_addr;
	unsigned long ret;
	void *target_rec_aux;

	if (!GRANULE_ALIGNED(calling_rec_addr)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	ret = find_lock_map_psci_calling_rec(calling_rec_addr,
					     &g_calling_rec, &calling_rec);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	target_rec_addr = calling_rec->target_rec_addr;

	buffer_unmap(calling_rec);
	granule_unlock(g_calling_rec);

	ret = tr_find_lock_two_fine_granules(calling_rec_addr,
					GRANULE_STATE_REC,
					&g_calling_rec,
					target_rec_addr,
					GRANULE_STATE_REC,
					&g_target_rec);
	if (ret != RMI_SUCCESS) {
		/* Only a missing target permits completing denial without its REC. */
		res->x[0] = ((status == PSCI_RETURN_DENIED) &&
			      (ret == RMI_ERROR_INPUT)) ?
				smc_psci_complete_denied(calling_rec_addr) :
				ret;
		return;
	}

	/*
	 * The access to a REC from RMI_REC_ENTER is only protected by the
	 * reference counter. Here, we may access the volatile (non constant)
	 * members of REC structure (such as rec->running) only if the counter
	 * is zero.
	 *
	 * This check is needed again here because rec lock is released and
	 * locked again and REC could have started running in that window.
	 */
	if (granule_refcount_read_acquire(g_calling_rec) != 0U) {
		/*
		 * The `calling` REC is running on another PE and therefore it
		 * may not have a pending PSCI request.
		 */
		ret = RMI_ERROR_INPUT;
		goto out_unlock;
	}

	calling_rec = buffer_granule_map(g_calling_rec, SLOT_REC);
	assert(calling_rec != NULL);

	target_rec = buffer_granule_map(g_target_rec, SLOT_REC2);
	assert(target_rec != NULL);

	/*
	 * The cached target address may have been reused while the calling REC
	 * lock was released, so confirm that this is still the requested REC.
	 */
	if (!psci_target_rec_matches(calling_rec, target_rec)) {
		ret = (status == PSCI_RETURN_DENIED) ?
			psci_complete_denied_request(calling_rec) : RMI_ERROR_INPUT;
		goto out_unmap_recs;
	}

	/* Reuse the REC_AUX slots for mapping Aux granules for target REC */
	target_rec_aux = buffer_rec_aux_granules_map(target_rec->g_aux,
						     target_rec->num_rec_aux);

	ret = psci_complete_request(calling_rec, target_rec, status);
	buffer_rec_aux_unmap(target_rec_aux, target_rec->num_rec_aux);

out_unmap_recs:
	buffer_unmap(target_rec);
	buffer_unmap(calling_rec);
out_unlock:
	granule_unlock(g_calling_rec);
	granule_unlock(g_target_rec);

	res->x[0] = ret;
}
