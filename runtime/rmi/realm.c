/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch_features.h>
#include <assert.h>
#include <buffer.h>
#include <debug.h>
#include <feature.h>
#include <glob_data.h>
#include <granule.h>
#include <measurement.h>
#include <mec.h>
#include <random_app.h>
#include <realm.h>
#include <s2tt.h>
#include <s2tt_ap.h>
#include <simd.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <sro.h>
#include <sro_context.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <utils_def.h>
#include <vmid.h>

#define RMI_FEATURE_MIN_IPA_BITS	PARANGE_WIDTH_32BITS

static unsigned int realm_num_aux_granules(void)
{
	/*
	 * TODO: Make this more fine grained based on the actual maximums
	 * provided in realm create params
	 */
	return MAX_RD_AUX_GRANULES;
}

void smc_realm_activate(unsigned long rd_addr, struct smc_result *res)
{
	struct rd *rd;
	struct granule *g_rd;
	unsigned long ret;

	ret = tr_find_lock_granule(rd_addr, GRANULE_SIZE,
				   GRANULE_STATE_RD, &g_rd);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	if (get_rd_state_locked(rd) != REALM_NEW) {
		ret = RMI_ERROR_REALM;
	} else if (rd->num_rec_sros != 0U) {
		ret = RMI_BLOCKED;
	} else {
		set_rd_state(rd, REALM_ACTIVE);
		ret = RMI_SUCCESS;
	}
	buffer_unmap(rd);

	granule_unlock(g_rd);

	res->x[0] = ret;
}

static bool get_realm_params(struct rmi_realm_params *realm_params,
				unsigned long realm_params_addr)
{
	if (!GRANULE_ALIGNED(realm_params_addr)) {
		return false;
	}

	return ns_buffer_read_addr(SLOT_NS, realm_params_addr, 0U,
			      sizeof(*realm_params), realm_params);
}

/*
 * See the library pseudocode
 * aarch64/translation/vmsa_faults/AArch64.S2InconsistentSL on which this is
 * modeled.
 */
static bool s2_inconsistent_sl(unsigned int ipa_bits, int sl, bool lpa2)
{
	unsigned int levels = (unsigned int)(S2TT_PAGE_LEVEL - sl);
	unsigned int sl_min_ipa_bits, sl_max_ipa_bits;

	sl_min_ipa_bits = (levels * S2TTE_STRIDE) + GRANULE_SHIFT + 1U;

	/*
	 * The stride for level -1 is only four bits, and we cannot have
	 * concatenated tables at this level, so adjust sl_max_ipa_bits
	 * accordingly.
	 */
	if ((sl == S2TT_MIN_STARTING_LEVEL_LPA2) && (lpa2 == true)) {
		sl_max_ipa_bits = sl_min_ipa_bits + (S2TTE_STRIDE_LM1 - 1U);
	} else {
		sl_max_ipa_bits = sl_min_ipa_bits + (S2TTE_STRIDE - 1U);
	}

	/*
	 * The maximum number of concatenated tables is 16,
	 * hence we are adding 4 to the 'sl_max_ipa_bits' for sl > 0 or
	 * sl == 0 when FEAT_LPA2 is enabled.
	 */
	if ((sl > 0) || ((sl == 0) && (lpa2 == true))) {
		sl_max_ipa_bits += 4U;
	}

	return ((ipa_bits < sl_min_ipa_bits) || (ipa_bits > sl_max_ipa_bits));
}

static bool validate_ipa_bits_and_sl(unsigned int ipa_bits, long sl,
				     unsigned long feat_reg0,
				     unsigned long s2oa_limit)
{
	long min_starting_level;
	unsigned int max_ipa_bits;
	bool lpa2 = s2tt_lpa2_required(ipa_bits, s2oa_limit);

	if (lpa2 &&
	    (EXTRACT(RMI_FEATURE_REGISTER_0_LPA2, feat_reg0) ==
	     RMI_FEATURE_FALSE)) {
		return false;
	}

	max_ipa_bits = (lpa2) ? S2TT_MAX_IPA_BITS_LPA2 : S2TT_MAX_IPA_BITS;

	/* cppcheck-suppress misra-c2012-10.6 */
	min_starting_level = (lpa2 == true) ?
				S2TT_MIN_STARTING_LEVEL_LPA2 : S2TT_MIN_STARTING_LEVEL;

	if ((ipa_bits < S2TT_MIN_IPA_BITS) || (ipa_bits > max_ipa_bits)) {
		return false;
	}

	if ((sl < min_starting_level) || (sl > S2TT_PAGE_LEVEL)) {
		return false;
	}

	/*
	 * We assume ARMv8.4-TTST is supported with RME so the only SL
	 * configuration we need to check with 4K granules is SL == 0 following
	 * the library pseudocode aarch64/translation/vmsa_faults/AArch64.S2InvalidSL.
	 *
	 * Note that this only checks invalid SL values against the properties
	 * of the hardware platform, other misconfigurations between IPA size
	 * and SL is checked in s2_inconsistent_sl.
	 */
	if ((sl == 0L) && (arch_feat_get_pa_width() < 44U)) {
		return false;
	}

	return !s2_inconsistent_sl(ipa_bits, (int)sl, lpa2);
}

/*
 * Calculate the number of s2 root translation tables needed given the
 * starting level and the IPA size in bits. This function assumes that
 * the 'sl' and 'ipa_bits' are consistent with each other and 'ipa_bits'
 * is within architectural boundaries.
 */
static unsigned int s2_num_root_rtts(unsigned int ipa_bits, int sl)
{
	unsigned int levels = (unsigned int)(S2TT_PAGE_LEVEL - sl);
	unsigned int sl_ipa_bits;

	/* First calculate how many bits can be resolved without concatenation */
	sl_ipa_bits = (levels * S2TTE_STRIDE) /* Bits resolved by table walk without SL */
		      + GRANULE_SHIFT	      /* Bits directly mapped to OA */
		      + S2TTE_STRIDE;	      /* Bits resolved by single SL */

	/*
	 * If 'sl' were < 0, sl_ipa_bits would already be at least >= than
	 * 'ipa_bits' as the latter is assumed to be within boundary limits.
	 * This will make the check below pass and return 1U as the number of
	 * s2 root tables, which is the only valid value for a start level < 0.
	 */
	if ((sl_ipa_bits >= ipa_bits)) {
		return U(1);
	}

	return (U(1) << (ipa_bits - sl_ipa_bits));
}

/*
 * Initialize the starting level of stage 2 translation tables.
 *
 * The protected half of the IPA space is initialized to
 * unassigned_empty type of s2tte.
 * The unprotected half of the IPA space is initialized to
 * unassigned_ns type of s2tte.
 * The remaining entries are not initialized.
 */
static void init_s2_starting_level(struct rd *rd, unsigned int rtt_index)
{
	unsigned long current_ipa = 0U;
	struct s2tt_context *s2tt_ctx = &rd->s2_ctx[rtt_index];
	struct granule *g_rtt = s2tt_ctx->g_rtt;
	unsigned int num_root_rtts;
	unsigned int s2ttes_per_s2tt = (unsigned int)(
		(s2tt_ctx->s2_starting_level == S2TT_MIN_STARTING_LEVEL_LPA2) ?
			S2TTES_PER_S2TT_LM1 : S2TTES_PER_S2TT);
	unsigned int levels = (unsigned int)(S2TT_PAGE_LEVEL -
						s2tt_ctx->s2_starting_level);
	/*
	 * The size of the IPA space that is covered by one S2TTE at
	 * the starting level.
	 */
	unsigned long sl_entry_map_size =
			(UL(1)) << U(U(levels * S2TTE_STRIDE) + U(GRANULE_SHIFT));

	num_root_rtts = s2tt_ctx->num_root_rtts;
	for (unsigned int rtt = 0U; rtt < num_root_rtts; rtt++) {
		unsigned long *s2tt = buffer_granule_mecid_map_zeroed(g_rtt, SLOT_RTT,
						s2tt_ctx->mecid);

		assert(s2tt != NULL);

		for (unsigned int rtte = 0U; rtte < s2ttes_per_s2tt; rtte++) {
			if (addr_in_par(rd, current_ipa)) {
				s2tt[rtte] = s2tte_create_unassigned_empty(s2tt_ctx,
						s2tte_update_prot_ap(s2tt_ctx, 0UL,
							S2TTE_DEF_BASE_PERM_IDX,
							S2TTE_DEF_PROT_OVERLAY_IDX));
			} else {
				/*
				 * Initialize the entry with an unassigned ns
				 * descriptor. Note that the @s2tte_ap argument
				 * of s2tte_create_unassigned_ns() is not used.
				 */
				s2tt[rtte] = s2tte_create_unassigned_ns(UNUSED_PTR,
									UNUSED_UL);
			}

			current_ipa += sl_entry_map_size;
			if (current_ipa == realm_ipa_size(rd)) {
				buffer_unmap(s2tt);
				return;
			}

		}
		buffer_unmap(s2tt);
		g_rtt++;
	}

	/*
	 * We have come to the end of starting level s2tts but we haven't
	 * reached the ipa size.
	 */
	assert(false);
}

static void free_vmids(unsigned short *vmid_list, unsigned int vmid_cnt)
{
	for (unsigned int i = 0U; i < vmid_cnt; i++) {
		vmid_free(vmid_list[i]);
	}
}

/*
 * Validate realm params.
 */
static bool validate_realm_params(struct rmi_realm_params *p,
				  unsigned int *n_vmids,
				  unsigned int *n_rtts,
				  bool *rtt_tree_pp,
				  unsigned long *rtt_base,
				  unsigned long *ats_plane,
				  unsigned int *mec_policy,
				  unsigned int *lfa_policy,
				  unsigned long *s2oa_limit,
				  unsigned long *max_num_vdevs)
{
	unsigned long feat_reg0 = get_feature_register_0();
	unsigned long feat_reg2 = get_feature_register_2();
	unsigned long feat_reg3 = get_feature_register_3();
	unsigned long feat_reg3_plane_rtt __unused =
		EXTRACT(RMI_FEATURE_REGISTER_3_RTT_PLANE, feat_reg3);
	unsigned long feat_flags1_rtt_tree_pp __unused =
		EXTRACT(RMI_REALM_FLAGS1_RTT_TREE_PP, p->flags1);
	unsigned long feat_flags1_s2ap_enc __unused =
		EXTRACT(RMI_REALM_FLAGS1_S2AP_ENC, p->flags1);
	unsigned long mec_policy_param;
	unsigned long s2oasz_bits;
	unsigned long lfa_policy_param;
	unsigned int n_planes;

	s2oasz_bits = EXTRACT(RMI_FEATURE_REGISTER_0_S2OASZ, feat_reg0);
	*s2oa_limit = UL(1) << s2oasz_bits;

	/*
	 * Validate the requested IPA width against the maximum advertised by
	 * RMM. get_feature_register_0() limits S2SZ and S2OASZ to 48 bits when
	 * LPA2 is not supported.
	 */
	if ((p->s2sz < RMI_FEATURE_MIN_IPA_BITS) ||
	    (p->s2sz > EXTRACT(RMI_FEATURE_REGISTER_0_S2SZ, feat_reg0))) {
		return false;
	}

	/*
	 * Validate number of breakpoints and watchpoins.
	 * The values 0 are reserved.
	 */
	if ((p->num_bps == 0U) || (p->num_bps >
		EXTRACT(RMI_FEATURE_REGISTER_0_NUM_BPS, feat_reg0)) ||
		(p->num_wps == 0U) || (p->num_wps >
		EXTRACT(RMI_FEATURE_REGISTER_0_NUM_WPS, feat_reg0))) {
		return false;
	}

	/* Validate RMI_REALM_FLAGS0_SVE flag */
	if (EXTRACT(RMI_REALM_FLAGS0_SVE, p->flags0) == RMI_FEATURE_TRUE) {
		if (EXTRACT(RMI_FEATURE_REGISTER_0_SVE_EN, feat_reg0) ==
						      RMI_FEATURE_FALSE) {
			return false;
		}

		/* Validate SVE_VL value */
		if (p->sve_vl >
			EXTRACT(RMI_FEATURE_REGISTER_0_SVE_VL, feat_reg0)) {
			return false;
		}
	}

	/*
	 * Skip validation of RMI_REALM_FLAGS0_PMU flag
	 * as RMM always assumes that PMUv3p7+ is present.
	 */

	/* Validate number of PMU counters if PMUv3 is enabled */
	if (EXTRACT(RMI_REALM_FLAGS0_PMU, p->flags0) == RMI_FEATURE_TRUE) {
		if (p->pmu_num_ctrs >
		    EXTRACT(RMI_FEATURE_REGISTER_0_PMU_NUM_CTRS, feat_reg0)) {
			return false;
		}

		/*
		 * Check if number of PMU counters is 0 and
		 * FEAT_HMPN0 is implemented
		 */
		if ((p->pmu_num_ctrs == 0U) && !is_feat_hpmn0_present()) {
			return false;
		}
	}

	/* Validate if DA feature can be supported for Realm */
	if (EXTRACT(RMI_REALM_FLAGS0_DA, p->flags0) == RMI_FEATURE_TRUE) {
		if ((EXTRACT(RMI_FEATURE_REGISTER_2_DA_EN, feat_reg2) == RMI_FEATURE_FALSE) ||
		    (p->max_num_vdevs > RD_MAX_VDEVS(MAX_VDEVS_ORDER_PER_RD))) {
			return false;
		}
		*max_num_vdevs = p->max_num_vdevs;
	} else {
		*max_num_vdevs = 0UL;
	}

	/* Validate MEC policy */
	mec_policy_param = EXTRACT(RMI_REALM_FLAGS0_MEC_POLICY, p->flags0);
	if ((mec_policy_param != RMI_MEC_POLICY_SHARED) &&
	    (mec_policy_param != RMI_MEC_POLICY_PRIVATE)) {
		return false;
	}
	*mec_policy = (unsigned int)mec_policy_param;

	if (!validate_ipa_bits_and_sl(p->s2sz, p->rtt_level_start, feat_reg0,
				      *s2oa_limit)) {
		return false;
	}

	/* Validate LFA policy */
	lfa_policy_param = EXTRACT(RMI_REALM_FLAGS0_LFA_POLICY, p->flags0);
	if ((lfa_policy_param != RMI_LFA_POLICY_DISALLOW) &&
	    (lfa_policy_param != RMI_LFA_POLICY_ALLOW)) {
		return false;
	}
	*lfa_policy = (unsigned int)lfa_policy_param;

	if (s2_num_root_rtts(p->s2sz, (int)p->rtt_level_start) !=
						p->rtt_num_start) {
		return false;
	}

	/* Validate num_aux_planes */
	if ((p->num_aux_planes) >
			EXTRACT(RMI_FEATURE_REGISTER_3_MAX_NUM_AUX_PLANES, feat_reg3)) {
		return false;
	}

	/* Validate ats_plane */
	/* @TODO: validate this check against the spec */
	if (p->ats_plane > p->num_aux_planes) {
		return false;
	}

	*ats_plane = p->ats_plane;

	if (p->num_aux_planes > 0U) {
		/* Validate that we do not use single tree planes when not allowed */
		if ((feat_reg3_plane_rtt == RMI_RTT_PLANE_AUX) &&
		    (feat_flags1_rtt_tree_pp == 0UL)) {
			return false;
		}

		/* Validate that we do not use multiple tree planes when not allowed */
		if ((feat_reg3_plane_rtt == RMI_RTT_PLANE_SINGLE) &&
		    (feat_flags1_rtt_tree_pp > 0UL)) {
			return false;
		}

		/*
		 * Validate that RMI_REALM_FLAGS1_RTT_TREE_PP and
		 * RMI_REALM_FLAGS1_S2AP_ENC flags are consistent with each other.
		 */
		if (((feat_flags1_rtt_tree_pp > 0UL) &&
		     (feat_flags1_s2ap_enc == RMI_S2AP_INDIRECT)) ||
		    ((feat_flags1_rtt_tree_pp == 0UL) &&
		     (feat_flags1_s2ap_enc == RMI_S2AP_DIRECT))) {
			return false;
		}
	}

	/*
	 * Validate that we do not use indirect S2AP permissions when
	 * the feature is not available.
	 *
	 * Note that we can use indirect S2AP permissions on a single plane
	 * realm.
	 */
	if ((feat_flags1_s2ap_enc == RMI_S2AP_INDIRECT) &&
	    (EXTRACT(RMI_FEATURE_REGISTER_3_RTT_S2AP_INDIRECT, feat_reg3) == RMI_FEATURE_FALSE)) {
		return false;
	}

	n_planes = p->num_aux_planes + 1U;

	if ((p->num_aux_planes > 0U) &&
	    (EXTRACT(RMI_REALM_FLAGS1_RTT_TREE_PP, p->flags1) != 0UL)) {
		*rtt_tree_pp = true;
		*n_rtts = n_planes;
	} else {
		*rtt_tree_pp = false;
		*n_rtts = 1U;
	}

	/* Make a local copy of all the root level RTTs */
	rtt_base[0U] = p->rtt_base;

	if (*rtt_tree_pp) {
		for (unsigned int i = 1U; i < n_planes; i++) {
			rtt_base[i] = p->aux_rtt_base[i - 1U];
		}
	}

	/*
	 * Validate that all the root RTTs granules are aligned to the size of
	 * the concatenated tables.
	 */
	for (unsigned int i = 0U; i < *n_rtts; i++) {
		if ((rtt_base[i] & ((p->rtt_num_start * GRANULE_SIZE) - 1UL)) != 0UL) {
			return false;
		}
	}

	/*
	 * TODO: Check the VMSA configuration which is either static for the
	 * RMM or per realm with the supplied parameters and store the
	 * configuration on the RD, and it can potentially be copied into RECs
	 * later.
	 */

	switch (p->algorithm) {
	case RMI_HASH_SHA_256:
	case RMI_HASH_SHA_512:
	case RMI_HASH_SHA_384:
		break;
	default:
		return false;
	}

	*n_vmids = p->num_aux_planes + 1U;

	return true;
}

/*
 * Iterate over all the concatenated RTT granules provided through
 * @g_rtt and free them by:
 *
 *    - Zeroing their content.
 *    - Transitioning them GRANULE_STATE_DELEGATE
 */
static void free_sl_rtts(struct granule *g_rtt, unsigned int num_rtts)
{
	for (unsigned int i = 0U; i < num_rtts; i++) {
		struct granule *g = (struct granule *)((uintptr_t)g_rtt +
						(i * sizeof(struct granule)));

		granule_lock(g, GRANULE_STATE_RTT);
		granule_unlock_transition_to_delegated(g);
	}
}

/*
 * Iterate over all the root translation table granules for all the different
 * RTT trees that have already beein transitioned to GRANULE_STATE_RTT
 * and free them. The creation context owns these RTTs and pins their fine
 * metadata until rollback, including while a tracking transition is pending.
 */
static void revert_sl_rtts(unsigned long *rtt_base,
			   unsigned int concat_tbl_cnt,
			   unsigned int rtt_tree_cnt)
{
	for (unsigned int rtt_tree_id = 0U;
				rtt_tree_id < rtt_tree_cnt; rtt_tree_id++) {
		struct granule *g;

		g = tr_addr_to_granule(rtt_base[rtt_tree_id]);
		free_sl_rtts(g, concat_tbl_cnt);
	}
}


/*
 * Acquire delegated root tables and transition them to RTT for this creation
 * context. Return the RMI status, rolling back its owned prefix on failure.
 */
static unsigned long transition_sl_rtts(unsigned long *rtt_base,
					unsigned int concat_tbl_cnt,
					unsigned int rtt_tree_cnt)
{
	unsigned int i, rtt_tree_id;
	unsigned long rtt_addr;
	unsigned long ret;
	struct granule *g;

	for (rtt_tree_id = 0U; rtt_tree_id < rtt_tree_cnt; rtt_tree_id++) {
		rtt_addr = rtt_base[rtt_tree_id];
		for (i = 0U; i < concat_tbl_cnt; i++) {
			ret = tr_find_lock_granule(rtt_addr, GRANULE_SIZE,
						   GRANULE_STATE_DELEGATED, &g);
			if (ret != RMI_SUCCESS) {
				goto error_out;
			}
			granule_unlock_transition(g, GRANULE_STATE_RTT);
			rtt_addr += GRANULE_SIZE;
		}
	}
	return RMI_SUCCESS;

error_out:
	/* Revert partially transitioned root tree. */
	if (i > 0U) {
		g = tr_addr_to_granule(rtt_base[rtt_tree_id]);
		free_sl_rtts(g, i);
	}

	/* Revert fully transitioned root trees. */
	revert_sl_rtts(rtt_base, concat_tbl_cnt, rtt_tree_id);

	return ret;
}

/*
 * Initialize the fixed Stage 2 Access Permissions:
 *
 *   - Overlay permission for all indexes for Plane 0 are set to S2TTE_PERM_LABEL_RW_upX.
 *   - All Overlay Indexes for Plane N are set to S2TTE_PERM_LABEL_NO_ACCESS.
 *   - Overlay permission for unprotected IPA is set to S2TTE_PERM_LABEL_RW.
 *   - Index 0 and Unprotected overlay index are marked as immutable for Plane N.
 */
static void init_overlay_permissions(struct rd *rd)
{
	rd->overlay_index_lock = 0U;

	for (unsigned int plane_idx = 0U;
			plane_idx < realm_num_planes(rd); plane_idx++) {
		unsigned long overlay_perm = 0UL;
		unsigned int default_perm;
		struct s2tt_context *s2_ctx = plane_to_s2_context(rd, plane_idx);

		/* Default Access Permissions for Protected IPA space */
		default_perm = (plane_idx == PLANE_0_ID) ?
						S2TTE_PERM_LABEL_RW_upX :
						S2TTE_PERM_LABEL_NO_ACCESS;

		/* Iterate over all the allowed overlay indexes on a protected IPA */
		for (unsigned int ap_index = 0U;
		     ap_index < S2TTE_DEF_UNPROT_OVERLAY_IDX;
		     ap_index++) {
			/* Configure Access Permission for each index */
			overlay_perm = s2ap_set_overlay_perm(
						overlay_perm, ap_index,
						default_perm);
		}

		/* Default Unprotected IPA Index has RW permission for all Planes */
		overlay_perm = s2ap_set_overlay_perm(overlay_perm,
				S2TTE_DEF_UNPROT_OVERLAY_IDX, S2TTE_PERM_LABEL_RW);

		s2_ctx->overlay_perm = overlay_perm;
	}

	/* Lock S2TTE_DEF_PROT_OVERLAY_IDX for overlay permission value */
	set_perm_immutable(rd, S2TTE_DEF_PROT_OVERLAY_IDX);

	/* Lock S2TTE_DEF_UNPROT_OVERLAY_IDX for overlay permission value */
	set_perm_immutable(rd, S2TTE_DEF_UNPROT_OVERLAY_IDX);
}

/*
 * Generate Realm Instance ID
 * Returns 0 on success.
 */
static int generate_realm_instance_id(unsigned char *realm_instance_id, size_t len)
{
	struct app_data_cfg *random_app_data = random_app_get_data_cfg();

	assert(realm_instance_id != NULL);

	/* UEID type is RAND */
	realm_instance_id[0] = 0x01U;

	/* Generate random part */
	return random_app_prng_get_random(random_app_data, &(realm_instance_id[1]), len - 1U);
}

static void init_obj_map(struct rd_aux *rd_aux)
{
	struct sarray_hdr *hnd __unused;

	hnd = sarray_init_vdev_map(&rd_aux->vdev_map_hnd,
				   rd_aux->vdev_map_mem,
				   sizeof(rd_aux->vdev_map_mem));
	assert(hnd != NULL);
	hnd = sarray_init_rec_map(&rd_aux->mpidr_rec_map.rec_map_hnd,
				   rd_aux->mpidr_rec_map.rec_map_mem,
				   sizeof(rd_aux->mpidr_rec_map.rec_map_mem));
	assert(hnd != NULL);
}

static void rd_init_aux_granules(struct rd *rd)
{
	struct rd_aux *rd_aux = buffer_rd_aux_granules_map_zeroed(
					&rd->aux_granules[0], rd->num_rd_aux);

	assert(rd_aux != NULL);
	init_obj_map(rd_aux);
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
}

/*
 * Release Realm-owned resources as part of Realm destruction.
 *
 * The caller must hold the RD granule lock, ensure that all root RTT and VDEV
 * reference counts are zero, and provide the mapped RD auxiliary data.
 */
static void realm_destroy_cleanup(struct rd *rd, struct rd_aux *rd_aux)
{
	struct granule *g_rtt;
	unsigned int num_rtts;
	unsigned int mecid;
	int lfa_disallow_ret __unused;

	num_rtts = plane_to_s2_context(rd, PLANE_0_ID)->num_root_rtts;
	mecid = plane_to_s2_context(rd, PLANE_0_ID)->mecid;

	assert(sarray_num_elems(&rd_aux->vdev_map_hnd) == 0U);
	sarray_destroy(&rd_aux->vdev_map_hnd);
	assert(sarray_num_elems(&rd_aux->mpidr_rec_map.rec_map_hnd) == 0U);
	sarray_destroy(&rd_aux->mpidr_rec_map.rec_map_hnd);

	/* Free root tables in all RTT trees */
	for (unsigned int i = 0U; i < realm_num_s2_rtts(rd); i++) {
		struct s2tt_context *s2tt_ctx = &rd->s2_ctx[i];

		g_rtt = s2tt_ctx->g_rtt;
		free_sl_rtts(g_rtt, num_rtts);
	}

	/*
	 * All the mappings in the Realm have been removed and the TLB caches
	 * are invalidated. Therefore, there are no TLB entries tagged with
	 * this Realm's VMID (in this security state).
	 * Just release the VMIDs value so they can be used in another Realm.
	 */
	for (unsigned int i = 0U; i < realm_num_s2_contexts(rd); i++) {
		vmid_free(rd->s2_ctx[i].vmid);
	}

	/*
	 * Note that there are no active S1 nor S2 mappings
	 * using the Realm MECID and DCCIPoE is completed at this point.
	 */
	mecid_free(mecid);

	/* Release the LFA denial if the Realm had a DISALLOW policy. */
	if (rd->lfa_policy == RMI_LFA_POLICY_DISALLOW) {
		lfa_disallow_ret = glob_data_lfa_disallow_put();
		assert(lfa_disallow_ret == 0);
	}
}

void smc_realm_create(unsigned long rd_addr,
		      unsigned long realm_params_addr,
		      struct smc_result *res)
{
	struct granule *g_rd;
	struct sro_context *sro;
	unsigned int num_rd_aux;
	unsigned long ret;

	num_rd_aux = realm_num_aux_granules();
	if (num_rd_aux > MAX_RD_AUX_GRANULES) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	ret = tr_find_lock_granule(rd_addr, GRANULE_SIZE,
				   GRANULE_STATE_DELEGATED, &g_rd);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	ret = sro_ctx_reserve(SMC_RMI_REALM_CREATE, num_rd_aux * GRANULE_SIZE,
			      false, false, SMC_RMI_OP_MEM_DONATE);
	if (ret != RMI_SUCCESS) {
		granule_unlock(g_rd);
		res->x[0] = ret;
		return;
	}

	granule_unlock_transition(g_rd, GRANULE_STATE_PARTIAL);

	sro = my_sro_ctx();
	assert(sro != NULL);
	sro->realm_ctx.realm_params_addr = realm_params_addr;

	sro_aux_op_init_donate(sro, res, rd_addr,
			       num_rd_aux, GRANULE_STATE_RD_AUX);
}

/*
 * Complete Realm creation after donation and report the RMI status via @res.
 * The assigned SRO owns the PARTIAL RD and its RD_AUX pages, keeping their
 * fine struct granule objects alive until publication or rollback.
 * Successfully transitioned root RTTs are also owned until that point.
 * A failed LFA denial releases the root RTTs, VMIDs and MECID, then reclaims
 * the donated auxiliary granules before reporting RMI_ERROR_GLOBAL.
 */
static void realm_create_continue(unsigned long fid, struct smc_result *res)
{
	struct sro_context *sro = my_sro_ctx();
	struct granule *g_rd;
	struct granule *g_aux_list[MAX_RD_AUX_GRANULES];
	struct rd *rd;
	struct sro_realm_ctx *realm_ctx;
	struct rmi_realm_params p;
	unsigned short vmid[MAX_S2_CTXS] = {[0 ... (MAX_S2_CTXS - 1)] = 0U};
	unsigned long rtt_base[MAX_S2_CTXS] = {[0 ... (MAX_S2_CTXS - 1)] = 0U};
	unsigned char realm_instance_id[REALM_INSTANCE_ID_SIZE];
	unsigned long ret = RMI_SUCCESS;
	unsigned long ats_plane;
	unsigned long s2oa_limit;
	unsigned int n_vmids = 0U;
	unsigned int n_rtts = 0U;
	unsigned int mecid = 0U;
	unsigned int num_rd_aux;
	unsigned int mec_policy;
	unsigned long max_num_vdevs;
	bool rtt_tree_pp;
	int smmuv3_ret __unused;
	unsigned int lfa_policy;

	assert(sro != NULL);
	assert(fid == SMC_RMI_OP_CONTINUE);
	(void)fid;

	realm_ctx = &sro->realm_ctx;
	assert(sro->aux_op_ctx.total_transferred ==
	       sro->aux_op_ctx.requested_aux_granules);
	num_rd_aux = (unsigned int)sro->aux_op_ctx.requested_aux_granules;
	assert(num_rd_aux <= MAX_RD_AUX_GRANULES);

	if (!get_realm_params(&p, realm_ctx->realm_params_addr)) {
		ret = RMI_ERROR_INPUT;
		goto out_reclaim;
	}

	/* coverity[uninit_use_in_call:SUPPRESS] */
	if (!validate_realm_params(&p, &n_vmids, &n_rtts,
				   &rtt_tree_pp, rtt_base, &ats_plane,
				   &mec_policy, &lfa_policy, &s2oa_limit,
				   &max_num_vdevs)) {
		ret = RMI_ERROR_INPUT;
		goto out_reclaim;
	}

	if (generate_realm_instance_id(realm_instance_id,
				       REALM_INSTANCE_ID_SIZE) != 0) {
		ret = RMI_ERROR_GLOBAL;
		goto out_reclaim;
	}

	/* Allocate VMIDs for all planes in the Realm. */
	for (unsigned int i = 0U; i < n_vmids; i++) {
		unsigned int allocated_vmid;

		if (!vmid_alloc(&allocated_vmid)) {
			free_vmids(vmid, i);
			ret = RMI_ERROR_GLOBAL;
			goto out_reclaim;
		}
		vmid[i] = (unsigned short)allocated_vmid;
	}

	/* Allocate the MECID for the Realm. */
	if (!mecid_alloc(&mecid, mec_policy == RMI_MEC_POLICY_SHARED)) {
		free_vmids(vmid, n_vmids);
		ret = RMI_ERROR_GLOBAL;
		goto out_reclaim;
	}

	/*
	 * Transition the root RTT granules before locking the RD granule. This
	 * also rejects aliasing with the RD or donated RD auxiliary granules.
	 */
	ret = transition_sl_rtts(rtt_base, p.rtt_num_start, n_rtts);
	if (ret != RMI_SUCCESS) {
		free_vmids(vmid, n_vmids);
		mecid_free(mecid);
		goto out_reclaim;
	}

	/* The SRO-owned PARTIAL state pins the fine struct granule. */
	g_rd = tr_addr_to_granule(sro->aux_op_ctx.obj_addr);
	granule_lock(g_rd, GRANULE_STATE_PARTIAL);

	/* No recoverable failure follows a successful denial acquisition. */
	if ((lfa_policy == RMI_LFA_POLICY_DISALLOW) &&
	    (glob_data_lfa_disallow_get() != 0)) {
		/* Release PARTIAL before taking RTT locks during rollback. */
		granule_unlock(g_rd);
		revert_sl_rtts(rtt_base, p.rtt_num_start, n_rtts);
		free_vmids(vmid, n_vmids);
		mecid_free(mecid);
		ret = RMI_ERROR_GLOBAL;
		goto out_reclaim;
	}

	for (unsigned int i = 0U; i < num_rd_aux; i++) {
		struct granule *g_aux = tr_addr_to_granule(sro->aux_op_ctx.aux_granules_pa[i]);

		assert(g_aux != NULL);
		assert(granule_unlocked_state(g_aux) == GRANULE_STATE_RD_AUX);
		g_aux_list[i] = g_aux;
	}

	rd = buffer_granule_map_zeroed(g_rd, SLOT_RD);
	assert(rd != NULL);

	set_rd_state(rd, REALM_NEW);

	rd->rtt_tree_pp = rtt_tree_pp;
	rd->num_aux_planes = p.num_aux_planes;
	rd->rtt_s2ap_encoding = (EXTRACT(RMI_REALM_FLAGS1_S2AP_ENC,
					 p.flags1) != 0UL);

	for (unsigned int idx = 0U; idx < realm_num_s2_contexts(rd); idx++) {
		struct s2tt_context *s2tt_ctx = &rd->s2_ctx[idx];

		/*
		 * s2tt_ctx holds the overlay permissions and points to the
		 * rtt base. In case there is an RTT tree per plane, then
		 * rtt_base will point to unique RTT trees. Else, it will
		 * point to the single RTT tree.
		 *
		 * For the mapping between Plane ID and S2 context ID, see
		 * plane_to_s2_context() implementation.
		 */
		s2tt_ctx->g_rtt = tr_addr_to_granule(rd->rtt_tree_pp ?
					       rtt_base[idx] : rtt_base[0]);
		s2tt_ctx->ipa_bits = p.s2sz;
		s2tt_ctx->s2_starting_level = (int)p.rtt_level_start;
		s2tt_ctx->num_root_rtts = p.rtt_num_start;
		s2tt_ctx->indirect_s2ap = rd->rtt_s2ap_encoding;
		s2tt_ctx->mecid = mecid;
		s2tt_ctx->s2oa_limit = s2oa_limit;
	}

	for (unsigned int plane_idx = 0U; plane_idx < realm_num_planes(rd); plane_idx++) {
		/*
		 * As the mapping between plane ID and S2 context ID is not
		 * 1:1, map the corresponding Plane VMID to its S2 context.
		 */
		struct s2tt_context *s2tt_ctx = plane_to_s2_context(rd, plane_idx);

		s2tt_ctx->vmid = vmid[plane_idx];
	}

	(void)memcpy(&rd->rpv[0], &p.rpv[0], RPV_SIZE);
	(void)memcpy(rd->realm_instance_id, realm_instance_id,
		     sizeof(rd->realm_instance_id));

	rd->num_rec_aux = MAX_REC_AUX_GRANULES;
	rd->num_rd_aux = num_rd_aux;

	for (unsigned int i = 0U; i < rd->num_rd_aux; i++) {
		rd->aux_granules[i] = g_aux_list[i];
	}

	rd->simd_cfg.sve_en = EXTRACT(RMI_REALM_FLAGS0_SVE, p.flags0) != 0UL;
	if (rd->simd_cfg.sve_en) {
		rd->simd_cfg.sve_vq = p.sve_vl;
	}

	if (p.algorithm == RMI_HASH_SHA_256) {
		rd->algorithm = HASH_SHA_256;
	} else if (p.algorithm == RMI_HASH_SHA_512) {
		rd->algorithm = HASH_SHA_512;
	} else {
		rd->algorithm = HASH_SHA_384;
	}

	rd->pmu_enabled = EXTRACT(RMI_REALM_FLAGS0_PMU, p.flags0) != 0UL;
	rd->pmu_num_ctrs = p.pmu_num_ctrs;

	rd->ats_plane = ats_plane;

	rd->lfa_policy = lfa_policy;

	/* Set DA feature flag */
	rd->da_enabled = EXTRACT(RMI_REALM_FLAGS0_DA, p.flags0) != 0UL;
	rd->max_num_vdevs = max_num_vdevs;
	rd_vdev_refcount_reset(rd);
	rd->last_vdev_lock_seq = 0U;

	smmuv3_ret = smmuv3_cmd_sync_init(&rd->smmu_cmd_sync,
				  sro->aux_op_ctx.obj_addr +
				  offsetof(struct rd, smmu_cmd_sync));
	assert(smmuv3_ret == 0);

	init_rd_obj_map_epoch(rd);
	init_overlay_permissions(rd);

	for (unsigned int i = 0U; i < realm_num_s2_rtts(rd); i++) {
		init_s2_starting_level(rd, i);
	}

	measurement_init_rim(rd->measurement[RIM_MEASUREMENT_SLOT],
					 rd->algorithm);
	rd_init_aux_granules(rd);

	buffer_unmap(rd);
	granule_unlock_transition(g_rd, GRANULE_STATE_RD);

	res->x[0] = RMI_SUCCESS;
	assert(res->x[1] == 0UL);
	assert(res->x[2] == 0UL);
	return;

out_reclaim:
	sro_aux_op_start_reclaim(sro, res,
				 sro->aux_op_ctx.obj_addr,
				 false,
				 ret,
				 sro->aux_op_ctx.total_transferred,
				 GRANULE_STATE_RD_AUX);
}

void realm_continue_handler(unsigned long fid, struct smc_result *res)
{
	const sro_handle_cb sro_callbacks[] = {
		[SRO_OBJ_MEM_RECLAIM] = sro_aux_op_memory_reclaim,
		[SRO_OBJ_MEM_DONATE] = sro_aux_op_memory_donate,
		[SRO_OBJ_CREATE_CONTINUE] = realm_create_continue,
		[SRO_OBJ_DESTROY_FINISH] = sro_aux_op_reclaim_finish
	};
	struct sro_context *sro = my_sro_ctx();

	assert(sro != NULL);
	assert((size_t)(sro->aux_op_ctx.cb_id) < ARRAY_SIZE(sro_callbacks));

	sro_callbacks[sro->aux_op_ctx.cb_id](fid, res);
}

static unsigned long total_root_rtt_refcount(struct granule *g_rtt,
					     unsigned int num_rtts)
{
	unsigned long refcount = 0UL;

	for (unsigned int i = 0U; i < num_rtts; i++) {
		struct granule *g = (struct granule *)((uintptr_t)g_rtt +
					(i * sizeof(struct granule)));
	       /*
		* Lock starting from the RTT root.
		* Enforcing locking order RD->RTT is enough to ensure
		* deadlock free locking guarentee.
		*/
		granule_lock(g, GRANULE_STATE_RTT);
		refcount += (unsigned long)granule_refcount_read(g);
		granule_unlock(g);
	}

	return refcount;
}

void smc_realm_terminate(unsigned long rd_addr, struct smc_result *res)
{
	struct granule *g_rd;
	struct rd *rd;
	unsigned long ret;

	ret = tr_find_lock_granule(rd_addr, GRANULE_SIZE,
				   GRANULE_STATE_RD, &g_rd);
	if (ret != RMI_SUCCESS) {
		res->x[0] = ret;
		return;
	}

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	/*
	 * Atomically transition XX+count==0 → ZOMBIE+count==0.
	 * CAS with acquire-release pairs with the release decrement in
	 * smc_rec_enter(), ensuring we only succeed when all RECs have
	 * truly exited.
	 */
	if (!rd_cas_state_if_count_zero(rd,
				get_rd_state_locked(rd),
				REALM_ZOMBIE)) {
		buffer_unmap(rd);
		granule_unlock(g_rd);
		res->x[0] = RMI_ERROR_REALM;
		return;
	}

	buffer_unmap(rd);
	granule_unlock(g_rd);
	res->x[0] = RMI_SUCCESS;
}

void smc_realm_destroy(unsigned long rd_addr, struct smc_result *res)
{
	struct granule *g_rd;
	struct granule *g_rtt;
	struct rd *rd;
	struct sro_context *sro;
	unsigned int num_rtts;
	unsigned int num_rd_aux;
	struct rd_aux *rd_aux;
	unsigned long ret;
	unsigned long ctx_reserved;

	ctx_reserved = sro_ctx_reserve(SMC_RMI_REALM_DESTROY, 0UL, false, false,
				       SMC_RMI_OP_MEM_RECLAIM);
	if (ctx_reserved != RMI_SUCCESS) {
		res->x[0] = ctx_reserved;
		return;
	}

	/* RD should not be destroyed if refcount != 0. */
	ret = tr_find_lock_granule(rd_addr, GRANULE_SIZE,
				  GRANULE_STATE_RD, &g_rd);
	if (ret != RMI_SUCCESS) {
		sro_ctx_release();
		res->x[0] = ret;
		return;
	}
	if (granule_refcount_read_acquire(g_rd) != 0U) {
		granule_unlock(g_rd);
		sro_ctx_release();
		res->x[0] = RMI_ERROR_REALM;
		return;
	}

	rd = buffer_granule_map(g_rd, SLOT_RD);
	assert(rd != NULL);

	if (get_rd_state_locked(rd) != REALM_ZOMBIE) {
		goto error_realm;
	}

	num_rtts = plane_to_s2_context(rd, PLANE_0_ID)->num_root_rtts;

	/* Check that root tables from all RTT trees don't hold any references */
	for (unsigned int i = 0U; i < realm_num_s2_rtts(rd); i++) {
		struct s2tt_context *s2tt_ctx = &rd->s2_ctx[i];

		g_rtt = s2tt_ctx->g_rtt;

		if ((total_root_rtt_refcount(g_rtt, num_rtts) != 0UL) ||
		    (rd_vdev_refcount_get(rd) != 0UL)) {
			goto error_realm;
		}
	}

	num_rd_aux = rd->num_rd_aux;

	rd_aux = buffer_rd_aux_granules_map(&rd->aux_granules[0], num_rd_aux);
	assert(rd_aux != NULL);

	realm_destroy_cleanup(rd, rd_aux);

	buffer_rd_aux_granules_unmap(rd_aux, num_rd_aux);

	sro = my_sro_ctx();
	assert(sro != NULL);

	for (unsigned int i = 0U; i < num_rd_aux; i++) {
		sro->aux_op_ctx.aux_granules_pa[i] =
			tr_granule_addr(rd->aux_granules[i]);
	}

	buffer_unmap(rd);
	granule_unlock_transition(g_rd, GRANULE_STATE_PARTIAL);

	sro_aux_op_start_reclaim(sro, res,
				 rd_addr,
				 true,
				 RMI_SUCCESS,
				 num_rd_aux,
				 GRANULE_STATE_RD_AUX);
	return;

error_realm:
	buffer_unmap(rd);
	granule_unlock(g_rd);
	sro_ctx_release();
	res->x[0] = RMI_ERROR_REALM;
}
