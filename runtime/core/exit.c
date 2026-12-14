/*
 * SPDX-License-Identifier: BSD-3-Clause
 *
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch.h>
#include <arch_features.h>
#include <arch_helpers.h>
#include <buffer.h>
#include <esr.h>
#include <exit.h>
#include <gic.h>
#include <granule.h>
#include <inject_exp.h>
#include <planes.h>
#include <psci.h>
#include <realm.h>
#include <rec.h>
#include <rsi-handler.h>
#include <rsi-logger.h>
#include <run.h>
#include <s2tt.h>
#include <simd.h>
#include <smc-rmi.h>
#include <smc-rsi.h>
#include <status.h>
/* coverity[unnecessary_header:SUPPRESS] */
#include <string.h>
#include <sysreg_traps.h>
#include <timers.h>

__dead2 static void system_abort(void)
{
	/*
	 * TODO: report the abort to the EL3.
	 * We need to establish the exact EL3 API first.
	 */
	panic();
}

static bool fixup_aarch32_data_abort(struct rec *rec, unsigned long *esr)
{
	unsigned long spsr = read_spsr_el2();
	(void)rec;

	if ((spsr & SPSR_EL2_nRW_AARCH32) != 0UL) {
		/*
		 * mmio emulation of AArch32 reads/writes is not supported.
		 */
		*esr &= ~ESR_EL2_ABORT_ISV_BIT;
		return true;
	}
	return false;
}

static unsigned long get_dabt_write_value(struct rec *rec, unsigned long esr)
{
	unsigned int rt = esr_srt(esr);

	/* Handle xzr */
	if (rt == 31U) {
		return 0UL;
	}

	return rec_active_plane(rec)->regs[rt] & access_mask(esr);
}

/*
 * Returns 'true' if access from @rec to @addr is within the Protected IPA space.
 */
static bool access_in_rec_par(struct rec *rec, unsigned long addr)
{
	/*
	 * It is OK to check only the base address of the access because:
	 * - The Protected IPA space starts at address zero.
	 * - The IPA width is below 64 bits, therefore the access cannot
	 *   wrap around.
	 */
	return addr_in_rec_par(rec, addr);
}

/*
 * Returns 'true' if the @ipa is in PAR and its RIPAS is 'empty'.
 *
 * @ipa must be aligned to the granule size.
 */
static bool ipa_is_empty(unsigned long ipa, struct rec *rec)
{
	struct s2_walk_result s2_walk;
	enum s2_walk_status walk_status;

	assert(GRANULE_ALIGNED(ipa));

	walk_status = realm_ipa_to_pa(rec, ipa, &s2_walk);

	if (walk_status == WALK_SUCCESS) {
		granule_unlock(s2_walk.llt);
	}

	if ((walk_status != WALK_INVALID_PARAMS) &&
	    (s2_walk.ripas_val == RIPAS_EMPTY)) {
		return true;
	}
	return false;
}

static bool fsc_is_external_abort(unsigned long fsc)
{
	if (fsc == ESR_EL2_ABORT_FSC_SEA) {
		return true;
	}

	if ((fsc >= ESR_EL2_ABORT_FSC_SEA_TTW_START) &&
	    (fsc <= ESR_EL2_ABORT_FSC_SEA_TTW_END)) {
		return true;
	}

	return false;
}

static bool abort_is_permission_fault(unsigned long esr)
{
	unsigned long fsc = esr & MASK(ESR_EL2_ABORT_FSC);

	if ((fsc >= ESR_EL2_ABORT_FSC_PERM_FAULT_START) &&
	    (fsc <= ESR_EL2_ABORT_FSC_PERM_FAULT_END)) {
		return true;
	}

	return false;
}

/*
 * HPFAR_EL2 is valid for stage 2 Translation, Access Flag, and Address Size
 * faults. For a stage 2 Permission fault, it is valid only for an S1PTW.
 */
static bool hpfar_is_valid_for_abort(unsigned long esr)
{
	bool s1ptw = (esr & ESR_EL2_ABORT_S1PTW_BIT) != 0UL;

	if (abort_is_permission_fault(esr)) {
		return s1ptw;
	}

	return true;
}

/*
 * Translates the faulting Realm VA to IPA using the stage 1 translation
 * regime. Returns false if the translation no longer succeeds.
 */
static bool fipa_from_far(unsigned long far, unsigned long *fipa)
{
	struct reg128 par;
	struct reg128 saved_par;
	bool d128 = is_feat_d128_present();

	assert(fipa != NULL);

	/* An AT instruction overwrites PAR_EL1, which is part of Realm state. */
	if (d128) {
		saved_par = read128_par_el1();
	} else {
		saved_par.lo = read_par_el1();
		saved_par.hi = 0UL;
	}

	/*
	 * Permission indirection and overlays can permit the faulting access
	 * while denying an EL1 read. Both features require FEAT_ATS1A, whose
	 * permission-agnostic translation avoids replaying a different access.
	 * In the base permission model, an executable or writable mapping is
	 * also readable at EL1, so AT S1E1R is sufficient.
	 */
	if (is_feat_s1pie_present() || is_feat_s1poe_present()) {
		ats1e1a(far);
	} else {
		ats1e1r(far);
	}
	isb();

	if (d128) {
		par = read128_par_el1();
		write128_par_el1(&saved_par);
	} else {
		par.lo = read_par_el1();
		par.hi = 0UL;
		write_par_el1(saved_par.lo);
	}

	/* The stage 1 mapping may have changed since the original fault. */
	if ((par.lo & PAR_EL1_F_BIT) != 0UL) {
		return false;
	}

	/*
	 * ATS1* uses 128-bit PAR_EL1 when its target translation system uses
	 * VMSAv9-128. PAR_EL1.D128 reports this format, with the translated IPA
	 * in the upper half.
	 */
	if (d128 && ((par.hi & PAR_EL1_D128_BIT) != 0UL)) {
		/* TODO: Extract all 44 PA bits when TF-RMM supports 56-bit PA/IPA. */
		*fipa = par.hi & MASK(PAR_EL1_PA);
	} else {
		*fipa = par.lo & MASK(PAR_EL1_PA);
	}

	return true;
}

/*
 * Populates @fipa and @hpfar for this abort. Returns false if a stage 1
 * translation replay no longer succeeds.
 */
static bool get_abort_fault_ipa(unsigned long esr, unsigned long *fipa,
				unsigned long *hpfar)
{
	unsigned long far;

	assert(fipa != NULL);
	assert(hpfar != NULL);

	if (hpfar_is_valid_for_abort(esr)) {
		*hpfar = read_hpfar_el2();
		*fipa = (*hpfar & MASK(HPFAR_EL2_FIPA)) << HPFAR_EL2_FIPA_OFFSET;
		return true;
	}

	far = read_far_el2();
	if (!fipa_from_far(far, fipa)) {
		return false;
	}

	*hpfar = *fipa >> HPFAR_EL2_FIPA_OFFSET;
	return true;
}

/*
 * Handles Data/Instruction Aborts at a lower EL with External Abort fault
 * status code (D/IFSC).
 * Returns 'true' if the exception is the external abort and the `rec_exit`
 * structure is populated, 'false' otherwise.
 */
static bool handle_sync_external_abort(struct rec *rec,
				       struct rmi_rec_exit *rec_exit,
				       unsigned long esr)
{
	unsigned long fsc = esr & MASK(ESR_EL2_ABORT_FSC);
	unsigned long set = esr & MASK(ESR_EL2_ABORT_SET);
	(void)rec;

	if (!fsc_is_external_abort(fsc)) {
		return false;
	}

	switch (set) {
	case ESR_EL2_ABORT_SET_UER:
		/*
		 * The recoverable SEA.
		 * Inject the sync. abort into the Realm.
		 * Report the exception to the host.
		 */
		inject_sync_idabort(ESR_EL2_ABORT_FSC_SEA);
		/*
		 * Fall through.
		 */
	case ESR_EL2_ABORT_SET_UEO:
		/*
		 * The restartable SEA.
		 * Report the exception to the host.
		 * The REC restarts the same instruction.
		 */
		rec_exit->esr = esr &
			(((esr & MASK(ESR_EL2_EC)) == ESR_EL2_EC_INST_ABORT) ?
			 ESR_INSTRUCTION_ABORT_MASK :
			 ESR_NONEMULATED_ABORT_MASK);

		/*
		 * The value of the HPFAR_EL2 is not provided to the host as
		 * it is undefined for external aborts.
		 *
		 * We also don't provide the content of FAR_EL2 because it
		 * has no practical value to the host without the HPFAR_EL2.
		 */
		break;
	case ESR_EL2_ABORT_SET_UC:
		/*
		 * The uncontainable SEA.
		 * Fatal to the system.
		 * Fall through.
		 */
	default:
		system_abort();
	}

	return true;
}

void emulate_stage2_data_abort(struct rmi_rec_exit *rec_exit,
			       unsigned long rtt_level,
			       unsigned long ipa)
{
	assert(rtt_level <= (unsigned long)S2TT_PAGE_LEVEL);

	/*
	 * Setup Exception Syndrome Register to emulate a real data abort
	 * and return to NS host to handle it.
	 */
	rec_exit->esr = (ESR_EL2_EC_DATA_ABORT |
			(ESR_EL2_ABORT_FSC_TRANSLATION_FAULT_L0 + rtt_level));
	rec_exit->far = 0UL;
	rec_exit->hpfar = ipa >> HPFAR_EL2_FIPA_OFFSET;
	rec_exit->exit_reason = RMI_EXIT_SYNC;
}

/*
 * Returns 'true' if the abort is handled and the RMM should return to the Realm,
 * and returns 'false' if the exception should be reported to the HS host.
 */
static bool handle_data_abort(struct rec *rec, struct rmi_rec_exit *rec_exit,
			      unsigned long esr)
{
	unsigned long far = 0UL;
	unsigned long hpfar = 0UL;
	unsigned long fipa = 0UL;
	unsigned long write_val = 0UL;
	bool empty_ipa;

	if (handle_sync_external_abort(rec, rec_exit, esr)) {
		/*
		 * All external aborts are immediately reported to the host.
		 */
		return false;
	}

	if (!get_abort_fault_ipa(esr, &fipa, &hpfar)) {
		/* Retry using the current stage 1 mapping. */
		return true;
	}

	empty_ipa = ipa_is_empty(fipa, rec);
	if (rec_is_plane_0_active(rec)) {
		/*
		 * The SEA is injected back to Plane 0 if:
		 *	- The fetch was from 'empty' memory.
		 */
		if (empty_ipa) {
			inject_sync_idabort(ESR_EL2_ABORT_FSC_SEA);
			return true;
		}
	} else {
		/*
		 * Data aborts from Plane N to Plane 0 are
		 * reported when:
		 *	- There is a permission fault
		 *	- The fetch was from an 'empty' memory.
		 * Note that this may occur only if the abort is from PAR
		 */
		if (abort_is_permission_fault(esr) || empty_ipa) {
			assert(access_in_rec_par(rec, fipa));
			return handle_plane_n_exit(rec, rec_exit,
						   RSI_EXIT_SYNC, true);
		}
	}

	if (fipa >= rec_ipa_size(rec)) {
		inject_sync_idabort(ESR_EL2_ABORT_FSC_SEA);
		return true;
	}

	/* The rest of data aborts are reported to the host */
	if (fixup_aarch32_data_abort(rec, &esr) ||
	    access_in_rec_par(rec, fipa)) {
		esr &= ESR_NONEMULATED_ABORT_MASK;
		goto end;
	}

	if ((esr & ESR_EL2_ABORT_ISV_BIT) == 0UL) {
		/*
		 * Non-emulatable data abort at unprotected IPA.
		 * Per the spec (RRYVFL), propagate IL and WnR in addition
		 * to the common non-emulated abort fields.
		 */
		esr &= ESR_NONEMULATED_ABORT_MASK | MASK(ESR_EL2_IL) |
			ESR_EL2_ABORT_WNR_BIT;
		goto end;
	}

	if (esr_is_write(esr)) {
		write_val = get_dabt_write_value(rec, esr);
	}

	far = read_far_el2() & ~GRANULE_MASK;
	esr &= ESR_EMULATED_ABORT_MASK;

end:
	rec_exit->esr = esr;
	rec_exit->far = far;
	rec_exit->hpfar = hpfar;
	rec_exit->gprs[0] = write_val;
	rec_exit->rtt_tree = (unsigned long)active_s2_context_idx(rec);

	return false;
}

/*
 * Returns 'true' if the abort is handled and the RMM should return to the Realm,
 * and returns 'false' if the exception should be reported to the NS host.
 */
static bool handle_instruction_abort(struct rec *rec, struct rmi_rec_exit *rec_exit,
				     unsigned long esr)
{
	unsigned long fsc = esr & MASK(ESR_EL2_ABORT_FSC);
	unsigned long fsc_type = fsc & ~MASK(ESR_EL2_ABORT_FSC_LEVEL);
	unsigned long hpfar = 0UL;
	unsigned long fipa = 0UL;
	bool empty_ipa, in_par;

	if (handle_sync_external_abort(rec, rec_exit, esr)) {
		/*
		 * All external aborts are immediately reported to the host.
		 */
		return false;
	}

	if (!get_abort_fault_ipa(esr, &fipa, &hpfar)) {
		/* Retry using the current stage 1 mapping. */
		return true;
	}

	empty_ipa = ipa_is_empty(fipa, rec);
	in_par = access_in_rec_par(rec, fipa);
	if (rec_is_plane_0_active(rec)) {
		/*
		 * The SEA is injected back to Plane 0 if:
		 *	- The fetch was from 'empty' memory
		 *	- The fetch was from outside PAR
		 *	- There is a permission fault due to memory being RIPAS_DEV
		 */
		if (abort_is_permission_fault(esr) || empty_ipa || !in_par) {
			inject_sync_idabort(ESR_EL2_ABORT_FSC_SEA);
			return true;
		}
	} else {
		/*
		 * Instruction aborts from Plane N to Plane 0 are
		 * reported when:
		 *	- The fetch was from outside PAR
		 *	- There is a permission fault, with the memory being RIPAS_DEV
		 *	  or permissions not being set by P0 for that address.
		 *	- The fetch was from an 'empty' memory.
		 */
		if (abort_is_permission_fault(esr) || empty_ipa || !in_par) {
			return handle_plane_n_exit(rec, rec_exit,
						   RSI_EXIT_SYNC, true);
		}
	}

	if (fsc_type != ESR_EL2_ABORT_FSC_TRANSLATION_FAULT) {
		unsigned long far = read_far_el2();

		/*
		 * TODO: Should this ever happen, or is it an indication of an
		 * internal consistency failure in the RMM which should lead
		 * to a panic instead?
		 */

		ERROR("Unhandled instruction abort:\n");
		ERROR("    FSC: %12s0x%02lx\n", " ", fsc);
		ERROR("    FAR: %16lx\n", far);
		ERROR("  HPFAR: %16lx\n", hpfar);
	}

	/* The rest of instruction aborts are reported to the host */
	rec_exit->hpfar = hpfar;
	rec_exit->esr = esr & ESR_INSTRUCTION_ABORT_MASK;
	rec_exit->rtt_tree = (unsigned long)active_s2_context_idx(rec);

	return false;
}

/*
 * Handle FPU or SVE or SME exceptions.
 * Returns: true if the exception is handled or false if needs to return to NS.
 */
static bool handle_simd_exception(struct rec *rec, struct rmi_rec_exit *rec_exit,
				  unsigned long esr)
{
	unsigned long esr_el2_ec = esr & MASK(ESR_EL2_EC);

	if (!rec_is_plane_0_active(rec) &&
	    (rec_active_plane(rec)->trap_simd == (bool)RSI_TRAP)) {
		/*
		 * Trap the exception to Plane 0.
		 * If handle_plane_n_exit() fails, RMM needs to return to host
		 * for Stage 2 fixup. Once the fixup is done, the SIMD instruction
		 * can be retried to trigger the exception and try again.
		 */
		return handle_plane_n_exit(rec, rec_exit, RSI_EXIT_SYNC, true);
	}

	/*
	 * If the REC wants to use SVE and if SVE is not enabled for this REC
	 * then inject undefined abort. This can happen when CPU implements
	 * FEAT_SVE but the Realm didn't request this feature during creation.
	 */
	if ((esr_el2_ec == ESR_EL2_EC_SVE) && !rec->realm_info.simd_cfg.sve_en) {
		realm_inject_undef_abort();
		return true;
	}

	/*
	 * This is a special case where an SVE Realm accessing certain SVE or SME
	 * instructions will be reported as SME exception if RMM was REC entered
	 * with PSTATE.SM=1. RMM needs to distinguish between lazy save-restore
	 * for SVE and access to SME.
	 * Some cases:
	 * 1. If SVE is disabled for the realm, then RMM needs to inject UNDEF.
	 * 2. If SVE is enabled for the realm, RMM will restore SVE SIMD context
	 *    of the REC and will resume the Realm (this will get the CPU out of
	 *    streaming mode). While re-trying the faulting instruction if it
	 *    generates a SME exception, then RMM will inject undefined abort
	 *    since SME is not supported for Realm.
	 */
	if ((esr_el2_ec == ESR_EL2_EC_SME) &&
	    (!rec->realm_info.simd_cfg.sve_en ||
	     (rec->active_simd_ctx == rec->aux_data.simd_ctx))) {
		realm_inject_undef_abort();
		return true;
	}

	/*
	 * As REC uses lazy enablement, upon FPU/SVE/SME exception, at this
	 * point the active SIMD context must not be the REC's context
	 */
	assert(rec->active_simd_ctx != rec->aux_data.simd_ctx);

	/* Save the NS SIMD context and restore REC's SIMD context */
	rec->active_simd_ctx = simd_context_switch(rec->active_simd_ctx,
						   rec->aux_data.simd_ctx);

	/*
	 * As the REC SIMD context is now restored, enable SIMD flags in the
	 * plane's cptr based on REC's SIMD configuration.
	 */
	SIMD_ENABLE_CPTR_FLAGS(&rec->realm_info.simd_cfg, rec_active_plane_sysregs(rec)->cptr_el2);

	/*
	 * Return 'true' indicating that this exception has been handled and
	 * execution can continue.
	 */
	return true;
}

void advance_pc(void)
{
	unsigned long pc = read_elr_el2();

	write_elr_el2(pc + 4UL);
}

static void reverse_pc(void)
{
	unsigned long pc = read_elr_el2();

	write_elr_el2(pc - 4UL);
}

static inline bool rsi_handler_needs_fpu(unsigned int id)
{
#ifdef RMM_FPU_USE_AT_REL2
	if ((id == SMC_RSI_ATTEST_TOKEN_CONTINUE) ||
	    (id == SMC_RSI_MEASUREMENT_EXTEND)) {
		return true;
	}
#else
	(void)id;
#endif
	return false;
}

/*
 * Return 'true' if execution should continue in the REC, otherwise return
 * 'false' to go back to the NS caller of REC.Enter.
 */
static bool handle_wfx_exception(struct rec *rec,
				 struct rmi_rec_exit *rec_exit,
				 unsigned long esr)
{
	bool ret;

	if (rec_is_plane_0_active(rec)) {
		/*
		 * WFx calls from Plane 0 are forwarded to the host.
		 *
		 * DEN0137 A4.3.4.1: the host receives ESR.EC and the full
		 * ISS.TI field, RV set for a timed instruction and RN zero
		 * (RYQWST), and for WFIT/WFET the timeout value in gprs[0]
		 * (RBPYBC).
		 */
		rec_exit->esr = esr & (MASK(ESR_EL2_EC) |
				       MASK(ESR_EL2_WFx_TI));

		if ((esr & ESR_EL2_WFx_TI_TIMED_BIT) != 0UL) {
			unsigned int rn =
				(unsigned int)EXTRACT(ESR_EL2_WFx_RN, esr);

			rec_exit->esr |= ESR_EL2_WFx_RV_BIT;

			/* Xt == XZR reads as zero */
			rec_exit->gprs[0] =
				(rn < RMM_REC_SAVED_GEN_REG_COUNT) ?
				rec_active_plane(rec)->regs[rn] : 0UL;
		}

		advance_pc();
		return false;
	}

	/* WFx call from Plane N are forwarded to Plane 0 */
	advance_pc();
	ret = handle_plane_n_exit(rec, rec_exit, RSI_EXIT_SYNC, true);

	if (!ret) {
		/*
		 * handle_plane_e_exit() returned false and therefore RMM needs
		 * to return to Host for Stage 2 fixup. Once the fixup is done,
		 * RMM must retry the same WFx instruction again, so we need to
		 * reverse Plane_N PC here before exiting to the Host.
		 */
		reverse_pc();
	}

	return ret;
}

/*
 * Return 'true' if execution should continue in the REC, otherwise return
 * 'false' to go back to the NS caller of REC.Enter.
 */
static bool handle_hvc_exception(struct rec *rec,
				 struct rmi_rec_exit *rec_exit)
{
	bool ret;

	if (rec_is_plane_0_active(rec)) {
		/* Plane 0 must use the SMC conduit for all services */
		realm_inject_undef_abort();
		return true;
	}

	/*
	 * Handle_plane_n_exit() expects the PC to point to the address of
	 * the instruction following the one that caused the exception. In
	 * the case of an HVC instruction, the PC is already advanced.
	 */
	ret = handle_plane_n_exit(rec, rec_exit, RSI_EXIT_SYNC, true);

	if (!ret) {
		/*
		 * handle_plane_n_exit() returned false and therefore RMM needs
		 * to return to Host for Stage 2 fixup. Once the fixup is done,
		 * RMM must retry the same HVC instruction again, so we need to
		 * reverse Plane_N PC here before exiting to the Host.
		 */
		reverse_pc();
	}

	return ret;
}

/*
 * Return 'true' if no further process of the function pointed to by
 * @function_id is needed.
 */
static bool handle_rsi_from_pn(struct rec *rec, struct rmi_rec_exit *rec_exit,
			       struct rec_plane *plane,
			       unsigned int function_id, bool *p0_return)
{
	/*
	 * SMC calls from plane N cause plane exit to Plane 0 due to
	 * synchronous exception.
	 *
	 * The only exception to this rule is when SMC_RSI_HOST_CALL is
	 * invoked with plane->trap_hc == RSI_NO_TRAP, hence, filter this call.
	 *
	 * Note: RMM does not advance PC for PN,
	 * it is upto P0 to handle SMC and advance PC.
	 */
	if ((function_id == SMC_RSI_HOST_CALL) &&
			(plane->trap_hc == (bool)RSI_NO_TRAP)) {
		return false;
	}

	*p0_return = handle_plane_n_exit(rec, rec_exit,
					 RSI_EXIT_SYNC, true);

	return true;
}

/*
 * Return 'true' if execution should continue in the REC, otherwise return
 * 'false' to go back to the NS caller.
 */
static bool handle_realm_rsi(struct rec *rec, struct rmi_rec_exit *rec_exit)
{
	struct rsi_result res = {UPDATE_REC_RETURN_TO_REALM, 0UL,
				{{[0 ... SMC_RESULT_REGS-1] = 0UL}}};
	struct rec_plane *plane = rec_active_plane(rec);
	unsigned int function_id = (unsigned int)plane->regs[0];
	bool restore_simd_ctx = false;
	unsigned int i;
	bool rec_ret;
	bool p0_ret __unused;

	/*
	 * According to SMCCCv1.1+ if SMC call doesn't return result
	 * in register starting from X4, it must preserve its value.
	 */
	for (i = 4U; i < SMC_RESULT_REGS; ++i) {
		res.smc_res.x[i] = plane->regs[i];
	}

	/* Ignore SVE hint bit, until RMM supports SVE hint bit */
	function_id &= ~SMC_SVE_HINT;

	if (!rec_is_plane_0_active(rec)) {
		bool p0_return;

		if (handle_rsi_from_pn(rec, rec_exit, plane,
						function_id, &p0_return)) {
			return p0_return;
		}
	}

	assert(rec_is_plane_0_active(rec) || (function_id == SMC_RSI_HOST_CALL));

	RSI_LOG_SET(plane->regs);

	/* Ignore SVE hint bit, until RMM supports SVE hint bit */
	function_id &= ~SMC_SVE_HINT;

	if (rsi_handler_needs_fpu(function_id) == true) {
		simd_context_save(rec->active_simd_ctx);
		restore_simd_ctx = true;
	}

	switch (function_id) {
	case SMCCC_VERSION:
		res.action = UPDATE_REC_RETURN_TO_REALM;
		res.smc_res.x[0] = SMCCC_VERSION_NUMBER;
		break;
	case SMC32_PSCI_FID_MIN ... SMC32_PSCI_FID_MAX:
	case SMC64_PSCI_FID_MIN ... SMC64_PSCI_FID_MAX:
		handle_psci(rec, rec_exit, &res);
		break;
	case SMC_RSI_VERSION:
		handle_rsi_version(rec, &res);
		break;
	case SMC_RSI_FEATURES:
		handle_rsi_features(rec, &res);
		break;
	case SMC_RSI_ATTEST_TOKEN_INIT:
		handle_rsi_attest_token_init(rec, &res);
		break;
	case SMC_RSI_ATTEST_TOKEN_CONTINUE:
		handle_rsi_attest_token_continue(rec, rec_exit, &res);
		break;
	case SMC_RSI_MEASUREMENT_READ:
		handle_rsi_measurement_read(rec, &res);
		break;
	case SMC_RSI_MEASUREMENT_EXTEND:
		handle_rsi_measurement_extend(rec, &res);
		break;
	case SMC_RSI_REALM_CONFIG:
		handle_rsi_realm_config(rec, &res);
		break;
	case SMC_RSI_IPA_STATE_SET:
		handle_rsi_ipa_state_set(rec, rec_exit, &res);
		break;
	case SMC_RSI_IPA_STATE_GET:
		handle_rsi_ipa_state_get(rec, &res);
		break;
	case SMC_RSI_HOST_CALL:
		handle_rsi_host_call(rec, rec_exit, &res);
		break;
	case SMC_RSI_MEM_GET_PERM_VALUE:
		handle_rsi_mem_get_perm_value(rec, &res);
		break;
	case SMC_RSI_MEM_SET_PERM_INDEX:
		handle_rsi_mem_set_perm_index(rec, rec_exit, &res);
		break;
	case SMC_RSI_MEM_SET_PERM_VALUE:
		handle_rsi_mem_set_perm_value(rec, &res);
		break;
	case SMC_RSI_PLANE_ENTER:
		handle_rsi_plane_enter(rec, &res);
		break;
	case SMC_RSI_PLANE_SYSREG_READ:
		handle_rsi_plane_sysreg_read(rec, &res);
		break;
	case SMC_RSI_PLANE_SYSREG_WRITE:
		handle_rsi_plane_sysreg_write(rec, &res);
		break;
	case SMC_RSI_ARCH_DEV_ACTIVATE:
		handle_rsi_arch_dev_activate(rec, &res);
		break;
	case SMC_RSI_VDEV_DMA_ENABLE:
		handle_rsi_vdev_dma_enable(rec, rec_exit, &res);
		break;
	case SMC_RSI_VDEV_DMA_DISABLE:
		handle_rsi_vdev_dma_disable(rec, rec_exit, &res);
		break;
	case SMC_RSI_VDEV_GET_INFO:
		handle_rsi_vdev_get_info(rec, rec_exit, &res);
		break;
	case SMC_RSI_VDEV_VALIDATE_MAPPING:
		handle_rsi_vdev_validate_mapping(rec, rec_exit, &res);
		break;
	default:
		res.action = UPDATE_REC_RETURN_TO_REALM;
		res.smc_res.x[0] = SMC_UNKNOWN;
		break;
	}

	if (restore_simd_ctx) {
		simd_context_restore(rec->active_simd_ctx);
	}

	/*
	 * If the plane didn't change, either emulate a stage 2 abort or
	 * advance PC. If handle_* opted to change planes, leave PC alone.
	 */
	if (((unsigned int)res.action & FLAG_PLANE_CHANGED) == 0U) {
		if (((unsigned int)res.action & FLAG_STAGE_2_ABORT) != 0U) {
			/*
			 * The RSI call cannot prograess because the IPA that
			 * was provided by the Realm has invalid mapping.
			 * Emulate the data abort against that IPA so that the
			 * host can bring the page in.
			 *
			 * All RSI calls except SMC_RSI_PLANE_ENTER hold the
			 * IPA in X1.
			 */
			unsigned int ipa_reg =
				(function_id == SMC_RSI_PLANE_ENTER) ? 2U : 1U;
			unsigned long ipa = plane->regs[ipa_reg];

			emulate_stage2_data_abort(rec_exit, res.rtt_level, ipa);
		} else {
			advance_pc();
		}
	}

	/* Update REC registers if requested */
	if (((unsigned int)res.action & FLAG_UPDATE_REC) != 0U) {
		for (i = 0U; i < SMC_RESULT_REGS; ++i) {
			plane->regs[i] = res.smc_res.x[i];
		}
	}

	rec_ret = (((unsigned int)res.action & FLAG_EXIT_TO_HOST) == 0U);
	p0_ret = (((unsigned int)res.action &
		   (FLAG_EXIT_TO_HOST | FLAG_PLANE_CHANGED)) == 0U);

	RSI_LOG_EXIT(function_id, plane->regs, p0_ret);

	return rec_ret;
}

/*
 * Return 'true' if the RMM handled the exception,
 * 'false' to return to the Non-secure host.
 */
static bool handle_exception_sync(struct rec *rec, struct rmi_rec_exit *rec_exit)
{
	const unsigned long esr = read_esr_el2();

	switch (esr & MASK(ESR_EL2_EC)) {
	case ESR_EL2_EC_WFX:
		return handle_wfx_exception(rec, rec_exit, esr);
	case ESR_EL2_EC_HVC:
		return handle_hvc_exception(rec, rec_exit);
	case ESR_EL2_EC_SMC:
		return handle_realm_rsi(rec, rec_exit);
	case ESR_EL2_EC_SYSREG: {
		bool ret = handle_sysreg_access_trap(rec, rec_exit, esr);
		return ret;
	}
	case ESR_EL2_EC_INST_ABORT:
		return handle_instruction_abort(rec, rec_exit, esr);
	case ESR_EL2_EC_DATA_ABORT:
		return handle_data_abort(rec, rec_exit, esr);
	case ESR_EL2_EC_FPU:
	case ESR_EL2_EC_SVE:
	case ESR_EL2_EC_SME:
		return handle_simd_exception(rec, rec_exit, esr);
	default:
		/*
		 * TODO: Check if there are other exit reasons we could
		 * encounter here and handle them appropriately
		 */
		break;
	}

	VERBOSE("Unhandled sync exit ESR: %08lx (EC: %lx ISS: %lx)\n",
		esr, EXTRACT(ESR_EL2_EC, esr), EXTRACT(ESR_EL2_ISS, esr));

	/*
	 * Zero values in esr, far & hpfar of 'rec_exit' structure
	 * will be returned to the NS host.
	 * The only information that may leak is when there was
	 * some unhandled/unknown reason for the exception.
	 */
	return false;
}

/*
 * Return 'true' if the RMM handled the exception, 'false' to return to the
 * Non-secure host.
 */
static bool handle_exception_serror_lel(struct rec *rec, struct rmi_rec_exit *rec_exit)
{
	const unsigned long esr = read_esr_el2();

	if ((esr & ESR_EL2_SERROR_IDS_BIT) != 0UL) {
		/*
		 * Implementation defined content of the esr.
		 */
		system_abort();
	}

	if ((esr & MASK(ESR_EL2_SERROR_DFSC)) != ESR_EL2_SERROR_DFSC_ASYNC) {
		/*
		 * Either Uncategorized or Reserved fault status code.
		 */
		system_abort();
	}

	switch (esr & MASK(ESR_EL2_SERROR_AET)) {
	case ESR_EL2_SERROR_AET_UEU:	/* Unrecoverable RAS Error */
	case ESR_EL2_SERROR_AET_UER:	/* Recoverable RAS Error */
		/*
		 * The abort is fatal to the current S/W. Inject the SError into
		 * the Realm so it can e.g. shut down gracefully or localize the
		 * problem at the specific EL0 application.
		 *
		 * Note: Consider shutting down the Realm here to avoid
		 * the host's attack on unstable Realms.
		 */
		inject_serror(rec, esr);
		/*
		 * Fall through.
		 */
	case ESR_EL2_SERROR_AET_CE:	/* Corrected RAS Error */
	case ESR_EL2_SERROR_AET_UEO:	/* Restartable RAS Error */
		/*
		 * Report the exception to the host.
		 */
		rec_exit->esr = esr & ESR_SERROR_MASK;
		break;
	case ESR_EL2_SERROR_AET_UC:	/* Uncontainable RAS Error */
		/*
		 * Fall through.
		 */
	default:
		/*
		 * Unrecognized Asynchronous Error Type
		 */
		system_abort();
	}

	return false;
}

static bool handle_exception_irq_lel(struct rec *rec, struct rmi_rec_exit *rec_exit)
{
	(void)rec;

	rec_exit->exit_reason = RMI_EXIT_IRQ;

	/*
	 * With GIC all virtual interrupt programming
	 * must go via the NS hypervisor.
	 */
	return false;
}

/* Returns 'true' when returning to Realm (S) and false when to NS */
bool handle_realm_exit(struct rec *rec, struct rmi_rec_exit *rec_exit, int exception)
{
	struct rec_plane *plane = rec_active_plane(rec);

	switch (exception) {
	case ARM_EXCEPTION_SYNC_LEL: {
		bool ret;

		rec_exit->exit_reason = RMI_EXIT_SYNC;
		/* ESR_EL2 is properly sainitized through handle_exception_sync() */
		ret = handle_exception_sync(rec, rec_exit);
		if (!ret) {
			plane->last_run_info.esr = read_esr_el2();
			/*
			 * Clear the ISV bit in last_run_info so that on next REC entry
			 * RMM doesn't allow MMIO emulation for invalid cases.
			 */
			if ((rec_exit->esr & ESR_EL2_ABORT_ISV_BIT) == 0UL) {
				plane->last_run_info.esr &= ~ESR_EL2_ABORT_ISV_BIT;
			}
			plane->last_run_info.far = read_far_el2();
			plane->last_run_info.hpfar = read_hpfar_el2();
		}
		return ret;

		/*
		 * TODO: Much more detailed handling of exit reasons.
		 */
	}
	case ARM_EXCEPTION_IRQ_LEL:
		return handle_exception_irq_lel(rec, rec_exit);
	case ARM_EXCEPTION_FIQ_LEL:
		rec_exit->exit_reason = RMI_EXIT_FIQ;
		break;
	case ARM_EXCEPTION_SERROR_LEL: {
		const unsigned long esr = read_esr_el2();
		bool ret;

		rec_exit->exit_reason = RMI_EXIT_SERROR;
		/* ESR_EL2 is properly sainitized through handle_exception_serror_lel() */
		ret = handle_exception_serror_lel(rec, rec_exit);
		if (!ret) {
			plane->last_run_info.esr = esr;
			plane->last_run_info.far = read_far_el2();
			plane->last_run_info.hpfar = read_hpfar_el2();
		}
		return ret;
	}
	default:
		INFO("Unrecognized exit reason: %d\n", exception);
		break;
	}

	return false;
}

/*
 * Populate the Plane exit syndrome from the saved Plane N state. The caller
 * must validate exit_reason as RSI_EXIT_SYNC, RSI_EXIT_IRQ or RSI_EXIT_HOST
 * and zero the syndrome fields not defined for the reason.
 */
static void handle_plane_exit_syndrome(struct rsi_plane_exit *exit,
				       struct rec_plane *plane,
				       unsigned int exit_reason)
{
	unsigned long esr = plane->plane_exit_info.esr;
	unsigned long ec = esr & MASK(ESR_EL2_EC);

	/* The validated exit reason fits in the one-byte ABI field. */
	exit->reason = (unsigned char)exit_reason;
	exit->elr_el2 = plane->pc;

	if ((exit_reason == RSI_EXIT_SYNC) ||
	    (exit_reason == RSI_EXIT_HOST)) {
		exit->esr_el2 = esr;
		exit->pstate = plane->pstate;
	}

	if (exit_reason == RSI_EXIT_SYNC) {
		if ((ec == ESR_EL2_EC_DATA_ABORT) &&
		    ((esr & ESR_EL2_ABORT_ISV_BIT) != 0UL)) {
			exit->far_el2 = plane->plane_exit_info.far;
		}

		if ((ec == ESR_EL2_EC_DATA_ABORT) ||
		    (ec == ESR_EL2_EC_INST_ABORT)) {
			exit->hpfar_el2 = plane->plane_exit_info.hpfar;
		}
	}

	exit->sctlr_el1 = plane->plane_exit_info.sctlr_el1;
	exit->vbar_el1 = plane->plane_exit_info.vbar_el1;
	exit->elr_el1 = plane->plane_exit_info.elr_el1;
	exit->pmu_ovf_status = plane->plane_exit_info.pmu_ovf_status;
}

/*
 * Validate the Plane exit reason and populate the syndrome from saved state.
 * The caller must zero the exit syndrome fields and provide the exiting Plane N.
 */
static void do_handle_plane_exit(unsigned int exit_reason,
				 struct rsi_plane_exit *exit,
				 struct rec_plane *plane)
{
	assert((exit_reason == RSI_EXIT_SYNC) ||
	       (exit_reason == RSI_EXIT_IRQ) ||
	       (exit_reason == RSI_EXIT_HOST));
	handle_plane_exit_syndrome(exit, plane, exit_reason);
}

/* Report the exiting plane's saved physical and virtual timer registers. */
static void copy_timer_state_to_plane_exit(STRUCT_TYPE sysreg_state *sysregs,
					   struct rsi_plane_exit *exit)
{
	exit->cntp_ctl = sysregs->pp_sysregs.cntp_ctl_el0;
	exit->cntp_cval = sysregs->pp_sysregs.cntp_cval_el0;
	exit->cntv_ctl = sysregs->pp_sysregs.cntv_ctl_el0;
	exit->cntv_cval = sysregs->pp_sysregs.cntv_cval_el0;
}

/* Populate the exit GPR, timer and GIC fields from the same plane's saved state. */
static void copy_state_to_plane_exit(struct rec_plane *plane,
				     STRUCT_TYPE sysreg_state *sysreg,
				     struct rsi_plane_exit *exit)
{
	for (unsigned int i = 0; i < RSI_PLANE_NR_GPRS; i++) {
		exit->gprs[i] = plane->regs[i];
	}

	copy_timer_state_to_plane_exit(sysreg, exit);
	gic_copy_state_to_plane_exit(&sysreg->gicstate,
			(unsigned long *)&exit->gicv3_lrs,
			&exit->gicv3_hcr,
			&exit->gicv3_misr,
			&exit->gicv3_vmcr);
}

/*
 * Handles the exit from plane N
 * The caller must hold the REC reference, with Plane N active.
 * @exit_reason must be RSI_EXIT_SYNC, RSI_EXIT_IRQ or RSI_EXIT_HOST.
 *
 * If 'true' is returned:
 * - The Realm has switched to Plane 0. This include changes to the
 *   entire state of the platform, such as the timers or the GIC.
 * - The Realm can continue running
 *
 * If 'false' is returned:
 * - The Realm has remained on Plane N because the stage 2 mapping of
 *   `rsi_plane_run` page is not valid.
 * - The data abort against the `rsi_plane_run` page be emulated.
 * - The RMM should return to the host so that the host can fix the mapping.
 * - The caller must ensure that Plane N executes the same
 *   instruction the next time the Realm is scheduled.
 *
 * @save_restore_plane_state indicates whether the Plane N state needs to be
 * saved. It is false when this function is invoked from an RMI handler as
 * the Plane N state would have already been saved as part of previous exit.
 * It is true, when invoked from an RSI handler or if invoked from rec_enter
 * after Plane N has been restored.
 *
 * Note that this function expects the PC on Plane N to point to the instruction
 * after the one that caused the exception.
 * The successful walk pins the run buffer through its locked leaf RTT. Map
 * its PA directly, including while its tracking representation is changing.
 */
bool handle_plane_n_exit(struct rec *rec,
			 struct rmi_rec_exit *rec_exit,
			 unsigned int exit_reason,
			 bool save_restore_plane_state)
{
	enum s2_walk_status walk_status;
	struct s2_walk_result walk_res;
	struct rec_plane *plane_0, *plane_n;
	STRUCT_TYPE sysreg_state *sysreg_0, *sysreg_n;
	unsigned long run_ipa, ret;
	struct rsi_plane_run *run;
	bool plane_n_gic_owner;

	assert(!rec_is_plane_0_active(rec));

	plane_0 = rec_plane_0(rec);
	plane_n = rec_active_plane(rec);
	sysreg_0 = rec_plane_0_sysregs(rec);
	sysreg_n = rec_active_plane_sysregs(rec);
	plane_n_gic_owner = (rec->gic_owner != PLANE_0_ID);

	/* RSI_PLANE_ENTER receives the run structure IPA on the second arg */
	run_ipa = plane_0->regs[2];

	/*
	 * Find the rsi_plane_run page where we should report the
	 * plane N exit to Plane 0.
	 */
	walk_status = realm_ipa_to_pa(rec, run_ipa, &walk_res);

	/*
	 * Alignment and Protected IPA checks were done by
	 * handle_rsi_plane_enter
	 */
	assert(walk_status != WALK_INVALID_PARAMS);

	if ((walk_res.ripas_val == RIPAS_EMPTY) ||
	    (walk_res.ripas_val == RIPAS_DEV)) {
		/*
		 * Plane 0 has set the ripas of `rsi_plane_run` granule
		 * to "empty" or device memory.
		 * Exit to Plane 0 with error. The content of
		 * Plane N will be lost.
		 */
		ret = RSI_ERROR_INPUT;
		goto out_return_to_plane_0;
	} else if (walk_status == WALK_FAIL) {
		/* `rsi_plane_run` page is destroyed or unassigned_ram s2tte */
		emulate_stage2_data_abort(rec_exit, walk_res.rtt_level, run_ipa);

		return false;
	}

	assert(walk_status == WALK_SUCCESS);

	ret = RSI_SUCCESS;

	/* Save Plane N state to REC */
	if (save_restore_plane_state) {
		save_realm_state(rec, plane_n, sysreg_n);
		/*
		 * Save the gic state regardless of whether the PN owned gic or not.
		 * This makes it easier to reflect the gic_state to plane_exit params.
		 */
		gic_save_state(&sysreg_n->gicstate);
	}

	/* Map rsi_plane_run granule to RMM address space */
	run = (struct rsi_plane_run *)buffer_granule_mecid_map_addr(walk_res.pa, SLOT_REALM,
		rec->realm_info.primary_s2_ctx.mecid);

	/* Zero the exit structure */
	(void)memset((void *)&run->exit, 0, sizeof(struct rsi_plane_exit));

	/* Copy target Plane state to exit structure */
	copy_state_to_plane_exit(plane_n, sysreg_n, &run->exit);

	/* Populate other fields of exit structure */
	do_handle_plane_exit(exit_reason, &run->exit, plane_n);

	/* Unmap rsi_plane_run granule */
	buffer_unmap(run);

	/* Unlock last level RTT */
	granule_unlock(walk_res.llt);

out_return_to_plane_0:
	/* Return values to Plane 0 */
	plane_0->regs[0] = ret;
	plane_0->regs[1] = 0UL;
	plane_0->regs[2] = 0UL;
	plane_0->regs[3] = 0UL;

	/* Return GIC ownership to Plane 0 if it was owned by the previous plane */
	if (plane_n_gic_owner) {
		rec->gic_owner = PLANE_0_ID;
	}

	if (!plane_n->trap_simd) {
		/*
		 * If SIMD exceptions were not trapped to P0, propagate
		 * current Plane N cptr_el2 to P0's one.
		 */
		sysreg_0->cptr_el2 = sysreg_n->cptr_el2;
	}

	/* Deactivate plane N */
	rec_deactivate_plane_n(rec);

	/* Advance the PC on Plane 0 */
	plane_0->pc = plane_0->pc + 4UL;

	/* Restore Plane 0 state from REC */
	if (save_restore_plane_state) {
		restore_realm_state(rec, plane_0, sysreg_0);

		assert(rec->ns != NULL);

		/* Restore NS vGIC state if Pn did not own the GIC. */
		if (!plane_n_gic_owner) {
			gic_restore_state(&rec->ns->sysregs.gicstate);
		}
		/* If Pn owned the GIC, retain its state for the new owner, P0. */

		/*
		 * Since we are returning to P0, we need to undo
		 * multiplex_el2_timer(), so we restore NS timer.
		 */
		hyp_timer_restore_state(&rec->ns->el2_timer);
	}

	return true;
}
