/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <firme.h>
#include <rmm_el3_ifc.h>

/* Poll one keyset; handle_ret is written only on success. Return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int rmm_el3_ifc_firme_ide_poll(unsigned long ecam_addr,
			       unsigned long keyset_id,
			       unsigned long *handle_ret)
{
	uint64_t firme_rc;
	/*
	 * ALP4 Table 8.22 returns Handle and poll-any Keyset ID only on SUCCESS.
	 * Use specific-keyset polling to associate error responses with requests.
	 */
	/* cppcheck-suppress misra-c2012-9.3 */
	struct smc_args args = SMC_ARGS_3(ecam_addr, 0UL, keyset_id);
	struct smc_result res;

	monitor_call_with_arg_res(SMC_FIRME_IDE_KEYSET_POLL, &args, &res);
	/* The Handle output is valid only with FIRME_SUCCESS. */
	if (res.x[0] == FIRME_SUCCESS) {
		*handle_ret = res.x[1];
	}

	firme_rc = res.x[0];
	return firme_errno_to_rmm_errno(firme_rc);
}

/* Program a legacy Root Port key and IV; return the raw legacy RMM status. */
int rmm_el3_ifc_legacy_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
				    unsigned long kslot, unsigned long kdir,
				    unsigned long ide_sub_sid,
				    unsigned long ide_sid,
				    struct el3_ifc_rp_ide_key *key,
				    struct el3_ifc_rp_ide_iv *iv)
{
	int rc;
	struct smc_args args;
	struct smc_result res;
	unsigned long stream_info;

	stream_info = EL3_IFC_IDE_MAKE_STREAM_INFO((uint8_t)kslot, (uint8_t)kdir,
						   (uint8_t)ide_sub_sid,
						   (uint8_t)ide_sid);

	args = SMC_ARGS_9(
		ecam_addr,
		rp_id,
		stream_info,
		key->kq_w0,
		key->kq_w1,
		key->kq_w2,
		key->kq_w3,
		iv->iq_w0,
		iv->iq_w1
	);

	monitor_call_with_arg_res(SMC_RMM_RP_IDE_KEY_PROG, &args, &res);
	/* coverity[uninit_use:SUPPRESS] */
	rc = (int)res.x[0];

	return rc;
}

/* Program a FIRME keyset with the caller-provided handle; return an RMM errno. */
int rmm_el3_ifc_firme_ide_key_prog(unsigned long ecam_addr,
				   unsigned long keyset_id,
				   struct el3_ifc_rp_ide_key *key,
				   unsigned long handle)
{
	uint64_t firme_rc;
	struct smc_args args;
	struct smc_result res;

	args = SMC_ARGS_8(ecam_addr, 0, keyset_id, key->kq_w0, key->kq_w1,
			  key->kq_w2, key->kq_w3, handle);

	monitor_call_with_arg_res(SMC_FIRME_IDE_KEYSET_PROG, &args, &res);
	/* coverity[uninit_use:SUPPRESS] */
	firme_rc = res.x[0];

	return firme_errno_to_rmm_errno(firme_rc);
}

/* Activate a legacy Root Port keyset; return the raw legacy RMM status. */
int rmm_el3_ifc_legacy_ide_key_go(unsigned long ecam_addr, unsigned long rp_id,
				  unsigned long kslot, unsigned long kdir,
				  unsigned long ide_sub_sid,
				  unsigned long ide_sid)
{
	unsigned long stream_info;
	int rc;

	stream_info = EL3_IFC_IDE_MAKE_STREAM_INFO((uint8_t)kslot, (uint8_t)kdir,
						   (uint8_t)ide_sub_sid,
						   (uint8_t)ide_sid);

	rc = (int)monitor_call(SMC_RMM_RP_IDE_KEY_SET_GO, ecam_addr, rp_id,
			       stream_info, 0UL, 0UL, 0UL);

	return rc;
}

/* Activate a FIRME keyset with the caller-provided handle; return an RMM errno. */
int rmm_el3_ifc_firme_ide_key_go(unsigned long ecam_addr, unsigned long keyset_id,
				 unsigned long handle)
{
	uint64_t firme_rc;

	firme_rc = monitor_call(SMC_FIRME_IDE_KEYSET_GO, ecam_addr, 0,
				keyset_id, handle, 0UL, 0UL);

	return firme_errno_to_rmm_errno(firme_rc);
}

/* Stop a legacy Root Port keyset; return the raw legacy RMM status. */
int rmm_el3_ifc_legacy_ide_key_stop(unsigned long ecam_addr, unsigned long rp_id,
				    unsigned long kslot, unsigned long kdir,
				    unsigned long ide_sub_sid,
				    unsigned long ide_sid)
{
	unsigned long stream_info;
	int rc;

	stream_info = EL3_IFC_IDE_MAKE_STREAM_INFO((uint8_t)kslot, (uint8_t)kdir,
						   (uint8_t)ide_sub_sid,
						   (uint8_t)ide_sid);

	rc = (int)monitor_call(SMC_RMM_RP_IDE_KEY_SET_STOP, ecam_addr, rp_id,
			       stream_info, 0UL, 0UL, 0UL);

	return rc;
}

/* Stop a FIRME keyset with the caller-provided handle; return an RMM errno. */
int rmm_el3_ifc_firme_ide_key_stop(unsigned long ecam_addr,
				   unsigned long keyset_id,
				   unsigned long handle)
{
	uint64_t firme_rc;

	firme_rc = monitor_call(SMC_FIRME_IDE_KEYSET_STOP, ecam_addr, 0,
				keyset_id, handle, 0UL, 0UL);

	return firme_errno_to_rmm_errno(firme_rc);
}
