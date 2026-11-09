/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <firme.h>
#include <rmm_el3_ifc.h>

/*
 * Poll one reserved asynchronous keyset. Legacy polling is unsupported and
 * makes no SMC. Write handle_ret only on success; return an RMM errno.
 */
/* cppcheck-suppress misra-c2012-8.7 */
int rmm_el3_ifc_ide_poll(unsigned long ecam_addr,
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

	assert(handle_ret != NULL);
	if (!rmm_el3_ifc_ide_firme_supported()) {
		return E_RMM_NOTSUP;
	}

	monitor_call_with_arg_res(SMC_FIRME_IDE_KEYSET_POLL, &args, &res);
	/* The Handle output is valid only with FIRME_SUCCESS. */
	if (res.x[0] == FIRME_SUCCESS) {
		*handle_ret = res.x[1];
	}

	firme_rc = res.x[0];
	return firme_errno_to_rmm_errno(firme_rc);
}

/* Program a legacy Root Port key and IV; return the raw legacy RMM status. */
static int legacy_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			       unsigned long kslot, unsigned long kdir,
			       unsigned long ide_sub_sid,
			       unsigned long ide_sid,
			       const struct el3_ifc_rp_ide_key *key,
			       const struct el3_ifc_rp_ide_iv *iv)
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
static int firme_ide_key_prog(unsigned long ecam_addr,
			      unsigned long keyset_id,
			      const struct el3_ifc_rp_ide_key *key,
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
static int legacy_ide_key_go(unsigned long ecam_addr, unsigned long rp_id,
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
static int firme_ide_key_go(unsigned long ecam_addr, unsigned long keyset_id,
			    unsigned long handle)
{
	uint64_t firme_rc;

	firme_rc = monitor_call(SMC_FIRME_IDE_KEYSET_GO, ecam_addr, 0,
				keyset_id, handle, 0UL, 0UL);

	return firme_errno_to_rmm_errno(firme_rc);
}

/* Stop a legacy Root Port keyset; return the raw legacy RMM status. */
static int legacy_ide_key_stop(unsigned long ecam_addr, unsigned long rp_id,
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
static int firme_ide_key_stop(unsigned long ecam_addr,
			      unsigned long keyset_id,
			      unsigned long handle)
{
	uint64_t firme_rc;

	firme_rc = monitor_call(SMC_FIRME_IDE_KEYSET_STOP, ecam_addr, 0,
				keyset_id, handle, 0UL, 0UL);

	return firme_errno_to_rmm_errno(firme_rc);
}

/* Report FIRME IDE service support, including polling, after discovery. */
bool rmm_el3_ifc_ide_firme_supported(void)
{
	return firme_supports_ide_service();
}

/*
 * Return the advertised IDE concurrency limit from cached feature register 1.
 * Ignore unused bits; zero also covers absent discovery data or legacy mode.
 */
/* cppcheck-suppress misra-c2012-8.7 */
uint16_t rmm_el3_ifc_ide_max_ops(void)
{
	unsigned long features;

	if (!rmm_el3_ifc_ide_firme_supported()) {
		return 0U;
	}
	features = firme_get_feature_register(FIRME_IDE_SERVICE_ID, 1U);
	return (uint16_t)EXTRACT(FIRME_IDE_FR1_MAX_CONCURRENT_OP_CNT, features);
}

/* Encode a valid logical keyset as an opaque asynchronous request identity. */
unsigned long rmm_el3_ifc_ide_keyset_id(const struct rmm_el3_ide_keyset *keyset)
{
	assert(keyset != NULL);
	return FIRME_IDE_MAKE_KEYSET_ID((uint8_t)keyset->kslot,
		(uint8_t)keyset->kdir, (uint8_t)keyset->ide_sub_sid,
		(uint8_t)keyset->ide_sid, (uint16_t)keyset->rp_id, (uint8_t)0);
}

/*
 * Select and issue one firmware submission. The caller serializes the keyset
 * and tracks accepted async work with handle. The caller must pass handle zero
 * on legacy firmware, where AGAIN means retrying the submission rather than
 * polling it. Assert this internal caller precondition.
 * Return normalized RMM statuses, reserving IN_PROGRESS and OP_CONFLICT for FIRME.
 */
/* cppcheck-suppress misra-c2012-8.7 */
int rmm_el3_ifc_ide_submit(unsigned long ecam_addr,
			   const struct rmm_el3_ide_keyset *keyset,
			   enum rmm_el3_ide_command command,
			   const struct el3_ifc_rp_ide_key *key,
			   const struct el3_ifc_rp_ide_iv *iv,
			   unsigned long handle)
{
	int rc;

	assert(keyset != NULL);
	if ((command == RMM_EL3_IDE_KEY_PROG) && ((key == NULL) || (iv == NULL))) {
		return E_RMM_INVAL;
	}
	if (rmm_el3_ifc_ide_firme_supported()) {
		unsigned long keyset_id = rmm_el3_ifc_ide_keyset_id(keyset);

		switch (command) {
		case RMM_EL3_IDE_KEY_PROG:
			rc = firme_ide_key_prog(ecam_addr, keyset_id, key, handle);
			break;
		case RMM_EL3_IDE_KEY_SET_GO:
			rc = firme_ide_key_go(ecam_addr, keyset_id, handle);
			break;
		case RMM_EL3_IDE_KEY_SET_STOP:
			rc = firme_ide_key_stop(ecam_addr, keyset_id, handle);
			break;
		default:
			return E_RMM_INVAL;
		}
		if ((rc == E_RMM_NOTSUP) || (rc == E_RMM_IN_PROGRESS) ||
		    (rc == E_RMM_OP_CONFLICT) ||
		    ((command != RMM_EL3_IDE_KEY_PROG) && (rc == E_RMM_DENIED))) {
			return rc;
		}
	} else {
		/* Legacy calls cannot retain work associated with an async handle. */
		assert(handle == 0UL);
		switch (command) {
		case RMM_EL3_IDE_KEY_PROG:
			rc = legacy_ide_key_prog(ecam_addr, keyset->rp_id,
				keyset->kslot, keyset->kdir, keyset->ide_sub_sid,
				keyset->ide_sid, key, iv);
			break;
		case RMM_EL3_IDE_KEY_SET_GO:
			rc = legacy_ide_key_go(ecam_addr, keyset->rp_id,
				keyset->kslot, keyset->kdir, keyset->ide_sub_sid,
				keyset->ide_sid);
			break;
		case RMM_EL3_IDE_KEY_SET_STOP:
			rc = legacy_ide_key_stop(ecam_addr, keyset->rp_id,
				keyset->kslot, keyset->kdir, keyset->ide_sub_sid,
				keyset->ide_sid);
			break;
		default:
			return E_RMM_INVAL;
		}
		if (rc == E_RMM_AGAIN) {
			rc = E_RMM_BUSY;
		}
		if (rc == E_RMM_FAULT) {
			return rc;
		}
	}
	if ((rc == E_RMM_OK) || (rc == E_RMM_INVAL) ||
	    (rc == E_RMM_BUSY)) {
		return rc;
	}
	return E_RMM_UNK;
}
