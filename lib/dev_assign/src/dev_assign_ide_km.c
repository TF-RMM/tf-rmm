/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <dev_assign_ide.h>
#include <firme.h>
#include <rmm_el3_ifc.h>

/* Program an IDE key via FIRME or legacy EL3; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			    unsigned long kslot, unsigned long kdir,
			    unsigned long ide_sub_sid,
			    unsigned long ide_sid,
			    struct el3_ifc_rp_ide_key *key,
			    struct el3_ifc_rp_ide_iv *iv)
{
	int rc;

	if (firme_supports_ide_service()) {
		unsigned long keyset_id = FIRME_IDE_MAKE_KEYSET_ID(
			(uint8_t)kslot, (uint8_t)kdir, (uint8_t)ide_sub_sid,
			(uint8_t)ide_sid, (uint16_t)rp_id, (uint8_t)0);

		rc = rmm_el3_ifc_firme_ide_key_prog(ecam_addr, keyset_id,
						 key, 0UL);

		if ((rc == E_RMM_OK) || (rc == E_RMM_INVAL) ||
		    (rc == E_RMM_NOTSUP) || (rc == E_RMM_BUSY)) {
			return rc;
		}
	} else {
		rc = rmm_el3_ifc_legacy_ide_key_prog(ecam_addr, rp_id, kslot, kdir,
					     ide_sub_sid, ide_sid, key, iv);

		/*
		 * Convert E_RMM_AGAIN to E_RMM_BUSY for legacy SMC IDE KM
		 * interface to have unified error handling by the caller.
		 */
		if (rc == E_RMM_AGAIN) {
			rc = E_RMM_BUSY;
		}

		if ((rc == E_RMM_OK) || (rc == E_RMM_FAULT) ||
		    (rc == E_RMM_INVAL) || (rc == E_RMM_BUSY) ||
		    (rc == E_RMM_IN_PROGRESS)) {
			return rc;
		}
	}

	return E_RMM_UNK;
}

/* Activate an IDE keyset via FIRME or legacy EL3; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_set_go(unsigned long ecam_addr, unsigned long rp_id,
			      unsigned long kslot, unsigned long kdir,
			      unsigned long ide_sub_sid,
			      unsigned long ide_sid)
{
	int rc;

	if (firme_supports_ide_service()) {
		unsigned long keyset_id = FIRME_IDE_MAKE_KEYSET_ID(
			(uint8_t)kslot, (uint8_t)kdir, (uint8_t)ide_sub_sid,
			(uint8_t)ide_sid, (uint16_t)rp_id, (uint8_t)0);

		rc = rmm_el3_ifc_firme_ide_key_go(ecam_addr, keyset_id,
						 0UL);

		if ((rc == E_RMM_OK) || (rc == E_RMM_INVAL) ||
		    (rc == E_RMM_NOTSUP) || (rc == E_RMM_BUSY) ||
		    (rc == E_RMM_DENIED)) {
			return rc;
		}
	} else {
		rc = rmm_el3_ifc_legacy_ide_key_go(ecam_addr, rp_id, kslot, kdir,
					   ide_sub_sid, ide_sid);

		/*
		 * Convert E_RMM_AGAIN to E_RMM_BUSY for legacy SMC IDE KM
		 * interface to have unified error handling by the caller.
		 */
		if (rc == E_RMM_AGAIN) {
			rc = E_RMM_BUSY;
		}

		if ((rc == E_RMM_OK) || (rc == E_RMM_FAULT) ||
		    (rc == E_RMM_INVAL) || (rc == E_RMM_BUSY) ||
		    (rc == E_RMM_IN_PROGRESS)) {
			return rc;
		}
	}

	return E_RMM_UNK;
}

/* Stop an IDE keyset via FIRME or legacy EL3; return an RMM errno. */
/* cppcheck-suppress misra-c2012-8.7 */
int dev_assign_ide_key_set_stop(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid)
{
	int rc;

	if (firme_supports_ide_service()) {
		unsigned long keyset_id = FIRME_IDE_MAKE_KEYSET_ID(
			(uint8_t)kslot, (uint8_t)kdir, (uint8_t)ide_sub_sid,
			(uint8_t)ide_sid, (uint16_t)rp_id, (uint8_t)0);

		rc = rmm_el3_ifc_firme_ide_key_stop(ecam_addr, keyset_id,
						 0UL);

		if ((rc == E_RMM_OK) || (rc == E_RMM_INVAL) ||
		    (rc == E_RMM_NOTSUP) || (rc == E_RMM_BUSY) ||
		    (rc == E_RMM_DENIED)) {
			return rc;
		}
	} else {
		rc = rmm_el3_ifc_legacy_ide_key_stop(ecam_addr, rp_id, kslot, kdir,
					     ide_sub_sid, ide_sid);

		/*
		 * Convert E_RMM_AGAIN to E_RMM_BUSY for legacy SMC IDE KM
		 * interface to have unified error handling by the caller.
		 */
		if (rc == E_RMM_AGAIN) {
			rc = E_RMM_BUSY;
		}

		if ((rc == E_RMM_OK) || (rc == E_RMM_FAULT) ||
		    (rc == E_RMM_INVAL) || (rc == E_RMM_BUSY) ||
		    (rc == E_RMM_IN_PROGRESS)) {
			return rc;
		}
	}

	return E_RMM_UNK;
}
