/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_IDE_H
#define DEV_ASSIGN_IDE_H

struct el3_ifc_rp_ide_key;
struct el3_ifc_rp_ide_iv;

/*
 * Set the key/IV info for a stream. The key is 256 bits and IV is 96 bits. The
 * caller needs to call this SMC to program this key to the {Rx, Tx} ports and
 * for each sub-stream corresponding to a single keyset.
 *
 * Args:
 *	- ecam_addr	Identify the root complex (RC).
 *	- rp_id		Identify the RP within the RC
 *	- kslot		Key slot
 *	- kdir		Key direction
 *	- ide_sub_sid	IDE sub stream ID
 *	- ide_sid	IDE stream ID
 *	- key		IDE key buffer
 *	- iv		IV buffer
 *
 * Return:
 *	- E_RMM_OK	On Success. The key programming succeeded.
 *	- E_RMM_FAULT	On Failure. The key programming failed
 *	- E_RMM_INVAL	If the arguments are invalid.
 *	- E_RMM_BUSY	The RP KM interface is busy, and the call needs to be
 *			retried.
 *	- E_RMM_NOTSUP	If the FIRME IDE service does not support the operation.
 *	- E_RMM_UNK	If the SMC is not implemented or if interface
 *			version is < 0.5.
 */
int dev_assign_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			    unsigned long kslot, unsigned long kdir,
			    unsigned long ide_sub_sid,
			    unsigned long ide_sid,
			    struct el3_ifc_rp_ide_key *key,
			    struct el3_ifc_rp_ide_iv *iv);

/*
 * Activate the IDE stream once all the keys have been programmed. The caller
 * needs to ensure that the corresponding dev_assign_ide_key_prog() has
 * succeeded prior to this call.
 *
 * Args:
 *	- ecam_addr	Identify the root complex (RC).
 *	- rp_id		Identify the RP within the RC
 *	- kslot		Key slot
 *	- kdir		Key direction
 *	- ide_sub_sid	IDE sub stream ID
 *	- ide_sid	IDE stream ID
 *
 * Return:
 *	- E_RMM_OK	On Success. The key programming succeeded.
 *	- E_RMM_FAULT	On Failure. The key programming failed
 *	- E_RMM_INVAL	If the arguments are invalid.
 *	- E_RMM_BUSY	The RP KM interface is busy, and the call needs to be
 *			retried.
 *	- E_RMM_NOTSUP	If the FIRME IDE service does not support the operation.
 *	- E_RMM_DENIED	If the FIRME IDE service denies the operation.
 *	- E_RMM_UNK	If the SMC is not implemented or if interface
 *			version is < 0.5.
 */
int dev_assign_ide_key_set_go(unsigned long ecam_addr, unsigned long rp_id,
			      unsigned long kslot, unsigned long kdir,
			      unsigned long ide_sub_sid,
			      unsigned long ide_sid);

/*
 * Stop the IDE stream. This SMC is typically only used in tear down of the IDE
 * Stream.
 *
 * Args:
 *	- ecam_addr	Identify the Root Complex (RC).
 *	- rp_id		Identify the RP within the RC
 *	- kslot		Key slot
 *	- kdir		Key direction
 *	- ide_sub_sid	IDE sub stream ID
 *	- ide_sid	IDE stream ID
 *
 * Return:
 *	- E_RMM_OK	On Success. The key programming succeeded.
 *	- E_RMM_FAULT	On Failure. The key programming failed
 *	- E_RMM_INVAL	If the arguments are invalid.
 *	- E_RMM_BUSY	The RP KM interface is busy, and the call needs to be
 *			retried.
 *	- E_RMM_NOTSUP	If the FIRME IDE service does not support the operation.
 *	- E_RMM_DENIED	If the FIRME IDE service denies the operation.
 *	- E_RMM_UNK	If the SMC is not implemented or if interface
 *			version is < 0.5.
 */
int dev_assign_ide_key_set_stop(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid);

#endif /* DEV_ASSIGN_IDE_H */
