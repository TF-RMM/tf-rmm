/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_IDE_H
#define DEV_ASSIGN_IDE_H

#include <dev_assign_ide_state.h>
#include <stdbool.h>
#include <utils_def.h>

struct el3_ifc_rp_ide_key;
struct el3_ifc_rp_ide_iv;

#define DEV_ASSIGN_IDE_POLL_MAX	U(3)

/*
 * One outstanding request or saved completion per PDEV, protected by its lock.
 * Embedded in the owning PDEV alongside its DA app configuration.
 * A zero nonce means no request. The nonce is also the FIRME Handle and is
 * never reused across LFA, rejecting stale requests after PDEV reuse.
 * Nonce exhaustion is fatal.
 * Initially zero the context. Callers supply the owning PDEV's PA separately.
 */
struct dev_assign_ide_ctx {
	unsigned long nonce;
	unsigned long ecam_addr;
	/* Opaque keyset identity supplied by the EL3 interface library. */
	unsigned long keyset_id;
	int result;
	bool completed;
	/* Reset under the PDEV lock at the start of each communication call. */
	unsigned int polls_remaining;
	bool collected;
	bool retried;
};

/* A collected response; revalidate its nonce after trying the owner lock. */
struct dev_assign_ide_request {
	unsigned long owner_id;
	unsigned long nonce;
};

/*
 * Bind retained IDE storage during primary CPU boot, before concurrent users.
 * Preserve the queue and nonce counter; cold boot initializes them in glob_data.
 * LFA must quiesce the old image, leaving no SUBMITTING or POLLING entries.
 */
void dev_assign_ide_km_init(struct dev_assign_ide_state *state);

/*
 * Program a 256-bit IDE key at the Root Port for one direction and substream.
 * Only the legacy interface programs the supplied 96-bit IV.
 * Synchronous interfaces bypass tracking and return BUSY for retries;
 * only asynchronous interfaces return IN_PROGRESS.
 *
 * Args:
 *	- ecam_addr	Root Complex ECAM base address.
 *	- rp_id		Root Port identifier.
 *	- kslot		Key slot.
 *	- kdir		Key direction.
 *	- ide_sub_sid	IDE substream identifier.
 *	- ide_sid	IDE stream identifier.
 *	- key		Non-NULL IDE key buffer.
 *	- iv		Non-NULL IV buffer; contents used only by legacy firmware.
 *	- ctx		PDEV context; lock held and per-call budgets reset.
 *	- pdev_addr	PA of the locked PDEV containing ctx.
 *
 * Return:
 *	- E_RMM_OK	The requested operation completed successfully.
 *	- E_RMM_IN_PROGRESS	The operation is incomplete and must be polled.
 *	- E_RMM_BUSY	Firmware or local resources are busy; retry submission.
 *	- E_RMM_OP_CONFLICT
 *			The PDEV has a pending request or unconsumed result,
 *			or another operation for the keyset is in progress.
 *	- E_RMM_INVAL	Invalid input parameters.
 *	- E_RMM_NOTSUP	The EL3 IDE service does not support the operation.
 *	- E_RMM_FAULT	Legacy firmware reported an access failure.
 *	- E_RMM_UNK	Unexpected firmware error or unsupported SMC.
 */
int dev_assign_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			    unsigned long kslot, unsigned long kdir,
			    unsigned long ide_sub_sid,
			    unsigned long ide_sid,
			    struct el3_ifc_rp_ide_key *key,
			    struct el3_ifc_rp_ide_iv *iv,
			    struct dev_assign_ide_ctx *ctx,
			    unsigned long pdev_addr);

/*
 * Activate an IDE keyset at the Root Port after the corresponding keys
 * have been programmed. Synchronous interfaces never retain a request or
 * return IN_PROGRESS; BUSY requires resubmission.
 *
 * Args:
 *	- ecam_addr	Root Complex ECAM base address.
 *	- rp_id		Root Port identifier.
 *	- kslot		Key slot.
 *	- kdir		Key direction.
 *	- ide_sub_sid	IDE substream identifier.
 *	- ide_sid	IDE stream identifier.
 *	- ctx		PDEV context; lock held and per-call budgets reset.
 *	- pdev_addr	PA of the locked PDEV containing ctx.
 *
 * Return:
 *	- E_RMM_OK	The requested operation completed successfully.
 *	- E_RMM_IN_PROGRESS	The operation is incomplete and must be polled.
 *	- E_RMM_BUSY	Firmware or local resources are busy; retry submission.
 *	- E_RMM_OP_CONFLICT
 *			The PDEV has a pending request or unconsumed result,
 *			or another operation for the keyset is in progress.
 *	- E_RMM_INVAL	Invalid input parameters.
 *	- E_RMM_DENIED	The requested operation was denied.
 *	- E_RMM_NOTSUP	The EL3 IDE service does not support the operation.
 *	- E_RMM_FAULT	Legacy firmware reported an access failure.
 *	- E_RMM_UNK	Unexpected firmware error or unsupported SMC.
 */
int dev_assign_ide_key_set_go(unsigned long ecam_addr, unsigned long rp_id,
			      unsigned long kslot, unsigned long kdir,
			      unsigned long ide_sub_sid,
			      unsigned long ide_sid,
			      struct dev_assign_ide_ctx *ctx,
			      unsigned long pdev_addr);

/*
 * Stop an IDE keyset at the Root Port, typically during IDE stream
 * teardown. Synchronous interfaces never retain a request or return IN_PROGRESS;
 * BUSY requires resubmission.
 *
 * Args:
 *	- ecam_addr	Root Complex ECAM base address.
 *	- rp_id		Root Port identifier.
 *	- kslot		Key slot.
 *	- kdir		Key direction.
 *	- ide_sub_sid	IDE substream identifier.
 *	- ide_sid	IDE stream identifier.
 *	- ctx		PDEV context; lock held and per-call budgets reset.
 *	- pdev_addr	PA of the locked PDEV containing ctx.
 *
 * Return:
 *	- E_RMM_OK	The requested operation completed successfully.
 *	- E_RMM_IN_PROGRESS	The operation is incomplete and must be polled.
 *	- E_RMM_BUSY	Firmware or local resources are busy; retry submission.
 *	- E_RMM_OP_CONFLICT
 *			The PDEV has a pending request or unconsumed result,
 *			or another operation for the keyset is in progress.
 *	- E_RMM_INVAL	Invalid input parameters.
 *	- E_RMM_DENIED	The requested operation was denied.
 *	- E_RMM_NOTSUP	The EL3 IDE service does not support the operation.
 *	- E_RMM_FAULT	Legacy firmware reported an access failure.
 *	- E_RMM_UNK	Unexpected firmware error or unsupported SMC.
 */
int dev_assign_ide_key_set_stop(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid,
				struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr);

/*
 * Consume a cached result or directly poll an accepted IDE request.
 * BUSY/IN_PROGRESS also triggers bounded collection using the same poll budget.
 *
 * Args:
 *	- ecam_addr	Root Complex ECAM base address.
 *	- rp_id		Root Port identifier.
 *	- kslot		Key slot.
 *	- kdir		Key direction.
 *	- ide_sub_sid	IDE substream identifier.
 *	- ide_sid	IDE stream identifier.
 *	- ctx		PDEV context; lock held and per-call budgets reset.
 *	- pdev_addr	PA of the locked PDEV containing ctx.
 *
 * Return:
 *	- E_RMM_OK	The asynchronous operation completed successfully.
 *	- E_RMM_IN_PROGRESS	No terminal result is available yet.
 *	- E_RMM_BUSY	The firmware poll service is temporarily unavailable.
 *	- E_RMM_ABORTED	The asynchronous operation was aborted.
 *	- E_RMM_DENIED	Firmware reports no pending operation for the keyset.
 *	- E_RMM_INVAL	Invalid parameters or no matching local request.
 *	- E_RMM_NOTSUP	The EL3 IDE interface does not support asynchronous work
 *			or the firmware does not support polling.
 *	- E_RMM_FAULT	The firmware returned a different request nonce.
 *	- E_RMM_UNK	Unexpected firmware error or unsupported SMC.
 *
 * Direct polling and collection share a reservation and a three-query budget
 * per communication call. The nonce identifies this particular submission.
 */
int dev_assign_ide_key_set_poll(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid,
				struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr);

/*
 * Detach a PDEV's pending request or discard its saved result after app abort.
 * The caller holds the lock of the PDEV at pdev_addr containing ctx.
 * Firmware work remains tracked as an orphan.
 */
void dev_assign_ide_km_orphan_owner(struct dev_assign_ide_ctx *ctx,
				    unsigned long pdev_addr);

/* Reset the work budgets once per communication call, under the PDEV lock. */
void dev_assign_ide_km_begin(struct dev_assign_ide_ctx *ctx);

/*
 * Snapshot the oldest collected result after after_nonce, excluding one owner.
 * Start at zero and advance to each returned nonce. Return false if none is
 * available. No PDEV lock is taken; deliver() revalidates the snapshot.
 */
bool dev_assign_ide_km_next_completed(unsigned long after_nonce,
				      unsigned long exclude_owner,
				      struct dev_assign_ide_request *request);

/*
 * Copy a collected response into its locked PDEV context and free its queue
 * entry. pdev_addr is the PA of the locked PDEV containing ctx and must equal
 * request->owner_id (asserted). Return true on delivery, false for a stale,
 * already delivered or incomplete request.
 */
bool dev_assign_ide_km_deliver(const struct dev_assign_ide_request *request,
			       struct dev_assign_ide_ctx *ctx,
			       unsigned long pdev_addr);

/* Try to deliver one other PDEV result, with no granule locks or mappings held. */
void dev_assign_ide_km_drain(unsigned long current_owner);

#endif /* DEV_ASSIGN_IDE_H */
