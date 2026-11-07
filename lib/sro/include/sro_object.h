/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_OBJECT_H
#define SRO_OBJECT_H

#include <stdbool.h>
#include <utils_def.h>

/* State of an SRO context */
enum sro_state {
	/* SRO is available */
	SRO_STATE_FREE,

	/* SRO is in used by a running RMI handler */
	SRO_STATE_RESERVED,

	/* SRO is reserved after exit to Host */
	SRO_STATE_SEALED
};

/* Protocol state shared by all Stateful RMM Operations. */
struct sro_protocol {
	/* State of this context */
	enum sro_state state;

	/* Initiating RMI command */
	unsigned long init_command;

	/* Whether the command can be cancelled */
	bool can_cancel;

	/* Whether the donated memory needs to be contiguous */
	bool is_contig;

	/* The state of the memory associated with donate or reclaim */
	unsigned long mem_state;

	/* FID of the expected SRO RMI that should be invoked */
	unsigned long expected_fid;

	/*
	 * Amount of memory that the handle needs to transfer.
	 * This is setup by the ongoing SRO command when the context is created
	 * and automatically updated by RMI_OP_MEM_DONATE/RMI_OP_MEM_RECLAIM
	 * to ensure we do not request larger transfers than needed.
	 */
	unsigned long transfer_req;

	/*
	 * Keep a copy of the RmiResult for the current reclaim operation
	 * in case the copy to NS memory fails and we need to retry.
	 */
	unsigned long reclaim_res;

	/* Previous expected FID for the reclaim operation */
	unsigned long prev_exp_fid;

	/* Flags passed by the caller for continue operation */
	unsigned long flags;

	/*
	 * Number of `ranges` allowed on the list if list_type is output
	 * Else the number of valid `ranges` on the list if list_type is input.
	 */
	unsigned long range_desc_count;
};

#endif /* SRO_OBJECT_H */
