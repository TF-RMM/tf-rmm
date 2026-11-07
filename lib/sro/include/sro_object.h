/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_OBJECT_H
#define SRO_OBJECT_H

#include <stdbool.h>
#include <utils_def.h>

/*
 * Object-bound handles encode a granule-aligned owner PA and object type:
 *
 *   +------+--------------------+----------+--------+
 *   |  63  |       62:12        |   11:3   |  2:0   |
 *   +------+--------------------+----------+--------+
 *   |  1   |   Owner PA[62:12]  |    0     |  Type  |
 *   +------+--------------------+----------+--------+
 *
 * Bit 63 is SRO_OBJECT_HANDLE_FLAG_BIT; Type is one of the values below.
 * Global pool handles are indices with bit 63 clear.
 */
#define SRO_OBJECT_HANDLE_FLAG_SHIFT	U(63)
#define SRO_OBJECT_HANDLE_FLAG_BIT	BIT(SRO_OBJECT_HANDLE_FLAG_SHIFT)

#define SRO_OBJECT_HANDLE_PA_SHIFT	U(12)
#define SRO_OBJECT_HANDLE_PA_WIDTH	U(51)

#define SRO_OBJECT_HANDLE_RES0_SHIFT	U(3)
#define SRO_OBJECT_HANDLE_RES0_WIDTH	U(9)

#define SRO_OBJECT_HANDLE_TYPE_SHIFT	U(0)
#define SRO_OBJECT_HANDLE_TYPE_WIDTH	U(3)
#define SRO_OBJECT_HANDLE_TYPE_RD	UL(1)
#define SRO_OBJECT_HANDLE_TYPE_REC	UL(2)
#define SRO_OBJECT_HANDLE_TYPE_PDEV	UL(3)
#define SRO_OBJECT_HANDLE_TYPE_VDEV	UL(4)
#define SRO_OBJECT_HANDLE_TYPE_PSMMU	UL(5)

/*
 * An Object-bound SRO binding. Zero initialization leaves it idle.
 * The owning object's lock protects this field and the running/sealed state
 * retained in the object's protocol record.
 */
struct sro_object {
	/* Zero means idle; otherwise this is the operation handle plus one. */
	unsigned long handle_plus_one;
};

/* State of an SRO context */
enum sro_state {
	/* SRO is available */
	SRO_STATE_FREE,

	/* SRO is in used by a running RMI handler */
	SRO_STATE_RESERVED,

	/* SRO is reserved after exit to Host */
	SRO_STATE_SEALED
};

/* The same protocol record is used by global pool and Object-bound SROs. */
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

/*
 * Return whether an SRO still owns the object, including between Host calls.
 * The handle is stored plus one to reserve zero for an idle binding; only
 * terminal completion clears it. Caller holds the owning object's lock.
 */
static inline bool sro_object_is_incomplete(const struct sro_object *object)
{
	return object->handle_plus_one != 0UL;
}

#endif /* SRO_OBJECT_H */
