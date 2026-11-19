/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_IDE_STATE_H
#define DEV_ASSIGN_IDE_STATE_H

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <utils_def.h>

/* Queue budget per Root Port, not an architectural stream-count limit. */
#define DEV_ASSIGN_IDE_OPS_PER_RP	U(8)

/*
 * Queue entry lifecycle from reservation through EL3 polling to completion.
 * SUBMITTING and POLLING prevent reuse while the queue lock is released.
 */
enum ide_km_op_state {
	IDE_KM_OP_FREE = 0,
	IDE_KM_OP_SUBMITTING,
	IDE_KM_OP_PENDING,
	IDE_KM_OP_POLLING,
	IDE_KM_OP_COMPLETED
};

/*
 * Structure to track one asynchronous IDE request and retain its result for
 * the owning PDEV.
 */
struct ide_km_op {
	unsigned long owner_id;
	unsigned long ecam_addr;
	unsigned long keyset_id;
	unsigned long handle;
	enum ide_km_op_state state;
	int result;
	bool orphan;
};

struct dev_assign_ide_header {
	unsigned long next_handle;
	size_t num_ops;
};

#define DEV_ASSIGN_IDE_MAX_OPS						\
	((GRANULE_SIZE - sizeof(struct dev_assign_ide_header)) /	\
	 sizeof(struct ide_km_op))

/*
 * Retained IDE state, covered by GLOBDATA_VERSION. Contains no image pointers
 * or locks; the next handle must survive LFA even when the queue is empty.
 */
struct dev_assign_ide_state {
	struct dev_assign_ide_header header;
	struct ide_km_op ops[DEV_ASSIGN_IDE_MAX_OPS];
};

COMPILER_ASSERT(offsetof(struct dev_assign_ide_state, ops) ==
		sizeof(struct dev_assign_ide_header));
COMPILER_ASSERT(sizeof(struct dev_assign_ide_state) <= GRANULE_SIZE);

/*
 * Allocate one granule even when the queue is empty. Store the usable entry
 * count in @num_ops. Prefer nonzero EL3 capacity, otherwise use the per-Root-
 * Port budget. Cap before multiplying to avoid overflow.
 */
static inline size_t dev_assign_ide_alloc_size(size_t root_ports, uint16_t el3_capacity,
					      size_t *num_ops)
{
	size_t capacity;

	assert(num_ops != NULL);

	if (el3_capacity != 0U) {
		capacity = MIN(el3_capacity, DEV_ASSIGN_IDE_MAX_OPS);
	} else if (root_ports > (DEV_ASSIGN_IDE_MAX_OPS / DEV_ASSIGN_IDE_OPS_PER_RP)) {
		capacity = DEV_ASSIGN_IDE_MAX_OPS;
	} else {
		capacity = root_ports * DEV_ASSIGN_IDE_OPS_PER_RP;
	}
	*num_ops = capacity;
	return GRANULE_SIZE;
}

#endif /* DEV_ASSIGN_IDE_STATE_H */
