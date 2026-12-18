/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef HOST_SRO_H
#define HOST_SRO_H

/*
 * Host variant allocator hooks used by the SRO driver and Host fixtures.
 * Return @num_granules contiguous, non-overlapping NS granules from the
 * initialized Host memory pool. The caller must serialize allocations and
 * ensure sufficient space; allocation failure terminates the Host run.
 */
void *allocate_granule(unsigned int num_granules);

/*
 * Allocate as above, aligned to the allocation's total byte size.
 * @num_granules must be a nonzero power of two.
 */
void *allocate_granule_aligned(unsigned int num_granules);

/*
 * Complete a Split RMI Operation, including memory donation and reclaim.
 * @handle, @ret_status and @donate_req are x1, x0 and x2 from the initiating
 * RMI call. The caller must initialize the Host RMI environment and allocator
 * and exclusively own the operation. Return 0 on success or -1 on failure.
 */
int host_sro_drive(unsigned long handle, unsigned long ret_status,
		   unsigned long donate_req);

#endif /* HOST_SRO_H */
