/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef GPT_GEOMETRY_H
#define GPT_GEOMETRY_H

#include <arch_features.h>
#include <firme.h>
#include <smc-rmi.h>

/* Size covered by one L0 entry in a validated geometry. */
static inline unsigned long firme_gpt_par_size(const struct firme_gpt_geometry *geometry)
{
	return UL(1) << (30UL + geometry->l0gptsz);
}

/* Each byte of an L1 table holds the GPIs of two 4 KiB granules. */
static inline unsigned long firme_gpt_l1_size(const struct firme_gpt_geometry *geometry)
{
	return firme_gpt_par_size(geometry) / GRANULE_SIZE / 2UL;
}

/* Exclusive upper bound supported by the CPU and the GPT. */
static inline unsigned long firme_gpt_pa_limit(const struct firme_gpt_geometry *geometry)
{
	static const unsigned int pps_bits[] = {
		[RMI_PPS_32BITS] = 32U,
		[RMI_PPS_36BITS] = 36U,
		[RMI_PPS_40BITS] = 40U,
		[RMI_PPS_42BITS] = 42U,
		[RMI_PPS_44BITS] = 44U,
		[RMI_PPS_48BITS] = 48U,
		[RMI_PPS_52BITS] = 52U
	};

	return UL(1) << MIN(arch_feat_get_pa_width(), pps_bits[geometry->pps]);
}

/* Check that an entire aligned PAR fits in the supported PA space. */
static inline bool firme_gpt_target_valid(unsigned long par_base,
			  const struct firme_gpt_geometry *geometry)
{
	unsigned long par_size = firme_gpt_par_size(geometry);
	unsigned long pa_limit = firme_gpt_pa_limit(geometry);

	/*
	 * The base must be aligned to the range covered by one L0 GPT entry.
	 * Check that one PAR fits before subtracting its size from the exclusive
	 * PA limit. The difference is the highest valid base and avoids overflow
	 * from adding par_size to a caller-supplied address.
	 */
	return ALIGNED(par_base, par_size) && (par_size <= pa_limit) &&
	       (par_base <= (pa_limit - par_size));
}

#endif /* GPT_GEOMETRY_H */
