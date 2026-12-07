/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef GPT_H
#define GPT_H

/*
 * Query the uniform prefix of the PAR-aligned range [base, top).
 *
 * On RMI_SUCCESS, *prefix_top is the exclusive end of the prefix and
 * *par_state is its RMI PAR state. Both outputs are zero on error.
 *
 * The query does not reserve the PAR. Another operation can change its
 * state before this call returns.
 *
 * The caller must not hold a granule lock or the SRO pool lock.
 */
unsigned long gpt_get_info(unsigned long base, unsigned long top,
			   unsigned long *prefix_top, unsigned long *par_state);

#endif /* GPT_H */
