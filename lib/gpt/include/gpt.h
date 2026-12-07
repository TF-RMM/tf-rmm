/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef GPT_H
#define GPT_H

struct smc_result;

/*
 * Start CREATE or DESTROY for the PAR at addr. On RMI_INCOMPLETE, X1 holds
 * the sealed SRO handle. CREATE also returns its donation request in X2.
 * On error the call returns with no context attached.
 */
void gpt_l1_start(unsigned long command, unsigned long addr, struct smc_result *res);

/*
 * Advance the GPT SRO attached to this PE for the validated OP_* fid.
 * DONATE returns the number of accepted granules in X1.
 * The caller seals or releases the SRO after processing the operation result.
 */
void gpt_l1_continue(unsigned long fid, struct smc_result *res);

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
