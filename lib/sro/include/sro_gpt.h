/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_GPT_H
#define SRO_GPT_H

/*
 * READY covers the first FIRME call. A READY CREATE with zero backing is
 * waiting for donation. EL3_ACTIVE resumes an interrupted EL3 firmware operation.
 * In FINAL, EL3 has either completed the operation or never started it.
 * The SRO holds the terminal result and any backing still owed to the Host.
 * Keep the phase values stable in the persistent SRO pool.
 */
enum sro_gpt_phase {
	SRO_GPT_READY = 1,
	SRO_GPT_EL3_ACTIVE = 2,
	SRO_GPT_FINAL = 4
};

/* Each handle records its own target, backing and result. */
struct sro_gpt_ctx {
	unsigned long par_base;
	/*
	 * Zero until CREATE is interrupted or DESTROY succeeds at EL3.
	 * CREATE saves the donated PA for reclaim on failure and
	 * clears it on success. DESTROY saves the PA returned by EL3
	 * for reclaim.
	 */
	unsigned long backing_base;
	unsigned long final_result;
	enum sro_gpt_phase phase;
};

#endif /* SRO_GPT_H */
