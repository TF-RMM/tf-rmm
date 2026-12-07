/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef GPT_PRIVATE_H
#define GPT_PRIVATE_H

#include <gpt.h>
#include <gpt_geometry.h>
#include <sro_context.h>
#include <status.h>

/* Only the initiating FID identifies the payload of a live pool context. */
static inline bool sro_is_gpt(const struct sro_protocol *protocol)
{
	return (protocol->init_command == SMC_RMI_GPT_L1_CREATE) ||
	       (protocol->init_command == SMC_RMI_GPT_L1_DESTROY);
}

/* After cleanup, CONTINUE releases the handle for terminal results, including BLOCKED. */
static inline bool sro_result_is_terminal(unsigned long result)
{
	unsigned int status = unpack_return_code(result).status;

	return (result != SRO_INVALID_RESULT) &&
	       (status < RMI_ERROR_COUNT_MAX) && (status != RMI_INCOMPLETE) &&
	       (status != RMI_BUSY);
}

/* Query the firmware state for one validated, aligned target or donor PAR. */
unsigned long gpt_query_par(unsigned long base, unsigned long par_size, unsigned long *state);

/* Return the validated backing PA for the caller's FIRME CREATE. */
unsigned long gpt_prepare_donation(struct sro_context *sro,
				   const struct firme_gpt_geometry *geometry,
				   unsigned long *backing);

/* Publish the backing returned by DESTROY before sealing the SRO for reclaim. */
void gpt_destroy_returned(struct sro_context *sro, unsigned long backing,
			  const struct firme_gpt_geometry *geometry);

/* Queue one reclaim descriptor for the table returned by EL3. */
void gpt_memory_reclaim(struct sro_context *sro, const struct firme_gpt_geometry *geometry,
			struct smc_result *res);

#endif /* GPT_PRIVATE_H */
