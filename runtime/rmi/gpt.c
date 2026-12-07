/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <gpt.h>
#include <smc-handler.h>

/* Return the GPT query status, exclusive prefix end and PAR state in X0-X2. */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_gpt_info(unsigned long base, unsigned long top, struct smc_result *res)
{
	res->x[0] = gpt_get_info(base, top, &res->x[1], &res->x[2]);
}
