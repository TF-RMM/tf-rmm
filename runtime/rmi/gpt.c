/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <gpt.h>
#include <smc-handler.h>
#include <smc-rmi.h>

/* Return the GPT query status, exclusive prefix end and PAR state in X0-X2. */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_gpt_info(unsigned long base, unsigned long top, struct smc_result *res)
{
	res->x[0] = gpt_get_info(base, top, &res->x[1], &res->x[2]);
}

/* Start CREATE for the target PAR and report the requested donation. */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_gpt_l1_create(unsigned long addr, struct smc_result *res)
{
	gpt_l1_start(SMC_RMI_GPT_L1_CREATE, addr, res);
}

/* Start DESTROY for the target PAR and report its continuation handle. */
/* cppcheck-suppress misra-c2012-8.7 */
void smc_gpt_l1_destroy(unsigned long addr, struct smc_result *res)
{
	gpt_l1_start(SMC_RMI_GPT_L1_DESTROY, addr, res);
}
