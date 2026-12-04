/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef HOST_HARNESS_DEFAULT_H
#define HOST_HARNESS_DEFAULT_H

struct plat_memory_bank;
struct smc_args;
struct smc_result;

/* Dispatch an EL3 call through the standard host model without test callbacks. */
void host_monitor_call_default(unsigned long id, struct smc_args *args,
			       struct smc_result *res);

/* Return the standard host memory banks for the requested RMI category. */
const struct plat_memory_bank *plat_get_mem_banks_default(unsigned long category,
							  unsigned long *num_banks);

#endif /* HOST_HARNESS_DEFAULT_H */
