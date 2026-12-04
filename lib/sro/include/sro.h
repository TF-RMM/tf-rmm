/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_H
#define SRO_H

#include <smc.h>

/* Command adapter invoked with a claimed SRO context on the current CPU. */
/* cppcheck-suppress misra-c2012-2.3 */
typedef void (*sro_handle_cb)(unsigned long fid, struct smc_result *res);

/*
 * The caller claims the context before entry and seals or releases it afterwards.
 * The callback selects the command-specific continuation. These helpers own the
 * shared protocol and address-list handling and never retain the callback.
 */
void sro_dispatch(unsigned long fid, sro_handle_cb callback, struct smc_result *res);
void sro_mem_donate(unsigned long list_addr, unsigned long list_count,
		    sro_handle_cb callback, struct smc_result *res);
void sro_mem_reclaim(unsigned long list_addr, unsigned long list_count,
		     sro_handle_cb callback, struct smc_result *res);

#endif /* SRO_H */
