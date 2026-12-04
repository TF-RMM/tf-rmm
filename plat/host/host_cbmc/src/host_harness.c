/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <buffer.h>
#include <firme.h>
#include <host_harness.h>
#include <host_harness_default.h>
#include <platform_api.h>
#include <tb_common.h>
#include <tb_granules.h>

/* Use the standard host model for EL3 calls and platform bank discovery. */
void host_monitor_call(unsigned long id, struct smc_args *args,
		       struct smc_result *res)
{
	host_monitor_call_default(id, args, res);
}

const struct plat_memory_bank *plat_get_mem_banks(unsigned long category,
						  unsigned long *num_banks)
{
	return plat_get_mem_banks_default(category, num_banks);
}

void *host_buffer_arch_map(unsigned int slot, unsigned long addr)
{
	(void)slot;

	return (void *)addr;
}

void host_buffer_arch_unmap(void *buf)
{
	(void)buf;
}

void *host_mmio_arch_map(unsigned long addr, uint64_t pas_type)
{
	(void)pas_type;
	return (void *)addr;
}

void host_mmio_arch_unmap(void *mmio)
{
	(void)mmio;
}

unsigned long host_gtsi_delegate(unsigned long addr)
{
	if (get_granule_gpt(addr) == GPT_NS) {
		set_granule_gpt(addr, GPT_REALM);
		return 0UL;
	} else {
		return 1UL;
	}
}

unsigned long host_gtsi_undelegate(unsigned long addr)
{
	assert(get_granule_gpt(addr) == GPT_REALM);

	set_granule_gpt(addr, GPT_NS);
	return 0UL;
}

unsigned int host_buffer_arch_va_to_slot(void *addr)
{
	(void)addr;
	/* Return the first slot */
	return 0U;
}
