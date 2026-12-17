/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <el0_app_helpers.h>

/* Allocate one heap page for the fake-host instance. */
size_t get_heap_page_count(void)
{
	return 1U;
}

/*
 * Call the test service selected by the entry function ID. Leave its four
 * results in the shared page for EL2 to inspect on exit and return zero.
 */
unsigned long el0_app_entry_func(unsigned long func_id, unsigned long arg0,
				 unsigned long arg1, unsigned long arg2,
				 unsigned long arg3)
{
	el0_app_service_call4(func_id, arg0, arg1, arg2, arg3, get_shared_mem_start());
	return 0UL;
}
