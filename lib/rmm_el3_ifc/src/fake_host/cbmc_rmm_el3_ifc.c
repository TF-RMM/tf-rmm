/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

/* This file is only used for CBMC analysis. */

#ifdef CBMC

#include <firme.h>
#include <rmm_el3_gpi.h>
#include <stdbool.h>
#include <tb_common.h>

/* Flag an unexpected EL3 failure report and stop even in the GCC testbench. */
void rmm_el3_ifc_report_fail_to_el3(int ec)
{
	ASSERT(false, "rmm_el3_ifc_report_fail_to_el3");
	__builtin_trap();
}

unsigned int rmm_el3_ifc_get_version(void)
{
	ASSERT(false, "rmm_el3_ifc_get_version");
	return 0;
}

uintptr_t rmm_el3_ifc_get_shared_buf_locked(void)
{
	ASSERT(false, "rmm_el3_ifc_get_shared_buf_locked");
	return 0;
}

void rmm_el3_ifc_release_shared_buf(void)
{
	ASSERT(false, "rmm_el3_ifc_release_shared_buf");
}

int rmm_el3_ifc_get_realm_attest_key(uintptr_t buf, size_t buflen,
				     size_t *len, unsigned int crv)
{
	ASSERT(false, "rmm_el3_ifc_get_realm_attest_key");
	return 0;
}

int rmm_el3_ifc_get_platform_token(uintptr_t buf, size_t buflen,
				   size_t hash_size,
				   size_t *token_hunk_len,
				   size_t *remaining_len)
{
	ASSERT(false, "rmm_el3_ifc_get_platform_token");
	return 0;
}

int rmm_el3_ifc_reserve_memory(size_t size, unsigned int flags,
			       unsigned long alignment, uintptr_t *address)
{
	ASSERT(false, "rmm_el3_ifc_reserve_memory");
	return 0;
}

int rmm_el3_ifc_init(unsigned long x0, unsigned long x1, unsigned long x2,
		     unsigned long x3, uintptr_t shared_buf_va)
{
	ASSERT(false, "rmm_el3_ifc_init");
	return 0;
}

/*
 * PAS transition steps are outside the supported CBMC entry points.
 * Assert if reached; the return value is only a placeholder.
 */
int rmm_el3_ifc_gtsi_step(unsigned long addr, unsigned long size, bool delegate,
			unsigned long *processed_size, struct rmm_el3_gpi_state *state)
{
	(void)addr;
	(void)size;
	(void)delegate;
	(void)processed_size;
	(void)state;
	ASSERT(false, "rmm_el3_ifc_gtsi_step");
	return 0;
}

/* LFA notifications are outside the supported CBMC entry points. */
unsigned long rmm_el3_ifc_lfa_allow(bool lfa_allowed)
{
	(void)lfa_allowed;
	ASSERT(false, "rmm_el3_ifc_lfa_allow");
	return 0UL;
}

bool firme_init(void)
{
	ASSERT(false, "firme_init");
	return false;
}

unsigned long firme_get_feature_register(unsigned int service_id,
					 unsigned int feature_reg_idx)
{
	(void)service_id;
	(void)feature_reg_idx;

	ASSERT(false, "firme_get_feature_register");
	return 0UL;
}

/* Model legacy firmware with no optional FIRME services. */
unsigned long get_present_abis(unsigned int service_id)
{
	(void)service_id;
	return 0UL;
}

/* Model the fixed geometry of the legacy platform used by the CBMC harness. */
const struct firme_gpt_geometry *firme_get_gpt_geometry(void)
{
	static const struct firme_gpt_geometry geometry = FIRME_GPT_COMPAT_GEOMETRY;

	return &geometry;
}

unsigned long rmm_el3_ifc_gpt_l1_create(unsigned long par_base,
					unsigned long l1_gpt_base)
{
	(void)par_base;
	(void)l1_gpt_base;
	ASSERT(false, "rmm_el3_ifc_gpt_l1_create");
	return FIRME_NOT_SUPPORTED;
}

unsigned long rmm_el3_ifc_gpt_l1_destroy(unsigned long par_base,
					 unsigned long *l1_gpt_base)
{
	(void)par_base;
	(void)l1_gpt_base;
	ASSERT(false, "rmm_el3_ifc_gpt_l1_destroy");
	return FIRME_NOT_SUPPORTED;
}

unsigned long rmm_el3_ifc_gpt_info(unsigned long base, unsigned long top,
				   unsigned long *out_top, unsigned long *state)
{
	(void)base;
	(void)top;
	(void)out_top;
	(void)state;
	ASSERT(false, "rmm_el3_ifc_gpt_info");
	return FIRME_NOT_SUPPORTED;
}

#endif /* CBMC */
