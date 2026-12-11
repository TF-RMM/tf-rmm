/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <firme.h>
#include <gpt_private.h>
#include <status.h>
#include <tracking_region.h>

/* Query an aligned, nonempty range and translate the FIRME status to RMI. */
static unsigned long gpt_query_range(unsigned long base, unsigned long top,
				     unsigned long par_size __unused, unsigned long *out_top,
				     unsigned long *state)
{
	unsigned long status = rmm_el3_ifc_gpt_info(base, top, out_top, state);

	if (status == FIRME_INVALID_PARAMETERS) {
		return RMI_ERROR_INPUT;
	}
	if (status == FIRME_NOT_SUPPORTED) {
		return RMI_ERROR_NOT_SUPPORTED;
	}
	assert(status == FIRME_SUCCESS);
	assert((*out_top > base) && (*out_top <= top));
	assert(ALIGNED(*out_top, par_size));
	/* FIRME and RMI use identical PAR state encodings. */
	assert(*state <= FIRME_GM_GPT_INFO_HOST_TABLE);

	return RMI_SUCCESS;
}

/* For a single aligned PAR the only valid firmware prefix covers the whole PAR. */
unsigned long gpt_query_par(unsigned long base, unsigned long par_size, unsigned long *state)
{
	unsigned long out_top;

	return gpt_query_range(base, base + par_size, par_size, &out_top, state);
}

/*
 * Return EL3's uniform prefix when boot discovery received EL3 geometry.
 * Otherwise report one PAR from the boot memory map.
 * The exclusive top may be one past the last PA supported by both the CPU
 * and the GPT. Outputs are zero on error.
 */
unsigned long gpt_get_info(unsigned long base, unsigned long top,
			   unsigned long *prefix_top, unsigned long *par_state)
{
	const struct firme_gpt_geometry *geometry = firme_get_gpt_geometry();
	unsigned long par_size = firme_gpt_par_size(geometry);
	unsigned long cursor = base;
	unsigned long state = RMI_GPT_PAR_RESERVED;
	unsigned long par_top;

	*prefix_top = 0UL;
	*par_state = 0UL;

	if ((base >= top) || !ALIGNED(base, par_size) || !ALIGNED(top, par_size) ||
	    (top > firme_gpt_pa_limit(geometry))) {
		return RMI_ERROR_INPUT;
	}

	if (geometry->from_el3 && firme_supports_gpt_info()) {
		unsigned long status = gpt_query_range(base, top, par_size, prefix_top, par_state);

		assert(status != RMI_ERROR_NOT_SUPPORTED);
		return status;
	}

	/* EL3 provisions tables for every RAM or device bank in the manifest. */
	par_top = base + par_size;
	while (cursor < par_top) {
		unsigned long category, region_top;
		enum tr_state tracking;

		if (!tracking_region_get_info(cursor, par_top, &category, &tracking, &region_top)) {
			return RMI_ERROR_INPUT;
		}

		if (category != RMI_MEM_CATEGORY_NONE) {
			state = RMI_GPT_PAR_PLAT;
			break;
		}
		/* The query guarantees cursor < region_top <= par_top, even across a gap. */
		cursor = region_top;
	}

	*prefix_top = par_top;
	*par_state = state;
	return RMI_SUCCESS;
}
