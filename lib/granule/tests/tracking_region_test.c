/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <tracking_region_pvt.h>
#include <tracking_region_test.h>

bool tracking_region_test_set_tracking_find(unsigned long addr, unsigned long category,
					    unsigned long *idx, struct tracking_region **tr)
{
	return tracking_region_set_tracking_find(addr, category, idx, tr);
}

bool tracking_region_test_has_state(const struct tracking_region *tr,
				    enum tr_state state, bool pending)
{
	return (tracking_region_get_state(tr) == state) &&
	       (tracking_region_transition_pending(tr) == pending);
}

bool tracking_region_test_page_mapped(const struct tracking_region_test_page *page,
				      uintptr_t *pa)
{
	if (!tracking_region_page_is_mapped(page->va)) {
		return false;
	}
	if (pa != NULL) {
		*pa = tracking_region_page_to_pa(page->va);
	}
	return true;
}

bool tracking_region_test_save_page(unsigned long idx, enum tr_mem_type type,
				    struct tracking_region_test_page *page)
{
	unsigned long pages;

	return tracking_region_fine_page_range(idx, type, &page->va, &pages) &&
	       (pages == 1UL) && tracking_region_test_page_mapped(page, &page->pa) &&
	       (tracking_region_page_depopulate(page->va) == 0);
}

bool tracking_region_test_restore_page(const struct tracking_region_test_page *page)
{
	if (tracking_region_page_is_mapped(page->va) &&
	    (tracking_region_page_depopulate(page->va) != 0)) {
		return false;
	}
	return tracking_region_page_populate(page->va, page->pa) == 0;
}
