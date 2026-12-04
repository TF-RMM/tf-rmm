/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef TRACKING_REGION_TEST_H
#define TRACKING_REGION_TEST_H

#include <tracking_region.h>

struct tracking_region;

/* Original mapping saved while a test supplies its own metadata backing. */
struct tracking_region_test_page {
	uintptr_t va;
	uintptr_t pa;
};

/* Return the SET_TRACKING index and opaque region for an aligned target. */
bool tracking_region_test_set_tracking_find(unsigned long addr, unsigned long category,
					    unsigned long *idx, struct tracking_region **tr);

bool tracking_region_test_has_state(const struct tracking_region *tr,
				    enum tr_state state, bool pending);

/* Set aside and restore a one-page fine array in the host test layout. */
bool tracking_region_test_save_page(unsigned long idx, enum tr_mem_type type,
				    struct tracking_region_test_page *page);
bool tracking_region_test_restore_page(const struct tracking_region_test_page *page);

/* Report whether the page is mapped and optionally return its current backing PA. */
bool tracking_region_test_page_mapped(const struct tracking_region_test_page *page,
				      uintptr_t *pa);

#endif /* TRACKING_REGION_TEST_H */
