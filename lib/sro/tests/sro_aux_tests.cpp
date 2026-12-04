/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <buffer.h>
#include <cpuid.h>
#include <granule.h>
#include <host_utils.h>
#include <sro.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
#include <tracking_region.h>
}

static uintptr_t alloc_page(unsigned char state = GRANULE_STATE_NS)
{
	uintptr_t pa = test_helpers_allocate_granules(1U);
	struct granule *g = tr_find_fine_granule(pa);

	/* Seed ownership directly; these tests do not exercise delegation. */
	granule_lock(g, GRANULE_STATE_NS);
	granule_unlock_transition(g, state);
	return pa;
}

static unsigned long desc(uintptr_t pa, unsigned long count = 1UL,
			unsigned long state = RMI_OP_MEM_DELEGATED)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, pa >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}

/*
 * A bare common header is enough to exercise AUX storage and protocol handling.
 * Use the registered REC adapter without creating a REC or Realm.
 * Object-specific create/release callbacks remain covered by runtime tests.
 */
static uintptr_t owner_pa;
static uintptr_t params_pa;
static uintptr_t list_pa;
static unsigned long handle;
static struct smc_result res;
static bool mapped_slots[MAX_CPUS][NR_CPU_SLOTS];

static void *track_aux_map(unsigned int slot, unsigned long addr)
{
	CHECK_FALSE(mapped_slots[my_cpuid()][slot]);
	void *mapping = host_util_slot_map(slot, addr);

	mapped_slots[my_cpuid()][slot] = mapping != NULL;
	return mapping;
}

static void track_aux_unmap(void *mapping)
{
	unsigned int slot = host_util_buf_to_slot(mapping);

	CHECK_TRUE(mapped_slots[my_cpuid()][slot]);
	mapped_slots[my_cpuid()][slot] = false;
	host_util_slot_unmap(mapping);
}

static void check_detached(void)
{
	CHECK_FALSE(sro_ctx_is_aux());
	CHECK_TRUE(my_sro_aux_object() == NULL);
	for (unsigned int slot = 0U; slot < NR_CPU_SLOTS; slot++) {
		CHECK_FALSE(mapped_slots[my_cpuid()][slot]);
	}
}

TEST_GROUP(sro_aux_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(true);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		union test_harness_cbs cb;

		cb.buffer_map = track_aux_map;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
		cb.buffer_unmap = track_aux_unmap;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));
		CHECK_TRUE(sro_ctx_is_idle());
		owner_pa = alloc_page(GRANULE_STATE_DELEGATED);
		params_pa = alloc_page();
		list_pa = alloc_page();
		(void)memset(&res, 0, sizeof(res));

		struct granule *g = tr_find_fine_granule(owner_pa);

		granule_lock(g, GRANULE_STATE_DELEGATED);
		struct sro_aux_object *object = (struct sro_aux_object *)
			buffer_granule_map_zeroed(g, SLOT_REC);

		CHECK_EQUAL(RMI_SUCCESS, sro_aux_begin(g, object, SMC_RMI_REC_CREATE));
		sro_aux_init_create(object, 8U, &res);
		CHECK_EQUAL(8UL * GRANULE_SIZE,
			    RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
		CHECK_EQUAL(SLOT_SRO_OBJECT, host_util_buf_to_slot(my_sro_aux_object()));
		CHECK_TRUE(my_sro_protocol() == &my_sro_aux_object()->protocol);
		CHECK_EQUAL(SMC_RMI_OP_MEM_DONATE, object->protocol.expected_fid);
		buffer_unmap(object);
		granule_unlock_transition(g, GRANULE_STATE_PARTIAL_SRO);
		handle = sro_aux_yield();
		check_detached();
	}

	TEST_TEARDOWN()
	{
		host_util_pas_enable(false);
		for (unsigned int cpu = 0U; cpu < MAX_CPUS; cpu++) {
			host_util_set_cpuid(cpu);
			check_detached();
		}
		host_util_set_cpuid(0U);
		CHECK_TRUE(sro_ctx_is_idle());
	}
};

static void donate(unsigned long count = 1UL, unsigned long offset = 0UL)
{
	CHECK_TRUE(sro_aux_resume(handle));
	sro_mem_donate(list_pa + offset, count, sro_aux_continue, &res);
	CHECK_EQUAL(handle, sro_aux_yield());
	check_detached();
}

static void reclaim(uintptr_t output, unsigned long count = 1UL)
{
	CHECK_TRUE(sro_aux_resume(handle));
	sro_mem_reclaim(output, count, sro_aux_continue, &res);
	CHECK_EQUAL(handle, sro_aux_yield());
	check_detached();
}

static void start_reclaim(void)
{
	CHECK_TRUE(sro_aux_resume(handle));
	sro_aux_start_reclaim(&res, RMI_SUCCESS);
	my_sro_protocol()->expected_fid =
		(EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_RECLAIM) ?
		SMC_RMI_OP_MEM_RECLAIM : SMC_RMI_OP_CONTINUE;
	CHECK_EQUAL(handle, sro_aux_yield());
	check_detached();
}

static void finish(unsigned long status)
{
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(SRO_AUX_COMPLETE, my_sro_aux_object()->phase);
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, my_sro_protocol()->expected_fid);
	sro_dispatch(SMC_RMI_OP_CONTINUE, sro_aux_continue, &res);
	CHECK_EQUAL(status, res.x[0]);

	/* The fixture owns the header; finish it without a runtime adapter. */
	struct granule *g = tr_find_fine_granule(owner_pa);

	granule_lock(g, GRANULE_STATE_PARTIAL_SRO);
	struct sro_aux_object *object = (struct sro_aux_object *)
		buffer_granule_map(g, SLOT_REC);

	sro_aux_finish(object);
	CHECK_EQUAL(0UL, object->binding.handle_plus_one);
	buffer_unmap(object);
	granule_unlock_transition_to_delegated(g);
	check_detached();
	CHECK_FALSE(sro_aux_resume(handle));
}

/*
 * TC1: Keep the active AUX context mapped directly to its owner.
 *
 * Public APIs tested:
 *   sro_aux_resume(), sro_aux_yield(), my_sro_aux_object(),
 *   my_sro_protocol().
 *
 * Aim:
 *   Verify that protocol changes update the owner in place and survive
 *   runtime slot reuse and CPU migration.
 *
 * Method:
 *   Resume the fixture operation, map the owner through SLOT_REC and update
 *   range_desc_count through the active protocol. Read the count again while
 *   SLOT_REC maps a different, zeroed granule. Yield and resume on simulated
 *   CPU 1 before starting reclaim and finishing.
 *
 * Expected results:
 *   The owner alias immediately observes the protocol update and RESERVED
 *   state. The count read through SLOT_SRO_OBJECT stays at 7 during slot
 *   reuse. CPU 1 recovers that count from the owner on resume. Cleanup
 *   completes successfully.
 *
 *   The host harness models slot reuse and CPU migration. AArch64 translation,
 *   TLB maintenance and visibility between physical PEs require on-target tests.
 */
TEST(sro_aux_tests, owner_is_updated_in_place_and_survives_runtime_slot_reuse)
{
	CHECK_TRUE(sro_aux_resume(handle));
	struct sro_aux_object *object = my_sro_aux_object();
	struct granule *g = tr_find_fine_granule(owner_pa);

	granule_lock(g, GRANULE_STATE_PARTIAL_SRO);
	struct sro_aux_object *alias = (struct sro_aux_object *)
		buffer_granule_map(g, SLOT_REC);

	CHECK_TRUE(alias != my_sro_aux_object());
	CHECK_EQUAL(SLOT_SRO_OBJECT, host_util_buf_to_slot(my_sro_aux_object()));
	CHECK_TRUE(my_sro_protocol() == &object->protocol);
	/* The runtime alias sees changes before yield: there is no saved copy. */
	my_sro_protocol()->range_desc_count = 7UL;
	CHECK_EQUAL(7UL, alias->protocol.range_desc_count);
	CHECK_EQUAL(SRO_STATE_RESERVED, alias->protocol.state);
	buffer_unmap(alias);
	granule_unlock(g);

	/* Reusing the runtime slot must not replace the active context mapping. */
	struct granule *other = tr_find_fine_granule(alloc_page(GRANULE_STATE_DELEGATED));

	granule_lock(other, GRANULE_STATE_DELEGATED);
	void *mapping = buffer_granule_map_zeroed(other, SLOT_REC);

	CHECK_TRUE(object == my_sro_aux_object());
	CHECK_EQUAL(7UL, my_sro_protocol()->range_desc_count);
	buffer_unmap(mapping);
	granule_unlock(other);
	CHECK_EQUAL(handle, sro_aux_yield());
	check_detached();

	host_util_set_cpuid(1U);
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(7UL, my_sro_protocol()->range_desc_count);
	CHECK_TRUE(my_sro_protocol() == &my_sro_aux_object()->protocol);
	my_sro_protocol()->range_desc_count = 0UL;
	CHECK_EQUAL(handle, sro_aux_yield());
	check_detached();
	start_reclaim();
	finish(RMI_SUCCESS);
}


/*
 * TC2: Validate object handles and reject concurrent attachment.
 *
 * Public APIs tested:
 *   sro_aux_resume(), sro_aux_yield().
 *
 * Aim:
 *   Verify handle validation and exclusive CPU ownership of an attached AUX
 *   operation.
 *
 * Method:
 *   Try handles with reserved bits, invalid or mismatched types, an NS owner
 *   address and a zero owner address. Resume the valid handle on CPU 0 and
 *   attempt to resume it on CPU 1 before CPU 0 yields. Start reclaim and
 *   finish through the genuine binding.
 *
 * Expected results:
 *   Every invalid or concurrently owned handle is rejected without leaving a
 *   CPU attachment or mapping. The genuine handle remains usable, and cleanup
 *   completes with no reclaim request.
 */
TEST(sro_aux_tests, object_handles_validate_type_alignment_and_running_ownership)
{
	unsigned long invalid[] = {
		handle | INPLACE(SRO_OBJECT_HANDLE_RES0, 1UL),
		handle & ~MASK(SRO_OBJECT_HANDLE_TYPE),
		(handle & ~MASK(SRO_OBJECT_HANDLE_TYPE)) |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_RD),
		(handle & ~MASK(SRO_OBJECT_HANDLE_TYPE)) |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_PDEV),
		(handle & ~MASK(SRO_OBJECT_HANDLE_TYPE)) |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_VDEV),
		(handle & ~MASK(SRO_OBJECT_HANDLE_TYPE)) | MASK(SRO_OBJECT_HANDLE_TYPE),
		SRO_OBJECT_HANDLE_FLAG_BIT | params_pa |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_REC),
		SRO_OBJECT_HANDLE_FLAG_BIT |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_REC)
	};

	for (unsigned long candidate : invalid) {
		CHECK_FALSE(sro_aux_resume(candidate));
		check_detached();
	}
	CHECK_TRUE(sro_aux_resume(handle));
	host_util_set_cpuid(1U);
	CHECK_FALSE(sro_aux_resume(handle));
	check_detached();
	host_util_set_cpuid(0U);
	CHECK_EQUAL(handle, sro_aux_yield());
	/* Rejected lookups leave the genuine binding usable. */
	start_reclaim();
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	finish(RMI_SUCCESS);
}


/*
 * TC3: Reject an ordinary PARTIAL granule carrying a copied AUX header.
 *
 * Public APIs tested:
 *   sro_aux_resume().
 *
 * Aim:
 *   Verify that a consistent copied header cannot bypass the requirement for
 *   PARTIAL_SRO ownership.
 *
 * Method:
 *   Copy the fixture owner header into an NS page, adjust its handle and
 *   owner pointer and transition the page to ordinary PARTIAL state. Attempt
 *   to resume the forged handle, then restore the page and finish the genuine
 *   operation.
 *
 * Expected results:
 *   Resume rejects the forged handle. Its protocol remains SEALED and its
 *   granule remains PARTIAL. The genuine operation still starts reclaim and
 *   finishes successfully.
 */
TEST(sro_aux_tests, ordinary_partial_granule_cannot_impersonate_aux_owner)
{
	uintptr_t fake_pa = alloc_page();
	struct granule *g_fake = tr_find_fine_granule(fake_pa);
	unsigned long fake_handle = SRO_OBJECT_HANDLE_FLAG_BIT | fake_pa |
		INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_REC);
	struct sro_aux_object *fake = (struct sro_aux_object *)fake_pa;

	/* Copy a valid header and adjust both identities to make the spoof consistent. */
	*fake = *(struct sro_aux_object *)owner_pa;
	fake->binding.handle_plus_one = fake_handle + 1UL;
	fake->g_object = g_fake;

	/* Ordinary PARTIAL memory can remain Non-secure during delegation. */
	granule_lock(g_fake, GRANULE_STATE_NS);
	granule_unlock_transition(g_fake, GRANULE_STATE_PARTIAL);
	CHECK_FALSE(sro_aux_resume(fake_handle));
	CHECK_EQUAL(SRO_STATE_SEALED, fake->protocol.state);
	CHECK_EQUAL(GRANULE_STATE_PARTIAL, granule_unlocked_state(g_fake));
	granule_lock(g_fake, GRANULE_STATE_PARTIAL);
	granule_unlock_transition(g_fake, GRANULE_STATE_NS);

	start_reclaim();
	finish(RMI_SUCCESS);
}


/*
 * TC4: Bind embedded AUX storage before accepting donated pages.
 *
 * Public APIs tested:
 *   sro_aux_resume(), sro_aux_yield(), sro_ctx_addr_list().
 *
 * Aim:
 *   Verify that continuation and bounded descriptor storage reside in the
 *   owner and are rebound after CPU migration.
 *
 * Method:
 *   Resume before any donation and compare the active address-list pointer
 *   with the owner range_desc array and its capacity. Yield, inspect the
 *   cleared persisted pointer and resume on CPU 1 before starting reclaim.
 *
 * Expected results:
 *   The transfer count is zero and the embedded list capacity is
 *   MAX_SRO_AUX_GRANULES. Yield clears the transient list pointer; CPU 1
 *   rebinds it to the owner array and retains the eight-page request. Cleanup
 *   needs no reclaim.
 */
TEST(sro_aux_tests, continuation_and_bounded_list_are_embedded_before_any_donation)
{
	CHECK_TRUE(sro_aux_resume(handle));
	struct sro_aux_object *object = my_sro_aux_object();

	CHECK_EQUAL(0UL, object->total_transferred);
	POINTERS_EQUAL(object->range_desc, sro_ctx_addr_list()->range_desc);
	CHECK_EQUAL(MAX_SRO_AUX_GRANULES, object->addr_list.max_count);
	CHECK_EQUAL(SLOT_SRO_OBJECT, host_util_buf_to_slot(my_sro_aux_object()));
	CHECK_EQUAL(handle, sro_aux_yield());
	CHECK_TRUE(((struct sro_aux_object *)owner_pa)->addr_list.range_desc == NULL);
	host_util_set_cpuid(1U);
	CHECK_TRUE(sro_aux_resume(handle));
	POINTERS_EQUAL(my_sro_aux_object()->range_desc, sro_ctx_addr_list()->range_desc);
	CHECK_EQUAL(8UL, my_sro_aux_object()->requested_aux_granules);
	CHECK_EQUAL(handle, sro_aux_yield());
	start_reclaim();
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	finish(RMI_SUCCESS);
}

/*
 * TC5: Retain the final nonempty entry in a sparse host list.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_aux_resume(), sro_mem_reclaim().
 *
 * Aim:
 *   Verify scanning of a full sparse host list and preservation of accepted
 *   donation state independently of the NS list.
 *
 * Method:
 *   Zero the host list and place one delegated-page descriptor in its final
 *   slot. Donate the full list, overwrite it with 0xFF and resume on CPU 1.
 *   Start reclaim, return the page and finish.
 *
 * Expected results:
 *   Donation consumes one entry. CPU 1 sees one transferred page with the
 *   correct address, and reclamation returns its original descriptor with
 *   memory request NONE. Terminal completion succeeds.
 */
TEST(sro_aux_tests, sparse_full_host_list_uses_last_descriptor_across_cpus)
{
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);

	(void)memset((void *)list_pa, 0, GRANULE_SIZE);
	((unsigned long *)list_pa)[ADDR_LIST_MAX_RANGES - 1UL] = desc(page);
	donate(ADDR_LIST_MAX_RANGES);
	CHECK_EQUAL(1UL, res.x[1]);
	(void)memset((void *)list_pa, 0xff, GRANULE_SIZE);
	host_util_set_cpuid(1U);
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(1UL, my_sro_aux_object()->total_transferred);
	CHECK_EQUAL(page, my_sro_aux_object()->aux_granules_pa[0]);
	CHECK_EQUAL(handle, sro_aux_yield());
	start_reclaim();
	reclaim(list_pa);
	CHECK_EQUAL(desc(page), *(unsigned long *)list_pa);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	finish(RMI_SUCCESS);
}

/*
 * TC6: Reject more nonempty descriptors than the owner can store.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_aux_resume().
 *
 * Aim:
 *   Verify that an oversized nonempty descriptor list is rejected before any
 *   donor is accepted.
 *
 * Method:
 *   Fill MAX_SRO_AUX_GRANULES + 1 list entries with a delegated-page
 *   descriptor and attempt donation. Inspect the donor state and owner
 *   transfer count, then start reclaim and finish.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT. The donor remains DELEGATED and the
 *   transfer count remains zero. Cleanup finishes successfully without
 *   reclamation.
 */
TEST(sro_aux_tests, bounded_copy_rejects_excess_nonempty_descriptors_before_donation)
{
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);
	unsigned long *list = (unsigned long *)list_pa;

	for (unsigned int i = 0U; i <= MAX_SRO_AUX_GRANULES; i++) {
		list[i] = desc(page);
	}
	donate(MAX_SRO_AUX_GRANULES + 1U);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(page)));
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(0UL, my_sro_aux_object()->total_transferred);
	CHECK_EQUAL(handle, sro_aux_yield());
	start_reclaim();
	finish(RMI_SUCCESS);
}

/*
 * TC7: Validate a malformed sparse tail before accepting a valid prefix.
 *
 * Public APIs tested:
 *   sro_mem_donate().
 *
 * Aim:
 *   Verify that an invalid descriptor at the end of a sparse list prevents
 *   donation of its valid first entry.
 *
 * Method:
 *   Place a valid delegated-page descriptor first and an UNDELEGATED
 *   descriptor in the final slot of an otherwise empty host list. Donate the
 *   full list, then start reclaim and finish.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT and the valid donor remains DELEGATED.
 *   Cleanup completes without reclaiming a prefix.
 */
TEST(sro_aux_tests, malformed_sparse_tail_does_not_accept_valid_prefix)
{
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);
	unsigned long *list = (unsigned long *)list_pa;

	(void)memset(list, 0, GRANULE_SIZE);
	list[0] = desc(page);
	list[ADDR_LIST_MAX_RANGES - 1UL] = desc(page, 1UL, RMI_OP_MEM_UNDELEGATED);
	donate(ADDR_LIST_MAX_RANGES);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(page)));
	start_reclaim();
	finish(RMI_SUCCESS);
}

/*
 * TC8: Bound list access to the page and preserve zero-capacity progress.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_mem_reclaim().
 *
 * Aim:
 *   Verify handling of an empty donation list, output capacity zero and
 *   oversized counts at the final descriptor slot.
 *
 * Method:
 *   Donate an empty list with count ~0UL, then donate one page through the
 *   final list slot with the same count. Start reclaim with capacity zero and
 *   retry through the final slot with count ~0UL.
 *
 * Expected results:
 *   The empty donation consumes nothing and preserves the eight-page request.
 *   The final-slot donation consumes one entry. Zero-capacity reclaim returns
 *   nothing and leaves the page REC_AUX; the final-slot retry returns its
 *   descriptor and completion succeeds.
 */
TEST(sro_aux_tests, empty_list_and_page_boundary_preserve_pending_request)
{
	(void)memset((void *)list_pa, 0, GRANULE_SIZE);
	donate(~0UL);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(8UL * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);

	((unsigned long *)list_pa)[ADDR_LIST_MAX_RANGES - 1UL] = desc(page);
	donate(~0UL, GRANULE_SIZE - sizeof(unsigned long));
	CHECK_EQUAL(1UL, res.x[1]);
	start_reclaim();
	reclaim(list_pa, 0UL);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(GRANULE_STATE_REC_AUX,
		    granule_unlocked_state(tr_find_fine_granule(page)));
	reclaim(list_pa + GRANULE_SIZE - sizeof(unsigned long), ~0UL);
	CHECK_EQUAL(1UL, res.x[1]);
	CHECK_EQUAL(desc(page), ((unsigned long *)list_pa)[ADDR_LIST_MAX_RANGES - 1UL]);
	finish(RMI_SUCCESS);
}

/*
 * TC9: Retain an accepted donor prefix after invalid input.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_mem_reclaim().
 *
 * Aim:
 *   Verify that an invalid later donor preserves accepted pages and an
 *   invalid first donor does not discard the operation.
 *
 * Method:
 *   Donate a valid delegated page followed by the PARTIAL_SRO owner granule.
 *   Retry with the owner as the first donor, then start reclaim and return
 *   the accepted page.
 *
 * Expected results:
 *   The first call consumes one entry and requests seven more pages. The
 *   retry returns RMI_ERROR_INPUT with zero entries consumed. Reclamation
 *   returns the accepted page descriptor and terminal completion succeeds.
 */
TEST(sro_aux_tests, later_invalid_donor_keeps_prefix_and_first_invalid_donor_allows_retry)
{
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);
	unsigned long *list = (unsigned long *)list_pa;

	list[0] = desc(page);
	list[1] = desc(owner_pa);
	donate(2UL);
	CHECK_EQUAL(1UL, res.x[1]);
	CHECK_EQUAL(7UL * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	list[0] = desc(owner_pa);
	donate();
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	start_reclaim();
	reclaim(list_pa);
	CHECK_EQUAL(desc(page), list[0]);
	finish(RMI_SUCCESS);
}

static void create_failure(unsigned long fid, struct smc_result *result)
{
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, fid);
	sro_aux_start_reclaim(result, RMI_ERROR_INPUT);
}

/*
 * TC10: Use the full AUX capacity without donating descriptor-storage pages.
 *
 * Public APIs tested:
 *   sro_aux_init_create(), sro_mem_donate(), sro_dispatch(),
 *   sro_mem_reclaim().
 *
 * Aim:
 *   Verify that embedded storage supports donation and rollback of
 *   MAX_SRO_AUX_GRANULES ordinary AUX pages.
 *
 * Method:
 *   Reinitialize the request to maximum capacity and donate separated pages
 *   so each needs a descriptor. Dispatch continuation to a callback that
 *   fails creation with RMI_ERROR_INPUT, reclaim all pages and finish.
 *
 * Expected results:
 *   Donation consumes every entry and requests continuation in CREATE phase.
 *   Reclamation returns every original descriptor, restores every donor to
 *   DELEGATED and requests NONE. Terminal continuation returns
 *   RMI_ERROR_INPUT.
 */
TEST(sro_aux_tests, maximum_aux_capacity_is_donated_and_reclaimed_without_storage_pages)
{
	CHECK_TRUE(sro_aux_resume(handle));
	struct granule *g_owner = my_sro_aux_object()->g_object;

	granule_lock(g_owner, GRANULE_STATE_PARTIAL_SRO);
	sro_aux_init_create(my_sro_aux_object(), MAX_SRO_AUX_GRANULES, &res);
	granule_unlock(g_owner);
	CHECK_EQUAL(handle, sro_aux_yield());
	uintptr_t pages[MAX_SRO_AUX_GRANULES];
	unsigned long *list = (unsigned long *)list_pa;

	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		pages[i] = alloc_page(GRANULE_STATE_DELEGATED);
		(void)alloc_page();
		list[i] = desc(pages[i]);
	}
	donate(ARRAY_SIZE(pages));
	CHECK_EQUAL(ARRAY_SIZE(pages), res.x[1]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(SRO_AUX_CREATE, my_sro_aux_object()->phase);
	sro_dispatch(SMC_RMI_OP_CONTINUE, create_failure, &res);
	CHECK_EQUAL(handle, sro_aux_yield());
	reclaim(list_pa, ADDR_LIST_MAX_RANGES);
	CHECK_EQUAL(ARRAY_SIZE(pages), res.x[1]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		CHECK_EQUAL(desc(pages[i]), list[i]);
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(pages[i])));
	}
	finish(RMI_ERROR_INPUT);
}

static void donation_tracking_error(bool valid_prefix)
{
	uintptr_t page = alloc_page(GRANULE_STATE_DELEGATED);
	unsigned int region_pages = (unsigned int)(tracking_region_get_size() / GRANULE_SIZE);
	uintptr_t untracked = test_helpers_allocate_granules_aligned(region_pages);
	unsigned long error = pack_return_code_level_addr(RMI_ERROR_TRACKING, 0U, untracked);
	unsigned long *list = (unsigned long *)list_pa;

	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(untracked,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_NONE));
	if (valid_prefix) {
		list[0] = desc(page);
		list[1] = desc(untracked);
		donate(2UL);
		CHECK_EQUAL(1UL, res.x[1]);
		CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	}
	list[0] = desc(untracked);
	donate();
	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(untracked,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_FINE));
	CHECK_EQUAL(valid_prefix ? RMI_OP_MEM_REQ_RECLAIM : RMI_OP_MEM_REQ_NONE,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	if (valid_prefix) {
		reclaim(list_pa);
		CHECK_EQUAL(desc(page), list[0]);
	}
	finish(error);
}

/*
 * TC11: Finish a first-donor tracking error without an empty reclaim phase.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_dispatch().
 *
 * Aim:
 *   Verify that a tracking error before any accepted donation can proceed
 *   directly to terminal continuation.
 *
 * Method:
 *   Disable tracking for a fresh aligned region and offer its first page as
 *   the first donor. Restore fine tracking and finish the operation without
 *   calling reclaim.
 *
 * Expected results:
 *   The error response requests NONE. Terminal continuation returns
 *   RMI_ERROR_TRACKING with the failing address and level zero.
 */
TEST(sro_aux_tests, first_tracking_error_completes_without_empty_reclaim)
{
	donation_tracking_error(false);
}

/*
 * TC12: Reclaim an accepted prefix after a first-donor tracking error.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_mem_reclaim(), sro_dispatch().
 *
 * Aim:
 *   Verify retention of an accepted donation when a later call encounters an
 *   untracked first donor.
 *
 * Method:
 *   Submit a delegated page followed by a page from an untracked region.
 *   Retry with the untracked page first, restore tracking, reclaim the
 *   accepted prefix and finish.
 *
 * Expected results:
 *   The first call accepts one entry and keeps requesting donation. The retry
 *   requests RECLAIM. Reclamation returns the accepted page descriptor, and
 *   terminal continuation returns RMI_ERROR_TRACKING with the failing address
 *   and level zero.
 */
TEST(sro_aux_tests, later_tracking_error_retains_accepted_prefix_for_reclaim)
{
	donation_tracking_error(true);
}

static void reclaim_copy_fault(unsigned int first_count, unsigned int retry_count)
{
	uintptr_t pages[] = { alloc_page(GRANULE_STATE_DELEGATED), 0UL };

	(void)alloc_page();
	pages[1] = alloc_page(GRANULE_STATE_DELEGATED);
	unsigned long *list = (unsigned long *)list_pa;
	uintptr_t bad_list = alloc_page();

	list[0] = desc(pages[0]);
	list[1] = desc(pages[1]);
	donate(2UL);
	start_reclaim();
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
	reclaim(bad_list, first_count);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(first_count == ARRAY_SIZE(pages) ? SRO_AUX_COMPLETE : SRO_AUX_RECLAIM,
		    my_sro_aux_object()->phase);
	CHECK_EQUAL(SMC_RMI_OP_MEM_RECLAIM, my_sro_protocol()->expected_fid);
	CHECK_EQUAL(handle, sro_aux_yield());
	for (unsigned int i = 0U; i < first_count; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(pages[i])));
		(void)memset((void *)pages[i], 0xa5, GRANULE_SIZE);
	}
	reclaim(bad_list, 1UL);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	host_util_pas_enable(false);
	CHECK_FALSE(sro_ctx_is_idle());
	host_util_set_cpuid(1U);
	unsigned int returned = 0U;

	while (returned < ARRAY_SIZE(pages)) {
		reclaim(list_pa, retry_count);
		CHECK_TRUE(res.x[1] > 0UL);
		for (unsigned int i = 0U; i < res.x[1]; i++) {
			CHECK_EQUAL(desc(pages[returned]), list[i]);
			returned++;
		}
	}
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	finish(RMI_SUCCESS);
}

/*
 * TC13: Retry pending reclaim descriptors with a smaller output capacity.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_mem_reclaim(), sro_aux_resume(), sro_ctx_is_idle().
 *
 * Aim:
 *   Verify that pending output descriptors survive AUX page reuse, repeated
 *   NS copy failure and CPU migration when retry capacity shrinks.
 *
 * Method:
 *   Donate two separated pages and start reclaim. Reclaim both through a
 *   secure output page, overwrite the now-DELEGATED AUX pages and repeat the
 *   faulty copy. Retry from CPU 1 with capacity one until both descriptors
 *   are returned.
 *
 * Expected results:
 *   Faulty copies return RMI_ERROR_INPUT with no descriptors written. The
 *   owner reaches COMPLETE but still expects RECLAIM, and the system remains
 *   non-idle. Retries return both original descriptors in order, then request
 *   NONE and finish successfully.
 */
TEST(sro_aux_tests, reclaim_copy_fault_survives_page_reuse_and_smaller_retry)
{
	reclaim_copy_fault(2U, 1U);
}

/*
 * TC14: Retry pending reclaim descriptors with a larger output capacity.
 *
 * Public APIs tested:
 *   sro_mem_donate(), sro_mem_reclaim(), sro_aux_resume(), sro_ctx_is_idle().
 *
 * Aim:
 *   Verify that a failed partial reclaim preserves its output and remaining
 *   pages when the retry capacity grows.
 *
 * Method:
 *   Donate two separated pages and start reclaim. Reclaim one through a
 *   secure output page, overwrite the now-DELEGATED first AUX page and repeat
 *   the faulty copy. Retry from CPU 1 with capacity two until both
 *   descriptors are returned.
 *
 * Expected results:
 *   Faulty copies return RMI_ERROR_INPUT with no descriptors written. The
 *   owner remains in RECLAIM phase and the system remains non-idle. Retries
 *   return both original descriptors in order, then request NONE and finish
 *   successfully.
 */
TEST(sro_aux_tests, reclaim_copy_fault_survives_page_reuse_and_larger_retry)
{
	reclaim_copy_fault(1U, 2U);
}

/*
 * TC15: Complete a zero-AUX creation failure without reclamation.
 *
 * Public APIs tested:
 *   sro_aux_init_create(), sro_dispatch(), sro_aux_yield().
 *
 * Aim:
 *   Verify the continuation contract and failure path when creation needs no
 *   AUX pages.
 *
 * Method:
 *   Reinitialize the fixture request with zero AUX pages. Inspect the phase,
 *   cancellation flag and memory request, then dispatch continuation to the
 *   creation-failure callback and finish.
 *
 * Expected results:
 *   Initialization leaves CREATE phase, disables cancellation, requests NONE
 *   and clears the transfer descriptor. Failure still requests NONE, and
 *   terminal continuation returns RMI_ERROR_INPUT without reclaim.
 */
TEST(sro_aux_tests, zero_aux_create_failure_needs_no_reclaim)
{
	CHECK_TRUE(sro_aux_resume(handle));
	struct granule *g_owner = my_sro_aux_object()->g_object;

	granule_lock(g_owner, GRANULE_STATE_PARTIAL_SRO);
	sro_aux_init_create(my_sro_aux_object(), 0U, &res);
	granule_unlock(g_owner);
	CHECK_EQUAL(SRO_AUX_CREATE, my_sro_aux_object()->phase);
	CHECK_FALSE(my_sro_protocol()->can_cancel);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[2]);
	sro_dispatch(SMC_RMI_OP_CONTINUE, create_failure, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(handle, sro_aux_yield());
	finish(RMI_ERROR_INPUT);
}

/*
 * TC16: Finish zero-AUX destruction with terminal continuation only.
 *
 * Public APIs tested:
 *   sro_aux_init_destroy(), sro_dispatch(), sro_aux_yield().
 *
 * Aim:
 *   Verify that destroying an owner with no AUX pages skips reclamation.
 *
 * Method:
 *   Initialize destruction with a NULL AUX array and count zero. Inspect the
 *   phase, cancellation flag, expected command and memory request, then yield
 *   and finish.
 *
 * Expected results:
 *   The owner immediately reaches COMPLETE, cannot be cancelled and expects
 *   OP_CONTINUE. The memory request is NONE with a zero transfer descriptor,
 *   and terminal continuation returns RMI_SUCCESS.
 */
TEST(sro_aux_tests, zero_aux_destroy_requests_only_terminal_continue)
{
	CHECK_TRUE(sro_aux_resume(handle));
	struct granule *g_owner = my_sro_aux_object()->g_object;

	granule_lock(g_owner, GRANULE_STATE_PARTIAL_SRO);
	sro_aux_init_destroy(my_sro_aux_object(), NULL, 0U, &res);
	granule_unlock(g_owner);
	CHECK_EQUAL(SRO_AUX_COMPLETE, my_sro_aux_object()->phase);
	CHECK_FALSE(my_sro_protocol()->can_cancel);
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, my_sro_protocol()->expected_fid);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[2]);
	CHECK_EQUAL(handle, sro_aux_yield());
	finish(RMI_SUCCESS);
}
