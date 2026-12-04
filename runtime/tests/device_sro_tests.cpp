/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <buffer.h>
#include <dev.h>
#include <host_utils.h>
#include <host_utils_pci.h>
#include <psmmu.h>
#include <realm.h>
#include <smc-handler.h>
#include <smmuv3_psmmu.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
#include <vdev_test.h>
}

static bool mapped_slots[NR_CPU_SLOTS];

static void *track_device_map(unsigned int slot, unsigned long addr)
{
	CHECK_FALSE(mapped_slots[slot]);
	mapped_slots[slot] = true;
	return host_util_slot_map(slot, addr);
}

static void track_device_unmap(void *buf)
{
	unsigned int slot = host_util_buf_to_slot(buf);

	CHECK_TRUE(mapped_slots[slot]);
	mapped_slots[slot] = false;
	host_util_slot_unmap(buf);
}

TEST_GROUP(device_sro_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(true);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		union test_harness_cbs cb;

		cb.buffer_map = track_device_map;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
		cb.buffer_unmap = track_device_unmap;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));
	}

	TEST_TEARDOWN()
	{
		for (unsigned int i = 0U; i < NR_CPU_SLOTS; i++) {
			CHECK_FALSE(mapped_slots[i]);
		}
		host_util_set_cpuid(0U);
		smmuv3_psmmu_reset(smmuv3_psmmu_find(host_util_get_smmu_ns_base(0U)));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_UNMAP));
	}
};

static uintptr_t alloc_page(unsigned char state = GRANULE_STATE_NS)
{
	uintptr_t pa = test_helpers_allocate_granules(1U);
	struct smc_result res = {};

	if (state != GRANULE_STATE_NS) {
		smc_granule_range_delegate(pa, pa + GRANULE_SIZE, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		if (state != GRANULE_STATE_DELEGATED) {
			struct granule *g;

			CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(pa, GRANULE_SIZE,
					GRANULE_STATE_DELEGATED, &g));

			granule_unlock_transition(g, state);
		}
	}
	return pa;
}

static unsigned long desc(uintptr_t pa, unsigned long count = 1UL)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, pa >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_DELEGATED);
}

static void expect_aux_context(unsigned long handle, uintptr_t owner)
{
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_TRUE(sro_ctx_is_aux());
	struct sro_aux_object *ctx = my_sro_aux_object();

	POINTERS_EQUAL(tr_find_fine_granule(owner), ctx->g_object);
	POINTERS_EQUAL(&ctx->protocol, my_sro_protocol());
	(void)sro_aux_yield();
}

static void drain_device(unsigned long handle, uintptr_t list_pa,
			 const uintptr_t *pages, unsigned int count,
			 unsigned long terminal)
{
	bool seen[MAX_SRO_AUX_GRANULES] = {};
	unsigned int returned = 0U;
	struct smc_result res = {};

	while (returned < count) {
		smc_op_mem_reclaim(handle, list_pa, ADDR_LIST_MAX_RANGES, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		for (unsigned long i = 0UL; i < res.x[1]; i++) {
			unsigned long range = ((unsigned long *)list_pa)[i];
			uintptr_t base = RMI_ADDR_RDESC_4K_GET_ADDR(range);
			unsigned long range_count = EXTRACT(RMI_ADDR_RDESC_4K_CNT, range);

			for (unsigned long n = 0UL; n < range_count; n++) {
				bool found = false;

				for (unsigned int j = 0U; j < count; j++) {
					if (pages[j] == base + n * GRANULE_SIZE) {
						CHECK_FALSE(seen[j]);
						seen[j] = true;
						found = true;
						returned++;
						break;
					}
				}
				CHECK_TRUE(found);
			}
		}
		CHECK_TRUE((res.x[1] != 0UL) || (returned == count));
	}
	CHECK_EQUAL(count, returned);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(terminal, res.x[0]);
}

static unsigned long start_pdev(uintptr_t pd_pa, uintptr_t params_pa,
				unsigned int max_vdevs = 1U)
{
	struct rmi_pdev_params *params = (struct rmi_pdev_params *)params_pa;
	struct smc_result res = {};

	(void)memset(params, 0, sizeof(*params));
	params->flags = INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP) |
			INPLACE(RMI_PDEV_FLAGS_SPDM, RMI_PDEV_SPDM_TRUE);
	params->hb_base = host_utils_pci_get_ecam_base();
	params->pdev_id = 1UL;
	params->rid_base = 1U;
	params->rid_top = 1U + max_vdevs;
	params->hash_algo = RMI_HASH_SHA_256;
	smc_pdev_create(pd_pa, params_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_TRUE(RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]) > 0UL);
	return res.x[1];
}

/*
 * TC1: Preserve PDEV parameters and cancel after an invalid donation.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that PDEV creation keeps its validated parameter snapshot and
 *   accepted AUX pages across CPU changes and a donation error.
 *
 * Method:
 *   Start PDEV creation, overwrite the host parameter page and donate two AUX
 *   pages from alternating CPUs. Inspect the pending PDEV, attempt to donate
 *   an already accepted page, then cancel, reclaim both pages and continue.
 *
 * Expected results:
 *   The pending PDEV retains BDF 1, SHA-256 and its original binding.
 *   Duplicate donation returns RMI_ERROR_INPUT with zero entries consumed.
 *   Cancellation requests RECLAIM; both accepted pages are returned exactly
 *   once and terminal continuation succeeds, leaving the owner DELEGATED.
 */
TEST(device_sro_tests, pdev_create_snapshot_and_invalid_donation_cancel)
{
	uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
	uintptr_t params_pa = alloc_page();
	uintptr_t list_pa = alloc_page();
	unsigned long handle = start_pdev(pd_pa, params_pa);
	uintptr_t pages[] = {alloc_page(GRANULE_STATE_DELEGATED),
			     alloc_page(GRANULE_STATE_DELEGATED)};
	struct smc_result res = {};

	/* Mutating Host parameters must not replace the validated snapshot. */
	(void)memset((void *)params_pa, 0xff, GRANULE_SIZE);
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		host_util_set_cpuid(i % 2U);
		*(unsigned long *)list_pa = desc(pages[i]);
		smc_op_mem_donate(handle, list_pa, 1UL, &res);
		CHECK_EQUAL(1UL, res.x[1]);
		expect_aux_context(handle, pd_pa);
	}
	struct granule *g_pd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(pd_pa, GRANULE_SIZE,
			GRANULE_STATE_PARTIAL_SRO, &g_pd));
	struct pdev *pd = (struct pdev *)buffer_granule_map(g_pd, SLOT_PDEV);

	CHECK_EQUAL(1UL, pd->dev.bdf);
	CHECK_EQUAL(RMI_HASH_SHA_256, pd->rmi_hash_algo);
	UNSIGNED_LONGS_EQUAL(handle + 1UL, pd->sro.binding.handle_plus_one);
	buffer_unmap(pd);
	granule_unlock(g_pd);
	*(unsigned long *)list_pa = desc(pages[0]);
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	drain_device(handle, list_pa, pages, ARRAY_SIZE(pages), RMI_SUCCESS);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(pd_pa)));
}

/*
 * TC2: Reject donating the PDEV that owns the pending operation.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that a pending PDEV cannot be accepted as its own AUX donor and
 *   remains cancellable.
 *
 * Method:
 *   Start PDEV creation and submit its PARTIAL_SRO owner granule as a
 *   delegated donor. Check that its context remains accessible, cancel
 *   without donating any AUX pages and continue.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT with zero entries consumed. Cancellation
 *   requests NONE and terminal continuation returns RMI_SUCCESS, leaving the
 *   owner DELEGATED.
 */
TEST(device_sro_tests, pdev_donation_rejects_own_object_and_allows_cancel)
{
	uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
	uintptr_t params_pa = alloc_page();
	uintptr_t list_pa = alloc_page();
	unsigned long handle = start_pdev(pd_pa, params_pa);
	struct smc_result res = {};

	*(unsigned long *)list_pa = desc(pd_pa);
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	expect_aux_context(handle, pd_pa);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(pd_pa)));
}


/* Create a PDEV through RMI with separated AUX pages and a live device app. */
static uintptr_t create_pdev(unsigned int max_vdevs, uintptr_t *pages,
			     unsigned int *count)
{
	uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
	uintptr_t params_pa = alloc_page();
	uintptr_t list_pa = alloc_page();
	unsigned long handle = start_pdev(pd_pa, params_pa, max_vdevs);
	struct smc_result res = {};

	*count = 0U;
	do {
		CHECK_TRUE(*count < MAX_PDEV_PARAM_AUX_GRANULES);
		(void)alloc_page();
		pages[*count] = alloc_page(GRANULE_STATE_DELEGATED);
		*(unsigned long *)list_pa = desc(pages[(*count)++]);
		smc_op_mem_donate(handle, list_pa, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(1UL, res.x[1]);
	} while (EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_DONATE);
	res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	return pd_pa;
}

/* Prepare a stopped PDEV, optionally extending its AUX backing to capacity. */
static uintptr_t create_pdev_for_destroy(unsigned int max_vdevs,
					uintptr_t *pages, unsigned int *count,
					bool maximum_capacity = false)
{
	uintptr_t pd_pa = create_pdev(max_vdevs, pages, count);
	unsigned int actual_count = *count;

	if (maximum_capacity) {
		while (*count < MAX_PDEV_PARAM_AUX_GRANULES) {
			(void)alloc_page();
			pages[(*count)++] = alloc_page(GRANULE_STATE_PDEV_AUX);
		}
	}
	struct granule *g_pd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(pd_pa, GRANULE_SIZE,
			GRANULE_STATE_PDEV, &g_pd));
	struct pdev *pd = (struct pdev *)buffer_granule_map(g_pd, SLOT_PDEV);

	/* Model the production app's full AUX capacity with the live host app. */
	for (unsigned int i = actual_count; i < *count; i++) {
		CHECK_TRUE(pd->num_app_aux < MAX_PDEV_APP_AUX_GRANULES);
		pd->g_app_aux[pd->num_app_aux++] = tr_find_fine_granule(pages[i]);
	}
	pd->rmi_state = RMI_PDEV_STATE_STOPPED;
	buffer_unmap(pd);
	granule_unlock(g_pd);
	return pd_pa;
}

/*
 * TC3: Destroy a PDEV with the maximum supported AUX backing.
 *
 * Public APIs tested:
 *   smc_pdev_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify destruction and reclamation at MAX_PDEV_PARAM_AUX_GRANULES
 *   capacity with a live device app.
 *
 * Method:
 *   Create a PDEV through RMI, extend its app AUX backing to model maximum
 *   capacity using separated pages and place it in STOPPED state. Destroy it,
 *   verify the embedded context and reclaim every recorded page before
 *   continuing.
 *
 * Expected results:
 *   The fixture contains the maximum AUX count and destruction returns
 *   RMI_INCOMPLETE. Reclamation returns every recorded page exactly once.
 *   Terminal continuation returns RMI_SUCCESS and the owner becomes
 *   DELEGATED.
 */
TEST(device_sro_tests, pdev_destroy_maximum_aux_capacity)
{
	uintptr_t pages[MAX_PDEV_PARAM_AUX_GRANULES];
	unsigned int count;
	uintptr_t pd_pa = create_pdev_for_destroy(
		PDEV_MAX_VDEVS(MAX_VDEVS_ORDER_PER_PDEV), pages, &count, true);
	uintptr_t list_pa = alloc_page();
	struct smc_result res = {};

	CHECK_EQUAL(MAX_PDEV_PARAM_AUX_GRANULES, count);
	smc_pdev_destroy(pd_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];

	expect_aux_context(handle, pd_pa);
	drain_device(handle, list_pa, pages, count, RMI_SUCCESS);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(pd_pa)));
}

/*
 * TC4: Retry PDEV reclaim output after AUX pages are reused.
 *
 * Public APIs tested:
 *   smc_pdev_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that pending reclaim descriptors survive NS output failure, host
 *   reuse of returned AUX pages and CPU migration.
 *
 * Method:
 *   Create a PDEV with a live device app and start destruction. Mark the
 *   output page secure in the PAS model and attempt to reclaim all AUX pages.
 *   Restore NS access, overwrite every now-DELEGATED AUX page and retry
 *   through a valid list on CPU 1.
 *
 * Expected results:
 *   The output fault returns RMI_ERROR_INPUT after the AUX pages have become
 *   DELEGATED. Retry returns every original page address exactly once despite
 *   overwritten contents, and terminal continuation succeeds.
 */
TEST(device_sro_tests, pdev_destroy_final_page_copy_retry)
{
	uintptr_t pages[MAX_PDEV_PARAM_AUX_GRANULES];
	unsigned int count;
	uintptr_t pd_pa = create_pdev_for_destroy(1U, pages, &count);
	uintptr_t list_pa = alloc_page();
	uintptr_t bad_list = alloc_page(GRANULE_STATE_DELEGATED);
	struct smc_result res = {};

	smc_pdev_destroy(pd_pa, &res);
	unsigned long handle = res.x[1];

	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
	smc_op_mem_reclaim(handle, bad_list, 512UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	for (unsigned int i = 0U; i < count; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(pages[i])));
		(void)memset((void *)pages[i], 0xa5, GRANULE_SIZE);
	}
	host_util_set_cpuid(1U);
	drain_device(handle, list_pa, pages, count, RMI_SUCCESS);
}

/*
 * TC5: Publish the PDEV with its expected ordinary AUX layout.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_op_mem_donate(), smc_op_continue(),
 *   smc_pdev_destroy(), smc_op_mem_reclaim().
 *
 * Aim:
 *   Verify that successful continuation assigns donated pages to the stream,
 *   VDEV-range and device-app payloads correctly.
 *
 * Method:
 *   Start PDEV creation with the real host device app and donate its three
 *   requested AUX pages individually. Continue on CPU 1, inspect the
 *   published PDEV and its AUX pointers, then model STOPPED state and destroy
 *   it.
 *
 * Expected results:
 *   Final donation requests NONE and continuation succeeds. The binding is
 *   cleared; pages 0, 1 and 2 back the stream, first VDEV-range block and
 *   first app AUX respectively. The PDEV has one app AUX page and NEW state,
 *   and destruction reclaims all three pages successfully.
 */
TEST(device_sro_tests, pdev_create_preserves_payload_and_aux_layout)
{
	uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
	uintptr_t params_pa = alloc_page();
	uintptr_t list_pa = alloc_page();
	unsigned long handle = start_pdev(pd_pa, params_pa);
	struct granule *g_pd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(pd_pa, GRANULE_SIZE,
			GRANULE_STATE_PARTIAL_SRO, &g_pd));
	struct pdev *pd = (struct pdev *)buffer_granule_map(g_pd, SLOT_PDEV);
	struct smc_result res = {};
	uintptr_t pages[3U];

	/* The host platform runs the real device app and requests its AUX page. */
	CHECK_EQUAL(ARRAY_SIZE(pages), pd->sro.requested_aux_granules);
	buffer_unmap(pd);
	granule_unlock(g_pd);
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		pages[i] = alloc_page(GRANULE_STATE_DELEGATED);
		*(unsigned long *)list_pa = desc(pages[i]);
		smc_op_mem_donate(handle, list_pa, 1UL, &res);
		CHECK_EQUAL(1UL, res.x[1]);
	}
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	host_util_set_cpuid(1U);
	res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	granule_lock(g_pd, GRANULE_STATE_PDEV);
	pd = (struct pdev *)buffer_granule_map(g_pd, SLOT_PDEV);
	CHECK_EQUAL(0UL, pd->sro.binding.handle_plus_one);
	POINTERS_EQUAL(tr_find_fine_granule(pages[0]), pd->g_stream_aux);
	POINTERS_EQUAL(tr_find_fine_granule(pages[1U]), pd->g_vdevs_ranges_aux[0]);
	POINTERS_EQUAL(tr_find_fine_granule(pages[2U]), pd->g_app_aux[0]);
	CHECK_EQUAL(1U, pd->num_app_aux);
	CHECK_EQUAL(RMI_PDEV_STATE_NEW, pd->rmi_state);
	/* Model completed device communication before destroying the object. */
	pd->rmi_state = RMI_PDEV_STATE_STOPPED;
	buffer_unmap(pd);
	granule_unlock(g_pd);
	smc_pdev_destroy(pd_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	drain_device(res.x[1], list_pa, pages, ARRAY_SIZE(pages), RMI_SUCCESS);
}

/*
 * TC6: Create and destroy a root-port PDEV synchronously.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_pdev_destroy().
 *
 * Aim:
 *   Verify that a root-port PDEV requires no AUX donation or continuation
 *   protocol.
 *
 * Method:
 *   Create a root-port PDEV with the host ECAM base, inspect its binding,
 *   model STOPPED state and destroy it.
 *
 * Expected results:
 *   Creation and destruction both return RMI_SUCCESS directly. The created
 *   PDEV has no SRO binding, and destruction leaves its owner granule
 *   DELEGATED.
 */
TEST(device_sro_tests, rootport_needs_no_aux_donation)
{
	uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
	uintptr_t params_pa = alloc_page();
	struct rmi_pdev_params *params = (struct rmi_pdev_params *)params_pa;
	struct smc_result res = {};

	(void)memset(params, 0, sizeof(*params));
	params->flags = INPLACE(RMI_PDEV_FLAGS_CATEGORY, RMI_PDEV_ROOTPORT);
	params->hb_base = host_utils_pci_get_ecam_base();
	smc_pdev_create(pd_pa, params_pa, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	struct granule *g_pd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(pd_pa, GRANULE_SIZE,
			GRANULE_STATE_PDEV, &g_pd));
	struct pdev *pd = (struct pdev *)buffer_granule_map(g_pd, SLOT_PDEV);

	CHECK_EQUAL(0UL, pd->sro.binding.handle_plus_one);
	pd->rmi_state = RMI_PDEV_STATE_STOPPED;
	buffer_unmap(pd);
	granule_unlock(g_pd);
	smc_pdev_destroy(pd_pa, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(pd_pa)));
}

/*
 * TC7: Cancel PDEV creation before and during AUX donation.
 *
 * Public APIs tested:
 *   smc_pdev_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue(), sro_aux_resume().
 *
 * Aim:
 *   Verify cancellation cleanup with zero, one and two accepted PDEV AUX
 *   pages.
 *
 * Method:
 *   For each donation count from zero to two, start PDEV creation, donate
 *   that many pages and cancel. Reclaim accepted pages when present, then
 *   continue and try to resume the old handle.
 *
 * Expected results:
 *   Donation keeps cancellation available. Cancellation returns
 *   RMI_INCOMPLETE and requests RECLAIM only when pages were accepted.
 *   Reclamation returns every accepted page exactly once, terminal
 *   continuation succeeds, the owner is DELEGATED and the old handle is
 *   rejected.
 */
TEST(device_sro_tests, cancelled_pdev_creation_returns_the_owner_and_all_donations)
{
	for (unsigned int count = 0U; count < 3U; count++) {
		uintptr_t pd_pa = alloc_page(GRANULE_STATE_DELEGATED);
		uintptr_t params_pa = alloc_page();
		uintptr_t list_pa = alloc_page();
		unsigned long handle = start_pdev(pd_pa, params_pa);
		uintptr_t pages[3];
		struct smc_result res = {};

		for (unsigned int i = 0U; i < count; i++) {
			pages[i] = alloc_page(GRANULE_STATE_DELEGATED);
			*(unsigned long *)list_pa = desc(pages[i]);
			smc_op_mem_donate(handle, list_pa, 1UL, &res);
			CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		}
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(count == 0U ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		if (count != 0U) {
			drain_device(handle, list_pa, pages, count, RMI_SUCCESS);
		} else {
			smc_op_continue(handle, 0UL, &res);
			CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		}
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(pd_pa)));
		CHECK_FALSE(sro_aux_resume(handle));
	}
}

/*
 * TC8: Reject cancellation throughout PDEV destruction.
 *
 * Public APIs tested:
 *   smc_pdev_destroy(), smc_op_cancel(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify rejected cancellations preserve reclaim progress and the binding.
 *
 * Method:
 *   Destroy a stopped PDEV with separated AUX pages. Try cancellation before
 *   reclamation and after each one-page batch, then continue the same handle.
 *
 * Expected results:
 *   Each cancellation returns RMI_ERROR_INPUT. All pages are reclaimed,
 *   continuation succeeds and the owner becomes DELEGATED.
 */
TEST(device_sro_tests, pdev_destroy_rejects_cancel_throughout_reclaim)
{
	uintptr_t pages[MAX_PDEV_PARAM_AUX_GRANULES];
	unsigned int count;
	uintptr_t pd_pa = create_pdev_for_destroy(1U, pages, &count);
	uintptr_t list = alloc_page();
	struct smc_result res = {};

	smc_pdev_destroy(pd_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];

	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	for (unsigned int i = 0U; i < count; i++) {
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		smc_op_mem_reclaim(handle, list, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(1UL, res.x[1]);
		CHECK_EQUAL(i + 1U == count ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	}
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(pd_pa)));
	for (unsigned int i = 0U; i < count; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(pages[i])));
	}
}
