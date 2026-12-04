/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <buffer.h>
#include <glob_data.h>
#include <granule.h>
#include <host_utils.h>
#include <pcpu_data.h>
#include <realm.h>
#include <rec.h>
}

#include <rmi_test_helpers.h>

extern "C" {
#include <smc-handler.h>
#include <smc-rmi.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
#include <tracking_region.h>
}

static bool mapped_slots[NR_CPU_SLOTS];

static void *track_realm_map(unsigned int slot, unsigned long addr)
{
	CHECK_FALSE(mapped_slots[slot]);
	mapped_slots[slot] = true;
	return host_util_slot_map(slot, addr);
}

static void track_realm_unmap(void *buf)
{
	unsigned int slot = host_util_buf_to_slot(buf);

	CHECK_TRUE(mapped_slots[slot]);
	mapped_slots[slot] = false;
	host_util_slot_unmap(buf);
}

static unsigned long encode_addr_desc(uintptr_t base, unsigned long count,
				      unsigned long state)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, base >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}

static bool delegate_range(uintptr_t start, uintptr_t end)
{
	struct smc_result res = {};
	uintptr_t current = start;

	while (current < end) {
		smc_granule_range_delegate(current, end, &res);
		if (res.x[0] != RMI_SUCCESS) {
			return false;
		}

		current = res.x[1];
		if (current == 0UL) {
			break;
		}
	}

	return true;
}

static void expect_aux_context(const struct rmi_test_realm *realm)
{
	CHECK_TRUE(sro_aux_resume(realm->handle));
	CHECK_TRUE(sro_ctx_is_aux());
	struct sro_aux_object *ctx = my_sro_aux_object();

	POINTERS_EQUAL(tr_find_fine_granule(realm->rd), ctx->g_object);
	POINTERS_EQUAL(&ctx->protocol, my_sro_protocol());
	(void)sro_aux_yield();
}

/* Start creation of a prepared Realm and check the initial donation request. */
static void start_realm_create(struct rmi_test_realm *realm)
{
	struct smc_result res = {};
	return_code_t rc;

	smc_realm_create(realm->rd, realm->params, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(RMI_PAGE_L3,
		    (unsigned long)EXTRACT(RMI_OP_DONATE_BLK_SIZE, res.x[2]));
	CHECK_EQUAL(RMI_OP_MEM_NON_CONTIG,
		    (unsigned long)EXTRACT(RMI_OP_DONATE_MEM_CONTIG, res.x[2]));
	CHECK_EQUAL(RMI_OP_MEM_DELEGATED,
		    (unsigned long)EXTRACT(RMI_OP_DONATE_MEM_STATE, res.x[2]));

	realm->handle = res.x[1];
	CHECK_EQUAL(MAX_RD_AUX_GRANULES, EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]));
	realm->num_aux = MAX_RD_AUX_GRANULES;
	expect_aux_context(realm);
	CHECK_EQUAL(GRANULE_STATE_PARTIAL_SRO,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm->rd)));
	CHECK_EQUAL(GRANULE_STATE_RTT,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm->rtt)));
}

/* Build a donation list, optionally separating AUX pages to prevent coalescing. */
static void allocate_realm_aux(struct rmi_test_realm *realm, bool separated)
{
	unsigned long *addr_list = (unsigned long *)realm->addr_list;

	for (unsigned int i = 0U; i < realm->num_aux; i++) {
		realm->aux[i] = test_helpers_allocate_granules(1U);
		CHECK_TRUE(delegate_range(realm->aux[i],
					  realm->aux[i] + GRANULE_SIZE));
		addr_list[i] = encode_addr_desc(realm->aux[i], 1UL,
					       RMI_OP_MEM_DELEGATED);

		if (separated && ((i + 1U) < realm->num_aux)) {
			(void)test_helpers_allocate_granules(1U);
		}
	}
}

/* Donate the prepared AUX list and check the state before OP_CONTINUE. */
static void donate_realm_aux(struct rmi_test_realm *realm)
{
	struct smc_result res = {};
	return_code_t rc;

	for (unsigned int i = 0U; i < realm->num_aux;) {
		unsigned int count = realm->num_aux - i;

		smc_op_mem_donate(realm->handle, realm->addr_list + i * sizeof(unsigned long),
				  count, &res);
		rc = unpack_return_code(res.x[0]);
		CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
		CHECK_EQUAL(count, res.x[1]);
		i += count;
		CHECK_EQUAL((i == realm->num_aux) ? RMI_OP_MEM_REQ_NONE :
			    RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		expect_aux_context(realm);
	}
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	for (unsigned int i = 0U; i < realm->num_aux; i++) {
		CHECK_EQUAL(GRANULE_STATE_RD_AUX,
			    (unsigned long)granule_unlocked_state(
						tr_find_fine_granule(realm->aux[i])));
	}
}

/* Check every returned live-object AUX page. */
static void reclaim_realm_aux(const struct rmi_test_realm *realm)
{
	struct smc_result res = {};
	bool returned[MAX_RD_AUX_GRANULES] = {};
	unsigned int count = 0U;

	do {
		smc_op_mem_reclaim(realm->handle, realm->addr_list, realm->num_aux, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_TRUE(res.x[1] > 0UL);
		for (unsigned long i = 0UL; i < res.x[1]; i++) {
			unsigned long desc = ((unsigned long *)realm->addr_list)[i];
			uintptr_t pa = RMI_ADDR_RDESC_4K_GET_ADDR(desc);

			CHECK_EQUAL(RMI_PAGE_L3, EXTRACT(RMI_ADDR_RDESC_4K_SZ, desc));
			CHECK_EQUAL(RMI_OP_MEM_DELEGATED, EXTRACT(RMI_ADDR_RDESC_4K_ST, desc));
			for (unsigned long j = 0UL; j < EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc); j++) {
				unsigned int idx = 0U;

				while ((idx < realm->num_aux) && (realm->aux[idx] != pa)) {
					idx++;
				}
				CHECK_TRUE(idx < realm->num_aux);
				CHECK_FALSE(returned[idx]);
				returned[idx] = true;
				count++;
				pa += GRANULE_SIZE;
			}
		}
		expect_aux_context(realm);
	} while (EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_RECLAIM);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(realm->num_aux, count);
}

/* Create a valid Realm through RMI before testing its destroy protocol. */
static void init_destroy_realm(struct rmi_test_realm *realm, bool separated_aux)
{
	rmi_test_realm_prepare(realm);
	rmi_test_realm_create(realm, separated_aux);
}

/* Terminate a Realm with no RECs or child RTTs; return its destroy SRO handle. */
static unsigned long start_realm_destroy(struct rmi_test_realm *realm)
{
	struct smc_result res = {};
	return_code_t rc;

	smc_realm_terminate(realm->rd, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	smc_realm_destroy(realm->rd, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(GRANULE_STATE_PARTIAL_SRO,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm->rd)));

	return res.x[1];
}

/* Check that destruction returned the RD, root RTT and AUX pages to DELEGATED. */
static void check_realm_destroyed(const struct rmi_test_realm *realm)
{
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm->rd)));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm->rtt)));

	for (unsigned int i = 0U; i < realm->num_aux; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    (unsigned long)granule_unlocked_state(
						tr_find_fine_granule(realm->aux[i])));
	}
}

TEST_GROUP(realm_sro_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(false);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		union test_harness_cbs cb;

		cb.buffer_map = track_realm_map;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
		cb.buffer_unmap = track_realm_unmap;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));
	}

	TEST_TEARDOWN()
	{
		for (unsigned int i = 0U; i < NR_CPU_SLOTS; i++) {
			CHECK_FALSE(mapped_slots[i]);
		}
		CHECK_TRUE(sro_ctx_is_idle());
		host_util_set_cpuid(0U);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_UNMAP));
	}
};

/*
 * TC1: Create a Realm after donating its requested AUX pages.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify the Realm creation donation contract and successful publication
 *   after all AUX pages are supplied.
 *
 * Method:
 *   Prepare valid Realm inputs, start creation and donate every requested RD
 *   AUX page. Continue creation, then destroy the resulting Realm through RMI
 *   and check the final granule states.
 *
 * Expected results:
 *   Creation initially returns RMI_INCOMPLETE and requests
 *   MAX_RD_AUX_GRANULES delegated 4KB pages. The RD is PARTIAL_SRO and the
 *   root RTT is reserved in RTT state. Donation leaves AUX pages RD_AUX and
 *   requests NONE; continuation succeeds. Destruction returns all owned
 *   granules to DELEGATED.
 */
TEST(realm_sro_tests, realm_create_donate_requests_continue)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	allocate_realm_aux(&realm, false);
	donate_realm_aux(&realm);

	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	rmi_test_realm_destroy(&realm);
	check_realm_destroyed(&realm);
}

/*
 * TC2: Cancel Realm creation after an invalid donation.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that an invalid donor preserves an accepted AUX page and leaves
 *   creation cancellable.
 *
 * Method:
 *   Start Realm creation, donate one delegated AUX page and then submit an NS
 *   page described as delegated. Cancel the pending operation, reclaim the
 *   accepted page and continue.
 *
 * Expected results:
 *   The invalid donation returns RMI_ERROR_INPUT with zero entries consumed.
 *   Cancellation requests RECLAIM, reclamation requests NONE and terminal
 *   continuation succeeds. The RD, root RTT and accepted AUX page are
 *   DELEGATED.
 */
TEST(realm_sro_tests, realm_create_invalid_donation_allows_cancel)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};
	return_code_t rc;
	unsigned long *addr_list;
	uintptr_t bad_aux;

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	allocate_realm_aux(&realm, false);

	addr_list = (unsigned long *)realm.addr_list;
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	bad_aux = test_helpers_allocate_granules(1U);
	addr_list[0] = encode_addr_desc(bad_aux, 1UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	expect_aux_context(&realm);
	smc_op_cancel(realm.handle, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	smc_op_mem_reclaim(realm.handle, realm.addr_list, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm.rd)));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm.rtt)));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(realm.aux[0])));
}

/*
 * TC3: Use the Realm parameters captured before AUX donation.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that later host edits and loss of NS access cannot change the
 *   accepted Realm configuration.
 *
 * Method:
 *   Start Realm creation and donate all AUX pages. Change num_bps, rtt_base
 *   and RPV in the host parameters, mark the parameter page secure in the PAS
 *   model and continue on CPU 1. Inspect the published RD before destroying
 *   it.
 *
 * Expected results:
 *   Continuation returns RMI_SUCCESS despite the inaccessible modified
 *   parameters. The RD retains the original zero RPV byte and root RTT
 *   pointer, and normal destruction releases all owned granules.
 */
TEST(realm_sro_tests, realm_create_uses_parameters_validated_before_donation)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	allocate_realm_aux(&realm, false);
	donate_realm_aux(&realm);
	struct rmi_realm_params *params = (struct rmi_realm_params *)realm.params;

	params->num_bps = 0U;
	params->rtt_base = realm.rd;
	params->rpv[0] = 0xffU;
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.params, 1UL, true));
	host_util_set_cpuid(1U);
	smc_op_continue(realm.handle, 0UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(realm.rd, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));
	struct rd *rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);

	CHECK_EQUAL(0U, rd->rpv[0]);
	POINTERS_EQUAL(tr_find_fine_granule(realm.rtt), rd->s2_ctx[0].g_rtt);
	buffer_unmap(rd);
	granule_unlock(g_rd);
	rmi_test_realm_destroy(&realm);
	check_realm_destroyed(&realm);
}

/*
 * TC4: Reject invalid or inaccessible Realm parameters before donation.
 *
 * Public APIs tested:
 *   smc_realm_create().
 *
 * Aim:
 *   Verify that parameter validation failures do not start an SRO or reserve
 *   the prepared granules.
 *
 * Method:
 *   Attempt creation with num_bps=0, then restore num_bps and mark the
 *   parameter page secure in the PAS model. Retry with NS access restored and
 *   complete normal Realm creation and destruction.
 *
 * Expected results:
 *   Both invalid calls return RMI_ERROR_INPUT and leave the SRO system idle.
 *   The invalid num_bps attempt leaves the RD and root RTT DELEGATED. The
 *   later valid creation and destruction succeed.
 */
TEST(realm_sro_tests, invalid_create_parameters_are_rejected_before_donation)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	struct rmi_realm_params *params = (struct rmi_realm_params *)realm.params;

	params->num_bps = 0U;
	smc_realm_create(realm.rd, realm.params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rd)));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rtt)));

	params->num_bps = 1U;
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.params, 1UL, true));
	smc_realm_create(realm.rd, realm.params, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	rmi_test_realm_create(&realm);
	rmi_test_realm_destroy(&realm);
}

/*
 * TC5: Roll back root RTT reservation when the RD owner is invalid.
 *
 * Public APIs tested:
 *   smc_realm_create().
 *
 * Aim:
 *   Verify that rejecting an invalid owner releases resources reserved
 *   earlier in Realm creation.
 *
 * Method:
 *   Prepare valid parameters and a delegated root RTT, then use the NS
 *   address-list page as the RD owner. After rejection, create and destroy
 *   the Realm using the correct RD.
 *
 * Expected results:
 *   The invalid owner returns RMI_ERROR_INPUT, leaves the SRO system idle and
 *   restores the root RTT to DELEGATED. A subsequent valid creation and
 *   destruction succeed.
 */
TEST(realm_sro_tests, rejected_owner_releases_root_rtts_and_reservations)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	/* The root transitions successfully before this invalid owner is checked. */
	smc_realm_create(realm.addr_list, realm.params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rtt)));
	rmi_test_realm_create(&realm);
	rmi_test_realm_destroy(&realm);
}

/*
 * TC6: Destroy a Realm and reclaim every RD AUX page.
 *
 * Public APIs tested:
 *   smc_realm_terminate(), smc_realm_destroy(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify the destruction protocol and the final states of every owned
 *   granule.
 *
 * Method:
 *   Create a valid Realm through RMI, terminate it and start destruction.
 *   Attempt cancellation before and after reclaiming its AUX pages. Check
 *   each returned address and descriptor state, then continue.
 *
 * Expected results:
 *   Destruction returns RMI_INCOMPLETE with a RECLAIM request and leaves the
 *   RD PARTIAL_SRO. Reclamation returns every AUX page exactly once and
 *   requests NONE. Both cancellations return RMI_ERROR_INPUT. Continuation
 *   succeeds, leaving the RD, root RTT and all AUX pages DELEGATED.
 */
TEST(realm_sro_tests, realm_destroy_reclaims_aux_and_finishes)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	init_destroy_realm(&realm, false);
	realm.handle = start_realm_destroy(&realm);
	smc_op_cancel(realm.handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	reclaim_realm_aux(&realm);

	smc_op_cancel(realm.handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	check_realm_destroyed(&realm);
}

/*
 * TC7: Reclaim Realm AUX pages one descriptor at a time.
 *
 * Public APIs tested:
 *   smc_realm_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that Realm destruction preserves progress across multiple reclaim
 *   calls.
 *
 * Method:
 *   Create a Realm with separated AUX pages so descriptors cannot coalesce.
 *   Terminate it, start destruction and reclaim with capacity one until every
 *   AUX page is returned, then continue.
 *
 * Expected results:
 *   Each reclaim returns RMI_INCOMPLETE and one descriptor. The request
 *   remains RECLAIM until the final batch requests NONE. Continuation
 *   succeeds, and the RD, root RTT and all AUX pages are DELEGATED.
 */
TEST(realm_sro_tests, realm_destroy_reclaims_multiple_batches)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};
	return_code_t rc;
	unsigned long handle;

	init_destroy_realm(&realm, true);
	handle = start_realm_destroy(&realm);

	for (unsigned int i = 0U; i < realm.num_aux; i++) {
		smc_op_mem_reclaim(handle, realm.addr_list, 1UL, &res);
		rc = unpack_return_code(res.x[0]);
		CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
		CHECK_EQUAL(1UL, res.x[1]);
		CHECK_EQUAL(((i + 1U) == realm.num_aux) ?
				RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	}

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	check_realm_destroyed(&realm);
}

/*
 * TC8: Publish embedded Realm creation state after CPU migration.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_continue(),
 *   sro_aux_resume().
 *
 * Aim:
 *   Verify that embedded continuation state supports reordered AUX donation
 *   and correct initialization of the published Realm.
 *
 * Method:
 *   Start creation with separated AUX pages and swap the first two donation
 *   addresses. Donate one page from the final slot of a full sparse NS list,
 *   donate the remainder and continue on CPU 1. Inspect the RD and mapped AUX
 *   layout before destroying the Realm.
 *
 * Expected results:
 *   The sparse call consumes one entry, final donation requests NONE and
 *   continuation succeeds. The old handle is rejected, the binding and
 *   transfer count are cleared and the RD records the correct AUX count. The
 *   VDEV map starts at offset zero, both object maps are empty and
 *   destruction releases all owned granules.
 */
TEST(realm_sro_tests, embedded_payload_survives_creation_across_cpus)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	allocate_realm_aux(&realm, true);
	/* Descriptor storage is discontiguous from ordinary AUX pages. */
	uintptr_t first = realm.aux[0];

	realm.aux[0] = realm.aux[1];
	realm.aux[1] = first;

	/* Exercise the last descriptor in the separate descriptor granule. */
	(void)memset((void *)realm.addr_list, 0, GRANULE_SIZE);
	((unsigned long *)realm.addr_list)[ADDR_LIST_MAX_RANGES - 1UL] =
		encode_addr_desc(realm.aux[0], 1UL, RMI_OP_MEM_DELEGATED);
	host_util_set_cpuid(0U);
	smc_op_mem_donate(realm.handle, realm.addr_list, ADDR_LIST_MAX_RANGES, &res);
	CHECK_EQUAL(1UL, res.x[1]);
	expect_aux_context(&realm);
	for (unsigned int i = 1U; i < realm.num_aux; i++) {
		((unsigned long *)realm.addr_list)[i - 1U] =
			encode_addr_desc(realm.aux[i], 1UL, RMI_OP_MEM_DELEGATED);
	}
	smc_op_mem_donate(realm.handle, realm.addr_list, realm.num_aux - 1U, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	host_util_set_cpuid(1U);
	res = {};
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_FALSE(sro_aux_resume(realm.handle));
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(realm.rd, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));
	struct rd *rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);
	struct rd_aux *rd_aux = (struct rd_aux *)buffer_rd_aux_granules_map(
		rd->aux_granules, rd->num_rd_aux);

	CHECK_EQUAL(0UL, rd->sro.binding.handle_plus_one);
	CHECK_EQUAL(realm.num_aux, rd->num_rd_aux);
	CHECK_EQUAL(0UL, rd->sro.total_transferred);
	CHECK_EQUAL(0UL,
		    offsetof(struct rd_aux, vdev_map_hnd));

	CHECK_EQUAL(0U, sarray_num_elems(&rd_aux->vdev_map_hnd));
	CHECK_EQUAL(0U, sarray_num_elems(&rd_aux->mpidr_rec_map.rec_map_hnd));
	buffer_rd_aux_granules_unmap(rd_aux, rd->num_rd_aux);
	buffer_unmap(rd);
	granule_unlock(g_rd);
	rmi_test_realm_destroy(&realm);
	check_realm_destroyed(&realm);
}

/*
 * TC9: Reject malformed donation lists before accepting a valid prefix.
 *
 * Public APIs tested:
 *   smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that descriptor validation and NS copy failures preserve the
 *   pending Realm donation contract.
 *
 * Method:
 *   Start Realm creation and submit a valid first descriptor followed by one
 *   marked UNDELEGATED. Check the first donor, issue a zero-entry donation
 *   and force an NS list-read fault. Restore access, correct the descriptor,
 *   donate all AUX pages and continue.
 *
 * Expected results:
 *   The malformed list returns RMI_ERROR_INPUT and leaves the first donor
 *   DELEGATED. The zero-entry call consumes nothing and preserves the full
 *   AUX request; the NS fault also consumes nothing. Corrected donation and
 *   continuation succeed.
 */
TEST(realm_sro_tests, donation_validates_all_descriptors_before_accepting_memory)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	allocate_realm_aux(&realm, false);
	unsigned long *list = (unsigned long *)realm.addr_list;

	list[1] = encode_addr_desc(realm.aux[1], 1UL, RMI_OP_MEM_UNDELEGATED);
	smc_op_mem_donate(realm.handle, realm.addr_list, 2UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.aux[0])));
	expect_aux_context(&realm);
	smc_op_mem_donate(realm.handle, realm.addr_list, 0UL, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(MAX_RD_AUX_GRANULES * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));

	/* Retry an NS fault, then complete the same donation. */
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.addr_list, 1UL, true));
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	list[1] = encode_addr_desc(realm.aux[1], 1UL, RMI_OP_MEM_DELEGATED);
	donate_realm_aux(&realm);
	res = {};
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	rmi_test_realm_destroy(&realm);
}

/*
 * TC10: Reject donating the RD that owns the pending operation.
 *
 * Public APIs tested:
 *   smc_op_mem_donate(), smc_op_cancel(), smc_op_continue(),
 *   sro_aux_resume().
 *
 * Aim:
 *   Verify that a pending Realm cannot donate its owner as AUX memory and
 *   remains cancellable and reusable.
 *
 * Method:
 *   Start Realm creation and submit its PARTIAL_SRO RD as a delegated donor.
 *   Cancel and finish the operation, then create and destroy another Realm
 *   using the same RD.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT with zero entries consumed. Cancellation
 *   requests NONE and terminal continuation succeeds, returning the RD to
 *   DELEGATED and invalidating the handle. Reusing the RD succeeds.
 */
TEST(realm_sro_tests, donation_rejects_its_own_rd_and_allows_cancel)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	rmi_test_realm_prepare(&realm);
	start_realm_create(&realm);
	*(unsigned long *)realm.addr_list = encode_addr_desc(realm.rd, 1UL,
							   RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	expect_aux_context(&realm);
	smc_op_cancel(realm.handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_FALSE(sro_aux_resume(realm.handle));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rd)));
	/* Reusing the RD must start with a fresh embedded binding. */
	rmi_test_realm_create(&realm);
	rmi_test_realm_destroy(&realm);
}

/*
 * TC11: Retain reclaim descriptors after host reuse of an AUX page.
 *
 * Public APIs tested:
 *   smc_realm_destroy(), smc_op_mem_reclaim(), smc_op_continue(),
 *   smc_realm_create(), sro_aux_resume().
 *
 * Aim:
 *   Verify that the RD retains pending reclaim output until delivery,
 *   independently of returned AUX contents and CPU attachment.
 *
 * Method:
 *   Create a Realm with separated AUX pages and start destruction. Force a
 *   reclaim output-copy fault, overwrite the first returned AUX page and
 *   attempt RD reuse and premature continuation. Retry reclamation on CPU 1,
 *   finish destruction and reuse the RD and root RTT.
 *
 * Expected results:
 *   The copy fault returns RMI_ERROR_INPUT with zero descriptors written,
 *   although the first AUX page is already DELEGATED. RD reuse and premature
 *   continuation fail. Retry returns the full descriptor count and original
 *   first address, then requests NONE. Terminal cleanup succeeds, invalidates
 *   the handle and permits reuse.
 */
TEST(realm_sro_tests, final_aux_reclaim_retry_survives_host_page_reuse)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};

	init_destroy_realm(&realm, true);
	realm.handle = start_realm_destroy(&realm);
	expect_aux_context(&realm);

	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.addr_list, 1UL, true));
	smc_op_mem_reclaim(realm.handle, realm.addr_list, realm.num_aux, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.aux[0])));
	(void)memset((void *)realm.aux[0], 0xa5, GRANULE_SIZE);
	expect_aux_context(&realm);

	/* The RD stays PARTIAL until the saved descriptor is delivered. */
	smc_realm_create(realm.rd, realm.params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	host_util_set_cpuid(1U);
	smc_op_mem_reclaim(realm.handle, realm.addr_list, realm.num_aux, &res);
	CHECK_EQUAL(realm.num_aux, res.x[1]);
	CHECK_EQUAL(realm.aux[0],
		    RMI_ADDR_RDESC_4K_GET_ADDR(*(unsigned long *)realm.addr_list));
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	expect_aux_context(&realm);
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	check_realm_destroyed(&realm);
	CHECK_FALSE(sro_aux_resume(realm.handle));
	/* The RD and root RTT can be reused after terminal cleanup. */
	rmi_test_realm_create(&realm, true);
	rmi_test_realm_destroy(&realm);
}

/*
 * TC12: Keep concurrent Realm operations bound to distinct RDs.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that two pending Realm creations have independent handles and
 *   continuation state.
 *
 * Method:
 *   Start two Realm creations and prepare separated AUX lists for both.
 *   Complete them on different CPUs, attempting duplicate creation on each
 *   pending RD before donating its pages and continuing. Destroy each
 *   published Realm.
 *
 * Expected results:
 *   The pending handles differ. Duplicate creation returns RMI_ERROR_INPUT
 *   without invalidating the original operation. Each creation completes
 *   successfully, and destruction returns its RD, root RTT and AUX pages to
 *   DELEGATED.
 */
TEST(realm_sro_tests, independent_rds_keep_distinct_object_bound_sros)
{
	struct rmi_test_realm realms[2];
	struct smc_result res = {};

	for (unsigned int i = 0U; i < ARRAY_SIZE(realms); i++) {
		rmi_test_realm_prepare(&realms[i]);
		start_realm_create(&realms[i]);
		allocate_realm_aux(&realms[i], true);
	}
	CHECK_TRUE(realms[0].handle != realms[1].handle);
	for (unsigned int i = 0U; i < ARRAY_SIZE(realms); i++) {
		host_util_set_cpuid(1U - i);
		smc_realm_create(realms[i].rd, realms[i].params, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		expect_aux_context(&realms[i]);
		donate_realm_aux(&realms[i]);
		res = {};
		smc_op_continue(realms[i].handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		rmi_test_realm_destroy(&realms[i]);
		check_realm_destroyed(&realms[i]);
	}
}

/*
 * TC13: Leave the RD unbound after rejected destruction attempts.
 *
 * Public APIs tested:
 *   smc_realm_destroy(), smc_realm_terminate(), smc_rec_destroy().
 *
 * Aim:
 *   Verify that destruction precondition failures do not reserve an SRO
 *   binding or prevent later cleanup.
 *
 * Method:
 *   Attempt to destroy a newly created Realm before termination. Create a
 *   REC, terminate the Realm and retry destruction while the REC still owns a
 *   reference. Inspect the RD binding, destroy and reclaim the REC, then
 *   destroy the Realm.
 *
 * Expected results:
 *   Both rejected attempts return RMI_ERROR_REALM and leave the SRO system
 *   idle. The RD binding remains clear. After REC cleanup, Realm destruction
 *   succeeds and releases the RD, root RTT and AUX pages.
 */
TEST(realm_sro_tests, rejected_destroy_leaves_rd_unbound_and_reusable)
{
	struct rmi_test_realm realm;
	struct rmi_test_rec rec;
	struct smc_result res = {};

	init_destroy_realm(&realm, false);
	smc_realm_destroy(realm.rd, &res);
	CHECK_EQUAL(RMI_ERROR_REALM, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	rmi_test_rec_create(&realm, &rec);
	smc_realm_terminate(realm.rd, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_realm_destroy(realm.rd, &res);
	CHECK_EQUAL(RMI_ERROR_REALM, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(realm.rd, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));
	struct rd *rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);

	CHECK_EQUAL(0UL, rd->sro.binding.handle_plus_one);
	buffer_unmap(rd);
	granule_unlock(g_rd);
	smc_rec_destroy(rec.rec, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	rmi_test_reclaim(res.x[1], realm.addr_list, rec.num_aux);
	rmi_test_realm_destroy(&realm);
	check_realm_destroyed(&realm);
}

/*
 * TC14: Cancel Realm creation at several donation stages and reuse its VMID.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify cancellation before donation and after partial donation, including
 *   delayed owner release and VMID reuse.
 *
 * Method:
 *   For 0, 1, 2 and 4 donated AUX pages, start Realm creation and save its
 *   VMID. Cancel, reclaim accepted pages when present and finish on CPU 1.
 *   Start another creation on the same RD, check its VMID and cancel it
 *   without donation.
 *
 * Expected results:
 *   Cancellation returns RMI_INCOMPLETE, disables further cancellation and
 *   requests RECLAIM only when pages were accepted. The RD remains
 *   PARTIAL_SRO until terminal continuation succeeds. Cleanup delegates owned
 *   granules and invalidates the handle; the next creation obtains the same
 *   VMID and can also be cancelled successfully.
 */
TEST(realm_sro_tests, cancel_creation_before_and_during_aux_donation)
{
	const unsigned int donations[] = { 0U, 1U, 2U, 4U };

	for (unsigned int count : donations) {
		struct rmi_test_realm realm;
		struct smc_result res = {};

		rmi_test_realm_prepare(&realm);
		start_realm_create(&realm);
		CHECK_TRUE(sro_aux_resume(realm.handle));
		unsigned int vmid = ((struct rd *)my_sro_aux_object())->s2_ctx[0].vmid;

		(void)sro_aux_yield();
		allocate_realm_aux(&realm, true);
		for (unsigned int i = 0U; i < count; i++) {
			*(unsigned long *)realm.addr_list = encode_addr_desc(realm.aux[i],
								1UL, RMI_OP_MEM_DELEGATED);
			smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
			CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		}
		smc_op_cancel(realm.handle, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(count == 0U ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		realm.num_aux = count;
		if (count != 0U) {
			reclaim_realm_aux(&realm);
		}
		CHECK_EQUAL(GRANULE_STATE_PARTIAL_SRO,
			    granule_unlocked_state(tr_find_fine_granule(realm.rd)));
		host_util_set_cpuid(1U);
		smc_op_continue(realm.handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		check_realm_destroyed(&realm);
		CHECK_FALSE(sro_aux_resume(realm.handle));
		host_util_set_cpuid(0U);
		/* The same RD and its released VMID can immediately be reused. */
		start_realm_create(&realm);
		CHECK_TRUE(sro_aux_resume(realm.handle));
		CHECK_EQUAL(vmid, ((struct rd *)my_sro_aux_object())->s2_ctx[0].vmid);
		(void)sro_aux_yield();
		smc_op_cancel(realm.handle, &res);
		smc_op_continue(realm.handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	}
}

/*
 * TC15: Roll back Realm creation after a tracking error during AUX donation.
 *
 * Public APIs tested:
 *   smc_realm_create(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that rollback preserves the original tracking error through
 *   reclaim and releases the resources reserved for Realm creation.
 *
 * Method:
 *   Start creation with LFA disallowed and a shared MECID. Record the VMID,
 *   donate one AUX page, then offer a page from an untracked region. Restore
 *   fine tracking, reclaim the accepted page and continue the operation.
 *
 * Expected results:
 *   The second donation consumes zero entries and requests RECLAIM. Reclaim
 *   returns the first page. Continuation reports RMI_ERROR_TRACKING at level
 *   zero with the second page's address. The RD, root RTT and AUX page are
 *   DELEGATED, the handle is invalid and the VMID allocation bit is clear.
 *   The shared MECID membership and LFA denial counts return to their
 *   values before creation.
 */
TEST(realm_sro_tests, tracking_error_after_partial_donation_releases_reservations)
{
	struct rmi_test_realm realm;
	struct smc_result res = {};
	const struct glob_data *glob = (const struct glob_data *)pcpu_get_glob_data_pa();
	const unsigned long denials = glob->lfa_disallow_realm_num;
	const unsigned long shared_members = glob->mec_state.shared_mec_members;

	rmi_test_realm_prepare(&realm);
	struct rmi_realm_params *params = (struct rmi_realm_params *)realm.params;

	params->flags0 = INPLACE(RMI_REALM_FLAGS0_LFA_POLICY, RMI_LFA_POLICY_DISALLOW) |
			 INPLACE(RMI_REALM_FLAGS0_MEC_POLICY, RMI_MEC_POLICY_SHARED);
	start_realm_create(&realm);
	CHECK_EQUAL(denials + 1UL, glob->lfa_disallow_realm_num);
	CHECK_EQUAL(shared_members + 1UL, glob->mec_state.shared_mec_members);
	CHECK_TRUE(sro_aux_resume(realm.handle));
	unsigned int vmid = ((struct rd *)my_sro_aux_object())->s2_ctx[0].vmid;
	unsigned long vmid_mask = 1UL << (vmid % BITS_PER_UL);

	(void)sro_aux_yield();
	CHECK_TRUE((glob->vmid_bitmap[vmid / BITS_PER_UL] & vmid_mask) != 0UL);

	/* Offer one valid donor, then a page in a separate untracked region. */
	realm.num_aux = 1U;
	allocate_realm_aux(&realm, false);
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(1UL, res.x[1]);

	unsigned int pages = (unsigned int)(tracking_region_get_size() / GRANULE_SIZE);
	uintptr_t bad = test_helpers_allocate_granules_aligned(pages);

	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(bad,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_NONE));
	*(unsigned long *)realm.addr_list = encode_addr_desc(bad, 1UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(realm.handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(bad,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_FINE));
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[1]);
	reclaim_realm_aux(&realm);
	smc_op_continue(realm.handle, 0UL, &res);
	CHECK_EQUAL(pack_return_code_level_addr(RMI_ERROR_TRACKING, 0U, bad), res.x[0]);
	check_realm_destroyed(&realm);
	CHECK_FALSE(sro_aux_resume(realm.handle));
	CHECK_EQUAL(0UL, glob->vmid_bitmap[vmid / BITS_PER_UL] & vmid_mask);
	CHECK_EQUAL(shared_members, glob->mec_state.shared_mec_members);
	CHECK_EQUAL(denials, glob->lfa_disallow_realm_num);
}
