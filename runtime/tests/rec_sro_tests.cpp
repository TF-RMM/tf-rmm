/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <arch_helpers.h>
#include <buffer.h>
#include <debug.h>
#include <glob_data.h>
#include <granule.h>
#include <host_utils.h>
#include <realm.h>
#include <rec.h>
}

#include <rmi_test_helpers.h>

extern "C" {
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <status.h>
#include <stdlib.h>
#include <string.h>
#include <test_helpers.h>
#include <tracking_region.h>
#include <utils_def.h>
}

/*
 * Helper to encode an RmiAddrRangeDesc4KB entry.
 */
static unsigned long encode_addr_desc(uintptr_t base, unsigned long count,
				      unsigned long state)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR, base >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}



/*
 * Delegate a contiguous range of granules.
 * Returns true on success.
 */
static bool delegate_range(uintptr_t start, uintptr_t end)
{
	struct smc_result res = {};

	uintptr_t cur = start;

	while (cur < end) {
		smc_granule_range_delegate(cur, end, &res);
		if (res.x[0] != RMI_SUCCESS) {
			return false;
		}
		cur = res.x[1];
		if (cur == 0UL) {
			break;
		}
	}
	return true;
}

#define INITIAL_AUX_BATCH 1U

struct test_realm {
	uintptr_t rd;
	uintptr_t rec;
	uintptr_t rec_params;
	uintptr_t addr_list;  /* NS granule for address descriptor list */
	uintptr_t initial_aux[INITIAL_AUX_BATCH];
};

/* Create a NEW Realm through RMI and prepare host inputs for REC_CREATE. */
static bool create_test_context(struct test_realm *r)
{
	struct rmi_test_realm realm;

	rmi_test_realm_prepare(&realm);
	rmi_test_realm_create(&realm);
	r->rd = realm.rd;
	r->addr_list = realm.addr_list;
	r->rec = test_helpers_allocate_granules(1);
	r->rec_params = test_helpers_allocate_granules(1);
	(void)memset((void *)r->rec_params, 0, sizeof(struct rmi_rec_params));

	/* smc_rec_create requires the rec granule to be DELEGATED */
	return delegate_range(r->rec, r->rec + GRANULE_SIZE);
}

/* Read the RIM established by Realm creation before testing REC updates. */
static void read_realm_rim(uintptr_t rd_pa, unsigned char *rim)
{
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(rd_pa, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));
	struct rd *rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);

	(void)memcpy(rim, rd->measurement[RIM_MEASUREMENT_SLOT],
		     measurement_get_size(HASH_SHA_256));
	buffer_unmap(rd);
	granule_unlock(g_rd);
}

/*
 * Initiate RMI_REC_CREATE which returns INCOMPLETE requesting aux donation.
 * Donate one ordinary AUX page and return the handle and remaining request.
 */
static bool initiate_rec_create(struct test_realm *r,
				unsigned long *handle,
				unsigned long *donate_req)
{
	struct smc_result res = {};

	smc_rec_create(r->rd, r->rec, r->rec_params, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	if (rc.status != RMI_INCOMPLETE) {
		return false;
	}

	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	if (mem_req != RMI_OP_MEM_REQ_DONATE) {
		return false;
	}

	*handle = res.x[1];
	/* Accept one ordinary AUX page before the test supplies the remainder. */
	uintptr_t base = test_helpers_allocate_granules(INITIAL_AUX_BATCH);

	CHECK_EQUAL(MAX_REC_AUX_GRANULES * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	for (unsigned int i = 0U; i < INITIAL_AUX_BATCH; i++) {
		r->initial_aux[i] = base + i * GRANULE_SIZE;
		CHECK_TRUE(delegate_range(r->initial_aux[i],
					  r->initial_aux[i] + GRANULE_SIZE));
		((unsigned long *)r->addr_list)[i] = encode_addr_desc(r->initial_aux[i],
								  1UL, RMI_OP_MEM_DELEGATED);
	}
	smc_op_mem_donate(*handle, r->addr_list, INITIAL_AUX_BATCH, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(INITIAL_AUX_BATCH, res.x[1]);
	*donate_req = res.x[2];
	return true;
}

/* Create a valid Realm and REC; retain AUX addresses for reclaim checks. */
static uintptr_t create_rec_for_destroy(struct rmi_test_realm *realm,
				       struct rmi_test_rec *rec, bool separated = false)
{
	rmi_test_realm_prepare(realm);
	rmi_test_realm_create(realm);
	rmi_test_rec_create(realm, rec, separated);
	return rec->rec;
}

static bool mapped_slots[NR_CPU_SLOTS];

static void *track_rec_buffer_map(unsigned int slot, unsigned long addr)
{
	CHECK_FALSE(mapped_slots[slot]);
	mapped_slots[slot] = true;
	return host_util_slot_map(slot, addr);
}

static void track_rec_buffer_unmap(void *buf)
{
	unsigned int slot = host_util_buf_to_slot(buf);

	CHECK_TRUE(mapped_slots[slot]);
	mapped_slots[slot] = false;
	host_util_slot_unmap(buf);
}

static int refcount_at_unlock;

static void record_rec_refcount_on_unmap(void *buf)
{
	if ((host_util_buf_to_slot(buf) == SLOT_REC) && (refcount_at_unlock < 0)) {
		const struct rec *rec = (const struct rec *)buf;

		refcount_at_unlock = granule_refcount_read(rec->g_rec);
	}
	track_rec_buffer_unmap(buf);
}

/* ================================================================
 * Test Group
 * ================================================================
 */
TEST_GROUP(rec_sro_tests) {
	struct rmi_test_realm destroy_realm;
	struct rmi_test_rec destroy_rec;

	/* Boot the test platform and start with no owned Realm or REC. */
	TEST_SETUP()
	{
		destroy_realm = {};
		destroy_rec = {};
		test_helpers_init();
		test_helpers_rmm_start(true);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		union test_harness_cbs cb;

		cb.buffer_map = track_rec_buffer_map;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_MAP));
		cb.buffer_unmap = track_rec_buffer_unmap;
		CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));
	}

	/* Release the real objects used by destroy tests through their RMI ABIs. */
	TEST_TEARDOWN()
	{
		if (destroy_rec.num_aux != 0U) {
			struct granule *g_rec = tr_find_fine_granule(destroy_rec.rec);

			if (granule_unlocked_state(g_rec) == GRANULE_STATE_REC) {
				struct smc_result res = {};

				smc_rec_destroy(destroy_rec.rec, &res);
				CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
				rmi_test_reclaim(res.x[1], destroy_realm.addr_list,
						 destroy_rec.num_aux);
			}
		}
		if (destroy_realm.num_aux != 0U) {
			rmi_test_realm_destroy(&destroy_realm);
		}
		for (unsigned int i = 0U; i < NR_CPU_SLOTS; i++) {
			CHECK_FALSE(mapped_slots[i]);
		}
		host_util_set_cpuid(0U);
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_MAP));
		CHECK_EQUAL(0, test_helpers_unregister_cb(CB_BUFFER_UNMAP));
	}
};

/*
 * TC1: Complete the REC AUX donation phase.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that donating the requested AUX pages makes REC creation ready for
 *   continuation.
 *
 * Method:
 *   Create a Realm through RMI, start REC creation and donate one AUX page.
 *   Donate the remaining requested pages using one descriptor per page.
 *
 * Expected results:
 *   Every descriptor is consumed. Donation returns RMI_INCOMPLETE with
 *   RMI_OP_MEM_REQ_NONE.
 */
TEST(rec_sro_tests, rec_create_sro_happy_path)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	/* Verify L3 page size and read the count RMM actually requests */
	CHECK_EQUAL(RMI_PAGE_L3,
		    (unsigned long)EXTRACT(RMI_OP_DONATE_BLK_SIZE, donate_req));
	unsigned long requested_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	CHECK_TRUE(requested_count > 0UL);

	/* Allocate and delegate the number of aux granules RMM asked for */
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)requested_count);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + requested_count * GRANULE_SIZE));

	/* Donate all aux granules in one batch */
	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < requested_count; i++) {
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			1UL, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, requested_count, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	/* All consumed */
	CHECK_EQUAL(requested_count, res.x[1]);

	/* Should now request OP_CONTINUE (MEM_REQ_NONE) */
	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, mem_req);
}

/*
 * TC2: Skip excess zero-count donation descriptors.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that extra descriptors with CNT=0 do not consume pages or reduce
 *   the outstanding donation request.
 *
 * Method:
 *   Start REC creation in a real Realm and donate one AUX page. Submit more
 *   descriptors than the remaining requested count, with CNT=0 in every
 *   descriptor.
 *
 * Expected results:
 *   Donation returns RMI_INCOMPLETE with zero descriptors consumed and the
 *   unchanged DONATE request.
 */
TEST(rec_sro_tests, rec_create_sro_zero_count_oob)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	unsigned long requested_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	/* Prepare more zero-count descriptors than RMM requested */
	unsigned long oob_count = requested_count + 3UL;
	uintptr_t extra_base = test_helpers_allocate_granules((unsigned int)oob_count);
	CHECK_TRUE(delegate_range(extra_base,
				  extra_base + oob_count * GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < oob_count; i++) {
		/* CNT=0: addr_list_validate skips these entries */
		addr_list[i] = encode_addr_desc(
			extra_base + (i * GRANULE_SIZE),
			0UL, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, oob_count, &res);

	/*
	 * All entries are zero-count so no granules are donated.
	 * RMM returns INCOMPLETE requesting more memory (full count
	 * still pending), and consumed count is 0.
	 */
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);
	CHECK_EQUAL(0UL, res.x[1]); /* nothing consumed */
	unsigned long pending = EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]);
	CHECK_EQUAL(requested_count, pending);
}

/*
 * TC3: Accept valid entries alongside a zero-count descriptor.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that only nonzero descriptor counts contribute to the AUX
 *   donation.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Submit the remaining
 *   requested number of descriptors, using CNT=1 except for a final CNT=0
 *   entry.
 *
 * Expected results:
 *   All nonzero entries are consumed. The operation returns RMI_INCOMPLETE
 *   and requests one more AUX page.
 */
TEST(rec_sro_tests, rec_create_sro_mixed_zero_and_valid_count)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	/* Build a list: some valid, one zero-count */
	unsigned long list_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	CHECK_TRUE(list_count >= 2UL);
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)list_count);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + list_count * GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < list_count; i++) {
		/* Make the last entry have CNT=0 */
		unsigned long cnt = (i == list_count - 1) ? 0UL : 1UL;
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			cnt, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, list_count, &res);

	/*
	 * (list_count - 1) granules donated; the zero-count last entry is
	 * skipped. One granule still needed -> INCOMPLETE + DONATE.
	 */
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);
	CHECK_EQUAL(list_count - 1UL, res.x[1]); /* consumed */
	unsigned long pending = EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]);
	CHECK_EQUAL(1UL, pending);
}

/*
 * TC4: Reject donations larger than the requested transfer.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that descriptor counts cannot exceed the outstanding AUX transfer
 *   size.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Submit as many descriptors as
 *   the remaining requested page count, with CNT=2 in every descriptor.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT.
 */
TEST(rec_sro_tests, rec_create_sro_transfer_exceeds_request)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	unsigned long list_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)list_count);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + list_count * GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < list_count; i++) {
		/* CNT=2 makes each entry contribute 2 * GRANULE_SIZE */
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			2UL, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, list_count, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_INPUT, rc.status);
}

/*
 * TC5: Reject an undelegated first donor without losing the operation.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that an invalid first donor preserves the donation contract and
 *   allows cancellation.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Submit NS pages described as
 *   delegated, inspect the expected operation, then cancel and reclaim the
 *   accepted AUX page.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT with zero entries consumed. The
 *   operation still expects DONATE, and cancellation completes successfully.
 */
TEST(rec_sro_tests, rec_create_sro_first_granule_not_delegated)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	unsigned long requested_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	/* Reserve granules but do NOT delegate them */
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)requested_count);

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < requested_count; i++) {
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			1UL, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, requested_count, &res);

	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_EQUAL(SMC_RMI_OP_MEM_DONATE, my_sro_protocol()->expected_fid);
	CHECK_EQUAL(handle, sro_aux_yield());
	smc_op_cancel(handle, &res);
	for (unsigned int i = 0U; i < INITIAL_AUX_BATCH; i++) {
		smc_op_mem_reclaim(handle, realm.addr_list, 1UL, &res);
		CHECK_EQUAL(1UL, res.x[1]);
	}
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC6: Retain an accepted prefix when a later donor is invalid.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that partial donation progress survives a later invalid donor and
 *   remains reclaimable.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Submit a delegated page
 *   followed by an NS page, retry with an invalid first donor, then cancel
 *   and reclaim the accepted pages.
 *
 * Expected results:
 *   The first batch accepts one entry and requests the remainder. The retry
 *   returns RMI_ERROR_INPUT with zero entries consumed; cancellation and
 *   reclamation complete successfully.
 */
TEST(rec_sro_tests, rec_create_sro_middle_granule_not_delegated)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	unsigned long requested_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	/* Need at least 2 entries to have a non-first bad entry */
	CHECK_TRUE(requested_count >= 2UL);

	/*
	 * Allocate requested_count granules. Delegate entry 0 but leave
	 * entry 1 (the "middle" entry) in NS state. Entries 2+ are also
	 * delegated so that they can be used in follow-up donations if
	 * requested_count > 2.
	 */
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)requested_count);
	CHECK_TRUE(delegate_range(aux_base, aux_base + GRANULE_SIZE));
	/* skip index 1 (leave NS) */
	if (requested_count > 2UL) {
		CHECK_TRUE(delegate_range(aux_base + 2UL * GRANULE_SIZE,
					  aux_base + requested_count * GRANULE_SIZE));
	}

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	for (unsigned long i = 0; i < requested_count; i++) {
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			1UL, RMI_OP_MEM_DELEGATED);
	}

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, requested_count, &res);

	/*
	 * Entry 0 is donated; the loop stops at entry 1 (NS). RMM records the
	 * accepted prefix and requests the remaining AUX pages via DONATE.
	 */
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(1UL, res.x[1]); /* only entry 0 was consumed */
	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);

	unsigned long remaining = EXTRACT(RMI_OP_DONATE_BLK_COUNT, res.x[2]);
	CHECK_EQUAL(requested_count - 1UL, remaining);

	/* A first-donor input error in the next call preserves the accepted prefix. */
	uintptr_t bad_granule = test_helpers_allocate_granules(1);
	/* Do NOT delegate bad_granule - it stays in NS state */
	addr_list[0] = encode_addr_desc(bad_granule, 1UL, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(handle, realm.addr_list, 1, &res);

	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	smc_op_cancel(handle, &res);
	for (unsigned int i = 0U; i < INITIAL_AUX_BATCH + 1U; i++) {
		smc_op_mem_reclaim(handle, realm.addr_list, 1UL, &res);
		CHECK_EQUAL(1UL, res.x[1]);
	}
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC7: Reject an invalid donation handle.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that donation requires a valid operation handle.
 *
 * Method:
 *   Start REC creation in a real Realm. Prepare a delegated donor and call
 *   smc_op_mem_donate() with handle 0xDEADBEEF.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT.
 */
TEST(rec_sro_tests, rec_create_sro_invalid_handle)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	/* Use a bogus handle */
	unsigned long bad_handle = 0xDEADBEEFUL;
	unsigned long *addr_list = (unsigned long *)realm.addr_list;

	uintptr_t aux_base = test_helpers_allocate_granules(1);
	CHECK_TRUE(delegate_range(aux_base, aux_base + GRANULE_SIZE));
	addr_list[0] = encode_addr_desc(aux_base, 1UL, RMI_OP_MEM_DELEGATED);

	struct smc_result res = {};

	smc_op_mem_donate(bad_handle, realm.addr_list, 1, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_INPUT, rc.status);
}

/*
 * TC8: Reject continuation while creation still needs donation.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that REC creation enforces its expected donation phase.
 *
 * Method:
 *   Start REC creation, donate one AUX page and call smc_op_continue() while
 *   further AUX pages are still requested.
 *
 * Expected results:
 *   Continuation returns RMI_ERROR_INPUT and clears the handle result
 *   register.
 */
TEST(rec_sro_tests, rec_create_sro_wrong_fid_sequence)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	/*
	 * After REC_CREATE, the expected FID is OP_MEM_DONATE.
	 * Send OP_CONTINUE instead.
	 */
	struct smc_result res = {};

	smc_op_continue(handle, 0UL, &res);

	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
}

/*
 * TC9: Donate REC AUX pages one at a time.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that each accepted page reduces the outstanding donation request
 *   by one.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Supply each remaining
 *   requested page in a separate donation call and inspect every response.
 *
 * Expected results:
 *   Each call consumes one entry and returns RMI_INCOMPLETE. DONATE reports
 *   the remaining count until the final page changes the memory request to
 *   NONE.
 */
TEST(rec_sro_tests, rec_create_sro_incremental_donation)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	unsigned long requested_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)requested_count);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + requested_count * GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)realm.addr_list;
	struct smc_result res = {};

	unsigned long donated_so_far = 0;

	for (unsigned long batch = 0; batch < requested_count; batch++) {
		addr_list[0] = encode_addr_desc(
			aux_base + (batch * GRANULE_SIZE),
			1UL, RMI_OP_MEM_DELEGATED);

		smc_op_mem_donate(handle, realm.addr_list, 1, &res);

		return_code_t rc = unpack_return_code(res.x[0]);
		CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

		/* Should have consumed 1 entry */
		CHECK_EQUAL(1UL, res.x[1]);

		donated_so_far++;
		donate_req = res.x[2];

		unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);

		if (donated_so_far < requested_count) {
			/* Still need more - should request DONATE */
			CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);

			/* Remaining count should match */
			unsigned long remaining = EXTRACT(RMI_OP_DONATE_BLK_COUNT,
							  donate_req);
			CHECK_EQUAL(requested_count - donated_so_far,
				    remaining);
		} else {
			/* All donated - should request NONE (continue) */
			CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, mem_req);
		}
	}
}

/*
 * TC10: Reject an unaligned donation list.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify alignment validation for the donation descriptor list.
 *
 * Method:
 *   Start REC creation and donate one AUX page. Call smc_op_mem_donate() with
 *   the NS list address offset by three bytes.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT.
 */
TEST(rec_sro_tests, rec_create_sro_unaligned_list_addr)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	/* Use an unaligned address for the list */
	uintptr_t unaligned_addr = realm.addr_list + 3;

	struct smc_result res = {};

	smc_op_mem_donate(handle, unaligned_addr, 1, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_INPUT, rc.status);
}

/*
 * TC11: Preserve the donation request for an empty list.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate().
 *
 * Aim:
 *   Verify that a zero-entry donation makes no progress and preserves the
 *   transfer request.
 *
 * Method:
 *   Start REC creation, donate one AUX page and call smc_op_mem_donate() with
 *   list_count=0.
 *
 * Expected results:
 *   Donation returns RMI_INCOMPLETE with zero entries consumed,
 *   RMI_OP_MEM_REQ_DONATE and the unchanged transfer descriptor.
 */
TEST(rec_sro_tests, rec_create_sro_zero_list_count)
{
	struct test_realm realm;

	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0, donate_req = 0;
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));

	struct smc_result res = {};

	smc_op_mem_donate(handle, realm.addr_list, 0, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(donate_req, res.x[2]);
}

/* ================================================================
 * Helper: trigger reclaim by donating a PA without active tracking
 * after successfully donating 'good_count' delegated granules.
 *
 * On return the SRO context is in the reclaim phase. The handle
 * remains valid for subsequent smc_op_mem_reclaim() calls.
 *
 * Returns the number of granules that were actually accepted (and
 * thus need to be reclaimed).
 * ================================================================
 */
static unsigned long trigger_reclaim(struct test_realm *r,
				     unsigned long *handle,
				     unsigned long *error)
{
	unsigned long donate_req = 0;
	struct smc_result res = {};

	return_code_t rc;
	unsigned long mem_req;

	CHECK_TRUE(initiate_rec_create(r, handle, &donate_req));

	unsigned long requested = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	CHECK_TRUE(requested >= 2UL);

	/*
	 * Donate (requested - 1) valid delegated granules so that
	 * the SRO context has some aux_granules_pa[] entries to reclaim.
	 */
	unsigned long good_count = requested - 1UL;
	uintptr_t aux_base = test_helpers_allocate_granules((unsigned int)good_count);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + good_count * GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)r->addr_list;
	for (unsigned long i = 0; i < good_count; i++) {
		addr_list[i] = encode_addr_desc(
			aux_base + (i * GRANULE_SIZE),
			1UL, RMI_OP_MEM_DELEGATED);
	}

	smc_op_mem_donate(*handle, r->addr_list, good_count, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(good_count, res.x[1]);

	mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);

	/* A first-donor tracking error aborts and reclaims earlier donations. */
	unsigned int region_pages = (unsigned int)(tracking_region_get_size() / GRANULE_SIZE);
	uintptr_t bad = test_helpers_allocate_granules_aligned(region_pages);

	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(bad,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_NONE));
	addr_list[0] = encode_addr_desc(bad, 1UL, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(*handle, r->addr_list, 1, &res);
	CHECK_EQUAL(RMI_SUCCESS, tracking_region_set_tracking(bad,
			RMI_MEM_CATEGORY_CONVENTIONAL, RMI_TRACKING_FINE));
	*error = pack_return_code_level_addr(RMI_ERROR_TRACKING, 0U, bad);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, mem_req);

	return good_count + INITIAL_AUX_BATCH;
}

/*
 * TC12: Reclaim accepted AUX pages after a tracking error.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that a donation tracking error rolls back accepted pages and
 *   preserves the terminal error.
 *
 * Method:
 *   Start REC creation, donate all but one requested AUX page and attempt to
 *   donate a page from an untracked region. Restore tracking, reclaim the
 *   accepted pages in one batch and continue.
 *
 * Expected results:
 *   The failed donation requests RECLAIM. Reclamation reaches
 *   RMI_OP_MEM_REQ_NONE, and continuation returns the original
 *   RMI_ERROR_TRACKING with the failing address.
 */
TEST(rec_sro_tests, rec_create_sro_reclaim_single_batch)
{
	struct test_realm realm;
	CHECK_TRUE(create_test_context(&realm));

	unsigned long handle = 0;
	unsigned long error;
	unsigned long reclaimed = trigger_reclaim(&realm, &handle, &error);
	CHECK_TRUE(reclaimed > 0UL);

	/* Reclaim all entries in one smc_op_mem_reclaim call */
	struct smc_result res = {};

	smc_op_mem_reclaim(handle, realm.addr_list, reclaimed, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	/* res.x[1] is the number of descriptors written */
	CHECK_TRUE(res.x[1] >= 1UL);


	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(error, res.x[0]);
}

/* ================================================================
 * RMI_REC_DESTROY SRO tests
 *
 * smc_rec_destroy() transitions a REC granule back to DELEGATED and
 * reclaims every auxiliary granule via the SRO OP_MEM_RECLAIM
 * protocol before freeing the SRO context with OP_CONTINUE.
 *
 * The shared fixture creates the Realm and REC through their RMI ABIs,
 * including donation and continuation, before exercising reclamation.
 * ================================================================
 */

/*
 * Drive the full reclaim phase for an already-started REC_DESTROY.
 *
 * Calls OP_MEM_RECLAIM with @batch_size entries per call until all
 * @total granule PAs have been returned to the NS output buffer.
 * After each batch, the descriptors written to @ns_buf are decoded
 * and every granule PA is verified against @expected_pa[0..total-1].
 * On success returns the handle ready for the subsequent OP_CONTINUE.
 */
static void drain_reclaim(unsigned long handle,
			  uintptr_t ns_buf,
			  unsigned long total,
			  unsigned long batch_size,
			  const uintptr_t *expected_pa)
{
	unsigned long remaining = total;
	unsigned long verified = 0UL;
	bool seen[MAX_REC_AUX_GRANULES] = {};
	struct smc_result res = {};

	CHECK_TRUE(ALIGNED(ns_buf, GRANULE_SIZE));
	CHECK_TRUE(batch_size > 0UL);
	CHECK_TRUE(total <= MAX_REC_AUX_GRANULES);

	while (remaining > 0UL) {
		smc_op_mem_reclaim(handle, ns_buf, batch_size, &res);

		return_code_t rc = unpack_return_code(res.x[0]);
		CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

		/* Verify the descriptors written to ns_buf */
		unsigned long num_descs = res.x[1];
		unsigned long *descs = (unsigned long *)ns_buf;

		for (unsigned long d = 0UL; d < num_descs; d++) {
			unsigned long desc = descs[d];
			unsigned long base_addr =
				RMI_ADDR_RDESC_4K_GET_ADDR(desc);
			unsigned long cnt =
				EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc);
			unsigned long sz =
				EXTRACT(RMI_ADDR_RDESC_4K_SZ, desc);
			unsigned long blk_size = XLAT_BLOCK_SIZE(
				(int)XLAT_TABLE_LEVEL_MAX - (int)sz);

			for (unsigned long g = 0UL; g < cnt; g++) {
				unsigned long pa = base_addr + g * blk_size;
				bool found = false;

				for (unsigned long e = 0UL; e < total; e++) {
					if ((unsigned long)expected_pa[e] == pa) {
						CHECK_FALSE(seen[e]);
						seen[e] = true;
						found = true;
						break;
					}
				}
				CHECK_TRUE(found);
				verified++;
			}
		}

		remaining = total - verified;
		CHECK_EQUAL((remaining == 0UL) ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_TRUE(num_descs > 0UL);
	}

	CHECK_EQUAL(total, verified);
}

/*
 * TC13: Reject an unaligned REC address.
 *
 * Public APIs tested:
 *   smc_rec_destroy().
 *
 * Aim:
 *   Verify alignment validation before starting REC destruction.
 *
 * Method:
 *   Call smc_rec_destroy() with a newly allocated granule address offset by
 *   one byte.
 *
 * Expected results:
 *   Destruction returns RMI_ERROR_INPUT.
 */
TEST(rec_sro_tests, rec_destroy_invalid_address)
{
	uintptr_t unaligned = test_helpers_allocate_granules(1U) + 1U;
	struct smc_result res = {};

	smc_rec_destroy(unaligned, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC14: Reject destruction of a delegated granule.
 *
 * Public APIs tested:
 *   smc_rec_destroy().
 *
 * Aim:
 *   Verify that REC destruction requires a granule in REC state.
 *
 * Method:
 *   Allocate and delegate a granule, then pass its address to
 *   smc_rec_destroy() without creating a REC.
 *
 * Expected results:
 *   Destruction returns RMI_ERROR_INPUT.
 */
TEST(rec_sro_tests, rec_destroy_granule_not_in_rec_state)
{
	uintptr_t delegated_pa = test_helpers_allocate_granules(1U);
	CHECK_TRUE(delegate_range(delegated_pa, delegated_pa + GRANULE_SIZE));

	struct smc_result res = {};

	smc_rec_destroy(delegated_pa, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC15: Reject destruction of a REC with an active reference.
 *
 * Public APIs tested:
 *   smc_rec_destroy().
 *
 * Aim:
 *   Verify that a busy REC cannot enter the destruction protocol.
 *
 * Method:
 *   Create a Realm and REC through RMI. Hold one REC granule reference to
 *   model a running REC, attempt destruction and release the simulated
 *   reference.
 *
 * Expected results:
 *   Destruction returns RMI_ERROR_REC.
 */
TEST(rec_sro_tests, rec_destroy_busy_rec)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	struct granule *g_rec = tr_find_fine_granule(rec_pa);
	struct smc_result res = {};

	/* Model an active REC by holding one reference to the real object. */
	granule_lock(g_rec, GRANULE_STATE_REC);
	granule_refcount_inc(g_rec, 1U);
	granule_unlock(g_rec);

	smc_rec_destroy(rec_pa, &res);
	CHECK_EQUAL(RMI_ERROR_REC, res.x[0]);

	/* Drop the simulated running reference before fixture teardown. */
	granule_lock(g_rec, GRANULE_STATE_REC);
	atomic_granule_put(g_rec);
	granule_unlock(g_rec);
}

/*
 * TC16: Destroy a REC and reclaim all AUX pages in one batch.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify the complete destruction sequence and the final states of the REC
 *   and its AUX granules.
 *
 * Method:
 *   Create a Realm and REC through RMI. Start destruction, check the REC
 *   state, reclaim all recorded AUX pages with sufficient output capacity and
 *   continue.
 *
 * Expected results:
 *   Destruction returns RMI_INCOMPLETE with a RECLAIM request and leaves the
 *   REC in PARTIAL_SRO. Continuation succeeds after reclamation, and the REC
 *   and all AUX pages are DELEGATED.
 */
TEST(rec_sro_tests, rec_destroy_single_batch_reclaim)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	/* Observe the refcount just before destroy drops its first REC lock. */
	union test_harness_cbs cb;

	refcount_at_unlock = -1;
	cb.buffer_unmap = record_rec_refcount_on_unmap;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));
	smc_rec_destroy(rec_pa, &res);
	cb.buffer_unmap = track_rec_buffer_unmap;
	CHECK_EQUAL(0, test_helpers_register_cb(cb, CB_BUFFER_UNMAP));

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* REC granule is in PARTIAL_SRO state during the SRO flow */
	CHECK_EQUAL(GRANULE_STATE_PARTIAL_SRO,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(rec_pa)));

	unsigned long handle = res.x[1];

	/* The Object-bound handle identifies the REC and its SRO type. */

	/* Return all live-object AUX; the SRO state remains in the REC. */
	drain_reclaim(handle, ns_buf, destroy_rec.num_aux,
		      MAX_REC_AUX_GRANULES, destroy_rec.aux);

	/* Finish */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* REC granule must now be DELEGATED after the full flow */
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    (unsigned long)granule_unlocked_state(tr_find_fine_granule(rec_pa)));

	/* All auxiliary granules must now be DELEGATED */
	for (unsigned int i = 0U; i < destroy_rec.num_aux; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    (unsigned long)granule_unlocked_state(
						tr_find_fine_granule(destroy_rec.aux[i])));
	}
	CHECK_EQUAL(0, refcount_at_unlock);
}

/*
 * TC17: Reclaim REC AUX pages across multiple calls.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that destruction retains progress when the output holds only one
 *   descriptor.
 *
 * Method:
 *   Create a real REC with non-consecutive AUX pages to prevent descriptor
 *   coalescing. Start destruction and reclaim one descriptor per call,
 *   checking every returned page before continuing.
 *
 * Expected results:
 *   Each batch returns one expected page and requests RECLAIM until the final
 *   batch requests NONE. Continuation returns RMI_SUCCESS.
 */
TEST(rec_sro_tests, rec_destroy_multi_batch_reclaim)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec, true);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	unsigned long handle = res.x[1];

	/* Drain one entry at a time */
	drain_reclaim(handle, ns_buf,
		      (unsigned long)destroy_rec.num_aux, 1UL,
		      destroy_rec.aux);

	/* After all reclaimed, OP_CONTINUE finalises the destroy */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC18: Reject an invalid reclaim handle and retain the real operation.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that an invalid handle does not disrupt a pending destruction.
 *
 * Method:
 *   Start destruction of a real REC. Attempt reclamation with handle
 *   0xDEADBEEF, then reclaim using the genuine handle and continue.
 *
 * Expected results:
 *   The invalid handle returns RMI_ERROR_INPUT. All AUX pages remain
 *   reclaimable through the genuine handle, and continuation succeeds.
 */
TEST(rec_sro_tests, rec_destroy_reclaim_invalid_handle)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long real_handle = res.x[1];

	/* Attempt reclaim with a bogus handle */
	smc_op_mem_reclaim(0xDEADBEEFUL, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/* The real context is still usable */
	drain_reclaim(real_handle, ns_buf,
		      (unsigned long)destroy_rec.num_aux,
		      (unsigned long)destroy_rec.num_aux,
		      destroy_rec.aux);
	smc_op_continue(real_handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC19: Retry reclamation after an unaligned output address.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify output alignment validation and recovery of the pending reclaim
 *   operation.
 *
 * Method:
 *   Start destruction of a real REC. Attempt reclamation with an NS buffer
 *   offset by three bytes, then reclaim through the aligned buffer and
 *   continue.
 *
 * Expected results:
 *   The unaligned call returns RMI_ERROR_INPUT. The aligned retry returns all
 *   expected AUX pages, and continuation succeeds.
 */
TEST(rec_sro_tests, rec_destroy_reclaim_unaligned_output)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	/* Misalign by 3 bytes */
	smc_op_mem_reclaim(handle, ns_buf + 3UL,
			   (unsigned long)destroy_rec.num_aux, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/* Retry with the properly aligned buffer */
	drain_reclaim(handle, ns_buf,
		      (unsigned long)destroy_rec.num_aux,
		      (unsigned long)destroy_rec.num_aux,
		      destroy_rec.aux);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC20: Use architectural NS access for the reclaim output.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that the output buffer tracking state does not override
 *   architectural NS accessibility.
 *
 * Method:
 *   Create a real REC and delegate a separate output buffer while leaving it
 *   architecturally NS. Destroy the REC, reclaim through that buffer and
 *   continue.
 *
 * Expected results:
 *   Reclamation returns every expected AUX page through the delegated buffer,
 *   and continuation returns RMI_SUCCESS.
 */
TEST(rec_sro_tests, rec_destroy_reclaim_ignores_output_tracking_state)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);

	/* Give the buffer a non-NS tracking state. */
	uintptr_t bad_buf = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(bad_buf, bad_buf + GRANULE_SIZE));

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	drain_reclaim(handle, bad_buf, destroy_rec.num_aux,
		      destroy_rec.num_aux, destroy_rec.aux);

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC21: Reject continuation before REC AUX reclamation.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that destruction enforces reclamation before terminal
 *   continuation.
 *
 * Method:
 *   Start destruction of a real REC and call smc_op_continue() while RECLAIM
 *   is expected. Then reclaim all AUX pages and retry continuation.
 *
 * Expected results:
 *   Premature continuation returns RMI_ERROR_INPUT. Reclamation remains
 *   available, and the final continuation succeeds.
 */
TEST(rec_sro_tests, rec_destroy_wrong_fid_continue_before_reclaim)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	/*
	 * Issue OP_CONTINUE while OP_MEM_RECLAIM is expected.
	 * Returns RMI_ERROR_INPUT.
	 */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/*
	 * The context is still alive — proceed with the correct
	 * reclaim sequence.
	 */
	drain_reclaim(handle, ns_buf, destroy_rec.num_aux,
		      destroy_rec.num_aux, destroy_rec.aux);
	res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC22: Reject cancellation of REC destruction.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_cancel(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that REC destruction remains non-cancellable and can finish after
 *   a cancellation attempt.
 *
 * Method:
 *   Start destruction of a real REC, attempt cancellation, then reclaim all
 *   expected AUX pages and continue.
 *
 * Expected results:
 *   Cancellation returns RMI_ERROR_INPUT. The original operation remains
 *   usable, and terminal continuation returns RMI_SUCCESS.
 */
TEST(rec_sro_tests, rec_destroy_cancel_not_allowed)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	/* Attempt to cancel — must be refused */
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/* Context still alive; complete the reclaim normally */
	drain_reclaim(handle, ns_buf,
		      (unsigned long)destroy_rec.num_aux,
		      (unsigned long)destroy_rec.num_aux,
		      destroy_rec.aux);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC23: Accept reclaim capacity above the descriptor-list limit.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that an oversized output capacity is bounded by the address-list
 *   limit.
 *
 * Method:
 *   Start destruction of a real REC. Reclaim with capacity
 *   ADDR_LIST_MAX_RANGES + 1, validate the returned AUX addresses and
 *   continue.
 *
 * Expected results:
 *   Reclamation returns the expected AUX pages without rejecting the
 *   oversized capacity. The final memory request is NONE, and continuation
 *   succeeds.
 */
TEST(rec_sro_tests, rec_destroy_reclaim_oversized_batch_clamped)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	drain_reclaim(handle, ns_buf, destroy_rec.num_aux,
		      ADDR_LIST_MAX_RANGES + 1UL, destroy_rec.aux);

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC24: Preserve pending descriptors after copying a prefix.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify retention of remaining reclaim descriptors after a partial output
 *   copy.
 *
 * Method:
 *   Create a real REC with non-consecutive AUX pages. Destroy it, copy one
 *   descriptor through a delegated but architecturally NS buffer, then copy
 *   the remaining descriptors through an ordinary NS buffer and continue.
 *
 * Expected results:
 *   The first call returns one descriptor and requests RECLAIM. The next call
 *   returns all remaining descriptors and requests NONE; continuation
 *   succeeds.
 */
TEST(rec_sro_tests, rec_destroy_reclaim_pending_entries_memmove)
{
	/* Separate the actual requested AUX pages so each needs a descriptor. */
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec, true);

	/* A delegated granule must not prevent architectural NS access. */
	uintptr_t bad_buf = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(bad_buf, bad_buf + GRANULE_SIZE));

	uintptr_t ns_buf = test_helpers_allocate_granules(1U); /* stays in NS state */

	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);

	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	unsigned long handle = res.x[1];

	/*
	 * Copy one entry through a buffer whose tracking granule is delegated.
	 * The remaining address-list descriptors must stay pending.
	 */
	smc_op_mem_reclaim(handle, bad_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(1UL, res.x[1]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/*
	 * Drain the remaining descriptors through the ordinary buffer.
	 */
	smc_op_mem_reclaim(handle, ns_buf, destroy_rec.num_aux - 1U, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(destroy_rec.num_aux - 1U, res.x[1]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Step 6: finish the destroy */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

static void expect_rec_parent(uintptr_t rd_pa, unsigned long refs, unsigned int active)
{
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(rd_pa, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));
	struct rd *rd = (struct rd *)buffer_granule_map(g_rd, SLOT_RD);

	UNSIGNED_LONGS_EQUAL(refs, granule_refcount_read(g_rd));
	UNSIGNED_LONGS_EQUAL(active, rd->num_rec_sros);
	buffer_unmap(rd);
	granule_unlock(g_rd);
}

static void expect_aux_context(unsigned long handle, uintptr_t rec_pa)
{
	CHECK_TRUE(sro_aux_resume(handle));
	CHECK_TRUE(sro_ctx_is_aux());
	struct sro_aux_object *ctx = my_sro_aux_object();

	POINTERS_EQUAL(tr_find_fine_granule(rec_pa), ctx->g_object);
	POINTERS_EQUAL(&ctx->protocol, my_sro_protocol());
	(void)sro_aux_yield();
}

static unsigned long start_pending_create(struct test_realm *realm)
{
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(realm));
	smc_rec_create(realm->rd, realm->rec, realm->rec_params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(MAX_REC_AUX_GRANULES * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	expect_rec_parent(realm->rd, 1UL, 1U);
	return res.x[1];
}

/*
 * TC25: Retry the final reclaim descriptor after AUX pages are reused.
 *
 * Public APIs tested:
 *   smc_rec_destroy(), smc_op_mem_reclaim(), smc_op_continue(),
 *   smc_realm_activate(), smc_realm_destroy().
 *
 * Aim:
 *   Verify that the REC retains its final reclaim descriptor and parent
 *   reference independently of reclaimed AUX contents.
 *
 * Method:
 *   Create a real REC with separated AUX pages and reclaim all but the final
 *   descriptor. Force an NS copy failure for the final descriptor, overwrite
 *   the delegated AUX pages and retry from another CPU. Check premature
 *   continuation, zero-capacity reclaim and parent lifetime before completing
 *   destruction.
 *
 * Expected results:
 *   The failed copy returns RMI_ERROR_INPUT with zero entries written. The
 *   final AUX address survives page reuse and CPU migration. Parent
 *   references remain until successful continuation; activation then succeeds
 *   and the stale handle is rejected.
 */
TEST(rec_sro_tests, destroy_final_page_retry_uses_embedded_record)
{
	uintptr_t rec_pa = create_rec_for_destroy(&destroy_realm, &destroy_rec, true);
	uintptr_t rd_pa = destroy_realm.rd;
	const uintptr_t *aux_pa = destroy_rec.aux;
	unsigned int num_aux = destroy_rec.num_aux;

	CHECK_TRUE(num_aux > 1U);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	uintptr_t bad_buf = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(bad_buf, bad_buf + GRANULE_SIZE));
	struct smc_result res = {};

	smc_rec_destroy(rec_pa, &res);
	unsigned long handle = res.x[1];

	expect_rec_parent(rd_pa, 1UL, 1U);
	smc_realm_activate(rd_pa, &res);
	CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
	smc_realm_destroy(rd_pa, &res);
	CHECK_EQUAL(RMI_ERROR_REALM, res.x[0]);

	smc_op_mem_reclaim(handle, ns_buf, num_aux - 1U, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(num_aux - 1U, res.x[1]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	for (unsigned int i = 0U; i < num_aux - 1U; i++) {
		CHECK_EQUAL(aux_pa[i],
			    RMI_ADDR_RDESC_4K_GET_ADDR(((unsigned long *)ns_buf)[i]));
	}
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_buf, 1UL, true));
	smc_op_mem_reclaim(handle, bad_buf, 512UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	for (unsigned int i = 0U; i < num_aux; i++) {
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(aux_pa[i])));
		/* A host may reuse returned pages before finishing the operation. */
		(void)memset((void *)aux_pa[i], 0xa5, GRANULE_SIZE);
	}
	expect_rec_parent(rd_pa, 1UL, 1U);
	expect_aux_context(handle, rec_pa);
	host_util_set_cpuid(1U);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_mem_reclaim(handle, ns_buf, 0UL, &res);
	CHECK_EQUAL(0UL, res.x[1]);
	smc_op_mem_reclaim(handle, ns_buf, 1UL, &res);
	CHECK_EQUAL(aux_pa[num_aux - 1U],
		    RMI_ADDR_RDESC_4K_GET_ADDR(*(unsigned long *)ns_buf));
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	expect_rec_parent(rd_pa, 1UL, 1U);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(rec_pa)));
	expect_rec_parent(rd_pa, 0UL, 0U);
	smc_realm_activate(rd_pa, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC26: Reject invalid REC inputs before allocating an operation.
 *
 * Public APIs tested:
 *   smc_rec_create().
 *
 * Aim:
 *   Verify that invalid MPIDRs and inaccessible NS parameters do not reserve
 *   parent resources or transition the REC.
 *
 * Method:
 *   Create a real Realm. Attempt REC creation with a reserved MPIDR bit, then
 *   with the parameter page marked secure in the host PAS model.
 *
 * Expected results:
 *   Both calls return RMI_ERROR_INPUT. The parent has no child SROs or
 *   references, the SRO system is idle and the REC granule remains DELEGATED.
 */
TEST(rec_sro_tests, invalid_create_inputs_are_rejected_before_donation)
{
	struct test_realm realm;
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(&realm));
	struct rmi_rec_params *params = (struct rmi_rec_params *)realm.rec_params;

	params->mpidr = 1UL << 4U;
	smc_rec_create(realm.rd, realm.rec, realm.rec_params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
	CHECK_TRUE(sro_ctx_is_idle());
	params->mpidr = 0UL;
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.rec_params, 1UL, true));
	smc_rec_create(realm.rd, realm.rec, realm.rec_params, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
	CHECK_TRUE(sro_ctx_is_idle());
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rec)));
}

/*
 * TC27: Retain the MPIDR reservation until cancellation completes.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_cancel(), smc_op_continue().
 *
 * Aim:
 *   Verify that a pending creation excludes duplicate MPIDRs and that
 *   cancellation leaves the Realm measurement unchanged.
 *
 * Method:
 *   Create a real Realm and save its RIM. Start REC creation without donating
 *   AUX pages, then try a second REC with the same MPIDR before and after
 *   cancellation. Complete cancellation, compare the RIM and retry the second
 *   REC.
 *
 * Expected results:
 *   Duplicate creation returns RMI_ERROR_INPUT until terminal continuation
 *   releases the parent reference and MPIDR reservation. The RIM is
 *   unchanged, and the second REC can then start and cancel successfully.
 */
TEST(rec_sro_tests, pending_create_reserves_mpidr_until_terminal_cancellation)
{
	struct test_realm realm;
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(&realm));
	unsigned char initial_rim[MAX_MEASUREMENT_SIZE] = {};

	read_realm_rim(realm.rd, initial_rim);
	((struct rmi_rec_params *)realm.rec_params)->flags = REC_PARAMS_FLAG_RUNNABLE;
	smc_rec_create(realm.rd, realm.rec, realm.rec_params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];
	uintptr_t other = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(other, other + GRANULE_SIZE));
	smc_rec_create(realm.rd, other, realm.rec_params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_rec_parent(realm.rd, 1UL, 1U);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(other)));

	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	/* Even with no donated pages, the reservation lasts until final CONTINUE. */
	smc_rec_create(realm.rd, other, realm.rec_params, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
	unsigned char final_rim[MAX_MEASUREMENT_SIZE] = {};

	read_realm_rim(realm.rd, final_rim);
	MEMCMP_EQUAL(initial_rim, final_rim, measurement_get_size(HASH_SHA_256));

	smc_rec_create(realm.rd, other, realm.rec_params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	smc_op_cancel(handle, &res);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
}

/*
 * TC28: Block activation until every pending REC operation finishes.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue(), smc_realm_activate().
 *
 * Aim:
 *   Verify that each pending creation independently retains a parent
 *   reference and blocks Realm activation.
 *
 * Method:
 *   Start two REC creations with distinct MPIDRs in a real Realm. Attempt
 *   activation while each operation remains pending, submit an invalid NS
 *   donor and cancel each operation through terminal continuation.
 *
 * Expected results:
 *   Activation returns RMI_BLOCKED while either operation remains. Invalid
 *   donations preserve the parent counts; each completed cancellation removes
 *   one reference and child SRO. Activation succeeds after both finish.
 */
TEST(rec_sro_tests, multiple_pending_operations_block_activation_until_both_finish)
{
	struct test_realm realm;
	unsigned long handles[2] = {start_pending_create(&realm), 0UL};
	uintptr_t rec2 = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(rec2, rec2 + GRANULE_SIZE));
	struct smc_result res = {};

	((struct rmi_rec_params *)realm.rec_params)->mpidr = 1UL;
	smc_rec_create(realm.rd, rec2, realm.rec_params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handles[1] = res.x[1];
	expect_rec_parent(realm.rd, 2UL, 2U);

	for (unsigned int i = 0U; i < 2U; i++) {
		smc_realm_activate(realm.rd, &res);
		CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
		/* An NS page is an invalid donation; no AUX pages were acquired. */
		*(unsigned long *)realm.addr_list = encode_addr_desc(realm.rec_params, 1UL,
								 RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handles[i], realm.addr_list, 1UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		CHECK_EQUAL(0UL, res.x[1]);
		expect_rec_parent(realm.rd, 2U - i, 2U - i);
		smc_op_cancel(handles[i], &res);
		CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		smc_op_continue(handles[i], 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_rec_parent(realm.rd, 1U - i, 1U - i);
	}
	smc_realm_activate(realm.rd, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC29: Retain the parent while failed creation rolls back AUX pages.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_realm_terminate(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify parent lifetime when creation cannot commit because the Realm was
 *   terminated.
 *
 * Method:
 *   Create a real Realm, start REC creation and donate all requested AUX
 *   pages. Terminate the Realm before continuation, then reclaim the rollback
 *   pages and continue again.
 *
 * Expected results:
 *   The first continuation requests RECLAIM. The parent reference and child
 *   SRO remain until all donated pages are reclaimed and terminal
 *   continuation returns RMI_ERROR_REALM; both parent counts then reach zero.
 */
TEST(rec_sro_tests, create_continue_failure_retains_parent_until_aux_is_reclaimed)
{
	struct test_realm realm;
	unsigned long handle, donate_req;
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(&realm));
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));
	unsigned long count = RMI_OP_DONATE_TRANSFER_SIZE(donate_req) / GRANULE_SIZE;
	uintptr_t aux = test_helpers_allocate_granules((unsigned int)count);

	CHECK_TRUE(delegate_range(aux, aux + count * GRANULE_SIZE));
	*(unsigned long *)realm.addr_list = encode_addr_desc(aux, count, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	/* A parent may be terminated while creation waits for AUX memory. */
	smc_realm_terminate(realm.rd, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	expect_rec_parent(realm.rd, 1UL, 1U);
	uintptr_t expected[MAX_REC_AUX_GRANULES];

	for (unsigned long i = 0UL; i < count; i++) {
		expected[i] = aux + i * GRANULE_SIZE;
	}
	expected[count] = realm.initial_aux[0];
	drain_reclaim(handle, realm.addr_list, count + INITIAL_AUX_BATCH, 512UL, expected);
	expect_rec_parent(realm.rd, 1UL, 1U);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_REALM, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
}

/*
 * TC30: Commit the saved REC payload and transfer the parent reference.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_continue(),
 *   smc_rec_destroy(), smc_op_mem_reclaim().
 *
 * Aim:
 *   Verify that continuation uses the original REC parameters, extends the
 *   real Realm RIM and converts the pending reference into REC ownership.
 *
 * Method:
 *   Create a real Realm and calculate the expected RIM extension for a
 *   runnable REC with MPIDR 1, PC 0x8000 and GPR0 0x1234. Donate all AUX
 *   pages, overwrite and deny NS access to the parameter page, then continue
 *   on another CPU. Inspect the REC, RIM and parent counts before destroying
 *   the REC through RMI.
 *
 * Expected results:
 *   Creation succeeds with the saved register values, flags, AUX pointers and
 *   expected RIM. The SRO binding is cleared, one REC-owned parent reference
 *   remains and no child SRO remains. Destruction reclaims every AUX page and
 *   releases the parent reference.
 */
TEST(rec_sro_tests, complete_create_preserves_payload_and_transfers_rd_reference)
{
	struct test_realm realm;
	unsigned long handle, donate_req;
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(&realm));
	struct rmi_rec_params *params = (struct rmi_rec_params *)realm.rec_params;

	(void)memset(params, 0, sizeof(*params));
	params->flags = REC_PARAMS_FLAG_RUNNABLE;
	params->mpidr = 1UL;
	params->pc = 0x8000UL;
	params->gprs[0] = 0x1234UL;
	unsigned char expected_rim[MAX_MEASUREMENT_SIZE] = {};

	read_realm_rim(realm.rd, expected_rim);
	measurement_rec_params_measure(expected_rim, HASH_SHA_256, params);
	CHECK_TRUE(initiate_rec_create(&realm, &handle, &donate_req));
	unsigned long count = RMI_OP_DONATE_TRANSFER_SIZE(donate_req) / GRANULE_SIZE;
	uintptr_t aux = test_helpers_allocate_granules((unsigned int)count);

	CHECK_TRUE(delegate_range(aux, aux + count * GRANULE_SIZE));
	*(unsigned long *)realm.addr_list = encode_addr_desc(aux, count, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	/* Continue must use the saved registers and flags without accessing NS inputs. */
	(void)memset(params, 0xff, sizeof(*params));
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(realm.rec_params, 1UL, true));
	host_util_set_cpuid(1U);
	res = {};
	smc_op_continue(handle, 0UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 1UL, 0U);

	struct granule *g_rec;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(realm.rec, GRANULE_SIZE,
			GRANULE_STATE_REC, &g_rec));
	struct rec *rec = (struct rec *)buffer_granule_map(g_rec, SLOT_REC);
	void *rec_aux = buffer_rec_aux_granules_map(rec->g_aux, rec->num_rec_aux);

	UNSIGNED_LONGS_EQUAL(0UL, rec->sro.binding.handle_plus_one);
	CHECK_EQUAL(1UL, rec->mpidr);
	CHECK_TRUE(rec->runnable);
	CHECK_EQUAL(0x8000UL, rec_plane_0(rec)->pc);
	CHECK_EQUAL(0x1234UL, rec_plane_0(rec)->regs[0]);
	UNSIGNED_LONGS_EQUAL(0UL, rec->sro.total_transferred);
	UNSIGNED_LONGS_EQUAL((uintptr_t)rec_aux,
			    (uintptr_t)REC_GET_SYSREGS_FROM_AUX(rec, 0U)->pmu);
	buffer_rec_aux_unmap(rec_aux, rec->num_rec_aux);
	buffer_unmap(rec);
	granule_unlock(g_rec);

	unsigned char actual_rim[MAX_MEASUREMENT_SIZE] = {};

	read_realm_rim(realm.rd, actual_rim);
	MEMCMP_EQUAL(expected_rim, actual_rim, measurement_get_size(HASH_SHA_256));

	/* Destroy the actual created REC, including its new AUX layout. */
	smc_rec_destroy(realm.rec, &res);
	handle = res.x[1];
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	uintptr_t expected[MAX_REC_AUX_GRANULES];

	for (unsigned long i = 0UL; i < count; i++) {
		expected[i] = aux + i * GRANULE_SIZE;
	}
	expected[count] = realm.initial_aux[0];
	drain_reclaim(handle, realm.addr_list, MAX_REC_AUX_GRANULES, 512UL, expected);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
}

/*
 * TC31: Recover after the Realm reference count reaches its limit.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_continue(), smc_op_mem_reclaim(),
 *   smc_op_mem_donate(), smc_op_cancel().
 *
 * Aim:
 *   Verify that reference-count exhaustion does not leave an SRO binding or
 *   prevent a later creation attempt.
 *
 * Method:
 *   Create a real Realm, raise its reference count to REFCOUNT_MAX and
 *   attempt REC creation. Restore the count, retry creation, check invalid
 *   continuation, reclaim and donation requests, then cancel through terminal
 *   continuation.
 *
 * Expected results:
 *   The exhausted attempt returns RMI_ERROR_REALM and leaves the REC
 *   DELEGATED with no child SRO. The retry starts successfully, invalid
 *   requests return RMI_ERROR_INPUT and cancellation releases the parent
 *   reference.
 */
TEST(rec_sro_tests, create_rd_refcount_limit_releases_unbound_context)
{
	struct test_realm realm;
	struct smc_result res = {};

	CHECK_TRUE(create_test_context(&realm));
	struct granule *g_rd;

	CHECK_EQUAL(RMI_SUCCESS, tr_find_lock_granule(realm.rd, GRANULE_SIZE,
			GRANULE_STATE_RD, &g_rd));

	granule_refcount_inc(g_rd, REFCOUNT_MAX);
	granule_unlock(g_rd);
	smc_rec_create(realm.rd, realm.rec, realm.rec_params, &res);
	CHECK_EQUAL(RMI_ERROR_REALM, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(realm.rec)));
	expect_rec_parent(realm.rd, REFCOUNT_MAX, 0U);
	granule_lock(g_rd, GRANULE_STATE_RD);
	granule_refcount_dec(g_rd, REFCOUNT_MAX);
	granule_unlock(g_rd);

	/* Retrying can reserve a context after the failed bind. */
	smc_rec_create(realm.rd, realm.rec, realm.rec_params, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_mem_reclaim(handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	*(unsigned long *)realm.addr_list = encode_addr_desc(realm.rec_params, 1UL,
							 RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
}

/*
 * TC32: Reject donating the REC that owns the pending operation.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that a REC in PARTIAL_SRO cannot be accepted as its own AUX donor.
 *
 * Method:
 *   Start REC creation in a real Realm and submit the pending REC granule as
 *   a delegated donor. Check parent counts, then cancel and continue.
 *
 * Expected results:
 *   Donation returns RMI_ERROR_INPUT with zero entries consumed. The parent
 *   reference and child SRO remain until cancellation completes successfully,
 *   then both counts reach zero.
 */
TEST(rec_sro_tests, donation_rejects_its_own_rec_as_donation)
{
	struct test_realm realm;
	unsigned long handle = start_pending_create(&realm);
	struct smc_result res = {};

	*(unsigned long *)realm.addr_list = encode_addr_desc(realm.rec, 1UL,
							 RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, realm.addr_list, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	expect_rec_parent(realm.rd, 1UL, 1U);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_rec_parent(realm.rd, 0UL, 0U);
}

/*
 * TC33: Support thousands of pending RECs with the global pool full.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue(), sro_ctx_reserve(), sro_ctx_is_idle(), sro_ctx_reset(),
 *   sro_ctx_init().
 *
 * Aim:
 *   Verify that object-bound REC operations scale independently of global SRO
 *   pool capacity and survive persistent-state rebinding.
 *
 * Method:
 *   Create three real Realms and delegate 2048 REC granules. Fill the global
 *   pool, start all REC creations across CPUs, release the pool and rebind
 *   persistent SRO state. Refill the pool, then reject invalid donations and
 *   cancel every REC from another CPU.
 *
 * Expected results:
 *   All 2048 creations obtain object-bound handles despite the full pool.
 *   Pending REC operations keep the system non-idle across rebinding.
 *   Cancellation returns every REC to DELEGATED, invalidates its handle and
 *   releases all parent references; releasing the global pool restores idle
 *   state.
 */
TEST(rec_sro_tests, thousands_of_pending_recs_with_full_global_pool)
{
	const unsigned int rec_count = 2048U;
	struct test_realm parents[3];
	unsigned long handles[rec_count];
	unsigned long global_pool_handles[MAX_CPUS * SRO_CTX_PER_CPU];
	struct smc_result res = {};

	CHECK_TRUE(rec_count > ARRAY_SIZE(global_pool_handles));
	CHECK_TRUE((rec_count + ARRAY_SIZE(parents) - 1U) / ARRAY_SIZE(parents) <= REFCOUNT_MAX);
	for (unsigned int i = 0U; i < ARRAY_SIZE(parents); i++) {
		CHECK_TRUE(create_test_context(&parents[i]));
	}
	uintptr_t recs = test_helpers_allocate_granules(rec_count);

	CHECK_TRUE(delegate_range(recs, recs + rec_count * GRANULE_SIZE));
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_pool_handles); i++) {
		CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
			0UL, false, false, SMC_RMI_OP_CONTINUE));
		global_pool_handles[i] = sro_ctx_seal();
	}
	for (unsigned int i = 0U; i < rec_count; i++) {
		struct test_realm *parent = &parents[i % ARRAY_SIZE(parents)];

		host_util_set_cpuid(i % MAX_CPUS);
		((struct rmi_rec_params *)parent->rec_params)->mpidr =
			(i & 0xfU) | ((i >> 4U) << 8U);
		smc_rec_create(parent->rd, recs + i * GRANULE_SIZE, parent->rec_params, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		handles[i] = res.x[1];
		CHECK_TRUE((handles[i] & SRO_OBJECT_HANDLE_FLAG_BIT) != 0UL);
	}
	/* Make the pool idle and verify pending Object-bound SROs still count. */
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_pool_handles); i++) {
		CHECK_TRUE(sro_ctx_find(global_pool_handles[i]));
		sro_ctx_release();
	}
	CHECK_FALSE(sro_ctx_is_idle());
	/* Rebind persistent data as a new firmware instance would do. */
	size_t pool_size;
	uintptr_t pool_va = glob_data_get_sro_ctx_va(&pool_size);

	sro_ctx_reset();
	sro_ctx_init(pool_va, pool_size, glob_data_get_sro_object_count());
	CHECK_FALSE(sro_ctx_is_idle());
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_pool_handles); i++) {
		CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
			0UL, false, false, SMC_RMI_OP_CONTINUE));
		global_pool_handles[i] = sro_ctx_seal();
	}
	for (unsigned int i = 0U; i < ARRAY_SIZE(parents); i++) {
		unsigned int count = (rec_count + ARRAY_SIZE(parents) - 1U - i) /
				     ARRAY_SIZE(parents);

		expect_rec_parent(parents[i].rd, count, count);
	}
	/* Roll back every REC while the pool remains full, from different CPUs. */
	for (unsigned int i = 0U; i < rec_count; i++) {
		struct test_realm *parent = &parents[i % ARRAY_SIZE(parents)];

		host_util_set_cpuid((i + 1U) % MAX_CPUS);
		*(unsigned long *)parent->addr_list = encode_addr_desc(parent->rec_params,
			1UL, RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handles[i], parent->addr_list, 1UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		smc_op_cancel(handles[i], &res);
		CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		smc_op_continue(handles[i], 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			granule_unlocked_state(tr_find_fine_granule(recs + i * GRANULE_SIZE)));
		CHECK_FALSE(sro_aux_resume(handles[i]));
	}
	for (unsigned int i = 0U; i < ARRAY_SIZE(parents); i++) {
		expect_rec_parent(parents[i].rd, 0UL, 0U);
	}
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_pool_handles); i++) {
		CHECK_TRUE(sro_ctx_find(global_pool_handles[i]));
		sro_ctx_release();
	}
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC34: Cancel partially donated REC creations with the global pool full.
 *
 * Public APIs tested:
 *   smc_rec_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue(), sro_ctx_reserve(),
 *   sro_ctx_is_idle().
 *
 * Aim:
 *   Verify that cancellation and rollback need no free global SRO context at
 *   any tested donation phase.
 *
 * Method:
 *   Create four real Realms and prepare donors before filling the global
 *   pool. Start REC creations with 0, 1, 2 and 5 donated pages, cancel on
 *   another CPU, reject repeated cancellation and donation, reclaim accepted
 *   pages one at a time and complete from CPU 0.
 *
 * Expected results:
 *   Cancellation requests RECLAIM only when pages were donated and clears the
 *   cancellable bit and output registers. Parent references remain through
 *   reclamation and are released by successful terminal continuation. Each
 *   REC becomes DELEGATED, stale handles fail and the global pool remains
 *   full until explicitly released.
 */
TEST(rec_sro_tests, cancel_each_donation_phase_with_full_global_pool)
{
	unsigned long global_handles[MAX_CPUS * SRO_CTX_PER_CPU];
	const unsigned int donations[] = { 0U, 1U, 2U, 5U };
	struct test_realm realms[ARRAY_SIZE(donations)];
	uintptr_t donated[ARRAY_SIZE(donations)][5];
	struct smc_result res = {};

	/* Delegation itself uses a global pool SRO; prepare all donors first. */
	for (unsigned int n = 0U; n < ARRAY_SIZE(donations); n++) {
		CHECK_TRUE(create_test_context(&realms[n]));
		for (unsigned int i = 0U; i < donations[n]; i++) {
			donated[n][i] = test_helpers_allocate_granules(1U);
			CHECK_TRUE(delegate_range(donated[n][i], donated[n][i] + GRANULE_SIZE));
		}
	}
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_handles); i++) {
		CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
			0UL, false, false, SMC_RMI_OP_CONTINUE));
		global_handles[i] = sro_ctx_seal();
	}
	for (unsigned int n = 0U; n < ARRAY_SIZE(donations); n++) {
		struct test_realm *realm = &realms[n];
		unsigned int count = donations[n];
		uintptr_t *pages = donated[n];

		smc_rec_create(realm->rd, realm->rec, realm->rec_params, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		unsigned long handle = res.x[1];

		for (unsigned int i = 0U; i < count; i++) {
			*(unsigned long *)realm->addr_list = encode_addr_desc(pages[i], 1UL,
								RMI_OP_MEM_DELEGATED);
			smc_op_mem_donate(handle, realm->addr_list, 1UL, &res);
			CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		}
		host_util_set_cpuid(1U);
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(count == 0U ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		CHECK_EQUAL(0UL, res.x[1]);
		CHECK_EQUAL(0UL, res.x[2]);
		expect_rec_parent(realm->rd, 1UL, 1U);
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		smc_op_mem_donate(handle, realm->addr_list, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		if (count != 0U) {
			smc_op_continue(handle, 0UL, &res);
			CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
			drain_reclaim(handle, realm->addr_list, count, 1UL, pages);
		}
		expect_rec_parent(realm->rd, 1UL, 1U);
		host_util_set_cpuid(0U);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_rec_parent(realm->rd, 0UL, 0U);
		CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			    granule_unlocked_state(tr_find_fine_granule(realm->rec)));
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	}
	CHECK_EQUAL(RMI_BLOCKED, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
		0UL, false, false, SMC_RMI_OP_CONTINUE));
	for (unsigned long handle : global_handles) {
		CHECK_TRUE(sro_ctx_find(handle));
		sro_ctx_release();
	}
	CHECK_TRUE(sro_ctx_is_idle());
}
