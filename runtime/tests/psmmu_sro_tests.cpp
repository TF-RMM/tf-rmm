/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <arch_helpers.h>
#include <cpuid.h>
#include <debug.h>
#include <glob_data.h>
#include <granule.h>
#include <host_utils.h>
#include <psmmu.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <smmuv3_psmmu.h>
#include <sro.h>
#include <sro_context.h>
#include <sro_smmu.h>
#include <status.h>
#include <stdlib.h>
#include <string.h>
#include <test_helpers.h>
#include <utils_def.h>
#include <xlat_defs.h>
sro_handle_cb sro_install_test_handler(unsigned long command, sro_handle_cb cb);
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

/* Remove each returned PA from the expected set, regardless of descriptor order. */
static void check_reclaim_descriptor(unsigned long desc, uintptr_t *pending,
				     unsigned int & remaining)
{
	uintptr_t base = RMI_ADDR_RDESC_4K_GET_ADDR(desc);
	unsigned long count = EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc);

	CHECK_EQUAL(RMI_PAGE_L3, EXTRACT(RMI_ADDR_RDESC_4K_SZ, desc));
	CHECK_EQUAL(RMI_OP_MEM_DELEGATED, EXTRACT(RMI_ADDR_RDESC_4K_ST, desc));
	CHECK_TRUE(count > 0UL && count <= remaining);
	for (unsigned long i = 0UL; i < count; i++) {
		uintptr_t pa = base + i * GRANULE_SIZE;
		unsigned int j = 0U;

		while (j < remaining && pending[j] != pa) {
			j++;
		}
		CHECK_TRUE(j < remaining);
		remaining--;
		pending[j] = pending[remaining];
	}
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
	}
	return true;
}

/*
 * Get the NS base PA of the first SMMU (used as psmmu_ptr).
 */
static unsigned long get_psmmu_ptr(void)
{
	return host_util_get_smmu_ns_base(0U);
}

/* Complete the three activation donations for an existing handle. */
static void finish_activate_donations(unsigned long handle, uintptr_t ns_buf,
				      unsigned long donate_req)
{
	struct smc_result res = {};
	unsigned long *addr_list = (unsigned long *)ns_buf;

	res.x[0] = pack_return_code_incomplete(RMI_OP_MEM_REQ_DONATE,
					      RMI_OP_CANNOT_CANCEL);
	res.x[2] = donate_req;
	/* Drive the donation loop until MEM_REQ_NONE */
	while (true) {
		unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);

		if (mem_req == RMI_OP_MEM_REQ_NONE) {
			break;
		}

		CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);

		unsigned long donate_req = res.x[2];
		unsigned long blk_sz = EXTRACT(RMI_OP_DONATE_BLK_SIZE, donate_req);
		unsigned long blk_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
		unsigned long contig = EXTRACT(RMI_OP_DONATE_MEM_CONTIG, donate_req);

		unsigned long blk_size_bytes =
			XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX - (int)blk_sz);
		unsigned long num_granules =
			(blk_count * blk_size_bytes) / GRANULE_SIZE;

		uintptr_t aux_base;
		if (contig == RMI_OP_MEM_CONTIG) {
			aux_base = test_helpers_allocate_granules_aligned(
					(unsigned int)num_granules);
		} else {
			aux_base = test_helpers_allocate_granules(
					(unsigned int)num_granules);
		}
		CHECK_TRUE(delegate_range(aux_base,
					  aux_base + num_granules * GRANULE_SIZE));

		if (contig == RMI_OP_MEM_CONTIG) {
			/* Single descriptor covering the entire range */
			addr_list[0] = INPLACE(RMI_ADDR_RDESC_4K_SZ, blk_sz) |
				       INPLACE(RMI_ADDR_RDESC_4K_CNT, blk_count) |
				       INPLACE(RMI_ADDR_RDESC_4K_ADDR,
					       aux_base >> GRANULE_SHIFT) |
				       INPLACE(RMI_ADDR_RDESC_4K_ST,
					       RMI_OP_MEM_DELEGATED);
			smc_op_mem_donate(handle, ns_buf, 1UL, &res);
		} else {
			/* One descriptor per granule */
			for (unsigned long i = 0; i < num_granules; i++) {
				addr_list[i] = encode_addr_desc(
					aux_base + i * GRANULE_SIZE,
					1UL, RMI_OP_MEM_DELEGATED);
			}
			smc_op_mem_donate(handle, ns_buf, num_granules, &res);
		}

		return_code_t rc = unpack_return_code(res.x[0]);
		CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	}

}

/* Donate all activation memory and return the handle ready for CONTINUE. */
static unsigned long drive_activate_donations(unsigned long psmmu_ptr,
					      uintptr_t ns_buf)
{
	struct smc_result res = {};
	uintptr_t params_pa = test_helpers_allocate_granules(1U);

	(void)memset((void *)params_pa, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, params_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	unsigned long handle = res.x[1];

	finish_activate_donations(handle, ns_buf, res.x[2]);
	return handle;
}

/* The protocol and payload resolve directly to the Object-bound PSMMU record. */
static struct sro_smmu_object *expect_object_bound(unsigned long psmmu_ptr,
						 unsigned long handle,
						 unsigned int expected)
{
	struct smmuv3_dev *smmu = smmuv3_psmmu_find(psmmu_ptr);
	unsigned int state;
	struct sro_smmu_object *object = smmuv3_psmmu_sro_lock(smmu, &state);
	unsigned long bound = object->binding.handle_plus_one;

	CHECK_EQUAL(expected, state);
	CHECK_EQUAL(SRO_STATE_SEALED, object->protocol.state);
	smmuv3_psmmu_sro_unlock(smmu, state);
	CHECK_EQUAL(handle + 1UL, bound);
	CHECK_FALSE(sro_ctx_find(handle));
	CHECK_TRUE(sro_smmu_resume(handle));
	POINTERS_EQUAL(object, sro_ctx_smmu_object());
	POINTERS_EQUAL(&object->protocol, my_sro_protocol());
	POINTERS_EQUAL(&object->ctx, sro_ctx_smmu());
	POINTERS_EQUAL(&object->addr_list, sro_ctx_addr_list());
	POINTERS_EQUAL(smmu, object->ctx.smmu_ptr);
	CHECK_EQUAL(handle, sro_smmu_yield());
	return object;
}

static void expect_idle(unsigned long psmmu_ptr, unsigned int expected)
{
	struct smmuv3_dev *smmu = smmuv3_psmmu_find(psmmu_ptr);
	unsigned int state;
	struct sro_smmu_object *object = smmuv3_psmmu_sro_lock(smmu, &state);

	CHECK_EQUAL(expected, state);
	CHECK_EQUAL(SRO_STATE_FREE, object->protocol.state);
	unsigned long bound = object->binding.handle_plus_one;

	smmuv3_psmmu_sro_unlock(smmu, state);
	CHECK_EQUAL(0UL, bound);
}


/* ================================================================
 * Test Group
 * ================================================================
 */
TEST_GROUP(psmmu_sro_tests) {
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(true);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
	}
	TEST_TEARDOWN()
	{
		host_util_set_cpuid(0U);
		/* All tests must finish their Object-bound operations before reset. */
		for (unsigned int i = 0U; i < RMM_MAX_SMMUS; i++) {
			unsigned long psmmu_ptr = host_util_get_smmu_ns_base(i);
			struct smmuv3_dev *smmu = smmuv3_psmmu_find(psmmu_ptr);

			unsigned int state;

			struct sro_smmu_object *object = smmuv3_psmmu_sro_lock(smmu, &state);

			CHECK_FALSE(sro_object_is_incomplete(&object->binding));
			CHECK_TRUE(state != PSMMU_BUSY);
			smmuv3_psmmu_sro_unlock(smmu, state);
			smmuv3_psmmu_reset(smmu);
			expect_idle(psmmu_ptr, PSMMU_INACTIVE);
		}
	}
};

/*
 * TC1: Reject an invalid PSMMU address during activation.
 *
 * Public APIs tested:
 *   smc_psmmu_activate().
 *
 * Aim:
 *   Verify that activation rejects an address that does not identify a
 *   supported PSMMU.
 *
 * Method:
 *   Prepare a zeroed NS parameter page and call smc_psmmu_activate() with
 *   address 0xDEADBEEF.
 *
 * Expected results:
 *   Activation returns RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, activate_invalid_psmmu_ptr)
{
	struct smc_result res = {};
	uintptr_t params_pa = test_helpers_allocate_granules(1U);

	(void)memset((void *)params_pa, 0, GRANULE_SIZE);

	smc_psmmu_activate(0xDEADBEEFUL, params_pa, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC2: Activate a PSMMU after donating all requested memory.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify the activation donation sequence and successful terminal
 *   continuation.
 *
 * Method:
 *   Start activation of the first PSMMU. Allocate and delegate each requested
 *   range, respecting its size and contiguity requirements, donate until the
 *   memory request is NONE and continue.
 *
 * Expected results:
 *   Activation and each donation return RMI_INCOMPLETE. The operation
 *   requests DONATE until all ranges are supplied, then requests NONE.
 *   Terminal continuation returns RMI_SUCCESS.
 */
TEST(psmmu_sro_tests, activate_happy_path)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);

	/* OP_CONTINUE to finalize activation */
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC3: Deactivate a PSMMU and reclaim its activation memory.
 *
 * Public APIs tested:
 *   smc_psmmu_deactivate(), smc_op_cancel(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify successful deactivation after activation has completed.
 *
 * Method:
 *   Activate the PSMMU through donation and continuation, then start
 *   deactivation. Attempt cancellation before and after reclaim, then
 *   continue on the original handle.
 *
 * Expected results:
 *   Deactivation returns RMI_INCOMPLETE with a RECLAIM request. Reclamation
 *   returns RMI_INCOMPLETE with memory request NONE, and terminal
 *   continuation returns RMI_SUCCESS. Both cancellations return RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, deactivate_happy_path)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* Activate first */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Now deactivate */
	smc_psmmu_deactivate(psmmu_ptr, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	handle = res.x[1];

	/* Reclaim all donated memory */
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, rc.data.incomplete.cancel);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_mem_reclaim(handle, ns_buf, 4UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Finish deactivation */
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, rc.data.incomplete.cancel);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
}

/*
 * TC4: Roll back activation after a later donation fails.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify retention of rollback descriptors and the PSMMU binding across a
 *   donation error, output-copy fault and host page reuse.
 *
 * Method:
 *   Donate the L1 stream-table range, then offer an NS command-queue page
 *   described as delegated. Force a reclaim output fault on CPU 1, overwrite
 *   the returned L1 pages and attempt another activation. Retry reclamation
 *   on CPU 0, finish the error and activate the PSMMU again.
 *
 * Expected results:
 *   The invalid donation requests RECLAIM. The copy fault returns
 *   RMI_ERROR_INPUT while the device remains BUSY and bound, and another
 *   activation is BLOCKED. Retry returns descriptors covering both L1
 *   granules; terminal continuation reports RMI_ERROR_INPUT and restores an
 *   unbound INACTIVE device. Reactivation succeeds.
 */
TEST(psmmu_sro_tests, activate_donation_failure_triggers_reclaim)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long *addr_list = (unsigned long *)ns_buf;
	struct smc_result res = {};
	struct psmmu_params params = {};

	/* Write params into an NS granule */
	uintptr_t params_pa = test_helpers_allocate_granules(1U);
	(void)memset((void *)params_pa, 0, GRANULE_SIZE);
	(void)memcpy((void *)params_pa, &params, sizeof(params));

	smc_psmmu_activate(psmmu_ptr, params_pa, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	unsigned long handle = res.x[1];
	unsigned long donate_req = res.x[2];

	/* Donate the first range (L1 ST) successfully */
	unsigned long blk_sz = EXTRACT(RMI_OP_DONATE_BLK_SIZE, donate_req);
	unsigned long blk_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	unsigned long blk_size_bytes =
		XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX - (int)blk_sz);
	unsigned long num_granules = (blk_count * blk_size_bytes) / GRANULE_SIZE;

	uintptr_t aux_base = test_helpers_allocate_granules_aligned((unsigned int)num_granules);
	CHECK_TRUE(delegate_range(aux_base,
				  aux_base + num_granules * GRANULE_SIZE));

	addr_list[0] = INPLACE(RMI_ADDR_RDESC_4K_SZ, blk_sz) |
		       INPLACE(RMI_ADDR_RDESC_4K_CNT, blk_count) |
		       INPLACE(RMI_ADDR_RDESC_4K_ADDR,
			       aux_base >> GRANULE_SHIFT) |
		       INPLACE(RMI_ADDR_RDESC_4K_ST, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	/* Next range should be requested (CMDQ - non-contiguous) */
	unsigned long mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, mem_req);

	/*
	 * Send a non-delegated granule for CMDQ.
	 * This should fail and trigger reclaim.
	 */
	donate_req = res.x[2];
	blk_sz = EXTRACT(RMI_OP_DONATE_BLK_SIZE, donate_req);
	blk_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	blk_size_bytes = XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX - (int)blk_sz);
	num_granules = (blk_count * blk_size_bytes) / GRANULE_SIZE;
	CHECK_EQUAL(1UL, num_granules);

	uintptr_t bad_page = test_helpers_allocate_granules(1U);
	/* NOT delegated — this will fail the donation */

	addr_list[0] = encode_addr_desc(bad_page, 1UL, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	/* Should request RECLAIM now */
	mem_req = EXTRACT(RMI_OP_MEM_REQ, res.x[0]);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, mem_req);

	/* A failed Host copy must retain the rollback list and binding. */
	uintptr_t bad_list = test_helpers_allocate_granules(1U);

	CHECK_TRUE(delegate_range(bad_list, bad_list + GRANULE_SIZE));
	host_util_set_cpuid(1U);
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
	smc_op_mem_reclaim(handle, bad_list, 2UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(aux_base)));
	/* Returned memory is no longer needed to retry the descriptor copy. */
	(void)memset((void *)aux_base, 0xa5, 2UL * GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, params_pa, &res);
	CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
	host_util_set_cpuid(0U);

	/*
	 * Perform the reclaim.
	 * Total donated: 2 (L1_ST) granules.
	 * They may be coalesced into fewer descriptors.
	 */
	smc_op_mem_reclaim(handle, ns_buf, 2UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Accept coalesced or separate descriptors covering each L1 page once. */
	uintptr_t pending[] = { aux_base, aux_base + GRANULE_SIZE };
	unsigned int remaining = ARRAY_SIZE(pending);

	CHECK_TRUE(res.x[1] <= ARRAY_SIZE(pending));
	for (unsigned long i = 0UL; i < res.x[1]; i++) {
		check_reclaim_descriptor(addr_list[i], pending, remaining);
	}
	CHECK_EQUAL(0U, remaining);

	/* OP_CONTINUE should return the error */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);

	/* The same embedded object is immediately reusable after rollback. */
	handle = drive_activate_donations(psmmu_ptr, ns_buf);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
}

/*
 * TC5: Create an L2 stream table and close its cancellation window.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify L2 table creation and rejection of cancellation after the
 *   requested page has been donated.
 *
 * Method:
 *   Activate the PSMMU, request an L2 table for SID 0 and donate its single
 *   delegated granule. Inspect the final memory request and cancellation
 *   flag, attempt cancellation and continue.
 *
 * Expected results:
 *   Creation requests one page with RMI_INCOMPLETE. Final donation requests
 *   NONE and advertises CANNOT_CANCEL. Cancellation returns RMI_ERROR_INPUT,
 *   and continuation returns RMI_SUCCESS.
 */
TEST(psmmu_sro_tests, st_l2_create_happy_path)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* First activate the PSMMU */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Now create an L2 stream table for SID 0 */
	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	handle = res.x[1];
	unsigned long donate_req = res.x[2];
	unsigned long blk_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT, donate_req);
	CHECK_EQUAL(1UL, blk_count);

	/* Donate 1 granule for the L2 stream table */
	uintptr_t l2_pa = test_helpers_allocate_granules(1U);
	CHECK_TRUE(delegate_range(l2_pa, l2_pa + GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)ns_buf;
	addr_list[0] = encode_addr_desc(l2_pa, 1UL, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* OP_CONTINUE to finalize L2 creation */
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC6: Destroy an L2 stream table and reclaim its original page.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_destroy(), smc_op_cancel(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that L2 destruction returns the table backing page before terminal
 *   completion.
 *
 * Method:
 *   Activate the PSMMU and create an L2 table for SID 0. Start L2
 *   destruction and attempt cancellation before and after reclaiming the
 *   table page. Continue on the original handle.
 *
 * Expected results:
 *   Destruction returns RMI_INCOMPLETE with a RECLAIM request. Reclamation
 *   requests NONE and returns the original L2 page address. Terminal
 *   continuation returns RMI_SUCCESS. Both cancellations return RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, st_l2_destroy_happy_path)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* Activate the PSMMU */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Create L2 for SID 0 */
	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	handle = res.x[1];
	uintptr_t l2_pa = test_helpers_allocate_granules(1U);
	CHECK_TRUE(delegate_range(l2_pa, l2_pa + GRANULE_SIZE));

	unsigned long *addr_list = (unsigned long *)ns_buf;
	addr_list[0] = encode_addr_desc(l2_pa, 1UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Now destroy L2 for SID 0 */
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	handle = res.x[1];

	/* Reclaim the L2 granule */
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, rc.data.incomplete.cancel);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_mem_reclaim(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	/* Verify we got the L2 granule address back */
	unsigned long desc = addr_list[0];
	unsigned long reclaimed_addr = RMI_ADDR_RDESC_4K_GET_ADDR(desc);
	CHECK_EQUAL(l2_pa, reclaimed_addr);

	/* Finish */
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, rc.data.incomplete.cancel);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
}

/*
 * TC7: Finish an invalid L2 donation without reclaiming memory.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that rejecting an undelegated L2 donor leaves no accepted page to
 *   reclaim and preserves the active PSMMU.
 *
 * Method:
 *   Activate the PSMMU and start L2 creation for SID 0. Offer an NS page
 *   described as delegated, then continue the failed operation without a
 *   reclaim call.
 *
 * Expected results:
 *   Donation returns RMI_INCOMPLETE with memory request NONE and zero entries
 *   consumed. Terminal continuation returns RMI_ERROR_INPUT and leaves the
 *   PSMMU ACTIVE with a free protocol and no binding.
 */
TEST(psmmu_sro_tests, st_l2_create_non_delegated_granule)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* Activate the PSMMU */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Create L2 for SID 0 */
	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	handle = res.x[1];

	/* Send a non-delegated granule (stays in NS state) */
	uintptr_t bad_pa = test_helpers_allocate_granules(1U);
	unsigned long *addr_list = (unsigned long *)ns_buf;
	addr_list[0] = encode_addr_desc(bad_pa, 1UL, RMI_OP_MEM_DELEGATED);

	/* A failed donation must clear both the count and the prior request. */
	res.x[1] = 1UL;
	CHECK_TRUE(res.x[2] != 0UL);
	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(0UL, res.x[2]);

	/*
	 * The L2 donation failed. Since there were no previously
	 * donated ranges, the code skips to RECLAIM_FINISH.
	 * OP_CONTINUE returns the error code.
	 */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_FALSE(sro_ctx_find(handle));
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
}

/*
 * TC8: Reject an out-of-range SID for L2 table creation.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create().
 *
 * Aim:
 *   Verify SID range validation for L2 creation on an active PSMMU.
 *
 * Method:
 *   Activate the PSMMU, then request L2 creation for SID 0x10000, beyond the
 *   host device 16-bit stream-ID range.
 *
 * Expected results:
 *   L2 creation returns RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, st_l2_create_invalid_sid)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* Activate the PSMMU */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Use an out-of-range SID (streamid_bits = 16 → max = 65535) */
	smc_psmmu_st_l2_create(psmmu_ptr, 0x10000UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC9: Reject deactivation of an inactive PSMMU.
 *
 * Public APIs tested:
 *   smc_psmmu_deactivate().
 *
 * Aim:
 *   Verify that deactivation requires the PSMMU to be active.
 *
 * Method:
 *   Call smc_psmmu_deactivate() on the first PSMMU in its initial INACTIVE
 *   state.
 *
 * Expected results:
 *   Deactivation returns RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, deactivate_not_active)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	struct smc_result res = {};

	/* PSMMU starts in INACTIVE state; deactivate should fail */
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC10: Reject an out-of-range SID for L2 table destruction.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_destroy().
 *
 * Aim:
 *   Verify SID range validation for L2 destruction on an active PSMMU.
 *
 * Method:
 *   Activate the PSMMU, then request L2 destruction for SID 0x10000, outside
 *   the host device stream-ID range.
 *
 * Expected results:
 *   L2 destruction returns RMI_ERROR_INPUT.
 */
TEST(psmmu_sro_tests, st_l2_destroy_invalid_sid)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);

	/* Activate the PSMMU */
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);

	/* Invalid SID */
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0x10000UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
}

/*
 * TC11: Reject an invalid donation handle without losing activation state.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that a donation with an invalid handle cannot disrupt the genuine
 *   pending activation.
 *
 * Method:
 *   Start activation and save its handle and transfer request. Offer a
 *   delegated page using handle 0xDEADBEEF, then complete all donations and
 *   continuation using the genuine handle.
 *
 * Expected results:
 *   The invalid-handle donation returns RMI_ERROR_INPUT. The original
 *   activation remains usable and terminal continuation returns RMI_SUCCESS.
 */
TEST(psmmu_sro_tests, activate_donate_invalid_handle)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long *addr_list = (unsigned long *)ns_buf;
	struct smc_result res = {};
	struct psmmu_params params = {};

	uintptr_t params_pa = test_helpers_allocate_granules(1U);
	(void)memset((void *)params_pa, 0, GRANULE_SIZE);
	(void)memcpy((void *)params_pa, &params, sizeof(params));

	smc_psmmu_activate(psmmu_ptr, params_pa, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);

	unsigned long handle = res.x[1];
	unsigned long donate_req = res.x[2];

	/* Donate with a bogus handle */
	uintptr_t aux_base = test_helpers_allocate_granules(1U);
	CHECK_TRUE(delegate_range(aux_base, aux_base + GRANULE_SIZE));
	addr_list[0] = encode_addr_desc(aux_base, 1UL, RMI_OP_MEM_DELEGATED);

	smc_op_mem_donate(0xDEADBEEFUL, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);

	/* Finish the valid operation so its Object-bound binding is released. */
	finish_activate_donations(handle, ns_buf, donate_req);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC12: Preserve the activation donation phase for an empty list.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that a zero-entry donation does not advance activation past its
 *   outstanding memory request.
 *
 * Method:
 *   Start PSMMU activation and call smc_op_mem_donate() with count zero.
 *   Retry with the original donation request and continue.
 *
 * Expected results:
 *   The empty donation returns RMI_ERROR_INPUT and consumes zero granules.
 *   Supplying the requested ranges allows terminal continuation to return
 *   RMI_SUCCESS.
 */
TEST(psmmu_sro_tests, activate_donate_empty_list)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	struct smc_result res = {};
	struct psmmu_params params = {};

	uintptr_t params_pa = test_helpers_allocate_granules(1U);
	(void)memset((void *)params_pa, 0, GRANULE_SIZE);
	(void)memcpy((void *)params_pa, &params, sizeof(params));

	smc_psmmu_activate(psmmu_ptr, params_pa, &res);
	return_code_t rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_INCOMPLETE, rc.status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE,
		    (unsigned long)EXTRACT(RMI_OP_MEM_REQ, res.x[0]));

	unsigned long handle = res.x[1];
	unsigned long request = res.x[2];

	/* Donate with an empty list (count = 0) */
	res = {};
	smc_op_mem_donate(handle, ns_buf, 0UL, &res);
	rc = unpack_return_code(res.x[0]);
	CHECK_EQUAL(RMI_ERROR_INPUT, rc.status);
	CHECK_EQUAL(0UL, res.x[1]);
	finish_activate_donations(handle, ns_buf, request);

	/* Finalize activation */
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
}

/*
 * TC13: Preserve independent PSMMU payloads across CPU switches.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_cancel(), smc_op_continue(),
 *   sro_smmu_resume().
 *
 * Aim:
 *   Verify that two pending activations retain distinct handles and embedded
 *   payloads when resumed on other CPUs.
 *
 * Method:
 *   Complete activation donations for two PSMMUs on different CPUs and
 *   inspect each bound record. Resume each from the opposite CPU, attempt
 *   cancellation after final donation and continue activation.
 *
 * Expected results:
 *   The handles and owner records are distinct, and each resume returns the
 *   same owner payload while its device remains BUSY. Cancellation returns
 *   RMI_ERROR_INPUT. Both continuations succeed and leave ACTIVE devices with
 *   free protocols and clear bindings.
 */
TEST(psmmu_sro_tests, object_bound_payloads_survive_cpu_switch)
{
	unsigned long psmmu[2] = { get_psmmu_ptr(), host_util_get_smmu_ns_base(1U) };
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long handles[2];
	struct sro_smmu_object *objects[2];
	struct smc_result res = {};

	for (unsigned int i = 0U; i < ARRAY_SIZE(psmmu); i++) {
		host_util_set_cpuid(i);
		handles[i] = drive_activate_donations(psmmu[i], ns_buf);
		objects[i] = expect_object_bound(psmmu[i], handles[i], PSMMU_BUSY);
	}
	CHECK_TRUE(handles[0] != handles[1]);
	CHECK_TRUE(objects[0] != objects[1]);
	for (unsigned int i = 0U; i < ARRAY_SIZE(psmmu); i++) {
		host_util_set_cpuid(1U - i);
		POINTERS_EQUAL(objects[i], expect_object_bound(psmmu[i], handles[i], PSMMU_BUSY));
		smc_op_cancel(handles[i], &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		smc_op_continue(handles[i], 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_idle(psmmu[i], PSMMU_ACTIVE);
	}
}

/*
 * TC14: Retain deactivation descriptors after returned memory is reused.
 *
 * Public APIs tested:
 *   smc_psmmu_deactivate(), smc_psmmu_activate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that deactivation keeps its binding and saved reclaim descriptors
 *   through an output-copy fault, page reuse and CPU migration.
 *
 * Method:
 *   Save the activation ranges, activate and start deactivation. Force a
 *   reclaim copy fault on CPU 1 and overwrite every returned page. Retry one
 *   descriptor per call on alternating CPUs, attempting new activation,
 *   deactivation and premature continuation before each retry, then finish.
 *
 * Expected results:
 *   The copy fault returns RMI_ERROR_INPUT after every range becomes
 *   DELEGATED. New operations are BLOCKED and premature continuation returns
 *   RMI_ERROR_INPUT. Retry descriptors cover all expected granules; the
 *   device remains BUSY and bound until successful terminal continuation
 *   leaves it unbound and INACTIVE.
 */
TEST(psmmu_sro_tests, deactivate_copy_retry_retains_binding)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	uintptr_t bad_list = test_helpers_allocate_granules(1U);
	unsigned long *list = (unsigned long *)ns_buf;
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct sro_smmu_object *object = expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	struct sro_smmu_range ranges[SRO_SMMU_RANGES];
	struct smc_result res = {};
	unsigned long expected_granules = 0UL;

	(void)memcpy(ranges, object->ctx.smmu_range, sizeof(ranges));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(delegate_range(bad_list, bad_list + GRANULE_SIZE));
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	POINTERS_EQUAL(object, expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY));

	host_util_set_cpuid(1U);
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
	smc_op_mem_reclaim(handle, bad_list, 1UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	for (unsigned int r = 0U; r < ARRAY_SIZE(ranges); r++) {
		expected_granules += ranges[r].requested;
		for (unsigned long i = 0UL; i < ranges[r].requested; i++) {
			uintptr_t pa = ranges[r].base + i * GRANULE_SIZE;

			CHECK_EQUAL(GRANULE_STATE_DELEGATED,
				    granule_unlocked_state(tr_find_fine_granule(pa)));
			(void)memset((void *)pa, 0xa5, GRANULE_SIZE);
		}
	}

	unsigned long reclaimed = 0UL;
	unsigned int calls = 0U;

	do {
		/* Neither a new operation nor early CONTINUE can release the binding. */
		smc_psmmu_activate(psmmu_ptr, ns_buf, &res);
		CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
		smc_psmmu_deactivate(psmmu_ptr, &res);
		CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
		host_util_set_cpuid(calls % 2U);
		smc_op_mem_reclaim(handle, ns_buf, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(1UL, res.x[1]);
		unsigned long count = EXTRACT(RMI_ADDR_RDESC_4K_CNT, list[0]);
		unsigned long level = EXTRACT(RMI_ADDR_RDESC_4K_SZ, list[0]);

		reclaimed += count * XLAT_BLOCK_SIZE((int)XLAT_TABLE_LEVEL_MAX -
						    (int)level) / GRANULE_SIZE;
		CHECK_TRUE(++calls <= expected_granules);
	} while (EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_RECLAIM);
	CHECK_EQUAL(expected_granules, reclaimed);
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
}

/*
 * TC15: Complete PSMMU operations while the global SRO pool is full.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_psmmu_deactivate(), smc_psmmu_st_l2_create(),
 *   smc_psmmu_st_l2_destroy(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that all four PSMMU operations use the device record independently
 *   of global SRO pool capacity.
 *
 * Method:
 *   Prepare activation and L2 donors before reserving every global pool slot.
 *   Activate with donations across CPUs, create and destroy an L2 table, then
 *   deactivate. Inspect each device binding and verify the original global
 *   contexts before releasing them.
 *
 * Expected results:
 *   All four operations complete successfully despite the full pool.
 *   Activation and deactivation bind the BUSY device; L2 operations bind it
 *   while ACTIVE. L2 reclaim returns its original page. Terminal completion
 *   clears each binding, and deactivation leaves INACTIVE state. The pool
 *   stays full with every original context intact until explicit release
 *   restores idle state.
 */
TEST(psmmu_sro_tests, object_bound_psmmu_operations_with_full_global_pool)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	struct smmuv3_dev *smmu = smmuv3_psmmu_find(psmmu_ptr);
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long *list = (unsigned long *)ns_buf;
	unsigned long global_handles[MAX_CPUS * SRO_CTX_PER_CPU];
	unsigned long sizes[] = {
		smmuv3_psmmu_strtab_size(smmu),
		smmuv3_psmmu_cmdq_alloc_size(smmu),
		smmuv3_psmmu_evtq_alloc_size(smmu)
	};
	uintptr_t pages[ARRAY_SIZE(sizes)];
	uintptr_t l2_page = test_helpers_allocate_granules(1U);
	struct smc_result res = {};

	/* Delegation uses the global pool, so prepare the donations first. */
	CHECK_TRUE(delegate_range(l2_page, l2_page + GRANULE_SIZE));
	for (unsigned int i = 0U; i < ARRAY_SIZE(sizes); i++) {
		pages[i] = test_helpers_allocate_granules_aligned(sizes[i] / GRANULE_SIZE);
		CHECK_TRUE(delegate_range(pages[i], pages[i] + sizes[i]));
	}
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_handles); i++) {
		CHECK_EQUAL(RMI_SUCCESS, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
			0UL, false, false, SMC_RMI_OP_CONTINUE));
		global_handles[i] = sro_ctx_seal();
	}
	(void)memset((void *)ns_buf, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, ns_buf, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];

	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	for (unsigned int i = 0U; i < ARRAY_SIZE(sizes); i++) {
		host_util_set_cpuid(i % MAX_CPUS);
		list[0] = encode_addr_desc(pages[i], sizes[i] / GRANULE_SIZE,
					  RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handle, ns_buf, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	}
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
	list[0] = encode_addr_desc(l2_page, 1UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
	smc_op_mem_reclaim(handle, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(l2_page, RMI_ADDR_RDESC_4K_GET_ADDR(list[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	host_util_set_cpuid(1U);
	smc_op_mem_reclaim(handle, ns_buf, ADDR_LIST_MAX_RANGES, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);

	/* All four PSMMU commands leave the full global pool unchanged. */
	CHECK_EQUAL(RMI_BLOCKED, sro_ctx_reserve(SMC_RMI_RTT_DATA_MAP,
		0UL, false, false, SMC_RMI_OP_CONTINUE));
	for (unsigned int i = 0U; i < ARRAY_SIZE(global_handles); i++) {
		CHECK_TRUE(sro_ctx_find(global_handles[i]));
		CHECK_EQUAL(SMC_RMI_RTT_DATA_MAP, my_sro_protocol()->init_command);
		sro_ctx_release();
	}
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC16: Preserve pending-operation accounting across firmware rebinding.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), sro_ctx_reset(), sro_ctx_init(), sro_ctx_is_idle(),
 *   smc_op_mem_donate(), smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that persistent owner accounting keeps a pending PSMMU operation
 *   visible after SRO runtime state is rebound.
 *
 * Method:
 *   Start activation, reset the SRO runtime and initialize it from the
 *   persistent pool and owner count. Resume on CPU 1, submit undelegated
 *   memory described as delegated, reclaim the rollback output and continue.
 *
 * Expected results:
 *   The SRO system remains non-idle across rebinding, and the genuine handle
 *   still resolves to the BUSY PSMMU record. Failed donation requests
 *   RECLAIM. Terminal continuation returns RMI_ERROR_INPUT, clears the
 *   binding, restores INACTIVE state and returns the system to idle.
 */
TEST(psmmu_sro_tests, object_bound_count_survives_firmware_rebind_and_rollback)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	struct smc_result res = {};

	(void)memset((void *)ns_buf, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, ns_buf, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	unsigned long handle = res.x[1];
	unsigned long count = RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]) / GRANULE_SIZE;
	uintptr_t bad_pages = test_helpers_allocate_granules_aligned(count);
	size_t pool_size;
	uintptr_t pool_va = glob_data_get_sro_ctx_va(&pool_size);

	CHECK_FALSE(sro_ctx_is_idle());
	sro_ctx_reset();
	sro_ctx_init(pool_va, pool_size, glob_data_get_sro_object_count());
	CHECK_FALSE(sro_ctx_is_idle());
	host_util_set_cpuid(1U);
	expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
	*(unsigned long *)ns_buf = encode_addr_desc(bad_pages, count, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, ns_buf, 1UL, &res);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	smc_op_mem_reclaim(handle, ns_buf, ADDR_LIST_MAX_RANGES, &res);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC17: Validate PSMMU handle identity and exclusive CPU ownership.
 *
 * Public APIs tested:
 *   smc_op_continue(), smc_psmmu_activate(), smc_psmmu_deactivate(),
 *   sro_smmu_resume(), sro_smmu_yield().
 *
 * Aim:
 *   Verify rejection of malformed, mismatched, concurrently owned and stale
 *   PSMMU handles without losing the genuine operation.
 *
 * Method:
 *   After activation donation, try malformed handles and every non-PSMMU
 *   type. Attach the genuine handle on CPU 0, then attempt continuation and
 *   new operations on CPU 1. Yield on CPU 0, retry competing operations on
 *   CPU 1, complete the genuine continuation and retry its stale handle.
 *
 * Expected results:
 *   Invalid and concurrently owned continuations return RMI_ERROR_INPUT.
 *   Competing activation and deactivation return RMI_BUSY while the context
 *   is attached, then RMI_BLOCKED after yield. Genuine continuation succeeds
 *   and leaves ACTIVE state with no binding; the stale handle is rejected and
 *   the SRO system is idle.
 */
TEST(psmmu_sro_tests, object_bound_handles_validate_type_identity_and_running_ownership)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};
	unsigned long invalid[] = {
		handle | INPLACE(SRO_OBJECT_HANDLE_RES0, 1UL),
		handle & ~SRO_OBJECT_HANDLE_FLAG_BIT,
		SRO_OBJECT_HANDLE_FLAG_BIT | ns_buf |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_PSMMU),
		SRO_OBJECT_HANDLE_FLAG_BIT | host_util_get_smmu_ns_base(1U) |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_PSMMU),
		SRO_OBJECT_HANDLE_FLAG_BIT |
			INPLACE(SRO_OBJECT_HANDLE_TYPE, SRO_OBJECT_HANDLE_TYPE_PSMMU)
	};

	for (unsigned long bad : invalid) {
		smc_op_continue(bad, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	}
	for (unsigned long type = 0UL; type < BIT(SRO_OBJECT_HANDLE_TYPE_WIDTH); type++) {
		if (type == SRO_OBJECT_HANDLE_TYPE_PSMMU) {
			continue;
		}
		smc_op_continue((handle & ~MASK(SRO_OBJECT_HANDLE_TYPE)) |
				INPLACE(SRO_OBJECT_HANDLE_TYPE, type), 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	}
	CHECK_TRUE(sro_smmu_resume(handle));
	host_util_set_cpuid(1U);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	(void)memset((void *)ns_buf, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, ns_buf, &res);
	CHECK_EQUAL(RMI_BUSY, res.x[0]);
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_BUSY, res.x[0]);
	host_util_set_cpuid(0U);
	CHECK_EQUAL(handle, sro_smmu_yield());
	host_util_set_cpuid(1U);
	smc_psmmu_activate(psmmu_ptr, ns_buf, &res);
	CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_BLOCKED, res.x[0]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
}

/* A new PSMMU SRO must leave the existing binding and continuation intact. */
static void expect_psmmu_sro_conflict(unsigned long psmmu_ptr,
				     uintptr_t params, unsigned long expected)
{
	struct smc_result res = {};

	smc_psmmu_activate(psmmu_ptr, params, &res);
	CHECK_EQUAL(expected, res.x[0]);
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(expected, res.x[0]);
	smc_psmmu_st_l2_create(psmmu_ptr, 256UL, &res);
	CHECK_EQUAL(expected, res.x[0]);
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(expected, res.x[0]);
}

/*
 * TC18: Serialize all PSMMU commands through the shared L2 binding.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_psmmu_st_l2_destroy(),
 *   smc_psmmu_activate(), smc_psmmu_deactivate(), smc_op_mem_donate(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that pending L2 operations exclude all competing PSMMU commands
 *   while retaining their SID and continuation state across CPUs.
 *
 * Method:
 *   On an active PSMMU, create tables for SIDs 0 and 256. While each creation
 *   is attached, try continuation and competing commands from another CPU;
 *   yield and repeat the competing commands before completing donation.
 *   Attempt deactivation with the tables present, then destroy both tables
 *   with reclaim on another CPU and check conflicts before terminal
 *   completion.
 *
 * Expected results:
 *   A concurrently owned continuation returns RMI_ERROR_INPUT. Competing
 *   commands return RMI_BUSY while attached and RMI_BLOCKED while yielded.
 *   Saved SIDs remain correct. Deactivation with registered tables fails
 *   without leaving a binding; each L2 destroy returns its original page.
 *   Every completed L2 operation leaves the device ACTIVE and unbound, and
 *   final cleanup restores SRO idle state.
 */
TEST(psmmu_sro_tests, l2_operations_share_psmmu_binding_and_serialize)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long *list = (unsigned long *)ns_buf;
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	uintptr_t pages[2];
	struct smc_result res = {};

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		/* SID 0 and 256 occupy distinct L1 entries. */
		smc_psmmu_st_l2_create(psmmu_ptr, i * 256UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		handle = res.x[1];
		expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
		CHECK_FALSE(sro_ctx_is_idle());
		CHECK_TRUE(sro_smmu_resume(handle));
		unsigned int owner_cpu = my_cpuid();

		host_util_set_cpuid((owner_cpu + 1U) % MAX_CPUS);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		expect_psmmu_sro_conflict(psmmu_ptr, ns_buf, RMI_BUSY);
		host_util_set_cpuid(owner_cpu);
		CHECK_EQUAL(i * 256UL, sro_ctx_smmu()->sid);
		CHECK_EQUAL(handle, sro_smmu_yield());
		host_util_set_cpuid((owner_cpu + 1U) % MAX_CPUS);
		expect_psmmu_sro_conflict(psmmu_ptr, ns_buf, RMI_BLOCKED);
		pages[i] = test_helpers_allocate_granules(1U);
		CHECK_TRUE(delegate_range(pages[i], pages[i] + GRANULE_SIZE));
		list[0] = encode_addr_desc(pages[i], 1UL, RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handle, ns_buf, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	}

	/* Failed deactivation must unbind and restore ACTIVE for L2 teardown. */
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		smc_psmmu_st_l2_destroy(psmmu_ptr, i * 256UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		handle = res.x[1];
		expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
		expect_psmmu_sro_conflict(psmmu_ptr, ns_buf, RMI_BLOCKED);
		host_util_set_cpuid((my_cpuid() + 1U) % MAX_CPUS);
		smc_op_mem_reclaim(handle, ns_buf, 1UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(pages[i], RMI_ADDR_RDESC_4K_GET_ADDR(list[0]));
		expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
		expect_psmmu_sro_conflict(psmmu_ptr, ns_buf, RMI_BLOCKED);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	}
	CHECK_TRUE(sro_ctx_is_idle());
}

/* Inspect the interval between the terminal callback and generic SRO release. */
static void terminal_still_bound(unsigned long fid, struct smc_result *res)
{
	smmu_continue_handler(fid, res);
	CHECK_EQUAL(SMC_RMI_OP_CONTINUE, fid);
	CHECK_EQUAL(RMI_SUCCESS, res->x[0]);
	struct sro_smmu_object *active = sro_ctx_smmu_object();
	struct smmuv3_dev *smmu = sro_ctx_smmu()->smmu_ptr;
	unsigned int state;
	struct sro_smmu_object *object = smmuv3_psmmu_sro_lock(smmu, &state);

	CHECK_EQUAL(PSMMU_BUSY, state);
	CHECK_EQUAL(SRO_STATE_RESERVED, object->protocol.state);
	unsigned long bound = object->binding.handle_plus_one;

	smmuv3_psmmu_sro_unlock(smmu, PSMMU_BUSY);
	POINTERS_EQUAL(object, active);
	CHECK_TRUE(bound != 0UL);
}

class terminal_handler_check {
	unsigned long command;
	sro_handle_cb old;
public:
	explicit terminal_handler_check(unsigned long cmd) : command(cmd)
	{
		old = sro_install_test_handler(command, terminal_still_bound);
	}
	~terminal_handler_check()
	{
		sro_install_test_handler(command, old);
	}
};

/*
 * TC19: Publish terminal PSMMU state when the binding is released.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_psmmu_deactivate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify that a successful driver callback does not expose terminal device
 *   state before generic SRO release.
 *
 * Method:
 *   Wrap the activation and deactivation continuation handlers to inspect the
 *   owner immediately after the driver callback. Complete activation, then
 *   deactivate and reclaim its memory, checking the owner inside each wrapper
 *   and after dispatch returns.
 *
 * Expected results:
 *   After each successful driver callback, the device is still BUSY with a
 *   RESERVED protocol and nonzero binding. After generic release, the
 *   protocol is FREE and the binding is clear, with ACTIVE state after
 *   activation and INACTIVE state after deactivation.
 */
TEST(psmmu_sro_tests, terminal_state_is_published_with_binding_release)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t ns_buf = test_helpers_allocate_granules(1U);
	unsigned long handle = drive_activate_donations(psmmu_ptr, ns_buf);
	struct smc_result res = {};

	{
		terminal_handler_check check{SMC_RMI_PSMMU_ACTIVATE};

		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	}
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	smc_psmmu_deactivate(psmmu_ptr, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	smc_op_mem_reclaim(handle, ns_buf, ADDR_LIST_MAX_RANGES, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	{
		terminal_handler_check check{SMC_RMI_PSMMU_DEACTIVATE};

		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	}
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
}

/*
 * TC20: Cancel incomplete activation and retry its reclaim output.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify cancellation at each incomplete activation range boundary and
 *   retention of rollback output after page reuse.
 *
 * Method:
 *   Start activation with zero or a partial set of ranges donated. Check
 *   cancellation after an empty donation, cancel on CPU 1 and attempt
 *   cancellation again. When pages were accepted, force a reclaim copy fault,
 *   overwrite returned pages and retry one descriptor per call. Finish on CPU
 *   0 and retry the stale handle.
 *
 * Expected results:
 *   Empty donation returns ERROR_INPUT. Cancellation disables further
 *   cancellation and requests RECLAIM only when memory was accepted; repeated
 *   cancellation fails. Reclaim descriptors cover each accepted PA once
 *   despite overwritten pages. The BUSY binding persists until terminal
 *   RMI_SUCCESS restores INACTIVE and idle state, after which the stale
 *   handle is rejected.
 */
TEST(psmmu_sro_tests, cancel_activation_between_ranges_and_retry_reclaim)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	uintptr_t bad_list = test_helpers_allocate_granules(1U);
	uintptr_t params = test_helpers_allocate_granules(1U);
	struct smc_result res = {};

	(void)memset((void *)params, 0, GRANULE_SIZE);
	for (unsigned int ranges = 0U; ranges < SRO_SMMU_RANGES; ranges++) {
		/* Cancellation is possible through the two L1 pages and one CMDQ page. */
		uintptr_t pending[3];
		unsigned int remaining = 0U;

		smc_psmmu_activate(psmmu_ptr, params, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		unsigned long handle = res.x[1];

		CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		for (unsigned int i = 0U; i < ranges; i++) {
			unsigned int count = RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]) / GRANULE_SIZE;
			uintptr_t base = test_helpers_allocate_granules_aligned(count);

			CHECK_TRUE(count <= ARRAY_SIZE(pending) - remaining);
			CHECK_TRUE(delegate_range(base, base + count * GRANULE_SIZE));
			*(unsigned long *)list_pa = encode_addr_desc(base, count,
								RMI_OP_MEM_DELEGATED);
			smc_op_mem_donate(handle, list_pa, 1UL, &res);
			CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
			for (unsigned int j = 0U; j < count; j++) {
				pending[remaining++] = base + j * GRANULE_SIZE;
			}
		}
		/* An empty list must preserve the advertised cancellation contract. */
		smc_op_mem_donate(handle, list_pa, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		host_util_set_cpuid(1U);
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		CHECK_EQUAL(remaining == 0U ? RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM,
			    EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
		CHECK_FALSE(sro_ctx_is_idle());
		smc_op_cancel(handle, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
		if (remaining != 0U) {
			host_util_pas_enable(true);
			CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
			smc_op_mem_reclaim(handle, bad_list, 1UL, &res);
			host_util_pas_enable(false);
			CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
			for (unsigned int i = 0U; i < remaining; i++) {
				CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(
					tr_find_fine_granule(pending[i])));
				(void)memset((void *)pending[i], 0xa5, GRANULE_SIZE);
			}

			do {
				smc_op_mem_reclaim(handle, list_pa, 1UL, &res);
				CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
				CHECK_EQUAL(1UL, res.x[1]);
				check_reclaim_descriptor(*(unsigned long *)list_pa,
							 pending, remaining);
			} while (EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_RECLAIM);
			CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
			CHECK_EQUAL(0U, remaining);
		}
		expect_object_bound(psmmu_ptr, handle, PSMMU_BUSY);
		host_util_set_cpuid(0U);
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_idle(psmmu_ptr, PSMMU_INACTIVE);
		CHECK_TRUE(sro_ctx_is_idle());
		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	}
}

/*
 * TC21: Cancel an L2 request without deactivating the PSMMU.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_continue(), smc_psmmu_st_l2_destroy().
 *
 * Aim:
 *   Verify cancellation before any L2 page is accepted and delayed release of
 *   the device binding.
 *
 * Method:
 *   Activate the PSMMU, start L2 creation for SID 0 and issue an empty
 *   donation. Cancel, inspect the still-bound active device, continue
 *   terminal cleanup and attempt to destroy the cancelled table.
 *
 * Expected results:
 *   Empty donation returns ERROR_INPUT. Cancellation returns RMI_INCOMPLETE,
 *   requests NONE and disables cancellation, while the system remains
 *   non-idle. Terminal continuation succeeds, clears the binding and restores
 *   idle state with the device ACTIVE. L2 destruction returns
 *   RMI_ERROR_PSMMU_ST with index 1 because no table was registered.
 */
TEST(psmmu_sro_tests, cancel_l2_donation_preserves_active_device_and_releases_binding)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	unsigned long handle = drive_activate_donations(psmmu_ptr, list_pa);
	struct smc_result res = {};

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_OP_CAN_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
	handle = res.x[1];
	smc_op_mem_donate(handle, list_pa, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
	CHECK_FALSE(sro_ctx_is_idle());
	expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	CHECK_TRUE(sro_ctx_is_idle());
	CHECK_FALSE(sro_ctx_find(handle));
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	/* No table was registered for the cancelled SID. */
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(pack_return_code_level(RMI_ERROR_PSMMU_ST, 1U), res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
}

/*
 * TC22: Reject L2 operations on an inactive PSMMU without binding it.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_psmmu_st_l2_destroy().
 *
 * Aim:
 *   Verify that both L2 commands require an active device and leave no
 *   pending operation on failure.
 *
 * Method:
 *   Request L2 creation and destruction for SID 0 on the initially inactive
 *   PSMMU. Inspect device state, protocol and binding after each failure.
 *
 * Expected results:
 *   Both calls return RMI_ERROR_INPUT. The device remains INACTIVE with a
 *   FREE protocol and clear binding, and the SRO system remains idle.
 */
TEST(psmmu_sro_tests, l2_operations_reject_inactive_device)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	struct smc_result res = {};

	smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC23: Keep pending L2 operations independent across PSMMUs.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that each PSMMU can retain its own unfinished L2 creation without
 *   blocking another device.
 *
 * Method:
 *   Activate two PSMMUs and leave an L2 creation for SID 0 pending on each.
 *   Compare their handles, then donate one page and continue each operation
 *   from a different CPU.
 *
 * Expected results:
 *   The handles differ and each operation resolves to its own active PSMMU
 *   record. Each donation requests NONE and continuation succeeds, leaving
 *   both devices ACTIVE and unbound with the SRO system idle.
 */
TEST(psmmu_sro_tests, l2_operations_on_different_psmmus_are_independent)
{
	unsigned long psmmu[2];
	unsigned long handles[2];
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	struct smc_result res = {};

	for (unsigned int i = 0U; i < ARRAY_SIZE(psmmu); i++) {
		psmmu[i] = host_util_get_smmu_ns_base(i);
		unsigned long handle = drive_activate_donations(psmmu[i], list_pa);

		smc_op_continue(handle, 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		smc_psmmu_st_l2_create(psmmu[i], 0UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		handles[i] = res.x[1];
		expect_object_bound(psmmu[i], handles[i], PSMMU_ACTIVE);
	}
	CHECK_TRUE(handles[0] != handles[1]);
	for (unsigned int i = 0U; i < ARRAY_SIZE(psmmu); i++) {
		host_util_set_cpuid(i);
		uintptr_t page = test_helpers_allocate_granules(1U);

		CHECK_TRUE(delegate_range(page, page + GRANULE_SIZE));
		*(unsigned long *)list_pa = encode_addr_desc(page, 1UL, RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handles[i], list_pa, 1UL, &res);
		CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		smc_op_continue(handles[i], 0UL, &res);
		CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		expect_idle(psmmu[i], PSMMU_ACTIVE);
	}
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC24: Retry failed L2 creation rollback without disturbing an existing table.
 *
 * Public APIs tested:
 *   smc_psmmu_st_l2_create(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue(), smc_psmmu_st_l2_destroy().
 *
 * Aim:
 *   Verify retention of a failed L2 operation binding and reclaim descriptor
 *   while preserving the previously registered table.
 *
 * Method:
 *   Create an L2 table for SID 0, then donate another page for the same SID
 *   and continue into failure. Force a reclaim output fault, overwrite the
 *   returned second page and retry on CPU 1 while checking competing
 *   commands. Complete the error, then destroy the original table.
 *
 * Expected results:
 *   Duplicate creation requests RECLAIM. The copy fault returns
 *   RMI_ERROR_INPUT with zero descriptors written after delegating the second
 *   page. Competing commands remain BLOCKED, and retry returns that original
 *   address. Terminal continuation returns RMI_ERROR_PSMMU_ST with index 1
 *   because the table already exists, and clears the binding while preserving
 *   ACTIVE state. The first table remains registered and returns its own page
 *   on normal destruction; final SRO state is idle.
 */
TEST(psmmu_sro_tests, failed_l2_creation_reclaim_survives_copy_fault_and_page_reuse)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	uintptr_t bad_list = test_helpers_allocate_granules(1U);
	unsigned long *list = (unsigned long *)list_pa;
	unsigned long handle = drive_activate_donations(psmmu_ptr, list_pa);
	uintptr_t pages[2];
	struct smc_result res = {};

	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	for (unsigned int i = 0U; i < ARRAY_SIZE(pages); i++) {
		pages[i] = test_helpers_allocate_granules(1U);
		CHECK_TRUE(delegate_range(pages[i], pages[i] + GRANULE_SIZE));
		smc_psmmu_st_l2_create(psmmu_ptr, 0UL, &res);
		CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
		handle = res.x[1];
		list[0] = encode_addr_desc(pages[i], 1UL, RMI_OP_MEM_DELEGATED);
		smc_op_mem_donate(handle, list_pa, 1UL, &res);
		CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		smc_op_continue(handle, 0UL, &res);
		if (i == 0U) {
			CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
		} else {
			CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
			CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
		}
	}
	expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(bad_list, 1UL, true));
	smc_op_mem_reclaim(handle, bad_list, 1UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(pages[1])));
	(void)memset((void *)pages[1], 0xa5, GRANULE_SIZE);
	host_util_set_cpuid(1U);
	expect_psmmu_sro_conflict(psmmu_ptr, list_pa, RMI_BLOCKED);
	smc_op_mem_reclaim(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(1UL, res.x[1]);
	CHECK_EQUAL(pages[1], RMI_ADDR_RDESC_4K_GET_ADDR(list[0]));
	expect_object_bound(psmmu_ptr, handle, PSMMU_ACTIVE);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(pack_return_code_level(RMI_ERROR_PSMMU_ST, 1U), res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	/* The first table remains registered and can be destroyed normally. */
	smc_psmmu_st_l2_destroy(psmmu_ptr, 0UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	handle = res.x[1];
	smc_op_mem_reclaim(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(pages[0], RMI_ADDR_RDESC_4K_GET_ADDR(list[0]));
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
	CHECK_TRUE(sro_ctx_is_idle());
}

/*
 * TC25: Roll back a partially donated L1 stream-table range.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_mem_reclaim(),
 *   smc_op_continue().
 *
 * Aim:
 *   Verify granule ownership when a donation fails within its first range.
 *
 * Method:
 *   Offer a two-granule L1 range with only the first granule delegated.
 *   Inspect both granules before reclaim, then complete the operation.
 *
 * Expected results:
 *   The first granule returns to DELEGATED and the second stays NS.
 *   Reclaim returns zero descriptors. Continuation returns RMI_ERROR_INPUT
 *   and releases the binding with the PSMMU INACTIVE.
 */
TEST(psmmu_sro_tests, activate_rolls_back_partial_l1_range)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	uintptr_t l1 = test_helpers_allocate_granules_aligned(2U);
	struct smc_result res = {};
	unsigned long handle;

	(void)memset((void *)list_pa, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, list_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(2UL * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	handle = res.x[1];

	CHECK_TRUE(delegate_range(l1, l1 + GRANULE_SIZE));
	*(unsigned long *)list_pa = encode_addr_desc(l1, 2UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(l1)));
	CHECK_EQUAL(GRANULE_STATE_NS,
		    granule_unlocked_state(tr_find_fine_granule(l1 + GRANULE_SIZE)));

	smc_op_mem_reclaim(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(0UL, res.x[1]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
}

/*
 * TC26: Retry a rejected L1 donation on the original activation handle.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_continue().
 *
 * Aim:
 *   Verify that list validation and input-copy failures preserve the pending
 *   donation and ownership of the offered granules.
 *
 * Method:
 *   Offer one of the two requested granules, then offer the full range from
 *   an unreadable list. Restore list access and retry the same donation.
 *
 * Expected results:
 *   Both rejections return RMI_ERROR_INPUT and consume zero granules. The
 *   retry accepts both L1 pages. After the queue donations, continuation
 *   succeeds and the unbound PSMMU is ACTIVE.
 */
TEST(psmmu_sro_tests, activate_retries_rejected_l1_donation)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	uintptr_t l1 = test_helpers_allocate_granules_aligned(2U);
	unsigned long *list = (unsigned long *)list_pa;
	struct smc_result res = {};
	unsigned long handle;

	(void)memset(list, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, list_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(2UL * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	handle = res.x[1];
	CHECK_TRUE(delegate_range(l1, l1 + 2UL * GRANULE_SIZE));

	list[0] = encode_addr_desc(l1, 1UL, RMI_OP_MEM_DELEGATED);
	res = {};
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(l1)));

	list[0] = encode_addr_desc(l1, 2UL, RMI_OP_MEM_DELEGATED);
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(list_pa, 1UL, true));
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(0UL, res.x[1]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED, granule_unlocked_state(tr_find_fine_granule(l1)));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(l1 + GRANULE_SIZE)));

	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(2UL, res.x[1]);
	finish_activate_donations(handle, list_pa, res.x[2]);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_ACTIVE);
}

/*
 * TC27: Cancel activation after a rejected command-queue donation.
 *
 * Public APIs tested:
 *   smc_psmmu_activate(), smc_op_mem_donate(), smc_op_cancel(),
 *   smc_op_mem_reclaim(), smc_op_continue().
 *
 * Aim:
 *   Verify that a donation list read fault preserves the right to cancel
 *   and the record of previously accepted pages.
 *
 * Method:
 *   Donate the L1 range, then submit the CMDQ page using an unreadable
 *   list. Cancel on the original handle, reclaim and continue.
 *
 * Expected results:
 *   The failed donation returns RMI_ERROR_INPUT. The CMDQ page stays
 *   DELEGATED and reclaim returns each L1 page exactly once. Continuation
 *   returns RMI_SUCCESS and releases the binding with the PSMMU INACTIVE.
 */
TEST(psmmu_sro_tests, cancel_activation_after_rejected_cmdq_donation)
{
	unsigned long psmmu_ptr = get_psmmu_ptr();
	uintptr_t list_pa = test_helpers_allocate_granules(1U);
	unsigned long *list = (unsigned long *)list_pa;
	uintptr_t l1 = test_helpers_allocate_granules_aligned(2U);
	uintptr_t cmdq = test_helpers_allocate_granules(1U);
	uintptr_t pending[] = { l1, l1 + GRANULE_SIZE };
	unsigned int remaining = ARRAY_SIZE(pending);
	unsigned long handle;
	struct smc_result res = {};

	(void)memset(list, 0, GRANULE_SIZE);
	smc_psmmu_activate(psmmu_ptr, list_pa, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(2UL * GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	handle = res.x[1];

	CHECK_TRUE(delegate_range(l1, l1 + 2UL * GRANULE_SIZE));
	list[0] = encode_addr_desc(l1, 2UL, RMI_OP_MEM_DELEGATED);
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_DONATE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(GRANULE_SIZE, RMI_OP_DONATE_TRANSFER_SIZE(res.x[2]));
	CHECK_EQUAL(2UL, res.x[1]);

	CHECK_TRUE(delegate_range(cmdq, cmdq + GRANULE_SIZE));
	list[0] = encode_addr_desc(cmdq, 1UL, RMI_OP_MEM_DELEGATED);
	host_util_pas_enable(true);
	CHECK_TRUE(host_util_pas_set(list_pa, 1UL, true));
	smc_op_mem_donate(handle, list_pa, 1UL, &res);
	host_util_pas_enable(false);
	CHECK_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
		    granule_unlocked_state(tr_find_fine_granule(cmdq)));

	smc_op_cancel(handle, &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_RECLAIM, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_EQUAL(RMI_OP_CANNOT_CANCEL, EXTRACT(RMI_OP_CAN_CANCEL_BIT, res.x[0]));
	smc_op_mem_reclaim(handle, list_pa, ARRAY_SIZE(pending), &res);
	CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
	CHECK_EQUAL(RMI_OP_MEM_REQ_NONE, EXTRACT(RMI_OP_MEM_REQ, res.x[0]));
	CHECK_TRUE(res.x[1] <= ARRAY_SIZE(pending));
	for (unsigned long i = 0UL; i < res.x[1]; i++) {
		check_reclaim_descriptor(list[i], pending, remaining);
	}
	CHECK_EQUAL(0U, remaining);
	smc_op_continue(handle, 0UL, &res);
	CHECK_EQUAL(RMI_SUCCESS, res.x[0]);
	expect_idle(psmmu_ptr, PSMMU_INACTIVE);
}
