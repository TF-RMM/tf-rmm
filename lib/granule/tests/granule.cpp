/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>

extern "C" {
#include <buffer.h>
#include <cpuid.h>
#include <dev_granule.h>
#include <granule.h>	/* Interface to exercise */
#include <host_harness.h>
#include <host_utils.h>
#include <status.h>
#include <stdlib.h>
#include <string.h>
#include <test_helpers.h>
#include <tracking_region_lock.h>
#include <tracking_region_pvt.h>
#include <utils_def.h>
}

#define SHORTS_EQUAL(expected, actual)	\
	LONGS_EQUAL((expected) & 0xffff, (actual) & 0xffff)

/* Function to get a random granule index in the range [1, NR_GRANULES - 2] */
static inline unsigned int get_rand_granule_idx(void)
{
	return (unsigned int)test_helpers_get_rand_in_range(1UL,
					test_helpers_get_nr_granules() - 2U);
}

/* Function to get the index of the last granule in the system */
static inline unsigned int get_last_granule_idx(void)
{
	return test_helpers_get_nr_granules() - 1U;
}

/*
 * Function to get a random address within the granules range.
 * The address will be aligned to granule size.
 */
static inline unsigned long get_rand_granule_addr(void)
{
	unsigned long addr;
	int random_granule = get_rand_granule_idx();

	addr = (unsigned long)(random_granule * GRANULE_SIZE)
						+ host_util_get_granule_base();

	return addr;
}

/*
 * Function to generate an invalid granule address outside the valid range.
 * The address will be aligned to GRANULE_SIZE.
 *
 * If the address cannot be generated, the function will return false.
 */
static bool get_out_of_range_granule(unsigned long *addr, bool higher_range)
{
	if (addr == NULL) {
		return false;
	}

	if (higher_range == true) {
		*addr = (test_helpers_get_rand_in_range(
					test_helpers_get_nr_granules(),
					(test_helpers_get_nr_granules() + 10)) *
								GRANULE_SIZE);
		*addr += host_util_get_granule_base();
	} else {
		unsigned int granules_below;

		granules_below =
			(unsigned int)(host_util_get_granule_base() / GRANULE_SIZE);

		if (granules_below == 0) {
			return false;
		}

		*addr = host_util_get_granule_base();
		*addr -= (granules_below == 1U ?
			    GRANULE_SIZE :
			    GRANULE_SIZE * test_helpers_get_rand_in_range(1UL,
							granules_below - 1U));
	}

	return true;
}

/* Function to set granule refcount field */
static void granule_set_refcount(struct granule *granule, unsigned short val)
{
	assert(val <= REFCOUNT_MAX);
	granule->descriptor &= ~(unsigned short)MASK(GRN_REFCOUNT);
	granule->descriptor |= val;
}


TEST_GROUP(granule) {

	TEST_SETUP()
	{
		test_helpers_init();

		/* Enable the platform with support for multiple PEs */
		test_helpers_rmm_start(true);

		/* Make sure current cpu id is 0 (primary processor) */
		host_util_set_cpuid(0U);

		test_helpers_expect_assert_fail(false);
	}

	TEST_TEARDOWN()
	{
		/*
		 * Unregister any existing callback that might
		 * have been installed
		 */
		(void)test_helpers_unregister_cb(CB_BUFFER_MAP);
		(void)test_helpers_unregister_cb(CB_BUFFER_UNMAP);
		(void)test_helpers_unregister_cb(CB_BUFFER_VA_TO_SLOT);
	}
};

/*
 * TC1: Resolve physical addresses to fine granules.
 *
 * Public APIs tested:
 *   tr_addr_to_granule(), tr_granule_addr().
 *
 * Aim:
 *   Verify address conversion at the conventional memory boundaries and an
 *   interior granule.
 *
 * Method:
 *   Convert the first, a random interior and the last aligned granule
 *   address. Compare each descriptor with the fine lookup result and convert
 *   it back to a physical address.
 *
 * Expected results:
 *   Each conversion returns the expected descriptor, and the reverse
 *   conversion returns the original address.
 */
TEST(granule, addr_to_granule_TC1)
{
	struct granule *granule;
	struct granule *expected_granule;
	unsigned int granule_indexes[3] = {0U,
					   get_rand_granule_idx(),
					   get_last_granule_idx()};
	unsigned long addr;

	for (unsigned int i = 0U; i < 3; i++) {
		/* Calculated the expected PA for the granule */
		addr = (granule_indexes[i] * GRANULE_SIZE) +
						host_util_get_granule_base();
		granule = tr_addr_to_granule(addr);
		expected_granule = tr_find_fine_granule(addr);
		POINTERS_EQUAL(expected_granule, granule);
		UNSIGNED_LONGS_EQUAL(addr, tr_granule_addr(granule));
	}
}

/*
 * TC2: Reject a zero address in direct granule conversion.
 *
 * Public APIs tested:
 *   tr_addr_to_granule().
 *
 * Aim:
 *   Verify that direct conversion rejects a zero physical address.
 *
 * Method:
 *   Enable assertion checking and call tr_addr_to_granule() with NULL cast to
 *   unsigned long.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, addr_to_granule_TC2)
{
	test_helpers_expect_assert_fail(true);
	(void)tr_addr_to_granule((unsigned long)NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC3: Reject an unaligned physical address in direct conversion.
 *
 * Public APIs tested:
 *   tr_addr_to_granule().
 *
 * Aim:
 *   Verify that direct address conversion requires granule alignment.
 *
 * Method:
 *   Add a nonzero offset smaller than GRANULE_SIZE to a valid aligned address
 *   and call tr_addr_to_granule() with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, addr_to_granule_TC3)
{
	unsigned long addr = get_rand_granule_addr();

	addr += test_helpers_get_rand_in_range(1UL, GRANULE_SIZE - 2U);

	test_helpers_expect_assert_fail(true);
	(void)tr_addr_to_granule(addr);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC4: Reject direct conversion below conventional memory.
 *
 * Public APIs tested:
 *   tr_addr_to_granule().
 *
 * Aim:
 *   Verify that direct conversion rejects an address below the supported
 *   memory range.
 *
 * Method:
 *   Generate an aligned address below conventional memory and call
 *   tr_addr_to_granule() with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, addr_to_granule_TC4)
{
	unsigned long addr = 0;

	/* Check an address below the valid range */
	(void)get_out_of_range_granule(&addr, false);
	test_helpers_expect_assert_fail(true);
	(void)tr_addr_to_granule(addr);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC5: Reject direct conversion above conventional memory.
 *
 * Public APIs tested:
 *   tr_addr_to_granule().
 *
 * Aim:
 *   Verify that direct conversion rejects an address beyond the supported
 *   memory range.
 *
 * Method:
 *   Generate an aligned address above conventional memory and call
 *   tr_addr_to_granule() with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, addr_to_granule_TC5)
{
	unsigned long addr;

	/* Check an address over the valid range */
	(void)get_out_of_range_granule(&addr, true);
	test_helpers_expect_assert_fail(true);
	(void)tr_addr_to_granule(addr);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC6: Resolve a device granule and its coherency type.
 *
 * Public APIs tested:
 *   tr_addr_to_dev_granule(), tr_dev_granule_addr().
 *
 * Aim:
 *   Verify descriptor lookup and reverse address conversion for device
 *   memory.
 *
 * Method:
 *   Look up the first device granule with the output type initially set to
 *   coherent, then convert the returned descriptor back to its physical
 *   address.
 *
 * Expected results:
 *   Lookup returns a non-NULL descriptor and DEV_MEM_NON_COHERENT. Reverse
 *   conversion returns the original device address.
 */
TEST(granule, device_lookup_valid)
{
	unsigned long addr = host_util_get_dev_granule_base();
	enum dev_coh_type type = DEV_MEM_COHERENT;
	struct dev_granule *g = tr_addr_to_dev_granule(addr, &type);

	CHECK(g != NULL);
	LONGS_EQUAL(DEV_MEM_NON_COHERENT, type);
	UNSIGNED_LONGS_EQUAL(addr, tr_dev_granule_addr(g, type));
}

/*
 * TC7: Reject conventional memory in device lookup.
 *
 * Public APIs tested:
 *   tr_addr_to_dev_granule().
 *
 * Aim:
 *   Verify that device lookup rejects an address from a conventional memory
 *   bank.
 *
 * Method:
 *   Call tr_addr_to_dev_granule() with the aligned conventional memory base
 *   and assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, device_lookup_invalid)
{
	enum dev_coh_type type = DEV_MEM_COHERENT;

	test_helpers_expect_assert_fail(true);
	(void)tr_addr_to_dev_granule(host_util_get_granule_base(), &type);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC8: Stop a fine-granule run at a state mismatch.
 *
 * Public APIs tested:
 *   tr_find_lock_fine_granule_run().
 *
 * Aim:
 *   Verify that a run locks only its matching prefix and rejects a mismatched
 *   first granule.
 *
 * Method:
 *   Place a DELEGATED granule after two NS granules within one tracking
 *   region. Request an NS run across all three, release the returned prefix
 *   and retry starting at the DELEGATED granule.
 *
 * Expected results:
 *   The first lookup returns RMI_SUCCESS with two locked granules and leaves
 *   the boundary unlocked. The retry returns RMI_ERROR_INPUT with count zero
 *   and the boundary still unlocked.
 */
TEST(granule, fine_run_state_boundary)
{
	unsigned long addr = round_up(host_util_get_granule_base(),
				      tracking_region_get_size());
	struct granule *boundary = tr_addr_to_granule(addr + (2UL * GRANULE_SIZE));
	unsigned long count;
	unsigned long ret;

	granule_lock(boundary, GRANULE_STATE_NS);
	granule_unlock_transition(boundary, GRANULE_STATE_DELEGATED);
	ret = tr_find_lock_fine_granule_run(addr, addr + (3UL * GRANULE_SIZE),
					  GRANULE_STATE_NS, &count);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, ret);
	UNSIGNED_LONGS_EQUAL(2UL, count);
	CHECK_FALSE(LOCKED(boundary));
	for (unsigned long i = 0UL; i < count; i++) {
		struct granule *g = tr_addr_to_granule(addr + (i * GRANULE_SIZE));

		CHECK(LOCKED(g));
		granule_unlock(g);
	}

	ret = tr_find_lock_fine_granule_run(addr + (2UL * GRANULE_SIZE),
					  addr + (3UL * GRANULE_SIZE),
					  GRANULE_STATE_NS, &count);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, ret);
	UNSIGNED_LONGS_EQUAL(0UL, count);
	CHECK_FALSE(LOCKED(boundary));
	granule_lock(boundary, GRANULE_STATE_DELEGATED);
	granule_unlock_transition(boundary, GRANULE_STATE_NS);
}

/*
 * TC9: Stop a device-granule run at a state mismatch.
 *
 * Public APIs tested:
 *   tr_find_lock_fine_dev_granule_run().
 *
 * Aim:
 *   Verify prefix locking and coherency reporting for a device run that
 *   reaches a mismatched state.
 *
 * Method:
 *   Place a DELEGATED device granule after two NS device granules within one
 *   region. Request an NS run across all three, release the returned prefix
 *   and retry from the boundary.
 *
 * Expected results:
 *   The first lookup returns RMI_SUCCESS, count two and DEV_MEM_NON_COHERENT,
 *   leaving the boundary unlocked. The retry returns RMI_ERROR_INPUT with
 *   count zero and no boundary lock.
 */
TEST(granule, fine_device_run_state_boundary)
{
	unsigned long addr = host_util_get_dev_granule_base();
	unsigned long region_top = round_up(addr + GRANULE_SIZE,
					    tracking_region_get_size());
	enum dev_coh_type type;
	struct dev_granule *boundary;
	unsigned long count;
	unsigned long ret;

	/* Keep all three pages in one region without skipping the small bank. */
	if ((region_top - addr) < (3UL * GRANULE_SIZE)) {
		addr = region_top;
	}
	boundary = tr_addr_to_dev_granule(addr + (2UL * GRANULE_SIZE), &type);
	CHECK(boundary != NULL);
	dev_granule_lock(boundary, DEV_GRANULE_STATE_NS);
	dev_granule_unlock_transition(boundary, DEV_GRANULE_STATE_DELEGATED);
	ret = tr_find_lock_fine_dev_granule_run(addr, addr + (3UL * GRANULE_SIZE),
					      DEV_GRANULE_STATE_NS, &type, &count);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, ret);
	UNSIGNED_LONGS_EQUAL(2UL, count);
	LONGS_EQUAL(DEV_MEM_NON_COHERENT, type);
	CHECK_FALSE(DEV_LOCKED(boundary));
	for (unsigned long i = 0UL; i < count; i++) {
		struct dev_granule *g = tr_addr_to_dev_granule(
						addr + (i * GRANULE_SIZE), &type);

		CHECK(DEV_LOCKED(g));
		dev_granule_unlock(g);
	}

	ret = tr_find_lock_fine_dev_granule_run(addr + (2UL * GRANULE_SIZE),
					      addr + (3UL * GRANULE_SIZE),
					      DEV_GRANULE_STATE_NS, &type, &count);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, ret);
	UNSIGNED_LONGS_EQUAL(0UL, count);
	CHECK_FALSE(DEV_LOCKED(boundary));
	dev_granule_lock(boundary, DEV_GRANULE_STATE_DELEGATED);
	dev_granule_unlock_transition(boundary, DEV_GRANULE_STATE_NS);
}

/*
 * TC10: Acquire one atomic granule reference.
 *
 * Public APIs tested:
 *   atomic_granule_get().
 *
 * Aim:
 *   Verify that acquiring a reference increments a zero reference count
 *   without changing the granule state.
 *
 * Method:
 *   Hold the bitlock of a fresh granule, acquire one atomic reference,
 *   inspect the count and release the bitlock.
 *
 * Expected results:
 *   The reference count becomes one. The granule remains in NS state and is
 *   unlocked after bitlock release.
 */
TEST(granule, atomic_granule_get_TC1)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);

	granule_bitlock_acquire(granule);

	atomic_granule_get(granule);

	SHORTS_EQUAL(1U, granule_refcount_read(granule));

	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC11: Reject a NULL pointer in atomic_granule_get().
 *
 * Public APIs tested:
 *   atomic_granule_get().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call atomic_granule_get(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, atomic_granule_get_TC2)
{
	test_helpers_expect_assert_fail(true);
	atomic_granule_get(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC12: Release the sole atomic granule reference.
 *
 * Public APIs tested:
 *   atomic_granule_get(), atomic_granule_put().
 *
 * Aim:
 *   Verify that releasing a single acquired reference restores a zero count.
 *
 * Method:
 *   Hold a fresh granule bitlock, acquire one reference and release it with
 *   atomic_granule_put(). Inspect the count and release the bitlock.
 *
 * Expected results:
 *   The reference count returns to zero. The granule remains in NS state and
 *   is unlocked after bitlock release.
 */
TEST(granule, atomic_granule_put_TC1)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);

	granule_bitlock_acquire(granule);

	atomic_granule_get(granule);
	atomic_granule_put(granule);

	SHORTS_EQUAL(0U, granule_refcount_read(granule));

	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC13: Release one of several atomic granule references.
 *
 * Public APIs tested:
 *   atomic_granule_get(), atomic_granule_put().
 *
 * Aim:
 *   Verify that one atomic release removes exactly one reference.
 *
 * Method:
 *   Hold a fresh granule bitlock, acquire a random number N of references
 *   from 10 to REFCOUNT_MAX and release one with atomic_granule_put().
 *
 * Expected results:
 *   The reference count is N - 1. The granule remains in NS state and is
 *   unlocked after bitlock release.
 */
TEST(granule, atomic_granule_put_TC2)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned int get_count;

	granule_bitlock_acquire(granule);

	get_count = (unsigned int)test_helpers_get_rand_in_range(10UL, REFCOUNT_MAX);
	for (unsigned int i = 0; i < get_count; i++) {
		atomic_granule_get(granule);
	}

	atomic_granule_put(granule);

	SHORTS_EQUAL((get_count - 1U), granule_refcount_read(granule));

	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC14: Reject a NULL pointer in atomic_granule_put().
 *
 * Public APIs tested:
 *   atomic_granule_put().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call atomic_granule_put(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, atomic_granule_put_TC3)
{
	test_helpers_expect_assert_fail(true);
	atomic_granule_put(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC15: Release the sole reference with the release variant.
 *
 * Public APIs tested:
 *   atomic_granule_get(), atomic_granule_put_release().
 *
 * Aim:
 *   Verify that the release variant restores a zero count after one reference
 *   is acquired.
 *
 * Method:
 *   Hold a fresh granule bitlock, acquire one reference and release it with
 *   atomic_granule_put_release(). Inspect the count and release the bitlock.
 *
 * Expected results:
 *   The reference count returns to zero. The granule remains in NS state and
 *   is unlocked after bitlock release.
 */
TEST(granule, atomic_granule_put_release_TC1)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);

	granule_bitlock_acquire(granule);

	atomic_granule_get(granule);
	atomic_granule_put_release(granule);

	SHORTS_EQUAL(0U, granule_refcount_read(granule));

	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC16: Release one of several references with the release variant.
 *
 * Public APIs tested:
 *   atomic_granule_get(), atomic_granule_put_release().
 *
 * Aim:
 *   Verify that the release variant removes exactly one reference.
 *
 * Method:
 *   Hold a fresh granule bitlock, acquire a random number N of references
 *   from 10 to REFCOUNT_MAX and release one with
 *   atomic_granule_put_release().
 *
 * Expected results:
 *   The reference count is N - 1. The granule remains in NS state and is
 *   unlocked after bitlock release.
 */
TEST(granule, atomic_granule_put_release_TC2)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned int get_count;

	granule_bitlock_acquire(granule);

	get_count = (unsigned short)test_helpers_get_rand_in_range(10UL, REFCOUNT_MAX);
	for (unsigned int i = 0U; i < get_count; i++) {
		atomic_granule_get(granule);
	}
	atomic_granule_put_release(granule);

	SHORTS_EQUAL((get_count - 1U), granule_refcount_read(granule));

	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC17: Reject reference-count underflow in the release variant.
 *
 * Public APIs tested:
 *   atomic_granule_put_release().
 *
 * Aim:
 *   Verify that releasing a zero reference count is detected.
 *
 * Method:
 *   Call atomic_granule_put_release() on a fresh granule whose reference
 *   count is zero, with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, atomic_granule_put_release_TC3)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);

	test_helpers_expect_assert_fail(true);
	atomic_granule_put_release(granule);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC18: Reject a NULL pointer in atomic_granule_put_release().
 *
 * Public APIs tested:
 *   atomic_granule_put_release().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call atomic_granule_put_release(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, atomic_granule_put_release_TC4)
{
	test_helpers_expect_assert_fail(true);
	atomic_granule_put_release(NULL);
	test_helpers_fail_if_no_assert_failed();
}


/*
 * TC19: Convert valid fine-granule descriptors to physical addresses.
 *
 * Public APIs tested:
 *   tr_granule_addr().
 *
 * Aim:
 *   Verify reverse address conversion at the memory boundaries and an
 *   interior granule.
 *
 * Method:
 *   Obtain descriptors for the first, a random interior and the last
 *   conventional granule. Convert each descriptor back to its physical
 *   address and inspect its state and lock.
 *
 * Expected results:
 *   Each address matches the value calculated from its granule index. Every
 *   descriptor remains unlocked and in NS state.
 */
TEST(granule, granule_addr_TC1)
{
	struct granule *granule;
	unsigned int granule_indexes[3] = {0U,
					   get_rand_granule_idx(),
					   get_last_granule_idx()};
	unsigned long expected_address;
	unsigned long addr;

	for (unsigned int i = 0U; i < 3U; i++) {
		expected_address = (granule_indexes[i] * GRANULE_SIZE) +
						host_util_get_granule_base();
		granule = tr_addr_to_granule(expected_address);
		addr = tr_granule_addr(granule);
		POINTERS_EQUAL(expected_address, addr);

		/*
		 * Verify that not other parameters of the granule
		 * are altered
		 */
		CHECK_EQUAL(0U, granule_unlocked_state(granule));
		CHECK_FALSE(is_granule_locked(granule));
	}
}

/*
 * TC20: Reject a NULL pointer in tr_granule_addr().
 *
 * Public APIs tested:
 *   tr_granule_addr().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call tr_granule_addr(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_addr_TC2)
{
	test_helpers_expect_assert_fail(true);
	(void)tr_granule_addr(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC21: Reject a descriptor beyond the granule metadata range.
 *
 * Public APIs tested:
 *   tr_granule_addr().
 *
 * Aim:
 *   Verify that reverse conversion rejects a descriptor past the final
 *   granule.
 *
 * Method:
 *   Advance the last valid granule descriptor by one entry and call
 *   tr_granule_addr() with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_addr_TC3)
{
	struct granule *granule;
	unsigned long addr;

	addr = host_util_get_granule_base() +
		((unsigned long)get_last_granule_idx() * GRANULE_SIZE);
	granule = tr_addr_to_granule(addr) + 1U;
	test_helpers_expect_assert_fail(true);
	(void)tr_granule_addr(granule);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC22: Reject a descriptor below the granule metadata range.
 *
 * Public APIs tested:
 *   tr_granule_addr().
 *
 * Aim:
 *   Verify that reverse conversion rejects a descriptor before the first
 *   granule.
 *
 * Method:
 *   Subtract one entry from the granule metadata base and call
 *   tr_granule_addr() with assertion checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_addr_TC4)
{
	struct granule *granule;

	granule = test_helpers_granule_struct_base() - 1U;
	test_helpers_expect_assert_fail(true);
	(void)tr_granule_addr(granule);
	test_helpers_fail_if_no_assert_failed();

}

/*
 * TC23: Reject a pointer inside a granule metadata entry.
 *
 * Public APIs tested:
 *   tr_granule_addr().
 *
 * Aim:
 *   Verify that reverse conversion requires a pointer at a descriptor
 *   boundary.
 *
 * Method:
 *   Offset the granule metadata base by a random byte count from one to
 *   sizeof(struct granule) - 1 and call tr_granule_addr() with assertion
 *   checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_addr_TC5)
{
	uintptr_t granule;

	granule = (uintptr_t)test_helpers_granule_struct_base();
	granule += test_helpers_get_rand_in_range(1UL,
					sizeof(struct granule) - 1U);
	test_helpers_expect_assert_fail(true);
	(void)tr_granule_addr((struct granule *)granule);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC24: Read the stored granule reference count.
 *
 * Public APIs tested:
 *   granule_refcount_read().
 *
 * Aim:
 *   Verify that a reference-count read returns the stored descriptor value.
 *
 * Method:
 *   Set a fresh granule reference count to a random value from one to
 *   REFCOUNT_MAX, read it and inspect the granule state and lock.
 *
 * Expected results:
 *   The read returns the stored count. The granule remains unlocked and in NS
 *   state.
 */
TEST(granule, granule_refcount_read_TC1)
{
	struct granule *granule;
	unsigned long addr = get_rand_granule_addr();
	unsigned short val =
		(unsigned short)test_helpers_get_rand_in_range(1UL, REFCOUNT_MAX);
	unsigned short read_val;

	granule = tr_addr_to_granule(addr);

	/* Set the refcount */
	granule_set_refcount(granule, val);

	/* Read the value */
	read_val = granule_refcount_read(granule);
	CHECK_EQUAL(val, read_val);

	/* Verify that not other parameters of the granule are altered */
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
	CHECK_FALSE(is_granule_locked(granule));
}

/*
 * TC25: Reject a NULL pointer in granule_refcount_read().
 *
 * Public APIs tested:
 *   granule_refcount_read().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call granule_refcount_read(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_refcount_read_TC2)
{
	test_helpers_expect_assert_fail(true);

	/* Read the value */
	(void)granule_refcount_read(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC26: Read the reference count with the acquire variant.
 *
 * Public APIs tested:
 *   granule_refcount_read_acquire().
 *
 * Aim:
 *   Verify that the acquire variant returns the stored reference count.
 *
 * Method:
 *   Hold a fresh granule bitlock, set a random count from 10 to REFCOUNT_MAX
 *   and read it with granule_refcount_read_acquire(). Release the bitlock and
 *   inspect the state.
 *
 * Expected results:
 *   The read returns the stored count. The granule remains in NS state and is
 *   unlocked after bitlock release.
 */
TEST(granule, granule_refcount_read_acquire_TC1)
{
	struct granule *granule;
	unsigned long addr = get_rand_granule_addr();
	unsigned short val =
		(unsigned short)test_helpers_get_rand_in_range(10UL, REFCOUNT_MAX);
	unsigned short read_val;

	granule = tr_addr_to_granule(addr);

	/* Lock the granule */
	granule_bitlock_acquire(granule);

	/* Set the refcount */
	granule_set_refcount(granule, val);

	/* Read the value */
	read_val = granule_refcount_read_acquire(granule);
	CHECK_EQUAL(val, read_val);

	/* Unlock the granule */
	granule_bitlock_release(granule);

	/* Verify that not other parameters of the granule are altered */
	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(0U, granule_unlocked_state(granule));
}

/*
 * TC27: Reject a NULL pointer in granule_refcount_read_acquire().
 *
 * Public APIs tested:
 *   granule_refcount_read_acquire().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call granule_refcount_read_acquire(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_refcount_read_acquire_TC2)
{
	test_helpers_expect_assert_fail(true);

	/* Read the value */
	(void)granule_refcount_read_acquire(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC28: Find fine-granule descriptors for valid addresses.
 *
 * Public APIs tested:
 *   tr_find_fine_granule().
 *
 * Aim:
 *   Verify non-locking lookup at the conventional memory boundaries and an
 *   interior granule.
 *
 * Method:
 *   Look up the first, a random interior and the last aligned granule
 *   address. Compare each result with direct address conversion and inspect
 *   its state and lock.
 *
 * Expected results:
 *   Each lookup returns the expected descriptor, still unlocked and in NS
 *   state.
 */
TEST(granule, find_granule_TC1)
{
	struct granule *expected_granule;
	unsigned int granule_indexes[3] = {0U,
					   get_rand_granule_idx(),
					   get_last_granule_idx()};
	unsigned long address;
	struct granule *granule;

	for (unsigned int i = 0U; i < 3U; i++) {
		address = (granule_indexes[i] * GRANULE_SIZE) +
						host_util_get_granule_base();
		expected_granule = tr_addr_to_granule(address);
		granule = tr_find_fine_granule(address);
		POINTERS_EQUAL(expected_granule, granule);

		/*
		 * Verify that not other parameters of the granule are altered
		 */
		CHECK_TEXT(granule_unlocked_state(granule) == 0U, "Invalid granule state");
		CHECK_TEXT(!is_granule_locked(granule), "Invalid granule lock status");
	}
}

/*
 * TC29: Reject an unaligned address in fine-granule lookup.
 *
 * Public APIs tested:
 *   tr_find_fine_granule().
 *
 * Aim:
 *   Verify that non-locking lookup rejects a physical address without granule
 *   alignment.
 *
 * Method:
 *   Offset a valid address by a nonzero amount smaller than GRANULE_SIZE and
 *   call tr_find_fine_granule().
 *
 * Expected results:
 *   Lookup returns NULL.
 */
TEST(granule, find_granule_TC2)
{
	unsigned long address;
	struct granule *granule;

	address = get_rand_granule_addr();
	address += test_helpers_get_rand_in_range(1UL, GRANULE_SIZE - 1U);

	granule = tr_find_fine_granule(address);
	POINTERS_EQUAL(NULL, granule);
}

/*
 * TC30: Reject addresses outside conventional memory in fine lookup.
 *
 * Public APIs tested:
 *   tr_find_fine_granule().
 *
 * Aim:
 *   Verify that non-locking lookup rejects addresses outside supported
 *   memory.
 *
 * Method:
 *   Look up an aligned address above the memory range and, where one can be
 *   generated, an aligned address below it.
 *
 * Expected results:
 *   Every out-of-range lookup returns NULL.
 */
TEST(granule, find_granule_TC3)
{
	unsigned long address;
	struct granule *granule;

	(void)get_out_of_range_granule(&address, true);
	granule = tr_find_fine_granule(address);

	POINTERS_EQUAL(NULL, granule);

	/* Try the lower boundary as well */
	if (get_out_of_range_granule(&address, false) == true) {
		granule = tr_find_fine_granule(address);
		POINTERS_EQUAL(NULL, granule);
	}
}

/*
 * TC31: Find and lock two distinct fine granules.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify paired lookup for two valid NS granules.
 *
 * Method:
 *   Choose two distinct random granule addresses, request both in NS state
 *   and compare the returned descriptors with direct address conversion.
 *
 * Expected results:
 *   Lookup returns RMI_SUCCESS and the expected non-NULL descriptors. Both
 *   granules are locked and remain in NS state.
 */
TEST(granule, find_lock_two_granules_TC1)
{
	unsigned long g1_index, g2_index;
	struct granule *exp_g1, *exp_g2;
	struct granule *g1, *g2;
	unsigned long addr1, addr2;
	unsigned long retval;

	/* Get random indexes for the granules */
	do {
		g1_index = test_helpers_get_rand_in_range(1UL,
					test_helpers_get_nr_granules() - 1);
		g2_index = test_helpers_get_rand_in_range(1,
					test_helpers_get_nr_granules() - 1);
	} while (g1_index == g2_index);

	/* Get the expected PA for the corresponding granules */
	addr1 = (g1_index * GRANULE_SIZE) + host_util_get_granule_base();
	addr2 = (g2_index * GRANULE_SIZE) + host_util_get_granule_base();
	exp_g1 = tr_addr_to_granule(addr1);
	exp_g2 = tr_addr_to_granule(addr2);

	g1 = NULL;
	g2 = NULL;

	/* Lock the granules */
	retval = tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_NS, &g1,
					addr2, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, retval);
	CHECK_FALSE(g1 == NULL);
	CHECK_FALSE(g2 == NULL);
	POINTERS_EQUAL(exp_g1, g1);
	POINTERS_EQUAL(exp_g2, g2);
	CHECK_TRUE(is_granule_locked(g1));
	CHECK_TRUE(is_granule_locked(g2));
	CHECK_EQUAL(GRANULE_STATE_NS, granule_get_state(g1));
	CHECK_EQUAL(GRANULE_STATE_NS, granule_get_state(g2));
}

/*
 * TC32: Reject duplicate addresses in paired lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify that paired lookup requires two distinct physical addresses.
 *
 * Method:
 *   Pass the same valid NS granule address for both inputs, with both output
 *   pointers initially NULL.
 *
 * Expected results:
 *   Lookup returns RMI_ERROR_INPUT and leaves both outputs NULL.
 */
TEST(granule, find_lock_two_granules_TC2)
{
	struct granule *g1, *g2;
	unsigned long addr;
	unsigned long retval;

	addr = get_rand_granule_addr();
	g1 = NULL;
	g2 = NULL;

	/* Lock the granules */
	retval = tr_find_lock_two_fine_granules(addr, GRANULE_STATE_NS, &g1,
					addr, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

	/* Check that the granule address are the same as before calling */
	POINTERS_EQUAL(NULL, g1);
	POINTERS_EQUAL(NULL, g2);
}

/*
 * TC33: Reject an unaligned address in either paired-lookup input.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify alignment validation for both addresses in a paired lookup.
 *
 * Method:
 *   Choose two distinct valid addresses and misalign one by less than
 *   GRANULE_SIZE. Attempt lookup with the unaligned address first and then
 *   second.
 *
 * Expected results:
 *   Both calls return RMI_ERROR_INPUT and leave both output pointers NULL.
 */
TEST(granule, find_lock_two_granules_TC3)
{
	struct granule *g1, *g2;
	unsigned long addr1, addr2, tmp_addr;
	unsigned long retval;

	/* Get random PAs for two different granules */
	do {
		addr1 = get_rand_granule_addr();
		addr2 = get_rand_granule_addr();
	} while (addr1 == addr2);

	g1 = NULL;
	g2 = NULL;

	/* Get a misaligned address */
	tmp_addr = addr2 + test_helpers_get_rand_in_range(1UL, GRANULE_SIZE - 1);

	retval = tr_find_lock_two_fine_granules(tmp_addr, GRANULE_STATE_NS, &g1,
					addr1, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

	/* Check that the granule address are the same as before calling */
	POINTERS_EQUAL(NULL, g1);
	POINTERS_EQUAL(NULL, g2);

	retval = tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_NS, &g1,
					tmp_addr, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

	/* Check that the granule address are the same as before calling */
	POINTERS_EQUAL(NULL, g1);
	POINTERS_EQUAL(NULL, g2);
}

/*
 * TC34: Reject an out-of-range address in either paired-lookup input.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify range validation for both addresses in a paired lookup.
 *
 * Method:
 *   Pair a valid granule address with an aligned address above conventional
 *   memory and, where available, below it. Repeat with the out-of-range
 *   address in each argument position.
 *
 * Expected results:
 *   Every call returns RMI_ERROR_INPUT and leaves both output pointers NULL.
 */
TEST(granule, find_lock_two_granules_TC4)
{
	struct granule *g1, *g2;
	unsigned long addr1, addr2, tmp_addr;
	unsigned long retval;

	/* Get random PAs for two different granules */
	do {
		addr1 = get_rand_granule_addr();
		addr2 = get_rand_granule_addr();
	} while (addr1 == addr2);

	g1 = NULL;
	g2 = NULL;

	(void)get_out_of_range_granule(&tmp_addr, true);
	retval = tr_find_lock_two_fine_granules(tmp_addr, GRANULE_STATE_NS, &g1,
					addr2, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

	/* Check that the granule address are the same as before calling */
	POINTERS_EQUAL(NULL, g1);
	POINTERS_EQUAL(NULL, g2);

	/* Try the lower boundary as well if possible */
	if (get_out_of_range_granule(&tmp_addr, false) == true) {
		retval = tr_find_lock_two_fine_granules(tmp_addr, GRANULE_STATE_NS,
					&g1, addr2, GRANULE_STATE_NS, &g2);

		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

		/* Check that the granule address are the same as before calling */
		POINTERS_EQUAL(NULL, g1);
		POINTERS_EQUAL(NULL, g2);
	}

	(void)get_out_of_range_granule(&tmp_addr, true);
	retval = tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_NS, &g1,
					tmp_addr, GRANULE_STATE_NS, &g2);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

	/* Check that the granule address are the same as before calling */
	POINTERS_EQUAL(NULL, g1);
	POINTERS_EQUAL(NULL, g2);

	/* Try the lower boundary as well if possible */
	if (get_out_of_range_granule(&tmp_addr, false) == true) {

		retval = tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_NS, &g1,
					tmp_addr, GRANULE_STATE_NS, &g2);

		UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

		/* Check that the granule address are the same as before calling */
		POINTERS_EQUAL(NULL, g1);
		POINTERS_EQUAL(NULL, g2);
	}
}

/*
 * TC35: Reject mismatched expected states in paired lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify that both granules must match their requested states.
 *
 * Method:
 *   Choose two distinct NS granules. Iterate every pair of defined expected
 *   states except the NS/NS pair and request both granules.
 *
 * Expected results:
 *   Every mismatched pair returns RMI_ERROR_INPUT and leaves both output
 *   pointers NULL.
 */
TEST(granule, find_lock_two_granules_TC5)
{
	struct granule *g1, *g2;
	unsigned long addr1, addr2;
	unsigned long retval;

	/* Get random PAs for two different granules */
	do {
		addr1 = get_rand_granule_addr();
		addr2 = get_rand_granule_addr();
	} while (addr1 == addr2);

	g1 = NULL;
	g2 = NULL;

	for (unsigned char state1 = GRANULE_STATE_NS;
	     state1 <= GRANULE_STATE_LAST; state1++) {

		for (unsigned char state2 = GRANULE_STATE_NS;
		     state2 <= GRANULE_STATE_LAST; state2++) {
			if (state1 == GRANULE_STATE_NS &&
			    state2 == GRANULE_STATE_NS) {
				/*
				 * Skip. Test case already checked as we expect
				 * the default state to be STATE_NS.
				 */
				continue;
			}
			retval = tr_find_lock_two_fine_granules(
					addr1, state1, &g1,
					addr2, state2, &g2);

			UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, retval);

			/*
			 * Check that the granule address are the same
			 * as before calling
			 */
			POINTERS_EQUAL(NULL, g1);
			POINTERS_EQUAL(NULL, g2);
		} /* granule 2 state. */
	} /* granule 1 state. */
}

/*
 * TC36: Require the first output pointer in paired lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify that paired lookup requires storage for its first returned
 *   descriptor.
 *
 * Method:
 *   Choose two distinct aligned addresses and call paired lookup with a NULL
 *   first output pointer, a valid second output pointer and assertion
 *   checking enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, find_lock_two_granules_TC6)
{
	struct granule *granule;
	unsigned long addr1, addr2;

	/* Get random PAs for two different granules */
	do {
		addr1 = get_rand_granule_addr();
		addr2 = get_rand_granule_addr();
	} while (addr1 == addr2);

	granule = NULL;

	test_helpers_expect_assert_fail(true);
	(void)tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_DELEGATED, NULL,
				     addr2, GRANULE_STATE_DELEGATED, &granule);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC37: Require the second output pointer in paired lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify that paired lookup requires storage for its second returned
 *   descriptor.
 *
 * Method:
 *   Choose two distinct aligned addresses and call paired lookup with a valid
 *   first output pointer, a NULL second output pointer and assertion checking
 *   enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, find_lock_two_granules_TC7)
{
	struct granule *granule;
	unsigned long addr1, addr2;

	/* Get random PAs for two different granules */
	do {
		addr1 = get_rand_granule_addr();
		addr2 = get_rand_granule_addr();
	} while (addr1 == addr2);

	granule = NULL;

	test_helpers_expect_assert_fail(true);
	(void)tr_find_lock_two_fine_granules(addr1, GRANULE_STATE_DELEGATED, &granule,
				     addr2, GRANULE_STATE_DELEGATED, NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC38: Find and lock valid granules in the expected state.
 *
 * Public APIs tested:
 *   tr_find_lock_granule().
 *
 * Aim:
 *   Verify locking lookup at the conventional memory boundaries and an
 *   interior granule.
 *
 * Method:
 *   Request the first, a random interior and the last conventional granule
 *   with GRANULE_SIZE and expected state NS.
 *
 * Expected results:
 *   Each lookup returns RMI_SUCCESS and a non-NULL locked descriptor.
 */
TEST(granule, find_lock_granule_TC1)
{
	struct granule *granule;
	unsigned long ret;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
					   GRANULE_STATE_NS, &granule);
		LONGS_EQUAL(RMI_SUCCESS, ret);
		CHECK_FALSE(granule == NULL);
		CHECK_TRUE(is_granule_locked(granule));
	}
}

/*
 * TC39: Reject a state mismatch in single-granule lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_granule().
 *
 * Aim:
 *   Verify that locking lookup rejects every defined state that differs from
 *   the granule state.
 *
 * Method:
 *   For the first, a random interior and the last NS granule, request each
 *   defined expected state other than NS.
 *
 * Expected results:
 *   Every lookup returns RMI_ERROR_INPUT with a NULL output pointer.
 */
TEST(granule, find_lock_granule_TC2)
{
	struct granule *granule;
	unsigned long ret;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		for (unsigned char state = GRANULE_STATE_NS + 1U;
		     state <= GRANULE_STATE_LAST; state++) {
			ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
						   state, &granule);
			LONGS_EQUAL(RMI_ERROR_INPUT, ret);
			POINTERS_EQUAL(NULL, granule);
		}
	}
}

/*
 * TC40: Reject an unaligned address in single-granule lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_granule().
 *
 * Aim:
 *   Verify that alignment is validated for every defined expected state.
 *
 * Method:
 *   Misalign a valid address by less than GRANULE_SIZE and attempt locking
 *   lookup for each defined granule state.
 *
 * Expected results:
 *   Every lookup returns RMI_ERROR_INPUT with a NULL output pointer.
 */
TEST(granule, find_lock_granule_TC3)
{
	struct granule *granule;
	unsigned long addr;
	unsigned long ret;

	addr = get_rand_granule_addr();
	addr += test_helpers_get_rand_in_range(1UL, GRANULE_SIZE - 1);
	for (unsigned char state = GRANULE_STATE_NS;
	     state <= GRANULE_STATE_LAST; state++) {
		ret = tr_find_lock_granule(addr, GRANULE_SIZE, state, &granule);
		LONGS_EQUAL(RMI_ERROR_INPUT, ret);
		POINTERS_EQUAL(NULL, granule);
	}
}

/*
 * TC41: Reject out-of-range addresses in single-granule lookup.
 *
 * Public APIs tested:
 *   tr_find_lock_granule().
 *
 * Aim:
 *   Verify that locking lookup rejects physical addresses outside
 *   conventional memory.
 *
 * Method:
 *   Attempt lookup at an aligned address above conventional memory, then at
 *   lower out-of-range addresses where available, while iterating the defined
 *   expected states.
 *
 * Expected results:
 *   Every lookup returns RMI_ERROR_INPUT with a NULL output pointer.
 */
TEST(granule, find_lock_granule_TC4)
{
	struct granule *granule;
	unsigned long addr;
	unsigned long ret;

	(void)get_out_of_range_granule(&addr, true);

	for (unsigned char state = GRANULE_STATE_NS;
	     state <= GRANULE_STATE_LAST; state++) {
		ret = tr_find_lock_granule(addr, GRANULE_SIZE, state, &granule);
		LONGS_EQUAL(RMI_ERROR_INPUT, ret);
		POINTERS_EQUAL(NULL, granule);

		/* Try the lower boundary as well */
		if (get_out_of_range_granule(&addr, false) == true) {
			ret = tr_find_lock_granule(addr, GRANULE_SIZE,
						   state, &granule);
			LONGS_EQUAL(RMI_ERROR_INPUT, ret);
			POINTERS_EQUAL(NULL, granule);
		}
	}
}

/*
 * TC42: Lock granules in every defined state.
 *
 * Public APIs tested:
 *   granule_lock(), granule_unlock().
 *
 * Aim:
 *   Verify that direct locking succeeds when the expected and actual states
 *   match.
 *
 * Method:
 *   For the first, a random interior and the last granule, set each defined
 *   state under the bitlock. Release the bitlock, call granule_lock() with
 *   the matching state and unlock.
 *
 * Expected results:
 *   Each granule is locked with its original state preserved, and can be
 *   unlocked for the next iteration.
 */
TEST(granule, granule_lock_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		granule = tr_addr_to_granule(addrs[i]);

		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST; state++) {

			/* Ensure the granule is locked */
			granule_bitlock_acquire(granule);

			/* Set the granule state */
			__granule_set_state(granule, state);

			/* Unlock the granule */
			granule_bitlock_release(granule);
			CHECK_FALSE(is_granule_locked(granule));

			granule_lock(granule, state);
			CHECK_TRUE(is_granule_locked(granule));
			LONGS_EQUAL(state, granule_get_state(granule));
			granule_unlock(granule);
		}
	}

	/*
	 * The caller must supply a live, protected struct granule and a defined
	 * expected state. Invalid struct granule pointers are not exercised here;
	 * the state assertion is covered separately.
	 */
}

/*
 * TC43: Assert on a mismatched state in direct locking.
 *
 * Public APIs tested:
 *   granule_lock().
 *
 * Aim:
 *   Verify that direct locking detects an incorrect expected state.
 *
 * Method:
 *   Choose distinct random actual and expected states. Set a valid granule to
 *   the actual state under its bitlock, release it and call granule_lock()
 *   with the mismatched expected state.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_lock_TC2)
{
	struct granule *granule;
	unsigned char state, expected;
	unsigned long addr = (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base();

	granule = tr_addr_to_granule(addr);
	do {
		state = (unsigned char)test_helpers_get_rand_in_range(
					(unsigned long)GRANULE_STATE_NS,
					(unsigned long)GRANULE_STATE_LAST);
		expected = (unsigned char)test_helpers_get_rand_in_range(
					(unsigned long)GRANULE_STATE_NS,
					(unsigned long)GRANULE_STATE_LAST);
	} while (state == expected);

	/* Ensure the granule is locked */
	granule_bitlock_acquire(granule);

	/* Set the granule state */
	__granule_set_state(granule, state);

	test_helpers_expect_assert_fail(true);

	/* Unlock the granule */
	granule_bitlock_release(granule);

	/* Lock the granule */
	granule_lock(granule, expected);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC44: Lock protected granules during a pending tracking transition.
 *
 * Public APIs tested:
 *   granule_lock_two(), tr_find_lock_two_fine_granules().
 *
 * Aim:
 *   Verify that stable granule pointers remain usable when a pending
 *   transition blocks fresh tracking lookups.
 *
 * Method:
 *   Prepare an RD with a retained reference and a PARTIAL_SRO granule in the
 *   same region. Mark a tracking transition pending, attempt paired lookup,
 *   then lock the saved pointers with granule_lock_two() in both argument
 *   orders.
 *
 * Expected results:
 *   Fresh lookup returns RMI_BLOCKED with both outputs NULL. Direct pair
 *   locking holds both locks in their expected states in either argument
 *   order, and the pending transition remains set.
 */
TEST(granule, lock_two_pinned_granules_during_pending_transition)
{
	unsigned long addr = host_util_get_granule_base();
	struct granule *g_rd = tr_addr_to_granule(addr);
	struct granule *g_rec = tr_addr_to_granule(addr + GRANULE_SIZE);
	struct tracking_region *tr = tracking_region_find(addr, TR_MEM_TYPE_CONV);
	struct granule *found_rd, *found_rec;

	granule_lock(g_rd, GRANULE_STATE_NS);
	__granule_set_state(g_rd, GRANULE_STATE_RD);
	granule_set_refcount(g_rd, 1U);
	granule_unlock(g_rd);
	granule_lock(g_rec, GRANULE_STATE_NS);
	__granule_set_state(g_rec, GRANULE_STATE_PARTIAL_SRO);
	granule_unlock(g_rec);

	tracking_region_write_lock(tr);
	tracking_region_transition_set_locked(tr, true);
	tracking_region_write_unlock(tr);
	UNSIGNED_LONGS_EQUAL(RMI_BLOCKED, tr_find_lock_two_fine_granules(
		addr, GRANULE_STATE_RD, &found_rd,
		addr + GRANULE_SIZE, GRANULE_STATE_PARTIAL_SRO, &found_rec));
	POINTERS_EQUAL(NULL, found_rd);
	POINTERS_EQUAL(NULL, found_rec);

	for (unsigned int reversed = 0U; reversed < 2U; reversed++) {
		if (reversed == 0U) {
			granule_lock_two(g_rd, GRANULE_STATE_RD,
					 g_rec, GRANULE_STATE_PARTIAL_SRO);
		} else {
			granule_lock_two(g_rec, GRANULE_STATE_PARTIAL_SRO,
					 g_rd, GRANULE_STATE_RD);
		}
		CHECK_TRUE(LOCKED(g_rd) && LOCKED(g_rec));
		UNSIGNED_LONGS_EQUAL(GRANULE_STATE_RD, granule_get_state(g_rd));
		UNSIGNED_LONGS_EQUAL(GRANULE_STATE_PARTIAL_SRO,
				    granule_get_state(g_rec));
		granule_unlock(g_rec);
		granule_unlock(g_rd);
	}
	CHECK_TRUE(tracking_region_transition_pending(tr));
	tracking_region_write_lock(tr);
	tracking_region_transition_set_locked(tr, false);
	tracking_region_write_unlock(tr);
}

/*
 * TC45: Lock same-state granules in either argument order.
 *
 * Public APIs tested:
 *   granule_lock_two().
 *
 * Aim:
 *   Verify that direct pair locking accepts distinct granules with the same
 *   state regardless of argument order.
 *
 * Method:
 *   Use two adjacent NS granules. Lock and release the pair with the lower
 *   address first, then repeat with the higher address first.
 *
 * Expected results:
 *   Both granules are locked after each call and can be released for the next
 *   call.
 */
TEST(granule, lock_two_same_state_both_argument_orders)
{
	unsigned long addr = host_util_get_granule_base();
	struct granule *low = tr_addr_to_granule(addr);
	struct granule *high = tr_addr_to_granule(addr + GRANULE_SIZE);

	granule_lock_two(low, GRANULE_STATE_NS, high, GRANULE_STATE_NS);
	CHECK_TRUE(LOCKED(low) && LOCKED(high));
	granule_unlock(high);
	granule_unlock(low);
	granule_lock_two(high, GRANULE_STATE_NS, low, GRANULE_STATE_NS);
	CHECK_TRUE(LOCKED(low) && LOCKED(high));
	granule_unlock(high);
	granule_unlock(low);
}

/*
 * TC46: Order direct pair locking by state before physical address.
 *
 * Public APIs tested:
 *   granule_lock_two().
 *
 * Aim:
 *   Verify that RD state takes precedence over PARTIAL_SRO state even when
 *   the RD has the higher physical address.
 *
 * Method:
 *   Leave the lower-address PARTIAL_SRO granule locked and the higher-address
 *   granule unlocked in NS state. Request PARTIAL_SRO first and RD second,
 *   expecting the RD state-check assertion.
 *
 * Expected results:
 *   The RD state-check assertion is raised before any attempt to acquire the
 *   already-held PARTIAL_SRO lock; reversed acquisition would trigger the
 *   host contention assertion.
 */
ASSERT_TEST(granule, lock_two_orders_states_before_pa)
{
	unsigned long addr = host_util_get_granule_base();
	struct granule *g_rec = tr_addr_to_granule(addr);
	struct granule *g_rd = tr_addr_to_granule(addr + GRANULE_SIZE);
	char state_check[] = "granule_get_state(g) == expected_state";

	granule_lock(g_rec, GRANULE_STATE_NS);
	__granule_set_state(g_rec, GRANULE_STATE_PARTIAL_SRO);
	/* Leave REC locked and RD in NS to distinguish acquisition order. */
	test_helpers_expect_assert_fail_with_check(true, state_check);
	granule_lock_two(g_rec, GRANULE_STATE_PARTIAL_SRO, g_rd, GRANULE_STATE_RD);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC47: Order same-state direct pair locking by physical address.
 *
 * Public APIs tested:
 *   granule_lock_two().
 *
 * Aim:
 *   Verify that equal expected states are ordered by increasing physical
 *   address.
 *
 * Method:
 *   Leave the higher-address RD granule locked and the lower-address granule
 *   unlocked in NS state. Request RD for both, passing the higher address
 *   first and expecting the lower granule state-check assertion.
 *
 * Expected results:
 *   The lower-address state-check assertion is raised before any attempt to
 *   acquire the already-held higher-address lock.
 */
ASSERT_TEST(granule, lock_two_orders_same_state_by_pa)
{
	unsigned long addr = host_util_get_granule_base();
	struct granule *low = tr_addr_to_granule(addr);
	struct granule *high = tr_addr_to_granule(addr + GRANULE_SIZE);
	char state_check[] = "granule_get_state(g) == expected_state";

	granule_lock(high, GRANULE_STATE_NS);
	__granule_set_state(high, GRANULE_STATE_RD);
	/* Leave high locked and low in NS to distinguish acquisition order. */
	test_helpers_expect_assert_fail_with_check(true, state_check);
	granule_lock_two(high, GRANULE_STATE_RD, low, GRANULE_STATE_RD);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC48: Reject duplicate granule pointers in direct pair locking.
 *
 * Public APIs tested:
 *   granule_lock_two().
 *
 * Aim:
 *   Verify that direct pair locking requires two distinct granule pointers.
 *
 * Method:
 *   Pass the same NS granule pointer for both inputs with assertion checking
 *   enabled.
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, lock_two_rejects_duplicate)
{
	struct granule *g = tr_addr_to_granule(host_util_get_granule_base());

	test_helpers_expect_assert_fail(true);
	granule_lock_two(g, GRANULE_STATE_NS, g, GRANULE_STATE_NS);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC49: Acquire the lock for every matching granule state.
 *
 * Public APIs tested:
 *   granule_lock_on_state_match().
 *
 * Aim:
 *   Verify that conditional locking succeeds for every defined matching
 *   state.
 *
 * Method:
 *   For the first, a random interior and the last granule, set each defined
 *   state under the bitlock. Release it and call
 *   granule_lock_on_state_match() with that state, then release the acquired
 *   lock.
 *
 * Expected results:
 *   Every call returns true and leaves the granule locked. Releasing the
 *   bitlock leaves it unlocked.
 */
TEST(granule, granule_lock_on_state_match_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		granule = tr_addr_to_granule(addrs[i]);

		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST; state++) {
			bool retval;

			/* Ensure the granule is locked */
			granule_bitlock_acquire(granule);

			/* Set the granule state */
			__granule_set_state(granule, state);

			/* Unlock the granule */
			granule_bitlock_release(granule);

			/* Lock the granule */
			retval = granule_lock_on_state_match(granule, state);
			CHECK(retval);
			CHECK_TRUE(is_granule_locked(granule));

			/* Unlock the granule */
			granule_bitlock_release(granule);
			CHECK_FALSE(is_granule_locked(granule));
		}
	}
}

/*
 * TC50: Release the lock after every conditional state mismatch.
 *
 * Public APIs tested:
 *   granule_lock_on_state_match().
 *
 * Aim:
 *   Verify that conditional locking rejects mismatched states without
 *   retaining a lock.
 *
 * Method:
 *   For the first, a random interior and the last granule, set every defined
 *   actual state and attempt conditional locking with every other defined
 *   expected state.
 *
 * Expected results:
 *   Every mismatched call returns false and leaves the granule unlocked.
 */
TEST(granule, granule_lock_on_state_match_TC2)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		granule = tr_addr_to_granule(addrs[i]);

		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST; state++) {

			/* Ensure the granule is locked */
			granule_bitlock_acquire(granule);

			/* Set the granule state */
			__granule_set_state(granule, state);

			/* Unlock the granule */
			granule_bitlock_release(granule);

			for (unsigned char lock_state = GRANULE_STATE_NS;
			     lock_state <= GRANULE_STATE_LAST; lock_state++) {
				bool retval;

				if (lock_state == state) {
					/*
					 * skip this case as it will succeed.
					 * Already tested
					 */
					continue;
				}

				/* Lock the granule */
				retval = granule_lock_on_state_match(granule,
								lock_state);
				CHECK_FALSE(retval);
				CHECK_FALSE(is_granule_locked(granule));
			}
		}
	}

	/*
	 * The caller must supply a live struct granule and a defined expected state.
	 * Invalid struct granule pointers cannot be dereferenced safely and are not
	 * exercised here.
	 */
}

/*
 * TC51: Increment a locked granule reference count by a supplied value.
 *
 * Public APIs tested:
 *   granule_refcount_inc().
 *
 * Aim:
 *   Verify that incrementing a zero count adds exactly the requested number
 *   of references.
 *
 * Method:
 *   Hold a fresh granule bitlock and increment its reference count by a
 *   random value from one to REFCOUNT_MAX. Inspect the count, state and lock.
 *
 * Expected results:
 *   The count equals the supplied value. The granule remains locked and in NS
 *   state.
 */
TEST(granule, granule_refcount_inc_TC1)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned short val = test_helpers_get_rand_in_range(1U, REFCOUNT_MAX);

	granule_bitlock_acquire(granule);

	granule_refcount_inc(granule, val);

	SHORTS_EQUAL(val, granule_refcount_read(granule));

	/* Verify that not other parameters of the granule are altered */
	CHECK_EQUAL(0, granule_get_state(granule));
	CHECK_TRUE(is_granule_locked(granule));
}

/*
 * TC52: Reject a NULL pointer in granule_refcount_inc().
 *
 * Public APIs tested:
 *   granule_refcount_inc().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call granule_refcount_inc(NULL, 0U).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_refcount_inc_TC2)
{
	test_helpers_expect_assert_fail(true);
	granule_refcount_inc(NULL, 0U);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC53: Release all references through the locked decrement API.
 *
 * Public APIs tested:
 *   granule_refcount_inc(), granule_refcount_dec().
 *
 * Aim:
 *   Verify that decrementing by the full count restores zero references.
 *
 * Method:
 *   Hold a fresh granule bitlock, increment by a random value from 10 to
 *   REFCOUNT_MAX, then decrement by the same value.
 *
 * Expected results:
 *   The reference count returns to zero. The granule remains locked and in NS
 *   state.
 */
TEST(granule, granule_refcount_dec_TC1)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned short val = (unsigned short)test_helpers_get_rand_in_range(10U, REFCOUNT_MAX);

	granule_bitlock_acquire(granule);

	granule_refcount_inc(granule, val);
	granule_refcount_dec(granule, val);

	SHORTS_EQUAL(0U, granule_refcount_read(granule));

	/* Verify that not other parameters of the granule are altered */
	CHECK_EQUAL(0, granule_get_state(granule));
	CHECK_TRUE(is_granule_locked(granule));
}

/*
 * TC54: Retain one reference after a partial locked decrement.
 *
 * Public APIs tested:
 *   granule_refcount_inc(), granule_refcount_dec().
 *
 * Aim:
 *   Verify that decrementing by less than the full count preserves the
 *   remaining reference.
 *
 * Method:
 *   Hold a fresh granule bitlock, increment by a random value N from 10 to
 *   REFCOUNT_MAX, then decrement by N - 1.
 *
 * Expected results:
 *   The reference count is one. The granule remains locked and in NS state.
 */
TEST(granule, granule_refcount_dec_TC2)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned short val = (unsigned short)test_helpers_get_rand_in_range(10U, REFCOUNT_MAX);

	granule_bitlock_acquire(granule);

	granule_refcount_inc(granule, val);
	granule_refcount_dec(granule, val - 1U);

	SHORTS_EQUAL(1U, granule_refcount_read(granule));

	/* Verify that not other parameters of the granule are altered */
	CHECK_EQUAL(0U, granule_get_state(granule));
	CHECK_TRUE(is_granule_locked(granule));
}

/*
 * TC55: Reject underflow in the locked decrement API.
 *
 * Public APIs tested:
 *   granule_refcount_dec().
 *
 * Aim:
 *   Verify that decrementing by more than the current count is detected.
 *
 * Method:
 *   Hold a fresh granule bitlock, increment by a random value N below
 *   REFCOUNT_MAX and attempt to decrement by N + 1 with assertion checking
 *   enabled.
 *
 * Expected results:
 *   The decrement raises an assertion.
 */
ASSERT_TEST(granule, granule_refcount_dec_TC3)
{
	unsigned long address = get_rand_granule_addr();
	struct granule *granule = tr_find_fine_granule(address);
	unsigned short val = (unsigned short)test_helpers_get_rand_in_range(1U, REFCOUNT_MAX - 1U);

	granule_bitlock_acquire(granule);

	granule_refcount_inc(granule, val);
	test_helpers_expect_assert_fail(true);
	granule_refcount_dec(granule, val + 1U);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC56: Reject a NULL pointer in granule_refcount_dec().
 *
 * Public APIs tested:
 *   granule_refcount_dec().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call granule_refcount_dec(NULL, 0U).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_refcount_dec_TC4)
{
	test_helpers_expect_assert_fail(true);
	granule_refcount_dec(NULL, 0U);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC57: Reject a NULL pointer in granule_get_state().
 *
 * Public APIs tested:
 *   granule_get_state().
 *
 * Aim:
 *   Verify that the API asserts when its granule pointer is NULL.
 *
 * Method:
 *   Enable assertion checking and call granule_get_state(NULL).
 *
 * Expected results:
 *   The call raises an assertion.
 */
ASSERT_TEST(granule, granule_get_state_TC1)
{
	test_helpers_expect_assert_fail(true);
	(void)granule_get_state(NULL);
	test_helpers_fail_if_no_assert_failed();
}

/*
 * TC58: Reject a NULL pointer when setting a granule state.
 *
 * Public APIs tested:
 *   __granule_set_state().
 *
 * Aim:
 *   Verify that state updates require a non-NULL granule pointer.
 *
 * Method:
 *   Enable assertion checking and attempt a state update through NULL,
 *   beginning with GRANULE_STATE_NS in the loop over defined states.
 *
 * Expected results:
 *   The state update raises an assertion.
 */
ASSERT_TEST(granule, granule_set_state_TC1)
{
	for (unsigned char state = GRANULE_STATE_NS;
	     state <= GRANULE_STATE_LAST; state++) {
		test_helpers_expect_assert_fail(true);

		/* Change the granule state */
		__granule_set_state(NULL, state);
		test_helpers_fail_if_no_assert_failed();
	}
}

/*
 * TC59: Read back every state transition while holding the lock.
 *
 * Public APIs tested:
 *   __granule_set_state(), granule_get_state(), granule_unlock().
 *
 * Aim:
 *   Verify state updates and reads across every defined granule state.
 *
 * Method:
 *   For the first, a random interior and the last granule, lock each current
 *   state, set the next defined state with wraparound, read it back and
 *   unlock.
 *
 * Expected results:
 *   Every lookup succeeds. The reported state matches the requested next
 *   state, and the lock remains held until explicit unlock.
 */
TEST(granule, granule_set_get_state_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST; state++) {
			unsigned char next_state = (state + 1) %
						((int)GRANULE_STATE_LAST + 1);
			unsigned long ret;

			/* Find and lock a granule */
			ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
						   state, &granule);
			LONGS_EQUAL(RMI_SUCCESS, ret);

			/* Change the granule state */
			__granule_set_state(granule, next_state);

			/* Check that the state is correct */
			CHECK_EQUAL(next_state, granule_get_state(granule));

			/*
			 * The granule must still be locked from
			 * tr_find_lock_granule()
			 */
			CHECK_TRUE(is_granule_locked(granule));

			/* Unlock the granule */
			granule_unlock(granule);
		}
	}

	/*
	 * granule_{set, get}_state() implementation expects that the next state
	 * belongs to the defined values, so it doesn't perform any checks on
	 * that.
	 */
}

/*
 * TC60: Read back every state transition after unlocking.
 *
 * Public APIs tested:
 *   __granule_set_state(), granule_unlock(), granule_unlocked_state().
 *
 * Aim:
 *   Verify that state updates remain visible through the unlocked-state
 *   accessor.
 *
 * Method:
 *   For the first, a random interior and the last granule, lock each current
 *   state, set the next defined state with wraparound, unlock and read the
 *   state.
 *
 * Expected results:
 *   Every lookup succeeds. The granule is unlocked and reports the requested
 *   next state.
 */
TEST(granule, granule_set_get_unlocked_state_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST;
		     state++) {
			unsigned char next_state = (state + 1) %
						((int)GRANULE_STATE_LAST + 1);
			unsigned long ret;

			/* Find and lock a granule */
			ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
						   state, &granule);
			LONGS_EQUAL(RMI_SUCCESS, ret);

			/* Change the granule state */
			__granule_set_state(granule, next_state);

			/* Unlock the granule */
			granule_unlock(granule);

			/* The granule must be unlocked */
			CHECK_FALSE(is_granule_locked(granule));

			/* Check that the state of unlocked granule is correct */
			CHECK_EQUAL(next_state, granule_unlocked_state(granule));
		}
	}

	/*
	 * granule_{set, get}_state() implementation expects that the next state
	 * belongs to the defined values, so it doesn't perform any checks on
	 * that.
	 */
}

/*
 * TC61: Inspect locked granules across all defined states.
 *
 * Public APIs tested:
 *   granule_get_state(), granule_bitlock_release().
 *
 * Aim:
 *   Verify that a granule stays locked while its state is updated and
 *   inspected.
 *
 * Method:
 *   For the first, a random interior and the last granule, lock an NS
 *   granule, set each defined state and read it back. Restore NS and release
 *   the bitlock before the next iteration.
 *
 * Expected results:
 *   Each state reads back correctly while the granule remains locked. The
 *   granule is restored to NS before releasing its bitlock.
 */
TEST(granule, granule_unlock_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST;
		     state++) {
			unsigned long ret;

			/* Find and lock a granule */
			ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
						   GRANULE_STATE_NS, &granule);
			LONGS_EQUAL(RMI_SUCCESS, ret);

			/* Change the state of the granule */
			__granule_set_state(granule, state);

			/* Check that the state is correct */
			CHECK_EQUAL(state, granule_get_state(granule));

			/*
			 * The granule must still be locked from
			 * tr_find_lock_granule()
			 */
			CHECK_TRUE(is_granule_locked(granule));

			/*
			 * Leave the granule in a known state for
			 * the next iteration
			 */
			__granule_set_state(granule, GRANULE_STATE_NS);

			/* Unlock the granule */
			granule_bitlock_release(granule);
		}
	}

	/*
	 * granule_unlock() implementation expects to always
	 * receive a valid granule and therefore it doesn't make any checks
	 * to ensure the correctness of the granule. Therefore, skip any tests
	 * with invalid granules.
	 */
}

/*
 * TC62: Publish each next state while releasing the granule lock.
 *
 * Public APIs tested:
 *   granule_unlock_transition().
 *
 * Aim:
 *   Verify combined state transition and unlock for every defined granule
 *   state.
 *
 * Method:
 *   For the first, a random interior and the last granule, lock each current
 *   state and call granule_unlock_transition() with the next defined state,
 *   wrapping the last state to NS.
 *
 * Expected results:
 *   Every lookup succeeds. The granule is unlocked and reports the requested
 *   next state.
 */
TEST(granule, granule_unlock_transition_TC1)
{
	struct granule *granule;
	unsigned long addrs[3] = {host_util_get_granule_base(),
				  (get_rand_granule_idx() * GRANULE_SIZE) +
					host_util_get_granule_base(),
				  ((test_helpers_get_nr_granules() - 1) *
								GRANULE_SIZE) +
					host_util_get_granule_base()};

	for (unsigned int i = 0U; i < 3U; i++) {
		for (unsigned char state = GRANULE_STATE_NS;
		     state <= GRANULE_STATE_LAST;
		     state++) {
			unsigned char next_state = (state + 1) %
						((int)GRANULE_STATE_LAST + 1);
			unsigned long ret;

			/* Find and lock a granule */
			ret = tr_find_lock_granule(addrs[i], GRANULE_SIZE,
						   state, &granule);
			LONGS_EQUAL(RMI_SUCCESS, ret);

			/* Unlock the granule changing its state */
			granule_unlock_transition(granule, next_state);

			/* Check that the state is correct */
			CHECK_FALSE(is_granule_locked(granule));
			CHECK_EQUAL(next_state, granule_unlocked_state(granule));
		}
	}

	/*
	 * granule_unlock_transition() implementation expects to always
	 * receive a valid granule and therefore it doesn't make any checks
	 * to ensure the correctness of the granule. Therefore, skip any tests
	 * with invalid granules.
	 *
	 * Likewise, it also expects that the next state belongs to
	 * the defined values, so it doesn't perform any checks on that either.
	 */
}

/*
 * TC63: Alter a zero-filled page with sanitization method 1.
 *
 * Public APIs tested:
 *   granule_sanitize_1_mapped().
 *
 * Aim:
 *   Verify that sanitization method 1 changes an initially zero-filled mapped
 *   page.
 *
 * Method:
 *   Initialize a page-sized buffer and reference buffer to zero, sanitize the
 *   first buffer with method 1 and compare the complete buffers.
 *
 * Expected results:
 *   The sanitized buffer differs from the all-zero reference.
 */
TEST(granule, granule_sanitize_1_mapped_TC1)
{
	unsigned char buf[GRANULE_SIZE];
	unsigned char ref[GRANULE_SIZE];

	memset((void *)buf, 0x0, GRANULE_SIZE);
	memset((void *)ref, 0x0, GRANULE_SIZE);

	granule_sanitize_1_mapped((void *)buf);

	CHECK_FALSE(memcmp((void *)buf, (void *)ref, GRANULE_SIZE) == 0);
}

/*
 * TC64: Zero a mapped page with the default sanitization method.
 *
 * Public APIs tested:
 *   granule_sanitize_mapped().
 *
 * Aim:
 *   Verify that default sanitization clears the complete granule.
 *
 * Method:
 *   Fill a page-sized buffer with 0xFF, sanitize it and compare it with an
 *   all-zero reference buffer.
 *
 * Expected results:
 *   Every byte of the sanitized buffer matches the zero reference.
 */
TEST(granule, granule_sanitize_mapped_TC1)
{
	unsigned char buf[GRANULE_SIZE];
	unsigned char ref[GRANULE_SIZE];

	memset((void *)buf, 0xFF, GRANULE_SIZE);
	memset((void *)ref, 0x0, GRANULE_SIZE);

	granule_sanitize_mapped((void *)buf);

	MEMCMP_EQUAL((void *)buf, (void *)ref, GRANULE_SIZE);
}

/*
 * TC65: Preserve granule contents during cache maintenance.
 *
 * Public APIs tested:
 *   granule_dcci_poe().
 *
 * Aim:
 *   Verify that the cache-maintenance API preserves the granule contents.
 *
 * Method:
 *   Find and lock an NS granule, fill it and a page-sized reference buffer
 *   with 0xFF, call granule_dcci_poe() and compare the complete buffers.
 *
 * Expected results:
 *   Lookup succeeds with a non-NULL locked descriptor. The granule contents
 *   still match the 0xFF reference after cache maintenance.
 */
TEST(granule, granule_dcci_poe_TC1)
{
	struct granule *granule;
	unsigned char ref[GRANULE_SIZE];
	unsigned long addr;
	unsigned long ret;

	addr = get_rand_granule_addr();
	ret = tr_find_lock_granule(addr, GRANULE_SIZE,
				  GRANULE_STATE_NS, &granule);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, ret);
	CHECK_TRUE(granule != NULL);
	CHECK_TRUE(is_granule_locked(granule));

	memset((void *)tr_granule_addr(granule), 0xFF, GRANULE_SIZE);
	memset((void *)ref, 0xFF, GRANULE_SIZE);

	granule_dcci_poe(granule);

	MEMCMP_EQUAL((void *)tr_granule_addr(granule), (void *)ref, GRANULE_SIZE);
}

/*
 * TC66: Release an RD granule into DELEGATED state.
 *
 * Public APIs tested:
 *   granule_unlock_transition_to_delegated().
 *
 * Aim:
 *   Verify the final lock and state when a locked granule is returned to
 *   DELEGATED.
 *
 * Method:
 *   Find and lock an NS granule, set it to RD and call
 *   granule_unlock_transition_to_delegated().
 *
 * Expected results:
 *   The granule is unlocked and its state is DELEGATED.
 */
TEST(granule, granule_unlock_transition_to_delegated_TC1)
{
	struct granule *granule;
	unsigned long addr;
	unsigned long ret;

	addr = get_rand_granule_addr();
	ret = tr_find_lock_granule(addr, GRANULE_SIZE,
				  GRANULE_STATE_NS, &granule);

	__granule_set_state(granule, GRANULE_STATE_RD);

	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS, ret);
	CHECK_TRUE(granule != NULL);
	CHECK_TRUE(is_granule_locked(granule));

	granule_unlock_transition_to_delegated(granule);

	CHECK_FALSE(is_granule_locked(granule));
	CHECK_EQUAL(GRANULE_STATE_DELEGATED,
			granule_unlocked_state(granule));
}

/*
 * TC1: Tracking-aware try-lock validates state and does not wait on contention.
 *
 * Public APIs tested:
 *   tr_find_trylock_granule().
 *
 * Aim:
 *   Keep drain lookups safe across invalid addresses and granule reuse.
 *
 * Method:
 *   Allocate one granule in PDEV state. Try an unaligned address, the locked
 *   granule, a wrong expected state and the unlocked granule in PDEV state.
 *
 * Expected results:
 *   INPUT, BUSY, INPUT with NULL outputs, then SUCCESS with the correct granule
 *   locked and releasable by the caller.
 */
TEST(granule, tr_find_trylock_granule_TC1)
{
	struct granule *g;
	struct granule *expected;
	unsigned long addr;

	test_helpers_allocate_reset();
	addr = test_helpers_allocate_granules(1U);
	expected = tr_addr_to_granule(addr);
	granule_lock(expected, GRANULE_STATE_NS);
	granule_unlock_transition(expected, GRANULE_STATE_PDEV);

	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT,
		tr_find_trylock_granule(addr + 1UL, GRANULE_STATE_PDEV, &g));
	POINTERS_EQUAL(NULL, g);
	granule_lock(expected, GRANULE_STATE_PDEV);
	UNSIGNED_LONGS_EQUAL(RMI_BUSY,
		tr_find_trylock_granule(addr, GRANULE_STATE_PDEV, &g));
	POINTERS_EQUAL(NULL, g);
	granule_unlock(expected);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT,
		tr_find_trylock_granule(addr, GRANULE_STATE_NS, &g));
	POINTERS_EQUAL(NULL, g);
	UNSIGNED_LONGS_EQUAL(RMI_SUCCESS,
		tr_find_trylock_granule(addr, GRANULE_STATE_PDEV, &g));
	POINTERS_EQUAL(expected, g);
	granule_unlock_transition(g, GRANULE_STATE_NS);
}
