/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 * SPDX-FileCopyrightText: Copyright (c) 2025 NVIDIA CORPORATION & AFFILIATES. All rights reserved.
 */

#include <arch_features.h>
#include <assert.h>
#include <debug.h>
#include <errno.h>
#include <glob_data.h>
#include <granule.h>
#include <host_rmi_wrappers.h>
#include <host_sro.h>
#include <host_utils.h>
#include <limits.h>
#include <mec.h>
#include <pcpu_data.h>
#include <platform_api.h>
#include <rmm_el3_ifc.h>
#include <stdlib.h>
#include <string.h>
#include <test_private.h>
#include <time.h>
#include <tracking_region.h>
#include <utest_exit.h>
#include <xlat_tables.h>

#define HOST_RMM_EL3_IFC_VERS_MAJOR		(2U)
#define HOST_RMM_EL3_IFC_VERS_MINOR		(0U)

/*
 * Define and set the Boot Interface arguments.
 */
#define RMM_EL3_IFC_ABI_VERSION		\
	RMM_EL3_IFC_MAKE_VERSION(HOST_RMM_EL3_IFC_VERS_MAJOR, HOST_RMM_EL3_IFC_VERS_MINOR)

#define RMM_EL3_MAX_CPUS		(MAX_CPUS)

uint64_t per_cpu_token[RMM_EL3_MAX_CPUS] = {0UL};

/* Maximum size of the assertion check string */
#define CHECK_SIZE			U(80)

/* Assertion control variables */
static char assert_check[CHECK_SIZE + 1U];
static bool assert_expected;
static bool asserted;

static uintptr_t callbacks[CB_IDS];
static bool rmm_initialized;
static bool secondary_pes_initialized;
static const char *test_executable_path;

/* Retain argv[0] through the test run so DA fixtures can locate staged files. */
void test_helpers_set_executable_path(const char *path)
{
	assert(path != NULL);
	test_executable_path = path;
}

/* Start the responder staged beside the test runner; main reaps it on exit. */
void test_helpers_spdm_responder_start(bool require_secured_finish)
{
	char *base_dir;

	assert(test_executable_path != NULL);
	base_dir = host_util_get_base_dir(test_executable_path);
	host_util_launch_spdm_responder_emu(base_dir, require_secured_finish);
	(free)(base_dir);
}

void rmm_arch_init(void);

/* Boot the primary PE, including its real host app instances, once per process. */
static void start_primary_pe(void)
{
	host_util_set_cpuid(0U);

	/*
	 * Fake-host builds do not execute the EL2 assembly entry path, so set up
	 * the current CPU's metadata page here instead.
	 */
	pcpu_fake_host_setup(0U, per_cpu_token[0]);

	arch_features_query_el3_support();

	rmm_arch_init();

	plat_setup(0UL,
		   RMM_EL3_IFC_ABI_VERSION,
		   RMM_EL3_MAX_CPUS,
		   (uintptr_t)host_util_get_el3_rmm_shared_buffer(),
		   0UL);

	/* Init MEC */
	mec_init_mmu();

	/*
	 * Enable the MMU. This is needed as some initialization code
	 * called by rmm_main() asserts that the mmu is enabled.
	 */
	xlat_enable_mmu_el2();

	/* rmm_main() finishes the warmboot path. */
	per_cpu_token[0] = rmm_main();
}

static void start_secondary_pe(unsigned int cpuid)
{
	host_util_set_cpuid(cpuid);

	/*
	 * Fake-host builds do not execute the EL2 assembly entry path, so set up
	 * the current CPU's metadata page here instead.
	 */
	pcpu_fake_host_setup(cpuid, per_cpu_token[cpuid]);

	plat_warmboot_setup(0UL,
			    RMM_EL3_IFC_ABI_VERSION,
			    RMM_EL3_MAX_CPUS,
			    (uintptr_t)host_util_get_el3_rmm_shared_buffer());

	/*
	 * Enable the MMU. This is needed to avoid assertions during boot up
	 * that would otherwise occur if the MMU is disabled.
	 */
	xlat_enable_mmu_el2();

	/*
	 * Finalize the warmboot path.
	 * This enables the slot buffer mechanism.
	 */
	per_cpu_token[cpuid] = rmm_warmboot_main();
}

static void start_secondary_pes(void)
{
	for (unsigned int i = 1U; i < RMM_EL3_MAX_CPUS; i++) {
		start_secondary_pe(i);
	}
	host_util_set_cpuid(0U);
}

/*
 * Start the host RMM model and optionally populate all tracking metadata.
 * Normal tests activate RMM through RMI after populating fine backing.
 * Tracking SRO tests leave fine backing unpopulated and RMM in INIT. The
 * permanent struct tracking_region array is always populated by the boot path.
 * Subsequent tests discard the prior granule metadata and Realm resource
 * allocations. Tests must destroy any REC app instances before this reset.
 */
static void test_helpers_rmm_start_internal(bool secondaries,
					    bool populate_tracking)
{
	if (!rmm_initialized) {
		int ret;

		/* Enable RMM and setup basic structures for each test. */
		host_util_setup_sysreg_and_boot_manifest();

		/* bringup primary CPU */
		start_primary_pe();

		if (secondaries) {
			start_secondary_pes();
			secondary_pes_initialized = true;
		}

		/* Take a snapshot of the current sysreg status */
		host_util_take_sysreg_snapshot();

		/* Exercise the smallest supported tracking-region layout. */
		ret = tracking_region_configure(TRACKING_REGION_MIN_SIZE);
		assert(ret == 0);
		if (populate_tracking) {
			struct smc_result res = {0};

			ret = tracking_region_populate_from_el3(true);
			assert(ret == 0);
			host_rmm_activate(&res);
			assert(res.x[0] == RMI_SUCCESS);
			/* Tests use fine metadata even with coarse boot tracking. */
			tracking_region_fine_reset();
		}
		(void)ret;
		rmm_initialized = true;
	} else {
		size_t alloc_size;
		uintptr_t alloc;

		assert(populate_tracking);
		mec_test_reset();
		tracking_region_fine_reset();
		/* Release VMIDs belonging to the Realms discarded by the reset. */
		alloc = glob_data_get_vmids_va(&alloc_size);
		(void)memset((unsigned long *)alloc, 0, alloc_size);

		/* Restore the sysreg status */
		host_util_restore_sysreg_snapshot();

		if (secondaries && !secondary_pes_initialized) {
			start_secondary_pes();

			/*
			 * Future tests should restore the full multi-PE
			 * baseline once secondary PEs have been brought up.
			 */
			host_util_take_sysreg_snapshot();
			secondary_pes_initialized = true;
		}
	}
}

/*
 * Reset the fully populated host test layout and initialize requested devices.
 * Stop the preceding test's SMMUs before discarding their granule metadata. Tests
 * must release locks and complete pending SROs before calling this function.
 */
void test_helpers_rmm_start(unsigned int flags)
{
	test_smmu_stop();
	test_helpers_rmm_start_internal((flags & TEST_HELPERS_SECONDARIES) != 0U, true);
	if ((flags & TEST_HELPERS_SMMU) != 0U) {
		test_smmu_start();
	}
}

/*
 * Start the host RMM model in INIT, retaining the tracking backing from boot.
 * Call once in a fresh test process; skip further fine-array population and
 * tracking activation. Initialize secondary PEs when @secondaries is true.
 */
void test_helpers_rmm_start_for_tracking_sro(bool secondaries)
{
	test_helpers_rmm_start_internal(secondaries, false);
}

/* Return the test pool size, excluding backing reserved by shared SMMU setup. */
unsigned int test_helpers_get_nr_granules(void)
{
	return test_smmu_granule_limit();
}

/*
 * Start allocating from index 1: granule 0 is reserved for the
 * EL3-RMM shared communication buffer used during RMM boot.
 */
static unsigned int g_alloc_idx = 1U;

void test_helpers_allocate_reset(void)
{
	g_alloc_idx = 1U;
}

/* Allocate @n test granules below the SMMU reservation; advance the pool cursor. */
uintptr_t test_helpers_allocate_granules(unsigned int n)
{
	uintptr_t base;

	assert((g_alloc_idx + n) <= test_helpers_get_nr_granules());
	base = host_util_get_granule_base() + (uintptr_t)g_alloc_idx * GRANULE_SIZE;
	g_alloc_idx += n;
	return base;
}

/*
 * Allocate @n test granules aligned to their total byte size, advancing the
 * pool cursor past alignment padding. @n must be a nonzero power of two;
 * the allocation must fit below backing reserved by shared SMMU setup.
 */
uintptr_t test_helpers_allocate_granules_aligned(unsigned int n)
{
	uintptr_t pool_base = host_util_get_granule_base();
	uintptr_t align_bytes = (uintptr_t)n * GRANULE_SIZE;
	uintptr_t current_addr = pool_base + (uintptr_t)g_alloc_idx * GRANULE_SIZE;
	uintptr_t aligned_addr = round_up(current_addr, align_bytes);

	g_alloc_idx = (unsigned int)((aligned_addr - pool_base) / GRANULE_SIZE);

	assert((g_alloc_idx + n) <= test_helpers_get_nr_granules());
	g_alloc_idx += n;
	return aligned_addr;
}

/* Adapt the host_build DA fixture to the host_test bump allocator. */
void *allocate_granule(unsigned int num_granules)
{
	return (void *)test_helpers_allocate_granules(num_granules);
}

/* Align a contiguous SRO donation by its power-of-two granule count. */
void *allocate_granule_aligned(unsigned int num_granules)
{
	return (void *)test_helpers_allocate_granules_aligned(num_granules);
}

unsigned long test_helpers_get_rand_in_range(unsigned long min,
					     unsigned long max)
{
	unsigned long retval = ((unsigned long)rand() << 32) | rand();

	if ((max - min) == ULONG_MAX) {
		return retval;
	}

	return (retval %  (max - min + 1)) + min;
}

int test_helpers_register_cb(union test_harness_cbs cb, enum cb_ids id)
{
	if (id >= CB_IDS) {
		return -EINVAL;
	}

	/*
	 * Covert the pointer stored in cb into a generic one
	 * and store it.
	 * We ignore the exact the cb corresponding to the cbs_id
	 * and just use the first one.
	 */
	callbacks[id] = (uintptr_t)cb.buffer_map;

	return 0;
}

int test_helpers_unregister_cb(enum cb_ids id)
{
	union test_harness_cbs cb;

	/*
	 * Set the callback to NULL.
	 * We ignore the exact the cb corresponding to the cbs_id
	 * and just use the first one.
	 */
	cb.buffer_map = NULL;
	return test_helpers_register_cb(cb, id);
}

/* Assertion control */
void __assert_fail(const char *assertion, const char *file,
		   unsigned int line, const char *function)
{
	(void)function;

	asserted = true;
	char msg[512];

	if (assert_expected == true) {
		if (strlen(assert_check) > 0U) {
			if (strncmp(assert_check, assertion,
				    strlen(assertion)) != 0) {
				ERROR("Assertion mismatch on %s at line %u\n",
					file, line);
				ERROR("Expected assertion \"%s\"\n",
					assert_check);
				ERROR("Received assertion \"%s\"\n",
					assertion);
				(void)snprintf(msg, sizeof(msg),
					 "Assertion mismatch on %s at line %u\n"
					 "Expected assertion \"%s\"\n"
					 "Received assertion \"%s\"\n",
					 file, line, assert_check, assertion);
				utest_exit_fail(msg);
			}
		}
	} else {
		ERROR("Unexpected assertion \"%s\" on file %s at line %u\n",
			assertion, file, line);
		(void)snprintf(msg, sizeof(msg),
			 "Unexpected assertion \"%s\" on file %s at line %u\n",
			 assertion, file, line);
		utest_exit_fail(msg);
	}

	assert_check[0] = '\0';
	assert_expected = false;

	VERBOSE("Expected assertion \"%s\" on file %s at line %u\n",
			assertion, file, line);

	utest_exit_pass();
}

void test_helpers_expect_assert_fail_with_check(bool expected, char *check)
{
	if (check == NULL) {
		assert_check[0] = '\0';
	} else {
		if (strlen(check) > CHECK_SIZE) {
			utest_exit_fail("Assert check string too large");
		}
		strncpy(assert_check, check, CHECK_SIZE);
		assert_check[CHECK_SIZE] = '\0';
	}
	asserted = false;
	assert_expected = expected;
}

void test_helpers_expect_assert_fail(bool expected)
{
	test_helpers_expect_assert_fail_with_check(expected, NULL);
}

void test_helpers_fail_if_no_assert_failed(void)
{
	if (asserted == false) {
		utest_exit_fail("Expected assertion did not happen");
	} else {
		asserted = false;
		assert_check[0] = '\0';
		assert_expected = false;
	}

}

void test_helpers_init(void)
{
	static int random_seed;

	/* Initialize the random seed */
	while (random_seed == 0) {
		random_seed = (int)time(NULL);
		srand(random_seed);
	}
}

struct granule *test_helpers_granule_struct_base(void)
{
	return tr_addr_to_granule(host_util_get_granule_base());
}

unsigned int test_helpers_get_random_mecid(void)
{
	/*
	 * 256 is harmless today because the fake host likely
	 * emulates a 8-bit or wider MECID space.
	 */
	return MECID_PRIVATE_START + (rand() %
			(256 - MECID_PRIVATE_START));
}

/******************************************************************
 * Private APIs shared with other host_test files.
 *****************************************************************/
uintptr_t get_cb(enum cb_ids id)
{
	assert(id < CB_IDS);

	return callbacks[id];

}
