/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <errno.h>
#include <random_defs.h>
#include <string.h>
}

/* Exercise instance lifecycle through the real host app process and pipes. */
TEST_GROUP(app_instance_tests) {
};

/* Deleting before the first resume must release the coroutine and its slot. */
TEST(app_instance_tests, delete_unstarted_instance)
{
	for (unsigned int i = 0U; i < 64U; i++) {
		struct app_data_cfg app_data = {};

		CHECK_EQUAL(0, app_new_instance(&app_data, RMM_RANDOM_APP_ID,
					      false, NULL, 0U, NULL, 0UL));
		CHECK_TRUE(app_data.app_heap != NULL);
		app_delete_instance(&app_data);
		POINTERS_EQUAL(NULL, app_data.app_heap);
	}
}

/* Repeatedly run and delete instances to check suspended teardown and reuse. */
TEST(app_instance_tests, delete_completed_instance)
{
	for (unsigned int i = 0U; i < 64U; i++) {
		struct app_data_cfg app_data = {};

		CHECK_EQUAL(0, app_new_instance(&app_data, RMM_RANDOM_APP_ID,
					      false, NULL, 0U, NULL, 0UL));
		/* An invalid seed length returns without initializing the PRNG. */
		UNSIGNED_LONGS_EQUAL(INT_TO_ULONG(-EINVAL),
			app_run(&app_data, RANDOM_APP_FUNC_ID_PRNG_INIT,
				0UL, 0UL, 0UL, 0UL));
		UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_EXIT_FLAG, app_data.exit_flag);
		app_delete_instance(&app_data);
		POINTERS_EQUAL(NULL, app_data.app_heap);
	}
}

/* Aborting an unstarted instance must leave it ready for a fresh call. */
TEST(app_instance_tests, abort_unstarted_instance)
{
	struct app_data_cfg app_data = {};

	CHECK_EQUAL(0, app_new_instance(&app_data, RMM_RANDOM_APP_ID,
				      false, NULL, 0U, NULL, 0UL));
	app_abort(&app_data);
	UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_EXIT_FLAG, app_data.exit_flag);
	UNSIGNED_LONGS_EQUAL(INT_TO_ULONG(-EINVAL),
		app_run(&app_data, RANDOM_APP_FUNC_ID_PRNG_INIT,
			0UL, 0UL, 0UL, 0UL));
	app_delete_instance(&app_data);
}

/* Repeated aborts must preserve the initialized PRNG heap and instance handle. */
TEST(app_instance_tests, abort_preserves_instance_heap)
{
	struct app_data_cfg app_data = {};
	uintptr_t inst_id;
	void *heap;

	CHECK_EQUAL(0, app_new_instance(&app_data, RMM_RANDOM_APP_ID,
				      false, NULL, 0U, NULL,
				      APP_INSTANCE_FLAG_PERSISTENT));
	inst_id = app_data.inst_id;
	heap = app_data.app_heap;
	app_map_shared_page(&app_data);
	(void)memset(app_data.el2_shared_page, 0xA5, 128U);
	UNSIGNED_LONGS_EQUAL(0UL, app_run(&app_data, RANDOM_APP_FUNC_ID_PRNG_INIT,
					128UL, 0UL, 0UL, 0UL));
	for (unsigned int i = 0U; i < 64U; i++) {
		app_abort(&app_data);
		UNSIGNED_LONGS_EQUAL(APP_EXIT_SVC_EXIT_FLAG, app_data.exit_flag);
		UNSIGNED_LONGS_EQUAL(inst_id, app_data.inst_id);
		POINTERS_EQUAL(heap, app_data.app_heap);
		UNSIGNED_LONGS_EQUAL(0UL,
			app_run(&app_data, RANDOM_APP_FUNC_ID_PRNG_GET_RANDOM,
				32UL, 0UL, 0UL, 0UL));
	}
	app_unmap_shared_page(&app_data);
	app_delete_instance(&app_data);
}
