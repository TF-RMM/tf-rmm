/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <app.h>
#include <errno.h>
#include <random_defs.h>
}

/* Exercise deletion through the real host app process and pipe protocol. */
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
