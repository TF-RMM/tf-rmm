/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/CommandLineTestRunner.h>
#include <CppUTest/TestHarness.h>
#include <stdarg.h>
#include <stdio.h>
#include <string.h>

extern "C" {
#include <app.h>
#include <app_common.h>
#include <app_header.h>
#include <app_services.h>
}

/* Send framework diagnostics to the test runner's error stream. */
extern "C" void rmm_log(const char *fmt, ...)
{
	va_list args;

	va_start(args, fmt);
	(void)vfprintf(stderr, fmt, args);
	va_end(args);
}

/* Echo each service argument in the corresponding result register. */
extern "C" void call_app_service(unsigned long service_id, struct app_data_cfg *app_data,
				 unsigned long arg0, unsigned long arg1, unsigned long arg2,
				 unsigned long arg3, struct app_service_result *result)
{
	(void)service_id;
	(void)app_data;
	*result = {arg0, arg1, arg2, arg3};
}

TEST_GROUP(app_service_tests) {
	/* Reap the child even if a check interrupts the test. */
	TEST_TEARDOWN()
	{
		app_processes_cleanup();
	}
};

/*
 * TC1: Return four 64-bit service results to EL0 through the fake-host pipe.
 *
 * Public APIs tested:
 *   app_run(), el0_app_service_call4().
 *
 * Aim:
 *   Detect dropped, truncated or reordered service results.
 *
 * Method:
 *   Start a test app with four distinct arguments larger than UINT32_MAX.
 *   The app calls an echo service with its shared page as the result buffer.
 *
 * Expected results:
 *   The app exits with zero. Its shared page contains each full-width argument
 *   in the corresponding x0, x1, x2 or x3 field.
 */
TEST(app_service_tests, returns_four_registers)
{
	static char app_path[] = TEST_APP_PATH;
	const struct app_service_result expected = {
		0x123456789abcdef0UL, 0x23456789abcdef01UL,
		0x3456789abcdef012UL, 0xf456789abcdef123UL
	};
	struct app_header *header;
	struct app_data_cfg app = {};
	struct app_service_result actual = {};

	LONGS_EQUAL(0, app_get_header_ptr_at_index(0UL, &header));
	header->app_elf_name = app_path;
	LONGS_EQUAL(0, app_new_instance(&app, header->app_id, false, NULL, 0U, NULL, 0UL));
	app_map_shared_page(&app);
	(void)memcpy(app.el2_shared_page, &actual, sizeof(actual));
	UNSIGNED_LONGS_EQUAL(0UL, app_run(&app, 0UL, expected.x0, expected.x1,
					  expected.x2, expected.x3));
	(void)memcpy(&actual, app.el2_shared_page, sizeof(actual));
	UNSIGNED_LONGS_EQUAL(expected.x0, actual.x0);
	UNSIGNED_LONGS_EQUAL(expected.x1, actual.x1);
	UNSIGNED_LONGS_EQUAL(expected.x2, actual.x2);
	UNSIGNED_LONGS_EQUAL(expected.x3, actual.x3);
	app_unmap_shared_page(&app);
	app_delete_instance(&app);
}

/* Run the test group in its own EL2 process. */
int main(int argc, char *argv[])
{
	return CommandLineTestRunner::RunAllTests(argc, argv);
}
