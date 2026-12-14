/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {

/* End the current test and report message as its failure reason. */
void utest_exit_fail(char *message)
{
	FAIL_TEST(message);
}

/* End the current test successfully. */
void utest_exit_pass(void)
{
	TEST_EXIT;
}

}
