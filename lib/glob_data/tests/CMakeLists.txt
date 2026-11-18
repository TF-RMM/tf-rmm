#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

rmm_build_unittest(NAME glob_data_ide_tests
                   TARGET rmm-lib-glob_data
                   LIBRARIES rmm-lib-dev_assign-test_helpers
                   SOURCES "tests/glob_data_ide_tests.cpp"
                   ITERATIONS 1)
