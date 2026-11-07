#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

rmm_build_unittest(NAME lib_sro_tests
                   TARGET rmm-lib-sro
                   LIBRARIES rmm-lib-granule rmm-platform
                   SOURCES "tests/sro_tests.cpp" "tests/sro_aux_tests.cpp"
                   ADDITIONAL_TEST_GROUPS sro_aux_tests
                   ITERATIONS 1)
