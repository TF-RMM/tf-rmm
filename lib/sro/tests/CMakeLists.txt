#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

rmm_build_unittest(NAME lib_sro_tests
                   TARGET rmm-lib-sro
                   LIBRARIES rmm-lib-granule rmm-platform
                   SOURCES "tests/sro_tests.cpp"
                   ITERATIONS 1)
