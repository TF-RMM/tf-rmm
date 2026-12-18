#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

rmm_build_unittest(NAME rmm_el3_ide_tests
                   TARGET rmm-lib-rmm_el3_ifc
                   LIBRARIES rmm-lib-dev_assign-test_helpers
                   SOURCES "tests/rmm_el3_ide_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rmm_el3_manifest
                   TARGET rmm-lib-rmm_el3_ifc
                   LIBRARIES rmm-platform
                   SOURCES "tests/rmm_el3_manifest_tests.cpp"
                   RUN_ISOLATED_TESTS caches_v0_5_smmus)
