#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

# Share the FIRME model with component and runtime PDEV tests.
add_library(rmm-lib-dev_assign-test_helpers STATIC
    "tests/dev_assign_ide_test_helpers.cpp")

target_include_directories(rmm-lib-dev_assign-test_helpers
    PUBLIC "tests")

target_link_libraries(rmm-lib-dev_assign-test_helpers
    PUBLIC CppUTest
           rmm-lib-dev_assign
           rmm-lib-granule
           rmm-lib-rmm_el3_ifc
           rmm-platform
    PRIVATE rmm-app-cmn-fw
            rmm-lib-glob_data)

rmm_build_unittest(NAME dev_assign_ide_km_tests
                   TARGET rmm-lib-dev_assign
                   LIBRARIES rmm-lib-dev_assign-test_helpers
                             rmm-app-cmn-fw
                             rmm-app-cmn-svc
                             rmm-lib-glob_data
                   SOURCES "tests/dev_assign_ide_km_tests.cpp"
                   ITERATIONS 1)

set_tests_properties(dev_assign_ide_km_tests PROPERTIES TIMEOUT 30)
