#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

if(RMM_UNITTESTS)
    target_sources(rmm-lib-granule PRIVATE "tests/tracking_region_test.c")
    target_include_directories(rmm-lib-granule
        PRIVATE "tests")
endif()

# Add test functionality
rmm_build_unittest(NAME granule
                   TARGET rmm-lib-granule
                   LIBRARIES rmm-lib-slot_buf
                             rmm-lib-xlat
                             rmm-platform
                   SOURCES "tests/granule.cpp"
                   ITERATIONS 10)

rmm_build_unittest(NAME tracking_region
                   TARGET rmm-lib-granule
                   LIBRARIES rmm-platform
                   SOURCES "tests/tracking_region.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME tracking_sro_cancel
                   TARGET rmm-lib-granule
                   LIBRARIES rmm-lib-slot_buf rmm-platform
                   SOURCES "tests/tracking_sro_cancel.cpp"
                   ITERATIONS 1)

