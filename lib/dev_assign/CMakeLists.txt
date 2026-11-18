#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

# EL0 and lower-level libraries need shared types without EL2 implementation.
add_library(rmm-lib-dev_assign-headers INTERFACE)

target_include_directories(rmm-lib-dev_assign-headers
    INTERFACE "include")

target_link_libraries(rmm-lib-dev_assign-headers
    INTERFACE rmm-lib-common
              rmm-lib-smc)

add_library(rmm-lib-dev_assign)

target_include_directories(rmm-lib-dev_assign
    PUBLIC "include/el2")

target_link_libraries(rmm-lib-dev_assign
    PUBLIC rmm-lib-app_fw
           rmm-lib-dev_assign-headers
           rmm-lib-sro-headers
    PRIVATE rmm-lib-arch
            rmm-lib-debug
            rmm-lib-granule
            rmm-lib-rmm_el3_ifc
            rmm-lib-slot_buf)

if(HOST_VARIANT STREQUAL "host_cbmc")
    target_sources(rmm-lib-dev_assign
        PRIVATE "src/fake_host/cbmc_dev_assign_ide_km.c")
else()
    target_sources(rmm-lib-dev_assign
        PRIVATE "src/dev_assign_ide_km.c")
endif()

rmm_unittest_include("tests/CMakeLists.txt")
