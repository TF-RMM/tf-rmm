#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_library(rmm-lib-glob_data)

target_link_libraries(rmm-lib-glob_data
    PUBLIC rmm-lib-xlat
           rmm-lib-common
           rmm-lib-dev_assign-headers
           rmm-lib-mec
           rmm-lib-xlat_low_va
    PRIVATE rmm-lib-debug
            rmm-lib-granule
            rmm-lib-rmm_el3_ifc
            rmm-lib-smmuv3
            rmm-lib-sro)

target_include_directories(rmm-lib-glob_data
    PUBLIC "include"
    PRIVATE "src"
            "src/${RMM_ARCH}")

if(HOST_VARIANT STREQUAL "host_cbmc")
    target_sources(rmm-lib-glob_data
        PRIVATE "src/fake_host/cbmc_glob_data.c")
    return()
endif()

target_sources(rmm-lib-glob_data
            PRIVATE "src/glob_data.c")

rmm_unittest_include("tests/CMakeLists.txt")
