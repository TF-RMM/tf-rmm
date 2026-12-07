#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

# The DA helpers require Mbed TLS, which the CBMC host omits.
if(HOST_VARIANT STREQUAL "host_cbmc")
    return()
endif()

add_library(rmm-host-da)

target_sources(rmm-host-da
    PRIVATE "src/host_da.c"
            "src/host_sro.c"
            "src/host_da_crypto_utils.c")

target_include_directories(rmm-host-da
    PUBLIC "include")

target_link_libraries(rmm-host-da
    PRIVATE rmm-host-harness
            rmm-lib-debug
            rmm-lib-rmm_el3_ifc
            rmm-lib-xlat
    PUBLIC  rmm-lib-common
            rmm-lib-smc)
