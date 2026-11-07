#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_library(rmm-lib-sro)

target_link_libraries(rmm-lib-sro
    PRIVATE rmm-lib-arch
            rmm-lib-debug
            rmm-lib-granule
            rmm-lib-smc
    PUBLIC  rmm-lib-addr_list
            rmm-lib-rmm_el3_ifc
            rmm-lib-smmuv3
            rmm-lib-slot_buf)

target_include_directories(rmm-lib-sro
    PUBLIC "include")

target_sources(rmm-lib-sro
    PRIVATE "src/sro.c"
            "src/sro_aux_legacy.c"
            "src/sro_context.c")

include(tests/CMakeLists.txt)
