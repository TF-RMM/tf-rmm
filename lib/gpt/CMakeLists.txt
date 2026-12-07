#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_library(rmm-lib-gpt)

target_include_directories(rmm-lib-gpt PUBLIC "include" PRIVATE "src")

target_link_libraries(rmm-lib-gpt
    PUBLIC rmm-lib-common
           rmm-lib-smc
    PRIVATE rmm-lib-addr_list
            rmm-lib-arch
            rmm-lib-debug
            rmm-lib-granule
            rmm-lib-rmm_el3_ifc
            rmm-lib-sro)

target_sources(rmm-lib-gpt
    PRIVATE "src/gpt.c"
            "src/gpt_lifecycle.c"
            "src/gpt_memory.c")
