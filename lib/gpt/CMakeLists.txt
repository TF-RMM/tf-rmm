#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_library(rmm-lib-gpt)

target_include_directories(rmm-lib-gpt PUBLIC "include")

target_link_libraries(rmm-lib-gpt
    PRIVATE rmm-lib-arch
            rmm-lib-debug
            rmm-lib-granule
            rmm-lib-rmm_el3_ifc
            rmm-lib-smc)

target_sources(rmm-lib-gpt PRIVATE "src/gpt.c")
