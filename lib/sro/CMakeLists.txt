#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

# Share SRO types with object owners independently of the implementation.
# This header interface avoids cyclic dependencies between the SRO library and its object owners.
add_library(rmm-lib-sro-headers INTERFACE)

target_link_libraries(rmm-lib-sro-headers
    INTERFACE rmm-lib-common
              rmm-lib-addr_list
              rmm-lib-dev_assign-headers)

target_include_directories(rmm-lib-sro-headers
    INTERFACE "include")

add_library(rmm-lib-sro)

target_include_directories(rmm-lib-sro
    PRIVATE "src")

target_link_libraries(rmm-lib-sro
    PRIVATE rmm-lib-arch
            rmm-lib-debug
            rmm-lib-granule
            rmm-lib-smc
    PUBLIC  rmm-lib-sro-headers
            rmm-lib-addr_list
            rmm-lib-rmm_el3_ifc
            rmm-lib-slot_buf
            rmm-lib-smmuv3)

target_sources(rmm-lib-sro
    PRIVATE "src/sro.c"
            "src/sro_aux.c"
            "src/sro_aux_object.c"
            "src/sro_context.c")

include(tests/CMakeLists.txt)
