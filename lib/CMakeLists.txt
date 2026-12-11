#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_library(rmm-lib INTERFACE)

target_link_libraries(rmm-lib
    INTERFACE rmm-lib-addr_list
              rmm-lib-app_fw
              rmm-lib-arch
              rmm-lib-common
              rmm-lib-console
              rmm-lib-debug
              rmm-lib-dev_assign
              rmm-lib-gic
              rmm-lib-glob_data
              rmm-lib-gpt
              rmm-lib-granule
              rmm-lib-mec
              rmm-lib-pcpu_data
              rmm-lib-rmm_el3_ifc
              rmm-lib-simd
              rmm-lib-smc
              rmm-lib-smmuv3
              rmm-lib-s2tt
              rmm-lib-slot_buf
              rmm-lib-sro
              rmm-lib-stack_protector
              rmm-lib-xlat
              rmm-lib-xlat_low_va
              rmm-lib-sarray)

add_subdirectory("addr_list")
add_subdirectory("app_fw")
add_subdirectory("arch")
add_subdirectory("common")
add_subdirectory("console")
add_subdirectory("debug")
add_subdirectory("dev_assign")
add_subdirectory("gic")
add_subdirectory("gpt")
add_subdirectory("granule")
add_subdirectory("glob_data")
add_subdirectory("mbedtls")
add_subdirectory("mec")
add_subdirectory("pcpu_data")
add_subdirectory("rmm_el3_ifc")
add_subdirectory("simd")
add_subdirectory("smc")
add_subdirectory("smmuv3")
add_subdirectory("s2tt")
add_subdirectory("slot_buf")
add_subdirectory("sro")
add_subdirectory("stack_protector")
add_subdirectory("xlat")
add_subdirectory("xlat_low_va")
add_subdirectory("sarray")
