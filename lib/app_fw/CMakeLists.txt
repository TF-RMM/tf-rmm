#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

# Shared types only; the framework implementation remains in app/common.
add_library(rmm-lib-app_fw INTERFACE)

target_include_directories(rmm-lib-app_fw
    INTERFACE "include/${RMM_ARCH}")

target_link_libraries(rmm-lib-app_fw
    INTERFACE rmm-lib-common)

if(NOT RMM_ARCH STREQUAL fake_host)
    target_link_libraries(rmm-lib-app_fw
        INTERFACE rmm-lib-xlat)
endif()
