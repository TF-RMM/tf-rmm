#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

include(ArmTargetLinkerScript)

add_executable(rmm-runtime)

target_link_options(rmm-runtime
    PRIVATE "-Wl,-Map=$<TARGET_FILE:rmm-runtime>.map")

arm_config_option(
    NAME RSI_LOG_LEVEL
    HELP "Log level to apply for RSI calls (0 - 50)"
    TYPE STRING
    DEFAULT 40)

# The kernel branch that RMM is currently tested does not support RMI_INCOMPLETE.
# TODO: remove this build option once kernel branch is updated to support this.
arm_config_option(
    NAME RMM_RTT_MAP_UNMAP_CHECK_ISR_EL1
    HELP "Read ISR_EL1 to yield range-aware RTT map/unmap operations on pending IRQs"
    TYPE BOOL
    DEFAULT ON
    ADVANCED)

target_compile_definitions(rmm-runtime
    PRIVATE "RSI_LOG_LEVEL=${RSI_LOG_LEVEL}")

if(RMM_RTT_MAP_UNMAP_CHECK_ISR_EL1)
    target_compile_definitions(rmm-runtime
        PRIVATE "RMM_RTT_MAP_UNMAP_CHECK_ISR_EL1=1")
endif()

target_link_libraries(rmm-runtime
    PRIVATE rmm-lib
            rmm-platform
            rmm-el2-stub)

if(RMM_UNITTESTS)
    get_property(RMM_UNITTEST_TARGETS GLOBAL PROPERTY RMM_UNITTEST_TARGETS)
    target_link_libraries(rmm-runtime
        PRIVATE ${RMM_UNITTEST_TARGETS})
endif()

target_include_directories(rmm-runtime
    PRIVATE "include"
            "rmi")

arm_config_option(
    NAME RMM_MAX_SIZE
    HELP "Maximum size for RMM image"
    TYPE STRING
    DEFAULT 0x0
    ADVANCED)

if(RMM_MAX_SIZE EQUAL 0x0)
    message(FATAL_ERROR "RMM_MAX_SIZE is not initialized")
endif()

if(NOT RMM_ARCH STREQUAL fake_host)
    arm_target_linker_script(rmm-runtime "linker.lds")

    set_target_properties(rmm-runtime-lds
        PROPERTIES COMPILE_DEFINITIONS "__LINKER__")

    set_property(TARGET rmm-runtime-lds APPEND
        PROPERTY COMPILE_DEFINITIONS "GRANULE_SHIFT=U(${GRANULE_SHIFT})")

    set_property(TARGET rmm-runtime-lds APPEND
        PROPERTY COMPILE_DEFINITIONS "MAX_CPUS=UL(${MAX_CPUS})")

    set_property(TARGET rmm-runtime-lds APPEND
        PROPERTY COMPILE_DEFINITIONS "RMM_MAX_SIZE=UL(${RMM_MAX_SIZE})")

    set_property(TARGET rmm-runtime-lds APPEND
        PROPERTY COMPILE_DEFINITIONS "RMM_NUM_PAGES_PER_STACK=UL(${RMM_NUM_PAGES_PER_STACK})")
endif()

if(NOT RMM_ARCH STREQUAL fake_host)
    target_sources(rmm-runtime
        PRIVATE "core/aarch64/entry.S"
                "core/aarch64/head.S"
                "core/aarch64/helpers.S"
                "core/aarch64/run-asm.S"
                "core/aarch64/vectors.S")
else()
    target_sources(rmm-runtime
        PRIVATE "core/fake_host/runtime_core_stub.c")
endif()

target_sources(rmm-runtime
    PRIVATE "core/exit.c"
            "core/handler.c"
            "core/init.c"
            "core/inject_exp.c"
            "core/sysregs.c"
            "core/timers.c"
            "core/log.c")

target_sources(rmm-runtime
    PRIVATE "rmi/activate.c"
            "rmi/feature.c"
            "rmi/gpt.c"
            "rmi/granule.c"
            "rmi/granule_sro.c"
            "rmi/pdev.c"
            "rmi/pdev_comm.c"
            "rmi/psmmu.c"
            "rmi/realm.c"
            "rmi/rec.c"
            "rmi/rtt.c"
            "rmi/rtt_map.c"
            "rmi/rtt_unmap.c"
            "rmi/arch_dev.c"
            "rmi/run.c"
            "rmi/sro.c"
            "rmi/sro_aux_layouts.c"
            "rmi/sro_smmu.c"
            "rmi/vdev.c"
            "rmi/version.c")

if(HOST_VARIANT STREQUAL "host_cbmc")
    target_sources(rmm-runtime
        PRIVATE "core/fake_host/cbmc_run.c"
                "rsi/fake_host/cbmc_arch_dev.c"
                "rsi/fake_host/cbmc_config.c"
                "rsi/fake_host/cbmc_feature.c"
                "rsi/fake_host/cbmc_host_call.c"
                "rsi/fake_host/cbmc_memory.c"
                "rsi/fake_host/cbmc_psci.c"
                "rsi/fake_host/cbmc_realm_attest.c"
                "rsi/fake_host/cbmc_vdev.c"
                "rsi/fake_host/cbmc_version.c"
                "rsi/fake_host/cbmc_planes.c")
    # In case of 'host_cbmc' variant no further source files are added to
    # the build.
    return()
endif()

target_sources(rmm-runtime
    PRIVATE "core/run.c")

target_sources(rmm-runtime
    PRIVATE "rsi/config.c"
            "rsi/feature.c"
            "rsi/host_call.c"
            "rsi/logger.c"
            "rsi/memory.c"
            "rsi/planes.c"
            "rsi/psci.c"
            "rsi/realm_ipa_helper.c"
            "rsi/realm_attest.c"
            "rsi/vdev.c"
            "rsi/arch_dev.c"
            "rsi/version.c")

rmm_unittest_include(tests/CMakeLists.txt)
