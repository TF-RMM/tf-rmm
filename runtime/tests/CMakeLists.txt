#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

target_include_directories(rmm-runtime
    PRIVATE "tests")

rmm_build_unittest(NAME pdev_ide_tests
                   ADDITIONAL_TEST_GROUPS pdev_ide_lifecycle_tests
                   LIBRARIES rmm-lib-dev_assign-test_helpers
                   TARGET rmm-runtime
                   SOURCES "tests/pdev_ide_tests.cpp"
                   ITERATIONS 1)

set_tests_properties(pdev_ide_tests pdev_ide_lifecycle_tests PROPERTIES TIMEOUT 30)

# Add test functionality
rmm_build_unittest(NAME app_instance_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/app_instance_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME attest_stream_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/attest_stream_tests.cpp"
                   ITERATIONS 1)
set_tests_properties(attest_stream_tests PROPERTIES TIMEOUT 120)

rmm_build_unittest(NAME gpt_info_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/gpt_info_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME gpt_lifecycle_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/gpt_lifecycle_tests.cpp"
                   ADDITIONAL_TEST_GROUPS gpt_donation_boot_tests
                   ITERATIONS 1)

rmm_build_unittest(NAME rmm_deactivate_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rmm_deactivate_tests.cpp"
                   ADDITIONAL_TEST_GROUPS rmm_deactivate_boot_tests
                   ITERATIONS 1)

rmm_build_unittest(NAME status_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/status_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME pdev_comm_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/pdev_comm_tests.cpp"
                   ITERATIONS 1)

target_include_directories(rmm-runtime
    PRIVATE "${CMAKE_SOURCE_DIR}/ext/minicoro")

rmm_build_unittest(NAME host_da_e2e_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/host_da_e2e_tests.cpp"
                   RUN_ISOLATED_TESTS
                       pdev_secured_finish
                       pdev_ide_rsp_wait
                       pdev_yielded_abort_stop
                       pdev_failed_abort_stop
                       pdev_stop_cached_rp_ready
                       pdev_pubkey_input_validation
                       pdev_stop_copyout
                       vdev_init_operation
                       vdev_duplicate_id
                       realm_terminate_rejects_nonzero_vdev_count
                       vdev_pending_input
                       vdev_destroy_pending_lock
                       vdev_destroy_valid_ste
                       vdev_destroy_yielded_owner
                       vdev_abort_after_lock_request
                       vdev_abort_pending_lock
                       vdev_failed_lock_retained
                       vdev_error_retains_parents
                       vdev_failed_report_retained
                       vdev_error_unlock_success
                       vdev_error_unlock_failure
                       vdev_error_unlock_abort
                       vdev_error_unlock_mapped
                       vdev_freshness_lifecycle
		       vdev_validate_mapping_rejects_unlocked)

set_tests_properties(
    host_da_e2e_tests::pdev_secured_finish
    host_da_e2e_tests::pdev_ide_rsp_wait
    host_da_e2e_tests::pdev_yielded_abort_stop
    host_da_e2e_tests::pdev_failed_abort_stop
    host_da_e2e_tests::pdev_stop_cached_rp_ready
    host_da_e2e_tests::pdev_pubkey_input_validation
    host_da_e2e_tests::pdev_stop_copyout
    host_da_e2e_tests::vdev_init_operation
    host_da_e2e_tests::vdev_duplicate_id
    host_da_e2e_tests::realm_terminate_rejects_nonzero_vdev_count
    host_da_e2e_tests::vdev_pending_input
    host_da_e2e_tests::vdev_destroy_pending_lock
    host_da_e2e_tests::vdev_destroy_valid_ste
    host_da_e2e_tests::vdev_destroy_yielded_owner
    host_da_e2e_tests::vdev_abort_after_lock_request
    host_da_e2e_tests::vdev_abort_pending_lock
    host_da_e2e_tests::vdev_failed_lock_retained
    host_da_e2e_tests::vdev_error_retains_parents
    host_da_e2e_tests::vdev_failed_report_retained
    host_da_e2e_tests::vdev_error_unlock_success
    host_da_e2e_tests::vdev_error_unlock_failure
    host_da_e2e_tests::vdev_error_unlock_abort
    host_da_e2e_tests::vdev_error_unlock_mapped
    host_da_e2e_tests::vdev_freshness_lifecycle
    host_da_e2e_tests::vdev_validate_mapping_rejects_unlocked
    PROPERTIES RUN_SERIAL TRUE TIMEOUT 120)

rmm_build_unittest(NAME rsi_logger_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rsi_logger_tests.cpp"
                   ITERATIONS 10)

rmm_build_unittest(NAME rsi_vdev_info_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rsi_vdev_info_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rsi_memory_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rsi_memory_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rec_sro_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rec_sro_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME realm_sro_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/realm_sro_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME tracking_cancel_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/tracking_cancel_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME realm_bounds_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/realm_bounds_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME sro_donate_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/sro_donate_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME psmmu_sro_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/psmmu_sro_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME device_sro_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/device_sro_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME vdev_range_slot_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/vdev_range_slot_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME vdev_stream_range_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/vdev_stream_range_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME exit_esr_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/exit_esr_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_data_map_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_data_map_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_unprot_map_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_unprot_map_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_dev_map_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_dev_map_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_data_unmap_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_data_unmap_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_unprot_unmap_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_unprot_unmap_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME wfxt_exit_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/wfxt_exit_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME psci_features_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/psci_features_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_read_entry_dev_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_read_entry_dev_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME hash_algo_sha384_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/hash_algo_sha384_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME measurement_extend_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/measurement_extend_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME psci_affinity_info_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/psci_affinity_info_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_set_ripas_align_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_set_ripas_align_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_init_ripas_destroyed_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_init_ripas_destroyed_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME rtt_init_ripas_measurement_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/rtt_init_ripas_measurement_tests.cpp"
                   ITERATIONS 1)

rmm_build_unittest(NAME pdev_abort_stream_tests
                   LIBRARIES rmm-platform
                   TARGET rmm-runtime
                   SOURCES "tests/pdev_abort_stream_tests.cpp"
                   ITERATIONS 1)

set_tests_properties(pdev_abort_stream_tests
    PROPERTIES RUN_SERIAL TRUE TIMEOUT 120)
