#
# SPDX-License-Identifier: BSD-3-Clause
# SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
#

add_executable(app_service_test_app "tests/app_service_test_app.c")
target_link_libraries(app_service_test_app PRIVATE rmm-app-common-el0_app rmm-host-el2-el0-cmn)

# Link the echo service only into this test's EL2 process.
add_executable(app_service_tests "tests/app_service_tests.cpp")
target_link_libraries(app_service_tests PRIVATE rmm-app-cmn-fw rmm-app-cmn-svc CppUTest)
target_compile_definitions(app_service_tests PRIVATE
    TEST_APP_PATH="$<TARGET_FILE:app_service_test_app>")
add_dependencies(app_service_tests app_service_test_app)
add_test(NAME app_service_tests COMMAND app_service_tests)
set_tests_properties(app_service_tests PROPERTIES TIMEOUT 30)
add_dependencies(run-unittests app_service_tests)
