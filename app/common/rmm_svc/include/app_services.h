/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app_fw_structures.h>

#ifndef APP_SERVICES_H
#define APP_SERVICES_H

#define APP_MAX_ATTEST_KEY_SIZE	1024U
COMPILER_ASSERT(APP_MAX_ATTEST_KEY_SIZE <= GRANULE_SIZE);

/* Services management */
void call_app_service(unsigned long service_id,
			  struct app_data_cfg *app_data,
			  unsigned long arg0,
			  unsigned long arg1,
			  unsigned long arg2,
			  unsigned long arg3,
			  struct app_service_result *result);

#endif /* APP_SERVICES_H */
