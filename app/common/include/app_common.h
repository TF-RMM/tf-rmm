/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef APP_COMMON_H
#define APP_COMMON_H

#ifndef __ASSEMBLER__
#include <stddef.h>
#include <stdint.h>
#endif /* __ASSEMBLER__ */
#include <utils_def.h>

/* The heap properties are encoded in a single unsigned long.
 * It is assumed that the heap_va is granule aligned, so at
 * least the lower 12 bits are always zero.
 */
#define HEAP_PAGE_COUNT_MASK ((1UL << 12U) - 1UL)
#define HEAP_VA_MASK (~HEAP_PAGE_COUNT_MASK)

#define APP_EXIT_CALL		UL(23)
#define APP_YIELD_CALL		UL(24)
#define APP_SERVICE_CALL	UL(47)

#define APP_SERVICE_PRINT				 0U
#define APP_SERVICE_RANDOM				 1U
#define APP_SERVICE_GET_REALM_ATTESTATION_KEY		 2U
#define APP_SERVICE_GET_PLATFORM_TOKEN			 3U
#define APP_SERVICE_GET_REALM_ATTEST_PUB_KEY_FROM_EL3	 4U
#define APP_SERVICE_EL3_TOKEN_SIGN_QUEUE_TRY_ENQUEUE	 5U
#define APP_SERVICE_EL3_IFC_EL3_TOKEN_SIGN_SUPPORTED	 6U
#define APP_SERVICE_WRITE_TO_NS_BUF			 7U
#define APP_SERVICE_READ_FROM_NS_BUF_ALIGNED		 8U
#define APP_SERVICE_RP_IDE_KEY_PROGRAM			 9U
#define APP_SERVICE_RP_IDE_KEY_SET_GO			10U
#define APP_SERVICE_RP_IDE_KEY_SET_STOP			11U
#define APP_SERVICE_NS_MMIO_READ_4			12U
#define APP_SERVICE_REALM_MMIO_WRITE_4			13U
#define APP_SERVICE_RP_IDE_KEY_SET_POLL			14U
#define APP_SERVICE_COUNT				15U

#define APP_SERVICE_RW_NS_BUF_SHARED		0U
#define APP_SERVICE_RW_NS_BUF_HEAP		1U

#ifndef __ASSEMBLER__

/* cppcheck-suppress misra-c2012-2.4 */
struct app_service_result {
	uint64_t x0;
	uint64_t x1;
	uint64_t x2;
	uint64_t x3;
};

struct service_get_realm_attestation_key_struct {
	size_t attest_key_buf_size;
	uint8_t attest_key_buf[GRANULE_SIZE - 8U];
};
COMPILER_ASSERT(sizeof(struct service_get_realm_attestation_key_struct) == GRANULE_SIZE);

struct service_get_realm_attestation_pub_key_struct {
	size_t attest_pub_key_buf_size;
	uint8_t attest_pub_key_buf[GRANULE_SIZE - 8U];
};
COMPILER_ASSERT(sizeof(struct service_get_realm_attestation_pub_key_struct) == GRANULE_SIZE);

struct service_get_platform_token_struct {
	size_t token_hunk_len;
	size_t remaining_len;
	uint8_t token_hunk_buf[GRANULE_SIZE - 16U];
};
COMPILER_ASSERT(sizeof(struct service_get_platform_token_struct) == GRANULE_SIZE);

struct service_rp_ide_op_struct {
	uint32_t key[8];
	uint32_t iv[2];
	uint64_t ecam_addr;
	uint16_t rp_id;
	uint64_t ide_sid;

	/* PDEV granule address, checked against the current PDEV's IDE context. */
	uint64_t owner_id;
};
COMPILER_ASSERT(sizeof(struct service_rp_ide_op_struct) <= GRANULE_SIZE);

#if ATTEST_EL3_TOKEN_SIGN
struct service_el3_token_sign_request {
	uint64_t cookie;
	uint64_t ticket;
	size_t hash_buf_len;
	uint8_t hash_buf[GRANULE_SIZE - 24U];
};
COMPILER_ASSERT(sizeof(struct service_el3_token_sign_request) == GRANULE_SIZE);

#endif

#endif /* __ASSEMBLER__ */
#endif /* APP_COMMON_H */
