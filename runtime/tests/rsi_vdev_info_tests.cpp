/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <dev.h>
#include <smc-rsi.h>
#include <string.h>
}

TEST_GROUP(rsi_vdev_info_tests) {
};

/*
 * TC1: Report protocol data presence together with its digest.
 *
 * Public APIs tested:
 *   vdev_get_info(), the RSI_VDEV_GET_INFO output formatter.
 *
 * Aim:
 *   Keep bit 1 and the 64-byte protocol data digest consistent on every call.
 *
 * Method:
 *   Publish a 48-byte digest filled with 0xa5. Clear its length and read
 *   the same output buffer again with the original digest bytes still in the PDEV.
 *
 * Expected results:
 *   The first read sets bit 1 and returns the digest with 16 zero padding bytes.
 *   The second clears bit 1 and all 64 digest bytes.
 */
TEST(rsi_vdev_info_tests, protocol_data_presence_and_digest)
{
	struct pdev pd = {};
	struct vdev vd = {};
	struct rsi_vdev_info info;
	unsigned char expected[64] = {};

	vd.rmi_state = RMI_VDEV_STATE_LOCKED;
	pd.vca_digest.len = 48U;
	(void)memset(pd.vca_digest.value, 0xa5, pd.vca_digest.len);
	(void)memset(expected, 0xa5, pd.vca_digest.len);
	(void)memset(&info, 0xff, sizeof(info));
	vdev_get_info(&pd, &vd, &info);
	UNSIGNED_LONGS_EQUAL(1UL << 1, info.flags & (1UL << 1));
	MEMCMP_EQUAL(expected, info.protocol_data_digest, sizeof(expected));

	pd.vca_digest.len = 0U;
	(void)memset(expected, 0, sizeof(expected));
	vdev_get_info(&pd, &vd, &info);
	UNSIGNED_LONGS_EQUAL(0UL, info.flags & (1UL << 1));
	MEMCMP_EQUAL(expected, info.protocol_data_digest, sizeof(expected));
}
