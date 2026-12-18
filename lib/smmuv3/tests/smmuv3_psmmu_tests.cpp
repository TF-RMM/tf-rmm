/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <CppUTest/TestHarness.h>

extern "C" {
#include <host_rmi_wrappers.h>
#include <host_sro.h>
#include <host_utils.h>
#include <mmio.h>
#include <smc-rmi.h>
#include <smmuv3_priv.h>
#include <smmuv3_psmmu.h>
#include <status.h>
#include <string.h>
#include <test_helpers.h>
}

struct psmmu_activation {
	struct smc_result result;
	unsigned long handle;
	unsigned long donate_req;
	bool pending;
};

/* Start activation through RMI and retain its donation SRO for later completion. */
static void start_activation(struct smmuv3_dev *smmu, struct psmmu_params *params,
			     struct psmmu_activation *activation)
{
	host_rmi_psmmu_activate(smmu->ns_base_pa, params,
				&activation->handle, &activation->donate_req, &activation->result);
	activation->pending =
		unpack_return_code(activation->result.x[0]).status == RMI_INCOMPLETE;
	CHECK_TRUE(activation->pending);
	CHECK_EQUAL(PSMMU_BUSY, smmu->state);
}

/* Complete the saved donation SRO and verify that the PSMMU becomes active. */
static void finish_activation(struct smmuv3_dev *smmu, struct psmmu_activation *activation)
{
	CHECK_EQUAL(0, host_sro_drive(activation->handle, activation->result.x[0],
				    activation->donate_req));
	activation->pending = false;
	CHECK_EQUAL(PSMMU_ACTIVE, smmu->state);
}

/* Submit different valid MSI settings and require rejection without changing the owner. */
static void reject_second_activation(struct smmuv3_dev *smmu, struct psmmu_params *params,
				     const struct psmmu_params *first, unsigned long expected)
{
	struct smc_result res = {};
	unsigned long second_handle, second_req;

	params->gerr_addr = 0x4000UL;
	params->gerr_data = 0x20UL;
	params->eventq_addr = 0x5000UL;
	params->eventq_data = 0x21UL;
	params->priq_addr = 0x6000UL;
	params->priq_data = 0x22UL;
	host_rmi_psmmu_activate(smmu->ns_base_pa, params,
				&second_handle, &second_req, &res);
	UNSIGNED_LONGS_EQUAL(expected, res.x[0]);
	MEMCMP_EQUAL(first, &smmu->params, sizeof(*first));
}

TEST_GROUP(smmuv3_psmmu)
{
	struct smmuv3_dev *smmu;
	struct psmmu_params first;
	struct psmmu_params *params;
	struct psmmu_activation activation;
	unsigned int saved_features;
	uint16_t saved_irq_cfg;

	/* Boot without active PSMMUs and provide valid, distinct MSI address/data pairs. */
	TEST_SETUP()
	{
		test_helpers_init();
		test_helpers_rmm_start(0U);
		host_util_set_cpuid(0U);
		test_helpers_expect_assert_fail(false);
		activation = {};
		smmu = smmuv3_psmmu_find(host_util_get_smmu_ns_base(0U));
		CHECK_TRUE(smmu != NULL);
		CHECK_EQUAL(PSMMU_INACTIVE, smmu->state);
		saved_features = smmu->config.features;
		saved_irq_cfg = smmu->irq_cfg;
		/* Supply MSI capability independently of the platform's default IRQ mode. */
		smmu->config.features |= FEAT_MSI;
		smmu->irq_cfg = RMI_IRQ_MSI;
		first = {};
		first.flags = RMI_IRQ_MSI;
		first.gerr_addr = 0x1000UL;
		first.gerr_data = 0x10UL;
		first.eventq_addr = 0x2000UL;
		first.eventq_data = 0x11UL;
		first.priq_addr = 0x3000UL;
		first.priq_data = 0x12UL;
		params = (struct psmmu_params *)test_helpers_allocate_granules(1U);
		(void)memset(params, 0, GRANULE_SIZE);
		*params = first;
	}

	/* Finish a pending activation before releasing its donated memory and mock features. */
	TEST_TEARDOWN()
	{
		if (activation.pending) {
			finish_activation(smmu, &activation);
		}
		if (smmu->state == PSMMU_ACTIVE) {
			struct smc_result res = {};

			host_rmi_psmmu_deactivate(smmu->ns_base_pa, &res);
			CHECK_EQUAL(RMI_INCOMPLETE, unpack_return_code(res.x[0]).status);
			CHECK_EQUAL(0, host_sro_drive(res.x[1], res.x[0], res.x[2]));
		}
		smmu->config.features = saved_features;
		smmu->irq_cfg = saved_irq_cfg;
	}
};

/*
 * TC1: A rejected activation must preserve a pending activation's MSI settings.
 *
 * Public APIs tested:
 *   smc_psmmu_activate() through host_rmi_psmmu_activate().
 *
 * Aim:
 *   Prevent a second activation from redirecting the first activation's interrupts.
 *
 * Method:
 *   Start activation with GERROR 0x1000/0x10 and EVENTQ 0x2000/0x11. While it
 *   waits for donations, submit 0x4000/0x20 and 0x5000/0x21. Complete the first
 *   SRO and inspect its cached parameters and emulated interrupt registers.
 *
 * Expected results:
 *   The second activation returns RMI_BLOCKED, preserving all first-call
 *   parameters and PSMMU_BUSY. The first SRO completes successfully, programs
 *   the original MSI addresses with NS set and original data, and becomes ACTIVE.
 */
TEST(smmuv3_psmmu, busy_activation_preserves_msi)
{
	start_activation(smmu, params, &activation);
	reject_second_activation(smmu, params, &first, RMI_BLOCKED);
	CHECK_EQUAL(PSMMU_BUSY, smmu->state);
	finish_activation(smmu, &activation);
	UNSIGNED_LONGS_EQUAL(first.gerr_addr | R_IRQ_CFG0_NS_BIT,
		read64((void *)(smmu->r_base + SMMU_R_GERROR_IRQ_CFG0)));
	UNSIGNED_LONGS_EQUAL(first.gerr_data,
		read32((void *)(smmu->r_base + SMMU_R_GERROR_IRQ_CFG1)));
	UNSIGNED_LONGS_EQUAL(first.eventq_addr | R_IRQ_CFG0_NS_BIT,
		read64((void *)(smmu->r_base + SMMU_R_EVENTQ_IRQ_CFG0)));
	UNSIGNED_LONGS_EQUAL(first.eventq_data,
		read32((void *)(smmu->r_base + SMMU_R_EVENTQ_IRQ_CFG1)));
}

/*
 * TC2: A rejected activation must preserve an active PSMMU's MSI settings.
 *
 * Public APIs tested:
 *   smc_psmmu_activate() through host_rmi_psmmu_activate().
 *
 * Aim:
 *   Prevent a rejected call from modifying parameters retained by an active device.
 *
 * Method:
 *   Complete activation with GERROR 0x1000/0x10 and EVENTQ 0x2000/0x11, then
 *   submit a second activation with GERROR 0x4000/0x20 and EVENTQ 0x5000/0x21.
 *
 * Expected results:
 *   The second activation returns RMI_ERROR_INPUT. All cached parameters remain
 *   equal to the first call's values and the device remains PSMMU_ACTIVE.
 */
TEST(smmuv3_psmmu, active_activation_preserves_msi)
{
	start_activation(smmu, params, &activation);
	finish_activation(smmu, &activation);
	reject_second_activation(smmu, params, &first, RMI_ERROR_INPUT);
	CHECK_EQUAL(PSMMU_ACTIVE, smmu->state);
}

/*
 * TC3: Invalid parameters must release the activation's claim on the PSMMU.
 *
 * Public APIs tested:
 *   smc_psmmu_activate() through host_rmi_psmmu_activate().
 *
 * Aim:
 *   Ensure failed validation does not leave the device busy or block a valid retry.
 *
 * Method:
 *   Save the inactive device's parameters, submit the unaligned GERROR address
 *   0x1001, then retry with the valid address 0x1000 and finish the donation SRO.
 *
 * Expected results:
 *   The invalid call returns RMI_ERROR_INPUT, preserves the saved parameters,
 *   and leaves PSMMU_INACTIVE. The retry reaches PSMMU_ACTIVE with the requested
 *   parameters after successful SRO completion.
 */
TEST(smmuv3_psmmu, invalid_params_allow_activation_retry)
{
	struct smc_result res = {};
	struct psmmu_params saved_params = smmu->params;
	unsigned long invalid_handle, invalid_req;

	params->gerr_addr = 0x1001UL;
	host_rmi_psmmu_activate(smmu->ns_base_pa, params,
				&invalid_handle, &invalid_req, &res);
	UNSIGNED_LONGS_EQUAL(RMI_ERROR_INPUT, res.x[0]);
	CHECK_EQUAL(PSMMU_INACTIVE, smmu->state);
	MEMCMP_EQUAL(&saved_params, &smmu->params, sizeof(saved_params));
	*params = first;
	start_activation(smmu, params, &activation);
	finish_activation(smmu, &activation);
	MEMCMP_EQUAL(&first, &smmu->params, sizeof(first));
}

/*
 * TC4: Activate with an unset PRIQ MSI address when the Host leaves PRI disabled.
 *
 * Public APIs tested:
 *   smc_psmmu_activate() through host_rmi_psmmu_activate().
 *
 * Aim:
 *   Allow the Host to omit the MSI destination for an unused page request queue.
 *
 * Method:
 *   Request MSI with GERROR at 0x1000, EVENTQ at 0x2000, the PRI flag clear
 *   and the PRIQ address set to zero. Complete the activation donations.
 *
 * Expected results:
 *   Activation returns RMI_INCOMPLETE for donation and reaches PSMMU_ACTIVE
 *   when the SRO completes.
 */
TEST(smmuv3_psmmu, accepts_unset_priq_msi_with_pri_disabled)
{
	params->priq_addr = 0UL;
	start_activation(smmu, params, &activation);
	finish_activation(smmu, &activation);
}
