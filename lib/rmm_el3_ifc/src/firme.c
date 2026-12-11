/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch_features.h>
#include <assert.h>
#include <debug.h>
#include <firme.h>
#include <smc-rmi.h>
#include <smc.h>
#include <stdint.h>
#include <utils_def.h>

/* cppcheck-suppress misra-c2012-9.3 */
static const unsigned int supported_firme_service_versions[FIRME_NUM_SERVICES] = {
	[FIRME_BASE_SERVICE_ID] = SUPPORTED_FIRME_BASE_VERSION,
	[FIRME_GM_SERVICE_ID] = SUPPORTED_FIRME_GM_VERSION,
	[FIRME_IDE_SERVICE_ID] = SUPPORTED_FIRME_IDE_VERSION,
	[FIRME_MECID_SERVICE_ID] = SUPPORTED_FIRME_MECID_VERSION
};

/* cppcheck-suppress misra-c2012-9.3 */
static const unsigned long firme_abis_masks[FIRME_NUM_SERVICES] = {
	[FIRME_GM_SERVICE_ID] = FIRME_GM_FR0_MASK,
	[FIRME_IDE_SERVICE_ID] = FIRME_IDE_FR0_MASK,
	[FIRME_MECID_SERVICE_ID] = FIRME_MECID_FR0_MASK
};

/* FIRME status variables. */
static unsigned int firme_el3_svc_version[FIRME_NUM_SERVICES];
static unsigned long firme_el3_svc_present_abis[FIRME_NUM_SERVICES];
static unsigned long firme_el3_svc_feat_reg1[FIRME_NUM_SERVICES];

/* GPT geometry is invariant after cold-boot discovery. */
static struct firme_gpt_geometry firme_gpt_geometry = FIRME_GPT_COMPAT_GEOMETRY;

/* Return whether discovery found all required IDE key management ABIs. */
bool firme_supports_ide_service(void)
{
	return (firme_el3_svc_present_abis[FIRME_IDE_SERVICE_ID] &
		FIRME_IDE_FR0_DEFAULT) == FIRME_IDE_FR0_DEFAULT;
}


/* Cache usable EL3 geometry independently of the GPT ABIs advertised in FR0. */
static void firme_decode_gpt_geometry(unsigned long feat_reg)
{
	unsigned long l0gptsz = EXTRACT(FIRME_GM_FR1_L0GPTSZ, feat_reg);
	unsigned long pps = EXTRACT(FIRME_GM_FR1_PPS, feat_reg);

	if ((pps > RMI_PPS_52BITS) || (EXTRACT(FIRME_GM_FR1_PGS, feat_reg) != RMI_PGS_4KB)) {
		return;
	}

	switch (l0gptsz) {
	case RMI_L0GPTSZ_30BITS:
	case RMI_L0GPTSZ_34BITS:
	case RMI_L0GPTSZ_36BITS:
	case RMI_L0GPTSZ_39BITS:
		break;
	default:
		return;
	}

	/* GPCCR_EL3.PPS and ID_AA64MMFR0_EL1.PARange use the same size encodings. */
	assert(pps <= EXTRACT(ID_AA64MMFR0_EL1_PARANGE, READ_CACHED_REG(id_aa64mmfr0_el1)));
	firme_gpt_geometry.l0gptsz = l0gptsz;
	firme_gpt_geometry.pps = pps;
	firme_gpt_geometry.from_el3 = true;
}

/* SERVICE_VERSION returns the service version or NOT_SUPPORTED in signed W0. */
static int32_t firme_read_service_version(unsigned int svc_id)
{
	return (int32_t)monitor_call(SMC_FIRME_SERVICE_VERSION, svc_id, 0UL, 0UL, 0UL, 0UL, 0UL);
}

/*
 * Cache the feature registers of a compatible service during cold boot.
 * Return the number read: zero if discovery failed, one for the ABI mask
 * alone, or two if EL3 also returned register 1.
 */
static unsigned int firme_feature_discovery(unsigned int svc_id)
{
	int32_t version;
	/* coverity[var_decl:SUPPRESS] */
	struct smc_result smc_res;
	unsigned long svc_id_bit = FIRME_BASE_FR1_SVC_BIT(svc_id);
	unsigned long mask;

	assert(svc_id < ARRAY_SIZE(firme_abis_masks));

	firme_el3_svc_present_abis[svc_id] = 0UL;
	firme_el3_svc_feat_reg1[svc_id] = 0UL;
	mask = firme_abis_masks[svc_id];

	/* Read base service feature reg 1 to see if the service is supported. */
	/* cppcheck-suppress misra-c2012-9.3 */
	struct smc_args smc_args_1 = SMC_ARGS_2(FIRME_BASE_SERVICE_ID, 1U);
	monitor_call_with_arg_res(SMC_FIRME_SERVICE_FEATURES, &smc_args_1, &smc_res);
	if (((int32_t)smc_res.x[0] != 0) || ((smc_res.x[1] & svc_id_bit) == 0UL)) {
		return 0U;
	}

	version = firme_read_service_version(svc_id);
	if (version == (int32_t)FIRME_NOT_SUPPORTED) {
		return 0U;
	}
	firme_el3_svc_version[svc_id] = (unsigned int)version & FIRME_VERSION_MASK;

	/* Check if the feature's version is supported. */
	if (FIRME_VERSION_MAJOR(firme_el3_svc_version[svc_id]) !=
	    FIRME_VERSION_MAJOR(supported_firme_service_versions[svc_id])) {
		return 0U;
	}

	/*
	 * The feature is supported, so get the supported ABIs.
	 * Supported ABIs are returned as a bitfield in feature register 0 for all
	 * services.
	 */
	/* cppcheck-suppress misra-c2012-9.3 */
	struct smc_args smc_args_2 = SMC_ARGS_2(svc_id, 0U);
	monitor_call_with_arg_res(SMC_FIRME_SERVICE_FEATURES, &smc_args_2, &smc_res);
	if ((int32_t)smc_res.x[0] != 0) {
		return 0U;
	}
	firme_el3_svc_present_abis[svc_id] = smc_res.x[1] & mask;

	/* Feature register 1 is service-specific and optional. */
	/* cppcheck-suppress misra-c2012-9.3 */
	struct smc_args smc_args_3 = SMC_ARGS_2(svc_id, 1U);

	monitor_call_with_arg_res(SMC_FIRME_SERVICE_FEATURES, &smc_args_3, &smc_res);
	if ((int32_t)smc_res.x[0] != 0) {
		return 1U;
	}

	firme_el3_svc_feat_reg1[svc_id] = smc_res.x[1];
	return 2U;
}

/*
 * Discover FIRME services and apply their feature-register requirements.
 * Return true if EL3 supports a compatible base service.
 * Called once per RMM image, with cached state initially zeroed in BSS.
 */
/* cppcheck-suppress misra-c2012-8.7 */
bool firme_init(void)
{
	int32_t version;

	/* Start with the platform geometry until firmware supplies its own. */
	firme_gpt_geometry = (struct firme_gpt_geometry)FIRME_GPT_COMPAT_GEOMETRY;
	/* Check FIRME base version support. */
	version = firme_read_service_version(FIRME_BASE_SERVICE_ID);
	if (version == (int32_t)FIRME_NOT_SUPPORTED) {
		INFO("FIRME is not supported by EL3\n");
		return false;
	}

	firme_el3_svc_version[FIRME_BASE_SERVICE_ID] =
			(unsigned int)version & FIRME_VERSION_MASK;

	/* Check that we support this version. */
	if (FIRME_VERSION_MAJOR(firme_el3_svc_version[FIRME_BASE_SERVICE_ID]) !=
	    FIRME_VERSION_MAJOR(SUPPORTED_FIRME_BASE_VERSION)) {
		INFO("FIRME base version 0x%X is not supported\n",
		     firme_el3_svc_version[FIRME_BASE_SERVICE_ID]);
		return false;
	}

	/* Discover features for all services except the base service. */
	for (unsigned int svc_id = 1U; svc_id < FIRME_NUM_SERVICES; svc_id++) {
		unsigned int reg_count = firme_feature_discovery(svc_id);

		if ((reg_count == 0U) || ((svc_id == FIRME_MECID_SERVICE_ID) &&
		    (reg_count < FIRME_MECID_FEATURE_REG_COUNT))) {
			firme_el3_svc_present_abis[svc_id] = 0UL;
			INFO("FIRME service ID 0x%X is not supported\n", svc_id);
			continue;
		}

		if ((svc_id == FIRME_GM_SERVICE_ID) && (reg_count == 2U)) {
			firme_decode_gpt_geometry(firme_el3_svc_feat_reg1[svc_id]);
		}
	}

	NOTICE("FIRME version 0x%X is supported\n", firme_el3_svc_version[FIRME_BASE_SERVICE_ID]);
	return true;
}

unsigned long get_present_abis(unsigned int service_id)
{
	assert(service_id < FIRME_NUM_SERVICES);

	return firme_el3_svc_present_abis[service_id];
}

/* cppcheck-suppress misra-c2012-8.7 */
unsigned long firme_get_feature_register(unsigned int service_id,
					 unsigned int feature_reg_idx)
{
	assert(service_id < FIRME_NUM_SERVICES);

	if (feature_reg_idx == 0U) {
		return firme_el3_svc_present_abis[service_id];
	}

	if (feature_reg_idx == 1U) {
		return firme_el3_svc_feat_reg1[service_id];
	}

	return 0UL;
}

/* All PEs share the geometry published by the boot PE. */
/* cppcheck-suppress misra-c2012-8.7 */
const struct firme_gpt_geometry *firme_get_gpt_geometry(void)
{
	return &firme_gpt_geometry;
}

/* cppcheck-suppress misra-c2012-8.7 */
uint32_t firme_get_version(unsigned char service_id)
{
	return firme_el3_svc_version[service_id];
}
