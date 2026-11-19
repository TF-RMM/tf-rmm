/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <app.h>
#include <app_header.h>
#include <arch_features.h>
#include <arch_helpers.h>
#include <assert.h>
#include <attest_app.h>
#include <buffer.h>
#include <debug.h>
#include <dev_assign_ide.h>
#include <dev_granule.h>
#include <feature.h>
#include <firme.h>
#include <glob_data.h>
#include <pcpu_data.h>
#include <platform_api.h>
#include <random_app.h>
#include <rmm_el3_ifc.h>
#include <run.h>
#include <s2tt.h>
#include <simd.h>
#include <smc-rmi.h>
#include <smc-rsi.h>
#include <smmuv3.h>
#include <sro_aux_layouts.h>
#include <sro_context.h>
#include <tracking_region.h>

#ifdef NDEBUG
#define RMM_BUILD_TYPE	"release"
#else
#define RMM_BUILD_TYPE	"debug"
#endif

#define VER_STRING(toolchain, major, minor, patch) \
		toolchain __STRING(major) "." \
		__STRING(minor) "." __STRING(patch)

/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
void rmm_arch_init(void)
{
	unsigned long hcrx_el2_init = HCRX_INIT;

	if (is_feat_tcr2_present()) {
		hcrx_el2_init |= HCRX_TCR2EN;
	}

	/* All access to MPAM registers from EL1/0 must be trapped by RMM */
	if (is_feat_mpam_present()) {
		unsigned long mpamidr_el1 = read_mpamidr_el1();

		if ((mpamidr_el1 & MPAMIDR_EL1_HAS_HCR_BIT) != 0UL) {
			write_mpamhcr_el2(MPAMHCR_EL2_INIT);
		}

		write_mpam2_el2(MPAM2_EL2_INIT);
	}

	SPE(write_pmscr_el2(PMSCR_EL2_INIT));

	write_cnthctl_el2(CNTHCTL_EL2_INIT);
	write_vpidr_el2(read_midr_el1());
	write_mdcr_el2(MDCR_EL2_INIT |
			INPLACE(MDCR_EL2_HPMN,
			EXTRACT(PMCR_EL0_N, read_pmcr_el0())));

	/* Enable EL1 access to sctlr2_el1 if the register is present */
	if (is_feat_sctlr2x_present()) {
		hcrx_el2_init |= HCRX_SCTLR2EN;
	}

	/* Enable FEAT_MOPS, if present, in R-EL2 and R-EL1 */
	if (is_feat_mops_present()) {
		hcrx_el2_init |= HCRX_MSCEN;
		hcrx_el2_init &= ~HCRX_MCE2;
		write_sctlr_el2(read_sctlr_el2() | SCTLR_ELx_MSCEn_BIT);
	}

	/*
	 * The PSTATE.PAN bit will be set automatically by the HW every time RMM deals with
	 * an exception from EL0 (because SCTLR_EL2_SPAN = 0). The bit is currently unset
	 * (EL0 has never been reached yet), so we have to manually set it.
	 */
	enable_pan();

	write_hcrx_el2(hcrx_el2_init);

	/* Disable BRBE at R-EL2 and prevent access to BRBE regs from R-EL1 */
	if (is_feat_brbe_present()) {
		write_brbcr_el2(BRBCR_INIT);
		write_hdfgrtr_el2((read_hdfgrtr_el2()) & (~HDFGRTR_EL2_INIT_CLEAR_MASK));
	}

	/* Configure FEAT_FGT registers */
	write_hfgrtr_el2(read_hfgrtr_el2() | HFGRTR_EL2_INIT);
	write_hfgwtr_el2(read_hfgwtr_el2() | HFGWTR_EL2_INIT);
}

/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
uint64_t rmm_warmboot_main(void)
{
	uintptr_t glob_data_pa;
	uint64_t token;

	/* Initialize glob_data_pa in the current CPU's metadata page. */
	glob_data_pa = glob_data_init(NULL);
	pcpu_set_glob_data_pa(glob_data_pa);

	/*
	 * Finish initializing the slot buffer mechanism
	 */
	slot_buf_finish_warmboot_init();

	/*
	 * Random app init
	 */
#ifdef RMM_FPU_USE_AT_REL2
	simd_context_save(get_cpu_ns_simd_context());
#endif
	random_app_init_prng();
#ifdef RMM_FPU_USE_AT_REL2
	simd_context_restore(get_cpu_ns_simd_context());
#endif
	/*
	 * Attest app init
	 */
	attest_app_init_per_cpu_instance();

	/*
	 * Stage 2 translation library initialization.
	 */
	s2tt_init();

	token = pcpu_get_region_base_pa();
	INFO("RMM warm boot complete. token=%lx\n", token);
	return token;
}

/*
 * This function is called from rmm_entry() in head.S
 * and should be defined with external linkage, no
 * compatible declaration is required.
 * Bind retained IDE state before any app or RMI entry can resume pending work.
 */
/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
uint64_t rmm_main(void)
{
	const struct plat_memory_bank *conv_banks;
	const struct plat_memory_bank *dev_ncoh_banks;
	const struct plat_memory_bank *dev_coh_banks;
	unsigned int rmm_el3_ifc_version = rmm_el3_ifc_get_version();
	unsigned int manifest_version = rmm_el3_ifc_get_manifest_version();
	unsigned long rmi_revision = rmi_get_highest_supported_version();
	unsigned long rsi_revision = rsi_get_highest_supported_version();
	unsigned long conv_bank_count;
	unsigned long dev_ncoh_bank_count;
	unsigned long dev_coh_bank_count;
	uintptr_t alloc = 0UL;
	uintptr_t glob_data_pa;
	size_t alloc_size;
	int ret;

	/*
	 * Report project name, version, build type and
	 * commit information if it is present
	 */
	NOTICE("Booting %s v.%s(%s) %s Built: %s %s with %s\n",
	       NAME, VERSION, RMM_BUILD_TYPE, COMMIT_INFO, __DATE__, __TIME__,
#ifdef __clang__
	VER_STRING("Clang ", __clang_major__, __clang_minor__,
		__clang_patchlevel__)
#else
	VER_STRING("GCC ", __GNUC__, __GNUC_MINOR__,
		__GNUC_PATCHLEVEL__)
#endif
		);

	/* Report Boot Interface version */
	NOTICE("RMM-EL3 Interface v.%u.%u\n",
		RMM_EL3_IFC_GET_VERS_MAJOR(rmm_el3_ifc_version),
		RMM_EL3_IFC_GET_VERS_MINOR(rmm_el3_ifc_version));

	/* Report Boot Manifest version */
	NOTICE("Boot Manifest Interface v.%u.%u\n",
		RMM_EL3_MANIFEST_GET_VERS_MAJOR(manifest_version),
		RMM_EL3_MANIFEST_GET_VERS_MINOR(manifest_version));

	/* Report higher supported RMI revision */
	NOTICE("RMI ABI revision v%lu.%lu\n",
	       RMI_ABI_VERSION_GET_MAJOR(rmi_revision),
	       RMI_ABI_VERSION_GET_MINOR(rmi_revision));

	/* Report higher supported RSI revision */
	NOTICE("RSI ABI revision v%lu.%lu\n",
	       RSI_ABI_VERSION_GET_MAJOR(rsi_revision),
	       RSI_ABI_VERSION_GET_MINOR(rsi_revision));

	conv_banks = plat_get_mem_banks(RMI_MEM_CATEGORY_CONVENTIONAL,
					&conv_bank_count);
	dev_ncoh_banks = plat_get_mem_banks(RMI_MEM_CATEGORY_DEV_NCOH,
					    &dev_ncoh_bank_count);
	dev_coh_banks = plat_get_mem_banks(RMI_MEM_CATEGORY_DEV_COH,
					   &dev_coh_bank_count);
	if ((conv_banks == NULL) ||
	    ((dev_ncoh_banks == NULL) && (dev_ncoh_bank_count != 0UL)) ||
	    ((dev_coh_banks == NULL) && (dev_coh_bank_count != 0UL))) {
		ERROR("Cannot retrieve platform memory banks.\n");
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_UNKNOWN_ERROR);
	}

	if (firme_init() == false) {
		INFO("FIRME interface is not available\n");
	}

	glob_data_pa = glob_data_init((struct glob_data *)pcpu_get_glob_data_pa());
	if (glob_data_pa == 0UL) {
		ERROR("Cannot initialize global data.\n");
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_NO_MEM);
	}
	pcpu_set_glob_data_pa(glob_data_pa);

	/* Resume retained IDE work with the previous image's nonce sequence. */
	dev_assign_ide_km_init(glob_data_get_ide_state());

	/* Bind struct tracking_region_data, reusing it unchanged after LFA. */
	alloc = glob_data_get_tracking_region_data_va(&alloc_size);
	if (alloc == 0UL) {
		ERROR("Cannot retrieve the VA of struct tracking_region_data.\n");
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_NO_MEM);
	}
	ret = tracking_region_indices_init(alloc, alloc_size,
					   conv_banks, conv_bank_count,
					   dev_ncoh_banks,
					   dev_ncoh_bank_count,
					   dev_coh_banks,
					   dev_coh_bank_count);
	if (ret != 0) {
		ERROR("Tracking region index initialization failed: %d\n", ret);
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_UNKNOWN_ERROR);
	}

#ifdef RMM_ALLOC_TRACKING_DATA
	ret = tracking_region_populate_from_el3(true);
#else
	ret = tracking_region_populate_from_el3(false);
#endif
	if (ret != 0) {
		ERROR("Tracking region backing allocation failed: %d\n", ret);
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_NO_MEM);
	}

	app_info_setup();
	app_framework_setup();

	simd_init();
	alloc = glob_data_get_vmids_va(&alloc_size);
	vmid_init(alloc, alloc_size);

	alloc = glob_data_get_mec_state_va(&alloc_size);
	mec_init_state(alloc, alloc_size);

	alloc = glob_data_get_sro_ctx_va(&alloc_size);
	sro_ctx_init(alloc, alloc_size, glob_data_get_sro_object_count());
	sro_aux_layouts_init();

	/* Initialize the NS SIMD context for all CPUs */
	init_all_cpus_ns_simd_context();

#ifdef RMM_FPU_USE_AT_REL2
	simd_context_save(get_cpu_ns_simd_context());
#endif

	/*
	 * Initialise the prng for this CPU, as it may be used by the attest
	 * global init during key calculation. This fuinction is also called in
	 * rmm_warmboot_main, but it is not a problem as initialisation happens
	 * only once, regardless of the number of calls to this function.
	 */
	random_app_init_prng();

	/*
	 * TODO: this function shouldn't panic!!
	 * It should be possible to startup RMM without working attestation
	 * Probably could still panic if there is an error during app management
	 */
	if (attest_app_global_init() != 0) {
		WARN("Attestation init failed.\n");
	}

#ifdef RMM_FPU_USE_AT_REL2
	/*
	 * TODO: Do not save and restore NS state. Instead after
	 * attestation init clear FPU state.
	 */
	simd_context_restore(get_cpu_ns_simd_context());
#endif

	/* Initialize SMMUv3 driver if SMMU list is available */
	alloc = glob_data_get_smmu_driv_hdl_va(&alloc_size);
	if (smmuv3_init(alloc, alloc_size) != 0) {
		ERROR("SMMUv3: Failed to initialize driver\n");
		INFO("Realm device assignment is not supported\n");
		feature_da_disable();
	}

	return rmm_warmboot_main();
}
