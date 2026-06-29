/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch_features.h>
#include <arm_memory.h>
#include <debug.h>
#include <glob_data.h>
#include <pcpu_data.h>
#include <pl011.h>
#include <plat_common.h>
#include <plat_compat_mem.h>
#include <platform_api.h>
#include <rmm_el3_compat.h>
#include <rmm_el3_ifc.h>
#include <sizes.h>
#include <stdint.h>
#include <string.h>
#include <utils_def.h>
#include <xlat_low_va.h>

#define ARM_RMM_UART	MAP_REGION_FLAT(			\
				0UL,				\
				SZ_4K,				\
				(MT_DEVICE | MT_RW | MT_REALM))

#ifdef RMM_EL3_COMPAT_RESERVE_MEM
/* Calculate the size needed for the RMM reserved memory */
#define COMPAT_RESERVE_MEM_SIZE		\
	RESERVE_MEM_SIZE(RMM_MAX_GRANULES, RMM_MAX_NCOH_GRANULES, PLAT_CMN_CTX_MAX_XLAT_TABLES)

/*
 * Space to model the RMM reserved mem, used to emulate EL3 memory allocation.
 */
static unsigned char rmm_reserve_memory[COMPAT_RESERVE_MEM_SIZE] __aligned(GRANULE_SIZE);

/* Define the EL3-RMM interface compatibility callbacks */
static struct rmm_el3_compat_callbacks callbacks = {
	.reserve_mem_cb = plat_compat_reserve_memory,
};
#endif

/*
 * Local platform setup for RMM.
 *
 * This function will only be invoked during
 * warm boot and is expected to setup architecture and platform
 * components local to a PE executing RMM.
 */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
void plat_warmboot_setup(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3)
{
	/* Avoid MISRA C:2012-2.7 warnings */
	(void)x1;
	(void)x2;
	(void)x3;

	/*
	 * Ensure that the current CPU ID is valid.
	 *
	 * x0: Current CPU ID.
	 */
	if (x0 >= rmm_el3_ifc_get_num_cpus()) {
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_CPU_ID_OUT_OF_RANGE);
	}

	if (plat_cmn_warmboot_setup() != 0) {
		panic();
	}
}

/*
 * Global platform setup for RMM.
 *
 * Called once per image with the MMU disabled and the EL3 cold-boot arguments
 * in x0-x4. x4 is zero on initial boot or the retained activation token on LFA.
 * Initialize the console before checking retained global data, and reject an
 * incompatible version before rebuilding shared translation tables. Report
 * failure to EL3 without returning, or return after setting up the shared
 * platform state and the boot CPU's mappings on success.
 */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
void plat_setup(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3,
		uint64_t x4 __unused)
{
	struct memory_info *plat_memory_info;
	struct console_list *csl_list;
	struct console_info *console_ptr;
	const enum dev_coh_type type[] = {DEV_MEM_COHERENT, DEV_MEM_NON_COHERENT};
	int ret;

	/*
	 * TBD Initialize UART for early log.
	 * Map SMMUv3.
	 */
	/* coverity[misra_c_2012_rule_9_3_violation:SUPPRESS] */
	/* cppcheck-suppress misra-c2012-9.3 */
	struct xlat_mmap_region plat_regions[] = {
		ARM_RMM_UART
	};

	/* Initialize the RMM-EL3 interface*/
	ret = rmm_el3_ifc_init(x0, x1, x2, x3, xlat_low_va_shared_buf_va());
	if (ret != E_RMM_BOOT_SUCCESS) {
		rmm_el3_ifc_report_fail_to_el3(ret);
	}

	/* Initialize console first */
	ret = rmm_el3_ifc_get_console_list_pa(&csl_list);
	if (ret != 0) {
		rmm_el3_ifc_report_fail_to_el3(ret);
	}

	/* If console_info is present, we need it to be pl011 */
	if (csl_list->num_consoles != 0UL) {
		uintptr_t uart_base;
		unsigned int uart_clk, uart_baud;

		console_ptr = &csl_list->consoles[0];

		if (strncmp(console_ptr->name, "pl011", sizeof("pl011")) != 0) {
			rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_UNKNOWN_ERROR);
		}

		uart_base = console_ptr->base;
		uart_clk = (unsigned int)console_ptr->clk_in_hz;
		uart_baud = (unsigned int)console_ptr->baud_rate;

		/* RMM currently only supports one console */
		ret = pl011_init(uart_base, uart_clk, uart_baud);
		if (ret != 0) {
			rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_UNKNOWN_ERROR);
		}

		plat_regions[0].base_pa = uart_base;
		plat_regions[0].base_va = uart_base;
	}

	/* Keep the previous image's shared tables intact until compatibility is known. */
	if (!glob_data_check_version((struct glob_data *)pcpu_get_glob_data_pa())) {
		ERROR("Incompatible global data version\n");
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_INCOMPATIBLE_GLOB_DATA_VERSION);
	}

#ifdef RMM_EL3_COMPAT_RESERVE_MEM
	if (x4 != 0) {
		/* No support for LFA in compatibility mode */
		panic();
	}

	NOTICE("RMM EL3 compat memory reservation enabled.\n");

	/* Initialize the compatibility memory reservation layer */
	plat_cmn_compat_reserve_mem_init(&callbacks,
				rmm_reserve_memory,
				sizeof(rmm_reserve_memory));
#endif
	/*
	 * Carry on with the rest of the system setup.
	 * The number of added regions is 2 * num_smmus + 1:
	 * - 2 regions per each SMMUv3: smmu_base and smmu_r_base;
	 * - 1 UART region.
	 */
	ret = plat_cmn_setup(plat_regions, 1U);
	if (ret != 0) {
		ERROR("%s (%u): Failed to setup the platform (%i)\n",
			__func__, __LINE__, ret);
		rmm_el3_ifc_report_fail_to_el3(E_RMM_BOOT_UNKNOWN_ERROR);
	}

	/*
	 * Validate DRAM data and get pointer
	 * to the platform DRAM info structure
	 */
	ret = rmm_el3_ifc_get_dram_data_validated_pa(
					PLAT_ARM_MAX_MEM_BANKS,
					&plat_memory_info);
	if (ret != E_RMM_BOOT_SUCCESS) {
		ERROR("DRAM data error\n");
		rmm_el3_ifc_report_fail_to_el3(ret);
	}

	/* Set up Arm DRAM layout */
	arm_set_dram_layout(plat_memory_info);

	/* cppcheck-suppress misra-c2012-14.2 */
	for (unsigned int i = 0U; i < ARRAY_SIZE(type); i++) {
		/*
		 * Validate device address ranges data and get pointer
		 * to the platform device address ranges info structure
		 */
		ret = rmm_el3_ifc_get_dev_range_validated_pa(
						PLAT_ARM_MAX_MEM_BANKS,
						&plat_memory_info,
						type[i]);
		if (ret == E_RMM_BOOT_MANIFEST_VERSION_NOT_SUPPORTED) {
			break;
		}

		if (ret != E_RMM_BOOT_SUCCESS) {
			ERROR("Device address ranges data error\n");
			rmm_el3_ifc_report_fail_to_el3(ret);
		}

		if (plat_memory_info != NULL) {
			/* Set up Arm device address ranges layout */
			arm_set_dev_layout(plat_memory_info, type[i]);
		}
	}

	plat_warmboot_setup(x0, x1, x2, x3);
}
