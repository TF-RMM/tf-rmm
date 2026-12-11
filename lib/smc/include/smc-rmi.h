/*
 * SPDX-License-Identifier: BSD-3-Clause
 *
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SMC_RMI_H
#define SMC_RMI_H

#include <smc.h>

/*
 * This file describes the Realm Management Interface (RMI) Application Binary
 * Interface (ABI) for SMC calls made from Non-secure state to the RMM and
 * serviced by the RMM.
 */

#define MAKE_RMI_REVISION(_major, _minor)	(((_major) << UL(16)) | (_minor))
#define RMI_ABI_VERSION_GET_MAJOR(_version)	((_version) >> UL(16))
#define RMI_ABI_VERSION_GET_MINOR(_version)	((_version) & UL(0xFFFF))

#define SMC64_RMI_FID(_offset)		SMC64_STD_FID(RMI, _offset)

#define IS_SMC64_RMI_FID(_fid)		IS_SMC64_STD_FAST_IN_RANGE(RMI, _fid)

/* Command completed successfully. index is zero. */
#define RMI_SUCCESS			U(0)

/*
 * The value of a command input value caused the command to fail.
 * Index is zero.
 */
#define RMI_ERROR_INPUT			U(1)

/*
 * An attribute of a Realm does not match the expected value.
 * index varies between usages.
 */
#define RMI_ERROR_REALM			U(2)

/*
 * An attribute of a REC does not match the expected value.
 * Index is zero.
 */
#define RMI_ERROR_REC			U(3)

/*
 * On the primary RTT tree, an RTT walk terminated before reaching
 * the target RTT level, or reached an RTTE with an unexpected value.
 * index: RTT level at which the walk terminated
 *
 * If returned as output value for RMI_RTT_SET_S2AP then:
 * X1: `progress_addr` (IPA): The IPA where the RTT walk failed
 * X2: `rtt_tree` (IPA): The RTT tree where the RTT walk failed
 */
#define RMI_ERROR_RTT			U(4)

/* The command is not supported */
#define RMI_ERROR_NOT_SUPPORTED		U(5)

/* An attribute of a device does not match the expected value */
#define RMI_ERROR_DEVICE		U(6)

/* RTTE in an auxiliary RTT contained an unexpected value */
#define RMI_ERROR_RTT_AUX		U(7)

/*
 * A PSMMU Stream Table walk terminated before reaching the target level,
 * or reached an entry with an unexpected value.
 */
#define RMI_ERROR_PSMMU_ST		U(8)

/*
 * A DPT walk terminated before reaching the target level, or reached an
 * entry with an unexpected value.
 */
#define RMI_ERROR_DPT			U(9)

/* The command failed to make progress for an Implementation Defined
 * reason. The reason for the lack of progress may be temporary and may
 * be resolved without requiring any action to be taken by the Host.
 * The command did not result in any changes of system state.
 */
#define RMI_BUSY			U(10)

/* An attribute of RMM global state does not match the expected value */
#define RMI_ERROR_GLOBAL		U(11)

/* The state of a tracking region does not match the expected value */
#define RMI_ERROR_TRACKING		U(12)

/*
 * The command initiated a state transition but did not complete, leaving
 * an object in an intermediate state. The target object cannot be subject
 * to any other RMI command until this one has been completed.
 */
#define RMI_INCOMPLETE			U(13)

/*
 * The command failed to make progress due to a target object being in
 * intermediate state. An incomplete operation must be completed before this
 * one can proceed. The command did not result in any changes of system state.
 */
#define RMI_BLOCKED			U(14)

/* A GPT walk reached an entry with unexpected level */
#define RMI_ERROR_GPT			U(15)

/* An attribute of a Granule does not match the expected value */
#define RMI_ERROR_GRANULE		U(16)

/* Max number of RMI Status Errors. */
#define RMI_ERROR_COUNT_MAX		U(17)

/*
 * The number of GPRs (starting from X0) that are
 * configured by the host when a REC is created.
 */
#define REC_CREATE_NR_GPRS		U(8)

#define REC_PARAMS_FLAG_RUNNABLE	(UL(1) << 0)

/*
 * The number of GPRs (starting from X0) per voluntary exit context.
 * Per SMCCC.
 */
#define REC_EXIT_NR_GPRS		U(31)

/* RmiHashAlgorithm type */
#define RMI_HASH_SHA_256		0U
#define RMI_HASH_SHA_512		1U
#define RMI_HASH_SHA_384		2U

/* Maximum number of Interrupt Controller List Registers */
#define REC_GIC_NUM_LRS			U(16)

#ifndef CBMC
/* Maximum number of auxiliary granules required for a REC */
#define MAX_REC_AUX_GRANULES		U(16)
#define MAX_RD_AUX_GRANULES		U(9)
/* Maximum number of auxiliary planes supported */
#define MAX_AUX_PLANES			U(3)
#else /* CBMC */
#define MAX_REC_AUX_GRANULES		U(1)
#define MAX_RD_AUX_GRANULES		U(1)
#define MAX_AUX_PLANES			U(0)
#endif /* CBMC */

/* Total number of planes supported, including Plane 0 */
#define MAX_TOTAL_PLANES		(MAX_AUX_PLANES + 1U)

/* Whether Host has completed emulation for an Emulatable Data Abort */
#define REC_ENTRY_FLAG_EMUL_MMIO	(UL(1) << 0)

/* Whether to inject a Synchronous External Abort into Realm */
#define REC_ENTRY_FLAG_INJECT_SEA	(UL(1) << 1)

/* Whether to trap WFI/WFE execution by Realm */
#define REC_ENTRY_FLAG_TRAP_WFI		(UL(1) << 2)
#define REC_ENTRY_FLAG_TRAP_WFE		(UL(1) << 3)

/* Host response to RIPAS change request */
#define REC_ENTRY_FLAG_RIPAS_RESPONSE	(UL(1) << 4)

/* Host response to S2AP change request */
#define REC_ENTRY_FLAG_S2AP_RESPONSE	(UL(1) << 5)

/* Host response to device memory mapping validation request */
#define REC_ENTRY_FLAG_DEV_MEM_RESPONSE	(UL(1) << 6)

/* Whether to force control to return Plane 0 */
#define REC_ENTRY_FLAG_FORCE_P0		(UL(1) << 7)

/*
 * RmiRecExitReason represents the reason for a REC exit.
 * This is returned to NS hosts via RMI_REC_ENTER::run_ptr.
 */
#define RMI_EXIT_SYNC			U(0)
#define RMI_EXIT_IRQ			U(1)
#define RMI_EXIT_FIQ			U(2)
#define RMI_EXIT_PSCI			U(3)
#define RMI_EXIT_RIPAS_CHANGE		U(4)
#define RMI_EXIT_HOST_CALL		U(5)
#define RMI_EXIT_SERROR			U(6)
#define RMI_EXIT_S2AP_CHANGE		U(7)
#define RMI_EXIT_VDEV_VALIDATE_MAPPING	U(8)
#define RMI_EXIT_VSMMU_COMMAND		U(10)
#define RMI_EXIT_VDEV_P2P_BINDING	U(11)

/* RmiRttEntryState represents the state of an RTTE */
#define RMI_UNASSIGNED		UL(0)
#define RMI_ASSIGNED		UL(1)
#define RMI_TABLE		UL(2)
#define RMI_ASSIGNED_DEV	UL(3)
#define RMI_AUX_DESTROYED	UL(5)

/* RmiFeature enumerations */
#define RMI_FEATURE_FALSE	UL(0)
#define RMI_FEATURE_TRUE	UL(1)

/* RmiFeatureRegister0 */
#define RMI_FEATURE_REGISTER_0_INDEX			UL(0)

#define RMI_FEATURE_REGISTER_0_S2SZ_SHIFT		UL(0)
#define RMI_FEATURE_REGISTER_0_S2SZ_WIDTH		UL(8)

#define RMI_FEATURE_REGISTER_0_LPA2_SHIFT		UL(8)
#define RMI_FEATURE_REGISTER_0_LPA2_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_0_SVE_EN_SHIFT		UL(9)
#define RMI_FEATURE_REGISTER_0_SVE_EN_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_0_SVE_VL_SHIFT		UL(10)
#define RMI_FEATURE_REGISTER_0_SVE_VL_WIDTH		UL(4)

#define RMI_FEATURE_REGISTER_0_NUM_BPS_SHIFT		UL(14)
#define RMI_FEATURE_REGISTER_0_NUM_BPS_WIDTH		UL(6)

#define RMI_FEATURE_REGISTER_0_NUM_WPS_SHIFT		UL(20)
#define RMI_FEATURE_REGISTER_0_NUM_WPS_WIDTH		UL(6)

#define RMI_FEATURE_REGISTER_0_PMU_EN_SHIFT		UL(26)
#define RMI_FEATURE_REGISTER_0_PMU_EN_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_0_PMU_NUM_CTRS_SHIFT	UL(27)
#define RMI_FEATURE_REGISTER_0_PMU_NUM_CTRS_WIDTH	UL(5)

#define RMI_FEATURE_REGISTER_0_S2OASZ_SHIFT		UL(33)
#define RMI_FEATURE_REGISTER_0_S2OASZ_WIDTH		UL(8)

/* RmiFeatureRegister1 */
#define RMI_FEATURE_REGISTER_1_INDEX			UL(1)

#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_4K_SHIFT	UL(0)
#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_4K_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_16K_SHIFT	UL(1)
#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_16K_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_64K_SHIFT	UL(2)
#define RMI_FEATURE_REGISTER_1_RMI_GRAN_SZ_64K_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_HASH_SHA_256_SHIFT	UL(3)
#define RMI_FEATURE_REGISTER_1_HASH_SHA_256_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_HASH_SHA_384_SHIFT	UL(4)
#define RMI_FEATURE_REGISTER_1_HASH_SHA_384_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_HASH_SHA_512_SHIFT	UL(5)
#define RMI_FEATURE_REGISTER_1_HASH_SHA_512_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_1_MAX_RECS_ORDER_SHIFT	UL(6)
#define RMI_FEATURE_REGISTER_1_MAX_RECS_ORDER_WIDTH	UL(4)

#define RMI_FEATURE_REGISTER_1_L0GPTSZ_SHIFT		UL(10)
#define RMI_FEATURE_REGISTER_1_L0GPTSZ_WIDTH		UL(4)

#define RMI_FEATURE_REGISTER_1_PPS_SHIFT		UL(14)
#define RMI_FEATURE_REGISTER_1_PPS_WIDTH		UL(3)

/* RmiFeatureRegister2 */
#define RMI_FEATURE_REGISTER_2_INDEX			UL(2)

#define RMI_FEATURE_REGISTER_2_DA_EN_SHIFT		UL(0)
#define RMI_FEATURE_REGISTER_2_DA_EN_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_2_DA_COH_SHIFT		UL(1)
#define RMI_FEATURE_REGISTER_2_DA_COH_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_2_VSMMU_SHIFT		UL(2)
#define RMI_FEATURE_REGISTER_2_VSMMU_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_2_ATS_SHIFT		UL(3)
#define RMI_FEATURE_REGISTER_2_ATS_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_2_PDEV_MAX_VDEVS_ORDER_SHIFT	UL(4)
#define RMI_FEATURE_REGISTER_2_PDEV_MAX_VDEVS_ORDER_WIDTH	UL(4)

#define RMI_FEATURE_REGISTER_2_VDEV_KROU_SHIFT		UL(8)
#define RMI_FEATURE_REGISTER_2_VDEV_KROU_WIDTH		UL(1)

#define RMI_FEATURE_REGISTER_2_NON_TEE_STREAM_SHIFT	UL(9)
#define RMI_FEATURE_REGISTER_2_NON_TEE_STREAM_WIDTH	UL(1)

#define RMI_FEATURE_REGISTER_2_REALM_MAX_VDEVS_ORDER_SHIFT	UL(10)
#define RMI_FEATURE_REGISTER_2_REALM_MAX_VDEVS_ORDER_WIDTH	UL(5)

/* RmiFeatureRegister3 */
#define RMI_FEATURE_REGISTER_3_INDEX			UL(3)

#define RMI_FEATURE_REGISTER_3_MAX_NUM_AUX_PLANES_SHIFT UL(0)
#define RMI_FEATURE_REGISTER_3_MAX_NUM_AUX_PLANES_WIDTH UL(4)

#define RMI_FEATURE_REGISTER_3_RTT_PLANE_SHIFT		UL(4)
#define RMI_FEATURE_REGISTER_3_RTT_PLANE_WIDTH		UL(2)

#define RMI_FEATURE_REGISTER_3_RTT_S2AP_INDIRECT_SHIFT	UL(6)
#define RMI_FEATURE_REGISTER_3_RTT_S2AP_INDIRECT_WIDTH	UL(1)

/* RmiFeatureRegister4 */
#define RMI_FEATURE_REGISTER_4_INDEX			UL(4)

#define RMI_FEATURE_REGISTER_4_MEC_COUNT_SHIFT		UL(0)
#define RMI_FEATURE_REGISTER_4_MEC_COUNT_WIDTH		UL(64)


/* The RmiRipas enumeration represents realm IPA state */

/* Address where no Realm resources are mapped */
#define RMI_EMPTY	UL(0)

/* Address where private code or data owned by the Realm is mapped */
#define RMI_RAM		UL(1)

/* Address which is inaccessible to the Realm due to an action taken by the Host */
#define RMI_DESTROYED	UL(2)

/* Address where memory of an assigned Realm device is mapped */
#define RMI_DEV		UL(3)

/* RmiPmuOverflowStatus enumeration representing PMU overflow status */
#define RMI_PMU_OVERFLOW_NOT_ACTIVE	U(0)
#define RMI_PMU_OVERFLOW_ACTIVE		U(1)

/* Possible values for RmiRttPlaneFeature */
#define RMI_RTT_PLANE_AUX		UL(0)
#define RMI_RTT_PLANE_AUX_SINGLE	UL(1)
#define RMI_RTT_PLANE_SINGLE		UL(2)

/* Possible values for RMI_GRAN_SZ */
#define RMI_GRAN_SZ_4KB			UL(0)
#define RMI_GRAN_SZ_16KB		UL(1)
#define RMI_GRAN_SZ_64KB		UL(2)

/*
 * Value of Level 0 GPT entry size as encoded in GPCCR_EL3.L0GPTSZ
 * and used by RMI_FEATURE_REGISTER_1_L0GPTSZ.
 */
#define RMI_L0GPTSZ_30BITS		UL(0x0)
#define RMI_L0GPTSZ_34BITS		UL(0x4)
#define RMI_L0GPTSZ_36BITS		UL(0x6)
#define RMI_L0GPTSZ_39BITS		UL(0x9)

/* Physical granule size encodings from GPCCR_EL3.PGS. */
#define RMI_PGS_4KB			UL(0)
#define RMI_PGS_64KB			UL(1)
#define RMI_PGS_16KB			UL(2)

/*
 * Value of Protected Physical Address Size as encoded in GPCCR_EL3.PPS
 * and used by RMI_FEATURE_REGISTER_1_PPS.
 */
#define RMI_PPS_32BITS			UL(0x0)
#define RMI_PPS_36BITS			UL(0x1)
#define RMI_PPS_40BITS			UL(0x2)
#define RMI_PPS_42BITS			UL(0x3)
#define RMI_PPS_44BITS			UL(0x4)
#define RMI_PPS_48BITS			UL(0x5)
#define RMI_PPS_52BITS			UL(0x6)

/*
 * RmiResponse enumeration represents whether the Host accepted
 * or rejected a Realm request
 */
#define RMI_ACCEPT	0U
#define RMI_REJECT	1U

/*
 * RmiGptParState enumeration for the GPT info for a given PAR
 */
#define RMI_GPT_PAR_RESERVED		U(0)
#define RMI_GPT_PAR_PLAT		U(1)
#define RMI_GPT_PAR_HOST_NOT_CREATED	U(2)
#define RMI_GPT_PAR_HOST_CREATED	U(3)

/*
 * FID: 0xC4000150
 *
 * arg0: Requested interface version
 *
 * ret0: Command return status
 * ret1: Lower implemented interface revision
 * ret2: Higher implemented interface revision
 */
#define SMC_RMI_VERSION				SMC64_RMI_FID(U(0x0))

/* RmiDataMeasureContent type */
#define RMI_NO_MEASURE_CONTENT	U(0)
#define RMI_MEASURE_CONTENT	U(1)

/*
 * FID: 0xC4000153
 *
 * arg0 == RD address
 * arg1 == data address
 * arg2 == map address
 * arg3 == SRC address
 * arg4 == flags
 */
#define SMC_RMI_RTT_DATA_MAP_INIT		SMC64_RMI_FID(U(0x3))

/*
 * FID: 0xC4000156 is not used.
 */

/*
 * FID: 0xC4000157
 *
 * arg0 == RD address
 */
#define SMC_RMI_REALM_ACTIVATE			SMC64_RMI_FID(U(0x7))

/*
 * FID: 0xC4000158
 *
 * arg0 == RD address
 * arg1 == struct rmi_realm_params address
 */
#define SMC_RMI_REALM_CREATE			SMC64_RMI_FID(U(0x8))

/*
 * FID: 0xC4000201
 *
 * arg0 == RD address
 */
#define SMC_RMI_REALM_TERMINATE			SMC64_RMI_FID(U(0xB1))

/*
 * FID: 0xC4000159
 *
 * arg0 == RD address
 */
#define SMC_RMI_REALM_DESTROY			SMC64_RMI_FID(U(0x9))

/*
 * FID: 0xC400015A
 *
 * arg0 == RD address
 * arg1 == REC address
 * arg2 == struct rmm_rec address
 */
#define SMC_RMI_REC_CREATE			SMC64_RMI_FID(U(0xA))

/*
 * FID: 0xC400015B
 *
 * arg0 == REC address
 */
#define SMC_RMI_REC_DESTROY			SMC64_RMI_FID(U(0xB))

/*
 * FID: 0xC400015C
 *
 * arg0 == rec address
 * arg1 == struct rec_run address
 */
#define SMC_RMI_REC_ENTER			SMC64_RMI_FID(U(0xC))

/*
 * FID: 0xC400015D
 *
 * arg0 == RD address
 * arg1 == RTT address
 * arg2 == map address
 * arg3 == level
 */
#define SMC_RMI_RTT_CREATE			SMC64_RMI_FID(U(0xD))

/*
 * FID: 0xC400015E
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == level
 *
 * ret1 == Address (PA) of the RTT, if ret0 == RMI_SUCCESS
 *         Otherwise, undefined.
 * ret2 == Top of the non-live address region. Only valid
 *         if ret0 == RMI_SUCCESS or ret0 == (RMI_ERROR_RTT, x)
 */
#define SMC_RMI_RTT_DESTROY			SMC64_RMI_FID(U(0xE))

/*
 * FID: 0xC4000161
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == level
 *
 * ret1 == level
 * ret2 == s2tte type
 * ret3 == s2tte
 * ret4 == ripas
 * if ret0 == RMI_SUCCESS, otherwise, undefined.
 */
#define SMC_RMI_RTT_READ_ENTRY			SMC64_RMI_FID(U(0x11))

/*
 * FID: 0xC4000163
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == PA of the target REC
 * arg2 == PA of the PDEV
 * arg3 == PA of the VDEV
 * arg4 == Base of target IPA region
 * arg5 == Top of target IPA region
 *
 * ret1 == Top IPA of range whose RIPAS was modified
 */
#define SMC_RMI_RTT_DEV_VALIDATE		SMC64_RMI_FID(U(0x13))

/*
 * FID: 0xC4000164
 *
 * arg0 == PA of the calling REC
 * arg1 == Status of the PSCI request
 */
#define SMC_RMI_PSCI_COMPLETE			SMC64_RMI_FID(U(0x14))

/*
 * FID: 0xC4000165
 *
 * arg0 == Feature register index
 */
#define SMC_RMI_FEATURES			SMC64_RMI_FID(U(0x15))

/*
 * FID: 0xC4000166
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == level
 *
 * ret1 == Address(PA) of the RTT folded, if ret0 == RMI_SUCCESS
 */
#define SMC_RMI_RTT_FOLD			SMC64_RMI_FID(U(0x16))

/*
 * FID: 0xC4000168
 *
 * arg0 == RD address
 * arg1 == start address
 * arg2 == end address
 *
 * ret1 == Top of the address range where the RIPAS was updated,
 * if ret0 == RMI_SUCCESS
 */
#define SMC_RMI_RTT_INIT_RIPAS			SMC64_RMI_FID(U(0x18))

/*
 * FID: 0xC4000169
 *
 * arg0 == RD address
 * arg1 == REC address
 * arg2 == start address
 * arg3 == end address
 *
 * ret1 == Top of the address range where the RIPAS was updated,
 *	   if ret0 == RMI_SUCCESS
 */
#define SMC_RMI_RTT_SET_RIPAS			SMC64_RMI_FID(U(0x19))

/*
 * TODO: Update the documentation of new FIDs once the 1.1 spec has stabilized.
 */

/*
 * FID: 0xC400016A
 */
#define SMC_RMI_VSMMU_CREATE			SMC64_RMI_FID(U(0x1A))

/*
 * FID: 0xC400016B
 */
#define SMC_RMI_VSMMU_DESTROY			SMC64_RMI_FID(U(0x1B))

/*
 * FID: 0xC400016C
 */
#define SMC_RMI_VSMMU_MAP			SMC64_RMI_FID(U(0x1C))

/*
 * FID: 0xC400016D
 */
#define SMC_RMI_VSMMU_UNMAP			SMC64_RMI_FID(U(0x1D))

/*
 * FID: 0xC400016E
 */
#define SMC_RMI_RMM_CONFIG_SET			SMC64_RMI_FID(U(0x1E))

/*
 * FID: 0xC400016F
 */
#define SMC_RMI_PSMMU_IRQ_NOTIFY		SMC64_RMI_FID(U(0x1F))

/*
 * FIDs: 0xC4000170 - 0xC4000173 are not used.
 */

/*
 * FID: 0xC4000174
 */
#define SMC_RMI_PDEV_ABORT			SMC64_RMI_FID(U(0x24))

/*
 * FID: 0xC4000175
 */
#define SMC_RMI_PDEV_COMMUNICATE		SMC64_RMI_FID(U(0x25))

/*
 * FID: 0xC4000176
 */
#define SMC_RMI_PDEV_CREATE			SMC64_RMI_FID(U(0x26))

/*
 * FID: 0xC4000177
 */
#define SMC_RMI_PDEV_DESTROY			SMC64_RMI_FID(U(0x27))

/*
 * FID: 0xC4000178
 */
#define SMC_RMI_PDEV_GET_STATE			SMC64_RMI_FID(U(0x28))

/*
 * FID: 0xC4000179 is not used.
 */

/*
 * FID: 0xC400017A
 *
 * arg0 == PA of the first PDEV object
 * arg1 == PA of the second PDEV object
 * arg2 == Stream handle
 */
#define SMC_RMI_PDEV_STREAM_KEY_REFRESH		SMC64_RMI_FID(U(0x2A))

/*
 * FID: 0xC400017B
 */
#define SMC_RMI_PDEV_SET_PUBKEY			SMC64_RMI_FID(U(0x2B))

/*
 * FID: 0xC400017C
 */
#define SMC_RMI_PDEV_STOP			SMC64_RMI_FID(U(0x2C))

/*
 * FID: 0xC400017D
 *
 * arg0 == RD address
 * arg1 == RTT address
 * arg2 == map address
 * arg3 == level
 * arg4 == RTT Tree index
 */
#define SMC_RMI_RTT_AUX_CREATE			SMC64_RMI_FID(U(0x2D))

/*
 * FID: 0xC400017D
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == level
 * arg3 == RTT Tree index
 *
 * ret1 == Address (PA) of the RTT, if ret0 == RMI_SUCCESS
 *         Otherwise, undefined.
 * ret2 == Top of the non-live address region. Only valid
 *         if ret0 == RMI_SUCCESS or ret0 == (RMI_ERROR_RTT, x)
 */
#define SMC_RMI_RTT_AUX_DESTROY			SMC64_RMI_FID(U(0x2E))

/*
 * FID: 0xC400017F
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == level
 * arg3 == RTT Tree index
 *
 * ret1 == Address(PA) of the RTT folded, if ret0 == RMI_SUCCESS
 */
#define SMC_RMI_RTT_AUX_FOLD			SMC64_RMI_FID(U(0x2F))

/*
 * FID: 0xC4000180
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == RTT Tree index
 *
 * ret1 == index of the RTT Tree that caused a failure
 * ret2 == level of RTTE reached by a walk of the primary RTT tree
 * ret3 == state of RTTE which caused RMI_ERROR_RTT
 * ret4 == ripas of the RTTE which caused RMI_ERROR_RTT
 * if ret0 == RMI_SUCCESS, otherwise, undefined.
 */
#define SMC_RMI_RTT_AUX_MAP_PROTECTED		SMC64_RMI_FID(U(0x30))

/*
 * FID: 0xC4000181
 *
 * arg0 == RD address
 * arg1 == map address
 * arg2 == RTT Tree index
 *
 * ret1 == index of the RTT Tree that caused a failure
 * ret2 == level of RTTE reached by a walk of the primary RTT tree
 * ret3 == state of RTTE which caused RMI_ERROR_RTT
 * if ret0 == RMI_SUCCESS, otherwise, undefined.
 */
#define SMC_RMI_RTT_AUX_MAP_UNPROTECTED		SMC64_RMI_FID(U(0x31))

/*
 * FID: 0xC4000182 is not used.
 */

/*
 * FID: 0xC4000183
 * arg0 == RD address
 * arg1 == unmap address
 * arg2 == RTT Tree index
 *
 * ret1 == Top IPA of non-live RTT entries from entry at which the RTT walk terminated
 * if ret0 == RMI_SUCCESS, otherwise, undefined.
 */
#define SMC_RMI_RTT_AUX_UNMAP_PROTECTED		SMC64_RMI_FID(U(0x33))

/*
 * FID: 0xC4000184
 *
 * arg0 == RD address
 * arg1 == unmap address
 * arg2 == RTT Tree index
 *
 * ret1 == Top IPA of non-live RTT entries from entry at which the RTT walk terminated
 * ret2 == level of RTTE reached by a walk of the RTT
 * if ret0 == RMI_SUCCESS, otherwise, undefined.
 */
#define SMC_RMI_RTT_AUX_UNMAP_UNPROTECTED	SMC64_RMI_FID(U(0x34))

/*
 * FID: 0xC4000185
 */
#define SMC_RMI_VDEV_ABORT			SMC64_RMI_FID(U(0x35))

/*
 * FID: 0xC4000186
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 * arg3 == PA of the communication data structure
 */
#define SMC_RMI_VDEV_COMMUNICATE		SMC64_RMI_FID(U(0x36))

/*
 * FID: 0xC4000187
 */
#define SMC_RMI_VDEV_CREATE			SMC64_RMI_FID(U(0x37))

/*
 * FID: 0xC4000188
 */
#define SMC_RMI_VDEV_DESTROY			SMC64_RMI_FID(U(0x38))

/*
 * FID: 0xC4000189
 */
#define SMC_RMI_VDEV_GET_STATE			SMC64_RMI_FID(U(0x39))

/*
 * FID: 0xC400018A
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 *
 * ret1 == Address of assigned Granule
 */
#define SMC_RMI_VDEV_UNLOCK			SMC64_RMI_FID(U(0x3A))

/*
 * FID: 0xC400018B
 *
 * arg0 == RD address
 * arg1 == REC address
 * arg2 == Start address
 * arg3 == End address
 *
 * ret1 == Top of the address range where the S2AP was updated,
 *	   if ret0 == RMI_SUCCESS
 */
#define SMC_RMI_RTT_SET_S2AP			SMC64_RMI_FID(U(0x3B))

/*
 * The MEC protects memory owned by multiple Realms. A MEC with this policy
 * may be referred to as a Shared MEC.
 */
#define RMI_MEC_POLICY_SHARED			U(0)

/*
 * The MEC protects memory owned by a single Realm. A MEC with this policy
 * may be referred to as a Private MEC.
 */
#define RMI_MEC_POLICY_PRIVATE			U(1)

/*
 * LFA is not allowed as long as the Realm exists.
 */
#define RMI_LFA_POLICY_DISALLOW			U(0)

/*
 * LFA is allowed while the Realm exists.
 */
#define RMI_LFA_POLICY_ALLOW			U(1)

/*
 * FIDs: 0xC400018C - 0xC400018F are not used.
 */

/*
 * Revised 64-bit Arm CCA function ID range reservation is
 * 0xC400_0150 - 0xC400_02CF
 *
 * Within this range RMI FIDs allocation is split in two ranges:
 *
 * 0xC4000150 - 0xC400018F - RMI FID range1
 * 0xC4000190 - 0xC40001BF - RSI FID range
 * 0xC40001D0 - 0xC40001D3 - RMI FID range2
 */

/*
 * FID: 0xC40001D0
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 */
#define SMC_RMI_VDEV_GET_INTERFACE_REPORT	SMC64_RMI_FID(U(0x80))

/*
 * FID: 0xC40001D1
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 * arg3 == PA of VDEV parameters
 */
#define SMC_RMI_VDEV_GET_MEASUREMENTS		SMC64_RMI_FID(U(0x81))

/*
 * FID: 0xC40001D2
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 */
#define SMC_RMI_VDEV_LOCK			SMC64_RMI_FID(U(0x82))

/*
 * FID: 0xC40001D3
 *
 * arg0 == PA of the RD
 * arg1 == PA of the PDEV
 * arg2 == PA of the VDEV
 */
#define SMC_RMI_VDEV_START			SMC64_RMI_FID(U(0x83))

/*
 * FID: 0xC40001D7
 *
 * arg0 == PA of PSMMU
 * arg1 == PA of PSMMU parameters
 */
#define SMC_RMI_PSMMU_ACTIVATE			SMC64_RMI_FID(U(0x87))

/*
 * FID: 0xC40001D8
 *
 * arg0 == PA of PSMMU
 */
#define SMC_RMI_PSMMU_DEACTIVATE		SMC64_RMI_FID(U(0x88))

/*
 * FID: 0xC40001DB
 *
 * arg0 == PA of PSMMU
 * sid	== Base of StreamID range described by the Level 2 Stream Table
 */
#define SMC_RMI_PSMMU_ST_L2_CREATE		SMC64_RMI_FID(U(0x8B))

/*
 * FID: 0xC40001DC
 *
 * arg0 == PA of PSMMU
 * sid	== Base of StreamID range described by the Level 2 Stream Table
 */
#define SMC_RMI_PSMMU_ST_L2_DESTROY		SMC64_RMI_FID(U(0x8C))

/*
 * FID: 0xC400020E
 *
 * arg0 == PA of PSMMU
 * arg1 == PA of PSMMU info structure
 */
#define SMC_RMI_PSMMU_INFO			SMC64_RMI_FID(U(0xBE))

/*
 * FID: 0xC40001E1
 *
 * arg0 == Base PA of the tracking region
 * arg1 == Top of the PA region
 *
 * ret1 == Memory category (RmiMemCategory)
 * ret2 == Tracking region state (RmiTrackingRegionState)
 * ret3 == Top of the PA region for which the results apply
 */
#define SMC_RMI_GRANULE_TRACKING_GET		SMC64_RMI_FID(U(0x91))

/*
 * FID: 0xC40001E3
 *
 * arg0 == PA of the tracking region
 * arg1 == Memory category (RmiMemCategory)
 * arg2 == Tracking region state (RmiTrackingRegionState)
 */
#define SMC_RMI_GRANULE_TRACKING_SET		SMC64_RMI_FID(U(0x93))

/*
 * FID: 0xC40001EC
 *
 * arg0 == PA of configuration structure (RmiRmmConfig)
 */
#define SMC_RMI_RMM_CONFIG_GET			SMC64_RMI_FID(U(0x9C))

/*
 * FID: 0xC40001ED is not used.
 */

/*
 * FID: 0xC40001EE
 *
 *
 * ret1 == RMM state
 */
#define SMC_RMI_RMM_STATE_GET			SMC64_RMI_FID(U(0x9E))

/*
 * FID: 0xC40001EF is not used.
 */

/*
 * FID: 0xC40001F1
 *
 * arg0 == start address (PA) of the granule range
 * arg1 == end address (PA) of the granule range
 *
 * ret1 == address (PA) of the next granule after the delegated one
 */
#define SMC_RMI_GRANULE_RANGE_DELEGATE		SMC64_RMI_FID(U(0xA1))

/*
 * FID: 0xC40001F2
 *
 * arg0 == start address (PA) of the granule range
 * arg1 == end address (PA) of the granule range
 *
 * ret1 == address (PA) of the next granule after the undelegated one
 */
#define SMC_RMI_GRANULE_RANGE_UNDELEGATE	SMC64_RMI_FID(U(0xA2))

/*
 * FID: 0xC40001F3
 *
 * arg0 = PA of the region aligned to L0GPTSZ
 */
#define SMC_RMI_GPT_L1_CREATE			SMC64_RMI_FID(U(0xA3))

/*
 * FID: 0xC40001F4
 *
 * arg0 = PA of the region aligned to L0GPTSZ
 */
#define SMC_RMI_GPT_L1_DESTROY			SMC64_RMI_FID(U(0xA4))

/*
 * FID: 0xC40001F5
 *
 * arg0 == RD address
 * arg1 == Base of target IPA range
 * arg2 == Top of target IPA range
 * arg3 == flags
 * arg4 == Output address
 *
 * ret1 == Next IPA to process
 */
#define SMC_RMI_RTT_DATA_MAP			SMC64_RMI_FID(U(0xA5))

/*
 * FID: 0xC40001F6
 *
 * arg0 == RD address
 * arg1 == Base of target IPA range
 * arg2 == Top of target IPA range
 * arg3 == flags
 * arg4 == Output address
 *
 * ret1 == Top IPA of range which has been mapped
 * ret2 == RmiAddrRangeDesc - Output address range.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_SINGLE then this
 *         describes a contiguous PA range which has been unmapped
 *         from the target IPA range.
 *         If flags.oaddr_type != RMI_ADDR_TYPE_SINGLE then this
 *         value is zero.
 * ret3 == Number of entries in output address list.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_LIST then this is
 *         the number of entries which have been written to the
 *         output address list.
 *         If flags.oaddr_type != RMI_ADDR_TYPE_LIST then this
 *         value is zero.
 */
#define SMC_RMI_RTT_DATA_UNMAP			SMC64_RMI_FID(U(0xA6))

/*
 * FID: 0xC40001F7
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == PA of the VDEV
 * arg2 == Base of the target IPA range
 * arg3 == Top of the target IPA range
 * arg4 == Flags
 * arg5 == Output address set descriptor.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_SINGLE then this describes a
 *         contiguous PA range which will be mapped into the target IPA range.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_LIST then this is the PA of a
 *         Granule that holds an RMI Address List.
 *         This describes a list of PA regions which will be mapped into the
 *         target IPA range.
 *
 * ret1 == Top IPA of range which has been mapped
 */
#define SMC_RMI_RTT_DEV_MAP			SMC64_RMI_FID(U(0xA7))

/*
 * FID: 0xC40001F8
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == Base of the target IPA range
 * arg2 == Top of the target IPA range
 * arg3 == Flags
 * arg4 == Output address set descriptor.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_SINGLE then this describes a
 *         contiguous PA range which has been unmapped from the target IPA
 *         range.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_LIST then this is the PA of a
 *         Granule that holds an RMI Address List.
 *         This describes a list of PA regions which have been unmapped from the
 *         target IPA range.
 *
 * ret1 == Top IPA of range which has been mapped
 * ret2 == Output address range.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_SINGLE then this describes a
 *         contiguous PA range which has been unmapped from the target IPA
 *         range.
 *         If flags.oaddr_type != RMI_ADDR_TYPE_SINGLE then this value is zero.
 * ret3 == Number of entries in output address list.
 *         If flags.oaddr_type == RMI_ADDR_TYPE_LIST then this is the number of
 *         entries which have been written to the output address list.
 *         If flags.oaddr_type != RMI_ADDR_TYPE_LIST then this value is zero.
 */
#define SMC_RMI_RTT_DEV_UNMAP			SMC64_RMI_FID(U(0xA8))

/*
 * FID: 0xC40001F9
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == PA of the device
 * arg2 == Base of the target IPA range
 * arg3 == Top of the target IPA range
 *
 * ret1 == Top IPA of range which has been mapped
 */
#define SMC_RMI_RTT_ARCH_DEV_MAP		SMC64_RMI_FID(U(0xA9))

/*
 * FID: 0xC40001FA
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == PA of the device
 * arg2 == Base of the target IPA range
 * arg3 == Top of the target IPA range
 *
 * ret1 == Top IPA of range which has been mapped
 */
#define SMC_RMI_RTT_ARCH_DEV_UNMAP		SMC64_RMI_FID(U(0xAA))

/*
 * FID: 0xC40001FB
 *
 * arg0 == RD address
 * arg1 == Base of target IPA range
 * arg2 == Top of target IPA range
 * arg3 == RmiRttUnprotMapFlags
 * arg4 == Output address set descriptor
 *
 * ret1 == Next IPA to process
 */
#define SMC_RMI_RTT_UNPROT_MAP			SMC64_RMI_FID(U(0xAB))

/*
 * FID: 0xC40001FC
 *
 * arg0 == PA of the RD for the target Realm
 * arg1 == Base of the target IPA range
 * arg2 == Top of the target IPA range
 * arg3 == RmiRttUnmapFlags Flags
 * arg4 == RmiAddrSetDesc Output address set descriptor.
 *
 * ret0 == RmiResult Command result
 * ret1 == out_top Address Top IPA of range which has been unmapped
 * ret2 == out_range RmiAddrRangeDesc Output address range (if oaddr_type == SINGLE)
 * ret3 == out_count UInt64 Number of entries in output address list (0 for SINGLE)
 */
#define SMC_RMI_RTT_UNPROT_UNMAP		SMC64_RMI_FID(U(0xAC))

/*
 * FID: 0xC4000202
 *
 * Activate the RMM.
 * This command may initiate a Stateful RMI Operation.
 * This command may initiate a memory-transferring RMI Operation.
 */
#define SMC_RMI_RMM_ACTIVATE			SMC64_RMI_FID(U(0xB2))

/*
 * FID: 0xC400020F
 *
 * Deactivate the RMM once all Host-managed granules are undelegated.
 * This command may initiate a memory-transferring Stateful RMI Operation.
 *
 * ret0 == Command result.
 */
#define SMC_RMI_RMM_DEACTIVATE			SMC64_RMI_FID(U(0xBF))

/*
 * Possible states of the RMM. Note that some SMCs can only be
 * dispatched when state is RMM_STATE_ACTIVE.
 */
/* cppcheck-suppress misra-c2012-2.4 */
enum rmm_state {
	RMM_STATE_INIT,
	RMM_STATE_INTERMEDIATE,
	RMM_STATE_ACTIVE
};

/*
 * FID: 0xC4000203
 *
 * arg0 == Handle which identifies the operation.
 * arg1 == Flags.
 *
 * ret0 == Command result.
 * ret2 == Memory donation requirements.
 */
#define SMC_RMI_OP_CONTINUE			SMC64_RMI_FID(U(0xB3))

/*
 * FID: 0xC4000204
 *
 * arg0 == PA of PDEV stream parameters
 *
 * ret1 == PDEV stream handle
 */
#define SMC_RMI_PDEV_STREAM_CONNECT		SMC64_RMI_FID(U(0xB4))

/*
 * FID: 0xC4000205
 *
 * arg0 == PA of the first PDEV object
 * arg1 == PA of the second PDEV object
 * arg2 == Stream handle
 */
#define SMC_RMI_PDEV_STREAM_DISCONNECT		SMC64_RMI_FID(U(0xB5))

/*
 * FID: 0xC4000206
 *
 * arg0 == PA of the first PDEV object
 * arg1 == PA of the second PDEV object
 * arg2 == Stream handle
 */
#define SMC_RMI_PDEV_STREAM_COMPLETE		SMC64_RMI_FID(U(0xB6))

/*
 * FID: 0xC4000207
 *
 * arg0 == PA of the first PDEV object
 * arg1 == PA of the second PDEV object
 * arg2 == Stream handle
 */
#define SMC_RMI_PDEV_STREAM_KEY_PURGE		SMC64_RMI_FID(U(0xB7))

/*
 * FID: 0xC4000210
 *
 * arg0 == PA of the first PDEV object
 * arg1 == PA of the second PDEV object
 * arg2 == Stream handle
 *
 * ret1 == PDEV stream state
 * ret2 == PDEV stream type
 * ret3 == Per-stream count of successful key refresh operations for this IDE
 *         PDEV stream
 * ret4 == Per-stream count of successful key purge operations for this IDE PDEV
 *         stream
 */
#define SMC_RMI_PDEV_STREAM_INFO		SMC64_RMI_FID(U(0xC0))

/*
 * FID: 0xC4000208
 *
 * arg0 == Handle which identifies the operation.
 * arg1 == PA of RMI Address List.
 * arg2 == Number of entries in RMI Address List.
 *
 * ret0 == Command result.
 * ret1 == Number of Granules consumed from RMI Address List.
 * ret2 == Memory donation requirements.
 */
#define SMC_RMI_OP_MEM_DONATE			SMC64_RMI_FID(U(0xB8))

/*
 * FID: 0xC4000209
 *
 * arg0 == Handle which identifies the operation.
 * arg1 == PA of RMI Address List.
 * arg2 == Number of entries in RMI Address List.
 *
 * ret0 == Command result.
 * ret1 == Number of entries written to RMI Address List.
 */
#define SMC_RMI_OP_MEM_RECLAIM			SMC64_RMI_FID(U(0xB9))

/*
 * FID: 0xC400020A
 *
 * arg0 == Handle which identifies the operation to cancel.
 *
 * ret0 == Command result.
 */
#define SMC_RMI_OP_CANCEL			SMC64_RMI_FID(U(0xBA))

/*
 * FID: 0xC4000211
 *
 * arg0 == Base of the PAR region
 * arg1 == Top of the PAR region
 *
 * ret0 == Command result.
 * ret1 == Top of the region for which the info is returned
 * ret2 == RmiGptParState for the region[@arg0, @ret1)
 */
#define SMC_RMI_GPT_INFO			SMC64_RMI_FID(U(0xC1))


/* Size of Realm Personalization Value */
#ifndef CBMC
#define RPV_SIZE		64
#else
/*
 * Small RPV size so that `struct rd` fits in the reduced sized granule defined
 * for CBMC
 */
#define RPV_SIZE		1
#endif

/* Size of Realm Instance ID */
#ifndef CBMC
#define REALM_INSTANCE_ID_SIZE	33U
#else
#define REALM_INSTANCE_ID_SIZE	1U
#endif

/* RmiRealmFlags0 format */
#define RMI_REALM_FLAGS0_SVE_SHIFT		UL(1)
#define RMI_REALM_FLAGS0_SVE_WIDTH		UL(1)

#define RMI_REALM_FLAGS0_PMU_SHIFT		UL(2)
#define RMI_REALM_FLAGS0_PMU_WIDTH		UL(1)

#define RMI_REALM_FLAGS0_DA_SHIFT		UL(3)
#define RMI_REALM_FLAGS0_DA_WIDTH		UL(1)

#define RMI_REALM_FLAGS0_MEC_POLICY_SHIFT	UL(7)
#define RMI_REALM_FLAGS0_MEC_POLICY_WIDTH	UL(2)

#define RMI_REALM_FLAGS0_LFA_POLICY_SHIFT	UL(5)
#define RMI_REALM_FLAGS0_LFA_POLICY_WIDTH	UL(2)

/* RmiRealmFlags1 format */
#define RMI_REALM_FLAGS1_RTT_TREE_PP_SHIFT	UL(0)
#define RMI_REALM_FLAGS1_RTT_TREE_PP_WIDTH	UL(1)

#define RMI_REALM_FLAGS1_S2AP_ENC_SHIFT		UL(1)
#define RMI_REALM_FLAGS1_S2AP_ENC_WIDTH		UL(1)

/* Possible values for RmiRttS2APEncoding flag */
#define RMI_S2AP_DIRECT				UL(0)
#define RMI_S2AP_INDIRECT			UL(1)

/*
 * RmiOpMemState type
 * Values for the granules state used in
 * RMI_OP_DONATE_MEM_STATE, RMI_OP_RECLAIM_MEM_STATE
 * and RMI_ADDR_RDESC_**_STATE.
 *
 */
#define RMI_OP_MEM_STATE_WIDTH		2UL

#define RMI_OP_MEM_DELEGATED		0UL
#define RMI_OP_MEM_UNDELEGATED		1UL
#define RMI_OP_MEM_CONDITIONAL		2UL /* Only used in RMI_OP_DONATE_MEM_STATE */

/* RmiOpMemDonateReq type definitions */
#define RMI_OP_DONATE_BLK_SIZE_WIDTH	2U
#define RMI_OP_DONATE_BLK_SIZE_SHIFT	0UL

#define RMI_OP_DONATE_BLK_COUNT_WIDTH	14U
#define RMI_OP_DONATE_BLK_COUNT_SHIFT	2UL

#define RMI_OP_DONATE_MEM_CONTIG_WIDTH	1U
#define RMI_OP_DONATE_MEM_CONTIG_SHIFT	16L

#define RMI_OP_DONATE_MEM_STATE_WIDTH	RMI_OP_MEM_STATE_WIDTH
#define RMI_OP_DONATE_MEM_STATE_SHIFT	17L

/* Values for RMI_ADDR_BLK_SIZE */
#define RMI_PAGE_L3			0UL
#define RMI_BLOCK_L2			1UL
#define RMI_BLOCK_L1			2UL
#define RMI_BLOCK_L0			3UL

/* Values for RMI_OP MEM_DONATE CONTIG */
#define RMI_OP_MEM_NON_CONTIG		0UL
#define RMI_OP_MEM_CONTIG		1UL

/* RmiOpMemReclaimFlags type definitions */
#define RMI_OP_RECLAIM_MEM_STATE	BIT(0)

/* RmiContinueFlags type definitionns */
#define RMI_CONTINUE_BEYOND_FLAG	BIT(0)
#define RMI_CONTINUE_KEEP_GOING		0UL
#define RMI_CONTINUE_STOP		1UL

/* Bitfields for RmiResult type */
#define RMI_RESULT_STATUS_SHIFT		(0UL)
#define RMI_RESULT_STATUS_WIDTH		(8UL)

/* Level field shared by RmiResultDataLevel and RmiResultDataLevelAddr. */
#define RMI_RESULT_LEVEL_SHIFT		(8UL)
#define RMI_RESULT_LEVEL_WIDTH		(8UL)

/* Address field for RmiResultDataLevelAddr. */
#define RMI_RESULT_ADDR_SHIFT		(16UL)
#define RMI_RESULT_ADDR_WIDTH		(40UL)

/* Bitfields for RmiResultDataIncomplete type */
#define RMI_OP_MEM_REQ_SHIFT		(8UL)
#define RMI_OP_MEM_REQ_WIDTH		(2UL)

#define RMI_OP_CAN_CANCEL_BIT_SHIFT	(10UL)
#define RMI_OP_CAN_CANCEL_BIT_WIDTH	(1UL)

/* RmiOpMemReq type encoding */
#define RMI_OP_MEM_REQ_NONE		(0UL)
#define RMI_OP_MEM_REQ_DONATE		(1UL)
#define RMI_OP_MEM_REQ_RECLAIM		(2UL)

/* RmiOpCanCancel type encoding */
#define RMI_OP_CANNOT_CANCEL		(0UL)
#define RMI_OP_CAN_CANCEL		(1UL)

/* RmiAddrRangeDesc4KB type encoding */
#define RMI_ADDR_RDESC_4K_SZ_SHIFT	(0UL)
#define RMI_ADDR_RDESC_4K_SZ_WIDTH	(2UL)
#define RMI_ADDR_RDESC_4K_CNT_SHIFT	(2UL)
#define RMI_ADDR_RDESC_4K_CNT_WIDTH	(10UL)
#define RMI_ADDR_RDESC_4K_ADDR_SHIFT	(12UL)
#define RMI_ADDR_RDESC_4K_ADDR_WIDTH	(40UL)
#define RMI_ADDR_RDESC_4K_ST_SHIFT	(62UL)
#define RMI_ADDR_RDESC_4K_ST_WIDTH	RMI_OP_MEM_STATE_WIDTH

#define RMI_ADDR_RDESC_4K_GET_ADDR(x)				\
		(EXTRACT(RMI_ADDR_RDESC_4K_ADDR, (x)) << GRANULE_SHIFT)

#ifndef __ASSEMBLER__
/*
 * Defines member of structure and reserves space
 * for the next member with specified offset.
 */
#define SET_MEMBER_RMI	SET_MEMBER


/* Tracking Region Size with GRANULE_SIZE = 4KB */
#define RMI_GRAN_4KB_TRACKING_REGION_SIZE_1GB		UL(0)
#define RMI_GRAN_4KB_TRACKING_REGION_SIZE_2MB		UL(1)

/* Tracking Region Size with GRANULE_SIZE = 16KB */
#define RMI_GRAN_16KB_TRACKING_REGION_SIZE_32MB		UL(0)
#define RMI_GRAN_16KB_TRACKING_REGION_SIZE_64GB		UL(1)

/* Tracking Region Size with GRANULE_SIZE = 64KB */
#define RMI_GRAN_64KB_TRACKING_REGION_SIZE_512MB	UL(0)
#define RMI_GRAN_64KB_TRACKING_REGION_SIZE_4TB		UL(1)

/*
 * RmiGranuleSize enumeration values.
 */
#define RMI_GRANULE_SIZE_4KB			UL(0)
#define RMI_GRANULE_SIZE_16KB			UL(1)
#define RMI_GRANULE_SIZE_64KB			UL(2)

/* RmiRttAddrType - Address descriptor type */
#define RMI_ADDR_TYPE_NONE		UL(0)
#define RMI_ADDR_TYPE_SINGLE		UL(1)
#define RMI_ADDR_TYPE_LIST		UL(2)

/* RmiRttProtMapFlags - Flags for RTT_DATA_MAP and RTT_DEV_MAP commands */
#define RMI_RTT_PROT_MAP_FLAGS_OADDR_TYPE_WIDTH		UL(2)
#define RMI_RTT_PROT_MAP_FLAGS_OADDR_TYPE_SHIFT		UL(0)

#define RMI_RTT_PROT_MAP_FLAGS_LIST_COUNT_WIDTH		UL(14)
#define RMI_RTT_PROT_MAP_FLAGS_LIST_COUNT_SHIFT		UL(2)

/* RmiRttUnprotMapFlags - Flags for RTT_UNPROT_MAP command */
#define RMI_RTT_UNPROT_MAP_FLAGS_OADDR_TYPE_WIDTH	UL(2)
#define RMI_RTT_UNPROT_MAP_FLAGS_OADDR_TYPE_SHIFT	UL(0)

#define RMI_RTT_UNPROT_MAP_FLAGS_LIST_COUNT_WIDTH	UL(14)
#define RMI_RTT_UNPROT_MAP_FLAGS_LIST_COUNT_SHIFT	UL(2)

#define RMI_RTT_UNPROT_MAP_FLAGS_MEMATTR_WIDTH		UL(3)
#define RMI_RTT_UNPROT_MAP_FLAGS_MEMATTR_SHIFT		UL(16)

#define RMI_RTT_UNPROT_MAP_FLAGS_S2AP_WIDTH		UL(4)
#define RMI_RTT_UNPROT_MAP_FLAGS_S2AP_SHIFT		UL(19)

/* S2AP Direct Encoding bits (when indirect_s2ap is false) */
#define RMI_S2AP_DIRECT_WRITE_WIDTH		UL(1)
#define RMI_S2AP_DIRECT_WRITE_SHIFT		UL(0)

#define RMI_S2AP_DIRECT_READ_WIDTH		UL(1)
#define RMI_S2AP_DIRECT_READ_SHIFT		UL(1)

/* RmiRttUnprotUNMapFlags - Flags for RTT_UNPROT_UNMAP RTT_DATA_UNMAP RTT_DEV_UNMAP commands */
#define RMI_RTT_UNMAP_FLAGS_OADDR_TYPE_WIDTH	UL(2)
#define RMI_RTT_UNMAP_FLAGS_OADDR_TYPE_SHIFT	UL(0)

#define RMI_RTT_UNMAP_FLAGS_LIST_COUNT_WIDTH	UL(14)
#define RMI_RTT_UNMAP_FLAGS_LIST_COUNT_SHIFT	UL(2)

/*
 * The RmiRmmConfig parameters shared with the Host via
 * RMI_RMM_CONFIG_GET and RMI_RMM_CONFIG_SET.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_rmm_config {
	SET_MEMBER_RMI(unsigned long tracking_region_size, 0, 0x8);	/* Offset 0 */
	SET_MEMBER_RMI(unsigned long rmi_granule_size, 0x8, 0x1000);	/* Offset 16 */
};

/* RmiTrackingRegionState type */
#define RMI_TRACKING_RESERVED		U(0)
#define RMI_TRACKING_NONE		U(1)
#define RMI_TRACKING_FINE		U(2)
#define RMI_TRACKING_COARSE		U(3)
#define RMI_TRACKING_INTERMEDIATE	U(4)

/* RmiMemCategory type */
#define RMI_MEM_CATEGORY_CONVENTIONAL	U(0)
#define RMI_MEM_CATEGORY_DEV_NCOH	U(1)
#define RMI_MEM_CATEGORY_DEV_COH	U(2)
#define RMI_MEM_CATEGORY_NONE		U(3)

/*
 * RmiRmmState
 * RMM state
 * Width: 8 bits
 */
#define RMI_RMM_STATE_INIT			U(0)
#define RMI_RMM_STATE_ACTIVE			U(1)

/*
 * The Realm attribute parameters are shared by the Host via
 * RMI_REALM_CREATE::params_ptr. The values can be observed or modified
 * either by the Host or by the Realm.
 */
struct rmi_realm_params {
	/* Flags */
	SET_MEMBER_RMI(unsigned long flags0, 0, 0x8);			/* Offset 0 */
	/* Requested IPA width */
	SET_MEMBER_RMI(unsigned int s2sz, 0x8, 0x10);			/* 0x8 */
	/* Requested SVE vector length */
	SET_MEMBER_RMI(unsigned int sve_vl, 0x10, 0x18);		/* 0x10 */
	/* Requested number of breakpoints */
	SET_MEMBER_RMI(unsigned int num_bps, 0x18, 0x20);		/* 0x18 */
	/* Requested number of watchpoints */
	SET_MEMBER_RMI(unsigned int num_wps, 0x20, 0x28);		/* 0x20 */
	/* Requested number of PMU counters */
	SET_MEMBER_RMI(unsigned int pmu_num_ctrs, 0x28, 0x30);		/* 0x28 */
	/* Measurement algorithm */
	SET_MEMBER_RMI(unsigned char algorithm, 0x30, 0x38);		/* 0x30 */
	/* Number of auxiliary Planes */
	SET_MEMBER_RMI(unsigned int num_aux_planes, 0x38, 0x400);	/* 0x38 */
	/* Realm Personalization Value */
	SET_MEMBER_RMI(unsigned char rpv[RPV_SIZE], 0x400, 0x440);	/* 0x400 */
	/*
	 * If ATS is enabled, determines the stage 2 translation used by devices
	 * assigned to the Realm.
	 */
	SET_MEMBER_RMI(unsigned long ats_plane, 0x440, 0x808);		/* 0x440 */

	SET_MEMBER_RMI(struct {
			/* Realm Translation Table base */
			unsigned long rtt_base;				/* 0x808 */
			/* RTT starting level */
			long rtt_level_start;				/* 0x810 */
			/* Number of starting level RTTs */
			unsigned int rtt_num_start;			/* 0x818 */
		   }, 0x808, 0x820);
	/* RmiRealmFlags1 */
	SET_MEMBER_RMI(unsigned long flags1, 0x820, 0x828);		/* 0x820 */
	/* Maximum number of VDEVs which can be associated with the Realm. */
	SET_MEMBER_RMI(unsigned long max_num_vdevs, 0x828, 0xF80);	/* 0x828 */
	/* Base address of auxiliary RTTs */
	SET_MEMBER_RMI(unsigned long aux_rtt_base[3], 0xF80, 0x1000);	/* 0xF80 */
};

/*
 * The REC attribute parameters are shared by the Host via
 * RMI_REC_CREATE::params_ptr. The values can be observed or modified
 * either by the Host or by the Realm which owns the REC.
 */
struct rmi_rec_params {
	/* Flags */
	SET_MEMBER_RMI(unsigned long flags, 0, 0x100);	/* Offset 0 */
	/* MPIDR of the REC */
	SET_MEMBER_RMI(unsigned long mpidr, 0x100, 0x200);	/* 0x100 */
	/* Program counter */
	SET_MEMBER_RMI(unsigned long pc, 0x200, 0x300);	/* 0x200 */
	/* General-purpose registers */
	SET_MEMBER_RMI(unsigned long gprs[REC_CREATE_NR_GPRS], 0x300, 0x1000); /* 0x300 */
};

/*
 * Structure contains data passed from the Host to the RMM on REC entry
 */
struct rmi_rec_enter {
	/* Flags */
	SET_MEMBER_RMI(unsigned long flags, 0, 0x200);	/* Offset 0 */
	/* General-purpose registers */
	SET_MEMBER_RMI(unsigned long gprs[REC_EXIT_NR_GPRS], 0x200, 0x300); /* 0x200 */
};

/*
 * RmiRecExitFlags
 * Fieldset contains flags provided by the RMM during REC exit.
 * Width: 64 bits
 */
#define RMI_REC_EXIT_FLAGS_RIPAS_DEV_SHARED_SHIFT	U(0)
#define RMI_REC_EXIT_FLAGS_RIPAS_DEV_SHARED_WIDTH	U(1)

/*
 * Structure contains data passed from the RMM to the Host on REC exit
 */
struct rmi_rec_exit {
	/* Exit reason */
	SET_MEMBER_RMI(unsigned long exit_reason, 0, 0x100);/* Offset 0 */
	SET_MEMBER_RMI(struct {
			/* Exception Syndrome Register */
			unsigned long esr;		/* 0x100 */
			/* Fault Address Register */
			unsigned long far;		/* 0x108 */
			/* Hypervisor IPA Fault Address register */
			unsigned long hpfar;		/* 0x110 */
			/* Index of RTT tree active at time of exit */
			unsigned long rtt_tree;		/* 0x118 */
			/* Level of requested RTT */
			long rtt_level;			/* 0x120 */
		   }, 0x100, 0x200);
	/* General-purpose registers */
	SET_MEMBER_RMI(unsigned long gprs[REC_EXIT_NR_GPRS], 0x200, 0x400); /* 0x200 */
	SET_MEMBER_RMI(struct {
			/* Counter-timer Physical Timer Control Register */
			unsigned long cntp_ctl;		/* 0x400 */
			/* Counter-timer Physical Timer CompareValue Register */
			unsigned long cntp_cval;	/* 0x408 */
			/* Counter-timer Virtual Timer Control Register */
			unsigned long cntv_ctl;		/* 0x410 */
			/* Counter-timer Virtual Timer CompareValue Register */
			unsigned long cntv_cval;	/* 0x418 */
		   }, 0x400, 0x500);
	SET_MEMBER_RMI(struct {
			/* Base address of pending RIPAS change */
			unsigned long ripas_base;	/* 0x500 */
			/* Size of pending RIPAS change */
			unsigned long ripas_top;	/* 0x508 */
			/* RIPAS value of pending RIPAS change */
			unsigned char ripas_value;	/* 0x510 */
		   }, 0x500, 0x520);
	SET_MEMBER_RMI(struct {
			/* Base addr of target region for pending S2AP change */
			unsigned long s2ap_base; /* 0x520 */
			/* Top addr of target region for pending S2AP change */
			unsigned long s2ap_top; /* 0x528 */
			/* Virtual device ID 1 */
			unsigned long vdev_id_1; /* 0x530 */
			/* Virtual device ID 2 */
			unsigned long vdev_id_2; /* 0x538 */
			/* Base IPA of target region for VDEV mapping validation */
			unsigned long dev_mem_base; /* 0x540 */
			/* Top IPA of target region for VDEV mapping validation */
			unsigned long dev_mem_top; /* 0x548 */
			/* Base PA of device memory region */
			unsigned long dev_mem_pa; /* 0x550 */
		   }, 0x520, 0x600);

	/* Host call immediate value */
	SET_MEMBER_RMI(unsigned int imm, 0x600, 0x608);
	/* UInt64: Plane Index */
	SET_MEMBER_RMI(unsigned long plane, 0x608, 0x700);
	/* PMU overflow status */
	SET_MEMBER_RMI(unsigned long pmu_ovf_status, 0x700, 0x800);
};

/*
 * Structure contains shared information between RMM and Host
 * during REC entry and REC exit.
 */
struct rmi_rec_run {
	/* Entry information */
	SET_MEMBER_RMI(struct rmi_rec_enter enter, 0, 0x800);	/* Offset 0 */
	/* Exit information */
	SET_MEMBER_RMI(struct rmi_rec_exit exit, 0x800, 0x1000);/* 0x800 */
};

/*
 * RmiPdevSpdm
 * Represents whether communication with the device uses SPDM.
 * Width: 1 bit
 */
#define RMI_PDEV_SPDM_FALSE			U(0)
#define RMI_PDEV_SPDM_TRUE			U(1)


/*
 * RmiPdevCoherent
 * Represents the device access is non-coherent or coherent
 * Width: 1 bit
 */
#define RMI_PDEV_COHERENT_FALSE			U(0)
#define RMI_PDEV_COHERENT_TRUE			U(1)

/*
 * RmiPdevEvent
 * Represents physical device event.
 * Width: 8 bits
 */
#define RMI_PDEV_EVENT_IDE_KEY_REFRESH		U(0)

/*
 * RmmPdevState
 * Represents the state of a PDEV
 * Width: 8 bits
 */
#define RMI_PDEV_STATE_NEW			U(0)
#define RMI_PDEV_STATE_NEEDS_KEY		U(1)
#define RMI_PDEV_STATE_HAS_KEY			U(2)
#define RMI_PDEV_STATE_READY			U(3)
#define RMI_PDEV_STATE_STOPPED			U(4)
#define RMI_PDEV_STATE_ERROR			U(5)

/*
 * RmiPdevCoherent
 * Coherency of device accesses
 * Width: 1 bits
 */
#define RMI_NCOH				U(0)
#define RMI_COH					U(1)

/*
 * RmiSignatureAlgorithm
 * Represents signature algorithm used in PDEV set key RMI call.
 * Width: 8 bits
 */
#define RMI_SIGNATURE_ALGORITHM_RSASSA_3072	U(0)
#define RMI_SIGNATURE_ALGORITHM_ECDSA_P256	U(1)
#define RMI_SIGNATURE_ALGORITHM_ECDSA_P384	U(2)

#define RMI_ALGORITHM_RSASSA_3072_LEN	U(384)
#define RMI_ALGORITHM_ECDSA_P256_LEN	U(65)
#define RMI_ALGORITHM_ECDSA_P384_LEN	U(97)

/*
 * RmiDevCommEnterStatus (Name in Spec RmiDevCommStatus)
 * Represents status passed from the Host to the RMM during device communication.
 * Width: 8 bits
 */
#define RMI_DEV_COMM_ENTER_STATUS_NONE		U(0)
#define RMI_DEV_COMM_ENTER_STATUS_RESPONSE	U(1)
#define RMI_DEV_COMM_ENTER_STATUS_ERROR		U(2)

/*
 * RmiDevCommEnter
 * This structure contains data passed from the Host to the RMM during device
 * communication.
 * Width: 256 (0x100) bytes
 */
struct rmi_dev_comm_enter {
	/* RmiDevCommEnterStatus: Status of device transaction */
	SET_MEMBER_RMI(unsigned char status, 0, 0x8);
	/* Address: Address of request buffer */
	SET_MEMBER_RMI(unsigned long req_addr, 0x8, 0x10);
	/* Address: Address of response buffer */
	SET_MEMBER_RMI(unsigned long resp_addr, 0x10, 0x18);
	/* UInt64: Amount of valid data in response buffer in bytes */
	SET_MEMBER_RMI(unsigned long resp_len, 0x18, 0x100);
};

/*
 * RmiDevCommExitFlags
 * Fieldset contains flags provided by the RMM during a device transaction.
 * Width: 64 bits
 */
#define RMI_DEV_COMM_EXIT_FLAGS_REQ_CACHE_BIT		(UL(1) << 0U)
#define RMI_DEV_COMM_EXIT_FLAGS_RSP_CACHE_BIT		(UL(1) << 1U)
#define RMI_DEV_COMM_EXIT_FLAGS_REQ_SEND_BIT		(UL(1) << 2U)
#define RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT		(UL(1) << 3U)
#define RMI_DEV_COMM_EXIT_FLAGS_RSP_RESET_BIT		(UL(1) << 4U)
#define RMI_DEV_COMM_EXIT_FLAGS_MULTI_BIT		(UL(1) << 5U)
#define RMI_DEV_COMM_EXIT_FLAGS_STREAM_WAIT_BIT		(UL(1) << 6U)

/*
 * RmiDevCommObject
 * This represents identifier of a device communication object which the Host is
 * requested to cache.
 * Width: 8 bits
 */
#define RMI_DEV_COMM_OBJECT_PROTOCOL_DATA	U(0)
#define RMI_DEV_COMM_OBJECT_IDENTITY		U(1)
#define RMI_DEV_COMM_OBJECT_MEASUREMENTS	U(2)
#define RMI_DEV_COMM_OBJECT_INTERFACE_REPORT	U(3)

/*
 * RmiDevCommProtocol
 * Represents the protocol used for device communication.
 * Width: 8 bits
 */
#define RMI_DEV_COMM_PROTOCOL_SPDM		U(0)
#define RMI_DEV_COMM_PROTOCOL_SECURE_SPDM	U(1)

/*
 * RmiDevCommExit
 * This structure contains data passed from the RMM to the Host during device
 * communication.
 * Width: 256 (0x100) bytes.
 */
struct rmi_dev_comm_exit {
	/*
	 * RmiDevCommExitFlags: Flags indicating the actions the host is
	 * requested to perform
	 */
	SET_MEMBER_RMI(unsigned long flags, 0, 0x8);
	/*
	 * UInt64: If flags.cache_req is true, offset in the device request
	 * buffer to the start of data to be cached, in bytes
	 */
	SET_MEMBER_RMI(unsigned long cache_req_offset, 0x8, 0x10);
	/*
	 * UInt64: If flags.cache_req is true, amount of device request data to
	 * be cached, in bytes
	 */
	SET_MEMBER_RMI(unsigned long cache_req_len, 0x10, 0x18);
	/*
	 * UInt64: If flags.cache_rsp is true, offset in the device response
	 * buffer to the start of data to be cached, in bytes
	 */
	SET_MEMBER_RMI(unsigned long cache_rsp_offset, 0x18, 0x20);
	/*
	 * UInt64: If flags.cache_rsp is true, amount of device response data to
	 * be cached, in bytes.
	 */
	SET_MEMBER_RMI(unsigned long cache_rsp_len, 0x20, 0x28);
	/*
	 * RmiDevCommObject: If flags.cache_req is true and / or flags.cache_rsp
	 * is true, identifier for the object to be cachedIf flags.cache_rsp is
	 * true, amount of device response data to be cached, in bytes.
	 */
	SET_MEMBER_RMI(unsigned char cache_obj_id, 0x28, 0x30);
	/* RmiDevCommProtocol: If flags.send is true, type of request */
	SET_MEMBER_RMI(unsigned char protocol, 0x30, 0x38);
	/*
	 * UInt64: If flags.req_send is true, amount of time to wait before
	 * sending the request, in microseconds.
	 */
	SET_MEMBER_RMI(unsigned char req_delay, 0x38, 0x40);
	/*
	 * UInt64: If flags.send is true, amount of valid data in request buffer
	 * in bytes
	 */
	SET_MEMBER_RMI(unsigned long req_len, 0x40, 0x48);
	/*
	 * UInt64: If flags.wait is true, amount of time to wait for device
	 * response in milliseconds
	 */
	SET_MEMBER_RMI(unsigned long timeout, 0x48, 0x100);
};

/*
 * RmiDevCommData
 * This structure contains data structure shared between Host and RMM for
 * device communication.
 * Width: 4096 (0x1000) bytes.
 */
#define RMI_DEV_COMM_ENTER_OFFSET		0x0
#define RMI_DEV_COMM_EXIT_OFFSET		0x800
#define RMI_DEV_COMM_DATA_SIZE			0x1000

/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_dev_comm_data {
	/* RmiDevCommEnter: Entry information */
	SET_MEMBER_RMI(struct rmi_dev_comm_enter enter,
		       RMI_DEV_COMM_ENTER_OFFSET, RMI_DEV_COMM_EXIT_OFFSET);
	/* RmiDevCommExit: Exit information */
	SET_MEMBER_RMI(struct rmi_dev_comm_exit exit,
		       RMI_DEV_COMM_EXIT_OFFSET, RMI_DEV_COMM_DATA_SIZE);
};

/*
 * RmiAddressRange
 * This structure contains base and top value of an address range.
 * Width: 16 (0x10) bytes.
 */
struct rmi_address_range {
	/* Address: Base of the address range (inclusive) */
	SET_MEMBER_RMI(unsigned long base, 0, 0x8);
	/* Address: Top of the address range (exclusive) */
	SET_MEMBER_RMI(unsigned long top, 0x8, 0x10);
};

/*
 * RmiPdevCategory
 * PDEV category
 * Width: 2 bits
 */
#define RMI_PDEV_ROOTPORT			U(0)
#define RMI_PDEV_ENDPOINT_ACCEL_OFF_CHIP	U(1)
#define RMI_PDEV_ENDPOINT_ACCEL_ON_CHIP		U(2)

/*
 * RmiPdevFlags
 * Flags provided by the Host during PDEV creation
 * Width: 64 bits
 */
/* RmiPdevSpdm: Bit 0 */
#define RMI_PDEV_FLAGS_SPDM_SHIFT		UL(0)
#define RMI_PDEV_FLAGS_SPDM_WIDTH		UL(1)
/* RmiPdevCategory: Bits 2:1 */
#define RMI_PDEV_FLAGS_CATEGORY_SHIFT		UL(1)
#define RMI_PDEV_FLAGS_CATEGORY_WIDTH		UL(2)

/*
 * RmiPdevParams
 * Parameters provided by the Host during PDEV creation
 * Width: 4096 (0x1000) bytes.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_pdev_params {
	/* RmiPdevFlags: Flags */
	SET_MEMBER_RMI(unsigned long flags, 0x0, 0x8);
	/* Bits64: Host bridge base */
	SET_MEMBER_RMI(unsigned long hb_base, 0x8, 0x10);
	/* Bits64: Physical device identifier */
	SET_MEMBER_RMI(unsigned long pdev_id, 0x10, 0x18);
	/* Bits64: Routing identifier */
	SET_MEMBER_RMI(unsigned long routing_id, 0x18, 0x20);
	/* UInt64: Device identity index */
	SET_MEMBER_RMI(unsigned long id_index, 0x20, 0x28);
	/* Bits32: Base of requester ID range (inclusive). */
	SET_MEMBER_RMI(unsigned int rid_base, 0x28, 0x30);
	/* Bits32: Top of requester ID range (exclusive). */
	SET_MEMBER_RMI(unsigned int rid_top, 0x30, 0x38);
	/* RmiHashAlgorithm: Algorithm used to generate device digests */
	SET_MEMBER_RMI(unsigned char hash_algo, 0x38, 0x1000);
};

/* Max length of public key data passed in rmi_public_key_params */
#define PUBKEY_PARAM_KEY_LEN_MAX	RMI_ALGORITHM_RSASSA_3072_LEN

/* Max length of public key metadata passed in rmi_public_key_params */
#define PUBKEY_PARAM_METADATA_LEN_MAX	U(1024)

/*
 * RmiPublicKeyParams
 * This structure contains public key parameters.
 * Width: 4096 (0x1000) bytes.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_public_key_params {
	/* Address of public key data */
	SET_MEMBER_RMI(unsigned long key_addr, 0x0, 0x400);
	/* Address of key metadata */
	SET_MEMBER_RMI(unsigned long metadata_addr, 0x400, 0x800);
	/* Length of key data in bytes */
	SET_MEMBER_RMI(unsigned long key_len, 0x800, 0x808);
	/* Length of key metadata in bytes */
	SET_MEMBER_RMI(unsigned long metadata_len, 0x808, 0x1000);
};

/*
 * RmiVdevFlags
 * Flags provided by the Host during VDEV creation
 * Width: 64 bits
 */
/* RmiFeature: Whether device uses a VSMMU */
#define RMI_VDEV_FLAGS_VSMMU_SHIFT		UL(0)
#define RMI_VDEV_FLAGS_VSMMU_WIDTH		UL(1)

/*
 * RmmVdevState
 * Represents the state of the VDEV
 * Width: 8 bits
 */
#define RMI_VDEV_STATE_NEW			U(0)
#define RMI_VDEV_STATE_UNLOCKED			U(1)
#define RMI_VDEV_STATE_LOCKED			U(2)
#define RMI_VDEV_STATE_STARTED			U(3)
#define RMI_VDEV_STATE_ERROR			U(4)
#define RMI_VDEV_STATE_KEY_REFRESH		U(5)
#define RMI_VDEV_STATE_KEY_PURGE		U(6)

/* Maximum number of aux granules paramenter passed to VDEV create */
#define VDEV_PARAM_AUX_GRANULES_MAX		U(32)

#ifndef CBMC
#define RMI_VDEV_PARAMS_ADDR_RANGE_MAX 8U
#else /* CBMC */
#define RMI_VDEV_PARAMS_ADDR_RANGE_MAX 1U
#endif /* CBMC */

/*
 * RmiVdevParams
 * Parameters provided by the Host during VDEV creation
 * Width: 4096 (0x1000) bytes.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_vdev_params {
	/* RmiVdevFlags: Flags */
	SET_MEMBER_RMI(unsigned long flags, 0x0, 0x8);
	/* Bits64: Virtual device identifier */
	SET_MEMBER_RMI(unsigned long vdev_id, 0x8, 0x10);
	/* Bits64: TDI identifier */
	SET_MEMBER_RMI(unsigned long tdi_id, 0x10, 0x20);
	/* Address: PA of VSMMU. */
	SET_MEMBER_RMI(unsigned long vsmmu_addr, 0x20, 0x28);
	/* Bits64: Virtual Stream Identifier. */
	SET_MEMBER_RMI(unsigned long vsid, 0x28, 0x30);
	/* UInt64: Number of device address ranges. */
	SET_MEMBER_RMI(unsigned long num_addr_range, 0x30, 0x200);
	/* RmiAddrRange: Device address ranges. */
	SET_MEMBER_RMI(struct rmi_address_range addr_range[RMI_VDEV_PARAMS_ADDR_RANGE_MAX],
		0x200, 0x1000);
};

/*
 * RmiVdevMeasureFlags
 * Fieldset contains flags which describe properties of device measurements.
 * Width: 64 bits
 */
/* RmiVdevMeasureRaw */
#define RMI_VDEV_MEASURE_FLAGS_RAW_SHIFT	U(0)
#define RMI_VDEV_MEASURE_FLAGS_RAW_WIDTH	U(1)

#define VDEV_MEAS_PARAM_NONCE_LEN		U(32)

/*
 * RmiVdevMeasureParams
 * This structure contains device measurement parameters.
 * Width: 4096 (0x1000) bytes.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_vdev_measure_params {
	/* RmiVdevMeasureFlags: Properties of device measurements */
	SET_MEMBER_RMI(unsigned long flags, 0, 0x100);
	/* Bits256: Nonce value used in measurement requests */
	SET_MEMBER_RMI(unsigned char nonce[VDEV_MEAS_PARAM_NONCE_LEN], 0x100, 0x1000);
};

/*
 * RmmVdevDmaState
 * Represents the state of DMA for a VDEV.
 * Width: 8 bits
 */
#define RMI_VDEV_DMA_DISABLED		U(0)
#define RMI_VDEV_DMA_ENABLED		U(1)

/* The members of the RmiPsmmuParams structure */
struct psmmu_params {
	/* Flags */
	SET_MEMBER(unsigned long flags, 0, 0x8);		/* Offset 0 */
	/* Physical MSI address of the GERROR interrupt */
	SET_MEMBER(unsigned long gerr_addr, 0x8, 0x10);		/* 0x8 */
	/* Physical MSI data of the GERROR interrupt */
	SET_MEMBER(unsigned long gerr_data, 0x10, 0x18);	/* 0x10 */
	/* Physical MSI address of the EVENTQ interrupt */
	SET_MEMBER(unsigned long eventq_addr, 0x18, 0x20);	/* 0x18 */
	/* Physical MSI data of the EVENTQ interrupt */
	SET_MEMBER(unsigned long eventq_data, 0x20, 0x28);	/* 0x20 */
	/* Physical MSI address of the PRIQ interrupt */
	SET_MEMBER(unsigned long priq_addr, 0x28, 0x30);	/* 0x28 */
	/* Physical MSI data of the PRIQ interrupt */
	SET_MEMBER(unsigned long priq_data, 0x30, 0x38);	/* 0x30 */
};

/*
 * RmiPsmmuParams
 * This structure contains PSMMU parameters.
 * Width: 4096 (0x1000) bytes.
 */
#define RESERVED_NUM	(0x1000UL - sizeof(struct psmmu_params))

/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_psmmu_params {
	struct psmmu_params params;
	unsigned char reserved[RESERVED_NUM];
};

/*
 * RmmPsmmuState
 * Represents the state of a PSMMU.
 */
#define PSMMU_INACTIVE	U(0)
#define PSMMU_BUSY	U(1)
#define PSMMU_ACTIVE	U(2)

/*
 * RmiPsmmuFlags
 * Contains flags provided by the Host during PSMMU activation.
 * Width: 64 bits
 */
#define RMI_PSMMU_FLAGS_IRQ_CFG_SHIFT			U(0)
#define RMI_PSMMU_FLAGS_IRQ_CFG_WIDTH			U(2)
#define RMI_PSMMU_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT		BIT(2)
#define RMI_PSMMU_FLAGS_ATS_SHIFT			U(3)
#define RMI_PSMMU_FLAGS_ATS_WIDTH			U(1)
#define RMI_PSMMU_FLAGS_ATS_BIT				BIT(RMI_PSMMU_FLAGS_ATS_SHIFT)
#define RMI_PSMMU_FLAGS_PRI_SHIFT			U(4)
#define RMI_PSMMU_FLAGS_PRI_WIDTH			U(1)
#define RMI_PSMMU_FLAGS_PRI_BIT				BIT(RMI_PSMMU_FLAGS_PRI_SHIFT)

/*
 * RmiIrqCfg
 * Represents the interrupt configuration of a PSMMU.
 */
#define RMI_IRQ_DISABLED	U(0)
#define RMI_IRQ_WIRED		U(1)
#define RMI_IRQ_MSI		U(2)

/*
 * RmiPsmmuInfoFlags
 * Contains properties of the PSMMU returned to the Host.
 * Width: 64 bits
 */
#define RMI_PSMMU_INFO_FLAGS_IRQ_CFG_SHIFT		U(0)
#define RMI_PSMMU_INFO_FLAGS_IRQ_CFG_WIDTH		U(2)
#define RMI_PSMMU_INFO_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT	BIT(2)
#define RMI_PSMMU_INFO_FLAGS_ATS_BIT			BIT(3)

/*
 * RmiPsmmuInfo
 * Contains information about a PSMMU.
 * Width: 4096 (0x1000) bytes.
 */

/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_psmmu_info {
	/* RmiPsmmuInfoFlags */
	SET_MEMBER_RMI(unsigned long flags, 0x0, 0x8);
	/* GERROR wired interrupt number */
	SET_MEMBER_RMI(unsigned int gerror_intr_num, 0x8, 0x10);
	/* EventQ wired interrupt number */
	SET_MEMBER_RMI(unsigned int eventq_intr_num, 0x10, 0x18);
	/* PRIQ wired interrupt number */
	SET_MEMBER_RMI(unsigned int priq_intr_num, 0x18, 0x20);
	/* CMDQ-sync wired interrupt number */
	SET_MEMBER_RMI(unsigned int cmdq_sync_intr_num, 0x20, 0x1000);
};

/*
 * RmiPdevStreamFlags
 * Flags provided by the Host during PDEV stream creation
 * Width: 64 bits
 */

/*
 * RmiPdevStreamType
 * Type of a PDEV stream
 * Width: 8 bits
 */
#define RMI_PDEV_STREAM_NON_TEE			0U
#define RMI_PDEV_STREAM_NCOH			1U
#define RMI_PDEV_STREAM_COH			2U
#define RMI_PDEV_STREAM_NCOH_SYS		3U
#define RMI_PDEV_STREAM_COH_SYS			4U
#define RMI_PDEV_STREAM_TYPE_COUNT		5U

/*
 * RmiPdevStreamState
 * The state of a PDEV stream
 * Width: 8 bits
 */
#define RMI_PDEV_STREAM_DISCONNECTED		U(0)
#define RMI_PDEV_STREAM_CONNECTING		U(1)
#define RMI_PDEV_STREAM_CONNECTED		U(2)
#define RMI_PDEV_STREAM_DISCONNECTING		U(3)
#define RMI_PDEV_STREAM_KEY_REFRESHING		U(4)
#define RMI_PDEV_STREAM_KEY_PURGING		U(5)

#define RMI_PDEV_STREAM_ADDR_RANGE_CNT		U(16)

/*
 * RmiPdevStreamParams
 * Parameters provided by the Host during PDEV stream creation
 * Width: 4096 (0x1000) bytes.
 */
/* cppcheck-suppress misra-c2012-2.4 */
struct rmi_pdev_stream_params {
	/* RmiPdevStreamFlags: Flags */
	SET_MEMBER_RMI(unsigned long flags, 0x0, 0x8);
	/* RmiPdevStreamType: Stream type */
	SET_MEMBER_RMI(unsigned char stream_type, 0x8, 0x10);
	/* Address: Address of first PDEV. */
	SET_MEMBER_RMI(unsigned long pdev_1, 0x10, 0x18);
	/* Address: Address of second PDEV */
	SET_MEMBER_RMI(unsigned long pdev_2, 0x18, 0x20);
	/* UInt64: IDE stream ID */
	SET_MEMBER_RMI(unsigned long ide_sid, 0x20, 0x28);
	/* UInt64: Number of device address ranges */
	SET_MEMBER_RMI(unsigned long num_addr_range, 0x28, 0x100);
	/* RmiAddrRange: Device address range */
	SET_MEMBER_RMI(struct rmi_address_range addr_range[RMI_PDEV_STREAM_ADDR_RANGE_CNT],
		0x100, 0x1000);
};

/* Returns the higher supported RMI ABI revision */
unsigned long rmi_get_highest_supported_version(void);
#endif /* __ASSEMBLER__ */
#endif /* SMC_RMI_H */
