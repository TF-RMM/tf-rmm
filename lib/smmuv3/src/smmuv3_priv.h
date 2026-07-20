/*
 * SPDX-License-Identifier: BSD-3-Clause
 * Copyright 2021 The Hafnium Authors.
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors
 * SPDX-FileCopyrightText: Copyright (c) 2025 NVIDIA CORPORATION & AFFILIATES. All rights reserved.
 */

#ifndef SMMUV3_PRIV_H
#define SMMUV3_PRIV_H

#include <assert.h>
#include <debug.h>
#include <smmuv3.h>
#include <smmuv3_sro.h>
#include <spinlock.h>
#include <utils_def.h>

typedef __uint128_t	uint128_t;

#if SMMU_LOG
#define SMMU_DEBUG(...)	INFO(__VA_ARGS__)
#else
#define SMMU_DEBUG(...)	VERBOSE(__VA_ARGS__)
#endif

#define FAILED_MAP	"Failed to map %s"
#define FAILED_RESERVE	"Failed to reserve memory for %s"

/* Valid PSMMU activation parameter flags. */
#define PSMMU_VALID_FLAGS_MASK	(MASK(RMI_PSMMU_FLAGS_IRQ_CFG) | \
				 RMI_PSMMU_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT | \
				 RMI_PSMMU_FLAGS_ATS_BIT | \
				 RMI_PSMMU_FLAGS_PRI_BIT)

/*
 * Bit 0 tag for VA fields in smmuv3_dev.
 *
 * After reserving a VA region, bit 0 is set in the pre-existing field to
 * indicate "reserved but not committed".  After commit, the field holds
 * the effective (granule-aligned) VA with bit 0 clear.  After decommit,
 * bit 0 is set again to mark the field as uncommitted while retaining the
 * reserved VA.
 *
 * This avoids duplicating VA fields for the reserve/populate/commit model.
 * Since all VAs are granule-aligned, bit 0 is always available as a tag.
 */
#define SMMU_VA_UNCOMMITTED	1UL
#define smmu_va_is_committed(field) \
	((((uintptr_t)(field) & SMMU_VA_UNCOMMITTED) == 0UL) && \
	 ((uintptr_t)(field) != 0UL))
#define smmu_va_mark_reserved(va)	((va) | SMMU_VA_UNCOMMITTED)
#define smmu_va_get_reserved(field)	((uintptr_t)(field) & ~SMMU_VA_UNCOMMITTED)

#define SMMU_ERROR(smmu, fmt, ...)			\
	do {						\
		ERROR("SMMUv3 @0x%lx: ",		\
			(uintptr_t)(smmu)->ns_base_pa);	\
		ERROR(fmt, ##__VA_ARGS__);		\
	} while (false)

/* Registers in Page 0 */
#define SMMU_IDR0		U(0x00)
#define SMMU_IDR1		U(0x04)
#define SMMU_IDR2		U(0x08)
#define SMMU_IDR3		U(0x0C)
#define SMMU_IDR4		U(0x10)
#define SMMU_IDR5		U(0x14)
#define SMMU_IIDR		U(0x18)
#define SMMU_AIDR		U(0x1C)
#define SMMU_CR0		U(0x20)
#define SMMU_CR0_ACK		U(0x24)
#define SMMU_CR1		U(0x28)
#define SMMU_CR2		U(0x2C)

/* Registers in Realm Page 0 */
#define SMMU_R_IDR0		U(0x000)
#define SMMU_R_IDR1		U(0x004)
#define SMMU_R_IDR2		U(0x008)
#define SMMU_R_IDR3		U(0x00C)
#define SMMU_R_IDR4		U(0x010)
#define SMMU_R_AIDR		U(0x01C)
#define SMMU_R_CR0		U(0x020)
#define SMMU_R_CR0ACK		U(0x024)
#define SMMU_R_CR1		U(0x028)
#define SMMU_R_CR2		U(0x02C)
#define SMMU_R_GBPA		U(0x044)
#define SMMU_R_AGBPA		U(0x048)
#define SMMU_R_IRQ_CTRL		U(0x050)
#define SMMU_R_IRQ_CTRLACK	U(0x054)
#define SMMU_R_GERROR		U(0x060)
#define SMMU_R_GERRORN		U(0x064)
#define SMMU_R_GERROR_IRQ_CFG0	U(0x068)
#define SMMU_R_GERROR_IRQ_CFG1	U(0x070)
#define SMMU_R_GERROR_IRQ_CFG2	U(0x074)
#define SMMU_R_STRTAB_BASE	U(0x080)
#define SMMU_R_STRTAB_BASE_CFG	U(0x088)
#define SMMU_R_CMDQ_BASE	U(0x090)
#define SMMU_R_CMDQ_PROD	U(0x098)
#define SMMU_R_CMDQ_CONS	U(0x09C)
#define SMMU_R_EVENTQ_BASE	U(0x0A0)
#define SMMU_R_EVENTQ_IRQ_CFG0	U(0x0B0)
#define SMMU_R_EVENTQ_IRQ_CFG1	U(0x0B8)
#define SMMU_R_EVENTQ_IRQ_CFG2	U(0x0BC)
#define SMMU_R_PRIQ_BASE	U(0x0C0)
#define SMMU_R_PRIQ_IRQ_CFG0	U(0x0D0)
#define SMMU_R_PRIQ_IRQ_CFG1	U(0x0D8)
#define SMMU_R_PRIQ_IRQ_CFG2	U(0x0DC)
#define SMMU_R_MPAMIDR		U(0x130)
#define SMMU_R_GMPAM		U(0x138)

#define SMMU_R_IDR6		U(0x190)
#define SMMU_R_DPT_BASE		U(0x200)
#define SMMU_R_DPT_BASE_CFG	U(0x208)
#define SMMU_R_DPT_CFG_FAR	U(0x210)
#define SMMU_R_MECIDR		U(0x220)
#define SMMU_R_GMECID		U(0x228)

/* Registers in Realm Page 1 */
#define SMMU_R_PAGE_1_OFFSET	U(0x10000)

#define SMMU_R_EVENTQ_PROD	(SMMU_R_PAGE_1_OFFSET + U(0xA8))
#define SMMU_R_EVENTQ_CONS	(SMMU_R_PAGE_1_OFFSET + U(0xAC))
#define SMMU_R_PRIQ_PROD	(SMMU_R_PAGE_1_OFFSET + U(0xC8))
#define SMMU_R_PRIQ_CONS	(SMMU_R_PAGE_1_OFFSET + U(0xCC))

/* SMMU_IDR0 register fields and features */
#define IDR0_S2P_BIT		BIT32(0)
#define IDR0_S1P_BIT		BIT32(1)
#define IDR0_TTF_SHIFT		U(2)
#define IDR0_TTF_WIDTH		U(2)
#define IDR0_COHACC_BIT		BIT32(4)
#define IDR0_BTM_BIT		BIT32(5)
#define IDR0_ASID16_BIT		BIT32(12)
#define IDR0_SEV_BIT		BIT32(14)
#define IDR0_VMW_BIT		BIT32(17)
#define IDR0_VMID16_BIT		BIT32(18)
#define IDR0_TTENDIAN_SHIFT	U(21)
#define IDR0_TTENDIAN_WIDTH	U(2)
#define IDR0_ST_LEVEL_SHIFT	U(27)
#define IDR0_ST_LEVEL_WIDTH	U(2)

#define AARCH32_TTF		U(1)
#define AARCH64_TTF		U(2)
#define AARCH32_64_TTF		U(3)

/* SMMU_IDR1 register fields */
#define IDR1_SIDSIZE_SHIFT	U(0)
#define IDR1_SIDSIZE_WIDTH	U(6)
#define IDR1_SSIDSIZE_SHIFT	U(6)
#define IDR1_SSIDSIZE_WIDTH	U(5)
#define IDR1_PRIQS_SHIFT	U(11)
#define IDR1_PRIQS_WIDTH	U(5)
#define IDR1_EVTQS_SHIFT	U(16)
#define IDR1_EVTQS_WIDTH	U(5)
#define IDR1_CMDQS_SHIFT	U(21)
#define IDR1_CMDQS_WIDTH	U(5)
#define IDR1_QUEUES_PRESET_BIT	BIT32(29)
#define IDR1_TABLES_PRESET_BIT	BIT32(30)

/* SMMU_IDR3 register fields */
#define IDR3_RIL_BIT		BIT32(10)

/* SMMU_IDR5 register features */
#define IDR5_OAS_SHIFT		U(0)
#define IDR5_OAS_WIDTH		U(3)
#define IDR5_GRAN4K_BIT		BIT32(4)
#define IDR5_DS_BIT		BIT32(7)
#define IDR5_D128_BIT		BIT32(8)
#define IDR5_VAX_SHIFT		U(10)
#define IDR5_VAX_WIDTH		U(2)

#define IDR5_OAS_48		U(5)
#define IDR5_OAS_52		U(6)
#define IDR5_OAS_56		U(7)

#define IDR5_VAX_56_MAX		U(2)

/* SMMU_AIDR register fields */
#define AIDR_ARCH_MINOR_REV_SHIFT	U(0)
#define AIDR_ARCH_MINOR_REV_WIDTH	U(4)
#define AIDR_ARCH_MAJOR_REV_SHIFT	U(4)
#define AIDR_ARCH_MAJOR_REV_WIDTH	U(4)

/* SMMU_R_IDR0 features */
#define R_IDR0_ATS_BIT		BIT32(10)
#define R_IDR0_MSI_BIT		BIT32(13)
#define R_IDR0_PRI_BIT		BIT32(16)

/* SMMU_R_IRQ_CTRL register fields */
#define R_IRQ_CTRL_GERROR_IRQEN_BIT	BIT32(0)
#define R_IRQ_CTRL_PRIQ_IRQEN_BIT	BIT32(1)
#define R_IRQ_CTRL_EVTQ_IRQEN_BIT	BIT32(2)
#define R_IRQ_CTRL_IRQEN_MASK		(R_IRQ_CTRL_GERROR_IRQEN_BIT | \
					 R_IRQ_CTRL_PRIQ_IRQEN_BIT | \
					 R_IRQ_CTRL_EVTQ_IRQEN_BIT)

/* SMMU_R_*_IRQ_CFG register fields */
#define R_IRQ_CFG0_NS_BIT		BIT(63)
#define R_IRQ_CFG2_MEMATTR_DEVICE_NGNRE	U(1)

/* SMMU_R_IDR3 features */
#define R_IDR3_DPT_BIT		BIT32(15)
#define R_IDR3_MEC_BIT		BIT32(16)

/* SMMU_R_MECIDR register field */
#define SMMU_R_MECIDR_MECIDSIZE_SHIFT	U(0)
#define SMMU_R_MECIDR_MECIDSIZE_WIDTH	U(4)

/* SMMU features bitmap */
#define FEAT_2_LVL_STRTAB	BIT32(0)
#define FEAT_BTM		BIT32(1)
#define FEAT_S1P		BIT32(2)
#define FEAT_ASID16		BIT32(3)
#define FEAT_VMID16		BIT32(4)
#define FEAT_RIL		BIT32(5)
#define FEAT_DS			BIT32(6)
#define FEAT_D128		BIT32(7)
#define FEAT_ATS		BIT32(8)
#define FEAT_PRI		BIT32(9)
#define FEAT_DPT		BIT32(10)
#define FEAT_SEV		BIT32(11)
#define FEAT_MSI		BIT32(12)

/* Log2 of maximum number of Command and Event queues entries */
#define QUEUE_SIZE_MAX		U(19)

/* Max bits of SubstreamID */
#define SSID_SIZE_MAX		U(20)

/* Max bits of StreamID */
#define SID_SIZE_MAX		U(32)

/* SMMU_R_GBPA register fields */
#define SMMU_R_GBPA_ABORT	BIT32(20)

/*
 * SMMU_R_CMDQ_BASE.RA, bit[62]
 * SMMU_R_EVENTQ_BASE.WA, bit[62]
 * SMMU_R_STRTAB_BASE.RA, bit[62]
 */
#define RAWA_BIT		BIT(62)

/* SMMU_R_CR0 register fields */
#define R_CR0_SMMUEN_BIT	BIT32(0)
#define R_CR0_PRIQEN_BIT	BIT32(1)
#define R_CR0_EVTQEN_BIT	BIT32(2)
#define R_CR0_CMDQEN_BIT	BIT32(3)
#define R_CR0_ATSCHK_BIT	BIT32(4)
#define R_CR0_VMW_SHIFT		U(6)
#define R_CR0_VMW_WIDTH		U(7)
#define R_CR0_DPT_WALK_EN_BIT	BIT32(10)

/* TLB invalidations match VMID tags exactly */
#define R_CR0_VMW_VMID		U(0)

/*
 * Realm state SMMU disabled.
 * Writes to the Realm state PRI queue are disabled.
 * Writes to the Realm state Event queue are disabled.
 * Processing of commands from the Realm state Command queue is disabled.
 * TLB invalidations match VMID tags exactly (SMMU_IDR0.VMW == 1),
 * otherwise reserved, RES0.
 * Realm DPT walks are disabled.
 */
#define SMMU_R_CR0_INIT		INPLACE32(R_CR0_VMW, R_CR0_VMW_VMID)

/* SMMU_R_CR0ACK register fields */
#define R_CR0ACK_SMMUEN_BIT	BIT32(0)
#define R_CR0ACK_EVTQEN_BIT	BIT32(2)
#define R_CR0ACK_CMDQEN_BIT	BIT32(3)

/* SMMU_R_CR1 attributes and fields */
#define R_CR1_QUEUE_IC_SHIFT	U(0)
#define R_CR1_QUEUE_OC_SHIFT	U(2)
#define R_CR1_QUEUE_SH_SHIFT	U(4)
#define R_CR1_TABLE_IC_SHIFT	U(6)
#define R_CR1_TABLE_OC_SHIFT	U(8)
#define R_CR1_TABLE_SH_SHIFT	U(10)

#define CR1_WBCACHE		U(1)
#define CR1_INSH		U(3)

/*
 * Realm state Table and Queue access:
 *	Inner Shareable,
 *	Outer Cacheability: Write-Back Cacheable
 *	Inner Cacheability: Write-Back Cacheable
 */
#define SMMU_R_CR1_INIT (			  \
	INPLACE32(R_CR1_QUEUE_IC, CR1_WBCACHE)	| \
	INPLACE32(R_CR1_QUEUE_OC, CR1_WBCACHE)	| \
	INPLACE32(R_CR1_QUEUE_SH, CR1_INSH)	| \
	INPLACE32(R_CR1_TABLE_IC, CR1_WBCACHE)	| \
	INPLACE32(R_CR1_TABLE_OC, CR1_WBCACHE)	| \
	INPLACE32(R_CR1_TABLE_SH, CR1_INSH))

/* SMMU_R_CR2 */
#define R_CR2_E2H_BIT		BIT32(0)
#define R_CR2_RECINVSID_BIT	BIT32(1)
#define R_CR2_PTM_BIT		BIT32(2)
#define R_CR2_REC_CFG_ATS_BIT	BIT32(3)

/*
 * EL2-E2H translation regime used, with ASID, macthing HCR_EL2.E2H.
 * C_BAD_STREAMID events are permitted to be recorded.
 * SMMU records only the base set of Events for Realm state ATS-related
 * and PRI requests.
 */
#define SMMU_R_CR2_INIT	(	\
	R_CR2_E2H_BIT	|	\
	R_CR2_RECINVSID_BIT)

#define CMD_RECORD_SIZE		16U
#define EVT_RECORD_SIZE		32U
#define STE_SIZE		64U

/* Command opcodes */
#define CMD_PREFETCH_CONFIG	UL(0x01)
#define CMD_CFGI_STE		UL(0x03)
#define CMD_CFGI_ALL		UL(0x04)
#define CMD_TLBI_EL2_ALL	UL(0x20)
#define CMD_TLBI_S12_VMALL	UL(0x28)
#define CMD_TLBI_S2_IPA		UL(0x2A)
#define CMD_TLBI_NSNH_ALL	UL(0x30)
#define CMD_SYNC		UL(0x46)

/* Bit fields related to command format */
#define CMD_SHIFT		U(0)
#define CMD_WIDTH		U(8)

/*
 * CMD_CFGI_ALL
 * CMD_CFGI_STE
 * CMD_PREFETCH_CONFIG
 */
#define SSEC_BIT		BIT(10)

/*
 * CMD_CFGI_ALL
 * CMD_PREFETCH_CONFIG
 */
#define SSV_BIT			BIT(11)

/*
 * CMD_PREFETCH_CONFIG
 * CMD_CFGI_STE
 */
#define SID_SHIFT		U(32)
#define SID_WIDTH		U(32)

/* CMD_CFGI_STE */
#define LEAF_BIT		BIT(0)

/* CMD_CFGI_ALL */
#define SID_ALL			UL(31)

/* CMD_SYNC */
#define CS_SHIFT		U(12)
#define CS_WIDTH		U(2)
#define MSH_SHIFT		U(22)
#define MSH_WIDTH		U(2)
#define MSIATTR_SHIFT		U(24)
#define MSIATTR_WIDTH		U(4)
#define MSIDATA_SHIFT		U(32)
#define MSIADDR_SHIFT		U(64)
#define MSI_NS_SHIFT		U(127)

/* CMD_SYNC.CS[13:12] */
#define SIG_NONE		UL(0)
#define SIG_IRQ			UL(1)
#define SIG_SEV			UL(2)

/* CMD_SYNC.MSH[23:22] */
#define MSH_NSH			UL(0)
#define MSH_OSH			UL(2)
#define MSH_ISH			UL(3)

/*
 * CMD_SYNC.MSIAttr[27:24]: Normal Outer/Inner Write-Back cacheable.
 *
 * MSIAttr uses the SMMU-defined memory attribute encoding, which matches
 * the Stage-2 MemAttr encoding when S2FWB == 0. S2FWB affects only Stage-2
 * translation table descriptors and does not affect the encoding of
 * CMD_SYNC.MSIAttr.
 */
#define MSIATTR_OIWB		UL(0xF)

/* CMD_SYNC.MSI_NS[127] */
#define MSI_NS_RLPA		UL(0)
#define MSI_NS_NSPA		UL(1)

/* CMD_TLBI_S2_IPA[63:0], CMD_TLBI_S12_VMALL */
#define VMID_SHIFT		U(32)
#define VMID_WIDTH		U(16)

/* CMD_TLBI_S2_IPA[63:0] */
#define NUM_SHIFT		U(12)
#define NUM_WIDTH		U(5)
#define SCALE_SHIFT		U(20)
/* Bit 25 is RES0 without FEAT_DS. */
#define SCALE_WIDTH		U(6)

/* CMD_TLBI_S2_IPA[127:64] */
#define LEAF_BIT		BIT(0)
#define TTL128_BIT		BIT(7)
#define TTL_SHIFT		U(8)
#define TTL_WIDTH		U(2)
#define TG_SHIFT		U(10)
#define TG_WIDTH		U(2)

/* TG Translation Granule */
#define TG_4KB			UL(1)
#define TG_16KB			UL(2)
#define TG_64KB			UL(3)

/* SMMU_CMDQ_CONS error codes and fields */
#define CMDQ_CONS_ERR_SHIFT	U(24)
#define CMDQ_CONS_ERR_WIDTH	U(7)
#define CERROR_NONE		U(0)
#define CERROR_ILL		U(1)
#define CERROR_ABT		U(2)
#define CERROR_ATC_INV_SYNC	U(3)

/* Global Error register fields */
#define SFM_ERR_MASK		(U(1) << 8)
#define CMDQ_ERR_BIT		BIT32(0)

/* SMMU_R_STRTAB_BASE_CFG */
#define STRTAB_BASE_CFG_LOG2SIZE_SHIFT	U(0)
#define STRTAB_BASE_CFG_SPLIT_SHIFT	U(6)
#define STRTAB_BASE_CFG_FMT_SHIFT	U(16)

/* SMMU_R_CMDQ_BASE, SMMU_R_EVENTQ_BASE */
#define SMMU_R_BASE_LOG2SIZE_SHIFT	U(0)

#define LINEAR_STR_TABLE		U(0)
#define TWO_LVL_STR_TABLE		U(1)

#define STRTAB_L1_DESC_SPAN_SHIFT	U(0)
#define STRTAB_L1_DESC_SPAN_WIDTH	U(5)
#define STRTAB_L1_DESC_L2PTR_SHIFT	U(6)
#define STRTAB_L1_DESC_L2PTR_WIDTH	U(50)

/* Stream Table Entry [63:0] */
#define STE0_V_BIT		BIT(0)
#define STE0_CONFIG_SHIFT	U(1)
#define STE0_CONFIG_WIDTH	U(3)
#define STE0_CONFIG_ABORT	U(0)
#define STE0_CONFIG_BYPASS	U(4)
#define STE0_CONFIG_S1		U(5)
#define STE0_CONFIG_S2		U(6)
#define STE0_CONFIG_S1_S2	U(7)

/* Stream Table Entry [127:64] */
#define STE1_SHCFG_SHIFT	U(44)
#define STE1_SHCFG_WIDTH	U(2)
#define STE1_SHCFG_NONSH	U(0)
#define STE1_SHCFG_INCOMING	U(1)
#define STE1_SHCFG_OSH		U(2)
#define STE1_SHCFG_ISH		U(3)

/* Stream Table Entry [191:128] */
#define STE2_S2VMID_SHIFT	U(0)
#define STE2_S2VMID_WIDTH	U(16)

/* VTCR_EL2[18:0]: PS, TG0, SH0, ORGN0 IRGN0, SL0, T0SZ */
#define STE2_VTCR_SHIFT		U(32)
#define STE2_VTCR_WIDTH		U(19)
#define STE2_S2AA64_BIT		BIT(51)
#define STE2_S2PTW_BIT		BIT(54)
#define STE2_S2R_BIT		BIT(58)

/* Stream Table Entry [255:192] */
#define STE3_S2SL0_2_SHIFT	U(2)
#define STE3_S2DS_SHIFT		U(3)
#define STE3_S2TTB_SHIFT	U(4)

/* Stream Table Entry [319:256] */
#define STE4_MECID_SHIFT	U(48)

/* L1 Stream Table Descriptor size */
#define STRTAB_L1_DESC_SIZE	8U

/* Fixed split point for granule-sized L2 Stream Tables */
#define SMMU_STRTAB_SPLIT	U(6)

/* Maximum number of STEs per L1STD descriptor */
#define STRTAB_L1_STE_MAX	(UL(1) << SMMU_STRTAB_SPLIT)

/* L2 Stream table size */
#define STRTAB_L2_SIZE		(STRTAB_L1_STE_MAX * STE_SIZE)

/* Compute index within the L1 table for the given SID */
#define L1STD_IDX(sid)		((sid) >> SMMU_STRTAB_SPLIT)

/* Index to point STE in Level 2 table */
#define L2STE_IDX(sid)		((sid) & ((U(1) << SMMU_STRTAB_SPLIT) - 1U))

#define MAX_RETRIES		100000U

enum queue_type {
	CMDQ,
	EVTQ,
	PRIQ
};

/* STE is a 64-byte structure */
struct ste_entry {
	uint64_t ste[8];
};

COMPILER_ASSERT(sizeof(struct ste_entry) == STE_SIZE);

/* L2 Stream Table */
struct l2tab {
	/*
	 * NOTE: As per the specification L2 table must be
	 * aligned based on the strtab span configuration.
	 */
	struct ste_entry l2tab_entry[STRTAB_L1_STE_MAX];
};

COMPILER_ASSERT_NO_CBMC(sizeof(struct l2tab) == GRANULE_SIZE);

struct smmu_config {
	unsigned int minor_rev;
	unsigned int features;
	unsigned int cmdq_log2size;
	unsigned int evtq_log2size;
	unsigned int substreamid_bits;
	unsigned int streamid_bits;
	unsigned int pa_size;
};

struct smmu_queue {
	uintptr_t q_base;
	void *cons_reg;
	void *prod_reg;
	uint32_t rd_idx;
	uint32_t wr_idx;
	uint32_t q_entries;
};

/*
 * SMMUv3 device structure. One per SMMUv3 instance.
 */
struct smmuv3_dev {
	uintptr_t ns_base;
	uintptr_t ns_base_pa;
	uintptr_t r_base;
	uintptr_t r_base_pa;
	uint16_t irq_cfg;
	uint16_t cmdq_sync_irq_wired;
	uint32_t gerror_intr_num;
	uint32_t eventq_intr_num;
	uint32_t priq_intr_num;
	uint32_t cmdq_sync_intr_num;

	struct smmu_config config;
	struct smmu_queue cmdq;
	struct smmu_queue evtq;
	struct psmmu_params params;

	/*
	 * Base physical addresses of donated ranges.
	 * Stored during PSMMU activation for reclaim during deactivation.
	 */
	uintptr_t l1_st_pa;	/* L1 Stream Table base */

	/* Command queue PA and allocation size */
	uintptr_t cmdq_pa;
	size_t cmdq_size;

	/* Event queue PA and allocation size */
	uintptr_t evtq_pa;
	size_t evtq_size;

	/*
	 * Reserved VA for L2 Tables pool, allocated at boot in
	 * smmuv3_init(). Individual L2 tables are committed at
	 * l2_pool_va + l1_idx * GRANULE_SIZE.
	 */
	uintptr_t l2_pool_va;

	/*
	 * Virtual address of the L1 Stream Table.
	 * Uses bit-0 tagging (SMMU_VA_UNCOMMITTED): after reserve, bit 0
	 * is set; after commit, holds the effective VA with bit 0 clear.
	 */
	uint64_t *strtab_base;
	size_t strtab_size;

	/*
	 * StreamID size in bits, at least SMMU_STRTAB_SPLIT,
	 * derived from the BDF scan.
	 */
	unsigned int strtab_sid_bits;

	/*
	 * Ref count for L1 Stream Table. It indicates the number of
	 * L1 Stream Table entries populated.
	 */
	unsigned int l1_refcnt;

	/*
	 * PSMMU state:
	 * - PSMMU_ACTIVE
	 * - PSMMU_BUSY
	 * - PSMMU_INACTIVE
	 *
	 * Transitions between PSMMU_ACTIVE and PSMMU_INACTIVE
	 * occur only via PSMMU_BUSY state.
	 */
	unsigned int state;

	/*
	 * The PSMMU lock protects the device state, SRO binding and
	 * protocol ownership transitions.
	 *
	 * The CPU owning a RESERVED context has exclusive access to the
	 * mutable continuation payload and address-list buffer.
	 *
	 * The initiating command and owning SMMU pointer remain unchanged
	 * throughout the binding lifetime.
	 */
	struct sro_smmu_object sro;

	spinlock_t lock;
};

/*
 * Top level SMMUv3 driver structure.
 */
struct smmuv3_driv {
	/* Indicates whether all SMMUs support broadcast TLB maintenance */
	bool broadcast_tlb;
	/* Indicates whether every SMMU supports event notification */
	bool event_notify;
	/* Number of SMMUv3 */
	uint64_t num_smmus;
	/* Pointer to dynamically allocated array of smmuv3_dev structures */
	struct smmuv3_dev *smmuv3_devs;
	/* Indicates whether the driver is initialized */
	bool is_init;
};

/* SMMUV3_DRIVER_MAX_SIZE reserves one header page and two per device. */
COMPILER_ASSERT(sizeof(struct smmuv3_driv) <= GRANULE_SIZE);
COMPILER_ASSERT(sizeof(struct smmuv3_dev) <= 2UL * GRANULE_SIZE);

static inline uintptr_t smmu_l2tab_va(struct smmuv3_dev *smmu,
				      unsigned long l1_idx)
{
	assert(smmu != NULL);
	return smmu->l2_pool_va + (l1_idx * GRANULE_SIZE);
}

static inline uintptr_t smmu_l1std_l2tab_pa(struct smmuv3_dev *smmu,
					    unsigned long l1_idx)
{
	assert(smmu != NULL);
	assert(smmu_va_is_committed(smmu->strtab_base));
	return smmu->strtab_base[l1_idx] & MASK(STRTAB_L1_DESC_L2PTR);
}

bool get_smmu_broadcast_tlb(void);
struct smmuv3_driv *get_smmuv3_driver(void);
struct smmuv3_dev *get_by_index(unsigned int smmu_idx, unsigned int sid);
void configure_strtab(struct smmuv3_dev *smmu, uintptr_t strtab_base_pa);
void configure_queue(struct smmuv3_dev *smmu, enum queue_type type,
			uintptr_t queue_base_pa);
int prepare_send_command(struct smmuv3_dev *smmu, unsigned long opcode,
			 unsigned long param0, unsigned long param1);
int prepare_send_cmd_sync(struct smmuv3_dev *smmu, uintptr_t msi_addr_pa,
			  unsigned int msi_data);
int wait_cmdq_empty(struct smmuv3_dev *smmu);
int smmu_on(struct smmuv3_dev *smmu);
void smmu_off(struct smmuv3_dev *smmu);
void decommit_depopulate(uintptr_t va, size_t size);

int inval_cached_ste(struct smmuv3_dev *smmu, unsigned long sid, bool leaf_only);

/*
 * Calculate SCALE and NUM for one CMD_TLBI_S2_IPA range invalidation command.
 *
 * The SMMUv3 specification defines the range covered by a single command as:
 *
 *   Range = ((NUM + 1) * 2^SCALE) * GRANULE_SIZE
 *
 * With NUM_WIDTH = 5, the NUM field encodes (NUM + 1) in the range [1, 32].
 * Therefore, a single command can invalidate at most 32 * 2^SCALE granules.
 *
 * This function selects SCALE and NUM (returned as the raw count NUM + 1,
 * encoded in the command as NUM = *num_out - 1) such that the command
 * covers the maximum possible number of granules from @num_grans without
 * exceeding it.
 *
 * Optimization:
 * Instead of searching all SCALE values in [0, scale_max], the search
 * window is restricted as follows:
 *
 *   Let hi = floor_log2(num_grans).
 *
 *   - SCALE never needs to exceed hi, since num_grans >> SCALE would
 *     otherwise be zero.
 *
 *   - For SCALE < (hi - NUM_WIDTH), (num_grans >> SCALE) is already
 *     >= 2^NUM_WIDTH and therefore saturates NUM at its architectural
 *     maximum (32). In that region, the covered range
 *
 *         covered = (32 << SCALE)
 *
 *     strictly decreases as SCALE decreases.
 *
 *   Therefore, it is sufficient to search:
 *
 *         SCALE in [max(0, hi - NUM_WIDTH), min(hi, scale_max)]
 *
 *   which reduces the search to at most NUM_WIDTH + 1 candidates
 *   (i.e., at most 6 when NUM_WIDTH = 5).
 *
 * The search proceeds from high SCALE to low, so ties naturally prefer
 * larger SCALE values.
 *
 * @num_grans  - Remaining granules to invalidate. Must be non-zero.
 * @scale_max  - Architectural maximum for SCALE:
 *               31 (5-bit SCALE field, FEAT_DS absent)
 *               39 (6-bit SCALE field, FEAT_DS present)
 * @scale_out  - Output: selected SCALE value.
 * @num_out    - Output: raw group count (NUM + 1).
 *               Encode in command as NUM = *num_out - 1.
 *
 * Returns     - Number of granules covered: (*num_out << *scale_out).
 *               Guaranteed to be > 0 and <= @num_grans.
 */
static inline unsigned long calc_tlbi_range(unsigned long num_grans,
					    unsigned int scale_max,
					    unsigned int *scale_out,
					    unsigned long *num_out)
{
	unsigned long best_num = 1UL;
	unsigned long best_covered = 0UL;
	/*
	 * hi = floor_log2(num_grans) which is the position of the most
	 * significant set bit of num_grans.
	 *
	 * This is the largest meaningful SCALE value, since for any
	 * SCALE > hi we would have (num_grans >> SCALE) == 0.
	 */
	unsigned int hi = 63U - (unsigned int)__builtin_clzl(num_grans);
	unsigned int s_hi = hi;	/* upper bound for SCALE candidates */
	unsigned int s_lo = 0U;	/* lower bound for SCALE candidates */
	unsigned int best_scale;

	/* Upper bound for SCALE candidates (clamped to architectural limit) */
	if (s_hi > scale_max) {
		s_hi = scale_max;
	}

	/*
	 * Lower bound for SCALE candidates.
	 *
	 * With NUM_WIDTH = 5, (NUM + 1) is at most 32.
	 *
	 * For SCALE < (hi - NUM_WIDTH):
	 *   (num_grans >> SCALE) >= 32, so NUM saturates at 32.
	 *   covered = (32 << SCALE), which strictly decreases as SCALE decreases.
	 *
	 * Therefore, the optimal saturated candidate is at SCALE = (hi - 5),
	 * and no smaller SCALE can produce a larger covered range.
	 */
	if (hi >= NUM_WIDTH) {
		s_lo = hi - NUM_WIDTH;
	}

	/*
	 * Ensure lower bound does not exceed upper bound
	 * (can happen if scale_max < hi - NUM_WIDTH).
	 */
	if (s_lo > s_hi) {
		s_lo = s_hi;
	}

	best_scale = s_lo;

	/*
	 * Search SCALE candidates in the restricted window:
	 *   SCALE in [s_lo, s_hi]
	 *
	 * The window size is at most NUM_WIDTH + 1 (= 6 iterations when
	 * NUM_WIDTH = 5).
	 *
	 * Iterate from high SCALE to low so that ties naturally prefer
	 * larger SCALE values.
	 */
	for (int s = (int)s_hi; s >= (int)s_lo; --s) {
		/*
		 * Maximum number of groups at this SCALE.
		 * NUM = min(num_grans >> s, 32).
		 */
		unsigned long num = MIN(num_grans >> (unsigned int)s,
					1UL << NUM_WIDTH);

		/* Number of granules covered by this candidate command */
		unsigned long covered = num << (unsigned int)s;

		/*
		 * Keep the candidate that covers the largest number of
		 * granules without exceeding num_grans.
		 */
		if (covered > best_covered) {
			best_covered = covered;
			best_scale = (unsigned int)s;
			best_num = num;

			/* Perfect fit: cannot do better */
			if (best_covered == num_grans) {
				break;
			}
		}
	}

	*scale_out = best_scale;
	*num_out = best_num;
	return best_covered;
}

#endif /* SMMUV3_PRIV_H */
