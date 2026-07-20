/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef CBMC
#define _GNU_SOURCE
#endif

#include <arch_helpers.h>
#ifndef CBMC
#include <assert.h>
#endif
#include <buffer.h>
#include <debug.h>
#include <gic.h>
#include <host_utils.h>
#include <host_utils_pci.h>
#ifndef CBMC
#include <limits.h>
#endif
#include <rmm_el3_ifc.h>
#include <sizes.h>
#include <smc-rmi.h>
#ifndef CBMC
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#endif
#include <xlat_defs.h>

/*
 * Allocate memory to emulate physical memory to initialize the
 * granule library.
 *
 * CBMC builds use a plain static array.
 * All other host builds use memfd-backed MAP_SHARED regions, enabling
 * mmap aliasing for zero-copy slot buffers.
 */
#ifdef CBMC
unsigned char host_dram_buffer[HOST_DRAM_SIZE] __aligned(GRANULE_SIZE);
unsigned char host_dev_ncoh_buffer[HOST_NCOH_DEV_SIZE] __aligned(GRANULE_SIZE);
#else
static unsigned char *host_dram_buffer;
static unsigned char *host_dev_ncoh_buffer;
static int host_dram_memfd = -1;
static int host_dev_memfd = -1;

__attribute__((constructor))
static void host_util_init_memfd(void)
{
	int ret __attribute__((unused));

	host_dram_memfd = memfd_create("host_dram", MFD_CLOEXEC);
	assert(host_dram_memfd >= 0);
	ret = ftruncate(host_dram_memfd, (off_t)HOST_DRAM_SIZE);
	assert(ret == 0);
	host_dram_buffer = mmap(NULL, HOST_DRAM_SIZE, PROT_READ | PROT_WRITE,
				MAP_SHARED, host_dram_memfd, 0);
	assert(host_dram_buffer != MAP_FAILED);

	host_dev_memfd = memfd_create("host_dev", MFD_CLOEXEC);
	assert(host_dev_memfd >= 0);
	ret = ftruncate(host_dev_memfd, (off_t)HOST_NCOH_DEV_SIZE);
	assert(ret == 0);
	host_dev_ncoh_buffer = mmap(NULL, HOST_NCOH_DEV_SIZE,
				    PROT_READ | PROT_WRITE,
				    MAP_SHARED, host_dev_memfd, 0);
	assert(host_dev_ncoh_buffer != MAP_FAILED);
}

/*
 * Common slot buffer implementation using mmap aliasing.
 * Shared by host_build, host_fuzz, and host_test (as fallback). Like the real
 * per-CPU page tables, simulated CPUs share slot VAs but retain independent
 * mappings. Restore those mappings whenever the harness switches CPUs.
 */
static unsigned char *host_slot_region;
static bool host_slot_active[MAX_CPUS][NR_CPU_SLOTS];
static unsigned long host_slot_pa[MAX_CPUS][NR_CPU_SLOTS];
static unsigned int host_slot_cpuid;

/* PAS is independent of RMM's granule states, including PARTIAL and INTERNAL. */
static bool host_pas_enabled;
static bool host_realm_pas[HOST_NR_GRANULES + HOST_NR_NCOH_GRANULES];

/*
 * Resolve a nonempty byte range within one modeled bank to its first page.
 * Subtraction-based bounds checks also reject wrapping ranges.
 */
static bool host_pa_range_index(unsigned long addr, unsigned long size,
				unsigned long *index)
{
	unsigned long base = (unsigned long)host_dram_buffer;
	unsigned long bank_size = HOST_DRAM_SIZE;
	unsigned long first = 0UL;

	if ((addr < base) || ((addr - base) >= bank_size)) {
		base = (unsigned long)host_dev_ncoh_buffer;
		bank_size = HOST_NCOH_DEV_SIZE;
		first = HOST_NR_GRANULES;
	}

	if ((size == 0UL) || (addr < base) ||
	    ((addr - base) >= bank_size) ||
	    (size > (bank_size - (addr - base)))) {
		return false;
	}

	*index = first + ((addr - base) / GRANULE_SIZE);
	return true;
}

/* Reset the serialized PAS model without changing whether checks are enabled. */
void host_util_pas_reset(void)
{
	(void)memset(host_realm_pas, 0, sizeof(host_realm_pas));
}

/* Opt in to PAS checks with an initial NS image, or disable them for mocks. */
void host_util_pas_enable(bool enable)
{
	host_util_pas_reset();
	host_pas_enabled = enable;
}

/* Record exactly the page range successfully processed by simulated EL3. */
bool host_util_pas_set(unsigned long addr, unsigned long granule_count,
		       bool realm)
{
	unsigned long index;

	if (!host_pas_enabled) {
		return true;
	}

	if (!GRANULE_ALIGNED(addr) ||
	    (granule_count > (ULONG_MAX / GRANULE_SIZE)) ||
	    !host_pa_range_index(addr, granule_count * GRANULE_SIZE, &index)) {
		return false;
	}

	for (unsigned long i = 0UL; i < granule_count; i++) {
		host_realm_pas[index + i] = realm;
	}
	return true;
}

static bool host_range_contains(unsigned long base, unsigned long range_size,
				unsigned long addr, unsigned long size)
{
	return (size != 0UL) && (addr >= base) &&
	       ((addr - base) < range_size) &&
	       (size <= (range_size - (addr - base)));
}

/* The backed ECAM windows have no granule PAS entries to look up. */
static bool host_ecam_access_valid(unsigned long addr, unsigned long size)
{
	return host_range_contains(host_utils_pci_get_ecam_base(), SZ_4K,
				   addr, size) ||
	       host_range_contains(host_utils_pci_get_ecam_base_1(), SZ_4K,
				   addr, size);
}

/*
 * Model the recovered GPF result at the point of NS access, before memcpy can
 * touch a protected page. Slot mappings do not freeze the page's PAS.
 */
bool host_util_ns_access_valid(const void *buf, unsigned long size)
{
	unsigned long addr = (unsigned long)buf;
	unsigned long slot_base = (unsigned long)host_slot_region;
	unsigned long index, last;

	if (!host_pas_enabled || (size == 0UL)) {
		return true;
	}

	/* Direct addresses can precede the slot region; avoid unsigned wrap. */
	if ((addr >= slot_base) &&
	    ((addr - slot_base) < ((unsigned long)NR_CPU_SLOTS * GRANULE_SIZE))) {
		unsigned long offset = addr - slot_base;
		unsigned long slot = offset / GRANULE_SIZE;

		offset %= GRANULE_SIZE;
		/* Invalid slot use is an RMM bug, not a recoverable GPF. */
		assert((slot == (unsigned long)SLOT_NS) && host_slot_active[host_slot_cpuid][slot]);
		assert(size <= (GRANULE_SIZE - offset));
		addr = host_slot_pa[host_slot_cpuid][slot] + offset;
	}

	if (!host_pa_range_index(addr, size, &index)) {
		return host_ecam_access_valid(addr, size);
	}

	last = index + (((addr % GRANULE_SIZE) + size - 1UL) / GRANULE_SIZE);
	for (; index <= last; index++) {
		if (host_realm_pas[index]) {
			return false;
		}
	}
	return true;
}

__attribute__((constructor))
static void host_slot_region_init(void)
{
	size_t slot_size = (size_t)NR_CPU_SLOTS * GRANULE_SIZE;

	host_slot_region = mmap(NULL, slot_size, PROT_NONE,
				MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	assert(host_slot_region != MAP_FAILED);
}

unsigned int host_util_buf_to_slot(void *buf)
{
	uintptr_t offset = (uintptr_t)buf - (uintptr_t)host_slot_region;

	assert(offset < (uintptr_t)NR_CPU_SLOTS * GRANULE_SIZE);
	assert((offset % GRANULE_SIZE) == 0U);
	return (unsigned int)(offset / GRANULE_SIZE);
}

/*
 * Map one backed page and retain its PA for NS access checks. Invalid NS
 * addresses return NULL; invalid internal mappings remain harness assertions.
 */
void *host_util_slot_map(unsigned int slot, unsigned long addr)
{
	unsigned long dram_base = (unsigned long)host_dram_buffer;
	unsigned long index;
	unsigned char *slot_va;
	__unused void *p;
	int fd;
	off_t file_offset;

	assert(slot < NR_CPU_SLOTS);

	if (!GRANULE_ALIGNED(addr) ||
	    !host_pa_range_index(addr, GRANULE_SIZE, &index)) {
		assert(slot == (unsigned int)SLOT_NS);
		return NULL;
	}

	if (index < HOST_NR_GRANULES) {
		fd = host_dram_memfd;
		file_offset = (off_t)(addr - dram_base);
	} else {
		fd = host_dev_memfd;
		file_offset = (off_t)((index - HOST_NR_GRANULES) * GRANULE_SIZE);
	}

	slot_va = &host_slot_region[(size_t)slot * GRANULE_SIZE];
	p = mmap(slot_va, GRANULE_SIZE, PROT_READ | PROT_WRITE,
		 MAP_FIXED | MAP_SHARED, fd, file_offset);
	assert(p == (void *)slot_va);

	host_slot_active[host_slot_cpuid][slot] = true;
	host_slot_pa[host_slot_cpuid][slot] = addr;
	return (void *)slot_va;
}

static void host_slot_clear(unsigned int slot)
{
	void *slot_va = host_slot_region + (size_t)slot * GRANULE_SIZE;
	void *p __attribute__((unused));

	p = mmap(slot_va, GRANULE_SIZE, PROT_NONE,
		 MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	assert(p == slot_va);
}

void host_util_slot_unmap(void *buf)
{
	unsigned int slot = host_util_buf_to_slot(buf);

	assert(host_slot_active[host_slot_cpuid][slot]);
	host_slot_active[host_slot_cpuid][slot] = false;
	host_slot_clear(slot);
}

/*
 * All simulated CPUs share one slot VA range in the host process, but each
 * CPU has its own slot mappings. On a switch to cpuid, restore its active
 * mappings and make slots used only by the previous CPU inaccessible.
 * Otherwise a slot access could reach a page mapped by the previous CPU.
 */
void host_util_slot_switch(unsigned int cpuid)
{
	unsigned int previous = host_slot_cpuid;

	assert(cpuid < MAX_CPUS);
	if (cpuid == previous) {
		return;
	}
	host_slot_cpuid = cpuid;
	for (unsigned int slot = 0U; slot < NR_CPU_SLOTS; slot++) {
		if (host_slot_active[cpuid][slot]) {
			(void)host_util_slot_map(slot, host_slot_pa[cpuid][slot]);
		} else if (host_slot_active[previous][slot]) {
			host_slot_clear(slot);
		}
	}
}

void host_util_slot_reset(void)
{
	size_t slot_size = (size_t)NR_CPU_SLOTS * GRANULE_SIZE;
	void *p __attribute__((unused));

	p = mmap(host_slot_region, slot_size, PROT_NONE,
		 MAP_FIXED | MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	assert(p == (void *)host_slot_region);
	(void)memset(host_slot_active, 0, sizeof(host_slot_active));
}
#endif /* CBMC */

/*
 * Define and set the Boot Interface arguments.
 */
static unsigned char el3_rmm_shared_buffer[PAGE_SIZE] __aligned(PAGE_SIZE);

/*
 * Create a basic boot manifest.
 */
static struct rmm_core_manifest *boot_manifest =
			(struct rmm_core_manifest *)el3_rmm_shared_buffer;

/*
 * SMMUv3 register pages for fake_host testing.
 * NS base: 64KB (Page 0 only).
 * R base: 128KB (Realm Page 0 and Page 1).
 */
static unsigned char host_smmu_ns_page[SZ_64K] __aligned(SZ_64K);
static unsigned char host_smmu_r_page[2U * SZ_64K] __aligned(SZ_64K);
static unsigned char host_smmu_ns_page_1[SZ_64K] __aligned(SZ_64K);
static unsigned char host_smmu_r_page_1[2U * SZ_64K] __aligned(SZ_64K);
static struct smmu_info host_smmu_info[HOST_NR_SMMUS];

unsigned long host_util_get_granule_base(void)
{
	return (unsigned long)host_dram_buffer;
}

unsigned long host_util_get_dev_granule_base(void)
{
	return (unsigned long)host_dev_ncoh_buffer;
}

unsigned char *host_util_get_el3_rmm_shared_buffer(void)
{
	return el3_rmm_shared_buffer;
}

void host_util_setup_sysreg_and_boot_manifest(void)
{
	int ret;

	/*
	 * Initialize ID_AA64DFR0_EL1 with PMUVer field to PMUv3p7.
	 * (ID_AA64DFR0_EL1.PMUVer, bits [11:8] set to 7).
	 * Also setup minimum allowed by architecture number of watchpoints
	 * (ID_AA64DFR0_EL1.WRPs, bits [15:12] set to 1)
	 * and breakpoints.
	 * (ID_AA64DFR0_EL1.BRPs, bits [23:20] set to 1)
	 */
	(void)host_util_set_default_sysreg_cb("id_aa64dfr0_el1",
			INPLACE(ID_AA64DFR0_EL1_PMUVer, 7UL) |
			INPLACE(ID_AA64DFR0_EL1_WRPs, 1UL) |
			INPLACE(ID_AA64DFR0_EL1_BRPs, 1UL));

	/*
	 * Initialize ID_AA64MMFR0_EL1 with a physical address
	 * range of 48 bits (PARange bits set to 0b0101) and
	 * support for 52bits PA size with 4KB granularity;
	 */
	(void)host_util_set_default_sysreg_cb("id_aa64mmfr0_el1",
				INPLACE(ID_AA64MMFR0_EL1_PARANGE, 5UL) |
				INPLACE(ID_AA64MMFR0_EL1_TGRAN4,
					ID_AA64MMFR0_EL1_TGRAN4_LPA2) |
				INPLACE(ID_AA64MMFR0_EL1_TGRAN4_2,
					ID_AA64MMFR0_EL1_TGRAN4_2_TGRAN4));

	/*
	 * Initialize ID_AA64MMFR3_EL1 for FEAT_MEC support
	 */
	(void)host_util_set_default_sysreg_cb("id_aa64mmfr3_el1",
				INPLACE(ID_AA64MMFR3_EL1_MEC, 1UL) |
				INPLACE(ID_AA64MMFR3_EL1_TCRX, 1UL) |
				INPLACE(ID_AA64MMFR3_EL1_SCTLRX, 1UL) |
				INPLACE(ID_AA64MMFR3_EL1_D128, 1UL));

	/* Initialize the maximum MECID width */
	(void)host_util_set_default_sysreg_cb("mecidr_el2",
				INPLACE(MECIDR_MECIDWIDTHM1, 0xFFFF));

	/*
	 * Initialize ICH_VTR_EL2 with 6 preemption bits.
	 * (PREbits is equal number of preemption bits minus one)
	 */
	(void)host_util_set_default_sysreg_cb("ich_vtr_el2",
			INPLACE(ICH_VTR_EL2_PRE_BITS, 5UL));

	/* SCTLR_EL2 is reset to zero */
	(void)host_util_set_default_sysreg_cb("sctlr_el2", 0UL);

	/* HCR_EL2 is reset to zero */
	(void)host_util_set_default_sysreg_cb("hcr_el2", 0UL);

	/* TPIDR_EL2 is reset to zero */
	(void)host_util_set_default_sysreg_cb("tpidr_el2", 0UL);

	/* ID_AA64ISAR0.RNDR is reset to 1 */
	(void)host_util_set_default_sysreg_cb("id_aa64isar0_el1",
				INPLACE(ID_AA64ISAR0_EL1_RNDR, 1UL));

	/* Enable FEAT_SYSREG128 */
	(void)host_util_set_default_sysreg_cb("id_aa64isar2_el1",
				(INPLACE(ID_AA64ISAR2_EL1_SYSREG128, 1UL) |
				 INPLACE(ID_AA64ISAR2_EL1_SYSINSTR128, 1UL)));

	/*
	 * Add callback to elr_el2 so that the realm entry point can be accessed
	 * by host_run_realm
	 */
	(void)host_util_set_default_sysreg_cb("elr_el2", 0UL);

	/*
	 * Add callback to esr_el2 so that the realm exceptions can be handled.
	 */
	(void)host_util_set_default_sysreg_cb("esr_el2", 0UL);

	/*
	 * Set number of event counters implemented to 31.
	 * (PMCR_EL0.N, bits [15:11] set to 31)
	 */
	(void)host_util_set_default_sysreg_cb("pmcr_el0",
			INPLACE(PMCR_EL0_N, 31UL));

	/*
	 * Set DCZID_EL0 register with DZP = 0 and
	 * BS = 0b101 as GRANULE_SIZE on CBMC platform is 7.
	 */
	(void)host_util_set_default_sysreg_cb("dczid_el0",
			INPLACE(DCZID_EL0_BS, 5UL));

	/* Set ISR_EL1 to 0 */
	(void)host_util_set_default_sysreg_cb("isr_el1", 0UL);

	/* Set MECID registers to 0 */
	(void)host_util_set_default_sysreg_cb("mecid_p0_el2", 0UL);
	(void)host_util_set_default_sysreg_cb("mecid_p1_el2", 0UL);
	(void)host_util_set_default_sysreg_cb("mecid_a0_el2", 0UL);
	(void)host_util_set_default_sysreg_cb("mecid_a1_el2", 0UL);
	(void)host_util_set_default_sysreg_cb("vmecid_p_el2", 0UL);
	(void)host_util_set_default_sysreg_cb("vmecid_a_el2", 0UL);

	/*
	 * Fake host runs the RMM code in an EL2 context. Set CurrentEL to EL2
	 * (bits [3:2] == 0b10).
	 */
	ret = host_util_set_default_sysreg_cb("CurrentEl",
					    INPLACE(CurrentEL_EL, 2UL));

	/*
	 * Only check the return value of the last callback setup, to detect
	 * if we are out of callback slots.
	 */
	if (ret != 0) {
		panic();
	}

	/* Initialize the boot manifest */
	boot_manifest->version = RMM_EL3_MANIFEST_MAKE_VERSION(
						U(0), U(6));
	boot_manifest->plat_data = (uintptr_t)NULL;

	/*
	 * Set up SMMUv3 register pages with hardware ID register values
	 * matching the FVP model configuration (from shrinkwrap YAML).
	 */
	(void)memset(host_smmu_ns_page, 0, sizeof(host_smmu_ns_page));
	(void)memset(host_smmu_r_page, 0, sizeof(host_smmu_r_page));

	/* NS Page 0 ID registers */
	*(uint32_t *)&host_smmu_ns_page[0x00] = 0x498F76BBU;	/* SMMU_IDR0 */
	*(uint32_t *)&host_smmu_ns_page[0x04] = 0x0E733D10U;	/* SMMU_IDR1 */
	*(uint32_t *)&host_smmu_ns_page[0x0C] = 0x0000773CU;	/* SMMU_IDR3 */
	*(uint32_t *)&host_smmu_ns_page[0x14] = 0x000005F6U;	/* SMMU_IDR5 (D128 bit set) */
	*(uint32_t *)&host_smmu_ns_page[0x1C] = 0x00000003U;	/* SMMU_AIDR */

	/* Realm Page 0 ID registers */
	/* BTM allows this SMMU to use CMDQ polling without MSI support. */
	*(uint32_t *)&host_smmu_r_page[0x000] = 0x01010400U;	/* SMMU_R_IDR0 */
	*(uint32_t *)&host_smmu_r_page[0x00C] = 0x00010000U;	/* SMMU_R_IDR3 */
	*(uint32_t *)&host_smmu_r_page[0x220] = 0x0000000FU;	/* SMMU_R_MECIDR */

	/*
	 * Second SMMU: same as first but without Broadcast TLB Maintenance
	 * (IDR0.BTM, bit 5 cleared).
	 */
	(void)memset(host_smmu_ns_page_1, 0, sizeof(host_smmu_ns_page_1));
	(void)memset(host_smmu_r_page_1, 0, sizeof(host_smmu_r_page_1));

	*(uint32_t *)&host_smmu_ns_page_1[0x00] = 0x498F769BU;	/* SMMU_IDR0 (no BTM) */
	*(uint32_t *)&host_smmu_ns_page_1[0x04] = 0x0E733D10U;	/* SMMU_IDR1 */
	*(uint32_t *)&host_smmu_ns_page_1[0x0C] = 0x0000773CU;	/* SMMU_IDR3 */
	*(uint32_t *)&host_smmu_ns_page_1[0x14] = 0x000005F6U;	/* SMMU_IDR5 */
	*(uint32_t *)&host_smmu_ns_page_1[0x1C] = 0x00000003U;	/* SMMU_AIDR */

	*(uint32_t *)&host_smmu_r_page_1[0x000] = 0x01012400U;	/* SMMU_R_IDR0 */
	*(uint32_t *)&host_smmu_r_page_1[0x00C] = 0x00010000U;	/* SMMU_R_IDR3 */
	*(uint32_t *)&host_smmu_r_page_1[0x220] = 0x0000000FU;	/* SMMU_R_MECIDR */

	/* Set up SMMU info array for boot manifest */
	host_smmu_info[0].smmu_base = (uint64_t)(uintptr_t)host_smmu_ns_page;
	host_smmu_info[0].smmu_r_base = (uint64_t)(uintptr_t)host_smmu_r_page;
	host_smmu_info[0].irq_flags = RMI_IRQ_DISABLED << RMM_SMMU_IRQ_MODE_SHIFT;
	host_smmu_info[0].gerror_intr_num = 0U;
	host_smmu_info[0].eventq_intr_num = 0U;
	host_smmu_info[0].priq_intr_num = 0U;
	host_smmu_info[0].cmdq_sync_intr_num = 0U;
	host_smmu_info[1].smmu_base = (uint64_t)(uintptr_t)host_smmu_ns_page_1;
	host_smmu_info[1].smmu_r_base = (uint64_t)(uintptr_t)host_smmu_r_page_1;
	host_smmu_info[1].irq_flags = RMI_IRQ_DISABLED << RMM_SMMU_IRQ_MODE_SHIFT;
	host_smmu_info[1].gerror_intr_num = 0U;
	host_smmu_info[1].eventq_intr_num = 0U;
	host_smmu_info[1].priq_intr_num = 0U;
	host_smmu_info[1].cmdq_sync_intr_num = 0U;
	boot_manifest->plat_smmu.num_smmus = ARRAY_SIZE(host_smmu_info);
	boot_manifest->plat_smmu.smmus = host_smmu_info;
	boot_manifest->plat_smmu.checksum = 0UL;

	host_utils_pci_setup_root_complex(&boot_manifest->plat_root_complex);
}

unsigned long host_util_get_smmu_ns_base(unsigned int idx)
{
	return (unsigned long)host_smmu_info[idx].smmu_base;
}

static realm_entrypoint_t realm_entries[HOST_UTIL_MAX_REALM_ENTRIES];
static unsigned int realm_entry_count;

void host_util_set_realm_entry(realm_entrypoint_t ep)
{
	assert(realm_entry_count < HOST_UTIL_MAX_REALM_ENTRIES);
	realm_entries[realm_entry_count++] = ep;
}

int host_util_rec_run(unsigned long *rec_regs, unsigned long *rec_sp_el0)
{
	unsigned long pc = read_elr_el2();
	realm_entrypoint_t realm_ep = NULL;
	uintptr_t pc_addr = (uintptr_t)pc;
	uintptr_t next_pc = pc_addr + 4UL;

	/*
	 * host_util_rsi_helper() sets elr_el2 to (entry_point - 4) so
	 * that advance_pc() brings it back to the real function address.
	 * When the RMM emulates a stage-2 data abort instead (e.g.
	 * HOST_CALL hits an unmapped IPA), advance_pc() is NOT called
	 * and the saved PC stays at (entry_point - 4).
	 *
	 * Detect this off-by-4 case by checking whether (pc + 4) matches
	 * a registered realm entry point, and correct it.  This simulates
	 * the realm retrying the faulting SMC instruction.
	 */
	for (unsigned int i = 0; i < realm_entry_count; i++) {
		uintptr_t entry = (uintptr_t)realm_entries[i];

		if (entry == pc_addr) {
			realm_ep = realm_entries[i];
			break;
		}

		if (entry == next_pc) {
			pc = (unsigned long)entry;
			realm_ep = realm_entries[i];
			write_elr_el2(pc);
			break;
		}
	}

	if (realm_ep == NULL) {
		(void)fprintf(stderr, "[DEBUG] host_util_rec_run: invalid pc=0x%lx "
			"esr_el2=0x%lx spsr_el2=0x%lx vbar_el12=0x%lx\n",
			pc, read_esr_el2(), read_spsr_el2(), read_vbar_el12());
		write_esr_el2(ESR_EL2_EC_UNKNOWN);
		return ARM_EXCEPTION_SYNC_LEL;
	}

	write_esr_el2(0x0);
	return realm_ep(rec_regs, rec_sp_el0);
}

int host_util_rsi_helper(realm_entrypoint_t ep)
{
	/* Reduce the ep by 0x4 as RMM will advance_pc as part of handling RSI */
	write_elr_el2((u_register_t) ep - 0x4);
	write_esr_el2(ESR_EL2_EC_SMC);

	return ARM_EXCEPTION_SYNC_LEL;
}
