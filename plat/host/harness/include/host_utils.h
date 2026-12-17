/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef HOST_UTILS_H
#define HOST_UTILS_H

#include <arch_features.h>
#include <arch_helpers.h>
#include <types.h>
#include <utils_def.h>

/* Total number of DRAM granules on the current platform */
#define HOST_NR_GRANULES		(HOST_DRAM_SIZE/GRANULE_SIZE)

/* Total number of non-coherent device granules on the current platform */
#define HOST_NR_NCOH_GRANULES		(HOST_NCOH_DEV_SIZE/GRANULE_SIZE)

/* Number of SMMUs described by the host boot manifest. */
#define HOST_NR_SMMUS			(2U)

/* Maximum number of sysregs for which we can install callbacks */
#define SYSREG_MAX_CBS		(36U)

/* Maximum size allowed for a sysreg name */
#define MAX_SYSREG_NAME_LEN	(25U)

#define WRITE_CACHED_REG(reg, value)		((cached_idreg.reg) = (value))
#define ZERO_CACHED_REGS()			((void)memset(&cached_idreg, 0, \
						 sizeof(cached_idreg)))
/*
 * Callback prototype invoked when a sysreg is read.
 *
 * Arguments:
 *	reg - Pointer to the emulated register
 *
 * Returns:
 *	Value read from the emulated sysreg
 */
typedef u_register_t (*rd_cb_t)(u_register_t *reg);

/*
 * Callback prototype invoked when a sysreg is written.
 *
 * Arguments:
 *	val - Value to be written to the sysreg
 *	reg - Pointer to the emulated sysreg
 *
 * Returns:
 *	Void
 */
typedef void (*wr_cb_t)(u_register_t val, u_register_t *reg);

/*
 * Structure to hold the callback pointers for register access emulation.
 */
struct sysreg_cb {
	rd_cb_t rd_cb;
	wr_cb_t wr_cb;
	/*
	 * Pointer to the instance of the register corresponding to the
	 * current CPU
	 */
	u_register_t *reg;
};

/*
 * Structure to hold register access emulation data.
 */
struct sysreg_data {
	char name[MAX_SYSREG_NAME_LEN + 1U];
	struct sysreg_cb callbacks;
	u_register_t value[MAX_CPUS];
};


/***********************************************************************
 * Utility functions to be used across different host platform variants.
 **********************************************************************/

/*
 * Setup callbacks for sysreg read and write operations.
 *
 * This API allows to setup callbacks for each sysreg to be called upon
 * read or write operations. This allows to control what to return on
 * a read or how to process a write.
 *
 * Arguments:
 *	name - String containing the name of the sysreg. The name of
 *	       the sysreg cannot exceed MAX_SYSREG_NAME_LEN (excluding
 *	       the terminating NULL character) or it will be truncated.
 *	rd_cb - Callback to be invoked on a read operation.
 *	wr_cb - Callback to be invoked on a write operation.
 *	init - Value used as reset value for the sysreg.
 *
 * Returns:
 *	0 on success or a negative error code otherwise.
 */
int host_util_set_sysreg_cb(char *name, rd_cb_t rd_cb, wr_cb_t wr_cb,
			    u_register_t init);

/*
 * Setup generic callbacks for sysreg read and write operations.
 *
 * This API allows to setup generic callbacks for each sysreg to be called upon
 * read or write operations.
 *
 * Arguments:
 *	name - String containing the name of the sysreg. The name of
 *	       the sysreg cannot exceed MAX_SYSREG_NAME_LEN (excluding
 *	       the terminating NULL character) or it will be truncated.
 *	init - Value used as reset value for the sysreg.
 *
 * Returns:
 *	0 on success or a negative error code otherwise.
 */
int host_util_set_default_sysreg_cb(char *name, u_register_t init);

/*
 * Save the sysreg state across all PEs in the system along with registered
 * callbacks. This function must only be used during RMM runtime bring-up,
 * at a point wherein the system is initialized properly and can restored
 * for later test iterations.
 */
void host_util_take_sysreg_snapshot(void);

/*
 * Restore a saved sysreg state and associated callbacks. The state is already
 * assumed to be saved prior to calling this API.
 */
void host_util_restore_sysreg_snapshot(void);

/*
 * Zero all sysreg values and unregister all sysreg callbacks.
 */
void host_util_zero_sysregs_and_cbs(void);

/*
 * Return the configured address for the granule base.
 */
unsigned long host_util_get_granule_base(void);

/*
 * Return the configured address for the dev granule base.
 */
unsigned long host_util_get_dev_granule_base(void);

#ifndef CBMC
/*
 * Common slot buffer operations using mmap aliasing.
 */
void *host_util_slot_map(unsigned int slot, unsigned long addr);
void host_util_slot_unmap(void *buf);
unsigned int host_util_buf_to_slot(void *buf);
void host_util_slot_switch(unsigned int cpuid);
void host_util_slot_reset(void);

/*
 * Enable or disable simulated NS/Realm PAS checks. Enabling starts with all
 * modeled DRAM and device pages in NS PAS. Calls to the model must be serialized
 * by the harness; no RMM tracking metadata or locks are used.
 */
void host_util_pas_enable(bool enable);

/* Restore all modeled pages to their initial NS PAS between fuzz iterations. */
void host_util_pas_reset(void);

/*
 * Set the PAS of an aligned range of @granule_count pages. Return false for an
 * empty, unaligned or unbacked range, without changing any page. When PAS checks
 * are disabled, return true without changing the model.
 */
bool host_util_pas_set(unsigned long addr, unsigned long granule_count,
		       bool realm);

/*
 * Return whether an NS access to @buf covers only backed pages in NS PAS or
 * backed ECAM MMIO. Resolve slot aliases to their current PAs; direct addresses
 * are used by MMIO. Empty accesses and accesses with PAS checks disabled
 * succeed.
 */
bool host_util_ns_access_valid(const void *buf, unsigned long size);
#endif /* !CBMC */

/*
 * Set the current CPU emulated by the platform.
 */
void host_util_set_cpuid(unsigned int cpuid);

/*
 * Return the callbacks for a given sysreg or NULL
 * if no callbacks are found.
 *
 * Arguments:
 *	name - String containing the name of the sysreg. The name cannot exceed
 *	       MAX_SYSREG_NAME_LEN (excluding the terminatig NULL character)
 *	       or it will be truncated.
 */
struct sysreg_cb *host_util_get_sysreg_cb(char *name);

/*
 * Performs some initialization needed before RMM can be run, such as
 * setting up callbacks for sysreg access.
 */
void host_util_setup_sysreg_and_boot_manifest(void);

/*
 * Return the address of the EL3 RMM shared buffer.
 */
unsigned char *host_util_get_el3_rmm_shared_buffer(void);

/* Prototype for Realm entrypoint */
typedef int (*realm_entrypoint_t)(unsigned long *, unsigned long *);

/*
 * Runs the realm entrypoint as programmed in elr_el2 and resets
 * the esr_el2 before entering the Realm.
 *
 * When host_util_rsi_helper() sets elr_el2 to (ep - 4) and the RMM
 * emulates a stage-2 data abort instead of calling advance_pc(), the
 * saved PC stays at (ep - 4).  On re-entry restore_realm_state writes
 * that stale value, which would call into the middle of a C function.
 * To handle this, callers register valid entry points via
 * host_util_set_realm_entry(). host_util_rec_run() only enters those
 * registered callbacks. It corrects the off-by-4 case when it matches a
 * registered entry point and otherwise reports an unknown sync exception.
 */
int host_util_rec_run(unsigned long *rec_regs, unsigned long *rec_sp_el0);

#define HOST_UTIL_MAX_REALM_ENTRIES 8

void host_util_set_realm_entry(realm_entrypoint_t ep);

/* Helper for invoking RSI calls */
int host_util_rsi_helper(realm_entrypoint_t ep);

/*
 * Returns a heap-allocated string with the directory portion of path
 * (up to and including the last '/').  Caller must free() the result.
 */
char *host_util_get_base_dir(const char *path);

/*
 * Return the NS base physical address of the fake SMMU at the given index.
 * Used by unit tests to pass a valid psmmu_ptr to PSMMU RMI commands.
 */
unsigned long host_util_get_smmu_ns_base(unsigned int idx);

/*
 * Register all app headers (paths to ELF binaries) needed at runtime.
 */
void host_util_initialise_app_headers(int argc, char *argv[]);

/*
 * Launch the SPDM responder emulator from the given base directory.
 */
void host_util_launch_spdm_responder_emu(char *base_dir, bool require_secured_finish);

/*
 * Stop the SPDM responder process if it was launched by
 * host_util_launch_spdm_responder_emu().
 */
void host_util_stop_spdm_responder(void);

#endif /* HOST_UTILS_H */
