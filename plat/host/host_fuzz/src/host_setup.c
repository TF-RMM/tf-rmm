/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <arch_helpers.h>
#include <attest_app.h>
#include <buffer.h>
#include <debug.h>
#include <dev_assign_app.h>
#include <entropy.h>
#include <fuzzer_protocol.h>
#include <glob_data.h>
#include <granule.h>
#include <harness_utils.h>
#include <host_rmi_wrappers.h>
#include <host_utils.h>
#define MINICORO_IMPL
#include <minicoro.h>
#include <pcpu_data.h>
#include <platform_api.h>
#include <random_app.h>
#include <rmm_el3_ifc.h>
#include <signal.h>
#include <smc-rmi.h>
#include <smc-rsi.h>
#include <sro_context.h>
#include <status.h>
#include <stdio.h>
#include <stdlib.h>
#include <tracking_region.h>
#include <unistd.h>

/* LLVM/GCC gcov runtime: flush .gcda files */
extern void __gcov_dump(void);

/* Create a simple 4 level (Lvl 0 - LvL 3) RTT structure */
#define RTT_COUNT 4


/* Define the EL3-RMM interface version as set from EL3 */
#define EL3_IFC_ABI_VERSION		\
	RMM_EL3_IFC_MAKE_VERSION(RMM_EL3_IFC_VERS_MAJOR, RMM_EL3_IFC_VERS_MINOR)
#define RMM_EL3_MAX_CPUS		(1U)

static unsigned int next_granule_index;

/* Instrumentation: track crash context for signal handler */
static volatile uint8_t g_last_command;
static volatile uint64_t g_loop_count;
static volatile const char *g_sro_phase = "none";
static volatile unsigned long g_sro_consumed_entries;

/* Max entries in a granule-sized address list (4096 / sizeof(uintptr_t)) */
#define SRO_ADDR_LIST_MAX_ENTRIES  (GRANULE_SIZE / sizeof(uintptr_t))

/*
 * Persistent SRO state for explicit SRO commands (SRO_DONATE,
 * SRO_RECLAIM, SRO_CONTINUE). These allow the fuzz corpus to drive
 * the SRO protocol step-by-step after REALM/REC CREATE and DESTROY.
 */
static unsigned long sro_ctx_handle;
static unsigned long sro_ctx_status;
static unsigned long sro_ctx_donate_req;
static uintptr_t *fuzz_sro_addr_list;

static void crash_signal_handler(int sig, siginfo_t *info, void *ctx)
{
	char buf[256];
	int len;

	(void)ctx;
	/* BANNED-API-CHECK[IGNORE] */
	len = snprintf(buf, sizeof(buf),
		       "\n[FUZZ CRASH] sig=%d fault_addr=%p last_cmd=0x%02x "
		       "loop=%llu sro_phase=%s sro_consumed=%lu\n",
		       sig,
		       info ? info->si_addr : (void *)0,
		       (unsigned int)g_last_command,
		       (unsigned long long)g_loop_count,
		       g_sro_phase,
		       g_sro_consumed_entries);
	(void)write(STDERR_FILENO, buf, len);

	/* Reset to default so re-raise terminates with the original signal */
	signal(sig, SIG_DFL);
	raise(sig);
}

static void install_crash_handlers(void)
{
	struct sigaction sa;

	memset(&sa, 0, sizeof(sa));
	sa.sa_sigaction = crash_signal_handler;
	sa.sa_flags = SA_SIGINFO | SA_RESETHAND;
	sigemptyset(&sa.sa_mask);
	sigaction(SIGSEGV, &sa, NULL);
	sigaction(SIGABRT, &sa, NULL);
	sigaction(SIGBUS, &sa, NULL);
}
/*
 * Function to emulate the MMU enablement for the fake_host architecture.
 */
static void enable_fake_host_mmu(void)
{
	write_sctlr_el2(SCTLR_ELx_WXN_BIT | SCTLR_ELx_M_BIT);
}

static void *allocate_granule(void)
{
	unsigned long granule;

	if (next_granule_index >= HOST_NR_GRANULES) {
		return NULL;
	}

	granule = host_util_get_granule_base() + next_granule_index * GRANULE_SIZE;
	++next_granule_index;

	return (void *)granule;
}

/*
 * RSI command queue: populated by COMMAND_RSI_CALL from corpus,
 * drained by the realm coroutine on REC_ENTER.
 */
#define RSI_QUEUE_MAX 64

/* RSI command flags for struct rsi_cmd::flags */
#define RSI_CMD_FLAG_LOOP_INCOMPLETE	UL(0x1)

struct rsi_cmd {
	unsigned long fid;
	unsigned long flags;
	unsigned long args[8];
};

static struct rsi_cmd rsi_queue[RSI_QUEUE_MAX];
static unsigned int rsi_queue_head;
static unsigned int rsi_queue_tail;

static void rsi_queue_reset(void)
{
	rsi_queue_head = 0;
	rsi_queue_tail = 0;
}

static bool rsi_queue_empty(void)
{
	return rsi_queue_head == rsi_queue_tail;
}

static bool rsi_queue_push(const struct rsi_cmd *cmd)
{
	unsigned int next = (rsi_queue_tail + 1) % RSI_QUEUE_MAX;

	if (next == rsi_queue_head) {
		return false; /* queue full */
	}
	rsi_queue[rsi_queue_tail] = *cmd;
	rsi_queue_tail = next;
	return true;
}

static bool rsi_queue_pop(struct rsi_cmd *cmd)
{
	if (rsi_queue_empty()) {
		return false;
	}
	*cmd = rsi_queue[rsi_queue_head];
	rsi_queue_head = (rsi_queue_head + 1) % RSI_QUEUE_MAX;
	return true;
}

/* Shared state between realm_start wrapper and realm coroutine */
static unsigned long *g_fuzz_rec_regs;
static int g_fuzz_realm_ret;
static mco_coro *g_fuzz_realm_coro;

/*
 * Yield from realm coroutine to issue an RSI call.
 * Caller must have populated g_fuzz_rec_regs[0..8] with the RSI FID + args.
 * On resume, g_fuzz_rec_regs contains the RSI response.
 */
static void fuzz_realm_rsi_call(mco_coro *co)
{
	g_fuzz_realm_ret = ARM_EXCEPTION_SYNC_LEL;
	mco_yield(co);
}

/*
 * Realm coroutine: drains RSI commands from the queue.
 * Each iteration pops one RSI command, sets up the registers,
 * and yields to let RMM process the RSI.
 *
 * When RSI_CMD_FLAG_LOOP_INCOMPLETE is set on a command, the
 * coroutine re-issues the same RSI (advancing arg2/offset by
 * the bytes-written value in x1) while RMM returns RSI_INCOMPLETE.
 * This covers RSI_ATTEST_TOKEN_CONTINUE and any future RSI that
 * follows the same offset-advancing protocol.
 */
static void fuzz_realm_coro(mco_coro *co)
{
	struct rsi_cmd cmd;

	while (rsi_queue_pop(&cmd)) {
		g_fuzz_rec_regs[0] = cmd.fid;
		g_fuzz_rec_regs[1] = cmd.args[0];
		g_fuzz_rec_regs[2] = cmd.args[1];
		g_fuzz_rec_regs[3] = cmd.args[2];
		g_fuzz_rec_regs[4] = cmd.args[3];
		g_fuzz_rec_regs[5] = cmd.args[4];
		g_fuzz_rec_regs[6] = cmd.args[5];
		g_fuzz_rec_regs[7] = cmd.args[6];
		g_fuzz_rec_regs[8] = cmd.args[7];

		fuzz_realm_rsi_call(co);

		/*
		 * If the corpus flagged this command for looping,
		 * re-issue on RSI_INCOMPLETE with updated offset.
		 * Bound iterations to avoid hangs when no progress
		 * is made (e.g. bytes-written == 0) or when the
		 * token requires many round-trips.
		 */
		if (cmd.flags & RSI_CMD_FLAG_LOOP_INCOMPLETE) {
			unsigned long offset = cmd.args[1]; /* initial offset */
			unsigned int loop_limit = 256;

			while (g_fuzz_rec_regs[0] == RSI_INCOMPLETE &&
			       loop_limit-- > 0) {
				assert((cmd.fid & ~SMC_SVE_HINT) == SMC_RSI_ATTEST_TOKEN_CONTINUE);
				unsigned long progress = g_fuzz_rec_regs[1];

				if (progress == 0) {
					break;
				}

				offset += progress;

				g_fuzz_rec_regs[0] = cmd.fid;
				g_fuzz_rec_regs[1] = cmd.args[0];
				g_fuzz_rec_regs[2] = offset;
				g_fuzz_rec_regs[3] = cmd.args[2];
				fuzz_realm_rsi_call(co);
			}
		}
	}

	/* All queued RSIs processed; exit realm with FIQ */
	g_fuzz_realm_ret = ARM_EXCEPTION_FIQ_LEL;
}

/*
 * realm_start: entry point for realm execution, called by host_util_rec_run.
 * Creates/resumes a coroutine that drains the RSI queue.
 */
static int realm_fin(unsigned long *regs, unsigned long *sp_el0);
static int realm_start(unsigned long *regs, unsigned long *sp_el0)
{
	(void)sp_el0;

	g_fuzz_rec_regs = regs;

	if (g_fuzz_realm_coro == NULL) {
		/*
		 * If no RSIs are queued, do a basic RSI_VERSION and exit.
		 */
		if (rsi_queue_empty()) {
			regs[0] = SMC_RSI_VERSION;
			regs[1] = MAKE_RSI_REVISION(1, 0);
			return host_util_rsi_helper(realm_fin);
		}

		mco_desc desc = mco_desc_init(fuzz_realm_coro, 0);
		mco_result res = mco_create(&g_fuzz_realm_coro, &desc);

		if (res != MCO_SUCCESS) {
			ERROR("Failed to create realm coroutine\n");
			return ARM_EXCEPTION_FIQ_LEL;
		}
	}

	mco_resume(g_fuzz_realm_coro);

	if (mco_status(g_fuzz_realm_coro) == MCO_DEAD) {
		mco_destroy(g_fuzz_realm_coro);
		g_fuzz_realm_coro = NULL;
	} else {
		/*
		 * Coroutine yielded for an RSI call.
		 * Set ELR_EL2 back to realm_start so we re-enter here.
		 */
		write_elr_el2((u_register_t)realm_start - 0x4);
		write_esr_el2(ESR_EL2_EC_SMC);
	}

	return g_fuzz_realm_ret;
}

/*
 * Legacy callback for the no-RSI-queue fallback path.
 */
static int realm_fin(unsigned long *regs, unsigned long *sp_el0)
{
	(void)sp_el0;

	INFO("RSI Version is 0x%lx : 0x%lx\n", regs[1], regs[2]);
	return ARM_EXCEPTION_FIQ_LEL;
}



uint64_t rmm_main(void);
void rmm_arch_init(void);

void handle_ns_smc(unsigned long function_id,
		   unsigned long arg0,
		   unsigned long arg1,
		   unsigned long arg2,
		   unsigned long arg3,
		   unsigned long arg4,
		   unsigned long arg5,
		   unsigned long arg6,
		   struct smc_result *res);

/* Boot the fuzz instance with PAS checks enabled before any NS buffer access. */
void init(void)
{
	install_crash_handlers();
	host_util_pas_enable(true);

	host_util_set_cpuid(0U);

	/*
	 * Register realm entry points so host_util_rec_run() can
	 * correct the PC when advance_pc() was skipped (stage-2 fault).
	 */
	host_util_set_realm_entry(realm_start);
	host_util_set_realm_entry(realm_fin);

	host_util_setup_sysreg_and_boot_manifest();

	/*
	 * Fake-host builds do not execute the EL2 assembly entry path, so set up
	 * the current CPU's metadata page here instead.
	 */
	pcpu_fake_host_setup(0U, 0UL);

	arch_features_query_el3_support();

	rmm_arch_init();

	plat_setup(0UL,
		   EL3_IFC_ABI_VERSION,
		   RMM_EL3_MAX_CPUS,
		   (uintptr_t)host_util_get_el3_rmm_shared_buffer(),
		   0UL);

	/*
	 * Enable the MMU. This is needed as some initialization code
	 * called by rmm_main() asserts that the mmu is enabled.
	 */
	enable_fake_host_mmu();

	/* Start RMM */
	(void)rmm_main();

	/*
	 * Activate RMM: allocate an NS granule to use as the config buffer,
	 * call RMI_RMM_CONFIG_SET then RMI_RMM_ACTIVATE.
	 * This transitions RMM from INIT to ACTIVE state so all other
	 * RMI calls can succeed.
	 */
	struct smc_result activate_res;
	void *config_buf = allocate_granule();

	host_rmi_rmm_config_set((unsigned long)config_buf, &activate_res);
	host_rmm_activate(&activate_res);
}

/* Save the next request on RMI_INCOMPLETE so a rejected call can be retried. */
static void sro_record_request(const struct smc_result *res)
{
	if (unpack_return_code(res->x[0]).status == RMI_INCOMPLETE) {
		sro_ctx_status = res->x[0];
		sro_ctx_donate_req = res->x[2];
	}
}

/*
 * The wrapper writes x1 back to its handle argument. Pass a copy so the
 * original handle stays available until the expected continuation completes.
 */
static void sro_continue(unsigned long flags, struct smc_result *res)
{
	unsigned long wrapper_handle = sro_ctx_handle;
	unsigned long donate_req;
	bool expected = EXTRACT(RMI_OP_MEM_REQ, sro_ctx_status) == RMI_OP_MEM_REQ_NONE;

	host_rmi_op_continue(&wrapper_handle, flags, &donate_req, res);
	if (unpack_return_code(res->x[0]).status == RMI_INCOMPLETE) {
		sro_record_request(res);
	} else if (expected && (res->x[0] != RMI_BUSY)) {
		/* A terminal continuation releases the binding, including on error. */
		sro_ctx_handle = 0UL;
		sro_ctx_donate_req = 0UL;
		sro_ctx_status = 0UL;
	}
}

/*
 * Reclaim up to capacity descriptors and undelegate any returned delegated
 * pages. The return value reports host-side processing status. The caller
 * reads the RMI status from res.
 */
static bool sro_reclaim(unsigned long capacity, struct smc_result *res)
{
	unsigned long entries;

	if (fuzz_sro_addr_list == NULL) {
		fuzz_sro_addr_list = allocate_granule();
		if (fuzz_sro_addr_list == NULL) {
			return false;
		}
	}

	g_sro_phase = "reclaim";
	host_rmi_op_mem_reclaim(sro_ctx_handle, fuzz_sro_addr_list, capacity, &entries, res);
	g_sro_consumed_entries = entries;
	sro_record_request(res);
	g_sro_phase = "reclaim_undelegate";
	return (entries <= capacity) &&
	       (host_sro_release_reclaimed(fuzz_sro_addr_list, entries) == 0);
}

/*
 * Cancel the active SRO when allowed, then drive reclaim and continuation.
 * Return true when a new command can safely replace the saved handle.
 */
static bool sro_finish_if_active(struct smc_result *res)
{
	while (sro_ctx_handle != 0UL) {
		return_code_t request = unpack_return_code(sro_ctx_status);

		if (request.data.incomplete.cancel == RMI_OP_CAN_CANCEL) {
			host_rmi_op_cancel(sro_ctx_handle, res);
			sro_record_request(res);
		} else if (request.data.incomplete.mem == RMI_OP_MEM_REQ_RECLAIM) {
			if (!sro_reclaim(SRO_ADDR_LIST_MAX_ENTRIES, res)) {
				return false;
			}
		} else if (request.data.incomplete.mem == RMI_OP_MEM_REQ_NONE) {
			sro_continue(0UL, res);
		} else {
			return false;
		}
		if (unpack_return_code(res->x[0]).status != RMI_INCOMPLETE) {
			return sro_ctx_handle == 0UL;
		}
	}
	return true;
}

static inline uintptr_t encode_rmi_addr_desc(uintptr_t base, unsigned long count,
					     unsigned long state)
{
	return INPLACE(RMI_ADDR_RDESC_4K_SZ, RMI_PAGE_L3) |
	       INPLACE(RMI_ADDR_RDESC_4K_CNT, count) |
	       INPLACE(RMI_ADDR_RDESC_4K_ADDR,
		       base >> GRANULE_SHIFT) |
	       INPLACE(RMI_ADDR_RDESC_4K_ST, state);
}

size_t readCorpus(int argc, char *argv[], unsigned char *buffer)
{
	size_t maxlen = 4096;
	size_t read_res = 0;
	FILE *fp = NULL;

	if (argc < 2) {
		return 1;
	}

	fp = fopen(argv[1], "rb");
	if (!fp) {
		return 1;
	}

	read_res = fread(buffer, 1, maxlen, fp);

	if (fclose(fp) || read_res < 1) {
		return 1;
	}

	return read_res;
}

void app_reset(void)
{

	app_processes_cleanup();
	attest_reset_app_state();
	random_reset_app_state();
	arch_reset_entropy();


	/*
	 * Re-initialise the random app PRNG before the attestation app, as the
	 * attestation app global init needs randomness for ECDSA key generation.
	 * Mirrors the order in runtime/core/init.c.
	 */
	random_app_init_prng();


	if (attest_app_global_init() != 0) {
		WARN("Attestation init failed.\n");
	}

	/*
	 * Re-initialise the attestation app per-CPU instance after the state
	 * reset.  attest_reset_app_state() clears attest_app_init_done[], so
	 * any subsequent realm_create (which calls attest_do_hash) would hit
	 * the assert without this call.
	 */
	attest_app_init_per_cpu_instance();
}

/*
 * Lightweight per-iteration reset: only clears granule allocation
 * state, tracking arrays and simulated PAS. Skips the expensive app teardown /
 * crypto-key regeneration done by the full reset().
 */
static void fast_reset(void)
{
	size_t alloc_size;
	uintptr_t alloc;
	size_t sro_sz;

	/* Discard all SRO operations before resetting their owning objects. */
	sro_ctx_reset();
	uintptr_t sro_va = glob_data_get_sro_ctx_va(&sro_sz);
	unsigned long *object_count = glob_data_get_sro_object_count();

	memset((void *)sro_va, 0, sro_sz);
	*object_count = 0UL;
	sro_ctx_init(sro_va, sro_sz, object_count);

	host_util_slot_reset();
	host_util_pas_reset();

	tracking_region_fine_reset();
	alloc = glob_data_get_vmids_va(&alloc_size);
	memset((void *)alloc, 0, alloc_size);
	alloc = glob_data_get_mec_state_va(&alloc_size);
	memset((void *)alloc, 0, alloc_size);

	next_granule_index = 0;

	sro_ctx_handle = 0UL;
	sro_ctx_status = 0UL;
	sro_ctx_donate_req = 0UL;
	fuzz_sro_addr_list = NULL;

	/* Reset RSI queue and destroy any live realm coroutine */
	rsi_queue_reset();
	if (g_fuzz_realm_coro != NULL) {
		mco_destroy(g_fuzz_realm_coro);
		g_fuzz_realm_coro = NULL;
	}

	/*
	 * Destroy transient app instances leaked from the previous
	 * iteration.  Persistent instances (per-CPU, created during
	 * init) are preserved.  This is unconditional so every
	 * iteration takes the same code path for AFL stability.
	 */
	app_reset_instances();
}

int execute(unsigned char *buffer, size_t read_res)
{
	struct test_buffer b = { 0 };
	struct smc_result res = { 0 };

	b.data = buffer;
	b.length = read_res;
	b.read_index = 0;
	void *_granules[256] = { 0 };

	while (1) {
		uint8_t command = 0;

		if (test_buffer_get_u8(&b, &command) < 0) {
			return 0;
		}

		g_last_command = command;
		switch (command) {
		case COMMAND_ALLOCATE_GRANULE: {
			PACKET(packet_allocate_granule, b, packet);
			_granules[packet.index] = allocate_granule();
			break;
		}

		case COMMAND_VERSION: {
			PACKET(packet_version, b, packet);
			host_rmi_version(packet.req, &res);
			if (res.x[0] == RMI_SUCCESS) {
				INFO("RMI interface version: Low: %lu.%lu High: %lu.%lu\n",
				     RMI_ABI_VERSION_GET_MAJOR(res.x[1]),
				     RMI_ABI_VERSION_GET_MINOR(res.x[1]),
				     RMI_ABI_VERSION_GET_MAJOR(res.x[2]),
				     RMI_ABI_VERSION_GET_MINOR(res.x[2]));
			}
			break;
		}

		case COMMAND_GRANULE_DELEGATE: {
			PACKET(packet_granule_delegate, b, packet);
			host_rmi_granule_range_delegate(
					_granules[packet.index],
					(void *)((uintptr_t)_granules[packet.index] + GRANULE_SIZE),
					&res);
			break;
		}

		case COMMAND_GRANULE_UNDELEGATE: {
			PACKET(packet_granule_undelegate, b, packet);
			host_rmi_granule_range_undelegate(
					_granules[packet.index],
					(void *)((uintptr_t)_granules[packet.index] + GRANULE_SIZE),
					&res);
			break;
		}

		case COMMAND_RTT_DATA_MAP_INIT: {
			PACKET(packet_rtt_data_map_init, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			validate_state(_granules[packet.data_index], GRANULE_STATE_DELEGATED);
			host_rmi_rtt_data_map_init(
					_granules[packet.rd_index],
					_granules[packet.data_index],
					packet.ipa,
					_granules[packet.src],
					packet.flags,
					&res);
			break;
		}

		case COMMAND_RTT_DATA_UNMAP: {
			PACKET(packet_rtt_data_unmap, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_data_unmap(
					_granules[packet.rd_index],
					packet.base,
					packet.top,
					packet.flags,
					0UL,
					&res);
			break;
		}

		case COMMAND_RTT_DATA_MAP: {
			PACKET(packet_rtt_data_map, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_data_map(
					_granules[packet.rd_index],
					packet.base,
					packet.top,
					packet.flags,
					packet.oaddr,
					&res);
			break;
		}

		case COMMAND_REALM_ACTIVATE: {
			PACKET(packet_realm_activate, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_realm_activate(_granules[packet.rd_index], &res);
			break;
		}

		case COMMAND_REALM_CREATE: {
			PACKET(packet_realm_create, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_DELEGATED);
			validate_state(_granules[packet.param_index], GRANULE_STATE_NS);
			validate_state(_granules[packet.rtt_base_index], GRANULE_STATE_DELEGATED);

			struct rmi_realm_params *realm_params = _granules[packet.param_index];

			/*
			 * Uninitialized realm_params will hit assert, which we need to avoid.
			 * Null realm_params or wrong granule state, will only emit RMI_INPUT_ERROR,
			 * therefore no need to fill realm_params in that case.
			 */
			if (realm_params && granule_state_is(
					    (uintptr_t)_granules[packet.param_index],
					    GRANULE_STATE_NS)) {
				memset(realm_params, 0, sizeof(*realm_params));

				realm_params->flags0 = packet.flags;
				realm_params->s2sz = packet.s2sz;
				realm_params->sve_vl = packet.sve_vl;
				realm_params->num_bps = packet.num_bps;
				realm_params->num_wps = packet.num_wps;
				realm_params->pmu_num_ctrs = packet.pmu_num_ctrs;
				realm_params->algorithm = packet.hash_algo;
				realm_params->rtt_base =
						(uintptr_t)_granules[packet.rtt_base_index];
				realm_params->rtt_level_start = packet.rtt_level_start;
				realm_params->rtt_num_start = packet.rtt_num_start;
			}

			/*
			 * At this point realm_params will either cause RMI_INPUT_ERROR
			 * or will succeed. We want to explore RMI_INPUT ERROR, so won't restrict
			 */
			if (!sro_finish_if_active(&res)) {
				break;
			}

			host_rmi_realm_create(_granules[packet.rd_index], realm_params,
					      &sro_ctx_handle,
					      &sro_ctx_donate_req, &res);
			sro_record_request(&res);
			break;
		}

		case COMMAND_REALM_DESTROY: {
			PACKET(packet_realm_destroy, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);

			if (!sro_finish_if_active(&res)) {
				break;
			}

			host_rmi_realm_destroy(_granules[packet.rd_index],
					       (void *)&sro_ctx_handle, &res);
			sro_record_request(&res);
			break;
		}

		case COMMAND_REALM_TERMINATE: {
			PACKET(packet_realm_terminate, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_realm_terminate(_granules[packet.rd_index], &res);
			break;
		}

		case COMMAND_REC_CREATE: {
			PACKET(packet_rec_create, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			validate_state(_granules[packet.rec_index], GRANULE_STATE_DELEGATED);
			validate_state(_granules[packet.param_index], GRANULE_STATE_NS);

			struct rmi_rec_params *rec_params = _granules[packet.param_index];
			/*
			 * Uninitialized rec_params will hit assert, which we need to avoid.
			 * Null rec_params or wrong granule state, will only emit RMI_INPUT_ERROR,
			 * therefore no need to fill rec_params in that case.
			 */
			if (rec_params && granule_state_is(
					    (uintptr_t)_granules[packet.param_index],
					    GRANULE_STATE_NS)) {
				memset(rec_params, 0x00, sizeof(*rec_params));
				rec_params->flags = packet.flags;
				rec_params->mpidr = packet.mpidr;
				rec_params->pc = (uintptr_t)realm_start;

				printf("PC 0x%08lx\n", rec_params->pc);
			}

			if (!sro_finish_if_active(&res)) {
				break;
			}

			/*
			 * At this point rec_params will either cause RMI_INPUT_ERROR
			 * or will succeed. We want to explore RMI_INPUT ERROR, so won't restrict
			 */
			host_rmi_rec_create(
					_granules[packet.rd_index],
					_granules[packet.rec_index],
					rec_params,
					&sro_ctx_handle, &sro_ctx_donate_req,
					&res);
			sro_record_request(&res);
			break;
		}

		case COMMAND_REC_DESTROY: {
			PACKET(packet_rec_destroy, b, packet);
			validate_state(_granules[packet.rec_index], GRANULE_STATE_REC);

			if (!sro_finish_if_active(&res)) {
				break;
			}

			host_rmi_rec_destroy(_granules[packet.rec_index],
					     (void *)&sro_ctx_handle, &res);
			sro_record_request(&res);
			break;
		}

		case COMMAND_REC_ENTER: {
			PACKET(packet_rec_enter, b, packet);
			validate_state(_granules[packet.rec_index], GRANULE_STATE_REC);
			validate_state(_granules[packet.run_index], GRANULE_STATE_NS);

			struct rmi_rec_run *rec_run = _granules[packet.run_index];
			if (rec_run && granule_state_is(
					    (uintptr_t)_granules[packet.run_index],
					    GRANULE_STATE_NS)) {
				memset(rec_run, 0x00, sizeof(*rec_run));
			}

			host_rmi_rec_enter(_granules[packet.rec_index], rec_run, &res);
			break;
		}

		case COMMAND_RTT_CREATE: {
			PACKET(packet_rtt_create, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			validate_state(_granules[packet.rtt_index], GRANULE_STATE_DELEGATED);
			host_rmi_rtt_create(
					_granules[packet.rd_index],
					_granules[packet.rtt_index],
					(void *)packet.ipa,
					packet.level, &res);
			break;
		}

		case COMMAND_RTT_DESTROY: {
			PACKET(packet_rtt_destroy, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_destroy(
					_granules[packet.rd_index],
					(void *)packet.ipa,
					packet.level, &res);
			break;
		}

		case COMMAND_RTT_MAP_UNPROTECTED: {
			PACKET(packet_rtt_map_unprotected, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_unprot_map(
					_granules[packet.rd_index],
					packet.base,
					packet.top,
					packet.flags,
					packet.oaddr, &res);
			break;
		}

		case COMMAND_RTT_READ_ENTRY: {
			PACKET(packet_rtt_read_entry, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_read_entry(
					_granules[packet.rd_index],
					packet.ipa,
					packet.level, &res);
			break;
		}

		case COMMAND_RTT_UNPROT_UNMAP: {
			PACKET(packet_rtt_unprot_unmap, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_unprot_unmap(
					_granules[packet.rd_index],
					packet.base,
					packet.top,
					packet.flags,
					packet.oaddr, &res);
			break;
		}

		case COMMAND_PSCI_COMPLETE: {
			PACKET(packet_psci_complete, b, packet);
			validate_state(_granules[packet.calling_rec], GRANULE_STATE_REC);
			host_rmi_psci_complete(
					_granules[packet.calling_rec],
					packet.status, &res);
			break;
		}

		case COMMAND_FEATURES: {
			PACKET(packet_features, b, packet);
			host_rmi_features(packet.index, &res);
			if (res.x[0] == RMI_SUCCESS) {
				INFO("<i> Feature register value: 0x%08lX\n", res.x[1]);
			}
			break;
		}

		case COMMAND_RTT_FOLD: {
			PACKET(packet_rtt_fold, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_fold(
					_granules[packet.rd_index],
					packet.ipa,
					packet.level, &res);
			break;
		}

		case COMMAND_RTT_INIT_RIPAS: {
			PACKET(packet_rtt_init_ripas, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			host_rmi_rtt_init_ripas(
					_granules[packet.rd_index],
					packet.base, packet.top, &res);
			break;
		}

		case COMMAND_RTT_SET_RIPAS: {
			PACKET(packet_rtt_set_ripas, b, packet);
			validate_state(_granules[packet.rd_index], GRANULE_STATE_RD);
			validate_state(_granules[packet.rec_index], GRANULE_STATE_REC);
			host_rmi_rtt_set_ripas(
					_granules[packet.rd_index],
					_granules[packet.rec_index],
					packet.base, packet.top, &res);
			break;
		}

		case COMMAND_RMM_CONFIG_GET: {
			PACKET(packet_rmm_config_get, b, packet);
			validate_state(_granules[packet.config_index], GRANULE_STATE_NS);
			host_rmi_rmm_config_get(
					(unsigned long)_granules[packet.config_index],
					&res);
			break;
		}

		case COMMAND_RMM_CONFIG_SET: {
			PACKET(packet_rmm_config_set, b, packet);
			validate_state(_granules[packet.config_index], GRANULE_STATE_NS);
			host_rmi_rmm_config_set(
					(unsigned long)_granules[packet.config_index],
					&res);
			break;
		}

		case COMMAND_GRANULE_TRACKING_GET: {
			PACKET(packet_granule_tracking_get, b, packet);
			host_rmi_granule_tracking_get(
					(unsigned long)_granules[packet.granule_index],
					(unsigned long)_granules[packet.granule_index] + GRANULE_SIZE,
					&res);
			break;
		}

		case COMMAND_SRO_DONATE: {
			PACKET(packet_sro_donate, b, packet);
			unsigned long donate_count = (unsigned long)packet.count;

			/*
			 * If count is 0, read from the donate_req returned by
			 * the previous REC_CREATE_SRO / SRO_CONTINUE call.
			 */
			if (donate_count == 0UL) {
				donate_count = EXTRACT(RMI_OP_DONATE_BLK_COUNT,
						       sro_ctx_donate_req);
			}

			/* bound the donate count */
			if (donate_count > 512UL) {
				donate_count = 512UL;
			}

			if (fuzz_sro_addr_list == NULL) {
				fuzz_sro_addr_list = allocate_granule();
				if (fuzz_sro_addr_list == NULL) {
					break;
				}
				memset(fuzz_sro_addr_list, 0, GRANULE_SIZE);
			}

			for (unsigned int i = 0U; i < donate_count; i++) {
				void *aux = allocate_granule();

				if (aux == NULL) {
					donate_count = i;
					break;
				}
				uintptr_t aux_addr = (uintptr_t)aux;

				host_rmi_granule_range_delegate(
					aux,
					(void *)(aux_addr + GRANULE_SIZE),
					&res);

				fuzz_sro_addr_list[i] = encode_rmi_addr_desc(
					aux_addr, 1UL, RMI_OP_MEM_DELEGATED);
			}

			unsigned long consumed;
			unsigned long donate_req;

			g_sro_phase = "donate";
			host_rmi_op_mem_donate(sro_ctx_handle,
					       fuzz_sro_addr_list,
					       donate_count,
					       &sro_ctx_donate_req,
					       &consumed, &res);
			g_sro_consumed_entries = consumed;
			sro_record_request(&res);
			break;
		}

		case COMMAND_SRO_RECLAIM: {
			PACKET(packet_sro_reclaim, b, packet);
			unsigned long list_entries = (unsigned long)packet.list_entries;

			/* Bound the list entries */
			if (list_entries > 512UL) {
				list_entries = 512UL;
			}

			(void)sro_reclaim(list_entries, &res);
			break;
		}

		case COMMAND_SRO_CONTINUE: {
			PACKET(packet_sro_continue, b, packet);

			g_sro_phase = "continue";
			sro_continue(packet.flags, &res);
			break;
		}

		case COMMAND_RSI_CALL: {
			PACKET(packet_rsi_call, b, packet);
			struct rsi_cmd cmd = {
				.fid = packet.fid,
				.flags = packet.flags,
				.args = {
					packet.arg1, packet.arg2,
					packet.arg3, packet.arg4,
					packet.arg5, packet.arg6,
					packet.arg7, packet.arg8
				}
			};
			rsi_queue_push(&cmd);
			break;
		}

		default: {
			uint8_t args[7] = { 0 };

			if (test_buffer_get_data(&b, args, sizeof(args)) < 0) {
				return 0;
			}

			handle_ns_smc(0xc4000100 | command,
				      args[0], args[1],
				      args[2], args[3],
				      args[4], args[5],
				      args[6],
				      &res);
			break;
		}
		}
		if (res.x[0] != RMI_SUCCESS) {
			ERROR("<!> ====== RMI call failed status = %lu.\n", res.x[0]);
		}
	}
}

#ifdef PERSISTENT_MODE

__AFL_FUZZ_INIT();

#endif

#define MINIMUM_LENGTH_FOR_FUZZING 128

int main(int argc, char *argv[])
{
	host_util_initialise_app_headers(argc, argv);

	VERBOSE("RMM: Beginning of Fake Host execution\n");

	init();

	/*
	 * Flush coverage data for init() before the AFL forkserver starts.
	 * Code before __AFL_INIT() runs only in the parent process, which
	 * never exits cleanly, so its gcov counters would be lost without
	 * an explicit dump here.
	 */
	__gcov_dump();
#ifdef PERSISTENT_MODE

	/*
	 * Kill app processes spawned during init()/rmm_main() before the
	 * fork server starts.  The parent only forks children and never
	 * calls execute(), so its app processes would sit idle forever.
	 * Each AFL child will re-spawn fresh app processes via app_reset().
	 */
	app_processes_cleanup();

	__AFL_INIT();
	app_reset();

	unsigned char *buffer = __AFL_FUZZ_TESTCASE_BUF;

	/* Starting AFL_LOOP */
	while (__AFL_LOOP(10000)) {
		g_loop_count++;
		fast_reset();
		size_t len = __AFL_FUZZ_TESTCASE_LEN;
		/* INFO("Loop: %d Len: %lu\n", loop++, len); */

		if (len < MINIMUM_LENGTH_FOR_FUZZING) {
			continue;
		}
		execute(buffer, len);
	}

#else
	unsigned char buffer[4096] = { 0 };
	size_t read_res = readCorpus(argc, argv, buffer);
	execute(buffer, read_res);

#endif

	VERBOSE("RMM: Fake Host execution completed\n");
	app_processes_cleanup();

	return 0;
}
