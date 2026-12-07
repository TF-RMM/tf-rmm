/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <activate.h>
#include <arch.h>
#include <arch_helpers.h>
#include <assert.h>
#include <buffer.h>
#include <cpuid.h>
#include <debug.h>
#include <mec.h>
#include <pcpu_data.h>
#include <psmmu.h>
#include <run.h>
#include <rwlock.h>
#include <simd.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <status.h>
/* coverity[unnecessary_header:SUPPRESS] */
#include <string.h>
#include <utils_def.h>

/* Maximum number of supported arguments */
#define MAX_NUM_ARGS		7U

/*
 * RMI calls share this lock from lifecycle validation through handler exit.
 * Deactivation takes it exclusively before inspecting or discarding tracking
 * metadata. Acquire it before any lifecycle, layout, SRO or granule lock.
 */
static rwlock_t rmi_dispatch_lock;

#define RMI_STATUS_STRING(_id)[RMI_##_id] = #_id

static const char * const rmi_status_string[] = {
	RMI_STATUS_STRING(SUCCESS),
	RMI_STATUS_STRING(ERROR_INPUT),
	RMI_STATUS_STRING(ERROR_REALM),
	RMI_STATUS_STRING(ERROR_REC),
	RMI_STATUS_STRING(ERROR_RTT),
	RMI_STATUS_STRING(ERROR_NOT_SUPPORTED),
	RMI_STATUS_STRING(ERROR_DEVICE),
	RMI_STATUS_STRING(ERROR_RTT_AUX),
	RMI_STATUS_STRING(ERROR_PSMMU_ST),
	RMI_STATUS_STRING(ERROR_DPT),
	RMI_STATUS_STRING(BUSY),
	RMI_STATUS_STRING(ERROR_GLOBAL),
	RMI_STATUS_STRING(ERROR_TRACKING),
	RMI_STATUS_STRING(INCOMPLETE),
	RMI_STATUS_STRING(BLOCKED),
	RMI_STATUS_STRING(ERROR_GPT),
	RMI_STATUS_STRING(ERROR_GRANULE)
};

COMPILER_ASSERT(ARRAY_SIZE(rmi_status_string) == RMI_ERROR_COUNT_MAX);

/*
 * At this level (in handle_ns_smc) RMI calls are dispatched according to
 * their number of input arguments. All handlers return values through a
 * struct smc_result.
 */
typedef void (*handler_0)(struct smc_result *res);
typedef void (*handler_1)(unsigned long arg0, struct smc_result *res);
typedef void (*handler_2)(unsigned long arg0, unsigned long arg1,
			  struct smc_result *res);
typedef void (*handler_3)(unsigned long arg0, unsigned long arg1,
			  unsigned long arg2, struct smc_result *res);
typedef void (*handler_4)(unsigned long arg0, unsigned long arg1,
			  unsigned long arg2, unsigned long arg3,
			  struct smc_result *res);
typedef void (*handler_5)(unsigned long arg0, unsigned long arg1,
			  unsigned long arg2, unsigned long arg3,
			  unsigned long arg4, struct smc_result *res);
typedef void (*handler_6)(unsigned long arg0, unsigned long arg1,
			  unsigned long arg2, unsigned long arg3,
			  unsigned long arg4, unsigned long arg5,
			  struct smc_result *res);

struct smc_handler {
	const char	*fn_name;
	union {
		handler_0	f_0;
		handler_1	f_1;
		handler_2	f_2;
		handler_3	f_3;
		handler_4	f_4;
		handler_5	f_5;
		handler_6	f_6;
		void		*fn_dummy;
	};
	unsigned int	num_args;
	unsigned int	num_ret_vals;
	bool		log_exec;	/* print handler execution */
	bool		log_error;	/* print in case of error status */
};

#define HANDLER(_id, _in, _out, _fn, _exec, _error)[RMI_HANDLER_ID(SMC_RMI_##_id)] = { \
	.fn_name = (#_id),				\
	.num_args = (_in),				\
	.num_ret_vals = (_out),				\
	.f_##_in = (_fn),				\
	.log_exec = (_exec),				\
	.log_error = (_error)				\
}

/*
 * The third numeric argument is the number of return values, including X0.
 * The final two arguments enable execution and error logging, respectively.
 */
static const struct smc_handler smc_handlers[] = {
	HANDLER(VERSION,		1, 3, smc_version,		 true,  true),
	HANDLER(GRANULE_RANGE_DELEGATE,	2, 2, smc_granule_range_delegate,	 false, true),
	HANDLER(GRANULE_RANGE_UNDELEGATE, 2, 2, smc_granule_range_undelegate,	 false, true),
	HANDLER(RTT_DATA_MAP_INIT,	5, 1, smc_rtt_data_map_init,	 false, false),
	HANDLER(REALM_ACTIVATE,		1, 1, smc_realm_activate,	 true,  true),
	HANDLER(REALM_CREATE,		2, 1, smc_realm_create,		 true,  true),
	HANDLER(REALM_TERMINATE,	1, 1, smc_realm_terminate,	 true,  true),
	HANDLER(REALM_DESTROY,		1, 1, smc_realm_destroy,	 true,  true),
	HANDLER(REC_CREATE,		3, 1, smc_rec_create,		 true,  true),
	HANDLER(REC_DESTROY,		1, 1, smc_rec_destroy,		 true,  true),
	HANDLER(REC_ENTER,		2, 1, smc_rec_enter,		 false, true),
	HANDLER(RTT_CREATE,		4, 1, smc_rtt_create,		 false, true),
	HANDLER(RTT_DESTROY,		3, 3, smc_rtt_destroy,		 false, true),
	HANDLER(RTT_UNPROT_MAP,		5, 2, smc_rtt_unprot_map,	 false, true),
	HANDLER(RTT_READ_ENTRY,		3, 5, smc_rtt_read_entry,	 false, true),
	HANDLER(RTT_DEV_VALIDATE,	4, 2, smc_rtt_dev_validate,	 false, true),
	HANDLER(RTT_UNPROT_UNMAP,	5, 4, smc_rtt_unprot_unmap,	 false, true),
	HANDLER(PSCI_COMPLETE,		2, 1, smc_psci_complete,	 true,  true),
	HANDLER(FEATURES,		1, 2, smc_read_feature_register, false,  true),
	HANDLER(RTT_FOLD,		3, 2, smc_rtt_fold,		 false, false),
	HANDLER(RTT_INIT_RIPAS,		3, 2, smc_rtt_init_ripas,	 false, true),
	HANDLER(RTT_SET_RIPAS,		4, 2, smc_rtt_set_ripas,	 false, true),
	HANDLER(RTT_DATA_MAP,		5, 2, smc_rtt_data_map,	 	 false, true),
	HANDLER(RTT_DATA_UNMAP,		5, 4, smc_rtt_data_unmap,	 false, true),
	HANDLER(PDEV_ABORT,		1, 1, smc_pdev_abort,		 true, true),
	HANDLER(PDEV_COMMUNICATE,	2, 1, smc_pdev_communicate,	 true, true),
	HANDLER(PDEV_CREATE,		2, 1, smc_pdev_create,		 true, true),
	HANDLER(PDEV_DESTROY,		1, 1, smc_pdev_destroy,		 true, true),
	HANDLER(PDEV_GET_STATE,		1, 2, smc_pdev_get_state,	 true, true),
	HANDLER(PDEV_STREAM_KEY_REFRESH, 3, 1, smc_pdev_stream_key_refresh, true, true),
	HANDLER(PDEV_SET_PUBKEY,	2, 1, smc_pdev_set_pubkey,	 true, true),
	HANDLER(PDEV_STOP,		1, 1, smc_pdev_stop,		 true, true),
	HANDLER(RTT_AUX_CREATE,		5, 1, smc_rtt_aux_create,	 false, true),
	HANDLER(RTT_AUX_DESTROY,	4, 3, smc_rtt_aux_destroy,	 false, true),
	HANDLER(RTT_AUX_FOLD,		4, 2, smc_rtt_aux_fold,		 false, true),
	HANDLER(RTT_AUX_MAP_PROTECTED,	3, 5, smc_rtt_aux_map_protected, false, true),
	HANDLER(RTT_AUX_MAP_UNPROTECTED, 3, 4, smc_rtt_aux_map_unprotected, false, true),
	HANDLER(RTT_AUX_UNMAP_PROTECTED, 3, 2, smc_rtt_aux_unmap_protected, false, true),
	HANDLER(RTT_AUX_UNMAP_UNPROTECTED, 3, 3, smc_rtt_aux_unmap_unprotected, false, true),
	HANDLER(VDEV_ABORT,		3, 1, smc_vdev_abort,		 true, true),
	HANDLER(VDEV_COMMUNICATE,	4, 1, smc_vdev_communicate,	 true, true),
	HANDLER(VDEV_CREATE,		4, 1, smc_vdev_create,		 true, true),
	HANDLER(VDEV_DESTROY,		3, 1, smc_vdev_destroy,		 true, true),
	HANDLER(VDEV_GET_STATE,		1, 2, smc_vdev_get_state,	 true, true),
	HANDLER(VDEV_UNLOCK,		3, 2, smc_vdev_unlock,		 true, true),
	HANDLER(RTT_SET_S2AP,		4, 2, smc_rtt_set_s2ap,		 false, true),
	HANDLER(VDEV_GET_INTERFACE_REPORT, 3, 1, smc_vdev_get_interface_report,	 true, true),
	HANDLER(VDEV_GET_MEASUREMENTS,	4, 1, smc_vdev_get_measurements, true, true),
	HANDLER(VDEV_LOCK,		3, 1, smc_vdev_lock,		 true, true),
	HANDLER(VDEV_START,		3, 1, smc_vdev_start,		 true, true),
	HANDLER(PSMMU_ACTIVATE,		2, 1, smc_psmmu_activate,	 true, true),
	HANDLER(PSMMU_DEACTIVATE,	1, 1, smc_psmmu_deactivate,	 true, true),
	HANDLER(PSMMU_ST_L2_CREATE,	2, 1, smc_psmmu_st_l2_create,	 true, true),
	HANDLER(PSMMU_ST_L2_DESTROY,	2, 1, smc_psmmu_st_l2_destroy,	 true, true),
	HANDLER(PSMMU_INFO,		2, 1, smc_psmmu_info,		 true, true),
	HANDLER(GRANULE_TRACKING_GET,	2, 4, smc_granule_tracking_get,	 true, true),
	HANDLER(GRANULE_TRACKING_SET,	3, 1, smc_granule_tracking_set,	 true, true),
	HANDLER(GPT_L1_CREATE,		1, 1, smc_gpt_l1_create,	 false, true),
	HANDLER(GPT_L1_DESTROY,		1, 1, smc_gpt_l1_destroy,	 false, true),
	HANDLER(GPT_INFO,		2, 3, smc_gpt_info,		 false, true),
	HANDLER(RMM_CONFIG_GET,		1, 1, smc_rmm_config_get,	 true, true),
	HANDLER(RMM_STATE_GET,		0, 2, smc_rmm_state_get,	 true, true),
	HANDLER(RMM_CONFIG_SET,		1, 1, smc_rmm_config_set,	 true, true),
	HANDLER(RMM_ACTIVATE,		0, 1, smc_rmm_activate,		 true, true),
	HANDLER(RMM_DEACTIVATE,		0, 1, smc_rmm_deactivate,	 true, true),
	HANDLER(OP_CANCEL,		1, 1, smc_op_cancel,		 true, true),
	HANDLER(OP_CONTINUE,		2, 3, smc_op_continue,		 true, true),
	HANDLER(PDEV_STREAM_CONNECT,	1, 2, smc_pdev_stream_connect,	 true, true),
	HANDLER(PDEV_STREAM_DISCONNECT,	3, 1, smc_pdev_stream_disconnect, true, true),
	HANDLER(PDEV_STREAM_COMPLETE,	3, 1, smc_pdev_stream_complete,	 true, true),
	HANDLER(PDEV_STREAM_KEY_PURGE,	3, 1, smc_pdev_stream_key_purge, true, true),
	HANDLER(PDEV_STREAM_INFO,	3, 5, smc_pdev_stream_info,	 true, true),
	HANDLER(OP_MEM_DONATE,		3, 3, smc_op_mem_donate,	 true, true),
	HANDLER(OP_MEM_RECLAIM,		3, 2, smc_op_mem_reclaim,	 true, true),
	HANDLER(RTT_DEV_MAP,		6, 2, smc_rtt_dev_map,		 false, true),
	HANDLER(RTT_DEV_UNMAP,		5, 4, smc_rtt_dev_unmap,	 false, true),
	HANDLER(RTT_ARCH_DEV_MAP,	4, 2, smc_rtt_arch_dev_map,	 false, true),
	HANDLER(RTT_ARCH_DEV_UNMAP,	4, 2, smc_rtt_arch_dev_unmap,	 false, true)
};

COMPILER_ASSERT(ARRAY_SIZE(smc_handlers) == SMC64_NUM_FIDS_IN_RANGE(RMI));

static inline bool rmi_handler_needs_fpu(unsigned int id)
{
#ifdef RMM_FPU_USE_AT_REL2
	if ((id == SMC_RMI_REALM_CREATE) || (id == SMC_RMI_RTT_DATA_MAP_INIT) ||
	    (id == SMC_RMI_REC_CREATE) || (id == SMC_RMI_RTT_INIT_RIPAS) ||
	    (id == SMC_RMI_OP_CONTINUE) ||
	    (id == SMC_RMI_PDEV_COMMUNICATE) ||
	    (id == SMC_RMI_PDEV_SET_PUBKEY) ||
	    (id == SMC_RMI_VDEV_COMMUNICATE)) {
		return true;
	}
#else
	(void)id;
#endif
	return false;
}

static void rmi_log_on_exit(unsigned int handler_id,
			    unsigned long args[],
			    struct smc_result *res)
{
	const struct smc_handler *handler = &smc_handlers[handler_id];
	unsigned int function_id = SMC64_RMI_FID(handler_id);
	return_code_t rc;

	if (!handler->log_exec && !handler->log_error) {
		return;
	}

	rc = unpack_return_code(res->x[0]);

	if ((handler->log_exec) ||
	    (handler->log_error && (rc.status != RMI_SUCCESS))) {
		unsigned int num;

		/*
		 * Print function name.
		 * RSI handler function SMC_RSI_RDEV_GET_INTERFACE_REPORT has
		 * maximum name length of 33 chars excluding the null terminator.
		 */
		if ((function_id == SMC_RMI_OP_CONTINUE) ||
		    (function_id == SMC_RMI_OP_CANCEL) ||
		    (function_id == SMC_RMI_OP_MEM_DONATE) ||
		    (function_id == SMC_RMI_OP_MEM_RECLAIM)) {
			INFO("      SMC_RMI_%-19s", handler->fn_name);
		} else {
			INFO("SMC_RMI_%-25s", handler->fn_name);
		}

		/* Print arguments */
		num = handler->num_args;
		assert(num <= MAX_NUM_ARGS);

		for (unsigned int i = 0U; i < num; i++) {
			INFO(" %lx", args[i]);
		}

		/* Print status */
		if (rc.status >= RMI_ERROR_COUNT_MAX) {
			INFO(" > %lx", res->x[0]);
		} else {
			INFO(" > RMI_%s", rmi_status_string[rc.status]);
		}

		/* Print conditional RmiResult data. */
		if ((rc.status == RMI_ERROR_RTT) ||
		    (rc.status == RMI_ERROR_RTT_AUX) ||
		    (rc.status == RMI_ERROR_PSMMU_ST)) {
			INFO(" %x", rc.data.level.level);
		} else if ((rc.status == RMI_ERROR_DPT) ||
			   (rc.status == RMI_ERROR_GPT) ||
			   (rc.status == RMI_ERROR_TRACKING)) {
			INFO(" %x %lx", rc.data.level_addr.level,
			     rc.data.level_addr.addr);
		}

		/* Check status for commands initiated SRO */
		if ((rc.status == RMI_INCOMPLETE) &&
		    (function_id != SMC_RMI_OP_CONTINUE) &&
		    (function_id != SMC_RMI_OP_MEM_DONATE) &&
		    (function_id != SMC_RMI_OP_MEM_RECLAIM) &&
		    (function_id != SMC_RMI_OP_CANCEL)) {
			/* X1 holds the SRO handle */
			INFO(" %lx", res->x[1]);
			/*
			 * If RmiResult::mem is RMI_OP_MEM_REQ_DONATE then
			 * X2 holds an RmiOpMemDonateReq value.
			 */
			if (rc.data.incomplete.mem == RMI_OP_MEM_REQ_DONATE) {
				INFO(" %lx", res->x[2]);
			}
		} else if ((rc.status == RMI_SUCCESS) ||
			   (rc.status == RMI_INCOMPLETE) ||
			  ((rc.status == RMI_ERROR_RTT) &&
			  ((function_id == SMC_RMI_RTT_DESTROY) ||
			   (function_id == SMC_RMI_RTT_UNPROT_UNMAP)))) {
			/* Print output values */
			num = handler->num_ret_vals;
			assert((num > 0U) && (num <= ARRAY_SIZE(res->x)));

			for (unsigned int i = 1U; i < num; i++) {
				INFO(" %lx", res->x[i]);
			}
		}
		INFO("\n");
	}
}

/*
 * Dispatch a Non-secure SMC using @function_id (X0) and @arg0..@arg6 (X1..X7).
 * @res receives the SMC status and output registers. The current CPU must have
 * no mapped buffer slots and its Non-secure SIMD state must not be saved.
 * SRO follow-ups bypass the activation-state check in every configuration;
 * their handlers validate the supplied operation handle.
 * Deactivation exclusively owns the dispatch lock; all other calls share it.
 * A deactivation racing an executing RMI returns RMI_BUSY without side effects.
 */
/* cppcheck-suppress misra-c2012-8.4 */
/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
void handle_ns_smc(unsigned int function_id,
		   unsigned long arg0,
		   unsigned long arg1,
		   unsigned long arg2,
		   unsigned long arg3,
		   unsigned long arg4,
		   unsigned long arg5,
		   unsigned long arg6,
		   struct smc_result *res)
{
	unsigned int handler_id;
	const struct smc_handler *handler = NULL;
	bool restore_ns_simd_state = false;
	struct simd_context *ns_simd_ctx;
	bool sve_hint = false;
	unsigned long args[] __unused = {arg0, arg1, arg2, arg3, arg4, arg5, arg6};

	/* Zero the result registers x[0]..x[3] */
	(void)memset(&res->x[0], 0, 4U * sizeof(res->x[0]));

	/* Save the SVE hint bit and clear it from the function ID */
	if ((function_id & SMC_SVE_HINT) != 0U) {
		sve_hint = true;
		function_id &= ~SMC_SVE_HINT;
	}

	if (IS_SMC64_RMI_FID(function_id)) {
		handler_id = RMI_HANDLER_ID(function_id);
		/* cppcheck-suppress misra-c2012-17.3 */
		if (handler_id < ARRAY_SIZE(smc_handlers)) {
			handler = &smc_handlers[handler_id];
		}
	}

	/*
	 * Check if handler exists and 'fn_dummy' is not NULL
	 * for not implemented 'function_id' calls in SMC RMI range.
	 */
	if ((handler == NULL) || (handler->fn_dummy == NULL)) {
		ERROR("[%s] unknown function_id: %x\n",
			__func__, function_id);
		res->x[0] = SMC_UNKNOWN;
		return;
	}

	/* Exclude all in-flight users before deactivation examines the layout. */
	if (function_id == SMC_RMI_RMM_DEACTIVATE) {
		if (!rwlock_write_try_acquire(&rmi_dispatch_lock)) {
			res->x[0] = RMI_BUSY;
			return;
		}
	} else {
		rwlock_read_acquire(&rmi_dispatch_lock);
	}

	/* Check RMM activation state for the RMIs */
	switch (function_id) {
	case SMC_RMI_FEATURES:
	case SMC_RMI_VERSION:
	case SMC_RMI_RMM_CONFIG_GET:
	case SMC_RMI_RMM_STATE_GET:
	case SMC_RMI_GRANULE_TRACKING_GET:
	case SMC_RMI_GPT_INFO:
	case SMC_RMI_GPT_L1_CREATE:
	case SMC_RMI_GPT_L1_DESTROY:
		/* GPT management is available before tracking activation. */
		break;
	case SMC_RMI_OP_CANCEL:
	case SMC_RMI_OP_CONTINUE:
	case SMC_RMI_OP_MEM_DONATE:
	case SMC_RMI_OP_MEM_RECLAIM:
		/* Each SRO handler validates its operation handle. */
		break;
	case SMC_RMI_RMM_CONFIG_SET:
	case SMC_RMI_RMM_ACTIVATE:
		if (get_rmm_active_state() != RMM_STATE_INIT) {
			ERROR("RMM is in invalid state\n");
			res->x[0] = RMI_ERROR_GLOBAL;
			goto out;
		}
		break;
	default:
		if (get_rmm_active_state() != RMM_STATE_ACTIVE) {
			ERROR("RMM is in invalid state\n");
			res->x[0] = RMI_ERROR_GLOBAL;
			goto out;
		}
		break;
	}

	assert(check_cpu_slots_empty());

	/* Current CPU's SIMD state must not be saved when entering RMM */
	assert(simd_is_state_saved() == false);

	/* Get current CPU's NS SIMD context */
	ns_simd_ctx = get_cpu_ns_simd_context();

	/* Set or clear SVE hint bit in the NS SIMD context */
	simd_update_smc_sve_hint(ns_simd_ctx, sve_hint);

	/* If the handler needs FPU, actively save NS simd context. */
	if (rmi_handler_needs_fpu(function_id) == true) {
		simd_context_save(ns_simd_ctx);
		restore_ns_simd_state = true;
	}

	switch (handler->num_args) {
	case 0U:
		handler->f_0(res);
		break;
	case 1U:
		handler->f_1(arg0, res);
		break;
	case 2U:
		handler->f_2(arg0, arg1, res);
		break;
	case 3U:
		handler->f_3(arg0, arg1, arg2, res);
		break;
	case 4U:
		handler->f_4(arg0, arg1, arg2, arg3, res);
		break;
	case 5U:
		handler->f_5(arg0, arg1, arg2, arg3, arg4, res);
		break;
	case 6U:
		handler->f_6(arg0, arg1, arg2, arg3, arg4, arg5, res);
		break;
	default:
		assert(false);
	}

	rmi_log_on_exit(handler_id, args, res);

	/* If the handler uses FPU, restore the saved NS simd context. */
	if (restore_ns_simd_state) {
		simd_context_restore(ns_simd_ctx);
	}

	/* Current CPU's SIMD state must not be saved when exiting RMM */
	assert(simd_is_state_saved() == false);
	assert(check_cpu_slots_empty());
	/* Check that MECID regs are reset before exit from RMM */
	assert(is_mec_reset_realm_mecid());
out:
	if (function_id == SMC_RMI_RMM_DEACTIVATE) {
		rwlock_write_release(&rmi_dispatch_lock);
	} else {
		rwlock_read_release(&rmi_dispatch_lock);
	}
}

/*
 * Identifies an abort that the RMM may recover from.
 */
struct rmm_trap_element {
	/*
	 * The PC at the time of abort.
	 */
	unsigned long aborted_pc;
	/*
	 * New value of the PC.
	 */
	unsigned long new_pc;
};

#define RMM_TRAP_HANDLER(_aborted_pc, _new_pc) \
	{ .aborted_pc = (unsigned long)(&(_aborted_pc)), \
	  .new_pc = (unsigned long)(&(_new_pc)) }

/*
 * The registered locations of load/store instructions that access NS memory.
 */
extern void *ns_read;
extern void *ns_write;
bool memcpy_ns_read_4(void *dest, const void *ns_src);
bool memcpy_ns_write_4(void *ns_dest, uint32_t value);

/*
 * The new value of the PC when the GPF occurs on a registered location.
 */
extern void *ns_access_ret_0;

static struct rmm_trap_element rmm_trap_list[] = {
	RMM_TRAP_HANDLER(ns_read, ns_access_ret_0),
	RMM_TRAP_HANDLER(ns_write, ns_access_ret_0),
	RMM_TRAP_HANDLER(memcpy_ns_read_4, ns_access_ret_0),
	RMM_TRAP_HANDLER(memcpy_ns_write_4, ns_access_ret_0),
};
#define RMM_TRAP_LIST_SIZE (sizeof(rmm_trap_list)/sizeof(struct rmm_trap_element))

/* Crash dump registers X0 - X29 */
#define DUMP_REGS	30U

typedef struct {
	uint64_t x[DUMP_REGS];
	uint64_t lr;
} dump_regs_t;

__dead2 static void fatal_abort(dump_regs_t *regs)
{
	__unused uint64_t sp_el2;
	__unused uint64_t sp_el0 = (uint64_t)regs + sizeof(dump_regs_t);
	__unused uint64_t lr = regs->lr;

	ERROR("Unexpected exception on CPU #%u:\n", my_cpuid());

	for (unsigned int i = 0U; i < DUMP_REGS; i += 2U) {
		INFO("X%u:\t\t0x%016lx   X%u:\t\t0x%016lx\n",
			i, regs->x[i], i + 1U, regs->x[i + 1U]);
	}

	/* Demangle return address */
	xpaci(lr);

	/* Switch SPSEL to read SP_EL2 register */
	write_spsel(MODE_SP_ELX);
	read_sp(sp_el2);
	write_spsel(MODE_SP_EL0);

	INFO("LR:\t\t0x%016lx\n", lr);
	INFO("SP_EL0:\t\t0x%016lx\n", sp_el0);
	INFO("SP_EL2:\t\t0x%016lx%c (0x%016lx-0x%016lx)\n", sp_el2,
		((sp_el2 < STACK_BASE_VA) ||
		 (sp_el2 >= STACK_TOP_VA)) ? '*' : ' ',
		STACK_BASE_VA, (STACK_TOP_VA - 1UL));
	INFO("ESR_EL2:\t0x%016lx\n", read_esr_el2());
	INFO("ELR_EL2:\t0x%016lx\n", read_elr_el2());
	INFO("FAR_EL2:\t0x%016lx\n", read_far_el2());
	INFO("SPSR_EL2:\t0x%016lx\n", read_spsr_el2());
	INFO("HCR_EL2:\t0x%016lx   E2H = %c\n", read_hcr_el2(),
		((read_hcr_el2() & HCR_E2H) == 0UL) ? '0' : '1');
	INFO("CPTR_EL2:\t0x%016lx\n", read_cptr_el2());
	INFO("MDCR_EL2:\t0x%016lx\n", read_mdcr_el2());
	INFO("SCTLR_EL2:\t0x%016lx\n", read_sctlr_el2());

	/* The AArch64 AAPCS mandates the usage of x29 as Frame Pointer */
	backtrace((uintptr_t)regs->x[29]);
	panic();
}

static bool is_el2_data_abort_gpf(unsigned long esr)
{
	if (((esr & MASK(ESR_EL2_EC)) == ESR_EL2_EC_DATA_ABORT_SEL) &&
	    ((esr & MASK(ESR_EL2_ABORT_FSC)) == ESR_EL2_ABORT_FSC_GPF)) {
		return true;
	}
	return false;
}

/*
 * Handles the RMM's aborts.
 * It compares the PC at the time of the abort with the registered addresses.
 * If it finds a match, it returns the new value of the PC that the RMM should
 * continue from. Other register values are preserved.
 * If no match is found, it aborts the RMM.
 */
/* cppcheck-suppress misra-c2012-8.4 */
/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
/* coverity[misra_c_2012_rule_8_7_violation:SUPPRESS] */
unsigned long handle_rmm_trap(dump_regs_t *regs)
{
	unsigned long esr = read_esr_el2();
	unsigned long elr = read_elr_el2();

	/*
	 * Only the GPF data aborts are recoverable.
	 */
	if (!is_el2_data_abort_gpf(esr)) {
		fatal_abort(regs);
	}

	for (unsigned int i = 0U; i < RMM_TRAP_LIST_SIZE; i++) {
		if (rmm_trap_list[i].aborted_pc == elr) {
			return rmm_trap_list[i].new_pc;
		}
	}

	fatal_abort(regs);

	/* Suppress unreachable error */
	/* coverity[misra_c_2012_rule_2_1_violation:SUPPRESS] */
	return 0UL;
}
