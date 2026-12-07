/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <gpt.h>
#include <granule_sro.h>
#include <smc-handler.h>
#include <smc-rmi.h>
#include <smc.h>
#include <sro.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <sro_smmu.h>
#include <status.h>
#include <stdbool.h>
#include <stddef.h>
#include <tracking_region.h>
#include <utils_def.h>

struct rmi_handles {
	sro_handle_cb cb;
};

#define SRO_HANDLE(_id, _cb)[RMI_HANDLER_ID(SMC_RMI_##_id)] = {		\
	.cb = (_cb)							\
}

static struct rmi_handles sro_handles[] = {
	SRO_HANDLE(PSMMU_ACTIVATE, smmu_continue_handler),
	SRO_HANDLE(PSMMU_DEACTIVATE, smmu_continue_handler),
	SRO_HANDLE(PSMMU_ST_L2_CREATE, smmu_continue_handler),
	SRO_HANDLE(PSMMU_ST_L2_DESTROY, smmu_continue_handler),
	SRO_HANDLE(RTT_DATA_MAP, data_map_continue_handler),
	SRO_HANDLE(RTT_DEV_MAP, dev_map_continue_handler),
	SRO_HANDLE(RTT_DATA_UNMAP, rtt_unmap_continue_handler),
	SRO_HANDLE(RTT_UNPROT_UNMAP, rtt_unmap_continue_handler),
	SRO_HANDLE(RTT_DEV_UNMAP, rtt_unmap_continue_handler),
	SRO_HANDLE(GRANULE_RANGE_DELEGATE,
		   granule_delegate_continue),
	SRO_HANDLE(GRANULE_RANGE_UNDELEGATE,
		   granule_undelegate_continue),
	SRO_HANDLE(GRANULE_TRACKING_SET, tracking_region_sro_handler),
	SRO_HANDLE(GPT_L1_CREATE, gpt_l1_continue),
	SRO_HANDLE(GPT_L1_DESTROY, gpt_l1_continue),
};
COMPILER_ASSERT(ARRAY_SIZE(sro_handles) <= SMC64_NUM_FIDS_IN_RANGE(RMI));

/*
 * ONLY FOR TESTING PURPOSES
 * Install a test callback for a given SRO command.
 *
 * This allows unit tests to exercise smc_op_mem_donate() and other SRO
 * entry points in isolation without going through the full REC_CREATE /
 * REC_DESTROY flows.
 *
 * Returns the previous callback so the caller can restore it.
 */
/* coverity[misra_c_2012_rule_8_4_violation:SUPPRESS] */
sro_handle_cb sro_install_test_handler(unsigned long command, sro_handle_cb cb)
{
	unsigned long idx = RMI_HANDLER_ID(command);

	assert(idx < ARRAY_SIZE(sro_handles));

	sro_handle_cb old = sro_handles[idx].cb;

	sro_handles[idx].cb = cb;
	return old;
}

static bool sro_find(unsigned long handle)
{
	if ((handle & SRO_OBJECT_HANDLE_FLAG_BIT) == 0UL) {
		return sro_ctx_find(handle);
	}
	return (EXTRACT(SRO_OBJECT_HANDLE_TYPE, handle) == SRO_OBJECT_HANDLE_TYPE_PSMMU) ?
		sro_smmu_resume(handle) : sro_aux_resume(handle);
}

static void sro_seal(void)
{
	if (sro_ctx_is_aux()) {
		(void)sro_aux_yield();
	} else if (sro_ctx_smmu_object() != NULL) {
		(void)sro_smmu_yield();
	} else {
		(void)sro_ctx_seal();
	}
}

static void sro_release(unsigned long result)
{
	if (sro_ctx_is_aux()) {
		sro_aux_release(result);
	} else if (sro_ctx_smmu_object() != NULL) {
		sro_smmu_release(result);
	} else {
		sro_ctx_release();
	}
}

/* Select the command adapter; the library updates the protocol afterwards. */
static void sro_command_dispatch(unsigned long fid, struct smc_result *res)
{
	struct sro_protocol *sro = my_sro_protocol();
	unsigned long handle_id;

	if (sro_ctx_is_aux()) {
		sro_aux_continue(fid, res);
	} else {
		handle_id = RMI_HANDLER_ID(sro->init_command);
		assert(handle_id < ARRAY_SIZE(sro_handles));
		assert(sro_handles[handle_id].cb != NULL);
		sro_handles[handle_id].cb(fid, res);
	}
}

void smc_op_mem_donate(unsigned long handle,
				unsigned long list_addr,
				unsigned long list_count,
				struct smc_result *res)
{
	if (!sro_find(handle)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	sro_mem_donate(list_addr, list_count, sro_command_dispatch, res);
	sro_seal();
}

void smc_op_mem_reclaim(unsigned long handle,
				unsigned long list_addr,
				unsigned long list_count,
				struct smc_result *res)
{
	if (!sro_find(handle)) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	sro_mem_reclaim(list_addr, list_count, sro_command_dispatch, res);
	sro_seal();
}

void smc_op_continue(unsigned long handle, unsigned long flags,
		struct smc_result *res)
{
	struct sro_protocol *sro;
	bool found;

	found = sro_find(handle);

	if (found == false) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	sro = my_sro_protocol();
	assert(sro != NULL);

	if (sro->expected_fid != SMC_RMI_OP_CONTINUE) {
		res->x[0] = RMI_ERROR_INPUT;
		sro_seal();
		return;
	}

	sro->flags = flags;
	sro_dispatch(SMC_RMI_OP_CONTINUE, sro_command_dispatch, res);

	if ((unpack_return_code(res->x[0]).status == RMI_INCOMPLETE) ||
	    (unpack_return_code(res->x[0]).status == RMI_BUSY)) {
		sro_seal();
	} else {
		sro_release(res->x[0]);
	}
}

void smc_op_cancel(unsigned long handle,
		struct smc_result *res)
{
	struct sro_protocol *sro;
	bool found;

	found = sro_find(handle);
	if (found == false) {
		res->x[0] = RMI_ERROR_INPUT;
		return;
	}

	sro = my_sro_protocol();
	assert(sro != NULL);

	if (!sro->can_cancel) {
		res->x[0] = RMI_ERROR_INPUT;
		sro_seal();
		return;
	}

	sro_dispatch(SMC_RMI_OP_CANCEL, sro_command_dispatch, res);

	if ((unpack_return_code(res->x[0]).status == RMI_INCOMPLETE) ||
	    (unpack_return_code(res->x[0]).status == RMI_BUSY)) {
		sro_seal();
	} else {
		sro_release(res->x[0]);
	}
}
