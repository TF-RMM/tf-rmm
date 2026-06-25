/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <assert.h>
#include <host_rmi_wrappers.h>
#include <status.h>
#include <stddef.h>
#include <string.h>
#include <xlat_defs.h>

#define HOST_PSMMU_MSI_GERROR_ADDR	0x80000000UL
#define HOST_PSMMU_MSI_EVENTQ_ADDR	0x80001000UL
#define HOST_PSMMU_MSI_PRIQ_ADDR	0x80002000UL
#define HOST_PSMMU_MSI_GERROR_DATA	0x10UL
#define HOST_PSMMU_MSI_EVENTQ_DATA	0x11UL
#define HOST_PSMMU_MSI_PRIQ_DATA	0x12UL

/* Declaring SMC handler */
void handle_ns_smc(unsigned int function_id,
		   unsigned long arg0,
		   unsigned long arg1,
		   unsigned long arg2,
		   unsigned long arg3,
		   unsigned long arg4,
		   unsigned long arg5,
		   unsigned long arg6,
		   struct smc_result *res);

void host_rmi_version(unsigned long rmi_version, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VERSION,
		      rmi_version,
		      0, 0, 0, 0, 0,
		      0, res);
}

void host_rmm_activate(struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RMM_ACTIVATE,
		      0, 0, 0, 0, 0, 0, 0,
		      res);
}

/* Invoke RMM deactivation without arguments; @res receives the RMI result. */
void host_rmm_deactivate(struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RMM_DEACTIVATE,
		      0, 0, 0, 0, 0, 0, 0, res);
}

void host_rmi_granule_range_delegate(void *granule_start, void *granule_end,
				     struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_GRANULE_RANGE_DELEGATE,
		      (uintptr_t)granule_start,
		      (uintptr_t)granule_end,
		      0, 0, 0, 0, 0,
		      res);
}

void host_rmi_granule_range_undelegate(void *granule_start, void *granule_end,
				       struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_GRANULE_RANGE_UNDELEGATE,
		      (uintptr_t)granule_start,
		      (uintptr_t)granule_end,
		      0, 0, 0, 0, 0,
		      res);
}

/* Finish each range operation before interpreting x1 as the progress address. */
uintptr_t host_granule_range_transition(uintptr_t base, uintptr_t end, bool delegate)
{
	struct smc_result res;

	while (base < end) {
		if (delegate) {
			host_rmi_granule_range_delegate((void *)base, (void *)end, &res);
		} else {
			host_rmi_granule_range_undelegate((void *)base, (void *)end, &res);
		}

		unsigned long handle = res.x[1];

		while (unpack_return_code(res.x[0]).status == RMI_INCOMPLETE) {
			unsigned long wrapper_handle = handle;
			unsigned long donate_req;

			assert(EXTRACT(RMI_OP_MEM_REQ, res.x[0]) == RMI_OP_MEM_REQ_NONE);
			host_rmi_op_continue(&wrapper_handle, 0UL, &donate_req, &res);
		}
		if (res.x[0] != RMI_SUCCESS) {
			break;
		}
		assert((res.x[1] > base) && (res.x[1] <= end));
		base = res.x[1];
	}
	return base;
}

/*
 * Convert each delegated range in the reclaimed descriptor list back to NS
 * memory. Undelegated entries need no transition. Return zero on success or
 * -1 for an invalid donor state or a failed undelegation.
 */
int host_sro_release_reclaimed(const uintptr_t *addr_list,
				      unsigned long list_count)
{
	assert(addr_list != NULL);
	for (unsigned long i = 0UL; i < list_count; i++) {
		unsigned long desc = addr_list[i];
		unsigned long state = EXTRACT(RMI_ADDR_RDESC_4K_ST, desc);

		if (state == RMI_OP_MEM_DELEGATED) {
			unsigned long level = XLAT_TABLE_LEVEL_MAX -
				EXTRACT(RMI_ADDR_RDESC_4K_SZ, desc);
			unsigned long size = XLAT_BLOCK_SIZE(level) *
				EXTRACT(RMI_ADDR_RDESC_4K_CNT, desc);
			uintptr_t base = EXTRACT(RMI_ADDR_RDESC_4K_ADDR, desc) <<
					 GRANULE_SHIFT;

			if (host_granule_range_transition(base, base + size, false) != base + size) {
				return -1;
			}
		} else if (state != RMI_OP_MEM_UNDELEGATED) {
			return -1;
		}
	}

	return 0;
}

void host_rmi_rtt_data_map_init(void *rd, void *data, uintptr_t ipa, void *src,
			  uint64_t flags, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_DATA_MAP_INIT,
		      (uintptr_t)rd,
		      (uintptr_t)data, ipa,
		      (uintptr_t)src, flags, 0,
		      0, res);
}

void host_rmi_realm_activate(void *rd, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_REALM_ACTIVATE,
		      (uintptr_t)rd,
		      0, 0, 0, 0, 0,
		      0, res);
}

void host_rmi_realm_create(void *rd, void *params_ptr, void *handle,
			   void *donate_req, struct smc_result *res)
{
	unsigned long *handle_ptr = (unsigned long *)handle;
	unsigned long *req_ptr = (unsigned long *)donate_req;

	handle_ns_smc(SMC_RMI_REALM_CREATE,
		      (uintptr_t)rd,
		      (uintptr_t)params_ptr,
		      0, 0, 0, 0,
		      0, res);

	*handle_ptr = res->x[1];
	*req_ptr = res->x[2];
}

void host_rmi_realm_terminate(void *rd, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_REALM_TERMINATE,
		      (uintptr_t)rd,
		      0, 0, 0, 0, 0,
		      0, res);
}

void host_rmi_realm_destroy(void *rd, void *destroy_handle, struct smc_result *res)
{
	unsigned long *handle_ptr = (unsigned long *)destroy_handle;

	handle_ns_smc(SMC_RMI_REALM_DESTROY,
		      (uintptr_t)rd,
		      0, 0, 0, 0, 0,
		      0, res);

	*handle_ptr = res->x[1];
}

void host_rmi_rec_create(void *rd, void *rec, void *params_ptr,
			 void *handle, void *donate_req,
			 struct smc_result *res)
{
	unsigned long *handle_ptr = (unsigned long *)handle;
	unsigned long *req_ptr = (unsigned long *)donate_req;

	handle_ns_smc(SMC_RMI_REC_CREATE,
		      (uintptr_t)rd,
		      (uintptr_t)rec,
		      (uintptr_t)params_ptr,
		      0, 0, 0, 0,
		      res);

	*handle_ptr = res->x[1];
	*req_ptr = res->x[2];
}

void host_rmi_rec_destroy(void *rec, void *handle, struct smc_result *res)
{
	unsigned long *handle_ptr = (unsigned long *)handle;

	handle_ns_smc(SMC_RMI_REC_DESTROY,
		      (uintptr_t)rec,
		      0, 0, 0, 0, 0, 0,
		      res);

	*handle_ptr = res->x[1];
}

void host_rmi_rec_enter(void *rec, void *run_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_REC_ENTER,
		      (uintptr_t)rec,
		      (uintptr_t)run_ptr,
		      0, 0, 0, 0,
		      0, res);
}

void host_rmi_rtt_create(void *rd, void *rtt, void *ipa, unsigned int level,
			 struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_CREATE,
		      (uintptr_t)rd,
		      (uintptr_t)rtt,
		      (uintptr_t)ipa,
		      level,
		      0, 0,
		      0, res);
}

void host_rmi_rtt_destroy(void *rd, void *ipa, unsigned int level, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_DESTROY,
		      (uintptr_t)rd,
		      (uintptr_t)ipa,
		      level,
		      0, 0, 0,
		      0, res);
}

void host_rmi_rtt_aux_create(void *rd, void *rtt, void *ipa, unsigned int level,
			     unsigned int index, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_CREATE,
		(uintptr_t)rd,
		(uintptr_t)rtt,
		(uintptr_t)ipa,
		level,
		index,
		0,
		0, res);
}

void host_rmi_rtt_aux_destroy(void *rd, void *ipa, unsigned int level,
			      unsigned int index, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_DESTROY,
		(uintptr_t)rd,
		(uintptr_t)ipa,
		level,
		index,
		0, 0,
		0, res);
}

void host_rmi_rtt_read_entry(void *rd, uintptr_t ipa, uintptr_t level, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_READ_ENTRY,
		      (uintptr_t)rd,
		      ipa,
		      level,
		      0, 0, 0,
		      0, res);
}

void host_rmi_rtt_unprot_unmap(void *rd,
			unsigned long base,
			unsigned long top,
			unsigned long flags,
			unsigned long oaddr,
			struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_UNPROT_UNMAP,
		      (uintptr_t)rd,
		      base,
		      top,
		      flags,
		      oaddr,
		      0, 0, res);
}

void host_rmi_rtt_data_unmap(void *rd, uintptr_t base, uintptr_t top,
			     unsigned long flags, uintptr_t oaddr,
			     struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_DATA_UNMAP,
		      (uintptr_t)rd,
		      base,
		      top,
		      flags,
		      oaddr,
		      0,
		      0,
		      res);
}

void host_rmi_rtt_data_map(void *rd, uintptr_t base, uintptr_t top,
			   unsigned long flags, uintptr_t oaddr,
			   struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_DATA_MAP,
		      (uintptr_t)rd,
		      base,
		      top,
		      flags,
		      oaddr,
		      0,
		      0,
		      res);
}

void host_rmi_rtt_unprot_map(void *rd, uintptr_t base, uintptr_t top,
		     unsigned long flags, uintptr_t oaddr,
		     struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_UNPROT_MAP,
		      (uintptr_t)rd,
		      base,
		      top,
		      flags,
		      oaddr,
		      0,
		      0,
		      res);
}

void host_rmi_psci_complete(void *calling_rec, uintptr_t status,
		struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PSCI_COMPLETE,
		      (uintptr_t)calling_rec,
		      status,
		      0, 0, 0, 0,
		      0, res);
}

void host_rmi_features(unsigned long index, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_FEATURES,
		      index,
		      0, 0, 0, 0, 0,
		      0, res);
}

void host_rmi_rtt_fold(void *rd, uintptr_t ipa, uintptr_t level,
		       struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_FOLD,
		      (uintptr_t)rd,
		      ipa,
		      level,
		      0, 0, 0,
		      0, res);
}

void host_rmi_rtt_init_ripas(void *rd, uintptr_t base, uintptr_t top,
			     struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_INIT_RIPAS,
		      (uintptr_t)rd,
		      base, top,
		      0, 0, 0,
		      0, res);
}

void host_rmi_rtt_set_ripas(void *rd, void *rec, uintptr_t base, uintptr_t top,
			    struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RTT_SET_RIPAS,
		      (uintptr_t)rd,
		      (uintptr_t)rec,
		      base, top,
		      0, 0,
		      0, res);
}

void host_rmi_pdev_create(void *pdev, void *pdev_params_ptr,
			  struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_CREATE, (uintptr_t)pdev,
		      (uintptr_t)pdev_params_ptr, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_communicate(void *pdev, void *io_data_ptr,
			       struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_COMMUNICATE, (uintptr_t)pdev,
		      (uintptr_t)io_data_ptr, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_get_state(void *pdev, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_GET_STATE, (uintptr_t)pdev,
		      0, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_set_pubkey(void *pdev, void *pubkey_params_ptr,
			      struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_SET_PUBKEY, (uintptr_t)pdev,
		      (uintptr_t)pubkey_params_ptr, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_abort(void *pdev, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_ABORT, (uintptr_t)pdev, 0, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_stop(void *pdev, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_STOP, (uintptr_t)pdev, 0, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_destroy(void *pdev, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_DESTROY, (uintptr_t)pdev, 0, 0, 0, 0, 0, 0, res);
}

void host_rmi_pdev_stream_connect(void *stream_params_ptr, void *stream_handle,
				  struct smc_result *res)
{
	unsigned long *handle_ptr = (unsigned long *)stream_handle;

	handle_ns_smc(SMC_RMI_PDEV_STREAM_CONNECT, (uintptr_t)stream_params_ptr,
		      0, 0, 0, 0, 0, 0, res);

	*handle_ptr = res->x[1];
}

void host_rmi_pdev_stream_disconnect(void *pdev1, void *pdev2,
				     unsigned long stream_handle,
				     struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_STREAM_DISCONNECT,
		      (uintptr_t)pdev1,
		      (uintptr_t)pdev2,
		      stream_handle, 0, 0, 0, 0, res);
}

void host_rmi_pdev_stream_complete(void *pdev1, void *pdev2,
				   unsigned long stream_handle,
				   struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_STREAM_COMPLETE,
		      (uintptr_t)pdev1,
		      (uintptr_t)pdev2,
		      stream_handle, 0, 0, 0, 0, res);
}

void host_rmi_pdev_stream_key_refresh(void *pdev1, void *pdev2,
				      unsigned long stream_handle,
				      struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_STREAM_KEY_REFRESH,
		      (uintptr_t)pdev1,
		      (uintptr_t)pdev2,
		      stream_handle, 0, 0, 0, 0, res);
}

void host_rmi_pdev_stream_info(void *pdev1, void *pdev2,
			       unsigned long stream_handle,
			       struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PDEV_STREAM_INFO,
		      (uintptr_t)pdev1,
		      (uintptr_t)pdev2,
		      stream_handle, 0, 0, 0, 0, res);
}

void host_rmi_vdev_create(void *rd, void *pdev_ptr, void *vdev_ptr,
			  void *vdev_params_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_CREATE, (uintptr_t)rd, (uintptr_t)pdev_ptr,
		      (uintptr_t)vdev_ptr, (uintptr_t)vdev_params_ptr, 0, 0,
		      0, res);
}

void host_rmi_vdev_communicate(void *rd, void *pdev_ptr, void *vdev_ptr,
			       void *data_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_COMMUNICATE, (uintptr_t) rd, (uintptr_t)pdev_ptr,
		      (uintptr_t)vdev_ptr, (uintptr_t)data_ptr, 0, 0, 0, res);
}

void host_rmi_vdev_get_state(void *vdev, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_GET_STATE, (uintptr_t)vdev,
		      0, 0, 0, 0, 0, 0, res);
}

/* Dispatch VDEV_LOCK with its parent addresses and return the RMI result. */
void host_rmi_vdev_lock(void *rd, void *pdev, void *vdev,
			struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_LOCK, (uintptr_t)rd,
		      (uintptr_t)pdev, (uintptr_t)vdev, 0, 0, 0, 0, res);
}

void host_rmi_vdev_start(void *rd, void *pdev, void *vdev,
			 struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_START, (uintptr_t)rd,
		      (uintptr_t)pdev, (uintptr_t)vdev, 0, 0, 0, 0, res);
}

void host_rmi_vdev_get_measurements(void *rd, void *pdev, void *vdev,
				    void *vdev_measure_params_ptr,
				    struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_GET_MEASUREMENTS, (uintptr_t)rd,
		      (uintptr_t)pdev, (uintptr_t)vdev,
		      (uintptr_t)vdev_measure_params_ptr, 0, 0, 0, res);
}

void host_rmi_vdev_get_interface_report(void *rd, void *pdev, void *vdev,
					struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_GET_INTERFACE_REPORT, (uintptr_t)rd,
		      (uintptr_t)pdev, (uintptr_t)vdev, 0, 0, 0, 0, res);
}

/* Dispatch VDEV_ABORT with all three addresses required by the RMI ABI. */
void host_rmi_vdev_abort(void *rd, void *pdev, void *vdev,
			 struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_ABORT, (uintptr_t)rd,
		      (uintptr_t)pdev, (uintptr_t)vdev, 0, 0, 0, 0, res);
}

void host_rmi_vdev_unlock(void *rd, void *pdev, void *vdev,
			  struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_UNLOCK, (uintptr_t)rd,
		(uintptr_t)pdev, (uintptr_t)vdev, 0, 0, 0, 0, res);
}

void host_rmi_vdev_destroy(void *rd, void *pdev, void *vdev,
			   struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_VDEV_DESTROY, (uintptr_t)rd, (uintptr_t)pdev,
		      (uintptr_t)vdev, 0, 0, 0, 0, res);
}

void host_rmi_granule_tracking_get(unsigned long base,
				unsigned long top,
				struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_GRANULE_TRACKING_GET,
		      base, top,
		      0, 0, 0, 0, 0,
		      res);
}

void host_rmi_granule_tracking_set(unsigned long addr,
				   unsigned long category,
				   unsigned long state,
				   struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_GRANULE_TRACKING_SET,
		      addr, category, state,
		      0, 0, 0, 0,
		      res);
}

void host_rmi_rmm_config_get(unsigned long config_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RMM_CONFIG_GET,
		      config_ptr,
		      0, 0, 0, 0, 0, 0,
		      res);
}

void host_rmi_rmm_config_set(unsigned long config_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_RMM_CONFIG_SET,
		      config_ptr,
		      0, 0, 0, 0, 0, 0,
		      res);
}

void host_rmi_op_mem_donate(unsigned long handle, void *list_addr,
			    unsigned long list_count,
			    void *donation_req, void *consumed_entries,
			    struct smc_result *res)
{
	unsigned long *req = (unsigned long *)donation_req;
	unsigned long *consumed = (unsigned long *)consumed_entries;

	handle_ns_smc(SMC_RMI_OP_MEM_DONATE,
		      handle,
		      (uintptr_t)list_addr,
		      list_count,
		      0, 0, 0, 0,
		      res);

	*consumed = res->x[1];
	*req = res->x[2];
}

void host_rmi_op_mem_reclaim(unsigned long handle, void *list_addr,
			     unsigned long list_count,
			     void *consumed_entries,
			     struct smc_result *res)
{
	unsigned long *entries = (unsigned long *)consumed_entries;

	handle_ns_smc(SMC_RMI_OP_MEM_RECLAIM,
		      handle,
		      (uintptr_t)list_addr,
		      list_count,
		      0, 0, 0, 0,
		      res);

	*entries = res->x[1];
}

void host_rmi_op_continue(void *handle, unsigned long flags,
			  void *donate_req, struct smc_result *res)
{
	unsigned long *req = (unsigned long *)donate_req;
	unsigned long *hdlr = (unsigned long *)handle;

	handle_ns_smc(SMC_RMI_OP_CONTINUE,
		      *hdlr,
		      flags,
		      0, 0, 0, 0, 0,
		      res);

	*hdlr = res->x[1];
	*req = res->x[2];
}

void host_rmi_op_cancel(unsigned long handle, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_OP_CANCEL,
		      handle,
		      0, 0, 0, 0, 0, 0,
		      res);
}

void host_rmi_psmmu_activate(unsigned long psmmu_ptr, void *params_ptr,
			     void *handle, void *donate_req,
			     struct smc_result *res)
{
	unsigned long *hdl = (unsigned long *)handle;
	unsigned long *req = (unsigned long *)donate_req;

	handle_ns_smc(SMC_RMI_PSMMU_ACTIVATE,
		      psmmu_ptr,
		      (uintptr_t)params_ptr,
		      0, 0, 0, 0, 0,
		      res);

	*hdl = res->x[1];
	*req = res->x[2];
}

/* Invoke PSMMU deactivation; @res receives the status and reclaim SRO handle. */
void host_rmi_psmmu_deactivate(unsigned long psmmu_ptr, struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PSMMU_DEACTIVATE,
		      psmmu_ptr,
		      0, 0, 0, 0, 0, 0, res);
}

void host_rmi_psmmu_info(unsigned long psmmu_ptr, void *info_ptr,
			 struct smc_result *res)
{
	handle_ns_smc(SMC_RMI_PSMMU_INFO,
		      psmmu_ptr,
		      (uintptr_t)info_ptr,
		      0, 0, 0, 0, 0,
		      res);
}

/*
 * Fill an aligned NS granule with activation parameters for the given PSMMU.
 * Reuse the PSMMU_INFO output page after reading its interrupt configuration.
 * Return the RMI_PSMMU_INFO status.
 */
unsigned long host_psmmu_prepare_params(unsigned long psmmu_ptr, uintptr_t page)
{
	const struct rmi_psmmu_info *info = (const struct rmi_psmmu_info *)page;
	struct psmmu_params *params = (struct psmmu_params *)page;
	struct smc_result result;
	unsigned long flags, irq_cfg;

	host_rmi_psmmu_info(psmmu_ptr, (void *)page, &result);
	if (result.x[0] != RMI_SUCCESS) {
		return result.x[0];
	}

	flags = info->flags;
	irq_cfg = EXTRACT(RMI_PSMMU_INFO_FLAGS_IRQ_CFG, flags);
	(void)memset(params, 0, GRANULE_SIZE);
	params->flags = INPLACE(RMI_PSMMU_FLAGS_IRQ_CFG, irq_cfg);
	if ((flags & RMI_PSMMU_INFO_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT) != 0UL) {
		params->flags |= RMI_PSMMU_FLAGS_CMDQ_SYNC_IRQ_WIRED_BIT;
	}
	if (irq_cfg == RMI_IRQ_MSI) {
		params->gerr_addr = HOST_PSMMU_MSI_GERROR_ADDR;
		params->gerr_data = HOST_PSMMU_MSI_GERROR_DATA;
		params->eventq_addr = HOST_PSMMU_MSI_EVENTQ_ADDR;
		params->eventq_data = HOST_PSMMU_MSI_EVENTQ_DATA;
		params->priq_addr = HOST_PSMMU_MSI_PRIQ_ADDR;
		params->priq_data = HOST_PSMMU_MSI_PRIQ_DATA;
	}
	return RMI_SUCCESS;
}

void host_rmi_psmmu_st_l2_create(unsigned long psmmu_ptr, unsigned long sid,
				 void *handle, void *donate_req,
				 struct smc_result *res)
{
	unsigned long *hdl = (unsigned long *)handle;
	unsigned long *req = (unsigned long *)donate_req;

	handle_ns_smc(SMC_RMI_PSMMU_ST_L2_CREATE,
		      psmmu_ptr,
		      sid,
		      0, 0, 0, 0, 0,
		      res);

	*hdl = res->x[1];
	*req = res->x[2];
}
