/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef HOST_RMI_WRAPPERS_H
#define HOST_RMI_WRAPPERS_H

#include <smc-rmi.h>
#include <stdbool.h>

void host_rmi_version(unsigned long rmi_version, struct smc_result *res);
void host_rmm_activate(struct smc_result *res);
void host_rmm_deactivate(struct smc_result *res);
void host_rmi_granule_range_delegate(void *granule_start, void *granule_end,
				     struct smc_result *res);
void host_rmi_granule_range_undelegate(void *granule_start, void *granule_end,
				       struct smc_result *res);
/* Return the end of the completed prefix, including across OP_CONTINUE calls. */
uintptr_t host_granule_range_transition(uintptr_t base, uintptr_t end, bool delegate);
int host_sro_release_reclaimed(const uintptr_t *addr_list, unsigned long list_count);
void host_rmi_rtt_data_map_init(void *rd, void *data, uintptr_t ipa, void *src,
		uint64_t flags, struct smc_result *res);

void host_rmi_realm_activate(void *rd, struct smc_result *res);
void host_rmi_realm_create(void *rd, void *params_ptr, void *handle,
			   void *donate_req, struct smc_result *res);
void host_rmi_realm_terminate(void *rd, struct smc_result *res);
void host_rmi_realm_destroy(void *rd, void *destroy_handle,
			    struct smc_result *res);
void host_rmi_rec_create(void *rd, void *rec, void *params_ptr,
			 void *handle, void *donate_req,
			 struct smc_result *res);
void host_rmi_rec_destroy(void *rec, void *destroy_handle, struct smc_result *res);
void host_rmi_rec_enter(void *rec, void *run_ptr, struct smc_result *res);
void host_rmi_rtt_create(void *rd, void *rtt, void *ipa,
		unsigned int level, struct smc_result *res);
void host_rmi_rtt_destroy(void *rd, void *ipa, unsigned int level, struct smc_result *res);
void host_rmi_rtt_read_entry(void *rd, uintptr_t ipa, uintptr_t level, struct smc_result *res);
void host_rmi_rtt_dev_validate(void);
void host_rmi_psci_complete(void *calling_rec, uintptr_t status,
		struct smc_result *res);
void host_rmi_features(unsigned long index, struct smc_result *res);
void host_rmi_rtt_fold(void *rd, uintptr_t ipa, uintptr_t level, struct smc_result *res);
void host_rmi_rtt_init_ripas(void *rd, uintptr_t base, uintptr_t top, struct smc_result *res);
void host_rmi_rtt_set_ripas(void *rd, void *rec, uintptr_t base, uintptr_t top,
		struct smc_result *res);
void host_rmi_pdev_create(void *pdev, void *pdev_params_ptr,
			  struct smc_result *res);
void host_rmi_pdev_communicate(void *pdev, void *io_data_ptr,
			       struct smc_result *res);
void host_rmi_pdev_get_state(void *pdev, struct smc_result *res);
void host_rmi_pdev_abort(void *pdev, struct smc_result *res);
void host_rmi_pdev_stop(void *pdev, struct smc_result *res);
void host_rmi_pdev_destroy(void *pdev, struct smc_result *res);
void host_rmi_pdev_set_pubkey(void *pdev, void *pubkey_params_ptr,
			      struct smc_result *res);
void host_rmi_rtt_aux_destroy(void *rd, void *ipa, unsigned int level,
			      unsigned int index, struct smc_result *res);

void host_rmi_rtt_aux_create(void *rd, void *rtt, void *ipa, unsigned int level,
			     unsigned int index, struct smc_result *res);

void host_rmi_rtt_data_map(void *rd, uintptr_t base, uintptr_t top,
			   unsigned long flags, uintptr_t oaddr, struct smc_result *res);
void host_rmi_rtt_data_unmap(void *rd, uintptr_t base, uintptr_t top,
			     unsigned long flags, uintptr_t oaddr, struct smc_result *res);

void host_rmi_rtt_unprot_map(void *rd, uintptr_t base, uintptr_t top,
			     unsigned long flags, uintptr_t oaddr, struct smc_result *res);
void host_rmi_rtt_unprot_unmap(void *rd, unsigned long base, unsigned long top,
			       unsigned long flags, unsigned long oaddr, struct smc_result *res);

void host_rmi_pdev_stream_connect(void *stream_params_ptr, void *stream_handle,
				  struct smc_result *res);
void host_rmi_pdev_stream_disconnect(void *pdev1, void *pdev2,
				     unsigned long stream_handle,
				     struct smc_result *res);
void host_rmi_pdev_stream_complete(void *pdev1, void *pdev2,
				   unsigned long stream_handle,
				   struct smc_result *res);
void host_rmi_pdev_stream_key_refresh(void *pdev1, void *pdev2,
				      unsigned long stream_handle,
				      struct smc_result *res);
void host_rmi_pdev_stream_info(void *pdev1, void *pdev2,
			       unsigned long stream_handle,
			       struct smc_result *res);
void host_rmi_vdev_create(void *rd, void *pdev_ptr, void *vdev_ptr,
			  void *vdev_params_ptr, struct smc_result *res);
void host_rmi_vdev_communicate(void *rd, void *pdev_ptr, void *vdev_ptr, void *data_ptr,
			       struct smc_result *res);
void host_rmi_vdev_get_state(void *vdev, struct smc_result *res);
void host_rmi_vdev_lock(void *rd, void *pdev, void *vdev,
			struct smc_result *res);
void host_rmi_vdev_start(void *rd, void *pdev, void *vdev,
			 struct smc_result *res);
void host_rmi_vdev_get_measurements(void *rd, void *pdev, void *vdev,
				    void *vdev_measure_params_ptr,
				    struct smc_result *res);
void host_rmi_vdev_get_interface_report(void *rd, void *pdev, void *vdev,
					struct smc_result *res);
void host_rmi_vdev_abort(void *rd, void *pdev, void *vdev,
			 struct smc_result *res);
void host_rmi_vdev_unlock(void *rd, void *pdev, void *vdev,
			  struct smc_result *res);
void host_rmi_vdev_destroy(void *rd, void *pdev, void *vdev,
			   struct smc_result *res);
void host_rmi_granule_tracking_get(unsigned long base,
			unsigned long top,
			struct smc_result *res);
void host_rmi_granule_tracking_set(unsigned long addr,
				   unsigned long category,
				   unsigned long state,
				   struct smc_result *res);
void host_rmi_rmm_config_get(unsigned long config_ptr, struct smc_result *res);
void host_rmi_rmm_config_set(unsigned long config_ptr, struct smc_result *res);
void host_rmi_op_mem_donate(unsigned long handle, void *list_addr,
			    unsigned long list_count,
			    void *donation_req, void *cosumend_entries,
			    struct smc_result *res);
void host_rmi_op_mem_reclaim(unsigned long handle, void *list_addr,
			     unsigned long list_count, void *consumed_entries,
			     struct smc_result *res);
void host_rmi_op_continue(void *handle, unsigned long flags,
			  void *donate_req, struct smc_result *res);
void host_rmi_op_cancel(unsigned long handle, struct smc_result *res);
void host_rmi_psmmu_activate(unsigned long psmmu_ptr, void *params_ptr,
			     void *handle, void *donate_req,
			     struct smc_result *res);
void host_rmi_psmmu_deactivate(unsigned long psmmu_ptr, struct smc_result *res);
void host_rmi_psmmu_info(unsigned long psmmu_ptr, void *info_ptr,
			 struct smc_result *res);
unsigned long host_psmmu_prepare_params(unsigned long psmmu_ptr, uintptr_t page);
void host_rmi_psmmu_st_l2_create(unsigned long psmmu_ptr, unsigned long sid,
				 void *handle, void *donate_req,
				 struct smc_result *res);

#endif /* HOST_RMI_WRAPPERS_H */
