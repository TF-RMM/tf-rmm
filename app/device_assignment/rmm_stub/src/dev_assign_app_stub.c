/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

 #include <app.h>
 #include <assert.h>
 #include <dev_assign_app.h>
 #include <dev_assign_structs.h>
 #include <string.h>

/* Bound work per RMI call; a later abort can continue from another yield. */
#define DEV_ASSIGN_ABORT_MAX_RESUMES	16U

/* Add declaration to prevent static checker error */
void dev_assign_app_get_bss(uintptr_t *bss_pa, size_t *bss_size);

void dev_assign_app_get_bss(uintptr_t *bss_pa, size_t *bss_size)
{
	static char dev_assign_app_bss[GRANULE_SIZE * 3U] __aligned(GRANULE_SIZE);
	*bss_pa = (uintptr_t)dev_assign_app_bss;
	*bss_size = sizeof(dev_assign_app_bss);
}

int dev_assign_app_init(struct app_data_cfg *app_data, uintptr_t granule_pas[],
	size_t granule_pa_count, void *granule_va_start,
	struct dev_assign_params *params)
{
	int rc;
	struct dev_assign_params *shared;


	rc = app_new_instance(app_data,
				  RMM_DEV_ASSIGN_APP_ID,
				  false, /* reset_on_lfa */
				  granule_pas,
				  granule_pa_count,
				  granule_va_start, 0);
	if (rc != 0) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	app_map_shared_page(app_data);
	assert(app_data->el2_shared_page != NULL);
	shared = app_data->el2_shared_page;
	(void)memcpy(shared, params, sizeof(*shared));

	rc = (int)app_run(app_data, DEVICE_ASSIGN_APP_FUNC_ID_INIT,
			app_data->heap_size, 0, 0, 0);
	assert(app_data->exit_flag == APP_EXIT_SVC_EXIT_FLAG);
	app_unmap_shared_page(app_data);

	return rc;
}

int dev_assign_app_delete(struct app_data_cfg *app_data)
{
	app_delete_instance(app_data);
	return 0;
}

/*
 * Dispatch or resume a command with the app shared page already mapped.
 * At most one of tdisp_params and meas_params may be supplied. Copy operation
 * outputs back to RMM. Return an app result or
 * DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD when the command suspends.
 */
int dev_assign_dev_communicate(struct app_data_cfg *app_data,
			struct rmi_dev_comm_enter *comm_enter_args,
			struct rmi_dev_comm_exit *comm_exit_args,
			struct dev_tdisp_params *tdisp_params,
			struct dev_meas_params *meas_params,
			int dev_cmd)
{
	int rc;
	struct dev_comm_enter_shared *shared;
	struct dev_assign_op_params *shared_op_params;
	struct dev_comm_exit_shared *shared_ret;
	struct dev_assign_op_params *shared_ret_op_params;

	assert((dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_RESUME) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_CONNECT_INIT) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_STOP_CONNECTION) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_SECURE_SESSION) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_IDE_SETUP) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_IDE_DISCONNECT) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_GET_MEASUREMENTS) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_LOCK) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_REPORT) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_START) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_VDM_TDISP_STOP) ||
		(dev_cmd == DEVICE_ASSIGN_APP_FUNC_ID_IDE_REFRESH));

	assert(app_data->el2_shared_page != NULL);
	shared = app_data->el2_shared_page;
	shared_op_params = &shared->dev_assign_op_params;
	shared->rmi_dev_comm_enter = *comm_enter_args;

	assert((tdisp_params == NULL) || (meas_params == NULL));

	if (tdisp_params != NULL) {
		struct dev_assign_tdisp_params *shared_tdisp_params =
			&shared_op_params->tdisp_params;

		shared_op_params->param_type = DEV_ASSIGN_OP_PARAMS_TDISP;
		shared_tdisp_params->tdi_id = tdisp_params->tdi_id;
		/* TODO: Is the nonce size always fixed? */
		if (tdisp_params->start_interface_nonce != NULL) {
			(void)memcpy(shared_tdisp_params->start_interface_nonce_buffer,
				     tdisp_params->start_interface_nonce,
				     RDEV_START_INTERFACE_NONCE_SIZE);
			shared_tdisp_params->nonce_ptr_is_valid = true;
		} else {
			shared_tdisp_params->nonce_ptr_is_valid = false;
		}
	} else if (meas_params != NULL) {
		shared_op_params->param_type = DEV_ASSIGN_OP_PARAMS_MEAS;
		/* Copy over measurement parameters */
		shared_op_params->meas_params = *meas_params;
	} else {
		shared_op_params->param_type = DEV_ASSIGN_OP_PARAMS_NONE;
	}

	if (dev_cmd != DEVICE_ASSIGN_APP_FUNC_ID_RESUME) {
		rc = (int)app_run(app_data, (unsigned long)dev_cmd,
				0, 0, 0, 0);
	} else {
		rc = (int)app_resume(app_data);
	}

	if (app_data->exit_flag == APP_EXIT_SVC_YIELD_FLAG) {
		rc = DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD;
	}

	assert(app_data->el2_shared_page != NULL);
	shared_ret = app_data->el2_shared_page;
	shared_ret_op_params = &shared_ret->dev_assign_op_params;

	*comm_exit_args = shared_ret->rmi_dev_comm_exit;


	if (tdisp_params != NULL) {
		assert(shared_ret_op_params->param_type == DEV_ASSIGN_OP_PARAMS_TDISP);
		struct dev_assign_tdisp_params *shared_ret_tdisp_params =
			&shared_ret_op_params->tdisp_params;

		if ((tdisp_params->start_interface_nonce != NULL) &&
		    (shared_ret_tdisp_params->nonce_is_output)) {
			/* TODO: Is the nonce size always fixed? */
			(void)memcpy(tdisp_params->start_interface_nonce,
				     shared_ret_tdisp_params->start_interface_nonce_buffer,
				     RDEV_START_INTERFACE_NONCE_SIZE);
		}
	}
	/*
	 * In case of get_measurement operation (DEV_ASSIGN_OP_PARAMS_MEAS)
	 * there's nothing to do on the exit path.
	 */

	return rc;
}

/*
 * Resume with an error until the DA app exits or the retry limit is reached.
 * The caller owns the app instance and maps any AUX backing; this function
 * maps the shared page. Return SUCCESS if no unwind is needed or the app exits
 * with success or any negative error status, otherwise DEVICE_ERROR so a later
 * abort can continue unwinding.
 */
int dev_assign_abort_app_operation(struct app_data_cfg *app_data)
{
	unsigned long rc = (unsigned long)DEV_ASSIGN_STATUS_DEVICE_ERROR;
	struct rmi_dev_comm_enter *shared;
	unsigned int attempts;

	/*
	 * If the app isn't in yielded state, then there's nothing to do here.
	 */
	if (app_data->exit_flag != APP_EXIT_SVC_YIELD_FLAG) {
		return DEV_ASSIGN_STATUS_SUCCESS;
	}

	/* An app command may start another SPDM exchange after the first fails. */
	app_map_shared_page(app_data);
	assert(app_data->el2_shared_page != NULL);
	shared = app_data->el2_shared_page;
	for (attempts = 0U;
	     (attempts < DEV_ASSIGN_ABORT_MAX_RESUMES) &&
	     (app_data->exit_flag == APP_EXIT_SVC_YIELD_FLAG);
	     attempts++) {
		/* Replace the exit header with an error entry before every resume. */
		(void)memset(shared, 0, sizeof(*shared));
		shared->status = (unsigned char)RMI_DEV_COMM_ENTER_STATUS_ERROR;
		rc = app_resume(app_data);
	}
	app_unmap_shared_page(app_data);

	if ((app_data->exit_flag == APP_EXIT_SVC_YIELD_FLAG) ||
	    ((long)rc > 0)) {
		return DEV_ASSIGN_STATUS_DEVICE_ERROR;
	}

	return DEV_ASSIGN_STATUS_SUCCESS;
}

/*
 * Install the key using the algorithm negotiated by the app. Copy the digest
 * to pubkey_digest on success. Return the app status or a device error if the
 * shared page contains an invalid digest length.
 */
int dev_assign_set_public_key(struct app_data_cfg *app_data,
			      struct public_key_params *pubkey_params,
			      struct dev_obj_digest *pubkey_digest)
{
	struct dev_set_pubkey_exit_shared *shared_ret;
	int rc;

	app_map_shared_page(app_data);
	assert(app_data->el2_shared_page != NULL);
	(void)memcpy(app_data->el2_shared_page, (void *)pubkey_params,
		     sizeof(*pubkey_params));
	rc = (int)app_run(app_data, DEVICE_ASSIGN_APP_FUNC_SET_PUBLIC_KEY,
				0, 0, 0, 0);
	if (rc == DEV_ASSIGN_STATUS_SUCCESS) {
		shared_ret = app_data->el2_shared_page;
		if ((shared_ret->pubkey_digest.len == 0U) ||
		    (shared_ret->pubkey_digest.len >
		     sizeof(shared_ret->pubkey_digest.value))) {
			rc = DEV_ASSIGN_STATUS_DEVICE_ERROR;
		} else {
			(void)memcpy(pubkey_digest->value,
				     shared_ret->pubkey_digest.value,
				     sizeof(pubkey_digest->value));
			pubkey_digest->len = shared_ret->pubkey_digest.len;
		}
	}
	app_unmap_shared_page(app_data);
	return rc;
}
