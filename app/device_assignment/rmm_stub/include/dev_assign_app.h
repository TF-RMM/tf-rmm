/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_APP_H
#define DEV_ASSIGN_APP_H

#include <dev_assign_structs.h>


/*
 * Initialize an instance of device_assignment app.
 *
 * Arguments:
 * app_data - Pointer to app_data_cfg. This is uninitialized and opaque to caller
 * granule_pas - Array of contiguous granule addresses to be used for the app.
 * granule_pa_count - Num of elements in `granule_pas` array.
 * granule_va_start - Start VA address of the `granule_pas` array.
 * params - Pointer to the dev_assign_params populated by the caller.
 *
 * Returns DEV_ASSIGN_STATUS_SUCCESS on success, DEV_ASSIGN_STATUS_DEVICE_ERROR
 * on error.
 */
int dev_assign_app_init(struct app_data_cfg *app_data, uintptr_t granule_pas[],
	size_t granule_pa_count, void *granule_va_start,
	struct dev_assign_params *params);

/*
 * Delete the thread associated with a device assignment app
 * ONLY A WRAPPER - Ensure correct app_data is specified
 */
int dev_assign_app_delete(struct app_data_cfg *app_data);

/*
 * Communicate with device and continue the device command as part of
 * device assignment sequence.
 * Arguments:
 * app_data - Pointer to app_data_cfg. This is opaque to caller
 * comm_enter_args - Entry arguments to app
 * comm_exit_args - Exit arguments from app
 * tdisp_params - TDISP params to be passed to the app function in the shared
 *                buffer
 * meas_params - Measurement params to be passed to the app function in the
 *               shared buffer
 * dev_cmd - Valid device communicate cmds.
 *
 * Note that when this function indicates that the app is yielded
 * then the only valid dev_cmd is DEVICE_ASSIGN_APP_FUNC_ID_RESUME.
 *
 * Returns DEV_ASSIGN_STATUS_SUCCESS if cmd is successful.
 *         DEV_ASSIGN_STATUS_DEVICE_ERROR if cmd is unsuccessful
 *         DEV_ASSIGN_STATUS_COMM_BLOCKED_APP_YIELD if the app is yielded.
 *         DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD if the communication is
 *             blocked due to other reasons.
 */
int dev_assign_dev_communicate(struct app_data_cfg *app_data,
	struct rmi_dev_comm_enter *comm_enter_args,
	struct rmi_dev_comm_exit *comm_exit_args,
	struct dev_tdisp_params *tdisp_params,
	struct dev_meas_params *meas_params,
	int dev_cmd);

/*
 * Aborts the current communication with the device.
 * Arguments:
 * app_data - Pointer to app_data_cfg. This is opaque to caller
 *
 * Each yield is resumed with RMI_DEV_COMM_ENTER_STATUS_ERROR. An SPDM command
 * can yield again while unwinding, so this retries up to a bounded limit.
 *
 * Returns DEV_ASSIGN_STATUS_SUCCESS if no unwind is needed or the app has
 * exited with success or any negative error status.
 * Returns DEV_ASSIGN_STATUS_DEVICE_ERROR if it remains yielded or returns an
 * invalid status.
 */
int dev_assign_abort_app_operation(struct app_data_cfg *app_data);

/*
 * Sets public key of the device.
 * Arguments:
 * app_data - Pointer to app_data_cfg. This is opaque to caller
 * pubkey_params - Public key parameters as received from the NS host
 * pubkey_digest - Returns the digest of the public key (the key data followed
 *                 by the key metadata), computed with the PDEV hash algorithm
 *
 * Returns DEV_ASSIGN_STATUS_SUCCESS if setting the public was successful
 *         DEV_ASSIGN_STATUS_DEVICE_ERROR otherwise.
 */
int dev_assign_set_public_key(struct app_data_cfg *app_data,
			      struct public_key_params *pubkey_params,
			      struct dev_obj_digest *pubkey_digest);

#endif /* DEV_ASSIGN_APP_H */
