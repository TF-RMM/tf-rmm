/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <dev.h>
#include <granule.h>
#include <realm.h>
#include <rec.h>
#include <sro_aux_layouts.h>
#include <sro_aux_object.h>

/* Object-specific adapters for the common AUX lifecycle in lib/sro. */
static const struct sro_aux_layout sro_aux_layouts[] = {
	[SRO_OBJECT_HANDLE_TYPE_RD] = {
		.aux_state = GRANULE_STATE_RD_AUX,
		.handle_type = SRO_OBJECT_HANDLE_TYPE_RD,
		.create_fid = SMC_RMI_REALM_CREATE,
		.destroy_fid = SMC_RMI_REALM_DESTROY,
		.create = realm_create_continue,
		.release = sro_realm_release
	},
	[SRO_OBJECT_HANDLE_TYPE_REC] = {
		.aux_state = GRANULE_STATE_REC_AUX,
		.handle_type = SRO_OBJECT_HANDLE_TYPE_REC,
		.create_fid = SMC_RMI_REC_CREATE,
		.destroy_fid = SMC_RMI_REC_DESTROY,
		.create = rec_create_continue,
		.release = sro_rec_release
	},
	[SRO_OBJECT_HANDLE_TYPE_PDEV] = {
		.aux_state = GRANULE_STATE_PDEV_AUX,
		.handle_type = SRO_OBJECT_HANDLE_TYPE_PDEV,
		.create_fid = SMC_RMI_PDEV_CREATE,
		.destroy_fid = SMC_RMI_PDEV_DESTROY,
		.create = pdev_create_continue_ep,
		.release = sro_pdev_release
	},
};

void sro_aux_layouts_init(void)
{
	sro_aux_register_layouts(sro_aux_layouts, ARRAY_SIZE(sro_aux_layouts));
}
