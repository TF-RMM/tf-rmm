/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_PRIVATE_H
#define SRO_PRIVATE_H

#include <sro_aux_object.h>

/* The caller keeps the AUX owner mapped until the CPU is detached. */
void sro_ctx_begin_aux(struct granule *g_object, struct sro_aux_object *object,
		       unsigned long command);
void sro_ctx_load_aux(struct sro_aux_object *object);

/* Transfer AUX pages using the owner-resident continuation and list. */
void sro_obj_memory_donate(unsigned long fid, struct smc_result *res);
void sro_obj_memory_reclaim(unsigned long fid, struct smc_result *res);

#endif /* SRO_PRIVATE_H */
