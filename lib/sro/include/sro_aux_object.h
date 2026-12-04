/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_AUX_OBJECT_H
#define SRO_AUX_OBJECT_H

#include <addr_list.h>
#include <dev_assign_layout.h>
#include <smc-rmi.h>
#include <sro.h>
#include <sro_object.h>
#include <stdint.h>

struct granule;

/*
 * The saved phase selects the handler in sro_aux_continue().
 * Creation uses DONATE -> CREATE; destruction or rollback uses
 * RECLAIM -> COMPLETE. Skip donation or reclaim when no AUX pages are needed.
 * The protocol uses RESERVED and SEALED to track CPU ownership separately.
 */
enum sro_aux_phase {
	SRO_AUX_DONATE,
	SRO_AUX_CREATE,
	SRO_AUX_RECLAIM,
	SRO_AUX_COMPLETE
};

/* Keep this aligned with the largest AUX requirement of any object adapter. */
#define MAX_SRO_AUX_GRANULES		MAX_PDEV_PARAM_AUX_GRANULES

COMPILER_ASSERT(MAX_SRO_AUX_GRANULES >= MAX_REC_AUX_GRANULES);
COMPILER_ASSERT(MAX_SRO_AUX_GRANULES >= MAX_RD_AUX_GRANULES);
COMPILER_ASSERT(MAX_SRO_AUX_GRANULES >= MAX_PDEV_PARAM_AUX_GRANULES);

/*
 * Common header at offset zero in an RMM-owned PARTIAL_SRO object.
 * Validate the owner PA and type under the granule lock before dispatch.
 * Retain continuation state here until completion, even after AUX reclaim.
 */
struct sro_aux_object {
	struct sro_object binding;
	struct sro_protocol protocol;

	/* Owning granule's metadata, used to lock and validate the object. */
	struct granule *g_object;

	/* AUX lifecycle step, independent of the shared protocol state. */
	enum sro_aux_phase phase;

	/* State required of the donated AUX granules. */
	unsigned char aux_granule_state;

	/* Terminal error retained while returning accepted AUX pages. */
	unsigned long ret_err;

	/* Physical addresses of the AUX granules donated by the Host. */
	uintptr_t aux_granules_pa[MAX_SRO_AUX_GRANULES];

	/* Number of granules requested. */
	unsigned long requested_aux_granules;

	/* Number of granules donated or reclaimed so far. */
	unsigned long total_transferred;

	/* List metadata and bounded descriptor storage retained across Host calls. */
	struct addr_list addr_list;
	unsigned long range_desc[MAX_SRO_AUX_GRANULES];
};

/* Each AUX descriptor covers at least one donated 4K granule. */
COMPILER_ASSERT(MAX_SRO_AUX_GRANULES <= ADDR_LIST_MAX_RANGES);

/* AUX states, commands and callbacks for each owner type. */
struct sro_aux_layout {
	unsigned char aux_state;
	unsigned long handle_type;
	unsigned long create_fid;
	unsigned long destroy_fid;
	sro_handle_cb create;
	void (*release)(bool created);
};

/*
 * Register an immutable table indexed by the Object-bound handle type.
 * The table must remain valid for the lifetime of this firmware instance.
 * Each supported owner type must provide both create and release callbacks.
 * A NULL create marks an unused entry.
 */
void sro_aux_register_layouts(const struct sro_aux_layout *layouts,
			     unsigned int count);

/* The caller holds the object lock for begin, initialization and finish. */
unsigned long sro_aux_begin(struct granule *g_object, struct sro_aux_object *object,
			    unsigned long command);
void sro_aux_init_create(struct sro_aux_object *object, unsigned int aux_count,
			 struct smc_result *res);
void sro_aux_init_destroy(struct sro_aux_object *object, struct granule *g_aux[],
			  unsigned int aux_count, struct smc_result *res);
void sro_aux_finish(struct sro_aux_object *object);

/* Resume maps the owner; yield seals it and clears transient CPU pointers. */
bool sro_aux_resume(unsigned long handle);
unsigned long sro_aux_yield(void);
void sro_aux_release(unsigned long result);

/* Dispatch the current AUX phase or start rollback with a terminal result. */
void sro_aux_continue(unsigned long fid, struct smc_result *res);
void sro_aux_start_reclaim(struct smc_result *res, unsigned long err_code);

/* Access all AUX state through the common header in the current owner mapping. */
struct sro_aux_object *my_sro_aux_object(void);
bool sro_ctx_is_aux(void);

#endif /* SRO_AUX_OBJECT_H */
