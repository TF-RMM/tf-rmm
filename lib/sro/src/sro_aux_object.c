/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <buffer.h>
#include <granule.h>
#include <sro_aux_object.h>
#include <sro_context.h>
#include <sro_private.h>
#include <status.h>
#include <string.h>

static const struct sro_aux_layout *aux_layouts;
static unsigned int aux_layout_count;

/*
 * Register the current firmware image's object-specific AUX callbacks.
 * Call during primary boot, including after firmware activation, before RMIs
 * can use AUX operations. The table must remain immutable and valid for this
 * image's lifetime; callback pointers are not saved in persistent objects.
 *
 * Args:
 *  layouts - table indexed by handle type; NULL create marks an unused entry.
 *            Supported entries have a nonzero index matching handle_type and
 *            provide both create and release callbacks.
 *  count   - number of entries, including unused ones; must be nonzero and no
 *            greater than 1U << SRO_OBJECT_HANDLE_TYPE_WIDTH.
 */
void sro_aux_register_layouts(const struct sro_aux_layout *layouts,
			     unsigned int count)
{
	assert(layouts != NULL);
	assert((count != 0U) && (count <= (1U << SRO_OBJECT_HANDLE_TYPE_WIDTH)));
	for (unsigned int i = 0U; i < count; i++) {
		if (layouts[i].create != NULL) {
			assert(i != 0U);
			assert(layouts[i].handle_type == i);
			assert(layouts[i].release != NULL);
		}
	}

	/* Rebind callbacks from the current image; none are stored in the owner. */
	aux_layouts = layouts;
	aux_layout_count = count;
}

/*
 * Look up an untrusted handle's type in the registered layout table.
 *
 * Args:
 *  type - decoded Object-bound handle type.
 *
 * Return the layout, or NULL if the type is out of range or unsupported.
 */
static const struct sro_aux_layout *sro_aux_layout_for_type(unsigned long type)
{
	if ((type >= aux_layout_count) || (aux_layouts[type].create == NULL)) {
		return NULL;
	}
	return &aux_layouts[type];
}

/*
 * Resolve the layout for the AUX operation attached to the current CPU.
 * Registration must be complete and the initiating command must match a
 * supported create or destroy FID; a missing match is an internal error.
 *
 * Return the layout selected by the saved initiating command.
 */
static const struct sro_aux_layout *sro_aux_layout(void)
{
	unsigned long command = my_sro_protocol()->init_command;

	assert(aux_layouts != NULL);
	for (unsigned int i = 0U; i < aux_layout_count; i++) {
		if ((aux_layouts[i].create != NULL) &&
		    ((aux_layouts[i].create_fid == command) ||
		     (aux_layouts[i].destroy_fid == command))) {
			return &aux_layouts[i];
		}
	}
	assert(false);
	return NULL;
}

/*
 * Encode an Object-bound handle from its owner's PA and registered type.
 *
 * Args:
 *  g_object - owning granule; its PA must fit the handle's address field.
 *  layout   - layout supplying the handle type.
 *
 * Return the handle with the Object-bound flag set.
 */
static unsigned long sro_aux_handle(struct granule *g_object,
				  const struct sro_aux_layout *layout)
{
	unsigned long pa = tr_granule_addr(g_object);

	assert((pa & ~MASK(SRO_OBJECT_HANDLE_PA)) == 0UL);
	return SRO_OBJECT_HANDLE_FLAG_BIT | pa |
		INPLACE(SRO_OBJECT_HANDLE_TYPE, layout->handle_type);
}

/*
 * Lock the current AUX owner in PARTIAL_SRO and verify its binding.
 * The current CPU must own the RESERVED operation and retain its owner mapping.
 *
 * Return the mapped common header with the owner granule locked.
 */
static struct sro_aux_object *sro_aux_lock(void)
{
	struct sro_aux_object *object = my_sro_aux_object();

	granule_lock(object->g_object, GRANULE_STATE_PARTIAL_SRO);
	assert(object->binding.handle_plus_one ==
	       sro_aux_handle(object->g_object, sro_aux_layout()) + 1UL);
	return object;
}

/*
 * Drop the current owner's granule lock while retaining its mapping.
 * The RESERVED operation keeps the owner stable while another granule is locked.
 *
 * Args:
 *  object - mapped AUX owner locked by sro_aux_lock().
 */
static void sro_aux_unlock(struct sro_aux_object *object)
{
	granule_unlock(object->g_object);
}

/*
 * Bind a new AUX operation to its owner and attach it to the current CPU.
 * The caller holds the owner lock through initialization. On success, a
 * separate SLOT_SRO_OBJECT mapping keeps the embedded context accessible for
 * the caller.
 *
 * If the object already has an unfinished SRO, preserve it and return the
 * corresponding blocked or busy status without starting a new operation.
 *
 * Args:
 *  g_object - locked owner granule.
 *  object   - common header in the caller's mapping of that granule.
 *  command  - initiating create or destroy FID from a registered layout.
 *
 * Return RMI_SUCCESS when attached, RMI_BLOCKED for an existing sealed
 * operation, or RMI_BUSY for an operation reserved by a CPU.
 */
unsigned long sro_aux_begin(struct granule *g_object, struct sro_aux_object *object,
			    unsigned long command)
{
	assert(LOCKED(g_object));

	if (sro_object_is_incomplete(&object->binding)) {
		/*
		 * A sealed operation needs Host action on its existing handle, so
		 * starting another is blocked. A reserved operation is running on
		 * a CPU, so report transient contention as BUSY.
		 */
		return (object->protocol.state == SRO_STATE_SEALED) ?
			RMI_BLOCKED : RMI_BUSY;
	}

	/*
	 * Map the same granule separately in SLOT_SRO_OBJECT so per-CPU pointers
	 * to its embedded SRO context remain valid.
	 */
	assert(!sro_ctx_is_aux());
	object = buffer_granule_map(g_object, SLOT_SRO_OBJECT);
	assert(object != NULL);

	sro_ctx_begin_aux(g_object, object, command);
	object->binding.handle_plus_one = sro_aux_handle(g_object, sro_aux_layout()) + 1UL;

	return RMI_SUCCESS;
}

/*
 * Clear a completed binding and release its per-CPU context and mappings.
 * The caller holds the owner lock. The owner granule stays locked.
 *
 * Args:
 *  object - common header of the current RESERVED owner, in a valid mapping.
 *           SLOT_SRO_OBJECT is unmapped before return.
 */
void sro_aux_finish(struct sro_aux_object *object)
{
	struct sro_aux_object *mapped = my_sro_aux_object();

	assert(LOCKED(object->g_object));
	assert(object->binding.handle_plus_one ==
	       sro_aux_handle(object->g_object, sro_aux_layout()) + 1UL);
	assert(object->protocol.state == SRO_STATE_RESERVED);
	/* Clear only the common header; live-object data follows it in the owner. */
	(void)memset(object, 0, sizeof(*object));
	sro_ctx_release();
	buffer_unmap(mapped);
}

/*
 * Validate a Host-supplied handle and claim its sealed AUX operation for this CPU.
 * The caller must have no SRO context attached. On success, retain the owner
 * mapping to access all embedded continuation state. The owner lock is released
 * before return.
 *
 * PARTIAL_SRO guarantees a common header at offset zero in RMM-owned memory.
 * Compare its stored handle (including type), owner and command before claiming
 * the operation. Every AUX owner uses the same mapping slot; the Host's type
 * selects callbacks only after it matches the binding and initiating command:
 *
 *   handle -> lock PARTIAL_SRO -> common header -> validate type -> callbacks
 *
 * Marking the operation RESERVED prevents other CPUs from claiming it.
 *
 * Args:
 *  handle - untrusted Object-bound handle supplied by the Host.
 *
 * Return true after marking the operation RESERVED and attaching it to this
 * CPU; false for an invalid, unsupported or unavailable handle, with no mapping
 * retained and no change to the stored operation.
 */
bool sro_aux_resume(unsigned long handle)
{
	const struct sro_aux_layout *layout;
	struct granule *g_object;
	struct sro_aux_object *object;
	unsigned long pa;
	bool found = false;

	if (((handle & SRO_OBJECT_HANDLE_FLAG_BIT) == 0UL) ||
	    (EXTRACT(SRO_OBJECT_HANDLE_RES0, handle) != 0UL)) {
		return false;
	}
	layout = sro_aux_layout_for_type(EXTRACT(SRO_OBJECT_HANDLE_TYPE, handle));
	if (layout == NULL) {
		return false;
	}

	/* Lock the owner granule to prevent concurrent modifications. */
	pa = handle & MASK(SRO_OBJECT_HANDLE_PA);
	if (tr_find_lock_granule(pa, GRANULE_SIZE,
				 GRANULE_STATE_PARTIAL_SRO, &g_object) != RMI_SUCCESS) {
		return false;
	}

	assert(!sro_ctx_is_aux());
	object = buffer_granule_map(g_object, SLOT_SRO_OBJECT);
	assert(object != NULL);

	/* Validate the handle against the stored binding and the owner granule. */
	if ((object->binding.handle_plus_one == handle + 1UL) &&
	    (object->g_object == g_object) &&
	    (object->protocol.state == SRO_STATE_SEALED) &&
	    ((object->protocol.init_command == layout->create_fid) ||
	     (object->protocol.init_command == layout->destroy_fid))) {
		object->protocol.state = SRO_STATE_RESERVED;
		sro_ctx_load_aux(object);
		found = true;
	} else {
		buffer_unmap(object);
	}

	granule_unlock(g_object);
	return found;
}

/*
 * Yield the current RESERVED AUX operation so the Host can resume it later.
 * Seal the protocol, detach the CPU and release
 * the owner mapping and lock. Saved operation state remains in the owner.
 *
 * Return the Object-bound handle identifying the sealed operation.
 */
unsigned long sro_aux_yield(void)
{
	struct sro_aux_object *object = sro_aux_lock();
	struct granule *g_object = object->g_object;
	unsigned long handle = object->binding.handle_plus_one - 1UL;

	object->addr_list.range_desc = NULL;
	object->protocol.state = SRO_STATE_SEALED;

	sro_ctx_detach_object();
	buffer_unmap(object);
	granule_unlock(g_object);

	return handle;
}

/*
 * Invoke the layout's terminal release callback.
 * The callback finishes the binding and publishes the created object or releases
 * its owner. Only success in CREATE counts as creation; successful cancellation
 * after reclaim must release the owner instead.
 *
 * Args:
 *  result - terminal RMI result for the current RESERVED operation.
 */
void sro_aux_release(unsigned long result)
{
	const struct sro_aux_layout *layout = sro_aux_layout();

	/* Mark as created only when the create command succeeds in CREATE. */
	bool created = (my_sro_protocol()->init_command == layout->create_fid) &&
		       (my_sro_aux_object()->phase == SRO_AUX_CREATE) && (result == RMI_SUCCESS);

	/* Cancelled creation also finishes with SUCCESS, after reclaim completes. */
	layout->release(created);
}

/* Initialize the owner-resident continuation before requesting ordinary AUX. */
static void sro_aux_init_transfer(struct sro_aux_object *object, unsigned int aux_count)
{
	assert(aux_count <= MAX_SRO_AUX_GRANULES);

	object->ret_err = RMI_SUCCESS;
	/* Clear the list of AUX granules and reset the transfer state. */
	(void)memset(object->aux_granules_pa, 0, sizeof(object->aux_granules_pa));
	object->aux_granule_state = sro_aux_layout()->aux_state;
	object->requested_aux_granules = aux_count;
	object->total_transferred = 0UL;
	addr_list_init(&object->addr_list, object->range_desc,
		      LIST_TYPE_INPUT, MAX_SRO_AUX_GRANULES);
}

/* Begin creation, requesting only the AUX pages needed by the live object. */
void sro_aux_init_create(struct sro_aux_object *object, unsigned int aux_count,
			 struct smc_result *res)
{
	struct sro_protocol *protocol = &object->protocol;

	sro_aux_init_transfer(object, aux_count);
	/* Set the phase based on whether AUX granules are requested. */
	object->phase = (aux_count == 0U) ? SRO_AUX_CREATE : SRO_AUX_DONATE;
	protocol->transfer_req = aux_count * GRANULE_SIZE;
	protocol->expected_fid = (aux_count == 0U) ? SMC_RMI_OP_CONTINUE :
		SMC_RMI_OP_MEM_DONATE;
	protocol->can_cancel = aux_count != 0U;

	/* Return the initial response indicating the memory request status. */
	res->x[0] = pack_return_code_incomplete((aux_count == 0U) ?
		RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_DONATE, SRO_CAN_CANCEL_FLAG(protocol));
	res->x[2] = (aux_count == 0U) ? 0UL :
		rmi_op_donate_req_encode(protocol->transfer_req,
			RMI_OP_MEM_NON_CONTIG, RMI_OP_MEM_DELEGATED);
}

/* The embedded list survives returning every AUX granule, including copy faults. */
void sro_aux_init_destroy(struct sro_aux_object *object, struct granule *g_aux[],
			  unsigned int aux_count, struct smc_result *res)
{
	struct sro_protocol *protocol = &object->protocol;

	sro_aux_init_transfer(object, aux_count);
	/* Record the physical addresses of the AUX granules being returned. */
	for (unsigned int i = 0U; i < aux_count; i++) {
		object->aux_granules_pa[i] = tr_granule_addr(g_aux[i]);
	}
	/* Update the phase to reflect the completion or reclamation of AUX granules. */
	object->phase = (aux_count == 0U) ? SRO_AUX_COMPLETE : SRO_AUX_RECLAIM;
	protocol->can_cancel = false;
	protocol->expected_fid = (aux_count == 0U) ? SMC_RMI_OP_CONTINUE :
		SMC_RMI_OP_MEM_RECLAIM;
	res->x[0] = pack_return_code_incomplete((aux_count == 0U) ?
		RMI_OP_MEM_REQ_NONE : RMI_OP_MEM_REQ_RECLAIM, RMI_OP_CANNOT_CANCEL);
	res->x[2] = 0UL;
}

/* Dispatch validated follow-ups; shared wrappers retain pending list output. */
void sro_aux_continue(unsigned long fid, struct smc_result *res)
{
	/* Dispatch based on the follow-up command identifier. */
	if (fid == SMC_RMI_OP_CANCEL) {
		/* Handle the cancel follow-up command for the current AUX operation. */
		assert(my_sro_aux_object()->phase == SRO_AUX_DONATE);
		sro_aux_start_reclaim(res, RMI_SUCCESS);
		return;
	}
	switch (my_sro_aux_object()->phase) {
	case SRO_AUX_DONATE:
		sro_obj_memory_donate(fid, res);
		break;
	case SRO_AUX_RECLAIM:
		/* Handle the memory reclaim follow-up for the current AUX operation. */
		sro_obj_memory_reclaim(fid, res);
		break;
	case SRO_AUX_CREATE:
		sro_aux_layout()->create(fid, res);
		break;
	case SRO_AUX_COMPLETE: {
		struct sro_aux_object *object = sro_aux_lock();

		assert(fid == SMC_RMI_OP_CONTINUE);
		assert(addr_list_is_empty(&object->addr_list));
		/* Return the stored error code for the completed AUX operation. */
		res->x[0] = object->ret_err;
		res->x[2] = 0UL;
		sro_aux_unlock(object);
		break;
	}
	default:
		/* The phase should always be one of the defined AUX operation states. */
		assert(false);
	}
}
