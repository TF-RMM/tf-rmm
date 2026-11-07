/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef GRANULE_TYPES_H
#define GRANULE_TYPES_H

#include <utils_def.h>

/*
 * Locking Order
 * -------------
 * Granules must be locked in a specific order to prevent deadlocks.
 *
 * We define two classes of memory granule states: `external` and `internal`.
 *
 * A memory granule state belongs to the `external` class iff _any_ parameter
 * to _any_ RMI command is an address of a granule which is expected to be in
 * that state i.e the lock is only acquired if the granule state of the address
 * in RMI command matches to that of the expected state.
 *
 * The following memory granule states are `external`:
 *
 * - GRANULE_STATE_NS
 * - GRANULE_STATE_DELEGATED
 * - GRANULE_STATE_RD
 * - GRANULE_STATE_REC
 * - GRANULE_STATE_PDEV
 * - GRANULE_STATE_VDEV
 *
 * Otherwise a memory granule state is considered `internal`.
 *
 * The following memory granule states are `internal`:
 *
 * - GRANULE_STATE_RTT
 * - GRANULE_STATE_DATA
 * - GRANULE_STATE_REC_AUX
 * - GRANULE_STATE_PDEV_AUX
 * - GRANULE_STATE_VDEV_AUX
 * - GRANULE_STATE_INTERNAL
 * - GRANULE_STATE_PSMMU_ST_L2
 * - GRANULE_STATE_RD_AUX
 * - GRANULE_STATE_PARTIAL
 * - GRANULE_STATE_PARTIAL_SRO
 *
 * The following locking rules must be followed:
 *
 * 1. Memory granules must be locked in type order: RD, REC, PDEV, VDEV, RTT,
 *    DELEGATED, NS, followed by the remaining internal order below. RTT
 *    locking follows the hierarchy rules below, so an RTT hierarchy is fully
 *    acquired before a DELEGATED backing granule is locked.
 *
 * 2. Independently-addressed memory granules of the same type must be locked
 *    in order of their physical address, starting with the lowest address.
 *
 * 3. An independently-addressed granule's state must be checked before
 *    acquisition, throughout contention and after acquiring its lock. A
 *    mismatch must stop acquisition without waiting for the granule to reach
 *    the expected state.
 *    Release any acquired locks and do not acquire further granules.
 *
 * 4. Granules in the remaining `internal` states must be locked in order of
 *    state:
 *    1. `DATA`
 *    2. `REC_AUX`
 *    3. `PDEV_AUX`
 *    4. `VDEV_AUX`
 *    5. `INTERNAL`
 *    6. `PSMMU_ST_L2`
 *    7. `RD_AUX`
 *    8. `PARTIAL` and `PARTIAL_SRO`
 *
 * 5. Granules in the same `internal` state must be locked in the order defined
 *    below for that specific state.
 *
 * 6. RTT granules are ordered by the RTT hierarchy. RTT walks must lock the
 *    root table before child tables and use hand-over-hand locking.
 *
 * 7. DATA granules and device granules whose ownership is obtained from a
 *    locked leaf RTT entry are locked under that leaf RTT according to the RTT
 *    map/unmap flow. Only one such backing granule is locked at a time. Lists
 *    of backing granules queued by RTT unmap are sorted in ascending physical
 *    address order before the backing granules are locked and drained.
 *
 * 8. Device granule states, DEV_GRANULE_STATE_NS,
 *    DEV_GRANULE_STATE_DELEGATED, DEV_GRANULE_STATE_MAPPED and
 *    DEV_GRANULE_STATE_PARTIAL, are locked separately from memory granules by
 *    the device granule locking helpers. Memory granules must be locked before
 *    device granules.
 *
 * A granule's state can be changed iff the granule is locked. The
 * granule_lock_order() helper implements the type order used by
 * tr_find_lock_two_fine_granules() and tr_find_lock_three_fine_granules()
 * for independently-addressed memory granules.
 *
 * Invariants
 * ----------
 * GRANULE_STATE_DELEGATED is special because it is the gateway between the
 * Non-secure and Realm worlds.
 *
 * An unlocked granule in GRANULE_STATE_DELEGATED has no RMM references. Its
 * contents are not meaningful to RMM: consumers must initialize or sanitize the
 * granule when transitioning it from GRANULE_STATE_DELEGATED to another state.
 * Before a delegated memory granule is returned to Non-secure state, it must be
 * sanitized.
 */

/*
 * Non-Secure granule (external)
 *
 * Granule content is not protected by granule::lock, as it is always
 * subject to reads and writes from the NS world.
 */
#define GRANULE_STATE_NS		0U

/*
 * Delegated Granule (external)
 *
 * Granule content is protected by granule::lock.
 *
 * No references are held on this granule type.
 */
#define GRANULE_STATE_DELEGATED		1U

/*
 * Realm Descriptor Granule (external)
 *
 * Granule content is protected by granule::lock.
 *
 * A reference is held on this granule:
 * - For each associated REC granule.
 *
 * The RD may only be destroyed when the following objects
 * have a reference count of zero:
 * - The root-level RTT
 */
#define GRANULE_STATE_RD		2U

/*
 * Realm Execution Context Granule (external)
 *
 * Granule content (see struct rec) comprises execution
 * context state and cached realm information copied from the RD.
 *
 * Execution context is not protected by granule::lock, because we can't
 * enter a Realm while holding the lock.
 *
 * The following rules with respect to the granule's reference apply:
 * - A reference is held on this granule when a REC is running.
 * - As REC cannot be run on two PEs at the same time, the maximum
 *   value of the reference count is one.
 * - When the REC in entered, the reference count is incremented
 *   (set to 1) atomically while granule::lock is held.
 * - When the REC exits, the reference counter is released (set to 0)
 *   atomically with store-release semantics without granule::lock being
 *   held.
 * - The RMM can access the granule's content on the entry and exit path
 *   from the REC while the reference is held.
 */
#define GRANULE_STATE_REC		3U

/*
 * Realm Execution Context auxiliary granule (internal)
 *
 * Granule auxiliary content is used to store any state that cannot
 * fit in the main REC page. This is typically used for context
 * save/restore of PE features like SVE, SME, etc.
 *
 * Granule content is not protected by granule::lock nor the reference
 * count. The RMM can access the content of the auxiliary granules
 * only while holding a lock or reference to the parent REC granule.
 *
 * The granule::lock is held during a state change to
 * GRANULE_STATE_REC_AUX and from GRANULE_STATE_REC_AUX.
 *
 * The complete internal locking order when changing REC_AUX
 * granule's state is:
 *
 * REC -> REC_AUX[0] -> REC_AUX[1] -> ... -> REC_AUX[n-1]
 */
#define GRANULE_STATE_REC_AUX		4U

/*
 * Data Granule (internal)
 *
 * Granule content is not protected by granule::lock, as it is always
 * subject to reads and writes from within a Realm.
 *
 * A granule in this state can be referenced by at most one entry on each
 * possible RTT tree, which must be locked before locking this granule.
 * Only a single DATA granule can be locked at a time.
 * The complete internal locking order for DATA granules is:
 *
 * RD -> RTT -> RTT -> ... -> DATA
 *
 * No references are held on this granule type.
 */
#define GRANULE_STATE_DATA		5U

/*
 * RTT Granule (internal)
 *
 * Granule content is protected by granule::lock.
 *
 * Granule content is protected by granule::lock, but hardware
 * translation table walks may read the RTT at any point in time.
 * TODO: do we wish/need to use hardware access flag management?
 *
 * Multiple granules in this state can only be locked at the same time
 * if they are part of the same tree, and only in topological order
 * from root to leaf. The topological order of concatenated root level
 * RTTs is from lowest address to highest address.
 *
 * The complete internal locking order for RTT granules is:
 *
 * RD -> [RTT] -> ... -> RTT
 *
 * A reference is held on this granule for each entry in the RTT that
 * refers to a granule:
 *   - Table s2tte.
 *   - Assigned_RAM s2tte.
 *   - Assigned_NS s2tte.
 *   - Assigned s2tte.
 */
#define GRANULE_STATE_RTT		6U

/*
 * PDEV - Physical device (external)
 *
 * Granule content is protected by granule::lock.
 *
 * A reference is held on this granule:
 * - For each associated VDEV granule.
 *
 * The PDEV may only be destroyed when the following objects have a reference
 * count of zero.
 */
#define GRANULE_STATE_PDEV		7U

/* PDEV_AUX - Physical device auxiliary granule (internal) */
#define GRANULE_STATE_PDEV_AUX		8U

/* VDEV - Virtual device (external) */
#define GRANULE_STATE_VDEV		9U

/* VDEV - Virtual device auxiliary granule (internal) */
#define GRANULE_STATE_VDEV_AUX		10U

/*
 * PARTIAL - An intermediate state which reserves a granule for an ongoing
 * SRO. It covers partially created or destroyed objects and tracking memory
 * participating in a stateful EL3 delegation or undelegation operation.
 * It also reserves a coarse DATA_MAP unit while its pages are being zeroed.
 * Coarse DATA_UNMAP keeps its unit PARTIAL through invalidation and cache maintenance.
 */
#define GRANULE_STATE_PARTIAL		11U

/* Granule is used internally by the RMM */
#define GRANULE_STATE_INTERNAL		12U

/*
 * PSMMU_ST_L2 - SMMUv3 Level 2 Stream Table
 *
 * Granule content is protected by the SMMUv3 device lock. The granule
 * refcount tracks the number of configured STEs in the L2 Stream Table.
 */
#define GRANULE_STATE_PSMMU_ST_L2	13U

/* RD_AUX - Realm Descriptor auxiliary granule (internal) */
#define GRANULE_STATE_RD_AUX		14U

/*
 * PARTIAL_SRO - An RMM-owned object with struct sro_aux_object at offset zero.
 * The common record identifies its type before any object-specific access.
 * Unlike PARTIAL, this state never describes memory undergoing a PAS change.
 */
#define GRANULE_STATE_PARTIAL_SRO	15U

#define GRANULE_STATE_LAST		GRANULE_STATE_PARTIAL_SRO

/*
 * struct granule bit fields:
 *
 * @bit_lock protects the struct granule itself. Take this lock whenever
 * inspecting or modifying any other fields in this struct granule.
 * [15]:	bit_lock
 *
 * @state is the state of the granule.
 * [14:10]:	state
 *
 * @refcount counts RMM and realm references to this granule with the
 * following rules:
 *  - The @state of the granule cannot be modified when @refcount
 *    is non-zero.
 *  - When a granule is mapped into the RMM, either the granule lock
 *    must be held or a reference must be held.
 *  - The content of the granule itself can be modified when
 *    @refcount is non-zero without holding @lock.  However, specific
 *    types of granules may impose further restrictions on concurrent
 *    access.
 * [9:0]:	refcount
 */
struct granule {
	uint16_t	descriptor;
};

/* Granule bit-field definitions */
#define GRN_LOCK_SHIFT		U(15)
#define GRN_LOCK_BIT		(U(1) << GRN_LOCK_SHIFT)

#define GRN_STATE_SHIFT		U(10)
#define GRN_STATE_WIDTH		U(5)

#define GRN_REFCOUNT_SHIFT	U(0)
#define GRN_REFCOUNT_WIDTH	U(10)

#define STATE_MASK		(unsigned short)MASK(GRN_STATE)
#define REFCOUNT_MASK		(unsigned short)MASK(GRN_REFCOUNT)

/*
 * Non-Secure dev_granule (external)
 *
 * Dev Granule content is not protected by dev_granule::lock, as it is always
 * subject to reads and writes from the NS world.
 */
#define DEV_GRANULE_STATE_NS		0U

/*
 * Delegated Granule (external)
 *
 * Granule content is protected by granule::lock.
 *
 * No references are held on this granule type.
 */
#define DEV_GRANULE_STATE_DELEGATED	1U

/*
 * Mapped Dev Granule (internal)
 *
 * Dev Granule is assigned to an IPA in a Realm.
 *
 * Granule content is not protected by dev_granule::lock, as it is always
 * subject to reads and writes from within a Realm.
 *
 * A granule in this state is always referenced from exactly one entry
 * in an RTT granule which must be locked before locking this granule.
 * Only a single Dev granule can be locked at a time.
 * The complete internal locking order for MAPPED dev. granules is:
 *
 * RD -> RTT -> RTT -> ... -> DEV MAPPED
 * No references are held on this granule type.
 */
#define DEV_GRANULE_STATE_MAPPED	2U

/*
 * Dev Granule owned by an incomplete stateful operation (internal)
 *
 * This intermediate state reserves an active dev_granule for a range
 * delegation or undelegation SRO while EL3 retains operation state.
 * A coarse dev_granule also remains in this state while a partially delegated
 * tracking region is rolled back.
 * Coarse DEV_UNMAP also uses it to reserve a unit through invalidation and drain.
 *
 * No references are held on this granule type.
 */
#define DEV_GRANULE_STATE_PARTIAL	3U

struct dev_granule {
	uint8_t		descriptor;
};

/*
 * struct dev_granule bit fields:
 *
 * @bit_lock protects the struct dev_granule itself. Take this lock whenever
 * inspecting or modifying any other fields in this struct dev_granule.
 * [7]:		bit_lock
 *
 * [6]:		reserved
 *
 * @state is the state of the device granule.
 * [5:3]:	state
 *
 * @refcount counts RMM and realm references to this device granule.
 * [2:0]:	refcount
 */
#define DEV_GRN_LOCK_SHIFT	U(7)
#define DEV_GRN_LOCK_BIT	(U(1) << DEV_GRN_LOCK_SHIFT)

#define DEV_GRN_STATE_SHIFT	U(3)
#define DEV_GRN_STATE_WIDTH	U(3)

#define DEV_GRN_REFCOUNT_SHIFT	U(0)
#define DEV_GRN_REFCOUNT_WIDTH	U(3)

#define DEV_STATE_MASK		(unsigned char)MASK(DEV_GRN_STATE)
#define DEV_REFCOUNT_MASK	(unsigned char)MASK(DEV_GRN_REFCOUNT)

#endif /* GRANULE_TYPES_H */
