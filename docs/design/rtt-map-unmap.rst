.. SPDX-License-Identifier: BSD-3-Clause
.. SPDX-FileCopyrightText: Copyright TF-RMM Contributors.

#####################
RTT map/unmap flows
#####################

This document describes the design of the range-aware RTT map and unmap
commands implemented in ``runtime/rmi/rtt_map.c`` and
``runtime/rmi/rtt_unmap.c``. It focuses on the common flow first, then
describes how the DATA, UNPROT and DEV flavours differ.

The active coarse or fine backing-granule representation changes parts of
the DATA and DEV flows. See :doc:`dynamic-granule-management` for their
tracking-size validation and Granule state transitions.

The commands covered here are:

- ``RMI_RTT_DATA_MAP`` and ``RMI_RTT_DATA_UNMAP`` for protected Realm data.
- ``RMI_RTT_UNPROT_MAP`` and ``RMI_RTT_UNPROT_UNMAP`` for unprotected NS
  mappings outside the Realm's |PAR|.
- ``RMI_RTT_DEV_MAP`` and ``RMI_RTT_DEV_UNMAP`` for device memory mappings.
- ``RMI_RTT_DATA_MAP_INIT`` as the single-page, measurement-aware data
  initialization path.

The basic invariant is that an RTT leaf entry is made visible as a usable
mapping only after its required ownership, cache and TLB maintenance is
complete. If that work must continue after the command returns, the entry
carries a software marker that blocks conflicting operations until completion.

************
Shared model
************

Address ranges
==============

The range-aware commands operate on IPA ranges that include ``base`` and
exclude ``top``. In other words, ``base`` is the first IPA in the range and
``top`` is the first IPA after the range. Output addresses (OAs) are supplied
or returned through RMI address range descriptors.

Map commands consume input descriptors:

- ``SINGLE`` puts one descriptor directly in ``oaddr``.
- ``LIST`` treats ``oaddr`` as an NS address of a descriptor list and uses
  ``LIST_COUNT`` descriptors, clipped so the list does not cross one granule.

Unmap commands produce output descriptors:

- ``NONE`` discards the freed OAs.
- ``SINGLE`` returns one descriptor in ``x[2]``.
- ``LIST`` copies descriptors to the NS list at ``oaddr`` and reports the
  number copied in ``x[3]``.

DATA, DEV and UNPROT map walk toward page level and use the level reached
at ``base``. A descriptor describes a contiguous PA range. For example, a
2 MiB descriptor can supply 512 consecutive 4 KiB mappings when an L3 table
already exists. Unmap also uses the level reached at ``base``.

Progress model
==============

The implementation deliberately bounds the work done by each command
invocation:

- Map commands walk to the leaf table containing ``base`` and iterate forward
  within that table only.
- Unmap commands sweep one leaf table per invocation.
- If the requested range spans more tables, the host reissues the same command
  with the returned ``out_top`` as the new ``base``.

Partial progress is reported as success. If at least one block has been
processed and a later block fails validation, hits a table boundary, exhausts
the address list, or otherwise cannot continue in the same invocation, the
command returns ``RMI_SUCCESS`` and places the next IPA in ``x[1]``. If no
progress was made, the original error is returned. If a pending IRQ stops
DATA_MAP, DEV_MAP or UNPROT_MAP before the first entry, the command returns
``RMI_BUSY`` and the host can retry with the same ``base``.

SRO-backed slow operations yield cooperatively when a physical IRQ is pending.
A yielded operation returns ``RMI_INCOMPLETE`` with an SRO handle in ``x[1]``.
The host resumes it with ``RMI_OP_CONTINUE``. These map and unmap SROs are
not memory transferring and cannot be cancelled.

Locking and lifetime
====================

The entry paths lock the RD first, validate inputs and copy the primary
``s2tt_context``. They then lock the root RTT and release the RD lock. From
that point the RTT hierarchy lock pins the tree shape needed by the current
walk. RTT walks use the normal parent/child ordering described in
:doc:`locking`.

Leaf RTT granules that must survive across an SRO yield are pinned by
refcounts:

- DATA and DEV map take one refcount when they stamp the leaf entry. That
  refcount becomes the live mapping refcount after the entry is finalized.
- DATA and DEV unmap inherit the live mapping refcount and drop it only after
  deferred TLBI and drain work has completed.
- UNPROT unmap has no live data-granule refcount to inherit, so it takes a
  transient leaf refcount for each stamped entry and drops it at the end of the
  deferred work.

Unmap continue handlers do not need to re-lock the RD. The pinned leaf keeps
the RTT chain and RD alive, and the SRO context carries the cached MECID, leaf
IPA coordinates, VMIDs and DA state needed to finish the deferred work.

DATA and DEV map continue handlers do re-lock the RD before the leaf RTT, copy
the primary ``s2tt_context``, then release the RD once the leaf is locked.

Drain-pending markers
=====================

Some flows cannot finish all required TLB invalidations, cache maintenance and
backing-granule state changes before returning to the host. They mark the leaf
S2TTE with software-only fields:

- ``S2TTE_SW_DRAIN_PENDING_BIT`` records that deferred work still owns the
  entry.
- ``S2TTE_SW_TLBI_PENDING_BIT`` records that a stage-2 and possibly SMMU
  invalidation is still owed for the old mapping.
- The SRO handle identifies which in-flight SRO owns the marker.

The software fields are placed in the architectural OA field of an invalid
descriptor, which the unassigned-form constructors leave clear:

.. list-table::
   :header-rows: 1

   * - TTE bits
     - Field
     - Meaning
   * - ``[33]``
     - ``S2TTE_SW_TLBI_PENDING_BIT``
     - A deferred stage-2 and optional SMMU invalidation is owed.
   * - ``[32]``
     - ``S2TTE_SW_DRAIN_PENDING_BIT``
     - Deferred work still owns the entry.
   * - ``[31:16]``
     - ``S2TTE_SW_HANDLE``
     - 16-bit index of the owning SRO context in the global pool.

``s2tte_set_drain_pending()`` stamps ``S2TTE_SW_DRAIN_PENDING_BIT`` and the
SRO handle together. ``s2tte_set_tlbi_pending()`` adds
``S2TTE_SW_TLBI_PENDING_BIT`` only for entries whose old form had a
hardware-valid mapping. The TLBI pass clears only the TLBI bit after issuing
the invalidation; the drain-pending bit and handle remain until the final clear
phase removes the marker.

Deferred walks must match ``S2TTE_SW_HANDLE`` against the current SRO handle
before acting on an entry. The handle is the ownership check for the marker:
after yields, other in-flight SROs may own different entries in the same leaf.
Without the match, one SRO could clear another operation's marker or TLBI bit,
or drop the leaf refcount that pins that operation's deferred state.

The marker is written while the entry is architecturally unassigned, so
hardware does not use the software fields as a translation. Other map, unmap
and RIPAS operations check the marker and return busy or retryable failures
instead of racing the deferred work.

********
Map flow
********

.. rubric:: High-level map flow

.. code-block:: text

   Host RMI_RTT_*_MAP(base, top, descriptors)
             |
             v
   Validate RD state, descriptor source, IPA range and PAR side
             |
             v
   Walk toward page level to find the existing leaf containing base
             |
             v
   For each entry in that leaf while IPA < top:
       stop if an IRQ is pending
       consume output addresses and run per-entry checks
       DATA/DEV: stamp drain-pending entry and drain backing granules
                 yield via SRO if an IRQ is pending and this block has progress
       UNPROT:  write assigned_ns entry synchronously
       advance out_top
             |
             v
   Return a no-progress error, RMI_SUCCESS + out_top for terminal
   progress, or RMI_INCOMPLETE + SRO handle for a yielded DATA/DEV drain

.. rubric:: DATA/DEV map continue flow

.. code-block:: text

   Host RMI_OP_CONTINUE(handle)
             |
             v
   Find the sealed SRO context and dispatch to the DATA/DEV map continue handler
             |
             v
   Re-lock the RD and pinned leaf RTT, then map the leaf with the Realm MECID
             |
             v
   Resume the drain from the saved cursor:
       DATA: zero and transition backing granules from DELEGATED to DATA
       DEV:  transition dev_granules from DELEGATED to MAPPED, checking
             that all granules in the block have the same coherency type
             |
             v
   If an IRQ is pending:
       return RMI_INCOMPLETE and keep the drain-pending marker
   If rollback completes after a drain error:
       clear the marker, drop the leaf refcount and return error/partial progress
   If the drain completes:
       replace the marker with the assigned entry and return RMI_SUCCESS + next IPA

Common validation
=================

The range map commands share a validator. It checks that the Realm is ``NEW``
or ``ACTIVE``, that ``top`` is greater than ``base``, and that the descriptor
source is valid.

The IPA range is then checked against the Realm IPA size and |PAR|:

- DATA and DEV map require the entire range to be inside the |PAR|.
- UNPROT map requires the entire range to be outside the |PAR|.

Per-block checks are done inside the walk loop because they depend on the
current descriptor and the remaining IPA range. Each mapping must fit before
``top`` and its PA must be aligned to the mapping size and fit within the
Realm's PA width. UNPROT map also validates the resulting host NS S2TTE.

Common execution
================

After validation, the command locks the root RTT, releases the RD lock, walks
to ``base``, and maps the leaf RTT with the Realm MECID.
The loop then processes one leaf entry at a time until it reaches the
end of the leaf, the requested ``top``, the descriptor list, an error, or a
yield point.

Input address-list entries are processed in list order and need not be sorted
by PA. DATA and DEV map release each backing-granule lock before acquiring the
next, and each tracking lookup releases its region read lock before returning.
The leaf RTT remains locked, preserving RTT-before-backing-granule order even
when successive PAs belong to different tracking regions.

``RMI_RTT_DATA_MAP`` and ``RMI_RTT_DEV_MAP`` reserve an SRO context before
validation because one block can take multiple per-granule transitions. If
they yield, the partially prepared block is resumed by ``RMI_OP_CONTINUE``.

``RMI_RTT_UNPROT_MAP`` has no SRO lifecycle. Each block is completed by one
leaf S2TTE write. An IRQ at the start of an iteration returns ``RMI_BUSY``
before the first block or ``RMI_SUCCESS`` with the next IPA after a mapped prefix.

``RMI_RTT_DATA_MAP_INIT``
=========================

``RMI_RTT_DATA_MAP_INIT`` is the initialization-time special case. It maps one
delegated granule at page level, copies data from an NS source granule,
optionally measures the content, writes an ``assigned_ram`` S2TTE, takes the
leaf RTT refcount, and transitions the backing granule to DATA. It only accepts
a Realm in ``NEW`` state and does not use the range/SRO map machinery.

**********
Unmap flow
**********

.. rubric:: High-level unmap flow

.. code-block:: text

   Host RMI_RTT_*_UNMAP(base, top, output mode)
             |
             v
   Validate IPA range, PAR side and output-address mode
             |
             v
   Reserve SRO, snapshot S2 context / VMIDs, then walk to cur_base
             |
             v
   Sweep one leaf RTT:
       stop at a drain-pending entry
       skip other non-live entries
       for live entries owned by the selected flavor:
           append the old OA to the output list
           write the matching unassigned_* entry with a drain-pending marker
           stamp TLBI_PENDING if the old entry was HW-valid
           advance cur_base
             |
             v
   Run deferred pipeline:
       TLBI pass for marked entries
       DATA/DEV backing-granule drain; UNPROT skips this phase
       clear drain markers and drop leaf refcounts
             |
             v
   Return a first-entry error, RMI_SUCCESS + out_top/output descriptors,
   or RMI_INCOMPLETE + SRO handle if deferred work yields

.. rubric:: Unmap continue flow

.. code-block:: text

   Host RMI_OP_CONTINUE(handle)
             |
             v
   Find the sealed SRO context and dispatch to the unmap continue handler
             |
             v
   Re-lock the pinned leaf RTT and map it with the cached Realm MECID
             |
             v
   Resume the deferred pipeline:
       TLBI pass for entries with this SRO handle and TLBI_PENDING
       DATA/DEV: transition queued backing granules back to DELEGATED
       UNPROT:   skip backing-granule drain
       clear drain-pending markers and drop leaf refcounts
             |
             v
   If an IRQ is pending during TLBI or backing-granule drain:
       return RMI_INCOMPLETE and keep the SRO context sealed
   If the pipeline completes:
       format output descriptors from the saved list and return RMI_SUCCESS + out_top

Sweep phase
===========

The common unmap runner walks to ``cur_base`` and sweeps one leaf table. For
each live entry owned by the selected flavour, it:

1. Extracts the old OA and appends it to the SRO output address list.
2. Replaces the live entry with the appropriate unassigned form.
3. Stamps the drain-pending marker and SRO handle.
4. Stamps ``TLBI_PENDING`` when the old entry had a hardware-valid mapping.
5. Advances ``cur_base`` to the next IPA.

For a coarse DATA/DEV block, validation retains the backing lock until these
steps succeed. The sweep then claims the whole unit as ``PARTIAL``, releases
its lock and stops. The SRO keeps the owned object through all deferred work;
tracking changes cannot replace it across a yield. A failure before queueing
releases the validation lock without claiming the unit.

A drain-pending entry still belongs to an in-flight SRO. If it is the first
entry, the unmap returns ``RMI_BUSY``. After prior progress, the unmap completes
the prefix and returns the pending entry's IPA in ``x[1]``.

Other non-live entries are skipped, including when ``base`` or ``top`` lies inside
the entry's block. The skip advances to the next entry boundary or ``top``,
whichever comes first. Block alignment and full-block coverage are required
only for live entries. If no live entry was unmapped, the result still advances
``x[1]`` over the contiguous run of non-live entries in the leaf so the host can
skip unused IPA ranges efficiently.

Some stop conditions are treated differently depending on whether they happen
on the first entry of the sweep. A table descriptor at a non-leaf level, a live
entry larger than the remaining range, a DATA entry with live auxiliary
mappings, or a wrong-flavour live entry is reported as an error when it is the
first entry. After prior progress or skipped entries, the sweep stops with
success and the host can reissue from the returned ``cur_base`` to observe the
condition as a first-entry error.

Deferred phase
==============

After the sweep, DATA and DEV unmap sort the output address list in ascending
OA order. This makes the backing-granule drain run in ascending PA order; the
same sorted list is used later when formatting the terminal result.

All unmap flavours then run the same deferred pipeline:

1. Issue pending stage-2 TLB invalidations, and SMMU invalidations when device
   assignment is enabled, for entries marked with
   ``S2TTE_SW_TLBI_PENDING_BIT`` and a matching ``S2TTE_SW_HANDLE``. Clear the
   TLBI-pending bit after each invalidation.
2. Drain backing granules for DATA and DEV unmap. DATA transitions fine DATA
   granules or its coarse PARTIAL unit back to DELEGATED after the required
   cache maintenance. DEV transitions fine MAPPED dev granules or its coarse
   PARTIAL unit back to DELEGATED. UNPROT has no backing granule drain.
3. Clear the drain-pending markers and drop the leaf RTT refcount associated
   with each stamped entry whose ``S2TTE_SW_HANDLE`` matches the current SRO.

The first two phases are yieldable and sample for pending IRQs. If a yield
occurs, the SRO context keeps the output address list, drain cursors and leaf
metadata. ``RMI_OP_CONTINUE`` re-locks the leaf and resumes the same pipeline.
Once invalidation completes, later drain continuations skip that phase.
Coarse PARTIAL ownership survives both kinds of yield without a retained lock,
including a yield waiting for SMMU CMD_SYNC. The deferred drain cannot encounter
a pending tracking transition: fine DATA/MAPPED states or coarse PARTIAL
ownership prevent its acceptance.

Result formatting
=================

Terminal unmap success is formatted from the output address list:

- ``NONE`` discards the list and reports only ``x[1]``.
- ``SINGLE`` encodes the first descriptor into ``x[2]``. The sweep stops at a
  PA discontinuity so the single descriptor remains contiguous.
- ``LIST`` copies as many descriptors as allowed to the host's NS output
  buffer and reports the copied count in ``x[3]``. DATA and DEV unmap copy the
  PA-sorted list produced for the backing-granule drain.

If the final copy to an NS list fails because the host changed the buffer's
state after validation, the unmap is not rolled back. The command reports zero
copied descriptors.

***********************
Flavour-specific detail
***********************

DATA map
========

DATA map consumes descriptors whose state is ``RMI_OP_MEM_DELEGATED`` and maps
them inside the |PAR|. A new mapping starts from an unassigned leaf entry. The
entry is stamped with the SRO handle and drain-pending bit. With fine tracking,
each backing ``struct granule`` is locked in DELEGATED state, zeroed under the
Realm MECID, and transitioned to DATA.

With coarse tracking, the SRO claims the entire ``struct granule`` as PARTIAL
and releases its lock. It zeroes one page at a time under the Realm MECID and
saves the next page offset across IRQ yields. PARTIAL excludes tracking changes
and competing users, including access to the unzeroed suffix. Each continuation
processes at least one page before yielding. After the last page, the whole
unit transitions to DATA and its S2TTE is finalized without another yield.
The zeroing offset is never reported as a partially completed mapping.

When all granules in the block have been drained, the leaf entry is finalized
with ``s2tte_create_assigned_unchanged()`` for the requested OA. If a backing
granule cannot be claimed, already transitioned fine granules are rolled back
to DELEGATED, the marker is cleared, and the leaf refcount is dropped. Coarse
zeroing has no fallible operation after the PARTIAL claim and cannot enter
this rollback path.

An existing DATA mapping to the same OA is idempotent. An existing mapping to a
different OA, a non-unassigned entry, or an entry with a pending drain produces
an error or busy result.

DATA unmap
==========

DATA unmap accepts live ``assigned_ram``, ``assigned_empty`` and
``assigned_destroyed`` entries. It rejects device entries, because those must
be unmapped through the DEV command, and it rejects entries that still have
live auxiliary RTT mappings.

The replacement S2TTE preserves the DATA RIPAS state:

- ``assigned_ram`` becomes ``unassigned_destroyed`` and owes TLBI.
- ``assigned_empty`` becomes ``unassigned_empty`` and does not owe TLBI.
- ``assigned_destroyed`` becomes ``unassigned_destroyed`` and does not owe
  TLBI.

After TLBI, fine DATA granules return to DELEGATED in ascending PA order with
cache maintenance. A coarse unit stays PARTIAL while cache maintenance advances
one page at a time. Each drain continuation processes at least one page before
yielding. Only after all pages are maintained does the whole unit become
DELEGATED; no maintained prefix is published separately. The old mapping
refcount on the leaf is dropped only after this drain and marker clearing
are complete.

UNPROT map
==========

UNPROT map maps descriptors outside the |PAR|. The current implementation does
not enforce the descriptor state field for this flavour. Instead, it builds a
constant attribute mask from ``MEMATTR`` and ``S2AP`` flags, using either
direct AP bits or indirect permission indexes according to the Realm S2
context. Each block combines that mask with the descriptor PA and validates the
resulting host NS S2TTE.

The leaf entry must be ``unassigned_ns``. A matching ``assigned_ns`` entry is
idempotent. There is no backing granule transition and no leaf refcount for the
NS memory itself; architectural protection prevents an NS PA from being used as
protected memory at the same time.

UNPROT unmap
============

UNPROT unmap accepts ``assigned_ns`` entries outside the |PAR|. Each freed
entry becomes ``unassigned_ns`` and always owes TLBI because ``assigned_ns`` is
a hardware-valid mapping.

There is no backing granule drain. The sweep takes a transient leaf refcount
for each stamped entry so the leaf remains pinned across any yield in the TLBI
pass. Those transient refcounts are dropped when the drain-pending markers are
cleared.

DEV map
=======

DEV map consumes descriptors whose state is ``RMI_OP_MEM_DELEGATED`` and maps
them inside the |PAR|. It also validates the VDEV granule, verifies that the
VDEV belongs to the target RD, and checks the requested PA spans in the
snapshotted input against the locked VDEV before walking the RTT. Adjacent
VDEV ranges may cover a span. A gap returns ``RMI_ERROR_INPUT``.

An existing device mapping to the requested PA counts as progress after the
backing granule passes the MAPPED state and tracking checks. DEV map preserves
its RIPAS, permissions and leaf reference. A different PA stops the walk at
that entry.

A new mapping requires an ``unassigned_empty`` or ``unassigned_destroyed`` leaf. The
entry is stamped with the SRO handle and drain-pending bit, then each backing
``dev_granule`` is locked in DELEGATED state and transitioned to MAPPED. The
coherency type of the first ``dev_granule`` is recorded, and every later
granule in the block must match it.

The drain yields only with a nonempty fine ``MAPPED`` prefix in the current
block. That prefix prevents tracking transitions until completion or rollback.
A coarse block completes in one step without yielding. If the first lookup
encounters a pending tracking transition, the unused marker and transient
references are cleared; the call returns ``RMI_BLOCKED``, or success for any
earlier completed blocks, without retaining an SRO.

When the block drain completes, the leaf entry is finalized with
``s2tte_create_assigned_dev_unchanged()``. If any backing dev granule cannot be
claimed, or if coherency types differ within the block, already transitioned
dev granules are rolled back to DELEGATED and the marker is cleared.

DEV unmap
=========

DEV unmap uses the common unmap runner but selects the DEV flavour. The sweep
accepts ``assigned_dev_dev``, ``assigned_dev_empty`` and
``assigned_dev_destroyed`` entries at any supported device mapping level. Other
live states produce ``RMI_ERROR_RTT(level)`` when they are encountered as the
first entry of the sweep.

The replacement S2TTE mirrors the DATA RIPAS-style behaviour for device
entries:

- ``assigned_dev_dev`` becomes ``unassigned_destroyed`` and owes TLBI.
- ``assigned_dev_empty`` becomes ``unassigned_empty`` and does not owe TLBI.
- ``assigned_dev_destroyed`` becomes ``unassigned_destroyed`` and does not owe
  TLBI.

After TLBI, every freed fine MAPPED dev granule or owned coarse PARTIAL unit
is transitioned back to DELEGATED in ascending PA order. No data-cache
maintenance is required for device memory,
but the drain still uses the same cooperative yield structure as DATA unmap.
