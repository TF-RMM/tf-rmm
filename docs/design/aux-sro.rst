.. SPDX-License-Identifier: BSD-3-Clause
.. SPDX-FileCopyrightText: Copyright TF-RMM Contributors.

Object-bound SROs with AUX storage
==================================

A Stateful RMM Operation (SRO) can span several Host calls. RD, REC and endpoint PDEV
creation and destruction retain all operation state in the
owning object. The framework needs no global SRO pool entry and reserves no
AUX granules for its own storage. Donated AUX pages serve the live object.

Where state lives
-----------------

Every owner starts with ``struct sro_aux_object``. It embeds the binding,
shared protocol and address-list metadata. The owner granule reference, AUX
phase, accepted AUX addresses, transfer counts, terminal result and bounded
descriptor array are direct members of this common header. All operation
state remains available before donation and after reclaim.

Struct relationships
~~~~~~~~~~~~~~~~~~~~

The UML diagram shows composition and the descriptor pointer used by the
address-list view. Member names appear only where they explain a relationship;
unrelated struct fields are omitted. Each common header belongs to exactly
one of the three owner types.

.. figure:: diagrams/aux_sro_structs.drawio.png
   :align: center
   :width: 100%
   :alt: UML composition of RD, REC or PDEV with one AUX SRO header containing its binding, protocol, address list and bounded descriptor array, with a pointer to owner granule metadata.

   Filled diamonds identify embedded members. The address-list pointer refers
   to the descriptor array embedded alongside its metadata in the common header.

.. list-table:: Embedded records
   :header-rows: 1

   * - Struct
     - Responsibility
   * - ``sro_object``
     - Owner binding; ``handle_plus_one`` is zero when idle.
   * - ``sro_protocol``
     - RESERVED/SEALED state, initiating and expected calls, cancellation,
       transfer request and pending Host-copy result.
   * - ``sro_aux_object``
     - Common header containing binding, protocol, owner granule reference,
       lifecycle and transfer state, address-list metadata and descriptor storage.
   * - ``addr_list``
     - List type, cursors, capacity and a view of descriptor storage.

``lib/sro/include/sro_object.h`` defines the binding and protocol;
``lib/sro/include/sro_aux_object.h`` defines the common AUX header.
``lib/addr_list/include/addr_list.h`` defines the address-list view.

``sro_protocol`` remains a separate type because AUX owners, Object-bound
PSMMU records and global pool contexts share the same Host-call validation,
cancellation, transfer limits and reclaim-copy retry handling. The AUX lifecycle
and transfer fields have the same lifetime and are held directly in the header.
Creation parameters are validated and saved in the owner's normal fields;
the framework retains no Host parameter address or duplicate owner PA.

The descriptor capacity is ``MAX_SRO_AUX_GRANULES``. The current value is 72
for the largest supported endpoint PDEV. Each accepted nonempty descriptor
describes at least one 4 KiB granule. A valid AUX donation needs no more
descriptors than the required number of AUX granules.

The Host can supply up to 512 descriptor slots within one Non-secure granule.
The internal AUX buffer holds at most 72 descriptors. An empty slot has a
block count of zero (``CNT = 0``).

If the Host supplies more slots than the buffer can hold, RMM reads up to
eight slots per batch. It skips empty slots and stores the other descriptors
without changing their bits. RMM checks these copies before it accepts any
granule from the donation.

For example, a 512-slot Host list can have valid descriptors only in slots
0 and 511. RMM stores these two descriptors in its internal buffer::

    Host list (512 slots): [A, empty, ..., empty, B]
    Internal buffer:      [A, B]

RMM rejects the donation if the list has more than 72 nonempty descriptors,
a stored descriptor is invalid, or a Host read fails. It accepts no granules
from that call on these errors.

.. _aux-sro-per-cpu-references:

Per-CPU references
~~~~~~~~~~~~~~~~~~

During an RMI call, ``cpu_sro_ctx[cpu]`` holds temporary pointers to the mapped
owner and its embedded protocol. Its implementation type,
``sro_cpu_ctx_ref``, is defined privately in ``lib/sro/src/sro_context.c``.

.. figure:: diagrams/aux_sro_storage.drawio.png
   :align: center
   :width: 100%
   :alt: Temporary CPU references point to the mapped flat AUX owner record and its embedded protocol.

   ``aux_object`` points to the common owner header. ``protocol`` points to
   the protocol member inside that header.

The owner is mapped in ``SLOT_SRO_OBJECT``. Object callbacks may also map it
in their normal slot, such as ``SLOT_REC``, without disturbing the SRO mapping.
Each CPU uses the same slot VA but maps the owner separately. Yield clears
the address-list descriptor pointer and unmaps the owner. After resume, list
access sets the pointer again. Its value is the same when the same owner is
mapped in the same slot.

Exactly one owner pointer is non-NULL in an attached CPU reference:
``aux_object`` for an AUX operation, ``smmu_object`` for an Object-bound PSMMU
operation, or ``ctx`` for a global pool operation. Yield and completion clear
the attachment. Saved operation state remains in its owner.

.. list-table:: AUX accessors
   :header-rows: 1

   * - Accessor
     - Returns
   * - ``my_sro_aux_object()``
     - The mapped common header
   * - ``my_sro_protocol()``
     - Its embedded protocol
   * - ``sro_ctx_addr_list()``
     - The list view rebound to the embedded descriptor array

PSMMU activation, deactivation and L2 stream table operations also store all
their state in a boot-allocated record; see :doc:`psmmu-sro`. Global pool
operations retain ``struct sro_context``. Those users supply full
512-descriptor storage to the same address-list API. ``my_sro_ctx()`` remains
valid only for pool operations.

Creating an object
------------------

The initial RMI handler copies and validates Host parameters, saves accepted
configuration in the owner and reserves resources needed across yields.
Initial failures return directly. While holding the owner lock,
``sro_aux_begin()`` checks for an unfinished SRO. If one exists, it rejects
the new operation. Otherwise, it maps the owner and sets the current CPU's
context pointers. ``sro_aux_init_create()`` initializes the complete
embedded continuation and requests only the AUX pages required by
the object.

.. figure:: diagrams/aux_sro_create_setup.drawio.png
   :align: center
   :width: 100%
   :alt: Validate and save parameters, initialize embedded state, donate AUX pages if needed, then continue creation and publish or roll back.

   Common create-handler pattern. All operation state is already in the owner.

Donation validates the complete supplied list before acquiring granules
in Host order. An input error on the first donor returns zero progress and
permits retry or cancellation. Other first-donor errors initiate rollback.
A later donor error preserves the accepted prefix and requests the remaining
pages. Creation never rereads the Host's original parameters.

After the last donation, cancellation is disabled and ``RMI_OP_CONTINUE``
invokes the object's create callback. It rechecks mutable parent/device state
as necessary, initializes donated storage and completes publication.

``sro_aux_object.phase`` selects DONATE, CREATE, RECLAIM or COMPLETE. The independent
protocol state is RESERVED during a call, SEALED between calls, and FREE after
terminal completion.

.. figure:: diagrams/aux_sro_phases.drawio.png
   :align: center
   :width: 100%
   :alt: Donation leads to creation; cancellation, destruction and failure lead through reclaim when pages exist, then completion. Zero-AUX operations skip memory transfers.

   State machine for object creation, destruction and rollback.

Yielding and resuming on another CPU
------------------------------------

.. figure:: diagrams/aux_sro_handoff.drawio.png
   :align: center
   :width: 100%
   :alt: CPU 0 updates owner-resident state, seals and unmaps it; CPU 1 validates and maps the same owner to resume.

   Only the owner stores the operation across calls.

``sro_aux_yield()`` seals the protocol under the object lock, clears the list's
mapped pointer, detaches the CPU and unmaps the owner before unlocking it.
``sro_aux_resume()`` locks and maps a PARTIAL_SRO owner, validates its binding,
owner identity, command and SEALED state, then claims it as RESERVED. The owner
stays mapped while handlers drop its lock to acquire other granule locks.
RESERVED excludes competing continuations and prevents owner reuse.

The Host uses a 64-bit handle to resume the operation. It must return the
handle unchanged. For AUX operations, the handle identifies the owner granule
and object type:

.. code-block:: text

    +------+--------------------+----------+--------+
    |  63  |       62:12        |   11:3   |  2:0   |
    +------+--------------------+----------+--------+
    |  1   |  Owner PA[62:12]   |    0     |  Type  |
    +------+--------------------+----------+--------+

* Bit 63 identifies an Object-bound operation. Global pool handles have this
  bit clear.
* Bits 62:12 contain the owner physical address (PA) in its original bit
  positions. The owner is aligned to 4 KiB, so PA bits 11:0 are always zero.
* Bits 11:3 are reserved and must be zero.
* Bits 2:0 identify the object type: 1 for RD, 2 for REC, and 3 for endpoint PDEV.

For example, a REC owner at PA ``0x12345000`` gives the handle
``0x8000000012345002``. RMM extracts the owner PA by clearing bit 63 and
bits 11:0.

Before mapping the owner, RMM checks the handle format and supported type,
then locks the granule in ``PARTIAL_SRO`` state. This state guarantees RMM
ownership and a common SRO header at the start of the granule. RMM checks
the saved binding, owner, command and SEALED state before it uses the
object-specific callbacks.

.. note::

   ``PARTIAL_SRO`` is needed because generic ``PARTIAL`` does not guarantee
   RMM ownership. A ``PARTIAL`` granule can still be Non-secure during a
   Physical Address Space (PAS) transition. Its contents cannot be trusted
   as SRO state. RMM rejects this state before mapping the granule.

Returning memory and retrying Host copies
-----------------------------------------

Destruction, failed creation and cancellation keep the owner in PARTIAL_SRO
until terminal continuation. The accepted AUX addresses and output descriptors
remain embedded in the owner while pages return to DELEGATED.

The reclaim wrapper saves output descriptors in the owner until it copies
them to the Host. If the copy fails, RMM returns ``RMI_ERROR_INPUT`` and
reports zero descriptors copied. If the retry buffer cannot hold all saved
descriptors, RMM copies those that fit and keeps the rest for later calls.

The retry uses descriptors stored in the owner. It does not access the
returned AUX pages, so the Host can reuse those pages before the copy
succeeds. The Host can also retry on another CPU.

.. figure:: diagrams/aux_sro_reclaim_retry.drawio.png
   :align: center
   :width: 100%
   :alt: AUX pages return to DELEGATED while the owner retains descriptors. Failed Host copies retry from the owner even after page reuse and CPU migration.

   The owner remains available until all pending output and final CONTINUE finish.

Returning the final AUX page advances the lifecycle to COMPLETE. The protocol
still requires RECLAIM while output remains pending. Only after that output
has drained does ``RMI_OP_CONTINUE`` return the saved result, release parent
reservations and return the owner to DELEGATED. Zero-page rollback and
zero-AUX destruction request CONTINUE immediately.

Cancelling creation
-------------------

Creation advertises ``RMI_OP_CAN_CANCEL`` while requesting AUX donations.
Cancellation with no accepted pages requests final CONTINUE immediately;
otherwise it returns accepted pages through RECLAIM first. The final result is
``RMI_SUCCESS``. Success in COMPLETE means completed cancellation; success in
CREATE publishes the object. Cancellation is unavailable after all requested
AUX pages arrive and during reclaim.

Object layouts and parent lifetimes
-----------------------------------

.. list-table:: Live-object AUX requirements
   :header-rows: 1

   * - Object
     - AUX pages
     - Retained parents
   * - RD
     - Nine runtime pages
     - None
   * - REC
     - Sixteen runtime pages
     - RD granule reference
   * - Endpoint PDEV
     - Stream, cached range and app pages, up to 72; :doc:`pdev_aux_granules`
     - None

REC operations increment the RD's ``num_rec_sros`` counter under
its lock. Realm activation is blocked while it is nonzero. Reservations remain
until terminal release, including after every AUX page has been reclaimed.

Realm termination can proceed while child SROs are incomplete, provided no
REC is running. It sets the Realm state to ``REALM_ZOMBIE``. The pending REC operation holds an RD reference until it finishes. If termination occurs during REC creation, the
create continuation detects the changed Realm state and starts reclaim.

Tradeoffs and firmware layout
-----------------------------

Each owner granule stores all SRO state, including the bounded descriptor
array. The array capacity follows the largest supported adapter, so smaller
owners reserve the same descriptor space. Increasing adapter limits requires
rechecking all owner size assertions. Large sparse Host inputs require
bounded copying and compaction.

An AArch64 FVP Release build with a 4 KiB granule and the current 72-page
capacity gives these owner sizes:

.. list-table:: Owner storage
   :header-rows: 1

   * - Owner
     - Struct bytes
     - Remaining granule bytes
   * - RD
     - 2,160
     - 1,936
   * - REC
     - 3,264
     - 832
   * - PDEV
     - 2,880
     - 1,216

The common header occupies 1,304 bytes, including its 576-byte descriptor
array. These sizes depend on the build configuration. Compile-time size
assertions check that each owner fits within one granule.

Library and adapter boundary
----------------------------

``lib/sro`` owns handle/protocol validation, CPU attachment, bounded list
storage, donation, rollback and reclaim. Runtime registers immutable
``sro_aux_layout`` entries at primary boot, including after activation. The
library stores no runtime callback pointers in persistent objects.

Each adapter supplies its handle type, create/destroy commands, AUX state,
create continuation and terminal release. It owns configuration validation,
live AUX initialization and resource/parent lifetimes. Only AUX addresses,
counts, phase and data needed across calls are retained in the common header.
