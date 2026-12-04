.. SPDX-License-Identifier: BSD-3-Clause
.. SPDX-FileCopyrightText: Copyright TF-RMM Contributors.

PSMMU Object-bound SROs
===========================

``RMI_PSMMU_ACTIVATE``, ``RMI_PSMMU_DEACTIVATE``, ``RMI_PSMMU_ST_L2_CREATE``
and ``RMI_PSMMU_ST_L2_DESTROY`` share one Object-bound SRO in the PSMMU's
``struct smmuv3_dev``. Its ``struct sro_smmu_object`` holds the
handle binding, protocol, continuation, ``addr_list`` metadata and full
512-descriptor storage. These operations allocate no global pool entry. Each
CPU retains only a pointer to the record while executing an RMI call.

The records are allocated at boot; the driver allocation is rounded up to
enough granules for all configured devices. The EL3 compatibility memory budget
includes these records, with compile-time checks that the private layouts fit
its reservation bound. They remain mapped throughout the driver's lifetime,
including while the Host reclaims donated memory or resumes on another CPU.

Struct relationships
--------------------

The complete Object-bound record is embedded in the device. The UML class
diagram shows embedded state and the continuation's device pointer.
Member names appear on the relationships; unrelated fields are omitted.

.. figure:: diagrams/psmmu_sro_structs.drawio.png
   :align: center
   :width: 100%
   :alt: UML class diagram showing composition of the PSMMU SRO binding, protocol, continuation, three hardware range records and address list, with the continuation's pointer to its device.

   Filled diamonds mark embedded members; directed associations mark
   pointers. ``smmu_range`` contains three embedded range records.

The PNG embeds editable draw.io classes and connectors.

``binding`` and ``protocol`` use the same types as the AUX framework
described in :doc:`aux-sro`. ``binding.handle_plus_one`` identifies the
unfinished operation; ``protocol`` holds its RESERVED/SEALED state,
initiating command, expected Host call, cancellation permission and transfer
and retry state.

``sro_smmu_ctx`` retains the device pointer ``smmu_ptr``, continuation
selector ``cb_id``, current ``range_idx``, requested and transferred counts,
and terminal error. Each ``sro_smmu_range`` describes the requested granule
count, contiguity requirement and base PA of one hardware range. The three
ranges are the L1 stream table, command queue and event queue. The embedded
``addr_list`` retains list cursors and a pointer to the 512-descriptor
``range_desc`` array embedded alongside it. The accessor rebinds that view
before use.

During a call, the library attaches the device record using the temporary
references described in :ref:`aux-sro-per-cpu-references`.
``my_sro_protocol()`` selects the embedded protocol, ``sro_ctx_smmu()``
selects ``sro_smmu_object.ctx``, and ``sro_ctx_addr_list()`` selects its
embedded list. Yield and completion detach the CPU pointers;
the boot-allocated device record remains mapped and retains the saved state.

``lib/smmuv3/include/smmuv3_sro.h`` defines these SRO records;
``lib/smmuv3/src/smmuv3_priv.h`` defines the enclosing device.

Handles and serialization
-------------------------

An Object-bound handle contains a tag, the PSMMU type and the Non-secure SMMU
base PA supplied at boot. Lookup resolves that PA through the registered device
list before accessing the record. Host-provided addresses are never dereferenced.
Under the PSMMU lock, lookup checks the device state, stored handle, device
identity, initiating command and SEALED state before claiming the record as
RESERVED.

.. code-block:: text

   Host handle -> registered PSMMU -> lock -> validate binding -> claim record

Beginning an operation checks the Object-bound record and device state, saves
validated activation parameters and initializes the protocol under the same lock.
Activation and deactivation set the device state to BUSY. L2 operations keep
the device ACTIVE. A new PSMMU SRO returns ``RMI_BUSY`` while
the record is RESERVED, or ``RMI_BLOCKED`` while it is SEALED. Invalid commands
and competing claims leave the existing operation intact.

Yield seals the record and clears the per-CPU reference under the PSMMU lock.
Terminal release clears the binding and publishes the final device state under
that lock. Activation becomes ACTIVE on success and INACTIVE after rollback.
Deactivation becomes INACTIVE on success; rejection because L2 tables still
exist restores ACTIVE and releases the binding. L2 operations leave the device
ACTIVE after success, failure or cancellation.

Unfinished PSMMU operations share ``sro_object_count`` in ``struct glob_data``
with the AUX framework. This persistent count participates in RMM deactivation
quiescence and survives firmware activation; it does not allocate a global pool
entry. The SRO library updates the count atomically. Donation and reclaim retain
the granule locking rules in :doc:`locking`.

Donation and reclaim
--------------------

Activation retains the existing donation protocol for the L1 stream table,
command queue and event queue. These ranges contain hardware structures;
they do not back the SRO payload. No SRO storage pages or extra donations
are required. PSMMU operations keep their donation and reclaim engine,
separate from :doc:`aux-sro`.

Failed activation returns previously donated ranges before reporting its
terminal error. Deactivation disables the device before returning its ranges.
Reclaim descriptors remain in the Object-bound address list until the Host has
received them. A failed Host copy, or a small output buffer, can be retried
after the returned granules have been reused. The binding remains held until
the final ``RMI_OP_CONTINUE``.

Activation advertises ``RMI_OP_CAN_CANCEL`` while any donation is pending.
Cancellation reclaims all accepted ranges before a final ``RMI_OP_CONTINUE``
returns ``RMI_SUCCESS`` and leaves the PSMMU INACTIVE. With no ranges donated,
cancellation requests that final continuation immediately. The PSMMU stays
BUSY until then, and reclaim retries retain the same ownership rules as failed
activation. After the last donation, cancellation is rejected. Terminal release
checks the completed stage as well as the result, so successful cancellation
cannot publish ACTIVE.

L2 stream tables
----------------

``RMI_PSMMU_ST_L2_CREATE`` and ``RMI_PSMMU_ST_L2_DESTROY`` store their SID,
continuation and address list in the PSMMU's Object-bound SRO. The binding
allows only one unfinished SRO per PSMMU, including activation and
deactivation. Operations on different PSMMUs can proceed independently.
Driver locking protects L2 table insertion and removal while the device
remains ACTIVE.

L2 creation can likewise be cancelled while its donation is pending. Its single
granule must be donated in full, so cancellation occurs before any donation is
accepted. The final continuation clears the SRO binding and leaves the
device ACTIVE. It does not register an L2 table.
