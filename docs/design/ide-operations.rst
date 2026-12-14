.. SPDX-License-Identifier: BSD-3-Clause
.. SPDX-FileCopyrightText: Copyright TF-RMM Contributors.

.. _ide_operations:

IDE operations
==============

This document describes PCIe Integrity and Data Encryption (IDE) setup, key
refresh and teardown in the device-assignment implementation. It covers the
endpoint IDE Key Management (IDE-KM) protocol, Root Port programming through
EL3, and the lifetime of operations that span multiple Host calls. The FIRME
path follows DEN0149, Firmware Interfaces for Realm Management Extension
(FIRME), version 1.0 ALP4. Chapter 4 defines the asynchronous interface, and
chapter 8 defines the IDE key management ABIs.

RMM tracks two lifetimes separately. The device-assignment app keeps its
command progress on a suspended EL0 stack. The EL2 device-assignment library
keeps an entry for each operation that EL3 firmware accepts asynchronously.
An app abort ends the first lifetime. RMM tracks accepted EL3 firmware work until
a later poll returns a terminal result.

The following describes the current implementation, including retention across
RMM Live Firmware Activation and the remaining limitations.

Participants and interfaces
---------------------------

.. list-table:: Responsibilities
   :header-rows: 1
   :widths: 25 75

   * - Participant
     - Responsibility
   * - Host
     - Drives the PDEV stream operation through RMI calls, transports endpoint
       SPDM messages over DOE, and calls communication again after a wait.
   * - RMM runtime, EL2
     - Validates PDEV state, serializes access to the app, maps its auxiliary
       granules and advances the Root Port/endpoint stream handshake. Releases
       communication locks, then tries to deliver one cached IDE response.
   * - Device-assignment app, EL0
     - Generates keys and sequences endpoint and Root Port operations. Uses
       libspdm for endpoint IDE-KM and app services for Root Port operations.
   * - Device-assignment library, EL2
     - For asynchronous interfaces, reserves operation entries with response
       storage, assigns Handles and polls the owner's request. Collects other
       responses during IDE waits. Delivers cached responses under PDEV locks.
   * - RMM EL3 interface library
     - Selects FIRME or the legacy interface behind common submission and
       polling APIs. Encodes arguments, translates status and reports whether
       the interface supports asynchronous work.
   * - EL3 firmware
     - Programs the Root Port and reports immediate completion, a retryable
       submission, or an accepted operation that requires polling.

An endpoint PDEV owns one device-assignment app instance. Its auxiliary
granules provide the storage. PDEV commands and commands for associated VDEVs
share this instance. Root Port PDEVs participate in the stream handshake but
do not run their own device-assignment app. See :doc:`pdev_aux_granules` and
:doc:`el0-app` for the storage and isolation model.

The Root Port app services are ``APP_SERVICE_RP_IDE_KEY_PROGRAM``,
``APP_SERVICE_RP_IDE_KEY_SET_GO``, ``APP_SERVICE_RP_IDE_KEY_SET_STOP`` and
``APP_SERVICE_RP_IDE_KEY_SET_POLL``. They translate app arguments into EL3
interface calls and convert RMM error codes to the app's negative errno values.

Asynchronous response model
---------------------------

The figure models EL3 storage as one FIFO or a FIFO per ECAM.
EL3 exchanges IDE work and results with HES, which interacts with the Root
Ports. A poll can select a ready response by ECAM and Keyset ID, even if an
older response remains in EL3.

.. figure:: diagrams/ide-response-model.drawio.png
   :align: center
   :alt: All PDEVs and ECAMs share one RMM request and response array.
         EL3 has conceptual FIFOs and exchanges work and results with HES.
         HES interacts with the Root Ports. A poll retrieves C's ready
         response before A's older response. RMM saves C's result in its
         existing entry, then delivers it to C's PDEV.

   Conceptual EL3 queues and the shared RMM array. Both A and C have ready
   responses, but RMM selects C first. The EL3 firmware can use a different
   internal queue layout.

All PDEVs and ECAMs share one RMM array. IDE submission, polling and response
delivery access this array as the Host drives communication. An accepted
request and its collected result use the same entry. Collection releases the
EL3 slot. Delivery copies the result into the owner's PDEV, then releases the
RMM entry.

Why RMM tracks asynchronous IDE work
------------------------------------

A completed request can occupy an EL3 slot until RMM collects its response.
If the Host stops calls to PDEV A, A's response can block PDEV B.
RMM lets B's IDE wait path collect A's response and save it for A.
This releases EL3 firmware capacity. RMM does not resume A's app to collect the
response.

Three design choices make this safe:

* Reserve request and response storage before submission, so collection never
  needs another allocation or the owner's PDEV lock.
* Separate collection from delivery. Collection releases EL3 capacity.
  Delivery copies the result into its PDEV and releases RMM queue capacity.
* Track accepted work with a unique nonce until completion, including after
  app abort. Preserve the queue and nonce sequence across LFA.

Fixed budgets bound each communication call. Progress still requires Host
calls and terminal EL3 firmware responses. Delivery also needs an available
PDEV lock. Legacy RMM-EL3 IDE SMCs bypass this mechanism.

Stream handshake and app ownership
----------------------------------

Connect, key refresh and disconnect use the same stream handshake. The Host
drives communication for both PDEVs:

#. The Root Port side advances the stream from ``START`` to ``RP_READY``.
#. The endpoint side runs the corresponding IDE app command.
#. When that command completes, the endpoint publishes ``EP_READY`` and waits
   for the Root Port side to advance to ``RP_CONNECTED``.
#. Both sides complete their communication and the stream completion path
   commits the stream state.

``STREAM_WAIT`` tells the Host that progress depends on the other PDEV.
``DEV_ASSIGN_STATUS_COMM_BLOCKED_NO_APP_YIELD`` represents a blocked handshake
without a suspended app stack. By contrast, a wait for EL3 firmware or an
endpoint message exchange suspends the app at ``el0_app_yield()`` and sets
``APP_EXIT_SVC_YIELD_FLAG``. The next communication call resumes that stack.

``pd->da_app_owner`` identifies the PDEV or VDEV granule whose communication
owns the instance. RMM keeps this ownership while the app is suspended or the
stream handshake remains blocked. Ownership continues after the app command
returns if the handshake still blocks progress. A different owner's
communication returns ``RMI_BUSY``. A new stream connect rejects an app that
already has an owner.

RMM prevents VDEV destruction while the VDEV owns pending app work.
These checks prevent a second command from replacing the first command's
stack, shared parameters or SPDM context.

The PDEV granule lock serializes app execution, Root Port service calls and
abort. VDEV communication also holds the relevant VDEV lock. RMM releases
these locks before it returns to the Host. The owner field protects the
suspended operation while the Host runs. See :doc:`locking` for the general
lock ordering rules.

Setup, refresh and teardown
---------------------------

Setup initializes access to the RME Designated Vendor-Specific Extended
Capability (DVSEC), locks the stream, sends an endpoint ``IDE_KM_QUERY``, and
uses key slot K0.
Refresh requires IDE support and a locked stream, and selects the other slot:
K0 becomes K1, and K1 becomes K0. Both then use the sequence below.

.. figure:: diagrams/ide-programming.drawio.png
   :align: center
   :alt: Setup and refresh program endpoint keys, then Root Port keys.
         They activate receive keys on both ports, then transmit keys on both
         ports. Finally, they commit the selected slot.

   Successful setup or refresh. Each phase completes before the next starts.
   PR, NPR and CPL are the three substreams: posted requests, non-posted
   requests and completions. RX and TX identify the key-direction selectors used
   by the app's IDE-KM calls.

The app generates one RX and one TX key buffer for the programming phase.
For each substream, it programs endpoint RX then TX. After all endpoint
substreams complete, it programs Root Port RX then TX for each substream.
The app stack keeps the same buffers through all transport and EL3 firmware
waits.
A retry of a busy submission does not generate new keys or restart completed
phases. The app erases both buffers with ``mbedtls_platform_zeroize()`` on every
exit from the programming function, including random-number failure and abort.

GO runs for all endpoint RX substreams, all Root Port RX substreams, all
endpoint TX substreams, and finally all Root Port TX substreams. Only after
all these operations succeed does the app update ``info->ide_kslot_cur``.
Successful setup also sets ``info->ide_active``. The slot update marks
software completion. It does not make earlier hardware updates atomic.
A failure can leave partially programmed or activated hardware.

Teardown uses the current slot and the following order:

#. Endpoint TX STOP for each substream, then Root Port TX STOP.
#. Endpoint RX STOP for each substream, then Root Port RX STOP.
#. DVSEC stream unlock, then DVSEC deinitialization.

Within each direction, a failed STOP ends that direction's helper. An ordinary
TX failure still allows the helper to attempt the RX phase and DVSEC cleanup.
The teardown helper keeps the first error. An error resume during TX skips
the RX phase and goes directly to DVSEC cleanup. RMM keeps any accepted EL3
operation for recovery.

The outer ``dev_assign_cmd_ide_disconnect()`` logs teardown errors and returns
app success. This return does not confirm that every hardware STOP succeeded.

EL3 firmware submission and polling
-----------------------------------

FIRME separates retryable submissions from work that EL3 already accepted.
The app submits each Root Port PROGRAM, GO or STOP operation through a service
call. Its poll service returns a cached result if one exists. Otherwise, it
directly polls its own request. The service returns each terminal result once.
Retryable waits also trigger bounded collection of other requests.

.. list-table:: Status handling
   :header-rows: 1
   :widths: 16 21 63

   * - Call
     - FIRME result
     - Action
   * - Submit
     - ``SUCCESS``
     - Continue to the next IDE step. Do not poll.
   * - Submit
     - ``BUSY``
     - Collect and retry the rejected submission once. If still busy, yield.
       Host reschedules have no cumulative retry limit.
   * - Submit
     - ``INCOMPLETE``
     - Keep the accepted operation. Run bounded collection if this call did
       not yet attempt it, then poll immediately. Yield only if the result is
       still unavailable. Do not resubmit the operation.
   * - Submit
     - Other error
     - Fail the current IDE step. This includes an active keyset conflict.
   * - Poll
     - ``SUCCESS``
     - Verify the returned Handle and cache the result in its queue entry.
       The owner reads the result, or RMM delivers it to the owner's PDEV.
       Discard orphan results.
   * - Poll
     - ``BUSY`` or ``INCOMPLETE``
     - Keep the request pending. A direct owner poll can trigger one collection
       pass before the app yields. A collection poll cannot start another pass.
   * - Poll
     - Other result
     - Cache the failure for its owner, or discard it and free the entry
       for an orphan. For example, ``ABORTED`` reports EL3 firmware failure and
       ``DENIED`` reports no pending operation.

For submission, ``INCOMPLETE`` becomes ``E_RMM_IN_PROGRESS`` in EL2 and
``-EINPROGRESS`` in the app. ``BUSY`` becomes ``E_RMM_BUSY`` and ``-EBUSY``.
For EL3 firmware polls, both statuses keep the request pending. After an
accepted submission, the app polls immediately. It yields on poll results
``-EBUSY`` and ``-EINPROGRESS``.
When the Host reschedules the PDEV with ``RMI_PDEV_COMMUNICATE``, the app
resumes and calls its poll service again. This repeats until the service
returns a terminal result.

A full RMM queue also returns ``BUSY`` and follows the same collection/retry
path, even when RMM cannot issue a submission SMC.

A submission conflict becomes ``E_RMM_OP_CONFLICT`` in EL2 and ``-EALREADY``
in the app. The rejected command does not enter the submission retry or
polling paths.

.. figure:: diagrams/ide-async-operation.drawio.png
   :align: center
   :alt: Host communication starts an app operation. EL2 reserves an entry,
         EL3 accepts it as incomplete, and bounded collection can poll EL3.
         The app immediately calls its poll service, which reads a cached
         result or polls its pending request in EL3 if budget remains and no
         concurrent poll holds it. If the result is unavailable, the app
         yields and repeats the poll service on reschedule. Bounded collection
         can poll other requests in EL3. Each communication permits at most
         three EL3 poll queries and one collection pass.

   One accepted Root Port operation whose response is still pending at the
   first yield. Both owner polling and bounded collection can query EL3 within
   the shared budget. The app submits the operation only once.

For busy submissions and busy or incomplete polls, ``rmm_ide_op_delay()``
yields with only ``RMI_DEV_COMM_EXIT_FLAGS_RSP_WAIT_BIT`` set in
``struct rmi_dev_comm_exit``. EL2 returns ``RMI_SUCCESS`` through the ordinary
app-yield path, retaining the app owner and suspended stack. The wait is exposed
on the endpoint PDEV even though the pending work is in EL3 firmware. Returning
success with all exit flags clear would instead mean communication is complete
under rule DMDBXD.

The Host keeps calling ``RMI_PDEV_COMMUNICATE`` with status
``RMI_DEV_COMM_ENTER_STATUS_NONE``. On resume the app
clears the wait flag before continuing or returning. Its suspended stack keeps
the current substream, key slot and local keys.
On resume, each Root Port helper rebuilds the shared service parameters
because other uses of the shared page can overwrite them. Endpoint IDE-KM
exchanges use the existing libspdm transport yield/resume path.

If FIRME IDE support is unavailable, the EL3 interface library uses the legacy
Root Port SMCs. It converts the legacy retry result ``E_RMM_AGAIN`` to
``E_RMM_BUSY`` so the app retries submission. Legacy calls are synchronous:
the device-assignment library bypasses request tracking and passes a zero
Handle. The EL3 interface asserts this internal caller precondition. Legacy
polling returns ``E_RMM_NOTSUP`` and does not issue an SMC. Only FIRME supports
accepted asynchronous work and polling.

Operation identity and tracking
-------------------------------

The device-assignment library uses the nonzero ``MAX_CONCURRENT_OP_CNT``
advertised in bits [15:0] of FIRME IDE feature register 1 as its queue capacity.
If this count is zero or unavailable, the library uses the Boot Manifest's
total Root Port count multiplied by eight. Both capacities are capped to the
entries that fit after the retained-state header in one page.
EL3 can still return ``BUSY`` because its advertised limit is shared across
FIRME instances and other resource limits can apply.
Pending requests and completed responses share these entries.

Each entry contains a state, orphan flag, result and four identifiers:

.. list-table:: Entry identity
   :header-rows: 1
   :widths: 22 78

   * - Field
     - Meaning
   * - ``owner_id``
     - The endpoint PDEV's physical granule address, supplied to the app as
       ``dev_handle``. It remains stable across remapping and CPU migration.
   * - ``ecam_addr``
     - Root Complex ECAM base, which defines the FIRME Keyset ID namespace.
   * - ``keyset_id``
     - Encodes segment, Root Port, stream, substream, direction and key slot.
       The current callers supply segment zero.
   * - ``handle``
     - A nonzero value allocated for this submission and passed to EL3.
       It also serves as the request nonce and always increases without wrap
       across RMM activations. A submission try-lock preserves
       nonce order across concurrent submission SMCs.

The runtime derives the queue's owner identifier from ``pd->g_pdev`` and
passes it explicitly to the IDE library. Each queue entry stores this
identifier. The embedded IDE context holds only request and completion state.
This identifier differs from ``pd->da_app_owner``, which identifies the PDEV
or VDEV communication that currently owns the shared app instance.

Conflict detection uses ``(ecam_addr, keyset_id)`` across all non-free
entries, including orphans. This prevents a new command from reusing a keyset
while RMM still tracks earlier accepted work.

.. figure:: diagrams/ide-operation-states.drawio.png
   :align: center
   :alt: FREE becomes SUBMITTING, then PENDING for an accepted operation.
         A caller reserves PENDING as POLLING during an EL3 call. A terminal
         result becomes COMPLETED until the owner reads it or RMM delivers it.
         RMM discards orphan results. BUSY and INCOMPLETE restore PENDING.

   EL2 queue-entry states. An orphan flag marks work with no owner, whether
   its entry is PENDING or POLLING. Abort frees a completed entry immediately.
   A poll keeps its reservation until the EL3 call returns.

.. _ide_key_management_completion:

IDE progress through PDEV communication
---------------------------------------

The Host starts connect, key refresh or disconnect, then calls
``RMI_PDEV_COMMUNICATE`` for the participating PDEVs to advance the operation.
Each call makes bounded progress and returns any work or wait required from
the Host. Its IDE services share a budget of at most **three EL3 poll queries**.
This budget covers the caller's own request and collection of other requests.
The budget resets on the next communication call:

#. **Start or resume the operation.** RMM validates the communication and its
   ownership, then advances the stream handshake. When the Root Port is ready,
   the endpoint PDEV starts its IDE app command or resumes its suspended app.
   If the other PDEV must progress first, RMM reports a stream wait.

#. **Run the next IDE steps.** The app sequences endpoint messages and Root
   Port programming. An endpoint exchange returns a message for the Host to
   transport. A Root Port operation goes through EL3. Immediate success lets
   the app continue. RMM tracks accepted asynchronous work.

#. **Check outstanding EL3 firmware work.** The poll service first returns any
   saved result. Otherwise, it queries the caller's own pending request from
   EL3 before it collects other requests. This query requires available budget
   and no poll reservation by another caller.
   On completion, the app continues to its next IDE step.

   The app never resubmits an accepted request. It can retry a submission
   rejected as busy.

#. **Collect responses during an IDE wait.** A busy or incomplete
   submission or owner poll can trigger **one collection pass per call**.
   Collection gives priority to older pending work on the caller's own ECAM.
   If these queries do not complete a request, the final available query tries
   the oldest pending request on another ECAM before further local work. This
   prevents local incomplete requests from hiding an older response that blocks
   a shared EL3 FIFO. Collection also visits other ECAMs when local work runs
   out. After an owner poll, collection excludes that request. One owner query
   leaves at most two collection queries, within the same three-query budget.

   Collection stops after **one terminal response**, or earlier if the budget
   or eligible requests run out. It saves the response for its owner, or
   discards it if orphaned. This releases EL3 capacity without a call to that
   app. RMM can then retry a busy submission once within the current call.

#. **Return progress to the Host.** If work remains, RMM keeps the operation
   active and reports the required message exchange, EL3 firmware delay or
   stream wait. The next communication resumes that work. Once the app and stream
   handshake finish, communication completes. Errors unwind the app.
   RMM keeps any accepted EL3 firmware work for later cleanup.

#. **Deliver a saved response before exit.** RMM releases communication locks
   and mappings, then tries to copy **at most one cached response** into another
   PDEV. It skips unavailable owners. This frees RMM queue capacity without an
   EL3 poll or a call to the destination app. That app reads the result once
   when the Host next resumes it.

Collection runs only from IDE submission and polling paths. Communication
exit only delivers responses that RMM already collected. This shares recovery
work across active callers, but does not guarantee fairness between ECAMs.

Abort and error unwinding
-------------------------

An abort resumes the suspended command with
``RMI_DEV_COMM_ENTER_STATUS_ERROR``. This lets the command return through
its existing error paths, erase local keys and release app resources. It does
not restart the command or discard its stack while that stack owns resources.

.. figure:: diagrams/ide-abort-recovery.drawio.png
   :align: center
   :alt: PDEV abort resumes the owning app with an error header until it
         unwinds, then detaches accepted EL3 work as an orphan. A later
         IDE wait collects and discards its result in the normal collection
         order.

   Abort while EL3 firmware work is pending, followed by successful orphan
   collection. EL3 firmware can continue its work throughout app unwinding.

The explicit ``RMI_PDEV_ABORT`` path performs these steps under the PDEV lock:

#. ``dev_abort_app_if_owner()`` checks ownership and maps the app auxiliary
   granules. It does not resume an app owned by a different communication.
#. ``dev_assign_abort_app_operation()`` maps the shared page. Before each
   resume it clears only the ``rmi_dev_comm_enter`` header and sets its status
   to ``ERROR``. It allows at most 16 error resumes because cleanup can itself
   yield for another SPDM exchange.
#. The app reads the error header and returns through its failure paths.
   ``copy_enter_args_from_shared()`` preserves private operation parameters
   on error. It does not interpret the remaining, possibly stale exit-layout
   bytes as new input parameters. The FIRME wait helper also reads only
   the entry header and returns ``-ECANCELED``.
#. Once the app fully unwinds, EL2 clears its ownership and marks its queue
   entry orphaned. EL2 frees a completed entry but tracks pending or polling
   work as an orphan. It then makes communication idle and puts the PDEV in
   ``ERROR``. Stream operations keep ``STREAM_COMPLETE`` bookkeeping for the
   stream completion path.

If the bounded unwind fails, abort returns ``RMI_ERROR_DEVICE`` and keeps app
ownership and pending entries. The Host can then resume the app or retry
abort. The abort helper also succeeds immediately if the app returned earlier.
Stream handshake ownership can continue after the app returns.

An error supplied through PDEV communication, or failure to copy communication
output to the Host, also requires lifetime cleanup. After the app unwinds,
the runtime marks accepted work as orphaned, then permits removal of the
failed PDEV operation. A failed copyout first attempts to unwind a suspended
app. If an error leaves the app suspended, communication remains active so
the Host can request abort.

An app abort does not cancel EL3 firmware work. RMM issues no EL3 cancel request,
and successful abort does not undo earlier hardware changes. Orphan entries
keep the ECAM address, Keyset ID and Handle needed to collect the EL3 firmware
result independently of the app.

RMM Live Firmware Activation
----------------------------

``struct glob_data`` keeps the PA, VA and allocation size of separate
``struct dev_assign_ide_state`` storage. ``struct dev_assign_ide_state`` holds
the next Handle and queue length in a header, followed by a fixed-size array of
``struct ide_km_op`` entries. Cold boot allocates one page and sets the queue
length to the number of usable entries.

LFA keeps the original allocation and queue length,
even if feature rediscovery reports a different concurrency limit.
The new image reuses this storage through ``glob_data_get_ide_state()`` and
binds its IDE tracker with ``dev_assign_ide_km_init()`` before RMI entry.

Before activation, the old image must be quiescent with no EL3 call in
progress. Queue entries can be FREE, PENDING or COMPLETED at activation.
All SUBMITTING and POLLING reservations must end before activation.
The queue and submission locks are per-image state and start unlocked in the
replacement image. The retained table contains physical owner addresses and
scalar request identities, with no pointers into the old image.

On the next PDEV communication, the app framework refreshes mappings and
resumes the suspended DA app with its saved execution context.

Implementation map
------------------

.. list-table:: Main source files
   :header-rows: 1
   :widths: 55 45

   * - Source
     - Responsibility
   * - ``app/device_assignment/el0_app/src/dev_assign_ide_cmds.c``
     - IDE sequencing, Root Port retry/poll loops and key lifetime.
   * - ``app/device_assignment/el0_app/src/dev_assign_el0_app.c``
     - App dispatch and communication header/parameter handling.
   * - ``app/device_assignment/rmm_stub/src/dev_assign_app_stub.c``
     - App entry, resumption and bounded error unwinding.
   * - ``lib/app_fw/include/<arch>/app_fw_structures.h``
     - Shared app framework types and assembly offsets, with no app-service
       dependency.
   * - ``lib/dev_assign/include/el2/dev_assign_pdev.h``
     - PDEV layout shared by runtime handlers and EL2 app services.
   * - ``lib/dev_assign/include/dev_assign_structs.h``
     - Device assignment types shared by EL0 and EL2.
   * - ``app/common/rmm_svc/src/app_services.c``
     - EL0 Root Port service handlers and PDEV context lookup.
   * - ``lib/rmm_el3_ifc/src/rmm_el3_rp_ide_km.c``
     - Interface selection, asynchronous capability, argument encoding and
       status translation behind common submission and polling APIs.
   * - ``lib/dev_assign/src/dev_assign_ide_km.c``
     - Operation entries, nonces, retries, collection
       and bounded response delivery using PDEV try-locks.
   * - ``lib/glob_data`` and ``lib/dev_assign/include/dev_assign_ide_state.h``
     - Retained request table and Handle sequence, initialized only on cold
       boot.
   * - ``runtime/rmi/pdev.c`` and ``runtime/rmi/pdev_comm.c``
     - App ownership, stream handshake, communication completion and abort.
