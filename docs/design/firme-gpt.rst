.. SPDX-License-Identifier: BSD-3-Clause
.. SPDX-FileCopyrightText: Copyright TF-RMM Contributors.

L1 Granule Protection Table management
======================================

One level 0 (L0) entry in the Granule Protection Table (GPT) covers one
Protected Address Range (PAR). The Host can query the state of a PAR through
the RMM. On platforms that support Host-managed L1 tables, the Host can also
supply memory for a table or reclaim that memory when EL3 removes the table.

GPT geometry at boot
--------------------

At boot, the RMM queries the FIRME GM service. Feature register 0 identifies
the calls that EL3 supports. Feature register 1 gives the GPT geometry.

For compatibility with older EL3 firmware, the RMM uses configured values
if register 1 is absent, the PAR size or address width encoding is reserved,
or the physical granule size differs from 4 KiB.

* ``RMM_EL3_COMPAT_L0GPTSZ`` sets the PAR size. The default is 1 GiB.
* ``RMM_EL3_COMPAT_PPS`` sets the protected address width. The default is
  48 bits.

``RMI_FEATURES`` reports the selected PAR size and protected address width.
When the RMM uses compatibility values, it assumes that EL3 has already set
up the tables for memory that Realms can use.

Query a range
-------------

The Host can always call ``RMI_GPT_INFO``. The Host supplies the base and top
of a nonempty range. Both addresses must align to a PAR boundary. The top is
exclusive.

If EL3 supplies valid geometry and supports ``GPT_INFO``, the RMM queries EL3.
The result gives the state at the base and the end of the range for which
EL3 reports that state. Otherwise, the RMM uses the boot memory map and
reports one PAR. It reports ``RMI_GPT_PAR_PLAT`` if the map lists RAM or
device memory anywhere in that PAR. This includes memory after a gap.
If the PAR contains neither, the RMM reports ``RMI_GPT_PAR_RESERVED``.

In both cases, the Host can use the returned end as the base of the next
query.

Create or destroy an L1 table
-----------------------------

The Host can call ``RMI_GPT_L1_CREATE`` or ``RMI_GPT_L1_DESTROY`` before
granule tracking starts. Both commands require valid EL3 geometry. EL3
must also support ``GPT_INFO``, ``L1_GPT_CREATE``, and ``L1_GPT_DESTROY``.
If any requirement is missing, the RMM assumes that EL3 has already created
all L1 GPTs the platform needs. The Host therefore has no need to create or
destroy tables on this platform. For either command, the RMM returns
``RMI_ERROR_GLOBAL`` for a valid target in this case.

If EL3 supplies valid geometry and supports all three calls, the RMM queries
EL3 for the state of the target PAR. CREATE requires a Host-managed L0 block.
DESTROY requires a Host-managed L1 table.

Both commands use a stateful RMI operation (SRO). The Host receives a handle
only if the initial call returns ``RMI_INCOMPLETE``. The result tells the Host
which call to make next with that handle.

Donation and creation
~~~~~~~~~~~~~~~~~~~~~

#. The Host calls ``RMI_GPT_L1_CREATE`` with the base of the target PAR. The
   RMM requests one contiguous block of undelegated memory for the L1 table.
   Each byte of the table describes two 4 KiB granules. A 1 GiB PAR needs
   a 128 KiB table. A 16 GiB PAR needs a 2 MiB table.
#. The Host calls ``RMI_OP_MEM_DONATE`` with a block of conventional DRAM.
   The base must align to the table size. The RMM checks the entire range
   against the boot memory map, including any adjacent banks it spans.
   This check uses the memory category and works before tracking starts.
#. The RMM calls FIRME ``L1_GPT_CREATE`` with the target and the backing
   address. EL3 checks that each granule belongs to the Non-secure physical
   address space (PAS). If any granule fails this check, EL3 returns
   ``DENIED``.
#. If EL3 returns ``SUCCESS`` or ``INCOMPLETE``, DONATE reports the full
   granule count. The Host must call ``RMI_OP_CONTINUE`` and can no longer
   cancel. EL3 can still be moving granules to the Root PAS. If EL3 needs
   to resume, the RMM passes the same target and zero as the backing
   address. Once EL3 installs the table, CONTINUE returns ``RMI_SUCCESS``
   and the RMM releases the handle.

The backing memory can belong to a different PAR. If that donor PAR needs
its own L1 table, the RMM reports a level 0 GPT error with the donor PAR
base. The Host can create the donor table and start a new CREATE for the
original target.

Destruction and reclaim
~~~~~~~~~~~~~~~~~~~~~~~

#. The Host calls ``RMI_GPT_L1_DESTROY`` with the base of the target PAR.
   The RMM calls FIRME ``L1_GPT_DESTROY`` during this initial call.
#. If EL3 returns ``INCOMPLETE``, the Host calls ``RMI_OP_CONTINUE``. The
   RMM calls EL3 again with the same target. Only ``SUCCESS`` supplies a
   valid backing address. By then EL3 has removed the table
   and cleared its memory.
#. The RMM requests ``RMI_OP_MEM_RECLAIM``. The Host calls RECLAIM to obtain
   the descriptor for the backing memory. The RMM copies the descriptor to
   the Host. EL3 has already changed the PAS. If the copy fails, the Host
   can retry RECLAIM with the same handle.
#. After RECLAIM succeeds, the Host can reuse the memory. The Host calls
   ``RMI_OP_CONTINUE`` once more to get the final result and release the
   handle.

Errors and SRO handle lifetime
------------------------------

On ``RMI_BUSY``, the Host retries the call that returned it. The table shows
which handle to use and what happens if EL3 returns a terminal error.

.. list-table::
   :header-rows: 1
   :widths: 22 31 47

   * - Host call
     - On ``RMI_BUSY``
     - On a terminal error from EL3
   * - Initial CREATE or DESTROY
     - Repeat the initial call. The Host has no handle.
     - The RMM returns the error. The Host has no handle.
   * - DONATE for CREATE
     - Retry DONATE with the same handle. The Host keeps all the memory.
     - DONATE reports zero granules and requests CONTINUE. CONTINUE returns
       the saved error and releases the handle.
   * - CONTINUE for an interrupted CREATE
     - Retry CONTINUE with the same handle. The Host has already donated the memory.
     - The RMM requests RECLAIM for the full donation. After RECLAIM, the
       final CONTINUE returns the saved error and releases the handle.
   * - CONTINUE for an interrupted DESTROY
     - Retry CONTINUE with the same handle.
     - CONTINUE returns the error and releases the handle.

If DONATE returns ``RMI_ERROR_INPUT`` while the RMM checks the offer, the
Host can correct the offer and retry DONATE with the same handle. If EL3
returns ``DENIED`` on an interrupted CREATE, EL3 first completes its rollback.
The RMM then requests RECLAIM. The Host receives ``RMI_ERROR_INPUT`` on the
final CONTINUE.

The RMM translates terminal results from FIRME CREATE and DESTROY as follows.

.. list-table::
   :header-rows: 1
   :widths: 33 32 35

   * - EL3 result
     - CREATE result
     - DESTROY result
   * - ``OP_CONFLICT`` or ``NO_MEMORY``
     - ``RMI_BLOCKED``
     - ``RMI_BLOCKED``
   * - ``INVALID_PARAMETERS``
     - ``RMI_ERROR_INPUT``
     - ``RMI_ERROR_INPUT``
   * - ``DENIED``
     - ``RMI_ERROR_INPUT``
     - ``RMI_ERROR_GPT``, level 1, target PAR
   * - ``NOT_FOUND``
     - ``RMI_ERROR_GPT``, level 0, donor PAR
     - ``RMI_ERROR_GPT``, level 0, target PAR
   * - ``ALREADY_EXISTS``
     - ``RMI_ERROR_GPT``, level 0, target PAR
     - Unexpected result
   * - ``NOT_SUPPORTED``
     - ``RMI_ERROR_NOT_SUPPORTED``
     - ``RMI_ERROR_NOT_SUPPORTED``

When the Host receives ``RMI_BLOCKED``, the operation has ended. The Host
can retry the original CREATE or DESTROY. If EL3 returns an unexpected
result, the RMM logs the error and calls ``panic()``.

Concurrent requests
-------------------

Each SRO handle records its own result. The Host coordinates reuse of
memory across donation, reclaim, and delegation. EL3 decides which requests
can change the GPT.

Two DESTROY handles in RMM can refer to the same PAR. EL3 identifies the
operation by the target PAR, so either call can complete it. The RMM
requests RECLAIM on the handle that receives the backing address. If EL3
returns ``NOT_FOUND`` on the other handle, the RMM reports a level 0 GPT
error for the target and releases that handle.

An interrupted DESTROY can have moved some pages to the Non-secure PAS.
EL3 must reserve the entire backing range until DESTROY succeeds and
returns its address. During this time, EL3 must return ``OP_CONFLICT`` for a
CREATE that offers any part of that range, even for a different target PAR.
A CREATE for a different PAR can proceed with separate backing. This design
requires EL3 to protect the backing across targets. FIRME specifies
exclusion for the same target.

In this example, B holds the table for PAR A. The Host has also started a
CREATE for PAR C. It offers B for C while EL3 is still removing A's table.

.. code-block:: text

   Host                           RMM                          EL3
     |-- DESTROY(A) --------------->|-- DESTROY(A) ------------->|
     |<-- INCOMPLETE, continue -----|<-- INCOMPLETE -------------| holds B
     |                              |                            |
     |-- DONATE(B for C) ---------->|-- CREATE(C, B) ----------->|
     |<-- INCOMPLETE, 0 consumed ---|<-- OP_CONFLICT ------------| holds B
     |-- CONTINUE(C) -------------->|                            |
     |<-- BLOCKED ------------------| releases C's handle        |
     |                              |                            |
     |-- CONTINUE(A) -------------->|-- DESTROY(A) ------------->|
     |<-- INCOMPLETE, reclaim ------|<-- SUCCESS, backing B -----|
     |-- RECLAIM(A) --------------->|                            |
     |<-- descriptor for B ---------|                            |
     |-- CONTINUE(A) -------------->|                            |
     |<-- SUCCESS ------------------| releases A's handle        |
