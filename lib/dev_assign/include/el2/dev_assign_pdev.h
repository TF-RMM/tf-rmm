/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_ASSIGN_PDEV_H
#define DEV_ASSIGN_PDEV_H

#include <app_fw_structures.h>
#include <dev_assign_defs.h>
#include <dev_assign_ide.h>
#include <dev_assign_structs.h>
#include <smc-rmi.h>
#include <sro_aux_object.h>
#include <stdbool.h>
#include <stdint.h>
#include <utils_def.h>

struct granule;

/* EL2 PDEV layout shared by runtime handlers and device-assignment app services. */
enum stream_op_state {
	STREAM_OP_STATE_NONE,
	STREAM_OP_STATE_START,
	STREAM_OP_STATE_RP_READY,
	STREAM_OP_STATE_EP_READY,
	STREAM_OP_STATE_RP_CONNECTED
};

/* PCIe device specific details */
struct pcie_dev {
	/* Device identifier */
	uint64_t bdf;

	/* PCIe Segment identifier of the Root Port and endpoint. */
	uint16_t segment_id;

	/* ECAM base address of the PCIe configuration space */
	uint64_t ecam_addr;

	/* Certificate slot identifier */
	uint64_t cert_slot_id;

	/*
	 * Base (inclusive) and top (exclusive) of requester ID range. The
	 * value is in PCI BDF format.
	 */
	unsigned int rid_base;
	unsigned int rid_top;
};

#define PDEV_MAX_VDEVS(vdevs_order)	((1UL << (vdevs_order)) - 1U)
#define RD_MAX_VDEVS(vdevs_order)	(1UL << (vdevs_order))
#define PDEV_VDEV_SLOT_INVALID		((unsigned int)-1)

struct pdev_vdev_range_slot {
	bool active;
	bool quarantined;
	uint32_t num_addr_range;
	/*
	 * PDEV stream type for each PA range. RMI_PDEV_STREAM_TYPE_COUNT
	 * means that RMI_PDEV_STREAM_COMPLETE released that PDEV stream.
	 */
	unsigned char stream_type[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];
	struct rmi_address_range addr_range[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];
};

struct pdev_op {
	/*
	 * Device interface operation that is in progress. RmmPdevOperation
	 * possible values are PDEV_OP_*
	 */
	unsigned long curr;
	/*
	 * if there is an operation in progress (i.e. op != PDEV_OP_NONE), the
	 * type of the stream that the operation is happening on.
	 */
	unsigned char op_stream_type;

	/* state of the current stream op during pdev communicate */
	enum stream_op_state stream_op_state;
};

#define VDEV_RANGE_SLOTS_PER_GRANULE	(GRANULE_SIZE / sizeof(struct pdev_vdev_range_slot))
/* Round up slot_count to full granules, then divide by slots per granule. */
#define PDEV_VDEV_RANGE_AUX_COUNT_FROM_SLOT_COUNT(slot_count) \
	(((slot_count) + VDEV_RANGE_SLOTS_PER_GRANULE - 1U) / \
	 VDEV_RANGE_SLOTS_PER_GRANULE)
#define PDEV_VDEV_RANGE_AUX_COUNT_FROM_ORDER(vdevs_order) \
	PDEV_VDEV_RANGE_AUX_COUNT_FROM_SLOT_COUNT(PDEV_MAX_VDEVS(vdevs_order))

/*
 * PDEV aux granules:
 * idx 0: The granule containing stream objects associated with this ep_pdev
 * idx 1..N: pages storing cached VDEV address ranges, where N depends on the
 * requested max_vdevs_order
 * idx after the range pages: app aux pages
 */
#define PDEV_STREAM_AUX_GRANULE_IDX		U(0)
#define MAX_PDEV_STREAM_AUX_COUNT		1U
#define PDEV_VDEV_RANGES_AUX_GRANULE_IDX					\
		(PDEV_STREAM_AUX_GRANULE_IDX + MAX_PDEV_STREAM_AUX_COUNT)
#define MAX_VDEV_RANGES_AUX_COUNT						\
	PDEV_VDEV_RANGE_AUX_COUNT_FROM_ORDER(MAX_VDEVS_ORDER_PER_PDEV)
COMPILER_ASSERT(MAX_PDEV_APP_AUX_GRANULES ==
	(MAX_PDEV_PARAM_AUX_GRANULES -
	 (PDEV_VDEV_RANGES_AUX_GRANULE_IDX + MAX_VDEV_RANGES_AUX_COUNT)));

/*
 * PDEV object. Represents a communication channel between the RMM and a
 * physical device, for example a PCIe device.
 */
/* NOLINTNEXTLINE(clang-analyzer-optin.performance.Padding) as fields are in logical order */
struct pdev {
	/* Common header for PARTIAL_SRO lookup; protected by the object lock. */
	struct sro_aux_object sro;

	/* Pointer to this granule */
	struct granule *g_pdev;

	/* State of this PDEV. RmmPdevState */
	unsigned long rmi_state;

	/* Flags provided by the Host during PDEV creation. RmiPdevFlags */
	unsigned long rmi_flags;

	/* Number of VDEVs associated with this PDEV */
	uint32_t num_vdevs;
	uint32_t max_num_vdevs;

	/* Number and addresses of PDEV app auxiliary granules */
	struct granule *g_app_aux[MAX_PDEV_APP_AUX_GRANULES];
	unsigned int num_app_aux;

	/* The aux granules holding the VDEV ranges associated with this PDEV */
	struct granule *g_vdevs_ranges_aux[MAX_VDEV_RANGES_AUX_COUNT];

	/*
	 * Algorithm used to generate device digests. This value is returned to
	 * Realm as part of RDEV_GET_INFO call
	 */
	uint8_t rmi_hash_algo;

	/* Digest of VCA (Version, Capabilities, Algorithm)*/
	struct dev_obj_digest vca_digest;

	/*
	 * Digest of device certificate. This digest is calculated when RMM
	 * fetches device certificate. The content of the certificate is cached
	 * by NS host.
	 */
	struct dev_obj_digest cert_digest;

	/*
	 * Digest of the public key set by PDEV_SET_PUBKEY (the key data
	 * followed by the key metadata). This value is returned to Realm as
	 * part of VDEV_GET_INFO call.
	 */
	struct dev_obj_digest pubkey_digest;

	/* Device communication state. RmmDevCommState */
	unsigned int dev_comm_state;

	struct pdev_op op;

	/*
	 * The number of streams that are associated with this pdev. (i.e.
	 * there is a stream operation in progress on this pdev or there is a
	 * stream in state PDEV_STREAM_CONNECTED where one of the pdevs is this
	 * object). This can be used to prevent pdev_destroy while a stream
	 * is associated with this pdev.
	 */
	unsigned long associated_stream_count;
	/*
	 * The granule containing the streams of the endpoint participating in
	 * this stream. Set when op changes from PDEV_OP_NONE to something else.
	 */
	struct granule *g_stream_aux;

	/* The associated device */
	struct pcie_dev dev;

	/* Pending IDE request and cached completion. */
	struct dev_assign_ide_ctx ide_km;

	/* DA app cfg */
	struct app_data_cfg da_app_data;
	/* Owner of pending DA app work or its stream handshake; NULL when available. */
	struct granule *da_app_owner;
};
COMPILER_ASSERT(offsetof(struct pdev, sro) == 0U);
COMPILER_ASSERT(sizeof(struct pdev) <= GRANULE_SIZE);

#endif /* DEV_ASSIGN_PDEV_H */
