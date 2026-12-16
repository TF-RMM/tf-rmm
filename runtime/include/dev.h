/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef DEV_H
#define DEV_H

#include <arch.h>
#include <arch_features.h>
#include <dev_assign_pdev.h>
#include <dev_assign_structs.h>
#include <granule.h>
#include <sizes.h>
#include <smc-rmi.h>
#include <utils_def.h>

/*
 * Represents the state of communication between an RMM device object and a
 * device. The device object could be PDEV or VDEV.
 */
#define DEV_COMM_ACTIVE			U(0)
#define DEV_COMM_ERROR			U(1)
#define DEV_COMM_IDLE			U(2)
#define DEV_COMM_PENDING		U(3)

/* Represents operation being performed by a VDEV. RmmVdevOperation */
#define VDEV_OP_GET_MEAS			U(0)
#define VDEV_OP_GET_REPORT			U(1)
#define VDEV_OP_INIT				U(2)
#define VDEV_OP_LOCK				U(4)
#define VDEV_OP_NONE				U(5)
#define VDEV_OP_START				U(6)
#define VDEV_OP_UNLOCK				U(7)

/* Represents operation performed on a PDEV. RmmPdevOperation */
#define PDEV_OP_CONNECT				U(0)
#define PDEV_OP_DISCONNECT			U(1)
#define PDEV_OP_KEY_PURGE			U(2)
#define PDEV_OP_KEY_REFRESH			U(3)
#define PDEV_OP_NONE				U(4)
#define PDEV_OP_STOP				U(5)
#define PDEV_OP_STREAM_ABORTED			U(6)
#define PDEV_OP_STREAM_COMPLETE			U(7)

/* Represents the state of a PDEV stream. RmmPdevStreamState */
#define PDEV_STREAM_CONNECTED			U(0)
#define PDEV_STREAM_CONNECTING			U(1)
#define PDEV_STREAM_DISCONNECTED		U(2)
#define PDEV_STREAM_DISCONNECTING		U(3)
#define PDEV_STREAM_KEY_PURGING			U(4)
#define PDEV_STREAM_KEY_REFRESHING		U(5)

/* The following macros return RmiPdevCategory */
#define PDEV_CATEGORY_FROM_FLAGS(flags)		(EXTRACT(RMI_PDEV_FLAGS_CATEGORY, flags))
#define PDEV_CATEGORY(pd_ptr)			(PDEV_CATEGORY_FROM_FLAGS((pd_ptr)->rmi_flags))

/* A PDEV Stream object. */
struct pdev_stream {
	unsigned long pd1_addr;
	unsigned long pd2_addr;
	unsigned long state; /* RmmPdevStreamState */
	enum stream_op_state op_state;
	unsigned long ide_sid;
	unsigned long refresh_count;
	unsigned long purge_count;
	unsigned long num_addr_range;
	struct rmi_address_range addr_range[RMI_PDEV_STREAM_ADDR_RANGE_CNT];
	bool taken;
};

struct vdev_freshness {
	uint64_t lock_seq;
	uint64_t meas_seq;
	uint64_t report_seq;
};

/*
 * VDEV object. Represents the binding between a device function and a Realm. For
 * example, a VDEV can represent a physical function of a PCIe device or a
 * virtual function of a multi-function PCIe device. Every VDEV is associated
 * with one PDEV.
 */
struct vdev {

	/* The Realm to which this device is assigned */
	struct granule *g_rd;

	/* The PDEV to which this VDEV belongs */
	struct granule *g_pdev;

	/*
	 * For a PCIe device this is the routing identifier of the virtual
	 * endpoint.
	 */
	uint64_t id;

	/* TDI identifier */
	uint64_t tdi_id;

	/* State of this VDEV. RmmVdevState */
	uint32_t rmi_state;

	/* State of the VDEV communication. RmmDevCommState */
	uint32_t comm_state;

	/* DMA state */
	uint32_t dma_state;

	/* StreamId */
	uint32_t sid;

	/* SMMU index */
	uint32_t smmu_idx;

	/*
	 * Digest of device measurements and interface report. This digest is
	 * calculated when RMM fetches these objects. The content of these device
	 * objects are cached by NS host.
	 */
	struct dev_obj_digest meas_digest;
	struct dev_obj_digest ifc_report_digest;

	struct vdev_freshness freshness;

	/*
	 * Device interface operation that is in progress. RmmVdevOperation
	 * possible values are VDEV_OP_*
	 */
	unsigned long op;

	/*
	 * The parameters passed from Realm for the device operation. There can
	 * be only one pending device operation.
	 */
	union {
		/*
		 * RMI_VDEV_GET_MEASUREMENTS(rd, call sets this meas_params. 'op'
		 * must be VDEV_OP_GET_MEAS
		 */
		struct dev_meas_params meas_params;

		/*
		 * RMI_VDEV_{LOCK/START/GET_INTERFACE_REPORT} call set this
		 * parameter
		 */
		struct dev_tdisp_params tdisp_params;
	} op_params;

	/* Nonce updated as part of lock interface and used in start interface */
	uint8_t start_interface_nonce[RDEV_START_INTERFACE_NONCE_SIZE];

	/* Device address ranges */
	unsigned long num_addr_range;
	struct rmi_address_range addr_range[RMI_VDEV_PARAMS_ADDR_RANGE_MAX];
	uint32_t pdev_slot;

};
COMPILER_ASSERT(sizeof(struct vdev) <= GRANULE_SIZE);

struct rd;
struct rsi_vdev_info;

/* Fill the Realm ABI structure while the caller holds the PDEV and VDEV locks. */
void vdev_get_info(const struct pdev *pd, const struct vdev *vd, struct rsi_vdev_info *vdev_info);

/*
 * Look up, lock and map a VDEV while the caller holds g_rd locked and rd
 * mapped. Any other held locks must precede VDEV in the granule lock order.
 * RD auxiliary slots and SLOT_VDEV must be available.
 *
 * On success, return 0 with *g_vdev locked and *vd mapped in SLOT_VDEV.
 * The caller must unmap *vd and unlock *g_vdev. The RD lock is not released.
 * On failure, return -ENOENT for an absent ID or -EINVAL for an invalid VDEV;
 * both outputs are NULL and no additional locks or mappings are retained.
 */
int vdev_find_lock_map(struct granule *g_rd, struct rd *rd,
		       unsigned long vdev_id, struct granule **g_vdev,
		       struct vdev **vd);

unsigned long dev_communicate(struct pdev *pd, struct vdev *vd,
			      struct granule *g_vdev,
			      unsigned long dev_comm_data_addr);
int dev_abort_app_if_owner(struct pdev *pd, struct granule *owner);
void pdev_release_vdev_ranges(struct pdev *pd, unsigned char stream_type);
struct pdev_stream *pdev_stream_granules_lock_map(struct granule *g_streams,
						  unsigned char stream_type);
struct pdev_stream (*pdev_streams_granules_lock_map(struct granule *g_streams))
	[RMI_PDEV_STREAM_TYPE_COUNT];
void pdev_stream_granules_unmap_unlock(struct granule *g_streams,
				       struct pdev_stream *stream,
				       unsigned char stream_type);
void pdev_streams_granules_unmap_unlock(
	struct granule *g_streams,
	struct pdev_stream (*streams)[RMI_PDEV_STREAM_TYPE_COUNT]);
void pdev_create_continue_ep(unsigned long fid, struct smc_result *res);
void sro_pdev_release(bool created);
#endif /* DEV_H */
