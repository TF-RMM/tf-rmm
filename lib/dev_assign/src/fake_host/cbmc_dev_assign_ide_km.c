/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <dev_assign_ide.h>
#include <stdbool.h>
#include <tb_common.h>

/* Retained IDE state is outside the supported CBMC entry points. */
void dev_assign_ide_km_init(struct dev_assign_ide_state *state)
{
	(void)state;
	ASSERT(false, "dev_assign_ide_km_init");
}

/* Unreachable IDE operation; pdev_addr identifies ctx's locked PDEV. */
int dev_assign_ide_key_prog(unsigned long ecam_addr, unsigned long rp_id,
			    unsigned long kslot, unsigned long kdir,
			    unsigned long ide_sub_sid,
			    unsigned long ide_sid,
			    struct el3_ifc_rp_ide_key *key,
			    struct el3_ifc_rp_ide_iv *iv,
			    struct dev_assign_ide_ctx *ctx,
			    unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_key_prog");
	return 0;
}

/* Unreachable IDE operation; pdev_addr identifies ctx's locked PDEV. */
int dev_assign_ide_key_set_go(unsigned long ecam_addr, unsigned long rp_id,
			      unsigned long kslot, unsigned long kdir,
			      unsigned long ide_sub_sid,
			      unsigned long ide_sid,
			      struct dev_assign_ide_ctx *ctx,
			      unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_key_set_go");
	return 0;
}

/* Unreachable IDE operation; pdev_addr identifies ctx's locked PDEV. */
int dev_assign_ide_key_set_stop(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid,
				struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_key_set_stop");
	return 0;
}

/* Unreachable IDE operation; pdev_addr identifies ctx's locked PDEV. */
int dev_assign_ide_key_set_poll(unsigned long ecam_addr, unsigned long rp_id,
				unsigned long kslot, unsigned long kdir,
				unsigned long ide_sub_sid,
				unsigned long ide_sid,
				struct dev_assign_ide_ctx *ctx,
				unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_key_set_poll");
	return 0;
}

/* Unreachable IDE operation; pdev_addr identifies ctx's locked PDEV. */
void dev_assign_ide_km_orphan_owner(struct dev_assign_ide_ctx *ctx,
				    unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_km_orphan_owner");
}

/* Reset per-call bookkeeping; the CBMC device model does not submit IDE work. */
void dev_assign_ide_km_begin(struct dev_assign_ide_ctx *ctx)
{
	ctx->polls_remaining = DEV_ASSIGN_IDE_POLL_MAX;
	ctx->collected = false;
	ctx->retried = false;
}

/* No collected IDE responses exist in the CBMC device model. */
bool dev_assign_ide_km_next_completed(unsigned long after_nonce,
				      unsigned long exclude_owner,
				      struct dev_assign_ide_request *request)
{
	return false;
}

/* Delivery to the locked PDEV at pdev_addr is unreachable in the CBMC model. */
bool dev_assign_ide_km_deliver(const struct dev_assign_ide_request *request,
			       struct dev_assign_ide_ctx *ctx,
			       unsigned long pdev_addr)
{
	ASSERT(false, "dev_assign_ide_km_deliver");
	return false;
}

/* No IDE responses exist in the CBMC device model; draining has no effect. */
void dev_assign_ide_km_drain(unsigned long current_owner)
{
	(void)current_owner;
}
