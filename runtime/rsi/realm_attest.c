/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <buffer.h>
#include <debug.h>
#include <glob_data.h>
#include <granule.h>
#include <measurement.h>
#include <mec.h>
#include <realm.h>
#include <rsi-handler.h>
#include <smc-rsi.h>
#include <smc.h>
#include <string.h>
#include <utils_def.h>

#define MAX_EXTENDED_SIZE	(64U)
#define MAX_MEASUREMENT_WORDS	(MAX_MEASUREMENT_SIZE / sizeof(unsigned long))

/*
 * EL3 signing allows a polling CPU to enter another REC's attestation app.
 * Protect each call from shared-page mapping through unmapping. Release the
 * app lock before polling EL3 or acquiring another REC's granule lock.
 */
static inline void lock_attest_app(struct rec *rec)
{
	if (ATTEST_EL3_TOKEN_SIGN != 0) {
		spinlock_acquire(&rec->attest_app_lock);
	}
}

static inline void unlock_attest_app(struct rec *rec)
{
	if (ATTEST_EL3_TOKEN_SIGN != 0) {
		spinlock_release(&rec->attest_app_lock);
	}
}

/*
 * Continue streaming a token while the caller holds the REC execution
 * reference and maps its AUX pages. Report app failures as RSI_ERROR_UNKNOWN
 * through @res.
 */
static void attest_token_continue_write_state(struct rec *rec,
					      struct rsi_result *res)
{
	void *realm_att_token = NULL;
	struct rec_plane *plane = rec_active_plane(rec);
	unsigned long realm_att_token_ipa = plane->regs[1];
	unsigned long offset = plane->regs[2];
	unsigned long size = plane->regs[3];
	struct rec_attest_data *attest_data = rec->aux_data.attest_data;
	enum attest_token_err_t ret;
	struct granule *llt = NULL;
	bool bytes_remaining;

	if (!realm_mem_lock_map(rec, realm_att_token_ipa, &realm_att_token, &llt, res)) {
		/* In case of failure res is updated */
		return;
	}

	assert((realm_att_token != NULL) && (llt != NULL));

	/* If size of buffer is 0, then return early. */
	if (size == 0UL) {
		res->smc_res.x[0] = RSI_INCOMPLETE;
		goto out_unmap;
	}

	lock_attest_app(rec);
	ret = attest_get_cca_token(
				&rec->attest_app_data,
				realm_att_token + offset,
				&size,
				&bytes_remaining);
	unlock_attest_app(rec);

	if (ret != ATTEST_TOKEN_ERR_SUCCESS) {
		res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
		goto out_unmap;
	}

	if (bytes_remaining) {
		res->smc_res.x[0] = RSI_INCOMPLETE;
	} else {
		res->smc_res.x[0] = RSI_SUCCESS;
		/*
		 * Token creation is complete, reset realm token length and
		 * challenge flag
		 */
		attest_data->rmm_realm_token_len = 0;
		attest_data->rmm_cca_token_challenge_set = false;
	}

	res->smc_res.x[1] = size;

out_unmap:
	/* Unmap realm granule */
	buffer_unmap(realm_att_token);

	/* Unlock last level page table */
	granule_unlock(llt);
}

/*
 * Start a token operation with the saved challenge, discarding prior progress.
 * The caller owns the REC, maps its AUX pages, and supplies @token_buf_size.
 * Return true after successful app initialization and measurement capture,
 * or false on an app failure.
 */
static bool realm_attest_token_init(struct rec *rec,
					unsigned long *token_buf_size)
{
	struct rd *rd;
	struct rec_attest_data *attest_data;
	enum attest_token_err_t ret;

	assert(rec != NULL);

	attest_data = rec->aux_data.attest_data;

	/* Reset rmm_cca_token_challenge_set flag */
	attest_data->rmm_cca_token_challenge_set = false;

	/* Initialize length fields in attestation data */
	attest_data->rmm_realm_token_len = 0;

	/*
	 * Calling RSI_ATTESTATION_TOKEN_INIT any time aborts any ongoing
	 * operation.
	 */
	lock_attest_app(rec);
	ret = attest_token_sign_ctx_init(&rec->attest_app_data,
						tr_granule_addr(rec->g_rec));
	unlock_attest_app(rec);
	if (ret != ATTEST_TOKEN_ERR_SUCCESS) {
		ERROR("Failed to initialize attestation token context.\n");
		return false;
	}

	/*
	 * rd lock is acquired so that measurement cannot be updated
	 * simultaneously by another rec
	 */
	granule_lock(rec->realm_info.g_rd, GRANULE_STATE_RD);
	rd = buffer_granule_map(rec->realm_info.g_rd, SLOT_RD);
	assert(rd != NULL);

	lock_attest_app(rec);
	ret = attest_realm_token_create(&rec->attest_app_data,
			     rd->algorithm, rd->measurement,
			     mec_is_realm_mecid_s2_pvt(),
			     &(rd->realm_instance_id[0]),
			     &(rd->rpv[0]),
			     (const void *)attest_data->rmm_cca_token_challenge);
	unlock_attest_app(rec);

	buffer_unmap(rd);
	granule_unlock(rec->realm_info.g_rd);

	if (ret != ATTEST_TOKEN_ERR_SUCCESS) {
		ERROR("Realm token creation failed.\n");
		return false;
	}

	*token_buf_size = ATTEST_TOKEN_MAX_SIZE;

	/* Record the firmware sequence only after successful initialization. */
	attest_data->fw_img_sequence = glob_data_get_fw_img_sequence();

	/* Update rmm_cca_token_challenge_set flag */
	attest_data->rmm_cca_token_challenge_set = true;

	return true;
}

void handle_rsi_attest_token_init(struct rec *rec, struct rsi_result *res)
{
	struct rec_attest_data *attest_data;
	struct rec_plane *plane;

	assert(rec != NULL);

	/* RSI calls can only be issued by Plane 0 */
	plane = rec_plane_0(rec);
	assert(rec_is_plane_0_active(rec));

	attest_data = rec->aux_data.attest_data;

	(void)memcpy((void *)attest_data->rmm_cca_token_challenge,
		(const void *)&plane->regs[1],
		ATTEST_CHALLENGE_SIZE);

	res->action = UPDATE_REC_RETURN_TO_REALM;
	if (realm_attest_token_init(rec, &res->smc_res.x[1])) {
		res->smc_res.x[0] = RSI_SUCCESS;
	} else {
		res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
	}
}

/*
 * Return 'false' if no IRQ is pending,
 * return 'true' if there is an IRQ pending, and need to return to Host.
 */
static bool check_pending_irq(void)
{
	return (read_isr_el1() != 0UL);
}

/*
 * Deliver an EL3 token-signing response while keeping its REC alive. The
 * caller holds a reference on @curr_rec; acquire the target REC lock if it
 * differs. Return zero on delivery or if the target has gone, and -EPERM if
 * writing the response fails.
 */
static __unused int write_response_to_rec(struct rec *curr_rec,
				uintptr_t resp_granule)
{
	struct granule *rec_granule = NULL;
	struct rec *rec = NULL;
	struct app_data_cfg *attest_app_data;
	bool unmap_unlock_needed = false;
	int ret = 0;

	/*
	 * Check if the granule is the same as the current REC. If it is, the current
	 * code path is guaranteed to have a reference on the REC and the REC
	 * cannot be deleted. It also means that the REC is mapped at the usual
	 * SLOT_REC, so we can avoid locking and mapping the REC and the AUX
	 * granules.
	 */
	if (resp_granule != tr_granule_addr(curr_rec->g_rec)) {
		unsigned long lookup_ret;

		lookup_ret = tr_find_lock_granule(resp_granule, GRANULE_SIZE,
					   GRANULE_STATE_REC, &rec_granule);
		if (lookup_ret != RMI_SUCCESS) {
			/*
			 * REC must have been destroyed, drop the response.
			 */
			VERBOSE("REC granule %lx not found\n", resp_granule);
			return 0;
		}

		rec = buffer_granule_map(rec_granule, SLOT_EL3_TOKEN_SIGN_REC);
		assert(rec != NULL);

		unmap_unlock_needed = true;
	} else {
		rec = curr_rec;
	}
	attest_app_data = &(rec->attest_app_data);

	lock_attest_app(rec);
	if (attest_el3_token_write_response_to_ctx(attest_app_data, resp_granule) != 0) {
		ret = -EPERM;
	}
	unlock_attest_app(rec);

	if (unmap_unlock_needed) {
		buffer_unmap(rec);
		granule_unlock(rec_granule);
	}

	return ret;
}

/*
 * Continue token generation or copying while the caller holds the REC
 * execution reference and maps its AUX pages. Report status through @res and
 * IRQ exits through @rec_exit. A firmware-generation mismatch requires a fresh
 * INIT and returns RSI_ERROR_UNKNOWN, as do unexpected signing failures.
 */
void handle_rsi_attest_token_continue(struct rec *rec,
				      struct rmi_rec_exit *rec_exit,
				      struct rsi_result *res)
{
	struct rec_attest_data *attest_data;
	unsigned long realm_buf_ipa, offset, size;
	struct rec_plane *plane;

	assert(rec != NULL);
	assert(rec_exit != NULL);

	attest_data = rec->aux_data.attest_data;
	res->action = UPDATE_REC_RETURN_TO_REALM;

	/* RSI calls can only be issued by Plane 0 */
	plane = rec_plane_0(rec);
	assert(rec_is_plane_0_active(rec));

	realm_buf_ipa = plane->regs[1];
	offset = plane->regs[2];
	size = plane->regs[3];

	if (!GRANULE_ALIGNED(realm_buf_ipa) ||
	    (offset >= GRANULE_SIZE) ||
	   ((offset + size) > GRANULE_SIZE) ||
	   ((offset + size) < offset)) {
		res->smc_res.x[0] = RSI_ERROR_INPUT;
		return;
	}

	if (!addr_in_rec_par(rec, realm_buf_ipa)) {
		res->smc_res.x[0] = RSI_ERROR_INPUT;
		return;
	}

	if (!attest_data->rmm_cca_token_challenge_set) {
		/*
		 * RSI_ATTEST_TOKEN_INIT must have set the challenge before
		 * continuing token generation.
		 */
		res->smc_res.x[0] = RSI_ERROR_STATE;
		return;
	}

	if (attest_data->fw_img_sequence != glob_data_get_fw_img_sequence()) {
		/*
		 * A streamed token cannot resume after the app's LFA reset.
		 * Require a fresh INIT regardless of progress. Leave the token
		 * sequence stale so subsequent CONTINUE calls fail too, even if
		 * another app call has refreshed the app-instance sequence.
		 */
		res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
		return;
	}

	/* Sign the token */
	while (attest_data->rmm_realm_token_len == 0U) {
		enum attest_token_err_t ret;

		lock_attest_app(rec);
		ret = attest_realm_token_sign(&rec->attest_app_data,
					&(attest_data->rmm_realm_token_len));
		unlock_attest_app(rec);

		if ((ret != ATTEST_TOKEN_ERR_COSE_SIGN_IN_PROGRESS) &&
		    (ret != ATTEST_TOKEN_ERR_SUCCESS)) {
			/* An invalid app state here is also an internal failure. */
			ERROR("Realm token signing failed.\n");
			res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
			return;
		}

		res->smc_res.x[0] = RSI_INCOMPLETE;

		/*
		 * Return to RSI handler function after each iteration
		 * to check is there anything else to do (pending IRQ)
		 * or next signing iteration can be executed.
		 */
		if (check_pending_irq()) {
			res->action = UPDATE_REC_EXIT_TO_HOST;
			rec_exit->exit_reason = RMI_EXIT_IRQ;
			return;
		}

#if ATTEST_EL3_TOKEN_SIGN
		/*
		 * Pull response from EL3, find the corresponding rec granule
		 * and attestation context, and have the attestation library
		 * write the response to the context.
		 */
		uintptr_t granule = 0UL;
		int el3_token_sign_ret;

		el3_token_sign_ret = attest_el3_token_sign_pull_response_from_el3(&granule);
		if (el3_token_sign_ret == -EAGAIN) {
			continue;
		}

		if (el3_token_sign_ret != 0) {
			ERROR("Failed to pull response from EL3: %d\n", el3_token_sign_ret);
			res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
			return;
		}

		el3_token_sign_ret = write_response_to_rec(rec, granule);
		if (el3_token_sign_ret != 0) {
			ERROR("Failed to write response to REC: %d\n", el3_token_sign_ret);
			res->smc_res.x[0] = RSI_ERROR_UNKNOWN;
			return;
		}
#endif
		/*
		 * If there are no interrupts pending, then continue to pull
		 * requests from EL3 until this RECs request is done.
		 */
	}

	attest_token_continue_write_state(rec, res);
}

/*
 * Extend a Realm measurement and report the RSI status through @res.
 * The running REC pins RD, including its fine metadata, so acquire that owned
 * descriptor directly even while a tracking transition is pending.
 */
void handle_rsi_measurement_extend(struct rec *rec, struct rsi_result *res)
{
	struct granule *g_rd;
	struct rd *rd;
	unsigned long index;
	size_t size;
	void *extend_measurement;
	unsigned char *current_measurement;
	struct rec_plane *plane;

	assert(rec != NULL);

	/* RSI calls can only be issued by Plane 0 */
	plane = rec_plane_0(rec);
	assert(rec_is_plane_0_active(rec));

	res->action = UPDATE_REC_RETURN_TO_REALM;

	/*
	 * rd lock is acquired so that measurement cannot be updated
	 * simultaneously by another rec
	 */
	g_rd = rec->realm_info.g_rd;
	granule_lock(g_rd, GRANULE_STATE_RD);

	rd = buffer_granule_map(rec->realm_info.g_rd, SLOT_RD);
	assert(rd != NULL);

	/*
	 * X1:     index
	 * X2:     size
	 * X3-X10: measurement value
	 */
	index = plane->regs[1];

	if ((index == RIM_MEASUREMENT_SLOT) ||
	    (index >= MEASUREMENT_SLOT_NR)) {
		res->smc_res.x[0] = RSI_ERROR_INPUT;
		goto out_unmap_rd;
	}

	size  = plane->regs[2];

	if (size > MAX_EXTENDED_SIZE) {
		res->smc_res.x[0] = RSI_ERROR_INPUT;
		goto out_unmap_rd;
	}

	extend_measurement = &plane->regs[3];
	current_measurement = rd->measurement[index];

	/* Keep the REC's yielded token stream and its shared page untouched. */
	measurement_extend(NULL,
			   rd->algorithm,
			   current_measurement,
			   extend_measurement,
			   size,
			   current_measurement,
			   MAX_MEASUREMENT_SIZE);

	res->smc_res.x[0] = RSI_SUCCESS;

out_unmap_rd:
	buffer_unmap(rd);
	granule_unlock(g_rd);
}

void handle_rsi_measurement_read(struct rec *rec, struct rsi_result *res)
{
	struct rd *rd;
	unsigned long idx;
	unsigned int i, cnt, res_words;
	unsigned long *measurement_value_part;
	struct rec_plane *plane;

	assert(rec != NULL);

	/* RSI calls can only be issued by Plane 0 */
	plane = rec_plane_0(rec);
	assert(rec_is_plane_0_active(rec));

	res->action = UPDATE_REC_RETURN_TO_REALM;

	/* X1: Index */
	idx = plane->regs[1];

	if (idx >= MEASUREMENT_SLOT_NR) {
		res->smc_res.x[0] = RSI_ERROR_INPUT;
		return;
	}

	/*
	 * rd lock is acquired so that measurement cannot be updated
	 * simultaneously by another rec
	 */
	granule_lock(rec->realm_info.g_rd, GRANULE_STATE_RD);
	rd = buffer_granule_map(rec->realm_info.g_rd, SLOT_RD);
	assert(rd != NULL);

	/* Number of 8-bytes words in measurement */
	cnt = (unsigned int)(measurement_get_size(rd->algorithm) /
						sizeof(unsigned long));

	assert(cnt >= 1U);
	assert(cnt < (unsigned int)ARRAY_SIZE(plane->regs));

	/*
	 * Copy up to (SMC_RESULT_REGS - 1) measurement words into the
	 * smc_result output registers (x[1..]). Unused result slots still
	 * hold the caller's register values and are cleared below.
	 */
	res_words = (cnt < U(SMC_RESULT_REGS - 1UL)) ?
					cnt : U(SMC_RESULT_REGS - 1UL);

	/* Copy the part of the measurement to res->smc_res.x[] */
	for (i = 0U; i < res_words; i++) {
		measurement_value_part = (unsigned long *)
			&(rd->measurement[idx][i * sizeof(unsigned long)]);
		res->smc_res.x[i + 1U] = *measurement_value_part;
	}

	/* Copy the rest of the measurement to the rec->regs[] */
	for (; i < cnt; i++) {
		measurement_value_part = (unsigned long *)
			&(rd->measurement[idx][i * sizeof(unsigned long)]);
		plane->regs[i + 1U] = *measurement_value_part;
	}

	/*
	 * Pad the measurement to 512 bits. The return path overwrites X0-X7
	 * from smc_res, so clear their padding there. Clear X8 directly in
	 * the saved Realm registers.
	 */
	for (; i < MAX_MEASUREMENT_WORDS; i++) {
		if ((i + 1U) < (unsigned int)ARRAY_SIZE(res->smc_res.x)) {
			res->smc_res.x[i + 1U] = 0UL;
		} else {
			plane->regs[i + 1U] = 0UL;
		}
	}

	buffer_unmap(rd);
	granule_unlock(rec->realm_info.g_rd);

	res->smc_res.x[0] = RSI_SUCCESS;
}
