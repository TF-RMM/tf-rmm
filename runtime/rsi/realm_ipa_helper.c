/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <buffer.h>
#include <granule.h>
#include <realm.h>
#include <utils_def.h>

/**
 * Translate a realm granule IPA to PA.
 *
 * Parameters:
 * [in]   rec		    Pointer to REC granule.
 * [in]   ipa		    The intermediate physical address of the realm
 *			    granule.
 * [in]   s2_walk	    Address of s2_walk_result structure to return:
 * [out]  s2_walk.pa	    The physical address of the realm granule.
 * [out]  s2_walk.rtt_level The last level reached by the table walk.
 * [out]  s2_walk.ripas_val RIPAS of s2tte.
 * [out]  s2_walk.llt	    Pointer to the last level page table which contains
 *			    the mapping of the granule. If function returns with
 *			    WALK_SUCCESS then 's2_walk.llt' must be unlocked by
 *			    the caller. Lock avoids to destoy the realm granule
 *			    while RMM accessing to it.
 * Returns:
 * WALK_SUCCESS		Translation succeeded. The IPA is a valid mapping
 *			(hipas is RMI_ASSIGNED and ripas is RIPAS_RAM).
 *			All members of 's2_walk' are updated.
 *			The rtt granule that is pointed to by 's2_walk->pa'
 *			is locked.
 * WALK_INVALID_PARAMS	Parameter 'ipa' is unaligned to granule size or is not
 *			a Protected IPA, 's2_walk' structure is not updated.
 * WALK_FAIL		Mapping is not in the page table (either hipas is not
 *			RMI_ASSIGNED or ripas is not RIPAS_RAM), or the IPA maps
 *			to device memory (ripas is RIPAS_DEV).
 *			Only 's2_walk.rtt_level' and 's2_walk.ripas_val' are
 *			updated. NS Host needs to fix (non-device case).
 */
enum s2_walk_status realm_ipa_to_pa(struct rec *rec,
				    unsigned long ipa,
				    struct s2_walk_result *s2_walk)
{
	struct s2tt_walk wi;
	unsigned long s2tte, *ll_table;
	enum s2_walk_status walk_status;
	struct s2tt_context *s2_ctx;

	if (!GRANULE_ALIGNED(ipa) || !addr_in_rec_par(rec, ipa)) {
		return WALK_INVALID_PARAMS;
	}

	s2_ctx = &(rec->realm_info.primary_s2_ctx);
	granule_lock(s2_ctx->g_rtt, GRANULE_STATE_RTT);

	s2tt_walk_lock_unlock(s2_ctx, ipa, S2TT_PAGE_LEVEL, &wi);

	ll_table = buffer_granule_mecid_map(wi.g_llt, SLOT_RTT, s2_ctx->mecid);
	assert(ll_table != NULL);

	s2tte = s2tte_read(&ll_table[wi.index]);

	if (s2tte_is_assigned_ram(s2_ctx, s2tte, wi.last_level)) {
		unsigned long offset;

		s2_walk->llt = wi.g_llt; /* Must be unlocked by caller */
		s2_walk->pa = s2tte_pa(s2_ctx, s2tte, wi.last_level);
		offset = ipa & (s2tte_map_size(wi.last_level) - 1UL);
		s2_walk->pa += offset;
		s2_walk->ripas_val = RIPAS_RAM;
		walk_status = WALK_SUCCESS;
	} else {
		s2_walk->ripas_val = s2tte_get_ripas(s2_ctx, s2tte);
		granule_unlock(wi.g_llt);
		walk_status = WALK_FAIL;
	}

	s2_walk->rtt_level = (unsigned long)wi.last_level;

	buffer_unmap(ll_table);
	return walk_status;
}

/*
 * Walk a uniform RIPAS range within one RTT.
 *
 * Parameters:
 *	[in]  @rec:		Pointer to the rec
 *	[in]  @start:		IPA range start for which RIPAS is queried.
 *	[in]  @end:		IPA range end (excluding) for which RIPAS is queried.
 *	[out] @top:		IPA of the top address of the range completed.
 *	[in,out] @ripas_ptr:	RIPAS value returned for the range [start, top).
 *				If @match is true, the requested RIPAS on entry.
 *	[in] @match:		Only walk entries with the requested RIPAS and no
 *				pending deferred work. Otherwise discover the RIPAS
 *				of the first entry, as required by IPA_STATE_GET.
 * Returns:
 *	WALK_SUCCESS:		RIPAS of IPA [start, top) range found
 *	WALK_FAIL:		RIPAS of IPA start not found
 */
static enum s2_walk_status realm_ipa_walk_ripas(struct rec *rec,
						unsigned long start,
						unsigned long end,
						unsigned long *top,
						enum ripas *ripas_ptr, bool match)
{
	unsigned long *ll_table;
	unsigned long addr, map_size, index;
	struct s2tt_walk wi;
	enum s2_walk_status ws;
	enum ripas res = RIPAS_EMPTY;
	struct s2tt_context *s2_ctx;

	assert(GRANULE_ALIGNED(start) && GRANULE_ALIGNED(end));
	assert(addr_in_rec_par(rec, start) && addr_in_rec_par(rec, end - 1UL));
	assert((top != NULL) && (ripas_ptr != NULL));
	assert(start < end);

	if (match) {
		res = *ripas_ptr;
	}

	s2_ctx = &(rec->realm_info.primary_s2_ctx);
	granule_lock(s2_ctx->g_rtt, GRANULE_STATE_RTT);

	s2tt_walk_lock_unlock(s2_ctx, start, S2TT_PAGE_LEVEL, &wi);

	ll_table = buffer_granule_mecid_map(wi.g_llt, SLOT_RTT, s2_ctx->mecid);
	assert(ll_table != NULL);

	map_size = s2tte_map_size((int)wi.last_level);
	start &= ~(map_size - 1UL);
	addr = start;

	for (index = wi.index; index < S2TTES_PER_S2TT; index++) {
		enum ripas tmp;
		unsigned long s2tte = s2tte_read(&ll_table[index]);

		if (!s2tte_has_ripas(s2_ctx, s2tte, wi.last_level) ||
		    (match && s2tte_drain_pending(s2tte))) {
			break;
		}
		tmp = s2tte_get_ripas(s2_ctx, s2tte);
		/*
		 * GET discovers the RIPAS from the first entry. SET compares
		 * against the requested RIPAS, including on the first entry.
		 */
		if ((addr == start) && !match) {
			res = tmp;
		} else if (tmp != res) {
			break;
		}
		addr += map_size;
		if (addr >= end) {
			break;
		}
	}

	if (addr != start) {
		ws = WALK_SUCCESS;
		*ripas_ptr = res;
		*top = addr;
	} else {
		ws = WALK_FAIL;
	}

	buffer_unmap(ll_table);
	granule_unlock(wi.g_llt);
	return ws;
}

enum s2_walk_status realm_ipa_get_ripas(struct rec *rec, unsigned long start,
					unsigned long end, unsigned long *top,
					enum ripas *ripas_ptr)
{
	return realm_ipa_walk_ripas(rec, start, end, top, ripas_ptr, false);
}

/*
 * Return the end of the prefix of [start, end) already at @ripas, stopping at
 * the first pending entry, mismatch or RTT boundary. No progress returns start.
 * Check deferred-work markers while holding the same RTT lock as the RIPAS
 * check, so an in-flight map or unmap cannot be mistaken for a completed SET.
 */
unsigned long realm_ipa_skip_ripas(struct rec *rec, unsigned long start,
				   unsigned long end, enum ripas ripas)
{
	unsigned long top = start;

	if (realm_ipa_walk_ripas(rec, start, end, &top, &ripas, true) ==
	    WALK_SUCCESS) {
		return MIN(top, end);
	}

	return start;
}

/*
 * Maps a memory granule in the slot SLOT_REALM in the REC's slot buffer. The
 * result of the operation is returned in res.
 * If the mapping is successful, the granule at ipa is mapped, and the llt is
 * locked. In this case the address of the mapped granule is returned in va, and
 * llt is returned in llt. llt needs to be unlocked by the caller.
 * If the mapping is failed, struct rsi_result is updated, and can be returned
 * by the rsi handler.
 * The action in rsi_result is set to STAGE_2_TRANSLATION_FAULT in case of
 * translation fault, and it is set to UPDATE_REC_RETURN_TO_REALM otherwise.
 * x[0] in rsi_result is set according to return value is action is
 * UPDATE_REC_RETURN_TO_REALM.
 *
 * Arguments:
 *	- rec: The rec to be used for mapping.
 *	- ipa: The address of the granule to be mapped (must be granule
 *		and be part of the REC's PAR).
 *	- va: The address of the mapped page
 *	- llt: The address of the last level page table.
 *	- res: Result of the RSI call.
 *
 * Return:
 *	- true if the mapping was successful
 *	- false if the mapping failed.
 * The locked leaf RTT pins the mapped physical page until the caller unmaps
 * it and releases @llt. Map that PA directly so pending or coarse tracking
 * does not require a fine-granule lookup.
 */
bool realm_mem_lock_map(struct rec *rec, unsigned long ipa,
			void **va, struct granule **llt,
			struct rsi_result *res)
{
	enum s2_walk_status walk_status;
	struct s2_walk_result walk_res = {0};

	assert(GRANULE_ALIGNED(ipa));
	assert(addr_in_rec_par(rec, ipa));

	walk_status = realm_ipa_to_pa(rec, ipa, &walk_res);

	switch (walk_status) {
	case WALK_SUCCESS:
		break;
	case WALK_FAIL:
		if ((walk_res.ripas_val == RIPAS_EMPTY) ||
		    (walk_res.ripas_val == RIPAS_DEV)) {
			/* Error needs to be reported back to realm */
			res->action = UPDATE_REC_RETURN_TO_REALM;
			res->smc_res.x[0] = RSI_ERROR_INPUT;
		} else {
			/* Return to the host to act on translation fault */
			res->action = STAGE_2_TRANSLATION_FAULT;
			res->rtt_level = walk_res.rtt_level;
		}
		return false;
	case WALK_INVALID_PARAMS:
	default:
		assert(false);
		break;
	}

	/* The successful walk retains the leaf lock and pins this physical page. */
	*va = buffer_granule_mecid_map_addr(walk_res.pa, SLOT_REALM,
		rec->realm_info.primary_s2_ctx.mecid);
	assert(*va != NULL);
	*llt = walk_res.llt;
	/* Set 'return to realm' in case of success */
	res->smc_res.x[0] = RSI_SUCCESS;
	res->action = UPDATE_REC_RETURN_TO_REALM;

	return true;
}
