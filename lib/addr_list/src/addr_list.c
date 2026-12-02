/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#include <addr_list.h>
#include <addr_list_prv.h>
#include <buffer.h>
#include <granule.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#include <utils_def.h>

/* Get the desc_blk_size from desc */
static unsigned long desc_blk_size(unsigned long desc)
{
	return addr_list_sz_to_xlat_blk_sz(get_sz_from_desc(desc));
}

static unsigned long create_desc(unsigned long addr,
				 unsigned long cnt,
				 unsigned long blk_size,
				 unsigned long st)
{
	unsigned long sz = xlat_blk_sz_to_addr_list_sz(blk_size);
	unsigned long desc = 0UL;

	desc |= set_addr_in_desc(desc, addr);
	desc |= set_cnt_in_desc(desc, cnt);
	desc |= set_sz_in_desc(desc, sz);
	desc |= set_st_in_desc(desc, st);

	return desc;
}

/* Returns the top address of desc */
static unsigned long desc_top_addr(unsigned long desc)
{
	unsigned long blk_size = desc_blk_size(desc);
	unsigned long base = get_addr_from_desc(desc);

	return base + (get_cnt_from_desc(desc) * blk_size);
}

static bool desc_is_empty(unsigned long desc)
{
	return (get_cnt_from_desc(desc) == 0UL);
}

/* Skip zero-count slots starting at idx. Stop at the first range or at the end. */
static unsigned int next_nonempty_idx(const struct addr_list *list, unsigned int idx)
{
	while ((idx < list->count) && desc_is_empty(list->range_desc[idx])) {
		idx++;
	}
	return idx;
}

/*
 * Extend the nonempty output range at cur_idx with an adjacent, aligned
 * block of matching size and state. Return true if the block was merged.
 */
static bool add_block_to_current_idx(struct addr_list *list,
				       unsigned long addr,
				       unsigned long blk_size,
				       unsigned long st)
{
	unsigned int cur_idx = list->cur_idx;
	unsigned long base = get_addr_from_desc(list->range_desc[cur_idx]);

	assert(desc_is_empty(list->range_desc[cur_idx]) == false);

	if (blk_size != desc_blk_size(list->range_desc[cur_idx])) {
		return false;
	}

	if (st != get_st_from_desc(list->range_desc[cur_idx])) {
		return false;
	}

	if (get_cnt_from_desc(list->range_desc[cur_idx]) >= max_block_count()) {
		return false;
	}

	/*
	 * A block can precede the range only if it fits below the base.
	 * A range starting at zero can still grow at its upper end.
	 */
	if ((base >= blk_size) && (addr == (base - blk_size))) {
		list->range_desc[cur_idx] = set_addr_in_desc(list->range_desc[cur_idx], addr);
		list->range_desc[cur_idx] = increment_block_count(list->range_desc[cur_idx]);
	} else if (addr == desc_top_addr(list->range_desc[cur_idx])) {
		/* Try to place the block at the end of the current address range */
		list->range_desc[cur_idx] = increment_block_count(list->range_desc[cur_idx]);
	} else {
		return false;
	}

	return true;
}

/* cppcheck-suppress misra-c2012-8.7 */
void addr_list_init(struct addr_list *list, unsigned long *range_desc,
		    enum list_type type,
		    unsigned int max_count)
{
	assert(list != NULL);
	assert(range_desc != NULL);
	assert(max_count > 0U);
	assert(max_count <= (unsigned int)ADDR_LIST_MAX_RANGES);
	(void)memset(list, 0, sizeof(struct addr_list));
	list->range_desc = range_desc;
	(void)memset(range_desc, 0, max_count * sizeof(range_desc[0]));
	list->type = type;
	list->max_count = max_count;
}

/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_add_block(struct addr_list *list,
			 unsigned long block_addr,
			 int rtt_level,
			 unsigned long st)
{
	assert(list != NULL);
	assert(list->type == LIST_TYPE_OUTPUT);

	unsigned long blk_size;

	assert((rtt_level >= 0) && (rtt_level <= XLAT_TABLE_LEVEL_MAX));
	assert((st == RMI_OP_MEM_DELEGATED) || (st == RMI_OP_MEM_UNDELEGATED));

	/*
	 * @TODO: XLAT_BLOCK_SIZE takes into account only 4K granule size
	 * as it is the only supported granule size for the xlat library.
	 * We need to support other granule sizes regardless of the xlat library
	 * supported granularity in order to support all the possible
	 * RmiAddrRange block sizes.
	 */
	blk_size = XLAT_BLOCK_SIZE(rtt_level);

	if (!ALIGNED((uintptr_t)block_addr, blk_size)) {
		return false;
	}

	/* If the list is empty, create the first descriptor */
	if (list->count == 0UL) {
		list->range_desc[0] = create_desc(block_addr, 1UL, blk_size, st);
		list->count++;
		return true;
	}

	/* Try to fit in one of the existing `range` descriptors */
	for (list->cur_idx = 0U; list->cur_idx < list->count;
			list->cur_idx++) {
		if (add_block_to_current_idx(list, block_addr, blk_size, st)) {
			/* The address is added to the current `range` */
			return true;
		}
	}

	if (list->count == list->max_count) {
		/* The list is at its cap, cannot add a new `range` */
		return false;
	}

	list->range_desc[list->cur_idx] = create_desc(block_addr, 1UL, blk_size, st);
	list->count++;

	return true;
}

static bool desc_after_by_addr(unsigned long a, unsigned long b)
{
	bool a_empty = desc_is_empty(a);
	bool b_empty = desc_is_empty(b);

	if (a_empty != b_empty) {
		return a_empty;
	}

	if (a_empty) {
		return false;
	}

	return get_addr_from_desc(a) > get_addr_from_desc(b);
}

/* cppcheck-suppress misra-c2012-8.7 */
void addr_list_sort_by_addr(struct addr_list *list)
{
	assert(list != NULL);
	assert(list->type == LIST_TYPE_OUTPUT);

	for (unsigned int i = 1U; i < list->count; i++) {
		unsigned long temp = list->range_desc[i];
		unsigned int j = i;

		while ((j > 0U) &&
		       desc_after_by_addr(list->range_desc[j - 1U], temp)) {
			list->range_desc[j] = list->range_desc[j - 1U];
			j--;
		}

		if (i != j) {
			list->range_desc[j] = temp;
		}
	}

	list->cur_idx = 0U;
}

/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_add_desc(struct addr_list *list, unsigned long desc)
{
	unsigned long addr;
	unsigned long cnt;
	unsigned long blk_size;
	unsigned long st;

	assert(list != NULL);
	assert(list->type == LIST_TYPE_INPUT);

	if (list->count == list->max_count) {
		return false;
	}

	addr = get_addr_from_desc(desc);
	cnt = get_cnt_from_desc(desc);
	blk_size = desc_blk_size(desc);
	st = get_st_from_desc(desc);

	list->range_desc[list->count] = create_desc(addr, cnt, blk_size, st);
	list->count++;
	return true;
}

/*
 * Consume the next input block and report its address, RTT level and state.
 * The cursor may reach count when the list is exhausted. Return false there.
 */
/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_reduce_first_block(struct addr_list *list,
			       unsigned long *block_addr,
			       int *rtt_level,
			       unsigned long *st)
{
	assert(list != NULL);
	assert(block_addr != NULL);
	assert(rtt_level != NULL);
	assert(st != NULL);
	assert(list->type == LIST_TYPE_INPUT);

	unsigned int cur_idx;
	unsigned long blk_size;

	list->cur_idx = next_nonempty_idx(list, list->cur_idx);
	assert(list->cur_idx <= list->count);
	if (list->cur_idx == list->count) {
		/* All `range` descriptors are empty */
		return false;
	}

	cur_idx = list->cur_idx;
	blk_size = desc_blk_size(list->range_desc[cur_idx]);

	*block_addr = get_addr_from_desc(list->range_desc[cur_idx]);
	*rtt_level = XLAT_TABLE_LEVEL_MAX -
		       (int)get_sz_from_desc(list->range_desc[cur_idx]);
	*st = get_st_from_desc(list->range_desc[cur_idx]);

	/* Advance base address by one block and decrement the count */
	list->range_desc[cur_idx] = set_addr_in_desc(list->range_desc[cur_idx],
							  *block_addr + blk_size);
	list->range_desc[cur_idx] = decrement_block_count(list->range_desc[cur_idx]);

	return true;
}

/*
 * Consume the input list's sole nonempty range and report its base address,
 * total size in bytes and state. Return false if all slots are empty.
 */
/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_reduce_contig_block(struct addr_list *list,
				   unsigned long *base_addr,
				   unsigned long *total_size,
				   unsigned long *st)
{
	unsigned long blk_size;
	unsigned long count;

	assert(list != NULL);
	assert(base_addr != NULL);
	assert(total_size != NULL);
	assert(st != NULL);
	assert(list->type == LIST_TYPE_INPUT);

	unsigned int idx = next_nonempty_idx(list, 0U);

	assert(idx <= list->count);
	if (idx == list->count) {
		return false;
	}

	/* Assert that no further non-empty entry exists */
	assert(next_nonempty_idx(list, idx + 1U) == list->count);

	blk_size = desc_blk_size(list->range_desc[idx]);
	count = get_cnt_from_desc(list->range_desc[idx]);
	*base_addr = get_addr_from_desc(list->range_desc[idx]);
	*total_size = count * blk_size;
	*st = get_st_from_desc(list->range_desc[idx]);

	assert(IS_POWER_OF_TWO(*total_size));
	assert(ALIGNED((uintptr_t)*base_addr, *total_size));

	/* Consume the entire range */
	list->range_desc[idx] = set_cnt_in_desc(list->range_desc[idx], 0UL);

	return true;
}

/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_peek_desc(const struct addr_list *list, unsigned int idx,
			 unsigned long *base_addr, int *xlat_level,
			 unsigned long *cnt, unsigned long *st)
{
	assert(list != NULL);
	assert(base_addr != NULL);
	assert(xlat_level != NULL);
	assert(cnt != NULL);
	assert(st != NULL);

	if (idx >= list->count) {
		return false;
	}

	*base_addr = get_addr_from_desc(list->range_desc[idx]);
	*xlat_level = (int)XLAT_LVL_FROM_ADR_LIST_SZ(
				get_sz_from_desc(list->range_desc[idx]));
	*cnt = get_cnt_from_desc(list->range_desc[idx]);
	*st = get_st_from_desc(list->range_desc[idx]);
	return true;
}

bool addr_list_peek_next_desc(const struct addr_list *list, unsigned int *next,
			      unsigned long *base_addr, int *xlat_level,
			      unsigned long *cnt, unsigned long *st)
{
	assert(list != NULL);
	assert(next != NULL);

	*next = next_nonempty_idx(list, *next);
	if (!addr_list_peek_desc(list, *next, base_addr, xlat_level, cnt, st)) {
		return false;
	}
	(*next)++;
	return true;
}

/*
 * Validate an input address list and calculate its total memory size.
 *
 * @state is the state requested by the active SRO. A conditional request
 * accepts either state which can be encoded in an input range descriptor;
 * address-specific state requirements remain the responsibility of the SRO.
 * Return true and update @total_mem_out for a valid list, or false without
 * relying on any list entry when an architectural constraint is violated.
 */
/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_validate(struct addr_list *list, bool is_contig,
		unsigned long *total_mem_out, unsigned long state)
{
	assert(list != NULL);
	assert(total_mem_out != NULL);
	assert(list->type == LIST_TYPE_INPUT);
	assert((state == RMI_OP_MEM_DELEGATED) ||
	       (state == RMI_OP_MEM_UNDELEGATED) ||
	       (state == RMI_OP_MEM_CONDITIONAL));

	assert(list->count <= list->max_count);

	unsigned int valid_count = 0U;
	unsigned long total_mem = 0UL;
	const unsigned long fields = get_addr_mask() | get_cnt_mask() | get_sz_mask() |
				     ADDR_RDESC_GET_ST_MASK(4K);

	for (unsigned int i = 0U; i < list->count; i++) {
		if (get_cnt_from_desc(list->range_desc[i]) == 0UL) {
			/* Empty range, skip it */
			continue;
		}

		valid_count++;

		/* Bits outside the descriptor fields are SBZ (DEN0137 B4.6.5). */
		if ((list->range_desc[i] & ~fields) != 0UL) {
			return false;
		}

		if (is_contig && (valid_count > 1U)) {
			/* A contiguous list cannot have more than 1 valid descriptor */
			return false;
		}

		if (!ALIGNED(get_addr_from_desc(list->range_desc[i]),
			      desc_blk_size(list->range_desc[i]))) {
			/* The base address of each range must be aligned to its block size */
			return false;
		}
		/* The desc block size should be a valid XLAT_BLOCK_SIZE */
		if (!IS_VALID_XLAT_BLOCK_SIZE(desc_blk_size(list->range_desc[i]))) {
			return false;
		}
		/* The desc block count should be <= maximum count allowed */
		if (get_cnt_from_desc(list->range_desc[i]) > get_max_block_cnt()) {
			return false;
		}
		/* Conditional requests accept either architected donor state. */
		if ((state != RMI_OP_MEM_CONDITIONAL) &&
		    (get_st_from_desc(list->range_desc[i]) != state)) {
			return false;
		}

		/*
		 * CONDITIONAL applies only to the donation request. Each input
		 * descriptor must still encode DELEGATED or UNDELEGATED.
		 */
		if ((state == RMI_OP_MEM_CONDITIONAL) &&
		    (get_st_from_desc(list->range_desc[i]) !=
					RMI_OP_MEM_DELEGATED) &&
		    (get_st_from_desc(list->range_desc[i]) !=
					RMI_OP_MEM_UNDELEGATED)) {
			return false;
		}

		if (is_contig) {
			unsigned long contig_blk = desc_blk_size(list->range_desc[i])
				 * get_cnt_from_desc(list->range_desc[i]);
			/* The memory block must be a power of 2 */
			if (!IS_POWER_OF_TWO(contig_blk)) {
				return false;
			}
			/* The memory block must be aligned to its size */
			if (!ALIGNED(get_addr_from_desc(list->range_desc[i]), contig_blk)) {
				return false;
			}
		}

		total_mem += desc_blk_size(list->range_desc[i])
			     * get_cnt_from_desc(list->range_desc[i]);
	}

	*total_mem_out = total_mem;
	return true;
}

/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_partial_copy_to_host(struct addr_list *list,
			    unsigned long ns_list_addr,
			    unsigned int ns_list_count,
			    unsigned int *copied)
{
	assert(list != NULL);
	assert(list->type == LIST_TYPE_OUTPUT);
	assert(copied != NULL);

	unsigned long ns_list_offset =  (ns_list_addr & ~GRANULE_MASK) /
						 sizeof(unsigned long);
	unsigned int list_count = list->count;
	unsigned int granule_remaining;

	/*
	 * The host buffer must lie within a single granule. Cap the write at
	 * the number of descriptor slots remaining from @ns_list_addr to the
	 * end of the enclosing granule. @ns_list_addr need not be aligned to
	 * GRANULE_SIZE, only to sizeof(unsigned long).
	 */
	assert(ALIGNED(ns_list_addr, sizeof(unsigned long)));
	granule_remaining = (unsigned int)ADDR_LIST_MAX_RANGES -
				(unsigned int)ns_list_offset;

	/*
	 * Cater for the case in which the host specified a count
	 * less than the pending `range` entries, and clip to the
	 * granule boundary so the write cannot cross granules.
	 */
	list_count = MIN(list_count, ns_list_count);
	list_count = MIN(list_count, granule_remaining);

	if (!ns_buffer_write_addr(SLOT_NS, ns_list_addr & GRANULE_MASK,
			(unsigned int)(ns_list_offset * sizeof(unsigned long)),
			(list_count * sizeof(unsigned long)),
			 (void *)&list->range_desc[0])) {
		return false;
	}

	list->count -= list_count;
	*copied = list_count;

	/* Move the remaining pending `ranges` to the start of the buffer */
	(void)memmove((void *)&(list->range_desc[0]),
		      (void *)&(list->range_desc[list_count]),
		      (list->count * sizeof(unsigned long)));

	return true;
}

/* cppcheck-suppress misra-c2012-8.7 */
bool addr_list_copy_from_host(struct addr_list *list,
			      unsigned long ns_list_addr,
			      unsigned int ns_list_count)
{
	assert(list != NULL);
	assert(list->type == LIST_TYPE_INPUT);

	unsigned long ns_list_offset =  (ns_list_addr & ~GRANULE_MASK) /
						 sizeof(unsigned long);

	/* Check if an uninitialized list is being used */
	assert(list->count == 0U);

	/* The caller must ensure that @ns_list_count has been adjusted/sanitized. */
	assert((ns_list_offset + ns_list_count) <= (unsigned int)ADDR_LIST_MAX_RANGES);
	assert(ALIGNED(ns_list_addr, sizeof(unsigned long)));

	/* If the whole list fits in the provided buffer, do a single-copy */
	if (ns_list_count <= list->max_count) {
		if (!ns_buffer_read_addr(SLOT_NS, ns_list_addr & GRANULE_MASK,
			(unsigned int)(ns_list_offset * sizeof(unsigned long)),
			ns_list_count * sizeof(unsigned long), list->range_desc)) {
			return false;
		}
		list->count = ns_list_count;
		return true;
	}

	/*
	 * A bounded list may receive a full Host granule with sparse entries.
	 * Snapshot it in small batches, preserving raw nonempty descriptors so
	 * validation still checks every format before any memory is accepted.
	 */
	for (unsigned int i = 0U; i < ns_list_count;) {
		unsigned long descriptors[8];
		unsigned int count = MIN(ns_list_count - i, ARRAY_SIZE(descriptors));

		if (!ns_buffer_read_addr(SLOT_NS, ns_list_addr & GRANULE_MASK,
			(unsigned int)((ns_list_offset + i) * sizeof(unsigned long)),
			count * sizeof(unsigned long), descriptors)) {
			return false;
		}
		for (unsigned int j = 0U; j < count; j++) {
			if (get_cnt_from_desc(descriptors[j]) == 0UL) {
				continue;
			}
			if (list->count == list->max_count) {
				return false;
			}
			list->range_desc[list->count++] = descriptors[j];
		}
		i += count;
	}
	return true;
}
