/*
 * SPDX-License-Identifier: BSD-3-Clause
 * SPDX-FileCopyrightText: Copyright TF-RMM Contributors.
 */

#ifndef SRO_AUX_LAYOUTS_H
#define SRO_AUX_LAYOUTS_H

/* Register runtime's AUX adapters before RMI calls can run. */
void sro_aux_layouts_init(void);

#endif /* SRO_AUX_LAYOUTS_H */
