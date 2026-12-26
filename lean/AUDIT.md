# Kernel axiom audit

Lean reported dependencies for 40 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoseSuperfluid.Model3D.beta_uniform_supercritical_ratio` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Model3D.planeKernel3_le_free_mul_sub` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Model3D.supercriticalInputs_concrete` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Model3D.winding_sq_le_cycleSeries3` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.card_image_inter_eq_filter` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.card_inter_le_encounterCount` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.compProd_map_coarse_eq` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.compProd_prod_map_coarse_eq` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.condExp_lemma_4_2_step` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.coupled_marginal_eq` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.coupled_winding_shift` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.cycle_distinct_pred_succ` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.cycle_length_ge` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.cyclic_normalizer_eq` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.cyclic_short_lift_sum` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.extract_dilute_subsequence` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.fine_encounter_le_level1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.grid_scale_bounds` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.label_coincidence_condExp_le` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.label_coincidence_prod_le` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.lemma_4_1_from_perm_factorization` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.lemma_4_2_full` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.perm_sum_factorize` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.prop_4_3_ii_assembly` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.sepInd_comp_perm` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.short_lift_unique` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.two_draw_chi2_eq` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.two_draw_chi2_fiber` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.Subcritical.unpinned_overlap_algebra` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.cor_1_2_concrete` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_2_1_concrete` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_1_condIndep` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_2_step` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_3_1_closed_routes` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_4_3_i` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.sec5_series_bound` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_a_concrete` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_a_step` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_b_concrete` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_concrete` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
