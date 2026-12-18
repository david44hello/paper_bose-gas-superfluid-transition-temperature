# Kernel axiom audit

Lean reported dependencies for 19 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoseSuperfluid.cor_1_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.cor_1_2_model` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_2_1_i` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_2_1_ii` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_2_1_iii` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_1_condIndep` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_2` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.lemma_4_2_step` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_3_1_step1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_4_3_i` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_4_3_ii` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.prop_4_3_ii_bounds` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.sec5_series_bound` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.sec5_winding_sq` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_a` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_a_step` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseSuperfluid.thm_1_1_b` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
