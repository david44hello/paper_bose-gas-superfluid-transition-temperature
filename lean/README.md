<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a partial formalization: Lemma 2.1 (i)–(iii) (with explicit untwisted partition-function positivity premise `hZ0 : 0 < (partitionFunction3 v L T N 0).re`) and Proposition 3.1 are proved unconditionally as stated in `RegistryChallenge.lean` with no external hypotheses, while the library's main theorems (Theorem 1.1 and Corollary 1.2) are proved on the concrete three-dimensional continuum Bose gas model given cited theorems from the literature (`[Pri26]`), Section 4 path-space realization steps of this paper's own proof (`SubcriticalBundle`), and eventual positivity `hZpos` in Corollary 1.2 (full scope exceptions listed below; no custom axioms are declared).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's own kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the two compared theorems (Lemma 2.1 and Proposition 3.1) match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bose-gas-superfluid-transition-temperature/
<!-- LIVE-LINKS-END -->

# Lean 4 proofs: the superfluid transition temperature of the dilute Bose gas

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature).

This library is a partial formalization of version 4 of the paper. Across the 40 mapped declarations in [CLAIM_MAP.tsv](CLAIM_MAP.tsv), 35 take no Price inputs—the two unconditional compared statements in [RegistryChallenge.lean](RegistryChallenge.lean) (Lemma 2.1 (i)–(iii) with explicit premise `hZ0 : 0 < (partitionFunction3 v L T N 0).re`, and Proposition 3.1), 29 Section 4 discrete/algebraic/probabilistic and path-space coupling deductions (including coarse Proposition 3.1 transfer, conditional per-level bound (4.7), fine-to-level-1 torus bound `I_fine ≤ (61^3 C₂) b₀ I_1`, coupled `𝓕`-marginal equality, `≥ 1/2` incoming winding shift, two-draw `E[(L_i - 1)²]` identity, and label-coincidence conditional MGF bound), and 4 Section 5 concrete 3D theorems (cycle-expansion decoupling, winding second-moment bound and concrete supercritical inputs with premise `hZ0`, and exponential series decay)—and 5 declarations take cited theorems of Price `[Pri26]` passed as explicit theorem inputs: Section 5 `β`-uniformity (`beta_uniform_supercritical_ratio`) and Theorem 1.1(b) given `PriceSupercriticalPointwise`, Theorem 1.1(a) given `PriceSubcriticalInputs` (`SubcriticalBundle`, which bundles cited `[Pri26]` inputs, `Re Z_{N,L}(T, 0) > 0`, and Section 4 path-space realization hypotheses of this paper's own proof), Theorem 1.1 given both, and Corollary 1.2 given both plus `PriceBEC` and eventual positivity `hZpos` of `(partitionFunction3 v L T N 0).re` below some density `ρ_max > 0`. Those external and Section 4 path-space realization hypotheses, the Hamiltonian operator `H_{N,L}(θ)` and its trace, and the canonical one-body reduced density matrix for Bose–Einstein condensation are not formalized in Lean. No custom axioms are declared.

## Compared unconditional theorems (`RegistryChallenge.lean`)

Two headline statements are compared in [RegistryChallenge.lean](RegistryChallenge.lean) and [comparator.json](comparator.json) with no external hypotheses and no custom axioms:

- **Lemma 2.1 (i)–(iii)** (`BoseSuperfluid.lemma_2_1_concrete`): on the concrete three-dimensional continuum Bose gas (`partitionFunction3` and `superfluidFraction3` on `(ℝ / Lℤ)³`, defined directly by the periodized Dyson-kernel winding sum rather than via a Hilbert-space Hamiltonian trace), for every measurable nonnegative pair potential `v : ℝ → [0, ∞]` with explicit untwisted partition-function positivity premise `hZ0 : 0 < (partitionFunction3 v L T N 0).re`, `Z_{N,L}(T, θ)` is real-valued and there exists a real random variable `W` on a probability space (the statement does not assert that `W` is integer-valued or identify it with Brownian-path winding) such that `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) E[e^{i θ W}]`, `E[e^{t W}] ≤ exp(c β N t² / S²)`, and `f_s(N, L, T) = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N) ∈ [0, 1]`.
- **Proposition 3.1** (`BoseSuperfluid.prop_3_1_closed_routes`): for every integer `R ≥ 1` and `δ_rej ∈ (0, 1)`, there exist `p₀, κ > 0`, `C ≥ 0`, and `n₀ ≥ 40(R + 2)` such that for every `n ≥ n₀` there is a measurable randomized routing kernel on `(ℤ / nℤ)³` outputting simple nearest-neighbor oriented good cycles of exact winding vector `(1, 0, 0)`. For every random bad set `D` satisfying `P(A ⊆ D) ≤ p^{|A|}` with `0 ≤ p ≤ p₀`, the kernel rejects with probability at most `δ_rej` and satisfies the `O(1 / n)` exponential encounter excess bound `E[1_{E₂}(e^{κ J_R(γ, γ')} - 1)] ≤ C / n` (folded `2^{-ℓ/4}` dyadic skeleton, Timár 3D exterior-shell detours vendored under Apache-2.0 from `openai/math`, minimum-length unit-winding cycle extraction, and disjoint-cluster animal expansion).

## Additional conditional theorems proved in the library (`BoseSuperfluid/Paper/Statements.lean`)

The library also proves the following conditional theorems on the concrete 3D continuum Bose gas (audited in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [PrintAxioms.lean](PrintAxioms.lean), not included in `RegistryChallenge.lean` / `comparator.json`), using explicit typed theorem hypotheses for cited results of Price `[Pri26]`, Section 4 path-space realization hypotheses (`SubcriticalBundle`), and untwisted partition-function positivity (`hZpos` in Corollary 1.2); no custom axioms are declared:

- **Theorem 1.1(b)** (`BoseSuperfluid.thm_1_1_b_concrete`): for every `0 < ε < 1`, proves Section 5 `β`-uniformity (`beta_uniform_supercritical_ratio`: Case 1 `β < 2^{-2/3}` + Case 2 Heine–Borel compactness on `[2^{-2/3}, (ζ(3/2)/(1 + δ'))^{2/3}]`, itself taking `hPrice : PriceSupercriticalPointwise v a`), the Dyson-kernel version of the cycle-expansion bound, free `k`-cycle winding second-moment bound, and exponential series decay yielding `0 ≤ f_s(N, L, T) ≤ C L⁵ e^{-γ L}` and `f_s → 0` for `T ≥ (1 + ε) T_id(ρ)` and sufficiently small `ρ > 0`, given `PriceSupercriticalPointwise` (the pointwise/local ratio bound of `[Pri26, Section 2, Proposition 3, Steps 2–6]` and positivity of `Z_N` for large systems).
- **Theorem 1.1(a)** (`BoseSuperfluid.thm_1_1_a_concrete`): for every `0 < ε < 1`, proves `liminf f_s(N, L, T) > 0` for `0 < T ≤ (1 - ε) T_id(ρ)` and sufficiently small `ρ > 0`, given `PriceSubcriticalInputs` (`SubcriticalBundle`), actively proving seven downstream Section 4 coupling deductions: coarse Proposition 3.1 transfer (`compProd_map_coarse_eq`, `compProd_prod_map_coarse_eq`), conditional per-level bound (4.7) (`condExp_lemma_4_2_step`), fine-to-level-1 torus bound `I_fine ≤ (61^3 C₂) b₀ I_1` (`fine_encounter_le_level1`), equal `𝓕`-marginals (`coupled_marginal_eq`), `≥ 1/2` incoming winding shift (`coupled_winding_shift` via `cyclic_short_lift_sum`), two-draw chi-square identity (`two_draw_chi2_eq`), and label-coincidence conditional MGF (`label_coincidence_condExp_le`).
- **Theorem 1.1** (`BoseSuperfluid.thm_1_1_concrete`): for every `0 < ε < 1`, combines both regimes with a single density threshold `ρ₀(ε) > 0`, given `PriceSubcriticalInputs` and `PriceSupercriticalPointwise`.
- **Corollary 1.2** (`BoseSuperfluid.cor_1_2_concrete`): proves `T_s^-(ρ) / T_id(ρ) → 1`, `T_s^+(ρ) / T_id(ρ) → 1`, and simultaneous coexistence with Bose–Einstein condensation (for every `0 < ε < 1`), given eventual positivity `hZpos` of `(partitionFunction3 v L T N 0).re` along the thermodynamic limit at every `T > 0` for every density `0 < ρ < ρ_max`, `PriceSubcriticalInputs`, `PriceSupercriticalPointwise`, and `PriceBEC` (`[Pri26, Corollary 2]`, parameterized by an abstract predicate `HasBEC : ℝ → ℝ → Prop`).

## Scope boundaries and unformalized inputs

Because Lean's library does not yet contain Feynman–Kac Brownian-bridge path measures, unbounded Schrödinger operators with trace-class heat semigroups, the multiscale arm-interaction and portal-hierarchy framework of `[Pri26]`, or the canonical one-body reduced density matrix for Bose–Einstein condensation, those objects themselves are not formalized in Lean; selected consequences enter as typed hypotheses in [BoseSuperfluid/Defs/Basic.lean](BoseSuperfluid/Defs/Basic.lean). In addition, the Hamiltonian `H_{N,L}(θ)` and its trace are not formalized; this gap is not a hypothesis but sits inside the definition of `partitionFunction3` as the periodized Dyson-kernel winding sum:

- `hZ0` (in `lemma_2_1_concrete`, `winding_sq_le_cycleSeries3`, and `supercriticalInputs_concrete`): explicit untwisted partition-function positivity premise `0 < (partitionFunction3 v L T N 0).re`, replacing the paper's condition on the hard-sphere configuration space or on `S > 2 R₀ ρ^{1/3}`.
- `PriceSupercriticalPointwise`: the cited pointwise/local partition-function ratio bound of `[Pri26, Section 2, Proposition 3, Steps 2–6]` (Case 1 `β^{3/2} < 1/2` with `C (R_u^3 + β R_u) ≤ c₀` and Case 2 local around each `β₀` with `ζ(3/2) β₀^{-3/2} > 1`, plus positivity of `Z_N` for large systems, for `1 ≤ k ≤ N` with `C₁ > 0` and `0 < z < 1` chosen before density and temperature). Uniformity in `β` (`PriceSupercriticalRatio`, giving `Z_{N-k}/Z_N ≤ C₁ z^k` for `1 ≤ k ≤ N` with `C₁ > 0` and `0 < z < 1` chosen before `ρ, T`) is proved in Lean from `hPrice : PriceSupercriticalPointwise v a` (`Model3D.beta_uniform_supercritical_ratio`).
- `PriceSubcriticalInputs` (`SubcriticalBundle`): encapsulates both the cited subcritical path-space constructions of `[Pri26, Lemma 10, Sections 8.2, 9.1–9.3, 10, 11.2–11.3]` (plus `Re Z_{N,L}(T, 0) > 0`) and this paper's Section 4 path-space realization hypotheses from Lemmas 4.1–4.2 and Proposition 4.3: grid-scale prerequisites (`hAKS`, `hbr`), acceptance-event measurability (`hE2G`, `hE2H`), and parameter-choice inequalities (`hrstar_large`, `hC4small`); the augmented canonical measure `μ = μE ⊗ₘ π_mark` with `W`-marginal equality, `W = w₀ + X + Y`, and `𝓕`-conditional bipartite permanent expectations (Lemma 4.1); the coarse bad set `D`, fine winding-`(1, 0, 0)` cycle refinement satisfying `IsGoodWindingCycle ∅` (empty forbidden set—no fine bad set is tested in Lean), parent-cube containment, and per-parent subpath cap `≤ C₂ b₀`, together with the zero-terminal-block non-terminal color-class decomposition (Lemma 4.2); pairwise-disjoint retained home pools of size `≥ c₁ r` with conditional independence of the label-coincidence indicators on common fine vertices and coincidence probability at most the reciprocal pool size `|pool v|⁻¹` (rather than assuming the full independent uniform label law), nonnegative measurable likelihoods `R₀, R₁` bounded above by a common finite constant `K_R` for each system (`0 ≤ R_i ≤ K_R`), each integrating to `1` (`∫ R_i dπ_mark = 1`), equal to `1` on rejection, and obeying the check-deletion count bounds (`k0_del, k1_del ≤ C₄ I_fine`) and unpinned closed-cycle overlap bound, and the coupled cyclic-reassignment realization `(Φ₀, Φ₁)` satisfying `πF ∘ Φ₁ = πF ∘ Φ₀` and the short-lift displacement change formula on acceptance (Proposition 4.3). Selected downstream Section 4 analytic, geometric, and probabilistic deductions (coarse Proposition 3.1 transfer, conditional per-level bound (4.7), `I_fine ≤ (61^3 C₂) b₀ I_1`, downward iteration (4.5), equal `𝓕`-marginals, `≥ 1/2` incoming winding shift, two-draw chi-square identity `E[(L_i - 1)²] = E[1_{E₂}(A_i - 1)]`, label-coincidence conditional MGF, and conditional chi-square assembly) are proved separately in Lean in `BoseSuperfluid/Subcritical/*` and `BoseSuperfluid/Proofs/*`.
- `hZpos` (in `cor_1_2_concrete`): eventual positivity of `(partitionFunction3 v L T N 0).re` along `thermoLimit ρ` for all `T > 0` and `0 < ρ < ρ_max`, which is not assumed in Corollary 1.2 of the paper or proved from `IsAdmissibleInteraction` in Lean.
- `PriceBEC`: the cited BEC transition statement `[Pri26, Corollary 2]` for an abstract predicate `HasBEC : ℝ → ℝ → Prop`; the canonical one-body reduced density matrix defining BEC is not formalized in Lean.

For the full theorem-by-theorem map, definitions, and proof guide, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement hashes, scans all Lean sources for forbidden constructs, builds the library, and checks every mapped declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) against Lean's kernel axiom reports. It ends with these lines:

       Audited 40 distinct declarations across 14 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To run the statement comparator (`lake comparator` and `nanoda`) in this folder:

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
