# What to read

This folder formalizes in Lean 4 the concrete three-dimensional continuum Bose gas model on `(ℝ / Lℤ)³` and the discrete three-dimensional torus `(ℤ / nℤ)³` for *Dilute Three-Dimensional Bose Gases Become Superfluid at the Ideal-Gas Condensation Temperature, to Leading Order* (version 3). Every theorem in this library is checked by Lean's kernel using only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`, with no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each claim of version 3 of the paper to its Lean declarations and records its exact scope.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions

All definitions appearing in the compared statements live in [BoseSuperfluid/Defs/Basic.lean](BoseSuperfluid/Defs/Basic.lean) and are repeated verbatim (importing only Mathlib) in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Concrete 3D continuum Bose gas (`Space3`, `period3`, `cell3`, `torusNorm3`, `heat3`):**
  - `IsHardSphere a v`: hard spheres of exclusion diameter `a > 0`, encoded as `v(r) = ∞` for `r ≤ a` and `0` for `r > a`.
  - `IsSoftPotential v R₀ a` and `IsScattering3 v f a`: bounded, measurable, nonnegative, radial, finite-range pair potential with positive s-wave scattering length `a > 0`.
  - `IsAdmissibleInteraction v a`: either type (i) hard spheres or type (ii) soft repulsive finite-range pair potential.
  - `energy3`, `freeKernel3`, `dyson3`, `boundedKernel3`, `planeKernel3`: the 3D interacting heat kernel constructed via the Dyson perturbation series for truncated potentials `min(v, m)` and monotone truncation infimum as `m → ∞`.
  - `gibbsKernel3`, `partitionFunction3 v L T N θ`: the periodized Dyson-kernel twisted winding sum on the symmetric `N`-boson configuration space over `(ℝ / Lℤ)³` (the Hamiltonian operator `H_{N,L}(θ)` and its Hilbert-space trace are not defined in Lean; equality of this winding sum with `Tr(exp(-H_{N,L}(θ) / T))` is outside the formalization).
  - `superfluidFraction3 v L T N`: the concrete finite-volume superfluid fraction `(L² / (2N)) ∂²/∂θ² (-T log Re Z_{N,L}(T, θ)) |_{θ = 0}` of equation (1.2).
- **Thermodynamic quantities:** `zeta32`, `Tid ρ`, `thermoLimit ρ`, `boxS ρ L`, `cConst = 1 / (4π)`, `betaR ρ T`, `TsMinus`, `TsPlus`, `wnorm`, `gamma0`, `cycleSeries`.
- **Discrete 3D torus (`BoseSuperfluid.Routes`):** `Lorus n = (ℤ / nℤ)³`, `torusDist`, `intNearest`, `isNearestStepOnTorus`, `IsGoodWindingCycle D γ`, `encounterCount R γ γ'`, and `HasExpBadBound μ D p` (equations (3.1)–(3.2)).
- **Hierarchical grid and cited `[Pri26]` interfaces (`BoseSuperfluid.Subcritical`):** `matPerm`, `gridJHi`, `gridN`, `gridH`, `gridJ`, `gridR`, `DiluteSubcriticalSeq`, `PriceSupercriticalRatio`, `PriceSubcriticalInputs`, and `PriceBEC`.

## Compared unconditional theorems (`RegistryChallenge.lean` / `comparator.json`)

1. **Lemma 2.1 (i)–(iii)** (`BoseSuperfluid.lemma_2_1_concrete`) — **unconditional (no external hypotheses).**
   Built from `BoseSuperfluid/Model3D/{TrotterHeat3,TrotterComp3,TrotterTerms3,TrotterLimit3,Trotter3,GasLimitKernels3,GasLimitSums3,GasLimitDeriv3,GasLimitTrace3,GasLimitPartition3,Winding3D}.lean` and `Proofs/Curvature.lean`. Proves that for every measurable nonnegative `v : ℝ → [0, ∞]`, `L, T, ρ > 0`, `N > 0` with `(partitionFunction3 v L T N 0).re > 0`, `partitionFunction3 v L T N θ` is real-valued, and there exists a real random variable `W` on a probability space (the proof constructs `W` supported on `ℤ`, though the statement quantifies existentially over a real random variable and does not identify `W` with Brownian-path winding) such that `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) E[e^{i θ W}]`, `E[e^{t W}] ≤ exp(c β N t² / S²)` (proved via Trotter grid-kernel simultaneous drift shear and symmetrized semigroup Cauchy–Schwarz / AM–GM), and `superfluidFraction3 v L T N = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N) ∈ [0, 1]`.

2. **Proposition 3.1** (`BoseSuperfluid.prop_3_1_closed_routes`) — **unconditional (no external hypotheses).**
   Built from `BoseSuperfluid/Vendor/OAI/{Vertex,StarOffsets,RoundBox}.lean` (Apache-2.0 vendored Timár 3D exterior-shell connectivity from `openai/math@1581d4cb`, adapted to Lean v4.35.0 with narrowed Mathlib imports), `BoseSuperfluid/Routes/{Defs,Skeleton,ShellDetours,Prop31}.lean`, and `Proofs/Elementary.lean`. Proves the folded translated `2^{-ℓ/4}` dyadic skeleton first-moment and conditional future-sum bounds (3.5)–(3.7), deterministic skeleton encounter comparisons (3.8), exterior `∗`-shell detours around bad clusters, minimum-length unit-winding simple cycle extraction, encounter charging (3.9), DFS rooted lattice-animal counting, unconditional rejection bound `≤ δ_rej`, and disjoint-cluster animal expansion yielding `E[1_{E₂}(e^{κ J_R(γ, γ')} - 1)] ≤ C / n`.

## Additional conditional theorems proved in the library (`BoseSuperfluid/Paper/Statements.lean`)

These four theorems are proved in the library (checked by `check.sh` and `PrintAxioms.lean`) and are not included in `RegistryChallenge.lean` / `comparator.json`:

3. **Theorem 1.1(b)** (`BoseSuperfluid.thm_1_1_b_concrete`) — **conditional only on `PriceSupercriticalRatio` (`[Pri26, Section 2, Proposition 3, Steps 2–6]`).**
   Built from `BoseSuperfluid/Model3D/{CycleSum3,CycleExpansion3D}.lean` and `Proofs/{Series,Transition}.lean`. Proves repulsive interaction monotonicity decoupling `planeKernel3_le_free_mul_sub`, exact free `k`-cycle 3D Gaussian convolution, `E[W²] ≤ cycleSeries` on the concrete 3D Bose gas, and `0 ≤ superfluidFraction3 v L T N ≤ C L⁵ e^{-γ L}` and `superfluidFraction3 v L T N → 0` for `T ≥ (1 + ε) T_id(ρ)`.

4. **Theorem 1.1(a)** (`BoseSuperfluid.thm_1_1_a_concrete`) — **conditional on `PriceSubcriticalInputs`.**
   Built from `BoseSuperfluid/Subcritical/{Lemma41,Lemma42,Prop43,Theorem11a}.lean`, `Routes/Prop31.lean`, `Model3D/Winding3D.lean`, and `Proofs/{Variance,Deepening,Overlap,Transition}.lean`. Actively invokes `extract_dilute_subsequence`, `windingInputs_concrete` (via `Measure.map W μ = Measure.map Wmodel μW`), `prop_3_1_closed_routes_proof`, `grid_scale_bounds`, `lemma_4_1_from_perm_factorization`, `lemma_4_2_full`, `prop_4_3_i_proof`, `unpinned_overlap_algebra`, `prop_4_3_ii_assembly`, and `thm_1_1_a_proof`.

5. **Theorem 1.1** (`BoseSuperfluid.thm_1_1_concrete`) — combines `thm_1_1_a_concrete` and `thm_1_1_b_concrete` with `ρ₀ = min ρ₁ ρ₂`.

6. **Corollary 1.2** (`BoseSuperfluid.cor_1_2_concrete`) — combines `superfluidFraction3_bounds`, `thm_1_1_concrete`, `cor_1_2_proof`, and `PriceBEC HasBEC` (`[Pri26, Corollary 2]`).

## Proved supporting theorems of Section 4 (`BoseSuperfluid/Subcritical/*` and `Proofs/*`)

- `Subcritical.extract_dilute_subsequence`: Section 4.1 contradiction subsequence extraction for `(β_k, β_k u_k)`.
- `Subcritical.short_lift_unique`: uniqueness of the short torus lift for `10r`-confined arms when `S > 40r`.
- `Subcritical.perm_sum_factorize`, `perm_prod_uncorr`, `lemma_4_1_from_perm_factorization`, `lemma_4_1_condIndep`: bipartite permanent factorization, conditional uncorrelatedness, and the variance inequality (4.3).
- `Subcritical.grid_scale_bounds`, `cycle_distinct_pred_succ`, `cycle_length_ge`, `lemma_4_2_step`, `lemma_4_2_full`: hierarchical `b₀`-grid scaling (4.4), zero-terminal-block closed-cycle geometry, per-level coloring bound (4.7), and downward iteration to (4.5).
- `Subcritical.sepInd_comp_perm`, `cyclic_normalizer_eq`, `prop_4_3_i`, `cyclic_short_lift_sum`: unordered-set `s₀`-separation invariance, equal conditional normalizers for Copy 0 and Copy 1, marginal identity `E[(L₁ - L₀) E[X | 𝓕]] = 0`, and exact cyclic short-lift winding shift `∑_j (Δ_j)_0 = S`.
- `Subcritical.unpinned_overlap_algebra`, `label_coincidence_prod_le`, `prop_4_3_ii_assembly`, `thm_1_1_a_step`: check-deletion exponential algebra, independent label-coincidence MGF bound, quantifier-order chi-square assembly, and Cauchy–Schwarz variance lower bound.

## What remains outside Lean (explicit typed hypotheses)

Lean's library has no Feynman–Kac Brownian-bridge path measure, formalization of Liam Price `[Pri26]`, or canonical one-body reduced density matrix for Bose–Einstein condensation:

- `PriceSupercriticalRatio` enters as a typed hypothesis for `[Pri26, Section 2, Proposition 3, Steps 2–6]` (including its `β`-uniformity argued in Section 5).
- `PriceSubcriticalInputs` enters as a typed hypothesis encapsulating `[Pri26, Lemma 10, Sections 8.2, 9.1–9.3, 10, 11.2–11.3]` together with the path-space coupling steps of Section 4 linking the continuum Brownian-bridge law to `W = w₀ + X + Y`, bipartite permanent conditional expectations, multiscale portal counts `I_j`, and coupled cyclic-reassignment densities `(L₀, L₁)`.
- `PriceBEC` enters as a typed hypothesis for `[Pri26, Corollary 2]` on an abstract predicate `HasBEC : ℝ → ℝ → Prop`.

## Comparing the statements and verification

[RegistryChallenge.lean](RegistryChallenge.lean) repeats the definitions from `BoseSuperfluid/Defs/Basic.lean` and the two unconditional headline statements (`lemma_2_1_concrete` and `prop_3_1_closed_routes`) with open proof bodies, importing Mathlib only. [RegistrySolution.lean](RegistrySolution.lean) imports `BoseSuperfluid`, and [comparator.json](comparator.json) configures `lake comparator` with `enable_nanoda: true`.

We built the project with Lean 4.35.0 and Mathlib v4.35.0. For all 28 declarations audited in `CLAIM_MAP.tsv` and listed in `PrintAxioms.lean`, `#print axioms` reported only `propext`, `Classical.choice`, and `Quot.sound`.

`lake comparator --config=comparator.json` and `lake comparator --config=comparator.json --paranoid` accepted both compared statements using Lean's default kernel, Lean's paranoid kernel, NanoDa 0.4.32, Lean4Lean, con-ron, and con-leche. Comparator verifies that the proved theorems match the Lean statements in `RegistryChallenge.lean` using only the permitted axioms; correspondence with the paper was checked separately.
