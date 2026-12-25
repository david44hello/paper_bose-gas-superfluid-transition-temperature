<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved on the concrete three-dimensional continuum Bose gas model, given cited theorems from the literature ([Pri26]) and path-space coupling steps of this paper's own proof (scope exceptions listed below; Lemma 2.1 and Proposition 3.1 are proved unconditionally as stated in `RegistryChallenge.lean` with no external hypotheses, and no custom axioms are declared).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's own kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the two compared theorems (Lemma 2.1 and Proposition 3.1) are proved exactly as stated in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bose-gas-superfluid-transition-temperature/
<!-- LIVE-LINKS-END -->

# Lean 4 proofs: the superfluid transition temperature of the dilute Bose gas

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature).

This library proves Lemma 2.1 (i)–(iii) and Proposition 3.1 unconditionally as stated in [RegistryChallenge.lean](RegistryChallenge.lean) (the two compared statements), and additionally proves Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1, and Corollary 1.2 given explicit typed hypotheses for cited theorems of Price `[Pri26]` (Proposition 3, Lemma 10, Sections 8.2, 9.1–9.3, 10, 11.2–11.3, and Corollary 2) together with path-space coupling steps of this paper's Section 4 proof, the `β`-uniformity of the ratio bound argued in Section 5, and (for Corollary 1.2) positivity of the untwisted partition function below some density `ρ_max > 0`; those external inputs, the Hamiltonian operator `H_{N,L}(θ)` and its trace, and the canonical one-body reduced density matrix for Bose–Einstein condensation are not formalized in Lean. No custom axioms are declared.

## Compared unconditional theorems (`RegistryChallenge.lean`)

Two headline statements are compared in [RegistryChallenge.lean](RegistryChallenge.lean) and [comparator.json](comparator.json) with no external hypotheses and no custom axioms:

- **Lemma 2.1 (i)–(iii)** (`BoseSuperfluid.lemma_2_1_concrete`): on the concrete three-dimensional continuum Bose gas (`partitionFunction3` and `superfluidFraction3` on `(ℝ / Lℤ)³`, defined directly by the periodized Dyson-kernel winding sum rather than via a Hilbert-space Hamiltonian trace), for every measurable nonnegative pair potential `v : ℝ → [0, ∞]` whose untwisted partition function is positive (`Re Z_{N,L}(T, 0) > 0`), `Z_{N,L}(T, θ)` is real-valued and there exists a real random variable `W` on a probability space (the statement does not assert that `W` is integer-valued or identify it with Brownian-path winding) such that `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) E[e^{i θ W}]`, `E[e^{t W}] ≤ exp(c β N t² / S²)`, and `f_s(N, L, T) = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N) ∈ [0, 1]`.
- **Proposition 3.1** (`BoseSuperfluid.prop_3_1_closed_routes`): for every `R ≥ 1` and `δ_rej ∈ (0, 1)`, there exist `p₀, κ > 0`, `C ≥ 0`, and `n₀ ≥ 40(R + 2)` such that for every `n ≥ n₀` there is a measurable randomized routing kernel on `(ℤ / nℤ)³` outputting simple nearest-neighbor oriented good cycles of exact winding vector `(1, 0, 0)`. For every random bad set `D` satisfying `P(A ⊆ D) ≤ p^{|A|}` with `0 ≤ p ≤ p₀`, the kernel rejects with probability at most `δ_rej` and satisfies the `O(1 / n)` exponential encounter excess bound `E[1_{E₂}(e^{κ J_R(γ, γ')} - 1)] ≤ C / n` (folded `2^{-ℓ/4}` dyadic skeleton, Timár 3D exterior-shell detours vendored under Apache-2.0 from `openai/math`, minimum-length unit-winding cycle extraction, and disjoint-cluster animal expansion).

## Additional conditional theorems proved in the library (`BoseSuperfluid/Paper/Statements.lean`)

The library also proves the following conditional theorems on the concrete 3D continuum Bose gas (audited in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [PrintAxioms.lean](PrintAxioms.lean), not included in `RegistryChallenge.lean` / `comparator.json`), using explicit typed theorem hypotheses for cited results of Price `[Pri26]` and steps of this paper's proof that are not formalized in Lean (no custom axioms are declared):

- **Theorem 1.1(b)** (`BoseSuperfluid.thm_1_1_b_concrete`): proves the 3D continuum Feynman–Kac cycle-expansion decoupling, free `k`-cycle winding second-moment bound, and exponential series decay yielding `0 ≤ f_s(N, L, T) ≤ C L⁵ e^{-γ L}` and `f_s → 0` for `T ≥ (1 + ε) T_id(ρ)`, given `PriceSupercriticalRatio` (the ratio bound of `[Pri26, Proposition 3]`, its `β`-uniformity argued in Section 5, and positivity of `Z_N` for large systems).
- **Theorem 1.1(a)** (`BoseSuperfluid.thm_1_1_a_concrete`): proves `liminf f_s(N, L, T) > 0` for `0 < T ≤ (1 - ε) T_id(ρ)` given `PriceSubcriticalInputs`.
- **Theorem 1.1** (`BoseSuperfluid.thm_1_1_concrete`): combines both regimes with a single density threshold `ρ₀(ε) > 0`, given `PriceSubcriticalInputs` and `PriceSupercriticalRatio`.
- **Corollary 1.2** (`BoseSuperfluid.cor_1_2_concrete`): proves `T_s^-(ρ) / T_id(ρ) → 1`, `T_s^+(ρ) / T_id(ρ) → 1`, and simultaneous coexistence with Bose–Einstein condensation, given untwisted partition-function positivity below some packing density `ρ_max > 0`, `PriceSubcriticalInputs`, `PriceSupercriticalRatio`, and `PriceBEC` (`[Pri26, Corollary 2]`, parameterized by an abstract predicate `HasBEC : ℝ → ℝ → Prop`).

## Scope boundaries and unformalized inputs

Because Lean's library does not yet contain Feynman–Kac Brownian-bridge path measures, unbounded Schrödinger operators with trace-class heat semigroups, the multiscale arm-interaction and portal-hierarchy framework of `[Pri26]`, or the canonical one-body reduced density matrix for Bose–Einstein condensation, these external inputs are not formalized in Lean and enter strictly as explicit typed hypotheses in [BoseSuperfluid/Defs/Basic.lean](BoseSuperfluid/Defs/Basic.lean). In addition, the Hamiltonian `H_{N,L}(θ)` and its trace are not formalized; this gap is not a hypothesis but sits inside the definition of `partitionFunction3` as the periodized Dyson-kernel winding sum:

- `PriceSupercriticalRatio`: the ratio bound `Z_{N-k} / Z_N ≤ C₁ z^k` of `[Pri26, Section 2, Proposition 3, Steps 2–6]`, with its `β`-uniformity (argued in Section 5 of this paper), and positivity of `Z_N` for large systems.
- `PriceSubcriticalInputs`: encapsulates the cited subcritical path-space constructions of `[Pri26, Lemma 10, Sections 8.2, 9.1–9.3, 10, 11.2–11.3]` together with the path-space coupling steps of this paper's Section 4 proof: positivity of the untwisted partition function, the augmented decomposition `W = w₀ + X + Y`, bipartite permanent conditional expectations, the per-level bound (4.7) and fine-count comparison `I_fine ≤ C₃ b₀ I₁`, coupled cyclic-reassignment densities `(L₀, L₁)` with identical `𝓕`-marginals and expected shift `≥ 1/2`, the two-draw identity for `E[(L_i - 1)²]`, and check-deletion / label-coincidence bounds. The discrete, algebraic, combinatorial, and finite-dimensional cores of Section 4 are proved separately in `BoseSuperfluid/Subcritical/*` and `BoseSuperfluid/Proofs/*`.
- `PriceBEC`: the cited BEC transition statement `[Pri26, Corollary 2]` for an abstract predicate `HasBEC : ℝ → ℝ → Prop`; the canonical one-body reduced density matrix defining BEC is not formalized in Lean.

For the full theorem-by-theorem map, definitions, and proof guide, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the frozen statement hashes, scans all Lean sources for forbidden constructs, builds the library, and checks every mapped declaration in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) against Lean's kernel axiom reports. It ends with these lines:

       Audited 28 distinct declarations across 13 mapped rows (2 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

3. To run the statement comparator (`lake comparator` and `nanoda`) in this folder:

       export PATH="$(lean --print-prefix)/bin:$PATH"
       lake comparator --config=comparator.json
       lake comparator --config=comparator.json --paranoid

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
