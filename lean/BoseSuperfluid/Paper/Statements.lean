-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import BoseSuperfluid.Model3D.MainTheorems

/-!
# Main formalized results of the paper

States the six headline results proved on the concrete three-dimensional continuum Bose gas model
`partitionFunction3 v L T N` / `superfluidFraction3 v L T N` and on the discrete 3D torus
`(ℤ / nℤ)³` (all definitions in `BoseSuperfluid.Defs.Basic`):

1. `lemma_2_1_concrete`: **Lemma 2.1 (i)–(iii)** — unconditional Pollock–Ceperley winding-variance
   identity, sub-Gaussian winding MGF bound, and `0 ≤ f_s(N, L, T) ≤ 1` for any measurable
   nonnegative pair potential `v : ℝ → [0, ∞]`.
2. `prop_3_1_closed_routes`: **Proposition 3.1** — unconditional randomized construction of simple
   winding-`(1, 0, 0)` good cycles on `(ℤ / nℤ)³` with rejection probability at most `δ_rej` and
   `O(1 / n)` exponential encounter excess.
3. `thm_1_1_a_concrete`: **Theorem 1.1(a)** — `liminf f_s(N, L, T) > 0` below `(1 - ε) T_id(ρ)` for
   any admissible interaction `(v, a)`, given `PriceSubcriticalInputs` (`SubcriticalBundle`, which
   assumes both cited `[Pri26]` inputs plus `Re Z(0) > 0` and this paper's Section 4 path-space
   realization interfaces from Lemmas 4.1–4.2 and Proposition 4.3, while Lean proves coarse
   Proposition 3.1 transfer, per-level bound (4.7), `I_fine ≤ (61^3 C₂) b₀ I_1`, equal
   `𝓕`-marginals, `≥ 1/2` incoming winding shift, two-draw `E[(L_i - 1)²]` identity, and
   label-coincidence conditional MGF bound).
4. `thm_1_1_b_concrete`: **Theorem 1.1(b)** — exponential decay `0 ≤ f_s(N, L, T) ≤ C L⁵ e^{-γ L}`
   and `f_s → 0` above `(1 + ε) T_id(ρ)` for any admissible interaction `(v, a)`, given only the
   cited pointwise/local ratio bound `PriceSupercriticalPointwise` (`[Pri26, Prop. 3, Steps 2–6]`,
   with `β`-uniformity proved in `Model3D.beta_uniform_supercritical_ratio`).
5. `thm_1_1_concrete`: **Theorem 1.1** — both regimes with a single density threshold `ρ₀(ε) > 0`,
   given `PriceSubcriticalInputs` and `PriceSupercriticalPointwise`.
6. `cor_1_2_concrete`: **Corollary 1.2** — `T_s^-(ρ) / T_id(ρ) → 1`, `T_s^+(ρ) / T_id(ρ) → 1`, and
   simultaneous coexistence with Bose–Einstein condensation, given eventual positivity of
   `(partitionFunction3 v L T N 0).re` below some `ρ_max > 0` (`hZpos`), `PriceSubcriticalInputs`,
   `PriceSupercriticalPointwise`, and `PriceBEC` (`[Pri26, Cor. 2]`).
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open BoseSuperfluid.Routes BoseSuperfluid.Subcritical

/-- **Lemma 2.1 (i)–(iii)** on the concrete 3D continuum Bose gas `partitionFunction3 v L T N` and
`superfluidFraction3 v L T N`: for any measurable nonnegative pair potential `v : ℝ → [0, ∞]`,
box side `L > 0`, temperature `T > 0`, density `ρ > 0`, particle number `N > 0` with positive
untwisted canonical partition function `(partitionFunction3 v L T N 0).re > 0`, there exists a
probability space `(Ω, μ)` carrying a measurable winding random variable `W : Ω → ℝ` such that:
- (i) `Z_{N,L}(T, θ)` is real-valued (`Im Z_{N,L}(T, θ) = 0`) and
  `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) · E[e^{i θ W}]` for every real `θ`;
- (ii) `E[e^{t W}] < ∞` and `E[e^{t W}] ≤ exp(c β N t² / S²)` for every real `t`;
- (iii) `f_s(N, L, T) = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N)` and `0 ≤ f_s(N, L, T) ≤ 1`.
Unconditional (zero external hypotheses). -/
theorem lemma_2_1_concrete {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (W : Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable W ∧
      (∀ θ : ℝ, (partitionFunction3 v L T N θ).im = 0) ∧
      (∀ θ : ℝ, partitionFunction3 v L T N θ =
        partitionFunction3 v L T N 0 * complexMGF W μ (θ * Complex.I)) ∧
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) ∧
      (∀ t : ℝ, mgf W μ t ≤ Real.exp (cConst * betaR ρ T * N * t ^ 2 / boxS ρ L ^ 2)) ∧
      superfluidFraction3 v L T N = L ^ 2 * variance W μ / (2 * T⁻¹ * N) ∧
      superfluidFraction3 v L T N = boxS ρ L ^ 2 * variance W μ / (2 * cConst * betaR ρ T * N) ∧
      0 ≤ superfluidFraction3 v L T N ∧ superfluidFraction3 v L T N ≤ 1 :=
  Model3D.lemma_2_1_concrete_proof hv hL hT hρ hN hZ0

/-- **Proposition 3.1**: for every integer `R ≥ 1` and every `δ_rej ∈ (0, 1)`, there exist
constants `p₀, κ > 0`, `C ≥ 0`, and `n₀ ≥ 40 (R + 2)` such that for every `n ≥ n₀` there exist a
probability space `(Σ, ν)` and a measurable randomized routing kernel
`route : Finset (Lorus n) → Σ → Option (List (Lorus n))` such that:
- whenever `route D σ = some π`, `π` is a simple nearest-neighbor oriented good cycle in
  `(ℤ / nℤ)³ \ D` of exact winding vector `(1, 0, 0)` (`IsGoodWindingCycle D π`);
- (i) for every probability space `(Ω, μ)` and measurable random bad set `D : Ω → Finset (Lorus n)`
  obeying `HasExpBadBound μ D p` with `0 ≤ p ≤ p₀`, the rejection probability is at most `δ_rej`;
- (ii) for two independent draws from `ν` in the same environment `D`,
  `E[1_{E₂} (exp(κ J_R(π, π')) - 1)] ≤ C / n`.
Unconditional (zero external hypotheses). -/
theorem prop_3_1_closed_routes (R : ℕ) (hR : 1 ≤ R) (δ_rej : ℝ)
    (hδ0 : 0 < δ_rej) (hδ1 : δ_rej < 1) :
    ∃ (p₀ κ C : ℝ) (n₀ : ℕ), 0 < p₀ ∧ 0 < κ ∧ 0 ≤ C ∧ 40 * (R + 2) ≤ n₀ ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∃ (Aux : Type) (_ : MeasurableSpace Aux) (ν : Measure Aux)
          (route : Finset (Lorus n) → Aux → Option (List (Lorus n))),
          IsProbabilityMeasure ν ∧
          (∀ D, Measurable (route D)) ∧
          (∀ D σ γ, route D σ = some γ → IsGoodWindingCycle D γ) ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (D : Ω → Finset (Lorus n)), Measurable D →
            ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
              (μ.prod ν).real {x | route (D x.1) x.2 = none} ≤ δ_rej ∧
              ∫ x in {x : Ω × (Aux × Aux) |
                  (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome},
                (Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
                  | some γ, some γ' => encounterCount R γ γ'
                  | _, _ => 0 : ℕ) : ℝ)) - 1)
                ∂(μ.prod (ν.prod ν)) ≤ C / (n : ℝ) :=
  Routes.prop_3_1_closed_routes_proof R hR δ_rej hδ0 hδ1

/-- **Theorem 1.1(a)** on the concrete 3D continuum Bose gas `superfluidFraction3 v L T N`:
for any admissible interaction `(v, a)` (hard spheres of exclusion diameter `a > 0`, or bounded
measurable nonnegative radial finite-range pair potential with positive s-wave scattering length
`a > 0`), given `PriceSubcriticalInputs v a` (`SubcriticalBundle`, encapsulating cited `[Pri26]`
subcritical inputs, `Re Z(0) > 0`, and Section 4 path-space realization interfaces from Lemmas
4.1–4.2 and Proposition 4.3), for every `ε ∈ (0, 1)` there exists `ρ₀ > 0` such that for every
`0 < ρ < ρ₀` and every `0 < T ≤ (1 - ε) T_id(ρ)`,
`liminf_{L → ∞, N/L³ → ρ} superfluidFraction3 v L T N > 0`. -/
theorem thm_1_1_a_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hPrice : PriceSubcriticalInputs v a) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, ∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
      0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) :=
  Subcritical.thm_1_1_a_concrete v a hv hPrice ε hε

/-- **Theorem 1.1(b)** on the concrete 3D continuum Bose gas `superfluidFraction3 v L T N`:
for any admissible interaction `(v, a)`, given only the cited pointwise/local partition-function
ratio bound `PriceSupercriticalPointwise v a` (`[Pri26, Section 2, Proposition 3, Steps 2–6]`,
with `β`-uniformity proved in Lean via `Model3D.beta_uniform_supercritical_ratio`), for every
`ε ∈ (0, 1)` there exists `ρ₀ > 0` such that for every `0 < ρ < ρ₀` and every
`T ≥ (1 + ε) T_id(ρ)`, there exist `C, γ > 0` with
`0 ≤ superfluidFraction3 v L T N ≤ C L⁵ e^{-γ L}` eventually along `thermoLimit ρ`, and in
particular `superfluidFraction3 v L T N → 0`. -/
theorem thm_1_1_b_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hPrice : PriceSupercriticalPointwise v a) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, ∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
      (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        0 ≤ superfluidFraction3 v p.2 T p.1 ∧
        superfluidFraction3 v p.2 T p.1 ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
      Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0) :=
  Model3D.thm_1_1_b_concrete v a hv hPrice ε hε

/-- **Theorem 1.1 (both parts, single `ρ₀` per `ε`)** on the concrete 3D continuum Bose gas
`superfluidFraction3 v L T N`: for any admissible interaction `(v, a)`, given
`PriceSubcriticalInputs v a` and `PriceSupercriticalPointwise v a`, for every `ε ∈ (0, 1)` there exists
`ρ₀ > 0` such that for every `0 < ρ < ρ₀`, both Theorem 1.1(a) (for `0 < T ≤ (1 - ε) T_id(ρ)`) and
Theorem 1.1(b) (for `T ≥ (1 + ε) T_id(ρ)`) hold. -/
theorem thm_1_1_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hSub : PriceSubcriticalInputs v a) (hSup : PriceSupercriticalPointwise v a)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ)) ∧
      (∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
        (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          0 ≤ superfluidFraction3 v p.2 T p.1 ∧
          superfluidFraction3 v p.2 T p.1 ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
        Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0)) :=
  Model3D.thm_1_1_concrete v a hv hSub hSup ε hε

/-- **Corollary 1.2** on the concrete 3D continuum Bose gas `superfluidFraction3 v L T N`:
for any admissible interaction `(v, a)`, assuming positivity of the untwisted canonical partition
function `(partitionFunction3 v L T N 0).re > 0` eventually along `thermoLimit ρ` for all `T > 0`
and `0 < ρ < ρmax`, together with `PriceSubcriticalInputs v a`, `PriceSupercriticalPointwise v a`, and
`PriceBEC HasBEC` (`[Pri26, Corollary 2]`):
1. `T_s^-(ρ) / T_id(ρ) → 1` and `T_s^+(ρ) / T_id(ρ) → 1` as `ρ ↓ 0`;
2. for every `ε ∈ (0, 1)` there exists `ρ₀ > 0` such that for all `0 < ρ < ρ₀`, the gas exhibits
   both positive superfluid fraction (`liminf f_s > 0`) and `HasBEC ρ T` for all
   `0 < T ≤ (1 - ε) T_id(ρ)`, and neither (`f_s → 0` and `¬ HasBEC ρ T`) for all
   `T ≥ (1 + ε) T_id(ρ)`. -/
theorem cor_1_2_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hZpos : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 < (partitionFunction3 v p.2 T p.1 0).re)
    (hSub : PriceSubcriticalInputs v a) (hSup : PriceSupercriticalPointwise v a)
    (HasBEC : ℝ → ℝ → Prop) (hBEC : PriceBEC HasBEC) :
    (Tendsto (fun ρ => TsMinus (fun N L T => superfluidFraction3 v L T N) ρ / Tid ρ)
        (𝓝[>] 0) (𝓝 1) ∧
     Tendsto (fun ρ => TsPlus (fun N L T => superfluidFraction3 v L T N) ρ / Tid ρ)
        (𝓝[>] 0) (𝓝 1)) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) ∧
        HasBEC ρ T) ∧
      (∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
        Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0) ∧
        ¬ HasBEC ρ T)) :=
  Model3D.cor_1_2_concrete v a hv hZpos hSub hSup HasBEC hBEC

end BoseSuperfluid
