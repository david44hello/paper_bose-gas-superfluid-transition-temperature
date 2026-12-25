-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance

/-!
# Dilute three-dimensional Bose gas: compared unconditional statements

The definitions come first, verbatim from `BoseSuperfluid/Defs/Basic.lean`. The two unconditional
headline theorems follow with open proofs (`lemma_2_1_concrete` for Lemma 2.1 (i)–(iii) on the
concrete 3D continuum Bose gas, and `prop_3_1_closed_routes` for Proposition 3.1 on `(ℤ / nℤ)³`).
The library `BoseSuperfluid` proves them under the same names using only Lean's three standard
axioms.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal Nat

/-! ## Concrete three-dimensional continuum Bose gas on `Λ_L = (ℝ / Lℤ)³` -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The period lattice vector `L u ∈ Lℤ³`. -/
noncomputable def period3 (L : ℝ) (u : Fin 3 → ℤ) : Space3 :=
  WithLp.toLp 2 fun i : Fin 3 => L * (u i : ℝ)

/-- The fundamental box `[0, L)³ ⊂ ℝ³`. -/
def cell3 (L : ℝ) : Set Space3 := {x : Space3 | ∀ i : Fin 3, x i ∈ Ico 0 L}

/-- The shortest Euclidean length `|z|_L` of a displacement on the torus `(ℝ / Lℤ)³`. -/
noncomputable def torusNorm3 (L : ℝ) (z : Space3) : ℝ :=
  ⨅ u : Fin 3 → ℤ, ‖z + period3 L u‖

/-- The 3D free heat kernel `(4πt)^{-3/2} exp(-|z|² / (4t))` of `exp(tΔ)` on `ℝ³` (`t > 0`). -/
noncomputable def heat3 (t : ℝ) (z : Space3) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z‖ ^ 2 / (4 * t))

section Kernels3D

variable {ι : Type*} [Fintype ι]

/-- The truncated pair-interaction potential energy `∑_{i < j} min(v, m)(|x_i - x_j|_L)`. -/
noncomputable def energy3 [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Space3) : ℝ :=
  2⁻¹ * ∑ i : ι, ∑ j : ι, if i = j then 0 else (min (v (torusNorm3 L (X i - X j))) m).toReal

/-- The free heat kernel of `exp(t ∑ Δ_i)` for particles indexed by `ι` on `ℝ³`. -/
noncomputable def freeKernel3 (t : ℝ) (X Y : ι → Space3) : ℝ :=
  ∏ i : ι, heat3 t (Y i - X i)

/-- Terms of the Dyson perturbation series of `exp(-t(-Δ + U))` on `(ℝ³)^ι` for a bounded
measurable nonnegative potential energy `U`. -/
noncomputable def dyson3 (U : (ι → Space3) → ℝ) :
    ℕ → ℝ → (ι → Space3) → (ι → Space3) → ℝ
  | 0, t, X, Y => freeKernel3 t X Y
  | k + 1, t, X, Y =>
      -∫ s in (0 : ℝ)..t, ∫ Q, freeKernel3 s X Q * U Q * dyson3 U k (t - s) Q Y

/-- The interacting heat kernel of `exp(-t(-Δ + U))` on `(ℝ³)^ι` for bounded measurable `U`. -/
noncomputable def boundedKernel3 (U : (ι → Space3) → ℝ) (t : ℝ) (X Y : ι → Space3) : ℝ :=
  ∑' k : ℕ, dyson3 U k t X Y

/-- The interacting heat kernel on `(ℝ³)^ι` with periodic interaction `v`, obtained as the
decreasing limit over truncations `min(v, m)`. -/
noncomputable def planeKernel3 [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t : ℝ) (X Y : ι → Space3) : ℝ :=
  ⨅ m : ℕ, boundedKernel3 (energy3 v L m) t X Y

/-- The twisted heat kernel of `exp(-t H_N(θ))` on the 3D torus `(ℝ / Lℤ)³` before symmetrization. -/
noncomputable def gibbsKernel3 [DecidableEq ι] (v : ℝ → ℝ≥0∞) (L t θ : ℝ)
    (X Y : ι → Space3) : ℂ :=
  ∑' u : ι → Fin 3 → ℤ,
    Complex.exp (Complex.I * (θ * ∑ i : ι, (X i - (Y i + period3 L (u i))) 0 / L : ℝ)) *
      (planeKernel3 v L t X (fun i => Y i + period3 L (u i)) : ℂ)

end Kernels3D

/-- The concrete canonical twisted partition function `Z_{N,L}(T, θ) = Tr(exp(-H_{N,L}(θ)/T))` on
the symmetric `N`-boson space over `(ℝ / Lℤ)³`. -/
noncomputable def partitionFunction3 (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  (N ! : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
    ∫ X in {X : Fin N → Space3 | ∀ i : Fin N, X i ∈ cell3 L},
      gibbsKernel3 v L (1 / T) θ X (X ∘ σ)

/-- The concrete finite-volume superfluid fraction `f_s(N, L, T)` of equation (1.2) for the 3D
Bose gas with interaction `v`:
`f_s(N, L, T) = (L² / (2N)) · ∂²/∂θ² (-T log Re Z_{N,L}(T, θ)) |_{θ = 0}`. -/
noncomputable def superfluidFraction3 (v : ℝ → ℝ≥0∞) (L T : ℝ) (N : ℕ) : ℝ :=
  L ^ 2 / (2 * N) *
    iteratedDeriv 2 (fun θ : ℝ => -T * Real.log (partitionFunction3 v L T N θ).re) 0

/-- The rescaled box side `S = L ρ^{1/3}` (equation (2.1)). -/
noncomputable def boxS (ρ L : ℝ) : ℝ := L * ρ ^ ((1 : ℝ) / 3)

/-- The constant `c = 1 / (4π)` (equation (2.1)). -/
noncomputable def cConst : ℝ := 1 / (4 * π)

/-- The rescaled inverse temperature `β = 4π ρ^{2/3} / T` (equation (2.1)). -/
noncomputable def betaR (ρ T : ℝ) : ℝ := 4 * π * ρ ^ ((2 : ℝ) / 3) / T

/-! ## Discrete 3D torus definitions for Proposition 3.1 (Section 3) -/

namespace Routes

/-- The three-dimensional discrete torus `ℒ_n = (ℤ / nℤ)³`. -/
abbrev Lorus (n : ℕ) : Type := Fin 3 → ZMod n

/-- Periodic `ℓ_∞` distance on `ℒ_n = (ℤ / nℤ)³`. -/
def torusDist {n : ℕ} [NeZero n] (x y : Lorus n) : ℕ :=
  Finset.univ.sup fun i : Fin 3 => min (ZMod.val (x i - y i)) (ZMod.val (y i - x i))

/-- Nearest-neighbor step on `ℤ³`: `x` and `y` differ by `±1` in one coordinate and agree in the
other two. -/
def intNearest (x y : Fin 3 → ℤ) : Prop :=
  ∃ i : Fin 3, (y i - x i = 1 ∨ y i - x i = -1) ∧ ∀ j : Fin 3, j ≠ i → y j = x j

/-- Signed step vector `d ∈ {±e_0, ±e_1, ±e_2}` between two nearest-neighbor vertices on `ℒ_n`
(for `n ≥ 3` this step vector is unique). -/
def isNearestStepOnTorus {n : ℕ} (x y : Lorus n) (d : Fin 3 → ℤ) : Prop :=
  intNearest 0 d ∧ ∀ i : Fin 3, y i = x i + (d i : ZMod n)

/-- A simple oriented nearest-neighbor cycle `γ` in `ℒ_n` of exact winding vector `(1, 0, 0)`,
represented by a nonempty nodup list of vertices whose cyclic consecutive steps sum to `(n, 0, 0)`
in `ℤ³` (i.e. winding `(1, 0, 0)` on `(ℤ/nℤ)³`), and all of whose vertices avoid the bad set `D`. -/
structure IsGoodWindingCycle {n : ℕ} (D : Finset (Lorus n)) (γ : List (Lorus n)) : Prop where
  nonempty : γ ≠ []
  nodup : γ.Nodup
  good : ∀ x ∈ γ, x ∉ D
  steps : ∃ ds : List (Fin 3 → ℤ),
    ds.length = γ.length ∧
    (∀ (k : ℕ) (hk : k < γ.length) (hdk : k < ds.length),
      isNearestStepOnTorus (γ[k]'hk)
        (γ[(k + 1) % γ.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil nonempty))) (ds[k]'hdk)) ∧
    (∀ i : Fin 3, (ds.map (fun d => d i)).sum = if i = 0 then (n : ℤ) else 0)

/-- Range-`R` encounter count `J_R(γ, γ')` of equation (3.1), counting each vertex of a simple
cycle once. -/
noncomputable def encounterCount {n : ℕ} [NeZero n] (R : ℕ) (γ γ' : List (Lorus n)) : ℕ :=
  ((γ.toFinset ×ˢ γ'.toFinset).filter fun p => torusDist p.1 p.2 ≤ R).card

/-- Joint exponential bad-set bound (equation (3.2)): `ℙ(A ⊆ 𝒟) ≤ p^{|A|}` for every
deterministic subset `A ⊆ ℒ_n`. -/
def HasExpBadBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (D : Ω → Finset (Lorus n)) (p : ℝ) : Prop :=
  ∀ A : Finset (Lorus n), μ.real {ω | A ⊆ D ω} ≤ p ^ A.card

instance instMeasurableSpaceZMod (n : ℕ) : MeasurableSpace (ZMod n) := ⊤
instance instMeasurableSpaceFinsetLorus (n : ℕ) : MeasurableSpace (Finset (Lorus n)) := ⊤
instance instMeasurableSpaceListLorus (n : ℕ) : MeasurableSpace (List (Lorus n)) := ⊤
instance instMeasurableSpaceOptionListLorus (n : ℕ) : MeasurableSpace (Option (List (Lorus n))) := ⊤

end Routes

/-! ## Compared unconditional theorems -/

open BoseSuperfluid.Routes

/-- **Lemma 2.1 (i)–(iii)** on the concrete 3D continuum Bose gas `partitionFunction3 v L T N` and
`superfluidFraction3 v L T N`: for any measurable nonnegative pair potential `v : ℝ → [0, ∞]`,
box side `L > 0`, temperature `T > 0`, density `ρ > 0`, particle number `N > 0` with positive
untwisted canonical partition function `(partitionFunction3 v L T N 0).re > 0`, there exists a
probability space `(Ω, μ)` carrying a measurable winding random variable `W : Ω → ℝ` such that:
- (i) `Z_{N,L}(T, θ)` is real-valued (`Im Z_{N,L}(T, θ) = 0`) and
  `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) · E[e^{i θ W}]` for every real `θ`;
- (ii) `E[e^{t W}] < ∞` and `E[e^{t W}] ≤ exp(c β N t² / S²)` for every real `t`;
- (iii) `f_s(N, L, T) = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N)` and `0 ≤ f_s(N, L, T) ≤ 1`.
Unconditional (no external hypotheses). -/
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
      0 ≤ superfluidFraction3 v L T N ∧ superfluidFraction3 v L T N ≤ 1 := by
  sorry

/-- **Proposition 3.1**: for every integer `R ≥ 1` and every `δ_rej ∈ (0, 1)`, there exist
constants `p₀, κ > 0`, `C ≥ 0`, and `n₀ ≥ 40 (R + 2)` such that for every `n ≥ n₀` there exist a
probability space `(Aux, ν)` and a measurable randomized routing kernel
`route : Finset (Lorus n) → Aux → Option (List (Lorus n))` such that:
- whenever `route D σ = some γ`, `γ` is a simple nearest-neighbor oriented good cycle in
  `(ℤ / nℤ)³ \ D` of exact winding vector `(1, 0, 0)` (`IsGoodWindingCycle D γ`);
- (i) for every probability space `(Ω, μ)` and measurable random bad set `D : Ω → Finset (Lorus n)`
  obeying `HasExpBadBound μ D p` with `0 ≤ p ≤ p₀`, the rejection probability is at most `δ_rej`;
- (ii) for two independent draws from `ν` in the same environment `D`,
  `E[1_{E₂} (exp(κ J_R(γ, γ')) - 1)] ≤ C / n`.
Unconditional (no external hypotheses). -/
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
                ∂(μ.prod (ν.prod ν)) ≤ C / (n : ℝ) := by
  sorry

end BoseSuperfluid
