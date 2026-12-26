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
# The dilute three-dimensional Bose gas: concrete model and thermodynamic quantities

Units `ħ = 2m = k_B = 1` on the three-dimensional periodic torus `Λ_L = (ℝ / Lℤ)³`.

This file defines:
1. The concrete 3D continuum Bose gas model for both hard spheres (exclusion diameter `a > 0`,
   encoded by `v(r) = ∞` for `r ≤ a`) and bounded measurable nonnegative radial finite-range
   pair potentials `v` with positive s-wave scattering length `a > 0`:
   - Dyson series `dyson3`, bounded-potential kernel `boundedKernel3`, monotone truncation limit
     `planeKernel3`, twisted torus kernel `gibbsKernel3`, canonical twisted partition function
     `partitionFunction3`, and finite-volume superfluid fraction `superfluidFraction3`.
2. Thermodynamic scaling quantities (`zeta32`, `Tid`, `thermoLimit`, `boxS`, `cConst`, `betaR`,
   `TsMinus`, `TsPlus`, `wnorm`, `gamma0`, `cycleSeries`).
3. Typed external hypotheses for the cited results of Liam Price [Pri26] (`PriceSupercriticalRatio`,
   `PriceBEC`), plus the finite-volume interface predicates used by the abstract deduction steps.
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

/-! ## Admissible interactions, thermodynamic scaling quantities, and library interfaces -/

/-- Interaction type (i): hard spheres of exclusion diameter `a > 0`, encoded as an extended
radial pair potential `v : ℝ → [0, ∞]` equal to `∞` on `r ≤ a` and `0` on `r > a`. -/
def IsHardSphere (a : ℝ) (v : ℝ → ℝ≥0∞) : Prop :=
  0 < a ∧ ∀ r : ℝ, v r = if r ≤ a then ⊤ else 0

/-- The zero-energy scattering equation `(-2Δ + v) f = 0` with `f(x) = 1 - a / |x|` outside the
interaction range, written in integral form for a nonnegative radial pair potential `v` on `ℝ³`. -/
def IsScattering3 (v : ℝ → ℝ≥0∞) (f : Space3 → ℝ) (a : ℝ) : Prop :=
  Measurable f ∧ (∀ x : Space3, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x : Space3, f x = 1 - (8 * Real.pi)⁻¹ * ∫ y : Space3, (v ‖y‖).toReal * f y / ‖x - y‖) ∧
    8 * Real.pi * a = ∫ y : Space3, (v ‖y‖).toReal * f y

/-- Interaction type (ii): a bounded, measurable, nonnegative, radial, finite-range pair potential
`v : ℝ → [0, ∞]` with range `R₀ > 0`, nonzero on a set of positive 3D Lebesgue measure, and
strictly positive s-wave scattering length `a > 0`. -/
structure IsSoftPotential (v : ℝ → ℝ≥0∞) (R₀ a : ℝ) : Prop where
  range_pos : 0 < R₀
  scat_pos : 0 < a
  measurable : Measurable v
  bounded : ∃ B : ℝ, ∀ r : ℝ, v r ≤ ENNReal.ofReal B
  finite_range : ∀ r : ℝ, R₀ < r → v r = 0
  nonzero : volume {x : Space3 | v ‖x‖ ≠ 0} ≠ 0
  scattering : ∃ f : Space3 → ℝ, IsScattering3 v f a

/-- An admissible interaction of Section 1.1: either type (i) hard spheres of diameter `a > 0`,
or type (ii) a soft repulsive finite-range pair potential with positive scattering length `a > 0`. -/
def IsAdmissibleInteraction (v : ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  IsHardSphere a v ∨ ∃ R₀ : ℝ, IsSoftPotential v R₀ a

/-- `ζ(3/2) = ∑_{k ≥ 1} k^{-3/2}`. -/
noncomputable def zeta32 : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))

/-- The ideal-gas condensation temperature `T_id(ρ) = 4π (ρ / ζ(3/2))^{2/3}` (equation (1.3)). -/
noncomputable def Tid (ρ : ℝ) : ℝ := 4 * π * (ρ / zeta32) ^ ((2 : ℝ) / 3)

/-- The twisted free energy `F(θ) = -T log Z(θ)`. -/
noncomputable def freeEnergy (Z : ℝ → ℝ) (T : ℝ) (θ : ℝ) : ℝ := -T * Real.log (Z θ)

/-- The finite-volume superfluid fraction (1.2):
`f_s(N, L, T) = (L² / (2N)) · ∂²F/∂θ² at θ = 0`, for the twisted partition function `Z`. -/
noncomputable def superfluidFraction (Z : ℝ → ℝ) (N : ℕ) (L T : ℝ) : ℝ :=
  L ^ 2 / (2 * N) * iteratedDeriv 2 (freeEnergy Z T) 0

/-- The thermodynamic limit `L → ∞`, `N / L³ → ρ`, as a filter on pairs `(N, L)`. -/
noncomputable def thermoLimit (ρ : ℝ) : Filter (ℕ × ℝ) :=
  Filter.comap (fun p : ℕ × ℝ => (p.2, (p.1 : ℝ) / p.2 ^ 3)) (atTop ×ˢ 𝓝 ρ)

/-- The lower transition temperature `T_s^-(ρ)` of Corollary 1.2 (Lean's `sSup ∅ = 0`). -/
noncomputable def TsMinus (fs : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  sSup {T₀ : ℝ | 0 < T₀ ∧
    ∀ T ∈ Set.Ioc 0 T₀, 0 < liminf (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ)}

/-- The upper transition temperature `T_s^+(ρ)` of Corollary 1.2 (Lean's `sSup ∅ = 0`). -/
noncomputable def TsPlus (fs : ℕ → ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  sSup {T : ℝ | 0 < T ∧ 0 < limsup (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ)}

/-- The Euclidean length `|w|` of a winding vector `w ∈ ℤ³`. -/
noncomputable def wnorm (w : Fin 3 → ℤ) : ℝ := Real.sqrt (∑ i, ((w i : ℤ) : ℝ) ^ 2)

/-- The decay rate `γ₀ = (1/2) √(2π |log z| / β)` of Section 5. -/
noncomputable def gamma0 (β z : ℝ) : ℝ := Real.sqrt (2 * π * |Real.log z| / β) / 2

/-- The right side of the cycle-expansion bound of Section 5 for `E[W²]`:
`N ∑_{k=1}^{N} ∑_{w ∈ ℤ³ \ {0}} |w|² · (1/k) · (Z_{N-k} / Z_N) · S³ (kβ)^{-3/2} e^{-π S² |w|² / (kβ)}`,
where `Z j` is the untwisted `j`-particle partition function. -/
noncomputable def cycleSeries (Z : ℕ → ℝ) (N : ℕ) (S β : ℝ) : ℝ :=
  N * ∑ k ∈ Finset.Icc 1 N, ∑' w : Fin 3 → ℤ,
    if w = 0 then 0 else
      wnorm w ^ 2 * ((1 / (k : ℝ)) * (Z (N - k) / Z N) * S ^ 3 * ((k : ℝ) * β) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β))))

/-! ## Cited external inputs from Liam Price [Pri26] -/

/-- **Cited input ([Pri26, Section 2, Proposition 3, Steps 2–6], equation (5.1))**:
Above `(1 + ε) T_id(ρ)` (equivalently `ζ(3/2) β^{-3/2} ≥ 1 + δ'`), for sufficiently small dilute
parameter `u = a ρ^{1/3} < u₀`, the canonical partition functions satisfy the `β`-uniform
geometric ratio bound `Z_{N-k} / Z_N ≤ C₁ z^k` (`1 ≤ k ≤ N`, `z ∈ (0, 1)`) for all sufficiently
large `L` along `N / L³ → ρ`. -/
def PriceSupercriticalRatio (v : ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  ∀ δ' : ℝ, 0 < δ' → ∃ u₀ > 0, ∃ C₁ > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1,
    ∀ ρ : ℝ, 0 < ρ → a * ρ ^ ((1 : ℝ) / 3) < u₀ →
      ∀ T : ℝ, 0 < T → 1 + δ' ≤ zeta32 * (betaR ρ T) ^ (-(3 / 2 : ℝ)) →
        ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          0 < (partitionFunction3 v p.2 T p.1 0).re ∧
          ∀ k ∈ Finset.Icc 1 p.1,
            (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
              C₁ * z ^ k

/-- **Cited input ([Pri26, Corollary 2])**:
Macroscopic Bose–Einstein condensation holds below `(1 - ε) T_id(ρ)` and fails above
`(1 + ε) T_id(ρ)` for all sufficiently small densities `ρ > 0`. Parameterized by a predicate
`HasBEC ρ T` representing macroscopic occupation of the zero-momentum orbital in the canonical
Gibbs state at `(ρ, T)`. -/
def PriceBEC (HasBEC : ℝ → ℝ → Prop) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
    (∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ → HasBEC ρ T) ∧
    (∀ T : ℝ, (1 + ε) * Tid ρ ≤ T → ¬ HasBEC ρ T)

/-! ## Finite-volume interface predicates (used by abstract deduction theorems) -/

/-- Lemma 2.1 (i)–(ii) for one finite system: a probability space carrying the winding number `W`
with `Z(θ) / Z(0) = E[e^{iθW}]` for real `θ` and the sub-Gaussian bound
`E[e^{tW}] ≤ exp(c β N t² / S²)`. -/
def WindingInputs (Z : ℝ → ℝ) (N : ℕ) (S c β : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (W : Ω → ℝ),
    IsProbabilityMeasure μ ∧ Measurable W ∧ 0 < Z 0 ∧
    (∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I)) ∧
    (∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) ∧
    (∀ t : ℝ, mgf W μ t ≤ Real.exp (c * β * N * t ^ 2 / S ^ 2))

/-- The inputs of the proof of Theorem 1.1(a) for one finite system: Lemma 2.1 (i)–(ii) for `W`,
the decomposition `W = w₀(𝓕) + X + Y` of Lemma 4.1 with `X`, `Y` conditionally uncorrelated
given `𝓕` (written `m`), and the two coupled densities `L₀`, `L₁` of Proposition 4.3 with
chi-square bound `C₀ / n`. -/
def SubcriticalInputs (Z : ℝ → ℝ) (N : ℕ) (S c β C0 n : ℝ) : Prop :=
  ∃ (Ω : Type) (m₀ m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (W w0 X Y L0 L1 : Ω → ℝ),
    IsProbabilityMeasure μ ∧ m ≤ m₀ ∧ Measurable[m₀] W ∧ 0 < Z 0 ∧
    (∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I)) ∧
    (∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) ∧
    (∀ t : ℝ, mgf W μ t ≤ Real.exp (c * β * N * t ^ 2 / S ^ 2)) ∧
    W = w0 + X + Y ∧ StronglyMeasurable[m] w0 ∧
    MemLp w0 2 μ ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] ∧
    MemLp L0 2 μ ∧ MemLp L1 2 μ ∧
    ∫ ω, (L0 ω - 1) ^ 2 ∂μ ≤ C0 / n ∧ ∫ ω, (L1 ω - 1) ^ 2 ∂μ ≤ C0 / n ∧
    ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0 ∧
    1 / 2 ≤ ∫ ω, (L1 ω - L0 ω) * X ω ∂μ

/-- The inputs of the proof of Theorem 1.1(b) for one finite system: Lemma 2.1 (i)–(ii) for `W`
and the cycle-expansion bound `E[W²] ≤ cycleSeries` of Section 5, where `Zj j` is the untwisted
`j`-particle partition function at the same box and temperature. -/
def SupercriticalInputs (Z : ℝ → ℝ) (Zj : ℕ → ℝ) (N : ℕ) (S c β : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (W : Ω → ℝ),
    IsProbabilityMeasure μ ∧ Measurable W ∧ 0 < Z 0 ∧
    (∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I)) ∧
    (∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) ∧
    (∀ t : ℝ, mgf W μ t ≤ Real.exp (c * β * N * t ^ 2 / S ^ 2)) ∧
    ∫ ω, W ω ^ 2 ∂μ ≤ cycleSeries Zj N S β

/-! ## Subcritical hierarchical grid and cited `[Pri26]` interface (Section 4) -/

namespace Subcritical

open Routes

/-- The permanent of an `m × m` real matrix: `per(M) = ∑_{σ ∈ S_m} ∏_i M_{i, σ(i)}`. -/
def matPerm {m : ℕ} (M : Fin m → Fin m → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, M i (σ i)

/-- Hierarchical `b₀`-grid parameters (Section 4.2):
`J_hi = ⌊log_{b₀}(S / (A K))⌋`, `n = b₀ ^ J_hi`, `H = S / n`, `J = ⌊log_{b₀}(H / r_*)⌋`,
`r = H / b₀ ^ J`. -/
noncomputable def gridJHi (b0 : ℕ) (A K S : ℝ) : ℕ :=
  Nat.floor (Real.logb (b0 : ℝ) (S / (A * K)))

noncomputable def gridN (b0 : ℕ) (A K S : ℝ) : ℕ := b0 ^ gridJHi b0 A K S

noncomputable def gridH (b0 : ℕ) (A K S : ℝ) : ℝ := S / (gridN b0 A K S : ℝ)

noncomputable def gridJ (b0 : ℕ) (A K S rstar : ℝ) : ℕ :=
  Nat.floor (Real.logb (b0 : ℝ) (gridH b0 A K S / rstar))

noncomputable def gridR (b0 : ℕ) (A K S rstar : ℝ) : ℝ :=
  gridH b0 A K S / ((b0 : ℝ) ^ gridJ b0 A K S rstar)

/-- A dilute subcritical subsequence `(ρ_k, T_k)` as extracted in Section 4.1 ([Pri26, Sec. 6]):
`ρ_k > 0`, `ρ_k → 0`, `0 < T_k ≤ (1 - ε) T_id(ρ_k)`, the rescaled inverse temperature `β_k`
either converges to a finite limit or diverges to `+∞`, and `β_k u_k` either converges to `0`
or stays bounded below by a positive constant. -/
structure DiluteSubcriticalSeq (a ε : ℝ) where
  ρ : ℕ → ℝ
  T : ℕ → ℝ
  hρ_pos : ∀ k, 0 < ρ k
  hρ_zero : Tendsto ρ atTop (𝓝 0)
  hT_pos : ∀ k, 0 < T k
  hT_sub : ∀ k, T k ≤ (1 - ε) * Tid (ρ k)
  hβ_regime : (∃ βlim : ℝ, Tendsto (fun k => betaR (ρ k) (T k)) atTop (𝓝 βlim)) ∨
    Tendsto (fun k => betaR (ρ k) (T k)) atTop atTop
  hβu_regime : Tendsto (fun k => betaR (ρ k) (T k) * (a * (ρ k) ^ ((1 : ℝ) / 3))) atTop (𝓝 0) ∨
    ∃ c > 0, ∀ k, c ≤ betaR (ρ k) (T k) * (a * (ρ k) ^ ((1 : ℝ) / 3))

/-- **Cited subcritical inputs from Liam Price [Pri26]** along any dilute subcritical subsequence
`seq : DiluteSubcriticalSeq a ε`:
- **P1 ([Pri26, Lemma 10, Sec. 9.1–9.2, Eq. (69)–(70)])**: positive arm-interaction expansion
  augmented space `(Ω, m₀, μ)` whose `W`-marginal equals the concrete finite-volume winding law
  (whose MGF and Pollock–Ceperley identities are proved unconditionally in `lemma_2_1_concrete`),
  with `W = w₀ + X + Y` and bipartite permanent weights `(Kin, Kout)` given `𝓕`.
- **P2 ([Pri26, Sec. 10, Eq. (75)])**: coarse bad set `D ⊂ (ℤ / n ℤ)³` on the hierarchical
  `b₀`-grid satisfying `HasExpBadBound μ D p₀`.
- **P3 ([Pri26, Sec. 10, Steps 3–4])**: given our closed coarse winding-one routing kernel from
  `prop_3_1_closed_routes`, Price's single-level random safe portal refinement obeys the per-level
  bound (4.7) and `I_fine ≤ C₃ b₀ I_1`.
- **P4 ([Pri26, Sec. 8.2, 9.3, 11.2–11.3, Eq. (71)–(72), (79)–(80)])**: retained mark law `π_mark`
  with density domination `G₂`, supply `≥ c₁ r`, check-deletion factor `(1 - C_r s_0³)⁻¹`,
  supplying the coupled cyclic-reassignment pair `(L₀, L₁)` whose `𝓕`-marginals agree, whose
  incoming winding shift is `1` on acceptance, and whose overlap & label-coincidence bounds hold. -/
def PriceSubcriticalInputs (v : ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ seq : DiluteSubcriticalSeq a ε,
    ∃ (A : ℝ) (b0 : ℕ) (C1 C3 c' G2 c1 C4 : ℝ),
      0 < A ∧ 30 < b0 ∧ 0 ≤ C1 ∧ C1 ≤ (b0 : ℝ) ∧ 0 ≤ C3 ∧ 0 < c' ∧
      1 ≤ G2 ∧ 0 < c1 ∧ 0 ≤ C4 ∧
      ∀ p₀ > 0, ∀ κ > 0, ∀ κ0 > 0, κ0 * C3 * (b0 : ℝ) ≤ min (c' / (b0 : ℝ)) κ →
      ∀ n₀ : ℕ, 40 * 3 ≤ n₀ →
      ∀ (Aux : ℕ → Type) (mAux : ∀ n, MeasurableSpace (Aux n))
        (ν : ∀ (n : ℕ) [NeZero n], @Measure (Aux n) (mAux n)),
      (∀ (n : ℕ) [NeZero n], IsProbabilityMeasure (ν n)) →
      ∀ route_family : ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        Finset (Lorus n) → Aux n → Option (List (Lorus n)),
      (∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n) (D : Finset (Lorus n)),
        @Measurable (Aux n) (Option (List (Lorus n))) (mAux n) _ (route_family n hn D)) →
      (∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n) (D : Finset (Lorus n)) (σ : Aux n) (γ : List (Lorus n)),
        route_family n hn D σ = some γ → IsGoodWindingCycle D γ) →
      ∀ (C_route : ℝ), 0 < C_route →
      ∃ rstar > 0, G2 / (c1 * rstar) ≤ κ0 / 2 ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀,
        let ρ := seq.ρ k
        let T := seq.T k
        let u := a * ρ ^ ((1 : ℝ) / 3)
        let K := u ^ (-(1 / 2 : ℝ))
        (b0 : ℝ) * rstar ≤ A * K ∧
        ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          let N := p.1
          let L := p.2
          let S := boxS ρ L
          let n := gridN b0 A K S
          let J := gridJ b0 A K S rstar
          let r := gridR b0 A K S rstar
          A * K ≤ S ∧ 0 < (partitionFunction3 v L T N 0).re ∧
          ∀ (ΩW : Type) (mW : MeasurableSpace ΩW) (μW : Measure[mW] ΩW) (Wmodel : ΩW → ℝ),
            IsProbabilityMeasure μW → Measurable[mW] Wmodel →
            (∀ θ : ℝ, ((partitionFunction3 v L T N θ).re : ℂ) =
              (partitionFunction3 v L T N 0).re * complexMGF Wmodel μW (θ * Complex.I)) →
          ∃ (hn₀n : n₀ ≤ n) (_hn_nz : NeZero n) (Ω : Type) (m H m₀ : MeasurableSpace Ω) (μ : Measure[m₀] Ω),
            IsProbabilityMeasure μ ∧ m ≤ m₀ ∧ H ≤ m₀ ∧
            ∃ (D : Ω → Finset (Lorus n)), Measurable[m₀] D ∧
              HasExpBadBound μ D p₀ ∧
            ((@Measure.prod Ω (Aux n) m₀ (mAux n) μ (ν n)).real
                {x | route_family n hn₀n (D x.1) x.2 = none} ≤ 1 / 2 →
             let ν2 : @Measure (Aux n × Aux n) (@Prod.instMeasurableSpace _ _ (mAux n) (mAux n)) :=
               @Measure.prod (Aux n) (Aux n) (mAux n) (mAux n) (ν n) (ν n)
             ∫ x in {x : Ω × (Aux n × Aux n) |
                 (route_family n hn₀n (D x.1) x.2.1).isSome ∧
                 (route_family n hn₀n (D x.1) x.2.2).isSome},
               (Real.exp (κ * ((match route_family n hn₀n (D x.1) x.2.1,
                   route_family n hn₀n (D x.1) x.2.2 with
                 | some γ, some γ' => encounterCount 1 γ γ'
                 | _, _ => 0 : ℕ) : ℝ)) - 1)
               ∂(@Measure.prod Ω (Aux n × Aux n) m₀ (@Prod.instMeasurableSpace _ _ (mAux n) (mAux n)) μ ν2) ≤
                 C_route / (n : ℝ) →
             ∃ (W w0 X Y L0 L1 : Ω → ℝ) (G : ℕ → MeasurableSpace Ω) (I : ℕ → Ω → ℝ)
               (Ifine A0 A1 : Ω → ℝ) (q0 q1 : Ω → ℕ) (E2 : Set Ω)
               (Cr s03 : ℝ) (k0_del k1_del : Ω → ℕ)
               (mFree : Ω → ℕ) (Kin Kout : ∀ ω, Fin (mFree ω) → Fin (mFree ω) → ℝ)
               (fIn fOut : ∀ ω, Equiv.Perm (Fin (mFree ω)) → ℝ),
               Measurable[m₀] W ∧
               Measure.map W μ = Measure.map Wmodel μW ∧
               W = w0 + X + Y ∧ StronglyMeasurable[m] w0 ∧
               MemLp w0 2 μ ∧ MemLp X 2 μ ∧ MemLp Y 2 μ ∧
               (∀ᵐ ω ∂μ, matPerm (Kin ω) ≠ 0) ∧ (∀ᵐ ω ∂μ, matPerm (Kout ω) ≠ 0) ∧
               (μ[X * Y | m] =ᵐ[μ] fun ω =>
                 ∑ pr : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
                   ((∏ i, Kin ω i (pr.1 i)) * (∏ j, Kout ω j (pr.2 j)) /
                     (matPerm (Kin ω) * matPerm (Kout ω))) * (fIn ω pr.1 * fOut ω pr.2)) ∧
               (μ[X | m] =ᵐ[μ] fun ω =>
                 ∑ pr : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
                   ((∏ i, Kin ω i (pr.1 i)) * (∏ j, Kout ω j (pr.2 j)) /
                     (matPerm (Kin ω) * matPerm (Kout ω))) * fIn ω pr.1) ∧
               (μ[Y | m] =ᵐ[μ] fun ω =>
                 ∑ pr : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
                   ((∏ i, Kin ω i (pr.1 i)) * (∏ j, Kout ω j (pr.2 j)) /
                     (matPerm (Kin ω) * matPerm (Kout ω))) * fOut ω pr.2) ∧
               (∀ j, G j ≤ m₀) ∧ (∀ j, G (j + 1) ≤ G j) ∧
               (∀ j ω, 0 ≤ I j ω) ∧ (∀ j, Measurable[G j] (I j)) ∧
               (∀ j, ∃ M : ℝ, ∀ ω, I j ω ≤ M) ∧
               Measurable[H] Ifine ∧ (∀ ω, 0 ≤ Ifine ω) ∧ (∃ M : ℝ, ∀ ω, Ifine ω ≤ M) ∧
               (∀ ω, Ifine ω ≤ C3 * (b0 : ℝ) * I 1 ω) ∧
               MeasurableSet[G J] E2 ∧ MeasurableSet[H] E2 ∧
               (∀ j, 2 ≤ j → j ≤ J → ∀ z, 0 ≤ z → z ≤ c' / (b0 : ℝ) →
                 μ[fun ω => Real.exp (z * I (j - 1) ω) | G j] ≤ᵐ[μ]
                   fun ω => Real.exp (C1 / (b0 : ℝ) * z * I j ω)) ∧
               (∫ ω in E2, (Real.exp (κ * I J ω) - 1) ∂μ ≤ C_route / (n : ℝ)) ∧
               MemLp L0 2 μ ∧ MemLp L1 2 μ ∧
               (∀ s, MeasurableSet[m] s → ∫ ω in s, L1 ω ∂μ = ∫ ω in s, L0 ω ∂μ) ∧
               (1 / 2 ≤ ∫ ω, (L1 ω - L0 ω) * X ω ∂μ) ∧
               0 ≤ Cr * s03 ∧ Cr * s03 ≤ 1 / 2 ∧ 2 * (C4 + 1) * (Cr * s03) ≤ κ0 / 2 ∧
               Measurable[m₀] A0 ∧ Measurable[m₀] A1 ∧ Measurable[m₀] q0 ∧ Measurable[m₀] q1 ∧
               (∀ ω, (q0 ω : ℝ) ≤ Ifine ω) ∧ (∀ ω, (q1 ω : ℝ) ≤ Ifine ω) ∧
               (∀ ω ∈ E2, 0 ≤ A0 ω ∧ (k0_del ω : ℝ) ≤ C4 * Ifine ω ∧
                 A0 ω ≤ (1 - Cr * s03)⁻¹ ^ k0_del ω * (G2 * (1 - Cr * s03)⁻¹) ^ q0 ω) ∧
               (∀ ω ∈ E2, 0 ≤ A1 ω ∧ (k1_del ω : ℝ) ≤ C4 * Ifine ω ∧
                 A1 ω ≤ (1 - Cr * s03)⁻¹ ^ k1_del ω * (G2 * (1 - Cr * s03)⁻¹) ^ q1 ω) ∧
               (μ[fun ω => G2 ^ q0 ω | H] ≤ᵐ[μ] fun ω => Real.exp (G2 / (c1 * r) * Ifine ω)) ∧
               (μ[fun ω => G2 ^ q1 ω | H] ≤ᵐ[μ] fun ω => Real.exp (G2 / (c1 * r) * Ifine ω)) ∧
               (∫ ω, (L0 ω - 1) ^ 2 ∂μ = ∫ ω in E2, (A0 ω - 1) ∂μ) ∧
               (∫ ω, (L1 ω - 1) ^ 2 ∂μ = ∫ ω in E2, (A1 ω - 1) ∂μ))

end Subcritical

end BoseSuperfluid
