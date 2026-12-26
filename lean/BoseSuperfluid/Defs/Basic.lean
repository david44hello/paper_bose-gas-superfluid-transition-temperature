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
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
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

/-- **Cited pointwise/local input ([Pri26, Section 2, Proposition 3, Steps 2–6])**:
- **Case 1 (`β^{3/2} < 1/2`)**: uses the fixed ratio `z = 3/4` whenever the interaction loss
  `C * (R_u(u)^3 + β * R_u(u)) ≤ c₀`, where `R_u(u) ≥ 0` and `R_u(u) → 0` as `u ↓ 0`.
- **Case 2 (local around each `β₀` with `ζ(3/2) β₀^{-3/2} > 1`)**: around every fixed `β₀ > 0`
  strictly above condensation, there is a neighborhood `|β - β₀| < η` with local threshold
  `u_loc > 0`, prefactor `C_loc > 0`, and decay ratio `z_loc ∈ (0, 1)`.
Uniformity in `β` over all `ζ(3/2) β^{-3/2} ≥ 1 + δ'` (`PriceSupercriticalRatio`) is NOT assumed
here; it is proved in `Model3D.beta_uniform_supercritical_ratio`. -/
def PriceSupercriticalPointwise (v : ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  (∃ (C c₀ C₁ : ℝ) (Ru : ℝ → ℝ),
    0 < C ∧ 0 < c₀ ∧ 0 < C₁ ∧ (∀ u > 0, 0 ≤ Ru u) ∧ Tendsto Ru (𝓝[>] 0) (𝓝 0) ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ T : ℝ, 0 < T →
      (betaR ρ T) ^ ((3 : ℝ) / 2) < 1 / 2 →
      let u := a * ρ ^ ((1 : ℝ) / 3)
      C * (Ru u ^ 3 + betaR ρ T * Ru u) ≤ c₀ →
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        0 < (partitionFunction3 v p.2 T p.1 0).re ∧
        ∀ k ∈ Finset.Icc 1 p.1,
          (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
            C₁ * (3 / 4 : ℝ) ^ k) ∧
  (∀ β₀ : ℝ, 0 < β₀ → 1 < zeta32 * β₀ ^ (-(3 / 2 : ℝ)) →
    ∃ η > 0, ∃ u_loc > 0, ∃ C_loc > 0, ∃ z_loc ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ρ : ℝ, 0 < ρ → a * ρ ^ ((1 : ℝ) / 3) < u_loc →
        ∀ T : ℝ, 0 < T → |betaR ρ T - β₀| < η →
          ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
            0 < (partitionFunction3 v p.2 T p.1 0).re ∧
            ∀ k ∈ Finset.Icc 1 p.1,
              (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
                C_loc * z_loc ^ k)

/-- **Uniform-in-`β` supercritical ratio bound (Section 5, equation (5.1))**:
Above `(1 + ε) T_id(ρ)` (equivalently `ζ(3/2) β^{-3/2} ≥ 1 + δ'`), for sufficiently small dilute
parameter `u = a ρ^{1/3} < u₀`, the canonical partition functions satisfy the `β`-uniform
geometric ratio bound `Z_{N-k} / Z_N ≤ C₁ z^k` (`1 ≤ k ≤ N`, `z ∈ (0, 1)`) for all sufficiently
large `L` along `N / L³ → ρ`. Proved from `PriceSupercriticalPointwise` in
`Model3D.beta_uniform_supercritical_ratio`. -/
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

/-- Projection from the fine discrete torus `(ℤ / (n₁ * b₀) ℤ)³` to its level-1 parent torus
`(ℤ / n₁ ℤ)³` by integer division of each coordinate by `b₀`. -/
def parentCube {n₁ : ℕ} (b0 : ℕ) (v : Lorus (n₁ * b0)) : Lorus n₁ :=
  fun c => ((v c).val / b0 : ZMod n₁)

/-- Fine cube `v ∈ (ℤ / nf ℤ)³` of side length `r` inside `[0, S)³` (`S = nf * r`):
a point `x ∈ Space3` lies in cube `v` if `x c ∈ [r * (v c).val, r * ((v c).val + 1))` for all
`c : Fin 3`. -/
def inFineCube {nf : ℕ} (r : ℝ) (v : Lorus nf) (x : Space3) : Prop :=
  ∀ c : Fin 3, r * ((v c).val : ℝ) ≤ x c ∧ x c < r * (((v c).val : ℝ) + 1)

/-- Finite-volume path-space data for one system `(N, L, S)` along a dilute subcritical
subsequence, given the concrete winding law `(ΩW, μW, Wmodel)` from `lemma_2_1_concrete` and our
unconditional coarse routing kernel `(Aux, ν, route_family)` from `prop_3_1_closed_routes`.
Bundles both the cited `[Pri26]` subcritical path-space constructions (Lemma 10, Sections 8.2,
9.1–9.3, 10, 11.2–11.3) and this paper's Section 4 path-space realization interfaces (augmented
`W`-marginal equality, `W = w₀ + X + Y`, and `𝓕`-conditional permanent expectations of Lemma 4.1;
fine winding-`(1, 0, 0)` good-cycle refinement and zero-terminal-block color-class decomposition
of Lemma 4.2; unit-mass cyclic-reassignment likelihoods, unpinned closed-cycle check-deletion
overlap bounds, label-coincidence conditional independence/probability bound, and coupled
realization `(Φ₀, Φ₁)` with `π_𝓕 ∘ Φ₁ = π_𝓕 ∘ Φ₀` and short-lift displacement change formula of
Proposition 4.3). The downstream Section 4 analytic, geometric, and probabilistic deductions
(coarse Proposition 3.1 transfer, conditional per-level bound (4.7), `I_fine ≤ (61^3 C₂) b₀ I_1`,
downward iteration (4.5), equal `𝓕`-marginals, `≥ 1/2` incoming winding shift, two-draw
`E[(L_i - 1)²]` identity, label-coincidence conditional MGF bound, and chi-square assembly) are
proved in Lean in `Subcritical/Coupling.lean` and `Subcritical/Theorem11a.lean`. -/
structure SubcriticalBundle
    (b0 M_col n₀ n J : ℕ) [NeZero b0] [NeZero n]
    (A_step B_step C2 G2 c1 C4 p₀ κ0 S r : ℝ)
    (Aux : Type) [MeasurableSpace Aux] (ν_coarse : Measure Aux)
    (route : Finset (Lorus n) → Aux → Option (List (Lorus n)))
    (ΩW : Type) [MeasurableSpace ΩW] (μW : Measure ΩW) (Wmodel : ΩW → ℝ) where
  hn₀n : n₀ ≤ n
  ΩE : Type
  mE : MeasurableSpace ΩE
  μE : @Measure ΩE mE
  hprobE : @IsProbabilityMeasure ΩE mE μE
  ΩM : Type
  mM : MeasurableSpace ΩM
  π_mark : @ProbabilityTheory.Kernel ΩE ΩM mE mM
  hmark : @ProbabilityTheory.IsMarkovKernel ΩE ΩM mE mM π_mark
  FSpace : Type
  mF : MeasurableSpace FSpace
  πF : ΩE × ΩM → FSpace
  hπFm : @Measurable (ΩE × ΩM) FSpace (@Prod.instMeasurableSpace ΩE ΩM mE mM) mF πF
  Sel : Type
  mSel : MeasurableSpace Sel
  ν_sel : @ProbabilityTheory.Kernel ΩE Sel mE mSel
  hnsel : @ProbabilityTheory.IsMarkovKernel ΩE Sel mE mSel ν_sel
  hSB2 : @StandardBorelSpace (ΩE × (Sel × Sel))
    (@Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel))
  -- P2: coarse bad set & exact Proposition 3.1 coarse draw
  D : ΩE → Finset (Lorus n)
  hDmeas : @Measurable ΩE (Finset (Lorus n)) mE _ D
  hDbad : @HasExpBadBound ΩE mE μE n D p₀
  coarseAux : Sel → Aux
  hca_meas : @Measurable Sel Aux mSel _ coarseAux
  hca_map : ∀ ωe, @Measure.map Sel Aux mSel _ coarseAux (ν_sel ωe) = ν_coarse
  -- P1: augmented winding space & bipartite permanent factorization
  W : ΩE × ΩM → ℝ
  w0 : ΩE × ΩM → ℝ
  X : ΩE × ΩM → ℝ
  Y : ΩE × ΩM → ℝ
  mFree : ΩE × ΩM → ℕ
  Kin : ∀ x, Fin (mFree x) → Fin (mFree x) → ℝ
  Kout : ∀ x, Fin (mFree x) → Fin (mFree x) → ℝ
  fIn : ∀ x, Equiv.Perm (Fin (mFree x)) → ℝ
  fOut : ∀ x, Equiv.Perm (Fin (mFree x)) → ℝ
  hWmeas : let _ := mE; let _ := mM; Measurable W
  hWlaw : let _ := mE; let _ := mM; Measure.map W (μE.compProd π_mark) = Measure.map Wmodel μW
  hdecomp : W = w0 + X + Y
  hw0m : StronglyMeasurable[MeasurableSpace.comap πF mF] w0
  hw0 : let _ := mE; let _ := mM; MemLp w0 2 (μE.compProd π_mark)
  hX : let _ := mE; let _ := mM; MemLp X 2 (μE.compProd π_mark)
  hY : let _ := mE; let _ := mM; MemLp Y 2 (μE.compProd π_mark)
  hXmeas : let _ := mE; let _ := mM; Measurable X
  hZin : let _ := mE; let _ := mM; ∀ᵐ x ∂(μE.compProd π_mark), matPerm (Kin x) ≠ 0
  hZout : let _ := mE; let _ := mM; ∀ᵐ x ∂(μE.compProd π_mark), matPerm (Kout x) ≠ 0
  hEXY : let _ := mE; let _ := mM;
    (μE.compProd π_mark)[X * Y | MeasurableSpace.comap πF mF] =ᵐ[μE.compProd π_mark] fun x =>
      ∑ pr : Equiv.Perm (Fin (mFree x)) × Equiv.Perm (Fin (mFree x)),
        ((∏ i, Kin x i (pr.1 i)) * (∏ j, Kout x j (pr.2 j)) /
          (matPerm (Kin x) * matPerm (Kout x))) * (fIn x pr.1 * fOut x pr.2)
  hEX : let _ := mE; let _ := mM;
    (μE.compProd π_mark)[X | MeasurableSpace.comap πF mF] =ᵐ[μE.compProd π_mark] fun x =>
      ∑ pr : Equiv.Perm (Fin (mFree x)) × Equiv.Perm (Fin (mFree x)),
        ((∏ i, Kin x i (pr.1 i)) * (∏ j, Kout x j (pr.2 j)) /
          (matPerm (Kin x) * matPerm (Kout x))) * fIn x pr.1
  hEY : let _ := mE; let _ := mM;
    (μE.compProd π_mark)[Y | MeasurableSpace.comap πF mF] =ᵐ[μE.compProd π_mark] fun x =>
      ∑ pr : Equiv.Perm (Fin (mFree x)) × Equiv.Perm (Fin (mFree x)),
        ((∏ i, Kin x i (pr.1 i)) * (∏ j, Kout x j (pr.2 j)) /
          (matPerm (Kin x) * matPerm (Kout x))) * fOut x pr.2
  -- P3: multiscale refinement filtration & non-terminal color classes
  G : ℕ → MeasurableSpace (ΩE × (Sel × Sel))
  H : MeasurableSpace (ΩE × (Sel × Sel))
  I_nat : ℕ → ΩE × (Sel × Sel) → ℕ
  π₁ : ΩE → Sel → List (Lorus (n * b0 ^ (J - 1)))
  γ_fine : ΩE → Sel → List (Lorus ((n * b0 ^ (J - 1)) * b0))
  hG : ∀ j, G j ≤ @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
  hGmono : ∀ j, G (j + 1) ≤ G j
  hH : H ≤ @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
  hE2G : MeasurableSet[G J]
    {y : ΩE × (Sel × Sel) | (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome}
  hE2H : MeasurableSet[H]
    {y : ΩE × (Sel × Sel) | (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome}
  hIm : ∀ j, Measurable[G j] (I_nat j)
  hIbdd : ∀ j, ∃ M : ℕ, ∀ y, I_nat j y ≤ M
  hIJ_eq : ∀ y, I_nat J y = match route (D y.1) (coarseAux y.2.1), route (D y.1) (coarseAux y.2.2) with
    | some γ, some γ' => encounterCount 1 γ γ'
    | _, _ => 0
  hI1_eq : ∀ y, (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome →
    I_nat 1 y = @encounterCount (n * b0 ^ (J - 1))
      ⟨Nat.mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne b0))⟩
      1 (π₁ y.1 y.2.1) (π₁ y.1 y.2.2)
  hIfm : Measurable[H] (fun y : ΩE × (Sel × Sel) =>
    if (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome then
      (@encounterCount ((n * b0 ^ (J - 1)) * b0)
        ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne b0))) (NeZero.ne b0)⟩
        30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ)
    else 0)
  hIfbdd : ∃ M : ℝ, ∀ y : ΩE × (Sel × Sel),
    (if (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome then
      (@encounterCount ((n * b0 ^ (J - 1)) * b0)
        ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne b0))) (NeZero.ne b0)⟩
        30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ)
    else 0) ≤ M
  hγ_ref : ∀ x : ΩE × Sel, (route (D x.1) (coarseAux x.2)).isSome →
    IsGoodWindingCycle ∅ (γ_fine x.1 x.2) ∧
    (∀ v ∈ γ_fine x.1 x.2, parentCube b0 v ∈ π₁ x.1 x.2) ∧
    (∀ B ∈ π₁ x.1 x.2,
      (((γ_fine x.1 x.2).toFinset.filter fun v => parentCube b0 v = B).card : ℝ) ≤ C2 * (b0 : ℝ))
  hcolor : ∀ j, 2 ≤ j → j ≤ J →
    let _ := mE
    let _ := mSel
    let _ := hprobE
    let _ := hnsel
    let _ := hSB2
    let _ : MeasurableSpace (ΩE × (Sel × Sel)) :=
      @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
    let μ₂ : Measure (ΩE × (Sel × Sel)) := μE.compProd (ν_sel.prod ν_sel)
    ∀ᵐ y ∂μ₂,
      ∃ X_col : Fin M_col → Fin (I_nat j y) → ΩE × (Sel × Sel) → ℝ,
        (∀ c i, Measurable (X_col c i)) ∧
        (∀ c, ProbabilityTheory.iIndepFun (X_col c) (ProbabilityTheory.condExpKernel μ₂ (G j) y)) ∧
        (∀ c i y', 0 ≤ X_col c i y') ∧
        (∀ c i y', X_col c i y' ≤ B_step * (b0 : ℝ)) ∧
        (∀ c i, ∫ y', X_col c i y' ∂(ProbabilityTheory.condExpKernel μ₂ (G j) y) ≤ A_step / (b0 : ℝ)) ∧
        (∀ᵐ y' ∂(ProbabilityTheory.condExpKernel μ₂ (G j) y),
          (I_nat (j - 1) y' : ℝ) ≤ ∑ c, ∑ i, X_col c i y')
  -- P4: disjoint retained home pools, independent uniform label picks, conditional likelihoods
  pool : ΩE → Lorus ((n * b0 ^ (J - 1)) * b0) → Finset ℕ
  pick : Sel → Lorus ((n * b0 ^ (J - 1)) * b0) → ℕ
  hdisj : ∀ ωe v w, v ≠ w → Disjoint (pool ωe v) (pool ωe w)
  hpool : ∀ x : ΩE × Sel, (route (D x.1) (coarseAux x.2)).isSome → ∀ v ∈ γ_fine x.1 x.2,
    c1 * r ≤ ((pool x.1 v).card : ℝ) ∧ pick x.2 v ∈ pool x.1 v
  hq_meas : let _ := mE; let _ := mSel;
    let _ : MeasurableSpace (ΩE × (Sel × Sel)) :=
      @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
    Measurable (fun y : ΩE × (Sel × Sel) =>
      if (route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome then
        (((γ_fine y.1 y.2.1).toFinset.image (pick y.2.1)) ∩
          ((γ_fine y.1 y.2.2).toFinset.image (pick y.2.2))).card
      else 0)
  hcond_acc :
    let _ := mE
    let _ := mSel
    let _ := hprobE
    let _ := hnsel
    let _ := hSB2
    let _ : MeasurableSpace (ΩE × (Sel × Sel)) :=
      @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
    let μ₂ : Measure (ΩE × (Sel × Sel)) := μE.compProd (ν_sel.prod ν_sel)
    ∀ᵐ y ∂μ₂, ((route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome) →
      let Sy := (γ_fine y.1 y.2.1).toFinset ∩ (γ_fine y.1 y.2.2).toFinset
      let Z : Lorus ((n * b0 ^ (J - 1)) * b0) → ΩE × (Sel × Sel) → ℕ := fun v y' =>
        if pick y'.2.1 v = pick y'.2.2 v then 1 else 0
      (∀ᵐ y' ∂(ProbabilityTheory.condExpKernel μ₂ H y),
        ((route (D y'.1) (coarseAux y'.2.1)).isSome ∧ (route (D y'.1) (coarseAux y'.2.2)).isSome) ∧
        γ_fine y'.1 y'.2.1 = γ_fine y.1 y.2.1 ∧
        γ_fine y'.1 y'.2.2 = γ_fine y.1 y.2.2 ∧ pool y'.1 = pool y.1) ∧
      (∀ v ∈ Sy, Measurable (Z v)) ∧
      ProbabilityTheory.iIndepFun (fun v : Sy => Z v.1) (ProbabilityTheory.condExpKernel μ₂ H y) ∧
      (∀ v ∈ Sy, (ProbabilityTheory.condExpKernel μ₂ H y).real {y' | Z v y' = 1} ≤
        ((pool y.1 v).card : ℝ)⁻¹)
  hcond_rej :
    let _ := mE
    let _ := mSel
    let _ := hprobE
    let _ := hnsel
    let _ := hSB2
    let _ : MeasurableSpace (ΩE × (Sel × Sel)) :=
      @Prod.instMeasurableSpace ΩE (Sel × Sel) mE (@Prod.instMeasurableSpace Sel Sel mSel mSel)
    let μ₂ : Measure (ΩE × (Sel × Sel)) := μE.compProd (ν_sel.prod ν_sel)
    ∀ᵐ y ∂μ₂, ¬((route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome) →
      ∀ᵐ y' ∂(ProbabilityTheory.condExpKernel μ₂ H y),
        ¬((route (D y'.1) (coarseAux y'.2.1)).isSome ∧ (route (D y'.1) (coarseAux y'.2.2)).isSome)
  R0 : ΩE → Sel → ΩM → ℝ
  R1 : ΩE → Sel → ΩM → ℝ
  K_R : ℝ
  hKR : 0 ≤ K_R
  hR0m : @Measurable ((ΩE × Sel) × ΩM) ℝ
    (@Prod.instMeasurableSpace (ΩE × Sel) ΩM (@Prod.instMeasurableSpace ΩE Sel mE mSel) mM) _
    (fun p => R0 p.1.1 p.1.2 p.2)
  hR1m : @Measurable ((ΩE × Sel) × ΩM) ℝ
    (@Prod.instMeasurableSpace (ΩE × Sel) ΩM (@Prod.instMeasurableSpace ΩE Sel mE mSel) mM) _
    (fun p => R1 p.1.1 p.1.2 p.2)
  hR0bd : ∀ ωe ξ u, 0 ≤ R0 ωe ξ u ∧ R0 ωe ξ u ≤ K_R
  hR1bd : ∀ ωe ξ u, 0 ≤ R1 ωe ξ u ∧ R1 ωe ξ u ≤ K_R
  hR0mass : ∀ ωe ξ, ∫ u, R0 ωe ξ u ∂(π_mark ωe) = 1
  hR1mass : ∀ ωe ξ, ∫ u, R1 ωe ξ u ∂(π_mark ωe) = 1
  hRrej : ∀ ωe ξ, ¬(route (D ωe) (coarseAux ξ)).isSome → ∀ u, R0 ωe ξ u = 1 ∧ R1 ωe ξ u = 1
  Cr : ℝ
  s03 : ℝ
  hCr0 : 0 ≤ Cr * s03
  hCr2 : Cr * s03 ≤ 1 / 2
  hC4small : 2 * (C4 + 1) * (Cr * s03) ≤ κ0 / 2
  k0_del : ΩE × (Sel × Sel) → ℕ
  k1_del : ΩE × (Sel × Sel) → ℕ
  hA0_bd : ∀ y : ΩE × (Sel × Sel),
    ((route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome) →
    (k0_del y : ℝ) ≤ C4 * (@encounterCount ((n * b0 ^ (J - 1)) * b0)
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne b0))) (NeZero.ne b0)⟩
      30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ) ∧
    (∫ u, R0 y.1 y.2.1 u * R0 y.1 y.2.2 u ∂(π_mark y.1)) ≤
      (1 - Cr * s03)⁻¹ ^ k0_del y * (G2 * (1 - Cr * s03)⁻¹) ^
        (((γ_fine y.1 y.2.1).toFinset.image (pick y.2.1)) ∩
          ((γ_fine y.1 y.2.2).toFinset.image (pick y.2.2))).card
  hA1_bd : ∀ y : ΩE × (Sel × Sel),
    ((route (D y.1) (coarseAux y.2.1)).isSome ∧ (route (D y.1) (coarseAux y.2.2)).isSome) →
    (k1_del y : ℝ) ≤ C4 * (@encounterCount ((n * b0 ^ (J - 1)) * b0)
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne n) (pow_ne_zero _ (NeZero.ne b0))) (NeZero.ne b0)⟩
      30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ) ∧
    (∫ u, R1 y.1 y.2.1 u * R1 y.1 y.2.2 u ∂(π_mark y.1)) ≤
      (1 - Cr * s03)⁻¹ ^ k1_del y * (G2 * (1 - Cr * s03)⁻¹) ^
        (((γ_fine y.1 y.2.1).toFinset.image (pick y.2.1)) ∩
          ((γ_fine y.1 y.2.2).toFinset.image (pick y.2.2))).card
  -- P4 coupled cyclic-reassignment realization (Φ0, Φ1)
  Ωc : Type
  mc : MeasurableSpace Ωc
  μc : @Measure Ωc mc
  hprobc : @IsProbabilityMeasure Ωc mc μc
  Φ0 : Ωc → ΩE × ΩM
  Φ1 : Ωc → ΩE × ΩM
  sel_c : Ωc → ΩE × Sel
  hΦ0m : @Measurable Ωc (ΩE × ΩM) mc (@Prod.instMeasurableSpace ΩE ΩM mE mM) Φ0
  hΦ1m : @Measurable Ωc (ΩE × ΩM) mc (@Prod.instMeasurableSpace ΩE ΩM mE mM) Φ1
  hselm : @Measurable Ωc (ΩE × Sel) mc (@Prod.instMeasurableSpace ΩE Sel mE mSel) sel_c
  hmap0 : @Measure.map Ωc (ΩE × ΩM) mc (@Prod.instMeasurableSpace ΩE ΩM mE mM) Φ0 μc =
    (@Measure.compProd ΩE ΩM mE mM μE π_mark).withDensity
      (fun x => ENNReal.ofReal (∫ ξ, R0 x.1 ξ x.2 ∂(ν_sel x.1)))
  hmap1 : @Measure.map Ωc (ΩE × ΩM) mc (@Prod.instMeasurableSpace ΩE ΩM mE mM) Φ1 μc =
    (@Measure.compProd ΩE ΩM mE mM μE π_mark).withDensity
      (fun x => ENNReal.ofReal (∫ ξ, R1 x.1 ξ x.2 ∂(ν_sel x.1)))
  hmap_sel : @Measure.map Ωc (ΩE × Sel) mc (@Prod.instMeasurableSpace ΩE Sel mE mSel) sel_c μc =
    @Measure.compProd ΩE Sel mE mSel μE ν_sel
  hF_eq : ∀ ωc, πF (Φ1 ωc) = πF (Φ0 ωc)
  hrej_eq : ∀ ωc, ¬(route (D (sel_c ωc).1) (coarseAux (sel_c ωc).2)).isSome → Φ1 ωc = Φ0 ωc
  hacc_shift : ∀ ωc, (route (D (sel_c ωc).1) (coarseAux (sel_c ωc).2)).isSome →
    let γ := γ_fine (sel_c ωc).1 (sel_c ωc).2
    ∃ (hγ : γ ≠ []) (U : Fin γ.length → Space3) (u : Fin γ.length → Fin 3 → ℤ),
      (∀ j : Fin γ.length, inFineCube r (γ[j.val]'j.isLt) (U j)) ∧
      (∀ j : Fin γ.length,
        let jnext : Fin γ.length :=
          ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ)⟩
        ‖(U jnext + period3 S (u j)) - U j‖ ≤ 6 * r) ∧
      X (Φ1 ωc) - X (Φ0 ωc) = S⁻¹ * ∑ j : Fin γ.length,
        let jnext : Fin γ.length :=
          ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ)⟩
        ((U jnext + period3 S (u j)) - U j) 0

/-- **Subcritical path-space inputs** along any dilute subcritical subsequence
`seq : DiluteSubcriticalSeq a ε`, packaged via `SubcriticalBundle`. Assumes both the cited
`[Pri26]` subcritical constructions (plus positivity of `Re Z_{N,L}(T, 0)`) and the Section 4
path-space realization interfaces listed on `SubcriticalBundle` (Lemmas 4.1–4.2 and
Proposition 4.3). Downstream Section 4 deductions (coarse Proposition 3.1 transfer, conditional
per-level bound (4.7), fine-to-level-1 torus bound `I_fine ≤ (61^3 C₂) b₀ I_1`, downward
iteration (4.5), equal `𝓕`-marginals, `≥ 1/2` incoming winding shift, two-draw `E[(L_i - 1)²]`
identity, label-coincidence conditional MGF bound, and `O(1/n)` chi-square assembly) are proved
in Lean. -/
def PriceSubcriticalInputs (v : ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ seq : DiluteSubcriticalSeq a ε,
    ∃ (A : ℝ) (b0 M_col : ℕ) (A_step B_step C2 G2 c1 C4 : ℝ),
      ∃ (_hA : 0 < A) (hb0 : 30 < b0),
      0 < M_col ∧
      0 ≤ A_step ∧ Real.exp 1 * (M_col : ℝ) * A_step ≤ (b0 : ℝ) ∧
      0 < B_step ∧ 0 ≤ C2 ∧
      1 ≤ G2 ∧ 0 < c1 ∧ 0 ≤ C4 ∧
      ∀ p₀ > 0, ∀ κ > 0, ∀ κ0 > 0,
      κ0 * ((61 ^ 3 : ℝ) * C2) * (b0 : ℝ) ≤ min (((M_col : ℝ) * B_step)⁻¹ / (b0 : ℝ)) κ →
      ∀ n₀ : ℕ, 40 * 3 ≤ n₀ →
      ∀ (Aux : ℕ → Type) (mAux : ∀ n, MeasurableSpace (Aux n))
        (_hAuxSB : ∀ n, @StandardBorelSpace (Aux n) (mAux n))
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
          ∃ (hn₀n : n₀ ≤ n) (_hn_nz : NeZero n),
            have _hb0_nz : NeZero b0 := ⟨by omega⟩
            Nonempty (SubcriticalBundle b0 M_col n₀ n J A_step B_step C2 G2 c1 C4 p₀ κ0 S r
              (Aux n) (ν n) (route_family n hn₀n) ΩW μW Wmodel)

end Subcritical

end BoseSuperfluid
