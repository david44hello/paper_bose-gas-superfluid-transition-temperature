-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Order.Real
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.Variance

/-!
# The dilute Bose gas: thermodynamic quantities

Units `ħ = 2m = k_B = 1`. The many-body model itself (the twisted Hamiltonian on the torus, its
trace and the Feynman–Kac path measure) is not built here: Lean's library has no unbounded
Schrödinger operators with trace-class heat semigroups and no Feynman–Kac path measures. The
results below are therefore stated for an arbitrary twisted partition function
`Z : ℝ → ℝ` (`θ ↦ Z_{N,L}(T, θ)`), and the superfluid fraction is defined from it exactly as in
equation (1.2) of the paper.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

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

/-- The rescaled box side `S = L ρ^{1/3}` (equation (2.1)). -/
noncomputable def boxS (ρ L : ℝ) : ℝ := L * ρ ^ ((1 : ℝ) / 3)

/-- The constant `c = 1 / (4π)` (equation (2.1)). -/
noncomputable def cConst : ℝ := 1 / (4 * π)

/-- The rescaled inverse temperature `β = 4π ρ^{2/3} / T` (equation (2.1)). -/
noncomputable def betaR (ρ T : ℝ) : ℝ := 4 * π * ρ ^ ((2 : ℝ) / 3) / T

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

end BoseSuperfluid
