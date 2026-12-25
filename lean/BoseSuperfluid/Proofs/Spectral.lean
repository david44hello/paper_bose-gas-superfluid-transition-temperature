-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The spectral form of the winding-number generating function

Two facts about the winding number `W` used in Lemma 2.1:

* (ii) if `Z₀ E[e^{tW}] = e^{κ t²} ∑_α w_α e^{i t φ_α}` with weights `w_α ≥ 0` summing to `Z₀ > 0`,
  then `E[e^{tW}] ≤ e^{κ t²}` (take absolute values: the phases have modulus one);
* (i) if every `e^{tW}` is integrable, an entire function `Φ` with `Φ(-it) = Z₀ E[e^{tW}]` on the
  real line satisfies `Φ(θ) = Z₀ E[e^{iθW}]` for every complex `θ` (identity theorem: both sides
  are entire and agree on the line `{-it : t ∈ ℝ}`, which accumulates at `0`).
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

/-- The phase factors `e^{i t φ}` have modulus one, so the norms of the spectral terms are the
weights. -/
lemma h1_norm_spectral_term (t a φ : ℝ) (ha : 0 ≤ a) :
    ‖(a : ℂ) * Complex.exp (t * φ * Complex.I)‖ = a := by
  have harg : (t : ℂ) * φ * Complex.I = ((t * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ha,
    mul_one]

/-- The modulus of the Gaussian factor `e^{κ t²}` is `e^{κ t²}`. -/
lemma h1_norm_gauss (κ t : ℝ) : ‖Complex.exp (κ * t ^ 2)‖ = Real.exp (κ * t ^ 2) := by
  have harg : (κ : ℂ) * (t : ℂ) ^ 2 = ((κ * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal]

/-- Lemma 2.1(ii), from the spectral form (2.8). -/
theorem lemma_2_1_ii_proof {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (κ Z0 : ℝ) (hZ0 : 0 < Z0) (w : ι → ℝ) (hw : ∀ α, 0 ≤ w α) (hsum : HasSum w Z0)
    (φ : ι → ℝ)
    (hspec : ∀ t : ℝ, ((Z0 * mgf W μ t : ℝ) : ℂ) =
      Complex.exp (κ * t ^ 2) * ∑' α, (w α : ℂ) * Complex.exp (t * φ α * Complex.I)) :
    ∀ t : ℝ, mgf W μ t ≤ Real.exp (κ * t ^ 2) := by
  intro t
  have hnorms : (fun α => ‖(w α : ℂ) * Complex.exp (t * φ α * Complex.I)‖) = w :=
    funext fun α => h1_norm_spectral_term t (w α) (φ α) (hw α)
  have hsummable : Summable (fun α => ‖(w α : ℂ) * Complex.exp (t * φ α * Complex.I)‖) := by
    rw [hnorms]; exact hsum.summable
  have htsum : ‖∑' α, (w α : ℂ) * Complex.exp (t * φ α * Complex.I)‖ ≤ Z0 := by
    refine (norm_tsum_le_tsum_norm hsummable).trans_eq ?_
    rw [hnorms, hsum.tsum_eq]
  have hlhs : ‖((Z0 * mgf W μ t : ℝ) : ℂ)‖ = Z0 * mgf W μ t := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hZ0.le (mgf_nonneg))]
  have hbound : Z0 * mgf W μ t ≤ Z0 * Real.exp (κ * t ^ 2) := by
    rw [← hlhs, hspec t, norm_mul, h1_norm_gauss, mul_comm Z0]
    exact mul_le_mul_of_nonneg_left htsum (Real.exp_pos _).le
  exact le_of_mul_le_mul_left hbound hZ0

/-- The curve `t ↦ -it` tends to `0` through nonzero points as `t → 0` through nonzero reals. -/
lemma h1_tendsto_neg_mul_I :
    Tendsto (fun t : ℝ => -((t : ℂ) * Complex.I)) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hcont : Continuous (fun t : ℝ => -((t : ℂ) * Complex.I)) := by fun_prop
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [Complex.I_ne_zero] using ht

/-- When every `e^{tW}` is integrable, `θ ↦ E[e^{iθW}]` is entire. -/
lemma h1_analyticOnNhd_complexMGF_mul_I {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℝ) (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) (Z0 : ℂ) :
    AnalyticOnNhd ℂ (fun θ : ℂ => Z0 * complexMGF W μ (θ * Complex.I)) Set.univ := by
  have hset : integrableExpSet W μ = Set.univ := Set.eq_univ_of_forall hint
  have hM : AnalyticOnNhd ℂ (complexMGF W μ) Set.univ := by
    have h := analyticOnNhd_complexMGF (X := W) (μ := μ)
    simpa [hset] using h
  intro θ _
  exact analyticAt_const.mul ((hM _ (Set.mem_univ _)).comp (analyticAt_id.mul analyticAt_const))

/-- Lemma 2.1(i). No measurability of `W` is needed: integrability of every `e^{tW}` already makes
`θ ↦ E[e^{iθW}]` entire. -/
theorem lemma_2_1_i_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (Z0 : ℂ) (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (haxis : ∀ t : ℝ, Φ (-(t * Complex.I)) = Z0 * mgf W μ t) :
    ∀ θ : ℂ, Φ θ = Z0 * complexMGF W μ (θ * Complex.I) := by
  have hf : AnalyticOnNhd ℂ Φ Set.univ := fun θ _ => hΦ.analyticAt θ
  have hg := h1_analyticOnNhd_complexMGF_mul_I μ W hint Z0
  have hline : ∀ t : ℝ, Φ (-(t * Complex.I)) = Z0 * complexMGF W μ (-(t * Complex.I) * Complex.I) := by
    intro t
    have hrot : -((t : ℂ) * Complex.I) * Complex.I = t := by
      rw [neg_mul, mul_assoc, Complex.I_mul_I]; ring
    rw [haxis t, hrot, complexMGF_ofReal]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Φ z = Z0 * complexMGF W μ (z * Complex.I) :=
    h1_tendsto_neg_mul_I.frequently (Frequently.of_forall hline)
  exact fun θ => congrFun (AnalyticOnNhd.eq_of_frequently_eq hf hg hfreq) θ

end BoseSuperfluid
