-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Curvature at zero twist and the sharp variance bound -/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : Ω → ℝ}

/-- A quadratic upper bound for the log moment generating function forces centering
and bounds its curvature at zero. -/
theorem winding_moments [IsProbabilityMeasure μ] {κ : ℝ}
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (hmgf : ∀ t : ℝ, mgf W μ t ≤ Real.exp (κ * t ^ 2)) :
    μ[W] = 0 ∧ (∫ ω, W ω ^ 2 ∂μ) ≤ 2 * κ := by
  have hall : ∀ t, t ∈ interior (integrableExpSet W μ) := by
    simp [integrableExpSet, hint]
  have hlog (t : ℝ) : cgf W μ t ≤ κ * t ^ 2 := by
    simpa only [cgf, Real.log_exp] using Real.log_le_log (mgf_pos (hint t)) (hmgf t)
  have hmax : IsLocalMax (fun t => cgf W μ t - κ * t ^ 2) 0 := by
    refine Eventually.of_forall fun t => ?_
    simp only [cgf_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact sub_nonpos.mpr (hlog t)
  have hmean : μ[W] = 0 := by
    have hd := (analyticAt_cgf (hall 0)).differentiableAt.hasDerivAt
    have h := hmax.hasDerivAt_eq_zero (hd.sub (((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul κ))
    simpa [deriv_cgf_zero (hall 0)] using h
  refine ⟨hmean, ?_⟩
  have hcont : ContinuousAt (iteratedDeriv 2 (cgf W μ)) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticAt_cgf (hall 0)).deriv.deriv.continuousAt
  have hzero : iteratedDeriv 2 (cgf W μ) 0 = ∫ ω, W ω ^ 2 ∂μ := by
    simp [iteratedDeriv_two_cgf (hall 0), deriv_cgf_zero (hall 0), hmean]
  rw [← hzero]
  by_contra! hlarge
  obtain ⟨l, t, ⟨hl, ht⟩, hlt⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hcont.preimage_mem_nhds (lt_mem_nhds hlarge))
  obtain ⟨u, hu, heq⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hmean (fun v _ => hall v)
  have hu' : 2 * κ < iteratedDeriv 2 (cgf W μ) u := hlt ⟨hl.trans hu.1, hu.2⟩
  have hmul := mul_lt_mul_of_pos_right hu' (sq_pos_of_pos ht)
  linarith [hlog t]

/-- Restrict the two complex derivatives to the imaginary axis. The first one
vanishes at zero and the second one carries the sign from the two factors of i. -/
theorem twist_derivatives (Z : ℝ → ℝ)
    (hZ : ∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I))
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (hmean : μ[W] = 0) :
    Differentiable ℝ Z ∧ deriv Z 0 = 0 ∧
      HasDerivAt (deriv Z) (-(Z 0 * ∫ ω, W ω ^ 2 ∂μ)) 0 := by
  have hall : ∀ t, t ∈ interior (integrableExpSet W μ) := by
    simp [integrableExpSet, hint]
  let M := complexMGF W μ
  let I := Complex.I
  have hd (θ : ℝ) : HasDerivAt Z ((Z 0 : ℂ) * (deriv M (θ * I) * I)).re θ := by
    have hm : HasDerivAt M (deriv M (θ * I)) (θ * I) :=
      (hasDerivAt_complexMGF (hall ((θ : ℂ) * I).re)).differentiableAt.hasDerivAt
    have hdθ := (hasDerivAt_id' (θ : ℂ)).mul_const I
    rw [one_mul] at hdθ
    apply (((hm.comp (θ : ℂ) hdθ).const_mul (Z 0 : ℂ)).real_of_complex).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => congrArg Complex.re (hZ x)
  refine ⟨fun θ => (hd θ).differentiableAt, ?_, ?_⟩
  · have hd0 : deriv M 0 = 0 := by
      simpa [M, integral_complex_ofReal, hmean] using
        (hasDerivAt_complexMGF (z := 0) (hall (0 : ℂ).re)).deriv
    simp [(hd 0).deriv, hd0]
  · have hd2 : HasDerivAt (deriv M) ((∫ ω, W ω ^ 2 ∂μ : ℝ) : ℂ) ((0 : ℝ) * I) := by
      simpa [M, iteratedDeriv_one, ← Complex.ofReal_pow, integral_complex_ofReal] using
        (hasDerivAt_iteratedDeriv_complexMGF (z := 0) (hall (0 : ℂ).re) 1)
    have hdθ := (hasDerivAt_id' ((0 : ℝ) : ℂ)).mul_const I
    rw [one_mul] at hdθ
    have hdZ := (((hd2.comp ((0 : ℝ) : ℂ) hdθ).mul_const I).const_mul (Z 0 : ℂ)).real_of_complex
    rw [mul_assoc _ I I, show I * I = -1 from Complex.I_mul_I] at hdZ
    simp only [mul_neg, mul_one, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hdZ
    exact hdZ.congr_of_eventuallyEq (Eventually.of_forall fun x => (hd x).deriv)

end Moments

/-- Twice differentiate the logarithm in a neighborhood on which the partition
function is nonzero. No global smoothness of its logarithm is required. -/
theorem freeEnergy_curvature {Z : ℝ → ℝ} {v : ℝ} (T : ℝ)
    (hZ0 : 0 < Z 0) (hd : Differentiable ℝ Z) (hzero : deriv Z 0 = 0)
    (hd2 : HasDerivAt (deriv Z) (-(Z 0 * v)) 0) :
    iteratedDeriv 2 (freeEnergy Z T) 0 = T * v := by
  have hnear : deriv (freeEnergy Z T) =ᶠ[𝓝 0] fun x => -T * (deriv Z x / Z x) := by
    filter_upwards [(hd 0).continuousAt.eventually_ne hZ0.ne'] with x hx
    exact (((hd x).hasDerivAt.log hx).const_mul (-T)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hnear.deriv_eq,
    ((hd2.fun_div (hd 0).hasDerivAt hZ0.ne').const_mul (-T)).deriv, hzero]
  field_simp
  ring

theorem lemma_2_1_iii_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (N : ℕ) (hN : 0 < N) (L T S c β : ℝ)
    (hL : 0 < L) (hT : 0 < T) (hS : 0 < S) (hc : 0 < c) (hβ : 0 < β)
    (hscale : T * L ^ 2 = S ^ 2 / (c * β))
    (Z : ℝ → ℝ) (hZ0 : 0 < Z 0) (hZ : ∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I))
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (hmgf : ∀ t : ℝ, mgf W μ t ≤ Real.exp (c * β * N * t ^ 2 / S ^ 2)) :
    superfluidFraction Z N L T = L ^ 2 * variance W μ / (2 * T⁻¹ * N) ∧
    superfluidFraction Z N L T = S ^ 2 * variance W μ / (2 * c * β * N) ∧
    0 ≤ superfluidFraction Z N L T ∧ superfluidFraction Z N L T ≤ 1 := by
  have hmgf' (t : ℝ) : mgf W μ t ≤ Real.exp (c * β * N / S ^ 2 * t ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact hmgf t
  obtain ⟨hmean, hsecond⟩ := winding_moments hint hmgf'
  have hvar : variance W μ = ∫ ω, W ω ^ 2 ∂μ := by
    simp [variance_eq_integral hW.aemeasurable, hmean]
  obtain ⟨hd, hzero, hd2⟩ := twist_derivatives Z hZ hint hmean
  rw [← hvar] at hd2 hsecond
  have hcurv := freeEnergy_curvature T hZ0 hd hzero hd2
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfs : superfluidFraction Z N L T = S ^ 2 * variance W μ / (2 * c * β * N) := by
    unfold superfluidFraction
    rw [hcurv]
    calc
      _ = T * L ^ 2 * variance W μ / (2 * N) := by ring
      _ = _ := by rw [hscale]; ring
  refine ⟨?_, hfs, ?_, ?_⟩
  · unfold superfluidFraction
    rw [hcurv]
    field_simp
  · rw [hfs]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by positivity)
  · rw [hfs, div_le_iff₀ (by positivity), one_mul]
    have hmul := mul_le_mul_of_nonneg_left hsecond (sq_nonneg S)
    apply hmul.trans
    exact le_of_eq (by field_simp)

end BoseSuperfluid
