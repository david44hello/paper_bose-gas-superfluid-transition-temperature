-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional variance bounds

Proofs of the variance inequality of Lemma 4.1 and of the Cauchy–Schwarz step in the proof of
Theorem 1.1(a). The first uses the law of total variance and the fact that two conditionally
uncorrelated summands have orthogonal conditional fluctuations. The second replaces
Cauchy–Schwarz by the weighted inequality `2ab ≤ t a² + b² / t` with a well-chosen `t > 0`.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

section Aux

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- The product of two square-integrable real functions is integrable. -/
lemma h2_integrable_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (f * g) μ :=
  memLp_one_iff_integrable.1 (hf.mul hg)

/-- The integral of the conditional variance is the mean square of the conditional fluctuation. -/
lemma h2_integral_condVar (hm : m ≤ m₀) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    μ[Var[X; μ | m]] = ∫ ω, (X ω - (μ[X | m]) ω) ^ 2 ∂μ := by
  rw [condVar, integral_condExp hm]
  rfl

/-- Conditionally uncorrelated square-integrable variables have orthogonal conditional
fluctuations: `E[(X - E[X|m]) (Y - E[Y|m])] = 0`. -/
lemma h2_integral_cross_eq_zero (hm : m ≤ m₀) [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (huncorr : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m]) :
    ∫ ω, (X ω - (μ[X | m]) ω) * (Y ω - (μ[Y | m]) ω) ∂μ = 0 := by
  set cX := μ[X | m] with hcX_def
  set cY := μ[Y | m] with hcY_def
  have hcX : MemLp cX 2 μ := hX.condExp one_le_two
  have hcY : MemLp cY 2 μ := hY.condExp one_le_two
  have i1 : Integrable (X * Y) μ := h2_integrable_mul hX hY
  have i2 : Integrable (X * cY) μ := h2_integrable_mul hX hcY
  have i3 : Integrable (cX * Y) μ := h2_integrable_mul hcX hY
  have i4 : Integrable (cX * cY) μ := h2_integrable_mul hcX hcY
  have e1 : ∫ ω, (X * Y) ω ∂μ = ∫ ω, (cX * cY) ω ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae huncorr)
  have e2 : ∫ ω, (X * cY) ω ∂μ = ∫ ω, (cX * cY) ω ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp i2
        (hX.integrable one_le_two)))
  have e3 : ∫ ω, (cX * Y) ω ∂μ = ∫ ω, (cX * cY) ω ∂μ :=
    (integral_condExp hm).symm.trans (integral_congr_ae
      (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp i3
        (hY.integrable one_le_two)))
  have hexp : (fun ω => (X ω - cX ω) * (Y ω - cY ω)) =
      fun ω => (X * Y) ω - (X * cY) ω - (cX * Y) ω + (cX * cY) ω := by
    ext ω
    simp only [Pi.mul_apply]
    ring
  have j2 : Integrable (fun ω => (X * Y) ω - (X * cY) ω) μ := i1.sub i2
  have j3 : Integrable (fun ω => (X * Y) ω - (X * cY) ω - (cX * Y) ω) μ := j2.sub i3
  rw [hexp, integral_add j3 i4, integral_sub j2 i3, integral_sub i1 i2, e1, e2, e3]
  ring

/-- If `μ[W|m] = w₀ + μ[X|m] + μ[Y|m]` with `W = w₀ + X + Y`, the mean conditional variance
of `W` splits as the sum of those of `X` and `Y`. -/
lemma h2_integral_condVar_decomp (hm : m ≤ m₀) [IsProbabilityMeasure μ] {W w0 X Y : Ω → ℝ}
    (hw0 : MemLp w0 2 μ) (hw0m : StronglyMeasurable[m] w0) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hdecomp : W = w0 + X + Y)
    (huncorr : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m]) :
    μ[Var[W; μ | m]] = μ[Var[X; μ | m]] + μ[Var[Y; μ | m]] := by
  rw [h2_integral_condVar hm W, h2_integral_condVar hm X, h2_integral_condVar hm Y]
  have hw0i : Integrable w0 μ := hw0.integrable one_le_two
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hYi : Integrable Y μ := hY.integrable one_le_two
  have hcW : μ[W | m] =ᵐ[μ] w0 + μ[X | m] + μ[Y | m] := by
    have h1 := condExp_add (hw0i.add hXi) hYi m
    have h2 := condExp_add hw0i hXi m
    rw [condExp_of_stronglyMeasurable hm hw0m hw0i] at h2
    rw [hdecomp]
    filter_upwards [h1, h2] with ω h1 h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
  have hX' : MemLp (X - μ[X | m]) 2 μ := hX.sub (hX.condExp one_le_two)
  have hY' : MemLp (Y - μ[Y | m]) 2 μ := hY.sub (hY.condExp one_le_two)
  have iX : Integrable (fun ω => (X ω - (μ[X | m]) ω) ^ 2) μ := hX'.integrable_sq
  have iY : Integrable (fun ω => (Y ω - (μ[Y | m]) ω) ^ 2) μ := hY'.integrable_sq
  have iXY : Integrable (fun ω => 2 * ((X ω - (μ[X | m]) ω) * (Y ω - (μ[Y | m]) ω))) μ :=
    (h2_integrable_mul hX' hY').const_mul 2
  have hpt : (fun ω => (W ω - (μ[W | m]) ω) ^ 2) =ᵐ[μ] fun ω =>
      (X ω - (μ[X | m]) ω) ^ 2 + (Y ω - (μ[Y | m]) ω) ^ 2 +
        2 * ((X ω - (μ[X | m]) ω) * (Y ω - (μ[Y | m]) ω)) := by
    filter_upwards [hcW] with ω hω
    rw [hω, hdecomp]
    simp only [Pi.add_apply]
    ring
  have iXpY : Integrable (fun ω => (X ω - (μ[X | m]) ω) ^ 2 + (Y ω - (μ[Y | m]) ω) ^ 2) μ :=
    iX.add iY
  rw [integral_congr_ae hpt, integral_add iXpY iXY, integral_add iX iY,
    integral_const_mul, h2_integral_cross_eq_zero hm hX hY huncorr]
  ring

/-- Pointwise weighted inequality: for `t > 0`,
`(a - b) g ≤ t ((a - 1)² + (b - 1)²) + g² / (2t)`. -/
lemma h2_pointwise (a b g t : ℝ) (ht : 0 < t) :
    (a - b) * g ≤ t * ((a - 1) ^ 2 + (b - 1) ^ 2) + 1 / (2 * t) * g ^ 2 := by
  have key : 0 ≤ (t * (a - b) - g) ^ 2 / (2 * t) + t / 2 * ((a - 1) + (b - 1)) ^ 2 := by
    positivity
  have hid : t * ((a - 1) ^ 2 + (b - 1) ^ 2) + 1 / (2 * t) * g ^ 2 - (a - b) * g =
      (t * (a - b) - g) ^ 2 / (2 * t) + t / 2 * ((a - 1) + (b - 1)) ^ 2 := by
    field_simp
    ring
  linarith

end Aux

/-- Lemma 4.1, the variance inequality (4.3): if `W = w₀ + X + Y` with `w₀` measurable for `𝓕`
(written `m`) and `X`, `Y` conditionally uncorrelated given `𝓕` (as conditional independence
gives), then `Var(W) ≥ E[Var(W | 𝓕)] = E[Var(X | 𝓕)] + E[Var(Y | 𝓕)] ≥ E[Var(X | 𝓕)]`. -/
theorem lemma_4_1_proof {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (W w0 X Y : Ω → ℝ) (hw0 : MemLp w0 2 μ)
    (hw0m : StronglyMeasurable[m] w0) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hdecomp : W = w0 + X + Y) (huncorr : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m]) :
    μ[Var[W; μ | m]] ≤ variance W μ ∧
    μ[Var[W; μ | m]] = μ[Var[X; μ | m]] + μ[Var[Y; μ | m]] ∧
    μ[Var[X; μ | m]] ≤ variance W μ := by
  have hW : MemLp W 2 μ := hdecomp ▸ (hw0.add hX).add hY
  have htot := integral_condVar_add_variance_condExp hm hW
  have hv := variance_nonneg (μ[W | m]) μ
  have hdec := h2_integral_condVar_decomp hm hw0 hw0m hX hY hdecomp huncorr
  have hY0 : 0 ≤ μ[Var[Y; μ | m]] := by
    refine integral_nonneg_of_ae (condExp_nonneg (Eventually.of_forall fun ω => ?_))
    simp only [Pi.zero_apply, Pi.pow_apply]
    positivity
  exact ⟨by linarith, hdec, by linarith⟩

/-- Proof of Theorem 1.1(a), the Cauchy–Schwarz step: if `E[(L_i - 1)²] ≤ C₀/n` (`i = 0, 1`),
`E[(L₁ - L₀) E[X | 𝓕]] = 0` and `E[(L₁ - L₀) X] ≥ 1/2`, then `E[Var(X | 𝓕)] ≥ n / (16 C₀)`. -/
theorem thm_1_1_a_step_proof {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (X L0 L1 : Ω → ℝ) (hX : MemLp X 2 μ) (hL0 : MemLp L0 2 μ)
    (hL1 : MemLp L1 2 μ) (C0 n : ℝ) (hC0 : 0 < C0) (hn : 0 < n)
    (hchi0 : ∫ ω, (L0 ω - 1) ^ 2 ∂μ ≤ C0 / n) (hchi1 : ∫ ω, (L1 ω - 1) ^ 2 ∂μ ≤ C0 / n)
    (hmarg : ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0)
    (hshift : 1 / 2 ≤ ∫ ω, (L1 ω - L0 ω) * X ω ∂μ) :
    n / (16 * C0) ≤ μ[Var[X; μ | m]] := by
  rw [h2_integral_condVar hm X]
  set cX := μ[X | m] with hcX_def
  set t : ℝ := n / (8 * C0) with ht_def
  have ht : 0 < t := by positivity
  have hcX : MemLp cX 2 μ := hX.condExp one_le_two
  have hX' : MemLp (X - cX) 2 μ := hX.sub hcX
  have hD : MemLp (L1 - L0) 2 μ := hL1.sub hL0
  have iDX : Integrable (fun ω => (L1 ω - L0 ω) * X ω) μ := h2_integrable_mul hD hX
  have iDc : Integrable (fun ω => (L1 ω - L0 ω) * cX ω) μ := h2_integrable_mul hD hcX
  have iDg : Integrable (fun ω => (L1 ω - L0 ω) * (X ω - cX ω)) μ := h2_integrable_mul hD hX'
  have i1 : Integrable (fun ω => (L1 ω - 1) ^ 2) μ := (hL1.sub (memLp_const 1)).integrable_sq
  have i0 : Integrable (fun ω => (L0 ω - 1) ^ 2) μ := (hL0.sub (memLp_const 1)).integrable_sq
  have ig : Integrable (fun ω => (X ω - cX ω) ^ 2) μ := hX'.integrable_sq
  have hDg : ∫ ω, (L1 ω - L0 ω) * (X ω - cX ω) ∂μ = ∫ ω, (L1 ω - L0 ω) * X ω ∂μ := by
    have hfun : (fun ω => (L1 ω - L0 ω) * (X ω - cX ω)) =
        fun ω => (L1 ω - L0 ω) * X ω - (L1 ω - L0 ω) * cX ω := by
      ext ω
      ring
    rw [hfun, integral_sub iDX iDc, hmarg, sub_zero]
  have hmono : ∫ ω, (L1 ω - L0 ω) * (X ω - cX ω) ∂μ ≤
      ∫ ω, (t * ((L1 ω - 1) ^ 2 + (L0 ω - 1) ^ 2) + 1 / (2 * t) * (X ω - cX ω) ^ 2) ∂μ :=
    integral_mono iDg (((i1.add i0).const_mul t).add (ig.const_mul _))
      (fun ω => h2_pointwise _ _ _ _ ht)
  have hsplit : ∫ ω, (t * ((L1 ω - 1) ^ 2 + (L0 ω - 1) ^ 2) + 1 / (2 * t) * (X ω - cX ω) ^ 2) ∂μ =
      t * (∫ ω, (L1 ω - 1) ^ 2 ∂μ + ∫ ω, (L0 ω - 1) ^ 2 ∂μ) +
        1 / (2 * t) * ∫ ω, (X ω - cX ω) ^ 2 ∂μ := by
    have k1 : Integrable (fun ω => t * ((L1 ω - 1) ^ 2 + (L0 ω - 1) ^ 2)) μ :=
      (i1.add i0).const_mul t
    have k2 : Integrable (fun ω => 1 / (2 * t) * (X ω - cX ω) ^ 2) μ := ig.const_mul _
    rw [integral_add k1 k2, integral_const_mul, integral_const_mul, integral_add i1 i0]
  set B := ∫ ω, (X ω - cX ω) ^ 2 ∂μ with hB_def
  have hchi : t * (∫ ω, (L1 ω - 1) ^ 2 ∂μ + ∫ ω, (L0 ω - 1) ^ 2 ∂μ) ≤ t * (C0 / n + C0 / n) :=
    mul_le_mul_of_nonneg_left (by linarith) ht.le
  have htC : t * (C0 / n + C0 / n) = 1 / 4 := by
    rw [ht_def]
    field_simp
    ring
  have h2t : 1 / (2 * t) = 4 * C0 / n := by
    rw [ht_def]
    field_simp
    ring
  have hquarter : 1 / 4 ≤ 4 * C0 * B / n := by
    have h4 : 4 * C0 * B / n = 1 / (2 * t) * B := by rw [h2t]; ring
    linarith
  rw [le_div_iff₀ hn] at hquarter
  rw [div_le_iff₀ (by positivity)]
  linarith

end BoseSuperfluid
