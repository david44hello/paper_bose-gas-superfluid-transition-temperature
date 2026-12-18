-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Exponential encounter bound in a fixed parent configuration -/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A bounded contribution at one parent pair costs at most its mean
multiplied by the exponential parameter and a universal constant. -/
theorem p_single_encounter {X : Ω → ℝ} {t L a : ℝ}
    (hm : Measurable X) (hx : ∀ ω, 0 ≤ X ω) (hb : ∀ ω, X ω ≤ L)
    (hmean : μ[X] ≤ a) (ht : 0 ≤ t) (htL : t * L ≤ 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧ mgf X μ t ≤ Real.exp (Real.exp 1 * t * a) := by
  have hX : Integrable X μ := by
    refine (integrable_const L).mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hx ω)]
    exact hb ω
  have htX (ω : Ω) : t * X ω ≤ 1 := (mul_le_mul_of_nonneg_left (hb ω) ht).trans htL
  have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    refine (integrable_const (Real.exp 1)).mono'
      (measurable_const.mul hm).exp.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (htX ω)
  refine ⟨hint, ?_⟩
  have hle (ω : Ω) : Real.exp (t * X ω) ≤ Real.exp 1 * t * X ω + 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(t * X ω)))
      (Real.exp_pos (t * X ω)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    have hu := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (htX ω)) (mul_nonneg ht (hx ω))
    linarith
  calc
    _ ≤ ∫ ω, (Real.exp 1 * t * X ω + 1) ∂μ :=
      integral_mono hint ((hX.const_mul _).add (integrable_const _)) hle
    _ = Real.exp 1 * t * μ[X] + 1 := by
      rw [integral_add (hX.const_mul _) (integrable_const _), integral_const_mul]
      simp
    _ ≤ Real.exp 1 * t * a + 1 := by gcongr
    _ ≤ _ := Real.add_one_le_exp _

/-- No independence is required between distinct colors. -/
theorem p_color_average {M : ℕ} (hM : 0 < M) (R : Fin M → ℝ) (z : ℝ) :
    Real.exp (z * ∑ c, R c) ≤
      ∑ c, (M : ℝ)⁻¹ * Real.exp ((M * z) * R c) := by
  have hpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have hweight : ∑ _ : Fin M, (M : ℝ)⁻¹ = 1 := by simp [hpos.ne']
  have h := convexOn_exp.map_sum_le (p := fun c => (M * z) * R c)
    (fun _ _ => inv_nonneg.mpr hpos.le) hweight (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have heq : (∑ c, (M : ℝ)⁻¹ * (M * z * R c)) = z * ∑ c, R c := by
    simp only [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, Finset.mul_sum]
  rwa [heq] at h

/-- A fixed conditional law of the child encounters. There are M colors,
with at most n parent pairs in each (zero padding is allowed). Each color
uses independent contributions. The exponent is proportional to n even
when the colors are dependent. In particular it vanishes when n is zero. -/
theorem lemma_4_2_step_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M n : ℕ) (hM : 0 < M) (X : Fin M → Fin n → Ω → ℝ)
    (hm : ∀ c i, Measurable (X c i)) (hi : ∀ c, iIndepFun (X c) μ)
    (A B b0 z : ℝ) (hb0 : 0 < b0) (hz : 0 ≤ z) (hsmall : (M * z) * (B * b0) ≤ 1)
    (hnn : ∀ c i ω, 0 ≤ X c i ω) (hdet : ∀ c i ω, X c i ω ≤ B * b0)
    (hmean : ∀ c i, μ[X c i] ≤ A / b0) :
    ∫ ω, Real.exp (z * ∑ c, ∑ i, X c i ω) ∂μ ≤
      Real.exp (Real.exp 1 * M * A / b0 * z * n) := by
  let t : ℝ := M * z
  let R := fun c => ∑ i, X c i
  let K := Real.exp 1 * M * A / b0 * z * n
  have hpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht : 0 ≤ t := mul_nonneg hpos.le hz
  have hone (c : Fin M) (i : Fin n) :=
    p_single_encounter (hm c i) (hnn c i) (hdet c i) (hmean c i) ht hsmall
  have hint (c : Fin M) : Integrable (fun ω => Real.exp (t * R c ω)) μ :=
    (hi c).integrable_exp_mul_sum (hm c) (fun i _ => (hone c i).1)
  have hclass (c : Fin M) : mgf (R c) μ t ≤ Real.exp K := by
    unfold R
    rw [(hi c).mgf_sum (hm c)]
    calc
      _ ≤ ∏ _ : Fin n, Real.exp (Real.exp 1 * t * (A / b0)) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => (hone c i).2)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        congr 1
        unfold t K
        field_simp [hb0.ne']
  have hmix (c : Fin M) : Integrable (fun ω => (M : ℝ)⁻¹ * Real.exp (t * R c ω)) μ :=
    (hint c).const_mul _
  calc
    _ ≤ ∫ ω, ∑ c, (M : ℝ)⁻¹ * Real.exp (t * R c ω) ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun ω => (Real.exp_pos _).le)
        (integrable_finsetSum _ (fun c _ => hmix c)) ?_
      refine Eventually.of_forall fun ω => ?_
      simpa only [R, Finset.sum_apply] using p_color_average hM (fun c => R c ω) z
    _ = ∑ c, (M : ℝ)⁻¹ * mgf (R c) μ t := by
      rw [integral_finsetSum _ (fun c _ => hmix c)]
      simp only [integral_const_mul, mgf]
    _ ≤ ∑ _ : Fin M, (M : ℝ)⁻¹ * Real.exp K := Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hclass c) (inv_nonneg.mpr hpos.le)
    _ = _ := by simp [hpos.ne', K]

end BoseSuperfluid
