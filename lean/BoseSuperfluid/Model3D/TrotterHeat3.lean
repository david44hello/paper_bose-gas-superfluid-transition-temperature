-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 3D heat kernel of several particles as a semigroup

Adapted to 3D (`Space3 = EuclideanSpace ℝ (Fin 3)`) from `BoseGas2D.Gas.TrotterHeat`.
Positivity, measurability, the Chapman-Kolmogorov identity, continuity in time, and a local bound
by the kernel at a later time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoseSuperfluid.Model3D.Trotter

theorem heat3_pos {t : ℝ} (ht : 0 < t) (z : Space3) : 0 < heat3 t z := by
  unfold heat3
  have hpi := Real.pi_pos
  positivity

theorem measurable_heat3 (t : ℝ) : Measurable (heat3 t) := by
  unfold heat3; fun_prop

theorem integral_gauss3 {b : ℝ} (hb : 0 < b) (c : Space3) :
    ∫ Q : Space3, Real.exp (-b * ‖Q - c‖ ^ 2) = (Real.pi / b) ^ ((3 : ℝ) / 2) := by
  rw [integral_sub_right_eq_self (fun Q : Space3 => Real.exp (-b * ‖Q‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp [finrank_euclideanSpace]

/-- Completing the square in `ℝ³`. -/
theorem square_identity3 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y Q : Space3) :
    -‖Q - X‖ ^ 2 / (4 * s) + -‖Y - Q‖ ^ 2 / (4 * t) =
      -‖Y - X‖ ^ 2 / (4 * (s + t)) +
        -((s + t) / (4 * s * t)) * ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2 := by
  have hst : s + t ≠ 0 := by positivity
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem heat3_mul_heat3 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y Q : Space3) :
    heat3 s (Q - X) * heat3 t (Y - Q) =
      heat3 (s + t) (Y - X) * ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
        Real.exp (-((s + t) / (4 * s * t)) *
          ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2) := by
  have hst : 0 < s + t := by positivity
  have hpi := Real.pi_pos
  have key := congrArg Real.exp (square_identity3 hs ht X Y Q)
  rw [Real.exp_add, Real.exp_add] at key
  unfold heat3
  have hpref :
      (4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
        (4 * Real.pi * (s + t)) ^ (-(3 / 2 : ℝ)) *
          ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  calc _ = ((4 * Real.pi * s) ^ (-(3 / 2 : ℝ)) * (4 * Real.pi * t) ^ (-(3 / 2 : ℝ))) *
        (Real.exp (-‖Q - X‖ ^ 2 / (4 * s)) * Real.exp (-‖Y - Q‖ ^ 2 / (4 * t))) := by ring
    _ = ((4 * Real.pi * (s + t)) ^ (-(3 / 2 : ℝ)) *
          ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2)) *
        (Real.exp (-‖Y - X‖ ^ 2 / (4 * (s + t))) *
          Real.exp (-((s + t) / (4 * s * t)) *
            ‖Q - ((t / (s + t)) • X + (s / (s + t)) • Y)‖ ^ 2)) := by
      rw [hpref, key]
    _ = _ := by ring

/-- The Chapman-Kolmogorov identity for one particle in `ℝ³`. -/
theorem integral_heat3_mul_heat3 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : Space3) :
    ∫ Q : Space3, heat3 s (Q - X) * heat3 t (Y - Q) = heat3 (s + t) (Y - X) := by
  simp_rw [heat3_mul_heat3 hs ht X Y]
  rw [integral_const_mul, integral_gauss3 (by positivity)]
  have hpi := Real.pi_pos
  have h1 : ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
      (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (s + t) / (4 * Real.pi * s * t) * (Real.pi / ((s + t) / (4 * s * t))) = 1 := by
      field_simp
    rw [h2, Real.one_rpow]
  calc heat3 (s + t) (Y - X) * ((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
        (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2)
      = heat3 (s + t) (Y - X) * (((s + t) / (4 * Real.pi * s * t)) ^ ((3 : ℝ) / 2) *
          (Real.pi / ((s + t) / (4 * s * t))) ^ ((3 : ℝ) / 2)) := by ring
    _ = heat3 (s + t) (Y - X) := by rw [h1, mul_one]

theorem heat3_le {s σ : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ σ) (h2 : σ ≤ 2 * s) (z : Space3) :
    heat3 σ z ≤ 8 * heat3 (2 * s) z := by
  have hσ : 0 < σ := by linarith
  have hpi := Real.pi_pos
  unfold heat3
  have e1 : (4 * Real.pi * σ) ^ (-(3 / 2 : ℝ)) ≤ 8 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ)) := by
    have h8 : (8 : ℝ) = (4 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
      h8, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : 4 * (4 * Real.pi * (2 * s))⁻¹ = (4 * Real.pi * (s / 2))⁻¹ := by field_simp; norm_num
    rw [this]
    gcongr
  have e2 : Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤ Real.exp (-‖z‖ ^ 2 / (4 * (2 * s))) := by
    apply Real.exp_le_exp.2
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
  calc _ ≤ (8 * (4 * Real.pi * (2 * s)) ^ (-(3 / 2 : ℝ))) *
        Real.exp (-‖z‖ ^ 2 / (4 * (2 * s))) := by gcongr
    _ = _ := by ring

theorem tendsto_heat3 {α : Type*} {l : Filter α} {σ : α → ℝ} {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto σ l (𝓝 s)) (z : Space3) : Tendsto (fun n => heat3 (σ n) z) l (𝓝 (heat3 s z)) := by
  unfold heat3
  have hpi := Real.pi_pos
  refine Tendsto.mul (Tendsto.rpow_const (hσ.const_mul _) (Or.inl (by positivity))) ?_
  exact (Real.continuous_exp.tendsto _).comp
    (Tendsto.div tendsto_const_nhds (hσ.const_mul _) (by positivity))

variable {ι : Type*} [Fintype ι]

theorem freeKernel3_pos {t : ℝ} (ht : 0 < t) (X Y : ι → Space3) : 0 < freeKernel3 t X Y :=
  Finset.prod_pos fun _ _ => heat3_pos ht _

theorem measurable_freeKernel3 (t : ℝ) :
    Measurable (Function.uncurry (freeKernel3 (ι := ι) t)) := by
  unfold freeKernel3 Function.uncurry
  refine Finset.measurable_prod _ fun i _ => (measurable_heat3 t).comp ?_
  fun_prop

/-- The Chapman-Kolmogorov identity for several particles in `ℝ³`. -/
theorem integral_freeKernel3_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : ι → Space3) :
    ∫ Q, freeKernel3 s X Q * freeKernel3 t Q Y = freeKernel3 (s + t) X Y := by
  unfold freeKernel3
  simp_rw [← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : ι) (q : Space3) => heat3 s (q - X i) * heat3 t (Y i - q))]
  exact Finset.prod_congr rfl fun i _ => integral_heat3_mul_heat3 hs ht _ _

theorem integrable_freeKernel3_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : ι → Space3) :
    Integrable fun Q => freeKernel3 s X Q * freeKernel3 t Q Y := by
  by_contra hne
  have h1 := integral_undef hne
  rw [integral_freeKernel3_mul hs ht] at h1
  exact (freeKernel3_pos (by positivity) X Y).ne' h1

theorem freeKernel3_le {s σ : ℝ} (hs : 0 < s) (h1 : s / 2 ≤ σ) (h2 : σ ≤ 2 * s)
    (X Y : ι → Space3) : freeKernel3 σ X Y ≤ 8 ^ Fintype.card ι * freeKernel3 (2 * s) X Y := by
  unfold freeKernel3
  calc _ ≤ ∏ i, 8 * heat3 (2 * s) (Y i - X i) := by
        gcongr with i
        · exact fun i _ => (heat3_pos (by linarith) _).le
        · exact heat3_le hs h1 h2 _
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem tendsto_freeKernel3 {α : Type*} {l : Filter α} {σ : α → ℝ} {s : ℝ} (hs : 0 < s)
    (hσ : Tendsto σ l (𝓝 s)) (X Y : ι → Space3) :
    Tendsto (fun n => freeKernel3 (σ n) X Y) l (𝓝 (freeKernel3 s X Y)) :=
  tendsto_finsetProd _ fun _ _ => tendsto_heat3 hs hσ _

end BoseSuperfluid.Model3D.Trotter
