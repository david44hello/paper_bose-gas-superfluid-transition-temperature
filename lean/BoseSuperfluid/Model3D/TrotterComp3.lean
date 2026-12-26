-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.TrotterHeat3
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Composition of kernels that are dominated by the heat kernel

A kernel is dominated with constant `c` at time `t` if it is measurable and bounded by `c` times the
free kernel at time `t`. Such kernels can be composed, and the composition is associative and linear.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoseSuperfluid.Model3D.Trotter

variable {ι : Type*} [Fintype ι]

/-- The composition of two integral kernels. -/
def comp (K K' : (ι → Space3) → (ι → Space3) → ℝ) (X Y : ι → Space3) : ℝ := ∫ Q, K X Q * K' Q Y

/-- A kernel times a function of its first argument. -/
def lmul (V : (ι → Space3) → ℝ) (K : (ι → Space3) → (ι → Space3) → ℝ) (X Y : ι → Space3) : ℝ :=
  V X * K X Y

/-- The kernel `K` is measurable and bounded by `c` times the free kernel at time `t`. -/
structure Dominated (c t : ℝ) (K : (ι → Space3) → (ι → Space3) → ℝ) : Prop where
  measurable : Measurable (Function.uncurry K)
  le : ∀ X Y, |K X Y| ≤ c * freeKernel3 t X Y

theorem measurable_comp {K K' : (ι → Space3) → (ι → Space3) → ℝ}
    (hK : Measurable (Function.uncurry K)) (hK' : Measurable (Function.uncurry K')) :
    Measurable (Function.uncurry (comp K K')) := by
  have h : Measurable fun p : ((ι → Space3) × (ι → Space3)) × (ι → Space3) =>
      K p.1.1 p.2 * K' p.2 p.1.2 :=
    (hK.comp (by fun_prop : Measurable fun p : ((ι → Space3) × (ι → Space3)) × (ι → Space3) =>
      (p.1.1, p.2))).mul
    (hK'.comp (by fun_prop : Measurable fun p : ((ι → Space3) × (ι → Space3)) × (ι → Space3) =>
      (p.2, p.1.2)))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

omit [Fintype ι] in
theorem measurable_lmul {V : (ι → Space3) → ℝ} {K : (ι → Space3) → (ι → Space3) → ℝ}
    (hV : Measurable V) (hK : Measurable (Function.uncurry K)) :
    Measurable (Function.uncurry (lmul V K)) :=
  (hV.comp measurable_fst).mul hK

namespace Dominated

variable {c c' s t : ℝ} {K K' K₁ K₂ K₃ : (ι → Space3) → (ι → Space3) → ℝ}

theorem free (ht : 0 < t) : Dominated 1 t (freeKernel3 (ι := ι) t) :=
  ⟨measurable_freeKernel3 t, fun X Y => by rw [abs_of_pos (freeKernel3_pos ht X Y), one_mul]⟩

theorem zero (t : ℝ) : Dominated 0 t (fun _ _ : ι → Space3 => (0 : ℝ)) :=
  ⟨measurable_const, fun X Y => by simp⟩

theorem mono (h : Dominated c t K) (ht : 0 < t) (hc : c ≤ c') : Dominated c' t K :=
  ⟨h.measurable, fun X Y => (h.le X Y).trans
    (mul_le_mul_of_nonneg_right hc (freeKernel3_pos ht X Y).le)⟩

theorem nonneg (h : Dominated c t K) (ht : 0 < t) : 0 ≤ c := by
  have h1 := (abs_nonneg _).trans (h.le 0 0)
  exact nonneg_of_mul_nonneg_left h1 (freeKernel3_pos ht 0 0)

theorem measurable_left (h : Dominated c t K) (Y : ι → Space3) : Measurable fun Q => K Q Y :=
  h.measurable.comp (measurable_id.prodMk measurable_const)

theorem measurable_right (h : Dominated c t K) (X : ι → Space3) : Measurable fun Q => K X Q :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

theorem mul_le (h : Dominated c s K) (h' : Dominated c' t K') (hs : 0 < s) (X Q Y : ι → Space3) :
    |K X Q * K' Q Y| ≤ c * c' * (freeKernel3 s X Q * freeKernel3 t Q Y) := by
  rw [abs_mul]
  calc _ ≤ (c * freeKernel3 s X Q) * (c' * freeKernel3 t Q Y) :=
        mul_le_mul (h.le X Q) (h'.le Q Y) (abs_nonneg _)
          (mul_nonneg (h.nonneg hs) (freeKernel3_pos hs X Q).le)
    _ = _ := by ring

theorem integrable (h : Dominated c s K) (h' : Dominated c' t K') (hs : 0 < s) (ht : 0 < t)
    (X Y : ι → Space3) : Integrable fun Q => K X Q * K' Q Y := by
  refine ((integrable_freeKernel3_mul hs ht X Y).const_mul (c * c')).mono'
    ((h.measurable_right X).mul (h'.measurable_left Y)).aestronglyMeasurable ?_
  exact ae_of_all _ fun Q => h.mul_le h' hs X Q Y

theorem comp (h : Dominated c s K) (h' : Dominated c' t K') (hs : 0 < s) (ht : 0 < t) :
    Dominated (c * c') (s + t) (comp K K') := by
  refine ⟨measurable_comp h.measurable h'.measurable, fun X Y => ?_⟩
  rw [← integral_freeKernel3_mul hs ht, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := fun Q => K X Q * K' Q Y)
    ((integrable_freeKernel3_mul hs ht X Y).const_mul (c * c'))
    (ae_of_all _ fun Q => h.mul_le h' hs X Q Y)

theorem lmul {V : (ι → Space3) → ℝ} {b : ℝ} (hV : Measurable V) (hb : ∀ X, |V X| ≤ b)
    (h : Dominated c t K) : Dominated (b * c) t (lmul V K) := by
  refine ⟨measurable_lmul hV h.measurable, fun X Y => ?_⟩
  unfold Trotter.lmul
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hb X) (h.le X Y) (abs_nonneg _) ((abs_nonneg _).trans (hb X))

theorem sub (h : Dominated c t K) (h' : Dominated c' t K') :
    Dominated (c + c') t fun X Y => K X Y - K' X Y := by
  refine ⟨h.measurable.sub h'.measurable, fun X Y => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.le X Y) (h'.le X Y))

/-- Composition is associative. -/
theorem comp_assoc {c₁ c₂ c₃ t₁ t₂ t₃ : ℝ} (h₁ : Dominated c₁ t₁ K₁) (h₂ : Dominated c₂ t₂ K₂)
    (h₃ : Dominated c₃ t₃ K₃) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃) (X Y : ι → Space3) :
    Trotter.comp K₁ (Trotter.comp K₂ K₃) X Y = Trotter.comp (Trotter.comp K₁ K₂) K₃ X Y := by
  unfold Trotter.comp
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap]
  · simp only [mul_assoc]
  have hm : Measurable (Function.uncurry fun Q Q' : ι → Space3 => K₁ X Q * (K₂ Q Q' * K₃ Q' Y)) :=
    ((h₁.measurable_right X).comp measurable_fst).mul
      (h₂.measurable.mul ((h₃.measurable_left Y).comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun Q => ?_, ?_⟩
  · exact (h₂.integrable h₃ ht₂ ht₃ Q Y).const_mul (K₁ X Q)
  · have hg := (integrable_freeKernel3_mul ht₁ (add_pos ht₂ ht₃) X Y).const_mul (c₁ * (c₂ * c₃))
    refine hg.mono' (hm.norm.stronglyMeasurable.integral_prod_right
      (ν := volume)).aestronglyMeasurable (ae_of_all _ fun Q => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul]
    have h3 : ∫ Q', ‖K₂ Q Q'‖ * ‖K₃ Q' Y‖ ≤ c₂ * c₃ * freeKernel3 (t₂ + t₃) Q Y := by
      rw [← integral_freeKernel3_mul ht₂ ht₃, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
        ((integrable_freeKernel3_mul ht₂ ht₃ Q Y).const_mul _) (ae_of_all _ fun Q' => ?_)
      have := h₂.mul_le h₃ ht₂ Q Q' Y
      rwa [abs_mul] at this
    calc _ ≤ (c₁ * freeKernel3 t₁ X Q) * (c₂ * c₃ * freeKernel3 (t₂ + t₃) Q Y) :=
          mul_le_mul (h₁.le X Q) h3 (integral_nonneg fun _ => by positivity)
            (mul_nonneg (h₁.nonneg ht₁) (freeKernel3_pos ht₁ X Q).le)
      _ = _ := by ring

end Dominated

theorem comp_freeKernel3 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    comp (freeKernel3 (ι := ι) s) (freeKernel3 t) = freeKernel3 (s + t) := by
  funext X Y
  exact integral_freeKernel3_mul hs ht X Y

end BoseSuperfluid.Model3D.Trotter
