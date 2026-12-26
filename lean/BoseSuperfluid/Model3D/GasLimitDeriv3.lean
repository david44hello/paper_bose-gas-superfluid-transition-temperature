-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second derivative of the logarithm of a cosine series

Adapted from `BoseGas2D.Gas.GasLimitDeriv`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoseSuperfluid.Model3D.Limit

section Series

variable {κ : Type*} {c w : κ → ℝ}

theorem summable_of_moments (hc : ∀ a, 0 ≤ c a) (hs : Summable fun a => c a * (1 + w a ^ 2)) :
    Summable c :=
  Summable.of_nonneg_of_le hc (fun a => by nlinarith [hc a, mul_nonneg (hc a) (sq_nonneg (w a))]) hs

theorem hasDerivAt_cosSeries (hc : ∀ a, 0 ≤ c a) (hs : Summable fun a => c a * (1 + w a ^ 2))
    (θ : ℝ) : HasDerivAt (fun θ => ∑' a, c a * Real.cos (θ * w a))
      (∑' a, -(c a * w a * Real.sin (θ * w a))) θ := by
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (g := fun a θ => c a * Real.cos (θ * w a))
    (g' := fun a θ => -(c a * w a * Real.sin (θ * w a))) (y₀ := 0) hs
    (fun a y => ?_) (fun a y => ?_) ?_ θ
  · have h := ((Real.hasDerivAt_cos (y * w a)).comp y (hasDerivAt_mul_const (w a))).const_mul (c a)
    refine h.congr_deriv ?_
    ring
  · rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc a)]
    have h1 := Real.abs_sin_le_one (y * w a)
    have h2 : |w a| ≤ 1 + w a ^ 2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|w a| - 1), abs_nonneg (w a)]
    calc c a * |w a| * |Real.sin (y * w a)| ≤ c a * |w a| * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc a) (abs_nonneg _))
      _ ≤ c a * (1 + w a ^ 2) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (hc a)
  · simpa using summable_of_moments hc hs

theorem hasDerivAt_sinSeries (hc : ∀ a, 0 ≤ c a) (hs : Summable fun a => c a * (1 + w a ^ 2))
    (θ : ℝ) : HasDerivAt (fun θ => ∑' a, -(c a * w a * Real.sin (θ * w a)))
      (∑' a, -(c a * w a ^ 2 * Real.cos (θ * w a))) θ := by
  refine hasDerivAt_tsum (𝕜 := ℝ) (F := ℝ) (g := fun a θ => -(c a * w a * Real.sin (θ * w a)))
    (g' := fun a θ => -(c a * w a ^ 2 * Real.cos (θ * w a))) (y₀ := 0) hs
    (fun a y => ?_) (fun a y => ?_) ?_ θ
  · have h := (((Real.hasDerivAt_sin (y * w a)).comp y
      (hasDerivAt_mul_const (w a))).const_mul (c a * w a)).neg
    refine h.congr_deriv ?_
    ring
  · have h0 : 0 ≤ c a * w a ^ 2 := mul_nonneg (hc a) (sq_nonneg _)
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (y * w a)) h0
    linarith [hc a]
  · simp

end Series

/-- The second derivative of `-T log G` at a critical point. -/
theorem iteratedDeriv_two_log {G G' : ℝ → ℝ} {G'' T : ℝ} (h1 : ∀ θ, HasDerivAt G (G' θ) θ)
    (h2 : HasDerivAt G' G'' 0) (h0 : G' 0 = 0) (hG : 0 < G 0) :
    iteratedDeriv 2 (fun θ => -T * Real.log (G θ)) 0 = -T * (G'' / G 0) := by
  have hpos : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < G θ :=
    (h1 0).continuousAt.eventually (lt_mem_nhds hG)
  have hder : deriv (fun θ => -T * Real.log (G θ)) =ᶠ[𝓝 0] fun θ => -T * (G' θ / G θ) :=
    hpos.mono fun θ hθ => (((h1 θ).log hθ.ne').const_mul (-T)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder.deriv_eq]
  have h3 := ((h2.div (h1 0) hG.ne').const_mul (-T)).deriv
  refine h3.trans ?_
  rw [h0]
  field_simp
  ring

end BoseSuperfluid.Model3D.Limit
