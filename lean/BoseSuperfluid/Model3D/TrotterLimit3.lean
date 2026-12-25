-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.TrotterTerms3
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The terms of the Dyson series on a time grid converge

The discrete Duhamel formula is an integral over the time with the potential acting at rounded times.
The limit of vanishing step follows by dominated convergence, first in the positions and then in the
time, and by induction on the order of the term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Nat

namespace BoseSuperfluid.Model3D.Trotter

variable {ι : Type*} [Fintype ι]

/-- The factor `1 - exp(-hU)` of one step. -/
def stepW (U : (ι → Space3) → ℝ) (h : ℝ) (X : ι → Space3) : ℝ := 1 - Real.exp (-h * U X)

variable {U : (ι → Space3) → ℝ} {B : ℝ}

omit [Fintype ι] in
theorem measurable_stepW (hU : Measurable U) (h : ℝ) : Measurable (stepW U h) := by
  unfold stepW; fun_prop

omit [Fintype ι] in
theorem abs_stepW_le (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (h1 : h * B ≤ 1) (X : ι → Space3) :
    |stepW U h X| ≤ 2 * B * h := by
  have h2 : |-h * U X| ≤ h * B := by
    rw [abs_mul, abs_neg, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (hB X) hh.le
  have h3 := Real.abs_exp_sub_one_le (h2.trans h1)
  unfold stepW
  rw [abs_sub_comm]
  linarith

omit [Fintype ι] in
theorem tendsto_stepW {h : ℕ → ℝ} (h0 : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0))
    (X : ι → Space3) : Tendsto (fun n => (h n)⁻¹ * stepW U (h n) X) atTop (𝓝 (U X)) := by
  have hd : HasDerivAt (fun x : ℝ => -Real.exp (-x * U X)) (U X) 0 := by
    have h2 : HasDerivAt (fun x : ℝ => -x * U X) (-1 * U X) 0 :=
      (hasDerivAt_neg (0 : ℝ)).mul_const (U X)
    exact h2.exp.neg.congr_deriv (by simp)
  have h1 := hd.tendsto_slope_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => (h0 n).ne'⟩)
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, smul_eq_mul, stepW, neg_zero, zero_mul, Real.exp_zero]
  ring

omit [Fintype ι] in
theorem bound_nonneg (hB : ∀ X, |U X| ≤ B) : 0 ≤ B := (abs_nonneg _).trans (hB 0)

theorem dominated_gridTerm_stepW (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h T : ℝ} (hh : 0 < h)
    (h1 : h * B ≤ 1) (m k : ℕ) (hT : ((m : ℝ) + 1) * h ≤ T) :
    Dominated ((2 * B * T) ^ k / k !) ((m + 1) * h) (gridTerm (stepW U h) h k m) := by
  have hB0 := bound_nonneg hB
  refine (dominated_gridTerm (measurable_stepW hU h) (abs_stepW_le hB hh h1) hh m k).mono
    (by positivity) ?_
  calc (2 * B * h) ^ k * (m.choose k : ℝ) ≤ (2 * B * h) ^ k * ((m : ℝ) ^ k / k !) := by
        gcongr
        exact Nat.choose_le_pow_div k m
    _ = (2 * B * (m * h)) ^ k / k ! := by
        rw [← mul_div_assoc, ← mul_pow]
        ring_nf
    _ ≤ _ := by
        gcongr
        nlinarith

/-- Dominated convergence for the composition with a heat kernel. -/
theorem tendsto_comp {σ τ : ℕ → ℝ} {s r b c : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hσ : Tendsto σ atTop (𝓝 s)) (hτ : Tendsto τ atTop (𝓝 r))
    {V : ℕ → (ι → Space3) → ℝ} {V' : (ι → Space3) → ℝ}
    {K : ℕ → (ι → Space3) → (ι → Space3) → ℝ} {K' : (ι → Space3) → (ι → Space3) → ℝ}
    (hVm : ∀ n, Measurable (V n)) (hVb : ∀ᶠ n : ℕ in atTop, ∀ X, |V n X| ≤ b)
    (hV : ∀ X, Tendsto (fun n => V n X) atTop (𝓝 (V' X)))
    (hK : ∀ᶠ n : ℕ in atTop, Dominated c (τ n) (K n)) (X Y : ι → Space3)
    (hKl : ∀ Q, Tendsto (fun n => K n Q Y) atTop (𝓝 (K' Q Y))) :
    Tendsto (fun n => comp (freeKernel3 (σ n)) (lmul (V n) (K n)) X Y) atTop
      (𝓝 (comp (freeKernel3 s) (lmul V' K') X Y)) := by
  have e1 : ∀ᶠ n : ℕ in atTop, σ n ∈ Icc (s / 2) (2 * s) :=
    hσ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have e2 : ∀ᶠ n : ℕ in atTop, τ n ∈ Icc (r / 2) (2 * r) :=
    hτ.eventually (Icc_mem_nhds (by linarith) (by linarith))
  set D : ℝ := 8 ^ Fintype.card ι
  have hD : 0 ≤ D := by positivity
  refine tendsto_integral_filter_of_dominated_convergence
    (fun Q => (D * (b * (c * D))) * (freeKernel3 (2 * s) X Q * freeKernel3 (2 * r) Q Y)) ?_ ?_ ?_ ?_
  · filter_upwards [hK] with n hn
    exact (((measurable_freeKernel3 (σ n)).comp (measurable_const.prodMk measurable_id)).mul
      ((hVm n).mul (hn.measurable_left Y))).aestronglyMeasurable
  · filter_upwards [e1, e2, hVb, hK] with n h1 h2 h3 h4
    have hσ0 : 0 < σ n := lt_of_lt_of_le (by linarith) h1.1
    have hτ0 : 0 < τ n := lt_of_lt_of_le (by linarith) h2.1
    have hc : 0 ≤ c := h4.nonneg hτ0
    have hb : 0 ≤ b := (abs_nonneg _).trans (h3 X)
    refine ae_of_all _ fun Q => ?_
    unfold lmul
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (freeKernel3_pos hσ0 X Q)]
    calc _ ≤ (D * freeKernel3 (2 * s) X Q) * (b * (c * (D * freeKernel3 (2 * r) Q Y))) := by
          have k1 := freeKernel3_le hs h1.1 h1.2 X Q
          have k2 := freeKernel3_le hr h2.1 h2.2 Q Y
          have k3 := (h4.le Q Y).trans (mul_le_mul_of_nonneg_left k2 hc)
          have k4 := (freeKernel3_pos (ι := ι) (by linarith : 0 < 2 * s) X Q).le
          exact mul_le_mul k1 (mul_le_mul (h3 Q) k3 (abs_nonneg _) hb) (by positivity)
            (by positivity)
      _ = _ := by ring
  · exact (integrable_freeKernel3_mul (by linarith) (by linarith) X Y).const_mul _
  · exact ae_of_all _ fun Q => (tendsto_freeKernel3 hs hσ X Q).mul ((hV Q).mul (hKl Q))

/-- A sum over the grid is the integral of a step function of the time. -/
theorem sum_eq_integral (f : ℕ → ℝ) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∑ i ∈ Finset.range m, f (i + 1) =
      ∫ s, (Ioc 0 ((m : ℝ) * h)).indicator (fun s => h⁻¹ * f ⌈s / h⌉₊) s := by
  have hle : ∀ i : ℕ, (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := fun i => by
    push_cast
    nlinarith
  have hc : ∀ i : ℕ, EqOn (fun _ => h⁻¹ * f (i + 1)) (fun s => h⁻¹ * f ⌈s / h⌉₊)
      (Ioc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h)) := fun i s hs => by
    have : ⌈s / h⌉₊ = i + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      constructor
      · rw [lt_div_iff₀ hh]
        simpa using hs.1
      · rw [div_le_iff₀ hh]
        exact hs.2
    simp only [this]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
  rw [h0, ← intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i : ℝ) * h)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_of_le (hle i), ← setIntegral_congr_fun measurableSet_Ioc (hc i),
      ← intervalIntegral.integral_of_le (hle i), intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    field_simp
    ring
  · intro i _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact IntegrableOn.congr_fun (integrableOn_const measure_Ioc_lt_top.ne) (hc i) measurableSet_Ioc

theorem tendsto_ceil_mul {h : ℕ → ℝ} (h0 : ∀ n, 0 < h n) (hl : Tendsto h atTop (𝓝 0)) {s : ℝ}
    (hs : 0 < s) : Tendsto (fun n => (⌈s / h n⌉₊ : ℝ) * h n) atTop (𝓝 s) := by
  have hu : Tendsto (fun n => s + h n) atTop (𝓝 s) := by simpa using hl.const_add s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n => ?_) fun n => ?_
  · have := Nat.le_ceil (s / h n)
    rwa [div_le_iff₀ (h0 n)] at this
  · have := (Nat.ceil_lt_add_one (div_pos hs (h0 n)).le).le
    have h2 := mul_le_mul_of_nonneg_right this (h0 n).le
    rwa [add_mul, div_mul_cancel₀ _ (h0 n).ne', one_mul] at h2

theorem dyson3_succ (U : (ι → Space3) → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) (X Y : ι → Space3) :
    dyson3 U (k + 1) t X Y = -∫ s, (Ioc 0 t).indicator
      (fun s => comp (freeKernel3 s) (lmul U (dyson3 U k (t - s))) X Y) s := by
  rw [dyson3, intervalIntegral.integral_of_le ht.le, integral_indicator measurableSet_Ioc]
  simp only [comp, lmul, mul_assoc]

/-- The integrand of the discrete Duhamel formula at the time `s`. -/
def gridIntegrand (U : (ι → Space3) → ℝ) (h : ℝ) (k m : ℕ) (X Y : ι → Space3) (s : ℝ) : ℝ :=
  h⁻¹ * comp (freeKernel3 ((⌈s / h⌉₊ : ℕ) * h))
    (lmul (stepW U h) (gridTerm (stepW U h) h k (m - ⌈s / h⌉₊))) X Y

theorem gridIntegrand_eq (U : (ι → Space3) → ℝ) (h : ℝ) (k m : ℕ) (X Y : ι → Space3) (s : ℝ) :
    gridIntegrand U h k m X Y s = comp (freeKernel3 ((⌈s / h⌉₊ : ℕ) * h))
      (lmul (fun X => h⁻¹ * stepW U h X) (gridTerm (stepW U h) h k (m - ⌈s / h⌉₊))) X Y := by
  unfold gridIntegrand comp lmul
  rw [← integral_const_mul]
  congr 1 with Q
  ring

theorem measurable_gridIntegrand (U : (ι → Space3) → ℝ) (h : ℝ) (k m : ℕ) (X Y : ι → Space3) :
    Measurable (gridIntegrand U h k m X Y) := by
  have h1 : Measurable fun c : ℕ => h⁻¹ * comp (freeKernel3 ((c : ℕ) * h))
    (lmul (stepW U h) (gridTerm (stepW U h) h k (m - c))) X Y := measurable_from_top
  exact h1.comp (Nat.measurable_ceil.comp (measurable_id.div_const h))

theorem gridTerm_eq_integral (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h)
    (h1 : h * B ≤ 1) (k m : ℕ) (X Y : ι → Space3) :
    gridTerm (stepW U h) h (k + 1) m X Y =
      -∫ s, (Ioc 0 ((m : ℝ) * h)).indicator (gridIntegrand U h k m X Y) s := by
  rw [gridTerm_succ (measurable_stepW hU h) (abs_stepW_le hB hh h1) hh,
    sum_eq_integral (fun c : ℕ => comp (freeKernel3 ((c : ℕ) * h))
      (lmul (stepW U h) (gridTerm (stepW U h) h k (m - c))) X Y) hh m]
  rfl

omit [Fintype ι] in
theorem abs_inv_mul_stepW_le (hB : ∀ X, |U X| ≤ B) {h : ℝ} (hh : 0 < h) (h1 : h * B ≤ 1)
    (X : ι → Space3) : |h⁻¹ * stepW U h X| ≤ 2 * B := by
  rw [abs_mul, abs_of_pos (inv_pos.2 hh), inv_mul_le_iff₀ hh]
  linarith [abs_stepW_le hB hh h1 X]

theorem abs_gridIntegrand_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {h T : ℝ} (hh : 0 < h)
    (h1 : h * B ≤ 1) (k m : ℕ) (hT : ((m : ℝ) + 1) * h ≤ T) (X Y : ι → Space3) {s : ℝ}
    (hs : s ∈ Ioc 0 ((m : ℝ) * h)) : |gridIntegrand U h k m X Y s| ≤
      2 * B * ((2 * B * T) ^ k / k !) * freeKernel3 (((m : ℝ) + 1) * h) X Y := by
  rw [gridIntegrand_eq]
  have hc0 : 0 < ⌈s / h⌉₊ := Nat.ceil_pos.2 (div_pos hs.1 hh)
  have hcm : ⌈s / h⌉₊ ≤ m := Nat.ceil_le.2 ((div_le_iff₀ hh).2 hs.2)
  set c := ⌈s / h⌉₊
  have hcast : ((m - c : ℕ) : ℝ) = m - c := Nat.cast_sub hcm
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hle : (((m - c : ℕ) : ℝ) + 1) * h ≤ T := by
    refine le_trans ?_ hT
    rw [hcast]
    gcongr
    linarith
  have hd := (dominated_gridTerm_stepW hU hB hh h1 (m - c) k hle).lmul
    ((measurable_stepW hU h).const_mul h⁻¹) (abs_inv_mul_stepW_le hB hh h1)
  have hd' := ((Dominated.free (mul_pos hc0' hh)).comp hd (mul_pos hc0' hh) (by positivity)).le X Y
  rw [one_mul] at hd'
  have ht : (c : ℝ) * h + (((m - c : ℕ) : ℝ) + 1) * h = ((m : ℝ) + 1) * h := by
    rw [hcast]
    ring
  rwa [ht] at hd'

/-- The terms of the Dyson series on the time grid converge to the terms of the Dyson series. -/
theorem tendsto_gridTerm (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (k : ℕ) :
    ∀ {h : ℕ → ℝ} {m : ℕ → ℕ} {t : ℝ}, 0 < t → (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      Tendsto (fun n => ((m n : ℝ) + 1) * h n) atTop (𝓝 t) → ∀ X Y : ι → Space3,
      Tendsto (fun n => gridTerm (stepW U (h n)) (h n) k (m n) X Y) atTop
        (𝓝 (dyson3 U k t X Y)) := by
  induction k with
  | zero =>
    intro h m t ht h0 hl hm X Y
    simp_rw [fun n => gridTerm_zero_left (W := stepW U (h n)) (h0 n) (m n)]
    exact tendsto_freeKernel3 ht hm X Y
  | succ k ih =>
    intro h m t ht h0 hl hm X Y
    have hB0 := bound_nonneg hB
    have hs1 : ∀ᶠ n in atTop, h n * B ≤ 1 := by
      have : Tendsto (fun n => h n * B) atTop (𝓝 0) := by simpa using hl.mul_const B
      exact this.eventually (Iic_mem_nhds one_pos)
    have hs2 : ∀ᶠ n in atTop, ((m n : ℝ) + 1) * h n ≤ 2 * t :=
      hm.eventually (Iic_mem_nhds (by linarith))
    have hs3 : ∀ᶠ n in atTop, freeKernel3 (((m n : ℝ) + 1) * h n) X Y ≤ freeKernel3 t X Y + 1 :=
      (tendsto_freeKernel3 ht hm X Y).eventually (Iic_mem_nhds (by linarith))
    have hmh : Tendsto (fun n => (m n : ℝ) * h n) atTop (𝓝 t) := by
      have := hm.sub hl
      simp only [sub_zero] at this
      exact this.congr fun n => by ring
    rw [dyson3_succ U k ht]
    refine Tendsto.congr' (f₁ := fun n => -∫ s, (Ioc 0 ((m n : ℝ) * h n)).indicator
      (gridIntegrand U (h n) k (m n) X Y) s) ?_ (Tendsto.neg ?_)
    · filter_upwards [hs1] with n hn
      exact (gridTerm_eq_integral hU hB (h0 n) hn k (m n) X Y).symm
    set C : ℝ := 2 * B * ((2 * B * (2 * t)) ^ k / k !) * (freeKernel3 t X Y + 1)
    have hC : 0 ≤ C := by
      have := (freeKernel3_pos ht X Y).le
      positivity
    refine tendsto_integral_filter_of_dominated_convergence
      ((Ioc 0 (2 * t)).indicator fun _ => C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ((measurable_gridIntegrand U (h n) k (m n) X Y).indicator
          measurableSet_Ioc).aestronglyMeasurable
    · filter_upwards [hs1, hs2, hs3] with n h1 h2 h3
      refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Ioc 0 ((m n : ℝ) * h n)
      · have hs' : s ∈ Ioc 0 (2 * t) := ⟨hs.1, hs.2.trans (le_trans (by linarith [h0 n]) h2)⟩
        rw [indicator_of_mem hs, indicator_of_mem hs', Real.norm_eq_abs]
        refine (abs_gridIntegrand_le hU hB (h0 n) h1 k (m n) h2 X Y hs).trans ?_
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      · rw [indicator_of_notMem hs, norm_zero]
        exact indicator_nonneg (fun _ _ => hC) s
    · exact (integrable_indicator_iff measurableSet_Ioc).2
        (integrableOn_const measure_Ioc_lt_top.ne)
    · have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hst
      rcases le_or_gt s 0 with hs0 | hs0
      · simp [indicator, not_lt.2 hs0]
      rcases lt_or_gt_of_ne hst with hlt | hgt
      swap
      · rw [indicator_of_notMem (fun hs => absurd hs.2 (not_le.2 hgt))]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hmh.eventually (Iio_mem_nhds hgt)] with n hn
        rw [indicator_of_notMem (fun hs => absurd hs.2 (not_le.2 hn))]
      · have hσ := tendsto_ceil_mul h0 hl hs0
        have hev : ∀ᶠ n in atTop, (⌈s / h n⌉₊ : ℝ) * h n < (m n : ℝ) * h n :=
          hσ.eventually_lt hmh hlt
        have hcm : ∀ᶠ n in atTop, ⌈s / h n⌉₊ ≤ m n := by
          filter_upwards [hev] with n hn
          exact_mod_cast (lt_of_mul_lt_mul_right hn (h0 n).le).le
        have hτ : Tendsto (fun n => (((m n - ⌈s / h n⌉₊ : ℕ) : ℝ) + 1) * h n) atTop
            (𝓝 (t - s)) := by
          refine (hm.sub hσ).congr' ?_
          filter_upwards [hcm] with n hn
          rw [Nat.cast_sub hn]
          ring
        have hst' : s ∈ Ioc 0 t := ⟨hs0, hlt.le⟩
        rw [indicator_of_mem hst']
        have key := tendsto_comp (b := 2 * B) (c := (2 * B * (2 * t)) ^ k / k !) hs0
          (sub_pos.2 hlt) hσ hτ (V := fun n X => (h n)⁻¹ * stepW U (h n) X)
          (K := fun n => gridTerm (stepW U (h n)) (h n) k (m n - ⌈s / h n⌉₊))
          (fun n => (measurable_stepW hU (h n)).const_mul _)
          (by filter_upwards [hs1] with n h1 using abs_inv_mul_stepW_le hB (h0 n) h1)
          (fun Q => tendsto_stepW h0 hl Q)
          (by
            filter_upwards [hs1, hs2, hcm] with n h1 h2 h3
            refine dominated_gridTerm_stepW hU hB (h0 n) h1 _ k (le_trans ?_ h2)
            have := (h0 n).le
            gcongr
            exact Nat.sub_le _ _) X Y
          (fun Q => ih (sub_pos.2 hlt) h0 hl hτ Q Y)
        refine key.congr' ?_
        filter_upwards [hev] with n hn
        have hs' : s ∈ Ioc 0 ((m n : ℝ) * h n) := by
          refine ⟨hs0, le_trans ?_ hn.le⟩
          have := Nat.le_ceil (s / h n)
          rwa [div_le_iff₀ (h0 n)] at this
        rw [indicator_of_mem hs', gridIntegrand_eq]

end BoseSuperfluid.Model3D.Trotter
