-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums over 3D lattice shifts of several particles

Adapted to 3D from `BoseGas2D.Gas.GasLimitSums`, additionally providing exponential-moment
summability `exp (|t| * |∑ u_i 0|)` for Lemma 2.1(ii).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseSuperfluid.Model3D.Limit

/-- A product of sums is a sum of products, for terms in `[0,∞]`. -/
theorem ennreal_prod_tsum {κ : Type*} : ∀ (n : ℕ) (f : Fin n → κ → ℝ≥0∞),
    ∏ i, ∑' k, f i k = ∑' u : Fin n → κ, ∏ i, f i (u i)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_succ, ennreal_prod_tsum n, ← (Fin.consEquiv (fun _ => κ)).tsum_eq,
      ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

/-- Products of summable functions are summable. -/
theorem summable_pi_prod {κ : Type*} {n : ℕ} {f : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ f i k)
    (hs : ∀ i, Summable (f i)) : Summable fun u : Fin n → κ => ∏ i, f i (u i) := by
  have hne : ∑' u : Fin n → κ, ∏ i, ENNReal.ofReal (f i (u i)) ≠ ∞ := by
    rw [← ennreal_prod_tsum n fun i k => ENNReal.ofReal (f i k)]
    exact ENNReal.prod_ne_top fun i _ => (hs i).tsum_ofReal_ne_top
  refine (ENNReal.summable_toReal hne).congr fun u => ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (h0 i (u i))

theorem summable_int_gauss {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) := by
  have hnat : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) := by
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hc
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hc
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h0.add h2)
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have hexp : Real.exp (-c * (k : ℝ) ^ 2) ≤ Real.exp (-c * k) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ) ^ 2)
    simpa [add_mul] using this
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

/-- Exponentially tilted integer Gaussian series is summable for every `a : ℝ` and `c > 0`. -/
theorem summable_int_exp_gauss {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun k : ℤ => Real.exp (a * (k : ℝ) - c * (k : ℝ) ^ 2) := by
  have hnat : ∀ b : ℝ, Summable fun k : ℕ => Real.exp (b * (k : ℝ) - c * (k : ℝ) ^ 2) := by
    intro b
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 (half_pos hc)
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_)
      (h0.mul_left (Real.exp (b ^ 2 / (2 * c) + c / 2)))
    simp only [pow_zero, one_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have hsq : 0 ≤ (b - c * (k : ℝ)) ^ 2 / (2 * c) := by positivity
    have hid : b * (k : ℝ) - c * (k : ℝ) ^ 2 =
        b ^ 2 / (2 * c) - (b - c * (k : ℝ)) ^ 2 / (2 * c) - (c / 2) * (k : ℝ) ^ 2 := by
      field_simp; ring
    nlinarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat a
  · refine (hnat (-a)).congr fun k => ?_
    simp only [Int.cast_neg, Int.cast_natCast]
    congr 1; ring

theorem norm_period3_sq (L : ℝ) (u : Fin 3 → ℤ) :
    ‖period3 L u‖ ^ 2 =
      L ^ 2 * (u 0 : ℝ) ^ 2 + L ^ 2 * (u 1 : ℝ) ^ 2 + L ^ 2 * (u 2 : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [period3, mul_pow]

theorem summable_heat3_period3 {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Summable fun u : Fin 3 → ℤ => (1 + (u 0 : ℝ) ^ 2) * heat3 t (period3 L u) := by
  have hc : 0 < L ^ 2 / (4 * t) := by positivity
  have hpi := Real.pi_pos
  have hsum := (summable_pi_prod (n := 3) (f := fun _ (k : ℤ) =>
    (1 + (k : ℝ) ^ 2) * Real.exp (-(L ^ 2 / (4 * t)) * (k : ℝ) ^ 2)) (fun _ k => by positivity)
    fun _ => summable_int_gauss hc).mul_left ((4 * Real.pi * t) ^ (-(3 / 2 : ℝ)))
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) hsum
  · unfold heat3; positivity
  · rw [Fin.prod_univ_three]
    have hexp : Real.exp (-‖period3 L u‖ ^ 2 / (4 * t)) =
        Real.exp (-(L ^ 2 / (4 * t)) * (u 0 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 1 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 2 : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_period3_sq]
      congr 1; field_simp; ring
    unfold heat3
    rw [hexp]
    have h1 : (1 : ℝ) ≤ 1 + (u 1 : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : (1 : ℝ) ≤ 1 + (u 2 : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h12 : (1 : ℝ) ≤ (1 + (u 1 : ℝ) ^ 2) * (1 + (u 2 : ℝ) ^ 2) := by nlinarith
    have hpos : 0 ≤ (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * ((1 + (u 0 : ℝ) ^ 2) *
        (Real.exp (-(L ^ 2 / (4 * t)) * (u 0 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 1 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 2 : ℝ) ^ 2))) := by positivity
    have := mul_le_mul_of_nonneg_left h12 hpos
    linarith

theorem summable_exp_heat3_period3 {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (a : ℝ) :
    Summable fun u : Fin 3 → ℤ => Real.exp (a * (u 0 : ℝ)) * heat3 t (period3 L u) := by
  have hc : 0 < L ^ 2 / (4 * t) := by positivity
  have hpi := Real.pi_pos
  let f : Fin 3 → ℤ → ℝ := ![
    fun k => Real.exp (a * (k : ℝ) - (L ^ 2 / (4 * t)) * (k : ℝ) ^ 2),
    fun k => Real.exp (-(L ^ 2 / (4 * t)) * (k : ℝ) ^ 2),
    fun k => Real.exp (-(L ^ 2 / (4 * t)) * (k : ℝ) ^ 2)]
  have hsum : Summable fun u : Fin 3 → ℤ =>
      (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * ∏ i : Fin 3, f i (u i) := by
    refine (summable_pi_prod (n := 3) (f := f) (fun i k => ?_) (fun i => ?_)).mul_left _
    · fin_cases i <;> exact (Real.exp_pos _).le
    · fin_cases i
      · exact summable_int_exp_gauss hc a
      · simpa [f, neg_mul] using summable_int_exp_gauss hc 0
      · simpa [f, neg_mul] using summable_int_exp_gauss hc 0
  refine hsum.congr fun u => ?_
  rw [Fin.prod_univ_three]
  simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold heat3
  rw [← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add, norm_period3_sq]
  congr 2; field_simp; ring

/-- The 3D heat kernel at a bounded distance from a lattice vector. -/
theorem heat3_add_period3_le {t D : ℝ} (ht : 0 < t) (L : ℝ) {z : Space3} (hz : ‖z‖ ≤ D)
    (u : Fin 3 → ℤ) :
    heat3 t (z + period3 L u) ≤
      4 * Real.exp (D ^ 2 / (4 * t)) * heat3 (2 * t) (period3 L u) := by
  have hpi := Real.pi_pos
  have htri : ‖period3 L u‖ ≤ ‖z + period3 L u‖ + ‖z‖ := by
    have := norm_sub_le (z + period3 L u) z
    simpa using this
  have hsq : ‖period3 L u‖ ^ 2 ≤ 2 * ‖z + period3 L u‖ ^ 2 + 2 * D ^ 2 := by
    have h1 : ‖period3 L u‖ ^ 2 ≤ (‖z + period3 L u‖ + ‖z‖) ^ 2 := by gcongr
    have h2 : ‖z‖ ^ 2 ≤ D ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖z + period3 L u‖ - ‖z‖)]
  have hexp : Real.exp (-‖z + period3 L u‖ ^ 2 / (4 * t)) ≤
      Real.exp (D ^ 2 / (4 * t)) * Real.exp (-‖period3 L u‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← sub_nonneg]
    have : D ^ 2 / (4 * t) + -‖period3 L u‖ ^ 2 / (4 * (2 * t)) - -‖z + period3 L u‖ ^ 2 / (4 * t) =
        (2 * ‖z + period3 L u‖ ^ 2 + 2 * D ^ 2 - ‖period3 L u‖ ^ 2) / (8 * t) := by
      field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  have hpref : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) ≤ 4 * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) := by
    have h2r : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have heq : (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right h2r (by positivity)
  unfold heat3
  calc (4 * Real.pi * t) ^ (-(3 / 2 : ℝ)) * Real.exp (-‖z + period3 L u‖ ^ 2 / (4 * t))
      ≤ (4 * (4 * Real.pi * (2 * t)) ^ (-(3 / 2 : ℝ))) *
        (Real.exp (D ^ 2 / (4 * t)) * Real.exp (-‖period3 L u‖ ^ 2 / (4 * (2 * t)))) := by
        exact mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- The factor `∏_i (1 + (u_i)₁²)`, which dominates polynomial weights of the shifts. -/
def windFactor3 {n : ℕ} (u : Fin n → Fin 3 → ℤ) : ℝ := ∏ i, (1 + (u i 0 : ℝ) ^ 2)

/-- A summable bound for the 3D free kernel between configurations at distance at most `D`. -/
def shiftBound3 (L t D : ℝ) {n : ℕ} (u : Fin n → Fin 3 → ℤ) : ℝ :=
  ∏ i, 4 * Real.exp (D ^ 2 / (4 * t)) * heat3 (2 * t) (period3 L (u i))

theorem shiftBound3_nonneg {t : ℝ} (ht : 0 < t) (L D : ℝ) {n : ℕ} (u : Fin n → Fin 3 → ℤ) :
    0 ≤ shiftBound3 L t D u := by
  have hpi := Real.pi_pos
  unfold shiftBound3 heat3; positivity

theorem windFactor3_nonneg {n : ℕ} (u : Fin n → Fin 3 → ℤ) : 0 ≤ windFactor3 u := by
  unfold windFactor3; positivity

theorem one_le_windFactor3 {n : ℕ} (u : Fin n → Fin 3 → ℤ) : 1 ≤ windFactor3 u :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

theorem sum_le_prod_one_add {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i, mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha i)),
      mul_nonneg (ha i) h0]

theorem sq_sum_le_windFactor3 {n : ℕ} (u : Fin n → Fin 3 → ℤ) :
    (∑ i, (u i 0 : ℝ)) ^ 2 ≤ n * windFactor3 u := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (u i 0 : ℝ))
  have h2 := sum_le_prod_one_add Finset.univ fun i => sq_nonneg (u i 0 : ℝ)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  unfold windFactor3; linarith

theorem summable_windFactor3_mul_shiftBound3 {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D : ℝ) (n : ℕ) :
    Summable fun u : Fin n → Fin 3 → ℤ => windFactor3 u * shiftBound3 L t D u := by
  have hpi := Real.pi_pos
  have hs := (summable_heat3_period3 hL (by positivity : 0 < 2 * t)).mul_left
    (4 * Real.exp (D ^ 2 / (4 * t)))
  refine (summable_pi_prod (n := n) (f := fun _ => _) (fun _ u => ?_) fun _ => hs).congr fun u => ?_
  · unfold heat3; positivity
  · unfold windFactor3 shiftBound3
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring

theorem summable_exp_mul_shiftBound3 {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D a : ℝ) (n : ℕ) :
    Summable fun u : Fin n → Fin 3 → ℤ => Real.exp (a * ∑ i, (u i 0 : ℝ)) * shiftBound3 L t D u := by
  have hpi := Real.pi_pos
  have hs := (summable_exp_heat3_period3 hL (by positivity : 0 < 2 * t) a).mul_left
    (4 * Real.exp (D ^ 2 / (4 * t)))
  refine (summable_pi_prod (n := n) (f := fun _ => _) (fun _ u => ?_) fun _ => hs).congr fun u => ?_
  · unfold heat3; positivity
  · unfold shiftBound3
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring

theorem freeKernel3_le_shiftBound3 {t D : ℝ} (ht : 0 < t) (L : ℝ) {n : ℕ} {X Y : Fin n → Space3}
    (hD : ∀ i, ‖Y i - X i‖ ≤ D) (u : Fin n → Fin 3 → ℤ) :
    freeKernel3 t X (fun i => Y i + period3 L (u i)) ≤ shiftBound3 L t D u := by
  have hpi := Real.pi_pos
  unfold freeKernel3 shiftBound3
  refine Finset.prod_le_prod₀ (fun i _ => by unfold heat3; positivity) fun i _ => ?_
  rw [add_sub_right_comm]
  exact heat3_add_period3_le ht L (hD i) (u i)

end BoseSuperfluid.Model3D.Limit
