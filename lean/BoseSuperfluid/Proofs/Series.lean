-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The cycle-series bound

For `β > 0` and `z ∈ (0, 1)` the double series
`∑_{k=1}^{N} ∑_{w ≠ 0} |w|² / (k (kβ)^{3/2}) · exp(-k|log z| - π S² |w|² / (kβ))`
is bounded by `C e^{-γ₀ S}` uniformly in `S ≥ 1` and `N`.

Proof: split `-k|log z| = -(1/2)k|log z| - (1/2)k|log z|`; by AM–GM
`(1/2)k|log z| + π S²|w|²/(kβ) ≥ 2 γ₀ S |w|`, and `2 γ₀ S |w| ≥ γ₀ S + γ₀ |w|` for `S, |w| ≥ 1`.
Each term is then at most `e^{-γ₀ S} · β^{-3/2} e^{-(1/2)k|log z|} · |w|² e^{-γ₀|w|}`; the series
over `k` is geometric, and the series over `w ∈ ℤ³` is dominated by a product of
one-dimensional exponential series.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

/-- A product `∏ i, ψ (w i)` of a nonnegative summable function on `ℤ` is summable over
`w : Fin n → ℤ`. -/
theorem h4_summable_pi_prod (ψ : ℤ → ℝ) (hψ : Summable ψ) (h0 : ∀ m, 0 ≤ ψ m) :
    ∀ n : ℕ, Summable (fun w : Fin n → ℤ => ∏ i, ψ (w i))
  | 0 => Summable.of_finite
  | n + 1 => by
    have ih := h4_summable_pi_prod ψ hψ h0 n
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
    have hprod := hψ.mul_of_nonneg ih (fun m => h0 m)
      (fun v => Finset.prod_nonneg fun i _ => h0 (v i))
    refine hprod.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- `m ↦ exp(-c|m|)` is summable over `ℤ` for `c > 0`. -/
theorem h4_summable_exp_abs {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-(c * |(m : ℝ)|))) := by
  have hnat : Summable (fun n : ℕ => Real.exp (n * (-c))) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  apply Summable.of_nat_of_neg
  · refine hnat.congr fun n => ?_
    simp [mul_comm]
  · refine hnat.congr fun n => ?_
    simp [mul_comm]

/-- Each coordinate is bounded by the Euclidean length. -/
theorem h4_abs_le_wnorm (w : Fin 3 → ℤ) (i : Fin 3) : |((w i : ℤ) : ℝ)| ≤ wnorm w :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ((w j : ℤ) : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- A nonzero lattice vector has length at least `1`. -/
theorem h4_one_le_wnorm {w : Fin 3 → ℤ} (hw : w ≠ 0) : 1 ≤ wnorm w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have h1 : (1 : ℤ) ≤ |w i| := Int.one_le_abs (by simpa using hi)
  have h2 : (1 : ℝ) ≤ |((w i : ℤ) : ℝ)| := by exact_mod_cast h1
  exact h2.trans (h4_abs_le_wnorm w i)

/-- `x² ≤ (2/ε²) e^{εx}` for `x ≥ 0`, `ε > 0`. -/
theorem h4_sq_le_exp {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    x ^ 2 ≤ 2 / ε ^ 2 * Real.exp (ε * x) := by
  have h := Real.quadratic_le_exp_of_nonneg (mul_nonneg hε.le hx)
  have h' : (ε * x) ^ 2 ≤ 2 * Real.exp (ε * x) := by nlinarith [mul_nonneg hε.le hx]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith

/-- `|w|² e^{-γ|w|}` is dominated by a product of one-dimensional exponentials. -/
theorem h4_g_le {γ : ℝ} (hγ : 0 < γ) (w : Fin 3 → ℤ) :
    wnorm w ^ 2 * Real.exp (-(γ * wnorm w)) ≤
      8 / γ ^ 2 * ∏ i, Real.exp (-(γ / 6 * |((w i : ℤ) : ℝ)|)) := by
  have hx : 0 ≤ wnorm w := Real.sqrt_nonneg _
  have hsq := h4_sq_le_exp hx (half_pos hγ)
  have hsum : ∑ i, |((w i : ℤ) : ℝ)| ≤ 3 * wnorm w := by
    simp only [Fin.sum_univ_three]
    linarith [h4_abs_le_wnorm w 0, h4_abs_le_wnorm w 1, h4_abs_le_wnorm w 2]
  have hprod : ∏ i, Real.exp (-(γ / 6 * |((w i : ℤ) : ℝ)|)) =
      Real.exp (-(γ / 6 * ∑ i, |((w i : ℤ) : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hprod]
  have hexp : Real.exp (γ / 2 * wnorm w) * Real.exp (-(γ * wnorm w)) =
      Real.exp (-(γ / 2 * wnorm w)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hconst : 2 / (γ / 2) ^ 2 = 8 / γ ^ 2 := by field_simp; norm_num
  calc wnorm w ^ 2 * Real.exp (-(γ * wnorm w))
      ≤ 2 / (γ / 2) ^ 2 * Real.exp (γ / 2 * wnorm w) * Real.exp (-(γ * wnorm w)) := by
        gcongr
    _ = 8 / γ ^ 2 * Real.exp (-(γ / 2 * wnorm w)) := by rw [mul_assoc, hexp, hconst]
    _ ≤ 8 / γ ^ 2 * Real.exp (-(γ / 6 * ∑ i, |((w i : ℤ) : ℝ)|)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hsum hγ.le]

/-- `w ↦ |w|² e^{-γ|w|}` is summable over `ℤ³` for `γ > 0`. -/
theorem h4_summable_g {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun w : Fin 3 → ℤ => wnorm w ^ 2 * Real.exp (-(γ * wnorm w))) := by
  have hψ := h4_summable_exp_abs (c := γ / 6) (by positivity)
  have hP := (h4_summable_pi_prod _ hψ (fun m => (Real.exp_pos _).le) 3).mul_left (8 / γ ^ 2)
  exact Summable.of_nonneg_of_le (fun w => by positivity) (h4_g_le hγ) hP

/-- AM–GM: `√(2πa/β) S x ≤ k a / 2 + π S² x² / (kβ)`. -/
theorem h4_amgm {a β k S x : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) (hk : 0 < k) (hS : 0 ≤ S)
    (hx : 0 ≤ x) :
    Real.sqrt (2 * π * a / β) * S * x ≤ k * a / 2 + π * S ^ 2 * x ^ 2 / (k * β) := by
  have hq0 : 0 ≤ Real.sqrt (2 * π * a / β) := Real.sqrt_nonneg _
  have hq2 : Real.sqrt (2 * π * a / β) ^ 2 = 2 * π * a / β := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ k * a / 2 := by positivity
  have hB0 : 0 ≤ π * S ^ 2 * x ^ 2 / (k * β) := by positivity
  have hAB : 4 * (k * a / 2) * (π * S ^ 2 * x ^ 2 / (k * β)) =
      (Real.sqrt (2 * π * a / β) * S * x) ^ 2 := by
    rw [mul_pow, mul_pow, hq2]; field_simp; ring
  have hX : 0 ≤ Real.sqrt (2 * π * a / β) * S * x := by positivity
  nlinarith [sq_nonneg (k * a / 2 - π * S ^ 2 * x ^ 2 / (k * β))]

/-- The bound on one term of the double series. -/
theorem h4_term_bound {β z S : ℝ} (hβ : 0 < β) (hS : 1 ≤ S) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin 3 → ℤ) :
    (if w = 0 then 0 else
        wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)))
      ≤ Real.exp (-(gamma0 β z * S)) *
        ((β ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(|Real.log z| / 2)) ^ k) *
        (wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w))) := by
  split_ifs with hw
  · positivity
  have hγdef : gamma0 β z = Real.sqrt (2 * π * |Real.log z| / β) / 2 := rfl
  have hγ0 : 0 ≤ gamma0 β z := by rw [hγdef]; positivity
  have hx1 : 1 ≤ wnorm w := h4_one_le_wnorm hw
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hamgm := h4_amgm (abs_nonneg (Real.log z)) hβ hk0 (by linarith : (0 : ℝ) ≤ S)
    (by linarith : (0 : ℝ) ≤ wnorm w)
  have hq : Real.sqrt (2 * π * |Real.log z| / β) = 2 * gamma0 β z := by rw [hγdef]; ring
  rw [hq] at hamgm
  have hsplit : gamma0 β z * S + gamma0 β z * wnorm w ≤ 2 * gamma0 β z * S * wnorm w := by
    nlinarith [mul_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hS)) (by linarith : (0 : ℝ) ≤ wnorm w),
      mul_nonneg (mul_nonneg hγ0 (sub_nonneg.2 hx1)) (by linarith : (0 : ℝ) ≤ S)]
  have hden : β ^ (3 / 2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ) := by
    have h1 : β ^ (3 / 2 : ℝ) ≤ ((k : ℝ) * β) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hβ.le (by nlinarith) (by norm_num)
    have h2 : 0 ≤ ((k : ℝ) * β) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hβpos : 0 < β ^ (3 / 2 : ℝ) := by positivity
  have hinv : 1 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) ≤ (β ^ (3 / 2 : ℝ))⁻¹ := by
    rw [one_div]; exact inv_anti₀ hβpos hden
  have hexp : Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)) ≤
      Real.exp (-(|Real.log z| / 2)) ^ k *
        (Real.exp (-(gamma0 β z * S)) * Real.exp (-(gamma0 β z * wnorm w))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
        Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β))
      = wnorm w ^ 2 * (1 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ))) *
        Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)) := by
        ring
    _ ≤ wnorm w ^ 2 * (β ^ (3 / 2 : ℝ))⁻¹ * (Real.exp (-(|Real.log z| / 2)) ^ k *
        (Real.exp (-(gamma0 β z * S)) * Real.exp (-(gamma0 β z * wnorm w)))) := by
        gcongr
    _ = _ := by ring

/-- The bound on the inner series over `w`, for one `k ≥ 1`. -/
theorem h4_inner_bound {β z S : ℝ} (hβ : 0 < β) (hγ : 0 < gamma0 β z) (hS : 1 ≤ S) {k : ℕ}
    (hk : 1 ≤ k) :
    ∑' w : Fin 3 → ℤ, (if w = 0 then 0 else
        wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)))
      ≤ Real.exp (-(gamma0 β z * S)) *
        ((β ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(|Real.log z| / 2)) ^ k) *
        ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w)) := by
  have hb := (h4_summable_g hγ).mul_left (Real.exp (-(gamma0 β z * S)) *
    ((β ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(|Real.log z| / 2)) ^ k))
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (h4_term_bound hβ hS hk) ?_ hb
  exact Summable.of_nonneg_of_le (fun w => by split_ifs <;> positivity)
    (h4_term_bound hβ hS hk) hb

theorem sec5_series_bound_proof (β z : ℝ) (hβ : 0 < β) (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C > 0, ∀ S : ℝ, 1 ≤ S → ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, ∑' w : Fin 3 → ℤ,
      (if w = 0 then 0 else
        wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)))
      ≤ C * Real.exp (-(gamma0 β z * S)) := by
  have ha : 0 < |Real.log z| := abs_pos.mpr (Real.log_neg hz0 hz1).ne
  have hγ : 0 < gamma0 β z := by
    have hγdef : gamma0 β z = Real.sqrt (2 * π * |Real.log z| / β) / 2 := rfl
    rw [hγdef]
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
  have hr0 : 0 ≤ Real.exp (-(|Real.log z| / 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(|Real.log z| / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hG0 : 0 ≤ ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w)) :=
    tsum_nonneg fun w => by positivity
  have hK0 : 0 ≤ (β ^ (3 / 2 : ℝ))⁻¹ *
      ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w)) := by positivity
  have hinv0 : 0 ≤ (1 - Real.exp (-(|Real.log z| / 2)))⁻¹ := inv_nonneg.mpr (by linarith)
  refine ⟨(β ^ (3 / 2 : ℝ))⁻¹ *
      (∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w))) *
      (1 - Real.exp (-(|Real.log z| / 2)))⁻¹ + 1,
    add_pos_of_nonneg_of_pos (mul_nonneg hK0 hinv0) one_pos, fun S hS N => ?_⟩
  have hgeom : ∑ k ∈ Finset.Icc 1 N, Real.exp (-(|Real.log z| / 2)) ^ k ≤
      (1 - Real.exp (-(|Real.log z| / 2)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun _ _ => pow_nonneg hr0 _)
  have hE := Real.exp_pos (-(gamma0 β z * S))
  calc _ ≤ ∑ k ∈ Finset.Icc 1 N, Real.exp (-(gamma0 β z * S)) *
          ((β ^ (3 / 2 : ℝ))⁻¹ *
            ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w))) *
          Real.exp (-(|Real.log z| / 2)) ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        refine (h4_inner_bound hβ hγ hS (Finset.mem_Icc.mp hk).1).trans (le_of_eq ?_)
        ring
    _ = Real.exp (-(gamma0 β z * S)) *
          ((β ^ (3 / 2 : ℝ))⁻¹ *
            ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w))) *
          ∑ k ∈ Finset.Icc 1 N, Real.exp (-(|Real.log z| / 2)) ^ k := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(gamma0 β z * S)) *
          ((β ^ (3 / 2 : ℝ))⁻¹ *
            ∑' w : Fin 3 → ℤ, wnorm w ^ 2 * Real.exp (-(gamma0 β z * wnorm w))) *
          (1 - Real.exp (-(|Real.log z| / 2)))⁻¹ := by
        gcongr
    _ ≤ _ := by
        nlinarith [mul_nonneg (mul_nonneg hK0 hinv0) hE.le]

end BoseSuperfluid
