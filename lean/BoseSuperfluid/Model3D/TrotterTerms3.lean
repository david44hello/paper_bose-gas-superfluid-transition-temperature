-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.TrotterComp3
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The Dyson series on a time grid

With `P = exp(hΔ)` and a function `W`, the kernel of `P ((1 - W) P)^m` is the sum over `k` of the
terms with `k` factors `-W`. These terms satisfy a recursion of Pascal type, which gives the bound
with the binomial coefficient, and a discrete Duhamel formula.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Nat

namespace BoseSuperfluid.Model3D.Trotter

variable {ι : Type*} [Fintype ι]

/-- The part of the kernel of `P ((1 - W) P)^m` with `k` factors `-W`, where `P = exp(hΔ)`. -/
def gridTerm (W : (ι → Space3) → ℝ) (h : ℝ) : ℕ → ℕ → (ι → Space3) → (ι → Space3) → ℝ
  | 0, 0, X, Y => freeKernel3 h X Y
  | _ + 1, 0, _, _ => 0
  | 0, m + 1, X, Y => comp (freeKernel3 h) (gridTerm W h 0 m) X Y
  | k + 1, m + 1, X, Y => comp (freeKernel3 h) (gridTerm W h (k + 1) m) X Y -
      comp (freeKernel3 h) (lmul W (gridTerm W h k m)) X Y

variable {W : (ι → Space3) → ℝ} {h β : ℝ}

theorem dominated_gridTerm (hW : Measurable W) (hβ : ∀ X, |W X| ≤ β) (hh : 0 < h) (m k : ℕ) :
    Dominated (β ^ k * m.choose k) ((m + 1) * h) (gridTerm W h k m) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa [gridTerm] using Dominated.free (ι := ι) hh
    | succ k => simpa [gridTerm] using Dominated.zero (ι := ι) h
  | succ m ih =>
    have hm : 0 < ((m : ℝ) + 1) * h := by positivity
    have ht : ((m + 1 : ℕ) + 1 : ℝ) * h = h + ((m : ℝ) + 1) * h := by push_cast; ring
    rw [ht]
    cases k with
    | zero =>
      have he : gridTerm W h 0 (m + 1) = comp (freeKernel3 h) (gridTerm W h 0 m) := by
        funext X Y
        rw [gridTerm]
      rw [he]
      simpa using (Dominated.free hh).comp (ih 0) hh hm
    | succ k =>
      have h1 := (Dominated.free hh).comp (ih (k + 1)) hh hm
      have h2 := (Dominated.free hh).comp ((ih k).lmul hW hβ) hh hm
      have h3 := h1.sub h2
      refine ⟨h3.measurable, fun X Y => (h3.le X Y).trans_eq ?_⟩
      rw [Nat.choose_succ_succ]
      push_cast
      ring

theorem gridTerm_eq_zero (hW : Measurable W) (hβ : ∀ X, |W X| ≤ β) (hh : 0 < h) {m k : ℕ}
    (hk : m < k) (X Y : ι → Space3) : gridTerm W h k m X Y = 0 := by
  have := (dominated_gridTerm hW hβ hh m k).le X Y
  rw [Nat.choose_eq_zero_of_lt hk] at this
  simpa using this

theorem gridTerm_zero_left (hh : 0 < h) (m : ℕ) :
    gridTerm W h 0 m = freeKernel3 (((m : ℝ) + 1) * h) := by
  induction m with
  | zero => funext X Y; simp [gridTerm]
  | succ m ih =>
    funext X Y
    rw [gridTerm, ih, comp_freeKernel3 hh (by positivity)]
    congr 1
    push_cast
    ring

/-- The discrete Duhamel formula. -/
theorem gridTerm_succ (hW : Measurable W) (hβ : ∀ X, |W X| ≤ β) (hh : 0 < h) (k m : ℕ)
    (X Y : ι → Space3) :
    gridTerm W h (k + 1) m X Y = -∑ i ∈ Finset.range m,
      comp (freeKernel3 ((i + 1 : ℕ) * h)) (lmul W (gridTerm W h k (m - (i + 1)))) X Y := by
  induction m generalizing X Y with
  | zero => simp [gridTerm]
  | succ m ih =>
    rw [gridTerm, Finset.sum_range_succ']
    have hD : ∀ j : ℕ, Dominated (β * (β ^ k * j.choose k)) (((j : ℝ) + 1) * h)
        (lmul W (gridTerm W h k j)) :=
      fun j => (dominated_gridTerm hW hβ hh j k).lmul hW hβ
    have hpos : ∀ j : ℕ, 0 < ((j : ℝ) + 1) * h := fun j => by positivity
    have hpos' : ∀ j : ℕ, 0 < ((j + 1 : ℕ) : ℝ) * h := fun j => by positivity
    have h1 : comp (freeKernel3 h) (gridTerm W h (k + 1) m) X Y = -∑ i ∈ Finset.range m,
        comp (freeKernel3 ((i + 1 + 1 : ℕ) * h)) (lmul W (gridTerm W h k (m - (i + 1)))) X Y := by
      rw [← Finset.sum_neg_distrib]
      calc comp (freeKernel3 h) (gridTerm W h (k + 1) m) X Y
          = ∫ Q, ∑ i ∈ Finset.range m, -(freeKernel3 h X Q * comp (freeKernel3 ((i + 1 : ℕ) * h))
              (lmul W (gridTerm W h k (m - (i + 1)))) Q Y) := by
            unfold comp
            congr 1 with Q
            rw [ih Q Y, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
            rfl
        _ = ∑ i ∈ Finset.range m, -comp (freeKernel3 h) (comp (freeKernel3 ((i + 1 : ℕ) * h))
              (lmul W (gridTerm W h k (m - (i + 1))))) X Y := by
            rw [integral_finsetSum]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_neg]
              rfl
            · intro i _
              exact ((Dominated.free hh).integrable ((Dominated.free (hpos' i)).comp
                (hD (m - (i + 1))) (hpos' i) (hpos _)) hh (add_pos (hpos' i) (hpos _)) X Y).neg
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(Dominated.free hh).comp_assoc (Dominated.free (hpos' i)) (hD (m - (i + 1))) hh
              (hpos' i) (hpos _), comp_freeKernel3 hh (hpos' i)]
            congr 4
            push_cast
            ring
    rw [h1]
    simp only [Nat.add_sub_add_right, zero_add, Nat.cast_one, one_mul, Nat.add_sub_cancel]
    rw [neg_add, sub_eq_add_neg]

/-- The expansion of `P ((1 - W) P)^m` in the number of factors `W`. -/
theorem eq_sum_gridTerm (hW : Measurable W) (hβ : ∀ X, |W X| ≤ β) (hh : 0 < h)
    {F : ℕ → (ι → Space3) → (ι → Space3) → ℝ} (h0 : F 0 = freeKernel3 h)
    (hF : ∀ m, F (m + 1) = comp (freeKernel3 h) (lmul (fun X => 1 - W X) (F m))) (m N : ℕ)
    (hN : m < N) (X Y : ι → Space3) : F m X Y = ∑ k ∈ Finset.range N, gridTerm W h k m X Y := by
  induction m generalizing N X Y with
  | zero =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', h0]
    simp [gridTerm]
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hpos : 0 < ((m : ℝ) + 1) * h := by positivity
    have hi : ∀ k, Integrable fun Q => freeKernel3 h X Q * gridTerm W h k m Q Y := fun k =>
      (Dominated.free hh).integrable (dominated_gridTerm hW hβ hh m k) hh hpos X Y
    have hi' : ∀ k, Integrable fun Q => freeKernel3 h X Q * lmul W (gridTerm W h k m) Q Y :=
      fun k => (Dominated.free hh).integrable ((dominated_gridTerm hW hβ hh m k).lmul hW hβ)
        hh hpos X Y
    calc F (m + 1) X Y
        = ∫ Q, (∑ k ∈ Finset.range (N + 1), freeKernel3 h X Q * gridTerm W h k m Q Y -
            ∑ k ∈ Finset.range N, freeKernel3 h X Q * lmul W (gridTerm W h k m) Q Y) := by
          rw [hF]
          unfold comp
          congr 1 with Q
          unfold lmul
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← ih (N + 1) (by omega),
            ← ih N (by omega)]
          ring
      _ = ∑ k ∈ Finset.range (N + 1), comp (freeKernel3 h) (gridTerm W h k m) X Y -
            ∑ k ∈ Finset.range N, comp (freeKernel3 h) (lmul W (gridTerm W h k m)) X Y := by
          rw [integral_sub (integrable_finsetSum _ fun k _ => hi k)
            (integrable_finsetSum _ fun k _ => hi' k), integral_finsetSum _ fun k _ => hi k,
            integral_finsetSum _ fun k _ => hi' k]
          rfl
      _ = _ := by
          rw [Finset.sum_range_succ', Finset.sum_range_succ']
          simp only [gridTerm, Finset.sum_sub_distrib]
          ring

end BoseSuperfluid.Model3D.Trotter
