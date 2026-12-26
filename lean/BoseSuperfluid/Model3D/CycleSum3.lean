-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over permutations, sorted by the cycle through one point

Adapted directly from `BoseGas2D.Gas.CycleSum` (dimension-agnostic permutation combinatorics).
-/

@[expose] public section

open Equiv

namespace BoseSuperfluid.Model3D

/-- Insert a new point `none` into the cycle of `a`, just before `a`. -/
def insertBefore {ι : Type} [DecidableEq ι] (a : ι) (π : Perm ι) : Perm (Option ι) :=
  swap none (some a) * optionCongr π

theorem insertBefore_none {ι : Type} [DecidableEq ι] (a : ι) (π : Perm ι) :
    insertBefore a π none = some a := by
  simp [insertBefore]

theorem insertBefore_some_of_eq {ι : Type} [DecidableEq ι] {a x : ι} {π : Perm ι}
    (hx : π x = a) : insertBefore a π (some x) = none := by
  simp [insertBefore, hx]

theorem insertBefore_some_of_ne {ι : Type} [DecidableEq ι] {a x : ι} {π : Perm ι}
    (hx : π x ≠ a) : insertBefore a π (some x) = some (π x) := by
  simp only [insertBefore, Perm.mul_apply, optionCongr_apply, Option.map_some]
  exact swap_apply_of_ne_of_ne (by simp) (by simpa using hx)

/-- Insertion commutes with relabelling. -/
theorem insertBefore_permCongr {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
    (a : ι) (π : Perm ι) :
    insertBefore (e a) (e.permCongr π) = (optionCongr e).permCongr (insertBefore a π) := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (optionCongr e).surjective y
  rw [permCongr_apply, symm_apply_apply]
  cases x with
  | none => simp [insertBefore_none]
  | some x =>
    by_cases hx : π x = a
    · rw [insertBefore_some_of_eq hx, optionCongr_apply, Option.map_some,
        insertBefore_some_of_eq (by simp [permCongr_apply, hx])]
      simp
    · rw [insertBefore_some_of_ne hx, optionCongr_apply, Option.map_some,
        insertBefore_some_of_ne (by simpa [permCongr_apply] using hx)]
      simp [permCongr_apply]

/-- A sum over the permutations of `Option ι`, split by the image of the new point. -/
theorem sum_perm_option {β : Type*} [AddCommMonoid β] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Perm (Option ι) → β) :
    ∑ π : Perm (Option ι), f π =
      ∑ σ : Perm ι, f (optionCongr σ) + ∑ a : ι, ∑ σ : Perm ι, f (insertBefore a σ) := by
  rw [← Equiv.sum_comp Perm.decomposeOption.symm f, Fintype.sum_prod_type, Fintype.sum_option]
  have hrefl (σ : Perm (Option ι)) : Equiv.refl (Option ι) * σ = σ := rfl
  simp [insertBefore, Perm.decomposeOption, hrefl]

/-- Put a new point in front of the points `0, ..., m - 1`. -/
def shiftEquiv (m : ℕ) (κ : Type) : Option (Fin m ⊕ κ) ≃ Fin (m + 1) ⊕ κ where
  toFun
    | none => Sum.inl 0
    | some (Sum.inl i) => Sum.inl i.succ
    | some (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl i => Fin.cases none (fun i => some (Sum.inl i)) i
    | Sum.inr j => some (Sum.inr j)
  left_inv x := by rcases x with _ | i | j <;> simp
  right_inv x := by
    rcases x with i | j
    · refine Fin.cases ?_ (fun i => ?_) i <;> simp
    · simp

/-- A new point alone, as a block of length one. -/
def oneEquiv (κ : Type) : Option κ ≃ Fin 1 ⊕ κ where
  toFun
    | none => Sum.inl 0
    | some j => Sum.inr j
  invFun
    | Sum.inl _ => none
    | Sum.inr j => some j
  left_inv x := by rcases x with _ | j <;> simp
  right_inv x := by
    rcases x with i | j
    · simp [Subsingleton.elim i 0]
    · simp

private theorem finRotate_castSucc {m : ℕ} (i : Fin m) : finRotate (m + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

/-- A fixed marked point is a cycle of length one. -/
theorem oneEquiv_permCongr {κ : Type} (σ : Perm κ) :
    (oneEquiv κ).permCongr (optionCongr σ) = Equiv.sumCongr (finRotate (0 + 1)) σ := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (oneEquiv κ).surjective y
  rw [permCongr_apply, symm_apply_apply]
  rcases x with _ | j <;> simp [oneEquiv]

/-- Insertion before the marked point makes the rotation of the first block longer by one. -/
theorem shiftEquiv_permCongr {κ : Type} [DecidableEq κ] (k : ℕ) (σ : Perm κ) :
    (shiftEquiv (k + 1) κ).permCongr
        (insertBefore (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ)) =
      Equiv.sumCongr (finRotate (k + 1 + 1)) σ := by
  refine Equiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (shiftEquiv (k + 1) κ).surjective y
  rw [permCongr_apply, symm_apply_apply]
  rcases x with _ | i | j
  · rw [insertBefore_none]
    simp [shiftEquiv]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [insertBefore_some_of_eq (by simp)]
      simp [shiftEquiv]
    · rw [insertBefore_some_of_ne (by simp [Fin.succ_ne_zero])]
      simp only [shiftEquiv, coe_fn_mk, sumCongr_apply, Sum.map_inl, finRotate_castSucc,
        Fin.succ_castSucc]
  · rw [insertBefore_some_of_ne (by simp)]
    simp [shiftEquiv]

/-- By naturality the sum over all permutations does not depend on the marked point. -/
theorem sum_perm_marked_eq {β : Type*} [AddCommMonoid β]
    (F : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ι → Perm ι → β)
    (hF : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (a : ι) (b : κ) (hab : e a = b) :
    ∑ π : Perm κ, F κ b π = ∑ π : Perm ι, F ι a π := by
  subst hab
  rw [← Equiv.sum_comp e.permCongr]
  exact Finset.sum_congr rfl fun π _ => hF ι κ e a π

/-- One step of the recursion: the marked point is fixed, or it is removed from its cycle. -/
theorem sum_perm_split {β : Type*} [AddCommMonoid β]
    (F : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ι → Perm ι → β)
    (hF : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π) (m : ℕ) :
    ∑ π : Perm (Fin (m + 1)), F (Fin (m + 1)) 0 π =
      ∑ σ : Perm (Fin m), F (Fin (0 + 1) ⊕ Fin m) (Sum.inl 0)
        (Equiv.sumCongr (finRotate (0 + 1)) σ) +
      ∑ a : Fin m, ∑ σ : Perm (Fin m), F (Option (Fin m)) none (insertBefore a σ) := by
  rw [sum_perm_marked_eq F hF (finSuccEquiv m).symm none 0 (by simp), sum_perm_option]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← oneEquiv_permCongr, ← hF _ _ (oneEquiv (Fin m)) none (optionCongr σ)]
  rfl

/-- Sorting a relabelling-invariant sum over permutations of `Fin (n + 1)` by the length `k + 1`
of the cycle through `0`. -/
theorem sum_perm_by_cycle {β : Type*} [AddCommMonoid β]
    (F : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ι → Perm ι → β)
    (hF : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
      (a : ι) (π : Perm ι), F κ (e a) (e.permCongr π) = F ι a π) (n : ℕ) :
    ∑ π : Perm (Fin (n + 1)), F (Fin (n + 1)) 0 π =
      ∑ k ∈ Finset.range (n + 1), n.descFactorial k • ∑ σ : Perm (Fin (n - k)),
        F (Fin (k + 1) ⊕ Fin (n - k)) (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) := by
  induction n generalizing F with
  | zero =>
    rw [sum_perm_split F hF 0]
    simp
  | succ n ih =>
    rw [sum_perm_split F hF (n + 1), Finset.sum_range_succ']
    let F' : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ι → Perm ι → β :=
      fun ι _ _ a π => F (Option ι) none (insertBefore a π)
    have hF' : ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
        (e : ι ≃ κ) (a : ι) (π : Perm ι), F' κ (e a) (e.permCongr π) = F' ι a π := by
      intro ι κ _ _ _ _ e a π
      simp only [F']
      rw [insertBefore_permCongr]
      exact hF _ _ (optionCongr e) none (insertBefore a π)
    have hconst (a : Fin (n + 1)) :
        ∑ σ : Perm (Fin (n + 1)), F (Option (Fin (n + 1))) none (insertBefore a σ) =
          ∑ σ : Perm (Fin (n + 1)), F' (Fin (n + 1)) 0 σ :=
      sum_perm_marked_eq F' hF' (swap 0 a) 0 a (swap_apply_left 0 a)
    rw [Finset.sum_congr rfl fun a _ => hconst a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, add_comm]
    congr 1
    · rw [ih F' hF', Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.succ_descFactorial_succ, mul_smul, Nat.add_sub_add_right]
      congr 2
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← shiftEquiv_permCongr]
      exact (hF _ _ (shiftEquiv (k + 1) (Fin (n - k))) none _).symm
    · simp

end BoseSuperfluid.Model3D
