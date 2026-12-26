-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Routes.ShellDetours
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.1, Step 3: Lattice-animal counting, excess expansion, and full Proposition 3.1

Proves the lattice-animal counting bound for range-`a` connected subsets of `ℒ_n`, bounds the
rejection probability by `δ_rej`, performs the excess animal expansion over disjoint range-`r`
components using `HasExpBadBound`, and assembles **Proposition 3.1** (`prop_3_1`) unconditionally
from Lean's three standard axioms.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace BoseSuperfluid.Routes

/-- Step alphabet `[-a, a]³ ⊆ ℤ³` of cardinality `(2 a + 1)³`. -/
def rangeStepBox (a : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(a : ℤ)) (a : ℤ)

theorem card_rangeStepBox (a : ℕ) : (rangeStepBox a).card = (2 * a + 1) ^ 3 := by
  simp only [rangeStepBox, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
  have h : ((a : ℤ) + 1 - -(a : ℤ)).toNat = 2 * a + 1 := by omega
  rw [h]; ring

theorem neg_mem_rangeStepBox {a : ℕ} {s : Fin 3 → ℤ} (hs : s ∈ rangeStepBox a) :
    -s ∈ rangeStepBox a := by
  simp only [rangeStepBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hs ⊢
  intro i; have := hs i; omega

theorem exists_step_of_torusDist_le {n : ℕ} [NeZero n] {a : ℕ} {x y : Lorus n}
    (h : torusDist x y ≤ a) :
    ∃ s ∈ rangeStepBox a, y = fun i => x i + (s i : ZMod n) := by
  have hex : ∀ i : Fin 3, ∃ s : ℤ, s.natAbs = zmodDist (y i) (x i) ∧ y i - x i = (s : ZMod n) :=
    fun i => zmodDist_exists_int (y i) (x i)
  choose s hs_abs hs_mod using hex
  refine ⟨s, ?_, ?_⟩
  · simp only [rangeStepBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hdi : zmodDist (y i) (x i) ≤ a := by
      rw [zmodDist_comm]; exact (zmodDist_le_torusDist x y i).trans h
    have := hs_abs i
    omega
  · funext i; rw [← hs_mod i]; ring

/-- Vertices visited by a tour starting at `v` taking steps `w : List (Fin 3 → ℤ)`. -/
def tourVisited {n : ℕ} (v : Lorus n) : List (Fin 3 → ℤ) → Finset (Lorus n)
  | [] => {v}
  | s :: ws => insert v (tourVisited (fun i => v i + (s i : ZMod n)) ws)

/-- Endpoint of a tour starting at `v` taking steps `w : List (Fin 3 → ℤ)`. -/
def tourEnd {n : ℕ} (v : Lorus n) : List (Fin 3 → ℤ) → Lorus n
  | [] => v
  | s :: ws => tourEnd (fun i => v i + (s i : ZMod n)) ws

theorem tourEnd_append {n : ℕ} (v : Lorus n) (w1 w2 : List (Fin 3 → ℤ)) :
    tourEnd v (w1 ++ w2) = tourEnd (tourEnd v w1) w2 := by
  induction w1 generalizing v with
  | nil => rfl
  | cons s ws ih => simp [tourEnd, ih]

theorem tourVisited_append {n : ℕ} (v : Lorus n) (w1 w2 : List (Fin 3 → ℤ)) :
    tourVisited v (w1 ++ w2) = tourVisited v w1 ∪ tourVisited (tourEnd v w1) w2 := by
  induction w1 generalizing v with
  | nil =>
    simp only [List.nil_append, tourVisited, tourEnd, Finset.singleton_union]
    have hv : v ∈ tourVisited v w2 := by cases w2 <;> simp [tourVisited]
    exact (Finset.insert_eq_of_mem hv).symm
  | cons s ws ih =>
    simp only [List.cons_append, tourVisited, tourEnd, ih, Finset.insert_union]

theorem mem_tourVisited_self {n : ℕ} (v : Lorus n) (w : List (Fin 3 → ℤ)) :
    v ∈ tourVisited v w := by
  cases w <;> simp [tourVisited]

theorem tourVisited_split {n : ℕ} (v : Lorus n) (w : List (Fin 3 → ℤ)) {p : Lorus n}
    (hp : p ∈ tourVisited v w) :
    ∃ w1 w2 : List (Fin 3 → ℤ), w = w1 ++ w2 ∧ tourEnd v w1 = p := by
  induction w generalizing v with
  | nil =>
    simp only [tourVisited, Finset.mem_singleton] at hp
    exact ⟨[], [], rfl, hp.symm⟩
  | cons s ws ih =>
    simp only [tourVisited, Finset.mem_insert] at hp
    rcases hp with rfl | hp'
    · exact ⟨[], s :: ws, rfl, rfl⟩
    · obtain ⟨w1, w2, rfl, hend⟩ := ih (fun i => v i + (s i : ZMod n)) hp'
      exact ⟨s :: w1, w2, rfl, hend⟩

/-- Reachability inside `F` in at most `k` range-`a` steps. -/
def ReachInK {n : ℕ} [NeZero n] (F : Finset (Lorus n)) (a : ℕ) : ℕ → Lorus n → Lorus n → Prop
  | 0, x, y => x ∈ F ∧ x = y
  | k + 1, x, y => ReachInK F a k x y ∨ ∃ z ∈ F, ReachInK F a k x z ∧ y ∈ F ∧ torusRangeAdj a z y

theorem reachInK_mono {n : ℕ} [NeZero n] {F : Finset (Lorus n)} {a : ℕ} {k1 k2 : ℕ}
    (h12 : k1 ≤ k2) {x y : Lorus n} (h : ReachInK F a k1 x y) : ReachInK F a k2 x y := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact Or.inl ih

theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

theorem exists_reachInK_of_reflTransGen {n : ℕ} [NeZero n] {F : Finset (Lorus n)} {a : ℕ}
    {x y : Lorus n} (hx : x ∈ F)
    (h : Relation.ReflTransGen (fun u v => u ∈ F ∧ v ∈ F ∧ torusRangeAdj a u v) x y) :
    ∃ k, ReachInK F a k x y := by
  induction h with
  | refl => exact ⟨0, hx, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨_, hstep.1, hk, hstep.2.1, hstep.2.2⟩⟩

theorem reflTransGen_of_reachInK {n : ℕ} [NeZero n] {F : Finset (Lorus n)} {a : ℕ}
    {k : ℕ} {x y : Lorus n} (h : ReachInK F a k x y) :
    Relation.ReflTransGen (fun u v => u ∈ F ∧ v ∈ F ∧ torusRangeAdj a u v) x y := by
  induction k generalizing y with
  | zero => exact h.2 ▸ .refl
  | succ k ih =>
    rcases h with h | ⟨z, hz, hxz, hy, hzy⟩
    · exact ih h
    · exact (ih hxz).tail ⟨hz, hy, hzy⟩

/-- Deleting a vertex `u ≠ v` of maximum graph distance from `v` preserves range-`a` connectivity. -/
theorem exists_leaf_erase {n : ℕ} [NeZero n] {a : ℕ} {F : Finset (Lorus n)} {v : Lorus n}
    (hv : v ∈ F) (hF : IsTorusRangeConnected a F) (hcard : 2 ≤ F.card) :
    ∃ u ∈ F, u ≠ v ∧ IsTorusRangeConnected a (F.erase u) ∧
      ∃ p ∈ F.erase u, torusRangeAdj a p u := by
  have hex : ∀ x ∈ F, ∃ k, ReachInK F a k v x :=
    fun x hx => exists_reachInK_of_reflTransGen hv (hF.2 v hv x hx)
  let distF : Lorus n → ℕ := fun x => if hx : x ∈ F then Nat.find (hex x hx) else 0
  obtain ⟨u, huF, hu_max⟩ := Finset.exists_max_image F distF ⟨v, hv⟩
  have hdu_pos : 1 ≤ distF u := by
    obtain ⟨y, hyF, hyv⟩ : ∃ y ∈ F, y ≠ v := by
      have hne : (F.erase v).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega)
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, Finset.mem_of_mem_erase hy, (Finset.mem_erase.1 hy).1⟩
    have hdy : 1 ≤ distF y := by
      dsimp only [distF]; rw [dif_pos hyF]
      have hspec := Nat.find_spec (hex y hyF)
      by_contra h0
      have hk0 : Nat.find (hex y hyF) = 0 := by omega
      rw [hk0] at hspec
      exact hyv hspec.2.symm
    exact hdy.trans (hu_max y hyF)
  have huv : u ≠ v := by
    intro heq
    have hd0 : distF v = 0 := by
      dsimp only [distF]; rw [dif_pos hv]
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex v hv) ⟨hv, rfl⟩)
    rw [heq] at hdu_pos
    omega
  -- Find predecessor p ∈ F.erase u of u via ReachInK at distF u
  have hspec_u : ReachInK F a (Nat.find (hex u huF)) v u := Nat.find_spec (hex u huF)
  have hdu_eq : distF u = Nat.find (hex u huF) := dif_pos huF
  have hdu_ge1 : 1 ≤ Nat.find (hex u huF) := by omega
  set d := Nat.find (hex u huF) - 1
  have hd_succ : Nat.find (hex u huF) = d + 1 := by omega
  rw [hd_succ] at hspec_u
  have hnot_d : ¬ ReachInK F a d v u := Nat.find_min (hex u huF) (by omega)
  rcases hspec_u with h_prev | ⟨p, hpF, hvp, _, hpu⟩
  · exact absurd h_prev hnot_d
  have hpu_ne : p ≠ u := hpu.1
  -- Any ReachInK F a k v x with k ≤ distF u and x ≠ u avoids u!
  have havoid : ∀ k : ℕ, k ≤ distF u → ∀ x ∈ F.erase u, ReachInK F a k v x →
      ReachInK (F.erase u) a k v x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx hr
      exact ⟨Finset.mem_erase.2 ⟨huv.symm, hv⟩, hr.2⟩
    | succ k ih =>
      intro hk x hx hr
      rcases hr with hr_prev | ⟨z, hzF, hvz, _, hzx⟩
      · exact Or.inl (ih (by omega) x hx hr_prev)
      · have hzu : z ≠ u := by
          intro hzeq
          have hvz' : ReachInK F a k v u := hzeq ▸ hvz
          have : distF u ≤ k := by
            rw [hdu_eq]; exact Nat.find_min' (hex u huF) hvz'
          omega
        have hz_er : z ∈ F.erase u := Finset.mem_erase.2 ⟨hzu, hzF⟩
        exact Or.inr ⟨z, hz_er, ih (by omega) z hz_er hvz, hx, hzx⟩
  have hv_er : v ∈ F.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have hconn_er : IsTorusRangeConnected a (F.erase u) := by
    refine ⟨⟨v, hv_er⟩, fun x hx y hy => ?_⟩
    have hxF : x ∈ F := Finset.mem_of_mem_erase hx
    have hyF : y ∈ F := Finset.mem_of_mem_erase hy
    have hrx : ReachInK (F.erase u) a (distF x) v x :=
      havoid (distF x) (hu_max x hxF) x hx (by dsimp only [distF]; rw [dif_pos hxF]; exact Nat.find_spec (hex x hxF))
    have hry : ReachInK (F.erase u) a (distF y) v y :=
      havoid (distF y) (hu_max y hyF) y hy (by dsimp only [distF]; rw [dif_pos hyF]; exact Nat.find_spec (hex y hyF))
    have hvx := reflTransGen_of_reachInK hrx
    have hvy := reflTransGen_of_reachInK hry
    exact (torusRangeComp_symm_reach hvx).trans hvy
  exact ⟨u, huF, huv, hconn_er, p, Finset.mem_erase.2 ⟨hpu_ne, hpF⟩, hpu⟩

/-- Lattice-animal counting on `ℒ_n`: the number of range-`a` connected subsets `F ⊆ ℒ_n` of size
`m` containing a fixed root vertex `v` is at most `A_a ^ m`, where `A_a` depends only on `a`. -/
theorem card_rangeConnected_rooted_le (a : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) [NeZero n] (v : Lorus n) (m : ℕ),
      ((Finset.univ.powersetCard m).filter fun F : Finset (Lorus n) =>
        v ∈ F ∧ IsTorusRangeConnected a F).card ≤ A ^ m := by
  refine ⟨((2 * a + 1 : ℝ) ^ 6), by
    have h1 : (1 : ℝ) ≤ 2 * (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    exact one_le_pow₀ h1, ?_⟩
  intro n _ v m
  by_cases hm0 : m = 0
  · subst hm0
    have hemp : ((Finset.univ.powersetCard 0).filter fun F : Finset (Lorus n) =>
        v ∈ F ∧ IsTorusRangeConnected a F) = ∅ := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
      intro hF0 hvF _
      rcases Finset.card_eq_zero.1 hF0.2 with rfl
      exact Finset.notMem_empty v hvF
    rw [hemp, Finset.card_empty, Nat.cast_zero, pow_zero]; norm_num
  have hm1 : 1 ≤ m := by omega
  -- Every range-a connected F of size m ≥ 1 containing v has a closed tour of length 2*(m - 1) in rangeStepBox a
  have htour : ∀ (k : ℕ), 1 ≤ k → ∀ F : Finset (Lorus n),
      F.card = k → v ∈ F → IsTorusRangeConnected a F →
      ∃ w : List (Fin 3 → ℤ), w.length = 2 * (k - 1) ∧
        (∀ s ∈ w, s ∈ rangeStepBox a) ∧ tourEnd v w = v ∧ tourVisited v w = F := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro F hcard hv _
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard
      rw [Finset.mem_singleton] at hv; subst hv
      exact ⟨[], rfl, fun _ h => by simp at h, rfl, rfl⟩
    | succ k hk ih =>
      intro F hcard hv hF
      obtain ⟨u, huF, huv, hconn_er, p, hp_er, hpu⟩ := exists_leaf_erase hv hF (by omega)
      have hcard_er : (F.erase u).card = k := by rw [Finset.card_erase_of_mem huF, hcard]; omega
      obtain ⟨w', hw'_len, hw'_mem, hw'_end, hw'_vis⟩ :=
        ih (F.erase u) hcard_er (Finset.mem_erase.2 ⟨huv.symm, hv⟩) hconn_er
      have hp_vis : p ∈ tourVisited v w' := hw'_vis.symm ▸ hp_er
      obtain ⟨w1, w2, hw'_eq, hend1⟩ := tourVisited_split v w' hp_vis
      obtain ⟨s, hs_box, hs_eq⟩ := exists_step_of_torusDist_le hpu.2
      refine ⟨w1 ++ [s, -s] ++ w2, ?_, ?_, ?_, ?_⟩
      · have hlen_sum : w'.length = w1.length + w2.length := by rw [hw'_eq, List.length_append]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with (h1 | rfl | rfl) | h2
        · exact hw'_mem x (hw'_eq ▸ List.mem_append_left w2 h1)
        · exact hs_box
        · exact neg_mem_rangeStepBox hs_box
        · exact hw'_mem x (hw'_eq ▸ List.mem_append_right w1 h2)
      · have hback : tourEnd p [s, -s] = p := by
          simp only [tourEnd, Pi.neg_apply, Int.cast_neg]
          funext i; ring
        rw [tourEnd_append, tourEnd_append, hend1, hback, ← hend1, ← tourEnd_append, ← hw'_eq, hw'_end]
      · have hback : tourEnd p [s, -s] = p := by
          simp only [tourEnd, Pi.neg_apply, Int.cast_neg]
          funext i; ring
        have Hvis_loop : tourVisited p [s, -s] = {p, u} := by
          simp only [tourVisited, Pi.neg_apply, Int.cast_neg]
          have h1 : (fun i => p i + (s i : ZMod n)) = u := hs_eq.symm
          have h2 : (fun i => p i + (s i : ZMod n) + -(s i : ZMod n)) = p := by
            funext i; ring
          rw [h1, h2]
          ext z; simp [or_comm, or_left_comm]
        rw [tourVisited_append, tourVisited_append, tourEnd_append, hend1, hback, Hvis_loop]
        have hw'_vis2 : tourVisited v w1 ∪ tourVisited p w2 = F.erase u := by
          rw [← hend1, ← tourVisited_append, ← hw'_eq, hw'_vis]
        have hp_in : p ∈ tourVisited v w1 ∪ tourVisited p w2 := hw'_vis2.symm ▸ hp_er
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((h1 | rfl | rfl) | h2)
          · exact Finset.mem_of_mem_erase (hw'_vis2 ▸ Finset.mem_union_left _ h1)
          · exact Finset.mem_of_mem_erase hp_er
          · exact huF
          · exact Finset.mem_of_mem_erase (hw'_vis2 ▸ Finset.mem_union_right _ h2)
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl (Or.inr (Or.inr hzu))
          · have hz_er : z ∈ F.erase u := Finset.mem_erase.2 ⟨hzu, hz⟩
            rw [← hw'_vis2, Finset.mem_union] at hz_er
            rcases hz_er with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inr h2
  -- Surject from (Fin (2 * (m - 1)) → {s // s ∈ rangeStepBox a}) onto the rooted connected sets
  let Dom : Finset (Fin (2 * (m - 1)) → {s // s ∈ rangeStepBox a}) := Finset.univ
  let eval : (Fin (2 * (m - 1)) → {s // s ∈ rangeStepBox a}) → Finset (Lorus n) :=
    fun f => tourVisited v ((List.finRange (2 * (m - 1))).map fun i => (f i).1)
  have hsub : ((Finset.univ.powersetCard m).filter fun F : Finset (Lorus n) =>
      v ∈ F ∧ IsTorusRangeConnected a F) ⊆ Dom.image eval := by
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hF
    obtain ⟨w, hw_len, hw_mem, _, hw_vis⟩ := htour m hm1 F hF.1 hF.2.1 hF.2.2
    let f : Fin (2 * (m - 1)) → {s // s ∈ rangeStepBox a} :=
      fun i => ⟨w[i.val]'(by omega), hw_mem _ (List.getElem_mem _)⟩
    refine Finset.mem_image.2 ⟨f, Finset.mem_univ f, ?_⟩
    dsimp only [eval]
    have hlist_eq : ((List.finRange (2 * (m - 1))).map fun i => (f i).1) = w := by
      refine List.ext_getElem (by simp [hw_len]) fun i hi1 hi2 => ?_
      simp [f]
    rw [hlist_eq, hw_vis]
  have hcard_nat : ((Finset.univ.powersetCard m).filter fun F : Finset (Lorus n) =>
      v ∈ F ∧ IsTorusRangeConnected a F).card ≤ ((2 * a + 1) ^ 6) ^ m := by
    calc ((Finset.univ.powersetCard m).filter fun F : Finset (Lorus n) =>
            v ∈ F ∧ IsTorusRangeConnected a F).card
        ≤ (Dom.image eval).card := Finset.card_le_card hsub
      _ ≤ Dom.card := Finset.card_image_le
      _ = ((2 * a + 1) ^ 3) ^ (2 * (m - 1)) := by
          simp only [Dom, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
            card_rangeStepBox]
      _ ≤ ((2 * a + 1) ^ 3) ^ (2 * m) := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = ((2 * a + 1) ^ 6) ^ m := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  exact_mod_cast hcard_nat

/-- Existence of a range-`a` connected subset of exact size `k` inside a range-`a` component of size `≥ k`. -/
theorem exists_torusRangeConnected_card_eq {n : ℕ} [NeZero n] {a : ℕ}
    {D : Finset (Lorus n)} {v : Lorus n} (hv : v ∈ D) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ (torusRangeComp a D v).card) :
    ∃ F : Finset (Lorus n), F ⊆ D ∧ v ∈ F ∧ IsTorusRangeConnected a F ∧ F.card = k := by
  set C := torusRangeComp a D v
  have hvC : v ∈ C := mem_torusRangeComp_self hv
  have hCsub : C ⊆ D := Finset.filter_subset _ D
  have hCconn : IsTorusRangeConnected a C := by
    refine ⟨⟨v, hvC⟩, fun x hx y hy => ?_⟩
    simp only [C, torusRangeComp, Finset.mem_filter] at hx hy
    have hreach : ∀ z, Relation.ReflTransGen (fun u w => u ∈ D ∧ w ∈ D ∧ torusRangeAdj a u w) v z →
        Relation.ReflTransGen (fun u w => u ∈ C ∧ w ∈ C ∧ torusRangeAdj a u w) v z := by
      intro z hz
      induction hz with
      | refl => exact .refl
      | @tail b c hvb hbc ih =>
        have hbC : b ∈ C := Finset.mem_filter.2 ⟨hbc.1, hvb⟩
        have hcC : c ∈ C := Finset.mem_filter.2 ⟨hbc.2.1, hvb.tail hbc⟩
        exact ih.tail ⟨hbC, hcC, hbc.2.2⟩
    exact (torusRangeComp_symm_reach (hreach x hx.2)).trans (hreach y hy.2)
  suffices h : ∀ m : ℕ, 1 ≤ m → m ≤ C.card →
      ∃ F : Finset (Lorus n), F ⊆ C ∧ v ∈ F ∧ IsTorusRangeConnected a F ∧ F.card = m by
    obtain ⟨F, hFC, hvF, hFconn, hFcard⟩ := h k hk1 hk
    exact ⟨F, hFC.trans hCsub, hvF, hFconn, hFcard⟩
  intro m hm1
  induction m, hm1 using Nat.le_induction with
  | base =>
    intro _
    refine ⟨{v}, Finset.singleton_subset_iff.2 hvC, Finset.mem_singleton_self v,
      ⟨⟨v, Finset.mem_singleton_self v⟩, fun x hx y hy => by
        simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy; exact .refl⟩,
      Finset.card_singleton v⟩
  | succ m hm ih =>
    intro hle
    obtain ⟨F0, hF0C, hv0, hF0conn, hF0card⟩ := ih (by omega)
    have hne : (C \ F0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_sdiff] at hw
    have hexit : ∀ {p q : Lorus n},
        Relation.ReflTransGen (fun u z => u ∈ C ∧ z ∈ C ∧ torusRangeAdj a u z) p q →
        p ∈ F0 → q ∉ F0 →
        ∃ u z, u ∈ F0 ∧ z ∈ C ∧ z ∉ F0 ∧ torusRangeAdj a u z := by
      intro p q hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro hp hq; exact absurd hp hq
      | @head x y hxy _ ihr =>
        intro hx hq
        by_cases hy : y ∈ F0
        · exact ihr hy hq
        · exact ⟨x, y, hx, hxy.2.1, hy, hxy.2.2⟩
    obtain ⟨u, z, hu0, hzC, hznot, huz⟩ := hexit (hCconn.2 v hvC w hw.1) hv0 hw.2
    refine ⟨insert z F0, Finset.insert_subset_iff.2 ⟨hzC, hF0C⟩, Finset.mem_insert_of_mem hv0, ?_, ?_⟩
    · refine ⟨⟨v, Finset.mem_insert_of_mem hv0⟩, fun x hx y hy => ?_⟩
      have hmono : ∀ p q, Relation.ReflTransGen (fun r s => r ∈ F0 ∧ s ∈ F0 ∧ torusRangeAdj a r s) p q →
          Relation.ReflTransGen (fun r s => r ∈ insert z F0 ∧ s ∈ insert z F0 ∧ torusRangeAdj a r s) p q := by
        intro p q hr
        induction hr using Relation.ReflTransGen.trans_induction_on with
        | refl => exact .refl
        | single h => exact .single ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩
        | trans _ _ i1 i2 => exact i1.trans i2
      have huz' : Relation.ReflTransGen (fun r s => r ∈ insert z F0 ∧ s ∈ insert z F0 ∧ torusRangeAdj a r s) u z :=
        .single ⟨Finset.mem_insert_of_mem hu0, Finset.mem_insert_self z F0, huz⟩
      have hzu' : Relation.ReflTransGen (fun r s => r ∈ insert z F0 ∧ s ∈ insert z F0 ∧ torusRangeAdj a r s) z u :=
        .single ⟨Finset.mem_insert_self z F0, Finset.mem_insert_of_mem hu0, torusRangeAdj_symm huz⟩
      rcases Finset.mem_insert.1 hx with hxz | hx
      · rcases Finset.mem_insert.1 hy with hyz | hy
        · rw [hxz, hyz]
        · rw [hxz]; exact hzu'.trans (hmono u y (hF0conn.2 u hu0 y hy))
      · rcases Finset.mem_insert.1 hy with hyz | hy
        · rw [hyz]; exact (hmono x u (hF0conn.2 x hx u hu0)).trans huz'
        · exact hmono x y (hF0conn.2 x hx y hy)
    · rw [Finset.card_insert_of_notMem hznot, hF0card]

/-- Rejection probability bound (Proposition 3.1(i)): for small enough `p₀` and large enough `n₀`,
the probability that `¬ Accepts R (D ω) a` is at most `δ_rej`. -/
theorem prob_reject_le (R : ℕ) (hR : 1 ≤ R) (δ_rej : ℝ) (hδ0 : 0 < δ_rej) (hδ1 : δ_rej < 1) :
    ∃ (p₀ : ℝ) (n₀ : ℕ), 0 < p₀ ∧ 40 * (R + 2) ≤ n₀ ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (D : Ω → Finset (Lorus n)), Measurable D →
          ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
            (μ.prod (skelMeasure n)).real {x | ¬ Accepts R (D x.1) x.2} ≤ δ_rej := by
  obtain ⟨Ar, hAr1, hcard_r⟩ := card_rangeConnected_rooted_le (R + 2)
  obtain ⟨A1, hA11, hcard_1⟩ := card_rangeConnected_rooted_le 1
  -- Choose p₀ > 0 small enough for both E_a and E_b
  set p₀ : ℝ := min (1 / (2 * Ar)) (min (1 / (54 * A1)) (δ_rej / (108 * A1)))
  have hp₀_pos : 0 < p₀ := by
    dsimp only [p₀]
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Choose n₀ ≥ 40 * (R + 2) large enough that n^3 * (1/2)^(n / (20*(R+2))) ≤ δ_rej / 2
  have htend : Tendsto (fun s : ℕ => ((20 * (R + 2) * (s + 1) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ s)
      atTop (nhds 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 3 (show (1 : ℝ) < 2 by norm_num)
    have hshift : Tendsto (fun s : ℕ => ((s + 1 : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ s) atTop (nhds 0) := by
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      have h3 := h2.const_mul (2 : ℝ)
      simp only [mul_zero] at h3
      refine h3.congr fun s => ?_
      simp only [Function.comp_apply, pow_succ]
      ring
    have h4 := hshift.const_mul ((20 * (R + 2) : ℝ) ^ 3)
    simp only [mul_zero] at h4
    refine h4.congr fun s => ?_
    push_cast; ring
  have hev := (Metric.tendsto_atTop.1 htend) (δ_rej / 2) (by linarith)
  obtain ⟨s0, hs0⟩ := hev
  set n₀ : ℕ := max (40 * (R + 2)) (20 * (R + 2) * (s0 + 1))
  refine ⟨p₀, n₀, hp₀_pos, le_max_left _ _, ?_⟩
  intro n _ hn Ω _ μ _ D hD p hp0 hpp₀ hbad
  haveI : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
  have hn40 : 40 * (R + 2) ≤ n := (le_max_left _ _).trans hn
  set s := maxCompSize R n
  have hs_ge2 : 2 ≤ s := by
    dsimp only [s, maxCompSize]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hs_ge_s0 : s0 ≤ s := by
    have h1 : 20 * (R + 2) * (s0 + 1) ≤ n := (le_max_right _ _).trans hn
    dsimp only [s, maxCompSize]
    have h2 : s0 + 1 ≤ n / (20 * (R + 2)) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact h1)
    omega
  -- Split ¬ Accepts into E_a (large range-(R+2) component) and E_b (u0 ∈ fill C under small components)
  let E_a : Set Ω := {ω | ∃ v ∈ D ω, s ≤ (torusRangeComp (R + 2) (D ω) v).card}
  let E_b : Set (Ω × SkelAux n) :=
    {x | (∀ v ∈ D x.1, (torusRangeComp (R + 2) (D x.1) v).card < s) ∧
      ∃ C : Finset (Fin 3 → ℤ),
        OAI.HardSphere.Lattice.starConnected (C : Set (Fin 3 → ℤ)) ∧
        (C : Set (Fin 3 → ℤ)) ⊆ liftedBad n (D x.1) ∧
        (∀ c ∈ C, ∀ y ∈ liftedBad n (D x.1), OAI.HardSphere.Lattice.starStep c y → y ∈ C) ∧
        nominalVertex n x.2 0 ∈ OAI.HardSphere.Lattice.fill C}
  have hsub_rej : {x : Ω × SkelAux n | ¬ Accepts R (D x.1) x.2} ⊆ (E_a ×ˢ Set.univ) ∪ E_b := by
    intro x hx
    simp only [Set.mem_setOf_eq, Accepts, not_and_or, not_forall, not_lt, not_not] at hx
    rcases hx with ⟨v, hv, hge⟩ | ⟨C, hC1, hC2, hC3, hfill⟩
    · exact Or.inl ⟨⟨v, hv, hge⟩, Set.mem_univ _⟩
    · by_cases ha : ∀ v ∈ D x.1, (torusRangeComp (R + 2) (D x.1) v).card < s
      · exact Or.inr ⟨ha, C, hC1, hC2, hC3, hfill⟩
      · push Not at ha
        obtain ⟨v, hv, hge⟩ := ha
        exact Or.inl ⟨⟨v, hv, hge⟩, Set.mem_univ _⟩
  -- Measurability of E_a ×ˢ univ and E_b
  have hEb_meas : MeasurableSet E_b := by
    have hmeas_u0 : Measurable (fun x : Ω × SkelAux n => (D x.1, nominalVertex n x.2 0)) := by
      have hu0 : Measurable (fun a : SkelAux n => nominalVertex n a 0) := by
        have heq : (fun a : SkelAux n => nominalVertex n a 0) =
            (fun V : Fin 2 → ZMod n => fun c : Fin 3 =>
              match c with | 0 => (0 : ℤ) | 1 => ((V 0).val : ℤ) | 2 => ((V 1).val : ℤ)) ∘ Prod.fst := by
          funext a c; fin_cases c <;> simp [nominalVertex, foldIdx, skelZ]
        rw [heq]; exact Measurable.of_discrete.comp measurable_fst
      exact (hD.comp measurable_fst).prodMk (hu0.comp measurable_snd)
    let S : Set (Finset (Lorus n) × (Fin 3 → ℤ)) :=
      {q | (∀ v ∈ q.1, (torusRangeComp (R + 2) q.1 v).card < s) ∧
        ∃ C : Finset (Fin 3 → ℤ),
          OAI.HardSphere.Lattice.starConnected (C : Set (Fin 3 → ℤ)) ∧
          (C : Set (Fin 3 → ℤ)) ⊆ liftedBad n q.1 ∧
          (∀ c ∈ C, ∀ y ∈ liftedBad n q.1, OAI.HardSphere.Lattice.starStep c y → y ∈ C) ∧
          q.2 ∈ OAI.HardSphere.Lattice.fill C}
    exact hmeas_u0 (MeasurableSet.of_discrete (s := S))
  -- (A) Bound μ.real E_a ≤ δ_rej / 2
  have hEa_le : μ.real E_a ≤ δ_rej / 2 := by
    let Fam : Finset (Finset (Lorus n)) :=
      (Finset.univ : Finset (Lorus n)).biUnion fun v =>
        (Finset.univ.powersetCard s).filter fun F => v ∈ F ∧ IsTorusRangeConnected (R + 2) F
    have hEa_sub : E_a ⊆ ⋃ F ∈ Fam, {ω | F ⊆ D ω} := by
      intro ω ⟨v, hvD, hge⟩
      obtain ⟨F, hFD, hvF, hFconn, hFcard⟩ := exists_torusRangeConnected_card_eq hvD (by omega) hge
      refine Set.mem_biUnion ?_ hFD
      exact Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v,
        Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ F, hFcard⟩, hvF, hFconn⟩⟩
    have hunion : μ.real E_a ≤ ∑ F ∈ Fam, μ.real {ω | F ⊆ D ω} := by
      unfold Measure.real
      have hle := (measure_mono hEa_sub).trans
        (MeasureTheory.measure_biUnion_finset_le (μ := μ) Fam fun F => {ω | F ⊆ D ω})
      have hfin : ∑ F ∈ Fam, μ {ω | F ⊆ D ω} ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun F _ => measure_ne_top _ _
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).2 hle |>.trans_eq
        (ENNReal.toReal_sum fun F _ => measure_ne_top _ _)
    have hFam_card : (Fam.card : ℝ) ≤ (n : ℝ) ^ 3 * Ar ^ s := by
      have hnat : Fam.card ≤ ∑ v : Lorus n,
          ((Finset.univ.powersetCard s).filter fun F : Finset (Lorus n) =>
            v ∈ F ∧ IsTorusRangeConnected (R + 2) F).card := Finset.card_biUnion_le
      calc (Fam.card : ℝ)
          ≤ ∑ v : Lorus n, (((Finset.univ.powersetCard s).filter fun F : Finset (Lorus n) =>
              v ∈ F ∧ IsTorusRangeConnected (R + 2) F).card : ℝ) := by exact_mod_cast hnat
        _ ≤ ∑ _v : Lorus n, Ar ^ s := Finset.sum_le_sum fun v _ => hcard_r n v s
        _ = (n : ℝ) ^ 3 * Ar ^ s := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow]
    have hsum_le : ∑ F ∈ Fam, μ.real {ω | F ⊆ D ω} ≤ (Fam.card : ℝ) * p ^ s := by
      calc ∑ F ∈ Fam, μ.real {ω | F ⊆ D ω}
          ≤ ∑ F ∈ Fam, p ^ s := by
            refine Finset.sum_le_sum fun F hF => ?_
            have hFc : F.card = s := by
              simp only [Fam, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard] at hF
              obtain ⟨_, _, ⟨_, hc⟩, _⟩ := hF; exact hc
            simpa [hFc] using hbad F
        _ = (Fam.card : ℝ) * p ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
    have hArp : Ar * p ≤ 1 / 2 := by
      have hp1 : p ≤ 1 / (2 * Ar) := hpp₀.trans (min_le_left _ _)
      have hAr0 : 0 < Ar := by linarith
      calc Ar * p ≤ Ar * (1 / (2 * Ar)) := mul_le_mul_of_nonneg_left hp1 hAr0.le
        _ = 1 / 2 := by field_simp
    have hn_le_s : (n : ℝ) ≤ ((20 * (R + 2) * (s + 1) : ℕ) : ℝ) := by
      have hnat : n < 20 * (R + 2) * (s + 1) := by
        dsimp only [s, maxCompSize]
        exact Nat.lt_mul_div_succ n (by omega)
      exact_mod_cast hnat.le
    have htail : ((20 * (R + 2) * (s + 1) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ s ≤ δ_rej / 2 := by
      have hdist := hs0 s hs_ge_s0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    calc μ.real E_a
        ≤ (Fam.card : ℝ) * p ^ s := hunion.trans hsum_le
      _ ≤ ((n : ℝ) ^ 3 * Ar ^ s) * p ^ s := mul_le_mul_of_nonneg_right hFam_card (pow_nonneg hp0 s)
      _ = (n : ℝ) ^ 3 * (Ar * p) ^ s := by rw [mul_pow]; ring
      _ ≤ (n : ℝ) ^ 3 * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hArp s) (by positivity)
      _ = (n : ℝ) ^ 3 / (2 : ℝ) ^ s := by rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ ((20 * (R + 2) * (s + 1) : ℕ) : ℝ) ^ 3 / (2 : ℝ) ^ s :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_s 3) (by positivity)
      _ ≤ δ_rej / 2 := htail
  -- (B) Bound (μ.prod (skelMeasure n)).real E_b ≤ δ_rej / 2 by slicing over a : SkelAux n!
  have hEb_slice : ∀ a : SkelAux n, μ.real {ω | (ω, a) ∈ E_b} ≤ δ_rej / 2 := by
    intro a
    set u0 := nominalVertex n a 0
    set z0 := projTorus n u0
    let FamB : Finset (Finset (Lorus n)) :=
      (Finset.Icc 1 s).biUnion fun m =>
        ((Finset.univ : Finset (Lorus n)).filter fun v => torusDist z0 v ≤ m).biUnion fun v =>
          (Finset.univ.powersetCard m).filter fun F => v ∈ F ∧ IsTorusRangeConnected 1 F
    have hslice_sub : {ω | (ω, a) ∈ E_b} ⊆ ⋃ F ∈ FamB, {ω | F ⊆ D ω} := by
      intro ω ⟨haccA, C, hCconn, hCbad, hCmax, hu0_fill⟩
      have hCne : C.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp; subst hemp
        have h_ext : u0 ∈ OAI.HardSphere.Lattice.exterior ∅ :=
          OAI.HardSphere.Lattice.upper_ray_exterior ∅ u0 0 (fun _ h => by simp at h)
        exact hu0_fill h_ext
      obtain ⟨c0, hc0C⟩ := hCne
      obtain ⟨C', hc0C', hC'conn, hC'bad, hC'max, hC'card, hC'coord, _⟩ :=
        starComp_spec hR hn40 haccA (hCbad hc0C)
      have hC_eq : C = C' := by
        ext w
        constructor
        · intro hwC
          exact OAI.HardSphere.Lattice.withinReach_end hc0C'
            (OAI.HardSphere.Lattice.withinReach_invariant
              (fun x hx y hy hxy => hC'max x hx y hy hxy) hc0C'
              (OAI.HardSphere.Lattice.withinReach_mono hCbad (hCconn c0 hc0C w hwC)))
        · intro hwC'
          exact OAI.HardSphere.Lattice.withinReach_end hc0C
            (OAI.HardSphere.Lattice.withinReach_invariant
              (fun x hx y hy hxy => hCmax x hx y hy hxy) hc0C
              (OAI.HardSphere.Lattice.withinReach_mono hC'bad (hC'conn c0 hc0C' w hwC')))
      rw [hC_eq] at hCconn hCbad hu0_fill hc0C
      -- Bound |c0 i - u0 i| < C'.card using fill_subset_coordinateBox and starConnected_coord_bound!
      have hbox := OAI.HardSphere.Lattice.fill_subset_coordinateBox C' hu0_fill
      have hc0_u0 : ∀ i : Fin 3, |c0 i - u0 i| ≤ (C'.card : ℤ) := by
        intro i
        obtain ⟨⟨clo, hclo, hlo_le⟩, ⟨chi, hchi, hhi_ge⟩⟩ := hbox i
        have h1 := starConnected_coord_bound hC'conn hclo hc0C i
        have h2 := starConnected_coord_bound hC'conn hchi hc0C i
        rw [abs_lt] at h1 h2
        rw [abs_le]
        constructor <;> linarith
      -- projTorus n is injective on C' since C'.card < s and 2 * s < n
      have h2s_lt : 2 * s < n := by
        dsimp only [s, maxCompSize]
        have hdiv : n / (20 * (R + 2)) * (20 * (R + 2)) ≤ n := Nat.div_mul_le_self n (20 * (R + 2))
        have h60 : 60 * (n / (20 * (R + 2))) ≤ n := by nlinarith only [hdiv, hR]
        omega
      have hinj : Set.InjOn (projTorus n) (C' : Set _) := by
        intro x hx y hy heq
        funext i
        have h1 := starConnected_coord_bound hC'conn hc0C hx i
        have h2 := starConnected_coord_bound hC'conn hc0C hy i
        have hlt_n : -(n : ℤ) < x i - y i ∧ x i - y i < (n : ℤ) := by
          rw [abs_lt] at h1 h2; omega
        have hmod : ((x i - y i : ℤ) : ZMod n) = 0 := by
          have := congrFun heq i
          simp only [projTorus] at this; push_cast; rw [this, sub_self]
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod
        have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
        have hk0 : k = 0 := by
          have : -1 < k := by nlinarith only [hn0, hk, hlt_n.1]
          have : k < 1 := by nlinarith only [hn0, hk, hlt_n.2]
          omega
        rw [hk0, mul_zero] at hk; omega
      let F : Finset (Lorus n) := C'.image (projTorus n)
      have hFcard : F.card = C'.card := Finset.card_image_of_injOn hinj
      have hFD : F ⊆ D ω := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        exact hC'bad hx
      have hFconn : IsTorusRangeConnected 1 F := by
        have hreach_F : ∀ a b,
            OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (C' : Set _) a b →
            Relation.ReflTransGen (fun r t => r ∈ F ∧ t ∈ F ∧ torusRangeAdj 1 r t)
              (projTorus n a) (projTorus n b) := by
          intro a b hr
          induction hr using Relation.ReflTransGen.trans_induction_on with
          | refl => exact .refl
          | @single u w h =>
            refine .single ⟨Finset.mem_image_of_mem _ h.1, Finset.mem_image_of_mem _ h.2.1, ?_, ?_⟩
            · intro heq; exact h.2.2.1 (hinj h.1 h.2.1 heq)
            · exact torusDist_projTorus_le (k := 1) fun i => by simpa using h.2.2.2 i
          | trans _ _ i1 i2 => exact i1.trans i2
        refine ⟨⟨projTorus n c0, Finset.mem_image_of_mem _ hc0C⟩, fun x hx y hy => ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        exact hreach_F u w (hC'conn u hu w hw)
      have hFmem : F ∈ FamB := by
        simp only [FamB, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_powersetCard, Finset.subset_univ]
        refine ⟨C'.card, ⟨Finset.card_pos.2 ⟨c0, hc0C⟩, hC'card.le⟩, projTorus n c0, ?_, hFcard,
          Finset.mem_image_of_mem _ hc0C, hFconn⟩
        rw [torusDist_comm]
        exact torusDist_projTorus_le hc0_u0
      exact Set.mem_biUnion hFmem hFD
    have hunion : μ.real {ω | (ω, a) ∈ E_b} ≤ ∑ F ∈ FamB, μ.real {ω | F ⊆ D ω} := by
      unfold Measure.real
      have hle := (measure_mono hslice_sub).trans
        (MeasureTheory.measure_biUnion_finset_le (μ := μ) FamB fun F => {ω | F ⊆ D ω})
      have hfin : ∑ F ∈ FamB, μ {ω | F ⊆ D ω} ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun F _ => measure_ne_top _ _
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).2 hle |>.trans_eq
        (ENNReal.toReal_sum fun F _ => measure_ne_top _ _)
    -- Group FamB by m ∈ Icc 1 s
    have hsum_m : ∑ F ∈ FamB, μ.real {ω | F ⊆ D ω} ≤
        ∑ m ∈ Finset.Icc 1 s, ((2 * m + 1 : ℝ) ^ 3) * (A1 * p) ^ m := by
      have h1 : ∑ F ∈ FamB, μ.real {ω | F ⊆ D ω} ≤
          ∑ m ∈ Finset.Icc 1 s,
            ∑ v ∈ (Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m),
              ∑ F ∈ (Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
                  v ∈ F ∧ IsTorusRangeConnected 1 F), μ.real {ω | F ⊆ D ω} := by
        have hnn : ∀ F : Finset (Lorus n), 0 ≤ μ.real {ω | F ⊆ D ω} := fun _ => ENNReal.toReal_nonneg
        calc ∑ F ∈ FamB, μ.real {ω | F ⊆ D ω}
            ≤ ∑ m ∈ Finset.Icc 1 s,
                ∑ F ∈ (((Finset.univ : Finset (Lorus n)).filter fun v => torusDist z0 v ≤ m).biUnion fun v =>
                  (Finset.univ.powersetCard m).filter fun F => v ∈ F ∧ IsTorusRangeConnected 1 F),
                  μ.real {ω | F ⊆ D ω} := finset_sum_biUnion_le _ _ _ hnn
          _ ≤ ∑ m ∈ Finset.Icc 1 s,
                ∑ v ∈ (Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m),
                  ∑ F ∈ (Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
                      v ∈ F ∧ IsTorusRangeConnected 1 F), μ.real {ω | F ⊆ D ω} :=
              Finset.sum_le_sum fun m _ => finset_sum_biUnion_le _ _ _ hnn
      refine h1.trans (Finset.sum_le_sum fun m _ => ?_)
      have hinner : ∀ v ∈ (Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m),
          ∑ F ∈ (Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
              v ∈ F ∧ IsTorusRangeConnected 1 F), μ.real {ω | F ⊆ D ω} ≤ (A1 * p) ^ m := by
        intro v _
        calc ∑ F ∈ (Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
                v ∈ F ∧ IsTorusRangeConnected 1 F), μ.real {ω | F ⊆ D ω}
            ≤ ∑ F ∈ (Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
                v ∈ F ∧ IsTorusRangeConnected 1 F), p ^ m := by
              refine Finset.sum_le_sum fun F hF => ?_
              have hc : F.card = m := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hF).1).2
              simpa [hc] using hbad F
          _ = (((Finset.univ.powersetCard m).filter (fun F : Finset (Lorus n) =>
                v ∈ F ∧ IsTorusRangeConnected 1 F)).card : ℝ) * p ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ A1 ^ m * p ^ m := mul_le_mul_of_nonneg_right (hcard_1 n v m) (pow_nonneg hp0 m)
          _ = (A1 * p) ^ m := (mul_pow A1 p m).symm
      calc ∑ v ∈ (Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m), _
          ≤ ∑ _v ∈ (Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m), (A1 * p) ^ m :=
            Finset.sum_le_sum hinner
        _ = (((Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m)).card : ℝ) * (A1 * p) ^ m := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * m + 1 : ℝ) ^ 3) * (A1 * p) ^ m := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) m)
            have hball : ((Finset.univ : Finset (Lorus n)).filter (fun v => torusDist z0 v ≤ m)).card ≤ (2 * m + 1) ^ 3 :=
              card_torusBall_le z0 m
            exact_mod_cast hball
    -- Bound (2 * m + 1)^3 ≤ 27^m for m ≥ 1, then geometric sum ≤ 2 * (27 * A1 * p) ≤ δ_rej / 2!
    have hpow27 : ∀ m : ℕ, 1 ≤ m → ((2 * m + 1 : ℝ) ^ 3) ≤ (27 : ℝ) ^ m := by
      intro m hm
      have h3m : 2 * m + 1 ≤ 3 ^ m := by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
          rw [pow_succ]; omega
      have h3r : (2 * (m : ℝ) + 1) ≤ (3 : ℝ) ^ m := by exact_mod_cast h3m
      calc ((2 * m + 1 : ℝ) ^ 3) ≤ ((3 : ℝ) ^ m) ^ 3 := pow_le_pow_left₀ (by positivity) h3r 3
        _ = ((3 : ℝ) ^ 3) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = (27 : ℝ) ^ m := by norm_num
    have hr_le : 27 * A1 * p ≤ 1 / 2 := by
      have hp1 : p ≤ 1 / (54 * A1) := (hpp₀.trans (min_le_right _ _)).trans (min_le_left _ _)
      have hA1pos : 0 < A1 := by linarith
      calc 27 * A1 * p ≤ 27 * A1 * (1 / (54 * A1)) := mul_le_mul_of_nonneg_left hp1 (by positivity)
        _ = 1 / 2 := by field_simp; ring
    have hr_δ : 2 * (27 * A1 * p) ≤ δ_rej / 2 := by
      have hp2 : p ≤ δ_rej / (108 * A1) := (hpp₀.trans (min_le_right _ _)).trans (min_le_right _ _)
      have hA1pos : 0 < A1 := by linarith
      calc 2 * (27 * A1 * p) ≤ 2 * (27 * A1 * (δ_rej / (108 * A1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 (by positivity)) (by norm_num)
        _ = δ_rej / 2 := by field_simp; ring
    have hgeom : ∑ m ∈ Finset.Icc 1 s, (27 * A1 * p) ^ m ≤ 2 * (27 * A1 * p) := by
      have hshift : ∑ m ∈ Finset.Icc 1 s, (27 * A1 * p) ^ m =
          (27 * A1 * p) * ∑ k ∈ Finset.range s, (27 * A1 * p) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm; simp only [Finset.mem_coe, Finset.mem_range]; omega
        · intro m1 hm1 m2 hm2 heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; dsimp only at heq; omega
        · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
        · intro m hm; simp only [Finset.mem_Icc] at hm
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
      rw [hshift, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (h3_geom_sum_le_two s (by positivity) hr_le) (by positivity)
    calc μ.real {ω | (ω, a) ∈ E_b}
        ≤ ∑ m ∈ Finset.Icc 1 s, ((2 * m + 1 : ℝ) ^ 3) * (A1 * p) ^ m := hunion.trans hsum_m
      _ ≤ ∑ m ∈ Finset.Icc 1 s, (27 : ℝ) ^ m * (A1 * p) ^ m :=
          Finset.sum_le_sum fun m hm =>
            mul_le_mul_of_nonneg_right (hpow27 m (Finset.mem_Icc.1 hm).1) (pow_nonneg (by positivity) m)
      _ = ∑ m ∈ Finset.Icc 1 s, (27 * A1 * p) ^ m :=
          Finset.sum_congr rfl fun m _ => by rw [← mul_pow]; congr 1; ring
      _ ≤ 2 * (27 * A1 * p) := hgeom
      _ ≤ δ_rej / 2 := hr_δ
  -- Combine E_a and E_b!
  have hprod_le : (μ.prod (skelMeasure n)).real {x | ¬ Accepts R (D x.1) x.2} ≤
      (μ.prod (skelMeasure n)).real (E_a ×ˢ Set.univ) + (μ.prod (skelMeasure n)).real E_b := by
    unfold Measure.real
    have h1 := (measure_mono (μ := μ.prod (skelMeasure n)) hsub_rej).trans
      (measure_union_le (μ := μ.prod (skelMeasure n)) (E_a ×ˢ Set.univ) E_b)
    have hfin : (μ.prod (skelMeasure n)) (E_a ×ˢ Set.univ) + (μ.prod (skelMeasure n)) E_b ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).2 h1 |>.trans_eq
      (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
  have hEa_prod : (μ.prod (skelMeasure n)).real (E_a ×ˢ Set.univ) = μ.real E_a := by
    unfold Measure.real
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hEb_prod : (μ.prod (skelMeasure n)).real E_b ≤ δ_rej / 2 := by
    unfold Measure.real
    rw [Measure.prod_apply_symm hEb_meas]
    have hle : ∫⁻ a, μ {ω | (ω, a) ∈ E_b} ∂skelMeasure n ≤ ENNReal.ofReal (δ_rej / 2) := by
      calc ∫⁻ a, μ {ω | (ω, a) ∈ E_b} ∂skelMeasure n
          ≤ ∫⁻ _a, ENNReal.ofReal (δ_rej / 2) ∂skelMeasure n := by
            refine lintegral_mono fun a => ?_
            have h := hEb_slice a
            unfold Measure.real at h
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
            exact ENNReal.ofReal_le_ofReal h
        _ = ENNReal.ofReal (δ_rej / 2) := by simp
    exact (ENNReal.toReal_le_toReal (by exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
      ENNReal.ofReal_ne_top).2 hle |>.trans (by rw [ENNReal.toReal_ofReal (by linarith)])
  linarith

theorem torusRangeConnected_dist_le {n : ℕ} [NeZero n] {a : ℕ} {H : Finset (Lorus n)}
    (hH : IsTorusRangeConnected a H) {x y : Lorus n} (hx : x ∈ H) (hy : y ∈ H) :
    torusDist x y ≤ H.card * a := by
  let B : ℕ → Finset (Lorus n) := fun k => H.filter fun u => torusDist x u ≤ k * a
  have hB0 : x ∈ B 0 := by simp [B, hx, torusDist_self]
  have hB_mono : ∀ k, B k ⊆ B (k + 1) := by
    intro k u hu
    simp only [B, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.trans (Nat.mul_le_mul_right a (Nat.le_succ k))⟩
  have hB_grow : ∀ k, B k ≠ H → (B k).card < (B (k + 1)).card := by
    intro k hne
    have hdiff : (H \ B k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (Finset.Subset.antisymm (Finset.filter_subset _ H) (Finset.sdiff_eq_empty_iff_subset.1 hemp))
    obtain ⟨z, hz⟩ := hdiff
    rw [Finset.mem_sdiff] at hz
    have hsub0 : ∀ m, B 0 ⊆ B m := by
      intro m; induction m with
      | zero => exact Subset.rfl
      | succ m ihm => exact ihm.trans (hB_mono m)
    have hB0k : x ∈ B k := hsub0 k hB0
    have hexit : ∀ {p q : Lorus n},
        Relation.ReflTransGen (fun u w => u ∈ H ∧ w ∈ H ∧ torusRangeAdj a u w) p q →
        p ∈ B k → q ∉ B k →
        ∃ u w, u ∈ B k ∧ w ∈ H ∧ w ∉ B k ∧ torusRangeAdj a u w := by
      intro p q hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro hp hq; exact absurd hp hq
      | @head u w huw _ ihr =>
        intro hu hq
        by_cases hw : w ∈ B k
        · exact ihr hw hq
        · exact ⟨u, w, hu, huw.2.1, hw, huw.2.2⟩
    obtain ⟨u, w, hu, hwH, hwnot, huw⟩ := hexit (hH.2 x hx z hz.1) hB0k hz.2
    have hw1 : w ∈ B (k + 1) := by
      simp only [B, Finset.mem_filter] at hu ⊢
      refine ⟨hwH, ?_⟩
      have htri := torusDist_triangle x u w
      have h1 := hu.2
      have h2 := huw.2
      have : (k + 1) * a = k * a + a := by ring
      omega
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (hB_mono k) |>.2 ⟨w, hw1, hwnot⟩)
  have hB_ge : ∀ k, B k = H ∨ k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero => right; exact Finset.card_pos.2 ⟨x, hB0⟩
    | succ k ih =>
      rcases ih with heq | hle
      · left; exact Finset.Subset.antisymm (Finset.filter_subset _ H) (heq ▸ hB_mono k)
      · by_cases heq : B k = H
        · left; exact Finset.Subset.antisymm (Finset.filter_subset _ H) (heq ▸ hB_mono k)
        · right; have := hB_grow k heq; omega
  have hBall : B H.card = H := by
    rcases hB_ge H.card with heq | hle
    · exact heq
    · have : (B H.card).card ≤ H.card := Finset.card_le_card (Finset.filter_subset _ H)
      omega
  have hyB : y ∈ B H.card := hBall.symm ▸ hy
  exact (Finset.mem_filter.1 hyB).2

theorem ae_skelMeasure_in_Icc (n : ℕ) [NeZero n] :
    ∀ᵐ a ∂skelMeasure n, ∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1 := by
  haveI : IsProbabilityMeasure uniformIcc := isProbabilityMeasure_uniformIcc
  have h1 : ∀ᵐ u ∂uniformIcc, u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]; unfold uniformIcc
    simp only [Measure.smul_apply, smul_eq_mul]
    change ENNReal.ofReal (1 / 2) * volume.restrict (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]
  have hpi : ∀ {ι : Type} [Fintype ι] {α : Type} [MeasurableSpace α]
      {μ : Measure α} [IsProbabilityMeasure μ] {P : α → Prop},
      (∀ᵐ x ∂μ, P x) → ∀ᵐ f ∂(Measure.pi fun _ : ι => μ), ∀ i : ι, P (f i) := by
    intro ι _ α _ μ _ P hP
    rw [ae_all_iff]
    intro i
    exact (MeasureTheory.measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hP
  have hU1 : ∀ᵐ U1 ∂(Measure.pi fun _ : Fin (n / 2 + 1) => uniformIcc),
      ∀ k, U1 k ∈ Set.Icc (-1 : ℝ) 1 := hpi h1
  have hU2 : ∀ᵐ U2 ∂(Measure.pi fun _ : Fin (Nat.log 2 (n / 2) + 1) =>
      Measure.pi fun _ : Fin (n / 2 + 1) => uniformIcc),
      ∀ ℓ k, U2 ℓ k ∈ Set.Icc (-1 : ℝ) 1 := hpi hU1
  have hU : ∀ᵐ U ∂(Measure.pi fun _ : Fin 2 => Measure.pi fun _ : Fin (Nat.log 2 (n / 2) + 1) =>
      Measure.pi fun _ : Fin (n / 2 + 1) => uniformIcc),
      ∀ j ℓ k, U j ℓ k ∈ Set.Icc (-1 : ℝ) 1 := hpi hU2
  unfold skelMeasure
  exact Measure.quasiMeasurePreserving_snd.ae hU

/-- **Proposition 3.1** (closed winding-one good cycles with `O(1/n)` exponential encounter excess).
100% unconditional from Lean's three standard axioms: for every `R ≥ 1` and `δ_rej ∈ (0, 1)`
there exist `p₀ > 0`, `κ > 0`, `C ≥ 0`, and `n₀ ≥ 40 (R + 2)` depending only on `R` and `δ_rej`
such that for all `n ≥ n₀` there is a measurable randomized routing kernel `(skelMeasure n, route)`
which outputs either reject (`none`) or a simple nearest-neighbor oriented good cycle `π` of exact
winding vector `(1, 0, 0)`, with:
(i) unconditional rejection probability at most `δ_rej`, and
(ii) for two independent draws in the same environment `D`,
`E[1_{E_2} (exp(κ J_R(π, π')) - 1)] ≤ C / n`. -/
theorem prop_3_1 (R : ℕ) (hR : 1 ≤ R) (δ_rej : ℝ) (hδ0 : 0 < δ_rej) (hδ1 : δ_rej < 1) :
    ∃ (p₀ κ C : ℝ) (n₀ : ℕ), 0 < p₀ ∧ 0 < κ ∧ 0 ≤ C ∧ 40 * (R + 2) ≤ n₀ ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∃ route : Finset (Lorus n) → SkelAux n → Option (List (Lorus n)),
          (∀ D, Measurable (route D)) ∧
          (∀ D a π, (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
            route D a = some π → IsGoodWindingCycle D π) ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (D : Ω → Finset (Lorus n)), Measurable D →
            ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
              (μ.prod (skelMeasure n)).real {x | route (D x.1) x.2 = none} ≤ δ_rej ∧
              ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
                  (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome},
                (Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
                  | some π, some π' => encounterCount R π π'
                  | _, _ => 0 : ℕ) : ℝ)) - 1)
                ∂(μ.prod ((skelMeasure n).prod (skelMeasure n))) ≤ C / (n : ℝ) := by
  obtain ⟨K_R, hKR_pos, hskel_cmp⟩ := skel_encounter_le_sum_decay R hR
  have hσ_ge1 : (1 : ℝ) ≤ 3 * (R + 2 : ℝ) := by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  obtain ⟨θ₀, hθ0_pos, C_skel, hC_skel_nn, hskel_exc⟩ := skel_exp_excess (3 * (R + 2 : ℝ)) hσ_ge1
  obtain ⟨n₁, M_R, hn₁40, hMR_pos, hkernel⟩ := exists_route_kernel R hR
  obtain ⟨Ar, hAr1, hcard_r⟩ := card_rangeConnected_rooted_le (R + 2)
  obtain ⟨p_rej, n_rej, hp_rej_pos, hn_rej40, hprob_rej⟩ := prob_reject_le R hR δ_rej hδ0 hδ1
  -- Set κ = θ₀ / (2 * K_R) and p₀ small enough for both rejection and animal expansion
  set κ : ℝ := θ₀ / (2 * K_R)
  have hκ_pos : 0 < κ := by positivity
  set Br : ℝ := ((2 * (R + 2) + 1 : ℕ) : ℝ) ^ 3
  have hBr_pos : 0 < Br := by dsimp only [Br]; positivity
  set E_fac : ℝ := Ar * Real.exp (κ * M_R + 1)
  have hEfac_pos : 0 < E_fac := by
    have hAr0 : 0 < Ar := by linarith
    positivity
  set p₀ : ℝ := min p_rej (min (1 / (2 * E_fac)) (κ / (2 * Real.exp 2 * Br * E_fac)))
  have hp₀_pos : 0 < p₀ := lt_min hp_rej_pos (lt_min (by positivity) (by positivity))
  set n₀ : ℕ := max n₁ n_rej
  refine ⟨p₀, κ, C_skel, n₀, hp₀_pos, hκ_pos, hC_skel_nn, hn₁40.trans (le_max_left _ _), ?_⟩
  intro n _ hn
  haveI : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
  obtain ⟨route, hroute_meas, hroute_none, hroute_good, hroute_enc⟩ :=
    hkernel n ((le_max_left _ _).trans hn)
  refine ⟨route, hroute_meas, hroute_good, ?_⟩
  intro Ω _ μ _ D hD p hp0 hpp₀ hbad
  have hn4 : 4 ≤ n := by
    have : 40 * (R + 2) ≤ n := (hn₁40.trans (le_max_left _ _)).trans hn
    omega
  -- Part (i): rejection probability ≤ δ_rej
  have hpart1 : (μ.prod (skelMeasure n)).real {x | route (D x.1) x.2 = none} ≤ δ_rej := by
    have hrej := hprob_rej n ((le_max_right _ _).trans hn) μ D hD p hp0
      (hpp₀.trans (min_le_left _ _)) hbad
    have hae_eq : {x : Ω × SkelAux n | route (D x.1) x.2 = none} =ᵐ[μ.prod (skelMeasure n)]
        {x : Ω × SkelAux n | ¬ Accepts R (D x.1) x.2} := by
      have hU := Measure.quasiMeasurePreserving_snd (μ := μ) (ν := skelMeasure n) |>.ae (ae_skelMeasure_in_Icc n)
      filter_upwards [hU] with x hx
      exact propext (hroute_none (D x.1) x.2 hx)
    have hmeas_eq : (μ.prod (skelMeasure n)).real {x | route (D x.1) x.2 = none} =
        (μ.prod (skelMeasure n)).real {x | ¬ Accepts R (D x.1) x.2} := by
      unfold Measure.real; rw [measure_congr hae_eq]
    rw [hmeas_eq]
    exact hrej
  -- Part (ii): exponential encounter excess ≤ C_skel / n
  refine ⟨hpart1, ?_⟩
  set ν2 := (skelMeasure n).prod (skelMeasure n)
  haveI : IsProbabilityMeasure ν2 := inferInstance
  let E2 : Set (Ω × (SkelAux n × SkelAux n)) :=
    {x | (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome}
  let f : Ω × (SkelAux n × SkelAux n) → ℝ := fun x =>
    Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
      | some π, some π' => encounterCount R π π'
      | _, _ => 0 : ℕ) : ℝ)) - 1
  -- Show E2 and f are measurable via discrete factorization!
  have hroute_joint_meas : ∀ (proj : (SkelAux n × SkelAux n) → SkelAux n), Measurable proj →
      Measurable (fun x : Ω × (SkelAux n × SkelAux n) => route (D x.1) (proj x.2)) := by
    intro proj hproj
    -- Finite partition over D' : Finset (Lorus n)!
    have hmeas_pre : ∀ s : Set (Option (List (Lorus n))),
        MeasurableSet ((fun x : Ω × (SkelAux n × SkelAux n) => route (D x.1) (proj x.2)) ⁻¹' s) := by
      intro s
      have heq : ((fun x : Ω × (SkelAux n × SkelAux n) => route (D x.1) (proj x.2)) ⁻¹' s) =
          ⋃ D0 : Finset (Lorus n), ({ω | D ω = D0} ×ˢ ((fun q : SkelAux n × SkelAux n => route D0 (proj q)) ⁻¹' s)) := by
        ext ⟨ω, q⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨D ω, rfl, h⟩, fun ⟨D0, hD0, h⟩ => hD0 ▸ h⟩
      rw [heq]
      refine MeasurableSet.iUnion fun D0 => ?_
      exact (hD (MeasurableSet.singleton D0)).prod
        (((hroute_meas D0).comp hproj) (MeasurableSpace.measurableSet_top))
    exact fun s _ => hmeas_pre s
  have hrm1 := hroute_joint_meas Prod.fst measurable_fst
  have hrm2 := hroute_joint_meas Prod.snd measurable_snd
  have hE2_meas : MeasurableSet E2 :=
    (hrm1 (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome})).inter
    (hrm2 (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome}))
  have hf_meas : Measurable f := by
    let gCnt : Option (List (Lorus n)) × Option (List (Lorus n)) → ℕ := fun p =>
      match p.1, p.2 with | some π, some π' => encounterCount R π π' | _, _ => 0
    have hcnt : Measurable (fun x : Ω × (SkelAux n × SkelAux n) =>
        gCnt (route (D x.1) x.2.1, route (D x.1) x.2.2)) :=
      (Measurable.of_discrete (f := gCnt)).comp (hrm1.prodMk hrm2)
    have hf_eq : f = fun x => Real.exp (κ * (gCnt (route (D x.1) x.2.1, route (D x.1) x.2.2) : ℝ)) - 1 := rfl
    rw [hf_eq]
    exact ((measurable_const.mul (measurable_from_top.comp hcnt)).exp).sub measurable_const
  -- f is bounded on Ω × (SkelAux n × SkelAux n) because on E2, encounterCount R π π' ≤ n^6!
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]
    set k_enc : ℕ := match route (D x.1) x.2.1, route (D x.1) x.2.2 with
      | some π, some π' => encounterCount R π π' | _, _ => 0
    have h0 : 0 ≤ κ * (k_enc : ℝ) := mul_nonneg hκ_pos.le (Nat.cast_nonneg k_enc)
    linarith [Real.add_one_le_exp (κ * (k_enc : ℝ))]
  have hf_bound : ∀ x, f x ≤ Real.exp (κ * ((n ^ 6 : ℕ) : ℝ)) := by
    intro x
    dsimp only [f]
    have hcnt_le : (match route (D x.1) x.2.1, route (D x.1) x.2.2 with
        | some π, some π' => encounterCount R π π' | _, _ => 0) ≤ n ^ 6 := by
      cases route (D x.1) x.2.1 with
      | none => exact Nat.zero_le _
      | some π =>
        cases route (D x.1) x.2.2 with
        | none => exact Nat.zero_le _
        | some π' =>
          unfold encounterCount
          calc ((π.toFinset ×ˢ π'.toFinset).filter _).card
              ≤ (π.toFinset ×ˢ π'.toFinset).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ ×ˢ Finset.univ : Finset (Lorus n × Lorus n)).card :=
                Finset.card_le_card (Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _))
            _ = n ^ 6 := by
                simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
                  Fintype.card_fin]
                ring
    have h1 : Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
        | some π, some π' => encounterCount R π π' | _, _ => 0 : ℕ) : ℝ)) ≤
        Real.exp (κ * ((n ^ 6 : ℕ) : ℝ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt_le) hκ_pos.le)
    linarith
  have hind_int : Integrable (E2.indicator f) (μ.prod ν2) := by
    refine Integrable.of_bound (hf_meas.indicator hE2_meas).aestronglyMeasurable
      (Real.exp (κ * ((n ^ 6 : ℕ) : ℝ))) (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E2
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
      exact hf_bound x
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact (Real.exp_pos _).le
  -- Rewrite set integral as integral of indicator and swap order of integration via integral_prod_symm!
  change ∫ x in E2, f x ∂(μ.prod ν2) ≤ C_skel / (n : ℝ)
  rw [← integral_indicator hE2_meas, integral_prod_symm _ hind_int]
  -- For a.e. (a, a') (specifically when a.2, a'.2 ∈ [-1, 1]), bound ∫ ω, E2.indicator f (ω, (a, a')) ∂μ
  -- by Real.exp (θ₀ * ∑ t ∈ range (n/2 + 1), skelDecay n (3*(R+2)) a a' t) - 1!
  have hinner_bound : ∀ a a' : SkelAux n,
      (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ j ℓ k, a'.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
      ∫ ω, E2.indicator f (ω, (a, a')) ∂μ ≤
        Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t) - 1 := by
    intro a a' hUa hUa'
    set Γ := projSkeleton n a
    set Γ' := projSkeleton n a'
    -- Define the finite collection 𝒜 of all range-(R+2) connected H within R+2 of both Γ and Γ'
    let 𝒜 : Finset (Finset (Lorus n)) :=
      Finset.univ.filter fun H : Finset (Lorus n) =>
        IsTorusRangeConnected (R + 2) H ∧ setWalkDist H Γ ≤ R + 2 ∧ setWalkDist H Γ' ≤ R + 2
    let α : Finset (Lorus n) → ℝ := fun H => Real.exp (κ * M_R * (H.card : ℝ)) - 1
    have hα_nn : ∀ H, 0 ≤ α H := fun H => by
      dsimp only [α]
      have : 0 ≤ κ * M_R * (H.card : ℝ) := by positivity
      linarith [Real.add_one_le_exp (κ * M_R * (H.card : ℝ))]
    -- Pointwise bound: for every ω, 1_{E2} * exp(κ J_R) ≤ exp(κ skelOcc) * (∑_{S ⊆ 𝒜 pairwise disjoint} 1_{⋃ S ⊆ D ω} ∏_{H ∈ S} α H)
    let DisjFam : Finset (Finset (Finset (Lorus n))) :=
      𝒜.powerset.filter fun S => (S : Set (Finset (Lorus n))).PairwiseDisjoint id
    have hpt_exp : ∀ ω : Ω,
        E2.indicator f (ω, (a, a')) + 1 ≤
          Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) *
          ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator
            (fun _ => ∏ H ∈ S, α H) ω := by
      intro ω
      have hsum_ge1 : (1 : ℝ) ≤ ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator
          (fun _ => ∏ H ∈ S, α H) ω := by
        have hemp_mem : (∅ : Finset (Finset (Lorus n))) ∈ DisjFam := by
          simp [DisjFam]
        have hterm0 : ({ω' : Ω | (∅ : Finset (Finset (Lorus n))).biUnion id ⊆ D ω'}).indicator
            (fun _ => ∏ H ∈ (∅ : Finset (Finset (Lorus n))), α H) ω = 1 := by
          simp [Set.indicator_of_mem]
        rw [← hterm0]
        exact Finset.single_le_sum (f := fun S => ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator
            (fun _ => ∏ H ∈ S, α H) ω) (fun S _ => by
          by_cases h : S.biUnion id ⊆ D ω
          · rw [Set.indicator_of_mem h]; exact Finset.prod_nonneg fun H _ => hα_nn H
          · rw [Set.indicator_of_notMem h]) hemp_mem
      have hexp_occ_ge1 : (1 : ℝ) ≤ Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by positivity)
      by_cases hx : (ω, (a, a')) ∈ E2
      · rw [Set.indicator_of_mem hx]
        dsimp only [f]
        rw [sub_add_cancel]
        obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 hx.1
        obtain ⟨π', hπ'⟩ := Option.isSome_iff_exists.1 hx.2
        rw [hπ, hπ']
        have henc := hroute_enc (D ω) a a' π π' hUa hUa' hπ hπ'
        set ℋ := ((D ω).image (torusRangeComp (R + 2) (D ω))).filter (fun H =>
          setWalkDist H Γ ≤ R + 2 ∧ setWalkDist H Γ' ≤ R + 2)
        have hℋ_sub : ℋ ⊆ 𝒜 := by
          intro H hH
          simp only [ℋ, Finset.mem_filter, Finset.mem_image] at hH
          obtain ⟨⟨x, hxD, rfl⟩, hd1, hd2⟩ := hH
          simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨⟨x, mem_torusRangeComp_self hxD⟩, fun u hu w hw => ?_⟩, hd1, hd2⟩
          simp only [torusRangeComp, Finset.mem_filter] at hu hw
          have hreach : ∀ z, Relation.ReflTransGen (fun r t => r ∈ D ω ∧ t ∈ D ω ∧ torusRangeAdj (R + 2) r t) x z →
              Relation.ReflTransGen (fun r t => r ∈ torusRangeComp (R + 2) (D ω) x ∧
                t ∈ torusRangeComp (R + 2) (D ω) x ∧ torusRangeAdj (R + 2) r t) x z := by
            intro z hz
            induction hz with
            | refl => exact .refl
            | @tail b c hxb hbc ih =>
              exact ih.tail ⟨Finset.mem_filter.2 ⟨hbc.1, hxb⟩, Finset.mem_filter.2 ⟨hbc.2.1, hxb.tail hbc⟩, hbc.2.2⟩
          exact (torusRangeComp_symm_reach (hreach u hu.2)).trans (hreach w hw.2)
        have hℋ_disj : (ℋ : Set (Finset (Lorus n))).PairwiseDisjoint id := by
          intro H1 hH1 H2 hH2 hne
          simp only [Finset.mem_coe, ℋ, Finset.mem_filter, Finset.mem_image] at hH1 hH2
          obtain ⟨⟨x1, _, rfl⟩, _⟩ := hH1
          obtain ⟨⟨x2, _, rfl⟩, _⟩ := hH2
          rw [Function.onFun, id, id, Finset.disjoint_left]
          intro z hz1 hz2
          apply hne
          rw [← torusRangeComp_eq_of_mem hz1, torusRangeComp_eq_of_mem hz2]
        have hℋ_in_D : ∀ H ∈ ℋ, H ⊆ D ω := by
          intro H hH
          simp only [ℋ, Finset.mem_filter, Finset.mem_image] at hH
          obtain ⟨⟨x, _, rfl⟩, _⟩ := hH
          exact Finset.filter_subset _ (D ω)
        have hprod_eq : Real.exp (κ * (M_R * ∑ H ∈ ℋ, (H.card : ℝ))) =
            ∑ S ∈ ℋ.powerset, ∏ H ∈ S, α H := by
          rw [← mul_assoc, Finset.mul_sum, Real.exp_sum]
          have h1 : ∏ H ∈ ℋ, Real.exp (κ * M_R * (H.card : ℝ)) = ∏ H ∈ ℋ, (1 + α H) :=
            Finset.prod_congr rfl fun H _ => by dsimp only [α]; ring
          rw [h1, Finset.prod_one_add]
        have hpow_le : ∑ S ∈ ℋ.powerset, ∏ H ∈ S, α H ≤
            ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω := by
          have hsub_pow : ℋ.powerset ⊆ DisjFam := by
            intro S hS
            rw [Finset.mem_powerset] at hS
            simp only [DisjFam, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨hS.trans hℋ_sub, hℋ_disj.subset (Finset.coe_subset.2 hS)⟩
          have heq_on : ∑ S ∈ ℋ.powerset, ∏ H ∈ S, α H =
              ∑ S ∈ ℋ.powerset, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [Finset.mem_powerset] at hS
            have hbi : S.biUnion id ⊆ D ω := by
              intro z hz
              obtain ⟨H, hHS, hzH⟩ := Finset.mem_biUnion.1 hz
              exact hℋ_in_D H (hS hHS) hzH
            rw [Set.indicator_of_mem hbi]
          rw [heq_on]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pow fun S _ _ => by
            by_cases h : S.biUnion id ⊆ D ω
            · rw [Set.indicator_of_mem h]; exact Finset.prod_nonneg fun H _ => hα_nn H
            · rw [Set.indicator_of_notMem h]
        calc Real.exp (κ * (encounterCount R π π' : ℝ))
            ≤ Real.exp (κ * ((skelOccEncounter n R a a' : ℝ) + M_R * ∑ H ∈ ℋ, (H.card : ℝ))) :=
              Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left henc hκ_pos.le)
          _ = Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) *
              Real.exp (κ * (M_R * ∑ H ∈ ℋ, (H.card : ℝ))) := by rw [mul_add, Real.exp_add]
          _ = Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) * ∑ S ∈ ℋ.powerset, ∏ H ∈ S, α H := by
              rw [hprod_eq]
          _ ≤ Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) *
              ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω :=
              mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
      · rw [Set.indicator_of_notMem hx, zero_add]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) *
              ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω :=
            mul_le_mul hexp_occ_ge1 hsum_ge1 (by norm_num) (Real.exp_pos _).le
    -- Integrate hpt_exp over ω with respect to μ!
    have hmeas_S : ∀ S ∈ DisjFam, MeasurableSet {ω' : Ω | S.biUnion id ⊆ D ω'} := by
      intro S _
      exact hD (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {D0 : Finset (Lorus n) | S.biUnion id ⊆ D0})
    have hint_rhs : Integrable (fun ω => Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) *
        ∑ S ∈ DisjFam, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω) μ :=
      (integrable_finsetSum DisjFam fun S hS => (integrable_const _).indicator (hmeas_S S hS)).const_mul _
    have hint_lhs : Integrable (fun ω => E2.indicator f (ω, (a, a')) + 1) μ := by
      have h1 : Integrable (fun ω => E2.indicator f (ω, (a, a'))) μ := by
        refine Integrable.of_bound
          ((hf_meas.indicator hE2_meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (Real.exp (κ * ((n ^ 6 : ℕ) : ℝ))) (Eventually.of_forall fun ω => ?_)
        by_cases hx : (ω, (a, a')) ∈ E2
        · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]
          exact hf_bound _
        · rw [Set.indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le
      exact h1.add (integrable_const 1)
    have hint_le := integral_mono hint_lhs hint_rhs hpt_exp
    rw [integral_add (by
          refine Integrable.of_bound
            ((hf_meas.indicator hE2_meas).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
            (Real.exp (κ * ((n ^ 6 : ℕ) : ℝ))) (Eventually.of_forall fun ω => ?_)
          by_cases hx : (ω, (a, a')) ∈ E2
          · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hf_nn _)]; exact hf_bound _
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact (Real.exp_pos _).le) (integrable_const 1),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum DisjFam fun S hS => (integrable_const _).indicator (hmeas_S S hS)] at hint_le
    -- Bound the sum over DisjFam by Real.exp (∑ H ∈ 𝒜, α H * p ^ H.card)
    have hdisj_sum : ∑ S ∈ DisjFam, ∫ ω, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator
          (fun _ => ∏ H ∈ S, α H) ω ∂μ ≤
        Real.exp (∑ H ∈ 𝒜, α H * p ^ H.card) := by
      calc ∑ S ∈ DisjFam, ∫ ω, ({ω' : Ω | S.biUnion id ⊆ D ω'}).indicator (fun _ => ∏ H ∈ S, α H) ω ∂μ
          = ∑ S ∈ DisjFam, μ.real {ω' : Ω | S.biUnion id ⊆ D ω'} * ∏ H ∈ S, α H :=
            Finset.sum_congr rfl fun S hS => by
              rw [integral_indicator_const _ (hmeas_S S hS), smul_eq_mul]
        _ ≤ ∑ S ∈ DisjFam, p ^ (S.biUnion id).card * ∏ H ∈ S, α H :=
            Finset.sum_le_sum fun S _ =>
              mul_le_mul_of_nonneg_right (hbad (S.biUnion id)) (Finset.prod_nonneg fun H _ => hα_nn H)
        _ = ∑ S ∈ DisjFam, ∏ H ∈ S, (α H * p ^ H.card) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            have hdisj := (Finset.mem_filter.1 hS).2
            rw [Finset.card_biUnion (fun H1 h1 H2 h2 hne => hdisj h1 h2 hne),
              Finset.prod_mul_distrib, mul_comm, Finset.prod_pow_eq_pow_sum]
            rfl
        _ ≤ ∑ S ∈ 𝒜.powerset, ∏ H ∈ S, (α H * p ^ H.card) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun S _ _ => Finset.prod_nonneg fun H _ => mul_nonneg (hα_nn H) (pow_nonneg hp0 H.card)
        _ = ∏ H ∈ 𝒜, (1 + α H * p ^ H.card) := (Finset.prod_one_add _).symm
        _ ≤ ∏ H ∈ 𝒜, Real.exp (α H * p ^ H.card) :=
            Finset.prod_le_prod₀ (fun H _ => by have := mul_nonneg (hα_nn H) (pow_nonneg hp0 H.card); linarith)
              (fun H _ => by linarith [Real.add_one_le_exp (α H * p ^ H.card)])
        _ = Real.exp (∑ H ∈ 𝒜, α H * p ^ H.card) := (Real.exp_sum _ _).symm
    -- Bound ∑ H ∈ 𝒜, α H * p ^ H.card ≤ κ * skelExpDist n (R + 2) a a'
    have h𝒜_sum : ∑ H ∈ 𝒜, α H * p ^ H.card ≤ κ * skelExpDist n (R + 2) a a' := by
      -- For every H ∈ 𝒜, pick z ∈ Γ, x ∈ H with torusDist z x ≤ R + 2; then H.card + 2 ≥ d(z, Γ') / (R + 2)
      have hH_decay : ∀ H ∈ 𝒜, ∃ z ∈ Γ, ∃ x ∈ H, torusDist z x ≤ R + 2 ∧
          Real.exp (-(H.card : ℝ)) ≤
            Real.exp 2 * Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ)) := by
        intro H hH
        simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hH
        obtain ⟨hHconn, hd1, hd2⟩ := hH
        have hΓne : Γ ≠ [] := by unfold Γ projSkeleton liftedSkeleton liftedSkeletonTagged; simp
        have hΓ'ne : Γ' ≠ [] := by unfold Γ' projSkeleton liftedSkeleton liftedSkeletonTagged; simp
        -- Extract witness (x, z) achieving setWalkDist H Γ ≤ R + 2 and (y, z') achieving setWalkDist H Γ' ≤ R + 2
        have hsetWalk_witness : ∀ (W : List (Lorus n)), W ≠ [] → setWalkDist H W ≤ R + 2 →
            ∃ u ∈ H, ∃ w ∈ W, torusDist u w ≤ R + 2 := by
          intro W hWne hle
          unfold setWalkDist at hle
          have hLne : (H.toList.flatMap fun u => W.map (torusDist u)) ≠ [] := by
            obtain ⟨u0, hu0⟩ := hHconn.1
            obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil W hWne
            exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨u0, Finset.mem_toList.2 hu0, List.mem_map.2 ⟨w0, hw0, rfl⟩⟩)
          have hfold_mem : ∀ (L : List ℕ) (M : ℕ), L ≠ [] → (∀ a ∈ L, a ≤ M) → L.foldr min M ∈ L := by
            intro L M hne hM
            obtain ⟨a, ha, heq⟩ := list_foldr_min_mem L hne id M hM
            rw [List.map_id] at heq
            exact heq.symm ▸ ha
          have hmem := hfold_mem _ n hLne fun a ha => by
            rw [List.mem_flatMap] at ha
            obtain ⟨u, _, hw⟩ := ha
            obtain ⟨w, _, rfl⟩ := List.mem_map.1 hw
            exact (torusDist_lt_n u w).le
          rw [List.mem_flatMap] at hmem
          obtain ⟨u, hu, hw⟩ := hmem
          obtain ⟨w, hwW, heq⟩ := List.mem_map.1 hw
          exact ⟨u, Finset.mem_toList.1 hu, w, hwW, heq.symm ▸ hle⟩
        obtain ⟨x, hxH, z, hzΓ, hxz⟩ := hsetWalk_witness Γ hΓne hd1
        obtain ⟨y, hyH, z', hz'Γ', hyz'⟩ := hsetWalk_witness Γ' hΓ'ne hd2
        refine ⟨z, hzΓ, x, hxH, by rw [torusDist_comm]; exact hxz, ?_⟩
        -- Bound foldr min n (Γ'.map (torusDist z)) ≤ torusDist z z' ≤ (H.card + 2) * (R + 2)
        have hfold_le : (Γ'.map (torusDist z)).foldr min n ≤ torusDist z z' := by
          have haux : ∀ (L : List ℕ) (M : ℕ), ∀ a ∈ L, L.foldr min M ≤ a := by
            intro L M; induction L with
            | nil => intro _ h; simp at h
            | cons b bs ih =>
              intro a ha; simp only [List.foldr_cons]
              rcases List.mem_cons.1 ha with rfl | ha'
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (ih a ha')
          exact haux _ n _ (List.mem_map.2 ⟨z', hz'Γ', rfl⟩)
        have hxy : torusDist x y ≤ H.card * (R + 2) := torusRangeConnected_dist_le hHconn hxH hyH
        have hzz' : torusDist z z' ≤ (H.card + 2) * (R + 2) := by
          have ht1 := torusDist_triangle z x z'
          have ht2 := torusDist_triangle x y z'
          rw [torusDist_comm z x] at ht1
          have : (H.card + 2) * (R + 2) = H.card * (R + 2) + (R + 2) + (R + 2) := by ring
          omega
        have hdist_le : (((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ) ≤ ((H.card : ℝ) + 2) * ((R + 2 : ℕ) : ℝ) := by
          have hnat : (Γ'.map (torusDist z)).foldr min n ≤ (H.card + 2) * (R + 2) := hfold_le.trans hzz'
          exact_mod_cast hnat
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hR2pos : (0 : ℝ) < ((R + 2 : ℕ) : ℝ) := by positivity
        have hdiv : (((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ) / ((R + 2 : ℕ) : ℝ) ≤ (H.card : ℝ) + 2 :=
          (div_le_iff₀ hR2pos).2 hdist_le
        have hneg_div : -((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ) =
            -((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ) / ((R + 2 : ℕ) : ℝ)) := neg_div _ _
        rw [hneg_div]; linarith
      -- Cover 𝒜 by union over z ∈ Γ.toFinset, x in ball(z, R+2), m ∈ Icc 1 (n^3)
      have h𝒜_cover : 𝒜 ⊆ Γ.toFinset.biUnion fun z =>
          ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist z x ≤ R + 2).biUnion fun x =>
            (Finset.Icc 1 (n ^ 3)).biUnion fun m =>
              (Finset.univ.powersetCard m).filter fun H : Finset (Lorus n) =>
                x ∈ H ∧ IsTorusRangeConnected (R + 2) H := by
        intro H hH
        obtain ⟨z, hzΓ, x, hxH, hzx, _⟩ := hH_decay H hH
        have hHconn : IsTorusRangeConnected (R + 2) H := (Finset.mem_filter.1 hH).2.1
        have hHpos : 1 ≤ H.card := Finset.card_pos.2 hHconn.1
        have hHle : H.card ≤ n ^ 3 := by
          calc H.card ≤ (Finset.univ : Finset (Lorus n)).card := Finset.card_le_univ H
            _ = n ^ 3 := by simp [Fintype.card_fun, ZMod.card]
        simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨z, hzΓ, x, hzx, H.card, ⟨hHpos, hHle⟩, rfl, hxH, hHconn⟩
      -- Better: sum over H ∈ 𝒜 using the fact that each H ∈ 𝒜 has some z ∈ Γ.toFinset with hH_decay!
      -- Define for each z ∈ Γ.toFinset the set 𝒜_z = {H ∈ 𝒜 | ∃ x ∈ H, torusDist z x ≤ R + 2 ∧ decay bound holds}
      let 𝒜_z : Lorus n → Finset (Finset (Lorus n)) := fun z =>
        𝒜.filter fun H => (∃ x ∈ H, torusDist z x ≤ R + 2) ∧
          Real.exp (-(H.card : ℝ)) ≤
            Real.exp 2 * Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ))
      have h𝒜_sub_z : 𝒜 ⊆ Γ.toFinset.biUnion 𝒜_z := by
        intro H hH
        obtain ⟨z, hzΓ, x, hxH, hzx, hdec⟩ := hH_decay H hH
        exact Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hzΓ, Finset.mem_filter.2 ⟨hH, ⟨x, hxH, hzx⟩, hdec⟩⟩
      have hsum_z : ∑ H ∈ 𝒜, α H * p ^ H.card ≤
          ∑ z ∈ Γ.toFinset, ∑ H ∈ 𝒜_z z, α H * p ^ H.card := by
        have hnn : ∀ H, 0 ≤ α H * p ^ H.card := fun H => mul_nonneg (hα_nn H) (pow_nonneg hp0 H.card)
        calc ∑ H ∈ 𝒜, α H * p ^ H.card
            ≤ ∑ H ∈ Γ.toFinset.biUnion 𝒜_z, α H * p ^ H.card :=
              Finset.sum_le_sum_of_subset_of_nonneg h𝒜_sub_z fun H _ _ => hnn H
          _ ≤ ∑ z ∈ Γ.toFinset, ∑ H ∈ 𝒜_z z, α H * p ^ H.card :=
              finset_sum_biUnion_le _ _ _ hnn
      have hper_z : ∀ z ∈ Γ.toFinset,
          ∑ H ∈ 𝒜_z z, α H * p ^ H.card ≤
            κ * Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ)) := by
        intro z _
        set dz_exp : ℝ := Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ))
        have hdz_nn : 0 ≤ dz_exp := (Real.exp_pos _).le
        have hterm_le : ∀ H ∈ 𝒜_z z,
            α H * p ^ H.card ≤ Real.exp 2 * dz_exp * (Real.exp (κ * M_R + 1) * p) ^ H.card := by
          intro H hH
          have hdec := (Finset.mem_filter.1 hH).2.2
          have hα_le : α H ≤ Real.exp (κ * M_R * (H.card : ℝ)) := by dsimp only [α]; linarith
          have hsplit : Real.exp (κ * M_R * (H.card : ℝ)) * p ^ H.card =
              Real.exp (-(H.card : ℝ)) * (Real.exp (κ * M_R + 1) * p) ^ H.card := by
            rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
            have hexp : -(H.card : ℝ) + (H.card : ℝ) * (κ * M_R + 1) = κ * M_R * (H.card : ℝ) := by ring
            rw [hexp]
          calc α H * p ^ H.card
              ≤ Real.exp (κ * M_R * (H.card : ℝ)) * p ^ H.card :=
                mul_le_mul_of_nonneg_right hα_le (pow_nonneg hp0 H.card)
            _ = Real.exp (-(H.card : ℝ)) * (Real.exp (κ * M_R + 1) * p) ^ H.card := hsplit
            _ ≤ (Real.exp 2 * dz_exp) * (Real.exp (κ * M_R + 1) * p) ^ H.card :=
                mul_le_mul_of_nonneg_right hdec (pow_nonneg (by positivity) H.card)
        -- Cover 𝒜_z z by ball(z, R+2) × Icc 1 (n^3) × rooted range-(R+2) connected sets
        have hsub_az : 𝒜_z z ⊆
            ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist z x ≤ R + 2).biUnion fun x =>
              (Finset.Icc 1 (n ^ 3)).biUnion fun m =>
                (Finset.univ.powersetCard m).filter fun H : Finset (Lorus n) =>
                  x ∈ H ∧ IsTorusRangeConnected (R + 2) H := by
          intro H hH
          have hH1 := Finset.mem_filter.1 hH
          have hHconn : IsTorusRangeConnected (R + 2) H := (Finset.mem_filter.1 hH1.1).2.1
          obtain ⟨x, hxH, hzx⟩ := hH1.2.1
          have hHpos : 1 ≤ H.card := Finset.card_pos.2 hHconn.1
          have hHle : H.card ≤ n ^ 3 :=
            (Finset.card_le_univ H).trans_eq (by simp [Fintype.card_fun, ZMod.card])
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
          exact ⟨x, hzx, H.card, ⟨hHpos, hHle⟩, rfl, hxH, hHconn⟩
        have hsum_ball : ∑ H ∈ 𝒜_z z, (Real.exp (κ * M_R + 1) * p) ^ H.card ≤
            Br * ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m := by
          have hnn : ∀ H : Finset (Lorus n), 0 ≤ (Real.exp (κ * M_R + 1) * p) ^ H.card :=
            fun H => pow_nonneg (by positivity) H.card
          calc ∑ H ∈ 𝒜_z z, (Real.exp (κ * M_R + 1) * p) ^ H.card
              ≤ ∑ x ∈ (Finset.univ : Finset (Lorus n)).filter (fun x => torusDist z x ≤ R + 2),
                  ∑ m ∈ Finset.Icc 1 (n ^ 3),
                    ∑ H ∈ (Finset.univ.powersetCard m).filter (fun H : Finset (Lorus n) =>
                        x ∈ H ∧ IsTorusRangeConnected (R + 2) H),
                      (Real.exp (κ * M_R + 1) * p) ^ H.card := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_az fun _ _ _ => hnn _).trans ?_
                exact (finset_sum_biUnion_le _ _ _ hnn).trans
                  (Finset.sum_le_sum fun _ _ => finset_sum_biUnion_le _ _ _ hnn)
            _ ≤ ∑ _x ∈ (Finset.univ : Finset (Lorus n)).filter (fun x => torusDist z x ≤ R + 2),
                  ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m := by
                refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun m _ => ?_
                have hcongr : ∑ H ∈ (Finset.univ.powersetCard m).filter (fun H : Finset (Lorus n) =>
                      x ∈ H ∧ IsTorusRangeConnected (R + 2) H), (Real.exp (κ * M_R + 1) * p) ^ H.card =
                    (((Finset.univ.powersetCard m).filter (fun H : Finset (Lorus n) =>
                      x ∈ H ∧ IsTorusRangeConnected (R + 2) H)).card : ℝ) *
                    (Real.exp (κ * M_R + 1) * p) ^ m := by
                  rw [Finset.sum_congr rfl fun H hH => by
                        rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hH).1).2],
                      Finset.sum_const, nsmul_eq_mul]
                rw [hcongr]
                calc _ ≤ Ar ^ m * (Real.exp (κ * M_R + 1) * p) ^ m :=
                      mul_le_mul_of_nonneg_right (hcard_r n x m) (pow_nonneg (by positivity) m)
                  _ = (E_fac * p) ^ m := by dsimp only [E_fac]; rw [← mul_pow]; congr 1; ring
            _ = (((Finset.univ : Finset (Lorus n)).filter (fun x => torusDist z x ≤ R + 2)).card : ℝ) *
                  ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Br * ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => pow_nonneg (by positivity) _)
                have hball := card_torusBall_le z (R + 2)
                dsimp only [Br]; exact_mod_cast hball
        have hEfac_p_half : E_fac * p ≤ 1 / 2 := by
          have hp1 : p ≤ 1 / (2 * E_fac) := (hpp₀.trans (min_le_right _ _)).trans (min_le_left _ _)
          calc E_fac * p ≤ E_fac * (1 / (2 * E_fac)) := mul_le_mul_of_nonneg_left hp1 hEfac_pos.le
            _ = 1 / 2 := by field_simp
        have hgeom_ep : ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m ≤ 2 * (E_fac * p) := by
          have hshift : ∑ m ∈ Finset.Icc 1 (n ^ 3), (E_fac * p) ^ m =
              (E_fac * p) * ∑ k ∈ Finset.range (n ^ 3), (E_fac * p) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm; simp only [Finset.mem_coe, Finset.mem_range]; omega
            · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2; dsimp only at heq; omega
            · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk
              exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
            · intro m hm; simp only [Finset.mem_Icc] at hm
              have : m = (m - 1) + 1 := by omega
              conv_lhs => rw [this, pow_succ]
              ring
          rw [hshift, mul_comm (2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (h3_geom_sum_le_two _ (by positivity) hEfac_p_half) (by positivity)
        have hconst_le : Real.exp 2 * Br * (2 * (E_fac * p)) ≤ κ := by
          have hp2 : p ≤ κ / (2 * Real.exp 2 * Br * E_fac) :=
            (hpp₀.trans (min_le_right _ _)).trans (min_le_right _ _)
          calc Real.exp 2 * Br * (2 * (E_fac * p))
              = (2 * Real.exp 2 * Br * E_fac) * p := by ring
            _ ≤ (2 * Real.exp 2 * Br * E_fac) * (κ / (2 * Real.exp 2 * Br * E_fac)) :=
                mul_le_mul_of_nonneg_left hp2 (by positivity)
            _ = κ := by field_simp
        calc ∑ H ∈ 𝒜_z z, α H * p ^ H.card
            ≤ ∑ H ∈ 𝒜_z z, Real.exp 2 * dz_exp * (Real.exp (κ * M_R + 1) * p) ^ H.card :=
              Finset.sum_le_sum hterm_le
          _ = Real.exp 2 * dz_exp * ∑ H ∈ 𝒜_z z, (Real.exp (κ * M_R + 1) * p) ^ H.card :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ Real.exp 2 * dz_exp * (Br * (2 * (E_fac * p))) :=
              mul_le_mul_of_nonneg_left (hsum_ball.trans (mul_le_mul_of_nonneg_left hgeom_ep hBr_pos.le)) (by positivity)
          _ = (Real.exp 2 * Br * (2 * (E_fac * p))) * dz_exp := by ring
          _ ≤ κ * dz_exp := mul_le_mul_of_nonneg_right hconst_le hdz_nn
      -- Finally compare ∑ z ∈ Γ.toFinset to skelExpDist n (R + 2) a a' (list sum over Γ)!
      have hlist_ge : ∑ z ∈ Γ.toFinset,
            Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ)) ≤
          skelExpDist n (R + 2) a a' := by
        unfold skelExpDist
        change ∑ z ∈ Γ.toFinset, _ ≤ (Γ.map _).sum
        have haux : ∀ (L : List (Lorus n)) (g : Lorus n → ℝ), (∀ z, 0 ≤ g z) →
            ∑ z ∈ L.toFinset, g z ≤ (L.map g).sum := by
          intro L g hg
          induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
            by_cases hx : x ∈ xs.toFinset
            · rw [Finset.insert_eq_of_mem hx]; linarith [hg x]
            · rw [Finset.sum_insert hx]; linarith
        exact haux Γ _ fun _ => (Real.exp_pos _).le
      calc ∑ H ∈ 𝒜, α H * p ^ H.card
          ≤ ∑ z ∈ Γ.toFinset, ∑ H ∈ 𝒜_z z, α H * p ^ H.card := hsum_z
        _ ≤ ∑ z ∈ Γ.toFinset, κ * Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_z
        _ = κ * ∑ z ∈ Γ.toFinset, Real.exp (-((((Γ'.map (torusDist z)).foldr min n : ℕ) : ℝ)) / ((R + 2 : ℕ) : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ κ * skelExpDist n (R + 2) a a' := mul_le_mul_of_nonneg_left hlist_ge hκ_pos.le
    -- Combine hint_le, hdisj_sum, h𝒜_sum, and hskel_cmp!
    obtain ⟨hcmp1, hcmp2⟩ := hskel_cmp n hn4 a a' hUa hUa'
    have hcomb : ∫ ω, E2.indicator f (ω, (a, a')) ∂μ + 1 ≤
        Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t) := by
      calc ∫ ω, E2.indicator f (ω, (a, a')) ∂μ + 1
          ≤ Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) * Real.exp (∑ H ∈ 𝒜, α H * p ^ H.card) :=
            hint_le.trans (mul_le_mul_of_nonneg_left hdisj_sum (Real.exp_pos _).le)
        _ ≤ Real.exp (κ * (skelOccEncounter n R a a' : ℝ)) * Real.exp (κ * skelExpDist n (R + 2) a a') :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h𝒜_sum) (Real.exp_pos _).le
        _ = Real.exp (κ * (skelOccEncounter n R a a' : ℝ) + κ * skelExpDist n (R + 2) a a') :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t) := by
            refine Real.exp_le_exp.2 ?_
            have h2κKR : 2 * κ * K_R = θ₀ := by dsimp only [κ]; field_simp
            have hsum_cmp : κ * (skelOccEncounter n R a a' : ℝ) + κ * skelExpDist n (R + 2) a a' ≤
                (2 * κ * K_R) * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t := by
              nlinarith only [hκ_pos, hcmp1, hcmp2]
            rwa [h2κKR] at hsum_cmp
    linarith
  -- Integrate over (a, a') ∂ν2 using integral_mono_ae and apply hskel_exc!
  have hae_pair : ∀ᵐ q ∂ν2,
      (∀ j ℓ k, q.1.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ j ℓ k, q.2.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_skelMeasure_in_Icc n)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_skelMeasure_in_Icc n))
  have hint_skel : Integrable (fun q : SkelAux n × SkelAux n =>
      Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t) - 1) ν2 := by
    have hmeas_sum : Measurable (fun q : SkelAux n × SkelAux n =>
        ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t) :=
      Finset.measurable_sum _ fun t _ => measurable_skelDecay n (3 * (R + 2 : ℝ)) t
    refine Integrable.of_bound (((measurable_const.mul hmeas_sum).exp).sub measurable_const).aestronglyMeasurable
      (Real.exp (θ₀ * ((n / 2 + 1 : ℕ) : ℝ))) (Eventually.of_forall fun q => ?_)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t :=
      Finset.sum_nonneg fun t _ => (Real.exp_pos _).le
    have hsum_le : ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t ≤ (n / 2 + 1 : ℕ) := by
      calc ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t
          ≤ ∑ _t ∈ Finset.range (n / 2 + 1), (1 : ℝ) := Finset.sum_le_sum fun t _ => by
            unfold skelDecay; rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) (by linarith)
        _ = (n / 2 + 1 : ℕ) := by simp
    have hnn : 0 ≤ Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t) - 1 := by
      linarith [Real.add_one_le_exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t),
        mul_nonneg hθ0_pos.le hsum_nn]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hexp_le : Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t) ≤
        Real.exp (θ₀ * ((n / 2 + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum_le hθ0_pos.le)
    linarith
  have houter_le : ∫ q, (∫ ω, E2.indicator f (ω, q) ∂μ) ∂ν2 ≤
      ∫ q, (Real.exp (θ₀ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) q.1 q.2 t) - 1) ∂ν2 := by
    refine integral_mono_ae (hind_int.integral_prod_right) hint_skel ?_
    filter_upwards [hae_pair] with q ⟨hq1, hq2⟩
    exact hinner_bound q.1 q.2 hq1 hq2
  exact houter_le.trans (hskel_exc n hn4 θ₀ hθ0_pos le_rfl)

/-- **Proposition 3.1 (Paper Statement)**: Closed winding-one good cycles on `(ℤ / nℤ)³` with
unconditional rejection bound `δ_rej` and `O(1 / n)` exponential encounter excess.
Wraps `prop_3_1` by returning `none` outside the full-measure event `{a | ∀ j ℓ k, a.2 j ℓ k ∈ [-1, 1]}`
and hiding the internal auxiliary space `SkelAux n` behind an existential probability space `(Σ, ν)`. -/
theorem prop_3_1_closed_routes_proof (R : ℕ) (hR : 1 ≤ R) (δ_rej : ℝ)
    (hδ0 : 0 < δ_rej) (hδ1 : δ_rej < 1) :
    ∃ (p₀ κ C : ℝ) (n₀ : ℕ), 0 < p₀ ∧ 0 < κ ∧ 0 ≤ C ∧ 40 * (R + 2) ≤ n₀ ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        ∃ (Aux : Type) (_ : MeasurableSpace Aux) (ν : Measure Aux)
          (route : Finset (Lorus n) → Aux → Option (List (Lorus n))),
          IsProbabilityMeasure ν ∧
          (∀ D, Measurable (route D)) ∧
          (∀ D σ γ, route D σ = some γ → IsGoodWindingCycle D γ) ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
            (D : Ω → Finset (Lorus n)), Measurable D →
            ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
              (μ.prod ν).real {x | route (D x.1) x.2 = none} ≤ δ_rej ∧
              ∫ x in {x : Ω × (Aux × Aux) |
                  (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome},
                (Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
                  | some γ, some γ' => encounterCount R γ γ'
                  | _, _ => 0 : ℕ) : ℝ)) - 1)
                ∂(μ.prod (ν.prod ν)) ≤ C / (n : ℝ) := by
  obtain ⟨p₀, κ, C, n₀, hp₀, hκ, hC, hn₀, hmain⟩ := prop_3_1.{0} R hR δ_rej hδ0 hδ1
  refine ⟨p₀, κ, C, n₀, hp₀, hκ, hC, hn₀, fun n _ hn => ?_⟩
  obtain ⟨route, hmeas, hgood, hprob⟩ := hmain n hn
  let Eok : Set (SkelAux n) := {a | ∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1}
  have hEok_meas : MeasurableSet Eok := by
    have : Eok = ⋂ j, ⋂ ℓ, ⋂ k, {a : SkelAux n | a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1} := by
      ext a; simp [Eok]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun ℓ => MeasurableSet.iInter fun k =>
      measurableSet_Icc.preimage (((measurable_pi_apply k).comp ((measurable_pi_apply ℓ).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  let route' : Finset (Lorus n) → SkelAux n → Option (List (Lorus n)) :=
    fun D a => if a ∈ Eok then route D a else none
  have : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
  refine ⟨SkelAux n, inferInstance, skelMeasure n, route', inferInstance, ?_, ?_, ?_⟩
  · intro D
    exact Measurable.ite hEok_meas (hmeas D) measurable_const
  · intro D a γ h
    dsimp only [route'] at h
    by_cases ha : a ∈ Eok
    · rw [ite_eq_left ha] at h; exact hgood D a γ ha h
    · rw [ite_eq_right ha] at h; cases h
  · intro Ω _ μ _ D hD p hp0 hpp₀ hbad
    obtain ⟨hrej, henc⟩ := hprob μ D hD p hp0 hpp₀ hbad
    have hae1 : ∀ᵐ x ∂(μ.prod (skelMeasure n)), x.2 ∈ Eok :=
      Measure.quasiMeasurePreserving_snd.ae (ae_skelMeasure_in_Icc n)
    have hset_eq : {x : Ω × SkelAux n | route' (D x.1) x.2 = none} =ᵐ[μ.prod (skelMeasure n)]
        {x : Ω × SkelAux n | route (D x.1) x.2 = none} := by
      filter_upwards [hae1] with x hx
      exact propext (by simp [route', hx])
    have hrej' : (μ.prod (skelMeasure n)).real {x | route' (D x.1) x.2 = none} ≤ δ_rej := by
      rw [Measure.real, measure_congr hset_eq]
      exact hrej
    let ν2 := (skelMeasure n).prod (skelMeasure n)
    have hae2 : ∀ᵐ x ∂(μ.prod ν2), x.2.1 ∈ Eok ∧ x.2.2 ∈ Eok := by
      have h1 : ∀ᵐ q ∂ν2, q.1 ∈ Eok ∧ q.2 ∈ Eok :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_skelMeasure_in_Icc n)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_skelMeasure_in_Icc n))
      exact Measure.quasiMeasurePreserving_snd.ae h1
    have hE2_eq : {x : Ω × (SkelAux n × SkelAux n) |
          (route' (D x.1) x.2.1).isSome ∧ (route' (D x.1) x.2.2).isSome} =ᵐ[μ.prod ν2]
        {x : Ω × (SkelAux n × SkelAux n) |
          (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome} := by
      filter_upwards [hae2] with x ⟨hx1, hx2⟩
      exact propext (by simp [route', hx1, hx2])
    have hroute_joint_meas : ∀ (proj : (SkelAux n × SkelAux n) → SkelAux n), Measurable proj →
        Measurable (fun x : Ω × (SkelAux n × SkelAux n) => route (D x.1) (proj x.2)) := by
      intro proj hproj s _
      have heq : ((fun x : Ω × (SkelAux n × SkelAux n) => route (D x.1) (proj x.2)) ⁻¹' s) =
          ⋃ D0 : Finset (Lorus n),
            ({ω | D ω = D0} ×ˢ ((fun q : SkelAux n × SkelAux n => route D0 (proj q)) ⁻¹' s)) := by
        ext ⟨ω, q⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨D ω, rfl, h⟩, fun ⟨D0, hD0, h⟩ => hD0 ▸ h⟩
      rw [heq]
      exact MeasurableSet.iUnion fun D0 =>
        (hD (MeasurableSet.singleton D0)).prod
          (((hmeas D0).comp hproj) MeasurableSpace.measurableSet_top)
    have hE2_meas : MeasurableSet {x : Ω × (SkelAux n × SkelAux n) |
        (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome} :=
      ((hroute_joint_meas Prod.fst measurable_fst)
        (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome})).inter
      ((hroute_joint_meas Prod.snd measurable_snd)
        (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome}))
    have hint_eq : ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
            (route' (D x.1) x.2.1).isSome ∧ (route' (D x.1) x.2.2).isSome},
          (Real.exp (κ * ((match route' (D x.1) x.2.1, route' (D x.1) x.2.2 with
            | some π, some π' => encounterCount R π π'
            | _, _ => 0 : ℕ) : ℝ)) - 1) ∂(μ.prod ν2) =
        ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
            (route (D x.1) x.2.1).isSome ∧ (route (D x.1) x.2.2).isSome},
          (Real.exp (κ * ((match route (D x.1) x.2.1, route (D x.1) x.2.2 with
            | some π, some π' => encounterCount R π π'
            | _, _ => 0 : ℕ) : ℝ)) - 1) ∂(μ.prod ν2) := by
      rw [setIntegral_congr_set hE2_eq]
      refine setIntegral_congr_ae hE2_meas ?_
      filter_upwards [hae2] with x ⟨hx1, hx2⟩ _
      simp [route', hx1, hx2]
    exact ⟨hrej', hint_eq.le.trans henc⟩

end BoseSuperfluid.Routes
