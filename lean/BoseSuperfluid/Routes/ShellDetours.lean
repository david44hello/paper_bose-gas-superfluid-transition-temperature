-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Routes.Skeleton
public import BoseSuperfluid.Vendor.OAI.RoundBox
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.1, Step 2: Exterior-shell detours and exact unit-winding cycle extraction

Using Timár's exterior-boundary connectivity theorem (already proved in
`BoseSuperfluid.Vendor.OAI.RoundBox`), defines range-`a` connectivity on `ℒ_n`, the rejection rule
(a)–(b), exterior-shell detour replacement of the lifted skeleton, nondecreasing original-index
monotonicity, and loop erasure producing a simple nearest-neighbor oriented good cycle `π` of
exact winding vector `(1, 0, 0)` whose vertices lie inside `Γ` and exterior shells of visited
`*`-components of `𝒟`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace BoseSuperfluid.Routes

/-- Two vertices of `ℒ_n` are range-`a` adjacent if distinct and at periodic `ℓ_∞` distance `≤ a`. -/
def torusRangeAdj {n : ℕ} [NeZero n] (a : ℕ) (x y : Lorus n) : Prop :=
  x ≠ y ∧ torusDist x y ≤ a

/-- A finite subset `F ⊆ ℒ_n` is range-`a` connected if it is nonempty and any two elements are
joined by a range-`a` path inside `F`. -/
def IsTorusRangeConnected {n : ℕ} [NeZero n] (a : ℕ) (F : Finset (Lorus n)) : Prop :=
  F.Nonempty ∧ ∀ x ∈ F, ∀ y ∈ F,
    Relation.ReflTransGen (fun u v => u ∈ F ∧ v ∈ F ∧ torusRangeAdj a u v) x y

/-- Range-`a` component of a vertex `x ∈ D` inside a bad set `D ⊆ ℒ_n`. -/
def torusRangeComp {n : ℕ} [NeZero n] (a : ℕ) (D : Finset (Lorus n)) (x : Lorus n) :
    Finset (Lorus n) :=
  D.filter fun y =>
    Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ torusRangeAdj a u v) x y

/-- Periodic lift of a bad subset `D ⊆ ℒ_n` to `ℤ³`. -/
def liftedBad (n : ℕ) (D : Finset (Lorus n)) : Set (Fin 3 → ℤ) :=
  {v : Fin 3 → ℤ | projTorus n v ∈ D}

/-- Maximum allowed range-`r` component size `s = ⌊n / (20 * r)⌋` (`r = R + 2`). -/
def maxCompSize (R n : ℕ) : ℕ := n / (20 * (R + 2))

/-- Acceptance event for a single draw `(D, a)` at range parameter `R`:
(a) every range-`(R + 2)` component of `D` has size `< maxCompSize R n`, and
(b) the starting vertex `u_0` does not lie in `OAI.HardSphere.Lattice.fill C` for any finite
`*`-component `C` of `liftedBad n D`. -/
def Accepts {n : ℕ} [NeZero n] (R : ℕ) (D : Finset (Lorus n)) (a : SkelAux n) : Prop :=
  (∀ x ∈ D, (torusRangeComp (R + 2) D x).card < maxCompSize R n) ∧
  (∀ C : Finset (Fin 3 → ℤ),
    OAI.HardSphere.Lattice.starConnected (C : Set (Fin 3 → ℤ)) →
    (C : Set (Fin 3 → ℤ)) ⊆ liftedBad n D →
    (∀ c ∈ C, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ C) →
    nominalVertex n a 0 ∉ OAI.HardSphere.Lattice.fill C)

/-- Periodic distance from a set `F ⊆ ℒ_n` to a walk `W : List (Lorus n)`. -/
def setWalkDist {n : ℕ} [NeZero n] (F : Finset (Lorus n)) (W : List (Lorus n)) : ℕ :=
  (F.toList.flatMap fun x => W.map (torusDist x)).foldr min n

theorem torusDist_self {n : ℕ} [NeZero n] (x : Lorus n) : torusDist x x = 0 := by
  unfold torusDist; simp

theorem torusDist_comm {n : ℕ} [NeZero n] (x y : Lorus n) : torusDist x y = torusDist y x := by
  unfold torusDist
  congr 1; funext i; exact min_comm _ _

theorem torusDist_triangle {n : ℕ} [NeZero n] (x y z : Lorus n) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  unfold torusDist
  rw [Finset.sup_le_iff]
  intro i _
  have h1 : zmodDist (x i) (z i) ≤ zmodDist (x i) (y i) + zmodDist (y i) (z i) :=
    zmodDist_triangle (x i) (y i) (z i)
  have h2 : zmodDist (x i) (y i) ≤ Finset.univ.sup (fun j : Fin 3 => zmodDist (x j) (y j)) :=
    Finset.le_sup (f := fun j : Fin 3 => zmodDist (x j) (y j)) (Finset.mem_univ i)
  have h3 : zmodDist (y i) (z i) ≤ Finset.univ.sup (fun j : Fin 3 => zmodDist (y j) (z j)) :=
    Finset.le_sup (f := fun j : Fin 3 => zmodDist (y j) (z j)) (Finset.mem_univ i)
  exact h1.trans (Nat.add_le_add h2 h3)

theorem torusDist_projTorus_le {n : ℕ} [NeZero n] {u v : Fin 3 → ℤ} {k : ℕ}
    (h : ∀ i : Fin 3, |u i - v i| ≤ (k : ℤ)) :
    torusDist (projTorus n u) (projTorus n v) ≤ k := by
  unfold torusDist
  rw [Finset.sup_le_iff]
  intro i _
  have hi := zmodDist_int_le (n := n) (u i) (v i)
  have hi' := h i
  rw [abs_le] at hi'
  have habs : (u i - v i).natAbs ≤ k := by omega
  exact hi.trans habs

theorem card_torusBall_le {n : ℕ} [NeZero n] (x : Lorus n) (r : ℕ) :
    ((Finset.univ : Finset (Lorus n)).filter fun y => torusDist x y ≤ r).card ≤ (2 * r + 1) ^ 3 := by
  let S : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hsub : ((Finset.univ : Finset (Lorus n)).filter fun y => torusDist x y ≤ r) ⊆
      S.image (fun s : Fin 3 → ℤ => fun i : Fin 3 => x i - (s i : ZMod n)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hex : ∀ i : Fin 3, ∃ s : ℤ, s.natAbs = zmodDist (x i) (y i) ∧ x i - y i = (s : ZMod n) :=
      fun i => zmodDist_exists_int (x i) (y i)
    choose s hs_abs hs_mod using hex
    refine Finset.mem_image.2 ⟨s, ?_, ?_⟩
    · simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hdi : zmodDist (x i) (y i) ≤ r := (zmodDist_le_torusDist x y i).trans hy
      have := hs_abs i
      omega
    · funext i
      rw [← hs_mod i]; ring
  calc ((Finset.univ : Finset (Lorus n)).filter fun y => torusDist x y ≤ r).card
      ≤ (S.image _).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = (2 * r + 1) ^ 3 := by
        simp only [S, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
        have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
        rw [h]; ring

theorem torusRangeAdj_symm {n : ℕ} [NeZero n] {a : ℕ} {x y : Lorus n}
    (h : torusRangeAdj a x y) : torusRangeAdj a y x :=
  ⟨h.1.symm, by rw [torusDist_comm]; exact h.2⟩

theorem torusRangeComp_symm_reach {n : ℕ} [NeZero n] {a : ℕ} {D : Finset (Lorus n)} {x y : Lorus n}
    (h : Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ torusRangeAdj a u v) x y) :
    Relation.ReflTransGen (fun u v => u ∈ D ∧ v ∈ D ∧ torusRangeAdj a u v) y x := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl => exact .refl
  | single h => exact .single ⟨h.2.1, h.1, torusRangeAdj_symm h.2.2⟩
  | trans _ _ ih1 ih2 => exact ih2.trans ih1

theorem torusRangeComp_eq_of_mem {n : ℕ} [NeZero n] {a : ℕ} {D : Finset (Lorus n)} {x y : Lorus n}
    (hy : y ∈ torusRangeComp a D x) :
    torusRangeComp a D y = torusRangeComp a D x := by
  simp only [torusRangeComp, Finset.mem_filter] at hy
  ext z
  simp only [torusRangeComp, Finset.mem_filter]
  exact ⟨fun hz => ⟨hz.1, hy.2.trans hz.2⟩, fun hz => ⟨hz.1, (torusRangeComp_symm_reach hy.2).trans hz.2⟩⟩

theorem mem_torusRangeComp_self {n : ℕ} [NeZero n] {a : ℕ} {D : Finset (Lorus n)} {x : Lorus n}
    (hx : x ∈ D) : x ∈ torusRangeComp a D x :=
  Finset.mem_filter.2 ⟨hx, .refl⟩

theorem starStep_iff_le {x y : OAI.HardSphere.Lattice.Vertex} :
    OAI.HardSphere.Lattice.starStep x y ↔ x ≠ y ∧ ∀ i : Fin 3, |x i - y i| ≤ 1 := Iff.rfl

theorem exists_starConnected_card_eq {F : Finset OAI.HardSphere.Lattice.Vertex}
    (hF : OAI.HardSphere.Lattice.starConnected (F : Set OAI.HardSphere.Lattice.Vertex))
    {v : OAI.HardSphere.Lattice.Vertex} (hv : v ∈ F) {k : ℕ} (hk1 : 1 ≤ k) (hkF : k ≤ F.card) :
    ∃ F0 : Finset OAI.HardSphere.Lattice.Vertex,
      F0 ⊆ F ∧ v ∈ F0 ∧ OAI.HardSphere.Lattice.starConnected (F0 : Set OAI.HardSphere.Lattice.Vertex) ∧
      F0.card = k := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨{v}, Finset.singleton_subset_iff.2 hv, Finset.mem_singleton_self v, ?_, Finset.card_singleton v⟩
    intro x hx y hy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    subst hx; subst hy; exact .refl
  | succ m hm ih =>
    obtain ⟨F0, hF0_sub, hv0, hF0_conn, hF0_card⟩ := ih (by omega)
    have hne : (F \ F0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : F ⊆ F0 := Finset.sdiff_eq_empty_iff_subset.1 hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_sdiff] at hw
    have hreach : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F : Set _) v w :=
      hF v hv w hw.1
    -- Find first step along hreach that exits F0
    have hexit : ∀ {a b : OAI.HardSphere.Lattice.Vertex},
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F : Set _) a b →
        a ∈ F0 → b ∉ F0 →
        ∃ u z, u ∈ F0 ∧ z ∈ F ∧ z ∉ F0 ∧ OAI.HardSphere.Lattice.starStep u z := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact absurd ha hb
      | @head x y hxy _ ihr =>
        intro hx hb
        by_cases hy : y ∈ F0
        · exact ihr hy hb
        · exact ⟨x, y, hx, hxy.2.1, hy, hxy.2.2⟩
    obtain ⟨u, z, hu0, hzF, hznot0, huz⟩ := hexit hreach hv0 hw.2
    refine ⟨insert z F0, Finset.insert_subset_iff.2 ⟨hzF, hF0_sub⟩, Finset.mem_insert_of_mem hv0, ?_, ?_⟩
    · intro x hx y hy
      have hmono : ∀ a b, OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F0 : Set _) a b →
          OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep ((insert z F0 : Finset _) : Set _) a b :=
        fun a b hr => OAI.HardSphere.Lattice.withinReach_mono
          (by intro p hp; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hp)) hr
      have hzu : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
          ((insert z F0 : Finset _) : Set _) z u :=
        .single ⟨Finset.mem_insert_self z F0, Finset.mem_insert_of_mem hu0,
          OAI.HardSphere.Lattice.starStep_symm huz⟩
      have huz' : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
          ((insert z F0 : Finset _) : Set _) u z :=
        .single ⟨Finset.mem_insert_of_mem hu0, Finset.mem_insert_self z F0, huz⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact .refl
      · exact hzu.trans (hmono u y (hF0_conn u hu0 y hy))
      · exact (hmono x u (hF0_conn x hx u hu0)).trans huz'
      · exact hmono x y (hF0_conn x hx y hy)
    · rw [Finset.card_insert_of_notMem hznot0, hF0_card]

theorem starConnected_coord_bound {F : Finset OAI.HardSphere.Lattice.Vertex}
    (hF : OAI.HardSphere.Lattice.starConnected (F : Set OAI.HardSphere.Lattice.Vertex))
    {v w : OAI.HardSphere.Lattice.Vertex} (hv : v ∈ F) (hw : w ∈ F) :
    ∀ i : Fin 3, |w i - v i| < (F.card : ℤ) := by
  -- Define nested balls B k = {u ∈ F | ∀ i, |u i - v i| ≤ k}
  let B : ℕ → Finset OAI.HardSphere.Lattice.Vertex :=
    fun k => F.filter fun u => ∀ i : Fin 3, |u i - v i| ≤ (k : ℤ)
  have hB0 : v ∈ B 0 := by simp [B, hv]
  have hB_mono : ∀ k, B k ⊆ B (k + 1) := by
    intro k u hu
    simp only [B, Finset.mem_filter] at hu ⊢
    exact ⟨hu.1, fun i => by have := hu.2 i; omega⟩
  have hB_grow : ∀ k, B k ≠ F → (B k).card < (B (k + 1)).card := by
    intro k hne
    have hsub : B k ⊆ F := Finset.filter_subset _ F
    have hdiff : (F \ B k).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.1 hemp))
    obtain ⟨z, hz⟩ := hdiff
    rw [Finset.mem_sdiff] at hz
    have hreach := hF v hv z hz.1
    have hexit : ∀ {a b : OAI.HardSphere.Lattice.Vertex},
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F : Set _) a b →
        a ∈ B k → b ∉ B k →
        ∃ u y, u ∈ B k ∧ y ∈ F ∧ y ∉ B k ∧ OAI.HardSphere.Lattice.starStep u y := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact absurd ha hb
      | @head x y hxy _ ihr =>
        intro hx hb
        by_cases hy : y ∈ B k
        · exact ihr hy hb
        · exact ⟨x, y, hx, hxy.2.1, hy, hxy.2.2⟩
    have hsub0 : ∀ m, B 0 ⊆ B m := by
      intro m; induction m with
      | zero => exact Subset.rfl
      | succ m ihm => exact ihm.trans (hB_mono m)
    obtain ⟨u, y, hu, hyF, hynot, huy⟩ := hexit hreach (hsub0 k hB0) hz.2
    have hy1 : y ∈ B (k + 1) := by
      simp only [B, Finset.mem_filter] at hu ⊢
      refine ⟨hyF, fun i => ?_⟩
      have h1 := hu.2 i
      have h2 := huy.2 i
      rw [abs_le] at h1 h2 ⊢
      push_cast; omega
    exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (hB_mono k) |>.2 ⟨y, hy1, hynot⟩)
  have hB_card_ge : ∀ k, B k = F ∨ k + 1 ≤ (B k).card := by
    intro k
    induction k with
    | zero =>
      right
      exact Finset.card_pos.2 ⟨v, hB0⟩
    | succ k ih =>
      rcases ih with heq | hle
      · left
        exact Finset.Subset.antisymm (Finset.filter_subset _ F) (heq ▸ hB_mono k)
      · by_cases heq : B k = F
        · left; exact Finset.Subset.antisymm (Finset.filter_subset _ F) (heq ▸ hB_mono k)
        · right
          have hlt := hB_grow k heq
          omega
  have hBall : B (F.card - 1) = F := by
    rcases hB_card_ge (F.card - 1) with heq | hle
    · exact heq
    · have hleF : (B (F.card - 1)).card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ F)
      have hpos : 0 < F.card := Finset.card_pos.2 ⟨v, hv⟩
      have hcard_eq : (B (F.card - 1)).card = F.card := by omega
      exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
  have hwB : w ∈ B (F.card - 1) := hBall.symm ▸ hw
  simp only [B, Finset.mem_filter] at hwB
  intro i
  have hpos : 0 < F.card := Finset.card_pos.2 ⟨v, hv⟩
  have := hwB.2 i
  omega

/-- Every lifted `*`-component of `liftedBad n D` is finite of size `< maxCompSize R n` when
condition (a) of `Accepts` holds. -/
theorem starComp_spec {n : ℕ} [NeZero n] {R : ℕ} (hR : 1 ≤ R) (hn : 40 * (R + 2) ≤ n)
    {D : Finset (Lorus n)} (haccA : ∀ x ∈ D, (torusRangeComp (R + 2) D x).card < maxCompSize R n)
    {v : OAI.HardSphere.Lattice.Vertex} (hv : v ∈ liftedBad n D) :
    ∃ C : Finset OAI.HardSphere.Lattice.Vertex,
      v ∈ C ∧
      OAI.HardSphere.Lattice.starConnected (C : Set OAI.HardSphere.Lattice.Vertex) ∧
      (C : Set OAI.HardSphere.Lattice.Vertex) ⊆ liftedBad n D ∧
      (∀ c ∈ C, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ C) ∧
      C.card < maxCompSize R n ∧
      (∀ w ∈ C, ∀ i : Fin 3, |w i - v i| < (maxCompSize R n : ℤ)) ∧
      C.image (projTorus n) ⊆ torusRangeComp (R + 2) D (projTorus n v) := by
  set s := maxCompSize R n
  have hs_pos : 2 ≤ s := by
    dsimp only [s, maxCompSize]
    exact Nat.le_div_iff_mul_le (by omega) |>.2 (by omega)
  have h2s_lt_n : 2 * s < n := by
    dsimp only [s, maxCompSize]
    have hdiv : n / (20 * (R + 2)) * (20 * (R + 2)) ≤ n := Nat.div_mul_le_self n (20 * (R + 2))
    have h60 : 60 * (n / (20 * (R + 2))) ≤ n := by nlinarith
    omega
  -- Helper: any finite *-connected subset F ⊆ liftedBad n D containing v has F.card < s
  have hfin_lt : ∀ F : Finset OAI.HardSphere.Lattice.Vertex,
      v ∈ F →
      OAI.HardSphere.Lattice.starConnected (F : Set _) →
      (F : Set _) ⊆ liftedBad n D →
      F.card < s := by
    intro F hvF hFconn hFbad
    by_contra hge
    push Not at hge
    obtain ⟨F0, hF0_sub, hv0, hF0_conn, hF0_card⟩ :=
      exists_starConnected_card_eq hFconn hvF (by omega) hge
    have hF0_bad : (F0 : Set _) ⊆ liftedBad n D := (Finset.coe_subset.2 hF0_sub).trans hFbad
    -- projTorus n is injective on F0
    have hinj : Set.InjOn (projTorus n) (F0 : Set _) := by
      intro x hx y hy heq
      funext i
      have hxv := starConnected_coord_bound hF0_conn hv0 hx i
      have hyv := starConnected_coord_bound hF0_conn hv0 hy i
      rw [hF0_card, abs_lt] at hxv hyv
      have hlt_n : -(n : ℤ) < x i - y i ∧ x i - y i < (n : ℤ) := by omega
      have hmod : ((x i - y i : ℤ) : ZMod n) = 0 := by
        have := congrFun heq i
        simp only [projTorus] at this
        push_cast; exact sub_eq_zero.2 this
      have hdvd : (n : ℤ) ∣ (x i - y i) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod
      obtain ⟨k, hk⟩ := hdvd
      have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
      have hk_lo : -1 < k := by nlinarith
      have hk_hi : k < 1 := by nlinarith
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    -- Every u ∈ F0 maps into torusRangeComp (R + 2) D (projTorus n v)
    have hreach_proj : ∀ a b,
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F0 : Set _) a b →
        Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ torusRangeAdj (R + 2) x y)
          (projTorus n a) (projTorus n b) := by
      intro a b hr
      induction hr using Relation.ReflTransGen.trans_induction_on with
      | refl => exact .refl
      | single h =>
        refine .single ⟨hF0_bad h.1, hF0_bad h.2.1, ?_, ?_⟩
        · intro heq; exact h.2.2.1 (hinj h.1 h.2.1 heq)
        · exact (torusDist_projTorus_le (k := 1) fun i => by simpa using h.2.2.2 i).trans (by omega)
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    have himg_sub : F0.image (projTorus n) ⊆ torusRangeComp (R + 2) D (projTorus n v) := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      exact Finset.mem_filter.2 ⟨hF0_bad hu, hreach_proj v u (hF0_conn v hv0 u hu)⟩
    have hcard_le : s ≤ (torusRangeComp (R + 2) D (projTorus n v)).card := by
      calc s = F0.card := hF0_card.symm
        _ = (F0.image (projTorus n)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (torusRangeComp (R + 2) D (projTorus n v)).card := Finset.card_le_card himg_sub
    have hlt := haccA (projTorus n v) hv
    omega
  -- Every vertex reachable in liftedBad n D by starStep from v lies in box of radius s around v
  have hbox_reach : ∀ w, OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
      (liftedBad n D) v w → ∀ i : Fin 3, |w i - v i| < (s : ℤ) := by
    intro w hr
    have hex_fin : ∀ a, a ∈ liftedBad n D →
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (liftedBad n D) a w →
        ∃ F : Finset OAI.HardSphere.Lattice.Vertex,
          a ∈ F ∧ w ∈ F ∧
          OAI.HardSphere.Lattice.starConnected (F : Set _) ∧
          (F : Set _) ⊆ liftedBad n D := by
      intro a ha hr'
      induction hr' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        refine ⟨{w}, Finset.mem_singleton_self w, Finset.mem_singleton_self w, ?_, ?_⟩
        · intro x hx y hy
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
          subst hx; subst hy; exact .refl
        · intro x hx
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
          subst hx; exact ha
      | @head a b hab hbw ih =>
        obtain ⟨F, hbF, hwF, hFconn, hFbad⟩ := ih hab.2.1
        refine ⟨insert a F, Finset.mem_insert_self a F, Finset.mem_insert_of_mem hwF, ?_, ?_⟩
        · intro x hx y hy
          have hmono : ∀ p q, OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (F : Set _) p q →
              OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep ((insert a F : Finset _) : Set _) p q :=
            fun p q h => OAI.HardSphere.Lattice.withinReach_mono
              (by intro z hz; exact Finset.mem_coe.2 (Finset.mem_insert_of_mem hz)) h
          have hab' : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
              ((insert a F : Finset _) : Set _) a b :=
            .single ⟨Finset.mem_insert_self a F, Finset.mem_insert_of_mem hbF, hab.2.2⟩
          have hba' : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep
              ((insert a F : Finset _) : Set _) b a :=
            .single ⟨Finset.mem_insert_of_mem hbF, Finset.mem_insert_self a F,
              OAI.HardSphere.Lattice.starStep_symm hab.2.2⟩
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact .refl
          · exact hab'.trans (hmono b y (hFconn b hbF y hy))
          · exact (hmono x b (hFconn x hx b hbF)).trans hba'
          · exact hmono x y (hFconn x hx y hy)
        · intro x hx
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with rfl | hx
          · exact hab.1
          · exact hFbad hx
    obtain ⟨F, hvF, hwF, hFconn, hFbad⟩ := hex_fin v hv hr
    intro i
    have h1 := starConnected_coord_bound hFconn hvF hwF i
    have h2 := hfin_lt F hvF hFconn hFbad
    omega
  -- Define C as the filter of the finite box around v
  let Box : Finset OAI.HardSphere.Lattice.Vertex :=
    Fintype.piFinset fun i : Fin 3 => Finset.Icc (v i - (s : ℤ)) (v i + (s : ℤ))
  let C : Finset OAI.HardSphere.Lattice.Vertex :=
    Box.filter fun w => OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (liftedBad n D) v w
  have hmemC : ∀ w, w ∈ C ↔
      OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (liftedBad n D) v w := by
    intro w
    simp only [C, Finset.mem_filter]
    refine ⟨And.right, fun hr => ⟨?_, hr⟩⟩
    simp only [Box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := hbox_reach w hr i
    rw [abs_lt] at this; omega
  have hvC : v ∈ C := (hmemC v).2 .refl
  have hCbad : (C : Set _) ⊆ liftedBad n D := by
    intro w hw
    exact OAI.HardSphere.Lattice.withinReach_end hv ((hmemC w).1 hw)
  have hCmax : ∀ c ∈ C, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ C := by
    intro c hc x hx hcx
    exact (hmemC x).2 (((hmemC c).1 hc).tail ⟨hCbad hc, hx, hcx⟩)
  have hCconn : OAI.HardSphere.Lattice.starConnected (C : Set _) := by
    intro x hx y hy
    have hrx := (hmemC x).1 hx
    have hry := (hmemC y).1 hy
    have hinv : ∀ u, OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (liftedBad n D) v u →
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (C : Set _) v u := by
      intro u hu
      exact OAI.HardSphere.Lattice.withinReach_invariant
        (fun a ha b hb hab => hCmax a ha b hb hab) hvC hu
    exact (OAI.HardSphere.Lattice.withinReach_symm
      (fun _ _ => OAI.HardSphere.Lattice.starStep_symm) (hinv x hrx)).trans (hinv y hry)
  have hCcard : C.card < s := hfin_lt C hvC hCconn hCbad
  have hCcoord : ∀ w ∈ C, ∀ i : Fin 3, |w i - v i| < (s : ℤ) :=
    fun w hw => hbox_reach w ((hmemC w).1 hw)
  have hCimg : C.image (projTorus n) ⊆ torusRangeComp (R + 2) D (projTorus n v) := by
    have hreach_C : ∀ a b,
        OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (C : Set _) a b →
        Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ torusRangeAdj (R + 2) x y)
          (projTorus n a) (projTorus n b) := by
      intro a b hr
      induction hr using Relation.ReflTransGen.trans_induction_on with
      | refl => exact .refl
      | @single u w h =>
        by_cases heq : projTorus n u = projTorus n w
        · rw [heq]
        · refine .single ⟨hCbad h.1, hCbad h.2.1, heq, ?_⟩
          exact (torusDist_projTorus_le (k := 1) fun i => by simpa using h.2.2.2 i).trans (by omega)
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_filter.2 ⟨hCbad hu, hreach_C v u (hCconn v hvC u hu)⟩
  exact ⟨C, hvC, hCconn, hCbad, hCmax, hCcard, hCcoord, hCimg⟩

/-- Translation by `-n e₁` preserves `liftedBad n D`, `starConnected`, maximality, and `exterior`. -/
theorem exterior_of_shift_n {n : ℕ} (C : Finset OAI.HardSphere.Lattice.Vertex)
    (v : OAI.HardSphere.Lattice.Vertex) :
    let sh : OAI.HardSphere.Lattice.Vertex → OAI.HardSphere.Lattice.Vertex :=
      fun x i => x i - if i = 0 then (n : ℤ) else 0
    sh v ∈ OAI.HardSphere.Lattice.exterior (C.image sh) →
    v ∈ OAI.HardSphere.Lattice.exterior C := by
  intro sh hsh
  let shInv : OAI.HardSphere.Lattice.Vertex → OAI.HardSphere.Lattice.Vertex :=
    fun x i => x i + if i = 0 then (n : ℤ) else 0
  have hleft : ∀ x, shInv (sh x) = x := fun x => by funext i; dsimp [sh, shInv]; split_ifs <;> ring
  have hright : ∀ x, sh (shInv x) = x := fun x => by funext i; dsimp [sh, shInv]; split_ifs <;> ring
  have hshInv_inj : Function.Injective shInv := fun x y h => by
    have := congrArg sh h; rwa [hright, hright] at this
  have hmem_iff : ∀ x, x ∈ C ↔ sh x ∈ C.image sh := by
    intro x
    constructor
    · exact fun hx => Finset.mem_image_of_mem sh hx
    · intro hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
      have : y = x := by have := congrArg shInv hyx; rwa [hleft, hleft] at this
      exact this ▸ hy
  have hnn : ∀ x y, OAI.HardSphere.Lattice.nearestStep x y →
      OAI.HardSphere.Lattice.nearestStep (shInv x) (shInv y) := by
    intro x y ⟨i, hi, hrest⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · dsimp [shInv]; split_ifs <;> simpa [sub_eq_add_neg, add_sub_add_right_eq_sub] using hi
    · dsimp [shInv]; rw [hrest j hj]
  have hshift_reach : ∀ a b, OAI.HardSphere.Lattice.avoidingReach (C.image sh) a b →
      OAI.HardSphere.Lattice.avoidingReach C (shInv a) (shInv b) := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl => exact .refl
    | @single u w h =>
      refine .single ⟨?_, ?_, hnn _ _ h.2.2⟩
      · intro hm; exact h.1 (by have h1 := (hmem_iff (shInv u)).1 hm; rwa [hright u] at h1)
      · intro hm; exact h.2.1 (by have h1 := (hmem_iff (shInv w)).1 hm; rwa [hright w] at h1)
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨fun hvC => hsh.1 ((hmem_iff v).1 hvC), ?_⟩
  have hinf := hsh.2.image hshInv_inj.injOn
  refine hinf.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have hr := hshift_reach (sh v) y hy
  rwa [hleft] at hr

/-- Unit-winding walk in a set `S ⊆ ℤ³`: length ≥ 2, all vertices in `S`, nearest-neighbor chain,
and endpoint shift `v_last - v_first = n e₁`. -/
def IsUnitWindingWalk (n : ℕ) (S : Set OAI.HardSphere.Lattice.Vertex)
    (q : List OAI.HardSphere.Lattice.Vertex) : Prop :=
  2 ≤ q.length ∧
  (∀ v ∈ q, v ∈ S) ∧
  q.IsChain intNearest ∧
  (∀ hne : q ≠ [], q.getLast hne = fun i => q.head hne i + if i = 0 then (n : ℤ) else 0)

theorem intNearest_iff_nearestStep {x y : OAI.HardSphere.Lattice.Vertex} :
    intNearest x y ↔ OAI.HardSphere.Lattice.nearestStep x y := by
  constructor
  · rintro ⟨i, hi | hi, hrest⟩
    · refine ⟨i, ?_, fun j hj => (hrest j hj).symm⟩
      have : x i - y i = -1 := by omega
      rw [this]; norm_num
    · refine ⟨i, ?_, fun j hj => (hrest j hj).symm⟩
      have : x i - y i = 1 := by omega
      rw [this]; norm_num
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, ?_, fun j hj => (hrest j hj).symm⟩
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 hi with h | h
    · right; omega
    · left; omega

theorem intNearest_symm {x y : OAI.HardSphere.Lattice.Vertex} (h : intNearest x y) : intNearest y x :=
  intNearest_iff_nearestStep.2 (OAI.HardSphere.Lattice.nearestStep_symm (intNearest_iff_nearestStep.1 h))

theorem isChain_intNearest_reverse {q : List OAI.HardSphere.Lattice.Vertex}
    (hq : q.IsChain intNearest) : q.reverse.IsChain intNearest := by
  rw [List.isChain_reverse]
  exact hq.imp fun _ _ h => intNearest_symm h

theorem isChain_iff_getElem {α : Type*} {R : α → α → Prop} (L : List α) :
    L.IsChain R ↔ ∀ (k : ℕ) (hk : k + 1 < L.length), R (L[k]'(by omega)) (L[k + 1]'hk) := by
  exact List.isChain_iff_getElem

instance instMeasurableSpaceListVertex : MeasurableSpace (List (Fin 3 → ℤ)) := ⊤

theorem liftedSkeleton_getLast? (n : ℕ) (hn : 1 ≤ n) (a : SkelAux n) :
    (liftedSkeleton n a).getLast? = some (nominalVertex n a n) := by
  have href_last : ∀ x y : Fin 3 → ℤ, (refineStep x y).getLast? = some y := by
    intro x y; unfold refineStep
    by_cases h1 : y 1 ≠ x 1 <;> by_cases h2 : y 2 ≠ x 2
    · simp [h1, h2]
    · push Not at h2; simp [h1, h2]; ext c; fin_cases c <;> simp [h2]
    · push Not at h1; simp [h1, h2]
    · push Not at h1 h2; simp [h1, h2]; ext c; fin_cases c <;> simp [h1, h2]
  have hmap : liftedSkeleton n a = nominalVertex n a 0 :: ((List.range n).flatMap fun t =>
      refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))) := by
    unfold liftedSkeleton liftedSkeletonTagged
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  have hrange : List.range n = List.range (n - 1) ++ [n - 1] := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact List.range_succ
  rw [hmap, hrange, List.flatMap_append, List.flatMap_singleton, ← List.cons_append]
  have hne_ref : refineStep (nominalVertex n a (n - 1)) (nominalVertex n a ((n - 1) + 1)) ≠ [] := by
    unfold refineStep; simp
  rw [List.getLast?_append_of_ne_nil _ hne_ref, href_last, show (n - 1) + 1 = n by omega]

theorem measurable_liftedSkeleton (n : ℕ) :
    Measurable (fun a : SkelAux n => liftedSkeleton n a) := by
  have hnom : ∀ t : ℕ, Measurable (fun a : SkelAux n => nominalVertex n a t) := by
    intro t
    have hZ : ∀ j : Fin 2, Measurable (fun a : SkelAux n => skelZ n a.2 j (foldIdx n t)) := by
      intro j
      unfold skelZ skelVel
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul
        (Finset.measurable_sum _ fun ℓ _ => measurable_const.mul ?_)
      split_ifs with hlt
      · exact ((measurable_pi_apply (⟨(i - 1) / 2 ^ ℓ.val, hlt⟩ : Fin (n / 2 + 1))).comp
          ((measurable_pi_apply ℓ).comp ((measurable_pi_apply j).comp measurable_snd)))
      · exact measurable_const
    have h0 : Measurable (fun a : SkelAux n => nominalVertex n a t 0) := measurable_const
    have h1 : Measurable (fun a : SkelAux n => nominalVertex n a t 1) :=
      (Measurable.of_discrete (f := fun z : ZMod n => (z.val : ℤ))).comp
        ((measurable_pi_apply 0).comp measurable_fst) |>.add
        (Measurable.floor (hZ 0))
    have h2 : Measurable (fun a : SkelAux n => nominalVertex n a t 2) :=
      (Measurable.of_discrete (f := fun z : ZMod n => (z.val : ℤ))).comp
        ((measurable_pi_apply 1).comp measurable_fst) |>.add
        (Measurable.floor (hZ 1))
    -- Into Fin 3 → ℤ with discrete measurable space (since Fin 3 → ℤ has MeasurableSpace.pi = ⊤)
    refine measurable_pi_iff.2 fun c => ?_
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  -- Package all (n + 1) nominal vertices as a single measurable map into (Fin (n + 1) → Fin 3 → ℤ)
  have hall : Measurable (fun a : SkelAux n => fun t : Fin (n + 1) => nominalVertex n a t.val) :=
    measurable_pi_iff.2 fun t => hnom t.val
  let build : (Fin (n + 1) → Fin 3 → ℤ) → List (Fin 3 → ℤ) := fun f =>
    f ⟨0, Nat.zero_lt_succ n⟩ ::
      ((List.finRange n).flatMap fun t => refineStep (f t.castSucc) (f t.succ))
  have hmeas_build : Measurable build := Measurable.of_discrete
  have heq : (fun a : SkelAux n => liftedSkeleton n a) = build ∘ (fun a t => nominalVertex n a t.val) := by
    funext a
    unfold liftedSkeleton liftedSkeletonTagged build
    simp only [Function.comp_apply, List.map_cons, List.map_flatMap, List.map_map,
      Function.comp_def]
    congr 1
    rw [← List.map_coe_finRange_eq_range]
    simp only [List.flatMap_map, Fin.val_castSucc, Fin.val_succ]
    refine List.flatMap_congr fun t _ => ?_
    exact List.map_id _
  rw [heq]
  exact hmeas_build.comp hall

/-- A minimum-length unit-winding walk in `S` whose vertices avoid `liftedBad n D` and whose
torus-collisions differ only by `{0, ±n e₁}` projects to a valid `IsGoodWindingCycle D`. -/
theorem minWalk_isGoodWindingCycle {n : ℕ} [NeZero n] (D : Finset (Lorus n))
    (S : Set OAI.HardSphere.Lattice.Vertex)
    (hS_good : ∀ x ∈ S, x ∉ liftedBad n D)
    (hS_diff : ∀ x ∈ S, ∀ y ∈ S, projTorus n x = projTorus n y →
      (y = x) ∨
      (y = fun i => x i + if i = 0 then (n : ℤ) else 0) ∨
      (x = fun i => y i + if i = 0 then (n : ℤ) else 0))
    (q : List OAI.HardSphere.Lattice.Vertex)
    (hq : IsUnitWindingWalk n S q)
    (hq_min : ∀ q', IsUnitWindingWalk n S q' → q.length ≤ q'.length) :
    IsGoodWindingCycle D (q.dropLast.map (projTorus n)) := by
  obtain ⟨hq_ge2, hq_mem, hq_chain, hq_end⟩ := hq
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdrop_len : q.dropLast.length = q.length - 1 := List.length_dropLast
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hemp
    have h0 : (q.dropLast.map (projTorus n)).length = 0 := by rw [hemp]; rfl
    rw [List.length_map, hdrop_len] at h0; omega
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rw [List.length_map, hdrop_len] at hi hj
    simp only [List.getElem_map, List.getElem_dropLast] at heq
    suffices h_eq : i = j by exact Fin.ext h_eq
    suffices hlt : ∀ (a b : ℕ) (ha : a < q.length - 1) (hb : b < q.length - 1),
        a < b → projTorus n (q[a]'(by omega)) = projTorus n (q[b]'(by omega)) → False by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt i j hi hj h heq
      · exact hlt j i hj hi h heq.symm
    intro a b ha hb hab heq_ab
    have hxa : q[a]'(by omega) ∈ S := hq_mem _ (List.getElem_mem _)
    have hyb : q[b]'(by omega) ∈ S := hq_mem _ (List.getElem_mem _)
    rcases hS_diff _ hxa _ hyb heq_ab with hsame | hplus | hminus
    · let q' := q.take (a + 1) ++ q.drop (b + 1)
      have hq'_len : q'.length = q.length - (b - a) := by
        simp only [q', List.length_append, List.length_take, List.length_drop]; omega
      have hq'_walk : IsUnitWindingWalk n S q' := by
        refine ⟨by omega, ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_append.1 hv with h1 | h2
          · exact hq_mem v (List.mem_of_mem_take h1)
          · exact hq_mem v (List.mem_of_mem_drop h2)
        · rw [List.isChain_append]
          refine ⟨hq_chain.take (a + 1), hq_chain.drop (b + 1), ?_⟩
          intro x hx y hy
          have hx_eq : x = q[a]'(by omega) := by
            have hne1 : q.take (a + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.getLast?_eq_some_getLast hne1, Option.mem_def, Option.some.injEq] at hx
            rw [← hx, List.getLast_eq_getElem]
            simp only [List.length_take, List.getElem_take]
            congr 1; omega
          have hy_eq : y = q[b + 1]'(by omega) := by
            have hne2 : q.drop (b + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
            rw [List.head?_eq_some_head hne2, Option.mem_def, Option.some.injEq] at hy
            rw [← hy, List.head_eq_getElem]
            simp only [List.getElem_drop]
          rw [hx_eq, hy_eq, ← hsame]
          exact (List.isChain_iff_getElem.1 hq_chain) b (by omega)
        · intro hne'
          have hne1 : q.take (a + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          have hne2 : q.drop (b + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
          have hhead' : q'.head hne' = q.head hq_ne := by
            dsimp only [q']
            rw [List.head_append_of_ne_nil hne1, List.head_eq_getElem, List.head_eq_getElem,
              List.getElem_take]
          have hlast' : q'.getLast hne' = q.getLast hq_ne := by
            dsimp only [q']
            rw [List.getLast_append_of_ne_nil _ hne2, List.getLast_eq_getElem, List.getLast_eq_getElem]
            simp only [List.length_drop, List.getElem_drop]
            congr 1; omega
          rw [hhead', hlast']; exact hq_end hq_ne
      have := hq_min q' hq'_walk
      omega
    · let q' := (q.drop a).take (b - a + 1)
      have hq'_len : q'.length = b - a + 1 := by
        simp only [q', List.length_take, List.length_drop]; omega
      have hq'_walk : IsUnitWindingWalk n S q' := by
        refine ⟨by omega, ?_, (hq_chain.drop a).take (b - a + 1), ?_⟩
        · intro v hv; exact hq_mem v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
        · intro hne'
          have hhead' : q'.head hne' = q[a]'(by omega) := by
            rw [List.head_eq_getElem]; simp [q']
          have hlast' : q'.getLast hne' = q[b]'(by omega) := by
            rw [List.getLast_eq_getElem]
            simp only [q', List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
            congr 1; omega
          rw [hhead', hlast']; exact hplus
      have := hq_min q' hq'_walk
      omega
    · let q' := ((q.drop a).take (b - a + 1)).reverse
      have hq'_len : q'.length = b - a + 1 := by
        simp only [q', List.length_reverse, List.length_take, List.length_drop]; omega
      have hq'_walk : IsUnitWindingWalk n S q' := by
        refine ⟨by omega, ?_, isChain_intNearest_reverse ((hq_chain.drop a).take (b - a + 1)), ?_⟩
        · intro v hv
          rw [List.mem_reverse] at hv
          exact hq_mem v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
        · intro hne'
          have hne0 : (q.drop a).take (b - a + 1) ≠ [] := by
            intro hemp; apply hne'; simp [q', hemp]
          have hhead' : q'.head hne' = q[b]'(by omega) := by
            dsimp only [q']
            rw [List.head_reverse, List.getLast_eq_getElem]
            simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
            congr 1; omega
          have hlast' : q'.getLast hne' = q[a]'(by omega) := by
            dsimp only [q']
            rw [List.getLast_reverse, List.head_eq_getElem]
            simp
          rw [hhead', hlast']; exact hminus
      have := hq_min q' hq'_walk
      omega
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact hS_good v (hq_mem v (List.dropLast_subset _ hv))
  · let L := q.length - 1
    let ds : List (Fin 3 → ℤ) := (List.finRange L).map fun k =>
      fun i => (q[k.val + 1]'(by omega)) i - (q[k.val]'(by omega)) i
    refine ⟨ds, by simp [ds, L, hdrop_len], ?_, ?_⟩
    · intro k hk hdk
      have hkL : k < L := by rw [List.length_map, hdrop_len] at hk; exact hk
      have hstep := (List.isChain_iff_getElem.1 hq_chain) k (by omega)
      have hds_k : ds[k]'hdk = fun i => (q[k + 1]'(by omega)) i - (q[k]'(by omega)) i := by
        simp only [ds, List.getElem_map]
        funext i
        have hfk : ((List.finRange L)[k]'(by simp [hkL])).val = k := by simp
        have h1 : q[((List.finRange L)[k]'(by simp [hkL])).val + 1]'(by omega) = q[k + 1]'(by omega) := by
          congr 1; omega
        have h2 : q[((List.finRange L)[k]'(by simp [hkL])).val]'(by omega) = q[k]'(by omega) := by
          congr 1
        rw [h1, h2]
      rw [hds_k]
      refine ⟨?_, fun i => ?_⟩
      · rcases hstep with ⟨c, hc, hrest⟩
        exact ⟨c, by simpa using hc, fun j hj => by simp [hrest j hj]⟩
      · simp only [List.getElem_map, List.getElem_dropLast]
        by_cases hk1 : k + 1 < L
        · have hmod : (k + 1) % (q.dropLast.map (projTorus n)).length = k + 1 := by
            rw [List.length_map, hdrop_len]; exact Nat.mod_eq_of_lt hk1
          have hget : q[(k + 1) % (q.dropLast.map (projTorus n)).length]'(by
              have := Nat.mod_lt (k + 1) (show 0 < (q.dropLast.map (projTorus n)).length by
                rw [List.length_map, hdrop_len]; omega)
              rw [List.length_map, hdrop_len] at this; omega) = q[k + 1]'(by omega) := by
            congr 1
          rw [hget]
          simp only [projTorus]; push_cast; ring
        · have hkeq : k + 1 = L := by omega
          have hmod : (k + 1) % (q.dropLast.map (projTorus n)).length = 0 := by
            rw [List.length_map, hdrop_len, hkeq, Nat.mod_self]
          have hget : q[(k + 1) % (q.dropLast.map (projTorus n)).length]'(by
              have := Nat.mod_lt (k + 1) (show 0 < (q.dropLast.map (projTorus n)).length by
                rw [List.length_map, hdrop_len]; omega)
              rw [List.length_map, hdrop_len] at this; omega) = q[0]'(by omega) := by
            congr 1
          rw [hget]
          simp only [projTorus]
          have hq_last : (q[k + 1]'(by omega)) i = (q[0]'(by omega)) i + if i = 0 then (n : ℤ) else 0 := by
            have h1 : q[k + 1]'(by omega) = q.getLast hq_ne := by
              rw [List.getLast_eq_getElem]; congr 1
            have h2 : q[0]'(by omega) = q.head hq_ne := (List.head_eq_getElem hq_ne).symm
            rw [h1, hq_end hq_ne, ← h2]
          rw [hq_last]; split_ifs <;> simp
    · intro i
      have hmap_ds : ds.map (fun d => d i) =
          (List.range L).map (fun k => if hk : k + 1 < q.length then
            (q[k + 1]'hk) i - (q[k]'(by omega)) i else 0) := by
        dsimp only [ds]
        rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
        refine List.map_congr_left fun k _ => ?_
        have hk : k.val + 1 < q.length := by omega
        simp [hk]
      rw [hmap_ds, list_range_map_sum]
      have hcongr : ∑ k ∈ Finset.range L, (if hk : k + 1 < q.length then
            (q[k + 1]'hk) i - (q[k]'(by omega)) i else 0) =
          ∑ k ∈ Finset.range L, ((if hk1 : k + 1 < q.length then (q[k + 1]'hk1) i else 0) -
            (if hk0 : k < q.length then (q[k]'hk0) i else 0)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkL := Finset.mem_range.1 hk
        have h1 : k + 1 < q.length := by omega
        have h0 : k < q.length := by omega
        simp [h1, h0]
      rw [hcongr, Finset.sum_range_sub (fun k => if hk : k < q.length then (q[k]'hk) i else 0) L]
      have hLlt : L < q.length := by omega
      have h0lt : 0 < q.length := by omega
      simp only [hLlt, h0lt, ↓reduceDIte]
      have h1 : q[L]'hLlt = q.getLast hq_ne := by rw [List.getLast_eq_getElem]
      have h2 : q[0]'h0lt = q.head hq_ne := (List.head_eq_getElem hq_ne).symm
      rw [h1, hq_end hq_ne, ← h2]; ring

/-- Box-truncated lifted `*`-component of `v` inside `liftedBad n D` at range `R`. -/
def starCompBox (R n : ℕ) (D : Finset (Lorus n)) (v : OAI.HardSphere.Lattice.Vertex) :
    Finset OAI.HardSphere.Lattice.Vertex :=
  (Fintype.piFinset fun i : Fin 3 =>
      Finset.Icc (v i - (maxCompSize R n : ℤ)) (v i + (maxCompSize R n : ℤ))).filter
    fun w => OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (liftedBad n D) v w

/-- Finite collection of `*`-components of `liftedBad n D` intersecting a lifted skeleton walk. -/
def skeletonStarComps (R n : ℕ) (D : Finset (Lorus n))
    (Γ_list : List OAI.HardSphere.Lattice.Vertex) : Finset (Finset OAI.HardSphere.Lattice.Vertex) :=
  (Γ_list.toFinset.filter fun v => v ∈ liftedBad n D).image (starCompBox R n D)

/-- Good detour region `goodDetourRegion Γ B Cs` for a lifted skeleton walk. -/
def detourRegionS (R n : ℕ) (D : Finset (Lorus n))
    (Γ_list : List OAI.HardSphere.Lattice.Vertex) : Set OAI.HardSphere.Lattice.Vertex :=
  OAI.HardSphere.Lattice.goodDetourRegion {x | x ∈ Γ_list} (liftedBad n D)
    (skeletonStarComps R n D Γ_list)

theorem starCompBox_spec {n : ℕ} [NeZero n] {R : ℕ} (hR : 1 ≤ R) (hn : 40 * (R + 2) ≤ n)
    {D : Finset (Lorus n)} (haccA : ∀ x ∈ D, (torusRangeComp (R + 2) D x).card < maxCompSize R n)
    {v : OAI.HardSphere.Lattice.Vertex} (hv : v ∈ liftedBad n D) :
    v ∈ starCompBox R n D v ∧
    OAI.HardSphere.Lattice.starConnected (starCompBox R n D v : Set _) ∧
    (starCompBox R n D v : Set _) ⊆ liftedBad n D ∧
    (∀ c ∈ starCompBox R n D v, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ starCompBox R n D v) ∧
    (starCompBox R n D v).card < maxCompSize R n ∧
    (∀ w ∈ starCompBox R n D v, ∀ i : Fin 3, |w i - v i| < (maxCompSize R n : ℤ)) ∧
    (starCompBox R n D v).image (projTorus n) ⊆ torusRangeComp (R + 2) D (projTorus n v) := by
  obtain ⟨C, hvC, hCconn, hCbad, hCmax, hCcard, hCcoord, hCimg⟩ := starComp_spec hR hn haccA hv
  have heq : starCompBox R n D v = C := by
    ext w
    simp only [starCompBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨_, hr⟩
      exact OAI.HardSphere.Lattice.withinReach_end hvC
        (OAI.HardSphere.Lattice.withinReach_invariant (fun a ha b hb hab => hCmax a ha b hb hab) hvC hr)
    · intro hwC
      refine ⟨fun i => by have := hCcoord w hwC i; rw [abs_lt] at this; omega, ?_⟩
      exact OAI.HardSphere.Lattice.withinReach_mono hCbad (hCconn v hvC w hwC)
  rw [heq]
  exact ⟨hvC, hCconn, hCbad, hCmax, hCcard, hCcoord, hCimg⟩

theorem detour_encounter_charge_bound {n : ℕ} [NeZero n] {R : ℕ} (hR : 1 ≤ R) (hn : 40 * (R + 2) ≤ n)
    (D : Finset (Lorus n)) (a a' : SkelAux n) (π π' : List (Lorus n))
    (hacc : Accepts R D a) (hacc' : Accepts R D a')
    (hπS : ∀ x ∈ π, ∃ v ∈ detourRegionS R n D (liftedSkeleton n a), projTorus n v = x)
    (hπ'S : ∀ x' ∈ π', ∃ v' ∈ detourRegionS R n D (liftedSkeleton n a'), projTorus n v' = x') :
    (encounterCount R π π' : ℝ) ≤
      (skelOccEncounter n R a a' : ℝ) +
      54 * (2 * (R : ℝ) + 1) ^ 3 *
        ∑ H ∈ (D.image (torusRangeComp (R + 2) D)).filter (fun H =>
          setWalkDist H (projSkeleton n a) ≤ R + 2 ∧
          setWalkDist H (projSkeleton n a') ≤ R + 2), (H.card : ℝ) := by
  set ℋ := (D.image (torusRangeComp (R + 2) D)).filter (fun H =>
    setWalkDist H (projSkeleton n a) ≤ R + 2 ∧
    setWalkDist H (projSkeleton n a') ≤ R + 2)
  have hsetWalkDist_le : ∀ (H : Finset (Lorus n)) (W : List (Lorus n))
      {y z : Lorus n}, y ∈ H → z ∈ W → setWalkDist H W ≤ torusDist y z := by
    intro H W y z hy hz
    unfold setWalkDist
    have hmem : torusDist y z ∈ H.toList.flatMap fun u => W.map (torusDist u) := by
      rw [List.mem_flatMap]
      exact ⟨y, Finset.mem_toList.2 hy, List.mem_map.2 ⟨z, hz, rfl⟩⟩
    have hfold_le : ∀ (L : List ℕ) (m : ℕ), ∀ u ∈ L, L.foldr min m ≤ u := by
      intro L m; induction L with
      | nil => intro _ h; simp at h
      | cons b bs ih =>
        intro u hu
        simp only [List.foldr_cons]
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih u hu')
    exact hfold_le _ n _ hmem
  set E := (π.toFinset ×ˢ π'.toFinset).filter fun p => torusDist p.1 p.2 ≤ R
  set E_skel := E.filter fun p => p.1 ∈ projSkeleton n a ∧ p.2 ∈ projSkeleton n a'
  set E_det1 := E.filter fun p => p.1 ∉ projSkeleton n a
  set E_det2 := E.filter fun p => p.2 ∉ projSkeleton n a'
  have hE_sub : E ⊆ E_skel ∪ (E_det1 ∪ E_det2) := by
    intro p hp
    simp only [Finset.mem_union, E_skel, E_det1, E_det2, Finset.mem_filter]
    by_cases h1 : p.1 ∈ projSkeleton n a
    · by_cases h2 : p.2 ∈ projSkeleton n a'
      · exact Or.inl ⟨hp, h1, h2⟩
      · exact Or.inr (Or.inr ⟨hp, h2⟩)
    · exact Or.inr (Or.inl ⟨hp, h1⟩)
  have hcard_skel : E_skel.card ≤ skelOccEncounter n R a a' := by
    have hE_le : E_skel.card ≤ ∑ z ∈ (projSkeleton n a).toFinset,
        ((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R).card := by
      have hsub : E_skel ⊆ (projSkeleton n a).toFinset.biUnion fun z =>
          ((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R).image fun z' => (z, z') := by
        intro p hp
        simp only [E_skel, E, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨p.1, hp.2.1, p.2, ⟨hp.2.2, hp.1.2⟩, rfl⟩
      calc E_skel.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ z ∈ (projSkeleton n a).toFinset,
              (((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R).image fun z' => (z, z')).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ z ∈ (projSkeleton n a).toFinset,
              ((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hlist_sum : ∀ (L : List (Lorus n)) (f : Lorus n → ℕ),
        ∑ z ∈ L.toFinset, f z ≤ (L.map f).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases hx : x ∈ xs.toFinset
        · rw [Finset.insert_eq_of_mem hx]; omega
        · rw [Finset.sum_insert hx]; omega
    have hfilt_le : ∀ z : Lorus n,
        ((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R).card ≤
        ((projSkeleton n a').filter fun z' => torusDist z z' ≤ R).length := by
      intro z
      have hsub : ((projSkeleton n a').toFinset.filter fun z' => torusDist z z' ≤ R) ⊆
          ((projSkeleton n a').filter fun z' => torusDist z z' ≤ R).toFinset := by
        intro z' hz'
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz' ⊢
        exact hz'
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    unfold skelOccEncounter
    exact hE_le.trans ((Finset.sum_le_sum fun z _ => hfilt_le z).trans (hlist_sum _ _))
  have hcharge : ∀ (b1 b2 : SkelAux n) (σ1 σ2 : List (Lorus n)),
      Accepts R D b1 → Accepts R D b2 →
      (∀ x ∈ σ1, ∃ v ∈ detourRegionS R n D (liftedSkeleton n b1), projTorus n v = x) →
      (∀ x' ∈ σ2, ∃ v' ∈ detourRegionS R n D (liftedSkeleton n b2), projTorus n v' = x') →
      ∀ x ∈ σ1, ∀ x' ∈ σ2, torusDist x x' ≤ R → x ∉ projSkeleton n b1 →
      ∃ H ∈ (D.image (torusRangeComp (R + 2) D)).filter (fun H =>
          setWalkDist H (projSkeleton n b1) ≤ R + 2 ∧
          setWalkDist H (projSkeleton n b2) ≤ R + 2),
        ∃ y ∈ H, torusDist y x ≤ 1 := by
    intro b1 b2 σ1 σ2 hb1 hb2 hσ1 hσ2 x hx x' hx' hdx hnot1
    obtain ⟨v, hvS, rfl⟩ := hσ1 x hx
    have hv_shell : ∃ C ∈ skeletonStarComps R n D (liftedSkeleton n b1),
        v ∈ OAI.HardSphere.Lattice.exteriorShell C := by
      rcases hvS.1 with hvΓ | hsh
      · exfalso; apply hnot1
        unfold projSkeleton; exact List.mem_map.2 ⟨v, hvΓ, rfl⟩
      · exact hsh
    obtain ⟨C, hC, _, c, hcC, hcv⟩ := hv_shell
    simp only [skeletonStarComps, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hC
    obtain ⟨w, ⟨hwΓ, hwB⟩, rfl⟩ := hC
    have hsc := starCompBox_spec hR hn hb1.1 hwB
    have hcD : projTorus n c ∈ D := hsc.2.2.1 hcC
    let H := torusRangeComp (R + 2) D (projTorus n c)
    have hH_img : H ∈ D.image (torusRangeComp (R + 2) D) := Finset.mem_image_of_mem _ hcD
    have hH_eq_w : H = torusRangeComp (R + 2) D (projTorus n w) :=
      torusRangeComp_eq_of_mem (hsc.2.2.2.2.2.2 (Finset.mem_image_of_mem _ hcC))
    have hwH : projTorus n w ∈ H := by rw [hH_eq_w]; exact mem_torusRangeComp_self hwB
    have hdist1 : setWalkDist H (projSkeleton n b1) ≤ R + 2 := by
      have h0 := hsetWalkDist_le H (projSkeleton n b1) hwH (List.mem_map.2 ⟨w, hwΓ, rfl⟩)
      rw [torusDist_self] at h0; omega
    have hcx : torusDist (projTorus n c) (projTorus n v) ≤ 1 :=
      torusDist_projTorus_le (k := 1) fun i => by simpa using hcv.2 i
    have hdist2 : setWalkDist H (projSkeleton n b2) ≤ R + 2 := by
      by_cases hx'1 : x' ∈ projSkeleton n b2
      · have hcx' : torusDist (projTorus n c) x' ≤ R + 2 := by
          have := torusDist_triangle (projTorus n c) (projTorus n v) x'
          omega
        exact (hsetWalkDist_le H (projSkeleton n b2) (mem_torusRangeComp_self hcD) hx'1).trans hcx'
      · obtain ⟨v', hv'S, rfl⟩ := hσ2 x' hx'
        have hv'_shell : ∃ C' ∈ skeletonStarComps R n D (liftedSkeleton n b2),
            v' ∈ OAI.HardSphere.Lattice.exteriorShell C' := by
          rcases hv'S.1 with hv'Γ | hsh'
          · exfalso; exact hx'1 (List.mem_map.2 ⟨v', hv'Γ, rfl⟩)
          · exact hsh'
        obtain ⟨C', hC', _, c', hc'C', hc'v'⟩ := hv'_shell
        simp only [skeletonStarComps, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hC'
        obtain ⟨w', ⟨hw'Γ, hw'B⟩, rfl⟩ := hC'
        have hsc' := starCompBox_spec hR hn hb2.1 hw'B
        have hc'D : projTorus n c' ∈ D := hsc'.2.2.1 hc'C'
        have hc'x' : torusDist (projTorus n c') (projTorus n v') ≤ 1 :=
          torusDist_projTorus_le (k := 1) fun i => by simpa using hc'v'.2 i
        have hcc' : torusDist (projTorus n c) (projTorus n c') ≤ R + 2 := by
          have ht1 := torusDist_triangle (projTorus n c) (projTorus n v) (projTorus n c')
          have ht2 := torusDist_triangle (projTorus n v) (projTorus n v') (projTorus n c')
          rw [torusDist_comm (projTorus n v') (projTorus n c')] at ht2
          omega
        have hc'H : projTorus n c' ∈ H := by
          simp only [H, torusRangeComp, Finset.mem_filter]
          refine ⟨hc'D, ?_⟩
          by_cases heq : projTorus n c = projTorus n c'
          · rw [heq]
          · exact .single ⟨hcD, hc'D, heq, hcc'⟩
        have hH_eq_c' : torusRangeComp (R + 2) D (projTorus n c') = H :=
          torusRangeComp_eq_of_mem hc'H
        have hH_eq_w' : torusRangeComp (R + 2) D (projTorus n w') = H := by
          rw [← hH_eq_c']
          exact (torusRangeComp_eq_of_mem (hsc'.2.2.2.2.2.2 (Finset.mem_image_of_mem _ hc'C'))).symm
        have hw'H : projTorus n w' ∈ H := by
          rw [← hH_eq_w']; exact mem_torusRangeComp_self hw'B
        have h0 := hsetWalkDist_le H (projSkeleton n b2) hw'H (List.mem_map.2 ⟨w', hw'Γ, rfl⟩)
        rw [torusDist_self] at h0; omega
    exact ⟨H, Finset.mem_filter.2 ⟨hH_img, hdist1, hdist2⟩, projTorus n c, mem_torusRangeComp_self hcD, hcx⟩
  have hcard_det1 : E_det1.card ≤ 27 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card := by
    have hsub : E_det1 ⊆ ℋ.biUnion fun H => H.biUnion fun y =>
        ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist y x ≤ 1).biUnion fun x =>
          ((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist x x' ≤ R).image fun x' => (x, x') := by
      intro p hp
      simp only [E_det1, E, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
      obtain ⟨H, hH, y, hyH, hyx⟩ := hcharge a a' π π' hacc hacc' hπS hπ'S
        p.1 hp.1.1.1 p.2 hp.1.1.2 hp.1.2 hp.2
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨H, hH, y, hyH, p.1, hyx, p.2, hp.1.2, rfl⟩
    calc E_det1.card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ H ∈ ℋ, (H.biUnion fun y =>
            ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist y x ≤ 1).biUnion fun x =>
              ((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist x x' ≤ R).image fun x' => (x, x')).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ H ∈ ℋ, ∑ y ∈ H, (((Finset.univ : Finset (Lorus n)).filter fun x => torusDist y x ≤ 1).biUnion fun x =>
            ((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist x x' ≤ R).image fun x' => (x, x')).card :=
          Finset.sum_le_sum fun H _ => Finset.card_biUnion_le
      _ ≤ ∑ H ∈ ℋ, ∑ _y ∈ H, 27 * (2 * R + 1) ^ 3 := by
          refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun y _ => ?_
          calc _ ≤ ∑ x ∈ (Finset.univ : Finset (Lorus n)).filter (fun x => torusDist y x ≤ 1),
                    (((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist x x' ≤ R).image fun x' => (x, x')).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ (Finset.univ : Finset (Lorus n)).filter (fun x => torusDist y x ≤ 1), (2 * R + 1) ^ 3 :=
                Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (card_torusBall_le x R)
            _ = ((Finset.univ : Finset (Lorus n)).filter (fun x => torusDist y x ≤ 1)).card * (2 * R + 1) ^ 3 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 27 * (2 * R + 1) ^ 3 :=
                Nat.mul_le_mul_right _ (by simpa using card_torusBall_le y 1)
      _ = 27 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ => Nat.mul_comm _ _
  have hcard_det2 : E_det2.card ≤ 27 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card := by
    have hsub : E_det2 ⊆ ℋ.biUnion fun H => H.biUnion fun y =>
        ((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist y x' ≤ 1).biUnion fun x' =>
          ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist x' x ≤ R).image fun x => (x, x') := by
      intro p hp
      simp only [E_det2, E, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
      have hcomm : torusDist p.2 p.1 ≤ R := by rw [torusDist_comm]; exact hp.1.2
      obtain ⟨H, hH, y, hyH, hyx'⟩ := hcharge a' a π' π hacc' hacc hπ'S hπS
        p.2 hp.1.1.2 p.1 hp.1.1.1 hcomm hp.2
      have hH' : H ∈ ℋ := by
        simp only [Finset.mem_filter] at hH
        exact Finset.mem_filter.2 ⟨hH.1, hH.2.2, hH.2.1⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨H, hH', y, hyH, p.2, hyx', p.1, hcomm, rfl⟩
    calc E_det2.card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ H ∈ ℋ, (H.biUnion fun y =>
            ((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist y x' ≤ 1).biUnion fun x' =>
              ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist x' x ≤ R).image fun x => (x, x')).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ H ∈ ℋ, ∑ y ∈ H, (((Finset.univ : Finset (Lorus n)).filter fun x' => torusDist y x' ≤ 1).biUnion fun x' =>
            ((Finset.univ : Finset (Lorus n)).filter fun x => torusDist x' x ≤ R).image fun x => (x, x')).card :=
          Finset.sum_le_sum fun H _ => Finset.card_biUnion_le
      _ ≤ ∑ H ∈ ℋ, ∑ _y ∈ H, 27 * (2 * R + 1) ^ 3 := by
          refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun y _ => ?_
          calc _ ≤ ∑ x' ∈ (Finset.univ : Finset (Lorus n)).filter (fun x' => torusDist y x' ≤ 1),
                    (((Finset.univ : Finset (Lorus n)).filter fun x => torusDist x' x ≤ R).image fun x => (x, x')).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _x' ∈ (Finset.univ : Finset (Lorus n)).filter (fun x' => torusDist y x' ≤ 1), (2 * R + 1) ^ 3 :=
                Finset.sum_le_sum fun x' _ => Finset.card_image_le.trans (card_torusBall_le x' R)
            _ = ((Finset.univ : Finset (Lorus n)).filter (fun x' => torusDist y x' ≤ 1)).card * (2 * R + 1) ^ 3 := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 27 * (2 * R + 1) ^ 3 :=
                Nat.mul_le_mul_right _ (by simpa using card_torusBall_le y 1)
      _ = 27 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card := by
          simp only [Finset.sum_const, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ => Nat.mul_comm _ _
  have hnat : encounterCount R π π' ≤
      skelOccEncounter n R a a' + 54 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card := by
    have h1 : E.card ≤ E_skel.card + E_det1.card + E_det2.card := by
      calc E.card ≤ (E_skel ∪ (E_det1 ∪ E_det2)).card := Finset.card_le_card hE_sub
        _ ≤ E_skel.card + (E_det1 ∪ E_det2).card := Finset.card_union_le _ _
        _ ≤ E_skel.card + (E_det1.card + E_det2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = E_skel.card + E_det1.card + E_det2.card := by omega
    change E.card ≤ _
    linarith
  have hcast : (encounterCount R π π' : ℝ) ≤
      ((skelOccEncounter n R a a' + 54 * (2 * R + 1) ^ 3 * ∑ H ∈ ℋ, H.card : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  exact hcast

/-- Existence of a deterministic measurable routing kernel `route R n D a : Option (List (Lorus n))`
that accepts iff `Accepts R D a` (for valid velocity entries in `[-1, 1]`), outputs a valid
`IsGoodWindingCycle D π`, and obeys the deterministic encounter charge bound (3.9) on double
acceptance. -/
theorem exists_route_kernel (R : ℕ) (hR : 1 ≤ R) :
    ∃ (n₁ : ℕ) (M_R : ℝ), 40 * (R + 2) ≤ n₁ ∧ 0 < M_R ∧
      ∀ (n : ℕ) [NeZero n], n₁ ≤ n →
        ∃ route : Finset (Lorus n) → SkelAux n → Option (List (Lorus n)),
          (∀ D, Measurable (route D)) ∧
          (∀ D a, (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
            (route D a = none ↔ ¬ Accepts R D a)) ∧
          (∀ D a π, (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
            route D a = some π → IsGoodWindingCycle D π) ∧
          (∀ D a a' π π',
            (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
            (∀ j ℓ k, a'.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
            route D a = some π → route D a' = some π' →
            (encounterCount R π π' : ℝ) ≤
              (skelOccEncounter n R a a' : ℝ) +
              M_R * ∑ H ∈ (D.image (torusRangeComp (R + 2) D)).filter (fun H =>
                setWalkDist H (projSkeleton n a) ≤ R + 2 ∧
                setWalkDist H (projSkeleton n a') ≤ R + 2), (H.card : ℝ)) := by
  refine ⟨40 * (R + 2), 54 * (2 * (R : ℝ) + 1) ^ 3, le_rfl, by positivity, ?_⟩
  intro n _ hn
  set s := maxCompSize R n
  have hs_le : 20 * (R + 2) * s ≤ n := by
    dsimp only [s, maxCompSize]; rw [mul_comm]; exact Nat.div_mul_le_self n (20 * (R + 2))
  have hs_pos : 2 ≤ s := by
    dsimp only [s, maxCompSize]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  -- Acceptance predicate purely on (D, u0) where u0 = nominalVertex n a 0!
  let AcceptsAt (D : Finset (Lorus n)) (u0 : OAI.HardSphere.Lattice.Vertex) : Prop :=
    (∀ x ∈ D, (torusRangeComp (R + 2) D x).card < maxCompSize R n) ∧
    (∀ C : Finset (Fin 3 → ℤ),
      OAI.HardSphere.Lattice.starConnected (C : Set (Fin 3 → ℤ)) →
      (C : Set (Fin 3 → ℤ)) ⊆ liftedBad n D →
      (∀ c ∈ C, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ C) →
      u0 ∉ OAI.HardSphere.Lattice.fill C)
  -- Minimum-length unit-winding walk selector depending ONLY on (D, u0, Γ_list)
  let minCycle (D : Finset (Lorus n)) (u0 : OAI.HardSphere.Lattice.Vertex)
      (Γ_list : List OAI.HardSphere.Lattice.Vertex) : Option (List (Lorus n)) :=
    if h : AcceptsAt D u0 ∧ ∃ m, ∃ q, q.length = m ∧ IsUnitWindingWalk n (detourRegionS R n D Γ_list) q then
      let m0 := Nat.find h.2
      let q := Classical.choose (Nat.find_spec h.2)
      some (q.dropLast.map (projTorus n))
    else none
  let route : Finset (Lorus n) → SkelAux n → Option (List (Lorus n)) :=
    fun D a => minCycle D (nominalVertex n a 0) (liftedSkeleton n a)
  -- Helper: when Accepts R D a and valid U, there exists a unit-winding walk in detourRegionS
  have hex_walk : ∀ D a, (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) → Accepts R D a →
      ∃ m, ∃ q, q.length = m ∧ IsUnitWindingWalk n (detourRegionS R n D (liftedSkeleton n a)) q := by
    intro D a hU hacc
    obtain ⟨hend, hchain, hgeom⟩ := liftedSkeleton_geom n (by omega) a hU
    set Γ_list := liftedSkeleton n a
    set Γ : Set OAI.HardSphere.Lattice.Vertex := {x | x ∈ Γ_list}
    set Cs := skeletonStarComps R n D Γ_list
    have hCs_info : ∀ C ∈ Cs,
        OAI.HardSphere.Lattice.starConnected (C : Set _) ∧
        (C : Set _) ⊆ liftedBad n D ∧
        (∀ c ∈ C, ∀ x ∈ liftedBad n D, OAI.HardSphere.Lattice.starStep c x → x ∈ C) ∧
        (∃ x ∈ Γ, x ∈ C) := by
      intro C hC
      simp only [Cs, skeletonStarComps, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hC
      obtain ⟨v, ⟨hvΓ, hvB⟩, rfl⟩ := hC
      have hsc := starCompBox_spec hR hn hacc.1 hvB
      exact ⟨hsc.2.1, hsc.2.2.1, hsc.2.2.2.1, v, hvΓ, hsc.1⟩
    have hcover : ∀ x ∈ Γ, x ∈ liftedBad n D → ∃ C ∈ Cs, x ∈ C := by
      intro x hxΓ hxB
      refine ⟨starCompBox R n D x, ?_, (starCompBox_spec hR hn hacc.1 hxB).1⟩
      simp only [Cs, skeletonStarComps, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      exact ⟨x, ⟨hxΓ, hxB⟩, rfl⟩
    have hu0Γ : nominalVertex n a 0 ∈ Γ := by
      show nominalVertex n a 0 ∈ liftedSkeleton n a
      unfold liftedSkeleton liftedSkeletonTagged; simp
    have hunΓ : nominalVertex n a n ∈ Γ :=
      List.mem_of_getLast? (liftedSkeleton_getLast? n (by omega) a)
    have hu0_ext : ∀ C ∈ Cs, nominalVertex n a 0 ∈ OAI.HardSphere.Lattice.exterior C := by
      intro C hC
      have hi := hCs_info C hC
      have hnotfill := hacc.2 C hi.1 hi.2.1 hi.2.2.1
      simpa [OAI.HardSphere.Lattice.fill] using hnotfill
    have hun_ext : ∀ C ∈ Cs, nominalVertex n a n ∈ OAI.HardSphere.Lattice.exterior C := by
      intro C hC
      have hi := hCs_info C hC
      let sh : OAI.HardSphere.Lattice.Vertex → OAI.HardSphere.Lattice.Vertex :=
        fun x i => x i - if i = 0 then (n : ℤ) else 0
      have hsh_proj : ∀ x, projTorus n (sh x) = projTorus n x := by
        intro x; funext i; dsimp [projTorus, sh]; split_ifs <;> simp
      have hsh_star : ∀ x y, OAI.HardSphere.Lattice.starStep x y →
          OAI.HardSphere.Lattice.starStep (sh x) (sh y) := by
        intro x y ⟨hne, hle⟩
        refine ⟨fun heq => hne (by funext i; have := congrFun heq i; dsimp [sh] at this; split_ifs at this <;> omega),
          fun i => by dsimp [sh]; split_ifs <;> simpa [sub_sub_sub_cancel_right] using hle i⟩
      have hsh_reach : ∀ a1 a2,
          OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep (C : Set _) a1 a2 →
          OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.starStep ((C.image sh : Finset _) : Set _)
            (sh a1) (sh a2) := by
        intro a1 a2 hr
        induction hr using Relation.ReflTransGen.trans_induction_on with
        | refl => exact .refl
        | single h =>
          exact .single ⟨Finset.mem_image_of_mem sh h.1, Finset.mem_image_of_mem sh h.2.1,
            hsh_star _ _ h.2.2⟩
        | trans _ _ ih1 ih2 => exact ih1.trans ih2
      have hsh_conn : OAI.HardSphere.Lattice.starConnected ((C.image sh : Finset _) : Set _) := by
        intro x hx y hy
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
        obtain ⟨a1, ha1, rfl⟩ := hx
        obtain ⟨a2, ha2, rfl⟩ := hy
        exact hsh_reach a1 a2 (hi.1 a1 ha1 a2 ha2)
      have hsh_bad : ((C.image sh : Finset _) : Set _) ⊆ liftedBad n D := by
        intro x hx
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        show projTorus n (sh c) ∈ D
        rw [hsh_proj]; exact hi.2.1 hc
      have hsh_max : ∀ c ∈ C.image sh, ∀ x ∈ liftedBad n D,
          OAI.HardSphere.Lattice.starStep c x → x ∈ C.image sh := by
        intro c hc x hx hcx
        obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 hc
        let x0 : OAI.HardSphere.Lattice.Vertex := fun i => x i + if i = 0 then (n : ℤ) else 0
        have hx0_sh : sh x0 = x := by funext i; dsimp [sh, x0]; split_ifs <;> ring
        have hx0_bad : x0 ∈ liftedBad n D := by
          show projTorus n x0 ∈ D; rw [← hsh_proj x0, hx0_sh]; exact hx
        have hstep0 : OAI.HardSphere.Lattice.starStep c0 x0 := by
          refine ⟨fun heq => hcx.1 (by rw [heq, hx0_sh]), fun i => ?_⟩
          have h := hcx.2 i
          dsimp [sh] at h
          have he : c0 i - x0 i = (c0 i - if i = 0 then (n : ℤ) else 0) - x i := by
            dsimp [x0]; split_ifs <;> ring
          rw [he]; exact h
        exact hx0_sh ▸ Finset.mem_image_of_mem sh (hi.2.2.1 c0 hc0 x0 hx0_bad hstep0)
      have hnotfill := hacc.2 (C.image sh) hsh_conn hsh_bad hsh_max
      have hsh_un : sh (nominalVertex n a n) = nominalVertex n a 0 := by
        funext i; rw [hend]; dsimp [sh]; split_ifs <;> ring
      have hu0_sh_ext : sh (nominalVertex n a n) ∈ OAI.HardSphere.Lattice.exterior (C.image sh) := by
        rw [hsh_un]; simpa [OAI.HardSphere.Lattice.fill] using hnotfill
      exact exterior_of_shift_n C (nominalVertex n a n) hu0_sh_ext
    have hwalk : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep Γ
        (nominalVertex n a 0) (nominalVertex n a n) := by
      have hchain_reach : ∀ (L : List OAI.HardSphere.Lattice.Vertex), L.IsChain intNearest →
          ∀ (x y : OAI.HardSphere.Lattice.Vertex), L.head? = some x → L.getLast? = some y →
          OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep {z | z ∈ L} x y := by
        intro L
        induction L with
        | nil => intro _ _ _ h; simp at h
        | cons a t ih =>
          cases t with
          | nil =>
            intro _ x y hx hy
            simp at hx hy; subst hx; subst hy; exact .refl
          | cons b t' =>
            intro hc x y hx hy
            simp only [List.head?_cons, Option.some.injEq] at hx
            subst hx
            rw [List.isChain_cons_cons] at hc
            have hlast : (b :: t').getLast? = some y := by simpa using hy
            have ih' := ih hc.2 b y rfl hlast
            have hmono : OAI.HardSphere.Lattice.withinReach OAI.HardSphere.Lattice.nearestStep
                {z | z ∈ a :: b :: t'} b y :=
              OAI.HardSphere.Lattice.withinReach_mono (fun z hz => List.mem_cons_of_mem a hz) ih'
            exact hmono.head ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self,
              intNearest_iff_nearestStep.1 hc.1⟩
      have hhead : (liftedSkeleton n a).head? = some (nominalVertex n a 0) := by
        unfold liftedSkeleton liftedSkeletonTagged; simp
      have hlast : (liftedSkeleton n a).getLast? = some (nominalVertex n a n) :=
        liftedSkeleton_getLast? n (by omega) a
      exact hchain_reach (liftedSkeleton n a) hchain _ _ hhead hlast
    obtain ⟨p, _, hp_mem⟩ := OAI.HardSphere.Lattice.simple_good_detour Γ (liftedBad n D) Cs
      (fun C hC => (hCs_info C hC).1) (fun C hC => (hCs_info C hC).2.1)
      (fun C hC => (hCs_info C hC).2.2.1) hcover (fun C hC => (hCs_info C hC).2.2.2)
      hu0Γ hunΓ hu0_ext hun_ext hwalk
    refine ⟨p.support.length, p.support, rfl, ?_, ?_, ?_, ?_⟩
    · have hne_end : nominalVertex n a 0 ≠ nominalVertex n a n := by
        intro heq
        have h0 := congrFun heq 0
        rw [hend] at h0; simp at h0; omega
      have hlen_pos : 0 < p.length := by
        by_contra h0
        have hp0 : p.length = 0 := by omega
        exact hne_end (SimpleGraph.Walk.eq_of_length_eq_zero hp0)
      rw [SimpleGraph.Walk.length_support]; omega
    · intro x hx
      obtain ⟨hxB, hxΓ | ⟨C, hC, _, hxsh⟩⟩ := hp_mem x hx
      · exact ⟨Or.inl hxΓ, hxB⟩
      · exact ⟨Or.inr ⟨C, hC, hxsh⟩, hxB⟩
    · exact (SimpleGraph.Walk.isChain_adj_support p).imp fun _ _ h => intNearest_iff_nearestStep.2 h
    · intro hne
      rw [SimpleGraph.Walk.getLast_support, SimpleGraph.Walk.head_support]
      exact hend
  refine ⟨route, ?_, ?_, ?_, ?_⟩
  · -- (1) Measurability of route D
    intro D
    have hmeas_u0 : Measurable (fun a : SkelAux n => nominalVertex n a 0) := by
      have heq : (fun a : SkelAux n => nominalVertex n a 0) =
          (fun V : Fin 2 → ZMod n => fun c : Fin 3 =>
            match c with | 0 => (0 : ℤ) | 1 => ((V 0).val : ℤ) | 2 => ((V 1).val : ℤ)) ∘ Prod.fst := by
        funext a c; fin_cases c <;> simp [nominalVertex, foldIdx, skelZ]
      rw [heq]
      exact Measurable.of_discrete.comp measurable_fst
    have hpair : Measurable (fun a : SkelAux n => (nominalVertex n a 0, liftedSkeleton n a)) :=
      hmeas_u0.prodMk (measurable_liftedSkeleton n)
    exact (Measurable.of_discrete (f := fun p => minCycle D p.1 p.2)).comp hpair
  · -- (2) route D a = none ↔ ¬ Accepts R D a
    intro D a hU
    dsimp only [route, minCycle]
    split_ifs with h
    · simp only [Option.some_ne_none, false_iff, not_not]
      exact h.1
    · simp only [true_iff]
      intro hacc
      exact h ⟨hacc, hex_walk D a hU hacc⟩
  · -- (3) route D a = some π → IsGoodWindingCycle D π
    intro D a π hU hroute
    dsimp only [route, minCycle] at hroute
    split_ifs at hroute with h
    simp only [Option.some.injEq] at hroute
    subst hroute
    set m0 := Nat.find h.2
    set q := Classical.choose (Nat.find_spec h.2)
    have hq_spec : q.length = m0 ∧ IsUnitWindingWalk n (detourRegionS R n D (liftedSkeleton n a)) q :=
      Classical.choose_spec (Nat.find_spec h.2)
    obtain ⟨hq_len, hq_ge2, hq_mem, hq_chain, hq_end⟩ := hq_spec
    have hq_min : ∀ q', IsUnitWindingWalk n (detourRegionS R n D (liftedSkeleton n a)) q' → m0 ≤ q'.length :=
      fun q' hq' => Nat.find_min' h.2 ⟨q', rfl, hq'⟩
    -- Key geometry: any two vertices in detourRegionS with the same projTorus differ by 0, +n e₁, or -n e₁
    obtain ⟨_, _, hgeom⟩ := liftedSkeleton_geom n (by omega) a hU
    have hS_bounds : ∀ x ∈ detourRegionS R n D (liftedSkeleton n a),
        -(s : ℤ) ≤ x 0 ∧ x 0 ≤ (n : ℤ) + (s : ℤ) ∧
        ∀ j : Fin 2, |x j.succ - nominalVertex n a 0 j.succ| ≤ (n / 4 : ℤ) + 2 + (s : ℤ) := by
      have hΓ_bounds : ∀ v ∈ liftedSkeleton n a,
          0 ≤ v 0 ∧ v 0 ≤ (n : ℤ) ∧
          ∀ j : Fin 2, |v j.succ - nominalVertex n a 0 j.succ| ≤ (n / 4 : ℤ) + 2 := by
        intro v hv
        unfold liftedSkeleton at hv
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
        obtain ⟨hp_le, hp0, hpj⟩ := hgeom p hp
        have hp0_eq : p.1 0 = (p.2 : ℤ) := by
          unfold liftedSkeletonTagged at hp
          simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hp
          rcases hp with rfl | ⟨t, ht, v', hv', rfl⟩
          · simp [nominalVertex]
          · unfold refineStep at hv'
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
            rcases hv' with (rfl | hif1) | hif2
            · simp [nominalVertex]
            · split_ifs at hif1 <;> simp_all [nominalVertex]
            · split_ifs at hif2 <;> simp_all [nominalVertex]
        exact ⟨by omega, by omega, hpj⟩
      intro x hx
      rcases hx.1 with hxΓ | ⟨C, hC, hxsh⟩
      · obtain ⟨h0lo, h0hi, hj⟩ := hΓ_bounds x hxΓ
        exact ⟨by omega, by omega, fun j => by have := hj j; omega⟩
      · simp only [skeletonStarComps, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hC
        obtain ⟨v, ⟨hvΓ, hvB⟩, rfl⟩ := hC
        obtain ⟨h0lo, h0hi, hj⟩ := hΓ_bounds v hvΓ
        obtain ⟨_, c, hcC, hcx⟩ := hxsh
        have hcv := (starCompBox_spec hR hn h.1.1 hvB).2.2.2.2.2.1 c hcC
        have hxv : ∀ i : Fin 3, |x i - v i| ≤ (s : ℤ) := by
          intro i
          have h1 := hcv i
          have h2 := hcx.2 i
          rw [abs_le] at h2 ⊢; rw [abs_lt] at h1; omega
        refine ⟨by have := hxv 0; rw [abs_le] at this; omega,
          by have := hxv 0; rw [abs_le] at this; omega, fun j => ?_⟩
        have h1 := hxv j.succ
        have h2 := hj j
        rw [abs_le] at h1 h2 ⊢; omega
    have hS_diff : ∀ x ∈ detourRegionS R n D (liftedSkeleton n a),
        ∀ y ∈ detourRegionS R n D (liftedSkeleton n a),
        projTorus n x = projTorus n y →
        (y = x) ∨
        (y = fun i => x i + if i = 0 then (n : ℤ) else 0) ∨
        (x = fun i => y i + if i = 0 then (n : ℤ) else 0) := by
      intro x hx y hy heq
      obtain ⟨hx0lo, hx0hi, hxj⟩ := hS_bounds x hx
      obtain ⟨hy0lo, hy0hi, hyj⟩ := hS_bounds y hy
      have h60s : 60 * s ≤ n := by nlinarith only [hs_le, hR]
      have htrans_eq : ∀ j : Fin 2, y j.succ = x j.succ := by
        intro j
        have h1 := hxj j; have h2 := hyj j
        rw [abs_le] at h1 h2
        have hlt_n : -(n : ℤ) < y j.succ - x j.succ ∧ y j.succ - x j.succ < (n : ℤ) := by omega
        have hmod : ((y j.succ - x j.succ : ℤ) : ZMod n) = 0 := by
          have := congrFun heq j.succ
          simp only [projTorus] at this; push_cast; rw [this, sub_self]
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod
        have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
        have hk_lo : -1 < k := by nlinarith only [hn0, hk, hlt_n.1]
        have hk_hi : k < 1 := by nlinarith only [hn0, hk, hlt_n.2]
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have h0mod : ((y 0 - x 0 : ℤ) : ZMod n) = 0 := by
        have := congrFun heq 0
        simp only [projTorus] at this; push_cast; rw [this, sub_self]
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0mod
      have h0lt : -2 * (n : ℤ) < y 0 - x 0 ∧ y 0 - x 0 < 2 * (n : ℤ) := by omega
      have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
      have hk_lo : -2 < k := by nlinarith only [hn0, hk, h0lt.1]
      have hk_hi : k < 2 := by nlinarith only [hn0, hk, h0lt.2]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · left; funext c; fin_cases c
        · change y 0 = x 0; omega
        · exact htrans_eq 0
        · exact htrans_eq 1
      · right; left; funext c; fin_cases c
        · change y 0 = x 0 + (n : ℤ); omega
        · change y 1 = x 1 + 0; rw [add_zero]; exact htrans_eq 0
        · change y 2 = x 2 + 0; rw [add_zero]; exact htrans_eq 1
      · right; right; funext c; fin_cases c
        · change x 0 = y 0 + (n : ℤ); omega
        · change x 1 = y 1 + 0; rw [add_zero]; exact (htrans_eq 0).symm
        · change x 2 = y 2 + 0; rw [add_zero]; exact (htrans_eq 1).symm
    exact minWalk_isGoodWindingCycle D (detourRegionS R n D (liftedSkeleton n a))
      (fun x hx => hx.2) hS_diff q ⟨hq_ge2, hq_mem, hq_chain, hq_end⟩
      (fun q' hq' => hq_len.symm ▸ hq_min q' hq')
  · -- (4) Encounter charge bound (3.9) on double acceptance
    intro D a a' π π' _ _ hr hr'
    have hπ_in_S : ∀ (b : SkelAux n) (σ : List (Lorus n)),
        route D b = some σ → Accepts R D b ∧
        ∀ x ∈ σ, ∃ v ∈ detourRegionS R n D (liftedSkeleton n b), projTorus n v = x := by
      intro b σ hrb
      dsimp only [route, minCycle] at hrb
      split_ifs at hrb with hb
      simp only [Option.some.injEq] at hrb
      subst hrb
      refine ⟨hb.1, fun x hx => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have hq_spec := Classical.choose_spec (Nat.find_spec hb.2)
      exact ⟨v, hq_spec.2.2.1 v (List.dropLast_subset _ hv), rfl⟩
    obtain ⟨hacc, hπS⟩ := hπ_in_S a π hr
    obtain ⟨hacc', hπ'S⟩ := hπ_in_S a' π' hr'
    exact detour_encounter_charge_bound hR hn D a a' π π' hacc hacc' hπS hπ'S

end BoseSuperfluid.Routes
