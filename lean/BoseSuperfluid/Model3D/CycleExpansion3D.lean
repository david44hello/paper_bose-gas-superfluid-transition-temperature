-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.Winding3D
public import BoseSuperfluid.Model3D.CycleSum3
public import BoseSuperfluid.Proofs.Transition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Section 5 Cycle Expansion and Theorem 1.1(b)

Proves the continuum decoupling inequality `planeKernel3(v, L, t, X, Y) ≤ freeKernel3(t, X|_C, Y|_C)
* planeKernel3(v, L, t, X|_{N-k}, Y|_{N-k})` by a short induction on the Trotter grid + limit,
computes the free 3D `k`-cycle convolution integral `L³ * heat3 (k / T) (period3 L w)`, deduces
the exact Section 5 cycle-expansion bound `E[W²] ≤ cycleSeries Z N S β` unconditionally on
`partitionFunction3`, and combines it with `PriceSupercriticalRatio` (`[Pri26, Prop. 3, Steps 2–6]`)
to prove **Theorem 1.1(b)** concretely on `superfluidFraction3 v L T N`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Nat

namespace BoseSuperfluid.Model3D

open Limit Trotter

/-- Dropping all interactions touching a subset of `k` particles increases `gridKernel3`:
for `X, Y : Fin k ⊕ Fin m → Space3`,
`gridKernel3 (energy3 v L m_tr) h j X Y ≤ freeKernel3 ((j + 1) * h) (X ∘ inl) (Y ∘ inl) *
gridKernel3 (energy3 v L m_tr) h j (X ∘ inr) (Y ∘ inr)`. -/
theorem gridKernel3_le_free_mul_sub {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ}
    (hh : 0 < h) (m_tr j k m : ℕ) (X Y : Fin k ⊕ Fin m → Space3) :
    gridKernel3 (energy3 v L m_tr) h j X Y ≤
      freeKernel3 (((j : ℝ) + 1) * h) (X ∘ Sum.inl) (Y ∘ Sum.inl) *
        gridKernel3 (energy3 v L m_tr) h j (X ∘ Sum.inr) (Y ∘ Sum.inr) := by
  have henergy : ∀ Z : Fin k ⊕ Fin m → Space3,
      energy3 v L m_tr (Z ∘ Sum.inr) ≤ energy3 v L m_tr Z := by
    intro Z
    unfold energy3
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Fintype.sum_sum_type]
    have h1 : 0 ≤ ∑ x : Fin k, ∑ j' : Fin k ⊕ Fin m,
        if Sum.inl x = j' then 0 else (min (v (torusNorm3 L (Z (Sum.inl x) - Z j'))) m_tr).toReal :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : ∑ i : Fin m, ∑ j' : Fin m,
        (if i = j' then 0 else (min (v (torusNorm3 L (Z (Sum.inr i) - Z (Sum.inr j')))) m_tr).toReal) ≤
        ∑ x : Fin m, ∑ j' : Fin k ⊕ Fin m,
          if Sum.inr x = j' then 0 else (min (v (torusNorm3 L (Z (Sum.inr x) - Z j'))) m_tr).toReal := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Fintype.sum_sum_type]
      have h3 : 0 ≤ ∑ y : Fin k,
          if (Sum.inr i : Fin k ⊕ Fin m) = Sum.inl y then 0
          else (min (v (torusNorm3 L (Z (Sum.inr i) - Z (Sum.inl y)))) m_tr).toReal :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      have h4 : (∑ y : Fin m,
          if (Sum.inr i : Fin k ⊕ Fin m) = Sum.inr y then 0
          else (min (v (torusNorm3 L (Z (Sum.inr i) - Z (Sum.inr y)))) m_tr).toReal) =
          ∑ j' : Fin m,
          if i = j' then 0 else (min (v (torusNorm3 L (Z (Sum.inr i) - Z (Sum.inr j')))) m_tr).toReal := by
        refine Finset.sum_congr rfl fun j' _ => by simp
      linarith
    simp only [Function.comp_apply]
    linarith
  have hfree_split : ∀ (t : ℝ) (A B : Fin k ⊕ Fin m → Space3),
      freeKernel3 t A B = freeKernel3 t (A ∘ Sum.inl) (B ∘ Sum.inl) *
        freeKernel3 t (A ∘ Sum.inr) (B ∘ Sum.inr) := fun t A B => by
    unfold freeKernel3
    rw [Fintype.prod_sum_type]
    rfl
  induction j generalizing X with
  | zero =>
    simp only [gridKernel3, Nat.cast_zero, zero_add, one_mul, hfree_split]
    have hexp : Real.exp (-h * energy3 v L m_tr X) ≤ Real.exp (-h * energy3 v L m_tr (X ∘ Sum.inr)) :=
      Real.exp_le_exp.2 (by nlinarith [henergy X])
    have hpos1 := (freeKernel3_pos hh (X ∘ Sum.inl) (Y ∘ Sum.inl)).le
    have hpos2 := (freeKernel3_pos hh (X ∘ Sum.inr) (Y ∘ Sum.inr)).le
    calc Real.exp (-h * energy3 v L m_tr X) *
            (freeKernel3 h (X ∘ Sum.inl) (Y ∘ Sum.inl) * freeKernel3 h (X ∘ Sum.inr) (Y ∘ Sum.inr))
        ≤ Real.exp (-h * energy3 v L m_tr (X ∘ Sum.inr)) *
            (freeKernel3 h (X ∘ Sum.inl) (Y ∘ Sum.inl) * freeKernel3 h (X ∘ Sum.inr) (Y ∘ Sum.inr)) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg hpos1 hpos2)
      _ = _ := by ring
  | succ j ih =>
    have hj : 0 < ((j : ℝ) + 1) * h := by positivity
    have hstep_pos : 0 < ((j + 1 : ℕ) + 1 : ℝ) * h := by positivity
    have hteq : ((j + 1 : ℕ) + 1 : ℝ) * h = h + ((j : ℝ) + 1) * h := by push_cast; ring
    have hexp : Real.exp (-h * energy3 v L m_tr X) ≤ Real.exp (-h * energy3 v L m_tr (X ∘ Sum.inr)) :=
      Real.exp_le_exp.2 (by nlinarith [henergy X])
    have hdom_all := Trotter.dominated_grid (ι := Fin k ⊕ Fin m) (measurable_energy3 hv L m_tr) (energy3_nonneg v L m_tr) hh j
    have hdom_sub := Trotter.dominated_grid (ι := Fin m) (measurable_energy3 hv L m_tr) (energy3_nonneg v L m_tr) hh j
    have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => Space3))
        volume volume :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => (volume : Measure Space3))
    have hint_rhs : Integrable (fun Q : Fin k ⊕ Fin m → Space3 =>
        (freeKernel3 h (X ∘ Sum.inl) (Q ∘ Sum.inl) *
          freeKernel3 (((j : ℝ) + 1) * h) (Q ∘ Sum.inl) (Y ∘ Sum.inl)) *
        (freeKernel3 h (X ∘ Sum.inr) (Q ∘ Sum.inr) *
          gridKernel3 (energy3 v L m_tr) h j (Q ∘ Sum.inr) (Y ∘ Sum.inr))) := by
      have hdom := (integrable_freeKernel3_mul hh hj X Y)
      refine hdom.mono' ?_ (ae_of_all _ fun Q => ?_)
      · have hinl : Measurable (fun Q : Fin k ⊕ Fin m → Space3 => Q ∘ Sum.inl) :=
          measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inl i)
        have hinr : Measurable (fun Q : Fin k ⊕ Fin m → Space3 => Q ∘ Sum.inr) :=
          measurable_pi_iff.2 fun i => measurable_pi_apply (Sum.inr i)
        have hm1 : Measurable fun Q : Fin k ⊕ Fin m → Space3 =>
            freeKernel3 h (X ∘ Sum.inl) (Q ∘ Sum.inl) *
              freeKernel3 (((j : ℝ) + 1) * h) (Q ∘ Sum.inl) (Y ∘ Sum.inl) := by
          have h1 := (measurable_freeKernel3 (ι := Fin k) h).comp
            ((measurable_const (a := X ∘ Sum.inl)).prodMk hinl)
          have h2 := (measurable_freeKernel3 (ι := Fin k) (((j : ℝ) + 1) * h)).comp
            (hinl.prodMk (measurable_const (a := Y ∘ Sum.inl)))
          exact h1.mul h2
        have hm2 : Measurable fun Q : Fin k ⊕ Fin m → Space3 =>
            freeKernel3 h (X ∘ Sum.inr) (Q ∘ Sum.inr) *
              gridKernel3 (energy3 v L m_tr) h j (Q ∘ Sum.inr) (Y ∘ Sum.inr) := by
          have h1 := (measurable_freeKernel3 (ι := Fin m) h).comp
            ((measurable_const (a := X ∘ Sum.inr)).prodMk hinr)
          have h2 := (hdom_sub.measurable_left (Y ∘ Sum.inr)).comp hinr
          exact h1.mul h2
        exact (hm1.mul hm2).aestronglyMeasurable
      · have hgb := Trotter.grid_bounds (energy3_nonneg v L m_tr) hh j (Q ∘ Sum.inr) (Y ∘ Sum.inr)
        have hp1 := (freeKernel3_pos hh (X ∘ Sum.inl) (Q ∘ Sum.inl)).le
        have hp2 := (freeKernel3_pos hj (Q ∘ Sum.inl) (Y ∘ Sum.inl)).le
        have hp3 := (freeKernel3_pos hh (X ∘ Sum.inr) (Q ∘ Sum.inr)).le
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp1 hp2) (mul_nonneg hp3 hgb.1)),
          hfree_split h X Q, hfree_split (((j : ℝ) + 1) * h) Q Y]
        have hle := mul_le_mul_of_nonneg_left hgb.2 (mul_nonneg (mul_nonneg hp1 hp2) hp3)
        linarith
    have hint_eq : (∫ Q : Fin k ⊕ Fin m → Space3,
        (freeKernel3 h (X ∘ Sum.inl) (Q ∘ Sum.inl) *
          freeKernel3 (((j : ℝ) + 1) * h) (Q ∘ Sum.inl) (Y ∘ Sum.inl)) *
        (freeKernel3 h (X ∘ Sum.inr) (Q ∘ Sum.inr) *
          gridKernel3 (energy3 v L m_tr) h j (Q ∘ Sum.inr) (Y ∘ Sum.inr))) =
        freeKernel3 (h + ((j : ℝ) + 1) * h) (X ∘ Sum.inl) (Y ∘ Sum.inl) *
          ∫ Q2 : Fin m → Space3, freeKernel3 h (X ∘ Sum.inr) Q2 *
            gridKernel3 (energy3 v L m_tr) h j Q2 (Y ∘ Sum.inr) := by
      have hcomp := hmp.integral_comp' (g := fun p : (Fin k → Space3) × (Fin m → Space3) =>
        (freeKernel3 h (X ∘ Sum.inl) p.1 * freeKernel3 (((j : ℝ) + 1) * h) p.1 (Y ∘ Sum.inl)) *
        (freeKernel3 h (X ∘ Sum.inr) p.2 * gridKernel3 (energy3 v L m_tr) h j p.2 (Y ∘ Sum.inr)))
      change (∫ Q, (fun p : (Fin k → Space3) × (Fin m → Space3) =>
        (freeKernel3 h (X ∘ Sum.inl) p.1 * freeKernel3 (((j : ℝ) + 1) * h) p.1 (Y ∘ Sum.inl)) *
        (freeKernel3 h (X ∘ Sum.inr) p.2 * gridKernel3 (energy3 v L m_tr) h j p.2 (Y ∘ Sum.inr)))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m => Space3) Q)) = _
      rw [hcomp, Measure.volume_eq_prod]
      exact (MeasureTheory.integral_prod_mul
        (f := fun Q1 => freeKernel3 h (X ∘ Sum.inl) Q1 * freeKernel3 (((j : ℝ) + 1) * h) Q1 (Y ∘ Sum.inl))
        (g := fun Q2 => freeKernel3 h (X ∘ Sum.inr) Q2 * gridKernel3 (energy3 v L m_tr) h j Q2 (Y ∘ Sum.inr))).trans
        (by rw [integral_freeKernel3_mul hh hj])
    have hmono : (∫ Q : Fin k ⊕ Fin m → Space3, freeKernel3 h X Q * gridKernel3 (energy3 v L m_tr) h j Q Y) ≤
        ∫ Q : Fin k ⊕ Fin m → Space3,
          (freeKernel3 h (X ∘ Sum.inl) (Q ∘ Sum.inl) *
            freeKernel3 (((j : ℝ) + 1) * h) (Q ∘ Sum.inl) (Y ∘ Sum.inl)) *
          (freeKernel3 h (X ∘ Sum.inr) (Q ∘ Sum.inr) *
            gridKernel3 (energy3 v L m_tr) h j (Q ∘ Sum.inr) (Y ∘ Sum.inr)) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun Q =>
        mul_nonneg (freeKernel3_pos hh X Q).le (Trotter.grid_bounds (energy3_nonneg v L m_tr) hh j Q Y).1)
        hint_rhs (ae_of_all _ fun Q => ?_)
      have h1 := mul_le_mul_of_nonneg_left (ih Q) (freeKernel3_pos hh X Q).le
      dsimp only
      rw [hfree_split h X Q] at h1 ⊢
      linarith
    rw [gridKernel3, gridKernel3, hteq]
    have hnn : 0 ≤ ∫ Q : Fin k ⊕ Fin m → Space3, freeKernel3 h X Q * gridKernel3 (energy3 v L m_tr) h j Q Y :=
      integral_nonneg fun Q =>
        mul_nonneg (freeKernel3_pos hh X Q).le (Trotter.grid_bounds (energy3_nonneg v L m_tr) hh j Q Y).1
    calc Real.exp (-h * energy3 v L m_tr X) *
            ∫ Q, freeKernel3 h X Q * gridKernel3 (energy3 v L m_tr) h j Q Y
        ≤ Real.exp (-h * energy3 v L m_tr (X ∘ Sum.inr)) *
            (freeKernel3 (h + ((j : ℝ) + 1) * h) (X ∘ Sum.inl) (Y ∘ Sum.inl) *
              ∫ Q2, freeKernel3 h (X ∘ Sum.inr) Q2 * gridKernel3 (energy3 v L m_tr) h j Q2 (Y ∘ Sum.inr)) := by
          exact mul_le_mul hexp (hmono.trans_eq hint_eq) hnn (Real.exp_pos _).le
      _ = _ := by ring

/-- Continuum decoupling inequality for `planeKernel3`: obtained directly from
`gridKernel3_le_free_mul_sub` by letting `j → ∞` and `m_tr → ∞`. -/
theorem planeKernel3_le_free_mul_sub {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ}
    (ht : 0 < t) (k m : ℕ) (X Y : Fin k ⊕ Fin m → Space3) :
    planeKernel3 v L t X Y ≤
      freeKernel3 t (X ∘ Sum.inl) (Y ∘ Sum.inl) *
        planeKernel3 v L t (X ∘ Sum.inr) (Y ∘ Sum.inr) := by
  have hstep : ∀ m_tr : ℕ,
      boundedKernel3 (energy3 v L m_tr) t X Y ≤
        freeKernel3 t (X ∘ Sum.inl) (Y ∘ Sum.inl) *
          boundedKernel3 (energy3 v L m_tr) t (X ∘ Sum.inr) (Y ∘ Sum.inr) := fun m_tr => by
    refine le_of_tendsto_of_tendsto' (tendsto_gridKernel3_energy3 hv L ht m_tr X Y)
      ((tendsto_gridKernel3_energy3 hv L ht m_tr (X ∘ Sum.inr) (Y ∘ Sum.inr)).const_mul _)
      fun j => ?_
    have h1 := gridKernel3_le_free_mul_sub hv L (by positivity : 0 < t / ((j : ℝ) + 1))
      m_tr j k m X Y
    rwa [mul_div_cancel₀ t (by positivity : (j : ℝ) + 1 ≠ 0)] at h1
  exact le_of_tendsto_of_tendsto' (tendsto_boundedKernel3 hv L ht X Y)
    ((tendsto_boundedKernel3 hv L ht (X ∘ Sum.inr) (Y ∘ Sum.inr)).const_mul _) hstep

/-! ### Cycle-weighted Cauchy–Schwarz, relabelling invariance, and free 3D `k`-cycle convolution -/

private theorem cellVol3_eq_pi (L : ℝ) (n : ℕ) :
    cellVol3 L n = Measure.pi fun _ : Fin n => volume.restrict (cell3 L) := by
  have hcell : MeasurableSet (cell3 L) := by
    unfold cell3; simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  symm
  refine Measure.pi_eq fun s hs => ?_
  unfold cellVol3
  have hset : Set.univ.pi s ∩ {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L} =
      Set.univ.pi fun i => s i ∩ cell3 L := by
    ext X; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]; exact forall_and.symm
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hset, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (hs i)]

private theorem sq_sum_le_cycle_weighted {ι : Type} [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm ι) (b : ι → ℝ) :
    (∑ i : ι, b i) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i : ι,
        ((Finset.univ.filter fun j => π.SameCycle i j).card : ℝ)⁻¹ *
          (∑ j : ι, if π.SameCycle i j then b j else 0) ^ 2 := by
  classical
  let c : ι → ℕ := fun i => (Finset.univ.filter fun j => π.SameCycle i j).card
  let W : ι → ℝ := fun i => ∑ j : ι, if π.SameCycle i j then b j else 0
  have hc_pos : ∀ i : ι, 0 < c i := fun i =>
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, Equiv.Perm.SameCycle.refl π i⟩⟩
  have hc_eq : ∀ {i j : ι}, π.SameCycle i j → c i = c j := fun hij => by
    dsimp only [c]; congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hil => hij.symm.trans hil, fun hjl => hij.trans hjl⟩
  have hsum_id : ∑ i : ι, (c i : ℝ)⁻¹ * W i = ∑ j : ι, b j := by
    calc ∑ i : ι, (c i : ℝ)⁻¹ * W i
        = ∑ i : ι, ∑ j : ι, if π.SameCycle i j then (c i : ℝ)⁻¹ * b j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [W]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ j : ι, ∑ i : ι, if π.SameCycle i j then (c i : ℝ)⁻¹ * b j else 0 := Finset.sum_comm
      _ = ∑ j : ι, b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : (∑ i : ι, if π.SameCycle i j then (c i : ℝ)⁻¹ * b j else 0) =
              ∑ i : ι, if π.SameCycle j i then (c j : ℝ)⁻¹ * b j else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h : π.SameCycle i j
            · simp only [h, h.symm, ↓reduceIte, hc_eq h]
            · simp only [h, show ¬ π.SameCycle j i from fun h' => h h'.symm, ↓reduceIte]
          rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hc0 : (c j : ℝ) ≠ 0 := by exact_mod_cast (hc_pos j).ne'
          change (c j : ℝ) * ((c j : ℝ)⁻¹ * b j) = b j
          rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  have hsum_inv_le : ∑ i : ι, (c i : ℝ)⁻¹ ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (c i : ℝ)⁻¹ ≤ ∑ _i : ι, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : (1 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc_pos i
          exact inv_le_one_of_one_le₀ h1
      _ = (Fintype.card ι : ℝ) := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => Real.sqrt (c i : ℝ)⁻¹) (fun i => Real.sqrt (c i : ℝ)⁻¹ * W i)
  have hfg : ∑ i : ι, Real.sqrt (c i : ℝ)⁻¹ * (Real.sqrt (c i : ℝ)⁻¹ * W i) = ∑ j : ι, b j := by
    rw [← hsum_id]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hf2 : ∑ i : ι, (Real.sqrt (c i : ℝ)⁻¹) ^ 2 = ∑ i : ι, (c i : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  have hg2 : ∑ i : ι, (Real.sqrt (c i : ℝ)⁻¹ * W i) ^ 2 = ∑ i : ι, (c i : ℝ)⁻¹ * W i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hfg, hf2, hg2] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum_inv_le
    (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (sq_nonneg _)))

private theorem energy3_relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (e : ι ≃ κ) (X : ι → Space3) :
    energy3 v L m (fun j => X (e.symm j)) = energy3 v L m X := by
  unfold energy3
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => by simp

private theorem freeKernel3_relabel {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : ℝ) (e : ι ≃ κ) (X Y : ι → Space3) :
    freeKernel3 t (fun j => X (e.symm j)) (fun j => Y (e.symm j)) = freeKernel3 t X Y := by
  unfold freeKernel3
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun i _ => by simp

private theorem gridKernel3_relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (e : ι ≃ κ) (X Y : ι → Space3) :
    gridKernel3 (energy3 v L m) h j (fun k => X (e.symm k)) (fun k => Y (e.symm k)) =
      gridKernel3 (energy3 v L m) h j X Y := by
  induction j generalizing X with
  | zero => simp only [gridKernel3, energy3_relabel, freeKernel3_relabel]
  | succ j ih =>
    simp only [gridKernel3, energy3_relabel]
    congr 1
    have hmp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : κ => Space3) e) volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : κ => (volume : Measure Space3)) e
    rw [← hmp.integral_comp' (g := fun Q : κ → Space3 =>
      freeKernel3 h (fun k => X (e.symm k)) Q *
        gridKernel3 (energy3 v L m) h j Q (fun k => Y (e.symm k)))]
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    have hQ : MeasurableEquiv.piCongrLeft (fun _ : κ => Space3) e Q = fun k => Q (e.symm k) := by
      ext k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    dsimp only
    rw [hQ, freeKernel3_relabel, ih Q]

private theorem planeKernel3_relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (e : ι ≃ κ) (X Y : ι → Space3) :
    planeKernel3 v L t (fun k => X (e.symm k)) (fun k => Y (e.symm k)) = planeKernel3 v L t X Y := by
  have hb : ∀ m : ℕ, boundedKernel3 (energy3 v L m) t (fun k => X (e.symm k)) (fun k => Y (e.symm k)) =
      boundedKernel3 (energy3 v L m) t X Y := fun m =>
    tendsto_nhds_unique (tendsto_gridKernel3_energy3 hv L ht m _ _)
      ((tendsto_gridKernel3_energy3 hv L ht m X Y).congr fun j => (gridKernel3_relabel v L _ m j e X Y).symm)
  exact tendsto_nhds_unique (tendsto_boundedKernel3 hv L ht _ _)
    ((tendsto_boundedKernel3 hv L ht X Y).congr fun m => (hb m).symm)

private def windTerm3 (v : ℝ → ℝ≥0∞) (L t : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (a : ι) (π : Equiv.Perm ι) : ℝ≥0∞ :=
  ∑' u : ι → Fin 3 → ℤ,
    (∫⁻ X, ENNReal.ofReal (planeKernel3 v L t X (fun i => X (π i) + period3 L (u i)))
      ∂(Measure.pi fun _ : ι => volume.restrict (cell3 L))) *
    ENNReal.ofReal (((Finset.univ.filter fun j => π.SameCycle a j).card : ℝ)⁻¹ *
      (∑ j : ι, if π.SameCycle a j then (u j 0 : ℝ) else 0) ^ 2)

private theorem windTerm3_relabel {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L t : ℝ} (hL : 0 < L)
    (ht : 0 < t) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (a : ι) (π : Equiv.Perm ι) :
    windTerm3 v L t κ (e a) (e.permCongr π) = windTerm3 v L t ι a π := by
  have hfin : IsFiniteMeasure (volume.restrict (cell3 L)) := by
    refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_closedBall (x := (0 : Space3)) (r := 2 * L)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_mem_cell3 hL hx
  unfold windTerm3
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin 3 → ℤ))).tsum_eq]
  refine tsum_congr fun u => ?_
  have hu : Equiv.arrowCongr e (Equiv.refl (Fin 3 → ℤ)) u = fun k => u (e.symm k) := rfl
  rw [hu]
  congr 1
  · have hmp := MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : κ => volume.restrict (cell3 L)) e
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine lintegral_congr fun X => ?_
    have hX : MeasurableEquiv.piCongrLeft (fun _ : κ => Space3) e X = fun k => X (e.symm k) := by
      ext k; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hX]
    have harg : (fun k => X (e.symm ((e.permCongr π) k)) + period3 L (u (e.symm k))) =
        fun k => (fun i => X (π i) + period3 L (u i)) (e.symm k) := by
      funext k; simp [Equiv.permCongr_apply]
    rw [harg]
    exact congrArg ENNReal.ofReal (planeKernel3_relabel hv L ht e X (fun i => X (π i) + period3 L (u i)))
  · congr 1
    have hpow_n : ∀ (n : ℕ) (x : ι), ((e.permCongr π) ^ n) (e x) = e ((π ^ n) x) := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply,
          Equiv.permCongr_apply, Equiv.symm_apply_apply]
    have hsc : ∀ j : ι, (e.permCongr π).SameCycle (e a) (e j) ↔ π.SameCycle a j := fun j => by
      constructor
      · intro h
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        refine ⟨(n : ℤ), e.injective ?_⟩
        rw [zpow_natCast, ← hpow_n n a]
        exact hn
      · intro h
        obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
        refine ⟨(n : ℤ), ?_⟩
        rw [zpow_natCast, hpow_n n a, hn]
    have hcard : (Finset.univ.filter fun j : κ => (e.permCongr π).SameCycle (e a) j).card =
        (Finset.univ.filter fun j : ι => π.SameCycle a j).card := by
      refine Finset.card_bij (fun j _ => e.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hsc (e.symm j)).1 (by simpa using hj)
      · intro j₁ _ j₂ _ h; exact e.symm.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨e j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsc j).2 hj⟩, e.symm_apply_apply j⟩
    have hsum : (∑ j : κ, if (e.permCongr π).SameCycle (e a) j then (u (e.symm j) 0 : ℝ) else 0) =
        ∑ j : ι, if π.SameCycle a j then (u j 0 : ℝ) else 0 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => by simp [hsc j]
    rw [hcard, hsum]

private theorem volume_cell3 {L : ℝ} (hL : 0 < L) :
    volume (cell3 L) = ENNReal.ofReal (L ^ 3) := by
  have h : cell3 L = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 3 => Ico (0 : ℝ) L) := by
    ext x; simp [cell3]
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow hL.le]

private theorem lintegral_space3_eq {L : ℝ} (hL : 0 < L) (f : Space3 → ℝ≥0∞) :
    ∫⁻ x : Space3, f x = ∑' u : Fin 3 → ℤ, ∫⁻ x in cell3 L, f (x + period3 L u) := by
  have hcell : MeasurableSet (cell3 L) := by
    unfold cell3; simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  have hiff : ∀ (x : Space3) (u : Fin 3 → ℤ),
      x - period3 L u ∈ cell3 L ↔ (fun k => ⌊x k / L⌋) = u := fun x u => by
    simp only [cell3, mem_ofPred_eq, PiLp.sub_apply, period3, funext_iff, Int.floor_eq_iff, mem_Ico]
    refine forall_congr' fun k => ?_
    rw [le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hm : ∀ u, MeasurableSet ((fun x : Space3 => x - period3 L u) ⁻¹' cell3 L) := fun u =>
    hcell.preimage (by fun_prop)
  have hd : Pairwise (Function.onFun Disjoint fun u =>
      (fun x : Space3 => x - period3 L u) ⁻¹' cell3 L) := by
    intro u u' huu
    refine Set.disjoint_left.2 fun x hx hx' => huu ?_
    rw [mem_preimage, hiff] at hx hx'
    exact hx.symm.trans hx'
  have hU : ⋃ u, (fun x : Space3 => x - period3 L u) ⁻¹' cell3 L = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun k => ⌊x k / L⌋, ?_⟩
    rw [mem_preimage, hiff]
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun u => ?_
  have h := (measurePreserving_sub_right (volume : Measure Space3) (period3 L u)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight (period3 L u)).measurableEmbedding (fun x => f (x + period3 L u)) (cell3 L)
  simpa using h

private def freeOpenChain (L t : ℝ) : ℕ → Space3 → Space3 → ℝ≥0∞
  | 0, x, y => ENNReal.ofReal (heat3 t (y - x))
  | r + 1, x, y =>
    ∑' u : Fin 3 → ℤ, ∫⁻ z in cell3 L,
      ENNReal.ofReal (heat3 t (z + period3 L u - x)) *
        freeOpenChain L t r (z + period3 L u) y

private theorem freeOpenChain_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    ∀ (r : ℕ) (x y : Space3),
      freeOpenChain L t r x y = ENNReal.ofReal (heat3 (((r : ℝ) + 1) * t) (y - x))
  | 0, x, y => by simp [freeOpenChain]
  | r + 1, x, y => by
    unfold freeOpenChain
    simp_rw [freeOpenChain_eq hL ht r]
    rw [← lintegral_space3_eq hL (f := fun z =>
      ENNReal.ofReal (heat3 t (z - x)) * ENNReal.ofReal (heat3 (((r : ℝ) + 1) * t) (y - z)))]
    have hr : 0 < ((r : ℝ) + 1) * t := by positivity
    simp_rw [← ENNReal.ofReal_mul (heat3_pos ht _).le]
    have hmul : (((r + 1 : ℕ) : ℝ) + 1) * t = t + ((r : ℝ) + 1) * t := by push_cast; ring
    rw [hmul, ← integral_heat3_mul_heat3 ht hr x y]
    have hint : Integrable (fun z : Space3 => heat3 t (z - x) * heat3 (((r : ℝ) + 1) * t) (y - z)) volume := by
      have h1 := integrable_freeKernel3_mul (ι := Fin 1) ht hr (fun _ => x) (fun _ => y)
      have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Space3).symm volume volume :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) Space3).symm
      have h2 := hmp.integrable_comp_of_integrable h1
      exact h2.congr (ae_of_all _ fun z => by
        change freeKernel3 t (fun _ : Fin 1 => x) (fun _ : Fin 1 => z) *
          freeKernel3 (((r : ℝ) + 1) * t) (fun _ : Fin 1 => z) (fun _ : Fin 1 => y) = _
        simp [freeKernel3])
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun z => mul_nonneg (heat3_pos ht _).le (heat3_pos hr _).le)).symm

private abbrev cons3 {k : ℕ} (x : Space3) (X : Fin k → Space3) : Fin (k + 1) → Space3 :=
  Fin.cons x X

private abbrev snoc3 {k : ℕ} (X : Fin k → Space3) (y : Space3) : Fin (k + 1) → Space3 :=
  Fin.snoc X y

private def freeChainProd (L t : ℝ) {k : ℕ} (x y : Space3) (X : Fin k → Space3)
    (u : Fin (k + 1) → Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin (k + 1),
    heat3 t (snoc3 X y i + period3 L (u i) - cons3 x X i)

private theorem freeChainProd_fiber_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    ∀ (k : ℕ) (x y : Space3) (w : Fin 3 → ℤ),
      ∑' u : ↑((fun u : Fin (k + 1) → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}),
        ∫⁻ X : Fin k → Space3, ENNReal.ofReal (freeChainProd L t x y X u.1)
          ∂(Measure.pi fun _ : Fin k => volume.restrict (cell3 L)) =
        freeOpenChain L t k x (y + period3 L w)
  | 0, x, y, w => by
    let u0 : ↑((fun u : Fin 1 → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}) :=
      ⟨fun _ => w, by simp⟩
    rw [tsum_eq_single u0]
    · have huniq : ∀ X : Fin 0 → Space3,
          freeChainProd L t x y X u0.1 = heat3 t ((y + period3 L w) - x) := fun X => by
        unfold freeChainProd snoc3 cons3
        rw [Fin.prod_univ_one]
        change heat3 t (Fin.snoc (α := fun _ => Space3) X y (Fin.last 0) + period3 L w -
          Fin.cons (α := fun _ => Space3) x X 0) = _
        rw [Fin.snoc_last, Fin.cons_zero]
      simp_rw [huniq]
      rw [lintegral_const, Measure.pi_univ]
      simp [freeOpenChain]
    · intro u hu
      exfalso; apply hu; apply Subtype.ext; funext i
      have hi : i = 0 := Fin.fin_one_eq_zero i
      subst hi
      have hmem : (∑ j : Fin 1, u.1 j) = w := u.2
      simpa [u0] using hmem
  | k + 1, x, y, w => by
    have hfin : IsFiniteMeasure (volume.restrict (cell3 L)) := by
      refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
      refine (Metric.isBounded_closedBall (x := (0 : Space3)) (r := 2 * L)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_mem_cell3 hL hz
    -- Split u = Fin.cons u₀ u' and shift u' 0 by +u₀ so ∑ v = w!
    let eU : ((Fin 3 → ℤ) × ↑((fun v : Fin (k + 1) → Fin 3 → ℤ => ∑ i, v i) ⁻¹' {w})) ≃
        ↑((fun u : Fin (k + 2) → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}) :=
      { toFun := fun p =>
          ⟨Fin.cons p.1 (fun j => if j = 0 then p.2.1 0 - p.1 else p.2.1 j), by
            change (∑ i : Fin (k + 2), Fin.cons p.1 (fun j => if j = 0 then p.2.1 0 - p.1 else p.2.1 j) i) = w
            rw [Fin.sum_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have h2 : (∑ j : Fin (k + 1), if j = 0 then p.2.1 0 - p.1 else p.2.1 j) =
                (∑ j : Fin (k + 1), p.2.1 j) - p.1 := by
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
              simp only [↓reduceIte, Fin.succ_ne_zero]
              abel
            have hp2 : (∑ j : Fin (k + 1), p.2.1 j) = w := p.2.2
            rw [h2, hp2]; abel⟩
        invFun := fun u =>
          (u.1 0, ⟨fun j => if j = 0 then u.1 0 + u.1 1 else u.1 j.succ, by
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            have hu : (∑ i : Fin (k + 2), u.1 i) = w := u.2
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hu
            rw [Fin.sum_univ_succ]
            simp only [↓reduceIte, Fin.succ_ne_zero]
            have : (u.1 0 + u.1 1) + ∑ j : Fin k, u.1 j.succ.succ =
                u.1 0 + (u.1 1 + ∑ j : Fin k, u.1 j.succ.succ) := by abel
            rw [this]; exact hu⟩)
        left_inv := fun ⟨u0, ⟨v, hv⟩⟩ => by
          refine Prod.ext (by simp) (Subtype.ext ?_)
          funext j
          by_cases hj : j = 0 <;> simp [hj]
        right_inv := fun ⟨u, hu⟩ => by
          apply Subtype.ext; funext i
          refine Fin.cases (by simp) (fun j => ?_) i
          by_cases hj : j = 0
          · subst hj; simp
          · simp [hj] }
    rw [← eU.tsum_eq, ENNReal.tsum_prod']
    unfold freeOpenChain
    refine tsum_congr fun u0 => ?_
    have hsplit_X : ∀ v : ↑((fun v : Fin (k + 1) → Fin 3 → ℤ => ∑ i, v i) ⁻¹' {w}),
        ∫⁻ X : Fin (k + 1) → Space3, ENNReal.ofReal (freeChainProd L t x y X (eU (u0, v)).1)
          ∂(Measure.pi fun _ : Fin (k + 1) => volume.restrict (cell3 L)) =
        ∫⁻ z in cell3 L, ENNReal.ofReal (heat3 t (z + period3 L u0 - x)) *
          ∫⁻ X' : Fin k → Space3, ENNReal.ofReal (freeChainProd L t (z + period3 L u0) y X' v.1)
            ∂(Measure.pi fun _ : Fin k => volume.restrict (cell3 L)) := by
      intro v
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (k + 1) => volume.restrict (cell3 L)) (0 : Fin (k + 1))).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      have hmeas_prod : Measurable fun p : Space3 × (Fin k → Space3) =>
          ENNReal.ofReal (freeChainProd L t x y (cons3 p.1 p.2) (eU (u0, v)).1) := by
        unfold freeChainProd
        refine (Finset.measurable_prod _ fun i _ => (measurable_heat3 t).comp ?_).ennreal_ofReal
        have hsn : Measurable fun p : Space3 × (Fin k → Space3) =>
            snoc3 (cons3 p.1 p.2) y i := by
          refine Fin.lastCases (by simp only [snoc3, Fin.snoc_last]; exact measurable_const) (fun j => ?_) i
          simp only [snoc3, Fin.snoc_castSucc]
          exact Fin.cases (by simp only [cons3, Fin.cons_zero]; exact measurable_fst)
            (fun l => by simp only [cons3, Fin.cons_succ]; exact (measurable_pi_apply l).comp measurable_snd) j
        have hcn : Measurable fun p : Space3 × (Fin k → Space3) =>
            cons3 x (cons3 p.1 p.2) i := by
          refine Fin.cases (by simp only [cons3, Fin.cons_zero]; exact measurable_const) (fun j => ?_) i
          simp only [cons3, Fin.cons_succ]
          exact Fin.cases (by simp only [Fin.cons_zero]; exact measurable_fst)
            (fun l => by simp only [Fin.cons_succ]; exact (measurable_pi_apply l).comp measurable_snd) j
        exact (hsn.add_const _).sub hcn
      have hcast : ∀ p : Space3 × (Fin k → Space3),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space3) 0).symm p =
            cons3 p.1 p.2 := fun p => by
        ext i; refine Fin.cases (by simp [cons3]) (fun j => by simp [cons3]) i
      simp_rw [hcast]
      rw [lintegral_prod _ hmeas_prod.aemeasurable]
      refine lintegral_congr fun z => ?_
      have hfac : ∀ X' : Fin k → Space3,
          ENNReal.ofReal (freeChainProd L t x y (cons3 z X') (eU (u0, v)).1) =
          ENNReal.ofReal (heat3 t (z + period3 L u0 - x)) *
            ENNReal.ofReal (freeChainProd L t (z + period3 L u0) y X' v.1) := by
        intro X'
        rw [← ENNReal.ofReal_mul (heat3_pos ht _).le]
        congr 1
        unfold freeChainProd
        rw [Fin.prod_univ_succ]
        refine congrArg₂ (· * ·) ?_ ?_
        · have hsn0 : snoc3 (cons3 z X') y (0 : Fin (k + 2)) = z := by
            change Fin.snoc (α := fun _ => Space3) (cons3 z X') y (0 : Fin (k + 1)).castSucc = z
            rw [Fin.snoc_castSucc, cons3, Fin.cons_zero]
          rw [hsn0]; simp [eU, cons3]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hsn_s : snoc3 (cons3 z X') y j.succ = snoc3 X' y j := by
            refine Fin.lastCases ?_ (fun l => ?_) j
            · simp [snoc3]
            · change Fin.snoc (α := fun _ => Space3) (cons3 z X') y l.castSucc.succ =
                Fin.snoc (α := fun _ => Space3) X' y l.castSucc
              rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc, cons3, Fin.cons_succ]
          rw [hsn_s]
          refine Fin.cases ?_ (fun l => ?_) j
          · simp only [cons3, Fin.cons_succ, Fin.cons_zero, eU, Equiv.coe_fn_mk, ↓reduceIte]
            congr 1
            have hper : period3 L (v.1 0 - u0) = period3 L (v.1 0) - period3 L u0 := by
              ext c; simp [period3, mul_sub]
            rw [hper]; abel
          · simp only [cons3, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte, eU, Equiv.coe_fn_mk]
      simp_rw [hfac]
      exact lintegral_const_mul _ (by
        have hm : Measurable fun X' : Fin k → Space3 =>
            freeChainProd L t (z + period3 L u0) y X' v.1 := by
          unfold freeChainProd
          refine Finset.measurable_prod _ fun i _ => (measurable_heat3 t).comp ?_
          have h1 : Measurable fun X' : Fin k → Space3 => snoc3 X' y i :=
            Fin.lastCases (by simp only [snoc3, Fin.snoc_last]; exact measurable_const)
              (fun j => by simp only [snoc3, Fin.snoc_castSucc]; exact measurable_pi_apply j) i
          have h2 : Measurable fun X' : Fin k → Space3 => cons3 (z + period3 L u0) X' i :=
            Fin.cases (by simp only [cons3, Fin.cons_zero]; exact measurable_const)
              (fun j => by simp only [cons3, Fin.cons_succ]; exact measurable_pi_apply j) i
          exact (h1.add_const _).sub h2
        exact hm.ennreal_ofReal)
    simp_rw [hsplit_X]
    rw [← lintegral_tsum fun v => by
      have hm1 : Measurable fun z : Space3 => ENNReal.ofReal (heat3 t (z + period3 L u0 - x)) :=
        ((measurable_heat3 t).comp ((measurable_id.add_const _).sub_const _)).ennreal_ofReal
      have hm2 : Measurable fun z : Space3 =>
          ∫⁻ X' : Fin k → Space3, ENNReal.ofReal (freeChainProd L t (z + period3 L u0) y X' v.1)
            ∂(Measure.pi fun _ : Fin k => volume.restrict (cell3 L)) := by
        refine Measurable.lintegral_prod_right' (f := fun p : Space3 × (Fin k → Space3) =>
          ENNReal.ofReal (freeChainProd L t (p.1 + period3 L u0) y p.2 v.1)) ?_
        unfold freeChainProd
        refine (Finset.measurable_prod _ fun i _ => (measurable_heat3 t).comp ?_).ennreal_ofReal
        have h1 : Measurable fun p : Space3 × (Fin k → Space3) => snoc3 p.2 y i :=
          Fin.lastCases (by simp only [snoc3, Fin.snoc_last]; exact measurable_const)
            (fun j => by simp only [snoc3, Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd) i
        have h2 : Measurable fun p : Space3 × (Fin k → Space3) =>
            cons3 (p.1 + period3 L u0) p.2 i :=
          Fin.cases (by simp only [cons3, Fin.cons_zero]; exact measurable_fst.add_const _)
            (fun j => by simp only [cons3, Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
        exact (h1.add_const _).sub h2
      exact (hm1.mul hm2).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.tsum_mul_left, freeChainProd_fiber_eq hL ht k (z + period3 L u0) y w]

private def freeCycleSecond3 (L t : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' u : Fin (k + 1) → Fin 3 → ℤ,
    (∫⁻ X : Fin (k + 1) → Space3,
      ENNReal.ofReal (freeKernel3 t X (fun i => X (finRotate (k + 1) i) + period3 L (u i)))
      ∂(Measure.pi fun _ : Fin (k + 1) => volume.restrict (cell3 L))) *
    ENNReal.ofReal ((∑ i : Fin (k + 1), (u i 0 : ℝ)) ^ 2)

private theorem freeCycleSecond3_eq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (k : ℕ) :
    freeCycleSecond3 L t k =
      ∑' w : Fin 3 → ℤ, ENNReal.ofReal ((w 0 : ℝ) ^ 2 * (L ^ 3 * heat3 (((k : ℝ) + 1) * t) (period3 L w))) := by
  have hfin : IsFiniteMeasure (volume.restrict (cell3 L)) := by
    refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_closedBall (x := (0 : Space3)) (r := 2 * L)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_mem_cell3 hL hz
  unfold freeCycleSecond3
  rw [← ENNReal.tsum_fiberwise _ (fun u : Fin (k + 1) → Fin 3 → ℤ => ∑ i, u i)]
  refine tsum_congr fun w => ?_
  have hwt : ∀ u : ↑((fun u : Fin (k + 1) → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}),
      (∑ i : Fin (k + 1), (u.1 i 0 : ℝ)) ^ 2 = (w 0 : ℝ) ^ 2 := fun u => by
    have hu : (∑ i : Fin (k + 1), u.1 i) = w := u.2
    have h0 : (∑ i : Fin (k + 1), u.1 i 0) = w 0 := by
      have := congrFun hu 0
      simpa [Finset.sum_apply] using this
    rw [← Int.cast_sum, h0]
  simp_rw [hwt]
  rw [ENNReal.tsum_mul_right]
  have hsplit : ∀ u : ↑((fun u : Fin (k + 1) → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}),
      ∫⁻ X : Fin (k + 1) → Space3,
        ENNReal.ofReal (freeKernel3 t X (fun i => X (finRotate (k + 1) i) + period3 L (u.1 i)))
        ∂(Measure.pi fun _ : Fin (k + 1) => volume.restrict (cell3 L)) =
      ∫⁻ x in cell3 L, ∫⁻ X' : Fin k → Space3,
        ENNReal.ofReal (freeChainProd L t x x X' u.1)
        ∂(Measure.pi fun _ : Fin k => volume.restrict (cell3 L)) := by
    intro u
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) => volume.restrict (cell3 L)) (0 : Fin (k + 1))).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hcast : ∀ p : Space3 × (Fin k → Space3),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space3) 0).symm p =
          cons3 p.1 p.2 := fun p => by
      ext i; refine Fin.cases (by simp [cons3]) (fun j => by simp [cons3]) i
    simp_rw [hcast]
    have hmeas : Measurable fun p : Space3 × (Fin k → Space3) =>
        ENNReal.ofReal (freeKernel3 t (cons3 p.1 p.2)
          (fun i => cons3 p.1 p.2 (finRotate (k + 1) i) + period3 L (u.1 i))) := by
      have hpair : Measurable fun p : Space3 × (Fin k → Space3) => cons3 p.1 p.2 :=
        measurable_pi_iff.2 fun i => Fin.cases (by simp [cons3]; exact measurable_fst)
          (fun j => by simp [cons3]; exact (measurable_pi_apply j).comp measurable_snd) i
      exact ((measurable_freeKernel3 t).comp (hpair.prodMk
        (measurable_pi_iff.2 fun i => ((measurable_pi_apply (finRotate (k + 1) i)).comp hpair).add_const _))).ennreal_ofReal
    rw [lintegral_prod _ hmeas.aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun X' => ?_
    congr 1
    unfold freeKernel3 freeChainProd
    refine Finset.prod_congr rfl fun i _ => ?_
    have hrot : cons3 x X' (finRotate (k + 1) i) = snoc3 X' x i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [cons3, snoc3]
      · have hfr : finRotate (k + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
        rw [hfr, cons3, snoc3, Fin.cons_succ, Fin.snoc_castSucc]
    dsimp only
    rw [hrot]
  simp_rw [hsplit]
  rw [← lintegral_tsum fun u => by
    refine (Measurable.lintegral_prod_right' (f := fun p : Space3 × (Fin k → Space3) =>
      ENNReal.ofReal (freeChainProd L t p.1 p.1 p.2 u.1)) ?_).aemeasurable
    unfold freeChainProd
    refine (Finset.measurable_prod _ fun i _ => (measurable_heat3 t).comp ?_).ennreal_ofReal
    have h1 : Measurable fun p : Space3 × (Fin k → Space3) => snoc3 p.2 p.1 i :=
      Fin.lastCases (by simp only [snoc3, Fin.snoc_last]; exact measurable_fst)
        (fun j => by simp only [snoc3, Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd) i
    have h2 : Measurable fun p : Space3 × (Fin k → Space3) => cons3 p.1 p.2 i :=
      Fin.cases (by simp only [cons3, Fin.cons_zero]; exact measurable_fst)
        (fun j => by simp only [cons3, Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
    exact (h1.add_const _).sub h2]
  have heq_x : ∀ x : Space3,
      (∑' u : ↑((fun u : Fin (k + 1) → Fin 3 → ℤ => ∑ i, u i) ⁻¹' {w}),
        ∫⁻ X' : Fin k → Space3, ENNReal.ofReal (freeChainProd L t x x X' u.1)
          ∂(Measure.pi fun _ : Fin k => volume.restrict (cell3 L))) =
      ENNReal.ofReal (heat3 (((k : ℝ) + 1) * t) (period3 L w)) := fun x => by
    rw [freeChainProd_fiber_eq hL ht k x x w, freeOpenChain_eq hL ht k x (x + period3 L w),
      add_sub_cancel_left]
  simp_rw [heq_x]
  rw [lintegral_const, Measure.restrict_apply_univ, volume_cell3 hL,
    ← ENNReal.ofReal_mul (heat3_pos (by positivity) _).le,
    ← ENNReal.ofReal_mul (mul_nonneg (heat3_pos (by positivity) _).le (by positivity))]
  congr 1; ring

private theorem scale_heat3_eq {L T ρ : ℝ} (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ)
    {k : ℕ} (hk : 1 ≤ k) (w : Fin 3 → ℤ) :
    L ^ 3 * heat3 ((k : ℝ) * (1 / T)) (period3 L w) =
      boxS ρ L ^ 3 * ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hnorm_sq : ‖period3 L w‖ ^ 2 = L ^ 2 * wnorm w ^ 2 := by
    have hwn : wnorm w ^ 2 = ∑ i : Fin 3, ((w i : ℤ) : ℝ) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hwn, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [period3, Real.norm_eq_abs, sq_abs]; ring
  have hbox3 : boxS ρ L ^ 3 = L ^ 3 * ρ := by
    unfold boxS
    rw [mul_pow, ← Real.rpow_mul_natCast hρ.le]
    norm_num
  have hbox2 : boxS ρ L ^ 2 = L ^ 2 * ρ ^ ((2 : ℝ) / 3) := by
    unfold boxS
    rw [mul_pow, ← Real.rpow_mul_natCast hρ.le]
    norm_num
  have hpref : L ^ 3 * (4 * Real.pi * ((k : ℝ) * (1 / T))) ^ (-(3 / 2 : ℝ)) =
      boxS ρ L ^ 3 * ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) := by
    rw [hbox3]
    unfold betaR
    have h1 : (k : ℝ) * (4 * Real.pi * ρ ^ ((2 : ℝ) / 3) / T) =
        (4 * Real.pi * ((k : ℝ) * (1 / T))) * ρ ^ ((2 : ℝ) / 3) := by ring
    have h2 : ((4 * Real.pi * ((k : ℝ) * (1 / T))) * ρ ^ ((2 : ℝ) / 3)) ^ (-(3 / 2 : ℝ)) =
        (4 * Real.pi * ((k : ℝ) * (1 / T))) ^ (-(3 / 2 : ℝ)) * ρ⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρ.le,
        show ((2 : ℝ) / 3) * (-(3 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1, h2]
    field_simp
  have hexp : -‖period3 L w‖ ^ 2 / (4 * ((k : ℝ) * (1 / T))) =
      -(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)) := by
    rw [hnorm_sq, hbox2]
    unfold betaR
    have hρ23 : 0 < ρ ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hρ _
    field_simp
  unfold heat3
  rw [← mul_assoc, hpref, hexp]

/-- Exact Section 5 cycle-expansion bound for the concrete 3D Bose gas:
`E[W²] ≤ cycleSeries (fun j => (partitionFunction3 v L T j 0).re) N S β`, proved unconditionally
from `planeKernel3_le_free_mul_sub`, Cauchy–Schwarz over disjoint cycles, and the 3D free
`k`-cycle heat-kernel convolution. -/
theorem winding_sq_le_cycleSeries3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (N : ℕ)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    closedSum3 L N (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) /
        (partitionFunction3 v L T N 0).re ≤
      cycleSeries (fun j => (partitionFunction3 v L T j 0).re) N (boxS ρ L) (betaR ρ T) := by
  cases N with
  | zero =>
    have h0 : closedSum3 L 0 (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) = 0 := by
      unfold closedSum3 shiftSum3; simp
    rw [h0, zero_div]
    unfold cycleSeries; simp
  | succ n =>
    have := isFiniteMeasure_cellVol3 hL (n + 1)
    have hfin1 : IsFiniteMeasure (volume.restrict (cell3 L)) := by
      refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
      refine (Metric.isBounded_closedBall (x := (0 : Space3)) (r := 2 * L)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_mem_cell3 hL hz
    set t : ℝ := 1 / T
    have ht : 0 < t := one_div_pos.2 hT
    have hK := isDominated3_planeKernel3 (ι := Fin (n + 1)) hv L ht
    rw [div_le_iff₀ hZ0]
    -- Work in ℝ≥0∞ to apply decoupling, sum_perm_by_cycle, and freeCycleSecond3_eq cleanly
    have hZ0_eq : (partitionFunction3 v L T (n + 1) 0).re =
        closedSum3 L (n + 1) (fun _ => 1) (planeKernel3 v L t) := by
      rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re]
    have hZm_eq : ∀ m : ℕ, ENNReal.ofReal ((partitionFunction3 v L T m 0).re) =
        ((m ! : ℝ≥0∞)⁻¹) * ∑ σ : Equiv.Perm (Fin m), ∑' u : Fin m → Fin 3 → ℤ,
          ∫⁻ X, ENNReal.ofReal (planeKernel3 v L t X (fun i => X (σ i) + period3 L (u i)))
            ∂(Measure.pi fun _ : Fin m => volume.restrict (cell3 L)) := by
      intro m
      have := isFiniteMeasure_cellVol3 hL m
      have hKm := isDominated3_planeKernel3 (ι := Fin m) hv L ht
      rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re, closedSum3, ← inv_factorial_mul_ofReal,
        ← sum_tsum_lintegral3 (isFrame3_closed hL m) hKm hL ht isWeight3_one (fun _ => zero_le_one)]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => tsum_congr fun u => ?_
      rw [ENNReal.ofReal_one, mul_one, cellVol3_eq_pi L m]; rfl
    -- Step 1: Bound LHS in ℝ≥0∞ by (n+1) * (n+1) / (n+1)! * ∑ π windTerm3 ... 0 π
    have hlhs_le :
        ENNReal.ofReal (closedSum3 L (n + 1) (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L t)) ≤
        (((n + 1)! : ℝ≥0∞)⁻¹) * (((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
          ∑ π : Equiv.Perm (Fin (n + 1)), windTerm3 v L t (Fin (n + 1)) 0 π)) := by
      rw [closedSum3, ← inv_factorial_mul_ofReal,
        ← sum_tsum_lintegral3 (isFrame3_closed hL (n + 1)) hK hL ht isWeight3_sq
          (fun _ => sq_nonneg _)]
      refine mul_le_mul' le_rfl ?_
      have hpoint : ∀ π : Equiv.Perm (Fin (n + 1)),
          (∑' u : Fin (n + 1) → Fin 3 → ℤ,
            (∫⁻ X, ENNReal.ofReal (planeKernel3 v L t X (fun i => X (π i) + period3 L (u i)))
              ∂(cellVol3 L (n + 1))) * ENNReal.ofReal ((∑ i, (u i 0 : ℝ)) ^ 2)) ≤
          ((n + 1 : ℕ) : ℝ≥0∞) * ∑ a : Fin (n + 1), windTerm3 v L t (Fin (n + 1)) a π := by
        intro π
        unfold windTerm3
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun u => ?_
        rw [cellVol3_eq_pi L (n + 1), ← Finset.mul_sum, mul_left_comm]
        refine mul_le_mul' le_rfl ?_
        have hcs := sq_sum_le_cycle_weighted π (fun i => (u i 0 : ℝ))
        rw [Fintype.card_fin] at hcs
        refine (ENNReal.ofReal_le_ofReal hcs).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (by positivity) (sq_nonneg _)]
      calc ∑ π : Equiv.Perm (Fin (n + 1)), ∑' u : Fin (n + 1) → Fin 3 → ℤ,
              (∫⁻ X, ENNReal.ofReal (planeKernel3 v L t X (fun i => X (π i) + period3 L (u i)))
                ∂(cellVol3 L (n + 1))) * ENNReal.ofReal ((∑ i, (u i 0 : ℝ)) ^ 2)
          ≤ ∑ π : Equiv.Perm (Fin (n + 1)),
              ((n + 1 : ℕ) : ℝ≥0∞) * ∑ a : Fin (n + 1), windTerm3 v L t (Fin (n + 1)) a π :=
            Finset.sum_le_sum fun π _ => hpoint π
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∑ a : Fin (n + 1),
              ∑ π : Equiv.Perm (Fin (n + 1)), windTerm3 v L t (Fin (n + 1)) a π := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
              ∑ π : Equiv.Perm (Fin (n + 1)), windTerm3 v L t (Fin (n + 1)) 0 π) := by
            congr 1
            have hsym : ∀ a : Fin (n + 1),
                ∑ π : Equiv.Perm (Fin (n + 1)), windTerm3 v L t (Fin (n + 1)) a π =
                ∑ π : Equiv.Perm (Fin (n + 1)), windTerm3 v L t (Fin (n + 1)) 0 π := fun a =>
              sum_perm_marked_eq (windTerm3 v L t) (windTerm3_relabel hv hL ht)
                (Equiv.swap 0 a) 0 a (Equiv.swap_apply_left 0 a)
            simp_rw [hsym]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Step 2: Sort by cycle length k + 1 using sum_perm_by_cycle and decouple via planeKernel3_le_free_mul_sub
    have hdecouple : ∀ (k m : ℕ) (σ : Equiv.Perm (Fin m)),
        windTerm3 v L t (Fin (k + 1) ⊕ Fin m) (Sum.inl 0) (Equiv.sumCongr (finRotate (k + 1)) σ) ≤
          ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * freeCycleSecond3 L t k *
            ∑' uR : Fin m → Fin 3 → ℤ,
              ∫⁻ XR, ENNReal.ofReal (planeKernel3 v L t XR (fun j => XR (σ j) + period3 L (uR j)))
                ∂(Measure.pi fun _ : Fin m => volume.restrict (cell3 L)) := by
      intro k m σ
      set τ : Equiv.Perm (Fin (k + 1) ⊕ Fin m) := Equiv.sumCongr (finRotate (k + 1)) σ
      unfold windTerm3 freeCycleSecond3
      rw [← (Equiv.sumArrowEquivProdArrow (Fin (k + 1)) (Fin m) (Fin 3 → ℤ)).symm.tsum_eq,
        ENNReal.tsum_prod']
      have hpow : ∀ r : ℕ, (τ ^ r) (Sum.inl 0) = Sum.inl (((finRotate (k + 1)) ^ r) 0) := by
        intro r; induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          simp [τ]
      have hrot : ∀ r : ℕ, (hr : r < k + 1) → ((finRotate (k + 1)) ^ r) 0 = ⟨r, hr⟩ := by
        intro r hr; induction r with
        | zero => rfl
        | succ r ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
          simpa using finRotate_of_lt (n := k) (k := r) (by omega)
      have hL_in : ∀ i : Fin (k + 1), τ.SameCycle (Sum.inl 0) (Sum.inl i) := fun i =>
        ⟨(i.val : ℤ), by rw [zpow_natCast, hpow i.val, hrot i.val i.isLt]⟩
      have hR_out : ∀ j : Fin m, ¬ τ.SameCycle (Sum.inl 0) (Sum.inr j) := by
        intro j hsc
        obtain ⟨r, hr⟩ := hsc.exists_nat_pow_eq
        have hx := hr.symm.trans (hpow r)
        cases hx
      have hsc_card : (Finset.univ.filter fun j : Fin (k + 1) ⊕ Fin m =>
          τ.SameCycle (Sum.inl 0) j).card = k + 1 := by
        have hfin : (Finset.univ.filter fun j : Fin (k + 1) ⊕ Fin m =>
            τ.SameCycle (Sum.inl 0) j) = Finset.univ.image Sum.inl := by
          ext j; rcases j with i | j
          · simp [hL_in i]
          · simp [hR_out j]
        rw [hfin, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      have hsc_sum : ∀ (uL : Fin (k + 1) → Fin 3 → ℤ) (uR : Fin m → Fin 3 → ℤ),
          (∑ j : Fin (k + 1) ⊕ Fin m,
            if τ.SameCycle (Sum.inl 0) j then
              ((Equiv.sumArrowEquivProdArrow _ _ _).symm (uL, uR) j 0 : ℝ) else 0) =
          ∑ i : Fin (k + 1), (uL i 0 : ℝ) := by
        intro uL uR
        rw [Fintype.sum_sum_type]
        have h1 : (∑ i : Fin (k + 1), if τ.SameCycle (Sum.inl 0) (Sum.inl i) then
            ((Equiv.sumArrowEquivProdArrow _ _ _).symm (uL, uR) (Sum.inl i) 0 : ℝ) else 0) =
            ∑ i : Fin (k + 1), (uL i 0 : ℝ) :=
          Finset.sum_congr rfl fun i _ => by simp [hL_in i]
        have h2 : (∑ j : Fin m, if τ.SameCycle (Sum.inl 0) (Sum.inr j) then
            ((Equiv.sumArrowEquivProdArrow _ _ _).symm (uL, uR) (Sum.inr j) 0 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hR_out j]
        rw [h1, h2, add_zero]
      rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun uL => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun uR => ?_
      rw [hsc_card, hsc_sum uL uR, ENNReal.ofReal_mul (by positivity), one_div]
      have hdec : ∫⁻ X : Fin (k + 1) ⊕ Fin m → Space3,
          ENNReal.ofReal (planeKernel3 v L t X
            (fun i => X ((Equiv.sumCongr (finRotate (k + 1)) σ) i) +
              period3 L ((Equiv.sumArrowEquivProdArrow _ _ _).symm (uL, uR) i)))
          ∂(Measure.pi fun _ : Fin (k + 1) ⊕ Fin m => volume.restrict (cell3 L)) ≤
        (∫⁻ XL : Fin (k + 1) → Space3,
          ENNReal.ofReal (freeKernel3 t XL (fun i => XL (finRotate (k + 1) i) + period3 L (uL i)))
          ∂(Measure.pi fun _ : Fin (k + 1) => volume.restrict (cell3 L))) *
        (∫⁻ XR : Fin m → Space3,
          ENNReal.ofReal (planeKernel3 v L t XR (fun j => XR (σ j) + period3 L (uR j)))
          ∂(Measure.pi fun _ : Fin m => volume.restrict (cell3 L))) := by
        have hf_m : Measurable fun XL : Fin (k + 1) → Space3 =>
            ENNReal.ofReal (freeKernel3 t XL (fun i => XL (finRotate (k + 1) i) + period3 L (uL i))) :=
          ((measurable_freeKernel3 t).comp (measurable_id.prodMk
            (measurable_pi_iff.2 fun i => (measurable_pi_apply (finRotate (k + 1) i)).add_const _))).ennreal_ofReal
        have hg_m : Measurable fun XR : Fin m → Space3 =>
            ENNReal.ofReal (planeKernel3 v L t XR (fun j => XR (σ j) + period3 L (uR j))) :=
          ((isDominated3_planeKernel3 (ι := Fin m) hv L ht).measurable.comp (measurable_id.prodMk
            (measurable_pi_iff.2 fun j => (measurable_pi_apply (σ j)).add_const _))).ennreal_ofReal
        have hprod := (MeasureTheory.measurePreserving_sumPiEquivProdPi
          (X := fun _ : Fin (k + 1) ⊕ Fin m => Space3)
          (fun _ => volume.restrict (cell3 L))).lintegral_comp_emb
          (MeasurableEquiv.measurableEmbedding _) (fun p =>
            ENNReal.ofReal (freeKernel3 t p.1 (fun i => p.1 (finRotate (k + 1) i) + period3 L (uL i))) *
            ENNReal.ofReal (planeKernel3 v L t p.2 (fun j => p.2 (σ j) + period3 L (uR j))))
        rw [lintegral_prod_mul hf_m.aemeasurable hg_m.aemeasurable] at hprod
        rw [← hprod]
        refine lintegral_mono fun X => ?_
        rw [← ENNReal.ofReal_mul (freeKernel3_pos ht _ _).le]
        exact ENNReal.ofReal_le_ofReal (planeKernel3_le_free_mul_sub hv L ht (k + 1) m X _)
      calc (∫⁻ X, _ ∂_) * (ENNReal.ofReal ((k + 1 : ℕ) : ℝ)⁻¹ * ENNReal.ofReal ((∑ i, (uL i 0 : ℝ)) ^ 2))
          ≤ ((∫⁻ XL, _ ∂_) * (∫⁻ XR, _ ∂_)) *
              (ENNReal.ofReal ((k + 1 : ℕ) : ℝ)⁻¹ * ENNReal.ofReal ((∑ i, (uL i 0 : ℝ)) ^ 2)) :=
            mul_le_mul' hdec le_rfl
        _ = ENNReal.ofReal ((k + 1 : ℕ) : ℝ)⁻¹ *
              ((∫⁻ XL, _ ∂_) * ENNReal.ofReal ((∑ i, (uL i 0 : ℝ)) ^ 2) * (∫⁻ XR, _ ∂_)) := by ring
    -- Step 3: Assemble sum_perm_by_cycle and cancel factorials
    have hcycle_enn :
        ENNReal.ofReal (closedSum3 L (n + 1) (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L t)) ≤
        ((n + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
            freeCycleSecond3 L t k := by
      refine hlhs_le.trans ?_
      rw [sum_perm_by_cycle (windTerm3 v L t) (windTerm3_relabel hv hL ht) n]
      have hterm_le : ∀ k ∈ Finset.range (n + 1),
          n.descFactorial k • ∑ σ : Equiv.Perm (Fin (n - k)),
            windTerm3 v L t (Fin (k + 1) ⊕ Fin (n - k)) (Sum.inl 0)
              (Equiv.sumCongr (finRotate (k + 1)) σ) ≤
          (n ! : ℝ≥0∞) * (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
            freeCycleSecond3 L t k) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        rw [nsmul_eq_mul]
        calc (n.descFactorial k : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin (n - k)),
                windTerm3 v L t (Fin (k + 1) ⊕ Fin (n - k)) (Sum.inl 0)
                  (Equiv.sumCongr (finRotate (k + 1)) σ)
            ≤ (n.descFactorial k : ℝ≥0∞) * ∑ σ : Equiv.Perm (Fin (n - k)),
                (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * freeCycleSecond3 L t k *
                  ∑' uR : Fin (n - k) → Fin 3 → ℤ,
                    ∫⁻ XR, ENNReal.ofReal (planeKernel3 v L t XR (fun j => XR (σ j) + period3 L (uR j)))
                      ∂(Measure.pi fun _ : Fin (n - k) => volume.restrict (cell3 L))) :=
              mul_le_mul' le_rfl (Finset.sum_le_sum fun σ _ => hdecouple k (n - k) σ)
          _ = (n.descFactorial k : ℝ≥0∞) * (((n - k)! : ℝ≥0∞) *
                (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                  ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
                  freeCycleSecond3 L t k)) := by
              rw [← Finset.mul_sum, hZm_eq (n - k)]
              have hfac : ((n - k)! : ℝ≥0∞) * (((n - k)! : ℝ≥0∞)⁻¹) = 1 :=
                ENNReal.mul_inv_cancel (by exact_mod_cast (n - k).factorial_ne_zero)
                  (ENNReal.natCast_ne_top _)
              calc (n.descFactorial k : ℝ≥0∞) * (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                      freeCycleSecond3 L t k * ∑ σ, _)
                  = (n.descFactorial k : ℝ≥0∞) * ((((n - k)! : ℝ≥0∞) * ((n - k)! : ℝ≥0∞)⁻¹) *
                      (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * freeCycleSecond3 L t k * ∑ σ, _)) := by
                    rw [hfac, one_mul]
                _ = _ := by ring
          _ = _ := by
              have hdf : ∀ a b : ℕ, b ≤ a → a.descFactorial b * (a - b)! = a ! := by
                intro a b
                induction b generalizing a with
                | zero => intro _; simp
                | succ b ih =>
                  intro hba
                  cases a with
                  | zero => omega
                  | succ a =>
                    rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ, mul_assoc,
                      ih a (by omega), Nat.factorial_succ]
              rw [← mul_assoc, ← Nat.cast_mul, hdf n k hkn]
      calc (((n + 1)! : ℝ≥0∞)⁻¹) * (((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
              ∑ k ∈ Finset.range (n + 1), _))
          ≤ (((n + 1)! : ℝ≥0∞)⁻¹) * (((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
              ∑ k ∈ Finset.range (n + 1), (n ! : ℝ≥0∞) *
                (ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                  ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
                  freeCycleSecond3 L t k))) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (Finset.sum_le_sum hterm_le)))
        _ = ((((n + 1)! : ℝ≥0∞)⁻¹) * (((n + 1 : ℕ) : ℝ≥0∞) * (n ! : ℝ≥0∞))) *
              (((n + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (n + 1),
                ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                  ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
                  freeCycleSecond3 L t k) := by
            rw [← Finset.mul_sum]; ring
        _ = _ := by
            have hfac_eq : ((n + 1 : ℕ) : ℝ≥0∞) * (n ! : ℝ≥0∞) = ((n + 1)! : ℝ≥0∞) := by
              rw [Nat.factorial_succ, Nat.cast_mul]
            rw [hfac_eq, ENNReal.inv_mul_cancel (by exact_mod_cast (n + 1).factorial_ne_zero)
              (ENNReal.natCast_ne_top _), one_mul]
    -- Step 4: Match RHS with ENNReal.ofReal (cycleSeries * Z_N)
    have hZ_nonneg : ∀ m : ℕ, 0 ≤ (partitionFunction3 v L T m 0).re := fun m => by
      rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re]
      exact closedSum3_nonneg (isDominated3_planeKernel3 hv L ht) fun _ => zero_le_one
    have hsum_w : ∀ k ∈ Finset.Icc 1 (n + 1),
        Summable fun w : Fin 3 → ℤ =>
          if w = 0 then (0 : ℝ) else
            wnorm w ^ 2 * ((1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
                (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
              ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)))) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkt : 0 < (k : ℝ) * t := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        positivity
      have hcoord : ∀ c : Fin 3, Summable fun w : Fin 3 → ℤ =>
          ((w c : ℤ) : ℝ) ^ 2 * heat3 ((k : ℝ) * t) (period3 L w) := by
        intro c
        have h0_sum : Summable fun w : Fin 3 → ℤ =>
            ((w 0 : ℤ) : ℝ) ^ 2 * heat3 ((k : ℝ) * t) (period3 L w) := by
          have h1 := (Equiv.funUnique (Fin 1) (Fin 3 → ℤ)).symm.summable_iff.2
            (summable_windFactor3_mul_shiftBound3 hL hkt 0 1)
          refine Summable.of_nonneg_of_le (fun w => mul_nonneg (sq_nonneg _) (heat3_pos hkt _).le)
            (fun w => ?_) h1
          change _ ≤ windFactor3 (fun _ : Fin 1 => w) * shiftBound3 L ((k : ℝ) * t) 0 (fun _ : Fin 1 => w)
          have hheat_le : heat3 ((k : ℝ) * t) (period3 L w) ≤
              shiftBound3 L ((k : ℝ) * t) 0 (fun _ : Fin 1 => w) := by
            have h0 : ∀ _ : Fin 1, ‖(0 : Space3) - (0 : Space3)‖ ≤ (0 : ℝ) := fun _ => by simp
            have hf := freeKernel3_le_shiftBound3 hkt L h0 (fun _ : Fin 1 => w)
            simpa [freeKernel3] using hf
          have hwf : ((w 0 : ℤ) : ℝ) ^ 2 ≤ windFactor3 (fun _ : Fin 1 => w) := by
            unfold windFactor3; simp
          exact mul_le_mul hwf hheat_le (heat3_pos hkt _).le
            (windFactor3_nonneg (fun _ : Fin 1 => w))
        let eSw : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := Equiv.arrowCongr (Equiv.swap 0 c) (Equiv.refl ℤ)
        refine (eSw.summable_iff.2 h0_sum).congr fun w => ?_
        change ((w (Equiv.swap (0 : Fin 3) c 0) : ℤ) : ℝ) ^ 2 *
            heat3 ((k : ℝ) * t) (period3 L (fun i => w (Equiv.swap 0 c i))) = _
        have hnorm : ‖period3 L (fun i => w (Equiv.swap 0 c i))‖ ^ 2 = ‖period3 L w‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, period3, Real.norm_eq_abs, sq_abs]
          exact Equiv.sum_comp (Equiv.swap (0 : Fin 3) c) fun i => (L * (w i : ℝ)) ^ 2
        simp only [Equiv.swap_apply_left]
        unfold heat3
        rw [hnorm]
      have hsum3 : Summable fun w : Fin 3 → ℤ =>
          (1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
            (partitionFunction3 v L T (n + 1) 0).re) * L ^ 3 *
            (wnorm w ^ 2 * heat3 ((k : ℝ) * t) (period3 L w)) := by
        have hsum_wn : Summable fun w : Fin 3 → ℤ =>
            wnorm w ^ 2 * heat3 ((k : ℝ) * t) (period3 L w) := by
          have htot := summable_sum (s := (Finset.univ : Finset (Fin 3))) fun c _ => hcoord c
          refine htot.congr fun w => ?_
          have hwn : wnorm w ^ 2 = ∑ c : Fin 3, ((w c : ℤ) : ℝ) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hwn, Finset.sum_mul]
        exact hsum_wn.mul_left _
      refine Summable.of_nonneg_of_le (fun w => by
        split_ifs
        · exact le_rfl
        · have : 0 ≤ (partitionFunction3 v L T (n + 1 - k) 0).re / (partitionFunction3 v L T (n + 1) 0).re :=
            div_nonneg (hZ_nonneg _) hZ0.le
          have : 0 ≤ boxS ρ L := (mul_pos hL (Real.rpow_pos_of_pos hρ _)).le
          have : 0 ≤ betaR ρ T := (betaR_pos hρ hT).le
          positivity) (fun w => ?_) hsum3
      split_ifs
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (hZ_nonneg _) hZ0.le))
          (by positivity)) (mul_nonneg (sq_nonneg _) (heat3_pos hkt _).le)
      · have hsc := scale_heat3_eq hL hT hρ hk1 w
        have hrel : wnorm w ^ 2 * ((1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
            (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
            ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)))) =
          (1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
            (partitionFunction3 v L T (n + 1) 0).re) * L ^ 3 *
            (wnorm w ^ 2 * heat3 ((k : ℝ) * t) (period3 L w)) := by
          have : L ^ 3 * heat3 ((k : ℝ) * t) (period3 L w) = _ := hsc
          calc _ = (1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
                (partitionFunction3 v L T (n + 1) 0).re) * wnorm w ^ 2 *
                (boxS ρ L ^ 3 * ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
                  Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)))) := by ring
            _ = (1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
                (partitionFunction3 v L T (n + 1) 0).re) * wnorm w ^ 2 *
                (L ^ 3 * heat3 ((k : ℝ) * t) (period3 L w)) := by rw [← this]
            _ = _ := by ring
        exact le_of_eq hrel
    have hcycle_nn : 0 ≤ cycleSeries (fun j => (partitionFunction3 v L T j 0).re) (n + 1)
        (boxS ρ L) (betaR ρ T) := by
      unfold cycleSeries
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => tsum_nonneg fun w => ?_)
      split_ifs
      · exact le_rfl
      · have : 0 ≤ (partitionFunction3 v L T (n + 1 - k) 0).re / (partitionFunction3 v L T (n + 1) 0).re :=
          div_nonneg (hZ_nonneg _) hZ0.le
        have : 0 ≤ boxS ρ L := (mul_pos hL (Real.rpow_pos_of_pos hρ _)).le
        have : 0 ≤ betaR ρ T := (betaR_pos hρ hT).le
        positivity
    have hrhs_enn :
        ((n + 1 : ℕ) : ℝ≥0∞) * ∑ k ∈ Finset.range (n + 1),
          ENNReal.ofReal ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            ENNReal.ofReal ((partitionFunction3 v L T (n - k) 0).re) *
            freeCycleSecond3 L t k ≤
        ENNReal.ofReal (cycleSeries (fun j => (partitionFunction3 v L T j 0).re) (n + 1)
            (boxS ρ L) (betaR ρ T) * (partitionFunction3 v L T (n + 1) 0).re) := by
      unfold cycleSeries
      have hrhs_rw :
          (((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1), ∑' w : Fin 3 → ℤ,
            if w = 0 then (0 : ℝ) else
              wnorm w ^ 2 * ((1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
                (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
                ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T))))) *
            (partitionFunction3 v L T (n + 1) 0).re =
          ((n + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 (n + 1),
            (partitionFunction3 v L T (n + 1) 0).re * ∑' w : Fin 3 → ℤ,
              if w = 0 then (0 : ℝ) else
                wnorm w ^ 2 * ((1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
                  (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
                  ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
                  Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)))) := by
        rw [mul_assoc, mul_comm _ (partitionFunction3 v L T (n + 1) 0).re, ← Finset.mul_sum]
      rw [hrhs_rw, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg hZ0.le (tsum_nonneg fun w => by
          split_ifs
          · exact le_rfl
          · have : 0 ≤ (partitionFunction3 v L T (n + 1 - k) 0).re / (partitionFunction3 v L T (n + 1) 0).re :=
              div_nonneg (hZ_nonneg _) hZ0.le
            have : 0 ≤ boxS ρ L := (mul_pos hL (Real.rpow_pos_of_pos hρ _)).le
            have : 0 ≤ betaR ρ T := (betaR_pos hρ hT).le
            positivity)]
      refine mul_le_mul' le_rfl ?_
      -- Reindex k ∈ range (n + 1) ↔ k + 1 ∈ Icc 1 (n + 1)
      have hbij : (∑ k ∈ Finset.Icc 1 (n + 1), ENNReal.ofReal ((partitionFunction3 v L T (n + 1) 0).re *
          ∑' w : Fin 3 → ℤ, if w = 0 then (0 : ℝ) else
            wnorm w ^ 2 * ((1 / (k : ℝ)) * ((partitionFunction3 v L T (n + 1 - k) 0).re /
              (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
              ((k : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / ((k : ℝ) * betaR ρ T)))))) =
        ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal ((partitionFunction3 v L T (n + 1) 0).re *
          ∑' w : Fin 3 → ℤ, if w = 0 then (0 : ℝ) else
            wnorm w ^ 2 * ((1 / ((k + 1 : ℕ) : ℝ)) * ((partitionFunction3 v L T (n - k) 0).re /
              (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
              (((k + 1 : ℕ) : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
              Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / (((k + 1 : ℕ) : ℝ) * betaR ρ T))))) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.2 (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have hk1 : k - 1 + 1 = k := by omega
          have hsub : n - (k - 1) = n + 1 - k := by omega
          simp only [hk1, hsub]
      rw [hbij]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem : k + 1 ∈ Finset.Icc 1 (n + 1) :=
        Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.succ_le_succ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))⟩
      rw [freeCycleSecond3_eq hL ht k, ← ENNReal.tsum_mul_left, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg hZ0.le (by
          split_ifs
          · exact le_rfl
          · have : 0 ≤ (partitionFunction3 v L T (n - k) 0).re / (partitionFunction3 v L T (n + 1) 0).re :=
              div_nonneg (hZ_nonneg _) hZ0.le
            have : 0 ≤ boxS ρ L := (mul_pos hL (Real.rpow_pos_of_pos hρ _)).le
            have : 0 ≤ betaR ρ T := (betaR_pos hρ hT).le
            positivity))
          ((hsum_w (k + 1) hk_mem).mul_left _ |>.congr fun w => by
            have hsub : n + 1 - (k + 1) = n - k := by omega
            rw [hsub])]
      refine ENNReal.tsum_le_tsum fun w => ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hZ_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hw0 : w = 0
      · subst hw0; simp
      · simp only [hw0, ↓reduceIte]
        have hsc := scale_heat3_eq hL hT hρ (Nat.succ_le_succ (Nat.zero_le k)) w
        have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hsc]
        have hw_le : (w 0 : ℝ) ^ 2 ≤ wnorm w ^ 2 := by
          have hwn : wnorm w ^ 2 = ∑ c : Fin 3, ((w c : ℤ) : ℝ) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hwn, Fin.sum_univ_three]
          nlinarith [sq_nonneg ((w 1 : ℤ) : ℝ), sq_nonneg ((w 2 : ℤ) : ℝ)]
        have hZ0ne : (partitionFunction3 v L T (n + 1) 0).re ≠ 0 := hZ0.ne'
        have hfac_eq :
            (partitionFunction3 v L T (n + 1) 0).re *
              (wnorm w ^ 2 * ((1 / ((k + 1 : ℕ) : ℝ)) * ((partitionFunction3 v L T (n - k) 0).re /
                (partitionFunction3 v L T (n + 1) 0).re) * boxS ρ L ^ 3 *
                (((k + 1 : ℕ) : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / (((k + 1 : ℕ) : ℝ) * betaR ρ T))))) =
            1 / ((k + 1 : ℕ) : ℝ) * (partitionFunction3 v L T (n - k) 0).re *
              (wnorm w ^ 2 * (boxS ρ L ^ 3 * (((k + 1 : ℕ) : ℝ) * betaR ρ T) ^ (-(3 / 2 : ℝ)) *
                Real.exp (-(Real.pi * boxS ρ L ^ 2 * wnorm w ^ 2 / (((k + 1 : ℕ) : ℝ) * betaR ρ T))))) := by
          field_simp [hZ0ne]
        rw [hfac_eq]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_le ?_)
          (mul_nonneg (by positivity) (hZ_nonneg _))
        have : 0 ≤ boxS ρ L := (mul_pos hL (Real.rpow_pos_of_pos hρ _)).le
        have : 0 ≤ betaR ρ T := (betaR_pos hρ hT).le
        positivity
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcycle_nn hZ0.le)).1
      (hcycle_enn.trans hrhs_enn)

/-- Concrete `SupercriticalInputs` for `partitionFunction3 v L T N`: bundles concrete Lemma 2.1
with the concrete Section 5 cycle-expansion bound. -/
theorem supercriticalInputs_concrete {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (N : ℕ)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    SupercriticalInputs (fun θ => (partitionFunction3 v L T N θ).re)
      (fun j => (partitionFunction3 v L T j 0).re) N (boxS ρ L) cConst (betaR ρ T) := by
  obtain ⟨Ω, mΩ, μ, W, hprob, hW, hZ0', hZ, hint, hmgf⟩ :=
    windingInputs_concrete hv hL hT hρ N hZ0
  refine ⟨Ω, mΩ, μ, W, hprob, hW, hZ0', hZ, hint, hmgf, ?_⟩
  have hmgf' : ∀ t : ℝ, mgf W μ t ≤ Real.exp ((cConst * betaR ρ T * (N : ℝ) / boxS ρ L ^ 2) * t ^ 2) :=
    fun t => by rw [div_mul_eq_mul_div]; exact hmgf t
  obtain ⟨hmean, hsecond⟩ := @winding_moments Ω mΩ μ W hprob _ hint hmgf'
  cases N with
  | zero =>
    have h0 : ∫ ω, W ω ^ 2 ∂μ ≤ 0 := by simpa using hsecond
    have hcyc0 : cycleSeries (fun j => (partitionFunction3 v L T j 0).re) 0 (boxS ρ L) (betaR ρ T) = 0 := by
      unfold cycleSeries; simp
    linarith
  | succ n =>
    have hN : 0 < n + 1 := Nat.succ_pos n
    have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
    have h3 := @lemma_2_1_iii_proof Ω mΩ μ hprob W hW (n + 1) hN L T (boxS ρ L) cConst (betaR ρ T)
      hL hT hS cConst_pos (betaR_pos hρ hT) (scale_relation hρ hT)
      (fun θ => (partitionFunction3 v L T (n + 1) θ).re) hZ0' hZ hint hmgf
    have hZ0_eq : (partitionFunction3 v L T (n + 1) 0).re =
        closedSum3 L (n + 1) (fun _ => 1) (planeKernel3 v L (1 / T)) := by
      rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re]
    have hsf_eq := superfluidFraction3_eq hv hL hT (n + 1) (hZ0_eq ▸ hZ0)
    have hsf_same : superfluidFraction (fun θ => (partitionFunction3 v L T (n + 1) θ).re) (n + 1) L T =
        superfluidFraction3 v L T (n + 1) := rfl
    have hvar_eq : variance W μ = ∫ ω, W ω ^ 2 ∂μ := by
      have hint_sq : Integrable (fun ω => W ω ^ 2) μ := by
        have hdom : Integrable (fun ω => 2 * (Real.exp (1 * W ω) + Real.exp ((-1) * W ω))) μ :=
          ((hint 1).add (hint (-1))).const_mul 2
        refine hdom.mono' (hW.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle_exp : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Real.exp x := fun x hx => by
          have h1 := Real.sum_le_exp_of_nonneg hx 3
          simp [Finset.sum_range_succ, Nat.factorial] at h1
          linarith
        rcases le_total 0 (W ω) with hw | hw
        · have h1 := hle_exp (W ω) hw
          have h2 : 0 < Real.exp ((-1) * W ω) := Real.exp_pos _
          rw [one_mul]
          linarith
        · have h1 := hle_exp (-W ω) (neg_nonneg.2 hw)
          have h2 : 0 < Real.exp (1 * W ω) := Real.exp_pos _
          have hsq : (-W ω) ^ 2 = W ω ^ 2 := neg_sq _
          rw [show (-1 : ℝ) * W ω = -W ω by ring]
          linarith
      rw [variance_eq_sub ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).2 hint_sq)]
      simp [hmean]
    have hW2_eq : ∫ ω, W ω ^ 2 ∂μ =
        closedSum3 L (n + 1) (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) /
          (partitionFunction3 v L T (n + 1) 0).re := by
      have heq : L ^ 2 * (∫ ω, W ω ^ 2 ∂μ) / (2 * T⁻¹ * ((n + 1 : ℕ) : ℝ)) =
          L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) *
            (closedSum3 L (n + 1) (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) /
              (partitionFunction3 v L T (n + 1) 0).re) := by
        rw [← hvar_eq, ← h3.1, hsf_same, hsf_eq, hZ0_eq]
      have hfac : (0 : ℝ) < L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
      have heq2 : L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) * (∫ ω, W ω ^ 2 ∂μ) =
          L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) *
            (closedSum3 L (n + 1) (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) /
              (partitionFunction3 v L T (n + 1) 0).re) := by
        calc _ = L ^ 2 * (∫ ω, W ω ^ 2 ∂μ) / (2 * T⁻¹ * ((n + 1 : ℕ) : ℝ)) := by field_simp
          _ = _ := heq
      exact mul_left_cancel₀ hfac.ne' heq2
    rw [hW2_eq]
    exact winding_sq_le_cycleSeries3 hv hL hT hρ (n + 1) hZ0

/-- **Section 5 `β`-uniformity of the supercritical partition-function ratio bound**:
deduces the `β`-uniform bound `PriceSupercriticalRatio v a` (equation (5.1)) from the cited
pointwise/local `[Pri26, Section 2, Proposition 3, Steps 2–6]` inputs `PriceSupercriticalPointwise v a`:
- Case 1 (`β^{3/2} < 1/2`, i.e., `β < 2^{-2/3}`): uses `Ru(u) → 0` to bound
  `C * (Ru(u)^3 + β * Ru(u)) ≤ C * (Ru(u)^3 + 2^{-2/3} * Ru(u)) ≤ c₀` uniformly over `0 < β < 2^{-2/3}`;
- Case 2 (`β ∈ [2^{-2/3}, (ζ(3/2)/(1 + δ'))^{2/3}]`): covers the compact interval by finitely many
  local neighborhoods (`isCompact_Icc.elim_finite_subcover`) and takes uniform `u₀, C₁, z`. -/
theorem beta_uniform_supercritical_ratio {v : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hPrice : PriceSupercriticalPointwise v a) :
    PriceSupercriticalRatio v a := by
  obtain ⟨⟨C, c₀, C_case1, Ru, hC, hc₀, hC_case1, hRu_nn, hRu_zero, hCase1⟩, hCase2⟩ := hPrice
  intro δ' hδ'
  have hz32 : 0 < zeta32 := by
    unfold zeta32
    have hpos : ∀ k : ℕ, 0 < ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fun k => by positivity
    have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      refine ((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
        Nat.succ_injective).congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_succ]
      rw [Real.rpow_neg (by positivity)]
    exact lt_of_lt_of_le (hpos 0) (hs.le_tsum 0 (fun k _ => (hpos k).le))
  set β_cut : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ))
  have hβ_cut_pos : 0 < β_cut := by positivity
  set β_max : ℝ := (zeta32 / (1 + δ')) ^ ((2 : ℝ) / 3)
  have hβ_max_pos : 0 < β_max := by positivity
  -- Case 1 uniform threshold u₁ > 0 for all 0 < β < β_cut
  have hcomb_zero : Tendsto (fun u => C * (Ru u ^ 3 + β_cut * Ru u)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u => Ru u ^ 3) (𝓝[>] 0) (𝓝 (0 ^ 3)) := hRu_zero.pow 3
    have h2 : Tendsto (fun u => β_cut * Ru u) (𝓝[>] 0) (𝓝 (β_cut * 0)) := hRu_zero.const_mul β_cut
    simpa using (h1.add h2).const_mul C
  have hEv_u1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), C * (Ru u ^ 3 + β_cut * Ru u) ≤ c₀ :=
    hcomb_zero.eventually (Iic_mem_nhds hc₀)
  obtain ⟨u₁, hu₁, hu₁_spec⟩ := Metric.mem_nhdsWithin_iff.1 hEv_u1
  have hu₁_bound : ∀ u : ℝ, 0 < u → u < u₁ → C * (Ru u ^ 3 + β_cut * Ru u) ≤ c₀ := fun u hu0 hu1 =>
    hu₁_spec ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]; exact hu1, hu0⟩
  have hcut_iff : ∀ β : ℝ, 0 < β → (β < β_cut → β ^ ((3 : ℝ) / 2) < 1 / 2) := by
    intro β hβ hlt
    have h1 := Real.rpow_lt_rpow hβ.le hlt (by norm_num : (0 : ℝ) < 3 / 2)
    have h2 : β_cut ^ ((3 : ℝ) / 2) = 1 / 2 := by
      dsimp only [β_cut]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    rwa [h2] at h1
  have hmax_iff : ∀ β : ℝ, 0 < β → 1 + δ' ≤ zeta32 * β ^ (-(3 / 2 : ℝ)) → β ≤ β_max := by
    intro β hβ hge
    have h1 : β ^ ((3 : ℝ) / 2) ≤ zeta32 / (1 + δ') := by
      rw [Real.rpow_neg hβ.le, ← div_eq_mul_inv] at hge
      rw [le_div_iff₀ (by positivity)]
      have hpos : 0 < β ^ ((3 : ℝ) / 2) := by positivity
      have := (le_div_iff₀ hpos).1 hge
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul hβ.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
    exact h2
  have hCase1_apply : ∀ ρ : ℝ, 0 < ρ → a * ρ ^ ((1 : ℝ) / 3) < u₁ →
      ∀ T : ℝ, 0 < T → betaR ρ T < β_cut →
        ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          0 < (partitionFunction3 v p.2 T p.1 0).re ∧
          ∀ k ∈ Finset.Icc 1 p.1,
            (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
              C_case1 * (3 / 4 : ℝ) ^ k := by
    intro ρ hρ hu T hT hβlt
    have hβpos : 0 < betaR ρ T := betaR_pos hρ hT
    have hupos : 0 < a * ρ ^ ((1 : ℝ) / 3) := by positivity
    have hRu0 : 0 ≤ Ru (a * ρ ^ ((1 : ℝ) / 3)) := hRu_nn _ hupos
    have hle_c0 : C * (Ru (a * ρ ^ ((1 : ℝ) / 3)) ^ 3 + betaR ρ T * Ru (a * ρ ^ ((1 : ℝ) / 3))) ≤ c₀ := by
      have h1 : betaR ρ T * Ru (a * ρ ^ ((1 : ℝ) / 3)) ≤ β_cut * Ru (a * ρ ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hβlt.le hRu0
      have h2 := hu₁_bound _ hupos hu
      nlinarith
    exact hCase1 ρ hρ T hT (hcut_iff _ hβpos hβlt) hle_c0
  -- Case 2: compact covering of [β_cut, β_max]
  by_cases hle_cut : β_max < β_cut
  · refine ⟨u₁, hu₁, C_case1, hC_case1, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    intro ρ hρ hu T hT hβge
    have hβpos : 0 < betaR ρ T := betaR_pos hρ hT
    exact hCase1_apply ρ hρ hu T hT (lt_of_le_of_lt (hmax_iff _ hβpos hβge) hle_cut)
  · push Not at hle_cut
    -- Every β₀ ∈ [β_cut, β_max] satisfies 1 < zeta32 * β₀ ^ (-(3/2))
    have hgt1 : ∀ β₀ ∈ Set.Icc β_cut β_max, 0 < β₀ ∧ 1 < zeta32 * β₀ ^ (-(3 / 2 : ℝ)) := by
      intro β₀ hβ₀
      have hβ₀pos : 0 < β₀ := lt_of_lt_of_le hβ_cut_pos hβ₀.1
      refine ⟨hβ₀pos, ?_⟩
      have h1 : β₀ ^ ((3 : ℝ) / 2) ≤ zeta32 / (1 + δ') := by
        have hp := Real.rpow_le_rpow hβ₀pos.le hβ₀.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
        dsimp only [β_max] at hp
        rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hp
        exact hp
      have hpow_pos : 0 < β₀ ^ ((3 : ℝ) / 2) := by positivity
      have h2 : 1 + δ' ≤ zeta32 * β₀ ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hβ₀pos.le, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + δ')).1 h1
        linarith
      linarith
    have hloc : ∀ β₀ : ℝ, ∃ (η u_loc C_loc z_loc : ℝ),
        0 < η ∧ 0 < u_loc ∧ 0 < C_loc ∧ z_loc ∈ Set.Ioo (0 : ℝ) 1 ∧
        (β₀ ∈ Set.Icc β_cut β_max →
          ∀ ρ : ℝ, 0 < ρ → a * ρ ^ ((1 : ℝ) / 3) < u_loc →
            ∀ T : ℝ, 0 < T → |betaR ρ T - β₀| < η →
              ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
                0 < (partitionFunction3 v p.2 T p.1 0).re ∧
                ∀ k ∈ Finset.Icc 1 p.1,
                  (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
                    C_loc * z_loc ^ k) := by
      intro β₀
      by_cases hmem : β₀ ∈ Set.Icc β_cut β_max
      · obtain ⟨hβ₀pos, hβ₀gt⟩ := hgt1 β₀ hmem
        obtain ⟨η, hη, u_loc, hu_loc, C_loc, hC_loc, z_loc, hz_loc, hspec⟩ := hCase2 β₀ hβ₀pos hβ₀gt
        exact ⟨η, u_loc, C_loc, z_loc, hη, hu_loc, hC_loc, hz_loc, fun _ => hspec⟩
      · exact ⟨1, 1, 1, 1 / 2, one_pos, one_pos, one_pos, ⟨by norm_num, by norm_num⟩,
          fun h => absurd h hmem⟩
    let ηf : ℝ → ℝ := fun β₀ => Classical.choose (hloc β₀)
    let uf : ℝ → ℝ := fun β₀ => Classical.choose (Classical.choose_spec (hloc β₀))
    let Cf : ℝ → ℝ := fun β₀ => Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc β₀)))
    let zf : ℝ → ℝ := fun β₀ =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc β₀))))
    have hspecf : ∀ β₀ : ℝ, 0 < ηf β₀ ∧ 0 < uf β₀ ∧ 0 < Cf β₀ ∧ zf β₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (β₀ ∈ Set.Icc β_cut β_max →
          ∀ ρ : ℝ, 0 < ρ → a * ρ ^ ((1 : ℝ) / 3) < uf β₀ →
            ∀ T : ℝ, 0 < T → |betaR ρ T - β₀| < ηf β₀ →
              ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
                0 < (partitionFunction3 v p.2 T p.1 0).re ∧
                ∀ k ∈ Finset.Icc 1 p.1,
                  (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
                    Cf β₀ * zf β₀ ^ k) :=
      fun β₀ => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc β₀))))
    have hcov : Set.Icc β_cut β_max ⊆ ⋃ β₀ ∈ Set.Icc β_cut β_max, Metric.ball β₀ (ηf β₀) := by
      intro β hβ
      exact Set.mem_biUnion hβ (Metric.mem_ball_self (hspecf β).1)
    obtain ⟨S, hSsub, hSfin, hScov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun β₀ _ => Metric.isOpen_ball) hcov
    let Sf : Finset ℝ := hSfin.toFinset
    have hSne : Sf.Nonempty := by
      have hmem : β_cut ∈ Set.Icc β_cut β_max := ⟨le_rfl, hle_cut⟩
      obtain ⟨β₀, hβ₀S, _⟩ := Set.mem_iUnion₂.1 (hScov hmem)
      exact ⟨β₀, hSfin.mem_toFinset.2 hβ₀S⟩
    let u₀ : ℝ := min u₁ (Sf.inf' hSne uf)
    let C₁ : ℝ := max C_case1 (Sf.sup' hSne Cf)
    let z : ℝ := max (3 / 4 : ℝ) (Sf.sup' hSne zf)
    have hu₀ : 0 < u₀ := lt_min hu₁ ((Finset.lt_inf'_iff hSne).2 fun β₀ _ => (hspecf β₀).2.1)
    have hC₁ : 0 < C₁ := lt_of_lt_of_le hC_case1 (le_max_left _ _)
    have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
       max_lt (by norm_num) ((Finset.sup'_lt_iff hSne).2 fun β₀ _ => (hspecf β₀).2.2.2.1.2)⟩
    refine ⟨u₀, hu₀, C₁, hC₁, z, hz, fun ρ hρ hu T hT hβge => ?_⟩
    have hβpos : 0 < betaR ρ T := betaR_pos hρ hT
    have hβle : betaR ρ T ≤ β_max := hmax_iff _ hβpos hβge
    by_cases hlt : betaR ρ T < β_cut
    · have hu1 : a * ρ ^ ((1 : ℝ) / 3) < u₁ := lt_of_lt_of_le hu (min_le_left _ _)
      refine (hCase1_apply ρ hρ hu1 T hT hlt).mono fun p hp => ⟨hp.1, fun k hk => ?_⟩
      refine (hp.2 k hk).trans ?_
      exact mul_le_mul (le_max_left _ _)
        (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) k) (by positivity) hC₁.le
    · push Not at hlt
      have hmemIcc : betaR ρ T ∈ Set.Icc β_cut β_max := ⟨hlt, hβle⟩
      obtain ⟨β₀, hβ₀S, hball⟩ := Set.mem_iUnion₂.1 (hScov hmemIcc)
      have hβ₀Sf : β₀ ∈ Sf := hSfin.mem_toFinset.2 hβ₀S
      have hdist : |betaR ρ T - β₀| < ηf β₀ := by
        simpa [Metric.mem_ball, Real.dist_eq] using hball
      have hu_loc : a * ρ ^ ((1 : ℝ) / 3) < uf β₀ :=
        lt_of_lt_of_le hu ((min_le_right _ _).trans (Finset.inf'_le uf hβ₀Sf))
      have hev := (hspecf β₀).2.2.2.2 (hSsub hβ₀S) ρ hρ hu_loc T hT hdist
      refine hev.mono fun p hp => ⟨hp.1, fun k hk => ?_⟩
      refine (hp.2 k hk).trans ?_
      have hCle : Cf β₀ ≤ C₁ := (Finset.le_sup' Cf hβ₀Sf).trans (le_max_right _ _)
      have hzle : zf β₀ ≤ z := (Finset.le_sup' zf hβ₀Sf).trans (le_max_right _ _)
      have hz0 : 0 ≤ zf β₀ := (hspecf β₀).2.2.2.1.1.le
      exact mul_le_mul hCle (pow_le_pow_left₀ hz0 hzle k) (pow_nonneg hz0 k) hC₁.le

/-- **Concrete Theorem 1.1(b)** for `superfluidFraction3 v L T N`:
for every admissible interaction `(v, a)` (hard spheres or soft repulsive pair potential),
assuming ONLY the cited pointwise/local partition-function ratio bound
`PriceSupercriticalPointwise v a` (`[Pri26, Section 2, Proposition 3, Steps 2–6]`), proves the
`β`-uniform ratio bound via `beta_uniform_supercritical_ratio` and yields `0 ≤ f_s ≤ C L⁵ e^{-γ L}`
and `f_s → 0` for all `T ≥ (1 + ε) T_id(ρ)`. -/
theorem thm_1_1_b_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hPrice : PriceSupercriticalPointwise v a) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, ∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
      (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        0 ≤ superfluidFraction3 v p.2 T p.1 ∧
        superfluidFraction3 v p.2 T p.1 ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
      Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0) := by
  have ha : 0 < a := by
    rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact h2.scat_pos
  have hUnif : PriceSupercriticalRatio v a := beta_uniform_supercritical_ratio ha hPrice
  have hvm : Measurable v := IsAdmissibleInteraction.measurable hv
  set δ' : ℝ := (1 + ε) ^ ((3 : ℝ) / 2) - 1
  have h1ε : (1 : ℝ) < 1 + ε := by linarith [hε.1]
  have hδ' : 0 < δ' := by
    have : (1 : ℝ) < (1 + ε) ^ ((3 : ℝ) / 2) := Real.one_lt_rpow h1ε (by norm_num)
    linarith
  obtain ⟨u₀, hu₀, C₁, hC₁, z, hz, hrat⟩ := hUnif δ' hδ'
  refine ⟨(u₀ / a) ^ (3 : ℕ), by positivity, fun ρ hρ T hT => ?_⟩
  have hz32 : 0 < zeta32 := by
    unfold zeta32
    have hpos : ∀ k : ℕ, 0 < ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := fun k => by positivity
    have hs : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      refine ((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).comp_injective
        Nat.succ_injective).congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_succ]
      rw [Real.rpow_neg (by positivity)]
    exact lt_of_lt_of_le (hpos 0) (hs.le_tsum 0 (fun k _ => (hpos k).le))
  have hTid : 0 < Tid ρ := by
    have hρ0 := hρ.1
    unfold Tid
    have hpi := Real.pi_pos
    positivity
  have hTpos : 0 < T := lt_of_lt_of_le (mul_pos (by linarith [hε.1]) hTid) hT
  have hu : a * ρ ^ ((1 : ℝ) / 3) < u₀ := by
    have h1 : ρ ^ ((1 : ℝ) / 3) < u₀ / a := by
      have hlt : ρ ^ ((1 : ℝ) / 3) < ((u₀ / a) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow hρ.1.le hρ.2 (by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
        show (3 : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hlt
    rw [mul_comm]
    exact (lt_div_iff₀ ha).1 h1
  have hbeta : 1 + δ' ≤ zeta32 * (betaR ρ T) ^ (-(3 / 2 : ℝ)) := by
    have hρ0 := hρ.1
    have hpi := Real.pi_pos
    have hrel : zeta32 * (betaR ρ T) ^ (-(3 / 2 : ℝ)) = (T / Tid ρ) ^ ((3 : ℝ) / 2) := by
      unfold betaR Tid
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity),
        show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_mul (by positivity),
        show ((2 : ℝ) / 3) * ((3 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
      have h4p : 0 < (4 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      have hpip : 0 < Real.pi ^ ((3 : ℝ) / 2) := by positivity
      field_simp
    rw [hrel]
    have hdiv : 1 + ε ≤ T / Tid ρ := (le_div_iff₀ hTid).2 hT
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 3 / 2)
    dsimp only [δ']
    linarith
  have hev := hrat ρ hρ.1 hu T hTpos hbeta
  have hratio : ∃ C1 > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      ∀ k ∈ Finset.Icc 1 p.1,
        (partitionFunction3 v p.2 T (p.1 - k) 0).re / (partitionFunction3 v p.2 T p.1 0).re ≤
          C1 * z ^ k :=
    ⟨C₁, hC₁, z, hz, hev.mono fun _ hp => hp.2⟩
  have hcyc : ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      SupercriticalInputs (fun θ => (partitionFunction3 v p.2 T p.1 θ).re)
        (fun j => (partitionFunction3 v p.2 T j 0).re) p.1 (boxS ρ p.2) cConst (betaR ρ T) := by
    filter_upwards [hev, eventually_positive_system hρ.1] with p hp hpos
    exact supercriticalInputs_concrete hvm hpos.2 hTpos hρ.1 p.1 hp.1
  exact thm_1_1_b_proof (fun N L T θ => (partitionFunction3 v L T N θ).re) ρ T hρ.1 hTpos
    hratio hcyc

end BoseSuperfluid.Model3D
