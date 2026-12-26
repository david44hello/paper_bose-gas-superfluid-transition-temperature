-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.GasLimitPartition3
public import BoseSuperfluid.Proofs.Curvature
public import BoseSuperfluid.Proofs.Transition
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Lemma 2.1 (i)–(iii) for the 3D continuum Bose gas

Establishes the exact Pollock–Ceperley winding-variance identity, twisted partition-function
representation, and universal sub-Gaussian winding bound `E[e^{tW}] ≤ exp(c β N t² / S²)`
directly for `partitionFunction3 v L T N θ` and `superfluidFraction3 v L T N`, for both hard
spheres and bounded measurable nonnegative radial finite-range pair potentials.

The sub-Gaussian bound is proved on the even-step Trotter grid `gridKernel3` via the symmetric
kernel `symGrid3`, simultaneous linear bridge shear, and one-line AM-GM on the semigroup
factorization `symGrid3 (2r - 1) = comp (symGrid3 (r - 1)) (symGrid3 (r - 1))`, then passed to
`planeKernel3` by dominated convergence (`nonneg_of_grid3`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Nat

namespace BoseSuperfluid.Model3D

open Limit Trotter

/-- The symmetrized Trotter grid kernel `e^{(h/2) U(X)} gridKernel3(U, h, j, X, Y) e^{-(h/2) U(Y)}`.
At `j = 0` it equals `e^{-(h/2) U(X)} freeKernel3(h, X, Y) e^{-(h/2) U(Y)}`, which is symmetric in
`(X, Y)`. On periodic/permutation-invariant endpoints `Y = X ∘ σ + L u`, `U Y = U X`, so
`symGrid3` agrees identically with `gridKernel3`. -/
def symGrid3 {n : ℕ} (U : (Fin n → Space3) → ℝ) (h : ℝ) (j : ℕ) (X Y : Fin n → Space3) : ℝ :=
  Real.exp ((h / 2) * U X) * gridKernel3 U h j X Y * Real.exp (-(h / 2) * U Y)

/-- Sector weight for total first-coordinate winding `m : ℤ` in the 3D canonical gas. -/
def sectorWeight3 (v : ℝ → ℝ≥0∞) (L T : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  closedSum3 L n (fun u => if (∑ i : Fin n, u i 0) = m then (1 : ℝ) else 0)
    (planeKernel3 v L (1 / T))

/-- The concrete canonical winding probability measure on `ℝ` (supported on `ℤ`) for the 3D gas. -/
def windingMeasure3 (v : ℝ → ℝ≥0∞) (L T : ℝ) (n : ℕ) : Measure ℝ :=
  let Z0 := closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T))
  Measure.sum fun m : ℤ => ENNReal.ofReal (sectorWeight3 v L T n m / Z0) • Measure.dirac (m : ℝ)

/-! ### Elementary period, translation, permutation, and shear identities -/

private def e1 : Space3 := WithLp.toLp 2 fun k : Fin 3 => if k = 0 then (1 : ℝ) else 0

private def shift1 {n : ℕ} (c : ℝ) (X : Fin n → Space3) : Fin n → Space3 :=
  fun i => X i + c • e1

private theorem period3_add (L : ℝ) (u w : Fin 3 → ℤ) :
    period3 L (u + w) = period3 L u + period3 L w := by
  ext i; simp [period3, mul_add]

private theorem period3_neg (L : ℝ) (u : Fin 3 → ℤ) : period3 L (-u) = -period3 L u := by
  ext i; simp [period3]

private theorem period3_sub (L : ℝ) (u w : Fin 3 → ℤ) :
    period3 L (u - w) = period3 L u - period3 L w := by
  ext i; simp [period3, mul_sub]

private theorem torusNorm3_neg (L : ℝ) (z : Space3) : torusNorm3 L (-z) = torusNorm3 L z := by
  unfold torusNorm3
  refine (Equiv.iInf_congr (Equiv.neg (Fin 3 → ℤ)) fun u => ?_).symm
  change ‖-z + period3 L (-u)‖ = ‖z + period3 L u‖
  rw [period3_neg, ← neg_add, norm_neg]

private theorem torusNorm3_add_period (L : ℝ) (z : Space3) (u : Fin 3 → ℤ) :
    torusNorm3 L (z + period3 L u) = torusNorm3 L z := by
  unfold torusNorm3
  refine Equiv.iInf_congr (Equiv.addLeft u) fun w => ?_
  rw [Equiv.coe_addLeft, period3_add, add_assoc]

private theorem heat3_neg (t : ℝ) (z : Space3) : heat3 t (-z) = heat3 t z := by
  simp [heat3, norm_neg]

private theorem heat3_shear {h : ℝ} (hh : 0 < h) (a : ℝ) (x y : Space3) :
    Real.exp (a * (y 0 - x 0)) * heat3 h (y - x) =
      Real.exp (h * a ^ 2) * heat3 h ((y + (-2 * h * a) • e1) - x) := by
  unfold heat3
  have h1 : Real.exp (a * (y 0 - x 0)) * ((4 * Real.pi * h) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-‖y - x‖ ^ 2 / (4 * h))) =
      (4 * Real.pi * h) ^ (-(3 / 2 : ℝ)) *
        Real.exp (a * (y 0 - x 0) + -‖y - x‖ ^ 2 / (4 * h)) := by
    rw [Real.exp_add]; ring
  have h2 : Real.exp (h * a ^ 2) * ((4 * Real.pi * h) ^ (-(3 / 2 : ℝ)) *
      Real.exp (-‖(y + (-2 * h * a) • e1) - x‖ ^ 2 / (4 * h))) =
      (4 * Real.pi * h) ^ (-(3 / 2 : ℝ)) *
        Real.exp (h * a ^ 2 + -‖(y + (-2 * h * a) • e1) - x‖ ^ 2 / (4 * h)) := by
    rw [Real.exp_add]; ring
  rw [h1, h2]
  congr 2
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1]
  change a * (y 0 - x 0) + -((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2) / (4 * h) =
    h * a ^ 2 + -((y 0 + -2 * h * a * 1 - x 0) ^ 2 + (y 1 + -2 * h * a * 0 - x 1) ^ 2 +
      (y 2 + -2 * h * a * 0 - x 2) ^ 2) / (4 * h)
  field_simp
  ring

private theorem energy3_shift1 {n : ℕ} (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (c : ℝ)
    (X : Fin n → Space3) : energy3 v L m (shift1 c X) = energy3 v L m X := by
  unfold energy3 shift1
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · simp [add_sub_add_right_eq_sub]

private theorem energy3_perm {n : ℕ} (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (σ : Equiv.Perm (Fin n))
    (X : Fin n → Space3) : energy3 v L m (X ∘ σ) = energy3 v L m X := by
  unfold energy3
  congr 1
  dsimp only [Function.comp_apply]
  rw [← Equiv.sum_comp σ fun i => ∑ j : Fin n, if i = j then (0 : ℝ) else
    (min (v (torusNorm3 L (X i - X j))) m).toReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ fun j => if σ i = j then (0 : ℝ) else
    (min (v (torusNorm3 L (X (σ i) - X j))) m).toReal]
  refine Finset.sum_congr rfl fun j _ => by simp

private theorem energy3_period {n : ℕ} (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ)
    (u : Fin n → Fin 3 → ℤ) (X : Fin n → Space3) :
    energy3 v L m (fun i => X i + period3 L (u i)) = energy3 v L m X := by
  unfold energy3
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · have h : (X i + period3 L (u i)) - (X j + period3 L (u j)) =
        (X i - X j) + period3 L (u i - u j) := by
      rw [period3_sub]; abel
    rw [h, torusNorm3_add_period]

private theorem freeKernel3_shift1 {n : ℕ} (h c : ℝ) (X Y : Fin n → Space3) :
    freeKernel3 h (shift1 c X) (shift1 c Y) = freeKernel3 h X Y := by
  unfold freeKernel3 shift1
  refine Finset.prod_congr rfl fun i _ => by simp [add_sub_add_right_eq_sub]

private theorem freeKernel3_symm {n : ℕ} (h : ℝ) (X Y : Fin n → Space3) :
    freeKernel3 h X Y = freeKernel3 h Y X := by
  unfold freeKernel3
  refine Finset.prod_congr rfl fun i _ => by rw [← heat3_neg, neg_sub]

private theorem freeKernel3_perm {n : ℕ} (h : ℝ) (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Space3) :
    freeKernel3 h (X ∘ σ) (Y ∘ σ) = freeKernel3 h X Y := by
  unfold freeKernel3
  exact Equiv.prod_comp σ fun i => heat3 h (Y i - X i)

private theorem freeKernel3_period {n : ℕ} (h L : ℝ) (u : Fin n → Fin 3 → ℤ) (X Y : Fin n → Space3) :
    freeKernel3 h (fun i => X i + period3 L (u i)) (fun i => Y i + period3 L (u i)) =
      freeKernel3 h X Y := by
  unfold freeKernel3
  refine Finset.prod_congr rfl fun i _ => by simp [add_sub_add_right_eq_sub]

private theorem freeKernel3_shear {n : ℕ} {h : ℝ} (hh : 0 < h) (a : ℝ) (X Y : Fin n → Space3) :
    Real.exp (a * ∑ i : Fin n, (Y i 0 - X i 0)) * freeKernel3 h X Y =
      Real.exp ((n : ℝ) * h * a ^ 2) * freeKernel3 h X (shift1 (-2 * h * a) Y) := by
  unfold freeKernel3 shift1
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [heat3_shear hh a]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul]
  congr 2; ring

private theorem gridKernel3_shift_both {n : ℕ} (v : ℝ → ℝ≥0∞) (L h c : ℝ) (m j : ℕ)
    (X Y : Fin n → Space3) :
    gridKernel3 (energy3 v L m) h j (shift1 c X) (shift1 c Y) =
      gridKernel3 (energy3 v L m) h j X Y := by
  induction j generalizing X with
  | zero => simp only [gridKernel3, energy3_shift1, freeKernel3_shift1]
  | succ j ih =>
    simp only [gridKernel3, energy3_shift1]
    congr 1
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n =>
        MeasurableEquiv.addRight (c • e1)) volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_add_right volume (c • e1)
    rw [← hmp.integral_comp' (g := fun Q =>
      freeKernel3 h (shift1 c X) Q * gridKernel3 (energy3 v L m) h j Q (shift1 c Y))]
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    change freeKernel3 h (shift1 c X) (shift1 c Q) *
      gridKernel3 (energy3 v L m) h j (shift1 c Q) (shift1 c Y) = _
    rw [freeKernel3_shift1, ih Q]

private theorem gridKernel3_perm {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ)
    (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Space3) :
    gridKernel3 (energy3 v L m) h j (X ∘ σ) (Y ∘ σ) =
      gridKernel3 (energy3 v L m) h j X Y := by
  induction j generalizing X with
  | zero => simp only [gridKernel3, energy3_perm, freeKernel3_perm]
  | succ j ih =>
    simp only [gridKernel3, energy3_perm]
    congr 1
    have hmp : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) σ.symm) volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Space3)) σ.symm
    rw [← hmp.integral_comp' (g := fun Q =>
      freeKernel3 h (X ∘ σ) Q * gridKernel3 (energy3 v L m) h j Q (Y ∘ σ))]
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    have hQ : MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) σ.symm Q = Q ∘ σ := by
      ext i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    dsimp only
    rw [hQ, freeKernel3_perm, ih Q]

private theorem gridKernel3_period {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ)
    (u : Fin n → Fin 3 → ℤ) (X Y : Fin n → Space3) :
    gridKernel3 (energy3 v L m) h j (fun i => X i + period3 L (u i))
        (fun i => Y i + period3 L (u i)) =
      gridKernel3 (energy3 v L m) h j X Y := by
  induction j generalizing X with
  | zero => simp only [gridKernel3, energy3_period, freeKernel3_period]
  | succ j ih =>
    simp only [gridKernel3, energy3_period]
    congr 1
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight fun i : Fin n =>
        MeasurableEquiv.addRight (period3 L (u i))) volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun i => measurePreserving_add_right volume _
    rw [← hmp.integral_comp' (g := fun Q =>
      freeKernel3 h (fun i => X i + period3 L (u i)) Q *
        gridKernel3 (energy3 v L m) h j Q (fun i => Y i + period3 L (u i)))]
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    change freeKernel3 h (fun i => X i + period3 L (u i)) (fun i => Q i + period3 L (u i)) *
      gridKernel3 (energy3 v L m) h j (fun i => Q i + period3 L (u i))
        (fun i => Y i + period3 L (u i)) = _
    rw [freeKernel3_period, ih Q]

private theorem gridKernel3_shear {n : ℕ} (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 < h)
    (m j : ℕ) (a : ℝ) (X Y : Fin n → Space3) :
    Real.exp (a * ∑ i : Fin n, (Y i 0 - X i 0)) * gridKernel3 (energy3 v L m) h j X Y =
      Real.exp ((n : ℝ) * ((j : ℝ) + 1) * h * a ^ 2) *
        gridKernel3 (energy3 v L m) h j X (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y) := by
  induction j generalizing X with
  | zero =>
    simp only [gridKernel3, Nat.cast_zero, zero_add, mul_one]
    calc Real.exp (a * ∑ i, (Y i 0 - X i 0)) * (Real.exp (-h * energy3 v L m X) * freeKernel3 h X Y)
        = Real.exp (-h * energy3 v L m X) * (Real.exp (a * ∑ i, (Y i 0 - X i 0)) * freeKernel3 h X Y) := by ring
      _ = Real.exp (-h * energy3 v L m X) * (Real.exp ((n : ℝ) * h * a ^ 2) *
            freeKernel3 h X (shift1 (-2 * h * a) Y)) := by rw [freeKernel3_shear hh a X Y]
      _ = _ := by ring
  | succ j ih =>
    simp only [gridKernel3]
    rw [← mul_assoc, mul_comm (Real.exp (a * ∑ i, (Y i 0 - X i 0))), mul_assoc, ← integral_const_mul]
    have hsplit : ∀ Q : Fin n → Space3,
        Real.exp (a * ∑ i, (Y i 0 - X i 0)) *
          (freeKernel3 h X Q * gridKernel3 (energy3 v L m) h j Q Y) =
        Real.exp ((n : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * h * a ^ 2) *
          (freeKernel3 h X (shift1 (-2 * h * a) Q) *
            gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y)) := by
      intro Q
      have hsum : a * ∑ i, (Y i 0 - X i 0) =
          a * ∑ i, (Q i 0 - X i 0) + a * ∑ i, (Y i 0 - Q i 0) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, Real.exp_add]
      calc Real.exp (a * ∑ i, (Q i 0 - X i 0)) * Real.exp (a * ∑ i, (Y i 0 - Q i 0)) *
            (freeKernel3 h X Q * gridKernel3 (energy3 v L m) h j Q Y)
          = (Real.exp (a * ∑ i, (Q i 0 - X i 0)) * freeKernel3 h X Q) *
            (Real.exp (a * ∑ i, (Y i 0 - Q i 0)) * gridKernel3 (energy3 v L m) h j Q Y) := by ring
        _ = (Real.exp ((n : ℝ) * h * a ^ 2) * freeKernel3 h X (shift1 (-2 * h * a) Q)) *
            (Real.exp ((n : ℝ) * ((j : ℝ) + 1) * h * a ^ 2) *
              gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y)) := by
            rw [freeKernel3_shear hh a X Q, ih Q]
        _ = (Real.exp ((n : ℝ) * h * a ^ 2) * Real.exp ((n : ℝ) * ((j : ℝ) + 1) * h * a ^ 2)) *
            (freeKernel3 h X (shift1 (-2 * h * a) Q) *
              gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y)) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2; push_cast; ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n =>
        MeasurableEquiv.addRight ((2 * h * a) • e1)) volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_add_right volume _
    rw [← hmp.integral_comp' (g := fun Q =>
      freeKernel3 h X (shift1 (-2 * h * a) Q) *
        gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y))]
    have hchg : ∀ Q : Fin n → Space3,
        freeKernel3 h X (shift1 (-2 * h * a) (shift1 (2 * h * a) Q)) *
          gridKernel3 (energy3 v L m) h j (shift1 (2 * h * a) Q)
            (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y) =
        freeKernel3 h X Q *
          gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * (((j + 1 : ℕ) : ℝ) + 1) * h * a) Y) := by
      intro Q
      have h1 : shift1 (-2 * h * a) (shift1 (2 * h * a) Q) = Q := by
        funext i; unfold shift1; rw [add_assoc, ← add_smul]; norm_num
      have h2 : shift1 (-2 * ((j : ℝ) + 1) * h * a) Y =
          shift1 (2 * h * a) (shift1 (-2 * (((j + 1 : ℕ) : ℝ) + 1) * h * a) Y) := by
        funext i; unfold shift1; rw [add_assoc, ← add_smul]; congr 2; push_cast; ring
      rw [h1, h2, gridKernel3_shift_both]
    have hint_eq : (∫ Q, freeKernel3 h X
          (shift1 (-2 * h * a) ((MeasurableEquiv.piCongrRight fun _ : Fin n =>
            MeasurableEquiv.addRight ((2 * h * a) • e1)) Q)) *
        gridKernel3 (energy3 v L m) h j ((MeasurableEquiv.piCongrRight fun _ : Fin n =>
          MeasurableEquiv.addRight ((2 * h * a) • e1)) Q)
          (shift1 (-2 * ((j : ℝ) + 1) * h * a) Y)) =
        ∫ Q, freeKernel3 h X Q *
          gridKernel3 (energy3 v L m) h j Q (shift1 (-2 * (((j + 1 : ℕ) : ℝ) + 1) * h * a) Y) :=
      integral_congr_ae (ae_of_all _ fun Q => hchg Q)
    rw [hint_eq]
    ring

/-! ### Symmetrized grid kernel `symGrid3`: semigroup, symmetry, and domination -/

private theorem symGrid3_eq_gridKernel3_of_U_eq {n : ℕ} {U : (Fin n → Space3) → ℝ} {h : ℝ}
    {j : ℕ} {X Y : Fin n → Space3} (hXY : U Y = U X) :
    symGrid3 U h j X Y = gridKernel3 U h j X Y := by
  unfold symGrid3
  rw [hXY, mul_right_comm, ← Real.exp_add]
  have : (h / 2) * U X + -(h / 2) * U X = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

private theorem innerKernel_bounds {n : ℕ} {U : (Fin n → Space3) → ℝ} (hU0 : ∀ X, 0 ≤ U X)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (X Y : Fin n → Space3) :
    0 ≤ innerKernel U h j X Y ∧ innerKernel U h j X Y ≤ freeKernel3 (((j : ℝ) + 1) * h) X Y := by
  cases j with
  | zero =>
    simp only [innerKernel, Nat.cast_zero, zero_add, one_mul]
    exact ⟨(freeKernel3_pos hh X Y).le, le_rfl⟩
  | succ j =>
    have hj : 0 < ((j : ℝ) + 1) * h := by positivity
    have h0 : ∀ Q, 0 ≤ freeKernel3 h X Q * gridKernel3 U h j Q Y := fun Q =>
      mul_nonneg (freeKernel3_pos hh X Q).le (Trotter.grid_bounds hU0 hh j Q Y).1
    refine ⟨integral_nonneg h0, ?_⟩
    have ht : (((j + 1 : ℕ) : ℝ) + 1) * h = h + ((j : ℝ) + 1) * h := by
      simp only [Nat.cast_add, Nat.cast_one]; ring
    rw [ht, ← integral_freeKernel3_mul hh hj]
    exact integral_mono_of_nonneg (ae_of_all _ h0) (integrable_freeKernel3_mul hh hj X Y)
      (ae_of_all _ fun Q =>
        mul_le_mul_of_nonneg_left (Trotter.grid_bounds hU0 hh j Q Y).2 (freeKernel3_pos hh X Q).le)

private theorem symGrid3_bounds {n : ℕ} {U : (Fin n → Space3) → ℝ} (hU0 : ∀ X, 0 ≤ U X)
    {h : ℝ} (hh : 0 < h) (j : ℕ) (X Y : Fin n → Space3) :
    0 ≤ symGrid3 U h j X Y ∧ symGrid3 U h j X Y ≤ freeKernel3 (((j : ℝ) + 1) * h) X Y := by
  have hrewrite : symGrid3 U h j X Y =
      Real.exp (-(h / 2) * U X) * innerKernel U h j X Y * Real.exp (-(h / 2) * U Y) := by
    unfold symGrid3
    rw [Trotter.gridKernel3_eq, ← mul_assoc, ← Real.exp_add]
    have h0 : (h / 2) * U X + -h * U X = -(h / 2) * U X := by ring
    rw [h0]
  rw [hrewrite]
  have h1 : Real.exp (-(h / 2) * U X) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hU0 X])
  have h2 : Real.exp (-(h / 2) * U Y) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [hU0 Y])
  have hin := innerKernel_bounds hU0 hh j X Y
  refine ⟨mul_nonneg (mul_nonneg (Real.exp_pos _).le hin.1) (Real.exp_pos _).le, ?_⟩
  have ha : Real.exp (-(h / 2) * U X) * innerKernel U h j X Y ≤ innerKernel U h j X Y :=
    mul_le_of_le_one_left hin.1 h1
  exact (mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hin.1) h2).trans (ha.trans hin.2)

private theorem dominated_symGrid3 {n : ℕ} {U : (Fin n → Space3) → ℝ} (hU : Measurable U)
    (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j : ℕ) :
    Dominated 1 (((j : ℝ) + 1) * h) (symGrid3 U h j) := by
  refine ⟨?_, fun X Y => ?_⟩
  · unfold symGrid3 Function.uncurry
    have hm := Trotter.measurable_grid hU h j
    have h1 : Measurable fun p : (Fin n → Space3) × (Fin n → Space3) =>
        Real.exp ((h / 2) * U p.1) := (measurable_const.mul (hU.comp measurable_fst)).exp
    have h2 : Measurable fun p : (Fin n → Space3) × (Fin n → Space3) =>
        Real.exp (-(h / 2) * U p.2) := (measurable_const.mul (hU.comp measurable_snd)).exp
    exact (h1.mul hm).mul h2
  · have hb := symGrid3_bounds hU0 hh j X Y
    rw [abs_of_nonneg hb.1, one_mul]
    exact hb.2

private theorem symGrid3_succ {n : ℕ} (U : (Fin n → Space3) → ℝ) (h : ℝ) (j : ℕ)
    (X Y : Fin n → Space3) :
    symGrid3 U h (j + 1) X Y = Trotter.comp (symGrid3 U h 0) (symGrid3 U h j) X Y := by
  unfold symGrid3 Trotter.comp
  simp only [gridKernel3]
  rw [← mul_assoc, ← Real.exp_add, ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun Q => ?_)
  have h1 : Real.exp ((h / 2) * U X + -h * U X) = Real.exp ((h / 2) * U X) * Real.exp (-h * U X) :=
    Real.exp_add _ _
  have h2 : Real.exp (-(h / 2) * U Q) * Real.exp ((h / 2) * U Q) = 1 := by
    rw [← Real.exp_add]
    have h0 : -(h / 2) * U Q + (h / 2) * U Q = 0 := by ring
    rw [h0, Real.exp_zero]
  rw [h1]
  calc Real.exp ((h / 2) * U X) * Real.exp (-h * U X) *
        (freeKernel3 h X Q * gridKernel3 U h j Q Y) * Real.exp (-(h / 2) * U Y)
      = Real.exp ((h / 2) * U X) * Real.exp (-h * U X) * freeKernel3 h X Q *
        (Real.exp (-(h / 2) * U Q) * Real.exp ((h / 2) * U Q)) *
        gridKernel3 U h j Q Y * Real.exp (-(h / 2) * U Y) := by rw [h2]; ring
    _ = _ := by ring

private theorem symGrid3_add {n : ℕ} {U : (Fin n → Space3) → ℝ} (hU : Measurable U)
    (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j₁ j₂ : ℕ) (X Y : Fin n → Space3) :
    symGrid3 U h (j₁ + j₂ + 1) X Y = Trotter.comp (symGrid3 U h j₁) (symGrid3 U h j₂) X Y := by
  induction j₁ generalizing X with
  | zero =>
    simpa [Nat.zero_add] using symGrid3_succ U h j₂ X Y
  | succ j₁ ih =>
    have hidx : j₁ + 1 + j₂ + 1 = (j₁ + j₂ + 1) + 1 := by omega
    rw [hidx, symGrid3_succ]
    have heq : Trotter.comp (symGrid3 U h 0) (symGrid3 U h (j₁ + j₂ + 1)) X Y =
        Trotter.comp (symGrid3 U h 0) (Trotter.comp (symGrid3 U h j₁) (symGrid3 U h j₂)) X Y := by
      unfold Trotter.comp
      refine integral_congr_ae (ae_of_all _ fun Q => by dsimp only; rw [ih Q]; rfl)
    rw [heq]
    have hassoc := Dominated.comp_assoc
      (dominated_symGrid3 hU hU0 hh 0) (dominated_symGrid3 hU hU0 hh j₁)
      (dominated_symGrid3 hU hU0 hh j₂) (by positivity) (by positivity) (by positivity) X Y
    rw [hassoc]
    unfold Trotter.comp
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    change Trotter.comp (symGrid3 U h 0) (symGrid3 U h j₁) X Q * symGrid3 U h j₂ Q Y =
      symGrid3 U h (j₁ + 1) X Q * symGrid3 U h j₂ Q Y
    rw [← symGrid3_succ U h j₁ X Q]

private theorem symGrid3_symm {n : ℕ} {U : (Fin n → Space3) → ℝ} (hU : Measurable U)
    (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j : ℕ) (X Y : Fin n → Space3) :
    symGrid3 U h j X Y = symGrid3 U h j Y X := by
  induction j generalizing X Y with
  | zero =>
    unfold symGrid3
    simp only [gridKernel3]
    rw [freeKernel3_symm h X Y]
    have hx : Real.exp ((h / 2) * U X) * Real.exp (-h * U X) = Real.exp (-(h / 2) * U X) := by
      rw [← Real.exp_add]; congr 1; ring
    have hy : Real.exp ((h / 2) * U Y) * Real.exp (-h * U Y) = Real.exp (-(h / 2) * U Y) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp ((h / 2) * U X) * (Real.exp (-h * U X) * freeKernel3 h Y X) * Real.exp (-(h / 2) * U Y)
        = (Real.exp ((h / 2) * U X) * Real.exp (-h * U X)) * freeKernel3 h Y X * Real.exp (-(h / 2) * U Y) := by ring
      _ = Real.exp (-(h / 2) * U X) * freeKernel3 h Y X * Real.exp (-(h / 2) * U Y) := by rw [hx]
      _ = (Real.exp ((h / 2) * U Y) * Real.exp (-h * U Y)) * freeKernel3 h Y X * Real.exp (-(h / 2) * U X) := by rw [hy]; ring
      _ = _ := by ring
  | succ j ih =>
    have h1 := symGrid3_add hU hU0 hh 0 j X Y
    have h2 := symGrid3_add hU hU0 hh j 0 Y X
    simp only [Nat.zero_add, add_zero] at h1 h2
    rw [h1, h2]
    unfold Trotter.comp
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    have h0 : symGrid3 U h 0 X Q = symGrid3 U h 0 Q X := by
      unfold symGrid3; simp only [gridKernel3]; rw [freeKernel3_symm h X Q]
      have hx : Real.exp ((h / 2) * U X) * Real.exp (-h * U X) = Real.exp (-(h / 2) * U X) := by
        rw [← Real.exp_add]; congr 1; ring
      have hq : Real.exp ((h / 2) * U Q) * Real.exp (-h * U Q) = Real.exp (-(h / 2) * U Q) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((h / 2) * U X) * (Real.exp (-h * U X) * freeKernel3 h Q X) * Real.exp (-(h / 2) * U Q)
          = (Real.exp ((h / 2) * U X) * Real.exp (-h * U X)) * freeKernel3 h Q X * Real.exp (-(h / 2) * U Q) := by ring
        _ = Real.exp (-(h / 2) * U X) * freeKernel3 h Q X * Real.exp (-(h / 2) * U Q) := by rw [hx]
        _ = (Real.exp ((h / 2) * U Q) * Real.exp (-h * U Q)) * freeKernel3 h Q X * Real.exp (-(h / 2) * U X) := by rw [hq]; ring
        _ = _ := by ring
    dsimp only
    rw [h0, ih Q Y, mul_comm]

private theorem symGrid3_perm {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ)
    (σ : Equiv.Perm (Fin n)) (X Y : Fin n → Space3) :
    symGrid3 (energy3 v L m) h j (X ∘ σ) (Y ∘ σ) = symGrid3 (energy3 v L m) h j X Y := by
  unfold symGrid3
  rw [energy3_perm, energy3_perm, gridKernel3_perm]

private theorem symGrid3_period {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ)
    (u : Fin n → Fin 3 → ℤ) (X Y : Fin n → Space3) :
    symGrid3 (energy3 v L m) h j (fun i => X i + period3 L (u i))
        (fun i => Y i + period3 L (u i)) =
      symGrid3 (energy3 v L m) h j X Y := by
  unfold symGrid3
  rw [energy3_period, energy3_period, gridKernel3_period]

/-! ### Unfolding `(ℝ³)^n` into shifted cells and periodic translation invariance -/

private theorem sub_period3_mem_cell3_iff {L : ℝ} (hL : 0 < L) (x : Space3) (u : Fin 3 → ℤ) :
    x - period3 L u ∈ cell3 L ↔ (fun k => ⌊x k / L⌋) = u := by
  simp only [cell3, mem_ofPred_eq, PiLp.sub_apply, period3, funext_iff, Int.floor_eq_iff, mem_Ico]
  refine forall_congr' fun k => ?_
  rw [le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

private theorem lintegral_space3_pi_eq {n : ℕ} {L : ℝ} (hL : 0 < L)
    (f : (Fin n → Space3) → ℝ≥0∞) :
    ∫⁻ X : Fin n → Space3, f X =
      ∑' u : Fin n → Fin 3 → ℤ, ∫⁻ X, f (fun i => X i + period3 L (u i)) ∂(cellVol3 L n) := by
  let cells := {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L}
  let A : (Fin n → Fin 3 → ℤ) → Set (Fin n → Space3) :=
    fun u => (fun X i => X i - period3 L (u i)) ⁻¹' cells
  have hm : ∀ u, MeasurableSet (A u) := fun u =>
    (measurableSet_cells3 L n).preimage (measurable_pi_iff.2 fun i =>
      (measurable_pi_apply i).sub measurable_const)
  have hmem : ∀ X u, X ∈ A u ↔ (fun i k => ⌊X i k / L⌋) = u := fun X u => by
    simp only [A, cells, mem_preimage, mem_ofPred_eq, funext_iff]
    refine forall_congr' fun i => ?_
    have h := sub_period3_mem_cell3_iff hL (X i) (u i)
    simp only [funext_iff] at h
    exact h
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro u u' huu
    refine Set.disjoint_left.2 fun X hX hX' => huu ?_
    rw [hmem] at hX hX'
    exact hX.symm.trans hX'
  have hU : ⋃ u, A u = univ := by
    refine eq_univ_of_forall fun X => mem_iUnion.2 ⟨fun i k => ⌊X i k / L⌋, (hmem X _).2 rfl⟩
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun u => ?_
  let Tu : (Fin n → Space3) ≃ᵐ (Fin n → Space3) :=
    MeasurableEquiv.piCongrRight fun i => MeasurableEquiv.subRight (period3 L (u i))
  have hmp : MeasurePreserving Tu volume volume :=
    MeasureTheory.measurePreserving_pi _ _ fun i => measurePreserving_sub_right volume (period3 L (u i))
  have h := hmp.setLIntegral_comp_preimage_emb Tu.measurableEmbedding
    (fun X => f (fun i => X i + period3 L (u i))) cells
  have hpre : Tu ⁻¹' cells = A u := rfl
  have hfn : ∀ X, f (fun i => Tu X i + period3 L (u i)) = f X := fun X => by
    congr 1; funext i; change X i - period3 L (u i) + period3 L (u i) = X i; abel
  rw [hpre] at h
  simp_rw [hfn] at h
  exact h

private theorem lintegral_cellVol3_shift {n : ℕ} {L : ℝ} (hL : 0 < L)
    (c : Fin n → Space3) {g : (Fin n → Space3) → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ X (u : Fin n → Fin 3 → ℤ), g (fun i => X i + period3 L (u i)) = g X) :
    ∫⁻ X, g (fun i => X i + c i) ∂(cellVol3 L n) = ∫⁻ X, g X ∂(cellVol3 L n) := by
  let cells := {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L}
  have hmcells : MeasurableSet cells := measurableSet_cells3 L n
  unfold cellVol3
  rw [← lintegral_indicator hmcells]
  let Tc : (Fin n → Space3) ≃ᵐ (Fin n → Space3) :=
    MeasurableEquiv.piCongrRight fun i => MeasurableEquiv.subRight (c i)
  have hmp : MeasurePreserving Tc volume volume :=
    MeasureTheory.measurePreserving_pi _ _ fun i => measurePreserving_sub_right volume (c i)
  rw [← hmp.lintegral_comp_emb Tc.measurableEmbedding
    (cells.indicator fun X => g (fun i => X i + c i))]
  have hind : ∀ X, cells.indicator (fun Y => g (fun i => Y i + c i)) (Tc X) =
      (Tc ⁻¹' cells).indicator g X := fun X => by
    by_cases hX : Tc X ∈ cells
    · have hX' : X ∈ Tc ⁻¹' cells := hX
      rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX']
      congr 1; funext i; change X i - c i + c i = X i; abel
    · have hX' : X ∉ Tc ⁻¹' cells := hX
      rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX']
  simp_rw [hind]
  rw [lintegral_space3_pi_eq (n := n) hL (f := (Tc ⁻¹' cells).indicator g)]
  have hmeas_term : ∀ u : Fin n → Fin 3 → ℤ,
      Measurable fun X : Fin n → Space3 => (Tc ⁻¹' cells).indicator g (fun i => X i + period3 L (u i)) := fun u =>
    (hg.indicator (hmcells.preimage Tc.measurable)).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).add_const _)
  rw [← lintegral_tsum (f := fun (u : Fin n → Fin 3 → ℤ) (X : Fin n → Space3) =>
    (Tc ⁻¹' cells).indicator g (fun i => X i + period3 L (u i)))
    fun u => (hmeas_term u).aemeasurable]
  refine lintegral_congr fun X => ?_
  let u0 : Fin n → Fin 3 → ℤ := fun i k => -⌊(X i k - c i k) / L⌋
  have hiff : ∀ u : Fin n → Fin 3 → ℤ,
      (fun i => X i + period3 L (u i)) ∈ Tc ⁻¹' cells ↔ u = u0 := fun u => by
    simp only [mem_preimage, cells, mem_ofPred_eq]
    have h1 : ∀ i, Tc (fun j => X j + period3 L (u j)) i = (X i - c i) - period3 L (-u i) := by
      intro i; change X i + period3 L (u i) - c i = (X i - c i) - period3 L (-u i)
      rw [period3_neg]; abel
    simp_rw [h1, sub_period3_mem_cell3_iff hL]
    constructor
    · intro h; funext i k
      have hi := congrFun (h i) k
      change ⌊(X i k - c i k) / L⌋ = -u i k at hi
      dsimp only [u0]; omega
    · rintro rfl i; funext k; simp [u0]
  rw [tsum_eq_single u0]
  · rw [Set.indicator_of_mem ((hiff u0).2 rfl), hper]
  · intro u hu
    rw [Set.indicator_of_notMem (mt (hiff u).1 hu)]

private theorem ennreal_two_mul_le_sq_add_sq (a b : ℝ≥0∞) :
    2 * (a * b) ≤ a * a + b * b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  by_cases hb0 : b = 0
  · subst hb0; simp
  by_cases hat : a = ⊤
  · subst hat
    have h1 : (⊤ : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.top_mul_top
    rw [h1, top_add]; exact le_top
  by_cases hbt : b = ⊤
  · subst hbt
    have h1 : (⊤ : ℝ≥0∞) * ⊤ = ⊤ := ENNReal.top_mul_top
    rw [h1, add_top]; exact le_top
  lift a to NNReal using hat
  lift b to NNReal using hbt
  have h2 : (2 : ℝ≥0∞) = ((2 : NNReal) : ℝ≥0∞) := rfl
  rw [h2, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]

private def torusSymKernel3 {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m k : ℕ)
    (X Y : Fin n → Space3) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
    ENNReal.ofReal (symGrid3 (energy3 v L m) h k X (fun i => Y (σ i) + period3 L (u i)))

private theorem measurable_torusSymKernel3 {n : ℕ} {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (L : ℝ) {h : ℝ} (hh : 0 < h) (m k : ℕ) :
    Measurable (Function.uncurry (torusSymKernel3 (n := n) v L h m k)) := by
  have hKdom := dominated_symGrid3 (n := n) (measurable_energy3 hv L m) (energy3_nonneg v L m) hh k
  unfold Function.uncurry torusSymKernel3
  refine Finset.measurable_sum _ fun σ _ => Measurable.tsum fun u => ?_
  have hpair : Measurable fun p : (Fin n → Space3) × (Fin n → Space3) =>
      (p.1, fun i => p.2 (σ i) + period3 L (u i)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply (σ i)).comp measurable_snd).add_const _)
  exact (hKdom.measurable.comp hpair).ennreal_ofReal

private theorem torusSymKernel3_symm {n : ℕ} {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (L : ℝ) {h : ℝ} (hh : 0 < h) (m k : ℕ) (X Y : Fin n → Space3) :
    torusSymKernel3 v L h m k X Y = torusSymKernel3 v L h m k Y X := by
  have hUm := measurable_energy3 (ι := Fin n) hv L m
  have hU0 := energy3_nonneg (ι := Fin n) v L m
  unfold torusSymKernel3
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let eU : (Fin n → Fin 3 → ℤ) ≃ (Fin n → Fin 3 → ℤ) :=
    { toFun := fun u i => -(u (σ.symm i))
      invFun := fun u i => -(u (σ i))
      left_inv := fun u => by ext i l; simp
      right_inv := fun u => by ext i l; simp }
  rw [← eU.tsum_eq]
  refine tsum_congr fun u => ?_
  congr 1
  have hperm := symGrid3_perm v L h m k σ X
    (fun i => Y (σ.symm i) + period3 L (-(u (σ.symm i))))
  have harg : (fun i => Y (σ.symm i) + period3 L (-(u (σ.symm i)))) ∘ σ =
      fun i => Y i + period3 L (-(u i)) := by
    funext i; simp [Function.comp_apply]
  rw [harg] at hperm
  have hper := symGrid3_period v L h m k u (X ∘ σ) (fun i => Y i + period3 L (-(u i)))
  have harg2 : (fun i => Y i + period3 L (-(u i)) + period3 L (u i)) = Y := by
    funext i; rw [period3_neg]; abel
  rw [harg2] at hper
  exact hperm.symm.trans (hper.symm.trans (symGrid3_symm hUm hU0 hh k _ _))

private theorem torusSymKernel3_period {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m k : ℕ)
    (X Y : Fin n → Space3) (w : Fin n → Fin 3 → ℤ) :
    torusSymKernel3 v L h m k X (fun i => Y i + period3 L (w i)) =
      torusSymKernel3 v L h m k X Y := by
  unfold torusSymKernel3
  refine Finset.sum_congr rfl fun σ _ => ?_
  let eU : (Fin n → Fin 3 → ℤ) ≃ (Fin n → Fin 3 → ℤ) :=
    Equiv.addLeft (fun i => w (σ i))
  rw [← eU.tsum_eq fun u => ENNReal.ofReal
    (symGrid3 (energy3 v L m) h k X (fun i => Y (σ i) + period3 L (u i)))]
  refine tsum_congr fun u => ?_
  congr 2; funext i
  change Y (σ i) + period3 L (w (σ i)) + period3 L (u i) =
    Y (σ i) + period3 L (w (σ i) + u i)
  rw [period3_add, add_assoc]

private theorem torusSymKernel3_contract {n : ℕ} {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (m k : ℕ) (X Y : Fin n → Space3) :
    ∫⁻ Q, torusSymKernel3 v L h m k X Q * torusSymKernel3 v L h m k Q Y ∂(cellVol3 L n) =
      (n ! : ℝ≥0∞) * ∑ τ : Equiv.Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ,
        ENNReal.ofReal (symGrid3 (energy3 v L m) h (k + k + 1) X
          (fun i => Y (τ i) + period3 L (w i))) := by
  have hUm := measurable_energy3 (ι := Fin n) hv L m
  have hU0 := energy3_nonneg (ι := Fin n) v L m
  set K := symGrid3 (energy3 (ι := Fin n) v L m) h k
  have hKdom : Dominated 1 (((k : ℝ) + 1) * h) K := dominated_symGrid3 hUm hU0 hh k
  have hKnn : ∀ A B, 0 ≤ K A B := fun A B => (symGrid3_bounds hU0 hh k A B).1
  have hprod_expand : ∀ Q, torusSymKernel3 v L h m k X Q * torusSymKernel3 v L h m k Q Y =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ∑' u₁ : Fin n → Fin 3 → ℤ, ∑' u₂ : Fin n → Fin 3 → ℤ,
          ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i))) *
          ENNReal.ofReal (K Q (fun i => Y (σ₂ i) + period3 L (u₂ i))) := fun Q => by
    unfold torusSymKernel3
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun u₁ => ?_
    rw [← ENNReal.tsum_mul_left]
  simp_rw [hprod_expand]
  rw [lintegral_finsetSum _ fun σ₁ _ => by
    refine Finset.measurable_sum _ fun σ₂ _ => Measurable.tsum fun u₁ => Measurable.tsum fun u₂ => ?_
    have hm1 : Measurable fun Q : Fin n → Space3 =>
        ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i))) :=
      (hKdom.measurable_right X |>.comp (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (σ₁ i)).add_const _)).ennreal_ofReal
    have hm2 : Measurable fun Q : Fin n → Space3 =>
        ENNReal.ofReal (K Q (fun i => Y (σ₂ i) + period3 L (u₂ i))) :=
      (hKdom.measurable_left _).ennreal_ofReal
    exact hm1.mul hm2]
  have hinner : ∀ σ₁ : Equiv.Perm (Fin n),
      ∫⁻ Q, ∑ σ₂ : Equiv.Perm (Fin n), ∑' u₁ : Fin n → Fin 3 → ℤ, ∑' u₂ : Fin n → Fin 3 → ℤ,
          ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i))) *
          ENNReal.ofReal (K Q (fun i => Y (σ₂ i) + period3 L (u₂ i))) ∂(cellVol3 L n) =
      ∑ τ : Equiv.Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ,
        ENNReal.ofReal (symGrid3 (energy3 v L m) h (k + k + 1) X
          (fun i => Y (τ i) + period3 L (w i))) := by
    intro σ₁
    have hreidx : ∀ Q : Fin n → Space3,
        (∑ σ₂ : Equiv.Perm (Fin n), ∑' u₁ : Fin n → Fin 3 → ℤ, ∑' u₂ : Fin n → Fin 3 → ℤ,
          ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i))) *
          ENNReal.ofReal (K Q (fun i => Y (σ₂ i) + period3 L (u₂ i)))) =
        ∑ τ : Equiv.Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ, ∑' u₁ : Fin n → Fin 3 → ℤ,
          ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i)) *
            K (fun i => Q (σ₁ i) + period3 L (u₁ i)) (fun i => Y (τ i) + period3 L (w i))) := by
      intro Q
      rw [← Equiv.sum_comp (Equiv.mulRight σ₁.symm)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have heq1 : ∀ u₁ : Fin n → Fin 3 → ℤ,
          (∑' u₂ : Fin n → Fin 3 → ℤ,
            ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i))) *
            ENNReal.ofReal (K Q (fun i => Y ((Equiv.mulRight σ₁.symm τ) i) + period3 L (u₂ i)))) =
          ∑' w : Fin n → Fin 3 → ℤ,
            ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i)) *
              K (fun i => Q (σ₁ i) + period3 L (u₁ i)) (fun i => Y (τ i) + period3 L (w i))) := by
        intro u₁
        let eW : (Fin n → Fin 3 → ℤ) ≃ (Fin n → Fin 3 → ℤ) :=
          { toFun := fun w i => w (σ₁.symm i) - u₁ (σ₁.symm i)
            invFun := fun u₂ i => u₂ (σ₁ i) + u₁ i
            left_inv := fun w => by ext i l; simp
            right_inv := fun u₂ => by ext i l; simp }
        rw [← eW.tsum_eq]
        refine tsum_congr fun w => ?_
        rw [← ENNReal.ofReal_mul (hKnn _ _)]
        congr 2
        have hp1 := symGrid3_perm v L h m k σ₁ Q
          (fun i => Y ((Equiv.mulRight σ₁.symm τ) i) + period3 L (w (σ₁.symm i) - u₁ (σ₁.symm i)))
        have harg1 : (fun i => Y ((Equiv.mulRight σ₁.symm τ) i) +
            period3 L (w (σ₁.symm i) - u₁ (σ₁.symm i))) ∘ σ₁ =
            fun i => Y (τ i) + period3 L (w i - u₁ i) := by
          funext i
          change Y ((τ * σ₁.symm) (σ₁ i)) + period3 L (w (σ₁.symm (σ₁ i)) - u₁ (σ₁.symm (σ₁ i))) = _
          simp [Equiv.Perm.mul_apply]
        rw [harg1] at hp1
        have hp2 := symGrid3_period v L h m k u₁ (Q ∘ σ₁)
          (fun i => Y (τ i) + period3 L (w i - u₁ i))
        have harg2 : (fun i => Y (τ i) + period3 L (w i - u₁ i) + period3 L (u₁ i)) =
            fun i => Y (τ i) + period3 L (w i) := by
          funext i; rw [period3_sub]; abel
        rw [harg2] at hp2
        exact hp1.symm.trans hp2.symm
      simp_rw [heq1]
      exact ENNReal.tsum_comm
    simp_rw [hreidx]
    rw [lintegral_finsetSum _ fun τ _ => Measurable.tsum fun w => Measurable.tsum fun u₁ => by
      have hm1 : Measurable fun Q : Fin n → Space3 => (fun i => Q (σ₁ i) + period3 L (u₁ i)) :=
        measurable_pi_iff.2 fun i => (measurable_pi_apply (σ₁ i)).add_const _
      exact ((hKdom.measurable_right X |>.comp hm1).mul
        (hKdom.measurable_left _ |>.comp hm1)).ennreal_ofReal]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [lintegral_tsum fun w => (Measurable.tsum fun u₁ => by
      have hm1 : Measurable fun Q : Fin n → Space3 => (fun i => Q (σ₁ i) + period3 L (u₁ i)) :=
        measurable_pi_iff.2 fun i => (measurable_pi_apply (σ₁ i)).add_const _
      exact ((hKdom.measurable_right X |>.comp hm1).mul
        (hKdom.measurable_left _ |>.comp hm1)).ennreal_ofReal).aemeasurable]
    refine tsum_congr fun w => ?_
    rw [lintegral_tsum fun u₁ => by
      have hm1 : Measurable fun Q : Fin n → Space3 => (fun i => Q (σ₁ i) + period3 L (u₁ i)) :=
        measurable_pi_iff.2 fun i => (measurable_pi_apply (σ₁ i)).add_const _
      exact ((hKdom.measurable_right X |>.comp hm1).mul
        (hKdom.measurable_left _ |>.comp hm1)).ennreal_ofReal.aemeasurable]
    have hcell_perm : ∀ u₁ : Fin n → Fin 3 → ℤ,
        ∫⁻ Q, ENNReal.ofReal (K X (fun i => Q (σ₁ i) + period3 L (u₁ i)) *
          K (fun i => Q (σ₁ i) + period3 L (u₁ i)) (fun i => Y (τ i) + period3 L (w i)))
          ∂(cellVol3 L n) =
        ∫⁻ Q, ENNReal.ofReal (K X (fun i => Q i + period3 L (u₁ i)) *
          K (fun i => Q i + period3 L (u₁ i)) (fun i => Y (τ i) + period3 L (w i)))
          ∂(cellVol3 L n) := by
      intro u₁
      let Pe := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) σ₁.symm
      have hmp_vol : MeasurePreserving Pe volume volume :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Space3)) σ₁.symm
      have hPe : ∀ Q i, Pe Q i = Q (σ₁ i) := fun Q i => by
        simp [Pe, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have hpre : Pe ⁻¹' {Q : Fin n → Space3 | ∀ i, Q i ∈ cell3 L} =
          {Q : Fin n → Space3 | ∀ i, Q i ∈ cell3 L} := by
        ext Q
        simp only [mem_preimage, mem_ofPred_eq, hPe]
        exact ⟨fun h i => by simpa using h (σ₁.symm i), fun h i => h (σ₁ i)⟩
      have hmp_cell : MeasurePreserving Pe (cellVol3 L n) (cellVol3 L n) := by
        unfold cellVol3
        have h1 := hmp_vol.restrict_preimage (measurableSet_cells3 L n)
        rwa [hpre] at h1
      have h := hmp_cell.lintegral_comp_emb Pe.measurableEmbedding
        (fun Q => ENNReal.ofReal (K X (fun i => Q i + period3 L (u₁ i)) *
          K (fun i => Q i + period3 L (u₁ i)) (fun i => Y (τ i) + period3 L (w i))))
      refine Eq.trans ?_ h
      exact lintegral_congr fun Q => by simp_rw [hPe]
    simp_rw [hcell_perm]
    rw [← lintegral_space3_pi_eq hL (f := fun Q =>
      ENNReal.ofReal (K X Q * K Q (fun i => Y (τ i) + period3 L (w i))))]
    rw [symGrid3_add hUm hU0 hh k k X (fun i => Y (τ i) + period3 L (w i))]
    have hint_K : Integrable (fun Q => K X Q * K Q (fun i => Y (τ i) + period3 L (w i))) volume :=
      hKdom.integrable hKdom (by positivity) (by positivity) X _
    exact (ofReal_integral_eq_lintegral_ofReal hint_K
      (ae_of_all _ fun Q => mul_nonneg (hKnn _ _) (hKnn _ _))).symm
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem kernel_shift_le_diag {n : ℕ} {L : ℝ} (hL : 0 < L)
    (G : (Fin n → Space3) → (Fin n → Space3) → ℝ≥0∞)
    (hGm : Measurable (Function.uncurry G))
    (hGsymm : ∀ X Y, G X Y = G Y X)
    (hGper : ∀ X Y (w : Fin n → Fin 3 → ℤ), G X (fun i => Y i + period3 L (w i)) = G X Y)
    (c : ℝ) :
    ∫⁻ X, ∫⁻ Q, G X Q * G Q (shift1 c X) ∂(cellVol3 L n) ∂(cellVol3 L n) ≤
      ∫⁻ X, ∫⁻ Q, G X Q * G Q X ∂(cellVol3 L n) ∂(cellVol3 L n) := by
  have := isFiniteMeasure_cellVol3 hL n
  have hm2 : Measurable fun p : (Fin n → Space3) × (Fin n → Space3) => G p.2 (shift1 c p.1) :=
    hGm.comp (measurable_snd.prodMk (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add_const _))
  have hpoint :
      2 * ∫⁻ X, ∫⁻ Q, G X Q * G Q (shift1 c X) ∂(cellVol3 L n) ∂(cellVol3 L n) ≤
      (∫⁻ X, ∫⁻ Q, G X Q * G X Q ∂(cellVol3 L n) ∂(cellVol3 L n)) +
      (∫⁻ X, ∫⁻ Q, G Q (shift1 c X) * G Q (shift1 c X) ∂(cellVol3 L n) ∂(cellVol3 L n)) := by
    have hm_lhs : Measurable fun X => ∫⁻ Q, G X Q * G Q (shift1 c X) ∂(cellVol3 L n) :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin n → Space3) × (Fin n → Space3) =>
        G p.1 p.2 * G p.2 (shift1 c p.1)) (hGm.mul hm2)
    have hm_sq : Measurable fun X => ∫⁻ Q, G X Q * G X Q ∂(cellVol3 L n) :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin n → Space3) × (Fin n → Space3) =>
        G p.1 p.2 * G p.1 p.2) (hGm.mul hGm)
    rw [← lintegral_const_mul _ hm_lhs, ← lintegral_add_left hm_sq]
    refine lintegral_mono fun X => ?_
    have hm1X : Measurable fun Q => G X Q := hGm.comp (measurable_const.prodMk measurable_id)
    have hm2X : Measurable fun Q => G Q (shift1 c X) := hGm.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_const_mul _ (f := fun Q => G X Q * G Q (shift1 c X)) (hm1X.mul hm2X),
      ← lintegral_add_left (f := fun Q => G X Q * G X Q) (hm1X.mul hm1X)]
    exact lintegral_mono fun Q => ennreal_two_mul_le_sq_add_sq (G X Q) (G Q (shift1 c X))
  have hfirst : (∫⁻ X, ∫⁻ Q, G X Q * G X Q ∂(cellVol3 L n) ∂(cellVol3 L n)) =
      ∫⁻ X, ∫⁻ Q, G X Q * G Q X ∂(cellVol3 L n) ∂(cellVol3 L n) :=
    lintegral_congr fun X => lintegral_congr fun Q => by rw [hGsymm Q X]
  have hsecond : (∫⁻ X, ∫⁻ Q, G Q (shift1 c X) * G Q (shift1 c X) ∂(cellVol3 L n) ∂(cellVol3 L n)) =
      ∫⁻ X, ∫⁻ Q, G X Q * G Q X ∂(cellVol3 L n) ∂(cellVol3 L n) := by
    rw [lintegral_lintegral_swap (hm2.mul hm2).aemeasurable]
    refine lintegral_congr fun Q => ?_
    have hsh := lintegral_cellVol3_shift hL (fun _ => c • e1)
      (g := fun X => G Q X * G Q X)
      (by
        have h1 : Measurable fun X => G Q X := hGm.comp (measurable_const.prodMk measurable_id)
        exact h1.mul h1)
      (fun X u => by rw [hGper Q X u])
    exact hsh.trans (lintegral_congr fun X => by rw [hGsymm Q X])
  rw [hfirst, hsecond, ← two_mul] at hpoint
  have hcancel := mul_le_mul' (le_refl ((2 : ℝ≥0∞)⁻¹)) hpoint
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul, one_mul] at hcancel

/-- Simultaneous bridge-shear + semigroup AM-GM sub-Gaussian bound on the even-step Trotter grid. -/
theorem closedSum3_exp_grid_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n m j r : ℕ) (hr : 1 ≤ r) (hj : j + 1 = 2 * r) (t : ℝ) :
    closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ)))
      (gridKernel3 (energy3 v L m) ((1 / T) / (j + 1)) j) ≤
      Real.exp (n * (1 / T) * t ^ 2 / L ^ 2) *
        closedSum3 L n (fun _ => 1) (gridKernel3 (energy3 v L m) ((1 / T) / (j + 1)) j) := by
  have := isFiniteMeasure_cellVol3 hL n
  set h : ℝ := (1 / T) / ((j : ℝ) + 1)
  have hh : 0 < h := by positivity
  have hjt : ((j : ℝ) + 1) * h = 1 / T := by dsimp only [h]; field_simp
  set U := energy3 (ι := Fin n) v L m
  have hUm : Measurable U := measurable_energy3 hv L m
  have hU0 : ∀ X, 0 ≤ U X := energy3_nonneg v L m
  set a : ℝ := t / L
  set c : ℝ := -2 * (1 / T) * a
  have hconst : (n : ℝ) * ((j : ℝ) + 1) * h * a ^ 2 = (n : ℝ) * (1 / T) * t ^ 2 / L ^ 2 := by
    rw [mul_assoc (n : ℝ), hjt]; dsimp only [a]; field_simp
  have hc_eq : -2 * ((j : ℝ) + 1) * h * a = c := by
    have : -2 * ((j : ℝ) + 1) * h = -2 * (((j : ℝ) + 1) * h) := by ring
    rw [this, hjt]
  have hidx : (r - 1) + (r - 1) + 1 = j := by omega
  have hU_end : ∀ (c' : ℝ) (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (X : Fin n → Space3),
      U (shift1 c' (fun i => X (σ i) + period3 L (u i))) = U X := by
    intro c' σ u X
    dsimp only [U]
    rw [energy3_shift1, energy3_period]
    exact energy3_perm v L m σ X
  have hshear_point : ∀ (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) (X : Fin n → Space3),
      Real.exp (t * ∑ i, (u i 0 : ℝ)) *
        gridKernel3 U h j X (fun i => X (σ i) + period3 L (u i)) =
      Real.exp ((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2) *
        symGrid3 U h j X (shift1 c (fun i => X (σ i) + period3 L (u i))) := by
    intro σ u X
    have hsum : a * ∑ i : Fin n, ((X (σ i) + period3 L (u i)) 0 - X i 0) =
        t * ∑ i : Fin n, (u i 0 : ℝ) := by
      have hterm : ∀ i : Fin n, (X (σ i) + period3 L (u i)) 0 - X i 0 =
          X (σ i) 0 - X i 0 + L * (u i 0 : ℝ) := fun i => by
        simp only [PiLp.add_apply, period3]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Equiv.sum_comp σ fun i => X i 0, sub_self, zero_add, ← Finset.mul_sum]
      dsimp only [a]; field_simp
    rw [← hsum]
    have hs := gridKernel3_shear v L hh m j a X (fun i => X (σ i) + period3 L (u i))
    rw [hconst, hc_eq] at hs
    dsimp only [U]
    rw [hs, symGrid3_eq_gridKernel3_of_U_eq (hU_end c σ u X)]
  have hdom_j : IsDominated3 (1 / T) (gridKernel3 U h j) :=
    isDominated3_gridKernel3 hv L (one_div_pos.2 hT) m j
  have hdom_sym_j : IsDominated3 (1 / T) (symGrid3 U h j) := by
    have h1 := dominated_symGrid3 hUm hU0 hh j
    rw [hjt] at h1
    exact ⟨h1.measurable, fun X Y => (symGrid3_bounds hU0 hh j X Y).1,
      fun X Y => by simpa [hjt] using (symGrid3_bounds hU0 hh j X Y).2⟩
  have hle_G := kernel_shift_le_diag (n := n) hL (torusSymKernel3 v L h m (r - 1))
    (measurable_torusSymKernel3 hv L hh m (r - 1))
    (torusSymKernel3_symm hv L hh m (r - 1))
    (torusSymKernel3_period v L h m (r - 1)) c
  have hcon : ∀ X Y, ∫⁻ Q, torusSymKernel3 v L h m (r - 1) X Q *
        torusSymKernel3 v L h m (r - 1) Q Y ∂(cellVol3 L n) =
      (n ! : ℝ≥0∞) * ∑ τ : Equiv.Perm (Fin n), ∑' w : Fin n → Fin 3 → ℤ,
        ENNReal.ofReal (symGrid3 U h j X (fun i => Y (τ i) + period3 L (w i))) := fun X Y => by
    have h1 := torusSymKernel3_contract hv hL hh m (r - 1) X Y
    rwa [hidx] at h1
  have heval_rhs : ∫⁻ X, ∫⁻ Q, torusSymKernel3 v L h m (r - 1) X Q *
        torusSymKernel3 v L h m (r - 1) Q X ∂(cellVol3 L n) ∂(cellVol3 L n) =
      (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) * ENNReal.ofReal (closedSum3 L n (fun _ => 1) (gridKernel3 U h j)) := by
    simp_rw [hcon]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun τ _ => Measurable.tsum fun w =>
      (hdom_sym_j.measurable.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (τ i)).add_const _))).ennreal_ofReal)]
    rw [lintegral_finsetSum _ fun τ _ => Measurable.tsum fun w =>
      (hdom_sym_j.measurable.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (τ i)).add_const _))).ennreal_ofReal]
    have hsum_eq : (∑ τ : Equiv.Perm (Fin n),
        ∫⁻ X, ∑' w : Fin n → Fin 3 → ℤ,
          ENNReal.ofReal (symGrid3 U h j X (fun i => X (τ i) + period3 L (w i))) ∂(cellVol3 L n)) =
        ENNReal.ofReal (shiftSum3 (cellVol3 L n) (fun X => X) (fun σ X => X ∘ σ) L
          (fun _ => 1) (gridKernel3 U h j)) := by
      rw [← sum_tsum_lintegral3 (isFrame3_closed hL n) hdom_j hL (one_div_pos.2 hT)
        isWeight3_one (fun _ => zero_le_one)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [lintegral_tsum (f := fun (w : Fin n → Fin 3 → ℤ) (X : Fin n → Space3) =>
        ENNReal.ofReal (symGrid3 U h j X (fun i => X (τ i) + period3 L (w i)))) fun w =>
        (hdom_sym_j.measurable.comp (measurable_id.prodMk
          (measurable_pi_iff.2 fun i => (measurable_pi_apply (τ i)).add_const _))).ennreal_ofReal.aemeasurable]
      refine tsum_congr fun w => ?_
      simp only [ENNReal.ofReal_one, mul_one]
      refine lintegral_congr fun X => ?_
      congr 1
      have h0 : U (fun i => X (τ i) + period3 L (w i)) = U X := by
        dsimp only [U]; rw [energy3_period]; exact energy3_perm v L m τ X
      exact symGrid3_eq_gridKernel3_of_U_eq h0
    rw [hsum_eq, closedSum3, ← inv_factorial_mul_ofReal, mul_assoc (n ! : ℝ≥0∞),
      ← mul_assoc (n ! : ℝ≥0∞) ((n ! : ℝ≥0∞)⁻¹),
      ENNReal.mul_inv_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  have heval_lhs :
      (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) *
        ENNReal.ofReal (closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) (gridKernel3 U h j)) =
      ENNReal.ofReal (Real.exp ((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2)) *
        ∫⁻ X, ∫⁻ Q, torusSymKernel3 v L h m (r - 1) X Q *
          torusSymKernel3 v L h m (r - 1) Q (shift1 c X) ∂(cellVol3 L n) ∂(cellVol3 L n) := by
    simp_rw [hcon]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun τ _ => Measurable.tsum fun w =>
      (hdom_sym_j.measurable.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply (τ i)).add_const _).add_const _))).ennreal_ofReal)]
    rw [lintegral_finsetSum _ fun τ _ => Measurable.tsum fun w =>
      (hdom_sym_j.measurable.comp (measurable_id.prodMk (measurable_pi_iff.2 fun i =>
        ((measurable_pi_apply (τ i)).add_const _).add_const _))).ennreal_ofReal]
    rw [closedSum3, ← inv_factorial_mul_ofReal, mul_assoc (n ! : ℝ≥0∞),
      ← mul_assoc (n ! : ℝ≥0∞) ((n ! : ℝ≥0∞)⁻¹),
      ENNReal.mul_inv_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul, mul_left_comm (ENNReal.ofReal _)]
    congr 1
    rw [shiftSum3, ENNReal.ofReal_sum_of_nonneg fun σ _ =>
      tsum_nonneg fun u => mul_nonneg (Real.exp_pos _).le (shiftTrace3_nonneg hdom_j u),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun u => mul_nonneg (Real.exp_pos _).le (shiftTrace3_nonneg hdom_j u))
      ((isFrame3_closed hL n σ).summable_exp_weight hdom_j hL (one_div_pos.2 hT) t)]
    rw [lintegral_tsum (f := fun (w : Fin n → Fin 3 → ℤ) (X : Fin n → Space3) =>
        ENNReal.ofReal (symGrid3 U h j X (fun i => shift1 c X (σ i) + period3 L (w i)))) fun w =>
      (hdom_sym_j.measurable.comp (measurable_id.prodMk
        (measurable_pi_iff.2 fun i =>
          ((measurable_pi_apply (σ i)).add_const _).add_const _))).ennreal_ofReal.aemeasurable,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    have harg : ∀ X : Fin n → Space3,
        (fun i => (shift1 c X) (σ i) + period3 L (u i)) =
          shift1 c (fun i => X (σ i) + period3 L (u i)) := fun X => by
      funext i; unfold shift1; exact add_right_comm (X (σ i)) (c • e1) (period3 L (u i))
    simp_rw [harg]
    have htrace : Real.exp (t * ∑ i, (u i 0 : ℝ)) *
        shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (gridKernel3 U h j) u =
        Real.exp ((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2) *
          ∫ X, symGrid3 U h j X (shift1 c (fun i => X (σ i) + period3 L (u i))) ∂(cellVol3 L n) := by
      unfold shiftTrace3
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun X => hshear_point σ u X)
    rw [htrace, ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hint_sym : Integrable (fun X => symGrid3 U h j X (shift1 c (fun i => X (σ i) + period3 L (u i))))
        (cellVol3 L n) := by
      have h1 := (((isFrame3_closed hL n σ).integrable_kernel hdom_j (one_div_pos.2 hT) L u).const_mul
        (Real.exp (t * ∑ i, (u i 0 : ℝ)))).const_mul (Real.exp (-((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2)))
      refine h1.congr (ae_of_all _ fun X => ?_)
      change Real.exp (-((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2)) *
        (Real.exp (t * ∑ i, (u i 0 : ℝ)) * gridKernel3 U h j X (fun i => X (σ i) + period3 L (u i))) = _
      rw [hshear_point σ u X, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    exact ofReal_integral_eq_lintegral_ofReal hint_sym
      (ae_of_all _ fun X => (symGrid3_bounds hU0 hh j X _).1)
  have hfinal_enn :
      (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) *
        ENNReal.ofReal (closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) (gridKernel3 U h j)) ≤
      (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp ((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2) *
          closedSum3 L n (fun _ => 1) (gridKernel3 U h j)) := by
    rw [heval_lhs, ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_left_comm (ENNReal.ofReal _),
      ← heval_rhs]
    exact mul_le_mul' le_rfl hle_G
  have hfac_ne0 : (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast n.factorial_ne_zero) (by exact_mod_cast n.factorial_ne_zero)
  have hfac_top : (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hof : ENNReal.ofReal (closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) (gridKernel3 U h j)) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (1 / T) * t ^ 2 / L ^ 2) *
        closedSum3 L n (fun _ => 1) (gridKernel3 U h j)) := by
    set F : ℝ≥0∞ := (n ! : ℝ≥0∞) * (n ! : ℝ≥0∞)
    have h1 := mul_le_mul' (le_refl F⁻¹) hfinal_enn
    rw [← mul_assoc F⁻¹ F, ← mul_assoc F⁻¹ F, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul, one_mul] at h1
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (closedSum3_nonneg hdom_j fun _ => zero_le_one))).1 hof

/-- Continuum sub-Gaussian bound for `planeKernel3`: passes from the even-step Trotter grid by
dominated convergence (`nonneg_of_grid3`). -/
theorem closedSum3_exp_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (n : ℕ) (t : ℝ) :
    closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) (planeKernel3 v L (1 / T)) ≤
      Real.exp (n * (1 / T) * t ^ 2 / L ^ 2) *
        closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T)) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  refine sub_nonneg.1 (nonneg_of_grid3 hv L ht
    (F := fun K => Real.exp (n * (1 / T) * t ^ 2 / L ^ 2) * closedSum3 L n (fun _ => 1) K -
      closedSum3 L n (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) K)
    (fun K K' hK hlim =>
      ((tendsto_closedSum3 hL ht isWeight3_one hK hlim).const_mul _).sub
        (tendsto_closedSum3_exp hL ht t hK hlim))
    fun m j r hr hj => sub_nonneg.2 (closedSum3_exp_grid_le hv hL hT n m j r hr hj t))

private theorem energy3_refl {n : ℕ} (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (c : Space3)
    (X : Fin n → Space3) : energy3 v L m (fun i => c - X i) = energy3 v L m X := by
  unfold energy3
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · have h : (c - X i) - (c - X j) = -(X i - X j) := by abel
    rw [h, torusNorm3_neg]

private theorem freeKernel3_refl {n : ℕ} (t : ℝ) (c : Space3) (X Y : Fin n → Space3) :
    freeKernel3 t (fun i => c - X i) (fun i => c - Y i) = freeKernel3 t X Y := by
  unfold freeKernel3
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : (c - Y i) - (c - X i) = -(Y i - X i) := by abel
  rw [h, heat3_neg]

private theorem measurePreserving_sub_left_space3 (c : Space3) :
    MeasurePreserving (MeasurableEquiv.subLeft c) volume volume :=
  Measure.measurePreserving_sub_left volume c

private theorem gridKernel3_refl {n : ℕ} (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j : ℕ) (c : Space3)
    (X Y : Fin n → Space3) :
    gridKernel3 (energy3 v L m) h j (fun i => c - X i) (fun i => c - Y i) =
      gridKernel3 (energy3 v L m) h j X Y := by
  induction j generalizing X with
  | zero =>
    simp only [gridKernel3, energy3_refl, freeKernel3_refl]
  | succ j ih =>
    simp only [gridKernel3, energy3_refl]
    congr 1
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.subLeft c)
        volume volume :=
      MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_sub_left_space3 c
    rw [← hmp.integral_comp' (g := fun Q =>
      freeKernel3 h (fun i => c - X i) Q * gridKernel3 (energy3 v L m) h j Q (fun i => c - Y i))]
    refine integral_congr_ae (ae_of_all _ fun Q => ?_)
    change freeKernel3 h (fun i => c - X i) (fun i => c - Q i) *
      gridKernel3 (energy3 v L m) h j (fun i => c - Q i) (fun i => c - Y i) = _
    rw [freeKernel3_refl, ih Q]

private theorem planeKernel3_refl {n : ℕ} {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ}
    (ht : 0 < t) (c : Space3) (X Y : Fin n → Space3) :
    planeKernel3 v L t (fun i => c - X i) (fun i => c - Y i) = planeKernel3 v L t X Y := by
  have hb : ∀ m : ℕ, boundedKernel3 (energy3 v L m) t (fun i => c - X i) (fun i => c - Y i) =
      boundedKernel3 (energy3 v L m) t X Y := fun m =>
    tendsto_nhds_unique (tendsto_gridKernel3_energy3 hv L ht m _ _)
      ((tendsto_gridKernel3_energy3 hv L ht m X Y).congr fun j => (gridKernel3_refl v L _ m j c X Y).symm)
  exact tendsto_nhds_unique (tendsto_boundedKernel3 hv L ht _ _)
    ((tendsto_boundedKernel3 hv L ht X Y).congr fun m => (hb m).symm)

/-- Spatial reflection `x ↦ (L, L, L) - x` preserves `cellVol3` and reverses winding shifts, so
the canonical winding distribution is symmetric (`W ≝ -W`) and `Z_{N,L}(T, θ)` is real. -/
theorem shiftTrace3_neg_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L t : ℝ} (_hL : 0 < L) (ht : 0 < t)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 3 → ℤ) :
    shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L t) (-u) =
      shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L t) u := by
  let c : Space3 := WithLp.toLp 2 fun _ : Fin 3 => L
  let reflEquiv : (Fin n → Space3) ≃ᵐ (Fin n → Space3) :=
    MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.subLeft c
  have hcell_ae : (cell3 L : Set Space3) =ᵐ[volume] {x : Space3 | ∀ k : Fin 3, x k ∈ Ioo 0 L} := by
    have h1 : (cell3 L : Set Space3) =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Set.pi Set.univ (fun _ : Fin 3 => Ico 0 L) := by
      ext x; simp [cell3]
    have h2 : {x : Space3 | ∀ k : Fin 3, x k ∈ Ioo 0 L} =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' Set.pi Set.univ (fun _ : Fin 3 => Ioo 0 L) := by
      ext x; simp
    rw [h1, h2]
    have hpi : Set.pi (Set.univ : Set (Fin 3)) (fun _ : Fin 3 => Ico (0 : ℝ) L) =ᵐ[volume]
        Set.pi (Set.univ : Set (Fin 3)) (fun _ : Fin 3 => Ioo (0 : ℝ) L) :=
      MeasureTheory.Measure.ae_eq_set_pi fun _ _ => MeasureTheory.Ioo_ae_eq_Ico.symm
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).quasiMeasurePreserving.preimage_ae_eq hpi
  have hcells_ae : ({X : Fin n → Space3 | ∀ i, X i ∈ cell3 L} : Set (Fin n → Space3)) =ᵐ[volume]
      {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} := by
    have h1 : {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L} = Set.pi Set.univ (fun _ : Fin n => cell3 L) := by
      ext X; simp
    have h2 : {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} =
        Set.pi Set.univ (fun _ : Fin n => {x : Space3 | ∀ k : Fin 3, x k ∈ Ioo 0 L}) := by
      ext X; simp
    rw [h1, h2]
    exact MeasureTheory.Measure.ae_eq_set_pi fun _ _ => hcell_ae
  have hvol_eq : cellVol3 L n = volume.restrict {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} :=
    Measure.restrict_congr_set hcells_ae
  have hmp_vol : MeasurePreserving reflEquiv volume volume :=
    MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_sub_left_space3 c
  have hpre : reflEquiv ⁻¹' {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} =
      {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} := by
    ext X
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor
    · intro h i k
      have hk := h i k
      change 0 < L - X i k ∧ L - X i k < L at hk
      constructor <;> linarith
    · intro h i k
      have hk := h i k
      change 0 < L - X i k ∧ L - X i k < L
      constructor <;> linarith
  have hmp_cell : MeasurePreserving reflEquiv (cellVol3 L n) (cellVol3 L n) := by
    rw [hvol_eq]
    have hmeas_open : MeasurableSet {X : Fin n → Space3 | ∀ i, ∀ k : Fin 3, X i k ∈ Ioo 0 L} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
        measurableSet_Ioo.preimage (by fun_prop)
    have h1 := hmp_vol.restrict_preimage hmeas_open
    rwa [hpre] at h1
  unfold shiftTrace3
  dsimp only [Function.comp_apply]
  rw [← hmp_cell.integral_comp' (g := fun X =>
    planeKernel3 v L t X (fun i => X (σ i) + period3 L ((-u) i)))]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  have heq : (fun i => reflEquiv X (σ i) + period3 L ((-u) i)) = fun i => c - (X (σ i) + period3 L (u i)) := by
    funext i
    change (c - X (σ i)) + period3 L (-u i) = c - (X (σ i) + period3 L (u i))
    rw [period3_neg]
    abel
  change planeKernel3 v L t (fun i => c - X i) (fun i => reflEquiv X (σ i) + period3 L ((-u) i)) = _
  rw [heq]
  exact planeKernel3_refl hv L ht c X (fun i => X (σ i) + period3 L (u i))

/-! ### Sector decomposition and concrete `WindingInputs` -/

private theorem sectorWeight3_nonneg {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hT : 0 < T)
    (n : ℕ) (m : ℤ) : 0 ≤ sectorWeight3 v L T n m :=
  closedSum3_nonneg (isDominated3_planeKernel3 hv L (one_div_pos.2 hT)) fun u => by
    split_ifs <;> norm_num

private theorem sectorWeight3_neg {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (m : ℤ) : sectorWeight3 v L T n (-m) = sectorWeight3 v L T n m := by
  unfold sectorWeight3 closedSum3 shiftSum3
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← (Equiv.neg (Fin n → Fin 3 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  have hsum : (∑ i : Fin n, (-u) i 0) = -(∑ i : Fin n, u i 0) := by
    simp [Finset.sum_neg_distrib]
  have htr := shiftTrace3_neg_eq hv hL (one_div_pos.2 hT) n σ u
  change (if ∑ i : Fin n, (-u) i 0 = -m then (1 : ℝ) else 0) *
      shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) (-u) =
    (if ∑ i : Fin n, u i 0 = m then (1 : ℝ) else 0) *
      shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u
  simp only [hsum, neg_inj, htr]

private theorem tsum_sectorWeight3_mul_nonneg {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (n : ℕ) (g : ℤ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (hsum : ∀ σ : Equiv.Perm (Fin n),
      Summable fun u : Fin n → Fin 3 → ℤ =>
        g (∑ i : Fin n, u i 0) *
          shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u) :
    Summable (fun m : ℤ => g m * sectorWeight3 v L T n m) ∧
    (∑' m : ℤ, g m * sectorWeight3 v L T n m) =
      closedSum3 L n (fun u => g (∑ i : Fin n, u i 0)) (planeKernel3 v L (1 / T)) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin n) hv L ht
  let W : (Fin n → Fin 3 → ℤ) → ℤ := fun u => ∑ i : Fin n, u i 0
  let tr : Equiv.Perm (Fin n) → (Fin n → Fin 3 → ℤ) → ℝ := fun σ u =>
    shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u
  have htr_nn : ∀ σ u, 0 ≤ tr σ u := fun σ u => shiftTrace3_nonneg hK u
  have hfiber : ∀ σ : Equiv.Perm (Fin n),
      Summable (fun m : ℤ => g m * ∑' u : Fin n → Fin 3 → ℤ,
        (if W u = m then (1 : ℝ) else 0) * tr σ u) ∧
      (∑' m : ℤ, g m * ∑' u : Fin n → Fin 3 → ℤ,
        (if W u = m then (1 : ℝ) else 0) * tr σ u) =
      ∑' u : Fin n → Fin 3 → ℤ, g (W u) * tr σ u := by
    intro σ
    have hnn_u : ∀ u, 0 ≤ g (W u) * tr σ u := fun u => mul_nonneg (hg0 _) (htr_nn σ u)
    have hnn_m : ∀ m : ℤ, 0 ≤ g m * ∑' u, (if W u = m then (1 : ℝ) else 0) * tr σ u := fun m =>
      mul_nonneg (hg0 m) (tsum_nonneg fun u => mul_nonneg (by split_ifs <;> norm_num) (htr_nn σ u))
    have henn : (∑' m : ℤ, ENNReal.ofReal (g m * ∑' u, (if W u = m then (1 : ℝ) else 0) * tr σ u)) =
        ENNReal.ofReal (∑' u, g (W u) * tr σ u) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn_u (hsum σ),
        ← ENNReal.tsum_fiberwise (fun u => ENNReal.ofReal (g (W u) * tr σ u)) W]
      refine tsum_congr fun m => ?_
      have hsub : Summable fun u : Fin n → Fin 3 → ℤ =>
          g m * ((if W u = m then (1 : ℝ) else 0) * tr σ u) := by
        refine Summable.of_nonneg_of_le (fun u => mul_nonneg (hg0 m)
          (mul_nonneg (by split_ifs <;> norm_num) (htr_nn σ u))) (fun u => ?_) (hsum σ)
        by_cases hWm : W u = m
        · simp only [hWm, ↓reduceIte, one_mul]; exact le_of_eq (by rw [← hWm])
        · simp only [hWm, ↓reduceIte, zero_mul, mul_zero]; exact hnn_u u
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun u => mul_nonneg (hg0 m) (mul_nonneg (by split_ifs <;> norm_num) (htr_nn σ u))) hsub]
      have hsupp : (∑' u : ↑(W ⁻¹' {m}), ENNReal.ofReal (g (W u.1) * tr σ u.1)) =
          ∑' u : ↑(W ⁻¹' {m}), ENNReal.ofReal (g m * ((if W u.1 = m then (1 : ℝ) else 0) * tr σ u.1)) :=
        tsum_congr fun u => by
          have hu : W u.1 = m := u.2
          simp [hu]
      rw [hsupp]
      exact (tsum_subtype_eq_of_support_subset
        (f := fun u => ENNReal.ofReal (g m * ((if W u = m then (1 : ℝ) else 0) * tr σ u)))
        (s := W ⁻¹' {m}) fun u hu => by
          by_contra hne
          simp only [Function.mem_support, ne_eq, Set.mem_preimage, Set.mem_singleton_iff] at hu hne
          simp [hne] at hu).symm
    have hlt_top : (∑' m : ℤ, ENNReal.ofReal (g m * ∑' u, (if W u = m then (1 : ℝ) else 0) * tr σ u)) ≠ ⊤ := by
      rw [henn]; exact ENNReal.ofReal_ne_top
    have hs_m : Summable fun m : ℤ => g m * ∑' u, (if W u = m then (1 : ℝ) else 0) * tr σ u := by
      have h1 := ENNReal.summable_toReal hlt_top
      exact h1.congr fun m => ENNReal.toReal_ofReal (hnn_m m)
    refine ⟨hs_m, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_m hs_m] at henn
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn_m) (tsum_nonneg hnn_u)).1 henn
  have hrw : (fun m : ℤ => g m * sectorWeight3 v L T n m) =
      fun m => ((n ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        g m * ∑' u : Fin n → Fin 3 → ℤ, (if W u = m then (1 : ℝ) else 0) * tr σ u := by
    funext m; unfold sectorWeight3 closedSum3 shiftSum3; rw [← Finset.mul_sum]; ring
  have hsum_all : Summable fun m : ℤ => g m * sectorWeight3 v L T n m := by
    rw [hrw]
    exact (summable_sum fun σ _ => (hfiber σ).1).mul_left _
  refine ⟨hsum_all, ?_⟩
  rw [hrw, tsum_mul_left, Summable.tsum_finsetSum fun σ _ => (hfiber σ).1]
  unfold closedSum3 shiftSum3
  congr 1
  exact Finset.sum_congr rfl fun σ _ => (hfiber σ).2

private theorem tsum_sectorWeight3_mul {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (g : ℤ → ℝ)
    (hsum : ∀ σ : Equiv.Perm (Fin n),
      Summable fun u : Fin n → Fin 3 → ℤ =>
        |g (∑ i : Fin n, u i 0)| *
          shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u) :
    Summable (fun m : ℤ => |g m| * sectorWeight3 v L T n m) ∧
    (∑' m : ℤ, g m * sectorWeight3 v L T n m) =
      closedSum3 L n (fun u => g (∑ i : Fin n, u i 0)) (planeKernel3 v L (1 / T)) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin n) hv L ht
  have habs := tsum_sectorWeight3_mul_nonneg hv hL hT n (fun m => |g m|) (fun _ => abs_nonneg _) hsum
  have hpos := tsum_sectorWeight3_mul_nonneg hv hL hT n (fun m => max (g m) 0) (fun _ => le_max_right _ _)
    fun σ => Summable.of_nonneg_of_le
      (fun u => mul_nonneg (le_max_right _ _) (shiftTrace3_nonneg hK u))
      (fun u => mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (shiftTrace3_nonneg hK u))
      (hsum σ)
  have hneg := tsum_sectorWeight3_mul_nonneg hv hL hT n (fun m => max (-g m) 0) (fun _ => le_max_right _ _)
    fun σ => Summable.of_nonneg_of_le
      (fun u => mul_nonneg (le_max_right _ _) (shiftTrace3_nonneg hK u))
      (fun u => mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (shiftTrace3_nonneg hK u))
      (hsum σ)
  refine ⟨habs.1, ?_⟩
  have hsplit_m : (fun m : ℤ => g m * sectorWeight3 v L T n m) =
      fun m => max (g m) 0 * sectorWeight3 v L T n m - max (-g m) 0 * sectorWeight3 v L T n m := by
    funext m
    rcases le_total (g m) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  rw [hsplit_m, hpos.1.tsum_sub hneg.1, hpos.2, hneg.2]
  unfold closedSum3 shiftSum3
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs1 : Summable fun u : Fin n → Fin 3 → ℤ =>
      max (g (∑ i, u i 0)) 0 * shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L
        (planeKernel3 v L (1 / T)) u :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (le_max_right _ _) (shiftTrace3_nonneg hK u))
      (fun u => mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (shiftTrace3_nonneg hK u))
      (hsum σ)
  have hs2 : Summable fun u : Fin n → Fin 3 → ℤ =>
      max (-g (∑ i, u i 0)) 0 * shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L
        (planeKernel3 v L (1 / T)) u :=
    Summable.of_nonneg_of_le
      (fun u => mul_nonneg (le_max_right _ _) (shiftTrace3_nonneg hK u))
      (fun u => mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (shiftTrace3_nonneg hK u))
      (hsum σ)
  rw [← hs1.tsum_sub hs2]
  refine tsum_congr fun u => ?_
  rcases le_total (g (∑ i, u i 0)) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- Concrete `WindingInputs` for `partitionFunction3`: Lemma 2.1(i)–(ii) proved unconditionally
for every measurable `v : ℝ → [0, ∞]` (both hard spheres and soft repulsive pair potentials). -/
theorem windingInputs_concrete {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) (N : ℕ)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    WindingInputs (fun θ => (partitionFunction3 v L T N θ).re) N (boxS ρ L) cConst (betaR ρ T) := by
  have := isFiniteMeasure_cellVol3 hL N
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin N) hv L ht
  set Z0 : ℝ := closedSum3 L N (fun _ => 1) (planeKernel3 v L (1 / T))
  have hZ0_eq : (partitionFunction3 v L T N 0).re = Z0 := by
    rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re]
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ hZ0
  set μ : Measure ℝ := windingMeasure3 v L T N
  have hw_nn : ∀ m : ℤ, 0 ≤ sectorWeight3 v L T N m / Z0 := fun m =>
    div_nonneg (sectorWeight3_nonneg hv hT N m) hZ0_pos.le
  -- Sum of sector weights equals Z0, so μ is a probability measure
  have hsum_one := tsum_sectorWeight3_mul hv hL hT N (fun _ => 1) fun σ => by
    simpa using (isFrame3_closed hL N σ).summable_shiftTrace3 hK hL ht
  have hprob : IsProbabilityMeasure μ := by
    constructor
    dsimp only [μ, windingMeasure3]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    have hsum_div : Summable fun m : ℤ => sectorWeight3 v L T N m / Z0 := by
      have h := hsum_one.1.div_const Z0
      exact h.congr fun m => by simp
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hsum_div, tsum_div_const]
    have h1 : (∑' m : ℤ, sectorWeight3 v L T N m) = Z0 := by
      have h2 := hsum_one.2
      simp only [one_mul] at h2
      exact h2
    rw [h1, div_self hZ0_pos.ne', ENNReal.ofReal_one]
  -- Helper: integrability and integral formula for μ
  have hint_of_summable : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      (f : ℝ → E), Measurable f →
      Summable (fun m : ℤ => sectorWeight3 v L T N m / Z0 * ‖f (m : ℝ)‖) →
      Integrable f μ ∧ ∫ x, f x ∂μ = ∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • f (m : ℝ) := by
    intro E _ _ _ _ _ _ f hfm hsf
    have hfin : HasFiniteIntegral f μ := by
      unfold HasFiniteIntegral
      dsimp only [μ, windingMeasure3]
      rw [lintegral_sum_measure]
      have hterm : ∀ m : ℤ,
          ∫⁻ x, ‖f x‖ₑ ∂(ENNReal.ofReal (sectorWeight3 v L T N m / Z0) • Measure.dirac (m : ℝ)) =
          ENNReal.ofReal (sectorWeight3 v L T N m / Z0 * ‖f (m : ℝ)‖) := fun m => by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hfm.enorm,
          ← ofReal_norm, ← ENNReal.ofReal_mul (hw_nn m)]
      rw [tsum_congr hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hw_nn m) (norm_nonneg _)) hsf]
      exact ENNReal.ofReal_lt_top
    have hint : Integrable f μ := ⟨hfm.aestronglyMeasurable, hfin⟩
    refine ⟨hint, ?_⟩
    dsimp only [μ, windingMeasure3]
    rw [integral_sum_measure hint]
    refine tsum_congr fun m => ?_
    rw [integral_smul_measure, integral_dirac f (m : ℝ), ENNReal.toReal_ofReal (hw_nn m)]
  refine ⟨ℝ, inferInstance, μ, id, hprob, measurable_id, hZ0, ?_, ?_, ?_⟩
  · -- (i) Twisted partition function = Z(0) * complexMGF id μ (θ * I)
    intro θ
    have hcf := hint_of_summable (fun x : ℝ => Complex.exp ((θ * Complex.I) * (x : ℂ)))
      (by fun_prop) (by
        have h := hsum_one.1.div_const Z0
        refine h.congr fun m => ?_
        have hnorm : ‖Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ))‖ = 1 := by
          have : (θ * Complex.I) * ((m : ℝ) : ℂ) = (((θ * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hnorm, mul_one, abs_one, one_mul])
    unfold complexMGF
    dsimp only [id_eq]
    rw [hcf.2, hZ0_eq]
    have hcos_sum := tsum_sectorWeight3_mul hv hL hT N (fun m => Real.cos (θ * (m : ℝ))) fun σ => by
      refine Summable.of_nonneg_of_le (fun u => mul_nonneg (abs_nonneg _) (shiftTrace3_nonneg hK u))
        (fun u => ?_) ((isFrame3_closed hL N σ).summable_shiftTrace3 hK hL ht)
      exact mul_le_of_le_one_left (shiftTrace3_nonneg hK u) (Real.abs_cos_le_one _)
    have hsin_sum : Summable fun m : ℤ => (sectorWeight3 v L T N m / Z0) * Real.sin (θ * (m : ℝ)) := by
      refine Summable.of_norm ((hsum_one.1.div_const Z0).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn m), abs_one, one_mul]
      exact mul_le_of_le_one_right (hw_nn m) (Real.abs_sin_le_one _)
    have hsin_zero : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) * Real.sin (θ * (m : ℝ))) = 0 := by
      have hneg : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) * Real.sin (θ * (m : ℝ))) =
          -(∑' m : ℤ, (sectorWeight3 v L T N m / Z0) * Real.sin (θ * (m : ℝ))) := by
        rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
        refine tsum_congr fun m => ?_
        change (sectorWeight3 v L T N (-m) / Z0) * Real.sin (θ * ((-m : ℤ) : ℝ)) = _
        rw [sectorWeight3_neg hv hL hT N m, Int.cast_neg, mul_neg, Real.sin_neg]; ring
      linarith
    have hcos_val : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) * Real.cos (θ * (m : ℝ))) =
        (partitionFunction3 v L T N θ).re / Z0 := by
      have h1 : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) * Real.cos (θ * (m : ℝ))) =
          (∑' m : ℤ, Real.cos (θ * (m : ℝ)) * sectorWeight3 v L T N m) / Z0 := by
        rw [← tsum_div_const]
        exact tsum_congr fun m => by ring
      rw [h1, hcos_sum.2, re_partitionFunction3 hv hL hT]
      unfold closedSum3 shiftSum3
      congr 2
      refine Finset.sum_congr rfl fun σ _ => tsum_congr fun u => ?_
      dsimp only
      rw [Int.cast_sum]; ring
    have hsum_c : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ))) =
        (((partitionFunction3 v L T N θ).re / Z0 : ℝ) : ℂ) := by
      have hre : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ))).re =
          (partitionFunction3 v L T N θ).re / Z0 := by
        have hs : Summable fun m : ℤ =>
            (sectorWeight3 v L T N m / Z0) • Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ)) := by
          refine Summable.of_norm ((hsum_one.1.div_const Z0).congr fun m => ?_)
          rw [norm_smul, Real.norm_of_nonneg (hw_nn m), abs_one, one_mul]
          have : (θ * Complex.I) * ((m : ℝ) : ℂ) = (((θ * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [Complex.re_tsum hs, ← hcos_val]
        refine tsum_congr fun m => ?_
        rw [Complex.real_smul, Complex.re_ofReal_mul]
        have : (θ * Complex.I) * ((m : ℝ) : ℂ) = (((θ * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I_re]
      have him : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ))).im = 0 := by
        have hs : Summable fun m : ℤ =>
            (sectorWeight3 v L T N m / Z0) • Complex.exp ((θ * Complex.I) * ((m : ℝ) : ℂ)) := by
          refine Summable.of_norm ((hsum_one.1.div_const Z0).congr fun m => ?_)
          rw [norm_smul, Real.norm_of_nonneg (hw_nn m), abs_one, one_mul]
          have : (θ * Complex.I) * ((m : ℝ) : ℂ) = (((θ * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [Complex.im_tsum hs, ← hsin_zero]
        refine tsum_congr fun m => ?_
        rw [Complex.real_smul, Complex.im_ofReal_mul]
        have : (θ * Complex.I) * ((m : ℝ) : ℂ) = (((θ * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_ofReal_mul_I_im]
      exact Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
    rw [hsum_c, ← Complex.ofReal_mul, mul_div_cancel₀ _ hZ0_pos.ne']
  · -- (ii-a) Exponential integrability for all real t
    intro t
    have hexp := tsum_sectorWeight3_mul hv hL hT N (fun m => Real.exp (t * (m : ℝ))) fun σ => by
      refine ((isFrame3_closed hL N σ).summable_exp_weight hK hL ht t).congr fun u => ?_
      rw [abs_of_pos (Real.exp_pos _), Int.cast_sum]
    exact (hint_of_summable (fun x : ℝ => Real.exp (t * x)) (by fun_prop) (by
      refine (hexp.1.div_const Z0).congr fun m => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _)]; ring)).1
  · -- (ii-b) Sub-Gaussian MGF bound from closedSum3_exp_le + scale_relation
    intro t
    have hexp := tsum_sectorWeight3_mul hv hL hT N (fun m => Real.exp (t * (m : ℝ))) fun σ => by
      refine ((isFrame3_closed hL N σ).summable_exp_weight hK hL ht t).congr fun u => ?_
      rw [abs_of_pos (Real.exp_pos _), Int.cast_sum]
    have hint_t := hint_of_summable (fun x : ℝ => Real.exp (t * x)) (by fun_prop) (by
      refine (hexp.1.div_const Z0).congr fun m => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _)]; ring)
    unfold mgf
    dsimp only [id_eq]
    rw [hint_t.2]
    have hval : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • Real.exp (t * (m : ℝ))) =
        closedSum3 L N (fun u => Real.exp (t * ∑ i, (u i 0 : ℝ))) (planeKernel3 v L (1 / T)) / Z0 := by
      have h1 : (∑' m : ℤ, (sectorWeight3 v L T N m / Z0) • Real.exp (t * (m : ℝ))) =
          (∑' m : ℤ, Real.exp (t * (m : ℝ)) * sectorWeight3 v L T N m) / Z0 := by
        rw [← tsum_div_const]
        exact tsum_congr fun m => by simp only [smul_eq_mul]; ring
      rw [h1, hexp.2]
      congr 2; funext u; rw [Int.cast_sum]
    rw [hval, div_le_iff₀ hZ0_pos]
    have hbd := closedSum3_exp_le hv hL hT N t
    have hscale : (N : ℝ) * (1 / T) * t ^ 2 / L ^ 2 =
        cConst * betaR ρ T * (N : ℝ) * t ^ 2 / boxS ρ L ^ 2 := by
      have hs := scale_relation (L := L) hρ hT
      have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
      have hc := cConst_pos
      have hβ := betaR_pos hρ hT
      have hTL : T * L ^ 2 * (cConst * betaR ρ T) = boxS ρ L ^ 2 := by
        rw [hs, div_mul_cancel₀ _ (by positivity)]
      field_simp
      rw [← hTL]; ring
    rw [← hscale]
    exact hbd

/-- Concrete Lemma 2.1(iii) for `superfluidFraction3 v L T N`: exact winding-variance identity
and universal bounds `0 ≤ f_s(N, L, T) ≤ 1`. -/
theorem superfluidFraction3_bounds {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    0 ≤ superfluidFraction3 v L T N ∧ superfluidFraction3 v L T N ≤ 1 := by
  obtain ⟨Ω, mΩ, μ, W, hprob, hW, hZ0', hZ, hint, hmgf⟩ :=
    windingInputs_concrete hv hL hT hρ N hZ0
  have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
  have hc := cConst_pos
  have hβ := betaR_pos hρ hT
  have h3 := @lemma_2_1_iii_proof Ω mΩ μ hprob W hW N hN L T (boxS ρ L) cConst (betaR ρ T)
    hL hT hS hc hβ (scale_relation hρ hT)
    (fun θ => (partitionFunction3 v L T N θ).re) hZ0' hZ hint hmgf
  exact ⟨h3.2.2.1, h3.2.2.2⟩

/-- The twisted canonical partition function `partitionFunction3 v L T N θ` is real-valued for
every real twist `θ` (by reflection invariance `W ↦ -W` of the winding sector weights). -/
theorem im_partitionFunction3_eq_zero {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (N : ℕ) (θ : ℝ) :
    (partitionFunction3 v L T N θ).im = 0 := by
  have := isFiniteMeasure_cellVol3 hL N
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin N) hv L ht
  rw [partitionFunction3_eq hv hL hT, Complex.im_ofReal_mul, Complex.im_sum]
  have hsin_sum := tsum_sectorWeight3_mul hv hL hT N (fun m => Real.sin (θ * (m : ℝ))) fun σ => by
    refine Summable.of_nonneg_of_le (fun u => mul_nonneg (abs_nonneg _) (shiftTrace3_nonneg hK u))
      (fun u => ?_) ((isFrame3_closed hL N σ).summable_shiftTrace3 hK hL ht)
    exact mul_le_of_le_one_left (shiftTrace3_nonneg hK u) (Real.abs_sin_le_one _)
  have him_eq : ((N ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
      (∑' u : Fin N → Fin 3 → ℤ,
        Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
          (shiftTrace3 (cellVol3 L N) (fun X => X) (fun X => X ∘ σ) L
            (planeKernel3 v L (1 / T)) u : ℂ)).im =
      -(∑' m : ℤ, Real.sin (θ * (m : ℝ)) * sectorWeight3 v L T N m) := by
    rw [hsin_sum.2]
    unfold closedSum3 shiftSum3
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hs : Summable fun u : Fin N → Fin 3 → ℤ =>
        Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
          (shiftTrace3 (cellVol3 L N) (fun X => X) (fun X => X ∘ σ) L
            (planeKernel3 v L (1 / T)) u : ℂ) := by
      refine Summable.of_norm (((isFrame3_closed hL N σ).summable_shiftTrace3 hK hL ht).congr
        fun u => ?_)
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (shiftTrace3_nonneg hK u)]
    rw [Complex.im_tsum hs, ← tsum_neg]
    refine tsum_congr fun u => ?_
    rw [Complex.im_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    dsimp only
    rw [Int.cast_sum]
    ring
  rw [him_eq]
  have hneg : (∑' m : ℤ, Real.sin (θ * (m : ℝ)) * sectorWeight3 v L T N m) =
      -(∑' m : ℤ, Real.sin (θ * (m : ℝ)) * sectorWeight3 v L T N m) := by
    rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m => ?_
    change Real.sin (θ * ((-m : ℤ) : ℝ)) * sectorWeight3 v L T N (-m) = _
    rw [sectorWeight3_neg hv hL hT N m, Int.cast_neg, mul_neg, Real.sin_neg]; ring
  linarith

/-- **Concrete Lemma 2.1 (i)–(iii)** for the three-dimensional continuum Bose gas
`partitionFunction3 v L T N` / `superfluidFraction3 v L T N` (100% unconditional for any
measurable nonnegative pair potential `v : ℝ → [0, ∞]` with positive untwisted partition function):
there exists a probability space `(Ω, μ)` carrying a measurable winding random variable `W : Ω → ℝ`
such that:
- (i) `Z_{N,L}(T, θ)` is real-valued (`Im Z_{N,L}(T, θ) = 0`) and
  `Z_{N,L}(T, θ) = Z_{N,L}(T, 0) · E[e^{i θ W}]` for every real `θ`;
- (ii) `E[e^{t W}] < ∞` and `E[e^{t W}] ≤ exp(c β N t² / S²)` for every real `t`;
- (iii) `f_s(N, L, T) = L² Var(W) / (2 T⁻¹ N) = S² Var(W) / (2 c β N)` and `0 ≤ f_s(N, L, T) ≤ 1`. -/
theorem lemma_2_1_concrete_proof {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N)
    (hZ0 : 0 < (partitionFunction3 v L T N 0).re) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (W : Ω → ℝ),
      IsProbabilityMeasure μ ∧ Measurable W ∧
      (∀ θ : ℝ, (partitionFunction3 v L T N θ).im = 0) ∧
      (∀ θ : ℝ, partitionFunction3 v L T N θ =
        partitionFunction3 v L T N 0 * complexMGF W μ (θ * Complex.I)) ∧
      (∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ) ∧
      (∀ t : ℝ, mgf W μ t ≤ Real.exp (cConst * betaR ρ T * N * t ^ 2 / boxS ρ L ^ 2)) ∧
      superfluidFraction3 v L T N = L ^ 2 * variance W μ / (2 * T⁻¹ * N) ∧
      superfluidFraction3 v L T N = boxS ρ L ^ 2 * variance W μ / (2 * cConst * betaR ρ T * N) ∧
      0 ≤ superfluidFraction3 v L T N ∧ superfluidFraction3 v L T N ≤ 1 := by
  obtain ⟨Ω, mΩ, μ, W, hprob, hW, hZ0', hZ, hint, hmgf⟩ :=
    windingInputs_concrete hv hL hT hρ N hZ0
  have him : ∀ θ : ℝ, (partitionFunction3 v L T N θ).im = 0 :=
    fun θ => im_partitionFunction3_eq_zero hv hL hT N θ
  have hZ_complex : ∀ θ : ℝ, partitionFunction3 v L T N θ =
      partitionFunction3 v L T N 0 * complexMGF W μ (θ * Complex.I) := fun θ => by
    have hθ : partitionFunction3 v L T N θ = ((partitionFunction3 v L T N θ).re : ℂ) :=
      Complex.ext rfl (by simp [him θ])
    have h0 : partitionFunction3 v L T N 0 = ((partitionFunction3 v L T N 0).re : ℂ) :=
      Complex.ext rfl (by simp [him 0])
    rw [hθ, h0]
    exact hZ θ
  have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
  have hc := cConst_pos
  have hβ := betaR_pos hρ hT
  have h3 := @lemma_2_1_iii_proof Ω mΩ μ hprob W hW N hN L T (boxS ρ L) cConst (betaR ρ T)
    hL hT hS hc hβ (scale_relation hρ hT)
    (fun θ => (partitionFunction3 v L T N θ).re) hZ0' hZ hint hmgf
  exact ⟨Ω, mΩ, μ, W, hprob, hW, him, hZ_complex, hint, hmgf, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2⟩

/-- Measurability of any admissible interaction (hard spheres or soft repulsive pair potential). -/
theorem IsAdmissibleInteraction.measurable {v : ℝ → ℝ≥0∞} {a : ℝ}
    (hv : IsAdmissibleInteraction v a) : Measurable v := by
  rcases hv with ⟨_, hhs⟩ | ⟨R₀, hsoft⟩
  · have heq : v = fun r : ℝ => if r ≤ a then ⊤ else 0 := funext hhs
    rw [heq]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · exact hsoft.measurable

end BoseSuperfluid.Model3D
