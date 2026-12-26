-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Routes.Defs
public import BoseSuperfluid.Proofs.Elementary
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.1, Step 1: Folded translated dyadic skeleton and `O(1/n)` encounter excess

Constructs the finite-depth folded translated `2^{-ℓ/4}` dyadic skeleton on `ℒ_n = (ℤ/nℤ)³`
with uniform transverse offset `V ∈ (ℤ/nℤ)²`, proves the first-moment bound (3.5), the conditional
future-sum bound (3.6), the `O(1/n)` exponential skeleton excess (3.7) via `prop_3_1_step1_proof`,
and the deterministic encounter comparisons (3.8).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoseSuperfluid.Routes

/-- Constant `c₀ = (1 - 2^{-1/4}) / 2` ensuring `|v_i^{(j)}| ≤ 1/2`. -/
def dyadicC0 : ℝ := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ))) / 2

/-- Truncated dyadic velocity `v_i^{(j)}` (`1 ≤ i ≤ h = n / 2`) using levels
`0 ≤ ℓ ≤ Nat.log 2 (n / 2)`. Since every aligned dyadic block inside `{1, ..., h}` has
`2^ℓ ≤ h`, truncating at `Nat.log 2 h` preserves both `|v_i^{(j)}| ≤ 1/2` and the full
dyadic-block conditional density bound. -/
def skelVel (n : ℕ) (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)
    (j : Fin 2) (i : ℕ) : ℝ :=
  dyadicC0 * ∑ ℓ : Fin (Nat.log 2 (n / 2) + 1),
    (2 : ℝ) ^ (-(ℓ.val : ℝ) / 4) *
      if h : (i - 1) / 2 ^ ℓ.val < n / 2 + 1 then
        U j ℓ ⟨(i - 1) / 2 ^ ℓ.val, h⟩
      else 0

/-- Partial sum `Z_t^{(j)} = ∑_{i=1}^t v_i^{(j)}` (`0 ≤ t ≤ n / 2`). -/
def skelZ (n : ℕ) (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)
    (j : Fin 2) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 t, skelVel n U j i

/-- Folded index `j(t) = min(t, n - t)` for `0 ≤ t ≤ n`. -/
def foldIdx (n t : ℕ) : ℕ := min t (n - t)

/-- Nominal lifted skeleton vertex `u_t ∈ ℤ³` for `0 ≤ t ≤ n` (equation (3.4)). -/
def nominalVertex (n : ℕ) (a : SkelAux n) (t : ℕ) : Fin 3 → ℤ :=
  fun coord =>
    match coord with
    | 0 => (t : ℤ)
    | 1 => ((a.1 0).val : ℤ) + ⌊skelZ n a.2 0 (foldIdx n t)⌋
    | 2 => ((a.1 1).val : ℤ) + ⌊skelZ n a.2 1 (foldIdx n t)⌋

/-- Nearest-neighbor refinement of a single step `u_t → u_{t+1}` where the first coordinate
increases by `1` and each transverse coordinate changes by at most `1`: step first in coord 0,
then coord 1 (if nonzero), then coord 2 (if nonzero). -/
def refineStep (x y : Fin 3 → ℤ) : List (Fin 3 → ℤ) :=
  let p1 : Fin 3 → ℤ := ![y 0, x 1, x 2]
  let p2 : Fin 3 → ℤ := ![y 0, y 1, x 2]
  [p1] ++ (if y 1 ≠ x 1 then [p2] else []) ++ (if y 2 ≠ x 2 then [y] else [])

/-- Lifted nearest-neighbor skeleton walk `Γ` from `u_0` to `u_n = u_0 + n e_1` in `ℤ³`,
keeping each step's original longitudinal level `t ∈ {0, ..., n}` alongside the vertex. -/
def liftedSkeletonTagged (n : ℕ) (a : SkelAux n) : List ((Fin 3 → ℤ) × ℕ) :=
  (nominalVertex n a 0, 0) ::
    ((List.range n).flatMap fun t =>
      (refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))).map fun v => (v, t + 1))

/-- Unannotated lifted skeleton walk `Γ` in `ℤ³`. -/
def liftedSkeleton (n : ℕ) (a : SkelAux n) : List (Fin 3 → ℤ) :=
  (liftedSkeletonTagged n a).map Prod.fst

/-- Projected skeleton walk in `ℒ_n = (ℤ/nℤ)³`. -/
def projSkeleton (n : ℕ) (a : SkelAux n) : List (Lorus n) :=
  (liftedSkeleton n a).map (projTorus n)

/-- Uniform probability measure on `[-1, 1] ⊂ ℝ`. -/
def uniformIcc : Measure ℝ :=
  (ENNReal.ofReal (1 / 2)) • (volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Auxiliary probability measure `ν n` on `SkelAux n`: uniform on `(ℤ/nℤ)²` times independent
`Uniform[-1, 1]` on all velocity array entries. -/
def skelMeasure (n : ℕ) [NeZero n] : Measure (SkelAux n) :=
  let μV : Measure (Fin 2 → ZMod n) :=
    (ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹) • Measure.count
  let μU : Measure (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) :=
    Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => uniformIcc
  μV.prod μU

/-- Transverse distance `D_t` between two nominal skeletons at folded time `0 ≤ t ≤ h`. -/
def skelTransDist (n : ℕ) [NeZero n] (a a' : SkelAux n) (t : ℕ) : ℕ :=
  transDist
    (fun j : Fin 2 => ((nominalVertex n a t (j.succ) : ℤ) : ZMod n))
    (fun j : Fin 2 => ((nominalVertex n a' t (j.succ) : ℤ) : ZMod n))

/-- Decay statistic `X_t = exp(-D_t / σ₀)` for `0 ≤ t ≤ h`. -/
def skelDecay (n : ℕ) [NeZero n] (σ₀ : ℝ) (a a' : SkelAux n) (t : ℕ) : ℝ :=
  Real.exp (-(skelTransDist n a a' t : ℝ) / σ₀)

/-- Occurrence-level range-`R` encounter count `J_R^{occ}(Γ, Γ')`. -/
def skelOccEncounter (n : ℕ) [NeZero n] (R : ℕ) (a a' : SkelAux n) : ℕ :=
  ((projSkeleton n a).map fun z =>
    ((projSkeleton n a').filter fun z' => torusDist z z' ≤ R).length).sum

/-- Exponential distance statistic `𝒮_r(Γ, Γ') = ∑_{z ∈ Γ} exp(-d(z, Γ') / r)`. -/
def skelExpDist (n : ℕ) [NeZero n] (r : ℕ) (a a' : SkelAux n) : ℝ :=
  ((projSkeleton n a).map fun z =>
    Real.exp (-((((projSkeleton n a').map (torusDist z)).foldr min n : ℕ) : ℝ) / (r : ℝ))).sum

theorem isProbabilityMeasure_uniformIcc : IsProbabilityMeasure uniformIcc := by
  constructor
  unfold uniformIcc
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [show (1 : ℝ) - -1 = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem isProbabilityMeasure_skelMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (skelMeasure n) := by
  have : IsProbabilityMeasure uniformIcc := isProbabilityMeasure_uniformIcc
  have hμV : IsProbabilityMeasure
      ((ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹) • (Measure.count : Measure (Fin 2 → ZMod n))) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : 0 < n := NeZero.pos n
      positivity
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le),
      inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one]
  unfold skelMeasure
  infer_instance

theorem dyadicC0_pos : 0 < dyadicC0 := by
  unfold dyadicC0
  have h1 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  linarith

theorem abs_skelVel_le_half (n : ℕ)
    (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)
    (hU : ∀ j ℓ k, U j ℓ k ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 2) (i : ℕ) :
    |skelVel n U j i| ≤ 1 / 2 := by
  unfold skelVel
  have hc0 : 0 < dyadicC0 := dyadicC0_pos
  rw [abs_mul, abs_of_pos hc0]
  set r : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hsum_le : |∑ ℓ : Fin (Nat.log 2 (n / 2) + 1),
      (2 : ℝ) ^ (-(ℓ.val : ℝ) / 4) *
        if h : (i - 1) / 2 ^ ℓ.val < n / 2 + 1 then
          U j ℓ ⟨(i - 1) / 2 ^ ℓ.val, h⟩
        else 0| ≤ ∑ ℓ ∈ Finset.range (Nat.log 2 (n / 2) + 1), r ^ ℓ := by
    calc |∑ ℓ : Fin (Nat.log 2 (n / 2) + 1), _|
        ≤ ∑ ℓ : Fin (Nat.log 2 (n / 2) + 1),
            |(2 : ℝ) ^ (-(ℓ.val : ℝ) / 4) *
              if h : (i - 1) / 2 ^ ℓ.val < n / 2 + 1 then
                U j ℓ ⟨(i - 1) / 2 ^ ℓ.val, h⟩
              else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ : Fin (Nat.log 2 (n / 2) + 1), r ^ ℓ.val := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have hpow : (2 : ℝ) ^ (-(ℓ.val : ℝ) / 4) = r ^ ℓ.val := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [hpow]
          have hUabs : |if h : (i - 1) / 2 ^ ℓ.val < n / 2 + 1 then
              U j ℓ ⟨(i - 1) / 2 ^ ℓ.val, h⟩ else 0| ≤ 1 := by
            split_ifs with h
            · exact abs_le.2 (hU j ℓ ⟨(i - 1) / 2 ^ ℓ.val, h⟩)
            · norm_num
          simpa using mul_le_mul_of_nonneg_left hUabs (pow_nonneg hr0 ℓ.val)
      _ = ∑ ℓ ∈ Finset.range (Nat.log 2 (n / 2) + 1), r ^ ℓ := Fin.sum_univ_eq_sum_range _ _
  have hgeom : ∑ ℓ ∈ Finset.range (Nat.log 2 (n / 2) + 1), r ^ ℓ ≤ (1 - r)⁻¹ := by
    rw [geom_sum_eq hr1.ne]
    have h1r : 0 < 1 - r := by linarith
    have hr1ne : r - 1 ≠ 0 := by linarith
    have hnum : (r ^ (Nat.log 2 (n / 2) + 1) - 1) / (r - 1) = (1 - r ^ (Nat.log 2 (n / 2) + 1)) / (1 - r) := by
      rw [div_eq_div_iff hr1ne h1r.ne']; ring
    rw [hnum, div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
    linarith [pow_nonneg hr0 (Nat.log 2 (n / 2) + 1)]
  calc dyadicC0 * |∑ ℓ : Fin (Nat.log 2 (n / 2) + 1), _|
      ≤ dyadicC0 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (hsum_le.trans hgeom) hc0.le
    _ = 1 / 2 := by
        unfold dyadicC0
        have h1r : 1 - r ≠ 0 := by linarith
        dsimp only [r] at h1r ⊢
        field_simp

theorem abs_skelZ_sub_le (n : ℕ)
    (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)
    (hU : ∀ j ℓ k, U j ℓ k ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 2) (s t : ℕ) :
    |skelZ n U j t - skelZ n U j s| ≤ |(t : ℝ) - (s : ℝ)| / 2 := by
  have hmono : ∀ a b : ℕ, a ≤ b → |skelZ n U j b - skelZ n U j a| ≤ ((b - a : ℕ) : ℝ) / 2 := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hstep : skelZ n U j (k + 1) - skelZ n U j k = skelVel n U j (k + 1) := by
        unfold skelZ
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      have htri : skelZ n U j (k + 1) - skelZ n U j a =
          (skelZ n U j (k + 1) - skelZ n U j k) + (skelZ n U j k - skelZ n U j a) := by ring
      rw [htri]
      calc |(skelZ n U j (k + 1) - skelZ n U j k) + (skelZ n U j k - skelZ n U j a)|
          ≤ |skelZ n U j (k + 1) - skelZ n U j k| + |skelZ n U j k - skelZ n U j a| := abs_add_le _ _
        _ ≤ 1 / 2 + ((k - a : ℕ) : ℝ) / 2 := by
            rw [hstep]; exact add_le_add (abs_skelVel_le_half n U hU j (k + 1)) ih
        _ = ((k + 1 - a : ℕ) : ℝ) / 2 := by
            have : k + 1 - a = (k - a) + 1 := by omega
            rw [this]; push_cast; ring
  rcases le_total s t with hst | hts
  · have h := hmono s t hst
    rwa [Nat.cast_sub hst, ← abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hst))] at h
  · have h := hmono t s hts
    rw [Nat.cast_sub hts] at h
    rw [abs_sub_comm (skelZ n U j t) (skelZ n U j s),
      abs_sub_comm (t : ℝ) (s : ℝ), abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hts))]
    exact h

/-- Step 1 deterministic geometry of the lifted skeleton: endpoint shift `u_n = u_0 + n e_1`,
nearest-neighbor adjacency, transverse span `≤ n / 4 + 2`, and index-vs-x0 bound. -/
theorem liftedSkeleton_geom (n : ℕ) (hn : 4 ≤ n) (a : SkelAux n)
    (hU : ∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) :
    nominalVertex n a n = (fun c => nominalVertex n a 0 c + (if c = 0 then (n : ℤ) else 0)) ∧
    (liftedSkeleton n a).IsChain intNearest ∧
    (∀ p ∈ liftedSkeletonTagged n a,
      p.2 ≤ n ∧ |(p.1 0 : ℤ) - (p.2 : ℤ)| ≤ 1 ∧
      ∀ j : Fin 2, |(p.1 j.succ : ℤ) - (nominalVertex n a 0 j.succ : ℤ)| ≤ (n / 4 : ℤ) + 2) := by
  have hfold0 : foldIdx n 0 = 0 := by simp [foldIdx]
  have hfoldn : foldIdx n n = 0 := by simp [foldIdx]
  have hZ0 : ∀ j, skelZ n a.2 j 0 = 0 := fun j => by simp [skelZ]
  have hend : nominalVertex n a n = fun c => nominalVertex n a 0 c + (if c = 0 then (n : ℤ) else 0) := by
    funext c
    fin_cases c <;> simp [nominalVertex, hfold0, hfoldn, hZ0]
  have hstep_trans : ∀ t : ℕ, t < n → ∀ j : Fin 2,
      |nominalVertex n a (t + 1) j.succ - nominalVertex n a t j.succ| ≤ 1 := by
    intro t ht j
    have hfd : |((foldIdx n (t + 1) : ℤ) - (foldIdx n t : ℤ))| ≤ 1 := by
      unfold foldIdx; rw [abs_le]; omega
    have hZdiff : |skelZ n a.2 j (foldIdx n (t + 1)) - skelZ n a.2 j (foldIdx n t)| ≤ 1 / 2 := by
      have h1 := abs_skelZ_sub_le n a.2 hU j (foldIdx n t) (foldIdx n (t + 1))
      have h2 : |(foldIdx n (t + 1) : ℝ) - (foldIdx n t : ℝ)| ≤ 1 := by exact_mod_cast hfd
      linarith
    have hfl : |⌊skelZ n a.2 j (foldIdx n (t + 1))⌋ - ⌊skelZ n a.2 j (foldIdx n t)⌋| ≤ 1 := by
      rw [abs_le] at hZdiff ⊢
      constructor
      · have h1 : (⌊skelZ n a.2 j (foldIdx n t)⌋ : ℝ) - 1 < skelZ n a.2 j (foldIdx n (t + 1)) := by
          linarith [Int.floor_le (skelZ n a.2 j (foldIdx n t))]
        have h2 : (⌊skelZ n a.2 j (foldIdx n t)⌋ - 1 : ℤ) ≤ ⌊skelZ n a.2 j (foldIdx n (t + 1))⌋ :=
          Int.le_floor.2 (by push_cast; linarith)
        omega
      · have h1 : skelZ n a.2 j (foldIdx n (t + 1)) < (⌊skelZ n a.2 j (foldIdx n t)⌋ : ℝ) + 2 := by
          linarith [Int.lt_floor_add_one (skelZ n a.2 j (foldIdx n t))]
        have h2 : ⌊skelZ n a.2 j (foldIdx n (t + 1))⌋ < ⌊skelZ n a.2 j (foldIdx n t)⌋ + 2 := by
          have : (⌊skelZ n a.2 j (foldIdx n (t + 1))⌋ : ℝ) < (⌊skelZ n a.2 j (foldIdx n t)⌋ : ℝ) + 2 :=
            (Int.floor_le _).trans_lt h1
          exact_mod_cast this
        omega
    fin_cases j <;> simpa [nominalVertex] using hfl
  -- Refine-step chain & endpoint helper
  have hrefine_chain : ∀ (x y : Fin 3 → ℤ),
      y 0 - x 0 = 1 → |y 1 - x 1| ≤ 1 → |y 2 - x 2| ≤ 1 →
      (x :: refineStep x y).IsChain intNearest ∧
      (refineStep x y).getLast? = some y ∧
      ∀ v ∈ refineStep x y, v 0 = y 0 ∧ (v 1 = x 1 ∨ v 1 = y 1) ∧ (v 2 = x 2 ∨ v 2 = y 2) := by
    intro x y h0 h1 h2
    have hnn0 : intNearest x ![y 0, x 1, x 2] :=
      ⟨0, Or.inl (by simp [h0]), fun j hj => by fin_cases j <;> simp_all⟩
    have hnn1 : y 1 ≠ x 1 → intNearest ![y 0, x 1, x 2] ![y 0, y 1, x 2] := fun hne =>
      ⟨1, by rw [abs_le] at h1; simp; omega, fun j hj => by fin_cases j <;> simp_all⟩
    have hnn2 : y 2 ≠ x 2 → intNearest ![y 0, y 1, x 2] y := fun hne =>
      ⟨2, by rw [abs_le] at h2; simp; omega, fun j hj => by fin_cases j <;> simp_all⟩
    have hnn2' : y 1 = x 1 → y 2 ≠ x 2 → intNearest ![y 0, x 1, x 2] y := fun heq hne =>
      ⟨2, by rw [abs_le] at h2; simp; omega, fun j hj => by fin_cases j <;> simp_all⟩
    have heq_p1 : y 1 = x 1 → y 2 = x 2 → (![y 0, x 1, x 2] : Fin 3 → ℤ) = y := fun h1e h2e => by
      ext j; fin_cases j <;> simp [h1e, h2e]
    have heq_p2 : y 2 = x 2 → (![y 0, y 1, x 2] : Fin 3 → ℤ) = y := fun h2e => by
      ext j; fin_cases j <;> simp [h2e]
    by_cases hy1 : y 1 ≠ x 1 <;> by_cases hy2 : y 2 ≠ x 2
    · have heq : refineStep x y = [![y 0, x 1, x 2], ![y 0, y 1, x 2], y] := by
        unfold refineStep; simp [hy1, hy2]
      rw [heq]
      refine ⟨by simp [List.isChain_cons_cons, hnn0, hnn1 hy1, hnn2 hy2], rfl, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    · push_neg at hy2
      have heq : refineStep x y = [![y 0, x 1, x 2], ![y 0, y 1, x 2]] := by
        unfold refineStep; simp [hy1, hy2]
      rw [heq]
      refine ⟨by simp [List.isChain_cons_cons, hnn0, hnn1 hy1], by simp [heq_p2 hy2], ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [hy2]
    · push_neg at hy1
      have heq : refineStep x y = [![y 0, x 1, x 2], y] := by
        unfold refineStep; simp [hy1, hy2]
      rw [heq]
      refine ⟨by simp [List.isChain_cons_cons, hnn0, hnn2' hy1 hy2], rfl, ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp
    · push_neg at hy1 hy2
      have heq : refineStep x y = [![y 0, x 1, x 2]] := by
        unfold refineStep; simp [hy1, hy2]
      rw [heq]
      refine ⟨by simp [List.isChain_cons_cons, hnn0], by simp [heq_p1 hy1 hy2], ?_⟩
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl; simp [hy1, hy2]
  have hchain : (liftedSkeleton n a).IsChain intNearest := by
    have haux : ∀ k : ℕ, k ≤ n →
        let L := nominalVertex n a 0 :: ((List.range k).flatMap fun t =>
          refineStep (nominalVertex n a t) (nominalVertex n a (t + 1)))
        L.IsChain intNearest ∧ L.getLast? = some (nominalVertex n a k) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨ih_c, ih_last⟩ := ih (by omega)
        have hstep := hrefine_chain (nominalVertex n a k) (nominalVertex n a (k + 1))
          (by simp [nominalVertex]) (hstep_trans k (by omega) 0) (hstep_trans k (by omega) 1)
        have hflat : (nominalVertex n a 0 :: ((List.range (k + 1)).flatMap fun t =>
            refineStep (nominalVertex n a t) (nominalVertex n a (t + 1)))) =
            (nominalVertex n a 0 :: ((List.range k).flatMap fun t =>
              refineStep (nominalVertex n a t) (nominalVertex n a (t + 1)))) ++
            refineStep (nominalVertex n a k) (nominalVertex n a (k + 1)) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]
        have hne_ref : refineStep (nominalVertex n a k) (nominalVertex n a (k + 1)) ≠ [] := by
          unfold refineStep; simp
        refine ⟨?_, ?_⟩
        · rw [hflat, List.isChain_append]
          refine ⟨ih_c, ?_, ?_⟩
          · exact hstep.1.tail
          · intro x hx y hy
            rw [ih_last] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            subst hx
            cases href : refineStep (nominalVertex n a k) (nominalVertex n a (k + 1)) with
            | nil => exact absurd href hne_ref
            | cons z zs =>
              rw [href] at hy
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hy
              have hc := hstep.1
              rw [href, List.isChain_cons_cons] at hc
              exact hc.1
        · rw [hflat, List.getLast?_append_of_ne_nil _ hne_ref]
          exact hstep.2.1
    have hmap : liftedSkeleton n a = nominalVertex n a 0 :: ((List.range n).flatMap fun t =>
        refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))) := by
      unfold liftedSkeleton liftedSkeletonTagged
      simp [List.map_flatMap, List.map_map, Function.comp_def]
    rw [hmap]
    exact (haux n le_rfl).1
  have hnom_span : ∀ t : ℕ, t ≤ n → ∀ j : Fin 2,
      |(nominalVertex n a t j.succ : ℤ) - (nominalVertex n a 0 j.succ : ℤ)| ≤ (n / 4 : ℤ) + 2 := by
    intro t ht j
    have hjt : foldIdx n t ≤ n / 2 := by unfold foldIdx; omega
    have hZ : |skelZ n a.2 j (foldIdx n t)| ≤ (n / 2 : ℕ) / (2 : ℝ) := by
      have h1 := abs_skelZ_sub_le n a.2 hU j 0 (foldIdx n t)
      rw [hZ0 j, sub_zero, Nat.cast_zero, sub_zero,
        abs_of_nonneg (a := (foldIdx n t : ℝ)) (Nat.cast_nonneg _)] at h1
      have h2 : (foldIdx n t : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast hjt
      linarith
    have hfl : |⌊skelZ n a.2 j (foldIdx n t)⌋| ≤ (n / 4 : ℤ) + 2 := by
      rw [abs_le] at hZ ⊢
      have hn4 : ((n / 2 : ℕ) : ℝ) / 2 ≤ ((n / 4 : ℤ) : ℝ) + 1 := by
        have hnat : (n / 2 : ℕ) ≤ 2 * (n / 4) + 1 := by omega
        have hcast : ((n / 2 : ℕ) : ℝ) ≤ ((2 * (n / 4) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hdiv : ((n / 4 : ℕ) : ℝ) = ((n / 4 : ℤ) : ℝ) := by norm_cast
        push_cast at hcast
        linarith
      constructor
      · have h1 : (((-((n / 4 : ℤ) + 2) : ℤ) : ℝ)) ≤ skelZ n a.2 j (foldIdx n t) := by
          push_cast; linarith
        exact Int.le_floor.2 h1
      · have h1 : (⌊skelZ n a.2 j (foldIdx n t)⌋ : ℝ) < (((n / 4 : ℤ) + 2 : ℤ) : ℝ) + 1 := by
          push_cast; linarith [Int.floor_le (skelZ n a.2 j (foldIdx n t))]
        have h2 : ⌊skelZ n a.2 j (foldIdx n t)⌋ < (n / 4 : ℤ) + 2 + 1 := by exact_mod_cast h1
        omega
    fin_cases j <;> simpa [nominalVertex, hfold0, hZ0] using hfl
  refine ⟨hend, hchain, ?_⟩
  intro p hp
  unfold liftedSkeletonTagged at hp
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hp
  rcases hp with rfl | ⟨t, ht, v, hv, rfl⟩
  · refine ⟨Nat.zero_le n, by simp [nominalVertex], fun j => by simp; omega⟩
  · have hstep := (hrefine_chain (nominalVertex n a t) (nominalVertex n a (t + 1))
      (by simp [nominalVertex]) (hstep_trans t ht 0) (hstep_trans t ht 1)).2.2 v hv
    refine ⟨by omega, ?_, fun j => ?_⟩
    · dsimp only; rw [hstep.1]; simp [nominalVertex]
    · fin_cases j
      · change |v 1 - nominalVertex n a 0 1| ≤ (n / 4 : ℤ) + 2
        rcases hstep.2.1 with h1 | h1
        · rw [h1]; exact hnom_span t (by omega) 0
        · rw [h1]; exact hnom_span (t + 1) (by omega) 0
      · change |v 2 - nominalVertex n a 0 2| ≤ (n / 4 : ℤ) + 2
        rcases hstep.2.2 with h2 | h2
        · rw [h2]; exact hnom_span t (by omega) 1
        · rw [h2]; exact hnom_span (t + 1) (by omega) 1

/-- Periodic distance on `ZMod n`. -/
def zmodDist {n : ℕ} [NeZero n] (x y : ZMod n) : ℕ :=
  min (ZMod.val (x - y)) (ZMod.val (y - x))

theorem zmodDist_self {n : ℕ} [NeZero n] (x : ZMod n) : zmodDist x x = 0 := by
  simp [zmodDist]

theorem zmodDist_comm {n : ℕ} [NeZero n] (x y : ZMod n) : zmodDist x y = zmodDist y x := by
  simp [zmodDist, min_comm]

theorem zmodDist_le_of_int {n : ℕ} [NeZero n] {x y : ZMod n} {s : ℤ} (hs : x - y = (s : ZMod n)) :
    zmodDist x y ≤ s.natAbs := by
  unfold zmodDist
  by_cases h0 : 0 ≤ s
  · refine (min_le_left _ _).trans ?_
    have hs' : s = (s.natAbs : ℤ) := by omega
    rw [hs, hs', Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · refine (min_le_right _ _).trans ?_
    have hneg : y - x = ((-s : ℤ) : ZMod n) := by
      have : y - x = -(x - y) := by ring
      rw [this, hs]; push_cast; ring
    have hs' : -s = (s.natAbs : ℤ) := by omega
    rw [hneg, hs', Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le _ _

theorem zmodDist_exists_int {n : ℕ} [NeZero n] (x y : ZMod n) :
    ∃ s : ℤ, s.natAbs = zmodDist x y ∧ x - y = (s : ZMod n) := by
  unfold zmodDist
  by_cases h : ZMod.val (x - y) ≤ ZMod.val (y - x)
  · refine ⟨(ZMod.val (x - y) : ℤ), by rw [Int.natAbs_natCast, min_eq_left h], ?_⟩
    simp
  · refine ⟨-(ZMod.val (y - x) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)], ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring

theorem zmodDist_le_half {n : ℕ} [NeZero n] (x y : ZMod n) : 2 * zmodDist x y ≤ n := by
  unfold zmodDist
  by_cases hxy : x - y = 0
  · simp [hxy]
  · have hsum : ZMod.val (x - y) + ZMod.val (y - x) = n := by
      haveI : NeZero (x - y) := ⟨hxy⟩
      have hneg : y - x = -(x - y) := by ring
      rw [hneg, ZMod.val_neg_of_ne_zero (x - y)]
      have hlt : ZMod.val (x - y) < n := ZMod.val_lt _
      omega
    omega

theorem zmodDist_triangle {n : ℕ} [NeZero n] (x y z : ZMod n) :
    zmodDist x z ≤ zmodDist x y + zmodDist y z := by
  obtain ⟨s1, hs1, h1⟩ := zmodDist_exists_int x y
  obtain ⟨s2, hs2, h2⟩ := zmodDist_exists_int y z
  have h12 : x - z = ((s1 + s2 : ℤ) : ZMod n) := by
    push_cast; rw [← h1, ← h2]; ring
  calc zmodDist x z ≤ (s1 + s2).natAbs := zmodDist_le_of_int h12
    _ ≤ s1.natAbs + s2.natAbs := Int.natAbs_add_le s1 s2
    _ = zmodDist x y + zmodDist y z := by rw [hs1, hs2]

theorem zmodDist_int_le {n : ℕ} [NeZero n] (u v : ℤ) :
    zmodDist (u : ZMod n) (v : ZMod n) ≤ (u - v).natAbs :=
  zmodDist_le_of_int (by push_cast; ring)

theorem zmodDist_foldIdx {n : ℕ} [NeZero n] {t t' : ℕ} (ht : t ≤ n) (ht' : t' ≤ n) :
    ((foldIdx n t : ℤ) - (foldIdx n t' : ℤ)).natAbs ≤ zmodDist (t : ZMod n) (t' : ZMod n) := by
  obtain ⟨s, hs, hmod⟩ := zmodDist_exists_int (t : ZMod n) (t' : ZMod n)
  have h2s : 2 * s.natAbs ≤ n := hs ▸ zmodDist_le_half (t : ZMod n) (t' : ZMod n)
  have hzero : (((t : ℤ) - (t' : ℤ) - s : ℤ) : ZMod n) = 0 := by
    push_cast; rw [← hmod]; ring
  have hdvd : (n : ℤ) ∣ ((t : ℤ) - (t' : ℤ) - s) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hzero
  obtain ⟨k, hk⟩ := hdvd
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hn : 0 < (n : ℤ) := by exact_mod_cast NeZero.pos n
    by_contra hne
    have hs_le : -(n : ℤ) ≤ 2 * s ∧ 2 * s ≤ (n : ℤ) := by omega
    have hdiff : -(n : ℤ) ≤ (t : ℤ) - (t' : ℤ) ∧ (t : ℤ) - (t' : ℤ) ≤ (n : ℤ) := by omega
    have hlo : -3 * (n : ℤ) ≤ 2 * ((n : ℤ) * k) := by omega
    have hhi : 2 * ((n : ℤ) * k) ≤ 3 * (n : ℤ) := by omega
    have hk_lo : -1 ≤ k := by nlinarith
    have hk_hi : k ≤ 1 := by nlinarith
    omega
  rw [← hs]
  unfold foldIdx
  rcases hk_cases with rfl | rfl | rfl <;> omega

theorem zmodDist_le_torusDist {n : ℕ} [NeZero n] (x y : Lorus n) (i : Fin 3) :
    zmodDist (x i) (y i) ≤ torusDist x y :=
  Finset.le_sup (f := fun j : Fin 3 => zmodDist (x j) (y j)) (Finset.mem_univ i)

theorem torusDist_lt_n {n : ℕ} [NeZero n] (x y : Lorus n) : torusDist x y < n := by
  unfold torusDist
  rw [Finset.sup_lt_iff (NeZero.pos n)]
  intro i _
  exact (min_le_left _ _).trans_lt (ZMod.val_lt _)

theorem skelTransDist_le_of_tagged {n : ℕ} [NeZero n] (a a' : SkelAux n)
    (hU : ∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1)
    (hU' : ∀ j ℓ k, a'.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1)
    {p p' : (Fin 3 → ℤ) × ℕ}
    (hp : p ∈ liftedSkeletonTagged n a) (hp' : p' ∈ liftedSkeletonTagged n a') :
    skelTransDist n a a' (foldIdx n p.2) ≤ 3 * torusDist (projTorus n p.1) (projTorus n p'.1) + 3 := by
  have htagged_info : ∀ (b : SkelAux n),
      (∀ j ℓ k, b.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ q ∈ liftedSkeletonTagged n b,
        q.2 ≤ n ∧ q.1 0 = (q.2 : ℤ) ∧
        ∀ j : Fin 2, |q.1 j.succ - nominalVertex n b q.2 j.succ| ≤ 1 := by
    intro b hUb q hq
    unfold liftedSkeletonTagged at hq
    simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hq
    rcases hq with rfl | ⟨t, ht, v, hv, rfl⟩
    · exact ⟨Nat.zero_le n, by simp [nominalVertex], fun j => by simp⟩
    · refine ⟨by omega, ?_, fun j => ?_⟩
      · unfold refineStep at hv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with (rfl | hif1) | hif2
        · simp [nominalVertex]
        · split_ifs at hif1 with h1 <;> simp_all [nominalVertex]
        · split_ifs at hif2 with h2 <;> simp_all [nominalVertex]
      · have hstep_j : |nominalVertex n b (t + 1) j.succ - nominalVertex n b t j.succ| ≤ 1 := by
          have hfd : |((foldIdx n (t + 1) : ℤ) - (foldIdx n t : ℤ))| ≤ 1 := by
            unfold foldIdx; rw [abs_le]; omega
          have hZdiff : |skelZ n b.2 j (foldIdx n (t + 1)) - skelZ n b.2 j (foldIdx n t)| ≤ 1 / 2 := by
            have h1 := abs_skelZ_sub_le n b.2 hUb j (foldIdx n t) (foldIdx n (t + 1))
            have h2 : |(foldIdx n (t + 1) : ℝ) - (foldIdx n t : ℝ)| ≤ 1 := by exact_mod_cast hfd
            linarith
          have hfl : |⌊skelZ n b.2 j (foldIdx n (t + 1))⌋ - ⌊skelZ n b.2 j (foldIdx n t)⌋| ≤ 1 := by
            rw [abs_le] at hZdiff ⊢
            constructor
            · have h1 : (⌊skelZ n b.2 j (foldIdx n t)⌋ : ℝ) - 1 < skelZ n b.2 j (foldIdx n (t + 1)) := by
                linarith [Int.floor_le (skelZ n b.2 j (foldIdx n t))]
              have h2 : (⌊skelZ n b.2 j (foldIdx n t)⌋ - 1 : ℤ) ≤ ⌊skelZ n b.2 j (foldIdx n (t + 1))⌋ :=
                Int.le_floor.2 (by push_cast; linarith)
              omega
            · have h1 : skelZ n b.2 j (foldIdx n (t + 1)) < (⌊skelZ n b.2 j (foldIdx n t)⌋ : ℝ) + 2 := by
                linarith [Int.lt_floor_add_one (skelZ n b.2 j (foldIdx n t))]
              have h2 : ⌊skelZ n b.2 j (foldIdx n (t + 1))⌋ < ⌊skelZ n b.2 j (foldIdx n t)⌋ + 2 := by
                have : (⌊skelZ n b.2 j (foldIdx n (t + 1))⌋ : ℝ) < (⌊skelZ n b.2 j (foldIdx n t)⌋ : ℝ) + 2 :=
                  (Int.floor_le _).trans_lt h1
                exact_mod_cast this
              omega
          fin_cases j <;> simpa [nominalVertex] using hfl
        have hv_eq : v j.succ = nominalVertex n b t j.succ ∨ v j.succ = nominalVertex n b (t + 1) j.succ := by
          unfold refineStep at hv
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
          fin_cases j
          · rcases hv with (rfl | hif1) | hif2
            · exact Or.inl rfl
            · split_ifs at hif1 <;> simp_all
            · split_ifs at hif2 <;> simp_all
          · rcases hv with (rfl | hif1) | hif2
            · exact Or.inl rfl
            · split_ifs at hif1 <;> simp_all
            · split_ifs at hif2 <;> simp_all
        rcases hv_eq with h | h
        · dsimp only; rw [h, abs_sub_comm]; exact hstep_j
        · dsimp only; rw [h, sub_self, abs_zero]; norm_num
  obtain ⟨hpt, hp0, hpj⟩ := htagged_info a hU p hp
  obtain ⟨hp't, hp'0, hp'j⟩ := htagged_info a' hU' p' hp'
  set d := torusDist (projTorus n p.1) (projTorus n p'.1)
  have hd0 : zmodDist (p.2 : ZMod n) (p'.2 : ZMod n) ≤ d := by
    have h := zmodDist_le_torusDist (projTorus n p.1) (projTorus n p'.1) 0
    simpa [projTorus, hp0, hp'0] using h
  have hfold_diff : ((foldIdx n p.2 : ℤ) - (foldIdx n p'.2 : ℤ)).natAbs ≤ d :=
    (zmodDist_foldIdx hpt hp't).trans hd0
  unfold skelTransDist transDist
  rw [Finset.sup_le_iff]
  intro j _
  have hfold_idem : foldIdx n (foldIdx n p.2) = foldIdx n p.2 := by
    unfold foldIdx; omega
  have hnom_a : nominalVertex n a (foldIdx n p.2) j.succ = nominalVertex n a p.2 j.succ := by
    fin_cases j <;> simp [nominalVertex, hfold_idem]
  have hnom_a'_diff : (nominalVertex n a' (foldIdx n p.2) j.succ -
      nominalVertex n a' p'.2 j.succ).natAbs ≤ d + 1 := by
    have hZ := abs_skelZ_sub_le n a'.2 hU' j (foldIdx n p'.2) (foldIdx n p.2)
    have hfd_real : |(foldIdx n p.2 : ℝ) - (foldIdx n p'.2 : ℝ)| ≤ (d : ℝ) := by
      have habs : |(foldIdx n p.2 : ℤ) - (foldIdx n p'.2 : ℤ)| ≤ (d : ℤ) := by
        rw [abs_le]; omega
      exact_mod_cast habs
    have hZle : |skelZ n a'.2 j (foldIdx n p.2) - skelZ n a'.2 j (foldIdx n p'.2)| ≤ (d : ℝ) := by
      linarith
    have hfl : |⌊skelZ n a'.2 j (foldIdx n p.2)⌋ - ⌊skelZ n a'.2 j (foldIdx n p'.2)⌋| ≤ (d : ℤ) + 1 := by
      rw [abs_le] at hZle ⊢
      constructor
      · have h1 : (⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ : ℝ) - (d : ℝ) - 1 ≤
            skelZ n a'.2 j (foldIdx n p.2) := by
          linarith [Int.floor_le (skelZ n a'.2 j (foldIdx n p'.2))]
        have h2 : ⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ - ((d : ℤ) + 1) ≤
            ⌊skelZ n a'.2 j (foldIdx n p.2)⌋ := Int.le_floor.2 (by push_cast; linarith)
        omega
      · have h1 : skelZ n a'.2 j (foldIdx n p.2) <
            (⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ : ℝ) + (d : ℝ) + 1 := by
          linarith [Int.lt_floor_add_one (skelZ n a'.2 j (foldIdx n p'.2))]
        have h2 : (⌊skelZ n a'.2 j (foldIdx n p.2)⌋ : ℝ) <
            ((⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ + (d : ℤ) + 2 : ℤ) : ℝ) := by
          push_cast; linarith [Int.floor_le (skelZ n a'.2 j (foldIdx n p.2))]
        have h3 : ⌊skelZ n a'.2 j (foldIdx n p.2)⌋ < ⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ + (d : ℤ) + 2 := by
          exact_mod_cast h2
        omega
    have heq : nominalVertex n a' (foldIdx n p.2) j.succ - nominalVertex n a' p'.2 j.succ =
        ⌊skelZ n a'.2 j (foldIdx n p.2)⌋ - ⌊skelZ n a'.2 j (foldIdx n p'.2)⌋ := by
      fin_cases j <;> simp [nominalVertex, hfold_idem]
    rw [heq]
    rw [abs_le] at hfl
    omega
  change zmodDist ((nominalVertex n a (foldIdx n p.2) j.succ : ℤ) : ZMod n)
      ((nominalVertex n a' (foldIdx n p.2) j.succ : ℤ) : ZMod n) ≤ 3 * d + 3
  rw [hnom_a]
  have h1 : zmodDist ((nominalVertex n a p.2 j.succ : ℤ) : ZMod n) ((p.1 j.succ : ℤ) : ZMod n) ≤ 1 := by
    have h := zmodDist_int_le (n := n) (nominalVertex n a p.2 j.succ) (p.1 j.succ)
    have hp1 := hpj j
    rw [abs_sub_comm, abs_le] at hp1
    omega
  have h2 : zmodDist ((p.1 j.succ : ℤ) : ZMod n) ((p'.1 j.succ : ℤ) : ZMod n) ≤ d :=
    zmodDist_le_torusDist (projTorus n p.1) (projTorus n p'.1) j.succ
  have h3 : zmodDist ((p'.1 j.succ : ℤ) : ZMod n) ((nominalVertex n a' p'.2 j.succ : ℤ) : ZMod n) ≤ 1 := by
    have h := zmodDist_int_le (n := n) (p'.1 j.succ) (nominalVertex n a' p'.2 j.succ)
    have hp1 := hp'j j
    rw [abs_le] at hp1
    omega
  have h4 : zmodDist ((nominalVertex n a' p'.2 j.succ : ℤ) : ZMod n)
      ((nominalVertex n a' (foldIdx n p.2) j.succ : ℤ) : ZMod n) ≤ d + 1 := by
    rw [zmodDist_comm]
    exact (zmodDist_int_le _ _).trans hnom_a'_diff
  have ht1 := zmodDist_triangle ((nominalVertex n a p.2 j.succ : ℤ) : ZMod n)
    ((p.1 j.succ : ℤ) : ZMod n) ((nominalVertex n a' (foldIdx n p.2) j.succ : ℤ) : ZMod n)
  have ht2 := zmodDist_triangle ((p.1 j.succ : ℤ) : ZMod n)
    ((p'.1 j.succ : ℤ) : ZMod n) ((nominalVertex n a' (foldIdx n p.2) j.succ : ℤ) : ZMod n)
  have ht3 := zmodDist_triangle ((p'.1 j.succ : ℤ) : ZMod n)
    ((nominalVertex n a' p'.2 j.succ : ℤ) : ZMod n) ((nominalVertex n a' (foldIdx n p.2) j.succ : ℤ) : ZMod n)
  omega

theorem refineStep_length_le (x y : Fin 3 → ℤ) : (refineStep x y).length ≤ 3 := by
  unfold refineStep
  split_ifs <;> simp

theorem list_range_map_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem list_sum_flatMap {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sum_over_tagged_le {n : ℕ} (a : SkelAux n) (g : ℕ → ℝ) (hg : ∀ s, 0 ≤ g s) :
    ((liftedSkeletonTagged n a).map (fun p => g (foldIdx n p.2))).sum ≤
      6 * ∑ s ∈ Finset.range (n / 2 + 1), g s := by
  unfold liftedSkeletonTagged
  simp only [List.map_cons, List.sum_cons, List.map_flatMap, List.map_map, Function.comp_def]
  rw [list_sum_flatMap]
  have hflat : ((List.range n).map fun t =>
      ((refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))).map
        fun _ => g (foldIdx n (t + 1))).sum).sum ≤
      3 * ((List.range n).map fun t => g (foldIdx n (t + 1))).sum := by
    have hle : ∀ t ∈ List.range n,
        ((refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))).map
          fun _ => g (foldIdx n (t + 1))).sum ≤ 3 * g (foldIdx n (t + 1)) := by
      intro t _
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      have hlen : ((refineStep (nominalVertex n a t) (nominalVertex n a (t + 1))).length : ℝ) ≤ 3 := by
        exact_mod_cast refineStep_length_le _ _
      exact mul_le_mul_of_nonneg_right hlen (hg _)
    have hsum := List.sum_le_sum hle
    simpa [List.sum_map_mul_left] using hsum
  have hrange_sum : ((List.range n).map fun t => g (foldIdx n (t + 1))).sum =
      ∑ t ∈ Finset.Icc 1 n, g (foldIdx n t) := by
    rw [list_range_map_sum]
    refine Finset.sum_nbij (fun t => t + 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht; simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro t1 _ t2 _ h; dsimp only at h; omega
    · intro t ht; simp only [Finset.mem_coe, Finset.mem_Icc] at ht
      exact ⟨t - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
    · intro t _; rfl
  have hIcc_0 : g (foldIdx n 0) + ∑ t ∈ Finset.Icc 1 n, g (foldIdx n t) =
      ∑ t ∈ Finset.range (n + 1), g (foldIdx n t) := by
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hfold_sum : ∑ t ∈ Finset.range (n + 1), g (foldIdx n t) ≤
      2 * ∑ s ∈ Finset.range (n / 2 + 1), g s := by
    have h1 : ∑ t ∈ Finset.range (n + 1), g (foldIdx n t) =
        ∑ s ∈ Finset.range (n / 2 + 1),
          ∑ t ∈ (Finset.range (n + 1)).filter (fun t => foldIdx n t = s), g (foldIdx n t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ => foldIdx n t)
        (f := fun t : ℕ => g (foldIdx n t))]
      intro t ht
      simp only [Finset.mem_range] at ht ⊢
      unfold foldIdx; omega
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hcard : ((Finset.range (n + 1)).filter (fun t => foldIdx n t = s)).card ≤ 2 := by
      have hsub : (Finset.range (n + 1)).filter (fun t => foldIdx n t = s) ⊆ {s, n - s} := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        unfold foldIdx at ht; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hcongr : ∑ t ∈ (Finset.range (n + 1)).filter (fun t => foldIdx n t = s), g (foldIdx n t) =
        (((Finset.range (n + 1)).filter (fun t => foldIdx n t = s)).card : ℝ) * g s := by
      have h1 : ∀ t ∈ (Finset.range (n + 1)).filter (fun t => foldIdx n t = s), g (foldIdx n t) = g s :=
        fun t ht => by rw [(Finset.mem_filter.1 ht).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg s)
  have htot : g (foldIdx n 0) + 3 * ∑ t ∈ Finset.Icc 1 n, g (foldIdx n t) ≤
      3 * ∑ t ∈ Finset.range (n + 1), g (foldIdx n t) := by
    rw [← hIcc_0]; linarith [hg (foldIdx n 0)]
  rw [hrange_sum] at hflat
  linarith

theorem list_foldr_min_mem {α β : Type*} [LinearOrder β] (L : List α) (hL : L ≠ []) (f : α → β) (M : β)
    (hM : ∀ x ∈ L, f x ≤ M) :
    ∃ x ∈ L, (L.map f).foldr min M = f x := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      simp [min_eq_left (hM a List.mem_cons_self)]
    | cons b t' =>
      obtain ⟨y, hy, hfy⟩ := ih (List.cons_ne_nil b t') (fun x hx => hM x (List.mem_cons_of_mem a hx))
      have hfold : ((a :: b :: t').map f).foldr min M = min (f a) (((b :: t').map f).foldr min M) := rfl
      rw [hfold, hfy]
      rcases le_total (f a) (f y) with h | h
      · exact ⟨a, List.mem_cons_self, min_eq_left h⟩
      · exact ⟨y, List.mem_cons_of_mem a hy, min_eq_right h⟩

/-- Step 1 deterministic comparison (equation (3.8)): both `J_R^{occ}(Γ, Γ')` and `𝒮_r(Γ, Γ')`
(for `r = R + 2`, `σ₀ = 3 r`) are bounded by `K_R ∑_{t=0}^h X_t`. -/
theorem skel_encounter_le_sum_decay (R : ℕ) (hR : 1 ≤ R) :
    ∃ K_R : ℝ, 0 < K_R ∧ ∀ (n : ℕ) [NeZero n], 4 ≤ n →
      ∀ a a' : SkelAux n,
        (∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
        (∀ j ℓ k, a'.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1) →
        (skelOccEncounter n R a a' : ℝ) ≤
            K_R * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t ∧
        skelExpDist n (R + 2) a a' ≤
            K_R * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n (3 * (R + 2 : ℝ)) a a' t := by
  refine ⟨18 * (2 * (R : ℝ) + 2) * Real.exp 1, by positivity, ?_⟩
  intro n _ hn a a' hU hU'
  set σ₀ : ℝ := 3 * (R + 2 : ℝ)
  have hσ0 : 0 < σ₀ := by dsimp only [σ₀]; positivity
  have hr0 : (0 : ℝ) < (R + 2 : ℝ) := by positivity
  have hproj_eq : ∀ b : SkelAux n,
      projSkeleton n b = (liftedSkeletonTagged n b).map (fun p => projTorus n p.1) := by
    intro b; unfold projSkeleton liftedSkeleton; simp [List.map_map, Function.comp_def]
  have h1 : (skelOccEncounter n R a a' : ℝ) ≤
      18 * (2 * (R : ℝ) + 2) * Real.exp 1 *
        ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t := by
    unfold skelOccEncounter
    rw [hproj_eq a, List.map_map, Nat.cast_list_sum, List.map_map]
    have hpt : ∀ p ∈ liftedSkeletonTagged n a,
        (((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R).length : ℝ) ≤
          3 * (2 * (R : ℝ) + 2) * Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2) := by
      intro p hp
      by_cases hex : ∃ z' ∈ projSkeleton n a', torusDist (projTorus n p.1) z' ≤ R
      · obtain ⟨z', hz', hdz⟩ := hex
        rw [hproj_eq a'] at hz'
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hz'
        have hD := skelTransDist_le_of_tagged a a' hU hU' hp hp'
        have hDR : skelTransDist n a a' (foldIdx n p.2) ≤ 3 * R + 3 := by omega
        have h1_le_decay : 1 ≤ Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2) := by
          unfold skelDecay
          rw [← Real.exp_add]
          calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
            _ ≤ Real.exp (1 + -(skelTransDist n a a' (foldIdx n p.2) : ℝ) / σ₀) := by
              refine Real.exp_le_exp.2 ?_
              have hcast : (skelTransDist n a a' (foldIdx n p.2) : ℝ) ≤ σ₀ := by
                have : (skelTransDist n a a' (foldIdx n p.2) : ℝ) ≤ 3 * (R : ℝ) + 3 := by
                  exact_mod_cast hDR
                dsimp only [σ₀]; linarith
              have hdiv1 : (skelTransDist n a a' (foldIdx n p.2) : ℝ) / σ₀ ≤ 1 :=
                (div_le_one hσ0).2 hcast
              have hneg : -(skelTransDist n a a' (foldIdx n p.2) : ℝ) / σ₀ =
                  -((skelTransDist n a a' (foldIdx n p.2) : ℝ) / σ₀) := neg_div _ _
              rw [hneg]; linarith
        -- Bound number of z' ∈ projSkeleton n a' with torusDist (projTorus n p.1) z' ≤ R
        have hlen_le : ((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R).length ≤
            3 * (2 * R + 2) := by
          rw [hproj_eq a', List.filter_map, List.length_map]
          have hq0 : ∀ q ∈ liftedSkeletonTagged n a', q.2 ≤ n ∧ q.1 0 = (q.2 : ℤ) := by
            intro q hq
            unfold liftedSkeletonTagged at hq
            simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hq
            rcases hq with rfl | ⟨t, ht, v, hv, rfl⟩
            · exact ⟨Nat.zero_le n, by simp [nominalVertex]⟩
            · refine ⟨by omega, ?_⟩
              unfold refineStep at hv
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with (rfl | hif1) | hif2
              · simp [nominalVertex]
              · split_ifs at hif1 <;> simp_all [nominalVertex]
              · split_ifs at hif2 <;> simp_all [nominalVertex]
          have hp0_eq : p.1 0 = (p.2 : ℤ) := by
            unfold liftedSkeletonTagged at hp
            simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map] at hp
            rcases hp with rfl | ⟨t, ht, v, hv, rfl⟩
            · simp [nominalVertex]
            · unfold refineStep at hv
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with (rfl | hif1) | hif2
              · simp [nominalVertex]
              · split_ifs at hif1 <;> simp_all [nominalVertex]
              · split_ifs at hif2 <;> simp_all [nominalVertex]
          -- Count by second coordinate t' ∈ {0, ..., n}
          have hsub_len : ((liftedSkeletonTagged n a').filter
              (fun q => decide (torusDist (projTorus n p.1) (projTorus n q.1) ≤ R))).length ≤
              ((liftedSkeletonTagged n a').filter
                (fun q => decide (zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R))).length := by
            have hle_ind : ∀ q ∈ liftedSkeletonTagged n a',
                (if torusDist (projTorus n p.1) (projTorus n q.1) ≤ R then 1 else 0) ≤
                (if zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R then 1 else 0) := by
              intro q hq
              split_ifs with h1 h2
              · exact le_rfl
              · exfalso; apply h2
                have hz0 := zmodDist_le_torusDist (projTorus n p.1) (projTorus n q.1) 0
                have hq0' := (hq0 q hq).2
                have : zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ torusDist (projTorus n p.1) (projTorus n q.1) := by
                  simpa [projTorus, hp0_eq, hq0'] using hz0
                omega
              · exact Nat.zero_le 1
              · exact le_rfl
            have hfilter_eq : ∀ (P : ((Fin 3 → ℤ) × ℕ) → Bool) (L : List ((Fin 3 → ℤ) × ℕ)),
                (L.filter P).length = (L.map fun q => if P q then 1 else 0).sum := by
              intro P L; induction L with
              | nil => simp
              | cons x xs ih =>
                cases hPx : P x
                · simp [ih, hPx]
                · simp [ih, hPx]; omega
            rw [hfilter_eq, hfilter_eq]
            exact List.sum_le_sum fun q hq => by simpa using hle_ind q hq
          refine hsub_len.trans ?_
          -- Bound count of elements in liftedSkeletonTagged n a' with zmodDist p.2 q.2 ≤ R
          have hfilter_tagged : ((liftedSkeletonTagged n a').filter
              (fun q => decide (zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R))).length ≤
              3 * ((Finset.range (n + 1)).filter (fun t' : ℕ => zmodDist (p.2 : ZMod n) (t' : ZMod n) ≤ R)).card := by
            unfold liftedSkeletonTagged
            simp only [List.filter_cons, List.filter_flatMap, List.length_flatMap]
            have hflat_le : ((List.range n).map fun t =>
                (((refineStep (nominalVertex n a' t) (nominalVertex n a' (t + 1))).map
                  fun v => (v, t + 1)).filter
                  fun q => decide (zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R)).length).sum ≤
                3 * ∑ t ∈ Finset.Icc 1 n, (if zmodDist (p.2 : ZMod n) (t : ZMod n) ≤ R then 1 else 0) := by
              have hterm : ∀ t ∈ List.range n,
                  (((refineStep (nominalVertex n a' t) (nominalVertex n a' (t + 1))).map
                    fun v => (v, t + 1)).filter
                    fun q => decide (zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R)).length ≤
                  3 * (if zmodDist (p.2 : ZMod n) ((t + 1 : ℕ) : ZMod n) ≤ R then 1 else 0) := by
                intro t _
                by_cases hcond : zmodDist (p.2 : ZMod n) ((t + 1 : ℕ) : ZMod n) ≤ R
                · simp only [hcond, ite_true, mul_one]
                  exact (List.length_filter_le _ _).trans (by simp [refineStep_length_le])
                · simp only [hcond, ite_false, mul_zero]
                  have hempty : (((refineStep (nominalVertex n a' t) (nominalVertex n a' (t + 1))).map
                      fun v => (v, t + 1)).filter
                      fun q => decide (zmodDist (p.2 : ZMod n) (q.2 : ZMod n) ≤ R)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro q hq
                    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hq
                    simp only [decide_eq_true_eq]
                    exact hcond
                  simp [hempty]
              have hsum := List.sum_le_sum hterm
              have hrw : ((List.range n).map fun t =>
                  3 * (if zmodDist (p.2 : ZMod n) ((t + 1 : ℕ) : ZMod n) ≤ R then 1 else 0)).sum =
                  3 * ∑ t ∈ Finset.Icc 1 n, (if zmodDist (p.2 : ZMod n) (t : ZMod n) ≤ R then 1 else 0) := by
                rw [List.sum_map_mul_left, list_range_map_sum]
                congr 1
                refine Finset.sum_nbij (fun t => t + 1) ?_ ?_ ?_ ?_
                · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht; simp only [Finset.mem_coe, Finset.mem_Icc]; omega
                · intro t1 _ t2 _ h; dsimp only at h; omega
                · intro t ht; simp only [Finset.mem_coe, Finset.mem_Icc] at ht
                  exact ⟨t - 1, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
                · intro t _; rfl
              exact hsum.trans_eq hrw
            have hcard_split : ((Finset.range (n + 1)).filter (fun t' : ℕ => zmodDist (p.2 : ZMod n) (t' : ZMod n) ≤ R)).card =
                (if zmodDist (p.2 : ZMod n) ((0 : ℕ) : ZMod n) ≤ R then 1 else 0) +
                ∑ t ∈ Finset.Icc 1 n, (if zmodDist (p.2 : ZMod n) (t : ZMod n) ≤ R then 1 else 0) := by
              rw [Finset.card_filter]
              have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
                ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_insert (by simp)]
            rw [hcard_split]
            by_cases h0 : zmodDist (p.2 : ZMod n) ((0 : ℕ) : ZMod n) ≤ R
            · simp only [h0, ite_true, decide_true, ↓reduceIte, List.length_cons, List.length_flatMap]
              omega
            · simp only [h0, ite_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_flatMap, zero_add]
              exact hflat_le
          refine hfilter_tagged.trans (Nat.mul_le_mul_left 3 ?_)
          -- Card of {t' ∈ [0, n] | zmodDist p.2 t' ≤ R} ≤ 2*R + 2
          have hcard_zmod : ((Finset.univ : Finset (ZMod n)).filter
              (fun z => zmodDist (p.2 : ZMod n) z ≤ R)).card ≤ 2 * R + 1 := by
            have hsub : (Finset.univ : Finset (ZMod n)).filter (fun z => zmodDist (p.2 : ZMod n) z ≤ R) ⊆
                (Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun s : ℤ => (p.2 : ZMod n) - (s : ZMod n)) := by
              intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
              obtain ⟨s, hs, hmod⟩ := zmodDist_exists_int (p.2 : ZMod n) z
              refine Finset.mem_image.2 ⟨s, ?_, ?_⟩
              · simp only [Finset.mem_Icc]; omega
              · rw [← hmod]; ring
            calc ((Finset.univ : Finset (ZMod n)).filter _).card
                ≤ ((Finset.Icc (-(R : ℤ)) (R : ℤ)).image _).card := Finset.card_le_card hsub
              _ ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_image_le
              _ = 2 * R + 1 := by rw [Int.card_Icc]; omega
          -- Range (n+1) = insert n (range n), and (· : ZMod n) is injective on range n
          have hsplit_n : (Finset.range (n + 1)).filter (fun t' : ℕ => zmodDist (p.2 : ZMod n) (t' : ZMod n) ≤ R) ⊆
              insert n ((Finset.range n).filter (fun t' : ℕ => zmodDist (p.2 : ZMod n) (t' : ZMod n) ≤ R)) := by
            intro t' ht'
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at ht' ⊢
            by_cases htn : t' = n
            · exact Or.inl htn
            · exact Or.inr ⟨by omega, ht'.2⟩
          have hcard_rn : ((Finset.range n).filter (fun t' : ℕ => zmodDist (p.2 : ZMod n) (t' : ZMod n) ≤ R)).card ≤
              ((Finset.univ : Finset (ZMod n)).filter (fun z => zmodDist (p.2 : ZMod n) z ≤ R)).card := by
            refine Finset.card_le_card_of_injOn (fun t' : ℕ => (t' : ZMod n)) ?_ ?_
            · intro t' ht'
              simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_setOf_eq,
                Finset.mem_univ, true_and] at ht' ⊢
              exact ht'.2
            · intro t1 ht1 t2 ht2 heq
              simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_setOf_eq,
                Finset.mem_range] at ht1 ht2
              have h1 := congrArg ZMod.val heq
              rw [ZMod.val_natCast_of_lt ht1.1, ZMod.val_natCast_of_lt ht2.1] at h1
              exact h1
          exact (Finset.card_le_card hsplit_n).trans ((Finset.card_insert_le _ _).trans (by omega))
        have hlen_real : (((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R).length : ℝ) ≤
            3 * (2 * (R : ℝ) + 2) := by exact_mod_cast hlen_le
        calc (((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R).length : ℝ)
            ≤ 3 * (2 * (R : ℝ) + 2) * 1 := by linarith
          _ ≤ 3 * (2 * (R : ℝ) + 2) * (Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2)) :=
              mul_le_mul_of_nonneg_left h1_le_decay (by positivity)
          _ = 3 * (2 * (R : ℝ) + 2) * Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2) := by ring
      · have hempty : ((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z' hz'
          simp only [decide_eq_true_eq]
          intro hle; exact hex ⟨z', hz', hle⟩
        simp only [hempty, List.length_nil, Nat.cast_zero]
        unfold skelDecay; positivity
    have hsum1 : ((liftedSkeletonTagged n a).map (fun p =>
        (((projSkeleton n a').filter fun z' => torusDist (projTorus n p.1) z' ≤ R).length : ℝ))).sum ≤
        ((liftedSkeletonTagged n a).map (fun p =>
          3 * (2 * (R : ℝ) + 2) * Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2))).sum :=
      List.sum_le_sum hpt
    have hsum2 := sum_over_tagged_le a (fun s => 3 * (2 * (R : ℝ) + 2) * Real.exp 1 * skelDecay n σ₀ a a' s)
      (fun s => by unfold skelDecay; positivity)
    calc ((liftedSkeletonTagged n a).map _).sum
        ≤ 6 * ∑ s ∈ Finset.range (n / 2 + 1),
            (3 * (2 * (R : ℝ) + 2) * Real.exp 1 * skelDecay n σ₀ a a' s) := hsum1.trans hsum2
      _ = 18 * (2 * (R : ℝ) + 2) * Real.exp 1 *
            ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t := by
          rw [← Finset.mul_sum]; ring
  have h2 : skelExpDist n (R + 2) a a' ≤
      18 * (2 * (R : ℝ) + 2) * Real.exp 1 *
        ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t := by
    unfold skelExpDist
    rw [hproj_eq a, List.map_map]
    have hne' : projSkeleton n a' ≠ [] := by
      rw [hproj_eq a']; unfold liftedSkeletonTagged; simp
    have hpt : ∀ p ∈ liftedSkeletonTagged n a,
        Real.exp (-((((projSkeleton n a').map (torusDist (projTorus n p.1))).foldr min n : ℕ) : ℝ) / ((R + 2 : ℕ) : ℝ)) ≤
          Real.exp 1 * skelDecay n σ₀ a a' (foldIdx n p.2) := by
      intro p hp
      obtain ⟨z', hz', hmin⟩ := list_foldr_min_mem (projSkeleton n a') hne'
        (torusDist (projTorus n p.1)) n (fun x _ => (torusDist_lt_n _ _).le)
      rw [hmin]
      rw [hproj_eq a'] at hz'
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hz'
      have hD := skelTransDist_le_of_tagged a a' hU hU' hp hp'
      unfold skelDecay
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hDreal : (skelTransDist n a a' (foldIdx n p.2) : ℝ) ≤
          3 * (torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) + 3 := by exact_mod_cast hD
      have hR2 : ((R + 2 : ℕ) : ℝ) = (R : ℝ) + 2 := by push_cast; ring
      rw [hR2]
      dsimp only [σ₀]
      have hdiv : -(skelTransDist n a a' (foldIdx n p.2) : ℝ) / (3 * ((R : ℝ) + 2)) ≥
          -(torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) / ((R : ℝ) + 2) - 1 := by
        rw [ge_iff_le]
        have h1 : -(3 * (torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) + 3) / (3 * ((R : ℝ) + 2)) ≤
            -(skelTransDist n a a' (foldIdx n p.2) : ℝ) / (3 * ((R : ℝ) + 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
        have h2 : -(torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) / ((R : ℝ) + 2) - 1 ≤
            -(3 * (torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) + 3) / (3 * ((R : ℝ) + 2)) := by
          rw [sub_le_iff_le_add]
          have heq : -(3 * (torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) + 3) / (3 * ((R : ℝ) + 2)) =
              -(torusDist (projTorus n p.1) (projTorus n p'.1) : ℝ) / ((R : ℝ) + 2) - 1 / ((R : ℝ) + 2) := by
            field_simp; ring
          rw [heq]
          have : 1 / ((R : ℝ) + 2) ≤ 1 := by rw [div_le_one hr0]; linarith
          linarith
        linarith
      linarith
    have hsum1 := List.sum_le_sum hpt
    have hsum2 := sum_over_tagged_le a (fun s => Real.exp 1 * skelDecay n σ₀ a a' s)
      (fun s => by unfold skelDecay; positivity)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t :=
      Finset.sum_nonneg fun t _ => by unfold skelDecay; positivity
    have hcoef : 6 * Real.exp 1 ≤ 18 * (2 * (R : ℝ) + 2) * Real.exp 1 := by
      have : (6 : ℝ) ≤ 18 * (2 * (R : ℝ) + 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos 1).le
    calc ((liftedSkeletonTagged n a).map _).sum
        ≤ 6 * ∑ s ∈ Finset.range (n / 2 + 1), (Real.exp 1 * skelDecay n σ₀ a a' s) := hsum1.trans hsum2
      _ = 6 * Real.exp 1 * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 18 * (2 * (R : ℝ) + 2) * Real.exp 1 *
            ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ a a' t :=
          mul_le_mul_of_nonneg_right hcoef hsum_nn
  exact ⟨h1, h2⟩

theorem sum_zmod_exp_decay {n : ℕ} [NeZero n] (σ : ℝ) (hσ : 0 < σ) (y : ZMod n) :
    ∑ x : ZMod n, Real.exp (-(zmodDist x y : ℝ) / σ) ≤ 2 / (1 - Real.exp (-1 / σ)) := by
  have hshift : ∑ x : ZMod n, Real.exp (-(zmodDist x y : ℝ) / σ) =
      ∑ x : ZMod n, Real.exp (-(zmodDist x 0 : ℝ) / σ) := by
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
    simp [zmodDist]
  rw [hshift]
  have hr0 : 0 < Real.exp (-1 / σ) := Real.exp_pos _
  have hr1 : Real.exp (-1 / σ) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hσ
  have hfiber : ∑ x : ZMod n, Real.exp (-(zmodDist x 0 : ℝ) / σ) =
      ∑ k ∈ Finset.range n,
        ∑ x ∈ (Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k),
          Real.exp (-(zmodDist x 0 : ℝ) / σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod n => zmodDist x 0)
      (f := fun x : ZMod n => Real.exp (-(zmodDist x 0 : ℝ) / σ))]
    intro x _
    simp only [Finset.mem_range]
    unfold zmodDist
    exact (min_le_left _ _).trans_lt (ZMod.val_lt _)
  rw [hfiber]
  have hterm : ∀ k ∈ Finset.range n,
      ∑ x ∈ (Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k),
        Real.exp (-(zmodDist x 0 : ℝ) / σ) ≤ 2 * (Real.exp (-1 / σ)) ^ k := by
    intro k _
    have hcard : ((Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k)).card ≤ 2 := by
      have hsub : (Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k) ⊆
          {(k : ZMod n), -(k : ZMod n)} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        unfold zmodDist at hx
        simp only [sub_zero, zero_sub] at hx
        rcases min_cases (ZMod.val x) (ZMod.val (-x)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · left; rw [← hx, hmin, ZMod.natCast_zmod_val]
        · right; rw [← hx, hmin, ZMod.natCast_zmod_val, neg_neg]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hcongr : ∑ x ∈ (Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k),
        Real.exp (-(zmodDist x 0 : ℝ) / σ) =
        (((Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k)).card : ℝ) *
          (Real.exp (-1 / σ)) ^ k := by
      have h1 : ∀ x ∈ (Finset.univ : Finset (ZMod n)).filter (fun x => zmodDist x 0 = k),
          Real.exp (-(zmodDist x 0 : ℝ) / σ) = (Real.exp (-1 / σ)) ^ k := by
        intro x hx
        rw [(Finset.mem_filter.1 hx).2, ← Real.exp_nat_mul]
        congr 1; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr0.le k)
  calc ∑ k ∈ Finset.range n, _
      ≤ ∑ k ∈ Finset.range n, 2 * (Real.exp (-1 / σ)) ^ k := Finset.sum_le_sum hterm
    _ = 2 * ∑ k ∈ Finset.range n, (Real.exp (-1 / σ)) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 / (1 - Real.exp (-1 / σ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [geom_sum_eq hr1.ne]
        have h1r : 0 < 1 - Real.exp (-1 / σ) := by linarith
        have hr1ne : Real.exp (-1 / σ) - 1 ≠ 0 := by linarith
        have heq : (Real.exp (-1 / σ) ^ n - 1) / (Real.exp (-1 / σ) - 1) =
            (1 - Real.exp (-1 / σ) ^ n) / (1 - Real.exp (-1 / σ)) := by
          rw [div_eq_div_iff hr1ne h1r.ne']; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ h1r.le
        linarith [pow_nonneg hr0.le n]
    _ = 2 / (1 - Real.exp (-1 / σ)) := by ring

theorem skelDecay_le_prod {n : ℕ} [NeZero n] (σ₀ : ℝ) (hσ : 0 < σ₀) (a a' : SkelAux n) (t : ℕ) :
    skelDecay n σ₀ a a' t ≤
      Real.exp (-(zmodDist ((nominalVertex n a t 1 : ℤ) : ZMod n)
          ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) *
      Real.exp (-(zmodDist ((nominalVertex n a t 2 : ℤ) : ZMod n)
          ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) := by
  unfold skelDecay
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hd0 : zmodDist ((nominalVertex n a t 1 : ℤ) : ZMod n)
      ((nominalVertex n a' t 1 : ℤ) : ZMod n) ≤ skelTransDist n a a' t :=
    Finset.le_sup (f := fun j : Fin 2 =>
      zmodDist ((nominalVertex n a t j.succ : ℤ) : ZMod n)
        ((nominalVertex n a' t j.succ : ℤ) : ZMod n)) (Finset.mem_univ (0 : Fin 2))
  have hd1 : zmodDist ((nominalVertex n a t 2 : ℤ) : ZMod n)
      ((nominalVertex n a' t 2 : ℤ) : ZMod n) ≤ skelTransDist n a a' t :=
    Finset.le_sup (f := fun j : Fin 2 =>
      zmodDist ((nominalVertex n a t j.succ : ℤ) : ZMod n)
        ((nominalVertex n a' t j.succ : ℤ) : ZMod n)) (Finset.mem_univ (1 : Fin 2))
  have hd0' : (zmodDist ((nominalVertex n a t 1 : ℤ) : ZMod n)
      ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) ≤ (skelTransDist n a a' t : ℝ) := by
    exact_mod_cast hd0
  have hd1' : (zmodDist ((nominalVertex n a t 2 : ℤ) : ZMod n)
      ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) ≤ (skelTransDist n a a' t : ℝ) := by
    exact_mod_cast hd1
  have h2σ : 0 < 2 * σ₀ := by positivity
  rw [← add_div, show -(skelTransDist n a a' t : ℝ) / σ₀ =
    -(2 * (skelTransDist n a a' t : ℝ)) / (2 * σ₀) by field_simp]
  apply div_le_div_of_nonneg_right _ h2σ.le
  linarith

theorem integral_uniformIcc_floor_decay {n : ℕ} [NeZero n] (σ : ℝ) (hσ : 0 < σ)
    (x A : ℝ) (hA0 : 0 < A) (hAn : 2 * A + 1 < (n : ℝ)) (y : ZMod n) :
    ∫ u, Real.exp (-(zmodDist ((⌊x + A * u⌋ : ℤ) : ZMod n) y : ℝ) / σ) ∂uniformIcc ≤
      (2 / (1 - Real.exp (-1 / σ))) / (2 * A) := by
  haveI : IsProbabilityMeasure uniformIcc := isProbabilityMeasure_uniformIcc
  set S : Finset ℤ := Finset.Icc ⌊x - A⌋ ⌊x + A⌋
  set E : ℤ → Set ℝ := fun m => Set.Icc (-1 : ℝ) 1 ∩ {u : ℝ | ⌊x + A * u⌋ = m}
  have hEm : ∀ m : ℤ, MeasurableSet (E m) := fun m => by
    refine measurableSet_Icc.inter ?_
    have hfl : Measurable (fun u : ℝ => ⌊x + A * u⌋) :=
      Measurable.floor (measurable_const.add (measurable_const.mul measurable_id))
    exact hfl (MeasurableSet.singleton m)
  have hmeas_E : ∀ m : ℤ, uniformIcc.real (E m) ≤ 1 / (2 * A) := by
    intro m
    have hsub : E m ⊆ Set.Icc (((m : ℝ) - x) / A) (((m : ℝ) + 1 - x) / A) := by
      intro u hu
      have hm1 : (m : ℝ) ≤ x + A * u := by
        rw [← hu.2]; exact Int.floor_le _
      have hm2 : x + A * u < (m : ℝ) + 1 := by
        rw [← hu.2]; exact Int.lt_floor_add_one _
      exact ⟨(div_le_iff₀ hA0).2 (by linarith), (le_div_iff₀ hA0).2 (by linarith)⟩
    have hmono : uniformIcc (E m) ≤ uniformIcc (Set.Icc (((m : ℝ) - x) / A) (((m : ℝ) + 1 - x) / A)) :=
      measure_mono hsub
    have hle_vol : uniformIcc (Set.Icc (((m : ℝ) - x) / A) (((m : ℝ) + 1 - x) / A)) ≤
        ENNReal.ofReal (1 / (2 * A)) := by
      unfold uniformIcc
      simp only [Measure.smul_apply, smul_eq_mul]
      calc ENNReal.ofReal (1 / 2) * volume.restrict (Set.Icc (-1 : ℝ) 1)
              (Set.Icc (((m : ℝ) - x) / A) (((m : ℝ) + 1 - x) / A))
          ≤ ENNReal.ofReal (1 / 2) * volume (Set.Icc (((m : ℝ) - x) / A) (((m : ℝ) + 1 - x) / A)) :=
            mul_le_mul_right (Measure.restrict_le_self _) _
        _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((((m : ℝ) + 1 - x) / A) - (((m : ℝ) - x) / A)) := by
            rw [Real.volume_Icc]
        _ = ENNReal.ofReal (1 / (2 * A)) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1; field_simp; ring
    have hfin : uniformIcc (E m) ≤ ENNReal.ofReal (1 / (2 * A)) := hmono.trans hle_vol
    unfold Measure.real
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hfin |>.trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hae : ∀ᵐ u ∂uniformIcc,
      Real.exp (-(zmodDist ((⌊x + A * u⌋ : ℤ) : ZMod n) y : ℝ) / σ) =
      ∑ m ∈ S, (E m).indicator (fun _ => Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ)) u := by
    have hsupp : ∀ᵐ u ∂uniformIcc, u ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [ae_iff]
      unfold uniformIcc
      simp only [Measure.smul_apply, smul_eq_mul]
      change ENNReal.ofReal (1 / 2) * volume.restrict (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty, mul_zero]
    filter_upwards [hsupp] with u hu
    have hmem : ⌊x + A * u⌋ ∈ S := by
      simp only [S, Finset.mem_Icc]
      exact ⟨Int.floor_mono (by nlinarith [hu.1]), Int.floor_mono (by nlinarith [hu.2])⟩
    rw [Finset.sum_eq_single ⌊x + A * u⌋]
    · simp [Set.indicator_of_mem, E, hu]
    · intro m _ hne
      rw [Set.indicator_of_notMem]
      intro h; exact hne h.2.symm
    · intro hnot; exact absurd hmem hnot
  have hint_ind : ∀ m ∈ S,
      Integrable ((E m).indicator (fun _ => Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ))) uniformIcc :=
    fun m _ => (integrable_const _).indicator (hEm m)
  rw [integral_congr_ae hae, integral_finsetSum _ hint_ind]
  have hsum_le : ∑ m ∈ S, ∫ u, (E m).indicator
        (fun _ => Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ)) u ∂uniformIcc ≤
      (1 / (2 * A)) * ∑ m ∈ S, Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [integral_indicator_const _ (hEm m), smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hmeas_E m) (Real.exp_pos _).le
  have hinj : Set.InjOn (fun m : ℤ => (m : ZMod n)) (S : Set ℤ) := by
    intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_coe, S, Finset.mem_Icc] at hm1 hm2
    have h1 : (m1 : ℝ) ≤ x + A := (Int.cast_le.2 hm1.2).trans (Int.floor_le _)
    have h2 : x - A - 1 < (m2 : ℝ) := by linarith [Int.lt_floor_add_one (x - A), Int.cast_le (R := ℝ).2 hm2.1]
    have h3 : (m2 : ℝ) ≤ x + A := (Int.cast_le.2 hm2.2).trans (Int.floor_le _)
    have h4 : x - A - 1 < (m1 : ℝ) := by linarith [Int.lt_floor_add_one (x - A), Int.cast_le (R := ℝ).2 hm1.1]
    have hlt_n : -(n : ℤ) < m1 - m2 ∧ m1 - m2 < (n : ℤ) := by
      have hreal1 : (-(n : ℤ) : ℝ) < ((m1 - m2 : ℤ) : ℝ) := by push_cast; linarith
      have hreal2 : ((m1 - m2 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact ⟨by exact_mod_cast hreal1, by exact_mod_cast hreal2⟩
    have hdvd : (n : ℤ) ∣ (m1 - m2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; exact sub_eq_zero.2 heq)
    obtain ⟨k, hk⟩ := hdvd
    have hn0 : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
    have hk_lo : -1 < k := by nlinarith
    have hk_hi : k < 1 := by nlinarith
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hsum_zmod : ∑ m ∈ S, Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ) ≤
      ∑ z : ZMod n, Real.exp (-(zmodDist z y : ℝ) / σ) := by
    rw [← Finset.sum_image (f := fun z : ZMod n => Real.exp (-(zmodDist z y : ℝ) / σ)) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le
  calc ∑ m ∈ S, _
      ≤ (1 / (2 * A)) * ∑ m ∈ S, Real.exp (-(zmodDist (m : ZMod n) y : ℝ) / σ) := hsum_le
    _ ≤ (1 / (2 * A)) * ∑ z : ZMod n, Real.exp (-(zmodDist z y : ℝ) / σ) :=
        mul_le_mul_of_nonneg_left hsum_zmod (by positivity)
    _ ≤ (1 / (2 * A)) * (2 / (1 - Real.exp (-1 / σ))) :=
        mul_le_mul_of_nonneg_left (sum_zmod_exp_decay σ hσ y) (by positivity)
    _ = (2 / (1 - Real.exp (-1 / σ))) / (2 * A) := by ring

/-- Measure-preserving single-coordinate resampling in a finite product measure. -/
theorem measurePreserving_pi_update_gen {ι : Type*} [Fintype ι] [DecidableEq ι] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (ρ : Measure β) [IsProbabilityMeasure ρ]
    (i₀ : ι) (g : α × β → α) (hg : MeasurePreserving g ((μ i₀).prod ρ) (μ i₀)) :
    MeasurePreserving (fun p : (ι → α) × β => Function.update p.1 i₀ (g (p.1 i₀, p.2)))
      ((Measure.pi μ).prod ρ) (Measure.pi μ) := by
  let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (fun i => i = i₀)
  let eUniq : ({i // i = i₀} → α) ≃ᵐ α :=
    { toFun := fun f => f ⟨i₀, rfl⟩
      invFun := fun x _ => x
      left_inv := fun f => by funext ⟨i, hi⟩; subst hi; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply (⟨i₀, rfl⟩ : {i // i = i₀})
      measurable_invFun := measurable_pi_iff.2 fun _ => measurable_id }
  let e : (ι → α) ≃ᵐ α × ({i // i ≠ i₀} → α) :=
    eSub.trans (eUniq.prodCongr (MeasurableEquiv.refl _))
  have he : MeasurePreserving e (Measure.pi μ)
      ((μ i₀).prod (Measure.pi fun i : {i // i ≠ i₀} => μ i.1)) := by
    have h1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ (fun i => i = i₀)
    have h2 : MeasurePreserving eUniq
        (@Measure.pi {i // i = i₀} _ (Subtype.fintype _) _ fun i : {i // i = i₀} => μ i.1) (μ i₀) := by
      have huniq := MeasureTheory.measurePreserving_piUnique (fun i : {i // i = i₀} => μ i.1)
      have hfin : (Subtype.fintype fun i : ι => i = i₀) = (inferInstance : Fintype {i // i = i₀}) :=
        Subsingleton.elim _ _
      rw [hfin]
      exact huniq
    exact (h2.prod (MeasurePreserving.id _)).comp h1
  let swapAssoc : (α × ({i // i ≠ i₀} → α)) × β ≃ᵐ (α × β) × ({i // i ≠ i₀} → α) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hswap : MeasurePreserving swapAssoc
      (((μ i₀).prod (Measure.pi fun i : {i // i ≠ i₀} => μ i.1)).prod ρ)
      (((μ i₀).prod ρ).prod (Measure.pi fun i : {i // i ≠ i₀} => μ i.1)) := by
    have h1 := MeasureTheory.measurePreserving_prodAssoc (μ i₀)
      (Measure.pi fun i : {i // i ≠ i₀} => μ i.1) ρ
    have h2 := (MeasurePreserving.id (μ i₀)).prod
      (MeasureTheory.Measure.measurePreserving_swap (μ := Measure.pi fun i : {i // i ≠ i₀} => μ i.1) (ν := ρ))
    have h3 := (MeasureTheory.measurePreserving_prodAssoc (μ i₀) ρ
      (Measure.pi fun i : {i // i ≠ i₀} => μ i.1)).symm
    exact h3.comp (h2.comp h1)
  have hcomp : MeasurePreserving
      (e.symm ∘ Prod.map g id ∘ swapAssoc ∘ Prod.map e id)
      ((Measure.pi μ).prod ρ) (Measure.pi μ) :=
    he.symm.comp ((hg.prod (MeasurePreserving.id _)).comp (hswap.comp (he.prod (MeasurePreserving.id ρ))))
  have hfun_eq : (e.symm ∘ Prod.map g id ∘ swapAssoc ∘ Prod.map e id) =
      (fun p : (ι → α) × β => Function.update p.1 i₀ (g (p.1 i₀, p.2))) := by
    funext ⟨f, u⟩
    funext i
    dsimp only [Function.comp_apply, Prod.map_apply, id_eq, e, eSub, eUniq, swapAssoc,
      MeasurableEquiv.trans_apply, MeasurableEquiv.symm_apply_eq, MeasurableEquiv.prodCongr,
      MeasurableEquiv.refl, MeasurableEquiv.prodAssoc, MeasurableEquiv.prodComm,
      MeasurableEquiv.piEquivPiSubtypeProd, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodComm_apply,
      Equiv.piEquivPiSubtypeProd_apply, Equiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hi : i = i₀
    · subst hi; simp [Equiv.piEquivPiSubtypeProd_symm_apply]
    · simp [hi, Function.update_of_ne hi, Equiv.piEquivPiSubtypeProd_symm_apply]
  rwa [hfun_eq] at hcomp

/-- Resample a single scalar velocity coordinate `(j₀, ℓ₀, k₀)` of `U` with value `u : ℝ`. -/
def resampleCoord (n : ℕ) (j₀ : Fin 2) (ℓ₀ : Fin (Nat.log 2 (n / 2) + 1)) (k₀ : Fin (n / 2 + 1))
    (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) (u : ℝ) :
    Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ :=
  Function.update U j₀ (Function.update (U j₀) ℓ₀ (Function.update (U j₀ ℓ₀) k₀ u))

theorem integral_resampleCoord (n : ℕ) [NeZero n] (j₀ : Fin 2)
    (ℓ₀ : Fin (Nat.log 2 (n / 2) + 1)) (k₀ : Fin (n / 2 + 1))
    (f : SkelAux n × SkelAux n → ℝ) (hf : Integrable f ((skelMeasure n).prod (skelMeasure n))) :
    ∫ p, f p ∂((skelMeasure n).prod (skelMeasure n)) =
    ∫ p, (∫ u, f ((p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u), p.2) ∂uniformIcc)
      ∂((skelMeasure n).prod (skelMeasure n)) := by
  haveI : IsProbabilityMeasure uniformIcc := isProbabilityMeasure_uniformIcc
  haveI : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
  let μK : Measure (Fin (n / 2 + 1) → ℝ) := Measure.pi fun _ => uniformIcc
  let μLK : Measure (Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) := Measure.pi fun _ => μK
  let μU : Measure (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) :=
    Measure.pi fun _ => μLK
  haveI : IsProbabilityMeasure μK := by dsimp [μK]; infer_instance
  haveI : IsProbabilityMeasure μLK := by dsimp [μLK]; infer_instance
  haveI : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
  have hmp1 : MeasurePreserving (fun p : (Fin (n / 2 + 1) → ℝ) × ℝ => Function.update p.1 k₀ p.2)
      (μK.prod uniformIcc) μK :=
    measurePreserving_pi_update_gen (fun _ => uniformIcc) uniformIcc k₀ Prod.snd
      (MeasureTheory.measurePreserving_snd)
  have hmp2 : MeasurePreserving (fun p : (Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) × ℝ =>
      Function.update p.1 ℓ₀ (Function.update (p.1 ℓ₀) k₀ p.2))
      (μLK.prod uniformIcc) μLK :=
    measurePreserving_pi_update_gen (fun _ => μK) uniformIcc ℓ₀ _ hmp1
  have hmp3 : MeasurePreserving (fun p : (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) × ℝ =>
      resampleCoord n j₀ ℓ₀ k₀ p.1 p.2)
      (μU.prod uniformIcc) μU :=
    measurePreserving_pi_update_gen (fun _ => μLK) uniformIcc j₀ _ hmp2
  let Φ : (SkelAux n × SkelAux n) × ℝ → SkelAux n × SkelAux n :=
    fun q => ((q.1.1.1, resampleCoord n j₀ ℓ₀ k₀ q.1.1.2 q.2), q.1.2)
  have hΦ : MeasurePreserving Φ (((skelMeasure n).prod (skelMeasure n)).prod uniformIcc)
      ((skelMeasure n).prod (skelMeasure n)) := by
    -- Express Φ via assoc/swap on the product measure (μV × μU) × (skelMeasure n) × uniformIcc
    let μV : Measure (Fin 2 → ZMod n) :=
      (ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹) • Measure.count
    haveI : IsProbabilityMeasure μV := by
      constructor
      simp only [μV, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      have hn : (0 : ℝ) < (n : ℝ) ^ 2 := by have : 0 < n := NeZero.pos n; positivity
      rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one]
    have hΦ_meas : Measurable Φ := by
      refine Measurable.prodMk (Measurable.prodMk (measurable_fst.comp (measurable_fst.comp measurable_fst)) ?_)
        (measurable_snd.comp measurable_fst)
      exact hmp3.measurable.comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    refine ⟨hΦ_meas, ?_⟩
    -- Prove map_eq via prod_eq on measurable rectangles
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    -- Even simpler: factor via MeasurableEquiv!
    let e1 : ((SkelAux n × SkelAux n) × ℝ) ≃ᵐ
        ((Fin 2 → ZMod n) × ((Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) × ℝ)) × SkelAux n :=
      { toFun := fun q => ((q.1.1.1, (q.1.1.2, q.2)), q.1.2)
        invFun := fun r => (((r.1.1, r.1.2.1), r.2), r.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun :=
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
            (measurable_snd.comp measurable_fst)
        measurable_invFun :=
          (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
            measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst)) }
    have he1 : MeasurePreserving e1
        (((skelMeasure n).prod (skelMeasure n)).prod uniformIcc)
        ((μV.prod (μU.prod uniformIcc)).prod (skelMeasure n)) := by
      have hm1 := MeasureTheory.measurePreserving_prodAssoc (skelMeasure n) (skelMeasure n) uniformIcc
      have hm2 := (MeasurePreserving.id (skelMeasure n)).prod
        (MeasureTheory.Measure.measurePreserving_swap (μ := skelMeasure n) (ν := uniformIcc))
      have hm3 := (MeasureTheory.measurePreserving_prodAssoc (skelMeasure n) uniformIcc (skelMeasure n)).symm
      have hm4 := (MeasureTheory.measurePreserving_prodAssoc μV μU uniformIcc).prod
        (MeasurePreserving.id (skelMeasure n))
      have hcomp := hm4.comp (hm3.comp (hm2.comp hm1))
      have hfun : (Prod.map (MeasurableEquiv.prodAssoc) id ∘
          MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc) =
          (e1 : ((SkelAux n × SkelAux n) × ℝ) → _) := by
        funext ⟨⟨⟨v, U⟩, b⟩, u⟩; rfl
      rwa [hfun] at hcomp
    have hmap_comp : Measure.map Φ (((skelMeasure n).prod (skelMeasure n)).prod uniformIcc) =
        (skelMeasure n).prod (skelMeasure n) := by
      have hfact : Φ = (Prod.map (Prod.map id (fun p : (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) × ℝ =>
          resampleCoord n j₀ ℓ₀ k₀ p.1 p.2)) id) ∘ e1 := rfl
      have hm_prod : Measurable (Prod.map (Prod.map (id : (Fin 2 → ZMod n) → _)
          (fun p : (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) × ℝ =>
            resampleCoord n j₀ ℓ₀ k₀ p.1 p.2)) (id : SkelAux n → _)) :=
        (measurable_id.prodMap hmp3.measurable).prodMap measurable_id
      rw [hfact, ← Measure.map_map hm_prod e1.measurable, he1.map_eq]
      exact (((MeasurePreserving.id μV).prod hmp3).prod (MeasurePreserving.id (skelMeasure n))).map_eq
    rw [hmap_comp, Measure.prod_prod]
  have hcomp_eq : ∫ q, f (Φ q) ∂(((skelMeasure n).prod (skelMeasure n)).prod uniformIcc) =
      ∫ p, f p ∂((skelMeasure n).prod (skelMeasure n)) := by
    have hf_map : AEStronglyMeasurable f (Measure.map Φ (((skelMeasure n).prod (skelMeasure n)).prod uniformIcc)) := by
      rw [hΦ.map_eq]; exact hf.aestronglyMeasurable
    rw [← integral_map hΦ.measurable.aemeasurable hf_map, hΦ.map_eq]
  have hint_comp : Integrable (fun q => f (Φ q)) (((skelMeasure n).prod (skelMeasure n)).prod uniformIcc) :=
    hΦ.integrable_comp_of_integrable hf
  rw [← hcomp_eq, integral_prod (fun q => f (Φ q)) hint_comp]

theorem measurable_skelDecay (n : ℕ) [NeZero n] (σ₀ : ℝ) (t : ℕ) :
    Measurable (fun p : SkelAux n × SkelAux n => skelDecay n σ₀ p.1 p.2 t) := by
  have hnom : ∀ (b_proj : SkelAux n × SkelAux n → SkelAux n), Measurable b_proj →
      ∀ j : Fin 2, Measurable (fun p : SkelAux n × SkelAux n =>
        ((nominalVertex n (b_proj p) t j.succ : ℤ) : ZMod n)) := by
    intro b_proj hb j
    have hZ : Measurable (fun p : SkelAux n × SkelAux n => skelZ n (b_proj p).2 j (foldIdx n t)) := by
      unfold skelZ skelVel
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      refine Finset.measurable_sum _ fun ℓ _ => measurable_const.mul ?_
      split_ifs with h
      · exact ((measurable_pi_apply ⟨(i - 1) / 2 ^ ℓ.val, h⟩).comp
          ((measurable_pi_apply ℓ).comp ((measurable_pi_apply j).comp (measurable_snd.comp hb))))
      · exact measurable_const
    have hfl : Measurable (fun p : SkelAux n × SkelAux n => ⌊skelZ n (b_proj p).2 j (foldIdx n t)⌋) :=
      Measurable.floor hZ
    have hV : Measurable (fun p : SkelAux n × SkelAux n => (((b_proj p).1 j).val : ℤ)) :=
      (Measurable.of_discrete (f := fun z : ZMod n => (z.val : ℤ))).comp
        ((measurable_pi_apply j).comp (measurable_fst.comp hb))
    have hsum : Measurable (fun p : SkelAux n × SkelAux n =>
        (((b_proj p).1 j).val : ℤ) + ⌊skelZ n (b_proj p).2 j (foldIdx n t)⌋) := hV.add hfl
    have heq : (fun p : SkelAux n × SkelAux n => ((nominalVertex n (b_proj p) t j.succ : ℤ) : ZMod n)) =
        (fun z : ℤ => (z : ZMod n)) ∘
        (fun p => (((b_proj p).1 j).val : ℤ) + ⌊skelZ n (b_proj p).2 j (foldIdx n t)⌋) := by
      funext p; fin_cases j <;> rfl
    rw [heq]
    exact Measurable.of_discrete.comp hsum
  unfold skelDecay skelTransDist
  have hpair : Measurable (fun p : SkelAux n × SkelAux n =>
      ((fun j : Fin 2 => ((nominalVertex n p.1 t j.succ : ℤ) : ZMod n)),
       (fun j : Fin 2 => ((nominalVertex n p.2 t j.succ : ℤ) : ZMod n)))) :=
    (measurable_pi_iff.2 fun j => hnom Prod.fst measurable_fst j).prodMk
      (measurable_pi_iff.2 fun j => hnom Prod.snd measurable_snd j)
  have hdist : Measurable (fun p : SkelAux n × SkelAux n =>
      transDist (fun j : Fin 2 => ((nominalVertex n p.1 t j.succ : ℤ) : ZMod n))
        (fun j : Fin 2 => ((nominalVertex n p.2 t j.succ : ℤ) : ZMod n))) :=
    (Measurable.of_discrete (f := fun q : (Fin 2 → ZMod n) × (Fin 2 → ZMod n) => transDist q.1 q.2)).comp hpair
  exact ((measurable_from_top.comp hdist).neg.div_const σ₀).exp

/-- Step 1 main theorem (equation (3.7)): for every fixed scale `σ₀ ≥ 1`, there exist
`θ₀ > 0` and `C_skel < ∞` depending only on `σ₀` such that for all `n ≥ 4` and `0 < θ ≤ θ₀`,
`E[exp(θ ∑_{t=0}^h X_t) - 1] ≤ C_skel / n`. -/
theorem skel_exp_excess (σ₀ : ℝ) (hσ : 1 ≤ σ₀) :
    ∃ θ₀ > 0, ∃ C_skel : ℝ, 0 ≤ C_skel ∧
      ∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∫ p : SkelAux n × SkelAux n,
          (Real.exp (θ * ∑ t ∈ Finset.range (n / 2 + 1), skelDecay n σ₀ p.1 p.2 t) - 1)
          ∂((skelMeasure n).prod (skelMeasure n)) ≤ C_skel / (n : ℝ) := by
  have hσpos : 0 < σ₀ := by linarith
  have h2σpos : 0 < 2 * σ₀ := by positivity
  set C1d : ℝ := 2 / (1 - Real.exp (-1 / (2 * σ₀)))
  have h1e : 0 < 1 - Real.exp (-1 / (2 * σ₀)) := by
    have : Real.exp (-1 / (2 * σ₀)) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) h2σpos
    linarith
  have hC1d : 0 < C1d := div_pos (by norm_num) h1e
  set C0 : ℝ := C1d ^ 2
  have hC0 : 0 ≤ C0 := sq_nonneg C1d
  set C3 : ℝ := 2 * C1d ^ 2 / dyadicC0 ^ 2
  have hC3 : 0 ≤ C3 := by have := dyadicC0_pos; positivity
  have hps : Summable (fun d : ℕ => ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  set S_p : ℝ := ∑' d : ℕ, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hSp0 : 0 ≤ S_p := tsum_nonneg fun d => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  set B : ℝ := 1 + C3 * S_p
  have hBpos : 1 ≤ B := by nlinarith
  have hB_gt0 : 0 < B := by linarith
  have hB0 : 0 ≤ B := by linarith
  -- Choose θ₀ > 0 such that (exp θ₀ - 1) * B ≤ 1/2
  set θ₀ : ℝ := Real.log (1 + 1 / (2 * B))
  have hθ0_pos : 0 < θ₀ := Real.log_pos (by
    have hinv : 0 < 1 / (2 * B) := by positivity
    linarith)
  refine ⟨θ₀, hθ0_pos, 2 * C0 * (Real.exp θ₀ - 1), ?_, ?_⟩
  · have h1 : 0 ≤ Real.exp θ₀ - 1 := by linarith [Real.add_one_le_exp θ₀]
    positivity
  intro n _ hn θ hθpos hθle
  haveI : IsProbabilityMeasure uniformIcc := isProbabilityMeasure_uniformIcc
  haveI : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
  set ν := (skelMeasure n).prod (skelMeasure n)
  haveI : IsProbabilityMeasure ν := inferInstance
  set h : ℕ := n / 2
  set X : ℕ → (SkelAux n × SkelAux n) → ℝ := fun t p => skelDecay n σ₀ p.1 p.2 t
  have hXm : ∀ t, Measurable (X t) := fun t => measurable_skelDecay n σ₀ t
  have hX0 : ∀ t p, 0 ≤ X t p := fun t p => (Real.exp_pos _).le
  have hX1 : ∀ t p, X t p ≤ 1 := fun t p => by
    unfold X skelDecay
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) hσpos.le
  -- Base bound: for every t, ∫ p, X t p ∂ν ≤ C0 / n^2
  have hbase_t : ∀ t : ℕ, ∫ p, X t p ∂ν ≤ C0 / (n : ℝ) ^ 2 := by
    intro t
    have hXint : Integrable (X t) ν :=
      Integrable.of_bound (hXm t).aestronglyMeasurable 1 (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hX0 t p)]; exact hX1 t p)
    have hprod_eq : ∫ p, X t p ∂ν = ∫ p1, (∫ p2, X t (p1, p2) ∂skelMeasure n) ∂skelMeasure n :=
      integral_prod _ hXint
    -- Better: integrate p.1.1 (V) innermost by swapping integral_prod on (μV × μU) × skelMeasure n
    let μV : Measure (Fin 2 → ZMod n) := (ENNReal.ofReal ((n : ℝ) ^ 2)⁻¹) • Measure.count
    let μU : Measure (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) :=
      Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun _ => uniformIcc
    haveI : IsProbabilityMeasure μV := by
      constructor
      simp only [μV, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by have : 0 < n := NeZero.pos n; positivity
      rw [← ENNReal.ofReal_natCast, Nat.cast_pow, ← ENNReal.ofReal_mul (inv_nonneg.2 hn2.le),
        inv_mul_cancel₀ hn2.ne', ENNReal.ofReal_one]
    haveI : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
    rw [integral_prod_symm _ hXint]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun a' =>
        integral_nonneg fun a => hX0 t (a, a')) (integrable_const (C0 / (n : ℝ) ^ 2))
        (Eventually.of_forall fun a' => ?_)).trans (by simp)
    change ∫ a : SkelAux n, X t (a, a') ∂(μV.prod μU) ≤ C0 / (n : ℝ) ^ 2
    have hXa' : Integrable (fun a : SkelAux n => X t (a, a')) (μV.prod μU) :=
      Integrable.of_bound ((hXm t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (Eventually.of_forall fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (hX0 t (a, a'))]; exact hX1 t (a, a'))
    rw [integral_prod_symm _ hXa']
    refine (integral_mono_of_nonneg (Eventually.of_forall fun U =>
        integral_nonneg fun V => hX0 t ((V, U), a')) (integrable_const (C0 / (n : ℝ) ^ 2))
        (Eventually.of_forall fun U => ?_)).trans (by simp)
    -- Now U and a' are fixed; integrate over V : Fin 2 → ZMod n with respect to μV
    dsimp only
    have hV_int : ∫ V : Fin 2 → ZMod n, X t ((V, U), a') ∂μV =
        ((n : ℝ) ^ 2)⁻¹ * ∑ V : Fin 2 → ZMod n, X t ((V, U), a') := by
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by have : 0 < n := NeZero.pos n; positivity
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hn2.le), smul_eq_mul]
      congr 1
      have hcount : (Measure.count : Measure (Fin 2 → ZMod n)) =
          ∑ v : Fin 2 → ZMod n, Measure.dirac v := by
        classical
        ext s hs
        rw [Measure.count_apply_finite s (Set.toFinite s), Measure.finsetSum_apply]
        have hsum_dir : ∑ v : Fin 2 → ZMod n, Measure.dirac v s = ((Set.toFinite s).toFinset.card : ENNReal) := by
          have h1 : ∀ v : Fin 2 → ZMod n, Measure.dirac v s = if v ∈ (Set.toFinite s).toFinset then (1 : ENNReal) else 0 := by
            intro v
            rw [Measure.dirac_apply' v hs, Set.indicator_apply]
            simp
          simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_dir]
      rw [hcount, integral_finsetSum_measure (fun _ _ => Integrable.of_finite)]
      simp [integral_dirac]
    rw [hV_int, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ V : Fin 2 → ZMod n, X t ((V, U), a')
        ≤ ∑ V : Fin 2 → ZMod n,
            Real.exp (-(zmodDist ((nominalVertex n (V, U) t 1 : ℤ) : ZMod n)
              ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) *
            Real.exp (-(zmodDist ((nominalVertex n (V, U) t 2 : ℤ) : ZMod n)
              ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) :=
          Finset.sum_le_sum fun V _ => skelDecay_le_prod σ₀ hσpos (V, U) a' t
      _ = (∑ v0 : ZMod n, Real.exp (-(zmodDist (v0 + (⌊skelZ n U 0 (foldIdx n t)⌋ : ZMod n))
            ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀))) *
          (∑ v1 : ZMod n, Real.exp (-(zmodDist (v1 + (⌊skelZ n U 1 (foldIdx n t)⌋ : ZMod n))
            ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀))) := by
          rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
          let e2 : (Fin 2 → ZMod n) ≃ (ZMod n × ZMod n) :=
            { toFun := fun V => (V 0, V 1)
              invFun := fun p i => if i = 0 then p.1 else p.2
              left_inv := fun V => by funext i; fin_cases i <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine Fintype.sum_equiv e2 _ _ fun V => ?_
          simp only [e2, Equiv.coe_fn_mk, nominalVertex, Int.cast_add, Int.cast_natCast,
            ZMod.natCast_zmod_val]
      _ ≤ C1d * C1d := by
          have hb0 : ∑ v0 : ZMod n, Real.exp (-(zmodDist (v0 + (⌊skelZ n U 0 (foldIdx n t)⌋ : ZMod n))
              ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) ≤ C1d := by
            have heq := Fintype.sum_equiv (Equiv.addRight (⌊skelZ n U 0 (foldIdx n t)⌋ : ZMod n))
              (fun v0 => Real.exp (-(zmodDist (v0 + (⌊skelZ n U 0 (foldIdx n t)⌋ : ZMod n))
                ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)))
              (fun v0 => Real.exp (-(zmodDist v0 ((nominalVertex n a' t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)))
              (fun _ => rfl)
            rw [heq]; exact sum_zmod_exp_decay (2 * σ₀) h2σpos _
          have hb1 : ∑ v1 : ZMod n, Real.exp (-(zmodDist (v1 + (⌊skelZ n U 1 (foldIdx n t)⌋ : ZMod n))
              ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) ≤ C1d := by
            have heq := Fintype.sum_equiv (Equiv.addRight (⌊skelZ n U 1 (foldIdx n t)⌋ : ZMod n))
              (fun v1 => Real.exp (-(zmodDist (v1 + (⌊skelZ n U 1 (foldIdx n t)⌋ : ZMod n))
                ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)))
              (fun v1 => Real.exp (-(zmodDist v1 ((nominalVertex n a' t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀)))
              (fun _ => rfl)
            rw [heq]; exact sum_zmod_exp_decay (2 * σ₀) h2σpos _
          exact mul_le_mul hb0 hb1 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hC1d.le
      _ = C0 := (sq C1d).symm
  -- Step bound: for any nonempty s' ⊆ range (h + 1) and t ∈ (s'.max', h], bound ∫ (∏ u ∈ s', X u) * X t
  have hstep_t : ∀ (s' : Finset ℕ) (hs' : s'.Nonempty) (hs'_sub : s' ⊆ Finset.range (h + 1))
      (t : ℕ) (ht_gt : s'.max' hs' < t) (ht_le : t ≤ h),
      ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν ≤
        (if t - s'.max' hs' = 1 then 1 else C3 * (((t - s'.max' hs' : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
        ∫ p, (∏ u ∈ s', X u p) ∂ν := by
    intro s' hs' hs'_sub t ht_gt ht_le
    set s_prev := s'.max' hs'
    set d := t - s_prev
    have hP_int : Integrable (fun p => ∏ u ∈ s', X u p) ν :=
      h3_integrable_prod ν X hXm hX0 hX1 s'
    have hP_nn : ∀ p, 0 ≤ ∏ u ∈ s', X u p := fun p => Finset.prod_nonneg fun u _ => hX0 u p
    by_cases hd1 : d = 1
    · simp only [hd1, ite_true, one_mul]
      refine integral_mono (h3_integrable_prod ν X hXm hX0 hX1 (insert t s') |>.congr ?_) hP_int ?_
      · exact Eventually.of_forall fun p => by
          dsimp only
          rw [Finset.prod_insert (fun ht_mem => absurd (Finset.le_max' s' t ht_mem) (by omega)), mul_comm]
      · intro p
        exact mul_le_of_le_one_right (hP_nn p) (hX1 t p)
    · simp only [hd1, ite_false]
      have hd2 : 2 ≤ d := by omega
      set ℓ_nat : ℕ := Nat.log 2 (d / 2)
      have h2ℓ_le : 2 ^ ℓ_nat ≤ d / 2 := Nat.pow_log_le_self 2 (by omega)
      have h2ℓ_gt : d / 2 < 2 ^ (ℓ_nat + 1) := Nat.lt_pow_succ_log_self (by norm_num) (d / 2)
      have hℓ_lt : ℓ_nat < Nat.log 2 (n / 2) + 1 := by
        have hle : ℓ_nat ≤ Nat.log 2 (n / 2) := Nat.log_mono_right (by omega)
        omega
      set k_nat : ℕ := (s_prev + 2 ^ ℓ_nat - 1) / 2 ^ ℓ_nat
      have h2ℓ_pos : 0 < 2 ^ ℓ_nat := pow_pos (by norm_num) ℓ_nat
      have hk_lo : s_prev ≤ k_nat * 2 ^ ℓ_nat := by
        dsimp only [k_nat]
        have hdiv := Nat.div_add_mod (s_prev + 2 ^ ℓ_nat - 1) (2 ^ ℓ_nat)
        have hmod := Nat.mod_lt (s_prev + 2 ^ ℓ_nat - 1) h2ℓ_pos
        rw [mul_comm] at hdiv; omega
      have hk_hi : (k_nat + 1) * 2 ^ ℓ_nat ≤ t := by
        have hdiv : k_nat * 2 ^ ℓ_nat ≤ s_prev + 2 ^ ℓ_nat - 1 :=
          Nat.div_mul_le_self (s_prev + 2 ^ ℓ_nat - 1) (2 ^ ℓ_nat)
        have hexp : (k_nat + 1) * 2 ^ ℓ_nat = k_nat * 2 ^ ℓ_nat + 2 ^ ℓ_nat := by ring
        omega
      have hk_lt : k_nat < n / 2 + 1 := by
        have h1 : k_nat + 1 ≤ n / 2 :=
          (Nat.le_mul_of_pos_right (k_nat + 1) h2ℓ_pos).trans (hk_hi.trans ht_le)
        omega
      set ℓ₀ : Fin (Nat.log 2 (n / 2) + 1) := ⟨ℓ_nat, hℓ_lt⟩
      set k₀ : Fin (n / 2 + 1) := ⟨k_nat, hk_lt⟩
      -- Resampling coordinate (j₀, ℓ₀, k₀) leaves skelZ n U j u unchanged for all u ≤ s_prev and all j
      have hZ_past : ∀ (j₀ j : Fin 2) (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ)
          (u_val : ℝ) (u : ℕ), u ≤ s_prev →
          skelZ n (resampleCoord n j₀ ℓ₀ k₀ U u_val) j u = skelZ n U j u := by
        intro j₀ j U u_val u hu
        unfold skelZ
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_Icc] at hi
        unfold skelVel
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        split_ifs with hlt
        · congr 1
          unfold resampleCoord
          by_cases hj : j = j₀
          · subst hj; simp only [Function.update_self]
            by_cases hℓ : ℓ = ℓ₀
            · subst hℓ; simp only [Function.update_self]
              have hkne : (⟨(i - 1) / 2 ^ ℓ₀.val, hlt⟩ : Fin (n / 2 + 1)) ≠ k₀ := by
                intro heq
                have hval : (i - 1) / 2 ^ ℓ_nat = k_nat := congrArg Fin.val heq
                have : k_nat * 2 ^ ℓ_nat ≤ i - 1 := by
                  rw [← hval, mul_comm]; exact Nat.mul_div_le (i - 1) (2 ^ ℓ_nat)
                omega
              simp [Function.update_of_ne hkne]
            · simp [Function.update_of_ne hℓ]
          · simp [Function.update_of_ne hj]
        · rfl
      -- Resampling (j₀, ℓ₀, k₀) leaves skelZ n U j t unchanged when j ≠ j₀
      have hZ_other : ∀ (j₀ j : Fin 2), j ≠ j₀ →
          ∀ (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) (u_val : ℝ) (u : ℕ),
          skelZ n (resampleCoord n j₀ ℓ₀ k₀ U u_val) j u = skelZ n U j u := by
        intro j₀ j hj U u_val u
        unfold skelZ skelVel resampleCoord
        refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun ℓ _ => ?_)
        split_ifs <;> simp [Function.update_of_ne hj]
      -- Resampling (j₀, ℓ₀, k₀) shifts skelZ n U j₀ t linearly by A_ℓ * u_val!
      set A_ℓ : ℝ := dyadicC0 * (2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4)
      have hA_pos : 0 < A_ℓ := by have := dyadicC0_pos; positivity
      have hA_small : 2 * A_ℓ + 1 < (n : ℝ) := by
        have hc0_lt : dyadicC0 < 1 / 4 := by
          unfold dyadicC0
          have h1 : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_neg (by norm_num)]
            have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) < 2 := by
              calc (2 : ℝ) ^ (1 / 4 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            exact (one_div (2 : ℝ)) ▸ inv_strictAnti₀ (by positivity) hlt
          linarith
        have hpow_le : (2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4) ≤ ((2 ^ ℓ_nat : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ_nat]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2ℓ_n : ((2 ^ ℓ_nat : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have : 4 * 2 ^ ℓ_nat ≤ n := by omega
          have hcast : (4 : ℝ) * ((2 ^ ℓ_nat : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hA_le : A_ℓ ≤ (n : ℝ) / 16 := by
          calc A_ℓ = dyadicC0 * (2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4) := rfl
            _ ≤ (1 / 4) * ((2 ^ ℓ_nat : ℕ) : ℝ) := by
                exact mul_le_mul hc0_lt.le hpow_le (by positivity) (by norm_num)
            _ ≤ (1 / 4) * ((n : ℝ) / 4) := by linarith
            _ = (n : ℝ) / 16 := by ring
        linarith
      have hZ_affine : ∀ (j₀ : Fin 2)
          (U : Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) (u_val : ℝ),
          skelZ n (resampleCoord n j₀ ℓ₀ k₀ U u_val) j₀ t =
          skelZ n (resampleCoord n j₀ ℓ₀ k₀ U 0) j₀ t + A_ℓ * u_val := by
        intro j₀ U u_val
        have hdiff : skelZ n (resampleCoord n j₀ ℓ₀ k₀ U u_val) j₀ t -
            skelZ n (resampleCoord n j₀ ℓ₀ k₀ U 0) j₀ t = A_ℓ * u_val := by
          unfold skelZ
          rw [← Finset.sum_sub_distrib]
          have hvel_diff : ∀ i ∈ Finset.Icc 1 t,
              skelVel n (resampleCoord n j₀ ℓ₀ k₀ U u_val) j₀ i -
              skelVel n (resampleCoord n j₀ ℓ₀ k₀ U 0) j₀ i =
              if (i - 1) / 2 ^ ℓ_nat = k_nat then
                dyadicC0 * (2 : ℝ) ^ (-(ℓ_nat : ℝ) / 4) * u_val
              else 0 := by
            intro i hi
            simp only [Finset.mem_Icc] at hi
            unfold skelVel
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single ℓ₀]
            · have hi_lt : (i - 1) / 2 ^ ℓ₀.val < n / 2 + 1 := by
                have : (i - 1) / 2 ^ ℓ₀.val ≤ i - 1 := Nat.div_le_self _ _
                omega
              simp only [hi_lt, dite_true, resampleCoord, Function.update_self]
              by_cases hki : (i - 1) / 2 ^ ℓ_nat = k_nat
              · have hfin : (⟨(i - 1) / 2 ^ ℓ₀.val, hi_lt⟩ : Fin (n / 2 + 1)) = k₀ := Fin.ext hki
                simp only [hfin, Function.update_self, hki, ite_true]
                ring
              · have hfin : (⟨(i - 1) / 2 ^ ℓ₀.val, hi_lt⟩ : Fin (n / 2 + 1)) ≠ k₀ := fun h => hki (congrArg Fin.val h)
                simp [Function.update_of_ne hfin, hki]
            · intro ℓ _ hℓne
              split_ifs with hlt <;> simp [resampleCoord, Function.update_of_ne hℓne]
            · intro hnot; exact absurd (Finset.mem_univ ℓ₀) hnot
          rw [Finset.sum_congr rfl hvel_diff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
          have hfilt_eq : (Finset.Icc 1 t).filter (fun i => (i - 1) / 2 ^ ℓ_nat = k_nat) =
              Finset.Icc (k_nat * 2 ^ ℓ_nat + 1) ((k_nat + 1) * 2 ^ ℓ_nat) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hi1, hit⟩, hdiv⟩
              have h1 := Nat.mul_div_le (i - 1) (2 ^ ℓ_nat)
              have h2 := Nat.lt_mul_div_succ (i - 1) h2ℓ_pos
              rw [hdiv] at h1 h2
              have : (k_nat + 1) * 2 ^ ℓ_nat = 2 ^ ℓ_nat * (k_nat + 1) := by ring
              have : k_nat * 2 ^ ℓ_nat = 2 ^ ℓ_nat * k_nat := by ring
              omega
            · rintro ⟨h1, h2⟩
              refine ⟨⟨by omega, by omega⟩, ?_⟩
              have hlo : k_nat * 2 ^ ℓ_nat ≤ i - 1 := by omega
              have hhi : i - 1 < (k_nat + 1) * 2 ^ ℓ_nat := by omega
              have hge : k_nat ≤ (i - 1) / 2 ^ ℓ_nat := (Nat.le_div_iff_mul_le h2ℓ_pos).2 hlo
              have hlt : (i - 1) / 2 ^ ℓ_nat < k_nat + 1 := (Nat.div_lt_iff_lt_mul h2ℓ_pos).2 hhi
              omega
          rw [hfilt_eq, Nat.card_Icc]
          have hcard : (k_nat + 1) * 2 ^ ℓ_nat + 1 - (k_nat * 2 ^ ℓ_nat + 1) = 2 ^ ℓ_nat := by
            have : (k_nat + 1) * 2 ^ ℓ_nat = k_nat * 2 ^ ℓ_nat + 2 ^ ℓ_nat := by ring
            omega
          rw [hcard]
          dsimp only [A_ℓ]
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) ℓ_nat]
          have hpow_comb : (2 : ℝ) ^ (ℓ_nat : ℝ) * (2 : ℝ) ^ (-(ℓ_nat : ℝ) / 4) =
              (2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 1; ring
          calc (2 : ℝ) ^ (ℓ_nat : ℝ) * (dyadicC0 * (2 : ℝ) ^ (-(ℓ_nat : ℝ) / 4) * u_val)
              = dyadicC0 * ((2 : ℝ) ^ (ℓ_nat : ℝ) * (2 : ℝ) ^ (-(ℓ_nat : ℝ) / 4)) * u_val := by ring
            _ = dyadicC0 * (2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4) * u_val := by rw [hpow_comb]
        linarith
      -- Now define g0, g1 and apply integral_resampleCoord twice (once for j₀ = 0, once for j₀ = 1)!
      set g0 : SkelAux n × SkelAux n → ℝ := fun p =>
        Real.exp (-(zmodDist ((nominalVertex n p.1 t 1 : ℤ) : ZMod n)
          ((nominalVertex n p.2 t 1 : ℤ) : ZMod n) : ℝ) / (2 * σ₀))
      set g1 : SkelAux n × SkelAux n → ℝ := fun p =>
        Real.exp (-(zmodDist ((nominalVertex n p.1 t 2 : ℤ) : ZMod n)
          ((nominalVertex n p.2 t 2 : ℤ) : ZMod n) : ℝ) / (2 * σ₀))
      have hfold_t : foldIdx n t = t := by unfold foldIdx; omega
      have hfold_u : ∀ u ∈ s', foldIdx n u = u := fun u hu => by
        have hu_le : u ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hs'_sub hu))
        unfold foldIdx; omega
      have hP_inv : ∀ (j₀ : Fin 2) (p : SkelAux n × SkelAux n) (u_val : ℝ),
          (∏ u ∈ s', X u ((p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u_val), p.2)) =
          (∏ u ∈ s', X u p) := by
        intro j₀ p u_val
        refine Finset.prod_congr rfl fun u hu => ?_
        have hu_prev : u ≤ s_prev := Finset.le_max' s' u hu
        unfold X skelDecay skelTransDist
        have harg : (fun j : Fin 2 =>
            ((nominalVertex n (p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u_val) u j.succ : ℤ) : ZMod n)) =
            (fun j : Fin 2 => ((nominalVertex n p.1 u j.succ : ℤ) : ZMod n)) := by
          funext j
          have hfu := hfold_u u hu
          fin_cases j <;> simp [nominalVertex, hfu, hZ_past j₀ _ p.1.2 u_val u hu_prev]
        rw [harg]
      have hg1_inv0 : ∀ (p : SkelAux n × SkelAux n) (u_val : ℝ),
          g1 ((p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val), p.2) = g1 p := by
        intro p u_val
        unfold g1
        have hnom2 : nominalVertex n (p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val) t 2 =
            nominalVertex n p.1 t 2 := by
          simp [nominalVertex, hfold_t, hZ_other 0 1 (by decide) p.1.2 u_val t]
        rw [hnom2]
      have hres_j : ∀ (j₀ : Fin 2) (p : SkelAux n × SkelAux n),
          ∫ u_val, Real.exp (-(zmodDist
            ((nominalVertex n (p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u_val) t j₀.succ : ℤ) : ZMod n)
            ((nominalVertex n p.2 t j₀.succ : ℤ) : ZMod n) : ℝ) / (2 * σ₀)) ∂uniformIcc ≤
          C1d / (2 * A_ℓ) := by
        intro j₀ p
        set x0 := skelZ n (resampleCoord n j₀ ℓ₀ k₀ p.1.2 0) j₀ t
        set y0 : ZMod n := ((nominalVertex n p.2 t j₀.succ : ℤ) : ZMod n) - p.1.1 j₀
        have hcongr : ∀ u_val : ℝ,
            zmodDist ((nominalVertex n (p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u_val) t j₀.succ : ℤ) : ZMod n)
              ((nominalVertex n p.2 t j₀.succ : ℤ) : ZMod n) =
            zmodDist ((⌊x0 + A_ℓ * u_val⌋ : ℤ) : ZMod n) y0 := by
          intro u_val
          have hnom : ((nominalVertex n (p.1.1, resampleCoord n j₀ ℓ₀ k₀ p.1.2 u_val) t j₀.succ : ℤ) : ZMod n) =
              p.1.1 j₀ + ((⌊x0 + A_ℓ * u_val⌋ : ℤ) : ZMod n) := by
            fin_cases j₀
            · change (((((p.1.1 0).val : ℤ) + ⌊skelZ n (resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val) 0 (foldIdx n t)⌋ : ℤ)) : ZMod n) = _
              rw [hfold_t, hZ_affine 0 p.1.2 u_val]
              push_cast; simp [x0]
            · change (((((p.1.1 1).val : ℤ) + ⌊skelZ n (resampleCoord n 1 ℓ₀ k₀ p.1.2 u_val) 1 (foldIdx n t)⌋ : ℤ)) : ZMod n) = _
              rw [hfold_t, hZ_affine 1 p.1.2 u_val]
              push_cast; simp [x0]
          rw [hnom]
          unfold zmodDist y0
          congr 1 <;> congr 1 <;> ring
        simp_rw [hcongr]
        exact integral_uniformIcc_floor_decay (2 * σ₀) h2σpos x0 A_ℓ hA_pos hA_small y0
      have hnom_meas : ∀ (b_proj : SkelAux n × SkelAux n → SkelAux n), Measurable b_proj →
          ∀ j : Fin 2, Measurable (fun p : SkelAux n × SkelAux n =>
            ((nominalVertex n (b_proj p) t j.succ : ℤ) : ZMod n)) := by
        intro b_proj hb j
        have hZ : Measurable (fun p : SkelAux n × SkelAux n => skelZ n (b_proj p).2 j (foldIdx n t)) := by
          unfold skelZ skelVel
          refine Finset.measurable_sum _ fun i _ => measurable_const.mul
            (Finset.measurable_sum _ fun ℓ _ => measurable_const.mul ?_)
          split_ifs with hlt
          · exact ((measurable_pi_apply (⟨(i - 1) / 2 ^ ℓ.val, hlt⟩ : Fin (n / 2 + 1))).comp
              ((measurable_pi_apply ℓ).comp ((measurable_pi_apply j).comp (measurable_snd.comp hb))))
          · exact measurable_const
        have hV : Measurable (fun p : SkelAux n × SkelAux n => (((b_proj p).1 j).val : ℤ)) :=
          (Measurable.of_discrete (f := fun z : ZMod n => (z.val : ℤ))).comp
            ((measurable_pi_apply j).comp (measurable_fst.comp hb))
        have heq : (fun p : SkelAux n × SkelAux n => ((nominalVertex n (b_proj p) t j.succ : ℤ) : ZMod n)) =
            (fun z : ℤ => (z : ZMod n)) ∘
            (fun p => (((b_proj p).1 j).val : ℤ) + ⌊skelZ n (b_proj p).2 j (foldIdx n t)⌋) := by
          funext p; fin_cases j <;> rfl
        rw [heq]
        exact Measurable.of_discrete.comp (hV.add (Measurable.floor hZ))
      have hg0_meas : Measurable g0 :=
        ((measurable_from_top.comp
          ((Measurable.of_discrete (f := fun q : ZMod n × ZMod n => zmodDist q.1 q.2)).comp
            ((hnom_meas Prod.fst measurable_fst 0).prodMk (hnom_meas Prod.snd measurable_snd 0)))).neg.div_const (2 * σ₀)).exp
      have hg1_meas : Measurable g1 :=
        ((measurable_from_top.comp
          ((Measurable.of_discrete (f := fun q : ZMod n × ZMod n => zmodDist q.1 q.2)).comp
            ((hnom_meas Prod.fst measurable_fst 1).prodMk (hnom_meas Prod.snd measurable_snd 1)))).neg.div_const (2 * σ₀)).exp
      have hg0_le1 : ∀ p, 0 ≤ g0 p ∧ g0 p ≤ 1 := fun p =>
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) h2σpos.le)⟩
      have hg1_le1 : ∀ p, 0 ≤ g1 p ∧ g1 p ≤ 1 := fun p =>
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) h2σpos.le)⟩
      have hP_le1 : ∀ p, ∏ u ∈ s', X u p ≤ 1 := fun p =>
        Finset.prod_le_one₀ (fun u _ => hX0 u p) (fun u _ => hX1 u p)
      have hPg1_int : Integrable (fun p => (∏ u ∈ s', X u p) * g1 p) ν :=
        Integrable.of_bound ((Finset.measurable_prod s' fun u _ => hXm u).mul hg1_meas).aestronglyMeasurable 1
          (Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP_nn p) (hg1_le1 p).1)]
            exact (mul_le_mul_of_nonneg_left (hg1_le1 p).2 (hP_nn p)).trans (by linarith [hP_le1 p]))
      have hPg0g1_int : Integrable (fun p => (∏ u ∈ s', X u p) * (g0 p * g1 p)) ν :=
        Integrable.of_bound ((Finset.measurable_prod s' fun u _ => hXm u).mul (hg0_meas.mul hg1_meas)).aestronglyMeasurable 1
          (Eventually.of_forall fun p => by
            have h01 : 0 ≤ g0 p * g1 p := mul_nonneg (hg0_le1 p).1 (hg1_le1 p).1
            have h01_le : g0 p * g1 p ≤ 1 := (mul_le_mul_of_nonneg_left (hg1_le1 p).2 (hg0_le1 p).1).trans (by linarith [(hg0_le1 p).2])
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP_nn p) h01)]
            exact (mul_le_mul_of_nonneg_left h01_le (hP_nn p)).trans (by linarith [hP_le1 p]))
      have hstepA : ∫ p, (∏ u ∈ s', X u p) * (g0 p * g1 p) ∂ν ≤
          (C1d / (2 * A_ℓ)) * ∫ p, (∏ u ∈ s', X u p) * g1 p ∂ν := by
        rw [integral_resampleCoord n 0 ℓ₀ k₀ _ hPg0g1_int]
        have heq_in : ∀ p : SkelAux n × SkelAux n,
            (∫ u_val, (∏ u ∈ s', X u ((p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val), p.2)) *
              (g0 ((p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val), p.2) *
               g1 ((p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val), p.2)) ∂uniformIcc) =
            ((∏ u ∈ s', X u p) * g1 p) *
              ∫ u_val, g0 ((p.1.1, resampleCoord n 0 ℓ₀ k₀ p.1.2 u_val), p.2) ∂uniformIcc := by
          intro p
          simp_rw [hP_inv 0 p, hg1_inv0 p]
          rw [← integral_const_mul]
          congr 1; funext u_val; ring
        simp_rw [heq_in]
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun p =>
            mul_nonneg (mul_nonneg (hP_nn p) (hg1_le1 p).1)
              (integral_nonneg fun u_val => (hg0_le1 _).1))
          (hPg1_int.const_mul _) (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [mul_comm (C1d / (2 * A_ℓ))]
        exact mul_le_mul_of_nonneg_left (hres_j 0 p) (mul_nonneg (hP_nn p) (hg1_le1 p).1)
      have hstepB : ∫ p, (∏ u ∈ s', X u p) * g1 p ∂ν ≤
          (C1d / (2 * A_ℓ)) * ∫ p, (∏ u ∈ s', X u p) ∂ν := by
        rw [integral_resampleCoord n 1 ℓ₀ k₀ _ hPg1_int]
        have heq_in : ∀ p : SkelAux n × SkelAux n,
            (∫ u_val, (∏ u ∈ s', X u ((p.1.1, resampleCoord n 1 ℓ₀ k₀ p.1.2 u_val), p.2)) *
              g1 ((p.1.1, resampleCoord n 1 ℓ₀ k₀ p.1.2 u_val), p.2) ∂uniformIcc) =
            (∏ u ∈ s', X u p) *
              ∫ u_val, g1 ((p.1.1, resampleCoord n 1 ℓ₀ k₀ p.1.2 u_val), p.2) ∂uniformIcc := by
          intro p
          simp_rw [hP_inv 1 p]
          rw [← integral_const_mul]
        simp_rw [heq_in]
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (Eventually.of_forall fun p =>
            mul_nonneg (hP_nn p) (integral_nonneg fun u_val => (hg1_le1 _).1))
          (hP_int.const_mul _) (Eventually.of_forall fun p => ?_)
        dsimp only
        rw [mul_comm (C1d / (2 * A_ℓ))]
        exact mul_le_mul_of_nonneg_left (hres_j 1 p) (hP_nn p)
      have hPXt_le : ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν ≤
          ∫ p, (∏ u ∈ s', X u p) * (g0 p * g1 p) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => mul_nonneg (hP_nn p) (hX0 t p))
          hPg0g1_int (Eventually.of_forall fun p =>
            mul_le_mul_of_nonneg_left (skelDecay_le_prod σ₀ hσpos p.1 p.2 t) (hP_nn p))
      -- Bound (C1d / (2 * A_ℓ))^2 ≤ C3 * d^(-3/2)
      have hcoef : (C1d / (2 * A_ℓ)) * (C1d / (2 * A_ℓ)) ≤ C3 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have h2ℓ_lower : (d : ℝ) / 4 ≤ (2 ^ ℓ_nat : ℕ) := by
          have : d ≤ 2 * (d / 2) + 1 := by omega
          have h4 : d ≤ 4 * 2 ^ ℓ_nat := by
            have : d / 2 + 1 ≤ 2 ^ (ℓ_nat + 1) := h2ℓ_gt
            rw [pow_succ] at this; omega
          have hcast : (d : ℝ) ≤ 4 * ((2 ^ ℓ_nat : ℕ) : ℝ) := by exact_mod_cast h4
          linarith
        have hA2 : (2 * A_ℓ) ^ 2 = 4 * dyadicC0 ^ 2 * ((2 ^ ℓ_nat : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          dsimp only [A_ℓ]
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (3 * (ℓ_nat : ℝ) / 4)) 2,
            ← Real.rpow_mul (by norm_num)]
          have h1 : (3 * (ℓ_nat : ℝ) / 4) * ((2 : ℕ) : ℝ) = (ℓ_nat : ℝ) * (3 / 2 : ℝ) := by push_cast; ring
          rw [h1, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          norm_cast; ring
        have hd_pow : ((d : ℝ) / 4) ^ (3 / 2 : ℝ) ≤ ((2 ^ ℓ_nat : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2ℓ_lower (by norm_num)
        have h4_32 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
          have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [h42, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hdiv_pow : ((d : ℝ) / 4) ^ (3 / 2 : ℝ) = (d : ℝ) ^ (3 / 2 : ℝ) / 8 := by
          rw [Real.div_rpow (Nat.cast_nonneg d) (by norm_num), h4_32]
        have hA2_lo : dyadicC0 ^ 2 * (d : ℝ) ^ (3 / 2 : ℝ) / 2 ≤ (2 * A_ℓ) ^ 2 := by
          rw [hA2]
          have hd0 : 0 ≤ dyadicC0 ^ 2 := sq_nonneg _
          rw [hdiv_pow] at hd_pow
          nlinarith
        have hd_pos : 0 < (d : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < d by omega)) _
        have hc02_pos : 0 < dyadicC0 ^ 2 := sq_pos_of_pos dyadicC0_pos
        have hA2_pos : 0 < (2 * A_ℓ) ^ 2 := sq_pos_of_pos (by positivity)
        have hinv : ((2 * A_ℓ) ^ 2)⁻¹ ≤ (dyadicC0 ^ 2 * (d : ℝ) ^ (3 / 2 : ℝ) / 2)⁻¹ :=
          inv_anti₀ (by positivity) hA2_lo
        calc (C1d / (2 * A_ℓ)) * (C1d / (2 * A_ℓ))
            = C1d ^ 2 * ((2 * A_ℓ) ^ 2)⁻¹ := by ring
          _ ≤ C1d ^ 2 * (dyadicC0 ^ 2 * (d : ℝ) ^ (3 / 2 : ℝ) / 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (sq_nonneg C1d)
          _ = C3 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              dsimp only [C3]; field_simp
      calc ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν
          ≤ (C1d / (2 * A_ℓ)) * ((C1d / (2 * A_ℓ)) * ∫ p, (∏ u ∈ s', X u p) ∂ν) :=
            hPXt_le.trans (hstepA.trans (mul_le_mul_of_nonneg_left hstepB (by positivity)))
        _ = ((C1d / (2 * A_ℓ)) * (C1d / (2 * A_ℓ))) * ∫ p, (∏ u ∈ s', X u p) ∂ν := by ring
        _ ≤ C3 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ∫ p, (∏ u ∈ s', X u p) ∂ν :=
            mul_le_mul_of_nonneg_right hcoef (integral_nonneg hP_nn)
  -- Induction on m ≥ 1 for hord
  have hord : ∀ m : ℕ, 1 ≤ m →
      ∫ p, ∑ s ∈ (Finset.range (h + 1)).powersetCard m, ∏ u ∈ s, X u p ∂ν ≤
        (C0 / (n : ℝ)) * B ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [integral_finsetSum _ fun s _ => h3_integrable_prod ν X hXm hX0 hX1 s]
      have hsing : ∑ s ∈ (Finset.range (h + 1)).powersetCard 1, ∫ p, ∏ u ∈ s, X u p ∂ν =
          ∑ t ∈ Finset.range (h + 1), ∫ p, X t p ∂ν := by
        refine Finset.sum_nbij (fun s => if hs : s.Nonempty then s.min' hs else 0) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hs.2
          simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton]
          exact hs.1 (Finset.mem_singleton_self t)
        · intro s1 hs1 s2 hs2 heq
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hs1 hs2
          obtain ⟨t1, rfl⟩ := Finset.card_eq_one.1 hs1.2
          obtain ⟨t2, rfl⟩ := Finset.card_eq_one.1 hs2.2
          simp only [Finset.singleton_nonempty, ↓reduceDIte, Finset.min'_singleton] at heq
          rw [heq]
        · intro t ht
          simp only [Finset.mem_coe] at ht
          refine ⟨{t}, Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨Finset.singleton_subset_iff.2 ht, Finset.card_singleton t⟩), ?_⟩
          simp
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hs.2
          simp
      rw [hsing]
      have hle_sum : ∑ t ∈ Finset.range (h + 1), ∫ p, X t p ∂ν ≤
          ((h + 1 : ℕ) : ℝ) * (C0 / (n : ℝ) ^ 2) := by
        calc ∑ t ∈ Finset.range (h + 1), ∫ p, X t p ∂ν
            ≤ ∑ _t ∈ Finset.range (h + 1), (C0 / (n : ℝ) ^ 2) :=
              Finset.sum_le_sum fun t _ => hbase_t t
          _ = ((h + 1 : ℕ) : ℝ) * (C0 / (n : ℝ) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hh1_le_n : ((h + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : h + 1 ≤ n := by dsimp only [h]; omega
        exact_mod_cast this
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast NeZero.pos n
      calc ∑ t ∈ Finset.range (h + 1), ∫ p, X t p ∂ν
          ≤ ((h + 1 : ℕ) : ℝ) * (C0 / (n : ℝ) ^ 2) := hle_sum
        _ ≤ (n : ℝ) * (C0 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hh1_le_n (by positivity)
        _ = C0 / (n : ℝ) := by field_simp
    | succ m hm ih =>
      rw [integral_finsetSum _ fun s _ => h3_integrable_prod ν X hXm hX0 hX1 s]
      -- Bijection: powersetCard (m + 1) ↔ Σ s' ∈ powersetCard m, Ioo s'.max' (h + 1)
      have hdecomp : ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∫ p, ∏ u ∈ s, X u p ∂ν =
          ∑ s' ∈ (Finset.range (h + 1)).powersetCard m,
            ∑ t ∈ Finset.Ioo (if hs' : s'.Nonempty then s'.max' hs' else 0) (h + 1),
              ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν := by
        trans (∑ q ∈ ((Finset.range (h + 1)).powersetCard m).sigma
            (fun s' => Finset.Ioo (if hs' : s'.Nonempty then s'.max' hs' else 0) (h + 1)),
            ∫ p, (∏ u ∈ q.1, X u p) * X q.2 p ∂ν)
        swap
        · exact Finset.sum_sigma _ _ _
        refine Finset.sum_nbij'
          (fun s => if hs : s.Nonempty then ⟨s.erase (s.max' hs), s.max' hs⟩ else ⟨∅, 0⟩)
          (fun q => insert q.2 q.1) ?_ ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
          simp only [hsne, ↓reduceDIte, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_Ioo]
          have hmax_mem : s.max' hsne ∈ s := Finset.max'_mem s hsne
          have herase_card : (s.erase (s.max' hsne)).card = m := by
            rw [Finset.card_erase_of_mem hmax_mem, hs.2]; omega
          have herase_ne : (s.erase (s.max' hsne)).Nonempty := Finset.card_pos.1 (by omega)
          refine ⟨⟨(Finset.erase_subset _ _).trans hs.1, herase_card⟩, ?_, ?_⟩
          · simp only [herase_ne, ↓reduceDIte]
            have hm' := Finset.max'_mem (s.erase (s.max' hsne)) herase_ne
            rw [Finset.mem_erase] at hm'
            exact lt_of_le_of_ne (Finset.le_max' s _ hm'.2) hm'.1
          · exact Finset.mem_range.1 (hs.1 hmax_mem)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_Ioo] at hq
          have hqne : q.1.Nonempty := Finset.card_pos.1 (by omega)
          simp only [hqne, ↓reduceDIte] at hq
          have hnot : q.2 ∉ q.1 := fun hmem => absurd (Finset.le_max' q.1 q.2 hmem) (by omega)
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 hq.2.2, hq.1.1⟩, ?_⟩
          rw [Finset.card_insert_of_notMem hnot, hq.1.2]
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
          simp only [hsne, ↓reduceDIte]
          exact Finset.insert_erase (Finset.max'_mem s hsne)
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_Ioo] at hq
          have hqne : q.1.Nonempty := Finset.card_pos.1 (by omega)
          simp only [hqne, ↓reduceDIte] at hq
          have hnot : q.2 ∉ q.1 := fun hmem => absurd (Finset.le_max' q.1 q.2 hmem) (by omega)
          have hne_ins : (insert q.2 q.1).Nonempty := Finset.insert_nonempty _ _
          have hmax_ins : (insert q.2 q.1).max' hne_ins = q.2 := by
            apply le_antisymm
            · rw [Finset.max'_le_iff]
              intro u hu
              rcases Finset.mem_insert.1 hu with rfl | hu1
              · exact le_rfl
              · exact (Finset.le_max' q.1 u hu1).trans hq.2.1.le
            · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
          simp only [hne_ins, ↓reduceDIte, hmax_ins]
          ext
          · simp [Finset.erase_insert hnot]
          · rfl
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
          simp only [hsne, ↓reduceDIte]
          congr 1; funext p
          rw [mul_comm, ← Finset.mul_prod_erase s (fun u => X u p) (Finset.max'_mem s hsne)]
      rw [hdecomp]
      have hinner_le : ∀ s' ∈ (Finset.range (h + 1)).powersetCard m,
          ∑ t ∈ Finset.Ioo (if hs' : s'.Nonempty then s'.max' hs' else 0) (h + 1),
            ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν ≤
          B * ∫ p, ∏ u ∈ s', X u p ∂ν := by
        intro s' hs'
        rw [Finset.mem_powersetCard] at hs'
        have hs'ne : s'.Nonempty := Finset.card_pos.1 (by omega)
        simp only [hs'ne, ↓reduceDIte]
        set s_prev := s'.max' hs'ne
        calc ∑ t ∈ Finset.Ioo s_prev (h + 1), ∫ p, (∏ u ∈ s', X u p) * X t p ∂ν
            ≤ ∑ t ∈ Finset.Ioo s_prev (h + 1),
                (if t - s_prev = 1 then 1 else C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) *
                ∫ p, ∏ u ∈ s', X u p ∂ν := by
              refine Finset.sum_le_sum fun t ht => ?_
              simp only [Finset.mem_Ioo] at ht
              exact hstep_t s' hs'ne hs'.1 t ht.1 (by omega)
          _ = (∑ t ∈ Finset.Ioo s_prev (h + 1),
                (if t - s_prev = 1 then 1 else C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹)) *
              ∫ p, ∏ u ∈ s', X u p ∂ν := (Finset.sum_mul _ _ _).symm
          _ ≤ B * ∫ p, ∏ u ∈ s', X u p ∂ν := by
              refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun p => Finset.prod_nonneg fun u _ => hX0 u p)
              -- Split t = s_prev + 1 from t ≥ s_prev + 2
              have hsum_d : ∑ t ∈ Finset.Ioo s_prev (h + 1),
                  (if t - s_prev = 1 then 1 else C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤
                  1 + C3 * ∑ d ∈ Finset.Icc 1 h, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                have hsplit : ∑ t ∈ Finset.Ioo s_prev (h + 1),
                    (if t - s_prev = 1 then 1 else C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤
                    ∑ t ∈ Finset.Ioo s_prev (h + 1), (if t = s_prev + 1 then (1 : ℝ) else 0) +
                    ∑ t ∈ Finset.Ioo s_prev (h + 1), C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun t ht => ?_
                  simp only [Finset.mem_Ioo] at ht
                  by_cases h1 : t = s_prev + 1
                  · rw [h1]
                    have hsub1 : s_prev + 1 - s_prev = 1 := by omega
                    simp only [hsub1, ite_true]
                    have : 0 ≤ C3 * (((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
                    linarith
                  · have : t - s_prev ≠ 1 := by omega
                    simp [this, h1]
                have h1_le : ∑ t ∈ Finset.Ioo s_prev (h + 1), (if t = s_prev + 1 then (1 : ℝ) else 0) ≤ 1 := by
                  simp only [Finset.sum_ite_eq']
                  split_ifs <;> norm_num
                have h2_le : ∑ t ∈ Finset.Ioo s_prev (h + 1), C3 * (((t - s_prev : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
                    C3 * ∑ d ∈ Finset.Icc 1 h, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
                  rw [← Finset.mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ hC3
                  have hsub : (Finset.Ioo s_prev (h + 1)).image (fun t => t - s_prev) ⊆ Finset.Icc 1 h := by
                    intro d hd
                    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hd
                    simp only [Finset.mem_Ioo] at ht
                    simp only [Finset.mem_Icc]; omega
                  have hinj : Set.InjOn (fun t => t - s_prev) (Finset.Ioo s_prev (h + 1) : Set ℕ) := by
                    intro t1 ht1 t2 ht2 heq
                    simp only [Finset.mem_coe, Finset.mem_Ioo] at ht1 ht2
                    dsimp only at heq; omega
                  rw [← Finset.sum_image (f := fun d : ℕ => ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹) hinj]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
                    inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg d) _)
                linarith
              have htsum : ∑ d ∈ Finset.Icc 1 h, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ S_p :=
                hps.sum_le_tsum (Finset.Icc 1 h) (fun d _ => inv_nonneg.2 (Real.rpow_nonneg (Nat.cast_nonneg d) _))
              dsimp only [B]
              nlinarith
      calc ∑ s' ∈ (Finset.range (h + 1)).powersetCard m, _
          ≤ ∑ s' ∈ (Finset.range (h + 1)).powersetCard m, B * ∫ p, ∏ u ∈ s', X u p ∂ν :=
            Finset.sum_le_sum hinner_le
        _ = B * ∫ p, ∑ s' ∈ (Finset.range (h + 1)).powersetCard m, ∏ u ∈ s', X u p ∂ν := by
            rw [← Finset.mul_sum, integral_finsetSum _ fun s' _ => h3_integrable_prod ν X hXm hX0 hX1 s']
        _ ≤ B * ((C0 / (n : ℝ)) * B ^ (m - 1)) := mul_le_mul_of_nonneg_left ih hB0
        _ = (C0 / (n : ℝ)) * B ^ (m + 1 - 1) := by
            have : m + 1 - 1 = (m - 1) + 1 := by omega
            rw [this, pow_succ]; ring
  -- Apply prop_3_1_step1_proof!
  have hsmall : (Real.exp θ - 1) * B ≤ 1 / 2 := by
    have hexp_le : Real.exp θ ≤ Real.exp θ₀ := Real.exp_le_exp.2 hθle
    have hexp0 : Real.exp θ₀ = 1 + 1 / (2 * B) := Real.exp_log (by positivity)
    have : Real.exp θ - 1 ≤ 1 / (2 * B) := by linarith
    calc (Real.exp θ - 1) * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right this hB0
      _ = 1 / 2 := by field_simp
  have hstep1 := prop_3_1_step1_proof ν h X hXm hX0 hX1 (C0 / (n : ℝ)) B θ hθpos hB0 hsmall hord
  calc ∫ p, (Real.exp (θ * ∑ t ∈ Finset.range (h + 1), X t p) - 1) ∂ν
      ≤ 2 * (C0 / (n : ℝ)) * (Real.exp θ - 1) := hstep1
    _ ≤ 2 * (C0 / (n : ℝ)) * (Real.exp θ₀ - 1) := by
        refine mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 hθle) 1) (by positivity)
    _ = 2 * C0 * (Real.exp θ₀ - 1) / (n : ℝ) := by ring

end BoseSuperfluid.Routes
