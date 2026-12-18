-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Elementary steps

Three elementary inequalities used in the paper:

* the exponential expansion of Proposition 3.1, Step 1 (equation (3.7)), from the convexity
  bound `e^{θx} ≤ 1 + (e^θ - 1) x` on `[0, 1]` and the expansion of `∏ (1 + a X_t)` into
  elementary symmetric sums;
* the two elementary bounds of the last step of Proposition 4.3(ii) (convexity of `exp` and
  `1 + x ≤ e^x`);
* the Cauchy–Schwarz bound on the winding number of Section 5.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

/-- Convexity of `exp`: `e^{θx} ≤ 1 + (e^θ - 1) x` for `x ∈ [0, 1]`. -/
theorem h3_exp_mul_le_one_add (θ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (θ * x) ≤ 1 + (Real.exp θ - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ θ) (Set.mem_univ 0) hx0 (sub_nonneg.2 hx1)
    (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  calc Real.exp (θ * x) = Real.exp (x * θ) := by rw [mul_comm]
    _ ≤ x * Real.exp θ + (1 - x) := hconv
    _ = 1 + (Real.exp θ - 1) * x := by ring

/-- Expansion of `∏_{t ∈ R} (1 + a x_t)` into elementary symmetric sums grouped by degree. -/
theorem h3_prod_one_add_mul (R : Finset ℕ) (a : ℝ) (x : ℕ → ℝ) :
    ∏ t ∈ R, (1 + a * x t) =
      ∑ m ∈ Finset.range (R.card + 1), a ^ m * ∑ s ∈ R.powersetCard m, ∏ t ∈ s, x t := by
  rw [Finset.prod_one_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]

/-- A finite product of measurable functions with values in `[0, 1]` is integrable. -/
theorem h3_integrable_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ t ω, 0 ≤ X t ω) (hX1 : ∀ t ω, X t ω ≤ 1) (s : Finset ℕ) :
    Integrable (fun ω => ∏ t ∈ s, X t ω) μ := by
  refine Integrable.of_bound
    (Finset.measurable_prod s fun t _ => hXm t).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun t _ => hX0 t ω)]
  exact Finset.prod_le_one₀ (fun t _ => hX0 t ω) (fun t _ => hX1 t ω)

/-- The elementary symmetric sums `∑_{|s| = m} ∏_{t ∈ s} X_t` are integrable. -/
theorem h3_integrable_esymm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ t ω, 0 ≤ X t ω) (hX1 : ∀ t ω, X t ω ≤ 1) (R : Finset ℕ) (m : ℕ) :
    Integrable (fun ω => ∑ s ∈ R.powersetCard m, ∏ t ∈ s, X t ω) μ :=
  integrable_finsetSum _ fun s _ => h3_integrable_prod μ X hXm hX0 hX1 s

/-- Pointwise form of (3.7): `e^{θ ∑ X_t} - 1 ≤ ∑_{m ≥ 1} (e^θ - 1)^m ∑_{|s| = m} ∏_{t ∈ s} X_t`. -/
theorem h3_exp_sum_sub_one_le (h : ℕ) (x : ℕ → ℝ) (hx0 : ∀ t, 0 ≤ x t) (hx1 : ∀ t, x t ≤ 1)
    (θ : ℝ) :
    Real.exp (θ * ∑ t ∈ Finset.range (h + 1), x t) - 1 ≤
      ∑ m ∈ Finset.range (h + 1), (Real.exp θ - 1) ^ (m + 1) *
        ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∏ t ∈ s, x t := by
  have hprod : Real.exp (θ * ∑ t ∈ Finset.range (h + 1), x t) ≤
      ∏ t ∈ Finset.range (h + 1), (1 + (Real.exp θ - 1) * x t) := by
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le)
      (fun t _ => h3_exp_mul_le_one_add θ (hx0 t) (hx1 t))
  have hexp : ∏ t ∈ Finset.range (h + 1), (1 + (Real.exp θ - 1) * x t) =
      ∑ m ∈ Finset.range (h + 1), (Real.exp θ - 1) ^ (m + 1) *
        ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∏ t ∈ s, x t + 1 := by
    rw [h3_prod_one_add_mul, Finset.card_range,
      Finset.sum_range_succ' (fun m => (Real.exp θ - 1) ^ m *
        ∑ s ∈ (Finset.range (h + 1)).powersetCard m, ∏ t ∈ s, x t)]
    simp [Finset.powersetCard_zero]
  linarith

/-- `∑_{m < n} r^m ≤ 2` for `0 ≤ r ≤ 1/2`. -/
theorem h3_geom_sum_le_two (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑ m ∈ Finset.range n, r ^ m ≤ 2 :=
  calc ∑ m ∈ Finset.range n, r ^ m ≤ ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m :=
        Finset.sum_le_sum fun m _ => pow_le_pow_left₀ hr0 hr m
    _ ≤ 2 := sum_geometric_two_le n

/-- Proposition 3.1, Step 1, the exponential expansion (3.7). -/
theorem prop_3_1_step1_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (h : ℕ) (X : ℕ → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ t ω, 0 ≤ X t ω) (hX1 : ∀ t ω, X t ω ≤ 1)
    (Cn B θ : ℝ) (hθ : 0 < θ) (hB : 0 ≤ B) (hsmall : (Real.exp θ - 1) * B ≤ 1 / 2)
    (hord : ∀ m : ℕ, 1 ≤ m → ∫ ω, ∑ s ∈ (Finset.range (h + 1)).powersetCard m, ∏ t ∈ s, X t ω ∂μ
      ≤ Cn * B ^ (m - 1)) :
    ∫ ω, (Real.exp (θ * ∑ t ∈ Finset.range (h + 1), X t ω) - 1) ∂μ ≤
      2 * Cn * (Real.exp θ - 1) := by
  have ha : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
  have hCn : 0 ≤ Cn := by
    have h1 := hord 1 le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at h1
    refine le_trans (integral_nonneg fun ω => ?_) h1
    exact Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun t _ => hX0 t ω
  have hnn : ∀ ω, 0 ≤ Real.exp (θ * ∑ t ∈ Finset.range (h + 1), X t ω) - 1 := fun ω => by
    have : 0 ≤ θ * ∑ t ∈ Finset.range (h + 1), X t ω :=
      mul_nonneg hθ.le (Finset.sum_nonneg fun t _ => hX0 t ω)
    linarith [Real.add_one_le_exp (θ * ∑ t ∈ Finset.range (h + 1), X t ω)]
  have hint : ∀ m ∈ Finset.range (h + 1), Integrable (fun ω => (Real.exp θ - 1) ^ (m + 1) *
      ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∏ t ∈ s, X t ω) μ :=
    fun m _ => (h3_integrable_esymm μ X hXm hX0 hX1 _ _).const_mul _
  calc ∫ ω, (Real.exp (θ * ∑ t ∈ Finset.range (h + 1), X t ω) - 1) ∂μ
      ≤ ∫ ω, ∑ m ∈ Finset.range (h + 1), (Real.exp θ - 1) ^ (m + 1) *
          ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∏ t ∈ s, X t ω ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall hnn) (integrable_finsetSum _ hint)
          (Eventually.of_forall fun ω =>
            h3_exp_sum_sub_one_le h (fun t => X t ω) (fun t => hX0 t ω) (fun t => hX1 t ω) θ)
    _ = ∑ m ∈ Finset.range (h + 1), (Real.exp θ - 1) ^ (m + 1) *
          ∫ ω, ∑ s ∈ (Finset.range (h + 1)).powersetCard (m + 1), ∏ t ∈ s, X t ω ∂μ := by
        rw [integral_finsetSum _ hint]
        exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ ≤ ∑ m ∈ Finset.range (h + 1), (Real.exp θ - 1) ^ (m + 1) * (Cn * B ^ m) := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha _)
        simpa using hord (m + 1) (by omega)
    _ = (Real.exp θ - 1) * Cn * ∑ m ∈ Finset.range (h + 1), ((Real.exp θ - 1) * B) ^ m := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_pow, pow_succ]; ring
    _ ≤ (Real.exp θ - 1) * Cn * 2 :=
        mul_le_mul_of_nonneg_left (h3_geom_sum_le_two _ (mul_nonneg ha hB) hsmall)
          (mul_nonneg ha hCn)
    _ = 2 * Cn * (Real.exp θ - 1) := by ring

/-- Proposition 4.3(ii), the two elementary bounds of its last step. -/
theorem prop_4_3_ii_bounds_proof (z κ0 : ℝ) (I : ℕ) (hz : 0 ≤ z) (hzκ : z ≤ κ0) (hκ : 0 < κ0)
    (G a : ℝ) (hG : 1 ≤ G) (ha : 0 < a) :
    Real.exp (z * I) - 1 ≤ z / κ0 * (Real.exp (κ0 * I) - 1) ∧
    z / κ0 * (Real.exp (κ0 * I) - 1) ≤ Real.exp (κ0 * I) - 1 ∧
    (1 + (G - 1) / a) ^ I ≤ Real.exp (G * I / a) := by
  have hl0 : 0 ≤ z / κ0 := div_nonneg hz hκ.le
  have hl1 : z / κ0 ≤ 1 := (div_le_one hκ).2 hzκ
  have hI : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  refine ⟨?_, ?_, ?_⟩
  · have hconv := convexOn_exp.2 (Set.mem_univ (κ0 * I)) (Set.mem_univ 0) hl0
      (sub_nonneg.2 hl1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have hzI : z / κ0 * (κ0 * I) = z * I := by field_simp
    rw [hzI] at hconv
    linarith
  · have hpos : 0 ≤ Real.exp (κ0 * I) - 1 := by
      linarith [Real.add_one_le_exp (κ0 * I), mul_nonneg hκ.le hI]
    exact mul_le_of_le_one_left hpos hl1
  · have hx : 0 ≤ (G - 1) / a := div_nonneg (by linarith) ha.le
    calc (1 + (G - 1) / a) ^ I ≤ Real.exp ((G - 1) / a) ^ I :=
          pow_le_pow_left₀ (by linarith)
            (by linarith [Real.add_one_le_exp ((G - 1) / a)]) I
      _ = Real.exp (I * ((G - 1) / a)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (G * I / a) := by
          refine Real.exp_le_exp.2 ?_
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right ha]
          nlinarith

/-- Section 5, the Cauchy–Schwarz bound on the winding number. -/
theorem sec5_winding_sq_proof {M N : ℕ} (hMN : M ≤ N) (w : Fin M → Fin 3 → ℤ) :
    ((∑ j, w j 0 : ℤ) : ℝ) ^ 2 ≤ N * ∑ j, wnorm (w j) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ((w j 0 : ℤ) : ℝ))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hw : ∀ j, ((w j 0 : ℤ) : ℝ) ^ 2 ≤ wnorm (w j) ^ 2 := by
    intro j
    rw [wnorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => ((w j i : ℤ) : ℝ) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ 0)
  push_cast
  calc (∑ j, ((w j 0 : ℤ) : ℝ)) ^ 2 ≤ M * ∑ j, ((w j 0 : ℤ) : ℝ) ^ 2 := hcs
    _ ≤ M * ∑ j, wnorm (w j) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hw j) (Nat.cast_nonneg M)
    _ ≤ N * ∑ j, wnorm (w j) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hMN)
          (Finset.sum_nonneg fun j _ => sq_nonneg _)

end BoseSuperfluid
