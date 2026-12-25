-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.GasLimitTrace3
import BoseSuperfluid.Model3D.GasLimitDeriv3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 3D partition function and superfluid fraction as sums over permutations and shifts

Adapted to 3D from `BoseGas2D.Gas.GasLimitGrid` and `BoseGas2D.Gas.GasLimitPartition`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseSuperfluid.Model3D.Limit

/-- Lebesgue measure on configurations of `n` particles in the 3D box `[0, L)³`. -/
def cellVol3 (L : ℝ) (n : ℕ) : Measure (Fin n → Space3) :=
  volume.restrict {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L}

theorem norm_le_of_mem_cell3 {L : ℝ} (hL : 0 < L) {x : Space3} (hx : x ∈ cell3 L) : ‖x‖ ≤ 2 * L := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem measurableSet_cells3 (L : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Space3 | ∀ i, X i ∈ cell3 L} := by
  have hcell : MeasurableSet (cell3 L) := by
    unfold cell3
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => hcell.preimage (measurable_pi_apply i)

theorem isFiniteMeasure_cellVol3 {L : ℝ} (hL : 0 < L) (n : ℕ) : IsFiniteMeasure (cellVol3 L n) := by
  refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → Space3)) (r := 2 * L)).subset fun X hX => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => norm_le_of_mem_cell3 hL (hX i)

theorem ae_cellVol3 (L : ℝ) (n : ℕ) : ∀ᵐ X ∂cellVol3 L n, ∀ i, X i ∈ cell3 L :=
  ae_restrict_mem (measurableSet_cells3 L n)

/-- Closed 3D configurations: endpoints are a permutation of starting points. -/
theorem isFrame3_closed {L : ℝ} (hL : 0 < L) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsFrame3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) (2 * L + 2 * L) where
  left := measurable_id
  right := measurable_pi_iff.2 fun i => measurable_pi_apply (σ i)
  dist_le := by
    filter_upwards [ae_cellVol3 L n] with X hX i
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_of_mem_cell3 hL (hX (σ i))) (norm_le_of_mem_cell3 hL (hX i)))

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The sum of traces over all permutations and 3D lattice shifts, with weight `wt`. -/
def shiftSum3 (μ : Measure Ω) (P : Ω → Fin n → Space3)
    (Q : Equiv.Perm (Fin n) → Ω → Fin n → Space3) (L : ℝ) (wt : (Fin n → Fin 3 → ℤ) → ℝ)
    (K : (Fin n → Space3) → (Fin n → Space3) → ℝ) : ℝ :=
  ∑ σ, ∑' u, wt u * shiftTrace3 μ P (Q σ) L K u

section General

variable {μ : Measure Ω} {P : Ω → Fin n → Space3}
  {Q : Equiv.Perm (Fin n) → Ω → Fin n → Space3} {D L t : ℝ}
  {K : (Fin n → Space3) → (Fin n → Space3) → ℝ} {wt : (Fin n → Fin 3 → ℤ) → ℝ}

theorem shiftSum3_nonneg (hK : IsDominated3 t K) (hwt0 : ∀ u, 0 ≤ wt u) :
    0 ≤ shiftSum3 μ P Q L wt K :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun u => mul_nonneg (hwt0 u) (shiftTrace3_nonneg hK u)

variable [IsFiniteMeasure μ]

theorem tendsto_shiftSum3 (hF : ∀ σ, IsFrame3 μ P (Q σ) D) (hL : 0 < L) (ht : 0 < t)
    (hwt : IsWeight3 wt) {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ}
    (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => shiftSum3 μ P Q L wt (Ks k)) atTop (𝓝 (shiftSum3 μ P Q L wt K)) :=
  tendsto_finsetSum _ fun σ _ => (hF σ).tendsto_tsum hL ht hwt hK hlim

theorem tendsto_shiftSum3_exp (hF : ∀ σ, IsFrame3 μ P (Q σ) D) (hL : 0 < L) (ht : 0 < t) (a : ℝ)
    {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => shiftSum3 μ P Q L (fun u => Real.exp (a * ∑ i, (u i 0 : ℝ))) (Ks k))
      atTop (𝓝 (shiftSum3 μ P Q L (fun u => Real.exp (a * ∑ i, (u i 0 : ℝ))) K)) :=
  tendsto_finsetSum _ fun σ _ => (hF σ).tendsto_tsum_exp hL ht a hK hlim

/-- The traces over all permutations and shifts in `[0, ∞]`. -/
theorem sum_tsum_lintegral3 (hF : ∀ σ, IsFrame3 μ P (Q σ) D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) (hwt : IsWeight3 wt) (hwt0 : ∀ u, 0 ≤ wt u) :
    ∑ σ, ∑' u : Fin n → Fin 3 → ℤ, (∫⁻ ω, ENNReal.ofReal
        (K (P ω) (fun i => Q σ ω i + period3 L (u i))) ∂μ) * ENNReal.ofReal (wt u) =
      ENNReal.ofReal (shiftSum3 μ P Q L wt K) := by
  rw [shiftSum3, ENNReal.ofReal_sum_of_nonneg fun σ _ =>
      tsum_nonneg fun u => mul_nonneg (hwt0 u) (shiftTrace3_nonneg hK u)]
  exact Finset.sum_congr rfl fun σ _ => (hF σ).tsum_lintegral hK hL ht hwt hwt0

end General

theorem inv_factorial_mul_ofReal (n : ℕ) (s : ℝ) :
    ((n ! : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal s = ENNReal.ofReal (((n ! : ℕ) : ℝ)⁻¹ * s) := by
  have hfac : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast n.factorial_pos
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hfac.le), ENNReal.ofReal_inv_of_pos hfac,
    ENNReal.ofReal_natCast]

variable {v : ℝ → ℝ≥0∞} {L t : ℝ}

/-- The sum over permutations and shifts for closed 3D configurations. -/
def closedSum3 (L : ℝ) (n : ℕ) (wt : (Fin n → Fin 3 → ℤ) → ℝ)
    (K : (Fin n → Space3) → (Fin n → Space3) → ℝ) : ℝ :=
  ((n ! : ℕ) : ℝ)⁻¹ * shiftSum3 (cellVol3 L n) (fun X => X) (fun σ X => X ∘ σ) L wt K

theorem closedSum3_nonneg {n : ℕ} {wt : (Fin n → Fin 3 → ℤ) → ℝ}
    {K : (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : IsDominated3 t K) (hwt0 : ∀ u, 0 ≤ wt u) :
    0 ≤ closedSum3 L n wt K :=
  mul_nonneg (by positivity) (shiftSum3_nonneg hK hwt0)

theorem tendsto_closedSum3 {n : ℕ} (hL : 0 < L) (ht : 0 < t) {wt : (Fin n → Fin 3 → ℤ) → ℝ}
    (hwt : IsWeight3 wt) {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ}
    {K : (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => closedSum3 L n wt (Ks k)) atTop (𝓝 (closedSum3 L n wt K)) := by
  have := isFiniteMeasure_cellVol3 hL n
  exact (tendsto_shiftSum3 (isFrame3_closed hL n) hL ht hwt hK hlim).const_mul _

theorem tendsto_closedSum3_exp {n : ℕ} (hL : 0 < L) (ht : 0 < t) (a : ℝ)
    {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ}
    {K : (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => closedSum3 L n (fun u => Real.exp (a * ∑ i, (u i 0 : ℝ))) (Ks k))
      atTop (𝓝 (closedSum3 L n (fun u => Real.exp (a * ∑ i, (u i 0 : ℝ))) K)) := by
  have := isFiniteMeasure_cellVol3 hL n
  exact (tendsto_shiftSum3_exp (isFrame3_closed hL n) hL ht a hK hlim).const_mul _

theorem phase_closed3 (hL : 0 < L) (θ : ℝ) (σ : Equiv.Perm (Fin n)) (X : Fin n → Space3)
    (u : Fin n → Fin 3 → ℤ) :
    (θ * ∑ i, (X i - ((X ∘ σ) i + period3 L (u i))) 0 / L : ℝ) = -(θ * ∑ i, (u i 0 : ℝ)) := by
  have hterm : ∀ i, (X i - ((X ∘ σ) i + period3 L (u i))) 0 / L =
      X i 0 / L - X (σ i) 0 / L - (u i 0 : ℝ) := fun i => by
    simp only [period3, Function.comp_apply, PiLp.sub_apply, PiLp.add_apply]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ fun i => X i 0 / L]
  ring

theorem partitionFunction3_eq (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (θ : ℝ) : partitionFunction3 v L T n θ =
      (((n ! : ℕ) : ℝ)⁻¹ : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
        Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
          (shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L
            (planeKernel3 v L (1 / T)) u : ℂ) := by
  have := isFiniteMeasure_cellVol3 hL n
  unfold partitionFunction3
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (isFrame3_closed hL n σ).integral_gibbsKernel3 hv hL (one_div_pos.2 hT) θ
    (ψ := fun u => -(θ * ∑ i, (u i 0 : ℝ))) fun X u => phase_closed3 hL θ σ X u
  push_cast at h
  exact h

theorem re_partitionFunction3 (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (θ : ℝ) : (partitionFunction3 v L T n θ).re =
      ((n ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
        shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u *
          Real.cos (θ * ∑ i, (u i 0 : ℝ)) := by
  have := isFiniteMeasure_cellVol3 hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin n) hv L ht
  rw [partitionFunction3_eq hv hL hT, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs : Summable fun u : Fin n → Fin 3 → ℤ =>
      Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
        (shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L
          (planeKernel3 v L (1 / T)) u : ℂ) := by
    refine Summable.of_norm (((isFrame3_closed hL n σ).summable_shiftTrace3 hK hL ht).congr
      fun u => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (shiftTrace3_nonneg hK u)]
  rw [Complex.re_tsum hs]
  refine tsum_congr fun u => ?_
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    mul_comm]

theorem partitionFunction3_zero (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    partitionFunction3 v L T n 0 =
      (closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T)) : ℂ) := by
  rw [partitionFunction3_eq hv hL hT, closedSum3, shiftSum3, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun u => by simp

/-- The 3D superfluid fraction equals the second moment of the first-coordinate winding number. -/
theorem superfluidFraction3_eq (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (hpos : 0 < closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T))) :
    superfluidFraction3 v L T n = L ^ 2 * T / (2 * n) *
      (closedSum3 L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) /
        closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T))) := by
  have := isFiniteMeasure_cellVol3 hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated3_planeKernel3 (ι := Fin n) hv L ht
  have hc := fun (σ : Equiv.Perm (Fin n)) => shiftTrace3_nonneg (μ := cellVol3 L n)
    (P := fun X => X) (Q := fun X => X ∘ σ) (L := L) hK
  have hs := fun (σ : Equiv.Perm (Fin n)) => (isFrame3_closed hL n σ).summable_moments hK hL ht
  have hG0 : (partitionFunction3 v L T n 0).re =
      closedSum3 L n (fun _ => 1) (planeKernel3 v L (1 / T)) := by
    rw [partitionFunction3_zero hv hL hT, Complex.ofReal_re]
  have h1 : ∀ θ, HasDerivAt (fun θ => (partitionFunction3 v L T n θ).re) _ θ := fun θ => by
    simp_rw [re_partitionFunction3 hv hL hT]
    exact (HasDerivAt.fun_sum fun σ _ => hasDerivAt_cosSeries (hc σ) (hs σ) θ).const_mul _
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun (σ : Equiv.Perm (Fin n)) _ =>
    hasDerivAt_sinSeries (hc σ) (hs σ) 0).const_mul ((n ! : ℕ) : ℝ)⁻¹
  have h := iteratedDeriv_two_log (T := T) h1 h2 (by simp) (by rw [hG0]; exact hpos)
  unfold superfluidFraction3
  rw [h, hG0]
  have hsecond : ((n ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 3 → ℤ,
      -(shiftTrace3 (cellVol3 L n) (fun X => X) (fun X => X ∘ σ) L (planeKernel3 v L (1 / T)) u *
        (∑ i, (u i 0 : ℝ)) ^ 2 * Real.cos (0 * ∑ i, (u i 0 : ℝ))) =
      -closedSum3 L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel3 v L (1 / T)) := by
    rw [closedSum3, shiftSum3, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← tsum_neg]
    exact tsum_congr fun u => by rw [zero_mul, Real.cos_zero]; ring
  rw [hsecond]
  ring

end BoseSuperfluid.Model3D.Limit
