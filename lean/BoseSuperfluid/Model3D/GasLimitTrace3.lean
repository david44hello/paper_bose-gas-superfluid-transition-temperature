-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.GasLimitSums3
public import BoseSuperfluid.Model3D.GasLimitKernels3
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traces of 3D dominated kernels with shifted end points

Adapted to 3D from `BoseGas2D.Gas.GasLimitTrace`, plus exponential-weight summability and
dominated convergence for Lemma 2.1(ii).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseSuperfluid.Model3D.Limit

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The integral of the 3D kernel `K` between `P` and the shift of `Q` by `L u`. -/
def shiftTrace3 (μ : Measure Ω) (P Q : Ω → Fin n → Space3) (L : ℝ)
    (K : (Fin n → Space3) → (Fin n → Space3) → ℝ) (u : Fin n → Fin 3 → ℤ) : ℝ :=
  ∫ ω, K (P ω) (fun i => Q ω i + period3 L (u i)) ∂μ

/-- Measurable maps to 3D configurations at distance at most `D`. -/
structure IsFrame3 (μ : Measure Ω) (P Q : Ω → Fin n → Space3) (D : ℝ) : Prop where
  left : Measurable P
  right : Measurable Q
  dist_le : ∀ᵐ ω ∂μ, ∀ i, ‖Q ω i - P ω i‖ ≤ D

variable {μ : Measure Ω} [IsFiniteMeasure μ] {P Q : Ω → Fin n → Space3} {D L t : ℝ}
  {K : (Fin n → Space3) → (Fin n → Space3) → ℝ}

omit [IsFiniteMeasure μ] in
theorem IsFrame3.measurable_kernel (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (L : ℝ)
    (u : Fin n → Fin 3 → ℤ) :
    Measurable fun ω => K (P ω) (fun i => Q ω i + period3 L (u i)) := by
  have hpair : Measurable fun ω => (P ω, fun i => Q ω i + period3 L (u i)) :=
    hF.left.prodMk (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp hF.right).add_const _)
  exact hK.measurable.comp hpair

omit [IsFiniteMeasure μ] in
theorem IsFrame3.kernel_le (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (ht : 0 < t) (L : ℝ)
    (u : Fin n → Fin 3 → ℤ) :
    ∀ᵐ ω ∂μ, ‖K (P ω) (fun i => Q ω i + period3 L (u i))‖ ≤ shiftBound3 L t D u := by
  filter_upwards [hF.dist_le] with ω hω
  rw [Real.norm_of_nonneg (hK.nonneg _ _)]
  exact (hK.le _ _).trans (freeKernel3_le_shiftBound3 ht L hω u)

theorem IsFrame3.integrable_kernel (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (ht : 0 < t)
    (L : ℝ) (u : Fin n → Fin 3 → ℤ) :
    Integrable (fun ω => K (P ω) (fun i => Q ω i + period3 L (u i))) μ :=
  Integrable.of_bound (hF.measurable_kernel hK L u).aestronglyMeasurable _ (hF.kernel_le hK ht L u)

omit [IsFiniteMeasure μ] in
theorem shiftTrace3_nonneg (hK : IsDominated3 t K) (u : Fin n → Fin 3 → ℤ) :
    0 ≤ shiftTrace3 μ P Q L K u :=
  integral_nonneg fun _ => hK.nonneg _ _

theorem IsFrame3.shiftTrace3_le (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (ht : 0 < t) (L : ℝ)
    (u : Fin n → Fin 3 → ℤ) :
    shiftTrace3 μ P Q L K u ≤ shiftBound3 L t D u * μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (hF.kernel_le hK ht L u)
  exact (le_abs_self _).trans h

/-- Polynomial shift weights dominated by `C * windFactor3`. -/
def IsWeight3 (wt : (Fin n → Fin 3 → ℤ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |wt u| ≤ C * windFactor3 u

theorem isWeight3_one : IsWeight3 fun _ : Fin n → Fin 3 → ℤ => (1 : ℝ) :=
  ⟨1, zero_le_one, fun u => by simpa using one_le_windFactor3 u⟩

theorem isWeight3_sq : IsWeight3 fun u : Fin n → Fin 3 → ℤ => (∑ i, (u i 0 : ℝ)) ^ 2 :=
  ⟨n, Nat.cast_nonneg n, fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sum_le_windFactor3 u⟩

theorem IsFrame3.norm_weight_mul_le (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (ht : 0 < t)
    {wt : (Fin n → Fin 3 → ℤ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hwt : ∀ u, |wt u| ≤ C * windFactor3 u)
    (u : Fin n → Fin 3 → ℤ) :
    ‖wt u * shiftTrace3 μ P Q L K u‖ ≤
      C * μ.real univ * (windFactor3 u * shiftBound3 L t D u) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (shiftTrace3_nonneg hK u)]
  calc |wt u| * shiftTrace3 μ P Q L K u
      ≤ C * windFactor3 u * (shiftBound3 L t D u * μ.real univ) :=
        mul_le_mul (hwt u) (hF.shiftTrace3_le hK ht L u) (shiftTrace3_nonneg hK u)
          (mul_nonneg hC (windFactor3_nonneg u))
    _ = _ := by ring

theorem IsFrame3.summable_weight (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) {wt : (Fin n → Fin 3 → ℤ) → ℝ} (hwt : IsWeight3 wt) :
    Summable fun u => wt u * shiftTrace3 μ P Q L K u := by
  obtain ⟨C, hC, hle⟩ := hwt
  exact Summable.of_norm_bounded
    ((summable_windFactor3_mul_shiftBound3 hL ht D n).mul_left (C * μ.real univ))
    (hF.norm_weight_mul_le hK ht hC hle)

theorem IsFrame3.summable_exp_weight (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) (a : ℝ) :
    Summable fun u : Fin n → Fin 3 → ℤ =>
      Real.exp (a * ∑ i, (u i 0 : ℝ)) * shiftTrace3 μ P Q L K u := by
  refine Summable.of_nonneg_of_le (fun u => mul_nonneg (Real.exp_pos _).le (shiftTrace3_nonneg hK u))
    (fun u => ?_) ((summable_exp_mul_shiftBound3 hL ht D a n).mul_left (μ.real univ))
  have h := mul_le_mul_of_nonneg_left (hF.shiftTrace3_le hK ht L u)
    (Real.exp_pos (a * ∑ i, (u i 0 : ℝ))).le
  linarith

theorem IsFrame3.summable_shiftTrace3 (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) : Summable (shiftTrace3 μ P Q L K) := by
  simpa using hF.summable_weight hK hL ht isWeight3_one

theorem IsFrame3.summable_moments (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) :
    Summable fun u => shiftTrace3 μ P Q L K u * (1 + (∑ i, (u i 0 : ℝ)) ^ 2) := by
  refine ((hF.summable_weight hK hL ht isWeight3_one).add
    (hF.summable_weight hK hL ht isWeight3_sq)).congr fun u => ?_
  ring

/-- Dominated convergence for the sums over all shifts. -/
theorem IsFrame3.tendsto_tsum (hF : IsFrame3 μ P Q D) (hL : 0 < L) (ht : 0 < t)
    {wt : (Fin n → Fin 3 → ℤ) → ℝ} (hwt : IsWeight3 wt)
    {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => ∑' u, wt u * shiftTrace3 μ P Q L (Ks k) u) atTop
      (𝓝 (∑' u, wt u * shiftTrace3 μ P Q L K u)) := by
  obtain ⟨C, hC, hle⟩ := hwt
  refine tendsto_tsum_of_dominated_convergence
    ((summable_windFactor3_mul_shiftBound3 hL ht D n).mul_left (C * μ.real univ)) (fun u => ?_)
    (Eventually.of_forall fun k => hF.norm_weight_mul_le (hK k) ht hC hle)
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (fun _ => shiftBound3 L t D u) (fun k => (hF.measurable_kernel (hK k) L u).aestronglyMeasurable)
    (integrable_const _) (fun k => hF.kernel_le (hK k) ht L u)
    (Eventually.of_forall fun ω => hlim _ _))

/-- Dominated convergence for exponentially weighted shift sums. -/
theorem IsFrame3.tendsto_tsum_exp (hF : IsFrame3 μ P Q D) (hL : 0 < L) (ht : 0 < t) (a : ℝ)
    {Ks : ℕ → (Fin n → Space3) → (Fin n → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => ∑' u, Real.exp (a * ∑ i, (u i 0 : ℝ)) * shiftTrace3 μ P Q L (Ks k) u) atTop
      (𝓝 (∑' u, Real.exp (a * ∑ i, (u i 0 : ℝ)) * shiftTrace3 μ P Q L K u)) := by
  refine tendsto_tsum_of_dominated_convergence
    ((summable_exp_mul_shiftBound3 hL ht D a n).mul_left (μ.real univ)) (fun u => ?_)
    (Eventually.of_forall fun k u => ?_)
  · refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (fun _ => shiftBound3 L t D u) (fun k => (hF.measurable_kernel (hK k) L u).aestronglyMeasurable)
      (integrable_const _) (fun k => hF.kernel_le (hK k) ht L u)
      (Eventually.of_forall fun ω => hlim _ _))
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (shiftTrace3_nonneg (hK k) u))]
    have h := mul_le_mul_of_nonneg_left (hF.shiftTrace3_le (hK k) ht L u)
      (Real.exp_pos (a * ∑ i, (u i 0 : ℝ))).le
    linarith

/-- The traces over all shifts in `[0,∞]`. -/
theorem IsFrame3.tsum_lintegral (hF : IsFrame3 μ P Q D) (hK : IsDominated3 t K) (hL : 0 < L)
    (ht : 0 < t) {wt : (Fin n → Fin 3 → ℤ) → ℝ} (hwt : IsWeight3 wt) (hwt0 : ∀ u, 0 ≤ wt u) :
    ∑' u : Fin n → Fin 3 → ℤ, (∫⁻ ω, ENNReal.ofReal
        (K (P ω) (fun i => Q ω i + period3 L (u i))) ∂μ) * ENNReal.ofReal (wt u) =
      ENNReal.ofReal (∑' u, wt u * shiftTrace3 μ P Q L K u) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hwt0 u) (shiftTrace3_nonneg hK u))
    (hF.summable_weight hK hL ht hwt)]
  refine tsum_congr fun u => ?_
  rw [ENNReal.ofReal_mul (hwt0 u), mul_comm, shiftTrace3,
    ofReal_integral_eq_lintegral_ofReal (hF.integrable_kernel hK ht L u)
      (Eventually.of_forall fun ω => hK.nonneg _ _)]

/-- The integral of the 3D twisted torus kernel is a sum over all lattice shifts. -/
theorem IsFrame3.integral_gibbsKernel3 (hF : IsFrame3 μ P Q D) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hL : 0 < L) (ht : 0 < t) (θ : ℝ) {ψ : (Fin n → Fin 3 → ℤ) → ℝ}
    (hψ : ∀ ω u, (θ * ∑ i, (P ω i - (Q ω i + period3 L (u i))) 0 / L : ℝ) = ψ u) :
    ∫ ω, gibbsKernel3 v L t θ (P ω) (Q ω) ∂μ =
      ∑' u, Complex.exp (Complex.I * (ψ u : ℝ)) *
        (shiftTrace3 μ P Q L (planeKernel3 v L t) u : ℂ) := by
  have hK : IsDominated3 t (planeKernel3 (ι := Fin n) v L t) := isDominated3_planeKernel3 hv L ht
  have hnorm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  unfold gibbsKernel3
  simp_rw [hψ]
  rw [← integral_tsum_of_summable_integral_norm]
  · refine tsum_congr fun u => ?_
    rw [integral_const_mul, shiftTrace3, integral_complex_ofReal]
  · exact fun u => (hF.integrable_kernel hK ht L u).ofReal.const_mul _
  · refine (hF.summable_shiftTrace3 hK hL ht).congr fun u => ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, hnorm, one_mul, Complex.norm_real]
    exact (Real.norm_of_nonneg (hK.nonneg _ _)).symm

end BoseSuperfluid.Model3D.Limit
