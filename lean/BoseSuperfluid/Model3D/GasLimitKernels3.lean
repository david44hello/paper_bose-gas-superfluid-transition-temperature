-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.Trotter3
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 3D kernels of the gas between zero and the free kernel

Adapted to 3D from `BoseGas2D.Gas.GasLimitKernels`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseSuperfluid.Model3D.Limit

theorem measurable_torusNorm3 (L : ℝ) : Measurable (torusNorm3 L) := by
  unfold torusNorm3
  exact Measurable.iInf fun u => continuous_norm.measurable.comp (measurable_id.add_const _)

section Energy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurable_energy3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable (energy3 (ι := ι) v L m) := by
  unfold energy3
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_) _
  split_ifs
  · exact measurable_const
  · exact ((hv.comp ((measurable_torusNorm3 L).comp (by fun_prop))).min
      measurable_const).ennreal_toReal

theorem energy3_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Space3) :
    0 ≤ energy3 v L m X := by
  unfold energy3
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

theorem energy3_mono (v : ℝ → ℝ≥0∞) (L : ℝ) {m m' : ℕ} (hm : m ≤ m') (X : ι → Space3) :
    energy3 v L m X ≤ energy3 v L m' X := by
  unfold energy3
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  split_ifs
  · exact le_rfl
  · refine ENNReal.toReal_mono
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m') (min_le_right _ _)) ?_
    exact min_le_min le_rfl (by exact_mod_cast hm)

theorem exists_energy3_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) :
    ∃ B : ℝ, ∀ X : ι → Space3, |energy3 v L m X| ≤ B := by
  refine ⟨2⁻¹ * ∑ _i : ι, ∑ _k : ι, (m : ℝ), fun X => ?_⟩
  rw [abs_of_nonneg (energy3_nonneg v L m X)]
  unfold energy3
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
    (by norm_num)
  split_ifs
  · exact Nat.cast_nonneg m
  · refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
    simp

end Energy

/-- Measurable 3D kernels between zero and the free kernel. -/
structure IsDominated3 {ι : Type*} [Fintype ι] (t : ℝ) (K : (ι → Space3) → (ι → Space3) → ℝ) :
    Prop where
  measurable : Measurable (Function.uncurry K)
  nonneg : ∀ X Y, 0 ≤ K X Y
  le : ∀ X Y, K X Y ≤ freeKernel3 t X Y

variable {ι : Type*} [Fintype ι]

theorem IsDominated3.of_tendsto {t : ℝ} {K : ℕ → (ι → Space3) → (ι → Space3) → ℝ}
    {K' : (ι → Space3) → (ι → Space3) → ℝ} (hK : ∀ k, IsDominated3 t (K k))
    (hlim : ∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) : IsDominated3 t K' where
  measurable := measurable_of_tendsto_metrizable (fun k => (hK k).measurable)
    (tendsto_pi_nhds.2 fun p => hlim p.1 p.2)
  nonneg X Y := ge_of_tendsto' (hlim X Y) fun k => (hK k).nonneg X Y
  le X Y := le_of_tendsto' (hlim X Y) fun k => (hK k).le X Y

variable [DecidableEq ι]

theorem isDominated3_gridKernel3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m j : ℕ) : IsDominated3 t (gridKernel3 (energy3 (ι := ι) v L m) (t / (j + 1)) j) where
  measurable := Trotter.measurable_grid (measurable_energy3 hv L m) _ j
  nonneg X Y := (gridKernel3_nonneg_le (measurable_energy3 hv L m) (energy3_nonneg v L m) ht j X Y).1
  le X Y := (gridKernel3_nonneg_le (measurable_energy3 hv L m) (energy3_nonneg v L m) ht j X Y).2

theorem tendsto_gridKernel3_energy3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) (X Y : ι → Space3) :
    Tendsto (fun j : ℕ => gridKernel3 (energy3 v L m) (t / (j + 1)) j X Y) atTop
      (𝓝 (boundedKernel3 (energy3 v L m) t X Y)) := by
  obtain ⟨B, hB⟩ := exists_energy3_le (ι := ι) v L m
  exact tendsto_gridKernel3 (measurable_energy3 hv L m) hB ht X Y

theorem isDominated3_boundedKernel3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : IsDominated3 t (boundedKernel3 (energy3 (ι := ι) v L m) t) :=
  IsDominated3.of_tendsto (fun j => isDominated3_gridKernel3 hv L ht m j)
    (tendsto_gridKernel3_energy3 hv L ht m)

theorem antitone_boundedKernel3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Space3) : Antitone fun m : ℕ => boundedKernel3 (energy3 v L m) t X Y := by
  intro m m' hm
  refine le_of_tendsto_of_tendsto' (tendsto_gridKernel3_energy3 hv L ht m' X Y)
    (tendsto_gridKernel3_energy3 hv L ht m X Y) fun j => ?_
  exact gridKernel3_anti (measurable_energy3 hv L m) (measurable_energy3 hv L m')
    (energy3_nonneg v L m) (energy3_mono v L hm) ht j X Y

theorem tendsto_boundedKernel3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    (X Y : ι → Space3) : Tendsto (fun m : ℕ => boundedKernel3 (energy3 v L m) t X Y) atTop
      (𝓝 (planeKernel3 v L t X Y)) := by
  refine tendsto_atTop_ciInf (antitone_boundedKernel3 hv L ht X Y) ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact (isDominated3_boundedKernel3 hv L ht m).nonneg X Y

theorem isDominated3_planeKernel3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t) :
    IsDominated3 t (planeKernel3 (ι := ι) v L t) :=
  IsDominated3.of_tendsto (fun m => isDominated3_boundedKernel3 hv L ht m)
    (tendsto_boundedKernel3 hv L ht)

/-- An inequality that holds on the time grid with an even number of steps passes to the kernel of
the 3D gas, when it is continuous under dominated convergence of the kernels. -/
theorem nonneg_of_grid3 {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {t : ℝ} (ht : 0 < t)
    {F : ((ι → Space3) → (ι → Space3) → ℝ) → ℝ}
    (hF : ∀ (K : ℕ → (ι → Space3) → (ι → Space3) → ℝ) (K' : (ι → Space3) → (ι → Space3) → ℝ),
      (∀ k, IsDominated3 t (K k)) → (∀ X Y, Tendsto (fun k => K k X Y) atTop (𝓝 (K' X Y))) →
        Tendsto (fun k => F (K k)) atTop (𝓝 (F K')))
    (h : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      0 ≤ F (gridKernel3 (energy3 v L m) (t / (j + 1)) j)) : 0 ≤ F (planeKernel3 v L t) := by
  refine ge_of_tendsto' (hF _ _ (fun m => isDominated3_boundedKernel3 hv L ht m)
    (tendsto_boundedKernel3 hv L ht)) fun m => ?_
  have hodd : Tendsto (fun r : ℕ => 2 * r + 1) atTop atTop :=
    tendsto_atTop_mono (fun r => by simp only [id]; omega) tendsto_id
  refine ge_of_tendsto' (hF (fun r => gridKernel3 (energy3 v L m) (t / ((2 * r + 1 : ℕ) + 1))
    (2 * r + 1)) _ (fun r => isDominated3_gridKernel3 hv L ht m (2 * r + 1))
    fun X Y => (tendsto_gridKernel3_energy3 hv L ht m X Y).comp hodd) fun r => ?_
  exact h m (2 * r + 1) (r + 1) (by omega) (by omega)

end BoseSuperfluid.Model3D.Limit
