-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.CycleExpansion3D
public import BoseSuperfluid.Subcritical.Theorem11a
public import BoseSuperfluid.Proofs.Corollary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorems on the Concrete 3D Bose Gas Model

Assembles **Theorem 1.1** (`thm_1_1_concrete`) and **Corollary 1.2** (`cor_1_2_concrete`) directly
for the concrete finite-volume superfluid fraction `superfluidFraction3 v L T N` of the
three-dimensional Bose gas on `(ℝ / Lℤ)³`, for both hard spheres and bounded measurable nonnegative
radial finite-range pair potentials with positive s-wave scattering length `a > 0`.

Lemma 2.1, Proposition 3.1, Section 5 `β`-uniformity and cycle expansion, Section 4.1
subsequence extraction, the downstream Section 4 path-space coupling deductions (coarse
Proposition 3.1 transfer, conditional per-level bound (4.7), fine-to-level-1 torus geometry
`I_fine ≤ (61^3 C₂) b₀ I_1`, coupled `𝓕`-marginal equality and `≥ 1/2` incoming winding shift,
two-draw chi-square identity, label-coincidence conditional MGF bound, and quantifier-order
assembly), and the transition-temperature limits of Corollary 1.2 are proved using only Lean's
three standard foundations. Cited external inputs of Liam Price [Pri26] together with the
Section 4 path-space realization interfaces (`SubcriticalBundle`) and untwisted partition-function
positivity (`hZpos` in Corollary 1.2) enter strictly as explicit typed hypotheses
(`PriceSubcriticalInputs`, `PriceSupercriticalPointwise`, `PriceBEC`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseSuperfluid.Model3D

open Subcritical

/-- **Theorem 1.1 (Asymptotically exact superfluid transition temperature)** on the concrete 3D
Bose gas `superfluidFraction3 v L T N`:
Fix an admissible interaction `(v, a)` (type (i) hard spheres of exclusion diameter `a > 0`, or
type (ii) bounded measurable nonnegative radial finite-range pair potential with positive
scattering length `a > 0`) and `ε ∈ (0, 1)`. Assuming the cited results of Liam Price [Pri26]
(`PriceSubcriticalInputs v a` and `PriceSupercriticalRatio v a`), there exists a single density
threshold `ρ₀ > 0` such that for every fixed `0 < ρ < ρ₀`:
- (a) For every fixed `0 < T ≤ (1 - ε) T_id(ρ)`,
  `liminf_{L → ∞, N/L³ → ρ} superfluidFraction3 v L T N > 0`.
- (b) For every fixed `T ≥ (1 + ε) T_id(ρ)`, there exist `C, γ > 0` such that
  `0 ≤ superfluidFraction3 v L T N ≤ C L⁵ e^{-γ L}` eventually along `thermoLimit ρ`,
  and in particular `superfluidFraction3 v L T N → 0`. -/
theorem thm_1_1_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hSub : PriceSubcriticalInputs v a) (hSup : PriceSupercriticalPointwise v a)
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ)) ∧
      (∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
        (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          0 ≤ superfluidFraction3 v p.2 T p.1 ∧
          superfluidFraction3 v p.2 T p.1 ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
        Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0)) := by
  obtain ⟨ρ₁, hρ₁, hA⟩ := thm_1_1_a_concrete v a hv hSub ε hε
  obtain ⟨ρ₂, hρ₂, hB⟩ := thm_1_1_b_concrete v a hv hSup ε hε
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ =>
    ⟨hA ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩,
     hB ρ ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩⟩⟩

/-- **Corollary 1.2 (Asymptotic critical temperature and coincidence with BEC)** on the concrete
3D Bose gas `superfluidFraction3 v L T N`:
1. `T_s^-(ρ) / T_id(ρ) → 1` and `T_s^+(ρ) / T_id(ρ) → 1` as `ρ ↓ 0`, assuming `PriceSubcriticalInputs`,
   `PriceSupercriticalRatio`, and positivity of the untwisted canonical partition function
   `(partitionFunction3 v L T N 0).re > 0` for large systems below some packing density `ρ_max > 0`.
2. Given `PriceBEC HasBEC` (`[Pri26, Corollary 2]`), for every `ε ∈ (0, 1)` and all sufficiently
   small `ρ > 0`, the gas simultaneously exhibits positive superfluid fraction and BEC for all
   `0 < T ≤ (1 - ε) T_id(ρ)`, and neither superfluidity nor BEC for all `T ≥ (1 + ε) T_id(ρ)`. -/
theorem cor_1_2_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hZpos : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 < (partitionFunction3 v p.2 T p.1 0).re)
    (hSub : PriceSubcriticalInputs v a) (hSup : PriceSupercriticalPointwise v a)
    (HasBEC : ℝ → ℝ → Prop) (hBEC : PriceBEC HasBEC) :
    (Tendsto (fun ρ => TsMinus (fun N L T => superfluidFraction3 v L T N) ρ / Tid ρ)
        (𝓝[>] 0) (𝓝 1) ∧
     Tendsto (fun ρ => TsPlus (fun N L T => superfluidFraction3 v L T N) ρ / Tid ρ)
        (𝓝[>] 0) (𝓝 1)) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
      (∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) ∧
        HasBEC ρ T) ∧
      (∀ T : ℝ, (1 + ε) * Tid ρ ≤ T →
        Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0) ∧
        ¬ HasBEC ρ T)) := by
  have hvm : Measurable v := IsAdmissibleInteraction.measurable hv
  have hbd : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        0 ≤ superfluidFraction3 v p.2 T p.1 ∧ superfluidFraction3 v p.2 T p.1 ≤ 1 := by
    obtain ⟨ρmax, hρmax, hZ⟩ := hZpos
    refine ⟨ρmax, hρmax, fun ρ hρ T hT => ?_⟩
    filter_upwards [hZ ρ hρ T hT, eventually_positive_system hρ.1] with p hp hpos
    exact superfluidFraction3_bounds hvm hpos.2 hT hρ.1 hpos.1 hp
  have ha : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T →
      T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) :=
    fun ε hε => thm_1_1_a_concrete v a hv hSub ε hε
  have hb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      Tendsto (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) (𝓝 0) := by
    intro ε hε
    obtain ⟨ρ0, hρ0, h⟩ := thm_1_1_b_concrete v a hv hSup ε hε
    exact ⟨ρ0, hρ0, fun ρ hρ T hT => (h ρ hρ T hT).2⟩
  refine ⟨cor_1_2_proof (fun N L T => superfluidFraction3 v L T N) hbd ha hb, ?_⟩
  intro ε hε
  obtain ⟨ρ₁, hρ₁, h1⟩ := thm_1_1_concrete v a hv hSub hSup ε hε
  obtain ⟨ρ₂, hρ₂, h2⟩ := hBEC ε hε
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ => ⟨fun T hT0 hTsub => ?_, fun T hTsup => ?_⟩⟩
  · exact ⟨(h1 ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩).1 T hT0 hTsub,
           (h2 ρ ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩).1 T hT0 hTsub⟩
  · exact ⟨((h1 ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩).2 T hTsup).2,
           (h2 ρ ⟨hρ.1, hρ.2.trans_le (min_le_right _ _)⟩).2 T hTsup⟩

end BoseSuperfluid.Model3D
