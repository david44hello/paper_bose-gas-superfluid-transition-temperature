-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Corollary 1.2: the superfluid transition temperatures

From the two halves of Theorem 1.1 (positive `liminf f_s` below `(1 - ε) T_id(ρ)`, `f_s → 0` above
`(1 + ε) T_id(ρ)`) and the a priori bound `0 ≤ f_s ≤ 1`, we squeeze
`(1 - ε) T_id(ρ) ≤ T_s^±(ρ) ≤ (1 + ε) T_id(ρ)` for all small `ρ > 0`, and let `ε → 0`.

Auxiliary facts: `ζ(3/2) > 0`, hence `T_id(ρ) > 0` for `ρ > 0`, and the thermodynamic-limit
filter is nontrivial for `ρ > 0` (it contains the sequence `N ↦ (N, (N/ρ)^{1/3})`).
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

/-- `ζ(3/2) > 0`: the series has nonnegative terms, first term `1`, and converges. -/
theorem h5_zeta32_pos : 0 < zeta32 := by
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow.mpr (show (-(3 / 2 : ℝ)) < -1 by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    simpa [Nat.cast_add, Nat.cast_one] using h'
  unfold zeta32
  exact hsum.tsum_pos (fun k => by positivity) 0 (by positivity)

/-- `T_id(ρ) > 0` for `ρ > 0`. -/
theorem h5_Tid_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < Tid ρ := by
  unfold Tid
  exact mul_pos (mul_pos (by norm_num) pi_pos) (rpow_pos_of_pos (div_pos hρ h5_zeta32_pos) _)

/-- The thermodynamic limit at density `ρ > 0` is a nontrivial filter. -/
theorem h5_thermoLimit_neBot {ρ : ℝ} (hρ : 0 < ρ) : (thermoLimit ρ).NeBot := by
  let u : ℕ → ℕ × ℝ := fun N => (N, ((N : ℝ) / ρ) ^ ((1 : ℝ) / 3))
  have hu : Tendsto u atTop (thermoLimit ρ) := by
    unfold thermoLimit
    rw [tendsto_comap_iff]
    show Tendsto (fun N : ℕ => (((N : ℝ) / ρ) ^ ((1 : ℝ) / 3),
      (N : ℝ) / (((N : ℝ) / ρ) ^ ((1 : ℝ) / 3)) ^ 3)) atTop (atTop ×ˢ 𝓝 ρ)
    refine Tendsto.prodMk ?_ ?_
    · exact (tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const hρ)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hx : 0 ≤ (N : ℝ) / ρ := by positivity
      have hN' : (N : ℝ) ≠ 0 := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      norm_num
      field_simp
  exact hu.neBot

/-- For each `ε ∈ (0, 1)`, both transition temperatures lie in
`[(1 - ε) T_id(ρ), (1 + ε) T_id(ρ)]` for all small `ρ > 0`. -/
theorem h5_bounds (fs : ℕ → ℝ → ℝ → ℝ)
    (hbd : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 ≤ fs p.1 p.2 T ∧ fs p.1 p.2 T ≤ 1)
    (ha : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T →
      T ≤ (1 - ε) * Tid ρ → 0 < liminf (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ))
    (hb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      Tendsto (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ) (𝓝 0))
    (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0,
      ((1 - ε) * Tid ρ ≤ TsMinus fs ρ ∧ TsMinus fs ρ ≤ (1 + ε) * Tid ρ) ∧
      ((1 - ε) * Tid ρ ≤ TsPlus fs ρ ∧ TsPlus fs ρ ≤ (1 + ε) * Tid ρ) := by
  obtain ⟨ρa, hρa, hA⟩ := ha ε hε
  obtain ⟨ρb, hρb, hB⟩ := hb ε hε
  obtain ⟨ρm, hρm, hBd⟩ := hbd
  refine ⟨min (min ρa ρb) ρm, lt_min (lt_min hρa hρb) hρm, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hρab : ρ < min ρa ρb := hρ.2.trans_le (min_le_left _ _)
  have hliminf := hA ρ ⟨hρ.1, hρab.trans_le (min_le_left _ _)⟩
  have hzero := hB ρ ⟨hρ.1, hρab.trans_le (min_le_right _ _)⟩
  have := h5_thermoLimit_neBot hρ0
  have hlow : 0 < (1 - ε) * Tid ρ := mul_pos (by linarith [hε.2]) (h5_Tid_pos hρ0)
  -- the defining sets of `T_s^-` and `T_s^+`
  set A : Set ℝ := {T₀ : ℝ | 0 < T₀ ∧
    ∀ T ∈ Set.Ioc 0 T₀, 0 < liminf (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ)}
  set B : Set ℝ := {T : ℝ | 0 < T ∧
    0 < limsup (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ)}
  have hmemA : (1 - ε) * Tid ρ ∈ A := ⟨hlow, fun T hT => hliminf T hT.1 hT.2⟩
  have hupA : ∀ T₀ ∈ A, T₀ ≤ (1 + ε) * Tid ρ := by
    intro T₀ hT₀
    refine le_of_not_gt fun hlt => ?_
    have h1 := hT₀.2 T₀ ⟨hT₀.1, le_rfl⟩
    rw [(hzero T₀ hlt.le).liminf_eq] at h1
    exact lt_irrefl _ h1
  have hupB : ∀ T ∈ B, T ≤ (1 + ε) * Tid ρ := by
    intro T hT
    refine le_of_not_gt fun hlt => ?_
    have h1 := hT.2
    rw [(hzero T hlt.le).limsup_eq] at h1
    exact lt_irrefl _ h1
  have hmemB : (1 - ε) * Tid ρ ∈ B := by
    refine ⟨hlow, ?_⟩
    have hev := hBd ρ ⟨hρ0, hρ.2.trans_le (min_le_right _ _)⟩ _ hlow
    exact (hliminf _ hlow le_rfl).trans_le
      (liminf_le_limsup (isBoundedUnder_of_eventually_le (hev.mono fun _ hp => hp.2))
        (isBoundedUnder_of_eventually_ge (hev.mono fun _ hp => hp.1)))
  have hTsMinus : TsMinus fs ρ = sSup A := rfl
  have hTsPlus : TsPlus fs ρ = sSup B := rfl
  rw [hTsMinus, hTsPlus]
  exact ⟨⟨le_csSup ⟨_, hupA⟩ hmemA, csSup_le ⟨_, hmemA⟩ hupA⟩,
    ⟨le_csSup ⟨_, hupB⟩ hmemB, csSup_le ⟨_, hmemB⟩ hupB⟩⟩

/-- If `(1 - ε) T_id(ρ) ≤ g(ρ) ≤ (1 + ε) T_id(ρ)` for all small `ρ > 0`, for every `ε ∈ (0, 1)`,
then `g(ρ) / T_id(ρ) → 1` as `ρ ↓ 0`. -/
theorem h5_tendsto_ratio (g : ℝ → ℝ)
    (h : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0,
      (1 - ε) * Tid ρ ≤ g ρ ∧ g ρ ≤ (1 + ε) * Tid ρ) :
    Tendsto (fun ρ => g ρ / Tid ρ) (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hε0 : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
  have hε1 : min (δ / 2) (1 / 2 : ℝ) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεδ : min (δ / 2) (1 / 2 : ℝ) < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ρ0, hρ0, hbnd⟩ := h _ ⟨hε0, hε1⟩
  filter_upwards [Ioo_mem_nhdsGT hρ0] with ρ hρ
  have hT := h5_Tid_pos hρ.1
  obtain ⟨h1, h2⟩ := hbnd ρ hρ
  have hlo : 1 - min (δ / 2) (1 / 2 : ℝ) ≤ g ρ / Tid ρ := (le_div_iff₀ hT).mpr h1
  have hhi : g ρ / Tid ρ ≤ 1 + min (δ / 2) (1 / 2 : ℝ) := (div_le_iff₀ hT).mpr h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Corollary 1.2: `T_s^-(ρ) / T_id(ρ) → 1` and `T_s^+(ρ) / T_id(ρ) → 1` as `ρ ↓ 0`. -/
theorem cor_1_2_proof (fs : ℕ → ℝ → ℝ → ℝ)
    (hbd : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 ≤ fs p.1 p.2 T ∧ fs p.1 p.2 T ≤ 1)
    (ha : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T →
      T ≤ (1 - ε) * Tid ρ → 0 < liminf (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ))
    (hb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      Tendsto (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ) (𝓝 0)) :
    Tendsto (fun ρ => TsMinus fs ρ / Tid ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ => TsPlus fs ρ / Tid ρ) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨h5_tendsto_ratio _ fun ε hε => ?_, h5_tendsto_ratio _ fun ε hε => ?_⟩
  · obtain ⟨ρ0, hρ0, hbnd⟩ := h5_bounds fs hbd ha hb ε hε
    exact ⟨ρ0, hρ0, fun ρ hρ => (hbnd ρ hρ).1⟩
  · obtain ⟨ρ0, hρ0, hbnd⟩ := h5_bounds fs hbd ha hb ε hε
    exact ⟨ρ0, hρ0, fun ρ hρ => (hbnd ρ hρ).2⟩

end BoseSuperfluid
