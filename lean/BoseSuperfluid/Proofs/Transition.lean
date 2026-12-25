-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import BoseSuperfluid.Proofs.Curvature
public import BoseSuperfluid.Proofs.Variance
public import BoseSuperfluid.Proofs.Corollary
public import BoseSuperfluid.Proofs.Series
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Thermodynamic bounds from finite-volume winding data -/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

theorem length_tends_to_top (ρ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => p.2) (thermoLimit ρ) atTop :=
  (show Tendsto (fun p : ℕ × ℝ => (p.2, (p.1 : ℝ) / p.2 ^ 3)) (thermoLimit ρ)
    (atTop ×ˢ 𝓝 ρ) from tendsto_comap).fst

theorem density_tends_to_target (ρ : ℝ) :
    Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ) / p.2 ^ 3) (thermoLimit ρ) (𝓝 ρ) :=
  (show Tendsto (fun p : ℕ × ℝ => (p.2, (p.1 : ℝ) / p.2 ^ 3)) (thermoLimit ρ)
    (atTop ×ˢ 𝓝 ρ) from tendsto_comap).snd

theorem eventually_positive_system {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 < p.1 ∧ 0 < p.2 := by
  filter_upwards [(length_tends_to_top ρ).eventually (eventually_gt_atTop 0),
    (density_tends_to_target ρ).eventually_const_lt hρ] with p hL hN
  refine ⟨?_, hL⟩
  have : 0 < (p.1 : ℝ) := by
    simpa only [zero_mul] using (lt_div_iff₀ (pow_pos hL 3)).mp hN
  exact_mod_cast this

theorem scale_relation {ρ T L : ℝ} (hρ : 0 < ρ) (hT : 0 < T) :
    T * L ^ 2 = boxS ρ L ^ 2 / (cConst * betaR ρ T) := by
  have hpow : (ρ ^ ((1 : ℝ) / 3)) ^ 2 = ρ ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_mul_natCast hρ.le]
    norm_num
  unfold boxS cConst betaR
  rw [mul_pow, hpow]
  have hπ := Real.pi_pos
  have hρ' := Real.rpow_pos_of_pos hρ ((2 : ℝ) / 3)
  field_simp

theorem volume_per_particle {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun p : ℕ × ℝ => boxS ρ p.2 ^ 3 / p.1) (thermoLimit ρ) (𝓝 1) := by
  have hpow : (ρ ^ ((1 : ℝ) / 3)) ^ 3 = ρ := by
    rw [← Real.rpow_mul_natCast hρ.le]
    norm_num
  have h := (tendsto_const_nhds (x := ρ)).div (density_tends_to_target ρ) hρ.ne'
  rw [div_self hρ.ne'] at h
  refine h.congr' (Eventually.of_forall fun p => ?_)
  change ρ / ((p.1 : ℝ) / p.2 ^ 3) = boxS ρ p.2 ^ 3 / p.1
  rw [boxS, mul_pow, hpow, div_div_eq_mul_div, mul_comm ρ]

theorem cConst_pos : 0 < cConst := by unfold cConst; positivity

theorem betaR_pos {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 < T) : 0 < betaR ρ T := by
  unfold betaR
  positivity

/-- Uniform comparison with the rescaled volume per particle. -/
theorem finite_subcritical {ρ T L C0 κ n : ℝ} {N : ℕ} {Z : ℝ → ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hL : 0 < L) (hN : 0 < N) (hC0 : 0 < C0)
    (hκ : 0 < κ) (hn : κ * boxS ρ L ≤ n)
    (hin : SubcriticalInputs Z N (boxS ρ L) cConst (betaR ρ T) C0 n) :
    κ / (32 * cConst * betaR ρ T * C0) * (boxS ρ L ^ 3 / N) ≤ superfluidFraction Z N L T ∧
      superfluidFraction Z N L T ≤ 1 := by
  obtain ⟨Ω, m₀, m, μ, W, w0, X, Y, L0, L1, hprob, hm, hW, hZ0, hZ, hint, hmgf,
    hdec, hw0m, hw0, hX, hY, huncorr, hL0, hL1, hchi0, hchi1, hmarg, hshift⟩ := hin
  have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
  have hβ := betaR_pos hρ hT
  have hc := cConst_pos
  have hcond := (lemma_4_1_proof hm μ W w0 X Y hw0 hw0m hX hY hdec huncorr).2.2
  have hchi := thm_1_1_a_step_proof hm μ X L0 L1 hX hL0 hL1 C0 n hC0
    ((mul_pos hκ hS).trans_le hn) hchi0 hchi1 hmarg hshift
  obtain ⟨_, hfs, _, hle⟩ := @lemma_2_1_iii_proof Ω m₀ μ hprob W hW N hN L T _ _ _ hL hT hS hc hβ
    (scale_relation hρ hT) Z hZ0 hZ hint hmgf
  refine ⟨?_, hle⟩
  rw [hfs]
  have hvar := (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ 16 * C0)).trans
    (hchi.trans hcond)
  calc
    _ = boxS ρ L ^ 2 * (κ * boxS ρ L / (16 * C0)) / (2 * cConst * betaR ρ T * N) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (sq_nonneg _))
      (by positivity)

theorem thm_1_1_a_proof (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (h : ∃ C0 > 0, ∃ κ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, ∃ n : ℝ, κ * boxS ρ p.2 ≤ n ∧
      SubcriticalInputs (Zfun p.1 p.2 T) p.1 (boxS ρ p.2) cConst (betaR ρ T) C0 n) :
    0 < liminf (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T)
      (thermoLimit ρ) := by
  obtain ⟨C0, hC0, κ, hκ, h⟩ := h
  have : (thermoLimit ρ).NeBot := h5_thermoLimit_neBot hρ
  let K := κ / (32 * cConst * betaR ρ T * C0)
  have hK : 0 < K := by
    have hc := cConst_pos
    have hβ := betaR_pos hρ hT
    unfold K
    positivity
  have hlim : Tendsto (fun p : ℕ × ℝ => K * (boxS ρ p.2 ^ 3 / p.1)) (thermoLimit ρ) (𝓝 K) :=
    by simpa only [mul_one] using (volume_per_particle hρ).const_mul K
  let f := fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T
  have hbounds : ∀ᶠ p in thermoLimit ρ, K * (boxS ρ p.2 ^ 3 / p.1) ≤ f p ∧ f p ≤ 1 := by
    filter_upwards [h, eventually_positive_system hρ] with p hp hpos
    obtain ⟨n, hn, hin⟩ := hp
    exact finite_subcritical hρ hT hpos.2 hpos.1 hC0 hκ hn hin
  have hub : IsBoundedUnder (· ≤ ·) (thermoLimit ρ) f :=
    isBoundedUnder_of_eventually_le (hbounds.mono fun _ hp => hp.2)
  exact hK.trans_le (hlim.liminf_eq ▸ liminf_le_liminf (hbounds.mono fun _ hp => hp.1)
    hlim.isBoundedUnder_ge hub.isCoboundedUnder_ge)

/-- Each ratio is independent of the winding vector. Factoring the two
scalars before comparing them keeps the same Gaussian sum on both sides. -/
theorem cycle_term_comparison {k : ℕ} {S β r C z : ℝ} (hS : 0 < S) (hβ : 0 < β)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hr : r ≤ C * z ^ k) :
    (∑' w : Fin 3 → ℤ, if w = 0 then 0 else
        wnorm w ^ 2 * ((1 / (k : ℝ)) * r * S ^ 3 * ((k : ℝ) * β) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β))))) ≤
    C * S ^ 3 * ∑' w : Fin 3 → ℤ, if w = 0 then 0 else
        wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)) := by
  let g := fun w : Fin 3 → ℤ => if w = 0 then 0 else
    wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
      Real.exp (-(π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)))
  have hg : 0 ≤ ∑' w, g w := by
    apply tsum_nonneg
    intro w
    unfold g
    split
    · exact le_rfl
    · positivity
  have hzpow : Real.exp (-((k : ℝ) * |Real.log z|)) = z ^ k := by
    rw [abs_of_neg (Real.log_neg hz.1 hz.2), mul_neg, neg_neg, Real.exp_nat_mul,
      Real.exp_log hz.1]
  calc
    _ = r * S ^ 3 * ∑' w, g w := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro w
      unfold g
      split
      · rw [mul_zero]
      · rw [Real.rpow_neg (by positivity)]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    _ ≤ C * S ^ 3 * (z ^ k * ∑' w, g w) := by
      rw [← mul_assoc, mul_right_comm C]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity)) hg
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro w
      unfold g
      split
      · rw [mul_zero]
      · rw [sub_eq_add_neg, Real.exp_add, hzpow]
        ring

theorem cycle_series_decay {β C z : ℝ} (hβ : 0 < β) (hC : 0 < C) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ K > 0, ∀ S : ℝ, 1 ≤ S → ∀ N : ℕ, ∀ Z : ℕ → ℝ,
      (∀ k ∈ Finset.Icc 1 N, Z (N - k) / Z N ≤ C * z ^ k) →
      cycleSeries Z N S β ≤ K * N * S ^ 3 * Real.exp (-(gamma0 β z * S)) := by
  obtain ⟨A, hA, hsum⟩ := sec5_series_bound_proof β z hβ hz.1 hz.2
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro S hS N Z hratio
  have hS' : 0 < S := zero_lt_one.trans_le hS
  let D := fun (k : ℕ) (w : Fin 3 → ℤ) => if w = 0 then 0 else
    wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
      Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β))
  calc
    _ ≤ N * ∑ k ∈ Finset.Icc 1 N, C * S ^ 3 * ∑' w, D k w := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        cycle_term_comparison hS' hβ hz (hratio k hk)) (Nat.cast_nonneg _)
    _ = N * (C * S ^ 3 * ∑ k ∈ Finset.Icc 1 N, ∑' w, D k w) := by rw [← Finset.mul_sum]
    _ ≤ N * (C * S ^ 3 * (A * Real.exp (-(gamma0 β z * S)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum S hS N) (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem finite_supercritical {N : ℕ} {ρ L T K γ : ℝ} {Z : ℝ → ℝ} {Zj : ℕ → ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (hL : 0 < L) (hN : 0 < N)
    (hin : SupercriticalInputs Z Zj N (boxS ρ L) cConst (betaR ρ T))
    (hbound : cycleSeries Zj N (boxS ρ L) (betaR ρ T) ≤
      K * N * boxS ρ L ^ 3 * Real.exp (-(γ * boxS ρ L))) :
    0 ≤ superfluidFraction Z N L T ∧
    superfluidFraction Z N L T ≤ K * (ρ ^ ((1 : ℝ) / 3)) ^ 5 / (2 * cConst * betaR ρ T) *
      L ^ 5 * Real.exp (-(γ * ρ ^ ((1 : ℝ) / 3) * L)) := by
  obtain ⟨Ω, m, μ, W, hprob, hW, hZ0, hZ, hint, hmgf, hcyc⟩ := hin
  have hS : 0 < boxS ρ L := mul_pos hL (Real.rpow_pos_of_pos hρ _)
  have hβ := betaR_pos hρ hT
  have hc := cConst_pos
  obtain ⟨_, hfs, hnonneg, _⟩ := lemma_2_1_iii_proof μ W hW N hN L T _ _ _ hL hT hS hc hβ
    (scale_relation hρ hT) Z hZ0 hZ hint hmgf
  have hmean := (winding_moments (κ := cConst * betaR ρ T * N / boxS ρ L ^ 2) hint
    (fun t => by rw [div_mul_eq_mul_div]; exact hmgf t)).1
  have hvar : variance W μ = ∫ ω, W ω ^ 2 ∂μ := by
    simp [variance_eq_integral hW.aemeasurable, hmean]
  refine ⟨hnonneg, ?_⟩
  rw [hfs, hvar]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hcyc.trans hbound) (sq_nonneg _)) (by positivity)).trans ?_
  apply le_of_eq
  unfold boxS
  rw [← mul_assoc γ, mul_right_comm γ]
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  field_simp

theorem scaled_decay {γ C : ℝ} (hγ : 0 < γ) :
    Tendsto (fun L : ℝ => C * L ^ 5 * Real.exp (-(γ * L))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp
    (tendsto_id.const_mul_atTop hγ)).const_mul (C / γ ^ 5)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp_apply, id_eq, mul_pow]
  field_simp

theorem thm_1_1_b_proof (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (hratio : ∃ C1 > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      ∀ k ∈ Finset.Icc 1 p.1, Zfun (p.1 - k) p.2 T 0 / Zfun p.1 p.2 T 0 ≤ C1 * z ^ k)
    (hcyc : ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      SupercriticalInputs (Zfun p.1 p.2 T) (fun j => Zfun j p.2 T 0) p.1 (boxS ρ p.2) cConst
        (betaR ρ T)) :
    (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      0 ≤ superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ∧
      superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
    Tendsto (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T) (thermoLimit ρ)
      (𝓝 0) := by
  obtain ⟨C1, hC1, z, hz, hratio⟩ := hratio
  have hc := cConst_pos
  have hβ := betaR_pos hρ hT
  have hr := Real.rpow_pos_of_pos hρ ((1 : ℝ) / 3)
  have hγ : 0 < gamma0 (betaR ρ T) z := by
    have hl := abs_pos.mpr (Real.log_neg hz.1 hz.2).ne
    unfold gamma0
    positivity
  obtain ⟨K, hK, hbound⟩ := cycle_series_decay hβ hC1 hz
  let C := K * (ρ ^ ((1 : ℝ) / 3)) ^ 5 / (2 * cConst * betaR ρ T)
  let γ := gamma0 (betaR ρ T) z * ρ ^ ((1 : ℝ) / 3)
  have hC : 0 < C := by unfold C; positivity
  have hγ' : 0 < γ := mul_pos hγ hr
  have hS : Tendsto (fun p : ℕ × ℝ => boxS ρ p.2) (thermoLimit ρ) atTop :=
    (length_tends_to_top ρ).atTop_mul_const hr
  let f := fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T
  have hb : ∀ᶠ p in thermoLimit ρ, 0 ≤ f p ∧ f p ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2)) := by
    filter_upwards [hratio, hcyc, eventually_positive_system hρ,
      hS.eventually (eventually_ge_atTop 1)] with p hrp hp hpos hSp
    exact finite_supercritical hρ hT hpos.2 hpos.1 hp
      (hbound _ hSp _ (fun j => Zfun j p.2 T 0) hrp)
  refine ⟨⟨C, hC, γ, hγ', hb⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((scaled_decay (C := C) hγ').comp (length_tends_to_top ρ))
    (hb.mono fun _ hp => hp.1) (hb.mono fun _ hp => hp.2)

theorem thm_1_1_proof (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hA : ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T → T ≤ (1 - ε) * Tid ρ →
      ∃ C0 > 0, ∃ κ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, ∃ n : ℝ, κ * boxS ρ p.2 ≤ n ∧
        SubcriticalInputs (Zfun p.1 p.2 T) p.1 (boxS ρ p.2) cConst (betaR ρ T) C0 n)
    (hB : ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      (∃ C1 > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        ∀ k ∈ Finset.Icc 1 p.1, Zfun (p.1 - k) p.2 T 0 / Zfun p.1 p.2 T 0 ≤ C1 * z ^ k) ∧
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        SupercriticalInputs (Zfun p.1 p.2 T) (fun j => Zfun j p.2 T 0) p.1 (boxS ρ p.2) cConst
          (betaR ρ T)) :
    ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0,
      (∀ T, 0 < T → T ≤ (1 - ε) * Tid ρ →
        0 < liminf (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T)
          (thermoLimit ρ)) ∧
      (∀ T, (1 + ε) * Tid ρ ≤ T →
        (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
          0 ≤ superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ∧
          superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
        Tendsto (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T)
          (thermoLimit ρ) (𝓝 0)) := by
  obtain ⟨ρa, ha, hlo⟩ := hA
  obtain ⟨ρb, hb, hhi⟩ := hB
  refine ⟨min ρa ρb, lt_min ha hb, ?_⟩
  intro ρ hρ
  obtain ⟨hρa, hρb⟩ := lt_min_iff.mp hρ.2
  constructor
  · intro T hT hsmall
    exact thm_1_1_a_proof Zfun ρ T hρ.1 hT (hlo ρ ⟨hρ.1, hρa⟩ T hT hsmall)
  · intro T hlarge
    have hT := (mul_pos (add_pos zero_lt_one hε.1) (h5_Tid_pos hρ.1)).trans_le hlarge
    obtain ⟨hratio, hcyc⟩ := hhi ρ ⟨hρ.1, hρb⟩ T hlarge
    exact thm_1_1_b_proof Zfun ρ T hρ.1 hT hratio hcyc

theorem cor_1_2_model_proof (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hwind : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      WindingInputs (Zfun p.1 p.2 T) p.1 (boxS ρ p.2) cConst (betaR ρ T))
    (hA : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T →
      T ≤ (1 - ε) * Tid ρ →
      ∃ C0 > 0, ∃ κ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, ∃ n : ℝ, κ * boxS ρ p.2 ≤ n ∧
        SubcriticalInputs (Zfun p.1 p.2 T) p.1 (boxS ρ p.2) cConst (betaR ρ T) C0 n)
    (hB : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      (∃ C1 > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        ∀ k ∈ Finset.Icc 1 p.1, Zfun (p.1 - k) p.2 T 0 / Zfun p.1 p.2 T 0 ≤ C1 * z ^ k) ∧
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
        SupercriticalInputs (Zfun p.1 p.2 T) (fun j => Zfun j p.2 T 0) p.1 (boxS ρ p.2) cConst
          (betaR ρ T)) :
    Tendsto (fun ρ => TsMinus (fun N L T => superfluidFraction (Zfun N L T) N L T) ρ / Tid ρ)
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ => TsPlus (fun N L T => superfluidFraction (Zfun N L T) N L T) ρ / Tid ρ)
      (𝓝[>] 0) (𝓝 1) := by
  have hthm := fun ε hε => thm_1_1_proof Zfun ε hε (hA ε hε) (hB ε hε)
  apply cor_1_2_proof (fun N L T => superfluidFraction (Zfun N L T) N L T)
  · obtain ⟨ρmax, hmax, hwind⟩ := hwind
    refine ⟨ρmax, hmax, ?_⟩
    intro ρ hρ T hT
    filter_upwards [hwind ρ hρ T hT, eventually_positive_system hρ.1] with p hp hpos
    obtain ⟨Ω, m, μ, W, hprob, hW, hZ0, hZ, hint, hmgf⟩ := hp
    have hS : 0 < boxS ρ p.2 := mul_pos hpos.2 (Real.rpow_pos_of_pos hρ.1 _)
    exact (lemma_2_1_iii_proof μ W hW p.1 hpos.1 p.2 T _ _ _ hpos.2 hT hS cConst_pos
      (betaR_pos hρ.1 hT) (scale_relation hρ.1 hT) _ hZ0 hZ hint hmgf).2.2
  · intro ε hε
    obtain ⟨ρ0, h0, hall⟩ := hthm ε hε
    exact ⟨ρ0, h0, fun ρ hρ => (hall ρ hρ).1⟩
  · intro ε hε
    obtain ⟨ρ0, h0, hall⟩ := hthm ε hε
    exact ⟨ρ0, h0, fun ρ hρ T hT => ((hall ρ hρ).2 T hT).2⟩

end BoseSuperfluid
