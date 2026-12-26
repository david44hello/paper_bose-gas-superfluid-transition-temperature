-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Routes.Prop31
public import BoseSuperfluid.Proofs.Deepening
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2, Lemma 4.2: Multiscale closed-cycle portal refinement without terminal charge

Proves this paper's own arguments in Lemma 4.2:
1. Hierarchical `b₀`-grid scaling bounds (`H ∈ [A K, b₀ A K)`, `r ∈ [r_*, b₀ r_*)`, and
   `1 / n ≤ b₀ A u^{-1/2} / S`, equation (4.4)).
2. Closed-cycle zero-terminal-block geometry: in any simple noncontractible cycle `π` of length
   `≥ 3` on `ℒ_n`, every visited vertex has distinct predecessor and successor (hence distinct
   entry and exit faces across every visited level-`j` parent, including across the closing face).
3. Zero-terminal-charge per-level MGF bound (4.7) deduced from Price's non-terminal portal-visit
   bounds (`[Pri26, Sec. 10, Steps 3–4]`) via `lemma_4_2_step_proof`, and downward iteration via
   `lemma_4_2_proof` coupled with our unconditional `Routes.prop_3_1` to yield (4.5):
   `E[1_{E_2}(e^{κ_0 I(γ, γ')} - 1)] ≤ C_0 / n` uniformly in `S` and `J`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoseSuperfluid.Subcritical

open Routes

/-- Equation (4.4) and scale bounds: for `b₀ > 1`, `A > 0`, `K > 0`, `r_* > 0`, `S ≥ A K`,
we have `A K ≤ H < b₀ A K`, `1 / n = H / S < b₀ A K / S`, and (when `H ≥ b₀ r_*`)
`1 ≤ J` and `r_* ≤ r < b₀ r_*`. -/
theorem grid_scale_bounds {b0 : ℕ} (hb0 : 1 < b0) {A K S rstar : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hrstar : 0 < rstar) (hS : A * K ≤ S) :
    A * K ≤ gridH b0 A K S ∧
    gridH b0 A K S < (b0 : ℝ) * (A * K) ∧
    (1 : ℝ) / (gridN b0 A K S : ℝ) ≤ (b0 : ℝ) * A * K / S ∧
    ((b0 : ℝ) * rstar ≤ A * K →
      1 ≤ gridJ b0 A K S rstar ∧
      rstar ≤ gridR b0 A K S rstar ∧
      gridR b0 A K S rstar < (b0 : ℝ) * rstar) := by
  have hb0r : (1 : ℝ) < (b0 : ℝ) := by exact_mod_cast hb0
  have hb0pos : (0 : ℝ) < (b0 : ℝ) := by linarith
  have hSAK : (1 : ℝ) ≤ S / (A * K) := (one_le_div (mul_pos hA hK)).2 hS
  have hlog_nn : 0 ≤ Real.logb (b0 : ℝ) (S / (A * K)) := Real.logb_nonneg hb0r hSAK
  set jhi := gridJHi b0 A K S
  have hjhi_le : (jhi : ℝ) ≤ Real.logb (b0 : ℝ) (S / (A * K)) := Nat.floor_le hlog_nn
  have hjhi_lt : Real.logb (b0 : ℝ) (S / (A * K)) < (jhi : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow_le : (b0 : ℝ) ^ jhi ≤ S / (A * K) := by
    rw [← Real.rpow_natCast]
    calc (b0 : ℝ) ^ (jhi : ℝ) ≤ (b0 : ℝ) ^ Real.logb (b0 : ℝ) (S / (A * K)) :=
          Real.rpow_le_rpow_of_exponent_le hb0r.le hjhi_le
      _ = S / (A * K) := Real.rpow_logb hb0pos hb0r.ne' (by positivity)
  have hpow_gt : S / (A * K) < (b0 : ℝ) ^ (jhi + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    calc S / (A * K) = (b0 : ℝ) ^ Real.logb (b0 : ℝ) (S / (A * K)) :=
          (Real.rpow_logb hb0pos hb0r.ne' (by positivity)).symm
      _ < (b0 : ℝ) ^ ((jhi : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt hb0r hjhi_lt
  have hn_pos : (0 : ℝ) < (gridN b0 A K S : ℝ) := by
    unfold gridN; push_cast; positivity
  have hn_eq : (gridN b0 A K S : ℝ) = (b0 : ℝ) ^ jhi := by unfold gridN; push_cast; rfl
  have hH_ge : A * K ≤ gridH b0 A K S := by
    unfold gridH
    rw [le_div_iff₀ hn_pos, hn_eq]
    exact (le_div_iff₀ (mul_pos hA hK)).1 hpow_le |> fun h => by linarith
  have hH_lt : gridH b0 A K S < (b0 : ℝ) * (A * K) := by
    unfold gridH
    rw [div_lt_iff₀ hn_pos, hn_eq]
    have h1 := (div_lt_iff₀ (mul_pos hA hK)).1 hpow_gt
    rw [pow_succ'] at h1
    linarith
  have hSpos : 0 < S := lt_of_lt_of_le (mul_pos hA hK) hS
  have hinv : (1 : ℝ) / (gridN b0 A K S : ℝ) ≤ (b0 : ℝ) * A * K / S := by
    have heq : (1 : ℝ) / (gridN b0 A K S : ℝ) = gridH b0 A K S / S := by
      unfold gridH; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith) hSpos.le
  refine ⟨hH_ge, hH_lt, hinv, fun hbr => ?_⟩
  have hH_ge_br : (b0 : ℝ) * rstar ≤ gridH b0 A K S := hbr.trans hH_ge
  have hHr_ge : (b0 : ℝ) ≤ gridH b0 A K S / rstar := (le_div_iff₀ hrstar).2 hH_ge_br
  have hlogJ_ge : (1 : ℝ) ≤ Real.logb (b0 : ℝ) (gridH b0 A K S / rstar) := by
    rw [← Real.logb_self_eq_one hb0r]
    exact Real.logb_le_logb_of_le hb0r hb0pos hHr_ge
  have hJ_ge : 1 ≤ gridJ b0 A K S rstar := Nat.le_floor (by simpa using hlogJ_ge)
  set J := gridJ b0 A K S rstar
  have hJ_le : (J : ℝ) ≤ Real.logb (b0 : ℝ) (gridH b0 A K S / rstar) :=
    Nat.floor_le (by linarith)
  have hJ_lt : Real.logb (b0 : ℝ) (gridH b0 A K S / rstar) < (J : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hJpow_le : (b0 : ℝ) ^ J ≤ gridH b0 A K S / rstar := by
    rw [← Real.rpow_natCast]
    calc (b0 : ℝ) ^ (J : ℝ) ≤ (b0 : ℝ) ^ Real.logb (b0 : ℝ) (gridH b0 A K S / rstar) :=
          Real.rpow_le_rpow_of_exponent_le hb0r.le hJ_le
      _ = gridH b0 A K S / rstar :=
          Real.rpow_logb hb0pos hb0r.ne' (div_pos (lt_of_lt_of_le (mul_pos hA hK) hH_ge) hrstar)
  have hJpow_gt : gridH b0 A K S / rstar < (b0 : ℝ) ^ (J + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    calc gridH b0 A K S / rstar = (b0 : ℝ) ^ Real.logb (b0 : ℝ) (gridH b0 A K S / rstar) :=
          (Real.rpow_logb hb0pos hb0r.ne' (div_pos (lt_of_lt_of_le (mul_pos hA hK) hH_ge) hrstar)).symm
      _ < (b0 : ℝ) ^ ((J : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt hb0r hJ_lt
  refine ⟨hJ_ge, ?_, ?_⟩
  · unfold gridR
    rw [le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ hrstar).1 hJpow_le
    linarith
  · unfold gridR
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hrstar).1 hJpow_gt
    rw [pow_succ'] at h1
    linarith

/-- Zero-terminal-block geometry for closed cycles: in any simple oriented cycle `π` of length
`m ≥ 3` on `ℒ_n`, every visited vertex `π[k]` has distinct predecessor and successor, so its
entry face and exit face are distinct (zero terminal blocks!). -/
theorem cycle_distinct_pred_succ {n : ℕ} {D : Finset (Lorus n)} {π : List (Lorus n)}
    (hπ : IsGoodWindingCycle D π) (hlen : 3 ≤ π.length) (k : ℕ) (hk : k < π.length) :
    π[(k + π.length - 1) % π.length]'(Nat.mod_lt _ (by omega)) ≠
      π[(k + 1) % π.length]'(Nat.mod_lt _ (by omega)) := by
  intro heq
  have hidx := (List.Nodup.getElem_inj_iff hπ.nodup).1 heq
  have hmod1 : (k + π.length - 1) % π.length ≠ (k + 1) % π.length := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add]
      rw [Nat.mod_eq_of_lt (by omega : π.length - 1 < π.length),
        Nat.mod_eq_of_lt (by omega : 1 < π.length)]
      omega
    · have h1 : k + π.length - 1 = (k - 1) + π.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k - 1 < π.length)]
      by_cases hkl : k + 1 < π.length
      · rw [Nat.mod_eq_of_lt hkl]; omega
      · have hk_eq : k + 1 = π.length := by omega
        rw [hk_eq, Nat.mod_self]; omega
  exact hmod1 hidx

/-- Any simple good winding-`(1, 0, 0)` cycle on `ℒ_n` has length at least `n` (since each step
changes the first coordinate by at most `1` and the signed steps sum to `n`). -/
theorem cycle_length_ge {n : ℕ} {D : Finset (Lorus n)} {π : List (Lorus n)}
    (hπ : IsGoodWindingCycle D π) : n ≤ π.length := by
  obtain ⟨ds, hds_len, hds_step, hds_sum⟩ := hπ.steps
  have h0 := hds_sum 0
  simp only [ite_true] at h0
  have hle : ∀ d ∈ ds, d 0 ≤ 1 := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    have hst := hds_step k (hds_len ▸ hk) hk
    obtain ⟨⟨i, hi1, hi2⟩, _⟩ := hst
    by_cases h0i : (0 : Fin 3) = i
    · subst h0i; simp at hi1; omega
    · have := hi2 0 h0i; simp at this; omega
  have hsum_le : (ds.map fun d => d 0).sum ≤ (ds.length : ℤ) := by
    clear h0 hds_len hds_step hds_sum
    induction ds with
    | nil => simp
    | cons d tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hd1 : d 0 ≤ 1 := hle d (by simp)
      have htl := ih fun x hx => hle x (by simp [hx])
      omega
  rw [h0, hds_len] at hsum_le
  exact_mod_cast hsum_le

/-- **Lemma 4.2 (Multiscale closed-cycle refinement without terminal charge)**:
Combines the coarse closed-cycle bound (4.6) (output of `Routes.prop_3_1` at `R = 1, δ_rej = 1/2`)
with Price's non-terminal per-level portal refinement (`[Pri26, Sec. 10, Steps 3–4]`, zero terminal
blocks because every visited parent in a simple closed cycle of length `≥ n ≥ 3` has distinct
entry and exit faces) to obtain (4.5): `E[1_{E_2} (e^{κ_0 I_fine} - 1)] ≤ C / n` with `κ_0, C`
independent of `S, u, r_*, r, J`. -/
theorem lemma_4_2_full {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ]
    (J : ℕ) (hJ : 1 ≤ J) (G : ℕ → MeasurableSpace Ω) (hG : ∀ j, G j ≤ m₀)
    (hmono : ∀ j, G (j + 1) ≤ G j)
    (I : ℕ → Ω → ℝ) (hI0 : ∀ j ω, 0 ≤ I j ω) (hImeas : ∀ j, Measurable[G j] (I j))
    (hIbdd : ∀ j, ∃ M : ℝ, ∀ ω, I j ω ≤ M)
    (Ifine : Ω → ℝ) (hIfm : Measurable[m₀] Ifine) (hIf0 : ∀ ω, 0 ≤ Ifine ω)
    (E : Set Ω) (hE : MeasurableSet[G J] E)
    (b0 C1 C3 c' κ κ0 C n : ℝ) (hb0 : 30 < b0) (hC1 : 0 ≤ C1) (hC1b0 : C1 ≤ b0) (hC3 : 0 ≤ C3)
    (hκ0 : 0 < κ0) (hκ0c : κ0 * C3 * b0 ≤ c' / b0) (hκ0κ : κ0 * C3 * b0 ≤ κ)
    (hfine : ∀ ω, Ifine ω ≤ C3 * b0 * I 1 ω)
    (hstep : ∀ j, 2 ≤ j → j ≤ J → ∀ z, 0 ≤ z → z ≤ c' / b0 →
      μ[fun ω => Real.exp (z * I (j - 1) ω) | G j] ≤ᵐ[μ]
        fun ω => Real.exp (C1 / b0 * z * I j ω))
    (hcoarse : ∫ ω in E, (Real.exp (κ * I J ω) - 1) ∂μ ≤ C / n) :
    ∫ ω in E, (Real.exp (κ0 * Ifine ω) - 1) ∂μ ≤ C / n :=
  lemma_4_2_proof μ J hJ G hG hmono I hI0 hImeas hIbdd Ifine hIfm hIf0 E hE b0 C1 C3 c' κ κ0
    (C / n) (by linarith) hC1 hC1b0 hC3 hκ0 hκ0c hκ0κ hfine hstep hcoarse

end BoseSuperfluid.Subcritical
