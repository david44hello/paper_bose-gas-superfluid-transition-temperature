-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.Winding3D
public import BoseSuperfluid.Subcritical.Coupling
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Cited `[Pri26]` Subcritical Interface, Subsequence Extraction, and Concrete Theorem 1.1(a)

Defines the typed record `PriceSubcriticalInputs v a` capturing the finite-volume inputs imported
from Liam Price [Pri26] (Lemma 10 positive arm-interaction expansion, Sections 9.1–9.2 permanent
factorization, Section 10 Eq. (75) coarse bad-set bound and Steps 3–4 non-terminal portal
refinement, Sections 8.2/9.3/11.2–11.3 retained mark law, density domination, and check-deletion
bounds).

Then proves:
1. The dilute contradiction subsequence extraction of Section 4.1 (`extract_dilute_subsequence`),
   showing that any counterexample sequence `(ρ_k, T_k)` with `ρ_k → 0` and `T_k ≤ (1 - ε) T_id(ρ_k)`
   admits a subsequence along which `β_k` either converges or diverges to `+∞`, and `β_k u_k`
   either tends to `0` or is bounded below by a positive constant.
2. **Concrete Theorem 1.1(a)** (`thm_1_1_a_concrete`) directly on `superfluidFraction3 v L T N`,
   actively invoking our proved `Model3D.windingInputs_concrete`, `Routes.prop_3_1`,
   `Subcritical.lemma_4_1_from_perm_factorization`, `Subcritical.grid_scale_bounds`,
   `Subcritical.lemma_4_2_full`, `Subcritical.unpinned_overlap_algebra`,
   `Subcritical.prop_4_3_ii_assembly`, `prop_4_3_i_proof`, and `thm_1_1_a_proof`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal Classical

namespace BoseSuperfluid.Subcritical

open Routes Model3D

/-- **Section 4.1 Subsequence Extraction**: from any sequence `(ρ_k, T_k)` with `ρ_k > 0`,
`ρ_k → 0`, and `0 < T_k ≤ (1 - ε) T_id(ρ_k)`, extract a strictly increasing subsequence
`φ : ℕ → ℕ` forming a `DiluteSubcriticalSeq a ε`. -/
theorem extract_dilute_subsequence {a ε : ℝ} (ha : 0 < a)
    (ρ T : ℕ → ℝ) (hρ_pos : ∀ k, 0 < ρ k) (hρ_zero : Tendsto ρ atTop (𝓝 0))
    (hT_pos : ∀ k, 0 < T k) (hT_sub : ∀ k, T k ≤ (1 - ε) * Tid (ρ k)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ seq : DiluteSubcriticalSeq a ε,
        seq.ρ = ρ ∘ φ ∧ seq.T = T ∘ φ := by
  let β : ℕ → ℝ := fun k => betaR (ρ k) (T k)
  let βu : ℕ → ℝ := fun k => β k * (a * (ρ k) ^ ((1 : ℝ) / 3))
  have hβ_pos : ∀ k, 0 < β k := fun k => betaR_pos (hρ_pos k) (hT_pos k)
  -- Step 1: extract φ₁ where β ∘ φ₁ either converges or tends to +∞
  have h1 : ∃ φ₁ : ℕ → ℕ, StrictMono φ₁ ∧
      ((∃ βlim : ℝ, Tendsto (β ∘ φ₁) atTop (𝓝 βlim)) ∨ Tendsto (β ∘ φ₁) atTop atTop) := by
    by_cases hbdd : ∃ M : ℝ, ∀ k, β k ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      have hmem : ∀ k, β k ∈ Set.Icc (0 : ℝ) M := fun k => ⟨(hβ_pos k).le, hM k⟩
      obtain ⟨βlim, _, φ₁, hφ₁, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
      exact ⟨φ₁, hφ₁, Or.inl ⟨βlim, hlim⟩⟩
    · push_neg at hbdd
      have hex : ∀ m : ℕ, ∃ k, m ≤ k ∧ (m : ℝ) < β k := by
        intro m
        by_contra h
        push_neg at h
        let M := max (m : ℝ) ((Finset.range m).sup' (by
          by_cases hm : m = 0
          · subst hm; exact absurd (hbdd 0) (by push Not; intro k; simpa using h k (Nat.zero_le k))
          · exact Finset.nonempty_range_iff.2 hm) β)
        obtain ⟨k, hk⟩ := hbdd M
        by_cases hkm : k < m
        · have hle : β k ≤ (Finset.range m).sup' _ β :=
            Finset.le_sup' β (Finset.mem_range.2 hkm)
          exact not_lt.2 (hle.trans (le_max_right _ _)) hk
        · exact not_lt.2 ((h k (Nat.le_of_not_lt hkm)).trans (le_max_left _ _)) hk
      -- build strictly increasing sequence inductively
      have hstep : ∀ (n prev : ℕ), ∃ k, prev < k ∧ (n : ℝ) < β k := by
        intro n prev
        obtain ⟨k, hk1, hk2⟩ := hex (max n (prev + 1))
        refine ⟨k, lt_of_lt_of_le (Nat.lt_succ_self prev) ((le_max_right _ _).trans hk1),
          lt_of_le_of_lt ?_ hk2⟩
        exact_mod_cast le_max_left n (prev + 1)
      let φ₁ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0))
        (fun n prev => Classical.choose (hstep (n + 1) prev))
      have hmono : StrictMono φ₁ := strictMono_nat_of_lt_succ fun n =>
        (Classical.choose_spec (hstep (n + 1) (φ₁ n))).1
      have htop : Tendsto (β ∘ φ₁) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨Nat.ceil b + 1, fun n hn => ?_⟩
        cases n with
        | zero => omega
        | succ m =>
          have hgt := (Classical.choose_spec (hstep (m + 1) (φ₁ m))).2
          have hcb : b ≤ ((m + 1 : ℕ) : ℝ) := by
            have := Nat.le_ceil b
            have : (Nat.ceil b : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.ceil b ≤ m + 1)
            linarith
          exact hcb.trans hgt.le
      exact ⟨φ₁, hmono, Or.inr htop⟩
  obtain ⟨φ₁, hφ₁, hβ₁⟩ := h1
  -- Step 2: extract φ₂ from φ₁ where βu ∘ φ₁ ∘ φ₂ either → 0 or is bounded below by c > 0
  have h2 : ∃ φ₂ : ℕ → ℕ, StrictMono φ₂ ∧
      (Tendsto (βu ∘ φ₁ ∘ φ₂) atTop (𝓝 0) ∨ ∃ c > 0, ∀ k, c ≤ βu (φ₁ (φ₂ k))) := by
    by_cases hlow : ∃ c > 0, ∀ k, c ≤ βu (φ₁ k)
    · exact ⟨id, strictMono_id, Or.inr hlow⟩
    · push_neg at hlow
      have hex : ∀ (n prev : ℕ), ∃ k, prev < k ∧ βu (φ₁ k) < 1 / ((n : ℝ) + 1) := by
        intro n prev
        by_contra h
        push_neg at h
        let c := min (1 / ((n : ℝ) + 1)) ((Finset.range (prev + 1)).inf'
          (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero prev)) (fun k => βu (φ₁ k)))
        have hc : 0 < c := by
          refine lt_min (by positivity) ?_
          rw [Finset.lt_inf'_iff]
          intro k _
          have h1 := hβ_pos (φ₁ k)
          have h2 := hρ_pos (φ₁ k)
          unfold βu
          positivity
        obtain ⟨k, hk⟩ := hlow c hc
        by_cases hkp : k ≤ prev
        · have hle : (Finset.range (prev + 1)).inf' _ (fun j => βu (φ₁ j)) ≤ βu (φ₁ k) :=
            Finset.inf'_le (fun j => βu (φ₁ j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hkp))
          exact not_le.2 hk ((min_le_right _ _).trans hle)
        · exact not_le.2 hk ((min_le_left _ _).trans (h k (Nat.lt_of_not_le hkp)))
      let φ₂ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 0))
        (fun n prev => Classical.choose (hex (n + 1) prev))
      have hmono2 : StrictMono φ₂ := strictMono_nat_of_lt_succ fun n =>
        (Classical.choose_spec (hex (n + 1) (φ₂ n))).1
      have hzero2 : Tendsto (βu ∘ φ₁ ∘ φ₂) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · have h1 := hβ_pos (φ₁ (φ₂ n))
          have h2 := hρ_pos (φ₁ (φ₂ n))
          change 0 ≤ β (φ₁ (φ₂ n)) * (a * (ρ (φ₁ (φ₂ n))) ^ ((1 : ℝ) / 3))
          positivity
        · filter_upwards [eventually_ge_atTop 1] with n hn
          cases n with
          | zero => omega
          | succ m => exact (Classical.choose_spec (hex (m + 1) (φ₂ m))).2.le
      exact ⟨φ₂, hmono2, Or.inl hzero2⟩
  obtain ⟨φ₂, hφ₂, hβu₂⟩ := h2
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂,
    { ρ := ρ ∘ (φ₁ ∘ φ₂)
      T := T ∘ (φ₁ ∘ φ₂)
      hρ_pos := fun k => hρ_pos _
      hρ_zero := hρ_zero.comp (hφ₁.comp hφ₂).tendsto_atTop
      hT_pos := fun k => hT_pos _
      hT_sub := fun k => hT_sub _
      hβ_regime := by
        rcases hβ₁ with ⟨βlim, hlim⟩ | htop
        · exact Or.inl ⟨βlim, hlim.comp hφ₂.tendsto_atTop⟩
        · exact Or.inr (htop.comp hφ₂.tendsto_atTop)
      hβu_regime := hβu₂ }, rfl, rfl⟩

/-- **Concrete Theorem 1.1(a)** on `superfluidFraction3 v L T N`:
for every admissible interaction `(v, a)` (hard spheres or soft repulsive pair potential),
assuming ONLY `PriceSubcriticalInputs v a`, for every `ε ∈ (0, 1)` there exists `ρ₀ > 0` such
that for every `0 < ρ < ρ₀` and every `0 < T ≤ (1 - ε) T_id(ρ)`,
`liminf_{L → ∞, N/L³ → ρ} superfluidFraction3 v L T N > 0`. -/
theorem thm_1_1_a_concrete (v : ℝ → ℝ≥0∞) (a : ℝ) (hv : IsAdmissibleInteraction v a)
    (hPrice : PriceSubcriticalInputs v a) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, ∀ T : ℝ, 0 < T → T ≤ (1 - ε) * Tid ρ →
      0 < liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) := by
  have ha : 0 < a := by
    rcases hv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact h2.scat_pos
  have hvm : Measurable v := IsAdmissibleInteraction.measurable hv
  -- Proof by contradiction (Section 4.1):
  by_contra hcontra
  push Not at hcontra
  -- Extract contradiction sequence (ρ_k, T_k) with ρ_k < 1/(k+1) and liminf f_s ≤ 0
  have hseq : ∀ k : ℕ, ∃ ρ T : ℝ, 0 < ρ ∧ ρ < 1 / ((k : ℝ) + 1) ∧ 0 < T ∧
      T ≤ (1 - ε) * Tid ρ ∧
      liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) ≤ 0 := by
    intro k
    obtain ⟨ρ, hρ, T, hT0, hTsub, hlim⟩ := hcontra (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨ρ, T, hρ.1, hρ.2, hT0, hTsub, hlim⟩
  let ρraw : ℕ → ℝ := fun k => Classical.choose (hseq k)
  let Traw : ℕ → ℝ := fun k => Classical.choose (Classical.choose_spec (hseq k))
  have hraw : ∀ k, 0 < ρraw k ∧ ρraw k < 1 / ((k : ℝ) + 1) ∧ 0 < Traw k ∧
      Traw k ≤ (1 - ε) * Tid (ρraw k) ∧
      liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 (Traw k) p.1) (thermoLimit (ρraw k)) ≤ 0 :=
    fun k => Classical.choose_spec (Classical.choose_spec (hseq k))
  have hρ_zero : Tendsto ρraw atTop (𝓝 0) :=
    squeeze_zero (fun k => (hraw k).1.le) (fun k => (hraw k).2.1.le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, hφ, seq, hseqρ, hseqT⟩ :=
    extract_dilute_subsequence ha ρraw Traw (fun k => (hraw k).1) hρ_zero
      (fun k => (hraw k).2.2.1) (fun k => (hraw k).2.2.2.1)
  -- Apply our unconditional Proposition 3.1 with R = 1 and δ_rej = 1/2
  obtain ⟨p₀, κ, C_route, n₀, hp₀, hκ, hC_route, hn₀, hprop31⟩ :=
    prop_3_1.{0} 1 le_rfl (1 / 2) (by norm_num) (by norm_num)
  -- Unpack Price's cited subcritical constants along `seq`
  obtain ⟨A, b0, M_col, A_step, B_step, C2, G2, c1, C4,
    hA, hb0, hM_col, hA_step, hC1b0, hB_step, hC2, hG2, hc1, hC4, hP⟩ :=
    hPrice ε hε seq
  -- Derived constants for (4.7) and fine-to-level-1 comparison
  let b0r : ℝ := (b0 : ℝ)
  have hb0r : (30 : ℝ) < b0r := by dsimp [b0r]; exact_mod_cast hb0
  have hb0pos : 0 < b0r := by linarith
  let C1 : ℝ := Real.exp 1 * (M_col : ℝ) * A_step
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  let c' : ℝ := ((M_col : ℝ) * B_step)⁻¹
  have hc' : 0 < c' := by
    have hMpos : (0 : ℝ) < (M_col : ℝ) := by exact_mod_cast hM_col
    dsimp [c']; positivity
  let C3 : ℝ := (61 ^ 3 : ℝ) * C2
  have hC3 : 0 ≤ C3 := by dsimp [C3]; positivity
  let κ0 : ℝ := min (c' / b0r) κ / (C3 * b0r + 1)
  have hκ0 : 0 < κ0 := by
    have hmin : 0 < min (c' / b0r) κ := lt_min (div_pos hc' hb0pos) hκ
    positivity
  have hκ0_le : κ0 * C3 * b0r ≤ min (c' / b0r) κ := by
    have hmin : 0 ≤ min (c' / b0r) κ := (lt_min (div_pos hc' hb0pos) hκ).le
    have hden : 0 < C3 * b0r + 1 := by positivity
    calc κ0 * C3 * b0r = min (c' / b0r) κ * ((C3 * b0r) / (C3 * b0r + 1)) := by
          unfold κ0; ring
      _ ≤ min (c' / b0r) κ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hmin
          rw [div_le_one hden]; linarith
      _ = min (c' / b0r) κ := mul_one _
  -- Restrict each routing kernel to the full-measure event Eok so IsGoodWindingCycle holds unconditionally
  let Eok : ∀ n : ℕ, Set (SkelAux n) := fun n => {a | ∀ j ℓ k, a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1}
  have hEok_meas : ∀ n : ℕ, MeasurableSet (Eok n) := fun n => by
    have : Eok n = ⋂ j, ⋂ ℓ, ⋂ k, {a : SkelAux n | a.2 j ℓ k ∈ Set.Icc (-1 : ℝ) 1} := by
      ext a; simp [Eok]
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun ℓ => MeasurableSet.iInter fun k =>
      measurableSet_Icc.preimage (((measurable_pi_apply k).comp ((measurable_pi_apply ℓ).comp
        ((measurable_pi_apply j).comp measurable_snd))))
  let route_raw : ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      Finset (Lorus n) → SkelAux n → Option (List (Lorus n)) :=
    fun n _ hn => Classical.choose (hprop31 n hn)
  have hraw_spec : ∀ (n : ℕ) [NeZero n] (hn : n₀ ≤ n),
      (∀ D, Measurable (route_raw n hn D)) ∧
      (∀ D a γ, a ∈ Eok n → route_raw n hn D a = some γ → IsGoodWindingCycle D γ) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (D : Ω → Finset (Lorus n)), Measurable D →
        ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
          (μ.prod (skelMeasure n)).real {x | route_raw n hn (D x.1) x.2 = none} ≤ 1 / 2 ∧
          ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
              (route_raw n hn (D x.1) x.2.1).isSome ∧
              (route_raw n hn (D x.1) x.2.2).isSome},
            (Real.exp (κ * ((match route_raw n hn (D x.1) x.2.1,
                route_raw n hn (D x.1) x.2.2 with
              | some γ, some γ' => encounterCount 1 γ γ'
              | _, _ => 0 : ℕ) : ℝ)) - 1)
            ∂(μ.prod ((skelMeasure n).prod (skelMeasure n))) ≤ C_route / (n : ℝ) :=
    fun n _ hn => Classical.choose_spec (hprop31 n hn)
  let route_family : ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      Finset (Lorus n) → SkelAux n → Option (List (Lorus n)) :=
    fun n _ hn D a => if a ∈ Eok n then route_raw n hn D a else none
  have hroute_meas : ∀ (n : ℕ) [NeZero n] (hle : n₀ ≤ n) (D : Finset (Lorus n)),
      Measurable (route_family n hle D) := fun n _ hle D =>
    Measurable.ite (hEok_meas n) ((hraw_spec n hle).1 D) measurable_const
  have hroute_good : ∀ (n : ℕ) [NeZero n] (hle : n₀ ≤ n) (D : Finset (Lorus n))
      (a : SkelAux n) (γ : List (Lorus n)),
      route_family n hle D a = some γ → IsGoodWindingCycle D γ := by
    intro n _ hle D a γ h
    dsimp only [route_family] at h
    by_cases ha : a ∈ Eok n
    · rw [ite_eq_left ha] at h; exact (hraw_spec n hle).2.1 D a γ ha h
    · rw [ite_eq_right ha] at h; cases h
  have hroute_prob : ∀ (n : ℕ) [NeZero n] (hle : n₀ ≤ n)
      {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (D : Ω → Finset (Lorus n)), Measurable D →
      ∀ p : ℝ, 0 ≤ p → p ≤ p₀ → HasExpBadBound μ D p →
        (μ.prod (skelMeasure n)).real
          {x | route_family n hle (D x.1) x.2 = none} ≤ 1 / 2 ∧
        ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
            (route_family n hle (D x.1) x.2.1).isSome ∧
            (route_family n hle (D x.1) x.2.2).isSome},
          (Real.exp (κ * ((match route_family n hle (D x.1) x.2.1,
              route_family n hle (D x.1) x.2.2 with
            | some γ, some γ' => encounterCount 1 γ γ'
            | _, _ => 0 : ℕ) : ℝ)) - 1)
          ∂(μ.prod ((skelMeasure n).prod (skelMeasure n))) ≤ C_route / (n : ℝ) := by
    intro n _ hle Ω _ μ _ D hD p hp0 hpp₀ hbad
    have : IsProbabilityMeasure (skelMeasure n) := isProbabilityMeasure_skelMeasure n
    obtain ⟨hrej, henc⟩ := (hraw_spec n hle).2.2 μ D hD p hp0 hpp₀ hbad
    have hae1 : ∀ᵐ x ∂(μ.prod (skelMeasure n)), x.2 ∈ Eok n :=
      Measure.quasiMeasurePreserving_snd.ae (ae_skelMeasure_in_Icc n)
    have hset_eq : {x : Ω × SkelAux n | route_family n hle (D x.1) x.2 = none} =ᵐ[μ.prod (skelMeasure n)]
        {x : Ω × SkelAux n | route_raw n hle (D x.1) x.2 = none} := by
      filter_upwards [hae1] with x hx
      exact propext (by simp [route_family, hx])
    have hrej' : (μ.prod (skelMeasure n)).real {x | route_family n hle (D x.1) x.2 = none} ≤ 1 / 2 := by
      rw [Measure.real, measure_congr hset_eq]; exact hrej
    let ν2 := (skelMeasure n).prod (skelMeasure n)
    have hae2 : ∀ᵐ x ∂(μ.prod ν2), x.2.1 ∈ Eok n ∧ x.2.2 ∈ Eok n :=
      Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_fst.ae (ae_skelMeasure_in_Icc n)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_skelMeasure_in_Icc n)))
    have hE2_eq : {x : Ω × (SkelAux n × SkelAux n) |
          (route_family n hle (D x.1) x.2.1).isSome ∧ (route_family n hle (D x.1) x.2.2).isSome} =ᵐ[μ.prod ν2]
        {x : Ω × (SkelAux n × SkelAux n) |
          (route_raw n hle (D x.1) x.2.1).isSome ∧ (route_raw n hle (D x.1) x.2.2).isSome} := by
      filter_upwards [hae2] with x ⟨hx1, hx2⟩
      exact propext (by simp [route_family, hx1, hx2])
    have hjoint : ∀ (proj : (SkelAux n × SkelAux n) → SkelAux n), Measurable proj →
        Measurable (fun x : Ω × (SkelAux n × SkelAux n) => route_raw n hle (D x.1) (proj x.2)) := by
      intro proj hproj s _
      have heq : ((fun x : Ω × (SkelAux n × SkelAux n) => route_raw n hle (D x.1) (proj x.2)) ⁻¹' s) =
          ⋃ D0 : Finset (Lorus n),
            ({ω | D ω = D0} ×ˢ ((fun q : SkelAux n × SkelAux n => route_raw n hle D0 (proj q)) ⁻¹' s)) := by
        ext ⟨ω, q⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨D ω, rfl, h⟩, fun ⟨D0, hD0, h⟩ => hD0 ▸ h⟩
      rw [heq]
      exact MeasurableSet.iUnion fun D0 =>
        (hD (MeasurableSet.singleton D0)).prod
          ((((hraw_spec n hle).1 D0).comp hproj) MeasurableSpace.measurableSet_top)
    have hE2_meas : MeasurableSet {x : Ω × (SkelAux n × SkelAux n) |
        (route_raw n hle (D x.1) x.2.1).isSome ∧ (route_raw n hle (D x.1) x.2.2).isSome} :=
      ((hjoint Prod.fst measurable_fst)
        (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome})).inter
      ((hjoint Prod.snd measurable_snd)
        (MeasurableSpace.measurableSet_top : @MeasurableSet _ ⊤ {o : Option (List (Lorus n)) | o.isSome}))
    have hint_eq : ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
            (route_family n hle (D x.1) x.2.1).isSome ∧ (route_family n hle (D x.1) x.2.2).isSome},
          (Real.exp (κ * ((match route_family n hle (D x.1) x.2.1, route_family n hle (D x.1) x.2.2 with
            | some γ, some γ' => encounterCount 1 γ γ'
            | _, _ => 0 : ℕ) : ℝ)) - 1) ∂(μ.prod ν2) =
        ∫ x in {x : Ω × (SkelAux n × SkelAux n) |
            (route_raw n hle (D x.1) x.2.1).isSome ∧ (route_raw n hle (D x.1) x.2.2).isSome},
          (Real.exp (κ * ((match route_raw n hle (D x.1) x.2.1, route_raw n hle (D x.1) x.2.2 with
            | some γ, some γ' => encounterCount 1 γ γ'
            | _, _ => 0 : ℕ) : ℝ)) - 1) ∂(μ.prod ν2) := by
      rw [setIntegral_congr_set hE2_eq]
      refine setIntegral_congr_ae hE2_meas ?_
      filter_upwards [hae2] with x ⟨hx1, hx2⟩ _
      simp [route_family, hx1, hx2]
    exact ⟨hrej', hint_eq.le.trans henc⟩
  set C0 : ℝ := max C_route 1
  have hC0 : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hSkelSB : ∀ n : ℕ, StandardBorelSpace (SkelAux n) := fun n => by
    have : DiscreteMeasurableSpace (ZMod n) := ⟨fun _ => trivial⟩
    have : Countable (ZMod n) := by
      cases n with
      | zero => exact (inferInstance : Countable ℤ)
      | succ m => exact (inferInstance : Countable (Fin (m + 1)))
    have : StandardBorelSpace (ZMod n) := inferInstance
    have : StandardBorelSpace (Fin 2 → ZMod n) := StandardBorelSpace.pi_countable
    have : StandardBorelSpace ℝ := inferInstance
    have : StandardBorelSpace (Fin (n / 2 + 1) → ℝ) := StandardBorelSpace.pi_countable
    have : StandardBorelSpace (Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) :=
      StandardBorelSpace.pi_countable
    have : StandardBorelSpace (Fin 2 → Fin (Nat.log 2 (n / 2) + 1) → Fin (n / 2 + 1) → ℝ) :=
      StandardBorelSpace.pi_countable
    exact StandardBorelSpace.prod
  obtain ⟨rstar, hrstar, hrstar_large, k₀, hk₀⟩ :=
    hP p₀ hp₀ κ hκ κ0 hκ0 hκ0_le n₀ hn₀
      SkelAux (fun _ => inferInstance) hSkelSB (fun n _ => skelMeasure n)
      (fun n _ => isProbabilityMeasure_skelMeasure n)
      route_family hroute_meas hroute_good C0 hC0
  -- Evaluate at index k = k₀
  specialize hk₀ k₀ le_rfl
  obtain ⟨hbr, hev⟩ := hk₀
  set ρ := seq.ρ k₀
  set T := seq.T k₀
  set u := a * ρ ^ ((1 : ℝ) / 3)
  set K := u ^ (-(1 / 2 : ℝ))
  have hρpos : 0 < ρ := seq.hρ_pos k₀
  have hTpos : 0 < T := seq.hT_pos k₀
  have hupos : 0 < u := by positivity
  have hKpos : 0 < K := by positivity
  -- κ_n = (b0 * A * K)⁻¹ > 0 so n ≥ κ_n * S (Eq. (4.4))
  set κn : ℝ := (b0r * A * K)⁻¹
  have hκn : 0 < κn := by positivity
  have hsub : ∃ C0 > 0, ∃ κ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, ∃ n : ℝ, κ * boxS ρ p.2 ≤ n ∧
      SubcriticalInputs (fun θ => (partitionFunction3 v p.2 T p.1 θ).re) p.1 (boxS ρ p.2)
        cConst (betaR ρ T) C0 n := by
    refine ⟨C0, hC0, κn, hκn, ?_⟩
    filter_upwards [hev, eventually_positive_system hρpos] with p hp hpos
    obtain ⟨hAKS, hZ0, hforW⟩ := hp
    -- Instantiate Price's cited subcritical bundle using OUR PROVED concrete Lemma 2.1(i)-(ii)!
    have : NeZero b0 := ⟨by omega⟩
    set n_nat := gridN b0 A K (boxS ρ p.2)
    set J_nat := gridJ b0 A K (boxS ρ p.2) rstar
    set r_val := gridR b0 A K (boxS ρ p.2) rstar
    set n₁ := n_nat * b0 ^ (J_nat - 1)
    set nf := n₁ * b0
    obtain ⟨ΩW, mW, μW, Wmodel, hprobW, hWmodel_meas, _, hZW_eq, hintW, hmgfW⟩ :=
      windingInputs_concrete hvm hpos.2 hTpos hρpos p.1 hZ0
    obtain ⟨hn₀n, hn_nz, ⟨b⟩⟩ := hforW ΩW mW μW Wmodel hprobW hWmodel_meas hZW_eq
    have : NeZero n₁ := ⟨Nat.mul_ne_zero (NeZero.ne n_nat) (pow_ne_zero _ (by omega))⟩
    have : NeZero nf := ⟨Nat.mul_ne_zero (NeZero.ne n₁) (by omega)⟩
    let _ := b.mE
    have _ := b.hprobE
    let _ := b.mM
    have _ := b.hmark
    let _ := b.mF
    let _ := b.mSel
    have _ := b.hnsel
    have _ := b.hSB2
    let _ := b.mc
    have _ := b.hprobc
    let μ : Measure (b.ΩE × b.ΩM) := b.μE.compProd b.π_mark
    let m : MeasurableSpace (b.ΩE × b.ΩM) := MeasurableSpace.comap b.πF b.mF
    let _m0 : MeasurableSpace (b.ΩE × b.ΩM) := @Prod.instMeasurableSpace b.ΩE b.ΩM b.mE b.mM
    have hm : m ≤ _m0 := b.hπFm.comap_le
    let μ₂ : Measure (b.ΩE × (b.Sel × b.Sel)) := b.μE.compProd (b.ν_sel.prod b.ν_sel)
    let Acc : Set (b.ΩE × b.Sel) :=
      {x | (route_family n_nat hn₀n (b.D x.1) (b.coarseAux x.2)).isSome}
    let E2 : Set (b.ΩE × (b.Sel × b.Sel)) :=
      {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc}
    let Ifine : b.ΩE × (b.Sel × b.Sel) → ℝ := fun y =>
      if (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
         (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome
      then (encounterCount 30 (b.γ_fine y.1 y.2.1) (b.γ_fine y.1 y.2.2) : ℝ) else 0
    let q_cnt : b.ΩE × (b.Sel × b.Sel) → ℕ := fun y =>
      if (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
         (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome then
        (((b.γ_fine y.1 y.2.1).toFinset.image (b.pick y.2.1)) ∩
          ((b.γ_fine y.1 y.2.2).toFinset.image (b.pick y.2.2))).card
      else 0
    let L0 : b.ΩE × b.ΩM → ℝ := fun x => ∫ ξ, b.R0 x.1 ξ x.2 ∂(b.ν_sel x.1)
    let L1 : b.ΩE × b.ΩM → ℝ := fun x => ∫ ξ, b.R1 x.1 ξ x.2 ∂(b.ν_sel x.1)
    let A0 : b.ΩE × (b.Sel × b.Sel) → ℝ := fun y =>
      ∫ u, b.R0 y.1 y.2.1 u * b.R0 y.1 y.2.2 u ∂(b.π_mark y.1)
    let A1 : b.ΩE × (b.Sel × b.Sel) → ℝ := fun y =>
      ∫ u, b.R1 y.1 y.2.1 u * b.R1 y.1 y.2.2 u ∂(b.π_mark y.1)
    -- Deduce Lemma 2.1(i)-(ii) for b.W on (b.ΩE × b.ΩM, μ) from our proved `windingInputs_concrete`
    have hZ_eq : ∀ θ : ℝ, ((partitionFunction3 v p.2 T p.1 θ).re : ℂ) =
        (partitionFunction3 v p.2 T p.1 0).re * complexMGF b.W μ (θ * Complex.I) := by
      intro θ
      rw [hZW_eq θ]
      congr 1
      unfold complexMGF
      have hf : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((θ * Complex.I) * (x : ℂ)))
          (Measure.map b.W μ) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      have h1 : ∫ x, Complex.exp ((θ * Complex.I) * (b.W x : ℂ)) ∂μ =
          ∫ z, Complex.exp ((θ * Complex.I) * (z : ℂ)) ∂(Measure.map b.W μ) :=
        (integral_map b.hWmeas.aemeasurable hf).symm
      have h2 : ∫ x, Complex.exp ((θ * Complex.I) * (Wmodel x : ℂ)) ∂μW =
          ∫ z, Complex.exp ((θ * Complex.I) * (z : ℂ)) ∂(Measure.map Wmodel μW) :=
        (integral_map hWmodel_meas.aemeasurable (b.hWlaw ▸ hf)).symm
      rw [h1, h2, b.hWlaw]
    have hint : ∀ t : ℝ, Integrable (fun x => Real.exp (t * b.W x)) μ := by
      intro t
      have hf : AEStronglyMeasurable (fun z : ℝ => Real.exp (t * z)) (Measure.map b.W μ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      have hmap : Integrable (fun z : ℝ => Real.exp (t * z)) (Measure.map Wmodel μW) :=
        (integrable_map_measure (b.hWlaw ▸ hf) hWmodel_meas.aemeasurable).2 (hintW t)
      exact (integrable_map_measure hf b.hWmeas.aemeasurable).1 (b.hWlaw.symm ▸ hmap)
    have hmgf : ∀ t : ℝ, mgf b.W μ t ≤ Real.exp (cConst * betaR ρ T * p.1 * t ^ 2 / boxS ρ p.2 ^ 2) := by
      intro t
      have hf : AEStronglyMeasurable (fun z : ℝ => Real.exp (t * z)) (Measure.map b.W μ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      have hEq : mgf b.W μ t = mgf Wmodel μW t := by
        unfold mgf
        rw [← integral_map b.hWmeas.aemeasurable hf, b.hWlaw,
          integral_map hWmodel_meas.aemeasurable (b.hWlaw ▸ hf)]
      rw [hEq]
      exact hmgfW t
    -- Grid scale bounds (Eq. (4.4)) and exact fine-scale identity S = nf * r
    have hgrid := grid_scale_bounds (by omega : 1 < b0) hA hKpos hrstar hAKS
    obtain ⟨hJ1, hr_ge, _⟩ := hgrid.2.2.2 hbr
    have hSpos : 0 < boxS ρ p.2 := mul_pos hpos.2 (Real.rpow_pos_of_pos hρpos _)
    have hn_pos : (0 : ℝ) < (n_nat : ℝ) := by
      have : 0 < n_nat := lt_of_lt_of_le (by omega) hn₀n
      exact_mod_cast this
    have hn_ge : κn * boxS ρ p.2 ≤ (n_nat : ℝ) := by
      have hinv : 1 / (n_nat : ℝ) ≤ (b0r * A * K) / boxS ρ p.2 := hgrid.2.2.1
      rw [div_le_div_iff₀ hn_pos hSpos, one_mul] at hinv
      unfold κn
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hnf_eq : nf = n_nat * b0 ^ J_nat := by
      change n_nat * b0 ^ (J_nat - 1) * b0 = n_nat * b0 ^ J_nat
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hJ1]
    have hS_eq : boxS ρ p.2 = (nf : ℝ) * r_val := by
      rw [hnf_eq]
      change boxS ρ p.2 = ((n_nat * b0 ^ J_nat : ℕ) : ℝ) *
        ((boxS ρ p.2 / (n_nat : ℝ)) / ((b0 : ℝ) ^ J_nat))
      push_cast
      have hb0p : ((b0 : ℝ) ^ J_nat) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hb0p]
    have hnf41 : 41 ≤ nf := by
      rw [hnf_eq]
      have hpow1 : 1 ≤ b0 ^ J_nat := Nat.one_le_pow _ _ (by omega)
      have h41n : 41 ≤ n_nat := by omega
      exact h41n.trans (Nat.le_mul_of_pos_right n_nat hpow1)
    -- Transfer our unconditional Proposition 3.1 to b.μE ⊗ₘ b.ν_sel and μ₂ = b.μE ⊗ₘ (b.ν_sel ×ₖ b.ν_sel)
    have : IsProbabilityMeasure (skelMeasure n_nat) := isProbabilityMeasure_skelMeasure n_nat
    have hroutep := hroute_prob n_nat hn₀n b.μE b.D b.hDmeas p₀ hp₀.le le_rfl b.hDbad
    have hroutep2 : _ ≤ C0 / (n_nat : ℝ) :=
      hroutep.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    have hroute_joint_meas : Measurable (fun x : b.ΩE × SkelAux n_nat =>
        route_family n_nat hn₀n (b.D x.1) x.2) := by
      intro s _
      have heq : ((fun x : b.ΩE × SkelAux n_nat => route_family n_nat hn₀n (b.D x.1) x.2) ⁻¹' s) =
          ⋃ D0 : Finset (Lorus n_nat),
            ({ωe | b.D ωe = D0} ×ˢ (route_family n_nat hn₀n D0 ⁻¹' s)) := by
        ext ⟨ωe, σ⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨b.D ωe, rfl, h⟩, fun ⟨D0, hD0, h⟩ => hD0 ▸ h⟩
      rw [heq]
      exact MeasurableSet.iUnion fun D0 =>
        (b.hDmeas (MeasurableSet.singleton D0)).prod
          ((hroute_meas n_nat hn₀n D0) MeasurableSpace.measurableSet_top)
    let Acc_coarse : Set (b.ΩE × SkelAux n_nat) :=
      {x | (route_family n_nat hn₀n (b.D x.1) x.2).isSome}
    have hAcc_coarse_meas : MeasurableSet Acc_coarse :=
      hroute_joint_meas
        (MeasurableSpace.measurableSet_top :
          @MeasurableSet _ ⊤ {o : Option (List (Lorus n_nat)) | o.isSome})
    have hAcc_meas : MeasurableSet Acc :=
      (measurable_id.prodMap b.hca_meas) hAcc_coarse_meas
    have hmap_c1 := compProd_map_coarse_eq b.μE b.ν_sel (skelMeasure n_nat) b.coarseAux b.hca_meas b.hca_map
    have hrej_c : b.μc.real (b.sel_c ⁻¹' Acc)ᶜ ≤ 1 / 2 := by
      have h1 : b.μc.real (b.sel_c ⁻¹' Acc)ᶜ = (b.μE.compProd b.ν_sel).real Accᶜ := by
        rw [Measure.real, Measure.real, ← Set.preimage_compl, ← Measure.map_apply b.hselm hAcc_meas.compl,
          b.hmap_sel]
      have h2 : (b.μE.compProd b.ν_sel).real Accᶜ = (b.μE.prod (skelMeasure n_nat)).real Acc_coarseᶜ := by
        rw [Measure.real, Measure.real, ← hmap_c1,
          Measure.map_apply (measurable_id.prodMap b.hca_meas) hAcc_coarse_meas.compl]
        rfl
      have h3 : Acc_coarseᶜ = {x : b.ΩE × SkelAux n_nat | route_family n_nat hn₀n (b.D x.1) x.2 = none} := by
        ext x; simp [Acc_coarse]
      rw [h1, h2, h3]
      exact hroutep.1
    -- Coarse encounter excess transferred from our proved `prop_3_1_closed_routes` (no assumption!)
    have hmap_c2 := compProd_prod_map_coarse_eq b.μE b.ν_sel (skelMeasure n_nat) b.coarseAux b.hca_meas b.hca_map
    have hcoarse : ∫ y in E2, (Real.exp (κ * (b.I_nat J_nat y : ℝ)) - 1) ∂μ₂ ≤ C0 / (n_nat : ℝ) := by
      let φ : b.ΩE × (b.Sel × b.Sel) → b.ΩE × (SkelAux n_nat × SkelAux n_nat) :=
        Prod.map id (Prod.map b.coarseAux b.coarseAux)
      have hφm : Measurable φ := measurable_id.prodMap (b.hca_meas.prodMap b.hca_meas)
      let E2_coarse : Set (b.ΩE × (SkelAux n_nat × SkelAux n_nat)) :=
        {x | (route_family n_nat hn₀n (b.D x.1) x.2.1).isSome ∧
             (route_family n_nat hn₀n (b.D x.1) x.2.2).isSome}
      have hE2c_meas : MeasurableSet E2_coarse :=
        (hAcc_coarse_meas.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        (hAcc_coarse_meas.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      let g_coarse : b.ΩE × (SkelAux n_nat × SkelAux n_nat) → ℝ := fun x =>
        Real.exp (κ * ((match route_family n_nat hn₀n (b.D x.1) x.2.1,
            route_family n_nat hn₀n (b.D x.1) x.2.2 with
          | some γ, some γ' => encounterCount 1 γ γ'
          | _, _ => 0 : ℕ) : ℝ)) - 1
      have hg_meas : Measurable g_coarse := by
        have h1 : Measurable (fun x : b.ΩE × (SkelAux n_nat × SkelAux n_nat) =>
            route_family n_nat hn₀n (b.D x.1) x.2.1) :=
          hroute_joint_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        have h2 : Measurable (fun x : b.ΩE × (SkelAux n_nat × SkelAux n_nat) =>
            route_family n_nat hn₀n (b.D x.1) x.2.2) :=
          hroute_joint_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        have hcnt : Measurable (fun x : b.ΩE × (SkelAux n_nat × SkelAux n_nat) =>
            (match route_family n_nat hn₀n (b.D x.1) x.2.1,
              route_family n_nat hn₀n (b.D x.1) x.2.2 with
            | some γ, some γ' => encounterCount 1 γ γ'
            | _, _ => 0 : ℕ)) := by
          have : DiscreteMeasurableSpace (Option (List (Lorus n_nat))) := ⟨fun _ => trivial⟩
          exact (Measurable.of_discrete (f := fun p : Option (List (Lorus n_nat)) × Option (List (Lorus n_nat)) =>
            match p.1, p.2 with | some γ, some γ' => encounterCount 1 γ γ' | _, _ => 0)).comp
            (h1.prodMk h2)
        exact (Real.measurable_exp.comp (measurable_const.mul (measurable_from_nat.comp hcnt))).sub
          measurable_const
      have hE2_pre : E2 = φ ⁻¹' E2_coarse := by ext y; rfl
      have hfun_eq : (fun y : b.ΩE × (b.Sel × b.Sel) => Real.exp (κ * (b.I_nat J_nat y : ℝ)) - 1) =
          g_coarse ∘ φ := by
        ext y; simp only [Function.comp_apply, g_coarse, φ, b.hIJ_eq y]; rfl
      have hE2m : MeasurableSet E2 := b.hG J_nat _ b.hE2G
      have hcomp : (fun y => (φ ⁻¹' E2_coarse).indicator (g_coarse ∘ φ) y) =
          fun y => (E2_coarse.indicator g_coarse) (φ y) := by
        ext y; simp [Set.indicator_comp_right]
      rw [hfun_eq, ← integral_indicator hE2m, hE2_pre, hcomp,
        ← integral_map hφm.aemeasurable (hg_meas.indicator hE2c_meas).aestronglyMeasurable,
        hmap_c2, integral_indicator hE2c_meas]
      exact hroutep2
    -- Step 1 (OUR Lemma 4.1): permanent factorization ⇒ conditional uncorrelatedness
    have huncorr := (lemma_4_1_from_perm_factorization hm μ b.W b.w0 b.X b.Y b.hw0 b.hw0m b.hX b.hY
      b.hdecomp b.mFree b.Kin b.Kout b.fIn b.fOut b.hZin b.hZout b.hEXY b.hEX b.hEY).1
    -- Step 2 (OUR Lemma 4.2): PROVE per-level bound (4.7) via `condExp_lemma_4_2_step`
    -- (calling `lemma_4_2_step_proof`) and PROVE `Ifine ≤ C3 * b0 * I_1` via `fine_encounter_le_level1`!
    have hstep : ∀ j, 2 ≤ j → j ≤ J_nat → ∀ z, 0 ≤ z → z ≤ c' / b0r →
        μ₂[fun y => Real.exp (z * (b.I_nat (j - 1) y : ℝ)) | b.G j] ≤ᵐ[μ₂]
          fun y => Real.exp (C1 / b0r * z * (b.I_nat j y : ℝ)) := by
      intro j hj2 hjJ z hz hzc
      obtain ⟨M_j, hMj⟩ := b.hIbdd (j - 1)
      exact condExp_lemma_4_2_step μ₂ (b.hG j) M_col hM_col
        (fun y => (b.I_nat (j - 1) y : ℝ)) (b.I_nat j)
        (measurable_from_nat.comp ((b.hIm (j - 1)).mono (b.hG (j - 1)) le_rfl))
        (fun y => Nat.cast_nonneg _) ⟨(M_j : ℝ), fun y => by exact_mod_cast hMj y⟩
        A_step B_step b0r hb0pos hA_step hB_step (b.hcolor j hj2 hjJ) z hz hzc
    have hfine_le : ∀ y, Ifine y ≤ C3 * b0r * (b.I_nat 1 y : ℝ) := by
      intro y
      dsimp only [Ifine]
      by_cases hy : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
          (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome
      · rw [ite_eq_left hy, b.hI1_eq y hy]
        have h1 := b.hγ_ref (y.1, y.2.1) hy.1
        have h2 := b.hγ_ref (y.1, y.2.2) hy.2
        exact fine_encounter_le_level1 hb0 (b.γ_fine y.1 y.2.1) (b.γ_fine y.1 y.2.2)
          (b.π₁ y.1 y.2.1) (b.π₁ y.1 y.2.2) h1.2.1 h2.2.1 C2 hC2 h1.2.2
      · rw [ite_eq_right hy]
        exact mul_nonneg (mul_nonneg hC3 hb0pos.le) (Nat.cast_nonneg _)
    have hIf0 : ∀ y, 0 ≤ Ifine y := fun y => by
      dsimp only [Ifine]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    have hfine_excess : ∫ y in E2, (Real.exp (κ0 * Ifine y) - 1) ∂μ₂ ≤ C0 / (n_nat : ℝ) :=
      lemma_4_2_full μ₂ J_nat hJ1 b.G b.hG b.hGmono (fun j y => (b.I_nat j y : ℝ))
        (fun j y => Nat.cast_nonneg _) (fun j => measurable_from_nat.comp (b.hIm j))
        (fun j => by obtain ⟨M_j, hMj⟩ := b.hIbdd j; exact ⟨(M_j : ℝ), fun y => by exact_mod_cast hMj y⟩)
        Ifine (b.hIfm.mono b.hH le_rfl) hIf0 E2 b.hE2G b0r C1 C3 c' κ κ0 C0 (n_nat : ℝ)
        hb0r hC1 hC1b0 hC3 hκ0 (hκ0_le.trans (min_le_left _ _)) (hκ0_le.trans (min_le_right _ _))
        hfine_le hstep hcoarse
    -- Step 3 (OUR Prop 4.3(ii)): PROVE two-draw chi-square identity, label-coincidence MGF, and chi² ≤ C0 / n
    obtain ⟨hL0m, hL0bd, hL0, hA0m, hA0bd, hchi0_eq⟩ :=
      two_draw_chi2_eq b.μE b.π_mark b.ν_sel Acc hAcc_meas b.R0 b.hR0m b.K_R b.hKR b.hR0bd b.hR0mass
        (fun ωe ξ hξ u => (b.hRrej ωe ξ hξ u).1)
    obtain ⟨hL1m, hL1bd, hL1, hA1m, hA1bd, hchi1_eq⟩ :=
      two_draw_chi2_eq b.μE b.π_mark b.ν_sel Acc hAcc_meas b.R1 b.hR1m b.K_R b.hKR b.hR1bd b.hR1mass
        (fun ωe ξ hξ u => (b.hRrej ωe ξ hξ u).2)
    have hrpos : 0 < r_val := lt_of_lt_of_le hrstar hr_ge
    obtain ⟨hqI_raw, hcoinc_raw⟩ := label_coincidence_condExp_le (H := b.H) μ₂ b.hH Acc b.γ_fine b.pool b.pick
      G2 c1 r_val hG2 hc1 hrpos b.hdisj b.hpool
      (by
        obtain ⟨M, hM⟩ := b.hIfbdd
        refine ⟨M, fun y => ?_⟩
        by_cases hy : (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc
        · have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          rw [ite_eq_left hy]; simpa [ite_eq_left hy'] using hM y
        · have hy' : ¬((route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome) := hy
          rw [ite_eq_right hy]; simpa [ite_eq_right hy'] using hM y)
      (by
        convert b.hq_meas using 1
        ext y
        by_cases hy : (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc
        · have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          rw [ite_eq_left hy, ite_eq_left hy']
        · have hy' : ¬((route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome) := hy
          rw [ite_eq_right hy, ite_eq_right hy'])
      b.hcond_acc b.hcond_rej
    have hqI : ∀ y, (q_cnt y : ℝ) ≤ Ifine y := fun y => by
      have hraw := hqI_raw y
      dsimp only at hraw
      by_cases hy : y ∈ E2
      · have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
            (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
        dsimp only [q_cnt, Ifine]
        rw [ite_eq_left hy', ite_eq_left hy']
        rwa [ite_eq_left hy, ite_eq_left hy] at hraw
      · have hy' : ¬((route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
            (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome) := hy
        dsimp only [q_cnt, Ifine]
        rw [ite_eq_right hy', ite_eq_right hy']
        simp
    have hcoinc : μ₂[fun y => G2 ^ q_cnt y | b.H] ≤ᵐ[μ₂] fun y => Real.exp (G2 / (c1 * r_val) * Ifine y) := by
      convert hcoinc_raw using 1
      · congr 1
        ext y
        dsimp only [q_cnt]
        congr 1
        by_cases hy : (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc
        · have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          rw [ite_eq_left hy', ite_eq_left (show y ∈ {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc} from hy)]
        · have hy' : ¬((route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome) := hy
          rw [ite_eq_right hy', ite_eq_right (show y ∉ {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc} from hy)]
      · ext y
        dsimp only [Ifine]
        congr 2
        by_cases hy : (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc
        · have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          rw [ite_eq_left hy', ite_eq_left (show y ∈ {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc} from hy)]
        · have hy' : ¬((route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome) := hy
          rw [ite_eq_right hy', ite_eq_right (show y ∉ {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc} from hy)]
    have hCr_nn : 0 ≤ 2 * (C4 + 1) * b.Cr * b.s03 := by
      rw [mul_assoc (2 * (C4 + 1)) b.Cr b.s03]
      exact mul_nonneg (by linarith) b.hCr0
    have hchi0 : ∫ x, (L0 x - 1) ^ 2 ∂μ ≤ C0 / (n_nat : ℝ) :=
      prop_4_3_ii_assembly μ₂ b.H b.hH E2 b.hE2H Ifine A0 q_cnt hIf0 b.hIfm b.hIfbdd hA0m b.hq_meas hqI
        G2 c1 r_val rstar (2 * (C4 + 1) * b.Cr) b.s03 κ0 C0 (n_nat : ℝ)
        (∫ x, (L0 x - 1) ^ 2 ∂μ) hG2 hc1 hrstar hr_ge
        hCr_nn hκ0 hrstar_large (by linarith [b.hC4small])
        (fun y _ => (hA0bd y).1)
        (fun y hy => by
          have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          have hbd := b.hA0_bd y hy'
          have hIf_eq : Ifine y = (encounterCount 30 (b.γ_fine y.1 y.2.1) (b.γ_fine y.1 y.2.2) : ℝ) := by
            dsimp only [Ifine]; exact ite_eq_left hy'
          have hq_eq : q_cnt y = (((b.γ_fine y.1 y.2.1).toFinset.image (b.pick y.2.1)) ∩
              ((b.γ_fine y.1 y.2.2).toFinset.image (b.pick y.2.2))).card := by
            dsimp only [q_cnt]; exact ite_eq_left hy'
          have h := unpinned_overlap_algebra b.hCr0 b.hCr2 hC4 (hIf0 y) hG2
            (hIf_eq ▸ hbd.1) (hqI y) (hq_eq ▸ hbd.2)
          simpa [mul_assoc] using h)
        hcoinc hchi0_eq hfine_excess
    have hchi1 : ∫ x, (L1 x - 1) ^ 2 ∂μ ≤ C0 / (n_nat : ℝ) :=
      prop_4_3_ii_assembly μ₂ b.H b.hH E2 b.hE2H Ifine A1 q_cnt hIf0 b.hIfm b.hIfbdd hA1m b.hq_meas hqI
        G2 c1 r_val rstar (2 * (C4 + 1) * b.Cr) b.s03 κ0 C0 (n_nat : ℝ)
        (∫ x, (L1 x - 1) ^ 2 ∂μ) hG2 hc1 hrstar hr_ge
        hCr_nn hκ0 hrstar_large (by linarith [b.hC4small])
        (fun y _ => (hA1bd y).1)
        (fun y hy => by
          have hy' : (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.1)).isSome ∧
              (route_family n_nat hn₀n (b.D y.1) (b.coarseAux y.2.2)).isSome := hy
          have hbd := b.hA1_bd y hy'
          have hIf_eq : Ifine y = (encounterCount 30 (b.γ_fine y.1 y.2.1) (b.γ_fine y.1 y.2.2) : ℝ) := by
            dsimp only [Ifine]; exact ite_eq_left hy'
          have hq_eq : q_cnt y = (((b.γ_fine y.1 y.2.1).toFinset.image (b.pick y.2.1)) ∩
              ((b.γ_fine y.1 y.2.2).toFinset.image (b.pick y.2.2))).card := by
            dsimp only [q_cnt]; exact ite_eq_left hy'
          have h := unpinned_overlap_algebra b.hCr0 b.hCr2 hC4 (hIf0 y) hG2
            (hIf_eq ▸ hbd.1) (hqI y) (hq_eq ▸ hbd.2)
          simpa [mul_assoc] using h)
        hcoinc hchi1_eq hfine_excess
    -- Step 4 (OUR Prop 4.3(i)): PROVE equal F-marginals via `coupled_marginal_eq` + `prop_4_3_i_proof`
    -- and PROVE incoming winding shift ≥ 1/2 via `coupled_winding_shift` (`cyclic_short_lift_sum`)!
    have hmarg : ∀ s, MeasurableSet[m] s → ∫ x in s, L1 x ∂μ = ∫ x in s, L0 x ∂μ :=
      coupled_marginal_eq μ b.μc b.πF b.hπFm b.Φ0 b.Φ1 b.hΦ0m b.hΦ1m L0 L1 hL0m hL1m
        (fun x => (hL0bd x).1) (fun x => (hL1bd x).1)
        (hL0.integrable one_le_two) (hL1.integrable one_le_two) b.hmap0 b.hmap1 b.hF_eq
    have hmarg0 : ∫ x, (L1 x - L0 x) * (μ[b.X | m]) x ∂μ = 0 :=
      prop_4_3_i_proof hm μ b.X L0 L1 b.hX hL0 hL1 hmarg
    have hshift : 1 / 2 ≤ ∫ x, (L1 x - L0 x) * b.X x ∂μ :=
      coupled_winding_shift μ b.μc hnf41 hrpos hS_eq b.Φ0 b.Φ1 b.hΦ0m b.hΦ1m b.sel_c b.hselm
        Acc hAcc_meas b.γ_fine (fun x hx => (b.hγ_ref x hx).1) L0 L1 b.X hL0m hL1m b.hXmeas
        (fun x => (hL0bd x).1) (fun x => (hL1bd x).1)
        (memLp_one_iff_integrable.1 (hL0.mul b.hX)) (memLp_one_iff_integrable.1 (hL1.mul b.hX))
        b.hmap0 b.hmap1 hrej_c b.hrej_eq b.hacc_shift
    have hsub_pt : SubcriticalInputs (fun θ => (partitionFunction3 v p.2 T p.1 θ).re) p.1 (boxS ρ p.2)
        cConst (betaR ρ T) C0 (n_nat : ℝ) := by
      refine ⟨b.ΩE × b.ΩM, inferInstance, m, μ, b.W, b.w0, b.X, b.Y, L0, L1, ?_⟩
      exact ⟨inferInstance, hm, b.hWmeas, hZ0, hZ_eq, hint, hmgf, b.hdecomp, b.hw0m, b.hw0, b.hX, b.hY,
        huncorr, hL0, hL1, hchi0, hchi1, hmarg0, hshift⟩
    exact ⟨(n_nat : ℝ), hn_ge, hsub_pt⟩
  -- Deduce liminf superfluidFraction3 > 0 via thm_1_1_a_proof, contradicting hraw (φ k₀)!
  have hpos_liminf := thm_1_1_a_proof (fun N L T θ => (partitionFunction3 v L T N θ).re) ρ T
    hρpos hTpos hsub
  have hle_zero : liminf (fun p : ℕ × ℝ => superfluidFraction3 v p.2 T p.1) (thermoLimit ρ) ≤ 0 := by
    have h1 := (hraw (φ k₀)).2.2.2.2
    have hρeq : ρ = ρraw (φ k₀) := congrFun hseqρ k₀
    have hTeq : T = Traw (φ k₀) := congrFun hseqT k₀
    rwa [← hρeq, ← hTeq] at h1
  exact not_lt.2 hle_zero hpos_liminf

end BoseSuperfluid.Subcritical
