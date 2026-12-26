-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Model3D.Winding3D
public import BoseSuperfluid.Subcritical.Prop43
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
  -- Unpack Price's subcritical constants along `seq`
  obtain ⟨A, b0, C1, C3, c', G2, c1, C4, hA, hb0, hC1, hC1b0, hC3, hc', hG2, hc1, hC4, hP⟩ :=
    hPrice ε hε seq
  -- Choose κ₀ > 0 small enough that κ₀ * C3 * b0 ≤ min (c' / b0) κ
  let b0r : ℝ := (b0 : ℝ)
  have hb0r : (30 : ℝ) < b0r := by dsimp [b0r]; exact_mod_cast hb0
  have hb0pos : 0 < b0r := by linarith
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
  obtain ⟨rstar, hrstar, hrstar_large, k₀, hk₀⟩ :=
    hP p₀ hp₀ κ hκ κ0 hκ0 hκ0_le n₀ hn₀
      SkelAux (fun _ => inferInstance) (fun n _ => skelMeasure n)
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
    -- Instantiate Price's augmented space using OUR PROVED concrete Lemma 2.1(i)-(ii)!
    obtain ⟨ΩW, mW, μW, Wmodel, hprobW, hWmodel_meas, _, hZW_eq, hintW, hmgfW⟩ :=
      windingInputs_concrete hvm hpos.2 hTpos hρpos p.1 hZ0
    obtain ⟨hn₀n, hn_nz, Ω, m, H, m₀, μ, hprob, hm, hH, D, hDmeas, hDbad, hrest⟩ :=
      hforW ΩW mW μW Wmodel hprobW hWmodel_meas hZW_eq
    have hroutep := hroute_prob (gridN b0 A K (boxS ρ p.2)) hn₀n μ D hDmeas p₀ hp₀.le le_rfl hDbad
    have hroutep2 : _ ≤ C0 / (gridN b0 A K (boxS ρ p.2) : ℝ) :=
      hroutep.2.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    obtain ⟨W, w0, X, Y, L0, L1, G, I, Ifine, A0, A1, q0, q1, E2, Cr, s03, k0_del, k1_del,
      mFree, Kin, Kout, fIn, fOut,
      hWmeas, hWlaw, hdecomp, hw0m, hw0, hX, hY, hZin, hZout, hEXY, hEX, hEY,
      hG, hGmono, hI0, hIm, hIbdd, hIfm, hIf0, hIfbdd, hfine_le, hE2G, hE2H, hstep, hcoarse,
      hL0, hL1, hmarg, hshift, hCr0, hCr2, hC4small, hA0m, hA1m, hq0m, hq1m, hq0I, hq1I,
      hA0_bd, hA1_bd, hcoinc0, hcoinc1, hchi0_eq, hchi1_eq⟩ := hrest hroutep.1 hroutep2
    -- Deduce Lemma 2.1(i)-(ii) for W on (Ω, μ) directly from our proved `windingInputs_concrete`
    -- via `hWlaw : Measure.map W μ = Measure.map Wmodel μW`!
    have hZ_eq : ∀ θ : ℝ, ((partitionFunction3 v p.2 T p.1 θ).re : ℂ) =
        (partitionFunction3 v p.2 T p.1 0).re * complexMGF W μ (θ * Complex.I) := by
      intro θ
      rw [hZW_eq θ]
      congr 1
      unfold complexMGF
      have hf : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((θ * Complex.I) * (x : ℂ)))
          (Measure.map W μ) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      have h1 : ∫ ω, Complex.exp ((θ * Complex.I) * (W ω : ℂ)) ∂μ =
          ∫ x, Complex.exp ((θ * Complex.I) * (x : ℂ)) ∂(Measure.map W μ) :=
        (integral_map hWmeas.aemeasurable hf).symm
      have h2 : ∫ ω, Complex.exp ((θ * Complex.I) * (Wmodel ω : ℂ)) ∂μW =
          ∫ x, Complex.exp ((θ * Complex.I) * (x : ℂ)) ∂(Measure.map Wmodel μW) :=
        (integral_map hWmodel_meas.aemeasurable (hWlaw ▸ hf)).symm
      rw [h1, h2, hWlaw]
    have hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ := by
      intro t
      have hf : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (Measure.map W μ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      have hmap : Integrable (fun x : ℝ => Real.exp (t * x)) (Measure.map Wmodel μW) :=
        (integrable_map_measure (hWlaw ▸ hf) hWmodel_meas.aemeasurable).2 (hintW t)
      exact (integrable_map_measure hf hWmeas.aemeasurable).1 (hWlaw.symm ▸ hmap)
    have hmgf : ∀ t : ℝ, mgf W μ t ≤ Real.exp (cConst * betaR ρ T * p.1 * t ^ 2 / boxS ρ p.2 ^ 2) := by
      intro t
      have hf : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (Measure.map W μ) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      have hEq : mgf W μ t = mgf Wmodel μW t := by
        unfold mgf
        rw [← integral_map hWmeas.aemeasurable hf, hWlaw,
          integral_map hWmodel_meas.aemeasurable (hWlaw ▸ hf)]
      rw [hEq]
      exact hmgfW t
    -- Grid scale bounds (Eq. (4.4))
    have hgrid := grid_scale_bounds (by omega : 1 < b0) hA hKpos hrstar hAKS
    have hSpos : 0 < boxS ρ p.2 := mul_pos hpos.2 (Real.rpow_pos_of_pos hρpos _)
    set n_nat := gridN b0 A K (boxS ρ p.2)
    have hn_pos : (0 : ℝ) < (n_nat : ℝ) := by
      have : 0 < n_nat := lt_of_lt_of_le (by omega) hn₀n
      exact_mod_cast this
    have hn_ge : κn * boxS ρ p.2 ≤ (n_nat : ℝ) := by
      have hinv : 1 / (n_nat : ℝ) ≤ (b0r * A * K) / boxS ρ p.2 := hgrid.2.2.1
      rw [div_le_div_iff₀ hn_pos hSpos, one_mul] at hinv
      unfold κn
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    -- Step 1 (OUR Lemma 4.1): permanent factorization ⇒ conditional uncorrelatedness
    have huncorr := (lemma_4_1_from_perm_factorization hm μ W w0 X Y hw0 hw0m hX hY hdecomp
      mFree Kin Kout fIn fOut hZin hZout hEXY hEX hEY).1
    -- Step 2 (OUR Lemma 4.2): multiscale closed-cycle refinement ⇒ fine excess ≤ C0 / n
    obtain ⟨hJ1, hr_ge, _⟩ := hgrid.2.2.2 hbr
    have hfine_excess : ∫ ω in E2, (Real.exp (κ0 * Ifine ω) - 1) ∂μ ≤ C0 / (n_nat : ℝ) :=
      lemma_4_2_full μ (gridJ b0 A K (boxS ρ p.2) rstar) hJ1 G hG hGmono I hI0 hIm
        hIbdd Ifine (hIfm.mono hH le_rfl) hIf0 E2 hE2G b0r C1 C3 c' κ κ0 C0 (n_nat : ℝ)
        hb0r hC1 hC1b0 hC3 hκ0 (hκ0_le.trans (min_le_left _ _)) (hκ0_le.trans (min_le_right _ _))
        hfine_le hstep hcoarse
    -- Step 3 (OUR Prop 4.3(i)): identical F-marginals ⇒ E[(L1 - L0) E[X | F]] = 0
    have hmarg0 : ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0 :=
      prop_4_3_i_proof hm μ X L0 L1 hX hL0 hL1 hmarg
    -- Step 4 (OUR Prop 4.3(ii)): unpinned overlap algebra + quantifier-order assembly ⇒ chi² ≤ C0 / n
    have hCr_nn : 0 ≤ 2 * (C4 + 1) * Cr * s03 := by
      rw [mul_assoc (2 * (C4 + 1)) Cr s03]
      exact mul_nonneg (by linarith) hCr0
    have hchi0 : ∫ ω, (L0 ω - 1) ^ 2 ∂μ ≤ C0 / (n_nat : ℝ) :=
      prop_4_3_ii_assembly μ H hH E2 hE2H Ifine A0 q0 hIf0 hIfm hIfbdd hA0m hq0m hq0I
        G2 c1 (gridR b0 A K (boxS ρ p.2) rstar) rstar (2 * (C4 + 1) * Cr) s03 κ0 C0 (n_nat : ℝ)
        (∫ ω, (L0 ω - 1) ^ 2 ∂μ) hG2 hc1 hrstar hr_ge
        hCr_nn hκ0 hrstar_large (by linarith)
        (fun ω hω => (hA0_bd ω hω).1)
        (fun ω hω => by
          have h := unpinned_overlap_algebra hCr0 hCr2 hC4 (hIf0 ω) hG2
            (hA0_bd ω hω).2.1 (hq0I ω) (hA0_bd ω hω).2.2
          simpa [mul_assoc] using h)
        hcoinc0 hchi0_eq hfine_excess
    have hchi1 : ∫ ω, (L1 ω - 1) ^ 2 ∂μ ≤ C0 / (n_nat : ℝ) :=
      prop_4_3_ii_assembly μ H hH E2 hE2H Ifine A1 q1 hIf0 hIfm hIfbdd hA1m hq1m hq1I
        G2 c1 (gridR b0 A K (boxS ρ p.2) rstar) rstar (2 * (C4 + 1) * Cr) s03 κ0 C0 (n_nat : ℝ)
        (∫ ω, (L1 ω - 1) ^ 2 ∂μ) hG2 hc1 hrstar hr_ge
        hCr_nn hκ0 hrstar_large (by linarith)
        (fun ω hω => (hA1_bd ω hω).1)
        (fun ω hω => by
          have h := unpinned_overlap_algebra hCr0 hCr2 hC4 (hIf0 ω) hG2
            (hA1_bd ω hω).2.1 (hq1I ω) (hA1_bd ω hω).2.2
          simpa [mul_assoc] using h)
        hcoinc1 hchi1_eq hfine_excess
    have hsub_pt : SubcriticalInputs (fun θ => (partitionFunction3 v p.2 T p.1 θ).re) p.1 (boxS ρ p.2)
        cConst (betaR ρ T) C0 (n_nat : ℝ) := by
      refine ⟨Ω, m₀, m, μ, W, w0, X, Y, L0, L1, ?_⟩
      exact ⟨hprob, hm, hWmeas, hZ0, hZ_eq, hint, hmgf, hdecomp, hw0m, hw0, hX, hY, huncorr,
        hL0, hL1, hchi0, hchi1, hmarg0, hshift⟩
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
