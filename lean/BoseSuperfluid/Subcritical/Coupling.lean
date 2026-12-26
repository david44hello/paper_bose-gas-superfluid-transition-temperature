-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Subcritical.Prop43
public import BoseSuperfluid.Proofs.Encounters
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Path-Space Coupling Theorems

Proves all of this paper's Section 4 path-space coupling steps directly from the cited `[Pri26]`
inputs in `PriceSubcriticalInputs`:

1. `compProd_map_coarse_eq`, `compProd_prod_map_coarse_eq`: transfer of the unconditional
   Proposition 3.1 rejection bound (`≤ 1/2`) and coarse encounter excess (`≤ C_route / n`)
   directly to the multiscale selection kernel `ν_sel` (zero assumption on `I_J`).
2. `fine_encounter_le_level1`: unconditional 3D discrete-torus geometry bound
   `I_fine ≤ (61^3 * C_2) * b_0 * I_1` for `b_0 > 30`.
3. `condExp_lemma_4_2_step`: conditional per-level zero-terminal-charge MGF bound (4.7) deduced
   from Price's non-terminal color-class decomposition via `lemma_4_2_step_proof`.
4. `coupled_marginal_eq`, `coupled_winding_shift`: Proposition 4.3(i) — equal `𝓕`-marginals
   from `πF ∘ Φ₁ = πF ∘ Φ₀` and incoming winding shift `E[(L₁ - L₀) X] ≥ 1/2` via
   `cyclic_short_lift_sum` and Proposition 3.1's acceptance bound.
5. `two_draw_chi2_fiber`, `two_draw_chi2_eq`: exact two-draw chi-square identity
   `E[(L_i - 1)²] = E[1_{E₂}(A_i - 1)]` via Fubini and `Measure.compProd`.
6. `card_image_inter_eq_filter`, `card_inter_le_encounterCount`, `label_coincidence_condExp_le`:
   coincidence count bound `q ≤ I_fine` and conditional MGF bound
   `E[G_2^q | H] ≤ exp(G_2 / (c_1 r) * I_fine)` via `label_coincidence_prod_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical

namespace BoseSuperfluid.Subcritical

open Routes

/-! ## 1. Coarse Proposition 3.1 transfer to `μE ⊗ₘ ν_sel` and `μE ⊗ₘ (ν_sel ×ₖ ν_sel)` -/

/-- Pushing `μE ⊗ₘ ν_sel` forward along `(ωe, ξ) ↦ (ωe, coarseAux ξ)` recovers `μE.prod ν_c`
whenever every fiber `(ν_sel ωe).map coarseAux = ν_c`. -/
theorem compProd_map_coarse_eq {ΩE Sel Aux : Type*}
    [MeasurableSpace ΩE] [MeasurableSpace Sel] [MeasurableSpace Aux]
    (μE : Measure ΩE) [IsProbabilityMeasure μE]
    (ν_sel : Kernel ΩE Sel) [IsMarkovKernel ν_sel]
    (ν_c : Measure Aux) [IsProbabilityMeasure ν_c]
    (coarseAux : Sel → Aux) (hcm : Measurable coarseAux)
    (hmap : ∀ ωe, (ν_sel ωe).map coarseAux = ν_c) :
    (μE.compProd ν_sel).map (Prod.map id coarseAux) = μE.prod ν_c := by
  refine Measure.ext fun s hs => ?_
  have hf : Measurable (Prod.map (id : ΩE → ΩE) coarseAux) := measurable_id.prodMap hcm
  rw [Measure.map_apply hf hs, Measure.compProd_apply (hf hs), Measure.prod_apply hs]
  refine lintegral_congr fun ωe => ?_
  have hpre : Prod.mk ωe ⁻¹' (Prod.map id coarseAux ⁻¹' s) =
      coarseAux ⁻¹' (Prod.mk ωe ⁻¹' s) := by ext ξ; rfl
  rw [hpre, ← Measure.map_apply hcm (measurable_prodMk_left hs), hmap ωe]

/-- Pushing `μE ⊗ₘ (ν_sel ×ₖ ν_sel)` forward along `(ωe, (ξ₁, ξ₂)) ↦ (ωe, (coarseAux ξ₁, coarseAux ξ₂))`
recovers `μE.prod (ν_c.prod ν_c)`. -/
theorem compProd_prod_map_coarse_eq {ΩE Sel Aux : Type*}
    [MeasurableSpace ΩE] [MeasurableSpace Sel] [MeasurableSpace Aux]
    (μE : Measure ΩE) [IsProbabilityMeasure μE]
    (ν_sel : Kernel ΩE Sel) [IsMarkovKernel ν_sel]
    (ν_c : Measure Aux) [IsProbabilityMeasure ν_c]
    (coarseAux : Sel → Aux) (hcm : Measurable coarseAux)
    (hmap : ∀ ωe, (ν_sel ωe).map coarseAux = ν_c) :
    (μE.compProd (ν_sel.prod ν_sel)).map (Prod.map id (Prod.map coarseAux coarseAux)) =
      μE.prod (ν_c.prod ν_c) := by
  refine compProd_map_coarse_eq μE (ν_sel.prod ν_sel) (ν_c.prod ν_c)
    (Prod.map coarseAux coarseAux) (hcm.prodMap hcm) (fun ωe => ?_)
  rw [Kernel.prod_apply, ← Measure.map_prod_map _ _ hcm hcm, hmap ωe]

/-! ## 2. Fine-to-level-1 encounter comparison `I_fine ≤ (61^3 * C₂) * b₀ * I₁` -/

private lemma zmod_div_dist_step {n₁ b0 R : ℕ} [NeZero n₁] [NeZero b0]
    (hRb : R < b0) (x y : ZMod (n₁ * b0)) (h : ZMod.val (y - x) ≤ R) :
    min (ZMod.val (((x.val / b0 : ℕ) : ZMod n₁) - ((y.val / b0 : ℕ) : ZMod n₁)))
        (ZMod.val (((y.val / b0 : ℕ) : ZMod n₁) - ((x.val / b0 : ℕ) : ZMod n₁))) ≤ 1 := by
  have : NeZero (n₁ * b0) := ⟨Nat.mul_ne_zero (NeZero.ne n₁) (NeZero.ne b0)⟩
  have hn1 : 0 < n₁ := Nat.pos_of_ne_zero (NeZero.ne n₁)
  have hb0 : 0 < b0 := Nat.pos_of_ne_zero (NeZero.ne b0)
  set d := ZMod.val (y - x)
  have hd : d < b0 := lt_of_le_of_lt h hRb
  have hx : x.val < n₁ * b0 := ZMod.val_lt x
  have hy_eq : y.val = (x.val + d) % (n₁ * b0) := by
    have h1 : ((x.val + d : ℕ) : ZMod (n₁ * b0)) = y := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [← h1, ZMod.val_natCast]
  have hone_le : ZMod.val (1 : ZMod n₁) ≤ 1 := by
    have : ZMod.val ((1 : ℕ) : ZMod n₁) = 1 % n₁ := ZMod.val_natCast (n := n₁) 1
    simpa using this.le.trans (Nat.mod_le 1 n₁)
  by_cases hwrap : x.val + d < n₁ * b0
  · rw [Nat.mod_eq_of_lt hwrap] at hy_eq
    have hq_ge : x.val / b0 ≤ y.val / b0 := by
      rw [hy_eq]; exact Nat.div_le_div_right (Nat.le_add_right _ _)
    have hq_le : y.val / b0 ≤ x.val / b0 + 1 := by
      rw [hy_eq]
      have h1 : x.val + d < (x.val / b0 + 2) * b0 := by
        have := Nat.div_add_mod x.val b0
        have := Nat.mod_lt x.val hb0
        nlinarith
      have h2 := (Nat.div_lt_iff_lt_mul hb0).2 h1
      omega
    have hcases : y.val / b0 = x.val / b0 ∨ y.val / b0 = x.val / b0 + 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, sub_self, ZMod.val_zero]; exact min_le_of_left_le (Nat.zero_le 1)
    · rw [h1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
      exact min_le_of_right_le hone_le
  · push Not at hwrap
    have hlt2 : x.val + d < 2 * (n₁ * b0) := by
      have : d < n₁ * b0 := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left b0 hn1)
      omega
    have hy_sub : y.val = x.val + d - n₁ * b0 := by
      calc y.val = (x.val + d) % (n₁ * b0) := hy_eq
        _ = ((x.val + d - n₁ * b0) + n₁ * b0) % (n₁ * b0) := by rw [Nat.sub_add_cancel hwrap]
        _ = x.val + d - n₁ * b0 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hy_div : y.val / b0 = 0 := Nat.div_eq_of_lt (by rw [hy_sub]; omega)
    have hx_div : x.val / b0 = n₁ - 1 := by
      have hge : (n₁ - 1) * b0 ≤ x.val := by
        have : (n₁ - 1) * b0 + b0 = n₁ * b0 := by
          cases n₁ with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      have h1 : n₁ - 1 ≤ x.val / b0 := (Nat.le_div_iff_mul_le hb0).2 hge
      have h2 : x.val / b0 < n₁ := (Nat.div_lt_iff_lt_mul hb0).2 hx
      omega
    rw [hy_div, hx_div, Nat.cast_zero, zero_sub]
    have hneg : -((n₁ - 1 : ℕ) : ZMod n₁) = (1 : ZMod n₁) := by
      rw [neg_eq_iff_add_eq_zero]
      have h1 : (1 : ZMod n₁) + ((n₁ - 1 : ℕ) : ZMod n₁) = ((n₁ : ℕ) : ZMod n₁) := by
        rw [show (1 : ZMod n₁) = ((1 : ℕ) : ZMod n₁) from Nat.cast_one.symm, ← Nat.cast_add,
          Nat.add_sub_cancel' hn1]
      rw [add_comm, h1, ZMod.natCast_self]
    rw [hneg]
    exact min_le_of_right_le hone_le

/-- If two fine cubes on `(ℤ / (n₁ * b₀) ℤ)³` lie at torus `ℓ_∞` distance `≤ R < b₀`,
then their level-1 parent cubes on `(ℤ / n₁ ℤ)³` lie at torus `ℓ_∞` distance `≤ 1`. -/
theorem torusDist_parent_le_one {n₁ b0 R : ℕ} [NeZero n₁] [NeZero b0]
    (hRb : R < b0) (v v' : Lorus (n₁ * b0))
    (h : @torusDist (n₁ * b0) ⟨Nat.mul_ne_zero (NeZero.ne n₁) (NeZero.ne b0)⟩ v v' ≤ R) :
    torusDist (parentCube b0 v) (parentCube b0 v') ≤ 1 := by
  have : NeZero (n₁ * b0) := ⟨Nat.mul_ne_zero (NeZero.ne n₁) (NeZero.ne b0)⟩
  unfold torusDist at h ⊢
  rw [Finset.sup_le_iff] at h ⊢
  intro c hc
  have hcR := h c hc
  dsimp only [parentCube]
  rcases le_total (ZMod.val (v c - v' c)) (ZMod.val (v' c - v c)) with hle | hle
  · rw [min_eq_left hle] at hcR
    have := zmod_div_dist_step hRb (v' c) (v c) hcR
    rwa [min_comm] at this
  · rw [min_eq_right hle] at hcR
    exact zmod_div_dist_step hRb (v c) (v' c) hcR

/-- Every torus `ℓ_∞` ball of radius `R` on `(ℤ / nf ℤ)³` has at most `(2R + 1)³` vertices. -/
theorem card_torusBall_le {nf : ℕ} [NeZero nf] (R : ℕ) (v : Lorus nf) :
    (Finset.univ.filter fun v' : Lorus nf => torusDist v v' ≤ R).card ≤ (2 * R + 1) ^ 3 := by
  let f : (Fin 3 → Fin (2 * R + 1)) → Lorus nf :=
    fun p c => v c + ((p c : ℕ) : ZMod nf) - (R : ZMod nf)
  have hsub : (Finset.univ.filter fun v' : Lorus nf => torusDist v v' ≤ R) ⊆
      Finset.univ.image f := by
    intro v' hv'
    rw [Finset.mem_filter] at hv'
    have hdist := hv'.2
    unfold torusDist at hdist
    rw [Finset.sup_le_iff] at hdist
    rw [Finset.mem_image]
    have hcoord : ∀ c : Fin 3, ∃ k : Fin (2 * R + 1),
        v c + ((k : ℕ) : ZMod nf) - (R : ZMod nf) = v' c := by
      intro c
      have hc := hdist c (Finset.mem_univ c)
      rcases le_total (ZMod.val (v c - v' c)) (ZMod.val (v' c - v c)) with hle | hle
      · rw [min_eq_left hle] at hc
        refine ⟨⟨R - ZMod.val (v c - v' c), by omega⟩, ?_⟩
        dsimp only
        rw [Nat.cast_sub hc, ZMod.natCast_zmod_val]; ring
      · rw [min_eq_right hle] at hc
        refine ⟨⟨R + ZMod.val (v' c - v c), by omega⟩, ?_⟩
        dsimp only
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    refine ⟨fun c => Classical.choose (hcoord c), Finset.mem_univ _, ?_⟩
    funext c
    exact Classical.choose_spec (hcoord c)
  calc (Finset.univ.filter fun v' : Lorus nf => torusDist v v' ≤ R).card
      ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 3 → Fin (2 * R + 1))).card := Finset.card_image_le
    _ = (2 * R + 1) ^ 3 := by simp

/-- **Fine-to-level-1 encounter bound (`I_fine ≤ (61³ C₂) b₀ I₁`)**:
for `b₀ > 30`, if every fine cube of `γ, γ'` lies inside a visited level-1 parent of `π₁, π₁'`
and `γ` visits at most `C₂ b₀` fine cubes in each level-1 parent, then
`encounterCount 30 γ γ' ≤ (61³ * C₂) * b₀ * encounterCount 1 π₁ π₁'`. -/
theorem fine_encounter_le_level1 {n₁ b0 : ℕ} [NeZero n₁] [NeZero b0] (hb0 : 30 < b0)
    (γ γ' : List (Lorus (n₁ * b0))) (π₁ π₁' : List (Lorus n₁))
    (hsub : ∀ v ∈ γ, parentCube b0 v ∈ π₁)
    (hsub' : ∀ v' ∈ γ', parentCube b0 v' ∈ π₁')
    (C2 : ℝ) (_hC2 : 0 ≤ C2)
    (hcap : ∀ B ∈ π₁, ((γ.toFinset.filter fun v => parentCube b0 v = B).card : ℝ) ≤ C2 * (b0 : ℝ)) :
    (@encounterCount (n₁ * b0) ⟨Nat.mul_ne_zero (NeZero.ne n₁) (NeZero.ne b0)⟩ 30 γ γ' : ℝ) ≤
      ((61 ^ 3 : ℝ) * C2) * (b0 : ℝ) * (encounterCount 1 π₁ π₁' : ℝ) := by
  have : NeZero (n₁ * b0) := ⟨Nat.mul_ne_zero (NeZero.ne n₁) (NeZero.ne b0)⟩
  set P := (π₁.toFinset ×ˢ π₁'.toFinset).filter fun p => torusDist p.1 p.2 ≤ 1
  set F := (γ.toFinset ×ˢ γ'.toFinset).filter fun p => torusDist p.1 p.2 ≤ 30
  have hcover : F ⊆ P.biUnion fun p =>
      (γ.toFinset.filter fun v => parentCube b0 v = p.1).biUnion fun v =>
        (Finset.univ.filter fun v' : Lorus (n₁ * b0) => torusDist v v' ≤ 30).image fun v' => (v, v') := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hq
    rw [Finset.mem_biUnion]
    refine ⟨(parentCube b0 q.1, parentCube b0 q.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_toFinset]
      exact ⟨⟨hsub q.1 hq.1.1, hsub' q.2 hq.1.2⟩, torusDist_parent_le_one hb0 q.1 q.2 hq.2⟩
    · rw [Finset.mem_biUnion]
      refine ⟨q.1, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hq.1.1, rfl⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨q.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
  have hcard_nat : F.card ≤ ∑ p ∈ P,
      ((γ.toFinset.filter fun v => parentCube b0 v = p.1).card * (2 * 30 + 1) ^ 3) := by
    calc F.card
        ≤ (P.biUnion _).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ P, ((γ.toFinset.filter fun v => parentCube b0 v = p.1).biUnion fun v =>
            (Finset.univ.filter fun v' : Lorus (n₁ * b0) => torusDist v v' ≤ 30).image fun v' =>
              (v, v')).card := Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, ∑ v ∈ γ.toFinset.filter (fun v => parentCube b0 v = p.1),
            ((Finset.univ.filter fun v' : Lorus (n₁ * b0) => torusDist v v' ≤ 30).image fun v' =>
              (v, v')).card := Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, ∑ _v ∈ γ.toFinset.filter (fun v => parentCube b0 v = p.1), (2 * 30 + 1) ^ 3 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun v _ =>
            Finset.card_image_le.trans (card_torusBall_le 30 v)
      _ = ∑ p ∈ P, ((γ.toFinset.filter fun v => parentCube b0 v = p.1).card * (2 * 30 + 1) ^ 3) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
  have hcard_real : (F.card : ℝ) ≤ ∑ p ∈ P,
      (((γ.toFinset.filter fun v => parentCube b0 v = p.1).card : ℝ) * (61 ^ 3 : ℝ)) := by
    have h1 := (Nat.cast_le (α := ℝ)).2 hcard_nat
    push_cast at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
    ring
  calc (encounterCount 30 γ γ' : ℝ)
      = (F.card : ℝ) := rfl
    _ ≤ ∑ p ∈ P, (((γ.toFinset.filter fun v => parentCube b0 v = p.1).card : ℝ) * (61 ^ 3 : ℝ)) :=
        hcard_real
    _ ≤ ∑ _p ∈ P, ((C2 * (b0 : ℝ)) * (61 ^ 3 : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : p.1 ∈ π₁ := by
          rw [Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hp
          exact hp.1.1
        exact mul_le_mul_of_nonneg_right (hcap p.1 hp1) (by positivity)
    _ = ((61 ^ 3 : ℝ) * C2) * (b0 : ℝ) * (encounterCount 1 π₁ π₁' : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (P.card : ℝ) * ((C2 * (b0 : ℝ)) * (61 ^ 3 : ℝ)) =
          ((61 ^ 3 : ℝ) * C2) * (b0 : ℝ) * (P.card : ℝ)
        ring

/-! ## 3. Conditional per-level zero-terminal-charge bound (4.7) via `lemma_4_2_step_proof` -/

/-- **Per-level zero-terminal-charge bound (4.7)**:
applies `lemma_4_2_step_proof` under `condExpKernel μ G ω` to derive
`μ[exp(z * I_prev) | G] ≤ᵐ exp((e * M * A / b₀) * z * I_curr)` for all `0 ≤ z ≤ (M * B)⁻¹ / b₀`. -/
theorem condExp_lemma_4_2_step {Ω : Type*} {G m₀ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ] (hG : G ≤ m₀)
    (M : ℕ) (hM : 0 < M) (I_prev : Ω → ℝ) (I_curr : Ω → ℕ)
    (hIprev_m : Measurable[m₀] I_prev) (_hIprev_nn : ∀ ω, 0 ≤ I_prev ω)
    (hIprev_bdd : ∃ K : ℝ, ∀ ω, I_prev ω ≤ K)
    (A B b0 : ℝ) (hb0 : 0 < b0) (_hA : 0 ≤ A) (hB : 0 < B)
    (hcolor : ∀ᵐ ω ∂μ,
      ∃ X : Fin M → Fin (I_curr ω) → Ω → ℝ,
        (∀ c i, Measurable[m₀] (X c i)) ∧
        (∀ c, iIndepFun (X c) (condExpKernel μ G ω)) ∧
        (∀ c i ω', 0 ≤ X c i ω') ∧
        (∀ c i ω', X c i ω' ≤ B * b0) ∧
        (∀ c i, ∫ ω', X c i ω' ∂(condExpKernel μ G ω) ≤ A / b0) ∧
        (∀ᵐ ω' ∂(condExpKernel μ G ω), I_prev ω' ≤ ∑ c, ∑ i, X c i ω'))
    (z : ℝ) (hz : 0 ≤ z) (hz_small : z ≤ ((M : ℝ) * B)⁻¹ / b0) :
    μ[fun ω => Real.exp (z * I_prev ω) | G] ≤ᵐ[μ]
      fun ω => Real.exp (Real.exp 1 * (M : ℝ) * A / b0 * z * (I_curr ω : ℝ)) := by
  obtain ⟨K, hK⟩ := hIprev_bdd
  have hint_all : Integrable (fun ω => Real.exp (z * I_prev ω)) μ := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hIprev_m.const_mul z)).aestronglyMeasurable
      (Real.exp (z * K)) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hK ω) hz)
  have hce := condExp_ae_eq_integral_condExpKernel hG hint_all
  have hsmall : ((M : ℝ) * z) * (B * b0) ≤ 1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMBpos : 0 < (M : ℝ) * B := mul_pos hMpos hB
    have h1 : z * b0 ≤ ((M : ℝ) * B)⁻¹ := (le_div_iff₀ hb0).1 hz_small
    calc ((M : ℝ) * z) * (B * b0) = ((M : ℝ) * B) * (z * b0) := by ring
      _ ≤ ((M : ℝ) * B) * ((M : ℝ) * B)⁻¹ := mul_le_mul_of_nonneg_left h1 hMBpos.le
      _ = 1 := mul_inv_cancel₀ hMBpos.ne'
  filter_upwards [hce, hcolor] with ω hω ⟨X, hXm, hXi, hXnn, hXdet, hXmean, hI_le⟩
  rw [hω]
  let ν : Measure[m₀] Ω := condExpKernel μ G ω
  have hInt1 : Integrable (fun ω' => Real.exp (z * I_prev ω')) ν := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hIprev_m.const_mul z)).aestronglyMeasurable
      (Real.exp (z * K)) (Eventually.of_forall fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hK ω') hz)
  have hXsum_m : Measurable[m₀] (fun ω' => ∑ c : Fin M, ∑ i : Fin (I_curr ω), X c i ω') :=
    Finset.measurable_sum _ fun c _ => Finset.measurable_sum _ fun i _ => hXm c i
  have hInt2 : Integrable (fun ω' => Real.exp (z * ∑ c : Fin M, ∑ i : Fin (I_curr ω), X c i ω')) ν := by
    refine Integrable.of_bound (Real.measurable_exp.comp (hXsum_m.const_mul z)).aestronglyMeasurable
      (Real.exp (z * ((M : ℝ) * (I_curr ω : ℝ) * (B * b0)))) (Eventually.of_forall fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hz)
    calc ∑ c : Fin M, ∑ i : Fin (I_curr ω), X c i ω'
        ≤ ∑ _c : Fin M, ∑ _i : Fin (I_curr ω), (B * b0) :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => hXdet c i ω'
      _ = (M : ℝ) * (I_curr ω : ℝ) * (B * b0) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hmono : ∫ ω', Real.exp (z * I_prev ω') ∂ν ≤
      ∫ ω', Real.exp (z * ∑ c : Fin M, ∑ i : Fin (I_curr ω), X c i ω') ∂ν := by
    refine integral_mono_ae hInt1 hInt2 ?_
    filter_upwards [hI_le] with ω' hω'
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω' hz)
  exact hmono.trans (lemma_4_2_step_proof ν M (I_curr ω) hM X hXm hXi A B b0 z hb0 hz hsmall
    hXnn hXdet hXmean)

/-! ## 4. Proposition 4.3(i): equal `𝓕`-marginals and `≥ 1/2` incoming winding shift -/

private lemma integral_withDensity_map_eq {Ω Ωc : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωc]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μc : Measure Ωc) [IsProbabilityMeasure μc]
    {Φ : Ωc → Ω} (hΦ : Measurable Φ)
    {L : Ω → ℝ} (hLm : Measurable L) (hL0 : ∀ x, 0 ≤ L x)
    (hmap : μc.map Φ = μ.withDensity (fun x => ENNReal.ofReal (L x)))
    {f : Ω → ℝ} (hf : Measurable f) :
    ∫ ωc, f (Φ ωc) ∂μc = ∫ x, L x * f x ∂μ := by
  have h1 : ∫ ωc, f (Φ ωc) ∂μc = ∫ x, f x ∂(μc.map Φ) :=
    (integral_map hΦ.aemeasurable hf.aestronglyMeasurable).symm
  have hof : Measurable (fun x => ENNReal.ofReal (L x)) := ENNReal.measurable_ofReal.comp hLm
  rw [h1, hmap, integral_withDensity_eq_integral_toReal_smul hof
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hL0 x), smul_eq_mul]

/-- **Proposition 4.3(i), equal `𝓕`-marginals**:
if Copy 0 (`Φ₀`) and Copy 1 (`Φ₁`) on the coupled space `(Ωc, μc)` have Radon–Nikodym densities
`L₀, L₁` w.r.t. `μ` and agree on `πF` (`πF ∘ Φ₁ = πF ∘ Φ₀`), then `∫_s L₁ ∂μ = ∫_s L₀ ∂μ`
for every `s` measurable in `m = comap πF mF`. -/
theorem coupled_marginal_eq {Ω FSpace Ωc : Type*}
    {m₀ : MeasurableSpace Ω} [MeasurableSpace FSpace] [MeasurableSpace Ωc]
    (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (μc : Measure Ωc) [IsProbabilityMeasure μc]
    (πF : Ω → FSpace) (hπF : Measurable[m₀] πF)
    (Φ0 Φ1 : Ωc → Ω) (hΦ0 : Measurable Φ0) (hΦ1 : Measurable Φ1)
    (L0 L1 : Ω → ℝ) (hL0m : Measurable[m₀] L0) (hL1m : Measurable[m₀] L1)
    (hL0_nn : ∀ x, 0 ≤ L0 x) (hL1_nn : ∀ x, 0 ≤ L1 x)
    (hL0_int : Integrable L0 μ) (hL1_int : Integrable L1 μ)
    (hmap0 : μc.map Φ0 = μ.withDensity (fun x => ENNReal.ofReal (L0 x)))
    (hmap1 : μc.map Φ1 = μ.withDensity (fun x => ENNReal.ofReal (L1 x)))
    (hF_eq : ∀ ωc, πF (Φ1 ωc) = πF (Φ0 ωc)) :
    ∀ s, MeasurableSet[MeasurableSpace.comap πF inferInstance] s →
      ∫ x in s, L1 x ∂μ = ∫ x in s, L0 x ∂μ := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hs
  have hs0 : MeasurableSet[m₀] (πF ⁻¹' t) := hπF ht
  have hpre_eq : Φ1 ⁻¹' (πF ⁻¹' t) = Φ0 ⁻¹' (πF ⁻¹' t) := by
    ext ωc; simp [hF_eq ωc]
  have heval : ∀ (Φ : Ωc → Ω) (hΦ : Measurable Φ) (L : Ω → ℝ) (hLm : Measurable[m₀] L)
      (hLnn : ∀ x, 0 ≤ L x) (hLint : Integrable L μ)
      (hmap : μc.map Φ = μ.withDensity (fun x => ENNReal.ofReal (L x))),
      ∫ x in πF ⁻¹' t, L x ∂μ = μc.real (Φ ⁻¹' (πF ⁻¹' t)) := by
    intro Φ hΦ L hLm hLnn hLint hmap
    rw [Measure.real, ← Measure.map_apply hΦ hs0, hmap,
      withDensity_apply _ hs0,
      ← ofReal_integral_eq_lintegral_ofReal hLint.integrableOn (Eventually.of_forall hLnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs0 fun x _ => hLnn x)]
  rw [heval Φ1 hΦ1 L1 hL1m hL1_nn hL1_int hmap1,
      heval Φ0 hΦ0 L0 hL0m hL0_nn hL0_int hmap0, hpre_eq]

/-- **Proposition 4.3(i), incoming winding shift `E[(L₁ - L₀) X] ≥ 1/2`**:
on acceptance, applies `cyclic_short_lift_sum` to prove `X(Φ₁ ωc) - X(Φ₀ ωc) = 1`; on rejection,
`Φ₁ ωc = Φ₀ ωc` gives `0`; combined with the rejection bound `μc.real Accᶜ ≤ 1/2` (from
Proposition 3.1), yields `1/2 ≤ ∫ (L₁ - L₀) * X ∂μ`. -/
theorem coupled_winding_shift {Ω ΩE Sel Ωc : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ΩE] [MeasurableSpace Sel] [MeasurableSpace Ωc]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μc : Measure Ωc) [IsProbabilityMeasure μc]
    {nf : ℕ} [NeZero nf] (hnf : 41 ≤ nf) {r S : ℝ} (hr : 0 < r) (hS : S = (nf : ℝ) * r)
    (Φ0 Φ1 : Ωc → Ω) (hΦ0 : Measurable Φ0) (hΦ1 : Measurable Φ1)
    (sel_c : Ωc → ΩE × Sel) (hsel : Measurable sel_c)
    (Acc : Set (ΩE × Sel)) (hAcc : MeasurableSet Acc)
    (γ_fine : ΩE → Sel → List (Lorus nf))
    (hγ_good : ∀ x ∈ Acc, IsGoodWindingCycle ∅ (γ_fine x.1 x.2))
    (L0 L1 X : Ω → ℝ) (hL0m : Measurable L0) (hL1m : Measurable L1) (hXm : Measurable X)
    (hL0_nn : ∀ x, 0 ≤ L0 x) (hL1_nn : ∀ x, 0 ≤ L1 x)
    (hL0X_int : Integrable (fun x => L0 x * X x) μ)
    (hL1X_int : Integrable (fun x => L1 x * X x) μ)
    (hmap0 : μc.map Φ0 = μ.withDensity (fun x => ENNReal.ofReal (L0 x)))
    (hmap1 : μc.map Φ1 = μ.withDensity (fun x => ENNReal.ofReal (L1 x)))
    (hrej_prob : μc.real (sel_c ⁻¹' Acc)ᶜ ≤ 1 / 2)
    (hrej_eq : ∀ ωc, sel_c ωc ∉ Acc → Φ1 ωc = Φ0 ωc)
    (hacc_shift : ∀ ωc, sel_c ωc ∈ Acc →
      let γ := γ_fine (sel_c ωc).1 (sel_c ωc).2
      ∃ (hγ : γ ≠ []) (U : Fin γ.length → Space3) (u : Fin γ.length → Fin 3 → ℤ),
        (∀ j : Fin γ.length, inFineCube r (γ[j.val]'j.isLt) (U j)) ∧
        (∀ j : Fin γ.length,
          let jnext : Fin γ.length :=
            ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ)⟩
          ‖(U jnext + period3 S (u j)) - U j‖ ≤ 6 * r) ∧
        X (Φ1 ωc) - X (Φ0 ωc) = S⁻¹ * ∑ j : Fin γ.length,
          let jnext : Fin γ.length :=
            ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ)⟩
          ((U jnext + period3 S (u j)) - U j) 0) :
    1 / 2 ≤ ∫ x, (L1 x - L0 x) * X x ∂μ := by
  have hSpos : 0 < S := by
    rw [hS]; have : (0 : ℝ) < (nf : ℝ) := by exact_mod_cast (by omega : 0 < nf)
    positivity
  have hX0_int : Integrable (fun ωc => X (Φ0 ωc)) μc := by
    have hm0 : Measurable (fun x => Real.toNNReal (L0 x)) :=
      continuous_real_toNNReal.measurable.comp hL0m
    have h1 : Integrable X (μ.withDensity (fun x => ENNReal.ofReal (L0 x))) := by
      change Integrable X (μ.withDensity (fun x => ((Real.toNNReal (L0 x) : NNReal) : ℝ≥0∞)))
      rw [integrable_withDensity_iff_integrable_smul₀ hm0.aemeasurable]
      exact hL0X_int.congr (Eventually.of_forall fun x => by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hL0_nn x)])
    exact (integrable_map_measure hXm.aestronglyMeasurable hΦ0.aemeasurable).1 (hmap0.symm ▸ h1)
  have hX1_int : Integrable (fun ωc => X (Φ1 ωc)) μc := by
    have hm1 : Measurable (fun x => Real.toNNReal (L1 x)) :=
      continuous_real_toNNReal.measurable.comp hL1m
    have h1 : Integrable X (μ.withDensity (fun x => ENNReal.ofReal (L1 x))) := by
      change Integrable X (μ.withDensity (fun x => ((Real.toNNReal (L1 x) : NNReal) : ℝ≥0∞)))
      rw [integrable_withDensity_iff_integrable_smul₀ hm1.aemeasurable]
      exact hL1X_int.congr (Eventually.of_forall fun x => by
        simp [NNReal.smul_def, Real.coe_toNNReal _ (hL1_nn x)])
    exact (integrable_map_measure hXm.aestronglyMeasurable hΦ1.aemeasurable).1 (hmap1.symm ▸ h1)
  have hdiff_eq : (fun ωc => X (Φ1 ωc) - X (Φ0 ωc)) =
      (sel_c ⁻¹' Acc).indicator (fun _ => (1 : ℝ)) := by
    ext ωc
    by_cases hmem : sel_c ωc ∈ Acc
    · rw [Set.indicator_of_mem (show ωc ∈ sel_c ⁻¹' Acc from hmem)]
      obtain ⟨hγ, U, u, hU, hu, hshift⟩ := hacc_shift ωc hmem
      have hgood := hγ_good (sel_c ωc) hmem
      have hsum := cyclic_short_lift_sum hnf hr hgood U hU u (fun j => by simpa [← hS] using hu j)
      rw [hshift]
      have hsum' : (∑ j : Fin (γ_fine (sel_c ωc).1 (sel_c ωc).2).length,
          let jnext : Fin (γ_fine (sel_c ωc).1 (sel_c ωc).2).length :=
            ⟨(j.val + 1) % (γ_fine (sel_c ωc).1 (sel_c ωc).2).length,
              Nat.mod_lt _ (List.length_pos_of_ne_nil hγ)⟩
          ((U jnext + period3 S (u j)) - U j) 0) = S := by
        simpa [← hS] using hsum
      rw [hsum', inv_mul_cancel₀ hSpos.ne']
    · rw [Set.indicator_of_notMem (show ωc ∉ sel_c ⁻¹' Acc from hmem), hrej_eq ωc hmem, sub_self]
  have hLHS : ∫ x, (L1 x - L0 x) * X x ∂μ = ∫ ωc, (X (Φ1 ωc) - X (Φ0 ωc)) ∂μc := by
    have hsub_fun : (fun x => (L1 x - L0 x) * X x) = fun x => L1 x * X x - L0 x * X x := by
      ext x; ring
    rw [hsub_fun, integral_sub hL1X_int hL0X_int,
      ← integral_withDensity_map_eq μ μc hΦ1 hL1m hL1_nn hmap1 hXm,
      ← integral_withDensity_map_eq μ μc hΦ0 hL0m hL0_nn hmap0 hXm,
      integral_sub hX1_int hX0_int]
  rw [hLHS, hdiff_eq, integral_indicator (hsel hAcc), setIntegral_const, smul_eq_mul, mul_one]
  have hcompl : μc.real (sel_c ⁻¹' Acc) + μc.real (sel_c ⁻¹' Acc)ᶜ = 1 := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_add_measure_compl (hsel hAcc), measure_univ, ENNReal.toReal_one]
  linarith

/-! ## 5. Proposition 4.3(ii): Two-draw chi-square identity `E[(L_i - 1)²] = E[1_{E₂}(A_i - 1)]` -/

/-- Fiberwise two-draw chi-square identity for a fixed environment:
for any conditional likelihood `R : Sel → M → ℝ` with unit `π`-mass and `R ξ ≡ 1` on rejection,
`L u = ∫ ξ, R ξ u ∂ν` and `A (ξ₁, ξ₂) = ∫ u, R ξ₁ u * R ξ₂ u ∂π` satisfy
`∫ u, (L u - 1)² ∂π = ∫ p in Acc ×ˢ Acc, (A p - 1) ∂(ν.prod ν)`. -/
theorem two_draw_chi2_fiber {Sel M : Type*} [MeasurableSpace Sel] [MeasurableSpace M]
    (ν : Measure Sel) [IsProbabilityMeasure ν]
    (π : Measure M) [IsProbabilityMeasure π]
    (Acc : Set Sel) (hAcc : MeasurableSet Acc)
    (R : Sel → M → ℝ) (hRm : Measurable (Function.uncurry R))
    (K : ℝ) (hK : 0 ≤ K) (hR_bd : ∀ ξ u, 0 ≤ R ξ u ∧ R ξ u ≤ K)
    (hR_mass : ∀ ξ, ∫ u, R ξ u ∂π = 1)
    (hR_rej : ∀ ξ, ξ ∉ Acc → ∀ u, R ξ u = 1) :
    let L : M → ℝ := fun u => ∫ ξ, R ξ u ∂ν
    let A : Sel × Sel → ℝ := fun p => ∫ u, R p.1 u * R p.2 u ∂π
    ∫ u, (L u - 1) ^ 2 ∂π = ∫ p in Acc ×ˢ Acc, (A p - 1) ∂(ν.prod ν) := by
  intro L A
  have hRm_prod : StronglyMeasurable (Function.uncurry R) := hRm.stronglyMeasurable
  have hLm : Measurable L := hRm_prod.integral_prod_left.measurable
  have hL_bd : ∀ u, 0 ≤ L u ∧ L u ≤ K := fun u => by
    have hRu_m : Measurable (fun ξ => R ξ u) := hRm.comp (measurable_id.prodMk measurable_const)
    have hRu_int : Integrable (fun ξ => R ξ u) ν :=
      Integrable.of_bound hRu_m.aestronglyMeasurable K (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bd ξ u).1]; exact (hR_bd ξ u).2)
    refine ⟨integral_nonneg fun ξ => (hR_bd ξ u).1, ?_⟩
    calc L u ≤ ∫ _ξ, K ∂ν := integral_mono hRu_int (integrable_const K) (fun ξ => (hR_bd ξ u).2)
      _ = K := by simp
  have hL_int : Integrable L π :=
    Integrable.of_bound hLm.aestronglyMeasurable K (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL_bd u).1]; exact (hL_bd u).2)
  have hL2_int : Integrable (fun u => L u ^ 2) π :=
    Integrable.of_bound (hLm.pow_const 2).aestronglyMeasurable (K ^ 2) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hL_bd u).1 (hL_bd u).2 2)
  have hR_int_prod : Integrable (Function.uncurry R) (ν.prod π) :=
    Integrable.of_bound hRm.aestronglyMeasurable K (Eventually.of_forall fun p => by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bd p.1 p.2).1]; exact (hR_bd p.1 p.2).2)
  have hL_mean : ∫ u, L u ∂π = 1 := by
    calc ∫ u, (∫ ξ, R ξ u ∂ν) ∂π
        = ∫ ξ, (∫ u, R ξ u ∂π) ∂ν := (integral_integral_swap hR_int_prod).symm
      _ = ∫ _ξ, (1 : ℝ) ∂ν := integral_congr_ae (Eventually.of_forall hR_mass)
      _ = 1 := by simp
  have hL2_eq : ∀ u, L u ^ 2 = ∫ p : Sel × Sel, R p.1 u * R p.2 u ∂(ν.prod ν) := fun u => by
    rw [sq, integral_prod_mul (fun ξ => R ξ u) (fun ξ' => R ξ' u)]
  let F : (Sel × Sel) × M → ℝ := fun x => R x.1.1 x.2 * R x.1.2 x.2
  have hFm : Measurable F :=
    (hRm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (hRm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hF_int : Integrable F ((ν.prod ν).prod π) :=
    Integrable.of_bound hFm.aestronglyMeasurable (K * K) (Eventually.of_forall fun x => by
      have h1 := hR_bd x.1.1 x.2; have h2 := hR_bd x.1.2 x.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_mul h1.2 h2.2 h2.1 hK)
  have hL2_swap : ∫ u, L u ^ 2 ∂π = ∫ p, A p ∂(ν.prod ν) := by
    calc ∫ u, L u ^ 2 ∂π
        = ∫ u, (∫ p : Sel × Sel, R p.1 u * R p.2 u ∂(ν.prod ν)) ∂π :=
          integral_congr_ae (Eventually.of_forall hL2_eq)
      _ = ∫ p : Sel × Sel, (∫ u, R p.1 u * R p.2 u ∂π) ∂(ν.prod ν) :=
          (integral_integral_swap hF_int).symm
  have hAm : Measurable A := hFm.stronglyMeasurable.integral_prod_right.measurable
  have hA_int : Integrable A (ν.prod ν) :=
    Integrable.of_bound hAm.aestronglyMeasurable (K * K) (Eventually.of_forall fun p => by
      have hpu_m : Measurable (fun u => R p.1 u * R p.2 u) :=
        (hRm.comp (measurable_const.prodMk measurable_id)).mul
        (hRm.comp (measurable_const.prodMk measurable_id))
      have hpu_int : Integrable (fun u => R p.1 u * R p.2 u) π :=
        Integrable.of_bound hpu_m.aestronglyMeasurable (K * K) (Eventually.of_forall fun u => by
          have h1 := hR_bd p.1 u; have h2 := hR_bd p.2 u
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
          exact mul_le_mul h1.2 h2.2 h2.1 hK)
      have hA_nn : 0 ≤ A p := integral_nonneg fun u => mul_nonneg (hR_bd p.1 u).1 (hR_bd p.2 u).1
      rw [Real.norm_eq_abs, abs_of_nonneg hA_nn]
      calc A p ≤ ∫ _u, (K * K) ∂π :=
            integral_mono hpu_int (integrable_const _) fun u =>
              mul_le_mul (hR_bd p.1 u).2 (hR_bd p.2 u).2 (hR_bd p.2 u).1 hK
        _ = K * K := by simp)
  have hexpand : ∫ u, (L u - 1) ^ 2 ∂π = ∫ p, (A p - 1) ∂(ν.prod ν) := by
    have hfun : (fun u => (L u - 1) ^ 2) = fun u => (L u ^ 2 - 2 * L u) + 1 := by ext u; ring
    have hsub_int : Integrable (fun u => L u ^ 2 - 2 * L u) π := hL2_int.sub (hL_int.const_mul 2)
    rw [hfun, integral_add hsub_int (integrable_const 1),
      integral_sub hL2_int (hL_int.const_mul 2), integral_const_mul, hL_mean, hL2_swap,
      integral_sub hA_int (integrable_const 1)]
    simp; ring
  rw [hexpand]
  have hvanish : (fun p : Sel × Sel => A p - 1) =
      (Acc ×ˢ Acc).indicator (fun p => A p - 1) := by
    ext p
    by_cases hp : p ∈ Acc ×ˢ Acc
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      rw [Set.mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · have hA1 : A p = 1 := by
          change ∫ u, R p.1 u * R p.2 u ∂π = 1
          simp_rw [hR_rej p.1 h1, one_mul]
          exact hR_mass p.2
        linarith
      · have hA1 : A p = 1 := by
          change ∫ u, R p.1 u * R p.2 u ∂π = 1
          simp_rw [hR_rej p.2 h2, mul_one]
          exact hR_mass p.1
        linarith
  conv_lhs => rw [hvanish]
  rw [integral_indicator (hAcc.prod hAcc)]

/-- **Full two-draw chi-square identity** averaged over the environment `μE`:
`∫ x, (L x - 1)² ∂(μE ⊗ₘ π_mark) = ∫ y in E2, (A y - 1) ∂(μE ⊗ₘ (ν_sel ×ₖ ν_sel))`,
together with `MemLp L 2 (μE ⊗ₘ π_mark)` and `Measurable A`. -/
theorem two_draw_chi2_eq {ΩE ΩM Sel : Type*}
    [MeasurableSpace ΩE] [MeasurableSpace ΩM] [MeasurableSpace Sel]
    (μE : Measure ΩE) [IsProbabilityMeasure μE]
    (π_mark : Kernel ΩE ΩM) [IsMarkovKernel π_mark]
    (ν_sel : Kernel ΩE Sel) [IsMarkovKernel ν_sel]
    (Acc : Set (ΩE × Sel)) (hAcc : MeasurableSet Acc)
    (R : ΩE → Sel → ΩM → ℝ)
    (hRm : Measurable (fun p : (ΩE × Sel) × ΩM => R p.1.1 p.1.2 p.2))
    (K : ℝ) (hK : 0 ≤ K) (hR_bd : ∀ ωe ξ u, 0 ≤ R ωe ξ u ∧ R ωe ξ u ≤ K)
    (hR_mass : ∀ ωe ξ, ∫ u, R ωe ξ u ∂(π_mark ωe) = 1)
    (hR_rej : ∀ ωe ξ, (ωe, ξ) ∉ Acc → ∀ u, R ωe ξ u = 1) :
    let L : ΩE × ΩM → ℝ := fun x => ∫ ξ, R x.1 ξ x.2 ∂(ν_sel x.1)
    let A : ΩE × (Sel × Sel) → ℝ := fun y => ∫ u, R y.1 y.2.1 u * R y.1 y.2.2 u ∂(π_mark y.1)
    let E2 : Set (ΩE × (Sel × Sel)) := {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc}
    Measurable L ∧ (∀ x, 0 ≤ L x ∧ L x ≤ K) ∧ MemLp L 2 (μE.compProd π_mark) ∧
    Measurable A ∧ (∀ y, 0 ≤ A y ∧ A y ≤ K * K) ∧
    ∫ x, (L x - 1) ^ 2 ∂(μE.compProd π_mark) =
      ∫ y in E2, (A y - 1) ∂(μE.compProd (ν_sel.prod ν_sel)) := by
  intro L A E2
  have hLm : Measurable L := by
    let fL : (ΩE × ΩM) × Sel → ℝ := fun z => R z.1.1 z.2 z.1.2
    have hfL : StronglyMeasurable fL :=
      (hRm.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))).stronglyMeasurable
    let κL : Kernel (ΩE × ΩM) Sel := ν_sel.comap Prod.fst measurable_fst
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κL) hfL).measurable
  have hL_bd : ∀ x, 0 ≤ L x ∧ L x ≤ K := fun x => by
    have hRxm : Measurable (fun ξ => R x.1 ξ x.2) :=
      hRm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have hRxi : Integrable (fun ξ => R x.1 ξ x.2) (ν_sel x.1) :=
      Integrable.of_bound hRxm.aestronglyMeasurable K (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bd x.1 ξ x.2).1]; exact (hR_bd x.1 ξ x.2).2)
    refine ⟨integral_nonneg fun ξ => (hR_bd x.1 ξ x.2).1, ?_⟩
    calc L x ≤ ∫ _ξ, K ∂(ν_sel x.1) :=
          integral_mono hRxi (integrable_const K) (fun ξ => (hR_bd x.1 ξ x.2).2)
      _ = K := by simp
  have hL_lp : MemLp L 2 (μE.compProd π_mark) :=
    MemLp.of_bound hLm.aestronglyMeasurable K (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hL_bd x).1]; exact (hL_bd x).2)
  have hAm : Measurable A := by
    let fA : (ΩE × (Sel × Sel)) × ΩM → ℝ := fun z => R z.1.1 z.1.2.1 z.2 * R z.1.1 z.1.2.2 z.2
    have hfA : StronglyMeasurable fA :=
      ((hRm.comp (((measurable_fst.comp measurable_fst).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)).mul
       (hRm.comp (((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          measurable_snd))).stronglyMeasurable
    let κA : Kernel (ΩE × (Sel × Sel)) ΩM := π_mark.comap Prod.fst measurable_fst
    exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κA) hfA).measurable
  have hA_bd : ∀ y, 0 ≤ A y ∧ A y ≤ K * K := fun y => by
    have hRym : Measurable (fun u => R y.1 y.2.1 u * R y.1 y.2.2 u) :=
      (hRm.comp ((measurable_const (a := (y.1, y.2.1))).prodMk measurable_id)).mul
      (hRm.comp ((measurable_const (a := (y.1, y.2.2))).prodMk measurable_id))
    have hRyi : Integrable (fun u => R y.1 y.2.1 u * R y.1 y.2.2 u) (π_mark y.1) :=
      Integrable.of_bound hRym.aestronglyMeasurable (K * K) (Eventually.of_forall fun u => by
        have h1 := hR_bd y.1 y.2.1 u; have h2 := hR_bd y.1 y.2.2 u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact mul_le_mul h1.2 h2.2 h2.1 hK)
    refine ⟨integral_nonneg fun u => mul_nonneg (hR_bd y.1 y.2.1 u).1 (hR_bd y.1 y.2.2 u).1, ?_⟩
    calc A y ≤ ∫ _u, (K * K) ∂(π_mark y.1) :=
          integral_mono hRyi (integrable_const _) fun u =>
            mul_le_mul (hR_bd y.1 y.2.1 u).2 (hR_bd y.1 y.2.2 u).2 (hR_bd y.1 y.2.2 u).1 hK
      _ = K * K := by simp
  have hE2_meas : MeasurableSet E2 :=
    (hAcc.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
    (hAcc.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hLHS_int : Integrable (fun x => (L x - 1) ^ 2) (μE.compProd π_mark) :=
    (hL_lp.sub (memLp_const 1)).integrable_sq
  have hRHS_int : Integrable (E2.indicator fun y => A y - 1) (μE.compProd (ν_sel.prod ν_sel)) := by
    refine Integrable.indicator ?_ hE2_meas
    refine Integrable.of_bound (hAm.sub measurable_const).aestronglyMeasurable (K * K + 1)
      (Eventually.of_forall fun y => ?_)
    have hA := hA_bd y
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  refine ⟨hLm, hL_bd, hL_lp, hAm, hA_bd, ?_⟩
  rw [← integral_indicator hE2_meas,
    Measure.integral_compProd hLHS_int, Measure.integral_compProd hRHS_int]
  refine integral_congr_ae (Eventually.of_forall fun ωe => ?_)
  have hRωm : Measurable (Function.uncurry (R ωe)) :=
    hRm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hAccω : MeasurableSet {ξ : Sel | (ωe, ξ) ∈ Acc} := measurable_prodMk_left hAcc
  have hfib := two_draw_chi2_fiber (ν_sel ωe) (π_mark ωe) {ξ | (ωe, ξ) ∈ Acc} hAccω
    (R ωe) hRωm K hK (hR_bd ωe) (hR_mass ωe) (hR_rej ωe)
  dsimp only at hfib ⊢
  rw [← integral_indicator (hAccω.prod hAccω)] at hfib
  rw [Kernel.prod_apply]
  convert hfib using 2
  ext p
  by_cases hp : (ωe, p) ∈ E2
  · have hp' : p ∈ {ξ | (ωe, ξ) ∈ Acc} ×ˢ {ξ | (ωe, ξ) ∈ Acc} := hp
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
  · have hp' : p ∉ {ξ | (ωe, ξ) ∈ Acc} ×ˢ {ξ | (ωe, ξ) ∈ Acc} := hp
    rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']

/-! ## 6. Proposition 4.3(ii): Label-coincidence count and conditional MGF bound -/

/-- When home pools `pool v` are pairwise disjoint across sites `v`, coinciding labels between
two selections `pick₁` on `s₁` and `pick₂` on `s₂` occur only at shared sites `v ∈ s₁ ∩ s₂`
with `pick₁ v = pick₂ v`. -/
theorem card_image_inter_eq_filter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (pool : α → Finset β) (hdisj : ∀ v w, v ≠ w → Disjoint (pool v) (pool w))
    (s₁ s₂ : Finset α) (pick₁ pick₂ : α → β)
    (hp1 : ∀ v ∈ s₁, pick₁ v ∈ pool v) (hp2 : ∀ w ∈ s₂, pick₂ w ∈ pool w) :
    (s₁.image pick₁ ∩ s₂.image pick₂).card =
      ((s₁ ∩ s₂).filter fun v => pick₁ v = pick₂ v).card := by
  symm
  refine Finset.card_bij (fun v _ => pick₁ v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_inter] at hv
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image]
    exact ⟨⟨v, hv.1.1, rfl⟩, ⟨v, hv.1.2, hv.2.symm⟩⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_filter, Finset.mem_inter] at hv₁ hv₂
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj v₁ v₂ hne) (hp1 v₁ hv₁.1.1) (heq ▸ hp1 v₂ hv₂.1.1)
  · intro a ha
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at ha
    obtain ⟨⟨v, hv, rfl⟩, ⟨w, hw, hpw⟩⟩ := ha
    have hvw : v = w := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj v w hne) (hp1 v hv) (hpw ▸ hp2 w hw)
    subst hvw
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hv, hw⟩, hpw.symm⟩, rfl⟩

/-- Every shared vertex `v ∈ γ₁ ∩ γ₂` contributes a distance-0 pair `(v, v)` to `encounterCount R`. -/
theorem card_inter_le_encounterCount {nf : ℕ} [NeZero nf] (R : ℕ)
    (γ₁ γ₂ : List (Lorus nf)) :
    (γ₁.toFinset ∩ γ₂.toFinset).card ≤ encounterCount R γ₁ γ₂ := by
  unfold encounterCount
  refine Finset.card_le_card_of_injOn (fun v => (v, v)) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_inter] at hv
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨hv, ?_⟩
    unfold torusDist
    rw [Finset.sup_le_iff]
    intro c _
    simp
  · intro v₁ _ v₂ _ h
    exact (Prod.mk.inj h).1

/-- Independent `{0, 1}` coincidence indicators across a finite set `S` with marginal coincidence
probabilities `≤ (c₁ r)⁻¹` satisfy `E[G₂^{∑_{v ∈ S} Z_v}] ≤ exp(G₂ * I / (c₁ * r))` whenever
`S.card ≤ I`. -/
theorem integral_pow_sum_ind_le {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : Finset α) (Z : α → Ω → ℕ)
    (hZm : ∀ v ∈ S, Measurable (Z v))
    (hZ01 : ∀ v ∈ S, ∀ ω, Z v ω = 0 ∨ Z v ω = 1)
    (hInd : iIndepFun (fun v : S => Z v.1) ν)
    {G2 c1 r : ℝ} (hG2 : 1 ≤ G2) (hc1 : 0 < c1) (hr : 0 < r)
    (hprob : ∀ v ∈ S, ν.real {ω | Z v ω = 1} ≤ (c1 * r)⁻¹)
    {I : ℕ} (hSI : S.card ≤ I) :
    ∫ ω, G2 ^ (∑ v ∈ S, Z v ω) ∂ν ≤ Real.exp (G2 * (I : ℝ) / (c1 * r)) := by
  have hpow : ∀ ω, G2 ^ (∑ v ∈ S, Z v ω) = ∏ v : S, G2 ^ (Z v.1 ω) := fun ω => by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort S (fun v => Z v ω)]
  simp_rw [hpow]
  have hIndG : iIndepFun (fun v : S => fun ω => G2 ^ (Z v.1 ω)) ν :=
    hInd.comp (fun _ k => G2 ^ k) (fun _ => measurable_from_nat)
  have hGm : ∀ v : S, AEStronglyMeasurable (fun ω => G2 ^ (Z v.1 ω)) ν := fun v =>
    ((measurable_from_nat (f := fun k : ℕ => G2 ^ k)).comp (hZm v.1 v.2)).aestronglyMeasurable
  rw [iIndepFun.integral_fun_prod_eq_prod_integral hIndG hGm]
  have hfac : ∀ v : S, ∫ ω, G2 ^ (Z v.1 ω) ∂ν = 1 + (G2 - 1) * ν.real {ω | Z v.1 ω = 1} := by
    intro v
    have hfun : (fun ω => G2 ^ (Z v.1 ω)) =
        fun ω => (1 : ℝ) + (G2 - 1) * ({ω' | Z v.1 ω' = 1}.indicator (fun _ => (1 : ℝ)) ω) := by
      ext ω
      rcases hZ01 v.1 v.2 ω with h0 | h1
      · have hne : ω ∉ {ω' | Z v.1 ω' = 1} := by simp [h0]
        rw [h0, Set.indicator_of_notMem hne]; simp
      · have hmem : ω ∈ {ω' | Z v.1 ω' = 1} := by simp [h1]
        rw [h1, Set.indicator_of_mem hmem]; ring
    have hmeas : MeasurableSet {ω' | Z v.1 ω' = 1} :=
      (hZm v.1 v.2) (MeasurableSet.singleton 1)
    rw [hfun, integral_add (integrable_const 1)
        ((integrable_const (1 : ℝ)).indicator hmeas |>.const_mul (G2 - 1)),
      integral_const, integral_const_mul, integral_indicator hmeas, setIntegral_const]
    simp [Measure.real]
  simp_rw [hfac]
  rw [Finset.prod_coe_sort S (fun v => 1 + (G2 - 1) * ν.real {ω | Z v ω = 1})]
  exact label_coincidence_prod_le S (fun v => ν.real {ω | Z v ω = 1}) hG2 hc1 hr
    (fun v _ => ENNReal.toReal_nonneg) hprob hSI

/-- **Proposition 4.3(ii), conditional label-coincidence MGF bound**:
from pairwise-disjoint retained home pools of size `≥ c₁ r` and `H`-conditionally independent
uniform label picks, proves `q ≤ I_fine` pointwise and
`μ₂[G₂^q | H] ≤ᵐ exp(G₂ / (c₁ * r) * I_fine)`. -/
theorem label_coincidence_condExp_le {ΩE Sel : Type*}
    {H m₀ : MeasurableSpace (ΩE × (Sel × Sel))} [StandardBorelSpace (ΩE × (Sel × Sel))]
    (μ₂ : Measure[m₀] (ΩE × (Sel × Sel))) [IsProbabilityMeasure μ₂]
    (hH : H ≤ m₀)
    {nf : ℕ} [NeZero nf]
    (Acc : Set (ΩE × Sel))
    (γ_fine : ΩE → Sel → List (Lorus nf))
    (pool : ΩE → Lorus nf → Finset ℕ)
    (pick : Sel → Lorus nf → ℕ)
    (G2 c1 r : ℝ) (hG2 : 1 ≤ G2) (hc1 : 0 < c1) (hr : 0 < r)
    (hdisj : ∀ ωe v w, v ≠ w → Disjoint (pool ωe v) (pool ωe w))
    (hpool : ∀ x ∈ Acc, ∀ v ∈ γ_fine x.1 x.2,
      c1 * r ≤ ((pool x.1 v).card : ℝ) ∧ pick x.2 v ∈ pool x.1 v)
    (hIf_bdd : ∃ M : ℝ, ∀ y : ΩE × (Sel × Sel),
      (if (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc
       then (encounterCount 30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ) else 0) ≤ M)
    (hq_meas : Measurable[m₀] (fun y : ΩE × (Sel × Sel) =>
      if (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc then
        (((γ_fine y.1 y.2.1).toFinset.image (pick y.2.1)) ∩
          ((γ_fine y.1 y.2.2).toFinset.image (pick y.2.2))).card
      else 0))
    (hcond_acc : ∀ᵐ y ∂μ₂, ((y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc) →
      let Sy := (γ_fine y.1 y.2.1).toFinset ∩ (γ_fine y.1 y.2.2).toFinset
      let Z : Lorus nf → ΩE × (Sel × Sel) → ℕ := fun v y' =>
        if pick y'.2.1 v = pick y'.2.2 v then 1 else 0
      (∀ᵐ y' ∂(condExpKernel μ₂ H y),
        ((y'.1, y'.2.1) ∈ Acc ∧ (y'.1, y'.2.2) ∈ Acc) ∧
        γ_fine y'.1 y'.2.1 = γ_fine y.1 y.2.1 ∧
        γ_fine y'.1 y'.2.2 = γ_fine y.1 y.2.2 ∧ pool y'.1 = pool y.1) ∧
      (∀ v ∈ Sy, Measurable[m₀] (Z v)) ∧
      iIndepFun (fun v : Sy => Z v.1) (condExpKernel μ₂ H y) ∧
      (∀ v ∈ Sy, (condExpKernel μ₂ H y).real {y' | Z v y' = 1} ≤ ((pool y.1 v).card : ℝ)⁻¹))
    (hcond_rej : ∀ᵐ y ∂μ₂, ¬((y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc) →
      ∀ᵐ y' ∂(condExpKernel μ₂ H y), ¬((y'.1, y'.2.1) ∈ Acc ∧ (y'.1, y'.2.2) ∈ Acc)) :
    let E2 : Set (ΩE × (Sel × Sel)) := {y | (y.1, y.2.1) ∈ Acc ∧ (y.1, y.2.2) ∈ Acc}
    let Ifine : ΩE × (Sel × Sel) → ℝ := fun y =>
      if y ∈ E2 then (encounterCount 30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) : ℝ) else 0
    let q_cnt : ΩE × (Sel × Sel) → ℕ := fun y =>
      if y ∈ E2 then
        (((γ_fine y.1 y.2.1).toFinset.image (pick y.2.1)) ∩
          ((γ_fine y.1 y.2.2).toFinset.image (pick y.2.2))).card
      else 0
    (∀ y, (q_cnt y : ℝ) ≤ Ifine y) ∧
    μ₂[fun y => G2 ^ q_cnt y | H] ≤ᵐ[μ₂] fun y => Real.exp (G2 / (c1 * r) * Ifine y) := by
  intro E2 Ifine q_cnt
  have hq_le : ∀ y, (q_cnt y : ℝ) ≤ Ifine y := fun y => by
    dsimp only [q_cnt, Ifine]
    by_cases hy : y ∈ E2
    · rw [ite_eq_left hy, ite_eq_left hy]
      exact_mod_cast (by
        rw [card_image_inter_eq_filter (pool y.1) (hdisj y.1) _ _ (pick y.2.1) (pick y.2.2)
          (fun v hv => (hpool _ hy.1 v (List.mem_toFinset.1 hv)).2)
          (fun w hw => (hpool _ hy.2 w (List.mem_toFinset.1 hw)).2)]
        exact (Finset.card_filter_le _ _).trans (card_inter_le_encounterCount 30 _ _))
    · rw [ite_eq_right hy, ite_eq_right hy]; simp
  refine ⟨hq_le, ?_⟩
  obtain ⟨M, hM⟩ := hIf_bdd
  have hGq_int : Integrable (fun y => G2 ^ q_cnt y) μ₂ :=
    h6_integrable_pow (μ := μ₂) hq_meas hG2 (fun y => (hq_le y).trans (hM y))
  have hce := condExp_ae_eq_integral_condExpKernel hH hGq_int
  filter_upwards [hce, hcond_acc, hcond_rej] with y hy hacc hrej
  rw [hy]
  by_cases hyE : y ∈ E2
  · obtain ⟨hstay, hZm, hInd, hprob⟩ := hacc hyE
    set Sy := (γ_fine y.1 y.2.1).toFinset ∩ (γ_fine y.1 y.2.2).toFinset
    let Z : Lorus nf → ΩE × (Sel × Sel) → ℕ := fun v y' =>
      if pick y'.2.1 v = pick y'.2.2 v then 1 else 0
    have hq_eq : (fun y' => G2 ^ q_cnt y') =ᵐ[condExpKernel μ₂ H y]
        (fun y' => G2 ^ (∑ v ∈ Sy, Z v y')) := by
      filter_upwards [hstay] with y' ⟨hy'E, hγ1, hγ2, _⟩
      congr 1
      dsimp only [q_cnt]
      rw [ite_eq_left (show y' ∈ E2 from hy'E),
        card_image_inter_eq_filter (pool y'.1) (hdisj y'.1) _ _ (pick y'.2.1) (pick y'.2.2)
          (fun v hv => (hpool _ hy'E.1 v (List.mem_toFinset.1 hv)).2)
          (fun w hw => (hpool _ hy'E.2 w (List.mem_toFinset.1 hw)).2),
        hγ1, hγ2]
      rw [Finset.card_filter]
    rw [integral_congr_ae hq_eq]
    have hprob' : ∀ v ∈ Sy, (condExpKernel μ₂ H y).real {y' | Z v y' = 1} ≤ (c1 * r)⁻¹ := by
      intro v hv
      have hv1 : v ∈ γ_fine y.1 y.2.1 := List.mem_toFinset.1 (Finset.mem_inter.1 hv).1
      have hcard := (hpool _ hyE.1 v hv1).1
      exact (hprob v hv).trans (inv_anti₀ (mul_pos hc1 hr) hcard)
    have hZ01 : ∀ v ∈ Sy, ∀ y', Z v y' = 0 ∨ Z v y' = 1 := fun v _ y' => by
      dsimp only [Z]; split_ifs <;> simp
    have hSI : Sy.card ≤ encounterCount 30 (γ_fine y.1 y.2.1) (γ_fine y.1 y.2.2) :=
      card_inter_le_encounterCount 30 _ _
    have hbd := integral_pow_sum_ind_le (condExpKernel μ₂ H y) Sy Z hZm hZ01 hInd hG2 hc1 hr
      hprob' hSI
    dsimp only [Ifine]
    rw [ite_eq_left hyE]
    convert hbd using 2
    ring
  · have hq0 : (fun y' => G2 ^ q_cnt y') =ᵐ[condExpKernel μ₂ H y] (fun _ => (1 : ℝ)) := by
      filter_upwards [hrej hyE] with y' hy'
      dsimp only [q_cnt]
      rw [ite_eq_right (show y' ∉ E2 from hy'), pow_zero]
    rw [integral_congr_ae hq0]
    dsimp only [Ifine]
    rw [ite_eq_right hyE]
    simp

end BoseSuperfluid.Subcritical
