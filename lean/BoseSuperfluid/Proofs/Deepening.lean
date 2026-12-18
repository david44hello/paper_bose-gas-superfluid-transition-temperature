-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! # Conditional moments of the arms and the closed-cycle refinement estimate -/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

section Independence

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under conditional independence, conditional expectations of products
factor. We use the joint law of the two real variables under each conditional
probability, so no discreteness of either variable is needed. -/
theorem p_conditional_product [StandardBorelSpace Ω] (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ)
    (hi : CondIndepFun m hm X Y μ) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
  have hprod := ae_of_ae_trim hm ((condIndepFun_iff_map_prod_eq_prod_map_map hX hY).mp hi)
  filter_upwards [hprod, condExp_ae_eq_integral_condExpKernel hm (hX2.integrable_mul hY2),
    condExp_ae_eq_integral_condExpKernel hm (hX2.integrable one_le_two),
    condExp_ae_eq_integral_condExpKernel hm (hY2.integrable one_le_two)] with ω hp hxy hx hy
  rw [hxy, Pi.mul_apply, hx, hy]
  rw [Kernel.map_apply _ (hX.prodMk hY), Kernel.prod_apply,
    Kernel.map_apply _ hX, Kernel.map_apply _ hY] at hp
  let ν := condExpKernel μ m ω
  calc
    _ = ∫ v : ℝ × ℝ, v.1 * v.2 ∂ν.map (fun x => (X x, Y x)) :=
      (integral_map (hX.prodMk hY).aemeasurable
        (measurable_fst.mul measurable_snd).aestronglyMeasurable).symm
    _ = ∫ v : ℝ × ℝ, v.1 * v.2 ∂(ν.map X).prod (ν.map Y) := by rw [show
        ν.map (fun x => (X x, Y x)) = (ν.map X).prod (ν.map Y) from hp]
    _ = _ := by
      rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y),
        integral_map (f := fun x : ℝ => x) hX.aemeasurable measurable_id.aestronglyMeasurable,
        integral_map (f := fun y : ℝ => y) hY.aemeasurable measurable_id.aestronglyMeasurable]

/-- Passing to measurable versions preserves conditional independence. -/
theorem lemma_4_1_condIndep_proof {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm : m ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : CondIndepFun m hm X Y μ) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
  have hx := hX.aemeasurable.ae_eq_mk
  have hy := hY.aemeasurable.ae_eq_mk
  have hi : CondIndepFun m hm (hX.aemeasurable.mk X) (hY.aemeasurable.mk Y) μ := by
    refine Kernel.IndepFun.congr' hXY ?_ ?_
    · apply Measure.ae_ae_of_ae_comp
      rw [condExpKernel_comp_trim hm]
      exact hx
    · apply Measure.ae_ae_of_ae_comp
      rw [condExpKernel_comp_trim hm]
      exact hy
  have h := p_conditional_product hm hX.aemeasurable.measurable_mk hY.aemeasurable.measurable_mk
    (hX.ae_eq hx) (hY.ae_eq hy) hi
  exact (condExp_congr_ae (hx.mul hy)).trans (h.trans
    ((condExp_congr_ae hx).mul (condExp_congr_ae hy)).symm)

/-- Agreement of two weighted laws on all events in the conditioning
sigma-algebra gives cancellation against the conditional mean of X. -/
theorem prop_4_3_i_proof {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (X L0 L1 : Ω → ℝ) (hX : MemLp X 2 μ) (hL0 : MemLp L0 2 μ)
    (hL1 : MemLp L1 2 μ)
    (hmarg : ∀ s, MeasurableSet[m] s → ∫ ω in s, L1 ω ∂μ = ∫ ω in s, L0 ω ∂μ) :
    ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0 := by
  have heq : μ[L1 | m] =ᵐ[μ] μ[L0 | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hL0.integrable one_le_two)
      (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp hm (hL1.integrable one_le_two) hs, hmarg s hs]
  have hd : MemLp (L1 - L0) 2 μ := hL1.sub hL0
  have hzero : μ[L1 - L0 | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hL1.integrable one_le_two) (hL0.integrable one_le_two) m, heq]
      with ω hs he
    simp only [hs, Pi.sub_apply, he, sub_self, Pi.zero_apply]
  have hprod := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := X))
    (hd.integrable_mul (hX.condExp one_le_two)) (hd.integrable one_le_two)
  change ∫ ω, ((L1 - L0) * μ[X | m]) ω ∂μ = 0
  rw [← integral_condExp (f := (L1 - L0) * μ[X | m]) hm, integral_congr_ae hprod]
  rw [integral_congr_ae (hzero.mul (EventuallyEq.rfl : μ[X | m] =ᵐ[μ] μ[X | m]))]
  simp

end Independence

section Refinement

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

/-- A one-step conditional estimate is enough on the event that both routes
were accepted. Restriction to that same event at every level is essential. -/
theorem p_accepted_step [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀) {E : Set Ω}
    (hE : MeasurableSet[m] E) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : μ[f | m] ≤ᵐ[μ] g) :
    ∫ ω in E, f ω ∂μ ≤ ∫ ω in E, g ω ∂μ := by
  rw [← setIntegral_condExp hm hf hE]
  exact integral_mono_ae integrable_condExp.integrableOn hg.integrableOn (ae_restrict_of_ae hle)

/-- The conditional estimates have no additive error, so the comparison
between fine and coarse levels costs no factor depending on the depth. -/
theorem p_accepted_iteration {J : ℕ} (hJ : 1 ≤ J) {E : Set Ω} (F : ℕ → Ω → ℝ)
    (hstep : ∀ j, 2 ≤ j → j ≤ J →
      (∫ ω in E, F (j - 1) ω ∂μ) ≤ ∫ ω in E, F j ω ∂μ) :
    (∫ ω in E, F 1 ω ∂μ) ≤ ∫ ω in E, F J ω ∂μ := by
  suffices ∀ i, 1 ≤ i → i ≤ J → (∫ ω in E, F 1 ω ∂μ) ≤ ∫ ω in E, F i ω ∂μ from
    this J hJ le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i hi ih =>
    intro hij
    exact (ih ((Nat.le_succ i).trans hij)).trans (hstep (i + 1) (Nat.succ_le_succ hi) hij)

/-- The fine-scale and coarse-scale estimates allow subtraction of the same
acceptance probability, even when it is zero. -/
theorem p_accepted_excess [IsProbabilityMeasure μ] {E : Set Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∫ ω in E, f ω ∂μ ≤ ∫ ω in E, g ω ∂μ) :
    ∫ ω in E, (f ω - 1) ∂μ ≤ ∫ ω in E, (g ω - 1) ∂μ := by
  rw [integral_sub hf.integrableOn (integrable_const _),
    integral_sub hg.integrableOn (integrable_const _)]
  exact sub_le_sub hle le_rfl

/-- Exponential moments at fixed nonnegative parameters are finite since
a finite-volume encounter count is bounded. -/
theorem p_integrable_exp_count [IsProbabilityMeasure μ] {I : Ω → ℝ} (hm : Measurable I)
    (hI : ∃ M, ∀ ω, I ω ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω => Real.exp (t * I ω)) μ := by
  obtain ⟨M, hM⟩ := hI
  refine (integrable_const (Real.exp (t * M))).mono'
    (measurable_const.mul hm).exp.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM ω) ht)

theorem lemma_4_2_proof {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (J : ℕ) (hJ : 1 ≤ J) (G : ℕ → MeasurableSpace Ω) (hG : ∀ j, G j ≤ m₀)
    (hmono : ∀ j, G (j + 1) ≤ G j)
    (I : ℕ → Ω → ℝ) (hI0 : ∀ j ω, 0 ≤ I j ω) (hImeas : ∀ j, Measurable[G j] (I j))
    (hIbdd : ∀ j, ∃ M : ℝ, ∀ ω, I j ω ≤ M)
    (Ifine : Ω → ℝ) (hIfm : Measurable[m₀] Ifine) (hIf0 : ∀ ω, 0 ≤ Ifine ω)
    (E : Set Ω) (hE : MeasurableSet[G J] E)
    (b0 C1 C3 c' κ κ0 Cn : ℝ) (hb0 : 0 < b0) (hC1 : 0 ≤ C1) (hC1b0 : C1 ≤ b0) (hC3 : 0 ≤ C3)
    (hκ0 : 0 < κ0) (hκ0c : κ0 * C3 * b0 ≤ c' / b0) (hκ0κ : κ0 * C3 * b0 ≤ κ)
    (hfine : ∀ ω, Ifine ω ≤ C3 * b0 * I 1 ω)
    (hstep : ∀ j, 2 ≤ j → j ≤ J → ∀ z, 0 ≤ z → z ≤ c' / b0 →
      μ[fun ω => Real.exp (z * I (j - 1) ω) | G j] ≤ᵐ[μ] fun ω => Real.exp (C1 / b0 * z * I j ω))
    (hcoarse : ∫ ω in E, (Real.exp (κ * I J ω) - 1) ∂μ ≤ Cn) :
    ∫ ω in E, (Real.exp (κ0 * Ifine ω) - 1) ∂μ ≤ Cn := by
  let z := κ0 * C3 * b0
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hκ0.le hC3) hb0.le
  have hκ : 0 ≤ κ := hz.trans hκ0κ
  let F := fun j ω => Real.exp (z * I j ω)
  have hi (j : ℕ) : Measurable[m₀] (I j) := (hImeas j).mono (hG j) le_rfl
  have hF (j : ℕ) : Integrable (F j) μ := p_integrable_exp_count (hi j) (hIbdd j) hz
  have hsub : Antitone G := antitone_nat_of_succ_le hmono
  have htr : ∫ ω in E, F 1 ω ∂μ ≤ ∫ ω in E, F J ω ∂μ := by
    refine p_accepted_iteration hJ F ?_
    intro j hj hjJ
    have hEj : MeasurableSet[G j] E := hsub hjJ E hE
    refine p_accepted_step (hG j) hEj (hF _) (hF _) ?_
    filter_upwards [hstep j hj hjJ z hz hκ0c] with ω hω
    refine hω.trans (Real.exp_le_exp.mpr ?_)
    have hcontraction : C1 / b0 * z ≤ z := by
      rw [mul_comm]
      simpa only [mul_one] using
        mul_le_mul (le_refl z) ((div_le_one hb0).mpr hC1b0) (div_nonneg hC1 hb0.le) hz
    exact mul_le_mul_of_nonneg_right hcontraction (hI0 j ω)
  have hfirst (ω : Ω) : Real.exp (κ0 * Ifine ω) ≤ F 1 ω := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ κ0 * (C3 * b0 * I 1 ω) := mul_le_mul le_rfl (hfine ω) (hIf0 ω) hκ0.le
      _ = z * I 1 ω := by unfold z; ring
  have hint : Integrable (fun ω => Real.exp (κ0 * Ifine ω)) μ := by
    refine (hF 1).mono' (measurable_const.mul hIfm).exp.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hfirst ω
  have hend : Integrable (fun ω => Real.exp (κ * I J ω)) μ :=
    p_integrable_exp_count (hi J) (hIbdd J) hκ
  refine le_trans (p_accepted_excess hint hend ?_) hcoarse
  exact (integral_mono hint.integrableOn (hF 1).integrableOn hfirst).trans
    (htr.trans (integral_mono (hF J).integrableOn hend.integrableOn fun ω =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ0κ (hI0 J ω))))

end Refinement

end BoseSuperfluid
