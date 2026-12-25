-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The averaging step of the overlap bound

Proof of the averaging step in Proposition 4.3(ii). On the event `E₂` the overlap integral is
bounded by `e^{aI} G^q`. The factor `1_{E₂} e^{aI}` is measurable for `𝓗`, so the pull-out
property of conditional expectation replaces `G^q` by `E[G^q | 𝓗] ≤ e^{bI}`, and `a + b ≤ κ₀`
with `I ≥ 0` finishes the bound. All the functions involved are bounded, hence integrable.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

section Aux

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- For `c ≥ 0` and a measurable `I` with `0 ≤ I ≤ M`, the function `e^{cI}` is integrable. -/
lemma h6_integrable_exp_mul [IsFiniteMeasure μ] {I : Ω → ℝ} (hIm : Measurable[m₀] I)
    {M : ℝ} (hIM : ∀ ω, I ω ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω => Real.exp (c * I ω)) μ := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp (hIm.const_mul c)).aestronglyMeasurable) (Real.exp (c * M))
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hIM ω) hc)

/-- For `G ≥ 1` and a natural count `q` with `q ≤ M`, one has `G^q ≤ G^{⌊M⌋₊}`. -/
lemma h6_pow_le_pow_floor {G : ℝ} (hG : 1 ≤ G) {k : ℕ} {M : ℝ} (hk : (k : ℝ) ≤ M) :
    G ^ k ≤ G ^ ⌊M⌋₊ :=
  pow_le_pow_right₀ hG (Nat.le_floor hk)

/-- For `G ≥ 1` and a measurable natural count `q` with `q ≤ M`, the function `G^q` is
integrable. -/
lemma h6_integrable_pow [IsFiniteMeasure μ] {q : Ω → ℕ} (hqm : Measurable[m₀] q)
    {G : ℝ} (hG : 1 ≤ G) {M : ℝ} (hqM : ∀ ω, (q ω : ℝ) ≤ M) :
    Integrable (fun ω => G ^ q ω) μ := by
  refine Integrable.of_bound
    ((measurable_from_nat (f := fun k : ℕ => G ^ k)).comp hqm).aestronglyMeasurable
    (G ^ ⌊M⌋₊) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos (zero_lt_one.trans_le hG) _)]
  exact h6_pow_le_pow_floor hG (hqM ω)

end Aux

/-- Proposition 4.3(ii), the averaging step that gives (4.9). -/
theorem prop_4_3_ii_proof {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (H : MeasurableSpace Ω) (hH : H ≤ m₀)
    (E : Set Ω) (hE : MeasurableSet[H] E)
    (I A : Ω → ℝ) (q : Ω → ℕ) (hI0 : ∀ ω, 0 ≤ I ω) (hIm : Measurable[H] I)
    (hIbdd : ∃ M : ℝ, ∀ ω, I ω ≤ M) (hAm : Measurable[m₀] A) (hqm : Measurable[m₀] q)
    (hqI : ∀ ω, (q ω : ℝ) ≤ I ω)
    (G a b κ0 chi2 : ℝ) (hG : 1 ≤ G) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ κ0)
    (hA0 : ∀ ω ∈ E, 0 ≤ A ω) (hA : ∀ ω ∈ E, A ω ≤ Real.exp (a * I ω) * G ^ q ω)
    (hcoinc : μ[fun ω => G ^ q ω | H] ≤ᵐ[μ] fun ω => Real.exp (b * I ω))
    (hchi : chi2 = ∫ ω in E, (A ω - 1) ∂μ) :
    chi2 ≤ ∫ ω in E, (Real.exp (κ0 * I ω) - 1) ∂μ := by
  obtain ⟨M, hIM⟩ := hIbdd
  have hEm : MeasurableSet[m₀] E := hH _ hE
  have hIm0 : Measurable[m₀] I := hIm.mono hH le_rfl
  have hκ0 : 0 ≤ κ0 := by linarith
  have hqM : ∀ ω, (q ω : ℝ) ≤ M := fun ω => (hqI ω).trans (hIM ω)
  -- the two factors and their product
  set f : Ω → ℝ := fun ω => Real.exp (a * I ω) with hf_def
  set g : Ω → ℝ := fun ω => G ^ q ω with hg_def
  have hf_sm : StronglyMeasurable[H] f :=
    (Real.measurable_exp.comp (hIm.const_mul a)).stronglyMeasurable
  have hf_int : Integrable f μ := h6_integrable_exp_mul hIm0 hIM ha
  have hg_int : Integrable g μ := h6_integrable_pow hqm hG hqM
  have hfg_int : Integrable (f * g) μ := by
    refine Integrable.of_bound (hf_int.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Real.exp (a * M) * G ^ ⌊M⌋₊) (Eventually.of_forall fun ω => ?_)
    have hg_pos : 0 < g ω := pow_pos (zero_lt_one.trans_le hG) _
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) hg_pos)]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hIM ω) ha))
      (h6_pow_le_pow_floor hG (hqM ω)) hg_pos.le (Real.exp_pos _).le
  -- `A` is bounded and measurable on `E`, hence integrable there
  have hA_int : IntegrableOn A E μ := by
    refine Integrable.of_bound hAm.aestronglyMeasurable (Real.exp (a * M) * G ^ ⌊M⌋₊) ?_
    refine (ae_restrict_iff' hEm).2 (Eventually.of_forall fun ω hω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 ω hω)]
    exact (hA ω hω).trans (mul_le_mul
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hIM ω) ha))
      (h6_pow_le_pow_floor hG (hqM ω)) (pow_nonneg (zero_le_one.trans hG) _)
      (Real.exp_pos _).le)
  -- the pull-out property for the `𝓗`-measurable factor `e^{aI}`
  have hpull : μ[f * g | H] =ᵐ[μ] f * μ[g | H] :=
    condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
  have hcond_int : Integrable (f * μ[g | H]) μ := integrable_condExp.congr hpull
  have hab_int : Integrable (fun ω => Real.exp ((a + b) * I ω)) μ :=
    h6_integrable_exp_mul hIm0 hIM (add_nonneg ha hb)
  have hκ_int : Integrable (fun ω => Real.exp (κ0 * I ω)) μ :=
    h6_integrable_exp_mul hIm0 hIM hκ0
  have key : ∫ ω in E, A ω ∂μ ≤ ∫ ω in E, Real.exp (κ0 * I ω) ∂μ := by
    calc ∫ ω in E, A ω ∂μ ≤ ∫ ω in E, (f * g) ω ∂μ :=
          setIntegral_mono_on hA_int hfg_int.integrableOn hEm hA
      _ = ∫ ω in E, (μ[f * g | H]) ω ∂μ := (setIntegral_condExp hH hfg_int hE).symm
      _ = ∫ ω in E, (f * μ[g | H]) ω ∂μ :=
          setIntegral_congr_ae hEm (hpull.mono fun ω hω _ => hω)
      _ ≤ ∫ ω in E, Real.exp ((a + b) * I ω) ∂μ := by
          refine setIntegral_mono_ae hcond_int.integrableOn hab_int.integrableOn ?_
          filter_upwards [hcoinc] with ω hω
          rw [Pi.mul_apply, add_mul, Real.exp_add]
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      _ ≤ ∫ ω in E, Real.exp (κ0 * I ω) ∂μ :=
          setIntegral_mono hab_int.integrableOn hκ_int.integrableOn fun ω =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab (hI0 ω))
  rw [hchi, integral_sub hA_int (integrable_const 1),
    integral_sub hκ_int.integrableOn (integrable_const 1)]
  linarith

end BoseSuperfluid
