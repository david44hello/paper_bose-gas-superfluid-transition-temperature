-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import BoseSuperfluid.Proofs.Spectral
public import BoseSuperfluid.Proofs.Elementary
public import BoseSuperfluid.Proofs.Variance
public import BoseSuperfluid.Proofs.Corollary
public import BoseSuperfluid.Proofs.Curvature
public import BoseSuperfluid.Proofs.Series
public import BoseSuperfluid.Proofs.Transition
public import BoseSuperfluid.Proofs.Deepening
public import BoseSuperfluid.Proofs.Overlap
public import BoseSuperfluid.Proofs.Encounters
public import BoseSuperfluid.Model3D.MainTheorems

/-!
# Supporting and abstract step theorems

Re-exports the abstract analytic, probabilistic, and combinatorial step theorems proved in
`BoseSuperfluid/Proofs/*` (Lemma 2.1(i)–(iii) abstract steps, Proposition 3.1 Step 1 exponential
expansion, Lemma 4.1 conditional-independence and variance steps, Lemma 4.2 per-level coloring and
iteration steps, Proposition 4.3 marginal and averaging steps, Section 5 winding/series bounds,
and the abstract deductions of Theorem 1.1 and Corollary 1.2). The concrete 3D continuum Bose gas
main theorems and unconditional Proposition 3.1 stand in `BoseSuperfluid.Paper.Statements`.
-/

@[expose] public section

namespace BoseSuperfluid

open Filter Topology Real MeasureTheory ProbabilityTheory

/-- Abstract Lemma 2.1(ii) from spectral form (2.8). -/
theorem lemma_2_1_ii {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (κ Z0 : ℝ) (hZ0 : 0 < Z0) (w : ι → ℝ) (hw : ∀ α, 0 ≤ w α) (hsum : HasSum w Z0)
    (φ : ι → ℝ)
    (hspec : ∀ t : ℝ, ((Z0 * mgf W μ t : ℝ) : ℂ) =
      Complex.exp (κ * t ^ 2) * ∑' α, (w α : ℂ) * Complex.exp (t * φ α * Complex.I)) :
    ∀ t : ℝ, mgf W μ t ≤ Real.exp (κ * t ^ 2) :=
  lemma_2_1_ii_proof μ W κ Z0 hZ0 w hw hsum φ hspec

/-- Abstract Lemma 2.1(i) analytic continuation step. -/
theorem lemma_2_1_i {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (Z0 : ℂ) (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ)
    (haxis : ∀ t : ℝ, Φ (-(t * Complex.I)) = Z0 * mgf W μ t) :
    ∀ θ : ℂ, Φ θ = Z0 * complexMGF W μ (θ * Complex.I) :=
  lemma_2_1_i_proof μ W hint Z0 Φ hΦ haxis

/-- Abstract Lemma 2.1(iii) superfluid-fraction winding-variance identity and bounds. -/
theorem lemma_2_1_iii {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (N : ℕ) (hN : 0 < N) (L T S c β : ℝ)
    (hL : 0 < L) (hT : 0 < T) (hS : 0 < S) (hc : 0 < c) (hβ : 0 < β)
    (hscale : T * L ^ 2 = S ^ 2 / (c * β))
    (Z : ℝ → ℝ) (hZ0 : 0 < Z 0) (hZ : ∀ θ : ℝ, (Z θ : ℂ) = Z 0 * complexMGF W μ (θ * Complex.I))
    (hint : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W ω)) μ)
    (hmgf : ∀ t : ℝ, mgf W μ t ≤ Real.exp (c * β * N * t ^ 2 / S ^ 2)) :
    superfluidFraction Z N L T = L ^ 2 * variance W μ / (2 * T⁻¹ * N) ∧
    superfluidFraction Z N L T = S ^ 2 * variance W μ / (2 * c * β * N) ∧
    0 ≤ superfluidFraction Z N L T ∧ superfluidFraction Z N L T ≤ 1 :=
  lemma_2_1_iii_proof μ W hW N hN L T S c β hL hT hS hc hβ hscale Z hZ0 hZ hint hmgf

/-- Lemma 4.1 variance inequality (4.3). -/
theorem lemma_4_1 {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (W w0 X Y : Ω → ℝ) (hw0 : MemLp w0 2 μ)
    (hw0m : StronglyMeasurable[m] w0) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hdecomp : W = w0 + X + Y) (huncorr : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m]) :
    μ[Var[W; μ | m]] ≤ variance W μ ∧
    μ[Var[W; μ | m]] = μ[Var[X; μ | m]] + μ[Var[Y; μ | m]] ∧
    μ[Var[X; μ | m]] ≤ variance W μ :=
  lemma_4_1_proof hm μ W w0 X Y hw0 hw0m hX hY hdecomp huncorr

/-- Proposition 3.1 Step 1 exponential expansion (3.7). -/
theorem prop_3_1_step1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ℕ) (X : ℕ → Ω → ℝ) (hXm : ∀ t, Measurable (X t))
    (hX0 : ∀ t ω, 0 ≤ X t ω) (hX1 : ∀ t ω, X t ω ≤ 1)
    (Cn B θ : ℝ) (hθ : 0 < θ) (hB : 0 ≤ B) (hsmall : (Real.exp θ - 1) * B ≤ 1 / 2)
    (hord : ∀ m : ℕ, 1 ≤ m → ∫ ω, ∑ s ∈ (Finset.range (h + 1)).powersetCard m, ∏ t ∈ s, X t ω ∂μ
      ≤ Cn * B ^ (m - 1)) :
    ∫ ω, (Real.exp (θ * ∑ t ∈ Finset.range (h + 1), X t ω) - 1) ∂μ ≤ 2 * Cn * (Real.exp θ - 1) :=
  prop_3_1_step1_proof μ h X hXm hX0 hX1 Cn B θ hθ hB hsmall hord

/-- Proposition 4.3(ii) elementary scalar bounds. -/
theorem prop_4_3_ii_bounds (z κ0 : ℝ) (I : ℕ) (hz : 0 ≤ z) (hzκ : z ≤ κ0) (hκ : 0 < κ0)
    (G a : ℝ) (hG : 1 ≤ G) (ha : 0 < a) :
    Real.exp (z * I) - 1 ≤ z / κ0 * (Real.exp (κ0 * I) - 1) ∧
    z / κ0 * (Real.exp (κ0 * I) - 1) ≤ Real.exp (κ0 * I) - 1 ∧
    (1 + (G - 1) / a) ^ I ≤ Real.exp (G * I / a) :=
  prop_4_3_ii_bounds_proof z κ0 I hz hzκ hκ G a hG ha

/-- Lemma 4.1 conditional uncorrelatedness from conditional independence. -/
theorem lemma_4_1_condIndep {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (hm : m ≤ mΩ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : CondIndepFun m hm X Y μ) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] :=
  lemma_4_1_condIndep_proof hm μ X Y hX hY hXY

/-- Lemma 4.2 per-level bound (4.7) for one conditional law. -/
theorem lemma_4_2_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M n : ℕ) (hM : 0 < M) (X : Fin M → Fin n → Ω → ℝ)
    (hm : ∀ c i, Measurable (X c i)) (hi : ∀ c, iIndepFun (X c) μ)
    (A B b0 z : ℝ) (hb0 : 0 < b0) (hz : 0 ≤ z) (hsmall : (M * z) * (B * b0) ≤ 1)
    (hnn : ∀ c i ω, 0 ≤ X c i ω) (hdet : ∀ c i ω, X c i ω ≤ B * b0)
    (hmean : ∀ c i, μ[X c i] ≤ A / b0) :
    ∫ ω, Real.exp (z * ∑ c, ∑ i, X c i ω) ∂μ ≤
      Real.exp (Real.exp 1 * M * A / b0 * z * n) :=
  lemma_4_2_step_proof μ M n hM X hm hi A B b0 z hb0 hz hsmall hnn hdet hmean

/-- Lemma 4.2 downward iteration from (4.6) and (4.7) to (4.5). -/
theorem lemma_4_2 {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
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
    ∫ ω in E, (Real.exp (κ0 * Ifine ω) - 1) ∂μ ≤ Cn :=
  lemma_4_2_proof μ J hJ G hG hmono I hI0 hImeas hIbdd Ifine hIfm hIf0 E hE b0 C1 C3 c' κ κ0 Cn hb0 hC1 hC1b0 hC3 hκ0 hκ0c hκ0κ hfine hstep hcoarse

/-- Proposition 4.3(i) marginal identity. -/
theorem prop_4_3_i {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (X L0 L1 : Ω → ℝ) (hX : MemLp X 2 μ) (hL0 : MemLp L0 2 μ)
    (hL1 : MemLp L1 2 μ)
    (hmarg : ∀ s, MeasurableSet[m] s → ∫ ω in s, L1 ω ∂μ = ∫ ω in s, L0 ω ∂μ) :
    ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0 :=
  prop_4_3_i_proof hm μ X L0 L1 hX hL0 hL1 hmarg

/-- Proposition 4.3(ii) averaging step giving (4.9). -/
theorem prop_4_3_ii {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (H : MeasurableSpace Ω) (hH : H ≤ m₀)
    (E : Set Ω) (hE : MeasurableSet[H] E)
    (I A : Ω → ℝ) (q : Ω → ℕ) (hI0 : ∀ ω, 0 ≤ I ω) (hIm : Measurable[H] I)
    (hIbdd : ∃ M : ℝ, ∀ ω, I ω ≤ M) (hAm : Measurable[m₀] A) (hqm : Measurable[m₀] q)
    (hqI : ∀ ω, (q ω : ℝ) ≤ I ω)
    (G a b κ0 chi2 : ℝ) (hG : 1 ≤ G) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ κ0)
    (hA0 : ∀ ω ∈ E, 0 ≤ A ω) (hA : ∀ ω ∈ E, A ω ≤ Real.exp (a * I ω) * G ^ q ω)
    (hcoinc : μ[fun ω => G ^ q ω | H] ≤ᵐ[μ] fun ω => Real.exp (b * I ω))
    (hchi : chi2 = ∫ ω in E, (A ω - 1) ∂μ) :
    chi2 ≤ ∫ ω in E, (Real.exp (κ0 * I ω) - 1) ∂μ :=
  prop_4_3_ii_proof μ H hH E hE I A q hI0 hIm hIbdd hAm hqm hqI G a b κ0 chi2 hG ha hb hab hA0 hA hcoinc hchi

/-- Proof of Theorem 1.1(a) Cauchy–Schwarz step. -/
theorem thm_1_1_a_step {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (X L0 L1 : Ω → ℝ) (hX : MemLp X 2 μ) (hL0 : MemLp L0 2 μ)
    (hL1 : MemLp L1 2 μ) (C0 n : ℝ) (hC0 : 0 < C0) (hn : 0 < n)
    (hchi0 : ∫ ω, (L0 ω - 1) ^ 2 ∂μ ≤ C0 / n) (hchi1 : ∫ ω, (L1 ω - 1) ^ 2 ∂μ ≤ C0 / n)
    (hmarg : ∫ ω, (L1 ω - L0 ω) * (μ[X | m]) ω ∂μ = 0)
    (hshift : 1 / 2 ≤ ∫ ω, (L1 ω - L0 ω) * X ω ∂μ) :
    n / (16 * C0) ≤ μ[Var[X; μ | m]] :=
  thm_1_1_a_step_proof hm μ X L0 L1 hX hL0 hL1 C0 n hC0 hn hchi0 hchi1 hmarg hshift

/-- Abstract Theorem 1.1(a) from `SubcriticalInputs`. -/
theorem thm_1_1_a (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (h : ∃ C0 > 0, ∃ κ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, ∃ n : ℝ, κ * boxS ρ p.2 ≤ n ∧
      SubcriticalInputs (Zfun p.1 p.2 T) p.1 (boxS ρ p.2) cConst (betaR ρ T) C0 n) :
    0 < liminf (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T)
      (thermoLimit ρ) :=
  thm_1_1_a_proof Zfun ρ T hρ hT h

/-- Section 5 Cauchy–Schwarz winding bound. -/
theorem sec5_winding_sq {M N : ℕ} (hMN : M ≤ N) (w : Fin M → Fin 3 → ℤ) :
    ((∑ j, w j 0 : ℤ) : ℝ) ^ 2 ≤ N * ∑ j, wnorm (w j) ^ 2 :=
  sec5_winding_sq_proof hMN w

/-- Section 5 exponential series bound. -/
theorem sec5_series_bound (β z : ℝ) (hβ : 0 < β) (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ C > 0, ∀ S : ℝ, 1 ≤ S → ∀ N : ℕ, ∑ k ∈ Finset.Icc 1 N, ∑' w : Fin 3 → ℤ,
      (if w = 0 then 0 else
        wnorm w ^ 2 / ((k : ℝ) * ((k : ℝ) * β) ^ (3 / 2 : ℝ)) *
          Real.exp (-((k : ℝ) * |Real.log z|) - π * S ^ 2 * wnorm w ^ 2 / ((k : ℝ) * β)))
      ≤ C * Real.exp (-(gamma0 β z * S)) :=
  sec5_series_bound_proof β z hβ hz0 hz1

/-- Abstract Theorem 1.1(b) from `SupercriticalInputs`. -/
theorem thm_1_1_b (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ρ T : ℝ) (hρ : 0 < ρ) (hT : 0 < T)
    (hratio : ∃ C1 > 0, ∃ z ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      ∀ k ∈ Finset.Icc 1 p.1, Zfun (p.1 - k) p.2 T 0 / Zfun p.1 p.2 T 0 ≤ C1 * z ^ k)
    (hcyc : ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      SupercriticalInputs (Zfun p.1 p.2 T) (fun j => Zfun j p.2 T 0) p.1 (boxS ρ p.2) cConst
        (betaR ρ T)) :
    (∃ C > 0, ∃ γ > 0, ∀ᶠ p : ℕ × ℝ in thermoLimit ρ,
      0 ≤ superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ∧
      superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T ≤ C * p.2 ^ 5 * Real.exp (-(γ * p.2))) ∧
    Tendsto (fun p : ℕ × ℝ => superfluidFraction (Zfun p.1 p.2 T) p.1 p.2 T) (thermoLimit ρ)
      (𝓝 0) :=
  thm_1_1_b_proof Zfun ρ T hρ hT hratio hcyc

/-- Abstract Corollary 1.2 from Theorem 1.1 conclusions. -/
theorem cor_1_2 (fs : ℕ → ℝ → ℝ → ℝ)
    (hbd : ∃ ρmax > 0, ∀ ρ ∈ Set.Ioo 0 ρmax, ∀ T > 0,
      ∀ᶠ p : ℕ × ℝ in thermoLimit ρ, 0 ≤ fs p.1 p.2 T ∧ fs p.1 p.2 T ≤ 1)
    (ha : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, 0 < T →
      T ≤ (1 - ε) * Tid ρ → 0 < liminf (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ))
    (hb : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ ρ0 > 0, ∀ ρ ∈ Set.Ioo 0 ρ0, ∀ T, (1 + ε) * Tid ρ ≤ T →
      Tendsto (fun p : ℕ × ℝ => fs p.1 p.2 T) (thermoLimit ρ) (𝓝 0)) :
    Tendsto (fun ρ => TsMinus fs ρ / Tid ρ) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ρ => TsPlus fs ρ / Tid ρ) (𝓝[>] 0) (𝓝 1) :=
  cor_1_2_proof fs hbd ha hb

/-- Abstract Theorem 1.1 from finite-volume inputs. -/
theorem thm_1_1 (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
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
          (thermoLimit ρ) (𝓝 0)) :=
  thm_1_1_proof Zfun ε hε hA hB

/-- Abstract Corollary 1.2 from finite-volume inputs. -/
theorem cor_1_2_model (Zfun : ℕ → ℝ → ℝ → ℝ → ℝ)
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
      (𝓝[>] 0) (𝓝 1) :=
  cor_1_2_model_proof Zfun hwind hA hB

end BoseSuperfluid
