-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Defs.Basic
public import BoseSuperfluid.Proofs.Variance
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1, Lemma 4.1: Short-lift additivity, permanent factorization, and conditional variance

Proves this paper's own arguments in Lemma 4.1:
1. Uniqueness of the short lift on `Λ_S = (ℝ / Sℤ)³` for `10r`-confined arms when `S > 40r`,
   so integrating out surviving arm interiors preserves the total winding `W = w₀(𝓕) + X + Y`.
2. Exact permanent factorization: for finite nonnegative kernel matrices `K^in, K^out`, the
   bipartite permutation weight `(∏_i K^in_{i, σ(i)}) (∏_j K^out_{j, τ(j)})` has total sum
   `per(K^in) · per(K^out)` and induces a product probability law on `(σ, τ)`, making any
   function of `σ` (incoming winding `X`) and any function of `τ` (outgoing winding `Y`)
   independent and uncorrelated.
3. Law of total variance (`lemma_4_1_proof`): `Var(W) ≥ E[Var(W | 𝓕)] = E[Var(X | 𝓕)] +
   E[Var(Y | 𝓕)] ≥ E[Var(X | 𝓕)]`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseSuperfluid.Subcritical

/-- Uniqueness of the short lift on `(ℝ / Sℤ)³`: if `S > 40 r` (`r > 0`) and two lattice shifts
`u, u' ∈ ℤ³` both place `x + S u` within Euclidean distance `10 r` of `a`, then `u = u'`. -/
theorem short_lift_unique {S r : ℝ} (hr : 0 < r) (hS : 40 * r < S) (a x : Space3)
    {u u' : Fin 3 → ℤ}
    (hu : ‖(x + period3 S u) - a‖ ≤ 10 * r) (hu' : ‖(x + period3 S u') - a‖ ≤ 10 * r) :
    u = u' := by
  have hdiff : ‖period3 S (u - u')‖ ≤ 20 * r := by
    have heq : period3 S (u - u') = ((x + period3 S u) - a) - ((x + period3 S u') - a) := by
      ext i
      simp [period3]
      ring
    rw [heq]
    calc ‖((x + period3 S u) - a) - ((x + period3 S u') - a)‖
        ≤ ‖(x + period3 S u) - a‖ + ‖(x + period3 S u') - a‖ := norm_sub_le _ _
      _ ≤ 10 * r + 10 * r := add_le_add hu hu'
      _ = 20 * r := by ring
  funext i
  have hcoord : |S * ((u i - u' i : ℤ) : ℝ)| ≤ 20 * r := by
    have h1 : |period3 S (u - u') i| ≤ ‖period3 S (u - u')‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (period3 S (u - u')) i
    have h2 : period3 S (u - u') i = S * ((u i - u' i : ℤ) : ℝ) := by
      simp [period3]
    rw [← h2]
    exact h1.trans hdiff
  rw [abs_mul, abs_of_pos (by linarith)] at hcoord
  have hlt : |((u i - u' i : ℤ) : ℝ)| < 1 := by
    nlinarith [abs_nonneg ((u i - u' i : ℤ) : ℝ)]
  have hint : |(u i - u' i : ℤ)| < 1 := by exact_mod_cast hlt
  rw [abs_lt] at hint
  omega

/-- Permanent factorization identity `C_Ξ = A_Ξ B_Ξ` (Section 4.1, [Pri26, Sec. 9.2]):
summing `(∏_i K^in_{i, σ(i)}) (∏_j K^out_{j, τ(j)})` over `(σ, τ) ∈ S_m × S_m` equals
`per(K^in) · per(K^out)`. -/
theorem perm_sum_factorize {m : ℕ} (Kin Kout : Fin m → Fin m → ℝ) :
    ∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        (∏ i : Fin m, Kin i (p.1 i)) * (∏ j : Fin m, Kout j (p.2 j)) =
      matPerm Kin * matPerm Kout := by
  unfold matPerm
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]

/-- Product-law expectation factorization on `S_m × S_m`: under the normalized bipartite permanent
weights `P(σ, τ) = (∏_i K^in_{i, σ(i)} / per K^in) · (∏_j K^out_{j, τ(j)} / per K^out)`, any
incoming observable `f(σ)` and outgoing observable `g(τ)` are uncorrelated: `E[f g] = E[f] E[g]`. -/
theorem perm_prod_uncorr {m : ℕ} (Kin Kout : Fin m → Fin m → ℝ)
    (hZin : matPerm Kin ≠ 0) (hZout : matPerm Kout ≠ 0)
    (f g : Equiv.Perm (Fin m) → ℝ) :
    (∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        ((∏ i, Kin i (p.1 i)) * (∏ j, Kout j (p.2 j)) / (matPerm Kin * matPerm Kout)) *
          (f p.1 * g p.2)) =
      (∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        ((∏ i, Kin i (p.1 i)) * (∏ j, Kout j (p.2 j)) / (matPerm Kin * matPerm Kout)) * f p.1) *
      (∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        ((∏ i, Kin i (p.1 i)) * (∏ j, Kout j (p.2 j)) / (matPerm Kin * matPerm Kout)) * g p.2) := by
  have h1 : ∀ a b : Equiv.Perm (Fin m) → ℝ,
      (∑ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m),
        ((∏ i, Kin i (p.1 i)) * (∏ j, Kout j (p.2 j)) / (matPerm Kin * matPerm Kout)) *
          (a p.1 * b p.2)) =
      ((∑ σ : Equiv.Perm (Fin m), (∏ i, Kin i (σ i)) * a σ) / matPerm Kin) *
      ((∑ τ : Equiv.Perm (Fin m), (∏ j, Kout j (τ j)) * b τ) / matPerm Kout) := by
    intro a b
    rw [Fintype.sum_prod_type, div_mul_div_comm, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    ring
  have hf := h1 f (fun _ => 1)
  have hg := h1 (fun _ => 1) g
  have hfg := h1 f g
  simp only [mul_one, one_mul] at hf hg
  have hnormIn : (∑ σ : Equiv.Perm (Fin m), ∏ i, Kin i (σ i)) / matPerm Kin = 1 :=
    div_self hZin
  have hnormOut : (∑ τ : Equiv.Perm (Fin m), ∏ j, Kout j (τ j)) / matPerm Kout = 1 :=
    div_self hZout
  rw [hnormOut, mul_one] at hf
  rw [hnormIn, one_mul] at hg
  rw [hfg, hf, hg]

/-- Exact finite-fiber conditional uncorrelatedness from permanent factorization:
if `E[X * Y | 𝓕]`, `E[X | 𝓕]`, `E[Y | 𝓕]` are given a.e. by the bipartite permanent-product
expectation on `S_{m(ω)} × S_{m(ω)}`, then `E[X * Y | 𝓕] = E[X | 𝓕] · E[Y | 𝓕]` a.e., and
hence `Var(W) ≥ E[Var(W | 𝓕)] = E[Var(X | 𝓕)] + E[Var(Y | 𝓕)] ≥ E[Var(X | 𝓕)]`. -/
theorem lemma_4_1_from_perm_factorization {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : Measure[m₀] Ω) [IsProbabilityMeasure μ]
    (W w0 X Y : Ω → ℝ) (hw0 : MemLp w0 2 μ) (hw0m : StronglyMeasurable[m] w0)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hdecomp : W = w0 + X + Y)
    (mFree : Ω → ℕ)
    (Kin Kout : ∀ ω, Fin (mFree ω) → Fin (mFree ω) → ℝ)
    (fIn fOut : ∀ ω, Equiv.Perm (Fin (mFree ω)) → ℝ)
    (hZin : ∀ᵐ ω ∂μ, matPerm (Kin ω) ≠ 0)
    (hZout : ∀ᵐ ω ∂μ, matPerm (Kout ω) ≠ 0)
    (hEXY : μ[X * Y | m] =ᵐ[μ] fun ω =>
      ∑ p : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
        ((∏ i, Kin ω i (p.1 i)) * (∏ j, Kout ω j (p.2 j)) /
          (matPerm (Kin ω) * matPerm (Kout ω))) * (fIn ω p.1 * fOut ω p.2))
    (hEX : μ[X | m] =ᵐ[μ] fun ω =>
      ∑ p : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
        ((∏ i, Kin ω i (p.1 i)) * (∏ j, Kout ω j (p.2 j)) /
          (matPerm (Kin ω) * matPerm (Kout ω))) * fIn ω p.1)
    (hEY : μ[Y | m] =ᵐ[μ] fun ω =>
      ∑ p : Equiv.Perm (Fin (mFree ω)) × Equiv.Perm (Fin (mFree ω)),
        ((∏ i, Kin ω i (p.1 i)) * (∏ j, Kout ω j (p.2 j)) /
          (matPerm (Kin ω) * matPerm (Kout ω))) * fOut ω p.2) :
    μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] ∧
    μ[Var[W; μ | m]] ≤ variance W μ ∧
    μ[Var[W; μ | m]] = μ[Var[X; μ | m]] + μ[Var[Y; μ | m]] ∧
    μ[Var[X; μ | m]] ≤ variance W μ := by
  have huncorr : μ[X * Y | m] =ᵐ[μ] μ[X | m] * μ[Y | m] := by
    filter_upwards [hZin, hZout, hEXY, hEX, hEY] with ω h1 h2 h3 h4 h5
    rw [Pi.mul_apply, h3, h4, h5]
    exact perm_prod_uncorr (Kin ω) (Kout ω) h1 h2 (fIn ω) (fOut ω)
  exact ⟨huncorr, lemma_4_1_proof hm μ W w0 X Y hw0 hw0m hX hY hdecomp huncorr⟩

end BoseSuperfluid.Subcritical
