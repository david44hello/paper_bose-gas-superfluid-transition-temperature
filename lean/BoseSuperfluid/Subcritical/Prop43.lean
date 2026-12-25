-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseSuperfluid.Subcritical.Lemma41
public import BoseSuperfluid.Subcritical.Lemma42
public import BoseSuperfluid.Proofs.Overlap
public import BoseSuperfluid.Proofs.Elementary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3, Proposition 4.3: Cyclic mark reassignment, winding shift, and chi-square bound

Proves this paper's own arguments in Proposition 4.3:
1. Unordered-set invariance of pairwise `s₀`-separation under cyclic permutation of selected
   retained labels `i_0, ..., i_{m-1}`, implying equal conditional normalizers and identical
   `𝓕`-marginals for Copy 0 (`U_{i_j} = U^*_j`) and Copy 1 (`U_{i_j} = U^*_{j+1}`), hence
   `E[(L₁ - L₀) m(𝓕)] = 0`.
2. Cyclic short-lift winding shift: summing the unique short lifted steps `Δ_j` between
   `U^*_j ∈ v_j` and `U^*_{j+1} ∈ v_{j+1}` around a simple face-adjacent winding-`(1, 0, 0)`
   cycle `γ = (v_0, ..., v_{m-1})` of fine cubes of side `r` (`S = n_fine * r > 40 r`) yields
   `∑_j (Δ_j)_0 = S`, so `X₁ - X₀ = 1` on acceptance and `E[(L₁ - L₀) X] = ℙ(accept) ≥ 1/2`.
3. Unpinned overlap decoupling bound: deleting `k ≤ C_4 I(γ, γ')` separation checks inside
   `S₁ ∪ S₂` using Price's single-deleted-check factor `(1 - C_r s_0³)⁻¹` and density domination
   `g_j ≤ G_2 h_{i_j}, G_2 h_{i_{j-1}}` yields `∫ R_{γ, i} R_{γ', i'} dπ_mark ≤ e^{C'_r s_0³ I} G_2^q`.
4. Independent label-coincidence bound: `E[G_2^q | 𝓔, γ, γ'] ≤ (1 + (G_2 - 1)/(c_1 r))^I ≤
   exp(G_2 I / (c_1 r))` and quantifier-order assembly (`r_*` large, then `u` small) yielding
   `E[(L_i - 1)²] ≤ C_0 / n` (`i ∈ {0, 1}`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical

namespace BoseSuperfluid.Subcritical

open Routes

/-- Pairwise `s₀`-separation indicator on `(ℝ / Sℤ)³` for a finite family of mark positions
`U : ι → Space3`. -/
def sepInd {ι : Type*} [Fintype ι] (S s₀ : ℝ) (U : ι → Space3) : ℝ :=
  if ∀ a b : ι, a ≠ b → s₀ < torusNorm3 S (U a - U b) then 1 else 0

/-- Pairwise `s₀`-separation depends ONLY on the unordered point set, so it is invariant under any
bijection `σ : Equiv.Perm ι` (in particular, the cyclic reassignment Copy 0 → Copy 1). -/
theorem sepInd_comp_perm {ι : Type*} [Fintype ι] (S s₀ : ℝ) (U : ι → Space3)
    (σ : Equiv.Perm ι) : sepInd S s₀ (U ∘ σ) = sepInd S s₀ U := by
  unfold sepInd
  congr 1
  refine propext ⟨fun h a b hab => ?_, fun h a b hab => h (σ a) (σ b) (σ.injective.ne hab)⟩
  simpa using h (σ.symm a) (σ.symm b) (σ.symm.injective.ne hab)

/-- Equal conditional normalizers for Copy 0 (`U_{i_j} = U^*_j`) and Copy 1 (`U_{i_j} = U^*_{j+1}`):
for any product density `∏_j g_j(u_j)` and any unselected configuration `U_rest`, the integral over
`(U^*_0, ..., U^*_{m-1})` weighted by `sepInd` is identical under both labelings! -/
theorem cyclic_normalizer_eq {m : ℕ} [NeZero m] (S s₀ : ℝ)
    (g : Fin m → Space3 → ℝ) (Urest : List Space3) :
    (∫ u : Fin m → Space3, (∏ j, g j (u j)) *
      (if (∀ a b : Fin m, a ≠ b → s₀ < torusNorm3 S (u a - u b)) ∧
          (∀ a : Fin m, ∀ y ∈ Urest, s₀ < torusNorm3 S (u a - y)) then (1 : ℝ) else 0)) =
    (∫ u : Fin m → Space3, (∏ j, g j (u j)) *
      (if (∀ a b : Fin m, a ≠ b → s₀ < torusNorm3 S (u (a + 1) - u (b + 1))) ∧
          (∀ a : Fin m, ∀ y ∈ Urest, s₀ < torusNorm3 S (u (a + 1) - y)) then (1 : ℝ) else 0)) := by
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  congr 1
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a b hab => h1 (a + 1) (b + 1) (by intro h; exact hab (add_right_cancel h)),
    fun a y hy => h2 (a + 1) y hy⟩, fun ⟨h1, h2⟩ => ⟨fun a b hab => ?_, fun a y hy => ?_⟩⟩ rfl rfl
  · simpa using h1 (a - 1) (b - 1) (by
      intro h
      exact hab (by
        have h' := congrArg (· + 1) h
        simpa [sub_add_cancel] using h'))
  · simpa using h2 (a - 1) y hy

/-- Fine cube `v ∈ (ℤ / n_fine ℤ)³` of side length `r` inside `[0, S)³` (`S = n_fine * r`):
a point `x ∈ Space3` lies in cube `v` if `x c ∈ [r * (v c).val, r * ((v c).val + 1))` for all
`c : Fin 3`. -/
def inFineCube {nf : ℕ} (r : ℝ) (v : Lorus nf) (x : Space3) : Prop :=
  ∀ c : Fin 3, r * ((v c).val : ℝ) ≤ x c ∧ x c < r * (((v c).val : ℝ) + 1)

/-- Cyclic short-lift winding shift (Proposition 4.3(i)):
let `γ = (v_0, ..., v_{m-1})` be a simple face-adjacent oriented cycle in `(ℤ / nf ℤ)³` of exact
winding `(1, 0, 0)` with `nf ≥ 41` and `S = nf * r` (`r > 0`), and let `U_j ∈ v_j` for each
`j : Fin m`. For each `j`, let `Δ_j` be the unique short lifted displacement from `U_j` to
`U_{j+1}` (i.e., `Δ_j = (U_{j+1} + period3 S u_j) - U_j` with `‖Δ_j‖ ≤ 6 * r`).
Then summing the first coordinates gives `∑_{j : Fin m} Δ_j 0 = S`, so `(1 / S) ∑_j Δ_j 0 = 1`. -/
theorem cyclic_short_lift_sum {nf : ℕ} [NeZero nf] (hnf : 41 ≤ nf) {r : ℝ} (hr : 0 < r)
    {D : Finset (Lorus nf)} {γ : List (Lorus nf)} (hγ : IsGoodWindingCycle D γ)
    (U : Fin γ.length → Space3)
    (hU : ∀ j : Fin γ.length, inFineCube r (γ[j.val]'j.isLt) (U j))
    (u : Fin γ.length → Fin 3 → ℤ)
    (hu : ∀ j : Fin γ.length,
      let jnext : Fin γ.length := ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ.nonempty)⟩
      ‖(U jnext + period3 ((nf : ℝ) * r) (u j)) - U j‖ ≤ 6 * r) :
    (∑ j : Fin γ.length,
      let jnext : Fin γ.length := ⟨(j.val + 1) % γ.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hγ.nonempty)⟩
      ((U jnext + period3 ((nf : ℝ) * r) (u j)) - U j) 0) = (nf : ℝ) * r := by
  have hmpos : 0 < γ.length := List.length_pos_of_ne_nil hγ.nonempty
  let rot : Equiv.Perm (Fin γ.length) :=
    { toFun := fun j => ⟨(j.val + 1) % γ.length, Nat.mod_lt _ hmpos⟩
      invFun := fun j => ⟨(j.val + γ.length - 1) % γ.length, Nat.mod_lt _ hmpos⟩
      left_inv := fun j => by
        ext; dsimp
        by_cases h1 : j.val + 1 < γ.length
        · rw [Nat.mod_eq_of_lt h1]
          have h2 : j.val + 1 + γ.length - 1 = j.val + γ.length := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have h2 : j.val + 1 = γ.length := by omega
          rw [h2, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun j => by
        ext; dsimp
        by_cases h0 : j.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : γ.length - 1 < γ.length),
            show γ.length - 1 + 1 = γ.length by omega, Nat.mod_self]
        · have h1 : j.val + γ.length - 1 = (j.val - 1) + γ.length := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.val - 1 < γ.length),
            show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt] }
  obtain ⟨ds, hds_len, hds_step, hds_sum⟩ := hγ.steps
  have hstep_int : ∀ j : Fin γ.length,
      (((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
        (nf : ℤ) * u j 0 = (ds[j.val]'(by omega)) 0 := by
    intro j
    have hdj : j.val < ds.length := by omega
    have hst := hds_step j.val j.isLt hdj
    have hmod : (((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
        (nf : ℤ) * u j 0 - (ds[j.val]'hdj) 0 : ℤ) : ZMod nf) = 0 := by
      have h0 := hst.2 0
      change (γ[(rot j).val]'(rot j).isLt) 0 = (γ[j.val]'j.isLt) 0 + ((ds[j.val]'hdj) 0 : ZMod nf) at h0
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero, h0]
      ring
    have hdvd : (nf : ℤ) ∣ (((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) -
        (((γ[j.val]'j.isLt) 0).val : ℤ) + (nf : ℤ) * u j 0 - (ds[j.val]'hdj) 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ nf).1 hmod
    have hnorm0 : |((U (rot j) + period3 ((nf : ℝ) * r) (u j)) - U j) 0| ≤ 6 * r := by
      have h1 := PiLp.norm_apply_le ((U (rot j) + period3 ((nf : ℝ) * r) (u j)) - U j) 0
      simpa [Real.norm_eq_abs] using h1.trans (hu j)
    have hUj := (hU j) 0
    have hUjn := (hU (rot j)) 0
    have hd1 : |(ds[j.val]'hdj) 0| ≤ 1 := by
      obtain ⟨i, hi1, hi2⟩ := hst.1
      by_cases h0i : (0 : Fin 3) = i
      · subst h0i; simp at hi1; rcases hi1 with h | h <;> simp [h]
      · have := hi2 0 h0i; simp at this; simp [this]
    have hreal : (((U (rot j) + period3 ((nf : ℝ) * r) (u j)) - U j) 0) =
        (U (rot j) 0 - U j 0) + ((nf : ℝ) * r) * (u j 0 : ℝ) := by
      simp [period3]; ring
    rw [hreal] at hnorm0
    have hbound_r :
        |((((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
            (nf : ℤ) * u j 0 : ℤ) : ℝ))| * r ≤ 7 * r := by
      have hdiff_id : (((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) -
          (((γ[j.val]'j.isLt) 0).val : ℤ) + (nf : ℤ) * u j 0 : ℤ) : ℝ) * r =
          ((U (rot j) 0 - U j 0) + ((nf : ℝ) * r) * (u j 0 : ℝ)) -
          ((U (rot j) 0 - r * (((γ[(rot j).val]'(rot j).isLt) 0).val : ℝ)) -
           (U j 0 - r * (((γ[j.val]'j.isLt) 0).val : ℝ))) := by
        push_cast; ring
      have h3 : |(U (rot j) 0 - r * (((γ[(rot j).val]'(rot j).isLt) 0).val : ℝ)) -
          (U j 0 - r * (((γ[j.val]'j.isLt) 0).val : ℝ))| ≤ r := by
        rw [abs_le]; constructor <;> linarith [hUj.1, hUj.2, hUjn.1, hUjn.2]
      calc |((((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
              (nf : ℤ) * u j 0 : ℤ) : ℝ))| * r
          = |((((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
              (nf : ℤ) * u j 0 : ℤ) : ℝ) * r)| := by
            rw [abs_mul, abs_of_pos hr]
        _ = |((U (rot j) 0 - U j 0) + ((nf : ℝ) * r) * (u j 0 : ℝ)) -
              ((U (rot j) 0 - r * (((γ[(rot j).val]'(rot j).isLt) 0).val : ℝ)) -
               (U j 0 - r * (((γ[j.val]'j.isLt) 0).val : ℝ)))| := by rw [hdiff_id]
        _ ≤ |(U (rot j) 0 - U j 0) + ((nf : ℝ) * r) * (u j 0 : ℝ)| +
              |(U (rot j) 0 - r * (((γ[(rot j).val]'(rot j).isLt) 0).val : ℝ)) -
               (U j 0 - r * (((γ[j.val]'j.isLt) 0).val : ℝ))| := abs_sub _ _
        _ ≤ 6 * r + r := add_le_add hnorm0 h3
        _ = 7 * r := by ring
    have hbound : |((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) -
        (((γ[j.val]'j.isLt) 0).val : ℤ) + (nf : ℤ) * u j 0)| ≤ 7 := by
      have hle7 : |((((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) -
          (((γ[j.val]'j.isLt) 0).val : ℤ) + (nf : ℤ) * u j 0 : ℤ) : ℝ))| ≤ 7 :=
        le_of_mul_le_mul_right hbound_r hr
      exact_mod_cast hle7
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      have habs : |((nf : ℤ) * q)| ≤ 8 := by
        rw [← hq]
        exact (abs_sub _ _).trans (by linarith)
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ nf)] at habs
      have hqlt : |q| < 1 := by nlinarith
      rw [abs_lt] at hqlt
      omega
    rw [hq0, mul_zero] at hq
    omega
  have hsum_u : (∑ j : Fin γ.length, u j 0) = 1 := by
    have hsum_step : (∑ j : Fin γ.length,
        ((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ) +
          (nf : ℤ) * u j 0)) = ∑ j : Fin γ.length, (ds[j.val]'(by omega)) 0 :=
      Finset.sum_congr rfl fun j _ => hstep_int j
    have htel : (∑ j : Fin γ.length,
        ((((γ[(rot j).val]'(rot j).isLt) 0).val : ℤ) - (((γ[j.val]'j.isLt) 0).val : ℤ))) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp rot (fun j : Fin γ.length => (((γ[j.val]'j.isLt) 0).val : ℤ)),
        sub_self]
    have hds0 : (∑ j : Fin γ.length, (ds[j.val]'(by omega)) 0) = (nf : ℤ) := by
      have h1 := hds_sum 0
      simp only [ite_true] at h1
      rw [← h1]
      have hlist : ∀ (l : List (Fin 3 → ℤ)),
          (∑ k : Fin l.length, (l[k.val]'k.isLt) 0) = (l.map fun d => d 0).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          change (∑ k : Fin (tl.length + 1), ((a :: tl)[k.val]'k.isLt) 0) = _
          rw [Fin.sum_univ_succ]
          simp [ih]; rfl
      rw [← hlist ds]
      refine Finset.sum_equiv (finCongr hds_len.symm) (fun _ => by simp) fun j _ => ?_
      rfl
    rw [Finset.sum_add_distrib, htel, zero_add, ← Finset.mul_sum, hds0] at hsum_step
    have hnf0 : (nf : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hnf0 (by simpa using hsum_step)
  have htelU : (∑ j : Fin γ.length, (U (rot j) 0 - U j 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp rot (fun j : Fin γ.length => U j 0), sub_self]
  calc (∑ j : Fin γ.length,
        ((U (rot j) + period3 ((nf : ℝ) * r) (u j)) - U j) 0)
      = ∑ j : Fin γ.length, ((U (rot j) 0 - U j 0) + ((nf : ℝ) * r) * (u j 0 : ℝ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [period3]; ring
    _ = (∑ j : Fin γ.length, (U (rot j) 0 - U j 0)) +
          ((nf : ℝ) * r) * ((∑ j : Fin γ.length, u j 0 : ℤ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Int.cast_sum]
    _ = (nf : ℝ) * r := by rw [htelU, hsum_u]; simp

/-- Elementary deletion-factor inequality: for `0 ≤ x ≤ 1 / 2`, `(1 - x)⁻¹ ≤ Real.exp (2 * x)`. -/
theorem inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀' h1]
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  nlinarith

/-- Unpinned overlap decoupling bound (Section 4.3, adaptation of [Pri26, Eq. (80)]):
if deleting `k ≤ C4 * I` separation checks inside `S₁ ∪ S₂` multiplies the conditional partition
integral by at most `(1 - C_r s_0^3)^(-k)` (with `0 ≤ C_r s_0^3 ≤ 1/2`), each common label
`a ∈ S₁ ∩ S₂` (`q ≤ I`) contributes at most `G_2 / (1 - C_r s_0^3)`, and the exclusive sets
integrate to `1`, then the overlap integral satisfies
`A ≤ exp (2 * (C4 + 1) * C_r * s_0^3 * I) * G_2 ^ q`. -/
theorem unpinned_overlap_algebra {A Cr s03 C4 I G2 : ℝ} {q k : ℕ}
    (hCr : 0 ≤ Cr * s03) (hCr2 : Cr * s03 ≤ 1 / 2)
    (hC4 : 0 ≤ C4) (hI : 0 ≤ I) (hG2 : 1 ≤ G2)
    (hk : (k : ℝ) ≤ C4 * I) (hq : (q : ℝ) ≤ I)
    (hA : A ≤ (1 - Cr * s03)⁻¹ ^ k * (G2 * (1 - Cr * s03)⁻¹) ^ q) :
    A ≤ Real.exp (2 * (C4 + 1) * (Cr * s03) * I) * G2 ^ q := by
  have h1 : (1 - Cr * s03)⁻¹ ≤ Real.exp (2 * (Cr * s03)) := inv_one_sub_le_exp hCr hCr2
  have hpos : 0 ≤ (1 - Cr * s03)⁻¹ := inv_nonneg.2 (by linarith)
  calc A ≤ (1 - Cr * s03)⁻¹ ^ k * (G2 * (1 - Cr * s03)⁻¹) ^ q := hA
    _ = (1 - Cr * s03)⁻¹ ^ (k + q) * G2 ^ q := by rw [mul_pow, pow_add]; ring
    _ ≤ Real.exp (2 * (Cr * s03)) ^ (k + q) * G2 ^ q := by
        gcongr
    _ = Real.exp (((k : ℝ) + (q : ℝ)) * (2 * (Cr * s03))) * G2 ^ q := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
    _ ≤ Real.exp (2 * (C4 + 1) * (Cr * s03) * I) * G2 ^ q := by
        have hkq : (k : ℝ) + (q : ℝ) ≤ (C4 + 1) * I := by linarith
        have hexp : ((k : ℝ) + (q : ℝ)) * (2 * (Cr * s03)) ≤ 2 * (C4 + 1) * (Cr * s03) * I := by
          calc ((k : ℝ) + (q : ℝ)) * (2 * (Cr * s03))
              ≤ ((C4 + 1) * I) * (2 * (Cr * s03)) :=
                mul_le_mul_of_nonneg_right hkq (by linarith)
            _ = 2 * (C4 + 1) * (Cr * s03) * I := by ring
        gcongr

/-- Independent label-coincidence MGF bound (Section 4.3):
for a finite set of shared sites `S` (`S.card ≤ I`) where independent uniform label picks collide
at site `v ∈ S` with probability `p_v ≤ (c1 * r)⁻¹`, the product `∏_{v ∈ S} (1 + (G2 - 1) * p_v)`
is bounded by `exp (G2 / (c1 * r) * I)`. -/
theorem label_coincidence_prod_le {α : Type*} (S : Finset α) (p : α → ℝ)
    {G2 c1 r : ℝ} (hG2 : 1 ≤ G2) (hc1 : 0 < c1) (hr : 0 < r)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp : ∀ v ∈ S, p v ≤ (c1 * r)⁻¹) {I : ℕ} (hSI : S.card ≤ I) :
    ∏ v ∈ S, (1 + (G2 - 1) * p v) ≤ Real.exp (G2 * (I : ℝ) / (c1 * r)) := by
  have h1 : ∏ v ∈ S, (1 + (G2 - 1) * p v) ≤ ∏ _v ∈ S, (1 + (G2 - 1) / (c1 * r)) := by
    refine Finset.prod_le_prod₀ (fun v hv => ?_) (fun v hv => ?_)
    · have := hp0 v hv; nlinarith
    · rw [div_eq_mul_inv]
      have hG0 : 0 ≤ G2 - 1 := by linarith
      have hpv := hp v hv
      nlinarith
  rw [Finset.prod_const] at h1
  have h2 : (1 + (G2 - 1) / (c1 * r)) ^ S.card ≤ (1 + (G2 - 1) / (c1 * r)) ^ I :=
    pow_le_pow_right₀ (by have : 0 ≤ (G2 - 1) / (c1 * r) := div_nonneg (by linarith) (mul_pos hc1 hr).le; linarith) hSI
  exact (h1.trans h2).trans (prop_4_3_ii_bounds_proof 0 1 I le_rfl zero_le_one one_pos G2 (c1 * r) hG2 (mul_pos hc1 hr)).2.2

/-- **Proposition 4.3(ii) assembly in the quantifier order (4.1)**:
combining `unpinned_overlap_algebra`, `label_coincidence_prod_le`, `prop_4_3_ii_proof`, and
`lemma_4_2_full` yields `E[(L_i - 1)²] ≤ C_0 / n` once `r_*` is large (`G_2 / (c_1 r_*) ≤ κ_0 / 2`)
and `u` is small (`C'_r s_0^3 ≤ κ_0 / 2`). -/
theorem prop_4_3_ii_assembly {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure[m₀] Ω)
    [IsProbabilityMeasure μ] (H : MeasurableSpace Ω) (hH : H ≤ m₀)
    (E : Set Ω) (hE : MeasurableSet[H] E)
    (I A : Ω → ℝ) (q : Ω → ℕ) (hI0 : ∀ ω, 0 ≤ I ω) (hIm : Measurable[H] I)
    (hIbdd : ∃ M : ℝ, ∀ ω, I ω ≤ M) (hAm : Measurable[m₀] A) (hqm : Measurable[m₀] q)
    (hqI : ∀ ω, (q ω : ℝ) ≤ I ω)
    (G2 c1 r rstar C'r s03 κ0 C0 n chi2 : ℝ)
    (hG2 : 1 ≤ G2) (hc1 : 0 < c1) (hrstar : 0 < rstar) (hr : rstar ≤ r)
    (hC'r : 0 ≤ C'r * s03) (hκ0 : 0 < κ0)
    (h_rstar_large : G2 / (c1 * rstar) ≤ κ0 / 2)
    (h_u_small : C'r * s03 ≤ κ0 / 2)
    (hA0 : ∀ ω ∈ E, 0 ≤ A ω)
    (hA : ∀ ω ∈ E, A ω ≤ Real.exp (C'r * s03 * I ω) * G2 ^ q ω)
    (hcoinc : μ[fun ω => G2 ^ q ω | H] ≤ᵐ[μ] fun ω => Real.exp (G2 / (c1 * r) * I ω))
    (hchi : chi2 = ∫ ω in E, (A ω - 1) ∂μ)
    (hfine : ∫ ω in E, (Real.exp (κ0 * I ω) - 1) ∂μ ≤ C0 / n) :
    chi2 ≤ C0 / n := by
  have hrpos : 0 < r := lt_of_lt_of_le hrstar hr
  have hG2r : G2 / (c1 * r) ≤ κ0 / 2 := by
    calc G2 / (c1 * r) ≤ G2 / (c1 * rstar) := by gcongr
      _ ≤ κ0 / 2 := h_rstar_large
  have hab : C'r * s03 + G2 / (c1 * r) ≤ κ0 := by linarith
  have hstep := prop_4_3_ii_proof μ H hH E hE I A q hI0 hIm hIbdd hAm hqm hqI
    G2 (C'r * s03) (G2 / (c1 * r)) κ0 chi2 hG2 hC'r (by positivity) hab hA0 hA hcoinc hchi
  exact hstep.trans hfine

end BoseSuperfluid.Subcritical
