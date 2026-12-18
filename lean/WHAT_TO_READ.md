# What to read

This folder proves in Lean 4 the deductions by which the paper obtains Theorem 1.1 and Corollary 1.2 from finite-volume facts about the dilute Bose gas, and the analytic and probabilistic steps that the paper proves along the way. The many-body model itself (the twisted Hamiltonian on the torus, the trace of its heat semigroup, and the Feynman–Kac path measure of Brownian bridges) is not built in Lean: Lean's library has no unbounded Schrödinger operators with trace-class heat semigroups and no Feynman–Kac path measures. The results are therefore stated for an arbitrary twisted partition function `Z(θ)`, and the finite-volume facts that rest on the model enter as explicit, named hypotheses. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## The definitions

`BoseSuperfluid/Defs/Basic.lean`:

- `zeta32` is `ζ(3/2) = Σ_{k≥1} k^{-3/2}` and `Tid ρ` is `T_id(ρ) = 4π (ρ/ζ(3/2))^{2/3}` (equation (1.3)), in units `ħ = 2m = k_B = 1`.
- `freeEnergy Z T θ` is `F(θ) = -T log Z(θ)`, and `superfluidFraction Z N L T` is `f_s(N, L, T) = (L²/(2N)) ∂²F/∂θ²` at `θ = 0` (equation (1.2)), for a twisted partition function `Z : ℝ → ℝ`.
- `thermoLimit ρ` is the thermodynamic limit `L → ∞`, `N/L³ → ρ`, as a filter on pairs `(N, L)`. A `liminf`, a `limsup` or an "eventually" along it is the paper's limit along all such sequences.
- `boxS ρ L = L ρ^{1/3}`, `cConst = 1/(4π)` and `betaR ρ T = 4π ρ^{2/3}/T` are the rescaled `S`, `c` and `β` of equation (2.1).
- `TsMinus fs ρ` and `TsPlus fs ρ` are `T_s^-(ρ)` and `T_s^+(ρ)` of Corollary 1.2. Lean's `sSup` of the empty set is 0, as in the paper. Lean's `sSup` of an unbounded set is also 0; for small densities the two sets are nonempty and bounded, which is all the corollary uses.
- `wnorm w` is the Euclidean length of a winding vector `w ∈ ℤ³`, `gamma0 β z = (1/2) √(2π |log z|/β)` is the rate `γ₀` of Section 5, and `cycleSeries` is the right side of the cycle-expansion bound for `E[W²]` in Section 5.

The finite-volume facts that rest on the model, for one system `(N, L, T)`:

- `WindingInputs`: Lemma 2.1 (i)–(ii). A probability space carries a random variable `W` with `Z(θ) = Z(0) E[e^{iθW}]` for real `θ`, `Z(0) > 0`, every `E[e^{tW}]` finite, and `E[e^{tW}] ≤ exp(c β N t²/S²)`.
- `SubcriticalInputs`: Lemma 2.1 (i)–(ii) for `W`; the decomposition `W = w₀ + X + Y` of Lemma 4.1 with `w₀` measurable for the conditioning σ-algebra `𝓕` and `X`, `Y` conditionally uncorrelated given `𝓕` (the paper's conditional independence implies this); and the two densities `L₀`, `L₁` of Proposition 4.3 with `E[(L_i - 1)²] ≤ C₀/n`, `E[(L₁ - L₀) E[X | 𝓕]] = 0` and `E[(L₁ - L₀) X] ≥ 1/2`.
- `SupercriticalInputs`: Lemma 2.1 (i)–(ii) for `W` and the cycle-expansion bound `E[W²] ≤ cycleSeries` of Section 5.
- The ratio bound (5.1), `Z_{N-k}/Z_N ≤ C₁ z^k` for `1 ≤ k ≤ N` with `z ∈ (0, 1)`, enters as a hypothesis of the theorems that use it. The paper reads it from the proof of [Pri26, Proposition 3, Steps 2–6].

## Proved

Each item names the theorem, what it assumes beyond its own variables, and what it proves. "Model input" marks a hypothesis that rests on the many-body model and is not formalized.

Deductions of the main results:

- **Theorem 1.1** (`thm_1_1`). Model inputs, for all large systems in the two temperature regimes at sufficiently small density: `SubcriticalInputs` with `n ≥ κ S` (equation (4.4)) for `0 < T ≤ (1 - ε) T_id(ρ)`; the ratio bound (5.1) and `SupercriticalInputs` for `T ≥ (1 + ε) T_id(ρ)`. Proves: for each `ε ∈ (0, 1)` one `ρ₀ > 0` such that for `0 < ρ < ρ₀`, `liminf f_s > 0` in the first regime, and `0 ≤ f_s ≤ C L⁵ e^{-γL}` for large systems with `f_s → 0` in the second.
- **Theorem 1.1(a)** (`thm_1_1_a`) and **Theorem 1.1(b)** (`thm_1_1_b`): the same at one density and one temperature, with the same model inputs.
- **Corollary 1.2, the two transition-temperature limits** (`cor_1_2`). Assumes: `0 ≤ f_s ≤ 1` for large systems at every density below some `ρ_max > 0`, and the conclusions of Theorem 1.1 (a) and (b) for every `ε`. Proves: `T_s^±(ρ)/T_id(ρ) → 1` as `ρ ↓ 0`. No model input.
- **Corollary 1.2 for the superfluid fraction** (`cor_1_2_model`). Model inputs: those of Theorem 1.1 for every `ε`, and `WindingInputs` at every temperature for all large systems below some density. Proves: the same limits for `f_s` defined from `Z`.

Steps of the proofs:

- **Lemma 2.1(i)** (`lemma_2_1_i`). Assumes: `E[e^{tW}] < ∞` for all real `t`, and an entire `Φ` with `Φ(-it) = Z_N E[e^{tW}]`. Proves: `Φ(θ) = Z_N E[e^{iθW}]` for every complex `θ`. The existence of such a `Φ` is the spectral form (2.8), a model input.
- **Lemma 2.1(ii)** (`lemma_2_1_ii`). Assumes: the spectral form (2.8), `Z_N E[e^{tW}] = e^{κt²} Σ_α w_α e^{itφ_α}` with `w_α ≥ 0` summing to `Z_N` (a model input). Proves: `E[e^{tW}] ≤ e^{κt²}`.
- **Lemma 2.1(iii)** (`lemma_2_1_iii`). Assumes: (2.5) and (2.6) for `W`, and `T L² = S²/(cβ)`. Proves: `f_s = L² Var(W)/(2 β_ph N) = S² Var(W)/(2cβN)` and `0 ≤ f_s ≤ 1`.
- **Lemma 4.1** (`lemma_4_1_condIndep`, `lemma_4_1`). Assumes: `X`, `Y` square-integrable and conditionally independent given `𝓕` on a standard Borel space; `W = w₀ + X + Y` with `w₀` square-integrable and measurable for `𝓕`. Proves: `E[XY | 𝓕] = E[X | 𝓕] E[Y | 𝓕]` almost surely, and the variance inequality (4.3), `Var(W) ≥ E[Var(W | 𝓕)] = E[Var(X | 𝓕)] + E[Var(Y | 𝓕)] ≥ E[Var(X | 𝓕)]`. The augmented law, the decomposition and the conditional independence themselves are model inputs.
- **Lemma 4.2, the per-level bound for one law** (`lemma_4_2_step`). Assumes: `M > 0`, `b₀ > 0`, `z ≥ 0`; the child-level encounters split into `M` color classes of `n` terms, independent within a class, each in `[0, B b₀]` with mean at most `A/b₀`; and `M z B b₀ ≤ 1`. Proves: `E[e^{z I}] ≤ exp((e M A/b₀) z n)`, with no additive (terminal) term; this is (4.7) with `n = I_j`, `C₁ = e M A` and, for `B > 0`, `c' = 1/(M B)`. The coloring and its independence for the conditional laws of the refinement are model inputs.
- **Lemma 4.2** (`lemma_4_2`). Model inputs: the coarse bound (4.6) (the output of Proposition 3.1) and the per-level bound (4.7), over a decreasing chain of σ-algebras. Also assumes: bounded nonnegative counts `I_j`, the acceptance event `E₂` measurable for `𝒢_J`, the fine-count comparison `0 ≤ I ≤ C₃ b₀ I_1`, `0 ≤ C₁ ≤ b₀`, and the small parameter `κ₀ C₃ b₀ ≤ min(c'/b₀, κ)`. Proves: (4.5), by iterating (4.7) from level 2 to level `J` (no iteration when `J = 1`).
- **Proposition 4.3(i)** (`prop_4_3_i`). Assumes: `X`, `L₀`, `L₁` square-integrable, and identical `𝓕`-marginals of the two copies, `E[L₁ 1_s] = E[L₀ 1_s]` for every `s ∈ 𝓕`. Proves: `E[(L₁ - L₀) E[X | 𝓕]] = 0`.
- **Proposition 4.3(ii)** (`prop_4_3_ii`, `prop_4_3_ii_bounds`). Model inputs: the double-draw identity `E[(L - 1)²] = E[1_{E₂}(A - 1)]` for the overlap integral `A`, the overlap bound `0 ≤ A ≤ e^{aI} G^q` on `E₂` with `G ≥ 1`, and the coincidence bound `E[G^q | 𝓗] ≤ e^{bI}`, with `a, b ≥ 0`, `a + b ≤ κ₀`, `0 ≤ q ≤ I ≤ M`, and `I` and `E₂` measurable for `𝓗`. Proves: `E[(L - 1)²] ≤ E[1_{E₂}(e^{κ₀ I} - 1)]`; with `lemma_4_2` this is (4.9). The two scalar bounds of the last step are `prop_4_3_ii_bounds`.
- **The Cauchy–Schwarz step in the proof of Theorem 1.1(a)** (`thm_1_1_a_step`). Assumes: `X`, `L₀`, `L₁` square-integrable and the conclusions of Proposition 4.3. Proves: `E[Var(X | 𝓕)] ≥ n/(16 C₀)`.
- **Proposition 3.1, the exponential expansion in Step 1** (`prop_3_1_step1`). Assumes: `0 ≤ X_t ≤ 1`, the ordered-moment bound and `(e^θ - 1) B ≤ 1/2`. Proves: equation (3.7).
- **Section 5** (`sec5_winding_sq`, `sec5_series_bound`). Proves: `W² ≤ N Σ_j |w(C_j)|²`, and the series bound `C e^{-γ₀ S}` for `S ≥ 1`. No model input.

## Not formalized

The many-body model and every fact that rests on it: the spectral form (2.8) and the twisted trace of Lemma 2.1; the augmented law, decomposition and conditional independence of Lemma 4.1; the multiscale refinement of Lemma 4.2, with the coloring of the encounters and its conditional independence; the coupled copies of Proposition 4.3, the shift `E[(L₁ - L₀) X] ≥ 1/2`, the double-draw identity and the overlap and coincidence bounds (the paper's closed-cycle and unpinned adaptations of [Pri26, Equations (76) and (80)]); the cycle-expansion bound of Section 5. Proposition 3.1 is not formalized: the discrete routing construction on `(ℤ/nℤ)³` uses [OAI26, Lemmas 8.3–8.4] and [Tim13, Theorem 4]. The coexistence of superfluidity with Bose–Einstein condensation in Corollary 1.2 rests on [Pri26, Corollary 2] and is not formalized here.

## Where a Lean proof takes another route

- **Lemma 2.1(iii).** The paper obtains `E[W] = 0` from the reflection symmetry `W ≐ -W`. Lean obtains `E[W] = 0` and `Var(W) ≤ 2cβN/S²` from the sub-Gaussian bound (2.6) alone: the moment generating function is at most `e^{κt²}` and equals 1 at `t = 0`, so its derivative at 0 vanishes and its second derivative at 0 is at most `2κ`.
- **The Cauchy–Schwarz step of Theorem 1.1(a).** Lean integrates the pointwise inequality `(a - b)g ≤ t((a - 1)² + (b - 1)²) + g²/(2t)` with `t = n/(8C₀)`; the constant `n/(16C₀)` is the same.
- **Lemma 4.2, the per-level bound.** The paper applies Hölder's inequality across the color classes; Lean uses Jensen's inequality for the average of the class exponentials, which allows any dependence between classes.
- **Corollary 1.2.** Lean does not use `T_s^- ≤ T_s^+`. Both temperatures are bounded above by `(1 + ε) T_id(ρ)` directly from Theorem 1.1(b), since `f_s → 0` there; `(1 - ε) T_id(ρ)` lies in both defining sets, by Theorem 1.1(a) and `liminf ≤ limsup`.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the project from a clean checkout with Lean 4.35.0 and the pinned Mathlib release. For all 19 theorems, `#print axioms` reported only `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the compiled library. All seven checker runs on the full declaration export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32.

`lake comparator` accepted all 19 statements in standard and `--paranoid` modes, with NanoDa 0.4.32. Comparator checks the proofs against the Lean statements. We checked the statements and definitions separately against the paper.
