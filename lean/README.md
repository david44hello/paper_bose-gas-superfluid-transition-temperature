# Lean proofs: the superfluid transition temperature of the dilute Bose gas

Lean 4 proves, with Lean's three standard axioms only and no custom axioms:

- **Theorem 1.1** and the two transition-temperature limits of **Corollary 1.2**, from finite-volume facts about the many-body model that enter as explicit hypotheses: Lemma 2.1 (i)–(ii), the decomposition of Lemma 4.1 and the conclusions of Proposition 4.3 for `0 < T ≤ (1 - ε) T_id(ρ)`, and the ratio bound (5.1) and the cycle-expansion bound of Section 5 for `T ≥ (1 + ε) T_id(ρ)`. The superfluid fraction is defined from the twisted partition function exactly as in equation (1.2).
- **Lemma 2.1** (the analytic continuation, the sub-Gaussian bound from the spectral form (2.8), and `0 ≤ f_s = S² Var(W)/(2cβN) ≤ 1`), **Lemma 4.1** (conditional uncorrelatedness from conditional independence, and the variance inequality (4.3)), **Lemma 4.2** (the per-level bound (4.7) for one law from a coloring of the encounters, and (4.5) from (4.6) and (4.7)), **Proposition 4.3** ((i) the marginal identity; (ii) the bound (4.9) from the overlap and coincidence bounds), the exponential expansion in Step 1 of **Proposition 3.1**, the Cauchy–Schwarz step of Theorem 1.1(a), and the **Section 5** estimates.

The many-body model itself (the twisted Hamiltonian, its trace and the Feynman–Kac path measure) is not built in Lean. What is proved, what each result assumes, what is outside the formalization, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 19 distinct declarations across 19 mapped rows (8 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
