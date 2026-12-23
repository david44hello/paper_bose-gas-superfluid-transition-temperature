# Dilute Three-Dimensional Bose Gases Become Superfluid at the Ideal-Gas Condensation Temperature, to Leading Order

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/QCMUF.CGKEG  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25453248  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25365812  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04103

[Read the paper](paper/bose_gas_superfluid_transition_temperature_v3.pdf) · [LaTeX source](paper/bose_gas_superfluid_transition_temperature_v3.tex)

## Abstract

We determine, to leading order in the dilute limit, the superfluid transition temperature of the three-dimensional Bose gas on periodic tori in the canonical ensemble, both for hard spheres and for bounded measurable nonnegative radial finite-range pair potentials with positive scattering length. Let T_id(ρ) = 4π(ρ/ζ(3/2))^{2/3} be the ideal-gas Bose–Einstein condensation temperature at density ρ (in units ℏ = 2m = k_B = 1), and let f_s(N, L, T) be the finite-volume superfluid fraction, defined by the free-energy curvature under a boundary phase twist (equivalently, by the Pollock–Ceperley winding-number variance). We prove that for every fixed ε ∈ (0, 1) and all sufficiently small fixed densities ρ > 0: (a) at every fixed 0 < T ≤ (1 − ε)T_id(ρ), liminf f_s(N, L, T) > 0 as L → ∞ with N/L³ → ρ; and (b) at every fixed T ≥ (1 + ε)T_id(ρ), f_s(N, L, T) decays exponentially in L, so its thermodynamic limit is zero. Hence the lower and upper superfluid transition temperatures T_s^±(ρ), defined through the liminf and limsup of f_s, satisfy T_s^±(ρ)/T_id(ρ) → 1 as ρ ↓ 0, with no assumption of monotonicity in T or uniqueness of a critical temperature at fixed density. Combined with Price's theorem that the interacting gas condenses at every fixed T ≤ (1 − ε)T_id(ρ) and at no fixed T ≥ (1 + ε)T_id(ρ), this shows that superfluidity and Bose–Einstein condensation set in at the same temperature to leading order. Previously, Aronow and Lopatto proved, for hard spheres, a positive superfluid fraction (with the explicit lower bound c(ρa³)^{3/8}) below a temperature T_* with T_*/T_id(ρ) → 0 as ρ ↓ 0, and exponential vanishing for T ≥ (1 + ε)ζ(3/2)^{2/3} T_id(ρ) ≈ 1.897(1 + ε)T_id(ρ). Part (b) follows from Price's canonical cycle estimate above T_id, made uniform in temperature, combined with the free winding weight of cycles. For part (a), building on Price's positive arm-interaction expansion and multiscale portal hierarchy, the folded random skeleton of OpenAI, and its translated closed-route version by Aronow and Lopatto, our key new ingredient is a conditional winding-variance coupling taken before the pairing of incoming and outgoing arms is exposed; it leaves Price's environment conditioning intact and so sidesteps the apparent circularity that Aronow and Lopatto resolve by a route-stability argument.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 3 of 19 checked statements are proved unconditionally (elementary bounds for Proposition 4.3 and Section 5), and 16 (Theorem 1.1, the two limits in Corollary 1.2, Lemma 2.1, and steps of Lemmas 4.1 and 4.2 and Propositions 3.1 and 4.3) are proved from facts on the many-body model, taken from Price or proved by hand in this paper: the winding identity, spectral form, and winding bounds in Lemma 2.1, the decomposition and conditional independence in Lemma 4.1, the refinement in Lemma 4.2, the grid bound (4.4), the conclusions of Propositions 3.1 and 4.3 and the bounds behind them, the ratio bound in Equation 5.1, and the cycle expansion in Section 5, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The construction of the many-body model, Theorem 1.1, Corollary 1.2, Lemmas 2.1, 4.1, and 4.2, and Propositions 3.1 and 4.3 are not formalized as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:11:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
