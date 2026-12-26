# Dilute Three-Dimensional Bose Gases Become Superfluid at the Ideal-Gas Condensation Temperature, to Leading Order

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/QCMUF.CGKEG  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25643796  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25365812  
**Hexagon Math:** https://hexagonmath.org/2612.04103

## Abstract

We determine, to leading order in the dilute limit, the superfluid transition temperature of the three-dimensional Bose gas on periodic tori in the canonical ensemble, both for hard spheres and for bounded measurable nonnegative radial finite-range pair potentials with positive scattering length. Let T_id(ρ) = 4π(ρ/ζ(3/2))^{2/3} be the ideal-gas Bose–Einstein condensation temperature at density ρ (in units ℏ = 2m = k_B = 1), and let f_s(N, L, T) be the finite-volume superfluid fraction, defined by the free-energy curvature under a boundary phase twist (equivalently, by the Pollock–Ceperley winding-number variance). We prove that for every fixed ε ∈ (0, 1) and all sufficiently small fixed densities ρ > 0: (a) at every fixed 0 < T ≤ (1 − ε)T_id(ρ), liminf f_s(N, L, T) > 0 as L → ∞ with N/L³ → ρ; and (b) at every fixed T ≥ (1 + ε)T_id(ρ), f_s(N, L, T) decays exponentially in L, so its thermodynamic limit is zero. Hence the lower and upper superfluid transition temperatures T_s^±(ρ), defined through the liminf and limsup of f_s, satisfy T_s^±(ρ)/T_id(ρ) → 1 as ρ ↓ 0, with no assumption of monotonicity in T or uniqueness of a critical temperature at fixed density. Combined with Price's theorem that the interacting gas condenses at every fixed T ≤ (1 − ε)T_id(ρ) and at no fixed T ≥ (1 + ε)T_id(ρ), this shows that superfluidity and Bose–Einstein condensation set in at the same temperature to leading order. Previously, Aronow and Lopatto proved, for hard spheres, a positive superfluid fraction (with the explicit lower bound c(ρa³)^{3/8}) below a temperature T_* with T_*/T_id(ρ) → 0 as ρ ↓ 0, and exponential vanishing for T ≥ (1 + ε)ζ(3/2)^{2/3} T_id(ρ) ≈ 1.897(1 + ε)T_id(ρ). Part (b) follows from Price's canonical cycle estimate above T_id, made uniform in temperature, combined with the free winding weight of cycles. For part (a), building on Price's positive arm-interaction expansion and multiscale portal hierarchy, the folded random skeleton of OpenAI, and its translated closed-route version by Aronow and Lopatto, our key new ingredient is a conditional winding-variance coupling taken before the pairing of incoming and outgoing arms is exposed; it leaves Price's environment conditioning intact and so sidesteps the apparent circularity that Aronow and Lopatto resolve by a route-stability argument.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/main/lean (2 unconditional core statements checked with lake comparator and nanoda 0.4.32). Lemma 2.1 (i)–(iii) (BoseSuperfluid.lemma_2_1_concrete, on the concrete 3D periodized Dyson-kernel winding sum with Re Z(0) > 0, without stating that W is integer-valued or Brownian-path winding) and Proposition 3.1 (BoseSuperfluid.prop_3_1_closed_routes, on (Z/nZ)^3) are proved unconditionally with zero external hypotheses, zero own steps assumed, and no custom axioms, and are compared in RegistryChallenge.lean and comparator.json. Across the 28 mapped declarations in CLAIM_MAP.tsv (no custom axioms, no native_decide): 24 declarations do not use the three Price hypotheses—the 2 compared statements, 18 discrete/algebraic/combinatorial cores of Section 4 (several of which are implications taking steps of Section 4 as hypotheses, such as (4.7), equal F-marginals, and the chi-square bounds), and 4 Section 5 concrete 3D cycle-expansion and winding-moment theorems (two of which assume Re Z(0) > 0)—and 4 conditional declarations (Theorem 1.1(a), Theorem 1.1(b) for rho < rho_0(epsilon) and all sufficiently large L along N/L^3 -> rho, Theorem 1.1, and Corollary 1.2, for hard spheres of diameter a > 0 or bounded measurable nonnegative radial finite-range pair potentials with scattering length a > 0, omitted from RegistryChallenge.lean) are proved from published theorems of Price [Pri26] (Proposition 3, Lemma 10, Eq. (75) coarse bad-set bound, Sections 8.2, 9.1–9.3, 10, 11.2–11.3, and Corollary 2) together with path-space coupling steps of this paper's Section 4 proof including transfer of the Proposition 3.1 excess bound to the coarse count I_J (PriceSubcriticalInputs), Section 5 beta-uniformity and partition-function positivity (PriceSupercriticalRatio), and an abstract predicate HasBEC (PriceBEC), passed as theorem inputs (not formalized in Lean, and not custom axioms). Not formalized: the Hamiltonian operator H_{N,L}(theta) and its Hilbert-space trace, Feynman–Kac Brownian-bridge path measures, the canonical one-body reduced density matrix for Bose–Einstein condensation, and the unformalized cited and Section 4/5 inputs listed above.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_bose-gas-superfluid-transition-temperature/

## Contents

- `paper/bose_gas_superfluid_transition_temperature_v4.pdf`: the paper (v4, 19 pages).
- `paper/bose_gas_superfluid_transition_temperature_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:11:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:25:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
