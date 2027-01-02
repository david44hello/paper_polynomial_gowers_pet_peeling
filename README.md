# Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/WZQGH.RRLLH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25852630  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25852629

## Abstract

We prove pointwise almost everywhere reduction to the full-group Pinsker factor Π_G(X)—together with finite-interval Gowers uniformity and simultaneous convergence for all finite-step nilsequences—for polynomial multiple ergodic averages (1/N) ∑_(n=1..N) w_n ∏_(m=1..k) f_m(T^(P_m(n)) x) of commuting invertible probability-preserving transformations T_1, …, T_r in a finitely generated abelian group G along integer-coefficient polynomials P_1, …, P_k ∈ ℤ^r[n] whose nonconstant leading shifts T^(lead(P_l)) and T^(lead(P_l − P_m)) (m ≠ l) have infinite order in G, without assuming distinct polynomial degrees, ergodicity, base convergence, or positive entropy (settling arbitrary equal-degree progressions T^(a_1 p(n)), …, T^(a_k p(n)) with pairwise distinct nonzero integers a_m and nonconstant p ∈ ℤ[n] on every K-system). The core engine is degree-preserving PET peeling, a symbolic finite-scale quantitative PET-induction inequality bounding both L²-norms of interval averages and the 2^(s+1)-th moments of the truncated Gowers norms ‖g̃_x‖_(U^(s+1)([1,N])) by polynomial-shift box integrals of a single slot f_l while preserving all target degrees under any polynomially l-transverse homomorphism φ : ℤ^r → ℤ, extending via a free Haar lift to admissible unitary cocycle twists (k ≥ 3, i, j ≠ l, deg(P_l − P_i) ≥ deg(q)). For any covariant φ-filtration (ℱ_m), bounded φ-martingale differences decay as O(N^(−γ)) in L² and O(N^(−γ_s)) in U^(s+1)-moments; transferring via the Mirek–Stein–Trojan ℓ²(ℤ^r) polynomial maximal inequality and asymmetric Gowers stability reduces f_l ∈ L^∞(ℱ_∞) to 𝔼[f_l | ℱ_(−∞)] simultaneously for all nilsequences. Inside zero G-entropy, this yields simultaneous-nilsequence convergence for degree-dominant polynomial averages on natural extensions of exact endomorphisms (illustrated by a zero-ℤ²-entropy order-5 non-associative loop cellular automaton) and single-slot reduction on irreducible principal algebraic ℤ^d-actions with an exposed unit vertex and nonzero non-unit opposite face, settling polynomial squares (T_1^(p(n)), T_2^(p(n)), (T_1 T_2)^(p(n))) on Ledrappier's three-dot system. Finally, combining quantitative PET with an exact Gaussian edge-cover identity gives simultaneous-nilsequence reduction to the atomic factor X_(σ_at) for stationary real Gaussian ℤ^r-actions with polynomial spectral decay |σ̂_dec(w)| = O((1 + ‖w‖_∞)^(−δ)) (δ > 0) whenever P_m and P_m − P_(m') are nonconstant, including a self-contained zero-ℤ^r-entropy purely singular Salem–Cantor Gaussian action with spectral measure ν^(⊗r) ⊥ m_(𝕋^r) and |ν̂(n)| = O((1 + |n|)^(−1/9)) whose r = 1 half-space tails are full, and we prove sharpness of both polynomial l-transversality and degree-preservation. The general unrestricted pointwise convergence problem for commuting or equal-degree polynomial multiple ergodic averages remains open.

## Contents

- `paper/polynomial_gowers_pet_peeling_v1.pdf`: the paper (v1, 29 pages).
- `paper/polynomial_gowers_pet_peeling_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 23:35:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982534** (`2026-12-31 23:44:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
