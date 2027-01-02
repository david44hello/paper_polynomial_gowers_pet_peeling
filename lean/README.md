<!-- LIVE-LINKS-START -->
**Verified in Lean 4, checked with `lake comparator` using `nanoda 0.4.32`.**
38 numbered declarations proved (20 unconditional, 18 given three published external results stated as explicit typed hypotheses and not proved in this repository); zero custom Lean axioms, zero `sorry` in the proof library.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 (`v4.37.1`) | Compiles every proof with no `sorry` and zero custom Lean axioms | Passed |
| Comparator | Confirms the 19 `PolyGowersPET.Defs`-only theorems match `PolyGowersPETChallenge.lean` | Passed |
| nanoda 0.4.32 | Independent Rust kernel type-checks all 38 exported declarations with zero custom axioms | Passed |

Lean 4 source: https://github.com/david44hello/paper_polynomial_gowers_pet_peeling/tree/main/lean (checked with lake comparator using nanoda 0.4.32). Proves 38 numbered statements (20 unconditional and 18 given three published external results, stated as explicit typed hypotheses and not proved in this repository): the Host–Kra (2005) / Bergelson–Host–Kra (2005) nilsequence orthogonality criterion, Leibman's (2005) polynomial orbit convergence on compact nilmanifolds, and the Mirek–Stein–Trojan (2019) multidimensional polynomial L² maximal ergodic inequality. Zero custom Lean axioms and no `sorry` in the proof library.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polynomial_gowers_pet_peeling/
<!-- LIVE-LINKS-END -->

# Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor (Lean 4 Formalization)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_polynomial_gowers_pet_peeling).

Theorem numbers as in version 1 of the paper.

## Results

The 38 numbered declarations in `PolyGowersPET/Paper/Statements.lean` cover Theorems 1–6, Corollary 3, Lemmas 7–8, Proposition 9, Remark 10, and Lemmas 11–12 (see [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the full map):

- **Theorem 1 (`theorem_1_a_and_c`, `theorem_1_b_and_c`, `theorem_1_d`):** Universal interval PET-box bound, finite-interval Gowers $U^{s+1}$ moment bound, degree-preserving PET invariance, and free $\mathbb{Z}^r$-Haar lift on $X \times U(d_0)^{\mathbb{Z}^r}$ for admissible unitary cocycles. (*Unconditional.*)
- **Theorem 2 (`theorem_2_a`, `theorem_2_b`, `theorem_2_c`):** Quantitative $O(N^{-\gamma})$ and $O(N^{-\gamma_s})$ decay for $\varphi$-martingale differences (*unconditional*); pointwise Gowers $U^q$ and simultaneous-nilsequence reduction to $\mathcal{F}_{-\infty}$ (*given Host–Kra, Mirek–Stein–Trojan*); joint polynomial half-space tail factor $\Pi_{\mathrm{half},\ell,P}(X)$ for separable $L^2$ (*given Host–Kra, Mirek–Stein–Trojan*).
- **Corollary 3 (`corollary_3_pinsker`, `corollary_3_cpe`):** Unconditional $G$-Pinsker reduction for infinite-order leading shifts (*given Host–Kra, Mirek–Stein–Trojan*); simultaneous-nilsequence convergence for completely positive $G$-entropy / K-systems (*given Host–Kra, Leibman, Mirek–Stein–Trojan*).
- **Theorem 4 (`theorem_4_a_ext`, `theorem_4_a_loop5`, `theorem_4_b_krull`, `theorem_4_b_alg`, `theorem_4_b_ledrappier`):** Degree-dominant polynomial reduction on natural extensions of exact endomorphisms (*given Host–Kra, Leibman, Mirek–Stein–Trojan*); exact bipermutive cellular automaton on an order-5 non-associative loop non-isotopic to $\mathbb{Z}/5\mathbb{Z}$ (*unconditional*); Krull intersection identity in a Noetherian domain (*unconditional*); principal algebraic $\mathbb{Z}^d$-actions $X_f$ (*given Host–Kra, Mirek–Stein–Trojan*); polynomial Ledrappier squares and mixed triples (*given Host–Kra, Leibman, Mirek–Stein–Trojan*).
- **Theorem 5 (`theorem_5_a_unweighted`, `theorem_5_a_gowers`, `theorem_5_b_i`, `theorem_5_b_ii`, `theorem_5_c_mixed`, `theorem_5_c_salem_measure`, `theorem_5_c_salem_entropy`):** Quantitative multiple-mixing criterion (*given Mirek–Stein–Trojan*); Gaussian $\mathbb{Z}^r$-actions with logarithmic spectral decay (*given Mirek–Stein–Trojan*) and arbitrary polynomial spectral decay $\delta > 0$ (*given Host–Kra, Mirek–Stein–Trojan*); mixed atomic-plus-decaying Gaussian $\mathbb{Z}^r$-action orthogonal product splitting and reduction to $X_{\sigma_{\mathrm{at}}}$ (*given Host–Kra, Leibman, Mirek–Stein–Trojan*); randomized Salem–Cantor singular symmetric measure with $|\widehat{\nu}(n)| \le C(1+|n|)^{-1/9}$ (*unconditional*); Kolmogorov projective-limit existence, product singularity, zero $\mathbb{Z}^r$-entropy, full $r=1$ half-space tails, and simultaneous-nilsequence convergence on $X_{\nu^{\otimes r}}$ (*given Host–Kra, Leibman, Mirek–Stein–Trojan*).
- **Theorem 6 (`theorem_6_a`, `theorem_6_b`):** Sharpness of polynomial $\ell$-transversality and of PET degree-preservation. (*Unconditional.*)
- **Supporting Results (`lemma_7_a_*`, `lemma_7_b`, `lemma_7_c`, `lemma_7_d`, `remark_10`, `lemma_8_a`, `lemma_8_b`, `lemma_8_c_*`, `proposition_9`, `lemma_11`, `lemma_12_identity`, `lemma_12_bound`):** Finite-interval Gowers seminorms and Gowers–Cauchy–Schwarz, asymmetric single-slot $L^1$-stability, Host–Kra criterion (*given Host–Kra*), multidimensional polynomial $L^2$ maximal transfer (*given Mirek–Stein–Trojan*), lacunary-to-full-sequence reduction, van der Corput and linear box-seminorm bounds, polynomial zero and small-value counts, symbolic finite-scale PET peeling, non-ergodic half-space tail containment in the $\mathbb{Z}^r$-Pinsker factor, and exact Gaussian edge-cover identity and bound.

## Assumptions

Zero custom Lean axioms are declared anywhere in this repository; every step argued in the paper is proved in Lean. Three published background theorems from the literature are stated as explicit typed `Prop` hypotheses in `PolyGowersPET/Defs.lean` and are not proved in this repository:

1. **`HostKraCriterionInput`:** Host–Kra (2005) / Bergelson–Host–Kra (2005) nilsequence orthogonality criterion for finite-interval Gowers seminorms.
2. **`LeibmanPolyInput`:** Leibman (2005) pointwise convergence of polynomial orbits on compact nilmanifolds $N/\Gamma$.
3. **`MSTMaximalInput`:** Mirek–Stein–Trojan (2019) multidimensional polynomial $L^2$ maximal ergodic inequality for commuting $\mathbb{Z}^r$-actions.

Twenty of the 38 declarations are unconditional (using none of the three hypotheses above); the other 18 depend on the explicit subsets listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) and [AUDIT.md](AUDIT.md).

## Guide

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the module map, proof architecture, hypothesis inventory, and verification details.

## How to Verify

Install [elan](https://github.com/leanprover/elan) (which fetches the pinned Lean toolchain `leanprover/lean4:v4.37.1`), then run inside `lean/`:

```bash
lake build && lake env lean PrintAxioms.lean
```

Expected output:

```text
Build completed successfully (8835 jobs).
```

followed by 38 `#print axioms` lines showing only Lean's standard axioms for every declaration in `PolyGowersPET/Paper/Statements.lean`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
