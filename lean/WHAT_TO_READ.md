# What to Read — Guide to the Lean 4 Formalization

This guide explains the module layout, proof architecture, explicit external hypotheses, and machine checks for the Lean 4 formalization of version 1 of *Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor*.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## 1. Entry Points

- **`PolyGowersPET/Paper/Statements.lean`:** One Lean declaration per numbered theorem, corollary, proposition, lemma, and remark part of version 1 of the paper (38 declarations total).
- **`PrintAxioms.lean`:** Prints `#print axioms` for all 38 declarations in `PolyGowersPET/Paper/Statements.lean`, verifying that every declaration uses only Lean's standard axioms with zero custom axioms.
- **`CLAIM_MAP.tsv` and `AUDIT.md`:** Machine-readable and human-readable mappings from every numbered paper claim to its Lean declaration, source module, and exact external hypotheses.

## 2. Module Map

| Module | Contents | Paper Results |
| --- | --- | --- |
| `PolyGowersPET/Defs.lean` | Core definitions (`MPAction`, `ZrAction`, `PolyVec`, `gowersNorm`, `weightedAvg`, `CovariantFiltration`, `MeasPartition`, `pinskerG`, `StationaryGaussianAction`, `HostKraCriterionInput`, `LeibmanPolyInput`, `MSTMaximalInput`) and non-vacuity sanity checks. | Foundations |
| `PolyGowersPET/PolyCount.lean` | Finite-scale van der Corput inequality ($H=N$), linear finite-scale box-seminorm bound ($B_L = 2^{2^L - L - 1}$), and polynomial zero and small-value counts. | Lemma 8(a)–(c) |
| `PolyGowersPET/GowersTools.lean` | Finite-interval Gowers seminorms (nonnegativity, Gowers–Cauchy–Schwarz, triangle inequality, monotonicity), asymmetric single-slot $L^1$-stability, Host–Kra criterion, polynomial $L^2$ maximal transfer, and lacunary-to-full-sequence reduction. | Lemma 7(a)–(d), Remark 10 |
| `PolyGowersPET/SymbolicPET.lean` | Symbolic finite-scale PET peeling with explicit degree-preservation invariants (P1)–(P3) and nonconstancy of all distinct pairwise differences. | Proposition 9 |
| `PolyGowersPET/PETTheorem.lean` | Universal interval PET-box bound, finite-interval Gowers $U^{s+1}$ moment bound, degree-preserving PET invariance, and free $\mathbb{Z}^r$-Haar unitary cocycle lift on $X \times U(d_0)^{\mathbb{Z}^r}$. | Theorem 1(a)–(d) |
| `PolyGowersPET/HalfSpace.lean` | Quantitative $O(N^{-\gamma})$ and $O(N^{-\gamma_s})$ decay for $\varphi$-martingale differences, pointwise Gowers $U^q$ and simultaneous-nilsequence reduction to $\mathcal{F}_{-\infty}$, and the joint polynomial half-space tail factor $\Pi_{\mathrm{half},\ell,P}(X)$. | Theorem 2(a)–(c) |
| `PolyGowersPET/EntropyPinsker.lean` | Self-contained non-ergodic half-space tail containment $T_\varphi(\mathcal{Q}) \le \Pi_{\mathbb{Z}^r}(X)$, unconditional $G$-Pinsker reduction for infinite-order leading shifts, and simultaneous-nilsequence convergence for completely positive $G$-entropy (K-systems). | Lemma 11, Corollary 3 |
| `PolyGowersPET/ZeroEntropy4a.lean` | Natural extensions of exact endomorphisms, degree-dominant polynomial reduction, and concrete order-5 non-associative loop bipermutive cellular automaton non-isotopic to $\mathbb{Z}/5\mathbb{Z}$. | Theorem 4(a) |
| `PolyGowersPET/ZeroEntropy4b.lean` | Self-contained Krull intersection identity in a Noetherian domain, principal algebraic $\mathbb{Z}^d$-actions $X_f$ with exposed unit vertex and nonzero non-unit face, and polynomial Ledrappier squares and mixed triples. | Theorem 4(b) |
| `PolyGowersPET/ZeroEntropy.lean` | Re-export module for `ZeroEntropy4a` and `ZeroEntropy4b`. | Theorem 4(a)–(b) |
| `PolyGowersPET/EdgeCover.lean` | Exact Gaussian edge-cover identity, $\delta^{|V|/2}$ upper bound, and quantitative multiple-mixing pointwise vanishing criteria (unweighted and Gowers/polynomial phases). | Lemma 12, Theorem 5(a) |
| `PolyGowersPET/GaussianActions5b.lean` | Stationary Gaussian $\mathbb{Z}^r$-actions with logarithmic spectral decay ($\alpha > 2^M/|S^*|$) and arbitrary polynomial spectral decay ($\delta > 0$). | Theorem 5(b)(i)–(ii) |
| `PolyGowersPET/GaussianActions.lean` | Wiener's lemma, first-chaos real/complex isometry, orthogonal product splitting $X_\sigma \to X_{\sigma_{\mathrm{at}}} \times X_{\sigma_{\mathrm{dec}}}$, product Lie nilmanifold polynomial phase lemma, pure-atomic eigenfunction span density, and mixed atomic-plus-decaying Gaussian $\mathbb{Z}^r$-action reduction. | Theorem 5(c) (mixed) |
| `PolyGowersPET/SalemCantor.lean` | Randomized Salem–Cantor singular symmetric measure ($|\widehat{\nu}(n)| \le C(1+|n|)^{-1/9}$), Kolmogorov projective-limit existence of $X_{\nu^{\otimes r}}$, product singularity, zero $\mathbb{Z}^r$-entropy, full $r=1$ half-space tails, and simultaneous-nilsequence convergence. | Theorem 5(c) (Salem–Cantor) |
| `PolyGowersPET/Sharpness.lean` | Bernoulli counterexamples establishing sharpness of polynomial $\ell$-transversality and of PET degree-preservation. | Theorem 6(a)–(b) |

## 3. External Published Results (Typed Hypotheses)

Three published background theorems from the literature are stated as explicit typed `Prop` hypotheses in `PolyGowersPET/Defs.lean` and are not proved in this repository (none is declared as a Lean `axiom`):

- **`HostKraCriterionInput` (`PolyGowersPET/Defs.lean`):** Host–Kra (2005) / Bergelson–Host–Kra (2005) nilsequence orthogonality criterion for finite-interval Gowers seminorms.
- **`LeibmanPolyInput` (`PolyGowersPET/Defs.lean`):** Leibman (2005) pointwise convergence of polynomial orbits on compact nilmanifolds $N/\Gamma$ of nilpotent Lie groups.
- **`MSTMaximalInput` (`PolyGowersPET/Defs.lean`):** Mirek–Stein–Trojan (2019) strong $L^2$ maximal ergodic inequality for polynomial averages along commuting $\mathbb{Z}^r$-actions, used via Calderón transference.

## 4. Machine Checks Performed

Every file in `PolyGowersPET/` uses Lean 4's `module` system (`public import`, `@[expose] public section`), `autoImplicit = false`, and `relaxedAutoImplicit = false`, with targeted `Mathlib.*` imports (no bare `import Mathlib`). Verification checks:

1. **Lean 4 compiler (`lake build`):** Compiles all Lean modules cleanly with zero `sorry` and zero errors.
2. **Axiom audit (`lake env lean PrintAxioms.lean`):** Confirms all 38 declarations use only Lean's standard axioms with zero custom axioms.
3. **Independent external kernel replay (`nanoda 0.4.32` and `lake comparator`):** `lake comparator` checks the 19 `PolyGowersPET.Defs`-only declarations in `PolyGowersPETChallenge.lean` (including Corollary 3, Theorem 2(b)–(c), Theorem 4(b) Krull, Lemmas 7–8, Remark 10, Lemma 11, and Lemma 12 bound) against `PolyGowersPET/Paper/Statements.lean`; standalone `nanoda 0.4.32` (an independent Rust type-checker for Lean 4) also replays the full exported dependency cone of all 38 declarations in `PolyGowersPET/Paper/Statements.lean` with zero custom axioms permitted.

## 5. Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
