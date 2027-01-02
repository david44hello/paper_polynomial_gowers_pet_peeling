# Audit Table — Lean 4 Formalization (Version 1)

All 38 numbered declarations in `PolyGowersPET/Paper/Statements.lean` compile with zero `sorry` and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only).

- **Total numbered declarations:** 38 (`20` unconditional + `18` proved given explicit published external inputs)
- **Own steps assumed:** `0`
- **Custom Lean axioms:** `0`

| Paper Label | Lean Declaration | Module | Status | External Inputs | Axioms |
| --- | --- | --- | --- | --- | --- |
| Theorem 1(a),(c) | `PolyGowersPET.Paper.theorem_1_a_and_c` | `PolyGowersPET/PETTheorem.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 1(b),(c) | `PolyGowersPET.Paper.theorem_1_b_and_c` | `PolyGowersPET/PETTheorem.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 1(d) | `PolyGowersPET.Paper.theorem_1_d` | `PolyGowersPET/PETTheorem.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 2(a) | `PolyGowersPET.Paper.theorem_2_a` | `PolyGowersPET/HalfSpace.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 2(b) | `PolyGowersPET.Paper.theorem_2_b` | `PolyGowersPET/HalfSpace.lean` | PROVED GIVEN `[HK]`, `[MST]` | `HostKraCriterionInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 2(c) | `PolyGowersPET.Paper.theorem_2_c` | `PolyGowersPET/HalfSpace.lean` | PROVED GIVEN `[HK]`, `[MST]` | `HostKraCriterionInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Corollary 3 (Pinsker) | `PolyGowersPET.Paper.corollary_3_pinsker` | `PolyGowersPET/EntropyPinsker.lean` | PROVED GIVEN `[HK]`, `[MST]` | `HostKraCriterionInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Corollary 3 (K-system) | `PolyGowersPET.Paper.corollary_3_cpe` | `PolyGowersPET/EntropyPinsker.lean` | PROVED GIVEN `[HK]`, `[Leibman]`, `[MST]` | `HostKraCriterionInput, LeibmanPolyInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 4(a) (ext) | `PolyGowersPET.Paper.theorem_4_a_ext` | `PolyGowersPET/ZeroEntropy4a.lean` | PROVED GIVEN `[HK]`, `[Leibman]`, `[MST]` | `HostKraCriterionInput, LeibmanPolyInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 4(a) (loop5) | `PolyGowersPET.Paper.theorem_4_a_loop5` | `PolyGowersPET/ZeroEntropy4a.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 4(b) (Krull) | `PolyGowersPET.Paper.theorem_4_b_krull` | `PolyGowersPET/ZeroEntropy4b.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 4(b) (alg) | `PolyGowersPET.Paper.theorem_4_b_alg` | `PolyGowersPET/ZeroEntropy4b.lean` | PROVED GIVEN `[HK]`, `[MST]` | `HostKraCriterionInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 4(b) (Ledrappier) | `PolyGowersPET.Paper.theorem_4_b_ledrappier` | `PolyGowersPET/ZeroEntropy4b.lean` | PROVED GIVEN `[HK]`, `[Leibman]`, `[MST]` | `HostKraCriterionInput, LeibmanPolyInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(a) (unweighted) | `PolyGowersPET.Paper.theorem_5_a_unweighted` | `PolyGowersPET/EdgeCover.lean` | PROVED GIVEN `[MST]` | `MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(a) (Gowers) | `PolyGowersPET.Paper.theorem_5_a_gowers` | `PolyGowersPET/EdgeCover.lean` | PROVED GIVEN `[MST]` | `MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(b)(i) | `PolyGowersPET.Paper.theorem_5_b_i` | `PolyGowersPET/GaussianActions5b.lean` | PROVED GIVEN `[MST]` | `MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(b)(ii) | `PolyGowersPET.Paper.theorem_5_b_ii` | `PolyGowersPET/GaussianActions5b.lean` | PROVED GIVEN `[HK]`, `[MST]` | `HostKraCriterionInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(c) (mixed) | `PolyGowersPET.Paper.theorem_5_c_mixed` | `PolyGowersPET/GaussianActions.lean` | PROVED GIVEN `[HK]`, `[Leibman]`, `[MST]` | `HostKraCriterionInput, LeibmanPolyInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(c) (Salem measure) | `PolyGowersPET.Paper.theorem_5_c_salem_measure` | `PolyGowersPET/SalemCantor.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5(c) (zero entropy) | `PolyGowersPET.Paper.theorem_5_c_salem_entropy` | `PolyGowersPET/SalemCantor.lean` | PROVED GIVEN `[HK]`, `[Leibman]`, `[MST]` | `HostKraCriterionInput, LeibmanPolyInput, MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 6(a) | `PolyGowersPET.Paper.theorem_6_a` | `PolyGowersPET/Sharpness.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Theorem 6(b) | `PolyGowersPET.Paper.theorem_6_b` | `PolyGowersPET/Sharpness.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(a) (nonneg) | `PolyGowersPET.Paper.lemma_7_a_nonneg` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(a) (GCS) | `PolyGowersPET.Paper.lemma_7_a_gcs` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(a) (triangle) | `PolyGowersPET.Paper.lemma_7_a_triangle` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(a) (monotone) | `PolyGowersPET.Paper.lemma_7_a_monotone` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(b) | `PolyGowersPET.Paper.lemma_7_b` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(c) | `PolyGowersPET.Paper.lemma_7_c` | `PolyGowersPET/GowersTools.lean` | PROVED GIVEN `[HK]` | `HostKraCriterionInput` | `[propext, Classical.choice, Quot.sound]` |
| Lemma 7(d) | `PolyGowersPET.Paper.lemma_7_d` | `PolyGowersPET/GowersTools.lean` | PROVED GIVEN `[MST]` | `MSTMaximalInput` | `[propext, Classical.choice, Quot.sound]` |
| Remark 10 | `PolyGowersPET.Paper.remark_10` | `PolyGowersPET/GowersTools.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 8(a) | `PolyGowersPET.Paper.lemma_8_a` | `PolyGowersPET/PolyCount.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 8(b) | `PolyGowersPET.Paper.lemma_8_b` | `PolyGowersPET/PolyCount.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 8(c) (zero) | `PolyGowersPET.Paper.lemma_8_c_zero` | `PolyGowersPET/PolyCount.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 8(c) (small) | `PolyGowersPET.Paper.lemma_8_c_small` | `PolyGowersPET/PolyCount.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Proposition 9 | `PolyGowersPET.Paper.proposition_9` | `PolyGowersPET/SymbolicPET.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 11 | `PolyGowersPET.Paper.lemma_11` | `PolyGowersPET/EntropyPinsker.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 12 (identity) | `PolyGowersPET.Paper.lemma_12_identity` | `PolyGowersPET/EdgeCover.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
| Lemma 12 (bound) | `PolyGowersPET.Paper.lemma_12_bound` | `PolyGowersPET/EdgeCover.lean` | PROVED | none | `[propext, Classical.choice, Quot.sound]` |
