-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.GowersTools
public import PolyGowersPET.PolyCount
public import PolyGowersPET.SymbolicPET
public import PolyGowersPET.PETTheorem
public import PolyGowersPET.HalfSpace
public import PolyGowersPET.EntropyPinsker
public import PolyGowersPET.ZeroEntropy
public import PolyGowersPET.EdgeCover
public import PolyGowersPET.GaussianActions
public import PolyGowersPET.SalemCantor
public import PolyGowersPET.Sharpness

@[expose] public section
noncomputable section

namespace PolyGowersPET.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Paper Statements (`v1`)

One Lean declaration per numbered theorem, corollary, proposition, and lemma part of
*Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor*
(version 1).

All three external published theorems (`[HK]`, `[Leibman]`, `[MST]`) enter solely as explicit
typed hypotheses (`HostKraCriterionInput`, `LeibmanPolyInput`, `MSTMaximalInput`), never as axioms.
-/

-- Theorem 1(a) & (c)
abbrev theorem_1_a_and_c := @PolyGowersPET.theorem_1_a_c

-- Theorem 1(b) & (c)
abbrev theorem_1_b_and_c := @PolyGowersPET.theorem_1_b_c

-- Theorem 1(d)
abbrev theorem_1_d := @PolyGowersPET.theorem_1_d_cocycle_lift

-- Theorem 2(a)
abbrev theorem_2_a := @PolyGowersPET.theorem_2_a_martingale_decay

-- Theorem 2(b)
theorem theorem_2_b
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {G X : Type} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k)
    (φ : G →+ ℤ) (hφ : IsPolyTransverse P l (pullbackHom φ T_gens))
    (CF : CovariantFiltration A φ)
    (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l))
    (f : Fin k → X → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μ)
    (hfl_top : Measurable[CF.top] (f l))
    (hfl_tail : μ[f l | CF.tail] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) :=
  PolyGowersPET.theorem_2_b_halfspace_reduction hHK hMST hr hk A T_gens P l φ hφ CF optA f hf
    hfl_top hfl_tail

-- Theorem 2(c)
theorem theorem_2_c
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {G X : Type} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l))
    (f : Fin k → X → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μ)
    (hfl_joint : μ[f l | jointHalfSpaceTail μ A T_gens P l] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) :=
  PolyGowersPET.theorem_2_c_joint_tail hHK hMST hr hk A T_gens P l hPl hdiff optA f hf hfl_joint

-- Corollary 3 (Part 1: Pinsker reduction; Part 2: completely positive G-entropy / K-systems)
theorem corollary_3_pinsker
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {G X : Type} [AddCommGroup G] [AddGroup.FG G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (F : ℕ → Finset G) (hF : IsFolnerSeq F)
    (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    (hord_l : addOrderOf (∑ c : Fin r, leadPolyVec (P l) c • T_gens c) = 0)
    (hord_diff : ∀ m : Fin k, m ≠ l →
      addOrderOf (∑ c : Fin r, leadPolyVec (P l - P m) c • T_gens c) = 0)
    (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l))
    (f : Fin k → X → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μ)
    (hfl_pinsker : μ[f l | pinskerG A F] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) :=
  PolyGowersPET.corollary_3_pinsker_reduction hHK hMST hr hk A F hF T_gens P l hPl hdiff
    hord_l hord_diff optA f hf hfl_pinsker

theorem corollary_3_cpe
    (hHK : HostKraCriterionInput) (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    {G X : Type} [AddCommGroup G] [AddGroup.FG G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (F : ℕ → Finset G) (hF : IsFolnerSeq F)
    (hCPE : ∀ s : Set X, MeasurableSet[pinskerG A F] s → μ s = 0 ∨ μ s = 1)
    (T_gens : Fin r → G)
    (P : Fin k → PolyVec r)
    (hP_nc : ∀ m : Fin k, IsNonconstPolyVec (P m))
    (hP_diff : ∀ m m' : Fin k, m ≠ m' → IsNonconstPolyVec (P m - P m'))
    (hord_m : ∀ m : Fin k, addOrderOf (∑ c : Fin r, leadPolyVec (P m) c • T_gens c) = 0)
    (hord_diff : ∀ m m' : Fin k, m ≠ m' →
      addOrderOf (∑ c : Fin r, leadPolyVec (P m - P m') c • T_gens c) = 0)
    (f : Fin k → X → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μ) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      ∃ L : ℂ,
        Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
        Tendsto (fun N : ℕ => weightedAvg N w (polyProd T.act P f x))
          atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μ)) :=
  PolyGowersPET.corollary_3_completely_positive_entropy hHK hLeib hMST hr hk A F hF hCPE T_gens
    P hP_nc hP_diff hord_m hord_diff f hf

-- Theorem 4(a) (Natural extensions of exact endomorphisms & order-5 non-associative loop CA)
abbrev theorem_4_a_ext := @PolyGowersPET.theorem_4_a_exact_extension
abbrev theorem_4_a_loop5 := @PolyGowersPET.theorem_4_a_loop5_bipermutive_ca

-- Theorem 4(b) (Krull intersection, principal algebraic Z^d-actions, & Ledrappier squares)
theorem theorem_4_b_krull
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsDomain S]
    (u : S) (hu_ne : u ≠ 0) (hu_not_unit : ¬ IsUnit u) :
    ∀ x : S, (∀ m : ℕ, 1 ≤ m → u ^ m ∣ x) → x = 0 :=
  PolyGowersPET.theorem_4_b_krull_intersection u hu_ne hu_not_unit

abbrev theorem_4_b_alg := @PolyGowersPET.theorem_4_b_principal_algebraic
abbrev theorem_4_b_ledrappier := @PolyGowersPET.theorem_4_b_ledrappier

-- Theorem 5(a) (Quantitative multiple-mixing criterion: unweighted & Gowers/polynomial phases)
abbrev theorem_5_a_unweighted := @PolyGowersPET.theorem_5_a_qmix_unweighted
abbrev theorem_5_a_gowers := @PolyGowersPET.theorem_5_a_qmix_gowers

-- Theorem 5(b) (Gaussian Z^r-actions: logarithmic & polynomial spectral decay)
abbrev theorem_5_b_i := @PolyGowersPET.theorem_5_b_i_gaussian_log_decay
abbrev theorem_5_b_ii := @PolyGowersPET.theorem_5_b_ii_gaussian_poly_decay

-- Theorem 5(c) (Mixed atomic-plus-decaying Gaussian actions & Salem-Cantor measure / zero entropy)
abbrev theorem_5_c_mixed := @PolyGowersPET.theorem_5_c_mixed_atomic_gaussian
abbrev theorem_5_c_salem_measure := @PolyGowersPET.theorem_5_c_salem_cantor_measure
abbrev theorem_5_c_salem_entropy := @PolyGowersPET.theorem_5_c_salem_cantor_zero_entropy

-- Theorem 6(a) & (b) (Sharpness of polynomial l-transversality and degree-preservation)
abbrev theorem_6_a := @PolyGowersPET.theorem_6_a_sharp_transversality
abbrev theorem_6_b := @PolyGowersPET.theorem_6_b_sharp_deg_pres

-- Lemma 7(a)-(d) & Remark 10
theorem lemma_7_a_nonneg (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersBoxSum q N a).im = 0 ∧ 0 ≤ (gowersBoxSum q N a).re :=
  PolyGowersPET.lemma_7_a_nonneg q N hq hN a

theorem lemma_7_a_gcs (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖((N : ℂ) ^ (q + 1))⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (a ε) (n + boolDot ε h))‖
      ≤ ∏ ε : Fin q → Bool, gowersNorm q N (a ε) :=
  PolyGowersPET.lemma_7_a_gcs q N hq hN a

theorem lemma_7_a_triangle (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a b : ℤ → ℂ) :
    gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b :=
  PolyGowersPET.lemma_7_a_triangle q N hq hN a b

theorem lemma_7_a_monotone (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    gowersNorm q N a ≤ Real.rpow 2 (1 / 4 : ℝ) * gowersNorm (q + 1) N a :=
  PolyGowersPET.lemma_7_a_monotone q N hq hN a

theorem lemma_7_b (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (M : ℝ) (hM : 0 ≤ M) (a b : ℤ → ℂ)
    (ha : ∀ n, (1 : ℤ) ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ)) * M ∧
    (gowersNorm q N a) ^ (2 ^ q)
      ≤ gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
        (2 : ℝ) ^ q * M ^ (2 ^ q - 1) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) ∧
    ((∀ n, (1 : ℤ) ≤ n → n ≤ (N : ℤ) → ‖b n‖ ≤ M) →
      gowersNorm q N (fun n => a n - b n) ≤
        Real.rpow ((2 : ℝ) ^ (q + 2 ^ q - 1) * M ^ (2 ^ q - 1)) (((2 : ℝ) ^ q)⁻¹) *
        Real.rpow ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖)
          (((2 : ℝ) ^ q)⁻¹)) :=
  PolyGowersPET.lemma_7_b_asym_stability q N hq hN M hM a b ha

theorem lemma_7_c
    (hHK : HostKraCriterionInput)
    (q : ℕ) (hq : 1 ≤ q) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hcorr : ∀ ε > 0, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((H : ℝ) ^ q)⁻¹ *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin q → Bool,
              conjPow (boolCard ε_v)
                (a (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ < ε) :
    ∀ w : ℕ → ℂ, (q = 1 → ∀ n, w n = 1) → (2 ≤ q → IsNilsequence (q - 1) w) →
      Tendsto (fun N : ℕ =>
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n.toNat * a n.toNat)
        atTop (𝓝 0) :=
  PolyGowersPET.lemma_7_c_host_kra hHK q hq a ha hcorr

theorem lemma_7_d
    (hMST : MSTMaximalInput)
    {r : ℕ} (hr : 1 ≤ r) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
        (T : ZrAction r X μ) (P : PolyVec r), degPolyVec P ≤ D →
        ∀ (h : X → ℂ), Measurable h → MemLp h 2 μ →
          ∫⁻ x, (⨆ (N : ℕ) (_ : 1 ≤ N),
            ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖h (T.act (evalPolyVec P n) x)‖)) ^ 2 ∂μ
          ≤ ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) :=
  PolyGowersPET.lemma_7_d_maximal_transfer hMST hr D

theorem remark_10
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (a : X → ℤ → ℂ) (ham : ∀ n, Measurable (fun x => a x n)) (hab : ∀ x n, ‖a x n‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q)
    (hsumm : ∀ η : ℚ, 0 < η → η < 1 →
      Summable (fun j : ℕ =>
        let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
        if 1 ≤ Nj then ∫ x, (gowersNorm q Nj (a x)) ^ (2 ^ q) ∂μ else 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm q N (a x)) atTop (𝓝 0) :=
  PolyGowersPET.remark_10_lacunary_gowers a ham hab q hq hsumm

-- Lemma 8(a)-(c)
theorem lemma_8_a
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1 ≤ N) (I : Finset ℤ) (hI : IsSubintervalOf N I)
    (F : ℤ → X → ℂ) (hFm : ∀ n, Measurable (F n)) (hFb : ∀ n x, ‖F n x‖ ≤ 1) :
    ∫ x, ‖intervalAvg N I (fun n => F n x)‖ ^ 2 ∂μ
      ≤ 2 / (N : ℝ) +
        (4 / (N : ℝ)) *
          ∑ h ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
            ‖(N : ℂ)⁻¹ *
              ∑ n ∈ I.filter (fun n => n + h ∈ I),
                ∫ x, F (n + h) x * starRingEnd ℂ (F n x) ∂μ‖ :=
  PolyGowersPET.lemma_8_a_vdc N hN I hI F hFm hFb

theorem lemma_8_b
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r L : ℕ} (hL : 1 ≤ L) (T : ZrAction r X μ)
    (dir : Fin L → Fin r → ℤ)
    (g : Fin L → X → ℂ) (hgm : ∀ a, Measurable (g a)) (hgb : ∀ a x, ‖g a x‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    let a0 : Fin L := ⟨0, hL⟩
    let R : Fin L → Fin r → ℤ := fun a => if a.val = 0 then dir a0 else dir a0 - dir a
    (∫ x, ‖weightedAvg N w (fun n => ∏ a : Fin L, g a (T.act (n • dir a) x))‖ ^ 2 ∂μ)
        ^ (2 ^ (L - 1))
      ≤ ((2 : ℝ) ^ (2 ^ L - L - 1) / (N : ℝ) ^ L) *
          ∑ u ∈ Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∫ x, boxProd T.act R u (g a0) x ∂μ‖ :=
  PolyGowersPET.lemma_8_b_linbox hL T dir g hgm hgb N hN w hw

theorem lemma_8_c_zero
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => MvPolynomial.eval x Q = 0)).card
      ≤ Q.totalDegree * (2 * N) ^ (t - 1) :=
  PolyGowersPET.lemma_8_c_zero_count ht Q hQ hD N hN

theorem lemma_8_c_small
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) (B : ℝ) (hB : 1 ≤ B) :
    (((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B)).card : ℝ)
      ≤ 3 * (Q.totalDegree : ℝ) * ((2 * N : ℝ) ^ (t - 1)) * B :=
  PolyGowersPET.lemma_8_c_small_value_count ht Q hQ hD N hN B hB

-- Proposition 9
abbrev proposition_9 := @PolyGowersPET.proposition_9_sympet

-- Lemma 11
theorem lemma_11
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : Function.Surjective φ)
    (Q : MeasPartition mX) :
    halfSpaceTail T φ Q ≤ pinskerZr T :=
  PolyGowersPET.lemma_11_halfspace_tail_pinsker hr T φ hφ Q

-- Lemma 12
abbrev lemma_12_identity := @PolyGowersPET.lemma_12_edge_cover_identity

theorem lemma_12_bound
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V]
    (hV2 : 2 ≤ Fintype.card V) (hVeven : Even (Fintype.card V))
    (Y : V → Ω → ℝ) (hG : IsGaussianProcess Y μ)
    (hYm : ∀ v, Measurable (Y v)) (hY0 : ∀ v, ∫ ω, Y v ω ∂μ = 0)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hcov_le : ∀ u w : V, u ≠ w → |∫ ω, Y u ω * Y w ω ∂μ| ≤ δ) :
    let c : V → ℂ := fun v => ∫ ω, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μ
    ‖∫ ω, ∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - c v) ∂μ‖
      ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
        ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) :=
  PolyGowersPET.lemma_12_edge_cover_bound hV2 hVeven Y hG hYm hY0 δ hδ0 hδhalf hcov_le

end PolyGowersPET.Paper
