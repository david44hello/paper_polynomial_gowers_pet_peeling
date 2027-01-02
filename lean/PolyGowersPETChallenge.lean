-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs

@[expose] public section
noncomputable section

namespace PolyGowersPET.Paper

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Comparator Challenge File (`PolyGowersPETChallenge`)

Statements of the 19 numbered declarations from version 1 of
*Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor*
whose types depend solely on `PolyGowersPET.Defs` (including Corollary 3, Theorem 2(b)–(c),
Theorem 4(b) Krull intersection, Lemmas 7(a)–(d), Remark 10, Lemmas 8(a)–(c), Lemma 11,
and Lemma 12 bound). All 38 numbered declarations are also verified directly via
`leanexport` + `nanoda 0.4.32` + `con-leche` + `con-ron` + `leanchecker-paranoid`.
-/

/-- Theorem 2(b): Pointwise Gowers `U^q` and simultaneous-nilsequence reduction to `CF.tail`
given `HostKraCriterionInput` and `MSTMaximalInput`, under `hr : 1 ≤ r`, `hk : 1 ≤ k`,
`hφ : IsPolyTransverse P l (pullbackHom φ T_gens)`, `hf : ∀ m, MemLp (f m) ⊤ μ`,
`hfl_top : Measurable[CF.top] (f l)`, and `hfl_tail : μ[f l | CF.tail] =ᵐ[μ] 0`. -/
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
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  sorry

/-- Theorem 2(c): Joint polynomial half-space tail factor reduction on separable `L^2(μ)`
given `HostKraCriterionInput` and `MSTMaximalInput`, under `hr : 1 ≤ r`, `hk : 1 ≤ k`,
`hPl : IsNonconstPolyVec (P l)`, `hdiff : ∀ m ≠ l, IsNonconstPolyVec (P l - P m)`,
`hf : ∀ m, MemLp (f m) ⊤ μ`, and `hfl_joint : μ[f l | jointHalfSpaceTail μ A T_gens P l] =ᵐ[μ] 0`. -/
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
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  sorry

/-- Corollary 3 (Part 1): Unconditional `G`-Pinsker reduction given `HostKraCriterionInput`
and `MSTMaximalInput`, for finitely generated abelian `G`, Følner sequence `F`, `hr : 1 ≤ r`,
`hk : 1 ≤ k`, nonconstant `P l` and `P l - P m` (`m ≠ l`), infinite-order leading shifts
`hord_l` and `hord_diff`, `hf : ∀ m, MemLp (f m) ⊤ μ`, and `hfl_pinsker : μ[f l | pinskerG A F] =ᵐ[μ] 0`. -/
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
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  sorry

/-- Corollary 3 (Part 2): Simultaneous-nilsequence convergence for completely positive `G`-entropy
(K-systems) given `HostKraCriterionInput`, `LeibmanPolyInput`, and `MSTMaximalInput`, under
`hCPE`, `hF`, `hr : 1 ≤ r`, `hk : 1 ≤ k`, nonconstant `P m` and `P m - P m'`, infinite-order
leading shifts `hord_m` and `hord_diff`, and `hf : ∀ m, MemLp (f m) ⊤ μ`. -/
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
          atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μ)) := by
  sorry

/-- Theorem 4(b) (Krull intersection): In a Noetherian integral domain `S`, if `u ≠ 0` and
`¬ IsUnit u`, then the only element divisible by every `u ^ m` (`1 ≤ m`) is `0`. -/
theorem theorem_4_b_krull
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsDomain S]
    (u : S) (hu_ne : u ≠ 0) (hu_not_unit : ¬ IsUnit u) :
    ∀ x : S, (∀ m : ℕ, 1 ≤ m → u ^ m ∣ x) → x = 0 := by
  sorry

/-- Lemma 7(a)(i): Nonnegativity of `gowersBoxSum q N a` for `2 ≤ q`, `1 ≤ N`. -/
theorem lemma_7_a_nonneg (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersBoxSum q N a).im = 0 ∧ 0 ≤ (gowersBoxSum q N a).re := by
  sorry

/-- Lemma 7(a)(ii): Gowers–Cauchy–Schwarz inequality for `2 ≤ q`, `1 ≤ N`. -/
theorem lemma_7_a_gcs (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖((N : ℂ) ^ (q + 1))⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (a ε) (n + boolDot ε h))‖
      ≤ ∏ ε : Fin q → Bool, gowersNorm q N (a ε) := by
  sorry

/-- Lemma 7(a)(iii): Triangle inequality for `gowersNorm q N` (`1 ≤ q`, `1 ≤ N`). -/
theorem lemma_7_a_triangle (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a b : ℤ → ℂ) :
    gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b := by
  sorry

/-- Lemma 7(a)(iv): Monotonicity `gowersNorm q N a ≤ 2^(1/4) * gowersNorm (q + 1) N a` (`1 ≤ q`, `1 ≤ N`). -/
theorem lemma_7_a_monotone (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    gowersNorm q N a ≤ Real.rpow 2 (1 / 4 : ℝ) * gowersNorm (q + 1) N a := by
  sorry

/-- Lemma 7(b): Uniform bound and asymmetric single-slot `L^1`-stability for `gowersNorm q N`
under `1 ≤ q`, `1 ≤ N`, `0 ≤ M`, and `∀ n ∈ [1, N], ‖a n‖ ≤ M`. -/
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
          (((2 : ℝ) ^ q)⁻¹)) := by
  sorry

/-- Lemma 7(c): Host–Kra nilsequence criterion given `HostKraCriterionInput`, for `1 ≤ q`,
1-bounded `a : ℕ → ℂ`, and vanishing box correlations `hcorr`. -/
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
        atTop (𝓝 0) := by
  sorry

/-- Lemma 7(d): Multidimensional polynomial `L^2` maximal inequality via Calderón transference
given `MSTMaximalInput`, for `1 ≤ r` and degree bound `D`. -/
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
          ≤ ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) := by
  sorry

/-- Remark 10: Lacunary-to-full-sequence reduction for finite-interval Gowers `U^q` norms
under `1 ≤ q`, measurability `ham`, 1-boundedness `hab`, and lacunary summability `hsumm`. -/
theorem remark_10
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (a : X → ℤ → ℂ) (ham : ∀ n, Measurable (fun x => a x n)) (hab : ∀ x n, ‖a x n‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q)
    (hsumm : ∀ η : ℚ, 0 < η → η < 1 →
      Summable (fun j : ℕ =>
        let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
        if 1 ≤ Nj then ∫ x, (gowersNorm q Nj (a x)) ^ (2 ^ q) ∂μ else 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm q N (a x)) atTop (𝓝 0) := by
  sorry

/-- Lemma 8(a): Finite-scale van der Corput inequality (`H = N`) for `1 ≤ N`, subinterval `I`,
and 1-bounded measurable `F`. -/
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
                ∫ x, F (n + h) x * starRingEnd ℂ (F n x) ∂μ‖ := by
  sorry

/-- Lemma 8(b): Linear finite-scale box-seminorm bound with `B_L = 2^{2^L - L - 1}` for
`1 ≤ L`, `1 ≤ N`, 1-bounded measurable `g`, and 1-bounded weights `w`. -/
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
            ‖∫ x, boxProd T.act R u (g a0) x ∂μ‖ := by
  sorry

/-- Lemma 8(c) (zero count): Zero count on `(-N, N)^t` for nonzero `Q : MvPolynomial (Fin t) ℤ`
with `1 ≤ t`, `1 ≤ Q.totalDegree`, and `1 ≤ N`. -/
theorem lemma_8_c_zero
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => MvPolynomial.eval x Q = 0)).card
      ≤ Q.totalDegree * (2 * N) ^ (t - 1) := by
  sorry

/-- Lemma 8(c) (small-value count): Small-value count `|Q(x)| < B` on `(-N, N)^t` for nonzero
`Q : MvPolynomial (Fin t) ℤ` with `1 ≤ t`, `1 ≤ Q.totalDegree`, `1 ≤ N`, and `1 ≤ B`. -/
theorem lemma_8_c_small
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) (B : ℝ) (hB : 1 ≤ B) :
    (((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B)).card : ℝ)
      ≤ 3 * (Q.totalDegree : ℝ) * ((2 * N : ℝ) ^ (t - 1)) * B := by
  sorry

/-- Lemma 11: Non-ergodic half-space tail containment `halfSpaceTail T φ Q ≤ pinskerZr T`
for `1 ≤ r`, surjective `φ : (Fin r → ℤ) →+ ℤ`, and finite measurable partition `Q`. -/
theorem lemma_11
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : Function.Surjective φ)
    (Q : MeasPartition mX) :
    halfSpaceTail T φ Q ≤ pinskerZr T := by
  sorry

/-- Lemma 12 (bound): Gaussian edge-cover `δ^{|V|/2}` upper bound for centered Gaussian
variables `Y` indexed by even `V` (`2 ≤ |V|`) with off-diagonal covariance bound `0 ≤ δ ≤ 1/2`. -/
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
        ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := by
  sorry

end PolyGowersPET.Paper
