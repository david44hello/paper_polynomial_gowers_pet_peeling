-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.PolyCount

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Proposition 9: Symbolic finite-scale PET peeling and degree-preservation

Proves Proposition 9 (`prop:sympet`) from Section 2 by reverse-lexicographic induction on
`(W(Q_{≠ l}), W(Q_l))`, establishing the finite-scale box inequality `(19)`, the
degree-preservation invariant `(P1)`–`(P3)`, and the `y = (y^{(0)}, y^{(1)})` nonconstancy
invariant.
-/

/-- Output package of symbolic finite-scale PET peeling (Proposition 9). -/
structure SymPETOutput (r p : ℕ) where
  M : ℕ
  L : ℕ
  hL : 1 ≤ L
  S_card : ℕ
  hS : 1 ≤ S_card
  tau : Fin S_card → ℕ
  R : Fin L → MvPolyVec r (p + M)
  c : Fin S_card → MvPolyVec r (p + M)
  C_Q : ℝ
  hC : 0 < C_Q
  hR_ne : ∀ j : Fin L, R j ≠ 0
  hc_ne : ∀ η η' : Fin S_card, η ≠ η' → c η - c η' ≠ 0

/-- Append `y : Fin p → ℤ` and `h : Fin M → ℤ` into `Fin (p + M) → ℤ`. -/
def appendVec {p M : ℕ} (y : Fin p → ℤ) (h : Fin M → ℤ) : Fin (p + M) → ℤ :=
  Fin.addCases y h

/-- Extend a variable mask `mask : Fin p → Bool` by marking all new `h`-variables active (`true`). -/
def extendMaskTrue {p M : ℕ} (mask : Fin p → Bool) : Fin (p + M) → Bool :=
  Fin.addCases mask (fun _ => true)

section Helpers

/-! ### 1. Reverse-lexicographic well-founded order on `Fin (D + 1) → ℕ` -/

private def RevLexLt (D : ℕ) (f g : Fin (D + 1) → ℕ) : Prop :=
  ∃ d : Fin (D + 1), f d < g d ∧ ∀ d' : Fin (D + 1), d < d' → f d' = g d'

private lemma revLexLt_wf : ∀ D : ℕ, WellFounded (RevLexLt D)
  | 0 => by
    refine Subrelation.wf (r := InvImage (· < ·) (fun f : Fin 1 → ℕ => f 0)) ?_
      (InvImage.wf _ wellFounded_lt)
    rintro f g ⟨d, hd, _⟩
    have hd0 : d = 0 := Fin.eq_zero d
    subst hd0
    exact hd
  | D + 1 => by
    let split : (Fin (D + 2) → ℕ) → ℕ × (Fin (D + 1) → ℕ) :=
      fun f => (f (Fin.last (D + 1)), Fin.init f)
    have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (RevLexLt D)) split) :=
      InvImage.wf split (WellFounded.prod_lex wellFounded_lt (revLexLt_wf D))
    refine Subrelation.wf ?_ hwf
    rintro f g ⟨d, hd, heq⟩
    by_cases hlast : d = Fin.last (D + 1)
    · subst hlast
      exact Prod.Lex.left _ _ hd
    · have hlt : d < Fin.last (D + 1) := lt_of_le_of_ne (Fin.le_last d) hlast
      have htop : f (Fin.last (D + 1)) = g (Fin.last (D + 1)) := heq _ hlt
      change Prod.Lex (· < ·) (RevLexLt D) (f (Fin.last (D + 1)), Fin.init f)
        (g (Fin.last (D + 1)), Fin.init g)
      rw [htop]
      refine Prod.Lex.right _ ⟨⟨d.val, hlt⟩, ?_, ?_⟩
      · simpa [Fin.init] using hd
      · intro d' hd'
        have hd'' : d < d'.castSucc := hd'
        simpa [Fin.init] using heq d'.castSucc hd''

/-! ### 2. Basic helpers for `conjPow`, `IsSubintervalOf`, `ParamPolyVec`, `MvPolyVec` -/

private lemma conjPow_norm (m : ℕ) (z : ℂ) : ‖conjPow m z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

private lemma conjPow_star (m : ℕ) (z : ℂ) :
    starRingEnd ℂ (conjPow m z) = conjPow (m + 1) z := by
  unfold conjPow
  by_cases h : m % 2 = 0
  · have h1 : (m + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (m + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma measurable_conjPow {X : Type*} [MeasurableSpace X] {f : X → ℂ} (m : ℕ)
    (hf : Measurable f) : Measurable (fun x => conjPow m (f x)) := by
  unfold conjPow
  split_ifs
  · exact hf
  · exact Complex.continuous_conj.measurable.comp hf

private lemma isSubintervalOf_filter_shift {N : ℕ} {I : Finset ℤ} (hI : IsSubintervalOf N I)
    (h : ℤ) : IsSubintervalOf N (I.filter (fun n => n + h ∈ I)) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact hI.1 n (Finset.mem_filter.mp hn).1
  · intro a ha b hb c hac hcb
    rw [Finset.mem_filter] at ha hb ⊢
    exact ⟨hI.2 a ha.1 b hb.1 c hac hcb,
      hI.2 (a + h) ha.2 (b + h) hb.2 (c + h) (by omega) (by omega)⟩

private lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, norm_mul]
    have ha1 : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ‖∏ i ∈ s, f i‖ ≤ 1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [norm_nonneg (f a), norm_nonneg (∏ i ∈ s, f i)]

private lemma intervalAvg_eq_weightedAvg {N : ℕ} {I : Finset ℤ} (hI : IsSubintervalOf N I)
    (a : ℤ → ℂ) :
    intervalAvg N I a =
      weightedAvg N (fun n => if (n : ℤ) ∈ I then (1 : ℂ) else 0) a := by
  unfold intervalAvg weightedAvg
  congr 1
  have hsub : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := fun n hn => Finset.mem_Icc.mpr (hI.1 n hn)
  have hfilt : (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun n => n ∈ I) = I := by
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn => hsub hn
  symm
  calc ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (if ((n.toNat : ℕ) : ℤ) ∈ I then (1 : ℂ) else 0) * a n
      = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), if n ∈ I then a n else 0 := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : (0 : ℤ) ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hto : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn1
        rw [hto]
        split_ifs <;> simp
    _ = ∑ n ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun n => n ∈ I), a n := by
        rw [Finset.sum_filter]
    _ = ∑ n ∈ I, a n := by rw [hfilt]

private lemma compHomMv_zero {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) :
    compHomMv φ (0 : MvPolyVec r t) = 0 := by
  simp [compHomMv]

private lemma compHomMv_add {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (R₁ R₂ : MvPolyVec r t) :
    compHomMv φ (R₁ + R₂) = compHomMv φ R₁ + compHomMv φ R₂ := by
  simp [compHomMv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma compHomMv_sub {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (R₁ R₂ : MvPolyVec r t) :
    compHomMv φ (R₁ - R₂) = compHomMv φ R₁ - compHomMv φ R₂ := by
  simp [compHomMv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma compHomParam_zero {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) :
    compHomParam φ (0 : ParamPolyVec r p) = 0 := by
  simp [compHomParam]

private lemma compHomParam_add {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q₁ Q₂ : ParamPolyVec r p) :
    compHomParam φ (Q₁ + Q₂) = compHomParam φ Q₁ + compHomParam φ Q₂ := by
  simp [compHomParam, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma compHomParam_sub {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q₁ Q₂ : ParamPolyVec r p) :
    compHomParam φ (Q₁ - Q₂) = compHomParam φ Q₁ - compHomParam φ Q₂ := by
  simp [compHomParam, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma compHomParam_neg {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : ParamPolyVec r p) :
    compHomParam φ (-Q) = -compHomParam φ Q := by
  unfold compHomParam
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun c _ => by simp only [Pi.neg_apply]; ring)

private lemma compHomParam_coeff {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : ParamPolyVec r p)
    (d : ℕ) : (compHomParam φ Q).coeff d = compHomMv φ (fun c => (Q c).coeff d) := by
  simp only [compHomParam, compHomMv]
  rw [← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  simp [Polynomial.lcoeff_apply]

private lemma degN_zero {r p : ℕ} : degN (0 : ParamPolyVec r p) = 0 := by
  simp [degN]

private lemma degN_le_iff {r p : ℕ} {Q : ParamPolyVec r p} {D : ℕ} :
    degN Q ≤ D ↔ ∀ c : Fin r, (Q c).natDegree ≤ D := by
  simp [degN]

private lemma degN_neg {r p : ℕ} (Q : ParamPolyVec r p) : degN (-Q) = degN Q := by
  simp [degN, Pi.neg_apply]

private lemma coeff_eq_zero_of_gt_degN {r p : ℕ} {Q : ParamPolyVec r p} {k : ℕ}
    (hk : degN Q < k) (c : Fin r) : (Q c).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (degN_le_iff.mp le_rfl c) hk

private lemma leadN_ne_zero_of_degN_pos {r p : ℕ} {Q : ParamPolyVec r p} (h : 1 ≤ degN Q) :
    leadN Q ≠ 0 := by
  intro h0
  have hle : degN Q ≤ degN Q - 1 := by
    rw [degN_le_iff]
    intro c
    by_cases hlt : (Q c).natDegree = degN Q
    · have hc0 : (Q c).coeff (Q c).natDegree = 0 := by
        rw [hlt]
        exact congrFun h0 c
      have hQc0 : Q c = 0 := Polynomial.leadingCoeff_eq_zero.mp hc0
      rw [hQc0, Polynomial.natDegree_zero]
      omega
    · have hle' : (Q c).natDegree ≤ degN Q := degN_le_iff.mp le_rfl c
      omega
  omega

private lemma degN_natDegree_compHomParam_le {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) : (compHomParam φ Q).natDegree ≤ degN Q := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  rw [compHomParam_coeff]
  have hzero : (fun c => (Q c).coeff k) = 0 := by
    funext c
    exact coeff_eq_zero_of_gt_degN hk c
  rw [hzero, compHomMv_zero]

private lemma compHomParam_natDegree_eq_of_lead_ne {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) (hlead : compHomMv φ (leadN Q) ≠ 0) :
    (compHomParam φ Q).natDegree = degN Q := by
  apply le_antisymm (degN_natDegree_compHomParam_le φ Q)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [compHomParam_coeff]
  exact hlead

private lemma compHomMv_leadN_ne_of_natDegree_eq {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) (hdeg : 1 ≤ degN Q)
    (heq : (compHomParam φ Q).natDegree = degN Q) :
    compHomMv φ (leadN Q) ≠ 0 := by
  change compHomMv φ (fun c => (Q c).coeff (degN Q)) ≠ 0
  rw [← compHomParam_coeff, ← heq]
  intro h0
  have hQ0 : compHomParam φ Q = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
  rw [hQ0, Polynomial.natDegree_zero] at heq
  omega

private lemma evalMvPolyVec_sub {r t : ℕ} (R₁ R₂ : MvPolyVec r t) (x : Fin t → ℤ) :
    evalMvPolyVec (R₁ - R₂) x = evalMvPolyVec R₁ x - evalMvPolyVec R₂ x := by
  funext c; simp [evalMvPolyVec, Pi.sub_apply]

private lemma evalParamPolyVec_sub {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) (n : ℤ) (y : Fin p → ℤ) :
    evalParamPolyVec (Q₁ - Q₂) n y = evalParamPolyVec Q₁ n y - evalParamPolyVec Q₂ n y := by
  funext c; simp [evalParamPolyVec, Pi.sub_apply]

private lemma evalParamPolyVec_of_degN_zero {r p : ℕ} {Q : ParamPolyVec r p}
    (h0 : degN Q = 0) (n : ℤ) (y : Fin p → ℤ) :
    evalParamPolyVec Q n y = evalMvPolyVec (fun c => (Q c).coeff 0) y := by
  funext c
  have hc : (Q c).natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ degN_le_iff.mp le_rfl c)
  have hQc : Q c = Polynomial.C ((Q c).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc
  dsimp only [evalParamPolyVec, evalMvPolyVec]
  conv_lhs => rw [hQc, Polynomial.eval_C]

private lemma evalParamPolyVec_of_degN_one {r p : ℕ} {Q : ParamPolyVec r p}
    (h1 : degN Q = 1) (n : ℤ) (y : Fin p → ℤ) :
    evalParamPolyVec Q n y =
      n • evalMvPolyVec (leadN Q) y + evalMvPolyVec (fun c => (Q c).coeff 0) y := by
  funext c
  have hc : (Q c).natDegree ≤ 1 := h1 ▸ degN_le_iff.mp le_rfl c
  have hQc : Q c = Polynomial.C ((Q c).coeff 1) * Polynomial.X + Polynomial.C ((Q c).coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q c).natDegree < k + 2)]
  simp only [evalParamPolyVec, evalMvPolyVec, leadN, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [hQc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C, map_add, map_mul, MvPolynomial.eval_C]
  ring

private lemma degN_sub_le {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) :
    degN (Q₁ - Q₂) ≤ max (degN Q₁) (degN Q₂) := by
  rw [degN_le_iff]
  intro c
  calc (Q₁ c - Q₂ c).natDegree
      ≤ max (Q₁ c).natDegree (Q₂ c).natDegree := Polynomial.natDegree_sub_le _ _
    _ ≤ max (degN Q₁) (degN Q₂) := max_le_max (degN_le_iff.mp le_rfl c) (degN_le_iff.mp le_rfl c)

private lemma degN_sub_eq_of_gt {r p : ℕ} {Q₁ Q₂ : ParamPolyVec r p}
    (hgt : degN Q₂ < degN Q₁) :
    degN (Q₁ - Q₂) = degN Q₁ ∧ leadN (Q₁ - Q₂) = leadN Q₁ := by
  have hlead : ∀ c, ((Q₁ - Q₂) c).coeff (degN Q₁) = (Q₁ c).coeff (degN Q₁) := by
    intro c
    simp [Pi.sub_apply, coeff_eq_zero_of_gt_degN hgt c]
  have hle : degN (Q₁ - Q₂) ≤ degN Q₁ := by
    calc degN (Q₁ - Q₂) ≤ max (degN Q₁) (degN Q₂) := degN_sub_le Q₁ Q₂
      _ = degN Q₁ := max_eq_left (le_of_lt hgt)
  have hpos : 1 ≤ degN Q₁ := by omega
  have hne : leadN Q₁ ≠ 0 := leadN_ne_zero_of_degN_pos hpos
  have hge : degN Q₁ ≤ degN (Q₁ - Q₂) := by
    by_contra hlt
    push Not at hlt
    apply hne
    funext c
    change (Q₁ c).coeff (degN Q₁) = 0
    rw [← hlead c]
    exact coeff_eq_zero_of_gt_degN hlt c
  have heq : degN (Q₁ - Q₂) = degN Q₁ := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  funext c
  change ((Q₁ - Q₂) c).coeff (degN (Q₁ - Q₂)) = (Q₁ c).coeff (degN Q₁)
  rw [heq, hlead c]

private lemma degN_sub_eq_of_eq_ne {r p : ℕ} {Q₁ Q₂ : ParamPolyVec r p}
    (heq : degN Q₁ = degN Q₂) (hne : leadN Q₁ ≠ leadN Q₂) :
    degN (Q₁ - Q₂) = degN Q₁ ∧ leadN (Q₁ - Q₂) = leadN Q₁ - leadN Q₂ := by
  have hle : degN (Q₁ - Q₂) ≤ degN Q₁ := by
    calc degN (Q₁ - Q₂) ≤ max (degN Q₁) (degN Q₂) := degN_sub_le Q₁ Q₂
      _ = degN Q₁ := by rw [heq, max_self]
  have hge : degN Q₁ ≤ degN (Q₁ - Q₂) := by
    by_contra hlt
    push Not at hlt
    apply hne
    funext c
    have h0 := coeff_eq_zero_of_gt_degN hlt c
    simp only [Pi.sub_apply, Polynomial.coeff_sub, sub_eq_zero] at h0
    change (Q₁ c).coeff (degN Q₁) = (Q₂ c).coeff (degN Q₂)
    rw [← heq]
    exact h0
  have hdeg : degN (Q₁ - Q₂) = degN Q₁ := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  funext c
  simp [leadN, hdeg, heq, Pi.sub_apply]

private lemma degN_sub_lt_of_eq_eq {r p : ℕ} {Q₁ Q₂ : ParamPolyVec r p}
    (hpos : 1 ≤ degN Q₁) (heq : degN Q₁ = degN Q₂) (hlead : leadN Q₁ = leadN Q₂) :
    degN (Q₁ - Q₂) < degN Q₁ := by
  have hle : degN (Q₁ - Q₂) ≤ degN Q₁ - 1 := by
    rw [degN_le_iff]
    intro c
    change (Q₁ c - Q₂ c).natDegree ≤ degN Q₁ - 1
    have hle1 : (Q₁ c - Q₂ c).natDegree ≤ degN Q₁ := by
      calc (Q₁ c - Q₂ c).natDegree ≤ max (Q₁ c).natDegree (Q₂ c).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ degN Q₁ := max_le (degN_le_iff.mp le_rfl c) (heq ▸ degN_le_iff.mp le_rfl c)
    by_cases htop : (Q₁ c - Q₂ c).natDegree = degN Q₁
    · have h0 : (Q₁ c - Q₂ c).coeff (Q₁ c - Q₂ c).natDegree = 0 := by
        rw [htop, Polynomial.coeff_sub]
        have hc : (Q₁ c).coeff (degN Q₁) = (Q₂ c).coeff (degN Q₂) := congrFun hlead c
        rw [← heq] at hc
        rw [hc, sub_self]
      have hzero : Q₁ c - Q₂ c = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hzero, Polynomial.natDegree_zero]
      omega
    · omega
  omega

/-! ### 3. Base-`B` hyperplane avoidance for `(I1)-(I3) → ∃ φ, (P1)-(P3)` -/

private lemma exists_hom_ne_zero_on_finset {r : ℕ} (S : Finset (Fin r → ℤ))
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, ∀ v ∈ S, φ v ≠ 0 := by
  let B : ℤ := 1 + (S.sup (fun v => ∑ c : Fin r, (v c).natAbs) : ℕ)
  have hB_pos : 1 ≤ B := by dsimp [B]; omega
  let φ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ c : Fin r, v c * B ^ c.val
      map_zero' := by simp
      map_add' := fun u w => by
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  refine ⟨φ, fun v hv => ?_⟩
  have hv_ne : v ≠ 0 := hS v hv
  have hex : ∃ c : Fin r, v c ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  let nz : Finset (Fin r) := Finset.univ.filter (fun c => v c ≠ 0)
  have hnz : nz.Nonempty := by
    rcases hex with ⟨c, hc⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  let cmax : Fin r := nz.max' hnz
  have hcmax_mem : cmax ∈ nz := Finset.max'_mem nz hnz
  have hcmax_ne : v cmax ≠ 0 := (Finset.mem_filter.mp hcmax_mem).2
  have hgt_zero : ∀ c : Fin r, cmax < c → v c = 0 := by
    intro c hc
    by_contra hne
    have hmem : c ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : c ≤ cmax := Finset.le_max' nz c hmem
    exact not_lt_of_ge hle hc
  have hsum_split : φ v = v cmax * B ^ cmax.val +
      ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), v c * B ^ c.val := by
    change ∑ c : Fin r, v c * B ^ c.val = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cmax)]
    congr 1
    symm
    apply Finset.sum_subset
    · intro c hc
      rw [Finset.mem_erase]
      exact ⟨ne_of_lt (Finset.mem_filter.mp hc).2, Finset.mem_univ c⟩
    · intro c hc hnot
      rw [Finset.mem_erase] at hc
      rw [Finset.mem_filter] at hnot
      have hgt : cmax < c := lt_of_le_of_ne (not_lt.mp (fun h => hnot ⟨Finset.mem_univ c, h⟩))
        (Ne.symm hc.1)
      simp [hgt_zero c hgt]
  intro hφ0
  have heq : -(v cmax * B ^ cmax.val) =
      ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), v c * B ^ c.val := by
    linarith
  have habs_ge : B ^ cmax.val ≤ |v cmax * B ^ cmax.val| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ B) _)]
    have h1 : (1 : ℤ) ≤ |v cmax| := Int.one_le_abs hcmax_ne
    nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ B) cmax.val]
  have hsum_abs : |∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), v c * B ^ c.val| <
      B ^ cmax.val := by
    by_cases h0 : cmax.val = 0
    · have hempty : Finset.univ.filter (fun c : Fin r => c < cmax) = ∅ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_lt]
        show cmax.val ≤ c.val
        omega
      rw [hempty, Finset.sum_empty, abs_zero, h0, pow_zero]
      omega
    · have hpos : 1 ≤ cmax.val := by omega
      have htri : |∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), v c * B ^ c.val|
          ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), |v c * B ^ c.val| :=
        Finset.abs_sum_le_sum_abs _ _
      have hpow_le : ∀ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax),
          |v c * B ^ c.val| ≤ |v c| * B ^ (cmax.val - 1) := by
        intro c hc
        have hlt : c.val < cmax.val := (Finset.mem_filter.mp hc).2
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ B) _)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB_pos (by omega)) (abs_nonneg _)
      have hbound : ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), |v c| ≤ B - 1 := by
        have hle_all : ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), |v c|
            ≤ ∑ c : Fin r, |v c| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => abs_nonneg _)
        have hsup : (∑ c : Fin r, (v c).natAbs) ≤
            S.sup (fun u => ∑ c : Fin r, (u c).natAbs) :=
          Finset.le_sup (f := fun u => ∑ c : Fin r, (u c).natAbs) hv
        have habs_eq : ∑ c : Fin r, |v c| = ((∑ c : Fin r, (v c).natAbs : ℕ) : ℤ) := by
          simp
        dsimp [B]
        omega
      calc |∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), v c * B ^ c.val|
          ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), |v c| * B ^ (cmax.val - 1) :=
            le_trans htri (Finset.sum_le_sum hpow_le)
        _ = (∑ c ∈ Finset.univ.filter (fun c : Fin r => c < cmax), |v c|) * B ^ (cmax.val - 1) := by
            rw [← Finset.sum_mul]
        _ ≤ (B - 1) * B ^ (cmax.val - 1) :=
            mul_le_mul_of_nonneg_right hbound (pow_nonneg (by omega : (0 : ℤ) ≤ B) _)
        _ < B * B ^ (cmax.val - 1) := by
            have hp : 0 < B ^ (cmax.val - 1) := pow_pos (by omega : (0 : ℤ) < B) _
            nlinarith
        _ = B ^ cmax.val := by
            conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  rw [← heq, abs_neg] at hsum_abs
  omega

private lemma exists_hom_compHomMv_ne_zero {r p : ℕ} (S : Finset (MvPolyVec r p))
    (hS : ∀ V ∈ S, V ≠ 0) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, ∀ V ∈ S, compHomMv φ V ≠ 0 := by
  have hpick : ∀ V ∈ S, ∃ s : Fin p →₀ ℕ, (fun c => (V c).coeff s) ≠ 0 := by
    intro V hV
    have hne : V ≠ 0 := hS V hV
    have hex : ∃ c : Fin r, V c ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨c, hc⟩
    have hsupp : (V c).support.Nonempty := MvPolynomial.support_nonempty.mpr hc
    rcases hsupp with ⟨s, hs⟩
    refine ⟨s, fun h0 => ?_⟩
    have hcs : (V c).coeff s = 0 := congrFun h0 c
    exact (MvPolynomial.mem_support_iff.mp hs) hcs
  let pickS (V : MvPolyVec r p) : Fin p →₀ ℕ :=
    if h : V ∈ S then Classical.choose (hpick V h) else 0
  let vecS : Finset (Fin r → ℤ) := S.image (fun V => fun c => (V c).coeff (pickS V))
  have hvecS : ∀ v ∈ vecS, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨V, hV, rfl⟩
    have hpV : pickS V = Classical.choose (hpick V hV) := by
      dsimp only [pickS]
      split_ifs
      rfl
    rw [hpV]
    exact Classical.choose_spec (hpick V hV)
  rcases exists_hom_ne_zero_on_finset vecS hvecS with ⟨φ, hφ⟩
  refine ⟨φ, fun V hV h0 => ?_⟩
  have hcoeff : (compHomMv φ V).coeff (pickS V) = 0 := by rw [h0]; simp
  have hcoeff' : (compHomMv φ V).coeff (pickS V) = φ (fun c => (V c).coeff (pickS V)) := by
    simp only [compHomMv, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    have hφ_eval : ∀ w : Fin r → ℤ, φ w = ∑ c : Fin r, φ (Pi.single c 1) * w c := by
      intro w
      have hw : w = ∑ c : Fin r, w c • Pi.single c (1 : ℤ) := by
        funext c
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [map_zsmul]
      simp [mul_comm]
    rw [hφ_eval]
  rw [hcoeff'] at hcoeff
  exact hφ _ (Finset.mem_image.mpr ⟨V, hV, rfl⟩) hcoeff

private lemma exists_phi_of_I1_I3 {r p nL nO : ℕ}
    (Ql : Fin nL → ParamPolyVec r p) (Qo : Fin nO → ParamPolyVec r p)
    (hI1 : ∀ a : Fin nL, 1 ≤ degN (Ql a))
    (hI2 : ∀ a : Fin nL, ∀ b : Fin nO, 1 ≤ degN (Ql a - Qo b))
    (hI3 : ∀ a a' : Fin nL, a ≠ a' → Ql a - Ql a' ≠ 0) :
    ∃ φ : (Fin r → ℤ) →+ ℤ,
      (∀ a : Fin nL, (compHomParam φ (Ql a)).natDegree = degN (Ql a)) ∧
      (∀ a : Fin nL, ∀ b : Fin nO,
        (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b)) ∧
      (∀ a a' : Fin nL, a ≠ a' →
        (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
        compHomParam φ (Ql a - Ql a') ≠ 0) := by
  let S1 : Finset (MvPolyVec r p) := Finset.univ.image (fun a => leadN (Ql a))
  let S2 : Finset (MvPolyVec r p) :=
    (Finset.univ ×ˢ Finset.univ).image (fun ab : Fin nL × Fin nO => leadN (Ql ab.1 - Qo ab.2))
  let S3 : Finset (MvPolyVec r p) :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun aa : Fin nL × Fin nL => aa.1 ≠ aa.2)).image
      (fun aa => leadN (Ql aa.1 - Ql aa.2))
  let S := S1 ∪ S2 ∪ S3
  have hS : ∀ V ∈ S, V ≠ 0 := by
    intro V hV
    simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_filter] at hV
    rcases hV with (⟨a, rfl⟩ | ⟨⟨a, b⟩, rfl⟩) | ⟨⟨a, a'⟩, hne, rfl⟩
    · exact leadN_ne_zero_of_degN_pos (hI1 a)
    · exact leadN_ne_zero_of_degN_pos (hI2 a b)
    · by_cases hpos : 1 ≤ degN (Ql a - Ql a')
      · exact leadN_ne_zero_of_degN_pos hpos
      · have h0 : degN (Ql a - Ql a') = 0 := by omega
        intro hlead0
        apply hI3 a a' hne
        funext c
        have hkc : ((Ql a - Ql a') c).natDegree = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ degN_le_iff.mp le_rfl c)
        have hc0 : ((Ql a - Ql a') c).coeff 0 = 0 := by
          simpa [leadN, h0, Pi.sub_apply] using congrFun hlead0 c
        rw [Polynomial.eq_C_of_natDegree_eq_zero hkc, hc0, map_zero]
        rfl
  rcases exists_hom_compHomMv_ne_zero S hS with ⟨φ, hφ⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro a
    exact compHomParam_natDegree_eq_of_lead_ne φ _
      (hφ _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
  · intro a b
    exact compHomParam_natDegree_eq_of_lead_ne φ _
      (hφ _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩))))
  · intro a a' hne
    have hlead : compHomMv φ (leadN (Ql a - Ql a')) ≠ 0 :=
      hφ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(a, a'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩, rfl⟩))
    refine ⟨compHomParam_natDegree_eq_of_lead_ne φ _ hlead, ?_⟩
    intro h0
    apply hlead
    change compHomMv φ (fun c => ((Ql a - Ql a') c).coeff (degN (Ql a - Ql a'))) = 0
    rw [← compHomParam_coeff, h0, Polynomial.coeff_zero]

/-! ### 4. Lifting `ParamPolyVec r p` to `p + 1` with fresh variable `h` -/

private def liftMv {p : ℕ} : MvPolynomial (Fin p) ℤ →+* MvPolynomial (Fin (p + 1)) ℤ :=
  (MvPolynomial.rename Fin.castSucc).toRingHom

private def liftMvVec {r p : ℕ} (V : MvPolyVec r p) : MvPolyVec r (p + 1) :=
  fun c => liftMv (V c)

private def liftPoly {p : ℕ} :
    Polynomial (MvPolynomial (Fin p) ℤ) →+* Polynomial (MvPolynomial (Fin (p + 1)) ℤ) :=
  Polynomial.mapRingHom liftMv

private def hVar (p : ℕ) : MvPolynomial (Fin (p + 1)) ℤ :=
  MvPolynomial.X (Fin.last p)

private def liftParam {r p : ℕ} (Q : ParamPolyVec r p) : ParamPolyVec r (p + 1) :=
  fun c => liftPoly (Q c)

private def shiftParam {r p : ℕ} (Q : ParamPolyVec r p) (ε : ℤ) : ParamPolyVec r (p + 1) :=
  fun c => (liftPoly (Q c)).comp (Polynomial.X + Polynomial.C (MvPolynomial.C ε * hVar p))

private def shiftOrLift {r p : ℕ} (Q : ParamPolyVec r p) (α : Bool) : ParamPolyVec r (p + 1) :=
  if α then shiftParam Q 1 else liftParam Q

private lemma liftMv_injective {p : ℕ} : Function.Injective (@liftMv p) :=
  MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective p)

private lemma liftMvVec_injective {r p : ℕ} : Function.Injective (@liftMvVec r p) := by
  intro V₁ V₂ h
  funext c
  exact liftMv_injective (congrFun h c)

private lemma liftMvVec_sub {r p : ℕ} (V₁ V₂ : MvPolyVec r p) :
    liftMvVec (V₁ - V₂) = liftMvVec V₁ - liftMvVec V₂ := by
  funext c; simp [liftMvVec, Pi.sub_apply]

private lemma liftPoly_injective {p : ℕ} : Function.Injective (@liftPoly p) :=
  Polynomial.map_injective liftMv liftMv_injective

private lemma liftPoly_natDegree {p : ℕ} (P : Polynomial (MvPolynomial (Fin p) ℤ)) :
    (liftPoly P).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective liftMv_injective P

private lemma liftPoly_coeff {p : ℕ} (P : Polynomial (MvPolynomial (Fin p) ℤ)) (k : ℕ) :
    (liftPoly P).coeff k = liftMv (P.coeff k) :=
  Polynomial.coeff_map liftMv k

private lemma degN_liftParam {r p : ℕ} (Q : ParamPolyVec r p) :
    degN (liftParam Q) = degN Q := by
  simp [degN, liftParam, liftPoly_natDegree]

private lemma leadN_liftParam {r p : ℕ} (Q : ParamPolyVec r p) :
    leadN (liftParam Q) = liftMvVec (leadN Q) := by
  funext c
  simp [leadN, liftParam, liftMvVec, degN_liftParam, liftPoly_coeff]

private lemma liftParam_sub {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) :
    liftParam (Q₁ - Q₂) = liftParam Q₁ - liftParam Q₂ := by
  funext c; simp [liftParam, Pi.sub_apply]

private lemma shiftParam_zero {r p : ℕ} (Q : ParamPolyVec r p) :
    shiftParam Q 0 = liftParam Q := by
  funext c
  simp [shiftParam, liftParam]

private lemma shiftParam_sub {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) (ε : ℤ) :
    shiftParam (Q₁ - Q₂) ε = shiftParam Q₁ ε - shiftParam Q₂ ε := by
  funext c
  simp [shiftParam, Pi.sub_apply, Polynomial.sub_comp]

private lemma compHomMv_lift {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (V : MvPolyVec r p) :
    compHomMv φ (liftMvVec V) = liftMv (compHomMv φ V) := by
  simp [compHomMv, liftMvVec, liftMv, map_sum, map_mul]

private lemma compHomParam_liftParam {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : ParamPolyVec r p) :
    compHomParam φ (liftParam Q) = liftPoly (compHomParam φ Q) := by
  simp [compHomParam, liftParam, liftPoly, map_sum, map_mul]

private lemma compHomParam_shiftParam {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) (ε : ℤ) :
    compHomParam φ (shiftParam Q ε) =
      (liftPoly (compHomParam φ Q)).comp (Polynomial.X + Polynomial.C (MvPolynomial.C ε * hVar p)) := by
  simp [compHomParam, shiftParam, liftPoly, map_sum, map_mul, Polynomial.sum_comp,
    Polynomial.mul_comp]

private lemma eval_liftMv_snoc {p : ℕ} (y : Fin p → ℤ) (h : ℤ) (g : MvPolynomial (Fin p) ℤ) :
    MvPolynomial.eval (Fin.snoc y h) (liftMv g) = MvPolynomial.eval y g := by
  change MvPolynomial.eval (Fin.snoc y h) (MvPolynomial.rename Fin.castSucc g) = MvPolynomial.eval y g
  rw [MvPolynomial.eval_rename]
  have hcomp : Fin.snoc y h ∘ Fin.castSucc = y := funext (fun i => by simp [Fin.snoc_castSucc])
  rw [hcomp]

private lemma eval_liftPoly_snoc {p : ℕ} (y : Fin p → ℤ) (h : ℤ)
    (P : Polynomial (MvPolynomial (Fin p) ℤ)) (z : MvPolynomial (Fin (p + 1)) ℤ) :
    MvPolynomial.eval (Fin.snoc y h) ((liftPoly P).eval z) =
      MvPolynomial.eval y (P.eval (MvPolynomial.C (MvPolynomial.eval (Fin.snoc y h) z))) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp [map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n a =>
    change MvPolynomial.eval (Fin.snoc y h) ((Polynomial.map liftMv (Polynomial.monomial n a)).eval z) = _
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      map_mul, map_pow, map_mul, map_pow, eval_liftMv_snoc, MvPolynomial.eval_C]

private lemma evalParamPolyVec_shiftParam {r p : ℕ} (Q : ParamPolyVec r p) (ε : ℤ)
    (n : ℤ) (y : Fin p → ℤ) (h : ℤ) :
    evalParamPolyVec (shiftParam Q ε) n (Fin.snoc y h) =
      evalParamPolyVec Q (n + ε * h) y := by
  ext c
  simp only [evalParamPolyVec, shiftParam, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [eval_liftPoly_snoc]
  simp [hVar, Fin.snoc_last]

private lemma evalParamPolyVec_liftParam {r p : ℕ} (Q : ParamPolyVec r p)
    (n : ℤ) (y : Fin p → ℤ) (h : ℤ) :
    evalParamPolyVec (liftParam Q) n (Fin.snoc y h) = evalParamPolyVec Q n y := by
  simpa [shiftParam_zero] using evalParamPolyVec_shiftParam Q 0 n y h

private lemma evalParamPolyVec_shiftOrLift {r p : ℕ} (Q : ParamPolyVec r p) (α : Bool)
    (n : ℤ) (y : Fin p → ℤ) (h : ℤ) :
    evalParamPolyVec (shiftOrLift Q α) n (Fin.snoc y h) =
      evalParamPolyVec Q (if α then n + h else n) y := by
  cases α <;> simp [shiftOrLift, evalParamPolyVec_liftParam, evalParamPolyVec_shiftParam]

/-! ### 5. Taylor expansion of `P.comp (X + C a)` and fresh-variable non-cancellation -/

private lemma coeff_X_add_C_pow {R : Type*} [CommRing R] (a : R) (m k : ℕ) :
    ((Polynomial.X + Polynomial.C a) ^ m).coeff k =
      if k ≤ m then (m.choose k : R) * a ^ (m - k) else 0 := by
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Polynomial.X ^ j * Polynomial.C a ^ (m - j) * (m.choose j : Polynomial R)).coeff k =
        if j = k then (m.choose j : R) * a ^ (m - j) else 0 := by
    intro j _
    have hrewrite :
        Polynomial.X ^ j * Polynomial.C a ^ (m - j) * (m.choose j : Polynomial R) =
          Polynomial.C ((m.choose j : R) * a ^ (m - j)) * Polynomial.X ^ j := by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hrewrite, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hkm : k ≤ m
  · have hmem : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    simp [hkm, hmem]
  · have hmem : k ∉ Finset.range (m + 1) := by simp [Finset.mem_range]; omega
    simp [hkm, hmem]

private lemma coeff_comp_X_add_C {R : Type*} [CommRing R] (P : Polynomial R) (a : R) (k : ℕ) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff k =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        if k ≤ m then P.coeff m * ((m.choose k : R) * a ^ (m - k)) else 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul, coeff_X_add_C_pow]
  split_ifs <;> simp

private lemma coeff_comp_X_add_C_eq_zero_of_gt {R : Type*} [CommRing R] (P : Polynomial R) (a : R)
    {k : ℕ} (hk : P.natDegree < k) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff k = 0 := by
  rw [coeff_comp_X_add_C]
  apply Finset.sum_eq_zero
  intro m hm
  rw [Finset.mem_range] at hm
  have hnot : ¬ k ≤ m := by omega
  simp [hnot]

private lemma coeff_comp_X_add_C_natDegree {R : Type*} [CommRing R] (P : Polynomial R) (a : R) :
    (P.comp (Polynomial.X + Polynomial.C a)).coeff P.natDegree = P.coeff P.natDegree := by
  rw [coeff_comp_X_add_C]
  rw [Finset.sum_eq_single P.natDegree]
  · simp
  · intro m hm hne
    rw [Finset.mem_range] at hm
    have hnot : ¬ P.natDegree ≤ m := by omega
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

private lemma natDegree_comp_X_add_C {R : Type*} [CommRing R] (P : Polynomial R) (a : R) :
    (P.comp (Polynomial.X + Polynomial.C a)).natDegree = P.natDegree := by
  by_cases h0 : P = 0
  · subst h0; simp
  · apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk =>
        coeff_comp_X_add_C_eq_zero_of_gt P a hk)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_comp_X_add_C_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr h0

private lemma coeff_comp_X_add_C_sub_eq_zero_of_ge {R : Type*} [CommRing R]
    (P : Polynomial R) (a : R) {k : ℕ} (hk : P.natDegree ≤ k) :
    (P.comp (Polynomial.X + Polynomial.C a) - P).coeff k = 0 := by
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [coeff_comp_X_add_C_natDegree, sub_self]
  · rw [coeff_comp_X_add_C_eq_zero_of_gt P a hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_self]

private lemma coeff_comp_X_add_C_sub_pred {R : Type*} [CommRing R]
    (P : Polynomial R) (a : R) (hd : 1 ≤ P.natDegree) :
    (P.comp (Polynomial.X + Polynomial.C a) - P).coeff (P.natDegree - 1) =
      (P.natDegree : R) * a * P.coeff P.natDegree := by
  rw [Polynomial.coeff_sub, coeff_comp_X_add_C]
  have hsplit : Finset.range (P.natDegree + 1) =
      insert P.natDegree (insert (P.natDegree - 1) (Finset.range (P.natDegree - 1))) := by
    have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
    rw [Finset.range_add_one]
    conv_lhs => rw [← hsub, Finset.range_add_one, hsub]
  rw [hsplit]
  have h1 : P.natDegree ∉ insert (P.natDegree - 1) (Finset.range (P.natDegree - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  have h2 : P.natDegree - 1 ∉ Finset.range (P.natDegree - 1) := by simp
  rw [Finset.sum_insert h1, Finset.sum_insert h2]
  have hrest : ∑ m ∈ Finset.range (P.natDegree - 1),
      (if P.natDegree - 1 ≤ m then P.coeff m * ((m.choose (P.natDegree - 1) : R) *
        a ^ (m - (P.natDegree - 1))) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    have hnot : ¬ P.natDegree - 1 ≤ m := by omega
    simp [hnot]
  rw [hrest, add_zero]
  have hle1 : P.natDegree - 1 ≤ P.natDegree := by omega
  have hsub1 : P.natDegree - (P.natDegree - 1) = 1 := by omega
  have hch : P.natDegree.choose (P.natDegree - 1) = P.natDegree := by
    conv_lhs => rw [← Nat.choose_symm hle1, hsub1, Nat.choose_one_right]
  simp only [hle1, le_refl, ↓reduceIte, hsub1, Nat.sub_self, pow_zero, pow_one, hch,
    Nat.choose_self, Nat.cast_one, mul_one]
  ring

private lemma coeff_comp_X_add_C_zero_of_deg_zero {R : Type*} [CommRing R]
    (P : Polynomial R) (a : R) (h0 : P.natDegree = 0) :
    P.comp (Polynomial.X + Polynomial.C a) = P := by
  have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  conv_lhs => rw [hP]
  rw [Polynomial.C_comp, ← hP]

private lemma degN_shiftParam {r p : ℕ} (Q : ParamPolyVec r p) (ε : ℤ) :
    degN (shiftParam Q ε) = degN Q := by
  simp only [degN, shiftParam, natDegree_comp_X_add_C, liftPoly_natDegree]

private lemma leadN_shiftParam {r p : ℕ} (Q : ParamPolyVec r p) (ε : ℤ) :
    leadN (shiftParam Q ε) = liftMvVec (leadN Q) := by
  funext c
  simp only [leadN, degN_shiftParam, shiftParam, liftMvVec]
  by_cases htop : (Q c).natDegree = degN Q
  · have htop' : (liftPoly (Q c)).natDegree = degN Q := by rw [liftPoly_natDegree, htop]
    rw [← htop', coeff_comp_X_add_C_natDegree, htop', liftPoly_coeff]
  · have hlt : (liftPoly (Q c)).natDegree < degN Q := by
      rw [liftPoly_natDegree]
      exact lt_of_le_of_ne (degN_le_iff.mp le_rfl c) htop
    rw [coeff_comp_X_add_C_eq_zero_of_gt _ _ hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [← liftPoly_natDegree]; exact hlt),
      map_zero]

private lemma degN_shiftOrLift {r p : ℕ} (Q : ParamPolyVec r p) (α : Bool) :
    degN (shiftOrLift Q α) = degN Q := by
  cases α <;> simp [shiftOrLift, degN_liftParam, degN_shiftParam]

private lemma leadN_shiftOrLift {r p : ℕ} (Q : ParamPolyVec r p) (α : Bool) :
    leadN (shiftOrLift Q α) = liftMvVec (leadN Q) := by
  cases α <;> simp [shiftOrLift, leadN_liftParam, leadN_shiftParam]

private lemma mapDomain_castSucc_last {p : ℕ} (s : Fin p →₀ ℕ) :
    (s.mapDomain Fin.castSucc) (Fin.last p) = 0 :=
  Finsupp.mapDomain_of_notMem_range s (Fin.last p) (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)

private lemma coeff_liftMv_eq_zero_of_last_ne {p : ℕ} (g : MvPolynomial (Fin p) ℤ)
    (m : Fin (p + 1) →₀ ℕ) (hm : m (Fin.last p) ≠ 0) :
    (liftMv g).coeff m = 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial s c =>
    have hmap : liftMv (MvPolynomial.monomial s c) =
        MvPolynomial.monomial (s.mapDomain Fin.castSucc) c := by
      change MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial s c) = _
      exact MvPolynomial.rename_monomial Fin.castSucc s c
    rw [hmap, MvPolynomial.coeff_monomial]
    have hne : m ≠ s.mapDomain Fin.castSucc := by
      intro heq
      apply hm
      rw [heq]
      exact mapDomain_castSucc_last s
    exact ite_eq_right_iff.mpr (fun h => absurd h hne)
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add]
    change (liftMv g₁).coeff m + (liftMv g₂).coeff m = 0
    rw [ih₁, ih₂, add_zero]

private lemma coeff_hVar_mul_liftMv {p : ℕ} (c : ℤ) (g : MvPolynomial (Fin p) ℤ)
    (s : Fin p →₀ ℕ) :
    (MvPolynomial.C c * hVar p * liftMv g).coeff
      (s.mapDomain Fin.castSucc + Finsupp.single (Fin.last p) 1) = c * g.coeff s := by
  have hmon : MvPolynomial.C c * hVar p =
      MvPolynomial.monomial (Finsupp.single (Fin.last p) 1) c := by
    rw [hVar, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  have hadd : s.mapDomain Fin.castSucc + Finsupp.single (Fin.last p) 1 =
      Finsupp.single (Fin.last p) 1 + s.mapDomain Fin.castSucc := add_comm _ _
  rw [hmon, hadd, MvPolynomial.coeff_monomial_mul]
  congr 1
  exact MvPolynomial.coeff_rename_mapDomain Fin.castSucc (Fin.castSucc_injective p) g s

private lemma fresh_h_ne_zero_and_deg {p : ℕ} (c : ℤ) (hc : c ≠ 0)
    (g₁ g₀ : MvPolynomial (Fin p) ℤ) (hg₁ : g₁ ≠ 0) (mask : Fin p → Bool) :
    let f := MvPolynomial.C c * hVar p * liftMv g₁ + liftMv g₀
    f ≠ 0 ∧ 1 ≤ partialTotalDeg (Fin.snoc mask true) f := by
  intro f
  have hsupp : g₁.support.Nonempty := MvPolynomial.support_nonempty.mpr hg₁
  rcases hsupp with ⟨s, hs⟩
  have hcs : g₁.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  let s' : Fin (p + 1) →₀ ℕ := s.mapDomain Fin.castSucc + Finsupp.single (Fin.last p) 1
  have hs'_last : s' (Fin.last p) = 1 := by
    simp [s', mapDomain_castSucc_last]
  have hf_coeff : f.coeff s' = c * g₁.coeff s := by
    change (MvPolynomial.C c * hVar p * liftMv g₁).coeff s' + (liftMv g₀).coeff s' = c * g₁.coeff s
    rw [coeff_hVar_mul_liftMv, coeff_liftMv_eq_zero_of_last_ne g₀ s' (by omega), add_zero]
  have hne0 : f.coeff s' ≠ 0 := by
    rw [hf_coeff]
    exact mul_ne_zero hc hcs
  have hs'_mem : s' ∈ f.support := MvPolynomial.mem_support_iff.mpr hne0
  refine ⟨fun hf0 => hne0 (by rw [hf0]; simp), ?_⟩
  unfold partialTotalDeg
  let act : Finset (Fin (p + 1)) :=
    Finset.univ.filter (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => Bool) mask true i = true)
  have hle : (∑ i ∈ act, s' i) ≤ f.support.sup (fun m : Fin (p + 1) →₀ ℕ => ∑ i ∈ act, m i) :=
    Finset.le_sup (f := fun m : Fin (p + 1) →₀ ℕ => ∑ i ∈ act, m i) hs'_mem
  have hlast_mem : Fin.last p ∈ act := by
    simp [act, Fin.snoc_last]
  have h1 : 1 ≤ ∑ i ∈ act, s' i := by
    calc 1 = s' (Fin.last p) := hs'_last.symm
      _ ≤ ∑ i ∈ act, s' i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hlast_mem
  exact le_trans h1 hle

private lemma partialTotalDeg_liftMv {p : ℕ} (mask : Fin p → Bool) (g : MvPolynomial (Fin p) ℤ) :
    partialTotalDeg (Fin.snoc (α := fun _ => Bool) mask true) (liftMv g) = partialTotalDeg mask g := by
  unfold partialTotalDeg
  change ((MvPolynomial.rename Fin.castSucc g).support.sup _) = _
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective p), Finset.sup_image]
  refine Finset.sup_congr rfl (fun s _ => ?_)
  dsimp only [Function.comp_apply]
  have hsplit :
      (Finset.univ.filter (fun i : Fin (p + 1) => Fin.snoc (α := fun _ => Bool) mask true i = true)) =
        insert (Fin.last p)
          ((Finset.univ.filter (fun i : Fin p => mask i = true)).image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
  rw [hsplit]
  have hnotmem : Fin.last p ∉
      (Finset.univ.filter (fun i : Fin p => mask i = true)).image Fin.castSucc := by
    simp [Fin.castSucc_ne_last]
  rw [Finset.sum_insert hnotmem, mapDomain_castSucc_last, zero_add,
    Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective p h)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Finsupp.single_apply]

private lemma partialTotalDeg_rename_equiv {t₁ t₂ : ℕ} (e : Fin t₁ ≃ Fin t₂)
    (mask₂ : Fin t₂ → Bool) (g : MvPolynomial (Fin t₁) ℤ) :
    partialTotalDeg mask₂ (MvPolynomial.rename e g) = partialTotalDeg (mask₂ ∘ e) g := by
  unfold partialTotalDeg
  rw [MvPolynomial.support_rename_of_injective e.injective, Finset.sup_image]
  refine Finset.sup_congr rfl (fun s _ => ?_)
  dsimp only [Function.comp_apply]
  refine Finset.sum_equiv e.symm ?_ ?_
  · intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
  · intro j _
    simp

/-! ### 6. Core single-step degree-preservation lemma (`shiftDiff_preserves`) -/

private lemma shiftDiff_preserves {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) (ε : ℤ) (hε : ε ≠ 0)
    (φ : (Fin r → ℤ) →+ ℤ)
    (h1_deg : 1 ≤ degN Q₁)
    (h1_phi : (compHomParam φ Q₁).natDegree = degN Q₁)
    (h12_phi : (compHomParam φ (Q₁ - Q₂)).natDegree = degN (Q₁ - Q₂))
    (mask : Fin p → Bool) :
    let D := shiftParam Q₁ ε - liftParam Q₂
    (compHomParam φ D).natDegree = degN D ∧
    compHomParam φ D ≠ 0 ∧
    (1 ≤ degN (Q₁ - Q₂) ∨ 1 ≤ degN Q₁ →
      (1 ≤ degN D ∨ 1 ≤ partialTotalDeg (Fin.snoc mask true) ((compHomParam φ D).coeff 0))) ∧
    (1 ≤ degN (Q₁ - Q₂) → 1 ≤ degN D) := by
  intro D
  have hD_decomp : D = liftParam (Q₁ - Q₂) + (shiftParam Q₁ ε - liftParam Q₁) := by
    ext c k
    simp [D, liftParam, shiftParam, Pi.sub_apply, Pi.add_apply]
  have hlead1_ne : compHomMv φ (leadN Q₁) ≠ 0 :=
    compHomMv_leadN_ne_of_natDegree_eq φ Q₁ h1_deg h1_phi
  have hshift_sub_coeff_ge : ∀ c : Fin r, ∀ k : ℕ, degN Q₁ ≤ k →
      ((shiftParam Q₁ ε - liftParam Q₁) c).coeff k = 0 := by
    intro c k hk
    have hk' : (liftPoly (Q₁ c)).natDegree ≤ k := by
      rw [liftPoly_natDegree]
      exact le_trans (degN_le_iff.mp le_rfl c) hk
    exact coeff_comp_X_add_C_sub_eq_zero_of_ge (liftPoly (Q₁ c)) _ hk'
  by_cases hgt : degN Q₁ ≤ degN (Q₁ - Q₂)
  · -- Dominant term is `liftParam (Q₁ - Q₂)`
    have hdeg12_pos : 1 ≤ degN (Q₁ - Q₂) := le_trans h1_deg hgt
    have hlead12_ne : compHomMv φ (leadN (Q₁ - Q₂)) ≠ 0 :=
      compHomMv_leadN_ne_of_natDegree_eq φ (Q₁ - Q₂) hdeg12_pos h12_phi
    have hD_le : degN D ≤ degN (Q₁ - Q₂) := by
      rw [degN_le_iff]
      intro c
      rw [hD_decomp]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      simp only [Pi.add_apply, Polynomial.coeff_add]
      have h1 : ((liftParam (Q₁ - Q₂)) c).coeff k = 0 :=
        coeff_eq_zero_of_gt_degN (by rw [degN_liftParam]; exact hk) c
      have h2 : ((shiftParam Q₁ ε - liftParam Q₁) c).coeff k = 0 :=
        hshift_sub_coeff_ge c k (by omega)
      rw [h1, h2, add_zero]
    have hD_coeff : (compHomParam φ D).coeff (degN (Q₁ - Q₂)) =
        liftMv (compHomMv φ (leadN (Q₁ - Q₂))) := by
      rw [hD_decomp, compHomParam_add, Polynomial.coeff_add, compHomParam_liftParam,
        liftPoly_coeff, compHomParam_coeff]
      have h2 : (compHomParam φ (shiftParam Q₁ ε - liftParam Q₁)).coeff (degN (Q₁ - Q₂)) = 0 := by
        rw [compHomParam_coeff]
        have hz : (fun c => ((shiftParam Q₁ ε - liftParam Q₁) c).coeff (degN (Q₁ - Q₂))) = 0 := by
          funext c; exact hshift_sub_coeff_ge c _ hgt
        rw [hz, compHomMv_zero]
      rw [h2, add_zero]
      rfl
    have hD_coeff_ne : (compHomParam φ D).coeff (degN (Q₁ - Q₂)) ≠ 0 := by
      rw [hD_coeff]
      intro h0
      exact hlead12_ne (liftMv_injective (by simpa using h0))
    have hD_deg_ge : degN (Q₁ - Q₂) ≤ (compHomParam φ D).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hD_coeff_ne
    have hD_deg : degN D = degN (Q₁ - Q₂) :=
      le_antisymm hD_le (le_trans hD_deg_ge (degN_natDegree_compHomParam_le φ D))
    have hD_phi : (compHomParam φ D).natDegree = degN D :=
      le_antisymm (degN_natDegree_compHomParam_le φ D) (hD_deg ▸ hD_deg_ge)
    refine ⟨hD_phi, ?_, fun _ => Or.inl (hD_deg ▸ hdeg12_pos), fun _ => hD_deg ▸ hdeg12_pos⟩
    intro h0
    apply hD_coeff_ne
    rw [h0, Polynomial.coeff_zero]
  · -- `degN (Q₁ - Q₂) < degN Q₁`, so the `(d - 1)` coefficient has the fresh `h` term!
    push Not at hgt
    set d := degN Q₁
    have hD_le : degN D ≤ d - 1 := by
      rw [degN_le_iff]
      intro c
      rw [hD_decomp]
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      simp only [Pi.add_apply, Polynomial.coeff_add]
      have h1 : ((liftParam (Q₁ - Q₂)) c).coeff k = 0 :=
        coeff_eq_zero_of_gt_degN (by rw [degN_liftParam]; omega) c
      have h2 : ((shiftParam Q₁ ε - liftParam Q₁) c).coeff k = 0 :=
        hshift_sub_coeff_ge c k (by omega)
      rw [h1, h2, add_zero]
    have hphi_shift_sub :
        (compHomParam φ (shiftParam Q₁ ε - liftParam Q₁)).coeff (d - 1) =
          MvPolynomial.C ((d : ℤ) * ε) * hVar p * liftMv (compHomMv φ (leadN Q₁)) := by
      rw [compHomParam_sub, compHomParam_shiftParam, compHomParam_liftParam]
      have hd_eq : (liftPoly (compHomParam φ Q₁)).natDegree = d := by
        rw [liftPoly_natDegree, h1_phi]
      have hpred := coeff_comp_X_add_C_sub_pred (liftPoly (compHomParam φ Q₁))
        (MvPolynomial.C ε * hVar p) (hd_eq ▸ h1_deg)
      rw [hd_eq] at hpred
      rw [hpred, liftPoly_coeff, compHomParam_coeff]
      change (d : MvPolynomial (Fin (p + 1)) ℤ) * (MvPolynomial.C ε * hVar p) *
          liftMv (compHomMv φ (leadN Q₁)) = _
      rw [show (d : MvPolynomial (Fin (p + 1)) ℤ) = MvPolynomial.C (d : ℤ) by simp]
      rw [map_mul]
      ring
    have hD_coeff : (compHomParam φ D).coeff (d - 1) =
        MvPolynomial.C ((d : ℤ) * ε) * hVar p * liftMv (compHomMv φ (leadN Q₁)) +
          liftMv ((compHomParam φ (Q₁ - Q₂)).coeff (d - 1)) := by
      rw [hD_decomp, compHomParam_add, Polynomial.coeff_add, compHomParam_liftParam,
        liftPoly_coeff, hphi_shift_sub]
      exact add_comm _ _
    have hc_ne : ((d : ℤ) * ε) ≠ 0 := mul_ne_zero (by omega) hε
    have hfresh := fresh_h_ne_zero_and_deg ((d : ℤ) * ε) hc_ne (compHomMv φ (leadN Q₁))
      ((compHomParam φ (Q₁ - Q₂)).coeff (d - 1)) hlead1_ne mask
    have hD_coeff_ne : (compHomParam φ D).coeff (d - 1) ≠ 0 := hD_coeff ▸ hfresh.1
    have hD_deg_ge : d - 1 ≤ (compHomParam φ D).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hD_coeff_ne
    have hD_deg : degN D = d - 1 :=
      le_antisymm hD_le (le_trans hD_deg_ge (degN_natDegree_compHomParam_le φ D))
    have hD_phi : (compHomParam φ D).natDegree = degN D :=
      le_antisymm (degN_natDegree_compHomParam_le φ D) (hD_deg ▸ hD_deg_ge)
    refine ⟨hD_phi, fun h0 => hD_coeff_ne (by rw [h0, Polynomial.coeff_zero]), ?_, ?_⟩
    · intro _
      by_cases hd2 : 2 ≤ d
      · left; omega
      · right
        have hd1 : d = 1 := by omega
        have hsub0 : d - 1 = 0 := by omega
        rw [← hsub0, hD_coeff]
        exact hfresh.2
    · intro h12_pos
      -- `1 ≤ degN (Q₁ - Q₂) < d`, so `2 ≤ d` hence `1 ≤ d - 1 = degN D`!
      omega

private lemma shiftPair_preserves {r p : ℕ} (Q₁ Q₂ : ParamPolyVec r p) (α β : Bool)
    (φ : (Fin r → ℤ) →+ ℤ)
    (h1_deg : 1 ≤ degN Q₁)
    (h1_phi : (compHomParam φ Q₁).natDegree = degN Q₁)
    (h12_phi : (compHomParam φ (Q₁ - Q₂)).natDegree = degN (Q₁ - Q₂))
    (h12_ne : α = β → compHomParam φ (Q₁ - Q₂) ≠ 0)
    (mask : Fin p → Bool) :
    let D := shiftOrLift Q₁ α - shiftOrLift Q₂ β
    (compHomParam φ D).natDegree = degN D ∧
    compHomParam φ D ≠ 0 ∧
    ((α = β → 1 ≤ degN (Q₁ - Q₂) ∨
        1 ≤ partialTotalDeg mask ((compHomParam φ (Q₁ - Q₂)).coeff 0)) →
      1 ≤ degN D ∨ 1 ≤ partialTotalDeg (Fin.snoc mask true) ((compHomParam φ D).coeff 0)) ∧
    (1 ≤ degN (Q₁ - Q₂) → 1 ≤ degN D) := by
  intro D
  cases α <;> cases β
  · -- (false, false): `D = liftParam (Q₁ - Q₂)`
    have hD : D = liftParam (Q₁ - Q₂) := by simp [D, shiftOrLift, liftParam_sub]
    rw [hD, degN_liftParam, compHomParam_liftParam, liftPoly_natDegree, liftPoly_coeff,
      partialTotalDeg_liftMv]
    refine ⟨h12_phi, ?_, fun h12_nc => h12_nc rfl, id⟩
    intro h0
    exact h12_ne rfl (liftPoly_injective (by simpa using h0))
  · -- (false, true): `D = liftParam Q₁ - shiftParam Q₂ 1 = (shiftParam Q₁ (-1) - liftParam Q₂) ∘ (X + h)`
    set D0 := shiftParam Q₁ (-1) - liftParam Q₂
    have hD_comp : ∀ c, D c = (D0 c).comp (Polynomial.X + Polynomial.C (MvPolynomial.C 1 * hVar p)) := by
      intro c
      simp only [D, D0, shiftOrLift, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, shiftParam,
        liftParam, Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have hcancel : Polynomial.X + Polynomial.C (MvPolynomial.C (1 : ℤ) * hVar p) +
          Polynomial.C (MvPolynomial.C (-1 : ℤ) * hVar p) = Polynomial.X := by
        rw [add_assoc, ← map_add]
        simp
      rw [hcancel, Polynomial.comp_X]
    have hD_deg : degN D = degN D0 := by
      simp [degN, hD_comp, natDegree_comp_X_add_C]
    have hD_phi_comp : compHomParam φ D =
        (compHomParam φ D0).comp (Polynomial.X + Polynomial.C (MvPolynomial.C 1 * hVar p)) := by
      simp [compHomParam, hD_comp, Polynomial.sum_comp, Polynomial.mul_comp]
    have hres := shiftDiff_preserves Q₁ Q₂ (-1) (by omega) φ h1_deg h1_phi h12_phi mask
    refine ⟨?_, ?_, fun _ => ?_, ?_⟩
    · rw [hD_phi_comp, natDegree_comp_X_add_C, hD_deg]; exact hres.1
    · intro h0
      apply hres.2.1
      have hinv := congrArg (fun P => P.comp (Polynomial.X + Polynomial.C (-(MvPolynomial.C (1 : ℤ) * hVar p)))) h0
      simp only [hD_phi_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp, Polynomial.zero_comp] at hinv
      have hcancel : Polynomial.X + Polynomial.C (-(MvPolynomial.C (1 : ℤ) * hVar p)) +
          Polynomial.C (MvPolynomial.C (1 : ℤ) * hVar p) = Polynomial.X := by
        rw [add_assoc, ← map_add]; simp
      rw [hcancel, Polynomial.comp_X] at hinv
      exact hinv
    · rcases hres.2.2.1 (Or.inr h1_deg) with hpos | hnc
      · left; rw [hD_deg]; exact hpos
      · by_cases hdeg0 : degN D0 = 0
        · right
          have hphi0 : (compHomParam φ D0).natDegree = 0 := by rw [hres.1, hdeg0]
          rw [hD_phi_comp, coeff_comp_X_add_C_zero_of_deg_zero _ _ hphi0]
          exact hnc
        · left; rw [hD_deg]; omega
    · intro h12_pos; rw [hD_deg]; exact hres.2.2.2 h12_pos
  · -- (true, false): `D = shiftParam Q₁ 1 - liftParam Q₂`
    have hD : D = shiftParam Q₁ 1 - liftParam Q₂ := by simp [D, shiftOrLift]
    rw [hD]
    have hres := shiftDiff_preserves Q₁ Q₂ 1 (by omega) φ h1_deg h1_phi h12_phi mask
    exact ⟨hres.1, hres.2.1, fun _ => hres.2.2.1 (Or.inr h1_deg), hres.2.2.2⟩
  · -- (true, true): `D = shiftParam (Q₁ - Q₂) 1`
    have hD : D = shiftParam (Q₁ - Q₂) 1 := by simp [D, shiftOrLift, shiftParam_sub]
    rw [hD, degN_shiftParam, compHomParam_shiftParam, natDegree_comp_X_add_C, liftPoly_natDegree]
    refine ⟨h12_phi, ?_, fun h12_nc => ?_, id⟩
    · intro h0
      apply h12_ne rfl
      have hinv := congrArg (fun P => P.comp (Polynomial.X + Polynomial.C (-(MvPolynomial.C (1 : ℤ) * hVar p)))) h0
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.C_comp, Polynomial.zero_comp] at hinv
      have hcancel : Polynomial.X + Polynomial.C (-(MvPolynomial.C (1 : ℤ) * hVar p)) +
          Polynomial.C (MvPolynomial.C (1 : ℤ) * hVar p) = Polynomial.X := by
        rw [add_assoc, ← map_add]; simp
      rw [hcancel, Polynomial.comp_X] at hinv
      exact liftPoly_injective (by simpa using hinv)
    · rcases h12_nc rfl with hpos | hnc
      · left; exact hpos
      · by_cases hdeg0 : degN (Q₁ - Q₂) = 0
        · right
          have hphi0 : (liftPoly (compHomParam φ (Q₁ - Q₂))).natDegree = 0 := by
            rw [liftPoly_natDegree, h12_phi, hdeg0]
          rw [coeff_comp_X_add_C_zero_of_deg_zero _ _ hphi0, liftPoly_coeff,
            partialTotalDeg_liftMv]
          exact hnc
        · left; omega

/-! ### 7. Weight vector and strict drop under a PET step -/

private def weightVec {r p m : ℕ} (D : ℕ) (Q : Fin m → ParamPolyVec r p) : Fin (D + 1) → ℕ :=
  fun d => ((Finset.univ.filter (fun i : Fin m => degN (Q i) = d.val)).image
    (fun i => leadN (Q i))).card

private lemma weightVec_drop {r p m : ℕ} (D : ℕ) (_hm : 1 ≤ m)
    (Q : Fin m → ParamPolyVec r p)
    (hpos : ∀ i, 1 ≤ degN (Q i))
    (hleD : ∀ i, degN (Q i) ≤ D)
    (i_star : Fin m) (hmin : ∀ i, degN (Q i_star) ≤ degN (Q i))
    {m' : ℕ} (Q' : Fin m' → ParamPolyVec r (p + 1))
    (hQ'_sub : ∀ j : Fin m', ∃ (i : Fin m) (α : Bool),
      Q' j = shiftOrLift (Q i) α - liftParam (Q i_star))
    (hQ'_mem : ∀ (i : Fin m) (α : Bool),
      1 ≤ degN (shiftOrLift (Q i) α - liftParam (Q i_star)) →
      ∃ j : Fin m', Q' j = shiftOrLift (Q i) α - liftParam (Q i_star)) :
    RevLexLt D (weightVec D Q') (weightVec D Q) := by
  set d_star := degN (Q i_star)
  have hd_star_pos : 1 ≤ d_star := hpos i_star
  have hd_star_le : d_star ≤ D := hleD i_star
  refine ⟨⟨d_star, by omega⟩, ?_, ?_⟩
  · -- Strict drop at `d_star`
    let S := (Finset.univ.filter (fun i : Fin m => degN (Q i) = d_star)).image (fun i => leadN (Q i))
    let S' := (Finset.univ.filter (fun j : Fin m' => degN (Q' j) = d_star)).image (fun j => leadN (Q' j))
    show S'.card < S.card
    have hmem_star : leadN (Q i_star) ∈ S :=
      Finset.mem_image.mpr ⟨i_star, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hsub : S' ⊆ (S.erase (leadN (Q i_star))).image (fun V => liftMvVec (V - leadN (Q i_star))) := by
      intro W hW
      rcases Finset.mem_image.mp hW with ⟨j, hj, rfl⟩
      have hj_deg : degN (Q' j) = d_star := (Finset.mem_filter.mp hj).2
      rcases hQ'_sub j with ⟨i, α, hQj⟩
      have hge : d_star ≤ degN (Q i) := hmin i
      have hneq_gt : ¬ d_star < degN (Q i) := by
        intro hgt
        have h := degN_sub_eq_of_gt (Q₁ := shiftOrLift (Q i) α) (Q₂ := liftParam (Q i_star))
          (by rw [degN_shiftOrLift, degN_liftParam]; exact hgt)
        rw [hQj, h.1, degN_shiftOrLift] at hj_deg
        omega
      have heq_deg : degN (Q i) = d_star := by omega
      have hlead_ne : leadN (Q i) ≠ leadN (Q i_star) := by
        intro hlead_eq
        have hlt := degN_sub_lt_of_eq_eq (Q₁ := shiftOrLift (Q i) α) (Q₂ := liftParam (Q i_star))
          (by rw [degN_shiftOrLift]; exact hpos i)
          (by rw [degN_shiftOrLift, degN_liftParam]; exact heq_deg)
          (by rw [leadN_shiftOrLift, leadN_liftParam, hlead_eq])
        rw [hQj] at hj_deg
        rw [degN_shiftOrLift, heq_deg] at hlt
        omega
      have hsub_eq := degN_sub_eq_of_eq_ne (Q₁ := shiftOrLift (Q i) α) (Q₂ := liftParam (Q i_star))
        (by rw [degN_shiftOrLift, degN_liftParam]; exact heq_deg)
        (by rw [leadN_shiftOrLift, leadN_liftParam]; exact fun h => hlead_ne (liftMvVec_injective h))
      rw [hQj, hsub_eq.2, leadN_shiftOrLift, leadN_liftParam, ← liftMvVec_sub]
      refine Finset.mem_image.mpr ⟨leadN (Q i), Finset.mem_erase.mpr ⟨hlead_ne, ?_⟩, rfl⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_deg⟩, rfl⟩
    calc S'.card
        ≤ ((S.erase (leadN (Q i_star))).image (fun V => liftMvVec (V - leadN (Q i_star)))).card :=
          Finset.card_le_card hsub
      _ ≤ (S.erase (leadN (Q i_star))).card := Finset.card_image_le
      _ < S.card := Finset.card_erase_lt_of_mem hmem_star
  · -- Equality at all `d' > d_star`
    intro d' hd'
    have hd'_gt : d_star < d'.val := hd'
    let S := (Finset.univ.filter (fun i : Fin m => degN (Q i) = d'.val)).image (fun i => leadN (Q i))
    let S' := (Finset.univ.filter (fun j : Fin m' => degN (Q' j) = d'.val)).image (fun j => leadN (Q' j))
    show S'.card = S.card
    have heq_set : S' = S.image liftMvVec := by
      ext W
      simp only [S', S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj_deg, rfl⟩
        rcases hQ'_sub j with ⟨i, α, hQj⟩
        have hdeg_i : degN (Q i) = d'.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle := degN_sub_le (shiftOrLift (Q i) α) (liftParam (Q i_star))
            rw [degN_shiftOrLift, degN_liftParam] at hle
            rw [hQj] at hj_deg
            omega
          · have h := degN_sub_eq_of_gt (Q₁ := shiftOrLift (Q i) α) (Q₂ := liftParam (Q i_star))
              (by rw [degN_shiftOrLift, degN_liftParam]; omega)
            rw [hQj, h.1, degN_shiftOrLift] at hj_deg
            omega
        have h := degN_sub_eq_of_gt (Q₁ := shiftOrLift (Q i) α) (Q₂ := liftParam (Q i_star))
          (by rw [degN_shiftOrLift, degN_liftParam, hdeg_i]; exact hd'_gt)
        refine ⟨leadN (Q i), ⟨i, hdeg_i, rfl⟩, ?_⟩
        rw [hQj, h.2, leadN_shiftOrLift]
      · rintro ⟨V, ⟨i, hi_deg, rfl⟩, rfl⟩
        have h := degN_sub_eq_of_gt (Q₁ := shiftOrLift (Q i) false) (Q₂ := liftParam (Q i_star))
          (by rw [degN_shiftOrLift, degN_liftParam, hi_deg]; exact hd'_gt)
        have hdeg_pos : 1 ≤ degN (shiftOrLift (Q i) false - liftParam (Q i_star)) := by
          rw [h.1, degN_shiftOrLift, hi_deg]; omega
        rcases hQ'_mem i false hdeg_pos with ⟨j, hQj⟩
        refine ⟨j, ?_, ?_⟩
        · rw [hQj, h.1, degN_shiftOrLift, hi_deg]
        · rw [hQj, h.2, leadN_shiftOrLift]
    rw [heq_set, Finset.card_image_of_injective _ liftMvVec_injective]

/-! ### 8. Elementary analytic inequalities for PET induction -/

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {K : ℕ} (hK : 1 ≤ K) :
    (a + b) ^ K ≤ (2 : ℝ) ^ (K - 1) * (a ^ K + b ^ K) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ K) := convexOn_pow K
  have h := hconv.2 ha hb (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ))
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ)) (by ring)
  simp only [smul_eq_mul] at h
  have h1 : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ K = (a + b) ^ K / (2 : ℝ) ^ K := by
    rw [← mul_add, mul_pow, one_div, inv_pow, div_eq_inv_mul]
  rw [h1] at h
  have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ]
  have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hmul : (a + b) ^ K ≤ (2 : ℝ) ^ K * ((1 / 2 : ℝ) * a ^ K + (1 / 2 : ℝ) * b ^ K) := by
    rwa [div_le_iff₀ h2K, mul_comm] at h
  calc (a + b) ^ K
      ≤ (2 : ℝ) ^ K * ((1 / 2 : ℝ) * a ^ K + (1 / 2 : ℝ) * b ^ K) := hmul
    _ = (2 : ℝ) ^ (K - 1) * (a ^ K + b ^ K) := by rw [hpow]; ring

private lemma avg_pow_le_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hcard : s.card ≤ N) :
    ((N : ℝ)⁻¹ * ∑ i ∈ s, f i) ^ K ≤ (N : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ K := by
  by_cases hs : s.Nonempty
  · have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ K) := convexOn_pow K
    have hj := hconv.map_sum_le (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := f)
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc_pos)])
      (fun i hi => hf i hi)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    rw [mul_pow, inv_pow] at hj
    have h1 : (∑ i ∈ s, f i) ^ K ≤ (s.card : ℝ) ^ (K - 1) * ∑ i ∈ s, (f i) ^ K := by
      have hpow : (s.card : ℝ) ^ K = (s.card : ℝ) ^ (K - 1) * (s.card : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ]
      have hcK : (0 : ℝ) < (s.card : ℝ) ^ K := pow_pos hc_pos K
      have := mul_le_mul_of_nonneg_left hj (le_of_lt hcK)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcK), one_mul] at this
      calc (∑ i ∈ s, f i) ^ K
          ≤ (s.card : ℝ) ^ K * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ K) := this
        _ = (s.card : ℝ) ^ (K - 1) * ∑ i ∈ s, (f i) ^ K := by
            rw [hpow, mul_assoc, mul_inv_cancel_left₀ (ne_of_gt hc_pos)]
    have hcard_le : (s.card : ℝ) ^ (K - 1) ≤ (N : ℝ) ^ (K - 1) :=
      pow_le_pow_left₀ (le_of_lt hc_pos) (Nat.cast_le.mpr hcard) _
    have hsum_nn : 0 ≤ ∑ i ∈ s, (f i) ^ K :=
      Finset.sum_nonneg (fun i hi => pow_nonneg (hf i hi) K)
    rw [mul_pow, inv_pow]
    have hNpow : ((N : ℝ) ^ K)⁻¹ * (N : ℝ) ^ (K - 1) = (N : ℝ)⁻¹ := by
      have hpow : (N : ℝ) ^ K = (N : ℝ) ^ (K - 1) * (N : ℝ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ]
      rw [hpow, mul_inv, mul_comm ((N : ℝ) ^ (K - 1))⁻¹, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hN_pos)), mul_one]
    calc ((N : ℝ) ^ K)⁻¹ * (∑ i ∈ s, f i) ^ K
        ≤ ((N : ℝ) ^ K)⁻¹ * ((s.card : ℝ) ^ (K - 1) * ∑ i ∈ s, (f i) ^ K) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((N : ℝ) ^ K)⁻¹ * ((N : ℝ) ^ (K - 1) * ∑ i ∈ s, (f i) ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hsum_nn) (by positivity)
      _ = (N : ℝ)⁻¹ * ∑ i ∈ s, (f i) ^ K := by rw [← mul_assoc, hNpow]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow (by omega : K ≠ 0)]

private lemma integral_norm_le_sqrt_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℂ} (hgm : Measurable g)
    (hgb : ∀ x, ‖g x‖ ≤ 1) :
    ∫ x, ‖g x‖ ∂μ ≤ Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hint1 : Integrable (fun x => ‖g x‖) μ :=
    Integrable.of_bound hgm.norm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x => by
      simpa using hgb x))
  have hint2 : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    Integrable.of_bound (hgm.norm.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (g x), hgb x]))
  have hsq : (∫ x, ‖g x‖ ∂μ) ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
    have h0 : 0 ≤ ∫ x, (‖g x‖ - ∫ y, ‖g y‖ ∂μ) ^ 2 ∂μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    set c := ∫ y, ‖g y‖ ∂μ
    have hexp : (fun x => (‖g x‖ - c) ^ 2) =
        fun x => (‖g x‖ ^ 2 - (2 * c) * ‖g x‖) + c ^ 2 := by
      ext x; ring
    have hint_sub : Integrable (fun x => ‖g x‖ ^ 2 - (2 * c) * ‖g x‖) μ :=
      hint2.sub (hint1.const_mul _)
    rw [hexp, integral_add hint_sub (integrable_const _),
      integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const] at h0
    simp only [probReal_univ, one_smul] at h0
    change 0 ≤ (∫ x, ‖g x‖ ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h0
    linarith
  have hnn : 0 ≤ ∫ x, ‖g x‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  exact Real.le_sqrt_of_sq_le hsq

private lemma reassoc_appendVec {p M' : ℕ} (y : Fin p → ℤ) (h : Fin (M' + 1) → ℤ)
    (i : Fin ((p + 1) + M')) :
    appendVec y h (Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i) =
      appendVec (Fin.snoc y (h 0)) (Fin.tail h) i := by
  unfold appendVec
  by_cases hi : i.val < p
  · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
        Fin.castAdd (M' + 1) ⟨i.val, hi⟩ := by apply Fin.ext; rfl
    have hrhs : i = Fin.castAdd M' (Fin.castSucc ⟨i.val, hi⟩) := by apply Fin.ext; rfl
    conv_lhs => rw [hlhs, Fin.addCases_left]
    conv_rhs => rw [hrhs, Fin.addCases_left, Fin.snoc_castSucc]
  · by_cases hip : i.val = p
    · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
          Fin.natAdd p (0 : Fin (M' + 1)) := by apply Fin.ext; simp [hip]
      have hrhs : i = Fin.castAdd M' (Fin.last p) := by apply Fin.ext; simp [hip]
      conv_lhs => rw [hlhs, Fin.addCases_right]
      conv_rhs => rw [hrhs, Fin.addCases_left, Fin.snoc_last]
    · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
          Fin.natAdd p (Fin.succ ⟨i.val - (p + 1), by omega⟩) := by
        apply Fin.ext; simp; omega
      have hrhs : i = Fin.natAdd (p + 1) ⟨i.val - (p + 1), by omega⟩ := by
        apply Fin.ext; simp; omega
      conv_lhs => rw [hlhs, Fin.addCases_right]
      conv_rhs => rw [hrhs, Fin.addCases_right]
      rfl

private lemma reassoc_extendMaskTrue {p M' : ℕ} (mask : Fin p → Bool)
    (i : Fin ((p + 1) + M')) :
    extendMaskTrue mask (Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i) =
      extendMaskTrue (Fin.snoc (α := fun _ => Bool) mask true) i := by
  unfold extendMaskTrue
  by_cases hi : i.val < p
  · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
        Fin.castAdd (M' + 1) ⟨i.val, hi⟩ := by apply Fin.ext; rfl
    have hrhs : i = Fin.castAdd M' (Fin.castSucc ⟨i.val, hi⟩) := by apply Fin.ext; rfl
    conv_lhs => rw [hlhs, Fin.addCases_left]
    conv_rhs => rw [hrhs, Fin.addCases_left, Fin.snoc_castSucc]
  · by_cases hip : i.val = p
    · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
          Fin.natAdd p (0 : Fin (M' + 1)) := by apply Fin.ext; simp [hip]
      have hrhs : i = Fin.castAdd M' (Fin.last p) := by apply Fin.ext; simp [hip]
      conv_lhs => rw [hlhs, Fin.addCases_right]
      conv_rhs => rw [hrhs, Fin.addCases_left, Fin.snoc_last]
    · have hlhs : Fin.cast (by omega : (p + 1) + M' = p + (M' + 1)) i =
          Fin.natAdd p (Fin.succ ⟨i.val - (p + 1), by omega⟩) := by
        apply Fin.ext; simp; omega
      have hrhs : i = Fin.natAdd (p + 1) ⟨i.val - (p + 1), by omega⟩ := by
        apply Fin.ext; simp; omega
      conv_lhs => rw [hlhs, Fin.addCases_right]
      conv_rhs => rw [hrhs, Fin.addCases_right]

/-! ### 9. Base case (`max degN = 1`) and Inductive Core -/

/-- Exact Proposition 9 conclusion predicate for a fixed `(Ql, σl, Qo, σo)` and `out`. -/
private def SymPETProp {r p nL nO : ℕ}
    (Ql : Fin nL → ParamPolyVec r p) (σl : Fin nL → ℕ)
    (Qo : Fin nO → ParamPolyVec r p) (σo : Fin nO → ℕ)
    (out : SymPETOutput r p) : Prop :=
  (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
     (T : ZrAction r X μ) (N : ℕ) (_ : 1 ≤ N) (y : Fin p → ℤ)
     (I : Finset ℤ) (_ : IsSubintervalOf N I)
     (fl : X → ℂ) (_ : Measurable fl) (_ : ∀ x, ‖fl x‖ ≤ 1)
     (go : Fin nO → X → ℂ) (_ : ∀ b, Measurable (go b)) (_ : ∀ b x, ‖go b x‖ ≤ 1),
     (∫ x, ‖intervalAvg N I (fun n =>
         (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
         (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ)
       ^ (2 ^ (out.M + out.L - 1))
     ≤ out.C_Q / (N : ℝ) +
       (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
         ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
           ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
             ‖∫ x, boxProd T.act
                 (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                 u
                 (fun z => ∏ η : Fin out.S_card,
                   conjPow (out.tau η)
                     (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                 x ∂μ‖) ∧
  (∀ (φ : (Fin r → ℤ) →+ ℤ),
     (∀ a : Fin nL, (compHomParam φ (Ql a)).natDegree = degN (Ql a)) →
     (∀ a : Fin nL, ∀ b : Fin nO,
       (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b)) →
     (∀ a a' : Fin nL, a ≠ a' →
       (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
       compHomParam φ (Ql a - Ql a') ≠ 0) →
     (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
     (∀ η η' : Fin out.S_card, η ≠ η' → compHomMv φ (out.c η - out.c η') ≠ 0) ∧
     (∀ mask : Fin p → Bool,
       (∀ a a' : Fin nL, a ≠ a' →
         1 ≤ degN (Ql a - Ql a') ∨
         1 ≤ partialTotalDeg mask ((compHomParam φ (Ql a - Ql a')).coeff 0)) →
       ∀ η η' : Fin out.S_card, η ≠ η' →
         1 ≤ partialTotalDeg (extendMaskTrue mask) (compHomMv φ (out.c η - out.c η'))))

private lemma sympet_base_case
    {r p nL nO : ℕ} (hnL : 1 ≤ nL)
    (Ql : Fin nL → ParamPolyVec r p) (σl : Fin nL → ℕ)
    (Qo : Fin nO → ParamPolyVec r p) (σo : Fin nO → ℕ)
    (hI1 : ∀ a : Fin nL, degN (Ql a) = 1)
    (hO1 : ∀ b : Fin nO, degN (Qo b) = 1)
    (hI2 : ∀ a : Fin nL, ∀ b : Fin nO, 1 ≤ degN (Ql a - Qo b))
    (hI3 : ∀ a a' : Fin nL, a ≠ a' → Ql a - Ql a' ≠ 0) :
    ∃ out : SymPETOutput r p, SymPETProp Ql σl Qo σo out := by
  let a0 : Fin nL := ⟨0, hnL⟩
  let w0 : MvPolyVec r p := leadN (Ql a0)
  let allSlopes : Finset (MvPolyVec r p) :=
    (Finset.univ.image (fun a : Fin nL => leadN (Ql a))) ∪
    (Finset.univ.image (fun b : Fin nO => leadN (Qo b)))
  have hw0_mem : w0 ∈ allSlopes :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a0, Finset.mem_univ _, rfl⟩)
  let otherSlopes : Finset (MvPolyVec r p) := allSlopes.erase w0
  let L : ℕ := otherSlopes.card + 1
  have hL : 1 ≤ L := by omega
  let eOther : Fin otherSlopes.card ≃ {V // V ∈ otherSlopes} := otherSlopes.equivFin.symm
  let slopes : Fin L → MvPolyVec r p := fun j =>
    if hj : j.val = 0 then w0 else (eOther ⟨j.val - 1, by omega⟩).1
  have hslopes_zero : slopes ⟨0, hL⟩ = w0 := by simp [slopes]
  have hslopes_ne_w0 : ∀ j : Fin L, j.val ≠ 0 → slopes j ≠ w0 := by
    intro j hj
    simp only [slopes, hj, ↓reduceDIte]
    exact (Finset.mem_erase.mp (eOther ⟨j.val - 1, by omega⟩).2).1
  have hslopes_mem : ∀ j : Fin L, slopes j ∈ allSlopes := by
    intro j
    by_cases hj : j.val = 0
    · simp only [slopes, hj, ↓reduceDIte]; exact hw0_mem
    · simp only [slopes, hj, ↓reduceDIte]
      exact (Finset.mem_erase.mp (eOther ⟨j.val - 1, by omega⟩).2).2
  have hslopes_inj : Function.Injective slopes := by
    intro j₁ j₂ h
    by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
    · ext; omega
    · exfalso
      have hne := hslopes_ne_w0 j₂ h2
      simp only [slopes, h1, ↓reduceDIte] at h
      exact hne h.symm
    · exfalso
      have hne := hslopes_ne_w0 j₁ h1
      simp only [slopes, h2, ↓reduceDIte] at h
      exact hne h
    · simp only [slopes, h1, h2, ↓reduceDIte] at h
      have hsub : eOther ⟨j₁.val - 1, by omega⟩ = eOther ⟨j₂.val - 1, by omega⟩ := Subtype.ext h
      have hidx := eOther.injective hsub
      have hval : j₁.val - 1 = j₂.val - 1 := congrArg Fin.val hidx
      ext; omega
  have hslopes_surj : ∀ V ∈ allSlopes, ∃ j : Fin L, slopes j = V := by
    intro V hV
    by_cases hVw : V = w0
    · exact ⟨⟨0, hL⟩, by rw [hslopes_zero, hVw]⟩
    · have hmem : V ∈ otherSlopes := Finset.mem_erase.mpr ⟨hVw, hV⟩
      let idx := eOther.symm ⟨V, hmem⟩
      refine ⟨⟨idx.val + 1, by omega⟩, ?_⟩
      simp only [slopes, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
      exact congrArg Subtype.val (eOther.apply_symm_apply ⟨V, hmem⟩)
  have hQo_ne_w0 : ∀ b : Fin nO, leadN (Qo b) ≠ w0 := by
    intro b hbeq
    have hlt := degN_sub_lt_of_eq_eq (Q₁ := Ql a0) (Q₂ := Qo b)
      (by rw [hI1]) (by rw [hI1, hO1]) hbeq.symm
    have h1 := hI2 a0 b
    rw [hI1] at hlt
    omega
  -- Target slope-`w0` block `S_fin`
  let S_fin : Finset (Fin nL) := Finset.univ.filter (fun a => leadN (Ql a) = w0)
  have ha0_mem : a0 ∈ S_fin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hS : 1 ≤ S_fin.card := Finset.card_pos.mpr ⟨a0, ha0_mem⟩
  let eS : Fin S_fin.card ≃ {a // a ∈ S_fin} := S_fin.equivFin.symm
  let R : Fin L → MvPolyVec r (p + 0) := fun j =>
    if j.val = 0 then w0 else w0 - slopes j
  let c : Fin S_fin.card → MvPolyVec r (p + 0) := fun η comp =>
    (Ql (eS η).1 comp).coeff 0
  let tau : Fin S_fin.card → ℕ := fun η => σl (eS η).1
  have hR_ne : ∀ j : Fin L, R j ≠ 0 := by
    intro j
    by_cases hj : j.val = 0
    · simp only [R, hj, ↓reduceIte]
      exact leadN_ne_zero_of_degN_pos (by rw [hI1])
    · simp only [R, hj, ↓reduceIte]
      exact sub_ne_zero.mpr (hslopes_ne_w0 j hj).symm
  have hc_ne : ∀ η η' : Fin S_fin.card, η ≠ η' → c η - c η' ≠ 0 := by
    intro η η' hne h0
    have ha_ne : (eS η).1 ≠ (eS η').1 := fun h => hne (eS.injective (Subtype.ext h))
    have hlead1 : leadN (Ql (eS η).1) = w0 := (Finset.mem_filter.mp (eS η).2).2
    have hlead2 : leadN (Ql (eS η').1) = w0 := (Finset.mem_filter.mp (eS η').2).2
    have hdeg0 : degN (Ql (eS η).1 - Ql (eS η').1) = 0 := by
      have hlt := degN_sub_lt_of_eq_eq (Q₁ := Ql (eS η).1) (Q₂ := Ql (eS η').1)
        (by rw [hI1]) (by rw [hI1, hI1]) (hlead1.trans hlead2.symm)
      rw [hI1] at hlt; omega
    apply hI3 (eS η).1 (eS η').1 ha_ne
    funext comp
    have hkc : ((Ql (eS η).1 - Ql (eS η').1) comp).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (hdeg0 ▸ degN_le_iff.mp le_rfl comp)
    have hc0 : ((Ql (eS η).1 - Ql (eS η').1) comp).coeff 0 = 0 := by
      have h0c : c η comp - c η' comp = 0 := congrFun h0 comp
      simpa [c, Pi.sub_apply] using h0c
    rw [Polynomial.eq_C_of_natDegree_eq_zero hkc, hc0, map_zero]
    rfl
  let C_Q : ℝ := (2 : ℝ) ^ (2 ^ L - L - 1)
  let out : SymPETOutput r p :=
    { M := 0, L := L, hL := hL, S_card := S_fin.card, hS := hS,
      tau := tau, R := R, c := c, C_Q := C_Q, hC := by positivity,
      hR_ne := hR_ne, hc_ne := hc_ne }
  refine ⟨out, ?_, ?_⟩
  · -- Analytic bound (19) via Lemma 8(b)
    intro X _ μ _ T N hN y I hI fl hflm hflb go hgom hgob
    let dir : Fin L → Fin r → ℤ := fun j => evalMvPolyVec (slopes j) y
    let g : Fin L → X → ℂ := fun j z =>
      (∏ a ∈ Finset.univ.filter (fun a : Fin nL => leadN (Ql a) = slopes j),
        conjPow (σl a) (fl (T.act (evalMvPolyVec (fun comp => (Ql a comp).coeff 0) y) z))) *
      (∏ b ∈ Finset.univ.filter (fun b : Fin nO => leadN (Qo b) = slopes j),
        conjPow (σo b) (go b (T.act (evalMvPolyVec (fun comp => (Qo b comp).coeff 0) y) z)))
    have hgm : ∀ j, Measurable (g j) := by
      intro j
      apply Measurable.mul
      · exact Finset.measurable_prod _ (fun a _ =>
          measurable_conjPow _ (hflm.comp (T.mp _).measurable))
      · exact Finset.measurable_prod _ (fun b _ =>
          measurable_conjPow _ ((hgom b).comp (T.mp _).measurable))
    have hgb : ∀ j x, ‖g j x‖ ≤ 1 := by
      intro j x
      rw [norm_mul]
      have h1 : ‖∏ a ∈ Finset.univ.filter (fun a : Fin nL => leadN (Ql a) = slopes j),
          conjPow (σl a) (fl (T.act (evalMvPolyVec (fun comp => (Ql a comp).coeff 0) y) x))‖ ≤ 1 :=
        norm_prod_le_one _ _ (fun a _ => by rw [conjPow_norm]; exact hflb _)
      have h2 : ‖∏ b ∈ Finset.univ.filter (fun b : Fin nO => leadN (Qo b) = slopes j),
          conjPow (σo b) (go b (T.act (evalMvPolyVec (fun comp => (Qo b comp).coeff 0) y) x))‖ ≤ 1 :=
        norm_prod_le_one _ _ (fun b _ => by rw [conjPow_norm]; exact hgob b _)
      nlinarith [norm_nonneg (∏ a ∈ Finset.univ.filter (fun a : Fin nL => leadN (Ql a) = slopes j),
          conjPow (σl a) (fl (T.act (evalMvPolyVec (fun comp => (Ql a comp).coeff 0) y) x))),
        norm_nonneg (∏ b ∈ Finset.univ.filter (fun b : Fin nO => leadN (Qo b) = slopes j),
          conjPow (σo b) (go b (T.act (evalMvPolyVec (fun comp => (Qo b comp).coeff 0) y) x)))]
    let w : ℕ → ℂ := fun n => if (n : ℤ) ∈ I then 1 else 0
    have hw : ∀ n, ‖w n‖ ≤ 1 := by intro n; dsimp [w]; split_ifs <;> simp
    have hprod_eq : ∀ x (n : ℤ),
        (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
        (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))) =
        ∏ j : Fin L, g j (T.act (n • dir j) x) := by
      intro x n
      simp only [g, Finset.prod_mul_distrib]
      congr 1
      · -- Target product fibered by `j : Fin L`
        have hfib : ∀ a : Fin nL, ∃! j : Fin L, leadN (Ql a) = slopes j := by
          intro a
          rcases hslopes_surj (leadN (Ql a))
            (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)) with ⟨j, hj⟩
          exact ⟨j, hj.symm, fun j' hj' => hslopes_inj (hj'.symm.trans hj.symm)⟩
        rw [← Finset.prod_fiberwise_of_maps_to
          (g := fun a => Classical.choose (hfib a))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hset : Finset.univ.filter (fun a : Fin nL => Classical.choose (hfib a) = j) =
            Finset.univ.filter (fun a : Fin nL => leadN (Ql a) = slopes j) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro rfl; exact (Classical.choose_spec (hfib a)).1
          · intro h; exact ((Classical.choose_spec (hfib a)).2 j h).symm
        rw [hset]
        refine Finset.prod_congr rfl (fun a ha => ?_)
        have hsl : leadN (Ql a) = slopes j := (Finset.mem_filter.mp ha).2
        rw [evalParamPolyVec_of_degN_one (hI1 a), hsl, add_comm, T.act_add]
      · -- Other product fibered by `j : Fin L`
        have hfib : ∀ b : Fin nO, ∃! j : Fin L, leadN (Qo b) = slopes j := by
          intro b
          rcases hslopes_surj (leadN (Qo b))
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)) with ⟨j, hj⟩
          exact ⟨j, hj.symm, fun j' hj' => hslopes_inj (hj'.symm.trans hj.symm)⟩
        rw [← Finset.prod_fiberwise_of_maps_to
          (g := fun b => Classical.choose (hfib b))
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hset : Finset.univ.filter (fun b : Fin nO => Classical.choose (hfib b) = j) =
            Finset.univ.filter (fun b : Fin nO => leadN (Qo b) = slopes j) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro rfl; exact (Classical.choose_spec (hfib b)).1
          · intro h; exact ((Classical.choose_spec (hfib b)).2 j h).symm
        rw [hset]
        refine Finset.prod_congr rfl (fun b hb => ?_)
        have hsl : leadN (Qo b) = slopes j := (Finset.mem_filter.mp hb).2
        rw [evalParamPolyVec_of_degN_one (hO1 b), hsl, add_comm, T.act_add]
    have happ0 : appendVec y Fin.elim0 = y := by
      funext i
      have hi : i = Fin.castAdd 0 i := by apply Fin.ext; rfl
      conv_lhs => rw [hi]
      exact Fin.addCases_left i
    have hg0_eq : g ⟨0, hL⟩ = fun z =>
        ∏ η : Fin out.S_card, conjPow (out.tau η)
          (fl (T.act (evalMvPolyVec (out.c η) (appendVec y Fin.elim0)) z)) := by
      ext z
      dsimp only [g, out]
      rw [hslopes_zero]
      have hempty : Finset.univ.filter (fun b : Fin nO => leadN (Qo b) = w0) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact hQo_ne_w0 b
      rw [hempty, Finset.prod_empty, mul_one]
      symm
      refine Finset.prod_bij (fun (η : Fin S_fin.card) _ => (eS η).1)
        (fun η _ => (eS η).2)
        (fun η₁ _ η₂ _ h => eS.injective (Subtype.ext h))
        (fun a ha => ⟨eS.symm ⟨a, ha⟩, Finset.mem_univ _, by simp⟩)
        (fun η _ => ?_)
      rw [happ0]
    have hlin := lemma_8_b_linbox hL T dir g hgm hgb N hN w hw
    have havg_eq : ∀ x, intervalAvg N I (fun n =>
        (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
        (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x)))) =
        weightedAvg N w (fun n => ∏ j : Fin L, g j (T.act (n • dir j) x)) := by
      intro x
      rw [intervalAvg_eq_weightedAvg hI]
      unfold weightedAvg
      congr 1
      refine Finset.sum_congr rfl (fun n _ => ?_)
      dsimp only [w]
      rw [hprod_eq]
    simp_rw [havg_eq]
    have hdir_eq : (fun a : Fin L => if a.val = 0 then dir ⟨0, hL⟩ else dir ⟨0, hL⟩ - dir a) =
        (fun j : Fin L => evalMvPolyVec (out.R j) (appendVec y Fin.elim0)) := by
      funext j
      rw [happ0]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte, dir, out, R, hslopes_zero]
      · simp only [hj, ↓reduceIte, dir, out, R, hslopes_zero, evalMvPolyVec_sub]
    change (∫ x, ‖weightedAvg N w (fun n => ∏ a : Fin L, g a (T.act (n • dir a) x))‖ ^ 2 ∂μ)
        ^ (2 ^ (L - 1))
      ≤ ((2 : ℝ) ^ (2 ^ L - L - 1) / (N : ℝ) ^ L) *
          ∑ u ∈ Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∫ x, boxProd T.act
              (fun a : Fin L => if a.val = 0 then dir ⟨0, hL⟩ else dir ⟨0, hL⟩ - dir a)
              u (g ⟨0, hL⟩) x ∂μ‖ at hlin
    rw [hdir_eq, hg0_eq] at hlin
    have hpi0 : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) =
        {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
    have hC_nn : 0 ≤ out.C_Q / (N : ℝ) := by
      have hC := out.hC
      positivity
    calc (∫ x, ‖weightedAvg N w (fun n => ∏ j : Fin L, g j (T.act (n • dir j) x))‖ ^ 2 ∂μ)
            ^ (2 ^ (out.M + out.L - 1))
        ≤ (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
            ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ‖∫ x, boxProd T.act
                  (fun j => evalMvPolyVec (out.R j) (appendVec y Fin.elim0))
                  u
                  (fun z => ∏ η : Fin out.S_card,
                    conjPow (out.tau η)
                      (fl (T.act (evalMvPolyVec (out.c η) (appendVec y Fin.elim0)) z)))
                  x ∂μ‖ := by
          simpa [out, C_Q] using hlin
      _ = (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                    u
                    (fun z => ∏ η : Fin out.S_card,
                      conjPow (out.tau η)
                        (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                    x ∂μ‖ := by
          change _ = (out.C_Q / (N : ℝ) ^ (0 + out.L)) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin 0 => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)), _
          rw [hpi0, Finset.sum_singleton]
      _ ≤ out.C_Q / (N : ℝ) + _ := le_add_of_nonneg_left hC_nn
  · -- Degree-preservation (P1)-(P3) and nonconstancy in base case
    intro φ hP1 hP2 hP3
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hj : j.val = 0
      · simp only [out, R, hj, ↓reduceIte]
        exact compHomMv_leadN_ne_of_natDegree_eq φ (Ql a0) (by rw [hI1]) (hP1 a0)
      · simp only [out, R, hj, ↓reduceIte]
        have hmem := hslopes_mem j
        simp only [allSlopes, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨a, ha⟩ | ⟨b, hb⟩
        · have hne_a : a0 ≠ a := by
            intro heq; subst heq; exact hslopes_ne_w0 j hj ha.symm
          have hsub := degN_sub_eq_of_eq_ne (Q₁ := Ql a0) (Q₂ := Ql a)
            (by rw [hI1, hI1]) (by rw [ha]; exact (hslopes_ne_w0 j hj).symm)
          rw [← ha]
          have hlead := compHomMv_leadN_ne_of_natDegree_eq φ (Ql a0 - Ql a)
            (by rw [hsub.1, hI1]) (hP3 a0 a hne_a).1
          rwa [hsub.2] at hlead
        · have hsub := degN_sub_eq_of_eq_ne (Q₁ := Ql a0) (Q₂ := Qo b)
            (by rw [hI1, hO1]) (by rw [hb]; exact (hslopes_ne_w0 j hj).symm)
          rw [← hb]
          have hlead := compHomMv_leadN_ne_of_natDegree_eq φ (Ql a0 - Qo b)
            (by rw [hsub.1, hI1]) (hP2 a0 b)
          rwa [hsub.2] at hlead
    · intro η η' hne
      have ha_ne : (eS η).1 ≠ (eS η').1 := fun h => hne (eS.injective (Subtype.ext h))
      have hlead1 : leadN (Ql (eS η).1) = w0 := (Finset.mem_filter.mp (eS η).2).2
      have hlead2 : leadN (Ql (eS η').1) = w0 := (Finset.mem_filter.mp (eS η').2).2
      have hdeg0 : degN (Ql (eS η).1 - Ql (eS η').1) = 0 := by
        have hlt := degN_sub_lt_of_eq_eq (Q₁ := Ql (eS η).1) (Q₂ := Ql (eS η').1)
          (by rw [hI1]) (by rw [hI1, hI1]) (hlead1.trans hlead2.symm)
        rw [hI1] at hlt; omega
      have hphi_deg0 : (compHomParam φ (Ql (eS η).1 - Ql (eS η').1)).natDegree = 0 := by
        rw [(hP3 _ _ ha_ne).1, hdeg0]
      have hne0 := (hP3 _ _ ha_ne).2
      have hcoeff0 : (compHomParam φ (Ql (eS η).1 - Ql (eS η').1)).coeff 0 ≠ 0 := by
        intro h0
        apply hne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hphi_deg0, h0, map_zero]
      rw [compHomParam_coeff] at hcoeff0
      have hvec : (fun comp => ((Ql (eS η).1 - Ql (eS η').1) comp).coeff 0) = out.c η - out.c η' := by
        funext comp; simp [out, c, Pi.sub_apply]
      rwa [hvec] at hcoeff0
    · intro mask hnc η η' hne
      have ha_ne : (eS η).1 ≠ (eS η').1 := fun h => hne (eS.injective (Subtype.ext h))
      have hlead1 : leadN (Ql (eS η).1) = w0 := (Finset.mem_filter.mp (eS η).2).2
      have hlead2 : leadN (Ql (eS η').1) = w0 := (Finset.mem_filter.mp (eS η').2).2
      have hdeg0 : degN (Ql (eS η).1 - Ql (eS η').1) = 0 := by
        have hlt := degN_sub_lt_of_eq_eq (Q₁ := Ql (eS η).1) (Q₂ := Ql (eS η').1)
          (by rw [hI1]) (by rw [hI1, hI1]) (hlead1.trans hlead2.symm)
        rw [hI1] at hlt; omega
      rcases hnc (eS η).1 (eS η').1 ha_ne with hpos | hpart
      · omega
      · have hmask : extendMaskTrue (M := 0) mask = mask := by
          funext i
          have hi : i = Fin.castAdd 0 i := by apply Fin.ext; rfl
          conv_lhs => rw [hi]
          exact Fin.addCases_left i
        have hvec : (fun comp => ((Ql (eS η).1 - Ql (eS η').1) comp).coeff 0) = out.c η - out.c η' := by
          funext comp; simp [out, c, Pi.sub_apply]
        change 1 ≤ partialTotalDeg (extendMaskTrue (M := 0) mask) (compHomMv φ (out.c η - out.c η'))
        rw [hmask, ← hvec, ← compHomParam_coeff]
        exact hpart

private lemma sympet_induct {r D : ℕ} :
    ∀ (w : (Fin (D + 1) → ℕ) × (Fin (D + 1) → ℕ))
      {p nL nO : ℕ} (_hnL : 1 ≤ nL)
      (Ql : Fin nL → ParamPolyVec r p) (σl : Fin nL → ℕ)
      (Qo : Fin nO → ParamPolyVec r p) (σo : Fin nO → ℕ),
      (∀ a, 1 ≤ degN (Ql a)) →
      (∀ b, 1 ≤ degN (Qo b)) →
      (∀ a, degN (Ql a) ≤ D) →
      (∀ b, degN (Qo b) ≤ D) →
      (∀ a b, 1 ≤ degN (Ql a - Qo b)) →
      (∀ a a', a ≠ a' → Ql a - Ql a' ≠ 0) →
      w = (weightVec D Qo, weightVec D Ql) →
      ∃ out : SymPETOutput r p, SymPETProp Ql σl Qo σo out := by
  intro w
  induction w using WellFounded.induction (WellFounded.prod_lex (revLexLt_wf D) (revLexLt_wf D)) with
  | h w ih =>
    intro p nL nO hnL Ql σl Qo σo hI1 hOpos hLleD hOleD hI2 hI3 hw
    by_cases hbase : (∀ a : Fin nL, degN (Ql a) = 1) ∧ (∀ b : Fin nO, degN (Qo b) = 1)
    · exact sympet_base_case hnL Ql σl Qo σo hbase.1 hbase.2 hI2 hI3
    · -- Inductive step: choose pivot `Q_star` (Case 1: `0 < nO`; Case 2: `nO = 0`)
      have hpivot : ∃ Q_star : ParamPolyVec r p,
          (∃ b_star : Fin nO, Q_star = Qo b_star ∧ ∀ b, degN (Qo b_star) ≤ degN (Qo b)) ∨
          (nO = 0 ∧ ∃ a_star : Fin nL, Q_star = Ql a_star ∧ ∀ a, degN (Ql a_star) ≤ degN (Ql a)) := by
        by_cases hnO : 0 < nO
        · rcases Finset.exists_min_image Finset.univ (fun b : Fin nO => degN (Qo b))
            ⟨⟨0, hnO⟩, Finset.mem_univ _⟩ with ⟨b_star, _, hmin⟩
          exact ⟨Qo b_star, Or.inl ⟨b_star, rfl, fun b => hmin b (Finset.mem_univ b)⟩⟩
        · have hnO0 : nO = 0 := by omega
          rcases Finset.exists_min_image Finset.univ (fun a : Fin nL => degN (Ql a))
            ⟨⟨0, hnL⟩, Finset.mem_univ _⟩ with ⟨a_star, _, hmin⟩
          exact ⟨Ql a_star, Or.inr ⟨hnO0, a_star, rfl, fun a => hmin a (Finset.mem_univ a)⟩⟩
      rcases hpivot with ⟨Q_star, hpiv⟩
      have hQstar_leD : degN Q_star ≤ D := by
        rcases hpiv with ⟨b_star, rfl, _⟩ | ⟨_, a_star, rfl, _⟩
        · exact hOleD b_star
        · exact hLleD a_star
      -- Doubled candidate families
      let candL : Fin nL × Bool → ParamPolyVec r (p + 1) :=
        fun q => shiftOrLift (Ql q.1) q.2 - liftParam Q_star
      let candSigL : Fin nL × Bool → ℕ :=
        fun q => if q.2 then σl q.1 else σl q.1 + 1
      let candO : Fin nO × Bool → ParamPolyVec r (p + 1) :=
        fun q => shiftOrLift (Qo q.1) q.2 - liftParam Q_star
      let candSigO : Fin nO × Bool → ℕ :=
        fun q => if q.2 then σo q.1 else σo q.1 + 1
      let survL : Finset (Fin nL × Bool) := Finset.univ.filter (fun q => 1 ≤ degN (candL q))
      let survO : Finset (Fin nO × Bool) := Finset.univ.filter (fun q => 1 ≤ degN (candO q))
      let eL : Fin survL.card ≃ {q // q ∈ survL} := survL.equivFin.symm
      let eO : Fin survO.card ≃ {q // q ∈ survO} := survO.equivFin.symm
      let Ql' : Fin survL.card → ParamPolyVec r (p + 1) := fun a => candL (eL a).1
      let σl' : Fin survL.card → ℕ := fun a => candSigL (eL a).1
      let Qo' : Fin survO.card → ParamPolyVec r (p + 1) := fun b => candO (eO b).1
      let σo' : Fin survO.card → ℕ := fun b => candSigO (eO b).1
      have hI1' : ∀ a : Fin survL.card, 1 ≤ degN (Ql' a) := fun a =>
        (Finset.mem_filter.mp (eL a).2).2
      have hOpos' : ∀ b : Fin survO.card, 1 ≤ degN (Qo' b) := fun b =>
        (Finset.mem_filter.mp (eO b).2).2
      have hLleD' : ∀ a : Fin survL.card, degN (Ql' a) ≤ D := by
        intro a
        calc degN (Ql' a) ≤ max (degN (shiftOrLift (Ql (eL a).1.1) (eL a).1.2))
              (degN (liftParam Q_star)) := degN_sub_le _ _
          _ ≤ D := by
            rw [degN_shiftOrLift, degN_liftParam]
            exact max_le (hLleD _) hQstar_leD
      have hOleD' : ∀ b : Fin survO.card, degN (Qo' b) ≤ D := by
        intro b
        calc degN (Qo' b) ≤ max (degN (shiftOrLift (Qo (eO b).1.1) (eO b).1.2))
              (degN (liftParam Q_star)) := degN_sub_le _ _
          _ ≤ D := by
            rw [degN_shiftOrLift, degN_liftParam]
            exact max_le (hOleD _) hQstar_leD
      -- Preservation of `(P1)-(P3)` and nonconstancy for ANY `φ` satisfying `(P1)-(P3)` on `(Ql, Qo)`
      have hPres : ∀ (φ : (Fin r → ℤ) →+ ℤ),
          (∀ a : Fin nL, (compHomParam φ (Ql a)).natDegree = degN (Ql a)) →
          (∀ a : Fin nL, ∀ b : Fin nO,
            (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b)) →
          (∀ a a' : Fin nL, a ≠ a' →
            (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
            compHomParam φ (Ql a - Ql a') ≠ 0) →
          (∀ a : Fin survL.card, (compHomParam φ (Ql' a)).natDegree = degN (Ql' a)) ∧
          (∀ a : Fin survL.card, ∀ b : Fin survO.card,
            1 ≤ degN (Ql' a - Qo' b) ∧
            (compHomParam φ (Ql' a - Qo' b)).natDegree = degN (Ql' a - Qo' b)) ∧
          (∀ a a' : Fin survL.card, a ≠ a' →
            (compHomParam φ (Ql' a - Ql' a')).natDegree = degN (Ql' a - Ql' a') ∧
            compHomParam φ (Ql' a - Ql' a') ≠ 0) ∧
          (∀ mask : Fin p → Bool,
            (∀ a a' : Fin nL, a ≠ a' →
              1 ≤ degN (Ql a - Ql a') ∨
              1 ≤ partialTotalDeg mask ((compHomParam φ (Ql a - Ql a')).coeff 0)) →
            ∀ a a' : Fin survL.card, a ≠ a' →
              1 ≤ degN (Ql' a - Ql' a') ∨
              1 ≤ partialTotalDeg (Fin.snoc mask true)
                ((compHomParam φ (Ql' a - Ql' a')).coeff 0)) := by
        intro φ hP1 hP2 hP3
        have hdiff_star : ∀ a : Fin nL,
            (compHomParam φ (Ql a - Q_star)).natDegree = degN (Ql a - Q_star) := by
          intro a
          rcases hpiv with ⟨b_star, rfl, _⟩ | ⟨_, a_star, rfl, _⟩
          · exact hP2 a b_star
          · by_cases ha : a = a_star
            · subst ha; simp [compHomParam_zero, degN_zero]
            · exact (hP3 a a_star ha).1
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- (P1')
          intro a
          rcases hqa : (eL a).1 with ⟨ia, α⟩
          have hQl'a : Ql' a = shiftOrLift (Ql ia) α - liftParam Q_star := by
            simp [Ql', candL, hqa]
          rw [hQl'a]
          cases α
          · simp only [shiftOrLift, Bool.false_eq_true, ↓reduceIte, ← liftParam_sub,
              compHomParam_liftParam, liftPoly_natDegree, degN_liftParam]
            exact hdiff_star ia
          · simp only [shiftOrLift, ↓reduceIte]
            exact (shiftDiff_preserves (Ql ia) Q_star 1 (by omega) φ (hI1 ia) (hP1 ia)
              (hdiff_star ia) (fun _ => false)).1
        · -- (P2') + (I2')
          intro a b
          rcases hqa : (eL a).1 with ⟨ia, α⟩
          rcases hqb : (eO b).1 with ⟨ib, β⟩
          have hsub : Ql' a - Qo' b = shiftOrLift (Ql ia) α - shiftOrLift (Qo ib) β := by
            simp [Ql', Qo', candL, candO, hqa, hqb]
          rw [hsub]
          have hne0 : compHomParam φ (Ql ia - Qo ib) ≠ 0 := by
            intro h0
            have hd := hP2 ia ib
            rw [h0, Polynomial.natDegree_zero] at hd
            have := hI2 ia ib; omega
          have hres := shiftPair_preserves (Ql ia) (Qo ib) α β φ (hI1 ia) (hP1 ia) (hP2 ia ib)
            (fun _ => hne0) (fun _ => false)
          exact ⟨hres.2.2.2 (hI2 ia ib), hres.1⟩
        · -- (P3')
          intro a a' hne
          have hqne : (eL a).1 ≠ (eL a').1 := fun h => hne (eL.injective (Subtype.ext h))
          rcases hqa : (eL a).1 with ⟨ia, α⟩
          rcases hqa' : (eL a').1 with ⟨ia', β⟩
          rw [hqa, hqa'] at hqne
          have hsub : Ql' a - Ql' a' = shiftOrLift (Ql ia) α - shiftOrLift (Ql ia') β := by
            simp [Ql', candL, hqa, hqa']
          rw [hsub]
          have h12_phi : (compHomParam φ (Ql ia - Ql ia')).natDegree = degN (Ql ia - Ql ia') := by
            by_cases hia : ia = ia'
            · subst hia; simp [compHomParam_zero, degN_zero]
            · exact (hP3 ia ia' hia).1
          have h12_ne : α = β → compHomParam φ (Ql ia - Ql ia') ≠ 0 := by
            intro hαβ
            have hia : ia ≠ ia' := by
              intro h; apply hqne; exact Prod.ext h hαβ
            exact (hP3 ia ia' hia).2
          have hres := shiftPair_preserves (Ql ia) (Ql ia') α β φ (hI1 ia) (hP1 ia) h12_phi
            h12_ne (fun _ => false)
          exact ⟨hres.1, hres.2.1⟩
        · -- Nonconstancy
          intro mask hnc a a' hne
          have hqne : (eL a).1 ≠ (eL a').1 := fun h => hne (eL.injective (Subtype.ext h))
          rcases hqa : (eL a).1 with ⟨ia, α⟩
          rcases hqa' : (eL a').1 with ⟨ia', β⟩
          rw [hqa, hqa'] at hqne
          have hsub : Ql' a - Ql' a' = shiftOrLift (Ql ia) α - shiftOrLift (Ql ia') β := by
            simp [Ql', candL, hqa, hqa']
          rw [hsub]
          have h12_phi : (compHomParam φ (Ql ia - Ql ia')).natDegree = degN (Ql ia - Ql ia') := by
            by_cases hia : ia = ia'
            · subst hia; simp [compHomParam_zero, degN_zero]
            · exact (hP3 ia ia' hia).1
          have h12_ne : α = β → compHomParam φ (Ql ia - Ql ia') ≠ 0 := by
            intro hαβ
            have hia : ia ≠ ia' := fun h => hqne (Prod.ext h hαβ)
            exact (hP3 ia ia' hia).2
          have h12_nc : α = β → 1 ≤ degN (Ql ia - Ql ia') ∨
              1 ≤ partialTotalDeg mask ((compHomParam φ (Ql ia - Ql ia')).coeff 0) := by
            intro hαβ
            have hia : ia ≠ ia' := fun h => hqne (Prod.ext h hαβ)
            exact hnc ia ia' hia
          exact (shiftPair_preserves (Ql ia) (Ql ia') α β φ (hI1 ia) (hP1 ia) h12_phi
            h12_ne mask).2.2.1 h12_nc
      -- Derive `(I2')`, `(I3')`, and `1 ≤ survL.card` using `exists_phi_of_I1_I3`
      rcases exists_phi_of_I1_I3 Ql Qo hI1 hI2 hI3 with ⟨φ0, hφ0_1, hφ0_2, hφ0_3⟩
      have hPres0 := hPres φ0 hφ0_1 hφ0_2 hφ0_3
      have hI2' : ∀ a b, 1 ≤ degN (Ql' a - Qo' b) := fun a b => (hPres0.2.1 a b).1
      have hI3' : ∀ a a', a ≠ a' → Ql' a - Ql' a' ≠ 0 := by
        intro a a' hne h0
        apply (hPres0.2.2.1 a a' hne).2
        rw [h0]
        simp [compHomParam]
      have hnL' : 1 ≤ survL.card := by
        rcases hpiv with ⟨b_star, hQeq, _⟩ | ⟨hnO0, a_star, hQeq, hmin⟩
        · have hmem : (⟨0, hnL⟩, false) ∈ survL := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [candL, shiftOrLift, Bool.false_eq_true, ↓reduceIte, ← liftParam_sub,
              degN_liftParam, hQeq]
            exact hI2 ⟨0, hnL⟩ b_star
          exact Finset.card_pos.mpr ⟨_, hmem⟩
        · have hex_ge2 : ∃ a_max : Fin nL, 2 ≤ degN (Ql a_max) := by
            by_contra h
            push Not at h
            apply hbase
            refine ⟨fun a => by have := hI1 a; have := h a; omega,
              fun b => Fin.elim0 (hnO0 ▸ b)⟩
          rcases hex_ge2 with ⟨a_max, ha_max⟩
          by_cases hlt : degN (Ql a_star) < degN (Ql a_max)
          · have hmem : (a_max, false) ∈ survL := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [candL, shiftOrLift, Bool.false_eq_true, ↓reduceIte, ← liftParam_sub,
                degN_liftParam, hQeq]
              have hgt := degN_sub_eq_of_gt hlt
              rw [hgt.1]; omega
            exact Finset.card_pos.mpr ⟨_, hmem⟩
          · have heq_star : degN (Ql a_star) = degN (Ql a_max) :=
              le_antisymm (hmin a_max) (not_lt.mp hlt)
            have hmem : (a_star, true) ∈ survL := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [candL, shiftOrLift, ↓reduceIte, hQeq]
              have hlead_ne : compHomMv φ0 (leadN (Ql a_star)) ≠ 0 :=
                compHomMv_leadN_ne_of_natDegree_eq φ0 (Ql a_star) (hI1 a_star) (hφ0_1 a_star)
              set d := degN (Ql a_star)
              have hd2 : 2 ≤ d := by omega
              have hcoeff : (compHomParam φ0 (shiftParam (Ql a_star) 1 - liftParam (Ql a_star))).coeff
                  (d - 1) = MvPolynomial.C ((d : ℤ) * 1) * hVar p *
                    liftMv (compHomMv φ0 (leadN (Ql a_star))) := by
                rw [compHomParam_sub, compHomParam_shiftParam, compHomParam_liftParam]
                have hdeq : (liftPoly (compHomParam φ0 (Ql a_star))).natDegree = d := by
                  rw [liftPoly_natDegree, hφ0_1 a_star]
                have hpr := coeff_comp_X_add_C_sub_pred (liftPoly (compHomParam φ0 (Ql a_star)))
                  (MvPolynomial.C (1 : ℤ) * hVar p) (by omega)
                rw [hdeq] at hpr
                rw [hpr, liftPoly_coeff, compHomParam_coeff]
                change (d : MvPolynomial (Fin (p + 1)) ℤ) * (MvPolynomial.C 1 * hVar p) *
                  liftMv (compHomMv φ0 (leadN (Ql a_star))) = _
                rw [show (d : MvPolynomial (Fin (p + 1)) ℤ) = MvPolynomial.C (d : ℤ) by simp]
                rw [map_mul]; ring
              have hne_coeff : (compHomParam φ0 (shiftParam (Ql a_star) 1 -
                  liftParam (Ql a_star))).coeff (d - 1) ≠ 0 := by
                rw [hcoeff]
                have hfr := fresh_h_ne_zero_and_deg ((d : ℤ) * 1) (by omega)
                  (compHomMv φ0 (leadN (Ql a_star))) 0 hlead_ne (fun _ => false)
                simpa using hfr.1
              have hge : d - 1 ≤ (compHomParam φ0 (shiftParam (Ql a_star) 1 -
                  liftParam (Ql a_star))).natDegree :=
                Polynomial.le_natDegree_of_ne_zero hne_coeff
              have hle := degN_natDegree_compHomParam_le φ0
                (shiftParam (Ql a_star) 1 - liftParam (Ql a_star))
              omega
            exact Finset.card_pos.mpr ⟨_, hmem⟩
      -- Strict weight-vector drop
      have hdrop : Prod.Lex (RevLexLt D) (RevLexLt D)
          (weightVec D Qo', weightVec D Ql') w := by
        rw [hw]
        rcases hpiv with ⟨b_star, hQeq, hmin⟩ | ⟨hnO0, a_star, hQeq, hmin⟩
        · have hnO_pos : 1 ≤ nO := Nat.lt_of_le_of_lt (Nat.zero_le b_star.val) b_star.isLt
          refine Prod.Lex.left _ _ (weightVec_drop D hnO_pos Qo hOpos hOleD b_star hmin Qo' ?_ ?_)
          · intro j
            exact ⟨(eO j).1.1, (eO j).1.2, by simp [Qo', candO, hQeq]⟩
          · intro i α hdeg
            have hmem : (i, α) ∈ survO := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [candO, hQeq] using hdeg⟩
            refine ⟨eO.symm ⟨(i, α), hmem⟩, ?_⟩
            simp [Qo', candO, hQeq]
        · have hOeq : weightVec D Qo' = weightVec D Qo := by
            funext d
            have hnO'0 : survO.card = 0 := by
              have : IsEmpty (Fin nO × Bool) := ⟨fun q => Fin.elim0 (hnO0 ▸ q.1)⟩
              simp [Finset.eq_empty_of_isEmpty survO]
            have h1 : ∀ j : Fin survO.card, False := fun j => absurd j.isLt (by omega)
            have h2 : ∀ b : Fin nO, False := fun b => absurd b.isLt (by omega)
            have hs1 : (Finset.univ.filter (fun j : Fin survO.card => degN (Qo' j) = d.val)) = ∅ :=
              Finset.eq_empty_of_forall_notMem (fun j _ => h1 j)
            have hs2 : (Finset.univ.filter (fun b : Fin nO => degN (Qo b) = d.val)) = ∅ :=
              Finset.eq_empty_of_forall_notMem (fun b _ => h2 b)
            simp [weightVec, hs1, hs2]
          rw [hOeq]
          refine Prod.Lex.right _ (weightVec_drop D hnL Ql hI1 hLleD a_star hmin Ql' ?_ ?_)
          · intro j
            exact ⟨(eL j).1.1, (eL j).1.2, by simp [Ql', candL, hQeq]⟩
          · intro i α hdeg
            have hmem : (i, α) ∈ survL := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa [candL, hQeq] using hdeg⟩
            refine ⟨eL.symm ⟨(i, α), hmem⟩, ?_⟩
            simp [Ql', candL, hQeq]
      -- Invoke induction hypothesis on `(Ql', σl', Qo', σo')`
      rcases ih _ hdrop hnL' Ql' σl' Qo' σo' hI1' hOpos' hLleD' hOleD' hI2' hI3' rfl with
        ⟨out', hout'_ineq, hout'_deg⟩
      -- Assemble `out : SymPETOutput r p` with `M := out'.M + 1`
      let reassoc : Fin ((p + 1) + out'.M) ≃ Fin (p + (out'.M + 1)) :=
        finCongr (by omega)
      let renVec : MvPolyVec r ((p + 1) + out'.M) → MvPolyVec r (p + (out'.M + 1)) :=
        fun V comp => MvPolynomial.rename reassoc (V comp)
      have hren_inj : Function.Injective renVec := by
        intro V₁ V₂ h
        funext comp
        exact MvPolynomial.rename_injective reassoc reassoc.injective (congrFun h comp)
      have hren_zero : renVec 0 = 0 := by funext comp; simp [renVec]
      have hren_sub : ∀ V₁ V₂, renVec (V₁ - V₂) = renVec V₁ - renVec V₂ := by
        intro V₁ V₂; funext comp; simp [renVec, Pi.sub_apply]
      have hren_compHom : ∀ (φ : (Fin r → ℤ) →+ ℤ) V,
          compHomMv φ (renVec V) = MvPolynomial.rename reassoc (compHomMv φ V) := by
        intro φ V
        simp [compHomMv, renVec, map_sum, map_mul]
      have hren_eval : ∀ V (y : Fin p → ℤ) (h : Fin (out'.M + 1) → ℤ),
          evalMvPolyVec (renVec V) (appendVec y h) =
            evalMvPolyVec V (appendVec (Fin.snoc y (h 0)) (Fin.tail h)) := by
        intro V y h
        funext comp
        simp only [evalMvPolyVec, renVec, MvPolynomial.eval_rename]
        have hcomp : appendVec y h ∘ reassoc = appendVec (Fin.snoc y (h 0)) (Fin.tail h) :=
          funext (fun i => reassoc_appendVec y h i)
        rw [hcomp]
      let K : ℕ := 2 ^ (out'.M + out'.L - 1)
      have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
      let C_Q : ℝ := (2 : ℝ) ^ (K - 1) * (8 : ℝ) ^ K + (2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K * out'.C_Q
      have hC_Q : 0 < C_Q := by
        have hC' := out'.hC
        positivity
      let out : SymPETOutput r p :=
        { M := out'.M + 1
          L := out'.L
          hL := out'.hL
          S_card := out'.S_card
          hS := out'.hS
          tau := out'.tau
          R := fun j => renVec (out'.R j)
          c := fun η => renVec (out'.c η)
          C_Q := C_Q
          hC := hC_Q
          hR_ne := fun j h0 => out'.hR_ne j (hren_inj (h0.trans hren_zero.symm))
          hc_ne := fun η η' hne h0 =>
            out'.hc_ne η η' hne (hren_inj (by rw [hren_sub, h0, hren_zero])) }
      refine ⟨out, ?_, ?_⟩
      · -- Analytic inequality (19) via Lemma 8(a) + Cauchy-Schwarz + Jensen + IH
        intro X _ μ _ T N hN y I hI fl hflm hflb go hgom hgob
        let F : ℤ → X → ℂ := fun n x =>
          (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
          (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x)))
        have hFm : ∀ n, Measurable (F n) := fun n =>
          (Finset.measurable_prod _ (fun a _ =>
            measurable_conjPow _ (hflm.comp (T.mp _).measurable))).mul
          (Finset.measurable_prod _ (fun b _ =>
            measurable_conjPow _ ((hgom b).comp (T.mp _).measurable)))
        have hFb : ∀ n x, ‖F n x‖ ≤ 1 := by
          intro n x
          rw [norm_mul]
          have h1 := norm_prod_le_one Finset.univ
            (fun a : Fin nL => conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x)))
            (fun a _ => by rw [conjPow_norm]; exact hflb _)
          have h2 := norm_prod_le_one Finset.univ
            (fun b : Fin nO => conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x)))
            (fun b _ => by rw [conjPow_norm]; exact hgob b _)
          nlinarith [norm_nonneg (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))),
            norm_nonneg (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x)))]
        let F' : ℤ → ℤ → X → ℂ := fun h₀ n x =>
          (∏ a : Fin survL.card, conjPow (σl' a)
            (fl (T.act (evalParamPolyVec (Ql' a) n (Fin.snoc y h₀)) x))) *
          (∏ b : Fin survO.card, conjPow (σo' b)
            (go (eO b).1.1 (T.act (evalParamPolyVec (Qo' b) n (Fin.snoc y h₀)) x)))
        let J : ℤ → ℝ := fun h₀ =>
          ∫ x, ‖intervalAvg N (I.filter (fun n => n + h₀ ∈ I)) (fun n => F' h₀ n x)‖ ^ 2 ∂μ
        have hJ_nn : ∀ h₀, 0 ≤ J h₀ := fun h₀ => integral_nonneg (fun _ => sq_nonneg _)
        -- Step 1: Bound each `h₀`-correlation term in Lemma 8(a) by `Real.sqrt (J h₀)`
        have hcorr_le : ∀ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
            ‖(N : ℂ)⁻¹ * ∑ n ∈ I.filter (fun n => n + h₀ ∈ I),
              ∫ x, F (n + h₀) x * starRingEnd ℂ (F n x) ∂μ‖ ≤ Real.sqrt (J h₀) := by
          intro h₀ _
          let Ih := I.filter (fun n => n + h₀ ∈ I)
          -- Factor out degree-0 dropped terms `D(x)` independent of `n`
          let dropL : Finset (Fin nL × Bool) := Finset.univ.filter (fun q => ¬ 1 ≤ degN (candL q))
          let dropO : Finset (Fin nO × Bool) := Finset.univ.filter (fun q => ¬ 1 ≤ degN (candO q))
          let Dfac : X → ℂ := fun x =>
            (∏ q ∈ dropL, conjPow (candSigL q)
              (fl (T.act (evalMvPolyVec (fun c => (candL q c).coeff 0) (Fin.snoc y h₀)) x))) *
            (∏ q ∈ dropO, conjPow (candSigO q)
              (go q.1 (T.act (evalMvPolyVec (fun c => (candO q c).coeff 0) (Fin.snoc y h₀)) x)))
          have hDfac_m : Measurable Dfac :=
            (Finset.measurable_prod _ (fun q _ =>
              measurable_conjPow _ (hflm.comp (T.mp _).measurable))).mul
            (Finset.measurable_prod _ (fun q _ =>
              measurable_conjPow _ ((hgom q.1).comp (T.mp _).measurable)))
          have hDfac_b : ∀ x, ‖Dfac x‖ ≤ 1 := by
            intro x
            rw [norm_mul]
            have h1 := norm_prod_le_one dropL
              (fun q => conjPow (candSigL q)
                (fl (T.act (evalMvPolyVec (fun c => (candL q c).coeff 0) (Fin.snoc y h₀)) x)))
              (fun q _ => by rw [conjPow_norm]; exact hflb _)
            have h2 := norm_prod_le_one dropO
              (fun q => conjPow (candSigO q)
                (go q.1 (T.act (evalMvPolyVec (fun c => (candO q c).coeff 0) (Fin.snoc y h₀)) x)))
              (fun q _ => by rw [conjPow_norm]; exact hgob q.1 _)
            nlinarith [norm_nonneg (∏ q ∈ dropL, conjPow (candSigL q)
                (fl (T.act (evalMvPolyVec (fun c => (candL q c).coeff 0) (Fin.snoc y h₀)) x))),
              norm_nonneg (∏ q ∈ dropO, conjPow (candSigO q)
                (go q.1 (T.act (evalMvPolyVec (fun c => (candO q c).coeff 0) (Fin.snoc y h₀)) x)))]
          have hshift_int : ∀ n : ℤ,
              ∫ x, F (n + h₀) x * starRingEnd ℂ (F n x) ∂μ =
                ∫ x, Dfac x * F' h₀ n x ∂μ := by
            intro n
            let v := -(evalParamPolyVec Q_star n y)
            let ev : X ≃ᵐ X :=
              { toFun := T.act v
                invFun := T.act (-v)
                left_inv := fun x => by rw [← T.act_add, neg_add_cancel, T.act_zero]
                right_inv := fun x => by rw [← T.act_add, add_neg_cancel, T.act_zero]
                measurable_toFun := (T.mp v).measurable
                measurable_invFun := (T.mp (-v)).measurable }
            rw [← (T.mp v).integral_comp' (f := ev) (g := fun x => F (n + h₀) x * starRingEnd ℂ (F n x))]
            refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
            -- Pointwise product identity after shifting `x ↦ T.act (-Q_star(n; y)) x`
            have hact_candL : ∀ a : Fin nL, ∀ α : Bool,
                T.act (evalParamPolyVec (Ql a) (if α then n + h₀ else n) y) (T.act v x) =
                  T.act (evalParamPolyVec (candL (a, α)) n (Fin.snoc y h₀)) x := by
              intro a α
              rw [← T.act_add]
              congr 1
              dsimp only [candL, v]
              rw [evalParamPolyVec_sub, evalParamPolyVec_shiftOrLift, evalParamPolyVec_liftParam,
                sub_eq_add_neg]
            have hact_candO : ∀ b : Fin nO, ∀ β : Bool,
                T.act (evalParamPolyVec (Qo b) (if β then n + h₀ else n) y) (T.act v x) =
                  T.act (evalParamPolyVec (candO (b, β)) n (Fin.snoc y h₀)) x := by
              intro b β
              rw [← T.act_add]
              congr 1
              dsimp only [candO, v]
              rw [evalParamPolyVec_sub, evalParamPolyVec_shiftOrLift, evalParamPolyVec_liftParam,
                sub_eq_add_neg]
            have hprodL :
                (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) (n + h₀) y) (T.act v x)))) *
                starRingEnd ℂ (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) (T.act v x)))) =
                (∏ q ∈ dropL, conjPow (candSigL q)
                  (fl (T.act (evalMvPolyVec (fun c => (candL q c).coeff 0) (Fin.snoc y h₀)) x))) *
                (∏ a : Fin survL.card, conjPow (σl' a)
                  (fl (T.act (evalParamPolyVec (Ql' a) n (Fin.snoc y h₀)) x))) := by
              rw [map_prod]
              have hpair :
                  (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) (n + h₀) y) (T.act v x)))) *
                  (∏ a : Fin nL, starRingEnd ℂ (conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) (T.act v x))))) =
                  ∏ q : Fin nL × Bool, conjPow (candSigL q)
                    (fl (T.act (evalParamPolyVec (candL q) n (Fin.snoc y h₀)) x)) := by
                rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl (fun a _ => ?_)
                rw [Fintype.prod_bool]
                simp only [candSigL, ↓reduceIte, Bool.false_eq_true, conjPow_star]
                rw [← hact_candL a true, ← hact_candL a false]
                simp
              rw [hpair, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
                (p := fun q : Fin nL × Bool => 1 ≤ degN (candL q))]
              rw [mul_comm]
              congr 1
              · refine Finset.prod_congr rfl (fun q hq => ?_)
                have h0 : degN (candL q) = 0 := by
                  have := (Finset.mem_filter.mp hq).2; omega
                rw [evalParamPolyVec_of_degN_zero h0]
              · symm
                exact Finset.prod_bij (fun (a : Fin survL.card) _ => (eL a).1)
                  (fun a _ => (eL a).2)
                  (fun a₁ _ a₂ _ h => eL.injective (Subtype.ext h))
                  (fun q hq => ⟨eL.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩)
                  (fun _ _ => rfl)
            have hprodO :
                (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) (n + h₀) y) (T.act v x)))) *
                starRingEnd ℂ (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) (T.act v x)))) =
                (∏ q ∈ dropO, conjPow (candSigO q)
                  (go q.1 (T.act (evalMvPolyVec (fun c => (candO q c).coeff 0) (Fin.snoc y h₀)) x))) *
                (∏ b : Fin survO.card, conjPow (σo' b)
                  (go (eO b).1.1 (T.act (evalParamPolyVec (Qo' b) n (Fin.snoc y h₀)) x))) := by
              rw [map_prod]
              have hpair :
                  (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) (n + h₀) y) (T.act v x)))) *
                  (∏ b : Fin nO, starRingEnd ℂ (conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) (T.act v x))))) =
                  ∏ q : Fin nO × Bool, conjPow (candSigO q)
                    (go q.1 (T.act (evalParamPolyVec (candO q) n (Fin.snoc y h₀)) x)) := by
                rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl (fun b _ => ?_)
                rw [Fintype.prod_bool]
                simp only [candSigO, ↓reduceIte, Bool.false_eq_true, conjPow_star]
                rw [← hact_candO b true, ← hact_candO b false]
                simp
              rw [hpair, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
                (p := fun q : Fin nO × Bool => 1 ≤ degN (candO q))]
              rw [mul_comm]
              congr 1
              · refine Finset.prod_congr rfl (fun q hq => ?_)
                have h0 : degN (candO q) = 0 := by
                  have := (Finset.mem_filter.mp hq).2; omega
                rw [evalParamPolyVec_of_degN_zero h0]
              · symm
                exact Finset.prod_bij (fun (b : Fin survO.card) _ => (eO b).1)
                  (fun b _ => (eO b).2)
                  (fun b₁ _ b₂ _ h => eO.injective (Subtype.ext h))
                  (fun q hq => ⟨eO.symm ⟨q, hq⟩, Finset.mem_univ _, by simp⟩)
                  (fun _ _ => rfl)
            change F (n + h₀) (T.act v x) * starRingEnd ℂ (F n (T.act v x)) = Dfac x * F' h₀ n x
            dsimp only [F, Dfac, F']
            rw [map_mul]
            calc (∏ a, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) (n + h₀) y) (T.act v x)))) *
                  (∏ b, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) (n + h₀) y) (T.act v x)))) *
                  (starRingEnd ℂ (∏ a, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) (T.act v x)))) *
                   starRingEnd ℂ (∏ b, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) (T.act v x)))))
                = ((∏ a, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) (n + h₀) y) (T.act v x)))) *
                    starRingEnd ℂ (∏ a, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) (T.act v x))))) *
                  ((∏ b, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) (n + h₀) y) (T.act v x)))) *
                    starRingEnd ℂ (∏ b, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) (T.act v x))))) := by ring
              _ = ((∏ q ∈ dropL, conjPow (candSigL q)
                      (fl (T.act (evalMvPolyVec (fun c => (candL q c).coeff 0) (Fin.snoc y h₀)) x))) *
                    (∏ a : Fin survL.card, conjPow (σl' a)
                      (fl (T.act (evalParamPolyVec (Ql' a) n (Fin.snoc y h₀)) x)))) *
                  ((∏ q ∈ dropO, conjPow (candSigO q)
                      (go q.1 (T.act (evalMvPolyVec (fun c => (candO q c).coeff 0) (Fin.snoc y h₀)) x))) *
                    (∏ b : Fin survO.card, conjPow (σo' b)
                      (go (eO b).1.1 (T.act (evalParamPolyVec (Qo' b) n (Fin.snoc y h₀)) x)))) := by
                    rw [hprodL, hprodO]
              _ = _ := by ring
          have hF'm : ∀ n, Measurable (F' h₀ n) := fun n =>
            (Finset.measurable_prod _ (fun a _ =>
              measurable_conjPow _ (hflm.comp (T.mp _).measurable))).mul
            (Finset.measurable_prod _ (fun b _ =>
              measurable_conjPow _ ((hgom (eO b).1.1).comp (T.mp _).measurable)))
          have hF'b : ∀ n x, ‖F' h₀ n x‖ ≤ 1 := by
            intro n x
            rw [norm_mul]
            have h1 := norm_prod_le_one Finset.univ
              (fun a : Fin survL.card => conjPow (σl' a)
                (fl (T.act (evalParamPolyVec (Ql' a) n (Fin.snoc y h₀)) x)))
              (fun a _ => by rw [conjPow_norm]; exact hflb _)
            have h2 := norm_prod_le_one Finset.univ
              (fun b : Fin survO.card => conjPow (σo' b)
                (go (eO b).1.1 (T.act (evalParamPolyVec (Qo' b) n (Fin.snoc y h₀)) x)))
              (fun b _ => by rw [conjPow_norm]; exact hgob _ _)
            nlinarith [norm_nonneg (∏ a : Fin survL.card, conjPow (σl' a)
                (fl (T.act (evalParamPolyVec (Ql' a) n (Fin.snoc y h₀)) x))),
              norm_nonneg (∏ b : Fin survO.card, conjPow (σo' b)
                (go (eO b).1.1 (T.act (evalParamPolyVec (Qo' b) n (Fin.snoc y h₀)) x)))]
          have hint_term : ∀ n, Integrable (fun x => Dfac x * F' h₀ n x) μ := fun n =>
            Integrable.of_bound (hDfac_m.mul (hF'm n)).aestronglyMeasurable 1
              (Filter.Eventually.of_forall (fun x => by
                rw [norm_mul]
                nlinarith [norm_nonneg (Dfac x), norm_nonneg (F' h₀ n x), hDfac_b x, hF'b n x]))
          have havg_m : Measurable (fun x => intervalAvg N Ih (fun n => F' h₀ n x)) := by
            unfold intervalAvg
            exact measurable_const.mul (Finset.measurable_sum Ih (fun n _ => hF'm n))
          have havg_b : ∀ x, ‖intervalAvg N Ih (fun n => F' h₀ n x)‖ ≤ 1 := by
            intro x
            unfold intervalAvg
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hcard : Ih.card ≤ N := by
              have hsub : Ih ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := fun n hn =>
                Finset.mem_Icc.mpr (hI.1 n (Finset.mem_filter.mp hn).1)
              calc Ih.card ≤ (Finset.Icc (1 : ℤ) (N : ℤ)).card := Finset.card_le_card hsub
                _ = N := by simp [Int.card_Icc]
            have hsum_le : ‖∑ n ∈ Ih, F' h₀ n x‖ ≤ (N : ℝ) := by
              calc ‖∑ n ∈ Ih, F' h₀ n x‖ ≤ ∑ n ∈ Ih, ‖F' h₀ n x‖ := norm_sum_le _ _
                _ ≤ ∑ _n ∈ Ih, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hF'b n x)
                _ = (Ih.card : ℝ) := by simp
                _ ≤ (N : ℝ) := Nat.cast_le.mpr hcard
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            rw [inv_mul_le_iff₀ hN_pos, mul_one]
            exact hsum_le
          have hint_sum : ∀ (s : Finset ℤ),
              Integrable (fun x => ∑ k ∈ s, Dfac x * F' h₀ k x) μ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert k s hk ih =>
              have heq : (fun x => ∑ j ∈ insert k s, Dfac x * F' h₀ j x) =
                  fun x => Dfac x * F' h₀ k x + ∑ j ∈ s, Dfac x * F' h₀ j x := by
                funext x; exact Finset.sum_insert hk
              rw [heq]
              exact (hint_term k).add ih
          have hsum_int : ∀ (s : Finset ℤ),
              ∑ n ∈ s, ∫ x, Dfac x * F' h₀ n x ∂μ =
                ∫ x, ∑ n ∈ s, Dfac x * F' h₀ n x ∂μ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert n s hn ih =>
              rw [Finset.sum_insert hn, ih, ← integral_add (hint_term n) (hint_sum s)]
              refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
              dsimp only
              rw [Finset.sum_insert hn]
          have hswap : (N : ℂ)⁻¹ * ∑ n ∈ Ih, ∫ x, F (n + h₀) x * starRingEnd ℂ (F n x) ∂μ =
              ∫ x, Dfac x * intervalAvg N Ih (fun n => F' h₀ n x) ∂μ := by
            simp_rw [hshift_int]
            rw [hsum_int Ih, ← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
            dsimp only [intervalAvg]
            rw [← Finset.mul_sum]; ring
          rw [hswap]
          calc ‖∫ x, Dfac x * intervalAvg N Ih (fun n => F' h₀ n x) ∂μ‖
              ≤ ∫ x, ‖Dfac x * intervalAvg N Ih (fun n => F' h₀ n x)‖ ∂μ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ x, ‖intervalAvg N Ih (fun n => F' h₀ n x)‖ ∂μ := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
                  (Integrable.of_bound havg_m.norm.aestronglyMeasurable 1
                    (Filter.Eventually.of_forall (fun x => by simpa using havg_b x)))
                  (Filter.Eventually.of_forall (fun x => ?_))
                dsimp only
                rw [norm_mul]
                exact mul_le_of_le_one_left (norm_nonneg _) (hDfac_b x)
            _ ≤ Real.sqrt (J h₀) := integral_norm_le_sqrt_integral_sq havg_m havg_b
        -- Step 2: Apply Lemma 8(a) and square (`eq:petstep`)
        have hvdc := lemma_8_a_vdc (μ := μ) N hN I hI F hFm hFb
        set A := ∫ x, ‖intervalAvg N I (fun n => F n x)‖ ^ 2 ∂μ
        have hA_nn : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hA_le : A ≤ 2 / (N : ℝ) + (4 / (N : ℝ)) *
            ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀) := by
          refine le_trans hvdc (add_le_add le_rfl ?_)
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcorr_le) (by positivity)
        have hcard_Icc : (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card ≤ N := by
          rw [Int.card_Icc]; omega
        have hcs_sum : ((N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 ≤
            (N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀ := by
          have h := avg_pow_le_sum_pow (Finset.Icc (1 : ℤ) ((N : ℤ) - 1))
            (fun h₀ => Real.sqrt (J h₀)) (fun _ _ => Real.sqrt_nonneg _) hN (by omega : 1 ≤ 2) hcard_Icc
          refine le_trans h (le_of_eq ?_)
          congr 1
          refine Finset.sum_congr rfl (fun h₀ _ => Real.sq_sqrt (hJ_nn h₀))
        have hA_sq : A ^ 2 ≤ 8 / (N : ℝ) ^ 2 +
            (32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀ := by
          have h1 : A ^ 2 ≤ (2 / (N : ℝ) +
              (4 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 :=
            pow_le_pow_left₀ hA_nn hA_le 2
          have h2 : (2 / (N : ℝ) +
              (4 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 ≤
              2 * (2 / (N : ℝ)) ^ 2 + 2 * ((4 / (N : ℝ)) *
                ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 := by
            have hadd := add_pow_le_two_pow_mul (a := 2 / (N : ℝ))
              (b := (4 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀))
              (by positivity)
              (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)))
              (K := 2) (by omega)
            simpa [mul_add] using hadd
          have h3 : 2 * ((4 / (N : ℝ)) *
              ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 ≤
              (32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀ := by
            have hrew : 2 * ((4 / (N : ℝ)) *
                ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 =
                32 * ((N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 := by
              rw [div_eq_mul_inv]; ring
            rw [hrew, div_eq_mul_inv, mul_assoc]
            exact mul_le_mul_of_nonneg_left hcs_sum (by positivity)
          calc A ^ 2 ≤ 2 * (2 / (N : ℝ)) ^ 2 + 2 * ((4 / (N : ℝ)) *
                ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), Real.sqrt (J h₀)) ^ 2 := le_trans h1 h2
            _ ≤ 8 / (N : ℝ) ^ 2 + (32 / (N : ℝ)) *
                ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀ := by
              have h8 : 2 * (2 / (N : ℝ)) ^ 2 = 8 / (N : ℝ) ^ 2 := by ring
              linarith
        -- Step 3: Raise to power `K = 2 ^ (out'.M + out'.L - 1)` and apply IH to each `J h₀`
        have hexp : 2 ^ (out.M + out.L - 1) = 2 * K := by
          change 2 ^ (out'.M + 1 + out'.L - 1) = 2 * 2 ^ (out'.M + out'.L - 1)
          have hL1 := out'.hL
          have heq : out'.M + 1 + out'.L - 1 = (out'.M + out'.L - 1) + 1 := by omega
          rw [heq, pow_succ, mul_comm]
        have hJK : ∀ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
            (J h₀) ^ K ≤ out'.C_Q / (N : ℝ) +
              (out'.C_Q / (N : ℝ) ^ (out'.M + out'.L)) *
                ∑ h' ∈ Fintype.piFinset (fun _ : Fin out'.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                  ∑ u ∈ Fintype.piFinset (fun _ : Fin out'.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                    ‖∫ x, boxProd T.act
                        (fun j => evalMvPolyVec (out'.R j) (appendVec (Fin.snoc y h₀) h'))
                        u
                        (fun z => ∏ η : Fin out'.S_card,
                          conjPow (out'.tau η)
                            (fl (T.act (evalMvPolyVec (out'.c η) (appendVec (Fin.snoc y h₀) h')) z)))
                        x ∂μ‖ := by
          intro h₀ _
          exact hout'_ineq X μ T N hN (Fin.snoc y h₀) (I.filter (fun n => n + h₀ ∈ I))
            (isSubintervalOf_filter_shift hI h₀) fl hflm hflb
            (fun b => go (eO b).1.1) (fun b => hgom _) (fun b => hgob _)
        have hstep1 : A ^ (2 * K) ≤ (2 : ℝ) ^ (K - 1) * (8 / (N : ℝ) ^ 2) ^ K +
            (2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K *
              ((N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (J h₀) ^ K) := by
          rw [pow_mul]
          have h1 := pow_le_pow_left₀ (sq_nonneg A) hA_sq K
          have h2 := add_pow_le_two_pow_mul (a := 8 / (N : ℝ) ^ 2)
            (b := (32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀)
            (by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg (fun h₀ _ => hJ_nn h₀)))
            hK_pos
          have h3 : ((32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀) ^ K ≤
              (32 : ℝ) ^ K * ((N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (J h₀) ^ K) := by
            have hrew : (32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀ =
                32 * ((N : ℝ)⁻¹ * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀) := by
              rw [div_eq_mul_inv, mul_assoc]
            rw [hrew, mul_pow]
            exact mul_le_mul_of_nonneg_left
              (avg_pow_le_sum_pow _ J (fun h₀ _ => hJ_nn h₀) hN hK_pos hcard_Icc) (by positivity)
          calc (A ^ 2) ^ K
              ≤ (2 : ℝ) ^ (K - 1) * ((8 / (N : ℝ) ^ 2) ^ K +
                  ((32 / (N : ℝ)) * ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), J h₀) ^ K) :=
                le_trans h1 h2
            _ ≤ (2 : ℝ) ^ (K - 1) * ((8 / (N : ℝ) ^ 2) ^ K +
                  (32 : ℝ) ^ K * ((N : ℝ)⁻¹ *
                    ∑ h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (J h₀) ^ K)) := by
                exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h3) (by positivity)
            _ = _ := by ring
        have h8_le : (8 / (N : ℝ) ^ 2) ^ K ≤ (8 : ℝ) ^ K / (N : ℝ) := by
          rw [div_pow, ← pow_mul]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
          have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ (2 * K) := by
            calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ (2 * K) := pow_le_pow_right₀ hN1 (by omega)
          exact div_le_div_of_nonneg_left (by positivity) hN_pos hpow_ge
        have havg_C' : (N : ℝ)⁻¹ *
            ∑ _h₀ ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), out'.C_Q / (N : ℝ) ≤
              out'.C_Q / (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hC' := out'.hC
          have hle : ((Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card : ℝ) ≤ (N : ℝ) :=
            Nat.cast_le.mpr hcard_Icc
          have h1 : (N : ℝ)⁻¹ * ((Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card : ℝ) ≤ 1 := by
            rw [inv_mul_le_iff₀ hN_pos, mul_one]; exact hle
          calc (N : ℝ)⁻¹ * (((Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card : ℝ) * (out'.C_Q / (N : ℝ)))
              = ((N : ℝ)⁻¹ * ((Finset.Icc (1 : ℤ) ((N : ℤ) - 1)).card : ℝ)) * (out'.C_Q / (N : ℝ)) := by ring
            _ ≤ 1 * (out'.C_Q / (N : ℝ)) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = out'.C_Q / (N : ℝ) := one_mul _
        -- Recombine `∑ h₀, ∑ h'` into `∑ h : Fin (out'.M + 1) → ℤ`
        let S_h := Finset.Icc (1 : ℤ) ((N : ℤ) - 1)
        let eCons : (ℤ × (Fin out'.M → ℤ)) ≃ (Fin (out'.M + 1) → ℤ) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun h => (h 0, Fin.tail h)
            left_inv := fun ⟨h₀, h'⟩ => by ext <;> simp
            right_inv := fun h => by simp }
        have hsum_combine :
            ∑ h₀ ∈ S_h, ∑ h' ∈ Fintype.piFinset (fun _ : Fin out'.M => S_h),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out'.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun j => evalMvPolyVec (out'.R j) (appendVec (Fin.snoc y h₀) h'))
                    u
                    (fun z => ∏ η : Fin out'.S_card,
                      conjPow (out'.tau η)
                        (fl (T.act (evalMvPolyVec (out'.c η) (appendVec (Fin.snoc y h₀) h')) z)))
                    x ∂μ‖ =
            ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                    u
                    (fun z => ∏ η : Fin out.S_card,
                      conjPow (out.tau η)
                        (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                    x ∂μ‖ := by
          rw [← Finset.sum_product']
          refine Finset.sum_equiv eCons ?_ ?_
          · intro ⟨h₀, h'⟩
            simp only [Finset.mem_product, Fintype.mem_piFinset, eCons, Equiv.coe_fn_mk]
            constructor
            · rintro ⟨hh₀, hh'⟩ i
              refine Fin.cases ?_ ?_ i
              · simpa using hh₀
              · intro j; simpa using hh' j
            · intro hall
              exact ⟨by simpa using hall 0, fun j => by simpa using hall j.succ⟩
          · intro ⟨h₀, h'⟩ _
            refine Finset.sum_congr rfl (fun u _ => ?_)
            congr 2
            ext x
            congr 1
            · ext j comp
              have h1 := congrFun (hren_eval (out'.R j) y (Fin.cons h₀ h')) comp
              simpa [out, eCons] using h1.symm
            · ext z
              refine Finset.prod_congr rfl (fun η _ => ?_)
              have h1 := hren_eval (out'.c η) y (Fin.cons h₀ h')
              have h2 : evalMvPolyVec (out'.c η) (appendVec (Fin.snoc y h₀) h') =
                  evalMvPolyVec (out.c η) (appendVec y (eCons (h₀, h'))) := by
                simpa [out, eCons] using h1.symm
              rw [h2]
        have hsum_nn : 0 ≤ ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
            ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ‖∫ x, boxProd T.act
                  (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                  u
                  (fun z => ∏ η : Fin out.S_card,
                    conjPow (out.tau η)
                      (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                  x ∂μ‖ :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
        have hstep2 : (N : ℝ)⁻¹ * ∑ h₀ ∈ S_h, (J h₀) ^ K ≤
            out'.C_Q / (N : ℝ) +
              (out'.C_Q / (N : ℝ) ^ (out.M + out.L)) *
                ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
                  ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                    ‖∫ x, boxProd T.act
                        (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                        u
                        (fun z => ∏ η : Fin out.S_card,
                          conjPow (out.tau η)
                            (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                        x ∂μ‖ := by
          have hsub := Finset.sum_le_sum hJK
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_combine] at hsub
          have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)
          rw [mul_add] at hmul
          refine le_trans hmul (add_le_add havg_C' (le_of_eq ?_))
          have hpow : (N : ℝ) ^ (out.M + out.L) = (N : ℝ) * (N : ℝ) ^ (out'.M + out'.L) := by
            change (N : ℝ) ^ (out'.M + 1 + out'.L) = _
            have : out'.M + 1 + out'.L = (out'.M + out'.L) + 1 := by omega
            rw [this, pow_succ, mul_comm]
          rw [hpow]
          field_simp [ne_of_gt hN_pos]
        rw [hexp]
        have hcoeff_le : (2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K * out'.C_Q ≤ C_Q := by
          dsimp [C_Q]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (K - 1) * (8 : ℝ) ^ K := by positivity
          linarith
        calc A ^ (2 * K)
            ≤ (2 : ℝ) ^ (K - 1) * (8 / (N : ℝ) ^ 2) ^ K +
                (2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K * ((N : ℝ)⁻¹ * ∑ h₀ ∈ S_h, (J h₀) ^ K) := hstep1
          _ ≤ (2 : ℝ) ^ (K - 1) * ((8 : ℝ) ^ K / (N : ℝ)) +
                (2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K *
                  (out'.C_Q / (N : ℝ) +
                    (out'.C_Q / (N : ℝ) ^ (out.M + out.L)) *
                      ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
                        ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                          ‖∫ x, boxProd T.act
                              (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                              u
                              (fun z => ∏ η : Fin out.S_card,
                                conjPow (out.tau η)
                                  (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                              x ∂μ‖) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left h8_le (by positivity))
                (mul_le_mul_of_nonneg_left hstep2 (by positivity))
          _ = C_Q / (N : ℝ) +
                (((2 : ℝ) ^ (K - 1) * (32 : ℝ) ^ K * out'.C_Q) / (N : ℝ) ^ (out.M + out.L)) *
                  ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
                    ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                      ‖∫ x, boxProd T.act
                          (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                          u
                          (fun z => ∏ η : Fin out.S_card,
                            conjPow (out.tau η)
                              (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                          x ∂μ‖ := by
              dsimp [C_Q]; ring
          _ ≤ C_Q / (N : ℝ) +
                (C_Q / (N : ℝ) ^ (out.M + out.L)) *
                  ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => S_h),
                    ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                      ‖∫ x, boxProd T.act
                          (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                          u
                          (fun z => ∏ η : Fin out.S_card,
                            conjPow (out.tau η)
                              (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                          x ∂μ‖ := by
              refine add_le_add le_rfl ?_
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hcoeff_le (by positivity)) hsum_nn
      · -- Degree-preservation `(P1)-(P3)` and nonconstancy via `hPres` + `hout'_deg`
        intro φ hP1 hP2 hP3
        have hPr := hPres φ hP1 hP2 hP3
        have hIH := hout'_deg φ hPr.1 (fun a b => (hPr.2.1 a b).2) hPr.2.2.1
        refine ⟨?_, ?_, ?_⟩
        · intro j h0
          apply hIH.1 j
          rw [show out.R j = renVec (out'.R j) from rfl, hren_compHom] at h0
          exact MvPolynomial.rename_injective reassoc reassoc.injective (by simpa using h0)
        · intro η η' hne h0
          apply hIH.2.1 η η' hne
          rw [show out.c η - out.c η' = renVec (out'.c η - out'.c η') from (hren_sub _ _).symm,
            hren_compHom] at h0
          exact MvPolynomial.rename_injective reassoc reassoc.injective (by simpa using h0)
        · intro mask hnc η η' hne
          have h1 := hIH.2.2 (Fin.snoc mask true) (hPr.2.2.2 mask hnc) η η' hne
          have hcomp : compHomMv φ (out.c η - out.c η') =
              MvPolynomial.rename reassoc (compHomMv φ (out'.c η - out'.c η')) := by
            rw [show out.c η - out.c η' = renVec (out'.c η - out'.c η') from (hren_sub _ _).symm,
              hren_compHom]
          rw [hcomp, partialTotalDeg_rename_equiv]
          have hmask_eq : extendMaskTrue mask ∘ reassoc = extendMaskTrue (Fin.snoc mask true) := by
            ext i
            exact reassoc_extendMaskTrue mask i
          rw [hmask_eq]
          exact h1

end Helpers

/-- Proposition 9 (`prop:sympet`): Symbolic finite-scale PET peeling and degree-preservation. -/
theorem proposition_9_sympet
    {r p : ℕ} (_hr : 1 ≤ r)
    {nL nO : ℕ} (hnL : 1 ≤ nL)
    (Ql : Fin nL → ParamPolyVec r p) (σl : Fin nL → ℕ)
    (Qo : Fin nO → ParamPolyVec r p) (σo : Fin nO → ℕ)
    (hI1 : ∀ a : Fin nL, 1 ≤ degN (Ql a))
    (hI2 : ∀ a : Fin nL, ∀ b : Fin nO, 1 ≤ degN (Ql a - Qo b))
    (hI3 : ∀ a a' : Fin nL, a ≠ a' → Ql a - Ql a' ≠ 0) :
    ∃ out : SymPETOutput r p,
      -- (19) Finite-scale quantitative PET-box inequality
      (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
         (T : ZrAction r X μ) (N : ℕ) (_ : 1 ≤ N) (y : Fin p → ℤ)
         (I : Finset ℤ) (_ : IsSubintervalOf N I)
         (fl : X → ℂ) (_ : Measurable fl) (_ : ∀ x, ‖fl x‖ ≤ 1)
         (go : Fin nO → X → ℂ) (_ : ∀ b, Measurable (go b)) (_ : ∀ b x, ‖go b x‖ ≤ 1),
         (∫ x, ‖intervalAvg N I (fun n =>
             (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
             (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ)
           ^ (2 ^ (out.M + out.L - 1))
         ≤ out.C_Q / (N : ℝ) +
           (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
             ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
               ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                 ‖∫ x, boxProd T.act
                     (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                     u
                     (fun z => ∏ η : Fin out.S_card,
                       conjPow (out.tau η)
                         (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                     x ∂μ‖) ∧
      -- Degree-preservation invariant (P1)-(P3) and y = (y^(0), y^(1)) nonconstancy invariant
      (∀ (φ : (Fin r → ℤ) →+ ℤ),
         (∀ a : Fin nL, (compHomParam φ (Ql a)).natDegree = degN (Ql a)) →
         (∀ a : Fin nL, ∀ b : Fin nO,
           (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b)) →
         (∀ a a' : Fin nL, a ≠ a' →
           (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
           compHomParam φ (Ql a - Ql a') ≠ 0) →
         (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
         (∀ η η' : Fin out.S_card, η ≠ η' → compHomMv φ (out.c η - out.c η') ≠ 0) ∧
         (∀ mask : Fin p → Bool,
           (∀ a a' : Fin nL, a ≠ a' →
             1 ≤ degN (Ql a - Ql a') ∨
             1 ≤ partialTotalDeg mask ((compHomParam φ (Ql a - Ql a')).coeff 0)) →
           ∀ η η' : Fin out.S_card, η ≠ η' →
             1 ≤ partialTotalDeg (extendMaskTrue mask) (compHomMv φ (out.c η - out.c η')))) := by
  let posO : Finset (Fin nO) := Finset.univ.filter (fun b => 1 ≤ degN (Qo b))
  let ePosO : Fin posO.card ≃ {b // b ∈ posO} := posO.equivFin.symm
  let Qo' : Fin posO.card → ParamPolyVec r p := fun b => Qo (ePosO b).1
  let σo' : Fin posO.card → ℕ := fun b => σo (ePosO b).1
  let D : ℕ := max (Finset.univ.sup (fun a : Fin nL => degN (Ql a)))
                   (Finset.univ.sup (fun b : Fin posO.card => degN (Qo' b)))
  have hOpos' : ∀ b : Fin posO.card, 1 ≤ degN (Qo' b) := fun b =>
    (Finset.mem_filter.mp (ePosO b).2).2
  have hLleD : ∀ a : Fin nL, degN (Ql a) ≤ D := fun a =>
    le_trans (Finset.le_sup (f := fun a => degN (Ql a)) (Finset.mem_univ a)) (le_max_left _ _)
  have hOleD : ∀ b : Fin posO.card, degN (Qo' b) ≤ D := fun b =>
    le_trans (Finset.le_sup (f := fun b => degN (Qo' b)) (Finset.mem_univ b)) (le_max_right _ _)
  rcases sympet_induct (r := r) (D := D) (weightVec D Qo', weightVec D Ql) hnL Ql σl Qo' σo'
      hI1 hOpos' hLleD hOleD (fun a b => hI2 a (ePosO b).1) hI3 rfl with
    ⟨out, hout_ineq, hout_deg⟩
  refine ⟨out, ?_, ?_⟩
  · intro X _ μ _ T N hN y I hI fl hflm hflb go hgom hgob
    have hle_int :
        ∫ x, ‖intervalAvg N I (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
          (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ
        ≤
        ∫ x, ‖intervalAvg N I (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
          (∏ b : Fin posO.card, conjPow (σo' b)
            (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x))))‖ ^ 2 ∂μ := by
      have hint_rhs : Integrable (fun x => ‖intervalAvg N I (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
          (∏ b : Fin posO.card, conjPow (σo' b)
            (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x))))‖ ^ 2) μ := by
        have hm : Measurable (fun x => intervalAvg N I (fun n =>
            (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
            (∏ b : Fin posO.card, conjPow (σo' b)
              (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x))))) := by
          unfold intervalAvg
          exact measurable_const.mul (Finset.measurable_sum I (fun n _ =>
            (Finset.measurable_prod _ (fun a _ =>
              measurable_conjPow _ (hflm.comp (T.mp _).measurable))).mul
            (Finset.measurable_prod _ (fun b _ =>
              measurable_conjPow _ ((hgom _).comp (T.mp _).measurable)))))
        refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable
          (((I.card : ℝ) / (N : ℝ)) ^ 2) (Filter.Eventually.of_forall (fun x => ?_))
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        unfold intervalAvg
        rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖∑ n ∈ I, _‖ ≤ ∑ n ∈ I, ‖_‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ I, (1 : ℝ) := Finset.sum_le_sum (fun n _ => by
              rw [norm_mul]
              have h1 := norm_prod_le_one Finset.univ
                (fun a : Fin nL => conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x)))
                (fun a _ => by rw [conjPow_norm]; exact hflb _)
              have h2 := norm_prod_le_one Finset.univ
                (fun b : Fin posO.card => conjPow (σo' b)
                  (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x)))
                (fun b _ => by rw [conjPow_norm]; exact hgob _ _)
              nlinarith [norm_nonneg (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))),
                norm_nonneg (∏ b : Fin posO.card, conjPow (σo' b)
                  (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x)))])
          _ = (I.card : ℝ) := by simp
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hint_rhs (Filter.Eventually.of_forall (fun x => ?_))
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      let zeroO : Finset (Fin nO) := Finset.univ.filter (fun b => ¬ 1 ≤ degN (Qo b))
      let C_x : ℂ := ∏ b ∈ zeroO,
        conjPow (σo b) (go b (T.act (evalMvPolyVec (fun c => (Qo b c).coeff 0) y) x))
      have hCx_le : ‖C_x‖ ≤ 1 :=
        norm_prod_le_one zeroO _ (fun b _ => by rw [conjPow_norm]; exact hgob b _)
      have hfactor : intervalAvg N I (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
          (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x)))) =
          C_x * intervalAvg N I (fun n =>
            (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
            (∏ b : Fin posO.card, conjPow (σo' b)
              (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x)))) := by
        unfold intervalAvg
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have hsplit : (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))) =
            (∏ b : Fin posO.card, conjPow (σo' b)
              (go (ePosO b).1 (T.act (evalParamPolyVec (Qo' b) n y) x))) * C_x := by
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
            (p := fun b : Fin nO => 1 ≤ degN (Qo b))]
          congr 1
          · symm
            exact Finset.prod_bij (fun (b : Fin posO.card) _ => (ePosO b).1)
              (fun b _ => (ePosO b).2)
              (fun b₁ _ b₂ _ h => ePosO.injective (Subtype.ext h))
              (fun b hb => ⟨ePosO.symm ⟨b, hb⟩, Finset.mem_univ _, by simp⟩)
              (fun _ _ => rfl)
          · refine Finset.prod_congr rfl (fun b hb => ?_)
            have h0 : degN (Qo b) = 0 := by have := (Finset.mem_filter.mp hb).2; omega
            rw [evalParamPolyVec_of_degN_zero h0]
        dsimp only
        rw [hsplit]; ring
      rw [hfactor, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hCx_le
    have hpow := pow_le_pow_left₀ (integral_nonneg (fun _ => sq_nonneg _)) hle_int
      (2 ^ (out.M + out.L - 1))
    exact le_trans hpow (hout_ineq X μ T N hN y I hI fl hflm hflb
      (fun b => go (ePosO b).1) (fun b => hgom _) (fun b => hgob _))
  · intro φ hP1 hP2 hP3
    exact hout_deg φ hP1 (fun a b => hP2 a (ePosO b).1) hP3

end PolyGowersPET
