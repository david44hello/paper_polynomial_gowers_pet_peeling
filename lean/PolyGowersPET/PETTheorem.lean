-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.SymbolicPET
public import PolyGowersPET.GowersTools
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Theorem 1: Finite-scale quantitative PET-box inequalities, degree-preserving invariance,
and free `ℤ^r`-Haar lift for unitary cocycles
-/

section Helpers

private lemma poly_sum_coeff {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]

private lemma natDegree_le_degPolyVec {r : ℕ} (Q : PolyVec r) (c : Fin r) :
    (Q c).natDegree ≤ degPolyVec Q :=
  Finset.le_sup (f := fun c : Fin r => (Q c).natDegree) (Finset.mem_univ c)

private lemma mul_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 := by
  nlinarith

private lemma vec_eq_sum_single {r : ℕ} (w : Fin r → ℤ) :
    w = ∑ c : Fin r, w c • Pi.single c (1 : ℤ) := by
  ext c
  simp [Finset.sum_apply, Pi.single_apply]

private lemma apply_hom_eq_sum {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (w : Fin r → ℤ) :
    φ w = ∑ c : Fin r, w c * φ (Pi.single c 1) := by
  conv_lhs => rw [vec_eq_sum_single w]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul]
  simp

private lemma compHom_coeff {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) (d : ℕ) :
    (compHom φ Q).coeff d = φ (fun c => (Q c).coeff d) := by
  unfold compHom
  rw [poly_sum_coeff, apply_hom_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]

private lemma compHom_sub {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q1 Q2 : PolyVec r) :
    compHom φ (Q1 - Q2) = compHom φ Q1 - compHom φ Q2 := by
  unfold compHom
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Pi.sub_apply, mul_sub]

private lemma coeff_eq_zero_of_degPolyVec_lt {r : ℕ} (Q : PolyVec r) {d : ℕ}
    (hd : degPolyVec Q < d) (c : Fin r) : (Q c).coeff d = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hle : (Q c).natDegree ≤ degPolyVec Q := natDegree_le_degPolyVec Q c
  omega

private lemma natDegree_compHom_le {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) :
    (compHom φ Q).natDegree ≤ degPolyVec Q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [compHom_coeff]
  have h0 : (fun c => (Q c).coeff d) = 0 := by
    ext c
    exact coeff_eq_zero_of_degPolyVec_lt Q hd c
  rw [h0, map_zero]

private lemma natDegree_compHom_eq_of_lead_ne_zero {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : PolyVec r) (h : φ (leadPolyVec Q) ≠ 0) :
    (compHom φ Q).natDegree = degPolyVec Q := by
  apply le_antisymm (natDegree_compHom_le φ Q)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [compHom_coeff]
  exact h

private lemma leadPolyVec_ne_zero {r : ℕ} (Q : PolyVec r) (hQ : IsNonconstPolyVec Q) :
    leadPolyVec Q ≠ 0 := by
  intro h0
  have hle : degPolyVec Q ≤ degPolyVec Q - 1 := by
    refine Finset.sup_le fun c _ => ?_
    have hc : (Q c).natDegree ≤ degPolyVec Q := natDegree_le_degPolyVec Q c
    by_cases hceq : (Q c).natDegree = degPolyVec Q
    · exfalso
      have hqc_ne : Q c ≠ 0 := by
        intro hqc0
        rw [hqc0, Polynomial.natDegree_zero] at hceq
        unfold IsNonconstPolyVec at hQ
        omega
      have hlead : (Q c).coeff (degPolyVec Q) ≠ 0 := by
        rw [← hceq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hqc_ne
      exact hlead (congrFun h0 c)
    · omega
  unfold IsNonconstPolyVec at hQ
  omega

/-- For any finite set `S` of nonzero vectors in `ℤ^r`, there exists a homomorphism
`φ : ℤ^r →+ ℤ` avoiding every hyperplane `w⊥` (`w ∈ S`). -/
private lemma exists_hom_avoid_finset {r : ℕ} (S : Finset (Fin r → ℤ))
    (hS : ∀ w ∈ S, w ≠ 0) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, ∀ w ∈ S, φ w ≠ 0 := by
  let M₀ : ℕ := S.sup vecInfNorm
  let B : ℤ := (M₀ : ℤ) + 2
  let φ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ c : Fin r, v c * B ^ (c : ℕ)
      map_zero' := by simp
      map_add' := fun x y => by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  refine ⟨φ, fun w hw => ?_⟩
  have hw_ne : w ≠ 0 := hS w hw
  let supp : Finset (Fin r) := Finset.univ.filter (fun c => w c ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    rcases Function.ne_iff.mp hw_ne with ⟨c, hc⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  let c₀ : Fin r := supp.min' hsupp_ne
  have hc₀_mem : c₀ ∈ supp := Finset.min'_mem supp hsupp_ne
  have hwc₀ : w c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  have hw_lt : ∀ c : Fin r, c < c₀ → w c = 0 := by
    intro c hlt
    by_contra hne
    have hcmem : c ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
    exact not_le_of_gt hlt (Finset.min'_le supp c hcmem)
  have hsum_eq : φ w = B ^ (c₀ : ℕ) *
      (w c₀ + B * ∑ c ∈ Finset.univ.filter (fun c => c₀ < c),
        w c * B ^ ((c : ℕ) - ((c₀ : ℕ) + 1))) := by
    change (∑ c : Fin r, w c * B ^ (c : ℕ)) = _
    have h1 : (∑ c : Fin r, w c * B ^ (c : ℕ)) =
        ∑ c ∈ Finset.univ.filter (fun c => c₀ ≤ c), w c * B ^ (c : ℕ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      rw [hw_lt c hnot, zero_mul]
    have hfilt : Finset.univ.filter (fun c => c₀ ≤ c) =
        insert c₀ (Finset.univ.filter (fun c => c₀ < c)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => eq_or_lt_of_le' h, fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
    have hnotmem : c₀ ∉ Finset.univ.filter (fun c => c₀ < c) := by simp
    rw [h1, hfilt, Finset.sum_insert hnotmem]
    have hgt : (∑ c ∈ Finset.univ.filter (fun c => c₀ < c), w c * B ^ (c : ℕ)) =
        B ^ (c₀ : ℕ) * (B * ∑ c ∈ Finset.univ.filter (fun c => c₀ < c),
          w c * B ^ ((c : ℕ) - ((c₀ : ℕ) + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hc
      have hexp : (c : ℕ) = (c₀ : ℕ) + 1 + ((c : ℕ) - ((c₀ : ℕ) + 1)) := by omega
      conv_lhs => rw [hexp]
      rw [pow_add, pow_add, pow_one]
      ring
    rw [hgt]
    ring
  intro hφw
  rw [hsum_eq] at hφw
  have hB_ne : B ≠ 0 := by dsimp [B]; omega
  have hBpow_ne : B ^ (c₀ : ℕ) ≠ 0 := pow_ne_zero _ hB_ne
  rcases mul_eq_zero.mp hφw with hpow0 | hrem0
  · exact hBpow_ne hpow0
  · have hdvd : B ∣ w c₀ := ⟨-(∑ c ∈ Finset.univ.filter (fun c => c₀ < c),
        w c * B ^ ((c : ℕ) - ((c₀ : ℕ) + 1))), by linarith⟩
    have hdvd_nat : B.natAbs ∣ (w c₀).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
    have hle1 : B.natAbs ≤ (w c₀).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hwc₀) hdvd_nat
    have hle2 : (w c₀).natAbs ≤ vecInfNorm w :=
      Finset.le_sup (f := fun c : Fin r => (w c).natAbs) (Finset.mem_univ c₀)
    have hle3 : vecInfNorm w ≤ M₀ := Finset.le_sup hw
    have hB_abs : B.natAbs = M₀ + 2 := by dsimp [B]; omega
    omega

/-- Under the hypotheses of Theorem 1, there always exists at least one polynomially
`l`-transverse homomorphism `φ : ℤ^r →+ ℤ`. -/
private lemma exists_isPolyTransverse {r k : ℕ}
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m)) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ := by
  let S : Finset (Fin r → ℤ) :=
    insert (leadPolyVec (P l))
      ((Finset.univ.erase l).image (fun m => leadPolyVec (P l - P m)))
  have hS : ∀ w ∈ S, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact leadPolyVec_ne_zero (P l) hPl
    · rcases Finset.mem_image.mp hw' with ⟨m, hm, rfl⟩
      exact leadPolyVec_ne_zero (P l - P m) (hdiff m (Finset.ne_of_mem_erase hm))
  rcases exists_hom_avoid_finset S hS with ⟨φ, hφ⟩
  refine ⟨φ, ?_, hPl, fun m hm => ⟨?_, hdiff m hm⟩⟩
  · exact natDegree_compHom_eq_of_lead_ne_zero φ (P l)
      (hφ _ (Finset.mem_insert_self _ _))
  · exact natDegree_compHom_eq_of_lead_ne_zero φ (P l - P m)
      (hφ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩))))

private lemma partialTotalDeg_le_totalDegree {t : ℕ} (mask : Fin t → Bool)
    (f : MvPolynomial (Fin t) ℤ) :
    partialTotalDeg mask f ≤ f.totalDegree := by
  unfold partialTotalDeg MvPolynomial.totalDegree
  refine Finset.sup_le fun s hs => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s : Fin t →₀ ℕ => s.sum fun _ e => e) hs)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

private lemma totalDegree_finset_sum_le {ι : Type*} {t : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial (Fin t) ℤ) :
    (∑ i ∈ s, g i).totalDegree ≤ s.sup (fun i => (g i).totalDegree) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sup_cons]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma totalDegree_compHomMv_le_degMvPolyVec {r t : ℕ}
    (φ : (Fin r → ℤ) →+ ℤ) (R : MvPolyVec r t) :
    (compHomMv φ R).totalDegree ≤ degMvPolyVec R := by
  unfold compHomMv degMvPolyVec
  refine le_trans (totalDegree_finset_sum_le Finset.univ _) ?_
  refine Finset.sup_mono_fun fun c _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- Lift a univariate polynomial vector `Q ∈ ℤ^r[n]` to `ParamPolyVec r 0`. -/
private def liftPolyVec0 {r : ℕ} (Q : PolyVec r) : ParamPolyVec r 0 :=
  fun c => (Q c).map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)

private lemma liftPolyVec0_sub {r : ℕ} (Q1 Q2 : PolyVec r) :
    liftPolyVec0 Q1 - liftPolyVec0 Q2 = liftPolyVec0 (Q1 - Q2) := by
  ext c : 1
  simp [liftPolyVec0, Polynomial.map_sub]

private lemma degN_liftPolyVec0 {r : ℕ} (Q : PolyVec r) :
    degN (liftPolyVec0 Q) = degPolyVec Q := by
  unfold degN degPolyVec liftPolyVec0
  congr 1
  ext c
  exact Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ) (Q c)

private lemma compHomParam_liftPolyVec0 {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) :
    compHomParam φ (liftPolyVec0 Q) =
      (compHom φ Q).map (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ) := by
  unfold compHomParam compHom liftPolyVec0
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C]

private lemma evalParamPolyVec_liftPolyVec0 {r : ℕ} (Q : PolyVec r)
    (n : ℤ) (y : Fin 0 → ℤ) :
    evalParamPolyVec (liftPolyVec0 Q) n y = evalPolyVec Q n := by
  ext c
  unfold evalParamPolyVec liftPolyVec0 evalPolyVec
  induction (Q c) using Polynomial.induction_on' with
  | add f1 f2 ih1 ih2 =>
    rw [Polynomial.map_add, Polynomial.eval_add, map_add, ih1, ih2, Polynomial.eval_add]
  | monomial d a => simp

/-! ### Shifted parameter polynomials and discrete power-of-2 averages for Theorem 1(b) -/

private def dotMvPoly {p : ℕ} (ε : Fin p → Bool) : MvPolynomial (Fin p) ℤ :=
  ∑ i : Fin p, if ε i then MvPolynomial.X i else 0

private lemma eval_dotMvPoly {p : ℕ} (ε : Fin p → Bool) (y : Fin p → ℤ) :
    MvPolynomial.eval y (dotMvPoly ε) = boolDot ε y := by
  unfold dotMvPoly boolDot
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma coeff_single_dotMvPoly {p : ℕ} (ε : Fin p → Bool) (i₀ : Fin p) :
    (dotMvPoly ε).coeff (Finsupp.single i₀ 1) = if ε i₀ then 1 else 0 := by
  unfold dotMvPoly
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin p,
      (if ε i then (MvPolynomial.X i : MvPolynomial (Fin p) ℤ) else 0).coeff
        (Finsupp.single i₀ 1) =
      if i = i₀ then (if ε i₀ then 1 else 0) else 0 := by
    intro i
    by_cases hε : ε i
    · simp only [hε, ↓reduceIte, MvPolynomial.coeff_X]
      by_cases hi : i = i₀
      · subst hi; simp [hε]
      · have hne : Finsupp.single i₀ (1 : ℕ) ≠ Finsupp.single i 1 := fun h =>
          hi (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp h.symm)
        simp [hi, hne]
    · simp only [hε, Bool.false_eq_true, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
      by_cases hi : i = i₀
      · subst hi; simp [hε]
      · simp [hi]
  simp_rw [hterm]
  simp

private lemma ne_zero_and_partialTotalDeg_of_dotMvPoly_sub {p : ℕ}
    (a b : ℤ) (hb : b ≠ 0) (ε ε' : Fin p → Bool) (hne : ε ≠ ε') :
    let F : MvPolynomial (Fin p) ℤ :=
      MvPolynomial.C a + MvPolynomial.C b * (dotMvPoly ε - dotMvPoly ε')
    F ≠ 0 ∧ 1 ≤ partialTotalDeg (fun _ => true) F := by
  intro F
  rcases Function.ne_iff.mp hne with ⟨i₀, hi₀⟩
  let s₀ : Fin p →₀ ℕ := Finsupp.single i₀ 1
  have hs₀_ne : s₀ ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  let cHom := MvPolynomial.coeffAddMonoidHom (R := ℤ) (σ := Fin p) s₀
  have hcoeff : F.coeff s₀ ≠ 0 := by
    change cHom F ≠ 0
    dsimp [F]
    rw [map_add]
    have hCa : cHom (MvPolynomial.C a) = 0 := MvPolynomial.coeff_C_of_ne_zero hs₀_ne a
    have hCb : cHom (MvPolynomial.C b * (dotMvPoly ε - dotMvPoly ε')) =
        b * (cHom (dotMvPoly ε) - cHom (dotMvPoly ε')) := by
      change (MvPolynomial.C b * (dotMvPoly ε - dotMvPoly ε')).coeff s₀ = _
      rw [MvPolynomial.coeff_C_mul]
      rfl
    rw [hCa, zero_add, hCb]
    change b * ((dotMvPoly ε).coeff s₀ - (dotMvPoly ε').coeff s₀) ≠ 0
    rw [coeff_single_dotMvPoly, coeff_single_dotMvPoly]
    cases h1 : ε i₀ <;> cases h2 : ε' i₀
    · exact absurd (h1.trans h2.symm) hi₀
    · simp [hb]
    · simp [hb]
    · exact absurd (h1.trans h2.symm) hi₀
  refine ⟨fun h0 => hcoeff (by rw [h0]; rfl), ?_⟩
  have hmem : s₀ ∈ F.support := MvPolynomial.mem_support_iff.mpr hcoeff
  unfold partialTotalDeg
  refine le_trans ?_ (Finset.le_sup hmem)
  simp [s₀]

private def shiftPoly {p : ℕ} (f : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ) :
    Polynomial (MvPolynomial (Fin p) ℤ) :=
  (f.map MvPolynomial.C).comp (Polynomial.X + Polynomial.C t)

private lemma eval_shiftPoly {p : ℕ} (f : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ)
    (n : ℤ) (y : Fin p → ℤ) :
    MvPolynomial.eval y ((shiftPoly f t).eval (MvPolynomial.C n)) =
      f.eval (n + MvPolynomial.eval y t) := by
  unfold shiftPoly
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  induction f using Polynomial.induction_on' with
  | add f1 f2 ih1 ih2 =>
    rw [Polynomial.map_add, Polynomial.eval_add, map_add, ih1, ih2, Polynomial.eval_add]
  | monomial d a => simp

private lemma shiftPoly_add {p : ℕ} (f1 f2 : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ) :
    shiftPoly (f1 + f2) t = shiftPoly f1 t + shiftPoly f2 t := by
  unfold shiftPoly
  rw [Polynomial.map_add, Polynomial.add_comp]

private lemma shiftPoly_sub {p : ℕ} (f1 f2 : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ) :
    shiftPoly (f1 - f2) t = shiftPoly f1 t - shiftPoly f2 t := by
  unfold shiftPoly
  rw [Polynomial.map_sub, Polynomial.sub_comp]

private lemma shiftPoly_C_mul {p : ℕ} (a : ℤ) (f : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ) :
    shiftPoly (Polynomial.C a * f) t =
      Polynomial.C (MvPolynomial.C a) * shiftPoly f t := by
  unfold shiftPoly
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mul_comp, Polynomial.C_comp]

private lemma X_add_C_pow_sub_X_pow_coeff {R : Type*} [CommRing R] (t : R) (k : ℕ) :
    (∀ m : ℕ, k ≤ m →
      (((Polynomial.X + Polynomial.C t) ^ k - (Polynomial.X : Polynomial R) ^ k).coeff m) = 0) ∧
    (1 ≤ k →
      (((Polynomial.X + Polynomial.C t) ^ k - (Polynomial.X : Polynomial R) ^ k).coeff (k - 1)) =
        (k : R) * t) := by
  induction k with
  | zero =>
    refine ⟨fun m _ => by simp, fun h => by omega⟩
  | succ k ih =>
    have hsplit : (Polynomial.X + Polynomial.C t) ^ (k + 1) - (Polynomial.X : Polynomial R) ^ (k + 1) =
        ((Polynomial.X + Polynomial.C t) ^ k - Polynomial.X ^ k) * Polynomial.X +
        ((Polynomial.X + Polynomial.C t) ^ k - Polynomial.X ^ k) * Polynomial.C t +
        Polynomial.C t * Polynomial.X ^ k := by
      ring
    refine ⟨fun m hm => ?_, fun _ => ?_⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      have hm' : k ≤ m' := by omega
      have hne_mk : m' + 1 ≠ k := by omega
      rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_mul_X, ih.1 m' hm',
        Polynomial.coeff_mul_C, ih.1 (m' + 1) (by omega), zero_mul,
        Polynomial.coeff_C_mul_X_pow]
      simp [hne_mk]
    · simp only [Nat.add_sub_cancel]
      rcases k with _ | k'
      · rw [hsplit]
        simp
      · have ih2 := ih.2 (by omega)
        simp only [Nat.add_sub_cancel] at ih2
        rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_mul_X, ih2,
          Polynomial.coeff_mul_C, ih.1 (k' + 1) le_rfl, zero_mul,
          Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte]
        push_cast
        ring

private lemma shiftPoly_sub_map_coeff {p : ℕ} (f : Polynomial ℤ)
    (t : MvPolynomial (Fin p) ℤ) (d : ℕ) (hf : f.natDegree ≤ d) :
    (∀ m : ℕ, d ≤ m →
      (shiftPoly f t - f.map MvPolynomial.C).coeff m = 0) ∧
    (1 ≤ d →
      (shiftPoly f t - f.map MvPolynomial.C).coeff (d - 1) =
        MvPolynomial.C ((d : ℤ) * f.coeff d) * t) := by
  have hsum : f = ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range' f (d + 1) (Nat.lt_succ_of_le hf)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  have hdiff : shiftPoly f t - f.map MvPolynomial.C =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (MvPolynomial.C (f.coeff k)) *
          ((Polynomial.X + Polynomial.C t) ^ k - Polynomial.X ^ k) := by
    conv_lhs => rw [hsum]
    unfold shiftPoly
    rw [Polynomial.map_sum, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.C_comp, Polynomial.X_comp, mul_sub]
  rw [hdiff]
  refine ⟨fun m hm => ?_, fun hd => ?_⟩
  · rw [poly_sum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_C_mul,
      (X_add_C_pow_sub_X_pow_coeff t k).1 m (by linarith [Finset.mem_range.mp hk]), mul_zero]
  · rw [Finset.sum_range_succ, Polynomial.coeff_add, poly_sum_coeff]
    have hlow : (∑ k ∈ Finset.range d,
        (Polynomial.C (MvPolynomial.C (f.coeff k)) *
          ((Polynomial.X + Polynomial.C t) ^ k - Polynomial.X ^ k)).coeff (d - 1)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkle : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
      rw [Polynomial.coeff_C_mul, (X_add_C_pow_sub_X_pow_coeff t k).1 (d - 1) hkle, mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul, (X_add_C_pow_sub_X_pow_coeff t d).2 hd]
    rw [map_mul, map_natCast]
    ring

private lemma shiftPoly_natDegree {p : ℕ} (f : Polynomial ℤ) (t : MvPolynomial (Fin p) ℤ) :
    (shiftPoly f t).natDegree = f.natDegree := by
  let d := f.natDegree
  have hsplit : shiftPoly f t = f.map MvPolynomial.C + (shiftPoly f t - f.map MvPolynomial.C) := by
    abel
  have hle : (shiftPoly f t).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero,
      (shiftPoly_sub_map_coeff f t d le_rfl).1 m (le_of_lt hm), add_zero]
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · omega
  · apply le_antisymm hle
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_map,
      (shiftPoly_sub_map_coeff f t d le_rfl).1 d le_rfl, add_zero]
    have hf_ne : f ≠ 0 := by
      intro h0; simp [d, h0] at hdpos
    intro hC0
    have hcoeff0 : f.coeff d = 0 :=
      MvPolynomial.C_injective (Fin p) ℤ (by simpa only [map_zero] using hC0)
    exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne hcoeff0

private def shiftParamPolyVec {r p : ℕ} (Q : PolyVec r) (ε : Fin p → Bool) : ParamPolyVec r p :=
  fun c => shiftPoly (Q c) (dotMvPoly ε)

private lemma evalParamPolyVec_shift {r p : ℕ} (Q : PolyVec r) (ε : Fin p → Bool)
    (n : ℤ) (y : Fin p → ℤ) :
    evalParamPolyVec (shiftParamPolyVec Q ε) n y = evalPolyVec Q (n + boolDot ε y) := by
  ext c
  unfold evalParamPolyVec shiftParamPolyVec evalPolyVec
  rw [eval_shiftPoly, eval_dotMvPoly]

private lemma compHomParam_shift {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : PolyVec r) (ε : Fin p → Bool) :
    compHomParam φ (shiftParamPolyVec Q ε) = shiftPoly (compHom φ Q) (dotMvPoly ε) := by
  unfold compHomParam shiftParamPolyVec compHom
  have hsum : ∀ (s : Finset (Fin r)) (g : Fin r → Polynomial ℤ),
      shiftPoly (∑ c ∈ s, g c) (dotMvPoly ε) = ∑ c ∈ s, shiftPoly (g c) (dotMvPoly ε) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => unfold shiftPoly; simp
    | cons a s ha ih => rw [Finset.sum_cons, shiftPoly_add, ih, Finset.sum_cons]
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shiftPoly_C_mul]

private lemma compHomParam_sub {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q1 Q2 : ParamPolyVec r p) :
    compHomParam φ (Q1 - Q2) = compHomParam φ Q1 - compHomParam φ Q2 := by
  unfold compHomParam
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Pi.sub_apply, mul_sub]

private lemma natDegree_compHomParam_le {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) :
    (compHomParam φ Q).natDegree ≤ degN Q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  unfold compHomParam
  rw [poly_sum_coeff]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hc : (Q c).coeff m = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle : (Q c).natDegree ≤ degN Q :=
      Finset.le_sup (f := fun c : Fin r => (Q c).natDegree) (Finset.mem_univ c)
    omega
  rw [hc, mul_zero]

private lemma degN_le_of_forall {r p : ℕ} (Q : ParamPolyVec r p) (D : ℕ)
    (h : ∀ c : Fin r, (Q c).natDegree ≤ D) :
    degN Q ≤ D :=
  Finset.sup_le fun c _ => h c

private lemma finset_avg_sq_le {α : Type*} (S : Finset α) (K : ℕ)
    (hSK : S.card ≤ K) (hK : 1 ≤ K) (a : α → ℝ) :
    ((K : ℝ)⁻¹ * ∑ i ∈ S, a i) ^ 2 ≤ (K : ℝ)⁻¹ * ∑ i ∈ S, (a i) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hcs : (∑ i ∈ S, (1 : ℝ) * a i) ^ 2 ≤
      (∑ i ∈ S, (1 : ℝ) ^ 2) * (∑ i ∈ S, (a i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_sq_nonneg : 0 ≤ ∑ i ∈ S, (a i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hcs' : (∑ i ∈ S, a i) ^ 2 ≤ (K : ℝ) * ∑ i ∈ S, (a i) ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSK) hsum_sq_nonneg)
  rw [mul_pow, inv_pow]
  calc ((K : ℝ) ^ 2)⁻¹ * (∑ i ∈ S, a i) ^ 2
      ≤ ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * ∑ i ∈ S, (a i) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs' (inv_nonneg.mpr (sq_nonneg _))
    _ = (K : ℝ)⁻¹ * ∑ i ∈ S, (a i) ^ 2 := by
        have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
        field_simp [hKne]

private lemma finset_avg_pow_two_pow_le {α : Type*} (S : Finset α) (K : ℕ)
    (hSK : S.card ≤ K) (hK : 1 ≤ K) (a : α → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (t : ℕ) :
    ((K : ℝ)⁻¹ * ∑ i ∈ S, a i) ^ (2 ^ t) ≤ (K : ℝ)⁻¹ * ∑ i ∈ S, (a i) ^ (2 ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have havg_nonneg : 0 ≤ (K : ℝ)⁻¹ * ∑ i ∈ S, a i :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg ha)
    have hpow_nonneg : 0 ≤ ((K : ℝ)⁻¹ * ∑ i ∈ S, a i) ^ (2 ^ t) := pow_nonneg havg_nonneg _
    rw [pow_succ, pow_mul]
    calc (((K : ℝ)⁻¹ * ∑ i ∈ S, a i) ^ (2 ^ t)) ^ 2
        ≤ ((K : ℝ)⁻¹ * ∑ i ∈ S, (a i) ^ (2 ^ t)) ^ 2 :=
          pow_le_pow_left₀ hpow_nonneg ih 2
      _ ≤ (K : ℝ)⁻¹ * ∑ i ∈ S, ((a i) ^ (2 ^ t)) ^ 2 :=
          finset_avg_sq_le S K hSK hK _
      _ = (K : ℝ)⁻¹ * ∑ i ∈ S, (a i) ^ (2 ^ (t + 1)) := by
          simp_rw [← pow_mul, ← pow_succ]

private lemma sq_integral_le_integral_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → ℝ)
    (hu_meas : Measurable u) (M : ℝ) (hu_bdd : ∀ x, |u x| ≤ M) :
    (∫ x, u x ∂μ) ^ 2 ≤ ∫ x, (u x) ^ 2 ∂μ := by
  let c : ℝ := ∫ x, u x ∂μ
  have hint_u : Integrable u μ :=
    Integrable.of_bound hu_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hu_bdd x)
  have hint_sq : Integrable (fun x => (u x) ^ 2) μ :=
    Integrable.of_bound (hu_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd x) 2)
  have hnonneg : 0 ≤ ∫ x, (u x - c) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  have h_lin : ∫ x, (u x - c) ^ 2 ∂μ =
      (∫ x, (u x) ^ 2 ∂μ) - 2 * c * (∫ x, u x ∂μ) + c ^ 2 := by
    have hint1 : Integrable (fun x => (u x) ^ 2 - 2 * c * u x) μ :=
      hint_sq.sub (hint_u.const_mul (2 * c))
    calc ∫ x, (u x - c) ^ 2 ∂μ
        = ∫ x, (((u x) ^ 2 - 2 * c * u x) + c ^ 2) ∂μ := by
          congr 1; ext x; ring
      _ = (∫ x, ((u x) ^ 2 - 2 * c * u x) ∂μ) + (∫ _, c ^ 2 ∂μ) :=
          integral_add hint1 (integrable_const (c ^ 2))
      _ = ((∫ x, (u x) ^ 2 ∂μ) - (∫ x, 2 * c * u x ∂μ)) + (∫ _, c ^ 2 ∂μ) := by
          congr 1
          exact integral_sub hint_sq (hint_u.const_mul (2 * c))
      _ = (∫ x, (u x) ^ 2 ∂μ) - 2 * c * (∫ x, u x ∂μ) + c ^ 2 := by
          rw [integral_const_mul, integral_const]
          have hprob : μ.real Set.univ = 1 := by simp [Measure.real]
          rw [hprob, one_smul]
  rw [h_lin] at hnonneg
  dsimp [c] at hnonneg ⊢
  nlinarith

private lemma conjPow_zero (d : ℕ) : conjPow d 0 = 0 := by
  unfold conjPow
  split_ifs <;> simp

private lemma conjPow_prod {ι : Type*} (s : Finset ι) (d : ℕ) (g : ι → ℂ) :
    conjPow d (∏ i ∈ s, g i) = ∏ i ∈ s, conjPow d (g i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_prod (starRingEnd ℂ) g s

private lemma norm_conjPow (d : ℕ) (z : ℂ) : ‖conjPow d z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact RCLike.norm_conj z

private lemma measurable_conjPow (d : ℕ) : Measurable (conjPow d) := by
  unfold conjPow
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

private lemma norm_finset_prod_le_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, norm_mul]
    exact mul_le_one_of_le_one (hg a (Finset.mem_cons_self a s)) (norm_nonneg _)
      (ih fun i hi => hg i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_real {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : Finset ι) (g : ι → X → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hga : Integrable (g a) μ := hg a (Finset.mem_cons_self a s)
    have hgs : ∀ i ∈ s, Integrable (g i) μ :=
      fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hsum_int : Integrable (fun x => ∑ i ∈ s, g i x) μ := by
      clear hga hg ha ih
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b t hb iht =>
        simp_rw [Finset.sum_cons]
        exact (hgs b (Finset.mem_cons_self b t)).add
          (iht fun i hi => hgs i (Finset.mem_cons_of_mem hi))
    simp_rw [Finset.sum_cons]
    rw [integral_add hga hsum_int, ih hgs]

/-! ### Free `ℤ^r`-Haar lift and cocycle algebra helpers for Theorem 1(d) -/

private lemma snoc_sub {r : ℕ} (Q1 Q2 : PolyVec r) (p1 p2 : Polynomial ℤ) :
    (Fin.snoc Q1 p1 : PolyVec (r + 1)) - (Fin.snoc Q2 p2 : PolyVec (r + 1)) =
      (Fin.snoc (α := fun _ => Polynomial ℤ) (Q1 - Q2) (p1 - p2)) := by
  ext c : 1
  refine Fin.lastCases ?_ (fun i => ?_) c <;> simp [Fin.snoc]

private lemma degPolyVec_snoc {r : ℕ} (Q : PolyVec r) (p : Polynomial ℤ) :
    degPolyVec (Fin.snoc (α := fun _ => Polynomial ℤ) Q p) = max (degPolyVec Q) p.natDegree := by
  let S : PolyVec (r + 1) := Fin.snoc (α := fun _ => Polynomial ℤ) Q p
  change degPolyVec S = max (degPolyVec Q) p.natDegree
  apply le_antisymm
  · unfold degPolyVec
    refine Finset.sup_le fun c _ => ?_
    refine Fin.lastCases ?_ (fun i => ?_) c
    · simp [S]
    · simp only [S, Fin.snoc_castSucc]
      exact le_max_of_le_left (natDegree_le_degPolyVec Q i)
  · refine max_le ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      have h := natDegree_le_degPolyVec S i.castSucc
      simp only [S, Fin.snoc_castSucc] at h
      exact h
    · have h := natDegree_le_degPolyVec S (Fin.last r)
      simp only [S, Fin.snoc_last] at h
      exact h

private lemma cocycleProjHom_single_castSucc {r : ℕ} (v : Fin r → ℤ) (c : Fin r) :
    cocycleProjHom v (Pi.single c.castSucc 1) = Pi.single c 1 := by
  ext c'
  unfold cocycleProjHom
  dsimp
  have hlast : (Pi.single c.castSucc (1 : ℤ) : Fin (r + 1) → ℤ) (Fin.last r) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last c).symm _
  have hcast : (Pi.single c.castSucc (1 : ℤ) : Fin (r + 1) → ℤ) c'.castSucc =
      (Pi.single c (1 : ℤ) : Fin r → ℤ) c' := by
    by_cases h : c' = c
    · subst h; simp
    · have hne : c'.castSucc ≠ c.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
      simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h]
  rw [hlast, zero_mul, add_zero, hcast]

private lemma cocycleProjHom_single_last {r : ℕ} (v : Fin r → ℤ) :
    cocycleProjHom v (Pi.single (Fin.last r) 1) = v := by
  ext c'
  unfold cocycleProjHom
  dsimp
  have hcast : (Pi.single (Fin.last r) (1 : ℤ) : Fin (r + 1) → ℤ) c'.castSucc = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last c') _
  rw [hcast]
  simp

private lemma compHom_snoc {r : ℕ} (v : Fin r → ℤ) (φ : (Fin r → ℤ) →+ ℤ)
    (Q : PolyVec r) (p : Polynomial ℤ) :
    compHom (φ.comp (cocycleProjHom v)) (Fin.snoc (α := fun _ => Polynomial ℤ) Q p) =
      compHom φ Q + Polynomial.C (φ v) * p := by
  unfold compHom
  rw [Fin.sum_univ_castSucc]
  simp [cocycleProjHom_single_castSucc, cocycleProjHom_single_last]

private lemma compHomMv_projMvPolyVec {r t : ℕ} (v : Fin r → ℤ)
    (φ : (Fin r → ℤ) →+ ℤ) (R : MvPolyVec (r + 1) t) :
    compHomMv φ (projMvPolyVec v R) = compHomMv (φ.comp (cocycleProjHom v)) R := by
  unfold compHomMv projMvPolyVec
  rw [Fin.sum_univ_castSucc]
  simp only [AddMonoidHom.comp_apply, cocycleProjHom_single_castSucc, cocycleProjHom_single_last,
    mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  rw [apply_hom_eq_sum φ v, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← MvPolynomial.C_mul, mul_comm]

private lemma projMvPolyVec_sub {r t : ℕ} (v : Fin r → ℤ)
    (R1 R2 : MvPolyVec (r + 1) t) :
    projMvPolyVec v R1 - projMvPolyVec v R2 = projMvPolyVec v (R1 - R2) := by
  ext c : 1
  unfold projMvPolyVec
  simp only [Pi.sub_apply]
  ring

private lemma evalMvPolyVec_projMvPolyVec {r t : ℕ} (v : Fin r → ℤ)
    (R : MvPolyVec (r + 1) t) (y : Fin t → ℤ) :
    evalMvPolyVec (projMvPolyVec v R) y = cocycleProjHom v (evalMvPolyVec R y) := by
  ext c
  unfold evalMvPolyVec projMvPolyVec cocycleProjHom
  dsimp
  simp only [map_add, map_mul, MvPolynomial.eval_C]
  ring

private lemma cocycleProjHom_eq_init_add_smul {r : ℕ} (v : Fin r → ℤ) (g : Fin (r + 1) → ℤ) :
    cocycleProjHom v g = (fun c : Fin r => g c.castSucc) + g (Fin.last r) • v := by
  ext c
  simp [cocycleProjHom, Pi.add_apply, zsmul_eq_mul]

private lemma act_iterate_eq_zsmul {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (w : Fin r → ℤ) (m : ℕ) (x : X) :
    (T.act w)^[m] x = T.act ((m : ℤ) • w) x := by
  induction m with
  | zero => simp [T.act_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← T.act_add]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_comm]

private lemma cocycleNat_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (a b : ℕ) (x : X) :
    cocycleNat (T.act v) A (a + b) x =
      cocycleNat (T.act v) A a (T.act ((b : ℤ) • v) x) * cocycleNat (T.act v) A b x := by
  induction a with
  | zero => simp [cocycleNat]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [cocycleNat]
    rw [ih, ← mul_assoc]
    congr 2
    rw [act_iterate_eq_zsmul, act_iterate_eq_zsmul, ← T.act_add]
    congr 1
    push_cast
    rw [add_smul]

private lemma cocycleInt_step_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (m : ℤ) (x : X) :
    cocycleInt (T.act v) (T.act (-v)) A (m + 1) x =
      A (T.act (m • v) x) * cocycleInt (T.act v) (T.act (-v)) A m x := by
  cases m with
  | ofNat n =>
    change cocycleNat (T.act v) A (n + 1) x =
      A (T.act ((n : ℤ) • v) x) * cocycleNat (T.act v) A n x
    simp only [cocycleNat, act_iterate_eq_zsmul]
  | negSucc n =>
    cases n with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0]
      change (1 : Matrix.unitaryGroup (Fin d0) ℂ) =
        A (T.act ((-1 : ℤ) • v) x) * (cocycleNat (T.act v) A 1 ((T.act (-v))^[1] x))⁻¹
      rw [neg_one_zsmul]
      simp [cocycleNat]
    | succ n =>
      have hstep : Int.negSucc (n + 1) + 1 = Int.negSucc n := rfl
      rw [hstep]
      change (cocycleNat (T.act v) A (n + 1) ((T.act (-v))^[n + 1] x))⁻¹ =
        A (T.act (Int.negSucc (n + 1) • v) x) *
          (cocycleNat (T.act v) A (n + 2) ((T.act (-v))^[n + 2] x))⁻¹
      let y := (T.act (-v))^[n + 2] x
      have hy_eq : y = T.act (Int.negSucc (n + 1) • v) x := by
        rw [show y = (T.act (-v))^[n + 2] x from rfl, act_iterate_eq_zsmul]
        congr 1
        ext c
        simp only [Int.negSucc_eq, Pi.smul_apply, Pi.neg_apply, zsmul_eq_mul]
        push_cast
        ring
      have hTy : T.act (((1 : ℕ) : ℤ) • v) y = (T.act (-v))^[n + 1] x := by
        rw [hy_eq, ← T.act_add, act_iterate_eq_zsmul]
        have hvec : (((1 : ℕ) : ℤ) • v) + Int.negSucc (n + 1) • v = ((n + 1 : ℕ) : ℤ) • (-v) := by
          have hz : ((1 : ℕ) : ℤ) + Int.negSucc (n + 1) = -((n + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_eq]
            push_cast
            ring
          rw [← add_smul, hz, neg_smul, smul_neg]
        rw [hvec]
      have hnat := cocycleNat_add T v A (n + 1) 1 y
      have hc1 : cocycleNat (T.act v) A 1 y = A y := by simp [cocycleNat]
      rw [hTy, hc1] at hnat
      change (cocycleNat (T.act v) A (n + 1) ((T.act (-v))^[n + 1] x))⁻¹ =
        A (T.act (Int.negSucc (n + 1) • v) x) * (cocycleNat (T.act v) A ((n + 1) + 1) y)⁻¹
      rw [hnat, mul_inv_rev, ← hy_eq, ← mul_assoc, mul_inv_cancel, one_mul]

private lemma cocycleInt_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (m1 m2 : ℤ) (x : X) :
    cocycleInt (T.act v) (T.act (-v)) A (m1 + m2) x =
      cocycleInt (T.act v) (T.act (-v)) A m1 (T.act (m2 • v) x) *
        cocycleInt (T.act v) (T.act (-v)) A m2 x := by
  induction m1 using Int.induction_on with
  | zero =>
    simp [cocycleInt, cocycleNat]
  | succ k ih =>
    have h1 : (k : ℤ) + 1 + m2 = ((k : ℤ) + m2) + 1 := by ring
    rw [h1, cocycleInt_step_one, ih, cocycleInt_step_one, ← mul_assoc, ← T.act_add, add_smul]
  | pred k ih =>
    have hstep_sub : ∀ (m : ℤ) (z : X),
        cocycleInt (T.act v) (T.act (-v)) A (m - 1) z =
          (A (T.act ((m - 1) • v) z))⁻¹ * cocycleInt (T.act v) (T.act (-v)) A m z := by
      intro m z
      have hs := cocycleInt_step_one T v A (m - 1) z
      rw [sub_add_cancel] at hs
      rw [hs, ← mul_assoc, inv_mul_cancel, one_mul]
    have h1 : -(k : ℤ) - 1 + m2 = (-(k : ℤ) + m2) - 1 := by ring
    rw [h1, hstep_sub, ih, hstep_sub, ← mul_assoc, ← T.act_add]
    have h2 : (-(k : ℤ) + m2 - 1) • v = (-(k : ℤ) - 1) • v + m2 • v := by
      rw [← add_smul]; congr 1; ring
    rw [h2]

private instance instSecondCountableMatrix (d0 : ℕ) :
    SecondCountableTopology (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs <| SecondCountableTopology (Fin d0 → Fin d0 → ℂ)

private instance instBorelSpaceMatrix (d0 : ℕ) :
    BorelSpace (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs <| BorelSpace (Fin d0 → Fin d0 → ℂ)

private instance instBorelSpaceUnitary (d0 : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin d0) ℂ) :=
  @Subtype.borelSpace (Matrix (Fin d0) (Fin d0) ℂ) _ _ _
    (fun M => M ∈ Matrix.unitaryGroup (Fin d0) ℂ)

private instance instSecondCountableUnitary (d0 : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d0) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced
    (Matrix.unitaryGroup (Fin d0) ℂ) (Matrix (Fin d0) (Fin d0) ℂ) Subtype.val

private lemma measurable_unitary_entry {d0 : ℕ} (a b : Fin d0) :
    Measurable (fun u : Matrix.unitaryGroup (Fin d0) ℂ => u.1 a b) := by
  have hcont : Continuous (fun u : Matrix.unitaryGroup (Fin d0) ℂ => u.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
  exact hcont.measurable

private lemma measurable_cocycleNat {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R : X → X} (hR : Measurable R)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (m : ℕ) :
    Measurable (cocycleNat R A m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hRm : Measurable (R^[m]) := by
      clear ih
      induction m with
      | zero => exact measurable_id
      | succ k ihk =>
        change Measurable (R^[k] ∘ R)
        exact ihk.comp hR
    change Measurable (fun x => A (R^[m] x) * cocycleNat R A m x)
    exact continuous_mul.measurable.comp ((hA.comp hRm).prodMk ih)

private lemma measurable_cocycleInt {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R R_inv : X → X} (hR : Measurable R) (hR_inv : Measurable R_inv)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (m : ℤ) :
    Measurable (cocycleInt R R_inv A m) := by
  cases m with
  | ofNat n => exact measurable_cocycleNat hR hA n
  | negSucc n =>
    have hRinv_n : Measurable (R_inv^[n + 1]) := by
      induction (n + 1) with
      | zero => exact measurable_id
      | succ k ihk =>
        change Measurable (R_inv^[k] ∘ R_inv)
        exact ihk.comp hR_inv
    change Measurable (fun x => (cocycleNat R A (n + 1) (R_inv^[n + 1] x))⁻¹)
    exact continuous_inv.measurable.comp ((measurable_cocycleNat hR hA (n + 1)).comp hRinv_n)

private def haarProbUnitary (d0 : ℕ) : Measure (Matrix.unitaryGroup (Fin d0) ℂ) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private instance isProbabilityMeasure_haarProbUnitary (d0 : ℕ) :
    IsProbabilityMeasure (haarProbUnitary d0) :=
  ⟨by
    change haarProbUnitary d0 (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
      TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d0) ℂ)) = 1
    exact Measure.haarMeasure_self⟩

private instance isMulLeftInvariant_haarProbUnitary (d0 : ℕ) :
    Measure.IsMulLeftInvariant (haarProbUnitary d0) := by
  dsimp [haarProbUnitary]
  infer_instance

private lemma infinitePi_map_shift {r : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (w : Fin r → ℤ) :
    (Measure.infinitePi (fun _ : Fin r → ℤ => ν)).map
      (fun (ω : (Fin r → ℤ) → α) (z : Fin r → ℤ) => ω (z + w)) =
    Measure.infinitePi (fun _ : Fin r → ℤ => ν) := by
  let shift : ((Fin r → ℤ) → α) → ((Fin r → ℤ) → α) := fun ω z => ω (z + w)
  have hmeas : Measurable shift :=
    measurable_pi_iff.mpr fun z => measurable_pi_apply (z + w)
  refine Measure.eq_infinitePi (fun _ : Fin r → ℤ => ν) fun s t ht => ?_
  have hpi_meas : MeasurableSet (Set.pi (s : Set (Fin r → ℤ)) t) :=
    MeasurableSet.pi s.countable_toSet ht
  rw [Measure.map_apply hmeas hpi_meas]
  let emb : (Fin r → ℤ) ↪ (Fin r → ℤ) := (Equiv.addRight w).toEmbedding
  have hpre : shift ⁻¹' Set.pi (s : Set (Fin r → ℤ)) t =
      Set.pi ((s.map emb : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) (fun z' => t (z' - w)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, shift]
    constructor
    · rintro h z' ⟨z, hz, rfl⟩
      simpa [emb, add_sub_cancel_right] using h z hz
    · intro h z hz
      simpa [emb, add_sub_cancel_right] using h (z + w) ⟨z, hz, rfl⟩
  have ht' : ∀ z' ∈ s.map emb, MeasurableSet (t (z' - w)) := by
    intro z' hz'
    rcases Finset.mem_map.mp hz' with ⟨z, hz, rfl⟩
    simpa [emb, add_sub_cancel_right] using ht z hz
  rw [hpre, Measure.infinitePi_pi _ ht', Finset.prod_map]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp [emb, add_sub_cancel_right]

private lemma gowersNorm_zero_seq (q N : ℕ) (hq : 2 ≤ q) :
    gowersNorm q N (fun _ => 0) = 0 := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  unfold gowersNorm
  simp only [hq0, hq1, ↓reduceIte]
  have hbox0 : gowersBoxSum q N (fun _ => 0) = 0 := by
    unfold gowersBoxSum
    convert mul_zero _
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun h _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin q => false)) ?_
    simp [truncSeq, conjPow_zero]
  rw [hbox0, Complex.zero_re, max_self]
  change (0 : ℝ) ^ (((2 : ℝ) ^ q)⁻¹) = 0
  exact Real.zero_rpow (by positivity)

private lemma gowersNorm_finset_sum_le {ι : Type*} (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (s : Finset ι) (a : ι → ℤ → ℂ) :
    gowersNorm q N (fun n => ∑ i ∈ s, a i n) ≤ ∑ i ∈ s, gowersNorm q N (a i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [gowersNorm_zero_seq q N hq]
  | cons c s hc ih =>
    simp_rw [Finset.sum_cons]
    exact le_trans (lemma_7_a_triangle q N (by omega) hN (a c) (fun n => ∑ i ∈ s, a i n))
      (add_le_add le_rfl ih)

private lemma gowersNorm_nonneg (q N : ℕ) (hq : 2 ≤ q) (a : ℤ → ℂ) :
    0 ≤ gowersNorm q N a := by
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  unfold gowersNorm
  simp only [hq0, hq1, ↓reduceIte]
  exact Real.rpow_nonneg (le_max_left _ _) _

private lemma gowersNorm_pow_eq_boxSum_re (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersNorm q N a) ^ (2 ^ q) = (gowersBoxSum q N a).re := by
  have hnonneg := (lemma_7_a_nonneg q N hq hN a).2
  have hq0 : q ≠ 0 := by omega
  have hq1 : q ≠ 1 := by omega
  unfold gowersNorm
  simp only [hq0, hq1, ↓reduceIte, max_eq_right hnonneg]
  change ((gowersBoxSum q N a).re ^ (((2 : ℝ) ^ q)⁻¹)) ^ (2 ^ q) = (gowersBoxSum q N a).re
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  have hexp : ((2 : ℝ) ^ q)⁻¹ * ((2 ^ q : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  rw [hexp, Real.rpow_one]

private lemma integrable_intervalAvg_sq_polyProd {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {r' k : ℕ}
    (TY : ZrAction r' Y ν) (PY : Fin k → PolyVec r')
    (N : ℕ) (I : Finset ℤ) (hI : IsSubintervalOf N I)
    (fY : Fin k → Y → ℂ) (hfm : ∀ m, Measurable (fY m)) (hfb : ∀ m y, ‖fY m y‖ ≤ 1) :
    Measurable (fun y => ‖intervalAvg N I (polyProd TY.act PY fY y)‖ ^ 2) ∧
    Integrable (fun y => ‖intervalAvg N I (polyProd TY.act PY fY y)‖ ^ 2) ν := by
  have hmeas : Measurable (fun y => ‖intervalAvg N I (polyProd TY.act PY fY y)‖ ^ 2) := by
    refine ((Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _).norm).pow_const 2
    exact Finset.measurable_prod _ fun m _ =>
      (hfm m).comp (TY.mp (evalPolyVec (PY m) n)).measurable
  refine ⟨hmeas, Integrable.of_bound hmeas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hle1 : ‖intervalAvg N I (polyProd TY.act PY fY y)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hIempty : I = ∅ := by
        ext n
        simp only [Finset.notMem_empty, iff_false]
        intro hn
        have := hI.1 n hn
        omega
      simp [intervalAvg, hIempty]
    · unfold intervalAvg
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
        have hsub : I ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
          fun n hn => Finset.mem_Icc.mpr (hI.1 n hn)
        exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
      have hsum : ‖∑ n ∈ I, polyProd TY.act PY fY y n‖ ≤ (I.card : ℝ) := by
        refine le_trans (norm_sum_le _ _) ?_
        have hterm : ∀ n ∈ I, ‖polyProd TY.act PY fY y n‖ ≤ (1 : ℝ) := fun n _ =>
          norm_finset_prod_le_one _ _ fun m _ => hfb m _
        simpa using Finset.sum_le_sum hterm
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ I, polyProd TY.act PY fY y n‖
          ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (le_trans hsum hcard) (inv_nonneg.mpr (le_of_lt hN_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)
  exact pow_le_one₀ (norm_nonneg _) hle1

private lemma measurable_and_integrable_gowersNorm_pow_polyProd {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {r' k : ℕ}
    (TY : ZrAction r' Y ν) (PY : Fin k → PolyVec r')
    (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (fY : Fin k → Y → ℂ) (hfm : ∀ m, Measurable (fY m)) (hfb : ∀ m y, ‖fY m y‖ ≤ 1) :
    Measurable (fun y => (gowersNorm q N (polyProd TY.act PY fY y)) ^ (2 ^ q)) ∧
    Integrable (fun y => (gowersNorm q N (polyProd TY.act PY fY y)) ^ (2 ^ q)) ν := by
  have heq : (fun y => (gowersNorm q N (polyProd TY.act PY fY y)) ^ (2 ^ q)) =
      fun y => (gowersBoxSum q N (polyProd TY.act PY fY y)).re := by
    ext y
    exact gowersNorm_pow_eq_boxSum_re q N hq hN _
  rw [heq]
  have hmeas_box : Measurable (fun y => gowersBoxSum q N (polyProd TY.act PY fY y)) := by
    unfold gowersBoxSum
    refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _
    refine Finset.measurable_sum _ fun h _ => ?_
    refine Finset.measurable_prod _ fun ε _ => ?_
    refine (measurable_conjPow _).comp ?_
    unfold truncSeq
    split_ifs
    · exact Finset.measurable_prod _ fun m _ =>
        (hfm m).comp (TY.mp (evalPolyVec (PY m) (n + boolDot ε h))).measurable
    · exact measurable_const
  have hmeas : Measurable (fun y => (gowersBoxSum q N (polyProd TY.act PY fY y)).re) :=
    Complex.continuous_re.measurable.comp hmeas_box
  let B : ℝ := ((2 * N : ℕ) : ℝ) ^ q
  refine ⟨hmeas, Integrable.of_bound hmeas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun y => ?_)⟩
  rw [Real.norm_eq_abs]
  refine le_trans (Complex.abs_re_le_norm _) ?_
  unfold gowersBoxSum
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  let V_box := Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  have hV_le : (V_box.card : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ q := by
    exact_mod_cast (by
      dsimp [V_box]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ q
      rw [Int.card_Ioo]
      omega : V_box.card ≤ (2 * N) ^ q)
  have hsum_n : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ h ∈ V_box,
        ∏ ε : Fin q → Bool,
          conjPow (boolCard ε) (truncSeq N (polyProd TY.act PY fY y) (n + boolDot ε h))‖ ≤
      (N : ℝ) * (V_box.card : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hn_card : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by simp
    rw [← hn_card, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun n _ => ?_
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ h ∈ V_box,
        ‖∏ ε : Fin q → Bool,
          conjPow (boolCard ε) (truncSeq N (polyProd TY.act PY fY y) (n + boolDot ε h))‖ ≤ (1 : ℝ) := by
      intro h _
      refine norm_finset_prod_le_one _ _ fun ε _ => ?_
      rw [norm_conjPow]
      unfold truncSeq
      split_ifs
      · exact norm_finset_prod_le_one _ _ fun m _ => hfb m _
      · simp
    simpa using Finset.sum_le_sum hterm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc ((N : ℝ) ^ (q + 1))⁻¹ *
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ h ∈ V_box,
            ∏ ε : Fin q → Bool,
              conjPow (boolCard ε) (truncSeq N (polyProd TY.act PY fY y) (n + boolDot ε h))‖
      ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * ((2 * N : ℕ) : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left
          (le_trans hsum_n (mul_le_mul_of_nonneg_left hV_le (le_of_lt hN_pos)))
          (by positivity)
    _ ≤ 1 * ((2 * N : ℕ) : ℝ) ^ q := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [pow_succ, mul_inv]
        have h1 : ((N : ℝ) ^ q)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hN))
        have h2 : (N : ℝ)⁻¹ * (N : ℝ) = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)
        nlinarith [inv_nonneg.mpr (le_of_lt hN_pos)]
    _ = B := one_mul B

end Helpers

/-- Theorem 1(a) & (c) for (a): Universal interval PET-box bound `(4)` with degree-preserving
PET invariance `(6)`. -/
theorem theorem_1_a_c
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m)) :
    ∃ out : SymPETOutput r 0,
      (∀ η η' : Fin out.S_card, η ≠ η' → 1 ≤ degMvPolyVec (out.c η - out.c η')) ∧
      (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
         (T : ZrAction r X μ) (N : ℕ) (_ : 1 ≤ N)
         (I : Finset ℤ) (_ : IsSubintervalOf N I)
         (f : Fin k → X → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m x, ‖f m x‖ ≤ 1),
         (∫ x, ‖intervalAvg N I (polyProd T.act P f x)‖ ^ 2 ∂μ) ^ (2 ^ (out.M + out.L - 1))
         ≤ out.C_Q / (N : ℝ) +
           (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
             ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
               ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                 ‖∫ x, boxProd T.act
                     (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h))
                     u
                     (fun z => ∏ η : Fin out.S_card,
                       conjPow (out.tau η)
                         (f l (T.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z)))
                     x ∂μ‖) ∧
      (∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
        (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
        (∀ η η' : Fin out.S_card, η ≠ η' →
          1 ≤ (compHomMv φ (out.c η - out.c η')).totalDegree)) := by
  let IdxO := { m : Fin k // m ≠ l }
  have _ := hk
  let nO := Fintype.card IdxO
  let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
  let Ql : Fin 1 → ParamPolyVec r 0 := fun _ => liftPolyVec0 (P l)
  let σl : Fin 1 → ℕ := fun _ => 0
  let Qo : Fin nO → ParamPolyVec r 0 := fun b => liftPolyVec0 (P (eO b).1)
  let σo : Fin nO → ℕ := fun _ => 0
  have hI1 : ∀ a : Fin 1, 1 ≤ degN (Ql a) := fun _ => by
    dsimp [Ql]; rw [degN_liftPolyVec0]; exact hPl
  have hI2 : ∀ a : Fin 1, ∀ b : Fin nO, 1 ≤ degN (Ql a - Qo b) := fun _ b => by
    dsimp [Ql, Qo]; rw [liftPolyVec0_sub, degN_liftPolyVec0]
    exact hdiff (eO b).1 (eO b).2
  have hI3 : ∀ a a' : Fin 1, a ≠ a' → Ql a - Ql a' ≠ 0 := fun a a' hne =>
    absurd (Subsingleton.elim a a') hne
  rcases proposition_9_sympet hr (le_refl 1) Ql σl Qo σo hI1 hI2 hI3 with
    ⟨out, hout_bound, hout_inv⟩
  have htrans_inv : ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
      (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
      (∀ η η' : Fin out.S_card, η ≠ η' →
        1 ≤ (compHomMv φ (out.c η - out.c η')).totalDegree) := by
    intro φ ⟨hφPl, _, hφdiff⟩
    have hP1 : ∀ a : Fin 1, (compHomParam φ (Ql a)).natDegree = degN (Ql a) := fun _ => by
      dsimp [Ql]
      rw [compHomParam_liftPolyVec0,
        Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ),
        degN_liftPolyVec0, hφPl]
    have hP2 : ∀ a : Fin 1, ∀ b : Fin nO,
        (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b) := fun _ b => by
      dsimp [Ql, Qo]
      rw [liftPolyVec0_sub, compHomParam_liftPolyVec0,
        Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ),
        degN_liftPolyVec0, (hφdiff (eO b).1 (eO b).2).1]
    have hP3 : ∀ a a' : Fin 1, a ≠ a' →
        (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
        compHomParam φ (Ql a - Ql a') ≠ 0 := fun a a' hne =>
      absurd (Subsingleton.elim a a') hne
    rcases hout_inv φ hP1 hP2 hP3 with ⟨hR_ne, _, hmask⟩
    refine ⟨hR_ne, fun η η' hne => ?_⟩
    have h1 := hmask Fin.elim0 (fun a a' h => absurd (Subsingleton.elim a a') h) η η' hne
    exact le_trans h1 (partialTotalDeg_le_totalDegree _ _)
  refine ⟨out, ?_, ?_, htrans_inv⟩
  · intro η η' hne
    rcases exists_isPolyTransverse P l hPl hdiff with ⟨φ₀, hφ₀⟩
    exact le_trans ((htrans_inv φ₀ hφ₀).2 η η' hne)
      (totalDegree_compHomMv_le_degMvPolyVec φ₀ _)
  · intro X _ μ _ T N hN I hI f hfm hfb
    have hbound := hout_bound X μ T N hN Fin.elim0 I hI (f l) (hfm l) (hfb l)
      (fun b => f (eO b).1) (fun b => hfm (eO b).1) (fun b => hfb (eO b).1)
    have hprod_eq : ∀ x : X, ∀ n : ℤ,
        (∏ a : Fin 1, conjPow (σl a) (f l (T.act (evalParamPolyVec (Ql a) n Fin.elim0) x))) *
        (∏ b : Fin nO, conjPow (σo b)
          (f (eO b).1 (T.act (evalParamPolyVec (Qo b) n Fin.elim0) x))) =
        polyProd T.act P f x n := by
      intro x n
      dsimp [Ql, Qo, σl, σo, polyProd]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        conjPow, Nat.zero_mod, ↓reduceIte, evalParamPolyVec_liftPolyVec0]
      have heqO : (∏ b : Fin nO, f (eO b).1 (T.act (evalPolyVec (P (eO b).1) n) x)) =
          ∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x) := by
        rw [Fintype.prod_equiv eO _ (fun m : IdxO => f m.1 (T.act (evalPolyVec (P m.1) n) x))
          (fun _ => rfl)]
        symm
        refine Finset.prod_subtype (Finset.univ.erase l) ?_
          (fun m => f m (T.act (evalPolyVec (P m) n) x))
        intro m
        simp [Finset.mem_erase]
      rw [heqO]
      exact Finset.mul_prod_erase Finset.univ
        (fun m => f m (T.act (evalPolyVec (P m) n) x)) (Finset.mem_univ l)
    have havg_eq : ∀ x : X,
        intervalAvg N I (fun n =>
          (∏ a : Fin 1, conjPow (σl a) (f l (T.act (evalParamPolyVec (Ql a) n Fin.elim0) x))) *
          (∏ b : Fin nO, conjPow (σo b)
            (f (eO b).1 (T.act (evalParamPolyVec (Qo b) n Fin.elim0) x)))) =
        intervalAvg N I (polyProd T.act P f x) := by
      intro x
      congr 1
      ext n
      exact hprod_eq x n
    simpa only [havg_eq] using hbound

/-- Theorem 1(b) & (c) for (b): Finite-interval Gowers moment bound `(5)` for every `s ≥ 1`
with degree-preserving PET invariance `(6)`. -/
theorem theorem_1_b_c
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ out : SymPETOutput r (s + 1),
      (∀ η η' : Fin out.S_card, η ≠ η' → 1 ≤ degMvPolyVec (out.c η - out.c η')) ∧
      (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
         (T : ZrAction r X μ) (N : ℕ) (_ : 1 ≤ N)
         (f : Fin k → X → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m x, ‖f m x‖ ≤ 1),
         (∫ x, (gowersNorm (s + 1) N (polyProd T.act P f x)) ^ (2 ^ (s + 1)) ∂μ)
           ^ (2 ^ (out.M + out.L))
         ≤ out.C_Q / (N : ℝ) +
           (out.C_Q / (N : ℝ) ^ (s + 1 + out.M + out.L)) *
             ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
               ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                 ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                   ‖∫ x, boxProd T.act
                       (fun j => evalMvPolyVec (out.R j) (appendVec v h))
                       u
                       (fun z => ∏ η : Fin out.S_card,
                         conjPow (out.tau η)
                           (f l (T.act (evalMvPolyVec (out.c η) (appendVec v h)) z)))
                       x ∂μ‖) ∧
      (∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
        (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
        (∀ η η' : Fin out.S_card, η ≠ η' →
          1 ≤ (compHomMv φ (out.c η - out.c η')).totalDegree)) := by
  let q := s + 1
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  let Cube := Fin q → Bool
  let IdxO := { m : Fin k // m ≠ l } × Cube
  have _ := hk
  let nL := Fintype.card Cube
  let nO := Fintype.card IdxO
  have hnL : 1 ≤ nL := by
    dsimp [nL, Cube]
    have : Nonempty (Fin q → Bool) := ⟨fun _ => false⟩
    exact Fintype.card_pos
  let eL : Fin nL ≃ Cube := (Fintype.equivFin Cube).symm
  let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
  let Ql : Fin nL → ParamPolyVec r q := fun a => shiftParamPolyVec (P l) (eL a)
  let σl : Fin nL → ℕ := fun a => boolCard (eL a)
  let Qo : Fin nO → ParamPolyVec r q := fun b => shiftParamPolyVec (P (eO b).1.1) (eO b).2
  let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
  -- Verify (P1)-(P3) and mask nonconstancy for every polynomially l-transverse φ
  have hP_all : ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
      (∀ a : Fin nL, (compHomParam φ (Ql a)).natDegree = degN (Ql a) ∧ 1 ≤ degN (Ql a)) ∧
      (∀ a : Fin nL, ∀ b : Fin nO,
        (compHomParam φ (Ql a - Qo b)).natDegree = degN (Ql a - Qo b) ∧
        1 ≤ degN (Ql a - Qo b)) ∧
      (∀ a a' : Fin nL, a ≠ a' →
        (compHomParam φ (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
        compHomParam φ (Ql a - Ql a') ≠ 0 ∧
        (1 ≤ degN (Ql a - Ql a') ∨
          1 ≤ partialTotalDeg (fun _ : Fin q => true) ((compHomParam φ (Ql a - Ql a')).coeff 0))) := by
    intro φ ⟨hφPl, hd_l, hφdiff⟩
    let d_l := degPolyVec (P l)
    have hd_l_pos : 1 ≤ d_l := hd_l
    have hpφ_lead : (compHom φ (P l)).coeff d_l ≠ 0 := by
      have hne : compHom φ (P l) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hφPl; omega
      have := Polynomial.leadingCoeff_ne_zero.mpr hne
      rwa [Polynomial.leadingCoeff, hφPl] at this
    refine ⟨?_, ?_, ?_⟩
    · -- (P1)
      intro a
      have hdeg_le : degN (Ql a) ≤ d_l := by
        refine degN_le_of_forall (Ql a) d_l fun c => ?_
        dsimp [Ql, shiftParamPolyVec]
        rw [shiftPoly_natDegree]
        exact natDegree_le_degPolyVec (P l) c
      have hcomp_deg : (compHomParam φ (Ql a)).natDegree = d_l := by
        dsimp [Ql]
        rw [compHomParam_shift, shiftPoly_natDegree, hφPl]
      have hdeg_ge : d_l ≤ degN (Ql a) := by
        rw [← hcomp_deg]
        exact natDegree_compHomParam_le φ (Ql a)
      have heq : degN (Ql a) = d_l := le_antisymm hdeg_le hdeg_ge
      exact ⟨by rw [hcomp_deg, heq], by rw [heq]; exact hd_l_pos⟩
    · -- (P2)
      intro a b
      let m := (eO b).1.1
      have hml : m ≠ l := (eO b).1.2
      let ε := eL a
      let ε' := (eO b).2
      let d_m := degPolyVec (P m)
      let d_diff := degPolyVec (P l - P m)
      have hd_diff_pos : 1 ≤ d_diff := (hφdiff m hml).2
      have hφ_diff_deg : (compHom φ (P l - P m)).natDegree = d_diff := (hφdiff m hml).1
      let d_max := max d_l d_m
      have hd_diff_le_max : d_diff ≤ d_max := by
        unfold d_diff degPolyVec
        refine Finset.sup_le fun c _ => ?_
        refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
        exact max_le_max (natDegree_le_degPolyVec (P l) c) (natDegree_le_degPolyVec (P m) c)
      have hdecomp : ∀ (f1 f2 : Polynomial ℤ),
          shiftPoly f1 (dotMvPoly ε) - shiftPoly f2 (dotMvPoly ε') =
            (f1 - f2).map MvPolynomial.C +
            (shiftPoly f1 (dotMvPoly ε) - f1.map MvPolynomial.C) -
            (shiftPoly f2 (dotMvPoly ε') - f2.map MvPolynomial.C) := by
        intro f1 f2
        rw [Polynomial.map_sub]
        ring
      by_cases hcase : d_diff = d_max
      · -- Leading difference degree equals max(d_l, d_m)
        have hvec_le : degN (Ql a - Qo b) ≤ d_max := by
          refine degN_le_of_forall (Ql a - Qo b) d_max fun c => ?_
          change (shiftPoly (P l c) (dotMvPoly ε) - shiftPoly (P m c) (dotMvPoly ε')).natDegree ≤ d_max
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro r_idx hr_idx
          have hdiff_c : (P l c - P m c).coeff r_idx = 0 :=
            coeff_eq_zero_of_degPolyVec_lt (P l - P m) (by omega) c
          rw [hdecomp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_map,
            hdiff_c, map_zero,
            (shiftPoly_sub_map_coeff (P l c) (dotMvPoly ε) d_max
              (le_trans (natDegree_le_degPolyVec (P l) c) (le_max_left _ _))).1 r_idx (le_of_lt hr_idx),
            (shiftPoly_sub_map_coeff (P m c) (dotMvPoly ε') d_max
              (le_trans (natDegree_le_degPolyVec (P m) c) (le_max_right _ _))).1 r_idx (le_of_lt hr_idx)]
          simp
        have hcomp_coeff : (compHomParam φ (Ql a - Qo b)).coeff d_max ≠ 0 := by
          rw [compHomParam_sub]
          dsimp [Ql, Qo]
          rw [compHomParam_shift, compHomParam_shift]
          change (shiftPoly (compHom φ (P l)) (dotMvPoly ε) -
            shiftPoly (compHom φ (P m)) (dotMvPoly ε')).coeff d_max ≠ 0
          rw [hdecomp, Polynomial.coeff_sub, Polynomial.coeff_add, ← compHom_sub,
            Polynomial.coeff_map,
            (shiftPoly_sub_map_coeff (compHom φ (P l)) (dotMvPoly ε) d_max
              (le_trans (natDegree_compHom_le φ (P l)) (le_max_left _ _))).1 d_max le_rfl,
            (shiftPoly_sub_map_coeff (compHom φ (P m)) (dotMvPoly ε') d_max
              (le_trans (natDegree_compHom_le φ (P m)) (le_max_right _ _))).1 d_max le_rfl,
            add_zero, sub_zero]
          have hne_diff : compHom φ (P l - P m) ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hφ_diff_deg; omega
          have hlead := Polynomial.leadingCoeff_ne_zero.mpr hne_diff
          rw [Polynomial.leadingCoeff, hφ_diff_deg, hcase] at hlead
          intro hC
          exact hlead (MvPolynomial.C_injective (Fin q) ℤ (by simpa only [map_zero] using hC))
        have hcomp_ge : d_max ≤ (compHomParam φ (Ql a - Qo b)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero hcomp_coeff
        have hcomp_le := natDegree_compHomParam_le φ (Ql a - Qo b)
        exact ⟨by omega, by omega⟩
      · -- d_diff < d_max: top degree cancels, so d_l = d_m = d_max ≥ 2
        have hlt : d_diff < d_max := lt_of_le_of_ne hd_diff_le_max hcase
        have hd_max_ge2 : 2 ≤ d_max := by omega
        by_cases hε : ε = ε'
        · -- Same cube vertex: Ql a - Qo b = shiftParamPolyVec (P l - P m) ε
          have hsub_eq : Ql a - Qo b = shiftParamPolyVec (P l - P m) ε := by
            ext c : 1
            change shiftPoly (P l c) (dotMvPoly ε) - shiftPoly (P m c) (dotMvPoly ε') =
              shiftPoly (P l c - P m c) (dotMvPoly ε)
            rw [← hε, ← shiftPoly_sub]
          rw [hsub_eq]
          have hdeg_le : degN (shiftParamPolyVec (P l - P m) ε) ≤ d_diff := by
            refine degN_le_of_forall _ d_diff fun c => ?_
            dsimp [shiftParamPolyVec]
            rw [shiftPoly_natDegree]
            exact natDegree_le_degPolyVec (P l - P m) c
          have hcomp_deg : (compHomParam φ (shiftParamPolyVec (P l - P m) ε)).natDegree = d_diff := by
            rw [compHomParam_shift, shiftPoly_natDegree, hφ_diff_deg]
          have hdeg_ge : d_diff ≤ degN (shiftParamPolyVec (P l - P m) ε) := by
            rw [← hcomp_deg]
            exact natDegree_compHomParam_le φ _
          exact ⟨by omega, by omega⟩
        · -- Distinct cube vertices: degree drops to d_max - 1 ≥ 1
          have hcoeff_eq : ∀ c : Fin r, (P l c).coeff d_max = (P m c).coeff d_max := by
            intro c
            have h0 : ((P l - P m) c).coeff d_max = 0 :=
              coeff_eq_zero_of_degPolyVec_lt (P l - P m) hlt c
            simp only [Pi.sub_apply, Polynomial.coeff_sub] at h0
            linarith
          have hdl_eq : d_l = d_max := by
            by_contra hne_dl
            have hdl_lt : d_l < d_max := lt_of_le_of_ne (le_max_left _ _) hne_dl
            have hdm_eq : d_m = d_max := by dsimp [d_max] at hdl_lt ⊢; omega
            have hPm_nonconst : IsNonconstPolyVec (P m) := by
              unfold IsNonconstPolyVec; dsimp [d_m] at hdm_eq; omega
            have hlead_Pm : leadPolyVec (P m) ≠ 0 := leadPolyVec_ne_zero (P m) hPm_nonconst
            apply hlead_Pm
            ext c
            unfold leadPolyVec
            change (P m c).coeff d_m = 0
            rw [hdm_eq, ← hcoeff_eq c]
            exact coeff_eq_zero_of_degPolyVec_lt (P l) hdl_lt c
          have hvec_le : degN (Ql a - Qo b) ≤ d_max - 1 := by
            refine degN_le_of_forall (Ql a - Qo b) (d_max - 1) fun c => ?_
            change (shiftPoly (P l c) (dotMvPoly ε) - shiftPoly (P m c) (dotMvPoly ε')).natDegree ≤
              d_max - 1
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro r_idx hr_idx
            have hr_max : d_max ≤ r_idx := by omega
            have hdiff_c : (P l c - P m c).coeff r_idx = 0 :=
              coeff_eq_zero_of_degPolyVec_lt (P l - P m) (lt_of_lt_of_le hlt hr_max) c
            rw [hdecomp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_map,
              hdiff_c, map_zero,
              (shiftPoly_sub_map_coeff (P l c) (dotMvPoly ε) d_max
                (le_trans (natDegree_le_degPolyVec (P l) c) (le_max_left _ _))).1 r_idx hr_max,
              (shiftPoly_sub_map_coeff (P m c) (dotMvPoly ε') d_max
                (le_trans (natDegree_le_degPolyVec (P m) c) (le_max_right _ _))).1 r_idx hr_max]
            simp
          have hcomp_coeff : (compHomParam φ (Ql a - Qo b)).coeff (d_max - 1) ≠ 0 := by
            rw [compHomParam_sub]
            dsimp [Ql, Qo]
            rw [compHomParam_shift, compHomParam_shift]
            change (shiftPoly (compHom φ (P l)) (dotMvPoly ε) -
              shiftPoly (compHom φ (P m)) (dotMvPoly ε')).coeff (d_max - 1) ≠ 0
            rw [hdecomp, Polynomial.coeff_sub, Polynomial.coeff_add, ← compHom_sub,
              Polynomial.coeff_map,
              (shiftPoly_sub_map_coeff (compHom φ (P l)) (dotMvPoly ε) d_max
                (le_trans (natDegree_compHom_le φ (P l)) (le_max_left _ _))).2 (by omega),
              (shiftPoly_sub_map_coeff (compHom φ (P m)) (dotMvPoly ε') d_max
                (le_trans (natDegree_compHom_le φ (P m)) (le_max_right _ _))).2 (by omega)]
            have hφ_top_eq : (compHom φ (P m)).coeff d_max = (compHom φ (P l)).coeff d_max := by
              have h0 : (compHom φ (P l - P m)).coeff d_max = 0 := by
                apply Polynomial.coeff_eq_zero_of_natDegree_lt
                rw [hφ_diff_deg]; exact hlt
              rw [compHom_sub, Polynomial.coeff_sub] at h0
              linarith
            rw [hφ_top_eq]
            have hrew : MvPolynomial.C ((compHom φ (P l - P m)).coeff (d_max - 1)) +
                MvPolynomial.C ((d_max : ℤ) * (compHom φ (P l)).coeff d_max) * dotMvPoly ε -
                MvPolynomial.C ((d_max : ℤ) * (compHom φ (P l)).coeff d_max) * dotMvPoly ε' =
              MvPolynomial.C ((compHom φ (P l - P m)).coeff (d_max - 1)) +
                MvPolynomial.C ((d_max : ℤ) * (compHom φ (P l)).coeff d_max) *
                  (dotMvPoly ε - dotMvPoly ε') := by ring
            rw [hrew]
            have hb_ne : (d_max : ℤ) * (compHom φ (P l)).coeff d_max ≠ 0 := by
              rw [← hdl_eq]
              exact mul_ne_zero (by omega) hpφ_lead
            exact (ne_zero_and_partialTotalDeg_of_dotMvPoly_sub _ _ hb_ne ε ε' hε).1
          have hcomp_ge : d_max - 1 ≤ (compHomParam φ (Ql a - Qo b)).natDegree :=
            Polynomial.le_natDegree_of_ne_zero hcomp_coeff
          have hcomp_le := natDegree_compHomParam_le φ (Ql a - Qo b)
          exact ⟨by omega, by omega⟩
    · -- (P3) and mask nonconstancy
      intro a a' hne
      let ε := eL a
      let ε' := eL a'
      have hε : ε ≠ ε' := fun h => hne (eL.injective h)
      have hdecomp_same : ∀ (f1 : Polynomial ℤ),
          shiftPoly f1 (dotMvPoly ε) - shiftPoly f1 (dotMvPoly ε') =
            (shiftPoly f1 (dotMvPoly ε) - f1.map MvPolynomial.C) -
            (shiftPoly f1 (dotMvPoly ε') - f1.map MvPolynomial.C) := by
        intro f1; ring
      have hvec_le : degN (Ql a - Ql a') ≤ d_l - 1 := by
        refine degN_le_of_forall (Ql a - Ql a') (d_l - 1) fun c => ?_
        change (shiftPoly (P l c) (dotMvPoly ε) - shiftPoly (P l c) (dotMvPoly ε')).natDegree ≤
          d_l - 1
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro r_idx hr_idx
        have hr_dl : d_l ≤ r_idx := by omega
        rw [hdecomp_same, Polynomial.coeff_sub,
          (shiftPoly_sub_map_coeff (P l c) (dotMvPoly ε) d_l
            (natDegree_le_degPolyVec (P l) c)).1 r_idx hr_dl,
          (shiftPoly_sub_map_coeff (P l c) (dotMvPoly ε') d_l
            (natDegree_le_degPolyVec (P l) c)).1 r_idx hr_dl, sub_zero]
      have hcoeff_top : (compHomParam φ (Ql a - Ql a')).coeff (d_l - 1) =
          MvPolynomial.C 0 + MvPolynomial.C ((d_l : ℤ) * (compHom φ (P l)).coeff d_l) *
            (dotMvPoly ε - dotMvPoly ε') := by
        rw [compHomParam_sub]
        dsimp [Ql]
        rw [compHomParam_shift, compHomParam_shift]
        change (shiftPoly (compHom φ (P l)) (dotMvPoly ε) -
          shiftPoly (compHom φ (P l)) (dotMvPoly ε')).coeff (d_l - 1) = _
        rw [hdecomp_same, Polynomial.coeff_sub,
          (shiftPoly_sub_map_coeff (compHom φ (P l)) (dotMvPoly ε) d_l
            (natDegree_compHom_le φ (P l))).2 hd_l_pos,
          (shiftPoly_sub_map_coeff (compHom φ (P l)) (dotMvPoly ε') d_l
            (natDegree_compHom_le φ (P l))).2 hd_l_pos]
        simp [mul_sub]
      have hb_ne : (d_l : ℤ) * (compHom φ (P l)).coeff d_l ≠ 0 :=
        mul_ne_zero (by omega) hpφ_lead
      have hpair := ne_zero_and_partialTotalDeg_of_dotMvPoly_sub 0 _ hb_ne ε ε' hε
      have hcomp_coeff_ne : (compHomParam φ (Ql a - Ql a')).coeff (d_l - 1) ≠ 0 := by
        rw [hcoeff_top]; exact hpair.1
      have hcomp_ge : d_l - 1 ≤ (compHomParam φ (Ql a - Ql a')).natDegree :=
        Polynomial.le_natDegree_of_ne_zero hcomp_coeff_ne
      have hcomp_le := natDegree_compHomParam_le φ (Ql a - Ql a')
      have hdeg_eq1 : degN (Ql a - Ql a') = d_l - 1 := by omega
      have hdeg_eq2 : (compHomParam φ (Ql a - Ql a')).natDegree = d_l - 1 := by omega
      refine ⟨by omega, fun h0 => hcomp_coeff_ne (by simp [h0]), ?_⟩
      by_cases hdl2 : 2 ≤ d_l
      · left; omega
      · right
        have hdl1 : d_l - 1 = 0 := by omega
        rw [← hdl1, hcoeff_top]
        exact hpair.2
  -- Deduce (I1)-(I3) using exists_isPolyTransverse
  rcases exists_isPolyTransverse P l hPl hdiff with ⟨φ₀, hφ₀⟩
  rcases hP_all φ₀ hφ₀ with ⟨hP1_0, hP2_0, hP3_0⟩
  have hI1 : ∀ a : Fin nL, 1 ≤ degN (Ql a) := fun a => (hP1_0 a).2
  have hI2 : ∀ a : Fin nL, ∀ b : Fin nO, 1 ≤ degN (Ql a - Qo b) := fun a b => (hP2_0 a b).2
  have hI3 : ∀ a a' : Fin nL, a ≠ a' → Ql a - Ql a' ≠ 0 := by
    intro a a' hne h0
    apply (hP3_0 a a' hne).2.1
    rw [h0]
    simp [compHomParam]
  rcases proposition_9_sympet hr hnL Ql σl Qo σo hI1 hI2 hI3 with
    ⟨out0, hout0_bound, hout0_inv⟩
  -- Scale C_Q by 2^{(s+1) * 2^{M + L}} for the (2N)^{s+1} discrete Jensen average
  let scale : ℝ := (2 : ℝ) ^ (q * 2 ^ (out0.M + out0.L))
  have hscale_pos : 0 < scale := by positivity
  let out : SymPETOutput r q :=
    { out0 with
      C_Q := scale * out0.C_Q
      hC := mul_pos hscale_pos out0.hC }
  have htrans_inv : ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
      (∀ j : Fin out.L, compHomMv φ (out.R j) ≠ 0) ∧
      (∀ η η' : Fin out.S_card, η ≠ η' →
        1 ≤ (compHomMv φ (out.c η - out.c η')).totalDegree) := by
    intro φ hφ
    rcases hP_all φ hφ with ⟨hP1, hP2, hP3⟩
    rcases hout0_inv φ (fun a => (hP1 a).1) (fun a b => (hP2 a b).1)
      (fun a a' hne => ⟨(hP3 a a' hne).1, (hP3 a a' hne).2.1⟩) with ⟨hR_ne, _, hmask⟩
    refine ⟨hR_ne, fun η η' hne => ?_⟩
    have h1 := hmask (fun _ => true) (fun a a' h => (hP3 a a' h).2.2) η η' hne
    exact le_trans h1 (partialTotalDeg_le_totalDegree _ _)
  refine ⟨out, ?_, ?_, htrans_inv⟩
  · intro η η' hne
    exact le_trans ((htrans_inv φ₀ hφ₀).2 η η' hne)
      (totalDegree_compHomMv_le_degMvPolyVec φ₀ _)
  · intro X _ μ _ T N hN f hfm hfb
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    let V_box : Finset (Fin q → ℤ) :=
      Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ))
    let I_sub : (Fin q → ℤ) → Finset ℤ := fun v =>
      (Finset.Icc (1 : ℤ) (N : ℤ)).filter
        (fun n => ∀ ε : Cube, (1 : ℤ) ≤ n + boolDot ε v ∧ n + boolDot ε v ≤ (N : ℤ))
    have hI_sub : ∀ v : Fin q → ℤ, IsSubintervalOf N (I_sub v) := by
      intro v
      refine ⟨fun n hn => (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1), ?_⟩
      intro a ha b hb c hac hcb
      rcases Finset.mem_filter.mp ha with ⟨haI, haε⟩
      rcases Finset.mem_filter.mp hb with ⟨hbI, hbε⟩
      rw [Finset.mem_Icc] at haI hbI
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun ε => ?_⟩
      have h1 := (haε ε).1
      have h2 := (hbε ε).2
      omega
    -- Define the inner interval average g_v(x) for each v
    let g_v : (Fin q → ℤ) → X → ℂ := fun v x =>
      intervalAvg N (I_sub v) (fun n =>
        ∏ ε : Cube, conjPow (boolCard ε) (polyProd T.act P f x (n + boolDot ε v)))
    -- Pointwise identity between g_v and the SymbolicPET integrand
    have hg_v_sym : ∀ (v : Fin q → ℤ) (x : X),
        g_v v x = intervalAvg N (I_sub v) (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (f l (T.act (evalParamPolyVec (Ql a) n v) x))) *
          (∏ b : Fin nO, conjPow (σo b)
            (f (eO b).1.1 (T.act (evalParamPolyVec (Qo b) n v) x)))) := by
      intro v x
      dsimp [g_v]
      congr 1
      ext n
      dsimp [polyProd]
      simp_rw [conjPow_prod]
      rw [Finset.prod_comm]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun m => ∏ ε : Cube, conjPow (boolCard ε) (f m (T.act (evalPolyVec (P m) (n + boolDot ε v)) x)))
        (Finset.mem_univ l)]
      congr 1
      · symm
        rw [Fintype.prod_equiv eL _
          (fun ε : Cube => conjPow (boolCard ε) (f l (T.act (evalPolyVec (P l) (n + boolDot ε v)) x)))
          (fun a => by dsimp [Ql, σl]; rw [evalParamPolyVec_shift])]
      · symm
        rw [Fintype.prod_equiv eO _
          (fun p : IdxO => conjPow (boolCard p.2)
            (f p.1.1 (T.act (evalPolyVec (P p.1.1) (n + boolDot p.2 v)) x)))
          (fun b => by dsimp [Qo, σo]; rw [evalParamPolyVec_shift])]
        rw [Fintype.prod_prod_type]
        dsimp only
        symm
        refine Finset.prod_subtype (Finset.univ.erase l) ?_
          (fun m => ∏ ε : Cube, conjPow (boolCard ε)
            (f m (T.act (evalPolyVec (P m) (n + boolDot ε v)) x)))
        intro m
        simp [Finset.mem_erase]
    -- Measurability and bound ‖g_v v x‖ ≤ 1
    have hg_v_meas : ∀ v : Fin q → ℤ, Measurable (g_v v) := by
      intro v
      dsimp [g_v, intervalAvg, polyProd]
      refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _
      refine Finset.measurable_prod _ fun ε _ => ?_
      refine (measurable_conjPow _).comp ?_
      exact Finset.measurable_prod _ fun m _ =>
        (hfm m).comp (T.mp (evalPolyVec (P m) (n + boolDot ε v))).measurable
    have hg_v_bdd : ∀ (v : Fin q → ℤ) (x : X), ‖g_v v x‖ ≤ 1 := by
      intro v x
      dsimp [g_v, intervalAvg]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : ((I_sub v).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
      have hsum_le : ‖∑ n ∈ I_sub v,
          ∏ ε : Cube, conjPow (boolCard ε) (polyProd T.act P f x (n + boolDot ε v))‖ ≤
          ((I_sub v).card : ℝ) := by
        refine le_trans (norm_sum_le _ _) ?_
        have h1 : ∀ n ∈ I_sub v,
            ‖∏ ε : Cube, conjPow (boolCard ε) (polyProd T.act P f x (n + boolDot ε v))‖ ≤ (1 : ℝ) := by
          intro n _
          refine norm_finset_prod_le_one _ _ fun ε _ => ?_
          rw [norm_conjPow]
          exact norm_finset_prod_le_one _ _ fun m _ => hfb m _
        simpa using Finset.sum_le_sum h1
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ I_sub v,
            ∏ ε : Cube, conjPow (boolCard ε) (polyProd T.act P f x (n + boolDot ε v))‖
          ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_le hcard) (inv_nonneg.mpr (le_of_lt hN_pos))
        _ = 1 := inv_mul_cancel₀ hN_ne
    -- Pointwise Gowers norm^(2^q) = ((N : ℝ)^q)⁻¹ * ∑ v ∈ V_box, (g_v v x).re
    have hgowers_eq : ∀ x : X,
        (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) =
          ((N : ℝ) ^ q)⁻¹ * ∑ v ∈ V_box, (g_v v x).re := by
      intro x
      let a := polyProd T.act P f x
      rw [gowersNorm_pow_eq_boxSum_re q N hq2 hN a]
      have hbox_eq : gowersBoxSum q N a =
          (((N : ℂ) ^ q)⁻¹) * ∑ v ∈ V_box, g_v v x := by
        unfold gowersBoxSum
        rw [Finset.sum_comm]
        have hpow_split : ((N : ℂ) ^ (q + 1))⁻¹ = ((N : ℂ) ^ q)⁻¹ * (N : ℂ)⁻¹ := by
          rw [pow_succ, mul_inv]
        rw [hpow_split, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [g_v, intervalAvg, I_sub]
        congr 1
        have hfilt : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε : Cube, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε v))) =
          ∑ n ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter
              (fun n => ∀ ε : Cube, (1 : ℤ) ≤ n + boolDot ε v ∧ n + boolDot ε v ≤ (N : ℤ)),
            ∏ ε : Cube, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε v)) := by
          symm
          refine Finset.sum_filter_of_ne fun n _ hne_prod ε => ?_
          by_contra hnot
          apply hne_prod
          refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
          unfold truncSeq
          simp [hnot, conjPow_zero]
        rw [hfilt]
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Finset.mem_filter.mp hn with ⟨_, hall⟩
        refine Finset.prod_congr rfl fun ε _ => ?_
        unfold truncSeq
        have hε := hall ε
        simp [hε, a]
      rw [hbox_eq]
      have hcast : ((N : ℂ) ^ q)⁻¹ = ((((N : ℝ) ^ q)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    -- Integrate both sides and bound by Cauchy-Schwarz + discrete Jensen
    have hint_re : ∀ v ∈ V_box, Integrable (fun x => (g_v v x).re) μ := by
      intro v _
      refine Integrable.of_bound (Complex.continuous_re.measurable.comp (hg_v_meas v)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact le_trans (Complex.abs_re_le_norm _) (hg_v_bdd v x)
    have hint_norm : ∀ v ∈ V_box, Integrable (fun x => ‖g_v v x‖) μ := by
      intro v _
      refine Integrable.of_bound (hg_v_meas v).norm.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hg_v_bdd v x
    have hE_nonneg : 0 ≤ ∫ x, (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) ∂μ :=
      integral_nonneg fun x => pow_nonneg (gowersNorm_nonneg q N hq2 _) _
    have hE_eq : ∫ x, (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) ∂μ =
        ((N : ℝ) ^ q)⁻¹ * ∑ v ∈ V_box, ∫ x, (g_v v x).re ∂μ := by
      simp_rw [hgowers_eq]
      rw [integral_const_mul, integral_finset_sum_real μ V_box _ hint_re]
    let K : ℕ := (2 * N) ^ q
    have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
    have hV_card : V_box.card ≤ K := by
      dsimp [V_box, K]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine Nat.pow_le_pow_left ?_ q
      rw [Int.card_Ioo]
      omega
    have hE_le : ∫ x, (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) ∂μ ≤
        (2 : ℝ) ^ q * ((K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ) := by
      rw [hE_eq]
      have hK_eq : (2 : ℝ) ^ q * (K : ℝ)⁻¹ = ((N : ℝ) ^ q)⁻¹ := by
        dsimp [K]
        push_cast
        rw [mul_pow]
        field_simp [hN_ne]
      rw [← mul_assoc, hK_eq]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity)
      refine integral_mono (hint_re v hv) (hint_norm v hv) fun x => ?_
      exact le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    -- Raise to 2 ^ (out.M + out.L) = 2 * 2 ^ (out.M + out.L - 1)
    have hML_pos : 1 ≤ out0.M + out0.L := by have := out0.hL; omega
    have hpow_split_ML : 2 ^ (out0.M + out0.L) = 2 * 2 ^ (out0.M + out0.L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hML_pos, pow_succ']
    have havg_nonneg : 0 ≤ (K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => integral_nonneg fun _ => norm_nonneg _)
    have hstep1 : ((K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ) ^ 2 ≤
        (K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ^ 2 ∂μ := by
      refine le_trans (finset_avg_sq_le V_box K hV_card hK1 _) ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
      exact sq_integral_le_integral_sq μ (fun x => ‖g_v v x‖) (hg_v_meas v).norm 1
        (fun x => by rw [abs_of_nonneg (norm_nonneg _)]; exact hg_v_bdd v x)
    have hstep2 : (((K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ) ^ 2) ^ (2 ^ (out0.M + out0.L - 1)) ≤
        (K : ℝ)⁻¹ * ∑ v ∈ V_box, (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1)) := by
      refine le_trans (pow_le_pow_left₀ (sq_nonneg _) hstep1 _) ?_
      exact finset_avg_pow_two_pow_le V_box K hV_card hK1 _
        (fun v _ => integral_nonneg fun _ => sq_nonneg _) (out0.M + out0.L - 1)
    have hE_pow : (∫ x, (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) ∂μ) ^ (2 ^ (out0.M + out0.L)) ≤
        scale * ((K : ℝ)⁻¹ * ∑ v ∈ V_box, (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1))) := by
      calc (∫ x, (gowersNorm q N (polyProd T.act P f x)) ^ (2 ^ q) ∂μ) ^ (2 ^ (out0.M + out0.L))
          ≤ ((2 : ℝ) ^ q * ((K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ)) ^ (2 ^ (out0.M + out0.L)) :=
            pow_le_pow_left₀ hE_nonneg hE_le _
        _ = scale * (((K : ℝ)⁻¹ * ∑ v ∈ V_box, ∫ x, ‖g_v v x‖ ∂μ) ^ 2) ^ (2 ^ (out0.M + out0.L - 1)) := by
            rw [mul_pow, ← pow_mul]
            congr 1
            rw [hpow_split_ML, pow_mul]
        _ ≤ scale * ((K : ℝ)⁻¹ * ∑ v ∈ V_box, (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1))) :=
            mul_le_mul_of_nonneg_left hstep2 (le_of_lt hscale_pos)
    -- Apply Proposition 9 for each v ∈ V_box
    let BoxSum : (Fin q → ℤ) → ℝ := fun v =>
      ∑ h ∈ Fintype.piFinset (fun _ : Fin out0.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
        ∑ u ∈ Fintype.piFinset (fun _ : Fin out0.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ‖∫ x, boxProd T.act
              (fun j => evalMvPolyVec (out0.R j) (appendVec v h))
              u
              (fun z => ∏ η : Fin out0.S_card,
                conjPow (out0.tau η)
                  (f l (T.act (evalMvPolyVec (out0.c η) (appendVec v h)) z)))
              x ∂μ‖
    have hprop_v : ∀ v ∈ V_box,
        (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1)) ≤
          out0.C_Q / (N : ℝ) + (out0.C_Q / (N : ℝ) ^ (out0.M + out0.L)) * BoxSum v := by
      intro v _
      have hb := hout0_bound X μ T N hN v (I_sub v) (hI_sub v) (f l) (hfm l) (hfb l)
        (fun b => f (eO b).1.1) (fun b => hfm (eO b).1.1) (fun b => hfb (eO b).1.1)
      simpa only [← hg_v_sym v] using hb
    have hsum_prop : (K : ℝ)⁻¹ * ∑ v ∈ V_box, (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1)) ≤
        out0.C_Q / (N : ℝ) +
          (out0.C_Q / (N : ℝ) ^ (q + out0.M + out0.L)) * ∑ v ∈ V_box, BoxSum v := by
      calc (K : ℝ)⁻¹ * ∑ v ∈ V_box, (∫ x, ‖g_v v x‖ ^ 2 ∂μ) ^ (2 ^ (out0.M + out0.L - 1))
          ≤ (K : ℝ)⁻¹ * ∑ v ∈ V_box,
              (out0.C_Q / (N : ℝ) + (out0.C_Q / (N : ℝ) ^ (out0.M + out0.L)) * BoxSum v) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hprop_v) (by positivity)
        _ = ((K : ℝ)⁻¹ * (V_box.card : ℝ)) * (out0.C_Q / (N : ℝ)) +
            (K : ℝ)⁻¹ * ((out0.C_Q / (N : ℝ) ^ (out0.M + out0.L)) * ∑ v ∈ V_box, BoxSum v) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
            ring
        _ ≤ 1 * (out0.C_Q / (N : ℝ)) +
            (((N : ℝ) ^ q)⁻¹) * ((out0.C_Q / (N : ℝ) ^ (out0.M + out0.L)) * ∑ v ∈ V_box, BoxSum v) := by
            refine add_le_add ?_ ?_
            · refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (le_of_lt out0.hC) (le_of_lt hN_pos))
              have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
              rw [inv_mul_le_iff₀ hKpos, mul_one]
              exact Nat.cast_le.mpr hV_card
            · refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (div_nonneg (le_of_lt out0.hC) (by positivity))
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => norm_nonneg _))
              dsimp [K]
              push_cast
              rw [mul_pow, mul_inv]
              have h2inv : ((2 : ℝ) ^ q)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
              nlinarith [inv_nonneg.mpr (pow_nonneg (le_of_lt hN_pos) q)]
        _ = out0.C_Q / (N : ℝ) +
            (out0.C_Q / (N : ℝ) ^ (q + out0.M + out0.L)) * ∑ v ∈ V_box, BoxSum v := by
            rw [one_mul, pow_add]
            ring
    refine le_trans hE_pow ?_
    refine le_trans (mul_le_mul_of_nonneg_left hsum_prop (le_of_lt hscale_pos)) ?_
    dsimp [out, q, V_box, BoxSum]
    rw [mul_add]
    have h1 : scale * (out0.C_Q / (N : ℝ)) = (scale * out0.C_Q) / (N : ℝ) := by ring
    have h2 : scale * ((out0.C_Q / (N : ℝ) ^ (s + 1 + out0.M + out0.L)) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)), BoxSum v) =
        ((scale * out0.C_Q) / (N : ℝ) ^ (s + 1 + out0.M + out0.L)) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)), BoxSum v := by
      ring
    rw [h1, h2]

/-- Theorem 1(d): Free `ℤ^r`-Haar lift for admissible unitary cocycles, yielding the
projected `ℤ^r` PET-box bounds for both interval `L^2`-norms and `U^{s+1}` Gowers moments
with dimension factors `d_0^{2^{\widetilde M + \widetilde L}}` and
`d_0^{2^{s + 1 + \widetilde M_s + \widetilde L_s}}`, and preserving `l`-transversality. -/
theorem theorem_1_d_cocycle_lift
    {r k : ℕ} (hr : 1 ≤ r) (hk : 3 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    (i j : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (q : Polynomial ℤ) :
    let P_tilde (P_j : PolyVec r) : Fin k → PolyVec (r + 1) := fun m =>
      if m = i then Fin.snoc P_j q else Fin.snoc (P m) 0
    (∃ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ) ∧
    (∀ (v : Fin r → ℤ),
      (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
      q.natDegree ≤ degPolyVec (P l - P i) →
      IsNonconstPolyVec (P_tilde (P j) l) ∧
      (∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P_tilde (P j) l - P_tilde (P j) m)) ∧
      (∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
        IsPolyTransverse (P_tilde (P j)) l (φ.comp (cocycleProjHom v)))) ∧
    (∃ out_tilde : SymPETOutput (r + 1) 0,
      ∀ (v : Fin r → ℤ),
        (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
        q.natDegree ≤ degPolyVec (P l - P i) →
        let R_proj : Fin out_tilde.L → MvPolyVec r (0 + out_tilde.M) :=
          fun a => projMvPolyVec v (out_tilde.R a)
        let c_proj : Fin out_tilde.S_card → MvPolyVec r (0 + out_tilde.M) :=
          fun η => projMvPolyVec v (out_tilde.c η)
        (∀ a, R_proj a ≠ 0) ∧
        (∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c_proj η - c_proj η')) ∧
        (∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
          (∀ a, compHomMv φ (R_proj a) ≠ 0) ∧
          (∀ η η', η ≠ η' → 1 ≤ (compHomMv φ (c_proj η - c_proj η')).totalDegree)) ∧
        (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
           (T : ZrAction r X μ) (C : AdmissibleCocycle T P l),
           C.i = i → C.j = j → C.v = v → C.q = q →
           ∀ (N : ℕ) (_ : 1 ≤ N) (I : Finset ℤ) (_ : IsSubintervalOf N I)
             (f : Fin k → X → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m x, ‖f m x‖ ≤ 1),
             (∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ)
               ^ (2 ^ (out_tilde.M + out_tilde.L - 1))
             ≤ ((C.d0 : ℝ) ^ (2 ^ (out_tilde.M + out_tilde.L)) * out_tilde.C_Q) / (N : ℝ) +
               (((C.d0 : ℝ) ^ (2 ^ (out_tilde.M + out_tilde.L)) * out_tilde.C_Q) /
                 (N : ℝ) ^ (out_tilde.M + out_tilde.L)) *
                 ∑ h ∈ Fintype.piFinset (fun _ : Fin out_tilde.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                   ∑ u ∈ Fintype.piFinset (fun _ : Fin out_tilde.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                     ‖∫ x, boxProd T.act
                         (fun a => evalMvPolyVec (R_proj a) (appendVec Fin.elim0 h))
                         u
                         (fun z => ∏ η : Fin out_tilde.S_card,
                           conjPow (out_tilde.tau η)
                             (f l (T.act (evalMvPolyVec (c_proj η) (appendVec Fin.elim0 h)) z)))
                         x ∂μ‖)) ∧
    (∀ s : ℕ, 1 ≤ s → ∃ out_tilde_s : SymPETOutput (r + 1) (s + 1),
      ∀ (v : Fin r → ℤ),
        (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
        q.natDegree ≤ degPolyVec (P l - P i) →
        let R_proj : Fin out_tilde_s.L → MvPolyVec r (s + 1 + out_tilde_s.M) :=
          fun a => projMvPolyVec v (out_tilde_s.R a)
        let c_proj : Fin out_tilde_s.S_card → MvPolyVec r (s + 1 + out_tilde_s.M) :=
          fun η => projMvPolyVec v (out_tilde_s.c η)
        (∀ a, R_proj a ≠ 0) ∧
        (∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c_proj η - c_proj η')) ∧
        (∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
          (∀ a, compHomMv φ (R_proj a) ≠ 0) ∧
          (∀ η η', η ≠ η' → 1 ≤ (compHomMv φ (c_proj η - c_proj η')).totalDegree)) ∧
        (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
           (T : ZrAction r X μ) (C : AdmissibleCocycle T P l),
           C.i = i → C.j = j → C.v = v → C.q = q →
           ∀ (N : ℕ) (_ : 1 ≤ N)
             (f : Fin k → X → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m x, ‖f m x‖ ≤ 1),
             (∫ x, (gowersNorm (s + 1) N (twistedPolyProd T P l (some C) f x)) ^ (2 ^ (s + 1)) ∂μ)
               ^ (2 ^ (out_tilde_s.M + out_tilde_s.L))
             ≤ ((C.d0 : ℝ) ^ (2 ^ (s + 1 + out_tilde_s.M + out_tilde_s.L)) * out_tilde_s.C_Q) / (N : ℝ) +
               (((C.d0 : ℝ) ^ (2 ^ (s + 1 + out_tilde_s.M + out_tilde_s.L)) * out_tilde_s.C_Q) /
                 (N : ℝ) ^ (s + 1 + out_tilde_s.M + out_tilde_s.L)) *
                 ∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                   ∑ h ∈ Fintype.piFinset (fun _ : Fin out_tilde_s.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                     ∑ u ∈ Fintype.piFinset (fun _ : Fin out_tilde_s.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                       ‖∫ x, boxProd T.act
                           (fun a => evalMvPolyVec (R_proj a) (appendVec w h))
                           u
                           (fun z => ∏ η : Fin out_tilde_s.S_card,
                             conjPow (out_tilde_s.tau η)
                               (f l (T.act (evalMvPolyVec (c_proj η) (appendVec w h)) z)))
                           x ∂μ‖)) := by
  intro P_tilde_fn
  let P_tilde : Fin k → PolyVec (r + 1) := P_tilde_fn (P j)
  have hli : l ≠ i := hil.symm
  have hlj : l ≠ j := hjl.symm
  -- 1. Unconditional nonconstancy of P_tilde (independent of v)
  have hdeg_Pl : degPolyVec (P_tilde l) = degPolyVec (P l) := by
    dsimp [P_tilde, P_tilde_fn]
    simp only [hli, ↓reduceIte]
    rw [degPolyVec_snoc, Polynomial.natDegree_zero, Nat.max_zero]
  have hP_tilde_l : IsNonconstPolyVec (P_tilde l) := by
    unfold IsNonconstPolyVec
    rw [hdeg_Pl]
    exact hPl
  have hP_tilde_diff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P_tilde l - P_tilde m) := by
    intro m hml
    unfold IsNonconstPolyVec
    dsimp [P_tilde, P_tilde_fn]
    simp only [hli, ↓reduceIte]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      rw [snoc_sub, zero_sub, degPolyVec_snoc, Polynomial.natDegree_neg]
      exact le_trans (hdiff j hjl) (le_max_left _ _)
    · simp only [hmi, ↓reduceIte]
      rw [snoc_sub, sub_zero, degPolyVec_snoc, Polynomial.natDegree_zero, Nat.max_zero]
      exact hdiff m hml
  have hdeg_diff_of_v : ∀ (v : Fin r → ℤ),
      (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
      q.natDegree ≤ degPolyVec (P l - P i) →
      ∀ m : Fin k, m ≠ l →
      degPolyVec (P_tilde l - P_tilde m) = degPolyVec (P l - P m) := by
    intro v hPq hdeg m hml
    dsimp [P_tilde, P_tilde_fn]
    simp only [hli, ↓reduceIte]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      rw [snoc_sub, zero_sub, degPolyVec_snoc, Polynomial.natDegree_neg]
      apply le_antisymm
      · refine max_le ?_ hdeg
        unfold degPolyVec
        refine Finset.sup_le fun c _ => ?_
        have hrel : (P l - P j) c = (P l - P m) c + q * Polynomial.C (v c) := by
          have hc := hPq c
          simp only [Pi.sub_apply] at hc ⊢
          linear_combination hc
        rw [hrel]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact natDegree_le_degPolyVec (P l - P m) c
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero]
          exact hdeg
      · unfold degPolyVec
        refine Finset.sup_le fun c _ => ?_
        have hrel : (P l - P m) c = (P l - P j) c - q * Polynomial.C (v c) := by
          have hc := hPq c
          simp only [Pi.sub_apply] at hc ⊢
          linear_combination -hc
        rw [hrel]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le_max ?_ ?_)
        · exact natDegree_le_degPolyVec (P l - P j) c
        · refine le_trans Polynomial.natDegree_mul_le ?_
          rw [Polynomial.natDegree_C, add_zero]
    · simp only [hmi, ↓reduceIte]
      rw [snoc_sub, sub_zero, degPolyVec_snoc, Polynomial.natDegree_zero, Nat.max_zero]
  -- 2. Composition φ ∘ ρ ∘ P_tilde = φ ∘ P and transversality preservation
  have hcomp_P_tilde : ∀ (v : Fin r → ℤ),
      (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
      ∀ (φ : (Fin r → ℤ) →+ ℤ) (m : Fin k),
      compHom (φ.comp (cocycleProjHom v)) (P_tilde m) = compHom φ (P m) := by
    intro v hPq φ m
    dsimp [P_tilde, P_tilde_fn]
    by_cases hmi : m = i
    · subst hmi
      simp only [↓reduceIte]
      rw [compHom_snoc]
      unfold compHom
      rw [apply_hom_eq_sum φ v, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc := hPq c
      simp only [Pi.sub_apply] at hc
      have hPi : P m c = P j c + q * Polynomial.C (v c) := by linear_combination hc
      rw [hPi, Polynomial.C_mul]
      ring
    · simp only [hmi, ↓reduceIte]
      rw [compHom_snoc, mul_zero, add_zero]
  have htrans_tilde : ∀ (v : Fin r → ℤ),
      (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
      q.natDegree ≤ degPolyVec (P l - P i) →
      ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
      IsPolyTransverse P_tilde l (φ.comp (cocycleProjHom v)) := by
    intro v hPq hdeg φ ⟨hφPl, hdPl, hφdiff⟩
    refine ⟨?_, hP_tilde_l, fun m hml => ⟨?_, hP_tilde_diff m hml⟩⟩
    · rw [hcomp_P_tilde v hPq, hdeg_Pl, hφPl]
    · rw [compHom_sub, hcomp_P_tilde v hPq, hcomp_P_tilde v hPq, ← compHom_sub,
        hdeg_diff_of_v v hPq hdeg m hml, (hφdiff m hml).1]
  -- Pick a reference transverse φ₀ to prove projected R_a ≠ 0 and 1 ≤ deg(c_η - c_{η'})
  rcases exists_isPolyTransverse P l hPl hdiff with ⟨φ₀, hφ₀⟩
  have hr1 : 1 ≤ r + 1 := by omega
  have hk1 : 1 ≤ k := by omega
  -- Shared free ℤ^r-Haar lift construction for any (v, X, μ, T, C, f)
  have hHaarLift : ∀ (v : Fin r → ℤ),
      (∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)) →
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : ZrAction r X μ) (C : AdmissibleCocycle T P l),
      C.i = i → C.j = j → C.v = v → C.q = q →
      ∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) →
      let Ω := (Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ
      let μΩ : Measure Ω := Measure.infinitePi (fun _ : Fin r → ℤ => haarProbUnitary C.d0)
      let X_t := X × Ω
      let μ_t : Measure X_t := μ.prod μΩ
      ∃ (T_t : ZrAction (r + 1) X_t μ_t) (F_t : Fin C.d0 → Fin k → X_t → ℂ),
        (∀ (g : Fin (r + 1) → ℤ) (p : X_t), (T_t.act g p).1 = T.act (cocycleProjHom v g) p.1) ∧
        (∀ c : Fin C.d0, F_t c l = fun p => f l p.1) ∧
        (∀ (c : Fin C.d0) (m : Fin k), Measurable (F_t c m)) ∧
        (∀ (c : Fin C.d0) (m : Fin k) (p : X_t), ‖F_t c m p‖ ≤ 1) ∧
        (∀ (p : X_t) (n : ℤ),
          twistedPolyProd T P l (some C) f p.1 n =
            ∑ c : Fin C.d0, polyProd T_t.act P_tilde (F_t c) p n) := by
    intro v hPq X _ μ _ T C hCi hCj hCv hCq f hfm hfb Ω μΩ X_t μ_t
    let U : Type := Matrix.unitaryGroup (Fin C.d0) ℂ
    let haarU : Measure U := haarProbUnitary C.d0
    let A_int : ℤ → X → U := cocycleInt (T.act v) (T.act (-v)) C.A
    let w_part : (Fin (r + 1) → ℤ) → (Fin r → ℤ) := fun g c => g c.castSucc
    let act_t : (Fin (r + 1) → ℤ) → X_t → X_t := fun g p =>
      (T.act (cocycleProjHom v g) p.1,
        fun z => A_int (g (Fin.last r)) (T.act (z + w_part g) p.1) * p.2 (z + w_part g))
    have hact_t_meas : ∀ g : Fin (r + 1) → ℤ, Measurable (act_t g) := by
      intro g
      refine Measurable.prodMk ((T.mp (cocycleProjHom v g)).measurable.comp measurable_fst) ?_
      refine measurable_pi_iff.mpr fun z => ?_
      have hA_meas : Measurable (fun p : X_t => A_int (g (Fin.last r)) (T.act (z + w_part g) p.1)) :=
        (measurable_cocycleInt (T.mp v).measurable (T.mp (-v)).measurable C.hA (g (Fin.last r))).comp
          ((T.mp (z + w_part g)).measurable.comp measurable_fst)
      have hω_meas : Measurable (fun p : X_t => p.2 (z + w_part g)) :=
        (measurable_pi_apply (z + w_part g)).comp measurable_snd
      exact continuous_mul.measurable.comp (hA_meas.prodMk hω_meas)
    have hfiber_map : ∀ (g : Fin (r + 1) → ℤ) (x : X),
        μΩ.map (fun ω : Ω => fun z => A_int (g (Fin.last r)) (T.act (z + w_part g) x) * ω (z + w_part g)) =
          μΩ := by
      intro g x
      let shift : Ω → Ω := fun ω z => ω (z + w_part g)
      let mul_x : Ω → Ω := fun ω z => A_int (g (Fin.last r)) (T.act (z + w_part g) x) * ω z
      have hshift_meas : Measurable shift :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply (z + w_part g)
      have hmul_meas : ∀ z : Fin r → ℤ,
          Measurable (fun u : U => A_int (g (Fin.last r)) (T.act (z + w_part g) x) * u) :=
        fun _ => measurable_const_mul _
      have hmul_x_meas : Measurable mul_x :=
        measurable_pi_iff.mpr fun z => (hmul_meas z).comp (measurable_pi_apply z)
      have hcomp : (fun ω : Ω => fun z => A_int (g (Fin.last r)) (T.act (z + w_part g) x) * ω (z + w_part g)) =
          mul_x ∘ shift := rfl
      rw [hcomp, ← Measure.map_map hmul_x_meas hshift_meas]
      have hshift_eq : μΩ.map shift = μΩ := infinitePi_map_shift haarU (w_part g)
      rw [hshift_eq]
      dsimp [μΩ, mul_x]
      rw [Measure.infinitePi_map_pi _ hmul_meas]
      congr 1
      ext z : 1
      exact map_mul_left_eq_self haarU _
    let T_t : ZrAction (r + 1) X_t μ_t :=
      { act := act_t
        act_zero := fun p => by
          refine Prod.ext ?_ ?_
          · simp [act_t, T.act_zero]
          · funext z
            change A_int 0 (T.act (z + 0) p.1) * p.2 (z + 0) = p.2 z
            simp [A_int, cocycleInt, cocycleNat]
        act_add := fun g1 g2 p => by
          refine Prod.ext ?_ ?_
          · dsimp [act_t]
            rw [map_add, T.act_add]
          · funext z
            change A_int (g1 (Fin.last r) + g2 (Fin.last r))
                (T.act (z + (w_part g1 + w_part g2)) p.1) *
                p.2 (z + (w_part g1 + w_part g2)) =
              A_int (g1 (Fin.last r))
                (T.act (z + w_part g1) (T.act (cocycleProjHom v g2) p.1)) *
                (A_int (g2 (Fin.last r)) (T.act (z + w_part g1 + w_part g2) p.1) *
                  p.2 (z + w_part g1 + w_part g2))
            dsimp only [A_int]
            rw [cocycleInt_add T v C.A (g1 (Fin.last r)) (g2 (Fin.last r)), mul_assoc]
            congr 1
            · congr 1
              rw [← T.act_add, ← T.act_add, cocycleProjHom_eq_init_add_smul]
              congr 1
              dsimp [w_part]
              abel
            · rw [← add_assoc]
        mp := fun g =>
          { measurable := hact_t_meas g
            map_eq := by
              symm
              refine Measure.prod_eq fun sA sB hsA hsB => ?_
              rw [Measure.map_apply (hact_t_meas g) (hsA.prod hsB)]
              let S := act_t g ⁻¹' (sA ×ˢ sB)
              have hS : MeasurableSet S := hact_t_meas g (hsA.prod hsB)
              rw [Measure.prod_apply hS]
              have hfib : ∀ x : X,
                  μΩ (Prod.mk x ⁻¹' S) =
                    (T.act (cocycleProjHom v g) ⁻¹' sA).indicator (fun _ => μΩ sB) x := by
                intro x
                by_cases hx : x ∈ T.act (cocycleProjHom v g) ⁻¹' sA
                · have hxA : T.act (cocycleProjHom v g) x ∈ sA := hx
                  have hpre : Prod.mk x ⁻¹' S =
                      (fun ω : Ω => fun z =>
                        A_int (g (Fin.last r)) (T.act (z + w_part g) x) * ω (z + w_part g)) ⁻¹' sB := by
                    ext ω
                    simp only [S, act_t, Set.mem_preimage]
                    exact ⟨fun h => h.2, fun h => ⟨hxA, h⟩⟩
                  have hf_meas : Measurable (fun ω : Ω => fun z =>
                      A_int (g (Fin.last r)) (T.act (z + w_part g) x) * ω (z + w_part g)) :=
                    (hact_t_meas g).comp (measurable_const.prodMk measurable_id) |>.snd
                  rw [hpre, Set.indicator_of_mem hx, ← Measure.map_apply hf_meas hsB, hfiber_map g x]
                · have hxA : T.act (cocycleProjHom v g) x ∉ sA := hx
                  have hpre : Prod.mk x ⁻¹' S = ∅ := by
                    ext ω
                    simp only [S, act_t, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                    exact fun h => hxA h.1
                  rw [hpre, measure_empty, Set.indicator_of_notMem hx]
              simp_rw [hfib]
              rw [lintegral_indicator ((T.mp (cocycleProjHom v g)).measurable hsA),
                setLIntegral_const, (T.mp (cocycleProjHom v g)).measure_preimage hsA.nullMeasurableSet,
                mul_comm] } }
    let F_t : Fin C.d0 → Fin k → X_t → ℂ := fun c m p =>
      if m = i then f i p.1 * ((p.2 0).1 C.a c)
      else if m = j then f j p.1 * starRingEnd ℂ ((p.2 0).1 C.b c)
      else f m p.1
    have hFt_l : ∀ c : Fin C.d0, F_t c l = fun p => f l p.1 := by
      intro c; ext p; dsimp [F_t]; simp [hli, hlj]
    have hFt_meas : ∀ (c : Fin C.d0) (m : Fin k), Measurable (F_t c m) := by
      intro c m
      dsimp [F_t]
      have hentry : ∀ r_idx : Fin C.d0, Measurable (fun p : X_t => (p.2 0).1 r_idx c) := fun r_idx =>
        (measurable_unitary_entry r_idx c).comp
          ((measurable_pi_apply (0 : Fin r → ℤ)).comp measurable_snd)
      split_ifs
      · exact ((hfm i).comp measurable_fst).mul (hentry C.a)
      · exact ((hfm j).comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hentry C.b))
      · exact (hfm m).comp measurable_fst
    have hFt_bdd : ∀ (c : Fin C.d0) (m : Fin k) (p : X_t), ‖F_t c m p‖ ≤ 1 := by
      intro c m p
      dsimp [F_t]
      split_ifs
      · rw [norm_mul]
        exact mul_le_one_of_le_one (hfb i p.1) (norm_nonneg _)
          (entry_norm_bound_of_unitary (p.2 0).2 C.a c)
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_one_of_le_one (hfb j p.1) (norm_nonneg _)
          (entry_norm_bound_of_unitary (p.2 0).2 C.b c)
      · exact hfb m p.1
    have hsplit : ∀ (p : X_t) (n : ℤ),
        twistedPolyProd T P l (some C) f p.1 n =
          ∑ c : Fin C.d0, polyProd T_t.act P_tilde (F_t c) p n := by
      intro p n
      let U_mat : Matrix (Fin C.d0) (Fin C.d0) ℂ :=
        (A_int (q.eval n) (T.act (evalPolyVec (P j) n) p.1)).1
      let W_unit : U := p.2 (evalPolyVec (P j) n)
      let W_mat : Matrix (Fin C.d0) (Fin C.d0) ℂ := W_unit.1
      have hproj_i : cocycleProjHom v (evalPolyVec (P_tilde i) n) = evalPolyVec (P i) n := by
        dsimp [P_tilde, P_tilde_fn]
        simp only [↓reduceIte]
        ext c'
        unfold cocycleProjHom evalPolyVec
        dsimp
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hc' := congrArg (fun poly => Polynomial.eval n poly) (hPq c')
        simp only [Pi.sub_apply, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hc'
        linarith
      have hproj_ne : ∀ m : Fin k, m ≠ i →
          cocycleProjHom v (evalPolyVec (P_tilde m) n) = evalPolyVec (P m) n := by
        intro m hmi
        dsimp [P_tilde, P_tilde_fn]
        simp only [hmi, ↓reduceIte]
        ext c'
        unfold cocycleProjHom evalPolyVec
        dsimp
        simp [Fin.snoc]
      have hterm_c : ∀ c : Fin C.d0,
          polyProd T_t.act P_tilde (F_t c) p n =
            ((U_mat * W_mat) C.a c * (star W_mat) c C.b) * polyProd T.act P f p.1 n := by
        intro c
        unfold polyProd
        have hji : j ≠ i := hij.symm
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        symm
        rw [← Finset.mul_prod_erase Finset.univ
          (fun m => f m (T.act (evalPolyVec (P m) n) p.1)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun m => f m (T.act (evalPolyVec (P m) n) p.1)) hj_mem]
        have hFi : F_t c i (T_t.act (evalPolyVec (P_tilde i) n) p) =
            f i (T.act (evalPolyVec (P i) n) p.1) * ((U_mat * W_mat) C.a c) := by
          dsimp [F_t, T_t, act_t]
          simp only [↓reduceIte, hproj_i]
          congr 1
          have hw_i : (0 : Fin r → ℤ) + w_part (evalPolyVec (P_tilde i) n) = evalPolyVec (P j) n := by
            rw [zero_add]
            ext c'
            dsimp [w_part, P_tilde, P_tilde_fn, evalPolyVec]
            simp [Fin.snoc]
          have hm_i : evalPolyVec (P_tilde i) n (Fin.last r) = q.eval n := by
            dsimp [P_tilde, P_tilde_fn, evalPolyVec]
            simp [Fin.snoc]
          rw [hw_i, hm_i]
          rfl
        have hFj : F_t c j (T_t.act (evalPolyVec (P_tilde j) n) p) =
            f j (T.act (evalPolyVec (P j) n) p.1) * ((star W_mat) c C.b) := by
          dsimp [F_t, T_t, act_t]
          simp only [hji, ↓reduceIte, hproj_ne j hji]
          congr 1
          have hw_j : (0 : Fin r → ℤ) + w_part (evalPolyVec (P_tilde j) n) = evalPolyVec (P j) n := by
            rw [zero_add]
            ext c'
            dsimp [w_part, P_tilde, P_tilde_fn, evalPolyVec]
            simp [hji, Fin.snoc]
          have hm_j : evalPolyVec (P_tilde j) n (Fin.last r) = 0 := by
            dsimp [P_tilde, P_tilde_fn, evalPolyVec]
            simp [hji, Fin.snoc]
          rw [hw_j, hm_j]
          have hA0 : A_int 0 (T.act (evalPolyVec (P j) n) p.1) = 1 := rfl
          rw [hA0]
          simp [W_mat, W_unit]
        have hFrest : (∏ m ∈ (Finset.univ.erase i).erase j,
            F_t c m (T_t.act (evalPolyVec (P_tilde m) n) p)) =
          ∏ m ∈ (Finset.univ.erase i).erase j,
            f m (T.act (evalPolyVec (P m) n) p.1) := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          dsimp [F_t, T_t, act_t]
          simp [hmi, hmj, hproj_ne m hmi]
        rw [hFi, hFj, hFrest]
        ring
      simp_rw [hterm_c]
      rw [← Finset.sum_mul]
      have hmat : (∑ c : Fin C.d0, (U_mat * W_mat) C.a c * (star W_mat) c C.b) =
          U_mat C.a C.b := by
        change ((U_mat * W_mat) * star W_mat) C.a C.b = U_mat C.a C.b
        rw [Matrix.mul_assoc, Unitary.mul_star_self_of_mem W_unit.2, Matrix.mul_one]
      rw [hmat]
      dsimp [twistedPolyProd, U_mat, A_int]
      rw [hCv, hCq, hCj]
    exact ⟨T_t, F_t, fun _ _ => rfl, hFt_l, hFt_meas, hFt_bdd, hsplit⟩
  refine ⟨⟨φ₀, hφ₀⟩, fun v hPq hdeg => ⟨hP_tilde_l, hP_tilde_diff, htrans_tilde v hPq hdeg⟩, ?_, ?_⟩
  · -- Part 3: Interval L^2 PET-box bound for cocycle-twisted products (out_t independent of v)
    rcases theorem_1_a_c hr1 hk1 P_tilde l hP_tilde_l hP_tilde_diff with
      ⟨out_t, _, hout_t_bound, hout_t_inv⟩
    refine ⟨out_t, fun v hPq hdeg => ?_⟩
    intro R_proj c_proj
    have htrans_v : ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
        (∀ a : Fin out_t.L, compHomMv φ (R_proj a) ≠ 0) ∧
        (∀ η η' : Fin out_t.S_card, η ≠ η' →
          1 ≤ (compHomMv φ (c_proj η - c_proj η')).totalDegree) := by
      intro φ hφ
      rcases hout_t_inv (φ.comp (cocycleProjHom v)) (htrans_tilde v hPq hdeg φ hφ) with ⟨hR, hc⟩
      refine ⟨fun a => ?_, fun η η' hne => ?_⟩
      · dsimp [R_proj]; rw [compHomMv_projMvPolyVec]; exact hR a
      · dsimp [c_proj]; rw [projMvPolyVec_sub, compHomMv_projMvPolyVec]; exact hc η η' hne
    refine ⟨fun a h0 => ?_, fun η η' hne => ?_, htrans_v, ?_⟩
    · have hne := (htrans_v φ₀ hφ₀).1 a
      rw [h0] at hne
      exact hne (by simp [compHomMv])
    · exact le_trans ((htrans_v φ₀ hφ₀).2 η η' hne)
        (totalDegree_compHomMv_le_degMvPolyVec φ₀ _)
    · intro X _ μ _ T C hCi hCj hCv hCq N hN I hI f hfm hfb
      let Ω := (Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ
      let μΩ : Measure Ω := Measure.infinitePi (fun _ : Fin r → ℤ => haarProbUnitary C.d0)
      let X_t := X × Ω
      let μ_t : Measure X_t := μ.prod μΩ
      rcases hHaarLift v hPq X μ T C hCi hCj hCv hCq f hfm hfb with
        ⟨T_t, F_t, hTt_fst, hFt_l, hFt_meas, hFt_bdd, hsplit⟩
      have hfst : μ_t.map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := μΩ)).map_eq
      have hbox_proj : ∀ (c : Fin C.d0)
          (h : Fin out_t.M → ℤ) (u : Fin out_t.L → ℤ),
          ∫ p, boxProd T_t.act
            (fun a => evalMvPolyVec (out_t.R a) (appendVec Fin.elim0 h))
            u
            (fun z => ∏ η : Fin out_t.S_card,
              conjPow (out_t.tau η)
                (F_t c l (T_t.act (evalMvPolyVec (out_t.c η) (appendVec Fin.elim0 h)) z)))
            p ∂μ_t =
          ∫ x, boxProd T.act
            (fun a => evalMvPolyVec (R_proj a) (appendVec Fin.elim0 h))
            u
            (fun z => ∏ η : Fin out_t.S_card,
              conjPow (out_t.tau η)
                (f l (T.act (evalMvPolyVec (c_proj η) (appendVec Fin.elim0 h)) z)))
            x ∂μ := by
        intro c h u
        let H_X : X → ℂ := fun x =>
          boxProd T.act
            (fun a => evalMvPolyVec (R_proj a) (appendVec Fin.elim0 h))
            u
            (fun z => ∏ η : Fin out_t.S_card,
              conjPow (out_t.tau η)
                (f l (T.act (evalMvPolyVec (c_proj η) (appendVec Fin.elim0 h)) z)))
            x
        have hpt : ∀ p : X_t,
            boxProd T_t.act
              (fun a => evalMvPolyVec (out_t.R a) (appendVec Fin.elim0 h))
              u
              (fun z => ∏ η : Fin out_t.S_card,
                conjPow (out_t.tau η)
                  (F_t c l (T_t.act (evalMvPolyVec (out_t.c η) (appendVec Fin.elim0 h)) z)))
              p = H_X p.1 := by
          intro p
          dsimp [H_X, boxProd, R_proj, c_proj]
          refine Finset.prod_congr rfl fun ε _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun η _ => ?_
          congr 1
          have hsum_proj : cocycleProjHom v
              (∑ a, if ε a = true then u a • evalMvPolyVec (out_t.R a) (appendVec Fin.elim0 h) else 0) =
            ∑ a, if ε a = true then u a • evalMvPolyVec (projMvPolyVec v (out_t.R a)) (appendVec Fin.elim0 h) else 0 := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs
            · rw [map_zsmul, evalMvPolyVec_projMvPolyVec]
            · simp
          rw [hFt_l c]
          dsimp only
          rw [hTt_fst, hTt_fst, evalMvPolyVec_projMvPolyVec, hsum_proj]
        simp_rw [hpt]
        have hH_meas : Measurable H_X := by
          dsimp [H_X, boxProd]
          refine Finset.measurable_prod _ fun ε _ => ?_
          refine (measurable_conjPow _).comp ?_
          refine Finset.measurable_prod _ fun η _ => ?_
          exact (measurable_conjPow _).comp
            ((hfm l).comp ((T.mp _).measurable.comp (T.mp _).measurable))
        have hmap := integral_map (μ := μ_t) (φ := Prod.fst) measurable_fst.aemeasurable
          (f := H_X) (by rw [hfst]; exact hH_meas.aestronglyMeasurable)
        rw [hfst] at hmap
        exact hmap.symm
      -- Pointwise L^2 triangle + Cauchy-Schwarz bound
      let A_tot : X → ℂ := fun x => intervalAvg N I (twistedPolyProd T P l (some C) f x)
      let B_c : Fin C.d0 → X_t → ℂ := fun c p =>
        intervalAvg N I (polyProd T_t.act P_tilde (F_t c) p)
      have hA_eq_sum : ∀ p : X_t, A_tot p.1 = ∑ c : Fin C.d0, B_c c p := by
        intro p
        dsimp [A_tot, B_c, intervalAvg]
        simp_rw [hsplit p]
        rw [Finset.sum_comm, Finset.mul_sum]
      have hpt_sq : ∀ p : X_t,
          ‖A_tot p.1‖ ^ 2 ≤ (C.d0 : ℝ) * ∑ c : Fin C.d0, ‖B_c c p‖ ^ 2 := by
        intro p
        rw [hA_eq_sum p]
        have hnorm : ‖∑ c : Fin C.d0, B_c c p‖ ≤ ∑ c : Fin C.d0, ‖B_c c p‖ := norm_sum_le _ _
        have hsq1 : ‖∑ c : Fin C.d0, B_c c p‖ ^ 2 ≤ (∑ c : Fin C.d0, ‖B_c c p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin C.d0))
          (fun _ => (1 : ℝ)) (fun c => ‖B_c c p‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs
        exact le_trans hsq1 hcs
      -- Integrate over μ_t
      have hA_meas : Measurable (fun x => ‖A_tot x‖ ^ 2) := by
        have htw_meas : ∀ n : ℤ, Measurable (fun x => twistedPolyProd T P l (some C) f x n) := by
          intro n
          dsimp [twistedPolyProd]
          have hmat_entry : Measurable (fun x =>
              (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
                (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b) :=
            (measurable_unitary_entry C.a C.b).comp
              ((measurable_cocycleInt (T.mp C.v).measurable (T.mp (-C.v)).measurable C.hA _).comp
                (T.mp _).measurable)
          exact hmat_entry.mul (Finset.measurable_prod _ fun m _ =>
            (hfm m).comp (T.mp _).measurable)
        exact ((Measurable.const_mul (Finset.measurable_sum _ fun n _ => htw_meas n) _).norm).pow_const 2
      have hBc_int : ∀ c : Fin C.d0, Integrable (fun p => ‖B_c c p‖ ^ 2) μ_t := fun c =>
        (integrable_intervalAvg_sq_polyProd μ_t T_t P_tilde N I hI (F_t c)
          (hFt_meas c) (hFt_bdd c)).2
      have hsum_Bc_int : Integrable (fun p => (C.d0 : ℝ) * ∑ c : Fin C.d0, ‖B_c c p‖ ^ 2) μ_t := by
        refine Integrable.const_mul ?_ _
        have : ∀ s : Finset (Fin C.d0), Integrable (fun p => ∑ c ∈ s, ‖B_c c p‖ ^ 2) μ_t := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => simp_rw [Finset.sum_cons]; exact (hBc_int a).add ih
        exact this Finset.univ
      have hAtot_t_int : Integrable (fun p : X_t => ‖A_tot p.1‖ ^ 2) μ_t :=
        Integrable.mono' hsum_Bc_int (hA_meas.comp measurable_fst).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact hpt_sq p)
      have hint_eq : ∫ x, ‖A_tot x‖ ^ 2 ∂μ = ∫ p, ‖A_tot p.1‖ ^ 2 ∂μ_t := by
        have hmap := integral_map (μ := μ_t) (φ := Prod.fst) measurable_fst.aemeasurable
          (f := fun x => ‖A_tot x‖ ^ 2) (by rw [hfst]; exact hA_meas.aestronglyMeasurable)
        rwa [hfst] at hmap
      have hd0_pos : (0 : ℝ) < (C.d0 : ℝ) := Nat.cast_pos.mpr C.hd0
      have hd0_ne : (C.d0 : ℝ) ≠ 0 := ne_of_gt hd0_pos
      have hint_le : ∫ x, ‖A_tot x‖ ^ 2 ∂μ ≤
          ((C.d0 : ℝ) ^ 2) * ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, ‖B_c c p‖ ^ 2 ∂μ_t) := by
        rw [hint_eq]
        have h1 : ∫ p, ‖A_tot p.1‖ ^ 2 ∂μ_t ≤
            ∫ p, ((C.d0 : ℝ) * ∑ c : Fin C.d0, ‖B_c c p‖ ^ 2) ∂μ_t :=
          integral_mono hAtot_t_int hsum_Bc_int hpt_sq
        rw [integral_const_mul, integral_finset_sum_real μ_t Finset.univ _ (fun c _ => hBc_int c)] at h1
        have hrew : (C.d0 : ℝ) * ∑ c : Fin C.d0, ∫ p, ‖B_c c p‖ ^ 2 ∂μ_t =
            ((C.d0 : ℝ) ^ 2) * ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, ‖B_c c p‖ ^ 2 ∂μ_t) := by
          field_simp [hd0_ne]
        rwa [hrew] at h1
      let RHS_proj : ℝ :=
        out_t.C_Q / (N : ℝ) +
          (out_t.C_Q / (N : ℝ) ^ (out_t.M + out_t.L)) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin out_t.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out_t.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun a => evalMvPolyVec (R_proj a) (appendVec Fin.elim0 h))
                    u
                    (fun z => ∏ η : Fin out_t.S_card,
                      conjPow (out_t.tau η)
                        (f l (T.act (evalMvPolyVec (c_proj η) (appendVec Fin.elim0 h)) z)))
                    x ∂μ‖
      have hBc_bound : ∀ c : Fin C.d0,
          (∫ p, ‖B_c c p‖ ^ 2 ∂μ_t) ^ (2 ^ (out_t.M + out_t.L - 1)) ≤ RHS_proj := by
        intro c
        have hb := hout_t_bound X_t μ_t T_t N hN I hI (F_t c) (hFt_meas c) (hFt_bdd c)
        have hsum_eq :
            (∑ h ∈ Fintype.piFinset (fun _ : Fin out_t.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out_t.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ p, boxProd T_t.act
                    (fun j => evalMvPolyVec (out_t.R j) (appendVec Fin.elim0 h))
                    u
                    (fun z => ∏ η : Fin out_t.S_card,
                      conjPow (out_t.tau η)
                        (F_t c l (T_t.act (evalMvPolyVec (out_t.c η) (appendVec Fin.elim0 h)) z)))
                    p ∂μ_t‖) =
            (∑ h ∈ Fintype.piFinset (fun _ : Fin out_t.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out_t.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun a => evalMvPolyVec (R_proj a) (appendVec Fin.elim0 h))
                    u
                    (fun z => ∏ η : Fin out_t.S_card,
                      conjPow (out_t.tau η)
                        (f l (T.act (evalMvPolyVec (c_proj η) (appendVec Fin.elim0 h)) z)))
                    x ∂μ‖) :=
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ =>
            congrArg norm (hbox_proj c h u)
        rw [hsum_eq] at hb
        exact hb
      have hML_pos : 1 ≤ out_t.M + out_t.L := by have := out_t.hL; omega
      have hpow_2 : 2 * 2 ^ (out_t.M + out_t.L - 1) = 2 ^ (out_t.M + out_t.L) := by
        conv_rhs => rw [← Nat.sub_add_cancel hML_pos, pow_succ']
      calc (∫ x, ‖A_tot x‖ ^ 2 ∂μ) ^ (2 ^ (out_t.M + out_t.L - 1))
          ≤ (((C.d0 : ℝ) ^ 2) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, ‖B_c c p‖ ^ 2 ∂μ_t)) ^
              (2 ^ (out_t.M + out_t.L - 1)) :=
            pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hint_le _
        _ = (C.d0 : ℝ) ^ (2 ^ (out_t.M + out_t.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, ‖B_c c p‖ ^ 2 ∂μ_t) ^
                (2 ^ (out_t.M + out_t.L - 1)) := by
            rw [mul_pow, ← pow_mul, hpow_2]
        _ ≤ (C.d0 : ℝ) ^ (2 ^ (out_t.M + out_t.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0,
                (∫ p, ‖B_c c p‖ ^ 2 ∂μ_t) ^ (2 ^ (out_t.M + out_t.L - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact finset_avg_pow_two_pow_le Finset.univ C.d0 (by simp) C.hd0 _
              (fun _ _ => integral_nonneg fun _ => sq_nonneg _) _
        _ ≤ (C.d0 : ℝ) ^ (2 ^ (out_t.M + out_t.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ _c : Fin C.d0, RHS_proj) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hBc_bound c) (by positivity))
              (by positivity)
        _ = (C.d0 : ℝ) ^ (2 ^ (out_t.M + out_t.L)) * RHS_proj := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd0_ne]
        _ = _ := by
            dsimp [RHS_proj]
            ring
  · -- Part 4: Gowers U^{s+1} moment bound for cocycle-twisted products (out_ts independent of v)
    intro s hs
    rcases theorem_1_b_c hr1 hk1 P_tilde l hP_tilde_l hP_tilde_diff s hs with
      ⟨out_ts, _, hout_ts_bound, hout_ts_inv⟩
    refine ⟨out_ts, fun v hPq hdeg => ?_⟩
    intro R_proj c_proj
    have htrans_v : ∀ φ : (Fin r → ℤ) →+ ℤ, IsPolyTransverse P l φ →
        (∀ a : Fin out_ts.L, compHomMv φ (R_proj a) ≠ 0) ∧
        (∀ η η' : Fin out_ts.S_card, η ≠ η' →
          1 ≤ (compHomMv φ (c_proj η - c_proj η')).totalDegree) := by
      intro φ hφ
      rcases hout_ts_inv (φ.comp (cocycleProjHom v)) (htrans_tilde v hPq hdeg φ hφ) with ⟨hR, hc⟩
      refine ⟨fun a => ?_, fun η η' hne => ?_⟩
      · dsimp [R_proj]; rw [compHomMv_projMvPolyVec]; exact hR a
      · dsimp [c_proj]; rw [projMvPolyVec_sub, compHomMv_projMvPolyVec]; exact hc η η' hne
    refine ⟨fun a h0 => ?_, fun η η' hne => ?_, htrans_v, ?_⟩
    · have hne := (htrans_v φ₀ hφ₀).1 a
      rw [h0] at hne
      exact hne (by simp [compHomMv])
    · exact le_trans ((htrans_v φ₀ hφ₀).2 η η' hne)
        (totalDegree_compHomMv_le_degMvPolyVec φ₀ _)
    · intro X _ μ _ T C hCi hCj hCv hCq N hN f hfm hfb
      let Ω := (Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ
      let μΩ : Measure Ω := Measure.infinitePi (fun _ : Fin r → ℤ => haarProbUnitary C.d0)
      let X_t := X × Ω
      let μ_t : Measure X_t := μ.prod μΩ
      rcases hHaarLift v hPq X μ T C hCi hCj hCv hCq f hfm hfb with
        ⟨T_t, F_t, hTt_fst, hFt_l, hFt_meas, hFt_bdd, hsplit⟩
      have hfst : μ_t.map Prod.fst = μ := (measurePreserving_fst (μ := μ) (ν := μΩ)).map_eq
      have hbox_proj_s : ∀ (c : Fin C.d0)
          (w : Fin (s + 1) → ℤ) (h : Fin out_ts.M → ℤ) (u : Fin out_ts.L → ℤ),
          ∫ p, boxProd T_t.act
            (fun a => evalMvPolyVec (out_ts.R a) (appendVec w h))
            u
            (fun z => ∏ η : Fin out_ts.S_card,
              conjPow (out_ts.tau η)
                (F_t c l (T_t.act (evalMvPolyVec (out_ts.c η) (appendVec w h)) z)))
            p ∂μ_t =
          ∫ x, boxProd T.act
            (fun a => evalMvPolyVec (R_proj a) (appendVec w h))
            u
            (fun z => ∏ η : Fin out_ts.S_card,
              conjPow (out_ts.tau η)
                (f l (T.act (evalMvPolyVec (c_proj η) (appendVec w h)) z)))
            x ∂μ := by
        intro c w h u
        let H_X : X → ℂ := fun x =>
          boxProd T.act
            (fun a => evalMvPolyVec (R_proj a) (appendVec w h))
            u
            (fun z => ∏ η : Fin out_ts.S_card,
              conjPow (out_ts.tau η)
                (f l (T.act (evalMvPolyVec (c_proj η) (appendVec w h)) z)))
            x
        have hpt : ∀ p : X_t,
            boxProd T_t.act
              (fun a => evalMvPolyVec (out_ts.R a) (appendVec w h))
              u
              (fun z => ∏ η : Fin out_ts.S_card,
                conjPow (out_ts.tau η)
                  (F_t c l (T_t.act (evalMvPolyVec (out_ts.c η) (appendVec w h)) z)))
              p = H_X p.1 := by
          intro p
          dsimp [H_X, boxProd, R_proj, c_proj]
          refine Finset.prod_congr rfl fun ε _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun η _ => ?_
          congr 1
          have hsum_proj : cocycleProjHom v
              (∑ a, if ε a = true then u a • evalMvPolyVec (out_ts.R a) (appendVec w h) else 0) =
            ∑ a, if ε a = true then u a • evalMvPolyVec (projMvPolyVec v (out_ts.R a)) (appendVec w h) else 0 := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs
            · rw [map_zsmul, evalMvPolyVec_projMvPolyVec]
            · simp
          rw [hFt_l c]
          dsimp only
          rw [hTt_fst, hTt_fst, evalMvPolyVec_projMvPolyVec, hsum_proj]
        simp_rw [hpt]
        have hH_meas : Measurable H_X := by
          dsimp [H_X, boxProd]
          refine Finset.measurable_prod _ fun ε _ => ?_
          refine (measurable_conjPow _).comp ?_
          refine Finset.measurable_prod _ fun η _ => ?_
          exact (measurable_conjPow _).comp
            ((hfm l).comp ((T.mp _).measurable.comp (T.mp _).measurable))
        have hmap := integral_map (μ := μ_t) (φ := Prod.fst) measurable_fst.aemeasurable
          (f := H_X) (by rw [hfst]; exact hH_meas.aestronglyMeasurable)
        rw [hfst] at hmap
        exact hmap.symm
      -- Pointwise U^{s+1} triangle inequality + discrete Hölder
      have hq2 : 2 ≤ s + 1 := by omega
      let G_tot : X → ℝ := fun x =>
        (gowersNorm (s + 1) N (twistedPolyProd T P l (some C) f x)) ^ (2 ^ (s + 1))
      let U_c : Fin C.d0 → X_t → ℝ := fun c p =>
        gowersNorm (s + 1) N (polyProd T_t.act P_tilde (F_t c) p)
      have hd0_pos : (0 : ℝ) < (C.d0 : ℝ) := Nat.cast_pos.mpr C.hd0
      have hd0_ne : (C.d0 : ℝ) ≠ 0 := ne_of_gt hd0_pos
      have hpt_gowers : ∀ p : X_t,
          G_tot p.1 ≤
            ((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, (U_c c p) ^ (2 ^ (s + 1))) := by
        intro p
        have hfun_eq : twistedPolyProd T P l (some C) f p.1 =
            fun n => ∑ c : Fin C.d0, polyProd T_t.act P_tilde (F_t c) p n := by
          ext n; exact hsplit p n
        have htri : gowersNorm (s + 1) N (fun n => ∑ c : Fin C.d0, polyProd T_t.act P_tilde (F_t c) p n) ≤
            ∑ c : Fin C.d0, U_c c p :=
          gowersNorm_finset_sum_le (s + 1) N hq2 hN Finset.univ
            (fun c => polyProd T_t.act P_tilde (F_t c) p)
        have hrew_sum : (∑ c : Fin C.d0, U_c c p) =
            (C.d0 : ℝ) * ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, U_c c p) := by
          rw [← mul_assoc, mul_inv_cancel₀ hd0_ne, one_mul]
        dsimp only [G_tot]
        rw [hfun_eq]
        calc (gowersNorm (s + 1) N (fun n => ∑ c : Fin C.d0, polyProd T_t.act P_tilde (F_t c) p n)) ^
              (2 ^ (s + 1))
            ≤ (∑ c : Fin C.d0, U_c c p) ^ (2 ^ (s + 1)) :=
              pow_le_pow_left₀ (gowersNorm_nonneg (s + 1) N hq2 _) htri _
          _ = ((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
                (((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, U_c c p) ^ (2 ^ (s + 1))) := by
              conv_lhs => rw [hrew_sum]
              rw [mul_pow]
          _ ≤ ((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
                ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, (U_c c p) ^ (2 ^ (s + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact finset_avg_pow_two_pow_le Finset.univ C.d0 (by simp) C.hd0 _
                (fun c _ => gowersNorm_nonneg (s + 1) N hq2 _) (s + 1)
      -- Integrate over μ_t
      have hG_meas : Measurable G_tot := by
        have htw_meas : ∀ n : ℤ, Measurable (fun x => twistedPolyProd T P l (some C) f x n) := by
          intro n
          dsimp [twistedPolyProd]
          have hmat_entry : Measurable (fun x =>
              (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
                (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b) :=
            (measurable_unitary_entry C.a C.b).comp
              ((measurable_cocycleInt (T.mp C.v).measurable (T.mp (-C.v)).measurable C.hA _).comp
                (T.mp _).measurable)
          exact hmat_entry.mul (Finset.measurable_prod _ fun m _ =>
            (hfm m).comp (T.mp _).measurable)
        have hG_eq : G_tot = fun x =>
            (gowersBoxSum (s + 1) N (twistedPolyProd T P l (some C) f x)).re := by
          ext x
          exact gowersNorm_pow_eq_boxSum_re (s + 1) N hq2 hN _
        rw [hG_eq]
        refine Complex.continuous_re.measurable.comp ?_
        unfold gowersBoxSum
        refine Measurable.const_mul (Finset.measurable_sum _ fun n _ => ?_) _
        refine Finset.measurable_sum _ fun h _ => ?_
        refine Finset.measurable_prod _ fun ε _ => ?_
        refine (measurable_conjPow _).comp ?_
        unfold truncSeq
        split_ifs
        · exact htw_meas _
        · exact measurable_const
      have hUc_int : ∀ c : Fin C.d0, Integrable (fun p => (U_c c p) ^ (2 ^ (s + 1))) μ_t := fun c =>
        (measurable_and_integrable_gowersNorm_pow_polyProd μ_t T_t P_tilde (s + 1) N hq2 hN
          (F_t c) (hFt_meas c) (hFt_bdd c)).2
      have hsum_Uc_int : Integrable (fun p =>
          ((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
            ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, (U_c c p) ^ (2 ^ (s + 1)))) μ_t := by
        refine Integrable.const_mul (Integrable.const_mul ?_ _) _
        have : ∀ S : Finset (Fin C.d0), Integrable (fun p => ∑ c ∈ S, (U_c c p) ^ (2 ^ (s + 1))) μ_t := by
          intro S
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a S ha ih => simp_rw [Finset.sum_cons]; exact (hUc_int a).add ih
        exact this Finset.univ
      have hG_t_int : Integrable (fun p : X_t => G_tot p.1) μ_t :=
        Integrable.mono' hsum_Uc_int (hG_meas.comp measurable_fst).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
            have hnonneg : 0 ≤ G_tot p.1 := pow_nonneg (gowersNorm_nonneg (s + 1) N hq2 _) _
            rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
            exact hpt_gowers p)
      have hint_eq : ∫ x, G_tot x ∂μ = ∫ p, G_tot p.1 ∂μ_t := by
        have hmap := integral_map (μ := μ_t) (φ := Prod.fst) measurable_fst.aemeasurable
          (f := G_tot) (by rw [hfst]; exact hG_meas.aestronglyMeasurable)
        rwa [hfst] at hmap
      have hint_le : ∫ x, G_tot x ∂μ ≤
          ((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
            ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, (U_c c p) ^ (2 ^ (s + 1)) ∂μ_t) := by
        rw [hint_eq]
        have h1 := integral_mono hG_t_int hsum_Uc_int hpt_gowers
        rwa [integral_const_mul, integral_const_mul,
          integral_finset_sum_real μ_t Finset.univ _ (fun c _ => hUc_int c)] at h1
      let RHS_s_proj : ℝ :=
        out_ts.C_Q / (N : ℝ) +
          (out_ts.C_Q / (N : ℝ) ^ (s + 1 + out_ts.M + out_ts.L)) *
            ∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin out_ts.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                ∑ u ∈ Fintype.piFinset (fun _ : Fin out_ts.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ x, boxProd T.act
                      (fun a => evalMvPolyVec (R_proj a) (appendVec w h))
                      u
                      (fun z => ∏ η : Fin out_ts.S_card,
                        conjPow (out_ts.tau η)
                          (f l (T.act (evalMvPolyVec (c_proj η) (appendVec w h)) z)))
                      x ∂μ‖
      have hUc_bound : ∀ c : Fin C.d0,
          (∫ p, (U_c c p) ^ (2 ^ (s + 1)) ∂μ_t) ^ (2 ^ (out_ts.M + out_ts.L)) ≤ RHS_s_proj := by
        intro c
        have hb := hout_ts_bound X_t μ_t T_t N hN (F_t c) (hFt_meas c) (hFt_bdd c)
        have hsum_eq :
            (∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin out_ts.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                ∑ u ∈ Fintype.piFinset (fun _ : Fin out_ts.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ p, boxProd T_t.act
                      (fun j => evalMvPolyVec (out_ts.R j) (appendVec w h))
                      u
                      (fun z => ∏ η : Fin out_ts.S_card,
                        conjPow (out_ts.tau η)
                          (F_t c l (T_t.act (evalMvPolyVec (out_ts.c η) (appendVec w h)) z)))
                      p ∂μ_t‖) =
            (∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin out_ts.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                ∑ u ∈ Fintype.piFinset (fun _ : Fin out_ts.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ x, boxProd T.act
                      (fun a => evalMvPolyVec (R_proj a) (appendVec w h))
                      u
                      (fun z => ∏ η : Fin out_ts.S_card,
                        conjPow (out_ts.tau η)
                          (f l (T.act (evalMvPolyVec (c_proj η) (appendVec w h)) z)))
                      x ∂μ‖) :=
          Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun h _ =>
            Finset.sum_congr rfl fun u _ => congrArg norm (hbox_proj_s c w h u)
        rw [hsum_eq] at hb
        exact hb
      calc (∫ x, G_tot x ∂μ) ^ (2 ^ (out_ts.M + out_ts.L))
          ≤ (((C.d0 : ℝ) ^ (2 ^ (s + 1))) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, (U_c c p) ^ (2 ^ (s + 1)) ∂μ_t)) ^
              (2 ^ (out_ts.M + out_ts.L)) :=
            pow_le_pow_left₀
              (integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg (s + 1) N hq2 _) _) hint_le _
        _ = (C.d0 : ℝ) ^ (2 ^ (s + 1 + out_ts.M + out_ts.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0, ∫ p, (U_c c p) ^ (2 ^ (s + 1)) ∂μ_t) ^
                (2 ^ (out_ts.M + out_ts.L)) := by
            rw [mul_pow, ← pow_mul, ← pow_add, ← add_assoc]
        _ ≤ (C.d0 : ℝ) ^ (2 ^ (s + 1 + out_ts.M + out_ts.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ c : Fin C.d0,
                (∫ p, (U_c c p) ^ (2 ^ (s + 1)) ∂μ_t) ^ (2 ^ (out_ts.M + out_ts.L))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact finset_avg_pow_two_pow_le Finset.univ C.d0 (by simp) C.hd0 _
              (fun _ _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg (s + 1) N hq2 _) _) _
        _ ≤ (C.d0 : ℝ) ^ (2 ^ (s + 1 + out_ts.M + out_ts.L)) *
              ((C.d0 : ℝ)⁻¹ * ∑ _c : Fin C.d0, RHS_s_proj) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hUc_bound c) (by positivity))
              (by positivity)
        _ = (C.d0 : ℝ) ^ (2 ^ (s + 1 + out_ts.M + out_ts.L)) * RHS_s_proj := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd0_ne]
        _ = _ := by
            dsimp [RHS_s_proj]
            ring

/-- Canonical PET parameters `(M, L, |S^*|)` for interval `L^2`-norms from Theorem 1(a)/(d). -/
def petParamsL2 {X : Type} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {T : ZrAction r X μ}
    (optA : Option (AdmissibleCocycle T P l)) : ℕ × ℕ × ℕ :=
  match optA with
  | none =>
    let out := (theorem_1_a_c hr hk P l hPl hdiff).choose
    (out.M, out.L, out.S_card)
  | some C =>
    let out := (theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.1.choose
    (out.M, out.L, out.S_card)

/-- Canonical PET parameters `(M_s, L_s, |S^*_s|)` for `U^{s+1}` Gowers moments from Theorem 1(b)/(d). -/
def petParamsGowers {X : Type} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {T : ZrAction r X μ}
    (optA : Option (AdmissibleCocycle T P l))
    (s : ℕ) (hs : 1 ≤ s) : ℕ × ℕ × ℕ :=
  match optA with
  | none =>
    let out := (theorem_1_b_c hr hk P l hPl hdiff s hs).choose
    (out.M, out.L, out.S_card)
  | some C =>
    let out := ((theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.2 s hs).choose
    (out.M, out.L, out.S_card)

/-- Pushforward of a slot-`l` box integral down a commuting factor `π : Y → X`. -/
lemma boxProd_integral_factor {r L S_card : ℕ} {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    (TX : ZrAction r X μX) (TY : ZrAction r Y μY)
    (π : Y → X) (hπ : IsCommutingExtension TX TY π)
    (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ)
    (c : Fin S_card → Fin r → ℤ) (tau : Fin S_card → ℕ)
    (ft : X → ℂ) (hftm : Measurable ft) :
    ∫ y, boxProd TY.act R u
        (fun z => ∏ η : Fin S_card, conjPow (tau η) (ft (π (TY.act (c η) z)))) y ∂μY =
    ∫ x, boxProd TX.act R u
        (fun z => ∏ η : Fin S_card, conjPow (tau η) (ft (TX.act (c η) z))) x ∂μX := by
  let H : X → ℂ := fun x =>
    boxProd TX.act R u (fun z => ∏ η : Fin S_card, conjPow (tau η) (ft (TX.act (c η) z))) x
  have hH_meas : Measurable H := by
    dsimp [H, boxProd]
    refine Finset.measurable_prod _ fun ε _ => (measurable_conjPow _).comp ?_
    refine Finset.measurable_prod _ fun η _ => (measurable_conjPow _).comp ?_
    exact hftm.comp ((TX.mp _).measurable.comp (TX.mp _).measurable)
  have hpt : ∀ y : Y,
      boxProd TY.act R u
        (fun z => ∏ η : Fin S_card, conjPow (tau η) (ft (π (TY.act (c η) z)))) y = H (π y) := by
    intro y
    dsimp [H, boxProd]
    refine Finset.prod_congr rfl fun ε _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun η _ => ?_
    congr 1
    rw [hπ.equivariant, hπ.equivariant]
  simp_rw [hpt]
  have hmap := integral_map hπ.mp.measurable.aemeasurable
    (f := H) (by rw [hπ.mp.map_eq]; exact hH_meas.aestronglyMeasurable)
  rw [hπ.mp.map_eq] at hmap
  exact hmap.symm

/-- Canonical factor-pushed PET-box bound for interval `L^2`-norms matching `petParamsL2`. -/
theorem petParamsL2_spec
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (TX : ZrAction r X μX) (TY : ZrAction r Y μY)
    (π : Y → X) (hπ : IsCommutingExtension TX TY π)
    (optA : Option (AdmissibleCocycle TY P l)) :
    let (M, L, S_card) := petParamsL2 hr hk P l hPl hdiff optA
    1 ≤ L ∧ 1 ≤ S_card ∧
    ∃ (R : Fin L → MvPolyVec r M) (c : Fin S_card → MvPolyVec r M)
      (tau : Fin S_card → ℕ) (C_P : ℝ),
      0 < C_P ∧ (∀ a, R a ≠ 0) ∧
      (∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η')) ∧
      ∀ (N : ℕ) (_ : 1 ≤ N)
        (f : Fin k → Y → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m y, ‖f m y‖ ≤ 1)
        (ft : X → ℂ) (_ : Measurable ft) (_ : ∀ y, f l y = ft (π y)),
        (∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y)‖ ^ 2 ∂μY)
          ^ (2 ^ (M + L - 1))
        ≤ C_P / (N : ℝ) +
          (C_P / (N : ℝ) ^ (M + L)) *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd TX.act
                    (fun a => evalMvPolyVec (R a) h) u
                    (fun z => ∏ η : Fin S_card,
                      conjPow (tau η) (ft (TX.act (evalMvPolyVec (c η) h) z))) x ∂μX‖ := by
  cases optA with
  | none =>
    dsimp only [petParamsL2]
    set out := (theorem_1_a_c hr hk P l hPl hdiff).choose
    have hout := (theorem_1_a_c hr hk P l hPl hdiff).choose_spec
    rcases hout with ⟨hc_deg, hbound, _⟩
    refine ⟨out.hL, out.hS,
      fun a c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (out.R a c_idx),
      fun η c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (out.c η c_idx),
      out.tau, out.C_Q, out.hC, ?_, ?_, ?_⟩
    · intro a h0
      apply out.hR_ne a
      funext c_idx
      have hc0 := congrFun h0 c_idx
      exact MvPolynomial.rename_injective _ (Fin.cast_injective _)
        (hc0.trans (map_zero _).symm)
    · intro η η' hne
      have hdeg := hc_deg η η' hne
      have hren : ∀ (Q : MvPolyVec r (0 + out.M)),
          degMvPolyVec (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (Q c_idx)) =
            degMvPolyVec Q := by
        intro Q
        unfold degMvPolyVec
        refine Finset.sup_congr rfl fun c_idx _ => ?_
        apply le_antisymm
        · exact MvPolynomial.totalDegree_rename_le _ _
        · have hinv : MvPolynomial.rename (Fin.cast (Nat.zero_add out.M).symm)
              (MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (Q c_idx)) = Q c_idx := by
            rw [MvPolynomial.rename_rename]
            have : Fin.cast (Nat.zero_add out.M).symm ∘ Fin.cast (Nat.zero_add out.M) = id := by
              ext i; simp
            rw [this, MvPolynomial.rename_id]; rfl
          conv_lhs => rw [← hinv]
          exact MvPolynomial.totalDegree_rename_le _ _
      have hsub : (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (out.c η c_idx)) -
          (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (out.c η' c_idx)) =
          (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) ((out.c η - out.c η') c_idx)) := by
        ext c_idx; simp [Pi.sub_apply, map_sub]
      rw [hsub, hren]
      exact hdeg
    · intro N hN f hfm hfb ft hftm hfl_eq
      have hI : IsSubintervalOf N (Finset.Icc (1 : ℤ) (N : ℤ)) :=
        ⟨fun n hn => Finset.mem_Icc.mp hn, fun a ha b hb c hac hcb =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans hac, hcb.trans (Finset.mem_Icc.mp hb).2⟩⟩
      have hb := hbound Y μY TY N hN (Finset.Icc 1 N) hI f hfm hfb
      refine hb.trans_eq ?_
      congr 1; congr 1
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => congrArg norm ?_
      have heval_cast : ∀ (Q : MvPolyVec r (0 + out.M)),
          evalMvPolyVec Q (appendVec Fin.elim0 h) =
          evalMvPolyVec (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out.M)) (Q c_idx)) h := by
        intro Q; ext c_idx
        simp only [evalMvPolyVec, MvPolynomial.eval_rename]
        have hvec : appendVec Fin.elim0 h = h ∘ Fin.cast (Nat.zero_add out.M) := by
          ext i; dsimp [appendVec, Function.comp]
          refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
          rw [Fin.addCases_right]
          congr 1; ext; simp [Fin.cast]
        rw [hvec]
      simp_rw [heval_cast, hfl_eq]
      exact boxProd_integral_factor TX TY π hπ _ u _ out.tau ft hftm
  | some C =>
    dsimp only [petParamsL2]
    set out_t := (theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.1.choose
    have hout_t := (theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.1.choose_spec
      C.v C.hPq C.hdeg
    rcases hout_t with ⟨hR_ne, hc_deg, _, hbound⟩
    let R_proj : Fin out_t.L → MvPolyVec r (0 + out_t.M) := fun a => projMvPolyVec C.v (out_t.R a)
    let c_proj : Fin out_t.S_card → MvPolyVec r (0 + out_t.M) := fun η => projMvPolyVec C.v (out_t.c η)
    refine ⟨out_t.hL, out_t.hS,
      fun a c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (R_proj a c_idx),
      fun η c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (c_proj η c_idx),
      out_t.tau, (C.d0 : ℝ) ^ (2 ^ (out_t.M + out_t.L)) * out_t.C_Q,
      mul_pos (pow_pos (Nat.cast_pos.mpr C.hd0) _) out_t.hC, ?_, ?_, ?_⟩
    · intro a h0
      apply hR_ne a
      funext c_idx
      have hc0 := congrFun h0 c_idx
      exact MvPolynomial.rename_injective _ (Fin.cast_injective _)
        (hc0.trans (map_zero _).symm)
    · intro η η' hne
      have hdeg := hc_deg η η' hne
      have hren : ∀ (Q : MvPolyVec r (0 + out_t.M)),
          degMvPolyVec (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (Q c_idx)) =
            degMvPolyVec Q := by
        intro Q
        unfold degMvPolyVec
        refine Finset.sup_congr rfl fun c_idx _ => ?_
        apply le_antisymm
        · exact MvPolynomial.totalDegree_rename_le _ _
        · have hinv : MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M).symm)
              (MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (Q c_idx)) = Q c_idx := by
            rw [MvPolynomial.rename_rename]
            have : Fin.cast (Nat.zero_add out_t.M).symm ∘ Fin.cast (Nat.zero_add out_t.M) = id := by
              ext i; simp
            rw [this, MvPolynomial.rename_id]; rfl
          conv_lhs => rw [← hinv]
          exact MvPolynomial.totalDegree_rename_le _ _
      have hsub : (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (c_proj η c_idx)) -
          (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (c_proj η' c_idx)) =
          (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) ((c_proj η - c_proj η') c_idx)) := by
        ext c_idx; simp [Pi.sub_apply, map_sub]
      rw [hsub, hren]
      exact hdeg
    · intro N hN f hfm hfb ft hftm hfl_eq
      have hI : IsSubintervalOf N (Finset.Icc (1 : ℤ) (N : ℤ)) :=
        ⟨fun n hn => Finset.mem_Icc.mp hn, fun a ha b hb c hac hcb =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans hac, hcb.trans (Finset.mem_Icc.mp hb).2⟩⟩
      have hb := hbound Y μY TY C rfl rfl rfl rfl N hN (Finset.Icc 1 N) hI f hfm hfb
      refine hb.trans_eq ?_
      congr 1; congr 1
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => congrArg norm ?_
      have heval_cast : ∀ (Q : MvPolyVec r (0 + out_t.M)),
          evalMvPolyVec Q (appendVec Fin.elim0 h) =
          evalMvPolyVec (fun c_idx => MvPolynomial.rename (Fin.cast (Nat.zero_add out_t.M)) (Q c_idx)) h := by
        intro Q; ext c_idx
        simp only [evalMvPolyVec, MvPolynomial.eval_rename]
        have hvec : appendVec Fin.elim0 h = h ∘ Fin.cast (Nat.zero_add out_t.M) := by
          ext i; dsimp [appendVec, Function.comp]
          refine Fin.addCases (fun j => Fin.elim0 j) (fun j => ?_) i
          rw [Fin.addCases_right]
          congr 1; ext; simp [Fin.cast]
        rw [hvec]
      simp_rw [heval_cast, hfl_eq]
      exact boxProd_integral_factor TX TY π hπ _ u _ out_t.tau ft hftm

/-- Canonical factor-pushed PET-box bound for `U^{s+1}` Gowers moments matching `petParamsGowers`. -/
theorem petParamsGowers_spec
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (TX : ZrAction r X μX) (TY : ZrAction r Y μY)
    (π : Y → X) (hπ : IsCommutingExtension TX TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (s : ℕ) (hs : 1 ≤ s) :
    let (M_s, L_s, S_s) := petParamsGowers hr hk P l hPl hdiff optA s hs
    1 ≤ L_s ∧ 1 ≤ S_s ∧
    ∃ (R : Fin L_s → MvPolyVec r (s + 1 + M_s))
      (c : Fin S_s → MvPolyVec r (s + 1 + M_s))
      (tau : Fin S_s → ℕ) (C_s : ℝ),
      0 < C_s ∧ (∀ a, R a ≠ 0) ∧
      (∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η')) ∧
      ∀ (N : ℕ) (_ : 1 ≤ N)
        (f : Fin k → Y → ℂ) (_ : ∀ m, Measurable (f m)) (_ : ∀ m y, ‖f m y‖ ≤ 1)
        (ft : X → ℂ) (_ : Measurable ft) (_ : ∀ y, f l y = ft (π y)),
        (∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f y)) ^ (2 ^ (s + 1)) ∂μY)
          ^ (2 ^ (M_s + L_s))
        ≤ C_s / (N : ℝ) +
          (C_s / (N : ℝ) ^ (s + 1 + M_s + L_s)) *
            ∑ v ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin M_s => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                ∑ u ∈ Fintype.piFinset (fun _ : Fin L_s => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ x, boxProd TX.act
                      (fun a => evalMvPolyVec (R a) (appendVec v h)) u
                      (fun z => ∏ η : Fin S_s,
                        conjPow (tau η)
                          (ft (TX.act (evalMvPolyVec (c η) (appendVec v h)) z))) x ∂μX‖ := by
  cases optA with
  | none =>
    dsimp only [petParamsGowers]
    set out := (theorem_1_b_c hr hk P l hPl hdiff s hs).choose
    have hout := (theorem_1_b_c hr hk P l hPl hdiff s hs).choose_spec
    rcases hout with ⟨hc_deg, hbound, _⟩
    refine ⟨out.hL, out.hS, out.R, out.c, out.tau, out.C_Q, out.hC, out.hR_ne, hc_deg, ?_⟩
    intro N hN f hfm hfb ft hftm hfl_eq
    have hb := hbound Y μY TY N hN f hfm hfb
    refine hb.trans_eq ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun u _ => congrArg norm ?_
    simp_rw [hfl_eq]
    exact boxProd_integral_factor TX TY π hπ _ u _ out.tau ft hftm
  | some C =>
    dsimp only [petParamsGowers]
    set out_ts := ((theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.2 s hs).choose
    have hout_ts := ((theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q).2.2.2 s hs).choose_spec
      C.v C.hPq C.hdeg
    rcases hout_ts with ⟨hR_ne, hc_deg, _, hbound⟩
    let R_proj : Fin out_ts.L → MvPolyVec r (s + 1 + out_ts.M) := fun a => projMvPolyVec C.v (out_ts.R a)
    let c_proj : Fin out_ts.S_card → MvPolyVec r (s + 1 + out_ts.M) := fun η => projMvPolyVec C.v (out_ts.c η)
    refine ⟨out_ts.hL, out_ts.hS, R_proj, c_proj, out_ts.tau,
      (C.d0 : ℝ) ^ (2 ^ (s + 1 + out_ts.M + out_ts.L)) * out_ts.C_Q,
      mul_pos (pow_pos (Nat.cast_pos.mpr C.hd0) _) out_ts.hC, hR_ne, hc_deg, ?_⟩
    intro N hN f hfm hfb ft hftm hfl_eq
    have hb := hbound Y μY TY C rfl rfl rfl rfl N hN f hfm hfb
    refine hb.trans_eq ?_
    congr 1; congr 1
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun h _ =>
      Finset.sum_congr rfl fun u _ => congrArg norm ?_
    simp_rw [hfl_eq]
    exact boxProd_integral_factor TX TY π hπ _ u _ out_ts.tau ft hftm

end PolyGowersPET
