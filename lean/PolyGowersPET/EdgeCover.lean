-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.PETTheorem
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical RealInnerProductSpace

/-!
# Lemma 12 and Theorem 5(a): Exact Gaussian edge-cover identity and quantitative multiple-mixing criterion
-/

/-- The finite set of unordered 2-element edges `{u, w}` (`u ≠ w`) on a finite vertex set `V`. -/
def completeEdges (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- An edge subset `E ⊆ completeEdges V` is an edge cover of `V` if every `v ∈ V` belongs to
some edge `e ∈ E`. -/
def IsEdgeCover {V : Type*} [Fintype V] (E : Finset (Sym2 V)) : Prop :=
  ∀ v : V, ∃ e ∈ E, v ∈ e

/-- Edge weight `y_{\{u,w\}} = exp(-Cov(Y_u, Y_w)) - 1` lifted to `Sym2 V`. -/
def edgeWeight {V : Type*} (cov : V → V → ℝ) (hcov : ∀ u w, cov u w = cov w u)
    (e : Sym2 V) : ℂ :=
  Sym2.lift ⟨fun u w => Complex.exp (-(cov u w : ℂ)) - 1, fun u w => by dsimp only; rw [hcov u w]⟩ e

/-! ### Private helper lemmas for Lemma 12 -/

private def edgeCov {V : Type*} (cov : V → V → ℝ) (hcov : ∀ u w, cov u w = cov w u)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u w => cov u w, fun u w => hcov u w⟩ e

private def edgesIn {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) : Finset (Sym2 V) :=
  (completeEdges V).filter (fun e => ∀ v ∈ e, v ∈ A)

private def coverVerts {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ E, v ∈ e)

private lemma mem_edgesIn_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset V} {e : Sym2 V} :
    e ∈ edgesIn A ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ A := by
  simp [edgesIn, completeEdges]

private lemma sum_offDiag_eq_two_mul_edgesIn {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (cov : V → V → ℝ) (hcov : ∀ u w, cov u w = cov w u) :
    ∑ p ∈ A.offDiag, cov p.1 p.2 = 2 * ∑ e ∈ edgesIn A, edgeCov cov hcov e := by
  have hmaps : ∀ p ∈ A.offDiag, s(p.1, p.2) ∈ edgesIn A := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [mem_edgesIn_iff]
    refine ⟨by simp [Sym2.mk_isDiag_iff, hp.2.2], ?_⟩
    intro v hv
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hp.1
    · exact hp.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [mem_edgesIn_iff] at he
  rcases he with ⟨hnd, hsub⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      intro h; apply hnd; simp [h]
    have ha : a ∈ A := hsub a (by simp)
    have hb : b ∈ A := hsub b (by simp)
    have hfib : A.offDiag.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨_, _, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (by intro h; apply hab; exact (Prod.mk.inj h).1)]
    simp [edgeCov, hcov b a, two_mul]

private lemma sum_sq_cov_split {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) (cov : V → V → ℝ) (hcov : ∀ u w, cov u w = cov w u) :
    ∑ u ∈ A, ∑ w ∈ A, cov u w =
      ∑ v ∈ A, cov v v + 2 * ∑ e ∈ edgesIn A, edgeCov cov hcov e := by
  have hprod : ∑ u ∈ A, ∑ w ∈ A, cov u w = ∑ p ∈ A ×ˢ A, cov p.1 p.2 :=
    (Finset.sum_product (s := A) (t := A) (f := fun p : V × V => cov p.1 p.2)).symm
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p : V × V => p.1 = p.2)]
  have hdiag : ∑ p ∈ (A ×ˢ A).filter (fun p : V × V => p.1 = p.2), cov p.1 p.2 =
      ∑ v ∈ A, cov v v := by
    refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp only at h
      ext
      · exact h
      · rw [← hp₁.2, ← hp₂.2, h]
    · intro v hv
      rw [Finset.mem_coe] at hv
      exact ⟨(v, v), by simp [hv], rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [hp.2]
  have hoff : (A ×ˢ A).filter (fun p : V × V => ¬ p.1 = p.2) = A.offDiag := by
    ext ⟨x, y⟩
    simp [Finset.mem_offDiag, and_assoc]
  rw [hdiag, hoff, sum_offDiag_eq_two_mul_edgesIn A cov hcov]

private lemma card_completeEdges {V : Type*} [Fintype V] [DecidableEq V] :
    (completeEdges V).card = Nat.choose (Fintype.card V) 2 := by
  have hsum := sum_offDiag_eq_two_mul_edgesIn (Finset.univ : Finset V) (fun _ _ => (1 : ℝ))
    (fun _ _ => rfl)
  have hedges : edgesIn (Finset.univ : Finset V) = completeEdges V := by
    ext e; simp [edgesIn]
  rw [hedges] at hsum
  have hleft : ∑ _p ∈ (Finset.univ : Finset V).offDiag, (1 : ℝ) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.offDiag_card, Finset.card_univ]
    have hmul : Fintype.card V * Fintype.card V - Fintype.card V =
        Fintype.card V * (Fintype.card V - 1) := by
      cases hc : Fintype.card V with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        ring_nf
        omega
    rw [hmul]
  have hright : ∑ e ∈ completeEdges V, edgeCov (fun _ _ => (1 : ℝ)) (fun _ _ => rfl) e =
      ((completeEdges V).card : ℝ) := by
    have h1 : ∀ e ∈ completeEdges V,
        edgeCov (fun _ _ => (1 : ℝ)) (fun _ _ => rfl) e = (1 : ℝ) := by
      intro e _
      induction e using Sym2.ind with
      | _ a b => rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hleft, hright] at hsum
  have hnat : Fintype.card V * (Fintype.card V - 1) = 2 * (completeEdges V).card := by
    exact_mod_cast hsum
  rw [Nat.choose_two_right]
  omega

private lemma gaussian_sum_charFun_eq
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V]
    (Y : V → Ω → ℝ) (hG : IsGaussianProcess Y μ)
    (hY0 : ∀ v, ∫ ω, Y v ω ∂μ = 0) (A : Finset V) :
    ∫ ω, Complex.exp (Complex.I * (∑ v ∈ A, Y v ω : ℝ)) ∂μ =
      Complex.exp (-((∑ u ∈ A, ∑ w ∈ A, ∫ ω, Y u ω * Y w ω ∂μ : ℝ) : ℂ) / 2) := by
  let Z : Ω → ℝ := fun ω => ∑ v ∈ A, Y v ω
  have hZG : HasGaussianLaw Z μ := hG.hasGaussianLaw_fun_sum (I := A)
  have hcf := hZG.charFun_map_eq (1 : ℝ)
  have hlhs : charFun (μ.map Z) (1 : ℝ) = ∫ ω, Complex.exp (Complex.I * (Z ω : ℂ)) ∂μ := by
    rw [charFun_apply_real, integral_map hZG.aemeasurable (by fun_prop)]
    congr 1; ext ω
    simp [mul_comm]
  have hmean : ∫ ω, Z ω ∂μ = 0 := by
    change ∫ ω, ∑ v ∈ A, Y v ω ∂μ = 0
    rw [integral_finsetSum A (fun v _ => (hG.hasGaussianLaw_eval v).integrable)]
    simp [hY0]
  have hinner : (fun ω => inner ℝ (1 : ℝ) (Z ω)) = Z := by
    ext ω; simp
  have hvar : variance Z μ = ∑ u ∈ A, ∑ w ∈ A, ∫ ω, Y u ω * Y w ω ∂μ := by
    rw [variance_eq_integral hZG.aemeasurable]
    simp only [hmean, sub_zero, Z]
    have hsq : ∀ ω, (∑ v ∈ A, Y v ω) ^ 2 = ∑ u ∈ A, ∑ w ∈ A, Y u ω * Y w ω := by
      intro ω; rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    have hint_mul : ∀ u w : V, Integrable (fun ω => Y u ω * Y w ω) μ := fun u w =>
      (hG.hasGaussianLaw_eval u).memLp_two.integrable_mul (hG.hasGaussianLaw_eval w).memLp_two
    rw [integral_finsetSum A (fun u _ => integrable_finsetSum A (fun w _ => hint_mul u w))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum A (fun w _ => hint_mul u w)]
  rw [hlhs, hinner, hmean, hvar] at hcf
  rw [Complex.ofReal_zero, zero_mul, zero_sub, ← neg_div] at hcf
  exact hcf

private lemma abs_exp_sub_one_le {a : ℝ} (ha : |a| ≤ 1) :
    |Real.exp a - 1| ≤ (Real.exp 1 - 1) * |a| := by
  rcases le_total 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha ⊢
    have hge : 1 ≤ Real.exp a := Real.one_le_exp h0
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (sub_nonneg.mpr ha) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
    linarith
  · rw [abs_of_nonpos h0] at ha ⊢
    have hle : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr h0
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have h1 := Real.add_one_le_exp a
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith

/-- Lemma 12 (`lem:edgecover`), Part 1: Exact Gaussian edge-cover identity `(26)`. -/
theorem lemma_12_edge_cover_identity
    {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype V] [DecidableEq V]
    (Y : V → Ω → ℝ) (hG : IsGaussianProcess Y μ)
    (hYm : ∀ v, Measurable (Y v)) (hY0 : ∀ v, ∫ ω, Y v ω ∂μ = 0) :
    let c : V → ℂ := fun v => ∫ ω, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μ
    let cov : V → V → ℝ := fun u w => ∫ ω, Y u ω * Y w ω ∂μ
    let hcov : ∀ u w, cov u w = cov w u := fun u w => by simp [cov, mul_comm]
    ∫ ω, ∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - c v) ∂μ
      = (∏ v : V, c v) *
          ∑ E ∈ (completeEdges V).powerset.filter IsEdgeCover,
            ∏ e ∈ E, edgeWeight cov hcov e := by
  intro c cov hcov
  have hc_eq : ∀ v : V, c v = Complex.exp (-(cov v v : ℂ) / 2) := by
    intro v
    have h := gaussian_sum_charFun_eq Y hG hY0 {v}
    simpa [c, cov] using h
  have hA_exp : ∀ A : Finset V,
      ∫ ω, (∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) ∂μ =
        (∏ v ∈ A, c v) * ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e := by
    intro A
    have hprod_eq : ∀ ω, (∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) =
        Complex.exp (Complex.I * (∑ v ∈ A, Y v ω : ℝ)) := by
      intro ω
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
    simp_rw [hprod_eq]
    rw [gaussian_sum_charFun_eq Y hG hY0 A]
    have hsplit := sum_sq_cov_split A cov hcov
    have harg : -((∑ u ∈ A, ∑ w ∈ A, cov u w : ℝ) : ℂ) / 2 =
        (∑ v ∈ A, -(cov v v : ℂ) / 2) + ∑ e ∈ edgesIn A, -(edgeCov cov hcov e : ℂ) := by
      rw [hsplit]
      push_cast
      rw [neg_add, add_div, ← Finset.sum_neg_distrib, Finset.sum_div]
      congr 1
      calc -(2 * ∑ e ∈ edgesIn A, (edgeCov cov hcov e : ℂ)) / 2
          = -(∑ e ∈ edgesIn A, (edgeCov cov hcov e : ℂ)) := by ring
        _ = ∑ e ∈ edgesIn A, -(edgeCov cov hcov e : ℂ) := by rw [Finset.sum_neg_distrib]
    change Complex.exp (-((∑ u ∈ A, ∑ w ∈ A, cov u w : ℝ) : ℂ) / 2) = _
    rw [harg, Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => (hc_eq v).symm
    · have h1add : ∀ e ∈ edgesIn A,
          Complex.exp (-(edgeCov cov hcov e : ℂ)) = 1 + edgeWeight cov hcov e := by
        intro e _
        induction e using Sym2.ind with
        | _ a b =>
          simp [edgeCov, edgeWeight]
      rw [Finset.prod_congr rfl h1add, Finset.prod_one_add]
  have hexpand : ∀ ω, ∏ v : V, (Complex.exp (Complex.I * (Y v ω : ℂ)) - c v) =
      ∑ A ∈ (Finset.univ : Finset V).powerset,
        (∏ v ∈ Finset.univ \ A, (-c v)) * ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ)) := by
    intro ω
    have h := Finset.prod_add (s := (Finset.univ : Finset V))
      (f := fun v => Complex.exp (Complex.I * (Y v ω : ℂ))) (g := fun v => -c v)
    simp only [← sub_eq_add_neg] at h
    rw [h]
    refine Finset.sum_congr rfl fun A _ => mul_comm _ _
  simp_rw [hexpand]
  have hint_term : ∀ A ∈ (Finset.univ : Finset V).powerset,
      Integrable (fun ω =>
        (∏ v ∈ Finset.univ \ A, (-c v)) * ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ))) μ := by
    intro A _
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (Filter.Eventually.of_forall ?_)
    · exact Finset.measurable_prod A fun v _ =>
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hYm v)))
    · intro ω
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun v _ => norm_nonneg _) fun v _ => ?_
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [integral_finsetSum _ hint_term]
  have hstep : ∑ A ∈ (Finset.univ : Finset V).powerset,
      ∫ ω, (∏ v ∈ Finset.univ \ A, (-c v)) * ∏ v ∈ A, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μ =
      (∏ v : V, c v) *
        ∑ A ∈ (Finset.univ : Finset V).powerset,
          ((-1 : ℂ) ^ (Finset.univ \ A).card *
            ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [integral_const_mul, hA_exp A]
    have hneg : ∏ v ∈ Finset.univ \ A, (-c v) =
        (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ v ∈ Finset.univ \ A, c v := by
      rw [Finset.prod_neg]
    have hprod_c : (∏ v ∈ Finset.univ \ A, c v) * (∏ v ∈ A, c v) = ∏ v : V, c v := by
      rw [Finset.prod_sdiff (Finset.mem_powerset.mp hA)]
    rw [hneg]
    calc (-1 : ℂ) ^ (Finset.univ \ A).card * (∏ v ∈ Finset.univ \ A, c v) *
          ((∏ v ∈ A, c v) * ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e)
        = ((∏ v ∈ Finset.univ \ A, c v) * ∏ v ∈ A, c v) *
          ((-1 : ℂ) ^ (Finset.univ \ A).card *
            ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e) := by ring
      _ = (∏ v : V, c v) *
          ((-1 : ℂ) ^ (Finset.univ \ A).card *
            ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e) := by rw [hprod_c]
  rw [hstep]
  congr 1
  have hsub_iff : ∀ A : Finset V, ∀ E ∈ (completeEdges V).powerset,
      E ∈ (edgesIn A).powerset ↔ coverVerts E ⊆ A := by
    intro A E hE
    rw [Finset.mem_powerset] at hE ⊢
    constructor
    · intro h v hv
      simp only [coverVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨e, heE, hve⟩
      exact (mem_edgesIn_iff.mp (h heE)).2 v hve
    · intro h e heE
      rw [mem_edgesIn_iff]
      refine ⟨(Finset.mem_filter.mp (hE heE)).2, fun v hve => h ?_⟩
      simp only [coverVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e, heE, hve⟩
  have hswap : ∑ A ∈ (Finset.univ : Finset V).powerset,
      (-1 : ℂ) ^ (Finset.univ \ A).card *
        ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e =
      ∑ E ∈ (completeEdges V).powerset,
        (∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => coverVerts E ⊆ A),
          (-1 : ℂ) ^ (Finset.univ \ A).card) *
        ∏ e ∈ E, edgeWeight cov hcov e := by
    have h1 : ∀ A ∈ (Finset.univ : Finset V).powerset,
        (-1 : ℂ) ^ (Finset.univ \ A).card *
          ∑ E ∈ (edgesIn A).powerset, ∏ e ∈ E, edgeWeight cov hcov e =
        ∑ E ∈ (completeEdges V).powerset,
          if coverVerts E ⊆ A then
            (-1 : ℂ) ^ (Finset.univ \ A).card * ∏ e ∈ E, edgeWeight cov hcov e
          else 0 := by
      intro A _
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext E
      simp only [Finset.mem_filter]
      constructor
      · intro hE
        have hE' : E ∈ (completeEdges V).powerset :=
          Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hE).trans (Finset.filter_subset _ _))
        exact ⟨hE', (hsub_iff A E hE').mp hE⟩
      · rintro ⟨hE', hsub⟩
        exact (hsub_iff A E hE').mpr hsub
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
  rw [hswap]
  have hie : ∀ E ∈ (completeEdges V).powerset,
      (∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => coverVerts E ⊆ A),
        (-1 : ℂ) ^ (Finset.univ \ A).card) =
      if IsEdgeCover E then 1 else 0 := by
    intro E _
    let R := Finset.univ \ coverVerts E
    have hbij : ∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => coverVerts E ⊆ A),
        (-1 : ℂ) ^ (Finset.univ \ A).card =
        ∑ B ∈ R.powerset, (-1 : ℂ) ^ B.card := by
      refine Finset.sum_nbij (fun A => Finset.univ \ A) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
        intro x hx
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        exact fun hxc => hx (hA.2 hxc)
      · intro A₁ _ A₂ _ h
        ext x
        have hx := Finset.ext_iff.mp h x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        tauto
      · intro B hB
        refine ⟨Finset.univ \ B, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_powerset] at hB
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.subset_univ _, fun x hx => ?_⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hxB
          have hxR := hB hxB
          simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and] at hxR
          exact hxR hx
        · ext x; simp
      · intro A _; rfl
    rw [hbij]
    have hpow : ∑ B ∈ R.powerset, (-1 : ℂ) ^ B.card = ∏ _x ∈ R, (1 + (-1 : ℂ)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp
    rw [hpow]
    have hiff : R = ∅ ↔ IsEdgeCover E := by
      simp only [R, Finset.sdiff_eq_empty_iff_subset, Finset.subset_iff, Finset.mem_univ,
        true_implies, coverVerts, Finset.mem_filter, true_and, IsEdgeCover]
    by_cases hcovE : IsEdgeCover E
    · rw [ite_eq_left hcovE, hiff.mpr hcovE, Finset.prod_empty]
    · rw [ite_eq_right hcovE]
      have hRne : R.Nonempty := Finset.ne_empty_iff_nonempty.mp (mt hiff.mp hcovE)
      rcases hRne with ⟨x, hx⟩
      exact Finset.prod_eq_zero hx (by norm_num)
  have hfinal : ∑ E ∈ (completeEdges V).powerset,
      (∑ A ∈ (Finset.univ : Finset V).powerset.filter (fun A => coverVerts E ⊆ A),
        (-1 : ℂ) ^ (Finset.univ \ A).card) *
      ∏ e ∈ E, edgeWeight cov hcov e =
      ∑ E ∈ (completeEdges V).powerset,
        if IsEdgeCover E then ∏ e ∈ E, edgeWeight cov hcov e else 0 := by
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [hie E hE]
    split_ifs <;> simp
  rw [hfinal, ← Finset.sum_filter]

/-- Lemma 12 (`lem:edgecover`), Part 2: Quantitative `δ^{|V|/2}` bound `(27)` for even
`|V| ≥ 2` and `max_{u ≠ w} |Cov(Y_u, Y_w)| ≤ δ ≤ 1/2`. -/
theorem lemma_12_edge_cover_bound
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
  let _ := hV2
  let _ := hVeven
  intro c
  let cov : V → V → ℝ := fun u w => ∫ ω, Y u ω * Y w ω ∂μ
  have hcov : ∀ u w, cov u w = cov w u := fun u w => by simp [cov, mul_comm]
  rw [lemma_12_edge_cover_identity Y hG hYm hY0, norm_mul]
  have hc_norm : ‖∏ v : V, c v‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun v _ => norm_nonneg _) fun v _ => ?_
    have hcv : c v = Complex.exp (-(cov v v : ℂ) / 2) := by
      have h := gaussian_sum_charFun_eq Y hG hY0 {v}
      simpa [c, cov] using h
    rw [hcv]
    have harg : (-(cov v v : ℂ) / 2) = ((-(cov v v) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal]
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ cov v v := integral_nonneg fun ω => mul_self_nonneg (Y v ω)
    linarith
  have hbase_nonneg : 0 ≤ (Real.exp 1 - 1) * δ := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact mul_nonneg (sub_nonneg.mpr he1) hδ0
  have hbase_le_one : (Real.exp 1 - 1) * δ ≤ 1 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith
  have hedge_bound : ∀ e ∈ completeEdges V,
      ‖edgeWeight cov hcov e‖ ≤ (Real.exp 1 - 1) * δ := by
    intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := fun h => hnd (by simp [h])
      have hreal : edgeWeight cov hcov s(u, w) = ((Real.exp (-cov u w) - 1 : ℝ) : ℂ) := by
        simp [edgeWeight, Complex.ofReal_exp]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have hab : |-cov u w| ≤ δ := by
        rw [abs_neg]; exact hcov_le u w huw
      have h1 := abs_exp_sub_one_le (le_trans hab (by linarith))
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      exact le_trans h1 (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr he1))
  have hcover_card : ∀ E ∈ (completeEdges V).powerset.filter IsEdgeCover,
      Fintype.card V / 2 ≤ E.card := by
    intro E hE
    have hcovE : IsEdgeCover E := (Finset.mem_filter.mp hE).2
    have hsub : (Finset.univ : Finset V) ⊆ E.biUnion Sym2.toFinset := by
      intro v _
      rcases hcovE v with ⟨e, heE, hve⟩
      exact Finset.mem_biUnion.mpr ⟨e, heE, Sym2.mem_toFinset.mpr hve⟩
    have hle : Fintype.card V ≤ 2 * E.card := by
      calc Fintype.card V
          = (Finset.univ : Finset V).card := rfl
        _ ≤ (E.biUnion Sym2.toFinset).card := Finset.card_le_card hsub
        _ ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => by
            induction e using Sym2.ind with
            | _ a b =>
              have h2 : (s(a, b) : Sym2 V).toFinset = {a, b} := by
                ext x; simp
              rw [h2]
              exact Finset.card_le_two
        _ = 2 * E.card := by simp [mul_comm]
    omega
  have hsum_bound : ‖∑ E ∈ (completeEdges V).powerset.filter IsEdgeCover,
      ∏ e ∈ E, edgeWeight cov hcov e‖ ≤
      (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
        ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := by
    calc ‖∑ E ∈ (completeEdges V).powerset.filter IsEdgeCover,
            ∏ e ∈ E, edgeWeight cov hcov e‖
        ≤ ∑ E ∈ (completeEdges V).powerset.filter IsEdgeCover,
            ‖∏ e ∈ E, edgeWeight cov hcov e‖ := norm_sum_le _ _
      _ ≤ ∑ _E ∈ (completeEdges V).powerset.filter IsEdgeCover,
            ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := by
          refine Finset.sum_le_sum fun E hE => ?_
          have hEsub : E ⊆ completeEdges V :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
          rw [norm_prod]
          calc ∏ e ∈ E, ‖edgeWeight cov hcov e‖
              ≤ ∏ _e ∈ E, ((Real.exp 1 - 1) * δ) :=
                Finset.prod_le_prod₀ (fun e _ => norm_nonneg _)
                  (fun e he => hedge_bound e (hEsub he))
            _ = ((Real.exp 1 - 1) * δ) ^ E.card := by simp
            _ ≤ ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) :=
                pow_le_pow_of_le_one hbase_nonneg hbase_le_one (hcover_card E hE)
      _ = (((completeEdges V).powerset.filter IsEdgeCover).card : ℝ) *
            ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := by
          simp
      _ ≤ (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
            ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hbase_nonneg _)
          have hcard_le : ((completeEdges V).powerset.filter IsEdgeCover).card ≤
              2 ^ (Nat.choose (Fintype.card V) 2) := by
            calc ((completeEdges V).powerset.filter IsEdgeCover).card
                ≤ (completeEdges V).powerset.card := Finset.card_filter_le _ _
              _ = 2 ^ (completeEdges V).card := Finset.card_powerset _
              _ = 2 ^ (Nat.choose (Fintype.card V) 2) := by rw [card_completeEdges]
          exact_mod_cast hcard_le
  calc ‖∏ v : V, c v‖ *
        ‖∑ E ∈ (completeEdges V).powerset.filter IsEdgeCover, ∏ e ∈ E, edgeWeight cov hcov e‖
      ≤ 1 * ((2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
          ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2)) :=
        mul_le_mul hc_norm hsum_bound (norm_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ (Nat.choose (Fintype.card V) 2) *
          ((Real.exp 1 - 1) * δ) ^ (Fintype.card V / 2) := one_mul _

/-! ### Private helper lemmas for Theorem 5(a) -/

private lemma conjPow_mul (m : ℕ) (z w : ℂ) :
    conjPow m (z * w) = conjPow m z * conjPow m w := by
  unfold conjPow
  split_ifs <;> simp

private lemma conjPow_prod {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℂ) :
    conjPow m (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow m (f i) := by
  unfold conjPow
  split_ifs <;> simp

private lemma conjPow_conjPow (m n : ℕ) (z : ℂ) :
    conjPow m (conjPow n z) = conjPow (m + n) z := by
  unfold conjPow
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have : (m + n) % 2 = 0 := by omega
    simp [hm, hn, this]
  · have : (m + n) % 2 = 1 := by omega
    simp [hm, hn, this]
  · have : (m + n) % 2 = 1 := by omega
    simp [hm, hn, this]
  · have : (m + n) % 2 = 0 := by omega
    simp [hm, hn, this]

private lemma norm_conjPow (m : ℕ) (z : ℂ) : ‖conjPow m z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs <;> simp

private lemma gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  split_ifs
  · exact le_refl 0
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (le_max_left 0 _) _

private lemma tendsto_finset_sum_zero {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 0) := by
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    have h1 := hf a (Finset.mem_cons_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
    simpa using h1.add h2

private lemma gowersNorm_const_mul (q N : ℕ) (hq : 1 ≤ q) (c₀ : ℂ) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => c₀ * a n) = ‖c₀‖ * gowersNorm q N a := by
  unfold gowersNorm
  have hne0 : q ≠ 0 := by omega
  rw [ite_eq_right hne0, ite_eq_right hne0]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    simp only [← Finset.mul_sum]
    have hcomm : (N : ℂ)⁻¹ * (c₀ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) =
        c₀ * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) := by ring
    rw [hcomm, norm_mul]
  · rw [ite_eq_right hq1, ite_eq_right hq1]
    have hbox : gowersBoxSum q N (fun n => c₀ * a n) =
        ((‖c₀‖ ^ (2 ^ q) : ℝ) : ℂ) * gowersBoxSum q N a := by
      unfold gowersBoxSum
      have hterm : ∀ n h,
          ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (fun m => c₀ * a m) (n + boolDot ε h)) =
          ((‖c₀‖ ^ (2 ^ q) : ℝ) : ℂ) *
            ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h)) := by
        intro n h
        have h1 : ∀ ε : Fin q → Bool,
            conjPow (boolCard ε) (truncSeq N (fun m => c₀ * a m) (n + boolDot ε h)) =
            conjPow (boolCard ε) c₀ * conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h)) := by
          intro ε
          unfold truncSeq; split_ifs
          · exact conjPow_mul _ _ _
          · unfold conjPow; split_ifs <;> simp
        simp_rw [h1, Finset.prod_mul_distrib]
        congr 1
        have hq_pos : 0 < q := by omega
        let i0 : Fin q := ⟨0, hq_pos⟩
        have hpair : ∏ ε : Fin q → Bool, conjPow (boolCard ε) c₀ =
            (∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = false),
              conjPow (boolCard ε) c₀) *
            (∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = true),
              conjPow (boolCard ε) c₀) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ε : Fin q → Bool => ε i0 = false)]
          congr 1
          refine Finset.prod_congr (by ext ε; simp) fun _ _ => rfl
        rw [hpair]
        let flip0 : (Fin q → Bool) → (Fin q → Bool) := fun ε => Function.update ε i0 (!ε i0)
        have hflip_inv : ∀ ε, flip0 (flip0 ε) = ε := by
          intro ε; ext i
          by_cases h0 : i = i0
          · subst h0; simp [flip0]
          · simp [flip0, h0]
        have hbij : ∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = true),
            conjPow (boolCard ε) c₀ =
            ∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = false),
              conjPow (boolCard ε + 1) c₀ := by
          refine Finset.prod_nbij flip0 ?_ ?_ ?_ ?_
          · intro ε hε
            rw [Finset.mem_filter] at hε ⊢
            exact ⟨Finset.mem_univ _, by simp [flip0, hε.2]⟩
          · intro ε₁ _ ε₂ _ h
            have := congrArg flip0 h
            rwa [hflip_inv, hflip_inv] at this
          · intro ε hε
            rw [Finset.mem_coe, Finset.mem_filter] at hε
            exact ⟨flip0 ε, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [flip0, hε.2]⟩, hflip_inv ε⟩
          · intro ε hε
            rw [Finset.mem_filter] at hε
            congr 1
            unfold boolCard
            have hsub : (Finset.univ.filter (fun a => ε a = true)) =
                insert i0 (Finset.univ.filter (fun a => flip0 ε a = true)) := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases h0 : a = i0
              · subst h0; simp [hε.2, flip0]
              · simp [flip0, h0]
            rw [hsub, Finset.card_insert_of_notMem]
            simp [flip0, hε.2]
        rw [hbij, ← Finset.prod_mul_distrib]
        have hmul_c : ∀ ε : Fin q → Bool,
            conjPow (boolCard ε) c₀ * conjPow (boolCard ε + 1) c₀ = ((‖c₀‖ ^ 2 : ℝ) : ℂ) := by
          intro ε
          unfold conjPow
          rcases Nat.mod_two_eq_zero_or_one (boolCard ε) with hm | hm
          · have h1 : (boolCard ε + 1) % 2 = 1 := by omega
            simp [hm, h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · have h1 : (boolCard ε + 1) % 2 = 0 := by omega
            simp [hm, h1, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [hmul_c, Finset.prod_const]
        have hcard_half : (Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = false)).card =
            2 ^ (q - 1) := by
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q → Bool)))
            (p := fun ε => ε i0 = false)
          have heq_card : (Finset.univ.filter (fun ε : Fin q → Bool => ¬ ε i0 = false)).card =
              (Finset.univ.filter (fun ε : Fin q → Bool => ε i0 = false)).card := by
            refine Finset.card_nbij flip0 ?_ ?_ ?_
            · intro ε hε
              rw [Finset.mem_coe, Finset.mem_filter] at hε ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              cases h0 : ε i0
              · exact absurd h0 hε.2
              · simp [flip0, h0]
            · intro ε₁ _ ε₂ _ h
              have := congrArg flip0 h
              rwa [hflip_inv, hflip_inv] at this
            · intro ε hε
              rw [Finset.mem_coe, Finset.mem_filter] at hε
              exact ⟨flip0 ε, by rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [flip0, hε.2]⟩, hflip_inv ε⟩
          rw [heq_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
          have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq]
          omega
        rw [hcard_half, ← Complex.ofReal_pow, ← pow_mul]
        have hexp : 2 * 2 ^ (q - 1) = 2 ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
        rw [hexp]
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hbox, Complex.re_ofReal_mul]
    have hmax : max 0 (‖c₀‖ ^ (2 ^ q) * (gowersBoxSum q N a).re) =
        ‖c₀‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N a).re := by
      rw [mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg c₀) _), mul_zero]
    rw [hmax]
    change (‖c₀‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N a).re) ^ ((2 : ℝ) ^ q)⁻¹ =
      ‖c₀‖ * (max 0 (gowersBoxSum q N a).re) ^ ((2 : ℝ) ^ q)⁻¹
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg c₀) _) (le_max_left 0 _),
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c₀)]
    have hmul : ((2 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hmul, Real.rpow_one]

private lemma gowersNorm_finset_sum {ι : Type*} (S : Finset ι) (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (a : ι → ℤ → ℂ) :
    gowersNorm q N (fun n => ∑ i ∈ S, a i n) ≤ ∑ i ∈ S, gowersNorm q N (a i) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : gowersNorm q N (fun _ => 0) = 0 := by
      have h := gowersNorm_const_mul q N hq 0 (fun _ => 0)
      simpa using h
    exact le_of_eq h0
  | cons i S hi ih =>
    simp only [Finset.sum_cons]
    exact le_trans (lemma_7_a_triangle q N hq hN _ _) (add_le_add le_rfl ih)

private lemma boxProd_expand_product
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r L S_card : ℕ}
    (T : ZrAction r X μ)
    (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ)
    (c : Fin S_card → Fin r → ℤ) (tau : Fin S_card → ℕ)
    (g : X → ℂ) (x : X) :
    boxProd T.act R u (fun z => ∏ η : Fin S_card, conjPow (tau η) (g (T.act (c η) z))) x =
      ∏ p : (Fin L → Bool) × Fin S_card,
        conjPow (boolCard p.1 + tau p.2)
          (g (T.act (c p.2 + ∑ a : Fin L, if p.1 a then u a • R a else 0) x)) := by
  unfold boxProd
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ε _ => ?_
  rw [conjPow_prod]
  refine Finset.prod_congr rfl fun η _ => ?_
  rw [conjPow_conjPow, ← T.act_add]

private def vertexMvPoly {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (p : (Fin L → Bool) × Fin S_card) : MvPolyVec r (P + L) :=
  fun coord =>
    MvPolynomial.rename (Fin.castAdd L) (c p.2 coord) +
      ∑ a : Fin L,
        if p.1 a then MvPolynomial.X (Fin.natAdd P a) * MvPolynomial.rename (Fin.castAdd L) (R a coord)
        else 0

private lemma eval_vertexMvPoly {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (p : (Fin L → Bool) × Fin S_card) (y : Fin P → ℤ) (u : Fin L → ℤ) :
    evalMvPolyVec (vertexMvPoly R c p) (appendVec y u) =
      evalMvPolyVec (c p.2) y +
        ∑ a : Fin L, if p.1 a then u a • evalMvPolyVec (R a) y else 0 := by
  ext coord
  simp only [evalMvPolyVec, vertexMvPoly, Pi.add_apply, Finset.sum_apply, map_add, map_sum,
    MvPolynomial.eval_rename]
  have hcomp : appendVec y u ∘ Fin.castAdd L = y := by
    ext i; simp [appendVec]
  rw [hcomp]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [evalMvPolyVec, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, hcomp, appendVec,
      Pi.smul_apply]
  · simp

private lemma vertexMvPoly_diff_exists_deg_pos {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (hR : ∀ a, R a ≠ 0)
    (hc : ∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η'))
    {p p' : (Fin L → Bool) × Fin S_card} (hne : p ≠ p') :
    ∃ coord : Fin r,
      (vertexMvPoly R c p - vertexMvPoly R c p') coord ≠ 0 ∧
      1 ≤ ((vertexMvPoly R c p - vertexMvPoly R c p') coord).totalDegree := by
  by_cases hε : p.1 = p'.1
  · have hη : p.2 ≠ p'.2 := fun h => hne (Prod.ext hε h)
    have hdeg := hc p.2 p'.2 hη
    unfold degMvPolyVec at hdeg
    have hex : ∃ coord : Fin r, 1 ≤ ((c p.2 - c p'.2) coord).totalDegree := by
      by_contra hall
      push Not at hall
      have hle : Finset.univ.sup (fun coord : Fin r => ((c p.2 - c p'.2) coord).totalDegree) ≤ 0 :=
        Finset.sup_le fun coord _ => (Nat.lt_one_iff.mp (hall coord)).le
      omega
    rcases hex with ⟨coord, hcoord⟩
    refine ⟨coord, ?_, ?_⟩
    · have hsub : (vertexMvPoly R c p - vertexMvPoly R c p') coord =
          MvPolynomial.rename (Fin.castAdd L) ((c p.2 - c p'.2) coord) := by
        change vertexMvPoly R c p coord - vertexMvPoly R c p' coord = _
        simp [vertexMvPoly, hε, map_sub]
      rw [hsub]
      have hne0 : (c p.2 - c p'.2) coord ≠ 0 := by
        intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hcoord; omega
      intro h0
      exact hne0 (MvPolynomial.rename_injective _ (Fin.castAdd_injective P L) (by simpa using h0))
    · have hsub : (vertexMvPoly R c p - vertexMvPoly R c p') coord =
          MvPolynomial.rename (Fin.castAdd L) ((c p.2 - c p'.2) coord) := by
        change vertexMvPoly R c p coord - vertexMvPoly R c p' coord = _
        simp [vertexMvPoly, hε, map_sub]
      rw [hsub]
      have htd : (MvPolynomial.rename (Fin.castAdd L) ((c p.2 - c p'.2) coord)).totalDegree =
          ((c p.2 - c p'.2) coord).totalDegree := by
        refine le_antisymm (MvPolynomial.totalDegree_rename_le _ _) ?_
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hmem : m.mapDomain (Fin.castAdd L) ∈
            (MvPolynomial.rename (Fin.castAdd L) ((c p.2 - c p'.2) coord)).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢
          rwa [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective P L)]
        have hle := Finset.le_sup (f := fun s : Fin (P + L) →₀ ℕ => s.sum fun _ e => e) hmem
        have hsum : (m.mapDomain (Fin.castAdd L)).sum (fun _ e => e) = m.sum (fun _ e => e) := by
          exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        rwa [← hsum]
      omega
  · have hex_a : ∃ a₀ : Fin L, p.1 a₀ ≠ p'.1 a₀ := by
      by_contra hall; push Not at hall; exact hε (funext hall)
    rcases hex_a with ⟨a₀, ha₀⟩
    have hex_c : ∃ coord : Fin r, R a₀ coord ≠ 0 := by
      by_contra hall; push Not at hall; exact hR a₀ (funext hall)
    rcases hex_c with ⟨coord, hRne⟩
    have hsupp : (R a₀ coord).support.Nonempty := MvPolynomial.support_nonempty.mpr hRne
    rcases hsupp with ⟨m, hm⟩
    rw [MvPolynomial.mem_support_iff] at hm
    let m' : Fin (P + L) →₀ ℕ := m.mapDomain (Fin.castAdd L) + Finsupp.single (Fin.natAdd P a₀) 1
    have hcoeff_castAdd : ∀ q : MvPolynomial (Fin P) ℤ,
        (MvPolynomial.rename (Fin.castAdd L) q).coeff m' = 0 := by
      intro q
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro d hd
      have h1 : m' (Fin.natAdd P a₀) = 1 := by
        simp only [m', add_apply, Finsupp.single_eq_same]
        have hz : m.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        omega
      have h0 : d.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      rw [hd] at h0
      omega
    have hcoeff_other : ∀ a : Fin L, a ≠ a₀ → ∀ q : MvPolynomial (Fin P) ℤ,
        (MvPolynomial.X (Fin.natAdd P a) * MvPolynomial.rename (Fin.castAdd L) q).coeff m' = 0 := by
      intro a hane q
      rw [MvPolynomial.coeff_X_mul']
      split_ifs with hle
      · rw [MvPolynomial.coeff_rename_eq_zero]
        intro d hd
        have h1 : (m' - Finsupp.single (Fin.natAdd P a) 1 : Fin (P + L) →₀ ℕ) (Fin.natAdd P a₀) = 1 := by
          rw [Finsupp.tsub_apply]
          simp only [m', add_apply, Finsupp.single_eq_same]
          have hne' : Fin.natAdd P a ≠ Fin.natAdd P a₀ := fun h => hane (Fin.natAdd_injective _ _ h)
          rw [Finsupp.single_eq_of_ne hne'.symm]
          have hz : m.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]
            rintro ⟨i, hi⟩
            have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
            simp only [Fin.val_castAdd, Fin.val_natAdd] at this
            omega
          omega
        have h0 : d.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        rw [hd] at h0
        omega
      · rfl
    have hcoeff_same : ∀ q : MvPolynomial (Fin P) ℤ,
        (MvPolynomial.X (Fin.natAdd P a₀) * MvPolynomial.rename (Fin.castAdd L) q).coeff m' =
          q.coeff m := by
      intro q
      rw [MvPolynomial.coeff_X_mul']
      have hmem : Fin.natAdd P a₀ ∈ m'.support :=
        Finsupp.mem_support_iff.mpr (by simp only [m', add_apply, Finsupp.single_eq_same]; omega)
      rw [ite_eq_left hmem]
      have hsub : m' - Finsupp.single (Fin.natAdd P a₀) 1 = m.mapDomain (Fin.castAdd L) := by
        simp [m']
      rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective P L)]
    have hcoeff_eval : ∀ q_p : (Fin L → Bool) × Fin S_card,
        (vertexMvPoly R c q_p coord).coeff m' =
          if q_p.1 a₀ then (R a₀ coord).coeff m else 0 := by
      intro q_p
      simp only [vertexMvPoly, AddMonoidAlgebra.coeff_add, add_apply, hcoeff_castAdd, zero_add,
        MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single a₀]
      · split_ifs
        · exact hcoeff_same (R a₀ coord)
        · simp
      · intro a _ hane
        split_ifs
        · exact hcoeff_other a hane (R a coord)
        · simp
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hcoeff_diff : ((vertexMvPoly R c p - vertexMvPoly R c p') coord).coeff m' ≠ 0 := by
      change (vertexMvPoly R c p coord - vertexMvPoly R c p' coord).coeff m' ≠ 0
      rw [show (vertexMvPoly R c p coord - vertexMvPoly R c p' coord).coeff m' =
        (vertexMvPoly R c p coord).coeff m' - (vertexMvPoly R c p' coord).coeff m' from rfl,
        hcoeff_eval p, hcoeff_eval p']
      cases hp1 : p.1 a₀ <;> cases hp2 : p'.1 a₀
      · exact absurd (hp1.trans hp2.symm) ha₀
      · simp [hm]
      · simp [hm]
      · exact absurd (hp1.trans hp2.symm) ha₀
    refine ⟨coord, ?_, ?_⟩
    · intro h0; rw [h0] at hcoeff_diff; exact hcoeff_diff rfl
    · have hm'_mem : m' ∈ ((vertexMvPoly R c p - vertexMvPoly R c p') coord).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff_diff
      have hle : m'.sum (fun _ e => e) ≤
          ((vertexMvPoly R c p - vertexMvPoly R c p') coord).totalDegree :=
        Finset.le_sup (f := fun s : Fin (P + L) →₀ ℕ => s.sum fun _ e => e) hm'_mem
      have h1 : 1 ≤ m'.sum (fun _ e => e) := by
        have hpos : m' (Fin.natAdd P a₀) ≤ m'.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun i => m' i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by
              simp only [m', add_apply, Finsupp.single_eq_same]; omega))
        have hge1 : 1 ≤ m' (Fin.natAdd P a₀) := by
          simp only [m', add_apply, Finsupp.single_eq_same]; omega
        omega
      omega

private lemma unitary_entry_norm_le_one {d0 : ℕ}
    (U : Matrix.unitaryGroup (Fin d0) ℂ) (a b : Fin d0) :
    ‖U.1 a b‖ ≤ 1 := by
  have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hbb := congrFun (congrFun hU b) b
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at hbb
  have hre := congrArg Complex.re hbb
  simp only [Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ c : Fin d0, (star (U.1 c b) * U.1 c b).re = ‖U.1 c b‖ ^ 2 := by
    intro c
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm] at hre
  have hle : ‖U.1 a b‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun c _ => sq_nonneg ‖U.1 c b‖) (Finset.mem_univ a)
  nlinarith [norm_nonneg (U.1 a b)]

private lemma twistedPolyProd_sub_norm_le
    {X : Type*} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f₁ f₂ : Fin k → X → ℂ)
    (hagree : ∀ m : Fin k, m ≠ l → ∀ x, f₁ m x = f₂ m x)
    (hb : ∀ m : Fin k, m ≠ l → ∀ x, ‖f₁ m x‖ ≤ 1)
    (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f₁ x n - twistedPolyProd T P l optA f₂ x n‖
      ≤ ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ := by
  have hpoly_sub : ‖polyProd T.act P f₁ x n - polyProd T.act P f₂ x n‖ ≤
      ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ := by
    unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hrest : ∏ m ∈ Finset.univ.erase l, f₂ m (T.act (evalPolyVec (P m) n) x) =
        ∏ m ∈ Finset.univ.erase l, f₁ m (T.act (evalPolyVec (P m) n) x) :=
      Finset.prod_congr rfl fun m hm => (hagree m (Finset.ne_of_mem_erase hm) _).symm
    rw [hrest, ← sub_mul, norm_mul]
    have hrest_le : ‖∏ m ∈ Finset.univ.erase l, f₁ m (T.act (evalPolyVec (P m) n) x)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun m _ => norm_nonneg _)
        (fun m hm => hb m (Finset.ne_of_mem_erase hm) _)
    calc ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ *
          ‖∏ m ∈ Finset.univ.erase l, f₁ m (T.act (evalPolyVec (P m) n) x)‖
        ≤ ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      _ = _ := mul_one _
  cases optA with
  | none => exact hpoly_sub
  | some C =>
    simp only [twistedPolyProd, ← mul_sub, norm_mul]
    have hU := unitary_entry_norm_le_one
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n) (T.act (evalPolyVec (P C.j) n) x))
      C.a C.b
    calc ‖(cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b‖ *
          ‖polyProd T.act P f₁ x n - polyProd T.act P f₂ x n‖
        ≤ 1 * ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ :=
          mul_le_mul hU hpoly_sub (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

private lemma twistedPolyProd_norm_le_one
    {X : Type*} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfb : ∀ m x, ‖f m x‖ ≤ 1) (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f x n‖ ≤ 1 := by
  have hpoly : ‖polyProd T.act P f x n‖ ≤ 1 := by
    unfold polyProd
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun m _ => norm_nonneg _) (fun m _ => hfb m _)
  cases optA with
  | none => exact hpoly
  | some C =>
    simp only [twistedPolyProd, norm_mul]
    have hU := unitary_entry_norm_le_one
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n) (T.act (evalPolyVec (P C.j) n) x))
      C.a C.b
    calc _ ≤ 1 * 1 := mul_le_mul hU hpoly (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma measurable_cocycleNat_entry
    {X : Type*} [MeasurableSpace X] {d0 : ℕ} {R : X → X} (hR : Measurable R)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) :
    ∀ (m : ℕ) (a b : Fin d0), Measurable (fun x => (cocycleNat R A m x).1 a b)
  | 0, _, _ => measurable_const
  | m + 1, a, b => by
    have heq : (fun x => (cocycleNat R A (m + 1) x).1 a b) =
        fun x => ∑ c : Fin d0, (A (R^[m] x)).1 a c * (cocycleNat R A m x).1 c b := by
      ext x; simp [cocycleNat, Matrix.mul_apply]
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun c _ => ?_
    have hA_ent : Measurable (fun x => (A (R^[m] x)).1 a c) := by
      have hent : Measurable (fun M : Matrix (Fin d0) (Fin d0) ℂ => M a c) :=
        (measurable_pi_apply c).comp (measurable_pi_apply a)
      exact hent.comp (measurable_subtypeVal.comp (hA.comp (hR.iterate m)))
    exact hA_ent.mul (measurable_cocycleNat_entry hR hA m c b)

private lemma measurable_cocycleInt_entry
    {X : Type*} [MeasurableSpace X] {d0 : ℕ} {R R_inv : X → X}
    (hR : Measurable R) (hR_inv : Measurable R_inv)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (k : ℤ) (a b : Fin d0) :
    Measurable (fun x => (cocycleInt R R_inv A k x).1 a b) := by
  cases k with
  | ofNat m => exact measurable_cocycleNat_entry hR hA m a b
  | negSucc m =>
    have heq : (fun x => (cocycleInt R R_inv A (Int.negSucc m) x).1 a b) =
        fun x => starRingEnd ℂ ((cocycleNat R A (m + 1) (R_inv^[m + 1] x)).1 b a) := by
      ext x
      simp only [cocycleInt]
      have hinv : ((cocycleNat R A (m + 1) (R_inv^[m + 1] x))⁻¹).1 =
          star (cocycleNat R A (m + 1) (R_inv^[m + 1] x)).1 := rfl
      rw [hinv, Matrix.star_apply, RCLike.star_def]
    rw [heq]
    exact Complex.continuous_conj.measurable.comp
      ((measurable_cocycleNat_entry hR hA (m + 1) b a).comp (hR_inv.iterate (m + 1)))

private lemma measurable_twistedPolyProd
    {X : Type*} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x => twistedPolyProd T P l optA f x n) := by
  have hpoly : Measurable (fun x => polyProd T.act P f x n) :=
    Finset.measurable_prod Finset.univ fun m _ =>
      (hfm m).comp (T.mp (evalPolyVec (P m) n)).measurable
  cases optA with
  | none => exact hpoly
  | some C =>
    simp only [twistedPolyProd]
    have hcoc : Measurable (fun x =>
        (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
          (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b) :=
      (measurable_cocycleInt_entry (T.mp C.v).measurable (T.mp (-C.v)).measurable
        C.hA (C.q.eval n) C.a C.b).comp (T.mp (evalPolyVec (P C.j) n)).measurable
    exact hcoc.mul hpoly

private lemma rpow_add_le_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hθ0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'
  · simp [Real.zero_rpow hθ0.ne']
  have hab : 0 < a + b := add_pos ha' hb'
  have h1 : (a / (a + b)) ≤ (a / (a + b)) ^ θ :=
    Real.self_le_rpow_of_le_one (div_nonneg ha hab.le) ((div_le_one hab).mpr (by linarith)) hθ1
  have h2 : (b / (a + b)) ≤ (b / (a + b)) ^ θ :=
    Real.self_le_rpow_of_le_one (div_nonneg hb hab.le) ((div_le_one hab).mpr (by linarith)) hθ1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp
    linarith
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab θ)] at hsum
  exact hsum

private lemma summable_lacunary_pow_neg {η : ℚ} (hη0 : 0 < η) {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun j : ℕ =>
      let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
      if 2 ≤ Nj then (Nj : ℝ) ^ (-θ) else 0) := by
  have hbase : 1 < (1 + (η : ℝ)) := by
    have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
    linarith
  let r : ℝ := (1 + (η : ℝ)) ^ (-θ)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr hθ)
  have hgeom : Summable (fun j : ℕ => (2 : ℝ) ^ θ * r ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  refine Summable.of_nonneg_of_le (fun j => by dsimp only; split_ifs <;> positivity) (fun j => ?_) hgeom
  dsimp only
  split_ifs with h2
  · have hlow : (1 + (η : ℝ)) ^ j / 2 ≤ (Nat.floor ((1 + (η : ℝ)) ^ j) : ℝ) := by
      have hlt : (1 + (η : ℝ)) ^ j < (Nat.floor ((1 + (η : ℝ)) ^ j) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hge2 : (2 : ℝ) ≤ (Nat.floor ((1 + (η : ℝ)) ^ j) : ℝ) := by exact_mod_cast h2
      linarith
    have hpow : ((Nat.floor ((1 + (η : ℝ)) ^ j) : ℝ)) ^ (-θ) ≤
        ((1 + (η : ℝ)) ^ j / 2) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos (pow_pos (by linarith) j) two_pos) hlow (neg_nonpos.mpr hθ.le)
    refine le_trans hpow ?_
    rw [Real.div_rpow (pow_nonneg (by linarith) j) two_pos.le, Real.rpow_neg two_pos.le,
      div_inv_eq_mul, mul_comm, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      mul_comm (j : ℝ) (-θ), Real.rpow_mul (by linarith), Real.rpow_natCast]
  · positivity

private lemma summable_lacunary_log_pow_neg {η : ℚ} (hη0 : 0 < η) {γ : ℝ} (hγ : 1 < γ) :
    Summable (fun j : ℕ =>
      let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
      if 2 ≤ Nj then (Real.log (2 + Real.sqrt (Nj : ℝ))) ^ (-γ) else 0) := by
  have hbase : 1 < (1 + (η : ℝ)) := by
    have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
    linarith
  have hlog_pos : 0 < Real.log (1 + (η : ℝ)) := Real.log_pos hbase
  let c : ℝ := Real.log (1 + (η : ℝ)) / 4
  have hc_pos : 0 < c := by positivity
  have hten : Tendsto (fun j : ℕ => (1 + (η : ℝ)) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp (hten.eventually (Filter.eventually_ge_atTop (4 : ℝ)))
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 * Real.log 2 / Real.log (1 + (η : ℝ)))
  let J₀ : ℕ := max (max J₁ J₂) 2
  have hp : Summable (fun j : ℕ => c ^ (-γ) * ((j : ℝ) ^ (-γ))) := by
    have h1 : Summable (fun j : ℕ => (j : ℝ) ^ (-γ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hγ
    exact h1.mul_left _
  rw [← summable_nat_add_iff J₀] at hp ⊢
  refine Summable.of_nonneg_of_le (fun j => by
    dsimp only; split_ifs
    · exact Real.rpow_nonneg (Real.log_nonneg (by have := Real.sqrt_nonneg (Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) : ℝ); linarith)) _
    · exact le_refl 0) (fun j => ?_) hp
  dsimp only
  split_ifs with h2
  · have hj : J₀ ≤ j + J₀ := Nat.le_add_left J₀ j
    have hJ1 : J₁ ≤ j + J₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
    have hJ2 : J₂ ≤ j + J₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have hj_pos : (0 : ℝ) < ((j + J₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + J₀)
    have hge4 : 4 ≤ (1 + (η : ℝ)) ^ (j + J₀) := hJ₁ (j + J₀) hJ1
    have hlow : (1 + (η : ℝ)) ^ (j + J₀) / 2 ≤ (Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((1 + (η : ℝ)) ^ (j + J₀))
      linarith
    have hsqrt_le : Real.sqrt ((1 + (η : ℝ)) ^ (j + J₀) / 2) ≤
        2 + Real.sqrt (Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) : ℝ) := by
      have := Real.sqrt_le_sqrt hlow
      linarith
    have hlog_ge : c * ((j + J₀ : ℕ) : ℝ) ≤
        Real.log (2 + Real.sqrt (Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) : ℝ)) := by
      have hpos1 : 0 < Real.sqrt ((1 + (η : ℝ)) ^ (j + J₀) / 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h1 := Real.log_le_log hpos1 hsqrt_le
      rw [Real.log_sqrt (by positivity), Real.log_div (by positivity) (by norm_num),
        Real.log_pow] at h1
      have hlog2 : Real.log 2 < ((j + J₀ : ℕ) : ℝ) * Real.log (1 + (η : ℝ)) / 2 := by
        have hJ2' : 2 * Real.log 2 / Real.log (1 + (η : ℝ)) < ((j + J₀ : ℕ) : ℝ) :=
          lt_of_lt_of_le hJ₂ (by exact_mod_cast hJ2)
        have hmul := (div_lt_iff₀ hlog_pos).mp hJ2'
        linarith
      have hc_eq : c * ((j + J₀ : ℕ) : ℝ) = ((j + J₀ : ℕ) : ℝ) * Real.log (1 + (η : ℝ)) / 4 := by
        dsimp only [c]; ring
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (z := -γ) (mul_pos hc_pos hj_pos) hlog_ge (by linarith)
    rw [Real.mul_rpow hc_pos.le hj_pos.le] at hpow
    exact hpow
  · exact mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma ae_tendsto_zero_of_maximal_L2
    (hMST : MSTMaximalInput)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ) (P : PolyVec r)
    (h : ℕ → X → ℝ) (hm : ∀ j, Measurable (h j))
    (hL2 : ∀ j, ∫ x, (h j x) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ j) ^ 2)
    (hint : ∀ j, Integrable (fun x => (h j x) ^ 2) μ) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∃ J : ℕ, ∀ (N : ℕ), 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |h J (T.act (evalPolyVec P n) x)| < ε := by
  obtain ⟨C, hCpos, hC⟩ := lemma_7_d_maximal_transfer hMST hr (degPolyVec P)
  let M : ℕ → X → ℝ≥0∞ := fun j x =>
    ⨆ (N : ℕ) (_ : 1 ≤ N),
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |h j (T.act (evalPolyVec P n) x)|)
  have hM_meas : ∀ j, Measurable (M j) := by
    intro j
    refine Measurable.iSup fun N => Measurable.iSup fun _ => ?_
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_))
    exact ((hm j).comp (T.mp (evalPolyVec P n)).measurable).abs
  let E : ℕ → Set X := fun j => {x | ENNReal.ofReal ((3 / 4 : ℝ) ^ j) ≤ M j x}
  have hsum_meas : ∑' j : ℕ, μ (E j) ≠ ⊤ := by
    have hbound : ∀ j : ℕ, μ (E j) ≤ ENNReal.ofReal (C ^ 2 * ((2 / 3 : ℝ) ^ 2) ^ j) := by
      intro j
      have hsub : E j ⊆ {x | ENNReal.ofReal (((3 / 4 : ℝ) ^ j) ^ 2) ≤ (M j x) ^ 2} := by
        intro x hx
        rw [Set.mem_ofPred_eq, ENNReal.ofReal_pow (by positivity)]
        have hx' : ENNReal.ofReal ((3 / 4 : ℝ) ^ j) ≤ M j x := hx
        gcongr
      have hpos : ENNReal.ofReal (((3 / 4 : ℝ) ^ j) ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
      have hmarkov := meas_ge_le_lintegral_div (μ := μ)
        (((hM_meas j).pow_const 2).aemeasurable) hpos ENNReal.ofReal_ne_top
      let hc : X → ℂ := fun x => (h j x : ℂ)
      have hcm : Measurable hc := Complex.continuous_ofReal.measurable.comp (hm j)
      have hclp : MemLp hc 2 μ := by
        rw [memLp_two_iff_integrable_sq_norm hcm.aestronglyMeasurable]
        simpa [hc, Complex.norm_real] using hint j
      have hmax := hC T P le_rfl hc hcm hclp
      have hmax_eq : ∫⁻ x, (M j x) ^ 2 ∂μ =
          ∫⁻ x, (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal ((N : ℝ)⁻¹ *
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖hc (T.act (evalPolyVec P n) x)‖)) ^ 2 ∂μ := by
        refine lintegral_congr fun x => ?_
        congr 1; simp [M, hc, Complex.norm_real]
      have hint_eq : ∫ x, ‖hc x‖ ^ 2 ∂μ = ∫ x, (h j x) ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [hc, Complex.norm_real]
      rw [← hmax_eq, hint_eq] at hmax
      have hmax2 : ENNReal.ofReal (C ^ 2 * ∫ x, (h j x) ^ 2 ∂μ) ≤
          ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL2 j) (sq_nonneg C))
      calc μ (E j)
          ≤ μ {x | ENNReal.ofReal (((3 / 4 : ℝ) ^ j) ^ 2) ≤ (M j x) ^ 2} :=
            measure_mono hsub
        _ ≤ (∫⁻ x, (M j x) ^ 2 ∂μ) / ENNReal.ofReal (((3 / 4 : ℝ) ^ j) ^ 2) :=
            hmarkov
        _ ≤ ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) / ENNReal.ofReal (((3 / 4 : ℝ) ^ j) ^ 2) :=
            ENNReal.div_le_div_right (le_trans hmax hmax2) _
        _ = ENNReal.ofReal ((C ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) / (((3 / 4 : ℝ) ^ j) ^ 2)) := by
            rw [ENNReal.ofReal_div_of_pos (by positivity)]
        _ = ENNReal.ofReal (C ^ 2 * ((2 / 3 : ℝ) ^ 2) ^ j) := by
            congr 1
            have hdiv : ((1 / 2 : ℝ) ^ j) ^ 2 / ((3 / 4 : ℝ) ^ j) ^ 2 = ((2 / 3 : ℝ) ^ 2) ^ j := by
              rw [← div_pow, ← div_pow, pow_right_comm]
              norm_num
            rw [mul_div_assoc, hdiv]
    have htsum_le : ∑' j : ℕ, μ (E j) ≤ ∑' j : ℕ, ENNReal.ofReal (C ^ 2 * ((2 / 3 : ℝ) ^ 2) ^ j) :=
      tsum_le_tsum hbound
    refine ne_top_of_le_ne_top ?_ htsum_le
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbc : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ E j :=
    ae_eventually_notMem hsum_meas
  filter_upwards [hbc] with x hx ε hε
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atTop.mp hx
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)) ε hε
  let J := max J₁ J₂
  have hMJ : M J x < ENNReal.ofReal ((3 / 4 : ℝ) ^ J) := by
    have hnot : x ∉ E J := hJ₁ J (le_max_left _ _)
    simp only [E, Set.mem_ofPred_eq, not_le] at hnot
    exact hnot
  have h34_lt : (3 / 4 : ℝ) ^ J < ε := by
    have h := hJ₂ J (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  refine ⟨J, fun N hN => ?_⟩
  have hle : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      |h J (T.act (evalPolyVec P n) x)|) < ENNReal.ofReal ε :=
    lt_of_le_of_lt (le_iSup₂_of_le N hN le_rfl)
      (lt_of_lt_of_le hMJ (ENNReal.ofReal_le_ofReal h34_lt.le))
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hle

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma e_zero : e 0 = 1 := by
  simp [e]

private lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma conjPow_e (m : ℕ) (x : ℝ) :
    conjPow m (e x) = e ((-1 : ℝ) ^ m * x) := by
  unfold conjPow
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : Even m := Nat.even_iff.mpr hm
    simp [hm, hev.neg_one_pow]
  · have hodd : Odd m := Nat.odd_iff.mpr hm
    simp [hm, hodd.neg_one_pow, e_neg]

private lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [e_zero]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, e_add, ih]

private lemma poly_diff_natDegree_lt (Q : Polynomial ℝ) (c : ℝ) :
    Q.natDegree = 0 ∨ (Q.comp (Polynomial.X + Polynomial.C c) - Q).natDegree < Q.natDegree := by
  by_cases hd : Q.natDegree = 0
  · left; exact hd
  · right
    have hcomp_deg : (Q.comp (Polynomial.X + Polynomial.C c)).natDegree = Q.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hle : (Q.comp (Polynomial.X + Polynomial.C c) - Q).natDegree ≤ Q.natDegree :=
      le_trans (Polynomial.natDegree_sub_le _ _) (by rw [hcomp_deg, max_self])
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hcoeff : (Q.comp (Polynomial.X + Polynomial.C c) - Q).coeff Q.natDegree = 0 := by
      rw [Polynomial.coeff_sub]
      have hlc : (Q.comp (Polynomial.X + Polynomial.C c)).coeff Q.natDegree = Q.coeff Q.natDegree := by
        have hne_deg : (Polynomial.X + Polynomial.C c : Polynomial ℝ).natDegree ≠ 0 := by
          rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero
        have hlc_comp := Polynomial.leadingCoeff_comp hne_deg (p := Q)
        rw [Polynomial.leadingCoeff_X_add_C, one_pow, mul_one, Polynomial.leadingCoeff,
          Polynomial.leadingCoeff, hcomp_deg] at hlc_comp
        exact hlc_comp
      rw [hlc, sub_self]
    have hne : (Q.comp (Polynomial.X + Polynomial.C c) - Q) ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
    have hlc_ne := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, heq] at hlc_ne
    exact hlc_ne hcoeff

private lemma poly_cube_alt_sum_eq_zero :
    ∀ (q : ℕ) (Q : Polynomial ℝ), Q.natDegree < q →
      ∀ (x : ℝ) (h : Fin q → ℤ),
        ∑ ε : Fin q → Bool, (-1 : ℝ) ^ (boolCard ε) * Q.eval (x + (boolDot ε h : ℝ)) = 0
  | 0, _, hdeg, _, _ => absurd hdeg (Nat.not_lt_zero _)
  | q + 1, Q, hdeg, x, h => by
    let e_equiv : ((Fin q → Bool) × Bool) ≃ (Fin (q + 1) → Bool) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
        invFun := fun ε => (Fin.init ε, ε (Fin.last q))
        left_inv := fun ⟨ε', b⟩ => by ext i <;> simp [Fin.init, Fin.snoc]
        right_inv := fun ε => Fin.snoc_init_self ε }
    rw [← Equiv.sum_comp e_equiv, Fintype.sum_prod_type]
    have hcard_false : ∀ ε' : Fin q → Bool,
        boolCard (Fin.snoc (α := fun _ => Bool) ε' false) = boolCard ε' := by
      intro ε'
      unfold boolCard
      have hsub : (Finset.univ.filter (fun a : Fin (q + 1) => Fin.snoc (α := fun _ => Bool) ε' false a = true)) =
          (Finset.univ.filter (fun a : Fin q => ε' a = true)).map Fin.castSuccEmb := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun i => ?_) a
        · simp
        · simp only [Fin.snoc_castSucc]
          constructor
          · intro h; exact ⟨i, h, rfl⟩
          · rintro ⟨j, hj, hji⟩; rwa [← Fin.castSucc_injective q hji]
      rw [hsub, Finset.card_map]
    have hcard_true : ∀ ε' : Fin q → Bool,
        boolCard (Fin.snoc (α := fun _ => Bool) ε' true) = boolCard ε' + 1 := by
      intro ε'
      unfold boolCard
      have hsub : (Finset.univ.filter (fun a : Fin (q + 1) => Fin.snoc (α := fun _ => Bool) ε' true a = true)) =
          insert (Fin.last q) ((Finset.univ.filter (fun a : Fin q => ε' a = true)).map Fin.castSuccEmb) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        refine Fin.lastCases ?_ (fun i => ?_) a
        · simp
        · simp only [Fin.snoc_castSucc, Fin.castSucc_ne_last, false_or]
          constructor
          · intro h; exact ⟨i, h, rfl⟩
          · rintro ⟨j, hj, hji⟩; rwa [← Fin.castSucc_injective q hji]
      rw [hsub, Finset.card_insert_of_notMem, Finset.card_map]
      simp [Fin.castSucc_ne_last]
    have hdot_false : ∀ ε' : Fin q → Bool,
        boolDot (Fin.snoc (α := fun _ => Bool) ε' false) h = boolDot ε' (Fin.init h) := by
      intro ε'
      simp [boolDot, Fin.sum_univ_castSucc, Fin.init]
    have hdot_true : ∀ ε' : Fin q → Bool,
        boolDot (Fin.snoc (α := fun _ => Bool) ε' true) h = boolDot ε' (Fin.init h) + h (Fin.last q) := by
      intro ε'
      simp [boolDot, Fin.sum_univ_castSucc, Fin.init]
    have hstep : ∀ ε' : Fin q → Bool,
        ∑ b : Bool, (-1 : ℝ) ^ boolCard (e_equiv (ε', b)) *
          Q.eval (x + (boolDot (e_equiv (ε', b)) h : ℝ)) =
        -((-1 : ℝ) ^ boolCard ε' *
          (Q.comp (Polynomial.X + Polynomial.C (h (Fin.last q) : ℝ)) - Q).eval
            (x + (boolDot ε' (Fin.init h) : ℝ))) := by
      intro ε'
      rw [Fintype.sum_bool]
      dsimp only [e_equiv, Equiv.coe_fn_mk]
      rw [hcard_false, hcard_true, hdot_false, hdot_true]
      simp only [Int.cast_add, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, pow_succ]
      have harg : x + ((boolDot ε' (Fin.init h) : ℝ) + (h (Fin.last q) : ℝ)) =
          x + (boolDot ε' (Fin.init h) : ℝ) + (h (Fin.last q) : ℝ) := by ring
      rw [harg]
      ring
    simp_rw [hstep, Finset.sum_neg_distrib]
    rcases poly_diff_natDegree_lt Q (h (Fin.last q) : ℝ) with hd0 | hdlt
    · have hQdiff : Q.comp (Polynomial.X + Polynomial.C (h (Fin.last q) : ℝ)) - Q = 0 := by
        have hQ := Polynomial.eq_C_of_natDegree_eq_zero hd0
        conv_lhs => rw [hQ]
        simp
      rw [hQdiff]; simp
    · have hdeg' : (Q.comp (Polynomial.X + Polynomial.C (h (Fin.last q) : ℝ)) - Q).natDegree < q :=
        Nat.lt_of_lt_of_le hdlt (Nat.le_of_lt_succ hdeg)
      rw [poly_cube_alt_sum_eq_zero q _ hdeg' x (Fin.init h), neg_zero]

private lemma gowersNorm_poly_phase_eq (q N : ℕ) (hq : 1 ≤ q) (Q : Polynomial ℝ)
    (hdeg : Q.natDegree < q) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => e (Q.eval (n : ℝ)) * a n) = gowersNorm q N a := by
  unfold gowersNorm
  have hq0 : q ≠ 0 := by omega
  rw [ite_eq_right hq0, ite_eq_right hq0]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hd0 : Q.natDegree = 0 := by omega
    have hQ := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hev : ∀ n : ℤ, e (Q.eval (n : ℝ)) = e (Q.coeff 0) := by
      intro n
      conv_lhs => rw [hQ]
      simp
    simp_rw [hev, ← Finset.mul_sum]
    have hcomm : (N : ℂ)⁻¹ * (e (Q.coeff 0) * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) =
        e (Q.coeff 0) * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) := by ring
    rw [hcomm, norm_mul, norm_e, one_mul]
  · rw [ite_eq_right hq1, ite_eq_right hq1]
    have hbox : gowersBoxSum q N (fun n => e (Q.eval (n : ℝ)) * a n) = gowersBoxSum q N a := by
      unfold gowersBoxSum
      congr 1
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun h _ => ?_
      have htrunc : ∀ ε : Fin q → Bool,
          conjPow (boolCard ε) (truncSeq N (fun m => e (Q.eval (m : ℝ)) * a m) (n + boolDot ε h)) =
          conjPow (boolCard ε) (e (Q.eval ((n + boolDot ε h : ℤ) : ℝ))) *
            conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h)) := by
        intro ε
        unfold truncSeq
        split_ifs
        · exact conjPow_mul _ _ _
        · unfold conjPow; split_ifs <;> simp
      simp_rw [htrunc, Finset.prod_mul_distrib]
      have hphase : ∏ ε : Fin q → Bool,
          conjPow (boolCard ε) (e (Q.eval ((n + boolDot ε h : ℤ) : ℝ))) = 1 := by
        simp_rw [conjPow_e, Int.cast_add, ← e_sum]
        rw [poly_cube_alt_sum_eq_zero q Q hdeg (n : ℝ) h, e_zero]
      rw [hphase, one_mul]
    rw [hbox]

private lemma gowersNorm_one_le_of_le (N : ℕ) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ∀ q : ℕ, 1 ≤ q →
      gowersNorm 1 N a ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ (q - 1) * gowersNorm q N a
  | 0, hq => absurd hq (by omega)
  | 1, _ => by simp
  | q + 2, _ => by
    have ih := gowersNorm_one_le_of_le N hN a (q + 1) (by omega)
    have hmono := lemma_7_a_monotone (q + 1) N (by omega) hN a
    have hpow_nn : 0 ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ q :=
      pow_nonneg (Real.rpow_nonneg zero_le_two _) q
    calc gowersNorm 1 N a
        ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ q * gowersNorm (q + 1) N a := ih
      _ ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ q * (Real.rpow 2 (1 / 4 : ℝ) * gowersNorm (q + 2) N a) :=
          mul_le_mul_of_nonneg_left hmono hpow_nn
      _ = (Real.rpow 2 (1 / 4 : ℝ)) ^ (q + 1) * gowersNorm (q + 2) N a := by
          rw [pow_succ]; ring

private lemma box_separation_sum_bound
    {r P L S_card : ℕ} (hL : 1 ≤ L) (hS : 1 ≤ S_card)
    {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    (TX : ZrAction r X μX)
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (tau : Fin S_card → ℕ)
    (hR : ∀ a, R a ≠ 0)
    (hc : ∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η'))
    (g : X → ℂ) (hgm : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (Cg β : ℝ) (hCg : 0 < Cg) (hβ0 : 0 < β)
    (hqmix : ∀ (F : Finset (Fin r → ℤ)),
      F.card = 2 ^ L * S_card → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
          ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β)) :
    ∃ C_bad : ℝ, 0 ≤ C_bad ∧
      ∀ (N : ℕ) (_ : 2 ≤ N) (S_P : Finset (Fin P → ℤ)),
        S_P ⊆ Fintype.piFinset (fun _ : Fin P => Finset.Ioo (-(N : ℤ)) (N : ℤ)) →
        ∑ y ∈ S_P,
          ∑ u ∈ Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∫ x, boxProd TX.act
                (fun a => evalMvPolyVec (R a) y) u
                (fun z => ∏ η : Fin S_card,
                  conjPow (tau η) (g (TX.act (evalMvPolyVec (c η) y) z))) x ∂μX‖
        ≤ C_bad * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) +
          (2 * (N : ℝ)) ^ (P + L) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) := by
  let _ := hgm
  let Vert := (Fin L → Bool) × Fin S_card
  let pairs := (Finset.univ : Finset Vert).offDiag
  choose coord_of hcoord_ne hcoord_deg using fun (q : Vert × Vert) (hq : q ∈ pairs) =>
    vertexMvPoly_diff_exists_deg_pos R c hR hc (Finset.mem_offDiag.mp hq).2.2
  let D_sum : ℝ := ∑ q ∈ pairs.attach,
    3 * (((vertexMvPoly R c q.1.1 - vertexMvPoly R c q.1.2) (coord_of q.1 q.2)).totalDegree : ℝ) *
      (2 : ℝ) ^ (P + L - 1)
  refine ⟨D_sum, Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro N hN2 S_P hSP_sub
  have hN1 : 1 ≤ N := by omega
  have hPL1 : 1 ≤ P + L := by omega
  let boxPL : Finset (Fin (P + L) → ℤ) :=
    Fintype.piFinset (fun _ : Fin (P + L) => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let bad : Finset (Fin (P + L) → ℤ) :=
    pairs.attach.biUnion fun q =>
      boxPL.filter fun z =>
        |((MvPolynomial.eval z ((vertexMvPoly R c q.1.1 - vertexMvPoly R c q.1.2)
          (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)
  have hbad_card : (bad.card : ℝ) ≤ D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := by
    have h1_nat : bad.card ≤ ∑ q ∈ pairs.attach,
        (boxPL.filter fun z =>
          |((MvPolynomial.eval z ((vertexMvPoly R c q.1.1 - vertexMvPoly R c q.1.2)
            (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)).card :=
      Finset.card_biUnion_le
    have h1 : (bad.card : ℝ) ≤ ∑ q ∈ pairs.attach,
        ((boxPL.filter fun z =>
          |((MvPolynomial.eval z ((vertexMvPoly R c q.1.1 - vertexMvPoly R c q.1.2)
            (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)).card : ℝ) := by
      exact_mod_cast h1_nat
    refine le_trans h1 ?_
    have hB1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg N)]
      exact_mod_cast (by omega : 1 ≤ N)
    calc ∑ q ∈ pairs.attach, ((boxPL.filter _).card : ℝ)
        ≤ ∑ q ∈ pairs.attach,
            3 * (((vertexMvPoly R c q.1.1 - vertexMvPoly R c q.1.2) (coord_of q.1 q.2)).totalDegree : ℝ) *
              ((2 * N : ℝ) ^ (P + L - 1)) * Real.sqrt (N : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          exact lemma_8_c_small_value_count hPL1 _ (hcoord_ne q.1 q.2) (hcoord_deg q.1 q.2) N hN1
            (Real.sqrt (N : ℝ)) hB1
      _ = D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := by
          dsimp only [D_sum]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [mul_pow]; ring
  let boxL : Finset (Fin L → ℤ) :=
    Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let S_PL : Finset (Fin (P + L) → ℤ) :=
    (S_P ×ˢ boxL).image (fun yu => appendVec yu.1 yu.2)
  have hinj : Function.Injective (fun yu : (Fin P → ℤ) × (Fin L → ℤ) => appendVec yu.1 yu.2) := by
    intro ⟨y₁, u₁⟩ ⟨y₂, u₂⟩ h
    ext i
    · have := congrFun h (Fin.castAdd L i); simpa [appendVec] using this
    · have := congrFun h (Fin.natAdd P i); simpa [appendVec] using this
  have hSPL_sub : S_PL ⊆ boxPL := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨y, u⟩, hyu, rfl⟩
    rw [Finset.mem_product] at hyu
    rw [Fintype.mem_piFinset]
    intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp only [appendVec, Fin.addCases_left]
      exact (Fintype.mem_piFinset.mp (hSP_sub hyu.1)) a
    · simp only [appendVec, Fin.addCases_right]
      exact (Fintype.mem_piFinset.mp hyu.2) b
  let term : (Fin (P + L) → ℤ) → ℝ := fun z =>
    ‖∫ x, ∏ p : Vert, conjPow (boolCard p.1 + tau p.2)
      (g (TX.act (evalMvPolyVec (vertexMvPoly R c p) z) x)) ∂μX‖
  have hsum_eq : ∑ y ∈ S_P, ∑ u ∈ boxL,
      ‖∫ x, boxProd TX.act (fun a => evalMvPolyVec (R a) y) u
          (fun z => ∏ η : Fin S_card,
            conjPow (tau η) (g (TX.act (evalMvPolyVec (c η) y) z))) x ∂μX‖ =
      ∑ z ∈ S_PL, term z := by
    rw [← Finset.sum_product']
    symm
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun ⟨y, u⟩ _ => ?_
    dsimp only [term]
    congr 2; ext x
    rw [boxProd_expand_product]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [eval_vertexMvPoly]
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not S_PL (fun z => z ∈ bad)]
  have hterm_le1 : ∀ z, term z ≤ 1 := by
    intro z
    calc term z
        ≤ ∫ x, ‖∏ p : Vert, conjPow (boolCard p.1 + tau p.2)
            (g (TX.act (evalMvPolyVec (vertexMvPoly R c p) z) x))‖ ∂μX :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (1 : ℝ) ∂μX := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun p _ => norm_nonneg _) fun p _ => by
            rw [norm_conjPow]; exact hgb _
      _ = 1 := by simp
  have hbad_sum : ∑ z ∈ S_PL.filter (fun z => z ∈ bad), term z ≤
      D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := by
    calc ∑ z ∈ S_PL.filter (fun z => z ∈ bad), term z
        ≤ ∑ _z ∈ S_PL.filter (fun z => z ∈ bad), (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => hterm_le1 z
      _ = ((S_PL.filter (fun z => z ∈ bad)).card : ℝ) := by simp
      _ ≤ (bad.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := hbad_card
  have hgood_sum : ∑ z ∈ S_PL.filter (fun z => z ∉ bad), term z ≤
      (2 * (N : ℝ)) ^ (P + L) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) := by
    have hgood_term : ∀ z ∈ S_PL.filter (fun z => z ∉ bad),
        term z ≤ Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hz_box : z ∈ boxPL := hSPL_sub hz.1
      have hsep : ∀ p p' : Vert, p ≠ p' →
          Real.sqrt (N : ℝ) ≤ (vecInfNorm (evalMvPolyVec (vertexMvPoly R c p) z -
            evalMvPolyVec (vertexMvPoly R c p') z) : ℝ) := by
        intro p p' hpp'
        have hq : (p, p') ∈ pairs := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpp'⟩
        have hnot : z ∉ boxPL.filter (fun w =>
            |((MvPolynomial.eval w ((vertexMvPoly R c p - vertexMvPoly R c p')
              (coord_of (p, p') hq)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)) := by
          intro hmem
          exact hz.2 (Finset.mem_biUnion.mpr ⟨⟨(p, p'), hq⟩, Finset.mem_attach _ _, hmem⟩)
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hge := hnot hz_box
        have hcoord_le : ((MvPolynomial.eval z ((vertexMvPoly R c p - vertexMvPoly R c p')
              (coord_of (p, p') hq))).natAbs : ℕ) ≤
            vecInfNorm (evalMvPolyVec (vertexMvPoly R c p) z -
              evalMvPolyVec (vertexMvPoly R c p') z) := by
          have hev : MvPolynomial.eval z ((vertexMvPoly R c p - vertexMvPoly R c p')
              (coord_of (p, p') hq)) =
              (evalMvPolyVec (vertexMvPoly R c p) z -
                evalMvPolyVec (vertexMvPoly R c p') z) (coord_of (p, p') hq) := by
            simp [evalMvPolyVec]
          rw [hev]
          exact Finset.le_sup (f := fun cc => ((evalMvPolyVec (vertexMvPoly R c p) z -
            evalMvPolyVec (vertexMvPoly R c p') z) cc).natAbs) (Finset.mem_univ _)
        have hnat_eq : |((MvPolynomial.eval z ((vertexMvPoly R c p - vertexMvPoly R c p')
              (coord_of (p, p') hq)) : ℤ) : ℝ)| =
            ((MvPolynomial.eval z ((vertexMvPoly R c p - vertexMvPoly R c p')
              (coord_of (p, p') hq))).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hnat_eq] at hge
        exact le_trans hge (by exact_mod_cast hcoord_le)
      let Vmap : Vert → (Fin r → ℤ) := fun p => evalMvPolyVec (vertexMvPoly R c p) z
      have hVinj : Function.Injective Vmap := by
        intro p p' hEq
        by_contra hne
        have hge := hsep p p' hne
        have h0 : vecInfNorm (Vmap p - Vmap p') = 0 := by
          rw [hEq, sub_self]; simp [vecInfNorm]
        change Real.sqrt (N : ℝ) ≤ (vecInfNorm (Vmap p - Vmap p') : ℝ) at hge
        rw [h0, Nat.cast_zero] at hge
        have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
        linarith
      let F : Finset (Fin r → ℤ) := Finset.univ.image Vmap
      have hFcard : F.card = 2 ^ L * S_card := by
        rw [Finset.card_image_of_injective _ hVinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      have hF2 : 2 ≤ F.card := by
        rw [hFcard]
        have h2L : 2 ≤ 2 ^ L := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
        nlinarith
      have hFmin : Real.sqrt (N : ℝ) ≤ (minInfSep F : ℝ) := by
        have hoff_ne : F.offDiag.Nonempty := by
          rcases Finset.one_lt_card.mp (by omega : 1 < F.card) with ⟨a, ha, b, hb, hab⟩
          exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
        have himg_ne : (F.offDiag.image (fun p => vecInfNorm (p.1 - p.2))).Nonempty :=
          hoff_ne.image _
        obtain ⟨m, hm⟩ := Finset.min_of_nonempty himg_ne
        have hmin_eq : minInfSep F = m := by unfold minInfSep; rw [hm]; rfl
        rw [hmin_eq]
        have hm_mem : m ∈ F.offDiag.image (fun p => vecInfNorm (p.1 - p.2)) :=
          Finset.mem_of_min hm
        rcases Finset.mem_image.mp hm_mem with ⟨⟨v₁, v₂⟩, hv, rfl⟩
        rw [Finset.mem_offDiag] at hv
        rcases Finset.mem_image.mp hv.1 with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hv.2.1 with ⟨p₂, _, rfl⟩
        have hpne : p₁ ≠ p₂ := fun h => hv.2.2 (congrArg Vmap h)
        exact hsep p₁ p₂ hpne
      let ε_v : (Fin r → ℤ) → ℕ := fun v =>
        if h : ∃ p : Vert, Vmap p = v then boolCard h.choose.1 + tau h.choose.2 else 0
      have hterm_eq : term z = ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖ := by
        dsimp only [term]
        congr 2; ext x
        rw [Finset.prod_image (fun a _ b _ h => hVinj h)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hex : ∃ q : Vert, Vmap q = Vmap p := ⟨p, rfl⟩
        have hch : hex.choose = p := hVinj hex.choose_spec
        simp only [ε_v, dite_eq_left hex, hch, Vmap]
      rw [hterm_eq]
      refine le_trans (hqmix F hFcard ε_v) ?_
      refine mul_le_mul_of_nonneg_left ?_ hCg.le
      refine Real.rpow_le_rpow_of_nonpos (Real.log_pos (by
        have : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _; linarith)) ?_ (neg_nonpos.mpr hβ0.le)
      exact Real.log_le_log (by have : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _; linarith)
        (by linarith)
    calc ∑ z ∈ S_PL.filter (fun z => z ∉ bad), term z
        ≤ ∑ _z ∈ S_PL.filter (fun z => z ∉ bad),
            (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) :=
          Finset.sum_le_sum hgood_term
      _ = ((S_PL.filter (fun z => z ∉ bad)).card : ℝ) *
            (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) := by simp
      _ ≤ (2 * (N : ℝ)) ^ (P + L) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by
            have hlog : 0 < Real.log (2 + Real.sqrt (N : ℝ)) :=
              Real.log_pos (by have := Real.sqrt_nonneg (N : ℝ); linarith)
            exact mul_nonneg hCg.le (Real.rpow_nonneg hlog.le _))
          have hcard_le : (S_PL.filter (fun z => z ∉ bad)).card ≤ (2 * N) ^ (P + L) := by
            calc (S_PL.filter (fun z => z ∉ bad)).card
                ≤ S_PL.card := Finset.card_filter_le _ _
              _ ≤ boxPL.card := Finset.card_le_card hSPL_sub
              _ = (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ^ (P + L) := by
                  simp [boxPL, Fintype.card_piFinset]
              _ ≤ (2 * N) ^ (P + L) := by
                  refine Nat.pow_le_pow_left ?_ _
                  rw [Int.card_Ioo]
                  have hsub : ((N : ℤ) - -(N : ℤ) - 1) = ((2 * N - 1 : ℕ) : ℤ) := by omega
                  rw [hsub, Int.toNat_natCast]
                  omega
          exact_mod_cast hcard_le
  exact add_le_add hbad_sum hgood_sum

private lemma rpow_three_terms_bound {A B C θ N β : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hN : 0 < N)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hlog : 0 < Real.log (2 + Real.sqrt N)) :
    (A / N + B * N ^ (-(1 / 2 : ℝ)) + C * (Real.log (2 + Real.sqrt N)) ^ (-β)) ^ θ ≤
      A ^ θ * N ^ (-θ) + B ^ θ * N ^ (-(θ / 2)) +
      C ^ θ * (Real.log (2 + Real.sqrt N)) ^ (-(β * θ)) := by
  have h1 : 0 ≤ A / N := by positivity
  have h2 : 0 ≤ B * N ^ (-(1 / 2 : ℝ)) := mul_nonneg hB (Real.rpow_nonneg hN.le _)
  have h3 : 0 ≤ C * (Real.log (2 + Real.sqrt N)) ^ (-β) :=
    mul_nonneg hC (Real.rpow_nonneg hlog.le _)
  calc (A / N + B * N ^ (-(1 / 2 : ℝ)) + C * (Real.log (2 + Real.sqrt N)) ^ (-β)) ^ θ
      ≤ (A / N + B * N ^ (-(1 / 2 : ℝ))) ^ θ +
          (C * (Real.log (2 + Real.sqrt N)) ^ (-β)) ^ θ :=
        rpow_add_le_add_rpow (add_nonneg h1 h2) h3 hθ0 hθ1
    _ ≤ ((A / N) ^ θ + (B * N ^ (-(1 / 2 : ℝ))) ^ θ) +
          (C * (Real.log (2 + Real.sqrt N)) ^ (-β)) ^ θ :=
        add_le_add (rpow_add_le_add_rpow h1 h2 hθ0 hθ1) le_rfl
    _ = A ^ θ * N ^ (-θ) + B ^ θ * N ^ (-(θ / 2)) +
          C ^ θ * (Real.log (2 + Real.sqrt N)) ^ (-(β * θ)) := by
        rw [Real.div_rpow hA.le hN.le, div_eq_mul_inv, ← Real.rpow_neg hN.le]
        rw [Real.mul_rpow hB (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
        rw [Real.mul_rpow hC (Real.rpow_nonneg hlog.le _), ← Real.rpow_mul hlog.le]
        ring_nf

private theorem theorem_5_a_qmix_unweighted_core
    (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (TX : ZrAction r X μX) (TY : ZrAction r Y μY)
    (π : Y → X) (hπ : IsCommutingExtension TX TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (M L S_card : ℕ) (hL : 1 ≤ L) (hS : 1 ≤ S_card)
    -- PET parameters (M, L, S^*) from Theorem 1(a)/(d)
    (hPET : ∃ (R : Fin L → MvPolyVec r M) (c : Fin S_card → MvPolyVec r M)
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
                      conjPow (tau η) (ft (TX.act (evalMvPolyVec (c η) h) z))) x ∂μX‖)
    (𝒟 : Set (X → ℂ))
    (h𝒟_mem : ∀ g ∈ 𝒟, Measurable g ∧ (∃ B, ∀ x, ‖g x‖ ≤ B) ∧ ∫ x, g x ∂μX = 0)
    (h𝒟_dense : ∀ (h : X → ℂ), Measurable h → (∀ x, ‖h x‖ ≤ 1) → ∫ x, h x ∂μX = 0 →
      ∀ ε > 0, ∃ (n : ℕ) (coeff : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ 𝒟) ∧
        ∫ x, ‖h x - ∑ i, coeff i * gs i x‖ ^ 2 ∂μX ≤ ε ^ 2)
    (β : ℝ) (hβ : ((2 : ℝ) ^ (M + L - 1)) < β)
    (hqmix : ∀ g ∈ 𝒟, ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
      F.card = 2 ^ L * S_card → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
          ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β))
    (f : Fin k → Y → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m y, ‖f m y‖ ≤ 1)
    (ft : X → ℂ) (hftm : Measurable ft) (hftb : ∀ x, ‖ft x‖ ≤ 1)
    (hfl_eq : ∀ y, f l y = ft (π y)) (hft_zero : ∫ x, ft x ∂μX = 0) :
    ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y))
        atTop (𝓝 0) := by
  let _ := hk
  let _ := hPl
  let _ := hdiff
  obtain ⟨R, c, tau, C_P, hCP_pos, hR_ne, hc_deg, hPET_bound⟩ := hPET
  have hsingle : ∀ g ∈ 𝒟,
      let f_g : Fin k → Y → ℂ := Function.update f l (fun y => g (π y))
      ∀ᵐ y ∂μY,
        Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f_g y))
          atTop (𝓝 0) := by
    intro g hgD
    dsimp only
    rcases h𝒟_mem g hgD with ⟨hgm, ⟨B, hB⟩, _⟩
    obtain ⟨Cg, hCg_pos, hCg⟩ := hqmix g hgD
    let Mg : ℝ := max B 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hMg_ge1 : 1 ≤ Mg := le_max_right B 1
    let g1 : X → ℂ := fun x => (Mg : ℂ)⁻¹ * g x
    have hg1m : Measurable g1 := measurable_const.mul hgm
    have hg1b : ∀ x, ‖g1 x‖ ≤ 1 := by
      intro x
      simp only [g1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMg_pos.le]
      rw [inv_mul_le_iff₀ hMg_pos, mul_one]
      exact le_trans (hB x) (le_max_left B 1)
    have hCg1 : ∀ (F : Finset (Fin r → ℤ)),
        F.card = 2 ^ L * S_card → ∀ (ε_v : (Fin r → ℤ) → ℕ),
          ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) ∂μX‖
            ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β) := by
      intro F hF ε_v
      have hfactor : ∀ x, ∏ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) =
          (Mg : ℂ)⁻¹ ^ F.card * ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) := by
        intro x
        have h1 : ∀ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) =
            (Mg : ℂ)⁻¹ * conjPow (ε_v v) (g (TX.act v x)) := by
          intro v _
          simp only [g1, conjPow_mul]
          congr 1; unfold conjPow; split_ifs <;> simp
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hfactor, integral_const_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hMg_pos.le]
      have hinv_le : (Mg⁻¹) ^ F.card ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr hMg_pos.le) (inv_le_one_of_one_le₀ hMg_ge1)
      calc (Mg⁻¹) ^ F.card * ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
          ≤ 1 * (Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β)) :=
            mul_le_mul hinv_le (hCg F hF ε_v) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hβ_pos : 0 < β := lt_trans (by positivity) hβ
    obtain ⟨C_bad, hCbad_nn, hsep⟩ :=
      box_separation_sum_bound hL hS TX R c tau hR_ne hc_deg g1 hg1m hg1b Cg β hCg_pos hβ_pos hCg1
    let f1 : Fin k → Y → ℂ := Function.update f l (fun y => g1 (π y))
    have hf1m : ∀ m, Measurable (f1 m) := by
      intro m
      by_cases hm : m = l
      · subst hm; simp [f1]; exact hg1m.comp hπ.mp.measurable
      · simp [f1, hm]; exact hfm m
    have hf1b : ∀ m y, ‖f1 m y‖ ≤ 1 := by
      intro m y
      by_cases hm : m = l
      · subst hm; simp [f1]; exact hg1b (π y)
      · simp [f1, hm]; exact hfb m y
    have hf1_eq : ∀ y, f1 l y = g1 (π y) := fun y => by simp [f1]
    have hrem10 : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm 1 N (twistedPolyProd TY P l optA f1 y)) atTop (𝓝 0) := by
      refine remark_10_lacunary_gowers (fun y n => twistedPolyProd TY P l optA f1 y n)
        (fun n => measurable_twistedPolyProd TY P l optA f1 hf1m n)
        (fun y n => twistedPolyProd_norm_le_one TY P l optA f1 hf1b y n)
        1 (le_refl 1) ?_
      intro η hη0 _
      let θ : ℝ := ((2 : ℝ) ^ (M + L - 1))⁻¹
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hγ : 1 < β * θ := by
        dsimp only [θ]
        rw [← div_eq_mul_inv, one_lt_div (by positivity)]
        exact hβ
      have hbound_N : ∀ N : ℕ, 2 ≤ N →
          ∫ y, (gowersNorm 1 N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ 1) ∂μY ≤
            (C_P ^ θ) * (N : ℝ) ^ (-θ) +
            ((C_P * C_bad) ^ θ) * (N : ℝ) ^ (-(θ / 2)) +
            ((C_P * (2 : ℝ) ^ (M + L) * Cg) ^ θ) *
              (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-(β * θ)) := by
        intro N hN2
        have hN1 : 1 ≤ N := by omega
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hgow_eq : ∀ y, (gowersNorm 1 N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ 1) =
            ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 := by
          intro y; simp [gowersNorm, intervalAvg]
        simp_rw [hgow_eq]
        have hI_nn : 0 ≤ ∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 ∂μY :=
          integral_nonneg fun _ => sq_nonneg _
        have hpet := hPET_bound N hN1 f1 hf1m hf1b g1 hg1m hf1_eq
        have hSP_sub : Fintype.piFinset (fun _ : Fin M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) ⊆
            Fintype.piFinset (fun _ : Fin M => Finset.Ioo (-(N : ℤ)) (N : ℤ)) := by
          intro h hh
          rw [Fintype.mem_piFinset] at hh ⊢
          intro i
          have hi := Finset.mem_Icc.mp (hh i)
          have hN1Z : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
          exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        have hbox := hsep N hN2 _ hSP_sub
        have hcomb : (∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 ∂μY)
            ^ (2 ^ (M + L - 1)) ≤
            C_P / (N : ℝ) +
            (C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
            (C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β) := by
          refine le_trans hpet ?_
          have h1 := mul_le_mul_of_nonneg_left hbox (div_nonneg hCP_pos.le (pow_nonneg hNpos.le (M + L)))
          have hML1 : 1 ≤ M + L := by omega
          have hterm2 : (C_P / (N : ℝ) ^ (M + L)) * (C_bad * (N : ℝ) ^ (M + L - 1) * Real.sqrt (N : ℝ)) =
              (C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hpow_eq : (N : ℝ) ^ (M + L) = (N : ℝ) ^ (M + L - 1) * (N : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel hML1]
            rw [hpow_eq, Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
            have hinv_half : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
              have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
              have hp0 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
              calc (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
                  = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [div_eq_mul_inv, hsq]
                _ = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
            have hNm1_ne : (N : ℝ) ^ (M + L - 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
            calc (C_P / ((N : ℝ) ^ (M + L - 1) * (N : ℝ))) * (C_bad * (N : ℝ) ^ (M + L - 1) * (N : ℝ) ^ (1 / 2 : ℝ))
                = (C_P * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by field_simp
              _ = (C_P * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
          have hterm3 : (C_P / (N : ℝ) ^ (M + L)) *
              ((2 * (N : ℝ)) ^ (M + L) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β))) =
              (C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β) := by
            rw [mul_pow]
            have hNML_ne : (N : ℝ) ^ (M + L) ≠ 0 := pow_ne_zero _ hNpos.ne'
            field_simp
          rw [mul_add, hterm2, hterm3] at h1
          linarith
        have hLHS : ∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 ∂μY =
            ((∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 ∂μY)
              ^ (2 ^ (M + L - 1))) ^ θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn]
          have hmul : ((2 ^ (M + L - 1) : ℕ) : ℝ) * θ = 1 := by
            dsimp only [θ]; push_cast; exact mul_inv_cancel₀ (by positivity)
          rw [hmul, Real.rpow_one]
        rw [hLHS]
        have hlog_pos : 0 < Real.log (2 + Real.sqrt (N : ℝ)) :=
          Real.log_pos (by have := Real.sqrt_nonneg (N : ℝ); linarith)
        exact le_trans (Real.rpow_le_rpow (pow_nonneg hI_nn _) hcomb hθ0.le)
          (rpow_three_terms_bound hCP_pos (mul_nonneg hCP_pos.le hCbad_nn) (by positivity)
            hNpos hθ0 hθ1 hlog_pos)
      have hs1 := (summable_lacunary_pow_neg hη0 hθ0).mul_left (C_P ^ θ)
      have hs2 := (summable_lacunary_pow_neg hη0 (half_pos hθ0)).mul_left ((C_P * C_bad) ^ θ)
      have hs3 := (summable_lacunary_log_pow_neg hη0 hγ).mul_left ((C_P * (2 : ℝ) ^ (M + L) * Cg) ^ θ)
      have htot := (hs1.add hs2).add hs3
      have hbase : 1 < (1 + (η : ℝ)) := by
        have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
        linarith
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
      rw [← summable_nat_add_iff J₀] at htot ⊢
      refine Summable.of_nonneg_of_le (fun j => by
        dsimp only
        split_ifs
        · exact integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
        · exact le_refl 0) (fun j => ?_) htot
      dsimp only
      have h2 : 2 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) :=
        Nat.le_floor (hJ₀ (j + J₀) (Nat.le_add_left J₀ j))
      have h1 : 1 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hbound_N _ h2
    filter_upwards [hrem10] with y hy
    have hscale : ∀ N : ℕ, intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA (Function.update f l (fun y => g (π y))) y) =
        (Mg : ℂ) * intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y) := by
      intro N
      simp only [intervalAvg]
      have hprod_eq : ∀ n : ℤ, twistedPolyProd TY P l optA (Function.update f l (fun y => g (π y))) y n =
          (Mg : ℂ) * twistedPolyProd TY P l optA f1 y n := by
        intro n
        have hpoly : polyProd TY.act P (Function.update f l (fun y => g (π y))) y n =
            (Mg : ℂ) * polyProd TY.act P f1 y n := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => g (π y)) m (TY.act (evalPolyVec (P m) n) y) =
              ∏ m ∈ Finset.univ.erase l, f1 m (TY.act (evalPolyVec (P m) n) y) :=
            Finset.prod_congr rfl fun m hm => by simp [f1, Finset.ne_of_mem_erase hm]
          rw [hrest]
          simp only [f1, Function.update_self, g1]
          have hMg_ne : (Mg : ℂ) ≠ 0 := by exact_mod_cast hMg_pos.ne'
          field_simp
        cases optA with
        | none => exact hpoly
        | some C => simp only [twistedPolyProd, hpoly]; ring
      simp_rw [hprod_eq, ← Finset.mul_sum]
      ring
    simp_rw [hscale]
    have hy0 : Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine hy.congr fun N => ?_
      simp [gowersNorm, intervalAvg]
    simpa using hy0.const_mul (Mg : ℂ)
  choose n_j coeff_j gs_j hgs_j hL2_j using fun j : ℕ =>
    h𝒟_dense ft hftm hftb hft_zero ((1 / 2 : ℝ) ^ j) (by positivity)
  let p_j : ℕ → X → ℂ := fun j x => ∑ i : Fin (n_j j), coeff_j j i * gs_j j i x
  have hpj_ae : ∀ j : ℕ, ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N)
        (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y)) atTop (𝓝 0) := by
    intro j
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin (n_j j),
        Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun i => hsingle (gs_j j i) (hgs_j j i)
    filter_upwards [hall] with y hy
    have hlin : ∀ N : ℕ,
        intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y) =
        ∑ i : Fin (n_j j), coeff_j j i *
          intervalAvg N (Finset.Icc 1 N)
            (twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y) := by
      intro N
      have hterm : ∀ n : ℤ,
          twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y n =
          ∑ i : Fin (n_j j), coeff_j j i *
            twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y n := by
        intro n
        have hpoly : polyProd TY.act P (Function.update f l (fun y => p_j j (π y))) y n =
            ∑ i : Fin (n_j j), coeff_j j i *
              polyProd TY.act P (Function.update f l (fun y => gs_j j i (π y))) y n := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self, p_j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self]
          have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => p_j j (π y)) m (TY.act (evalPolyVec (P m) n) y) =
              ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => gs_j j i (π y)) m (TY.act (evalPolyVec (P m) n) y) :=
            Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
          rw [hrest]; ring
        cases optA with
        | none => exact hpoly
        | some C =>
          simp only [twistedPolyProd, hpoly, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      simp only [intervalAvg]
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; ring
    simp_rw [hlin]
    refine tendsto_finset_sum_zero Finset.univ _ fun i _ => ?_
    simpa using (hy i).const_mul (coeff_j j i)
  let err : ℕ → Y → ℝ := fun j y => ‖ft (π y) - p_j j (π y)‖
  have herr_meas : ∀ j, Measurable (err j) := by
    intro j
    have hpjm : Measurable (p_j j) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟_mem _ (hgs_j j i)).1
    exact ((hftm.sub hpjm).comp hπ.mp.measurable).norm
  have herr_L2 : ∀ j, ∫ y, (err j y) ^ 2 ∂μY ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
    intro j
    have hpjm : Measurable (p_j j) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟_mem _ (hgs_j j i)).1
    have hmp : ∫ y, ‖ft (π y) - p_j j (π y)‖ ^ 2 ∂μY = ∫ x, ‖ft x - p_j j x‖ ^ 2 ∂μX := by
      rw [← hπ.mp.map_eq]
      exact (integral_map hπ.mp.measurable.aemeasurable
        (((hftm.sub hpjm).norm.pow_const 2).aestronglyMeasurable)).symm
    simpa only [err, hmp] using hL2_j j
  have herr_int : ∀ j, Integrable (fun y => (err j y) ^ 2) μY := by
    intro j
    choose Bi hBi using fun i => (h𝒟_mem _ (hgs_j j i)).2.1
    let Bp : ℝ := ∑ i, ‖coeff_j j i‖ * max (Bi i) 0
    refine Integrable.of_bound ((herr_meas j).pow_const 2).aestronglyMeasurable ((1 + max Bp 0) ^ 2)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : err j y ≤ 1 + max Bp 0 := by
      dsimp only [err]
      refine le_trans (norm_sub_le _ _) (add_le_add (hftb _) (le_trans (le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (hBi i _) (le_max_left _ _)) (norm_nonneg _)))
        (le_max_left _ _)))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hmax_ae := ae_tendsto_zero_of_maximal_L2 hMST hr TY (P l) err herr_meas herr_L2 herr_int
  filter_upwards [ae_all_iff.mpr hpj_ae, hmax_ae] with y hy_pj hy_max
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hMJ⟩ := hy_max (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_pj J) (ε / 2) (half_pos hε)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  rw [dist_zero_right]
  have hdiff_avg : ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y) -
      intervalAvg N (Finset.Icc 1 N)
        (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y)‖ ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)| := by
    simp only [intervalAvg, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
    have hsub := twistedPolyProd_sub_norm_le TY P l optA f
      (Function.update f l (fun y => p_j J (π y)))
      (fun m hm _ => by simp [hm]) (fun m _ z => hfb m z) y n
    refine le_trans hsub ?_
    simp only [Function.update_self, hfl_eq, err, abs_norm]
    exact le_refl _
  have hle_sup : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      |err J (TY.act (evalPolyVec (P l) n) y)| < ε / 2 := hMJ N hN1
  have htri := norm_le_norm_sub_add
    (intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y))
    (intervalAvg N (Finset.Icc 1 N)
      (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y))
  have hpj_lt := hN₀ N hNN0
  rw [dist_zero_right] at hpj_lt
  linarith

/-- Theorem 5(a), Case 1 (unweighted a.e. vanishing): Quantitative multiple-mixing criterion `(8)`
for `K = 2^L |S^*|` and `β > 2^{M + L - 1}`, with PET parameters `(M, L, |S^*|)` derived
directly from Theorem 1(a)/(d) (`petParamsL2`) and zero `hPET` hypothesis. -/
theorem theorem_5_a_qmix_unweighted
    (hMST : MSTMaximalInput)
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
    (𝒟 : Set (X → ℂ))
    (h𝒟_mem : ∀ g ∈ 𝒟, Measurable g ∧ (∃ B, ∀ x, ‖g x‖ ≤ B) ∧ ∫ x, g x ∂μX = 0)
    (h𝒟_dense : ∀ (h : X → ℂ), Measurable h → (∀ x, ‖h x‖ ≤ 1) → ∫ x, h x ∂μX = 0 →
      ∀ ε > 0, ∃ (n : ℕ) (coeff : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ 𝒟) ∧
        ∫ x, ‖h x - ∑ i, coeff i * gs i x‖ ^ 2 ∂μX ≤ ε ^ 2)
    (β : ℝ)
    (hβ : let (M, L, _) := petParamsL2 hr hk P l hPl hdiff optA
          ((2 : ℝ) ^ (M + L - 1)) < β)
    (hqmix : let (_, L, S_card) := petParamsL2 hr hk P l hPl hdiff optA
             ∀ g ∈ 𝒟, ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
               F.card = 2 ^ L * S_card → ∀ (ε_v : (Fin r → ℤ) → ℕ),
                 ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
                   ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β))
    (f : Fin k → Y → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μY)
    (ft : X → ℂ) (hft : MemLp ft ⊤ μX)
    (hfl_eq : ∀ y, f l y = ft (π y)) (hft_zero : ∫ x, ft x ∂μX = 0) :
    ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y))
        atTop (𝓝 0) := by
  have hspec := petParamsL2_spec hr hk P l hPl hdiff TX TY π hπ optA
  set params := petParamsL2 hr hk P l hPl hdiff optA with hparams_def
  rcases hspec with ⟨hL, hS, hPET⟩
  obtain ⟨Bl, ft', hBl1, hft'm, hft'b, hft_ae⟩ := exists_bdd_ae_eq_of_memLp_top hft
  have hft'_zero : ∫ x, ft' x ∂μX = 0 := by
    have hBl_ne : (Bl : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hBl1).ne'
    have hint_eq : ∫ x, ft x ∂μX = (Bl : ℂ) * ∫ x, ft' x ∂μX := by
      rw [integral_congr_ae hft_ae, integral_const_mul]
    rw [hft_zero] at hint_eq
    exact (mul_eq_zero.mp hint_eq.symm).resolve_left hBl_ne
  choose Bm fm' hBm1 hfm'm hfm'b hfm_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
  let B : Fin k → ℝ := Function.update Bm l Bl
  let f' : Fin k → Y → ℂ := Function.update fm' l (fun y => ft' (π y))
  have hf'm : ∀ m, Measurable (f' m) := by
    intro m; by_cases hml : m = l
    · subst hml; simp [f']; exact hft'm.comp hπ.mp.measurable
    · simp [f', hml, hfm'm]
  have hf'b : ∀ m y, ‖f' m y‖ ≤ 1 := by
    intro m y; by_cases hml : m = l
    · subst hml; simp [f', hft'b]
    · simp [f', hml, hfm'b]
  have hcore := theorem_5_a_qmix_unweighted_core hMST hr hk P l hPl hdiff TX TY π hπ optA
    params.1 params.2.1 params.2.2 hL hS hPET 𝒟 h𝒟_mem h𝒟_dense β hβ hqmix
    f' hf'm hf'b ft' hft'm hft'b (fun y => by simp [f']) hft'_zero
  have hf_ae_all : ∀ m : Fin k, ∀ n : ℤ,
      ∀ᵐ y ∂μY, f m (TY.act (evalPolyVec (P m) n) y) =
        (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) := by
    intro m n
    have hbase : ∀ᵐ y ∂μY, f m y = (B m : ℂ) * f' m y := by
      by_cases hml : m = l
      · subst hml
        have hcomp_ae := hπ.mp.quasiMeasurePreserving.ae_eq_comp hft_ae
        filter_upwards [hcomp_ae] with y hy
        simp only [B, f', Function.update_self, hfl_eq]
        exact hy
      · simp only [B, f', Function.update_of_ne hml]
        exact hfm_ae m
    exact (TY.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp hbase
  have hae_prod : ∀ᵐ y ∂μY, ∀ n : ℤ,
      twistedPolyProd TY P l optA f y n =
        (∏ m : Fin k, (B m : ℂ)) * twistedPolyProd TY P l optA f' y n := by
    have hall : ∀ᵐ y ∂μY, ∀ m : Fin k, ∀ n : ℤ,
        f m (TY.act (evalPolyVec (P m) n) y) =
          (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hf_ae_all m n
    filter_upwards [hall] with y hy n
    have hpoly : polyProd TY.act P f y n = (∏ m : Fin k, (B m : ℂ)) * polyProd TY.act P f' y n := by
      unfold polyProd
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => hy m n
    cases optA with
    | none => exact hpoly
    | some C => simp only [twistedPolyProd, hpoly]; ring
  filter_upwards [hcore, hae_prod] with y hy_core hy_eq
  have havg_eq : ∀ N : ℕ,
      intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y) =
        (∏ m : Fin k, (B m : ℂ)) *
          intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f' y) := by
    intro N; simp only [intervalAvg, hy_eq, ← Finset.mul_sum]; ring
  simp_rw [havg_eq]
  simpa using hy_core.const_mul (∏ m : Fin k, (B m : ℂ))

private lemma qmix_single_s_gowers
    (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r)
    (P : Fin k → PolyVec r) (l : Fin k)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {μY : Measure Y}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (TX : ZrAction r X μX) (TY : ZrAction r Y μY)
    (π : Y → X) (hπ : IsCommutingExtension TX TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (𝒟 : Set (X → ℂ))
    (h𝒟_mem : ∀ g ∈ 𝒟, Measurable g ∧ (∃ B, ∀ x, ‖g x‖ ≤ B) ∧ ∫ x, g x ∂μX = 0)
    (h𝒟_dense : ∀ (h : X → ℂ), Measurable h → (∀ x, ‖h x‖ ≤ 1) → ∫ x, h x ∂μX = 0 →
      ∀ ε > 0, ∃ (n : ℕ) (coeff : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ 𝒟) ∧
        ∫ x, ‖h x - ∑ i, coeff i * gs i x‖ ^ 2 ∂μX ≤ ε ^ 2)
    (s M_s L_s S_s : ℕ) (hs1 : 1 ≤ s) (hLs : 1 ≤ L_s) (hSs : 1 ≤ S_s) (β_s : ℝ)
    (hβs : ((2 : ℝ) ^ (M_s + L_s)) < β_s)
    (R : Fin L_s → MvPolyVec r (s + 1 + M_s))
    (c : Fin S_s → MvPolyVec r (s + 1 + M_s))
    (tau : Fin S_s → ℕ) (C_s : ℝ)
    (hCs_pos : 0 < C_s) (hR_ne : ∀ a, R a ≠ 0)
    (hc_deg : ∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η'))
    (hPET_s : ∀ (N : ℕ) (_ : 1 ≤ N)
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
                        (ft (TX.act (evalMvPolyVec (c η) (appendVec v h)) z))) x ∂μX‖)
    (hqmix_s : ∀ g ∈ 𝒟, ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
      F.card = 2 ^ L_s * S_s → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
          ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β_s))
    (f : Fin k → Y → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m y, ‖f m y‖ ≤ 1)
    (ft : X → ℂ) (hftm : Measurable ft) (hftb : ∀ x, ‖ft x‖ ≤ 1)
    (hfl_eq : ∀ y, f l y = ft (π y)) (hft_zero : ∫ x, ft x ∂μX = 0) :
    ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
      gowersNorm (s + 1) N (twistedPolyProd TY P l optA f y)) atTop (𝓝 0) := by
  let _ := hs1
  have hsingle : ∀ g ∈ 𝒟,
      let f_g : Fin k → Y → ℂ := Function.update f l (fun y => g (π y))
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm (s + 1) N (twistedPolyProd TY P l optA f_g y)) atTop (𝓝 0) := by
    intro g hgD
    dsimp only
    rcases h𝒟_mem g hgD with ⟨hgm, ⟨B, hB⟩, _⟩
    obtain ⟨Cg, hCg_pos, hCg⟩ := hqmix_s g hgD
    let Mg : ℝ := max B 1
    have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hMg_ge1 : 1 ≤ Mg := le_max_right B 1
    let g1 : X → ℂ := fun x => (Mg : ℂ)⁻¹ * g x
    have hg1m : Measurable g1 := measurable_const.mul hgm
    have hg1b : ∀ x, ‖g1 x‖ ≤ 1 := by
      intro x
      simp only [g1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMg_pos.le]
      rw [inv_mul_le_iff₀ hMg_pos, mul_one]
      exact le_trans (hB x) (le_max_left B 1)
    have hCg1 : ∀ (F : Finset (Fin r → ℤ)),
        F.card = 2 ^ L_s * S_s → ∀ (ε_v : (Fin r → ℤ) → ℕ),
          ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) ∂μX‖
            ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β_s) := by
      intro F hF ε_v
      have hfactor : ∀ x, ∏ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) =
          (Mg : ℂ)⁻¹ ^ F.card * ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) := by
        intro x
        have h1 : ∀ v ∈ F, conjPow (ε_v v) (g1 (TX.act v x)) =
            (Mg : ℂ)⁻¹ * conjPow (ε_v v) (g (TX.act v x)) := by
          intro v _
          simp only [g1, conjPow_mul]
          congr 1; unfold conjPow; split_ifs <;> simp
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
      simp_rw [hfactor, integral_const_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hMg_pos.le]
      have hinv_le : (Mg⁻¹) ^ F.card ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr hMg_pos.le) (inv_le_one_of_one_le₀ hMg_ge1)
      calc _ ≤ 1 * (Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β_s)) :=
            mul_le_mul hinv_le (hCg F hF ε_v) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hβ_pos : 0 < β_s := lt_trans (by positivity) hβs
    obtain ⟨C_bad, hCbad_nn, hsep⟩ :=
      box_separation_sum_bound hLs hSs TX R c tau hR_ne hc_deg g1 hg1m hg1b Cg β_s
        hCg_pos hβ_pos hCg1
    let f1 : Fin k → Y → ℂ := Function.update f l (fun y => g1 (π y))
    have hf1m : ∀ m, Measurable (f1 m) := by
      intro m
      by_cases hm : m = l
      · subst hm; simp [f1]; exact hg1m.comp hπ.mp.measurable
      · simp [f1, hm]; exact hfm m
    have hf1b : ∀ m y, ‖f1 m y‖ ≤ 1 := by
      intro m y
      by_cases hm : m = l
      · subst hm; simp [f1]; exact hg1b (π y)
      · simp [f1, hm]; exact hfb m y
    have hf1_eq : ∀ y, f1 l y = g1 (π y) := fun y => by simp [f1]
    have hrem10 : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) atTop (𝓝 0) := by
      refine remark_10_lacunary_gowers (fun y n => twistedPolyProd TY P l optA f1 y n)
        (fun n => measurable_twistedPolyProd TY P l optA f1 hf1m n)
        (fun y n => twistedPolyProd_norm_le_one TY P l optA f1 hf1b y n)
        (s + 1) (by omega) ?_
      intro η hη0 _
      let θ : ℝ := ((2 : ℝ) ^ (M_s + L_s))⁻¹
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hγ : 1 < β_s * θ := by
        dsimp only [θ]
        rw [← div_eq_mul_inv, one_lt_div (by positivity)]
        exact hβs
      have hbound_N : ∀ N : ℕ, 2 ≤ N →
          ∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY ≤
            (C_s ^ θ) * (N : ℝ) ^ (-θ) +
            ((C_s * C_bad) ^ θ) * (N : ℝ) ^ (-(θ / 2)) +
            ((C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ) *
              (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-(β_s * θ)) := by
        intro N hN2
        have hN1 : 1 ≤ N := by omega
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hI_nn : 0 ≤ ∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY :=
          integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
        have hpet := hPET_s N hN1 f1 hf1m hf1b g1 hg1m hf1_eq
        let boxV := Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ))
        let boxH := Fintype.piFinset (fun _ : Fin M_s => Finset.Icc (1 : ℤ) ((N : ℤ) - 1))
        let S_P : Finset (Fin (s + 1 + M_s) → ℤ) := (boxV ×ˢ boxH).image (fun vh => appendVec vh.1 vh.2)
        have hinj_vh : Function.Injective (fun vh : (Fin (s + 1) → ℤ) × (Fin M_s → ℤ) => appendVec vh.1 vh.2) := by
          intro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ h
          ext i
          · have := congrFun h (Fin.castAdd M_s i); simpa [appendVec] using this
          · have := congrFun h (Fin.natAdd (s + 1) i); simpa [appendVec] using this
        have hSP_sub : S_P ⊆ Fintype.piFinset (fun _ : Fin (s + 1 + M_s) => Finset.Ioo (-(N : ℤ)) (N : ℤ)) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨⟨v, h⟩, hvh, rfl⟩
          rw [Finset.mem_product] at hvh
          rw [Fintype.mem_piFinset]
          intro i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp only [appendVec, Fin.addCases_left]
            exact (Fintype.mem_piFinset.mp hvh.1) a
          · simp only [appendVec, Fin.addCases_right]
            have hb := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hvh.2) b)
            have hN1Z : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
            exact Finset.mem_Ioo.mpr ⟨by linarith, by linarith⟩
        have hsum_vh : ∑ v ∈ boxV, ∑ h ∈ boxH,
            ∑ u ∈ Fintype.piFinset (fun _ : Fin L_s => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ‖∫ x, boxProd TX.act
                  (fun a => evalMvPolyVec (R a) (appendVec v h)) u
                  (fun z => ∏ η : Fin S_s,
                    conjPow (tau η)
                      (g1 (TX.act (evalMvPolyVec (c η) (appendVec v h)) z))) x ∂μX‖ =
            ∑ y ∈ S_P,
              ∑ u ∈ Fintype.piFinset (fun _ : Fin L_s => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd TX.act
                    (fun a => evalMvPolyVec (R a) y) u
                    (fun z => ∏ η : Fin S_s,
                      conjPow (tau η)
                        (g1 (TX.act (evalMvPolyVec (c η) y) z))) x ∂μX‖ := by
          rw [← Finset.sum_product']
          symm
          exact Finset.sum_image (fun a _ b _ h => hinj_vh h)
        rw [hsum_vh] at hpet
        have hbox := hsep N hN2 S_P hSP_sub
        have hcomb : (∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY)
            ^ (2 ^ (M_s + L_s)) ≤
            C_s / (N : ℝ) +
            (C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
            (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β_s) := by
          refine le_trans hpet ?_
          have h1 := mul_le_mul_of_nonneg_left hbox
            (div_nonneg hCs_pos.le (pow_nonneg hNpos.le (s + 1 + M_s + L_s)))
          have hPL1 : 1 ≤ s + 1 + M_s + L_s := by omega
          have hterm2 : (C_s / (N : ℝ) ^ (s + 1 + M_s + L_s)) *
              (C_bad * (N : ℝ) ^ (s + 1 + M_s + L_s - 1) * Real.sqrt (N : ℝ)) =
              (C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hpow_eq : (N : ℝ) ^ (s + 1 + M_s + L_s) =
                (N : ℝ) ^ (s + 1 + M_s + L_s - 1) * (N : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel hPL1]
            rw [hpow_eq, Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
            have hinv_half : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
              have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
              have hp0 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
              calc (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
                  = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [div_eq_mul_inv, hsq]
                _ = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
            have hNm1_ne : (N : ℝ) ^ (s + 1 + M_s + L_s - 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
            calc _ = (C_s * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by field_simp
              _ = (C_s * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
          have hterm3 : (C_s / (N : ℝ) ^ (s + 1 + M_s + L_s)) *
              ((2 * (N : ℝ)) ^ (s + 1 + M_s + L_s) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β_s))) =
              (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β_s) := by
            rw [mul_pow]
            have hNML_ne : (N : ℝ) ^ (s + 1 + M_s + L_s) ≠ 0 := pow_ne_zero _ hNpos.ne'
            field_simp
          rw [mul_add, hterm2, hterm3] at h1
          linarith
        have hLHS : ∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY =
            ((∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY)
              ^ (2 ^ (M_s + L_s))) ^ θ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn]
          have hmul : ((2 ^ (M_s + L_s) : ℕ) : ℝ) * θ = 1 := by
            dsimp only [θ]; push_cast; exact mul_inv_cancel₀ (by positivity)
          rw [hmul, Real.rpow_one]
        rw [hLHS]
        have hlog_pos : 0 < Real.log (2 + Real.sqrt (N : ℝ)) :=
          Real.log_pos (by have := Real.sqrt_nonneg (N : ℝ); linarith)
        exact le_trans (Real.rpow_le_rpow (pow_nonneg hI_nn _) hcomb hθ0.le)
          (rpow_three_terms_bound hCs_pos (mul_nonneg hCs_pos.le hCbad_nn) (by positivity)
            hNpos hθ0 hθ1 hlog_pos)
      have hs1' := (summable_lacunary_pow_neg hη0 hθ0).mul_left (C_s ^ θ)
      have hs2' := (summable_lacunary_pow_neg hη0 (half_pos hθ0)).mul_left ((C_s * C_bad) ^ θ)
      have hs3' := (summable_lacunary_log_pow_neg hη0 hγ).mul_left
        ((C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ)
      have htot := (hs1'.add hs2').add hs3'
      have hbase : 1 < (1 + (η : ℝ)) := by
        have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
        linarith
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
      rw [← summable_nat_add_iff J₀] at htot ⊢
      refine Summable.of_nonneg_of_le (fun j => by
        dsimp only
        split_ifs
        · exact integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
        · exact le_refl 0) (fun j => ?_) htot
      dsimp only
      have h2 : 2 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) :=
        Nat.le_floor (hJ₀ (j + J₀) (Nat.le_add_left J₀ j))
      have h1 : 1 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hbound_N _ h2
    filter_upwards [hrem10] with y hy
    have hprod_eq : ∀ n : ℤ,
        twistedPolyProd TY P l optA (Function.update f l (fun y => g (π y))) y n =
        (Mg : ℂ) * twistedPolyProd TY P l optA f1 y n := by
      intro n
      have hpoly : polyProd TY.act P (Function.update f l (fun y => g (π y))) y n =
          (Mg : ℂ) * polyProd TY.act P f1 y n := by
        unfold polyProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => g (π y)) m (TY.act (evalPolyVec (P m) n) y) =
            ∏ m ∈ Finset.univ.erase l, f1 m (TY.act (evalPolyVec (P m) n) y) :=
          Finset.prod_congr rfl fun m hm => by simp [f1, Finset.ne_of_mem_erase hm]
        rw [hrest]
        simp only [f1, Function.update_self, g1]
        have hMg_ne : (Mg : ℂ) ≠ 0 := by exact_mod_cast hMg_pos.ne'
        field_simp
      cases optA with
      | none => exact hpoly
      | some C => simp only [twistedPolyProd, hpoly]; ring
    have hfn_eq : twistedPolyProd TY P l optA (Function.update f l (fun y => g (π y))) y =
        fun n => (Mg : ℂ) * twistedPolyProd TY P l optA f1 y n := funext hprod_eq
    simp_rw [hfn_eq, gowersNorm_const_mul (s + 1) _ (by omega), Complex.norm_real,
      Real.norm_of_nonneg hMg_pos.le]
    simpa using hy.const_mul Mg
  choose n_j coeff_j gs_j hgs_j hL2_j using fun j : ℕ =>
    h𝒟_dense ft hftm hftb hft_zero ((1 / 2 : ℝ) ^ j) (by positivity)
  let p_j : ℕ → X → ℂ := fun j x => ∑ i : Fin (n_j j), coeff_j j i * gs_j j i x
  have hpj_ae : ∀ j : ℕ, ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => gowersNorm (s + 1) N
        (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y)) atTop (𝓝 0) := by
    intro j
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin (n_j j),
        Tendsto (fun N : ℕ => gowersNorm (s + 1) N
          (twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun i => hsingle (gs_j j i) (hgs_j j i)
    filter_upwards [hall] with y hy
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg _ _ _)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
      (tendsto_finset_sum_zero Finset.univ _ fun i _ => by simpa using (hy i).const_mul ‖coeff_j j i‖)
    have hterm : ∀ n : ℤ,
        twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y n =
        ∑ i : Fin (n_j j), coeff_j j i *
          twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y n := by
      intro n
      have hpoly : polyProd TY.act P (Function.update f l (fun y => p_j j (π y))) y n =
          ∑ i : Fin (n_j j), coeff_j j i *
            polyProd TY.act P (Function.update f l (fun y => gs_j j i (π y))) y n := by
        unfold polyProd
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self, p_j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        simp only [Function.update_self]
        have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => p_j j (π y)) m (TY.act (evalPolyVec (P m) n) y) =
            ∏ m ∈ Finset.univ.erase l, Function.update f l (fun y => gs_j j i (π y)) m (TY.act (evalPolyVec (P m) n) y) :=
          Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
        rw [hrest]; ring
      cases optA with
      | none => exact hpoly
      | some C =>
        simp only [twistedPolyProd, hpoly, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    have heq_fn : twistedPolyProd TY P l optA (Function.update f l (fun y => p_j j (π y))) y =
        fun n => ∑ i : Fin (n_j j), coeff_j j i *
          twistedPolyProd TY P l optA (Function.update f l (fun y => gs_j j i (π y))) y n :=
      funext hterm
    rw [heq_fn]
    refine le_trans (gowersNorm_finset_sum Finset.univ (s + 1) N (by omega) hN1 _)
      (Finset.sum_le_sum fun i _ => ?_)
    exact le_of_eq (gowersNorm_const_mul (s + 1) N (by omega) _ _)
  let err : ℕ → Y → ℝ := fun j y => ‖ft (π y) - p_j j (π y)‖
  have herr_meas : ∀ j, Measurable (err j) := by
    intro j
    have hpjm : Measurable (p_j j) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟_mem _ (hgs_j j i)).1
    exact ((hftm.sub hpjm).comp hπ.mp.measurable).norm
  have herr_L2 : ∀ j, ∫ y, (err j y) ^ 2 ∂μY ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
    intro j
    have hpjm : Measurable (p_j j) :=
      Finset.measurable_sum _ fun i _ => measurable_const.mul (h𝒟_mem _ (hgs_j j i)).1
    have hmp : ∫ y, ‖ft (π y) - p_j j (π y)‖ ^ 2 ∂μY = ∫ x, ‖ft x - p_j j x‖ ^ 2 ∂μX := by
      rw [← hπ.mp.map_eq]
      exact (integral_map hπ.mp.measurable.aemeasurable
        (((hftm.sub hpjm).norm.pow_const 2).aestronglyMeasurable)).symm
    simpa only [err, hmp] using hL2_j j
  have herr_int : ∀ j, Integrable (fun y => (err j y) ^ 2) μY := by
    intro j
    choose Bi hBi using fun i => (h𝒟_mem _ (hgs_j j i)).2.1
    let Bp : ℝ := ∑ i, ‖coeff_j j i‖ * max (Bi i) 0
    refine Integrable.of_bound ((herr_meas j).pow_const 2).aestronglyMeasurable ((1 + max Bp 0) ^ 2)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : err j y ≤ 1 + max Bp 0 := by
      dsimp only [err]
      refine le_trans (norm_sub_le _ _) (add_le_add (hftb _) (le_trans (le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (le_trans (hBi i _) (le_max_left _ _)) (norm_nonneg _)))
        (le_max_left _ _)))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hmax_ae := ae_tendsto_zero_of_maximal_L2 hMST hr TY (P l) err herr_meas herr_L2 herr_int
  filter_upwards [ae_all_iff.mpr hpj_ae, hmax_ae] with y hy_pj hy_max
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q := s + 1
  let C_q : ℝ := (Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q - 1)
  have hCq_pos : 0 < C_q := pow_pos (Real.rpow_pos_of_pos two_pos _) _
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  let δ_eps : ℝ := ε ^ (2 ^ q) / 2
  have hδ_pos : 0 < δ_eps := by positivity
  obtain ⟨J, hMJ⟩ := hy_max (δ_eps / (2 : ℝ) ^ q) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_pj J) (δ_eps / C_q) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hgn_nn : 0 ≤ gowersNorm q N (twistedPolyProd TY P l optA f y) := gowersNorm_nonneg _ _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn_nn]
  obtain ⟨hgn_bd, hasym, _⟩ := lemma_7_b_asym_stability q N (by omega) hN1 1 zero_le_one
    (twistedPolyProd TY P l optA f y)
    (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y)
    (fun n _ _ => twistedPolyProd_norm_le_one TY P l optA f hfb y n)
  have hpow_bd : (gowersNorm q N (twistedPolyProd TY P l optA f y)) ^ (2 ^ q - 1) ≤ C_q := by
    rw [mul_one] at hgn_bd
    exact pow_le_pow_left₀ hgn_nn hgn_bd _
  have hpj_nn : 0 ≤ gowersNorm q N (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y) :=
    gowersNorm_nonneg _ _ _
  have hpj_lt : gowersNorm q N (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y) <
      δ_eps / C_q := by
    have h := hN₀ N hNN0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpj_nn] at h
  have hterm1 : gowersNorm q N (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y) *
      (gowersNorm q N (twistedPolyProd TY P l optA f y)) ^ (2 ^ q - 1) < δ_eps := by
    calc _ ≤ gowersNorm q N (twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y) * C_q :=
          mul_le_mul_of_nonneg_left hpow_bd hpj_nn
      _ < (δ_eps / C_q) * C_q := mul_lt_mul_of_pos_right hpj_lt hCq_pos
      _ = δ_eps := div_mul_cancel₀ _ hCq_pos.ne'
  have hL1_le : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ‖twistedPolyProd TY P l optA f y n -
        twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y n‖ <
      δ_eps / (2 : ℝ) ^ q := by
    have h1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖twistedPolyProd TY P l optA f y n -
          twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y n‖ ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)| := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      have hsub := twistedPolyProd_sub_norm_le TY P l optA f
        (Function.update f l (fun y => p_j J (π y)))
        (fun m hm _ => by simp [hm]) (fun m _ z => hfb m z) y n
      refine le_trans hsub ?_
      simp [Function.update_self, hfl_eq, err]
    exact lt_of_le_of_lt h1 (hMJ N hN1)
  have hpow_lt : (gowersNorm q N (twistedPolyProd TY P l optA f y)) ^ (2 ^ q) < ε ^ (2 ^ q) := by
    rw [one_pow, mul_one] at hasym
    have hterm2 : (2 : ℝ) ^ q * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖twistedPolyProd TY P l optA f y n -
          twistedPolyProd TY P l optA (Function.update f l (fun y => p_j J (π y))) y n‖) < δ_eps := by
      calc _ < (2 : ℝ) ^ q * (δ_eps / (2 : ℝ) ^ q) := mul_lt_mul_of_pos_left hL1_le h2q_pos
        _ = δ_eps := mul_div_cancel₀ _ h2q_pos.ne'
    dsimp only [δ_eps] at hterm1 hterm2
    linarith
  by_contra hge
  push Not at hge
  have : ε ^ (2 ^ q) ≤ (gowersNorm q N (twistedPolyProd TY P l optA f y)) ^ (2 ^ q) :=
    pow_le_pow_left₀ hε.le hge _
  linarith

/-- Theorem 5(a), Case 2 (Gowers uniformity and simultaneous polynomial-phase vanishing):
if quantitative multiple mixing holds for infinitely many `s ≥ 1` with `K_s = 2^{L_s} |S^*_s|`
and `β_s > 2^{M_s + L_s}` (with PET parameters `(M_s, L_s, |S^*_s|)` derived directly from
Theorem 1(b)/(d) via `petParamsGowers`, zero `hPET` hypothesis), then `‖g̃_y^{(A)}‖_{U^q([1,N])} → 0`
for all `q ≥ 1` and `N⁻¹ ∑ e(Q(n)) g_y^{(A)}(n) → 0` simultaneously for all real polynomials `Q ∈ ℝ[n]`. -/
theorem theorem_5_a_qmix_gowers
    (hMST : MSTMaximalInput)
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
    (𝒟 : Set (X → ℂ))
    (h𝒟_mem : ∀ g ∈ 𝒟, Measurable g ∧ (∃ B, ∀ x, ‖g x‖ ≤ B) ∧ ∫ x, g x ∂μX = 0)
    (h𝒟_dense : ∀ (h : X → ℂ), Measurable h → (∀ x, ‖h x‖ ≤ 1) → ∫ x, h x ∂μX = 0 →
      ∀ ε > 0, ∃ (n : ℕ) (coeff : Fin n → ℂ) (gs : Fin n → X → ℂ),
        (∀ i, gs i ∈ 𝒟) ∧
        ∫ x, ‖h x - ∑ i, coeff i * gs i x‖ ^ 2 ∂μX ≤ ε ^ 2)
    (hinf : ∀ s₀ : ℕ, ∃ (s : ℕ) (_ : s ≥ s₀) (hs1 : 1 ≤ s),
      let (M_s, L_s, S_s) := petParamsGowers hr hk P l hPl hdiff optA s hs1
      ∃ β_s : ℝ, ((2 : ℝ) ^ (M_s + L_s)) < β_s ∧
        (∀ g ∈ 𝒟, ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
          F.card = 2 ^ L_s * S_s → ∀ (ε_v : (Fin r → ℤ) → ℕ),
            ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
              ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-β_s)))
    (f : Fin k → Y → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μY)
    (ft : X → ℂ) (hft : MemLp ft ⊤ μX)
    (hfl_eq : ∀ y, f l y = ft (π y)) (hft_zero : ∫ x, ft x ∂μX = 0) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f y)) atTop (𝓝 0)) ∧
      (∀ Q : Polynomial ℝ,
        Tendsto (fun N : ℕ =>
          weightedAvg N (fun n => e (Q.eval (n : ℝ))) (twistedPolyProd TY P l optA f y))
          atTop (𝓝 0)) := by
  obtain ⟨Bl, ft', hBl1, hft'm, hft'b, hft_ae⟩ := exists_bdd_ae_eq_of_memLp_top hft
  have hft'_zero : ∫ x, ft' x ∂μX = 0 := by
    have hBl_ne : (Bl : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hBl1).ne'
    have hint_eq : ∫ x, ft x ∂μX = (Bl : ℂ) * ∫ x, ft' x ∂μX := by
      rw [integral_congr_ae hft_ae, integral_const_mul]
    rw [hft_zero] at hint_eq
    exact (mul_eq_zero.mp hint_eq.symm).resolve_left hBl_ne
  choose Bm fm' hBm1 hfm'm hfm'b hfm_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
  let B : Fin k → ℝ := Function.update Bm l Bl
  let f' : Fin k → Y → ℂ := Function.update fm' l (fun y => ft' (π y))
  have hf'm : ∀ m, Measurable (f' m) := by
    intro m; by_cases hml : m = l
    · subst hml; simp [f']; exact hft'm.comp hπ.mp.measurable
    · simp [f', hml, hfm'm]
  have hf'b : ∀ m y, ‖f' m y‖ ≤ 1 := by
    intro m y; by_cases hml : m = l
    · subst hml; simp [f', hft'b]
    · simp [f', hml, hfm'b]
  have hU_for_s₀ : ∀ s₀ : ℕ, ∃ s ≥ s₀,
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm (s + 1) N (twistedPolyProd TY P l optA f' y)) atTop (𝓝 0) := by
    intro s₀
    obtain ⟨s, hs_ge, hs1, β_s, hβs, hqmix_s⟩ := hinf s₀
    have hspec := petParamsGowers_spec hr hk P l hPl hdiff TX TY π hπ optA s hs1
    set params := petParamsGowers hr hk P l hPl hdiff optA s hs1 with hparams_def
    rcases hspec with ⟨hLs, hSs, R, c, tau, C_s, hCs_pos, hR_ne, hc_deg, hPET_s⟩
    exact ⟨s, hs_ge, qmix_single_s_gowers hMST hr P l TX TY π hπ optA 𝒟 h𝒟_mem h𝒟_dense
      s params.1 params.2.1 params.2.2 hs1 hLs hSs β_s hβs R c tau C_s hCs_pos hR_ne hc_deg hPET_s hqmix_s
      f' hf'm hf'b ft' hft'm hft'b (fun y => by simp [f']) hft'_zero⟩
  choose s_of hs_ge hs_ae using hU_for_s₀
  have hf_ae_all : ∀ m : Fin k, ∀ n : ℤ,
      ∀ᵐ y ∂μY, f m (TY.act (evalPolyVec (P m) n) y) =
        (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) := by
    intro m n
    have hbase : ∀ᵐ y ∂μY, f m y = (B m : ℂ) * f' m y := by
      by_cases hml : m = l
      · subst hml
        have hcomp_ae := hπ.mp.quasiMeasurePreserving.ae_eq_comp hft_ae
        filter_upwards [hcomp_ae] with y hy
        simp only [B, f', Function.update_self, hfl_eq]
        exact hy
      · simp only [B, f', Function.update_of_ne hml]
        exact hfm_ae m
    exact (TY.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp hbase
  have hae_prod : ∀ᵐ y ∂μY, ∀ n : ℤ,
      twistedPolyProd TY P l optA f y n =
        (∏ m : Fin k, (B m : ℂ)) * twistedPolyProd TY P l optA f' y n := by
    have hall : ∀ᵐ y ∂μY, ∀ m : Fin k, ∀ n : ℤ,
        f m (TY.act (evalPolyVec (P m) n) y) =
          (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hf_ae_all m n
    filter_upwards [hall] with y hy n
    have hpoly : polyProd TY.act P f y n = (∏ m : Fin k, (B m : ℂ)) * polyProd TY.act P f' y n := by
      unfold polyProd
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => hy m n
    cases optA with
    | none => exact hpoly
    | some C => simp only [twistedPolyProd, hpoly]; ring
  filter_upwards [ae_all_iff.mpr hs_ae, hae_prod] with y hy hy_eq
  let cB : ℂ := ∏ m : Fin k, (B m : ℂ)
  have hgn_scale : ∀ q N : ℕ, 1 ≤ q →
      gowersNorm q N (twistedPolyProd TY P l optA f y) =
        ‖cB‖ * gowersNorm q N (twistedPolyProd TY P l optA f' y) := by
    intro q N hq
    have hfun : twistedPolyProd TY P l optA f y = fun n => cB * twistedPolyProd TY P l optA f' y n :=
      funext hy_eq
    rw [hfun]
    exact gowersNorm_const_mul q N hq cB _
  have hall_q' : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f' y)) atTop (𝓝 0) := by
    intro q hq
    have hle : q ≤ s_of q + 1 := by have := hs_ge q; omega
    have hmono_iter : ∀ d : ℕ, ∀ N : ℕ, 1 ≤ N →
        gowersNorm q N (twistedPolyProd TY P l optA f' y) ≤
          (Real.rpow 2 (1 / 4 : ℝ)) ^ d * gowersNorm (q + d) N (twistedPolyProd TY P l optA f' y) := by
      intro d
      induction d with
      | zero => intro N _; simp
      | succ d ih =>
        intro N hN
        have hpow_nn : 0 ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ d :=
          pow_nonneg (Real.rpow_nonneg zero_le_two _) d
        calc gowersNorm q N (twistedPolyProd TY P l optA f' y)
            ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ d * gowersNorm (q + d) N (twistedPolyProd TY P l optA f' y) :=
              ih N hN
          _ ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ d *
              (Real.rpow 2 (1 / 4 : ℝ) * gowersNorm (q + d + 1) N (twistedPolyProd TY P l optA f' y)) :=
              mul_le_mul_of_nonneg_left (lemma_7_a_monotone (q + d) N (by omega) hN _) hpow_nn
          _ = (Real.rpow 2 (1 / 4 : ℝ)) ^ (d + 1) *
              gowersNorm (q + (d + 1)) N (twistedPolyProd TY P l optA f' y) := by
              rw [pow_succ, Nat.add_assoc]; ring
    let d := s_of q + 1 - q
    have hqd : q + d = s_of q + 1 := Nat.add_sub_of_le hle
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg _ _ _)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
      (by simpa using (hy q).const_mul ((Real.rpow 2 (1 / 4 : ℝ)) ^ d))
    simpa [hqd] using hmono_iter d N hN1
  have hall_q : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f y)) atTop (𝓝 0) := by
    intro q hq
    simp_rw [hgn_scale q _ hq]
    simpa using (hall_q' q hq).const_mul ‖cB‖
  refine ⟨hall_q, ?_⟩
  intro Q
  let q := Q.natDegree + 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
    (by
      have h := (hall_q q (by omega)).const_mul ((Real.rpow 2 (1 / 4 : ℝ)) ^ (q - 1))
      simpa only [mul_zero] using h)
  have h1 : ‖weightedAvg N (fun n => e (Q.eval (n : ℝ))) (twistedPolyProd TY P l optA f y)‖ =
      gowersNorm 1 N (fun n => e (Q.eval (n : ℝ)) * twistedPolyProd TY P l optA f y n) := by
    simp only [weightedAvg, gowersNorm, one_ne_zero, ↓reduceIte]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : (1 : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast]
  rw [h1]
  calc gowersNorm 1 N (fun n => e (Q.eval (n : ℝ)) * twistedPolyProd TY P l optA f y n)
      ≤ (Real.rpow 2 (1 / 4 : ℝ)) ^ (q - 1) *
          gowersNorm q N (fun n => e (Q.eval (n : ℝ)) * twistedPolyProd TY P l optA f y n) :=
        gowersNorm_one_le_of_le N hN1 _ q (by omega)
    _ = (Real.rpow 2 (1 / 4 : ℝ)) ^ (q - 1) *
          gowersNorm q N (twistedPolyProd TY P l optA f y) := by
        rw [gowersNorm_poly_phase_eq q N (by omega) Q (Nat.lt_succ_self _)]

end PolyGowersPET
