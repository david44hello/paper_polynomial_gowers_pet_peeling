-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Lemma 8: Finite-scale van der Corput, linear box bound, and polynomial small-value count

Proves all three parts of Lemma 8 (`lem:polycount`) from Section 2 of the paper.
-/

/-! ## Shared measurability, integrability, and algebraic helpers -/

private lemma integrable_real_of_bounded
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  ⟨hfm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hfb)⟩

private lemma integrable_complex_of_bounded
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  ⟨hfm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hfb)⟩

private lemma complex_norm_sq_eq_re (z : ℂ) :
    ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma complex_conj_mul_re_comm (z w : ℂ) :
    (w * starRingEnd ℂ z).re = (z * starRingEnd ℂ w).re := by
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma integral_re_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

private def zrMeasurableEquiv
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ) : X ≃ᵐ X where
  toFun := T.act v
  invFun := T.act (-v)
  left_inv x := by rw [← T.act_add, neg_add_cancel, T.act_zero]
  right_inv x := by rw [← T.act_add, add_neg_cancel, T.act_zero]
  measurable_toFun := (T.mp v).measurable
  measurable_invFun := (T.mp (-v)).measurable

private lemma integral_act_eq
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ZrAction r X μ) (v : Fin r → ℤ) (f : X → E) :
    (∫ x, f (T.act v x) ∂μ) = ∫ x, f x ∂μ :=
  (T.mp v).integral_comp' (f := zrMeasurableEquiv T v) f

private lemma prod_real_le_one
    {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hf1 : ∀ a ∈ s, f a ≤ 1) :
    (∏ a ∈ s, f a) ≤ 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg (fun b hb => hf0 b (Finset.mem_cons_of_mem hb))
    have hs1 : (∏ b ∈ s, f b) ≤ 1 :=
      ih (fun b hb => hf0 b (Finset.mem_cons_of_mem hb))
        (fun b hb => hf1 b (Finset.mem_cons_of_mem hb))
    nlinarith

/-! ## Part (a): Finite-scale van der Corput inequality (`H = N`) -/

/-- Lemma 8(a): Finite-scale van der Corput inequality with `H = N` `(15)`. -/
theorem lemma_8_a_vdc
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
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hNc_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Hset : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  let J : Finset ℤ := Finset.Icc (1 - (N : ℤ)) ((N : ℤ) - 1)
  let Dset : Finset ℤ := Finset.Icc (1 : ℤ) ((N : ℤ) - 1)
  let Ft : ℤ → X → ℂ := fun n x => if n ∈ I then F n x else 0
  have hFtm : ∀ n, Measurable (Ft n) := by
    intro n
    by_cases hn : n ∈ I <;> simp [Ft, hn, hFm n, measurable_const]
  have hFtb : ∀ n x, ‖Ft n x‖ ≤ 1 := by
    intro n x
    by_cases hn : n ∈ I <;> simp [Ft, hn, hFb n x]
  have hHcard : Hset.card = N := by
    dsimp [Hset]
    rw [Int.card_Icc]
    omega
  have hJcard : J.card ≤ 2 * N := by
    dsimp [J]
    rw [Int.card_Icc]
    omega
  have hI_sub : I ⊆ Hset := by
    intro m hm
    rw [Finset.mem_Icc]
    exact hI.1 m hm
  have hIcard : I.card ≤ N := (Finset.card_le_card hI_sub).trans (le_of_eq hHcard)
  -- Shift invariance of the finite sum `∑ m ∈ I, F m x = ∑ n ∈ J, Ft (n + h) x` for `h ∈ Hset`.
  have hshift : ∀ (x : X) (h : ℤ), h ∈ Hset →
      (∑ m ∈ I, F m x) = ∑ n ∈ J, Ft (n + h) x := by
    intro x h hh
    have hh' : (1 : ℤ) ≤ h ∧ h ≤ (N : ℤ) := Finset.mem_Icc.mp hh
    have hfilt : (∑ n ∈ J, Ft (n + h) x) =
        ∑ n ∈ J.filter (fun n => n + h ∈ I), F (n + h) x := by
      dsimp [Ft]
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun m _ => m - h) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := hI.1 m hm
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa using hm
    · intro m₁ _ m₂ _ h_eq
      omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hnI⟩
      exact ⟨n + h, hnI, by omega⟩
    · intro m _
      simp [sub_add_cancel]
  -- Pointwise Cauchy-Schwarz bound on `‖intervalAvg N I (F · x)‖ ^ 2`.
  have h_ptwise : ∀ x : X,
      ‖intervalAvg N I (fun n => F n x)‖ ^ 2 ≤
        (2 / (N : ℝ) ^ 3) * ∑ n ∈ J,
          ∑ h ∈ Hset, ∑ h' ∈ Hset,
            (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re := by
    intro x
    have havg : intervalAvg N I (fun n => F n x) =
        ((N : ℂ) ^ 2)⁻¹ * ∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x := by
      have h1 : (N : ℂ) * (∑ m ∈ I, F m x) = ∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x := by
        calc (N : ℂ) * (∑ m ∈ I, F m x)
            = (Hset.card : ℂ) * (∑ m ∈ I, F m x) := by rw [hHcard]
          _ = ∑ _h ∈ Hset, ∑ m ∈ I, F m x := by simp [Finset.sum_const]
          _ = ∑ h ∈ Hset, ∑ n ∈ J, Ft (n + h) x :=
              Finset.sum_congr rfl (fun h hh => hshift x h hh)
          _ = ∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x := Finset.sum_comm
      unfold intervalAvg
      rw [← h1]
      field_simp [hNc_ne]
    have hcs : ‖∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 ≤
        (2 * (N : ℝ)) * ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 := by
      have h_tri : ‖∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x‖ ≤
          ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ := norm_sum_le _ _
      have h_sq1 : ‖∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 ≤
          (∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_tri 2
      have h_sq2 : (∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖) ^ 2 ≤
          (J.card : ℝ) * ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have h_card_le : (J.card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hJcard
      have h_sum_nn : 0 ≤ ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      exact h_sq1.trans (h_sq2.trans (mul_le_mul_of_nonneg_right h_card_le h_sum_nn))
    have hexp : ∀ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 =
        ∑ h ∈ Hset, ∑ h' ∈ Hset, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re := by
      intro n _
      rw [complex_norm_sq_eq_re]
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_comm
    rw [havg, norm_mul, mul_pow, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul,
      show (2 : ℕ) * 2 = 4 from rfl]
    calc ((N : ℝ) ^ 4)⁻¹ * ‖∑ n ∈ J, ∑ h ∈ Hset, Ft (n + h) x‖ ^ 2
        ≤ ((N : ℝ) ^ 4)⁻¹ * ((2 * (N : ℝ)) * ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 / (N : ℝ) ^ 3) * ∑ n ∈ J, ‖∑ h ∈ Hset, Ft (n + h) x‖ ^ 2 := by
          field_simp [hN_ne]
      _ = (2 / (N : ℝ) ^ 3) * ∑ n ∈ J,
            ∑ h ∈ Hset, ∑ h' ∈ Hset, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re := by
          congr 1
          exact Finset.sum_congr rfl hexp
  -- Integrability of both sides of `h_ptwise`.
  have hint_lhs : Integrable (fun x => ‖intervalAvg N I (fun n => F n x)‖ ^ 2) μ := by
    apply integrable_real_of_bounded
    · unfold intervalAvg
      exact ((measurable_const.mul (Finset.measurable_sum I (fun n _ => hFm n))).norm).pow_const 2
    · intro x
      have h1 : ‖intervalAvg N I (fun n => F n x)‖ ≤ (I.card : ℝ) := by
        unfold intervalAvg
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have h_inv_le : ((N : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ I, F n x‖
            ≤ 1 * ∑ n ∈ I, ‖F n x‖ :=
              mul_le_mul h_inv_le (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * ∑ _n ∈ I, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun n _ => hFb n x)) zero_le_one
          _ = (I.card : ℝ) := by simp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hint_pair_c : ∀ a b : ℤ, Integrable (fun x => Ft a x * starRingEnd ℂ (Ft b x)) μ := by
    intro a b
    refine integrable_complex_of_bounded
      ((hFtm a).mul (Complex.continuous_conj.measurable.comp (hFtm b))) (C := 1) ?_
    intro x
    rw [norm_mul, RCLike.norm_conj]
    calc ‖Ft a x‖ * ‖Ft b x‖ ≤ 1 * 1 :=
        mul_le_mul (hFtb a x) (hFtb b x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint_pair_re : ∀ a b : ℤ,
      Integrable (fun x => (Ft a x * starRingEnd ℂ (Ft b x)).re) μ := by
    intro a b
    exact Complex.reCLM.integrable_comp (hint_pair_c a b)
  have hint_F_c : ∀ a b : ℤ, Integrable (fun x => F a x * starRingEnd ℂ (F b x)) μ := by
    intro a b
    refine integrable_complex_of_bounded
      ((hFm a).mul (Complex.continuous_conj.measurable.comp (hFm b))) (C := 1) ?_
    intro x
    rw [norm_mul, RCLike.norm_conj]
    calc ‖F a x‖ * ‖F b x‖ ≤ 1 * 1 :=
        mul_le_mul (hFb a x) (hFb b x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint_rhs : Integrable (fun x =>
      (2 / (N : ℝ) ^ 3) * ∑ n ∈ J,
        ∑ h ∈ Hset, ∑ h' ∈ Hset,
          (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re) μ := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum J (fun n _ => ?_)
    refine integrable_finsetSum Hset (fun h _ => ?_)
    exact integrable_finsetSum Hset (fun h' _ => hint_pair_re (n + h) (n + h'))
  -- Integrate `h_ptwise` and interchange sums and integral.
  let Cterm : ℤ → ℤ → ℝ := fun h h' =>
    ∑ n ∈ J, ∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re ∂μ
  have h_int_bound : (∫ x, ‖intervalAvg N I (fun n => F n x)‖ ^ 2 ∂μ) ≤
      (2 / (N : ℝ) ^ 3) * ∑ h ∈ Hset, ∑ h' ∈ Hset, Cterm h h' := by
    have h1 := integral_mono hint_lhs hint_rhs h_ptwise
    refine h1.trans (le_of_eq ?_)
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum J (fun n _ =>
      integrable_finsetSum Hset (fun h _ =>
        integrable_finsetSum Hset (fun h' _ => hint_pair_re (n + h) (n + h'))))]
    have h2 : (∑ n ∈ J, ∫ x, ∑ h ∈ Hset, ∑ h' ∈ Hset,
          (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re ∂μ) =
        ∑ n ∈ J, ∑ h ∈ Hset, ∑ h' ∈ Hset,
          ∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re ∂μ := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_finsetSum Hset (fun h _ =>
        integrable_finsetSum Hset (fun h' _ => hint_pair_re (n + h) (n + h')))]
      exact Finset.sum_congr rfl (fun h _ =>
        integral_finsetSum Hset (fun h' _ => hint_pair_re (n + h) (n + h')))
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_comm)
  -- Symmetry `Cterm h' h = Cterm h h'`.
  have hC_symm : ∀ h h' : ℤ, Cterm h' h = Cterm h h' := by
    intro h h'
    dsimp [Cterm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 1
    ext x
    exact complex_conj_mul_re_comm (Ft (n + h) x) (Ft (n + h') x)
  -- Split `Hset ×ˢ Hset` into diagonal `h = h'` and twice `h' < h`.
  let P : Finset (ℤ × ℤ) := Hset ×ˢ Hset
  have h_split : (∑ h ∈ Hset, ∑ h' ∈ Hset, Cterm h h') =
      (∑ h ∈ Hset, Cterm h h) +
        2 * ∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2 := by
    have hprod : (∑ h ∈ Hset, ∑ h' ∈ Hset, Cterm h h') = ∑ p ∈ P, Cterm p.1 p.2 :=
      (Finset.sum_product (s := Hset) (t := Hset) (f := fun p => Cterm p.1 p.2)).symm
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not P (fun p => p.1 = p.2)]
    have hdiag_eq : (∑ p ∈ P.filter (fun p => p.1 = p.2), Cterm p.1 p.2) =
        ∑ h ∈ Hset, Cterm h h := by
      symm
      refine Finset.sum_bij (fun h _ => (h, h)) ?_ ?_ ?_ ?_
      · intro h hh
        simp [P, hh]
      · intro h₁ _ h₂ _ h_eq
        exact (Prod.mk.inj h_eq).1
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hp_eq⟩
        rcases Finset.mem_product.mp hpP with ⟨hp1, _⟩
        exact ⟨p.1, hp1, Prod.ext rfl hp_eq⟩
      · intro h _
        rfl
    have hoff_eq : (∑ p ∈ P.filter (fun p => ¬p.1 = p.2), Cterm p.1 p.2) =
        2 * ∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬p.1 = p.2))
        (fun p => p.2 < p.1)]
      have hf1 : (P.filter (fun p => ¬p.1 = p.2)).filter (fun p => p.2 < p.1) =
          P.filter (fun p => p.2 < p.1) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, hlt⟩; exact ⟨hp, hlt⟩
        · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, by omega⟩, hlt⟩
      have hf2 : (P.filter (fun p => ¬p.1 = p.2)).filter (fun p => ¬p.2 < p.1) =
          P.filter (fun p => p.1 < p.2) := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, hnlt⟩; exact ⟨hp, by omega⟩
        · rintro ⟨hp, hlt⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
      rw [hf1, hf2]
      have hswap : (∑ p ∈ P.filter (fun p => p.1 < p.2), Cterm p.1 p.2) =
          ∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
          rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hlt⟩
        · intro p₁ _ p₂ _ h_eq
          rcases Prod.mk.inj h_eq with ⟨h1, h2⟩
          exact Prod.ext h2 h1
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqP, hlt⟩
          rcases Finset.mem_product.mp hqP with ⟨hq1, hq2⟩
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hlt⟩, rfl⟩
        · intro p _
          exact hC_symm p.2 p.1
      rw [hswap, two_mul]
    rw [hdiag_eq, hoff_eq]
  -- Bound the diagonal sum `∑ h ∈ Hset, Cterm h h ≤ N ^ 2`.
  have h_diag_le : (∑ h ∈ Hset, Cterm h h) ≤ (N : ℝ) ^ 2 := by
    have h_each : ∀ h ∈ Hset, Cterm h h ≤ (N : ℝ) := by
      intro h hh
      have hh' := Finset.mem_Icc.mp hh
      dsimp [Cterm]
      have h_zero : ∀ n ∈ J, n + h ∉ I →
          (∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h) x)).re ∂μ) = 0 := by
        intro n _ hnot
        simp [Ft, hnot]
      rw [← Finset.sum_filter_add_sum_filter_not J (fun n => n + h ∈ I)]
      have h_not_sum : (∑ x_1 ∈ J.filter (fun n => ¬n + h ∈ I),
          ∫ x, (Ft (x_1 + h) x * starRingEnd ℂ (Ft (x_1 + h) x)).re ∂μ) = 0 := by
        refine Finset.sum_eq_zero (fun n hn => ?_)
        rcases Finset.mem_filter.mp hn with ⟨hnJ, hnot⟩
        exact h_zero n hnJ hnot
      rw [h_not_sum, add_zero]
      have h_le_one : ∀ n ∈ J.filter (fun n => n + h ∈ I),
          (∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h) x)).re ∂μ) ≤ 1 := by
        intro n _
        have hpt : ∀ x : X, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h) x)).re ≤ (1 : ℝ) := by
          intro x
          rw [← complex_norm_sq_eq_re]
          have hb := hFtb (n + h) x
          nlinarith [norm_nonneg (Ft (n + h) x)]
        calc (∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h) x)).re ∂μ)
            ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono (hint_pair_re (n + h) (n + h))
              (integrable_const (1 : ℝ)) hpt
          _ = 1 := by simp
      have h_card_filt : (J.filter (fun n => n + h ∈ I)).card = I.card := by
        symm
        refine Finset.card_bij (fun m _ => m - h) ?_ ?_ ?_
        · intro m hm
          have hm' := hI.1 m hm
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          simpa using hm
        · intro m₁ _ m₂ _ h_eq
          omega
        · intro n hn
          rcases Finset.mem_filter.mp hn with ⟨_, hnI⟩
          exact ⟨n + h, hnI, by omega⟩
      calc (∑ n ∈ J.filter (fun n => n + h ∈ I),
              ∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h) x)).re ∂μ)
          ≤ ∑ _n ∈ J.filter (fun n => n + h ∈ I), (1 : ℝ) := Finset.sum_le_sum h_le_one
        _ = ((J.filter (fun n => n + h ∈ I)).card : ℝ) := by simp
        _ = (I.card : ℝ) := by rw [h_card_filt]
        _ ≤ (N : ℝ) := by exact_mod_cast hIcard
    calc (∑ h ∈ Hset, Cterm h h)
        ≤ ∑ _h ∈ Hset, (N : ℝ) := Finset.sum_le_sum h_each
      _ = (Hset.card : ℝ) * (N : ℝ) := by simp [Finset.sum_const]
      _ = (N : ℝ) ^ 2 := by rw [hHcard]; ring
  -- Bound the off-diagonal sum over `p.2 < p.1`.
  let Bd : ℤ → ℝ := fun d =>
    (N : ℝ) * ‖(N : ℂ)⁻¹ *
      ∑ m ∈ I.filter (fun m => m + d ∈ I),
        ∫ x, F (m + d) x * starRingEnd ℂ (F m x) ∂μ‖
  have hBd_nn : ∀ d : ℤ, 0 ≤ Bd d := fun d => by positivity
  have h_off_term : ∀ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2 ≤ Bd (p.1 - p.2) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
    rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
    have hp1' := Finset.mem_Icc.mp hp1
    have hp2' := Finset.mem_Icc.mp hp2
    set h := p.1
    set h' := p.2
    set d := h - h'
    have hC_eq : Cterm h h' =
        ∑ m ∈ I.filter (fun m => m + d ∈ I),
          ∫ x, (F (m + d) x * starRingEnd ℂ (F m x)).re ∂μ := by
      dsimp [Cterm]
      rw [← Finset.sum_filter_add_sum_filter_not J (fun n => n + h ∈ I ∧ n + h' ∈ I)]
      have h_rest : (∑ n ∈ J.filter (fun n => ¬(n + h ∈ I ∧ n + h' ∈ I)),
          ∫ x, (Ft (n + h) x * starRingEnd ℂ (Ft (n + h') x)).re ∂μ) = 0 := by
        refine Finset.sum_eq_zero (fun n hn => ?_)
        rcases Finset.mem_filter.mp hn with ⟨_, hnot⟩
        by_cases h1 : n + h ∈ I
        · have h2 : n + h' ∉ I := fun h2 => hnot ⟨h1, h2⟩
          simp [Ft, h2]
        · simp [Ft, h1]
      rw [h_rest, add_zero]
      symm
      refine Finset.sum_bij (fun m _ => m - h') ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hmdI⟩
        have hm' := hI.1 m hmI
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · have heq : m - h' + h = m + d := by omega
          rwa [heq]
        · simpa using hmI
      · intro m₁ _ m₂ _ h_eq
        omega
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨_, hn1, hn2⟩
        refine ⟨n + h', Finset.mem_filter.mpr ⟨hn2, ?_⟩, by omega⟩
        have heq : n + h' + d = n + h := by omega
        rwa [heq]
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hmdI⟩
        have heq1 : m - h' + h = m + d := by omega
        have heq2 : m - h' + h' = m := by omega
        rw [heq1, heq2]
        simp [Ft, hmI, hmdI]
    rw [hC_eq]
    have h_re_pull :
        (∑ m ∈ I.filter (fun m => m + d ∈ I),
          ∫ x, (F (m + d) x * starRingEnd ℂ (F m x)).re ∂μ) =
        (∑ m ∈ I.filter (fun m => m + d ∈ I),
          ∫ x, F (m + d) x * starRingEnd ℂ (F m x) ∂μ).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun m _ => (integral_re_eq (hint_F_c (m + d) m)).symm)
    rw [h_re_pull]
    calc (∑ m ∈ I.filter (fun m => m + d ∈ I),
            ∫ x, F (m + d) x * starRingEnd ℂ (F m x) ∂μ).re
        ≤ ‖∑ m ∈ I.filter (fun m => m + d ∈ I),
            ∫ x, F (m + d) x * starRingEnd ℂ (F m x) ∂μ‖ := Complex.re_le_norm _
      _ = Bd d := by
          dsimp [Bd]
          rw [norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc,
            mul_inv_cancel₀ hN_ne, one_mul]
  have h_off_le : (∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2) ≤
      (N : ℝ) * ∑ d ∈ Dset, Bd d := by
    let e : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 - p.2, p.2)
    have he_inj : Set.InjOn e (P.filter (fun p => p.2 < p.1) : Set (ℤ × ℤ)) := by
      intro p₁ _ p₂ _ h_eq
      rcases Prod.mk.inj h_eq with ⟨h1, h2⟩
      exact Prod.ext (by omega) h2
    have he_sub : (P.filter (fun p => p.2 < p.1)).image e ⊆ Dset ×ˢ Hset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
      rcases Finset.mem_product.mp hpP with ⟨hp1, hp2⟩
      have hp1' := Finset.mem_Icc.mp hp1
      have hp2' := Finset.mem_Icc.mp hp2
      change (p.1 - p.2, p.2) ∈ Dset ×ˢ Hset
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp2⟩
    calc (∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2)
        ≤ ∑ p ∈ P.filter (fun p => p.2 < p.1), Bd (p.1 - p.2) :=
          Finset.sum_le_sum h_off_term
      _ = ∑ p ∈ P.filter (fun p => p.2 < p.1), Bd (e p).1 := rfl
      _ = ∑ q ∈ (P.filter (fun p => p.2 < p.1)).image e, Bd q.1 :=
          (Finset.sum_image (f := fun q : ℤ × ℤ => Bd q.1) he_inj).symm
      _ ≤ ∑ q ∈ Dset ×ˢ Hset, Bd q.1 :=
          Finset.sum_le_sum_of_subset_of_nonneg he_sub (fun q _ _ => hBd_nn q.1)
      _ = ∑ d ∈ Dset, ∑ _h' ∈ Hset, Bd d :=
          Finset.sum_product (s := Dset) (t := Hset) (f := fun q => Bd q.1)
      _ = ∑ d ∈ Dset, (Hset.card : ℝ) * Bd d := by
          simp [Finset.sum_const]
      _ = (N : ℝ) * ∑ d ∈ Dset, Bd d := by
          rw [hHcard, ← Finset.mul_sum]
  -- Combine diagonal and off-diagonal bounds.
  calc (∫ x, ‖intervalAvg N I (fun n => F n x)‖ ^ 2 ∂μ)
      ≤ (2 / (N : ℝ) ^ 3) * ∑ h ∈ Hset, ∑ h' ∈ Hset, Cterm h h' := h_int_bound
    _ = (2 / (N : ℝ) ^ 3) *
          ((∑ h ∈ Hset, Cterm h h) +
            2 * ∑ p ∈ P.filter (fun p => p.2 < p.1), Cterm p.1 p.2) := by
        rw [h_split]
    _ ≤ (2 / (N : ℝ) ^ 3) * ((N : ℝ) ^ 2 + 2 * ((N : ℝ) * ∑ d ∈ Dset, Bd d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add h_diag_le (mul_le_mul_of_nonneg_left h_off_le zero_le_two)
    _ = 2 / (N : ℝ) +
          (4 / (N : ℝ)) *
            ∑ h ∈ Dset,
              ‖(N : ℂ)⁻¹ *
                ∑ n ∈ I.filter (fun n => n + h ∈ I),
                  ∫ x, F (n + h) x * starRingEnd ℂ (F n x) ∂μ‖ := by
        dsimp [Bd]
        rw [← Finset.mul_sum]
        field_simp [hN_ne]
        ring

/-! ## Part (b): Linear finite-scale box-seminorm bound (`B_L = 2^{2^L - L - 1}`) -/

/-- Multiplicative finite difference `(Δ_{T^v}^u f)(x) = f(x) * conj(f(T^{u v} x))`. -/
private def diffOp {X : Type*} {r : ℕ} (act : (Fin r → ℤ) → X → X)
    (v : Fin r → ℤ) (u : ℤ) (f : X → ℂ) (x : X) : ℂ :=
  f x * starRingEnd ℂ (f (act (u • v) x))

/-- Shifted weight sequence `w_u(k) = 1_{[1, N]}(k + u) w(k) conj(w(k + u))`. -/
private def shiftWeight (N : ℕ) (w : ℕ → ℂ) (u : ℤ) (k : ℕ) : ℂ :=
  if (1 : ℤ) ≤ (k : ℤ) + u ∧ (k : ℤ) + u ≤ (N : ℤ) then
    w k * starRingEnd ℂ (w ((k : ℤ) + u).toNat)
  else 0

private lemma measurable_diffOp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ) (u : ℤ) {f : X → ℂ} (hf : Measurable f) :
    Measurable (diffOp T.act v u f) :=
  hf.mul (Complex.continuous_conj.measurable.comp (hf.comp (T.mp (u • v)).measurable))

private lemma norm_diffOp_le_one
    {X : Type*} {r : ℕ} (act : (Fin r → ℤ) → X → X)
    (v : Fin r → ℤ) (u : ℤ) {f : X → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖diffOp act v u f x‖ ≤ 1 := by
  dsimp [diffOp]
  rw [norm_mul, RCLike.norm_conj]
  calc ‖f x‖ * ‖f (act (u • v) x)‖ ≤ 1 * 1 :=
      mul_le_mul (hf x) (hf (act (u • v) x)) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma norm_shiftWeight_le_one
    (N : ℕ) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1) (u : ℤ) (k : ℕ) :
    ‖shiftWeight N w u k‖ ≤ 1 := by
  dsimp [shiftWeight]
  split_ifs
  · rw [norm_mul, RCLike.norm_conj]
    calc ‖w k‖ * ‖w ((k : ℤ) + u).toNat‖ ≤ 1 * 1 :=
        mul_le_mul (hw k) (hw _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · simp

private lemma conjPow_mul_conj (m : ℕ) (z₁ z₂ : ℂ) :
    conjPow m (z₁ * starRingEnd ℂ z₂) = conjPow m z₁ * conjPow (m + 1) z₂ := by
  unfold conjPow
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp [hm, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hm1, map_mul]

/-- `boxProd` for `L = 1` equals `diffOp` along `R 0`. -/
private lemma boxProd_one
    {X : Type*} {r : ℕ} (T : (Fin r → ℤ) → X → X) (hT0 : ∀ x, T 0 x = x)
    (R : Fin 1 → Fin r → ℤ) (u : Fin 1 → ℤ) (f : X → ℂ) (x : X) :
    boxProd T R u f x = diffOp T (R 0) (u 0) f x := by
  unfold boxProd diffOp
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun ε => ε 0
      left_inv := fun _ => rfl
      right_inv := fun ε => funext (fun i => by rw [Fin.eq_zero i]) }
  rw [← Equiv.prod_comp e]
  rw [Fintype.prod_bool]
  have hcard_false : boolCard (fun _ : Fin 1 => false) = 0 := by decide
  have hcard_true : boolCard (fun _ : Fin 1 => true) = 1 := by decide
  rw [mul_comm]
  simp [e, hcard_false, hcard_true, conjPow, hT0]

/-- Inductive identity relating `(m + 1)`-dimensional `boxProd` of `diffOp` to `(m + 2)`-dimensional
`boxProd` via `τ = Equiv.swap 0 (Fin.last (m + 1))`. -/
private lemma boxProd_succ_diffOp
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r m : ℕ}
    (T : ZrAction r X μ)
    (dir : Fin (m + 2) → Fin r → ℤ)
    (u_outer : ℤ) (u' : Fin (m + 1) → ℤ) (f : X → ℂ) (x : X) :
    let dir' : Fin (m + 1) → Fin r → ℤ := fun i => dir i.castSucc - dir (Fin.last (m + 1))
    let R' : Fin (m + 1) → Fin r → ℤ := fun i => if i.val = 0 then dir' 0 else dir' 0 - dir' i
    let R : Fin (m + 2) → Fin r → ℤ := fun a => if a.val = 0 then dir 0 else dir 0 - dir a
    let τ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap 0 (Fin.last (m + 1))
    let U : Fin (m + 2) → ℤ := fun a => Fin.snoc (α := fun _ => ℤ) u' u_outer (τ a)
    boxProd T.act R' u' (diffOp T.act (dir 0) u_outer f) x = boxProd T.act R U f x := by
  intro dir' R' R τ U
  have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hR_map : ∀ i : Fin (m + 1), R (τ i.castSucc) = R' i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hcast : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
      rw [hcast]
      have hτ0 : τ 0 = Fin.last (m + 1) := Equiv.swap_apply_left 0 (Fin.last (m + 1))
      rw [hτ0]
      have hlast_ne : (Fin.last (m + 1)).val ≠ 0 := by simp
      simp [R, R', dir']
    · have hi_val : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hcast_ne0 : i.castSucc ≠ 0 := fun h => hi_val (congrArg Fin.val h)
      have hcast_ne_last : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
      have hτi : τ i.castSucc = i.castSucc :=
        Equiv.swap_apply_of_ne_of_ne hcast_ne0 hcast_ne_last
      rw [hτi]
      dsimp [R, R', dir']
      simp only [hi_val, ↓reduceIte]
      abel
  have hU_map : ∀ i : Fin (m + 1), U (τ i.castSucc) = u' i := by
    intro i
    dsimp [U]
    rw [Equiv.swap_apply_self, Fin.snoc_castSucc]
  have hU0 : U 0 = u_outer := by
    dsimp [U, τ]
    rw [Equiv.swap_apply_left, Fin.snoc_last]
  have hR0 : R 0 = dir 0 := rfl
  -- Expand LHS `boxProd` using `conjPow_mul_conj` and split into `b = false` and `b = true`.
  unfold boxProd
  have hlhs : (∏ ε' : Fin (m + 1) → Bool,
      conjPow (boolCard ε')
        (diffOp T.act (dir 0) u_outer f
          (T.act (∑ i : Fin (m + 1), if ε' i then u' i • R' i else 0) x))) =
      (∏ ε' : Fin (m + 1) → Bool,
        conjPow (boolCard ε')
          (f (T.act (∑ i : Fin (m + 1), if ε' i then u' i • R' i else 0) x))) *
      (∏ ε' : Fin (m + 1) → Bool,
        conjPow (boolCard ε' + 1)
          (f (T.act (u_outer • R 0 + ∑ i : Fin (m + 1), if ε' i then u' i • R' i else 0) x))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun ε' _ => ?_)
    dsimp [diffOp]
    rw [conjPow_mul_conj, ← T.act_add, hR0]
  rw [hlhs]
  -- Bijection `(Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 2) → Bool)` given by
  -- `(b, ε') ↦ fun a => Fin.snoc ε' b (τ a)`.
  let e : (Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 2) → Bool) :=
    { toFun := fun p a => Fin.snoc (α := fun _ => Bool) p.2 p.1 (τ a)
      invFun := fun ε => (ε 0, fun i => ε (τ i.castSucc))
      left_inv := fun ⟨b, ε'⟩ => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · change Fin.snoc (α := fun _ => Bool) ε' b (τ 0) = b
          dsimp [τ]
          rw [Equiv.swap_apply_left, Fin.snoc_last]
        · change Fin.snoc (α := fun _ => Bool) ε' b (τ (τ i.castSucc)) = ε' i
          rw [Equiv.swap_apply_self, Fin.snoc_castSucc]
      right_inv := fun ε => funext fun a => by
        change Fin.snoc (α := fun _ => Bool) (fun i => ε (τ i.castSucc)) (ε 0) (τ a) = ε a
        have ha : τ a = Fin.last (m + 1) ∨ ∃ i : Fin (m + 1), τ a = i.castSucc :=
          Fin.lastCases
            (motive := fun y => y = Fin.last (m + 1) ∨ ∃ i : Fin (m + 1), y = i.castSucc)
            (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) (τ a)
        rcases ha with hlast | ⟨i, hi⟩
        · rw [hlast, Fin.snoc_last]
          have ha0 : a = 0 := by
            have := congrArg τ hlast
            simpa [τ] using this
          rw [ha0]
        · rw [hi, Fin.snoc_castSucc]
          have ha_eq : τ i.castSucc = a := by
            have := congrArg τ hi
            simpa [τ] using this.symm
          rw [ha_eq] }
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  have hsum_eq : ∀ (b : Bool) (ε' : Fin (m + 1) → Bool),
      (∑ a : Fin (m + 2), if e (b, ε') a then U a • R a else 0) =
        (if b then u_outer • R 0 else 0) +
          ∑ i : Fin (m + 1), if ε' i then u' i • R' i else 0 := by
    intro b ε'
    rw [← Equiv.sum_comp τ.symm]
    rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · have hτsymm_last : τ.symm (Fin.last (m + 1)) = 0 := by
        dsimp [τ]
        exact Equiv.swap_apply_right 0 (Fin.last (m + 1))
      have he0 : e (b, ε') 0 = b := by
        dsimp [e, τ]
        rw [Equiv.swap_apply_left, Fin.snoc_last]
      rw [hτsymm_last, he0, hU0]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hτsymm_i : τ.symm i.castSucc = τ i.castSucc := rfl
      have hei : e (b, ε') (τ i.castSucc) = ε' i := by
        dsimp [e]
        rw [Equiv.swap_apply_self, Fin.snoc_castSucc]
      rw [hτsymm_i, hei, hU_map i, hR_map i]
  have hcard_eq : ∀ (b : Bool) (ε' : Fin (m + 1) → Bool),
      boolCard (e (b, ε')) = boolCard ε' + (if b then 1 else 0) := by
    intro b ε'
    have hbc : ∀ {n : ℕ} (δ : Fin n → Bool),
        boolCard δ = ∑ x : Fin n, if δ x then 1 else 0 := by
      intro n δ
      unfold boolCard
      rw [Finset.card_filter]
    rw [hbc (e (b, ε')), hbc ε']
    rw [← Equiv.sum_comp τ.symm, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hei : e (b, ε') (τ.symm i.castSucc) = ε' i := by
        change Fin.snoc (α := fun _ => Bool) ε' b (τ (τ i.castSucc)) = ε' i
        rw [Equiv.swap_apply_self, Fin.snoc_castSucc]
      rw [hei]
    · have h0 : τ.symm (Fin.last (m + 1)) = 0 := Equiv.swap_apply_right 0 (Fin.last (m + 1))
      have he0 : e (b, ε') 0 = b := by
        dsimp [e, τ]
        rw [Equiv.swap_apply_left, Fin.snoc_last]
      rw [h0, he0]
  congr 1
  · refine Finset.prod_congr rfl (fun ε' _ => ?_)
    have hc := hcard_eq true ε'
    have hs := hsum_eq true ε'
    simp only [↓reduceIte] at hc hs
    exact (congrArg₂ (fun k v => conjPow k (f (T.act v x))) hc hs).symm
  · refine Finset.prod_congr rfl (fun ε' _ => ?_)
    have hc := hcard_eq false ε'
    have hs := hsum_eq false ε'
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add] at hc hs
    exact (congrArg₂ (fun k v => conjPow k (f (T.act v x))) hc hs).symm

/-- Iterated Cauchy–Schwarz power inequality for dyadic exponents `2 ^ k`. -/
private lemma pow_two_pow_sum_le
    {α : Type*} (S : Finset α) {f : α → ℝ} (hf : ∀ a ∈ S, 0 ≤ f a) (k : ℕ) :
    (∑ a ∈ S, f a) ^ (2 ^ k) ≤ (S.card : ℝ) ^ (2 ^ k - 1) * ∑ a ∈ S, (f a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum_nn : 0 ≤ ∑ a ∈ S, f a := Finset.sum_nonneg hf
    have hpow_nn : 0 ≤ (∑ a ∈ S, f a) ^ (2 ^ k) := pow_nonneg hsum_nn _
    have h1 : ((∑ a ∈ S, f a) ^ (2 ^ k)) ^ 2 ≤
        ((S.card : ℝ) ^ (2 ^ k - 1) * ∑ a ∈ S, (f a) ^ (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ hpow_nn ih 2
    have h2 : (∑ a ∈ S, (f a) ^ (2 ^ k)) ^ 2 ≤
        (S.card : ℝ) * ∑ a ∈ S, ((f a) ^ (2 ^ k)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp1 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    have hexp2 : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    rw [hexp1, pow_mul]
    calc ((∑ a ∈ S, f a) ^ (2 ^ k)) ^ 2
        ≤ ((S.card : ℝ) ^ (2 ^ k - 1) * ∑ a ∈ S, (f a) ^ (2 ^ k)) ^ 2 := h1
      _ = (S.card : ℝ) ^ (2 * (2 ^ k - 1)) * (∑ a ∈ S, (f a) ^ (2 ^ k)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ (S.card : ℝ) ^ (2 * (2 ^ k - 1)) *
            ((S.card : ℝ) * ∑ a ∈ S, ((f a) ^ (2 ^ k)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (S.card : ℝ) ^ (2 ^ (k + 1) - 1) * ∑ a ∈ S, (f a) ^ (2 ^ k * 2) := by
          rw [← mul_assoc, ← pow_succ, hexp2]
          congr 1
          exact Finset.sum_congr rfl (fun a _ => (pow_mul (f a) (2 ^ k) 2).symm)

/-- Cauchy–Schwarz `(∫ f dμ)^2 ≤ ∫ f^2 dμ` for bounded measurable real functions on a
probability space. -/
private lemma sq_integral_le_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  set c : ℝ := ∫ x, f x ∂μ
  have hf : Integrable f μ := integrable_real_of_bounded hfm hfb
  have hf2 : Integrable (fun x => (f x) ^ 2) μ := by
    refine integrable_real_of_bounded (hfm.pow_const 2) (C := max C 0 ^ 2) (fun x => ?_)
    have h1 : |f x| ≤ max C 0 := (Real.norm_eq_abs (f x) ▸ hfb x).trans (le_max_left C 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsub : Integrable (fun x => (f x) ^ 2 - 2 * c * f x) μ :=
    hf2.sub (hf.const_mul (2 * c))
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f x - c))
  have hexp : (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, (f x) ^ 2 ∂μ) - c ^ 2 := by
    have hfun : (fun x => (f x - c) ^ 2) = fun x => ((f x) ^ 2 - 2 * c * f x) + c ^ 2 := by
      ext x; ring
    rw [hfun, integral_add hsub (integrable_const (c ^ 2)),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul]
    simp
    ring
  linarith

/-- Measurability of `x ↦ weightedAvg N w (fun n => ∏ a, g a (T.act (n • dir a) x))`. -/
private lemma measurable_weightedAvg_prod
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {r k : ℕ}
    (T : ZrAction r X μ) (dir : Fin k → Fin r → ℤ)
    {g : Fin k → X → ℂ} (hgm : ∀ a, Measurable (g a)) (N : ℕ) (w : ℕ → ℂ) :
    Measurable (fun x => weightedAvg N w (fun n => ∏ a : Fin k, g a (T.act (n • dir a) x))) := by
  unfold weightedAvg
  refine measurable_const.mul (Finset.measurable_sum _ (fun n _ => ?_))
  refine measurable_const.mul (Finset.measurable_prod _ (fun a _ => ?_))
  exact (hgm a).comp (T.mp (n • dir a)).measurable

/-- Uniform `1`-bound on `weightedAvg N w (fun n => ∏ a, g a (T.act (n • dir a) x))` for `N ≥ 1`. -/
private lemma norm_weightedAvg_prod_le_one
    {X : Type*} {r k : ℕ} (act : (Fin r → ℤ) → X → X) (dir : Fin k → Fin r → ℤ)
    {g : Fin k → X → ℂ} (hgb : ∀ a x, ‖g a x‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1) (x : X) :
    ‖weightedAvg N w (fun n => ∏ a : Fin k, g a (act (n • dir a) x))‖ ≤ 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  unfold weightedAvg
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    rw [Int.card_Icc]; omega
  have hterm : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ‖w n.toNat * ∏ a : Fin k, g a (act (n • dir a) x)‖ ≤ 1 := by
    intro n _
    rw [norm_mul, norm_prod]
    have hprod : (∏ a : Fin k, ‖g a (act (n • dir a) x)‖) ≤ 1 :=
      prod_real_le_one Finset.univ (fun a _ => norm_nonneg _) (fun a _ => hgb a _)
    calc ‖w n.toNat‖ * (∏ a : Fin k, ‖g a (act (n • dir a) x)‖)
        ≤ 1 * 1 := mul_le_mul (hw n.toNat) hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
          zero_le_one
      _ = 1 := one_mul 1
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w n.toNat * ∏ a : Fin k, g a (act (n • dir a) x)‖
      ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖w n.toNat * ∏ a : Fin k, g a (act (n • dir a) x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp [hcard]
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hN_pos)

/-- Common `L^2`-expansion step eliminating `Fin.last m` for `m : ℕ` (`L = m + 1`). -/
private lemma linbox_expand_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r m : ℕ} (T : ZrAction r X μ)
    (dir : Fin (m + 1) → Fin r → ℤ)
    (g : Fin (m + 1) → X → ℂ) (hgm : ∀ a, Measurable (g a)) (hgb : ∀ a x, ‖g a x‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ∫ x, ‖weightedAvg N w (fun n => ∏ a : Fin (m + 1), g a (T.act (n • dir a) x))‖ ^ 2 ∂μ
      = (N : ℝ)⁻¹ *
          ∑ u ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ∫ y, (diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
              weightedAvg N (shiftWeight N w u)
                (fun n => ∏ i : Fin m,
                  diffOp T.act (dir i.castSucc) u (g i.castSucc)
                    (T.act (n • (dir i.castSucc - dir (Fin.last m))) y))).re ∂μ := by
  let Hset : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
  let Uset : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  let term : ℤ → X → ℂ := fun n x => w n.toNat * ∏ a : Fin (m + 1), g a (T.act (n • dir a) x)
  have hterm_m : ∀ n, Measurable (term n) := by
    intro n
    exact measurable_const.mul
      (Finset.measurable_prod _ (fun a _ => (hgm a).comp (T.mp (n • dir a)).measurable))
  have hterm_b : ∀ n x, ‖term n x‖ ≤ 1 := by
    intro n x
    dsimp [term]
    rw [norm_mul, norm_prod]
    calc ‖w n.toNat‖ * ∏ a : Fin (m + 1), ‖g a (T.act (n • dir a) x)‖
        ≤ 1 * 1 := mul_le_mul (hw _)
          (prod_real_le_one Finset.univ (fun _ _ => norm_nonneg _) (fun a _ => hgb a _))
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
      _ = 1 := one_mul 1
  have hint_pair : ∀ n n' : ℤ,
      Integrable (fun x => (term n x * starRingEnd ℂ (term n' x)).re) μ := by
    intro n n'
    refine Complex.reCLM.integrable_comp ?_
    refine integrable_complex_of_bounded
      ((hterm_m n).mul (Complex.continuous_conj.measurable.comp (hterm_m n'))) (C := 1) (fun x => ?_)
    rw [norm_mul, RCLike.norm_conj]
    calc ‖term n x‖ * ‖term n' x‖ ≤ 1 * 1 :=
        mul_le_mul (hterm_b n x) (hterm_b n' x) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Step 1: Expand `‖weightedAvg ...‖ ^ 2` pointwise and pull sums outside integral.
  have hpt : ∀ x : X,
      ‖weightedAvg N w (fun n => ∏ a : Fin (m + 1), g a (T.act (n • dir a) x))‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ n ∈ Hset, ∑ n' ∈ Hset, (term n x * starRingEnd ℂ (term n' x)).re := by
    intro x
    unfold weightedAvg
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast, ← inv_pow]
    congr 1
    rw [complex_norm_sq_eq_re]
    simp only [term, Hset, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  simp_rw [hpt]
  rw [integral_const_mul,
    integral_finsetSum Hset (fun n _ => integrable_finsetSum Hset (fun n' _ => hint_pair n n'))]
  have hsum1 : (∑ n ∈ Hset, ∫ x, ∑ n' ∈ Hset, (term n x * starRingEnd ℂ (term n' x)).re ∂μ) =
      ∑ n ∈ Hset, ∑ n' ∈ Hset, ∫ x, (term n x * starRingEnd ℂ (term n' x)).re ∂μ :=
    Finset.sum_congr rfl (fun n _ => integral_finsetSum Hset (fun n' _ => hint_pair n n'))
  rw [hsum1]
  -- Step 2: For each `(n, n')`, shift `x` by `n • dir (Fin.last m)` using `integral_act_eq`.
  let shiftedIntegrand : ℤ → ℤ → X → ℝ := fun n u y =>
    ((w n.toNat * starRingEnd ℂ (w (n + u).toNat)) *
      diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
      ∏ i : Fin m, diffOp T.act (dir i.castSucc) u (g i.castSucc)
        (T.act (n • (dir i.castSucc - dir (Fin.last m))) y)).re
  have hshift_pair : ∀ (n n' : ℤ),
      (∫ x, (term n x * starRingEnd ℂ (term n' x)).re ∂μ) =
        ∫ y, shiftedIntegrand n (n' - n) y ∂μ := by
    intro n n'
    rw [← integral_act_eq T (n • dir (Fin.last m)) (fun y => shiftedIntegrand n (n' - n) y)]
    congr 1
    ext x
    dsimp [term, shiftedIntegrand, diffOp]
    congr 1
    have hprod_conj : starRingEnd ℂ (∏ a : Fin (m + 1), g a (T.act (n' • dir a) x)) =
        ∏ a : Fin (m + 1), starRingEnd ℂ (g a (T.act (n' • dir a) x)) := map_prod _ _ _
    rw [map_mul, hprod_conj]
    have hrearrange :
        (w n.toNat * ∏ a : Fin (m + 1), g a (T.act (n • dir a) x)) *
          (starRingEnd ℂ (w n'.toNat) *
            ∏ a : Fin (m + 1), starRingEnd ℂ (g a (T.act (n' • dir a) x))) =
        (w n.toNat * starRingEnd ℂ (w n'.toNat)) *
          ∏ a : Fin (m + 1),
            (g a (T.act (n • dir a) x) * starRingEnd ℂ (g a (T.act (n' • dir a) x))) := by
      rw [Finset.prod_mul_distrib]
      ring
    rw [hrearrange]
    have hn' : n + (n' - n) = n' := by omega
    rw [hn']
    rw [Fin.prod_univ_castSucc]
    have hact_i : ∀ a : Fin (m + 1),
        T.act (n • (dir a - dir (Fin.last m))) (T.act (n • dir (Fin.last m)) x) =
          T.act (n • dir a) x := by
      intro a
      rw [← T.act_add]
      have hv : n • (dir a - dir (Fin.last m)) + n • dir (Fin.last m) = n • dir a := by
        rw [← smul_add, sub_add_cancel]
      rw [hv]
    have hact_u : ∀ a : Fin (m + 1),
        T.act ((n' - n) • dir a) (T.act (n • dir a) x) = T.act (n' • dir a) x := by
      intro a
      rw [← T.act_add, ← add_smul]
      have hsub : n' - n + n = n' := by omega
      rw [hsub]
    have hprod_eq :
        (∏ i : Fin m,
          g i.castSucc (T.act (n • dir i.castSucc) x) *
            starRingEnd ℂ (g i.castSucc (T.act (n' • dir i.castSucc) x))) =
        ∏ i : Fin m,
          g i.castSucc (T.act (n • (dir i.castSucc - dir (Fin.last m)))
            (T.act (n • dir (Fin.last m)) x)) *
            starRingEnd ℂ (g i.castSucc (T.act ((n' - n) • dir i.castSucc)
              (T.act (n • (dir i.castSucc - dir (Fin.last m)))
                (T.act (n • dir (Fin.last m)) x)))) := by
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hact_i i.castSucc, hact_u i.castSucc]
    rw [hprod_eq, hact_u (Fin.last m)]
    ring
  have hsum2 : (∑ n ∈ Hset, ∑ n' ∈ Hset, ∫ x, (term n x * starRingEnd ℂ (term n' x)).re ∂μ) =
      ∑ n ∈ Hset, ∑ n' ∈ Hset, ∫ y, shiftedIntegrand n (n' - n) y ∂μ :=
    Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun n' _ => hshift_pair n n'))
  rw [hsum2]
  -- Step 3: Reindex `(n, n') ∈ Hset ×ˢ Hset` by `(u, n)` with `u = n' - n ∈ Uset` and `n ∈ Hset`.
  let fullTerm : ℤ → ℤ → X → ℂ := fun u n y =>
    diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
      (shiftWeight N w u n.toNat *
        ∏ i : Fin m, diffOp T.act (dir i.castSucc) u (g i.castSucc)
          (T.act (n • (dir i.castSucc - dir (Fin.last m))) y))
  have hint_full_re : ∀ u n : ℤ, Integrable (fun y => (fullTerm u n y).re) μ := by
    intro u n
    refine Complex.reCLM.integrable_comp ?_
    refine integrable_complex_of_bounded ?_ (C := 1) ?_
    · refine (measurable_diffOp T _ u (hgm _)).mul (measurable_const.mul ?_)
      refine Finset.measurable_prod _ (fun i _ => ?_)
      exact (measurable_diffOp T _ u (hgm _)).comp (T.mp _).measurable
    · intro y
      rw [norm_mul, norm_mul, norm_prod]
      have h1 := norm_diffOp_le_one T.act (dir (Fin.last m)) u (hgb (Fin.last m)) y
      have h2 := norm_shiftWeight_le_one N hw u n.toNat
      have h3 : (∏ i : Fin m, ‖diffOp T.act (dir i.castSucc) u (g i.castSucc)
          (T.act (n • (dir i.castSucc - dir (Fin.last m))) y)‖) ≤ 1 :=
        prod_real_le_one Finset.univ (fun _ _ => norm_nonneg _)
          (fun i _ => norm_diffOp_le_one T.act _ u (hgb i.castSucc) _)
      have h23 : ‖shiftWeight N w u n.toNat‖ *
          (∏ i : Fin m, ‖diffOp T.act (dir i.castSucc) u (g i.castSucc)
            (T.act (n • (dir i.castSucc - dir (Fin.last m))) y)‖) ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul h2 h3
              (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
          _ = 1 := one_mul 1
      calc _ ≤ 1 * 1 := mul_le_mul h1 h23 (by positivity) zero_le_one
        _ = 1 := one_mul 1
  have hreindex :
      (∑ n ∈ Hset, ∑ n' ∈ Hset, ∫ y, shiftedIntegrand n (n' - n) y ∂μ) =
        ∑ u ∈ Uset, ∑ n ∈ Hset, ∫ y, (fullTerm u n y).re ∂μ := by
    rw [← Finset.sum_product', ← Finset.sum_product']
    have hfilt_eq :
        (∑ q ∈ Uset ×ˢ Hset, ∫ y, (fullTerm q.1 q.2 y).re ∂μ) =
          ∑ q ∈ (Uset ×ˢ Hset).filter (fun q => q.2 + q.1 ∈ Hset),
            ∫ y, (fullTerm q.1 q.2 y).re ∂μ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Uset ×ˢ Hset) (fun q => q.2 + q.1 ∈ Hset)]
      have hzero : (∑ q ∈ (Uset ×ˢ Hset).filter (fun q => ¬q.2 + q.1 ∈ Hset),
          ∫ y, (fullTerm q.1 q.2 y).re ∂μ) = 0 := by
        refine Finset.sum_eq_zero (fun q hq => ?_)
        rcases Finset.mem_filter.mp hq with ⟨hqP, hnot⟩
        rcases Finset.mem_product.mp hqP with ⟨_, hq2⟩
        have hq2' := Finset.mem_Icc.mp hq2
        have hn_cast : (q.2.toNat : ℤ) = q.2 := Int.toNat_of_nonneg (by omega)
        have hsw0 : shiftWeight N w q.1 q.2.toNat = 0 := by
          dsimp [shiftWeight]
          rw [hn_cast]
          have hcond : ¬((1 : ℤ) ≤ q.2 + q.1 ∧ q.2 + q.1 ≤ (N : ℤ)) := by
            rwa [← Finset.mem_Icc]
          simp [hcond]
        simp [fullTerm, hsw0]
      rw [hzero, add_zero]
    rw [hfilt_eq]
    refine Finset.sum_bij (fun p _ => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hp1' := Finset.mem_Icc.mp hp1
      have hp2' := Finset.mem_Icc.mp hp2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hp1⟩, ?_⟩
      · rw [Finset.mem_Ioo]; omega
      · have heq : p.1 + (p.2 - p.1) = p.2 := by omega
        rwa [heq]
    · intro p₁ _ p₂ _ h_eq
      rcases Prod.mk.inj h_eq with ⟨h1, h2⟩
      exact Prod.ext h2 (by omega)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqP, hsum_in⟩
      rcases Finset.mem_product.mp hqP with ⟨_, hq2⟩
      exact ⟨(q.2, q.2 + q.1), Finset.mem_product.mpr ⟨hq2, hsum_in⟩,
        Prod.ext (by omega) rfl⟩
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hp1' := Finset.mem_Icc.mp hp1
      have hp2' := Finset.mem_Icc.mp hp2
      congr 1
      ext y
      dsimp [shiftedIntegrand, fullTerm, shiftWeight]
      have hn_cast : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
      have hsum_eq : p.1 + (p.2 - p.1) = p.2 := by omega
      rw [hn_cast, hsum_eq]
      simp only [hp2', and_self, ↓reduceIte]
      congr 1
      ring
  rw [hreindex]
  -- Step 4: Pull `∑ n ∈ Hset` back inside `∫ y` and factor `((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹`.
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpull_n : ∀ u ∈ Uset,
      (N : ℝ)⁻¹ * (∑ n ∈ Hset, ∫ y, (fullTerm u n y).re ∂μ) =
        ∫ y, (diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
          weightedAvg N (shiftWeight N w u)
            (fun n => ∏ i : Fin m,
              diffOp T.act (dir i.castSucc) u (g i.castSucc)
                (T.act (n • (dir i.castSucc - dir (Fin.last m))) y))).re ∂μ := by
    intro u _
    rw [← integral_finsetSum Hset (fun n _ => hint_full_re u n), ← integral_const_mul]
    congr 1
    ext y
    unfold weightedAvg
    have hmul_sum :
        diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
          ((N : ℂ)⁻¹ * ∑ n ∈ Hset, shiftWeight N w u n.toNat *
            ∏ i : Fin m, diffOp T.act (dir i.castSucc) u (g i.castSucc)
              (T.act (n • (dir i.castSucc - dir (Fin.last m))) y)) =
        (N : ℂ)⁻¹ * ∑ n ∈ Hset, fullTerm u n y := by
      rw [← mul_assoc,
        mul_comm (diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y) ((N : ℂ)⁻¹),
        mul_assoc]
      congr 1
      rw [Finset.mul_sum]
    change (N : ℝ)⁻¹ * (∑ n ∈ Hset, (fullTerm u n y).re) = _
    rw [← Complex.re_sum, hmul_sum]
    have hinv_cast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hinv_cast]
    have hre_mul (c : ℝ) (z : ℂ) : ((c : ℂ) * z).re = c * z.re := by simp [Complex.mul_re]
    exact (hre_mul (N : ℝ)⁻¹ _).symm
  calc ((N : ℝ) ^ 2)⁻¹ * ∑ u ∈ Uset, ∑ n ∈ Hset, ∫ y, (fullTerm u n y).re ∂μ
      = (N : ℝ)⁻¹ * ∑ u ∈ Uset, ((N : ℝ)⁻¹ * ∑ n ∈ Hset, ∫ y, (fullTerm u n y).re ∂μ) := by
        rw [← Finset.mul_sum, ← mul_assoc]
        congr 1
        field_simp [hN_ne]
    _ = (N : ℝ)⁻¹ * ∑ u ∈ Uset,
          ∫ y, (diffOp T.act (dir (Fin.last m)) u (g (Fin.last m)) y *
            weightedAvg N (shiftWeight N w u)
              (fun n => ∏ i : Fin m,
                diffOp T.act (dir i.castSucc) u (g i.castSucc)
                  (T.act (n • (dir i.castSucc - dir (Fin.last m))) y))).re ∂μ := by
        congr 1
        exact Finset.sum_congr rfl hpull_n

/-- Lemma 8(b): Linear finite-scale box-seminorm bound `(16)` with exact constant
`B_L = 2^{2^L - L - 1}`. -/
theorem lemma_8_b_linbox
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
  cases L with
  | zero => omega
  | succ m =>
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    let Uset : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
    have hUcard : Uset.card ≤ 2 * N := by
      dsimp [Uset]
      rw [Int.card_Ioo]
      omega
    induction m generalizing w with
    | zero =>
      -- Base case `L = 1` (`m = 0`): `2 ^ (1 - 1) = 1`, `2 ^ 1 - 1 - 1 = 0`.
      intro a0 R
      have hexp0 : 2 ^ (0 + 1 - 1) = 1 := rfl
      have hconst0 : ((2 : ℝ) ^ (2 ^ (0 + 1) - (0 + 1) - 1) / (N : ℝ) ^ (0 + 1)) = (N : ℝ)⁻¹ := by
        simp [one_div]
      rw [hexp0, pow_one, hconst0]
      rw [linbox_expand_sq T dir g hgm hgb N hN w hw]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha0 : a0 = 0 := rfl
      have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
      have hR0 : R 0 = dir 0 := by simp [R, ha0]
      -- Reindex RHS `piFinset` on `Fin 1` to `Uset`.
      have hrhs_eq :
          (∑ u ∈ Fintype.piFinset (fun _ : Fin 1 => Uset),
            ‖∫ x, boxProd T.act R u (g a0) x ∂μ‖) =
          ∑ u₀ ∈ Uset, ‖∫ x, diffOp T.act (dir 0) u₀ (g 0) x ∂μ‖ := by
        symm
        refine Finset.sum_bij (fun u₀ _ => fun _ : Fin 1 => u₀) ?_ ?_ ?_ ?_
        · intro u₀ hu₀
          rw [Fintype.mem_piFinset]
          intro _
          exact hu₀
        · intro u₁ _ u₂ _ h_eq
          exact congrFun h_eq 0
        · intro u hu
          rw [Fintype.mem_piFinset] at hu
          refine ⟨u 0, hu 0, ?_⟩
          ext i
          rw [Fin.eq_zero i]
        · intro u₀ _
          congr 2
          ext x
          rw [ha0, boxProd_one T.act T.act_zero R (fun _ => u₀) (g 0) x, hR0]
      rw [hrhs_eq]
      refine Finset.sum_le_sum (fun u₀ _ => ?_)
      rw [hlast0]
      set c : ℂ := weightedAvg N (shiftWeight N w u₀) (fun _ => (1 : ℂ))
      have hc_le : ‖c‖ ≤ 1 := by
        simpa [c] using norm_weightedAvg_prod_le_one (X := Unit) (r := 0) (k := 0)
          (fun _ x => x) Fin.elim0 (g := Fin.elim0) (fun a => Fin.elim0 a)
          hN (norm_shiftWeight_le_one N hw u₀) ()
      have hint_diff : Integrable (fun y => diffOp T.act (dir 0) u₀ (g 0) y) μ :=
        integrable_complex_of_bounded (measurable_diffOp T (dir 0) u₀ (hgm 0))
          (norm_diffOp_le_one T.act (dir 0) u₀ (hgb 0))
      have h_int_re :
          (∫ y, (diffOp T.act (dir 0) u₀ (g 0) y * c).re ∂μ) =
            ((∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ) * c).re := by
        rw [← integral_re_eq (hint_diff.mul_const c), integral_mul_const]
      have hrew :
          (∫ y, (diffOp T.act (dir 0) u₀ (g 0) y *
            weightedAvg N (shiftWeight N w u₀)
              (fun n => ∏ i : Fin 0,
                diffOp T.act (dir i.castSucc) u₀ (g i.castSucc)
                  (T.act (n • (dir i.castSucc - dir 0)) y))).re ∂μ) =
          ∫ y, (diffOp T.act (dir 0) u₀ (g 0) y * c).re ∂μ := rfl
      rw [hrew, h_int_re]
      calc ((∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ) * c).re
          ≤ ‖(∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ) * c‖ := Complex.re_le_norm _
        _ = ‖∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ‖ * ‖c‖ := norm_mul _ _
        _ ≤ ‖∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ‖ * 1 :=
            mul_le_mul_of_nonneg_left hc_le (norm_nonneg _)
        _ = ‖∫ y, diffOp T.act (dir 0) u₀ (g 0) y ∂μ‖ := mul_one _
    | succ m ih =>
      -- Inductive step from `L' = m + 1` to `L = m + 2`.
      intro a0 R
      simp only [Nat.add_sub_cancel]
      let dir' : Fin (m + 1) → Fin r → ℤ := fun i => dir i.castSucc - dir (Fin.last (m + 1))
      let g_u : ℤ → Fin (m + 1) → X → ℂ :=
        fun u i => diffOp T.act (dir i.castSucc) u (g i.castSucc)
      have hg_um : ∀ u i, Measurable (g_u u i) :=
        fun u i => measurable_diffOp T (dir i.castSucc) u (hgm i.castSucc)
      have hg_ub : ∀ u i x, ‖g_u u i x‖ ≤ 1 :=
        fun u i x => norm_diffOp_le_one T.act (dir i.castSucc) u (hgb i.castSucc) x
      let Bu : ℤ → X → ℂ := fun u y =>
        weightedAvg N (shiftWeight N w u)
          (fun n => ∏ i : Fin (m + 1), g_u u i (T.act (n • dir' i) y))
      have hBum : ∀ u, Measurable (Bu u) :=
        fun u => measurable_weightedAvg_prod T dir' (hg_um u) N (shiftWeight N w u)
      have hBub : ∀ u y, ‖Bu u y‖ ≤ 1 :=
        fun u y => norm_weightedAvg_prod_le_one T.act dir' (hg_ub u) hN
          (norm_shiftWeight_le_one N hw u) y
      let Iu : ℤ → ℝ := fun u => ∫ y, ‖Bu u y‖ ^ 2 ∂μ
      have hIu_nn : ∀ u, 0 ≤ Iu u := fun u => integral_nonneg (fun _ => sq_nonneg _)
      -- Step 1: Bound `M := ∫ ‖A(x)‖^2 dμ ≤ N⁻¹ ∑_{u ∈ Uset} ∫ ‖Bu u y‖ dμ`.
      set M : ℝ :=
        ∫ x, ‖weightedAvg N w (fun n => ∏ a : Fin (m + 2), g a (T.act (n • dir a) x))‖ ^ 2 ∂μ
      have hM_nn : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
      have hM_le1 : M ≤ (N : ℝ)⁻¹ * ∑ u ∈ Uset, ∫ y, ‖Bu u y‖ ∂μ := by
        have hexp := linbox_expand_sq T dir g hgm hgb N hN w hw
        change M = _ at hexp
        rw [hexp]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
        have hint_lhs_u : Integrable (fun y =>
            (diffOp T.act (dir (Fin.last (m + 1))) u (g (Fin.last (m + 1))) y * Bu u y).re) μ := by
          refine Complex.reCLM.integrable_comp ?_
          refine integrable_complex_of_bounded
            ((measurable_diffOp T _ u (hgm _)).mul (hBum u)) (C := 1) (fun y => ?_)
          rw [norm_mul]
          calc _ ≤ 1 * 1 := mul_le_mul
                (norm_diffOp_le_one T.act _ u (hgb _) y) (hBub u y) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hint_rhs_u : Integrable (fun y => ‖Bu u y‖) μ :=
          integrable_real_of_bounded (hBum u).norm (C := 1) (fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hBub u y)
        refine integral_mono hint_lhs_u hint_rhs_u (fun y => ?_)
        calc (diffOp T.act (dir (Fin.last (m + 1))) u (g (Fin.last (m + 1))) y * Bu u y).re
            ≤ ‖diffOp T.act (dir (Fin.last (m + 1))) u (g (Fin.last (m + 1))) y * Bu u y‖ :=
              Complex.re_le_norm _
          _ = ‖diffOp T.act (dir (Fin.last (m + 1))) u (g (Fin.last (m + 1))) y‖ * ‖Bu u y‖ :=
              norm_mul _ _
          _ ≤ 1 * ‖Bu u y‖ :=
              mul_le_mul_of_nonneg_right
                (norm_diffOp_le_one T.act _ u (hgb _) y) (norm_nonneg _)
          _ = ‖Bu u y‖ := one_mul _
      -- Step 2: Square `M` and apply Cauchy-Schwarz in `u ∈ Uset` and `y ∈ X`.
      have hM_sq : M ^ 2 ≤ (2 / (N : ℝ)) * ∑ u ∈ Uset, Iu u := by
        have h1 : M ^ 2 ≤ ((N : ℝ)⁻¹ * ∑ u ∈ Uset, ∫ y, ‖Bu u y‖ ∂μ) ^ 2 :=
          pow_le_pow_left₀ hM_nn hM_le1 2
        have h2 : (∑ u ∈ Uset, ∫ y, ‖Bu u y‖ ∂μ) ^ 2 ≤
            (Uset.card : ℝ) * ∑ u ∈ Uset, (∫ y, ‖Bu u y‖ ∂μ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        have h3 : ∀ u ∈ Uset, (∫ y, ‖Bu u y‖ ∂μ) ^ 2 ≤ Iu u := by
          intro u _
          exact sq_integral_le_integral_sq (hBum u).norm (C := 1) (fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hBub u y)
        have hcard_r : (Uset.card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hUcard
        calc M ^ 2
            ≤ ((N : ℝ)⁻¹) ^ 2 * (∑ u ∈ Uset, ∫ y, ‖Bu u y‖ ∂μ) ^ 2 := by
                simpa [mul_pow] using h1
          _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((Uset.card : ℝ) * ∑ u ∈ Uset, (∫ y, ‖Bu u y‖ ∂μ) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * (N : ℝ)) * ∑ u ∈ Uset, Iu u) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hcard_r (Finset.sum_le_sum h3)
                (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
          _ = (2 / (N : ℝ)) * ∑ u ∈ Uset, Iu u := by
              field_simp [hN_ne]
      -- Step 3: Raise to `2 ^ m` using `pow_two_pow_sum_le`.
      have hM_pow : M ^ (2 ^ (m + 1)) ≤
          ((2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ)) * ∑ u ∈ Uset, (Iu u) ^ (2 ^ m) := by
        have hlhs_pow : M ^ (2 ^ (m + 1)) = (M ^ 2) ^ (2 ^ m) := by
          have hexp_split : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          rw [hexp_split, pow_mul]
        rw [hlhs_pow]
        have h_base : (M ^ 2) ^ (2 ^ m) ≤ ((2 / (N : ℝ)) * ∑ u ∈ Uset, Iu u) ^ (2 ^ m) :=
          pow_le_pow_left₀ (sq_nonneg M) hM_sq (2 ^ m)
        have h_jensen : (∑ u ∈ Uset, Iu u) ^ (2 ^ m) ≤
            (Uset.card : ℝ) ^ (2 ^ m - 1) * ∑ u ∈ Uset, (Iu u) ^ (2 ^ m) :=
          pow_two_pow_sum_le Uset (fun u _ => hIu_nn u) m
        have h_card_pow : (Uset.card : ℝ) ^ (2 ^ m - 1) ≤ (2 * (N : ℝ)) ^ (2 ^ m - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hUcard) (2 ^ m - 1)
        have hm_pow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have h_const : (2 / (N : ℝ)) ^ (2 ^ m) * (2 * (N : ℝ)) ^ (2 ^ m - 1) =
            (2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ) := by
          rw [div_pow, mul_pow]
          have h2exp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
            have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
            omega
          have hNpow : (N : ℝ) ^ (2 ^ m) = (N : ℝ) ^ (2 ^ m - 1) * (N : ℝ) := by
            rw [← pow_succ]
            congr 1
            omega
          rw [hNpow]
          field_simp [hN_ne]
          rw [← pow_add, h2exp]
        calc (M ^ 2) ^ (2 ^ m)
            ≤ (2 / (N : ℝ)) ^ (2 ^ m) * (∑ u ∈ Uset, Iu u) ^ (2 ^ m) := by
                simpa [mul_pow] using h_base
          _ ≤ (2 / (N : ℝ)) ^ (2 ^ m) *
                ((Uset.card : ℝ) ^ (2 ^ m - 1) * ∑ u ∈ Uset, (Iu u) ^ (2 ^ m)) :=
              mul_le_mul_of_nonneg_left h_jensen (by positivity)
          _ ≤ (2 / (N : ℝ)) ^ (2 ^ m) *
                ((2 * (N : ℝ)) ^ (2 ^ m - 1) * ∑ u ∈ Uset, (Iu u) ^ (2 ^ m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right h_card_pow
                (Finset.sum_nonneg (fun u _ => pow_nonneg (hIu_nn u) _))
          _ = ((2 / (N : ℝ)) ^ (2 ^ m) * (2 * (N : ℝ)) ^ (2 ^ m - 1)) *
                ∑ u ∈ Uset, (Iu u) ^ (2 ^ m) := by ring
          _ = ((2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ)) * ∑ u ∈ Uset, (Iu u) ^ (2 ^ m) := by
              rw [h_const]
      -- Step 4: Apply the induction hypothesis `ih` to each `u ∈ Uset` and reindex `boxProd`.
      let R' : Fin (m + 1) → Fin r → ℤ :=
        fun i => if i.val = 0 then dir' 0 else dir' 0 - dir' i
      let τ : Fin (m + 2) ≃ Fin (m + 2) := Equiv.swap 0 (Fin.last (m + 1))
      have h_ih_each : ∀ u ∈ Uset,
          (Iu u) ^ (2 ^ m) ≤
            ((2 : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) / (N : ℝ) ^ (m + 1)) *
              ∑ u' ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Uset),
                ‖∫ x, boxProd T.act R (fun a => Fin.snoc (α := fun _ => ℤ) u' u (τ a)) (g a0) x ∂μ‖ := by
        intro u _
        have h_app := ih (shiftWeight N w u) (norm_shiftWeight_le_one N hw u)
          (Nat.succ_le_succ (Nat.zero_le m)) dir' (g_u u) (hg_um u) (hg_ub u)
        dsimp only at h_app
        simp only [Nat.add_sub_cancel] at h_app
        refine h_app.trans (le_of_eq ?_)
        congr 1
        refine Finset.sum_congr rfl (fun u' _ => ?_)
        congr 2
        ext x
        have ha0 : a0 = (0 : Fin (m + 2)) := rfl
        have h0' : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        have hg0 : g_u u ⟨0, Nat.succ_pos m⟩ = diffOp T.act (dir 0) u (g a0) := by
          rw [h0', ha0]; rfl
        rw [hg0]
        exact boxProd_succ_diffOp T dir u u' (g a0) x
      have h_double_sum :
          (∑ u ∈ Uset, ∑ u' ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Uset),
            ‖∫ x, boxProd T.act R (fun a => Fin.snoc (α := fun _ => ℤ) u' u (τ a)) (g a0) x ∂μ‖) =
          ∑ U ∈ Fintype.piFinset (fun _ : Fin (m + 2) => Uset),
            ‖∫ x, boxProd T.act R U (g a0) x ∂μ‖ := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij
          (fun p _ => fun a => Fin.snoc (α := fun _ => ℤ) p.2 p.1 (τ a)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Fintype.mem_piFinset] at hp2 ⊢
          intro a
          refine Fin.lastCases
            (motive := fun y => Fin.snoc (α := fun _ => ℤ) p.2 p.1 y ∈ Uset) ?_ ?_ (τ a)
          · rw [Fin.snoc_last]; exact hp1
          · intro i; rw [Fin.snoc_castSucc]; exact hp2 i
        · intro p₁ _ p₂ _ h_eq
          refine Prod.ext ?_ (funext fun i => ?_)
          · have h0 := congrFun h_eq 0
            dsimp [τ] at h0
            rwa [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_last] at h0
          · have hi := congrFun h_eq (τ i.castSucc)
            rwa [Equiv.swap_apply_self, Fin.snoc_castSucc, Fin.snoc_castSucc] at hi
        · intro U hU
          rw [Fintype.mem_piFinset] at hU
          refine ⟨(U 0, fun i => U (τ i.castSucc)),
            Finset.mem_product.mpr ⟨hU 0, Fintype.mem_piFinset.mpr (fun i => hU _)⟩, ?_⟩
          ext a
          have ha : τ a = Fin.last (m + 1) ∨ ∃ i : Fin (m + 1), τ a = i.castSucc :=
            Fin.lastCases
              (motive := fun y => y = Fin.last (m + 1) ∨ ∃ i : Fin (m + 1), y = i.castSucc)
              (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) (τ a)
          rcases ha with hlast | ⟨i, hi⟩
          · rw [hlast, Fin.snoc_last]
            dsimp only
            have ha0 : a = 0 := by
              have := congrArg τ hlast
              simpa [τ] using this
            rw [ha0]
          · rw [hi, Fin.snoc_castSucc]
            dsimp only
            have ha_eq : τ i.castSucc = a := by
              have := congrArg τ hi
              simpa [τ] using this.symm
            rw [ha_eq]
        · intro _ _
          rfl
      have h_exp_combine :
          (2 ^ (m + 1) - 1) + (2 ^ (m + 1) - (m + 1) - 1) =
            2 ^ (m + 2) - (m + 2) - 1 := by
        have hlt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        have hdouble : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
        omega
      calc M ^ (2 ^ (m + 1))
          ≤ ((2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ)) *
              ∑ u ∈ Uset, (Iu u) ^ (2 ^ m) := hM_pow
        _ ≤ ((2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ)) *
              ∑ u ∈ Uset,
                (((2 : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) / (N : ℝ) ^ (m + 1)) *
                  ∑ u' ∈ Fintype.piFinset (fun _ : Fin (m + 1) => Uset),
                    ‖∫ x, boxProd T.act R
                      (fun a => Fin.snoc (α := fun _ => ℤ) u' u (τ a)) (g a0) x ∂μ‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_ih_each) (by positivity)
        _ = (((2 : ℝ) ^ (2 ^ (m + 1) - 1) / (N : ℝ)) *
              ((2 : ℝ) ^ (2 ^ (m + 1) - (m + 1) - 1) / (N : ℝ) ^ (m + 1))) *
              ∑ U ∈ Fintype.piFinset (fun _ : Fin (m + 2) => Uset),
                ‖∫ x, boxProd T.act R U (g a0) x ∂μ‖ := by
            rw [← Finset.mul_sum, ← mul_assoc, h_double_sum]
        _ = ((2 : ℝ) ^ (2 ^ (m + 2) - (m + 2) - 1) / (N : ℝ) ^ (m + 2)) *
              ∑ U ∈ Fintype.piFinset (fun _ : Fin (m + 2) => Uset),
                ‖∫ x, boxProd T.act R U (g a0) x ∂μ‖ := by
            congr 1
            rw [div_mul_div_comm, ← pow_add, h_exp_combine]
            congr 1
            ring


/-! ## Part (c): Polynomial zero count and small-value count -/

/-- A univariate nonzero polynomial `p ∈ ℤ[X]` has at most `p.natDegree` roots in any `S`. -/
private lemma univ_poly_zero_card_le
    (p : Polynomial ℤ) (hp : p ≠ 0) (S : Finset ℤ) :
    (S.filter (fun z => p.eval z = 0)).card ≤ p.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  rw [Finset.mem_val, Finset.mem_filter] at hz
  exact (Polynomial.mem_roots hp).mpr hz.2

/-- A univariate polynomial `p ∈ ℤ[X]` with `1 ≤ p.natDegree` takes values `|p(z)| < B` (`B ≥ 1`)
at most `3 * p.natDegree * B` times on any finite set `S ⊂ ℤ`. -/
private lemma univ_poly_small_card_le
    (p : Polynomial ℤ) (hd : 1 ≤ p.natDegree) (S : Finset ℤ) (B : ℝ) (hB : 1 ≤ B) :
    (((S.filter (fun z => |((p.eval z : ℤ) : ℝ)| < B)).card : ℕ) : ℝ)
      ≤ 3 * (p.natDegree : ℝ) * B := by
  let Mset : Finset ℤ := Finset.Icc (-⌊B⌋) ⌊B⌋
  have h_sub : S.filter (fun z => |((p.eval z : ℤ) : ℝ)| < B) ⊆
      Mset.biUnion (fun m => S.filter (fun z => p.eval z = m)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzS, hlt⟩
    rcases abs_lt.mp hlt with ⟨hlow, hhigh⟩
    refine Finset.mem_biUnion.mpr ⟨p.eval z, ?_, Finset.mem_filter.mpr ⟨hzS, rfl⟩⟩
    rw [Finset.mem_Icc]
    have h1 : p.eval z ≤ ⌊B⌋ := Int.le_floor.mpr (le_of_lt hhigh)
    have h2 : -(p.eval z) ≤ ⌊B⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith
    omega
  have h_fiber : ∀ m ∈ Mset, (S.filter (fun z => p.eval z = m)).card ≤ p.natDegree := by
    intro m _
    have h_eq : S.filter (fun z => p.eval z = m) =
        S.filter (fun z => (p - Polynomial.C m).eval z = 0) := by
      ext z
      simp only [Finset.mem_filter, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    rw [h_eq]
    have hdeg_m : (p - Polynomial.C m).natDegree = p.natDegree := Polynomial.natDegree_sub_C
    have hne_m : p - Polynomial.C m ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_m
      omega
    exact (univ_poly_zero_card_le (p - Polynomial.C m) hne_m S).trans (le_of_eq hdeg_m)
  have h_nat_bound : (S.filter (fun z => |((p.eval z : ℤ) : ℝ)| < B)).card ≤
      Mset.card * p.natDegree := by
    calc (S.filter (fun z => |((p.eval z : ℤ) : ℝ)| < B)).card
        ≤ (Mset.biUnion (fun m => S.filter (fun z => p.eval z = m))).card :=
          Finset.card_le_card h_sub
      _ ≤ ∑ m ∈ Mset, (S.filter (fun z => p.eval z = m)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Mset, p.natDegree := Finset.sum_le_sum h_fiber
      _ = Mset.card * p.natDegree := by simp
  have hfloor_ge_one : (1 : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by norm_num; linarith)
  have hMcard_int : (Mset.card : ℤ) = 2 * ⌊B⌋ + 1 := by
    dsimp [Mset]
    rw [Int.card_Icc]
    omega
  have hMcard_real : (Mset.card : ℝ) ≤ 3 * B := by
    have hcast : (Mset.card : ℝ) = 2 * (⌊B⌋ : ℝ) + 1 := by exact_mod_cast hMcard_int
    have hfl_le : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    linarith
  calc (((S.filter (fun z => |((p.eval z : ℤ) : ℝ)| < B)).card : ℕ) : ℝ)
      ≤ ((Mset.card * p.natDegree : ℕ) : ℝ) := by exact_mod_cast h_nat_bound
    _ = (Mset.card : ℝ) * (p.natDegree : ℝ) := Nat.cast_mul _ _
    _ ≤ (3 * B) * (p.natDegree : ℝ) :=
        mul_le_mul_of_nonneg_right hMcard_real (Nat.cast_nonneg _)
    _ = 3 * (p.natDegree : ℝ) * B := by ring

/-- A nonzero multivariate polynomial of total degree `0` evaluates to a nonzero constant
everywhere. -/
private lemma mv_eval_ne_zero_of_totalDegree_eq_zero
    {σ : Type*} (q : MvPolynomial σ ℤ) (hq : q ≠ 0) (hdeg : q.totalDegree = 0) (x : σ → ℤ) :
    MvPolynomial.eval x q ≠ 0 := by
  have hqC : q = MvPolynomial.C (q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  intro hev
  rw [hqC, MvPolynomial.eval_C] at hev
  rw [hev, MvPolynomial.C_0] at hqC
  exact hq hqC

/-- Every polynomial in `MvPolynomial (Fin 0) ℤ` has `totalDegree = 0`. -/
private lemma mv_fin0_totalDegree_eq_zero (q : MvPolynomial (Fin 0) ℤ) :
    q.totalDegree = 0 := by
  unfold MvPolynomial.totalDegree
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le (fun s _ => ?_)
  have hs0 : s = 0 := Finsupp.ext (fun i => Fin.elim0 i)
  simp [hs0]

/-- If `(finSuccEquiv ℤ k Q).natDegree = 0`, then `Q.totalDegree` equals the total degree of its
constant coefficient `(finSuccEquiv ℤ k Q).coeff 0`. -/
private lemma mv_totalDegree_of_finSuccEquiv_natDegree_zero
    {k : ℕ} (Q : MvPolynomial (Fin (k + 1)) ℤ) (hQ : Q ≠ 0)
    (hd0 : (MvPolynomial.finSuccEquiv ℤ k Q).natDegree = 0) :
    ((MvPolynomial.finSuccEquiv ℤ k Q).coeff 0).totalDegree = Q.totalDegree := by
  set P := MvPolynomial.finSuccEquiv ℤ k Q
  set Q₀ := P.coeff 0
  have hP_ne : P ≠ 0 := (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℤ k)).mpr hQ
  have hP_eq : P = Polynomial.C Q₀ := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.C_0] at hP_eq
    exact hP_ne hP_eq
  have hle1 : Q₀.totalDegree ≤ Q.totalDegree := by
    simpa [Q₀, P] using MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q 0 hQ₀_ne
  have hQ_rename : Q = MvPolynomial.rename Fin.succ Q₀ := by
    apply (MvPolynomial.finSuccEquiv ℤ k).injective
    change P = MvPolynomial.finSuccEquiv ℤ k (MvPolynomial.rename Fin.succ Q₀)
    rw [hP_eq]
    symm
    refine MvPolynomial.induction_on
      (motive := fun q => MvPolynomial.finSuccEquiv ℤ k (MvPolynomial.rename Fin.succ q) =
        Polynomial.C q)
      Q₀ (fun a => ?_) (fun p q hp hq => ?_) (fun p j hp => ?_)
    · simp
    · simp [map_add, hp, hq]
    · simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_succ]
  have hle2 : Q.totalDegree ≤ Q₀.totalDegree := by
    rw [hQ_rename]
    exact MvPolynomial.totalDegree_rename_le Fin.succ Q₀
  exact le_antisymm hle1 hle2

/-- Decomposition of filtered cardinality over `Fin (k + 1) → ℤ` by `Fin.cons y x'`. -/
private lemma card_filter_piFinset_succ
    {k : ℕ} (S : Finset ℤ) (pred : (Fin (k + 1) → ℤ) → Prop) [DecidablePred pred] :
    ((Fintype.piFinset (fun _ : Fin (k + 1) => S)).filter pred).card =
      ∑ x' ∈ Fintype.piFinset (fun _ : Fin k => S),
        (S.filter (fun y => pred (Fin.cons y x'))).card := by
  let Box : Finset (Fin k → ℤ) := Fintype.piFinset (fun _ : Fin k => S)
  rw [Finset.card_filter]
  have hbij :
      (∑ x ∈ Fintype.piFinset (fun _ : Fin (k + 1) => S), if pred x then 1 else 0) =
        ∑ p ∈ Box ×ˢ S, if pred (Fin.cons p.2 p.1) then 1 else 0 := by
    symm
    refine Finset.sum_bij (fun p _ => Fin.cons p.2 p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Fintype.mem_piFinset] at hp1 ⊢
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hp2
      · intro j; simpa using hp1 j
    · intro p₁ _ p₂ _ h_eq
      have h0 : p₁.2 = p₂.2 := by
        simpa using congrFun h_eq 0
      have htail : p₁.1 = p₂.1 := by
        have := congrArg Fin.tail h_eq
        simpa [Fin.tail_cons] using this
      exact Prod.ext htail h0
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨(Fin.tail x, x 0), Finset.mem_product.mpr ⟨?_, hx 0⟩, Fin.cons_self_tail x⟩
      rw [Fintype.mem_piFinset]
      intro j
      exact hx j.succ
    · intro _ _
      rfl
  rw [hbij, Finset.sum_product]
  exact Finset.sum_congr rfl (fun x' _ => (Finset.card_filter _ _).symm)

/-- Cardinality of `Fintype.piFinset (fun _ : Fin k => S)` equals `S.card ^ k`. -/
private lemma card_piFinset_const (k : ℕ) (S : Finset ℤ) :
    (Fintype.piFinset (fun _ : Fin k => S)).card = S.card ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := card_filter_piFinset_succ (k := k) S (fun _ => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.sum_const, smul_eq_mul] at h1
    rw [h1, ih, pow_succ]

/-- If `eval x' (P.coeff d) ≠ 0` where `d = P.natDegree`, then `(P.map (eval x')).natDegree = d`
and `P.map (eval x') ≠ 0` (when `P ≠ 0`). -/
private lemma natDegree_map_eval_eq_of_coeff_ne_zero
    {k : ℕ} (P : Polynomial (MvPolynomial (Fin k) ℤ)) (x' : Fin k → ℤ)
    (hne : MvPolynomial.eval x' (P.coeff P.natDegree) ≠ 0) :
    (Polynomial.map (MvPolynomial.eval x') P).natDegree = P.natDegree ∧
      Polynomial.map (MvPolynomial.eval x') P ≠ 0 := by
  set p := Polynomial.map (MvPolynomial.eval x') P
  have hp_coeff : p.coeff P.natDegree ≠ 0 := by
    simpa [p] using hne
  have hdeg : p.natDegree = P.natDegree :=
    le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero hp_coeff)
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hp_coeff
    exact hp_coeff rfl
  exact ⟨hdeg, hp_ne⟩

/-- Unconditional zero-count bound for all nonzero `Q ∈ ℤ[x_1, …, x_{m+1}]` (including
`Q.totalDegree = 0`). -/
private lemma mv_zero_count_succ
    (m : ℕ) (Q : MvPolynomial (Fin (m + 1)) ℤ) (hQ : Q ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => MvPolynomial.eval x Q = 0)).card
      ≤ Q.totalDegree * (2 * N) ^ m := by
  let S : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  have hScard : S.card ≤ 2 * N := by
    dsimp [S]
    rw [Int.card_Ioo]
    omega
  revert Q hQ
  induction m with
  | zero =>
    intro Q hQ
    -- `t = 1` (`Fin 1`): `P = finSuccEquiv ℤ 0 Q` has nonzero leading coeff in `Fin 0` variables.
    set P := MvPolynomial.finSuccEquiv ℤ 0 Q
    have hP_ne : P ≠ 0 :=
      (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℤ 0)).mpr hQ
    have hlead_ne : P.coeff P.natDegree ≠ 0 := by
      rw [← Polynomial.leadingCoeff]; exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    have hd_le : P.natDegree ≤ Q.totalDegree := by
      have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q P.natDegree hlead_ne
      omega
    rw [card_filter_piFinset_succ S (fun x => MvPolynomial.eval x Q = 0)]
    have h_each : ∀ x' ∈ Fintype.piFinset (fun _ : Fin 0 => S),
        (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card ≤ Q.totalDegree := by
      intro x' _
      have hev_ne : MvPolynomial.eval x' (P.coeff P.natDegree) ≠ 0 :=
        mv_eval_ne_zero_of_totalDegree_eq_zero _ hlead_ne (mv_fin0_totalDegree_eq_zero _) x'
      rcases natDegree_map_eval_eq_of_coeff_ne_zero P x' hev_ne with ⟨hdeg_p, hp_ne⟩
      have hrew : S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0) =
          S.filter (fun y => (Polynomial.map (MvPolynomial.eval x') P).eval y = 0) := by
        ext y
        simp only [Finset.mem_filter, MvPolynomial.eval_eq_eval_mv_eval', P]
      rw [hrew]
      exact (univ_poly_zero_card_le _ hp_ne S).trans (hdeg_p.le.trans hd_le)
    calc (∑ x' ∈ Fintype.piFinset (fun _ : Fin 0 => S),
            (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card)
        ≤ ∑ _x' ∈ Fintype.piFinset (fun _ : Fin 0 => S), Q.totalDegree :=
          Finset.sum_le_sum h_each
      _ = (Fintype.piFinset (fun _ : Fin 0 => S)).card * Q.totalDegree := by simp
      _ = Q.totalDegree * (2 * N) ^ 0 := by
          rw [card_piFinset_const 0 S]
          ring
  | succ k ih =>
    intro Q hQ
    -- Inductive step from `Fin (k + 1)` to `Fin (k + 2)`.
    let Box : Finset (Fin (k + 1) → ℤ) := Fintype.piFinset (fun _ : Fin (k + 1) => S)
    have hBox_card : Box.card ≤ (2 * N) ^ (k + 1) := by
      dsimp [Box]
      rw [card_piFinset_const (k + 1) S]
      exact Nat.pow_le_pow_left hScard (k + 1)
    set P := MvPolynomial.finSuccEquiv ℤ (k + 1) Q
    have hP_ne : P ≠ 0 :=
      (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℤ (k + 1))).mpr hQ
    set d := P.natDegree
    rw [card_filter_piFinset_succ S (fun x => MvPolynomial.eval x Q = 0)]
    by_cases hd0 : d = 0
    · -- `d = 0`: `P = C Q₀` is independent of `x_0`.
      set Q₀ := P.coeff 0
      have hP_eq : P = Polynomial.C Q₀ := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hQ₀_ne : Q₀ ≠ 0 := by
        intro h0
        rw [h0, Polynomial.C_0] at hP_eq
        exact hP_ne hP_eq
      have hQ₀_deg : Q₀.totalDegree = Q.totalDegree :=
        mv_totalDegree_of_finSuccEquiv_natDegree_zero Q hQ hd0
      have h_inner : ∀ x' : Fin (k + 1) → ℤ,
          (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card =
            if MvPolynomial.eval x' Q₀ = 0 then S.card else 0 := by
        intro x'
        have hrew : ∀ y : ℤ,
            MvPolynomial.eval (Fin.cons y x') Q = MvPolynomial.eval x' Q₀ := by
          intro y
          rw [MvPolynomial.eval_eq_eval_mv_eval']
          change (Polynomial.map (MvPolynomial.eval x') P).eval y = _
          rw [hP_eq, Polynomial.map_C, Polynomial.eval_C]
        by_cases h0 : MvPolynomial.eval x' Q₀ = 0
        · simp [hrew, h0]
        · simp [hrew, h0]
      simp_rw [h_inner]
      have hsum_ite :
          (∑ x' ∈ Box, if MvPolynomial.eval x' Q₀ = 0 then S.card else 0) =
            (Box.filter (fun x' => MvPolynomial.eval x' Q₀ = 0)).card * S.card := by
        rw [Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x' _ => ?_)
        split_ifs <;> simp
      rw [hsum_ite]
      calc (Box.filter (fun x' => MvPolynomial.eval x' Q₀ = 0)).card * S.card
          ≤ (Q₀.totalDegree * (2 * N) ^ k) * (2 * N) :=
            Nat.mul_le_mul (ih Q₀ hQ₀_ne) hScard
        _ = Q.totalDegree * (2 * N) ^ (k + 1) := by
            rw [hQ₀_deg, pow_succ]
            ring
    · -- `d ≥ 1`: split `Box` by whether leading coefficient `Q_d(x') = 0` or `≠ 0`.
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
      set Q_d := P.coeff d
      have hQd_ne : Q_d ≠ 0 := by
        change P.leadingCoeff ≠ 0
        exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hd_deg : Q_d.totalDegree + d ≤ Q.totalDegree :=
        MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q d hQd_ne
      rw [← Finset.sum_filter_add_sum_filter_not Box (fun x' => MvPolynomial.eval x' Q_d = 0)]
      have h_part1 :
          (∑ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
            (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card) ≤
          (Q.totalDegree - d) * (2 * N) ^ (k + 1) := by
        have h_le_S : ∀ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
            (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card ≤ 2 * N :=
          fun _ _ => (Finset.card_filter_le _ _).trans hScard
        have h_card1 : (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card ≤
            (Q.totalDegree - d) * (2 * N) ^ k := by
          calc (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card
              ≤ Q_d.totalDegree * (2 * N) ^ k := ih Q_d hQd_ne
            _ ≤ (Q.totalDegree - d) * (2 * N) ^ k :=
                Nat.mul_le_mul_right _ (by omega)
        calc (∑ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
                (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card)
            ≤ ∑ _x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0), (2 * N) :=
              Finset.sum_le_sum h_le_S
          _ = (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card * (2 * N) := by simp
          _ ≤ ((Q.totalDegree - d) * (2 * N) ^ k) * (2 * N) :=
              Nat.mul_le_mul_right (2 * N) h_card1
          _ = (Q.totalDegree - d) * (2 * N) ^ (k + 1) := by rw [pow_succ]; ring
      have h_part2 :
          (∑ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
            (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card) ≤
          d * (2 * N) ^ (k + 1) := by
        have h_le_d : ∀ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
            (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card ≤ d := by
          intro x' hx'
          rcases Finset.mem_filter.mp hx' with ⟨_, hne⟩
          rcases natDegree_map_eval_eq_of_coeff_ne_zero P x' hne with ⟨hdeg_p, hp_ne⟩
          have hrew : S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0) =
              S.filter (fun y => (Polynomial.map (MvPolynomial.eval x') P).eval y = 0) := by
            ext y
            simp only [Finset.mem_filter, MvPolynomial.eval_eq_eval_mv_eval', P]
          rw [hrew]
          exact (univ_poly_zero_card_le _ hp_ne S).trans hdeg_p.le
        calc (∑ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
                (S.filter (fun y => MvPolynomial.eval (Fin.cons y x') Q = 0)).card)
            ≤ ∑ _x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0), d :=
              Finset.sum_le_sum h_le_d
          _ = (Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0)).card * d := by simp
          _ ≤ Box.card * d := Nat.mul_le_mul_right d (Finset.card_filter_le _ _)
          _ ≤ ((2 * N) ^ (k + 1)) * d := Nat.mul_le_mul_right d hBox_card
          _ = d * (2 * N) ^ (k + 1) := Nat.mul_comm _ _
      calc _ ≤ (Q.totalDegree - d) * (2 * N) ^ (k + 1) + d * (2 * N) ^ (k + 1) :=
            Nat.add_le_add h_part1 h_part2
        _ = ((Q.totalDegree - d) + d) * (2 * N) ^ (k + 1) := (Nat.add_mul _ _ _).symm
        _ = Q.totalDegree * (2 * N) ^ (k + 1) := by
            congr 1; omega

/-- Lemma 8(c), Part 1: Schwartz–Zippel zero count `(17)` on `(-N, N)^t ∩ ℤ^t`. -/
theorem lemma_8_c_zero_count
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => MvPolynomial.eval x Q = 0)).card
      ≤ Q.totalDegree * (2 * N) ^ (t - 1) := by
  let _ := hD
  cases t with
  | zero => omega
  | succ m =>
    simpa using mv_zero_count_succ m Q hQ N hN

/-- Auxiliary small-value count on `Fin (m + 1) → ℤ`. -/
private lemma mv_small_value_count_succ
    (m : ℕ) (Q : MvPolynomial (Fin (m + 1)) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) (B : ℝ) (hB : 1 ≤ B) :
    (((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B)).card : ℝ)
      ≤ 3 * (Q.totalDegree : ℝ) * ((2 * N : ℝ) ^ m) * B := by
  let S : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  have hScard : S.card ≤ 2 * N := by
    dsimp [S]
    rw [Int.card_Ioo]
    omega
  have hmain :
      (((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
        (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B)).card : ℝ)
        ≤ 3 * (Q.totalDegree : ℝ) * ((2 * N : ℝ) ^ m) * B := by
    revert Q hQ hD
    induction m with
    | zero =>
      intro Q hQ hD
      -- Base case `t = 1` (`m = 0`).
      set P := MvPolynomial.finSuccEquiv ℤ 0 Q
      have hP_ne : P ≠ 0 :=
        (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℤ 0)).mpr hQ
      have hlead_ne : P.coeff P.natDegree ≠ 0 := by
        change P.leadingCoeff ≠ 0
        exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      have hd_le : P.natDegree ≤ Q.totalDegree := by
        have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q P.natDegree hlead_ne
        omega
      have hd_pos : 1 ≤ P.natDegree := by
        by_contra hlt
        have hd0 : P.natDegree = 0 := by omega
        have hdeg0 := mv_totalDegree_of_finSuccEquiv_natDegree_zero Q hQ hd0
        rw [mv_fin0_totalDegree_eq_zero ((MvPolynomial.finSuccEquiv ℤ 0 Q).coeff 0)] at hdeg0
        omega
      rw [card_filter_piFinset_succ S (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B),
        Nat.cast_sum]
      have h_each : ∀ x' ∈ Fintype.piFinset (fun _ : Fin 0 => S),
          (((S.filter (fun y =>
            |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ)
            ≤ 3 * (Q.totalDegree : ℝ) * B := by
        intro x' _
        have hev_ne : MvPolynomial.eval x' (P.coeff P.natDegree) ≠ 0 :=
          mv_eval_ne_zero_of_totalDegree_eq_zero _ hlead_ne (mv_fin0_totalDegree_eq_zero _) x'
        rcases natDegree_map_eval_eq_of_coeff_ne_zero P x' hev_ne with ⟨hdeg_p, _⟩
        have hrew : S.filter (fun y => |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B) =
            S.filter (fun y =>
              |(((Polynomial.map (MvPolynomial.eval x') P).eval y : ℤ) : ℝ)| < B) := by
          ext y
          simp only [Finset.mem_filter, MvPolynomial.eval_eq_eval_mv_eval', P]
        rw [hrew]
        have hp_pos : 1 ≤ (Polynomial.map (MvPolynomial.eval x') P).natDegree := by
          rw [hdeg_p]; exact hd_pos
        calc (((S.filter (fun y =>
                |(((Polynomial.map (MvPolynomial.eval x') P).eval y : ℤ) : ℝ)| < B)).card : ℕ) : ℝ)
            ≤ 3 * ((Polynomial.map (MvPolynomial.eval x') P).natDegree : ℝ) * B :=
              univ_poly_small_card_le _ hp_pos S B hB
          _ ≤ 3 * (Q.totalDegree : ℝ) * B := by
              rw [hdeg_p]
              have hd_le_r : (P.natDegree : ℝ) ≤ (Q.totalDegree : ℝ) := by exact_mod_cast hd_le
              nlinarith
      calc (∑ x' ∈ Fintype.piFinset (fun _ : Fin 0 => S),
              (((S.filter (fun y =>
                |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ))
          ≤ ∑ _x' ∈ Fintype.piFinset (fun _ : Fin 0 => S), (3 * (Q.totalDegree : ℝ) * B) :=
            Finset.sum_le_sum h_each
        _ = ((Fintype.piFinset (fun _ : Fin 0 => S)).card : ℝ) * (3 * (Q.totalDegree : ℝ) * B) := by
            simp [Finset.sum_const]
        _ = 3 * (Q.totalDegree : ℝ) * ((2 * (N : ℝ)) ^ 0) * B := by
            rw [card_piFinset_const 0 S]
            simp
    | succ k ih =>
      intro Q hQ hD
      -- Inductive step from `Fin (k + 1)` to `Fin (k + 2)`.
      let Box : Finset (Fin (k + 1) → ℤ) := Fintype.piFinset (fun _ : Fin (k + 1) => S)
      have hBox_card : Box.card ≤ (2 * N) ^ (k + 1) := by
        dsimp [Box]
        rw [card_piFinset_const (k + 1) S]
        exact Nat.pow_le_pow_left hScard (k + 1)
      set P := MvPolynomial.finSuccEquiv ℤ (k + 1) Q
      have hP_ne : P ≠ 0 :=
        (EmbeddingLike.map_ne_zero_iff (f := MvPolynomial.finSuccEquiv ℤ (k + 1))).mpr hQ
      set d := P.natDegree
      rw [card_filter_piFinset_succ S (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B),
        Nat.cast_sum]
      by_cases hd0 : d = 0
      · -- `d = 0`: `P = C Q₀` is independent of `x_0`, with `Q₀.totalDegree = Q.totalDegree ≥ 1`.
        set Q₀ := P.coeff 0
        have hP_eq : P = Polynomial.C Q₀ := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hQ₀_ne : Q₀ ≠ 0 := by
          intro h0
          rw [h0, Polynomial.C_0] at hP_eq
          exact hP_ne hP_eq
        have hQ₀_deg : Q₀.totalDegree = Q.totalDegree :=
          mv_totalDegree_of_finSuccEquiv_natDegree_zero Q hQ hd0
        have hD₀ : 1 ≤ Q₀.totalDegree := by rw [hQ₀_deg]; exact hD
        have h_inner : ∀ x' : Fin (k + 1) → ℤ,
            (S.filter (fun y =>
              |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card =
              if |((MvPolynomial.eval x' Q₀ : ℤ) : ℝ)| < B then S.card else 0 := by
          intro x'
          have hrew : ∀ y : ℤ,
              MvPolynomial.eval (Fin.cons y x') Q = MvPolynomial.eval x' Q₀ := by
            intro y
            rw [MvPolynomial.eval_eq_eval_mv_eval']
            change (Polynomial.map (MvPolynomial.eval x') P).eval y = _
            rw [hP_eq, Polynomial.map_C, Polynomial.eval_C]
          by_cases hlt : |((MvPolynomial.eval x' Q₀ : ℤ) : ℝ)| < B
          · simp [hrew, hlt]
          · simp [hrew, hlt]
        simp_rw [h_inner]
        have hsum_ite :
            (∑ x' ∈ Box,
              (((if |((MvPolynomial.eval x' Q₀ : ℤ) : ℝ)| < B then S.card else 0 : ℕ) : ℝ))) =
            (((Box.filter (fun x' =>
              |((MvPolynomial.eval x' Q₀ : ℤ) : ℝ)| < B)).card : ℕ) : ℝ) * (S.card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x' _ => ?_)
          split_ifs <;> simp
        rw [hsum_ite]
        have hScard_r : (S.card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hScard
        have h_ih_Q₀ := ih Q₀ hQ₀_ne hD₀
        calc (((Box.filter (fun x' =>
                |((MvPolynomial.eval x' Q₀ : ℤ) : ℝ)| < B)).card : ℕ) : ℝ) * (S.card : ℝ)
            ≤ (3 * (Q₀.totalDegree : ℝ) * ((2 * (N : ℝ)) ^ k) * B) * (2 * (N : ℝ)) :=
              mul_le_mul h_ih_Q₀ hScard_r (Nat.cast_nonneg _) (by positivity)
          _ = 3 * (Q.totalDegree : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by
              rw [hQ₀_deg, pow_succ]
              ring
      · -- `d ≥ 1`: split `Box` by `eval x' Q_d = 0` vs `eval x' Q_d ≠ 0`.
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
        set Q_d := P.coeff d
        have hQd_ne : Q_d ≠ 0 := by
          change P.leadingCoeff ≠ 0
          exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have hd_deg : Q_d.totalDegree + d ≤ Q.totalDegree :=
          MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le Q d hQd_ne
        rw [← Finset.sum_filter_add_sum_filter_not Box (fun x' => MvPolynomial.eval x' Q_d = 0)]
        have h_part1 :
            (∑ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
              (((S.filter (fun y =>
                |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ))
              ≤ ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) := by
          have h_nat :
              (∑ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
                (S.filter (fun y =>
                  |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card)
                ≤ (Q.totalDegree - d) * (2 * N) ^ (k + 1) := by
            have h_le_S : ∀ x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0),
                (S.filter (fun y =>
                  |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card ≤ 2 * N :=
              fun _ _ => (Finset.card_filter_le _ _).trans hScard
            have h_card1 : (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card ≤
                (Q.totalDegree - d) * (2 * N) ^ k := by
              calc (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card
                  ≤ Q_d.totalDegree * (2 * N) ^ k := mv_zero_count_succ k Q_d hQd_ne N hN
                _ ≤ (Q.totalDegree - d) * (2 * N) ^ k :=
                    Nat.mul_le_mul_right _ (by omega)
            calc _ ≤ ∑ _x' ∈ Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0), (2 * N) :=
                  Finset.sum_le_sum h_le_S
              _ = (Box.filter (fun x' => MvPolynomial.eval x' Q_d = 0)).card * (2 * N) := by simp
              _ ≤ ((Q.totalDegree - d) * (2 * N) ^ k) * (2 * N) :=
                  Nat.mul_le_mul_right (2 * N) h_card1
              _ = (Q.totalDegree - d) * (2 * N) ^ (k + 1) := by rw [pow_succ]; ring
          rw [← Nat.cast_sum]
          exact_mod_cast h_nat
        have h_part2 :
            (∑ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
              (((S.filter (fun y =>
                |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ))
              ≤ 3 * (d : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by
          have h_le_d : ∀ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
              (((S.filter (fun y =>
                |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ)
                ≤ 3 * (d : ℝ) * B := by
            intro x' hx'
            rcases Finset.mem_filter.mp hx' with ⟨_, hne⟩
            rcases natDegree_map_eval_eq_of_coeff_ne_zero P x' hne with ⟨hdeg_p, _⟩
            have hrew : S.filter (fun y => |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B) =
                S.filter (fun y =>
                  |(((Polynomial.map (MvPolynomial.eval x') P).eval y : ℤ) : ℝ)| < B) := by
              ext y
              simp only [Finset.mem_filter, MvPolynomial.eval_eq_eval_mv_eval', P]
            rw [hrew]
            have hp_pos : 1 ≤ (Polynomial.map (MvPolynomial.eval x') P).natDegree := by
              rw [hdeg_p]; exact hd_pos
            simpa [hdeg_p] using univ_poly_small_card_le _ hp_pos S B hB
          have hcard2_r :
              (((Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0)).card : ℕ) : ℝ) ≤
                (2 * (N : ℝ)) ^ (k + 1) := by
            have hnat : (Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0)).card ≤
                (2 * N) ^ (k + 1) := (Finset.card_filter_le _ _).trans hBox_card
            exact_mod_cast hnat
          calc (∑ x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
                  (((S.filter (fun y =>
                    |((MvPolynomial.eval (Fin.cons y x') Q : ℤ) : ℝ)| < B)).card : ℕ) : ℝ))
              ≤ ∑ _x' ∈ Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0),
                  (3 * (d : ℝ) * B) := Finset.sum_le_sum h_le_d
            _ = (((Box.filter (fun x' => ¬MvPolynomial.eval x' Q_d = 0)).card : ℕ) : ℝ) *
                  (3 * (d : ℝ) * B) := by simp [Finset.sum_const]
            _ ≤ ((2 * (N : ℝ)) ^ (k + 1)) * (3 * (d : ℝ) * B) :=
                mul_le_mul_of_nonneg_right hcard2_r (by positivity)
            _ = 3 * (d : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by ring
        have h_sub_add : ((Q.totalDegree - d : ℕ) : ℝ) + (d : ℝ) = (Q.totalDegree : ℝ) := by
          have : (Q.totalDegree - d) + d = Q.totalDegree := by omega
          exact_mod_cast this
        have h1_le_3B : (1 : ℝ) ≤ 3 * B := by linarith
        have h_scale1 :
            ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) ≤
              3 * ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by
          have hnn : 0 ≤ ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) := by
            positivity
          nlinarith
        calc _ ≤ ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) +
                  3 * (d : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B :=
              add_le_add h_part1 h_part2
          _ ≤ 3 * ((Q.totalDegree - d : ℕ) : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B +
                3 * (d : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B :=
              add_le_add h_scale1 (le_refl _)
          _ = 3 * (((Q.totalDegree - d : ℕ) : ℝ) + (d : ℝ)) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by
              ring
          _ = 3 * (Q.totalDegree : ℝ) * ((2 * (N : ℝ)) ^ (k + 1)) * B := by
              rw [h_sub_add]
  exact hmain

/-- Lemma 8(c), Part 2: Polynomial small-value count `(18)` on `(-N, N)^t ∩ ℤ^t`. -/
theorem lemma_8_c_small_value_count
    {t : ℕ} (ht : 1 ≤ t) (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (hD : 1 ≤ Q.totalDegree) (N : ℕ) (hN : 1 ≤ N) (B : ℝ) (hB : 1 ≤ B) :
    (((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => |((MvPolynomial.eval x Q : ℤ) : ℝ)| < B)).card : ℝ)
      ≤ 3 * (Q.totalDegree : ℝ) * ((2 * N : ℝ) ^ (t - 1)) * B := by
  cases t with
  | zero => omega
  | succ m =>
    simpa using mv_small_value_count_succ m Q hQ hD N hN B hB

end PolyGowersPET
