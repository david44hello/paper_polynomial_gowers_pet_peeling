-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Lemma 7 and Remark 10: Gowers seminorms, Host–Kra criterion, polynomial maximal transference,
and lacunary-to-full-sequence reduction
-/

/-! ### Section 1: Helper definitions and algebraic identities for Gowers sums -/

private def gowersInner (q N : ℕ) (a : (Fin q → Bool) → ℤ → ℂ) : ℂ :=
  ((N : ℂ) ^ (q + 1))⁻¹ *
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (a ε) (n + boolDot ε h))

private lemma gowersInner_const (q N : ℕ) (f : ℤ → ℂ) :
    gowersInner q N (fun _ => f) = gowersBoxSum q N f := rfl

private lemma conjPow_zero_arg (m : ℕ) : conjPow m 0 = 0 := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_add (m : ℕ) (z w : ℂ) :
    conjPow m (z + w) = conjPow m z + conjPow m w := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_mul (m : ℕ) (z w : ℂ) :
    conjPow m (z * w) = conjPow m z * conjPow m w := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_succ (m : ℕ) (z : ℂ) :
    conjPow (m + 1) z = starRingEnd ℂ (conjPow m z) := by
  unfold conjPow
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp [hm, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hm1]

private lemma conjPow_succ' (m : ℕ) (z : ℂ) :
    conjPow (m + 1) z = conjPow m (starRingEnd ℂ z) := by
  unfold conjPow
  by_cases hm : m % 2 = 0
  · have hm1 : (m + 1) % 2 ≠ 0 := by omega
    simp [hm, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hm1]

private lemma norm_conjPow (m : ℕ) (z : ℂ) : ‖conjPow m z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

private lemma boolCard_false {L : ℕ} : boolCard (fun _ : Fin L => false) = 0 := by
  simp [boolCard]

private lemma boolDot_false {L : ℕ} (h : Fin L → ℤ) :
    boolDot (fun _ : Fin L => false) h = 0 := by
  simp [boolDot]

private lemma boolDot_single_true {q : ℕ} (i : Fin q) (h : Fin q → ℤ) :
    boolDot (Function.update (fun _ : Fin q => false) i true) h = h i := by
  unfold boolDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : ∑ x ∈ Finset.univ.erase i,
      (if Function.update (fun _ : Fin q => false) i true x then h x else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h0, add_zero, Function.update_self]
  simp

private lemma boolCard_update_true {q : ℕ} (ε : Fin q → Bool) (i : Fin q) (hε : ε i = false) :
    boolCard (Function.update ε i true) = boolCard ε + 1 := by
  unfold boolCard
  have hset : Finset.univ.filter (fun a => Function.update ε i true a = true) =
      insert i (Finset.univ.filter (fun a => ε a = true)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  have hnotmem : i ∉ Finset.univ.filter (fun a => ε a = true) := by
    simp [hε]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

private lemma boolDot_update_coord {q : ℕ} (ε : Fin q → Bool) (h' : Fin q → ℤ)
    (i : Fin q) (hh' : h' i = 0) (v : ℤ) :
    boolDot ε (Function.update h' i v) = boolDot ε h' + if ε i then v else 0 := by
  unfold boolDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_right_comm]
  have hrest : ∑ x ∈ Finset.univ.erase i, (if ε x then Function.update h' i v x else 0) =
      ∑ x ∈ Finset.univ.erase i, (if ε x then h' x else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self, hh']
  simp

private lemma boolDot_update_bool_of_zero {q : ℕ} (ε : Fin q → Bool) (h' : Fin q → ℤ)
    (i : Fin q) (hh' : h' i = 0) (b : Bool) :
    boolDot (Function.update ε i b) h' = boolDot ε h' := by
  unfold boolDot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ x ∈ Finset.univ.erase i, (if Function.update ε i b x then h' x else 0) =
      ∑ x ∈ Finset.univ.erase i, (if ε x then h' x else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, hh']
  simp

private def gowersFace {q : ℕ} (i : Fin q) (b : Bool)
    (a : (Fin q → Bool) → ℤ → ℂ) : (Fin q → Bool) → ℤ → ℂ :=
  fun ε => a (Function.update ε i b)

private def otherBox (q N : ℕ) (i : Fin q) : Finset (Fin q → ℤ) :=
  Fintype.piFinset (fun j : Fin q =>
    if j = i then ({0} : Finset ℤ) else Finset.Ioo (-(N : ℤ)) (N : ℤ))

private def halfProd {q : ℕ} (N : ℕ) (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (b : Bool) (h' : Fin q → ℤ) (m : ℤ) : ℂ :=
  ∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ε i = b),
    conjPow (boolCard ε) (truncSeq N (a ε) (m + boolDot ε h'))

private def halfSum {q : ℕ} (N : ℕ) (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (b : Bool) (h' : Fin q → ℤ) : ℂ :=
  ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), halfProd N a i b h' m

private lemma piFinset_split_coord {q N : ℕ} (i : Fin q) (G : (Fin q → ℤ) → ℂ) :
    ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)), G h =
      ∑ h' ∈ otherBox q N i,
        ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), G (Function.update h' i v) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Function.update p.1 i p.2) ?_ ?_ ?_ ?_
  · rintro ⟨h', v⟩ hp
    rw [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hp.2
    · have h1 := (Fintype.mem_piFinset.mp hp.1) j
      simpa [hji, Function.update_of_ne hji] using h1
  · rintro ⟨h₁, v₁⟩ hp₁ ⟨h₂, v₂⟩ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have hv : v₁ = v₂ := by
      have := congrFun heq i
      simpa using this
    have hh : h₁ = h₂ := by
      ext j
      by_cases hji : j = i
      · subst hji
        have h10 : h₁ j = 0 := by
          have := (Fintype.mem_piFinset.mp hp₁.1) j
          simpa using this
        have h20 : h₂ j = 0 := by
          have := (Fintype.mem_piFinset.mp hp₂.1) j
          simpa using this
        rw [h10, h20]
      · have := congrFun heq j
        simpa [Function.update_of_ne hji] using this
    exact Prod.ext hh hv
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    refine ⟨(Function.update h i 0, h i), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨?_, hh i⟩
      rw [otherBox, Fintype.mem_piFinset]
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hh j]
    · ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
  · intros; rfl

private lemma halfProd_true_eq_zero_of_not_mem {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (h' : Fin q → ℤ) (hh' : h' i = 0) (m : ℤ)
    (hm : m ∉ Finset.Icc (1 : ℤ) (N : ℤ)) :
    halfProd N a i true h' m = 0 := by
  unfold halfProd
  let ei : Fin q → Bool := Function.update (fun _ => false) i true
  refine Finset.prod_eq_zero (i := ei) ?_ ?_
  · simp [ei]
  · have hdot : boolDot ei h' = 0 := by
      dsimp [ei]
      rw [boolDot_update_bool_of_zero _ _ _ hh', boolDot_false]
    rw [hdot, add_zero]
    have htr : truncSeq N (a ei) m = 0 := by
      unfold truncSeq
      rw [Finset.mem_Icc] at hm
      simp [hm]
    rw [htr, conjPow_zero_arg]

private lemma gowersInner_factor_coord {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ) (i : Fin q) :
    gowersInner q N a =
      ((N : ℂ) ^ (q + 1))⁻¹ *
        ∑ h' ∈ otherBox q N i, halfSum N a i false h' * halfSum N a i true h' := by
  unfold gowersInner
  congr 1
  calc
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (a ε) (n + boolDot ε h))
      = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ h' ∈ otherBox q N i,
            ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
              (halfProd N a i false h' n * halfProd N a i true h' (n + v)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [piFinset_split_coord i]
          refine Finset.sum_congr rfl fun h' hh' => ?_
          have hh'0 : h' i = 0 := by
            have := (Fintype.mem_piFinset.mp hh') i
            simpa using this
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun ε : Fin q → Bool => ε i = false)]
          have hfilt : Finset.univ.filter (fun ε : Fin q → Bool => ¬(ε i = false)) =
              Finset.univ.filter (fun ε : Fin q → Bool => ε i = true) := by
            ext ε; simp
          rw [hfilt]
          congr 1
          · refine Finset.prod_congr rfl fun ε hε => ?_
            have hεi : ε i = false := (Finset.mem_filter.mp hε).2
            rw [boolDot_update_coord ε h' i hh'0 v, hεi]
            simp
          · refine Finset.prod_congr rfl fun ε hε => ?_
            have hεi : ε i = true := (Finset.mem_filter.mp hε).2
            rw [boolDot_update_coord ε h' i hh'0 v, hεi]
            simp [add_assoc, add_comm]
    _ = ∑ h' ∈ otherBox q N i,
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (halfProd N a i false h' n *
              ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), halfProd N a i true h' (n + v)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h' _ => ?_
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ h' ∈ otherBox q N i, halfSum N a i false h' * halfSum N a i true h' := by
          refine Finset.sum_congr rfl fun h' hh' => ?_
          have hh'0 : h' i = 0 := by
            have := (Fintype.mem_piFinset.mp hh') i
            simpa using this
          have hshift : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), halfProd N a i true h' (n + v) =
                halfSum N a i true h' := by
            intro n hn
            rw [Finset.mem_Icc] at hn
            unfold halfSum
            rw [← Finset.sum_filter_of_ne (p := fun v => n + v ∈ Finset.Icc (1 : ℤ) (N : ℤ))]
            · refine Finset.sum_bij (fun v _ => n + v) ?_ ?_ ?_ ?_
              · intro v hv
                exact (Finset.mem_filter.mp hv).2
              · intro v₁ _ v₂ _ hEq
                omega
              · intro m hm
                rw [Finset.mem_Icc] at hm
                refine ⟨m - n, ?_, by omega⟩
                rw [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
                omega
              · intros; rfl
            · intro v _ hnz
              by_contra hnot
              exact hnz (halfProd_true_eq_zero_of_not_mem a i h' hh'0 (n + v) hnot)
          have : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              halfProd N a i false h' n *
                ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), halfProd N a i true h' (n + v) =
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                halfProd N a i false h' n * halfSum N a i true h' := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hshift n hn]
          rw [this, ← Finset.sum_mul]
          rfl

private lemma halfSum_face_false {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (h' : Fin q → ℤ) (hh' : h' i = 0) :
    halfSum N (gowersFace i false a) i false h' = halfSum N a i false h' ∧
    halfSum N (gowersFace i false a) i true h' = starRingEnd ℂ (halfSum N a i false h') := by
  refine ⟨?_, ?_⟩
  · unfold halfSum halfProd gowersFace
    refine Finset.sum_congr rfl fun m _ => Finset.prod_congr rfl fun ε hε => ?_
    have hεi : ε i = false := (Finset.mem_filter.mp hε).2
    have hup : Function.update ε i false = ε := by
      ext j; by_cases hji : j = i <;> simp [hji, hεi]
    rw [hup]
  · unfold halfSum halfProd gowersFace
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_prod]
    symm
    refine Finset.prod_bij (fun ε _ => Function.update ε i true) ?_ ?_ ?_ ?_
    · intro ε _; simp
    · intro ε₁ hε₁ ε₂ hε₂ hEq
      have h1 : ε₁ i = false := (Finset.mem_filter.mp hε₁).2
      have h2 : ε₂ i = false := (Finset.mem_filter.mp hε₂).2
      ext j
      by_cases hji : j = i
      · subst hji; rw [h1, h2]
      · have := congrFun hEq j
        simpa [Function.update_of_ne hji] using this
    · intro ε hε
      have hεi : ε i = true := (Finset.mem_filter.mp hε).2
      refine ⟨Function.update ε i false, by simp, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [hεi]
      · simp [Function.update_of_ne hji]
    · intro ε hε
      have hεi : ε i = false := (Finset.mem_filter.mp hε).2
      have hup : Function.update (Function.update ε i true) i false = ε := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hεi]
        · simp [Function.update_of_ne hji]
      rw [hup, boolCard_update_true ε i hεi, conjPow_succ,
        boolDot_update_bool_of_zero ε h' i hh' true]

private lemma halfSum_face_true {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (h' : Fin q → ℤ) (hh' : h' i = 0) :
    halfSum N (gowersFace i true a) i true h' = halfSum N a i true h' ∧
    halfSum N (gowersFace i true a) i false h' = starRingEnd ℂ (halfSum N a i true h') := by
  refine ⟨?_, ?_⟩
  · unfold halfSum halfProd gowersFace
    refine Finset.sum_congr rfl fun m _ => Finset.prod_congr rfl fun ε hε => ?_
    have hεi : ε i = true := (Finset.mem_filter.mp hε).2
    have hup : Function.update ε i true = ε := by
      ext j; by_cases hji : j = i <;> simp [hji, hεi]
    rw [hup]
  · unfold halfSum halfProd gowersFace
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_prod]
    refine Finset.prod_bij (fun ε _ => Function.update ε i true) ?_ ?_ ?_ ?_
    · intro ε _; simp
    · intro ε₁ hε₁ ε₂ hε₂ hEq
      have h1 : ε₁ i = false := (Finset.mem_filter.mp hε₁).2
      have h2 : ε₂ i = false := (Finset.mem_filter.mp hε₂).2
      ext j
      by_cases hji : j = i
      · subst hji; rw [h1, h2]
      · have := congrFun hEq j
        simpa [Function.update_of_ne hji] using this
    · intro ε hε
      have hεi : ε i = true := (Finset.mem_filter.mp hε).2
      refine ⟨Function.update ε i false, by simp, ?_⟩
      ext j
      by_cases hji : j = i
      · subst hji; simp [hεi]
      · simp [Function.update_of_ne hji]
    · intro ε hε
      have hεi : ε i = false := (Finset.mem_filter.mp hε).2
      rw [boolCard_update_true ε i hεi, conjPow_succ,
        boolDot_update_bool_of_zero ε h' i hh' true]
      simp

private lemma gowersInner_face_eq_ofReal {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ)
    (i : Fin q) (b : Bool) :
    gowersInner q N (gowersFace i b a) =
      (((N : ℝ) ^ (q + 1))⁻¹ *
        ∑ h' ∈ otherBox q N i, ‖halfSum N a i b h'‖ ^ 2 : ℝ) := by
  rw [gowersInner_factor_coord _ i]
  have hNcast : ((N : ℂ) ^ (q + 1))⁻¹ = ((((N : ℝ) ^ (q + 1))⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hNcast]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun h' hh' => ?_
  have hh'0 : h' i = 0 := by
    have := (Fintype.mem_piFinset.mp hh') i
    simpa using this
  cases b
  · obtain ⟨h1, h2⟩ := halfSum_face_false a i h' hh'0
    rw [h1, h2, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  · obtain ⟨h1, h2⟩ := halfSum_face_true a i h' hh'0
    rw [h1, h2, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl

private lemma gowersBoxSum_nonneg_all (q N : ℕ) (hq : 1 ≤ q) (f : ℤ → ℂ) :
    (gowersBoxSum q N f).im = 0 ∧ 0 ≤ (gowersBoxSum q N f).re := by
  let i0 : Fin q := ⟨0, by omega⟩
  have heq := gowersInner_face_eq_ofReal (q := q) (N := N) (fun _ => f) i0 false
  have hface : gowersFace i0 false (fun _ => f) = (fun _ => f) := rfl
  rw [hface, gowersInner_const] at heq
  rw [heq]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  positivity

/-- Lemma 7(a)(i): Non-negativity and reality of the Gowers box sum `‖a‖_{U^q([1,N])}^{2^q}`
for `q ≥ 2`, and the recursive identity `(14)`. -/
theorem lemma_7_a_nonneg (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersBoxSum q N a).im = 0 ∧ 0 ≤ (gowersBoxSum q N a).re :=
  let _ := hN
  gowersBoxSum_nonneg_all q N (by omega) a

private lemma gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (le_max_left _ _) _

private lemma gowersBoxSum_one_re (N : ℕ) (_hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersBoxSum 1 N a).re = (gowersNorm 1 N a) ^ 2 := by
  let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have heq := gowersInner_face_eq_ofReal (q := 1) (N := N) (fun _ => a) i0 false
  have hface : gowersFace i0 false (fun _ => a) = (fun _ => a) := rfl
  rw [hface, gowersInner_const] at heq
  rw [heq, Complex.ofReal_re]
  have hbox : otherBox 1 N i0 = {fun _ => 0} := by
    ext h'
    simp only [otherBox, Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro hh
      ext j
      have hj : j = i0 := Subsingleton.elim j i0
      subst hj
      simpa using hh i0
    · rintro rfl j
      have hj : j = i0 := Subsingleton.elim j i0
      subst hj
      simp
  rw [hbox, Finset.sum_singleton]
  have hfilt : Finset.univ.filter (fun ε : Fin 1 → Bool => ε i0 = false) = {fun _ => false} := by
    ext ε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hε
      ext j
      have hj : j = i0 := Subsingleton.elim j i0
      subst hj
      exact hε
    · rintro rfl; rfl
  have hhalf : halfSum N (fun _ => a) i0 false (fun _ => 0) =
      ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), a m := by
    unfold halfSum halfProd
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hfilt, Finset.prod_singleton, boolCard_false, boolDot_false, add_zero]
    rw [Finset.mem_Icc] at hm
    simp [truncSeq, conjPow, hm]
  rw [hhalf]
  have hgn : gowersNorm 1 N a = ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖ := by
    simp [gowersNorm]
  rw [hgn, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]

private lemma gowersNorm_pow_eq_boxSum_re (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersNorm q N a) ^ (2 ^ q) = (gowersBoxSum q N a).re := by
  by_cases hq1 : q = 1
  · subst hq1
    simpa using (gowersBoxSum_one_re N hN a).symm
  · have hq0 : q ≠ 0 := by omega
    have hnn := (gowersBoxSum_nonneg_all q N hq a).2
    unfold gowersNorm
    simp only [hq0, hq1, ↓reduceIte, max_eq_right hnn]
    change ((gowersBoxSum q N a).re ^ (((2 : ℝ) ^ q)⁻¹)) ^ (2 ^ q) = (gowersBoxSum q N a).re
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    have h2 : ((2 : ℝ) ^ q)⁻¹ * ((2 ^ q : ℕ) : ℝ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ (by positivity)
    rw [h2, Real.rpow_one]

private lemma norm_gowersBoxSum (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ‖gowersBoxSum q N a‖ = (gowersNorm q N a) ^ (2 ^ q) := by
  obtain ⟨him, hre⟩ := gowersBoxSum_nonneg_all q N hq a
  have hz : gowersBoxSum q N a = ((gowersBoxSum q N a).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hz, Complex.norm_real, Real.norm_of_nonneg hre, gowersNorm_pow_eq_boxSum_re q N hq hN a]

private lemma gowersInner_cs_coord {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ) (i : Fin q) :
    ‖gowersInner q N a‖ ^ 2 ≤
      ‖gowersInner q N (gowersFace i false a)‖ * ‖gowersInner q N (gowersFace i true a)‖ := by
  rw [gowersInner_factor_coord a i, gowersInner_face_eq_ofReal a i false,
    gowersInner_face_eq_ofReal a i true]
  have h1 : 0 ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ∑ h' ∈ otherBox q N i, ‖halfSum N a i false h'‖ ^ 2 := by
    positivity
  have h2 : 0 ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ∑ h' ∈ otherBox q N i, ‖halfSum N a i true h'‖ ^ 2 := by
    positivity
  rw [Complex.norm_real, Real.norm_of_nonneg h1, Complex.norm_real, Real.norm_of_nonneg h2]
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  have hcs : (‖∑ h' ∈ otherBox q N i, halfSum N a i false h' * halfSum N a i true h'‖) ^ 2 ≤
      (∑ h' ∈ otherBox q N i, ‖halfSum N a i false h'‖ ^ 2) *
        (∑ h' ∈ otherBox q N i, ‖halfSum N a i true h'‖ ^ 2) := by
    have htr : ‖∑ h' ∈ otherBox q N i, halfSum N a i false h' * halfSum N a i true h'‖ ≤
        ∑ h' ∈ otherBox q N i, ‖halfSum N a i false h'‖ * ‖halfSum N a i true h'‖ := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun h' _ => ?_
      rw [norm_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  calc
    (((N : ℝ) ^ (q + 1))⁻¹) ^ 2 *
        ‖∑ h' ∈ otherBox q N i, halfSum N a i false h' * halfSum N a i true h'‖ ^ 2
      ≤ (((N : ℝ) ^ (q + 1))⁻¹) ^ 2 *
          ((∑ h' ∈ otherBox q N i, ‖halfSum N a i false h'‖ ^ 2) *
            (∑ h' ∈ otherBox q N i, ‖halfSum N a i true h'‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (((N : ℝ) ^ (q + 1))⁻¹ * ∑ h' ∈ otherBox q N i, ‖halfSum N a i false h'‖ ^ 2) *
          (((N : ℝ) ^ (q + 1))⁻¹ * ∑ h' ∈ otherBox q N i, ‖halfSum N a i true h'‖ ^ 2) := by
        ring

private def gowersPatch {q : ℕ} (k : ℕ) (η : Fin k → Bool)
    (a : (Fin q → Bool) → ℤ → ℂ) : (Fin q → Bool) → ℤ → ℂ :=
  fun ε => a (fun j => if h : j.val < k then η ⟨j.val, h⟩ else ε j)

private lemma prod_fin_succ_bool {R : Type*} [CommMonoid R] {k : ℕ}
    (F : (Fin (k + 1) → Bool) → R) :
    ∏ η : Fin (k + 1) → Bool, F η =
      ∏ η' : Fin k → Bool, (F (Fin.snoc η' false) * F (Fin.snoc η' true)) := by
  let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
    Fin.snocEquiv (fun _ : Fin (k + 1) => Bool)
  rw [← Equiv.prod_comp e F, Fintype.prod_prod_type, Fintype.prod_bool]
  have h1 : (∏ x : Fin k → Bool, F (e (true, x))) =
      ∏ η' : Fin k → Bool, F (Fin.snoc η' true) := rfl
  have h2 : (∏ x : Fin k → Bool, F (e (false, x))) =
      ∏ η' : Fin k → Bool, F (Fin.snoc η' false) := rfl
  rw [h1, h2, mul_comm, Finset.prod_mul_distrib]

private lemma gowersInner_patch_bound {q N : ℕ} (a : (Fin q → Bool) → ℤ → ℂ) :
    ∀ k : ℕ, k ≤ q →
      ‖gowersInner q N a‖ ^ (2 ^ k) ≤
        ∏ η : Fin k → Bool, ‖gowersInner q N (gowersPatch k η a)‖ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, pow_one]
    let η0 : Fin 0 → Bool := default
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {η0} := by
      ext η
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim η η0
    rw [huniv, Finset.prod_singleton]
    have hp : gowersPatch 0 η0 a = a := by
      ext ε n
      simp [gowersPatch]
    rw [hp]
  | succ k ih =>
    intro hk
    have hkq : k ≤ q := Nat.le_of_succ_le hk
    have h1 := pow_le_pow_left₀ (by positivity) (ih hkq) 2
    rw [← pow_mul, ← pow_succ, ← Finset.prod_pow] at h1
    refine h1.trans ?_
    rw [prod_fin_succ_bool]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun η' _ => ?_
    let ik : Fin q := ⟨k, hk⟩
    have hcs := gowersInner_cs_coord (N := N) (gowersPatch k η' a) ik
    have hface_eq : ∀ b : Bool,
        gowersFace ik b (gowersPatch k η' a) = gowersPatch (k + 1) (Fin.snoc η' b) a := by
      intro b
      ext ε n
      unfold gowersFace gowersPatch
      congr 1
      ext j
      by_cases hjk : j.val < k
      · have hjk1 : j.val < k + 1 := Nat.lt_succ_of_lt hjk
        simp only [hjk, hjk1, ↓reduceDIte]
        have hcast : (⟨j.val, hjk1⟩ : Fin (k + 1)) = (⟨j.val, hjk⟩ : Fin k).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      · by_cases hjeq : j.val = k
        · have hjik : j = ik := Fin.ext hjeq
          subst hjik
          have hjk1 : ik.val < k + 1 := by dsimp [ik]; omega
          simp only [hjk, hjk1, ↓reduceDIte, Function.update_self]
          have hlast : (⟨ik.val, hjk1⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
          rw [hlast, Fin.snoc_last]
        · have hjk1 : ¬(j.val < k + 1) := by omega
          have hjne : j ≠ ik := fun h => hjeq (congrArg Fin.val h)
          simp [hjk, hjk1, Function.update_of_ne hjne]
    rw [hface_eq false, hface_eq true] at hcs
    exact hcs

private lemma gowersInner_gcs_all (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖gowersInner q N a‖ ≤ ∏ ε : Fin q → Bool, gowersNorm q N (a ε) := by
  have hb := gowersInner_patch_bound (N := N) a q le_rfl
  have hrhs : (∏ η : Fin q → Bool, ‖gowersInner q N (gowersPatch q η a)‖) =
      (∏ ε : Fin q → Bool, gowersNorm q N (a ε)) ^ (2 ^ q) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun η _ => ?_
    have hp : gowersPatch q η a = fun _ => a η := by
      ext ε n
      unfold gowersPatch
      congr 1
      ext j
      simp [j.isLt]
    rw [hp, gowersInner_const, norm_gowersBoxSum q N hq hN (a η)]
  rw [hrhs] at hb
  exact le_of_pow_le_pow_left₀ (by positivity)
    (Finset.prod_nonneg fun _ _ => gowersNorm_nonneg _ _ _) hb

/-- Lemma 7(a)(ii): Gowers–Cauchy–Schwarz inequality `(9)` for `q ≥ 2`. -/
theorem lemma_7_a_gcs (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (a : (Fin q → Bool) → ℤ → ℂ) :
    ‖((N : ℂ) ^ (q + 1))⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (a ε) (n + boolDot ε h))‖
      ≤ ∏ ε : Fin q → Bool, gowersNorm q N (a ε) :=
  gowersInner_gcs_all q N (by omega) hN a

/-- Lemma 7(a)(iii): Triangle inequality for `‖·‖_{U^q([1, N])}` (`q ≥ 1`). -/
theorem lemma_7_a_triangle (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a b : ℤ → ℂ) :
    gowersNorm q N (fun n => a n + b n) ≤ gowersNorm q N a + gowersNorm q N b := by
  let c : Bool → ℤ → ℂ := fun s => if s then b else a
  have htr_add : ∀ m : ℤ, truncSeq N (fun n => a n + b n) m =
      ∑ s : Bool, truncSeq N (c s) m := by
    intro m
    rw [Fintype.sum_bool]
    have hct : c true = b := rfl
    have hcf : c false = a := rfl
    rw [hct, hcf]
    unfold truncSeq
    split_ifs <;> simp [add_comm]
  have hexpand : gowersBoxSum q N (fun n => a n + b n) =
      ∑ choice : (Fin q → Bool) → Bool, gowersInner q N (fun ε => c (choice ε)) := by
    unfold gowersBoxSum gowersInner
    rw [← Finset.mul_sum]
    congr 1
    calc
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
          ∏ ε : Fin q → Bool,
            conjPow (boolCard ε) (truncSeq N (fun m => a m + b m) (n + boolDot ε h))
        = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∑ choice : (Fin q → Bool) → Bool,
                ∏ ε : Fin q → Bool,
                  conjPow (boolCard ε) (truncSeq N (c (choice ε)) (n + boolDot ε h)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun h _ => ?_
            have hprod : (∏ ε : Fin q → Bool,
                conjPow (boolCard ε) (truncSeq N (fun m => a m + b m) (n + boolDot ε h))) =
                ∏ ε : Fin q → Bool,
                  ∑ s : Bool, conjPow (boolCard ε) (truncSeq N (c s) (n + boolDot ε h)) := by
              refine Finset.prod_congr rfl fun ε _ => ?_
              rw [htr_add, Fintype.sum_bool, Fintype.sum_bool, conjPow_add]
            rw [hprod, Fintype.prod_sum]
      _ = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ choice : (Fin q → Bool) → Bool,
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ∏ ε : Fin q → Bool,
                  conjPow (boolCard ε) (truncSeq N (c (choice ε)) (n + boolDot ε h)) := by
            refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
      _ = ∑ choice : (Fin q → Bool) → Bool,
            ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ∏ ε : Fin q → Bool,
                  conjPow (boolCard ε) (truncSeq N (c (choice ε)) (n + boolDot ε h)) :=
            Finset.sum_comm
  have hpow : (gowersNorm q N (fun n => a n + b n)) ^ (2 ^ q) ≤
      (gowersNorm q N a + gowersNorm q N b) ^ (2 ^ q) := by
    rw [← norm_gowersBoxSum q N hq hN, hexpand]
    calc
      ‖∑ choice : (Fin q → Bool) → Bool, gowersInner q N (fun ε => c (choice ε))‖
        ≤ ∑ choice : (Fin q → Bool) → Bool, ‖gowersInner q N (fun ε => c (choice ε))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ choice : (Fin q → Bool) → Bool,
            ∏ ε : Fin q → Bool, gowersNorm q N (c (choice ε)) := by
          refine Finset.sum_le_sum fun choice _ => gowersInner_gcs_all q N hq hN _
      _ = ∏ _ε : Fin q → Bool, ∑ s : Bool, gowersNorm q N (c s) :=
          (Fintype.prod_sum (fun (_ : Fin q → Bool) (s : Bool) => gowersNorm q N (c s))).symm
      _ = (gowersNorm q N a + gowersNorm q N b) ^ (2 ^ q) := by
          have hsum_s : (∑ s : Bool, gowersNorm q N (c s)) =
              gowersNorm q N a + gowersNorm q N b := by
            rw [Fintype.sum_bool]
            simp [c, add_comm]
          rw [hsum_s, Finset.prod_const]
          simp [Fintype.card_fin, Fintype.card_bool]
  exact le_of_pow_le_pow_left₀ (by positivity)
    (add_nonneg (gowersNorm_nonneg _ _ _) (gowersNorm_nonneg _ _ _)) hpow

private lemma gowersBoxSum_succ (q N : ℕ) (a : ℤ → ℂ) :
    gowersBoxSum (q + 1) N a =
      (N : ℂ)⁻¹ * ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        gowersBoxSum q N (fun m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + v))) := by
  unfold gowersBoxSum
  have hNpow : ((N : ℂ) ^ (q + 2))⁻¹ = (N : ℂ)⁻¹ * ((N : ℂ) ^ (q + 1))⁻¹ := by
    rw [pow_succ', mul_inv]
  rw [hNpow, mul_assoc]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  let e : (ℤ × (Fin q → ℤ)) ≃ (Fin (q + 1) → ℤ) :=
    Fin.snocEquiv (fun _ : Fin (q + 1) => ℤ)
  let sIoo : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)
  let sBox : Finset (Fin q → ℤ) := Fintype.piFinset (fun _ : Fin q => sIoo)
  have hprod_sum :
      ∑ v ∈ sIoo, ∑ h' ∈ sBox,
        (∏ ε : Fin q → Bool,
          conjPow (boolCard ε)
            (truncSeq N (fun m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + v)))
              (n + boolDot ε h'))) =
      ∑ p ∈ sIoo ×ˢ sBox,
        (∏ ε : Fin q → Bool,
          conjPow (boolCard ε)
            (truncSeq N (fun m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + p.1)))
              (n + boolDot ε p.2))) :=
    (Finset.sum_product sIoo sBox
      (fun p : ℤ × (Fin q → ℤ) =>
        ∏ ε : Fin q → Bool,
          conjPow (boolCard ε)
            (truncSeq N (fun m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + p.1)))
              (n + boolDot ε p.2)))).symm
  change _ = ∑ v ∈ sIoo, ∑ h' ∈ sBox, _
  rw [hprod_sum]
  symm
  refine Finset.sum_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
  · rintro ⟨v, h'⟩ hp
    rw [Finset.mem_product] at hp
    rw [Fintype.mem_piFinset]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [sIoo] using hp.1
    · intro j0
      simpa [sIoo] using (Fintype.mem_piFinset.mp hp.2) j0
  · rintro ⟨v₁, h₁⟩ _ ⟨v₂, h₂⟩ _ hEq
    exact e.injective hEq
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    refine ⟨(h (Fin.last q), Fin.init h), ?_, Fin.snoc_init_self h⟩
    rw [Finset.mem_product]
    refine ⟨hh (Fin.last q), ?_⟩
    rw [Fintype.mem_piFinset]
    intro j0
    exact hh j0.castSucc
  · rintro ⟨v, h'⟩ _
    dsimp only
    rw [prod_fin_succ_bool]
    refine Finset.prod_congr rfl fun ε' _ => ?_
    have hcard_f : boolCard (Fin.snoc ε' false) = boolCard ε' := by
      unfold boolCard
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp
    have hcard_t : boolCard (Fin.snoc ε' true) = boolCard ε' + 1 := by
      unfold boolCard
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      simp
    have hdot_f : boolDot (Fin.snoc ε' false) (Fin.snoc h' v) = boolDot ε' h' := by
      unfold boolDot
      rw [Fin.sum_univ_castSucc]
      simp
    have hdot_t : boolDot (Fin.snoc ε' true) (Fin.snoc h' v) = boolDot ε' h' + v := by
      unfold boolDot
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hcard_f, hcard_t, hdot_f, hdot_t, conjPow_succ', ← conjPow_mul]
    congr 1
    have hmv : n + (boolDot ε' h' + v) = (n + boolDot ε' h') + v := by ring
    rw [hmv]
    by_cases hm : (1 : ℤ) ≤ n + boolDot ε' h' ∧ n + boolDot ε' h' ≤ (N : ℤ)
    · simp [truncSeq, hm]
    · have htr0 : truncSeq N a (n + boolDot ε' h') = 0 := by
        unfold truncSeq; simp [hm]
      have htr0' : truncSeq N (fun k => truncSeq N a k * starRingEnd ℂ (truncSeq N a (k + v)))
          (n + boolDot ε' h') = 0 := by
        unfold truncSeq; simp [hm]
      rw [htr0, htr0', zero_mul]

private lemma gowersNorm_pow_succ (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    (gowersNorm (q + 1) N a) ^ (2 ^ (q + 1)) =
      (N : ℝ)⁻¹ * ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (gowersNorm q N
          (fun m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + v)))) ^ (2 ^ q) := by
  rw [gowersNorm_pow_eq_boxSum_re (q + 1) N (by omega) hN a, gowersBoxSum_succ q N a]
  have hNcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hNcast, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (gowersNorm_pow_eq_boxSum_re q N hq hN _).symm

private lemma card_Ioo_neg_le_two_mul (N : ℕ) (_hN : 1 ≤ N) :
    ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ≤ 2 * (N : ℝ) := by
  rw [Int.card_Ioo]
  have h1 : ((N : ℤ) - -(N : ℤ) - 1).toNat ≤ 2 * N := by omega
  exact_mod_cast h1

/-- Lemma 7(a)(iv): Monotonicity `‖a‖_{U^q([1,N])} ≤ 2^{1/4} ‖a‖_{U^{q+1}([1,N])}` `(10)`. -/
theorem lemma_7_a_monotone (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ℤ → ℂ) :
    gowersNorm q N a ≤ Real.rpow 2 (1 / 4 : ℝ) * gowersNorm (q + 1) N a := by
  change gowersNorm q N a ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) * gowersNorm (q + 1) N a
  let c : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hc_ge_one : 1 ≤ c := Real.one_le_rpow (by norm_num) (by norm_num)
  have hc4 : c ^ 4 = (2 : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  revert a
  induction q, hq using Nat.le_induction with
  | base =>
    intro a
    let Δa : ℤ → ℤ → ℂ := fun v m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + v))
    have h1_le : (gowersNorm 1 N a) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (Δa v) := by
      have hbox1 : (gowersNorm 1 N a) ^ 2 = (gowersBoxSum 1 N a).re := by
        simpa using gowersNorm_pow_eq_boxSum_re 1 N le_rfl hN a
      rw [hbox1]
      unfold gowersBoxSum
      have hN2 : ((N : ℂ) ^ (1 + 1))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) * (N : ℂ)⁻¹ := by
        push_cast; ring
      rw [hN2, mul_assoc, Complex.re_ofReal_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_comm, Finset.mul_sum, Complex.re_sum]
      have hbij1 :
          ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε : Fin 1 → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))).re =
          ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε : Fin 1 → Bool,
                conjPow (boolCard ε) (truncSeq N a (n + boolDot ε (fun _ => v)))).re := by
        symm
        refine Finset.sum_bij (fun v _ => (fun _ : Fin 1 => v)) ?_ ?_ ?_ ?_
        · intro v hv; rw [Fintype.mem_piFinset]; intro _; exact hv
        · intro v₁ _ v₂ _ hEq; exact congrFun hEq ⟨0, Nat.zero_lt_one⟩
        · intro h hh
          rw [Fintype.mem_piFinset] at hh
          refine ⟨h ⟨0, Nat.zero_lt_one⟩, hh ⟨0, Nat.zero_lt_one⟩, ?_⟩
          ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩]
        · intros; rfl
      rw [hbij1]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (Complex.re_le_norm _).trans ?_
      have hgn1 : gowersNorm 1 N (Δa v) =
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), Δa v n‖ := by
        simp [gowersNorm]
      rw [hgn1]
      refine le_of_eq (congrArg norm (congrArg ((N : ℂ)⁻¹ * ·) ?_))
      refine Finset.sum_congr rfl fun n _ => ?_
      have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext ε
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hb : ε ⟨0, Nat.zero_lt_one⟩
        · left; ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hb]
        · right; ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hb]
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
        intro h; have := congrFun h ⟨0, Nat.zero_lt_one⟩; simp at this
      rw [huniv1, Finset.prod_pair hne, boolCard_false, boolDot_false, add_zero]
      have hct : boolCard (fun _ : Fin 1 => true) = 1 := by simp [boolCard]
      have hdt : boolDot (fun _ : Fin 1 => true) (fun _ => v) = v := by simp [boolDot]
      rw [hct, hdt]
      rfl
    have hsq := pow_le_pow_left₀ (by positivity) h1_le 2
    rw [← pow_mul] at hsq
    have hcs : (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 : ℝ) * gowersNorm 1 N (Δa v)) ^ 2 ≤
        (∑ _v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 : ℝ) ^ 2) *
          (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm 1 N (Δa v)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hrec := gowersNorm_pow_succ 1 N le_rfl hN a
    have hsum_eq : ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm 1 N (Δa v)) ^ 2 =
        (N : ℝ) * (gowersNorm 2 N a) ^ 4 := by
      have h22 : (2 : ℕ) ^ (1 + 1) = 4 := rfl
      have h21 : (2 : ℕ) ^ 1 = 2 := rfl
      rw [h22, h21] at hrec
      rw [hrec, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    have hnn4 : 0 ≤ (gowersNorm 2 N a) ^ 4 := pow_nonneg (gowersNorm_nonneg 2 N a) 4
    have h4 : (gowersNorm 1 N a) ^ 4 ≤ (c * gowersNorm 2 N a) ^ 4 := by
      calc
        (gowersNorm 1 N a) ^ 4
          ≤ ((N : ℝ)⁻¹) ^ 2 *
              (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), gowersNorm 1 N (Δa v)) ^ 2 := by
            simpa [mul_pow] using hsq
        _ ≤ ((N : ℝ)⁻¹) ^ 2 *
              (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) *
                ((N : ℝ) * (gowersNorm 2 N a) ^ 4)) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((2 * (N : ℝ)) * ((N : ℝ) * (gowersNorm 2 N a) ^ 4)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (card_Ioo_neg_le_two_mul N hN)
              (mul_nonneg hNpos.le hnn4)
        _ = 2 * (gowersNorm 2 N a) ^ 4 := by
            field_simp [hNpos.ne']
        _ = (c * gowersNorm 2 N a) ^ 4 := by
            rw [mul_pow, hc4]
    exact le_of_pow_le_pow_left₀ (by decide)
      (mul_nonneg hc_nonneg (gowersNorm_nonneg _ _ _)) h4
  | succ q hq ih =>
    intro a
    let Δa : ℤ → ℤ → ℂ := fun v m => truncSeq N a m * starRingEnd ℂ (truncSeq N a (m + v))
    have hrec1 := gowersNorm_pow_succ q N hq hN a
    have hrec2 := gowersNorm_pow_succ (q + 1) N (by omega) hN a
    have hcs : (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (1 : ℝ) * (gowersNorm q N (Δa v)) ^ (2 ^ q)) ^ 2 ≤
        (∑ _v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (1 : ℝ) ^ 2) *
          (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), ((gowersNorm q N (Δa v)) ^ (2 ^ q)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_rec2 : ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          (gowersNorm (q + 1) N (Δa v)) ^ (2 ^ (q + 1)) =
        (N : ℝ) * (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) := by
      rw [hrec2, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    have hih_sum : ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
          ((gowersNorm q N (Δa v)) ^ (2 ^ q)) ^ 2 ≤
        c ^ (2 ^ (q + 1)) * ((N : ℝ) * (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2))) := by
      have hstep : ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            ((gowersNorm q N (Δa v)) ^ (2 ^ q)) ^ 2 ≤
          ∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
            c ^ (2 ^ (q + 1)) * (gowersNorm (q + 1) N (Δa v)) ^ (2 ^ (q + 1)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← pow_mul, ← pow_succ, ← mul_pow]
        exact pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) (ih (Δa v)) _
      refine hstep.trans ?_
      rw [← Finset.mul_sum, hsum_rec2]
    have h2_le_c : (2 : ℝ) ≤ c ^ (2 ^ (q + 1)) := by
      rw [← hc4]
      have h4le : 4 ≤ 2 ^ (q + 1) := by
        calc 4 = 2 ^ (1 + 1) := rfl
          _ ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact pow_le_pow_right₀ hc_ge_one h4le
    have hnn_next : 0 ≤ (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) :=
      pow_nonneg (gowersNorm_nonneg (q + 2) N a) _
    have hpow : (gowersNorm (q + 1) N a) ^ (2 ^ (q + 2)) ≤
        (c * gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) := by
      have hexp : 2 ^ (q + 2) = 2 ^ (q + 1) * 2 := by rw [pow_succ]
      calc
        (gowersNorm (q + 1) N a) ^ (2 ^ (q + 2))
          = ((gowersNorm (q + 1) N a) ^ (2 ^ (q + 1))) ^ 2 := by rw [hexp, pow_mul]
        _ = ((N : ℝ)⁻¹) ^ 2 *
              (∑ v ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ), (gowersNorm q N (Δa v)) ^ (2 ^ q)) ^ 2 := by
            rw [hrec1, mul_pow]
        _ ≤ ((N : ℝ)⁻¹) ^ 2 *
              (((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) *
                (c ^ (2 ^ (q + 1)) * ((N : ℝ) * (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2))))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hcs.trans (mul_le_mul_of_nonneg_left hih_sum (by positivity))
        _ ≤ ((N : ℝ)⁻¹) ^ 2 *
              ((2 * (N : ℝ)) *
                (c ^ (2 ^ (q + 1)) * ((N : ℝ) * (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2))))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (card_Ioo_neg_le_two_mul N hN)
              (mul_nonneg (pow_nonneg hc_nonneg _) (mul_nonneg hNpos.le hnn_next))
        _ = 2 * c ^ (2 ^ (q + 1)) * (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) := by
            field_simp [hNpos.ne']
        _ ≤ c ^ (2 ^ (q + 1)) * c ^ (2 ^ (q + 1)) *
              (gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2_le_c (pow_nonneg hc_nonneg _)) hnn_next
        _ = (c * gowersNorm (q + 2) N a) ^ (2 ^ (q + 2)) := by
            rw [mul_pow, ← pow_add, ← two_mul, mul_comm 2, ← hexp]
    exact le_of_pow_le_pow_left₀ (by positivity)
      (mul_nonneg hc_nonneg (gowersNorm_nonneg _ _ _)) hpow

private lemma card_piFinset_Ioo_le (q N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ))).card : ℝ) ≤
      (2 : ℝ) ^ q * (N : ℝ) ^ q := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  calc
    ((Finset.Ioo (-(N : ℤ)) (N : ℤ)).card : ℝ) ^ q
      ≤ (2 * (N : ℝ)) ^ q := pow_le_pow_left₀ (by positivity) (card_Ioo_neg_le_two_mul N hN) q
    _ = (2 : ℝ) ^ q * (N : ℝ) ^ q := mul_pow _ _ _

/-! ### Section 2: Asymmetric single-slot `L^1`-stability (Lemma 7(b)) -/

private theorem lemma_7_b_core (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N)
    (M : ℝ) (hM : 0 ≤ M) (a b : ℤ → ℂ)
    (ha : ∀ n, (1 : ℤ) ≤ n → n ≤ (N : ℤ) → ‖a n‖ ≤ M) :
    gowersNorm q N a ≤ Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ)) * M ∧
    (gowersNorm q N a) ^ (2 ^ q)
      ≤ gowersNorm q N b * (gowersNorm q N a) ^ (2 ^ q - 1) +
        (2 : ℝ) ^ q * M ^ (2 ^ q - 1) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
  have htr_le : ∀ m : ℤ, ‖truncSeq N a m‖ ≤ M := by
    intro m
    unfold truncSeq
    split_ifs with hm
    · exact ha m hm.1 hm.2
    · simpa using hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard_Icc : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ) = (N : ℝ) := by
    rw [Int.card_Icc]
    have : ((N : ℤ) + 1 - 1).toNat = N := by omega
    rw [this]
  have hcard_bool : Fintype.card (Fin q → Bool) = 2 ^ q := by
    simp [Fintype.card_fin, Fintype.card_bool]
  refine ⟨?_, ?_⟩
  · change gowersNorm q N a ≤ ((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) * M
    have hpow : (gowersNorm q N a) ^ (2 ^ q) ≤
        (((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) * M) ^ (2 ^ q) := by
      rw [← norm_gowersBoxSum q N hq hN a]
      unfold gowersBoxSum
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hsum_le :
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))‖ ≤
            (N : ℝ) * ((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))‖ ≤
              ((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q) := by
          intro n _
          refine (norm_sum_le _ _).trans ?_
          have h2 : ∀ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ‖∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))‖ ≤
                M ^ (2 ^ q) := by
            intro h _
            rw [norm_prod]
            calc
              ∏ ε : Fin q → Bool, ‖conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))‖
                ≤ ∏ _ε : Fin q → Bool, M := by
                  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ε _ => ?_
                  rw [norm_conjPow]
                  exact htr_le _
              _ = M ^ (2 ^ q) := by
                  rw [Finset.prod_const, Finset.card_univ, hcard_bool]
          refine (Finset.sum_le_sum h2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (card_piFinset_Ioo_le q N hN) (pow_nonneg hM _)
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
        exact le_of_eq (by ring)
      calc
        ((N : ℝ) ^ (q + 1))⁻¹ *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))‖
          ≤ ((N : ℝ) ^ (q + 1))⁻¹ * ((N : ℝ) * ((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 : ℝ) ^ q * M ^ (2 ^ q) := by
            rw [pow_succ']
            field_simp [hNpos.ne']
        _ = (((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) * M) ^ (2 ^ q) := by
            rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
            have hexp : ((q : ℝ) / (2 ^ q : ℝ)) * ((2 ^ q : ℕ) : ℝ) = (q : ℝ) := by
              push_cast
              exact div_mul_cancel₀ _ (by positivity)
            rw [hexp, Real.rpow_natCast]
    exact le_of_pow_le_pow_left₀ (by positivity) (by positivity) hpow
  · let ε₀ : Fin q → Bool := fun _ => false
    let slot0 : (ℤ → ℂ) → (Fin q → Bool) → ℤ → ℂ :=
      fun f ε => if ε = ε₀ then f else a
    have hsplit : gowersBoxSum q N a =
        gowersInner q N (slot0 b) + gowersInner q N (slot0 (fun m => a m - b m)) := by
      unfold gowersBoxSum gowersInner
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      conv_rhs =>
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
        arg 2
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      have herase : ∀ f : ℤ → ℂ,
          ∏ x ∈ Finset.univ.erase ε₀,
            conjPow (boolCard x) (truncSeq N (slot0 f x) (n + boolDot x h)) =
          ∏ x ∈ Finset.univ.erase ε₀,
            conjPow (boolCard x) (truncSeq N a (n + boolDot x h)) := by
        intro f
        refine Finset.prod_congr rfl fun x hx => ?_
        have hne : x ≠ ε₀ := Finset.ne_of_mem_erase hx
        simp [slot0, hne]
      rw [herase b, herase (fun m => a m - b m), ← add_mul]
      congr 1
      have htr_split : truncSeq N a (n + boolDot ε₀ h) =
          truncSeq N b (n + boolDot ε₀ h) +
            truncSeq N (fun m => a m - b m) (n + boolDot ε₀ h) := by
        unfold truncSeq
        split_ifs <;> simp
      have hc0 : boolCard ε₀ = 0 := boolCard_false
      simp only [slot0, ↓reduceIte, hc0, conjPow, Nat.zero_mod]
      exact htr_split
    rw [← norm_gowersBoxSum q N hq hN a, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (gowersInner_gcs_all q N hq hN (slot0 b)).trans ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀)]
      have h0 : slot0 b ε₀ = b := by simp [slot0]
      rw [h0]
      have her : ∏ x ∈ Finset.univ.erase ε₀, gowersNorm q N (slot0 b x) =
          (gowersNorm q N a) ^ (2 ^ q - 1) := by
        have hcongr : ∏ x ∈ Finset.univ.erase ε₀, gowersNorm q N (slot0 b x) =
            ∏ _x ∈ Finset.univ.erase ε₀, gowersNorm q N a := by
          refine Finset.prod_congr rfl fun x hx => ?_
          simp [slot0, Finset.ne_of_mem_erase hx]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ε₀),
          Finset.card_univ, hcard_bool]
      rw [her]
    · unfold gowersInner
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      have hsum_diff :
          ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ∏ ε : Fin q → Bool,
                conjPow (boolCard ε)
                  (truncSeq N (slot0 (fun m => a m - b m) ε) (n + boolDot ε h))‖ ≤
            ((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q - 1) *
              ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∏ ε : Fin q → Bool,
              conjPow (boolCard ε)
                (truncSeq N (slot0 (fun m => a m - b m) ε) (n + boolDot ε h))‖ ≤
              ‖a n - b n‖ * M ^ (2 ^ q - 1) := by
          intro h _
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ε₀), norm_mul, norm_prod]
          have hfirst : ‖conjPow (boolCard ε₀)
              (truncSeq N (slot0 (fun m => a m - b m) ε₀) (n + boolDot ε₀ h))‖ =
              ‖a n - b n‖ := by
            rw [norm_conjPow]
            have hd0 : boolDot ε₀ h = 0 := boolDot_false h
            rw [hd0, add_zero]
            rw [Finset.mem_Icc] at hn
            simp [slot0, truncSeq, hn]
          rw [hfirst]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc
            ∏ x ∈ Finset.univ.erase ε₀,
                ‖conjPow (boolCard x)
                  (truncSeq N (slot0 (fun m => a m - b m) x) (n + boolDot x h))‖
              ≤ ∏ _x ∈ Finset.univ.erase ε₀, M := by
                refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x hx => ?_
                rw [norm_conjPow]
                simp only [slot0, Finset.ne_of_mem_erase hx, ↓reduceIte]
                exact htr_le _
            _ = M ^ (2 ^ q - 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ε₀),
                  Finset.card_univ, hcard_bool]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          ((Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ))).card : ℝ) *
              (‖a n - b n‖ * M ^ (2 ^ q - 1))
            ≤ ((2 : ℝ) ^ q * (N : ℝ) ^ q) * (‖a n - b n‖ * M ^ (2 ^ q - 1)) :=
              mul_le_mul_of_nonneg_right (card_piFinset_Ioo_le q N hN) (by positivity)
          _ = (2 : ℝ) ^ q * (N : ℝ) ^ q * M ^ (2 ^ q - 1) * ‖a n - b n‖ := by ring
      calc
        ((N : ℝ) ^ (q + 1))⁻¹ *
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ∏ ε : Fin q → Bool,
                  conjPow (boolCard ε)
                    (truncSeq N (slot0 (fun m => a m - b m) ε) (n + boolDot ε h))‖
          ≤ ((N : ℝ) ^ (q + 1))⁻¹ *
              (((2 : ℝ) ^ q * (N : ℝ) ^ q) * M ^ (2 ^ q - 1) *
                ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) :=
            mul_le_mul_of_nonneg_left hsum_diff (by positivity)
        _ = (2 : ℝ) ^ q * M ^ (2 ^ q - 1) *
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖) := by
            rw [pow_succ']
            field_simp [hNpos.ne']

/-- Lemma 7(b): Uniform bound `‖a‖_{U^q} ≤ 2^{q/2^q} M`, asymmetric single-slot
`L^1`-stability `(11)` (with no uniform bound on `b`), and the symmetric specialization. -/
theorem lemma_7_b_asym_stability (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N)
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
  obtain ⟨h1, h2⟩ := lemma_7_b_core q N hq hN M hM a b ha
  refine ⟨h1, h2, fun hb => ?_⟩
  have hsub_bd : ∀ n, (1 : ℤ) ≤ n → n ≤ (N : ℤ) → ‖a n - b n‖ ≤ 2 * M := by
    intro n h1n h2n
    calc ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (ha n h1n h2n) (hb n h1n h2n)
      _ = 2 * M := by ring
  have hcore := (lemma_7_b_core q N hq hN (2 * M) (by linarith) (fun n => a n - b n) (fun _ => 0)
    hsub_bd).2
  have hgn0 : gowersNorm q N (fun _ => 0) = 0 := by
    unfold gowersNorm
    have hq0 : q ≠ 0 := by omega
    simp only [hq0, ↓reduceIte]
    split_ifs with hq1
    · simp
    · have hbox0 : gowersBoxSum q N (fun _ => 0) = 0 := by
        unfold gowersBoxSum
        suffices hinner : ∀ n h,
            (∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N (fun _ => 0) (n + boolDot ε h))) = 0 by
          simp [hinner]
        intro n h
        refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
        simp [truncSeq, conjPow]
      rw [hbox0]
      simp only [Complex.zero_re, max_self]
      exact Real.zero_rpow (inv_ne_zero (by positivity))
  rw [hgn0, zero_mul, zero_add] at hcore
  simp only [sub_zero] at hcore
  have hpow_eq : (2 : ℝ) ^ q * (2 * M) ^ (2 ^ q - 1) =
      (2 : ℝ) ^ (q + 2 ^ q - 1) * M ^ (2 ^ q - 1) := by
    rw [mul_pow, ← mul_assoc, ← pow_add]
    have hexp : q + (2 ^ q - 1) = q + 2 ^ q - 1 := by
      have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
      omega
    rw [hexp]
  rw [hpow_eq] at hcore
  have hgn_nn : 0 ≤ gowersNorm q N (fun n => a n - b n) := gowersNorm_nonneg q N _
  have hL_nn : 0 ≤ (2 : ℝ) ^ (q + 2 ^ q - 1) * M ^ (2 ^ q - 1) := by positivity
  have hR_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b n‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hrpow_le := Real.rpow_le_rpow (pow_nonneg hgn_nn _) hcore (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹)
  rw [← Real.rpow_natCast (gowersNorm q N _), ← Real.rpow_mul hgn_nn] at hrpow_le
  have hexp1 : ((2 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = 1 := by
    push_cast; exact mul_inv_cancel₀ (by positivity)
  rw [hexp1, Real.rpow_one, Real.mul_rpow hL_nn hR_nn] at hrpow_le
  exact hrpow_le

/-! ### Section 3: Host–Kra nilsequence criterion (Lemma 7(c)) -/

private lemma sum_Icc_int_toNat (N : ℕ) (G : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), G n.toNat =
      ∑ k ∈ Finset.Ico 1 (N + 1), G k := by
  symm
  refine Finset.sum_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ hEq
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    refine ⟨n.toNat, ?_, by omega⟩
    rw [Finset.mem_Ico]
    omega
  · intro k _
    simp

private lemma sum_Ico_sub_shift_one (f : ℕ → ℂ) :
    ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.Ico 1 (N + 1), f k) - (∑ k ∈ Finset.Ico 1 (N + 1), f (k + 1)) =
        f 1 - f (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ N hN ih =>
    have h1 : 1 ≤ N + 1 := by omega
    rw [Finset.sum_Ico_succ_top h1, Finset.sum_Ico_succ_top h1]
    calc
      (∑ k ∈ Finset.Ico 1 (N + 1), f k + f (N + 1)) -
          (∑ k ∈ Finset.Ico 1 (N + 1), f (k + 1) + f (N + 1 + 1))
        = ((∑ k ∈ Finset.Ico 1 (N + 1), f k) - ∑ k ∈ Finset.Ico 1 (N + 1), f (k + 1)) +
            (f (N + 1) - f (N + 2)) := by ring
      _ = (f 1 - f (N + 1)) + (f (N + 1) - f (N + 2)) := by rw [ih]
      _ = f 1 - f (N + 2) := by ring

private lemma norm_sum_Ico_shift_sub (b : ℕ → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1) (N : ℕ) :
    ∀ m : ℕ,
      ‖(∑ k ∈ Finset.Ico 1 (N + 1), b k) - (∑ k ∈ Finset.Ico 1 (N + 1), b (k + m))‖ ≤
        2 * (m : ℝ) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep :
        ‖(∑ k ∈ Finset.Ico 1 (N + 1), b (k + m)) -
          (∑ k ∈ Finset.Ico 1 (N + 1), b (k + (m + 1)))‖ ≤ 2 := by
      by_cases hN : N = 0
      · subst hN; simp
      · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
        have htel := sum_Ico_sub_shift_one (fun k => b (k + m)) N hN1
        have hcongr : ∑ k ∈ Finset.Ico 1 (N + 1), b (k + (m + 1)) =
            ∑ k ∈ Finset.Ico 1 (N + 1), b (k + 1 + m) := by
          refine Finset.sum_congr rfl fun k _ => by ring_nf
        rw [hcongr, htel]
        refine (norm_sub_le _ _).trans ?_
        linarith [hb (1 + m), hb (N + 1 + m)]
    calc
      ‖(∑ k ∈ Finset.Ico 1 (N + 1), b k) -
          (∑ k ∈ Finset.Ico 1 (N + 1), b (k + (m + 1)))‖
        = ‖((∑ k ∈ Finset.Ico 1 (N + 1), b k) - (∑ k ∈ Finset.Ico 1 (N + 1), b (k + m))) +
            ((∑ k ∈ Finset.Ico 1 (N + 1), b (k + m)) -
              (∑ k ∈ Finset.Ico 1 (N + 1), b (k + (m + 1))))‖ := by
          congr 1; ring
      _ ≤ ‖(∑ k ∈ Finset.Ico 1 (N + 1), b k) - (∑ k ∈ Finset.Ico 1 (N + 1), b (k + m))‖ +
            ‖(∑ k ∈ Finset.Ico 1 (N + 1), b (k + m)) -
              (∑ k ∈ Finset.Ico 1 (N + 1), b (k + (m + 1)))‖ := norm_add_le _ _
      _ ≤ 2 * (m : ℝ) + 2 := add_le_add ih hstep
      _ = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma lemma_7_c_case_one (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hcorr : ∀ ε > 0, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((H : ℝ) ^ 1)⁻¹ *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range H),
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin 1 → Bool,
              conjPow (boolCard ε_v)
                (a (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ < ε) :
    Tendsto (fun N : ℕ =>
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n.toNat) atTop (𝓝 0) := by
  let S : ℕ → ℂ := fun N => (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a k
  let C : ℕ → ℕ → ℂ := fun N d =>
    (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a k * starRingEnd ℂ (a (k + d))
  have hS_eq : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n.toNat = S N := by
    intro N; dsimp [S]; rw [sum_Icc_int_toNat]
  simp_rw [hS_eq]
  have hcorr1 : ∀ ε > 0, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖ < ε := by
    intro ε hε
    obtain ⟨H₀, hH₀⟩ := hcorr ε hε
    refine ⟨H₀, fun H hH => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hH₀ H hH
    refine ⟨N₀, fun N hN => ?_⟩
    have hraw := hN₀ N hN
    rw [pow_one] at hraw
    have hbij_r :
        ∑ h ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.range H),
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin 1 → Bool,
              conjPow (boolCard ε_v)
                (a (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ =
        ∑ d ∈ Finset.range H,
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin 1 → Bool,
              conjPow (boolCard ε_v)
                (a (n + boolDot ε_v (fun _ => (d : ℤ))).toNat)‖ := by
      symm
      refine Finset.sum_bij (fun d _ => (fun _ : Fin 1 => d)) ?_ ?_ ?_ ?_
      · intro d hd; rw [Fintype.mem_piFinset]; intro _; exact hd
      · intro d₁ _ d₂ _ hEq; exact congrFun hEq ⟨0, Nat.zero_lt_one⟩
      · intro h hh
        rw [Fintype.mem_piFinset] at hh
        refine ⟨h ⟨0, Nat.zero_lt_one⟩, hh ⟨0, Nat.zero_lt_one⟩, ?_⟩
        ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩]
      · intros; rfl
    rw [hbij_r] at hraw
    convert hraw using 2
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [C]
    congr 1
    rw [← sum_Icc_int_toNat N (fun k => a k * starRingEnd ℂ (a (k + d)))]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have huniv1 : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
      ext ε_v
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hb : ε_v ⟨0, Nat.zero_lt_one⟩
      · left; ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hb]
      · right; ext j; rw [Subsingleton.elim j ⟨0, Nat.zero_lt_one⟩, hb]
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h; have := congrFun h ⟨0, Nat.zero_lt_one⟩; simp at this
    rw [huniv1, Finset.prod_pair hne, boolCard_false, boolDot_false, add_zero]
    have hct : boolCard (fun _ : Fin 1 => true) = 1 := by simp [boolCard]
    have hdt : boolDot (fun _ : Fin 1 => true) (fun _ => (d : ℤ)) = (d : ℤ) := by simp [boolDot]
    rw [hct, hdt]
    have htonat : (n + (d : ℤ)).toNat = n.toNat + d := by omega
    rw [htonat]
    rfl
  have hvdc : ∀ H N : ℕ, 1 ≤ H → 1 ≤ N →
      ‖S N‖ ≤ (2 * (H : ℝ)) / (N : ℝ) +
        Real.sqrt (2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) +
          (2 * (H : ℝ)) / (N : ℝ)) := by
    intro H N hH hN
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hHneC : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
    let A : ℝ := (N : ℝ)⁻¹ *
      ∑ k ∈ Finset.Ico 1 (N + 1), ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖
    have hSN_split : S N =
        (H : ℂ)⁻¹ * (∑ h ∈ Finset.range H,
          (S N - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h))) +
        (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)) := by
      have h1 : (H : ℂ)⁻¹ * (∑ h ∈ Finset.range H,
          (S N - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h))) =
          S N - (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H,
            ((N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ hHneC, one_mul]
      have h2 : (H : ℂ)⁻¹ * ∑ h ∈ Finset.range H,
          ((N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h)) =
          (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
            ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)) := by
        simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (H : ℂ)⁻¹ (N : ℂ)⁻¹]
        exact Finset.sum_comm
      rw [h1, h2]
      ring
    have herr1 : ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H,
        (S N - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h))‖ ≤
        (2 * (H : ℝ)) / (N : ℝ) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
      have hterm : ∀ h ∈ Finset.range H,
          ‖S N - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h)‖ ≤
            (2 * (H : ℝ)) / (N : ℝ) := by
        intro h hh
        rw [Finset.mem_range] at hh
        dsimp [S]
        rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
        have hsh := norm_sum_Ico_shift_sub a ha N h
        have hhH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh.le
        calc
          (N : ℝ)⁻¹ * ‖(∑ k ∈ Finset.Ico 1 (N + 1), a k) -
              (∑ k ∈ Finset.Ico 1 (N + 1), a (k + h))‖
            ≤ (N : ℝ)⁻¹ * (2 * (H : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsh.trans (by linarith)) (by positivity)
          _ = (2 * (H : ℝ)) / (N : ℝ) := by ring
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hHpos.ne', one_mul]
    have hA_le : ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
        ((H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h))‖ ≤ A := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    have hSN_le_A : ‖S N‖ ≤ (2 * (H : ℝ)) / (N : ℝ) + A := by
      rw [hSN_split]
      exact (norm_add_le _ _).trans (add_le_add herr1 hA_le)
    have hAsq : A ^ 2 ≤
        2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) + (2 * (H : ℝ)) / (N : ℝ) := by
      have hcs : (∑ k ∈ Finset.Ico 1 (N + 1),
            (1 : ℝ) * ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖) ^ 2 ≤
          (∑ _k ∈ Finset.Ico 1 (N + 1), (1 : ℝ) ^ 2) *
            (∑ k ∈ Finset.Ico 1 (N + 1),
              ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_right, nsmul_eq_mul, mul_one] at hcs
      have hcs' : A ^ 2 ≤ (N : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico 1 (N + 1), ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2 := by
        dsimp [A]
        rw [mul_pow]
        calc
          ((N : ℝ)⁻¹) ^ 2 *
              (∑ k ∈ Finset.Ico 1 (N + 1), ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖) ^ 2
            ≤ ((N : ℝ)⁻¹) ^ 2 *
                ((N : ℝ) * ∑ k ∈ Finset.Ico 1 (N + 1),
                  ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
                ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2 := by
              field_simp [hNpos.ne']
      have hexp_sq : (N : ℝ)⁻¹ *
          ∑ k ∈ Finset.Ico 1 (N + 1), ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2 ≤
          ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
            ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
              a (k + h) * starRingEnd ℂ (a (k + h'))‖ := by
        have h1 : ∀ k : ℕ, ‖(H : ℂ)⁻¹ * ∑ h ∈ Finset.range H, a (k + h)‖ ^ 2 =
            ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
              (a (k + h) * starRingEnd ℂ (a (k + h'))).re := by
          intro k
          rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
          congr 1
          rw [← Complex.normSq_eq_norm_sq]
          have hz : ((∑ h ∈ Finset.range H, a (k + h)) *
              starRingEnd ℂ (∑ h' ∈ Finset.range H, a (k + h'))).re =
              Complex.normSq (∑ h ∈ Finset.range H, a (k + h)) := by
            rw [Complex.mul_conj, Complex.ofReal_re]
          rw [← hz, map_sum, Finset.sum_mul, Complex.re_sum]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum, Complex.re_sum]
        simp_rw [h1, ← Finset.mul_sum]
        rw [← mul_assoc, mul_comm (N : ℝ)⁻¹, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_comm]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun h' _ => ?_
        have hre_eq : (N : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
            (a (k + h) * starRingEnd ℂ (a (k + h'))).re =
            ((N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
              a (k + h) * starRingEnd ℂ (a (k + h'))).re := by
          have : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.re_ofReal_mul, Complex.re_sum]
        rw [hre_eq]
        exact Complex.re_le_norm _
      have hpair : ∀ h ∈ Finset.range H, ∀ h' ∈ Finset.range H,
          ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
            a (k + h) * starRingEnd ℂ (a (k + h'))‖ ≤
            (if h ≤ h' then ‖C N (h' - h)‖ else 0) +
            (if h' ≤ h then ‖C N (h - h')‖ else 0) +
            (2 * (H : ℝ)) / (N : ℝ) := by
        intro h hh h' hh'
        rw [Finset.mem_range] at hh hh'
        have hbd : ∀ d : ℕ, ∀ m : ℕ, m < H →
            ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
              a (k + m) * starRingEnd ℂ (a (k + m + d))‖ ≤
              ‖C N d‖ + (2 * (H : ℝ)) / (N : ℝ) := by
          intro d m hm
          let bd : ℕ → ℂ := fun k => a k * starRingEnd ℂ (a (k + d))
          have hbd_le : ∀ k, ‖bd k‖ ≤ 1 := by
            intro k
            dsimp [bd]
            rw [norm_mul, RingHomIsometric.norm_map]
            calc
              ‖a k‖ * ‖a (k + d)‖ ≤ 1 * 1 :=
                mul_le_mul (ha k) (ha _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hdiff : ‖C N d - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), bd (k + m)‖ ≤
              (2 * (H : ℝ)) / (N : ℝ) := by
            dsimp [C, bd]
            rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
            have hsh := norm_sum_Ico_shift_sub bd hbd_le N m
            have hmH : (m : ℝ) ≤ (H : ℝ) := by exact_mod_cast hm.le
            calc
              (N : ℝ)⁻¹ * ‖(∑ k ∈ Finset.Ico 1 (N + 1), a k * starRingEnd ℂ (a (k + d))) -
                  (∑ k ∈ Finset.Ico 1 (N + 1), a (k + m) * starRingEnd ℂ (a (k + m + d)))‖
                ≤ (N : ℝ)⁻¹ * (2 * (H : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hsh.trans (by linarith)) (by positivity)
              _ = (2 * (H : ℝ)) / (N : ℝ) := by ring
          have htri : ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), bd (k + m)‖ ≤
              ‖C N d‖ + ‖C N d - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), bd (k + m)‖ := by
            have : (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), bd (k + m) =
                C N d - (C N d - (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1), bd (k + m)) := by ring
            conv_lhs => rw [this]
            exact norm_sub_le _ _
          exact htri.trans (add_le_add le_rfl hdiff)
        by_cases hle : h ≤ h'
        · have heq : ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h) * starRingEnd ℂ (a (k + h')) =
              ∑ k ∈ Finset.Ico 1 (N + 1), a (k + h) * starRingEnd ℂ (a (k + h + (h' - h))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have : k + h + (h' - h) = k + h' := by omega
            rw [this]
          rw [heq]
          have h1 := hbd (h' - h) h hh
          have hnn : 0 ≤ (if h' ≤ h then ‖C N (h - h')‖ else 0) := by split_ifs <;> positivity
          simp only [hle, ↓reduceIte]
          linarith
        · have hle' : h' ≤ h := by omega
          have hconj : (N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
              a (k + h) * starRingEnd ℂ (a (k + h')) =
              starRingEnd ℂ ((N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
                a (k + h') * starRingEnd ℂ (a (k + h' + (h - h')))) := by
            rw [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            have : k + h' + (h - h') = k + h := by omega
            rw [this, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
          rw [hconj, RingHomIsometric.norm_map]
          have h1 := hbd (h - h') h' hh'
          simp only [hle, hle', ↓reduceIte, zero_add]
          exact h1
      have htri_sum : ∀ h ∈ Finset.range H,
          ∑ h' ∈ Finset.range H, (if h ≤ h' then ‖C N (h' - h)‖ else 0) ≤
            ∑ d ∈ Finset.range H, ‖C N d‖ := by
        intro h _
        rw [← Finset.sum_filter]
        have hsub : (Finset.range H).filter (fun h' => h ≤ h') ⊆
            (Finset.range H).image (fun d => h + d) := by
          intro h' hh'
          rw [Finset.mem_filter, Finset.mem_range] at hh'
          exact Finset.mem_image.mpr ⟨h' - h, Finset.mem_range.mpr (by omega), by omega⟩
        calc
          ∑ h' ∈ (Finset.range H).filter (fun h' => h ≤ h'), ‖C N (h' - h)‖
            ≤ ∑ h' ∈ (Finset.range H).image (fun d => h + d), ‖C N (h' - h)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
          _ = ∑ d ∈ Finset.range H, ‖C N d‖ := by
              rw [Finset.sum_image (fun d₁ _ d₂ _ hEq => by omega)]
              refine Finset.sum_congr rfl fun d _ => ?_
              have : h + d - h = d := by omega
              rw [this]
      have hdouble : ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
          ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
            a (k + h) * starRingEnd ℂ (a (k + h'))‖ ≤
          2 * (H : ℝ) * (∑ d ∈ Finset.range H, ‖C N d‖) +
            ((H : ℝ) ^ 2) * ((2 * (H : ℝ)) / (N : ℝ)) := by
        calc
          ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
              ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
                a (k + h) * starRingEnd ℂ (a (k + h'))‖
            ≤ ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
                ((if h ≤ h' then ‖C N (h' - h)‖ else 0) +
                  (if h' ≤ h then ‖C N (h - h')‖ else 0) +
                  (2 * (H : ℝ)) / (N : ℝ)) :=
              Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun h' hh' => hpair h hh h' hh'
          _ = (∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
                (if h ≤ h' then ‖C N (h' - h)‖ else 0)) +
              (∑ h' ∈ Finset.range H, ∑ h ∈ Finset.range H,
                (if h' ≤ h then ‖C N (h - h')‖ else 0)) +
              ((H : ℝ) ^ 2) * ((2 * (H : ℝ)) / (N : ℝ)) := by
              simp_rw [Finset.sum_add_distrib]
              congr 1
              · congr 1
                exact Finset.sum_comm
              · simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq, mul_assoc]
          _ ≤ (∑ _h ∈ Finset.range H, ∑ d ∈ Finset.range H, ‖C N d‖) +
              (∑ _h' ∈ Finset.range H, ∑ d ∈ Finset.range H, ‖C N d‖) +
              ((H : ℝ) ^ 2) * ((2 * (H : ℝ)) / (N : ℝ)) :=
              add_le_add
                (add_le_add (Finset.sum_le_sum htri_sum) (Finset.sum_le_sum htri_sum))
                le_rfl
          _ = 2 * (H : ℝ) * (∑ d ∈ Finset.range H, ‖C N d‖) +
              ((H : ℝ) ^ 2) * ((2 * (H : ℝ)) / (N : ℝ)) := by
              simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              ring
      refine hcs'.trans (hexp_sq.trans ?_)
      calc
        ((H : ℝ) ^ 2)⁻¹ * ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
            ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Ico 1 (N + 1),
              a (k + h) * starRingEnd ℂ (a (k + h'))‖
          ≤ ((H : ℝ) ^ 2)⁻¹ *
              (2 * (H : ℝ) * (∑ d ∈ Finset.range H, ‖C N d‖) +
                ((H : ℝ) ^ 2) * ((2 * (H : ℝ)) / (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hdouble (by positivity)
        _ = 2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) + (2 * (H : ℝ)) / (N : ℝ) := by
            field_simp [hHpos.ne']
    have hA_nonneg : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hA_sqrt : A ≤ Real.sqrt (2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) +
        (2 * (H : ℝ)) / (N : ℝ)) := by
      rw [← Real.sqrt_sq hA_nonneg]
      exact Real.sqrt_le_sqrt hAsq
    linarith
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hε : 0 < δ ^ 2 / 16 := by positivity
  obtain ⟨H₀, hH₀⟩ := hcorr1 (δ ^ 2 / 16) hε
  let H : ℕ := max 1 H₀
  have hH1 : 1 ≤ H := le_max_left 1 H₀
  have hHH₀ : H₀ ≤ H := le_max_right 1 H₀
  obtain ⟨N₀, hN₀⟩ := hH₀ H hHH₀
  let N₁ : ℕ := Nat.ceil ((2 * (H : ℝ)) / min (δ / 2) (δ ^ 2 / 16)) + 1
  refine ⟨max (max 1 N₀) N₁, fun N hN => ?_⟩
  rw [dist_zero_right]
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left 1 N₀) (le_max_left _ N₁)) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_trans (le_max_right 1 N₀) (le_max_left _ N₁)) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ N₁) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  let ηmin : ℝ := min (δ / 2) (δ ^ 2 / 16)
  have hηpos : 0 < ηmin := lt_min (by positivity) hε
  have herr_lt : (2 * (H : ℝ)) / (N : ℝ) < ηmin := by
    rw [div_lt_iff₀ hNpos]
    have hlt_N1 : (2 * (H : ℝ)) / ηmin < (N₁ : ℝ) := by
      dsimp [N₁]
      push_cast
      linarith [Nat.le_ceil ((2 * (H : ℝ)) / ηmin)]
    have hN1N : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₁
    have h1 := mul_lt_mul_of_pos_right (lt_of_lt_of_le hlt_N1 hN1N) hηpos
    rw [div_mul_cancel₀ _ hηpos.ne'] at h1
    linarith
  have herr_lt1 : (2 * (H : ℝ)) / (N : ℝ) < δ / 2 :=
    lt_of_lt_of_le herr_lt (min_le_left _ _)
  have herr_lt2 : (2 * (H : ℝ)) / (N : ℝ) < δ ^ 2 / 16 :=
    lt_of_lt_of_le herr_lt (min_le_right _ _)
  have hc_lt := hN₀ N hNN₀
  have hrad_lt : 2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) +
      (2 * (H : ℝ)) / (N : ℝ) < (δ / 2) ^ 2 := by
    nlinarith
  have hsqrt_lt : Real.sqrt (2 * ((H : ℝ)⁻¹ * ∑ d ∈ Finset.range H, ‖C N d‖) +
      (2 * (H : ℝ)) / (N : ℝ)) < δ / 2 := by
    have h1 := Real.sqrt_lt_sqrt (by positivity) hrad_lt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hb := hvdc H N hH1 hN1
  linarith

/-- Lemma 7(c): Host–Kra nilsequence criterion `(12)`.
For `q = 1`, proved directly via finite van der Corput (unconditionally).
For `q ≥ 2`, proved via diagonal extraction and the typed external input `HostKraCriterionInput`. -/
theorem lemma_7_c_host_kra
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
  intro w hw1 hw2
  by_cases hq1 : q = 1
  · subst hq1
    have hweq : (fun N : ℕ =>
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n.toNat * a n.toNat) =
        (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n.toNat) := by
      ext N
      simp [hw1 rfl]
    rw [hweq]
    exact lemma_7_c_case_one a ha hcorr
  · have hq2 : 2 ≤ q := by omega
    have hwnil : IsNilsequence (q - 1) w := hw2 hq2
    let F : ℕ → ℂ := fun N =>
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n.toNat * a n.toNat
    change Tendsto F atTop (𝓝 0)
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨η, hη_pos, hfreq⟩
    simp_rw [dist_zero_right] at hfreq
    let stepN : ℕ → ℕ := fun m => Classical.choose (hfreq m)
    have hstep_ge : ∀ m, m ≤ stepN m := fun m => (Classical.choose_spec (hfreq m)).1
    have hstep_η : ∀ m, η ≤ ‖F (stepN m)‖ := fun m => (Classical.choose_spec (hfreq m)).2
    let N₀ : ℕ → ℕ := fun k => Nat.rec (stepN 1) (fun _ prev => stepN (prev + 1)) k
    have hN₀_mono : StrictMono N₀ := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      change N₀ k < stepN (N₀ k + 1)
      have := hstep_ge (N₀ k + 1)
      omega
    have hN₀_η : ∀ k, η ≤ ‖F (N₀ k)‖ := by
      intro k
      cases k with
      | zero => exact hstep_η 1
      | succ k => exact hstep_η (N₀ k + 1)
    let corrSeq : (Fin q → ℤ) → ℕ → ℂ := fun h N =>
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε_v : Fin q → Bool,
          conjPow (boolCard ε_v)
            (if 1 ≤ n + boolDot ε_v h then a (n + boolDot ε_v h).toNat else 0)
    have hcorr_bound : ∀ h N, ‖corrSeq h N‖ ≤ 1 := by
      intro h N
      by_cases hN0 : N = 0
      · subst hN0; simp [corrSeq]
      · have hNpos : (0 : ℝ) < (N : ℝ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
        dsimp [corrSeq]
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le :
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε_v : Fin q → Bool,
                conjPow (boolCard ε_v)
                  (if 1 ≤ n + boolDot ε_v h then a (n + boolDot ε_v h).toNat else 0)‖ ≤
              (N : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖∏ ε_v : Fin q → Bool,
                conjPow (boolCard ε_v)
                  (if 1 ≤ n + boolDot ε_v h then a (n + boolDot ε_v h).toNat else 0)‖ ≤ 1 := by
            intro n _
            rw [norm_prod]
            calc
              ∏ ε_v : Fin q → Bool,
                  ‖conjPow (boolCard ε_v)
                    (if 1 ≤ n + boolDot ε_v h then a (n + boolDot ε_v h).toNat else 0)‖
                ≤ ∏ _ε_v : Fin q → Bool, (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ε_v _ => ?_
                  rw [norm_conjPow]
                  split_ifs
                  · exact ha _
                  · simp
              _ = 1 := by simp
          refine (Finset.sum_le_sum h1).trans ?_
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have : ((N : ℤ) + 1 - 1).toNat = N := by omega
          rw [this]
        calc
          (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 1 := inv_mul_cancel₀ hNpos.ne'
    let K : Set ((Fin q → ℤ) → ℂ) :=
      Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)
    have hK_compact : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have hmem_K : ∀ k : ℕ, (fun h : Fin q → ℤ => corrSeq h (N₀ k)) ∈ K := by
      intro k h _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hcorr_bound h (N₀ k)
    obtain ⟨c, _, φ, hφ_mono, hφ_tend⟩ := hK_compact.tendsto_subseq hmem_K
    rw [tendsto_pi_nhds] at hφ_tend
    let Nseq : ℕ → ℕ := N₀ ∘ φ
    have hNseq_mono : StrictMono Nseq := hN₀_mono.comp hφ_mono
    have hc_cesaro : Tendsto (fun H : ℕ =>
        (((H : ℝ) ^ q)⁻¹) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖c (fun i => (h i : ℤ))‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨H₀, hH₀⟩ := hcorr (ε / 2) (half_pos hε)
      refine ⟨max 1 H₀, fun H hH => ?_⟩
      rw [dist_zero_right]
      have hHH₀ : H₀ ≤ H := le_trans (le_max_right 1 H₀) hH
      obtain ⟨M₀, hM₀⟩ := hH₀ H hHH₀
      let G : ℕ → ℝ := fun N =>
        (((H : ℝ) ^ q)⁻¹) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖corrSeq (fun i => (h i : ℤ)) N‖
      let Glim : ℝ :=
        (((H : ℝ) ^ q)⁻¹) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖c (fun i => (h i : ℤ))‖
      have hGlim_nonneg : 0 ≤ Glim := by
        dsimp [Glim]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hGlim_nonneg]
      have hG_tend : Tendsto (fun j => G (Nseq j)) atTop (𝓝 Glim) := by
        dsimp [G, Glim]
        refine Tendsto.const_mul _ (tendsto_finsetSum _ fun h _ => ?_)
        exact (hφ_tend (fun i => (h i : ℤ))).norm
      have hG_ev : ∀ᶠ j in atTop, G (Nseq j) ≤ ε / 2 := by
        rw [eventually_atTop]
        refine ⟨M₀, fun j hj => ?_⟩
        have hNj : M₀ ≤ Nseq j := le_trans hj (hNseq_mono.id_le j)
        have hraw := hM₀ (Nseq j) hNj
        have heq : G (Nseq j) =
            ((H : ℝ) ^ q)⁻¹ *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
                ‖((Nseq j : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ),
                  ∏ ε_v : Fin q → Bool,
                    conjPow (boolCard ε_v)
                      (a (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ := by
          dsimp [G, corrSeq]
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          congr 2
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_Icc] at hn
          refine Finset.prod_congr rfl fun ε_v _ => ?_
          have hdot_nn : 0 ≤ boolDot ε_v (fun i => (h i : ℤ)) := by
            unfold boolDot
            refine Finset.sum_nonneg fun i _ => ?_
            split_ifs <;> positivity
          have h1le : (1 : ℤ) ≤ n + boolDot ε_v (fun i => (h i : ℤ)) := by linarith
          simp [h1le]
        rw [heq]
        exact hraw.le
      have hle : Glim ≤ ε / 2 := le_of_tendsto hG_tend hG_ev
      linarith
    have hHK_out := hHK q hq2 a ha Nseq hNseq_mono c hφ_tend hc_cesaro w hwnil
    have hnorm_zero : Tendsto (fun j => ‖F (Nseq j)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hHK_out.norm
    have hη_le : η ≤ 0 :=
      ge_of_tendsto' hnorm_zero (fun j => hN₀_η (φ j))
    linarith

/-! ### Section 4: Multidimensional polynomial `L^2` maximal transference (Lemma 7(d)) -/

private lemma mst_maximal_summable_of_nonconst {r : ℕ} (P0 : PolyVec r)
    (c₀ : Fin r) (hc₀ : 1 ≤ (P0 c₀).natDegree)
    (F : (Fin r → ℤ) → ℝ) (hF : (Function.support F).Finite) :
    let MF : (Fin r → ℤ) → ℝ := fun v =>
      ⨆ (N : ℕ) (_ : 1 ≤ N),
        |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)|
    (∀ v (N : ℕ), 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)| ≤ MF v) ∧
    Summable (fun v : Fin r → ℤ => (MF v) ^ 2) := by
  intro MF
  let S : Finset (Fin r → ℤ) := hF.toFinset
  have hmem_S : ∀ w, F w ≠ 0 → w ∈ S := fun w hw => hF.mem_toFinset.mpr hw
  let B : ℝ := ∑ u ∈ S, |F u|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF_le_B : ∀ w, |F w| ≤ B := by
    intro w
    by_cases hw : F w = 0
    · simpa [hw] using hB_nn
    · exact Finset.single_le_sum (f := fun u => |F u|) (fun _ _ => abs_nonneg _) (hmem_S w hw)
  let d : ℕ := (P0 c₀).natDegree
  let J : (Fin r → ℤ) → Finset ℕ := fun v =>
    (S.biUnion (fun u =>
      (((P0 c₀ - Polynomial.C (u c₀ - v c₀)).roots.toFinset.image Int.toNat).filter
        (fun k => 1 ≤ k)))).filter (fun k => v + evalPolyVec P0 (k : ℤ) ∈ S)
  have hJ_card : ∀ v, (J v).card ≤ S.card * d := by
    intro v
    refine (Finset.card_filter_le _ _).trans ?_
    refine (Finset.card_biUnion_le_card_mul S _ d ?_)
    intro u _
    refine (Finset.card_filter_le _ _).trans ?_
    refine Finset.card_image_le.trans ?_
    refine (Multiset.toFinset_card_le _).trans ?_
    have hdeg : (P0 c₀ - Polynomial.C (u c₀ - v c₀)).natDegree = d :=
      Polynomial.natDegree_sub_C
    exact (Polynomial.card_roots' _).trans (le_of_eq hdeg)
  have hmem_J : ∀ (v : Fin r → ℤ) (k : ℕ), 1 ≤ k →
      F (v + evalPolyVec P0 (k : ℤ)) ≠ 0 → k ∈ J v := by
    intro v k hk hne
    have hvkS : v + evalPolyVec P0 (k : ℤ) ∈ S := hmem_S _ hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v + evalPolyVec P0 (k : ℤ), hvkS, ?_⟩, hvkS⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(k : ℤ), ?_, Int.toNat_natCast k⟩, hk⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots]
    · simp [Polynomial.IsRoot, evalPolyVec]
    · intro hzero
      have : (P0 c₀ - Polynomial.C ((v + evalPolyVec P0 (k : ℤ)) c₀ - v c₀)).natDegree = 0 := by
        rw [hzero]; simp
      rw [Polynomial.natDegree_sub_C] at this
      omega
  let U : (Fin r → ℤ) → ℝ := fun v => ∑ k ∈ J v, B * (k : ℝ)⁻¹
  have hU_nn : ∀ v, 0 ≤ U v := fun v =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hB_nn (by positivity)
  have havg_le_U : ∀ v (N : ℕ), 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)| ≤ U v := by
    intro v N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    have hreindex : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n) =
        ∑ k ∈ Finset.Ico 1 (N + 1), F (v + evalPolyVec P0 (k : ℤ)) := by
      symm
      refine Finset.sum_bij (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ hEq; omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        refine ⟨n.toNat, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intros; rfl
    rw [hreindex]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    let p : ℕ → Prop := fun k => F (v + evalPolyVec P0 (k : ℤ)) ≠ 0
    have hstep_if :
        ∑ k ∈ Finset.Ico 1 (N + 1), (N : ℝ)⁻¹ * |F (v + evalPolyVec P0 (k : ℤ))| ≤
          ∑ k ∈ Finset.Ico 1 (N + 1), (if p k then B * (k : ℝ)⁻¹ else 0) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      by_cases hne : p k
      · simp only [hne, ↓reduceIte]
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk.1
        have hkN : (k : ℝ) ≤ (N : ℝ) := by
          have : k ≤ N := by omega
          exact_mod_cast this
        have hinv : (N : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hkpos hkN
        calc
          (N : ℝ)⁻¹ * |F (v + evalPolyVec P0 (k : ℤ))|
            ≤ (k : ℝ)⁻¹ * B :=
              mul_le_mul hinv (hF_le_B _) (abs_nonneg _) (by positivity)
          _ = B * (k : ℝ)⁻¹ := mul_comm _ _
      · have h0 : F (v + evalPolyVec P0 (k : ℤ)) = 0 := by
          dsimp [p] at hne; push Not at hne; exact hne
        simp only [hne, ↓reduceIte, h0, abs_zero, mul_zero, le_rfl]
    refine hstep_if.trans ?_
    rw [← Finset.sum_filter]
    have hsub : (Finset.Ico 1 (N + 1)).filter p ⊆ J v := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Ico] at hk
      exact hmem_J v k hk.1.1 hk.2
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg hB_nn (by positivity))
  let gF : (Fin r → ℤ) → ℕ → ℝ := fun v N =>
    ⨆ (_ : 1 ≤ N), |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)|
  have hgF_eq : ∀ v N, gF v N =
      if 1 ≤ N then |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)|
      else 0 := by
    intro v N
    dsimp [gF]
    rw [ciSup_eq_ite, Real.sSup_empty]
    simp only [dite_eq_ite]
  have hgF_bdd : ∀ v, BddAbove (Set.range (gF v)) := by
    intro v
    refine ⟨U v, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [hgF_eq]
    split_ifs with hN
    · exact havg_le_U v N hN
    · exact hU_nn v
  have hle_MF : ∀ v (N : ℕ), 1 ≤ N →
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)| ≤ MF v := by
    intro v N hN
    have : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), F (v + evalPolyVec P0 n)| = gF v N := by
      rw [hgF_eq]; simp only [hN, ↓reduceIte]
    rw [this]
    exact le_ciSup (hgF_bdd v) N
  have hMF_nn : ∀ v, 0 ≤ MF v := by
    intro v
    have h0 : (0 : ℝ) = gF v 0 := by rw [hgF_eq]; simp
    rw [h0]
    exact le_ciSup (hgF_bdd v) 0
  have hMF_le_U : ∀ v, MF v ≤ U v := by
    intro v
    refine ciSup_le fun N => ?_
    change gF v N ≤ U v
    rw [hgF_eq]
    split_ifs with hN
    · exact havg_le_U v N hN
    · exact hU_nn v
  refine ⟨hle_MF, ?_⟩
  have hsq_p : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
    simp
  let C_sum : ℝ := ((S.card * d : ℕ) : ℝ) * B ^ 2 *
    ((S.card : ℝ) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)
  refine summable_of_sum_le (fun v => sq_nonneg (MF v)) (c := C_sum) fun s => ?_
  have hv_sq : ∀ v : Fin r → ℤ,
      (MF v) ^ 2 ≤ ((S.card * d : ℕ) : ℝ) * B ^ 2 * ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹ := by
    intro v
    have h1 : (MF v) ^ 2 ≤ (U v) ^ 2 :=
      pow_le_pow_left₀ (hMF_nn v) (hMF_le_U v) 2
    have hcs : (∑ k ∈ J v, (1 : ℝ) * (B * (k : ℝ)⁻¹)) ^ 2 ≤
        (∑ _k ∈ J v, (1 : ℝ) ^ 2) * (∑ k ∈ J v, (B * (k : ℝ)⁻¹) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    refine h1.trans (hcs.trans ?_)
    have hcard_le : ((J v).card : ℝ) ≤ ((S.card * d : ℕ) : ℝ) := by
      exact_mod_cast hJ_card v
    have hrw : ∑ k ∈ J v, (B * (k : ℝ)⁻¹) ^ 2 = B ^ 2 * ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrw, mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  calc
    ∑ v ∈ s, (MF v) ^ 2
      ≤ ∑ v ∈ s, ((S.card * d : ℕ) : ℝ) * B ^ 2 * ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum fun v _ => hv_sq v
    _ = ((S.card * d : ℕ) : ℝ) * B ^ 2 * ∑ v ∈ s, ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ C_sum := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let Ks : Finset ℕ := s.biUnion J
        have hswap : ∑ v ∈ s, ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹ =
            ∑ k ∈ Ks, ((s.filter (fun v => k ∈ J v)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
          calc
            ∑ v ∈ s, ∑ k ∈ J v, ((k : ℝ) ^ 2)⁻¹
              = ∑ v ∈ s, ∑ k ∈ Ks, if k ∈ J v then ((k : ℝ) ^ 2)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun v hv => ?_
                rw [← Finset.sum_filter]
                have hfeq : Ks.filter (fun k => k ∈ J v) = J v := by
                  ext k
                  simp only [Finset.mem_filter, Ks, Finset.mem_biUnion]
                  exact ⟨fun h => h.2, fun h => ⟨⟨v, hv, h⟩, h⟩⟩
                rw [hfeq]
            _ = ∑ k ∈ Ks, ∑ v ∈ s, if k ∈ J v then ((k : ℝ) ^ 2)⁻¹ else 0 := Finset.sum_comm
            _ = ∑ k ∈ Ks, ((s.filter (fun v => k ∈ J v)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹ := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap]
        have hfiber : ∀ k ∈ Ks, ((s.filter (fun v => k ∈ J v)).card : ℝ) ≤ (S.card : ℝ) := by
          intro k _
          have hsub_img : s.filter (fun v => k ∈ J v) ⊆
              S.image (fun u => u - evalPolyVec P0 (k : ℤ)) := by
            intro v hv
            rw [Finset.mem_filter] at hv
            have hvS : v + evalPolyVec P0 (k : ℤ) ∈ S := (Finset.mem_filter.mp hv.2).2
            refine Finset.mem_image.mpr ⟨v + evalPolyVec P0 (k : ℤ), hvS, ?_⟩
            abel
          have hcle : (s.filter (fun v => k ∈ J v)).card ≤ S.card :=
            (Finset.card_le_card hsub_img).trans Finset.card_image_le
          exact_mod_cast hcle
        calc
          ∑ k ∈ Ks, ((s.filter (fun v => k ∈ J v)).card : ℝ) * ((k : ℝ) ^ 2)⁻¹
            ≤ ∑ k ∈ Ks, (S.card : ℝ) * ((k : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_right (hfiber k hk) (by positivity)
          _ = (S.card : ℝ) * ∑ k ∈ Ks, ((k : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
          _ ≤ (S.card : ℝ) * ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left
                (hsq_p.sum_le_tsum Ks (fun _ _ => by positivity)) (by positivity)

/-- Lemma 7(d): Multidimensional polynomial `L^2` maximal inequality `(13)` via Calderón
transference of `MSTMaximalInput` (`[MST, Theorem C]`), with constant `C` depending only on
`r` and the degree bound `D` and `ENNReal.ofReal` inside the supremum over `N ≥ 1`. -/
theorem lemma_7_d_maximal_transfer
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
  obtain ⟨C, hC_pos, hC_mst⟩ := hMST r D hr
  refine ⟨C, hC_pos, fun {X} _ {μ} _ T P hPdeg h hh_meas hh_lp => ?_⟩
  have hh_int : Integrable (fun x => ‖h x‖ ^ 2) μ := hh_lp.norm.integrable_sq
  let P0 : PolyVec r := fun c => P c - Polynomial.C ((P c).eval 0)
  have hP0_zero : evalPolyVec P0 0 = 0 := by
    ext c; simp [evalPolyVec, P0]
  have hP0_deg : degPolyVec P0 ≤ D := by
    refine le_trans ?_ hPdeg
    unfold degPolyVec
    refine Finset.sup_le fun c _ => ?_
    dsimp [P0]
    rw [Polynomial.natDegree_sub_C]
    exact Finset.le_sup (f := fun c => (P c).natDegree) (Finset.mem_univ c)
  have hP_decomp : ∀ n : ℤ, evalPolyVec P n = evalPolyVec P 0 + evalPolyVec P0 n := by
    intro n; ext c; simp [evalPolyVec, P0]
  let A : ℕ → X → ℝ := fun N x =>
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖h (T.act (evalPolyVec P n) x)‖
  have hA_nn : ∀ N x, 0 ≤ A N x := fun N x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hA_meas : ∀ N, Measurable (A N) := by
    intro N
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun n _ => ?_
    exact hh_meas.norm.comp (T.mp (evalPolyVec P n)).measurable
  let Mfin : ℕ → X → ℝ := fun k x =>
    (Finset.Icc 1 (k + 1)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun N => A N x)
  have hMfin_nn : ∀ k x, 0 ≤ Mfin k x := by
    intro k x
    exact (hA_nn 1 x).trans
      (Finset.le_sup' (f := fun N => A N x) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hMfin_mono : Monotone Mfin := by
    intro k₁ k₂ hk x
    refine Finset.sup'_mono (f := fun N => A N x) ?_ _
    intro N hN
    rw [Finset.mem_Icc] at hN ⊢
    omega
  have hMfin_meas : ∀ k, Measurable (Mfin k) := by
    intro k
    induction k with
    | zero =>
      have heq : Mfin 0 = A 1 := by
        ext x
        dsimp [Mfin]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun N hN => ?_
          rw [Finset.mem_Icc] at hN
          have : N = 1 := by omega
          subst this; exact le_rfl
        · exact Finset.le_sup' (f := fun N => A N x) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      rw [heq]; exact hA_meas 1
    | succ k ih =>
      have heq : Mfin (k + 1) = fun x => max (Mfin k x) (A (k + 2) x) := by
        ext x
        dsimp [Mfin]
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun N hN => ?_
          rw [Finset.mem_Icc] at hN
          by_cases hNk : N ≤ k + 1
          · exact le_max_of_le_left
              (Finset.le_sup' (f := fun m => A m x) (Finset.mem_Icc.mpr ⟨hN.1, hNk⟩))
          · have : N = k + 2 := by omega
            subst this; exact le_max_right _ _
        · refine max_le ?_ ?_
          · refine Finset.sup'_le _ _ fun N hN => ?_
            rw [Finset.mem_Icc] at hN
            exact Finset.le_sup' (f := fun m => A m x)
              (Finset.mem_Icc.mpr ⟨hN.1, by omega⟩)
          · exact Finset.le_sup' (f := fun m => A m x)
              (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [heq]
      exact ih.max (hA_meas (k + 2))
  have hMfin_bound : ∀ k : ℕ,
      ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ ≤
        ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) := by
    intro k
    let N₀ : ℕ := k + 1
    let R : ℕ := (Finset.Icc (1 : ℤ) (N₀ : ℤ)).sup (fun n => vecInfNorm (evalPolyVec P0 n))
    let Box : ℕ → Finset (Fin r → ℤ) := fun K =>
      Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(K : ℤ)) (K : ℤ))
    have hBox_card : ∀ K : ℕ, (Box K).card = (2 * K + 1) ^ r := by
      intro K
      dsimp [Box]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
      rw [this]
    have hL_ineq : ∀ L : ℕ, 1 ≤ L →
        (((2 * L + 1) ^ r : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ ≤
          (((2 * (L + R) + 1) ^ r : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) := by
      intro L _
      have hpoint_L : ∀ x : X,
          ∑ v ∈ Box L, ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2) ≤
            ENNReal.ofReal (C ^ 2) *
              ∑ w ∈ Box (L + R),
                ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2) := by
        intro x
        let Fx : (Fin r → ℤ) → ℝ := fun w =>
          if w ∈ Box (L + R) then ‖h (T.act (evalPolyVec P 0 + w) x)‖ else 0
        have hFx_fin : (Function.support Fx).Finite := by
          refine (Box (L + R)).finite_toSet.subset ?_
          intro w hw
          rw [Function.mem_support] at hw
          dsimp [Fx] at hw
          split_ifs at hw with hmem
          · exact hmem
          · exact False.elim (hw rfl)
        let MFx : (Fin r → ℤ) → ℝ≥0∞ := fun v =>
          ⨆ (N : ℕ) (_ : 1 ≤ N),
            ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), Fx (v + evalPolyVec P0 n)|
        have hv_le : ∀ v ∈ Box L, ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2) ≤ (MFx v) ^ 2 := by
          intro v hv
          rw [ENNReal.ofReal_pow (hMfin_nn k _)]
          gcongr
          dsimp [Mfin]
          have hsup_nn : ∀ N ∈ Finset.Icc 1 (k + 1), ENNReal.ofReal (A N (T.act v x)) ≤ MFx v := by
            intro N hN
            rw [Finset.mem_Icc] at hN
            have hAN_eq : A N (T.act v x) =
                |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), Fx (v + evalPolyVec P0 n)| := by
              have hnn : 0 ≤ A N (T.act v x) := hA_nn N _
              conv_lhs => rw [← abs_of_nonneg hnn]
              congr 1
              dsimp [A]
              congr 1
              refine Finset.sum_congr rfl fun n hn => ?_
              have hmem_box : v + evalPolyVec P0 n ∈ Box (L + R) := by
                rw [Fintype.mem_piFinset] at hv ⊢
                intro c
                have hvc := Finset.mem_Icc.mp (hv c)
                have hn_N0 : n ∈ Finset.Icc (1 : ℤ) (N₀ : ℤ) := by
                  rw [Finset.mem_Icc] at hn ⊢
                  exact ⟨hn.1, hn.2.trans (by exact_mod_cast hN.2)⟩
                have hP0_le : (evalPolyVec P0 n c).natAbs ≤ R := by
                  calc
                    (evalPolyVec P0 n c).natAbs ≤ vecInfNorm (evalPolyVec P0 n) :=
                      Finset.le_sup (f := fun c => (evalPolyVec P0 n c).natAbs)
                        (Finset.mem_univ c)
                    _ ≤ R :=
                      Finset.le_sup (f := fun m => vecInfNorm (evalPolyVec P0 m)) hn_N0
                rw [Finset.mem_Icc]
                simp only [Pi.add_apply]
                omega
              dsimp [Fx]
              simp only [hmem_box, ↓reduceIte]
              have hact : T.act (evalPolyVec P 0 + (v + evalPolyVec P0 n)) x =
                  T.act (evalPolyVec P n) (T.act v x) := by
                have hadd : evalPolyVec P 0 + (v + evalPolyVec P0 n) =
                    evalPolyVec P n + v := by
                  rw [hP_decomp n]; abel
                rw [hadd, T.act_add]
              rw [hact]
            rw [hAN_eq]
            exact le_iSup₂_of_le N hN.1 le_rfl
          obtain ⟨N_max, hNmax_mem, hNmax_eq⟩ := Finset.exists_mem_eq_sup'
            (s := Finset.Icc 1 (k + 1))
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun N => A N (T.act v x))
          rw [hNmax_eq]
          exact hsup_nn N_max hNmax_mem
        calc
          ∑ v ∈ Box L, ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2)
            ≤ ∑ v ∈ Box L, (MFx v) ^ 2 := Finset.sum_le_sum hv_le
          _ ≤ ∑' v : Fin r → ℤ, (MFx v) ^ 2 := sum_le_tsum (Box L)
          _ ≤ ENNReal.ofReal (C ^ 2 * ∑' w : Fin r → ℤ, (Fx w) ^ 2) :=
              hC_mst P0 hP0_deg hP0_zero Fx hFx_fin
          _ = ENNReal.ofReal (C ^ 2) *
                ∑ w ∈ Box (L + R), ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2) := by
              rw [ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [tsum_eq_sum (s := Box (L + R))]
              · rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
                refine Finset.sum_congr rfl fun w hw => ?_
                dsimp [Fx]
                simp only [hw, ↓reduceIte]
              · intro w hw
                dsimp [Fx]
                simp only [hw, ↓reduceIte, zero_pow (by decide : 2 ≠ 0)]
      have hint_ineq := lintegral_mono (μ := μ) hpoint_L
      have hlhs : ∫⁻ x, (∑ v ∈ Box L, ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2)) ∂μ =
          (((2 * L + 1) ^ r : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ := by
        have hm_k : Measurable (fun x : X => ENNReal.ofReal ((Mfin k x) ^ 2)) :=
          ENNReal.measurable_ofReal.comp ((hMfin_meas k).pow_const 2)
        rw [lintegral_finsetSum (Box L)
          (f := fun v x => ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2))
          (fun v _ => hm_k.comp (T.mp v).measurable)]
        have hinv : ∀ v ∈ Box L,
            ∫⁻ x, ENNReal.ofReal ((Mfin k (T.act v x)) ^ 2) ∂μ =
              ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ :=
          fun v _ => (T.mp v).lintegral_comp hm_k
        rw [Finset.sum_congr rfl hinv, Finset.sum_const, hBox_card L, nsmul_eq_mul]
      have hrhs : ∫⁻ x, (ENNReal.ofReal (C ^ 2) *
            ∑ w ∈ Box (L + R), ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2)) ∂μ =
          (((2 * (L + R) + 1) ^ r : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) := by
        have hm_h : Measurable (fun x : X => ENNReal.ofReal (‖h x‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp (hh_meas.norm.pow_const 2)
        have hsum_meas : Measurable (fun x : X =>
            ∑ w ∈ Box (L + R), ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2)) :=
          Finset.measurable_sum _ fun w _ => hm_h.comp (T.mp _).measurable
        rw [lintegral_const_mul (μ := μ) (ENNReal.ofReal (C ^ 2)) hsum_meas]
        rw [lintegral_finsetSum (Box (L + R))
          (f := fun w x => ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2))
          (fun w _ => hm_h.comp (T.mp _).measurable)]
        have hinv : ∀ w ∈ Box (L + R),
            ∫⁻ x, ENNReal.ofReal (‖h (T.act (evalPolyVec P 0 + w) x)‖ ^ 2) ∂μ =
              ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂μ) := by
          intro w _
          rw [(T.mp (evalPolyVec P 0 + w)).lintegral_comp hm_h,
            ofReal_integral_eq_lintegral_ofReal hh_int
              (Eventually.of_forall fun x => sq_nonneg ‖h x‖)]
        rw [Finset.sum_congr rfl hinv, Finset.sum_const, hBox_card (L + R), nsmul_eq_mul,
          ← mul_assoc, mul_comm (ENNReal.ofReal (C ^ 2)), mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
      rwa [hlhs, hrhs] at hint_ineq
    have hfin_I : ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ ≠ ⊤ := by
      have h1 := hL_ineq 1 le_rfl
      have hc1_ne0 : (((2 * 1 + 1) ^ r : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
      have hrhs_lt : (((2 * (1 + R) + 1) ^ r : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top
      intro htop
      rw [htop, ENNReal.mul_top hc1_ne0] at h1
      exact (lt_of_le_of_lt h1 hrhs_lt).false
    let I₀ : ℝ := (∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ).toReal
    let J₀ : ℝ := C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ
    have hJ₀_nn : 0 ≤ J₀ :=
      mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg ‖h x‖)
    have hreal_L : ∀ L : ℕ, 1 ≤ L →
        I₀ ≤ (((2 * (L : ℝ) + 2 * (R : ℝ) + 1) / (2 * (L : ℝ) + 1)) ^ r) * J₀ := by
      intro L hL
      have h1 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) (hL_ineq L hL)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal hJ₀_nn] at h1
      push_cast at h1
      have h2L : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ r := by positivity
      rw [← le_div_iff₀' h2L] at h1
      refine h1.trans (le_of_eq ?_)
      rw [div_pow]
      ring
    have hrat_tend : Tendsto
        (fun L : ℕ => (((2 * (L : ℝ) + 2 * (R : ℝ) + 1) / (2 * (L : ℝ) + 1)) ^ r) * J₀)
        atTop (𝓝 J₀) := by
      have h1 : Tendsto (fun L : ℕ => 1 + (2 * (R : ℝ)) / (2 * (L : ℝ) + 1)) atTop (𝓝 1) := by
        have hlin : Tendsto (fun L : ℕ => (2 * (L : ℝ) + 1)) atTop atTop :=
          Tendsto.atTop_add
            (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
            tendsto_const_nhds
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlin)
      have h2 : Tendsto (fun L : ℕ => (2 * (L : ℝ) + 2 * (R : ℝ) + 1) / (2 * (L : ℝ) + 1))
          atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
        have hpos : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos]
        ring
      simpa using (h2.pow r).mul_const J₀
    have hI₀_le : I₀ ≤ J₀ :=
      ge_of_tendsto hrat_tend (eventually_ge_atTop 1 |>.mono fun L hL => hreal_L L hL)
    rw [← ENNReal.ofReal_toReal hfin_I]
    exact ENNReal.ofReal_le_ofReal hI₀_le
  have hpoint_sup : ∀ x : X,
      (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal (A N x)) ^ 2 ≤
        ⨆ k : ℕ, ENNReal.ofReal ((Mfin k x) ^ 2) := by
    intro x
    have hsup_le : (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal (A N x)) ≤
        ⨆ k : ℕ, ENNReal.ofReal (Mfin k x) := by
      refine iSup₂_le fun N hN => ?_
      refine le_iSup_of_le (N - 1) ?_
      exact ENNReal.ofReal_le_ofReal
        (Finset.le_sup' (f := fun m => A m x) (Finset.mem_Icc.mpr ⟨hN, by omega⟩))
    calc (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal (A N x)) ^ 2
        ≤ (⨆ k : ℕ, ENNReal.ofReal (Mfin k x)) ^ 2 := by gcongr
      _ = ⨆ k : ℕ, (ENNReal.ofReal (Mfin k x)) ^ 2 := by
          rw [sq, ENNReal.iSup_mul]
          apply le_antisymm
          · refine iSup_le fun k₁ => ?_
            rw [ENNReal.mul_iSup]
            refine iSup_le fun k₂ => ?_
            refine le_iSup_of_le (max k₁ k₂) ?_
            rw [sq]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hMfin_mono (le_max_left _ _) x))
              (ENNReal.ofReal_le_ofReal (hMfin_mono (le_max_right _ _) x))
          · refine iSup_le fun k => ?_
            rw [sq]
            refine le_iSup_of_le k ?_
            exact mul_le_mul_of_nonneg_left (le_iSup (fun j => ENNReal.ofReal (Mfin j x)) k) zero_le
      _ = ⨆ k : ℕ, ENNReal.ofReal ((Mfin k x) ^ 2) := by
          congr 1; ext k; exact (ENNReal.ofReal_pow (hMfin_nn k x) 2).symm
  calc
    ∫⁻ x, (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal (A N x)) ^ 2 ∂μ
      ≤ ∫⁻ x, (⨆ k : ℕ, ENNReal.ofReal ((Mfin k x) ^ 2)) ∂μ :=
        lintegral_mono hpoint_sup
    _ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal ((Mfin k x) ^ 2) ∂μ := by
        refine lintegral_iSup ?_ ?_
        · intro k
          exact ENNReal.measurable_ofReal.comp ((hMfin_meas k).pow_const 2)
        · intro k₁ k₂ hk x
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (hMfin_nn k₁ x) (hMfin_mono hk x) 2)
    _ ≤ ENNReal.ofReal (C ^ 2 * ∫ x, ‖h x‖ ^ 2 ∂μ) := iSup_le hMfin_bound

/-! ### Section 5: Lacunary-to-full-sequence reduction (Remark 10) -/

private lemma gowersNorm_truncSeq_le (q N₁ N₂ : ℕ) (hq : 1 ≤ q)
    (hN₁ : 1 ≤ N₁) (hle : N₁ ≤ N₂) (f : ℤ → ℂ) :
    gowersNorm q N₂ (truncSeq N₁ f) ≤ gowersNorm q N₁ f := by
  have hN₂ : 1 ≤ N₂ := hN₁.trans hle
  have htr_idem : ∀ m : ℤ, truncSeq N₂ (truncSeq N₁ f) m = truncSeq N₁ f m := by
    intro m
    unfold truncSeq
    by_cases h1 : (1 : ℤ) ≤ m ∧ m ≤ (N₁ : ℤ)
    · have h2 : (1 : ℤ) ≤ m ∧ m ≤ (N₂ : ℤ) := ⟨h1.1, h1.2.trans (by exact_mod_cast hle)⟩
      simp [h1, h2]
    · simp [h1]
  have hsum_eq :
      ∑ n ∈ Finset.Icc (1 : ℤ) (N₂ : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ)),
          ∏ ε : Fin q → Bool,
            conjPow (boolCard ε) (truncSeq N₂ (truncSeq N₁ f) (n + boolDot ε h)) =
      ∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ)),
          ∏ ε : Fin q → Bool,
            conjPow (boolCard ε) (truncSeq N₁ f (n + boolDot ε h)) := by
    simp_rw [htr_idem]
    have hs_outer :
        ∑ n ∈ Finset.Icc (1 : ℤ) (N₂ : ℤ),
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ)),
            ∏ ε : Fin q → Bool,
              conjPow (boolCard ε) (truncSeq N₁ f (n + boolDot ε h)) =
        ∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ),
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N₂ : ℤ)) (N₂ : ℤ)),
            ∏ ε : Fin q → Bool,
              conjPow (boolCard ε) (truncSeq N₁ f (n + boolDot ε h)) := by
      symm
      refine Finset.sum_subset (by intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega) ?_
      intro n _ hn_not
      rw [Finset.mem_Icc] at hn_not
      refine Finset.sum_eq_zero fun h _ => ?_
      refine Finset.prod_eq_zero (i := fun _ => false) (Finset.mem_univ _) ?_
      rw [boolDot_false, add_zero]
      have : truncSeq N₁ f n = 0 := by unfold truncSeq; simp [hn_not]
      rw [this, conjPow_zero_arg]
    rw [hs_outer]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    symm
    refine Finset.sum_subset ?_ ?_
    · intro h hh
      rw [Fintype.mem_piFinset] at hh ⊢
      intro i
      have hi := Finset.mem_Ioo.mp (hh i)
      rw [Finset.mem_Ioo]; omega
    · intro h _ hh_not
      rw [Fintype.mem_piFinset] at hh_not
      push Not at hh_not
      rcases hh_not with ⟨i, hi_not⟩
      rw [Finset.mem_Ioo] at hi_not
      let ei : Fin q → Bool := Function.update (fun _ => false) i true
      refine Finset.prod_eq_zero (i := ei) (Finset.mem_univ _) ?_
      rw [boolDot_single_true i h]
      have hnot1 : ¬((1 : ℤ) ≤ n + h i ∧ n + h i ≤ (N₁ : ℤ)) := by omega
      have : truncSeq N₁ f (n + h i) = 0 := by unfold truncSeq; simp [hnot1]
      rw [this, conjPow_zero_arg]
  have hpow : (gowersNorm q N₂ (truncSeq N₁ f)) ^ (2 ^ q) ≤ (gowersNorm q N₁ f) ^ (2 ^ q) := by
    rw [gowersNorm_pow_eq_boxSum_re q N₂ hq hN₂, gowersNorm_pow_eq_boxSum_re q N₁ hq hN₁]
    unfold gowersBoxSum
    rw [hsum_eq]
    let D := ∑ n ∈ Finset.Icc (1 : ℤ) (N₁ : ℤ),
      ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N₁ : ℤ)) (N₁ : ℤ)),
        ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N₁ f (n + boolDot ε h))
    have hc1 : ((N₁ : ℂ) ^ (q + 1))⁻¹ = ((((N₁ : ℝ) ^ (q + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have hc2 : ((N₂ : ℂ) ^ (q + 1))⁻¹ = ((((N₂ : ℝ) ^ (q + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    change (((N₂ : ℂ) ^ (q + 1))⁻¹ * D).re ≤ (((N₁ : ℂ) ^ (q + 1))⁻¹ * D).re
    rw [hc1, hc2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hnn_box := (gowersBoxSum_nonneg_all q N₁ hq f).2
    unfold gowersBoxSum at hnn_box
    change 0 ≤ (((N₁ : ℂ) ^ (q + 1))⁻¹ * D).re at hnn_box
    rw [hc1, Complex.re_ofReal_mul] at hnn_box
    have hN1_pos : (0 : ℝ) < (N₁ : ℝ) ^ (q + 1) := by positivity
    have hD_nn : 0 ≤ D.re := nonneg_of_mul_nonneg_right hnn_box (inv_pos.mpr hN1_pos)
    have hinv_le : ((N₂ : ℝ) ^ (q + 1))⁻¹ ≤ ((N₁ : ℝ) ^ (q + 1))⁻¹ := by
      refine inv_anti₀ hN1_pos (pow_le_pow_left₀ (by positivity) ?_ _)
      exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right hinv_le hD_nn
  exact le_of_pow_le_pow_left₀ (by positivity) (gowersNorm_nonneg _ _ _) hpow

private lemma measurable_gowersNorm {X : Type*} [MeasurableSpace X]
    (a : X → ℤ → ℂ) (ham : ∀ n, Measurable (fun x => a x n)) (q N : ℕ) :
    Measurable (fun x => gowersNorm q N (a x)) := by
  have htr_meas : ∀ m : ℤ, Measurable (fun x => truncSeq N (a x) m) := by
    intro m
    unfold truncSeq
    split_ifs
    · exact ham m
    · exact measurable_const
  have hconj_cont : ∀ k : ℕ, Continuous (conjPow k) := by
    intro k
    unfold conjPow
    split_ifs
    · exact continuous_id
    · exact Complex.continuous_conj
  have hbox_meas : Measurable (fun x => gowersBoxSum q N (a x)) := by
    unfold gowersBoxSum
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum _ fun n _ => ?_
    refine Finset.measurable_sum _ fun h _ => ?_
    refine Finset.measurable_prod _ fun ε _ => ?_
    exact (hconj_cont (boolCard ε)).measurable.comp (htr_meas _)
  unfold gowersNorm
  split_ifs
  · exact measurable_const
  · refine continuous_norm.measurable.comp ?_
    refine Measurable.const_mul ?_ _
    exact Finset.measurable_sum _ fun n _ => ham n
  · have hre : Measurable (fun x => max (0 : ℝ) (gowersBoxSum q N (a x)).re) :=
      measurable_const.max (Complex.continuous_re.measurable.comp hbox_meas)
    exact (Real.continuous_rpow_const (by positivity)).measurable.comp hre

/-- Remark 10: Lacunary-to-full-sequence reduction for Gowers norms `U^q([1, N])`
and unweighted averages. -/
theorem remark_10_lacunary_gowers
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (a : X → ℤ → ℂ) (ham : ∀ n, Measurable (fun x => a x n)) (hab : ∀ x n, ‖a x n‖ ≤ 1)
    (q : ℕ) (hq : 1 ≤ q)
    (hsumm : ∀ η : ℚ, 0 < η → η < 1 →
      Summable (fun j : ℕ =>
        let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
        if 1 ≤ Nj then ∫ x, (gowersNorm q Nj (a x)) ^ (2 ^ q) ∂μ else 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm q N (a x)) atTop (𝓝 0) := by
  have hae_rat : ∀ η : ℚ, 0 < η → η < 1 →
      ∀ᵐ x ∂μ, Tendsto
        (fun j : ℕ => gowersNorm q (Nat.floor ((1 + (η : ℝ)) ^ j)) (a x)) atTop (𝓝 0) := by
    intro η hη0 hη1
    let Nj : ℕ → ℕ := fun j => Nat.floor ((1 + (η : ℝ)) ^ j)
    have hNj1 : ∀ j : ℕ, 1 ≤ Nj j := by
      intro j
      dsimp [Nj]
      have h1 : ((1 : ℕ) : ℝ) ≤ (1 + (η : ℝ)) ^ j := by
        push_cast
        have : (1 : ℝ) ≤ 1 + (η : ℝ) := by
          have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
          linarith
        exact one_le_pow₀ this
      exact Nat.le_floor h1
    let fj : ℕ → X → ℝ := fun j x => (gowersNorm q (Nj j) (a x)) ^ (2 ^ q)
    have hsum_η : Summable (fun j : ℕ => ∫ x, fj j x ∂μ) := by
      refine (hsumm η hη0 hη1).congr fun j => ?_
      dsimp [fj, Nj]
      have hj1 := hNj1 j
      dsimp [Nj] at hj1
      simp only [hj1, ↓reduceIte]
    have hfj_nn : ∀ j x, 0 ≤ fj j x := fun j x =>
      pow_nonneg (gowersNorm_nonneg _ _ _) _
    have hfj_meas : ∀ j, Measurable (fj j) := fun j =>
      (measurable_gowersNorm a ham q (Nj j)).pow_const _
    have hfj_int : ∀ j, Integrable (fj j) μ := by
      intro j
      refine Integrable.of_bound (hfj_meas j).aestronglyMeasurable ((2 : ℝ) ^ q)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hfj_nn j x)]
      have hub := (lemma_7_b_asym_stability q (Nj j) hq (hNj1 j) 1 zero_le_one (a x) 0
        (fun n _ _ => hab x n)).1
      rw [mul_one] at hub
      have hpow := pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hub (2 ^ q)
      change fj j x ≤ (((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q)) at hpow
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
      have hexp : ((q : ℝ) / (2 ^ q : ℝ)) * ((2 ^ q : ℕ) : ℝ) = (q : ℝ) := by
        push_cast; exact div_mul_cancel₀ _ (by positivity)
      rw [hexp, Real.rpow_natCast] at hpow
      exact hpow
    have hlint_lt : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (fj j x)) ∂μ < ⊤ := by
      rw [lintegral_tsum (f := fun j x => ENNReal.ofReal (fj j x))
        (fun j => (ENNReal.measurable_ofReal.comp (hfj_meas j)).aemeasurable)]
      have hterm : ∀ j : ℕ,
          ∫⁻ x, ENNReal.ofReal (fj j x) ∂μ = ENNReal.ofReal (∫ x, fj j x ∂μ) :=
        fun j => (ofReal_integral_eq_lintegral_ofReal (hfj_int j)
          (Eventually.of_forall (hfj_nn j))).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => integral_nonneg (hfj_nn j)) hsum_η]
      exact ENNReal.ofReal_lt_top
    have htsum_meas : Measurable (fun x => ∑' j : ℕ, ENNReal.ofReal (fj j x)) := by
      simp_rw [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s =>
        Finset.measurable_sum s fun j _ => ENNReal.measurable_ofReal.comp (hfj_meas j)
    have hae_fin : ∀ᵐ x ∂μ, (∑' j : ℕ, ENNReal.ofReal (fj j x)) < ⊤ :=
      ae_lt_top htsum_meas hlint_lt.ne
    filter_upwards [hae_fin] with x hx_fin
    have hsum_x : Summable (fun j => fj j x) := by
      have hne : ∀ j, ENNReal.ofReal (fj j x) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
      have h1 := ENNReal.summable_toReal hx_fin.ne
      refine h1.congr fun j => ?_
      exact ENNReal.toReal_ofReal (hfj_nn j x)
    have hfj_tend : Tendsto (fun j => fj j x) atTop (𝓝 0) := hsum_x.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hfj_tend ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hfj_tend (ε ^ (2 ^ q)) (by positivity)
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_zero_right, Real.norm_of_nonneg (gowersNorm_nonneg _ _ _)]
    have hlt := hJ j hj
    rw [dist_zero_right, Real.norm_of_nonneg (hfj_nn j x)] at hlt
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hε.le hge (2 ^ q)
    linarith
  have hae_all : ∀ᵐ x ∂μ, ∀ η : ℚ, 0 < η → η < 1 →
      Tendsto (fun j : ℕ => gowersNorm q (Nat.floor ((1 + (η : ℝ)) ^ j)) (a x)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro η
    by_cases hη : 0 < η ∧ η < 1
    · exact (hae_rat η hη.1 hη.2).mono fun x hx _ _ => hx
    · refine Eventually.of_forall fun _ h0 h1 => False.elim (hη ⟨h0, h1⟩)
  filter_upwards [hae_all] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε ^ (2 ^ q)
  have hδ_pos : 0 < δ := by positivity
  let M_denom : ℕ := Nat.ceil (((2 : ℝ) ^ q * 6) / δ) + 2
  let η : ℚ := 1 / (M_denom : ℚ)
  have hM_ge2 : 2 ≤ M_denom := by dsimp [M_denom]; omega
  have hη0 : 0 < η := by
    dsimp [η]
    have : (0 : ℚ) < (M_denom : ℚ) := by exact_mod_cast (by omega : 0 < M_denom)
    positivity
  have hη1 : η < 1 := by
    dsimp [η]
    have : (1 : ℚ) < (M_denom : ℚ) := by exact_mod_cast (by omega : 1 < M_denom)
    exact div_lt_one (by positivity) |>.mpr this
  have hη_small : (2 : ℝ) ^ q * (η : ℝ) < δ / 3 := by
    have hη_real : (η : ℝ) = 1 / (M_denom : ℝ) := by dsimp [η]; push_cast; rfl
    rw [hη_real]
    have hM_gt : ((2 : ℝ) ^ q * 6) / δ < (M_denom : ℝ) := by
      dsimp [M_denom]; push_cast
      linarith [Nat.le_ceil (((2 : ℝ) ^ q * 6) / δ)]
    have hM_pos : (0 : ℝ) < (M_denom : ℝ) := by exact_mod_cast (by omega : 0 < M_denom)
    rw [mul_one_div, div_lt_iff₀ hM_pos]
    have h1 := mul_lt_mul_of_pos_right hM_gt hδ_pos
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    nlinarith
  let Nj : ℕ → ℕ := fun j => Nat.floor ((1 + (η : ℝ)) ^ j)
  have hη_real_pos : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
  have hη_real_lt1 : (η : ℝ) < 1 := by exact_mod_cast hη1
  have h1η_gt1 : (1 : ℝ) < 1 + (η : ℝ) := by linarith
  have hNj_mono : Monotone Nj := fun j₁ j₂ hj =>
    Nat.floor_mono (pow_le_pow_right₀ (by linarith) hj)
  have hNj_zero : Nj 0 = 1 := by simp [Nj]
  have hNj_unbdd : ∀ N : ℕ, ∃ k : ℕ, N < Nj k := by
    intro N
    have hpow_top : Tendsto (fun k : ℕ => (1 + (η : ℝ)) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt h1η_gt1
    obtain ⟨k, hk⟩ := (hpow_top.eventually_gt_atTop ((N : ℝ) + 1)).exists
    refine ⟨k, ?_⟩
    dsimp [Nj]
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (1 + (η : ℝ)) ^ k := by push_cast; linarith
    have hfl : N + 1 ≤ Nat.floor ((1 + (η : ℝ)) ^ k) := Nat.le_floor hle
    omega
  have htend_x := hx η hη0 hη1
  rw [Metric.tendsto_atTop] at htend_x
  obtain ⟨J, hJ⟩ := htend_x (δ / (3 * (2 : ℝ) ^ q)) (by positivity)
  let N_thresh : ℕ := max (max 1 (Nj (J + 1))) (Nat.ceil (((2 : ℝ) ^ q * 6) / δ) + 1)
  refine ⟨N_thresh, fun N hN => ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (gowersNorm_nonneg _ _ _)]
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left 1 _) (le_max_left _ _)) hN
  have hN_ge_NJ : Nj (J + 1) ≤ N :=
    le_trans (le_trans (le_max_right 1 _) (le_max_left _ _)) hN
  have hN_ge_tail : Nat.ceil (((2 : ℝ) ^ q * 6) / δ) + 1 ≤ N :=
    le_trans (le_max_right _ _) hN
  let k := Nat.find (hNj_unbdd N)
  have hk_spec : N < Nj k := Nat.find_spec (hNj_unbdd N)
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, hNj_zero] at hk_spec
    omega
  let j : ℕ := k - 1
  have hkj : k = j + 1 := by omega
  have hNj_le_N : Nj j ≤ N := by
    have hnot : ¬(N < Nj j) := Nat.find_min (hNj_unbdd N) (by omega)
    omega
  have hN_lt_Nj1 : N < Nj (j + 1) := by rwa [← hkj]
  have hj_ge_J : J ≤ j := by
    by_contra hlt
    have hle1 : j + 1 ≤ J + 1 := by omega
    have := (hNj_mono hle1).trans hN_ge_NJ
    omega
  have hNj1_pos : 1 ≤ Nj j := by
    rw [← hNj_zero]; exact hNj_mono (Nat.zero_le j)
  obtain ⟨hub_a, hasym, _⟩ :=
    lemma_7_b_asym_stability q N hq hN1 1 zero_le_one (a x) (truncSeq (Nj j) (a x))
      (fun n _ _ => hab x n)
  simp only [mul_one, one_pow] at hub_a hasym
  have hub_pow : (gowersNorm q N (a x)) ^ (2 ^ q - 1) ≤ (2 : ℝ) ^ q := by
    have h1 : (gowersNorm q N (a x)) ^ (2 ^ q - 1) ≤
        ((2 : ℝ) ^ ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q - 1) :=
      pow_le_pow_left₀ (gowersNorm_nonneg _ _ _) hub_a _
    refine h1.trans ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : ((q : ℝ) / (2 ^ q : ℝ)) * ((2 ^ q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
      have hle2 : ((2 ^ q - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by
        have : 2 ^ q - 1 ≤ 2 ^ q := Nat.sub_le _ _
        exact_mod_cast this
      calc
        ((q : ℝ) / (2 ^ q : ℝ)) * ((2 ^ q - 1 : ℕ) : ℝ)
          ≤ ((q : ℝ) / (2 ^ q : ℝ)) * (2 : ℝ) ^ q :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = (q : ℝ) := div_mul_cancel₀ _ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (Real.rpow_natCast 2 q)
  have hgn_trunc : gowersNorm q N (truncSeq (Nj j) (a x)) ≤ gowersNorm q (Nj j) (a x) :=
    gowersNorm_truncSeq_le q (Nj j) N hq hNj1_pos hNj_le_N (a x)
  have hl1_diff : (N : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a x n - truncSeq (Nj j) (a x) n‖ ≤
      (η : ℝ) + 2 / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hsplit_sum : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a x n - truncSeq (Nj j) (a x) n‖ ≤
        ((N - Nj j : ℕ) : ℝ) := by
      have hfilt_eq : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a x n - truncSeq (Nj j) (a x) n‖ =
          ∑ n ∈ Finset.Icc ((Nj j : ℤ) + 1) (N : ℤ), ‖a x n - truncSeq (Nj j) (a x) n‖ := by
        symm
        refine Finset.sum_subset (by intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega) ?_
        intro n hn hnot
        rw [Finset.mem_Icc] at hn hnot
        have hle_nj : n ≤ (Nj j : ℤ) := by omega
        unfold truncSeq
        simp [hn.1, hle_nj]
      rw [hfilt_eq]
      have hterm : ∀ n ∈ Finset.Icc ((Nj j : ℤ) + 1) (N : ℤ),
          ‖a x n - truncSeq (Nj j) (a x) n‖ ≤ 1 := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hgt : ¬(n ≤ (Nj j : ℤ)) := by omega
        unfold truncSeq
        simp [hgt, hab x n]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have hcard : ((N : ℤ) + 1 - ((Nj j : ℤ) + 1)).toNat = N - Nj j := by omega
      rw [hcard]
    have hdiff_bound : ((N - Nj j : ℕ) : ℝ) ≤ (η : ℝ) * (N : ℝ) + 2 := by
      rw [Nat.cast_sub hNj_le_N]
      have h1 : (N : ℝ) ≤ (Nj (j + 1) : ℝ) := by exact_mod_cast hN_lt_Nj1.le
      have h2 : (Nj (j + 1) : ℝ) ≤ (1 + (η : ℝ)) ^ (j + 1) :=
        Nat.floor_le (by positivity)
      have h3 : (1 + (η : ℝ)) ^ j < (Nj j : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hNjR : (Nj j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNj_le_N
      have h4 : (1 + (η : ℝ)) ^ (j + 1) ≤ (1 + (η : ℝ)) * ((Nj j : ℝ) + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left h3.le (by positivity)
      nlinarith
    calc
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a x n - truncSeq (Nj j) (a x) n‖
        ≤ (N : ℝ)⁻¹ * ((η : ℝ) * (N : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (hsplit_sum.trans hdiff_bound) (by positivity)
      _ = (η : ℝ) + 2 / (N : ℝ) := by field_simp [hNpos.ne']
  have hfirst_lt : gowersNorm q N (truncSeq (Nj j) (a x)) *
      (gowersNorm q N (a x)) ^ (2 ^ q - 1) < δ / 3 := by
    have hj_lt := hJ j hj_ge_J
    rw [dist_zero_right, Real.norm_of_nonneg (gowersNorm_nonneg _ _ _)] at hj_lt
    calc
      gowersNorm q N (truncSeq (Nj j) (a x)) * (gowersNorm q N (a x)) ^ (2 ^ q - 1)
        ≤ gowersNorm q (Nj j) (a x) * (2 : ℝ) ^ q :=
          mul_le_mul hgn_trunc hub_pow
            (pow_nonneg (gowersNorm_nonneg _ _ _) _) (gowersNorm_nonneg _ _ _)
      _ < (δ / (3 * (2 : ℝ) ^ q)) * (2 : ℝ) ^ q :=
          mul_lt_mul_of_pos_right hj_lt (by positivity)
      _ = δ / 3 := by field_simp
  have htail_lt : (2 : ℝ) ^ q * (2 / (N : ℝ)) < δ / 3 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hgt : ((2 : ℝ) ^ q * 6) / δ < (N : ℝ) := by
      have h1 : ((2 : ℝ) ^ q * 6) / δ < ((Nat.ceil (((2 : ℝ) ^ q * 6) / δ) + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (((2 : ℝ) ^ q * 6) / δ)]
      exact lt_of_lt_of_le h1 (by exact_mod_cast hN_ge_tail)
    have h1 := mul_lt_mul_of_pos_right hgt hδ_pos
    rw [div_mul_cancel₀ _ hδ_pos.ne'] at h1
    rw [mul_div_assoc', div_lt_iff₀ hNpos]
    linarith
  have htotal_lt : (gowersNorm q N (a x)) ^ (2 ^ q) < ε ^ (2 ^ q) := by
    change (gowersNorm q N (a x)) ^ (2 ^ q) < δ
    calc
      (gowersNorm q N (a x)) ^ (2 ^ q)
        ≤ gowersNorm q N (truncSeq (Nj j) (a x)) * (gowersNorm q N (a x)) ^ (2 ^ q - 1) +
            (2 : ℝ) ^ q * ((η : ℝ) + 2 / (N : ℝ)) := by
          refine hasym.trans (add_le_add le_rfl ?_)
          exact mul_le_mul_of_nonneg_left hl1_diff (by positivity)
      _ = gowersNorm q N (truncSeq (Nj j) (a x)) * (gowersNorm q N (a x)) ^ (2 ^ q - 1) +
            (2 : ℝ) ^ q * (η : ℝ) + (2 : ℝ) ^ q * (2 / (N : ℝ)) := by ring
      _ < δ / 3 + δ / 3 + δ / 3 := by linarith
      _ = δ := by ring
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ hε.le hge (2 ^ q)
  linarith

/-- Any `MemLp h ⊤ μ` function equals `(B : ℂ) * h'` `μ`-a.e. for some `B ≥ 1` and
measurable everywhere-`1`-bounded `h'`. -/
lemma exists_bdd_ae_eq_of_memLp_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {h : X → ℂ} (hh : MemLp h ⊤ μ) :
    ∃ (B : ℝ) (h' : X → ℂ), 1 ≤ B ∧ Measurable h' ∧ (∀ x, ‖h' x‖ ≤ 1) ∧
      h =ᵐ[μ] fun x => (B : ℂ) * h' x := by
  let B : ℝ := max 1 (eLpNorm h ⊤ μ).toReal
  have hB1 : 1 ≤ B := le_max_left 1 _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let h0 : X → ℂ := hh.aestronglyMeasurable.mk h
  have hh0_meas : Measurable h0 := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh0_ae : h =ᵐ[μ] h0 := hh.aestronglyMeasurable.ae_eq_mk
  have hbd_ae : ∀ᵐ x ∂μ, ‖h0 x‖ ≤ B := by
    have h1 := ae_le_eLpNormEssSup (f := h) (μ := μ)
    filter_upwards [h1, hh0_ae] with x hx heq
    rw [← heq]
    have hfin : eLpNorm h ⊤ μ ≠ ⊤ := hh.eLpNorm_lt_top.ne
    have hle : ‖h x‖ ≤ (eLpNorm h ⊤ μ).toReal := by
      have h2 : ‖h x‖ₑ ≤ eLpNorm h ⊤ μ := by
        rw [eLpNorm_exponent_top hh.aestronglyMeasurable]; exact hx
      simpa using ENNReal.toReal_mono hfin h2
    exact le_trans hle (le_max_right 1 _)
  let h' : X → ℂ := fun x => if ‖h0 x‖ ≤ B then ((B : ℂ)⁻¹) * h0 x else 0
  refine ⟨B, h', hB1, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le hh0_meas.norm measurable_const)
      (measurable_const.mul hh0_meas) measurable_const
  · intro x
    dsimp only [h']
    split_ifs with hx
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBpos.le]
      exact (inv_mul_le_iff₀ hBpos).mpr (by simpa using hx)
    · simp
  · filter_upwards [hh0_ae, hbd_ae] with x heq hle
    dsimp only [h']
    simp only [hle, ↓reduceIte]
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hBpos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hBc, one_mul, heq]

end PolyGowersPET
