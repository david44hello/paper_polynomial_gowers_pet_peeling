-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.HalfSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical DirectSum

set_option warn.classDefReducibility false

/-!
# Lemma 11 and Corollary 3: Non-ergodic half-space tail containment and unconditional `ℤ^r`-Pinsker reduction
-/

/-! ## Section 1. Finite measurable partitions, Shannon entropy, and conditional entropy toolkit -/

section EntropyToolkit

private lemma stronglyMeasurable_finset_fun_sum {X ι : Type*} [DecidableEq ι]
    (mH : MeasurableSpace X) (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, StronglyMeasurable[mH] (f i)) :
    StronglyMeasurable[mH] (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : X => ∑ i ∈ (∅ : Finset ι), f i x) = (fun _ : X => (0 : ℝ)) := by simp
    rw [h0]
    exact stronglyMeasurable_const
  | insert a t hat ih =>
    have hpt : (fun x => ∑ i ∈ insert a t, f i x) =
        (fun x => f a x + ∑ i ∈ t, f i x) := by
      ext x; exact Finset.sum_insert hat
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Every `x : X` belongs to at least one atom of `Q`. -/
private lemma MeasPartition.exists_mem {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) (x : X) :
    ∃ i : Fin Q.n, x ∈ Q.parts i := by
  have hx : x ∈ ⋃ i, Q.parts i := by rw [Q.cover]; trivial
  exact Set.mem_iUnion.mp hx

/-- Every `x : X` belongs to a unique atom of `Q`. -/
private lemma MeasPartition.mem_unique {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) {x : X} {i j : Fin Q.n}
    (hi : x ∈ Q.parts i) (hj : x ∈ Q.parts j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (Q.disj hij) hi hj

/-- `Q.sigma` is a sub-`σ`-algebra of the ambient `mX`. -/
private lemma MeasPartition.sigma_le {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) : Q.sigma ≤ mX := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨i, rfl⟩
  exact Q.meas i

/-- Each atom of `Q` is `Q.sigma`-measurable. -/
private lemma MeasPartition.measurableSet_sigma_part {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) (i : Fin Q.n) :
    MeasurableSet[Q.sigma] (Q.parts i) :=
  MeasurableSpace.measurableSet_generateFrom ⟨i, rfl⟩

/-- Pullback commutes with `.sigma`. -/
private lemma MeasPartition.sigma_comap {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) {g : X → X} (hg : Measurable[mX, mX] g) :
    (Q.comap hg).sigma = Q.sigma.comap g := by
  unfold MeasPartition.sigma
  rw [MeasurableSpace.comap_generateFrom]
  congr 1
  ext s
  simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  rfl

/-- Join of partitions corresponds to `⊔` of generated `σ`-algebras. -/
private lemma MeasPartition.sigma_join {X : Type*} {mX : MeasurableSpace X}
    (Q R : MeasPartition mX) :
    (Q.join R).sigma = Q.sigma ⊔ R.sigma := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨p, rfl⟩
    exact MeasurableSet.inter
      ((le_sup_left : Q.sigma ≤ Q.sigma ⊔ R.sigma) _ (Q.measurableSet_sigma_part _))
      ((le_sup_right : R.sigma ≤ Q.sigma ⊔ R.sigma) _ (R.measurableSet_sigma_part _))
  · refine sup_le ?_ ?_
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨i, rfl⟩
      have hcov : Q.parts i = ⋃ j : Fin R.n, (Q.join R).parts (finProdFinEquiv (i, j)) := by
        ext x
        simp only [MeasPartition.join, Equiv.symm_apply_apply, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hx => let ⟨j, hj⟩ := R.exists_mem x; ⟨j, hx, hj⟩, fun ⟨_, hx, _⟩ => hx⟩
      rw [hcov]
      exact MeasurableSet.iUnion fun j => (Q.join R).measurableSet_sigma_part _
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨j, rfl⟩
      have hcov : R.parts j = ⋃ i : Fin Q.n, (Q.join R).parts (finProdFinEquiv (i, j)) := by
        ext x
        simp only [MeasPartition.join, Equiv.symm_apply_apply, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun hx => let ⟨i, hi⟩ := Q.exists_mem x; ⟨i, hi, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
      rw [hcov]
      exact MeasurableSet.iUnion fun i => (Q.join R).measurableSet_sigma_part _

/-- The trivial one-atom partition generates `⊥`. -/
private lemma MeasPartition.sigma_trivial {X : Type*} {mX : MeasurableSpace X} :
    (MeasPartition.trivial mX).sigma = ⊥ := by
  apply le_antisymm _ bot_le
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨_, rfl⟩
  exact @MeasurableSet.univ X ⊥

/-- `.sigma` of `joinAlongList` equals the supremum of pulled-back `σ`-algebras over the list. -/
private lemma sigma_joinAlongList {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} (A : MPAction G X μ) (Q : MeasPartition mX) (L : List G) :
    (joinAlongList A Q L).sigma = ⨆ g ∈ L, Q.sigma.comap (A.act g) := by
  induction L with
  | nil =>
    simp [joinAlongList, MeasPartition.sigma_trivial]
  | cons g gs ih =>
    simp only [joinAlongList, MeasPartition.sigma_join, MeasPartition.sigma_comap, ih]
    apply le_antisymm
    · refine sup_le (le_iSup₂_of_le g (List.mem_cons_self ..) le_rfl) ?_
      exact iSup₂_le fun h hh => le_iSup₂_of_le h (List.mem_cons_of_mem g hh) le_rfl
    · refine iSup₂_le fun h hh => ?_
      rcases List.mem_cons.mp hh with rfl | hmem
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le h hmem le_rfl)

/-- Explicit characterization of `R.sigma ⊔ mG`-measurable sets as unions `⋃ j, R_j ∩ B_j`
with `B_j ∈ mG`. -/
private lemma measurableSet_sup_sigma_iff {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    (R : MeasPartition mX) (s : Set X) :
    MeasurableSet[R.sigma ⊔ mG] s ↔
      ∃ B : Fin R.n → Set X, (∀ j, MeasurableSet[mG] (B j)) ∧ s = ⋃ j, R.parts j ∩ B j := by
  let mCustom : MeasurableSpace X :=
    { MeasurableSet' := fun t =>
        ∃ B : Fin R.n → Set X, (∀ j, MeasurableSet[mG] (B j)) ∧ t = ⋃ j, R.parts j ∩ B j
      measurableSet_empty := ⟨fun _ => ∅, fun _ => @MeasurableSet.empty X mG, by simp⟩
      measurableSet_compl := by
        rintro t ⟨B, hB, rfl⟩
        refine ⟨fun j => (B j)ᶜ, fun j => @MeasurableSet.compl X _ mG (hB j), ?_⟩
        ext x
        obtain ⟨j₀, hj₀⟩ := R.exists_mem x
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · intro hnot
          exact ⟨j₀, hj₀, fun hBj₀ => hnot ⟨j₀, hj₀, hBj₀⟩⟩
        · rintro ⟨j, hj, hnotBj⟩ ⟨k, hk, hBk⟩
          have hjk : j = k := R.mem_unique hj hk
          subst hjk
          exact hnotBj hBk
      measurableSet_iUnion := by
        intro f hf
        choose B hB hfeq using hf
        refine ⟨fun j => ⋃ k : ℕ, B k j,
          fun j => @MeasurableSet.iUnion X ℕ mG _ _ (fun k => hB k j), ?_⟩
        ext x
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨k, hfk⟩
          rw [hfeq k] at hfk
          rcases Set.mem_iUnion.mp hfk with ⟨j, hj, hBkj⟩
          exact ⟨j, hj, k, hBkj⟩
        · rintro ⟨j, hj, k, hBkj⟩
          refine ⟨k, ?_⟩
          rw [hfeq k]
          exact Set.mem_iUnion.mpr ⟨j, hj, hBkj⟩ }
  have heq : R.sigma ⊔ mG = mCustom := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · apply MeasurableSpace.generateFrom_le
        rintro _ ⟨j₀, rfl⟩
        refine ⟨fun j => if j = j₀ then Set.univ else ∅, fun j => ?_, ?_⟩
        · by_cases h : j = j₀ <;> simp [h, @MeasurableSet.univ X mG, @MeasurableSet.empty X mG]
        · ext x
          simp only [Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · intro hx; exact ⟨j₀, hx, by simp⟩
          · rintro ⟨j, hj, hif⟩
            by_cases h : j = j₀
            · subst h; exact hj
            · simp [h] at hif
      · intro B₀ hB₀
        refine ⟨fun _ => B₀, fun _ => hB₀, ?_⟩
        rw [← Set.iUnion_inter, R.cover, Set.univ_inter]
    · rintro t ⟨B, hB, rfl⟩
      refine @MeasurableSet.iUnion X (Fin R.n) (R.sigma ⊔ mG) _ _ fun j =>
        @MeasurableSet.inter X (R.sigma ⊔ mG) _ _
          ((le_sup_left : R.sigma ≤ R.sigma ⊔ mG) _ (R.measurableSet_sigma_part j))
          ((le_sup_right : mG ≤ R.sigma ⊔ mG) _ (hB j))
  rw [heq]
  rfl

/-- Indicator of a measurable set is integrable and takes values in `[0, 1]`. -/
private lemma integrable_part_indicator {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (Q : MeasPartition mX) (i : Fin Q.n) :
    Integrable ((Q.parts i).indicator (fun _ => (1 : ℝ))) μ :=
  (integrable_const (1 : ℝ)).indicator (Q.meas i)

/-- Conditional expectation of an atom indicator lies in `[0, 1]` almost everywhere. -/
private lemma condExp_part_indicator_bounds {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) (i : Fin Q.n) :
    ∀ᵐ x ∂μ, 0 ≤ (μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x ∧
      (μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x ≤ 1 := by
  have : SigmaFinite (μ.trim hmG) := inferInstance
  let ind := (Q.parts i).indicator (fun _ => (1 : ℝ))
  have hind_nn : 0 ≤ᵐ[μ] ind :=
    Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hind_le : ind ≤ᵐ[μ] (fun _ => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Q.parts i <;> simp [ind, hx]
  have h1 := condExp_nonneg (m := mG) hind_nn
  have h2 := condExp_mono (m := mG) (integrable_part_indicator Q i) (integrable_const (1 : ℝ)) hind_le
  have h3 : μ[fun _ : X => (1 : ℝ) | mG] =ᵐ[μ] fun _ => (1 : ℝ) := by
    rw [condExp_const hmG (1 : ℝ)]
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  exact ⟨hx1, hx2.trans_eq hx3⟩

/-- `negMulLog` of a conditional atom probability is bounded in `[0, 1]` a.e. and integrable. -/
private lemma integrable_negMulLog_condExp_part {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) (i : Fin Q.n) :
    Integrable (fun x =>
      Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x)) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
  · exact (Real.continuous_negMulLog.comp_aestronglyMeasurable
      (stronglyMeasurable_condExp.mono hmG).aestronglyMeasurable)
  · filter_upwards [condExp_part_indicator_bounds mG Q hmG i] with x ⟨h0, h1⟩
    have hnn : 0 ≤ Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x) :=
      Real.negMulLog_nonneg h0 h1
    have hle : Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x) ≤ 1 :=
      (Real.negMulLog_le_one_sub_self h0).trans (by linarith)
    rw [Real.norm_of_nonneg hnn]
    exact hle

/-- `condEntropy` equals the sum of the atom integrals. -/
private lemma condEntropy_eq_sum_integral {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ Q mG =
      ∑ i : Fin Q.n, ∫ x,
        Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x) ∂μ := by
  unfold condEntropy
  exact integral_finsetSum Finset.univ fun i _ => integrable_negMulLog_condExp_part mG Q hmG i

/-- Conditional entropy is non-negative. -/
private lemma condEntropy_nonneg {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) :
    0 ≤ condEntropy μ Q mG := by
  apply integral_nonneg_of_ae
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin Q.n,
      0 ≤ (μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x ∧
        (μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x ≤ 1 :=
    ae_all_iff.mpr (fun i => condExp_part_indicator_bounds mG Q hmG i)
  filter_upwards [hall] with x hx
  exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hx i).1 (hx i).2

/-- At `mG = ⊥`, conditional entropy reduces to Shannon entropy. -/
private lemma condEntropy_bot {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (Q : MeasPartition mX) :
    condEntropy μ Q ⊥ = shannonEntropy μ Q := by
  rw [condEntropy_eq_sum_integral ⊥ Q bot_le]
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [condExp_bot]
  have hint : ∫ y, (Q.parts i).indicator (fun _ => (1 : ℝ)) y ∂μ = (μ (Q.parts i)).toReal := by
    rw [integral_indicator (Q.meas i), setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  simp [hint]

/-- Shannon entropy is non-negative. -/
private lemma shannonEntropy_nonneg {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (Q : MeasPartition mX) :
    0 ≤ shannonEntropy μ Q := by
  rw [← condEntropy_bot]
  exact condEntropy_nonneg ⊥ Q bot_le

/-- When `Q.sigma ≤ mG`, `condEntropy μ Q mG = 0`. -/
private lemma condEntropy_eq_zero_of_le {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) (hle : Q.sigma ≤ mG) :
    condEntropy μ Q mG = 0 := by
  have : SigmaFinite (μ.trim hmG) := inferInstance
  rw [condEntropy_eq_sum_integral mG Q hmG]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmeas : StronglyMeasurable[mG] ((Q.parts i).indicator (fun _ => (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (hle _ (Q.measurableSet_sigma_part i))
  have hce : μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG] =
      (Q.parts i).indicator (fun _ => (1 : ℝ)) :=
    condExp_of_stronglyMeasurable hmG hmeas (integrable_part_indicator Q i)
  rw [hce]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Q.parts i <;> simp [hx]

/-- Monotonicity of conditional entropy: conditioning on more information reduces entropy. -/
private lemma condEntropy_anti {X : Type*}
    {mG₁ mG₂ : MeasurableSpace X} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (h12 : mG₁ ≤ mG₂) (h2 : mG₂ ≤ mX) :
    condEntropy μ Q mG₂ ≤ condEntropy μ Q mG₁ := by
  have h1 : mG₁ ≤ mX := h12.trans h2
  have : SigmaFinite (μ.trim h1) := inferInstance
  have : SigmaFinite (μ.trim h2) := inferInstance
  rw [condEntropy_eq_sum_integral mG₂ Q h2, condEntropy_eq_sum_integral mG₁ Q h1]
  refine Finset.sum_le_sum fun i _ => ?_
  let f₂ := μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG₂]
  have hf₂_nn : ∀ᵐ x ∂μ, f₂ x ∈ Set.Ici (0 : ℝ) := by
    filter_upwards [condExp_part_indicator_bounds mG₂ Q h2 i] with x hx
    exact hx.1
  have hjen : μ[Real.negMulLog ∘ f₂ | mG₁] ≤ᵐ[μ] Real.negMulLog ∘ μ[f₂ | mG₁] :=
    Real.concaveOn_negMulLog.condExp_map_le h1
      Real.continuous_negMulLog.continuousOn.upperSemicontinuousOn
      hf₂_nn isClosed_Ici integrable_condExp (integrable_negMulLog_condExp_part mG₂ Q h2 i)
  have htower : μ[f₂ | mG₁] =ᵐ[μ] μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG₁] :=
    condExp_condExp_of_le h12 h2
  have hle_ae : (Real.negMulLog ∘ μ[f₂ | mG₁]) =ᵐ[μ]
      (fun x => Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG₁]) x)) := by
    filter_upwards [htower] with x hx
    simp [Function.comp, hx]
  calc
    ∫ x, Real.negMulLog (f₂ x) ∂μ
      = ∫ x, (μ[Real.negMulLog ∘ f₂ | mG₁]) x ∂μ := (integral_condExp h1).symm
    _ ≤ ∫ x, (Real.negMulLog ∘ μ[f₂ | mG₁]) x ∂μ :=
        integral_mono_ae integrable_condExp
          ((integrable_negMulLog_condExp_part mG₁ Q h1 i).congr hle_ae.symm) hjen
    _ = ∫ x, Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG₁]) x) ∂μ :=
        integral_congr_ae hle_ae

/-- Conditional entropy is bounded by Shannon entropy. -/
private lemma condEntropy_le_shannonEntropy {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ Q mG ≤ shannonEntropy μ Q := by
  rw [← condEntropy_bot]
  exact condEntropy_anti Q bot_le hmG

/-- Explicit conditional expectation formula given `R.sigma ⊔ mG` for a `[0, 1]`-valued function. -/
private lemma condExp_sup_sigma_ae_eq {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (R : MeasPartition mX) (hmG : mG ≤ mX)
    (f : X → ℝ) (hf_int : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (fun x => ∑ j : Fin R.n,
      (R.parts j).indicator (fun y =>
        (μ[(R.parts j).indicator f | mG] y) /
          (μ[(R.parts j).indicator (fun _ => (1 : ℝ)) | mG] y)) x)
      =ᵐ[μ] μ[f | R.sigma ⊔ mG] := by
  have : SigmaFinite (μ.trim hmG) := inferInstance
  have hm' : R.sigma ⊔ mG ≤ mX := sup_le R.sigma_le hmG
  have : SigmaFinite (μ.trim hm') := inferInstance
  let a : Fin R.n → X → ℝ := fun j => μ[(R.parts j).indicator f | mG]
  let b : Fin R.n → X → ℝ := fun j => μ[(R.parts j).indicator (fun _ => (1 : ℝ)) | mG]
  let g : X → ℝ := fun x => ∑ j : Fin R.n, (R.parts j).indicator (fun y => a j y / b j y) x
  have hab : ∀ j : Fin R.n, ∀ᵐ x ∂μ, 0 ≤ a j x ∧ a j x ≤ b j x ∧ b j x ≤ 1 := by
    intro j
    have hnn : 0 ≤ᵐ[μ] (R.parts j).indicator f :=
      Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun y _ => hf0 y) x
    have hle : (R.parts j).indicator f ≤ᵐ[μ] (R.parts j).indicator (fun _ => (1 : ℝ)) :=
      Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ R.parts j <;> simp [hx, hf1 x]
    filter_upwards [condExp_nonneg (m := mG) hnn,
      condExp_mono (m := mG) (hf_int.indicator (R.meas j)) (integrable_part_indicator R j) hle,
      condExp_part_indicator_bounds mG R hmG j] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3.2⟩
  have hgm : StronglyMeasurable[R.sigma ⊔ mG] g := by
    dsimp only [g]
    refine stronglyMeasurable_finset_fun_sum (R.sigma ⊔ mG) Finset.univ _ fun j _ => ?_
    have ha_sm : StronglyMeasurable[mG] (a j) := stronglyMeasurable_condExp
    have hb_sm : StronglyMeasurable[mG] (b j) := stronglyMeasurable_condExp
    have hsm : StronglyMeasurable[R.sigma ⊔ mG] (fun y => a j y / b j y) :=
      (ha_sm.mono (le_sup_right : mG ≤ R.sigma ⊔ mG)).div
        (hb_sm.mono (le_sup_right : mG ≤ R.sigma ⊔ mG))
    exact hsm.indicator ((le_sup_left : R.sigma ≤ R.sigma ⊔ mG) _ (R.measurableSet_sigma_part j))
  have hgbdd : ∀ᵐ x ∂μ, 0 ≤ g x ∧ g x ≤ 1 := by
    filter_upwards [ae_all_iff.mpr hab] with x hx
    obtain ⟨j₀, hj₀⟩ := R.exists_mem x
    have hg_eq : g x = a j₀ x / b j₀ x := by
      dsimp only [g]
      rw [Finset.sum_eq_single j₀]
      · simp [Set.indicator_of_mem hj₀]
      · intro j _ hjj₀
        have hnot : x ∉ R.parts j := fun hj => hjj₀ (R.mem_unique hj hj₀)
        simp [Set.indicator_of_notMem hnot]
      · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
    rw [hg_eq]
    rcases hx j₀ with ⟨ha0, hab_le, _⟩
    by_cases hb0 : b j₀ x = 0
    · simp [hb0]
    · have hbpos : 0 < b j₀ x := lt_of_le_of_ne (ha0.trans hab_le) (Ne.symm hb0)
      exact ⟨div_nonneg ha0 hbpos.le, (div_le_one hbpos).mpr hab_le⟩
  have hg_int : Integrable g μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hgm.mono hm').aestronglyMeasurable ?_
    filter_upwards [hgbdd] with x ⟨h0, h1⟩
    rw [Real.norm_of_nonneg h0]
    exact h1
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' hf_int
    (fun s _ _ => hg_int.integrableOn) (fun s hs _ => ?_) hgm.aestronglyMeasurable
  rcases (measurableSet_sup_sigma_iff mG R s).mp hs with ⟨B, hB, rfl⟩
  have hdisj : Pairwise (fun j k : Fin R.n => Disjoint (R.parts j ∩ B j) (R.parts k ∩ B k)) :=
    fun j k hjk => (R.disj hjk).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_inter : ∀ j, MeasurableSet[mX] (R.parts j ∩ B j) :=
    fun j => (R.meas j).inter (hmG _ (hB j))
  rw [integral_iUnion_fintype hmeas_inter hdisj (fun _ => hg_int.integrableOn),
      integral_iUnion_fintype hmeas_inter hdisj (fun _ => hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hratio_sm : StronglyMeasurable[mG] (fun x => a j x / b j x) :=
    (stronglyMeasurable_condExp (m := mG)).div (stronglyMeasurable_condExp (m := mG))
  have hratio_bdd : ∀ᵐ x ∂μ, ‖a j x / b j x‖ ≤ 1 := by
    filter_upwards [hab j] with x ⟨ha0, hab_le, _⟩
    by_cases hb0 : b j x = 0
    · simp [hb0]
    · have hbpos : 0 < b j x := lt_of_le_of_ne (ha0.trans hab_le) (Ne.symm hb0)
      rw [Real.norm_of_nonneg (div_nonneg ha0 hbpos.le)]
      exact (div_le_one hbpos).mpr hab_le
  have hratio_int : Integrable (fun x => a j x / b j x) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hratio_sm.mono hmG).aestronglyMeasurable hratio_bdd
  have hprod_int : Integrable (fun x =>
      (R.parts j).indicator (fun _ => (1 : ℝ)) x * (a j x / b j x)) μ :=
    (hratio_int.indicator (R.meas j)).congr (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ R.parts j <;> simp [hx])
  have hset_g : ∫ x in R.parts j ∩ B j, g x ∂μ =
      ∫ x in B j, (R.parts j).indicator (fun _ => (1 : ℝ)) x * (a j x / b j x) ∂μ := by
    rw [← integral_indicator (hmeas_inter j), ← integral_indicator (hmG _ (hB j))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hBj : x ∈ B j
    · by_cases hRj : x ∈ R.parts j
      · have hgx : g x = a j x / b j x := by
          dsimp only [g]
          rw [Finset.sum_eq_single j]
          · simp [Set.indicator_of_mem hRj]
          · intro k _ hkj
            simp [Set.indicator_of_notMem (fun hk => hkj (R.mem_unique hk hRj))]
          · intro hmem; exact absurd (Finset.mem_univ j) hmem
        simp [hBj, hRj, hgx]
      · simp [hBj, hRj]
    · simp [hBj]
  rw [hset_g]
  have hpull : μ[(fun x => (R.parts j).indicator (fun _ => (1 : ℝ)) x * (a j x / b j x)) | mG]
      =ᵐ[μ] (fun x => b j x * (a j x / b j x)) :=
    condExp_mul_of_stronglyMeasurable_right hratio_sm hprod_int (integrable_part_indicator R j)
  have hcancel : (fun x => b j x * (a j x / b j x)) =ᵐ[μ] a j := by
    filter_upwards [hab j] with x ⟨ha0, hab_le, _⟩
    by_cases hb0 : b j x = 0
    · have ha_eq : a j x = 0 := le_antisymm (hab_le.trans_eq hb0) ha0
      simp [hb0, ha_eq]
    · exact mul_div_cancel₀ (a j x) hb0
  calc
    ∫ x in B j, (R.parts j).indicator (fun _ => (1 : ℝ)) x * (a j x / b j x) ∂μ
      = ∫ x in B j,
          (μ[(fun x => (R.parts j).indicator (fun _ => (1 : ℝ)) x * (a j x / b j x)) | mG]) x ∂μ :=
        (setIntegral_condExp hmG hprod_int (hB j)).symm
    _ = ∫ x in B j, a j x ∂μ :=
        setIntegral_congr_ae (hmG _ (hB j))
          ((hpull.trans hcancel).mono fun x hx _ => hx)
    _ = ∫ x in B j, (R.parts j).indicator f x ∂μ :=
        setIntegral_condExp hmG (hf_int.indicator (R.meas j)) (hB j)
    _ = ∫ x in R.parts j ∩ B j, f x ∂μ := by
        rw [← integral_indicator (hmG _ (hB j)), ← integral_indicator (hmeas_inter j)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hBj : x ∈ B j <;> by_cases hRj : x ∈ R.parts j <;> simp [hBj, hRj]

private lemma join_parts_finProdFinEquiv {X : Type*} {mX : MeasurableSpace X}
    (Q R : MeasPartition mX) (i : Fin Q.n) (j : Fin R.n) :
    (Q.join R).parts (finProdFinEquiv (i, j)) = Q.parts i ∩ R.parts j := by
  unfold MeasPartition.join
  simp

/-- Chain rule for conditional entropy:
`H(Q ∨ R | mG) = H(R | mG) + H(Q | R.sigma ⊔ mG)`. -/
private lemma condEntropy_join {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q R : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ (Q.join R) mG = condEntropy μ R mG + condEntropy μ Q (R.sigma ⊔ mG) := by
  have : SigmaFinite (μ.trim hmG) := inferInstance
  have hm' : R.sigma ⊔ mG ≤ mX := sup_le R.sigma_le hmG
  rw [condEntropy_eq_sum_integral mG (Q.join R) hmG,
      condEntropy_eq_sum_integral mG R hmG,
      condEntropy_eq_sum_integral (R.sigma ⊔ mG) Q hm']
  let a : Fin Q.n → Fin R.n → X → ℝ := fun i j =>
    μ[(Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) | mG]
  let b : Fin R.n → X → ℝ := fun j =>
    μ[(R.parts j).indicator (fun _ => (1 : ℝ)) | mG]
  have hLHS : (∑ p : Fin (Q.join R).n,
      ∫ x, Real.negMulLog ((μ[((Q.join R).parts p).indicator (fun _ => (1 : ℝ)) | mG]) x) ∂μ) =
      ∑ j : Fin R.n, ∑ i : Fin Q.n, ∫ x, Real.negMulLog (a i j x) ∂μ := by
    change (∑ p : Fin (Q.n * R.n),
        ∫ x, Real.negMulLog
          ((μ[((Q.join R).parts p).indicator (fun _ : X => (1 : ℝ)) | mG]) x) ∂μ) =
      ∑ j : Fin R.n, ∑ i : Fin Q.n, ∫ x, Real.negMulLog (a i j x) ∂μ
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [join_parts_finProdFinEquiv]
  rw [hLHS]
  have hQ_term : ∀ i : Fin Q.n,
      ∫ x, Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | R.sigma ⊔ mG]) x) ∂μ =
      ∑ j : Fin R.n, ∫ x, b j x * Real.negMulLog (a i j x / b j x) ∂μ := by
    intro i
    have hfi0 : ∀ x, 0 ≤ (Q.parts i).indicator (fun _ => (1 : ℝ)) x :=
      fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hfi1 : ∀ x, (Q.parts i).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      intro x; by_cases hx : x ∈ Q.parts i <;> simp [hx]
    have hce := condExp_sup_sigma_ae_eq (μ := μ) mG R hmG
      ((Q.parts i).indicator (fun _ => (1 : ℝ))) (integrable_part_indicator (μ := μ) Q i) hfi0 hfi1
    have hind_eq : ∀ j : Fin R.n,
        (R.parts j).indicator ((Q.parts i).indicator (fun _ => (1 : ℝ))) =
          (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) := by
      intro j; ext x
      by_cases hR : x ∈ R.parts j <;> by_cases hQ : x ∈ Q.parts i <;> simp [hR, hQ]
    have hpt : ∀ᵐ x ∂μ,
        Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | R.sigma ⊔ mG]) x) =
        ∑ j : Fin R.n,
          (R.parts j).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (a i j x / b j x) := by
      filter_upwards [hce] with x hx
      rw [← hx]
      obtain ⟨j₀, hj₀⟩ := R.exists_mem x
      have h1 : (∑ j : Fin R.n,
          (R.parts j).indicator (fun y =>
            (μ[(R.parts j).indicator ((Q.parts i).indicator (fun _ => (1 : ℝ))) | mG] y) /
              b j y) x) = a i j₀ x / b j₀ x := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_of_mem hj₀, hind_eq, a]
        · intro j _ hjj₀
          simp [Set.indicator_of_notMem (fun hj => hjj₀ (R.mem_unique hj hj₀))]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      have h2 : (∑ j : Fin R.n,
          (R.parts j).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (a i j x / b j x)) =
          Real.negMulLog (a i j₀ x / b j₀ x) := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_of_mem hj₀]
        · intro j _ hjj₀
          simp [Set.indicator_of_notMem (fun hj => hjj₀ (R.mem_unique hj hj₀))]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      rw [h1, h2]
    rw [integral_congr_ae hpt]
    have hab_ij : ∀ j : Fin R.n, ∀ᵐ x ∂μ, 0 ≤ a i j x ∧ a i j x ≤ b j x := by
      intro j
      have hnn : 0 ≤ᵐ[μ] (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) :=
        Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
      have hle : (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ]
          (R.parts j).indicator (fun _ => (1 : ℝ)) :=
        Filter.Eventually.of_forall fun x => by
          by_cases hR : x ∈ R.parts j <;> by_cases hQ : x ∈ Q.parts i <;> simp [hR, hQ]
      filter_upwards [condExp_nonneg (m := mG) hnn,
        condExp_mono (m := mG)
          ((integrable_const (1 : ℝ)).indicator ((Q.meas i).inter (R.meas j)))
          (integrable_part_indicator R j) hle] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    have hnml_int : ∀ j : Fin R.n,
        Integrable (fun x => Real.negMulLog (a i j x / b j x)) μ := by
      intro j
      have hsm : StronglyMeasurable[mG] (fun x => Real.negMulLog (a i j x / b j x)) :=
        Real.continuous_negMulLog.comp_stronglyMeasurable
          ((stronglyMeasurable_condExp (m := mG)).div (stronglyMeasurable_condExp (m := mG)))
      refine Integrable.mono' (integrable_const (1 : ℝ)) (hsm.mono hmG).aestronglyMeasurable ?_
      filter_upwards [hab_ij j] with x ⟨ha0, hab_le⟩
      have hd0 : 0 ≤ a i j x / b j x := by
        by_cases hb0 : b j x = 0
        · simp [hb0]
        · exact div_nonneg ha0 (lt_of_le_of_ne (ha0.trans hab_le) (Ne.symm hb0)).le
      have hd1 : a i j x / b j x ≤ 1 := by
        by_cases hb0 : b j x = 0
        · simp [hb0]
        · exact (div_le_one (lt_of_le_of_ne (ha0.trans hab_le) (Ne.symm hb0))).mpr hab_le
      rw [Real.norm_of_nonneg (Real.negMulLog_nonneg hd0 hd1)]
      exact (Real.negMulLog_le_one_sub_self hd0).trans (by linarith)
    have hprod_int : ∀ j : Fin R.n, Integrable (fun x =>
        (R.parts j).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (a i j x / b j x)) μ := by
      intro j
      exact ((hnml_int j).indicator (R.meas j)).congr (Filter.Eventually.of_forall fun x => by
        by_cases hx : x ∈ R.parts j <;> simp [hx])
    rw [integral_finsetSum Finset.univ (fun j _ => hprod_int j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : StronglyMeasurable[mG] (fun x => Real.negMulLog (a i j x / b j x)) :=
      Real.continuous_negMulLog.comp_stronglyMeasurable
        ((stronglyMeasurable_condExp (m := mG)).div (stronglyMeasurable_condExp (m := mG)))
    have hpull : μ[(fun x =>
        (R.parts j).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (a i j x / b j x)) | mG]
        =ᵐ[μ] (fun x => b j x * Real.negMulLog (a i j x / b j x)) :=
      condExp_mul_of_stronglyMeasurable_right hsm (hprod_int j) (integrable_part_indicator R j)
    calc
      ∫ x, (R.parts j).indicator (fun _ => (1 : ℝ)) x * Real.negMulLog (a i j x / b j x) ∂μ
        = ∫ x, (μ[(fun x =>
            (R.parts j).indicator (fun _ => (1 : ℝ)) x *
              Real.negMulLog (a i j x / b j x)) | mG]) x ∂μ :=
          (integral_condExp hmG).symm
      _ = ∫ x, b j x * Real.negMulLog (a i j x / b j x) ∂μ :=
          integral_congr_ae hpull
  simp_rw [hQ_term]
  rw [Finset.sum_comm (f := fun i j => ∫ x, b j x * Real.negMulLog (a i j x / b j x) ∂μ),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsum_a : (∑ i : Fin Q.n, a i j) =ᵐ[μ] b j := by
    have hpt_ind : (∑ i : Fin Q.n, (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ))) =
        (R.parts j).indicator (fun _ => (1 : ℝ)) := by
      ext x
      simp only [Finset.sum_apply]
      by_cases hR : x ∈ R.parts j
      · obtain ⟨i₀, hi₀⟩ := Q.exists_mem x
        rw [Finset.sum_eq_single i₀]
        · simp [hR, hi₀]
        · intro i _ hii₀
          have hnot : x ∉ Q.parts i := fun hi => hii₀ (Q.mem_unique hi hi₀)
          simp [hR, hnot]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      · simp [hR]
    have hce_sum := condExp_finsetSum (μ := μ) (s := Finset.univ)
      (f := fun i : Fin Q.n => (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)))
      (fun i _ => (integrable_const (1 : ℝ)).indicator ((Q.meas i).inter (R.meas j))) mG
    rw [hpt_ind] at hce_sum
    exact hce_sum.symm
  have hab_j : ∀ i : Fin Q.n, ∀ᵐ x ∂μ, 0 ≤ a i j x ∧ a i j x ≤ b j x ∧ b j x ≤ 1 := by
    intro i
    have hnn : 0 ≤ᵐ[μ] (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) :=
      Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hle : (Q.parts i ∩ R.parts j).indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ]
        (R.parts j).indicator (fun _ => (1 : ℝ)) :=
      Filter.Eventually.of_forall fun x => by
        by_cases hR : x ∈ R.parts j <;> by_cases hQ : x ∈ Q.parts i <;> simp [hR, hQ]
    filter_upwards [condExp_nonneg (m := mG) hnn,
      condExp_mono (m := mG)
        ((integrable_const (1 : ℝ)).indicator ((Q.meas i).inter (R.meas j)))
        (integrable_part_indicator R j) hle,
      condExp_part_indicator_bounds mG R hmG j] with x hx1 hx2 hx3
    exact ⟨hx1, hx2, hx3.2⟩
  have ha_int : ∀ i : Fin Q.n, Integrable (fun x => Real.negMulLog (a i j x)) μ := by
    intro i
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_negMulLog.comp_aestronglyMeasurable
        ((stronglyMeasurable_condExp (m := mG)).mono hmG).aestronglyMeasurable) ?_
    filter_upwards [hab_j i] with x ⟨ha0, hab_le, hb1⟩
    rw [Real.norm_of_nonneg (Real.negMulLog_nonneg ha0 (hab_le.trans hb1))]
    exact (Real.negMulLog_le_one_sub_self ha0).trans (by linarith)
  have hbnml_int : ∀ i : Fin Q.n,
      Integrable (fun x => b j x * Real.negMulLog (a i j x / b j x)) μ := by
    intro i
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((((stronglyMeasurable_condExp (m := mG)).mono hmG).aestronglyMeasurable).mul
        (Real.continuous_negMulLog.comp_aestronglyMeasurable
          ((((stronglyMeasurable_condExp (m := mG)).mono hmG).div
            ((stronglyMeasurable_condExp (m := mG)).mono hmG)).aestronglyMeasurable))) ?_
    filter_upwards [hab_j i] with x ⟨ha0, hab_le, hb1⟩
    have hb0 : 0 ≤ b j x := ha0.trans hab_le
    have hd0 : 0 ≤ a i j x / b j x := by
      by_cases hbz : b j x = 0
      · simp [hbz]
      · exact div_nonneg ha0 (lt_of_le_of_ne hb0 (Ne.symm hbz)).le
    have hd1 : a i j x / b j x ≤ 1 := by
      by_cases hbz : b j x = 0
      · simp [hbz]
      · exact (div_le_one (lt_of_le_of_ne hb0 (Ne.symm hbz))).mpr hab_le
    have hnn : 0 ≤ b j x * Real.negMulLog (a i j x / b j x) :=
      mul_nonneg hb0 (Real.negMulLog_nonneg hd0 hd1)
    rw [Real.norm_of_nonneg hnn]
    calc
      b j x * Real.negMulLog (a i j x / b j x)
        ≤ 1 * 1 := mul_le_mul hb1 ((Real.negMulLog_le_one_sub_self hd0).trans (by linarith))
            (Real.negMulLog_nonneg hd0 hd1) zero_le_one
      _ = 1 := one_mul 1
  rw [← integral_finsetSum Finset.univ (fun i _ => ha_int i),
      ← integral_finsetSum Finset.univ (fun i _ => hbnml_int i),
      ← integral_add (integrable_negMulLog_condExp_part mG R hmG j)
        (integrable_finsetSum Finset.univ (fun i _ => hbnml_int i))]
  refine integral_congr_ae ?_
  filter_upwards [hsum_a, ae_all_iff.mpr hab_j] with x hsum_x hab_x
  simp only [Finset.sum_apply] at hsum_x ⊢
  by_cases hbz : b j x = 0
  · have haz : ∀ i : Fin Q.n, a i j x = 0 := fun i =>
      le_antisymm ((hab_x i).2.1.trans_eq hbz) (hab_x i).1
    have hbz' : (μ[(R.parts j).indicator (fun _ => (1 : ℝ)) | mG]) x = 0 := hbz
    simp [hbz, hbz', haz]
  · have hsplit : ∀ i : Fin Q.n,
        Real.negMulLog (a i j x) =
          b j x * Real.negMulLog (a i j x / b j x) +
            (a i j x / b j x) * Real.negMulLog (b j x) := by
      intro i
      have hmul : (a i j x / b j x) * b j x = a i j x := div_mul_cancel₀ (a i j x) hbz
      conv_lhs => rw [← hmul]
      exact Real.negMulLog_mul (a i j x / b j x) (b j x)
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum_x, div_self hbz,
      one_mul, add_comm]

/-- Chain rule for Shannon entropy: `H(Q ∨ R) = H(R) + H(Q | R.sigma)`. -/
private lemma shannonEntropy_join {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    shannonEntropy μ (Q.join R) = shannonEntropy μ R + condEntropy μ Q R.sigma := by
  rw [← condEntropy_bot (Q.join R), condEntropy_join ⊥ Q R bot_le, condEntropy_bot R, sup_bot_eq]

/-- Symmetry of `condEntropy` under `Q.join R` vs `R.join Q`. -/
private lemma condEntropy_join_comm {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q R : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ (Q.join R) mG = condEntropy μ (R.join Q) mG := by
  rw [condEntropy_eq_sum_integral mG (Q.join R) hmG,
      condEntropy_eq_sum_integral mG (R.join Q) hmG]
  change (∑ p : Fin (Q.n * R.n),
      ∫ x, Real.negMulLog
        ((μ[((Q.join R).parts p).indicator (fun _ : X => (1 : ℝ)) | mG]) x) ∂μ) =
    ∑ p : Fin (R.n * Q.n),
      ∫ x, Real.negMulLog
        ((μ[((R.join Q).parts p).indicator (fun _ : X => (1 : ℝ)) | mG]) x) ∂μ
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [join_parts_finProdFinEquiv, join_parts_finProdFinEquiv, Set.inter_comm]

/-- Monotonicity of conditional entropy in the partition `Q`: if `Q.sigma ≤ R.sigma`,
then `condEntropy μ Q mG ≤ condEntropy μ R mG`. -/
private lemma condEntropy_mono_sigma {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Q R : MeasPartition mX} (hle : Q.sigma ≤ R.sigma) (hmG : mG ≤ mX) :
    condEntropy μ Q mG ≤ condEntropy μ R mG := by
  have h1 := condEntropy_join (μ := μ) mG Q R hmG
  have h2 := condEntropy_join (μ := μ) mG R Q hmG
  have hcomm := condEntropy_join_comm (μ := μ) mG Q R hmG
  have hzero : condEntropy μ Q (R.sigma ⊔ mG) = 0 :=
    condEntropy_eq_zero_of_le (R.sigma ⊔ mG) Q (sup_le R.sigma_le hmG)
      (hle.trans le_sup_left)
  have hnn : 0 ≤ condEntropy μ R (Q.sigma ⊔ mG) :=
    condEntropy_nonneg (Q.sigma ⊔ mG) R (sup_le Q.sigma_le hmG)
  linarith

/-- If `Q.sigma = R.sigma`, then `condEntropy μ Q mG = condEntropy μ R mG`. -/
private lemma condEntropy_congr_sigma {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Q R : MeasPartition mX} (heq : Q.sigma = R.sigma) (hmG : mG ≤ mX) :
    condEntropy μ Q mG = condEntropy μ R mG :=
  le_antisymm (condEntropy_mono_sigma (μ := μ) mG heq.le hmG)
    (condEntropy_mono_sigma (μ := μ) mG heq.ge hmG)

/-- Monotonicity of Shannon entropy in `.sigma`. -/
private lemma shannonEntropy_mono_sigma {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Q R : MeasPartition mX} (hle : Q.sigma ≤ R.sigma) :
    shannonEntropy μ Q ≤ shannonEntropy μ R := by
  rw [← condEntropy_bot (μ := μ) Q, ← condEntropy_bot (μ := μ) R]
  exact condEntropy_mono_sigma (μ := μ) ⊥ hle bot_le

/-- Congruence of Shannon entropy in `.sigma`. -/
private lemma shannonEntropy_congr_sigma {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {Q R : MeasPartition mX} (heq : Q.sigma = R.sigma) :
    shannonEntropy μ Q = shannonEntropy μ R :=
  le_antisymm (shannonEntropy_mono_sigma heq.le) (shannonEntropy_mono_sigma heq.ge)

/-- Subadditivity of conditional entropy: `H(Q ∨ R | mG) ≤ H(Q | mG) + H(R | mG)`. -/
private lemma condEntropy_join_le {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q R : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ (Q.join R) mG ≤ condEntropy μ Q mG + condEntropy μ R mG := by
  rw [condEntropy_join mG Q R hmG, add_comm]
  gcongr
  exact condEntropy_anti Q le_sup_right (sup_le R.sigma_le hmG)

/-- Subadditivity of Shannon entropy: `H(Q ∨ R) ≤ H(Q) + H(R)`. -/
private lemma shannonEntropy_join_le {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    shannonEntropy μ (Q.join R) ≤ shannonEntropy μ Q + shannonEntropy μ R := by
  rw [← condEntropy_bot (Q.join R), ← condEntropy_bot Q, ← condEntropy_bot R]
  exact condEntropy_join_le ⊥ Q R bot_le

/-- Conditional entropy of `MeasPartition.trivial` is `0`. -/
private lemma condEntropy_trivial {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hmG : mG ≤ mX) :
    condEntropy μ (MeasPartition.trivial mX) mG = 0 :=
  condEntropy_eq_zero_of_le mG (MeasPartition.trivial mX) hmG
    (MeasPartition.sigma_trivial.trans_le bot_le)

/-- Shannon entropy of `MeasPartition.trivial` is `0`. -/
private lemma shannonEntropy_trivial {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] :
    shannonEntropy μ (MeasPartition.trivial mX) = 0 := by
  rw [← condEntropy_bot]
  exact condEntropy_trivial ⊥ bot_le

/-- Helper: pulling back a sub-`σ`-algebra `mH ≤ mX` along `A.act g` stays `≤ mX`. -/
private lemma comap_act_le_mX {G X : Type*} [AddCommGroup G]
    (mH : MeasurableSpace X) [mX : MeasurableSpace X] {μ : Measure X}
    (A : MPAction G X μ) (g : G) (hmH : mH ≤ mX) :
    mH.comap (A.act g) ≤ mX := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact (A.mp g).measurable (hmH _ ht)

/-- Measure-preserving group action covariance of conditional expectation and conditional entropy. -/
private lemma condEntropy_comap_act {G X : Type*} [AddCommGroup G]
    (mG : MeasurableSpace X) [mX : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (A : MPAction G X μ) (g : G)
    (Q : MeasPartition mX) (hmG : mG ≤ mX) :
    condEntropy μ (Q.comap (A.mp g).measurable) mG =
      condEntropy μ Q (mG.comap (A.act (-g))) := by
  have hmG' : mG.comap (A.act (-g)) ≤ mX := comap_act_le_mX mG A (-g) hmG
  have : SigmaFinite (μ.trim hmG) := inferInstance
  have : SigmaFinite (μ.trim hmG') := inferInstance
  rw [condEntropy_eq_sum_integral mG (Q.comap (A.mp g).measurable) hmG,
      condEntropy_eq_sum_integral (mG.comap (A.act (-g))) Q hmG']
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomap_inv : (mG.comap (A.act (-g))).comap (A.act g) = mG := by
    rw [MeasurableSpace.comap_comp]
    have hcomp : A.act (-g) ∘ A.act g = id := by
      ext x; simp [Function.comp, ← A.act_add, A.act_zero]
    rw [hcomp, MeasurableSpace.comap_id]
  let h : X → ℝ := μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG.comap (A.act (-g))]
  have hh_meas : @Measurable X ℝ mG _ (h ∘ A.act g) := by
    rw [← hcomap_inv]
    have hg_m : @Measurable X ℝ (mG.comap (A.act (-g))) _ h :=
      (stronglyMeasurable_condExp (m := mG.comap (A.act (-g)))).measurable
    have hf_m : @Measurable X X ((mG.comap (A.act (-g))).comap (A.act g))
        (mG.comap (A.act (-g))) (A.act g) := fun _ hs => ⟨_, hs, rfl⟩
    exact hg_m.comp hf_m
  have hh_sm : StronglyMeasurable[mG] (h ∘ A.act g) := hh_meas.stronglyMeasurable
  have hh_int : Integrable (h ∘ A.act g) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hh_sm.mono hmG).aestronglyMeasurable ?_
    have hb := (A.mp g).quasiMeasurePreserving.ae
      (condExp_part_indicator_bounds (mG.comap (A.act (-g))) Q hmG' i)
    filter_upwards [hb] with x ⟨h0, h1⟩
    rw [Function.comp_apply, Real.norm_of_nonneg h0]
    exact h1
  have hind_comp : ((Q.comap (A.mp g).measurable).parts i).indicator (fun _ => (1 : ℝ)) =
      ((Q.parts i).indicator (fun _ => (1 : ℝ))) ∘ A.act g := by
    ext x; simp [MeasPartition.comap, Set.indicator]
  let eMeas : X ≃ᵐ X :=
    { toFun := A.act g
      invFun := A.act (-g)
      left_inv := fun x => by simp [← A.act_add, A.act_zero]
      right_inv := fun x => by simp [← A.act_add, A.act_zero]
      measurable_toFun := (A.mp g).measurable
      measurable_invFun := (A.mp (-g)).measurable }
  have hmp_e : MeasurePreserving eMeas μ μ := A.mp g
  have hce_eq : (h ∘ A.act g) =ᵐ[μ]
      μ[((Q.comap (A.mp g).measurable).parts i).indicator (fun _ => (1 : ℝ)) | mG] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmG
      (integrable_part_indicator (Q.comap (A.mp g).measurable) i)
      (fun s _ _ => hh_int.integrableOn) (fun s hs _ => ?_) hh_sm.aestronglyMeasurable
    have hs_pre : s = A.act g ⁻¹' (A.act (-g) ⁻¹' s) := by
      ext x; simp [← A.act_add, A.act_zero]
    have ht_meas : MeasurableSet[mG.comap (A.act (-g))] (A.act (-g) ⁻¹' s) := ⟨s, hs, rfl⟩
    rw [hs_pre, hind_comp]
    change ∫ x in eMeas ⁻¹' (A.act (-g) ⁻¹' s), h (eMeas x) ∂μ =
      ∫ x in eMeas ⁻¹' (A.act (-g) ⁻¹' s),
        ((Q.parts i).indicator (fun _ => (1 : ℝ))) (eMeas x) ∂μ
    rw [hmp_e.setIntegral_preimage_emb eMeas.measurableEmbedding,
        hmp_e.setIntegral_preimage_emb eMeas.measurableEmbedding]
    exact setIntegral_condExp hmG' (integrable_part_indicator Q i) ht_meas
  have hnml_ae : (fun x => Real.negMulLog
      ((μ[((Q.comap (A.mp g).measurable).parts i).indicator (fun _ => (1 : ℝ)) | mG]) x))
      =ᵐ[μ] (fun x => Real.negMulLog (h (eMeas x))) := by
    filter_upwards [hce_eq] with x hx
    rw [← hx]; rfl
  rw [integral_congr_ae hnml_ae]
  exact hmp_e.integral_comp' (g := fun y => Real.negMulLog (h y))

/-- Measure-preserving invariance of Shannon entropy. -/
private lemma shannonEntropy_comap_act {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : MPAction G X μ) (g : G) (Q : MeasPartition mX) :
    shannonEntropy μ (Q.comap (A.mp g).measurable) = shannonEntropy μ Q := by
  rw [← condEntropy_bot, condEntropy_comap_act ⊥ A g Q bot_le, MeasurableSpace.comap_bot,
      condEntropy_bot]

/-- Translation invariance of `shannonEntropy` along a translated `Finset`. -/
private lemma shannonEntropy_joinAlongList_translate {G X : Type*} [AddCommGroup G] [DecidableEq G]
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (A : MPAction G X μ) (Q : MeasPartition mX) (S : Finset G) (g₀ : G) :
    shannonEntropy μ (joinAlongList A Q (S.image (fun g => g + g₀)).toList) =
      shannonEntropy μ (joinAlongList A Q S.toList) := by
  rw [← shannonEntropy_comap_act A g₀ (joinAlongList A Q S.toList)]
  apply shannonEntropy_congr_sigma
  rw [MeasPartition.sigma_comap, sigma_joinAlongList, sigma_joinAlongList]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have hact_eq : ∀ g : G, A.act g ∘ A.act g₀ = A.act (g + g₀) := by
    intro g; ext x; simp [Function.comp, A.act_add]
  simp_rw [hact_eq]
  apply le_antisymm
  · refine iSup₂_le fun h hh => ?_
    rw [Finset.mem_toList, Finset.mem_image] at hh
    rcases hh with ⟨g, hgS, rfl⟩
    exact le_iSup₂_of_le g (Finset.mem_toList.mpr hgS) le_rfl
  · refine iSup₂_le fun g hgL => ?_
    have hmem : g + g₀ ∈ (S.image (fun x => x + g₀)).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hgL))
    exact le_iSup₂_of_le (g + g₀) hmem le_rfl

private lemma list_sum_map_const {α : Type*} (L : List α) (c : ℝ) :
    (L.map (fun _ => c)).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons _ tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-- Subadditivity of `condEntropy` over `joinAlongList`. -/
private lemma condEntropy_joinAlongList_le {G X : Type*} [AddCommGroup G]
    (mG : MeasurableSpace X) [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (A : MPAction G X μ) (Q : MeasPartition mX) (L : List G) (hmG : mG ≤ mX) :
    condEntropy μ (joinAlongList A Q L) mG ≤
      (L.map (fun g => condEntropy μ (Q.comap (A.mp g).measurable) mG)).sum := by
  induction L with
  | nil =>
    simp [joinAlongList, condEntropy_trivial mG hmG]
  | cons g gs ih =>
    simp only [joinAlongList, List.map_cons, List.sum_cons]
    exact (condEntropy_join_le mG _ _ hmG).trans (add_le_add_right ih _)

/-- Subadditivity of `shannonEntropy` over `joinAlongList` for a `Finset`. -/
private lemma shannonEntropy_joinAlongList_le_card_mul {G X : Type*} [AddCommGroup G]
    [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (A : MPAction G X μ) (Q : MeasPartition mX) (S : Finset G) :
    shannonEntropy μ (joinAlongList A Q S.toList) ≤ (S.card : ℝ) * shannonEntropy μ Q := by
  rw [← condEntropy_bot]
  have hle := condEntropy_joinAlongList_le ⊥ A Q S.toList bot_le
  have hmap : S.toList.map (fun g => condEntropy μ (Q.comap (A.mp g).measurable) ⊥) =
      S.toList.map (fun _ => shannonEntropy μ Q) := by
    refine List.map_congr_left fun g _ => ?_
    rw [condEntropy_bot, shannonEntropy_comap_act]
  rw [hmap, list_sum_map_const, Finset.length_toList] at hle
  exact hle

/-- Upward martingale convergence for conditional entropy of a finite partition `Q`. -/
private lemma tendsto_condEntropy_iSup {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (Q : MeasPartition mX) (ℱ : Filtration ℕ mX) :
    Tendsto (fun k : ℕ => condEntropy μ Q (ℱ k)) atTop
      (𝓝 (condEntropy μ Q (⨆ k : ℕ, ℱ k))) := by
  have hle_sup : (⨆ k : ℕ, ℱ k) ≤ mX := iSup_le fun k => ℱ.le k
  have hk : (fun k : ℕ => condEntropy μ Q (ℱ k)) =
      (fun k : ℕ => ∑ i : Fin Q.n,
        ∫ x, Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | ℱ k]) x) ∂μ) := by
    ext k; exact condEntropy_eq_sum_integral (ℱ k) Q (ℱ.le k)
  rw [hk, condEntropy_eq_sum_integral (⨆ k : ℕ, ℱ k) Q hle_sup]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  let ind := (Q.parts i).indicator (fun _ => (1 : ℝ))
  have hae : ∀ᵐ x ∂μ,
      Tendsto (fun k : ℕ => Real.negMulLog ((μ[ind | ℱ k]) x)) atTop
        (𝓝 (Real.negMulLog ((μ[ind | ⨆ k : ℕ, ℱ k]) x))) := by
    filter_upwards [MeasureTheory.tendsto_ae_condExp (ℱ := ℱ) (μ := μ) ind] with x hx
    exact (Real.continuous_negMulLog.tendsto _).comp hx
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => (integrable_negMulLog_condExp_part (ℱ k) Q (ℱ.le k) i).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun k => ?_) hae
  filter_upwards [condExp_part_indicator_bounds (ℱ k) Q (ℱ.le k) i] with x ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (Real.negMulLog_nonneg h0 h1)]
  exact (Real.negMulLog_le_one_sub_self h0).trans (by linarith)

end EntropyToolkit

/-! ## Section 2. Proof of Lemma 11 (`lem:crs`): Half-space tail containment in Pinsker -/

section Lemma11

/-- Bijection between `((Fin n → ℤ) →+ ZMod 2)` and `(Fin n → ZMod 2)`, used for `ℤ`-rank invariance. -/
private def homZMod2Equiv (n : ℕ) : ((Fin n → ℤ) →+ ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun f c := f (Pi.single c 1)
  invFun g :=
    { toFun := fun v => ∑ c : Fin n, (v c : ZMod 2) * g c
      map_zero' := by simp
      map_add' := fun v w => by
        simp [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib] }
  left_inv f := by
    apply AddMonoidHom.ext
    intro v
    have hv : (∑ c : Fin n, v c • Pi.single c (1 : ℤ)) = v := by
      ext d
      simp [Finset.sum_apply, Pi.single_apply]
    change (∑ c : Fin n, (v c : ZMod 2) * f (Pi.single c 1)) = f v
    have hsum : (∑ c : Fin n, (v c : ZMod 2) * f (Pi.single c 1)) =
        f (∑ c : Fin n, v c • Pi.single c (1 : ℤ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
    rw [hsum, hv]
  right_inv g := by
    ext d
    simp [Pi.single_apply]

/-- Rank invariance of `Fin n → ℤ`: if `(Fin n → ℤ) ≃+ (Fin m → ℤ)`, then `n = m`. -/
private lemma zr_rank_unique {n m : ℕ} (ψ : (Fin n → ℤ) ≃+ (Fin m → ℤ)) : n = m := by
  let eHom : ((Fin m → ℤ) →+ ZMod 2) ≃ ((Fin n → ℤ) →+ ZMod 2) :=
    { toFun := fun f => f.comp ψ.toAddMonoidHom
      invFun := fun f => f.comp ψ.symm.toAddMonoidHom
      left_inv := fun f => by ext v; simp
      right_inv := fun f => by ext v; simp }
  let eFn : (Fin m → ZMod 2) ≃ (Fin n → ZMod 2) :=
    (homZMod2Equiv m).symm.trans (eHom.trans (homZMod2Equiv n))
  have hcard : Fintype.card (Fin m → ZMod 2) = Fintype.card (Fin n → ZMod 2) :=
    Fintype.card_congr eFn
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card] at hcard
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard).symm

/-- Every surjective homomorphism `φ : (Fin r → ℤ) →+ ℤ` (`r ≥ 1`) becomes the last coordinate
after an `AddEquiv` basis change of `ℤ^r`. -/
private lemma exists_addEquiv_surjective_hom {r : ℕ} (hr : 1 ≤ r)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : Function.Surjective φ) :
    ∃ e : (Fin r → ℤ) ≃+ (Fin r → ℤ),
      ∀ v : Fin r → ℤ, φ (e v) = v ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
  obtain ⟨u₀, hφu₀⟩ := hφ 1
  let e₁ : (Fin r → ℤ) ≃+ φ.ker × ℤ :=
    { toFun := fun w =>
        (⟨w - φ w • u₀, by
          rw [AddMonoidHom.mem_ker, map_sub, map_zsmul, hφu₀, smul_eq_mul, mul_one, sub_self]⟩,
         φ w)
      invFun := fun p => p.1.1 + p.2 • u₀
      left_inv := fun w => by simp
      right_inv := fun ⟨⟨k, hk⟩, t⟩ => by
        have hk0 : φ k = 0 := AddMonoidHom.mem_ker.mp hk
        refine Prod.ext (Subtype.ext ?_) ?_
        · dsimp only
          rw [map_add, hk0, zero_add, map_zsmul, hφu₀, smul_eq_mul, mul_one, add_sub_cancel_right]
        · dsimp only
          rw [map_add, hk0, zero_add, map_zsmul, hφu₀, smul_eq_mul, mul_one]
      map_add' := fun v w => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (v + w) - φ (v + w) • u₀ = (v - φ v • u₀) + (w - φ w • u₀)
          rw [map_add, add_zsmul]
          abel
        · exact map_add φ v w }
  let π_ker : (Fin r → ℤ) →ₗ[ℤ] φ.ker :=
    ((AddMonoidHom.fst (φ.ker) ℤ).comp e₁.toAddMonoidHom).toIntLinearMap
  have hπ_surj : Function.Surjective π_ker := by
    rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    have hk0 : φ k = 0 := AddMonoidHom.mem_ker.mp hk
    simp [π_ker, e₁, hk0]
  have hfin_mod : Module.Finite ℤ φ.ker := Module.Finite.of_surjective π_ker hπ_surj
  have hfg_ker : AddGroup.FG φ.ker := Module.Finite.iff_addGroup_fg.mp hfin_mod
  obtain ⟨m, ι, fι, p, hp, exp, ⟨iso_ker⟩⟩ :=
    @AddCommGroup.equiv_free_prod_directSum_zmod φ.ker _ hfg_ker
  let _ : Fintype ι := fι
  have htor_zero : ∀ y : (⨁ i : ι, ZMod (p i ^ exp i)), y = 0 := by
    intro y
    let N : ℕ := ∏ i : ι, p i ^ exp i
    have hN_pos : 0 < N := Finset.prod_pos fun i _ => pow_pos (hp i).pos _
    have hNy : N • y = 0 := by
      ext i
      have hi_apply : (N • y) i = N • (y i) := rfl
      rw [hi_apply, DFinsupp.zero_apply, nsmul_eq_mul]
      have hdvd : p i ^ exp i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hcast : (N : ZMod (p i ^ exp i)) = 0 := (ZMod.natCast_eq_zero_iff N _).mpr hdvd
      rw [hcast, zero_mul]
    let k : φ.ker := iso_ker.symm (0, y)
    have hNk : N • k = 0 := by
      have h1 : iso_ker (N • k) = iso_ker 0 := by
        rw [map_nsmul, iso_ker.apply_symm_apply, Prod.smul_mk, smul_zero, hNy, map_zero]
        rfl
      exact iso_ker.injective h1
    have hk0 : k = 0 := by
      apply Subtype.ext
      ext c
      have hc : N • (k.1 c) = 0 := congr_fun (congr_arg Subtype.val hNk) c
      rw [nsmul_eq_mul] at hc
      rcases mul_eq_zero.mp hc with hNz | hkc
      · exact absurd (Int.natCast_eq_zero.mp hNz) hN_pos.ne'
      · exact hkc
    have hy0 : (0, y) = ((0 : Fin m →₀ ℤ), (0 : ⨁ i : ι, ZMod (p i ^ exp i))) := by
      calc
        (0, y) = iso_ker k := (iso_ker.apply_symm_apply (0, y)).symm
        _ = iso_ker 0 := by rw [hk0]
        _ = (0, 0) := map_zero iso_ker
    exact (Prod.mk.inj hy0).2
  let e_ker : φ.ker ≃+ (Fin m → ℤ) :=
    { toFun := fun k => Finsupp.equivFunOnFinite (iso_ker k).1
      invFun := fun x => iso_ker.symm (Finsupp.equivFunOnFinite.symm x, 0)
      left_inv := fun k => by
        have h2 : (iso_ker k).2 = 0 := htor_zero _
        have hpair : (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite (iso_ker k).1),
            (0 : ⨁ i : ι, ZMod (p i ^ exp i))) = iso_ker k :=
          Prod.ext (by simp) (by simp [h2])
        change iso_ker.symm
          (Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite (iso_ker k).1), 0) = k
        rw [hpair, iso_ker.symm_apply_apply]
      right_inv := fun x => by simp
      map_add' := fun k₁ k₂ => by
        ext j
        simp }
  let e_snoc : (Fin m → ℤ) × ℤ ≃+ (Fin (m + 1) → ℤ) :=
    { toFun := fun q i => if h : i.val < m then q.1 ⟨i.val, h⟩ else q.2
      invFun := fun v =>
        (fun j => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, v ⟨m, Nat.lt_succ_self m⟩)
      left_inv := fun ⟨x, t⟩ => by
        refine Prod.ext ?_ ?_
        · ext j; simp [j.isLt]
        · simp
      right_inv := fun v => by
        ext i
        dsimp only
        by_cases h : i.val < m
        · simp [h]
        · have hi_lt : i.val < m + 1 := i.isLt
          have hi : i = ⟨m, Nat.lt_succ_self m⟩ := by ext; dsimp only; omega
          subst hi
          simp
      map_add' := fun q₁ q₂ => by
        ext i
        change (if h : i.val < m then (q₁ + q₂).1 ⟨i.val, h⟩ else (q₁ + q₂).2) =
          (if h : i.val < m then q₁.1 ⟨i.val, h⟩ else q₁.2) +
            (if h : i.val < m then q₂.1 ⟨i.val, h⟩ else q₂.2)
        split_ifs <;> rfl }
  let ψ : (Fin r → ℤ) ≃+ (Fin (m + 1) → ℤ) :=
    e₁.trans ((e_ker.prodCongr (AddEquiv.refl ℤ)).trans e_snoc)
  have hrm : r = m + 1 := zr_rank_unique ψ
  subst hrm
  refine ⟨ψ.symm, fun v => ?_⟩
  change φ (e₁.symm (e_ker.symm (e_snoc.symm v).1, (e_snoc.symm v).2)) = _
  have he1_inv : ∀ (k : φ.ker) (t : ℤ), φ (e₁.symm (k, t)) = t := by
    intro k t
    change φ (k.1 + t • u₀) = t
    rw [map_add, AddMonoidHom.mem_ker.mp k.2, zero_add, map_zsmul, hφu₀, smul_eq_mul, mul_one]
  rw [he1_inv]
  rfl

/-- Exact cardinality of `folnerBoxZr r N` for `r ≥ 1`: `N * (2 * N + 1) ^ (r - 1)`. -/
private lemma card_folnerBoxZr {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (folnerBoxZr r N).card = N * (2 * N + 1) ^ (r - 1) := by
  unfold folnerBoxZr
  rw [Fintype.card_piFinset]
  let c_last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c_last)]
  have hlast : c_last.val + 1 = r := Nat.sub_add_cancel hr
  have hIco : (Finset.Ico (0 : ℤ) (N : ℤ)).card = N := by simp
  have hIcc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]; omega
  have herase : ∀ c ∈ Finset.univ.erase c_last, c.val + 1 ≠ r := by
    intro c hc hcr
    have hce : c = c_last := by ext; dsimp [c_last]; omega
    exact (Finset.mem_erase.mp hc).1 hce
  have hprod : (∏ x ∈ Finset.univ.erase c_last,
      (if x.val + 1 = r then Finset.Ico (0 : ℤ) (N : ℤ)
       else Finset.Icc (-(N : ℤ)) (N : ℤ)).card) =
      (2 * N + 1) ^ (r - 1) := by
    calc
      _ = ∏ _x ∈ Finset.univ.erase c_last, (2 * N + 1) := by
          refine Finset.prod_congr rfl fun c hc => ?_
          have hne := herase c hc
          simp only [hne, ↓reduceIte, hIcc]
      _ = (2 * N + 1) ^ (Finset.univ.erase c_last).card := Finset.prod_const (2 * N + 1)
      _ = (2 * N + 1) ^ (r - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c_last), Finset.card_univ,
            Fintype.card_fin]
  simp only [hlast, ↓reduceIte, hIco, hprod]

/-- Centered `ℓ^∞`-cube `[-K, K]^r` in `ℤ^r`. -/
private def zrCube (r K : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(K : ℤ)) (K : ℤ))

private lemma mem_zrCube_iff {r K : ℕ} {u : Fin r → ℤ} :
    u ∈ zrCube r K ↔ ∀ c : Fin r, -(K : ℤ) ≤ u c ∧ u c ≤ (K : ℤ) := by
  simp [zrCube, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Every `u : Fin r → ℤ` belongs to `zrCube r (vecInfNorm u)`. -/
private lemma mem_zrCube_vecInfNorm {r : ℕ} (u : Fin r → ℤ) :
    u ∈ zrCube r (vecInfNorm u) := by
  rw [mem_zrCube_iff]
  intro c
  have hle : (u c).natAbs ≤ vecInfNorm u :=
    Finset.le_sup (f := fun d => (u d).natAbs) (Finset.mem_univ c)
  have habs : |u c| ≤ (vecInfNorm u : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hle
  exact abs_le.mp habs

/-- Reverse lexicographic embedding `toRevLex : (Fin r → ℤ) → Lex (Fin r → ℤ)` via `Fin.rev`. -/
private def toRevLex {r : ℕ} (v : Fin r → ℤ) : Lex (Fin r → ℤ) :=
  toLex (fun i : Fin r => v i.rev)

private lemma toRevLex_injective {r : ℕ} : Function.Injective (@toRevLex r) := by
  intro w v h
  ext c
  have hc : (ofLex (toRevLex w)) c.rev = (ofLex (toRevLex v)) c.rev := by rw [h]
  simpa [toRevLex, Fin.rev_rev] using hc

/-- Reverse lexicographic order `<_lex` translation invariance. -/
private lemma toRevLex_add_lt_add_iff {r : ℕ} (w v z : Fin r → ℤ) :
    toRevLex (w + z) < toRevLex (v + z) ↔ toRevLex w < toRevLex v := by
  change Pi.Lex (· < ·) (· < ·) (fun i : Fin r => (w + z) i.rev) (fun i : Fin r => (v + z) i.rev) ↔
    Pi.Lex (· < ·) (· < ·) (fun i : Fin r => w i.rev) (fun i : Fin r => v i.rev)
  simp only [Pi.Lex, Pi.add_apply, add_left_inj, add_lt_add_iff_right]

private lemma toRevLex_lt_iff_sub_lt_zero {r : ℕ} (w v : Fin r → ℤ) :
    toRevLex w < toRevLex v ↔ toRevLex (w - v) < toRevLex 0 := by
  have h := toRevLex_add_lt_add_iff (w - v) 0 v
  rw [sub_add_cancel, zero_add] at h
  exact h

/-- If `u` is negative in the last coordinate (`r ≥ 1`), then `toRevLex u < toRevLex 0`. -/
private lemma toRevLex_lt_zero_of_last_neg {r : ℕ} (hr : 1 ≤ r) {u : Fin r → ℤ}
    (hu : u ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ < 0) :
    toRevLex u < toRevLex 0 := by
  change Pi.Lex (· < ·) (· < ·) (fun i : Fin r => u i.rev) (fun _ : Fin r => (0 : ℤ))
  refine ⟨⟨0, hr⟩, fun j hj => ?_, ?_⟩
  · exact absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero _)
  · have hrev0 : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
      ext; simp [Fin.val_rev]
    simpa [hrev0] using hu

/-- Reverse-lex past `σ`-algebra `Q_lex^- = ⋁_{u <_lex 0} T^{-u} Q`. -/
private def lexMinusSigma {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (Q : MeasPartition mX) : MeasurableSpace X :=
  ⨆ (u : Fin r → ℤ) (_ : toRevLex u < toRevLex 0), Q.sigma.comap (T.act u)

private lemma lexMinusSigma_le {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (Q : MeasPartition mX) :
    lexMinusSigma T Q ≤ mX := by
  refine iSup₂_le fun u _ => ?_
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  exact (T.mp u).measurable (Q.sigma_le _ ht)

/-- Exact `<_lex` chain rule for `condEntropy` over any finite subset `S ⊂ ℤ^r`
(proved by induction on `S.card` peeling off the `<_lex`-maximum element of `S`). -/
private lemma condEntropy_joinAlongList_revLex {X : Type*}
    (mG : MeasurableSpace X) [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (T : ZrAction r X μ) (Q : MeasPartition mX)
    (S : Finset (Fin r → ℤ)) (hmG : mG ≤ mX) :
    condEntropy μ (joinAlongList T Q S.toList) mG =
      ∑ v ∈ S, condEntropy μ Q
        (((⨆ (w ∈ S) (_ : toRevLex w < toRevLex v), Q.sigma.comap (T.act w)) ⊔ mG).comap
          (T.act (-v))) := by
  suffices h_ind : ∀ (n : ℕ) (S : Finset (Fin r → ℤ)), S.card = n →
      condEntropy μ (joinAlongList T Q S.toList) mG =
        ∑ v ∈ S, condEntropy μ Q
          (((⨆ (w ∈ S) (_ : toRevLex w < toRevLex v), Q.sigma.comap (T.act w)) ⊔ mG).comap
            (T.act (-v))) from
    h_ind S.card S rfl
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp [joinAlongList, condEntropy_trivial mG hmG]
  | succ n ih =>
    intro S hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let img : Finset (Lex (Fin r → ℤ)) := S.image toRevLex
    have himg_ne : img.Nonempty := hne.image toRevLex
    let c_max : Lex (Fin r → ℤ) := img.max' himg_ne
    have hc_mem : c_max ∈ img := Finset.max'_mem img himg_ne
    rcases Finset.mem_image.mp hc_mem with ⟨v₀, hv₀S, hv₀_eq⟩
    let S' : Finset (Fin r → ℤ) := S.erase v₀
    have hS'_card : S'.card = n := by
      rw [Finset.card_erase_of_mem hv₀S, hcard]; rfl
    have hv₀_gt : ∀ w ∈ S', toRevLex w < toRevLex v₀ := by
      intro w hwS'
      have hwS : w ∈ S := Finset.mem_of_mem_erase hwS'
      have hw_ne : w ≠ v₀ := Finset.ne_of_mem_erase hwS'
      have hw_le : toRevLex w ≤ toRevLex v₀ := by
        rw [hv₀_eq]
        exact Finset.le_max' img (toRevLex w) (Finset.mem_image_of_mem toRevLex hwS)
      exact lt_of_le_of_ne hw_le (fun h => hw_ne (toRevLex_injective h))
    have hsigma_split : (joinAlongList T Q S.toList).sigma =
        ((Q.comap (T.mp v₀).measurable).join (joinAlongList T Q S'.toList)).sigma := by
      rw [MeasPartition.sigma_join, MeasPartition.sigma_comap,
          sigma_joinAlongList, sigma_joinAlongList]
      apply le_antisymm
      · refine iSup₂_le fun w hwL => ?_
        have hwS : w ∈ S := Finset.mem_toList.mp hwL
        by_cases hwv : w = v₀
        · subst hwv; exact le_sup_left
        · exact le_sup_of_le_right
            (le_iSup₂_of_le w (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hwv, hwS⟩)) le_rfl)
      · refine sup_le (le_iSup₂_of_le v₀ (Finset.mem_toList.mpr hv₀S) le_rfl) ?_
        refine iSup₂_le fun w hwL => ?_
        exact le_iSup₂_of_le w
          (Finset.mem_toList.mpr (Finset.mem_of_mem_erase (Finset.mem_toList.mp hwL))) le_rfl
    have hv₀_not_S' : v₀ ∉ S' := by simp [S']
    rw [condEntropy_congr_sigma mG hsigma_split hmG,
        condEntropy_join mG _ _ hmG, ih S' hS'_card,
        ← Finset.insert_erase hv₀S, Finset.sum_insert hv₀_not_S', add_comm]
    -- Rewrite `insert v₀ (S.erase v₀)` back to `S` inside the inner suprema
    have hins : insert v₀ (S.erase v₀) = S := Finset.insert_erase hv₀S
    simp_rw [hins]
    congr 1
    · -- Head term `v₀`
      have hS'_le : (joinAlongList T Q S'.toList).sigma ⊔ mG ≤ mX :=
        sup_le (joinAlongList T Q S'.toList).sigma_le hmG
      rw [condEntropy_comap_act ((joinAlongList T Q S'.toList).sigma ⊔ mG) T v₀ Q hS'_le]
      congr 3
      rw [sigma_joinAlongList]
      apply le_antisymm
      · refine iSup₂_le fun w hwL => ?_
        have hwS' : w ∈ S' := Finset.mem_toList.mp hwL
        exact le_iSup_of_le w
          (le_iSup_of_le (Finset.mem_of_mem_erase hwS')
            (le_iSup_of_le (hv₀_gt w hwS') le_rfl))
      · refine iSup₂_le fun w hwS => iSup_le fun hlt => ?_
        have hw_ne : w ≠ v₀ := fun h => by subst h; exact lt_irrefl _ hlt
        exact le_iSup₂_of_le w (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hw_ne, hwS⟩)) le_rfl
    · -- Tail terms `u ∈ S'`
      refine Finset.sum_congr rfl fun u huS' => ?_
      congr 3
      apply le_antisymm
      · refine iSup₂_le fun w hwS' => iSup_le fun hlt => ?_
        exact le_iSup_of_le w
          (le_iSup_of_le (Finset.mem_of_mem_erase hwS') (le_iSup_of_le hlt le_rfl))
      · refine iSup₂_le fun w hwS => iSup_le fun hlt => ?_
        have hw_ne : w ≠ v₀ := by
          intro h; subst h
          exact lt_irrefl _ (hlt.trans (hv₀_gt u huS'))
        exact le_iSup_of_le w
          (le_iSup_of_le (Finset.mem_erase.mpr ⟨hw_ne, hwS⟩) (le_iSup_of_le hlt le_rfl))

/-- Equation `(22)` (`eq:lexent`): the Følner box entropy limit exists (without ergodicity)
and equals `H(Q | Q_lex^-)`, so `dynEntropyZr T Q = condEntropy μ Q (lexMinusSigma T Q)`. -/
private lemma tendsto_folner_shannonEntropy_lexMinus {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (T : ZrAction r X μ) (Q : MeasPartition mX) :
    Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T Q (folnerBoxZr r N).toList))
      atTop (𝓝 (condEntropy μ Q (lexMinusSigma T Q))) := by
  let h_lim := condEntropy μ Q (lexMinusSigma T Q)
  have hlower : ∀ N : ℕ, 1 ≤ N →
      h_lim ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T Q (folnerBoxZr r N).toList) := by
    intro N hN
    have hcard_pos : 0 < ((folnerBoxZr r N).card : ℝ) := by
      rw [card_folnerBoxZr hr N]; positivity
    rw [le_inv_mul_iff₀ hcard_pos, ← condEntropy_bot,
        condEntropy_joinAlongList_revLex ⊥ T Q (folnerBoxZr r N) bot_le]
    calc
      ((folnerBoxZr r N).card : ℝ) * h_lim
        = ∑ _v ∈ folnerBoxZr r N, h_lim := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ folnerBoxZr r N, condEntropy μ Q
            (((⨆ (w ∈ folnerBoxZr r N) (_ : toRevLex w < toRevLex v),
              Q.sigma.comap (T.act w)) ⊔ ⊥).comap (T.act (-v))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          refine condEntropy_anti Q ?_ (lexMinusSigma_le T Q)
          rw [sup_bot_eq]
          simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          refine iSup₂_le fun w _ => iSup_le fun hwv => ?_
          have hact : T.act w ∘ T.act (-v) = T.act (w - v) := by
            ext x; simp [Function.comp, sub_eq_add_neg, T.act_add]
          rw [hact]
          have hsub : toRevLex (w - v) < toRevLex 0 := (toRevLex_lt_iff_sub_lt_zero w v).mp hwv
          exact le_iSup₂_of_le (w - v) hsub le_rfl
  let ℱ_lex : Filtration ℕ mX :=
    { seq := fun K =>
        ⨆ (u ∈ zrCube r K) (_ : toRevLex u < toRevLex 0), Q.sigma.comap (T.act u)
      mono' := fun K₁ K₂ h12 => by
        refine iSup₂_le fun u hu1 => iSup_le fun hlt => ?_
        have hu2 : u ∈ zrCube r K₂ := by
          rw [mem_zrCube_iff] at hu1 ⊢
          intro c
          have hK12 : (K₁ : ℤ) ≤ (K₂ : ℤ) := Nat.cast_le.mpr h12
          exact ⟨by linarith [(hu1 c).1], by linarith [(hu1 c).2]⟩
        exact le_iSup_of_le u (le_iSup_of_le hu2 (le_iSup_of_le hlt le_rfl))
      le' := fun K => by
        refine iSup₂_le fun u _ => iSup_le fun _ => ?_
        intro s hs; rcases hs with ⟨t, ht, rfl⟩
        exact (T.mp u).measurable (Q.sigma_le _ ht) }
  have hℱ_sup : (⨆ K : ℕ, ℱ_lex K) = lexMinusSigma T Q := by
    apply le_antisymm
    · refine iSup_le fun K => iSup₂_le fun u _ => iSup_le fun hlt => ?_
      exact le_iSup₂_of_le u hlt le_rfl
    · refine iSup₂_le fun u hlt => ?_
      exact le_iSup_of_le (vecInfNorm u)
        (le_iSup_of_le u (le_iSup_of_le (mem_zrCube_vecInfNorm u) (le_iSup_of_le hlt le_rfl)))
  have hℱ_tendsto : Tendsto (fun K : ℕ => condEntropy μ Q (ℱ_lex K)) atTop (𝓝 h_lim) := by
    dsimp only [h_lim]
    rw [← hℱ_sup]
    exact tendsto_condEntropy_iSup Q ℱ_lex
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [Metric.tendsto_atTop] at hℱ_tendsto
  obtain ⟨K, hK⟩ := hℱ_tendsto (ε / 2) hε2
  have hK_lt : condEntropy μ Q (ℱ_lex K) < h_lim + ε / 2 := by
    have hd := hK K le_rfl
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  let B_int (N : ℕ) : Finset (Fin r → ℤ) :=
    Fintype.piFinset (fun c : Fin r =>
      if c.val + 1 = r then Finset.Ico (K : ℤ) ((N : ℤ) - (K : ℤ))
      else Finset.Icc (-((N : ℤ) - (K : ℤ))) ((N : ℤ) - (K : ℤ)))
  have hB_sub : ∀ N : ℕ, 2 * K < N → B_int N ⊆ folnerBoxZr r N := by
    intro N _ v hv
    simp only [B_int, folnerBoxZr, Fintype.mem_piFinset] at hv ⊢
    intro c
    specialize hv c
    by_cases hc : c.val + 1 = r
    · simp only [hc, ↓reduceIte, Finset.mem_Ico] at hv ⊢; omega
    · simp only [hc, ↓reduceIte, Finset.mem_Icc] at hv ⊢; omega
  have hB_card : ∀ N : ℕ, 2 * K < N →
      (B_int N).card = (N - 2 * K) * (2 * (N - K) + 1) ^ (r - 1) := by
    intro N _
    dsimp only [B_int]
    rw [Fintype.card_piFinset]
    let c_last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c_last)]
    have hlast : c_last.val + 1 = r := Nat.sub_add_cancel hr
    have hIco : (Finset.Ico (K : ℤ) ((N : ℤ) - (K : ℤ))).card = N - 2 * K := by
      rw [Int.card_Ico]; omega
    have hIcc : (Finset.Icc (-((N : ℤ) - (K : ℤ))) ((N : ℤ) - (K : ℤ))).card =
        2 * (N - K) + 1 := by
      rw [Int.card_Icc]; omega
    have herase : ∀ c ∈ Finset.univ.erase c_last, c.val + 1 ≠ r := by
      intro c hc hcr
      have hce : c = c_last := by ext; dsimp [c_last]; omega
      exact (Finset.mem_erase.mp hc).1 hce
    simp only [hlast, ↓reduceIte, hIco]
    congr 1
    calc
      _ = ∏ _x ∈ Finset.univ.erase c_last, (2 * (N - K) + 1) := by
          refine Finset.prod_congr rfl fun c hc => ?_
          have hne := herase c hc
          simp only [hne, ↓reduceIte, hIcc]
      _ = (2 * (N - K) + 1) ^ (Finset.univ.erase c_last).card := Finset.prod_const _
      _ = (2 * (N - K) + 1) ^ (r - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ c_last), Finset.card_univ,
            Fintype.card_fin]
  have hupper_NK : ∀ N : ℕ, 2 * K < N →
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T Q (folnerBoxZr r N).toList) ≤
      condEntropy μ Q (ℱ_lex K) +
        (1 - ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) * shannonEntropy μ Q := by
    intro N hNK
    have hN_pos_nat : 0 < N := by omega
    have hcard_pos : 0 < ((folnerBoxZr r N).card : ℝ) := by
      rw [card_folnerBoxZr hr N]; positivity
    rw [← condEntropy_bot,
        condEntropy_joinAlongList_revLex ⊥ T Q (folnerBoxZr r N) bot_le]
    let term (v : Fin r → ℤ) : ℝ :=
      condEntropy μ Q
        (((⨆ (w ∈ folnerBoxZr r N) (_ : toRevLex w < toRevLex v),
          Q.sigma.comap (T.act w)) ⊔ ⊥).comap (T.act (-v)))
    have hterm_le_mX : ∀ v : Fin r → ℤ,
        (((⨆ (w ∈ folnerBoxZr r N) (_ : toRevLex w < toRevLex v),
          Q.sigma.comap (T.act w)) ⊔ ⊥).comap (T.act (-v))) ≤ mX := by
      intro v
      refine comap_act_le_mX _ T (-v) (sup_le ?_ bot_le)
      exact iSup₂_le fun w _ => iSup_le fun _ => comap_act_le_mX Q.sigma T w Q.sigma_le
    have hterm_int : ∀ v ∈ B_int N, term v ≤ condEntropy μ Q (ℱ_lex K) := by
      intro v hv
      refine condEntropy_anti Q ?_ (hterm_le_mX v)
      rw [sup_bot_eq]
      simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun u hu_cube => iSup_le fun hu_lt => ?_
      have hvpu : v + u ∈ folnerBoxZr r N := by
        rw [mem_zrCube_iff] at hu_cube
        simp only [B_int, folnerBoxZr, Fintype.mem_piFinset] at hv ⊢
        intro c
        specialize hv c
        specialize hu_cube c
        by_cases hc : c.val + 1 = r
        · simp only [hc, ↓reduceIte, Finset.mem_Ico, Pi.add_apply] at hv ⊢; omega
        · simp only [hc, ↓reduceIte, Finset.mem_Icc, Pi.add_apply] at hv ⊢; omega
      have hlt_vu : toRevLex (v + u) < toRevLex v := by
        rw [toRevLex_lt_iff_sub_lt_zero]
        simpa using hu_lt
      have hact : T.act (v + u) ∘ T.act (-v) = T.act u := by
        ext x; simp [Function.comp, ← T.act_add]
      refine le_iSup_of_le (v + u) (le_iSup_of_le hvpu (le_iSup_of_le hlt_vu ?_))
      rw [hact]
    have hterm_all : ∀ v ∈ folnerBoxZr r N, term v ≤ shannonEntropy μ Q :=
      fun v _ => condEntropy_le_shannonEntropy _ Q (hterm_le_mX v)
    have hsum_split : (∑ v ∈ folnerBoxZr r N, term v) =
        (∑ v ∈ B_int N, term v) + ∑ v ∈ folnerBoxZr r N \ B_int N, term v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (hB_sub N hNK)]
    have hsum_le : (∑ v ∈ folnerBoxZr r N, term v) ≤
        ((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (ℱ_lex K) +
          (((folnerBoxZr r N).card : ℝ) - ((B_int N).card : ℝ)) * shannonEntropy μ Q := by
      rw [hsum_split]
      have h1 : (∑ v ∈ B_int N, term v) ≤ ((B_int N).card : ℝ) * condEntropy μ Q (ℱ_lex K) := by
        calc
          _ ≤ ∑ _v ∈ B_int N, condEntropy μ Q (ℱ_lex K) := Finset.sum_le_sum hterm_int
          _ = ((B_int N).card : ℝ) * condEntropy μ Q (ℱ_lex K) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : (∑ v ∈ folnerBoxZr r N \ B_int N, term v) ≤
          (((folnerBoxZr r N).card : ℝ) - ((B_int N).card : ℝ)) * shannonEntropy μ Q := by
        calc
          _ ≤ ∑ _v ∈ folnerBoxZr r N \ B_int N, shannonEntropy μ Q :=
              Finset.sum_le_sum fun v hv => hterm_all v (Finset.sdiff_subset hv)
          _ = (((folnerBoxZr r N \ B_int N).card : ℕ) : ℝ) * shannonEntropy μ Q := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = (((folnerBoxZr r N).card : ℝ) - ((B_int N).card : ℝ)) * shannonEntropy μ Q := by
              rw [Finset.card_sdiff_of_subset (hB_sub N hNK),
                  Nat.cast_sub (Finset.card_le_card (hB_sub N hNK))]
      have hcard_le : ((B_int N).card : ℝ) ≤ ((folnerBoxZr r N).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (hB_sub N hNK))
      have hce_nn : 0 ≤ condEntropy μ Q (ℱ_lex K) := condEntropy_nonneg (ℱ_lex K) Q (ℱ_lex.le K)
      nlinarith
    calc
      ((folnerBoxZr r N).card : ℝ)⁻¹ * (∑ v ∈ folnerBoxZr r N, term v)
        ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
            (((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (ℱ_lex K) +
              (((folnerBoxZr r N).card : ℝ) - ((B_int N).card : ℝ)) * shannonEntropy μ Q) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = condEntropy μ Q (ℱ_lex K) +
            (1 - ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) * shannonEntropy μ Q := by
          field_simp [hcard_pos.ne']
  have h2N_atTop : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hratio_tendsto :
      Tendsto (fun N : ℕ =>
        (1 - ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) * shannonEntropy μ Q)
      atTop (𝓝 0) := by
    have hf1 : Tendsto (fun N : ℕ => 1 - (2 * (K : ℝ)) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hf2 : Tendsto (fun N : ℕ =>
        1 - (2 * (K : ℝ)) / (2 * (N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h2N_atTop)
    rw [sub_zero] at hf1 hf2
    have hprod : Tendsto (fun N : ℕ =>
        (1 - (2 * (K : ℝ)) / (N : ℝ)) *
          (1 - (2 * (K : ℝ)) / (2 * (N : ℝ) + 1)) ^ (r - 1))
        atTop (𝓝 (1 * 1 ^ (r - 1))) :=
      hf1.mul (hf2.pow (r - 1))
    simp only [one_pow, mul_one] at hprod
    have hrat : Tendsto (fun N : ℕ =>
        ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) atTop (𝓝 1) := by
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (2 * K)] with N hNK
      have hN_pos_nat : 0 < N := by omega
      rw [hB_card N hNK, card_folnerBoxZr hr N]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      have hNK_le : K ≤ N := by omega
      have h2NK_le : 2 * K ≤ N := by omega
      push_cast [Nat.cast_sub hNK_le, Nat.cast_sub h2NK_le]
      rw [mul_div_mul_comm, ← div_pow]
      congr 1
      · field_simp [hN_pos.ne']
      · congr 1
        field_simp [h2N_pos.ne']
        ring
    have hsub0 : Tendsto (fun N : ℕ =>
        1 - ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hrat
    rw [sub_self] at hsub0
    simpa using hsub0.mul_const (shannonEntropy μ Q)
  rw [Metric.tendsto_atTop] at hratio_tendsto
  obtain ⟨N₁, hN₁⟩ := hratio_tendsto (ε / 2) hε2
  refine ⟨max (2 * K + 1) N₁, fun N hN => ?_⟩
  have hNK : 2 * K < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_ge : N₁ ≤ N := le_of_max_le_right hN
  have hrem_lt : (1 - ((B_int N).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) *
      shannonEntropy μ Q < ε / 2 := by
    have hd := hN₁ N hN_ge
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hlo := hlower N hN1
  have hhi := hupper_NK N hNK
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Corollary of `(22)`: `dynEntropyZr T Q = condEntropy μ Q (lexMinusSigma T Q)`. -/
private lemma dynEntropyZr_eq_lexMinus {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (T : ZrAction r X μ) (Q : MeasPartition mX) :
    dynEntropyZr T Q = condEntropy μ Q (lexMinusSigma T Q) :=
  (tendsto_folner_shannonEntropy_lexMinus hr T Q).liminf_eq

/-- Reparameterizing a `ℤ^r`-action by an `AddEquiv` `e : (Fin r → ℤ) ≃+ (Fin r → ℤ)`. -/
private def reparamZrAction {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ)) : ZrAction r X μ where
  act v x := T.act (e v) x
  act_zero x := by simp [T.act_zero]
  act_add v w x := by simp [map_add, T.act_add]
  mp v := T.mp (e v)

/-- Zero dynamical entropy is preserved from `reparamZrAction T e` back to `T`
(via single-translate box covering `B_N ⊆ e(s_N) + e(B_{2*K*N + 1})`). -/
private lemma dynEntropyZr_eq_zero_of_reparam {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (T : ZrAction r X μ) (e : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (R : MeasPartition mX) (h0 : dynEntropyZr (reparamZrAction T e) R = 0) :
    dynEntropyZr T R = 0 := by
  let T' := reparamZrAction T e
  have htend' : Tendsto (fun M : ℕ =>
      ((folnerBoxZr r M).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T' R (folnerBoxZr r M).toList))
      atTop (𝓝 0) := by
    have ht := tendsto_folner_shannonEntropy_lexMinus hr T' R
    rwa [← dynEntropyZr_eq_lexMinus hr T' R, h0] at ht
  let K : ℕ := 1 + ∑ c : Fin r, vecInfNorm (e.symm (Pi.single c 1))
  have hK_pos : 1 ≤ K := Nat.le_add_right 1 _
  let c_last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  have hcover : ∀ (N : ℕ), 1 ≤ N →
      shannonEntropy μ (joinAlongList T R (folnerBoxZr r N).toList) ≤
        shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList) := by
    intro N _
    let M : ℕ := 2 * K * N + 1
    let s_N : Fin r → ℤ := -(((K * N : ℕ) : ℤ) • Pi.single c_last (1 : ℤ))
    rw [← shannonEntropy_joinAlongList_translate T' R (folnerBoxZr r M) s_N]
    apply shannonEntropy_mono_sigma
    rw [sigma_joinAlongList, sigma_joinAlongList]
    refine iSup₂_le fun u huL => ?_
    have hu : u ∈ folnerBoxZr r N := Finset.mem_toList.mp huL
    have he_bdd : ∀ d : Fin r, -((K * N : ℕ) : ℤ) ≤ e.symm u d ∧
        e.symm u d ≤ ((K * N : ℕ) : ℤ) := by
      intro d
      have hu_sum : u = ∑ c : Fin r, u c • Pi.single c (1 : ℤ) := by
        ext c'; simp [Finset.sum_apply, Pi.single_apply]
      have heu : e.symm u d = ∑ c : Fin r, u c * e.symm (Pi.single c 1) d := by
        conv_lhs => rw [hu_sum]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_zsmul]
        rfl
      have huc_abs : ∀ c : Fin r, |u c| ≤ (N : ℤ) := by
        intro c
        simp only [folnerBoxZr, Fintype.mem_piFinset] at hu
        specialize hu c
        by_cases hc : c.val + 1 = r
        · simp only [hc, ↓reduceIte, Finset.mem_Ico] at hu
          rw [abs_le]; omega
        · simp only [hc, ↓reduceIte, Finset.mem_Icc] at hu
          exact abs_le.mpr hu
      have habs_le : |e.symm u d| ≤ ((K * N : ℕ) : ℤ) := by
        rw [heu]
        calc
          |∑ c : Fin r, u c * e.symm (Pi.single c 1) d|
            ≤ ∑ c : Fin r, |u c * e.symm (Pi.single c 1) d| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin r, |u c| * |e.symm (Pi.single c 1) d| := by
              refine Finset.sum_congr rfl fun c _ => abs_mul _ _
          _ ≤ ∑ c : Fin r, (N : ℤ) * (vecInfNorm (e.symm (Pi.single c 1)) : ℤ) := by
              refine Finset.sum_le_sum fun c _ => ?_
              refine mul_le_mul (huc_abs c) ?_ (abs_nonneg _) (by positivity)
              have hle_sup : (e.symm (Pi.single c 1) d).natAbs ≤
                  vecInfNorm (e.symm (Pi.single c 1)) :=
                Finset.le_sup (f := fun d' => (e.symm (Pi.single c 1) d').natAbs)
                  (Finset.mem_univ d)
              rw [← Int.natCast_natAbs]
              exact Int.ofNat_le.mpr hle_sup
          _ = (N : ℤ) * ∑ c : Fin r, (vecInfNorm (e.symm (Pi.single c 1)) : ℤ) := by
              rw [← Finset.mul_sum]
          _ ≤ ((K * N : ℕ) : ℤ) := by
              push_cast [K]
              nlinarith
      exact abs_le.mp habs_le
    let w : Fin r → ℤ := e.symm u - s_N
    have hw_mem : w ∈ folnerBoxZr r M := by
      simp only [folnerBoxZr, Fintype.mem_piFinset]
      intro d
      rcases he_bdd d with ⟨hd_lo, hd_hi⟩
      by_cases hd : d.val + 1 = r
      · have hdc : d = c_last := by ext; dsimp [c_last]; omega
        subst hdc
        have hwc : w c_last = e.symm u c_last + ((K * N : ℕ) : ℤ) := by
          simp [w, s_N]
        simp only [hd, ↓reduceIte, Finset.mem_Ico, hwc]
        have hM_eq : (M : ℤ) = 2 * ((K * N : ℕ) : ℤ) + 1 := by
          dsimp [M]; ring
        rw [hM_eq]
        exact ⟨by linarith, by linarith⟩
      · have hdc : d ≠ c_last := by
          intro h; apply hd; rw [h]; exact Nat.sub_add_cancel hr
        have hwd : w d = e.symm u d := by
          simp [w, s_N, Pi.single_eq_of_ne hdc]
        simp only [hd, ↓reduceIte, Finset.mem_Icc, hwd]
        have hM_eq : (M : ℤ) = 2 * ((K * N : ℕ) : ℤ) + 1 := by
          dsimp [M]; ring
        have hKN_nn : (0 : ℤ) ≤ ((K * N : ℕ) : ℤ) := Nat.cast_nonneg _
        rw [hM_eq]
        exact ⟨by linarith, by linarith⟩
    have hws_mem : w + s_N ∈ ((folnerBoxZr r M).image (fun g => g + s_N)).toList :=
      Finset.mem_toList.mpr (Finset.mem_image_of_mem _ hw_mem)
    have hact_eq : T'.act (w + s_N) = T.act u := by
      dsimp only [T', reparamZrAction, w]
      rw [sub_add_cancel, e.apply_symm_apply]
    refine le_iSup₂_of_le (w + s_N) hws_mem ?_
    rw [hact_eq]
  have hcard_ratio : ∀ (N : ℕ), 1 ≤ N →
      ((folnerBoxZr r (2 * K * N + 1)).card : ℝ) ≤
        ((7 * K : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ) := by
    intro N hN
    exact_mod_cast (show (folnerBoxZr r (2 * K * N + 1)).card ≤
        (7 * K) ^ r * (folnerBoxZr r N).card by
      rw [card_folnerBoxZr hr (2 * K * N + 1), card_folnerBoxZr hr N]
      have h1 : 2 * K * N + 1 ≤ 7 * K * N := by nlinarith
      have h2 : 2 * (2 * K * N + 1) + 1 ≤ 7 * K * N := by nlinarith
      have h3 : N ≤ 2 * N + 1 := by omega
      have hpow_hi : (2 * (2 * K * N + 1) + 1) ^ (r - 1) ≤ (7 * K * N) ^ (r - 1) :=
        Nat.pow_le_pow_left h2 (r - 1)
      have hpow_lo : N ^ (r - 1) ≤ (2 * N + 1) ^ (r - 1) :=
        Nat.pow_le_pow_left h3 (r - 1)
      calc
        (2 * K * N + 1) * (2 * (2 * K * N + 1) + 1) ^ (r - 1)
          ≤ (7 * K * N) * (7 * K * N) ^ (r - 1) := Nat.mul_le_mul h1 hpow_hi
        _ = (7 * K * N) ^ (1 + (r - 1)) := by rw [pow_add, pow_one]
        _ = (7 * K * N) ^ r := by rw [Nat.add_sub_of_le hr]
        _ = (7 * K) ^ r * N ^ r := Nat.mul_pow (7 * K) N r
        _ = (7 * K) ^ r * (N * N ^ (r - 1)) := by
            congr 1; conv_lhs => rw [← Nat.add_sub_of_le hr, pow_add, pow_one]
        _ ≤ (7 * K) ^ r * (N * (2 * N + 1) ^ (r - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left N hpow_lo))
  have hsubseq : Tendsto (fun N : ℕ =>
      ((folnerBoxZr r (2 * K * N + 1)).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList))
      atTop (𝓝 0) := by
    refine htend'.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun N hN => ?_⟩
    nlinarith
  have htend0 : Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T R (folnerBoxZr r N).toList))
      atTop (𝓝 0) := by
    have hupper_tend : Tendsto (fun N : ℕ =>
        ((7 * K : ℝ) ^ r) *
          (((folnerBoxZr r (2 * K * N + 1)).card : ℝ)⁻¹ *
            shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList)))
        atTop (𝓝 0) := by
      simpa using hsubseq.const_mul ((7 * K : ℝ) ^ r)
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun N =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg _))
      ?_ hupper_tend
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hBN_pos : (0 : ℝ) < ((folnerBoxZr r N).card : ℝ) := by
      rw [card_folnerBoxZr hr N]; positivity
    have hBM_pos : (0 : ℝ) < ((folnerBoxZr r (2 * K * N + 1)).card : ℝ) := by
      rw [card_folnerBoxZr hr (2 * K * N + 1)]; positivity
    have hcov := hcover N hN
    have hrat := hcard_ratio N hN
    have hH_nn : 0 ≤ shannonEntropy μ
        (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList) := shannonEntropy_nonneg _
    calc
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList T R (folnerBoxZr r N).toList)
        ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
            shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList) :=
          mul_le_mul_of_nonneg_left hcov (inv_nonneg.mpr hBN_pos.le)
      _ = (((folnerBoxZr r (2 * K * N + 1)).card : ℝ) / ((folnerBoxZr r N).card : ℝ)) *
            (((folnerBoxZr r (2 * K * N + 1)).card : ℝ)⁻¹ *
              shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList)) := by
          field_simp [hBN_pos.ne', hBM_pos.ne']
      _ ≤ ((7 * K : ℝ) ^ r) *
            (((folnerBoxZr r (2 * K * N + 1)).card : ℝ)⁻¹ *
              shannonEntropy μ (joinAlongList T' R (folnerBoxZr r (2 * K * N + 1)).toList)) := by
          gcongr
          exact (div_le_iff₀ hBN_pos).mpr hrat
  exact htend0.liminf_eq

/-- Binary partition `{s, sᶜ}` generated by a measurable set `s`. -/
private def binaryPartition {X : Type*} {mX : MeasurableSpace X}
    (s : Set X) (hs : MeasurableSet[mX] s) : MeasPartition mX where
  n := 2
  parts i := if i.val = 0 then s else sᶜ
  meas i := by
    by_cases h : i.val = 0 <;> simp [h, hs, hs.compl]
  disj i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [disjoint_compl_right]
    · simp [disjoint_compl_left]
    · exact absurd rfl hij
  cover := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ s
    · exact ⟨⟨0, by decide⟩, by simp [hx]⟩
    · exact ⟨⟨1, by decide⟩, by simp [hx]⟩

private lemma binaryPartition_sigma_le {X : Type*} {mX : MeasurableSpace X}
    {s : Set X} (hs : MeasurableSet[mX] s) {mH : MeasurableSpace X}
    (hsmH : MeasurableSet[mH] s) :
    (binaryPartition s hs).sigma ≤ mH := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨i, rfl⟩
  dsimp only [binaryPartition]
  by_cases h : i.val = 0
  · simp [h, hsmH]
  · simp [h, @MeasurableSet.compl X _ mH hsmH]

private lemma measurableSet_binaryPartition_sigma {X : Type*} {mX : MeasurableSpace X}
    (s : Set X) (hs : MeasurableSet[mX] s) :
    MeasurableSet[(binaryPartition s hs).sigma] s := by
  let i0 : Fin (binaryPartition s hs).n := ⟨0, by simp [binaryPartition]⟩
  have h0 := (binaryPartition s hs).measurableSet_sigma_part i0
  simpa [binaryPartition, i0] using h0

end Lemma11

/-- Lemma 11 (`lem:crs`): Self-contained non-ergodic half-space tail containment.
For any measure-preserving `ℤ^r`-action (`r ≥ 1`), any surjective homomorphism `φ : ℤ^r →+ ℤ`,
and any finite measurable partition `Q`, the half-space tail `T_φ(Q)` lies inside `Π_{ℤ^r}(X)`. -/
theorem lemma_11_halfspace_tail_pinsker
    {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : Function.Surjective φ)
    (Q : MeasPartition mX) :
    halfSpaceTail T φ Q ≤ pinskerZr T := by
  obtain ⟨e, he⟩ := exists_addEquiv_surjective_hom hr φ hφ
  let T' : ZrAction r X μ := reparamZrAction T e
  let c_last : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  let φ' : (Fin r → ℤ) →+ ℤ := φ.comp e.toAddMonoidHom
  have hφ'_eval : ∀ v : Fin r → ℤ, φ' v = v c_last := he
  have htail_eq : halfSpaceTail T φ Q = halfSpaceTail T' φ' Q := by
    unfold halfSpaceTail
    refine iInf_congr fun m => ?_
    unfold halfSpaceSigma
    apply le_antisymm
    · refine iSup₂_le fun u hu => ?_
      have hv : φ' (e.symm u) ≤ m := by simpa [φ'] using hu
      refine le_iSup₂_of_le (e.symm u) hv ?_
      simp [T', reparamZrAction]
    · refine iSup₂_le fun v hv => ?_
      have hu : φ (e v) ≤ m := hv
      exact le_iSup₂_of_le (e v) hu le_rfl
  rw [htail_eq]
  intro A hA_tail
  have htail_le_mX : halfSpaceTail T' φ' Q ≤ mX := by
    refine iInf_le_of_le 0 ?_
    refine iSup₂_le fun v _ => ?_
    intro s hs; rcases hs with ⟨t, ht, rfl⟩
    exact (T'.mp v).measurable (Q.sigma_le _ ht)
  have hA_mX : MeasurableSet[mX] A := htail_le_mX A hA_tail
  let R : MeasPartition mX := binaryPartition A hA_mX
  have hR_tail : R.sigma ≤ halfSpaceTail T' φ' Q := binaryPartition_sigma_le hA_mX hA_tail
  suffices hR_ent' : dynEntropyZr T' R = 0 by
    have hR_ent : dynEntropyZr T R = 0 := dynEntropyZr_eq_zero_of_reparam hr T e R hR_ent'
    have hle_pinsker : R.sigma ≤ pinskerZr T := le_iSup₂_of_le R hR_ent le_rfl
    exact hle_pinsker A (measurableSet_binaryPartition_sigma A hA_mX)
  have hH_le_mX : ∀ m : ℤ, halfSpaceSigma T' φ' Q m ≤ mX := by
    intro m
    refine iSup₂_le fun v _ => ?_
    intro s hs; rcases hs with ⟨t, ht, rfl⟩
    exact (T'.mp v).measurable (Q.sigma_le _ ht)
  have h_crs1 : ∀ N : ℕ, 1 ≤ N →
      shannonEntropy μ (joinAlongList T' R (folnerBoxZr r N).toList) +
        condEntropy μ (joinAlongList T' Q (folnerBoxZr r N).toList)
          (halfSpaceSigma T' φ' Q (-1)) ≤
      shannonEntropy μ ((joinAlongList T' Q (folnerBoxZr r N).toList).join
        (joinAlongList T' R (folnerBoxZr r N).toList)) := by
    intro N _
    have hRBN_le : (joinAlongList T' R (folnerBoxZr r N).toList).sigma ≤
        halfSpaceSigma T' φ' Q (-1) := by
      rw [sigma_joinAlongList]
      refine iSup₂_le fun v hvL => ?_
      have hv : v ∈ folnerBoxZr r N := Finset.mem_toList.mp hvL
      have hvc : v c_last < (N : ℤ) := by
        simp only [folnerBoxZr, Fintype.mem_piFinset] at hv
        specialize hv c_last
        have hcl : c_last.val + 1 = r := Nat.sub_add_cancel hr
        simp only [hcl, ↓reduceIte, Finset.mem_Ico] at hv
        exact hv.2
      have hR_mN : R.sigma ≤ halfSpaceSigma T' φ' Q (-(N : ℤ)) :=
        hR_tail.trans (iInf_le _ (-(N : ℤ)))
      calc
        R.sigma.comap (T'.act v)
          ≤ (halfSpaceSigma T' φ' Q (-(N : ℤ))).comap (T'.act v) :=
            MeasurableSpace.comap_mono hR_mN
        _ ≤ halfSpaceSigma T' φ' Q (-1) := by
            unfold halfSpaceSigma
            simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
            refine iSup₂_le fun u hu => ?_
            have huv : φ' (u + v) ≤ -1 := by
              rw [map_add, hφ'_eval v]
              omega
            have hact : T'.act u ∘ T'.act v = T'.act (u + v) := by
              ext x; simp [Function.comp, T'.act_add]
            rw [hact]
            exact le_iSup₂_of_le (u + v) huv le_rfl
    rw [shannonEntropy_join]
    gcongr
    exact condEntropy_anti _ hRBN_le (hH_le_mX (-1))
  have h_crs2 : ∀ N : ℕ,
      ((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (lexMinusSigma T' Q) ≤
        condEntropy μ (joinAlongList T' Q (folnerBoxZr r N).toList)
          (halfSpaceSigma T' φ' Q (-1)) := by
    intro N
    rw [condEntropy_joinAlongList_revLex (halfSpaceSigma T' φ' Q (-1)) T' Q
      (folnerBoxZr r N) (hH_le_mX (-1))]
    calc
      ((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (lexMinusSigma T' Q)
        = ∑ _v ∈ folnerBoxZr r N, condEntropy μ Q (lexMinusSigma T' Q) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ folnerBoxZr r N, condEntropy μ Q
            (((⨆ (w ∈ folnerBoxZr r N) (_ : toRevLex w < toRevLex v),
              Q.sigma.comap (T'.act w)) ⊔ halfSpaceSigma T' φ' Q (-1)).comap (T'.act (-v))) := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine condEntropy_anti Q ?_ (lexMinusSigma_le T' Q)
          rw [MeasurableSpace.comap_sup]
          refine sup_le ?_ ?_
          · simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
            refine iSup₂_le fun w _ => iSup_le fun hwv => ?_
            have hact : T'.act w ∘ T'.act (-v) = T'.act (w - v) := by
              ext x; simp [Function.comp, sub_eq_add_neg, T'.act_add]
            rw [hact]
            exact le_iSup₂_of_le (w - v) ((toRevLex_lt_iff_sub_lt_zero w v).mp hwv) le_rfl
          · unfold halfSpaceSigma
            simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
            refine iSup₂_le fun u hu => ?_
            have hv0 : 0 ≤ v c_last := by
              simp only [folnerBoxZr, Fintype.mem_piFinset] at hv
              specialize hv c_last
              have hcl : c_last.val + 1 = r := Nat.sub_add_cancel hr
              simp only [hcl, ↓reduceIte, Finset.mem_Ico] at hv
              exact hv.1
            have hu_neg : (u - v) c_last < 0 := by
              have huc : u c_last ≤ -1 := by rwa [← hφ'_eval u]
              simp only [Pi.sub_apply]
              omega
            have hact : T'.act u ∘ T'.act (-v) = T'.act (u - v) := by
              ext x; simp [Function.comp, sub_eq_add_neg, T'.act_add]
            rw [hact]
            exact le_iSup₂_of_le (u - v) (toRevLex_lt_zero_of_last_neg hr hu_neg) le_rfl
  let R'_part (K : ℕ) : MeasPartition mX := joinAlongList T' Q (zrCube r K).toList
  let ℱ_full : Filtration ℕ mX :=
    { seq := fun K => (R'_part K).sigma
      mono' := fun K₁ K₂ h12 => by
        simp_rw [R'_part, sigma_joinAlongList, Finset.mem_toList]
        refine iSup₂_le fun u hu1 => ?_
        have hu2 : u ∈ zrCube r K₂ := by
          rw [mem_zrCube_iff] at hu1 ⊢
          intro c
          have hK12 : (K₁ : ℤ) ≤ (K₂ : ℤ) := Nat.cast_le.mpr h12
          exact ⟨by linarith [(hu1 c).1], by linarith [(hu1 c).2]⟩
        exact le_iSup₂_of_le u hu2 le_rfl
      le' := fun K => (R'_part K).sigma_le }
  have hR_le_sup : R.sigma ≤ ⨆ K : ℕ, ℱ_full K := by
    calc
      R.sigma ≤ halfSpaceTail T' φ' Q := hR_tail
      _ ≤ halfSpaceSigma T' φ' Q 0 := iInf_le _ 0
      _ ≤ ⨆ K : ℕ, ℱ_full K := by
          unfold halfSpaceSigma
          refine iSup₂_le fun u _ => ?_
          refine le_iSup_of_le (vecInfNorm u) ?_
          dsimp only [ℱ_full, R'_part]
          rw [sigma_joinAlongList]
          exact le_iSup₂_of_le u (Finset.mem_toList.mpr (mem_zrCube_vecInfNorm u)) le_rfl
  have hℱ_full_zero : condEntropy μ R (⨆ K : ℕ, ℱ_full K) = 0 :=
    condEntropy_eq_zero_of_le _ R (iSup_le fun K => ℱ_full.le K) hR_le_sup
  have hR'_tendsto : Tendsto (fun K : ℕ => condEntropy μ R (R'_part K).sigma) atTop (𝓝 0) := by
    rw [← hℱ_full_zero]
    exact tendsto_condEntropy_iSup R ℱ_full
  have h_upper_K : ∀ (K N : ℕ), 1 ≤ N →
      shannonEntropy μ ((joinAlongList T' Q (folnerBoxZr r N).toList).join
        (joinAlongList T' R (folnerBoxZr r N).toList)) ≤
      shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) +
        ((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma := by
    intro K N _
    let Q_BN := joinAlongList T' Q (folnerBoxZr r N).toList
    let R_BN := joinAlongList T' R (folnerBoxZr r N).toList
    let R'_BN := joinAlongList T' (R'_part K) (folnerBoxZr r N).toList
    let s_K : Fin r → ℤ := (K : ℤ) • Pi.single c_last (1 : ℤ)
    have hQR'_le : shannonEntropy μ (Q_BN.join R'_BN) ≤
        shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) := by
      rw [← shannonEntropy_joinAlongList_translate T' Q (folnerBoxZr r (N + 2 * K)) (-s_K)]
      apply shannonEntropy_mono_sigma
      rw [MeasPartition.sigma_join]
      have hsub_box : ∀ v ∈ folnerBoxZr r N, ∀ u ∈ zrCube r K,
          v + u ∈ (folnerBoxZr r (N + 2 * K)).image (fun g => g + (-s_K)) := by
        intro v hv u hu
        rw [mem_zrCube_iff] at hu
        have hw_mem : v + u + s_K ∈ folnerBoxZr r (N + 2 * K) := by
          simp only [folnerBoxZr, Fintype.mem_piFinset] at hv ⊢
          intro c
          specialize hv c
          specialize hu c
          by_cases hc : c.val + 1 = r
          · have hcc : c = c_last := by ext; dsimp [c_last]; omega
            subst hcc
            simp only [hc, ↓reduceIte, Finset.mem_Ico, Pi.add_apply, s_K, Pi.smul_apply,
              Pi.single_eq_same, smul_eq_mul, mul_one] at hv ⊢
            push_cast; omega
          · have hcc : c ≠ c_last := by
              intro h; apply hc; rw [h]; exact Nat.sub_add_cancel hr
            simp only [hc, ↓reduceIte, Finset.mem_Icc, Pi.add_apply, s_K, Pi.smul_apply,
              Pi.single_eq_of_ne hcc, smul_eq_mul, mul_zero, add_zero] at hv ⊢
            push_cast; omega
        refine Finset.mem_image.mpr ⟨v + u + s_K, hw_mem, by abel⟩
      refine sup_le ?_ ?_
      · dsimp only [Q_BN]
        rw [sigma_joinAlongList, sigma_joinAlongList]
        refine iSup₂_le fun v hvL => ?_
        have h0_cube : (0 : Fin r → ℤ) ∈ zrCube r K := by
          rw [mem_zrCube_iff]; intro c; simp
        have hmem := Finset.mem_toList.mpr
          (hsub_box v (Finset.mem_toList.mp hvL) 0 h0_cube)
        rw [add_zero] at hmem
        exact le_iSup₂_of_le v hmem le_rfl
      · dsimp only [R'_BN, R'_part]
        simp_rw [sigma_joinAlongList, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
        refine iSup₂_le fun v hvL => iSup₂_le fun u huL => ?_
        have hmem := Finset.mem_toList.mpr
          (hsub_box v (Finset.mem_toList.mp hvL) u (Finset.mem_toList.mp huL))
        have hact : T'.act u ∘ T'.act v = T'.act (v + u) := by
          ext x
          change T'.act u (T'.act v x) = T'.act (v + u) x
          rw [← T'.act_add, add_comm]
        rw [hact]
        exact le_iSup₂_of_le (v + u) hmem le_rfl
    have hcond_RBN : condEntropy μ R_BN R'_BN.sigma ≤
        ((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma := by
      calc
        condEntropy μ R_BN R'_BN.sigma
          ≤ ((folnerBoxZr r N).toList.map
              (fun v => condEntropy μ (R.comap (T'.mp v).measurable) R'_BN.sigma)).sum :=
            condEntropy_joinAlongList_le R'_BN.sigma T' R (folnerBoxZr r N).toList R'_BN.sigma_le
        _ ≤ ((folnerBoxZr r N).toList.map
              (fun _ => condEntropy μ R (R'_part K).sigma)).sum := by
            refine List.sum_le_sum fun v hvL => ?_
            have hv_le : (R'_part K).sigma.comap (T'.act v) ≤ R'_BN.sigma := by
              rw [show R'_BN.sigma = ⨆ w ∈ (folnerBoxZr r N).toList,
                (R'_part K).sigma.comap (T'.act w) from
                sigma_joinAlongList T' (R'_part K) (folnerBoxZr r N).toList]
              exact le_iSup₂_of_le v hvL le_rfl
            calc
              condEntropy μ (R.comap (T'.mp v).measurable) R'_BN.sigma
                ≤ condEntropy μ (R.comap (T'.mp v).measurable)
                    ((R'_part K).sigma.comap (T'.act v)) :=
                  condEntropy_anti _ hv_le R'_BN.sigma_le
              _ = condEntropy μ R (((R'_part K).sigma.comap (T'.act v)).comap (T'.act (-v))) :=
                  condEntropy_comap_act _ T' v R (by
                    intro s hs; rcases hs with ⟨t, ht, rfl⟩
                    exact (T'.mp v).measurable ((R'_part K).sigma_le _ ht))
              _ = condEntropy μ R (R'_part K).sigma := by
                  rw [MeasurableSpace.comap_comp]
                  have hcomp : T'.act v ∘ T'.act (-v) = id := by
                    ext x; simp [Function.comp, ← T'.act_add, T'.act_zero]
                  rw [hcomp, MeasurableSpace.comap_id]
        _ = ((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma := by
            rw [list_sum_map_const, Finset.length_toList]
    have hjoin_le : (Q_BN.join R_BN).sigma ≤ (R_BN.join (Q_BN.join R'_BN)).sigma := by
      simp only [MeasPartition.sigma_join]
      exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
    calc
      shannonEntropy μ (Q_BN.join R_BN)
        ≤ shannonEntropy μ (R_BN.join (Q_BN.join R'_BN)) := shannonEntropy_mono_sigma hjoin_le
      _ = shannonEntropy μ (Q_BN.join R'_BN) + condEntropy μ R_BN (Q_BN.join R'_BN).sigma :=
          shannonEntropy_join R_BN (Q_BN.join R'_BN)
      _ ≤ shannonEntropy μ (Q_BN.join R'_BN) + condEntropy μ R_BN R'_BN.sigma := by
          gcongr
          refine condEntropy_anti R_BN ?_ (Q_BN.join R'_BN).sigma_le
          rw [MeasPartition.sigma_join]
          exact le_sup_right
      _ ≤ shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) +
            ((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma :=
          add_le_add hQR'_le hcond_RBN
  suffices hlim_R : Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T' R (folnerBoxZr r N).toList))
      atTop (𝓝 0) by
    exact hlim_R.liminf_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [Metric.tendsto_atTop] at hR'_tendsto
  obtain ⟨K, hK⟩ := hR'_tendsto (ε / 2) hε2
  have hKR_lt : condEntropy μ R (R'_part K).sigma < ε / 2 := by
    have hd := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have h2N_atTop : Tendsto (fun N : ℕ => 2 * (N : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  have hQ_shift_tend : Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList))
      atTop (𝓝 (condEntropy μ Q (lexMinusSigma T' Q))) := by
    have h1 : Tendsto (fun N : ℕ =>
        ((folnerBoxZr r (N + 2 * K)).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList))
        atTop (𝓝 (condEntropy μ Q (lexMinusSigma T' Q))) :=
      (tendsto_folner_shannonEntropy_lexMinus hr T' Q).comp (tendsto_add_atTop_nat (2 * K))
    have hf1 : Tendsto (fun N : ℕ => 1 + (2 * (K : ℝ)) / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hf2 : Tendsto (fun N : ℕ =>
        1 + (4 * (K : ℝ)) / (2 * (N : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop h2N_atTop)
    rw [add_zero] at hf1 hf2
    have hrat_lim : Tendsto (fun N : ℕ =>
        ((folnerBoxZr r (N + 2 * K)).card : ℝ) / ((folnerBoxZr r N).card : ℝ))
        atTop (𝓝 1) := by
      have hp := hf1.mul (hf2.pow (r - 1))
      simp only [one_pow, mul_one] at hp
      refine hp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      rw [card_folnerBoxZr hr (N + 2 * K), card_folnerBoxZr hr N]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      push_cast
      rw [mul_div_mul_comm, ← div_pow]
      congr 1
      · field_simp [hN_pos.ne']
      · congr 1
        field_simp [h2N_pos.ne']
        ring
    have hmul := hrat_lim.mul h1
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hBN_pos : (0 : ℝ) < ((folnerBoxZr r N).card : ℝ) := by
      rw [card_folnerBoxZr hr N]; positivity
    have hBM_pos : (0 : ℝ) < ((folnerBoxZr r (N + 2 * K)).card : ℝ) := by
      rw [card_folnerBoxZr hr (N + 2 * K)]; positivity
    field_simp [hBN_pos.ne', hBM_pos.ne']
  rw [Metric.tendsto_atTop] at hQ_shift_tend
  obtain ⟨N₀, hN₀⟩ := hQ_shift_tend (ε / 2) hε2
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hN_ge : N₀ ≤ N := le_of_max_le_right hN
  have hBN_pos : (0 : ℝ) < ((folnerBoxZr r N).card : ℝ) := by
    rw [card_folnerBoxZr hr N]; positivity
  have hcomb :
      shannonEntropy μ (joinAlongList T' R (folnerBoxZr r N).toList) +
        ((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (lexMinusSigma T' Q) ≤
      shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) +
        ((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma := by
    linarith [h_crs1 N hN1, h_crs2 N, h_upper_K K N hN1]
  have hdiv :
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList T' R (folnerBoxZr r N).toList) +
        condEntropy μ Q (lexMinusSigma T' Q) ≤
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) +
        condEntropy μ R (R'_part K).sigma := by
    have hm := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hBN_pos.le)
    have h1 : ((folnerBoxZr r N).card : ℝ)⁻¹ *
        (((folnerBoxZr r N).card : ℝ) * condEntropy μ Q (lexMinusSigma T' Q)) =
        condEntropy μ Q (lexMinusSigma T' Q) := inv_mul_cancel_left₀ hBN_pos.ne' _
    have h2 : ((folnerBoxZr r N).card : ℝ)⁻¹ *
        (((folnerBoxZr r N).card : ℝ) * condEntropy μ R (R'_part K).sigma) =
        condEntropy μ R (R'_part K).sigma := inv_mul_cancel_left₀ hBN_pos.ne' _
    linarith
  have hQ_close : ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList T' Q (folnerBoxZr r (N + 2 * K)).toList) <
      condEntropy μ Q (lexMinusSigma T' Q) + ε / 2 := by
    have hd := hN₀ N hN_ge
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hR_nn : 0 ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList T' R (folnerBoxZr r N).toList) :=
    mul_nonneg (inv_nonneg.mpr hBN_pos.le) (shannonEntropy_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hR_nn]
  linarith

/-! ## Section 3. Proof of Corollary 3 (`cor:pinsker`): Unconditional `G`-Pinsker reduction and CPE -/

section Corollary3

private lemma poly_eval_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℤ) (t : ℤ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Polynomial.eval_add, ih, Finset.sum_insert hau]

private lemma poly_coeff_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial ℤ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Polynomial.coeff_add, ih, Finset.sum_insert hau]

/-- Finitely generated abelian group decomposition `G ≃+ (Fin r₁ → ℤ) × F_tor` with `Fintype F_tor`. -/
private lemma fg_group_structure (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (r₁ : ℕ) (F_tor : Type) (_ : AddCommGroup F_tor) (_ : Fintype F_tor),
      Nonempty (G ≃+ (Fin r₁ → ℤ) × F_tor) := by
  obtain ⟨r₁, ι, fι, p, hp, exp, ⟨iso₀⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let _ : Fintype ι := fι
  have _ : ∀ i : ι, NeZero (p i ^ exp i) :=
    fun i => ⟨pow_ne_zero (exp i) (hp i).ne_zero⟩
  let F_tor : Type := ⨁ i : ι, ZMod (p i ^ exp i)
  let fF : Fintype F_tor := Fintype.ofEquiv (∀ i : ι, ZMod (p i ^ exp i))
    DFinsupp.equivFunOnFintype.symm
  refine ⟨r₁, F_tor, inferInstance, fF,
    ⟨iso₀.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl F_tor))⟩⟩

/-- An infinite-order element of `G ≃+ (Fin r₁ → ℤ) × F_tor` (`Fintype F_tor`) has nonzero
`ℤ^{r₁}`-projection, and forces `1 ≤ r₁` and `¬ Finite G`. -/
private lemma fst_ne_zero_of_addOrderOf_eq_zero {G F_tor : Type*} {r₁ : ℕ}
    [AddCommGroup G] [AddCommGroup F_tor] [Fintype F_tor]
    (iso : G ≃+ (Fin r₁ → ℤ) × F_tor) {g : G} (hg : addOrderOf g = 0) :
    (iso g).1 ≠ 0 := by
  intro h0
  have hfin_a : IsOfFinAddOrder (iso g).2 := isOfFinAddOrder_of_finite (iso g).2
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hfin_a
  rcases hfin_a with ⟨n, hn_pos, hna⟩
  have hng : n • g = 0 := by
    apply iso.injective
    rw [map_nsmul, map_zero, Prod.ext_iff]
    simp [h0, hna]
  have hfin_g : IsOfFinAddOrder g :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, hng⟩
  exact (addOrderOf_eq_zero_iff.mp hg) hfin_g

/-- Moment-curve construction of a surjective homomorphism `φ₁ : (Fin r₁ → ℤ) →+ ℤ` (`r₁ ≥ 1`)
that is nonzero on every vector in a finite list of nonzero vectors. -/
private lemma exists_surjective_hom_avoiding {r₁ : ℕ} (hr₁ : 1 ≤ r₁)
    (S : List (Fin r₁ → ℤ)) (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ φ₁ : (Fin r₁ → ℤ) →+ ℤ, Function.Surjective φ₁ ∧ ∀ v ∈ S, φ₁ v ≠ 0 := by
  let ψ (t : ℤ) : (Fin r₁ → ℤ) →+ ℤ :=
    { toFun := fun u => ∑ d : Fin r₁, t ^ d.val * u d
      map_zero' := by simp
      map_add' := fun u w => by
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  have hψ_surj : ∀ t : ℤ, Function.Surjective (ψ t) := by
    intro t z
    let u₀ : Fin r₁ → ℤ := Pi.single (⟨0, hr₁⟩ : Fin r₁) z
    refine ⟨u₀, ?_⟩
    change (∑ d : Fin r₁, t ^ d.val * u₀ d) = z
    rw [Finset.sum_eq_single ⟨0, hr₁⟩]
    · simp [u₀]
    · intro d _ hd0
      simp [u₀, Pi.single_eq_of_ne hd0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let q_poly (v : Fin r₁ → ℤ) : Polynomial ℤ :=
    ∑ d : Fin r₁, Polynomial.monomial d.val (v d)
  have hq_eval : ∀ (v : Fin r₁ → ℤ) (t : ℤ), (q_poly v).eval t = ψ t v := by
    intro v t
    dsimp only [q_poly, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [poly_eval_finset_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_monomial, mul_comm]
  have hq_ne : ∀ v ∈ S, q_poly v ≠ 0 := by
    intro v hv hzero
    obtain ⟨d₀, hd₀⟩ := Function.ne_iff.mp (hS v hv)
    have hcoeff : (q_poly v).coeff d₀.val = v d₀ := by
      dsimp only [q_poly]
      rw [poly_coeff_finset_sum]
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d _ hdd₀
        have hval_ne : d.val ≠ d₀.val := fun h => hdd₀ (Fin.ext h)
        simp [Polynomial.coeff_monomial, hval_ne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hzero, Polynomial.coeff_zero] at hcoeff
    exact hd₀ hcoeff.symm
  let bad : Finset ℤ := S.toFinset.biUnion (fun v => (q_poly v).roots.toFinset)
  obtain ⟨t, ht_notMem⟩ := Infinite.exists_notMem_finset bad
  refine ⟨ψ t, hψ_surj t, fun v hv hzero => ?_⟩
  have hroot : (q_poly v).IsRoot t := by
    rw [Polynomial.IsRoot, hq_eval]; exact hzero
  have hmem_roots : t ∈ (q_poly v).roots :=
    (Polynomial.mem_roots (hq_ne v hv)).mpr hroot
  have hmem_bad : t ∈ bad :=
    Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Multiset.mem_toFinset.mpr hmem_roots⟩
  exact ht_notMem hmem_bad

/-- If `φ_T (leadPolyVec Q) ≠ 0`, then `(compHom φ_T Q).natDegree = degPolyVec Q`. -/
private lemma natDegree_compHom_eq_degPolyVec {r : ℕ}
    (φ_T : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r)
    (hlead : φ_T (leadPolyVec Q) ≠ 0) :
    (compHom φ_T Q).natDegree = degPolyVec Q := by
  have hφ_apply : ∀ v : Fin r → ℤ, φ_T v = ∑ c : Fin r, φ_T (Pi.single c 1) * v c := by
    intro v
    have hv : (∑ c : Fin r, v c • Pi.single c (1 : ℤ)) = v := by
      ext d; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs =>
      arg 2
      ext c
      rw [mul_comm, ← smul_eq_mul, ← map_zsmul]
    rw [← map_sum, hv]
  have hcoeff : ∀ d : ℕ, (compHom φ_T Q).coeff d = φ_T (fun c => (Q c).coeff d) := by
    intro d
    unfold compHom
    rw [poly_coeff_finset_sum, hφ_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.coeff_C_mul]
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rw [hcoeff]
    have hzero_vec : (fun c : Fin r => (Q c).coeff N) = 0 := by
      ext c
      have hdeg_c : (Q c).natDegree ≤ degPolyVec Q :=
        Finset.le_sup (f := fun d => (Q d).natDegree) (Finset.mem_univ c)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_c hN)
    rw [hzero_vec, map_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hcoeff]
    exact hlead

/-- Exact disjoint tiling inclusion `pinskerZr T₁ ≤ pinskerG A F` for `G ≃+ (Fin r₁ → ℤ) × F_tor`
(`r₁ ≥ 1`, `Fintype F_tor`) and any Følner sequence `F` on `G`. -/
private lemma pinskerZr_le_pinskerG {G F_tor X : Type*} {r₁ : ℕ}
    [AddCommGroup G] [AddCommGroup F_tor] [Fintype F_tor] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hr₁ : 1 ≤ r₁) (hnot_fin : ¬ Finite G)
    (iso : G ≃+ (Fin r₁ → ℤ) × F_tor)
    (A : MPAction G X μ) (F : ℕ → Finset G) (hF : IsFolnerSeq F) :
    let T₁ : ZrAction r₁ X μ :=
      { act := fun v x => A.act (iso.symm (v, 0)) x
        act_zero := fun x => by
          have h00 : ((0 : Fin r₁ → ℤ), (0 : F_tor)) = 0 := rfl
          rw [h00, map_zero, A.act_zero]
        act_add := fun v w x => by
          have hadd : (v + w, (0 : F_tor)) = (v, (0 : F_tor)) + (w, (0 : F_tor)) :=
            Prod.ext rfl (add_zero 0).symm
          rw [hadd, map_add, A.act_add]
        mp := fun v => A.mp (iso.symm (v, 0)) }
    pinskerZr T₁ ≤ pinskerG A F := by
  intro T₁
  unfold pinskerZr pinskerG
  simp only [hnot_fin, ↓reduceIte]
  refine iSup₂_le fun R hR_ent => ?_
  suffices hFol_zero : dynEntropyFolner A F R = 0 by
    exact le_iSup₂_of_le R hFol_zero le_rfl
  -- Step A: `|B_M|⁻¹ * H(R_{B_M}) → 0` as `M → ∞`
  have htend_T₁ : Tendsto (fun M : ℕ =>
      ((folnerBoxZr r₁ M).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList))
      atTop (𝓝 0) := by
    have ht := tendsto_folner_shannonEntropy_lexMinus hr₁ T₁ R
    rwa [← dynEntropyZr_eq_lexMinus hr₁ T₁ R, hR_ent] at ht
  -- Step B: Nonnegative tiling box `box0 M` and `G`-tile `E_M = iso⁻¹(box0 M × F_tor)`
  let L_side (M : ℕ) (c : Fin r₁) : ℕ := if c.val + 1 = r₁ then M else 2 * M + 1
  let box0 (M : ℕ) : Finset (Fin r₁ → ℤ) :=
    Fintype.piFinset (fun c : Fin r₁ => Finset.Ico (0 : ℤ) (L_side M c : ℤ))
  let s_shift (M : ℕ) : Fin r₁ → ℤ :=
    fun c => if c.val + 1 = r₁ then 0 else (M : ℤ)
  have hbox0_eq : ∀ M : ℕ, box0 M = (folnerBoxZr r₁ M).image (fun v => v + s_shift M) := by
    intro M
    ext w
    simp only [box0, folnerBoxZr, Fintype.mem_piFinset, Finset.mem_image]
    constructor
    · intro hw
      refine ⟨w - s_shift M, fun c => ?_, sub_add_cancel w _⟩
      specialize hw c
      by_cases hc : c.val + 1 = r₁
      · simp only [hc, ↓reduceIte, L_side, s_shift, Finset.mem_Ico, Pi.sub_apply, sub_zero] at hw ⊢
        exact hw
      · simp only [hc, ↓reduceIte, L_side, s_shift, Finset.mem_Ico, Finset.mem_Icc,
          Pi.sub_apply] at hw ⊢
        push_cast at hw
        omega
    · rintro ⟨v, hv, rfl⟩ c
      specialize hv c
      by_cases hc : c.val + 1 = r₁
      · simp only [hc, ↓reduceIte, L_side, s_shift, Finset.mem_Ico, Pi.add_apply, add_zero] at hv ⊢
        exact hv
      · simp only [hc, ↓reduceIte, L_side, s_shift, Finset.mem_Ico, Finset.mem_Icc,
          Pi.add_apply] at hv ⊢
        push_cast
        omega
  have hbox0_card : ∀ M : ℕ, (box0 M).card = (folnerBoxZr r₁ M).card := by
    intro M
    rw [hbox0_eq M, Finset.card_image_of_injective _ (add_left_injective _)]
  let E_tile (M : ℕ) : Finset G :=
    ((box0 M) ×ˢ (Finset.univ : Finset F_tor)).map iso.symm.toEquiv.toEmbedding
  have hE_card : ∀ M : ℕ, (E_tile M).card = (folnerBoxZr r₁ M).card * Fintype.card F_tor := by
    intro M
    simp [E_tile, Finset.card_map, Finset.card_product, hbox0_card M]
  have hFtor_pos : 0 < Fintype.card F_tor := Fintype.card_pos_iff.mpr ⟨0⟩
  have hE_ent_le : ∀ M : ℕ, 1 ≤ M →
      ((E_tile M).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (E_tile M).toList) ≤
        ((folnerBoxZr r₁ M).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList) := by
    intro M hM
    let P_box : MeasPartition mX := joinAlongList T₁ R (box0 M).toList
    have hP_box_ent : shannonEntropy μ P_box =
        shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList) := by
      dsimp only [P_box]
      rw [hbox0_eq M, shannonEntropy_joinAlongList_translate]
    let S_tor : Finset G := (Finset.univ : Finset F_tor).image (fun a => iso.symm (0, a))
    have hS_tor_card : S_tor.card ≤ Fintype.card F_tor := Finset.card_image_le
    have hsigma_le : (joinAlongList A R (E_tile M).toList).sigma ≤
        (joinAlongList A P_box S_tor.toList).sigma := by
      simp_rw [P_box, sigma_joinAlongList, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      refine iSup₂_le fun g hgL => ?_
      have hgE : g ∈ E_tile M := Finset.mem_toList.mp hgL
      simp only [E_tile, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true] at hgE
      rcases hgE with ⟨⟨v, a⟩, hv_box, rfl⟩
      have ha_mem : iso.symm (0, a) ∈ S_tor.toList :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hv_mem : v ∈ (box0 M).toList := Finset.mem_toList.mpr hv_box
      have hact : T₁.act v ∘ A.act (iso.symm (0, a)) = A.act (iso.symm (v, a)) := by
        ext x
        dsimp only [T₁, Function.comp]
        rw [← A.act_add, ← map_add]
        simp
      refine le_iSup₂_of_le (iso.symm (0, a)) ha_mem (le_iSup₂_of_le v hv_mem ?_)
      rw [hact]
      exact le_rfl
    have hH_le : shannonEntropy μ (joinAlongList A R (E_tile M).toList) ≤
        (Fintype.card F_tor : ℝ) *
          shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList) := by
      calc
        shannonEntropy μ (joinAlongList A R (E_tile M).toList)
          ≤ shannonEntropy μ (joinAlongList A P_box S_tor.toList) :=
            shannonEntropy_mono_sigma hsigma_le
        _ ≤ (S_tor.card : ℝ) * shannonEntropy μ P_box :=
            shannonEntropy_joinAlongList_le_card_mul A P_box S_tor
        _ ≤ (Fintype.card F_tor : ℝ) * shannonEntropy μ P_box := by
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS_tor_card)
              (shannonEntropy_nonneg P_box)
        _ = (Fintype.card F_tor : ℝ) *
              shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList) := by
            rw [hP_box_ent]
    have hM_pos : 0 < M := hM
    have hBM_pos : (0 : ℝ) < ((folnerBoxZr r₁ M).card : ℝ) := by
      rw [card_folnerBoxZr hr₁ M]; positivity
    have hFt_pos : (0 : ℝ) < (Fintype.card F_tor : ℝ) := Nat.cast_pos.mpr hFtor_pos
    have hEM_pos : (0 : ℝ) < ((E_tile M).card : ℝ) := by
      rw [hE_card M, Nat.cast_mul]
      exact mul_pos hBM_pos hFt_pos
    rw [hE_card M, Nat.cast_mul]
    calc
      (((folnerBoxZr r₁ M).card : ℝ) * (Fintype.card F_tor : ℝ))⁻¹ *
          shannonEntropy μ (joinAlongList A R (E_tile M).toList)
        ≤ (((folnerBoxZr r₁ M).card : ℝ) * (Fintype.card F_tor : ℝ))⁻¹ *
            ((Fintype.card F_tor : ℝ) *
              shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList)) :=
          mul_le_mul_of_nonneg_left hH_le (by positivity)
      _ = ((folnerBoxZr r₁ M).card : ℝ)⁻¹ *
            shannonEntropy μ (joinAlongList T₁ R (folnerBoxZr r₁ M).toList) := by
          field_simp [hBM_pos.ne', hFt_pos.ne']
  -- Step C: For every `ε > 0`, pick `M ≥ 1` with `|E_M|⁻¹ H(R_{E_M}) < ε / 2` and tile `F N`
  suffices hlim_F : Tendsto (fun N : ℕ =>
      ((F N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (F N).toList))
      atTop (𝓝 0) by
    exact hlim_F.liminf_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [Metric.tendsto_atTop] at htend_T₁
  obtain ⟨M₀, hM₀⟩ := htend_T₁ (ε / 2) hε2
  let M : ℕ := max 1 M₀
  have hM1 : 1 ≤ M := le_max_left 1 M₀
  have hEM_small : ((E_tile M).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList A R (E_tile M).toList) < ε / 2 := by
    have hd := hM₀ M (le_max_right 1 M₀)
    rw [Real.dist_eq, sub_zero] at hd
    exact (hE_ent_le M hM1).trans_lt ((le_abs_self _).trans_lt hd)
  -- Exact Euclidean division anchor & offset on `G`
  have hL_pos : ∀ c : Fin r₁, (0 : ℤ) < (L_side M c : ℤ) := by
    intro c
    dsimp only [L_side]
    split_ifs <;> positivity
  let anchor (g : G) : G :=
    iso.symm (fun c => (L_side M c : ℤ) * ((iso g).1 c / (L_side M c : ℤ)), 0)
  let offset (g : G) : G :=
    iso.symm (fun c => (iso g).1 c % (L_side M c : ℤ), (iso g).2)
  have h_decomp : ∀ g : G, anchor g + offset g = g := by
    intro g
    dsimp only [anchor, offset]
    rw [← map_add]
    have hp : ((fun c => (L_side M c : ℤ) * ((iso g).1 c / (L_side M c : ℤ))), (0 : F_tor)) +
        ((fun c => (iso g).1 c % (L_side M c : ℤ)), (iso g).2) = iso g := by
      refine Prod.ext ?_ (zero_add _)
      ext c
      change (L_side M c : ℤ) * ((iso g).1 c / (L_side M c : ℤ)) +
        (iso g).1 c % (L_side M c : ℤ) = (iso g).1 c
      rw [add_comm]
      exact Int.emod_add_mul_ediv ((iso g).1 c) (L_side M c : ℤ)
    rw [hp, iso.symm_apply_apply]
  have h_offset_mem : ∀ g : G, offset g ∈ E_tile M := by
    intro g
    simp only [E_tile, offset, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true]
    refine ⟨(_, (iso g).2), ?_, rfl⟩
    simp only [box0, Fintype.mem_piFinset, Finset.mem_Ico]
    intro c
    exact ⟨Int.emod_nonneg _ (hL_pos c).ne', Int.emod_lt_of_pos _ (hL_pos c)⟩
  have h_anchor_uniq : ∀ (g₀ e : G), e ∈ E_tile M → anchor (anchor g₀ + e) = anchor g₀ := by
    intro g₀ e he
    simp only [E_tile, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true] at he
    rcases he with ⟨⟨w, b⟩, hw_box, rfl⟩
    have hemb_eq : iso.symm.toEquiv.toEmbedding (w, b) = iso.symm (w, b) := rfl
    rw [hemb_eq]
    simp only [box0, Fintype.mem_piFinset, Finset.mem_Ico] at hw_box
    dsimp only [anchor]
    congr 1
    refine Prod.ext ?_ rfl
    ext c
    dsimp only
    have hiso_sum : (iso (iso.symm
        (fun c => (L_side M c : ℤ) * ((iso g₀).1 c / (L_side M c : ℤ)), (0 : F_tor)) +
          iso.symm (w, b))).1 c =
        w c + (L_side M c : ℤ) * ((iso g₀).1 c / (L_side M c : ℤ)) := by
      rw [← map_add, iso.apply_symm_apply]
      simp [add_comm]
    rw [hiso_sum, Int.add_mul_ediv_left _ _ (hL_pos c).ne',
        Int.ediv_eq_zero_of_lt (hw_box c).1 (hw_box c).2, zero_add]
  -- Bound `|F N|⁻¹ H(R_{F N})` for every `N : ℕ`
  let D_diff : Finset G := (E_tile M ×ˢ E_tile M).image (fun p => p.1 - p.2)
  have hFN_bound : ∀ N : ℕ,
      ((F N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (F N).toList) ≤
      ((E_tile M).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (E_tile M).toList) +
        (∑ h ∈ D_diff,
          (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) / ((F N).card : ℝ)) *
          shannonEntropy μ R := by
    intro N
    let I_int : Finset G :=
      ((F N).image anchor).filter (fun γ => ∀ e ∈ E_tile M, γ + e ∈ F N)
    let tile (γ : G) : Finset G := (E_tile M).image (fun e => e + γ)
    let covered : Finset G := I_int.biUnion tile
    have hcov_sub : covered ⊆ F N := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨γ, hγI, hz_tile⟩
      rcases Finset.mem_image.mp hz_tile with ⟨e, heE, rfl⟩
      rw [add_comm]
      exact (Finset.mem_filter.mp hγI).2 e heE
    have htiles_disj : (I_int : Set G).PairwiseDisjoint tile := by
      intro γ₁ hγ₁ γ₂ hγ₂ hne
      change Disjoint (tile γ₁) (tile γ₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ₁).1 with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hγ₂).1 with ⟨g₂, _, rfl⟩
      rcases Finset.mem_image.mp hz₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨e₂, he₂, heq⟩
      have ha1 : anchor (anchor g₁ + e₁) = anchor g₁ := h_anchor_uniq g₁ e₁ he₁
      have ha2 : anchor (anchor g₂ + e₂) = anchor g₂ := h_anchor_uniq g₂ e₂ he₂
      have heq' : anchor g₁ + e₁ = anchor g₂ + e₂ := by
        rw [add_comm (anchor g₁), ← heq, add_comm]
      rw [heq', ha2] at ha1
      exact hne ha1.symm
    have hcov_card : I_int.card * (E_tile M).card ≤ (F N).card := by
      have hbi : covered.card = ∑ γ ∈ I_int, (tile γ).card :=
        Finset.card_biUnion htiles_disj
      have htc : ∀ γ ∈ I_int, (tile γ).card = (E_tile M).card :=
        fun γ _ => Finset.card_image_of_injective _ (add_left_injective γ)
      rw [Finset.sum_congr rfl htc, Finset.sum_const, smul_eq_mul] at hbi
      rw [← hbi]
      exact Finset.card_le_card hcov_sub
    -- Boundary `F N \ covered` is covered by Følner boundary sets along `D_diff`
    let bdry : Finset G := F N \ covered
    have hbdry_sub : bdry ⊆ D_diff.biUnion (fun h => (F N).filter (fun x => x + h ∉ F N)) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxF, hx_not_cov⟩
      have hanc_img : anchor x ∈ (F N).image anchor := Finset.mem_image_of_mem anchor hxF
      have hanc_not_I : anchor x ∉ I_int := by
        intro hI
        apply hx_not_cov
        refine Finset.mem_biUnion.mpr ⟨anchor x, hI, ?_⟩
        refine Finset.mem_image.mpr ⟨offset x, h_offset_mem x, ?_⟩
        rw [add_comm, h_decomp x]
      have hnot_all : ¬ ∀ e ∈ E_tile M, anchor x + e ∈ F N :=
        fun hall => hanc_not_I (Finset.mem_filter.mpr ⟨hanc_img, hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨e₂, he₂E, hnotF⟩
      let h : G := e₂ - offset x
      have hhD : h ∈ D_diff :=
        Finset.mem_image.mpr ⟨(e₂, offset x), Finset.mem_product.mpr ⟨he₂E, h_offset_mem x⟩, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨h, hhD, Finset.mem_filter.mpr ⟨hxF, ?_⟩⟩
      have hxh : x + h = anchor x + e₂ := by
        conv_lhs => rw [← h_decomp x]
        dsimp only [h]
        abel
      rwa [hxh]
    have hbdry_card : (bdry.card : ℝ) ≤
        ∑ h ∈ D_diff, (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbdry_sub).trans Finset.card_biUnion_le
    -- Subadditivity of `shannonEntropy` across `covered ∪ bdry = F N`
    have hsigma_FN : (joinAlongList A R (F N).toList).sigma ≤
        ((joinAlongList A R covered.toList).join (joinAlongList A R bdry.toList)).sigma := by
      rw [MeasPartition.sigma_join, sigma_joinAlongList, sigma_joinAlongList, sigma_joinAlongList]
      refine iSup₂_le fun x hxL => ?_
      have hxF : x ∈ F N := Finset.mem_toList.mp hxL
      by_cases hxc : x ∈ covered
      · exact le_sup_of_le_left (le_iSup₂_of_le x (Finset.mem_toList.mpr hxc) le_rfl)
      · have hxb : x ∈ bdry := Finset.mem_sdiff.mpr ⟨hxF, hxc⟩
        exact le_sup_of_le_right (le_iSup₂_of_le x (Finset.mem_toList.mpr hxb) le_rfl)
    -- Bound `H(R_{covered}) ≤ |I_int| * H(R_{E_M})` by induction on `I_int`
    have hcov_ent : shannonEntropy μ (joinAlongList A R covered.toList) ≤
        (I_int.card : ℝ) * shannonEntropy μ (joinAlongList A R (E_tile M).toList) := by
      dsimp only [covered]
      clear hcov_sub htiles_disj hcov_card hbdry_sub hbdry_card hsigma_FN bdry
      induction I_int using Finset.induction_on with
      | empty =>
        have hempty : (∅ : Finset G).biUnion tile = ∅ := Finset.biUnion_empty
        rw [hempty]
        simp [joinAlongList, shannonEntropy_trivial]
      | insert γ₀ S_I hnotMem ih =>
        have hbi_ins : (insert γ₀ S_I).biUnion tile = tile γ₀ ∪ S_I.biUnion tile :=
          Finset.biUnion_insert
        have hsig_union : (joinAlongList A R ((insert γ₀ S_I).biUnion tile).toList).sigma ≤
            ((joinAlongList A R (tile γ₀).toList).join
              (joinAlongList A R (S_I.biUnion tile).toList)).sigma := by
          rw [hbi_ins, MeasPartition.sigma_join,
              sigma_joinAlongList, sigma_joinAlongList, sigma_joinAlongList]
          refine iSup₂_le fun z hzL => ?_
          rcases Finset.mem_union.mp (Finset.mem_toList.mp hzL) with hz1 | hz2
          · exact le_sup_of_le_left (le_iSup₂_of_le z (Finset.mem_toList.mpr hz1) le_rfl)
          · exact le_sup_of_le_right (le_iSup₂_of_le z (Finset.mem_toList.mpr hz2) le_rfl)
        have htile_ent : shannonEntropy μ (joinAlongList A R (tile γ₀).toList) =
            shannonEntropy μ (joinAlongList A R (E_tile M).toList) :=
          shannonEntropy_joinAlongList_translate A R (E_tile M) γ₀
        calc
          shannonEntropy μ (joinAlongList A R ((insert γ₀ S_I).biUnion tile).toList)
            ≤ shannonEntropy μ ((joinAlongList A R (tile γ₀).toList).join
                (joinAlongList A R (S_I.biUnion tile).toList)) :=
              shannonEntropy_mono_sigma hsig_union
          _ ≤ shannonEntropy μ (joinAlongList A R (tile γ₀).toList) +
                shannonEntropy μ (joinAlongList A R (S_I.biUnion tile).toList) :=
              shannonEntropy_join_le _ _
          _ ≤ shannonEntropy μ (joinAlongList A R (E_tile M).toList) +
                (S_I.card : ℝ) * shannonEntropy μ (joinAlongList A R (E_tile M).toList) := by
              rw [htile_ent]; linarith
          _ = ((insert γ₀ S_I).card : ℝ) *
                shannonEntropy μ (joinAlongList A R (E_tile M).toList) := by
              rw [Finset.card_insert_of_notMem hnotMem]
              push_cast
              ring
    have hbdry_ent : shannonEntropy μ (joinAlongList A R bdry.toList) ≤
        (bdry.card : ℝ) * shannonEntropy μ R :=
      shannonEntropy_joinAlongList_le_card_mul A R bdry
    have hFN_pos : (0 : ℝ) < ((F N).card : ℝ) := Nat.cast_pos.mpr (hF.1 N)
    have hM_pos : 0 < M := hM1
    have hBM_pos : (0 : ℝ) < ((folnerBoxZr r₁ M).card : ℝ) := by
      rw [card_folnerBoxZr hr₁ M]; positivity
    have hEM_pos : (0 : ℝ) < ((E_tile M).card : ℝ) := by
      rw [hE_card M, Nat.cast_mul]
      exact mul_pos hBM_pos (Nat.cast_pos.mpr hFtor_pos)
    have hI_le_div : (I_int.card : ℝ) ≤ ((F N).card : ℝ) / ((E_tile M).card : ℝ) := by
      rw [le_div_iff₀ hEM_pos]
      exact_mod_cast hcov_card
    have htotal : shannonEntropy μ (joinAlongList A R (F N).toList) ≤
        (((F N).card : ℝ) / ((E_tile M).card : ℝ)) *
          shannonEntropy μ (joinAlongList A R (E_tile M).toList) +
        (∑ h ∈ D_diff, (((F N).filter (fun x => x + h ∉ F N)).card : ℝ)) *
          shannonEntropy μ R := by
      have h1 : shannonEntropy μ (joinAlongList A R (F N).toList) ≤
          shannonEntropy μ (joinAlongList A R covered.toList) +
            shannonEntropy μ (joinAlongList A R bdry.toList) :=
        (shannonEntropy_mono_sigma hsigma_FN).trans (shannonEntropy_join_le _ _)
      have h2 : (I_int.card : ℝ) * shannonEntropy μ (joinAlongList A R (E_tile M).toList) ≤
          (((F N).card : ℝ) / ((E_tile M).card : ℝ)) *
            shannonEntropy μ (joinAlongList A R (E_tile M).toList) :=
        mul_le_mul_of_nonneg_right hI_le_div (shannonEntropy_nonneg _)
      have h3 : (bdry.card : ℝ) * shannonEntropy μ R ≤
          (∑ h ∈ D_diff, (((F N).filter (fun x => x + h ∉ F N)).card : ℝ)) *
            shannonEntropy μ R :=
        mul_le_mul_of_nonneg_right hbdry_card (shannonEntropy_nonneg R)
      linarith
    calc
      ((F N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (F N).toList)
        ≤ ((F N).card : ℝ)⁻¹ *
            ((((F N).card : ℝ) / ((E_tile M).card : ℝ)) *
              shannonEntropy μ (joinAlongList A R (E_tile M).toList) +
            (∑ h ∈ D_diff, (((F N).filter (fun x => x + h ∉ F N)).card : ℝ)) *
              shannonEntropy μ R) :=
          mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hFN_pos.le)
      _ = ((E_tile M).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (E_tile M).toList) +
            (∑ h ∈ D_diff,
              (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) / ((F N).card : ℝ)) *
              shannonEntropy μ R := by
          rw [← Finset.sum_div]
          field_simp [hFN_pos.ne', hEM_pos.ne']
  -- Step D: Følner boundary term tends to `0` as `N → ∞`
  have hbdry_tend : Tendsto (fun N : ℕ =>
      (∑ h ∈ D_diff,
        (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) / ((F N).card : ℝ)) *
        shannonEntropy μ R)
      atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun N : ℕ =>
        ∑ h ∈ D_diff,
          (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 (∑ _h ∈ D_diff, (0 : ℝ))) :=
      tendsto_finsetSum D_diff fun h _ => hF.2 h
    rw [Finset.sum_const_zero] at hsum0
    simpa using hsum0.mul_const (shannonEntropy μ R)
  rw [Metric.tendsto_atTop] at hbdry_tend
  obtain ⟨N₀, hN₀⟩ := hbdry_tend (ε / 2) hε2
  refine ⟨N₀, fun N hN => ?_⟩
  have hbd_lt : (∑ h ∈ D_diff,
      (((F N).filter (fun x => x + h ∉ F N)).card : ℝ) / ((F N).card : ℝ)) *
      shannonEntropy μ R < ε / 2 := by
    have hd := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  have hnn : 0 ≤ ((F N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A R (F N).toList) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg _)
  have hhi := hFN_bound N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- One-dimensional grid partition of `[-1, 1]` into `2 * M` intervals (`M ≥ 1`) for a real
measurable function `u : X → ℝ`, together with a `Q.sigma`-measurable step function within `1 / M`. -/
private lemma exists_real_grid_partition {X : Type*} [mX : MeasurableSpace X]
    (u : X → ℝ) (hu : Measurable u) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (Q : MeasPartition mX) (s : X → ℝ),
      StronglyMeasurable[Q.sigma] s ∧
      (∀ x, |u x| ≤ 1 → |u x - s x| ≤ 1 / (M : ℝ)) := by
  have h2M_pos : 0 < 2 * M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let cell (i : Fin (2 * M)) : Set ℝ :=
    if i.val + 1 < 2 * M then
      Set.Ico (-1 + (i.val : ℝ) / (M : ℝ)) (-1 + ((i.val + 1 : ℕ) : ℝ) / (M : ℝ))
    else
      { t : ℝ | t < -1 } ∪ Set.Ici (-1 + (i.val : ℝ) / (M : ℝ))
  let Q : MeasPartition mX :=
    { n := 2 * M
      parts := fun i => u ⁻¹' (cell i)
      meas := fun i => by
        dsimp only [cell]
        split_ifs
        · exact hu measurableSet_Ico
        · exact hu ((measurableSet_lt measurable_id measurable_const).union measurableSet_Ici)
      disj := fun i₁ i₂ hne => by
        refine Disjoint.preimage u ?_
        rw [Set.disjoint_left]
        intro t ht1 ht2
        dsimp only [cell] at ht1 ht2
        by_cases h1 : i₁.val + 1 < 2 * M <;> by_cases h2 : i₂.val + 1 < 2 * M
        · simp only [h1, h2, ↓reduceIte, Set.mem_Ico] at ht1 ht2
          have hval_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have hle : ((i₁.val + 1 : ℕ) : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
            have hdiv : ((i₁.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (i₂.val : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right hle hM_pos.le
            linarith
          · have hle : ((i₂.val + 1 : ℕ) : ℝ) ≤ (i₁.val : ℝ) := by exact_mod_cast hgt
            have hdiv : ((i₂.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (i₁.val : ℝ) / (M : ℝ) :=
              div_le_div_of_nonneg_right hle hM_pos.le
            linarith
        · simp only [h1, h2, ↓reduceIte, Set.mem_Ico, Set.mem_union, Set.mem_ofPred,
            Set.mem_Ici] at ht1 ht2
          have hi2 : i₂.val = 2 * M - 1 := by omega
          have hnn : (0 : ℝ) ≤ (i₁.val : ℝ) / (M : ℝ) := by positivity
          have hle : ((i₁.val + 1 : ℕ) : ℝ) ≤ (i₂.val : ℝ) := by exact_mod_cast (show i₁.val + 1 ≤ i₂.val by omega)
          have hdiv : ((i₁.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (i₂.val : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right hle hM_pos.le
          rcases ht2 with hlt | hge <;> linarith
        · simp only [h1, h2, ↓reduceIte, Set.mem_Ico, Set.mem_union, Set.mem_ofPred,
            Set.mem_Ici] at ht1 ht2
          have hnn : (0 : ℝ) ≤ (i₂.val : ℝ) / (M : ℝ) := by positivity
          have hle : ((i₂.val + 1 : ℕ) : ℝ) ≤ (i₁.val : ℝ) := by exact_mod_cast (show i₂.val + 1 ≤ i₁.val by omega)
          have hdiv : ((i₂.val + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (i₁.val : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right hle hM_pos.le
          rcases ht1 with hlt | hge <;> linarith
        · exfalso; apply hne; ext; omega
      cover := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        let i_last : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
        have hlast_not : ¬ (i_last.val + 1 < 2 * M) := by dsimp [i_last]; omega
        by_cases hlt : u x < -1
        · refine ⟨i_last, ?_⟩
          simp [cell, hlast_not, hlt]
        · by_cases hge : -1 + (i_last.val : ℝ) / (M : ℝ) ≤ u x
          · refine ⟨i_last, ?_⟩
            simp [cell, hlast_not, hge]
          · push Not at hlt hge
            let y : ℝ := (u x + 1) * (M : ℝ)
            have hy_nn : 0 ≤ y := mul_nonneg (by linarith) hM_pos.le
            have hy_lt : y < ((2 * M - 1 : ℕ) : ℝ) := by
              have h1 : u x + 1 < (i_last.val : ℝ) / (M : ℝ) := by linarith
              exact (lt_div_iff₀ hM_pos).mp h1
            let k : ℕ := ⌊y⌋₊
            have hk_lt : k < 2 * M - 1 := (Nat.floor_lt hy_nn).mpr hy_lt
            let ik : Fin (2 * M) := ⟨k, by omega⟩
            have hik_lt : ik.val + 1 < 2 * M := by dsimp [ik]; omega
            refine ⟨ik, ?_⟩
            simp only [cell, hik_lt, ↓reduceIte, Set.mem_Ico, ik]
            have hfl_le : (k : ℝ) ≤ y := Nat.floor_le hy_nn
            have hfl_gt : y < ((k + 1 : ℕ) : ℝ) := by
              push_cast; exact Nat.lt_floor_add_one y
            constructor
            · have hd : (k : ℝ) / (M : ℝ) ≤ u x + 1 := (div_le_iff₀ hM_pos).mpr hfl_le
              linarith
            · have hd : u x + 1 < ((k + 1 : ℕ) : ℝ) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr hfl_gt
              linarith }
  let s : X → ℝ := fun x =>
    ∑ i : Fin Q.n, (Q.parts i).indicator (fun _ => -1 + (i.val : ℝ) / (M : ℝ)) x
  have hs_sm : StronglyMeasurable[Q.sigma] s :=
    stronglyMeasurable_finset_fun_sum Q.sigma Finset.univ _ fun i _ =>
      stronglyMeasurable_const.indicator (Q.measurableSet_sigma_part i)
  refine ⟨Q, s, hs_sm, fun x hux => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Q.exists_mem x
  have hsx : s x = -1 + (i₀.val : ℝ) / (M : ℝ) := by
    dsimp only [s]
    rw [Finset.sum_eq_single i₀]
    · simp [Set.indicator_of_mem hi₀]
    · intro i _ hii₀
      simp [Set.indicator_of_notMem (fun hi => hii₀ (Q.mem_unique hi hi₀))]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hsx]
  rcases abs_le.mp hux with ⟨hux_lo, hux_hi⟩
  change u x ∈ cell i₀ at hi₀
  dsimp only [cell] at hi₀
  split_ifs at hi₀ with hlt
  · rcases Set.mem_Ico.mp hi₀ with ⟨h1, h2⟩
    have hstep : -1 + ((i₀.val + 1 : ℕ) : ℝ) / (M : ℝ) =
        (-1 + (i₀.val : ℝ) / (M : ℝ)) + 1 / (M : ℝ) := by
      push_cast; field_simp [hM_pos.ne']; ring
    rw [abs_le]
    constructor <;> linarith
  · rcases hi₀ with hneg | hge
    · exfalso; change u x < -1 at hneg; linarith
    · change -1 + (i₀.val : ℝ) / (M : ℝ) ≤ u x at hge
      have hi₀_eq : i₀.val = 2 * M - 1 := by omega
      have htop : (-1 + (i₀.val : ℝ) / (M : ℝ)) + 1 / (M : ℝ) = 1 := by
        rw [hi₀_eq]
        have hsub : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
          have h1le : 1 ≤ 2 * M := by omega
          rw [Nat.cast_sub h1le]; push_cast; ring
        rw [hsub]
        field_simp [hM_pos.ne']
        ring
      rw [abs_le]
      constructor <;> linarith

/-- Quantizing any `1`-bounded measurable complex function `g : X → ℂ` into a finite partition `Q`
with a `Q.sigma`-measurable step function `s` satisfying `‖g x - s x‖ ≤ 2^{-j}` everywhere. -/
private lemma exists_complex_partition_approx {X : Type*} [mX : MeasurableSpace X]
    (g : X → ℂ) (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1) (j : ℕ) :
    ∃ (Q : MeasPartition mX) (s : X → ℂ),
      StronglyMeasurable[Q.sigma] s ∧
      (∀ x, ‖g x - s x‖ ≤ (1 / 2 : ℝ) ^ j) := by
  let M : ℕ := 2 ^ (j + 2)
  have hM : 1 ≤ M := Nat.one_le_pow (j + 2) 2 (by decide)
  obtain ⟨Q₁, s₁, hs₁_sm, hs₁_err⟩ :=
    exists_real_grid_partition (fun x => (g x).re) (Complex.continuous_re.measurable.comp hg_meas) M hM
  obtain ⟨Q₂, s₂, hs₂_sm, hs₂_err⟩ :=
    exists_real_grid_partition (fun x => (g x).im) (Complex.continuous_im.measurable.comp hg_meas) M hM
  let Q : MeasPartition mX := Q₁.join Q₂
  have hle1 : Q₁.sigma ≤ Q.sigma := by
    dsimp only [Q]; rw [MeasPartition.sigma_join]; exact le_sup_left
  have hle2 : Q₂.sigma ≤ Q.sigma := by
    dsimp only [Q]; rw [MeasPartition.sigma_join]; exact le_sup_right
  let s : X → ℂ := fun x => (s₁ x : ℂ) + Complex.I * (s₂ x : ℂ)
  have hs_sm : StronglyMeasurable[Q.sigma] s := by
    have hc1 : StronglyMeasurable[Q.sigma] (fun x => (s₁ x : ℂ)) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable (hs₁_sm.mono hle1)
    have hc2 : StronglyMeasurable[Q.sigma] (fun x => (s₂ x : ℂ)) :=
      Complex.continuous_ofReal.comp_stronglyMeasurable (hs₂_sm.mono hle2)
    exact hc1.add ( stronglyMeasurable_const.mul hc2 )
  refine ⟨Q, s, hs_sm, fun x => ?_⟩
  have hre_bdd : |(g x).re| ≤ 1 := (Complex.abs_re_le_norm (g x)).trans (hg_bdd x)
  have him_bdd : |(g x).im| ≤ 1 := (Complex.abs_im_le_norm (g x)).trans (hg_bdd x)
  have hsplit : g x - s x = (((g x).re - s₁ x : ℝ) : ℂ) + Complex.I * (((g x).im - s₂ x : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s]
  rw [hsplit]
  calc
    ‖(((g x).re - s₁ x : ℝ) : ℂ) + Complex.I * (((g x).im - s₂ x : ℝ) : ℂ)‖
      ≤ ‖(((g x).re - s₁ x : ℝ) : ℂ)‖ + ‖Complex.I * (((g x).im - s₂ x : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = |(g x).re - s₁ x| + |(g x).im - s₂ x| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) :=
        add_le_add (hs₁_err x hre_bdd) (hs₂_err x him_bdd)
    _ = (1 / 2 : ℝ) ^ (j + 1) := by
        dsimp only [M]
        push_cast
        rw [pow_add, one_div_pow]
        norm_num
        field_simp
        ring
    _ ≤ (1 / 2 : ℝ) ^ j := by
        rw [pow_succ]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
        linarith

/-- `L^2` orthogonal projection inequality for real conditional expectation. -/
private lemma real_condExp_l2_le {X : Type*}
    (mH : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hmH : mH ≤ mX)
    (u : X → ℝ) (hu_meas : Measurable u) (hu_bdd : ∀ x, |u x| ≤ 1)
    (v : X → ℝ) (hv_sm : StronglyMeasurable[mH] v)
    (B : ℝ) (_hB : 0 ≤ B) (hv_bdd : ∀ x, |v x| ≤ B) :
    ∫ x, (u x - (μ[u | mH]) x) ^ 2 ∂μ ≤ ∫ x, (u x - v x) ^ 2 ∂μ := by
  have : SigmaFinite (μ.trim hmH) := inferInstance
  have hu_int : Integrable u μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hu_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hu_bdd x)
  have hv_int : Integrable v μ :=
    Integrable.mono' (integrable_const B) (hv_sm.mono hmH).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hv_bdd x)
  have hce_bdd : ∀ᵐ x ∂μ, |(μ[u | mH]) x| ≤ 1 := by
    have hc1 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const (1 : ℝ)
    filter_upwards [norm_condExp_le (m := mH) u,
      condExp_mono (m := mH) hu_int.norm hc1
        (Filter.Eventually.of_forall fun x => by
          dsimp only; rw [Real.norm_eq_abs]; exact hu_bdd x),
      Filter.Eventually.of_forall (congr_fun (condExp_const (μ := μ) hmH (1 : ℝ)))] with x h1 h2 h3
    rw [← Real.norm_eq_abs]
    exact h1.trans (h2.trans_eq h3)
  let e : X → ℝ := fun x => u x - (μ[u | mH]) x
  let d : X → ℝ := fun x => (μ[u | mH]) x - v x
  have hd_sm : StronglyMeasurable[mH] d :=
    (stronglyMeasurable_condExp (m := mH)).sub hv_sm
  have he2_int : Integrable (fun x => (e x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (4 : ℝ))
      ((hu_meas.aestronglyMeasurable.sub
        ((stronglyMeasurable_condExp (m := mH)).mono hmH).aestronglyMeasurable).pow 2) ?_
    filter_upwards [hce_bdd] with x hce
    have he_abs : |e x| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hu_bdd x])
    rcases abs_le.mp he_abs with ⟨he_lo, he_hi⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hd2_int : Integrable (fun x => (d x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const ((1 + B) ^ 2))
      (((hd_sm.mono hmH).aestronglyMeasurable).pow 2) ?_
    filter_upwards [hce_bdd] with x hce
    have hd_abs : |d x| ≤ 1 + B :=
      (abs_sub _ _).trans (by linarith [hv_bdd x])
    rcases abs_le.mp hd_abs with ⟨hd_lo, hd_hi⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hed_int : Integrable (fun x => e x * d x) μ := by
    refine Integrable.mono' (integrable_const (2 * (1 + B)))
      ((hu_meas.aestronglyMeasurable.sub
        ((stronglyMeasurable_condExp (m := mH)).mono hmH).aestronglyMeasurable).mul
        (hd_sm.mono hmH).aestronglyMeasurable) ?_
    filter_upwards [hce_bdd] with x hce
    have he_abs : |e x| ≤ 2 := (abs_sub _ _).trans (by linarith [hu_bdd x])
    have hd_abs : |d x| ≤ 1 + B := (abs_sub _ _).trans (by linarith [hv_bdd x])
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul he_abs hd_abs (abs_nonneg _) (by positivity)
  have he_int : Integrable e μ := hu_int.sub integrable_condExp
  have hpull : μ[(fun x => e x * d x) | mH] =ᵐ[μ] (fun x => (μ[e | mH]) x * d x) :=
    condExp_mul_of_stronglyMeasurable_right hd_sm hed_int he_int
  have hce_e : μ[e | mH] =ᵐ[μ] 0 := by
    have he_eq : e = u - μ[u | mH] := rfl
    have hsub := condExp_sub hu_int (integrable_condExp (μ := μ) (m := mH) (f := u)) mH
    have htow := condExp_condExp_of_le (f := u) (μ := μ) le_rfl hmH
    filter_upwards [hsub, htow] with x hx1 hx2
    change (μ[e | mH]) x = 0
    rw [he_eq, hx1, Pi.sub_apply, hx2, sub_self]
  have horth : ∫ x, e x * d x ∂μ = 0 := by
    rw [← integral_condExp hmH]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hce_e] with x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, zero_mul]
  have hpt : (fun x => (u x - v x) ^ 2) =
      (fun x => ((e x) ^ 2 + 2 * (e x * d x)) + (d x) ^ 2) := by
    ext x; dsimp only [e, d]; ring
  have hint_split : ∫ x, (((e x) ^ 2 + 2 * (e x * d x)) + (d x) ^ 2) ∂μ =
      (∫ x, (e x) ^ 2 ∂μ + 2 * ∫ x, e x * d x ∂μ) + ∫ x, (d x) ^ 2 ∂μ := by
    have h1 := integral_add (he2_int.add (hed_int.const_mul 2)) hd2_int
    have h2 := integral_add he2_int (hed_int.const_mul 2)
    have h3 := integral_const_mul (2 : ℝ) (fun x => e x * d x) (μ := μ)
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, h2, h3]
  rw [hpt, hint_split, horth, mul_zero, add_zero]
  have hd2_nn : 0 ≤ ∫ x, (d x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (d x)
  linarith

/-- `L^2` orthogonal projection inequality for complex conditional expectation. -/
private lemma complex_condExp_l2_le {X : Type*}
    (mH : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hmH : mH ≤ mX)
    (g : X → ℂ) (hg_meas : Measurable g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1)
    (s : X → ℂ) (hs_sm : StronglyMeasurable[mH] s)
    (δ : ℝ) (hδ : 0 ≤ δ) (hs_err : ∀ x, ‖g x - s x‖ ≤ δ) :
    ∫ x, ‖g x - (μ[g | mH]) x‖ ^ 2 ∂μ ≤ δ ^ 2 := by
  have hg_int : Integrable g μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hg_bdd)
  have hre_comm : (fun x => ((μ[g | mH]) x).re) =ᵐ[μ] μ[(fun x => (g x).re) | mH] :=
    Complex.reCLM.comp_condExp_comm hg_int
  have him_comm : (fun x => ((μ[g | mH]) x).im) =ᵐ[μ] μ[(fun x => (g x).im) | mH] :=
    Complex.imCLM.comp_condExp_comm hg_int
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hs_bdd : ∀ x, ‖s x‖ ≤ 1 + δ := by
    intro x
    have h1 : ‖s x‖ ≤ ‖g x‖ + ‖g x - s x‖ := by
      calc
        ‖s x‖ = ‖g x - (g x - s x)‖ := by ring_nf
        _ ≤ ‖g x‖ + ‖g x - s x‖ := norm_sub_le _ _
    linarith [hg_bdd x, hs_err x]
  have hre_le := real_condExp_l2_le (μ := μ) mH hmH
    (fun x => (g x).re) (Complex.continuous_re.measurable.comp hg_meas)
    (fun x => (Complex.abs_re_le_norm (g x)).trans (hg_bdd x))
    (fun x => (s x).re) (Complex.continuous_re.comp_stronglyMeasurable hs_sm)
    (1 + δ) (by linarith) (fun x => (Complex.abs_re_le_norm (s x)).trans (hs_bdd x))
  have him_le := real_condExp_l2_le (μ := μ) mH hmH
    (fun x => (g x).im) (Complex.continuous_im.measurable.comp hg_meas)
    (fun x => (Complex.abs_im_le_norm (g x)).trans (hg_bdd x))
    (fun x => (s x).im) (Complex.continuous_im.comp_stronglyMeasurable hs_sm)
    (1 + δ) (by linarith) (fun x => (Complex.abs_im_le_norm (s x)).trans (hs_bdd x))
  have hae_lhs : (fun x => ‖g x - (μ[g | mH]) x‖ ^ 2) =ᵐ[μ]
      (fun x => ((g x).re - (μ[(fun y => (g y).re) | mH]) x) ^ 2 +
        ((g x).im - (μ[(fun y => (g y).im) | mH]) x) ^ 2) := by
    filter_upwards [hre_comm, him_comm] with x hre him
    rw [hnorm_sq]
    simp [hre, him]
  have hc1_real : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const (1 : ℝ)
  have hre_diff_int : Integrable (fun x => ((g x).re - (s x).re) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (δ ^ 2))
      (((Complex.continuous_re.measurable.comp hg_meas).aestronglyMeasurable.sub
        ((Complex.continuous_re.comp_stronglyMeasurable hs_sm).mono hmH).aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    have habs : |(g x).re - (s x).re| ≤ δ :=
      (Complex.abs_re_le_norm (g x - s x)).trans (hs_err x)
    rcases abs_le.mp habs with ⟨h1, h2⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have him_diff_int : Integrable (fun x => ((g x).im - (s x).im) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (δ ^ 2))
      (((Complex.continuous_im.measurable.comp hg_meas).aestronglyMeasurable.sub
        ((Complex.continuous_im.comp_stronglyMeasurable hs_sm).mono hmH).aestronglyMeasurable).pow 2) ?_
    filter_upwards with x
    have habs : |(g x).im - (s x).im| ≤ δ :=
      (Complex.abs_im_le_norm (g x - s x)).trans (hs_err x)
    rcases abs_le.mp habs with ⟨h1, h2⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hre_ce_int : Integrable (fun x => ((g x).re - (μ[(fun y => (g y).re) | mH]) x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (4 : ℝ))
      (((Complex.continuous_re.measurable.comp hg_meas).aestronglyMeasurable.sub
        ((stronglyMeasurable_condExp (m := mH)).mono hmH).aestronglyMeasurable).pow 2) ?_
    have hgb_re : ∀ x, |(g x).re| ≤ 1 := fun x => (Complex.abs_re_le_norm (g x)).trans (hg_bdd x)
    have hre_int : Integrable (fun y => (g y).re) μ := (Complex.reCLM.integrable_comp hg_int)
    have hce_b : ∀ᵐ x ∂μ, |(μ[(fun y => (g y).re) | mH]) x| ≤ 1 := by
      filter_upwards [norm_condExp_le (m := mH) (fun y => (g y).re),
        condExp_mono (m := mH) hre_int.norm hc1_real
          (Filter.Eventually.of_forall fun x => by
            dsimp only; rw [Real.norm_eq_abs]; exact hgb_re x),
        Filter.Eventually.of_forall (congr_fun (condExp_const (μ := μ) hmH (1 : ℝ)))] with x h1 h2 h3
      rw [← Real.norm_eq_abs]; exact h1.trans (h2.trans_eq h3)
    filter_upwards [hce_b] with x hce
    have habs : |(g x).re - (μ[(fun y => (g y).re) | mH]) x| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hgb_re x])
    rcases abs_le.mp habs with ⟨h1, h2⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have him_ce_int : Integrable (fun x => ((g x).im - (μ[(fun y => (g y).im) | mH]) x) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (4 : ℝ))
      (((Complex.continuous_im.measurable.comp hg_meas).aestronglyMeasurable.sub
        ((stronglyMeasurable_condExp (m := mH)).mono hmH).aestronglyMeasurable).pow 2) ?_
    have hgb_im : ∀ x, |(g x).im| ≤ 1 := fun x => (Complex.abs_im_le_norm (g x)).trans (hg_bdd x)
    have him_int : Integrable (fun y => (g y).im) μ := (Complex.imCLM.integrable_comp hg_int)
    have hce_b : ∀ᵐ x ∂μ, |(μ[(fun y => (g y).im) | mH]) x| ≤ 1 := by
      filter_upwards [norm_condExp_le (m := mH) (fun y => (g y).im),
        condExp_mono (m := mH) him_int.norm hc1_real
          (Filter.Eventually.of_forall fun x => by
            dsimp only; rw [Real.norm_eq_abs]; exact hgb_im x),
        Filter.Eventually.of_forall (congr_fun (condExp_const (μ := μ) hmH (1 : ℝ)))] with x h1 h2 h3
      rw [← Real.norm_eq_abs]; exact h1.trans (h2.trans_eq h3)
    filter_upwards [hce_b] with x hce
    have habs : |(g x).im - (μ[(fun y => (g y).im) | mH]) x| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [hgb_im x])
    rcases abs_le.mp habs with ⟨h1, h2⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  calc
    ∫ x, ‖g x - (μ[g | mH]) x‖ ^ 2 ∂μ
      = ∫ x, (((g x).re - (μ[(fun y => (g y).re) | mH]) x) ^ 2 +
          ((g x).im - (μ[(fun y => (g y).im) | mH]) x) ^ 2) ∂μ :=
        integral_congr_ae hae_lhs
    _ = (∫ x, ((g x).re - (μ[(fun y => (g y).re) | mH]) x) ^ 2 ∂μ) +
          ∫ x, ((g x).im - (μ[(fun y => (g y).im) | mH]) x) ^ 2 ∂μ :=
        integral_add hre_ce_int him_ce_int
    _ ≤ (∫ x, ((g x).re - (s x).re) ^ 2 ∂μ) + ∫ x, ((g x).im - (s x).im) ^ 2 ∂μ :=
        add_le_add hre_le him_le
    _ = ∫ x, ‖g x - s x‖ ^ 2 ∂μ := by
        rw [← integral_add hre_diff_int him_diff_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hnorm_sq (g x - s x)]
        simp
    _ ≤ ∫ _x : X, δ ^ 2 ∂μ := by
        refine integral_mono_ae ((hre_diff_int.add him_diff_int).congr
          (Filter.Eventually.of_forall fun x => by
            dsimp only [Pi.add_apply]
            rw [hnorm_sq (g x - s x)]
            simp))
          (integrable_const (δ ^ 2)) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        nlinarith [hs_err x, norm_nonneg (g x - s x)]
    _ = δ ^ 2 := by simp

/-- Every entry of a unitary matrix `U ∈ U(d_0)` has norm at most `1`. -/
private lemma unitaryGroup_entry_norm_le_one {d0 : ℕ}
    (U : Matrix.unitaryGroup (Fin d0) ℂ) (a b : Fin d0) :
    ‖U.1 a b‖ ≤ 1 := by
  have hU : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have haa : ((U.1 * star U.1) a a).re = 1 := by
    rw [hU]; simp
  rw [Matrix.mul_apply] at haa
  have hsum : (∑ c : Fin d0, U.1 a c * (star U.1) c a).re = ∑ c : Fin d0, ‖U.1 a c‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj']
    norm_cast
  rw [hsum] at haa
  have hsq : ‖U.1 a b‖ ^ 2 ≤ 1 := by
    rw [← haa]
    exact Finset.single_le_sum (fun c _ => sq_nonneg ‖U.1 a c‖) (Finset.mem_univ b)
  nlinarith [norm_nonneg (U.1 a b)]

private lemma finset_norm_prod_le_one {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℂ) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, g i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, norm_mul]
    calc
      ‖g a‖ * ‖∏ i ∈ t, g i‖ ≤ 1 * 1 :=
        mul_le_mul (hg a (Finset.mem_insert_self a t))
          (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Pointwise bound `≤ 1` and single-slot difference bound for `twistedPolyProd`. -/
private lemma twistedPolyProd_bounds {X : Type*} [MeasurableSpace X] {r k : ℕ}
    {μ : Measure X} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfb : ∀ m x, ‖f m x‖ ≤ 1) (h : X → ℂ) (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f x n‖ ≤ 1 ∧
    ‖twistedPolyProd T P l optA f x n -
        twistedPolyProd T P l optA (Function.update f l h) x n‖ ≤
      ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ := by
  have hrest_le : ‖∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x)‖ ≤ 1 :=
    finset_norm_prod_le_one _ _ (fun m _ => hfb m _)
  have hpoly_bdd : ‖polyProd T.act P f x n‖ ≤ 1 :=
    finset_norm_prod_le_one _ _ (fun m _ => hfb m _)
  have hpoly_diff : ‖polyProd T.act P f x n -
      polyProd T.act P (Function.update f l h) x n‖ ≤
      ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ := by
    unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have herase_eq : (∏ m ∈ Finset.univ.erase l,
        (Function.update f l h) m (T.act (evalPolyVec (P m) n) x)) =
        ∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [Function.update_self, herase_eq, ← sub_mul, norm_mul]
    calc
      ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ *
          ‖∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x)‖
        ≤ ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      _ = ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ := mul_one _
  cases optA with
  | none =>
    exact ⟨hpoly_bdd, hpoly_diff⟩
  | some C =>
    dsimp only [twistedPolyProd]
    let u_entry : ℂ := (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
      (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b
    have hu_le : ‖u_entry‖ ≤ 1 := unitaryGroup_entry_norm_le_one _ C.a C.b
    constructor
    · rw [norm_mul]
      calc
        ‖u_entry‖ * ‖polyProd T.act P f x n‖ ≤ 1 * 1 :=
          mul_le_mul hu_le hpoly_bdd (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [← mul_sub, norm_mul]
      calc
        ‖u_entry‖ * ‖polyProd T.act P f x n - polyProd T.act P (Function.update f l h) x n‖
          ≤ 1 * ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ :=
            mul_le_mul hu_le hpoly_diff (norm_nonneg _) zero_le_one
        _ = ‖f l (T.act (evalPolyVec (P l) n) x) - h (T.act (evalPolyVec (P l) n) x)‖ := one_mul _

/-- Every nilsequence is uniformly bounded on `n ≥ 1`. -/
private lemma exists_bound_of_isAnyNilsequence {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ W : ℝ, 0 < W ∧ ∀ n : ℕ, 1 ≤ n → ‖w n‖ ≤ W := by
  rcases hw with ⟨s, _, hnil⟩
  obtain ⟨u, hbasic, hclose⟩ := hnil 1 zero_lt_one
  rcases hbasic with ⟨d, N_grp, _, _, _, _, _, _, Γ, _, _, _, F, τ, x₀, _, hu_eq⟩
  refine ⟨‖F‖ + 1, by positivity, fun n hn => ?_⟩
  have hun : ‖u n‖ ≤ ‖F‖ := by
    rw [hu_eq n]
    exact F.norm_coe_le_norm _
  have hwn : ‖w n‖ ≤ ‖u n‖ + ‖w n - u n‖ := by
    calc
      ‖w n‖ = ‖u n + (w n - u n)‖ := by ring_nf
      _ ≤ ‖u n‖ + ‖w n - u n‖ := norm_add_le _ _
  linarith [hclose n hn]

/-- If `∑' j : ℕ, E j < ⊤` in `ℝ≥0∞`, then `(E j).toReal → 0` as `j → ∞`. -/
private lemma tendsto_toReal_zero_of_tsum_lt_top {E : ℕ → ℝ≥0∞} (hfin : (∑' j : ℕ, E j) < ⊤) :
    Tendsto (fun j : ℕ => (E j).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := (∑' j : ℕ, E j).toReal
  let S_bad : Set ℕ := { j : ℕ | ENNReal.ofReal ε ≤ E j }
  have hS_fin : S_bad.Finite := by
    by_contra hinf
    let m : ℕ := ⌊L / ε⌋₊ + 1
    obtain ⟨F_sub, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf m
    have hsum_le : (∑ j ∈ F_sub, E j) ≤ ∑' j : ℕ, E j := sum_le_tsum F_sub
    have hlow : (m : ℝ≥0∞) * ENNReal.ofReal ε ≤ ∑ j ∈ F_sub, E j := by
      calc
        (m : ℝ≥0∞) * ENNReal.ofReal ε
          = ∑ _j ∈ F_sub, ENNReal.ofReal ε := by
              rw [Finset.sum_const, hF_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ F_sub, E j := Finset.sum_le_sum fun j hj => hF_sub hj
    have hlt_top : (m : ℝ≥0∞) * ENNReal.ofReal ε < ⊤ := (hlow.trans hsum_le).trans_lt hfin
    have htoReal : ((m : ℝ≥0∞) * ENNReal.ofReal ε).toReal ≤ L :=
      ENNReal.toReal_mono hfin.ne (hlow.trans hsum_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hε.le] at htoReal
    have hm_gt : L / ε < (m : ℝ) := by
      dsimp only [m]; push_cast; exact Nat.lt_floor_add_one (L / ε)
    have hm_mul : L < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
    linarith
  let N₀ : ℕ := hS_fin.toFinset.sup id + 1
  refine ⟨N₀, fun j hj => ?_⟩
  have hj_not : j ∉ S_bad := by
    intro hmem
    have hle : j ≤ hS_fin.toFinset.sup id :=
      Finset.le_sup (f := id) (hS_fin.mem_toFinset.mpr hmem)
    omega
  have hEj_ne : E j ≠ ⊤ := ((le_tsum E j).trans_lt hfin).ne
  have htr_lt : (E j).toReal < ε := by
    by_contra hge
    push Not at hge
    exact hj_not ((ENNReal.ofReal_le_ofReal hge).trans_eq (ENNReal.ofReal_toReal hEj_ne))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact htr_lt

/-- `gowersNorm q N a` is always nonnegative. -/
private lemma gowersNorm_nonneg_ep (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (le_max_left 0 _) _

/-- `pinskerG A F` is always a sub-`σ`-algebra of `mX`. -/
private lemma pinskerG_le_mX {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} (A : MPAction G X μ) (F : ℕ → Finset G) :
    pinskerG A F ≤ mX := by
  unfold pinskerG
  split_ifs
  · exact le_rfl
  · exact iSup₂_le fun Q _ => Q.sigma_le

end Corollary3

/-- Corollary 3 (`cor:pinsker`), Part 1: Unconditional `G`-Pinsker reduction for arbitrary
polynomial multiple ergodic averages whenever `T^{lead(P_l)}` and `T^{lead(P_l - P_m)}`
(`m ≠ l`) have infinite order in `G`. -/
private theorem corollary_3_pinsker_reduction_bdd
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
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (hfl_pinsker : μ[f l | pinskerG A F] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  intro T
  -- Step 1: Structure `G ≃+ (Fin r₁ → ℤ) × F_tor` with `Fintype F_tor`, `1 ≤ r₁`, `¬ Finite G`
  obtain ⟨r₁, F_tor, instGRP, instFIN, ⟨iso⟩⟩ := fg_group_structure G
  let _ : AddCommGroup F_tor := instGRP
  let _ : Fintype F_tor := instFIN
  let g_l : G := ∑ c : Fin r, leadPolyVec (P l) c • T_gens c
  have hv_l_ne : (iso g_l).1 ≠ 0 := fst_ne_zero_of_addOrderOf_eq_zero iso hord_l
  have hr₁ : 1 ≤ r₁ := by
    by_contra h0
    have hr0 : r₁ = 0 := by omega
    subst hr0
    exact hv_l_ne (Subsingleton.elim _ _)
  have hnot_fin : ¬ Finite G := by
    intro hfin
    have _ : Finite G := hfin
    exact (addOrderOf_eq_zero_iff.mp hord_l) (isOfFinAddOrder_of_finite g_l)
  -- Step 2: Construct surjective `φ₁ : ℤ^{r₁} →+ ℤ` and polynomially `l`-transverse `φ : G →+ ℤ`
  let π₁ : G →+ (Fin r₁ → ℤ) := (AddMonoidHom.fst (Fin r₁ → ℤ) F_tor).comp iso.toAddMonoidHom
  let S_vecs : List (Fin r₁ → ℤ) :=
    π₁ g_l :: ((Finset.univ.erase l).toList.map
      (fun m => π₁ (∑ c : Fin r, leadPolyVec (P l - P m) c • T_gens c)))
  have hS_ne : ∀ v ∈ S_vecs, v ≠ 0 := by
    intro v hv
    simp only [S_vecs, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_erase] at hv
    rcases hv with rfl | ⟨m, ⟨hml, _⟩, rfl⟩
    · exact hv_l_ne
    · exact fst_ne_zero_of_addOrderOf_eq_zero iso (hord_diff m hml)
  obtain ⟨φ₁, hφ₁_surj, hφ₁_avoid⟩ := exists_surjective_hom_avoiding hr₁ S_vecs hS_ne
  let φ : G →+ ℤ := φ₁.comp π₁
  have hφ_trans : IsPolyTransverse P l (pullbackHom φ T_gens) := by
    refine ⟨?_, hPl, fun m hml => ⟨?_, hdiff m hml⟩⟩
    · apply natDegree_compHom_eq_degPolyVec
      change φ (∑ c : Fin r, leadPolyVec (P l) c • T_gens c) ≠ 0
      exact hφ₁_avoid (π₁ g_l) (List.mem_cons_self ..)
    · apply natDegree_compHom_eq_degPolyVec
      change φ (∑ c : Fin r, leadPolyVec (P l - P m) c • T_gens c) ≠ 0
      refine hφ₁_avoid _ (List.mem_cons_of_mem _ ?_)
      exact List.mem_map.mpr ⟨m, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ m⟩), rfl⟩
  -- Step 3: `G₁`-action `T₁` and `pinskerZr T₁ ≤ pinskerG A F`
  let T₁ : ZrAction r₁ X μ :=
    { act := fun v x => A.act (iso.symm (v, 0)) x
      act_zero := fun x => by
        have h00 : ((0 : Fin r₁ → ℤ), (0 : F_tor)) = 0 := rfl
        rw [h00, map_zero, A.act_zero]
      act_add := fun v w x => by
        have hadd : (v + w, (0 : F_tor)) = (v, (0 : F_tor)) + (w, (0 : F_tor)) :=
          Prod.ext rfl (add_zero 0).symm
        rw [hadd, map_add, A.act_add]
      mp := fun v => A.mp (iso.symm (v, 0)) }
  have hpinsker_le : pinskerZr T₁ ≤ pinskerG A F :=
    pinskerZr_le_pinskerG hr₁ hnot_fin iso A F hF
  -- Step 4: Quantize `f l` at scale `2^{-j}`, saturate under `F_tor`, build `CF_j`, and clip `E[f l | CF_j.top]`
  let S_tor : Finset G := (Finset.univ : Finset F_tor).image (fun a => iso.symm (0, a))
  have hex_hj : ∀ j : ℕ, ∃ h : X → ℂ,
      Measurable h ∧ (∀ x, ‖h x‖ ≤ 1) ∧
      (∫ x, ‖f l x - h x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ j) ∧
      (∀ᵐ x ∂μ,
        (∀ q : ℕ, 1 ≤ q →
          Tendsto (fun N : ℕ =>
            gowersNorm q N (twistedPolyProd T P l optA (Function.update f l h) x)) atTop (𝓝 0)) ∧
        (∀ w : ℕ → ℂ, IsAnyNilsequence w →
          Tendsto (fun N : ℕ =>
            weightedAvg N w (twistedPolyProd T P l optA (Function.update f l h) x)) atTop (𝓝 0))) := by
    intro j
    obtain ⟨Q_j, s_j, hs_j_sm, hs_j_err⟩ :=
      exists_complex_partition_approx (f l) (hfm l) (hfb l) j
    let Q'_j : MeasPartition mX := joinAlongList A Q_j S_tor.toList
    have hQj_le_Q'j : Q_j.sigma ≤ Q'_j.sigma := by
      dsimp only [Q'_j]
      rw [sigma_joinAlongList]
      have h0_mem : iso.symm (0, (0 : F_tor)) ∈ S_tor.toList :=
        Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      have hact0 : A.act (iso.symm (0, (0 : F_tor))) = id := by
        ext x
        have h00 : ((0 : Fin r₁ → ℤ), (0 : F_tor)) = 0 := rfl
        rw [h00, map_zero, A.act_zero]
        rfl
      refine le_trans ?_ (le_iSup₂_of_le (iso.symm (0, 0)) h0_mem le_rfl)
      rw [hact0, MeasurableSpace.comap_id]
    have hQ'j_inv : ∀ b : F_tor, Q'_j.sigma.comap (A.act (iso.symm (0, b))) = Q'_j.sigma := by
      intro b
      dsimp only [Q'_j]
      simp_rw [sigma_joinAlongList, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup₂_le fun g hgL => ?_
        rcases Finset.mem_image.mp (Finset.mem_toList.mp hgL) with ⟨a, _, rfl⟩
        have hab_mem : iso.symm (0, a + b) ∈ S_tor.toList :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (a + b)))
        have hact : A.act (iso.symm (0, a)) ∘ A.act (iso.symm (0, b)) =
            A.act (iso.symm (0, a + b)) := by
          ext x; simp [Function.comp, ← A.act_add, ← map_add]
        rw [hact]
        exact le_iSup₂_of_le _ hab_mem le_rfl
      · refine iSup₂_le fun g hgL => ?_
        rcases Finset.mem_image.mp (Finset.mem_toList.mp hgL) with ⟨a, _, rfl⟩
        have hab_mem : iso.symm (0, a - b) ∈ S_tor.toList :=
          Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (a - b)))
        have hact : A.act (iso.symm (0, a - b)) ∘ A.act (iso.symm (0, b)) =
            A.act (iso.symm (0, a)) := by
          ext x; simp [Function.comp, ← A.act_add, ← map_add]
        refine le_trans ?_ (le_iSup₂_of_le _ hab_mem le_rfl)
        rw [hact]
    let CF_j : CovariantFiltration A φ :=
      { F := fun m => halfSpaceSigma T₁ φ₁ Q'_j m
        le_ambient := fun m => by
          unfold halfSpaceSigma
          exact iSup₂_le fun v _ => comap_act_le_mX Q'_j.sigma T₁ v Q'_j.sigma_le
        mono := fun m₁ m₂ h12 => by
          unfold halfSpaceSigma
          exact iSup₂_le fun v hv => le_iSup₂_of_le v (hv.trans h12) le_rfl
        covariant := fun g m => by
          unfold halfSpaceSigma
          simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          let v₀ : Fin r₁ → ℤ := (iso g).1
          let b₀ : F_tor := (iso g).2
          have hg_eq : g = iso.symm (v₀, 0) + iso.symm (0, b₀) := by
            rw [← map_add]
            have hp : (v₀, (0 : F_tor)) + (0, b₀) = iso g := by simp [v₀, b₀]
            rw [hp, iso.symm_apply_apply]
          have hφg : φ g = φ₁ v₀ := rfl
          have hterm_eq : ∀ v : Fin r₁ → ℤ,
              Q'_j.sigma.comap (T₁.act v ∘ A.act g) = Q'_j.sigma.comap (T₁.act (v + v₀)) := by
            intro v
            have hcomp : T₁.act v ∘ A.act g = A.act (iso.symm (0, b₀)) ∘ T₁.act (v + v₀) := by
              ext x
              dsimp only [T₁, Function.comp]
              rw [hg_eq, ← A.act_add, ← A.act_add]
              congr 1
              rw [← map_add, ← map_add, ← map_add]
              congr 1
              refine Prod.ext ?_ ?_
              · change v + (v₀ + 0) = 0 + (v + v₀); abel
              · change (0 : F_tor) + (0 + b₀) = b₀ + 0; abel
            rw [hcomp, ← MeasurableSpace.comap_comp, hQ'j_inv b₀]
          simp_rw [hterm_eq, hφg]
          apply le_antisymm
          · refine iSup₂_le fun v hv => ?_
            have hvv : φ₁ (v + v₀) ≤ m + φ₁ v₀ := by rw [map_add]; linarith
            exact le_iSup₂_of_le (v + v₀) hvv le_rfl
          · refine iSup₂_le fun w hw => ?_
            have hvw : φ₁ (w - v₀) ≤ m := by rw [map_sub]; linarith
            have hsub : w - v₀ + v₀ = w := sub_add_cancel w v₀
            refine le_trans ?_ (le_iSup₂_of_le (w - v₀) hvw le_rfl)
            rw [hsub] }
    have hCF_top_le : CF_j.top ≤ mX := iSup_le CF_j.le_ambient
    have hCF_tail_le_top : CF_j.tail ≤ CF_j.top :=
      (iInf_le _ 0).trans (le_iSup (fun m => CF_j.F m) 0)
    have hCF_tail_pinsker : CF_j.tail ≤ pinskerG A F :=
      (lemma_11_halfspace_tail_pinsker hr₁ T₁ φ₁ hφ₁_surj Q'_j).trans hpinsker_le
    have hQj_le_top : Q_j.sigma ≤ CF_j.top := by
      refine hQj_le_Q'j.trans (le_trans ?_ (le_iSup (fun m => CF_j.F m) 0))
      dsimp only [CF_j, halfSpaceSigma]
      have hact0 : T₁.act 0 = id := by ext x; simp [T₁.act_zero]
      refine le_trans ?_ (le_iSup₂_of_le (0 : Fin r₁ → ℤ) (by simp) le_rfl)
      rw [hact0, MeasurableSpace.comap_id]
    -- Clipped conditional expectation `h`
    let raw_ce : X → ℂ := μ[f l | CF_j.top]
    let good_set : Set X := { x : X | ‖raw_ce x‖ ≤ 1 }
    let h : X → ℂ := good_set.indicator raw_ce
    have hraw_meas_top : @Measurable X ℂ CF_j.top _ raw_ce :=
      (stronglyMeasurable_condExp (m := CF_j.top)).measurable
    have hnorm_raw_top : @Measurable X ℝ CF_j.top _ (fun x => ‖raw_ce x‖) :=
      continuous_norm.measurable.comp hraw_meas_top
    have hgood_meas_top : MeasurableSet[CF_j.top] good_set :=
      hnorm_raw_top measurableSet_Iic
    have hh_meas_top : @Measurable X ℂ CF_j.top _ h :=
      hraw_meas_top.indicator hgood_meas_top
    have hh_meas : Measurable h := hh_meas_top.mono hCF_top_le le_rfl
    have hh_bdd : ∀ x, ‖h x‖ ≤ 1 := by
      intro x
      dsimp only [h]
      by_cases hx : x ∈ good_set
      · rw [Set.indicator_of_mem hx]; exact hx
      · rw [Set.indicator_of_notMem hx]; simp
    have hfl_int : Integrable (f l) μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hfm l).aestronglyMeasurable
        (Filter.Eventually.of_forall (hfb l))
    have hc1_top : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const (1 : ℝ)
    have hh_ae_raw : h =ᵐ[μ] raw_ce := by
      have : SigmaFinite (μ.trim hCF_top_le) := inferInstance
      filter_upwards [norm_condExp_le (m := CF_j.top) (f l),
        condExp_mono (m := CF_j.top) hfl_int.norm hc1_top
          (Filter.Eventually.of_forall (hfb l)),
        Filter.Eventually.of_forall (congr_fun (condExp_const (μ := μ) hCF_top_le (1 : ℝ)))] with x h1 h2 h3
      have hle1 : x ∈ good_set := h1.trans (h2.trans_eq h3)
      exact Set.indicator_of_mem hle1 raw_ce
    have hh_tail : μ[h | CF_j.tail] =ᵐ[μ] 0 := by
      have : SigmaFinite (μ.trim hCF_top_le) := inferInstance
      have hpinsker_mX : pinskerG A F ≤ mX := pinskerG_le_mX A F
      have : SigmaFinite (μ.trim hpinsker_mX) := inferInstance
      calc
        μ[h | CF_j.tail]
          =ᵐ[μ] μ[raw_ce | CF_j.tail] := condExp_congr_ae hh_ae_raw
        _ =ᵐ[μ] μ[f l | CF_j.tail] := condExp_condExp_of_le hCF_tail_le_top hCF_top_le
        _ =ᵐ[μ] μ[μ[f l | pinskerG A F] | CF_j.tail] :=
            (condExp_condExp_of_le hCF_tail_pinsker hpinsker_mX).symm
        _ =ᵐ[μ] μ[(0 : X → ℂ) | CF_j.tail] := condExp_congr_ae hfl_pinsker
        _ = 0 := condExp_zero
    have hl2_raw : ∫ x, ‖f l x - raw_ce x‖ ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ j) ^ 2 :=
      complex_condExp_l2_le CF_j.top hCF_top_le (f l) (hfm l) (hfb l) s_j
        (hs_j_sm.mono hQj_le_top) ((1 / 2 : ℝ) ^ j) (by positivity) hs_j_err
    have hl2_h : ∫ x, ‖f l x - h x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) ^ j := by
      have hae_sq : (fun x => ‖f l x - h x‖ ^ 2) =ᵐ[μ] (fun x => ‖f l x - raw_ce x‖ ^ 2) := by
        filter_upwards [hh_ae_raw] with x hx; rw [hx]
      rw [integral_congr_ae hae_sq]
      refine hl2_raw.trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    let f_upd : Fin k → X → ℂ := Function.update f l h
    have hf_upd_m : ∀ m, Measurable (f_upd m) := by
      intro m; dsimp only [f_upd]
      by_cases hml : m = l
      · subst hml; rw [Function.update_self]; exact hh_meas
      · rw [Function.update_of_ne hml]; exact hfm m
    have hf_upd_b : ∀ m x, ‖f_upd m x‖ ≤ 1 := by
      intro m x; dsimp only [f_upd]
      by_cases hml : m = l
      · subst hml; rw [Function.update_self]; exact hh_bdd x
      · rw [Function.update_of_ne hml]; exact hfb m x
    have hf_upd_top : @Measurable X ℂ CF_j.top _ (f_upd l) := by
      dsimp only [f_upd]; rw [Function.update_self]; exact hh_meas_top
    have hf_upd_tail : μ[f_upd l | CF_j.tail] =ᵐ[μ] 0 := by
      dsimp only [f_upd]; rw [Function.update_self]; exact hh_tail
    have hf_upd_lp : ∀ m, MemLp (f_upd m) ⊤ μ := fun m =>
      memLp_top_of_bound (hf_upd_m m).aestronglyMeasurable 1 (Eventually.of_forall (hf_upd_b m))
    have hthm2b := theorem_2_b_halfspace_reduction hHK hMST hr hk A T_gens P l φ hφ_trans CF_j
      optA f_upd hf_upd_lp hf_upd_top hf_upd_tail
    exact ⟨h, hh_meas, hh_bdd, hl2_h, hthm2b⟩
  choose h_seq hh_meas hh_bdd hh_l2 hh_conv using hex_hj
  -- Step 5: Maximal-function transfer via `lemma_7_d_maximal_transfer` and `lemma_7_b_asym_stability`
  obtain ⟨C_max, hC_pos, hmax_ineq⟩ := lemma_7_d_maximal_transfer hMST hr (degPolyVec (P l))
  let err (j : ℕ) (z : X) : ℝ := ‖f l z - h_seq j z‖
  let avg_err (j N : ℕ) (x : X) : ℝ :=
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err j (T.act (evalPolyVec (P l) n) x)|
  let E_max (j : ℕ) (x : X) : ℝ≥0∞ :=
    ⨆ (k_idx : ℕ), ENNReal.ofReal ((avg_err j (k_idx + 1) x) ^ 2)
  have hE_meas : ∀ j : ℕ, Measurable (E_max j) := by
    intro j
    refine Measurable.iSup fun k_idx => ?_
    refine ENNReal.measurable_ofReal.comp ((Measurable.const_mul ?_ _).pow_const 2)
    refine Finset.measurable_sum _ fun n _ => ?_
    exact continuous_abs.measurable.comp
      ((continuous_norm.measurable.comp ((hfm l).sub (hh_meas j))).comp
        (T.mp (evalPolyVec (P l) n)).measurable)
  have hE_lintegral : ∀ j : ℕ,
      ∫⁻ x, E_max j x ∂μ ≤ ENNReal.ofReal (C_max ^ 2 * (1 / 4 : ℝ) ^ j) := by
    intro j
    let diff_fn : X → ℂ := fun z => f l z - h_seq j z
    have hdiff_m : Measurable diff_fn := (hfm l).sub (hh_meas j)
    have hdiff_lp : MemLp diff_fn 2 μ := by
      refine MemLp.of_bound hdiff_m.aestronglyMeasurable 2 (Eventually.of_forall fun z => ?_)
      exact (norm_sub_le _ _).trans (by linarith [hfb l z, hh_bdd j z])
    have hpt_le : ∀ x : X, E_max j x ≤
        (⨆ (N : ℕ) (_ : 1 ≤ N),
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖diff_fn (T.act (evalPolyVec (P l) n) x)‖)) ^ 2 := by
      intro x
      refine iSup_le fun k_idx => ?_
      let N : ℕ := k_idx + 1
      have hN : 1 ≤ N := Nat.succ_pos k_idx
      have havg_nn : 0 ≤ avg_err j N x := by
        dsimp only [avg_err]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have havg_eq : avg_err j N x =
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖diff_fn (T.act (evalPolyVec (P l) n) x)‖ := by
        dsimp only [avg_err, err, diff_fn]
        congr 1; refine Finset.sum_congr rfl fun n _ => abs_norm _
      rw [havg_eq, ENNReal.ofReal_pow (by rwa [← havg_eq])]
      have hle_sup : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖diff_fn (T.act (evalPolyVec (P l) n) x)‖) ≤
          ⨆ (M : ℕ) (_ : 1 ≤ M), ENNReal.ofReal ((M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
            ‖diff_fn (T.act (evalPolyVec (P l) n) x)‖) :=
        le_iSup₂_of_le N hN le_rfl
      gcongr
    calc
      ∫⁻ x, E_max j x ∂μ
        ≤ ∫⁻ x, (⨆ (N : ℕ) (_ : 1 ≤ N),
            ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖diff_fn (T.act (evalPolyVec (P l) n) x)‖)) ^ 2 ∂μ :=
          lintegral_mono hpt_le
      _ ≤ ENNReal.ofReal (C_max ^ 2 * ∫ z, ‖diff_fn z‖ ^ 2 ∂μ) :=
          hmax_ineq T (P l) le_rfl diff_fn hdiff_m hdiff_lp
      _ ≤ ENNReal.ofReal (C_max ^ 2 * (1 / 4 : ℝ) ^ j) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hh_l2 j) (sq_nonneg C_max))
  have htsum_fin : (∫⁻ x, ∑' j : ℕ, E_max j x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hE_meas j).aemeasurable)]
    have hgeom : Summable (fun j : ℕ => C_max ^ 2 * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C_max ^ 2)
    have hle_geom : (∑' j : ℕ, ∫⁻ x, E_max j x ∂μ) ≤
        ENNReal.ofReal (∑' j : ℕ, C_max ^ 2 * (1 / 4 : ℝ) ^ j) := by
      calc
        (∑' j : ℕ, ∫⁻ x, E_max j x ∂μ)
          ≤ ∑' j : ℕ, ENNReal.ofReal (C_max ^ 2 * (1 / 4 : ℝ) ^ j) :=
            tsum_le_tsum hE_lintegral
        _ = ENNReal.ofReal (∑' j : ℕ, C_max ^ 2 * (1 / 4 : ℝ) ^ j) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom).symm
    exact ((hle_geom.trans_lt ENNReal.ofReal_lt_top).ne)
  have htsum_meas : Measurable (fun x => ∑' j : ℕ, E_max j x) := by
    have heq : (fun x => ∑' j : ℕ, E_max j x) =
        (fun x => ⨆ s : Finset ℕ, ∑ j ∈ s, E_max j x) := by
      ext x; exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun j _ => hE_meas j
  have hae_fin : ∀ᵐ x ∂μ, (∑' j : ℕ, E_max j x) < ⊤ :=
    ae_lt_top htsum_meas htsum_fin
  filter_upwards [hae_fin, ae_all_iff.mpr hh_conv] with x hx_fin hx_conv
  have hE_toReal0 : Tendsto (fun j : ℕ => (E_max j x).toReal) atTop (𝓝 0) :=
    tendsto_toReal_zero_of_tsum_lt_top hx_fin
  have hsqrt0 : Tendsto (fun j : ℕ => Real.sqrt ((E_max j x).toReal)) atTop (𝓝 0) :=
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hE_toReal0).congr (fun _ => rfl)
  have havg_le_sqrt : ∀ (j N : ℕ), 1 ≤ N →
      (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖twistedPolyProd T P l optA f x n -
          twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) ≤
      Real.sqrt ((E_max j x).toReal) := by
    intro j N hN
    have hdiff_le : (N : ℝ)⁻¹ * (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖twistedPolyProd T P l optA f x n -
          twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) ≤
        avg_err j N x := by
      dsimp only [avg_err, err]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (twistedPolyProd_bounds T P l optA f hfb (h_seq j) x n).2
    have hEj_ne : E_max j x ≠ ⊤ :=
      ((le_tsum (fun i => E_max i x) j).trans_lt hx_fin).ne
    have hofReal_le : ENNReal.ofReal ((avg_err j N x) ^ 2) ≤ E_max j x := by
      have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
      conv_lhs => rw [hN_eq]
      exact le_iSup (fun k_idx : ℕ => ENNReal.ofReal ((avg_err j (k_idx + 1) x) ^ 2)) (N - 1)
    have hsq_le : (avg_err j N x) ^ 2 ≤ (E_max j x).toReal := by
      have htr := ENNReal.toReal_mono hEj_ne hofReal_le
      rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at htr
    have havg_nn : 0 ≤ avg_err j N x := by
      dsimp only [avg_err]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc
      _ ≤ avg_err j N x := hdiff_le
      _ = Real.sqrt ((avg_err j N x) ^ 2) := (Real.sqrt_sq havg_nn).symm
      _ ≤ Real.sqrt ((E_max j x).toReal) := Real.sqrt_le_sqrt hsq_le
  refine ⟨?_, ?_⟩
  · -- Part (i): `gowersNorm q N (twistedPolyProd T P l optA f x) → 0` for all `q ≥ 1`
    intro q hq
    suffices hpow0 : Tendsto (fun N : ℕ =>
        (gowersNorm q N (twistedPolyProd T P l optA f x)) ^ (2 ^ q)) atTop (𝓝 0) by
      have hexp_pos : (0 : ℝ) < (2 ^ q : ℕ) := by positivity
      have hrpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hexp_pos.le)).tendsto 0).comp hpow0
      rw [Real.zero_rpow (inv_ne_zero hexp_pos.ne')] at hrpow
      refine hrpow.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      dsimp only [Function.comp]
      have hgn_nn : 0 ≤ gowersNorm q N (twistedPolyProd T P l optA f x) :=
        gowersNorm_nonneg_ep q N _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgn_nn, mul_inv_cancel₀ hexp_pos.ne',
          Real.rpow_one]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    rw [Metric.tendsto_atTop] at hsqrt0
    obtain ⟨j, hj_all⟩ := hsqrt0 ((ε / 2) / ((2 : ℝ) ^ q)) (div_pos hε2 h2q_pos)
    have hMj_lt : (2 : ℝ) ^ q * Real.sqrt ((E_max j x).toReal) < ε / 2 := by
      have hd := hj_all j le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
      exact (lt_div_iff₀' h2q_pos).mp hd
    let C_q : ℝ := (Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q - 1)
    have hCq_pos : 0 < C_q := pow_pos (Real.rpow_pos_of_pos zero_lt_two _) _
    have hgn_j_tend := (hx_conv j).1 q hq
    rw [Metric.tendsto_atTop] at hgn_j_tend
    obtain ⟨N₀, hN₀⟩ := hgn_j_tend ((ε / 2) / C_q) (div_pos hε2 hCq_pos)
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_left hN
    have hN_ge : N₀ ≤ N := le_of_max_le_right hN
    have hstab := lemma_7_b_asym_stability q N hq hN1 1 zero_le_one
      (twistedPolyProd T P l optA f x)
      (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)
      (fun n _ _ => (twistedPolyProd_bounds T P l optA f hfb (h_seq j) x n).1)
    have hgn_a_nn : 0 ≤ gowersNorm q N (twistedPolyProd T P l optA f x) :=
      gowersNorm_nonneg_ep q N _
    have hgn_b_nn : 0 ≤ gowersNorm q N
        (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x) :=
      gowersNorm_nonneg_ep q N _
    have hgn_b_lt : gowersNorm q N
        (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x) * C_q < ε / 2 := by
      have hd := hN₀ N hN_ge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn_b_nn] at hd
      exact (lt_div_iff₀ hCq_pos).mp hd
    have ha_pow_le : (gowersNorm q N (twistedPolyProd T P l optA f x)) ^ (2 ^ q - 1) ≤ C_q := by
      have h1 : gowersNorm q N (twistedPolyProd T P l optA f x) ≤
          Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ)) := by
        simpa using hstab.1
      exact pow_le_pow_left₀ hgn_a_nn h1 (2 ^ q - 1)
    have hterm1 : gowersNorm q N
        (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x) *
        (gowersNorm q N (twistedPolyProd T P l optA f x)) ^ (2 ^ q - 1) < ε / 2 :=
      (mul_le_mul_of_nonneg_left ha_pow_le hgn_b_nn).trans_lt hgn_b_lt
    have hterm2 : (2 : ℝ) ^ q * (1 : ℝ) ^ (2 ^ q - 1) *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖twistedPolyProd T P l optA f x n -
            twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) < ε / 2 := by
      rw [one_pow, mul_one]
      exact (mul_le_mul_of_nonneg_left (havg_le_sqrt j N hN1) h2q_pos.le).trans_lt hMj_lt
    have hpow_nn : 0 ≤ (gowersNorm q N (twistedPolyProd T P l optA f x)) ^ (2 ^ q) :=
      pow_nonneg hgn_a_nn _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hpow_nn]
    linarith [hstab.2.1]
  · -- Part (ii): `weightedAvg N w (twistedPolyProd T P l optA f x) → 0` for every nilsequence `w`
    intro w hw_nil
    obtain ⟨W, hW_pos, hw_bdd⟩ := exists_bound_of_isAnyNilsequence hw_nil
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    rw [Metric.tendsto_atTop] at hsqrt0
    obtain ⟨j, hj_all⟩ := hsqrt0 ((ε / 2) / W) (div_pos hε2 hW_pos)
    have hWMj_lt : W * Real.sqrt ((E_max j x).toReal) < ε / 2 := by
      have hd := hj_all j le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hd
      exact (lt_div_iff₀' hW_pos).mp hd
    have hw_j_tend := (hx_conv j).2 w hw_nil
    rw [Metric.tendsto_atTop] at hw_j_tend
    obtain ⟨N₀, hN₀⟩ := hw_j_tend (ε / 2) hε2
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_of_max_le_left hN
    have hN_ge : N₀ ≤ N := le_of_max_le_right hN
    have hwj_lt : ‖weightedAvg N w
        (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)‖ < ε / 2 := by
      have hd := hN₀ N hN_ge
      rwa [dist_zero_right] at hd
    have hdiff_w : ‖weightedAvg N w (twistedPolyProd T P l optA f x) -
        weightedAvg N w (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)‖ ≤
        W * Real.sqrt ((E_max j x).toReal) := by
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_w : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (w n.toNat * twistedPolyProd T P l optA f x n -
            w n.toNat *
              twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n)‖ ≤
          W * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖twistedPolyProd T P l optA f x n -
              twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖ := by
        calc
          _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖w n.toNat * (twistedPolyProd T P l optA f x n -
                  twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n)‖ := by
              simp_rw [← mul_sub]
              exact norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                (W * ‖twistedPolyProd T P l optA f x n -
                  twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [norm_mul]
              have hn1 : 1 ≤ n.toNat := by
                have hlo := (Finset.mem_Icc.mp hn).1
                omega
              exact mul_le_mul_of_nonneg_right (hw_bdd n.toNat hn1) (norm_nonneg _)
          _ = W * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                ‖twistedPolyProd T P l optA f x n -
                  twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖ := by
              rw [← Finset.mul_sum]
      calc
        ((N : ℝ)⁻¹) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            (w n.toNat * twistedPolyProd T P l optA f x n -
              w n.toNat *
                twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n)‖
          ≤ ((N : ℝ)⁻¹) * (W * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖twistedPolyProd T P l optA f x n -
                twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) :=
            mul_le_mul_of_nonneg_left hsum_w (by positivity)
        _ = W * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ‖twistedPolyProd T P l optA f x n -
                twistedPolyProd T P l optA (Function.update f l (h_seq j)) x n‖) := by
            ring
        _ ≤ W * Real.sqrt ((E_max j x).toReal) :=
            mul_le_mul_of_nonneg_left (havg_le_sqrt j N hN1) hW_pos.le
    rw [dist_zero_right]
    have htri : ‖weightedAvg N w (twistedPolyProd T P l optA f x)‖ ≤
        ‖weightedAvg N w (twistedPolyProd T P l optA f x) -
          weightedAvg N w (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)‖ +
        ‖weightedAvg N w (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)‖ := by
      calc
        ‖weightedAvg N w (twistedPolyProd T P l optA f x)‖
          = ‖(weightedAvg N w (twistedPolyProd T P l optA f x) -
              weightedAvg N w (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)) +
            weightedAvg N w (twistedPolyProd T P l optA (Function.update f l (h_seq j)) x)‖ := by
            ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith

/-- Corollary 3 (`cor:pinsker`), Part 1: Unconditional `G`-Pinsker reduction for arbitrary
`L^∞` polynomial multiple ergodic averages whenever `T^{lead(P_l)}` and `T^{lead(P_l - P_m)}`
(`m ≠ l`) have infinite order in `G`. -/
theorem corollary_3_pinsker_reduction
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
  intro T
  choose B f' hB1 hf'm hf'b hf_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
  have hf'l_pinsker : μ[f' l | pinskerG A F] =ᵐ[μ] 0 := by
    have hBl_ne : (B l : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (hB1 l)).ne'
    have hce1 : μ[f l | pinskerG A F] =ᵐ[μ] μ[fun x => (B l : ℂ) * f' l x | pinskerG A F] :=
      condExp_congr_ae (hf_ae l)
    have hce2 : μ[fun x => (B l : ℂ) * f' l x | pinskerG A F] =ᵐ[μ]
        fun x => (B l : ℂ) * μ[f' l | pinskerG A F] x :=
      condExp_smul (μ := μ) (m₀ := mX) (B l : ℂ) (f' l) (pinskerG A F)
    filter_upwards [hfl_pinsker, hce1, hce2] with x hx0 hx1 hx2
    have h0 : (B l : ℂ) * μ[f' l | pinskerG A F] x = 0 := by
      rw [← hx2, ← hx1]; exact hx0
    exact (mul_eq_zero.mp h0).resolve_left hBl_ne
  have hcore := corollary_3_pinsker_reduction_bdd hHK hMST hr hk A F hF T_gens P l hPl hdiff
    hord_l hord_diff optA f' hf'm hf'b hf'l_pinsker
  have hae_prod : ∀ᵐ x ∂μ, ∀ n : ℤ,
      twistedPolyProd T P l optA f x n =
        (∏ m : Fin k, (B m : ℂ)) * twistedPolyProd T P l optA f' x n := by
    have hall : ∀ᵐ x ∂μ, ∀ m : Fin k, ∀ n : ℤ,
        f m (T.act (evalPolyVec (P m) n) x) =
          (B m : ℂ) * f' m (T.act (evalPolyVec (P m) n) x) :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun n =>
        (T.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp (hf_ae m)
    filter_upwards [hall] with x hx n
    have hpoly : polyProd T.act P f x n = (∏ m : Fin k, (B m : ℂ)) * polyProd T.act P f' x n := by
      unfold polyProd
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => hx m n
    cases optA with
    | none => exact hpoly
    | some C => simp only [twistedPolyProd, hpoly]; ring
  filter_upwards [hcore, hae_prod] with x hx_core hx_eq
  let cB : ℂ := ∏ m : Fin k, (B m : ℂ)
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · have hgn_scale : ∀ N : ℕ,
        gowersNorm q N (twistedPolyProd T P l optA f x) =
          ‖cB‖ * gowersNorm q N (twistedPolyProd T P l optA f' x) := by
      intro N
      have hfun : twistedPolyProd T P l optA f x = fun n => cB * twistedPolyProd T P l optA f' x n :=
        funext hx_eq
      rw [hfun]
      unfold gowersNorm
      have hq0 : q ≠ 0 := by omega
      simp only [hq0, ↓reduceIte]
      split_ifs with hq1
      · simp only [← Finset.mul_sum, norm_mul]; ring
      · have hbox_scale : gowersBoxSum q N (fun n => cB * twistedPolyProd T P l optA f' x n) =
            ((‖cB‖ ^ (2 ^ q) : ℝ) : ℂ) * gowersBoxSum q N (twistedPolyProd T P l optA f' x) := by
          unfold gowersBoxSum
          have hterm : ∀ n h,
              (∏ ε : Fin q → Bool,
                conjPow (boolCard ε) (truncSeq N (fun n => cB * twistedPolyProd T P l optA f' x n)
                  (n + boolDot ε h))) =
              ((‖cB‖ ^ (2 ^ q) : ℝ) : ℂ) *
                ∏ ε : Fin q → Bool,
                  conjPow (boolCard ε) (truncSeq N (twistedPolyProd T P l optA f' x)
                    (n + boolDot ε h)) := by
            intro n h
            have hfac : ∀ ε : Fin q → Bool,
                conjPow (boolCard ε) (truncSeq N (fun m => cB * twistedPolyProd T P l optA f' x m)
                  (n + boolDot ε h)) =
                conjPow (boolCard ε) cB *
                  conjPow (boolCard ε) (truncSeq N (twistedPolyProd T P l optA f' x)
                    (n + boolDot ε h)) := by
              intro ε
              unfold truncSeq conjPow
              split_ifs <;> simp
            simp_rw [hfac, Finset.prod_mul_distrib]
            congr 1
            have hcard_even : (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0)).card = 2 ^ (q - 1) := by
              have hq1' : 1 ≤ q := hq
              let flip0 : (Fin q → Bool) → (Fin q → Bool) := fun ε => Function.update ε ⟨0, by omega⟩ (!(ε ⟨0, by omega⟩))
              have hflip_inv : Function.Involutive flip0 := by
                intro ε; ext i; by_cases hi : i = ⟨0, by omega⟩
                · subst hi; simp [flip0]
                · simp [flip0, hi]
              have hflip_par : ∀ ε, boolCard (flip0 ε) % 2 ≠ boolCard ε % 2 := by
                intro ε
                have hdiff : boolCard (flip0 ε) + (if ε ⟨0, by omega⟩ then 1 else 0) =
                    boolCard ε + (if !(ε ⟨0, by omega⟩) then 1 else 0) := by
                  unfold boolCard
                  have hsplit : ∀ f : Fin q → Bool,
                      (Finset.univ.filter (fun a => f a = true)).card =
                      ((Finset.univ.erase ⟨0, by omega⟩).filter (fun a => f a = true)).card +
                        (if f ⟨0, by omega⟩ then 1 else 0) := by
                    intro f
                    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (⟨0, by omega⟩ : Fin q)),
                      Finset.filter_insert]
                    split_ifs with h0
                    · rw [Finset.card_insert_of_notMem (by simp)]
                    · simp
                  rw [hsplit (flip0 ε), hsplit ε]
                  have heq : (Finset.univ.erase ⟨0, by omega⟩).filter (fun a => flip0 ε a = true) =
                      (Finset.univ.erase ⟨0, by omega⟩).filter (fun a => ε a = true) := by
                    refine Finset.filter_congr fun a ha => ?_
                    simp [flip0, Finset.ne_of_mem_erase ha]
                  rw [heq]; simp [flip0]; omega
                cases h0 : ε ⟨0, by omega⟩ <;> simp [h0] at hdiff <;> omega
              have hbij : (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0)).card =
                  (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 ≠ 0)).card := by
                refine Finset.card_bij (fun ε _ => flip0 ε) ?_ ?_ ?_
                · intro ε hε
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
                  have := hflip_par ε; omega
                · intro a _ b _ hab; exact hflip_inv.injective hab
                · intro ε hε
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
                  refine ⟨flip0 ε, ?_, hflip_inv ε⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have := hflip_par (flip0 ε); rw [hflip_inv ε] at this; omega
              have htot : (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0)).card +
                  (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 ≠ 0)).card = 2 ^ q := by
                rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin]
              have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hq1', pow_succ']
              omega
            have hcard_odd : (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 ≠ 0)).card = 2 ^ (q - 1) := by
              have htot : (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0)).card +
                  (Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 ≠ 0)).card = 2 ^ q := by
                rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_fin]
              have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
              omega
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ε : Fin q → Bool => boolCard ε % 2 = 0)]
            have hp1 : (∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0),
                conjPow (boolCard ε) cB) = cB ^ (2 ^ (q - 1)) := by
              calc _ = ∏ _ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => boolCard ε % 2 = 0), cB :=
                    Finset.prod_congr rfl fun ε hε => by
                      simp [conjPow, (Finset.mem_filter.mp hε).2]
                _ = cB ^ (2 ^ (q - 1)) := by rw [Finset.prod_const, hcard_even]
            have hp2 : (∏ ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ¬boolCard ε % 2 = 0),
                conjPow (boolCard ε) cB) = (starRingEnd ℂ cB) ^ (2 ^ (q - 1)) := by
              calc _ = ∏ _ε ∈ Finset.univ.filter (fun ε : Fin q → Bool => ¬boolCard ε % 2 = 0), starRingEnd ℂ cB :=
                    Finset.prod_congr rfl fun ε hε => by
                      simp [conjPow, (Finset.mem_filter.mp hε).2]
                _ = (starRingEnd ℂ cB) ^ (2 ^ (q - 1)) := by rw [Finset.prod_const, hcard_odd]
            rw [hp1, hp2, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            rw [← pow_mul, mul_comm 2, ← pow_succ, Nat.sub_add_cancel hq]
          simp_rw [hterm, ← Finset.mul_sum]
          ring
        rw [hbox_scale, Complex.re_ofReal_mul]
        have hmax_eq : max (0 : ℝ) (‖cB‖ ^ (2 ^ q) * (gowersBoxSum q N (twistedPolyProd T P l optA f' x)).re) =
            ‖cB‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N (twistedPolyProd T P l optA f' x)).re := by
          rw [mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg cB) _), mul_zero]
        rw [hmax_eq]
        change (‖cB‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N (twistedPolyProd T P l optA f' x)).re) ^
            (((2 : ℝ) ^ q)⁻¹) =
          ‖cB‖ * (max 0 (gowersBoxSum q N (twistedPolyProd T P l optA f' x)).re) ^ (((2 : ℝ) ^ q)⁻¹)
        rw [Real.mul_rpow (pow_nonneg (norm_nonneg cB) _) (le_max_left 0 _),
          ← Real.rpow_natCast ‖cB‖, ← Real.rpow_mul (norm_nonneg cB)]
        have hexp : ((2 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = 1 := by
          push_cast; exact mul_inv_cancel₀ (by positivity)
        rw [hexp, Real.rpow_one]
    simp_rw [hgn_scale]
    simpa using (hx_core.1 q hq).const_mul ‖cB‖
  · have havg_scale : ∀ N : ℕ,
        weightedAvg N w (twistedPolyProd T P l optA f x) =
          cB * weightedAvg N w (twistedPolyProd T P l optA f' x) := by
      intro N
      unfold weightedAvg
      simp_rw [hx_eq]
      calc (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n.toNat * (cB * twistedPolyProd T P l optA f' x n)
          = (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              cB * (w n.toNat * twistedPolyProd T P l optA f' x n) := by
              congr 1; exact Finset.sum_congr rfl fun n _ => by ring
        _ = (N : ℂ)⁻¹ * (cB * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n.toNat * twistedPolyProd T P l optA f' x n) := by rw [← Finset.mul_sum]
        _ = cB * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              w n.toNat * twistedPolyProd T P l optA f' x n) := by ring
    simp_rw [havg_scale]
    simpa using (hx_core.2 w hw).const_mul cB

section Corollary3CPE

/-- Cesàro averages `N⁻¹ ∑_{n=1}^N w_n` converge for every finite-step nilsequence `w`
by `LeibmanPolyInput` (`g(n) = τ^n`) and uniform approximation. -/
private lemma exists_limit_weightedAvg_one (hLeib : LeibmanPolyInput)
    {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) := by
  rcases hw with ⟨s, hs, hnil⟩
  suffices hcauchy : CauchySeq (fun N : ℕ => weightedAvg N w (fun _ => 1)) by
    exact cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨u, hbasic, hclose⟩ := hnil (ε / 3) (by positivity)
  rcases hbasic with ⟨d, N_grp, _, _, _, _, _, _, Γ, _, _, _, F_nil, τ, x₀, _, hu_eq⟩
  have hg_poly : IsPolyGroupSeq (fun n : ℤ => τ ^ n) :=
    ⟨1, fun _ => τ, fun _ => Polynomial.X, fun n => by simp⟩
  obtain ⟨L_u, hLu⟩ := hLeib d N_grp Γ (fun n : ℤ => τ ^ n) hg_poly F_nil x₀
  have hLu' : Tendsto (fun N : ℕ => weightedAvg N u (fun _ => 1)) atTop (𝓝 L_u) := by
    refine hLu.congr fun N => ?_
    unfold weightedAvg
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 ≤ n := le_trans zero_le_one (Finset.mem_Icc.mp hn).1
    have hpow : τ ^ n = τ ^ n.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hn0]
      exact zpow_natCast τ n.toNat
    rw [hpow, hu_eq n.toNat, mul_one]
  have hwu_diff : ∀ N : ℕ, 1 ≤ N →
      ‖weightedAvg N w (fun _ => 1) - weightedAvg N u (fun _ => 1)‖ ≤ ε / 3 := by
    intro N hN
    unfold weightedAvg
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (w n.toNat * 1 - u n.toNat * 1)‖ ≤
        (N : ℝ) * (ε / 3) := by
      calc
        _ ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n.toNat - u n.toNat‖ := by
            simpa using norm_sum_le (Finset.Icc (1 : ℤ) (N : ℤ))
              (fun n : ℤ => w n.toNat - u n.toNat)
        _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (ε / 3) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n.toNat := by
              have hlo := (Finset.mem_Icc.mp hn).1
              omega
            exact hclose n.toNat hn1
        _ = (N : ℝ) * (ε / 3) := by
            rw [Finset.sum_const, Int.card_Icc]
            have hcard : ((N : ℤ) + 1 - 1).toNat = N := by omega
            rw [hcard, nsmul_eq_mul]
    exact (inv_mul_le_iff₀ hN_pos).mpr hsum_le
  rw [Metric.tendsto_atTop] at hLu'
  obtain ⟨N₀, hN₀⟩ := hLu' (ε / 6) (by positivity)
  refine ⟨max 1 N₀, fun N hN M hM => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_left hN
  have hM1 : 1 ≤ M := le_of_max_le_left hM
  have hdN : ‖weightedAvg N u (fun _ => 1) - L_u‖ < ε / 6 := by
    simpa [dist_eq_norm] using hN₀ N (le_of_max_le_right hN)
  have hdM : ‖weightedAvg M u (fun _ => 1) - L_u‖ < ε / 6 := by
    simpa [dist_eq_norm] using hN₀ M (le_of_max_le_right hM)
  rw [dist_eq_norm]
  have htri : ‖weightedAvg N w (fun _ => 1) - weightedAvg M w (fun _ => 1)‖ ≤
      ‖weightedAvg N w (fun _ => 1) - weightedAvg N u (fun _ => 1)‖ +
      ‖weightedAvg N u (fun _ => 1) - L_u‖ +
      ‖weightedAvg M u (fun _ => 1) - L_u‖ +
      ‖weightedAvg M w (fun _ => 1) - weightedAvg M u (fun _ => 1)‖ := by
    calc
      ‖weightedAvg N w (fun _ => 1) - weightedAvg M w (fun _ => 1)‖
        = ‖(weightedAvg N w (fun _ => 1) - weightedAvg N u (fun _ => 1)) +
            ((weightedAvg N u (fun _ => 1) - L_u) - (weightedAvg M u (fun _ => 1) - L_u)) -
            (weightedAvg M w (fun _ => 1) - weightedAvg M u (fun _ => 1))‖ := by ring_nf
      _ ≤ ‖(weightedAvg N w (fun _ => 1) - weightedAvg N u (fun _ => 1)) +
            ((weightedAvg N u (fun _ => 1) - L_u) - (weightedAvg M u (fun _ => 1) - L_u))‖ +
            ‖weightedAvg M w (fun _ => 1) - weightedAvg M u (fun _ => 1)‖ := norm_sub_le _ _
      _ ≤ (‖weightedAvg N w (fun _ => 1) - weightedAvg N u (fun _ => 1)‖ +
            ‖(weightedAvg N u (fun _ => 1) - L_u) - (weightedAvg M u (fun _ => 1) - L_u)‖) +
            ‖weightedAvg M w (fun _ => 1) - weightedAvg M u (fun _ => 1)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := by
          have hsub := norm_sub_le (weightedAvg N u (fun _ => 1) - L_u)
            (weightedAvg M u (fun _ => 1) - L_u)
          linarith
  linarith [hwu_diff N hN1, hwu_diff M hM1]

/-- Any real function measurable w.r.t. a `0-1` sub-`σ`-algebra `mP ≤ mX` is a.e. constant. -/
private lemma ae_eq_const_of_zero_one_sigma {X : Type*}
    (mP : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hmP : mP ≤ mX)
    (h01 : ∀ s : Set X, MeasurableSet[mP] s → μ s = 0 ∨ μ s = 1)
    (h : X → ℝ) (hh_mP : @Measurable X ℝ mP _ h) :
    ∃ c : ℝ, h =ᵐ[μ] fun _ => c := by
  let S : Set ℝ := { t : ℝ | μ { x : X | h x ≤ t } = 1 }
  have hmeas_le : ∀ t : ℝ, MeasurableSet[mP] { x : X | h x ≤ t } :=
    fun t => hh_mP measurableSet_Iic
  have hmeas_le_mX : ∀ t : ℝ, MeasurableSet[mX] { x : X | h x ≤ t } :=
    fun t => hmP _ (hmeas_le t)
  have hS_ne : S.Nonempty := by
    by_contra hempty
    have hall0 : ∀ n : ℕ, μ { x : X | h x ≤ (n : ℝ) } = 0 := by
      intro n
      rcases h01 _ (hmeas_le (n : ℝ)) with h0 | h1
      · exact h0
      · exact absurd ⟨(n : ℝ), h1⟩ hempty
    have hunion : (⋃ n : ℕ, { x : X | h x ≤ (n : ℝ) }) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (h x)
      exact ⟨n, hn⟩
    have huniv0 : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall0
    simp at huniv0
  have hS_bdd : BddBelow S := by
    by_contra hnot_bdd
    have hall0 : ∀ n : ℕ, μ ({ x : X | h x ≤ -(n : ℝ) }ᶜ) = 0 := by
      intro n
      have hex : ∃ t ∈ S, t < -(n : ℝ) := by
        by_contra hge
        push Not at hge
        exact hnot_bdd ⟨-(n : ℝ), hge⟩
      rcases hex with ⟨t, htS, htn⟩
      have hsub : { x : X | h x ≤ -(n : ℝ) }ᶜ ⊆ { x : X | h x ≤ t }ᶜ := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hx ⊢
        linarith
      have hcompl0 : μ ({ x : X | h x ≤ t }ᶜ) = 0 :=
        (prob_compl_eq_zero_iff (hmeas_le_mX t)).mpr htS
      exact measure_mono_null hsub hcompl0
    have hunion : (⋃ n : ℕ, { x : X | h x ≤ -(n : ℝ) }ᶜ) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred, not_le,
        Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-(h x))
      exact ⟨n, by linarith⟩
    have huniv0 : μ Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null hall0
    simp at huniv0
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have h_upper : ∀ n : ℕ, μ { x : X | c + 1 / ((n : ℝ) + 1) < h x } = 0 := by
    intro n
    have hlt_add : c < c + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨t, htS, htc⟩ := exists_lt_of_csInf_lt hS_ne hlt_add
    have hcompl0 : μ ({ x : X | h x ≤ t }ᶜ) = 0 :=
      (prob_compl_eq_zero_iff (hmeas_le_mX t)).mpr htS
    have hsub : { x : X | c + 1 / ((n : ℝ) + 1) < h x } ⊆ { x : X | h x ≤ t }ᶜ := by
      intro x hx
      simp only [Set.mem_ofPred, Set.mem_compl_iff, not_le] at hx ⊢
      linarith
    exact measure_mono_null hsub hcompl0
  have h_lower : ∀ n : ℕ, μ { x : X | h x ≤ c - 1 / ((n : ℝ) + 1) } = 0 := by
    intro n
    have hnot_S : c - 1 / ((n : ℝ) + 1) ∉ S := by
      intro hmem
      have hle : c ≤ c - 1 / ((n : ℝ) + 1) := csInf_le hS_bdd hmem
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rcases h01 _ (hmeas_le (c - 1 / ((n : ℝ) + 1))) with h0 | h1
    · exact h0
    · exact absurd h1 hnot_S
  rw [Filter.EventuallyEq, ae_iff]
  have hsub_ne : { x : X | ¬ h x = c } ⊆
      (⋃ n : ℕ, { x : X | c + 1 / ((n : ℝ) + 1) < h x }) ∪
      (⋃ n : ℕ, { x : X | h x ≤ c - 1 / ((n : ℝ) + 1) }) := by
    intro x hx
    simp only [Set.mem_ofPred, Set.mem_union, Set.mem_iUnion] at hx ⊢
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · right
      have hdiff_pos : 0 < c - h x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (c - h x))
      refine ⟨n, ?_⟩
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (c - h x) < (n : ℝ) + 1 := by linarith
      have h2 : 1 / ((n : ℝ) + 1) < c - h x :=
        (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀' hdiff_pos).mp h1)
      linarith
    · left
      have hdiff_pos : 0 < h x - c := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (h x - c))
      refine ⟨n, ?_⟩
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / (h x - c) < (n : ℝ) + 1 := by linarith
      have h2 : 1 / ((n : ℝ) + 1) < h x - c :=
        (div_lt_iff₀ hn1_pos).mpr ((div_lt_iff₀' hdiff_pos).mp h1)
      linarith
  refine measure_mono_null hsub_ne ?_
  exact measure_union_null (measure_iUnion_null h_upper) (measure_iUnion_null h_lower)

/-- Under a `0-1` sub-`σ`-algebra `mP ≤ mX`, the conditional expectation of any centered integrable
complex function vanishes almost everywhere. -/
private lemma condExp_centered_ae_zero_of_zero_one_sigma {X : Type*}
    (mP : MeasurableSpace X) [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (hmP : mP ≤ mX)
    (h01 : ∀ s : Set X, MeasurableSet[mP] s → μ s = 0 ∨ μ s = 1)
    (g : X → ℂ) (hg_int : Integrable g μ) :
    μ[(fun x => g x - ∫ z, g z ∂μ) | mP] =ᵐ[μ] 0 := by
  have : SigmaFinite (μ.trim hmP) := inferInstance
  let g₀ : X → ℂ := fun x => g x - ∫ z, g z ∂μ
  have hg₀_int : Integrable g₀ μ := hg_int.sub (integrable_const _)
  have hg₀_mean : ∫ x, g₀ x ∂μ = 0 := by
    dsimp only [g₀]
    rw [integral_sub hg_int (integrable_const _), integral_const]
    simp
  let ce : X → ℂ := μ[g₀ | mP]
  have hce_meas : @Measurable X ℂ mP _ ce := (stronglyMeasurable_condExp (m := mP)).measurable
  have hce_int : Integrable ce μ := integrable_condExp
  have hce_mean : ∫ x, ce x ∂μ = 0 := by
    dsimp only [ce]
    rw [integral_condExp hmP, hg₀_mean]
  have hre_mP : @Measurable X ℝ mP _ (fun x => (ce x).re) :=
    Complex.continuous_re.measurable.comp hce_meas
  have him_mP : @Measurable X ℝ mP _ (fun x => (ce x).im) :=
    Complex.continuous_im.measurable.comp hce_meas
  obtain ⟨c₁, hc₁⟩ := ae_eq_const_of_zero_one_sigma mP hmP h01 (fun x => (ce x).re) hre_mP
  obtain ⟨c₂, hc₂⟩ := ae_eq_const_of_zero_one_sigma mP hmP h01 (fun x => (ce x).im) him_mP
  have hc₁_zero : c₁ = 0 := by
    have h1 : ∫ x, (ce x).re ∂μ = c₁ := by
      rw [integral_congr_ae hc₁, integral_const]; simp
    have h2 : ∫ x, (ce x).re ∂μ = 0 := by
      have hr : ∫ x, (ce x).re ∂μ = (∫ x, ce x ∂μ).re :=
        Complex.reCLM.integral_comp_comm hce_int
      rw [hr, hce_mean]; simp
    linarith
  have hc₂_zero : c₂ = 0 := by
    have h1 : ∫ x, (ce x).im ∂μ = c₂ := by
      rw [integral_congr_ae hc₂, integral_const]; simp
    have h2 : ∫ x, (ce x).im ∂μ = 0 := by
      have hi : ∫ x, (ce x).im ∂μ = (∫ x, ce x ∂μ).im :=
        Complex.imCLM.integral_comp_comm hce_int
      rw [hi, hce_mean]; simp
    linarith
  filter_upwards [hc₁, hc₂] with x hx1 hx2
  apply Complex.ext
  · simpa [hc₁_zero] using hx1
  · simpa [hc₂_zero] using hx2

/-- Algebraic telescoping of `∏ m : Fin k, a m - ∏ m : Fin k, b m` across slots `l : Fin k`. -/
private lemma prod_sub_prod_telescope {k : ℕ} (a b : Fin k → ℂ) :
    (∏ m : Fin k, a m) - (∏ m : Fin k, b m) =
      ∑ l : Fin k, ∏ m : Fin k,
        (if m.val < l.val then b m else if m = l then a l - b l else a m) := by
  let P_step (j : ℕ) : ℂ := ∏ m : Fin k, if m.val < j then b m else a m
  have h0 : P_step 0 = ∏ m : Fin k, a m := by
    refine Finset.prod_congr rfl fun m _ => ?_
    simp
  have hk_end : P_step k = ∏ m : Fin k, b m := by
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [m.isLt]
  have htel : ∀ n : ℕ, P_step 0 - P_step n =
      ∑ j ∈ Finset.range n, (P_step j - P_step (j + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring
  rw [← h0, ← hk_end, htel k, ← Fin.sum_univ_eq_sum_range (fun j => P_step j - P_step (j + 1)) k]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only [P_step]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  have hrest1 : (∏ m ∈ Finset.univ.erase l, (if m.val < l.val + 1 then b m else a m)) =
      ∏ m ∈ Finset.univ.erase l, (if m.val < l.val then b m else a m) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m.val ≠ l.val := fun h => (Finset.ne_of_mem_erase hm) (Fin.ext h)
    have hiff : (m.val < l.val + 1) ↔ (m.val < l.val) := by omega
    simp [hiff]
  have hrest2 : (∏ m ∈ Finset.univ.erase l,
      (if m.val < l.val then b m else if m = l then a l - b l else a m)) =
      ∏ m ∈ Finset.univ.erase l, (if m.val < l.val then b m else a m) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ l := Finset.ne_of_mem_erase hm
    simp [hne]
  rw [hrest1, hrest2]
  simp [sub_mul]

end Corollary3CPE

/-- Corollary 3 (`cor:pinsker`), Part 2: Completely positive `G`-entropy (`Π_G(X)` trivial mod
null sets, including all `K`-systems and arbitrary equal-degree progressions `T^{a_m p(n)}`):
simultaneous-nilsequence convergence to `(lim N⁻¹ ∑ w_n) ∏_m ∫ f_m dμ`. -/
private theorem corollary_3_completely_positive_entropy_bdd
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
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      ∃ L : ℂ,
        Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
        Tendsto (fun N : ℕ => weightedAvg N w (polyProd T.act P f x))
          atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μ)) := by
  intro T
  let c_mean (m : Fin k) : ℂ := ∫ z, f m z ∂μ
  have hc_bdd : ∀ m : Fin k, ‖c_mean m‖ ≤ 1 := by
    intro m
    calc
      ‖∫ z, f m z ∂μ‖ ≤ ∫ z, ‖f m z‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z : X, (1 : ℝ) ∂μ :=
          integral_mono_ae
            ((Integrable.mono' (integrable_const (1 : ℝ)) (hfm m).aestronglyMeasurable
              (Filter.Eventually.of_forall (hfb m))).norm)
            (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall (hfb m))
      _ = 1 := by simp
  -- Define the `k` telescoped `1`-bounded observable tuples `f_tel l`
  let f_tel (l : Fin k) (m : Fin k) (z : X) : ℂ :=
    if m.val < l.val then c_mean m
    else if m = l then (1 / 2 : ℂ) * (f l z - c_mean l)
    else f m z
  have hslot_zero : ∀ l : Fin k,
      ∀ᵐ x ∂μ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (polyProd T.act P (f_tel l) x)) atTop (𝓝 0) := by
    intro l
    have hft_m : ∀ m : Fin k, Measurable (f_tel l m) := by
      intro m; dsimp only [f_tel]
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul ((hfm l).sub measurable_const)
      · exact hfm m
    have hft_b : ∀ (m : Fin k) (z : X), ‖f_tel l m z‖ ≤ 1 := by
      intro m z; dsimp only [f_tel]
      split_ifs
      · exact hc_bdd m
      · rw [norm_mul]
        have hnhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
        have hndiff : ‖f l z - c_mean l‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith [hfb l z, hc_bdd l])
        rw [hnhalf]; linarith
      · exact hfb m z
    have hft_pinsker : μ[f_tel l l | pinskerG A F] =ᵐ[μ] 0 := by
      have hfl_eq : f_tel l l = (1 / 2 : ℂ) • (fun z => f l z - ∫ y, f l y ∂μ) := by
        ext z; simp [f_tel, c_mean]
      rw [hfl_eq]
      have hfl_int : Integrable (f l) μ :=
        Integrable.mono' (integrable_const (1 : ℝ)) (hfm l).aestronglyMeasurable
          (Filter.Eventually.of_forall (hfb l))
      have hcent0 := condExp_centered_ae_zero_of_zero_one_sigma (pinskerG A F)
        (pinskerG_le_mX A F) hCPE (f l) hfl_int
      have hsmul := condExp_smul (μ := μ) (m₀ := mX) (1 / 2 : ℂ)
        (fun z => f l z - ∫ y, f l y ∂μ) (pinskerG A F)
      filter_upwards [hsmul, hcent0] with z hz1 hz2
      simp only [hz1, Pi.smul_apply, hz2, Pi.zero_apply, smul_zero]
    have hred := corollary_3_pinsker_reduction_bdd hHK hMST hr hk A F hF T_gens P l
      (hP_nc l) (fun m hml => hP_diff l m hml.symm) (hord_m l)
      (fun m hml => hord_diff l m hml.symm) none (f_tel l) hft_m hft_b hft_pinsker
    filter_upwards [hred] with x hx
    exact hx.2
  filter_upwards [ae_all_iff.mpr hslot_zero] with x hx_slots
  intro w hw_nil
  obtain ⟨L, hL_tend⟩ := exists_limit_weightedAvg_one hLeib hw_nil
  refine ⟨L, hL_tend, ?_⟩
  -- Express `polyProd T.act P f x n` via `prod_sub_prod_telescope`
  have hpt_prod : ∀ n : ℤ,
      polyProd T.act P f x n =
        (∏ m : Fin k, c_mean m) + ∑ l : Fin k, (2 : ℂ) * polyProd T.act P (f_tel l) x n := by
    intro n
    have htel := prod_sub_prod_telescope
      (fun m : Fin k => f m (T.act (evalPolyVec (P m) n) x)) c_mean
    have hsum_eq : (∑ l : Fin k, ∏ m : Fin k,
        (if m.val < l.val then c_mean m
         else if m = l then f l (T.act (evalPolyVec (P l) n) x) - c_mean l
         else f m (T.act (evalPolyVec (P m) n) x))) =
        ∑ l : Fin k, (2 : ℂ) * polyProd T.act P (f_tel l) x n := by
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold polyProd
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), ← mul_assoc]
      congr 1
      · simp [f_tel]
      · refine Finset.prod_congr rfl fun m hm => ?_
        have hne : m ≠ l := Finset.ne_of_mem_erase hm
        dsimp only [f_tel]
        by_cases hlt : m.val < l.val
        · simp [hlt]
        · simp [hlt, hne]
    unfold polyProd at hsum_eq ⊢
    rw [← hsum_eq, ← htel]
    ring
  have havg_decomp : ∀ N : ℕ,
      weightedAvg N w (polyProd T.act P f x) =
        (weightedAvg N w (fun _ => 1)) * (∏ m : Fin k, c_mean m) +
        ∑ l : Fin k, (2 : ℂ) * weightedAvg N w (polyProd T.act P (f_tel l) x) := by
    intro N
    unfold weightedAvg
    simp_rw [hpt_prod, mul_add, Finset.sum_add_distrib]
    rw [mul_add]
    congr 1
    · rw [mul_assoc, ← Finset.sum_mul]
      simp_rw [mul_one]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
  simp_rw [havg_decomp]
  have hsum_tend : Tendsto (fun N : ℕ =>
      ∑ l : Fin k, (2 : ℂ) * weightedAvg N w (polyProd T.act P (f_tel l) x))
      atTop (𝓝 (∑ _l : Fin k, (0 : ℂ))) := by
    refine tendsto_finsetSum Finset.univ fun l _ => ?_
    simpa using (hx_slots l w hw_nil).const_mul (2 : ℂ)
  rw [Finset.sum_const_zero] at hsum_tend
  simpa [c_mean] using (hL_tend.mul_const (∏ m : Fin k, c_mean m)).add hsum_tend

/-- Corollary 3 (`cor:pinsker`), Part 2: Completely positive `G`-entropy (`Π_G(X)` trivial mod
null sets, including all `K`-systems and arbitrary equal-degree progressions `T^{a_m p(n)}`):
simultaneous-nilsequence convergence to `(lim N⁻¹ ∑ w_n) ∏_m ∫ f_m dμ` for all `f_m ∈ L^∞`. -/
theorem corollary_3_completely_positive_entropy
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
  intro T
  choose B f' hB1 hf'm hf'b hf_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
  have hcore := corollary_3_completely_positive_entropy_bdd hHK hLeib hMST hr hk A F hF hCPE
    T_gens P hP_nc hP_diff hord_m hord_diff f' hf'm hf'b
  have hae_prod : ∀ᵐ x ∂μ, ∀ n : ℤ,
      polyProd T.act P f x n = (∏ m : Fin k, (B m : ℂ)) * polyProd T.act P f' x n := by
    have hall : ∀ᵐ x ∂μ, ∀ m : Fin k, ∀ n : ℤ,
        f m (T.act (evalPolyVec (P m) n) x) =
          (B m : ℂ) * f' m (T.act (evalPolyVec (P m) n) x) :=
      ae_all_iff.mpr fun m => ae_all_iff.mpr fun n =>
        (T.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp (hf_ae m)
    filter_upwards [hall] with x hx n
    unfold polyProd
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ => hx m n
  have hint_prod : (∏ m : Fin k, ∫ z, f m z ∂μ) =
      (∏ m : Fin k, (B m : ℂ)) * ∏ m : Fin k, ∫ z, f' m z ∂μ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [integral_congr_ae (hf_ae m), integral_const_mul]
  filter_upwards [hcore, hae_prod] with x hx_core hx_eq w hw
  obtain ⟨L, hL1, hL2⟩ := hx_core w hw
  refine ⟨L, hL1, ?_⟩
  let cB : ℂ := ∏ m : Fin k, (B m : ℂ)
  have havg_eq : ∀ N : ℕ,
      weightedAvg N w (polyProd T.act P f x) = cB * weightedAvg N w (polyProd T.act P f' x) := by
    intro N
    unfold weightedAvg
    simp_rw [hx_eq]
    calc (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            w n.toNat * (cB * polyProd T.act P f' x n)
        = (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            cB * (w n.toNat * polyProd T.act P f' x n) := by
            congr 1; exact Finset.sum_congr rfl fun n _ => by ring
      _ = (N : ℂ)⁻¹ * (cB * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            w n.toNat * polyProd T.act P f' x n) := by rw [← Finset.mul_sum]
      _ = cB * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            w n.toNat * polyProd T.act P f' x n) := by ring
  simp_rw [havg_eq]
  have hlim := hL2.const_mul cB
  simpa [cB, hint_prod, mul_left_comm, mul_comm] using hlim

end PolyGowersPET
