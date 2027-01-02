-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.HalfSpace

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

set_option warn.classDefReducibility false

/-!
# Theorem 4(a): Exact extensions & general finite quasigroup / order-5 loop bipermutive CA
-/

/-- Tail `σ`-algebra `T(Φ) = ⋂_{m ≥ 1} Φ^{-m} B₀` of an endomorphism `Φ`. -/
def endoTail {X₀ : Type*} [mX₀ : MeasurableSpace X₀] (Φ : X₀ → X₀) : MeasurableSpace X₀ :=
  ⨅ (m : ℕ) (_ : 1 ≤ m), mX₀.comap (Φ^[m])

/-- Canonical inverse-limit natural extension space `X̃ = {x ∈ X₀^ℤ : ∀ n, Φ(x_n) = x_{n+1}}`. -/
def NaturalExtSpace {X₀ : Type*} (Φ : X₀ → X₀) : Type _ :=
  { x : ℤ → X₀ // ∀ n : ℤ, Φ (x n) = x (n + 1) }

instance {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    MeasurableSpace (NaturalExtSpace Φ) :=
  Subtype.instMeasurableSpace

/-- Projection `π_m : X̃ → X₀` onto coordinate `m ∈ ℤ`. -/
def naturalExtProj {X₀ : Type*} {Φ : X₀ → X₀} (m : ℤ) (x : NaturalExtSpace Φ) : X₀ :=
  x.1 m

/-- Lift of `ZrAction (r - 1) X₀ μ₀` (commuting with `Φ`) together with the shift `Φ̃` on `X̃`. -/
def naturalExtShift {r : ℕ} {X₀ : Type*} {Φ : X₀ → X₀}
    (H : (Fin (r - 1) → ℤ) → X₀ → X₀)
    (hHΦ : ∀ w x₀, H w (Φ x₀) = Φ (H w x₀))
    (v : Fin r → ℤ) (x : NaturalExtSpace Φ) : NaturalExtSpace Φ :=
  ⟨fun n => H (fun c : Fin (r - 1) => v ⟨c.val, by omega⟩)
              (x.1 (n + if h : 1 ≤ r then v ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0)),
   fun n => by dsimp only; rw [← hHΦ, x.2]; congr 1; abel_nf⟩

/-! ## Section 1: Kolmogorov natural extension construction and uniqueness -/

section NaturalExtHelpers

private lemma naturalExtProj_measurable {X₀ : Type*} [MeasurableSpace X₀] {Φ : X₀ → X₀} (m : ℤ) :
    Measurable (naturalExtProj (Φ := Φ) m) :=
  (measurable_pi_apply m).comp measurable_subtypeVal

private lemma naturalExtProj_add_nat {X₀ : Type*} {Φ : X₀ → X₀}
    (m : ℤ) (k : ℕ) (x : NaturalExtSpace Φ) :
    naturalExtProj (m + (k : ℤ)) x = Φ^[k] (naturalExtProj m x) := by
  induction k with
  | zero => simp [naturalExtProj]
  | succ k ih =>
    have hadd : m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 := by push_cast; ring
    rw [hadd]
    change x.1 ((m + (k : ℤ)) + 1) = Φ^[k + 1] (x.1 m)
    rw [← x.2 (m + (k : ℤ)), Function.iterate_succ_apply']
    exact congrArg Φ ih

private def naturalExtCylinders {X₀ : Type*} [MeasurableSpace X₀] (Φ : X₀ → X₀) :
    Set (Set (NaturalExtSpace Φ)) :=
  { S | ∃ (m : ℤ) (A : Set X₀), MeasurableSet A ∧ S = naturalExtProj m ⁻¹' A }

private lemma isPiSystem_naturalExtCylinders {X₀ : Type*} [MeasurableSpace X₀]
    {Φ : X₀ → X₀} (hΦ : Measurable Φ) :
    IsPiSystem (naturalExtCylinders Φ) := by
  rintro S₁ ⟨m₁, A₁, hA₁, rfl⟩ S₂ ⟨m₂, A₂, hA₂, rfl⟩ _
  let m : ℤ := min m₁ m₂
  let k₁ : ℕ := (m₁ - m).toNat
  let k₂ : ℕ := (m₂ - m).toNat
  have hm₁ : m + (k₁ : ℤ) = m₁ := by
    have : m ≤ m₁ := min_le_left m₁ m₂
    omega
  have hm₂ : m + (k₂ : ℤ) = m₂ := by
    have : m ≤ m₂ := min_le_right m₁ m₂
    omega
  refine ⟨m, ((Φ^[k₁]) ⁻¹' A₁) ∩ ((Φ^[k₂]) ⁻¹' A₂),
    (hA₁.preimage (hΦ.iterate k₁)).inter (hA₂.preimage (hΦ.iterate k₂)), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  rw [← hm₁, ← hm₂, naturalExtProj_add_nat, naturalExtProj_add_nat]

private lemma generateFrom_naturalExtCylinders {X₀ : Type*} [mX₀ : MeasurableSpace X₀]
    (Φ : X₀ → X₀) :
    (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) =
      MeasurableSpace.generateFrom (naturalExtCylinders Φ) := by
  apply le_antisymm
  · change (MeasurableSpace.pi.comap (Subtype.val : NaturalExtSpace Φ → (ℤ → X₀))) ≤ _
    have hpi : (MeasurableSpace.pi : MeasurableSpace (ℤ → X₀)) =
        ⨆ m : ℤ, mX₀.comap (fun z : ℤ → X₀ => z m) := rfl
    rw [hpi, MeasurableSpace.comap_iSup]
    refine iSup_le fun m => ?_
    rw [MeasurableSpace.comap_comp]
    intro s hs
    rcases hs with ⟨A, hA, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom ⟨m, A, hA, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨m, A, hA, rfl⟩
    exact (naturalExtProj_measurable m) hA

private lemma naturalExt_measure_ext {X₀ : Type*} [MeasurableSpace X₀]
    {μ₀ : Measure X₀} [IsProbabilityMeasure μ₀]
    {Φ : X₀ → X₀} (hΦ : Measurable Φ)
    {μ₁ μ₂ : Measure (NaturalExtSpace Φ)}
    (h₁ : ∀ m : ℤ, MeasurePreserving (naturalExtProj m) μ₁ μ₀)
    (h₂ : ∀ m : ℤ, MeasurePreserving (naturalExtProj m) μ₂ μ₀) :
    μ₁ = μ₂ := by
  have huniv₁ : μ₁ Set.univ = 1 := by
    have : (Set.univ : Set (NaturalExtSpace Φ)) = naturalExtProj 0 ⁻¹' Set.univ := rfl
    rw [this, (h₁ 0).measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]
  have huniv₂ : μ₂ Set.univ = 1 := by
    have : (Set.univ : Set (NaturalExtSpace Φ)) = naturalExtProj 0 ⁻¹' Set.univ := rfl
    rw [this, (h₂ 0).measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]
  have : IsFiniteMeasure μ₁ := ⟨by rw [huniv₁]; exact ENNReal.one_lt_top⟩
  refine ext_of_generate_finite (naturalExtCylinders Φ)
    (generateFrom_naturalExtCylinders Φ) (isPiSystem_naturalExtCylinders hΦ) ?_
    (huniv₁.trans huniv₂.symm)
  rintro S ⟨m, A, hA, rfl⟩
  rw [(h₁ m).measure_preimage hA.nullMeasurableSet, (h₂ m).measure_preimage hA.nullMeasurableSet]

private lemma compProd_comap_map_prodMap
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (ρ : Measure α) [SFinite ρ] (η : Kernel β γ) [IsSFiniteKernel η]
    {f : α → β} (hf : Measurable f) :
    (ρ ⊗ₘ (η.comap f hf)).map (Prod.map f id) = (ρ.map f) ⊗ₘ η := by
  ext s hs
  have hpm : Measurable (Prod.map f (id : γ → γ)) := hf.prodMap measurable_id
  rw [Measure.map_apply hpm hs, Measure.compProd_apply (hs.preimage hpm),
    Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

/-- Existence of the natural extension probability measure `μtilde` on `NaturalExtSpace Φ`
preserving every coordinate projection `naturalExtProj m` onto `μ₀`. -/
private lemma exists_naturalExtMeasure
    {X₀ : Type} [mX₀ : MeasurableSpace X₀] [StandardBorelSpace X₀]
    {μ₀ : Measure X₀} [IsProbabilityMeasure μ₀]
    (Φ : X₀ → X₀) (hΦ : MeasurePreserving Φ μ₀ μ₀) :
    ∃ (μtilde : Measure (NaturalExtSpace Φ)) (_ : IsProbabilityMeasure μtilde),
      ∀ m : ℤ, MeasurePreserving (naturalExtProj (Φ := Φ) m) μtilde μ₀ := by
  have : Nonempty X₀ := nonempty_of_isProbabilityMeasure μ₀
  let κ₀ : Kernel X₀ X₀ := condDistrib id Φ μ₀
  let π_last : ∀ n : ℕ, (Π _ : Finset.Iic n, X₀) → X₀ :=
    fun n z => z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hπ_last_meas : ∀ n : ℕ, Measurable (π_last n) := fun _ => measurable_pi_apply _
  let κ : ∀ n : ℕ, Kernel (Π _ : Finset.Iic n, X₀) X₀ :=
    fun n => κ₀.comap (π_last n) (hπ_last_meas n)
  let ν_neg : Measure (ℕ → X₀) := Kernel.trajMeasure (X := fun _ => X₀) μ₀ κ
  have h_step : ∀ n : ℕ,
      ν_neg.map (fun z : ℕ → X₀ => (z n, z (n + 1))) =
        (ν_neg.map (fun z : ℕ → X₀ => z n)) ⊗ₘ κ₀ := by
    intro n
    have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => X₀) (μ₀ := μ₀) (κ := κ) (a := n)
    have h2 := congrArg (fun μ => μ.map (Prod.map (π_last n) (id : X₀ → X₀))) h1
    dsimp only [ν_neg, κ] at h2 ⊢
    rw [compProd_comap_map_prodMap _ _ (hπ_last_meas n)] at h2
    rw [Measure.map_map (hπ_last_meas n) (Preorder.measurable_frestrictLe n)] at h2
    rw [Measure.map_map ((hπ_last_meas n).prodMap measurable_id)
      ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))] at h2
    exact h2.symm
  have h_κ₀ : μ₀ ⊗ₘ κ₀ = μ₀.map (fun x : X₀ => (Φ x, x)) := by
    dsimp only [κ₀]
    have hcomp := compProd_map_condDistrib (μ := μ₀) hΦ.measurable.aemeasurable aemeasurable_id
    rwa [hΦ.map_eq] at hcomp
  have h_marg : ∀ n : ℕ, ν_neg.map (fun z : ℕ → X₀ => z n) = μ₀ := by
    intro n
    induction n with
    | zero =>
      let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => X₀)
      have h0 : (fun z : ℕ → X₀ => z 0) = e0 ∘ Preorder.frestrictLe 0 := by
        ext z
        change z 0 = Preorder.frestrictLe 0 z default
        have hd : (default : Finset.Iic 0) = ⟨0, Finset.mem_Iic.mpr le_rfl⟩ :=
          Subsingleton.elim _ _
        rw [hd]
        rfl
      rw [h0, ← Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0)]
      dsimp only [ν_neg, Kernel.trajMeasure]
      rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map e0.measurable e0.symm.measurable]
      simp
    | succ n ih =>
      have hp : ν_neg.map (fun z : ℕ → X₀ => (z n, z (n + 1))) =
          μ₀.map (fun x : X₀ => (Φ x, x)) := by
        rw [h_step n, ih, h_κ₀]
      have hsnd := congrArg (fun μ => μ.map Prod.snd) hp
      rw [Measure.map_map measurable_snd
        ((measurable_pi_apply (X := fun _ : ℕ => X₀) n).prodMk
          (measurable_pi_apply (X := fun _ : ℕ => X₀) (n + 1))),
        Measure.map_map measurable_snd (hΦ.measurable.prodMk measurable_id')] at hsnd
      change ν_neg.map (fun z : ℕ → X₀ => z (n + 1)) = μ₀.map id at hsnd
      rwa [Measure.map_id] at hsnd
  let S_neg : Set (ℕ → X₀) := { y : ℕ → X₀ | ∀ n : ℕ, Φ (y (n + 1)) = y n }
  have hS_eq : S_neg = ⋂ n : ℕ, { y : ℕ → X₀ | Φ (y (n + 1)) = y n } := by
    ext y; simp [S_neg]
  have hS_meas_n : ∀ n : ℕ, MeasurableSet { y : ℕ → X₀ | Φ (y (n + 1)) = y n } := fun n =>
    measurableSet_eq_fun (hΦ.measurable.comp (measurable_pi_apply (n + 1)))
      (measurable_pi_apply n)
  have hS_meas : MeasurableSet S_neg := by
    rw [hS_eq]; exact MeasurableSet.iInter hS_meas_n
  have hS_ae : ∀ᵐ y ∂ν_neg, y ∈ S_neg := by
    simp only [S_neg, Set.mem_ofPred_eq, ae_all_iff]
    intro n
    have hp : ν_neg.map (fun z : ℕ → X₀ => (z n, z (n + 1))) =
        μ₀.map (fun x : X₀ => (Φ x, x)) := by
      rw [h_step n, h_marg n, h_κ₀]
    let D : Set (X₀ × X₀) := { p : X₀ × X₀ | Φ p.2 = p.1 }
    have hD_meas : MeasurableSet D :=
      measurableSet_eq_fun (hΦ.measurable.comp measurable_snd) measurable_fst
    have hpre : { y : ℕ → X₀ | Φ (y (n + 1)) = y n } =
        (fun z : ℕ → X₀ => (z n, z (n + 1))) ⁻¹' D := rfl
    have hprob1 : ν_neg { y : ℕ → X₀ | Φ (y (n + 1)) = y n } = 1 := by
      rw [hpre, ← Measure.map_apply
        ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hD_meas, hp,
        Measure.map_apply (hΦ.measurable.prodMk measurable_id') hD_meas]
      have : (fun x : X₀ => (Φ x, x)) ⁻¹' D = Set.univ := by ext x; simp [D]
      rw [this, measure_univ]
    rw [ae_iff]
    have hcompl : { y : ℕ → X₀ | ¬ Φ (y (n + 1)) = y n } =
        ({ y : ℕ → X₀ | Φ (y (n + 1)) = y n })ᶜ := rfl
    rw [hcompl, prob_compl_eq_zero_iff (hS_meas_n n)]
    exact hprob1
  let ν_sub : Measure S_neg := ν_neg.comap Subtype.val
  have hprob_sub : IsProbabilityMeasure ν_sub :=
    (MeasurableEmbedding.subtypeVal hS_meas).isProbabilityMeasure_comap
      (by simpa [Subtype.range_coe] using hS_ae)
  have hν_sub_map : ν_sub.map Subtype.val = ν_neg := by
    dsimp only [ν_sub]
    rw [map_comap_subtypeVal hS_meas, Measure.restrict_eq_self_of_ae_mem hS_ae]
  let extCoord : ℤ → S_neg → X₀
    | Int.ofNat k => fun y => Φ^[k] (y.1 0)
    | Int.negSucc k => fun y => y.1 (k + 1)
  have hext_rel : ∀ (y : S_neg) (m : ℤ), Φ (extCoord m y) = extCoord (m + 1) y := by
    intro y m
    cases m with
    | ofNat k =>
      have : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl
      rw [this]
      dsimp only [extCoord]
      rw [Function.iterate_succ_apply']
    | negSucc k =>
      cases k with
      | zero =>
        change Φ (y.1 1) = Φ^[0] (y.1 0)
        exact y.2 0
      | succ k =>
        have : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
        rw [this]
        exact y.2 (k + 1)
  let extFromNeg : S_neg → NaturalExtSpace Φ := fun y => ⟨fun m => extCoord m y, hext_rel y⟩
  have hext_meas : Measurable extFromNeg := by
    refine Measurable.subtype_mk (Measurable.of_eval fun m => ?_)
    cases m with
    | ofNat k =>
      exact (hΦ.measurable.iterate k).comp ((measurable_pi_apply 0).comp measurable_subtypeVal)
    | negSucc k =>
      exact (measurable_pi_apply (k + 1)).comp measurable_subtypeVal
  let μtilde : Measure (NaturalExtSpace Φ) := ν_sub.map extFromNeg
  have hprob_tilde : IsProbabilityMeasure μtilde :=
    ⟨by rw [Measure.map_apply hext_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hproj_neg : ∀ n : ℕ,
      MeasurePreserving (naturalExtProj (Φ := Φ) (-(n : ℤ))) μtilde μ₀ := by
    intro n
    refine ⟨naturalExtProj_measurable _, ?_⟩
    dsimp only [μtilde]
    rw [Measure.map_map (naturalExtProj_measurable _) hext_meas]
    have hcomp : naturalExtProj (Φ := Φ) (-(n : ℤ)) ∘ extFromNeg =
        (fun z : ℕ → X₀ => z n) ∘ (Subtype.val : S_neg → (ℕ → X₀)) := by
      ext y
      cases n with
      | zero => rfl
      | succ k => rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_subtypeVal,
      hν_sub_map, h_marg n]
  refine ⟨μtilde, hprob_tilde, fun m => ?_⟩
  by_cases hm : 0 ≤ m
  · have hm_eq : m = 0 + (m.toNat : ℤ) := by omega
    have hfun : naturalExtProj (Φ := Φ) m = Φ^[m.toNat] ∘ naturalExtProj 0 := by
      ext x
      have h := naturalExtProj_add_nat (Φ := Φ) 0 m.toNat x
      rwa [← hm_eq] at h
    rw [hfun]
    exact (hΦ.iterate m.toNat).comp (by simpa using hproj_neg 0)
  · have hm_eq : m = -(((-m).toNat : ℕ) : ℤ) := by omega
    rw [hm_eq]
    exact hproj_neg (-m).toNat

private def naturalExtZrAction {r : ℕ}
    {X₀ : Type} [mX₀ : MeasurableSpace X₀]
    {μ₀ : Measure X₀} [IsProbabilityMeasure μ₀]
    (Φ : X₀ → X₀) (hΦ : MeasurePreserving Φ μ₀ μ₀)
    (H₀ : ZrAction (r - 1) X₀ μ₀)
    (hcomm : ∀ w x₀, H₀.act w (Φ x₀) = Φ (H₀.act w x₀))
    (μtilde : Measure (NaturalExtSpace Φ))
    (hproj : ∀ m : ℤ, MeasurePreserving (naturalExtProj (Φ := Φ) m) μtilde μ₀) :
    ZrAction r (NaturalExtSpace Φ) μtilde where
  act := naturalExtShift H₀.act hcomm
  act_zero x := by
    apply Subtype.ext
    ext n
    dsimp only [naturalExtShift]
    have hw : (fun c : Fin (r - 1) => (0 : Fin r → ℤ) ⟨c.val, by omega⟩) = 0 := rfl
    have ht : (if h : 1 ≤ r then (0 : Fin r → ℤ) ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) = 0 := by
      split_ifs <;> rfl
    rw [hw, H₀.act_zero, ht, add_zero]
  act_add v w x := by
    apply Subtype.ext
    ext n
    dsimp only [naturalExtShift]
    have hvw : (fun c : Fin (r - 1) => (v + w) ⟨c.val, by omega⟩) =
        (fun c : Fin (r - 1) => v ⟨c.val, by omega⟩) +
        (fun c : Fin (r - 1) => w ⟨c.val, by omega⟩) := rfl
    rw [hvw, H₀.act_add]
    congr 2
    split_ifs <;> simp [Pi.add_apply, add_assoc]
  mp v := by
    let w : Fin (r - 1) → ℤ := fun c => v ⟨c.val, by omega⟩
    let t : ℤ := if h : 1 ≤ r then v ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
    have hmeas : Measurable (naturalExtShift H₀.act hcomm v) :=
      Measurable.subtype_mk (Measurable.of_eval fun n =>
        (H₀.mp w).measurable.comp (naturalExtProj_measurable (n + t)))
    refine ⟨hmeas, ?_⟩
    refine naturalExt_measure_ext hΦ.measurable (fun m => ?_) hproj
    refine ⟨naturalExtProj_measurable m, ?_⟩
    rw [Measure.map_map (naturalExtProj_measurable m) hmeas]
    have hcomp : naturalExtProj (Φ := Φ) m ∘ naturalExtShift H₀.act hcomm v =
        H₀.act w ∘ naturalExtProj (m + t) := rfl
    rw [hcomp]
    exact ((H₀.mp w).comp (hproj (m + t))).map_eq

private lemma sum_smul_pi_single {r : ℕ} (v : Fin r → ℤ) :
    ∑ c : Fin r, v c • Pi.single c (1 : ℤ) = v := by
  ext d
  simp [Finset.sum_apply, Pi.single_apply]

private lemma pullbackZr_single {r : ℕ} {Y : Type*} [MeasurableSpace Y] {μY : Measure Y}
    (TY : ZrAction r Y μY) :
    TY.pullbackZr (fun c : Fin r => Pi.single c (1 : ℤ)) = TY := by
  cases TY
  simp only [MPAction.pullbackZr, MPAction.mk.injEq]
  ext v y
  rw [sum_smul_pi_single]

private lemma pullbackHom_single {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) :
    pullbackHom φ (fun c : Fin r => Pi.single c (1 : ℤ)) = φ := by
  apply AddMonoidHom.ext
  intro v
  change φ (∑ c : Fin r, v c • Pi.single c (1 : ℤ)) = φ v
  rw [sum_smul_pi_single]

private lemma halfspace_reduction_zr
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {Y : Type} [mY : MeasurableSpace Y]
    {μY : Measure Y} [IsProbabilityMeasure μY]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (TY : ZrAction r Y μY)
    (P : Fin k → PolyVec r) (l : Fin k)
    (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsPolyTransverse P l φ)
    (CF : CovariantFiltration TY φ)
    (optA : Option (AdmissibleCocycle TY P l))
    (f : Fin k → Y → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μY)
    (hfl_top : Measurable[CF.top] (f l))
    (hfl_tail : μY[f l | CF.tail] =ᵐ[μY] 0) :
    ∀ᵐ x ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f x)) atTop (𝓝 0)) := by
  let e_gens : Fin r → (Fin r → ℤ) := fun c => Pi.single c (1 : ℤ)
  have hTY_eq : TY.pullbackZr e_gens = TY := pullbackZr_single TY
  have hφ_pull : IsPolyTransverse P l (pullbackHom φ e_gens) := by
    rwa [pullbackHom_single]
  have hgen : ∀ (T' : ZrAction r Y μY), TY.pullbackZr e_gens = T' →
      ∀ (optA' : Option (AdmissibleCocycle T' P l)),
        ∀ᵐ x ∂μY,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T' P l optA' f x)) atTop (𝓝 0)) ∧
          (∀ w : ℕ → ℂ, IsAnyNilsequence w →
            Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T' P l optA' f x)) atTop (𝓝 0)) := by
    rintro _ rfl optA'
    exact theorem_2_b_halfspace_reduction hHK hMST hr hk TY e_gens P l φ hφ_pull CF
      optA' f hf hfl_top hfl_tail
  exact hgen TY hTY_eq optA

private lemma nilsequence_const_converges (hLeib : LeibmanPolyInput)
    {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) := by
  rcases hw with ⟨s, _, hws⟩
  have hbasic : ∀ u : ℕ → ℂ, BasicNilsequence s u →
      ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N u (fun _ => 1)) atTop (𝓝 L) := by
    rintro u ⟨d, N_grp, inst1, inst2, inst3, inst4, inst5, inst6, Γ, inst7, inst8, inst9,
      F, τ, x₀, _, hu⟩
    let g : ℤ → N_grp := fun n => τ ^ n
    have hg : IsPolyGroupSeq g := by
      refine ⟨1, fun _ => τ, fun _ => Polynomial.X, fun n => ?_⟩
      simp [g]
    obtain ⟨L, hL⟩ := @hLeib d N_grp inst1 inst2 inst3 inst4 inst5 inst6 Γ inst7 inst8 inst9
      g hg F x₀
    refine ⟨L, hL.congr fun M => ?_⟩
    unfold weightedAvg
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : (1 : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
    have htoNat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [mul_one, hu n.toNat]
    dsimp only [g]
    conv_lhs => rw [← htoNat]
    rw [zpow_natCast]
  have hAvgDiff : ∀ (u₁ u₂ : ℕ → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ n : ℕ, 1 ≤ n → ‖u₁ n - u₂ n‖ ≤ ε) →
      ∀ N : ℕ, 1 ≤ N →
        ‖weightedAvg N u₁ (fun _ => 1) - weightedAvg N u₂ (fun _ => 1)‖ ≤ ε := by
    intro u₁ u₂ ε hε hbd N hN
    have hsub : weightedAvg N u₁ (fun _ => 1) - weightedAvg N u₂ (fun _ => 1) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat) := by
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat)‖ ≤
        (N : ℝ) * ε := by
      calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat)‖
          ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖u₁ n.toNat - u₂ n.toNat‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ε := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : (1 : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
            exact hbd n.toNat (by omega)
        _ = (N : ℝ) * ε := by
            simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            have : ((N : ℤ) + 1 - 1).toNat = N := by omega
            rw [this]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc ((N : ℝ)⁻¹) * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat)‖
        ≤ ((N : ℝ)⁻¹) * ((N : ℝ) * ε) := by gcongr
      _ = ε := inv_mul_cancel_left₀ hNpos.ne' ε
  suffices hCauchy : CauchySeq (fun N : ℕ => weightedAvg N w (fun _ => 1)) by
    exact cauchySeq_tendsto_of_complete hCauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨u, hu_basic, hu_approx⟩ := hws (ε / 4) (by linarith)
  obtain ⟨L_u, hLu⟩ := hbasic u hu_basic
  have hu_cauchy : CauchySeq (fun N : ℕ => weightedAvg N u (fun _ => 1)) := hLu.cauchySeq
  rw [Metric.cauchySeq_iff] at hu_cauchy
  obtain ⟨N₀, hN₀⟩ := hu_cauchy (ε / 4) (by linarith)
  refine ⟨max 1 N₀, fun M₁ hM₁ M₂ hM₂ => ?_⟩
  have hM₁_1 : 1 ≤ M₁ := (le_max_left 1 N₀).trans hM₁
  have hM₂_1 : 1 ≤ M₂ := (le_max_left 1 N₀).trans hM₂
  have h1 := hAvgDiff w u (ε / 4) (by linarith) hu_approx M₁ hM₁_1
  have h2 := hAvgDiff w u (ε / 4) (by linarith) hu_approx M₂ hM₂_1
  have h3 := hN₀ M₁ ((le_max_right 1 N₀).trans hM₁) M₂ ((le_max_right 1 N₀).trans hM₂)
  rw [dist_eq_norm] at h3 ⊢
  have htri : ‖weightedAvg M₁ w (fun _ => 1) - weightedAvg M₂ w (fun _ => 1)‖ ≤
      ‖weightedAvg M₁ w (fun _ => 1) - weightedAvg M₁ u (fun _ => 1)‖ +
      ‖weightedAvg M₁ u (fun _ => 1) - weightedAvg M₂ u (fun _ => 1)‖ +
      ‖weightedAvg M₂ w (fun _ => 1) - weightedAvg M₂ u (fun _ => 1)‖ := by
    have heq : weightedAvg M₁ w (fun _ => 1) - weightedAvg M₂ w (fun _ => 1) =
        (weightedAvg M₁ w (fun _ => 1) - weightedAvg M₁ u (fun _ => 1)) +
        (weightedAvg M₁ u (fun _ => 1) - weightedAvg M₂ u (fun _ => 1)) -
        (weightedAvg M₂ w (fun _ => 1) - weightedAvg M₂ u (fun _ => 1)) := by ring
    rw [heq]
    have h4 := norm_sub_le
      ((weightedAvg M₁ w (fun _ => 1) - weightedAvg M₁ u (fun _ => 1)) +
       (weightedAvg M₁ u (fun _ => 1) - weightedAvg M₂ u (fun _ => 1)))
      (weightedAvg M₂ w (fun _ => 1) - weightedAvg M₂ u (fun _ => 1))
    have h5 := norm_add_le
      (weightedAvg M₁ w (fun _ => 1) - weightedAvg M₁ u (fun _ => 1))
      (weightedAvg M₁ u (fun _ => 1) - weightedAvg M₂ u (fun _ => 1))
    linarith
  linarith

private lemma fin_prod_telescope {k : ℕ} (a b : Fin k → ℂ) :
    ∏ m : Fin k, a m =
      (∏ m : Fin k, b m) +
      ∑ l : Fin k, ∏ m : Fin k,
        (if m.val < l.val then b m else if m = l then a m - b m else a m) := by
  let P_step : ℕ → ℂ := fun j => ∏ m : Fin k, (if m.val < j then b m else a m)
  have hP0 : P_step 0 = ∏ m : Fin k, a m := by
    refine Finset.prod_congr rfl fun m _ => ?_
    simp
  have hPk : P_step k = ∏ m : Fin k, b m := by
    refine Finset.prod_congr rfl fun m _ => ?_
    exact ite_eq_left m.isLt
  have hstep : ∀ l : Fin k,
      P_step l.val - P_step (l.val + 1) =
        ∏ m : Fin k, (if m.val < l.val then b m else if m = l then a m - b m else a m) := by
    intro l
    have h1 := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin k => if m.val < l.val then b m else a m) (Finset.mem_univ l)).symm
    have h2 := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin k => if m.val < l.val + 1 then b m else a m) (Finset.mem_univ l)).symm
    have h3 := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin k => if m.val < l.val then b m else if m = l then a m - b m else a m)
      (Finset.mem_univ l)).symm
    change P_step l.val = _ at h1
    change P_step (l.val + 1) = _ at h2
    rw [h1, h2, h3]
    simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
    have herase : (∏ x ∈ Finset.univ.erase l, if x.val < l.val + 1 then b x else a x) =
        ∏ x ∈ Finset.univ.erase l, if x.val < l.val then b x else a x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x.val ≠ l.val := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
      have hiff : (x.val < l.val + 1) ↔ (x.val < l.val) := by omega
      simp [hiff]
    have herase2 : (∏ x ∈ Finset.univ.erase l,
        if x.val < l.val then b x else if x = l then a x - b x else a x) =
        ∏ x ∈ Finset.univ.erase l, if x.val < l.val then b x else a x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [herase, herase2, ← sub_mul]
  have hsum : ∑ l : Fin k, (P_step l.val - P_step (l.val + 1)) = P_step 0 - P_step k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => P_step j - P_step (j + 1)) k]
    exact Finset.sum_range_sub' P_step k
  rw [← hP0, ← hPk]
  calc P_step 0 = P_step k + (P_step 0 - P_step k) := by ring
    _ = P_step k + ∑ l : Fin k, (P_step l.val - P_step (l.val + 1)) := by rw [← hsum]
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl fun l _ => hstep l

end NaturalExtHelpers

/-- Theorem 4(a), Part 1: Kolmogorov construction of the natural extension on a standard
probability space, single-slot simultaneous-nilsequence reduction on any commuting extension,
and full convergence when `Φ` is exact and all slots are degree-dominant. -/
theorem theorem_4_a_exact_extension
    (hHK : HostKraCriterionInput) (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    {X₀ : Type} [mX₀ : MeasurableSpace X₀] [StandardBorelSpace X₀]
    {μ₀ : Measure X₀} [IsProbabilityMeasure μ₀]
    (Φ : X₀ → X₀) (hΦ : MeasurePreserving Φ μ₀ μ₀)
    (H₀ : ZrAction (r - 1) X₀ μ₀)
    (hcomm : ∀ w x₀, H₀.act w (Φ x₀) = Φ (H₀.act w x₀)) :
    ∃! μtilde : Measure (NaturalExtSpace Φ),
      ∃ (_ : IsProbabilityMeasure μtilde)
        (Ttilde : ZrAction r (NaturalExtSpace Φ) μtilde),
        (∀ v x, Ttilde.act v x = naturalExtShift H₀.act hcomm v x) ∧
        MeasurePreserving (naturalExtProj (Φ := Φ) 0) μtilde μ₀ ∧
        (∀ {Y : Type} [MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
           (TY : ZrAction r Y μY) (π : Y → NaturalExtSpace Φ),
           IsCommutingExtension Ttilde TY π →
           ∀ (P : Fin k → PolyVec r) (l : Fin k),
             (1 ≤ (P l ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree ∧
               degPolyVec (P l) ≤ (P l ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree) →
             (∀ m : Fin k, m ≠ l →
               1 ≤ ((P l - P m) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree ∧
               degPolyVec (P l - P m) ≤
                 ((P l - P m) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree) →
             ∀ (optA : Option (AdmissibleCocycle TY P l))
               (f : Fin k → Y → ℂ), (∀ m, MemLp (f m) ⊤ μY) →
               ∀ (f_tilde : NaturalExtSpace Φ → ℂ), MemLp f_tilde ⊤ μtilde →
               (∀ y, f l y = f_tilde (π y)) →
               μtilde[f_tilde | (endoTail Φ).comap (naturalExtProj 0)] =ᵐ[μtilde] 0 →
               ∀ᵐ y ∂μY,
                 (∀ q : ℕ, 1 ≤ q →
                   Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f y))
                     atTop (𝓝 0)) ∧
                 (∀ w : ℕ → ℂ, IsAnyNilsequence w →
                   Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f y))
                     atTop (𝓝 0))) ∧
        ((∀ s : Set X₀, MeasurableSet[endoTail Φ] s → μ₀ s = 0 ∨ μ₀ s = 1) →
          ∀ (P : Fin k → PolyVec r),
            (∀ m : Fin k,
              1 ≤ (P m ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree ∧
              degPolyVec (P m) ≤ (P m ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree) →
            (∀ m m' : Fin k, m ≠ m' →
              1 ≤ ((P m - P m') ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree ∧
              degPolyVec (P m - P m') ≤
                ((P m - P m') ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩).natDegree) →
            ∀ (f : Fin k → NaturalExtSpace Φ → ℂ), (∀ m, MemLp (f m) ⊤ μtilde) →
              ∀ᵐ x ∂μtilde, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
                ∃ L : ℂ,
                  Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
                  Tendsto (fun N : ℕ => weightedAvg N w (polyProd Ttilde.act P f x))
                    atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μtilde))) := by
  obtain ⟨μtilde, hprob_tilde, hproj⟩ := exists_naturalExtMeasure Φ hΦ
  let Ttilde : ZrAction r (NaturalExtSpace Φ) μtilde :=
    naturalExtZrAction Φ hΦ H₀ hcomm μtilde hproj
  let r_last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hsingle :
      ∀ {Y : Type} [mY : MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
        (TY : ZrAction r Y μY) (π : Y → NaturalExtSpace Φ),
        IsCommutingExtension Ttilde TY π →
        ∀ (P : Fin k → PolyVec r) (l : Fin k),
          (1 ≤ (P l r_last).natDegree ∧ degPolyVec (P l) ≤ (P l r_last).natDegree) →
          (∀ m : Fin k, m ≠ l →
            1 ≤ ((P l - P m) r_last).natDegree ∧
            degPolyVec (P l - P m) ≤ ((P l - P m) r_last).natDegree) →
          ∀ (optA : Option (AdmissibleCocycle TY P l))
            (f : Fin k → Y → ℂ), (∀ m, MemLp (f m) ⊤ μY) →
            ∀ (f_tilde : NaturalExtSpace Φ → ℂ), MemLp f_tilde ⊤ μtilde →
            (∀ y, f l y = f_tilde (π y)) →
            μtilde[f_tilde | (endoTail Φ).comap (naturalExtProj 0)] =ᵐ[μtilde] 0 →
            ∀ᵐ y ∂μY,
              (∀ q : ℕ, 1 ≤ q →
                Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f y))
                  atTop (𝓝 0)) ∧
              (∀ w : ℕ → ℂ, IsAnyNilsequence w →
                Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f y))
                  atTop (𝓝 0)) := by
    intro Y mY μY _ TY π hπ P l hPl hPdiff optA f hf f_tilde hf_tilde hfl_eq hcond
    let φ : (Fin r → ℤ) →+ ℤ := -(Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) r_last)
    have hcompHom : ∀ Q : PolyVec r, compHom φ Q = -(Q r_last) := by
      intro Q
      unfold compHom
      rw [Finset.sum_eq_single r_last]
      · have h1 : φ (Pi.single r_last 1) = -1 := by simp [φ]
        rw [h1]; simp
      · intro c _ hc
        have h0 : φ (Pi.single c 1) = 0 := by simp [φ, Pi.single_eq_of_ne' hc]
        rw [h0]; simp
      · intro h; exact absurd (Finset.mem_univ r_last) h
    have hφ_trans : IsPolyTransverse P l φ := by
      have hdeg_eq : ∀ Q : PolyVec r,
          degPolyVec Q ≤ (Q r_last).natDegree → degPolyVec Q = (Q r_last).natDegree :=
        fun Q hle => le_antisymm hle (Finset.le_sup (f := fun c => (Q c).natDegree) (Finset.mem_univ r_last))
      refine ⟨?_, ?_, fun m hm => ⟨?_, ?_⟩⟩
      · rw [hcompHom, Polynomial.natDegree_neg, hdeg_eq (P l) hPl.2]
      · rw [hdeg_eq (P l) hPl.2]; exact hPl.1
      · rw [hcompHom, Polynomial.natDegree_neg, hdeg_eq (P l - P m) (hPdiff m hm).2]
      · rw [hdeg_eq (P l - P m) (hPdiff m hm).2]; exact (hPdiff m hm).1
    have hH₀_comap : ∀ w : Fin (r - 1) → ℤ, mX₀.comap (H₀.act w) = mX₀ := by
      intro w
      apply le_antisymm (H₀.mp w).measurable.comap_le
      have hid : H₀.act (-w) ∘ H₀.act w = id := by
        ext x₀; simp [← H₀.act_add, H₀.act_zero]
      calc mX₀ = mX₀.comap id := MeasurableSpace.comap_id.symm
        _ = mX₀.comap (H₀.act (-w) ∘ H₀.act w) := by rw [hid]
        _ = (mX₀.comap (H₀.act (-w))).comap (H₀.act w) := by rw [← MeasurableSpace.comap_comp]
        _ ≤ mX₀.comap (H₀.act w) := MeasurableSpace.comap_mono (H₀.mp (-w)).measurable.comap_le
    let CF : CovariantFiltration TY φ :=
      { F := fun m => mX₀.comap (naturalExtProj (Φ := Φ) (-m) ∘ π)
        le_ambient := fun m => ((naturalExtProj_measurable (-m)).comp hπ.mp.measurable).comap_le
        mono := fun m₁ m₂ hm => by
          let d : ℕ := (m₂ - m₁).toNat
          have hd : -m₁ = -m₂ + (d : ℤ) := by omega
          have hfun : naturalExtProj (Φ := Φ) (-m₁) ∘ π =
              Φ^[d] ∘ (naturalExtProj (Φ := Φ) (-m₂) ∘ π) := by
            ext y
            dsimp only [Function.comp_apply]
            rw [hd, naturalExtProj_add_nat]
          change mX₀.comap (naturalExtProj (Φ := Φ) (-m₁) ∘ π) ≤
            mX₀.comap (naturalExtProj (Φ := Φ) (-m₂) ∘ π)
          rw [hfun, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (hΦ.measurable.iterate d).comap_le
        covariant := fun v m => by
          let w : Fin (r - 1) → ℤ := fun c => v ⟨c.val, by omega⟩
          have hfun : (naturalExtProj (Φ := Φ) (-m) ∘ π) ∘ TY.act v =
              H₀.act w ∘ (naturalExtProj (Φ := Φ) (-(m + φ v)) ∘ π) := by
            ext y
            dsimp only [Function.comp_apply]
            rw [hπ.equivariant v y]
            change H₀.act w ((π y).1 (-m + if h : 1 ≤ r then v ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0)) =
              H₀.act w ((π y).1 (-(m + φ v)))
            rw [dite_eq_left hr]
            have hidx : -m + v r_last = -(m + φ v) := by
              change -m + v r_last = -(m + (-v r_last))
              ring
            rw [hidx]
          change (mX₀.comap (naturalExtProj (Φ := Φ) (-m) ∘ π)).comap (TY.act v) =
            mX₀.comap (naturalExtProj (Φ := Φ) (-(m + φ v)) ∘ π)
          rw [MeasurableSpace.comap_comp, hfun, ← MeasurableSpace.comap_comp, hH₀_comap w] }
    have hCF_top : CF.top = (inferInstance : MeasurableSpace (NaturalExtSpace Φ)).comap π := by
      apply le_antisymm
      · refine iSup_le fun m => ?_
        change mX₀.comap (naturalExtProj (Φ := Φ) (-m) ∘ π) ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (naturalExtProj_measurable (-m)).comap_le
      · suffices hle : (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) ≤ CF.top.map π by
          intro s hs
          rcases hs with ⟨T, hT, rfl⟩
          exact hle T hT
        rw [generateFrom_naturalExtCylinders Φ]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨n, A, hA, rfl⟩
        change MeasurableSet[CF.top] (π ⁻¹' (naturalExtProj (Φ := Φ) n ⁻¹' A))
        have hn : π ⁻¹' (naturalExtProj (Φ := Φ) n ⁻¹' A) =
            (naturalExtProj (Φ := Φ) (-(-n)) ∘ π) ⁻¹' A := by
          ext y; simp [naturalExtProj]
        rw [hn]
        exact (le_iSup (fun m : ℤ => mX₀.comap (naturalExtProj (Φ := Φ) (-m) ∘ π)) (-n))
          _ ⟨A, hA, rfl⟩
    obtain ⟨B, h', _, hh'_meas, _, hf_tilde_ae⟩ := exists_bdd_ae_eq_of_memLp_top hf_tilde
    let g_tilde : NaturalExtSpace Φ → ℂ := fun x => (B : ℂ) * h' x
    have hg_meas : Measurable g_tilde := measurable_const.mul hh'_meas
    have hg_memLp : MemLp g_tilde ⊤ μtilde := hf_tilde.ae_eq hf_tilde_ae
    let f' : Fin k → Y → ℂ := fun m => if m = l then g_tilde ∘ π else f m
    have hfl_ae_f' : f l =ᵐ[μY] f' l := by
      have h1 : f_tilde ∘ π =ᵐ[μY] g_tilde ∘ π :=
        hπ.mp.quasiMeasurePreserving.ae_eq_comp hf_tilde_ae
      have h2 : f l = f_tilde ∘ π := funext hfl_eq
      have h3 : f' l = g_tilde ∘ π := ite_eq_left rfl
      rw [h2, h3]
      exact h1
    have hf'_memLp : ∀ m : Fin k, MemLp (f' m) ⊤ μY := by
      intro m
      by_cases hml : m = l
      · subst hml; exact (hf m).ae_eq hfl_ae_f'
      · simp [f', hml, hf m]
    have hf'_top : Measurable[CF.top] (f' l) := by
      have h3 : f' l = g_tilde ∘ π := ite_eq_left rfl
      rw [h3, hCF_top]
      exact hg_meas.comp (Measurable.of_comap_le le_rfl)
    have hf'_tail : μY[f' l | CF.tail] =ᵐ[μY] 0 := by
      have htail_le : CF.tail ≤ mY :=
        (iInf_le CF.F 0).trans (CF.le_ambient 0)
      have hf'l_int : Integrable (f' l) μY := (hf'_memLp l).integrable le_top
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq htail_le hf'l_int
        (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
      rw [Pi.zero_def, integral_zero]
      let q : Y → X₀ := naturalExtProj (Φ := Φ) 0 ∘ π
      have hq_mp : MeasurePreserving q μY μ₀ := (hproj 0).comp hπ.mp
      have hs_m : ∀ m : ℕ, 1 ≤ m →
          ∃ A : Set X₀, MeasurableSet[mX₀] A ∧ s = q ⁻¹' ((Φ^[m]) ⁻¹' A) := by
        intro m _
        have hsm : MeasurableSet[CF.F (-(m : ℤ))] s :=
          (iInf_le CF.F (-(m : ℤ))) s hs
        rcases hsm with ⟨A, hA, rfl⟩
        refine ⟨A, hA, ?_⟩
        ext y
        simp only [Set.mem_preimage, Function.comp_apply, q]
        have hm_eq : -(-(m : ℤ)) = 0 + (m : ℤ) := by ring
        rw [hm_eq, naturalExtProj_add_nat]
      choose A hA_meas hs_eq using
        (fun m : { m : ℕ // 1 ≤ m } => hs_m m.1 m.2)
      let B_set : ℕ → Set X₀ := fun m =>
        if hm : 1 ≤ m then (Φ^[m]) ⁻¹' A ⟨m, hm⟩ else ∅
      have hB_meas0 : ∀ m : ℕ, 1 ≤ m → MeasurableSet[mX₀] (B_set m) := by
        intro m hm
        simp only [B_set, dite_eq_left hm]
        exact (hA_meas ⟨m, hm⟩).preimage (hΦ.measurable.iterate m)
      have hB_meas_comap : ∀ N₀ m : ℕ, 1 ≤ N₀ → N₀ ≤ m →
          MeasurableSet[mX₀.comap (Φ^[N₀])] (B_set m) := by
        intro N₀ m hN₀ hNm
        have hm1 : 1 ≤ m := hN₀.trans hNm
        simp only [B_set, dite_eq_left hm1]
        refine ⟨(Φ^[m - N₀]) ⁻¹' A ⟨m, hm1⟩,
          (hA_meas ⟨m, hm1⟩).preimage (hΦ.measurable.iterate (m - N₀)), ?_⟩
        ext x₀
        simp only [Set.mem_preimage]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hNm]
      have hB_pre : ∀ m : ℕ, 1 ≤ m → q ⁻¹' B_set m = s := by
        intro m hm
        simp only [B_set, dite_eq_left hm]
        exact (hs_eq ⟨m, hm⟩).symm
      have hB_ae_eq : ∀ m : ℕ, 1 ≤ m → ∀ᵐ x₀ ∂μ₀, (x₀ ∈ B_set m ↔ x₀ ∈ B_set 1) := by
        intro m hm
        let D : Set X₀ := (B_set m \ B_set 1) ∪ (B_set 1 \ B_set m)
        have hD_meas : MeasurableSet[mX₀] D :=
          ((hB_meas0 m hm).diff (hB_meas0 1 le_rfl)).union
            ((hB_meas0 1 le_rfl).diff (hB_meas0 m hm))
        have hD_pre : q ⁻¹' D = ∅ := by
          ext y
          simp only [D, Set.preimage_union, Set.preimage_sdiff,
            hB_pre m hm, hB_pre 1 le_rfl, sdiff_self, Set.bot_eq_empty, Set.union_self,
            Set.mem_empty_iff_false]
        have hD_zero : μ₀ D = 0 := by
          rw [← hq_mp.measure_preimage hD_meas.nullMeasurableSet, hD_pre, measure_empty]
        rw [ae_iff]
        convert hD_zero using 2
        ext x₀
        simp only [D, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff]
        tauto
      let C_set : ℕ → Set X₀ := fun N => ⋃ (m : ℕ) (_ : N ≤ m), B_set m
      let B_inf : Set X₀ := ⋂ (N : ℕ) (_ : 1 ≤ N), C_set N
      have hB_inf_tail : MeasurableSet[endoTail Φ] B_inf := by
        unfold endoTail
        rw [MeasurableSpace.measurableSet_iInf]
        intro N₀
        rw [MeasurableSpace.measurableSet_iInf]
        intro hN₀
        have hB_inf_eq : B_inf = ⋂ (N : ℕ) (_ : N₀ ≤ N), C_set N := by
          ext x₀
          simp only [B_inf, C_set, Set.mem_iInter, Set.mem_iUnion]
          constructor
          · intro hx N hNN₀
            exact hx N (hN₀.trans hNN₀)
          · intro hx N _
            obtain ⟨m, hm, hxm⟩ := hx (max N N₀) (le_max_right N N₀)
            exact ⟨m, (le_max_left N N₀).trans hm, hxm⟩
        rw [hB_inf_eq]
        refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun hNN₀ => ?_
        refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun hNm => ?_
        exact hB_meas_comap N₀ m hN₀ (hNN₀.trans hNm)
      have hB_inf_ae0 : ∀ᵐ x₀ ∂μ₀, (x₀ ∈ B_inf ↔ x₀ ∈ B_set 1) := by
        have hall : ∀ᵐ x₀ ∂μ₀, ∀ m : ℕ, 1 ≤ m → (x₀ ∈ B_set m ↔ x₀ ∈ B_set 1) := by
          rw [ae_all_iff]
          intro m
          by_cases hm : 1 ≤ m
          · filter_upwards [hB_ae_eq m hm] with x₀ hx₀ _ using hx₀
          · exact ae_of_all _ fun _ h => absurd h hm
        filter_upwards [hall] with x₀ hx₀
        simp only [B_inf, C_set, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro h
          obtain ⟨m, hm, hxm⟩ := h 1 le_rfl
          exact (hx₀ m hm).mp hxm
        · intro h1 N hN
          exact ⟨N, le_rfl, (hx₀ N hN).mpr h1⟩
      have hs_ae_eq : (s : Set Y) =ᵐ[μY] (q ⁻¹' B_inf : Set Y) := by
        have hpull : ∀ᵐ y ∂μY, (q y ∈ B_inf ↔ q y ∈ B_set 1) :=
          hq_mp.quasiMeasurePreserving.tendsto_ae.eventually hB_inf_ae0
        filter_upwards [hpull] with y hy
        rw [← hB_pre 1 le_rfl]
        exact hy.symm
      let S_tilde : Set (NaturalExtSpace Φ) := naturalExtProj (Φ := Φ) 0 ⁻¹' B_inf
      have hS_tilde_tail :
          MeasurableSet[(endoTail Φ).comap (naturalExtProj (Φ := Φ) 0)] S_tilde :=
        ⟨B_inf, hB_inf_tail, rfl⟩
      have htail_tilde_le :
          (endoTail Φ).comap (naturalExtProj (Φ := Φ) 0) ≤
            (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) := by
        have hendo_le : endoTail Φ ≤ mX₀ :=
          (iInf₂_le 1 le_rfl).trans (hΦ.measurable.iterate 1).comap_le
        exact (MeasurableSpace.comap_mono hendo_le).trans
          ((naturalExtProj_measurable (Φ := Φ) 0).comap_le)
      have hS_tilde_meas : MeasurableSet S_tilde := htail_tilde_le S_tilde hS_tilde_tail
      have hf'l_eq : f' l = g_tilde ∘ π := ite_eq_left rfl
      rw [setIntegral_congr_set hs_ae_eq, hf'l_eq]
      change (0 : ℂ) = ∫ y in π ⁻¹' S_tilde, g_tilde (π y) ∂μY
      have hf_int_tilde : Integrable f_tilde μtilde := hf_tilde.integrable le_top
      rw [← setIntegral_map hS_tilde_meas hg_meas.aestronglyMeasurable hπ.mp.measurable.aemeasurable,
        hπ.mp.map_eq,
        setIntegral_congr_ae hS_tilde_meas (hf_tilde_ae.symm.mono fun x hx _ => hx),
        ← setIntegral_condExp htail_tilde_le hf_int_tilde hS_tilde_tail,
        setIntegral_congr_ae hS_tilde_meas (hcond.mono fun x hx _ => hx),
        Pi.zero_def, integral_zero]
    have h2b' := halfspace_reduction_zr hHK hMST hr hk TY P l φ hφ_trans CF
      optA f' hf'_memLp hf'_top hf'_tail
    have hall_n : ∀ᵐ y ∂μY, ∀ n : ℤ,
        twistedPolyProd TY P l optA f' y n = twistedPolyProd TY P l optA f y n := by
      rw [ae_all_iff]
      intro n
      have hn_ae : ∀ᵐ y ∂μY,
          f l (TY.act (evalPolyVec (P l) n) y) = f' l (TY.act (evalPolyVec (P l) n) y) :=
        (TY.mp (evalPolyVec (P l) n)).quasiMeasurePreserving.tendsto_ae.eventually hfl_ae_f'
      filter_upwards [hn_ae] with y hy
      have hprod : polyProd TY.act P f' y n = polyProd TY.act P f y n := by
        unfold polyProd
        refine Finset.prod_congr rfl fun m _ => ?_
        by_cases hml : m = l
        · subst hml; exact hy.symm
        · simp [f', hml]
      cases optA with
      | none => exact hprod
      | some C =>
        unfold twistedPolyProd
        rw [hprod]
    filter_upwards [h2b', hall_n] with y hy hfun_eq
    have hseq : twistedPolyProd TY P l optA f' y = twistedPolyProd TY P l optA f y :=
      funext hfun_eq
    rwa [← hseq]
  have hfull :
      (∀ s : Set X₀, MeasurableSet[endoTail Φ] s → μ₀ s = 0 ∨ μ₀ s = 1) →
        ∀ (P : Fin k → PolyVec r),
          (∀ m : Fin k,
            1 ≤ (P m r_last).natDegree ∧ degPolyVec (P m) ≤ (P m r_last).natDegree) →
          (∀ m m' : Fin k, m ≠ m' →
            1 ≤ ((P m - P m') r_last).natDegree ∧
            degPolyVec (P m - P m') ≤ ((P m - P m') r_last).natDegree) →
          ∀ (f : Fin k → NaturalExtSpace Φ → ℂ), (∀ m, MemLp (f m) ⊤ μtilde) →
            ∀ᵐ x ∂μtilde, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
              ∃ L : ℂ,
                Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
                Tendsto (fun N : ℕ => weightedAvg N w (polyProd Ttilde.act P f x))
                  atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μtilde)) := by
    intro hexact P hPm hPdiff f hf
    let c : Fin k → ℂ := fun m => ∫ z, f m z ∂μtilde
    let g : Fin k → NaturalExtSpace Φ → ℂ := fun m z => f m z - c m
    have hℳ_le :
        (endoTail Φ).comap (naturalExtProj (Φ := Φ) 0) ≤
          (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) := by
      have hendo_le : endoTail Φ ≤ mX₀ :=
        (iInf₂_le 1 le_rfl).trans (hΦ.measurable.iterate 1).comap_le
      exact (MeasurableSpace.comap_mono hendo_le).trans
        ((naturalExtProj_measurable (Φ := Φ) 0).comap_le)
    have hg_memLp : ∀ m : Fin k, MemLp (g m) ⊤ μtilde :=
      fun m => (hf m).sub (memLp_const (c m))
    have hg_cond : ∀ l : Fin k,
        μtilde[g l | (endoTail Φ).comap (naturalExtProj (Φ := Φ) 0)] =ᵐ[μtilde] 0 := by
      intro l
      have hgl_int : Integrable (g l) μtilde := (hg_memLp l).integrable le_top
      have hfl_int : Integrable (f l) μtilde := (hf l).integrable le_top
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq hℳ_le hgl_int
        (fun _ _ _ => integrableOn_zero) (fun S hS _ => ?_) aestronglyMeasurable_zero
      rw [Pi.zero_def, integral_zero]
      rcases hS with ⟨s, hs, rfl⟩
      have hendo_le0 : endoTail Φ ≤ mX₀ :=
        iInf₂_le_of_le 1 le_rfl (hΦ.measurable.iterate 1).comap_le
      have hs0 : MeasurableSet[mX₀] s := hendo_le0 s hs
      have hμS : μtilde (naturalExtProj (Φ := Φ) 0 ⁻¹' s) = μ₀ s :=
        (hproj 0).measure_preimage hs0.nullMeasurableSet
      rcases hexact s hs with hs_zero | hs_one
      · rw [setIntegral_measure_zero _ (by rw [hμS, hs_zero])]
      · have hcompl0 : μtilde ((naturalExtProj (Φ := Φ) 0 ⁻¹' s)ᶜ) = 0 := by
          rw [prob_compl_eq_zero_iff (hℳ_le _ ⟨s, hs, rfl⟩), hμS, hs_one]
        have hae_univ : (naturalExtProj (Φ := Φ) 0 ⁻¹' s : Set (NaturalExtSpace Φ)) =ᵐ[μtilde]
            Set.univ := by
          have hmem : ∀ᵐ x ∂μtilde, x ∈ naturalExtProj (Φ := Φ) 0 ⁻¹' s := by
            rw [ae_iff]
            exact hcompl0
          filter_upwards [hmem] with x hx
          simp [hx]
        rw [setIntegral_congr_set hae_univ, setIntegral_univ]
        change (0 : ℂ) = ∫ z, (f l z - c l) ∂μtilde
        rw [integral_sub hfl_int (integrable_const (c l)), integral_const,
          probReal_univ, one_smul]
        exact (sub_self (c l)).symm
    let f_hyb : Fin k → Fin k → NaturalExtSpace Φ → ℂ := fun l m =>
      if m.val < l.val then (fun _ => c m) else if m = l then g l else f m
    have hhyb_ae : ∀ l : Fin k, ∀ᵐ x ∂μtilde,
        ∀ w : ℕ → ℂ, IsAnyNilsequence w →
          Tendsto (fun N : ℕ => weightedAvg N w (polyProd Ttilde.act P (f_hyb l) x))
            atTop (𝓝 0) := by
      intro l
      have hcomm_id : IsCommutingExtension Ttilde Ttilde id :=
        ⟨MeasurePreserving.id μtilde, fun _ _ => rfl⟩
      have hhyb_memLp : ∀ m : Fin k, MemLp (f_hyb l m) ⊤ μtilde := by
        intro m
        dsimp only [f_hyb]
        split_ifs
        · exact memLp_const (c m)
        · exact hg_memLp l
        · exact hf m
      have hhyb_l : ∀ x : NaturalExtSpace Φ, f_hyb l l x = g l (id x) := by
        intro x
        simp [f_hyb]
      have hres := hsingle Ttilde id hcomm_id P l (hPm l) (fun m hm => hPdiff l m hm.symm)
        none (f_hyb l) hhyb_memLp (g l) (hg_memLp l) hhyb_l (hg_cond l)
      filter_upwards [hres] with x hx
      exact hx.2
    have hall_hyb : ∀ᵐ x ∂μtilde, ∀ l : Fin k, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (polyProd Ttilde.act P (f_hyb l) x))
          atTop (𝓝 0) :=
      ae_all_iff.mpr hhyb_ae
    filter_upwards [hall_hyb] with x hx w hw
    obtain ⟨L, hL⟩ := nilsequence_const_converges hLeib hw
    refine ⟨L, hL, ?_⟩
    have htele : ∀ N : ℕ,
        weightedAvg N w (polyProd Ttilde.act P f x) =
          (∏ m : Fin k, c m) * weightedAvg N w (fun _ => 1) +
          ∑ l : Fin k, weightedAvg N w (polyProd Ttilde.act P (f_hyb l) x) := by
      intro N
      have hpt : ∀ n : ℤ,
          polyProd Ttilde.act P f x n =
            (∏ m : Fin k, c m) +
            ∑ l : Fin k, polyProd Ttilde.act P (f_hyb l) x n := by
        intro n
        unfold polyProd
        have h1 := fin_prod_telescope
          (fun m : Fin k => f m (Ttilde.act (evalPolyVec (P m) n) x)) c
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        refine Finset.prod_congr rfl fun m _ => ?_
        dsimp only [f_hyb, g]
        split_ifs with hlt heq
        · rfl
        · subst heq; rfl
        · rfl
      unfold weightedAvg
      simp_rw [hpt, mul_add, Finset.sum_add_distrib]
      rw [mul_add]
      congr 1
      · simp only [mul_one, ← Finset.sum_mul]
        ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    simp_rw [htele]
    have hsum0 : Tendsto (fun N : ℕ =>
        ∑ l : Fin k, weightedAvg N w (polyProd Ttilde.act P (f_hyb l) x))
        atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = ∑ _l : Fin k, (0 : ℂ) := Finset.sum_const_zero.symm
      rw [h0]
      exact tendsto_finsetSum Finset.univ fun l _ => hx l w hw
    have hconst : Tendsto (fun N : ℕ => (∏ m : Fin k, c m) * weightedAvg N w (fun _ => 1))
        atTop (𝓝 ((∏ m : Fin k, c m) * L)) :=
      tendsto_const_nhds.mul hL
    have htot := hconst.add hsum0
    rw [add_zero, mul_comm _ L] at htot
    exact htot
  refine ⟨μtilde, ⟨hprob_tilde, Ttilde, fun _ _ => rfl, hproj 0, hsingle, hfull⟩, ?_⟩
  rintro μ' ⟨hprob', Ttilde', hact', hproj0', _, _⟩
  refine naturalExt_measure_ext hΦ.measurable (fun m => ?_) hproj
  let v : Fin r → ℤ := Pi.single r_last m
  have hcomp : naturalExtProj (Φ := Φ) m = naturalExtProj 0 ∘ Ttilde'.act v := by
    ext x
    dsimp only [Function.comp_apply]
    rw [hact' v x]
    change x.1 m = H₀.act (fun c : Fin (r - 1) => v ⟨c.val, by omega⟩)
      (x.1 (0 + if h : 1 ≤ r then v ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0))
    have hw0 : (fun c : Fin (r - 1) => v ⟨c.val, by omega⟩) = 0 := by
      ext c
      have hne : (⟨c.val, by omega⟩ : Fin r) ≠ r_last := by
        intro h
        have := congrArg Fin.val h
        dsimp only [r_last] at this
        omega
      simp [v, Pi.single_eq_of_ne hne]
    rw [hw0, H₀.act_zero, dite_eq_left hr]
    change x.1 m = x.1 (0 + v r_last)
    simp [v]
  rw [hcomp]
  exact hproj0'.comp (Ttilde'.mp v)

/-! ## Section 2: Finite quasigroup bipermutive CA invariance, exactness, and order-5 loop -/

section QuasigroupCAHelpers

private lemma loop5_not_isotopic_group (G : Type) [Group G] :
    ¬ AreIsotopic loop5Op (fun a b : G => a * b) := by
  rintro ⟨α, β, γ, hiso⟩
  have hid := witness_loop5_basic.2.1
  have hnonassoc := witness_loop5_basic.2.2
  let u : G := α 0
  let v : G := β 0
  have hα : ∀ x : Fin 5, α x = γ x * v⁻¹ := by
    intro x
    have h1 : γ x = α x * v := by
      calc γ x = γ (loop5Op x 0) := by rw [(hid x).2]
        _ = α x * β 0 := hiso x 0
        _ = α x * v := rfl
    rw [h1, mul_inv_cancel_right]
  have hβ : ∀ y : Fin 5, β y = u⁻¹ * γ y := by
    intro y
    have h1 : γ y = u * β y := by
      calc γ y = γ (loop5Op 0 y) := by rw [(hid y).1]
        _ = α 0 * β y := hiso 0 y
        _ = u * β y := rfl
    rw [h1, inv_mul_cancel_left]
  let φ : Fin 5 → G := fun x => u⁻¹ * γ x * v⁻¹
  have hφ_hom : ∀ x y : Fin 5, φ (loop5Op x y) = φ x * φ y := by
    intro x y
    dsimp only [φ]
    rw [hiso x y, hα x, hβ y]
    group
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp only [φ] at hxy
    have h1 : u * (u⁻¹ * γ x * v⁻¹) * v = u * (u⁻¹ * γ y * v⁻¹) * v := by rw [hxy]
    have h2 : γ x = γ y := by simpa [mul_assoc] using h1
    exact γ.injective h2
  apply hnonassoc
  apply hφ_inj
  rw [hφ_hom, hφ_hom, hφ_hom, hφ_hom, mul_assoc]

private lemma uniform_mA_isProb {A₀ : Type*} [Fintype A₀] [MeasurableSpace A₀]
    [DiscreteMeasurableSpace A₀] (hcard : 2 ≤ Fintype.card A₀) :
    IsProbabilityMeasure (((Fintype.card A₀ : ℝ≥0∞)⁻¹) • (Measure.count : Measure A₀)) := by
  constructor
  have huniv : (Set.univ : Set A₀) = (↑(Finset.univ : Finset A₀) : Set A₀) := by simp
  rw [smul_apply, smul_eq_mul, huniv, Measure.count_apply_finset, Finset.card_univ]
  have hne0 : (Fintype.card A₀ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show Fintype.card A₀ ≠ 0 by omega)
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)

private lemma uniform_mA_singleton {A₀ : Type*} [Fintype A₀] [MeasurableSpace A₀]
    [DiscreteMeasurableSpace A₀] (a : A₀) :
    (((Fintype.card A₀ : ℝ≥0∞)⁻¹) • (Measure.count : Measure A₀)) {a} =
      (Fintype.card A₀ : ℝ≥0∞)⁻¹ := by
  rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

private lemma uniform_pi_singleton {A₀ I : Type*} [Fintype A₀] [MeasurableSpace A₀]
    [DiscreteMeasurableSpace A₀] [Fintype I]
    (hcard : 2 ≤ Fintype.card A₀) (w : I → A₀) :
    let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
    Measure.pi (fun _ : I => mA) {w} = ((Fintype.card A₀ : ℝ≥0∞)⁻¹) ^ Fintype.card I := by
  intro mA
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hset : ({w} : Set (I → A₀)) = Set.univ.pi (fun i : I => ({w i} : Set A₀)) := by
    ext z; simp [funext_iff]
  rw [hset, Measure.pi_pi]
  dsimp only [mA]
  simp_rw [uniform_mA_singleton]
  rw [Finset.prod_const, Finset.card_univ]

private lemma measurePreserving_of_bijective_uniform
    {E₁ E₂ : Type*} [Fintype E₁] [MeasurableSpace E₁] [DiscreteMeasurableSpace E₁]
    [Fintype E₂] [MeasurableSpace E₂] [DiscreteMeasurableSpace E₂]
    {ν₁ : Measure E₁} {ν₂ : Measure E₂} (q : ℝ≥0∞)
    (hν₁ : ∀ x : E₁, ν₁ {x} = q) (hν₂ : ∀ y : E₂, ν₂ {y} = q)
    {f : E₁ → E₂} (hf : Function.Bijective f) :
    MeasurePreserving f ν₁ ν₂ := by
  classical
  have hmeas : Measurable f := measurable_of_countable f
  refine ⟨hmeas, ?_⟩
  let e : E₁ ≃ E₂ := Equiv.ofBijective f hf
  have happly₁ : ∀ S : Set E₁, ν₁ S = (S.toFinset.card : ℝ≥0∞) * q := by
    intro S
    have hS : S = ⋃ x ∈ S.toFinset, ({x} : Set E₁) := by ext x; simp
    nth_rw 1 [hS]
    rw [measure_biUnion_finset]
    · simp_rw [hν₁, Finset.sum_const, nsmul_eq_mul]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro x _
      exact MeasurableSet.of_discrete
  have happly₂ : ∀ T : Set E₂, ν₂ T = (T.toFinset.card : ℝ≥0∞) * q := by
    intro T
    have hT : T = ⋃ y ∈ T.toFinset, ({y} : Set E₂) := by ext y; simp
    nth_rw 1 [hT]
    rw [measure_biUnion_finset]
    · simp_rw [hν₂, Finset.sum_const, nsmul_eq_mul]
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro x _
      exact MeasurableSet.of_discrete
  ext T hT
  rw [Measure.map_apply hmeas hT, happly₁ (f ⁻¹' T), happly₂ T]
  congr 2
  have hcard_eq : (f ⁻¹' T).toFinset.card = T.toFinset.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      have : f x ∈ T := by simpa using hx
      simpa [e] using this
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      have hyT : y ∈ T := by simpa using hy
      have : f (e.symm y) = y := e.apply_symm_apply y
      simp [this, hyT]
  exact hcard_eq

private lemma ca_iter_dependsOn {A₀ : Type*} (op : A₀ → A₀ → A₀) :
    ∀ (m : ℕ) (j : ℤ) (x₁ x₂ : ℤ → A₀),
      (∀ i : ℤ, j ≤ i → i ≤ j + (m : ℤ) → x₁ i = x₂ i) →
      ((bipermutiveCA op)^[m] x₁) j = ((bipermutiveCA op)^[m] x₂) j := by
  intro m
  induction m with
  | zero =>
    intro j x₁ x₂ h
    exact h j le_rfl (by omega)
  | succ m ih =>
    intro j x₁ x₂ h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change op (((bipermutiveCA op)^[m] x₁) j) (((bipermutiveCA op)^[m] x₁) (j + 1)) =
      op (((bipermutiveCA op)^[m] x₂) j) (((bipermutiveCA op)^[m] x₂) (j + 1))
    rw [ih j x₁ x₂ (fun i h1 h2 => h i h1 (by omega)),
      ih (j + 1) x₁ x₂ (fun i h1 h2 => h i (by omega) (by omega))]

private lemma ca_triangle_unique {A₀ : Type*} {op : A₀ → A₀ → A₀} (hq : IsQuasigroup op) :
    ∀ (m : ℕ) (c d p : ℤ), c ≤ p → p ≤ d + 1 →
      ∀ (x₁ x₂ : ℤ → A₀),
        (∀ k : ℤ, p ≤ k → k < p + (m : ℤ) → x₁ k = x₂ k) →
        (∀ j : ℤ, c ≤ j → j ≤ d → ((bipermutiveCA op)^[m] x₁) j = ((bipermutiveCA op)^[m] x₂) j) →
        ∀ i : ℤ, c ≤ i → i ≤ d + (m : ℤ) → x₁ i = x₂ i := by
  intro m
  induction m with
  | zero =>
    intro c d p _ _ x₁ x₂ _ htop i hci hid
    simpa using htop i hci (by omega)
  | succ m ih =>
    intro c d p hcp hpd x₁ x₂ hbot htop
    have hrow1 : ∀ j : ℤ, c ≤ j → j ≤ d + (m : ℤ) →
        bipermutiveCA op x₁ j = bipermutiveCA op x₂ j := by
      refine ih c d p hcp hpd (bipermutiveCA op x₁) (bipermutiveCA op x₂) ?_ ?_
      · intro k hpk hk
        unfold bipermutiveCA
        rw [hbot k hpk (by omega), hbot (k + 1) (by omega) (by omega)]
      · intro j hcj hjd
        have h1 := htop j hcj hjd
        rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at h1
    have hp0 : x₁ p = x₂ p := hbot p le_rfl (by omega)
    have hright : ∀ n : ℕ, p + (n : ℤ) ≤ d + ((m + 1 : ℕ) : ℤ) →
        x₁ (p + (n : ℤ)) = x₂ (p + (n : ℤ)) := by
      intro n
      induction n with
      | zero => intro _; simpa using hp0
      | succ n ihn =>
        intro hle
        have hprev := ihn (by omega)
        have hca := hrow1 (p + (n : ℤ)) (by omega) (by omega)
        unfold bipermutiveCA at hca
        rw [hprev] at hca
        have hidx : p + ((n + 1 : ℕ) : ℤ) = p + (n : ℤ) + 1 := by omega
        rw [hidx]
        exact (hq.1 (x₂ (p + (n : ℤ)))).1 hca
    have hleft : ∀ n : ℕ, c ≤ p - (n : ℤ) →
        x₁ (p - (n : ℤ)) = x₂ (p - (n : ℤ)) := by
      intro n
      induction n with
      | zero => intro _; simpa using hp0
      | succ n ihn =>
        intro hge
        have hprev := ihn (by omega)
        have hca := hrow1 (p - ((n + 1 : ℕ) : ℤ)) hge (by omega)
        unfold bipermutiveCA at hca
        have hidx : p - ((n + 1 : ℕ) : ℤ) + 1 = p - (n : ℤ) := by omega
        rw [hidx, hprev] at hca
        exact (hq.2 (x₂ (p - (n : ℤ)))).1 hca
    intro i hci hid
    by_cases hpi : p ≤ i
    · let n : ℕ := (i - p).toNat
      have hi : i = p + (n : ℤ) := by omega
      rw [hi]
      exact hright n (by omega)
    · let n : ℕ := (p - i).toNat
      have hi : i = p - (n : ℤ) := by omega
      rw [hi]
      exact hleft n (by omega)

private lemma ca_joint_law_prod
    {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀]
    (hcard : 2 ≤ Fintype.card A₀) {op : A₀ → A₀ → A₀} (hq : IsQuasigroup op)
    (m : ℕ) (c d p : ℤ) (hcp : c ≤ p) (hpd : p ≤ d + 1) :
    let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
    let μ₀ : Measure (ℤ → A₀) := Measure.infinitePi (fun _ : ℤ => mA)
    let K : Finset ℤ := Finset.Ico p (p + (m : ℤ))
    let J : Finset ℤ := Finset.Icc c d
    μ₀.map (fun x : ℤ → A₀ => (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))) =
      (μ₀.map K.restrict).prod (μ₀.map J.restrict) := by
  intro mA μ₀ K J
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hne : Nonempty A₀ := Fintype.card_pos_iff.mp (by omega)
  let a₀ : A₀ := Classical.choice hne
  let I : Finset ℤ := Finset.Icc c (d + (m : ℤ))
  let extZ : (I → A₀) → (ℤ → A₀) := fun z i => if hi : i ∈ I then z ⟨i, hi⟩ else a₀
  let Ψ : (I → A₀) → (K → A₀) × (J → A₀) := fun z =>
    (K.restrict (extZ z), J.restrict ((bipermutiveCA op)^[m] (extZ z)))
  have hK_sub : K ⊆ I := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_Icc]
    omega
  have hΨ_inj : Function.Injective Ψ := by
    intro z₁ z₂ hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    have hbot : ∀ k : ℤ, p ≤ k → k < p + (m : ℤ) → extZ z₁ k = extZ z₂ k := by
      intro k h1k h2k
      have hkK : k ∈ K := Finset.mem_Ico.mpr ⟨h1k, h2k⟩
      exact congrFun h1 ⟨k, hkK⟩
    have htop : ∀ j : ℤ, c ≤ j → j ≤ d →
        ((bipermutiveCA op)^[m] (extZ z₁)) j = ((bipermutiveCA op)^[m] (extZ z₂)) j := by
      intro j h1j h2j
      have hjJ : j ∈ J := Finset.mem_Icc.mpr ⟨h1j, h2j⟩
      exact congrFun h2 ⟨j, hjJ⟩
    have hall := ca_triangle_unique hq m c d p hcp hpd (extZ z₁) (extZ z₂) hbot htop
    ext ⟨i, hi⟩
    have hi_bd := Finset.mem_Icc.mp hi
    have heq := hall i hi_bd.1 hi_bd.2
    simpa [extZ, hi] using heq
  have hcard_I : I.card = K.card + J.card := by
    simp only [I, K, J, Int.card_Icc, Int.card_Ico]
    omega
  have hcard_types : Fintype.card (I → A₀) = Fintype.card ((K → A₀) × (J → A₀)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe]
    rw [hcard_I, pow_add]
  have hΨ_bij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, hcard_types⟩
  let q_val : ℝ≥0∞ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) ^ I.card
  have hπ_I : ∀ z : I → A₀, Measure.pi (fun _ : I => mA) {z} = q_val := by
    intro z
    rw [uniform_pi_singleton hcard z]
    simp [q_val]
  have hπ_KJ : ∀ y : (K → A₀) × (J → A₀),
      ((Measure.pi (fun _ : K => mA)).prod (Measure.pi (fun _ : J => mA))) {y} = q_val := by
    rintro ⟨u, v⟩
    have hsing : ({(u, v)} : Set ((K → A₀) × (J → A₀))) = ({u} : Set (K → A₀)) ×ˢ ({v} : Set (J → A₀)) := by
      ext ⟨u', v'⟩; simp
    rw [hsing, Measure.prod_prod, uniform_pi_singleton hcard u, uniform_pi_singleton hcard v]
    simp only [Fintype.card_coe, q_val, hcard_I, pow_add]
  have hΨ_mp : MeasurePreserving Ψ
      (Measure.pi (fun _ : I => mA))
      ((Measure.pi (fun _ : K => mA)).prod (Measure.pi (fun _ : J => mA))) :=
    measurePreserving_of_bijective_uniform q_val hπ_I hπ_KJ hΨ_bij
  have hfactor : (fun x : ℤ → A₀ => (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))) =
      Ψ ∘ I.restrict := by
    ext x
    · rename_i k
      have hkI : k.1 ∈ I := hK_sub k.2
      change x k.1 = extZ (I.restrict x) k.1
      simp [extZ, hkI, Finset.restrict]
    · rename_i j
      change ((bipermutiveCA op)^[m] x) j.1 = ((bipermutiveCA op)^[m] (extZ (I.restrict x))) j.1
      refine ca_iter_dependsOn op m j.1 x (extZ (I.restrict x)) fun i hji hij => ?_
      have hj_bd := Finset.mem_Icc.mp j.2
      have hiI : i ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp [extZ, hiI, Finset.restrict]
  rw [hfactor, ← Measure.map_map hΨ_mp.measurable (Finset.measurable_restrict I),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact hΨ_mp.map_eq

private lemma bipermutiveCA_measurable {A₀ : Type*} [Fintype A₀] [MeasurableSpace A₀]
    [DiscreteMeasurableSpace A₀] (op : A₀ → A₀ → A₀) :
    Measurable (bipermutiveCA op) := by
  have hop_meas : Measurable (fun p : A₀ × A₀ => op p.1 p.2) :=
    measurable_of_countable _
  unfold bipermutiveCA
  refine Measurable.of_eval fun n => ?_
  exact hop_meas.comp
    ((measurable_pi_apply (X := fun _ : ℤ => A₀) n).prodMk
      (measurable_pi_apply (X := fun _ : ℤ => A₀) (n + 1)))

private lemma bipermutiveCA_measurePreserving
    {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀]
    (hcard : 2 ≤ Fintype.card A₀) {op : A₀ → A₀ → A₀} (hq : IsQuasigroup op) :
    let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
    let μ₀ : Measure (ℤ → A₀) := Measure.infinitePi (fun _ : ℤ => mA)
    MeasurePreserving (bipermutiveCA op) μ₀ μ₀ := by
  intro mA μ₀
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hΦ_meas : Measurable (bipermutiveCA op) := bipermutiveCA_measurable op
  refine ⟨hΦ_meas, ?_⟩
  have : IsProbabilityMeasure (μ₀.map (bipermutiveCA op)) :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (measurableCylinders (fun _ : ℤ => A₀))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
    (by rw [measure_univ, measure_univ])
  intro C hC
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  let c : ℤ := if hs : s.Nonempty then s.min' hs else 0
  let d : ℤ := if hs : s.Nonempty then s.max' hs else 0
  have hcd : c ≤ d := by
    by_cases hs : s.Nonempty
    · simp only [c, d, dite_eq_left hs]
      exact Finset.min'_le s _ (Finset.max'_mem s hs)
    · simp [c, d, hs]
  let J : Finset ℤ := Finset.Icc c d
  have hsJ : s ⊆ J := by
    intro i hi
    have hs : s.Nonempty := ⟨i, hi⟩
    simp only [J, Finset.mem_Icc, c, d, dite_eq_left hs]
    exact ⟨Finset.min'_le s i hi, Finset.le_max' s i hi⟩
  have hlaw := ca_joint_law_prod hcard hq 1 c d c le_rfl (by omega)
  dsimp only at hlaw
  have hsnd := congrArg (fun ν => ν.map Prod.snd) hlaw
  have h1 : (μ₀.map (fun x : ℤ → A₀ =>
      ((Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict x, J.restrict ((bipermutiveCA op)^[1] x)))).map
      Prod.snd = (μ₀.map (bipermutiveCA op)).map J.restrict := by
    have hf1 : Measurable (fun x : ℤ → A₀ =>
        ((Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict x, J.restrict ((bipermutiveCA op)^[1] x))) :=
      (Finset.measurable_restrict _).prodMk ((Finset.measurable_restrict J).comp (hΦ_meas.iterate 1))
    rw [Measure.map_map measurable_snd hf1, Measure.map_map (Finset.measurable_restrict J) hΦ_meas]
    rfl
  have h2 : ((μ₀.map (Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict).prod (μ₀.map J.restrict)).map
      Prod.snd = μ₀.map J.restrict := by
    have : IsProbabilityMeasure (μ₀.map (Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict) :=
      ⟨by rw [Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩
    simp [Measure.map_snd_prod]
  change (μ₀.map (fun x : ℤ → A₀ =>
      ((Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict x, J.restrict ((bipermutiveCA op)^[1] x)))).map
      Prod.snd =
    ((μ₀.map (Finset.Ico c (c + ((1 : ℕ) : ℤ))).restrict).prod (μ₀.map J.restrict)).map Prod.snd
    at hsnd
  rw [h1, h2] at hsnd
  have hrestrict_s : (μ₀.map (bipermutiveCA op)).map s.restrict = μ₀.map s.restrict := by
    have hcomp : s.restrict (π := fun _ : ℤ => A₀) = Finset.restrict₂ hsJ ∘ J.restrict := rfl
    rw [hcomp, ← Measure.map_map (Finset.measurable_restrict₂ hsJ) (Finset.measurable_restrict J),
      hsnd, Measure.map_map (Finset.measurable_restrict₂ hsJ) (Finset.measurable_restrict J)]
  rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict s) hS, hrestrict_s,
    Measure.map_apply (Finset.measurable_restrict s) hS]

private lemma bipermutiveCA_cyl_indep
    {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀]
    (hcard : 2 ≤ Fintype.card A₀) {op : A₀ → A₀ → A₀} (hq : IsQuasigroup op) :
    let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
    let μ₀ : Measure (ℤ → A₀) := Measure.infinitePi (fun _ : ℤ => mA)
    ∀ s : Set (ℤ → A₀), MeasurableSet[endoTail (bipermutiveCA op)] s →
      ∀ C ∈ measurableCylinders (fun _ : ℤ => A₀), μ₀ (C ∩ s) = μ₀ C * μ₀ s := by
  intro mA μ₀ s hs C hC
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hΦ_mp : MeasurePreserving (bipermutiveCA op) μ₀ μ₀ :=
    bipermutiveCA_measurePreserving hcard hq
  obtain ⟨s₁, S₁, _, rfl⟩ := (mem_measurableCylinders C).mp hC
  let p : ℤ := if hs₁ : s₁.Nonempty then s₁.min' hs₁ else 0
  let b : ℤ := if hs₁ : s₁.Nonempty then s₁.max' hs₁ else 0
  have hpb : p ≤ b := by
    by_cases hs₁ : s₁.Nonempty
    · simp only [p, b, dite_eq_left hs₁]
      exact Finset.min'_le s₁ _ (Finset.max'_mem s₁ hs₁)
    · simp [p, b, hs₁]
  let m : ℕ := (b - p + 1).toNat
  have hm1 : 1 ≤ m := by omega
  let K : Finset ℤ := Finset.Ico p (p + (m : ℤ))
  have hs₁K : s₁ ⊆ K := by
    intro i hi
    have hs₁ : s₁.Nonempty := ⟨i, hi⟩
    have hip : p ≤ i := by
      simp only [p, dite_eq_left hs₁]; exact Finset.min'_le s₁ i hi
    have hib : i ≤ b := by
      simp only [b, dite_eq_left hs₁]; exact Finset.le_max' s₁ i hi
    rw [Finset.mem_Ico]
    omega
  let hΦm := hΦ_mp.iterate m
  let ρ₁ : Measure (ℤ → A₀) := (μ₀.restrict (cylinder s₁ S₁)).map ((bipermutiveCA op)^[m])
  let ρ₂ : Measure (ℤ → A₀) := (μ₀ (cylinder s₁ S₁)) • μ₀
  have hρ₁_univ : ρ₁ Set.univ = μ₀ (cylinder s₁ S₁) := by
    dsimp only [ρ₁]
    rw [Measure.map_apply hΦm.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
  have hρ₂_univ : ρ₂ Set.univ = μ₀ (cylinder s₁ S₁) := by
    dsimp only [ρ₂]
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have : IsFiniteMeasure ρ₁ := ⟨by
    rw [hρ₁_univ]; exact measure_lt_top μ₀ _⟩
  have hρ_eq : ρ₁ = ρ₂ := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : ℤ => A₀))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
      (hρ₁_univ.trans hρ₂_univ.symm)
    intro D hD
    have hD_meas : MeasurableSet D := MeasurableSet.of_mem_measurableCylinders hD
    obtain ⟨s₂, S₂, _, rfl⟩ := (mem_measurableCylinders D).mp hD
    let c : ℤ := if hs₂ : s₂.Nonempty then min p (s₂.min' hs₂) else p
    let d : ℤ := if hs₂ : s₂.Nonempty then max b (s₂.max' hs₂) else b
    have hcp : c ≤ p := by
      by_cases hs₂ : s₂.Nonempty
      · simp [c, dite_eq_left hs₂]
      · simp [c, hs₂]
    have hbd : b ≤ d := by
      by_cases hs₂ : s₂.Nonempty
      · simp [d, dite_eq_left hs₂]
      · simp [d, hs₂]
    let J : Finset ℤ := Finset.Icc c d
    have hs₂J : s₂ ⊆ J := by
      intro j hj
      have hs₂ : s₂.Nonempty := ⟨j, hj⟩
      simp only [J, Finset.mem_Icc, c, d, dite_eq_left hs₂]
      exact ⟨(min_le_right _ _).trans (Finset.min'_le s₂ j hj),
        (Finset.le_max' s₂ j hj).trans (le_max_right _ _)⟩
    let S₁' : Set (K → A₀) := (Finset.restrict₂ (π := fun _ : ℤ => A₀) hs₁K) ⁻¹' S₁
    let S₂' : Set (J → A₀) := (Finset.restrict₂ (π := fun _ : ℤ => A₀) hs₂J) ⁻¹' S₂
    have hS₁'_meas : MeasurableSet S₁' := MeasurableSet.of_discrete
    have hS₂'_meas : MeasurableSet S₂' := MeasurableSet.of_discrete
    have hC_eq : cylinder s₁ S₁ = (K.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₁' := rfl
    have hD_eq : cylinder s₂ S₂ = (J.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₂' := rfl
    have hlaw := ca_joint_law_prod hcard hq m c d p hcp (by omega)
    dsimp only at hlaw
    dsimp only [ρ₁, ρ₂]
    rw [Measure.map_apply hΦm.measurable hD_meas,
      Measure.restrict_apply (hD_meas.preimage hΦm.measurable),
      smul_apply, smul_eq_mul, hC_eq, hD_eq]
    have hpre_prod : ((bipermutiveCA op)^[m] ⁻¹' ((J.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₂')) ∩
        ((K.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₁') =
        (fun x : ℤ → A₀ => (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))) ⁻¹'
          (S₁' ×ˢ S₂') := by
      ext x
      exact And.comm
    have hprod_meas : Measurable (fun x : ℤ → A₀ =>
        (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))) :=
      (Finset.measurable_restrict (X := fun _ : ℤ => A₀) K).prodMk
        ((Finset.measurable_restrict (X := fun _ : ℤ => A₀) J).comp hΦm.measurable)
    rw [hpre_prod]
    calc μ₀ ((fun x : ℤ → A₀ => (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))) ⁻¹'
            (S₁' ×ˢ S₂'))
        = (μ₀.map (fun x : ℤ → A₀ => (K.restrict x, J.restrict ((bipermutiveCA op)^[m] x))))
            (S₁' ×ˢ S₂') :=
          (Measure.map_apply hprod_meas (hS₁'_meas.prod hS₂'_meas)).symm
      _ = ((μ₀.map K.restrict).prod (μ₀.map J.restrict)) (S₁' ×ˢ S₂') := by
          rw [hlaw]
      _ = (μ₀.map K.restrict) S₁' * (μ₀.map J.restrict) S₂' :=
          Measure.prod_prod S₁' S₂'
      _ = μ₀ ((K.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₁') *
          μ₀ ((J.restrict (π := fun _ : ℤ => A₀)) ⁻¹' S₂') := by
          rw [Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℤ => A₀) K) hS₁'_meas,
            Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℤ => A₀) J) hS₂'_meas]
  have hle_m : endoTail (bipermutiveCA op) ≤
      (inferInstance : MeasurableSpace (ℤ → A₀)).comap ((bipermutiveCA op)^[m]) :=
    iInf₂_le (f := fun (m' : ℕ) (_ : 1 ≤ m') =>
      (inferInstance : MeasurableSpace (ℤ → A₀)).comap ((bipermutiveCA op)^[m'])) m hm1
  have hsm : MeasurableSet[(inferInstance : MeasurableSpace (ℤ → A₀)).comap
      ((bipermutiveCA op)^[m])] s :=
    hle_m s hs
  rcases hsm with ⟨T, hT, rfl⟩
  have heval := congrArg (fun ν => ν T) hρ_eq
  dsimp only [ρ₁, ρ₂] at heval
  rw [Measure.map_apply hΦm.measurable hT,
    Measure.restrict_apply (hT.preimage hΦm.measurable),
    smul_apply, smul_eq_mul] at heval
  rw [Set.inter_comm, heval, hΦm.measure_preimage hT.nullMeasurableSet]

private lemma bipermutiveCA_exact
    {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀]
    (hcard : 2 ≤ Fintype.card A₀) {op : A₀ → A₀ → A₀} (hq : IsQuasigroup op) :
    let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
    let μ₀ : Measure (ℤ → A₀) := Measure.infinitePi (fun _ : ℤ => mA)
    ∀ s : Set (ℤ → A₀), MeasurableSet[endoTail (bipermutiveCA op)] s →
      μ₀ s = 0 ∨ μ₀ s = 1 := by
  intro mA μ₀ s hs
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hΦ_mp : MeasurePreserving (bipermutiveCA op) μ₀ μ₀ :=
    bipermutiveCA_measurePreserving hcard hq
  have hendo_le : endoTail (bipermutiveCA op) ≤ (inferInstance : MeasurableSpace (ℤ → A₀)) :=
    iInf₂_le_of_le 1 le_rfl (hΦ_mp.measurable.iterate 1).comap_le
  have hs_meas : MeasurableSet s := hendo_le s hs
  have hcyl_indep := bipermutiveCA_cyl_indep hcard hq s hs
  let ν₁ : Measure (ℤ → A₀) := μ₀.restrict s
  let ν₂ : Measure (ℤ → A₀) := (μ₀ s) • μ₀
  have hν₁_univ : ν₁ Set.univ = μ₀ s := Measure.restrict_apply_univ s
  have hν₂_univ : ν₂ Set.univ = μ₀ s := by
    dsimp only [ν₂]; rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hν_eq : ν₁ = ν₂ := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : ℤ => A₀))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
      (hν₁_univ.trans hν₂_univ.symm)
    intro C hC
    have hC_meas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    dsimp only [ν₁, ν₂]
    rw [Measure.restrict_apply hC_meas, hcyl_indep C hC, smul_apply, smul_eq_mul, mul_comm]
  have hself := congrArg (fun ν => ν s) hν_eq
  dsimp only [ν₁, ν₂] at hself
  rw [Measure.restrict_apply hs_meas, Set.inter_self, smul_apply, smul_eq_mul] at hself
  by_cases h0 : μ₀ s = 0
  · exact Or.inl h0
  · right
    have hfin : μ₀ s ≠ ⊤ := measure_ne_top μ₀ s
    have hmul : μ₀ s * 1 = μ₀ s * μ₀ s := by
      conv_lhs => rw [mul_one, hself]
    exact ((ENNReal.mul_right_inj h0 hfin).mp hmul).symm

end QuasigroupCAHelpers

/-! ## Section 3: Zero `ℤ^2`-entropy of the natural extension of a bipermutive quasigroup CA -/

section ZeroEntropyCAHelpers

private lemma part_prob_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (P : MeasPartition mX) (i : Fin P.n) :
    0 ≤ (μ (P.parts i)).toReal :=
  ENNReal.toReal_nonneg

private lemma part_prob_le_one {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX) (i : Fin P.n) :
    (μ (P.parts i)).toReal ≤ 1 := by
  have hle : μ (P.parts i) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

private lemma shannonEntropy_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX) :
    0 ≤ shannonEntropy μ P :=
  Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (part_prob_nonneg μ P i) (part_prob_le_one μ P i)

private lemma sum_toReal_inter_partition {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX)
    {S : Set X} (hS : MeasurableSet S) :
    ∑ i : Fin P.n, (μ (P.parts i ∩ S)).toReal = (μ S).toReal := by
  have hcov : S = ⋃ i ∈ (Finset.univ : Finset (Fin P.n)), (P.parts i ∩ S) := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx⟩ => hx⟩
    have hxP : x ∈ ⋃ i, P.parts i := by rw [P.cover]; trivial
    rcases Set.mem_iUnion.mp hxP with ⟨i, hi⟩
    exact ⟨i, hi, hx⟩
  have hμ : μ S = ∑ i : Fin P.n, μ (P.parts i ∩ S) := by
    nth_rw 1 [hcov]
    refine measure_biUnion_finset ?_ ?_
    · intro i _ j _ hij
      exact (P.disj hij).mono Set.inter_subset_left Set.inter_subset_left
    · intro i _
      exact (P.meas i).inter hS
  rw [hμ, ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]

private lemma sum_toReal_partition {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX) :
    ∑ i : Fin P.n, (μ (P.parts i)).toReal = 1 := by
  have h := sum_toReal_inter_partition μ P MeasurableSet.univ
  simp only [Set.inter_univ, measure_univ, ENNReal.toReal_one] at h
  exact h

private lemma shannonEntropy_join_eq {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (A B : MeasPartition mX) :
    shannonEntropy μ (A.join B) =
      ∑ i : Fin A.n, ∑ j : Fin B.n, Real.negMulLog (μ (A.parts i ∩ B.parts j)).toReal := by
  unfold shannonEntropy MeasPartition.join
  dsimp only
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp

private lemma shannonEntropy_join_comm {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (A B : MeasPartition mX) :
    shannonEntropy μ (A.join B) = shannonEntropy μ (B.join A) := by
  rw [shannonEntropy_join_eq, shannonEntropy_join_eq, Finset.sum_comm]
  simp_rw [Set.inter_comm]

private lemma shannonEntropy_join_assoc {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (A B C : MeasPartition mX) :
    shannonEntropy μ ((A.join B).join C) = shannonEntropy μ (A.join (B.join C)) := by
  rw [shannonEntropy_join_eq, shannonEntropy_join_eq]
  change (∑ p : Fin (A.n * B.n), ∑ k : Fin C.n,
      Real.negMulLog (μ ((A.join B).parts p ∩ C.parts k)).toReal) =
    ∑ i : Fin A.n, ∑ q : Fin (B.n * C.n),
      Real.negMulLog (μ (A.parts i ∩ (B.join C).parts q)).toReal
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [MeasPartition.join, Set.inter_assoc]

private def finCondEnt {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (A B : MeasPartition mX) : ℝ :=
  shannonEntropy μ (A.join B) - shannonEntropy μ B

private lemma finCondEnt_eq_sum {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : MeasPartition mX) :
    finCondEnt μ A B =
      ∑ j : Fin B.n, (μ (B.parts j)).toReal *
        ∑ i : Fin A.n, Real.negMulLog
          (if (μ (B.parts j)).toReal = 0 then 0
           else (μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal) := by
  unfold finCondEnt
  rw [shannonEntropy_join_eq, Finset.sum_comm]
  unfold shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set q : ℝ := (μ (B.parts j)).toReal
  have hq_sum : ∑ i : Fin A.n, (μ (A.parts i ∩ B.parts j)).toReal = q :=
    sum_toReal_inter_partition μ A (B.meas j)
  by_cases hq0 : q = 0
  · simp only [hq0, ↓reduceIte, Real.negMulLog_zero, Finset.sum_const_zero, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp_le : (μ (A.parts i ∩ B.parts j)).toReal ≤ q :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
    have hp_nn : 0 ≤ (μ (A.parts i ∩ B.parts j)).toReal := ENNReal.toReal_nonneg
    have hp0 : (μ (A.parts i ∩ B.parts j)).toReal = 0 := by linarith
    simp [hp0]
  · simp only [hq0, ↓reduceIte]
    have hexpand : ∀ i : Fin A.n,
        Real.negMulLog (μ (A.parts i ∩ B.parts j)).toReal =
          ((μ (A.parts i ∩ B.parts j)).toReal / q) * Real.negMulLog q +
          q * Real.negMulLog ((μ (A.parts i ∩ B.parts j)).toReal / q) := by
      intro i
      have hmul : q * ((μ (A.parts i ∩ B.parts j)).toReal / q) =
          (μ (A.parts i ∩ B.parts j)).toReal := mul_div_cancel₀ _ hq0
      conv_lhs => rw [← hmul]
      exact Real.negMulLog_mul q ((μ (A.parts i ∩ B.parts j)).toReal / q)
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hq_sum, div_self hq0, one_mul, ← Finset.mul_sum]
    ring

private lemma finCondEnt_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : MeasPartition mX) :
    0 ≤ finCondEnt μ A B := by
  rw [finCondEnt_eq_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  refine mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => ?_)
  split_ifs with hq0
  · simp
  · have hq_pos : 0 < (μ (B.parts j)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
    have hp_le : (μ (A.parts i ∩ B.parts j)).toReal ≤ (μ (B.parts j)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
    exact Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg hq_pos.le)
      ((div_le_one hq_pos).mpr hp_le)

private lemma shannonEntropy_le_join_left {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B : MeasPartition mX) :
    shannonEntropy μ A ≤ shannonEntropy μ (A.join B) := by
  rw [shannonEntropy_join_comm]
  have h := finCondEnt_nonneg μ B A
  unfold finCondEnt at h
  linarith

private lemma finCondEnt_chain {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (A₁ A₂ B : MeasPartition mX) :
    finCondEnt μ (A₁.join A₂) B = finCondEnt μ A₁ (A₂.join B) + finCondEnt μ A₂ B := by
  unfold finCondEnt
  rw [shannonEntropy_join_assoc]
  ring

private lemma finCondEnt_refines_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A B C : MeasPartition mX)
    (hBC : ∀ j : Fin B.n, ∃ k : Fin C.n, B.parts j ⊆ C.parts k) :
    finCondEnt μ A B ≤ finCondEnt μ A C := by
  choose φ hφ using hBC
  have hC_decomp : ∀ k : Fin C.n,
      C.parts k = ⋃ j ∈ Finset.univ.filter (fun j : Fin B.n => φ j = k), B.parts j := by
    intro k
    ext x
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hx => ?_, fun ⟨j, hjk, hxj⟩ => hjk ▸ hφ j hxj⟩
    have hxB : x ∈ ⋃ j, B.parts j := by rw [B.cover]; trivial
    rcases Set.mem_iUnion.mp hxB with ⟨j, hxj⟩
    refine ⟨j, ?_, hxj⟩
    by_contra hne
    exact Set.disjoint_left.mp (C.disj hne) (hφ j hxj) hx
  have hC_sum : ∀ (S : Set X), MeasurableSet S → ∀ k : Fin C.n,
      (μ (S ∩ C.parts k)).toReal =
        ∑ j ∈ Finset.univ.filter (fun j : Fin B.n => φ j = k), (μ (S ∩ B.parts j)).toReal := by
    intro S hS k
    have hset : S ∩ C.parts k =
        ⋃ j ∈ Finset.univ.filter (fun j : Fin B.n => φ j = k), (S ∩ B.parts j) := by
      rw [hC_decomp k, Set.inter_iUnion₂]
    have hμ : μ (S ∩ C.parts k) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin B.n => φ j = k), μ (S ∩ B.parts j) := by
      nth_rw 1 [hset]
      refine measure_biUnion_finset ?_ ?_
      · intro j₁ _ j₂ _ hj
        exact (B.disj hj).mono Set.inter_subset_right Set.inter_subset_right
      · intro j _
        exact hS.inter (B.meas j)
    rw [hμ, ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)]
  rw [finCondEnt_eq_sum μ A B, finCondEnt_eq_sum μ A C]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun k _ => ?_
  set S_k : Finset (Fin B.n) := Finset.univ.filter (fun j => φ j = k)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  set r_k : ℝ := (μ (C.parts k)).toReal
  have hr_sum : r_k = ∑ j ∈ S_k, (μ (B.parts j)).toReal := by
    have h := hC_sum Set.univ MeasurableSet.univ k
    simpa [r_k, S_k] using h
  have hp_sum : (μ (A.parts i ∩ C.parts k)).toReal =
      ∑ j ∈ S_k, (μ (A.parts i ∩ B.parts j)).toReal :=
    hC_sum (A.parts i) (A.meas i) k
  by_cases hr0 : r_k = 0
  · simp only [hr0, ↓reduceIte, Real.negMulLog_zero, mul_zero]
    refine Finset.sum_nonpos fun j hj => ?_
    have hqj_le : (μ (B.parts j)).toReal ≤ r_k := by
      rw [hr_sum]
      exact Finset.single_le_sum
        (f := fun x : Fin B.n => (μ (B.parts x)).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hj
    have hqj0 : (μ (B.parts j)).toReal = 0 :=
      le_antisymm (hqj_le.trans_eq hr0) ENNReal.toReal_nonneg
    simp [hqj0]
  · simp only [hr0, ↓reduceIte]
    have hr_pos : 0 < r_k := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
    let S_pos : Finset (Fin B.n) := S_k.filter (fun j => (μ (B.parts j)).toReal ≠ 0)
    have hsum_eq : ∑ j ∈ S_k, (μ (B.parts j)).toReal *
          Real.negMulLog (if (μ (B.parts j)).toReal = 0 then 0
            else (μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal) =
        r_k * ∑ j ∈ S_pos, ((μ (B.parts j)).toReal / r_k) •
          Real.negMulLog ((μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal) := by
      rw [Finset.mul_sum]
      symm
      refine (Finset.sum_subset (Finset.filter_subset _ S_k) ?_).trans ?_
      · intro j hjS hnot
        have hq0 : (μ (B.parts j)).toReal = 0 := by
          simpa [S_pos, hjS] using hnot
        simp [hq0]
      · refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hq0 : (μ (B.parts j)).toReal = 0
        · simp [hq0]
        · simp only [hq0, ↓reduceIte, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hr0]
    rw [hsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
    have hw_nn : ∀ j ∈ S_pos, 0 ≤ (μ (B.parts j)).toReal / r_k :=
      fun j _ => div_nonneg ENNReal.toReal_nonneg hr_pos.le
    have hw_sum : ∑ j ∈ S_pos, (μ (B.parts j)).toReal / r_k = 1 := by
      rw [← Finset.sum_div]
      have hsub : ∑ j ∈ S_pos, (μ (B.parts j)).toReal = r_k := by
        rw [hr_sum]
        exact Finset.sum_subset (Finset.filter_subset _ S_k) fun j hjS hnot => by
          simpa [S_pos, hjS] using hnot
      rw [hsub, div_self hr0]
    have hz_mem : ∀ j ∈ S_pos,
        (μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal ∈ Set.Ici (0 : ℝ) := by
      intro j hj
      have hq_ne : (μ (B.parts j)).toReal ≠ 0 := (Finset.mem_filter.mp hj).2
      have hq_pos : 0 < (μ (B.parts j)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq_ne)
      exact div_nonneg ENNReal.toReal_nonneg hq_pos.le
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hz_mem
    refine hjensen.trans_eq ?_
    congr 1
    have hcomb : ∑ j ∈ S_pos, ((μ (B.parts j)).toReal / r_k) •
        ((μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal) =
        (∑ j ∈ S_pos, (μ (A.parts i ∩ B.parts j)).toReal) / r_k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hq_ne : (μ (B.parts j)).toReal ≠ 0 := (Finset.mem_filter.mp hj).2
      simp only [smul_eq_mul]
      field_simp [hq_ne, hr0]
    rw [hcomb, hp_sum]
    congr 1
    refine Finset.sum_subset (Finset.filter_subset _ S_k) fun j hjS hnot => ?_
    have hq0 : (μ (B.parts j)).toReal = 0 := by simpa [S_pos, hjS] using hnot
    have hp_le : (μ (A.parts i ∩ B.parts j)).toReal ≤ (μ (B.parts j)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
    exact le_antisymm (hp_le.trans_eq hq0) ENNReal.toReal_nonneg

private lemma finCondEnt_join_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (A₁ A₂ B₁ B₂ : MeasPartition mX) :
    finCondEnt μ (A₁.join A₂) (B₁.join B₂) ≤ finCondEnt μ A₁ B₁ + finCondEnt μ A₂ B₂ := by
  rw [finCondEnt_chain]
  have h1 : finCondEnt μ A₁ (A₂.join (B₁.join B₂)) ≤ finCondEnt μ A₁ B₁ := by
    refine finCondEnt_refines_le μ A₁ _ B₁ fun p => ?_
    let e₁ := finProdFinEquiv.symm p
    let e₂ := finProdFinEquiv.symm e₁.2
    exact ⟨e₂.1, Set.inter_subset_right.trans Set.inter_subset_left⟩
  have h2 : finCondEnt μ A₂ (B₁.join B₂) ≤ finCondEnt μ A₂ B₂ := by
    refine finCondEnt_refines_le μ A₂ _ B₂ fun q => ?_
    let e := finProdFinEquiv.symm q
    exact ⟨e.2, Set.inter_subset_right⟩
  linarith

private lemma finCondEnt_comap_mp {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} {g : X → X} (hg : MeasurePreserving g μ μ)
    (A B : MeasPartition mX) :
    finCondEnt μ (A.comap hg.measurable) (B.comap hg.measurable) = finCondEnt μ A B := by
  unfold finCondEnt
  rw [shannonEntropy_join_eq, shannonEntropy_join_eq]
  unfold shannonEntropy
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change Real.negMulLog (μ (g ⁻¹' (A.parts i ∩ B.parts j))).toReal = _
    rw [hg.measure_preimage ((A.meas i).inter (B.meas j)).nullMeasurableSet]
  · refine Finset.sum_congr rfl fun j _ => ?_
    change Real.negMulLog (μ (g ⁻¹' B.parts j)).toReal = _
    rw [hg.measure_preimage (B.meas j).nullMeasurableSet]

private lemma finCondEnt_joinAlongList_le {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A_act : MPAction G X μ) (Q R : MeasPartition mX) (L : List G) :
    finCondEnt μ (joinAlongList A_act Q L) (joinAlongList A_act R L) ≤
      (L.length : ℝ) * finCondEnt μ Q R := by
  induction L with
  | nil =>
    have htriv : shannonEntropy μ (MeasPartition.trivial mX) = 0 := by
      unfold shannonEntropy MeasPartition.trivial
      simp
    have htriv_join : shannonEntropy μ ((MeasPartition.trivial mX).join (MeasPartition.trivial mX)) = 0 := by
      rw [shannonEntropy_join_eq]
      simp [MeasPartition.trivial]
    simp [joinAlongList, finCondEnt, htriv, htriv_join]
  | cons v vs ih =>
    simp only [joinAlongList, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep := finCondEnt_join_le μ
      (Q.comap (A_act.mp v).measurable) (joinAlongList A_act Q vs)
      (R.comap (A_act.mp v).measurable) (joinAlongList A_act R vs)
    rw [finCondEnt_comap_mp (A_act.mp v) Q R] at hstep
    linarith

private lemma shannonEntropy_le_log_card {X W : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Fintype W] (_hW : 1 ≤ Fintype.card W)
    (P : MeasPartition mX) (res : X → W)
    (hdet : ∀ x y : X, res x = res y → ∀ i : Fin P.n, (x ∈ P.parts i ↔ y ∈ P.parts i)) :
    shannonEntropy μ P ≤ Real.log (Fintype.card W : ℝ) := by
  have hneX : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let S_ne : Finset (Fin P.n) := Finset.univ.filter (fun i => (P.parts i).Nonempty)
  have hSne_nonempty : S_ne.Nonempty := by
    let x₀ : X := Classical.choice hneX
    have hx₀ : x₀ ∈ ⋃ i, P.parts i := by rw [P.cover]; trivial
    rcases Set.mem_iUnion.mp hx₀ with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨x₀, hi₀⟩⟩⟩
  have hSne_pos : 0 < S_ne.card := Finset.card_pos.mpr hSne_nonempty
  have hSne_le : S_ne.card ≤ Fintype.card W := by
    let pick : S_ne → X := fun p => ((Finset.mem_filter.mp p.2).2).some
    have hpick_mem : ∀ p : S_ne, pick p ∈ P.parts p.1 :=
      fun p => ((Finset.mem_filter.mp p.2).2).choose_spec
    have hinj : Function.Injective (fun p : S_ne => res (pick p)) := by
      intro p₁ p₂ hres
      apply Subtype.ext
      have hmem₁ : pick p₂ ∈ P.parts p₁.1 :=
        (hdet (pick p₁) (pick p₂) hres p₁.1).mp (hpick_mem p₁)
      have hmem₂ : pick p₂ ∈ P.parts p₂.1 := hpick_mem p₂
      by_contra hne
      exact Set.disjoint_left.mp (P.disj hne) hmem₁ hmem₂
    simpa using Fintype.card_le_of_injective _ hinj
  have hent_eq : shannonEntropy μ P =
      ∑ i ∈ S_ne, Real.negMulLog (μ (P.parts i)).toReal := by
    unfold shannonEntropy
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
    have hemp : P.parts i = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      simpa [S_ne] using hnot
    simp [hemp]
  have hsum1 : ∑ i ∈ S_ne, (μ (P.parts i)).toReal = 1 := by
    rw [← sum_toReal_partition μ P]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
    have hemp : P.parts i = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      simpa [S_ne] using hnot
    simp [hemp]
  have hSne_real_pos : (0 : ℝ) < (S_ne.card : ℝ) := by exact_mod_cast hSne_pos
  have hw_nn : ∀ _i ∈ S_ne, 0 ≤ ((S_ne.card : ℝ)⁻¹) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ S_ne, ((S_ne.card : ℝ)⁻¹) = 1 := by
    simp [mul_inv_cancel₀ hSne_real_pos.ne']
  have hz_mem : ∀ i ∈ S_ne, (μ (P.parts i)).toReal ∈ Set.Ici (0 : ℝ) :=
    fun _ _ => ENNReal.toReal_nonneg
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hz_mem
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum1, mul_one] at hjensen
  have hinv_log : Real.negMulLog ((S_ne.card : ℝ)⁻¹) =
      ((S_ne.card : ℝ)⁻¹) * Real.log (S_ne.card : ℝ) := by
    unfold Real.negMulLog
    rw [Real.log_inv]
    ring
  rw [hinv_log, ← hent_eq] at hjensen
  have hle_log : shannonEntropy μ P ≤ Real.log (S_ne.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hSne_real_pos.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hSne_real_pos.ne', one_mul, one_mul] at hmul
  exact hle_log.trans (Real.log_le_log hSne_real_pos (by exact_mod_cast hSne_le))

private def rowWindow {A₀ : Type*} (Φ : (ℤ → A₀) → (ℤ → A₀)) (M : ℕ)
    (x : NaturalExtSpace Φ) : Finset.Icc (-2 * (M : ℤ)) (2 * (M : ℤ)) → A₀ :=
  fun j => x.1 (-(M : ℤ)) j.1

private lemma rowWindow_measurable {A₀ : Type*} [MeasurableSpace A₀]
    (Φ : (ℤ → A₀) → (ℤ → A₀)) (M : ℕ) :
    Measurable (rowWindow Φ M) :=
  Measurable.of_eval fun j =>
    (measurable_pi_apply j.1).comp (naturalExtProj_measurable (-(M : ℤ)))

private lemma rowWindow_factors {A₀ : Type*} [Nonempty A₀] (op : A₀ → A₀ → A₀)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    ∃ tr : (Finset.Icc (-2 * (M₂ : ℤ)) (2 * (M₂ : ℤ)) → A₀) →
           (Finset.Icc (-2 * (M₁ : ℤ)) (2 * (M₁ : ℤ)) → A₀),
      rowWindow (bipermutiveCA op) M₁ = tr ∘ rowWindow (bipermutiveCA op) M₂ := by
  let a₀ : A₀ := Classical.arbitrary A₀
  let I₂ : Finset ℤ := Finset.Icc (-2 * (M₂ : ℤ)) (2 * (M₂ : ℤ))
  let ext₂ : (I₂ → A₀) → (ℤ → A₀) := fun w i => if hi : i ∈ I₂ then w ⟨i, hi⟩ else a₀
  let tr : (I₂ → A₀) → (Finset.Icc (-2 * (M₁ : ℤ)) (2 * (M₁ : ℤ)) → A₀) :=
    fun w j => ((bipermutiveCA op)^[M₂ - M₁] (ext₂ w)) j.1
  refine ⟨tr, ?_⟩
  ext x j
  dsimp only [rowWindow, Function.comp_apply, tr]
  have hm_eq : -(M₁ : ℤ) = -(M₂ : ℤ) + ((M₂ - M₁ : ℕ) : ℤ) := by omega
  have hproj_eq : x.1 (-(M₁ : ℤ)) = (bipermutiveCA op)^[M₂ - M₁] (x.1 (-(M₂ : ℤ))) := by
    change naturalExtProj (-(M₁ : ℤ)) x = _
    rw [hm_eq, naturalExtProj_add_nat]
    rfl
  rw [hproj_eq]
  refine ca_iter_dependsOn op (M₂ - M₁) j.1 (x.1 (-(M₂ : ℤ))) (ext₂ (rowWindow (bipermutiveCA op) M₂ x))
    fun i hji hij => ?_
  have hj_bd := Finset.mem_Icc.mp j.2
  have hi_mem : i ∈ I₂ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp [ext₂, hi_mem, rowWindow]

private def rowCylinders {A₀ : Type*} (Φ : (ℤ → A₀) → (ℤ → A₀)) :
    Set (Set (NaturalExtSpace Φ)) :=
  { U | ∃ (M : ℕ) (S : Set (Finset.Icc (-2 * (M : ℤ)) (2 * (M : ℤ)) → A₀)),
      U = rowWindow Φ M ⁻¹' S }

private lemma rowCylinders_measurable {A₀ : Type*} [Fintype A₀] [MeasurableSpace A₀]
    [DiscreteMeasurableSpace A₀] (Φ : (ℤ → A₀) → (ℤ → A₀))
    {U : Set (NaturalExtSpace Φ)} (hU : U ∈ rowCylinders Φ) :
    MeasurableSet U := by
  rcases hU with ⟨M, S, rfl⟩
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  exact hS.preimage (rowWindow_measurable Φ M)

private lemma rowCylinders_upgrade {A₀ : Type*} [Nonempty A₀] (op : A₀ → A₀ → A₀)
    {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    (S : Set (Finset.Icc (-2 * (M₁ : ℤ)) (2 * (M₁ : ℤ)) → A₀)) :
    ∃ S' : Set (Finset.Icc (-2 * (M₂ : ℤ)) (2 * (M₂ : ℤ)) → A₀),
      rowWindow (bipermutiveCA op) M₁ ⁻¹' S = rowWindow (bipermutiveCA op) M₂ ⁻¹' S' := by
  obtain ⟨tr, htr⟩ := rowWindow_factors op hM
  exact ⟨tr ⁻¹' S, by rw [htr]; rfl⟩

private lemma isPiSystem_rowCylinders {A₀ : Type*} [Nonempty A₀] (op : A₀ → A₀ → A₀) :
    IsPiSystem (rowCylinders (bipermutiveCA op)) := by
  rintro U₁ ⟨M₁, S₁, rfl⟩ U₂ ⟨M₂, S₂, rfl⟩ _
  let M : ℕ := max M₁ M₂
  obtain ⟨S₁', hS₁'⟩ := rowCylinders_upgrade op (le_max_left M₁ M₂) S₁
  obtain ⟨S₂', hS₂'⟩ := rowCylinders_upgrade op (le_max_right M₁ M₂) S₂
  exact ⟨M, S₁' ∩ S₂', by rw [hS₁', hS₂']; rfl⟩

private lemma rowCylinders_union {A₀ : Type*} [Nonempty A₀] (op : A₀ → A₀ → A₀)
    {U₁ U₂ : Set (NaturalExtSpace (bipermutiveCA op))}
    (h₁ : U₁ ∈ rowCylinders (bipermutiveCA op))
    (h₂ : U₂ ∈ rowCylinders (bipermutiveCA op)) :
    U₁ ∪ U₂ ∈ rowCylinders (bipermutiveCA op) := by
  rcases h₁ with ⟨M₁, S₁, rfl⟩
  rcases h₂ with ⟨M₂, S₂, rfl⟩
  let M : ℕ := max M₁ M₂
  obtain ⟨S₁', hS₁'⟩ := rowCylinders_upgrade op (le_max_left M₁ M₂) S₁
  obtain ⟨S₂', hS₂'⟩ := rowCylinders_upgrade op (le_max_right M₁ M₂) S₂
  exact ⟨M, S₁' ∪ S₂', by rw [hS₁', hS₂']; rfl⟩

private lemma rowCylinders_finset_biUnion {A₀ : Type*} [Nonempty A₀] (op : A₀ → A₀ → A₀)
    (K : ℕ) (U : ℕ → Set (NaturalExtSpace (bipermutiveCA op)))
    (hU : ∀ n < K, U n ∈ rowCylinders (bipermutiveCA op)) :
    (⋃ n ∈ Finset.range K, U n) ∈ rowCylinders (bipermutiveCA op) := by
  induction K with
  | zero =>
    refine ⟨0, ∅, ?_⟩
    simp
  | succ K ih =>
    have hsplit : (⋃ n ∈ Finset.range (K + 1), U n) =
        (⋃ n ∈ Finset.range K, U n) ∪ U K := by
      ext x
      simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨n, hn, hxn⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact Or.inl ⟨n, hlt, hxn⟩
        · exact Or.inr hxn
      · rintro (⟨n, hlt, hxn⟩ | hxK)
        · exact ⟨n, Nat.lt_succ_of_lt hlt, hxn⟩
        · exact ⟨K, Nat.lt_succ_self K, hxK⟩
    rw [hsplit]
    exact rowCylinders_union op (ih fun n hn => hU n (Nat.lt_succ_of_lt hn))
      (hU K (Nat.lt_succ_self K))

private lemma generateFrom_rowCylinders {A₀ : Type*} [Fintype A₀]
    [mA₀ : MeasurableSpace A₀] [DiscreteMeasurableSpace A₀] [Nonempty A₀]
    (op : A₀ → A₀ → A₀) :
    (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))) =
      MeasurableSpace.generateFrom (rowCylinders (bipermutiveCA op)) := by
  let Φ := bipermutiveCA op
  let a₀ : A₀ := Classical.arbitrary A₀
  apply le_antisymm
  · rw [generateFrom_naturalExtCylinders Φ]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, A, hA, rfl⟩
    have hpi₂ : (MeasurableSpace.pi : MeasurableSpace (ℤ → A₀)) =
        ⨆ j : ℤ, mA₀.comap (fun y : ℤ → A₀ => y j) := rfl
    have hcomap : ((MeasurableSpace.pi : MeasurableSpace (ℤ → A₀)).comap
        (naturalExtProj (Φ := Φ) n)) ≤
        MeasurableSpace.generateFrom (rowCylinders Φ) := by
      rw [hpi₂, MeasurableSpace.comap_iSup]
      refine iSup_le fun j => ?_
      rw [MeasurableSpace.comap_comp]
      rintro _ ⟨S₀, _, rfl⟩
      let M : ℕ := n.natAbs + j.natAbs
      let d : ℕ := (n + (M : ℤ)).toNat
      have hn_eq : n = -(M : ℤ) + (d : ℤ) := by omega
      let IM : Finset ℤ := Finset.Icc (-2 * (M : ℤ)) (2 * (M : ℤ))
      let extM : (IM → A₀) → (ℤ → A₀) := fun w i => if hi : i ∈ IM then w ⟨i, hi⟩ else a₀
      let eval_nj : (IM → A₀) → A₀ := fun w => ((bipermutiveCA op)^[d] (extM w)) j
      have hfactor : ((fun y : ℤ → A₀ => y j) ∘ naturalExtProj (Φ := Φ) n) =
          eval_nj ∘ rowWindow Φ M := by
        ext x
        dsimp only [Function.comp_apply, eval_nj]
        have hproj_n : naturalExtProj (Φ := Φ) n x =
            (bipermutiveCA op)^[d] (naturalExtProj (Φ := Φ) (-(M : ℤ)) x) := by
          have h := naturalExtProj_add_nat (Φ := Φ) (-(M : ℤ)) d x
          rwa [← hn_eq] at h
        rw [hproj_n]
        refine ca_iter_dependsOn op d j (x.1 (-(M : ℤ))) (extM (rowWindow Φ M x))
          fun i hji hij => ?_
        have hi_mem : i ∈ IM := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simp [extM, hi_mem, rowWindow]
      rw [hfactor]
      exact MeasurableSpace.measurableSet_generateFrom ⟨M, eval_nj ⁻¹' S₀, rfl⟩
    exact hcomap _ ⟨A, hA, rfl⟩
  · refine MeasurableSpace.generateFrom_le fun U hU => rowCylinders_measurable Φ hU

private def setDiffSymm {α : Type*} (A B : Set α) : Set α :=
  (A \ B) ∪ (B \ A)

private lemma setDiffSymm_self {α : Type*} (A : Set α) : setDiffSymm A A = ∅ := by
  ext x; simp [setDiffSymm]

private lemma setDiffSymm_compl {α : Type*} (A B : Set α) :
    setDiffSymm Aᶜ Bᶜ = setDiffSymm A B := by
  ext x; simp only [setDiffSymm, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto

private lemma approx_by_rowCylinder {A₀ : Type*} [Fintype A₀]
    [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀] [Nonempty A₀]
    (op : A₀ → A₀ → A₀)
    (μtilde : Measure (NaturalExtSpace (bipermutiveCA op))) [IsProbabilityMeasure μtilde]
    {E : Set (NaturalExtSpace (bipermutiveCA op))} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ U ∈ rowCylinders (bipermutiveCA op), (μtilde (setDiffSymm E U)).toReal < δ := by
  let Φ := bipermutiveCA op
  revert δ hδ
  refine MeasurableSpace.induction_on_inter
    (C := fun E _ => ∀ {δ : ℝ}, 0 < δ →
      ∃ U ∈ rowCylinders Φ, (μtilde (setDiffSymm E U)).toReal < δ)
    (generateFrom_rowCylinders op) (isPiSystem_rowCylinders op)
    ?_ ?_ ?_ ?_ E hE
  · intro δ hδ
    refine ⟨∅, ⟨0, ∅, by simp⟩, ?_⟩
    rw [setDiffSymm_self, measure_empty, ENNReal.toReal_zero]
    exact hδ
  · intro U hU δ hδ
    refine ⟨U, hU, ?_⟩
    rw [setDiffSymm_self, measure_empty, ENNReal.toReal_zero]
    exact hδ
  · intro T _ ih δ hδ
    obtain ⟨U, hU, hlt⟩ := ih hδ
    rcases hU with ⟨M, S, rfl⟩
    refine ⟨rowWindow Φ M ⁻¹' (Sᶜ), ⟨M, Sᶜ, rfl⟩, ?_⟩
    have hcompl : (rowWindow Φ M ⁻¹' S)ᶜ = rowWindow Φ M ⁻¹' (Sᶜ) := rfl
    rw [← hcompl, setDiffSymm_compl]
    exact hlt
  · intro f hdisj hfm ih δ hδ
    have hU_eq : μtilde (⋃ n, f n) = ∑' n, μtilde (f n) :=
      measure_iUnion hdisj hfm
    have hfin : ∑' n, μtilde (f n) ≠ ⊤ := by
      rw [← hU_eq]; exact measure_ne_top μtilde _
    have htend : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range K, μtilde (f n))
        atTop (𝓝 (μtilde (⋃ n, f n))) := by
      rw [hU_eq]; exact ENNReal.tendsto_nat_tsum _
    have htend_real : Tendsto (fun K : ℕ => (∑ n ∈ Finset.range K, μtilde (f n)).toReal)
        atTop (𝓝 (μtilde (⋃ n, f n)).toReal) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μtilde _)).tendsto.comp htend
    rw [Metric.tendsto_atTop] at htend_real
    obtain ⟨K₀, hK₀⟩ := htend_real (δ / 2) (by positivity)
    let K : ℕ := max 1 K₀
    have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left 1 K₀)
    have hK_dist := hK₀ K (le_max_right 1 K₀)
    let F_K : Set (NaturalExtSpace Φ) := ⋃ n ∈ Finset.range K, f n
    have hFK_meas : MeasurableSet F_K :=
      Finset.measurableSet_biUnion _ fun n _ => hfm n
    have hFK_sub : F_K ⊆ ⋃ n, f n :=
      Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n
    have hFK_μ : μtilde F_K = ∑ n ∈ Finset.range K, μtilde (f n) := by
      refine measure_biUnion_finset ?_ fun n _ => hfm n
      intro i _ j _ hij
      exact hdisj hij
    have htail_lt : (μtilde ((⋃ n, f n) \ F_K)).toReal < δ / 2 := by
      have hdiff_μ : μtilde ((⋃ n, f n) \ F_K) = μtilde (⋃ n, f n) - μtilde F_K :=
        measure_sdiff hFK_sub hFK_meas.nullMeasurableSet (measure_ne_top μtilde _)
      rw [hdiff_μ, ENNReal.toReal_sub_of_le (measure_mono hFK_sub) (measure_ne_top μtilde _),
        hFK_μ]
      rw [Real.dist_eq] at hK_dist
      have hle : (∑ n ∈ Finset.range K, μtilde (f n)).toReal ≤ (μtilde (⋃ n, f n)).toReal := by
        rw [← hFK_μ]
        exact ENNReal.toReal_mono (measure_ne_top μtilde _) (measure_mono hFK_sub)
      rw [abs_of_nonpos (by linarith)] at hK_dist
      linarith
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hstep_pos : 0 < δ / (2 * (K : ℝ)) := by positivity
    choose U hU_mem hU_lt using fun n : ℕ => ih n hstep_pos
    refine ⟨⋃ n ∈ Finset.range K, U n,
      rowCylinders_finset_biUnion op K U (fun n _ => hU_mem n), ?_⟩
    have hinc : setDiffSymm (⋃ n, f n) (⋃ n ∈ Finset.range K, U n) ⊆
        ((⋃ n, f n) \ F_K) ∪ ⋃ n ∈ Finset.range K, setDiffSymm (f n) (U n) := by
      intro x hx
      simp only [setDiffSymm, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion,
        Finset.mem_range, F_K] at hx ⊢
      rcases hx with ⟨⟨n, hfn⟩, hnotU⟩ | ⟨⟨n, hnK, hUn⟩, hnotF⟩
      · by_cases hnK : n < K
        · exact Or.inr ⟨n, hnK, Or.inl ⟨hfn, fun hUn => hnotU ⟨n, hnK, hUn⟩⟩⟩
        · left
          refine ⟨⟨n, hfn⟩, ?_⟩
          rintro ⟨m, hmK, hfm_x⟩
          have hnm : n ≠ m := by omega
          exact Set.disjoint_left.mp (hdisj hnm) hfn hfm_x
      · exact Or.inr ⟨n, hnK, Or.inr ⟨hUn, fun hfn => hnotF ⟨n, hfn⟩⟩⟩
    have hμ_le : μtilde (setDiffSymm (⋃ n, f n) (⋃ n ∈ Finset.range K, U n)) ≤
        μtilde ((⋃ n, f n) \ F_K) + ∑ n ∈ Finset.range K, μtilde (setDiffSymm (f n) (U n)) := by
      calc μtilde (setDiffSymm (⋃ n, f n) (⋃ n ∈ Finset.range K, U n))
          ≤ μtilde (((⋃ n, f n) \ F_K) ∪ ⋃ n ∈ Finset.range K, setDiffSymm (f n) (U n)) :=
            measure_mono hinc
        _ ≤ μtilde ((⋃ n, f n) \ F_K) +
            μtilde (⋃ n ∈ Finset.range K, setDiffSymm (f n) (U n)) :=
            measure_union_le _ _
        _ ≤ μtilde ((⋃ n, f n) \ F_K) +
            ∑ n ∈ Finset.range K, μtilde (setDiffSymm (f n) (U n)) :=
            add_le_add_right (measure_biUnion_finset_le _ _) _
    have hsum_fin : ∑ n ∈ Finset.range K, μtilde (setDiffSymm (f n) (U n)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun n _ => measure_ne_top μtilde _
    have hreal_le : (μtilde (setDiffSymm (⋃ n, f n) (⋃ n ∈ Finset.range K, U n))).toReal ≤
        (μtilde ((⋃ n, f n) \ F_K)).toReal +
        ∑ n ∈ Finset.range K, (μtilde (setDiffSymm (f n) (U n))).toReal := by
      calc (μtilde (setDiffSymm (⋃ n, f n) (⋃ n ∈ Finset.range K, U n))).toReal
          ≤ (μtilde ((⋃ n, f n) \ F_K) +
              ∑ n ∈ Finset.range K, μtilde (setDiffSymm (f n) (U n))).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μtilde _, hsum_fin⟩) hμ_le
        _ = _ := by
            rw [ENNReal.toReal_add (measure_ne_top μtilde _) hsum_fin,
              ENNReal.toReal_sum (fun _ _ => measure_ne_top μtilde _)]
    have hsum_lt : ∑ n ∈ Finset.range K, (μtilde (setDiffSymm (f n) (U n))).toReal ≤ δ / 2 := by
      calc ∑ n ∈ Finset.range K, (μtilde (setDiffSymm (f n) (U n))).toReal
          ≤ ∑ _n ∈ Finset.range K, (δ / (2 * (K : ℝ))) :=
            Finset.sum_le_sum fun n _ => (hU_lt n).le
        _ = (K : ℝ) * (δ / (2 * (K : ℝ))) := by simp
        _ = δ / 2 := by field_simp [hK_real_pos.ne']
    linarith

private lemma approx_partition_by_rowWindow {A₀ : Type*} [Fintype A₀]
    [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀] [Nonempty A₀]
    (op : A₀ → A₀ → A₀)
    (μtilde : Measure (NaturalExtSpace (bipermutiveCA op))) [IsProbabilityMeasure μtilde]
    (Q : MeasPartition (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ)
      (R : MeasPartition (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op)))),
      (∀ x y, rowWindow (bipermutiveCA op) M x = rowWindow (bipermutiveCA op) M y →
        ∀ j : Fin R.n, (x ∈ R.parts j ↔ y ∈ R.parts j)) ∧
      finCondEnt μtilde Q R ≤ ε := by
  let Φ := bipermutiveCA op
  have hneX : Nonempty (NaturalExtSpace Φ) := nonempty_of_isProbabilityMeasure μtilde
  have hQn_pos : 0 < Q.n := by
    let x₀ := Classical.choice hneX
    have hx₀ : x₀ ∈ ⋃ i, Q.parts i := by rw [Q.cover]; trivial
    rcases Set.mem_iUnion.mp hx₀ with ⟨i₀, _⟩
    exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i₀))
  let ε_cell : ℝ := ε / (((Q.n : ℝ) ^ 2) + 1)
  have hε_cell_pos : 0 < ε_cell := by positivity
  have hcont0 : ContinuousAt Real.negMulLog 0 := Real.continuous_negMulLog.continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := hcont0 ε_cell hε_cell_pos
  let η : ℝ := min (η₀ / 2) (ε_cell / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let δ_atom : ℝ := η / ((Q.n : ℝ) + 1)
  have hδ_atom_pos : 0 < δ_atom := by positivity
  have hex_i : ∀ i : Fin Q.n,
      ∃ (M_i : ℕ) (S_i : Set (Finset.Icc (-2 * (M_i : ℤ)) (2 * (M_i : ℤ)) → A₀)),
        (μtilde (setDiffSymm (Q.parts i) (rowWindow Φ M_i ⁻¹' S_i))).toReal < δ_atom := by
    intro i
    obtain ⟨U, ⟨M_i, S_i, rfl⟩, hlt⟩ :=
      approx_by_rowCylinder op μtilde (Q.meas i) hδ_atom_pos
    exact ⟨M_i, S_i, hlt⟩
  choose M_i S_i hS_i_lt using hex_i
  let M : ℕ := Finset.univ.sup M_i
  have hMi_le : ∀ i : Fin Q.n, M_i i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  choose S' hS'_eq using fun i : Fin Q.n =>
    rowCylinders_upgrade op (hMi_le i) (S_i i)
  let U : Fin Q.n → Set (NaturalExtSpace Φ) := fun i => rowWindow Φ M ⁻¹' (S' i)
  have hU_lt : ∀ i : Fin Q.n, (μtilde (setDiffSymm (Q.parts i) (U i))).toReal < δ_atom := by
    intro i
    dsimp only [U]
    rw [← hS'_eq i]
    exact hS_i_lt i
  let T_part : Fin Q.n → Set (Finset.Icc (-2 * (M : ℤ)) (2 * (M : ℤ)) → A₀) := fun i =>
    if i.val + 1 < Q.n then
      S' i \ (⋃ (j : Fin Q.n) (_ : j.val < i.val), S' j)
    else
      (⋃ (j : Fin Q.n) (_ : j.val < i.val), S' j)ᶜ
  have hT_disj : Pairwise (fun i₁ i₂ : Fin Q.n => Disjoint (T_part i₁) (T_part i₂)) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have hi₁_lt : i₁.val + 1 < Q.n := by omega
      have hwS₁ : w ∈ S' i₁ := by
        dsimp only [T_part] at hw₁
        rw [ite_eq_left hi₁_lt] at hw₁
        exact hw₁.1
      have hnotS₁ : w ∉ S' i₁ := by
        dsimp only [T_part] at hw₂
        split_ifs at hw₂
        · intro h; exact hw₂.2 (Set.mem_iUnion₂.mpr ⟨i₁, hlt, h⟩)
        · intro h; exact hw₂ (Set.mem_iUnion₂.mpr ⟨i₁, hlt, h⟩)
      exact hnotS₁ hwS₁
    · exact hne (Fin.ext heq)
    · have hi₂_lt : i₂.val + 1 < Q.n := by omega
      have hwS₂ : w ∈ S' i₂ := by
        dsimp only [T_part] at hw₂
        rw [ite_eq_left hi₂_lt] at hw₂
        exact hw₂.1
      have hnotS₂ : w ∉ S' i₂ := by
        dsimp only [T_part] at hw₁
        split_ifs at hw₁
        · intro h; exact hw₁.2 (Set.mem_iUnion₂.mpr ⟨i₂, hgt, h⟩)
        · intro h; exact hw₁ (Set.mem_iUnion₂.mpr ⟨i₂, hgt, h⟩)
      exact hnotS₂ hwS₂
  have hT_cover : (⋃ i : Fin Q.n, T_part i) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ k : ℕ, ∃ hk : k + 1 < Q.n, w ∈ S' ⟨k, by omega⟩
    · let k₀ : ℕ := Nat.find hex
      obtain ⟨hk₀_lt, hw_k₀⟩ := Nat.find_spec hex
      let i₀ : Fin Q.n := ⟨k₀, by omega⟩
      refine ⟨i₀, ?_⟩
      dsimp only [T_part, i₀]
      rw [ite_eq_left hk₀_lt]
      refine ⟨hw_k₀, ?_⟩
      rw [Set.mem_iUnion₂]
      rintro ⟨j, hj_lt, hwj⟩
      exact Nat.find_min hex hj_lt ⟨by omega, hwj⟩
    · simp only [not_exists] at hex
      let i_last : Fin Q.n := ⟨Q.n - 1, Nat.sub_lt hQn_pos Nat.one_pos⟩
      refine ⟨i_last, ?_⟩
      dsimp only [T_part, i_last]
      have hnot_lt : ¬ (Q.n - 1 + 1 < Q.n) := by omega
      rw [ite_eq_right hnot_lt, Set.mem_compl_iff, Set.mem_iUnion₂]
      rintro ⟨j, hj_lt, hwj⟩
      exact hex j.val (by omega) hwj
  let R : MeasPartition (inferInstance : MeasurableSpace (NaturalExtSpace Φ)) :=
    { n := Q.n
      parts := fun i => rowWindow Φ M ⁻¹' (T_part i)
      meas := fun i => rowCylinders_measurable Φ ⟨M, T_part i, rfl⟩
      disj := fun i₁ i₂ hne => (hT_disj hne).preimage (rowWindow Φ M)
      cover := by rw [← Set.preimage_iUnion, hT_cover, Set.preimage_univ] }
  have hR_det : ∀ x y, rowWindow Φ M x = rowWindow Φ M y →
      ∀ j : Fin R.n, (x ∈ R.parts j ↔ y ∈ R.parts j) := by
    intro x y hxy j
    change (rowWindow Φ M x ∈ T_part j) ↔ (rowWindow Φ M y ∈ T_part j)
    rw [hxy]
  have hR_diff_sub : ∀ j : Fin Q.n,
      R.parts j \ Q.parts j ⊆ ⋃ k : Fin Q.n, setDiffSymm (Q.parts k) (U k) := by
    intro j x ⟨hxR, hxnotQ⟩
    have hxQ : x ∈ ⋃ i, Q.parts i := by rw [Q.cover]; trivial
    rcases Set.mem_iUnion.mp hxQ with ⟨i₀, hxi₀⟩
    have hij₀ : i₀ ≠ j := fun h => hxnotQ (h ▸ hxi₀)
    by_cases hxi₀U : x ∈ U i₀
    · have hnot_lt : ¬ (i₀.val < j.val) := by
        intro hlt
        change rowWindow Φ M x ∈ T_part j at hxR
        dsimp only [T_part] at hxR
        split_ifs at hxR
        · exact hxR.2 (Set.mem_iUnion₂.mpr ⟨i₀, hlt, hxi₀U⟩)
        · exact hxR (Set.mem_iUnion₂.mpr ⟨i₀, hlt, hxi₀U⟩)
      have hj_lt_i₀ : j.val < i₀.val := by
        have hne_val : i₀.val ≠ j.val := fun h => hij₀ (Fin.ext h)
        omega
      have hj_lt_n : j.val + 1 < Q.n := by omega
      have hxjU : x ∈ U j := by
        change rowWindow Φ M x ∈ T_part j at hxR
        dsimp only [T_part] at hxR
        rw [ite_eq_left hj_lt_n] at hxR
        exact hxR.1
      exact Set.mem_iUnion.mpr ⟨j, Or.inr ⟨hxjU, hxnotQ⟩⟩
    · exact Set.mem_iUnion.mpr ⟨i₀, Or.inl ⟨hxi₀, hxi₀U⟩⟩
  have hR_diff_le : ∀ j : Fin Q.n, (μtilde (R.parts j \ Q.parts j)).toReal ≤ η := by
    intro j
    have hμ_le : μtilde (R.parts j \ Q.parts j) ≤
        ∑ k : Fin Q.n, μtilde (setDiffSymm (Q.parts k) (U k)) := by
      calc μtilde (R.parts j \ Q.parts j)
          ≤ μtilde (⋃ k : Fin Q.n, setDiffSymm (Q.parts k) (U k)) :=
            measure_mono (hR_diff_sub j)
        _ = μtilde (⋃ k ∈ (Finset.univ : Finset (Fin Q.n)), setDiffSymm (Q.parts k) (U k)) := by
            simp
        _ ≤ ∑ k : Fin Q.n, μtilde (setDiffSymm (Q.parts k) (U k)) :=
            measure_biUnion_finset_le _ _
    have hsum_fin : ∑ k : Fin Q.n, μtilde (setDiffSymm (Q.parts k) (U k)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μtilde _
    calc (μtilde (R.parts j \ Q.parts j)).toReal
        ≤ (∑ k : Fin Q.n, μtilde (setDiffSymm (Q.parts k) (U k))).toReal :=
          ENNReal.toReal_mono hsum_fin hμ_le
      _ = ∑ k : Fin Q.n, (μtilde (setDiffSymm (Q.parts k) (U k))).toReal :=
          ENNReal.toReal_sum fun _ _ => measure_ne_top μtilde _
      _ ≤ ∑ _k : Fin Q.n, δ_atom :=
          Finset.sum_le_sum fun k _ => (hU_lt k).le
      _ = (Q.n : ℝ) * (η / ((Q.n : ℝ) + 1)) := by simp [δ_atom]
      _ ≤ η := by
          have hden : (0 : ℝ) < (Q.n : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hden]
          linarith
  refine ⟨M, R, hR_det, ?_⟩
  rw [finCondEnt_eq_sum μtilde Q R]
  simp_rw [Finset.mul_sum]
  have hcell_le : ∀ (j : Fin Q.n) (i : Fin Q.n),
      (μtilde (R.parts j)).toReal *
        Real.negMulLog (if (μtilde (R.parts j)).toReal = 0 then 0
          else (μtilde (Q.parts i ∩ R.parts j)).toReal / (μtilde (R.parts j)).toReal) ≤
      ε_cell := by
    intro j i
    set q_j : ℝ := (μtilde (R.parts j)).toReal
    set p_ij : ℝ := (μtilde (Q.parts i ∩ R.parts j)).toReal
    by_cases hq0 : q_j = 0
    · simp [hq0, hε_cell_pos.le]
    · simp only [hq0, ↓reduceIte]
      have hq_pos : 0 < q_j := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
      by_cases hij : i = j
      · subst hij
        have h1 := Real.negMulLog_le_one_sub_self (div_nonneg ENNReal.toReal_nonneg hq_pos.le : 0 ≤ p_ij / q_j)
        have h2 : q_j * Real.negMulLog (p_ij / q_j) ≤ q_j - p_ij := by
          calc q_j * Real.negMulLog (p_ij / q_j)
              ≤ q_j * (1 - p_ij / q_j) := mul_le_mul_of_nonneg_left h1 hq_pos.le
            _ = q_j - p_ij := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0]
        have hdiff_eq : q_j - p_ij = (μtilde (R.parts i \ Q.parts i)).toReal := by
          have hset : R.parts i = (Q.parts i ∩ R.parts i) ∪ (R.parts i \ Q.parts i) := by
            ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
          have hdisj_loc : Disjoint (Q.parts i ∩ R.parts i) (R.parts i \ Q.parts i) :=
            Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right
          have hμ_add : μtilde (R.parts i) =
              μtilde (Q.parts i ∩ R.parts i) + μtilde (R.parts i \ Q.parts i) := by
            conv_lhs => rw [hset]
            exact measure_union hdisj_loc ((R.meas i).diff (Q.meas i))
          have hreal_add : q_j = p_ij + (μtilde (R.parts i \ Q.parts i)).toReal := by
            dsimp only [q_j, p_ij]
            rw [hμ_add, ENNReal.toReal_add (measure_ne_top μtilde _) (measure_ne_top μtilde _)]
          linarith
        calc q_j * Real.negMulLog (p_ij / q_j)
            ≤ (μtilde (R.parts i \ Q.parts i)).toReal := h2.trans_eq hdiff_eq
          _ ≤ η := hR_diff_le i
          _ ≤ ε_cell / 2 := min_le_right _ _
          _ ≤ ε_cell := by linarith
      · have hmul_log : Real.negMulLog p_ij =
            (p_ij / q_j) * Real.negMulLog q_j + q_j * Real.negMulLog (p_ij / q_j) := by
          have hmul : q_j * (p_ij / q_j) = p_ij := mul_div_cancel₀ _ hq0
          conv_lhs => rw [← hmul]
          exact Real.negMulLog_mul q_j (p_ij / q_j)
        have hnonneg_first : 0 ≤ (p_ij / q_j) * Real.negMulLog q_j :=
          mul_nonneg (div_nonneg ENNReal.toReal_nonneg hq_pos.le)
            (Real.negMulLog_nonneg hq_pos.le (part_prob_le_one μtilde R j))
        have hle_p : q_j * Real.negMulLog (p_ij / q_j) ≤ Real.negMulLog p_ij := by
          linarith
        have hsub_diff : Q.parts i ∩ R.parts j ⊆ R.parts j \ Q.parts j := by
          intro x ⟨hxi, hxj⟩
          exact ⟨hxj, fun hxjQ => Set.disjoint_left.mp (Q.disj hij) hxi hxjQ⟩
        have hp_le_η : p_ij ≤ η :=
          (ENNReal.toReal_mono (measure_ne_top μtilde _) (measure_mono hsub_diff)).trans
            (hR_diff_le j)
        have hp_lt_η₀ : dist p_ij 0 < η₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
          calc p_ij ≤ η := hp_le_η
            _ ≤ η₀ / 2 := min_le_left _ _
            _ < η₀ := by linarith
        have hf_lt := hη₀ hp_lt_η₀
        rw [Real.negMulLog_zero, Real.dist_eq, sub_zero] at hf_lt
        exact hle_p.trans (le_of_abs_le hf_lt.le)
  calc ∑ j : Fin R.n, ∑ i : Fin Q.n,
        (μtilde (R.parts j)).toReal *
          Real.negMulLog (if (μtilde (R.parts j)).toReal = 0 then 0
            else (μtilde (Q.parts i ∩ R.parts j)).toReal / (μtilde (R.parts j)).toReal)
      ≤ ∑ _j : Fin Q.n, ∑ _i : Fin Q.n, ε_cell :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hcell_le j i
    _ = ((Q.n : ℝ) ^ 2) * (ε / (((Q.n : ℝ) ^ 2) + 1)) := by
        simp [ε_cell, sq, mul_assoc]
    _ ≤ ε := by
        have hden : (0 : ℝ) < ((Q.n : ℝ) ^ 2) + 1 := by positivity
        rw [mul_div_assoc', div_le_iff₀ hden]
        linarith

private lemma folnerBoxZr_two_card {N : ℕ} :
    (folnerBoxZr 2 N).card = (2 * N + 1) * N := by
  unfold folnerBoxZr
  rw [Fintype.card_piFinset, Fin.prod_univ_two]
  simp [Int.card_Icc, Int.card_Ico]
  omega

private lemma dynEntropyZr_bipermutiveCA_zero
    {A₀ : Type*} [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀]
    (hcard : 2 ≤ Fintype.card A₀) (op : A₀ → A₀ → A₀)
    (μtilde : Measure (NaturalExtSpace (bipermutiveCA op))) [IsProbabilityMeasure μtilde]
    (Ttilde : ZrAction 2 (NaturalExtSpace (bipermutiveCA op)) μtilde)
    (hact : ∀ v x n j, (Ttilde.act v x).1 n j = x.1 (n + v 1) (j + v 0))
    (Q : MeasPartition (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op)))) :
    dynEntropyZr Ttilde Q = 0 := by
  let Φ := bipermutiveCA op
  have hneA : Nonempty A₀ := Fintype.card_pos_iff.mp (by omega)
  let seq : ℕ → ℝ := fun N =>
    ((folnerBoxZr 2 N).card : ℝ)⁻¹ *
      shannonEntropy μtilde (joinAlongList Ttilde Q (folnerBoxZr 2 N).toList)
  suffices htend : Tendsto seq atTop (𝓝 0) by
    exact htend.liminf_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, R, hR_det, hQR_cond⟩ :=
    approx_partition_by_rowWindow op μtilde Q (half_pos hε)
  let C_bound : ℝ := ((4 * M + 4 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C_bound / ε)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN_gt : 2 * C_bound / ε < (N : ℝ) :=
    hN₀.trans_le (by exact_mod_cast ((le_max_right 1 N₀).trans hN))
  have hseq_nn : 0 ≤ seq N :=
    mul_nonneg (by positivity) (shannonEntropy_nonneg μtilde _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hseq_nn]
  let L : List (Fin 2 → ℤ) := (folnerBoxZr 2 N).toList
  have hB_card : (folnerBoxZr 2 N).card = (2 * N + 1) * N := folnerBoxZr_two_card
  have hB_pos : (0 : ℝ) < ((folnerBoxZr 2 N).card : ℝ) := by
    rw [hB_card]
    exact_mod_cast (show 0 < (2 * N + 1) * N by nlinarith)
  let W_big := Finset.Icc (-(2 * (M : ℤ) + (N : ℤ))) (2 * (M : ℤ) + 2 * (N : ℤ)) → A₀
  let bigRes : NaturalExtSpace Φ → W_big := fun x i => x.1 (-(M : ℤ)) i.1
  have hW_card_pos : 1 ≤ Fintype.card W_big := by
    have : Nonempty W_big := ⟨fun _ => Classical.choice hneA⟩
    exact Fintype.card_pos
  have hRL_det : ∀ L' : List (Fin 2 → ℤ), (∀ v ∈ L', v ∈ folnerBoxZr 2 N) →
      ∀ x y : NaturalExtSpace Φ, bigRes x = bigRes y →
        ∀ idx : Fin (joinAlongList Ttilde R L').n,
          (x ∈ (joinAlongList Ttilde R L').parts idx ↔
           y ∈ (joinAlongList Ttilde R L').parts idx) := by
    intro L'
    induction L' with
    | nil =>
      intro _ _ _ _ _
      simp [joinAlongList, MeasPartition.trivial]
    | cons v vs ih =>
      intro hmem x y hxy idx
      have hv_mem : v ∈ folnerBoxZr 2 N := hmem v List.mem_cons_self
      have hvs_mem : ∀ u ∈ vs, u ∈ folnerBoxZr 2 N :=
        fun u hu => hmem u (List.mem_cons_of_mem v hu)
      simp only [folnerBoxZr, Fintype.mem_piFinset] at hv_mem
      have hv0 := Finset.mem_Icc.mp (by simpa using hv_mem 0)
      have hv1 := Finset.mem_Ico.mp (by simpa using hv_mem 1)
      have hrow_v : rowWindow Φ M (Ttilde.act v x) = rowWindow Φ M (Ttilde.act v y) := by
        ext j
        dsimp only [rowWindow]
        rw [hact v x (-(M : ℤ)) j.1, hact v y (-(M : ℤ)) j.1]
        let t : ℕ := (v 1).toNat
        have ht_eq : -(M : ℤ) + v 1 = -(M : ℤ) + (t : ℤ) := by omega
        have hx_t : x.1 (-(M : ℤ) + v 1) = (bipermutiveCA op)^[t] (x.1 (-(M : ℤ))) := by
          change naturalExtProj (-(M : ℤ) + v 1) x = _
          rw [ht_eq, naturalExtProj_add_nat]; rfl
        have hy_t : y.1 (-(M : ℤ) + v 1) = (bipermutiveCA op)^[t] (y.1 (-(M : ℤ))) := by
          change naturalExtProj (-(M : ℤ) + v 1) y = _
          rw [ht_eq, naturalExtProj_add_nat]; rfl
        rw [hx_t, hy_t]
        refine ca_iter_dependsOn op t (j.1 + v 0) (x.1 (-(M : ℤ))) (y.1 (-(M : ℤ)))
          fun i h1i h2i => ?_
        have hj_bd := Finset.mem_Icc.mp j.2
        have hi_mem : i ∈ Finset.Icc (-(2 * (M : ℤ) + (N : ℤ))) (2 * (M : ℤ) + 2 * (N : ℤ)) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact congrFun hxy ⟨i, hi_mem⟩
      let e := finProdFinEquiv.symm idx
      change (Ttilde.act v x ∈ R.parts e.1 ∧ x ∈ (joinAlongList Ttilde R vs).parts e.2) ↔
        (Ttilde.act v y ∈ R.parts e.1 ∧ y ∈ (joinAlongList Ttilde R vs).parts e.2)
      rw [hR_det _ _ hrow_v e.1, ih hvs_mem x y hxy e.2]
  have hRL_ent_le : shannonEntropy μtilde (joinAlongList Ttilde R L) ≤
      ((4 * M + 3 * N + 1 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ) := by
    have h1 := shannonEntropy_le_log_card μtilde hW_card_pos (joinAlongList Ttilde R L) bigRes
      (hRL_det L fun v hv => Finset.mem_toList.mp hv)
    have hW_card : Fintype.card W_big = (Fintype.card A₀) ^ (4 * M + 3 * N + 1) := by
      simp only [W_big, Fintype.card_fun, Fintype.card_coe, Int.card_Icc]
      congr 1
      omega
    rw [hW_card, Nat.cast_pow, Real.log_pow] at h1
    exact h1
  have hQL_ent_le : shannonEntropy μtilde (joinAlongList Ttilde Q L) ≤
      shannonEntropy μtilde (joinAlongList Ttilde R L) +
      ((folnerBoxZr 2 N).card : ℝ) * (ε / 2) := by
    have hle1 := shannonEntropy_le_join_left μtilde
      (joinAlongList Ttilde Q L) (joinAlongList Ttilde R L)
    have hle2 := finCondEnt_joinAlongList_le Ttilde Q R L
    unfold finCondEnt at hle2
    have hlen_eq : (L.length : ℝ) = ((folnerBoxZr 2 N).card : ℝ) := by
      simp [L]
    rw [hlen_eq] at hle2
    have hmul_le : ((folnerBoxZr 2 N).card : ℝ) * finCondEnt μtilde Q R ≤
        ((folnerBoxZr 2 N).card : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_left hQR_cond hB_pos.le
    unfold finCondEnt at hmul_le
    linarith
  have hseq_le : seq N ≤
      (((4 * M + 3 * N + 1 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ)) /
        ((folnerBoxZr 2 N).card : ℝ) + ε / 2 := by
    dsimp only [seq]
    calc ((folnerBoxZr 2 N).card : ℝ)⁻¹ * shannonEntropy μtilde (joinAlongList Ttilde Q L)
        ≤ ((folnerBoxZr 2 N).card : ℝ)⁻¹ *
            (shannonEntropy μtilde (joinAlongList Ttilde R L) +
              ((folnerBoxZr 2 N).card : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hQL_ent_le (inv_nonneg.mpr hB_pos.le)
      _ = shannonEntropy μtilde (joinAlongList Ttilde R L) / ((folnerBoxZr 2 N).card : ℝ) +
            ε / 2 := by
          rw [mul_add, ← div_eq_inv_mul, inv_mul_cancel_left₀ hB_pos.ne']
      _ ≤ (((4 * M + 3 * N + 1 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ)) /
            ((folnerBoxZr 2 N).card : ℝ) + ε / 2 := by
          gcongr
  have hlog_nn : 0 ≤ Real.log (Fintype.card A₀ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A₀ by omega))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnum_le : ((4 * M + 3 * N + 1 : ℕ) : ℝ) ≤ ((4 * M + 4 : ℕ) : ℝ) * (N : ℝ) := by
    have hnat : 4 * M + 3 * N + 1 ≤ (4 * M + 4) * N := by nlinarith
    exact_mod_cast hnat
  have hden_ge : (N : ℝ) * (N : ℝ) ≤ ((folnerBoxZr 2 N).card : ℝ) := by
    rw [hB_card]
    have hnat : N * N ≤ (2 * N + 1) * N := by nlinarith
    exact_mod_cast hnat
  have hfirst_le : (((4 * M + 3 * N + 1 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ)) /
      ((folnerBoxZr 2 N).card : ℝ) ≤ C_bound / (N : ℝ) := by
    calc (((4 * M + 3 * N + 1 : ℕ) : ℝ) * Real.log (Fintype.card A₀ : ℝ)) /
          ((folnerBoxZr 2 N).card : ℝ)
        ≤ ((((4 * M + 4 : ℕ) : ℝ) * (N : ℝ)) * Real.log (Fintype.card A₀ : ℝ)) /
            ((N : ℝ) * (N : ℝ)) := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum_le hlog_nn)
            (mul_pos hN_real_pos hN_real_pos) hden_ge
      _ = C_bound / (N : ℝ) := by
          dsimp only [C_bound]
          field_simp [hN_real_pos.ne']
  have hC_lt : C_bound / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_real_pos]
    have h1 : 2 * C_bound < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN_gt
      linarith
    linarith
  linarith

end ZeroEntropyCAHelpers

/-- Theorem 4(a), Part 2: General finite quasigroup bipermutive cellular automaton
(`|A₀| ≥ 2`) — measure-preservation, exactness, and zero `ℤ^2`-entropy of its natural extension —
together with the explicit order-5 non-associative loop non-isotopic to any group. -/
theorem theorem_4_a_loop5_bipermutive_ca :
    (∀ (A₀ : Type) [Fintype A₀] [DecidableEq A₀] [MeasurableSpace A₀] [DiscreteMeasurableSpace A₀],
      2 ≤ Fintype.card A₀ →
      ∀ (op : A₀ → A₀ → A₀), IsQuasigroup op →
        let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
        let μ₀ : Measure (ℤ → A₀) := Measure.infinitePi (fun _ : ℤ => mA)
        MeasurePreserving (bipermutiveCA op) μ₀ μ₀ ∧
        MeasurePreserving (spatialShift (A₀ := A₀)) μ₀ μ₀ ∧
        (∀ x, bipermutiveCA op (spatialShift x) = spatialShift (bipermutiveCA op x)) ∧
        (∀ s : Set (ℤ → A₀), MeasurableSet[endoTail (bipermutiveCA op)] s →
          μ₀ s = 0 ∨ μ₀ s = 1) ∧
        (∀ (μtilde : Measure (NaturalExtSpace (bipermutiveCA op)))
           [IsProbabilityMeasure μtilde]
           (Ttilde : ZrAction 2 (NaturalExtSpace (bipermutiveCA op)) μtilde),
           MeasurePreserving (naturalExtProj (Φ := bipermutiveCA op) 0) μtilde μ₀ →
           (∀ v x n j, (Ttilde.act v x).1 n j = x.1 (n + v 1) (j + v 0)) →
           ∀ Q : MeasPartition (inferInstance : MeasurableSpace (NaturalExtSpace (bipermutiveCA op))),
             dynEntropyZr Ttilde Q = 0)) ∧
    IsQuasigroup loop5Op ∧
    (∀ x : Fin 5, loop5Op 0 x = x ∧ loop5Op x 0 = x) ∧
    (loop5Op (loop5Op 1 2) 3 ≠ loop5Op 1 (loop5Op 2 3)) ∧
    (∀ (G : Type) [Group G], ¬ AreIsotopic loop5Op (fun a b : G => a * b)) := by
  refine ⟨?_, witness_loop5_basic.1, witness_loop5_basic.2.1, witness_loop5_basic.2.2,
    loop5_not_isotopic_group⟩
  intro A₀ _ _ _ _ hcard op hq
  dsimp only
  let mA : Measure A₀ := ((Fintype.card A₀ : ℝ≥0∞)⁻¹) • Measure.count
  have : IsProbabilityMeasure mA := uniform_mA_isProb hcard
  have hshift_mp : MeasurePreserving (spatialShift (A₀ := A₀))
      (Measure.infinitePi (fun _ : ℤ => mA)) (Measure.infinitePi (fun _ : ℤ => mA)) :=
    ⟨by unfold spatialShift; fun_prop,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => mA) (add_left_injective (1 : ℤ))⟩
  have hcomm_shift : ∀ x : ℤ → A₀,
      bipermutiveCA op (spatialShift x) = spatialShift (bipermutiveCA op x) := by
    intro x
    ext n
    rfl
  refine ⟨bipermutiveCA_measurePreserving hcard hq, hshift_mp, hcomm_shift,
    bipermutiveCA_exact hcard hq, ?_⟩
  intro μtilde _ Ttilde _ hact Q
  exact dynEntropyZr_bipermutiveCA_zero hcard op μtilde Ttilde hact Q

end PolyGowersPET
