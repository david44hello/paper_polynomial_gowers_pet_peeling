-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

set_option warn.classDefReducibility false

/-!
# Theorem 6: Sharpness of polynomial `l`-transversality and degree-preservation

Explicit Bernoulli counterexamples on `X = {-1, 1}^ℤ × {-1, 1}^ℤ`.
-/

/-- The `ℤ^2`-action `T_1 = S × id`, `T_2 = id × Q` on `SharpnessSpace` preserves `sharpnessMeasure`. -/
def sharpnessZrAction : ZrAction 2 SharpnessSpace sharpnessMeasure where
  act := sharpnessShift
  act_zero x := by
    ext j <;> simp [sharpnessShift]
  act_add v w x := by
    ext j <;> simp [sharpnessShift, add_left_comm, add_comm]
  mp v := by
    have hshift : ∀ k : ℤ,
        MeasurePreserving (fun (ω : BernoulliSeq) (j : ℤ) => ω (j + k))
          bernoulliMeasure bernoulliMeasure := fun k =>
      ⟨by fun_prop,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => fairBoolMeasure)
          (add_left_injective k)⟩
    exact (hshift (v 0)).prod (hshift (v 1))

/-- The `φ(a, b) = b` covariant filtration `F_m = B(X_1) ∨ σ((x_2)_j : j ≤ m)` on `SharpnessSpace`. -/
def sharpnessPhi : (Fin 2 → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1

def sharpnessFiltration : CovariantFiltration sharpnessZrAction sharpnessPhi where
  F m :=
    (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ⊔
    ⨆ (j : ℤ) (_ : j ≤ m), (inferInstance : MeasurableSpace Bool).comap (fun x : SharpnessSpace => x.2 j)
  le_ambient m := by
    refine sup_le measurable_fst.comap_le ?_
    refine iSup₂_le fun j _ => ?_
    exact ((measurable_pi_apply j).comp measurable_snd).comap_le
  mono m₁ m₂ hm := by
    refine sup_le_sup_left ?_ _
    refine iSup₂_le fun j hj => ?_
    exact le_iSup₂_of_le j (hj.trans hm) le_rfl
  covariant v m := by
    change ((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ⊔
        ⨆ (j : ℤ) (_ : j ≤ m),
          (inferInstance : MeasurableSpace Bool).comap (fun x : SharpnessSpace => x.2 j)).comap
        (sharpnessShift v) =
      (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ⊔
        ⨆ (j : ℤ) (_ : j ≤ m + sharpnessPhi v),
          (inferInstance : MeasurableSpace Bool).comap (fun x : SharpnessSpace => x.2 j)
    rw [MeasurableSpace.comap_sup]
    congr 1
    · let S : ℤ → BernoulliSeq → BernoulliSeq := fun d ω j => ω (j + d)
      have hS_meas : ∀ d : ℤ, Measurable (S d) := fun _ => by fun_prop
      have hS_comap : (inferInstance : MeasurableSpace BernoulliSeq).comap (S (v 0)) =
          (inferInstance : MeasurableSpace BernoulliSeq) := by
        apply le_antisymm
        · exact (hS_meas (v 0)).comap_le
        · have hid : S (-v 0) ∘ S (v 0) = id := by
            ext ω j
            simp [S]
          calc (inferInstance : MeasurableSpace BernoulliSeq)
              = (inferInstance : MeasurableSpace BernoulliSeq).comap id :=
                  MeasurableSpace.comap_id.symm
            _ = (inferInstance : MeasurableSpace BernoulliSeq).comap (S (-v 0) ∘ S (v 0)) := by
                rw [hid]
            _ = ((inferInstance : MeasurableSpace BernoulliSeq).comap (S (-v 0))).comap (S (v 0)) := by
                rw [← MeasurableSpace.comap_comp]
            _ ≤ (inferInstance : MeasurableSpace BernoulliSeq).comap (S (v 0)) :=
                MeasurableSpace.comap_mono (hS_meas (-v 0)).comap_le
      have hcomp : Prod.fst ∘ sharpnessShift v = S (v 0) ∘ Prod.fst := rfl
      rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp, hS_comap]
    · have hphi : sharpnessPhi v = v 1 := rfl
      rw [hphi]
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      apply le_antisymm
      · refine iSup₂_le fun j hj => ?_
        refine le_iSup₂_of_le (j + v 1) (by omega) ?_
        rfl
      · refine iSup₂_le fun j' hj' => ?_
        refine le_iSup₂_of_le (j' - v 1) (by omega) ?_
        have hsub : ((fun x : SharpnessSpace => x.2 (j' - v 1)) ∘ sharpnessShift v) =
            (fun x : SharpnessSpace => x.2 j') := by
          ext x
          simp [sharpnessShift]
        rw [hsub]

/-- Helper `σ`-algebra of sets strictly invariant under a map `τ`. -/
private def invMeasurableSpace {α : Type*} (τ : α → α) : MeasurableSpace α where
  MeasurableSet' t := τ ⁻¹' t = t
  measurableSet_empty := rfl
  measurableSet_compl _ ht := Set.preimage_compl.trans (congrArg compl ht)
  measurableSet_iUnion _ hg := Set.preimage_iUnion.trans (congrArg Set.iUnion (funext hg))

/-- Thin wrapper preventing a sub-`σ`-algebra from shadowing `Prod.instMeasurableSpace`. -/
private structure SubMS (α : Type*) where
  toMS : MeasurableSpace α

/-- The sign observable `f(x) = (x_1)_0 (x_2)_0` has zero conditional expectation given any
sub-`σ`-algebra `m ≤ sharpnessFiltration.F (-1)`. -/
private lemma condExp_prodSign_eq_zero_of_le_Fneg1
    (m : SubMS SharpnessSpace) (hm : m.toMS ≤ sharpnessFiltration.F (-1)) :
    let g0 : SharpnessSpace → ℂ := fun x => bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2
    sharpnessMeasure[g0 | m.toMS] =ᵐ[sharpnessMeasure] 0 := by
  intro g0
  let flipZeroSeq : BernoulliSeq → BernoulliSeq :=
    fun y j => if j = 0 then !(y j) else y j
  let flipZero : SharpnessSpace → SharpnessSpace :=
    fun x => (x.1, flipZeroSeq x.2)
  have hnot_map : fairBoolMeasure.map Bool.not = fairBoolMeasure := by
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;>
      simp [fairBoolMeasure, ht, hf, add_comm]
  have hflipSeq_mp : MeasurePreserving flipZeroSeq bernoulliMeasure bernoulliMeasure := by
    refine ⟨by unfold flipZeroSeq; fun_prop, ?_⟩
    let g : ℤ → Bool → Bool := fun j b => if j = 0 then !b else b
    have hg_meas : ∀ j : ℤ, Measurable (g j) := fun _ => by fun_prop
    have hmap : bernoulliMeasure.map (fun (y : BernoulliSeq) (j : ℤ) => g j (y j)) =
        Measure.infinitePi (fun j : ℤ => fairBoolMeasure.map (g j)) :=
      Measure.infinitePi_map_pi (μ := fun _ : ℤ => fairBoolMeasure) hg_meas
    have hg_eq : (fun j : ℤ => fairBoolMeasure.map (g j)) = (fun _ : ℤ => fairBoolMeasure) := by
      ext j : 1
      by_cases hj : j = 0
      · subst hj
        exact hnot_map
      · have hid : g j = id := by
          ext b
          simp [g, hj]
        rw [hid, Measure.map_id]
    unfold bernoulliMeasure at hmap ⊢
    simpa [flipZeroSeq, g, hg_eq] using hmap
  have hflip_mp : MeasurePreserving flipZero sharpnessMeasure sharpnessMeasure :=
    (MeasurePreserving.id bernoulliMeasure).prod hflipSeq_mp
  have hF_inv : sharpnessFiltration.F (-1) ≤ invMeasurableSpace flipZero := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, _, rfl⟩
      rfl
    · refine iSup₂_le fun j hj => ?_
      rintro _ ⟨t, _, rfl⟩
      have hj0 : j ≠ 0 := by omega
      change (fun x : SharpnessSpace => (flipZero x).2 j) ⁻¹' t =
        (fun x : SharpnessSpace => x.2 j) ⁻¹' t
      have hfun : (fun x : SharpnessSpace => (flipZero x).2 j) =
          (fun x : SharpnessSpace => x.2 j) := by
        ext x
        simp [flipZero, flipZeroSeq, hj0]
      rw [hfun]
  have hm_inv : m.toMS ≤ invMeasurableSpace flipZero := hm.trans hF_inv
  have hm_amb : m.toMS ≤ (inferInstance : MeasurableSpace SharpnessSpace) :=
    hm.trans (sharpnessFiltration.le_ambient (-1))
  have hsign_meas : Measurable (bernoulliCoordSign 0) :=
    (measurable_of_countable (fun b : Bool => if b then (1 : ℂ) else -1)).comp
      (measurable_pi_apply (0 : ℤ))
  have hg0_meas : Measurable g0 :=
    (hsign_meas.comp measurable_fst).mul (hsign_meas.comp measurable_snd)
  have hsign_norm : ∀ y : BernoulliSeq, ‖bernoulliCoordSign 0 y‖ = 1 := by
    intro y
    unfold bernoulliCoordSign
    cases y 0 <;> simp
  have hg0_int : Integrable g0 sharpnessMeasure := by
    refine Integrable.of_bound hg0_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2‖ ≤ 1
    rw [norm_mul, hsign_norm, hsign_norm, mul_one]
  have hnot_sign : ∀ b : Bool,
      (if !b then (1 : ℂ) else -1) = -(if b then (1 : ℂ) else -1) := by
    intro b
    cases b <;> norm_num
  have hg0_flip : ∀ x : SharpnessSpace, g0 (flipZero x) = - g0 x := by
    intro x
    change bernoulliCoordSign 0 x.1 * (if !(x.2 0) then (1 : ℂ) else -1) =
      -(bernoulliCoordSign 0 x.1 * (if x.2 0 then (1 : ℂ) else -1))
    rw [hnot_sign (x.2 0), mul_neg]
  have hset_zero : ∀ s : Set SharpnessSpace, MeasurableSet[m.toMS] s →
      ∫ x in s, g0 x ∂sharpnessMeasure = 0 := by
    intro s hs
    have hs_amb : MeasurableSet s := hm_amb s hs
    let g : SharpnessSpace → ℂ := s.indicator g0
    have hg_meas : Measurable g := hg0_meas.indicator hs_amb
    have hinv : flipZero ⁻¹' s = s := hm_inv s hs
    have hg_flip : (fun x => g (flipZero x)) = -g := by
      ext x
      have hx : flipZero x ∈ s ↔ x ∈ s := by
        change x ∈ flipZero ⁻¹' s ↔ x ∈ s
        rw [hinv]
      by_cases hxs : x ∈ s
      · have hfx : flipZero x ∈ s := hx.mpr hxs
        simp [g, hxs, hfx, hg0_flip]
      · have hfx : flipZero x ∉ s := fun h => hxs (hx.mp h)
        simp [g, hxs, hfx]
    have hI : ∫ x, g x ∂sharpnessMeasure = - ∫ x, g x ∂sharpnessMeasure := by
      calc ∫ x, g x ∂sharpnessMeasure
          = ∫ x, g x ∂(sharpnessMeasure.map flipZero) := by rw [hflip_mp.map_eq]
        _ = ∫ x, g (flipZero x) ∂sharpnessMeasure :=
            integral_map hflip_mp.measurable.aemeasurable hg_meas.aestronglyMeasurable
        _ = ∫ x, (-g) x ∂sharpnessMeasure := by rw [hg_flip]
        _ = - ∫ x, g x ∂sharpnessMeasure := integral_neg g
    have hI0 : ∫ x, g x ∂sharpnessMeasure = 0 := by
      have h2 : (2 : ℂ) * ∫ x, g x ∂sharpnessMeasure = 0 := by linear_combination hI
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [← integral_indicator hs_amb]
    exact hI0
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm_amb hg0_int
    (fun _ _ _ => integrableOn_zero)
    (fun s hs _ => by simp [hset_zero s hs])
    stronglyMeasurable_const.aestronglyMeasurable).symm

/-! ### Kolmogorov 0-1 law on `BernoulliSeq` and tail identification `F_{-∞} = B(X_1)` mod 0 -/

/-- A `σ`-algebra `m` on `BernoulliSeq` splitting coordinates `≤ m₀` vs `> m₀`. -/
private def bernoulliLeSigma (m₀ : ℤ) : MeasurableSpace BernoulliSeq :=
  ⨆ (j : ℤ) (_ : j ≤ m₀), (inferInstance : MeasurableSpace Bool).comap (fun y : BernoulliSeq => y j)

/-- The tail `σ`-algebra `⋂_{m ∈ ℤ} σ(y_j : j ≤ m)` on `BernoulliSeq`. -/
private def bernoulliTailSigma : MeasurableSpace BernoulliSeq :=
  ⨅ m₀ : ℤ, bernoulliLeSigma m₀

/-- Splitting `BernoulliSeq` into coordinates `≤ m₀` and `> m₀` is measure-preserving into the
product of the two independent `Measure.infinitePi` Bernoulli measures. -/
private lemma bernoulli_split_indep (m₀ : ℤ)
    {E : Set BernoulliSeq} (hE : MeasurableSet[bernoulliLeSigma m₀] E)
    {F : Finset ℤ} (hF : ∀ j ∈ F, m₀ < j) (t : ℤ → Set Bool) :
    bernoulliMeasure (E ∩ Set.pi (F : Set ℤ) t) =
      bernoulliMeasure E * bernoulliMeasure (Set.pi (F : Set ℤ) t) := by
  let L := {j : ℤ // j ≤ m₀}
  let R := {j : ℤ // m₀ < j}
  let μL : Measure (L → Bool) := Measure.infinitePi (fun _ : L => fairBoolMeasure)
  let μR : Measure (R → Bool) := Measure.infinitePi (fun _ : R => fairBoolMeasure)
  let πL : BernoulliSeq → (L → Bool) := fun y j => y j.1
  let πR : BernoulliSeq → (R → Bool) := fun y j => y j.1
  let φ : BernoulliSeq → (L → Bool) × (R → Bool) := fun y => (πL y, πR y)
  have hπL_m : Measurable πL := Measurable.of_eval fun (j : L) => measurable_pi_apply j.1
  have hπR_m : Measurable πR := Measurable.of_eval fun (j : R) => measurable_pi_apply j.1
  have hφ_m : Measurable φ := hπL_m.prodMk hπR_m
  -- Pushforward of bernoulliMeasure under φ is μL.prod μR
  have hφ_map : bernoulliMeasure.map φ = μL.prod μR := by
    refine (Measure.prod_eq fun s₁ s₂ hs₁ hs₂ => ?_).symm
    -- Show equality on rectangles by first fixing s₂ = cylinder, wait: use induction on pi-system
    -- Even cleaner: prove map φ = μL.prod μR via Measure.ext_of_generateFrom_of_iUnion on cylinder rects
    have hcyl : ∀ (A : Finset L) (tA : L → Set Bool) (B : Finset R) (tB : R → Set Bool),
        (bernoulliMeasure.map φ) (Set.pi (A : Set L) tA ×ˢ Set.pi (B : Set R) tB) =
          μL (Set.pi (A : Set L) tA) * μR (Set.pi (B : Set R) tB) := by
      intro A tA B tB
      have hA_m : MeasurableSet (Set.pi (A : Set L) tA) :=
        MeasurableSet.pi A.countable_toSet fun _ _ => MeasurableSet.of_discrete
      have hB_m : MeasurableSet (Set.pi (B : Set R) tB) :=
        MeasurableSet.pi B.countable_toSet fun _ _ => MeasurableSet.of_discrete
      rw [Measure.map_apply hφ_m (hA_m.prod hB_m)]
      let FA : Finset ℤ := A.image Subtype.val
      let FB : Finset ℤ := B.image Subtype.val
      have hdisj : Disjoint FA FB := by
        rw [Finset.disjoint_left]
        intro z hzA hzB
        rcases Finset.mem_image.mp hzA with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hzB with ⟨b, _, hab⟩
        have := a.2; have := b.2; omega
      let tAB : ℤ → Set Bool := fun z =>
        if hz : z ≤ m₀ then tA ⟨z, hz⟩ else tB ⟨z, not_le.mp hz⟩
      have hpre : φ ⁻¹' (Set.pi (A : Set L) tA ×ˢ Set.pi (B : Set R) tB) =
          Set.pi ((FA ∪ FB : Finset ℤ) : Set ℤ) tAB := by
        ext y
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
          FA, FB, Finset.mem_image, φ, πL, πR]
        constructor
        · rintro ⟨h1, h2⟩ z (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
          · dsimp only [tAB]; split_ifs with h
            · exact h1 a ha
            · exact absurd a.2 h
          · dsimp only [tAB]; split_ifs with h
            · exact absurd b.2 (not_lt.mpr h)
            · exact h2 b hb
        · intro h
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · have hz := h a.1 (Or.inl ⟨a, ha, rfl⟩)
            dsimp only [tAB] at hz; split_ifs at hz with hle
            · exact hz
            · exact absurd a.2 hle
          · have hz := h b.1 (Or.inr ⟨b, hb, rfl⟩)
            dsimp only [tAB] at hz; split_ifs at hz with hle
            · exact absurd b.2 (not_lt.mpr hle)
            · exact hz
      rw [hpre]
      unfold bernoulliMeasure μL μR
      rw [Measure.infinitePi_pi (fun _ => fairBoolMeasure) (fun _ _ => MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ => fairBoolMeasure) (fun _ _ => MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ => fairBoolMeasure) (fun _ _ => MeasurableSet.of_discrete),
        Finset.prod_union hdisj]
      congr 1
      · dsimp only [FA]
        rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.prod_congr rfl fun a _ => ?_
        dsimp only [tAB]; split_ifs with hle
        · rfl
        · exact absurd a.2 hle
      · dsimp only [FB]
        rw [Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
        refine Finset.prod_congr rfl fun b _ => ?_
        dsimp only [tAB]; split_ifs with hle
        · exact absurd b.2 (not_lt.mpr hle)
        · rfl
    -- Extend from finite cylinders in L to all measurable s₁ (for fixed cylinder s₂), then to all s₂
    let cylL : Set (Set (L → Bool)) :=
      {S | ∃ (A : Finset L) (tA : L → Set Bool), S = Set.pi (A : Set L) tA}
    let cylR : Set (Set (R → Bool)) :=
      {S | ∃ (B : Finset R) (tB : R → Set Bool), S = Set.pi (B : Set R) tB}
    have hpiL : IsPiSystem cylL := by
      rintro _ ⟨A₁, t₁, rfl⟩ _ ⟨A₂, t₂, rfl⟩ _
      refine ⟨A₁ ∪ A₂, fun i => (if i ∈ A₁ then t₁ i else Set.univ) ∩
        (if i ∈ A₂ then t₂ i else Set.univ), ?_⟩
      ext y; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i _; constructor <;> split_ifs with hi <;> [exact h1 i hi; trivial; exact h2 i hi; trivial]
      · intro h
        exact ⟨fun i hi => by have := (h i (Or.inl hi)).1; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this,
               fun i hi => by have := (h i (Or.inr hi)).2; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this⟩
    have hpiR : IsPiSystem cylR := by
      rintro _ ⟨B₁, t₁, rfl⟩ _ ⟨B₂, t₂, rfl⟩ _
      refine ⟨B₁ ∪ B₂, fun i => (if i ∈ B₁ then t₁ i else Set.univ) ∩
        (if i ∈ B₂ then t₂ i else Set.univ), ?_⟩
      ext y; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i _; constructor <;> split_ifs with hi <;> [exact h1 i hi; trivial; exact h2 i hi; trivial]
      · intro h
        exact ⟨fun i hi => by have := (h i (Or.inl hi)).1; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this,
               fun i hi => by have := (h i (Or.inr hi)).2; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this⟩
    have hgenL : (inferInstance : MeasurableSpace (L → Bool)) = MeasurableSpace.generateFrom cylL := by
      apply le_antisymm
      · refine iSup_le fun a => ?_
        rintro _ ⟨s, _, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨{a}, fun _ => s, by ext y; simp⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A, tA, rfl⟩
        exact MeasurableSet.pi A.countable_toSet fun _ _ => MeasurableSet.of_discrete
    have hgenR : (inferInstance : MeasurableSpace (R → Bool)) = MeasurableSpace.generateFrom cylR := by
      apply le_antisymm
      · refine iSup_le fun b => ?_
        rintro _ ⟨s, _, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨{b}, fun _ => s, by ext y; simp⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨B, tB, rfl⟩
        exact MeasurableSet.pi B.countable_toSet fun _ _ => MeasurableSet.of_discrete
    have hstep1 : ∀ (B : Finset R) (tB : R → Set Bool) (S₁ : Set (L → Bool)),
        MeasurableSet S₁ →
        (bernoulliMeasure.map φ) (S₁ ×ˢ Set.pi (B : Set R) tB) =
          μL S₁ * μR (Set.pi (B : Set R) tB) := by
      intro B tB
      let C₂ := Set.pi (B : Set R) tB
      have hC₂_m : MeasurableSet C₂ :=
        MeasurableSet.pi B.countable_toSet fun _ _ => MeasurableSet.of_discrete
      refine MeasurableSpace.induction_on_inter hgenL hpiL ?_ ?_ ?_ ?_
      · simp
      · rintro _ ⟨A, tA, rfl⟩; exact hcyl A tA B tB
      · intro S hS ih
        have hdisj : Disjoint (S ×ˢ C₂) (Sᶜ ×ˢ C₂) :=
          Set.disjoint_left.mpr fun p h1 h2 => h2.1 h1.1
        have hunion : (S ×ˢ C₂) ∪ (Sᶜ ×ˢ C₂) = Set.univ ×ˢ C₂ := by
          ext ⟨a, b⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, true_and]; tauto
        have huniv : (bernoulliMeasure.map φ) (Set.univ ×ˢ C₂) = μL Set.univ * μR C₂ := by
          have := hcyl ∅ (fun _ => Set.univ) B tB
          simpa [C₂] using this
        have hadd : (bernoulliMeasure.map φ) (S ×ˢ C₂) + (bernoulliMeasure.map φ) (Sᶜ ×ˢ C₂) =
            μL Set.univ * μR C₂ := by
          rw [← measure_union hdisj (hS.compl.prod hC₂_m), hunion, huniv]
        have hadd2 : μL S * μR C₂ + μL Sᶜ * μR C₂ = μL Set.univ * μR C₂ := by
          rw [← add_mul, ← measure_union disjoint_compl_right hS.compl, Set.union_compl_self]
        dsimp only [C₂] at hadd2 ⊢
        rw [ih] at hadd
        have hne : μL S * μR C₂ ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact (ENNReal.add_right_inj hne).mp (hadd.trans hadd2.symm)
      · intro f hdisj hf ih
        have hdisj' : Pairwise (Function.onFun Disjoint fun n => f n ×ˢ C₂) :=
          fun i j hij => Set.disjoint_left.mpr fun p h1 h2 => Set.disjoint_left.mp (hdisj hij) h1.1 h2.1
        rw [Set.iUnion_prod_const, measure_iUnion hdisj' (fun n => (hf n).prod hC₂_m),
          measure_iUnion hdisj hf, ← ENNReal.tsum_mul_right]
        exact tsum_congr ih
    -- Now extend from C₂ ∈ cylR to all measurable s₂
    have hstep2 : ∀ (S₂ : Set (R → Bool)), MeasurableSet S₂ →
        (bernoulliMeasure.map φ) (s₁ ×ˢ S₂) = μL s₁ * μR S₂ := by
      refine MeasurableSpace.induction_on_inter hgenR hpiR ?_ ?_ ?_ ?_
      · simp
      · rintro _ ⟨B, tB, rfl⟩; exact hstep1 B tB s₁ hs₁
      · intro S hS ih
        have hdisj : Disjoint (s₁ ×ˢ S) (s₁ ×ˢ Sᶜ) :=
          Set.disjoint_left.mpr fun p h1 h2 => h2.2 h1.2
        have hunion : (s₁ ×ˢ S) ∪ (s₁ ×ˢ Sᶜ) = s₁ ×ˢ Set.univ := by
          ext ⟨a, b⟩; simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true]; tauto
        have huniv : (bernoulliMeasure.map φ) (s₁ ×ˢ Set.univ) = μL s₁ * μR Set.univ := by
          have := hstep1 ∅ (fun _ => Set.univ) s₁ hs₁
          simpa using this
        have hadd : (bernoulliMeasure.map φ) (s₁ ×ˢ S) + (bernoulliMeasure.map φ) (s₁ ×ˢ Sᶜ) =
            μL s₁ * μR Set.univ := by
          rw [← measure_union hdisj (hs₁.prod hS.compl), hunion, huniv]
        have hadd2 : μL s₁ * μR S + μL s₁ * μR Sᶜ = μL s₁ * μR Set.univ := by
          rw [← mul_add, ← measure_union disjoint_compl_right hS.compl, Set.union_compl_self]
        rw [ih] at hadd
        have hne : μL s₁ * μR S ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact (ENNReal.add_right_inj hne).mp (hadd.trans hadd2.symm)
      · intro f hdisj hf ih
        have hdisj' : Pairwise (Function.onFun Disjoint fun n => s₁ ×ˢ f n) :=
          fun i j hij => Set.disjoint_left.mpr fun p h1 h2 => Set.disjoint_left.mp (hdisj hij) h1.2 h2.2
        rw [Set.prod_iUnion, measure_iUnion hdisj' (fun n => hs₁.prod (hf n)),
          measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
        exact tsum_congr ih
    exact hstep2 s₂ hs₂
  -- Now express E as πL ⁻¹' E₁ and Set.pi F t as πR ⁻¹' C₂
  have hle_comap : bernoulliLeSigma m₀ =
      (inferInstance : MeasurableSpace (L → Bool)).comap πL := by
    unfold bernoulliLeSigma
    change (⨆ (j : ℤ) (_ : j ≤ m₀),
        (inferInstance : MeasurableSpace Bool).comap (fun y : BernoulliSeq => y j)) =
      (⨆ a : L, (inferInstance : MeasurableSpace Bool).comap (fun z : L → Bool => z a)).comap πL
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup₂_le fun j hj => ?_
      exact le_iSup (fun a : L => (inferInstance : MeasurableSpace Bool).comap
        ((fun z : L → Bool => z a) ∘ πL)) ⟨j, hj⟩
    · refine iSup_le fun a => ?_
      exact le_iSup₂_of_le a.1 a.2 le_rfl
  rw [hle_comap] at hE
  rcases hE with ⟨E₁, hE₁_m, rfl⟩
  let FR : Finset R := F.attach.image fun j => ⟨j.1, hF j.1 j.2⟩
  let C₂ : Set (R → Bool) := Set.pi (FR : Set R) (fun r => t r.1)
  have hC₂_m : MeasurableSet C₂ :=
    MeasurableSet.pi FR.countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hC_eq : Set.pi (F : Set ℤ) t = πR ⁻¹' C₂ := by
    ext y
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_preimage, C₂, FR, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, πR]
    constructor
    · rintro h r ⟨j, hj, rfl⟩; exact h j hj
    · intro h j hj; exact h ⟨j, hF j hj⟩ ⟨j, hj, rfl⟩
  rw [hC_eq]
  have hpre_inter : (πL ⁻¹' E₁) ∩ (πR ⁻¹' C₂) = φ ⁻¹' (E₁ ×ˢ C₂) := rfl
  have hpre_E : πL ⁻¹' E₁ = φ ⁻¹' (E₁ ×ˢ Set.univ) := by ext y; simp [φ]
  have hpre_C : πR ⁻¹' C₂ = φ ⁻¹' (Set.univ ×ˢ C₂) := by ext y; simp [φ]
  rw [hpre_inter, hpre_E, hpre_C,
    ← Measure.map_apply hφ_m (hE₁_m.prod hC₂_m),
    ← Measure.map_apply hφ_m (hE₁_m.prod MeasurableSet.univ),
    ← Measure.map_apply hφ_m (MeasurableSet.univ.prod hC₂_m),
    hφ_map, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp

/-- Kolmogorov 0-1 law for `bernoulliMeasure`: every event in `bernoulliTailSigma` has measure `0` or `1`. -/
private lemma bernoulli_tail_zero_or_one {E : Set BernoulliSeq}
    (hE : MeasurableSet[bernoulliTailSigma] E) :
    bernoulliMeasure E = 0 ∨ bernoulliMeasure E = 1 := by
  have hE_amb : MeasurableSet E := by
    have hle : bernoulliTailSigma ≤ (inferInstance : MeasurableSpace BernoulliSeq) :=
      (iInf_le bernoulliLeSigma 0).trans (iSup₂_le fun j _ => (measurable_pi_apply j).comap_le)
    exact hle E hE
  let cyl : Set (Set BernoulliSeq) :=
    {S | ∃ (F : Finset ℤ) (t : ℤ → Set Bool), S = Set.pi (F : Set ℤ) t}
  have hpi : IsPiSystem cyl := by
    rintro _ ⟨F₁, t₁, rfl⟩ _ ⟨F₂, t₂, rfl⟩ _
    refine ⟨F₁ ∪ F₂, fun i => (if i ∈ F₁ then t₁ i else Set.univ) ∩
      (if i ∈ F₂ then t₂ i else Set.univ), ?_⟩
    ext y; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i _; constructor <;> split_ifs with hi <;> [exact h1 i hi; trivial; exact h2 i hi; trivial]
    · intro h
      exact ⟨fun i hi => by have := (h i (Or.inl hi)).1; rwa [ite_eq_left_iff.mpr fun h => absurd hi h] at this,
             fun i hi => by have := (h i (Or.inr hi)).2; rwa [ite_eq_left_iff.mpr fun h => absurd hi h] at this⟩
  have hgen : (inferInstance : MeasurableSpace BernoulliSeq) = MeasurableSpace.generateFrom cyl := by
    apply le_antisymm
    · refine iSup_le fun j => ?_
      rintro _ ⟨s, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨{j}, fun _ => s, by ext y; simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨F, t, rfl⟩
      exact MeasurableSet.pi F.countable_toSet fun _ _ => MeasurableSet.of_discrete
  have hindep : ∀ B : Set BernoulliSeq, MeasurableSet B →
      bernoulliMeasure (E ∩ B) = bernoulliMeasure E * bernoulliMeasure B := by
    refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_
    · simp
    · rintro _ ⟨F, t, rfl⟩
      let m₀ : ℤ := F.fold min 0 0 - 1
      -- Pick m₀ strictly below every element of F
      have hm₀ : ∀ j ∈ F, F.fold min 0 id - 1 < j := by
        intro j hj
        have hle : F.fold min 0 id ≤ j := by
          have : F.fold min 0 id ≤ id j := by
            clear hE hE_amb
            induction F using Finset.induction_on with
            | empty => cases hj
            | @insert a s ha ih =>
              rw [Finset.fold_insert ha]
              rcases Finset.mem_insert.mp hj with rfl | hjs
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (ih hjs)
          exact this
        omega
      have hE_m₀ : MeasurableSet[bernoulliLeSigma (F.fold min 0 id - 1)] E :=
        (iInf_le bernoulliLeSigma (F.fold min 0 id - 1)) E hE
      exact bernoulli_split_indep (F.fold min 0 id - 1) hE_m₀ hm₀ t
    · intro B hB ih
      have hdisj : Disjoint (E ∩ B) (E ∩ Bᶜ) :=
        Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
      have hunion : (E ∩ B) ∪ (E ∩ Bᶜ) = E := by
        ext y; simp
      have hadd : bernoulliMeasure (E ∩ B) + bernoulliMeasure (E ∩ Bᶜ) = bernoulliMeasure E := by
        rw [← measure_union hdisj (hE_amb.inter hB.compl), hunion]
      have hadd2 : bernoulliMeasure E * bernoulliMeasure B +
          bernoulliMeasure E * bernoulliMeasure Bᶜ = bernoulliMeasure E := by
        rw [← mul_add, ← measure_union disjoint_compl_right hB.compl, Set.union_compl_self,
          measure_univ, mul_one]
      rw [ih] at hadd
      have hne : bernoulliMeasure E * bernoulliMeasure B ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      exact (ENNReal.add_right_inj hne).mp (hadd.trans hadd2.symm)
    · intro f hdisj hf ih
      have hdisj' : Pairwise (Function.onFun Disjoint fun n => E ∩ f n) :=
        fun i j hij => Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj hij)
      rw [Set.inter_iUnion, measure_iUnion hdisj' (fun n => hE_amb.inter (hf n)),
        measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
      exact tsum_congr ih
  have hsq : bernoulliMeasure E = bernoulliMeasure E * bernoulliMeasure E := by
    simpa [Set.inter_self] using hindep E hE_amb
  have hfin : bernoulliMeasure E ≠ ⊤ := measure_ne_top _ _
  have hr : (bernoulliMeasure E).toReal = (bernoulliMeasure E).toReal * (bernoulliMeasure E).toReal := by
    have := congr_arg ENNReal.toReal hsq
    simpa [ENNReal.toReal_mul] using this
  have h01 : (bernoulliMeasure E).toReal = 0 ∨ (bernoulliMeasure E).toReal = 1 := by
    have hfac : (bernoulliMeasure E).toReal * ((bernoulliMeasure E).toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · left; exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
  · right; rw [← ENNReal.ofReal_toReal hfin, h1]; simp

/-- Identification of the filtration tail `F_{-∞}` with `B(X_1)` modulo `sharpnessMeasure`-null sets. -/
private lemma nullComplete_sharpnessFiltration_tail :
    nullComplete sharpnessMeasure sharpnessFiltration.tail =
      nullComplete sharpnessMeasure ((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst) := by
  have hmX1_le_tail :
      (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ≤ sharpnessFiltration.tail :=
    le_iInf fun m => le_sup_left
  apply le_antisymm
  · refine inf_le_inf_left _ (sup_le ?_ le_sup_right)
    intro s hs
    have htail_le : sharpnessFiltration.tail ≤ (inferInstance : MeasurableSpace SharpnessSpace) :=
      (iInf_le sharpnessFiltration.F 0).trans (sharpnessFiltration.le_ambient 0)
    have hs_amb : MeasurableSet s := htail_le s hs
    have hslice_tail : ∀ x₁ : BernoulliSeq,
        MeasurableSet[bernoulliTailSigma] (Prod.mk x₁ ⁻¹' s) := by
      intro x₁
      have hcomap_le : sharpnessFiltration.tail.comap (Prod.mk x₁) ≤ bernoulliTailSigma := by
        refine le_iInf fun m => ?_
        calc sharpnessFiltration.tail.comap (Prod.mk x₁)
            ≤ (sharpnessFiltration.F m).comap (Prod.mk x₁) :=
              MeasurableSpace.comap_mono (iInf_le sharpnessFiltration.F m)
          _ = (((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst).comap (Prod.mk x₁)) ⊔
              (⨆ (j : ℤ) (_ : j ≤ m), (inferInstance : MeasurableSpace Bool).comap
                (fun x : SharpnessSpace => x.2 j)).comap (Prod.mk x₁) :=
              MeasurableSpace.comap_sup
          _ ≤ bernoulliLeSigma m := by
              refine sup_le ?_ ?_
              · rw [MeasurableSpace.comap_comp]
                have hconst : Prod.fst ∘ Prod.mk x₁ = fun _ : BernoulliSeq => x₁ := rfl
                rw [hconst, MeasurableSpace.comap_const]
                exact bot_le
              · simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
                exact le_rfl
      exact hcomap_le _ ⟨s, hs, rfl⟩
    have hslice_01 : ∀ x₁ : BernoulliSeq,
        bernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 0 ∨ bernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 1 :=
      fun x₁ => bernoulli_tail_zero_or_one (hslice_tail x₁)
    have hmeas_slice : ∀ u : Set SharpnessSpace, MeasurableSet u →
        Measurable (fun x₁ : BernoulliSeq => bernoulliMeasure (Prod.mk x₁ ⁻¹' u)) := by
      intro u hu
      have heq : (fun x₁ : BernoulliSeq => bernoulliMeasure (Prod.mk x₁ ⁻¹' u)) =
          fun x₁ => ∫⁻ y, u.indicator (fun _ => (1 : ℝ≥0∞)) (x₁, y) ∂bernoulliMeasure := by
        ext x₁
        have hind : (fun y => u.indicator (fun _ => (1 : ℝ≥0∞)) (x₁, y)) =
            (Prod.mk x₁ ⁻¹' u).indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext y; by_cases hy : (x₁, y) ∈ u <;> simp [hy]
        rw [hind, lintegral_indicator (hu.preimage measurable_prodMk_left), lintegral_const, one_mul,
          Measure.restrict_apply_univ]
      rw [heq]
      exact (measurable_const.indicator hu).lintegral_prod_right'
    let A : Set BernoulliSeq := {x₁ : BernoulliSeq | bernoulliMeasure (Prod.mk x₁ ⁻¹' s) = 1}
    have hA_meas : MeasurableSet A :=
      (hmeas_slice s hs_amb) (measurableSet_singleton 1)
    let t : Set SharpnessSpace := Prod.fst ⁻¹' A
    have ht_mX1 : MeasurableSet[(inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst] t :=
      ⟨A, hA_meas, rfl⟩
    have ht_amb : MeasurableSet t := measurable_fst hA_meas
    have hdiff1_null : sharpnessMeasure (s \ t) = 0 := by
      unfold sharpnessMeasure
      rw [Measure.prod_apply (hs_amb.diff ht_amb)]
      refine (lintegral_eq_zero_iff (hmeas_slice (s \ t) (hs_amb.diff ht_amb))).mpr ?_
      refine Eventually.of_forall fun x₁ => ?_
      change bernoulliMeasure (Prod.mk x₁ ⁻¹' (s \ t)) = 0
      rcases hslice_01 x₁ with h0 | h1
      · refine measure_mono_null (fun y hy => hy.1) h0
      · have hx1A : x₁ ∈ A := h1
        have hemp : Prod.mk x₁ ⁻¹' (s \ t) = ∅ := by
          ext y; simp [t, hx1A]
        rw [hemp, measure_empty]
    have hdiff2_null : sharpnessMeasure (t \ s) = 0 := by
      unfold sharpnessMeasure
      rw [Measure.prod_apply (ht_amb.diff hs_amb)]
      refine (lintegral_eq_zero_iff (hmeas_slice (t \ s) (ht_amb.diff hs_amb))).mpr ?_
      refine Eventually.of_forall fun x₁ => ?_
      change bernoulliMeasure (Prod.mk x₁ ⁻¹' (t \ s)) = 0
      rcases hslice_01 x₁ with h0 | h1
      · have hx1nA : x₁ ∉ A := by simp [A, h0]
        have hemp : Prod.mk x₁ ⁻¹' (t \ s) = ∅ := by
          ext y; simp [t, hx1nA]
        rw [hemp, measure_empty]
      · have hsub : Prod.mk x₁ ⁻¹' (t \ s) ⊆ (Prod.mk x₁ ⁻¹' s)ᶜ := fun y hy => hy.2
        refine measure_mono_null hsub ?_
        rw [measure_compl (hs_amb.preimage measurable_prodMk_left) (measure_ne_top _ _),
          measure_univ, h1, tsub_self]
    have hst_eq : s = (t \ (t \ s)) ∪ (s \ t) := by
      ext x; by_cases hx1 : x ∈ s <;> by_cases hx2 : x ∈ t <;> simp [hx1, hx2]
    rw [hst_eq]
    have hsup1 : (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ≤
        ((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst) ⊔
          MeasurableSpace.generateFrom
            {u : Set SharpnessSpace | MeasurableSet u ∧ sharpnessMeasure u = 0} := le_sup_left
    have hsup2 : MeasurableSpace.generateFrom
        {u : Set SharpnessSpace | MeasurableSet u ∧ sharpnessMeasure u = 0} ≤
        ((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst) ⊔
          MeasurableSpace.generateFrom
            {u : Set SharpnessSpace | MeasurableSet u ∧ sharpnessMeasure u = 0} := le_sup_right
    exact ((hsup1 t ht_mX1).diff (hsup2 _ (MeasurableSpace.measurableSet_generateFrom
      ⟨ht_amb.diff hs_amb, hdiff2_null⟩))).union
      (hsup2 _ (MeasurableSpace.measurableSet_generateFrom ⟨hs_amb.diff ht_amb, hdiff1_null⟩))
  · exact inf_le_inf_left _ (sup_le_sup_right hmX1_le_tail _)

/-! ### Pinsker triviality of the diagonal Bernoulli shift `T_1 T_2` -/

/-- Elementary Gibbs inequality: `0 ≤ t log t - t + 1` for `0 ≤ t`, with equality iff `t = 1`. -/
private lemma gibbs_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * Real.log t - t + 1 := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog htpos.le
    have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
    linarith

private lemma gibbs_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) :
    t * Real.log t - t + 1 = 0 ↔ t = 1 := by
  constructor
  · intro heq
    by_contra hne
    rcases ht.eq_or_lt with rfl | htpos
    · simp at heq
    · have hne_inv : t⁻¹ ≠ 1 := fun h => hne (inv_eq_one.mp h)
      have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr htpos) hne_inv
      rw [Real.log_inv] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog htpos
      have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ htpos.ne'
      linarith
  · rintro rfl; simp

/-- Discrete conditional entropy `H(Q | R) := H(Q ∨ R) - H(R)` of two finite partitions. -/
private def discCondH {X : Type*} [mX : MeasurableSpace X] (μ : Measure X)
    (Q R : MeasPartition mX) : ℝ :=
  shannonEntropy μ (Q.join R) - shannonEntropy μ R

private lemma measPartition_inter_sum {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : MeasPartition mX)
    {s : Set X} (hs : MeasurableSet s) :
    ∑ i : Fin Q.n, (μ (Q.parts i ∩ s)).toReal = (μ s).toReal := by
  have hunion : (⋃ i : Fin Q.n, Q.parts i ∩ s) = s := by
    rw [← Set.iUnion_inter, Q.cover, Set.univ_inter]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin Q.n => Q.parts i ∩ s) :=
    fun i j hij => (Q.disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : μ s = ∑ i : Fin Q.n, μ (Q.parts i ∩ s) := by
    conv_lhs => rw [← hunion]
    rw [measure_iUnion hdisj fun i => (Q.meas i).inter hs, tsum_fintype]
  rw [hmeas, ENNReal.toReal_sum fun i _ => measure_ne_top _ _]

private lemma measPartition_parts_sum {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : MeasPartition mX) :
    ∑ i : Fin Q.n, (μ (Q.parts i)).toReal = 1 := by
  have h := measPartition_inter_sum μ Q MeasurableSet.univ
  simp only [Set.inter_univ, measure_univ, ENNReal.toReal_one] at h
  exact h

private lemma join_parts_eq {X : Type*} [mX : MeasurableSpace X]
    (Q R : MeasPartition mX) (i : Fin Q.n) (j : Fin R.n) :
    (Q.join R).parts (finProdFinEquiv (i, j)) = Q.parts i ∩ R.parts j := by
  simp [MeasPartition.join]

/-- Discrete conditional entropy formula in terms of conditional probabilities `μ(Q_i ∩ R_j) / μ(R_j)`. -/
private lemma discCondH_eq_sum {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    discCondH μ Q R =
      ∑ j : Fin R.n, (μ (R.parts j)).toReal *
        ∑ i : Fin Q.n, Real.negMulLog ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) := by
  unfold discCondH shannonEntropy
  change (∑ p : Fin (Q.n * R.n), Real.negMulLog (μ ((Q.join R).parts p)).toReal) -
      ∑ j : Fin R.n, Real.negMulLog (μ (R.parts j)).toReal = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hsub : (∑ j : Fin R.n, ∑ i : Fin Q.n,
        Real.negMulLog (μ ((Q.join R).parts (finProdFinEquiv (i, j)))).toReal) -
      ∑ j : Fin R.n, Real.negMulLog (μ (R.parts j)).toReal =
      ∑ j : Fin R.n, ((∑ i : Fin Q.n, Real.negMulLog (μ (Q.parts i ∩ R.parts j)).toReal) -
        Real.negMulLog (μ (R.parts j)).toReal) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [join_parts_eq]
  rw [hsub]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (μ (R.parts j)).toReal = 0
  · have hzero : ∀ i : Fin Q.n, (μ (Q.parts i ∩ R.parts j)).toReal = 0 := fun i => by
      have hle : (μ (Q.parts i ∩ R.parts j)).toReal ≤ (μ (R.parts j)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
      linarith [ENNReal.toReal_nonneg (a := μ (Q.parts i ∩ R.parts j))]
    simp [hj, hzero]
  · have hsplit : ∀ i : Fin Q.n,
        Real.negMulLog (μ (Q.parts i ∩ R.parts j)).toReal =
          (μ (R.parts j)).toReal *
            Real.negMulLog ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) +
          ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) *
            Real.negMulLog (μ (R.parts j)).toReal := fun i => by
      have hmul : ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) *
          (μ (R.parts j)).toReal = (μ (Q.parts i ∩ R.parts j)).toReal := div_mul_cancel₀ _ hj
      conv_lhs => rw [← hmul]
      rw [Real.negMulLog_mul, mul_comm ((μ (Q.parts i ∩ R.parts j)).toReal / _),
        add_comm, mul_comm (Real.negMulLog _)]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div,
      measPartition_inter_sum μ Q (R.meas j), div_self hj, one_mul, add_sub_cancel_right]

/-- Mutual information identity `H(Q) - H(Q | R) = ∑_{i,j} μ(Q_i) μ(R_j) ψ(μ(Q_i ∩ R_j) / (μ(Q_i) μ(R_j)))`. -/
private lemma mutualInfo_eq_gibbs {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    shannonEntropy μ Q - discCondH μ Q R =
      ∑ i : Fin Q.n, ∑ j : Fin R.n,
        (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal *
          (((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) *
            Real.log ((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) -
            (μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal) + 1) := by
  have hterm : ∀ (i : Fin Q.n) (j : Fin R.n),
      (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal *
        (((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) *
          Real.log ((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) -
          (μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal) + 1) =
        (μ (Q.parts i ∩ R.parts j)).toReal *
          (Real.log (μ (Q.parts i ∩ R.parts j)).toReal - Real.log (μ (Q.parts i)).toReal -
            Real.log (μ (R.parts j)).toReal) -
        (μ (Q.parts i ∩ R.parts j)).toReal + (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal := by
    intro i j
    set p := (μ (Q.parts i)).toReal
    set q := (μ (R.parts j)).toReal
    set r := (μ (Q.parts i ∩ R.parts j)).toReal
    by_cases hr : r = 0
    · simp [hr]
    · have hp : p ≠ 0 := fun h => hr (le_antisymm
        ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)).trans_eq h)
        ENNReal.toReal_nonneg)
      have hq : q ≠ 0 := fun h => hr (le_antisymm
        ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)).trans_eq h)
        ENNReal.toReal_nonneg)
      have hpq : p * q ≠ 0 := mul_ne_zero hp hq
      rw [Real.log_div hr hpq, Real.log_mul hp hq]
      field_simp [hpq]
      ring
  simp_rw [hterm]
  have hsum_ij_r : ∑ i : Fin Q.n, ∑ j : Fin R.n, (μ (Q.parts i ∩ R.parts j)).toReal = 1 := by
    calc ∑ i : Fin Q.n, ∑ j : Fin R.n, (μ (Q.parts i ∩ R.parts j)).toReal
        = ∑ i : Fin Q.n, (μ (Q.parts i)).toReal := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa only [Set.inter_comm] using measPartition_inter_sum μ R (Q.meas i)
      _ = 1 := measPartition_parts_sum μ Q
  have hsum_ij_pq : ∑ i : Fin Q.n, ∑ j : Fin R.n, (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal = 1 := by
    simp_rw [← Finset.mul_sum, measPartition_parts_sum μ R, mul_one, measPartition_parts_sum μ Q]
  have hsum_logQ : ∑ i : Fin Q.n, ∑ j : Fin R.n,
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (Q.parts i)).toReal =
      - shannonEntropy μ Q := by
    unfold shannonEntropy Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    simp_rw [← Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simpa only [Set.inter_comm] using measPartition_inter_sum μ R (Q.meas i)
  have hsum_logR : ∑ i : Fin Q.n, ∑ j : Fin R.n,
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (R.parts j)).toReal =
      - shannonEntropy μ R := by
    rw [Finset.sum_comm]
    unfold shannonEntropy Real.negMulLog
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    simp_rw [← Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact measPartition_inter_sum μ Q (R.meas j)
  have hsum_logQR : ∑ i : Fin Q.n, ∑ j : Fin R.n,
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (Q.parts i ∩ R.parts j)).toReal =
      - shannonEntropy μ (Q.join R) := by
    unfold shannonEntropy Real.negMulLog
    change _ = - ∑ p : Fin (Q.n * R.n), -(μ ((Q.join R).parts p)).toReal * Real.log (μ ((Q.join R).parts p)).toReal
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [join_parts_eq]
  have hexpand : ∀ (i : Fin Q.n) (j : Fin R.n),
      (μ (Q.parts i ∩ R.parts j)).toReal *
        (Real.log (μ (Q.parts i ∩ R.parts j)).toReal - Real.log (μ (Q.parts i)).toReal -
          Real.log (μ (R.parts j)).toReal) -
      (μ (Q.parts i ∩ R.parts j)).toReal + (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal =
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (Q.parts i ∩ R.parts j)).toReal -
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (Q.parts i)).toReal -
      (μ (Q.parts i ∩ R.parts j)).toReal * Real.log (μ (R.parts j)).toReal -
      (μ (Q.parts i ∩ R.parts j)).toReal + (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal :=
    fun _ _ => by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum_logQR, hsum_logQ, hsum_logR, hsum_ij_r, hsum_ij_pq]
  unfold discCondH
  ring

private lemma discCondH_le_shannonEntropy {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    discCondH μ Q R ≤ shannonEntropy μ Q := by
  have hmi : 0 ≤ shannonEntropy μ Q - discCondH μ Q R := by
    rw [mutualInfo_eq_gibbs]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (gibbs_nonneg (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  linarith

private lemma indep_of_discCondH_eq {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R : MeasPartition mX)
    (heq : discCondH μ Q R = shannonEntropy μ Q) :
    ∀ (i : Fin Q.n) (j : Fin R.n), μ (Q.parts i ∩ R.parts j) = μ (Q.parts i) * μ (R.parts j) := by
  have hsum0 : ∑ i : Fin Q.n, ∑ j : Fin R.n,
      (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal *
        (((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) *
          Real.log ((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) -
          (μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal) + 1) = 0 := by
    rw [← mutualInfo_eq_gibbs, heq, sub_self]
  have hnn : ∀ (i : Fin Q.n) (j : Fin R.n),
      0 ≤ (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal *
        (((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) *
          Real.log ((μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal)) -
          (μ (Q.parts i ∩ R.parts j)).toReal / ((μ (Q.parts i)).toReal * (μ (R.parts j)).toReal) + 1) :=
    fun i j => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (gibbs_nonneg (div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)))
  intro i j
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn a b).mp hsum0 i (Finset.mem_univ i)
  have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn i b).mp hi0 j (Finset.mem_univ j)
  by_cases hpq : (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal = 0
  · rcases mul_eq_zero.mp hpq with hp | hq
    · have h0 : μ (Q.parts i) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hp |>.resolve_right (measure_ne_top _ _)
      rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    · have h0 : μ (R.parts j) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hq |>.resolve_right (measure_ne_top _ _)
      rw [h0, mul_zero]
      exact measure_mono_null Set.inter_subset_right h0
  · have hgibbs0 := (mul_eq_zero.mp hij0).resolve_left hpq
    have hdiv1 := (gibbs_eq_zero_iff (div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mp hgibbs0
    have hreal : (μ (Q.parts i ∩ R.parts j)).toReal =
        (μ (Q.parts i)).toReal * (μ (R.parts j)).toReal :=
      (div_eq_one_iff_eq hpq).mp hdiv1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Q.parts i ∩ R.parts j)), hreal,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Discrete conditional entropy is nonneg. -/
private lemma discCondH_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R : MeasPartition mX) :
    0 ≤ discCondH μ Q R := by
  rw [discCondH_eq_sum]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _ => ?_)
  have h0 : 0 ≤ (μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h1 : (μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal ≤ 1 := by
    by_cases hj : (μ (R.parts j)).toReal = 0
    · simp [hj]
    · exact (div_le_one (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hj))).mpr
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right))
  exact Real.negMulLog_nonneg h0 h1

/-- Conditioning on a finer partition does not increase discrete conditional entropy:
`H(Q | R ∨ S) ≤ H(Q | R)`. -/
private lemma discCondH_join_right_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q R S : MeasPartition mX) :
    discCondH μ Q (R.join S) ≤ discCondH μ Q R := by
  rw [discCondH_eq_sum μ Q (R.join S), discCondH_eq_sum μ Q R]
  change (∑ p : Fin (R.n * S.n), (μ ((R.join S).parts p)).toReal *
      ∑ i : Fin Q.n, Real.negMulLog
        ((μ (Q.parts i ∩ (R.join S).parts p)).toReal / (μ ((R.join S).parts p)).toReal)) ≤ _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : (μ (R.parts j)).toReal = 0
  · have hzero : ∀ k : Fin S.n, (μ ((R.join S).parts (finProdFinEquiv (j, k)))).toReal = 0 := fun k => by
      rw [join_parts_eq]
      exact le_antisymm
        ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)).trans_eq hj)
        ENNReal.toReal_nonneg
    simp [hj, hzero]
  · have hj_pos : 0 < (μ (R.parts j)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hj)
    have hμj_pos : μ (R.parts j) ≠ 0 := fun h => hj (by simp [h])
    let μj : Measure X := (μ (R.parts j))⁻¹ • μ.restrict (R.parts j)
    have : IsProbabilityMeasure μj := ⟨by
      simp [μj, ENNReal.inv_mul_cancel hμj_pos (measure_ne_top _ _)]⟩
    have hμj_set : ∀ A : Set X, (μj A).toReal = (μ (A ∩ R.parts j)).toReal / (μ (R.parts j)).toReal := by
      intro A
      simp [μj, Measure.restrict_apply', R.meas j, ENNReal.toReal_mul, ENNReal.toReal_inv,
        div_eq_inv_mul]
    have hLHS : ∑ k : Fin S.n, (μ ((R.join S).parts (finProdFinEquiv (j, k)))).toReal *
          ∑ i : Fin Q.n, Real.negMulLog
            ((μ (Q.parts i ∩ (R.join S).parts (finProdFinEquiv (j, k)))).toReal /
              (μ ((R.join S).parts (finProdFinEquiv (j, k)))).toReal) =
        (μ (R.parts j)).toReal * discCondH μj Q S := by
      rw [discCondH_eq_sum μj Q S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [join_parts_eq, hμj_set (S.parts k), ← mul_assoc,
        mul_div_cancel₀ _ hj, Set.inter_comm (S.parts k) (R.parts j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hμj_set (Q.parts i ∩ S.parts k), div_div_div_cancel_right₀ hj]
      have hset1 : Q.parts i ∩ (R.parts j ∩ S.parts k) = Q.parts i ∩ S.parts k ∩ R.parts j := by
        ext x; simp [and_left_comm, and_comm]
      rw [hset1, Set.inter_comm (R.parts j) (S.parts k)]
    have hRHS : (μ (R.parts j)).toReal *
          ∑ i : Fin Q.n, Real.negMulLog ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) =
        (μ (R.parts j)).toReal * shannonEntropy μj Q := by
      congr 1; unfold shannonEntropy
      refine Finset.sum_congr rfl fun i _ => by rw [hμj_set (Q.parts i)]
    rw [hLHS, hRHS]
    exact mul_le_mul_of_nonneg_left (discCondH_le_shannonEntropy μj Q S) hj_pos.le

/-- Symmetry `H(Q ∨ R) = H(R ∨ Q)`. -/
private lemma shannonEntropy_join_comm {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (Q R : MeasPartition mX) :
    shannonEntropy μ (Q.join R) = shannonEntropy μ (R.join Q) := by
  unfold shannonEntropy
  change (∑ p : Fin (Q.n * R.n), Real.negMulLog (μ ((Q.join R).parts p)).toReal) =
    ∑ p : Fin (R.n * Q.n), Real.negMulLog (μ ((R.join Q).parts p)).toReal
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [join_parts_eq, join_parts_eq, Set.inter_comm]

private lemma join_parts_L {X : Type*} [mX : MeasurableSpace X]
    (A B C : MeasPartition mX) (a : Fin A.n) (b : Fin B.n) (c : Fin C.n) :
    ((A.join B).join C).parts (finProdFinEquiv (finProdFinEquiv (a, b), c)) =
      (A.parts a ∩ B.parts b) ∩ C.parts c := by
  have h1 := join_parts_eq (A.join B) C (finProdFinEquiv (a, b)) c
  have h2 := join_parts_eq A B a b
  exact h1.trans (congrArg (· ∩ C.parts c) h2)

private lemma join_parts_R {X : Type*} [mX : MeasurableSpace X]
    (A B C : MeasPartition mX) (a : Fin A.n) (b : Fin B.n) (c : Fin C.n) :
    (A.join (B.join C)).parts (finProdFinEquiv (a, finProdFinEquiv (b, c))) =
      A.parts a ∩ (B.parts b ∩ C.parts c) := by
  have h1 := join_parts_eq A (B.join C) a (finProdFinEquiv (b, c))
  have h2 := join_parts_eq B C b c
  exact h1.trans (congrArg (A.parts a ∩ ·) h2)

/-- Subadditivity: `H(Q₁ ∨ Q₂ | R) ≤ H(Q₁ | R) + H(Q₂ | R)`. -/
private lemma discCondH_join_left_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Q₁ Q₂ R : MeasPartition mX) :
    discCondH μ (Q₁.join Q₂) R ≤ discCondH μ Q₁ R + discCondH μ Q₂ R := by
  have hassoc : shannonEntropy μ ((Q₁.join Q₂).join R) = shannonEntropy μ (Q₁.join (Q₂.join R)) := by
    unfold shannonEntropy
    change (∑ p : Fin ((Q₁.n * Q₂.n) * R.n), Real.negMulLog (μ (((Q₁.join Q₂).join R).parts p)).toReal) =
      ∑ p : Fin (Q₁.n * (Q₂.n * R.n)), Real.negMulLog (μ ((Q₁.join (Q₂.join R)).parts p)).toReal
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hL : ∀ j : Fin R.n, ∑ p : Fin (Q₁.n * Q₂.n),
        Real.negMulLog (μ (((Q₁.join Q₂).join R).parts (finProdFinEquiv (p, j)))).toReal =
        ∑ i₁ : Fin Q₁.n, ∑ i₂ : Fin Q₂.n,
          Real.negMulLog (μ (Q₁.parts i₁ ∩ (Q₂.parts i₂ ∩ R.parts j))).toReal := fun j => by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [join_parts_L Q₁ Q₂ R i₁ i₂ j, Set.inter_assoc]
    have hR : ∀ i₁ : Fin Q₁.n, ∑ p : Fin (Q₂.n * R.n),
        Real.negMulLog (μ ((Q₁.join (Q₂.join R)).parts (finProdFinEquiv (i₁, p)))).toReal =
        ∑ i₂ : Fin Q₂.n, ∑ j : Fin R.n,
          Real.negMulLog (μ (Q₁.parts i₁ ∩ (Q₂.parts i₂ ∩ R.parts j))).toReal := fun i₁ => by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j _ => ?_
      rw [join_parts_R Q₁ Q₂ R i₁ i₂ j]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => hL j).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => (Finset.sum_comm.trans (hR i₁).symm)
  have hstep := discCondH_join_right_le μ Q₁ R Q₂
  have hcomm : shannonEntropy μ (Q₁.join (R.join Q₂)) = shannonEntropy μ (Q₁.join (Q₂.join R)) := by
    rw [shannonEntropy_join_comm μ Q₁ (R.join Q₂), shannonEntropy_join_comm μ Q₁ (Q₂.join R)]
    unfold shannonEntropy
    change (∑ p : Fin ((R.n * Q₂.n) * Q₁.n), Real.negMulLog (μ (((R.join Q₂).join Q₁).parts p)).toReal) =
      ∑ p : Fin ((Q₂.n * R.n) * Q₁.n), Real.negMulLog (μ (((Q₂.join R).join Q₁).parts p)).toReal
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    conv_rhs => rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have h1 : ∀ i₁ : Fin Q₁.n, ∑ p : Fin (R.n * Q₂.n),
        Real.negMulLog (μ (((R.join Q₂).join Q₁).parts (finProdFinEquiv (p, i₁)))).toReal =
        ∑ j : Fin R.n, ∑ i₂ : Fin Q₂.n,
          Real.negMulLog (μ ((R.parts j ∩ Q₂.parts i₂) ∩ Q₁.parts i₁)).toReal := fun i₁ => by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [join_parts_L R Q₂ Q₁ j i₂ i₁]
    have h2 : ∀ i₁ : Fin Q₁.n, ∑ p : Fin (Q₂.n * R.n),
        Real.negMulLog (μ (((Q₂.join R).join Q₁).parts (finProdFinEquiv (p, i₁)))).toReal =
        ∑ i₂ : Fin Q₂.n, ∑ j : Fin R.n,
          Real.negMulLog (μ ((R.parts j ∩ Q₂.parts i₂) ∩ Q₁.parts i₁)).toReal := fun i₁ => by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j _ => ?_
      rw [join_parts_L Q₂ R Q₁ i₂ j i₁, Set.inter_comm (Q₂.parts i₂) (R.parts j)]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    exact (h1 i₁).trans (Finset.sum_comm.trans (h2 i₁).symm)
  unfold discCondH at hstep ⊢
  rw [hcomm, shannonEntropy_join_comm μ R Q₂] at hstep
  rw [hassoc]
  linarith

/-- If every atom of `Q` is `R.sigma`-measurable (in particular `Q.sigma ≤ R.sigma`), then
`H(Q ∨ R) = H(R)` and `H(Q) ≤ H(R)`. -/
private lemma shannonEntropy_le_of_refines {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {Q R : MeasPartition mX}
    (href : ∀ j : Fin R.n, ∃ i : Fin Q.n, R.parts j ⊆ Q.parts i) :
    shannonEntropy μ Q ≤ shannonEntropy μ R := by
  have hzero : discCondH μ Q R = 0 := by
    rw [discCondH_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨i₀, hi₀⟩ := href j
    by_cases hj : (μ (R.parts j)).toReal = 0
    · simp [hj]
    · suffices hsum : ∑ i : Fin Q.n, Real.negMulLog
          ((μ (Q.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        rw [Set.inter_eq_right.mpr hi₀, div_self hj, Real.negMulLog_one]
      · have hemp : Q.parts i ∩ R.parts j = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp ((Q.disj hi).mono_right hi₀)
        simp [hemp]
  have hle : shannonEntropy μ Q ≤ shannonEntropy μ (Q.join R) := by
    have hnn := discCondH_nonneg μ R Q
    unfold discCondH at hnn
    rw [shannonEntropy_join_comm μ R Q] at hnn
    linarith
  unfold discCondH at hzero
  linarith

/-- Measure-preserving comap preserves `shannonEntropy` and `discCondH`. -/
private lemma shannonEntropy_comap {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} {τ : X → X} (hτ : MeasurePreserving τ μ μ) (Q : MeasPartition mX) :
    shannonEntropy μ (Q.comap hτ.measurable) = shannonEntropy μ Q := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  change Real.negMulLog (μ (τ ⁻¹' Q.parts i)).toReal = _
  rw [hτ.measure_preimage (Q.meas i).nullMeasurableSet]

private lemma discCondH_comap {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} {τ : X → X} (hτ : MeasurePreserving τ μ μ) (Q R : MeasPartition mX) :
    discCondH μ (Q.comap hτ.measurable) (R.comap hτ.measurable) = discCondH μ Q R := by
  unfold discCondH
  rw [shannonEntropy_comap hτ R]
  congr 1
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun p _ => ?_
  change Real.negMulLog (μ (τ ⁻¹' Q.parts (finProdFinEquiv.symm p).1 ∩
      τ ⁻¹' R.parts (finProdFinEquiv.symm p).2)).toReal =
    Real.negMulLog (μ (Q.parts (finProdFinEquiv.symm p).1 ∩
      R.parts (finProdFinEquiv.symm p).2)).toReal
  rw [← Set.preimage_inter]
  congr 2
  exact hτ.measure_preimage ((Q.meas _).inter (R.meas _)).nullMeasurableSet

/-- If `L₁` is a sublist of `L₂` (as sets of elements), then `joinAlongList A R L₂` refines
`joinAlongList A R L₁`. -/
private lemma joinAlongList_refines_of_subset {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} (A : MPAction G X μ) (R : MeasPartition mX) (L₁ L₂ : List G)
    (hsub : ∀ g ∈ L₁, g ∈ L₂) :
    ∀ j : Fin (joinAlongList A R L₂).n, ∃ i : Fin (joinAlongList A R L₁).n,
      (joinAlongList A R L₂).parts j ⊆ (joinAlongList A R L₁).parts i := by
  have hsingle : ∀ (g : G) (L : List G), g ∈ L →
      ∀ j : Fin (joinAlongList A R L).n, ∃ i : Fin R.n,
        (joinAlongList A R L).parts j ⊆ (R.comap (A.mp g).measurable).parts i := by
    intro g L
    induction L with
    | nil => intro h; cases h
    | cons a l ih =>
      intro hmem j
      let j' : Fin (R.n * (joinAlongList A R l).n) := j
      let p := finProdFinEquiv.symm j'
      have hj : (joinAlongList A R (a :: l)).parts j =
          (R.comap (A.mp a).measurable).parts p.1 ∩ (joinAlongList A R l).parts p.2 := rfl
      rcases List.mem_cons.mp hmem with rfl | hl
      · exact ⟨p.1, by rw [hj]; exact Set.inter_subset_left⟩
      · obtain ⟨i, hi⟩ := ih hl p.2
        exact ⟨i, by rw [hj]; exact Set.inter_subset_right.trans hi⟩
  induction L₁ with
  | nil =>
    intro j
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
    simp [joinAlongList, MeasPartition.trivial]
  | cons a l ih =>
    intro j
    obtain ⟨i₁, hi₁⟩ := hsingle a L₂ (hsub a List.mem_cons_self) j
    obtain ⟨i₂, hi₂⟩ := ih (fun g hg => hsub g (List.mem_cons_of_mem a hg)) j
    refine ⟨finProdFinEquiv (i₁, i₂), ?_⟩
    change (joinAlongList A R L₂).parts j ⊆
      ((R.comap (A.mp a).measurable).join (joinAlongList A R l)).parts (finProdFinEquiv (i₁, i₂))
    simp only [MeasPartition.join, Equiv.symm_apply_apply]
    exact Set.subset_inter hi₁ hi₂

/-- Subadditivity of `discCondH` along a list of translates:
`H(joinAlongList A Q L | joinAlongList A R L) ≤ L.length * H(Q | R)`. -/
private lemma discCondH_joinAlongList_le {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (A : MPAction G X μ)
    (Q R : MeasPartition mX) (L : List G) :
    discCondH μ (joinAlongList A Q L) (joinAlongList A R L) ≤
      (L.length : ℝ) * discCondH μ Q R := by
  induction L with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, joinAlongList]
    have h0 : discCondH μ (MeasPartition.trivial mX) (MeasPartition.trivial mX) = 0 := by
      unfold discCondH shannonEntropy MeasPartition.join MeasPartition.trivial
      simp
    exact h0.le
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, joinAlongList]
    have h1 := discCondH_join_left_le μ (Q.comap (A.mp a).measurable) (joinAlongList A Q l)
      ((R.comap (A.mp a).measurable).join (joinAlongList A R l))
    have h2 := discCondH_join_right_le μ (Q.comap (A.mp a).measurable)
      (R.comap (A.mp a).measurable) (joinAlongList A R l)
    have h3 : discCondH μ (joinAlongList A Q l)
        ((R.comap (A.mp a).measurable).join (joinAlongList A R l)) ≤
        discCondH μ (joinAlongList A Q l) (joinAlongList A R l) := by
      have hcomm : discCondH μ (joinAlongList A Q l)
          ((R.comap (A.mp a).measurable).join (joinAlongList A R l)) =
          discCondH μ (joinAlongList A Q l)
            ((joinAlongList A R l).join (R.comap (A.mp a).measurable)) := by
        unfold discCondH
        rw [shannonEntropy_join_comm μ (R.comap (A.mp a).measurable) (joinAlongList A R l)]
        congr 1
        rw [shannonEntropy_join_comm μ (joinAlongList A Q l),
          shannonEntropy_join_comm μ (joinAlongList A Q l)]
        unfold shannonEntropy
        let QL := joinAlongList A Q l
        let RL := joinAlongList A R l
        let Ra := R.comap (A.mp a).measurable
        change (∑ p : Fin ((Ra.n * RL.n) * QL.n), Real.negMulLog (μ (((Ra.join RL).join QL).parts p)).toReal) =
          ∑ p : Fin ((RL.n * Ra.n) * QL.n), Real.negMulLog (μ (((RL.join Ra).join QL).parts p)).toReal
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        conv_rhs => rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        conv_rhs => rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        congr 3
        exact (join_parts_L Ra RL QL c b i).trans
          ((congrArg (· ∩ QL.parts i) (Set.inter_comm (Ra.parts c) (RL.parts b))).trans
            (join_parts_L RL Ra QL b c i).symm)
      rw [hcomm]
      exact discCondH_join_right_le μ (joinAlongList A Q l) (joinAlongList A R l)
        (R.comap (A.mp a).measurable)
    rw [discCondH_comap (A.mp a) Q R] at h2
    linarith

/-- Coordinate cylinder partition on `SharpnessSpace` indexed by a finite set `S : Finset ℤ`
of time indices (recording both `x.1 j` and `x.2 j` for `j ∈ S`). -/
private def sharpCoordPart (S : Finset ℤ) :
    MeasPartition (inferInstance : MeasurableSpace SharpnessSpace) :=
  let e : Fin (Fintype.card (S → Bool × Bool)) ≃ (S → Bool × Bool) :=
    (Fintype.equivFin (S → Bool × Bool)).symm
  { n := Fintype.card (S → Bool × Bool)
    parts := fun i => {x : SharpnessSpace | ∀ j : S, (x.1 j.1, x.2 j.1) = e i j}
    meas := fun i => by
      have heq : {x : SharpnessSpace | ∀ j : S, (x.1 j.1, x.2 j.1) = e i j} =
          ⋂ j : S, (fun x : SharpnessSpace => (x.1 j.1, x.2 j.1)) ⁻¹' {e i j} := by
        ext x; simp
      rw [heq]
      refine MeasurableSet.iInter fun j => ?_
      exact (((measurable_pi_apply j.1).comp measurable_fst).prodMk
        ((measurable_pi_apply j.1).comp measurable_snd)) (MeasurableSet.of_discrete)
    disj := fun i₁ i₂ hne => by
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx1 hx2
      apply hne
      apply e.injective
      ext j
      · exact congr_arg Prod.fst ((hx1 j).symm.trans (hx2 j))
      · exact congr_arg Prod.snd ((hx1 j).symm.trans (hx2 j))
    cover := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨e.symm (fun j : S => (x.1 j.1, x.2 j.1)), fun j => ?_⟩
      simp }

/-- Every atom of `sharpCoordPart S` has `sharpnessMeasure` equal to `(1/4)^S.card`. -/
private lemma sharpnessMeasure_coordPart (S : Finset ℤ) (i : Fin (sharpCoordPart S).n) :
    sharpnessMeasure ((sharpCoordPart S).parts i) = ((4 : ℝ≥0∞)⁻¹) ^ S.card := by
  let e : Fin (Fintype.card (S → Bool × Bool)) ≃ (S → Bool × Bool) :=
    (Fintype.equivFin (S → Bool × Bool)).symm
  let t₁ : ℤ → Set Bool := fun j => if hj : j ∈ S then {(e i ⟨j, hj⟩).1} else Set.univ
  let t₂ : ℤ → Set Bool := fun j => if hj : j ∈ S then {(e i ⟨j, hj⟩).2} else Set.univ
  have hpart : (sharpCoordPart S).parts i =
      Set.pi (S : Set ℤ) t₁ ×ˢ Set.pi (S : Set ℤ) t₂ := by
    ext x
    simp only [sharpCoordPart, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      t₁, t₂]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · split_ifs; exact congr_arg Prod.fst (h ⟨j, hj⟩)
      · split_ifs; exact congr_arg Prod.snd (h ⟨j, hj⟩)
    · rintro ⟨h1, h2⟩ ⟨j, hj⟩
      have h1' := h1 j hj; split_ifs at h1'
      have h2' := h2 j hj; split_ifs at h2'
      exact Prod.ext h1' h2'
  rw [hpart]
  unfold sharpnessMeasure bernoulliMeasure
  rw [Measure.prod_prod,
    Measure.infinitePi_pi (fun _ => fairBoolMeasure) (fun _ _ => MeasurableSet.of_discrete),
    Measure.infinitePi_pi (fun _ => fairBoolMeasure) (fun _ _ => MeasurableSet.of_discrete)]
  have hfair : ∀ b : Bool, fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
    intro b; cases b <;> simp [fairBoolMeasure]
  have hprod1 : ∏ j ∈ S, fairBoolMeasure (t₁ j) = ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
    calc ∏ j ∈ S, fairBoolMeasure (t₁ j)
        = ∏ _j ∈ S, (2 : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun j hj => by
          dsimp only [t₁]; split_ifs; exact hfair _
      _ = ((2 : ℝ≥0∞)⁻¹) ^ S.card := Finset.prod_const _
  have hprod2 : ∏ j ∈ S, fairBoolMeasure (t₂ j) = ((2 : ℝ≥0∞)⁻¹) ^ S.card := by
    calc ∏ j ∈ S, fairBoolMeasure (t₂ j)
        = ∏ _j ∈ S, (2 : ℝ≥0∞)⁻¹ := Finset.prod_congr rfl fun j hj => by
          dsimp only [t₂]; split_ifs; exact hfair _
      _ = ((2 : ℝ≥0∞)⁻¹) ^ S.card := Finset.prod_const _
  rw [hprod1, hprod2, ← mul_pow]
  congr 1
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- Exact Shannon entropy of `sharpCoordPart S`: `H(sharpCoordPart S) = S.card * log 4`. -/
private lemma shannonEntropy_sharpCoordPart (S : Finset ℤ) :
    shannonEntropy sharpnessMeasure (sharpCoordPart S) = (S.card : ℝ) * Real.log 4 := by
  unfold shannonEntropy
  have hcard : (sharpCoordPart S).n = 4 ^ S.card := by
    change Fintype.card (S → Bool × Bool) = 4 ^ S.card
    simp [Fintype.card_prod]
  have hterm : ∀ i : Fin (sharpCoordPart S).n,
      Real.negMulLog (sharpnessMeasure ((sharpCoordPart S).parts i)).toReal =
        ((4 : ℝ)⁻¹) ^ S.card * ((S.card : ℝ) * Real.log 4) := by
    intro i
    rw [sharpnessMeasure_coordPart S i, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp only [ENNReal.toReal_ofNat, Real.negMulLog, Real.log_pow, Real.log_inv]
    ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow, one_mul]

/-- The `σ`-algebra of measurable sets with `sharpnessMeasure ∈ {0, 1}`. -/
private def zeroOneSigma : MeasurableSpace SharpnessSpace where
  MeasurableSet' s := MeasurableSet s ∧ (sharpnessMeasure s = 0 ∨ sharpnessMeasure s = 1)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl measure_empty⟩
  measurableSet_compl s := fun ⟨hs, h01⟩ => ⟨hs.compl, by
    rw [measure_compl hs (measure_ne_top _ _), measure_univ]
    rcases h01 with h0 | h1
    · rw [h0, tsub_zero]; exact Or.inr rfl
    · rw [h1, tsub_self]; exact Or.inl rfl⟩
  measurableSet_iUnion f hf :=
    ⟨MeasurableSet.iUnion (fun i => (hf i).1), by
      by_cases hex : ∃ i, sharpnessMeasure (f i) = 1
      · rcases hex with ⟨i, hi⟩
        right
        have hle : sharpnessMeasure (⋃ j, f j) ≤ 1 := by
          simpa [measure_univ] using
            measure_mono (μ := sharpnessMeasure) (Set.subset_univ (⋃ j, f j))
        refine le_antisymm hle ?_
        rw [← hi]
        exact measure_mono (Set.subset_iUnion f i)
      · left
        exact measure_iUnion_null fun i => (hf i).2.resolve_right fun h => hex ⟨i, h⟩⟩

/-- The diagonal Bernoulli shift `T_1 T_2` has trivial Pinsker `σ`-algebra. -/
private lemma pinsker_T12_zero_or_one :
    let T12 : ZrAction 1 SharpnessSpace sharpnessMeasure :=
      sharpnessZrAction.pullbackZr ![![1, 1]]
    ∀ s : Set SharpnessSpace, MeasurableSet[pinskerZr T12] s →
      sharpnessMeasure s = 0 ∨ sharpnessMeasure s = 1 := by
  intro T12
  -- First show that every partition R with dynEntropyZr T12 R = 0 has all atoms of measure 0 or 1
  have hR_01 : ∀ (R : MeasPartition (inferInstance : MeasurableSpace SharpnessSpace)),
      dynEntropyZr T12 R = 0 →
      ∀ j : Fin R.n, sharpnessMeasure (R.parts j) = 0 ∨ sharpnessMeasure (R.parts j) = 1 := by
    intro R hR0
    -- Step 1: For every K : ℕ, R is independent of sharpCoordPart (Finset.Icc (-K) K)
    have hR_indep_K : ∀ (K : ℕ) (i : Fin (sharpCoordPart (Finset.Icc (-(K : ℤ)) (K : ℤ))).n)
        (j : Fin R.n),
        sharpnessMeasure ((sharpCoordPart (Finset.Icc (-(K : ℤ)) (K : ℤ))).parts i ∩ R.parts j) =
          sharpnessMeasure ((sharpCoordPart (Finset.Icc (-(K : ℤ)) (K : ℤ))).parts i) *
            sharpnessMeasure (R.parts j) := by
      intro K
      let IK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
      let QK := sharpCoordPart IK
      let W : ℕ := 2 * K + 1
      have hW_pos : 1 ≤ W := by omega
      have hIK_card : IK.card = W := by
        dsimp [IK, W]; rw [Int.card_Icc]; omega
      -- Show discCondH sharpnessMeasure QK R = shannonEntropy sharpnessMeasure QK
      suffices hcond_eq : discCondH sharpnessMeasure QK R = shannonEntropy sharpnessMeasure QK by
        exact indep_of_discCondH_eq sharpnessMeasure QK R hcond_eq
      refine le_antisymm (discCondH_le_shannonEntropy sharpnessMeasure QK R) ?_
      -- By contradiction / ε-bound from dynEntropyZr T12 R = 0
      by_contra hlt
      have hlt' : discCondH sharpnessMeasure QK R < shannonEntropy sharpnessMeasure QK :=
        lt_of_not_ge hlt
      set δ : ℝ := shannonEntropy sharpnessMeasure QK - discCondH sharpnessMeasure QK R
      have hδ_pos : 0 < δ := sub_pos.mpr hlt'
      -- For every L ≥ W, pack m = L / W disjoint translates of IK inside folnerBoxZr 1 L = [0, L)
      have hbound : ∀ L : ℕ, W ≤ L →
          δ / (2 * (W : ℝ)) ≤
            ((folnerBoxZr 1 L).card : ℝ)⁻¹ *
              shannonEntropy sharpnessMeasure (joinAlongList T12 R (folnerBoxZr 1 L).toList) := by
        intro L hLW
        let m : ℕ := L / W
        have hm_pos : 1 ≤ m := Nat.div_pos hLW hW_pos
        have hm_bound : L ≤ 2 * W * m := by
          have hdiv : W * m + L % W = L := Nat.div_add_mod L W
          have hmod : L % W < W := Nat.mod_lt _ hW_pos
          have h1 : W ≤ W * m := Nat.le_mul_of_pos_right W hm_pos
          nlinarith
        let shifts : List (Fin 1 → ℤ) :=
          List.ofFn fun t : Fin m => ![(K : ℤ) + (t.1 : ℤ) * (W : ℤ)]
        have hshifts_len : shifts.length = m := by simp [shifts]
        have hshifts_sub : ∀ g ∈ shifts, g ∈ (folnerBoxZr 1 L).toList := by
          intro g hg
          rw [Finset.mem_toList]
          simp only [shifts, List.mem_ofFn] at hg
          rcases hg with ⟨t, rfl⟩
          unfold folnerBoxZr
          rw [Fintype.mem_piFinset]
          intro idx
          fin_cases idx
          simp only [zero_add, ↓reduceIte, Finset.mem_Ico]
          have ht1 : (t.1 + 1) * W ≤ L :=
            (Nat.mul_le_mul_right W t.2).trans (Nat.div_mul_le_self L W)
          have hK_W : (2 : ℤ) * K + 1 = (W : ℤ) := by omega
          have ht1z : ((t.1 : ℤ) + 1) * (W : ℤ) ≤ (L : ℤ) := by exact_mod_cast ht1
          have ht0z : (0 : ℤ) ≤ (t.1 : ℤ) * (W : ℤ) := by positivity
          change (0 : ℤ) ≤ (K : ℤ) + (t.1 : ℤ) * (W : ℤ) ∧ (K : ℤ) + (t.1 : ℤ) * (W : ℤ) < (L : ℤ)
          exact ⟨by linarith, by linarith⟩
        -- Coordinate set covered by the m disjoint translates of IK: [0, m * W)
        let S_cov : Finset ℤ := Finset.Ico (0 : ℤ) ((m : ℤ) * (W : ℤ))
        have hScov_card : S_cov.card = m * W := by
          dsimp [S_cov]; rw [Int.card_Ico, sub_zero]
          have h1 : (m : ℤ) * (W : ℤ) = ((m * W : ℕ) : ℤ) := by push_cast; rfl
          rw [h1, Int.toNat_natCast]
        -- joinAlongList T12 QK shifts refines sharpCoordPart S_cov
        have href_Q : ∀ j : Fin (joinAlongList T12 QK shifts).n,
            ∃ i : Fin (sharpCoordPart S_cov).n,
              (joinAlongList T12 QK shifts).parts j ⊆ (sharpCoordPart S_cov).parts i := by
          intro j
          by_cases hemp : (joinAlongList T12 QK shifts).parts j = ∅
          · have hpos : 0 < (sharpCoordPart S_cov).n := Fintype.card_pos
            exact ⟨⟨0, hpos⟩, by rw [hemp]; exact Set.empty_subset _⟩
          · obtain ⟨x₀, hx₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
            have hmem := (sharpCoordPart S_cov).cover
            have hx0_u : x₀ ∈ ⋃ i, (sharpCoordPart S_cov).parts i := by rw [hmem]; trivial
            rcases Set.mem_iUnion.mp hx0_u with ⟨i, hi⟩
            refine ⟨i, fun x hx => ?_⟩
            have hsingle_agree : ∀ (g : Fin 1 → ℤ), g ∈ shifts →
                ∀ k ∈ IK, (x.1 (k + g 0), x.2 (k + g 0)) = (x₀.1 (k + g 0), x₀.2 (k + g 0)) := by
              intro g hg k hk
              have hsub_g : ∀ u ∈ [g], u ∈ shifts := fun u hu => by
                rcases List.mem_singleton.mp hu with rfl; exact hg
              obtain ⟨i_g, hi_g⟩ := joinAlongList_refines_of_subset T12 QK [g] shifts hsub_g j
              have h1 : x ∈ (joinAlongList T12 QK [g]).parts i_g := hi_g hx
              have h2 : x₀ ∈ (joinAlongList T12 QK [g]).parts i_g := hi_g hx₀
              let i_g' : Fin (QK.n * (MeasPartition.trivial (inferInstance : MeasurableSpace SharpnessSpace)).n) := i_g
              let p := finProdFinEquiv.symm i_g'
              have hpart_g : (joinAlongList T12 QK [g]).parts i_g =
                  (QK.comap (T12.mp g).measurable).parts p.1 ∩
                    (MeasPartition.trivial (inferInstance : MeasurableSpace SharpnessSpace)).parts p.2 := rfl
              rw [hpart_g] at h1 h2
              have hact : ∀ y : SharpnessSpace,
                  ((T12.act g y).1 k, (T12.act g y).2 k) = (y.1 (k + g 0), y.2 (k + g 0)) := by
                intro y
                simp [T12, MPAction.pullbackZr, sharpnessZrAction, sharpnessShift]
              have hx1 := h1.1 ⟨k, hk⟩
              have hx2 := h2.1 ⟨k, hk⟩
              rw [hact x] at hx1
              rw [hact x₀] at hx2
              exact hx1.trans hx2.symm
            intro ⟨z, hz⟩
            have hz_bounds : (0 : ℤ) ≤ z ∧ z < (m : ℤ) * (W : ℤ) := Finset.mem_Ico.mp hz
            let d : ℕ := z.toNat
            have hd_eq : (d : ℤ) = z := Int.toNat_of_nonneg hz_bounds.1
            have hd_lt : d < m * W := by
              have : (d : ℤ) < ((m * W : ℕ) : ℤ) := by push_cast; linarith
              exact_mod_cast this
            let t_nat : ℕ := d / W
            have ht_lt : t_nat < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            let t : Fin m := ⟨t_nat, ht_lt⟩
            let g : Fin 1 → ℤ := ![(K : ℤ) + (t.1 : ℤ) * (W : ℤ)]
            have hg_mem : g ∈ shifts := by
              simp only [shifts, List.mem_ofFn]; exact ⟨t, rfl⟩
            let k : ℤ := z - g 0
            have hk_mem : k ∈ IK := by
              dsimp [IK, k, g]
              have hdiv : W * t_nat + d % W = d := Nat.div_add_mod d W
              have hmod : d % W < W := Nat.mod_lt d hW_pos
              have hdivz : (W : ℤ) * (t_nat : ℤ) + (d % W : ℤ) = (d : ℤ) := by exact_mod_cast hdiv
              have hmodz : (0 : ℤ) ≤ (d % W : ℤ) ∧ (d % W : ℤ) ≤ (W : ℤ) - 1 := by omega
              have hWz : (W : ℤ) = 2 * (K : ℤ) + 1 := by omega
              rw [Finset.mem_Icc]
              exact ⟨by linarith, by linarith⟩
            have hzk : k + g 0 = z := sub_add_cancel z (g 0)
            have hagree := hsingle_agree g hg_mem k hk_mem
            rw [hzk] at hagree
            exact hagree.trans (hi ⟨z, hz⟩)
        have hHQ_ge : (m : ℝ) * shannonEntropy sharpnessMeasure QK ≤
            shannonEntropy sharpnessMeasure (joinAlongList T12 QK shifts) := by
          have h1 := shannonEntropy_le_of_refines sharpnessMeasure href_Q
          rw [shannonEntropy_sharpCoordPart S_cov, hScov_card] at h1
          have hQK_eq : shannonEntropy sharpnessMeasure QK = (W : ℝ) * Real.log 4 := by
            dsimp only [QK]; rw [shannonEntropy_sharpCoordPart IK, hIK_card]
          rw [hQK_eq]
          push_cast at h1
          linarith
        have hHR_le : shannonEntropy sharpnessMeasure (joinAlongList T12 R shifts) ≤
            shannonEntropy sharpnessMeasure (joinAlongList T12 R (folnerBoxZr 1 L).toList) :=
          shannonEntropy_le_of_refines sharpnessMeasure
            (joinAlongList_refines_of_subset T12 R shifts (folnerBoxZr 1 L).toList hshifts_sub)
        have hcond_le : discCondH sharpnessMeasure (joinAlongList T12 QK shifts)
            (joinAlongList T12 R shifts) ≤ (m : ℝ) * discCondH sharpnessMeasure QK R := by
          simpa [hshifts_len] using discCondH_joinAlongList_le T12 QK R shifts
        have hHQ_le_join : shannonEntropy sharpnessMeasure (joinAlongList T12 QK shifts) ≤
            shannonEntropy sharpnessMeasure (joinAlongList T12 R shifts) +
              discCondH sharpnessMeasure (joinAlongList T12 QK shifts)
                (joinAlongList T12 R shifts) := by
          have hnn := discCondH_nonneg sharpnessMeasure (joinAlongList T12 R shifts)
            (joinAlongList T12 QK shifts)
          unfold discCondH at hnn ⊢
          rw [shannonEntropy_join_comm sharpnessMeasure (joinAlongList T12 R shifts)] at hnn
          linarith
        have hmδ : (m : ℝ) * δ ≤
            shannonEntropy sharpnessMeasure (joinAlongList T12 R (folnerBoxZr 1 L).toList) := by
          dsimp [δ]; linarith
        have hfol_card : (folnerBoxZr 1 L).card = L := by
          unfold folnerBoxZr
          rw [Fintype.card_piFinset, Fin.prod_univ_one]
          simp [Int.card_Ico]
        have hfol_pos : (0 : ℝ) < ((folnerBoxZr 1 L).card : ℝ) := by
          rw [hfol_card]; exact_mod_cast (lt_of_lt_of_le (by omega : 0 < W) hLW)
        have h2W_pos : (0 : ℝ) < 2 * (W : ℝ) := by positivity
        have hcast : ((folnerBoxZr 1 L).card : ℝ) ≤ 2 * (W : ℝ) * (m : ℝ) := by
          rw [hfol_card]; exact_mod_cast hm_bound
        rw [div_le_iff₀ h2W_pos]
        calc δ = (m : ℝ)⁻¹ * ((m : ℝ) * δ) := by
              rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
          _ ≤ (m : ℝ)⁻¹ * shannonEntropy sharpnessMeasure
                (joinAlongList T12 R (folnerBoxZr 1 L).toList) :=
              mul_le_mul_of_nonneg_left hmδ (by positivity)
          _ ≤ (2 * (W : ℝ) * ((folnerBoxZr 1 L).card : ℝ)⁻¹) *
                shannonEntropy sharpnessMeasure
                  (joinAlongList T12 R (folnerBoxZr 1 L).toList) := by
              have hSH_nn : 0 ≤ shannonEntropy sharpnessMeasure
                  (joinAlongList T12 R (folnerBoxZr 1 L).toList) := by
                unfold shannonEntropy
                refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
                have hle : sharpnessMeasure ((joinAlongList T12 R (folnerBoxZr 1 L).toList).parts i) ≤ 1 := by
                  simpa [measure_univ] using
                    measure_mono (μ := sharpnessMeasure) (Set.subset_univ _)
                exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
              refine mul_le_mul_of_nonneg_right ?_ hSH_nn
              rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hm_pos)]
              have : 1 = ((folnerBoxZr 1 L).card : ℝ) * ((folnerBoxZr 1 L).card : ℝ)⁻¹ :=
                (mul_inv_cancel₀ hfol_pos.ne').symm
              rw [this]
              nlinarith [inv_pos.mpr hfol_pos]
          _ = ((folnerBoxZr 1 L).card : ℝ)⁻¹ *
                shannonEntropy sharpnessMeasure
                  (joinAlongList T12 R (folnerBoxZr 1 L).toList) * (2 * (W : ℝ)) := by ring
      -- Contradiction with dynEntropyZr T12 R = 0
      have hliminf_ge : δ / (2 * (W : ℝ)) ≤ dynEntropyZr T12 R := by
        unfold dynEntropyZr
        refine Filter.le_liminf_of_le ?_ ?_
        · refine Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := shannonEntropy sharpnessMeasure R) ?_
          filter_upwards [eventually_ge_atTop 1] with N hN1
          have hfol_card : (folnerBoxZr 1 N).card = N := by
            unfold folnerBoxZr
            rw [Fintype.card_piFinset, Fin.prod_univ_one]
            simp [Int.card_Ico]
          have hcard_pos : (0 : ℝ) < ((folnerBoxZr 1 N).card : ℝ) := by
            rw [hfol_card]; exact_mod_cast (by omega : 0 < N)
          have hsub : shannonEntropy sharpnessMeasure (joinAlongList T12 R (folnerBoxZr 1 N).toList) ≤
              ((folnerBoxZr 1 N).card : ℝ) * shannonEntropy sharpnessMeasure R := by
            have hlen : (folnerBoxZr 1 N).toList.length = (folnerBoxZr 1 N).card := Finset.length_toList _
            have htriv_list : ∀ L : List (Fin 1 → ℤ),
                shannonEntropy sharpnessMeasure (joinAlongList T12 R L) ≤
                  (L.length : ℝ) * shannonEntropy sharpnessMeasure R := by
              intro L
              induction L with
              | nil =>
                simp only [List.length_nil, Nat.cast_zero, zero_mul, joinAlongList]
                unfold shannonEntropy MeasPartition.trivial; simp
              | cons a l ih =>
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, joinAlongList]
                have hjoin_le := discCondH_le_shannonEntropy sharpnessMeasure
                  (R.comap (T12.mp a).measurable) (joinAlongList T12 R l)
                unfold discCondH at hjoin_le
                rw [shannonEntropy_comap (T12.mp a) R] at hjoin_le
                linarith
            simpa only [hlen] using htriv_list (folnerBoxZr 1 N).toList
          calc ((folnerBoxZr 1 N).card : ℝ)⁻¹ *
                shannonEntropy sharpnessMeasure (joinAlongList T12 R (folnerBoxZr 1 N).toList)
              ≤ ((folnerBoxZr 1 N).card : ℝ)⁻¹ *
                  (((folnerBoxZr 1 N).card : ℝ) * shannonEntropy sharpnessMeasure R) :=
                mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hcard_pos.le)
            _ = shannonEntropy sharpnessMeasure R := inv_mul_cancel_left₀ hcard_pos.ne' _
        · filter_upwards [eventually_ge_atTop W] with L hLW
          exact hbound L hLW
      rw [hR0] at hliminf_ge
      have hpos : 0 < δ / (2 * (W : ℝ)) := div_pos hδ_pos (by positivity)
      linarith
    -- Step 2: Every atom R.parts j is independent of every cylinder in SharpnessSpace, hence of itself
    intro j
    let E := R.parts j
    have hE_m : MeasurableSet E := R.meas j
    -- Every product of finite cylinders on SharpnessSpace is a disjoint union of atoms of sharpCoordPart IK
    have hindep_rect : ∀ (F₁ F₂ : Finset ℤ) (t₁ t₂ : ℤ → Set Bool),
        sharpnessMeasure (E ∩ (Set.pi (F₁ : Set ℤ) t₁ ×ˢ Set.pi (F₂ : Set ℤ) t₂)) =
          sharpnessMeasure E * sharpnessMeasure (Set.pi (F₁ : Set ℤ) t₁ ×ˢ Set.pi (F₂ : Set ℤ) t₂) := by
      intro F₁ F₂ t₁ t₂
      let K : ℕ := (F₁ ∪ F₂).sup (fun z => z.natAbs)
      let IK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
      let QK := sharpCoordPart IK
      let C := Set.pi (F₁ : Set ℤ) t₁ ×ˢ Set.pi (F₂ : Set ℤ) t₂
      have hF₁_sub : ∀ z ∈ F₁, z ∈ IK := fun z hz => by
        have hle : z.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_left F₂ hz)
        rw [Finset.mem_Icc]; omega
      have hF₂_sub : ∀ z ∈ F₂, z ∈ IK := fun z hz => by
        have hle : z.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) (Finset.mem_union_right F₁ hz)
        rw [Finset.mem_Icc]; omega
      -- C is a union of atoms of QK
      let idxC : Finset (Fin QK.n) := Finset.univ.filter fun i => (QK.parts i ∩ C).Nonempty
      have hC_sub_or_disj : ∀ i : Fin QK.n, (QK.parts i ∩ C).Nonempty → QK.parts i ⊆ C := by
        rintro i ⟨x₀, hx₀Q, hx₀C⟩ x hxQ
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · have heq : x.1 z = x₀.1 z :=
            congr_arg Prod.fst ((hxQ ⟨z, hF₁_sub z hz⟩).trans (hx₀Q ⟨z, hF₁_sub z hz⟩).symm)
          rw [heq]; exact hx₀C.1 z hz
        · have heq : x.2 z = x₀.2 z :=
            congr_arg Prod.snd ((hxQ ⟨z, hF₂_sub z hz⟩).trans (hx₀Q ⟨z, hF₂_sub z hz⟩).symm)
          rw [heq]; exact hx₀C.2 z hz
      have hC_eq : C = ⋃ i ∈ idxC, QK.parts i := by
        ext x
        simp only [Set.mem_iUnion, idxC, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxC
          have hx_u : x ∈ ⋃ i, QK.parts i := by rw [QK.cover]; trivial
          rcases Set.mem_iUnion.mp hx_u with ⟨i, hi⟩
          exact ⟨i, ⟨x, hi, hxC⟩, hi⟩
        · rintro ⟨i, hne, hi⟩
          exact hC_sub_or_disj i hne hi
      change sharpnessMeasure (E ∩ C) = sharpnessMeasure E * sharpnessMeasure C
      rw [hC_eq, Set.inter_iUnion₂,
        measure_biUnion_finset (fun i₁ _ i₂ _ hne =>
          (QK.disj hne).mono Set.inter_subset_right Set.inter_subset_right)
          (fun i _ => hE_m.inter (QK.meas i)),
        measure_biUnion_finset (fun i₁ _ i₂ _ hne => QK.disj hne) (fun i _ => QK.meas i),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Set.inter_comm E (QK.parts i), hR_indep_K K i j, mul_comm]
    -- Extend from cylinder rectangles to all measurable sets in SharpnessSpace
    let rectCyl : Set (Set SharpnessSpace) :=
      {S | ∃ (F₁ F₂ : Finset ℤ) (t₁ t₂ : ℤ → Set Bool),
        S = Set.pi (F₁ : Set ℤ) t₁ ×ˢ Set.pi (F₂ : Set ℤ) t₂}
    have hpi : IsPiSystem rectCyl := by
      rintro _ ⟨F₁, F₂, t₁, t₂, rfl⟩ _ ⟨G₁, G₂, u₁, u₂, rfl⟩ _
      refine ⟨F₁ ∪ G₁, F₂ ∪ G₂,
        fun i => (if i ∈ F₁ then t₁ i else Set.univ) ∩ (if i ∈ G₁ then u₁ i else Set.univ),
        fun i => (if i ∈ F₂ then t₂ i else Set.univ) ∩ (if i ∈ G₂ then u₂ i else Set.univ), ?_⟩
      ext ⟨x₁, x₂⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        refine ⟨fun i _ => ⟨?_, ?_⟩, fun i _ => ⟨?_, ?_⟩⟩ <;>
          split_ifs with hi <;> [exact h1 i hi; trivial; exact h3 i hi; trivial;
                                 exact h2 i hi; trivial; exact h4 i hi; trivial]
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun i hi => by have := (h1 i (Or.inl hi)).1; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this,
                 fun i hi => by have := (h2 i (Or.inl hi)).1; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this⟩,
                ⟨fun i hi => by have := (h1 i (Or.inr hi)).2; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this,
                 fun i hi => by have := (h2 i (Or.inr hi)).2; rwa [ite_eq_left_iff.mpr (fun h => absurd hi h)] at this⟩⟩
    have hgen : (inferInstance : MeasurableSpace SharpnessSpace) =
        MeasurableSpace.generateFrom rectCyl := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · change (⨆ j : ℤ, (inferInstance : MeasurableSpace Bool).comap
              (fun y : BernoulliSeq => y j)).comap Prod.fst ≤ _
          rw [MeasurableSpace.comap_iSup]
          refine iSup_le fun j => ?_
          rw [MeasurableSpace.comap_comp]
          rintro _ ⟨s, _, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨{j}, ∅, fun _ => s, fun _ => Set.univ, by ext ⟨x₁, x₂⟩; simp⟩
        · change (⨆ j : ℤ, (inferInstance : MeasurableSpace Bool).comap
              (fun y : BernoulliSeq => y j)).comap Prod.snd ≤ _
          rw [MeasurableSpace.comap_iSup]
          refine iSup_le fun j => ?_
          rw [MeasurableSpace.comap_comp]
          rintro _ ⟨s, _, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨∅, {j}, fun _ => Set.univ, fun _ => s, by ext ⟨x₁, x₂⟩; simp⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨F₁, F₂, t₁, t₂, rfl⟩
        exact (MeasurableSet.pi F₁.countable_toSet fun _ _ => MeasurableSet.of_discrete).prod
          (MeasurableSet.pi F₂.countable_toSet fun _ _ => MeasurableSet.of_discrete)
    have hindep_all : ∀ B : Set SharpnessSpace, MeasurableSet B →
        sharpnessMeasure (E ∩ B) = sharpnessMeasure E * sharpnessMeasure B := by
      refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_
      · simp
      · rintro _ ⟨F₁, F₂, t₁, t₂, rfl⟩; exact hindep_rect F₁ F₂ t₁ t₂
      · intro B hB ih
        have hdisj : Disjoint (E ∩ B) (E ∩ Bᶜ) :=
          Disjoint.mono Set.inter_subset_right Set.inter_subset_right disjoint_compl_right
        have hadd : sharpnessMeasure (E ∩ B) + sharpnessMeasure (E ∩ Bᶜ) = sharpnessMeasure E := by
          rw [← measure_union hdisj (hE_m.inter hB.compl), ← Set.inter_union_distrib_left,
            Set.union_compl_self, Set.inter_univ]
        have hadd2 : sharpnessMeasure E * sharpnessMeasure B +
            sharpnessMeasure E * sharpnessMeasure Bᶜ = sharpnessMeasure E := by
          rw [← mul_add, ← measure_union disjoint_compl_right hB.compl, Set.union_compl_self,
            measure_univ, mul_one]
        rw [ih] at hadd
        have hne : sharpnessMeasure E * sharpnessMeasure B ≠ ⊤ :=
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
        exact (ENNReal.add_right_inj hne).mp (hadd.trans hadd2.symm)
      · intro f hdisj hf ih
        have hdisj' : Pairwise (Function.onFun Disjoint fun n => E ∩ f n) :=
          fun i j hij => Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hdisj hij)
        rw [Set.inter_iUnion, measure_iUnion hdisj' (fun n => hE_m.inter (hf n)),
          measure_iUnion hdisj hf, ← ENNReal.tsum_mul_left]
        exact tsum_congr ih
    have hsq : sharpnessMeasure E = sharpnessMeasure E * sharpnessMeasure E := by
      simpa [Set.inter_self] using hindep_all E hE_m
    have hfin : sharpnessMeasure E ≠ ⊤ := measure_ne_top _ _
    have hr : (sharpnessMeasure E).toReal =
        (sharpnessMeasure E).toReal * (sharpnessMeasure E).toReal := by
      have := congr_arg ENNReal.toReal hsq
      simpa [ENNReal.toReal_mul] using this
    have h01 : (sharpnessMeasure E).toReal = 0 ∨ (sharpnessMeasure E).toReal = 1 := by
      have hfac : (sharpnessMeasure E).toReal * ((sharpnessMeasure E).toReal - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · left; exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
    · right; rw [← ENNReal.ofReal_toReal hfin, h1]; simp
  -- Step 3: zeroOneSigma contains every R.sigma with dynEntropyZr T12 R = 0
  have hle : pinskerZr T12 ≤ zeroOneSigma := by
    refine iSup₂_le fun R hR0 => ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨R.meas j, hR_01 R hR0 j⟩
  exact fun s hs => (hle s hs).2

/-- Theorem 6(a): Failure when polynomial `l`-transversality fails at a single index `m = 2`. -/
theorem theorem_6_a_sharp_transversality (p : Polynomial ℤ) (hp : 1 ≤ p.natDegree) :
    let P : Fin 3 → PolyVec 2 := fun m c =>
      match m.val, c.val with
      | 0, 0 => p | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => p
      | 2, 0 => p | 2, 1 => p
      | _, _ => 0
    let f : Fin 3 → SharpnessSpace → ℂ := fun m x =>
      match m.val with
      | 0 => bernoulliCoordSign 0 x.1
      | 1 => bernoulliCoordSign 0 x.2
      | _ => bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2
    let T12 : ZrAction 1 SharpnessSpace sharpnessMeasure :=
      sharpnessZrAction.pullbackZr ![![1, 1]]
    -- Violates (6) ONLY at the single index m = 1 (2 in 1-indexed TeX)
    (compHom sharpnessPhi (P 2)).natDegree = degPolyVec (P 2) ∧
    (compHom sharpnessPhi (P 2 - P 0)).natDegree = degPolyVec (P 2 - P 0) ∧
    compHom sharpnessPhi (P 2 - P 1) = 0 ∧
    sharpnessFiltration.top = (inferInstance : MeasurableSpace SharpnessSpace) ∧
    nullComplete sharpnessMeasure sharpnessFiltration.tail =
      nullComplete sharpnessMeasure ((inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst) ∧
    (∀ s : Set SharpnessSpace, MeasurableSet[pinskerZr T12] s →
      sharpnessMeasure s = 0 ∨ sharpnessMeasure s = 1) ∧
    (sharpnessMeasure[f 2 | sharpnessFiltration.tail] =ᵐ[sharpnessMeasure] 0) ∧
    (sharpnessMeasure[f 2 | pinskerZr T12] =ᵐ[sharpnessMeasure] 0) ∧
    (∀ x : SharpnessSpace, ∀ n : ℤ, polyProd sharpnessShift P f x n = 1) := by
  let _ := hp
  intro P f T12
  have hphi0 : sharpnessPhi (Pi.single 0 1) = 0 := rfl
  have hphi1 : sharpnessPhi (Pi.single 1 1) = 1 := rfl
  have hpinsk_01 := pinsker_T12_zero_or_one
  have hce_tail : sharpnessMeasure[f 2 | sharpnessFiltration.tail] =ᵐ[sharpnessMeasure] 0 :=
    condExp_prodSign_eq_zero_of_le_Fneg1 ⟨sharpnessFiltration.tail⟩ (iInf_le sharpnessFiltration.F (-1))
  refine ⟨?_, ?_, ?_, ?_, ?_, hpinsk_01, hce_tail, ?_, ?_⟩
  · -- (compHom sharpnessPhi (P 2)).natDegree = degPolyVec (P 2)
    have hc : compHom sharpnessPhi (P 2) = p := by
      unfold compHom; rw [Fin.sum_univ_two, hphi0, hphi1]; simp [P]
    have hd : degPolyVec (P 2) = p.natDegree := by
      unfold degPolyVec
      apply le_antisymm
      · exact Finset.sup_le fun c _ => by fin_cases c <;> simp [P]
      · exact Finset.le_sup (f := fun c : Fin 2 => (P 2 c).natDegree) (Finset.mem_univ 1)
    rw [hc, hd]
  · -- (compHom sharpnessPhi (P 2 - P 0)).natDegree = degPolyVec (P 2 - P 0)
    have hP0 : (P 2 - P 0) 0 = 0 := by change P 2 0 - P 0 0 = 0; simp [P]
    have hP1 : (P 2 - P 0) 1 = p := by change P 2 1 - P 0 1 = p; simp [P]
    have hc : compHom sharpnessPhi (P 2 - P 0) = p := by
      unfold compHom; rw [Fin.sum_univ_two, hphi0, hphi1, hP1]; simp
    have hd : degPolyVec (P 2 - P 0) = p.natDegree := by
      unfold degPolyVec
      apply le_antisymm
      · exact Finset.sup_le fun c _ => by fin_cases c <;> simp [hP0, hP1]
      · simpa [hP1] using Finset.le_sup (f := fun c : Fin 2 => ((P 2 - P 0) c).natDegree) (Finset.mem_univ 1)
    rw [hc, hd]
  · -- compHom sharpnessPhi (P 2 - P 1) = 0
    unfold compHom
    rw [Fin.sum_univ_two, hphi0, hphi1]
    have hP : (P 2 - P 1) 1 = 0 := by
      change P 2 1 - P 1 1 = 0
      dsimp [P]
      exact sub_self p
    rw [hP]
    simp
  · -- sharpnessFiltration.top = inferInstance
    apply le_antisymm
    · exact iSup_le sharpnessFiltration.le_ambient
    · change (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ⊔
          (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.snd ≤ sharpnessFiltration.top
      refine sup_le ?_ ?_
      · exact le_sup_left.trans (le_iSup sharpnessFiltration.F 0)
      · change (⨆ j : ℤ, (inferInstance : MeasurableSpace Bool).comap
            (fun y : BernoulliSeq => y j)).comap Prod.snd ≤ sharpnessFiltration.top
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun j => ?_
        rw [MeasurableSpace.comap_comp]
        have hj : (inferInstance : MeasurableSpace Bool).comap (fun x : SharpnessSpace => x.2 j) ≤
            sharpnessFiltration.F j :=
          le_sup_of_le_right (le_iSup₂_of_le j le_rfl le_rfl)
        exact hj.trans (le_iSup sharpnessFiltration.F j)
  · -- nullComplete sharpnessMeasure sharpnessFiltration.tail = nullComplete sharpnessMeasure mX1
    exact nullComplete_sharpnessFiltration_tail
  · -- sharpnessMeasure[f 2 | pinskerZr T12] =ᵐ 0
    have hm_le : pinskerZr T12 ≤ (inferInstance : MeasurableSpace SharpnessSpace) :=
      iSup₂_le fun R _ => MeasurableSpace.generateFrom_le fun _ ⟨j, hj⟩ => hj ▸ R.meas j
    have hsign_meas : Measurable (bernoulliCoordSign 0) :=
      (measurable_of_countable (fun b : Bool => if b then (1 : ℂ) else -1)).comp
        (measurable_pi_apply (0 : ℤ))
    have hf2_meas : Measurable (f 2) :=
      (hsign_meas.comp measurable_fst).mul (hsign_meas.comp measurable_snd)
    have hf2_int : Integrable (f 2) sharpnessMeasure := by
      refine Integrable.of_bound hf2_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
      change ‖bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2‖ ≤ 1
      rw [norm_mul]; unfold bernoulliCoordSign; cases x.1 0 <;> cases x.2 0 <;> simp
    have hint_univ : ∫ x, f 2 x ∂sharpnessMeasure = 0 := by
      have h1 := integral_condExp (μ := sharpnessMeasure) (f := f 2)
        ((iInf_le sharpnessFiltration.F 0).trans (sharpnessFiltration.le_ambient 0))
      rw [← h1]
      change ∫ x, sharpnessMeasure[f 2 | sharpnessFiltration.tail] x ∂sharpnessMeasure = 0
      rw [integral_congr_ae hce_tail]
      simp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hf2_int
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
      stronglyMeasurable_const.aestronglyMeasurable).symm
    simp only [integral_zero]
    rcases hpinsk_01 s hs with h0 | h1
    · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    · have hae : (s : Set SharpnessSpace) =ᵐ[sharpnessMeasure] Set.univ := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨by simp, ?_⟩
        rw [← Set.compl_eq_univ_sdiff, measure_compl (hm_le s hs) (measure_ne_top _ _),
          measure_univ, h1, tsub_self]
      rw [setIntegral_congr_set hae, setIntegral_univ, hint_univ]
  · -- polyProd sharpnessShift P f x n = 1
    have hsq : ∀ (k : ℤ) (y : BernoulliSeq),
        bernoulliCoordSign k y * bernoulliCoordSign k y = 1 := by
      intro k y
      unfold bernoulliCoordSign
      cases y k <;> norm_num
    intro x n
    unfold polyProd
    rw [Fin.prod_univ_three]
    have h0 : f 0 (sharpnessShift (evalPolyVec (P 0) n) x) =
        bernoulliCoordSign (p.eval n) x.1 := by
      simp [f, P, evalPolyVec, sharpnessShift, bernoulliCoordSign]
    have h1 : f 1 (sharpnessShift (evalPolyVec (P 1) n) x) =
        bernoulliCoordSign (p.eval n) x.2 := by
      simp [f, P, evalPolyVec, sharpnessShift, bernoulliCoordSign]
    have h2 : f 2 (sharpnessShift (evalPolyVec (P 2) n) x) =
        bernoulliCoordSign (p.eval n) x.1 * bernoulliCoordSign (p.eval n) x.2 := by
      simp [f, P, evalPolyVec, sharpnessShift, bernoulliCoordSign]
    rw [h0, h1, h2]
    calc bernoulliCoordSign (p.eval n) x.1 * bernoulliCoordSign (p.eval n) x.2 *
          (bernoulliCoordSign (p.eval n) x.1 * bernoulliCoordSign (p.eval n) x.2)
        = (bernoulliCoordSign (p.eval n) x.1 * bernoulliCoordSign (p.eval n) x.1) *
          (bernoulliCoordSign (p.eval n) x.2 * bernoulliCoordSign (p.eval n) x.2) := by ring
      _ = 1 * 1 := by rw [hsq, hsq]
      _ = 1 := mul_one 1

/-- Theorem 6(b): Failure of PET degree-preservation when `deg(φ ∘ P_l) < deg(P_l)`. -/
theorem theorem_6_b_sharp_deg_pres :
    let P : Fin 2 → PolyVec 2 := fun m c =>
      match m.val, c.val with
      | 0, 0 => Polynomial.X ^ 2 | 0, 1 => Polynomial.X
      | 1, 0 => Polynomial.X ^ 2 | 1, 1 => 0
      | _, _ => 0
    let f1 : SharpnessSpace → ℂ := fun x => bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2
    compHom sharpnessPhi (P 0) = Polynomial.X ∧
    compHom sharpnessPhi (P 0 - P 1) = Polynomial.X ∧
    (compHom sharpnessPhi (P 0)).natDegree < degPolyVec (P 0) ∧
    Measurable[sharpnessFiltration.F 0] f1 ∧
    (sharpnessMeasure[f1 | sharpnessFiltration.F (-1)] =ᵐ[sharpnessMeasure] 0) ∧
    (∀ h : ℤ,
      -- One PET step subtracting P_2(n) transforms P_1(n) and P_1(n+h) to Q_2(n) = (0, n)
      -- and Q_3(n) = (2hn + h^2, n + h), whose linear slope difference is R(h) = (2h, 0)
      let Q2 : PolyVec 2 := P 0 - P 1
      let Q3 : PolyVec 2 := (fun c => (P 0 c).comp (Polynomial.X + Polynomial.C h)) - P 1
      let R : Fin 2 → ℤ := fun c => (Q3 c).coeff 1 - (Q2 c).coeff 1
      R = ![2 * h, 0] ∧
      sharpnessPhi R = 0 ∧
      ∀ (u : ℤ),
        Measurable[sharpnessFiltration.tail] (boxProd sharpnessShift ![R] ![u] f1) ∧
        ∀ (x : SharpnessSpace),
          boxProd sharpnessShift ![R] ![u] f1 x =
            bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1) := by
  intro P f1
  have hcomp0 : compHom sharpnessPhi (P 0) = Polynomial.X := by
    unfold compHom
    rw [Fin.sum_univ_two]
    have h0 : sharpnessPhi (Pi.single 0 1) = 0 := rfl
    have h1 : sharpnessPhi (Pi.single 1 1) = 1 := rfl
    rw [h0, h1]
    simp [P]
  have hcomp01 : compHom sharpnessPhi (P 0 - P 1) = Polynomial.X := by
    unfold compHom
    rw [Fin.sum_univ_two]
    have h0 : sharpnessPhi (Pi.single 0 1) = 0 := rfl
    have h1 : sharpnessPhi (Pi.single 1 1) = 1 := rfl
    have hP1 : (P 0 - P 1) 1 = Polynomial.X := by
      change P 0 1 - P 1 1 = Polynomial.X
      simp [P]
    rw [h0, h1, hP1]
    simp
  have hdeg : (compHom sharpnessPhi (P 0)).natDegree < degPolyVec (P 0) := by
    rw [hcomp0, Polynomial.natDegree_X]
    have h2 : 2 ≤ degPolyVec (P 0) := by
      have hle : (P 0 0).natDegree ≤ degPolyVec (P 0) :=
        Finset.le_sup (f := fun c : Fin 2 => (P 0 c).natDegree) (Finset.mem_univ 0)
      have hP00 : (P 0 0).natDegree = 2 := by
        dsimp [P]
        simp
      omega
    omega
  have hf1_F0 : Measurable[sharpnessFiltration.F 0] f1 := by
    have hsign_m : ∀ j : ℤ, Measurable (bernoulliCoordSign j) := fun j =>
      (measurable_of_countable (fun b : Bool => if b then (1 : ℂ) else -1)).comp
        (measurable_pi_apply j)
    have h1 : Measurable[sharpnessFiltration.F 0] (fun x : SharpnessSpace => bernoulliCoordSign 0 x.1) :=
      ((hsign_m 0).comp (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
    have h2 : Measurable[sharpnessFiltration.F 0] (fun x : SharpnessSpace => bernoulliCoordSign 0 x.2) := by
      have hbool : Measurable[sharpnessFiltration.F 0] (fun x : SharpnessSpace => x.2 0) :=
        (Measurable.of_comap_le le_rfl).mono
          (le_sup_of_le_right (le_iSup₂_of_le (0 : ℤ) le_rfl le_rfl)) le_rfl
      exact (measurable_of_countable (fun b : Bool => if b then (1 : ℂ) else -1)).comp hbool
    exact h1.mul h2
  have hf1_mart : sharpnessMeasure[f1 | sharpnessFiltration.F (-1)] =ᵐ[sharpnessMeasure] 0 :=
    condExp_prodSign_eq_zero_of_le_Fneg1 ⟨sharpnessFiltration.F (-1)⟩ le_rfl
  refine ⟨hcomp0, hcomp01, hdeg, hf1_F0, hf1_mart, fun h => ?_⟩
  intro Q2 Q3 R
  have hR_eq : R = ![2 * h, 0] := by
    ext c
    fin_cases c
    · change (((Polynomial.X : Polynomial ℤ) ^ 2).comp (Polynomial.X + Polynomial.C h) -
          (Polynomial.X : Polynomial ℤ) ^ 2).coeff 1 -
          ((Polynomial.X : Polynomial ℤ) ^ 2 - (Polynomial.X : Polynomial ℤ) ^ 2).coeff 1 = 2 * h
      have hpoly : ((Polynomial.X : Polynomial ℤ) ^ 2).comp (Polynomial.X + Polynomial.C h) -
          (Polynomial.X : Polynomial ℤ) ^ 2 =
          Polynomial.C (2 * h) * Polynomial.X + Polynomial.C (h ^ 2) := by
        rw [Polynomial.pow_comp, Polynomial.X_comp]
        ring_nf
        simp
        ring
      rw [hpoly, sub_self, Polynomial.coeff_zero, sub_zero, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, add_zero]
    · change (((Polynomial.X : Polynomial ℤ)).comp (Polynomial.X + Polynomial.C h) - (0 : Polynomial ℤ)).coeff 1 -
          ((Polynomial.X : Polynomial ℤ) - (0 : Polynomial ℤ)).coeff 1 = 0
      rw [Polynomial.X_comp, sub_zero, sub_zero, Polynomial.coeff_add, Polynomial.coeff_X_one,
        Polynomial.coeff_C_succ, add_zero, sub_self]
  have hphiR : sharpnessPhi R = 0 := by rw [hR_eq]; rfl
  refine ⟨hR_eq, hphiR, fun u => ?_⟩
  have hbox_eq : ∀ x : SharpnessSpace,
      boxProd sharpnessShift ![R] ![u] f1 x =
        bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1 := by
    intro x
    have hsq : ∀ (k : ℤ) (y : BernoulliSeq),
        bernoulliCoordSign k y * bernoulliCoordSign k y = 1 := by
      intro k y; unfold bernoulliCoordSign; cases y k <;> norm_num
    have hconj : ∀ (k : ℤ) (y : BernoulliSeq),
        starRingEnd ℂ (bernoulliCoordSign k y) = bernoulliCoordSign k y := by
      intro k y; unfold bernoulliCoordSign; cases y k <;> simp
    have hbox1 : boxProd sharpnessShift ![R] ![u] f1 x =
        f1 x * starRingEnd ℂ (f1 (sharpnessShift (u • R) x)) := by
      unfold boxProd
      let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [Fintype.prod_equiv e1 _
        (fun b => conjPow (boolCard (e1.symm b))
          (f1 (sharpnessShift (∑ a : Fin 1, if (e1.symm b) a then ![u] a • ![R] a else 0) x)))
        (fun ε => by simp only [Equiv.symm_apply_apply])]
      rw [Fintype.prod_bool]
      have hT : boolCard (e1.symm true) = 1 := by decide
      have hF : boolCard (e1.symm false) = 0 := by decide
      simp only [hT, hF, conjPow, Fin.sum_univ_one, Matrix.cons_val_zero]
      have h1 : e1.symm true 0 = true := rfl
      have h0 : e1.symm false 0 = false := rfl
      rw [h1, h0]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hzero : sharpnessShift 0 x = x := sharpnessZrAction.act_zero x
      change starRingEnd ℂ (f1 (sharpnessShift (u • R) x)) * f1 (sharpnessShift 0 x) = _
      rw [hzero, mul_comm]
    rw [hbox1, hR_eq]
    have hshift1 : bernoulliCoordSign 0 (sharpnessShift (u • ![2 * h, 0]) x).1 =
        bernoulliCoordSign (2 * h * u) x.1 := by
      have hu : u * (2 * h) = 2 * h * u := by ring
      simp [bernoulliCoordSign, sharpnessShift, hu]
    have hshift2 : bernoulliCoordSign 0 (sharpnessShift (u • ![2 * h, 0]) x).2 =
        bernoulliCoordSign 0 x.2 := by
      unfold bernoulliCoordSign sharpnessShift
      simp
    dsimp only [f1]
    rw [map_mul, hshift1, hshift2, hconj, hconj]
    calc bernoulliCoordSign 0 x.1 * bernoulliCoordSign 0 x.2 *
          (bernoulliCoordSign (2 * h * u) x.1 * bernoulliCoordSign 0 x.2)
        = bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1 *
          (bernoulliCoordSign 0 x.2 * bernoulliCoordSign 0 x.2) := by ring
      _ = bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1 * 1 := by rw [hsq]
      _ = bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1 := mul_one _
  refine ⟨?_, hbox_eq⟩
  have hfun : boxProd sharpnessShift ![R] ![u] f1 =
      fun x : SharpnessSpace => bernoulliCoordSign 0 x.1 * bernoulliCoordSign (2 * h * u) x.1 :=
    funext hbox_eq
  rw [hfun]
  have hsign_m : ∀ j : ℤ, Measurable (bernoulliCoordSign j) := fun j =>
    (measurable_of_countable (fun b : Bool => if b then (1 : ℂ) else -1)).comp
      (measurable_pi_apply j)
  have hmX1_le_tail : (inferInstance : MeasurableSpace BernoulliSeq).comap Prod.fst ≤
      sharpnessFiltration.tail := le_iInf fun _ => le_sup_left
  exact (((hsign_m 0).mul (hsign_m (2 * h * u))).comp (Measurable.of_comap_le le_rfl)).mono
    hmX1_le_tail le_rfl

end PolyGowersPET
