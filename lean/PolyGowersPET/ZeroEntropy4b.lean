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
# Theorem 4(b): Krull intersection, principal algebraic `ℤ^d`-actions, and Ledrappier squares
-/

/-- Theorem 4(b), Algebraic core `(25)`: Krull's intersection identity `⋂_{m ≥ 1} u^m S = {0}`
in a Noetherian integral domain `S` with a nonzero non-unit `u ∈ S`. -/
theorem theorem_4_b_krull_intersection
    {S : Type*} [CommRing S] [IsNoetherianRing S] [IsDomain S]
    (u : S) (hu_ne : u ≠ 0) (hu_not_unit : ¬ IsUnit u) :
    ∀ x : S, (∀ m : ℕ, 1 ≤ m → u ^ m ∣ x) → x = 0 := by
  intro x hx
  by_contra hx_ne
  have hdvd : ∀ m : ℕ, ∃ y : S, x = u ^ (m + 1) * y :=
    fun m => hx (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  choose y hy using hdvd
  have hy_ne : ∀ m : ℕ, y m ≠ 0 := by
    intro m h0
    have := hy m
    rw [h0, mul_zero] at this
    exact hx_ne this
  have hy_step : ∀ m : ℕ, y m = u * y (m + 1) := by
    intro m
    have hpow_ne : u ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hu_ne
    apply mul_left_cancel₀ hpow_ne
    calc
      u ^ (m + 1) * y m = x := (hy m).symm
      _ = u ^ (m + 2) * y (m + 1) := hy (m + 1)
      _ = u ^ (m + 1) * (u * y (m + 1)) := by ring
  let I : ℕ →o Ideal S :=
    { toFun := fun m => Ideal.span ({y m} : Set S)
      monotone' := monotone_nat_of_le_succ fun m => by
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨u, by rw [hy_step m, mul_comm]⟩ }
  obtain ⟨m, hm⟩ := WellFoundedGT.monotone_chain_condition I
  have hmem : y (m + 1) ∈ Ideal.span ({y m} : Set S) := by
    have h1 : y (m + 1) ∈ I (m + 1) := Ideal.subset_span (Set.mem_singleton _)
    rwa [← hm (m + 1) (Nat.le_succ m)] at h1
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  have hcancel : y (m + 1) * 1 = y (m + 1) * (u * r) := by
    calc
      y (m + 1) * 1 = y (m + 1) := mul_one _
      _ = y m * r := hr
      _ = (u * y (m + 1)) * r := by rw [hy_step m]
      _ = y (m + 1) * (u * r) := by ring
  have hur : u * r = 1 := (mul_left_cancel₀ (hy_ne (m + 1)) hcancel).symm
  exact hu_not_unit (isUnit_iff_exists_inv.mpr ⟨r, hur⟩)

abbrev PrincipalAlgModule (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :=
  LaurentPoly K d ⧸ Ideal.span ({f} : Set (LaurentPoly K d))

abbrev PrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :=
  PrincipalAlgModule K d f →+ AddCircle (1 : ℝ)

instance instTopPrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    TopologicalSpace (PrincipalAlgDual K d f) :=
  TopologicalSpace.induced (fun χ a => χ a) Pi.topologicalSpace

instance instMeasPrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    MeasurableSpace (PrincipalAlgDual K d f) :=
  borel (PrincipalAlgDual K d f)

instance instBorelPrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    BorelSpace (PrincipalAlgDual K d f) := ⟨rfl⟩

instance instTopLedrappier : TopologicalSpace LedrappierSpace :=
  TopologicalSpace.induced Subtype.val Pi.topologicalSpace

instance instMeasLedrappier : MeasurableSpace LedrappierSpace :=
  borel LedrappierSpace

instance instBorelLedrappier : BorelSpace LedrappierSpace := ⟨rfl⟩

instance instAddCommGroupLedrappier : AddCommGroup LedrappierSpace :=
  let S : AddSubgroup ((Fin 2 → ℤ) → ZMod 2) :=
    { carrier := { x | ∀ v : Fin 2 → ℤ, x v + x (v + Pi.single 0 1) + x (v + Pi.single 1 1) = 0 }
      add_mem' := fun hx hy v => by
        simp only [Pi.add_apply]; linear_combination hx v + hy v
      zero_mem' := fun _ => by simp
      neg_mem' := fun hx v => by
        simp only [Pi.neg_apply]; linear_combination -(hx v) }
  S.toAddCommGroup

/-- Dual `ℤ^d`-action on `X_f = \widehat{R_d / (f)}` given by `(T^v χ)(a) = χ(u^v · a)`. -/
def principalAlgShift {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (v : Fin d → ℤ) (χ : PrincipalAlgDual K d f) : PrincipalAlgDual K d f where
  toFun a := χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

/-! ### Topological group, Haar measure, and Pontryagin filtration machinery on `PrincipalAlgDual` -/

section PrincipalAlgHaar

local instance instFactZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

lemma isClosedEmbedding_principalAlgDual_coe
    (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    Topology.IsClosedEmbedding
      (fun (χ : PrincipalAlgDual K d f) (a : PrincipalAlgModule K d f) => χ a) := by
  refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
  have hrange :
      Set.range (fun (χ : PrincipalAlgDual K d f) (a : PrincipalAlgModule K d f) => χ a) =
        {g : PrincipalAlgModule K d f → AddCircle (1 : ℝ) | g 0 = 0} ∩
        ⋂ (a : PrincipalAlgModule K d f) (b : PrincipalAlgModule K d f),
          {g | g (a + b) = g a + g b} := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨χ, rfl⟩
      exact ⟨χ.map_zero, fun a b => χ.map_add a b⟩
    · rintro ⟨h0, hadd⟩
      exact ⟨⟨⟨g, h0⟩, hadd⟩, rfl⟩
  rw [hrange]
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
  refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
  exact isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b))

instance instT2PrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    T2Space (PrincipalAlgDual K d f) :=
  (isClosedEmbedding_principalAlgDual_coe K d f).isEmbedding.t2Space

instance instCompactPrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    CompactSpace (PrincipalAlgDual K d f) :=
  (isClosedEmbedding_principalAlgDual_coe K d f).compactSpace

instance instTopAddGroupPrincipalAlgDual (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    IsTopologicalAddGroup (PrincipalAlgDual K d f) :=
  have hind : Topology.IsInducing
      (fun (χ : PrincipalAlgDual K d f) (a : PrincipalAlgModule K d f) => χ a) := ⟨rfl⟩
  { continuous_add := by
      rw [hind.continuous_iff]
      refine continuous_pi fun a => ?_
      change Continuous (fun p : PrincipalAlgDual K d f × PrincipalAlgDual K d f => p.1 a + p.2 a)
      have hca : ∀ b : PrincipalAlgModule K d f,
          Continuous (fun χ : PrincipalAlgDual K d f => χ b) :=
        fun b => (continuous_apply b).comp hind.continuous
      exact ((hca a).comp continuous_fst).add ((hca a).comp continuous_snd)
    continuous_neg := by
      rw [hind.continuous_iff]
      refine continuous_pi fun a => ?_
      change Continuous (fun χ : PrincipalAlgDual K d f => -(χ a))
      exact ((continuous_apply a).comp hind.continuous).neg }

lemma countable_principalAlgModule (K : Type*) [CommRing K] [Countable K]
    (d : ℕ) (f : LaurentPoly K d) :
    Countable (PrincipalAlgModule K d f) :=
  (Ideal.Quotient.mk_surjective (I := Ideal.span ({f} : Set (LaurentPoly K d)))).countable

lemma secondCountable_addCircle_one : SecondCountableTopology (AddCircle (1 : ℝ)) := by
  exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology

instance instSecondCountablePrincipalAlgDual
    (K : Type*) [CommRing K] [Countable K] (d : ℕ) (f : LaurentPoly K d) :
    SecondCountableTopology (PrincipalAlgDual K d f) := by
  have : Countable (PrincipalAlgModule K d f) := countable_principalAlgModule K d f
  have : SecondCountableTopology (AddCircle (1 : ℝ)) := secondCountable_addCircle_one
  exact (isClosedEmbedding_principalAlgDual_coe K d f).isEmbedding.secondCountableTopology

/-- Normalized probability Haar measure on the compact Pontryagin dual `PrincipalAlgDual K d f`. -/
def principalAlgHaar (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    Measure (PrincipalAlgDual K d f) :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (PrincipalAlgDual K d f))

instance instIsAddHaarPrincipalAlgHaar (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    (principalAlgHaar K d f).IsAddHaarMeasure := by
  dsimp [principalAlgHaar]
  infer_instance

instance instIsProbPrincipalAlgHaar (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    IsProbabilityMeasure (principalAlgHaar K d f) := by
  constructor
  have h1 : principalAlgHaar K d f
      ((⊤ : TopologicalSpace.PositiveCompacts (PrincipalAlgDual K d f)) :
        Set (PrincipalAlgDual K d f)) = 1 :=
    Measure.addHaarMeasure_self
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h1

instance instRegularPrincipalAlgHaar (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    (principalAlgHaar K d f).Regular := by
  dsimp [principalAlgHaar]
  infer_instance

lemma continuous_principalAlgShift {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (v : Fin d → ℤ) :
    Continuous (principalAlgShift (K := K) (d := d) (f := f) v) := by
  have hind : Topology.IsInducing
      (fun (χ : PrincipalAlgDual K d f) (a : PrincipalAlgModule K d f) => χ a) := ⟨rfl⟩
  rw [hind.continuous_iff]
  refine continuous_pi fun a => ?_
  change Continuous (fun χ : PrincipalAlgDual K d f =>
    χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a))
  exact (continuous_apply _).comp hind.continuous

lemma principalAlgShift_zero {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (χ : PrincipalAlgDual K d f) :
    principalAlgShift 0 χ = χ := by
  ext a
  change χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 (1 : K)) * a) = χ a
  have h1 : (AddMonoidAlgebra.single (0 : Fin d → ℤ) (1 : K)) = 1 := rfl
  rw [h1, map_one, one_mul]

lemma principalAlgShift_add {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (v w : Fin d → ℤ) (χ : PrincipalAlgDual K d f) :
    principalAlgShift (v + w) χ = principalAlgShift v (principalAlgShift w χ) := by
  ext a
  change χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single (v + w) (1 : K)) * a) =
    χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single w (1 : K)) *
      (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a))
  have hmul :
      (AddMonoidAlgebra.single (v + w) (1 : K) : LaurentPoly K d) =
        AddMonoidAlgebra.single w (1 : K) * AddMonoidAlgebra.single v (1 : K) := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]
  congr 1
  rw [hmul, map_mul, mul_assoc]

/-- `principalAlgShift v` as an additive group homomorphism on `PrincipalAlgDual K d f`. -/
def principalAlgShiftHom {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (v : Fin d → ℤ) : PrincipalAlgDual K d f →+ PrincipalAlgDual K d f where
  toFun := principalAlgShift v
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl

lemma principalAlgShift_surjective {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (v : Fin d → ℤ) :
    Function.Surjective (principalAlgShift (K := K) (d := d) (f := f) v) := by
  intro χ
  refine ⟨principalAlgShift (-v) χ, ?_⟩
  rw [← principalAlgShift_add, add_neg_cancel, principalAlgShift_zero]

/-- The measure-preserving `ℤ^d`-action on `(PrincipalAlgDual K d f, principalAlgHaar K d f)`. -/
def principalAlgZrAction (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    ZrAction d (PrincipalAlgDual K d f) (principalAlgHaar K d f) where
  act := principalAlgShift
  act_zero := principalAlgShift_zero
  act_add := principalAlgShift_add
  mp v := by
    change MeasurePreserving (principalAlgShiftHom (K := K) (d := d) (f := f) v)
      (principalAlgHaar K d f) (principalAlgHaar K d f)
    exact (principalAlgShiftHom (K := K) (d := d) (f := f) v).measurePreserving
      (continuous_principalAlgShift v) (principalAlgShift_surjective v) rfl

/-- Natural injective homomorphism `AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ)`. -/
def ratAddCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom)
    (by
      intro q hq
      rw [AddSubgroup.mem_zmultiples_iff] at hq
      rcases hq with ⟨n, rfl⟩
      rw [zsmul_one, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
      change (↑(((n : ℚ) : ℝ)) : AddCircle (1 : ℝ)) = 0
      rw [Rat.cast_intCast, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩)

lemma ratAddCircleToReal_injective : Function.Injective ratAddCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    change (↑(q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
    rw [AddCircle.coe_eq_zero_iff] at hx
    rcases hx with ⟨n, hn⟩
    rw [zsmul_one] at hn
    have hqn : q = (n : ℚ) := by exact_mod_cast hn.symm
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp [hqn]⟩

/-- Character separation from an additive subgroup: if `a ∉ N`, some character into
`AddCircle (1 : ℝ)` vanishes on `N` and is nonzero at `a`. -/
lemma exists_addCircle_char_vanishing_ne_zero
    {M : Type*} [AddCommGroup M] (N : AddSubgroup M) {a : M} (ha : a ∉ N) :
    ∃ ψ : M →+ AddCircle (1 : ℝ), (∀ b ∈ N, ψ b = 0) ∧ ψ a ≠ 0 := by
  have hqa : (QuotientAddGroup.mk a : M ⧸ N) ≠ 0 := by
    intro h0
    exact ha ((QuotientAddGroup.eq_zero_iff a).mp h0)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hqa
  let c_hom : (M ⧸ N) →+ AddCircle (1 : ℚ) := c
  let ψ : M →+ AddCircle (1 : ℝ) :=
    ratAddCircleToReal.comp (c_hom.comp (QuotientAddGroup.mk' N))
  refine ⟨ψ, ?_, ?_⟩
  · intro b hb
    change ratAddCircleToReal (c_hom (QuotientAddGroup.mk b)) = 0
    have hb0 : (QuotientAddGroup.mk b : M ⧸ N) = 0 := (QuotientAddGroup.eq_zero_iff b).mpr hb
    rw [hb0, map_zero, map_zero]
  · change ratAddCircleToReal (c_hom (QuotientAddGroup.mk a)) ≠ 0
    intro h0
    exact hc (ratAddCircleToReal_injective (by rwa [map_zero]))

/-- Evaluation character `χ ↦ exp(2π i χ(a))` as a continuous map `C(PrincipalAlgDual K d f, ℂ)`. -/
def dualCharCont {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (a : PrincipalAlgModule K d f) : C(PrincipalAlgDual K d f, ℂ) where
  toFun χ := (AddCircle.toCircle (χ a) : ℂ)
  continuous_toFun := by
    have hind : Topology.IsInducing
        (fun (χ : PrincipalAlgDual K d f) (b : PrincipalAlgModule K d f) => χ b) := ⟨rfl⟩
    exact continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp
      ((continuous_apply a).comp hind.continuous))

lemma dualCharCont_zero {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d} :
    dualCharCont (K := K) (d := d) (f := f) 0 = 1 := by
  ext χ
  simp [dualCharCont]

lemma dualCharCont_add {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (a b : PrincipalAlgModule K d f) :
    dualCharCont (K := K) (d := d) (f := f) (a + b) = dualCharCont a * dualCharCont b := by
  ext χ
  simp [dualCharCont, map_add, AddCircle.toCircle_add]

lemma dualCharCont_neg {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (a : PrincipalAlgModule K d f) :
    dualCharCont (K := K) (d := d) (f := f) (-a) = star (dualCharCont a) := by
  ext χ
  change (AddCircle.toCircle (χ (-a)) : ℂ) = star (AddCircle.toCircle (χ a) : ℂ)
  rw [map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  rfl

lemma dualCharCont_apply_add {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (a : PrincipalAlgModule K d f) (χ ψ : PrincipalAlgDual K d f) :
    dualCharCont a (χ + ψ) = dualCharCont a χ * dualCharCont a ψ := by
  change (AddCircle.toCircle (χ a + ψ a) : ℂ) = _
  rw [AddCircle.toCircle_add]
  rfl

/-- The `StarSubalgebra` of `C(PrincipalAlgDual K d f, ℂ)` spanned linearly by `dualCharCont a`. -/
def dualCharStarSubalgebra (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    StarSubalgebra ℂ C(PrincipalAlgDual K d f, ℂ) :=
  let S : Submodule ℂ C(PrincipalAlgDual K d f, ℂ) :=
    Submodule.span ℂ (Set.range (dualCharCont (K := K) (d := d) (f := f)))
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩
        rw [← dualCharCont_add]
        exact Submodule.subset_span ⟨a + b, rfl⟩
      · simp [S]
      · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact S.smul_mem c hu
    · intro y _; simp [S]
    · intro u v _ _ hu hv y hy; rw [add_mul]; exact S.add_mem (hu y hy) (hv y hy)
    · intro c u _ hu y hy; rw [smul_mul_assoc]; exact S.smul_mem c (hu y hy)
  have hone : (1 : C(PrincipalAlgDual K d f, ℂ)) ∈ S := by
    rw [← dualCharCont_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  { carrier := S
    add_mem' := S.add_mem
    zero_mem' := S.zero_mem
    mul_mem' := fun hx hy => hmul _ hx _ hy
    one_mem' := hone
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.smul_mem c hone
    star_mem' := fun {x} hx => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, rfl⟩
        rw [← dualCharCont_neg]
        exact Submodule.subset_span ⟨-a, rfl⟩
      · simp [S]
      · intro u v _ _ hu hv; rw [star_add]; exact S.add_mem hu hv
      · intro c u _ hu; rw [star_smul]; exact S.smul_mem (star c) hu }

lemma dualCharStarSubalgebra_topologicalClosure
    (K : Type*) [CommRing K] (d : ℕ) (f : LaurentPoly K d) :
    (dualCharStarSubalgebra K d f).topologicalClosure = ⊤ := by
  apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro χ₁ χ₂ hne
  have hex : ∃ a : PrincipalAlgModule K d f, χ₁ a ≠ χ₂ a := by
    by_contra hall
    push Not at hall
    exact hne (DFunLike.ext _ _ hall)
  rcases hex with ⟨a, ha⟩
  refine ⟨dualCharCont a, ⟨dualCharCont a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩, ?_⟩
  intro heq
  have hcirc : AddCircle.toCircle (χ₁ a) = AddCircle.toCircle (χ₂ a) :=
    Subtype.val_injective heq
  exact ha (AddCircle.injective_toCircle one_ne_zero hcirc)

/-- Sub-`σ`-algebra on `PrincipalAlgDual K d f` generated by evaluations at elements of `N`. -/
def subgroupEvalSigma {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (N : AddSubgroup (PrincipalAlgModule K d f)) :
    MeasurableSpace (PrincipalAlgDual K d f) :=
  ⨆ (a : PrincipalAlgModule K d f) (_ : a ∈ N),
    (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))).comap
      (fun χ : PrincipalAlgDual K d f => χ a)

lemma subgroupEvalSigma_le_borel {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    (N : AddSubgroup (PrincipalAlgModule K d f)) :
    subgroupEvalSigma N ≤ instMeasPrincipalAlgDual K d f := by
  refine iSup₂_le fun a _ => ?_
  have hind : Topology.IsInducing
      (fun (χ : PrincipalAlgDual K d f) (b : PrincipalAlgModule K d f) => χ b) := ⟨rfl⟩
  exact (((continuous_apply a).comp hind.continuous).measurable).comap_le

lemma translate_preimage_eq_of_subgroupEvalSigma
    {K : Type*} [CommRing K] {d : ℕ} {f : LaurentPoly K d}
    {N : AddSubgroup (PrincipalAlgModule K d f)}
    {ψ : PrincipalAlgDual K d f} (hψ : ∀ b ∈ N, ψ b = 0)
    {t : Set (PrincipalAlgDual K d f)} (ht : MeasurableSet[subgroupEvalSigma N] t) :
    (fun χ => χ + ψ) ⁻¹' t = t := by
  let mInv : MeasurableSpace (PrincipalAlgDual K d f) :=
    { MeasurableSet' := fun s => (fun χ => χ + ψ) ⁻¹' s = s
      measurableSet_empty := rfl
      measurableSet_compl := fun s hs => by
        rw [Set.preimage_compl, hs]
      measurableSet_iUnion := fun g hg => by
        rw [Set.preimage_iUnion]
        exact Set.iUnion_congr hg }
  have hle : subgroupEvalSigma N ≤ mInv := by
    refine iSup₂_le fun a ha => ?_
    rintro _ ⟨u, _, rfl⟩
    change (fun χ : PrincipalAlgDual K d f => (χ + ψ) a) ⁻¹' u =
      (fun χ : PrincipalAlgDual K d f => χ a) ⁻¹' u
    congr 1
    ext χ
    change χ a + ψ a = χ a
    rw [hψ a ha, add_zero]
  exact hle t ht

lemma borel_eq_iSup_eval {K : Type*} [CommRing K] [Countable K] {d : ℕ} {f : LaurentPoly K d} :
    instMeasPrincipalAlgDual K d f =
      ⨆ (a : PrincipalAlgModule K d f),
        (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))).comap
          (fun χ : PrincipalAlgDual K d f => χ a) := by
  have : Countable (PrincipalAlgModule K d f) := countable_principalAlgModule K d f
  have : SecondCountableTopology (AddCircle (1 : ℝ)) := secondCountable_addCircle_one
  let coeFn := fun (χ : PrincipalAlgDual K d f) (a : PrincipalAlgModule K d f) => χ a
  have hpi_borel :
      (MeasurableSpace.pi : MeasurableSpace (PrincipalAlgModule K d f → AddCircle (1 : ℝ))) =
        borel (PrincipalAlgModule K d f → AddCircle (1 : ℝ)) :=
    BorelSpace.measurable_eq (α := PrincipalAlgModule K d f → AddCircle (1 : ℝ))
  have hind_borel :
      instMeasPrincipalAlgDual K d f =
        (borel (PrincipalAlgModule K d f → AddCircle (1 : ℝ))).comap coeFn := by
    change borel (PrincipalAlgDual K d f) = _
    rw [borel_comap]
  rw [hind_borel, ← hpi_borel]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- General Pontryagin subgroup-chain reduction on any commuting extension `π : Y → X_f`:
given an ascending `ℤ`-chain of additive subgroups `N_sub` of `R_d / (f)` covering `R_d / (f)`,
having trivial intersection `⋂_{m ≥ 1} N_sub (-m) = {0}`, and transforming covariantly under
multiplication by `u^v` with shift `-φ(v)`, the conclusion of Theorem 4(b) holds. -/
lemma principalAlg_chain_reduction
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {K : Type} [CommRing K] [Countable K]
    (f : LaurentPoly K d)
    (φ : (Fin d → ℤ) →+ ℤ)
    (N_sub : ℤ → AddSubgroup (PrincipalAlgModule K d f))
    (hN_mono : Monotone N_sub)
    (hN_exhaust : ∀ a : PrincipalAlgModule K d f, ∃ m : ℤ, a ∈ N_sub m)
    (hN_inter : ∀ a : PrincipalAlgModule K d f,
      (∀ m : ℕ, 1 ≤ m → a ∈ N_sub (-(m : ℤ))) → a = 0)
    (hN_cov : ∀ (v : Fin d → ℤ) (m : ℤ) (a : PrincipalAlgModule K d f),
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a ∈ N_sub (m - φ v) ↔
        a ∈ N_sub m)
    (P : Fin k → PolyVec d) (l : Fin k) (hφ : IsPolyTransverse P l φ)
    {Y : Type} [mY : MeasurableSpace Y] (μY : Measure Y) [IsProbabilityMeasure μY]
    (TY : ZrAction d Y μY) (π : Y → PrincipalAlgDual K d f)
    (hπ : IsCommutingExtension (principalAlgZrAction K d f) TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (f_obs : Fin k → Y → ℂ) (hf_obs : ∀ m, MemLp (f_obs m) ⊤ μY)
    (f_tilde : PrincipalAlgDual K d f → ℂ) (hf_tilde : MemLp f_tilde ⊤ (principalAlgHaar K d f))
    (hf_eq : ∀ y, f_obs l y = f_tilde (π y))
    (hf_zero : ∫ χ, f_tilde χ ∂(principalAlgHaar K d f) = 0) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f_obs y))
          atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f_obs y))
          atTop (𝓝 0)) := by
  let μXf := principalAlgHaar K d f
  let TXf := principalAlgZrAction K d f
  -- 1. Build covariant (-φ)-filtration F0 on X_f and pull back along π to Y
  have hF0_mono : Monotone (fun m : ℤ => subgroupEvalSigma (N_sub m)) := by
    intro m₁ m₂ hm
    refine iSup₂_le fun a ha => ?_
    exact le_iSup₂_of_le a (hN_mono hm ha) le_rfl
  have hF0_cov : ∀ (v : Fin d → ℤ) (m : ℤ),
      (subgroupEvalSigma (N_sub m)).comap (TXf.act v) = subgroupEvalSigma (N_sub (m + (-φ) v)) := by
    intro v m
    change (subgroupEvalSigma (N_sub m)).comap (principalAlgShift v) =
      subgroupEvalSigma (N_sub (m - φ v))
    simp only [subgroupEvalSigma, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup₂_le fun a ha => ?_
      let b := Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a
      have hb : b ∈ N_sub (m - φ v) := (hN_cov v m a).mpr ha
      exact le_iSup₂_of_le b hb le_rfl
    · refine iSup₂_le fun b hb => ?_
      let uv := Ideal.Quotient.mk (Ideal.span ({f} : Set (LaurentPoly K d)))
        (AddMonoidAlgebra.single v (1 : K))
      let uv_inv := Ideal.Quotient.mk (Ideal.span ({f} : Set (LaurentPoly K d)))
        (AddMonoidAlgebra.single (-v) (1 : K))
      have huv : uv * uv_inv = 1 := by
        dsimp only [uv, uv_inv]
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]
        rfl
      let a := uv_inv * b
      have hba : uv * a = b := by dsimp only [a]; rw [← mul_assoc, huv, one_mul]
      have ha : a ∈ N_sub m := (hN_cov v m a).mp (by rwa [hba])
      refine le_iSup₂_of_le a ha ?_
      change (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))).comap
          (fun χ : PrincipalAlgDual K d f => χ b) ≤
        (inferInstance : MeasurableSpace (AddCircle (1 : ℝ))).comap
          (fun χ : PrincipalAlgDual K d f => χ (uv * a))
      rw [hba]
  have hF0_top : (⨆ m : ℤ, subgroupEvalSigma (N_sub m)) = instMeasPrincipalAlgDual K d f := by
    apply le_antisymm
    · exact iSup_le fun m => subgroupEvalSigma_le_borel (N_sub m)
    · rw [borel_eq_iSup_eval]
      refine iSup_le fun a => ?_
      obtain ⟨m, hm⟩ := hN_exhaust a
      exact le_iSup_of_le m (le_iSup₂_of_le a hm le_rfl)
  let CF : CovariantFiltration TY (-φ) :=
    { F := fun m => (subgroupEvalSigma (N_sub m)).comap π
      le_ambient := fun m =>
        (MeasurableSpace.comap_mono (subgroupEvalSigma_le_borel (N_sub m))).trans
          hπ.mp.measurable.comap_le
      mono := fun m₁ m₂ hm => MeasurableSpace.comap_mono (hF0_mono hm)
      covariant := fun v m => by
        rw [MeasurableSpace.comap_comp]
        have heq : π ∘ TY.act v = TXf.act v ∘ π := funext fun y => hπ.equivariant v y
        rw [heq, ← MeasurableSpace.comap_comp, hF0_cov v m] }
  have hCF_top : CF.top = (instMeasPrincipalAlgDual K d f).comap π := by
    change (⨆ m : ℤ, (subgroupEvalSigma (N_sub m)).comap π) = _
    rw [← MeasurableSpace.comap_iSup, hF0_top]
  -- 2. Replace f_tilde by an everywhere Borel-measurable bounded representative g_tilde
  obtain ⟨B_bd, h_bdd, _, hh_meas, hh_norm, hf_ae⟩ := exists_bdd_ae_eq_of_memLp_top hf_tilde
  let g_tilde : PrincipalAlgDual K d f → ℂ := fun χ => (B_bd : ℂ) * h_bdd χ
  have hg_meas : Measurable g_tilde := measurable_const.mul hh_meas
  have hg_memLp : MemLp g_tilde ⊤ μXf := MemLp.ae_eq hf_ae hf_tilde
  have hg_int : Integrable g_tilde μXf := hg_memLp.integrable le_top
  have hg_zero : ∫ χ, g_tilde χ ∂μXf = 0 := by
    rw [← integral_congr_ae hf_ae, hf_zero]
  -- 3. Prove that ∫_s (g_tilde ∘ π) dμY = 0 for every CF.tail-measurable set s
  have hchar_int_univ : ∀ a : PrincipalAlgModule K d f, a ≠ 0 →
      ∫ χ, dualCharCont a χ ∂μXf = 0 := by
    intro a ha
    have ha_bot : a ∉ (⊥ : AddSubgroup (PrincipalAlgModule K d f)) := by
      simp [ha]
    obtain ⟨ψ, _, hψa⟩ := exists_addCircle_char_vanishing_ne_zero ⊥ ha_bot
    have hshift : ∫ χ, dualCharCont a χ ∂μXf =
        dualCharCont a ψ * ∫ χ, dualCharCont a χ ∂μXf := by
      calc
        ∫ χ, dualCharCont a χ ∂μXf
          = ∫ χ, dualCharCont a (ψ + χ) ∂μXf :=
              (integral_add_left_eq_self (fun χ => dualCharCont a χ) ψ).symm
        _ = ∫ χ, dualCharCont a ψ * dualCharCont a χ ∂μXf := by
              congr 1; ext χ; rw [dualCharCont_apply_add]
        _ = dualCharCont a ψ * ∫ χ, dualCharCont a χ ∂μXf :=
              integral_const_mul _ _
    have hne1 : dualCharCont a ψ ≠ 1 := by
      intro h1
      have hcirc : AddCircle.toCircle (ψ a) = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
        apply Subtype.val_injective
        simpa [dualCharCont] using h1
      exact hψa (AddCircle.injective_toCircle one_ne_zero hcirc)
    have hsub : (1 - dualCharCont a ψ) * ∫ χ, dualCharCont a χ ∂μXf = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1.symm)
  have htail_set_zero : ∀ s : Set Y, MeasurableSet[CF.tail] s →
      ∫ y in s, g_tilde (π y) ∂μY = 0 := by
    intro s hs
    have hs_all : ∀ m : ℤ, MeasurableSet[(subgroupEvalSigma (N_sub m)).comap π] s :=
      fun m => (iInf_le (fun m : ℤ => (subgroupEvalSigma (N_sub m)).comap π) m) s hs
    rcases hs_all 0 with ⟨t₀, ht₀_sub, hs_t₀⟩
    have ht₀_meas : MeasurableSet t₀ := subgroupEvalSigma_le_borel (N_sub 0) t₀ ht₀_sub
    have hchar_t₀ : ∀ a : PrincipalAlgModule K d f,
        ∫ χ in t₀, dualCharCont a χ ∂μXf =
          (μXf.real t₀ : ℂ) * ∫ χ, dualCharCont a χ ∂μXf := by
      intro a
      by_cases ha : a = 0
      · subst ha
        simp [dualCharCont_zero, probReal_univ]
      · rw [hchar_int_univ a ha, mul_zero]
        have hex_m : ∃ m : ℕ, 1 ≤ m ∧ a ∉ N_sub (-(m : ℤ)) := by
          by_contra hall
          push Not at hall
          exact ha (hN_inter a hall)
        rcases hex_m with ⟨m, _, ha_not⟩
        rcases hs_all (-(m : ℤ)) with ⟨t_m, htm_sub, hs_tm⟩
        have htm_meas : MeasurableSet t_m :=
          subgroupEvalSigma_le_borel (N_sub (-(m : ℤ))) t_m htm_sub
        have hpre_eq : π ⁻¹' t₀ = π ⁻¹' t_m := hs_t₀.trans hs_tm.symm
        have hsymm_zero : μXf (symmDiff t₀ t_m) = 0 := by
          change principalAlgHaar K d f (symmDiff t₀ t_m) = 0
          rw [← hπ.mp.map_eq, Measure.map_apply hπ.mp.measurable (ht₀_meas.symmDiff htm_meas)]
          have : π ⁻¹' (symmDiff t₀ t_m) = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_symmDiff, Set.mem_empty_iff_false, iff_false]
            have hiff : y ∈ π ⁻¹' t₀ ↔ y ∈ π ⁻¹' t_m := by rw [hpre_eq]
            tauto
          rw [this, measure_empty]
        have hae_set : (t₀ : Set (PrincipalAlgDual K d f)) =ᵐ[μXf] t_m := by
          have hset : {χ | ¬ (χ ∈ t₀ ↔ χ ∈ t_m)} = symmDiff t₀ t_m := by
            ext χ
            simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]
            tauto
          exact ae_iff.mpr (by rw [hset]; exact hsymm_zero)
        rw [setIntegral_congr_set hae_set]
        obtain ⟨ψ, hψ_van, hψa⟩ :=
          exists_addCircle_char_vanishing_ne_zero (N_sub (-(m : ℤ))) ha_not
        have hinv : (fun χ => χ + ψ) ⁻¹' t_m = t_m :=
          translate_preimage_eq_of_subgroupEvalSigma hψ_van htm_sub
        have hmp_add : MeasurePreserving (fun χ : PrincipalAlgDual K d f => χ + ψ) μXf μXf := by
          have h1 : (fun χ : PrincipalAlgDual K d f => χ + ψ) = (fun χ => ψ + χ) :=
            funext fun χ => add_comm χ ψ
          rw [h1]
          exact measurePreserving_add_left μXf ψ
        have hshift : ∫ χ in t_m, dualCharCont a χ ∂μXf =
            dualCharCont a ψ * ∫ χ in t_m, dualCharCont a χ ∂μXf := by
          calc
            ∫ χ in t_m, dualCharCont a χ ∂μXf
              = ∫ χ in t_m, dualCharCont a χ ∂(μXf.map (fun χ => χ + ψ)) := by
                  rw [hmp_add.map_eq]
            _ = ∫ χ in (fun χ => χ + ψ) ⁻¹' t_m, dualCharCont a (χ + ψ) ∂μXf := by
                  refine setIntegral_map htm_meas ?_ hmp_add.measurable.aemeasurable
                  rw [hmp_add.map_eq]
                  exact (dualCharCont a).continuous.aestronglyMeasurable
            _ = ∫ χ in t_m, dualCharCont a ψ * dualCharCont a χ ∂μXf := by
                  rw [hinv]
                  congr 1; ext χ; rw [dualCharCont_apply_add, mul_comm]
            _ = dualCharCont a ψ * ∫ χ in t_m, dualCharCont a χ ∂μXf :=
                  integral_const_mul _ _
        have hne1 : dualCharCont a ψ ≠ 1 := by
          intro h1
          have hcirc : AddCircle.toCircle (ψ a) = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
            apply Subtype.val_injective
            simpa [dualCharCont] using h1
          exact hψa (AddCircle.injective_toCircle one_ne_zero hcirc)
        have hsub : (1 - dualCharCont a ψ) * ∫ χ in t_m, dualCharCont a χ ∂μXf = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1.symm)
    have hspan_t₀ : ∀ p ∈ (dualCharStarSubalgebra K d f : Set C(PrincipalAlgDual K d f, ℂ)),
        ∫ χ in t₀, p χ ∂μXf = (μXf.real t₀ : ℂ) * ∫ χ, p χ ∂μXf := by
      intro p hp
      change p ∈ Submodule.span ℂ (Set.range (dualCharCont (K := K) (d := d) (f := f))) at hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨a, rfl⟩; exact hchar_t₀ a
      · simp
      · intro u v _ _ hu hv
        have hiu : Integrable (fun χ => u χ) μXf :=
          u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hiv : Integrable (fun χ => v χ) μXf :=
          v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change ∫ χ in t₀, (u χ + v χ) ∂μXf = (μXf.real t₀ : ℂ) * ∫ χ, (u χ + v χ) ∂μXf
        rw [integral_add hiu.integrableOn hiv.integrableOn, integral_add hiu hiv, hu, hv, mul_add]
      · intro c u _ hu
        change ∫ χ in t₀, c * u χ ∂μXf = (μXf.real t₀ : ℂ) * ∫ χ, c * u χ ∂μXf
        rw [integral_const_mul, integral_const_mul, hu]
        ring
    have hcont_t₀ : ∀ g : C(PrincipalAlgDual K d f, ℂ),
        ∫ χ in t₀, g χ ∂μXf = (μXf.real t₀ : ℂ) * ∫ χ, g χ ∂μXf := by
      intro g
      have hmem : g ∈ (dualCharStarSubalgebra K d f).topologicalClosure := by
        rw [dualCharStarSubalgebra_topologicalClosure]
        trivial
      apply eq_of_sub_eq_zero
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) hε2
      have hgp_int : Integrable (fun χ => g χ - p χ) μXf :=
        (g - p).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg_int_c : Integrable (fun χ => g χ) μXf :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hp_int_c : Integrable (fun χ => p χ) μXf :=
        p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt_bd : ∀ χ, ‖g χ - p χ‖ ≤ ε / 2 := fun χ =>
        (ContinuousMap.norm_coe_le_norm (g - p) χ).trans (by simpa [dist_eq_norm] using hdist.le)
      have hreal_le : μXf.real t₀ ≤ 1 := by
        simp
      have heq_diff :
          (∫ χ in t₀, g χ ∂μXf) - (μXf.real t₀ : ℂ) * (∫ χ, g χ ∂μXf) =
            (∫ χ in t₀, (g χ - p χ) ∂μXf) -
              (μXf.real t₀ : ℂ) * (∫ χ, (g χ - p χ) ∂μXf) := by
        rw [integral_sub hg_int_c.integrableOn hp_int_c.integrableOn,
          integral_sub hg_int_c hp_int_c, hspan_t₀ p hp]
        ring
      rw [heq_diff]
      calc
        ‖(∫ χ in t₀, (g χ - p χ) ∂μXf) - (μXf.real t₀ : ℂ) * (∫ χ, (g χ - p χ) ∂μXf)‖
          ≤ ‖∫ χ in t₀, (g χ - p χ) ∂μXf‖ +
              ‖(μXf.real t₀ : ℂ) * (∫ χ, (g χ - p χ) ∂μXf)‖ := norm_sub_le _ _
        _ ≤ (∫ χ in t₀, ‖g χ - p χ‖ ∂μXf) +
              1 * (∫ χ, ‖g χ - p χ‖ ∂μXf) := by
              refine add_le_add (norm_integral_le_integral_norm _) ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
              exact mul_le_mul hreal_le (norm_integral_le_integral_norm _)
                (norm_nonneg _) zero_le_one
        _ ≤ (∫ χ, ‖g χ - p χ‖ ∂μXf) + (∫ χ, ‖g χ - p χ‖ ∂μXf) := by
              rw [one_mul]
              refine add_le_add ?_ le_rfl
              exact setIntegral_le_integral hgp_int.norm (Eventually.of_forall fun _ => norm_nonneg _)
        _ ≤ ε / 2 + ε / 2 := by
              have hint_le : ∫ χ, ‖g χ - p χ‖ ∂μXf ≤ ε / 2 := by
                calc
                  ∫ χ, ‖g χ - p χ‖ ∂μXf ≤ ∫ _ : PrincipalAlgDual K d f, (ε / 2) ∂μXf :=
                    integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                      (integrable_const _) (Eventually.of_forall hpt_bd)
                  _ = ε / 2 := by simp [probReal_univ]
              linarith
        _ = ε := add_halves ε
    have hgtilde_t₀ : ∫ χ in t₀, g_tilde χ ∂μXf = 0 := by
      have hdense := ContinuousMap.toLp_denseRange (α := PrincipalAlgDual K d f)
        (E := ℂ) (μ := μXf) (𝕜 := ℂ) (p := 1) ENNReal.one_ne_top
      let gL1 : Lp ℂ 1 μXf := (memLp_one_iff_integrable.mpr hg_int).toLp g_tilde
      rw [← norm_eq_zero]
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨gC, hgC⟩ := Metric.denseRange_iff.mp hdense gL1 (ε / 2) hε2
      have hL1_norm : ∫ χ, ‖g_tilde χ - gC χ‖ ∂μXf < ε / 2 := by
        have hgC_int : Integrable (fun χ => gC χ) μXf :=
          gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        let diffFn : PrincipalAlgDual K d f → ℂ := g_tilde - fun χ => gC χ
        have hdiff_int : Integrable diffFn μXf := hg_int.sub hgC_int
        have hsub_toLp :
            gL1 - ContinuousMap.toLp 1 μXf ℂ gC =
              (memLp_one_iff_integrable.mpr hdiff_int).toLp diffFn := by
          ext1
          refine (Lp.coeFn_sub _ _).trans ?_
          filter_upwards [(memLp_one_iff_integrable.mpr hg_int).coeFn_toLp,
            ContinuousMap.coeFn_toLp (p := 1) (μ := μXf) (𝕜 := ℂ) gC,
            (memLp_one_iff_integrable.mpr hdiff_int).coeFn_toLp] with χ h1 h2 h3
          change (gL1 : PrincipalAlgDual K d f → ℂ) χ -
              (ContinuousMap.toLp 1 μXf ℂ gC : PrincipalAlgDual K d f → ℂ) χ = _
          rw [h1, h2, h3]
          rfl
        have hnorm_eq : ‖gL1 - ContinuousMap.toLp 1 μXf ℂ gC‖ =
            ∫ χ, ‖g_tilde χ - gC χ‖ ∂μXf := by
          rw [hsub_toLp, L1.norm_eq_integral_norm]
          refine integral_congr_ae ?_
          filter_upwards [(memLp_one_iff_integrable.mpr hdiff_int).coeFn_toLp] with χ h1
          exact congrArg norm h1
        rwa [dist_eq_norm, hnorm_eq] at hgC
      have hgC_int : Integrable (fun χ => gC χ) μXf :=
        gC.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hreal_le : μXf.real t₀ ≤ 1 := by
        simp
      have hdecomp :
          ∫ χ in t₀, g_tilde χ ∂μXf =
            (∫ χ in t₀, (g_tilde χ - gC χ) ∂μXf) -
              (μXf.real t₀ : ℂ) * ∫ χ, (g_tilde χ - gC χ) ∂μXf := by
        rw [integral_sub hg_int.integrableOn hgC_int.integrableOn,
          integral_sub hg_int hgC_int, hcont_t₀ gC, hg_zero]
        ring
      rw [hdecomp]
      calc
        ‖(∫ χ in t₀, (g_tilde χ - gC χ) ∂μXf) -
            (μXf.real t₀ : ℂ) * ∫ χ, (g_tilde χ - gC χ) ∂μXf‖
          ≤ ‖∫ χ in t₀, (g_tilde χ - gC χ) ∂μXf‖ +
              ‖(μXf.real t₀ : ℂ) * ∫ χ, (g_tilde χ - gC χ) ∂μXf‖ := norm_sub_le _ _
        _ ≤ (∫ χ in t₀, ‖g_tilde χ - gC χ‖ ∂μXf) +
              1 * (∫ χ, ‖g_tilde χ - gC χ‖ ∂μXf) := by
              refine add_le_add (norm_integral_le_integral_norm _) ?_
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
              exact mul_le_mul hreal_le (norm_integral_le_integral_norm _)
                (norm_nonneg _) zero_le_one
        _ ≤ (∫ χ, ‖g_tilde χ - gC χ‖ ∂μXf) + (∫ χ, ‖g_tilde χ - gC χ‖ ∂μXf) := by
              rw [one_mul]
              refine add_le_add ?_ le_rfl
              exact setIntegral_le_integral (hg_int.sub hgC_int).norm
                (Eventually.of_forall fun _ => norm_nonneg _)
        _ ≤ ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    rw [← hs_t₀]
    rw [← setIntegral_map ht₀_meas
      (by rw [hπ.mp.map_eq]; exact hg_int.aestronglyMeasurable)
      hπ.mp.measurable.aemeasurable, hπ.mp.map_eq]
    exact hgtilde_t₀
  -- 4. Apply theorem_2_b_halfspace_reduction to f_obs' (with slot l replaced by g_tilde ∘ π)
  let f_obs' : Fin k → Y → ℂ := Function.update f_obs l (fun y => g_tilde (π y))
  have hf_obs'_mem : ∀ m : Fin k, MemLp (f_obs' m) ⊤ μY := by
    intro m
    by_cases hml : m = l
    · subst hml
      simp only [f_obs', Function.update_self]
      exact hg_memLp.comp_measurePreserving hπ.mp
    · simp only [f_obs', Function.update_of_ne hml]
      exact hf_obs m
  have hf_obs'_top : Measurable[CF.top] (f_obs' l) := by
    simp only [f_obs', Function.update_self]
    rw [hCF_top]
    exact hg_meas.comp (Measurable.of_comap_le le_rfl)
  have hCF_tail_le : CF.tail ≤ mY :=
    (iInf_le CF.F 0).trans (CF.le_ambient 0)
  have hf_obs'_tail : μY[f_obs' l | CF.tail] =ᵐ[μY] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hCF_tail_le
      ((hf_obs'_mem l).integrable le_top)
      (fun _ _ _ => integrableOn_zero)
      (fun s hs _ => ?_)
      aestronglyMeasurable_zero
    simp only [f_obs', Function.update_self, Pi.zero_apply, integral_zero]
    exact (htail_set_zero s hs).symm
  let T_gens : Fin d → (Fin d → ℤ) := fun c => Pi.single c 1
  have hpull_hom : pullbackHom (-φ) T_gens = -φ := by
    apply DFunLike.ext
    intro v
    change (-φ) (∑ c : Fin d, v c • Pi.single c (1 : ℤ)) = (-φ) v
    congr 1
    ext c
    simp [Pi.single_apply]
  have hcomp_neg : ∀ Q : PolyVec d, compHom (-φ) Q = -compHom φ Q := by
    intro Q
    simp [compHom, Finset.sum_neg_distrib]
  have hφ_neg : IsPolyTransverse P l (pullbackHom (-φ) T_gens) := by
    rw [hpull_hom]
    refine ⟨?_, hφ.2.1, ?_⟩
    · rw [hcomp_neg, Polynomial.natDegree_neg]
      exact hφ.1
    · intro m hm
      refine ⟨?_, (hφ.2.2 m hm).2⟩
      rw [hcomp_neg, Polynomial.natDegree_neg]
      exact (hφ.2.2 m hm).1
  have hTY_eq : TY.pullbackZr T_gens = TY := by
    have hact : (TY.pullbackZr T_gens).act = TY.act := by
      ext v y
      change TY.act (∑ c : Fin d, v c • Pi.single c (1 : ℤ)) y = TY.act v y
      congr 1
      ext c
      simp [Pi.single_apply]
    cases TY
    dsimp [MPAction.pullbackZr] at hact ⊢
    congr
  let optA' : Option (AdmissibleCocycle (TY.pullbackZr T_gens) P l) := hTY_eq.symm ▸ optA
  have hred := theorem_2_b_halfspace_reduction hHK hMST hd hk TY T_gens P l (-φ) hφ_neg CF
    optA' f_obs' hf_obs'_mem hf_obs'_top hf_obs'_tail
  have htw_congr : ∀ {T₁ T₂ : ZrAction d Y μY} (h : T₁ = T₂)
      (oA : Option (AdmissibleCocycle T₂ P l)) (y : Y),
      twistedPolyProd T₁ P l (h.symm ▸ oA) f_obs' y =
        twistedPolyProd T₂ P l oA f_obs' y := by
    intro T₁ T₂ h oA y
    subst h
    rfl
  have htw_eq : ∀ y,
      twistedPolyProd (TY.pullbackZr T_gens) P l optA' f_obs' y =
        twistedPolyProd TY P l optA f_obs' y :=
    fun y => htw_congr hTY_eq optA y
  -- 5. Transfer a.e. equality from f_obs' back to f_obs across all n : ℤ
  have hslot_ae : f_obs l =ᵐ[μY] f_obs' l := by
    simp only [f_obs', Function.update_self]
    have hpre : ∀ᵐ y ∂μY, f_tilde (π y) = g_tilde (π y) :=
      hπ.mp.quasiMeasurePreserving.ae hf_ae
    filter_upwards [hpre] with y hy
    rw [hf_eq y, hy]
  have hall_n_ae : ∀ᵐ y ∂μY, ∀ n : ℤ,
      twistedPolyProd TY P l optA f_obs y n = twistedPolyProd TY P l optA f_obs' y n := by
    rw [ae_all_iff]
    intro n
    have hshift_ae : ∀ᵐ y ∂μY,
        f_obs l (TY.act (evalPolyVec (P l) n) y) =
          f_obs' l (TY.act (evalPolyVec (P l) n) y) :=
      (TY.mp (evalPolyVec (P l) n)).quasiMeasurePreserving.ae hslot_ae
    filter_upwards [hshift_ae] with y hy
    have hprod_eq : polyProd TY.act P f_obs y n = polyProd TY.act P f_obs' y n := by
      dsimp only [polyProd]
      refine Finset.prod_congr rfl fun m _ => ?_
      by_cases hml : m = l
      · subst hml; exact hy
      · simp [f_obs', Function.update_of_ne hml]
    cases optA with
    | none => exact hprod_eq
    | some C =>
      dsimp only [twistedPolyProd]
      rw [hprod_eq]
  filter_upwards [hred, hall_n_ae] with y hy hfun
  have hseq : twistedPolyProd TY P l optA f_obs y =
      twistedPolyProd (TY.pullbackZr T_gens) P l optA' f_obs' y := by
    rw [htw_eq y]
    exact funext hfun
  rw [hseq]
  exact hy

end PrincipalAlgHaar

/-! ### Algebraic UFD, Laurent polynomial localization, and adapted-basis filtration -/

section PrincipalAlgAlgebra

/-- Ring equivalence `LaurentPoly K 0 ≃+* K`. -/
def laurentPolyZeroEquiv (K : Type*) [CommRing K] : LaurentPoly K 0 ≃+* K :=
  (AddMonoidAlgebra.uniqueAlgEquiv K (Fin 0 → ℤ)).toRingEquiv

/-- Splitting `(Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ)` separating the last coordinate. -/
def splitFinSuccAddEquiv (r : ℕ) : (Fin (r + 1) → ℤ) ≃+ ℤ × (Fin r → ℤ) where
  toFun w := (w (Fin.last r), fun c => w c.castSucc)
  invFun p c := if h : c.val < r then p.2 ⟨c.val, h⟩ else p.1
  left_inv w := by
    ext c
    dsimp only
    split_ifs with h
    · congr 1
    · have hc : c = Fin.last r := Fin.ext (by have := c.isLt; dsimp [Fin.last]; omega)
      rw [hc]
  right_inv p := by
    rcases p with ⟨m, u⟩
    ext
    · dsimp only
      simp [Fin.last]
    · rename_i c
      dsimp only
      simp [c.isLt]
  map_add' x y := by
    ext <;> simp

/-- Ring equivalence `LaurentPoly K (r + 1) ≃+* LaurentPolynomial (LaurentPoly K r)`. -/
def laurentPolySuccEquiv (K : Type*) [CommRing K] (r : ℕ) :
    LaurentPoly K (r + 1) ≃+* LaurentPolynomial (LaurentPoly K r) :=
  (AddMonoidAlgebra.mapDomainRingEquiv K (splitFinSuccAddEquiv r)).trans
    AddMonoidAlgebra.curryRingEquiv

/-- If `R` is an integral domain UFD, then `LaurentPolynomial R` is an integral domain. -/
lemma laurentPolynomial_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (LaurentPolynomial R) := by
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (LaurentPolynomial R)
    (M := Submonoid.powers (Polynomial.X : Polynomial R)) ?_
  rintro _ ⟨n, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n Polynomial.X_ne_zero)

/-- If `q` is prime in `Polynomial R` (over a domain `R`) and `toLaurent q` is not a unit in
`LaurentPolynomial R`, then `toLaurent q` is prime in `LaurentPolynomial R`. -/
lemma prime_toLaurent_of_prime {R : Type*} [CommRing R] [IsDomain R]
    {q : Polynomial R} (hq_prime : Prime q) (hq_not_unit : ¬ IsUnit (Polynomial.toLaurent q)) :
    Prime (Polynomial.toLaurent q) := by
  have : IsDomain (LaurentPolynomial R) := laurentPolynomial_isDomain
  refine ⟨?_, hq_not_unit, ?_⟩
  · intro h0
    apply hq_prime.ne_zero
    exact Polynomial.toLaurent_injective (by simpa using h0)
  · intro a c hdvd
    have ha_ex : ∃ (pa : Polynomial R) (na : ℕ),
        a = Polynomial.toLaurent pa * LaurentPolynomial.T (-(na : ℤ)) := by
      induction a using LaurentPolynomial.induction_on_mul_T with
      | mul_T pa na => exact ⟨pa, na, rfl⟩
    have hc_ex : ∃ (pc : Polynomial R) (nc : ℕ),
        c = Polynomial.toLaurent pc * LaurentPolynomial.T (-(nc : ℤ)) := by
      induction c using LaurentPolynomial.induction_on_mul_T with
      | mul_T pc nc => exact ⟨pc, nc, rfl⟩
    rcases hdvd with ⟨d_fac, hd_fac⟩
    have hd_ex : ∃ (pd : Polynomial R) (nd : ℕ),
        d_fac = Polynomial.toLaurent pd * LaurentPolynomial.T (-(nd : ℤ)) := by
      induction d_fac using LaurentPolynomial.induction_on_mul_T with
      | mul_T pd nd => exact ⟨pd, nd, rfl⟩
    rcases ha_ex with ⟨pa, na, rfl⟩
    rcases hc_ex with ⟨pc, nc, rfl⟩
    rcases hd_ex with ⟨pd, nd, rfl⟩
    have hclear :
        Polynomial.toLaurent (pa * pc * Polynomial.X ^ nd) =
          Polynomial.toLaurent (q * pd * Polynomial.X ^ (na + nc)) := by
      simp only [map_mul, Polynomial.toLaurent_X_pow, Nat.cast_add]
      have h1 := congrArg
        (fun z => z * LaurentPolynomial.T ((na : ℤ) + (nc : ℤ) + (nd : ℤ))) hd_fac
      have hL :
          Polynomial.toLaurent pa * LaurentPolynomial.T (-(na : ℤ)) *
            (Polynomial.toLaurent pc * LaurentPolynomial.T (-(nc : ℤ))) *
            LaurentPolynomial.T ((na : ℤ) + (nc : ℤ) + (nd : ℤ)) =
          Polynomial.toLaurent pa * Polynomial.toLaurent pc *
            (LaurentPolynomial.T (-(na : ℤ)) * LaurentPolynomial.T (-(nc : ℤ)) *
              LaurentPolynomial.T ((na : ℤ) + (nc : ℤ) + (nd : ℤ))) := by ring
      have hR :
          Polynomial.toLaurent q *
            (Polynomial.toLaurent pd * LaurentPolynomial.T (-(nd : ℤ))) *
            LaurentPolynomial.T ((na : ℤ) + (nc : ℤ) + (nd : ℤ)) =
          Polynomial.toLaurent q * Polynomial.toLaurent pd *
            (LaurentPolynomial.T (-(nd : ℤ)) *
              LaurentPolynomial.T ((na : ℤ) + (nc : ℤ) + (nd : ℤ))) := by ring
      rw [hL, hR] at h1
      simp only [← LaurentPolynomial.T_add] at h1
      have he1 : -(na : ℤ) + -(nc : ℤ) + ((na : ℤ) + (nc : ℤ) + (nd : ℤ)) = (nd : ℤ) := by omega
      have he2 : -(nd : ℤ) + ((na : ℤ) + (nc : ℤ) + (nd : ℤ)) = (na : ℤ) + (nc : ℤ) := by omega
      rwa [he1, he2] at h1
    have hpoly_eq : pa * pc * Polynomial.X ^ nd = q * (pd * Polynomial.X ^ (na + nc)) := by
      have := Polynomial.toLaurent_injective hclear
      simpa [mul_assoc] using this
    have hq_dvd_prod : q ∣ (pa * pc) * Polynomial.X ^ nd := ⟨pd * Polynomial.X ^ (na + nc), hpoly_eq⟩
    have hq_not_dvd_X : ¬ (q ∣ Polynomial.X ^ nd) := by
      rintro ⟨r_x, hrx⟩
      apply hq_not_unit
      have hunit_T : IsUnit (Polynomial.toLaurent (Polynomial.X ^ nd : Polynomial R)) := by
        rw [Polynomial.toLaurent_X_pow]
        exact LaurentPolynomial.isUnit_T (nd : ℤ)
      rw [hrx, map_mul] at hunit_T
      exact isUnit_of_mul_isUnit_left hunit_T
    have hq_dvd_ac : q ∣ pa * pc :=
      (hq_prime.dvd_or_dvd hq_dvd_prod).resolve_right hq_not_dvd_X
    rcases hq_prime.dvd_or_dvd hq_dvd_ac with ⟨ra, rfl⟩ | ⟨rc, rfl⟩
    · left
      refine ⟨Polynomial.toLaurent ra * LaurentPolynomial.T (-(na : ℤ)), ?_⟩
      rw [map_mul, mul_assoc]
    · right
      refine ⟨Polynomial.toLaurent rc * LaurentPolynomial.T (-(nc : ℤ)), ?_⟩
      rw [map_mul, mul_assoc]

/-- If `R` is an integral domain UFD, then `LaurentPolynomial R` is a UFD. -/
lemma laurentPolynomial_ufd {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid (LaurentPolynomial R) := by
  have : IsDomain (LaurentPolynomial R) := laurentPolynomial_isDomain
  rw [UniqueFactorizationMonoid.iff_exists_prime_factors]
  intro x hx
  have hex : ∃ (p : Polynomial R) (n : ℕ),
      x = Polynomial.toLaurent p * LaurentPolynomial.T (-(n : ℤ)) := by
    induction x using LaurentPolynomial.induction_on_mul_T with
    | mul_T p n => exact ⟨p, n, rfl⟩
  rcases hex with ⟨p, n, rfl⟩
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply hx
    simp [hp0]
  obtain ⟨w, hw_prime, u_p, hprod_p⟩ :=
    (UniqueFactorizationMonoid.iff_exists_prime_factors (α := Polynomial R)).mp inferInstance p hp_ne
  let w_unit : Multiset (Polynomial R) := w.filter (fun q => IsUnit (Polynomial.toLaurent q))
  let w_prime : Multiset (Polynomial R) := w.filter (fun q => ¬ IsUnit (Polynomial.toLaurent q))
  have hw_split : w = w_unit + w_prime := (Multiset.filter_add_not _ w).symm
  have hw_unit_isUnit : IsUnit (Polynomial.toLaurent w_unit.prod) := by
    have hall : ∀ q ∈ w_unit, IsUnit (Polynomial.toLaurent q) := by
      intro q hq
      exact (Multiset.mem_filter.mp hq).2
    clear hw_split
    revert hall
    induction w_unit using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hall
      rw [Multiset.prod_cons, map_mul]
      exact (hall a (Multiset.mem_cons_self a s)).mul
        (ih fun q hq => hall q (Multiset.mem_cons_of_mem hq))
  have hup_isUnit : IsUnit (Polynomial.toLaurent (u_p : Polynomial R)) :=
    u_p.isUnit.map Polynomial.toLaurent
  have hTn_isUnit : IsUnit (LaurentPolynomial.T (-(n : ℤ)) : LaurentPolynomial R) :=
    LaurentPolynomial.isUnit_T (-(n : ℤ))
  have htot_unit :
      IsUnit (Polynomial.toLaurent w_unit.prod * Polynomial.toLaurent (u_p : Polynomial R) *
        LaurentPolynomial.T (-(n : ℤ))) :=
    (hw_unit_isUnit.mul hup_isUnit).mul hTn_isUnit
  rcases htot_unit with ⟨U, hU⟩
  refine ⟨w_prime.map Polynomial.toLaurent, ?_, U, ?_⟩
  · intro b hb
    rcases Multiset.mem_map.mp hb with ⟨q, hq_mem, rfl⟩
    exact prime_toLaurent_of_prime (hw_prime q (Multiset.mem_filter.mp hq_mem).1)
      (Multiset.mem_filter.mp hq_mem).2
  · rw [Multiset.prod_hom w_prime Polynomial.toLaurent, hU]
    calc
      Polynomial.toLaurent w_prime.prod *
          (Polynomial.toLaurent w_unit.prod * Polynomial.toLaurent (u_p : Polynomial R) *
            LaurentPolynomial.T (-(n : ℤ)))
        = Polynomial.toLaurent (w_unit.prod * w_prime.prod * (u_p : Polynomial R)) *
            LaurentPolynomial.T (-(n : ℤ)) := by
            simp only [map_mul]
            ring
      _ = Polynomial.toLaurent p * LaurentPolynomial.T (-(n : ℤ)) := by
            rw [← Multiset.prod_add, ← hw_split, hprod_p]

/-- By induction on `r`, `LaurentPoly K r` is an integral domain, Noetherian ring, and UFD
whenever `K` is. -/
lemma laurentPoly_domain_noetherian_ufd
    (K : Type*) [CommRing K] [IsNoetherianRing K] [IsDomain K] [UniqueFactorizationMonoid K]
    (r : ℕ) :
    IsDomain (LaurentPoly K r) ∧
      IsNoetherianRing (LaurentPoly K r) ∧
      UniqueFactorizationMonoid (LaurentPoly K r) := by
  induction r with
  | zero =>
    let e0 := laurentPolyZeroEquiv K
    refine ⟨e0.toMulEquiv.isDomain_iff.mpr inferInstance,
      isNoetherianRing_of_ringEquiv K e0.symm,
      e0.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance⟩
  | succ r ih =>
    rcases ih with ⟨hDom, hNoeth, hUFD⟩
    have : IsDomain (LaurentPoly K r) := hDom
    have : IsNoetherianRing (LaurentPoly K r) := hNoeth
    have : UniqueFactorizationMonoid (LaurentPoly K r) := hUFD
    have : IsDomain (LaurentPolynomial (LaurentPoly K r)) := laurentPolynomial_isDomain
    have : IsNoetherianRing (LaurentPolynomial (LaurentPoly K r)) :=
      IsLocalization.isNoetherianRing
        (Submonoid.powers (Polynomial.X : Polynomial (LaurentPoly K r)))
        (LaurentPolynomial (LaurentPoly K r)) inferInstance
    have : UniqueFactorizationMonoid (LaurentPolynomial (LaurentPoly K r)) :=
      laurentPolynomial_ufd
    let es := laurentPolySuccEquiv K r
    exact ⟨es.toMulEquiv.isDomain_iff.mpr inferInstance,
      isNoetherianRing_of_ringEquiv (LaurentPolynomial (LaurentPoly K r)) es.symm,
      es.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance⟩

/-- Cancellation of `X ^ n` against a polynomial `G` with nonzero constant term in `Polynomial R`. -/
lemma dvd_of_mul_X_pow_eq_mul {R : Type*} [CommRing R] [IsDomain R]
    {G p : Polynomial R} (hG0 : G.coeff 0 ≠ 0) :
    ∀ {n : ℕ} {Q : Polynomial R}, p * Polynomial.X ^ n = G * Q → G ∣ p
  | 0, Q, h => ⟨Q, by simpa using h⟩
  | n + 1, Q, h => by
    have hcoeff0 : (G * Q).coeff 0 = 0 := by
      rw [← h, pow_succ, ← mul_assoc]
      exact Polynomial.X_dvd_iff.mp ⟨p * Polynomial.X ^ n, mul_comm _ _⟩
    rw [Polynomial.mul_coeff_zero] at hcoeff0
    have hQ0 : Q.coeff 0 = 0 := (mul_eq_zero.mp hcoeff0).resolve_left hG0
    rcases Polynomial.X_dvd_iff.mpr hQ0 with ⟨Q₁, rfl⟩
    have hcancel : (p * Polynomial.X ^ n) * Polynomial.X = (G * Q₁) * Polynomial.X := by
      calc
        (p * Polynomial.X ^ n) * Polynomial.X = p * Polynomial.X ^ (n + 1) := by
          rw [pow_succ, mul_assoc]
        _ = G * (Polynomial.X * Q₁) := h
        _ = (G * Q₁) * Polynomial.X := by ring
    exact dvd_of_mul_X_pow_eq_mul hG0 (mul_right_cancel₀ Polynomial.X_ne_zero hcancel)

end PrincipalAlgAlgebra

theorem theorem_4_b_principal_algebraic
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {K : Type} [CommRing K] [IsNoetherianRing K] [IsDomain K]
    [UniqueFactorizationMonoid K] [Countable K]
    (f : LaurentPoly K d) (hf_irred : Irreducible f)
    (φ : (Fin d → ℤ) →+ ℤ) (hφ_surj : Function.Surjective φ)
    (B : (Fin d → ℤ) ≃+ (Fin d → ℤ))
    (hBφ : ∀ v, φ v = (B v) ⟨d - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)
    (q_exp : ℤ) (r₀ : ℕ) (hr₀ : 1 ≤ r₀)
    (f_coeff : Fin (r₀ + 1) → LaurentPoly K (d - 1))
    (hf_lead_unit : IsUnit (f_coeff ⟨r₀, Nat.lt_succ_self r₀⟩))
    (hf_const_ne : f_coeff ⟨0, Nat.zero_lt_succ r₀⟩ ≠ 0)
    (hf_const_not_unit : ¬ IsUnit (f_coeff ⟨0, Nat.zero_lt_succ r₀⟩))
    (hf_eq : AddMonoidAlgebra.mapDomain B f =
      AddMonoidAlgebra.single (Pi.single ⟨d - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ q_exp) (1 : K) *
      ∑ j : Fin (r₀ + 1),
        AddMonoidAlgebra.mapDomain (fun v : Fin (d - 1) → ℤ =>
          fun c : Fin d => if h : c.val < d - 1 then v ⟨c.val, h⟩ else (j.val : ℤ))
          (f_coeff j))
    (P : Fin k → PolyVec d) (l : Fin k)
    (hφ : IsPolyTransverse P l φ) :
    ∃ (μXf : Measure (PrincipalAlgDual K d f))
      (_ : IsProbabilityMeasure μXf) (_ : Measure.IsAddHaarMeasure μXf)
      (TXf : ZrAction d (PrincipalAlgDual K d f) μXf),
      (∀ v χ, TXf.act v χ = principalAlgShift v χ) ∧
      (∀ (Y : Type) [MeasurableSpace Y] (μY : Measure Y) [IsProbabilityMeasure μY]
        (TY : ZrAction d Y μY) (π : Y → PrincipalAlgDual K d f)
        (_ : IsCommutingExtension TXf TY π)
        (optA : Option (AdmissibleCocycle TY P l))
        (f_obs : Fin k → Y → ℂ) (_ : ∀ m, MemLp (f_obs m) ⊤ μY)
        (f_tilde : PrincipalAlgDual K d f → ℂ) (_ : MemLp f_tilde ⊤ μXf)
        (_ : ∀ y, f_obs l y = f_tilde (π y))
        (_ : ∫ χ, f_tilde χ ∂μXf = 0),
        ∀ᵐ y ∂μY,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f_obs y))
              atTop (𝓝 0)) ∧
          (∀ w : ℕ → ℂ, IsAnyNilsequence w →
            Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f_obs y))
              atTop (𝓝 0))) := by
  have _ := hφ_surj
  refine ⟨principalAlgHaar K d f, inferInstance, inferInstance,
    principalAlgZrAction K d f, fun _ _ => rfl, ?_⟩
  -- 1. Set up R₀ = LaurentPoly K (d - 1) and its Domain / Noetherian / UFD instances
  let R₀ := LaurentPoly K (d - 1)
  obtain ⟨hDomR₀, hNoethR₀, hUFDR₀⟩ := laurentPoly_domain_noetherian_ufd K (d - 1)
  have : IsDomain R₀ := hDomR₀
  have : IsNoetherianRing R₀ := hNoethR₀
  have : UniqueFactorizationMonoid R₀ := hUFDR₀
  have : IsDomain (LaurentPolynomial R₀) := laurentPolynomial_isDomain
  -- 2. Construct adapted-basis ring equivalence Ψ : LaurentPoly K d ≃+* LaurentPolynomial R₀
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hlast_val : lastIdx.val = d - 1 := rfl
  let splitD : (Fin d → ℤ) ≃+ ℤ × (Fin (d - 1) → ℤ) :=
    { toFun := fun w => (w lastIdx, fun c => w ⟨c.val, by omega⟩)
      invFun := fun p c => if h : c.val < d - 1 then p.2 ⟨c.val, h⟩ else p.1
      left_inv := fun w => by
        ext c
        dsimp only
        split_ifs with h
        · rfl
        · have hc : c = lastIdx := Fin.ext (by rw [hlast_val]; have := c.isLt; omega)
          rw [hc]
      right_inv := fun ⟨m, u⟩ => by
        ext
        · dsimp only
          have h : ¬ (lastIdx.val < d - 1) := by rw [hlast_val]; omega
          simp [h]
        · rename_i c
          dsimp only
          simp [c.isLt]
      map_add' := fun x y => by ext <;> simp }
  let eSplit : LaurentPoly K d ≃+* LaurentPolynomial R₀ :=
    (AddMonoidAlgebra.mapDomainRingEquiv K splitD).trans AddMonoidAlgebra.curryRingEquiv
  let Ψ : LaurentPoly K d ≃+* LaurentPolynomial R₀ :=
    (AddMonoidAlgebra.mapDomainRingEquiv K B).trans eSplit
  have heSplit_embed : ∀ (n : ℤ) (r : LaurentPoly K (d - 1)),
      eSplit (AddMonoidAlgebra.mapDomain
        (fun v : Fin (d - 1) → ℤ =>
          fun c : Fin d => if h : c.val < d - 1 then v ⟨c.val, h⟩ else n) r) =
        LaurentPolynomial.C r * LaurentPolynomial.T n := by
    intro n r
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ ih₁ ih₂ =>
      rw [AddMonoidAlgebra.mapDomain_add, map_add, ih₁, ih₂, map_add, add_mul]
    | single u a =>
      rw [AddMonoidAlgebra.mapDomain_single]
      have hsymm : (fun c : Fin d => if h : c.val < d - 1 then u ⟨c.val, h⟩ else n) =
          splitD.symm (n, u) := rfl
      rw [hsymm]
      change AddMonoidAlgebra.curryRingEquiv
        (AddMonoidAlgebra.mapDomainRingEquiv K splitD
          (AddMonoidAlgebra.single (splitD.symm (n, u)) a)) = _
      rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddEquiv.apply_symm_apply,
        AddMonoidAlgebra.curryRingEquiv_single, LaurentPolynomial.single_eq_C_mul_T]
  have heSplit_single : ∀ w : Fin d → ℤ,
      eSplit (AddMonoidAlgebra.single w (1 : K)) =
        LaurentPolynomial.C (AddMonoidAlgebra.single (fun c : Fin (d - 1) => w ⟨c.val, by omega⟩) (1 : K)) *
          LaurentPolynomial.T (w lastIdx) := by
    intro w
    change AddMonoidAlgebra.curryRingEquiv
      (AddMonoidAlgebra.mapDomainRingEquiv K splitD (AddMonoidAlgebra.single w (1 : K))) = _
    rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single,
      LaurentPolynomial.single_eq_C_mul_T]
    rfl
  -- 3. Identify Ψ f = T q_exp * toLaurent G for G ∈ Polynomial R₀
  let G : Polynomial R₀ := ∑ j : Fin (r₀ + 1), Polynomial.C (f_coeff j) * Polynomial.X ^ j.val
  have hΨf : Ψ f = LaurentPolynomial.T q_exp * Polynomial.toLaurent G := by
    change eSplit (AddMonoidAlgebra.mapDomain B f) = _
    rw [hf_eq, map_mul, map_sum]
    congr 1
    · rw [heSplit_single]
      have hzero : (fun c : Fin (d - 1) =>
          (Pi.single lastIdx q_exp : Fin d → ℤ) ⟨c.val, by omega⟩) = 0 := by
        ext c
        have hne : (⟨c.val, by omega⟩ : Fin d) ≠ lastIdx :=
          fun heq => Nat.ne_of_lt c.isLt (congrArg Fin.val heq)
        simp [Pi.single_eq_of_ne hne]
      have hlast : (Pi.single lastIdx q_exp : Fin d → ℤ) lastIdx = q_exp := by
        simp
      rw [hzero, hlast]
      change LaurentPolynomial.C (1 : R₀) * LaurentPolynomial.T q_exp = _
      simp
    · simp only [G, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [heSplit_embed (j.val : ℤ) (f_coeff j), Polynomial.toLaurent_C_mul_X_pow]
  -- 4. Compute G.coeff 0 and G.coeff r₀, prove Irreducible G and Prime G in Polynomial R₀
  have hG_coeff : ∀ (m : ℕ) (hm : m ≤ r₀),
      G.coeff m = f_coeff ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm
    simp only [G, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
    · simp
    · intro j _ hne
      have hval : j.val ≠ m := fun hv => hne (Fin.ext hv)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hG0 : G.coeff 0 = f_coeff ⟨0, Nat.zero_lt_succ r₀⟩ := hG_coeff 0 (Nat.zero_le r₀)
  have hGr₀ : G.coeff r₀ = f_coeff ⟨r₀, Nat.lt_succ_self r₀⟩ := hG_coeff r₀ le_rfl
  have hG0_ne : G.coeff 0 ≠ 0 := by rw [hG0]; exact hf_const_ne
  have hG_not_unit : ¬ IsUnit G := by
    rintro ⟨uG, huG⟩
    have hmul1 : G * (↑uG⁻¹ : Polynomial R₀) = 1 := by
      rw [← huG]
      exact Units.mul_inv uG
    have hG_ne : G ≠ 0 := fun h0 => hG0_ne (by simp [h0])
    have hinv_ne : (↑uG⁻¹ : Polynomial R₀) ≠ 0 := Units.ne_zero uG⁻¹
    have hdeg0 : G.natDegree + (↑uG⁻¹ : Polynomial R₀).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hG_ne hinv_ne, hmul1, Polynomial.natDegree_one]
    have hGr₀_ne : G.coeff r₀ ≠ 0 := by
      rw [hGr₀]
      exact hf_lead_unit.ne_zero
    have hle : r₀ ≤ G.natDegree := Polynomial.le_natDegree_of_ne_zero hGr₀_ne
    omega
  have htoLaurentG_irred : Irreducible (Polynomial.toLaurent G) := by
    have hΨf_irred : Irreducible (Ψ f) :=
      (MulEquiv.irreducible_iff Ψ.toMulEquiv).mpr hf_irred
    rw [hΨf] at hΨf_irred
    have hassoc : Associated (LaurentPolynomial.T q_exp * Polynomial.toLaurent G)
        (Polynomial.toLaurent G) := by
      rcases LaurentPolynomial.isUnit_T (R := R₀) (-q_exp) with ⟨uT, huT⟩
      refine ⟨uT, ?_⟩
      calc
        LaurentPolynomial.T q_exp * Polynomial.toLaurent G * ↑uT
          = Polynomial.toLaurent G * (LaurentPolynomial.T q_exp * LaurentPolynomial.T (-q_exp)) := by
            rw [huT]; ring
        _ = Polynomial.toLaurent G := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    exact hassoc.irreducible hΨf_irred
  have hG_irred : Irreducible G := by
    refine ⟨hG_not_unit, ?_⟩
    intro a b hab
    have hab0 : G.coeff 0 = a.coeff 0 * b.coeff 0 := by
      rw [hab, Polynomial.mul_coeff_zero]
    have ha0_ne : a.coeff 0 ≠ 0 := fun h0 => hG0_ne (by rw [hab0, h0, zero_mul])
    have hb0_ne : b.coeff 0 ≠ 0 := fun h0 => hG0_ne (by rw [hab0, h0, mul_zero])
    have hLa : Polynomial.toLaurent G = Polynomial.toLaurent a * Polynomial.toLaurent b := by
      rw [hab, map_mul]
    rcases htoLaurentG_irred.isUnit_or_isUnit hLa with hua | hub
    · left
      rcases hua with ⟨uL, huL⟩
      have hex : ∃ (Q : Polynomial R₀) (n : ℕ),
          (↑uL⁻¹ : LaurentPolynomial R₀) =
            Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ)) := by
        induction (↑uL⁻¹ : LaurentPolynomial R₀) using LaurentPolynomial.induction_on_mul_T with
        | mul_T Q n => exact ⟨Q, n, rfl⟩
      rcases hex with ⟨Q, n, hinv_eq⟩
      have hmulL : Polynomial.toLaurent a * (↑uL⁻¹ : LaurentPolynomial R₀) = 1 := by
        rw [← huL]
        exact Units.mul_inv uL
      rw [hinv_eq] at hmulL
      have hclear : Polynomial.toLaurent ((1 : Polynomial R₀) * Polynomial.X ^ n) =
          Polynomial.toLaurent (a * Q) := by
        rw [one_mul, Polynomial.toLaurent_X_pow, map_mul]
        have h1 := congrArg (fun z => z * LaurentPolynomial.T (n : ℤ)) hmulL
        rw [one_mul, mul_assoc, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
          LaurentPolynomial.T_zero, mul_one] at h1
        exact h1.symm
      exact isUnit_iff_dvd_one.mpr
        (dvd_of_mul_X_pow_eq_mul ha0_ne (Polynomial.toLaurent_injective hclear))
    · right
      rcases hub with ⟨uL, huL⟩
      have hex : ∃ (Q : Polynomial R₀) (n : ℕ),
          (↑uL⁻¹ : LaurentPolynomial R₀) =
            Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ)) := by
        induction (↑uL⁻¹ : LaurentPolynomial R₀) using LaurentPolynomial.induction_on_mul_T with
        | mul_T Q n => exact ⟨Q, n, rfl⟩
      rcases hex with ⟨Q, n, hinv_eq⟩
      have hmulL : Polynomial.toLaurent b * (↑uL⁻¹ : LaurentPolynomial R₀) = 1 := by
        rw [← huL]
        exact Units.mul_inv uL
      rw [hinv_eq] at hmulL
      have hclear : Polynomial.toLaurent ((1 : Polynomial R₀) * Polynomial.X ^ n) =
          Polynomial.toLaurent (b * Q) := by
        rw [one_mul, Polynomial.toLaurent_X_pow, map_mul]
        have h1 := congrArg (fun z => z * LaurentPolynomial.T (n : ℤ)) hmulL
        rw [one_mul, mul_assoc, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
          LaurentPolynomial.T_zero, mul_one] at h1
        exact h1.symm
      exact isUnit_iff_dvd_one.mpr
        (dvd_of_mul_X_pow_eq_mul hb0_ne (Polynomial.toLaurent_injective hclear))
  have hG_prime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG_irred
  have hG_primeIdeal : (Ideal.span ({G} : Set (Polynomial R₀))).IsPrime :=
    (Ideal.span_singleton_prime hG_prime.ne_zero).mpr hG_prime
  -- 5. Form S = Polynomial R₀ / (G) (Noetherian domain!) and u = \bar{X} ∈ S (nonzero non-unit)
  let IG : Ideal (Polynomial R₀) := Ideal.span ({G} : Set (Polynomial R₀))
  have : IG.IsPrime := hG_primeIdeal
  let S := Polynomial R₀ ⧸ IG
  let u : S := Ideal.Quotient.mk IG Polynomial.X
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hmem : (Polynomial.X : Polynomial R₀) ∈ IG := Ideal.Quotient.eq_zero_iff_mem.mp hu0
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨H, hXH⟩
    have h1 : (1 : Polynomial R₀) * Polynomial.X ^ 1 = G * H := by
      rw [one_mul, pow_one]
      exact hXH
    exact hG_not_unit (isUnit_iff_dvd_one.mpr (dvd_of_mul_X_pow_eq_mul hG0_ne h1))
  have hu_not_unit : ¬ IsUnit u := by
    rintro ⟨uS, huS⟩
    obtain ⟨A, hA⟩ := Ideal.Quotient.mk_surjective (↑uS⁻¹ : S)
    have hmk1 : Ideal.Quotient.mk IG (Polynomial.X * A) = Ideal.Quotient.mk IG 1 := by
      rw [map_mul, map_one]
      change u * Ideal.Quotient.mk IG A = 1
      rw [hA, ← huS]
      exact Units.mul_inv uS
    have hmem : Polynomial.X * A - 1 ∈ IG := Ideal.Quotient.eq.mp hmk1
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨H, hGH⟩
    have hcoeff0 : (Polynomial.X * A - 1).coeff 0 = (G * H).coeff 0 := by rw [hGH]
    have h1_c0 : (1 : Polynomial R₀).coeff 0 = 1 := by simp
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
      zero_sub, h1_c0, Polynomial.mul_coeff_zero, hG0] at hcoeff0
    apply hf_const_not_unit
    exact isUnit_iff_exists_inv.mpr ⟨-H.coeff 0, by rw [mul_neg, ← hcoeff0, neg_neg]⟩
  -- 6. Embed S ↪ M' := LaurentPolynomial R₀ / (Ψ f) and transport back via Ψbar
  let If : Ideal (LaurentPoly K d) := Ideal.span ({f} : Set (LaurentPoly K d))
  let IΨf : Ideal (LaurentPolynomial R₀) := Ideal.span ({Ψ f} : Set (LaurentPolynomial R₀))
  have hIΨf_eq_map : IΨf = If.map (Ψ : LaurentPoly K d →+* LaurentPolynomial R₀) := by
    dsimp only [If, IΨf]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let Ψbar : PrincipalAlgModule K d f ≃+* (LaurentPolynomial R₀ ⧸ IΨf) :=
    Ideal.quotientEquiv If IΨf Ψ hIΨf_eq_map
  have htoLG_mem_IΨf : Polynomial.toLaurent G ∈ IΨf := by
    rw [Ideal.mem_span_singleton, hΨf]
    refine ⟨LaurentPolynomial.T (-q_exp), ?_⟩
    calc
      Polynomial.toLaurent G =
          Polynomial.toLaurent G * (LaurentPolynomial.T q_exp * LaurentPolynomial.T (-q_exp)) := by
            rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = LaurentPolynomial.T q_exp * Polynomial.toLaurent G * LaurentPolynomial.T (-q_exp) := by
            ring
  let ι : S →+* (LaurentPolynomial R₀ ⧸ IΨf) :=
    Ideal.Quotient.lift IG ((Ideal.Quotient.mk IΨf).comp Polynomial.toLaurent) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.comp_apply, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr htoLG_mem_IΨf]
      ring)
  have hι_inj : Function.Injective ι := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro s hs
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hmem : Polynomial.toLaurent p ∈ IΨf :=
      Ideal.Quotient.eq_zero_iff_mem.mp hs
    rw [Ideal.mem_span_singleton, hΨf] at hmem
    rcases hmem with ⟨L, hL⟩
    have hexL : ∃ (Q : Polynomial R₀) (n : ℕ),
        L * LaurentPolynomial.T q_exp =
          Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ)) := by
      induction (L * LaurentPolynomial.T q_exp) using LaurentPolynomial.induction_on_mul_T with
      | mul_T Q n => exact ⟨Q, n, rfl⟩
    rcases hexL with ⟨Q, n, hLQ⟩
    have hL' : Polynomial.toLaurent p =
        Polynomial.toLaurent G * (Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ))) := by
      calc
        Polynomial.toLaurent p = Polynomial.toLaurent G * (L * LaurentPolynomial.T q_exp) := by
          linear_combination hL
        _ = _ := by rw [hLQ]
    have hclear : Polynomial.toLaurent (p * Polynomial.X ^ n) =
        Polynomial.toLaurent (G * Q) := by
      rw [map_mul, Polynomial.toLaurent_X_pow, map_mul]
      have h1 := congrArg (fun z => z * LaurentPolynomial.T (n : ℤ)) hL'
      rwa [mul_assoc, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
        LaurentPolynomial.T_zero, mul_one] at h1
    have hdvd : G ∣ p := dvd_of_mul_X_pow_eq_mul hG0_ne (Polynomial.toLaurent_injective hclear)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
  -- 7. Build the ascending subgroup chain N_sub : ℤ → AddSubgroup (PrincipalAlgModule K d f)
  let t_mk : ℤ → (LaurentPolynomial R₀ ⧸ IΨf) :=
    fun m => Ideal.Quotient.mk IΨf (LaurentPolynomial.T m)
  have ht_add : ∀ m₁ m₂ : ℤ, t_mk (m₁ + m₂) = t_mk m₁ * t_mk m₂ := by
    intro m₁ m₂
    dsimp only [t_mk]
    rw [LaurentPolynomial.T_add, map_mul]
  have ht_zero : t_mk 0 = 1 := by
    dsimp only [t_mk]
    rw [LaurentPolynomial.T_zero, map_one]
  have ht_nat : ∀ n : ℕ, t_mk (n : ℤ) = ι (u ^ n) := by
    intro n
    dsimp only [t_mk]
    rw [← Polynomial.toLaurent_X_pow, map_pow, map_pow, map_pow]
    rfl
  let N'_sub : ℤ → AddSubgroup (LaurentPolynomial R₀ ⧸ IΨf) := fun m =>
    { carrier := {x | t_mk m * x ∈ Set.range ι}
      zero_mem' := ⟨0, by rw [map_zero]; ring⟩
      add_mem' := by
        rintro x y ⟨sx, hsx⟩ ⟨sy, hsy⟩
        exact ⟨sx + sy, by rw [map_add, hsx, hsy]; ring⟩
      neg_mem' := by
        rintro x ⟨sx, hsx⟩
        exact ⟨-sx, by rw [map_neg, hsx]; ring⟩ }
  let N_sub : ℤ → AddSubgroup (PrincipalAlgModule K d f) :=
    fun m => (N'_sub m).comap Ψbar.toAddMonoidHom
  have hN_mono : Monotone N_sub := by
    intro m₁ m₂ hm a ha
    rcases ha with ⟨s₁, hs₁⟩
    let k : ℕ := (m₂ - m₁).toNat
    have hm₂_eq : m₂ = (k : ℤ) + m₁ := by omega
    have hs₁' : ι s₁ = t_mk m₁ * Ψbar a := hs₁
    refine ⟨u ^ k * s₁, ?_⟩
    change ι (u ^ k * s₁) = t_mk m₂ * Ψbar a
    calc
      ι (u ^ k * s₁) = ι (u ^ k) * ι s₁ := map_mul ι _ _
      _ = t_mk (k : ℤ) * (t_mk m₁ * Ψbar a) := by rw [← ht_nat k, hs₁']
      _ = (t_mk (k : ℤ) * t_mk m₁) * Ψbar a := by ring
      _ = t_mk m₂ * Ψbar a := by rw [← ht_add, hm₂_eq]
  have hN_exhaust : ∀ a : PrincipalAlgModule K d f, ∃ m : ℤ, a ∈ N_sub m := by
    intro a
    obtain ⟨L, hL⟩ := Ideal.Quotient.mk_surjective (Ψbar a)
    have hex : ∃ (p : Polynomial R₀) (n : ℕ),
        L = Polynomial.toLaurent p * LaurentPolynomial.T (-(n : ℤ)) := by
      induction L using LaurentPolynomial.induction_on_mul_T with
      | mul_T p n => exact ⟨p, n, rfl⟩
    rcases hex with ⟨p, n, rfl⟩
    refine ⟨(n : ℤ), Ideal.Quotient.mk IG p, ?_⟩
    change ι (Ideal.Quotient.mk IG p) = t_mk (n : ℤ) * Ψbar a
    rw [← hL]
    dsimp only [t_mk, ι]
    rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, ← map_mul]
    congr 1
    rw [mul_comm (LaurentPolynomial.T (n : ℤ)), LaurentPolynomial.mul_T_assoc,
      neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  have hN_inter : ∀ a : PrincipalAlgModule K d f,
      (∀ m : ℕ, 1 ≤ m → a ∈ N_sub (-(m : ℤ))) → a = 0 := by
    intro a hall
    have ha0 : a ∈ N_sub 0 := hN_mono (by omega : -((1 : ℕ) : ℤ) ≤ 0) (hall 1 le_rfl)
    rcases ha0 with ⟨s₀, hs₀⟩
    have hs₀' : ι s₀ = t_mk 0 * Ψbar a := hs₀
    have hs₀_eq : ι s₀ = Ψbar a := by
      rw [ht_zero] at hs₀'
      linear_combination hs₀'
    have hdvd_all : ∀ m : ℕ, 1 ≤ m → u ^ m ∣ s₀ := by
      intro m hm
      rcases hall m hm with ⟨s_m, hsm⟩
      refine ⟨s_m, hι_inj ?_⟩
      have hsm' : ι s_m = t_mk (-(m : ℤ)) * Ψbar a := hsm
      calc
        ι s₀ = (1 : LaurentPolynomial R₀ ⧸ IΨf) * Ψbar a := by rw [hs₀_eq]; ring
        _ = (t_mk (m : ℤ) * t_mk (-(m : ℤ))) * Ψbar a := by
              rw [← ht_add, add_neg_cancel, ht_zero]
        _ = t_mk (m : ℤ) * (t_mk (-(m : ℤ)) * Ψbar a) := by ring
        _ = t_mk (m : ℤ) * ι s_m := by rw [← hsm']
        _ = ι (u ^ m * s_m) := by rw [ht_nat m, map_mul]
    have hs₀_zero : s₀ = 0 := theorem_4_b_krull_intersection u hu_ne hu_not_unit s₀ hdvd_all
    apply Ψbar.injective
    rw [← hs₀_eq, hs₀_zero, map_zero, map_zero]
  have hN_cov : ∀ (v : Fin d → ℤ) (m : ℤ) (a : PrincipalAlgModule K d f),
      Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : K)) * a ∈ N_sub (m - φ v) ↔
        a ∈ N_sub m := by
    intro v m a
    let w' : Fin (d - 1) → ℤ := fun c => (B v) ⟨c.val, by omega⟩
    let c_pos : S := Ideal.Quotient.mk IG (Polynomial.C (AddMonoidAlgebra.single w' (1 : K)))
    let c_neg : S := Ideal.Quotient.mk IG (Polynomial.C (AddMonoidAlgebra.single (-w') (1 : K)))
    have hc_mul : c_pos * c_neg = 1 := by
      dsimp only [c_pos, c_neg]
      rw [← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul, add_neg_cancel]
      rfl
    have hΨ_single :
        Ψbar (Ideal.Quotient.mk If (AddMonoidAlgebra.single v (1 : K))) =
          ι c_pos * t_mk (φ v) := by
      change Ideal.Quotient.mk IΨf (Ψ (AddMonoidAlgebra.single v (1 : K))) = _
      have h1 : Ψ (AddMonoidAlgebra.single v (1 : K)) =
          eSplit (AddMonoidAlgebra.single (B v) (1 : K)) := by
        change eSplit (AddMonoidAlgebra.mapDomainRingEquiv K B
          (AddMonoidAlgebra.single v (1 : K))) = _
        rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
      rw [h1, heSplit_single (B v), ← hBφ v, map_mul]
      congr 1
      dsimp only [ι, c_pos]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.toLaurent_C]
    have hmul_eq :
        t_mk (m - φ v) * Ψbar (Ideal.Quotient.mk If (AddMonoidAlgebra.single v (1 : K)) * a) =
          ι c_pos * (t_mk m * Ψbar a) := by
      rw [map_mul, hΨ_single]
      calc
        t_mk (m - φ v) * (ι c_pos * t_mk (φ v) * Ψbar a)
          = ι c_pos * ((t_mk (m - φ v) * t_mk (φ v)) * Ψbar a) := by ring
        _ = ι c_pos * (t_mk m * Ψbar a) := by
              rw [← ht_add, sub_add_cancel]
    change t_mk (m - φ v) * Ψbar (Ideal.Quotient.mk If (AddMonoidAlgebra.single v (1 : K)) * a) ∈
        Set.range ι ↔ t_mk m * Ψbar a ∈ Set.range ι
    rw [hmul_eq]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨c_neg * s, ?_⟩
      calc
        ι (c_neg * s) = ι c_neg * (ι c_pos * (t_mk m * Ψbar a)) := by rw [map_mul, hs]
        _ = (ι c_neg * ι c_pos) * (t_mk m * Ψbar a) := by ring
        _ = (1 : LaurentPolynomial R₀ ⧸ IΨf) * (t_mk m * Ψbar a) := by
              rw [← map_mul, mul_comm c_neg c_pos, hc_mul, map_one]
        _ = t_mk m * Ψbar a := by ring
    · rintro ⟨s, hs⟩
      exact ⟨c_pos * s, by rw [map_mul, hs]⟩
  -- 8. Apply principalAlg_chain_reduction
  intro Y mY μY hprobY TY π hπ optA f_obs hf_obs f_tilde hf_tilde hf_obs_eq hf_zero
  exact principalAlg_chain_reduction hHK hMST (by omega) hk f φ N_sub hN_mono hN_exhaust
    hN_inter hN_cov P l hφ μY TY π hπ optA f_obs hf_obs f_tilde hf_tilde hf_obs_eq hf_zero

/-! ### Ledrappier's three-dot system: Haar measure, zero `ℤ^2`-entropy, and polynomial squares -/

section Ledrappier

local instance instContinuousAddZMod2 : ContinuousAdd (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

local instance instContinuousNegZMod2 : ContinuousNeg (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

local instance instTopAddGroupZMod2 : IsTopologicalAddGroup (ZMod 2) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

@[ext]
lemma ledrappier_ext {x y : LedrappierSpace} (h : ∀ v, x.1 v = y.1 v) : x = y :=
  Subtype.ext (funext h)

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  revert c; decide

lemma isClosedEmbedding_ledrappier_coe :
    Topology.IsClosedEmbedding (fun x : LedrappierSpace => x.1) := by
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
  have hrange :
      Set.range (fun x : LedrappierSpace => x.1) =
        ⋂ v : Fin 2 → ℤ,
          {x : (Fin 2 → ℤ) → ZMod 2 |
            x v + x (v + Pi.single 0 1) + x (v + Pi.single 1 1) = 0} := by
    ext x
    simp [LedrappierSpace]
  rw [hrange]
  have hc : ∀ w : Fin 2 → ℤ, Continuous (fun x : (Fin 2 → ℤ) → ZMod 2 => x w) :=
    fun w => continuous_apply w
  refine isClosed_iInter fun v => ?_
  exact isClosed_eq
    (((hc v).add (hc (v + Pi.single 0 1))).add (hc (v + Pi.single 1 1)))
    continuous_const

instance instT2Ledrappier : T2Space LedrappierSpace :=
  isClosedEmbedding_ledrappier_coe.isEmbedding.t2Space

instance instCompactLedrappier : CompactSpace LedrappierSpace :=
  isClosedEmbedding_ledrappier_coe.compactSpace

instance instSecondCountableLedrappier : SecondCountableTopology LedrappierSpace :=
  isClosedEmbedding_ledrappier_coe.isEmbedding.secondCountableTopology

instance instTopAddGroupLedrappier : IsTopologicalAddGroup LedrappierSpace :=
  have hind : Topology.IsInducing (fun x : LedrappierSpace => x.1) := ⟨rfl⟩
  { continuous_add := by
      rw [hind.continuous_iff]
      refine continuous_pi fun v => ?_
      change Continuous (fun p : LedrappierSpace × LedrappierSpace => p.1.1 v + p.2.1 v)
      exact (((continuous_apply v).comp hind.continuous).comp continuous_fst).add
        (((continuous_apply v).comp hind.continuous).comp continuous_snd)
    continuous_neg := by
      rw [hind.continuous_iff]
      refine continuous_pi fun v => ?_
      change Continuous (fun x : LedrappierSpace => -(x.1 v))
      exact ((continuous_apply v).comp hind.continuous).neg }

/-- Normalized probability Haar measure on `LedrappierSpace`. -/
def ledrappierHaar : Measure LedrappierSpace :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts LedrappierSpace)

instance instIsAddHaarLedrappierHaar : ledrappierHaar.IsAddHaarMeasure := by
  dsimp [ledrappierHaar]
  infer_instance

instance instIsProbLedrappierHaar : IsProbabilityMeasure ledrappierHaar := by
  constructor
  have h1 : ledrappierHaar
      ((⊤ : TopologicalSpace.PositiveCompacts LedrappierSpace) : Set LedrappierSpace) = 1 :=
    Measure.addHaarMeasure_self
  rwa [TopologicalSpace.PositiveCompacts.coe_top] at h1

instance instRegularLedrappierHaar : ledrappierHaar.Regular := by
  dsimp [ledrappierHaar]
  infer_instance

lemma continuous_ledrappierShift (w : Fin 2 → ℤ) : Continuous (ledrappierShift w) := by
  have hind : Topology.IsInducing (fun x : LedrappierSpace => x.1) := ⟨rfl⟩
  rw [hind.continuous_iff]
  refine continuous_pi fun v => ?_
  change Continuous (fun x : LedrappierSpace => x.1 (v + w))
  exact (continuous_apply (v + w)).comp hind.continuous

lemma ledrappierShift_zero (x : LedrappierSpace) : ledrappierShift 0 x = x := by
  ext v
  change x.1 (v + 0) = x.1 v
  rw [add_zero]

lemma ledrappierShift_add (w₁ w₂ : Fin 2 → ℤ) (x : LedrappierSpace) :
    ledrappierShift (w₁ + w₂) x = ledrappierShift w₁ (ledrappierShift w₂ x) := by
  ext v
  change x.1 (v + (w₁ + w₂)) = x.1 (v + w₁ + w₂)
  rw [add_assoc]

/-- `ledrappierShift w` as an additive group homomorphism. -/
def ledrappierShiftHom (w : Fin 2 → ℤ) : LedrappierSpace →+ LedrappierSpace where
  toFun := ledrappierShift w
  map_zero' := by ext v; rfl
  map_add' _ _ := by ext v; rfl

lemma ledrappierShift_surjective (w : Fin 2 → ℤ) :
    Function.Surjective (ledrappierShift w) := by
  intro x
  refine ⟨ledrappierShift (-w) x, ?_⟩
  rw [← ledrappierShift_add, add_neg_cancel, ledrappierShift_zero]

/-- The measure-preserving `ℤ^2`-action on `(LedrappierSpace, ledrappierHaar)`. -/
def ledrappierZrAction : ZrAction 2 LedrappierSpace ledrappierHaar where
  act := ledrappierShift
  act_zero := ledrappierShift_zero
  act_add := ledrappierShift_add
  mp w := by
    change MeasurePreserving (ledrappierShiftHom w) ledrappierHaar ledrappierHaar
    exact (ledrappierShiftHom w).measurePreserving
      (continuous_ledrappierShift w) (ledrappierShift_surjective w) rfl

/-! #### General nilsequence Cesàro convergence from `[Leibman]` -/

lemma nilsequence_cesaro_converges (hLeib : LeibmanPolyInput) (w : ℕ → ℂ)
    (hw : IsAnyNilsequence w) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) := by
  rcases hw with ⟨s, _, hw_nil⟩
  have hbasic : ∀ u : ℕ → ℂ, BasicNilsequence s u →
      ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N u (fun _ => 1)) atTop (𝓝 L) := by
    intro u hu
    rcases hu with
      ⟨d, N, tN, hT2, hSC, hChart, hGrp, hLie, Γ, hDisc, hNil, hComp, F, τ, x₀, _, hu_eq⟩
    let g : ℤ → N := fun n => τ ^ n
    have hg : IsPolyGroupSeq g := by
      refine ⟨1, fun _ => τ, fun _ => Polynomial.X, fun n => ?_⟩
      simp [g]
    obtain ⟨L, hL⟩ := @hLeib d N tN hT2 hSC hChart hGrp hLie Γ hDisc hNil hComp g hg F x₀
    refine ⟨L, ?_⟩
    refine hL.congr' (Eventually.of_forall fun M => ?_)
    dsimp only [weightedAvg, g]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mul_one, hu_eq]
    have hn1 : (1 : ℤ) ≤ n := (Finset.mem_Icc.mp hn).1
    have hnat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast, hnat]
  have hcauchy : CauchySeq (fun N : ℕ => weightedAvg N w (fun _ => 1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨u, hu_basic, hu_approx⟩ := hw_nil (ε / 3) (by positivity)
    obtain ⟨Lu, hLu⟩ := hbasic u hu_basic
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hLu.cauchySeq (ε / 3) (by positivity)
    refine ⟨max 1 N₀, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    have happrox_avg : ∀ M : ℕ, 1 ≤ M →
        dist (weightedAvg M w (fun _ => 1)) (weightedAvg M u (fun _ => 1)) ≤ ε / 3 := by
      intro M hM
      rw [dist_eq_norm]
      have hdiff : weightedAvg M w (fun _ => 1) - weightedAvg M u (fun _ => 1) =
          (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), (w n.toNat - u n.toNat) := by
        simp only [weightedAvg, mul_one, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      calc
        (M : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), (w n.toNat - u n.toNat)‖
          ≤ (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), ‖w n.toNat - u n.toNat‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMpos.le)
        _ ≤ (M : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (M : ℤ), (ε / 3) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_)
              (inv_nonneg.mpr hMpos.le)
            have hn1 : 1 ≤ n.toNat := by
              have := (Finset.mem_Icc.mp hn).1
              omega
            exact hu_approx n.toNat hn1
        _ = ε / 3 := by
            rw [Finset.sum_const, Int.card_Icc]
            have hcard : ((M : ℤ) + 1 - 1).toNat = M := by omega
            rw [hcard, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul]
    have h1 := happrox_avg M₁ ((le_max_left 1 N₀).trans hM₁)
    have h2 := hN₀ M₁ ((le_max_right 1 N₀).trans hM₁) M₂ ((le_max_right 1 N₀).trans hM₂)
    have h3 := happrox_avg M₂ ((le_max_left 1 N₀).trans hM₂)
    calc
      dist (weightedAvg M₁ w (fun _ => 1)) (weightedAvg M₂ w (fun _ => 1))
        ≤ dist (weightedAvg M₁ w (fun _ => 1)) (weightedAvg M₁ u (fun _ => 1)) +
            dist (weightedAvg M₁ u (fun _ => 1)) (weightedAvg M₂ u (fun _ => 1)) +
            dist (weightedAvg M₂ u (fun _ => 1)) (weightedAvg M₂ w (fun _ => 1)) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [dist_comm (weightedAvg M₂ u _) (weightedAvg M₂ w _)]
          linarith
      _ = ε := by ring
  exact cauchySeq_tendsto_of_complete hcauchy

/-! #### Identification of `LedrappierSpace` with `PrincipalAlgDual (ZMod 2) 2 (1 + u_0 + u_1)` -/

def ledE0 : Fin 2 → ℤ := Pi.single 0 1
def ledE1 : Fin 2 → ℤ := Pi.single 1 1

/-- The defining Laurent polynomial `1 + u_0 + u_1` of Ledrappier's three-dot system. -/
def fLed : LaurentPoly (ZMod 2) 2 :=
  1 + AddMonoidAlgebra.single ledE0 1 + AddMonoidAlgebra.single ledE1 1

/-- Evaluation of a Laurent polynomial in `ZMod 2[u_0^{±1}, u_1^{±1}]` against `x : (Fin 2 → ℤ) → ZMod 2`. -/
def evalZMod2Poly (x : (Fin 2 → ℤ) → ZMod 2) : LaurentPoly (ZMod 2) 2 →+ ZMod 2 where
  toFun p := p.coeff.sum (fun v c => c * x v)
  map_zero' := by simp
  map_add' p q := by
    change (p.coeff + q.coeff).sum (fun v c => c * x v) = _
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma evalZMod2Poly_single (x : (Fin 2 → ℤ) → ZMod 2) (v : Fin 2 → ℤ) (c : ZMod 2) :
    evalZMod2Poly x (AddMonoidAlgebra.single v c) = c * x v := by
  change (Finsupp.single v c).sum (fun w d => d * x w) = c * x v
  exact Finsupp.sum_single_index (zero_mul _)

lemma evalZMod2Poly_vanishes_on_ideal (x : LedrappierSpace)
    (p : LaurentPoly (ZMod 2) 2)
    (hp : p ∈ Ideal.span ({fLed} : Set (LaurentPoly (ZMod 2) 2))) :
    evalZMod2Poly x.1 p = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add q₁ q₂ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, add_zero]
  | single v c =>
    have hexp : fLed * AddMonoidAlgebra.single v c =
        AddMonoidAlgebra.single v c +
          AddMonoidAlgebra.single (v + ledE0) c +
          AddMonoidAlgebra.single (v + ledE1) c := by
      dsimp only [fLed]
      have h1 : (1 : LaurentPoly (ZMod 2) 2) = AddMonoidAlgebra.single 0 1 := rfl
      rw [h1, add_mul, add_mul, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [add_comm]
    rw [hexp, map_add, map_add, evalZMod2Poly_single, evalZMod2Poly_single, evalZMod2Poly_single]
    have hrel := x.2 v
    change x.1 v + x.1 (v + ledE0) + x.1 (v + ledE1) = 0 at hrel
    calc
      c * x.1 v + c * x.1 (v + ledE0) + c * x.1 (v + ledE1)
        = c * (x.1 v + x.1 (v + ledE0) + x.1 (v + ledE1)) := by ring
      _ = 0 := by rw [hrel, mul_zero]

/-- Forward character attached to `x : LedrappierSpace`. -/
def ledToDualFun (x : LedrappierSpace) : PrincipalAlgDual (ZMod 2) 2 fLed :=
  QuotientAddGroup.lift (Ideal.span ({fLed} : Set (LaurentPoly (ZMod 2) 2))).toAddSubgroup
    ((ZMod.toAddCircle (N := 2)).comp (evalZMod2Poly x.1))
    (fun p hp => by
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      rw [evalZMod2Poly_vanishes_on_ideal x p hp, map_zero])

lemma ledToDualFun_mk_single (x : LedrappierSpace) (v : Fin 2 → ℤ) :
    ledToDualFun x (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : ZMod 2))) =
      ZMod.toAddCircle (x.1 v) := by
  change ZMod.toAddCircle (evalZMod2Poly x.1 (AddMonoidAlgebra.single v 1)) = _
  rw [evalZMod2Poly_single, one_mul]

lemma two_zsmul_principalAlgModule_zmod2 (a : PrincipalAlgModule (ZMod 2) 2 fLed) :
    (2 : ℕ) • a = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_nsmul]
  have h2 : (2 : ℕ) • p = 0 := by
    rw [two_nsmul]
    ext v
    exact zmod2_add_self (p.coeff v)
  rw [h2, map_zero]

lemma exists_zmod2_of_two_nsmul_eq_zero {z : AddCircle (1 : ℝ)} (hz : (2 : ℕ) • z = 0) :
    ZMod.toAddCircle (if z = 0 then (0 : ZMod 2) else 1) = z := by
  induction z using QuotientAddGroup.induction_on with
  | H r =>
    have h2r : (↑((2 : ℕ) • r) : AddCircle (1 : ℝ)) = 0 := by
      rwa [AddCircle.coe_nsmul]
    rw [AddCircle.coe_eq_zero_iff] at h2r
    rcases h2r with ⟨n, hn⟩
    rw [zsmul_one, nsmul_eq_mul, Nat.cast_ofNat] at hn
    have hr : r = (n : ℝ) / (2 : ℕ) := by linarith
    have hcast : ZMod.toAddCircle (n : ZMod 2) = (↑r : AddCircle (1 : ℝ)) := by
      rw [ZMod.toAddCircle_intCast, hr]
    rcases zmod2_eq_zero_or_one (n : ZMod 2) with h0 | h1
    · rw [h0, map_zero] at hcast
      simp [← hcast]
    · rw [h1] at hcast
      have hne0 : (↑r : AddCircle (1 : ℝ)) ≠ 0 := by
        rw [← hcast]
        simp
      simp [hne0, hcast]

/-- Inverse configuration attached to `χ : PrincipalAlgDual (ZMod 2) 2 fLed`. -/
def dualToLedFun (χ : PrincipalAlgDual (ZMod 2) 2 fLed) : LedrappierSpace :=
  ⟨fun v =>
      if χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v (1 : ZMod 2))) = 0 then 0 else 1,
   fun v => by
    dsimp only
    have hchar : ∀ w : Fin 2 → ℤ,
        ZMod.toAddCircle
          (if χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single w (1 : ZMod 2))) = 0
            then (0 : ZMod 2) else 1) =
          χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single w (1 : ZMod 2))) := by
      intro w
      apply exists_zmod2_of_two_nsmul_eq_zero
      rw [← map_nsmul, two_zsmul_principalAlgModule_zmod2, map_zero]
    rw [← ZMod.toAddCircle_eq_zero (N := 2), map_add, map_add, hchar, hchar, hchar,
      ← map_add, ← map_add, ← map_add, ← map_add]
    have hrel_mod :
        Ideal.Quotient.mk (Ideal.span ({fLed} : Set (LaurentPoly (ZMod 2) 2)))
          (AddMonoidAlgebra.single v 1 +
            AddMonoidAlgebra.single (v + Pi.single 0 1) 1 +
            AddMonoidAlgebra.single (v + Pi.single 1 1) 1) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨AddMonoidAlgebra.single v 1, ?_⟩
      dsimp only [fLed, ledE0, ledE1]
      have h1 : (1 : LaurentPoly (ZMod 2) 2) = AddMonoidAlgebra.single 0 1 := rfl
      rw [h1, add_mul, add_mul, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
      simp [add_comm]
    rw [hrel_mod, map_zero]⟩

/-- Topological group isomorphism `LedrappierSpace ≃+ PrincipalAlgDual (ZMod 2) 2 fLed`. -/
def ledDualAddEquiv : LedrappierSpace ≃+ PrincipalAlgDual (ZMod 2) 2 fLed where
  toFun := ledToDualFun
  invFun := dualToLedFun
  left_inv x := by
    ext v
    change (if ledToDualFun x (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v 1)) = 0
      then (0 : ZMod 2) else 1) = x.1 v
    simp only [ledToDualFun_mk_single, ZMod.toAddCircle_eq_zero]
    rcases zmod2_eq_zero_or_one (x.1 v) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv χ := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
    | single v c =>
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · rw [ledToDualFun_mk_single]
        change ZMod.toAddCircle
          (if χ (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v 1)) = 0
            then (0 : ZMod 2) else 1) = _
        apply exists_zmod2_of_two_nsmul_eq_zero
        rw [← map_nsmul, two_zsmul_principalAlgModule_zmod2, map_zero]
  map_add' x y := by
    ext a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [map_add, AddMonoidHom.add_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | single v c =>
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · simp only [AddMonoidHom.add_apply, ledToDualFun_mk_single]
        change ZMod.toAddCircle (x.1 v + y.1 v) = _
        exact map_add _ _ _

lemma continuous_ledDualAddEquiv : Continuous ledDualAddEquiv := by
  have hindDual : Topology.IsInducing
      (fun (χ : PrincipalAlgDual (ZMod 2) 2 fLed)
           (a : PrincipalAlgModule (ZMod 2) 2 fLed) => χ a) := ⟨rfl⟩
  have hindLed : Topology.IsInducing
      (fun x : LedrappierSpace => x.1) := ⟨rfl⟩
  rw [hindDual.continuous_iff]
  refine continuous_pi fun a => ?_
  dsimp only [Function.comp_apply]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using AddMonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero]
    exact continuous_const
  | add p₁ p₂ ih₁ ih₂ =>
    have heq : (fun x : LedrappierSpace =>
        ledDualAddEquiv x (Ideal.Quotient.mk _ (p₁ + p₂))) =
      fun x => ledDualAddEquiv x (Ideal.Quotient.mk _ p₁) +
        ledDualAddEquiv x (Ideal.Quotient.mk _ p₂) := by
      ext x
      simp [map_add]
    rw [heq]
    exact ih₁.add ih₂
  | single v c =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [AddMonoidAlgebra.single_zero, map_zero]
      exact continuous_const
    · have heq : (fun x : LedrappierSpace =>
          ledDualAddEquiv x (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v 1))) =
        (ZMod.toAddCircle (N := 2)) ∘ (fun x : LedrappierSpace => x.1 v) := by
        ext x
        exact ledToDualFun_mk_single x v
      rw [heq]
      exact continuous_of_discreteTopology.comp ((continuous_apply v).comp hindLed.continuous)

def ledDualHomeomorph : LedrappierSpace ≃ₜ PrincipalAlgDual (ZMod 2) 2 fLed :=
  continuous_ledDualAddEquiv.homeoOfEquivCompactToT2 (f := ledDualAddEquiv.toEquiv)

lemma measurePreserving_ledDualAddEquiv :
    MeasurePreserving ledDualAddEquiv ledrappierHaar (principalAlgHaar (ZMod 2) 2 fLed) :=
  ledDualAddEquiv.toAddMonoidHom.measurePreserving
    continuous_ledDualAddEquiv ledDualAddEquiv.surjective (by simp)

lemma measurePreserving_ledDualAddEquiv_symm :
    MeasurePreserving ledDualAddEquiv.symm (principalAlgHaar (ZMod 2) 2 fLed) ledrappierHaar :=
  ledDualAddEquiv.symm.toAddMonoidHom.measurePreserving
    ledDualHomeomorph.symm.continuous ledDualAddEquiv.symm.surjective (by simp)

lemma ledDualAddEquiv_equivariant (w : Fin 2 → ℤ) (x : LedrappierSpace) :
    ledDualAddEquiv (ledrappierShift w x) = principalAlgShift w (ledDualAddEquiv x) := by
  ext a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | single v c =>
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · change ledToDualFun (ledrappierShift w x)
          (Ideal.Quotient.mk _ (AddMonoidAlgebra.single v 1)) =
        ledToDualFun x
          (Ideal.Quotient.mk _ (AddMonoidAlgebra.single w 1) *
            Ideal.Quotient.mk _ (AddMonoidAlgebra.single v 1))
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, one_mul,
        ledToDualFun_mk_single, ledToDualFun_mk_single]
      change ZMod.toAddCircle (x.1 (v + w)) = ZMod.toAddCircle (x.1 (w + v))
      rw [add_comm]

/-! #### Irreducibility and adapted-basis decompositions of `fLed = 1 + u_0 + u_1` -/

/-- Coefficients `(1 + u_0, 1)` of `fLed` in `LaurentPoly (ZMod 2) 1`. -/
def ledCoeff : Fin 2 → LaurentPoly (ZMod 2) 1 :=
  fun j =>
    if j.val = 0 then
      (1 : LaurentPoly (ZMod 2) 1) +
        AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)
    else 1

lemma ledCoeff_one_unit : IsUnit (ledCoeff ⟨1, by omega⟩) := by
  change IsUnit (1 : LaurentPoly (ZMod 2) 1)
  exact isUnit_one

lemma ledCoeff_zero_ne : ledCoeff ⟨0, by omega⟩ ≠ 0 := by
  change ((1 : LaurentPoly (ZMod 2) 1) +
    AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)) ≠ 0
  intro h0
  have hne : (Pi.single 0 1 : Fin 1 → ℤ) ≠ 0 := by
    intro heq
    have := congrArg (fun f => f 0) heq
    simp at this
  have hadd0 : ((1 : LaurentPoly (ZMod 2) 1) +
      AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)).coeff 0 = 1 := by
    change (Finsupp.single (0 : Fin 1 → ℤ) (1 : ZMod 2) +
      Finsupp.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)) 0 = 1
    simp [Finsupp.single_eq_of_ne hne.symm]
  rw [h0] at hadd0
  exact zero_ne_one hadd0

lemma ledCoeff_zero_not_unit : ¬ IsUnit (ledCoeff ⟨0, by omega⟩) := by
  obtain ⟨hDom0, _, _⟩ := laurentPoly_domain_noetherian_ufd (ZMod 2) 0
  have : IsDomain (LaurentPoly (ZMod 2) 0) := hDom0
  let es0 := laurentPolySuccEquiv (ZMod 2) 0
  have hes0 : es0 (ledCoeff ⟨0, by omega⟩) =
      Polynomial.toLaurent (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)) := by
    change es0 ((1 : LaurentPoly (ZMod 2) 1) +
      AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)) = _
    rw [map_add, map_one, map_add, map_one, Polynomial.toLaurent_X, add_comm]
    congr 1
    change AddMonoidAlgebra.curryRingEquiv
      (AddMonoidAlgebra.mapDomainRingEquiv (ZMod 2) (splitFinSuccAddEquiv 0)
        (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2))) =
      LaurentPolynomial.T 1
    rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single,
      LaurentPolynomial.single_eq_C_mul_T]
    have hsplit : splitFinSuccAddEquiv 0 (Pi.single 0 1 : Fin 1 → ℤ) = (1, 0) := by
      ext
      · simp [splitFinSuccAddEquiv, Fin.last]
      · rename_i c; exact Fin.elim0 c
    rw [hsplit]
    change LaurentPolynomial.C (1 : LaurentPoly (ZMod 2) 0) * LaurentPolynomial.T 1 = _
    simp
  intro hu0
  have huL : IsUnit (es0 (ledCoeff ⟨0, by omega⟩)) := hu0.map es0
  rw [hes0] at huL
  rcases huL with ⟨uT, huT⟩
  have hex : ∃ (Q : Polynomial (LaurentPoly (ZMod 2) 0)) (n : ℕ),
      (↑uT⁻¹ : LaurentPolynomial (LaurentPoly (ZMod 2) 0)) =
        Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ)) := by
    induction (↑uT⁻¹ : LaurentPolynomial (LaurentPoly (ZMod 2) 0))
        using LaurentPolynomial.induction_on_mul_T with
    | mul_T Q n => exact ⟨Q, n, rfl⟩
  rcases hex with ⟨Q, n, hinv⟩
  have hmul : Polynomial.toLaurent (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)) *
      (↑uT⁻¹ : LaurentPolynomial (LaurentPoly (ZMod 2) 0)) = 1 := by
    rw [← huT]; exact Units.mul_inv uT
  rw [hinv] at hmul
  have hclear : Polynomial.toLaurent
      ((1 : Polynomial (LaurentPoly (ZMod 2) 0)) * Polynomial.X ^ n) =
      Polynomial.toLaurent ((Polynomial.X + 1) * Q) := by
    rw [one_mul, Polynomial.toLaurent_X_pow, map_mul]
    have h1 := congrArg (fun z => z * LaurentPolynomial.T (n : ℤ)) hmul
    rw [one_mul, mul_assoc, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
      LaurentPolynomial.T_zero, mul_one] at h1
    exact h1.symm
  have hc0 : (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)).coeff 0 ≠ 0 := by
    simp
  rcases dvd_of_mul_X_pow_eq_mul hc0 (Polynomial.toLaurent_injective hclear) with ⟨H, hH⟩
  have hX1_ne : (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)) ≠ 0 :=
    fun h => hc0 (by simp [h])
  have hH_ne : H ≠ 0 := fun h => by simp [h] at hH
  have hdeg0 : (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)).natDegree +
      H.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hX1_ne hH_ne, ← hH, Polynomial.natDegree_one]
  have hdeg1 : (Polynomial.X + 1 : Polynomial (LaurentPoly (ZMod 2) 0)).natDegree = 1 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_add_C 1
  omega

lemma fLed_irreducible : Irreducible fLed := by
  obtain ⟨hDom1, _, hUFD1⟩ := laurentPoly_domain_noetherian_ufd (ZMod 2) 1
  have : IsDomain (LaurentPoly (ZMod 2) 1) := hDom1
  have : UniqueFactorizationMonoid (LaurentPoly (ZMod 2) 1) := hUFD1
  let R₁ := LaurentPoly (ZMod 2) 1
  let es1 := laurentPolySuccEquiv (ZMod 2) 1
  let G₁ : Polynomial R₁ := Polynomial.X + Polynomial.C (ledCoeff ⟨0, by omega⟩)
  have hes1 : es1 fLed = Polynomial.toLaurent G₁ := by
    dsimp only [fLed, G₁]
    rw [map_add, map_add, map_one, map_add, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    have he0 : es1 (AddMonoidAlgebra.single ledE0 1) =
        LaurentPolynomial.C (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1) := by
      change AddMonoidAlgebra.curryRingEquiv
        (AddMonoidAlgebra.mapDomainRingEquiv (ZMod 2) (splitFinSuccAddEquiv 1)
          (AddMonoidAlgebra.single ledE0 (1 : ZMod 2))) = _
      rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single,
        LaurentPolynomial.single_eq_C_mul_T]
      have hs : splitFinSuccAddEquiv 1 ledE0 = (0, (Pi.single 0 1 : Fin 1 → ℤ)) := by
        ext
        · simp [splitFinSuccAddEquiv, ledE0, Fin.last]
        · rename_i c
          have hc0 : c = 0 := Subsingleton.elim c 0
          subst hc0
          simp [splitFinSuccAddEquiv, ledE0]
      rw [hs, LaurentPolynomial.T_zero, mul_one]
    have he1 : es1 (AddMonoidAlgebra.single ledE1 1) = LaurentPolynomial.T 1 := by
      change AddMonoidAlgebra.curryRingEquiv
        (AddMonoidAlgebra.mapDomainRingEquiv (ZMod 2) (splitFinSuccAddEquiv 1)
          (AddMonoidAlgebra.single ledE1 (1 : ZMod 2))) = _
      rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.curryRingEquiv_single,
        LaurentPolynomial.single_eq_C_mul_T]
      have hs : splitFinSuccAddEquiv 1 ledE1 = (1, 0) := by
        ext
        · simp [splitFinSuccAddEquiv, ledE1, Fin.last]
        · rename_i c
          have hc0 : c = 0 := Subsingleton.elim c 0
          subst hc0
          simp [splitFinSuccAddEquiv, ledE1]
      rw [hs]
      change LaurentPolynomial.C (1 : R₁) * LaurentPolynomial.T 1 = _
      simp
    rw [he0, he1]
    change (1 : LaurentPolynomial R₁) +
        LaurentPolynomial.C (AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1) +
        LaurentPolynomial.T 1 =
      LaurentPolynomial.T 1 +
        LaurentPolynomial.C ((1 : R₁) + AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) 1)
    rw [map_add, map_one]
    abel
  have hG₁_deg : G₁.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have hG₁_c0 : G₁.coeff 0 = ledCoeff ⟨0, by omega⟩ := by simp [G₁]
  have hG₁_c1 : G₁.coeff 1 = 1 := by simp [G₁]
  have hG₁_not_unit : ¬ IsUnit G₁ := by
    rintro ⟨uG, huG⟩
    have hmul1 : G₁ * (↑uG⁻¹ : Polynomial R₁) = 1 := by rw [← huG]; exact Units.mul_inv uG
    have hG₁_ne : G₁ ≠ 0 := fun h => ledCoeff_zero_ne (by rw [← hG₁_c0, h]; simp)
    have hdeg0 : G₁.natDegree + (↑uG⁻¹ : Polynomial R₁).natDegree = 0 := by
      rw [← Polynomial.natDegree_mul hG₁_ne (Units.ne_zero uG⁻¹), hmul1, Polynomial.natDegree_one]
    omega
  have hG₁_irred : Irreducible G₁ := by
    refine ⟨hG₁_not_unit, ?_⟩
    intro a b hab
    have hG₁_ne : G₁ ≠ 0 := fun h => ledCoeff_zero_ne (by rw [← hG₁_c0, h]; simp)
    have ha_ne : a ≠ 0 := fun h => hG₁_ne (by simp [hab, h])
    have hb_ne : b ≠ 0 := fun h => hG₁_ne (by simp [hab, h])
    have hdeg_sum : a.natDegree + b.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hG₁_deg]
    rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha0 | hb0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0] at hab ⊢
      have hc1 : (1 : R₁) = a.coeff 0 * b.coeff 1 := by
        rw [← hG₁_c1, hab, Polynomial.coeff_C_mul]
      exact (isUnit_iff_exists_inv.mpr ⟨b.coeff 1, hc1.symm⟩).map Polynomial.C
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0] at hab ⊢
      have hc1 : (1 : R₁) = b.coeff 0 * a.coeff 1 := by
        rw [← hG₁_c1, hab, mul_comm, Polynomial.coeff_C_mul]
      exact (isUnit_iff_exists_inv.mpr ⟨a.coeff 1, hc1.symm⟩).map Polynomial.C
  have htoLG₁_not_unit : ¬ IsUnit (Polynomial.toLaurent G₁) := by
    rintro ⟨uT, huT⟩
    have hex : ∃ (Q : Polynomial R₁) (n : ℕ),
        (↑uT⁻¹ : LaurentPolynomial R₁) =
          Polynomial.toLaurent Q * LaurentPolynomial.T (-(n : ℤ)) := by
      induction (↑uT⁻¹ : LaurentPolynomial R₁) using LaurentPolynomial.induction_on_mul_T with
      | mul_T Q n => exact ⟨Q, n, rfl⟩
    rcases hex with ⟨Q, n, hinv⟩
    have hmul : Polynomial.toLaurent G₁ * (↑uT⁻¹ : LaurentPolynomial R₁) = 1 := by
      rw [← huT]; exact Units.mul_inv uT
    rw [hinv] at hmul
    have hclear : Polynomial.toLaurent ((1 : Polynomial R₁) * Polynomial.X ^ n) =
        Polynomial.toLaurent (G₁ * Q) := by
      rw [one_mul, Polynomial.toLaurent_X_pow, map_mul]
      have h1 := congrArg (fun z => z * LaurentPolynomial.T (n : ℤ)) hmul
      rw [one_mul, mul_assoc, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
        LaurentPolynomial.T_zero, mul_one] at h1
      exact h1.symm
    have hc0_ne : G₁.coeff 0 ≠ 0 := by rw [hG₁_c0]; exact ledCoeff_zero_ne
    exact hG₁_not_unit
      (isUnit_iff_dvd_one.mpr (dvd_of_mul_X_pow_eq_mul hc0_ne (Polynomial.toLaurent_injective hclear)))
  have htoLG₁_irred : Irreducible (Polynomial.toLaurent G₁) :=
    (prime_toLaurent_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hG₁_irred)
      htoLG₁_not_unit).irreducible
  rw [← hes1] at htoLG₁_irred
  exact (MulEquiv.irreducible_iff es1.toMulEquiv).mp htoLG₁_irred

lemma led_sum_embed_eq_fLed :
    (∑ j : Fin 2,
      AddMonoidAlgebra.mapDomain (fun v : Fin 1 → ℤ =>
        fun c : Fin 2 => if h : c.val < 1 then v ⟨c.val, h⟩ else (j.val : ℤ))
        (ledCoeff j)) = fLed := by
  rw [Fin.sum_univ_two]
  change AddMonoidAlgebra.mapDomain _
      ((1 : LaurentPoly (ZMod 2) 1) +
        AddMonoidAlgebra.single (Pi.single 0 1 : Fin 1 → ℤ) (1 : ZMod 2)) +
      AddMonoidAlgebra.mapDomain _ (1 : LaurentPoly (ZMod 2) 1) =
    1 + AddMonoidAlgebra.single ledE0 1 + AddMonoidAlgebra.single ledE1 1
  have h1 : (1 : LaurentPoly (ZMod 2) 1) = AddMonoidAlgebra.single 0 1 := rfl
  rw [h1, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single]
  have hv00 : (fun c : Fin 2 => if h : c.val < 1 then (0 : Fin 1 → ℤ) ⟨c.val, h⟩ else (0 : ℤ)) =
      0 := by ext c; split_ifs <;> rfl
  have hv10 : (fun c : Fin 2 =>
      if h : c.val < 1 then (Pi.single 0 1 : Fin 1 → ℤ) ⟨c.val, h⟩ else (0 : ℤ)) = ledE0 := by
    ext c; fin_cases c <;> simp [ledE0]
  have hv01 : (fun c : Fin 2 => if h : c.val < 1 then (0 : Fin 1 → ℤ) ⟨c.val, h⟩ else (1 : ℤ)) =
      ledE1 := by
    ext c; fin_cases c <;> simp [ledE1]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  rw [hv00, hv10, hv01]
  rfl

/-- Single-slot reduction on any commuting extension `π : Y → LedrappierSpace` along one of
the three exposed-vertex homomorphisms `φ₁(v) = v_0`, `φ₂(v) = v_1`, `φ₃(v) = -(v_0 + v_1)`. -/
lemma ledrappier_reduction_along_hom
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {k : ℕ} (hk : 1 ≤ k)
    (φ : (Fin 2 → ℤ) →+ ℤ) (hφ_surj : Function.Surjective φ)
    (B : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (hBφ : ∀ v, φ v = (B v) 1)
    (q_exp : ℤ)
    (hf_eq : AddMonoidAlgebra.mapDomain B fLed =
      AddMonoidAlgebra.single (Pi.single 1 q_exp) (1 : ZMod 2) * fLed)
    (P : Fin k → PolyVec 2) (l : Fin k) (hφ : IsPolyTransverse P l φ)
    {Y : Type} [MeasurableSpace Y] (μY : Measure Y) [IsProbabilityMeasure μY]
    (TY : ZrAction 2 Y μY) (π : Y → LedrappierSpace)
    (hπ : IsCommutingExtension ledrappierZrAction TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (f_obs : Fin k → Y → ℂ) (hf_obs : ∀ m, MemLp (f_obs m) ⊤ μY)
    (f_tilde : LedrappierSpace → ℂ) (hf_tilde : MemLp f_tilde ⊤ ledrappierHaar)
    (hf_obs_eq : ∀ y, f_obs l y = f_tilde (π y))
    (hf_zero : ∫ z, f_tilde z ∂ledrappierHaar = 0) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f_obs y))
          atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f_obs y))
          atTop (𝓝 0)) := by
  have hf_eq' : AddMonoidAlgebra.mapDomain B fLed =
      AddMonoidAlgebra.single (Pi.single ⟨2 - 1, by omega⟩ q_exp) (1 : ZMod 2) *
      ∑ j : Fin (1 + 1),
        AddMonoidAlgebra.mapDomain (fun v : Fin (2 - 1) → ℤ =>
          fun c : Fin 2 => if h : c.val < 2 - 1 then v ⟨c.val, h⟩ else (j.val : ℤ))
          (ledCoeff j) := by
    rw [led_sum_embed_eq_fLed]
    exact hf_eq
  obtain ⟨μXf, hprobXf, hHaarXf, TXf, hTXf_act, hmain⟩ :=
    theorem_4_b_principal_algebraic hHK hMST (le_rfl : 2 ≤ 2) hk fLed fLed_irreducible
      φ hφ_surj B hBφ q_exp 1 le_rfl ledCoeff
      ledCoeff_one_unit ledCoeff_zero_ne ledCoeff_zero_not_unit hf_eq' P l hφ
  have hμXf_eq : μXf = principalAlgHaar (ZMod 2) 2 fLed := by
    have hmp := (AddMonoidHom.id (PrincipalAlgDual (ZMod 2) 2 fLed)).measurePreserving
      (μ := principalAlgHaar (ZMod 2) 2 fLed) (ν := μXf)
      continuous_id Function.surjective_id (by simp)
    simpa using hmp.map_eq.symm
  let π' : Y → PrincipalAlgDual (ZMod 2) 2 fLed := ledDualAddEquiv ∘ π
  have hmp_e : MeasurePreserving ledDualAddEquiv ledrappierHaar μXf := by
    rw [hμXf_eq]; exact measurePreserving_ledDualAddEquiv
  have hmp_esymm : MeasurePreserving ledDualAddEquiv.symm μXf ledrappierHaar := by
    rw [hμXf_eq]; exact measurePreserving_ledDualAddEquiv_symm
  have hπ' : IsCommutingExtension TXf TY π' :=
    { mp := hmp_e.comp hπ.mp
      equivariant := fun v y => by
        dsimp only [π', Function.comp_apply]
        rw [hπ.equivariant v y, hTXf_act]
        exact ledDualAddEquiv_equivariant v (π y) }
  let g_tilde : PrincipalAlgDual (ZMod 2) 2 fLed → ℂ := f_tilde ∘ ledDualAddEquiv.symm
  have hg_tilde_mem : MemLp g_tilde ⊤ μXf := hf_tilde.comp_measurePreserving hmp_esymm
  have hg_obs_eq : ∀ y, f_obs l y = g_tilde (π' y) := by
    intro y
    dsimp only [g_tilde, π', Function.comp_apply]
    rw [AddEquiv.symm_apply_apply]
    exact hf_obs_eq y
  have hg_zero : ∫ χ, g_tilde χ ∂μXf = 0 := by
    dsimp only [g_tilde, Function.comp_apply]
    rw [hmp_esymm.integral_comp ledDualHomeomorph.symm.measurableEmbedding f_tilde, hf_zero]
  exact hmain Y μY TY π' hπ' optA f_obs hf_obs g_tilde hg_tilde_mem hg_obs_eq hg_zero

/-! #### Zero `ℤ^2`-entropy of `LedrappierSpace` -/

lemma shannonEntropy_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX) :
    0 ≤ shannonEntropy μ P := by
  refine Finset.sum_nonneg fun i _ => ?_
  refine Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  have hle := measureReal_mono (Set.subset_univ (P.parts i)) (measure_ne_top μ Set.univ)
  rwa [probReal_univ] at hle

lemma shannonEntropy_congr_equiv {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    {μX : Measure X} {μY : Measure Y}
    {P : MeasPartition mX} {R : MeasPartition mY}
    (σ : Fin P.n ≃ Fin R.n) (hμ : ∀ i : Fin P.n, μX (P.parts i) = μY (R.parts (σ i))) :
    shannonEntropy μX P = shannonEntropy μY R := by
  unfold shannonEntropy
  exact Fintype.sum_equiv σ _ _ fun i => by rw [hμ i]

lemma ennreal_toReal_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞)
    (hg : ∀ i ∈ s, g i ≠ ⊤) :
    (∑ i ∈ s, g i).toReal = ∑ i ∈ s, (g i).toReal := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_ne : g a ≠ ⊤ := hg a (Finset.mem_insert_self a s)
    have hs_ne : (∑ i ∈ s, g i) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun i hi => (hg i (Finset.mem_insert_of_mem hi)).lt_top).ne
    rw [Finset.sum_insert ha, ENNReal.toReal_add ha_ne hs_ne,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma partition_sum_inter_left {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (P : MeasPartition mX) (s : Set X) (hs : MeasurableSet s) :
    (∑ i : Fin P.n, (μ (P.parts i ∩ s)).toReal) = (μ s).toReal := by
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin P.n)), P.parts i ∩ s) = s := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, P.cover, Set.univ_inter]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.n)))
      (fun i : Fin P.n => P.parts i ∩ s) :=
    fun i _ j _ hij => (P.disj hij).mono Set.inter_subset_left Set.inter_subset_left
  calc
    (∑ i : Fin P.n, (μ (P.parts i ∩ s)).toReal)
      = (μ (⋃ i ∈ (Finset.univ : Finset (Fin P.n)), P.parts i ∩ s)).toReal := by
          rw [measure_biUnion_finset hdisj (fun i _ => (P.meas i).inter hs),
            ennreal_toReal_finset_sum _ _ (fun _ _ => measure_ne_top μ _)]
    _ = (μ s).toReal := by rw [hunion]

lemma partition_sum_parts {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P : MeasPartition mX) :
    (∑ i : Fin P.n, (μ (P.parts i)).toReal) = 1 := by
  have := partition_sum_inter_left μ P Set.univ MeasurableSet.univ
  simpa [Set.inter_univ] using this

lemma sum_join_parts {X : Type*} {mX : MeasurableSpace X}
    (P Q : MeasPartition mX) {M : Type*} [AddCommMonoid M]
    (F : Set X → M) :
    (∑ pq : Fin (P.join Q).n, F ((P.join Q).parts pq)) =
      ∑ i : Fin P.n, ∑ j : Fin Q.n, F (P.parts i ∩ Q.parts j) := by
  dsimp only [MeasPartition.join]
  refine (Fintype.sum_equiv finProdFinEquiv.symm _
    (fun p : Fin P.n × Fin Q.n => F (P.parts p.1 ∩ Q.parts p.2))
    (fun _ => rfl)).trans ?_
  exact Fintype.sum_prod_type _

lemma shannonEntropy_join_eq_double_sum {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (P R : MeasPartition mX) :
    shannonEntropy μ (P.join R) =
      ∑ i : Fin P.n, ∑ j : Fin R.n, Real.negMulLog (μ (P.parts i ∩ R.parts j)).toReal := by
  unfold shannonEntropy
  exact sum_join_parts P R (fun s => Real.negMulLog (μ s).toReal)

lemma shannonEntropy_join_comm {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (P R : MeasPartition mX) :
    shannonEntropy μ (P.join R) = shannonEntropy μ (R.join P) := by
  rw [shannonEntropy_join_eq_double_sum, shannonEntropy_join_eq_double_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Set.inter_comm]

lemma shannonEntropy_join_assoc {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (P Q R : MeasPartition mX) :
    shannonEntropy μ ((P.join Q).join R) = shannonEntropy μ (P.join (Q.join R)) := by
  rw [shannonEntropy_join_eq_double_sum, shannonEntropy_join_eq_double_sum,
    sum_join_parts P Q (fun s => ∑ k : Fin R.n, Real.negMulLog (μ (s ∩ R.parts k)).toReal)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_join_parts Q R (fun s => Real.negMulLog (μ (P.parts i ∩ s)).toReal)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Set.inter_assoc]

lemma cond_shannonEntropy_eq {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P R : MeasPartition mX) :
    shannonEntropy μ (P.join R) - shannonEntropy μ R =
      ∑ j : Fin R.n, ∑ i : Fin P.n,
        (μ (R.parts j)).toReal *
          Real.negMulLog ((μ (P.parts i ∩ R.parts j)).toReal / (μ (R.parts j)).toReal) := by
  rw [shannonEntropy_join_eq_double_sum, Finset.sum_comm]
  unfold shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let rj := (μ (R.parts j)).toReal
  have hsum_p : (∑ i : Fin P.n, (μ (P.parts i ∩ R.parts j)).toReal) = rj :=
    partition_sum_inter_left μ P (R.parts j) (R.meas j)
  by_cases hr0 : rj = 0
  · have hp0 : ∀ i : Fin P.n, (μ (P.parts i ∩ R.parts j)).toReal = 0 := by
      have h0 : ∑ i ∈ Finset.univ, (μ (P.parts i ∩ R.parts j)).toReal = 0 :=
        hsum_p.trans hr0
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp h0
        i (Finset.mem_univ i)
    simp [rj, hr0, hp0]
  · have hterm : ∀ i : Fin P.n,
        Real.negMulLog (μ (P.parts i ∩ R.parts j)).toReal =
          ((μ (P.parts i ∩ R.parts j)).toReal / rj) * Real.negMulLog rj +
            rj * Real.negMulLog ((μ (P.parts i ∩ R.parts j)).toReal / rj) := by
      intro i
      have hmul : (μ (P.parts i ∩ R.parts j)).toReal =
          rj * ((μ (P.parts i ∩ R.parts j)).toReal / rj) :=
        (mul_div_cancel₀ _ hr0).symm
      conv_lhs => rw [hmul]
      exact Real.negMulLog_mul rj _
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum_p,
      div_self hr0, one_mul, add_sub_cancel_left]

lemma cond_shannonEntropy_nonneg {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P R : MeasPartition mX) :
    0 ≤ shannonEntropy μ (P.join R) - shannonEntropy μ R := by
  rw [cond_shannonEntropy_eq]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  refine mul_nonneg ENNReal.toReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_)
  by_cases hr0 : (μ (R.parts j)).toReal = 0
  · simp [hr0]
  · have hrpos : 0 < (μ (R.parts j)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
    rw [div_le_one hrpos]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)

lemma shannonEntropy_le_join_left {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P R : MeasPartition mX) :
    shannonEntropy μ P ≤ shannonEntropy μ (P.join R) := by
  rw [shannonEntropy_join_comm μ P R]
  linarith [cond_shannonEntropy_nonneg μ R P]

lemma cond_shannonEntropy_join_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (P R₁ R₂ : MeasPartition mX) :
    shannonEntropy μ (P.join (R₁.join R₂)) - shannonEntropy μ (R₁.join R₂) ≤
      shannonEntropy μ (P.join R₁) - shannonEntropy μ R₁ := by
  rw [cond_shannonEntropy_eq μ P (R₁.join R₂), cond_shannonEntropy_eq μ P R₁,
    sum_join_parts R₁ R₂ (fun s => ∑ i : Fin P.n,
      (μ s).toReal * Real.negMulLog ((μ (P.parts i ∩ s)).toReal / (μ s).toReal))]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  let r₁ := (μ (R₁.parts j)).toReal
  let r₁₂ : Fin R₂.n → ℝ := fun k => (μ (R₁.parts j ∩ R₂.parts k)).toReal
  let p₁₂ : Fin R₂.n → ℝ := fun k => (μ (P.parts i ∩ (R₁.parts j ∩ R₂.parts k))).toReal
  let p₁ := (μ (P.parts i ∩ R₁.parts j)).toReal
  have hr_sum : (∑ k : Fin R₂.n, r₁₂ k) = r₁ := by
    have := partition_sum_inter_left μ R₂ (R₁.parts j) (R₁.meas j)
    simpa only [r₁₂, r₁, Set.inter_comm (R₂.parts _)] using this
  have hp_sum : (∑ k : Fin R₂.n, p₁₂ k) = p₁ := by
    have := partition_sum_inter_left μ R₂ (P.parts i ∩ R₁.parts j)
      ((P.meas i).inter (R₁.meas j))
    convert this using 2 with k
    rw [Set.inter_comm (R₂.parts k), Set.inter_assoc]
  change (∑ k : Fin R₂.n, r₁₂ k * Real.negMulLog (p₁₂ k / r₁₂ k)) ≤
    r₁ * Real.negMulLog (p₁ / r₁)
  by_cases hr₁0 : r₁ = 0
  · have hr₁₂0 : ∀ k : Fin R₂.n, r₁₂ k = 0 := by
      intro k
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp
        (hr_sum.trans hr₁0) k (Finset.mem_univ k)
    simp [hr₁0, hr₁₂0]
  · have hr₁_pos : 0 < r₁ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr₁0)
    let w : Fin R₂.n → ℝ := fun k => r₁₂ k / r₁
    let z : Fin R₂.n → ℝ := fun k => if r₁₂ k = 0 then 0 else p₁₂ k / r₁₂ k
    have hw_nn : ∀ k ∈ (Finset.univ : Finset (Fin R₂.n)), 0 ≤ w k :=
      fun k _ => div_nonneg ENNReal.toReal_nonneg hr₁_pos.le
    have hw_sum : (∑ k ∈ (Finset.univ : Finset (Fin R₂.n)), w k) = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div, hr_sum, div_self hr₁0]
    have hz_mem : ∀ k ∈ (Finset.univ : Finset (Fin R₂.n)), z k ∈ Set.Ici (0 : ℝ) := by
      intro k _
      dsimp only [z, Set.mem_Ici]
      split_ifs
      · exact le_rfl
      · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hz_mem
    simp only [smul_eq_mul] at hjensen
    have hsum_wz : (∑ k : Fin R₂.n, w k * z k) = p₁ / r₁ := by
      rw [← hp_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [w, z]
      split_ifs with hk0
      · have hp0 : p₁₂ k = 0 := by
          have hle : p₁₂ k ≤ r₁₂ k :=
            ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
          linarith [ (ENNReal.toReal_nonneg : 0 ≤ p₁₂ k) ]
        simp [hk0, hp0]
      · field_simp [hk0, hr₁0]
    rw [hsum_wz] at hjensen
    have hmul_jensen := mul_le_mul_of_nonneg_left hjensen hr₁_pos.le
    rw [Finset.mul_sum] at hmul_jensen
    refine le_trans ?_ hmul_jensen
    refine Finset.sum_le_sum fun k _ => ?_
    dsimp only [w, z]
    split_ifs with hk0
    · simp [hk0]
    · apply le_of_eq
      field_simp [hr₁0]

lemma cond_shannonEntropy_joinAlongList_le
    {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : MPAction G X μ) (P R : MeasPartition mX) (L : List G) :
    shannonEntropy μ ((joinAlongList A P L).join (joinAlongList A R L)) -
      shannonEntropy μ (joinAlongList A R L) ≤
      (L.length : ℝ) * (shannonEntropy μ (P.join R) - shannonEntropy μ R) := by
  induction L with
  | nil =>
    have htriv : shannonEntropy μ
        ((MeasPartition.trivial mX).join (MeasPartition.trivial mX)) = 0 := by
      simp [shannonEntropy, MeasPartition.join, MeasPartition.trivial]
    have htriv2 : shannonEntropy μ (MeasPartition.trivial mX) = 0 := by
      simp [shannonEntropy, MeasPartition.trivial]
    simp [joinAlongList, htriv, htriv2]
  | cons g gs ih =>
    let Pg := P.comap (A.mp g).measurable
    let Pgs := joinAlongList A P gs
    let Rg := R.comap (A.mp g).measurable
    let Rgs := joinAlongList A R gs
    change shannonEntropy μ ((Pg.join Pgs).join (Rg.join Rgs)) -
        shannonEntropy μ (Rg.join Rgs) ≤
      (((gs.length + 1 : ℕ) : ℝ) * (shannonEntropy μ (P.join R) - shannonEntropy μ R))
    have heq2 :
        shannonEntropy μ (Rg.join (Pgs.join Rgs)) =
          shannonEntropy μ (Pgs.join (Rgs.join Rg)) := by
      calc
        shannonEntropy μ (Rg.join (Pgs.join Rgs))
          = shannonEntropy μ ((Pgs.join Rgs).join Rg) := shannonEntropy_join_comm μ _ _
        _ = shannonEntropy μ (Pgs.join (Rgs.join Rg)) := shannonEntropy_join_assoc μ _ _ _
    have heq1 :
        shannonEntropy μ ((Pg.join Pgs).join (Rg.join Rgs)) =
          shannonEntropy μ (Pg.join (Rg.join (Pgs.join Rgs))) := by
      rw [shannonEntropy_join_eq_double_sum μ (Pg.join Pgs) (Rg.join Rgs),
        shannonEntropy_join_eq_double_sum μ Pg (Rg.join (Pgs.join Rgs)),
        sum_join_parts Pg Pgs (fun s =>
          ∑ kl : Fin (Rg.join Rgs).n,
            Real.negMulLog (μ (s ∩ (Rg.join Rgs).parts kl)).toReal)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hLHS :
          (∑ j : Fin Pgs.n, ∑ kl : Fin (Rg.join Rgs).n,
            Real.negMulLog (μ ((Pg.parts i ∩ Pgs.parts j) ∩ (Rg.join Rgs).parts kl)).toReal) =
          ∑ j : Fin Pgs.n, ∑ k : Fin Rg.n, ∑ l : Fin Rgs.n,
            Real.negMulLog
              (μ ((Pg.parts i ∩ Pgs.parts j) ∩ (Rg.parts k ∩ Rgs.parts l))).toReal := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact sum_join_parts Rg Rgs (fun s =>
          Real.negMulLog (μ ((Pg.parts i ∩ Pgs.parts j) ∩ s)).toReal)
      have hRHS :
          (∑ kjl : Fin (Rg.join (Pgs.join Rgs)).n,
            Real.negMulLog (μ (Pg.parts i ∩ (Rg.join (Pgs.join Rgs)).parts kjl)).toReal) =
          ∑ k : Fin Rg.n, ∑ j : Fin Pgs.n, ∑ l : Fin Rgs.n,
            Real.negMulLog
              (μ (Pg.parts i ∩ (Rg.parts k ∩ (Pgs.parts j ∩ Rgs.parts l)))).toReal := by
        rw [sum_join_parts Rg (Pgs.join Rgs) (fun s =>
          Real.negMulLog (μ (Pg.parts i ∩ s)).toReal)]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact sum_join_parts Pgs Rgs (fun s =>
          Real.negMulLog (μ (Pg.parts i ∩ (Rg.parts k ∩ s))).toReal)
      rw [hLHS, hRHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_
      have hset :
          (Pg.parts i ∩ Pgs.parts j) ∩ (Rg.parts k ∩ Rgs.parts l) =
            Pg.parts i ∩ (Rg.parts k ∩ (Pgs.parts j ∩ Rgs.parts l)) := by
        ext x
        simp only [Set.mem_inter_iff]
        tauto
      rw [hset]
    have heq3 : shannonEntropy μ (Rg.join Rgs) = shannonEntropy μ (Rgs.join Rg) :=
      shannonEntropy_join_comm μ Rg Rgs
    have hmp_PgRg :
        shannonEntropy μ (Pg.join Rg) - shannonEntropy μ Rg =
          shannonEntropy μ (P.join R) - shannonEntropy μ R := by
      congr 1
      · rw [shannonEntropy_join_eq_double_sum, shannonEntropy_join_eq_double_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Pg, Rg, MeasPartition.comap]
        rw [← Set.preimage_inter,
          (A.mp g).measure_preimage ((P.meas i).inter (R.meas j)).nullMeasurableSet]
      · unfold shannonEntropy
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Rg, MeasPartition.comap]
        rw [(A.mp g).measure_preimage (R.meas j).nullMeasurableSet]
    have hstep1 :
        shannonEntropy μ (Pg.join (Rg.join (Pgs.join Rgs))) -
          shannonEntropy μ (Rg.join (Pgs.join Rgs)) ≤
          shannonEntropy μ (P.join R) - shannonEntropy μ R := by
      rw [← hmp_PgRg]
      exact cond_shannonEntropy_join_le μ Pg Rg (Pgs.join Rgs)
    have hstep2 :
        shannonEntropy μ (Pgs.join (Rgs.join Rg)) - shannonEntropy μ (Rgs.join Rg) ≤
          shannonEntropy μ (Pgs.join Rgs) - shannonEntropy μ Rgs :=
      cond_shannonEntropy_join_le μ Pgs Rgs Rg
    push_cast
    linarith

lemma shannonEntropy_le_log_of_nonempty_bound
    {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : MeasPartition mX)
    {M : ℕ} (_hM1 : 1 ≤ M)
    (hcard : ((Finset.univ : Finset (Fin R.n)).filter (fun j => (R.parts j).Nonempty)).card ≤ M) :
    shannonEntropy μ R ≤ Real.log (M : ℝ) := by
  let S : Finset (Fin R.n) := Finset.univ.filter (fun j => (R.parts j).Nonempty)
  have hzero_out : ∀ j ∉ S, (μ (R.parts j)).toReal = 0 := by
    intro j hj
    have hnot : ¬ (R.parts j).Nonempty := by
      simpa [S] using hj
    rw [Set.not_nonempty_iff_eq_empty.mp hnot, measure_empty, ENNReal.toReal_zero]
  have hsum_S : (∑ j ∈ S, (μ (R.parts j)).toReal) = 1 := by
    rw [← partition_sum_parts μ R]
    exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero_out j hj
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_S
    norm_num at hsum_S
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  have hent_S : shannonEntropy μ R = ∑ j ∈ S, Real.negMulLog (μ (R.parts j)).toReal := by
    unfold shannonEntropy
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    rw [hzero_out j hj, Real.negMulLog_zero]
  have hw_nn : ∀ j ∈ S, (0 : ℝ) ≤ (S.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hScard_pos.le
  have hw_sum : (∑ _j ∈ S, (S.card : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hScard_pos.ne']
  have hz_mem : ∀ j ∈ S, (μ (R.parts j)).toReal ∈ Set.Ici (0 : ℝ) :=
    fun _ _ => ENNReal.toReal_nonneg
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hz_mem
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_S, mul_one] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hScard_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hScard_pos.ne', one_mul] at hmul
  have hneg_inv : (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹) = Real.log (S.card : ℝ) := by
    unfold Real.negMulLog
    rw [Real.log_inv]
    field_simp [hScard_pos.ne']
  rw [hent_S]
  calc
    (∑ j ∈ S, Real.negMulLog (μ (R.parts j)).toReal)
      ≤ (S.card : ℝ) * Real.negMulLog ((S.card : ℝ)⁻¹) := hmul
    _ = Real.log (S.card : ℝ) := hneg_inv
    _ ≤ Real.log (M : ℝ) := Real.log_le_log hScard_pos (by exact_mod_cast hcard)

/-- Square box `[-K, K]^2` in `ℤ^2`. -/
def sqBox2 (K : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(K : ℤ)) (K : ℤ))

/-- Finite cylinder partition of `LedrappierSpace` on `sqBox2 K = [-K, K]^2`. -/
def ledCylPartition (K : ℕ) : MeasPartition instMeasLedrappier :=
  let Pat := (sqBox2 K) → ZMod 2
  let ev : Fin (Fintype.card Pat) ≃ Pat := (Fintype.equivFin Pat).symm
  { n := Fintype.card Pat
    parts := fun j => {x : LedrappierSpace | ∀ v : sqBox2 K, x.1 v.1 = ev j v}
    meas := fun j => by
      have hind : Topology.IsInducing
          (fun x : LedrappierSpace => x.1) := ⟨rfl⟩
      have hcl : IsClosed {x : LedrappierSpace | ∀ v : sqBox2 K, x.1 v.1 = ev j v} := by
        have heq : {x : LedrappierSpace | ∀ v : sqBox2 K, x.1 v.1 = ev j v} =
            ⋂ v : sqBox2 K, {x : LedrappierSpace | x.1 v.1 = ev j v} := by
          ext x; simp
        rw [heq]
        exact isClosed_iInter fun v =>
          isClosed_eq ((continuous_apply v.1).comp hind.continuous) continuous_const
      exact hcl.measurableSet
    disj := fun j₁ j₂ hj => Set.disjoint_left.mpr fun x hx₁ hx₂ =>
      hj (ev.injective (funext fun v => (hx₁ v).symm.trans (hx₂ v)))
    cover := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨ev.symm (fun v => x.1 v.1), fun v => ?_⟩
      simp }

lemma ledCylPartition_same_atom {K : ℕ} {x y : LedrappierSpace}
    (hxy : ∀ v ∈ sqBox2 K, x.1 v = y.1 v) :
    ∀ j : Fin (ledCylPartition K).n,
      x ∈ (ledCylPartition K).parts j ↔ y ∈ (ledCylPartition K).parts j := by
  intro j
  simp only [ledCylPartition, Set.mem_ofPred_eq]
  exact forall_congr' fun v => by rw [hxy v.1 v.2]

lemma joinAlongList_same_atom {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} (A : MPAction G X μ) (R : MeasPartition mX) (L : List G)
    {x y : X}
    (hxy : ∀ g ∈ L, ∀ j : Fin R.n, A.act g x ∈ R.parts j ↔ A.act g y ∈ R.parts j) :
    ∀ idx : Fin (joinAlongList A R L).n,
      x ∈ (joinAlongList A R L).parts idx ↔ y ∈ (joinAlongList A R L).parts idx := by
  induction L with
  | nil => intro idx; simp [joinAlongList, MeasPartition.trivial]
  | cons g gs ih =>
    intro idx
    dsimp only [joinAlongList, MeasPartition.join, MeasPartition.comap]
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage]
    rw [hxy g List.mem_cons_self _,
      ih (fun g' hg' => hxy g' (List.mem_cons_of_mem g hg')) _]

/-- Deterministic three-dot propagation on `LedrappierSpace`: agreement on the bottom row
`[-N - K, 2N + 3K] × {-K}` forces agreement on `[-N - K, N + K] × [-K, N + K]`. -/
lemma ledrappier_bottom_row_determines {N K : ℕ} {x y : LedrappierSpace}
    (hbot : ∀ a : ℤ, -(N : ℤ) - (K : ℤ) ≤ a → a ≤ 2 * (N : ℤ) + 3 * (K : ℤ) →
      x.1 (fun c => if c.val = 0 then a else -(K : ℤ)) =
        y.1 (fun c => if c.val = 0 then a else -(K : ℤ))) :
    ∀ u : Fin 2 → ℤ,
      -(N : ℤ) - (K : ℤ) ≤ u 0 → u 0 ≤ (N : ℤ) + (K : ℤ) →
      -(K : ℤ) ≤ u 1 → u 1 ≤ (N : ℤ) + (K : ℤ) →
      x.1 u = y.1 u := by
  have hrow : ∀ t : ℕ, t ≤ N + 2 * K →
      ∀ a : ℤ, -(N : ℤ) - (K : ℤ) ≤ a → a ≤ 2 * (N : ℤ) + 3 * (K : ℤ) - (t : ℤ) →
        x.1 (fun c => if c.val = 0 then a else -(K : ℤ) + (t : ℤ)) =
          y.1 (fun c => if c.val = 0 then a else -(K : ℤ) + (t : ℤ)) := by
    intro t
    induction t with
    | zero =>
      intro _ a ha1 ha2
      simpa using hbot a ha1 (by omega)
    | succ t ih =>
      intro ht a ha1 ha2
      let v : Fin 2 → ℤ := fun c => if c.val = 0 then a else -(K : ℤ) + (t : ℤ)
      have hv0 : v + Pi.single 0 1 =
          (fun c : Fin 2 => if c.val = 0 then a + 1 else -(K : ℤ) + (t : ℤ)) := by
        ext c; fin_cases c <;> simp [v]
      have hv1 : v + Pi.single 1 1 =
          (fun c : Fin 2 => if c.val = 0 then a else -(K : ℤ) + ((t + 1 : ℕ) : ℤ)) := by
        ext c; fin_cases c <;> simp [v]; ring
      have hrel_x := x.2 v
      have hrel_y := y.2 v
      rw [hv0, hv1] at hrel_x hrel_y
      have hx_next : x.1 (fun c => if c.val = 0 then a else -(K : ℤ) + ((t + 1 : ℕ) : ℤ)) =
          -(x.1 v + x.1 (fun c => if c.val = 0 then a + 1 else -(K : ℤ) + (t : ℤ))) := by
        linear_combination hrel_x
      have hy_next : y.1 (fun c => if c.val = 0 then a else -(K : ℤ) + ((t + 1 : ℕ) : ℤ)) =
          -(y.1 v + y.1 (fun c => if c.val = 0 then a + 1 else -(K : ℤ) + (t : ℤ))) := by
        linear_combination hrel_y
      rw [hx_next, hy_next]
      have ih1 := ih (by omega) a ha1 (by omega)
      have ih2 := ih (by omega) (a + 1) (by omega) (by omega)
      dsimp only [v]
      rw [ih1, ih2]
  intro u hu0_lo hu0_hi hu1_lo hu1_hi
  let t : ℕ := (u 1 + (K : ℤ)).toNat
  have ht_le : t ≤ N + 2 * K := by omega
  have ht_eq : -(K : ℤ) + (t : ℤ) = u 1 := by omega
  have hu_eq : u = (fun c : Fin 2 => if c.val = 0 then u 0 else -(K : ℤ) + (t : ℤ)) := by
    ext c; fin_cases c <;> simp [ht_eq]
  rw [hu_eq]
  exact hrow t ht_le (u 0) hu0_lo (by omega)

lemma ledCylPartition_box_entropy_bound (K N : ℕ) (_hN : 1 ≤ N) :
    shannonEntropy ledrappierHaar
      (joinAlongList ledrappierZrAction (ledCylPartition K) (folnerBoxZr 2 N).toList) ≤
      ((3 * N + 4 * K + 1 : ℕ) : ℝ) * Real.log 2 := by
  let J := joinAlongList ledrappierZrAction (ledCylPartition K) (folnerBoxZr 2 N).toList
  let M : ℕ := 3 * N + 4 * K + 1
  have hcard_le :
      ((Finset.univ : Finset (Fin J.n)).filter (fun idx => (J.parts idx).Nonempty)).card ≤
        2 ^ M := by
    let S := (Finset.univ : Finset (Fin J.n)).filter (fun idx => (J.parts idx).Nonempty)
    let traceFn : S → (Fin M → ZMod 2) := fun s i =>
      let x := ((Finset.mem_filter.mp s.2).2).some
      x.1 (fun c => if c.val = 0 then -(N : ℤ) - (K : ℤ) + (i.val : ℤ) else -(K : ℤ))
    have hinj : Function.Injective traceFn := by
      intro s₁ s₂ htr
      let x₁ := ((Finset.mem_filter.mp s₁.2).2).some
      let x₂ := ((Finset.mem_filter.mp s₂.2).2).some
      have hx₁ : x₁ ∈ J.parts s₁.1 := ((Finset.mem_filter.mp s₁.2).2).some_mem
      have hx₂ : x₂ ∈ J.parts s₂.1 := ((Finset.mem_filter.mp s₂.2).2).some_mem
      have hbot : ∀ a : ℤ, -(N : ℤ) - (K : ℤ) ≤ a → a ≤ 2 * (N : ℤ) + 3 * (K : ℤ) →
          x₁.1 (fun c => if c.val = 0 then a else -(K : ℤ)) =
            x₂.1 (fun c => if c.val = 0 then a else -(K : ℤ)) := by
        intro a ha1 ha2
        let i_nat : ℕ := (a - (-(N : ℤ) - (K : ℤ))).toNat
        have hi_lt : i_nat < M := by dsimp [M, i_nat]; omega
        have ha_eq : -(N : ℤ) - (K : ℤ) + (i_nat : ℤ) = a := by dsimp [i_nat]; omega
        have hfun := congrFun htr ⟨i_nat, hi_lt⟩
        simpa only [traceFn, x₁, x₂, ha_eq] using hfun
      have hsame_rect := ledrappier_bottom_row_determines (N := N) (K := K) hbot
      have hsame_J : ∀ idx : Fin J.n, x₁ ∈ J.parts idx ↔ x₂ ∈ J.parts idx := by
        refine joinAlongList_same_atom ledrappierZrAction (ledCylPartition K)
          (folnerBoxZr 2 N).toList ?_
        intro w hw
        have hw_box : w ∈ folnerBoxZr 2 N := Finset.mem_toList.mp hw
        have hw0 : w 0 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simpa [folnerBoxZr] using (Fintype.mem_piFinset.mp hw_box) 0
        have hw1 : w 1 ∈ Finset.Ico (0 : ℤ) (N : ℤ) := by
          simpa [folnerBoxZr] using (Fintype.mem_piFinset.mp hw_box) 1
        refine ledCylPartition_same_atom fun v hv => ?_
        have hv0 : v 0 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
          (Fintype.mem_piFinset.mp hv) 0
        have hv1 : v 1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
          (Fintype.mem_piFinset.mp hv) 1
        rw [Finset.mem_Icc] at hw0 hv0 hv1
        rw [Finset.mem_Ico] at hw1
        change x₁.1 (v + w) = x₂.1 (v + w)
        exact hsame_rect (v + w)
          (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      have hx₂_in_s₁ : x₂ ∈ J.parts s₁.1 := (hsame_J s₁.1).mp hx₁
      by_contra hne
      have hne_val : s₁.1 ≠ s₂.1 := fun hv => hne (Subtype.ext hv)
      exact Set.disjoint_left.mp (J.disj hne_val) hx₂_in_s₁ hx₂
    calc
      S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (Fin M → ZMod 2) := Fintype.card_le_of_injective traceFn hinj
      _ = 2 ^ M := by simp
  have h1le : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  calc
    shannonEntropy ledrappierHaar J ≤ Real.log ((2 ^ M : ℕ) : ℝ) :=
      shannonEntropy_le_log_of_nonempty_bound ledrappierHaar J h1le hcard_le
    _ = (M : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]

/-- Approximation of any Borel set in `LedrappierSpace` in symmetric difference by a set
constant on every atom of `ledCylPartition K` for sufficiently large `K`. -/
lemma exists_cyl_approx_of_measurableSet
    {A : Set LedrappierSpace} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (V : Set LedrappierSpace),
      MeasurableSet V ∧
      (∀ x y : LedrappierSpace, (∀ v ∈ sqBox2 K, x.1 v = y.1 v) → (x ∈ V ↔ y ∈ V)) ∧
      (ledrappierHaar (symmDiff A V)).toReal < δ := by
  let ε : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
  have hε_ne : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hδ)).ne'
  obtain ⟨C, hCA, hCco, hCcl, hAC⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top ledrappierHaar A) hε_ne
  obtain ⟨U, hCU, hUo, hUC_add⟩ := hCco.exists_isOpen_lt_add (μ := ledrappierHaar) hε_ne
  have hUC : ledrappierHaar (U \ C) < ε :=
    measure_sdiff_lt_of_lt_add hCcl.nullMeasurableSet hCU (measure_ne_top _ _) hUC_add
  rw [isOpen_induced_iff] at hUo
  rcases hUo with ⟨W, hWo, hUW⟩
  have hcyl : ∀ x : C, ∃ I : Finset (Fin 2 → ℤ),
      {y : LedrappierSpace | ∀ v ∈ I, y.1 v = x.1.1 v} ⊆ U := by
    intro x
    have hxU : x.1 ∈ U := hCU x.2
    rw [← hUW, Set.mem_preimage] at hxU
    obtain ⟨I, u_set, hu_in, hpi_sub⟩ := isOpen_pi_iff.mp hWo x.1.1 hxU
    refine ⟨I, fun y hy => ?_⟩
    rw [← hUW, Set.mem_preimage]
    apply hpi_sub
    intro v hv
    change y.1 v ∈ u_set v
    rw [hy v hv]
    exact (hu_in v hv).2
  choose I_fn hI_sub using hcyl
  have hopen_cyl : ∀ x : C,
      IsOpen {y : LedrappierSpace | ∀ v ∈ I_fn x, y.1 v = x.1.1 v} := by
    intro x
    have hind : Topology.IsInducing
        (fun x : LedrappierSpace => x.1) := ⟨rfl⟩
    have heq : {y : LedrappierSpace | ∀ v ∈ I_fn x, y.1 v = x.1.1 v} =
        ⋂ v ∈ I_fn x, {y : LedrappierSpace | y.1 v = x.1.1 v} := by
      ext y; simp
    rw [heq]
    exact (I_fn x).finite_toSet.isOpen_biInter fun v _ =>
      (isOpen_discrete ({x.1.1 v} : Set (ZMod 2))).preimage
        ((continuous_apply v).comp hind.continuous)
  have hcover_C : C ⊆ ⋃ x : C, {y : LedrappierSpace | ∀ v ∈ I_fn x, y.1 v = x.1.1 v} := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, fun _ _ => rfl⟩
  obtain ⟨F_sub, hF_cover⟩ := hCco.elim_finite_subcover
    (fun x : C => {y : LedrappierSpace | ∀ v ∈ I_fn x, y.1 v = x.1.1 v})
    hopen_cyl hcover_C
  let K : ℕ := F_sub.sup (fun x => (I_fn x).sup vecInfNorm)
  let V : Set LedrappierSpace :=
    ⋃ x ∈ F_sub, {y : LedrappierSpace | ∀ v ∈ I_fn x, y.1 v = x.1.1 v}
  have hV_open : IsOpen V :=
    isOpen_biUnion fun x _ => hopen_cyl x
  have hV_U : V ⊆ U := Set.iUnion₂_subset fun x _ => hI_sub x
  have hI_in_box : ∀ x ∈ F_sub, I_fn x ⊆ sqBox2 K := by
    intro x hx v hv
    have hv_norm : vecInfNorm v ≤ K :=
      (Finset.le_sup (f := vecInfNorm) hv).trans
        (Finset.le_sup (f := fun z : C => (I_fn z).sup vecInfNorm) hx)
    rw [sqBox2, Fintype.mem_piFinset]
    intro c
    have hc_le : (v c).natAbs ≤ K :=
      (Finset.le_sup (f := fun d : Fin 2 => (v d).natAbs) (Finset.mem_univ c)).trans hv_norm
    rw [Finset.mem_Icc]
    omega
  refine ⟨K, V, hV_open.measurableSet, ?_, ?_⟩
  · intro x y hxy
    simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine exists_congr fun z => exists_congr fun hz => forall_congr' fun v => ?_
    refine imp_congr_right fun hv => ?_
    rw [hxy v (hI_in_box z hz hv)]
  · have hsymm_sub : symmDiff A V ⊆ (A \ C) ∪ (U \ C) := by
      intro z hz
      rcases hz with ⟨hzA, hzV⟩ | ⟨hzV, hzA⟩
      · left; exact ⟨hzA, fun hzC => hzV (hF_cover hzC)⟩
      · right; exact ⟨hV_U hzV, fun hzC => hzA (hCA hzC)⟩
    have hlt_enn : ledrappierHaar (symmDiff A V) < ENNReal.ofReal δ := by
      calc
        ledrappierHaar (symmDiff A V)
          ≤ ledrappierHaar ((A \ C) ∪ (U \ C)) := measure_mono hsymm_sub
        _ ≤ ledrappierHaar (A \ C) + ledrappierHaar (U \ C) := measure_union_le _ _
        _ < ε + ε := ENNReal.add_lt_add hAC hUC
        _ = ENNReal.ofReal δ := by
          dsimp only [ε]
          rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
    have htr :=
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hlt_enn
    rwa [ENNReal.toReal_ofReal hδ.le] at htr

lemma ledrappier_zero_entropy (Q : MeasPartition instMeasLedrappier) :
    dynEntropyZr ledrappierZrAction Q = 0 := by
  let aseq : ℕ → ℝ := fun N =>
    ((folnerBoxZr 2 N).card : ℝ)⁻¹ *
      shannonEntropy ledrappierHaar
        (joinAlongList ledrappierZrAction Q (folnerBoxZr 2 N).toList)
  suffices hlim : Tendsto aseq atTop (𝓝 0) from hlim.liminf_eq
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hQn0 : Q.n = 0
  · refine ⟨1, fun N _ => ?_⟩
    have hcover := Q.cover
    have hemp : (⋃ i : Fin Q.n, Q.parts i) = ∅ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨i, _⟩; exact Nat.not_lt_zero i.val (hQn0 ▸ i.isLt)
    rw [hemp] at hcover
    exact (Set.univ_nonempty.ne_empty hcover.symm).elim
  have hQn_pos : (0 : ℝ) < (Q.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQn0
  let η : ℝ := ε / (4 * (Q.n : ℝ))
  have hη_pos : 0 < η := by positivity
  -- Uniform continuity of negMulLog at 0 and 1 gives θ ∈ (0, 1/2) with negMulLog < η near 0, 1
  have hcont0 : ContinuousAt Real.negMulLog 0 := Real.continuous_negMulLog.continuousAt
  have hcont1 : ContinuousAt Real.negMulLog 1 := Real.continuous_negMulLog.continuousAt
  obtain ⟨θ₀, hθ₀_pos, hθ₀⟩ := Metric.continuousAt_iff.mp hcont0 η hη_pos
  obtain ⟨θ₁, hθ₁_pos, hθ₁⟩ := Metric.continuousAt_iff.mp hcont1 η hη_pos
  let θ : ℝ := min (1 / 4) (min (θ₀ / 2) (θ₁ / 2))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (lt_min (half_pos hθ₀_pos) (half_pos hθ₁_pos))
  have hneg_small_zero : ∀ x : ℝ, 0 ≤ x → x ≤ θ → Real.negMulLog x < η := by
    intro x hx0 hxθ
    have hdist : dist x 0 < θ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      have : θ ≤ θ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have h := hθ₀ hdist
    rw [Real.negMulLog_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.negMulLog_nonneg hx0 (by
        have : θ ≤ 1 / 4 := min_le_left _ _
        linarith))] at h
    exact h
  have hneg_small_one : ∀ x : ℝ, 1 - θ ≤ x → x ≤ 1 → Real.negMulLog x < η := by
    intro x hx1 hx_le1
    have hdist : dist x 1 < θ₁ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      have : θ ≤ θ₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have h := hθ₁ hdist
    rw [Real.negMulLog_one, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.negMulLog_nonneg (by
        have : θ ≤ 1 / 4 := min_le_left _ _
        linarith) hx_le1)] at h
    exact h
  -- Approximate every atom Q.parts i by a cylinder-measurable set V_i within δ
  let δ : ℝ := θ * η / 2
  have hδ_pos : 0 < δ := by positivity
  choose K_fn V_fn hV_meas hV_cyl hV_diff using
    fun i : Fin Q.n => exists_cyl_approx_of_measurableSet (Q.meas i) hδ_pos
  let K : ℕ := Finset.univ.sup K_fn
  let R := ledCylPartition K
  have hV_cyl_K : ∀ (i : Fin Q.n) (j : Fin R.n),
      R.parts j ⊆ V_fn i ∨ Disjoint (R.parts j) (V_fn i) := by
    intro i j
    by_cases hne : (R.parts j ∩ V_fn i).Nonempty
    · left
      rcases hne with ⟨x₀, hx₀R, hx₀V⟩
      intro y hyR
      have hbox_sub : sqBox2 (K_fn i) ⊆ sqBox2 K := by
        intro v hv
        have hKi : K_fn i ≤ K := Finset.le_sup (Finset.mem_univ i)
        rw [sqBox2, Fintype.mem_piFinset] at hv ⊢
        intro c
        have hvc := Finset.mem_Icc.mp (hv c)
        rw [Finset.mem_Icc]
        omega
      have hagree : ∀ v ∈ sqBox2 (K_fn i), x₀.1 v = y.1 v := by
        intro v hv
        let vK : sqBox2 K := ⟨v, hbox_sub hv⟩
        exact (hx₀R vK).trans (hyR vK).symm
      exact (hV_cyl i x₀ y hagree).mp hx₀V
    · right
      rwa [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  -- Bound H(Q | R) = H(Q ∨ R) - H(R) ≤ ε / 2
  have hcond_le :
      shannonEntropy ledrappierHaar (Q.join R) - shannonEntropy ledrappierHaar R ≤ ε / 2 := by
    rw [cond_shannonEntropy_eq, Finset.sum_comm]
    have hper_i : ∀ i : Fin Q.n,
        (∑ j : Fin R.n,
          (ledrappierHaar (R.parts j)).toReal *
            Real.negMulLog
              ((ledrappierHaar (Q.parts i ∩ R.parts j)).toReal /
                (ledrappierHaar (R.parts j)).toReal)) ≤ 2 * η := by
      intro i
      let rj : Fin R.n → ℝ := fun j => (ledrappierHaar (R.parts j)).toReal
      let pij : Fin R.n → ℝ := fun j => (ledrappierHaar (Q.parts i ∩ R.parts j)).toReal
      let err_j : Fin R.n → ℝ :=
        fun j => (ledrappierHaar (symmDiff (Q.parts i) (V_fn i) ∩ R.parts j)).toReal
      have herr_sum : (∑ j : Fin R.n, err_j j) < δ := by
        have h1 : (∑ j : Fin R.n, err_j j) =
            (ledrappierHaar (symmDiff (Q.parts i) (V_fn i))).toReal := by
          have := partition_sum_inter_left ledrappierHaar R
            (symmDiff (Q.parts i) (V_fn i)) ((Q.meas i).symmDiff (hV_meas i))
          simpa only [err_j, Set.inter_comm (R.parts _)] using this
        rw [h1]
        exact hV_diff i
      have hterm_le : ∀ j : Fin R.n,
          rj j * Real.negMulLog (pij j / rj j) ≤ rj j * η + err_j j / θ := by
        intro j
        by_cases hr0 : rj j = 0
        · have : 0 ≤ err_j j / θ := div_nonneg ENNReal.toReal_nonneg hθ_pos.le
          simp [hr0, this]
        have hr_pos : 0 < rj j := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
        have hratio_nn : 0 ≤ pij j / rj j := div_nonneg ENNReal.toReal_nonneg hr_pos.le
        have hratio_le1 : pij j / rj j ≤ 1 := by
          rw [div_le_one hr_pos]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)
        have hneg_le1 : Real.negMulLog (pij j / rj j) ≤ 1 :=
          (Real.negMulLog_le_one_sub_self hratio_nn).trans (by linarith)
        rcases hV_cyl_K i j with hsub | hdisj
        · by_cases hbig : 1 - θ ≤ pij j / rj j
          · have hlt := hneg_small_one _ hbig hratio_le1
            have : 0 ≤ err_j j / θ := div_nonneg ENNReal.toReal_nonneg hθ_pos.le
            nlinarith
          · push Not at hbig
            have hdiff_sub : R.parts j \ Q.parts i ⊆ symmDiff (Q.parts i) (V_fn i) ∩ R.parts j := by
              intro z ⟨hzR, hzQ⟩
              exact ⟨Or.inr ⟨hsub hzR, hzQ⟩, hzR⟩
            have hmass_eq : rj j - pij j = (ledrappierHaar (R.parts j \ Q.parts i)).toReal := by
              have hsplit : R.parts j = (Q.parts i ∩ R.parts j) ∪ (R.parts j \ Q.parts i) := by
                ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
              have hdj : Disjoint (Q.parts i ∩ R.parts j) (R.parts j \ Q.parts i) :=
                Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1
              have hmu : ledrappierHaar (R.parts j) =
                  ledrappierHaar (Q.parts i ∩ R.parts j) +
                    ledrappierHaar (R.parts j \ Q.parts i) := by
                conv_lhs => rw [hsplit]
                exact measure_union hdj ((R.meas j).diff (Q.meas i))
              have htr := congrArg ENNReal.toReal hmu
              rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
              dsimp only [rj, pij]
              linarith
            have herr_ge : rj j * θ ≤ err_j j := by
              have h1 : rj j * θ < rj j - pij j := by
                nlinarith [mul_lt_mul_of_pos_left hbig hr_pos, div_mul_cancel₀ (pij j) hr0]
              have h2 : (ledrappierHaar (R.parts j \ Q.parts i)).toReal ≤ err_j j :=
                ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hdiff_sub)
              linarith
            have hrj_le : rj j * Real.negMulLog (pij j / rj j) ≤ err_j j / θ := by
              calc
                rj j * Real.negMulLog (pij j / rj j) ≤ rj j * 1 :=
                  mul_le_mul_of_nonneg_left hneg_le1 hr_pos.le
                _ = (rj j * θ) / θ := by rw [mul_one, mul_div_cancel_right₀ _ hθ_pos.ne']
                _ ≤ err_j j / θ := div_le_div_of_nonneg_right herr_ge hθ_pos.le
            have : 0 ≤ rj j * η := mul_nonneg hr_pos.le hη_pos.le
            linarith
        · by_cases hsmall : pij j / rj j ≤ θ
          · have hlt := hneg_small_zero _ hratio_nn hsmall
            have : 0 ≤ err_j j / θ := div_nonneg ENNReal.toReal_nonneg hθ_pos.le
            nlinarith
          · push Not at hsmall
            have hsub_err : Q.parts i ∩ R.parts j ⊆
                symmDiff (Q.parts i) (V_fn i) ∩ R.parts j := by
              intro z ⟨hzQ, hzR⟩
              exact ⟨Or.inl ⟨hzQ, Set.disjoint_left.mp hdisj hzR⟩, hzR⟩
            have hp_le_err : pij j ≤ err_j j :=
              ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_err)
            have herr_ge : rj j * θ ≤ err_j j := by
              have : rj j * θ < pij j := by
                have h1 := mul_lt_mul_of_pos_right hsmall hr_pos
                rw [div_mul_cancel₀ _ hr0, mul_comm] at h1
                exact h1
              linarith
            have hrj_le : rj j * Real.negMulLog (pij j / rj j) ≤ err_j j / θ := by
              calc
                rj j * Real.negMulLog (pij j / rj j) ≤ rj j * 1 :=
                  mul_le_mul_of_nonneg_left hneg_le1 hr_pos.le
                _ = (rj j * θ) / θ := by rw [mul_one, mul_div_cancel_right₀ _ hθ_pos.ne']
                _ ≤ err_j j / θ := div_le_div_of_nonneg_right herr_ge hθ_pos.le
            have : 0 ≤ rj j * η := mul_nonneg hr_pos.le hη_pos.le
            linarith
      calc
        (∑ j : Fin R.n, rj j * Real.negMulLog (pij j / rj j))
          ≤ ∑ j : Fin R.n, (rj j * η + err_j j / θ) := Finset.sum_le_sum fun j _ => hterm_le j
        _ = (∑ j : Fin R.n, rj j) * η + (∑ j : Fin R.n, err_j j) / θ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
        _ ≤ 1 * η + δ / θ := by
            rw [partition_sum_parts ledrappierHaar R]
            exact add_le_add le_rfl (div_le_div_of_nonneg_right herr_sum.le hθ_pos.le)
        _ ≤ 2 * η := by
            dsimp only [δ]
            have : (θ * η / 2) / θ = η / 2 := by field_simp [hθ_pos.ne']
            linarith
    calc
      (∑ i : Fin Q.n, ∑ j : Fin R.n,
          (ledrappierHaar (R.parts j)).toReal *
            Real.negMulLog
              ((ledrappierHaar (Q.parts i ∩ R.parts j)).toReal /
                (ledrappierHaar (R.parts j)).toReal))
        ≤ ∑ _i : Fin Q.n, (2 * η) := Finset.sum_le_sum fun i _ => hper_i i
      _ = (Q.n : ℝ) * (2 * η) := by simp [nsmul_eq_mul]
      _ = ε / 2 := by
        dsimp only [η]
        field_simp [hQn_pos.ne']
        ring
  -- Choose N₀ large enough that ((3N + 4K + 1) * log 2) / ((2N + 1) * N) < ε / 2
  let C_num : ℝ := ((4 * K + 4 : ℕ) : ℝ) * Real.log 2 + 1
  have hC_pos : 0 < C_num := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  let N₀ : ℕ := max 1 (Nat.ceil (2 * C_num / ε) + 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hcard_box : (folnerBoxZr 2 N).card = (2 * N + 1) * N := by
    simp only [folnerBoxZr, Fintype.card_piFinset, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    have h0 : ¬ (0 + 1 = 2) := by decide
    simp only [h0, ↓reduceIte, Int.card_Icc, Int.card_Ico, sub_zero]
    have hc1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    have hc2 : (N : ℤ).toNat = N := by omega
    rw [hc1, hc2]
  have hlen_list : (folnerBoxZr 2 N).toList.length = (2 * N + 1) * N := by
    rw [Finset.length_toList, hcard_box]
  have hbox_pos : (0 : ℝ) < (((folnerBoxZr 2 N).card : ℕ) : ℝ) := by
    rw [hcard_box]
    exact_mod_cast Nat.mul_pos (by omega) hN1
  have haseq_nn : 0 ≤ aseq N :=
    mul_nonneg (inv_nonneg.mpr hbox_pos.le) (shannonEntropy_nonneg _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg haseq_nn]
  let L := (folnerBoxZr 2 N).toList
  let QL := joinAlongList ledrappierZrAction Q L
  let RL := joinAlongList ledrappierZrAction R L
  have hQL_le :
      shannonEntropy ledrappierHaar QL ≤
        shannonEntropy ledrappierHaar RL +
          ((L.length : ℝ) *
            (shannonEntropy ledrappierHaar (Q.join R) - shannonEntropy ledrappierHaar R)) := by
    have h1 := shannonEntropy_le_join_left ledrappierHaar QL RL
    have h2 := cond_shannonEntropy_joinAlongList_le ledrappierZrAction Q R L
    linarith
  have hRL_le :
      ((folnerBoxZr 2 N).card : ℝ)⁻¹ * shannonEntropy ledrappierHaar RL < ε / 2 := by
    have hRL_ent := ledCylPartition_box_entropy_bound K N hN1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum_le : ((3 * N + 4 * K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (N : ℝ) * C_num := by
      have hnat_le : 3 * N + 4 * K + 1 ≤ N * (4 * K + 4) := by nlinarith
      have hreal_le : ((3 * N + 4 * K + 1 : ℕ) : ℝ) ≤ ((N * (4 * K + 4) : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      calc
        ((3 * N + 4 * K + 1 : ℕ) : ℝ) * Real.log 2
          ≤ ((N * (4 * K + 4) : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hreal_le hlog2_pos.le
        _ ≤ (N : ℝ) * C_num := by
            dsimp only [C_num]
            push_cast
            have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            linarith
    have hden_ge : (N : ℝ) * (N : ℝ) ≤ ((folnerBoxZr 2 N).card : ℝ) := by
      rw [hcard_box]
      push_cast
      nlinarith
    have hN_gt : 2 * C_num / ε < (N : ℝ) := by
      have hceil : 2 * C_num / ε < ((Nat.ceil (2 * C_num / ε) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.le_ceil (2 * C_num / ε)]
      exact lt_of_lt_of_le hceil (by exact_mod_cast ((le_max_right 1 _).trans hN))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    calc
      ((folnerBoxZr 2 N).card : ℝ)⁻¹ * shannonEntropy ledrappierHaar RL
        ≤ ((folnerBoxZr 2 N).card : ℝ)⁻¹ * ((N : ℝ) * C_num) :=
          mul_le_mul_of_nonneg_left (hRL_ent.trans hnum_le) (inv_nonneg.mpr hbox_pos.le)
      _ ≤ ((N : ℝ) * (N : ℝ))⁻¹ * ((N : ℝ) * C_num) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact inv_anti₀ (mul_pos hN_pos hN_pos) hden_ge
      _ = C_num / (N : ℝ) := by field_simp [hN_pos.ne']
      _ < ε / 2 := by
          rw [div_lt_iff₀ hN_pos]
          have h1 := (div_lt_iff₀ hε).mp hN_gt
          nlinarith
  have hlen_card : (L.length : ℝ) = ((folnerBoxZr 2 N).card : ℝ) := by
    dsimp only [L]
    rw [Finset.length_toList]
  calc
    aseq N
      ≤ ((folnerBoxZr 2 N).card : ℝ)⁻¹ *
          (shannonEntropy ledrappierHaar RL +
            (L.length : ℝ) *
              (shannonEntropy ledrappierHaar (Q.join R) - shannonEntropy ledrappierHaar R)) :=
        mul_le_mul_of_nonneg_left hQL_le (inv_nonneg.mpr hbox_pos.le)
    _ = ((folnerBoxZr 2 N).card : ℝ)⁻¹ * shannonEntropy ledrappierHaar RL +
          (shannonEntropy ledrappierHaar (Q.join R) - shannonEntropy ledrappierHaar R) := by
        rw [mul_add, hlen_card, ← mul_assoc, inv_mul_cancel₀ hbox_pos.ne', one_mul]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hRL_le hcond_le
    _ = ε := add_halves ε

end Ledrappier

theorem theorem_4_b_ledrappier
    (hHK : HostKraCriterionInput) (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    (p₁ p₂ p₃ : Polynomial ℤ)
    (hp₁ : 1 ≤ p₁.natDegree) (hp₂ : 1 ≤ p₂.natDegree) (hp₃ : 1 ≤ p₃.natDegree)
    (h23_1 : (2 * p₃ - p₁).natDegree = max p₃.natDegree p₁.natDegree)
    (h23_2 : (2 * p₃ - p₂).natDegree = max p₃.natDegree p₂.natDegree) :
    let P : Fin 3 → PolyVec 2 := fun m c =>
      match m.val, c.val with
      | 0, 0 => p₁ | 0, 1 => 0
      | 1, 0 => 0  | 1, 1 => p₂
      | 2, 0 => p₃ | 2, 1 => p₃
      | _, _ => 0
    ∃ (μLed : Measure LedrappierSpace)
      (_ : IsProbabilityMeasure μLed) (_ : Measure.IsAddHaarMeasure μLed)
      (TLed : ZrAction 2 LedrappierSpace μLed),
      (∀ w x, TLed.act w x = ledrappierShift w x) ∧
      (∀ Q : MeasPartition instMeasLedrappier, dynEntropyZr TLed Q = 0) ∧
      (∀ (f : Fin 3 → LedrappierSpace → ℂ), (∀ m, MemLp (f m) ⊤ μLed) →
        ∀ᵐ x ∂μLed, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
          ∃ L : ℂ,
            Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
            Tendsto (fun N : ℕ => weightedAvg N w (polyProd TLed.act P f x))
              atTop (𝓝 (L * ∏ m : Fin 3, ∫ z, f m z ∂μLed))) ∧
      (∀ (Y : Type) [MeasurableSpace Y] (μY : Measure Y) [IsProbabilityMeasure μY]
        (TY : ZrAction 2 Y μY) (π : Y → LedrappierSpace)
        (_ : IsCommutingExtension TLed TY π)
        (optA : Option (AdmissibleCocycle TY P 2))
        (f : Fin 3 → Y → ℂ) (_ : ∀ m, MemLp (f m) ⊤ μY)
        (f₃_tilde : LedrappierSpace → ℂ) (_ : MemLp f₃_tilde ⊤ μLed)
        (_ : ∀ y, f 2 y = f₃_tilde (π y))
        (_ : ∫ z, f₃_tilde z ∂μLed = 0),
        ∀ᵐ y ∂μY,
          (∀ q : ℕ, 1 ≤ q →
            Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P 2 optA f y))
              atTop (𝓝 0)) ∧
          (∀ w : ℕ → ℂ, IsAnyNilsequence w →
            Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P 2 optA f y))
              atTop (𝓝 0))) := by
  intro P
  -- Shared setup of the exposed-vertex homomorphism (φ₃, B₃) for slot 2
  let φ₃ : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun v => -(v 0 + v 1)
      map_zero' := by simp
      map_add' := fun u v => by simp; ring }
  let B₃ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun v c => if c.val = 0 then v 0 else -(v 0 + v 1)
      invFun := fun v c => if c.val = 0 then v 0 else -(v 0 + v 1)
      left_inv := fun v => by ext c; fin_cases c <;> simp
      right_inv := fun v => by ext c; fin_cases c <;> simp
      map_add' := fun u v => by ext c; (fin_cases c <;> simp); ring }
  have hφ₃_surj : Function.Surjective φ₃ := fun m =>
    ⟨fun c => if c.val = 0 then -m else 0, by simp [φ₃]⟩
  have hB₃φ₃ : ∀ v, φ₃ v = (B₃ v) 1 := fun _ => rfl
  have hf_eq₃ : AddMonoidAlgebra.mapDomain B₃ fLed =
      AddMonoidAlgebra.single (Pi.single (1 : Fin 2) (-1 : ℤ)) (1 : ZMod 2) * fLed := by
    have hone : (1 : LaurentPoly (ZMod 2) 2) = AddMonoidAlgebra.single 0 1 := rfl
    dsimp only [fLed]
    rw [hone, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, mul_add, mul_add,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single]
    have hb0 : B₃ 0 = Pi.single (1 : Fin 2) (-1 : ℤ) + ledE1 := by
      ext c; fin_cases c <;> simp [B₃, ledE1]
    have hbe0 : B₃ ledE0 = Pi.single (1 : Fin 2) (-1 : ℤ) + ledE0 := by
      ext c; fin_cases c <;> simp [B₃, ledE0]
    have hbe1 : B₃ ledE1 = Pi.single (1 : Fin 2) (-1 : ℤ) + 0 := by
      ext c; fin_cases c <;> simp [B₃, ledE1]
    rw [hb0, hbe0, hbe1, mul_one]
    abel
  have hφ₃_trans : IsPolyTransverse P 2 φ₃ := by
    have hdeg2 : degPolyVec (P 2) = p₃.natDegree := by
      simp [degPolyVec, Fin.univ_succ, P]
    have hs0 : (Pi.single 0 1 : Fin 2 → ℤ) 0 + (Pi.single 0 1 : Fin 2 → ℤ) 1 = 1 := by
      simp
    have hs1 : (Pi.single 1 1 : Fin 2 → ℤ) 0 + (Pi.single 1 1 : Fin 2 → ℤ) 1 = 1 := by
      simp
    have hcomp2 : compHom φ₃ (P 2) = -(2 * p₃) := by
      simp only [compHom, Fin.sum_univ_two, φ₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk, P]
      rw [hs0, hs1]
      rw [Polynomial.C_neg, Polynomial.C_1]
      ext k
      simp [two_mul]
    have h2p₃_deg : (2 * p₃).natDegree = p₃.natDegree := by
      have h2 : (2 * p₃ : Polynomial ℤ) = Polynomial.C 2 * p₃ := by
        ext k; simp [two_mul]
      rw [h2, Polynomial.natDegree_C_mul (by norm_num)]
    refine ⟨by rw [hcomp2, Polynomial.natDegree_neg, h2p₃_deg, hdeg2], by rw [hdeg2]; exact hp₃, ?_⟩
    intro m hm
    have hm01 : m = 0 ∨ m = 1 := by fin_cases m <;> simp_all
    rcases hm01 with rfl | rfl
    · have hdeg20 : degPolyVec (P 2 - P 0) = max p₃.natDegree p₁.natDegree := by
        have hd : degPolyVec (P 2 - P 0) = max (p₃ - p₁).natDegree p₃.natDegree := by
          simp [degPolyVec, Fin.univ_succ, P]
        rw [hd]
        apply le_antisymm
        · exact max_le ((Polynomial.natDegree_sub_le p₃ p₁).trans le_rfl) (le_max_left _ _)
        · refine max_le (le_max_right _ _) ?_
          have hp₁_eq : p₁ = p₃ - (p₃ - p₁) := by ring
          calc
            p₁.natDegree = (p₃ - (p₃ - p₁)).natDegree := by rw [← hp₁_eq]
            _ ≤ max p₃.natDegree (p₃ - p₁).natDegree := Polynomial.natDegree_sub_le _ _
            _ = max (p₃ - p₁).natDegree p₃.natDegree := max_comm _ _
      have hcomp20 : compHom φ₃ (P 2 - P 0) = -(2 * p₃ - p₁) := by
        simp only [compHom, Fin.sum_univ_two, φ₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hs0, hs1]
        change Polynomial.C (-1) * (p₃ - p₁) + Polynomial.C (-1) * (p₃ - 0) = -(2 * p₃ - p₁)
        rw [Polynomial.C_neg, Polynomial.C_1]
        ext k; simp [two_mul]; ring
      rw [hcomp20, Polynomial.natDegree_neg, h23_1, hdeg20]
      exact ⟨rfl, le_max_of_le_left hp₃⟩
    · have hdeg21 : degPolyVec (P 2 - P 1) = max p₃.natDegree p₂.natDegree := by
        have hd : degPolyVec (P 2 - P 1) = max p₃.natDegree (p₃ - p₂).natDegree := by
          simp [degPolyVec, Fin.univ_succ, P]
        rw [hd]
        apply le_antisymm
        · exact max_le (le_max_left _ _) (Polynomial.natDegree_sub_le p₃ p₂)
        · refine max_le (le_max_left _ _) ?_
          have hp₂_eq : p₂ = p₃ - (p₃ - p₂) := by ring
          calc
            p₂.natDegree = (p₃ - (p₃ - p₂)).natDegree := by rw [← hp₂_eq]
            _ ≤ max p₃.natDegree (p₃ - p₂).natDegree := Polynomial.natDegree_sub_le _ _
      have hcomp21 : compHom φ₃ (P 2 - P 1) = -(2 * p₃ - p₂) := by
        simp only [compHom, Fin.sum_univ_two, φ₃, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [hs0, hs1]
        change Polynomial.C (-1) * (p₃ - 0) + Polynomial.C (-1) * (p₃ - p₂) = -(2 * p₃ - p₂)
        rw [Polynomial.C_neg, Polynomial.C_1]
        ext k; simp [two_mul]; ring
      rw [hcomp21, Polynomial.natDegree_neg, h23_2, hdeg21]
      exact ⟨rfl, le_max_of_le_left hp₃⟩
  refine ⟨ledrappierHaar, inferInstance, inferInstance, ledrappierZrAction,
    fun _ _ => rfl, ledrappier_zero_entropy, ?_, ?_⟩
  · -- Part (i): Full simultaneous-nilsequence 3-slot convergence on LedrappierSpace
    let φ₁ : (Fin 2 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 0
    let B₁ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
      { toFun := fun v c => if c.val = 0 then v 1 else v 0
        invFun := fun v c => if c.val = 0 then v 1 else v 0
        left_inv := fun v => by ext c; fin_cases c <;> simp
        right_inv := fun v => by ext c; fin_cases c <;> simp
        map_add' := fun u v => by ext c; fin_cases c <;> simp }
    have hφ₁_surj : Function.Surjective φ₁ := fun m =>
      ⟨fun c => if c.val = 0 then m else 0, rfl⟩
    have hB₁φ₁ : ∀ v, φ₁ v = (B₁ v) 1 := fun _ => rfl
    have hf_eq₁ : AddMonoidAlgebra.mapDomain B₁ fLed =
        AddMonoidAlgebra.single (Pi.single 1 0 : Fin 2 → ℤ) (1 : ZMod 2) * fLed := by
      have h1 : (Pi.single 1 0 : Fin 2 → ℤ) = 0 := by ext c; fin_cases c <;> simp
      have hone : AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : ZMod 2) = 1 := rfl
      rw [h1, hone, one_mul]
      dsimp only [fLed]
      rw [hone.symm, AddMonoidAlgebra.mapDomain_add, AddMonoidAlgebra.mapDomain_add,
        AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
        AddMonoidAlgebra.mapDomain_single]
      have hb0 : B₁ 0 = 0 := map_zero B₁
      have hbe0 : B₁ ledE0 = ledE1 := by ext c; fin_cases c <;> simp [B₁, ledE0, ledE1]
      have hbe1 : B₁ ledE1 = ledE0 := by ext c; fin_cases c <;> simp [B₁, ledE0, ledE1]
      rw [hb0, hbe0, hbe1, add_right_comm]
    let φ₂ : (Fin 2 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) 1
    let B₂ : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) := AddEquiv.refl (Fin 2 → ℤ)
    have hφ₂_surj : Function.Surjective φ₂ := fun m =>
      ⟨fun c => if c.val = 0 then 0 else m, rfl⟩
    have hB₂φ₂ : ∀ v, φ₂ v = (B₂ v) 1 := fun _ => rfl
    have hf_eq₂ : AddMonoidAlgebra.mapDomain B₂ fLed =
        AddMonoidAlgebra.single (Pi.single 1 0 : Fin 2 → ℤ) (1 : ZMod 2) * fLed := by
      have h1 : (Pi.single 1 0 : Fin 2 → ℤ) = 0 := by ext c; fin_cases c <;> simp
      have hone : AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 : ZMod 2) = 1 := rfl
      rw [h1, hone, one_mul]
      ext v
      simp [B₂]
    have hIdExt : IsCommutingExtension ledrappierZrAction ledrappierZrAction id :=
      ⟨MeasurePreserving.id ledrappierHaar, fun _ _ => rfl⟩
    intro f hf
    let c : Fin 3 → ℂ := fun m => ∫ z, f m z ∂ledrappierHaar
    let fz : Fin 3 → LedrappierSpace → ℂ := fun m z => f m z - c m
    have hfz_mem : ∀ m, MemLp (fz m) ⊤ ledrappierHaar :=
      fun m => (hf m).sub (memLp_const (c m))
    have hfz_zero : ∀ m, ∫ z, fz m z ∂ledrappierHaar = 0 := by
      intro m
      dsimp only [fz, c]
      rw [integral_sub ((hf m).integrable le_top) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    -- Term A: 3-slot product with slot 2 centered
    let fA : Fin 3 → LedrappierSpace → ℂ := fun m => if m = 2 then fz 2 else f m
    have hfA_mem : ∀ m, MemLp (fA m) ⊤ ledrappierHaar := by
      intro m; dsimp only [fA]; split_ifs with h <;> [exact hfz_mem 2; exact hf m]
    have haeA := ledrappier_reduction_along_hom hHK hMST (by decide : 1 ≤ 3)
      φ₃ hφ₃_surj B₃ hB₃φ₃ (-1) hf_eq₃ P 2 hφ₃_trans ledrappierHaar ledrappierZrAction id hIdExt
      none fA hfA_mem (fz 2) (hfz_mem 2) (fun _ => rfl) (hfz_zero 2)
    -- Remaining 2-slot average on P2 = (P 0, P 1)
    let P2 : Fin 2 → PolyVec 2 := fun m => if m.val = 0 then P 0 else P 1
    by_cases hdeg12 : p₂.natDegree ≤ p₁.natDegree
    · -- Subcase p₂.natDegree ≤ p₁.natDegree: peel slot 0 with φ₁, then slot 1 with φ₂
      have hφ₁_trans2 : IsPolyTransverse P2 0 φ₁ := by
        have hdeg0 : degPolyVec (P2 0) = p₁.natDegree := by
          simp [degPolyVec, Fin.univ_succ, P2, P]
        have hcomp0 : compHom φ₁ (P2 0) = p₁ := by
          simp [compHom, Fin.sum_univ_two, φ₁, P2, P]
        refine ⟨by rw [hcomp0, hdeg0], by rw [hdeg0]; exact hp₁, ?_⟩
        intro m hm
        have hm1 : m = 1 := by fin_cases m <;> simp_all
        subst hm1
        have hdeg01 : degPolyVec (P2 0 - P2 1) = p₁.natDegree := by
          have hd : degPolyVec (P2 0 - P2 1) = max p₁.natDegree p₂.natDegree := by
            simp [degPolyVec, Fin.univ_succ, P2, P]
          rw [hd, max_eq_left hdeg12]
        have hcomp01 : compHom φ₁ (P2 0 - P2 1) = p₁ := by
          simp only [compHom, Fin.sum_univ_two, φ₁, Pi.evalAddMonoidHom_apply]
          change Polynomial.C 1 * (p₁ - 0) + Polynomial.C 0 * (0 - p₂) = p₁
          simp
        rw [hcomp01, hdeg01]
        exact ⟨rfl, hp₁⟩
      let fB : Fin 2 → LedrappierSpace → ℂ := fun m => if m = 0 then fz 0 else f 1
      have hfB_mem : ∀ m, MemLp (fB m) ⊤ ledrappierHaar := by
        intro m; dsimp only [fB]; split_ifs <;> [exact hfz_mem 0; exact hf 1]
      have haeB := ledrappier_reduction_along_hom hHK hMST (by decide : 1 ≤ 2)
        φ₁ hφ₁_surj B₁ hB₁φ₁ 0 hf_eq₁ P2 0 hφ₁_trans2 ledrappierHaar ledrappierZrAction id hIdExt
        none fB hfB_mem (fz 0) (hfz_mem 0) (fun _ => rfl) (hfz_zero 0)
      let P1_2 : Fin 1 → PolyVec 2 := fun _ => P 1
      have hφ₂_trans1 : IsPolyTransverse P1_2 0 φ₂ := by
        have hdeg : degPolyVec (P1_2 0) = p₂.natDegree := by
          simp [degPolyVec, Fin.univ_succ, P1_2, P]
        have hcomp : compHom φ₂ (P1_2 0) = p₂ := by
          simp [compHom, Fin.sum_univ_two, φ₂, P1_2, P]
        refine ⟨by rw [hcomp, hdeg], by rw [hdeg]; exact hp₂, fun m hm => ?_⟩
        exact (hm (Subsingleton.elim m 0)).elim
      let fC : Fin 1 → LedrappierSpace → ℂ := fun _ => fz 1
      have haeC := ledrappier_reduction_along_hom hHK hMST (le_rfl : 1 ≤ 1)
        φ₂ hφ₂_surj B₂ hB₂φ₂ 0 hf_eq₂ P1_2 0 hφ₂_trans1 ledrappierHaar ledrappierZrAction id hIdExt
        none fC (fun _ => hfz_mem 1) (fz 1) (hfz_mem 1) (fun _ => rfl) (hfz_zero 1)
      filter_upwards [haeA, haeB, haeC] with x hxA hxB hxC w hw
      obtain ⟨L, hL⟩ := nilsequence_cesaro_converges hLeib w hw
      refine ⟨L, hL, ?_⟩
      have hA : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P fA x))
          atTop (𝓝 0) := hxA.2 w hw
      have hB : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P2 fB x))
          atTop (𝓝 0) := hxB.2 w hw
      have hC : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P1_2 fC x))
          atTop (𝓝 0) := hxC.2 w hw
      have hlin : ∀ N : ℕ,
          weightedAvg N w (polyProd ledrappierZrAction.act P f x) =
            weightedAvg N w (polyProd ledrappierZrAction.act P fA x) +
              c 2 * weightedAvg N w (polyProd ledrappierZrAction.act P2 fB x) +
              (c 2 * c 0) * weightedAvg N w (polyProd ledrappierZrAction.act P1_2 fC x) +
              (c 0 * c 1 * c 2) * weightedAvg N w (fun _ => 1) := by
        intro N
        simp only [weightedAvg, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [polyProd, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one,
          fA, fB, fC, P2, P1_2, fz]
        have h02 : ¬ ((0 : Fin 3) = 2) := by decide
        have h12 : ¬ ((1 : Fin 3) = 2) := by decide
        have h10 : ¬ ((1 : Fin 2) = 0) := by decide
        have h10_nat : ¬ ((1 : ℕ) = 0) := Nat.one_ne_zero
        simp only [h02, h12, h10, h10_nat, ↓reduceIte, Fin.val_zero, Fin.val_one]
        ring
      have htend :=
        (((hA.add (hB.const_mul (c 2))).add (hC.const_mul (c 2 * c 0))).add
          (hL.const_mul (c 0 * c 1 * c 2))).congr'
          (Eventually.of_forall fun N => (hlin N).symm)
      have hlim_eq :
          (0 : ℂ) + c 2 * 0 + (c 2 * c 0) * 0 + (c 0 * c 1 * c 2) * L =
            L * ∏ m : Fin 3, ∫ z, f m z ∂ledrappierHaar := by
        rw [Fin.prod_univ_three]
        dsimp only [c]
        ring
      rwa [hlim_eq] at htend
    · -- Subcase p₁.natDegree < p₂.natDegree: peel slot 1 with φ₂, then slot 0 with φ₁
      have hdeg21 : p₁.natDegree ≤ p₂.natDegree := by omega
      have hφ₂_trans2 : IsPolyTransverse P2 1 φ₂ := by
        have hdeg1 : degPolyVec (P2 1) = p₂.natDegree := by
          simp [degPolyVec, Fin.univ_succ, P2, P]
        have hcomp1 : compHom φ₂ (P2 1) = p₂ := by
          simp [compHom, Fin.sum_univ_two, φ₂, P2, P]
        refine ⟨by rw [hcomp1, hdeg1], by rw [hdeg1]; exact hp₂, ?_⟩
        intro m hm
        have hm0 : m = 0 := by fin_cases m <;> simp_all
        subst hm0
        have hdeg10 : degPolyVec (P2 1 - P2 0) = p₂.natDegree := by
          have hd : degPolyVec (P2 1 - P2 0) = max p₁.natDegree p₂.natDegree := by
            simp [degPolyVec, Fin.univ_succ, P2, P]
          rw [hd, max_eq_right hdeg21]
        have hcomp10 : compHom φ₂ (P2 1 - P2 0) = p₂ := by
          simp only [compHom, Fin.sum_univ_two, φ₂, Pi.evalAddMonoidHom_apply]
          change Polynomial.C 0 * (0 - p₁) + Polynomial.C 1 * (p₂ - 0) = p₂
          simp
        rw [hcomp10, hdeg10]
        exact ⟨rfl, hp₂⟩
      let fB : Fin 2 → LedrappierSpace → ℂ := fun m => if m = 1 then fz 1 else f 0
      have hfB_mem : ∀ m, MemLp (fB m) ⊤ ledrappierHaar := by
        intro m; dsimp only [fB]; split_ifs <;> [exact hfz_mem 1; exact hf 0]
      have haeB := ledrappier_reduction_along_hom hHK hMST (by decide : 1 ≤ 2)
        φ₂ hφ₂_surj B₂ hB₂φ₂ 0 hf_eq₂ P2 1 hφ₂_trans2 ledrappierHaar ledrappierZrAction id hIdExt
        none fB hfB_mem (fz 1) (hfz_mem 1) (fun _ => rfl) (hfz_zero 1)
      let P1_1 : Fin 1 → PolyVec 2 := fun _ => P 0
      have hφ₁_trans1 : IsPolyTransverse P1_1 0 φ₁ := by
        have hdeg : degPolyVec (P1_1 0) = p₁.natDegree := by
          simp [degPolyVec, Fin.univ_succ, P1_1, P]
        have hcomp : compHom φ₁ (P1_1 0) = p₁ := by
          simp [compHom, Fin.sum_univ_two, φ₁, P1_1, P]
        refine ⟨by rw [hcomp, hdeg], by rw [hdeg]; exact hp₁, fun m hm => ?_⟩
        exact (hm (Subsingleton.elim m 0)).elim
      let fC : Fin 1 → LedrappierSpace → ℂ := fun _ => fz 0
      have haeC := ledrappier_reduction_along_hom hHK hMST (le_rfl : 1 ≤ 1)
        φ₁ hφ₁_surj B₁ hB₁φ₁ 0 hf_eq₁ P1_1 0 hφ₁_trans1 ledrappierHaar ledrappierZrAction id hIdExt
        none fC (fun _ => hfz_mem 0) (fz 0) (hfz_mem 0) (fun _ => rfl) (hfz_zero 0)
      filter_upwards [haeA, haeB, haeC] with x hxA hxB hxC w hw
      obtain ⟨L, hL⟩ := nilsequence_cesaro_converges hLeib w hw
      refine ⟨L, hL, ?_⟩
      have hA : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P fA x))
          atTop (𝓝 0) := hxA.2 w hw
      have hB : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P2 fB x))
          atTop (𝓝 0) := hxB.2 w hw
      have hC : Tendsto (fun N : ℕ => weightedAvg N w (polyProd ledrappierZrAction.act P1_1 fC x))
          atTop (𝓝 0) := hxC.2 w hw
      have hlin : ∀ N : ℕ,
          weightedAvg N w (polyProd ledrappierZrAction.act P f x) =
            weightedAvg N w (polyProd ledrappierZrAction.act P fA x) +
              c 2 * weightedAvg N w (polyProd ledrappierZrAction.act P2 fB x) +
              (c 2 * c 1) * weightedAvg N w (polyProd ledrappierZrAction.act P1_1 fC x) +
              (c 0 * c 1 * c 2) * weightedAvg N w (fun _ => 1) := by
        intro N
        simp only [weightedAvg, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [polyProd, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_one,
          fA, fB, fC, P2, P1_1, fz]
        have h02 : ¬ ((0 : Fin 3) = 2) := by decide
        have h12 : ¬ ((1 : Fin 3) = 2) := by decide
        have h01 : ¬ ((0 : Fin 2) = 1) := by decide
        have h10_nat : ¬ ((1 : ℕ) = 0) := Nat.one_ne_zero
        simp only [h02, h12, h01, h10_nat, ↓reduceIte, Fin.val_zero, Fin.val_one]
        ring
      have htend :=
        (((hA.add (hB.const_mul (c 2))).add (hC.const_mul (c 2 * c 1))).add
          (hL.const_mul (c 0 * c 1 * c 2))).congr'
          (Eventually.of_forall fun N => (hlin N).symm)
      have hlim_eq :
          (0 : ℂ) + c 2 * 0 + (c 2 * c 1) * 0 + (c 0 * c 1 * c 2) * L =
            L * ∏ m : Fin 3, ∫ z, f m z ∂ledrappierHaar := by
        rw [Fin.prod_univ_three]
        dsimp only [c]
        ring
      rwa [hlim_eq] at htend
  · -- Part (ii): Unconditional slot-3 reduction on every commuting extension π : Y → X_Led
    intro Y mY μY hprobY TY π hπ optA f hf f₃_tilde hf₃_tilde hf₃_eq hf₃_zero
    exact ledrappier_reduction_along_hom hHK hMST (by decide : 1 ≤ 3)
      φ₃ hφ₃_surj B₃ hB₃φ₃ (-1) hf_eq₃ P 2 hφ₃_trans μY TY π hπ
      optA f hf f₃_tilde hf₃_tilde hf₃_eq hf₃_zero

end PolyGowersPET
