-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.PETTheorem

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

/-!
# Theorem 2: Quantitative polynomial half-space peeling and nilsequence reduction
-/

/-- Optional discrete cocycle shape `(i, j, q, d0)` fixing the lifted PET parameters. -/
structure CocycleSpec (k : ℕ) where
  i : Fin k
  j : Fin k
  q : Polynomial ℤ
  d0 : ℕ

/-- Predicate matching an optional `AdmissibleCocycle` to a discrete `CocycleSpec`. -/
def MatchesCocycleSpec {X : Type*} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (spec : Option (CocycleSpec k)) (optA : Option (AdmissibleCocycle T P l)) : Prop :=
  match spec, optA with
  | none, none => True
  | some s, some C => C.i = s.i ∧ C.j = s.j ∧ C.q = s.q ∧ C.d0 = s.d0
  | _, _ => False

section Helpers

lemma conjPow_zero (z : ℂ) : conjPow 0 z = z := by
  simp [conjPow]

lemma conjPow_Zero (m : ℕ) : conjPow m 0 = 0 := by
  unfold conjPow
  split_ifs <;> simp

lemma conjPow_mul (m : ℕ) (z w : ℂ) : conjPow m (z * w) = conjPow m z * conjPow m w := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_mul (starRingEnd ℂ) z w

lemma conjPow_prod {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow m (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow m (f i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_prod (starRingEnd ℂ) f s

lemma conjPow_conjPow (m₁ m₂ : ℕ) (z : ℂ) :
    conjPow m₁ (conjPow m₂ z) = conjPow (m₁ + m₂) z := by
  unfold conjPow
  have h1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₁
  have h2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := Nat.mod_two_eq_zero_or_one m₂
  have h12 : (m₁ + m₂) % 2 = (m₁ % 2 + m₂ % 2) % 2 := Nat.add_mod m₁ m₂ 2
  rcases h1 with hm1 | hm1 <;> rcases h2 with hm2 | hm2 <;> simp [hm1, hm2, h12]

lemma norm_conjPow (m : ℕ) (z : ℂ) : ‖conjPow m z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact RCLike.norm_conj z

def conjPowCLM (m : ℕ) : ℂ →L[ℝ] ℂ :=
  if m % 2 = 0 then ContinuousLinearMap.id ℝ ℂ else Complex.conjCLE.toContinuousLinearMap

lemma conjPow_eq_clm (m : ℕ) (z : ℂ) : conjPow m z = conjPowCLM m z := by
  unfold conjPow conjPowCLM
  split_ifs <;> rfl

lemma measurable_conjPow_comp {X : Type*} (m : MeasurableSpace X) (k : ℕ)
    {h : X → ℂ} (hh : Measurable[m] h) :
    Measurable[m] (fun x => conjPow k (h x)) := by
  have hc : @Measurable ℂ ℂ _ _ (conjPowCLM k) := (conjPowCLM k).continuous.measurable
  have hcomp := @Measurable.comp X ℂ ℂ m _ _ _ _ hc hh
  simpa only [Function.comp_def, ← conjPow_eq_clm] using hcomp

lemma pullbackZr_covariant {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {r : ℕ} (A : MPAction G X μ) (T_gens : Fin r → G) (φ : G →+ ℤ)
    (CF : CovariantFiltration A φ) (w : Fin r → ℤ) (m : ℤ) :
    (CF.F m).comap ((A.pullbackZr T_gens).act w) = CF.F (m + pullbackHom φ T_gens w) :=
  CF.covariant (∑ c : Fin r, w c • T_gens c) m

lemma measurable_comp_pullbackZr {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {r : ℕ} (A : MPAction G X μ) (T_gens : Fin r → G) (φ : G →+ ℤ)
    (CF : CovariantFiltration A φ) (w : Fin r → ℤ) (m : ℤ)
    {h : X → ℂ} (hh : Measurable[CF.F m] h) :
    Measurable[CF.F (m + pullbackHom φ T_gens w)] (fun x => h ((A.pullbackZr T_gens).act w x)) := by
  have hact : @Measurable X X (CF.F (m + pullbackHom φ T_gens w)) (CF.F m)
      ((A.pullbackZr T_gens).act w) := by
    rw [measurable_iff_comap_le, pullbackZr_covariant A T_gens φ CF w m]
  exact @Measurable.comp X X ℂ (CF.F (m + pullbackHom φ T_gens w)) (CF.F m) _ _ _ hh hact

lemma gowersNorm_nonneg (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (le_max_left 0 _) _

lemma measurable_finset_prod_of {X ι : Type*} (m : MeasurableSpace X) (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun x => ∏ i ∈ s, f i x) := by
  letI : MeasurableSpace X := m
  exact Finset.measurable_prod s hf

lemma stronglyMeasurable_of_measurable_of {X E : Type*}
    [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (m : MeasurableSpace X) {f : X → E} (hf : Measurable[m] f) :
    StronglyMeasurable[m] f := by
  letI : MeasurableSpace X := m
  exact hf.stronglyMeasurable

lemma measurable_of_stronglyMeasurable_of {X E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (m : MeasurableSpace X) {f : X → E} (hf : StronglyMeasurable[m] f) :
    Measurable[m] f := by
  letI : MeasurableSpace X := m
  exact hf.measurable

lemma norm_finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∏ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.prod_insert ha, norm_mul]
      have h1 : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s')
      have h2 : ‖∏ i ∈ s', f i‖ ≤ 1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have h10 : 0 ≤ ‖f a‖ := norm_nonneg _
      have h20 : 0 ≤ ‖∏ i ∈ s', f i‖ := norm_nonneg _
      nlinarith

end Helpers

/-- Separable unique-peak martingale-cube vanishing identity `(21)`. -/
theorem martingale_cube_vanishing
    {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r q S_card : ℕ} (hq : 1 ≤ q) (hS : 1 ≤ S_card)
    (A : MPAction G X μ) (T_gens : Fin r → G) (φ : G →+ ℤ)
    (CF : CovariantFiltration A φ)
    (m₀ : ℤ) (g : X → ℂ) (hg_meas : Measurable[CF.F m₀] g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1)
    (hg_mart : μ[g | CF.F (m₀ - 1)] =ᵐ[μ] 0)
    (v : Fin q → Fin r → ℤ) (hv : ∀ a, pullbackHom φ T_gens (v a) ≠ 0)
    (u : Fin q → ℤ) (hu : ∀ a, u a ≠ 0)
    (c : Fin S_card → Fin r → ℤ)
    (hc : Function.Injective (fun η => pullbackHom φ T_gens (c η)))
    (tau : Fin S_card → ℕ) :
    let T := A.pullbackZr T_gens
    ∫ x, boxProd T.act v u
      (fun z => ∏ η : Fin S_card, conjPow (tau η) (g (T.act (c η) z))) x ∂μ = 0 := by
  let _ := hq
  intro T
  let φT := pullbackHom φ T_gens
  let idx := (Fin q → Bool) × Fin S_card
  let w : idx → (Fin r → ℤ) := fun p =>
    c p.2 + ∑ a : Fin q, if p.1 a then u a • v a else 0
  let factor : idx → X → ℂ := fun p x =>
    conjPow (boolCard p.1 + tau p.2) (g (T.act (w p) x))
  have hbox_eq : ∀ x : X,
      boxProd T.act v u (fun z => ∏ η : Fin S_card, conjPow (tau η) (g (T.act (c η) z))) x =
        ∏ p : idx, factor p x := by
    intro x
    unfold boxProd
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun ε _ => ?_
    rw [conjPow_prod]
    refine Finset.prod_congr rfl fun η _ => ?_
    rw [conjPow_conjPow, ← T.act_add]
  simp_rw [hbox_eq]
  have hS_ne : (Finset.univ : Finset (Fin S_card)).Nonempty := by
    have : Nonempty (Fin S_card) := Fin.pos_iff_nonempty.mp hS
    exact Finset.univ_nonempty
  obtain ⟨η_star, _, hη_max⟩ := Finset.exists_max_image Finset.univ (fun η => φT (c η)) hS_ne
  have hη_strict : ∀ η : Fin S_card, η ≠ η_star → φT (c η) + 1 ≤ φT (c η_star) := by
    intro η hne
    have hle := hη_max η (Finset.mem_univ η)
    have hne_val : φT (c η) ≠ φT (c η_star) := fun h => hne (hc h)
    omega
  let d : Fin q → ℤ := fun a => u a * φT (v a)
  have hd_ne : ∀ a : Fin q, d a ≠ 0 := fun a => mul_ne_zero (hu a) (hv a)
  let ε_star : Fin q → Bool := fun a => decide (0 < d a)
  have hφ_w : ∀ p : idx, φT (w p) = φT (c p.2) + ∑ a : Fin q, if p.1 a then d a else 0 := by
    intro p
    simp only [w, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [AddMonoidHom.map_zsmul, zsmul_eq_mul, Int.cast_id]
    · simp
  have hε_term_le : ∀ (ε : Fin q → Bool) (a : Fin q),
      (if ε a then d a else 0) ≤ (if ε_star a then d a else 0) := by
    intro ε a
    have hda := hd_ne a
    by_cases hpos : 0 < d a
    · simp only [ε_star, decide_eq_true hpos, ↓reduceIte]
      cases ε a <;> simp [hpos.le]
    · simp only [ε_star, decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte]
      cases ε a <;> simp
      omega
  have hε_term_strict : ∀ (ε : Fin q → Bool) (a : Fin q), ε a ≠ ε_star a →
      (if ε a then d a else 0) + 1 ≤ (if ε_star a then d a else 0) := by
    intro ε a hne
    have hda := hd_ne a
    by_cases hpos : 0 < d a
    · have hst : ε_star a = true := decide_eq_true hpos
      have hεf : ε a = false := by
        cases hε : ε a
        · rfl
        · exact absurd (hε.trans hst.symm) hne
      simp only [hst, hεf, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hst : ε_star a = false := decide_eq_false hpos
      have hεt : ε a = true := by
        cases hε : ε a
        · exact absurd (hε.trans hst.symm) hne
        · rfl
      simp only [hst, hεt, Bool.false_eq_true, ↓reduceIte]
      omega
  let p_star : idx := (ε_star, η_star)
  have hw_strict : ∀ p : idx, p ≠ p_star → φT (w p) ≤ φT (w p_star) - 1 := by
    intro p hp
    rw [hφ_w p, hφ_w p_star]
    by_cases hη : p.2 = η_star
    · have hε : p.1 ≠ ε_star := fun h1 => hp (Prod.ext h1 hη)
      have ⟨a₀, ha₀⟩ : ∃ a₀ : Fin q, p.1 a₀ ≠ ε_star a₀ := Function.ne_iff.mp hε
      have hsum_strict :
          (∑ a : Fin q, if p.1 a then d a else 0) + 1 ≤
            ∑ a : Fin q, if ε_star a then d a else 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun a => if p.1 a then d a else 0)
              (Finset.mem_univ a₀),
            ← Finset.add_sum_erase Finset.univ (fun a => if ε_star a then d a else 0)
              (Finset.mem_univ a₀)]
        have h1 := hε_term_strict p.1 a₀ ha₀
        have h2 : ∑ a ∈ Finset.univ.erase a₀, (if p.1 a then d a else 0) ≤
            ∑ a ∈ Finset.univ.erase a₀, (if ε_star a then d a else 0) :=
          Finset.sum_le_sum fun a _ => hε_term_le p.1 a
        omega
      rw [hη]
      change φT (c η_star) + ∑ a : Fin q, (if p.1 a then d a else 0) ≤
        (φT (c η_star) + ∑ a : Fin q, (if ε_star a then d a else 0)) - 1
      omega
    · have h1 := hη_strict p.2 hη
      have h2 : ∑ a : Fin q, (if p.1 a then d a else 0) ≤
          ∑ a : Fin q, (if ε_star a then d a else 0) :=
        Finset.sum_le_sum fun a _ => hε_term_le p.1 a
      change φT (c p.2) + ∑ a : Fin q, (if p.1 a then d a else 0) ≤
        (φT (c η_star) + ∑ a : Fin q, (if ε_star a then d a else 0)) - 1
      omega
  let p_sub : ℤ := m₀ + φT (w p_star) - 1
  have hm_cond : CF.F p_sub ≤ mX := CF.le_ambient p_sub
  let rest : X → ℂ := fun x => ∏ p ∈ Finset.univ.erase p_star, factor p x
  let peak : X → ℂ := factor p_star
  have hsplit : ∀ x : X, (∏ p : idx, factor p x) = rest x * peak x := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun p => factor p x) (Finset.mem_univ p_star),
      mul_comm]
  simp_rw [hsplit]
  have hfactor_bdd : ∀ p x, ‖factor p x‖ ≤ 1 := by
    intro p x
    dsimp [factor]
    rw [norm_conjPow]
    exact hg_bdd _
  have hfactor_meas_p : ∀ p : idx, Measurable[CF.F (m₀ + φT (w p))] (factor p) := by
    intro p
    exact measurable_conjPow_comp _ _ (measurable_comp_pullbackZr A T_gens φ CF (w p) m₀ hg_meas)
  have hrest_meas_cond : Measurable[CF.F p_sub] rest := by
    refine measurable_finset_prod_of (CF.F p_sub) (Finset.univ.erase p_star) fun p hp => ?_
    have hne : p ≠ p_star := Finset.ne_of_mem_erase hp
    have hle_idx : m₀ + φT (w p) ≤ p_sub := by
      have := hw_strict p hne
      dsimp [p_sub]
      omega
    exact (hfactor_meas_p p).mono (CF.mono hle_idx) le_rfl
  have hrest_smeas : StronglyMeasurable[CF.F p_sub] rest :=
    stronglyMeasurable_of_measurable_of (CF.F p_sub) hrest_meas_cond
  have hrest_bdd : ∀ x, ‖rest x‖ ≤ 1 := by
    intro x
    exact norm_finset_prod_le_one _ _ fun p _ => hfactor_bdd p x
  have hpeak_meas : Measurable peak :=
    (hfactor_meas_p p_star).mono (CF.le_ambient _) le_rfl
  have hrest_meas : Measurable rest := hrest_meas_cond.mono hm_cond le_rfl
  have hpeak_int : Integrable peak μ :=
    Integrable.of_bound hpeak_meas.aestronglyMeasurable 1 (Eventually.of_forall (hfactor_bdd p_star))
  have hprod_int : Integrable (fun x => rest x * peak x) μ := by
    refine Integrable.of_bound (hrest_meas.mul hpeak_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    have h1 := hrest_bdd x
    have h2 := hfactor_bdd p_star x
    have h10 : 0 ≤ ‖rest x‖ := norm_nonneg _
    have h20 : 0 ≤ ‖peak x‖ := norm_nonneg _
    nlinarith
  let gw : X → ℂ := fun x => g (T.act (w p_star) x)
  have hgw_meas : Measurable gw :=
    (measurable_comp_pullbackZr A T_gens φ CF (w p_star) m₀ hg_meas).mono (CF.le_ambient _) le_rfl
  have hgw_int : Integrable gw μ :=
    Integrable.of_bound hgw_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => hg_bdd _)
  have hg_meas_mX : Measurable g := hg_meas.mono (CF.le_ambient m₀) le_rfl
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas_mX.aestronglyMeasurable 1 (Eventually.of_forall hg_bdd)
  have hgw_cond : μ[gw | CF.F p_sub] =ᵐ[μ] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_cond hgw_int
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
    have hcov_eq : CF.F p_sub = (CF.F (m₀ - 1)).comap (T.act (w p_star)) := by
      have hidx : p_sub = (m₀ - 1) + φT (w p_star) := by dsimp [p_sub]; omega
      rw [pullbackZr_covariant A T_gens φ CF (w p_star) (m₀ - 1), ← hidx]
    rw [hcov_eq] at hs
    rcases hs with ⟨t, ht, rfl⟩
    have ht_mX : MeasurableSet t := CF.le_ambient (m₀ - 1) t ht
    have hmap : Measure.map (T.act (w p_star)) (μ.restrict ((T.act (w p_star)) ⁻¹' t)) =
        μ.restrict t :=
      ((T.mp (w p_star)).restrict_preimage ht_mX).map_eq
    have hint_eq : ∫ x in (T.act (w p_star)) ⁻¹' t, gw x ∂μ = ∫ y in t, g y ∂μ := by
      dsimp [gw]
      rw [← hmap, integral_map (T.mp (w p_star)).measurable.aemeasurable]
      rw [hmap]
      exact hg_meas_mX.aestronglyMeasurable
    have h0 : ∫ y in t, (μ[g | CF.F (m₀ - 1)]) y ∂μ = 0 := by
      calc ∫ y in t, (μ[g | CF.F (m₀ - 1)]) y ∂μ
        _ = ∫ _y in t, (0 : ℂ) ∂μ :=
            setIntegral_congr_ae ht_mX (hg_mart.mono fun y hy _ => hy)
        _ = 0 := by simp
    simp [hint_eq, ← setIntegral_condExp (CF.le_ambient (m₀ - 1)) hg_int ht, h0]
  have hpeak_cond : μ[peak | CF.F p_sub] =ᵐ[μ] 0 := by
    let L := conjPowCLM (boolCard p_star.1 + tau p_star.2)
    have hpeq : peak = fun x => L (gw x) := by
      ext x
      exact conjPow_eq_clm _ _
    rw [hpeq]
    refine (L.comp_condExp_comm (m := CF.F p_sub) hgw_int).symm.trans ?_
    filter_upwards [hgw_cond] with x hx
    simp [Function.comp_apply, hx]
  calc ∫ x, rest x * peak x ∂μ
    _ = ∫ x, μ[fun x => rest x * peak x | CF.F p_sub] x ∂μ := (integral_condExp hm_cond).symm
    _ = ∫ x, rest x * μ[peak | CF.F p_sub] x ∂μ :=
        integral_congr_ae (condExp_bilin_of_stronglyMeasurable_left (.mul ℝ ℂ)
          hrest_smeas hprod_int hpeak_int)
    _ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpeak_cond] with x hx
        simp [hx]

section OrbitTransfer

abbrev UnitDisk : Type := { z : ℂ // ‖z‖ ≤ 1 }

abbrev OrbitSpace (r : ℕ) (V : Type) : Type := (Fin r → ℤ) → V

def orbitMap {X : Type*} {r : ℕ} {V : Type}
    (T : (Fin r → ℤ) → X → X) (obs : X → V) (x : X) : OrbitSpace r V :=
  fun w => obs (T w x)

lemma measurable_orbitMap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {V : Type} [MeasurableSpace V]
    (T : ZrAction r X μ) (obs : X → V) (hobs : Measurable obs) :
    Measurable (orbitMap T.act obs) :=
  Measurable.of_eval fun w => hobs.comp (T.mp w).measurable

abbrev orbitMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {r : ℕ} {V : Type} [MeasurableSpace V]
    (T : ZrAction r X μ) (obs : X → V) : Measure (OrbitSpace r V) :=
  Measure.map (orbitMap T.act obs) μ

def orbitShift {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {V : Type} [MeasurableSpace V]
    (T : ZrAction r X μ) (obs : X → V) (hobs : Measurable obs) :
    ZrAction r (OrbitSpace r V) (orbitMeasure μ T obs) where
  act v ω w := ω (w + v)
  act_zero ω := by ext w; simp
  act_add v₁ v₂ ω := by ext w; simp [add_assoc]
  mp v := by
    have hm_shift : Measurable (fun (ω : OrbitSpace r V) (w : Fin r → ℤ) => ω (w + v)) :=
      Measurable.of_eval fun w => measurable_pi_apply (w + v)
    have hm_orb : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
    refine ⟨hm_shift, ?_⟩
    rw [Measure.map_map hm_shift hm_orb]
    have hcomp : ((fun (ω : OrbitSpace r V) (w : Fin r → ℤ) => ω (w + v)) ∘ orbitMap T.act obs) =
        (orbitMap T.act obs) ∘ (T.act v) := by
      ext x w
      simp [Function.comp_apply, orbitMap, T.act_add]
    rw [hcomp, ← Measure.map_map hm_orb (T.mp v).measurable, (T.mp v).map_eq]

lemma orbitMap_equivariant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {V : Type} [MeasurableSpace V]
    (T : ZrAction r X μ) (obs : X → V) (hobs : Measurable obs)
    (v : Fin r → ℤ) (x : X) :
    orbitMap T.act obs (T.act v x) = (orbitShift T obs hobs).act v (orbitMap T.act obs x) := by
  ext w
  change obs (T.act w (T.act v x)) = obs (T.act (w + v) x)
  rw [T.act_add]

lemma orbitEval_act {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {V : Type} [MeasurableSpace V]
    (T : ZrAction r X μ) (obs : X → V) (hobs : Measurable obs)
    (v : Fin r → ℤ) (x : X) :
    (orbitShift T obs hobs).act v (orbitMap T.act obs x) 0 = obs (T.act v x) := by
  change obs (T.act (0 + v) x) = obs (T.act v x)
  rw [zero_add]

lemma semiconj_cocycleNat {X Y : Type*} {d0 : ℕ}
    (R : X → X) (S_R : Y → Y) (π : X → Y) (hπ : Function.Semiconj π R S_R)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ)
    (A₀ : Y → Matrix.unitaryGroup (Fin d0) ℂ)
    (hA : ∀ x, A₀ (π x) = A x) :
    ∀ (m : ℕ) (x : X), cocycleNat S_R A₀ m (π x) = cocycleNat R A m x
  | 0, _ => rfl
  | m + 1, x => by
      simp only [cocycleNat, ← (hπ.iterate_right m).eq x, hA,
        semiconj_cocycleNat R S_R π hπ A A₀ hA m x]

lemma semiconj_cocycleInt {X Y : Type*} {d0 : ℕ}
    (R R_inv : X → X) (S_R S_R_inv : Y → Y) (π : X → Y)
    (hπ : Function.Semiconj π R S_R) (hπ_inv : Function.Semiconj π R_inv S_R_inv)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ)
    (A₀ : Y → Matrix.unitaryGroup (Fin d0) ℂ)
    (hA : ∀ x, A₀ (π x) = A x) (m : ℤ) (x : X) :
    cocycleInt S_R S_R_inv A₀ m (π x) = cocycleInt R R_inv A m x := by
  cases m with
  | ofNat m =>
      exact semiconj_cocycleNat R S_R π hπ A A₀ hA m x
  | negSucc m =>
      simp only [cocycleInt, ← (hπ_inv.iterate_right (m + 1)).eq x,
        semiconj_cocycleNat R S_R π hπ A A₀ hA (m + 1)]

lemma measurable_unitaryEntry {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) (a b : Fin d0) :
    Measurable (fun x => (U x).1 a b) := by
  have hc : Continuous (fun M : Matrix.unitaryGroup (Fin d0) ℂ => M.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
  exact hc.measurable.comp hU

lemma measurable_unitary_mul {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U V : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => U x * V x) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  change Measurable (fun x => ∑ c : Fin d0, (U x).1 i c * (V x).1 c j)
  refine Finset.measurable_sum Finset.univ fun c _ => ?_
  exact (measurable_unitaryEntry hU i c).mul (measurable_unitaryEntry hV c j)

lemma measurable_unitary_inv {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) :
    Measurable (fun x => (U x)⁻¹) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  change Measurable (fun x => star ((U x).1 j i))
  exact continuous_star.measurable.comp (measurable_unitaryEntry hU j i)

lemma measurable_cocycleNat {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R : X → X} (hR : Measurable R)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) :
    ∀ m : ℕ, Measurable (cocycleNat R A m)
  | 0 => measurable_const
  | m + 1 => measurable_unitary_mul (hA.comp (hR.iterate m)) (measurable_cocycleNat hR hA m)

lemma measurable_cocycleInt {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R R_inv : X → X} (hR : Measurable R) (hR_inv : Measurable R_inv)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (m : ℤ) :
    Measurable (cocycleInt R R_inv A m) := by
  cases m with
  | ofNat m => exact measurable_cocycleNat hR hA m
  | negSucc m =>
      exact measurable_unitary_inv
        ((measurable_cocycleNat hR hA (m + 1)).comp (hR_inv.iterate (m + 1)))

lemma measurable_polyProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r)
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x => polyProd T.act P f x n) :=
  Finset.measurable_prod Finset.univ fun m _ =>
    (hfm m).comp (T.mp (evalPolyVec (P m) n)).measurable

lemma measurable_twistedPolyProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (n : ℤ) :
    Measurable (fun x => twistedPolyProd T P l optA f x n) := by
  cases optA with
  | none => exact measurable_polyProd T P f hfm n
  | some C =>
      dsimp [twistedPolyProd]
      have hcoc : Measurable (fun x =>
          cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x)) :=
        (measurable_cocycleInt (T.mp C.v).measurable (T.mp (-C.v)).measurable C.hA
          (C.q.eval n)).comp (T.mp (evalPolyVec (P C.j) n)).measurable
      exact (measurable_unitaryEntry hcoc C.a C.b).mul (measurable_polyProd T P f hfm n)

lemma measurable_intervalAvg {X : Type*} [MeasurableSpace X]
    (N : ℕ) (I : Finset ℤ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) :
    Measurable (fun x => intervalAvg N I (a x)) := by
  unfold intervalAvg
  exact measurable_const.mul (Finset.measurable_sum I fun n _ => ha n)

lemma measurable_truncSeq {X : Type*} [MeasurableSpace X]
    (N : ℕ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) (n : ℤ) :
    Measurable (fun x => truncSeq N (a x) n) := by
  unfold truncSeq
  split_ifs
  · exact ha n
  · exact measurable_const

lemma measurable_gowersBoxSum {X : Type*} [MeasurableSpace X]
    (q N : ℕ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) :
    Measurable (fun x => gowersBoxSum q N (a x)) := by
  unfold gowersBoxSum
  refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
  refine Finset.measurable_sum _ fun h _ => ?_
  refine Finset.measurable_prod _ fun ε _ => ?_
  exact measurable_conjPow_comp _ _ (measurable_truncSeq N ha (n + boolDot ε h))

lemma measurable_gowersNorm {X : Type*} [MeasurableSpace X]
    (q N : ℕ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) :
    Measurable (fun x => gowersNorm q N (a x)) := by
  unfold gowersNorm
  split_ifs
  · exact measurable_const
  · exact (measurable_const.mul (Finset.measurable_sum _ fun n _ => ha n)).norm
  · have hre : Measurable (fun x => (gowersBoxSum q N (a x)).re) :=
      Complex.continuous_re.measurable.comp (measurable_gowersBoxSum q N ha)
    have hrpow : Continuous (fun t : ℝ => Real.rpow t (((2 : ℝ) ^ q)⁻¹)) :=
      continuous_id.rpow_const fun _ => Or.inr (by positivity)
    exact hrpow.measurable.comp (measurable_const.max hre)

lemma measurable_boxProd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r L : ℕ} (T : ZrAction r X μ) (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ)
    {f : X → ℂ} (hf : Measurable f) :
    Measurable (boxProd T.act R u f) := by
  unfold boxProd
  refine Finset.measurable_prod Finset.univ fun ε _ => ?_
  exact measurable_conjPow_comp _ _ (hf.comp (T.mp _).measurable)

end OrbitTransfer

section DecayHelpers

lemma eval_compHomMv {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : MvPolyVec r t) (z : Fin t → ℤ) :
    MvPolynomial.eval z (compHomMv φ Q) = φ (evalMvPolyVec Q z) := by
  unfold compHomMv evalMvPolyVec
  rw [map_sum]
  have hvec : (fun c : Fin r => (MvPolynomial.eval z) (Q c)) =
      ∑ c : Fin r, (MvPolynomial.eval z (Q c)) • Pi.single c (1 : ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, MvPolynomial.eval_C, AddMonoidHom.map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

lemma zero_count_any_deg {t : ℕ} (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) :
    ((Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
      (fun x => MvPolynomial.eval x Q = 0)).card
      ≤ Q.totalDegree * (2 * N) ^ (t - 1) := by
  by_cases hD : 1 ≤ Q.totalDegree
  · have ht : 1 ≤ t := by
      by_contra ht0
      have ht_eq : t = 0 := by omega
      subst ht_eq
      have hdeg0 : Q.totalDegree = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by simp [Finsupp.sum_fintype])
      omega
    exact lemma_8_c_zero_count ht Q hQ hD N hN
  · have hdeg0 : Q.totalDegree = 0 := by omega
    have hQ_const : Q = MvPolynomial.C (MvPolynomial.constantCoeff Q) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : MvPolynomial.constantCoeff Q ≠ 0 := by
      intro hc0
      apply hQ
      rw [hQ_const, hc0, map_zero]
    have hempty : (Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
        (fun x => MvPolynomial.eval x Q = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      rw [hQ_const, MvPolynomial.eval_C]
      exact hc_ne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

lemma card_Ioo_neg_le_two_mul (N : ℕ) :
    (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ≤ 2 * N := by
  rw [Int.card_Ioo]
  omega

lemma card_piFinset_Ioo_le (t N : ℕ) :
    (Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).card ≤ (2 * N) ^ t := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_Ioo_neg_le_two_mul N) t

lemma boxProd_norm_le_one {X : Type*} {r L : ℕ} (T : (Fin r → ℤ) → X → X)
    (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : X) :
    ‖boxProd T R u f x‖ ≤ 1 := by
  unfold boxProd
  refine norm_finset_prod_le_one _ _ fun ε _ => ?_
  rw [norm_conjPow]
  exact hf _

lemma appendVec_injective {p M : ℕ} :
    Function.Injective (fun wh : (Fin p → ℤ) × (Fin M → ℤ) => appendVec wh.1 wh.2) := by
  intro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ heq
  apply Prod.ext
  · ext i
    simpa [appendVec] using congr_fun heq (Fin.castAdd M i)
  · ext j
    simpa [appendVec] using congr_fun heq (Fin.natAdd p j)

lemma peeled_box_sum_bound
    {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r p M L S_card : ℕ} (hL : 1 ≤ L) (hS : 1 ≤ S_card)
    (A : MPAction G X μ) (T_gens : Fin r → G) (φ : G →+ ℤ)
    (CF : CovariantFiltration A φ)
    (m₀ : ℤ) (g : X → ℂ) (hg_meas : Measurable[CF.F m₀] g) (hg_bdd : ∀ x, ‖g x‖ ≤ 1)
    (hg_mart : μ[g | CF.F (m₀ - 1)] =ᵐ[μ] 0)
    (tau : Fin S_card → ℕ)
    (R : Fin L → MvPolyVec r (p + M))
    (c : Fin S_card → MvPolyVec r (p + M))
    (hR_φ : ∀ j : Fin L, compHomMv (pullbackHom φ T_gens) (R j) ≠ 0)
    (hc_φ : ∀ η η' : Fin S_card, η ≠ η' →
      compHomMv (pullbackHom φ T_gens) (c η - c η') ≠ 0) :
    let T := A.pullbackZr T_gens
    let φT := pullbackHom φ T_gens
    let D_tot : ℕ :=
      L + (∑ j : Fin L, (compHomMv φT (R j)).totalDegree) +
        ∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
          (compHomMv φT (c pair.1 - c pair.2)).totalDegree
    ∀ (N : ℕ), 1 ≤ N →
      (∑ w ∈ Fintype.piFinset (fun _ : Fin p => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ∑ h ∈ Fintype.piFinset (fun _ : Fin M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
          ∑ u ∈ Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ‖∫ x, boxProd T.act
                (fun j => evalMvPolyVec (R j) (appendVec w h))
                u
                (fun z => ∏ η : Fin S_card,
                  conjPow (tau η)
                    (g (T.act (evalMvPolyVec (c η) (appendVec w h)) z)))
                x ∂μ‖)
        ≤ (D_tot : ℝ) * ((2 * N : ℝ) ^ (p + M + L - 1)) := by
  intro T φT D_tot N hN
  let Bp := Fintype.piFinset (fun _ : Fin p => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let HM := Fintype.piFinset (fun _ : Fin M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1))
  let BL := Fintype.piFinset (fun _ : Fin L => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let BpM := Fintype.piFinset (fun _ : Fin (p + M) => Finset.Ioo (-(N : ℤ)) (N : ℤ))
  let WH := Bp ×ˢ HM
  let Box := WH ×ˢ BL
  let term : ((Fin p → ℤ) × (Fin M → ℤ)) × (Fin L → ℤ) → ℝ := fun t =>
    ‖∫ x, boxProd T.act
        (fun j => evalMvPolyVec (R j) (appendVec t.1.1 t.1.2))
        t.2
        (fun z => ∏ η : Fin S_card,
          conjPow (tau η) (g (T.act (evalMvPolyVec (c η) (appendVec t.1.1 t.1.2)) z)))
        x ∂μ‖
  have hsum_eq :
      (∑ w ∈ Bp, ∑ h ∈ HM, ∑ u ∈ BL, term ((w, h), u)) = ∑ t ∈ Box, term t := by
    rw [← Finset.sum_product', ← Finset.sum_product']
  rw [hsum_eq]
  have hterm_le_one : ∀ t : ((Fin p → ℤ) × (Fin M → ℤ)) × (Fin L → ℤ), term t ≤ 1 := by
    intro t
    dsimp [term]
    have hf_prod_bdd : ∀ z : X,
        ‖∏ η : Fin S_card,
          conjPow (tau η) (g (T.act (evalMvPolyVec (c η) (appendVec t.1.1 t.1.2)) z))‖ ≤ 1 := by
      intro z
      refine norm_finset_prod_le_one _ _ fun η _ => ?_
      rw [norm_conjPow]
      exact hg_bdd _
    calc ‖∫ x, boxProd T.act
            (fun j => evalMvPolyVec (R j) (appendVec t.1.1 t.1.2))
            t.2
            (fun z => ∏ η : Fin S_card,
              conjPow (tau η) (g (T.act (evalMvPolyVec (c η) (appendVec t.1.1 t.1.2)) z)))
            x ∂μ‖
      _ ≤ ∫ x, ‖boxProd T.act
            (fun j => evalMvPolyVec (R j) (appendVec t.1.1 t.1.2))
            t.2
            (fun z => ∏ η : Fin S_card,
              conjPow (tau η) (g (T.act (evalMvPolyVec (c η) (appendVec t.1.1 t.1.2)) z)))
            x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun x => ?_)
          exact boxProd_norm_le_one _ _ _ _ hf_prod_bdd x
      _ = 1 := by simp
  let badWH : (Fin p → ℤ) × (Fin M → ℤ) → Prop := fun wh =>
    (∃ j : Fin L, MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (R j)) = 0) ∨
    (∃ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
      MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (c pair.1 - c pair.2)) = 0)
  let badU : (Fin L → ℤ) → Prop := fun u => ∃ j : Fin L, u j = 0
  let bad : ((Fin p → ℤ) × (Fin M → ℤ)) × (Fin L → ℤ) → Prop := fun t =>
    badU t.2 ∨ badWH t.1
  have hvanish : ∀ t ∈ Box, ¬ bad t → term t = 0 := by
    intro ⟨⟨w, h⟩, u⟩ _ hgood
    have hgoodU : ∀ j : Fin L, u j ≠ 0 := fun j hj => hgood (Or.inl ⟨j, hj⟩)
    have hgoodR : ∀ j : Fin L,
        MvPolynomial.eval (appendVec w h) (compHomMv φT (R j)) ≠ 0 :=
      fun j hj => hgood (Or.inr (Or.inl ⟨j, hj⟩))
    have hgoodC : ∀ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
        MvPolynomial.eval (appendVec w h) (compHomMv φT (c pair.1 - c pair.2)) ≠ 0 :=
      fun pair hpair hp0 => hgood (Or.inr (Or.inr ⟨pair, hpair, hp0⟩))
    dsimp [term]
    rw [norm_eq_zero]
    refine martingale_cube_vanishing hL hS A T_gens φ CF m₀ g hg_meas hg_bdd hg_mart
      (fun j => evalMvPolyVec (R j) (appendVec w h)) ?_ u hgoodU
      (fun η => evalMvPolyVec (c η) (appendVec w h)) ?_ tau
    · intro j
      rw [← eval_compHomMv]
      exact hgoodR j
    · intro η η' heq
      by_contra hne
      have hmem : (η, η') ∈ (Finset.univ : Finset (Fin S_card)).offDiag :=
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
      apply hgoodC (η, η') hmem
      have hsub : evalMvPolyVec (c η - c η') (appendVec w h) =
          evalMvPolyVec (c η) (appendVec w h) - evalMvPolyVec (c η') (appendVec w h) := by
        ext i
        simp [evalMvPolyVec]
      rw [eval_compHomMv, hsub, map_sub]
      dsimp only at heq
      change φT (evalMvPolyVec (c η) (appendVec w h)) -
        φT (evalMvPolyVec (c η') (appendVec w h)) = 0
      rw [heq, sub_self]
  have hsum_le_card : ∑ t ∈ Box, term t ≤ ((Box.filter bad).card : ℝ) := by
    calc ∑ t ∈ Box, term t
      _ ≤ ∑ t ∈ Box, (if bad t then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun t ht => ?_
          by_cases hb : bad t
          · simp [hb, hterm_le_one t]
          · simp [hb, hvanish t ht hb]
      _ = ((Box.filter bad).card : ℝ) := by simp [Finset.sum_boole]
  suffices hcard : (Box.filter bad).card ≤ D_tot * (2 * N) ^ (p + M + L - 1) by
    refine hsum_le_card.trans ?_
    exact_mod_cast hcard
  have hWH_map : ∀ wh ∈ WH, appendVec wh.1 wh.2 ∈ BpM := by
    intro ⟨w, h⟩ hwh
    rw [Finset.mem_product] at hwh
    rw [Fintype.mem_piFinset]
    intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · simp only [appendVec, Fin.addCases_left]
      exact (Fintype.mem_piFinset.mp hwh.1) i
    · simp only [appendVec, Fin.addCases_right]
      have hj := (Fintype.mem_piFinset.mp hwh.2) j
      simp only [Finset.mem_Icc, Finset.mem_Ioo] at hj ⊢
      omega
  have hWH_zero_le : ∀ (Q : MvPolynomial (Fin (p + M)) ℤ), Q ≠ 0 →
      (WH.filter (fun wh => MvPolynomial.eval (appendVec wh.1 wh.2) Q = 0)).card * BL.card ≤
        Q.totalDegree * (2 * N) ^ (p + M + L - 1) := by
    intro Q hQ
    have himg : Finset.image (fun wh : (Fin p → ℤ) × (Fin M → ℤ) => appendVec wh.1 wh.2)
        (WH.filter (fun wh => MvPolynomial.eval (appendVec wh.1 wh.2) Q = 0)) ⊆
        BpM.filter (fun z => MvPolynomial.eval z Q = 0) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨wh, hwh, rfl⟩
      rw [Finset.mem_filter] at hwh ⊢
      exact ⟨hWH_map wh hwh.1, hwh.2⟩
    have hcard_wh :
        (WH.filter (fun wh => MvPolynomial.eval (appendVec wh.1 wh.2) Q = 0)).card ≤
          Q.totalDegree * (2 * N) ^ (p + M - 1) := by
      rw [← Finset.card_image_of_injective _ appendVec_injective]
      exact (Finset.card_le_card himg).trans (zero_count_any_deg Q hQ N hN)
    have hBL_le : BL.card ≤ (2 * N) ^ L := card_piFinset_Ioo_le L N
    by_cases hpM : p + M = 0
    · have hdeg0 : Q.totalDegree = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => by
          have : IsEmpty (Fin (p + M)) := by rw [hpM]; infer_instance
          simp [Finsupp.sum_fintype])
      rw [hdeg0, Nat.zero_mul] at hcard_wh ⊢
      rw [Nat.eq_zero_of_le_zero hcard_wh, Nat.zero_mul]
    · calc (WH.filter (fun wh => MvPolynomial.eval (appendVec wh.1 wh.2) Q = 0)).card * BL.card
        _ ≤ (Q.totalDegree * (2 * N) ^ (p + M - 1)) * (2 * N) ^ L :=
            Nat.mul_le_mul hcard_wh hBL_le
        _ = Q.totalDegree * ((2 * N) ^ (p + M - 1) * (2 * N) ^ L) := Nat.mul_assoc _ _ _
        _ = Q.totalDegree * (2 * N) ^ (p + M + L - 1) := by
            rw [← pow_add]
            congr 2
            omega
  have hWH_card_le : WH.card ≤ (2 * N) ^ (p + M) := by
    have himg : Finset.image (fun wh : (Fin p → ℤ) × (Fin M → ℤ) => appendVec wh.1 wh.2) WH ⊆
        BpM := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨wh, hwh, rfl⟩
      exact hWH_map wh hwh
    rw [← Finset.card_image_of_injective _ appendVec_injective]
    exact (Finset.card_le_card himg).trans (card_piFinset_Ioo_le (p + M) N)
  have hbox_sub : Box.filter bad ⊆
      (WH ×ˢ (BL.filter badU)) ∪ ((WH.filter badWH) ×ˢ BL) := by
    intro ⟨wh, u⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨hmem, hbad⟩
    rcases Finset.mem_product.mp hmem with ⟨hwh, hu⟩
    rw [Finset.mem_union]
    rcases hbad with hbadU | hbadWH
    · left
      exact Finset.mem_product.mpr ⟨hwh, Finset.mem_filter.mpr ⟨hu, hbadU⟩⟩
    · right
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hwh, hbadWH⟩, hu⟩
  have hbadU_card : (BL.filter badU).card ≤ L * (2 * N) ^ (L - 1) := by
    have hsub : BL.filter badU ⊆
        Finset.univ.biUnion (fun j : Fin L => BL.filter (fun u => u j = 0)) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, badU] at hu ⊢
      rcases hu with ⟨huBL, j, hj⟩
      exact ⟨j, huBL, hj⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ j : Fin L, (BL.filter (fun u => u j = 0)).card
      _ ≤ ∑ _j : Fin L, 1 * (2 * N) ^ (L - 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc (BL.filter (fun u => u j = 0)).card
            _ = (BL.filter (fun u => MvPolynomial.eval u (MvPolynomial.X j) = 0)).card := by
                congr 1; ext u; simp
            _ ≤ (MvPolynomial.X j : MvPolynomial (Fin L) ℤ).totalDegree * (2 * N) ^ (L - 1) :=
                zero_count_any_deg (MvPolynomial.X j) (MvPolynomial.X_ne_zero j) N hN
            _ = 1 * (2 * N) ^ (L - 1) := by rw [MvPolynomial.totalDegree_X]
      _ = L * (2 * N) ^ (L - 1) := by simp
  have hcause1 : (WH ×ˢ (BL.filter badU)).card ≤ L * (2 * N) ^ (p + M + L - 1) := by
    rw [Finset.card_product]
    calc WH.card * (BL.filter badU).card
      _ ≤ (2 * N) ^ (p + M) * (L * (2 * N) ^ (L - 1)) :=
          Nat.mul_le_mul hWH_card_le hbadU_card
      _ = L * ((2 * N) ^ (p + M) * (2 * N) ^ (L - 1)) := by ring
      _ = L * (2 * N) ^ (p + M + L - 1) := by
          rw [← pow_add]
          congr 2
          omega
  have hbadWH_sub : WH.filter badWH ⊆
      (Finset.univ.biUnion (fun j : Fin L =>
        WH.filter (fun wh => MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (R j)) = 0))) ∪
      ((Finset.univ : Finset (Fin S_card)).offDiag.biUnion (fun pair =>
        WH.filter (fun wh =>
          MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (c pair.1 - c pair.2)) = 0))) := by
    intro wh hwh
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, badWH] at hwh ⊢
    rcases hwh with ⟨hmem, ⟨j, hj⟩ | ⟨pair, hpair, hp0⟩⟩
    · left; exact ⟨j, hmem, hj⟩
    · right; exact ⟨pair, hpair, hmem, hp0⟩
  have hcause2 : ((WH.filter badWH) ×ˢ BL).card ≤
      ((∑ j : Fin L, (compHomMv φT (R j)).totalDegree) +
        ∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
          (compHomMv φT (c pair.1 - c pair.2)).totalDegree) * (2 * N) ^ (p + M + L - 1) := by
    rw [Finset.card_product]
    have hcard_union : (WH.filter badWH).card ≤
        (∑ j : Fin L,
          (WH.filter (fun wh =>
            MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (R j)) = 0)).card) +
        (∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
          (WH.filter (fun wh =>
            MvPolynomial.eval (appendVec wh.1 wh.2)
              (compHomMv φT (c pair.1 - c pair.2)) = 0)).card) := by
      refine (Finset.card_le_card hbadWH_sub).trans ((Finset.card_union_le _ _).trans ?_)
      exact Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    calc (WH.filter badWH).card * BL.card
      _ ≤ ((∑ j : Fin L,
              (WH.filter (fun wh =>
                MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (R j)) = 0)).card) +
           (∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
              (WH.filter (fun wh =>
                MvPolynomial.eval (appendVec wh.1 wh.2)
                  (compHomMv φT (c pair.1 - c pair.2)) = 0)).card)) * BL.card :=
          Nat.mul_le_mul_right _ hcard_union
      _ = (∑ j : Fin L,
            (WH.filter (fun wh =>
              MvPolynomial.eval (appendVec wh.1 wh.2) (compHomMv φT (R j)) = 0)).card * BL.card) +
          (∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
            (WH.filter (fun wh =>
              MvPolynomial.eval (appendVec wh.1 wh.2)
                (compHomMv φT (c pair.1 - c pair.2)) = 0)).card * BL.card) := by
          rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul]
      _ ≤ (∑ j : Fin L, (compHomMv φT (R j)).totalDegree * (2 * N) ^ (p + M + L - 1)) +
          (∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
            (compHomMv φT (c pair.1 - c pair.2)).totalDegree * (2 * N) ^ (p + M + L - 1)) := by
          refine Nat.add_le_add (Finset.sum_le_sum fun j _ => hWH_zero_le _ (hR_φ j))
            (Finset.sum_le_sum fun pair hpair => ?_)
          exact hWH_zero_le _ (hc_φ pair.1 pair.2 (Finset.mem_offDiag.mp hpair).2.2)
      _ = ((∑ j : Fin L, (compHomMv φT (R j)).totalDegree) +
            ∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
              (compHomMv φT (c pair.1 - c pair.2)).totalDegree) * (2 * N) ^ (p + M + L - 1) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.add_mul]
  calc (Box.filter bad).card
    _ ≤ ((WH ×ˢ (BL.filter badU)) ∪ ((WH.filter badWH) ×ˢ BL)).card :=
        Finset.card_le_card hbox_sub
    _ ≤ (WH ×ˢ (BL.filter badU)).card + ((WH.filter badWH) ×ˢ BL).card :=
        Finset.card_union_le _ _
    _ ≤ L * (2 * N) ^ (p + M + L - 1) +
        ((∑ j : Fin L, (compHomMv φT (R j)).totalDegree) +
          ∑ pair ∈ (Finset.univ : Finset (Fin S_card)).offDiag,
            (compHomMv φT (c pair.1 - c pair.2)).totalDegree) * (2 * N) ^ (p + M + L - 1) :=
        Nat.add_le_add hcause1 hcause2
    _ = D_tot * (2 * N) ^ (p + M + L - 1) := by
        dsimp [D_tot]
        ring

lemma pow_bound_to_rpow_decay {E K : ℝ} {m N : ℕ}
    (hE : 0 ≤ E) (hK : 0 < K) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hbound : E ^ m ≤ K / (N : ℝ)) :
    E ≤ (K ^ ((m : ℝ)⁻¹)) * (N : ℝ) ^ (-((m : ℝ)⁻¹)) := by
  let _ := hE
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let rhs := (K ^ ((m : ℝ)⁻¹)) * (N : ℝ) ^ (-((m : ℝ)⁻¹))
  have hrhs_nonneg : 0 ≤ rhs :=
    mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hN_pos.le _)
  have hrhs_pow : rhs ^ m = K / (N : ℝ) := by
    dsimp [rhs]
    rw [mul_pow, ← Real.rpow_natCast (K ^ ((m : ℝ)⁻¹)) m,
      ← Real.rpow_natCast ((N : ℝ) ^ (-((m : ℝ)⁻¹))) m,
      ← Real.rpow_mul hK.le, ← Real.rpow_mul hN_pos.le,
      inv_mul_cancel₀ hm_ne, neg_mul, inv_mul_cancel₀ hm_ne,
      Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
  exact le_of_pow_le_pow_left₀ (by omega) hrhs_nonneg (hrhs_pow ▸ hbound)

lemma pet_rhs_le_const_div_N {C_eff : ℝ} (hC : 0 < C_eff) (t D_tot N : ℕ)
    (ht : 1 ≤ t) (hN : 1 ≤ N) {S : ℝ}
    (hS : S ≤ (D_tot : ℝ) * ((2 * N : ℝ) ^ (t - 1))) :
    C_eff / (N : ℝ) + (C_eff / (N : ℝ) ^ t) * S ≤
      (C_eff * (1 + (D_tot : ℝ) * (2 : ℝ) ^ (t - 1))) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have h1 : (C_eff / (N : ℝ) ^ t) * S ≤
      (C_eff / (N : ℝ) ^ t) * ((D_tot : ℝ) * ((2 * N : ℝ) ^ (t - 1))) :=
    mul_le_mul_of_nonneg_left hS (div_nonneg hC.le (pow_nonneg hN_pos.le _))
  have h2 : (C_eff / (N : ℝ) ^ t) * ((D_tot : ℝ) * ((2 * N : ℝ) ^ (t - 1))) =
      (C_eff * ((D_tot : ℝ) * (2 : ℝ) ^ (t - 1))) / (N : ℝ) := by
    have hpowN : (N : ℝ) ^ t = (N : ℝ) ^ (t - 1) * (N : ℝ) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega]
      rw [pow_succ]
    have hpow2N : (2 * N : ℝ) ^ (t - 1) = (2 : ℝ) ^ (t - 1) * (N : ℝ) ^ (t - 1) := by
      rw [mul_pow]
    have hNt_ne : (N : ℝ) ^ (t - 1) ≠ 0 := pow_ne_zero _ hN_ne
    rw [hpowN, hpow2N]
    field_simp
  have h3 : (C_eff * (1 + (D_tot : ℝ) * (2 : ℝ) ^ (t - 1))) / (N : ℝ) =
      C_eff / (N : ℝ) + (C_eff * ((D_tot : ℝ) * (2 : ℝ) ^ (t - 1))) / (N : ℝ) := by
    ring
  linarith

lemma piFinset_fin_zero (s : Fin 0 → Finset ℤ) :
    Fintype.piFinset s = {Fin.elim0} := by
  ext w
  simp only [Fintype.mem_piFinset, Finset.mem_singleton]
  exact ⟨fun _ => Subsingleton.elim w Fin.elim0, fun _ i => i.elim0⟩

/-- Universe-polymorphic lift of the `Type 0` PET inequality for `twistedPolyProd`. -/
lemma lift_twisted_pet_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (out : SymPETOutput r 0) (C_eff : ℝ)
    (hpet0 : match optA with
      | none =>
          ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
            (T₀ : ZrAction r X₀ μ₀) (N : ℕ), 1 ≤ N →
            ∀ (I : Finset ℤ), IsSubintervalOf N I →
            ∀ (f₀ : Fin k → X₀ → ℂ), (∀ m, Measurable (f₀ m)) → (∀ m x, ‖f₀ m x‖ ≤ 1) →
              (∫ x, ‖intervalAvg N I (polyProd T₀.act P f₀ x)‖ ^ 2 ∂μ₀) ^ (2 ^ (out.M + out.L - 1))
                ≤ C_eff / (N : ℝ) +
                  (C_eff / (N : ℝ) ^ (out.M + out.L)) *
                    ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                      ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                        ‖∫ x, boxProd T₀.act
                            (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
                            (fun z => ∏ η : Fin out.S_card,
                              conjPow (out.tau η)
                                (f₀ l (T₀.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z)))
                            x ∂μ₀‖
      | some C =>
          ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
            (T₀ : ZrAction r X₀ μ₀) (C₀ : AdmissibleCocycle T₀ P l),
            C₀.d0 = C.d0 → C₀.i = C.i → C₀.j = C.j → C₀.v = C.v → C₀.q = C.q →
            ∀ (N : ℕ), 1 ≤ N →
            ∀ (I : Finset ℤ), IsSubintervalOf N I →
            ∀ (f₀ : Fin k → X₀ → ℂ), (∀ m, Measurable (f₀ m)) → (∀ m x, ‖f₀ m x‖ ≤ 1) →
              (∫ x, ‖intervalAvg N I (twistedPolyProd T₀ P l (some C₀) f₀ x)‖ ^ 2 ∂μ₀)
                ^ (2 ^ (out.M + out.L - 1))
                ≤ C_eff / (N : ℝ) +
                  (C_eff / (N : ℝ) ^ (out.M + out.L)) *
                    ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                      ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                        ‖∫ x, boxProd T₀.act
                            (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
                            (fun z => ∏ η : Fin out.S_card,
                              conjPow (out.tau η)
                                (f₀ l (T₀.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z)))
                            x ∂μ₀‖)
    (N : ℕ) (hN : 1 ≤ N) (I : Finset ℤ) (hI : IsSubintervalOf N I) :
    (∫ x, ‖intervalAvg N I (twistedPolyProd T P l optA f x)‖ ^ 2 ∂μ) ^ (2 ^ (out.M + out.L - 1))
      ≤ C_eff / (N : ℝ) +
        (C_eff / (N : ℝ) ^ (out.M + out.L)) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
            ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
              ‖∫ x, boxProd T.act
                  (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
                  (fun z => ∏ η : Fin out.S_card,
                    conjPow (out.tau η)
                      (f l (T.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z)))
                  x ∂μ‖ := by
  cases optA with
  | none =>
      let V : Type := Fin k → UnitDisk
      let obs : X → V := fun x m => ⟨f m x, hfb m x⟩
      have hobs : Measurable obs := Measurable.of_eval fun m => (hfm m).subtype_mk
      have hπ : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
      let S := orbitShift T obs hobs
      let f₀ : Fin k → OrbitSpace r V → ℂ := fun m ω => ((ω 0) m).1
      have hf₀m : ∀ m, Measurable (f₀ m) := fun m =>
        measurable_subtypeVal.comp ((measurable_pi_apply m).comp (measurable_pi_apply 0))
      have hf₀b : ∀ m ω, ‖f₀ m ω‖ ≤ 1 := fun m ω => ((ω 0) m).2
      have hf₀_pull : ∀ (m : Fin k) (v : Fin r → ℤ) (x : X),
          f₀ m (S.act v (orbitMap T.act obs x)) = f m (T.act v x) := by
        intro m v x
        change ((S.act v (orbitMap T.act obs x) 0) m).1 = f m (T.act v x)
        rw [orbitEval_act T obs hobs v x]
      have hLHS : ∫ ω, ‖intervalAvg N I (polyProd S.act P f₀ ω)‖ ^ 2 ∂(orbitMeasure μ T obs) =
          ∫ x, ‖intervalAvg N I (polyProd T.act P f x)‖ ^ 2 ∂μ := by
        have hm0 : Measurable (fun ω => ‖intervalAvg N I (polyProd S.act P f₀ ω)‖ ^ 2) :=
          ((measurable_intervalAvg N I (measurable_polyProd S P f₀ hf₀m)).norm).pow_const 2
        rw [integral_map hπ.aemeasurable hm0.aestronglyMeasurable]
        congr 1; ext x
        have hp : polyProd S.act P f₀ (orbitMap T.act obs x) = polyProd T.act P f x := by
          ext n; unfold polyProd; refine Finset.prod_congr rfl fun m _ => hf₀_pull m _ x
        rw [hp]
      have hRHS_box : ∀ (h : Fin out.M → ℤ) (u : Fin out.L → ℤ),
          ∫ ω, boxProd S.act (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
            (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
              (f₀ l (S.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) ω
            ∂(orbitMeasure μ T obs) =
          ∫ x, boxProd T.act (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
            (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
              (f l (T.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) x ∂μ := by
        intro h u
        have hm_inner : Measurable (fun z : OrbitSpace r V => ∏ η : Fin out.S_card,
            conjPow (out.tau η)
              (f₀ l (S.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) :=
          Finset.measurable_prod Finset.univ fun η _ =>
            measurable_conjPow_comp _ _ ((hf₀m l).comp (S.mp _).measurable)
        have hm_box := measurable_boxProd S
          (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u hm_inner
        rw [integral_map hπ.aemeasurable hm_box.aestronglyMeasurable]
        congr 1; ext x
        unfold boxProd
        refine Finset.prod_congr rfl fun ε _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun η _ => ?_
        congr 1
        rw [← orbitMap_equivariant T obs hobs _ x, hf₀_pull]
      have h0 := hpet0 (OrbitSpace r V) (orbitMeasure μ T obs) S N hN I hI f₀ hf₀m hf₀b
      rw [hLHS] at h0
      simp_rw [hRHS_box] at h0
      exact h0
  | some C =>
      let V : Type := (Fin k → UnitDisk) × Matrix.unitaryGroup (Fin C.d0) ℂ
      let obs : X → V := fun x => (fun m => ⟨f m x, hfb m x⟩, C.A x)
      have hobs : Measurable obs :=
        (Measurable.of_eval fun m => (hfm m).subtype_mk).prodMk C.hA
      have hπ : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
      let S := orbitShift T obs hobs
      let f₀ : Fin k → OrbitSpace r V → ℂ := fun m ω => (((ω 0).1) m).1
      have hf₀m : ∀ m, Measurable (f₀ m) := fun m =>
        measurable_subtypeVal.comp
          ((measurable_pi_apply m).comp (measurable_fst.comp (measurable_pi_apply 0)))
      have hf₀b : ∀ m ω, ‖f₀ m ω‖ ≤ 1 := fun m ω => (((ω 0).1) m).2
      let A₀ : OrbitSpace r V → Matrix.unitaryGroup (Fin C.d0) ℂ := fun ω => (ω 0).2
      have hA₀ : Measurable A₀ := measurable_snd.comp (measurable_pi_apply 0)
      let C₀ : AdmissibleCocycle S P l :=
        { hk := C.hk, d0 := C.d0, hd0 := C.hd0, i := C.i, j := C.j,
          hij := C.hij, hil := C.hil, hjl := C.hjl, v := C.v, q := C.q,
          hPq := C.hPq, hdeg := C.hdeg, A := A₀, hA := hA₀, a := C.a, b := C.b }
      have hf₀_pull : ∀ (m : Fin k) (v : Fin r → ℤ) (x : X),
          f₀ m (S.act v (orbitMap T.act obs x)) = f m (T.act v x) := by
        intro m v x
        change (((S.act v (orbitMap T.act obs x) 0).1) m).1 = f m (T.act v x)
        rw [orbitEval_act T obs hobs v x]
      have hA₀_pull : ∀ x : X, A₀ (orbitMap T.act obs x) = C.A x := by
        intro x
        change (obs (T.act 0 x)).2 = C.A x
        rw [T.act_zero]
      have hsemiconj : ∀ v : Fin r → ℤ, Function.Semiconj (orbitMap T.act obs) (T.act v) (S.act v) :=
        orbitMap_equivariant T obs hobs
      have htwist_pull : ∀ (x : X) (n : ℤ),
          twistedPolyProd S P l (some C₀) f₀ (orbitMap T.act obs x) n =
            twistedPolyProd T P l (some C) f x n := by
        intro x n
        dsimp [twistedPolyProd, C₀]
        have h1 : polyProd S.act P f₀ (orbitMap T.act obs x) n = polyProd T.act P f x n :=
          Finset.prod_congr rfl fun m _ => hf₀_pull m _ x
        have h2 : cocycleInt (S.act C.v) (S.act (-C.v)) A₀ (C.q.eval n)
            (S.act (evalPolyVec (P C.j) n) (orbitMap T.act obs x)) =
          cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x) := by
          rw [← orbitMap_equivariant T obs hobs (evalPolyVec (P C.j) n) x]
          exact semiconj_cocycleInt _ _ _ _ (orbitMap T.act obs) (hsemiconj C.v) (hsemiconj (-C.v))
            C.A A₀ hA₀_pull (C.q.eval n) _
        rw [h1, h2]
      have hLHS : ∫ ω, ‖intervalAvg N I (twistedPolyProd S P l (some C₀) f₀ ω)‖ ^ 2
            ∂(orbitMeasure μ T obs) =
          ∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ := by
        have hm0 : Measurable
            (fun ω => ‖intervalAvg N I (twistedPolyProd S P l (some C₀) f₀ ω)‖ ^ 2) :=
          ((measurable_intervalAvg N I
            (measurable_twistedPolyProd S P l (some C₀) f₀ hf₀m)).norm).pow_const 2
        rw [integral_map hπ.aemeasurable hm0.aestronglyMeasurable]
        congr 1; ext x
        have hp : twistedPolyProd S P l (some C₀) f₀ (orbitMap T.act obs x) =
            twistedPolyProd T P l (some C) f x := funext (htwist_pull x)
        rw [hp]
      have hRHS_box : ∀ (h : Fin out.M → ℤ) (u : Fin out.L → ℤ),
          ∫ ω, boxProd S.act (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
            (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
              (f₀ l (S.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) ω
            ∂(orbitMeasure μ T obs) =
          ∫ x, boxProd T.act (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
            (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
              (f l (T.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) x ∂μ := by
        intro h u
        have hm_inner : Measurable (fun z : OrbitSpace r V => ∏ η : Fin out.S_card,
            conjPow (out.tau η)
              (f₀ l (S.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z))) :=
          Finset.measurable_prod Finset.univ fun η _ =>
            measurable_conjPow_comp _ _ ((hf₀m l).comp (S.mp _).measurable)
        have hm_box := measurable_boxProd S
          (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u hm_inner
        rw [integral_map hπ.aemeasurable hm_box.aestronglyMeasurable]
        congr 1; ext x
        unfold boxProd
        refine Finset.prod_congr rfl fun ε _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun η _ => ?_
        congr 1
        rw [← orbitMap_equivariant T obs hobs _ x, hf₀_pull]
      have h0 := hpet0 (OrbitSpace r V) (orbitMeasure μ T obs) S C₀ rfl rfl rfl rfl rfl
        N hN I hI f₀ hf₀m hf₀b
      rw [hLHS] at h0
      simp_rw [hRHS_box] at h0
      exact h0

lemma lift_twisted_pet_Uk
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (s : ℕ) (out_s : SymPETOutput r (s + 1)) (C_eff : ℝ)
    (hpet0 : match optA with
      | none =>
          ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
            (T₀ : ZrAction r X₀ μ₀) (N : ℕ), 1 ≤ N →
            ∀ (f₀ : Fin k → X₀ → ℂ), (∀ m, Measurable (f₀ m)) → (∀ m x, ‖f₀ m x‖ ≤ 1) →
              (∫ x, (gowersNorm (s + 1) N (polyProd T₀.act P f₀ x)) ^ (2 ^ (s + 1)) ∂μ₀)
                ^ (2 ^ (out_s.M + out_s.L))
                ≤ C_eff / (N : ℝ) +
                  (C_eff / (N : ℝ) ^ (s + 1 + out_s.M + out_s.L)) *
                    ∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                      ∑ h ∈ Fintype.piFinset (fun _ : Fin out_s.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                        ∑ u ∈ Fintype.piFinset (fun _ : Fin out_s.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                          ‖∫ x, boxProd T₀.act
                              (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
                              (fun z => ∏ η : Fin out_s.S_card,
                                conjPow (out_s.tau η)
                                  (f₀ l (T₀.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z)))
                              x ∂μ₀‖
      | some C =>
          ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
            (T₀ : ZrAction r X₀ μ₀) (C₀ : AdmissibleCocycle T₀ P l),
            C₀.d0 = C.d0 → C₀.i = C.i → C₀.j = C.j → C₀.v = C.v → C₀.q = C.q →
            ∀ (N : ℕ), 1 ≤ N →
            ∀ (f₀ : Fin k → X₀ → ℂ), (∀ m, Measurable (f₀ m)) → (∀ m x, ‖f₀ m x‖ ≤ 1) →
              (∫ x, (gowersNorm (s + 1) N (twistedPolyProd T₀ P l (some C₀) f₀ x))
                ^ (2 ^ (s + 1)) ∂μ₀) ^ (2 ^ (out_s.M + out_s.L))
                ≤ C_eff / (N : ℝ) +
                  (C_eff / (N : ℝ) ^ (s + 1 + out_s.M + out_s.L)) *
                    ∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                      ∑ h ∈ Fintype.piFinset (fun _ : Fin out_s.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                        ∑ u ∈ Fintype.piFinset (fun _ : Fin out_s.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                          ‖∫ x, boxProd T₀.act
                              (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
                              (fun z => ∏ η : Fin out_s.S_card,
                                conjPow (out_s.tau η)
                                  (f₀ l (T₀.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z)))
                              x ∂μ₀‖)
    (N : ℕ) (hN : 1 ≤ N) :
    (∫ x, (gowersNorm (s + 1) N (twistedPolyProd T P l optA f x)) ^ (2 ^ (s + 1)) ∂μ)
      ^ (2 ^ (out_s.M + out_s.L))
      ≤ C_eff / (N : ℝ) +
        (C_eff / (N : ℝ) ^ (s + 1 + out_s.M + out_s.L)) *
          ∑ w ∈ Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
            ∑ h ∈ Fintype.piFinset (fun _ : Fin out_s.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
              ∑ u ∈ Fintype.piFinset (fun _ : Fin out_s.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                ‖∫ x, boxProd T.act
                    (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
                    (fun z => ∏ η : Fin out_s.S_card,
                      conjPow (out_s.tau η)
                        (f l (T.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z)))
                    x ∂μ‖ := by
  cases optA with
  | none =>
      let V : Type := Fin k → UnitDisk
      let obs : X → V := fun x m => ⟨f m x, hfb m x⟩
      have hobs : Measurable obs := Measurable.of_eval fun m => (hfm m).subtype_mk
      have hπ : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
      let S := orbitShift T obs hobs
      let f₀ : Fin k → OrbitSpace r V → ℂ := fun m ω => ((ω 0) m).1
      have hf₀m : ∀ m, Measurable (f₀ m) := fun m =>
        measurable_subtypeVal.comp ((measurable_pi_apply m).comp (measurable_pi_apply 0))
      have hf₀b : ∀ m ω, ‖f₀ m ω‖ ≤ 1 := fun m ω => ((ω 0) m).2
      have hf₀_pull : ∀ (m : Fin k) (v : Fin r → ℤ) (x : X),
          f₀ m (S.act v (orbitMap T.act obs x)) = f m (T.act v x) := by
        intro m v x
        change ((S.act v (orbitMap T.act obs x) 0) m).1 = f m (T.act v x)
        rw [orbitEval_act T obs hobs v x]
      have hLHS : ∫ ω, (gowersNorm (s + 1) N (polyProd S.act P f₀ ω)) ^ (2 ^ (s + 1))
            ∂(orbitMeasure μ T obs) =
          ∫ x, (gowersNorm (s + 1) N (polyProd T.act P f x)) ^ (2 ^ (s + 1)) ∂μ := by
        have hm0 : Measurable
            (fun ω => (gowersNorm (s + 1) N (polyProd S.act P f₀ ω)) ^ (2 ^ (s + 1))) :=
          (measurable_gowersNorm (s + 1) N (measurable_polyProd S P f₀ hf₀m)).pow_const _
        rw [integral_map hπ.aemeasurable hm0.aestronglyMeasurable]
        congr 1; ext x
        have hp : polyProd S.act P f₀ (orbitMap T.act obs x) = polyProd T.act P f x := by
          ext n; unfold polyProd; refine Finset.prod_congr rfl fun m _ => hf₀_pull m _ x
        rw [hp]
      have hRHS_box : ∀ (w : Fin (s + 1) → ℤ) (h : Fin out_s.M → ℤ) (u : Fin out_s.L → ℤ),
          ∫ ω, boxProd S.act (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
            (fun z => ∏ η : Fin out_s.S_card, conjPow (out_s.tau η)
              (f₀ l (S.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) ω
            ∂(orbitMeasure μ T obs) =
          ∫ x, boxProd T.act (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
            (fun z => ∏ η : Fin out_s.S_card, conjPow (out_s.tau η)
              (f l (T.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) x ∂μ := by
        intro w h u
        have hm_inner : Measurable (fun z : OrbitSpace r V => ∏ η : Fin out_s.S_card,
            conjPow (out_s.tau η)
              (f₀ l (S.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) :=
          Finset.measurable_prod Finset.univ fun η _ =>
            measurable_conjPow_comp _ _ ((hf₀m l).comp (S.mp _).measurable)
        have hm_box := measurable_boxProd S
          (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u hm_inner
        rw [integral_map hπ.aemeasurable hm_box.aestronglyMeasurable]
        congr 1; ext x
        unfold boxProd
        refine Finset.prod_congr rfl fun ε _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun η _ => ?_
        congr 1
        rw [← orbitMap_equivariant T obs hobs _ x, hf₀_pull]
      have h0 := hpet0 (OrbitSpace r V) (orbitMeasure μ T obs) S N hN f₀ hf₀m hf₀b
      rw [hLHS] at h0
      simp_rw [hRHS_box] at h0
      exact h0
  | some C =>
      let V : Type := (Fin k → UnitDisk) × Matrix.unitaryGroup (Fin C.d0) ℂ
      let obs : X → V := fun x => (fun m => ⟨f m x, hfb m x⟩, C.A x)
      have hobs : Measurable obs :=
        (Measurable.of_eval fun m => (hfm m).subtype_mk).prodMk C.hA
      have hπ : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
      let S := orbitShift T obs hobs
      let f₀ : Fin k → OrbitSpace r V → ℂ := fun m ω => (((ω 0).1) m).1
      have hf₀m : ∀ m, Measurable (f₀ m) := fun m =>
        measurable_subtypeVal.comp
          ((measurable_pi_apply m).comp (measurable_fst.comp (measurable_pi_apply 0)))
      have hf₀b : ∀ m ω, ‖f₀ m ω‖ ≤ 1 := fun m ω => (((ω 0).1) m).2
      let A₀ : OrbitSpace r V → Matrix.unitaryGroup (Fin C.d0) ℂ := fun ω => (ω 0).2
      have hA₀ : Measurable A₀ := measurable_snd.comp (measurable_pi_apply 0)
      let C₀ : AdmissibleCocycle S P l :=
        { hk := C.hk, d0 := C.d0, hd0 := C.hd0, i := C.i, j := C.j,
          hij := C.hij, hil := C.hil, hjl := C.hjl, v := C.v, q := C.q,
          hPq := C.hPq, hdeg := C.hdeg, A := A₀, hA := hA₀, a := C.a, b := C.b }
      have hf₀_pull : ∀ (m : Fin k) (v : Fin r → ℤ) (x : X),
          f₀ m (S.act v (orbitMap T.act obs x)) = f m (T.act v x) := by
        intro m v x
        change (((S.act v (orbitMap T.act obs x) 0).1) m).1 = f m (T.act v x)
        rw [orbitEval_act T obs hobs v x]
      have hA₀_pull : ∀ x : X, A₀ (orbitMap T.act obs x) = C.A x := by
        intro x
        change (obs (T.act 0 x)).2 = C.A x
        rw [T.act_zero]
      have hsemiconj : ∀ v : Fin r → ℤ, Function.Semiconj (orbitMap T.act obs) (T.act v) (S.act v) :=
        orbitMap_equivariant T obs hobs
      have htwist_pull : ∀ (x : X) (n : ℤ),
          twistedPolyProd S P l (some C₀) f₀ (orbitMap T.act obs x) n =
            twistedPolyProd T P l (some C) f x n := by
        intro x n
        dsimp [twistedPolyProd, C₀]
        have h1 : polyProd S.act P f₀ (orbitMap T.act obs x) n = polyProd T.act P f x n :=
          Finset.prod_congr rfl fun m _ => hf₀_pull m _ x
        have h2 : cocycleInt (S.act C.v) (S.act (-C.v)) A₀ (C.q.eval n)
            (S.act (evalPolyVec (P C.j) n) (orbitMap T.act obs x)) =
          cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x) := by
          rw [← orbitMap_equivariant T obs hobs (evalPolyVec (P C.j) n) x]
          exact semiconj_cocycleInt _ _ _ _ (orbitMap T.act obs) (hsemiconj C.v) (hsemiconj (-C.v))
            C.A A₀ hA₀_pull (C.q.eval n) _
        rw [h1, h2]
      have hLHS : ∫ ω, (gowersNorm (s + 1) N
            (twistedPolyProd S P l (some C₀) f₀ ω)) ^ (2 ^ (s + 1)) ∂(orbitMeasure μ T obs) =
          ∫ x, (gowersNorm (s + 1) N
            (twistedPolyProd T P l (some C) f x)) ^ (2 ^ (s + 1)) ∂μ := by
        have hm0 : Measurable (fun ω =>
            (gowersNorm (s + 1) N (twistedPolyProd S P l (some C₀) f₀ ω)) ^ (2 ^ (s + 1))) :=
          (measurable_gowersNorm (s + 1) N
            (measurable_twistedPolyProd S P l (some C₀) f₀ hf₀m)).pow_const _
        rw [integral_map hπ.aemeasurable hm0.aestronglyMeasurable]
        congr 1; ext x
        have hp : twistedPolyProd S P l (some C₀) f₀ (orbitMap T.act obs x) =
            twistedPolyProd T P l (some C) f x := funext (htwist_pull x)
        rw [hp]
      have hRHS_box : ∀ (w : Fin (s + 1) → ℤ) (h : Fin out_s.M → ℤ) (u : Fin out_s.L → ℤ),
          ∫ ω, boxProd S.act (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
            (fun z => ∏ η : Fin out_s.S_card, conjPow (out_s.tau η)
              (f₀ l (S.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) ω
            ∂(orbitMeasure μ T obs) =
          ∫ x, boxProd T.act (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u
            (fun z => ∏ η : Fin out_s.S_card, conjPow (out_s.tau η)
              (f l (T.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) x ∂μ := by
        intro w h u
        have hm_inner : Measurable (fun z : OrbitSpace r V => ∏ η : Fin out_s.S_card,
            conjPow (out_s.tau η)
              (f₀ l (S.act (evalMvPolyVec (out_s.c η) (appendVec w h)) z))) :=
          Finset.measurable_prod Finset.univ fun η _ =>
            measurable_conjPow_comp _ _ ((hf₀m l).comp (S.mp _).measurable)
        have hm_box := measurable_boxProd S
          (fun j => evalMvPolyVec (out_s.R j) (appendVec w h)) u hm_inner
        rw [integral_map hπ.aemeasurable hm_box.aestronglyMeasurable]
        congr 1; ext x
        unfold boxProd
        refine Finset.prod_congr rfl fun ε _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun η _ => ?_
        congr 1
        rw [← orbitMap_equivariant T obs hobs _ x, hf₀_pull]
      have h0 := hpet0 (OrbitSpace r V) (orbitMeasure μ T obs) S C₀ rfl rfl rfl rfl rfl
        N hN f₀ hf₀m hf₀b
      rw [hLHS] at h0
      simp_rw [hRHS_box] at h0
      exact h0

lemma totalDegree_compHomMv_le {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (R : MvPolyVec r t) :
    (compHomMv φ R).totalDegree ≤ degMvPolyVec R := by
  unfold compHomMv degMvPolyVec
  have hsum : ∀ (s : Finset (Fin r)),
      (∑ c ∈ s, MvPolynomial.C (φ (Pi.single c 1)) * R c).totalDegree ≤
        Finset.univ.sup (fun c => (R c).totalDegree) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact Finset.le_sup (f := fun c => (R c).totalDegree) (Finset.mem_univ a)
  exact hsum Finset.univ

lemma degMvPolyVec_projMvPolyVec_le {r t : ℕ} (v : Fin r → ℤ) (Q : MvPolyVec (r + 1) t) :
    degMvPolyVec (projMvPolyVec v Q) ≤ degMvPolyVec Q := by
  unfold degMvPolyVec projMvPolyVec
  refine Finset.sup_le fun c _ => ?_
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  refine max_le ?_ ?_
  · exact Finset.le_sup (f := fun i => (Q i).totalDegree) (Finset.mem_univ c.castSucc)
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact Finset.le_sup (f := fun i => (Q i).totalDegree) (Finset.mem_univ (Fin.last r))

end DecayHelpers

/-- Theorem 2(a): Quantitative polynomial decay `O(N^{-γ})` in `L^2` and `O(N^{-γ_s})` in every
`2^{s+1}`-th Gowers moment for bounded `φ`-martingale differences, with constants `(γ, C)` and
`(γ_s, C_s)` depending ONLY on `(P, l)` and the discrete cocycle shape `spec`. -/
theorem theorem_2_a_martingale_decay
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    (spec : Option (CocycleSpec k)) :
    (∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧
      ∀ {G X : Type} [AddCommGroup G] [_mX : MeasurableSpace X]
        {μ : Measure X} [IsProbabilityMeasure μ]
        (A : MPAction G X μ) (T_gens : Fin r → G)
        (φ : G →+ ℤ), IsPolyTransverse P l (pullbackHom φ T_gens) →
        ∀ (CF : CovariantFiltration A φ)
          (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l)),
          MatchesCocycleSpec spec optA →
          ∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) →
          ∀ (m₀ : ℤ), Measurable[CF.F m₀] (f l) → μ[f l | CF.F (m₀ - 1)] =ᵐ[μ] 0 →
          ∀ (N : ℕ), 1 ≤ N → ∀ (I : Finset ℤ), IsSubintervalOf N I →
            Real.sqrt (∫ x, ‖intervalAvg N I
              (twistedPolyProd (A.pullbackZr T_gens) P l optA f x)‖ ^ 2 ∂μ)
            ≤ C * (N : ℝ) ^ (-γ)) ∧
    (∀ s : ℕ, 1 ≤ s → ∃ γ_s C_s : ℝ, 0 < γ_s ∧ 0 < C_s ∧
      ∀ {G X : Type} [AddCommGroup G] [_mX : MeasurableSpace X]
        {μ : Measure X} [IsProbabilityMeasure μ]
        (A : MPAction G X μ) (T_gens : Fin r → G)
        (φ : G →+ ℤ), IsPolyTransverse P l (pullbackHom φ T_gens) →
        ∀ (CF : CovariantFiltration A φ)
          (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l)),
          MatchesCocycleSpec spec optA →
          ∀ (f : Fin k → X → ℂ), (∀ m, Measurable (f m)) → (∀ m x, ‖f m x‖ ≤ 1) →
          ∀ (m₀ : ℤ), Measurable[CF.F m₀] (f l) → μ[f l | CF.F (m₀ - 1)] =ᵐ[μ] 0 →
          ∀ (N : ℕ), 1 ≤ N →
            ∫ x, (gowersNorm (s + 1) N
              (twistedPolyProd (A.pullbackZr T_gens) P l optA f x)) ^ (2 ^ (s + 1)) ∂μ
            ≤ C_s * (N : ℝ) ^ (-γ_s)) := by
  have hc_ne_of_deg : ∀ {t S_card : ℕ} (φT : (Fin r → ℤ) →+ ℤ) {c : Fin S_card → MvPolyVec r t},
      (∀ η η' : Fin S_card, η ≠ η' → 1 ≤ (compHomMv φT (c η - c η')).totalDegree) →
      (∀ η η' : Fin S_card, η ≠ η' → compHomMv φT (c η - c η') ≠ 0) := by
    intro t S_card φT c hdeg η η' hne hzero
    have := hdeg η η' hne
    rw [hzero, MvPolynomial.totalDegree_zero] at this
    omega
  cases spec with
  | none =>
    refine ⟨?_, ?_⟩
    · obtain ⟨out, _, hpet, htrans⟩ := theorem_1_a_c hr hk P l hPl hdiff
      let D_tot_unif : ℕ :=
        out.L + (∑ j : Fin out.L, degMvPolyVec (out.R j)) +
          ∑ pair ∈ (Finset.univ : Finset (Fin out.S_card)).offDiag,
            degMvPolyVec (out.c pair.1 - out.c pair.2)
      let K : ℝ := out.C_Q * (1 + (D_tot_unif : ℝ) * (2 : ℝ) ^ (out.M + out.L - 1))
      have hK : 0 < K := mul_pos out.hC (by positivity)
      let m : ℕ := 2 ^ (out.M + out.L)
      have hm : 1 ≤ m := Nat.one_le_two_pow
      have hm_inv_pos : 0 < ((m : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm)
      refine ⟨((m : ℝ)⁻¹), K ^ ((m : ℝ)⁻¹), hm_inv_pos, Real.rpow_pos_of_pos hK _, ?_⟩
      intro G X _ mX μ _ A T_gens φ hφ CF optA hspec f hfm hfb m₀ hfl_meas hfl_mart N hN I hI
      cases optA with
      | some _ => cases hspec
      | none =>
        let T := A.pullbackZr T_gens
        let φT := pullbackHom φ T_gens
        obtain ⟨hR_φ, hc_deg⟩ := htrans φT hφ
        have hc_φ := hc_ne_of_deg φT hc_deg
        have hE_nonneg :
            0 ≤ ∫ x, ‖intervalAvg N I (twistedPolyProd T P l none f x)‖ ^ 2 ∂μ :=
          integral_nonneg fun _ => sq_nonneg _
        have hsqrt_pow :
            (Real.sqrt (∫ x, ‖intervalAvg N I (twistedPolyProd T P l none f x)‖ ^ 2 ∂μ)) ^ m =
              (∫ x, ‖intervalAvg N I (twistedPolyProd T P l none f x)‖ ^ 2 ∂μ)
                ^ (2 ^ (out.M + out.L - 1)) := by
          have hm_eq : m = 2 * 2 ^ (out.M + out.L - 1) := by
            change 2 ^ (out.M + out.L) = 2 * 2 ^ (out.M + out.L - 1)
            have hML : out.M + out.L = (out.M + out.L - 1) + 1 := by have := out.hL; omega
            conv_lhs => rw [hML]
            rw [pow_succ, mul_comm]
          rw [hm_eq, pow_mul, Real.sq_sqrt hE_nonneg]
        have hbox := peeled_box_sum_bound (p := 0) out.hL out.hS A T_gens φ CF
          m₀ (f l) hfl_meas (hfb l) hfl_mart out.tau out.R out.c hR_φ hc_φ N hN
        rw [piFinset_fin_zero, Finset.sum_singleton] at hbox
        have hD_le :
            out.L + (∑ j : Fin out.L, (compHomMv φT (out.R j)).totalDegree) +
              ∑ pair ∈ (Finset.univ : Finset (Fin out.S_card)).offDiag,
                (compHomMv φT (out.c pair.1 - out.c pair.2)).totalDegree ≤ D_tot_unif := by
          dsimp only [D_tot_unif]
          gcongr
          · exact totalDegree_compHomMv_le φT (out.R _)
          · exact totalDegree_compHomMv_le φT (out.c _ - out.c _)
        have hbox_unif := hbox.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD_le) (by positivity))
        have h1 : (∫ x, ‖intervalAvg N I (twistedPolyProd T P l none f x)‖ ^ 2 ∂μ)
              ^ (2 ^ (out.M + out.L - 1)) ≤
            out.C_Q / (N : ℝ) +
              (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
                ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                  ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                    ‖∫ x, boxProd T.act
                        (fun j => evalMvPolyVec (out.R j) (appendVec Fin.elim0 h)) u
                        (fun z => ∏ η : Fin out.S_card,
                          conjPow (out.tau η)
                            (f l (T.act (evalMvPolyVec (out.c η) (appendVec Fin.elim0 h)) z)))
                        x ∂μ‖ := hpet X μ T N hN I hI f hfm hfb
        have h2 := pet_rhs_le_const_div_N out.hC (out.M + out.L) D_tot_unif N
          (by have := out.hL; omega) hN (by simpa only [Nat.zero_add] using hbox_unif)
        have hpow_le :
            (Real.sqrt (∫ x, ‖intervalAvg N I (twistedPolyProd T P l none f x)‖ ^ 2 ∂μ)) ^ m ≤
              K / (N : ℝ) := by
          rw [hsqrt_pow]
          exact h1.trans h2
        exact pow_bound_to_rpow_decay (Real.sqrt_nonneg _) hK hm hN hpow_le
    · intro s hs
      obtain ⟨out_s, _, hpet_s, htrans_s⟩ := theorem_1_b_c hr hk P l hPl hdiff s hs
      let D_tot_unif : ℕ :=
        out_s.L + (∑ j : Fin out_s.L, degMvPolyVec (out_s.R j)) +
          ∑ pair ∈ (Finset.univ : Finset (Fin out_s.S_card)).offDiag,
            degMvPolyVec (out_s.c pair.1 - out_s.c pair.2)
      let K : ℝ := out_s.C_Q * (1 + (D_tot_unif : ℝ) * (2 : ℝ) ^ (s + 1 + out_s.M + out_s.L - 1))
      have hK : 0 < K := mul_pos out_s.hC (by positivity)
      let m : ℕ := 2 ^ (out_s.M + out_s.L)
      have hm : 1 ≤ m := Nat.one_le_two_pow
      have hm_inv_pos : 0 < ((m : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm)
      refine ⟨((m : ℝ)⁻¹), K ^ ((m : ℝ)⁻¹), hm_inv_pos, Real.rpow_pos_of_pos hK _, ?_⟩
      intro G X _ mX μ _ A T_gens φ hφ CF optA hspec f hfm hfb m₀ hfl_meas hfl_mart N hN
      cases optA with
      | some _ => cases hspec
      | none =>
        let T := A.pullbackZr T_gens
        let φT := pullbackHom φ T_gens
        obtain ⟨hR_φ, hc_deg⟩ := htrans_s φT hφ
        have hc_φ := hc_ne_of_deg φT hc_deg
        have hE_nonneg :
            0 ≤ ∫ x, (gowersNorm (s + 1) N (twistedPolyProd T P l none f x)) ^ (2 ^ (s + 1)) ∂μ :=
          integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
        have hbox := peeled_box_sum_bound (p := s + 1) out_s.hL out_s.hS A T_gens φ CF
          m₀ (f l) hfl_meas (hfb l) hfl_mart out_s.tau out_s.R out_s.c hR_φ hc_φ N hN
        have hD_le :
            out_s.L + (∑ j : Fin out_s.L, (compHomMv φT (out_s.R j)).totalDegree) +
              ∑ pair ∈ (Finset.univ : Finset (Fin out_s.S_card)).offDiag,
                (compHomMv φT (out_s.c pair.1 - out_s.c pair.2)).totalDegree ≤ D_tot_unif := by
          dsimp only [D_tot_unif]
          gcongr
          · exact totalDegree_compHomMv_le φT (out_s.R _)
          · exact totalDegree_compHomMv_le φT (out_s.c _ - out_s.c _)
        have hbox_unif := hbox.trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD_le) (by positivity))
        have h1 := hpet_s X μ T N hN f hfm hfb
        have h2 := pet_rhs_le_const_div_N out_s.hC (s + 1 + out_s.M + out_s.L) D_tot_unif N
          (by have := out_s.hL; omega) hN hbox_unif
        exact pow_bound_to_rpow_decay hE_nonneg hK hm hN (h1.trans h2)
  | some sp =>
    by_cases hvalid : 3 ≤ k ∧ sp.i ≠ sp.j ∧ sp.i ≠ l ∧ sp.j ≠ l ∧ 1 ≤ sp.d0
    · obtain ⟨hk3, hij, hil, hjl, hd0⟩ := hvalid
      obtain ⟨_, _, ⟨out_tilde, hpet_all⟩, hpet_s_all⟩ :=
        theorem_1_d_cocycle_lift hr hk3 P l hPl hdiff sp.i sp.j hij hil hjl sp.q
      have hd0_pos : (0 : ℝ) < (sp.d0 : ℝ) := Nat.cast_pos.mpr hd0
      refine ⟨?_, ?_⟩
      · let C_eff : ℝ := (sp.d0 : ℝ) ^ (2 ^ (out_tilde.M + out_tilde.L)) * out_tilde.C_Q
        have hC_eff : 0 < C_eff := mul_pos (pow_pos hd0_pos _) out_tilde.hC
        let D_tot_unif : ℕ :=
          out_tilde.L + (∑ j : Fin out_tilde.L, degMvPolyVec (out_tilde.R j)) +
            ∑ pair ∈ (Finset.univ : Finset (Fin out_tilde.S_card)).offDiag,
              degMvPolyVec (out_tilde.c pair.1 - out_tilde.c pair.2)
        let K : ℝ := C_eff * (1 + (D_tot_unif : ℝ) * (2 : ℝ) ^ (out_tilde.M + out_tilde.L - 1))
        have hK : 0 < K := by dsimp [K]; positivity
        let m : ℕ := 2 ^ (out_tilde.M + out_tilde.L)
        have hm : 1 ≤ m := Nat.one_le_two_pow
        have hm_inv_pos : 0 < ((m : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm)
        refine ⟨((m : ℝ)⁻¹), K ^ ((m : ℝ)⁻¹), hm_inv_pos, Real.rpow_pos_of_pos hK _, ?_⟩
        intro G X _ mX μ _ A T_gens φ hφ CF optA hspec f hfm hfb m₀ hfl_meas hfl_mart N hN I hI
        cases optA with
        | none => cases hspec
        | some C =>
          obtain ⟨hCi, hCj, hCq, hCd0⟩ := hspec
          let T := A.pullbackZr T_gens
          let φT := pullbackHom φ T_gens
          have hPq_sp : ∀ c : Fin r, (P sp.i - P sp.j) c = sp.q * Polynomial.C (C.v c) := by
            simpa [hCi, hCj, hCq] using C.hPq
          have hdeg_sp : sp.q.natDegree ≤ degPolyVec (P l - P sp.i) := by
            simpa [hCi, hCq] using C.hdeg
          obtain ⟨_, _, htrans, hpet⟩ := hpet_all C.v hPq_sp hdeg_sp
          obtain ⟨hR_φ, hc_deg⟩ := htrans φT hφ
          have hc_φ := hc_ne_of_deg φT hc_deg
          let R_proj : Fin out_tilde.L → MvPolyVec r (0 + out_tilde.M) :=
            fun a => projMvPolyVec C.v (out_tilde.R a)
          let c_proj : Fin out_tilde.S_card → MvPolyVec r (0 + out_tilde.M) :=
            fun η => projMvPolyVec C.v (out_tilde.c η)
          have hE_nonneg :
              0 ≤ ∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ :=
            integral_nonneg fun _ => sq_nonneg _
          have hsqrt_pow :
              (Real.sqrt (∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ)) ^ m =
                (∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ)
                  ^ (2 ^ (out_tilde.M + out_tilde.L - 1)) := by
            have hm_eq : m = 2 * 2 ^ (out_tilde.M + out_tilde.L - 1) := by
              change 2 ^ (out_tilde.M + out_tilde.L) = 2 * 2 ^ (out_tilde.M + out_tilde.L - 1)
              have hML : out_tilde.M + out_tilde.L = (out_tilde.M + out_tilde.L - 1) + 1 := by
                have := out_tilde.hL; omega
              conv_lhs => rw [hML]
              rw [pow_succ, mul_comm]
            rw [hm_eq, pow_mul, Real.sq_sqrt hE_nonneg]
          have hbox := peeled_box_sum_bound (p := 0) out_tilde.hL out_tilde.hS A T_gens φ CF
            m₀ (f l) hfl_meas (hfb l) hfl_mart out_tilde.tau R_proj c_proj hR_φ hc_φ N hN
          rw [piFinset_fin_zero, Finset.sum_singleton] at hbox
          have hD_le :
              out_tilde.L + (∑ j : Fin out_tilde.L, (compHomMv φT (R_proj j)).totalDegree) +
                ∑ pair ∈ (Finset.univ : Finset (Fin out_tilde.S_card)).offDiag,
                  (compHomMv φT (c_proj pair.1 - c_proj pair.2)).totalDegree ≤ D_tot_unif := by
            dsimp only [D_tot_unif]
            refine Nat.add_le_add (Nat.add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
              (Finset.sum_le_sum fun pair _ => ?_)
            · exact (totalDegree_compHomMv_le φT _).trans (degMvPolyVec_projMvPolyVec_le C.v _)
            · have hsub : c_proj pair.1 - c_proj pair.2 =
                  projMvPolyVec C.v (out_tilde.c pair.1 - out_tilde.c pair.2) := by
                funext idx
                change (out_tilde.c pair.1 idx.castSucc +
                    MvPolynomial.C (C.v idx) * out_tilde.c pair.1 (Fin.last r)) -
                  (out_tilde.c pair.2 idx.castSucc +
                    MvPolynomial.C (C.v idx) * out_tilde.c pair.2 (Fin.last r)) =
                  (out_tilde.c pair.1 idx.castSucc - out_tilde.c pair.2 idx.castSucc) +
                    MvPolynomial.C (C.v idx) *
                      (out_tilde.c pair.1 (Fin.last r) - out_tilde.c pair.2 (Fin.last r))
                ring
              rw [hsub]
              exact (totalDegree_compHomMv_le φT _).trans (degMvPolyVec_projMvPolyVec_le C.v _)
          have hbox_unif := hbox.trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD_le) (by positivity))
          have h1 := hpet X μ T C hCi hCj rfl hCq N hN I hI f hfm hfb
          rw [hCd0] at h1
          have h2 := pet_rhs_le_const_div_N hC_eff (out_tilde.M + out_tilde.L) D_tot_unif N
            (by have := out_tilde.hL; omega) hN (by simpa only [Nat.zero_add] using hbox_unif)
          have hpow_le :
              (Real.sqrt (∫ x, ‖intervalAvg N I (twistedPolyProd T P l (some C) f x)‖ ^ 2 ∂μ)) ^ m ≤
                K / (N : ℝ) := by
            rw [hsqrt_pow]
            exact h1.trans h2
          exact pow_bound_to_rpow_decay (Real.sqrt_nonneg _) hK hm hN hpow_le
      · intro s hs
        obtain ⟨out_tilde_s, hpet_s_all'⟩ := hpet_s_all s hs
        let C_eff : ℝ :=
          (sp.d0 : ℝ) ^ (2 ^ (s + 1 + out_tilde_s.M + out_tilde_s.L)) * out_tilde_s.C_Q
        have hC_eff : 0 < C_eff := mul_pos (pow_pos hd0_pos _) out_tilde_s.hC
        let D_tot_unif : ℕ :=
          out_tilde_s.L + (∑ j : Fin out_tilde_s.L, degMvPolyVec (out_tilde_s.R j)) +
            ∑ pair ∈ (Finset.univ : Finset (Fin out_tilde_s.S_card)).offDiag,
              degMvPolyVec (out_tilde_s.c pair.1 - out_tilde_s.c pair.2)
        let K : ℝ := C_eff * (1 + (D_tot_unif : ℝ) * (2 : ℝ) ^ (s + 1 + out_tilde_s.M + out_tilde_s.L - 1))
        have hK : 0 < K := by dsimp [K]; positivity
        let m : ℕ := 2 ^ (out_tilde_s.M + out_tilde_s.L)
        have hm : 1 ≤ m := Nat.one_le_two_pow
        have hm_inv_pos : 0 < ((m : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm)
        refine ⟨((m : ℝ)⁻¹), K ^ ((m : ℝ)⁻¹), hm_inv_pos, Real.rpow_pos_of_pos hK _, ?_⟩
        intro G X _ mX μ _ A T_gens φ hφ CF optA hspec f hfm hfb m₀ hfl_meas hfl_mart N hN
        cases optA with
        | none => cases hspec
        | some C =>
          obtain ⟨hCi, hCj, hCq, hCd0⟩ := hspec
          let T := A.pullbackZr T_gens
          let φT := pullbackHom φ T_gens
          have hPq_sp : ∀ c : Fin r, (P sp.i - P sp.j) c = sp.q * Polynomial.C (C.v c) := by
            simpa [hCi, hCj, hCq] using C.hPq
          have hdeg_sp : sp.q.natDegree ≤ degPolyVec (P l - P sp.i) := by
            simpa [hCi, hCq] using C.hdeg
          obtain ⟨_, _, htrans_s, hpet_s⟩ := hpet_s_all' C.v hPq_sp hdeg_sp
          obtain ⟨hR_φ, hc_deg⟩ := htrans_s φT hφ
          have hc_φ := hc_ne_of_deg φT hc_deg
          let R_proj : Fin out_tilde_s.L → MvPolyVec r (s + 1 + out_tilde_s.M) :=
            fun a => projMvPolyVec C.v (out_tilde_s.R a)
          let c_proj : Fin out_tilde_s.S_card → MvPolyVec r (s + 1 + out_tilde_s.M) :=
            fun η => projMvPolyVec C.v (out_tilde_s.c η)
          have hE_nonneg :
              0 ≤ ∫ x,
                (gowersNorm (s + 1) N (twistedPolyProd T P l (some C) f x)) ^ (2 ^ (s + 1)) ∂μ :=
            integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
          have hbox := peeled_box_sum_bound (p := s + 1) out_tilde_s.hL out_tilde_s.hS A T_gens φ CF
            m₀ (f l) hfl_meas (hfb l) hfl_mart out_tilde_s.tau R_proj c_proj hR_φ hc_φ N hN
          have hD_le :
              out_tilde_s.L + (∑ j : Fin out_tilde_s.L, (compHomMv φT (R_proj j)).totalDegree) +
                ∑ pair ∈ (Finset.univ : Finset (Fin out_tilde_s.S_card)).offDiag,
                  (compHomMv φT (c_proj pair.1 - c_proj pair.2)).totalDegree ≤ D_tot_unif := by
            dsimp only [D_tot_unif]
            refine Nat.add_le_add (Nat.add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_))
              (Finset.sum_le_sum fun pair _ => ?_)
            · exact (totalDegree_compHomMv_le φT _).trans (degMvPolyVec_projMvPolyVec_le C.v _)
            · have hsub : c_proj pair.1 - c_proj pair.2 =
                  projMvPolyVec C.v (out_tilde_s.c pair.1 - out_tilde_s.c pair.2) := by
                funext idx
                change (out_tilde_s.c pair.1 idx.castSucc +
                    MvPolynomial.C (C.v idx) * out_tilde_s.c pair.1 (Fin.last r)) -
                  (out_tilde_s.c pair.2 idx.castSucc +
                    MvPolynomial.C (C.v idx) * out_tilde_s.c pair.2 (Fin.last r)) =
                  (out_tilde_s.c pair.1 idx.castSucc - out_tilde_s.c pair.2 idx.castSucc) +
                    MvPolynomial.C (C.v idx) *
                      (out_tilde_s.c pair.1 (Fin.last r) - out_tilde_s.c pair.2 (Fin.last r))
                ring
              rw [hsub]
              exact (totalDegree_compHomMv_le φT _).trans (degMvPolyVec_projMvPolyVec_le C.v _)
          have hbox_unif := hbox.trans
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD_le) (by positivity))
          have h1 := hpet_s X μ T C hCi hCj rfl hCq N hN f hfm hfb
          rw [hCd0] at h1
          have h2 := pet_rhs_le_const_div_N hC_eff (s + 1 + out_tilde_s.M + out_tilde_s.L) D_tot_unif N
            (by have := out_tilde_s.hL; omega) hN hbox_unif
          exact pow_bound_to_rpow_decay hE_nonneg hK hm hN (h1.trans h2)
    · refine ⟨⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩, fun s _ => ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩⟩
      · intro G X _ mX μ _ A T_gens φ _ CF optA hspec
        cases optA with
        | none => cases hspec
        | some C =>
          obtain ⟨hCi, hCj, _, hCd0⟩ := hspec
          exfalso; apply hvalid
          refine ⟨C.hk, ?_, ?_, ?_, ?_⟩
          · simpa [hCi, hCj] using C.hij
          · simpa [hCi] using C.hil
          · simpa [hCj] using C.hjl
          · simpa [hCd0] using C.hd0
      · intro G X _ mX μ _ A T_gens φ _ CF optA hspec
        cases optA with
        | none => cases hspec
        | some C =>
          obtain ⟨hCi, hCj, _, hCd0⟩ := hspec
          exfalso; apply hvalid
          refine ⟨C.hk, ?_, ?_, ?_, ?_⟩
          · simpa [hCi, hCj] using C.hij
          · simpa [hCi] using C.hil
          · simpa [hCj] using C.hjl
          · simpa [hCd0] using C.hd0

section PointwiseTransfer

/-- Simultaneous pointwise Gowers-norm and nilsequence convergence conclusion of Theorem 2(b)–(c). -/
def GoodPointwise {X : Type*} [MeasurableSpace X] {μ : Measure X} {r k : ℕ}
    (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ) (x : X) : Prop :=
  (∀ q : ℕ, 1 ≤ q →
    Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
  (∀ w : ℕ → ℂ, IsAnyNilsequence w →
    Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0))

private lemma isAnyNilsequence_bdd_hs {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n : ℕ, 1 ≤ n → ‖w n‖ ≤ W := by
  rcases hw with ⟨s, _, hs⟩
  rcases hs 1 zero_lt_one with ⟨u, ⟨d, N_grp, _, _, _, _, _, _, Γ, _, _, _, F, τ, x₀, _, hu_eq⟩, hwu⟩
  obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image F.continuous.norm.continuousOn
  refine ⟨1 + max 0 M, by positivity, fun n hn => ?_⟩
  have hu_le : ‖u n‖ ≤ max 0 M := by
    rw [hu_eq n]
    exact (hM ⟨τ ^ n • x₀, Set.mem_univ _, rfl⟩).trans (le_max_right 0 M)
  have hdiff := hwu n hn
  calc ‖w n‖ = ‖(w n - u n) + u n‖ := by ring_nf
    _ ≤ ‖w n - u n‖ + ‖u n‖ := norm_add_le _ _
    _ ≤ 1 + max 0 M := add_le_add hdiff hu_le

lemma twistedPolyProd_norm_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfb : ∀ m x, ‖f m x‖ ≤ 1) (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f x n‖ ≤ 1 := by
  have hp : ‖polyProd T.act P f x n‖ ≤ 1 :=
    norm_finset_prod_le_one _ _ fun m _ => hfb m _
  cases optA with
  | none => exact hp
  | some C =>
      dsimp [twistedPolyProd]
      rw [norm_mul]
      have hu : ‖(cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
          (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b‖ ≤ 1 :=
        entry_norm_bound_of_unitary
          (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x)).2 C.a C.b
      have h01 : 0 ≤ ‖polyProd T.act P f x n‖ := norm_nonneg _
      nlinarith

lemma polyProd_split_slot {X : Type*} {r k : ℕ} (T : (Fin r → ℤ) → X → X)
    (P : Fin k → PolyVec r) (l : Fin k) (f : Fin k → X → ℂ) (g : X → ℂ) (x : X) (n : ℤ) :
    polyProd T P (Function.update f l g) x n =
      g (T (evalPolyVec (P l) n) x) *
        ∏ m ∈ Finset.univ.erase l, f m (T (evalPolyVec (P m) n) x) := by
  unfold polyProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

lemma twistedPolyProd_update_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ) (x : X) (n : ℤ) :
    twistedPolyProd T P l optA (Function.update f l 0) x n = 0 := by
  have hp : polyProd T.act P (Function.update f l 0) x n = 0 := by
    rw [polyProd_split_slot]
    simp
  cases optA <;> simp [twistedPolyProd, hp]

lemma twistedPolyProd_update_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ)
    (c : ℂ) (g : X → ℂ) (x : X) (n : ℤ) :
    twistedPolyProd T P l optA (Function.update f l (fun y => c * g y)) x n =
      c * twistedPolyProd T P l optA (Function.update f l g) x n := by
  have hp : polyProd T.act P (Function.update f l (fun y => c * g y)) x n =
      c * polyProd T.act P (Function.update f l g) x n := by
    rw [polyProd_split_slot, polyProd_split_slot]
    ring
  cases optA with
  | none => exact hp
  | some C =>
      dsimp [twistedPolyProd]
      rw [hp]
      ring

lemma twistedPolyProd_update_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ)
    (g₁ g₂ : X → ℂ) (x : X) (n : ℤ) :
    twistedPolyProd T P l optA (Function.update f l (fun y => g₁ y + g₂ y)) x n =
      twistedPolyProd T P l optA (Function.update f l g₁) x n +
        twistedPolyProd T P l optA (Function.update f l g₂) x n := by
  have hp : polyProd T.act P (Function.update f l (fun y => g₁ y + g₂ y)) x n =
      polyProd T.act P (Function.update f l g₁) x n +
        polyProd T.act P (Function.update f l g₂) x n := by
    rw [polyProd_split_slot, polyProd_split_slot, polyProd_split_slot]
    ring
  cases optA with
  | none => exact hp
  | some C =>
      dsimp [twistedPolyProd]
      rw [hp]
      ring

lemma twistedPolyProd_sub_update_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (g : X → ℂ) (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f x n -
        twistedPolyProd T P l optA (Function.update f l g) x n‖ ≤
      ‖f l (T.act (evalPolyVec (P l) n) x) - g (T.act (evalPolyVec (P l) n) x)‖ := by
  have hf_self : f = Function.update f l (f l) := (Function.update_eq_self l f).symm
  have hrest : ‖∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x)‖ ≤ 1 :=
    norm_finset_prod_le_one _ _ fun m _ => hfb m _
  have hp : ‖polyProd T.act P f x n - polyProd T.act P (Function.update f l g) x n‖ ≤
      ‖f l (T.act (evalPolyVec (P l) n) x) - g (T.act (evalPolyVec (P l) n) x)‖ := by
    have hself_split : polyProd T.act P f x n =
        f l (T.act (evalPolyVec (P l) n) x) *
          ∏ m ∈ Finset.univ.erase l, f m (T.act (evalPolyVec (P m) n) x) := by
      conv_lhs => rw [hf_self]
      exact polyProd_split_slot T.act P l f (f l) x n
    rw [hself_split, polyProd_split_slot, ← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hrest
  cases optA with
  | none => exact hp
  | some C =>
      dsimp [twistedPolyProd]
      rw [← mul_sub, norm_mul]
      have hu : ‖(cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
          (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b‖ ≤ 1 :=
        entry_norm_bound_of_unitary
          (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
            (T.act (evalPolyVec (P C.j) n) x)).2 C.a C.b
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hp

lemma gowersNorm_zero_seq (q N : ℕ) (hq : 1 ≤ q) :
    gowersNorm q N (fun _ => 0) = 0 := by
  unfold gowersNorm
  have hq0 : q ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h => absurd h hq0]
  split_ifs with hq1
  · simp
  · have hbox : gowersBoxSum q N (fun _ => 0) = 0 := by
      unfold gowersBoxSum
      have hne : (Finset.univ : Finset (Fin q → Bool)).Nonempty := Finset.univ_nonempty
      rcases hne with ⟨ε₀, hε₀⟩
      have h0 : ∀ (n : ℤ) (h : Fin q → ℤ),
          (∏ ε : Fin q → Bool, conjPow (boolCard ε)
            (truncSeq N (fun _ => (0 : ℂ)) (n + boolDot ε h))) = 0 := by
        intro n h
        refine Finset.prod_eq_zero hε₀ ?_
        simp [truncSeq, conjPow_Zero]
      simp [h0]
    rw [hbox]
    simp only [Complex.zero_re, max_self]
    have hexp : (((2 : ℝ) ^ q)⁻¹) ≠ 0 := by positivity
    exact Real.zero_rpow hexp

lemma gowersNorm_const_mul_le (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (c : ℂ) (a : ℤ → ℂ) :
    gowersNorm q N (fun n => c * a n) ≤ ‖c‖ * gowersNorm q N a := by
  by_cases hq1 : q = 1
  · subst hq1
    unfold gowersNorm
    simp only [one_ne_zero, ↓reduceIte, ← Finset.mul_sum]
    have heq : (N : ℂ)⁻¹ * (c * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) =
        c * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n) := by ring
    rw [heq, norm_mul]
  · have hq2 : 2 ≤ q := by omega
    have hq0 : q ≠ 0 := by omega
    let z_c : ℂ := ∏ ε : Fin q → Bool, conjPow (boolCard ε) c
    have hzc_norm : ‖z_c‖ = ‖c‖ ^ (2 ^ q) := by
      dsimp [z_c]
      rw [norm_prod]
      simp [norm_conjPow]
    have hbox_mul : gowersBoxSum q N (fun n => c * a n) = z_c * gowersBoxSum q N a := by
      unfold gowersBoxSum
      have htr : ∀ k : ℤ, truncSeq N (fun n => c * a n) k = c * truncSeq N a k := by
        intro k; unfold truncSeq; split_ifs <;> simp
      have hpr : ∀ (n : ℤ) (h : Fin q → ℤ),
          (∏ ε : Fin q → Bool, conjPow (boolCard ε)
            (truncSeq N (fun m => c * a m) (n + boolDot ε h))) =
            z_c * ∏ ε : Fin q → Bool, conjPow (boolCard ε)
              (truncSeq N a (n + boolDot ε h)) := by
        intro n h
        simp_rw [htr, conjPow_mul, Finset.prod_mul_distrib]
        rfl
      simp_rw [hpr, ← Finset.mul_sum]
      ring
    obtain ⟨him, hre_nn⟩ := lemma_7_a_nonneg q N hq2 hN a
    have hbox_eq_re : gowersBoxSum q N a = ((gowersBoxSum q N a).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him]
    have hbox_norm : ‖gowersBoxSum q N a‖ = (gowersBoxSum q N a).re := by
      conv_lhs => rw [hbox_eq_re]
      rw [Complex.norm_real, Real.norm_of_nonneg hre_nn]
    have hre_le : max 0 (gowersBoxSum q N (fun n => c * a n)).re ≤
        ‖c‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N a).re := by
      rw [max_eq_right hre_nn]
      refine max_le (by positivity) ?_
      calc (gowersBoxSum q N (fun n => c * a n)).re
        _ ≤ ‖gowersBoxSum q N (fun n => c * a n)‖ := Complex.re_le_norm _
        _ = ‖z_c‖ * ‖gowersBoxSum q N a‖ := by rw [hbox_mul, norm_mul]
        _ = ‖c‖ ^ (2 ^ q) * (gowersBoxSum q N a).re := by rw [hzc_norm, hbox_norm]
    have hgn_lhs : gowersNorm q N (fun n => c * a n) =
        (max 0 (gowersBoxSum q N (fun n => c * a n)).re) ^ (((2 : ℝ) ^ q)⁻¹) := by
      unfold gowersNorm
      simp [hq0, hq1]
    have hgn_rhs : gowersNorm q N a =
        (max 0 (gowersBoxSum q N a).re) ^ (((2 : ℝ) ^ q)⁻¹) := by
      unfold gowersNorm
      simp [hq0, hq1]
    rw [hgn_lhs, hgn_rhs]
    calc (max 0 (gowersBoxSum q N (fun n => c * a n)).re) ^ (((2 : ℝ) ^ q)⁻¹)
      _ ≤ (‖c‖ ^ (2 ^ q) * max 0 (gowersBoxSum q N a).re) ^ (((2 : ℝ) ^ q)⁻¹) :=
          Real.rpow_le_rpow (le_max_left 0 _) hre_le (by positivity)
      _ = (‖c‖ ^ (2 ^ q)) ^ (((2 : ℝ) ^ q)⁻¹) *
            (max 0 (gowersBoxSum q N a).re) ^ (((2 : ℝ) ^ q)⁻¹) :=
          Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (le_max_left 0 _)
      _ = ‖c‖ * (max 0 (gowersBoxSum q N a).re) ^ (((2 : ℝ) ^ q)⁻¹) := by
          congr 1
          rw [← Real.rpow_natCast ‖c‖ (2 ^ q), ← Real.rpow_mul (norm_nonneg c)]
          have h2q : ((2 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = 1 := by
            push_cast
            exact mul_inv_cancel₀ (by positivity)
          rw [h2q, Real.rpow_one]

lemma goodPointwise_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ) (x : X) :
    GoodPointwise T P l optA (Function.update f l 0) x := by
  have hseq : twistedPolyProd T P l optA (Function.update f l 0) x = fun _ => 0 :=
    funext (twistedPolyProd_update_zero T P l optA f x)
  refine ⟨fun q hq => ?_, fun w _ => ?_⟩
  · simp_rw [hseq, gowersNorm_zero_seq q _ hq]
    exact tendsto_const_nhds
  · simp_rw [hseq]
    have hw0 : ∀ N : ℕ, weightedAvg N w (fun _ => 0) = 0 := fun N => by simp [weightedAvg]
    simp_rw [hw0]
    exact tendsto_const_nhds

lemma goodPointwise_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ)
    (c : ℂ) (g : X → ℂ) (x : X)
    (hg : GoodPointwise T P l optA (Function.update f l g) x) :
    GoodPointwise T P l optA (Function.update f l (fun y => c * g y)) x := by
  have hseq : twistedPolyProd T P l optA (Function.update f l (fun y => c * g y)) x =
      fun n => c * twistedPolyProd T P l optA (Function.update f l g) x n :=
    funext (twistedPolyProd_update_const_mul T P l optA f c g x)
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · simp_rw [hseq]
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg q N _)
      ( (eventually_ge_atTop 1).mono fun N hN => gowersNorm_const_mul_le q N hq hN c _ ) ?_
    simpa using (hg.1 q hq).const_mul ‖c‖
  · simp_rw [hseq]
    have hw_eq : ∀ N : ℕ,
        weightedAvg N w (fun n => c * twistedPolyProd T P l optA (Function.update f l g) x n) =
          c * weightedAvg N w (twistedPolyProd T P l optA (Function.update f l g) x) := by
      intro N
      unfold weightedAvg
      have : ∀ n : ℤ,
          w n.toNat * (c * twistedPolyProd T P l optA (Function.update f l g) x n) =
            c * (w n.toNat * twistedPolyProd T P l optA (Function.update f l g) x n) :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      ring
    simp_rw [hw_eq]
    simpa using (hg.2 w hw).const_mul c

lemma goodPointwise_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ)
    (g₁ g₂ : X → ℂ) (x : X)
    (hg₁ : GoodPointwise T P l optA (Function.update f l g₁) x)
    (hg₂ : GoodPointwise T P l optA (Function.update f l g₂) x) :
    GoodPointwise T P l optA (Function.update f l (fun y => g₁ y + g₂ y)) x := by
  have hseq : twistedPolyProd T P l optA (Function.update f l (fun y => g₁ y + g₂ y)) x =
      fun n => twistedPolyProd T P l optA (Function.update f l g₁) x n +
        twistedPolyProd T P l optA (Function.update f l g₂) x n :=
    funext (twistedPolyProd_update_add T P l optA f g₁ g₂ x)
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · simp_rw [hseq]
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg q N _)
      ((eventually_ge_atTop 1).mono fun N hN => lemma_7_a_triangle q N hq hN _ _) ?_
    simpa using (hg₁.1 q hq).add (hg₂.1 q hq)
  · simp_rw [hseq]
    have hw_eq : ∀ N : ℕ,
        weightedAvg N w (fun n => twistedPolyProd T P l optA (Function.update f l g₁) x n +
            twistedPolyProd T P l optA (Function.update f l g₂) x n) =
          weightedAvg N w (twistedPolyProd T P l optA (Function.update f l g₁) x) +
            weightedAvg N w (twistedPolyProd T P l optA (Function.update f l g₂) x) := by
      intro N
      unfold weightedAvg
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
    simp_rw [hw_eq]
    simpa using (hg₁.2 w hw).add (hg₂.2 w hw)

lemma goodPointwise_finset_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ)
    (s : Finset ι) (g : ι → X → ℂ) (x : X)
    (hg : ∀ i ∈ s, GoodPointwise T P l optA (Function.update f l (g i)) x) :
    GoodPointwise T P l optA (Function.update f l (fun y => ∑ i ∈ s, g i y)) x := by
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun y : X => ∑ i ∈ (∅ : Finset ι), g i y) = 0 := by ext y; simp
      rw [h0]
      exact goodPointwise_zero T P l optA f x
  | insert a s' ha ih =>
      have hsum : (fun y => ∑ i ∈ insert a s', g i y) =
          fun y => g a y + ∑ i ∈ s', g i y := by
        ext y; exact Finset.sum_insert ha
      rw [hsum]
      exact goodPointwise_add T P l optA f (g a) (fun y => ∑ i ∈ s', g i y) x
        (hg a (Finset.mem_insert_self a s'))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Maximal-function and asymmetric single-slot stability transfer from a sequence `p_seq`
approximating `f l` in `L^2(μ)` at rate `2^{-j}` (requiring only individual boundedness of each
`p_seq j`, with no uniform `L^∞` bound across `j`). -/
lemma goodPointwise_of_L2_approx
    (hMST : MSTMaximalInput)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (p_seq : ℕ → X → ℂ)
    (hpm : ∀ j, Measurable (p_seq j))
    (hpb : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖p_seq j x‖ ≤ B)
    (hL2 : ∀ j, Real.sqrt (∫ x, ‖f l x - p_seq j x‖ ^ 2 ∂μ) ≤ ((2 : ℝ)⁻¹) ^ j)
    (hgood : ∀ j, ∀ᵐ x ∂μ, GoodPointwise T P l optA (Function.update f l (p_seq j)) x) :
    ∀ᵐ x ∂μ, GoodPointwise T P l optA f x := by
  obtain ⟨C_max, hC_pos, hmax⟩ := lemma_7_d_maximal_transfer hMST hr (degPolyVec (P l))
  let h_diff : ℕ → X → ℝ := fun j x => ‖f l x - p_seq j x‖
  have hh_meas : ∀ j, Measurable (h_diff j) := fun j => ((hfm l).sub (hpm j)).norm
  have hh_bdd : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |h_diff j x| ≤ B := by
    intro j
    obtain ⟨B, hB0, hB⟩ := hpb j
    refine ⟨1 + B, by linarith, fun x => ?_⟩
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hfb l x) (hB x))
  have hh_sq_int : ∀ j, Integrable (fun x => (h_diff j x) ^ 2) μ := by
    intro j
    obtain ⟨B, hB0, hB⟩ := hh_bdd j
    refine Integrable.of_bound ((hh_meas j).pow_const 2).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  let avg_op : ℕ → ℕ → X → ℝ := fun j N x =>
    if 1 ≤ N then
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |h_diff j (T.act (evalPolyVec (P l) n) x)|
    else 0
  have havg_meas : ∀ j N, Measurable (avg_op j N) := by
    intro j N
    dsimp [avg_op]
    split_ifs
    · refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
      exact ((hh_meas j).comp (T.mp (evalPolyVec (P l) n)).measurable).abs
    · exact measurable_const
  have havg_nonneg : ∀ j N x, 0 ≤ avg_op j N x := by
    intro j N x
    dsimp [avg_op]
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · exact le_rfl
  have havg_bdd : ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ N x, avg_op j N x ≤ B := by
    intro j
    obtain ⟨B, hB0, hB⟩ := hh_bdd j
    refine ⟨B, hB0, fun N x => ?_⟩
    dsimp [avg_op]
    split_ifs with hN
    · have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
        rw [Int.card_Icc]
        omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              |h_diff j (T.act (evalPolyVec (P l) n) x)|
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hB _) (by positivity)
        _ = (N : ℝ)⁻¹ * ((N : ℝ) * B) := by simp [hcard]
        _ = B := inv_mul_cancel_left₀ hN_pos.ne' B
    · exact hB0
  let M_op : ℕ → X → ℝ := fun j x => ⨆ N : ℕ, avg_op j N x
  have hM_meas : ∀ j, Measurable (M_op j) := fun j => Measurable.iSup (havg_meas j)
  have hM_nonneg : ∀ j x, 0 ≤ M_op j x := by
    intro j x
    obtain ⟨B, _, hB⟩ := havg_bdd j
    exact (havg_nonneg j 0 x).trans (le_ciSup ⟨B, Set.forall_mem_range.mpr fun N => hB N x⟩ 0)
  have hM_ge_avg : ∀ j (N : ℕ), 1 ≤ N → ∀ x : X,
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f l (T.act (evalPolyVec (P l) n) x) - p_seq j (T.act (evalPolyVec (P l) n) x)‖ ≤
      M_op j x := by
    intro j N hN x
    obtain ⟨B, _, hB⟩ := havg_bdd j
    have heq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖f l (T.act (evalPolyVec (P l) n) x) - p_seq j (T.act (evalPolyVec (P l) n) x)‖ =
        avg_op j N x := by
      dsimp [avg_op, h_diff]
      rw [ite_eq_left_iff.mpr fun h => absurd hN h]
      congr 1
      refine Finset.sum_congr rfl fun n _ => (abs_of_nonneg (norm_nonneg _)).symm
    rw [heq]
    exact le_ciSup ⟨B, Set.forall_mem_range.mpr fun K => hB K x⟩ N
  have hM_eq_biSup : ∀ j x, M_op j x =
      ⨆ (N : ℕ) (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h_diff j (T.act (evalPolyVec (P l) n) x)| := by
    intro j x
    obtain ⟨B, hB0, hB⟩ := havg_bdd j
    let innerSup : ℕ → ℝ := fun N =>
      ⨆ (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h_diff j (T.act (evalPolyVec (P l) n) x)|
    have hinner_eq : ∀ N : ℕ, innerSup N = avg_op j N x := by
      intro N
      dsimp [innerSup, avg_op]
      by_cases hN : 1 ≤ N
      · have : Nonempty (1 ≤ N) := ⟨hN⟩
        simp [hN]
      · have : IsEmpty (1 ≤ N) := ⟨hN⟩
        simp [hN]
    dsimp [M_op]
    simp_rw [← hinner_eq]
    rfl
  -- Bound ∫⁻ ENNReal.ofReal (M_op j x) ∂μ using t ≤ α/2 + t^2/(2α) with α = 2^{-j}
  have hM_lint : ∀ j : ℕ,
      ∫⁻ x, ENNReal.ofReal (M_op j x) ∂μ ≤
        ENNReal.ofReal (((1 + C_max ^ 2) / 2) * ((2 : ℝ)⁻¹) ^ j) := by
    intro j
    let α : ℝ := ((2 : ℝ)⁻¹) ^ j
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hpw : ∀ x : X,
        ENNReal.ofReal (M_op j x) ≤
          ENNReal.ofReal (α / 2) + ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal ((M_op j x) ^ 2) := by
      intro x
      have hreal : M_op j x ≤ α / 2 + (2 * α)⁻¹ * (M_op j x) ^ 2 := by
        have hsq : 0 ≤ (M_op j x - α) ^ 2 := sq_nonneg _
        have hmul : 2 * α * M_op j x ≤ α ^ 2 + (M_op j x) ^ 2 := by nlinarith
        have h2α_pos : 0 < 2 * α := by positivity
        rw [← le_div_iff₀' h2α_pos] at hmul
        have hdiv : (α ^ 2 + (M_op j x) ^ 2) / (2 * α) =
            α / 2 + (2 * α)⁻¹ * (M_op j x) ^ 2 := by
          field_simp
        linarith
      calc ENNReal.ofReal (M_op j x)
        _ ≤ ENNReal.ofReal (α / 2 + (2 * α)⁻¹ * (M_op j x) ^ 2) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (α / 2) + ENNReal.ofReal ((2 * α)⁻¹ * (M_op j x) ^ 2) :=
            ENNReal.ofReal_add (by positivity) (by positivity)
        _ = ENNReal.ofReal (α / 2) + ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal ((M_op j x) ^ 2) := by
            rw [ENNReal.ofReal_mul (by positivity)]
    have hmax_j : ∫⁻ x, ENNReal.ofReal ((M_op j x) ^ 2) ∂μ ≤
        ENNReal.ofReal (C_max ^ 2 * ∫ x, (h_diff j x) ^ 2 ∂μ) := by
      obtain ⟨B, hB0, hB⟩ := hh_bdd j
      have hhc_meas : Measurable (fun x => (h_diff j x : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hh_meas j)
      have hhc_lp : MemLp (fun x => (h_diff j x : ℂ)) 2 μ :=
        (memLp_top_of_bound hhc_meas.aestronglyMeasurable B (Eventually.of_forall fun x => by
          rw [Complex.norm_real]; exact hB x)).mono_exponent le_top
      have hmax0 := hmax T (P l) le_rfl (fun x => (h_diff j x : ℂ)) hhc_meas hhc_lp
      have hnorm_sq : ∫ x, ‖(h_diff j x : ℂ)‖ ^ 2 ∂μ = ∫ x, (h_diff j x) ^ 2 ∂μ := by
        congr 1; ext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq] at hmax0
      refine le_trans (lintegral_mono fun x => ?_) hmax0
      rw [ENNReal.ofReal_pow (hM_nonneg j x) 2]
      gcongr
      obtain ⟨Ba, hBa0, hBa⟩ := havg_bdd j
      have hle_top : (⨆ (N : ℕ) (_ : 1 ≤ N),
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖(h_diff j (T.act (evalPolyVec (P l) n) x) : ℂ)‖)) ≤ ENNReal.ofReal Ba := by
        refine iSup₂_le fun N hN => ENNReal.ofReal_le_ofReal ?_
        have h1 := hBa N x
        dsimp [avg_op] at h1
        rw [ite_eq_left_iff.mpr fun h => absurd hN h] at h1
        simpa only [Complex.norm_real, Real.norm_eq_abs] using h1
      have hne_top : (⨆ (N : ℕ) (_ : 1 ≤ N),
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖(h_diff j (T.act (evalPolyVec (P l) n) x) : ℂ)‖)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_top
      rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
      refine ciSup_le fun N => ?_
      dsimp [avg_op]
      split_ifs with hN
      · rw [← ENNReal.ofReal_le_iff_le_toReal hne_top]
        refine le_trans ?_ (le_iSup₂ (f := fun (N : ℕ) (_ : 1 ≤ N) =>
          ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖(h_diff j (T.act (evalPolyVec (P l) n) x) : ℂ)‖)) N hN)
        exact le_of_eq (congr_arg ENNReal.ofReal (by simp only [Complex.norm_real, Real.norm_eq_abs]))
      · exact ENNReal.toReal_nonneg
    have hint_sq_le : ∫ x, (h_diff j x) ^ 2 ∂μ ≤ α ^ 2 := by
      have h0 : 0 ≤ ∫ x, (h_diff j x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hsq := hL2 j
      have : (Real.sqrt (∫ x, (h_diff j x) ^ 2 ∂μ)) ^ 2 ≤ α ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
      rwa [Real.sq_sqrt h0] at this
    calc ∫⁻ x, ENNReal.ofReal (M_op j x) ∂μ
      _ ≤ ∫⁻ x, (ENNReal.ofReal (α / 2) +
            ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal ((M_op j x) ^ 2)) ∂μ :=
          lintegral_mono hpw
      _ = ENNReal.ofReal (α / 2) +
            ENNReal.ofReal ((2 * α)⁻¹) * ∫⁻ x, ENNReal.ofReal ((M_op j x) ^ 2) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (((hM_meas j).pow_const 2).ennreal_ofReal)]
      _ ≤ ENNReal.ofReal (α / 2) +
            ENNReal.ofReal ((2 * α)⁻¹) * ENNReal.ofReal (C_max ^ 2 * (α ^ 2)) := by
          gcongr
          exact hmax_j.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hint_sq_le (sq_nonneg C_max)))
      _ = ENNReal.ofReal (((1 + C_max ^ 2) / 2) * α) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
  have htsum_lt_top : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (M_op j x)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => ((hM_meas j).ennreal_ofReal).aemeasurable]
    calc ∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (M_op j x) ∂μ
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (((1 + C_max ^ 2) / 2) * ((2 : ℝ)⁻¹) ^ j) :=
          tsum_le_tsum hM_lint
      _ = ENNReal.ofReal (∑' j : ℕ, ((1 + C_max ^ 2) / 2) * ((2 : ℝ)⁻¹) ^ j) := by
          have hsumm : Summable (fun j : ℕ => ((1 + C_max ^ 2) / 2) * ((2 : ℝ)⁻¹) ^ j) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          exact (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂μ, (∑' j : ℕ, ENNReal.ofReal (M_op j x)) < ⊤ :=
    ae_lt_top (Measurable.tsum fun j => (hM_meas j).ennreal_ofReal) htsum_lt_top.ne
  have hae_M0 : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ => M_op j x) atTop (𝓝 0) := by
    filter_upwards [hae_fin] with x hx
    have hsumm : Summable (fun j : ℕ => M_op j x) := by
      refine summable_of_sum_range_le (fun j => hM_nonneg j x) (c := (∑' j : ℕ, ENNReal.ofReal (M_op j x)).toReal)
        fun n => ?_
      have hle_enn : ENNReal.ofReal (∑ j ∈ Finset.range n, M_op j x) ≤
          ∑' j : ℕ, ENNReal.ofReal (M_op j x) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hM_nonneg j x)]
        exact sum_le_tsum (Finset.range n)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, M_op j x :=
        Finset.sum_nonneg fun j _ => hM_nonneg j x
      simpa only [ENNReal.toReal_ofReal hsum_nn] using ENNReal.toReal_mono hx.ne hle_enn
    exact hsumm.tendsto_atTop_zero
  have hae_all_good : ∀ᵐ x ∂μ,
      ∀ j : ℕ, GoodPointwise T P l optA (Function.update f l (p_seq j)) x :=
    ae_all_iff.mpr hgood
  filter_upwards [hae_M0, hae_all_good] with x hxM hxgood
  let a : ℤ → ℂ := twistedPolyProd T P l optA f x
  let b : ℕ → ℤ → ℂ := fun j => twistedPolyProd T P l optA (Function.update f l (p_seq j)) x
  have ha_bdd : ∀ n : ℤ, ‖a n‖ ≤ 1 := fun n => twistedPolyProd_norm_le_one T P l optA f hfb x n
  have hab_avg : ∀ (j N : ℕ), 1 ≤ N →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b j n‖ ≤ M_op j x := by
    intro j N hN
    calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b j n‖
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ‖f l (T.act (evalPolyVec (P l) n) x) - p_seq j (T.act (evalPolyVec (P l) n) x)‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun n _ => twistedPolyProd_sub_update_norm_le T P l optA f hfb _ x n)
            (by positivity)
      _ ≤ M_op j x := hM_ge_avg j N hN x
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let m_q : ℕ := 2 ^ q
    have hm_q_pos : 1 ≤ m_q := Nat.one_le_two_pow
    have hε_pow_pos : 0 < ε ^ m_q := pow_pos hε m_q
    have hM_ev : ∀ᶠ j in atTop, (2 : ℝ) ^ q * M_op j x < ε ^ m_q / 2 := by
      have ht : Tendsto (fun j : ℕ => (2 : ℝ) ^ q * M_op j x) atTop (𝓝 0) := by
        simpa using hxM.const_mul ((2 : ℝ) ^ q)
      exact (tendsto_order.mp ht).2 _ (half_pos hε_pow_pos)
    rcases hM_ev.exists with ⟨j, hj⟩
    let B_q : ℝ := Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ))
    have hBq_pos : 0 < B_q ^ (m_q - 1) := pow_pos (by dsimp [B_q]; positivity) _
    have hb_ev : ∀ᶠ N in atTop, gowersNorm q N (b j) * B_q ^ (m_q - 1) < ε ^ m_q / 2 := by
      have ht : Tendsto (fun N : ℕ => gowersNorm q N (b j) * B_q ^ (m_q - 1)) atTop (𝓝 0) := by
        simpa using ((hxgood j).1 q hq).mul_const (B_q ^ (m_q - 1))
      exact (tendsto_order.mp ht).2 _ (half_pos hε_pow_pos)
    rcases (eventually_atTop.mp ((eventually_ge_atTop 1).and hb_ev)) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨hN1, hbN⟩
    obtain ⟨ha_unif, hasym, _⟩ :=
      lemma_7_b_asym_stability q N hq hN1 1 zero_le_one a (b j) (fun n _ _ => ha_bdd n)
    have ha_pow : (gowersNorm q N a) ^ (m_q - 1) ≤ B_q ^ (m_q - 1) :=
      pow_le_pow_left₀ (gowersNorm_nonneg q N a) (by simpa [B_q] using ha_unif) _
    have hpow_lt : (gowersNorm q N a) ^ m_q < ε ^ m_q := by
      calc (gowersNorm q N a) ^ m_q
        _ ≤ gowersNorm q N (b j) * (gowersNorm q N a) ^ (m_q - 1) +
              (2 : ℝ) ^ q * 1 ^ (m_q - 1) *
                ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b j n‖) := hasym
        _ ≤ gowersNorm q N (b j) * B_q ^ (m_q - 1) + (2 : ℝ) ^ q * M_op j x := by
            have h1 : gowersNorm q N (b j) * (gowersNorm q N a) ^ (m_q - 1) ≤
                gowersNorm q N (b j) * B_q ^ (m_q - 1) :=
              mul_le_mul_of_nonneg_left ha_pow (gowersNorm_nonneg q N (b j))
            have h2 : (2 : ℝ) ^ q * 1 ^ (m_q - 1) *
                ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b j n‖) ≤
                (2 : ℝ) ^ q * M_op j x := by
              rw [one_pow, mul_one]
              exact mul_le_mul_of_nonneg_left (hab_avg j N hN1) (by positivity)
            linarith
        _ < ε ^ m_q / 2 + ε ^ m_q / 2 := add_lt_add hbN hj
        _ = ε ^ m_q := add_halves _
    have hgn_lt : gowersNorm q N a < ε := by
      by_contra hge
      have hle : ε ≤ gowersNorm q N a := le_of_not_gt hge
      have := pow_le_pow_left₀ hε.le hle m_q
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonneg q N a)]
    exact hgn_lt
  · obtain ⟨W, hW0, hW⟩ := isAnyNilsequence_bdd_hs hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM_ev : ∀ᶠ j in atTop, W * M_op j x < ε / 2 := by
      have ht : Tendsto (fun j : ℕ => W * M_op j x) atTop (𝓝 0) := by
        simpa using hxM.const_mul W
      exact (tendsto_order.mp ht).2 _ (half_pos hε)
    rcases hM_ev.exists with ⟨j, hj⟩
    have hb_ev : ∀ᶠ N in atTop, ‖weightedAvg N w (b j)‖ < ε / 2 := by
      have ht : Tendsto (fun N : ℕ => ‖weightedAvg N w (b j)‖) atTop (𝓝 0) := by
        simpa using ((hxgood j).2 w hw).norm
      exact (tendsto_order.mp ht).2 _ (half_pos hε)
    rcases (eventually_atTop.mp ((eventually_ge_atTop 1).and hb_ev)) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨hN1, hbN⟩
    have hdiff_le : ‖weightedAvg N w a - weightedAvg N w (b j)‖ ≤ W * M_op j x := by
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
      have hinv : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [hinv]
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (w n.toNat * a n - w n.toNat * b j n)‖
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖w n.toNat * (a n - b j n)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simp_rw [← mul_sub]
            exact norm_sum_le _ _
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (W * ‖a n - b j n‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (by positivity)
            rw [norm_mul]
            have hn1 : 1 ≤ n.toNat := by
              have := (Finset.mem_Icc.mp hn).1
              omega
            exact mul_le_mul_of_nonneg_right (hW n.toNat hn1) (norm_nonneg _)
        _ = W * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n - b j n‖) := by
            rw [← Finset.mul_sum]
            ring
        _ ≤ W * M_op j x := mul_le_mul_of_nonneg_left (hab_avg j N hN1) hW0
    rw [dist_eq_norm, sub_zero]
    calc ‖weightedAvg N w a‖
      _ = ‖(weightedAvg N w a - weightedAvg N w (b j)) + weightedAvg N w (b j)‖ := by ring_nf
      _ ≤ ‖weightedAvg N w a - weightedAvg N w (b j)‖ + ‖weightedAvg N w (b j)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hdiff_le hj) hbN
      _ = ε := add_halves _

end PointwiseTransfer

section MartingaleL2Approx

def clampFn {X : Type*} (h : X → ℂ) (x : X) : ℂ :=
  if ‖h x‖ ≤ 2 then h x else 0

lemma norm_clampFn_le {X : Type*} (h : X → ℂ) (x : X) :
    ‖clampFn h x‖ ≤ 2 := by
  unfold clampFn
  split_ifs with hle
  · exact hle
  · simp

lemma measurable_clampFn_of {X : Type*} (m : MeasurableSpace X)
    {h : X → ℂ} (hh : Measurable[m] h) :
    Measurable[m] (clampFn h) := by
  letI : MeasurableSpace X := m
  exact Measurable.ite (hh.norm measurableSet_Iic) hh measurable_const

lemma measurable_sub_of {X : Type*} (m : MeasurableSpace X)
    {h₁ h₂ : X → ℂ} (hh₁ : Measurable[m] h₁) (hh₂ : Measurable[m] h₂) :
    Measurable[m] (fun x => h₁ x - h₂ x) := by
  letI : MeasurableSpace X := m
  exact hh₁.sub hh₂

lemma measurable_add_of {X : Type*} (m : MeasurableSpace X)
    {h₁ h₂ : X → ℂ} (hh₁ : Measurable[m] h₁) (hh₂ : Measurable[m] h₂) :
    Measurable[m] (fun x => h₁ x + h₂ x) := by
  letI : MeasurableSpace X := m
  exact hh₁.add hh₂

lemma measurable_const_mul_of {X : Type*} (m : MeasurableSpace X) (c : ℂ)
    {h : X → ℂ} (hh : Measurable[m] h) :
    Measurable[m] (fun x => c * h x) := by
  letI : MeasurableSpace X := m
  exact hh.const_mul c

lemma measurable_clampCond_F {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} {A : MPAction G X μ} {φ : G →+ ℤ}
    (CF : CovariantFiltration A φ) (k : ℤ) (g : X → ℂ) :
    Measurable[CF.F k] (clampFn (μ[g | CF.F k])) := by
  have hsm : StronglyMeasurable[CF.F k] (μ[g | CF.F k]) := stronglyMeasurable_condExp
  exact measurable_clampFn_of (CF.F k) (measurable_of_stronglyMeasurable_of (CF.F k) hsm)

lemma condExp_real_complex_split_F {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : MPAction G X μ} {φ : G →+ ℤ} (CF : CovariantFiltration A φ) (k : ℤ)
    {g : X → ℂ} (hg : Integrable g μ) :
    μ[g | CF.F k] =ᵐ[μ] fun x =>
      (μ[fun y => (g y).re | CF.F k] x : ℂ) +
        Complex.I * (μ[fun y => (g y).im | CF.F k] x : ℂ) := by
  let u : X → ℝ := fun y => (g y).re
  let v : X → ℝ := fun y => (g y).im
  have hu_int : Integrable u μ := Complex.reCLM.integrable_comp hg
  have hv_int : Integrable v μ := Complex.imCLM.integrable_comp hg
  let L_im : ℝ →L[ℝ] ℂ := ((ContinuousLinearMap.lsmul ℝ ℂ) Complex.I).comp Complex.ofRealCLM
  have hg_eq : g = (fun y => Complex.ofRealCLM (u y)) + (fun y => L_im (v y)) := by
    ext y
    dsimp [u, v, L_im]
    simp [mul_comm Complex.I]
  have h1 : Integrable (fun y => Complex.ofRealCLM (u y)) μ := Complex.ofRealCLM.integrable_comp hu_int
  have h2 : Integrable (fun y => L_im (v y)) μ := L_im.integrable_comp hv_int
  conv_lhs => rw [hg_eq]
  refine (condExp_add h1 h2 (CF.F k)).trans ?_
  filter_upwards [(Complex.ofRealCLM.comp_condExp_comm (m := CF.F k) hu_int).symm,
    (L_im.comp_condExp_comm (m := CF.F k) hv_int).symm] with x hxu hxv
  change μ[fun y => Complex.ofRealCLM (u y) | CF.F k] x = ↑(μ[u | CF.F k] x) at hxu
  change μ[fun y => L_im (v y) | CF.F k] x = Complex.I * ↑(μ[v | CF.F k] x) at hxv
  dsimp only [Pi.add_apply]
  rw [hxu, hxv]

lemma clampCond_F_ae_eq {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : MPAction G X μ} {φ : G →+ ℤ} (CF : CovariantFiltration A φ) (k : ℤ)
    {g : X → ℂ} (hgm : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) :
    clampFn (μ[g | CF.F k]) =ᵐ[μ] μ[g | CF.F k] := by
  have hm : CF.F k ≤ mX := CF.le_ambient k
  have hg_int : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hgb)
  let u : X → ℝ := fun y => (g y).re
  let v : X → ℝ := fun y => (g y).im
  have hu_int : Integrable u μ := Complex.reCLM.integrable_comp hg_int
  have hv_int : Integrable v μ := Complex.imCLM.integrable_comp hg_int
  have hu_le : ∀ y, |u y| ≤ 1 := fun y => (Complex.abs_re_le_norm (g y)).trans (hgb y)
  have hv_le : ∀ y, |v y| ≤ 1 := fun y => (Complex.abs_im_le_norm (g y)).trans (hgb y)
  have hu_ce_upper : μ[u | CF.F k] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    refine (condExp_mono (m := CF.F k) hu_int (integrable_const 1)
      (Eventually.of_forall fun y => (le_abs_self _).trans (hu_le y))).trans ?_
    rw [condExp_const hm]
  have hu_ce_lower : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] μ[u | CF.F k] := by
    have hc : μ[fun _ : X => (-1 : ℝ) | CF.F k] = fun _ => (-1 : ℝ) := condExp_const hm (-1 : ℝ)
    rw [← hc]
    exact condExp_mono (m := CF.F k) (integrable_const (-1)) hu_int
      (Eventually.of_forall fun y => by have := neg_le_abs (u y); linarith [hu_le y])
  have hv_ce_upper : μ[v | CF.F k] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
    refine (condExp_mono (m := CF.F k) hv_int (integrable_const 1)
      (Eventually.of_forall fun y => (le_abs_self _).trans (hv_le y))).trans ?_
    rw [condExp_const hm]
  have hv_ce_lower : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] μ[v | CF.F k] := by
    have hc : μ[fun _ : X => (-1 : ℝ) | CF.F k] = fun _ => (-1 : ℝ) := condExp_const hm (-1 : ℝ)
    rw [← hc]
    exact condExp_mono (m := CF.F k) (integrable_const (-1)) hv_int
      (Eventually.of_forall fun y => by have := neg_le_abs (v y); linarith [hv_le y])
  filter_upwards [condExp_real_complex_split_F CF k hg_int,
    hu_ce_upper, hu_ce_lower, hv_ce_upper, hv_ce_lower] with x hsplit hu1 hu2 hv1 hv2
  have hnorm : ‖μ[g | CF.F k] x‖ ≤ 2 := by
    rw [hsplit]
    calc ‖(μ[u | CF.F k] x : ℂ) + Complex.I * (μ[v | CF.F k] x : ℂ)‖
      _ ≤ ‖(μ[u | CF.F k] x : ℂ)‖ + ‖Complex.I * (μ[v | CF.F k] x : ℂ)‖ := norm_add_le _ _
      _ = |μ[u | CF.F k] x| + |μ[v | CF.F k] x| := by simp [Complex.norm_real]
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr ⟨hu2, hu1⟩) (abs_le.mpr ⟨hv2, hv1⟩)
      _ = 2 := by norm_num
  unfold clampFn
  exact ite_eq_left_iff.mpr fun h => absurd hnorm h

lemma L2_integral_norm_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
  calc ∫ x, ‖(u : X → ℂ) x‖ ^ 2 ∂μ
    _ = ∫ x, Complex.reCLM (inner ℂ ((u : X → ℂ) x) ((u : X → ℂ) x)) ∂μ := by
        congr 1; ext x
        exact (inner_self_eq_norm_sq (𝕜 := ℂ) ((u : X → ℂ) x)).symm
    _ = Complex.reCLM (∫ x, inner ℂ ((u : X → ℂ) x) ((u : X → ℂ) x) ∂μ) :=
        Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)
    _ = RCLike.re (inner ℂ u u) := rfl
    _ = ‖u‖ ^ 2 := (norm_sq_eq_re_inner u).symm

lemma tendsto_L2_condExp_top
    {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : MPAction G X μ} {φ : G →+ ℤ} (CF : CovariantFiltration A φ)
    {g : X → ℂ} (hgm : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hg_top : Measurable[CF.top] g) :
    Tendsto (fun K : ℕ => ∫ x, ‖g x - μ[g | CF.F (K : ℤ)] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ mX :=
    ⟨fun K => CF.F (K : ℤ), fun i j hij => CF.mono (Int.ofNat_le.mpr hij),
      fun K => CF.le_ambient (K : ℤ)⟩
  have htop_eq : (⨆ K : ℕ, ℱ K) = CF.top := by
    apply le_antisymm
    · exact iSup_le fun K => le_iSup CF.F (K : ℤ)
    · refine iSup_le fun m => ?_
      have hm_le : m ≤ (m.natAbs : ℤ) := Int.le_natAbs
      exact (CF.mono hm_le).trans (le_iSup (fun K : ℕ => ℱ K) m.natAbs)
  have hreal_conv : ∀ {w : X → ℝ}, Measurable w → (∀ x, |w x| ≤ 1) →
      Measurable[CF.top] w →
      Tendsto (fun K : ℕ => ∫ x, (w x - μ[w | CF.F (K : ℤ)] x) ^ 2 ∂μ) atTop (𝓝 0) := by
    intro w hwm hwb hw_top
    have hw_int : Integrable w μ :=
      Integrable.of_bound hwm.aestronglyMeasurable 1
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hwb x)
    have hw_smeas : StronglyMeasurable[⨆ K : ℕ, ℱ K] w := by
      rw [htop_eq]
      exact stronglyMeasurable_of_measurable_of CF.top hw_top
    have hae_tend : ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => μ[w | ℱ K] x) atTop (𝓝 (w x)) :=
      hw_int.tendsto_ae_condExp hw_smeas
    have hae_sq_tend : ∀ᵐ x ∂μ,
        Tendsto (fun K : ℕ => (w x - μ[w | CF.F (K : ℤ)] x) ^ 2) atTop (𝓝 0) := by
      filter_upwards [hae_tend] with x hx
      have hsub : Tendsto (fun K : ℕ => w x - μ[w | ℱ K] x) atTop (𝓝 (w x - w x)) :=
        tendsto_const_nhds.sub hx
      rw [sub_self] at hsub
      simpa [ℱ] using hsub.pow 2
    have hae_bdd : ∀ K : ℕ, ∀ᵐ x ∂μ, ‖(w x - μ[w | CF.F (K : ℤ)] x) ^ 2‖ ≤ (4 : ℝ) := by
      intro K
      have hmK : CF.F (K : ℤ) ≤ mX := CF.le_ambient (K : ℤ)
      have hup : μ[w | CF.F (K : ℤ)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        refine (condExp_mono (m := CF.F (K : ℤ)) hw_int (integrable_const 1)
          (Eventually.of_forall fun y => (le_abs_self _).trans (hwb y))).trans ?_
        rw [condExp_const hmK]
      have hlo : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] μ[w | CF.F (K : ℤ)] := by
        have hc : μ[fun _ : X => (-1 : ℝ) | CF.F (K : ℤ)] = fun _ => (-1 : ℝ) :=
          condExp_const hmK (-1 : ℝ)
        rw [← hc]
        exact condExp_mono (m := CF.F (K : ℤ)) (integrable_const (-1)) hw_int
          (Eventually.of_forall fun y => by have := neg_le_abs (w y); linarith [hwb y])
      filter_upwards [hup, hlo] with x hx1 hx2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hwx := abs_le.mp (hwb x)
      nlinarith
    have hmeas_sq : ∀ K : ℕ,
        AEStronglyMeasurable (fun x => (w x - μ[w | CF.F (K : ℤ)] x) ^ 2) μ := by
      intro K
      have hce_m : Measurable (μ[w | CF.F (K : ℤ)]) :=
        (stronglyMeasurable_condExp.mono (CF.le_ambient (K : ℤ))).measurable
      exact ((hwm.sub hce_m).pow_const 2).aestronglyMeasurable
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (4 : ℝ))
      hmeas_sq (integrable_const 4) hae_bdd hae_sq_tend
  let u : X → ℝ := fun x => (g x).re
  let v : X → ℝ := fun x => (g x).im
  have hu_top : Measurable[CF.top] u :=
    @Measurable.comp X ℂ ℝ CF.top _ _ _ _ Complex.continuous_re.measurable hg_top
  have hv_top : Measurable[CF.top] v :=
    @Measurable.comp X ℂ ℝ CF.top _ _ _ _ Complex.continuous_im.measurable hg_top
  have hu_conv := hreal_conv (Complex.continuous_re.measurable.comp hgm)
    (fun x => (Complex.abs_re_le_norm (g x)).trans (hgb x)) hu_top
  have hv_conv := hreal_conv (Complex.continuous_im.measurable.comp hgm)
    (fun x => (Complex.abs_im_le_norm (g x)).trans (hgb x)) hv_top
  have hg_int : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hgb)
  have hint_eq : ∀ K : ℕ,
      ∫ x, ‖g x - μ[g | CF.F (K : ℤ)] x‖ ^ 2 ∂μ =
        (∫ x, (u x - μ[u | CF.F (K : ℤ)] x) ^ 2 ∂μ) +
          (∫ x, (v x - μ[v | CF.F (K : ℤ)] x) ^ 2 ∂μ) := by
    intro K
    have hu_sq_int : Integrable (fun x => (u x - μ[u | CF.F (K : ℤ)] x) ^ 2) μ := by
      have hu_int : Integrable u μ := Complex.reCLM.integrable_comp hg_int
      have hce_m : Measurable (μ[u | CF.F (K : ℤ)]) :=
        (stronglyMeasurable_condExp.mono (CF.le_ambient (K : ℤ))).measurable
      have hmK := CF.le_ambient (K : ℤ)
      have hup : μ[u | CF.F (K : ℤ)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        refine (condExp_mono (m := CF.F (K : ℤ)) hu_int (integrable_const 1)
          (Eventually.of_forall fun y =>
            (le_abs_self _).trans ((Complex.abs_re_le_norm (g y)).trans (hgb y)))).trans ?_
        rw [condExp_const hmK]
      have hlo : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] μ[u | CF.F (K : ℤ)] := by
        have hc : μ[fun _ : X => (-1 : ℝ) | CF.F (K : ℤ)] = fun _ => (-1 : ℝ) :=
          condExp_const hmK (-1 : ℝ)
        rw [← hc]
        exact condExp_mono (m := CF.F (K : ℤ)) (integrable_const (-1)) hu_int
          (Eventually.of_forall fun y => by
            have := neg_le_abs (u y)
            have h1 := (Complex.abs_re_le_norm (g y)).trans (hgb y)
            linarith)
      refine Integrable.of_bound
        (((Complex.continuous_re.measurable.comp hgm).sub hce_m).pow_const 2).aestronglyMeasurable
        4 ?_
      filter_upwards [hup, hlo] with x hx1 hx2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hux := abs_le.mp ((Complex.abs_re_le_norm (g x)).trans (hgb x))
      nlinarith
    have hv_sq_int : Integrable (fun x => (v x - μ[v | CF.F (K : ℤ)] x) ^ 2) μ := by
      have hv_int : Integrable v μ := Complex.imCLM.integrable_comp hg_int
      have hce_m : Measurable (μ[v | CF.F (K : ℤ)]) :=
        (stronglyMeasurable_condExp.mono (CF.le_ambient (K : ℤ))).measurable
      have hmK := CF.le_ambient (K : ℤ)
      have hup : μ[v | CF.F (K : ℤ)] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        refine (condExp_mono (m := CF.F (K : ℤ)) hv_int (integrable_const 1)
          (Eventually.of_forall fun y =>
            (le_abs_self _).trans ((Complex.abs_im_le_norm (g y)).trans (hgb y)))).trans ?_
        rw [condExp_const hmK]
      have hlo : (fun _ => (-1 : ℝ)) ≤ᵐ[μ] μ[v | CF.F (K : ℤ)] := by
        have hc : μ[fun _ : X => (-1 : ℝ) | CF.F (K : ℤ)] = fun _ => (-1 : ℝ) :=
          condExp_const hmK (-1 : ℝ)
        rw [← hc]
        exact condExp_mono (m := CF.F (K : ℤ)) (integrable_const (-1)) hv_int
          (Eventually.of_forall fun y => by
            have := neg_le_abs (v y)
            have h1 := (Complex.abs_im_le_norm (g y)).trans (hgb y)
            linarith)
      refine Integrable.of_bound
        (((Complex.continuous_im.measurable.comp hgm).sub hce_m).pow_const 2).aestronglyMeasurable
        4 ?_
      filter_upwards [hup, hlo] with x hx1 hx2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hvx := abs_le.mp ((Complex.abs_im_le_norm (g x)).trans (hgb x))
      nlinarith
    rw [← integral_add hu_sq_int hv_sq_int]
    refine integral_congr_ae ?_
    filter_upwards [condExp_real_complex_split_F CF (K : ℤ) hg_int] with x hx
    rw [hx]
    have hsub_re : (g x - ((μ[u | CF.F (K : ℤ)] x : ℂ) + Complex.I * (μ[v | CF.F (K : ℤ)] x : ℂ))).re =
        u x - μ[u | CF.F (K : ℤ)] x := by simp [u]
    have hsub_im : (g x - ((μ[u | CF.F (K : ℤ)] x : ℂ) + Complex.I * (μ[v | CF.F (K : ℤ)] x : ℂ))).im =
        v x - μ[v | CF.F (K : ℤ)] x := by simp [v]
    rw [Complex.sq_norm, Complex.normSq_apply, hsub_re, hsub_im]
    ring
  simp_rw [hint_eq]
  have hsum0 := hu_conv.add hv_conv
  rw [add_zero] at hsum0
  exact hsum0

lemma measurable_limsup_real_of {X : Type*} (m : MeasurableSpace X)
    {f : ℕ → X → ℝ} (hf : ∀ K, Measurable[m] (f K)) :
    Measurable[m] (fun x => Filter.limsup (fun K => f K x) atTop) := by
  letI : MeasurableSpace X := m
  exact Measurable.limsup hf

lemma tendsto_L2_condExp_tail
    {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : MPAction G X μ} {φ : G →+ ℤ} (CF : CovariantFiltration A φ)
    {g : X → ℂ} (hgm : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (hg_tail : μ[g | CF.tail] =ᵐ[μ] 0) :
    Tendsto (fun K : ℕ => ∫ x, ‖μ[g | CF.F (-(K : ℤ))] x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hg_memLp : MemLp g 2 μ :=
    (memLp_top_of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall hgb)).mono_exponent le_top
  let v_Lp : Lp ℂ 2 μ := hg_memLp.toLp g
  have htail_le : CF.tail ≤ mX := (iInf_le CF.F 0).trans (CF.le_ambient 0)
  have : Fact (CF.tail ≤ mX) := ⟨htail_le⟩
  let W : ℕ → Submodule ℂ (Lp ℂ 2 μ) := fun K => lpMeas ℂ ℂ (CF.F (-(K : ℤ))) 2 μ
  have hW_fact : ∀ K : ℕ, Fact (CF.F (-(K : ℤ)) ≤ mX) := fun K => ⟨CF.le_ambient (-(K : ℤ))⟩
  have : ∀ K : ℕ, CompleteSpace (W K) := fun K => by
    have := hW_fact K
    dsimp [W]
    infer_instance
  have hiInf_le_tail : (⨅ K : ℕ, W K) ≤ lpMeas ℂ ℂ CF.tail 2 μ := by
    intro u hu
    rw [Submodule.mem_iInf] at hu
    have hex : ∀ K : ℕ, ∃ f_K : X → ℂ, Measurable[CF.F (-(K : ℤ))] f_K ∧
        (u : X → ℂ) =ᵐ[μ] f_K := by
      intro K
      have hae : AEStronglyMeasurable[CF.F (-(K : ℤ))] (u : X → ℂ) μ :=
        mem_lpMeas_iff_aestronglyMeasurable.mp (hu K)
      refine ⟨hae.mk (u : X → ℂ), ?_, hae.ae_eq_mk⟩
      exact measurable_of_stronglyMeasurable_of (CF.F (-(K : ℤ))) hae.stronglyMeasurable_mk
    choose f_seq hf_meas hf_ae using hex
    let re_lim : X → ℝ := fun x =>
      Filter.limsup (fun K : ℕ => (f_seq K x).re) atTop
    let im_lim : X → ℝ := fun x =>
      Filter.limsup (fun K : ℕ => (f_seq K x).im) atTop
    let f_lim : X → ℂ := fun x => (re_lim x : ℂ) + Complex.I * (im_lim x : ℂ)
    have hf_lim_meas_K0 : ∀ K₀ : ℕ, Measurable[CF.F (-(K₀ : ℤ))] f_lim := by
      intro K₀
      have hshift_re : re_lim = fun x =>
          Filter.limsup (fun K : ℕ => (f_seq (K + K₀) x).re) atTop := by
        ext x
        dsimp [re_lim]
        rw [Filter.limsup_nat_add (fun K => (f_seq K x).re) K₀]
      have hshift_im : im_lim = fun x =>
          Filter.limsup (fun K : ℕ => (f_seq (K + K₀) x).im) atTop := by
        ext x
        dsimp [im_lim]
        rw [Filter.limsup_nat_add (fun K => (f_seq K x).im) K₀]
      have hf_shift_meas : ∀ K : ℕ, Measurable[CF.F (-(K₀ : ℤ))] (f_seq (K + K₀)) := by
        intro K
        have hle : (-(↑(K + K₀) : ℤ)) ≤ -(K₀ : ℤ) := by omega
        exact (hf_meas (K + K₀)).mono (CF.mono hle) le_rfl
      have hre_m : Measurable[CF.F (-(K₀ : ℤ))] re_lim := by
        rw [hshift_re]
        exact measurable_limsup_real_of (CF.F (-(K₀ : ℤ))) fun K =>
          @Measurable.comp X ℂ ℝ (CF.F (-(K₀ : ℤ))) _ _ _ _
            Complex.continuous_re.measurable (hf_shift_meas K)
      have him_m : Measurable[CF.F (-(K₀ : ℤ))] im_lim := by
        rw [hshift_im]
        exact measurable_limsup_real_of (CF.F (-(K₀ : ℤ))) fun K =>
          @Measurable.comp X ℂ ℝ (CF.F (-(K₀ : ℤ))) _ _ _ _
            Complex.continuous_im.measurable (hf_shift_meas K)
      have h1 : Measurable[CF.F (-(K₀ : ℤ))] (fun x => (re_lim x : ℂ)) :=
        @Measurable.comp X ℝ ℂ (CF.F (-(K₀ : ℤ))) _ _ _ _
          Complex.continuous_ofReal.measurable hre_m
      have h2 : Measurable[CF.F (-(K₀ : ℤ))] (fun x => Complex.I * (im_lim x : ℂ)) :=
        measurable_const_mul_of (CF.F (-(K₀ : ℤ))) Complex.I
          (@Measurable.comp X ℝ ℂ (CF.F (-(K₀ : ℤ))) _ _ _ _
            Complex.continuous_ofReal.measurable him_m)
      exact measurable_add_of (CF.F (-(K₀ : ℤ))) h1 h2
    have hf_lim_tail : Measurable[CF.tail] f_lim := by
      intro s hs
      change MeasurableSet[⨅ m : ℤ, CF.F m] (f_lim ⁻¹' s)
      rw [MeasurableSpace.measurableSet_iInf]
      intro m
      have hm_le : -(m.natAbs : ℤ) ≤ m := by omega
      exact CF.mono hm_le _ (hf_lim_meas_K0 m.natAbs hs)
    have hf_lim_ae : (u : X → ℂ) =ᵐ[μ] f_lim := by
      filter_upwards [ae_all_iff.mpr hf_ae] with x hx
      have hre : re_lim x = ((u : X → ℂ) x).re := by
        dsimp [re_lim]
        have hconst : (fun K : ℕ => (f_seq K x).re) =
            fun _ => ((u : X → ℂ) x).re := by
          ext K; rw [← hx K]
        rw [hconst, Filter.limsup_const]
      have him : im_lim x = ((u : X → ℂ) x).im := by
        dsimp [im_lim]
        have hconst : (fun K : ℕ => (f_seq K x).im) =
            fun _ => ((u : X → ℂ) x).im := by
          ext K; rw [← hx K]
        rw [hconst, Filter.limsup_const]
      dsimp [f_lim]
      rw [hre, him]
      simp [mul_comm Complex.I]
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    have hsmeas : StronglyMeasurable[CF.tail] f_lim :=
      stronglyMeasurable_of_measurable_of CF.tail hf_lim_tail
    exact hsmeas.aestronglyMeasurable.congr hf_lim_ae.symm
  have hv_orth_tail : v_Lp ∈ (lpMeas ℂ ℂ CF.tail 2 μ)ᗮ := by
    rw [← Submodule.ker_orthogonalProjectionOnto, LinearMap.mem_ker]
    apply Subtype.ext
    rw [Lp.ext_iff]
    change (condExpL2 ℂ ℂ htail_le v_Lp : X → ℂ) =ᵐ[μ] (0 : Lp ℂ 2 μ)
    refine (hg_memLp.condExpL2_ae_eq_condExp htail_le).trans ?_
    exact hg_tail.trans (Lp.coeFn_zero ℂ 2 μ).symm
  let U : ℕ → Submodule ℂ (Lp ℂ 2 μ) := fun K => (W K)ᗮ
  have hU_mono : Monotone U := by
    intro i j hij
    dsimp [U, W]
    apply Submodule.orthogonal_le
    intro u hu
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hu ⊢
    exact hu.mono (CF.mono (by omega : -(j : ℤ) ≤ -(i : ℤ)))
  have hv_in_closure : v_Lp ∈ (⨆ K : ℕ, U K).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    have horth_eq : (⨆ K : ℕ, U K)ᗮ ≤ lpMeas ℂ ℂ CF.tail 2 μ := by
      refine le_trans ?_ hiInf_le_tail
      intro w hw
      rw [Submodule.mem_iInf]
      intro K
      have hwK : w ∈ (U K)ᗮ := Submodule.orthogonal_le (le_iSup U K) hw
      dsimp [U] at hwK
      rwa [Submodule.orthogonal_orthogonal] at hwK
    exact Submodule.orthogonal_le horth_eq hv_orth_tail
  have hproj_U : Tendsto (fun K : ℕ => (U K).starProjection v_Lp) atTop (𝓝 v_Lp) := by
    have hself : (⨆ K : ℕ, U K).topologicalClosure.starProjection v_Lp = v_Lp :=
      Submodule.starProjection_eq_self_iff.mpr hv_in_closure
    simpa only [hself] using Submodule.starProjection_tendsto_closure_iSup U hU_mono v_Lp
  have hproj_W : Tendsto (fun K : ℕ => (W K).starProjection v_Lp) atTop (𝓝 0) := by
    have hcompl : ∀ K : ℕ, (W K).starProjection v_Lp = v_Lp - (U K).starProjection v_Lp := by
      intro K
      dsimp [U]
      rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
    simp_rw [hcompl]
    have h0 : Tendsto (fun K : ℕ => v_Lp - (U K).starProjection v_Lp) atTop (𝓝 (v_Lp - v_Lp)) :=
      tendsto_const_nhds.sub hproj_U
    rwa [sub_self] at h0
  have hint_eq : ∀ K : ℕ,
      ∫ x, ‖μ[g | CF.F (-(K : ℤ))] x‖ ^ 2 ∂μ = ‖(W K).starProjection v_Lp‖ ^ 2 := by
    intro K
    have := hW_fact K
    have hae : (condExpL2 ℂ ℂ (CF.le_ambient (-(K : ℤ))) v_Lp : X → ℂ) =ᵐ[μ]
        μ[g | CF.F (-(K : ℤ))] :=
      hg_memLp.condExpL2_ae_eq_condExp (CF.le_ambient (-(K : ℤ)))
    have h1 : ∫ x, ‖μ[g | CF.F (-(K : ℤ))] x‖ ^ 2 ∂μ =
        ∫ x, ‖((condExpL2 ℂ ℂ (CF.le_ambient (-(K : ℤ))) v_Lp : Lp ℂ 2 μ) : X → ℂ) x‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [h1, L2_integral_norm_sq_eq]
    rfl
  simp_rw [hint_eq]
  simpa using (hproj_W.norm).pow 2

lemma telescoping_sub_sum {α : Type*} [AddCommGroup α] (u : ℤ → α) :
    ∀ K : ℕ, (∑ m ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), (u m - u (m - 1))) =
      u (K : ℤ) - u (-(K : ℤ))
  | 0 => by simp
  | K + 1 => by
      have hsplit : Finset.Icc (-((K + 1 : ℕ) : ℤ) + 1) ((K + 1 : ℕ) : ℤ) =
          insert (-(K : ℤ))
            (insert (((K : ℤ) + 1)) (Finset.Icc (-(K : ℤ) + 1) (K : ℤ))) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hni1 : (-(K : ℤ)) ∉ insert ((K : ℤ) + 1) (Finset.Icc (-(K : ℤ) + 1) (K : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hni2 : ((K : ℤ) + 1) ∉ Finset.Icc (-(K : ℤ) + 1) (K : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hni1, Finset.sum_insert hni2, telescoping_sub_sum u K]
      have h1 : (-(K : ℤ)) - 1 = -((K + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((K : ℤ) + 1) - 1 = (K : ℤ) := by ring
      have h3 : ((K + 1 : ℕ) : ℤ) = (K : ℤ) + 1 := by push_cast; ring
      rw [h1, h2, h3]
      abel

lemma conjPow_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow m (∑ i ∈ s, f i) = ∑ i ∈ s, conjPow m (f i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_sum (starRingEnd ℂ) f s

lemma norm_finset_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  calc ‖∑ i ∈ s, f i‖ ^ 2
    _ ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
    _ = (∑ i ∈ s, (1 : ℝ) * ‖f i‖) ^ 2 := by simp
    _ ≤ (∑ _i ∈ s, (1 : ℝ) ^ 2) * ∑ i ∈ s, ‖f i‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => ‖f i‖)
    _ = (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by simp

lemma isSubintervalOf_full (N : ℕ) :
    IsSubintervalOf N (Finset.Icc (1 : ℤ) (N : ℤ)) :=
  ⟨fun _ hn => Finset.mem_Icc.mp hn,
   fun _ ha _ hb _ hac hcb =>
     Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1.trans hac, hcb.trans (Finset.mem_Icc.mp hb).2⟩⟩

lemma gowersNorm_one_eq_norm_intervalAvg (N : ℕ) (a : ℤ → ℂ) :
    gowersNorm 1 N a = ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) a‖ := by
  simp [gowersNorm, intervalAvg]

lemma lacunary_summable_of_rpow_decay {a_seq : ℕ → ℝ} {C γ : ℝ}
    (ha_nn : ∀ N, 1 ≤ N → 0 ≤ a_seq N)
    (hC : 0 < C) (hγ : 0 < γ)
    (hdecay : ∀ N, 1 ≤ N → a_seq N ≤ C * (N : ℝ) ^ (-γ))
    (η : ℚ) (hη0 : 0 < η) :
    Summable (fun j : ℕ =>
      let Nj := Nat.floor ((1 + (η : ℝ)) ^ j)
      if 1 ≤ Nj then a_seq Nj else 0) := by
  let base : ℝ := 1 + (η : ℝ)
  have hη_pos : (0 : ℝ) < (η : ℝ) := Rat.cast_pos.mpr hη0
  have hbase : 1 < base := by dsimp [base]; linarith
  let r : ℝ := base ^ (-γ)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr hγ)
  let K_const : ℝ := C * ((2 : ℝ)⁻¹) ^ (-γ)
  have hdom : Summable (fun j : ℕ => K_const * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left K_const
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
  · dsimp only
    split_ifs with hN
    · exact ha_nn _ hN
    · exact le_rfl
  · dsimp only
    let Nj := Nat.floor (base ^ j)
    have hpow_ge1 : (1 : ℝ) ≤ base ^ j := one_le_pow₀ hbase.le
    have hNj1 : 1 ≤ Nj := Nat.le_floor (by exact_mod_cast hpow_ge1)
    rw [ite_eq_left_iff.mpr fun h => absurd hNj1 h]
    have hlt_add : base ^ j < (Nj : ℝ) + 1 := Nat.lt_floor_add_one (base ^ j)
    have hNj_real1 : (1 : ℝ) ≤ (Nj : ℝ) := by exact_mod_cast hNj1
    have hhalf_le : (2 : ℝ)⁻¹ * base ^ j ≤ (Nj : ℝ) := by linarith
    have hhalf_pos : 0 < (2 : ℝ)⁻¹ * base ^ j := by positivity
    have hrpow_le : (Nj : ℝ) ^ (-γ) ≤ ((2 : ℝ)⁻¹ * base ^ j) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf_le (by linarith)
    have hrpow_eq : ((2 : ℝ)⁻¹ * base ^ j) ^ (-γ) = ((2 : ℝ)⁻¹) ^ (-γ) * r ^ j := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      dsimp [r]
      rw [← Real.rpow_natCast base j, ← Real.rpow_mul (by linarith),
        mul_comm (j : ℝ) (-γ), Real.rpow_mul (by linarith), Real.rpow_natCast]
    calc a_seq Nj
      _ ≤ C * (Nj : ℝ) ^ (-γ) := hdecay Nj hNj1
      _ ≤ C * (((2 : ℝ)⁻¹) ^ (-γ) * r ^ j) :=
          mul_le_mul_of_nonneg_left (hrpow_eq ▸ hrpow_le) hC.le
      _ = K_const * r ^ j := by dsimp [K_const]; ring

def linShift {q : ℕ} (η : Fin q → Bool) : MvPolynomial (Fin q) ℤ :=
  ∑ i : Fin q, if η i then MvPolynomial.X i else 0

lemma eval_linShift {q : ℕ} (η : Fin q → Bool) (y : Fin q → ℤ) :
    MvPolynomial.eval y (linShift η) = boolDot η y := by
  unfold linShift boolDot
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma eval_linShift_zero {q : ℕ} (η : Fin q → Bool) :
    MvPolynomial.eval (0 : Fin q → ℤ) (linShift η) = 0 := by
  rw [eval_linShift]
  simp [boolDot]

lemma linShift_sub_ne_zero {q : ℕ} {η η' : Fin q → Bool} (hne : η ≠ η') :
    linShift η - linShift η' ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  intro hzero
  have hev := congr_arg (MvPolynomial.eval (Pi.single i₀ (1 : ℤ))) hzero
  simp only [map_sub, map_zero, eval_linShift, boolDot] at hev
  have hsum : ∀ β : Fin q → Bool,
      (∑ i : Fin q, if β i then (Pi.single i₀ (1 : ℤ) : Fin q → ℤ) i else 0) =
        if β i₀ then 1 else 0 := by
    intro β
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne_i
      simp [Pi.single_eq_of_ne hne_i]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum η, hsum η'] at hev
  cases h1 : η i₀ <;> cases h2 : η' i₀ <;> simp_all

def shiftPolyHom {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    Polynomial ℤ →+* Polynomial (MvPolynomial (Fin q) ℤ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp MvPolynomial.C) (Polynomial.X + Polynomial.C s)

def shiftParamVec {r q : ℕ} (Q₀ : PolyVec r) (η : Fin q → Bool) : ParamPolyVec r q :=
  fun c => shiftPolyHom (linShift η) (Q₀ c)

lemma eval_shiftPolyHom {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ)
    (n : ℤ) (y : Fin q → ℤ) :
    MvPolynomial.eval y ((shiftPolyHom s p).eval (MvPolynomial.C n)) =
      p.eval (n + MvPolynomial.eval y s) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂, Polynomial.eval_add]
  | monomial j a =>
      change MvPolynomial.eval y
          ((Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
            (Polynomial.X + Polynomial.C s) (Polynomial.monomial j a)).eval (MvPolynomial.C n)) =
        (Polynomial.monomial j a).eval (n + MvPolynomial.eval y s)
      rw [Polynomial.eval₂_monomial]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_monomial]

lemma evalParamPolyVec_shiftParamVec {r q : ℕ} (Q₀ : PolyVec r) (η : Fin q → Bool)
    (n : ℤ) (y : Fin q → ℤ) :
    evalParamPolyVec (shiftParamVec Q₀ η) n y = evalPolyVec Q₀ (n + boolDot η y) := by
  ext c
  dsimp [evalParamPolyVec, shiftParamVec, evalPolyVec]
  rw [eval_shiftPolyHom, eval_linShift]

lemma compHomParam_shiftParamVec {r q : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q₀ : PolyVec r) (η : Fin q → Bool) :
    compHomParam φ (shiftParamVec Q₀ η) = shiftPolyHom (linShift η) (compHom φ Q₀) := by
  unfold compHomParam compHom shiftParamVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]
  congr 1
  change Polynomial.C (MvPolynomial.C (φ (Pi.single c 1))) =
    Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) _ (Polynomial.C (φ (Pi.single c 1)))
  rw [Polynomial.eval₂_C, RingHom.comp_apply]

lemma compHomParam_sub {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q₁ Q₂ : ParamPolyVec r p) :
    compHomParam φ (Q₁ - Q₂) = compHomParam φ Q₁ - compHomParam φ Q₂ := by
  unfold compHomParam
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  change Polynomial.C (MvPolynomial.C (φ (Pi.single c 1))) * (Q₁ c - Q₂ c) = _
  ring

lemma natDegree_X_add_C_pow_le {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    ∀ j : ℕ, ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).natDegree ≤ j
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ]
      have h1 : (Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_X_add_C_pow_le s j) h1)

lemma coeff_X_add_C_pow_self {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    ∀ j : ℕ, ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).coeff j = 1
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, coeff_X_add_C_pow_self s j]
      have h0 : ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).coeff (j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_succ_of_le (natDegree_X_add_C_pow_le s j))
      rw [h0, zero_mul, add_zero]

lemma coeff_X_add_C_pow_pred {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    ∀ {j : ℕ}, 1 ≤ j →
      ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).coeff (j - 1) =
        MvPolynomial.C (j : ℤ) * s
  | 0, hj => absurd hj (by decide)
  | 1, _ => by simp
  | j + 2, _ => by
      have hj1 : 1 ≤ j + 1 := by omega
      change (((Polynomial.X + Polynomial.C s) ^ (j + 1) *
        (Polynomial.X + Polynomial.C s)).coeff (j + 1)) = _
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        coeff_X_add_C_pow_self s (j + 1)]
      have hpred := coeff_X_add_C_pow_pred s hj1
      change ((Polynomial.X + Polynomial.C s) ^ (j + 1)).coeff j =
        MvPolynomial.C ((j + 1 : ℕ) : ℤ) * s at hpred
      rw [hpred, one_mul, ← add_one_mul, ← map_one MvPolynomial.C, ← map_add]
      push_cast
      ring_nf

lemma shiftPolyHom_as_sum {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    shiftPolyHom s p =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (MvPolynomial.C (p.coeff j)) *
          (Polynomial.X + Polynomial.C s) ^ j := by
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (Polynomial.X + Polynomial.C s) (Polynomial.monomial j (p.coeff j)) = _
  rw [Polynomial.eval₂_monomial, RingHom.comp_apply]

lemma shiftPolyHom_natDegree_le {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHom s p).natDegree ≤ p.natDegree := by
  rw [shiftPolyHom_as_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  have hj_le : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((natDegree_X_add_C_pow_le s j).trans hj_le)

lemma shiftPolyHom_coeff_top {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHom s p).coeff p.natDegree = MvPolynomial.C (p.coeff p.natDegree) := by
  rw [shiftPolyHom_as_sum, Finset.sum_range_succ, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_X_add_C_pow_self, mul_one]
  have h0 : ∑ j ∈ Finset.range p.natDegree,
      (Polynomial.C (MvPolynomial.C (p.coeff j)) *
        (Polynomial.X + Polynomial.C s) ^ j).coeff p.natDegree = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_X_add_C_pow_le s j).trans_lt (Finset.mem_range.mp hj)),
      mul_zero]
  rw [h0, zero_add]

lemma shiftPolyHom_natDegree {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHom s p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine le_antisymm (shiftPolyHom_natDegree_le s p)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [shiftPolyHom_coeff_top]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    intro hC
    exact hlc (by simpa using congr_arg MvPolynomial.constantCoeff hC)

lemma shiftPolyHom_coeff_pred {q : ℕ} (s : MvPolynomial (Fin q) ℤ)
    {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (shiftPolyHom s p).coeff (p.natDegree - 1) =
      MvPolynomial.C (p.coeff (p.natDegree - 1)) +
        MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) * s := by
  let d := p.natDegree
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [shiftPolyHom_as_sum]
  change (∑ j ∈ Finset.range (d + 1),
    Polynomial.C (MvPolynomial.C (p.coeff j)) *
      (Polynomial.X + Polynomial.C s) ^ j).coeff (d - 1) = _
  rw [Finset.sum_range_succ]
  conv_lhs =>
    arg 1
    arg 1
    rw [hd_eq, Finset.sum_range_succ]
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  have hlow : ∑ x ∈ Finset.range (d - 1),
      MvPolynomial.C (p.coeff x) *
        ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ x).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_X_add_C_pow_le s x).trans_lt (Finset.mem_range.mp hx)), mul_zero]
  rw [hlow, zero_add, coeff_X_add_C_pow_self s (d - 1), mul_one, ← hd_eq,
    coeff_X_add_C_pow_pred s hp, ← mul_assoc, ← map_mul]
  change MvPolynomial.C (p.coeff (d - 1)) + MvPolynomial.C (p.coeff d * (d : ℤ)) * s =
    MvPolynomial.C (p.coeff (d - 1)) + MvPolynomial.C ((d : ℤ) * p.coeff d) * s
  rw [mul_comm (p.coeff d)]

lemma degN_shiftParamVec {r q : ℕ} (Q₀ : PolyVec r) (η : Fin q → Bool) :
    degN (shiftParamVec Q₀ η) = degPolyVec Q₀ := by
  unfold degN degPolyVec shiftParamVec
  refine Finset.sup_congr rfl fun c _ => shiftPolyHom_natDegree (linShift η) (Q₀ c)

lemma shiftPolyHom_sub_natDegree_le_pred {q : ℕ} (s₁ s₂ : MvPolynomial (Fin q) ℤ)
    {p : Polynomial ℤ} (D : ℕ) (hD : 1 ≤ D) (hpD : p.natDegree ≤ D) :
    (shiftPolyHom s₁ p - shiftPolyHom s₂ p).natDegree ≤ D - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Polynomial.coeff_sub]
  by_cases hgt : p.natDegree < N
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((shiftPolyHom_natDegree_le s₁ p).trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((shiftPolyHom_natDegree_le s₂ p).trans_lt hgt), sub_self]
  · have heq : N = p.natDegree := by omega
    rw [heq, shiftPolyHom_coeff_top, shiftPolyHom_coeff_top, sub_self]

lemma shiftPolyHom_sub_natDegree_eq_pred {q : ℕ} {η η' : Fin q → Bool} (hne : η ≠ η')
    {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).natDegree =
      p.natDegree - 1 ∧
    (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).coeff (p.natDegree - 1) =
      MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) *
        (linShift η - linShift η') ∧
    shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p ≠ 0 := by
  have hcoeff :
      (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).coeff (p.natDegree - 1) =
        MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) *
          (linShift η - linShift η') := by
    rw [Polynomial.coeff_sub, shiftPolyHom_coeff_pred (linShift η) hp,
      shiftPolyHom_coeff_pred (linShift η') hp]
    ring
  have hp_ne : p ≠ 0 := by
    intro h0; subst h0; simp at hp
  have ha_ne : (p.natDegree : ℤ) * p.coeff p.natDegree ≠ 0 :=
    mul_ne_zero (by omega) (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hC_ne : (MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) :
      MvPolynomial (Fin q) ℤ) ≠ 0 := by
    intro h0
    exact ha_ne (by simpa using congr_arg MvPolynomial.constantCoeff h0)
  have hcoeff_ne :
      (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero hC_ne (linShift_sub_ne_zero hne)
  have hpoly_ne : shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  have hle : (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).natDegree ≤
      p.natDegree - 1 :=
    shiftPolyHom_sub_natDegree_le_pred _ _ p.natDegree hp le_rfl
  have hge : p.natDegree - 1 ≤
      (shiftPolyHom (linShift η) p - shiftPolyHom (linShift η') p).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff_ne
  exact ⟨le_antisymm hle hge, hcoeff, hpoly_ne⟩

lemma compHomParam_natDegree_le_degN {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : ParamPolyVec r p) :
    (compHomParam φ Q).natDegree ≤ degN Q := by
  unfold compHomParam degN
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun c hc => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Finset.le_sup (f := fun d : Fin r => (Q d).natDegree) hc)

/-- Verification of Proposition 9 hypotheses `(I1)–(I3)` and `(P1)–(P3)` for the `q`-fold
shifted polynomial tuple `{P'_m(n + η · y)}`. -/
lemma sympet_for_shifted_tuple {r' k q : ℕ} (hr' : 1 ≤ r')
    (P' : Fin k → PolyVec r') (l : Fin k)
    (φ' : (Fin r' → ℤ) →+ ℤ) (hφ' : IsPolyTransverse P' l φ') :
    let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
    let nO := Fintype.card IdxO
    let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
    let Ql : Fin (2 ^ q) → ParamPolyVec r' q := fun a => shiftParamVec (P' l) (eL a)
    let σl : Fin (2 ^ q) → ℕ := fun a => boolCard (eL a)
    let Qo : Fin nO → ParamPolyVec r' q := fun b => shiftParamVec (P' (eO b).1.1) (eO b).2
    let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
    ∃ out : SymPETOutput r' q,
      (∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
         (T₀ : ZrAction r' X₀ μ₀) (N : ℕ), 1 ≤ N → ∀ (y : Fin q → ℤ)
         (I : Finset ℤ), IsSubintervalOf N I →
         ∀ (fl : X₀ → ℂ), Measurable fl → (∀ x, ‖fl x‖ ≤ 1) →
         ∀ (go : Fin nO → X₀ → ℂ), (∀ b, Measurable (go b)) → (∀ b x, ‖go b x‖ ≤ 1) →
         (∫ x, ‖intervalAvg N I (fun n =>
             (∏ a : Fin (2 ^ q), conjPow (σl a) (fl (T₀.act (evalParamPolyVec (Ql a) n y) x))) *
             (∏ b : Fin nO, conjPow (σo b) (go b (T₀.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ₀)
           ^ (2 ^ (out.M + out.L - 1))
         ≤ out.C_Q / (N : ℝ) +
           (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
             ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
               ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                 ‖∫ x, boxProd T₀.act
                     (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                     u
                     (fun z => ∏ η : Fin out.S_card,
                       conjPow (out.tau η)
                         (fl (T₀.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                     x ∂μ₀‖) ∧
      (∀ j : Fin out.L, compHomMv φ' (out.R j) ≠ 0) ∧
      (∀ η η' : Fin out.S_card, η ≠ η' → compHomMv φ' (out.c η - out.c η') ≠ 0) := by
  intro eL IdxO nO eO Ql σl Qo σo
  let d_l := degPolyVec (P' l)
  have hd_l : 1 ≤ d_l := hφ'.2.1
  have hcomp_l_deg : (compHom φ' (P' l)).natDegree = d_l := hφ'.1
  have hcomp_l_ge1 : 1 ≤ (compHom φ' (P' l)).natDegree := hcomp_l_deg ▸ hd_l
  have hI1 : ∀ a : Fin (2 ^ q), 1 ≤ degN (Ql a) := by
    intro a
    dsimp [Ql]
    rw [degN_shiftParamVec]
    exact hd_l
  have hP1 : ∀ a : Fin (2 ^ q), (compHomParam φ' (Ql a)).natDegree = degN (Ql a) := by
    intro a
    dsimp [Ql]
    rw [compHomParam_shiftParamVec, shiftPolyHom_natDegree, degN_shiftParamVec, hcomp_l_deg]
  have hQl_diff : ∀ a a' : Fin (2 ^ q), a ≠ a' →
      degN (Ql a - Ql a') = d_l - 1 ∧
      (compHomParam φ' (Ql a - Ql a')).natDegree = d_l - 1 ∧
      compHomParam φ' (Ql a - Ql a') ≠ 0 := by
    intro a a' hne
    have hη_ne : eL a ≠ eL a' := fun h => hne (eL.injective h)
    have hcomp_eq : compHomParam φ' (Ql a - Ql a') =
        shiftPolyHom (linShift (eL a)) (compHom φ' (P' l)) -
          shiftPolyHom (linShift (eL a')) (compHom φ' (P' l)) := by
      rw [compHomParam_sub, compHomParam_shiftParamVec, compHomParam_shiftParamVec]
    obtain ⟨hdeg_c, _, hne_c⟩ := shiftPolyHom_sub_natDegree_eq_pred hη_ne hcomp_l_ge1
    rw [hcomp_l_deg] at hdeg_c
    have hdegN_le : degN (Ql a - Ql a') ≤ d_l - 1 := by
      unfold degN
      refine Finset.sup_le fun c _ => ?_
      have hc_le : (P' l c).natDegree ≤ d_l :=
        Finset.le_sup (f := fun c' : Fin r' => (P' l c').natDegree) (Finset.mem_univ c)
      exact shiftPolyHom_sub_natDegree_le_pred _ _ d_l hd_l hc_le
    have hdegN_ge : d_l - 1 ≤ degN (Ql a - Ql a') := by
      rw [← hdeg_c, ← hcomp_eq]
      exact compHomParam_natDegree_le_degN φ' (Ql a - Ql a')
    exact ⟨le_antisymm hdegN_le hdegN_ge, hcomp_eq ▸ hdeg_c, hcomp_eq ▸ hne_c⟩
  have hI3 : ∀ a a' : Fin (2 ^ q), a ≠ a' → Ql a - Ql a' ≠ 0 := by
    intro a a' hne hzero
    have h0 : compHomParam φ' (Ql a - Ql a') = 0 := by
      rw [hzero]
      simp [compHomParam]
    exact (hQl_diff a a' hne).2.2 h0
  have hP3 : ∀ a a' : Fin (2 ^ q), a ≠ a' →
      (compHomParam φ' (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
      compHomParam φ' (Ql a - Ql a') ≠ 0 := by
    intro a a' hne
    obtain ⟨h1, h2, h3⟩ := hQl_diff a a' hne
    exact ⟨h2.trans h1.symm, h3⟩
  have hQo_diff : ∀ (a : Fin (2 ^ q)) (b : Fin nO),
      1 ≤ degN (Ql a - Qo b) ∧
      (compHomParam φ' (Ql a - Qo b)).natDegree = degN (Ql a - Qo b) := by
    intro a b
    let η := eL a
    let m := (eO b).1.1
    have hm : m ≠ l := (eO b).1.2
    let η' := (eO b).2
    obtain ⟨hcomp_m_deg, hd_m⟩ := hφ'.2.2 m hm
    let d_m := degPolyVec (P' l - P' m)
    let A_vec : ParamPolyVec r' q := shiftParamVec (P' l) η - shiftParamVec (P' l) η'
    let B_vec : ParamPolyVec r' q := shiftParamVec (P' l - P' m) η'
    have hsplit_vec : Ql a - Qo b = A_vec + B_vec := by
      ext c : 1
      dsimp [Ql, Qo, A_vec, B_vec, shiftParamVec, η, m, η']
      change shiftPolyHom (linShift η) (P' l c) - shiftPolyHom (linShift η') (P' m c) =
        (shiftPolyHom (linShift η) (P' l c) - shiftPolyHom (linShift η') (P' l c)) +
          shiftPolyHom (linShift η') (P' l c - P' m c)
      rw [map_sub]
      abel
    have hB_degN : degN B_vec = d_m := degN_shiftParamVec (P' l - P' m) η'
    have hB_comp_deg : (compHomParam φ' B_vec).natDegree = d_m := by
      dsimp [B_vec]
      rw [compHomParam_shiftParamVec, shiftPolyHom_natDegree, hcomp_m_deg]
    by_cases hη : η = η'
    · have hA0 : A_vec = 0 := by dsimp [A_vec]; rw [hη, sub_self]
      rw [hsplit_vec, hA0, zero_add]
      exact ⟨hB_degN ▸ hd_m, hB_comp_deg.trans hB_degN.symm⟩
    · have hA_c_le : ∀ c : Fin r', (A_vec c).natDegree ≤ d_l - 1 := fun c =>
        shiftPolyHom_sub_natDegree_le_pred _ _ d_l hd_l
          (Finset.le_sup (f := fun c' : Fin r' => (P' l c').natDegree) (Finset.mem_univ c))
      have hB_c_le : ∀ c : Fin r', (B_vec c).natDegree ≤ d_m := fun c => by
        dsimp [B_vec, shiftParamVec]
        rw [shiftPolyHom_natDegree]
        exact Finset.le_sup (f := fun c' : Fin r' => ((P' l - P' m) c').natDegree)
          (Finset.mem_univ c)
      have hcomp_add : compHomParam φ' (A_vec + B_vec) =
          compHomParam φ' A_vec + compHomParam φ' B_vec := by
        unfold compHomParam
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        change Polynomial.C (MvPolynomial.C (φ' (Pi.single c 1))) * (A_vec c + B_vec c) = _
        ring
      have hA_comp_eq : compHomParam φ' A_vec =
          shiftPolyHom (linShift η) (compHom φ' (P' l)) -
            shiftPolyHom (linShift η') (compHom φ' (P' l)) := by
        dsimp [A_vec]
        rw [compHomParam_sub, compHomParam_shiftParamVec, compHomParam_shiftParamVec]
      obtain ⟨hA_cdeg, hA_ccoeff, _⟩ := shiftPolyHom_sub_natDegree_eq_pred hη hcomp_l_ge1
      rw [hcomp_l_deg] at hA_cdeg hA_ccoeff
      rw [hsplit_vec]
      rcases lt_trichotomy (d_l - 1) d_m with hlt | heq | hgt
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_m := by
          unfold degN
          refine Finset.sup_le fun c _ => ?_
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le ((hA_c_le c).trans hlt.le) (hB_c_le c))
        have hc_deg : (compHomParam φ' (A_vec + B_vec)).natDegree = d_m := by
          rw [hcomp_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · exact hB_comp_deg
          · rw [hA_comp_eq, hA_cdeg, hB_comp_deg]; exact hlt
        have hdeg_ge : d_m ≤ degN (A_vec + B_vec) :=
          hc_deg ▸ compHomParam_natDegree_le_degN φ' (A_vec + B_vec)
        have hdeg_eq : degN (A_vec + B_vec) = d_m := le_antisymm hdeg_le hdeg_ge
        exact ⟨hdeg_eq ▸ hd_m, hc_deg.trans hdeg_eq.symm⟩
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_l - 1 := by
          unfold degN
          refine Finset.sup_le fun c _ => ?_
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le (hA_c_le c) (heq ▸ hB_c_le c))
        have htop_ne : (compHomParam φ' (A_vec + B_vec)).coeff (d_l - 1) ≠ 0 := by
          rw [hcomp_add, Polynomial.coeff_add, hA_comp_eq, hA_ccoeff]
          have hB_top : (compHomParam φ' B_vec).coeff (d_l - 1) =
              MvPolynomial.C ((compHom φ' (P' l - P' m)).coeff (d_l - 1)) := by
            dsimp [B_vec]
            rw [compHomParam_shiftParamVec]
            have hdeg_pm : (compHom φ' (P' l - P' m)).natDegree = d_l - 1 :=
              hcomp_m_deg.trans heq.symm
            conv_lhs => rw [← hdeg_pm]
            rw [shiftPolyHom_coeff_top, hdeg_pm]
          rw [hB_top]
          let a₁ : ℤ := (d_l : ℤ) * (compHom φ' (P' l)).coeff d_l
          have ha₁_ne : a₁ ≠ 0 := by
            dsimp [a₁]
            have hp_ne : compHom φ' (P' l) ≠ 0 := by
              intro h0; rw [h0] at hcomp_l_ge1; simp at hcomp_l_ge1
            exact mul_ne_zero (by omega)
              (hcomp_l_deg ▸ Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
          intro hsum0
          have hev0 := congr_arg (MvPolynomial.eval (0 : Fin q → ℤ)) hsum0
          simp only [map_add, map_mul, map_sub, MvPolynomial.eval_C,
            eval_linShift_zero, sub_self, mul_zero, zero_add, map_zero] at hev0
          rw [hev0, map_zero, add_zero] at hsum0
          have hC_ne : (MvPolynomial.C a₁ : MvPolynomial (Fin q) ℤ) ≠ 0 := by
            intro h0; exact ha₁_ne (by simpa using congr_arg MvPolynomial.constantCoeff h0)
          exact mul_ne_zero hC_ne (linShift_sub_ne_zero hη) hsum0
        have hc_ge : d_l - 1 ≤ (compHomParam φ' (A_vec + B_vec)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero htop_ne
        have hc_le : (compHomParam φ' (A_vec + B_vec)).natDegree ≤ degN (A_vec + B_vec) :=
          compHomParam_natDegree_le_degN φ' (A_vec + B_vec)
        have hdeg_eq : degN (A_vec + B_vec) = d_l - 1 := le_antisymm hdeg_le (hc_ge.trans hc_le)
        have hc_eq : (compHomParam φ' (A_vec + B_vec)).natDegree = d_l - 1 :=
          le_antisymm (hc_le.trans hdeg_le) hc_ge
        exact ⟨by omega, hc_eq.trans hdeg_eq.symm⟩
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_l - 1 := by
          unfold degN
          refine Finset.sup_le fun c _ => ?_
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le (hA_c_le c) ((hB_c_le c).trans hgt.le))
        have hc_deg : (compHomParam φ' (A_vec + B_vec)).natDegree = d_l - 1 := by
          rw [hcomp_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · rw [hA_comp_eq]; exact hA_cdeg
          · rw [hA_comp_eq, hA_cdeg, hB_comp_deg]; exact hgt
        have hdeg_ge : d_l - 1 ≤ degN (A_vec + B_vec) :=
          hc_deg ▸ compHomParam_natDegree_le_degN φ' (A_vec + B_vec)
        have hdeg_eq : degN (A_vec + B_vec) = d_l - 1 := le_antisymm hdeg_le hdeg_ge
        exact ⟨by omega, hc_deg.trans hdeg_eq.symm⟩
  obtain ⟨out, hpet0, htrans⟩ := proposition_9_sympet (p := q) hr' (Nat.one_le_two_pow)
    Ql σl Qo σo hI1 (fun a b => (hQo_diff a b).1) hI3
  obtain ⟨hR_ne, hc_ne, _⟩ := htrans φ' hP1 (fun a b => (hQo_diff a b).2) hP3
  exact ⟨out, hpet0, hR_ne, hc_ne⟩

/-- Universe-polymorphic lift of Proposition 9's quantitative PET-box inequality `(19)` from
`Type 0` to arbitrary `Type*`. -/
lemma lift_sympet_L2
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {r' p nL nO : ℕ} (T : ZrAction r' X μ)
    (Ql : Fin nL → ParamPolyVec r' p) (σl : Fin nL → ℕ)
    (Qo : Fin nO → ParamPolyVec r' p) (σo : Fin nO → ℕ)
    (out : SymPETOutput r' p)
    (hpet0 : ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
       (T₀ : ZrAction r' X₀ μ₀) (N : ℕ), 1 ≤ N → ∀ (y : Fin p → ℤ)
       (I : Finset ℤ), IsSubintervalOf N I →
       ∀ (fl : X₀ → ℂ), Measurable fl → (∀ x, ‖fl x‖ ≤ 1) →
       ∀ (go : Fin nO → X₀ → ℂ), (∀ b, Measurable (go b)) → (∀ b x, ‖go b x‖ ≤ 1) →
       (∫ x, ‖intervalAvg N I (fun n =>
           (∏ a : Fin nL, conjPow (σl a) (fl (T₀.act (evalParamPolyVec (Ql a) n y) x))) *
           (∏ b : Fin nO, conjPow (σo b) (go b (T₀.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ₀)
         ^ (2 ^ (out.M + out.L - 1))
       ≤ out.C_Q / (N : ℝ) +
         (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
           ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
             ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
               ‖∫ x, boxProd T₀.act
                   (fun j => evalMvPolyVec (out.R j) (appendVec y h))
                   u
                   (fun z => ∏ η : Fin out.S_card,
                     conjPow (out.tau η)
                       (fl (T₀.act (evalMvPolyVec (out.c η) (appendVec y h)) z)))
                   x ∂μ₀‖)
    (N : ℕ) (hN : 1 ≤ N) (y : Fin p → ℤ) (I : Finset ℤ) (hI : IsSubintervalOf N I)
    (fl : X → ℂ) (hflm : Measurable fl) (hflb : ∀ x, ‖fl x‖ ≤ 1)
    (go : Fin nO → X → ℂ) (hgom : ∀ b, Measurable (go b)) (hgob : ∀ b x, ‖go b x‖ ≤ 1) :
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
                x ∂μ‖ := by
  let V : Type := UnitDisk × (Fin nO → UnitDisk)
  let obs : X → V := fun x => (⟨fl x, hflb x⟩, fun b => ⟨go b x, hgob b x⟩)
  have hobs : Measurable obs :=
    hflm.subtype_mk.prodMk (Measurable.of_eval fun b => (hgom b).subtype_mk)
  have hπ : Measurable (orbitMap T.act obs) := measurable_orbitMap T obs hobs
  let S := orbitShift T obs hobs
  let fl₀ : OrbitSpace r' V → ℂ := fun ω => (ω 0).1.1
  let go₀ : Fin nO → OrbitSpace r' V → ℂ := fun b ω => ((ω 0).2 b).1
  have hfl₀m : Measurable fl₀ :=
    measurable_subtypeVal.comp (measurable_fst.comp (measurable_pi_apply 0))
  have hfl₀b : ∀ ω, ‖fl₀ ω‖ ≤ 1 := fun ω => (ω 0).1.2
  have hgo₀m : ∀ b, Measurable (go₀ b) := fun b =>
    measurable_subtypeVal.comp
      ((measurable_pi_apply b).comp (measurable_snd.comp (measurable_pi_apply 0)))
  have hgo₀b : ∀ b ω, ‖go₀ b ω‖ ≤ 1 := fun b ω => ((ω 0).2 b).2
  have hfl₀_pull : ∀ (v : Fin r' → ℤ) (x : X),
      fl₀ (S.act v (orbitMap T.act obs x)) = fl (T.act v x) := by
    intro v x
    change (S.act v (orbitMap T.act obs x) 0).1.1 = fl (T.act v x)
    rw [orbitEval_act T obs hobs v x]
  have hgo₀_pull : ∀ (b : Fin nO) (v : Fin r' → ℤ) (x : X),
      go₀ b (S.act v (orbitMap T.act obs x)) = go b (T.act v x) := by
    intro b v x
    change ((S.act v (orbitMap T.act obs x) 0).2 b).1 = go b (T.act v x)
    rw [orbitEval_act T obs hobs v x]
  let seq₀ : OrbitSpace r' V → ℤ → ℂ := fun ω n =>
    (∏ a : Fin nL, conjPow (σl a) (fl₀ (S.act (evalParamPolyVec (Ql a) n y) ω))) *
    (∏ b : Fin nO, conjPow (σo b) (go₀ b (S.act (evalParamPolyVec (Qo b) n y) ω)))
  have hseq₀_m : ∀ n : ℤ, Measurable (fun ω => seq₀ ω n) := fun n =>
    (Finset.measurable_prod Finset.univ fun a _ =>
      measurable_conjPow_comp _ _ (hfl₀m.comp (S.mp _).measurable)).mul
    (Finset.measurable_prod Finset.univ fun b _ =>
      measurable_conjPow_comp _ _ ((hgo₀m b).comp (S.mp _).measurable))
  have hLHS :
      ∫ ω, ‖intervalAvg N I (seq₀ ω)‖ ^ 2 ∂(orbitMeasure μ T obs) =
      ∫ x, ‖intervalAvg N I (fun n =>
        (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
        (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 ∂μ := by
    have hm0 : Measurable (fun ω => ‖intervalAvg N I (seq₀ ω)‖ ^ 2) :=
      ((measurable_intervalAvg N I hseq₀_m).norm).pow_const 2
    rw [integral_map hπ.aemeasurable hm0.aestronglyMeasurable]
    congr 1; ext x
    have hp : seq₀ (orbitMap T.act obs x) = fun n =>
        (∏ a : Fin nL, conjPow (σl a) (fl (T.act (evalParamPolyVec (Ql a) n y) x))) *
        (∏ b : Fin nO, conjPow (σo b) (go b (T.act (evalParamPolyVec (Qo b) n y) x))) := by
      ext n
      dsimp [seq₀]
      congr 1
      · refine Finset.prod_congr rfl fun a _ => by rw [hfl₀_pull]
      · refine Finset.prod_congr rfl fun b _ => by rw [hgo₀_pull]
    rw [hp]
  have hRHS_box : ∀ (h : Fin out.M → ℤ) (u : Fin out.L → ℤ),
      ∫ ω, boxProd S.act (fun j => evalMvPolyVec (out.R j) (appendVec y h)) u
        (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
          (fl₀ (S.act (evalMvPolyVec (out.c η) (appendVec y h)) z))) ω
        ∂(orbitMeasure μ T obs) =
      ∫ x, boxProd T.act (fun j => evalMvPolyVec (out.R j) (appendVec y h)) u
        (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
          (fl (T.act (evalMvPolyVec (out.c η) (appendVec y h)) z))) x ∂μ := by
    intro h u
    have hm_inner : Measurable (fun z : OrbitSpace r' V => ∏ η : Fin out.S_card,
        conjPow (out.tau η)
          (fl₀ (S.act (evalMvPolyVec (out.c η) (appendVec y h)) z))) :=
      Finset.measurable_prod Finset.univ fun η _ =>
        measurable_conjPow_comp _ _ (hfl₀m.comp (S.mp _).measurable)
    have hm_box := measurable_boxProd S
      (fun j => evalMvPolyVec (out.R j) (appendVec y h)) u hm_inner
    rw [integral_map hπ.aemeasurable hm_box.aestronglyMeasurable]
    congr 1; ext x
    unfold boxProd
    refine Finset.prod_congr rfl fun ε _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun η _ => ?_
    congr 1
    rw [← orbitMap_equivariant T obs hobs _ x, hfl₀_pull]
  have h0 := hpet0 (OrbitSpace r' V) (orbitMeasure μ T obs) S N hN y I hI
    fl₀ hfl₀m hfl₀b go₀ hgo₀m hgo₀b
  rw [hLHS] at h0
  simp_rw [hRHS_box] at h0
  exact h0

lemma cube_polyProd_reindex {X' : Type*} {r' k q : ℕ}
    (act : (Fin r' → ℤ) → X' → X') (P' : Fin k → PolyVec r') (l : Fin k)
    (F_fn : (Fin q → Bool) → Fin k → X' → ℂ)
    (fl : X' → ℂ) (hfl_eq : ∀ η, F_fn η l = fl)
    (y : Fin q → ℤ) (x : X') (n : ℤ) :
    let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
    let nO := Fintype.card IdxO
    let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
    (∏ η : Fin q → Bool,
      conjPow (boolCard η) (polyProd act P' (F_fn η) x (n + boolDot η y))) =
    (∏ a : Fin (2 ^ q),
      conjPow (boolCard (eL a))
        (fl (act (evalParamPolyVec (shiftParamVec (P' l) (eL a)) n y) x))) *
    (∏ b : Fin nO,
      conjPow (boolCard (eO b).2)
        (F_fn (eO b).2 (eO b).1.1
          (act (evalParamPolyVec (shiftParamVec (P' (eO b).1.1) (eO b).2) n y) x))) := by
  intro eL IdxO nO eO
  have hsplit_each : ∀ η : Fin q → Bool,
      conjPow (boolCard η) (polyProd act P' (F_fn η) x (n + boolDot η y)) =
        conjPow (boolCard η) (fl (act (evalPolyVec (P' l) (n + boolDot η y)) x)) *
        ∏ m : {m : Fin k // m ≠ l},
          conjPow (boolCard η)
            (F_fn η m.1 (act (evalPolyVec (P' m.1) (n + boolDot η y)) x)) := by
    intro η
    unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), conjPow_mul,
      hfl_eq η, conjPow_prod]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase l) (p := fun m : Fin k => m ≠ l)]
    intro m
    simp
  simp_rw [hsplit_each, Finset.prod_mul_distrib, evalParamPolyVec_shiftParamVec]
  congr 1
  · exact (Fintype.prod_equiv eL _ _ fun _ => rfl).symm
  · have hprod_pair :
        (∏ η : Fin q → Bool, ∏ m : {m : Fin k // m ≠ l},
          conjPow (boolCard η)
            (F_fn η m.1 (act (evalPolyVec (P' m.1) (n + boolDot η y)) x))) =
        ∏ p : IdxO,
          conjPow (boolCard p.2)
            (F_fn p.2 p.1.1 (act (evalPolyVec (P' p.1.1) (n + boolDot p.2 y)) x)) := by
      rw [Finset.prod_comm]
      exact (Fintype.prod_prod_type (fun p : IdxO =>
        conjPow (boolCard p.2)
          (F_fn p.2 p.1.1 (act (evalPolyVec (P' p.1.1) (n + boolDot p.2 y)) x)))).symm
    rw [hprod_pair]
    exact (Fintype.prod_equiv eO _ _ fun _ => rfl).symm

/-- Algebraic splitting of `ℤ[y_1, …, y_q, h_1, …, h_M]` into `(ℤ[y])[h]` and specialization
at fixed `y : Fin q → ℤ`. -/
def splitYH {q M : ℕ} :
    MvPolynomial (Fin (q + M)) ℤ →+* MvPolynomial (Fin M) (MvPolynomial (Fin q) ℤ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.addCases (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun j => MvPolynomial.X j))

def unsplitYH {q M : ℕ} :
    MvPolynomial (Fin M) (MvPolynomial (Fin q) ℤ) →+* MvPolynomial (Fin (q + M)) ℤ :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X (Fin.castAdd M i)))
    (fun j => MvPolynomial.X (Fin.natAdd q j))

lemma unsplitYH_splitYH {q M : ℕ} (F : MvPolynomial (Fin (q + M)) ℤ) :
    unsplitYH (splitYH F) = F := by
  have hid : unsplitYH.comp (splitYH (q := q) (M := M)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [splitYH, unsplitYH]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
        simp [splitYH, unsplitYH]
  exact congr_fun (congr_arg DFunLike.coe hid) F

def specY {q M : ℕ} (y : Fin q → ℤ) :
    MvPolynomial (Fin (q + M)) ℤ →+* MvPolynomial (Fin (0 + M)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases (fun i => MvPolynomial.C (y i)) (fun j => MvPolynomial.X (Fin.natAdd 0 j)))

def specYVec {r q M : ℕ} (y : Fin q → ℤ) (Q : MvPolyVec r (q + M)) : MvPolyVec r (0 + M) :=
  fun c => specY y (Q c)

lemma eval_specY {q M : ℕ} (y : Fin q → ℤ) (F : MvPolynomial (Fin (q + M)) ℤ)
    (h : Fin M → ℤ) :
    MvPolynomial.eval (appendVec Fin.elim0 h) (specY y F) =
      MvPolynomial.eval (appendVec y h) F := by
  have heq : (MvPolynomial.eval (appendVec Fin.elim0 h)).comp (specY y) =
      MvPolynomial.eval (appendVec y h) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [specY]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [specY, appendVec]
      · simp only [RingHom.comp_apply, specY, MvPolynomial.eval₂Hom_X', Fin.addCases_right,
          MvPolynomial.eval_X, appendVec]
  exact congr_fun (congr_arg DFunLike.coe heq) F

lemma evalMvPolyVec_specYVec {r q M : ℕ} (y : Fin q → ℤ) (Q : MvPolyVec r (q + M))
    (h : Fin M → ℤ) :
    evalMvPolyVec (specYVec y Q) (appendVec Fin.elim0 h) =
      evalMvPolyVec Q (appendVec y h) := by
  ext c
  exact eval_specY y (Q c) h

lemma compHomMv_specYVec {r q M : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (y : Fin q → ℤ) (Q : MvPolyVec r (q + M)) :
    compHomMv φ (specYVec y Q) = specY y (compHomMv φ Q) := by
  unfold compHomMv specYVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]
  congr 1
  simp [specY]

lemma specY_eq_rename_map {q M : ℕ} (y : Fin q → ℤ) (F : MvPolynomial (Fin (q + M)) ℤ) :
    specY y F =
      MvPolynomial.rename (Fin.natAdd 0)
        (MvPolynomial.map (MvPolynomial.eval y) (splitYH F)) := by
  let rhsHom : MvPolynomial (Fin (q + M)) ℤ →+* MvPolynomial (Fin (0 + M)) ℤ :=
    ((MvPolynomial.rename (Fin.natAdd 0)).toRingHom.comp
      (MvPolynomial.map (MvPolynomial.eval y))).comp splitYH
  have heq : specY y = rhsHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [specY, rhsHom, splitYH]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [specY, rhsHom, splitYH]
      · simp only [specY, rhsHom, splitYH, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
          Fin.addCases_right, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X]
  exact congr_fun (congr_arg DFunLike.coe heq) F

lemma extract_nonzero_y_coeff {q M : ℕ} {F : MvPolynomial (Fin (q + M)) ℤ} (hF : F ≠ 0) :
    ∃ p : MvPolynomial (Fin q) ℤ, p ≠ 0 ∧
      ∀ y : Fin q → ℤ, MvPolynomial.eval y p ≠ 0 → specY y F ≠ 0 := by
  have hsplit_ne : splitYH F ≠ 0 := fun h0 => hF (by rw [← unsplitYH_splitYH F, h0, map_zero])
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hsplit_ne
  refine ⟨(splitYH F).coeff α, MvPolynomial.mem_support_iff.mp hα, ?_⟩
  intro y hy
  rw [specY_eq_rename_map]
  have hmap_ne : MvPolynomial.map (MvPolynomial.eval y) (splitYH F) ≠ 0 := by
    intro h0
    have hc : (MvPolynomial.map (MvPolynomial.eval y) (splitYH F)).coeff α = 0 := by
      rw [h0]; rfl
    exact hy hc
  have hinj : Function.Injective (Fin.natAdd 0 : Fin M → Fin (0 + M)) := fun a b h =>
    Fin.ext (by simpa using congr_arg Fin.val h)
  intro hren0
  exact hmap_ne (MvPolynomial.rename_injective _ hinj (by simpa using hren0))

lemma exists_bad_poly_for_sympet {r q M L S_card : ℕ}
    (φT : (Fin r → ℤ) →+ ℤ)
    (R : Fin L → MvPolyVec r (q + M))
    (c : Fin S_card → MvPolyVec r (q + M))
    (hR : ∀ j : Fin L, compHomMv φT (R j) ≠ 0)
    (hc : ∀ η η' : Fin S_card, η ≠ η' → compHomMv φT (c η - c η') ≠ 0) :
    ∃ P_bad : MvPolynomial (Fin q) ℤ, P_bad ≠ 0 ∧
      ∀ y : Fin q → ℤ, MvPolynomial.eval y P_bad ≠ 0 →
        (∀ i : Fin q, y i ≠ 0) ∧
        (∀ j : Fin L, compHomMv φT (specYVec y (R j)) ≠ 0) ∧
        (∀ η η' : Fin S_card, η ≠ η' →
          compHomMv φT (specYVec y (c η) - specYVec y (c η')) ≠ 0) := by
  choose pR hpR_ne hpR_spec using fun j : Fin L => extract_nonzero_y_coeff (hR j)
  let offS := (Finset.univ : Finset (Fin S_card)).offDiag
  have hc_off : ∀ pair : offS, compHomMv φT (c pair.1.1 - c pair.1.2) ≠ 0 :=
    fun pair => hc pair.1.1 pair.1.2 (Finset.mem_offDiag.mp pair.2).2.2
  choose pC hpC_ne hpC_spec using fun pair : offS => extract_nonzero_y_coeff (hc_off pair)
  let P_coord : MvPolynomial (Fin q) ℤ := ∏ i : Fin q, MvPolynomial.X i
  let P_R : MvPolynomial (Fin q) ℤ := ∏ j : Fin L, pR j
  let P_C : MvPolynomial (Fin q) ℤ := ∏ pair : offS, pC pair
  let P_bad : MvPolynomial (Fin q) ℤ := P_coord * P_R * P_C
  have hP_coord_ne : P_coord ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  have hP_R_ne : P_R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hpR_ne j
  have hP_C_ne : P_C ≠ 0 := Finset.prod_ne_zero_iff.mpr fun pair _ => hpC_ne pair
  have hP_bad_ne : P_bad ≠ 0 := mul_ne_zero (mul_ne_zero hP_coord_ne hP_R_ne) hP_C_ne
  refine ⟨P_bad, hP_bad_ne, fun y hy => ?_⟩
  have hy12 : MvPolynomial.eval y P_coord * MvPolynomial.eval y P_R ≠ 0 := by
    intro h0; apply hy; simp [P_bad, map_mul, h0]
  have hy_coord : MvPolynomial.eval y P_coord ≠ 0 := left_ne_zero_of_mul hy12
  have hy_R : MvPolynomial.eval y P_R ≠ 0 := right_ne_zero_of_mul hy12
  have hy_C : MvPolynomial.eval y P_C ≠ 0 := by
    intro h0; apply hy; simp [P_bad, map_mul, h0]
  refine ⟨fun i hi => ?_, fun j => ?_, fun η η' hne => ?_⟩
  · apply hy_coord
    dsimp [P_coord]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  · rw [compHomMv_specYVec]
    refine hpR_spec j y fun h0 => hy_R ?_
    dsimp [P_R]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  · have hsub_eq : specYVec y (c η) - specYVec y (c η') = specYVec y (c η - c η') := by
      ext d; simp [specYVec, map_sub]
    rw [hsub_eq, compHomMv_specYVec]
    let pair : offS := ⟨(η, η'), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩
    refine hpC_spec pair y fun h0 => hy_C ?_
    dsimp [P_C]
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ pair) h0

/-- Projection identities for `projMvPolyVec` and `cocycleProjHom`. -/
lemma evalMvPolyVec_projMvPolyVec {r t : ℕ} (v : Fin r → ℤ)
    (R : MvPolyVec (r + 1) t) (z : Fin t → ℤ) :
    evalMvPolyVec (projMvPolyVec v R) z = cocycleProjHom v (evalMvPolyVec R z) := by
  ext c
  simp [evalMvPolyVec, projMvPolyVec, cocycleProjHom]
  ring

lemma projMvPolyVec_sub {r t : ℕ} (v : Fin r → ℤ) (R₁ R₂ : MvPolyVec (r + 1) t) :
    projMvPolyVec v (R₁ - R₂) = projMvPolyVec v R₁ - projMvPolyVec v R₂ := by
  funext c
  change (R₁ c.castSucc - R₂ c.castSucc) +
      MvPolynomial.C (v c) * (R₁ (Fin.last r) - R₂ (Fin.last r)) =
    (R₁ c.castSucc + MvPolynomial.C (v c) * R₁ (Fin.last r)) -
      (R₂ c.castSucc + MvPolynomial.C (v c) * R₂ (Fin.last r))
  ring

lemma compHomMv_projMvPolyVec {r t : ℕ} (φT : (Fin r → ℤ) →+ ℤ) (v : Fin r → ℤ)
    (R : MvPolyVec (r + 1) t) :
    compHomMv φT (projMvPolyVec v R) = compHomMv (φT.comp (cocycleProjHom v)) R := by
  unfold compHomMv projMvPolyVec
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ c : Fin r, cocycleProjHom v (Pi.single c.castSucc 1) = Pi.single c 1 := by
    intro c; ext d
    simp [cocycleProjHom, Pi.single_apply, Fin.castSucc_inj]
  have hlast : cocycleProjHom v (Pi.single (Fin.last r) 1) = v := by
    ext d
    simp [cocycleProjHom]
  have hv_sum : φT v = ∑ c : Fin r, v c * φT (Pi.single c 1) := by
    have hv_eq : v = ∑ c : Fin r, v c • Pi.single c (1 : ℤ) := by
      ext d; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [AddMonoidHom.map_zsmul, zsmul_eq_mul, Int.cast_id]
  simp only [AddMonoidHom.comp_apply, hcast, hlast, hv_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]
  ring

/-- Two-sided `ℤ`-cocycle group law `A_{m₁ + m₂}(x) = A_{m₁}(T^{m₂ v} x) * A_{m₂}(x)`. -/
lemma cocycleNat_succ_right {X : Type*} {d0 : ℕ} (R : X → X)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) :
    ∀ (k : ℕ) (y : X), cocycleNat R A (k + 1) y = cocycleNat R A k (R y) * A y
  | 0, y => by simp [cocycleNat]
  | k + 1, y => by
      change A (R^[k + 1] y) * cocycleNat R A (k + 1) y =
        (A (R^[k] (R y)) * cocycleNat R A k (R y)) * A y
      rw [cocycleNat_succ_right R A k y, Function.iterate_succ_apply, mul_assoc]

lemma iterate_act_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (w : Fin r → ℤ) :
    ∀ (k : ℕ) (x : X), (T.act w)^[k] x = T.act ((k : ℤ) • w) x
  | 0, x => by simp [T.act_zero]
  | k + 1, x => by
      rw [Function.iterate_succ_apply', iterate_act_eq T w k x, ← T.act_add]
      congr 1
      push_cast
      rw [add_smul, one_smul, add_comm]

lemma cocycleInt_add_one {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (m : ℤ) (x : X) :
    cocycleInt (T.act v) (T.act (-v)) A (m + 1) x =
      A (T.act (m • v) x) * cocycleInt (T.act v) (T.act (-v)) A m x := by
  cases m with
  | ofNat n =>
      have h1 : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
      rw [h1]
      change A ((T.act v)^[n] x) * cocycleNat (T.act v) A n x =
        A (T.act ((n : ℤ) • v) x) * cocycleNat (T.act v) A n x
      rw [iterate_act_eq]
  | negSucc n =>
      cases n with
      | zero =>
          have h0 : Int.negSucc 0 + 1 = 0 := rfl
          have hm1 : (Int.negSucc 0 : ℤ) = -1 := rfl
          rw [h0]
          change (1 : Matrix.unitaryGroup (Fin d0) ℂ) =
            A (T.act ((-1 : ℤ) • v) x) * (A (T.act (-v) x) * 1)⁻¹
          rw [neg_one_smul, mul_one, mul_inv_cancel]
      | succ k =>
          have hstep : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
          rw [hstep]
          let y := (T.act (-v))^[k + 2] x
          have hy_iter : y = T.act (((k + 2 : ℕ) : ℤ) • (-v)) x :=
            iterate_act_eq T (-v) (k + 2) x
          have h1_iter : (T.act (-v))^[k + 1] x = T.act (((k + 1 : ℕ) : ℤ) • (-v)) x :=
            iterate_act_eq T (-v) (k + 1) x
          have hRy : T.act v y = (T.act (-v))^[k + 1] x := by
            rw [hy_iter, h1_iter, ← T.act_add]
            congr 1
            have hk2 : ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
            rw [hk2, add_smul, one_smul]
            abel
          have hy_eq : y = T.act (Int.negSucc (k + 1) • v) x := by
            rw [hy_iter]
            congr 1
            have hns : (Int.negSucc (k + 1) : ℤ) = -((k + 2 : ℕ) : ℤ) := rfl
            rw [hns, neg_smul, ← smul_neg]
          change (cocycleNat (T.act v) A (k + 1) ((T.act (-v))^[k + 1] x))⁻¹ =
            A (T.act (Int.negSucc (k + 1) • v) x) *
              (cocycleNat (T.act v) A (k + 2) y)⁻¹
          rw [← hy_eq, ← hRy, cocycleNat_succ_right (T.act v) A (k + 1) y,
            mul_inv_rev, mul_inv_cancel_left]

lemma cocycleInt_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (m₁ m₂ : ℤ) (x : X) :
    cocycleInt (T.act v) (T.act (-v)) A (m₁ + m₂) x =
      cocycleInt (T.act v) (T.act (-v)) A m₁ (T.act (m₂ • v) x) *
        cocycleInt (T.act v) (T.act (-v)) A m₂ x := by
  induction m₁ using Int.induction_on with
  | zero =>
      simp [cocycleInt, cocycleNat]
  | succ k ih =>
      have hadd : (k : ℤ) + 1 + m₂ = ((k : ℤ) + m₂) + 1 := by ring
      rw [hadd, cocycleInt_add_one, ih, cocycleInt_add_one, ← T.act_add, ← add_smul, mul_assoc]
  | pred k ih =>
      have h1 := cocycleInt_add_one T v A (-(k : ℤ) - 1 + m₂) x
      have h2 := cocycleInt_add_one T v A (-(k : ℤ) - 1) (T.act (m₂ • v) x)
      have heq1 : (-(k : ℤ) - 1 + m₂) + 1 = -(k : ℤ) + m₂ := by ring
      have heq2 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [heq1, ih] at h1
      rw [heq2, ← T.act_add, ← add_smul] at h2
      rw [h2, mul_assoc] at h1
      exact mul_left_cancel h1.symm

/-! ### Free `ℤ^r`-Haar lift probability measure and `ℤ^{r+1}` skew-product action -/

section UnitaryHaarLift

local instance instSecondCountableMatrix (d0 : ℕ) :
    SecondCountableTopology (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d0 → Fin d0 → ℂ))

local instance instBorelSpaceMatrix (d0 : ℕ) :
    BorelSpace (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs (BorelSpace (Fin d0 → Fin d0 → ℂ))

local instance instCompactSpaceUnitaryGroup (d0 : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin d0) ℂ) := by
  let box : Set (Matrix (Fin d0) (Fin d0) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.unitaryGroup (Fin d0) ℂ : Set (Matrix (Fin d0) (Fin d0) ℂ)) ⊆ box := by
    intro U hU i _ j _
    simp [Metric.mem_closedBall, entry_norm_bound_of_unitary hU i j]
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset isClosed_unitary hsub)

def unitaryUnivPosCompacts (d0 : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d0) ℂ) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

def unitaryHaarProb (d0 : ℕ) : Measure (Matrix.unitaryGroup (Fin d0) ℂ) :=
  Measure.haarMeasure (unitaryUnivPosCompacts d0)

instance instIsProbabilityMeasureUnitaryHaarProb (d0 : ℕ) :
    IsProbabilityMeasure (unitaryHaarProb d0) where
  measure_univ := Measure.haarMeasure_self

instance instIsMulLeftInvariantUnitaryHaarProb (d0 : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaarProb d0) := by
  unfold unitaryHaarProb
  infer_instance

def haarLiftAct {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l)
    (wm : Fin (r + 1) → ℤ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) :
    X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ) :=
  (T.act (cocycleProjHom C.v wm) p.1,
   fun z =>
     cocycleInt (T.act C.v) (T.act (-C.v)) C.A (wm (Fin.last r))
       (T.act (z + fun c => wm c.castSucc) p.1) *
     p.2 (z + fun c => wm c.castSucc))

lemma haarLiftAct_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) :
    haarLiftAct T C 0 p = p := by
  apply Prod.ext
  · change T.act (cocycleProjHom C.v 0) p.1 = p.1
    rw [map_zero, T.act_zero]
  · funext z
    have h0 : (fun c : Fin r => (0 : Fin (r + 1) → ℤ) c.castSucc) = 0 := rfl
    change cocycleInt (T.act C.v) (T.act (-C.v)) C.A 0
        (T.act (z + fun c => (0 : Fin (r + 1) → ℤ) c.castSucc) p.1) *
      p.2 (z + fun c => (0 : Fin (r + 1) → ℤ) c.castSucc) = p.2 z
    rw [h0, add_zero]
    simp [cocycleInt, cocycleNat]

lemma haarLiftAct_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l)
    (wm₁ wm₂ : Fin (r + 1) → ℤ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) :
    haarLiftAct T C (wm₁ + wm₂) p = haarLiftAct T C wm₁ (haarLiftAct T C wm₂ p) := by
  let w₁ : Fin r → ℤ := fun c => wm₁ c.castSucc
  let w₂ : Fin r → ℤ := fun c => wm₂ c.castSucc
  let m₁ : ℤ := wm₁ (Fin.last r)
  let m₂ : ℤ := wm₂ (Fin.last r)
  apply Prod.ext
  · change T.act (cocycleProjHom C.v (wm₁ + wm₂)) p.1 =
      T.act (cocycleProjHom C.v wm₁) (T.act (cocycleProjHom C.v wm₂) p.1)
    rw [map_add, T.act_add]
  · funext z
    have hproj₂ : cocycleProjHom C.v wm₂ = w₂ + m₂ • C.v := by
      ext c; simp [cocycleProjHom, w₂, m₂]
    have hw_sum : (fun c : Fin r => (wm₁ + wm₂) c.castSucc) = w₁ + w₂ := rfl
    have hm_sum : (wm₁ + wm₂) (Fin.last r) = m₁ + m₂ := rfl
    have hshift : T.act (z + w₁) (T.act (cocycleProjHom C.v wm₂) p.1) =
        T.act (m₂ • C.v) (T.act (z + (w₁ + w₂)) p.1) := by
      rw [hproj₂, ← T.act_add, ← T.act_add]
      congr 1
      abel
    dsimp only [haarLiftAct]
    rw [hw_sum, hm_sum]
    change cocycleInt (T.act C.v) (T.act (-C.v)) C.A (m₁ + m₂)
        (T.act (z + (w₁ + w₂)) p.1) * p.2 (z + (w₁ + w₂)) =
      cocycleInt (T.act C.v) (T.act (-C.v)) C.A m₁
        (T.act (z + w₁) (T.act (cocycleProjHom C.v wm₂) p.1)) *
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A m₂
        (T.act ((z + w₁) + w₂) p.1) * p.2 ((z + w₁) + w₂))
    rw [hshift, add_assoc z w₁ w₂, ← mul_assoc,
      ← cocycleInt_add T C.v C.A m₁ m₂ (T.act (z + (w₁ + w₂)) p.1)]

lemma haarLiftAct_mp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (wm : Fin (r + 1) → ℤ) :
    MeasurePreserving (haarLiftAct T C wm)
      (μ.prod (Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0)))
      (μ.prod (Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0))) := by
  let U_grp := Matrix.unitaryGroup (Fin C.d0) ℂ
  let ν_U := Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0)
  let w : Fin r → ℤ := fun c => wm c.castSucc
  let m : ℤ := wm (Fin.last r)
  let g : X → ((Fin r → ℤ) → U_grp) → ((Fin r → ℤ) → U_grp) := fun x ω z =>
    cocycleInt (T.act C.v) (T.act (-C.v)) C.A m (T.act (z + w) x) * ω (z + w)
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.of_eval fun z => ?_
    have h1 : Measurable (fun p : X × ((Fin r → ℤ) → U_grp) =>
        cocycleInt (T.act C.v) (T.act (-C.v)) C.A m (T.act (z + w) p.1)) :=
      (measurable_cocycleInt (T.mp C.v).measurable (T.mp (-C.v)).measurable C.hA m).comp
        ((T.mp (z + w)).measurable.comp measurable_fst)
    have h2 : Measurable (fun p : X × ((Fin r → ℤ) → U_grp) => p.2 (z + w)) :=
      (measurable_pi_apply (z + w)).comp measurable_snd
    exact measurable_unitary_mul h1 h2
  have hg_map : ∀ x : X, Measure.map (g x) ν_U = ν_U := by
    intro x
    have hgx_m : Measurable (g x) :=
      Measurable.of_eval fun z =>
        measurable_unitary_mul measurable_const (measurable_pi_apply (z + w))
    refine Measure.eq_infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0) fun s t ht => ?_
    rw [Measure.map_apply hgx_m (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
    let U_z : (Fin r → ℤ) → U_grp := fun z =>
      cocycleInt (T.act C.v) (T.act (-C.v)) C.A m (T.act (z + w) x)
    let s_sh : Finset (Fin r → ℤ) := s.image (fun z => z + w)
    let t_sh : (Fin r → ℤ) → Set U_grp := fun z' =>
      (fun u : U_grp => U_z (z' - w) * u) ⁻¹' t (z' - w)
    have hpre : (g x) ⁻¹' Set.pi (s : Set (Fin r → ℤ)) t =
        Set.pi (s_sh : Set (Fin r → ℤ)) t_sh := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, s_sh, Finset.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, t_sh, add_sub_cancel_right]
      rfl
    have ht_sh : ∀ z' ∈ s_sh, MeasurableSet (t_sh z') := by
      intro z' hz'
      rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
      dsimp only [t_sh]
      rw [add_sub_cancel_right]
      exact (measurable_unitary_mul measurable_const measurable_id) (ht z hz)
    dsimp only [ν_U]
    rw [hpre, Measure.infinitePi_pi (fun _ => unitaryHaarProb C.d0) ht_sh]
    dsimp [s_sh]
    rw [Finset.prod_image (fun z₁ _ z₂ _ h => add_right_cancel h)]
    refine Finset.prod_congr rfl fun z hz => ?_
    dsimp [t_sh]
    rw [add_sub_cancel_right]
    exact MeasureTheory.measure_preimage_mul (unitaryHaarProb C.d0) (U_z z) (t z)
  exact (T.mp (cocycleProjHom C.v wm)).skew_product hgm (Eventually.of_forall hg_map)

def haarLiftAction {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) :
    ZrAction (r + 1) (X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ))
      (μ.prod (Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0))) where
  act := haarLiftAct T C
  act_zero := haarLiftAct_zero T C
  act_add := haarLiftAct_add T C
  mp := haarLiftAct_mp T C

lemma haarLiftAction_act {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) :
    (haarLiftAction T C).act = haarLiftAct T C := rfl

lemma haarLiftAct_fst {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (wm : Fin (r + 1) → ℤ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) :
    (haarLiftAct T C wm p).1 = T.act (cocycleProjHom C.v wm) p.1 := rfl

lemma haarLiftAct_snd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (wm : Fin (r + 1) → ℤ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) (z : Fin r → ℤ) :
    (haarLiftAct T C wm p).2 z =
      cocycleInt (T.act C.v) (T.act (-C.v)) C.A (wm (Fin.last r))
        (T.act (z + fun c => wm c.castSucc) p.1) *
      p.2 (z + fun c => wm c.castSucc) := rfl

def haarLiftF {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (f : Fin k → X → ℂ)
    (c : Fin C.d0) (m : Fin k)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) : ℂ :=
  if m = C.i then f C.i p.1 * ((p.2 0).1 C.a c)
  else if m = C.j then f C.j p.1 * starRingEnd ℂ ((p.2 0).1 C.b c)
  else f m p.1

lemma measurable_haarLiftF {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) {f : Fin k → X → ℂ} (hfm : ∀ m, Measurable (f m))
    (c : Fin C.d0) (m : Fin k) :
    Measurable (haarLiftF C f c m) := by
  unfold haarLiftF
  split_ifs
  · exact ((hfm C.i).comp measurable_fst).mul
      (measurable_unitaryEntry ((measurable_pi_apply 0).comp measurable_snd) C.a c)
  · exact ((hfm C.j).comp measurable_fst).mul
      (Complex.conjCLE.continuous.measurable.comp
        (measurable_unitaryEntry ((measurable_pi_apply 0).comp measurable_snd) C.b c))
  · exact (hfm m).comp measurable_fst

lemma norm_haarLiftF_le_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) {f : Fin k → X → ℂ} (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (c : Fin C.d0) (m : Fin k)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) :
    ‖haarLiftF C f c m p‖ ≤ 1 := by
  unfold haarLiftF
  split_ifs
  · rw [norm_mul]
    have h1 := hfb C.i p.1
    have h2 := entry_norm_bound_of_unitary (p.2 0).2 C.a c
    have h10 : 0 ≤ ‖f C.i p.1‖ := norm_nonneg _
    have h20 : 0 ≤ ‖(p.2 0).1 C.a c‖ := norm_nonneg _
    nlinarith
  · rw [norm_mul, RCLike.norm_conj]
    have h1 := hfb C.j p.1
    have h2 := entry_norm_bound_of_unitary (p.2 0).2 C.b c
    have h10 : 0 ≤ ‖f C.j p.1‖ := norm_nonneg _
    have h20 : 0 ≤ ‖(p.2 0).1 C.b c‖ := norm_nonneg _
    nlinarith
  · exact hfb m p.1

lemma haarLiftF_slot_l {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (f : Fin k → X → ℂ) (c : Fin C.d0) :
    haarLiftF C f c l = fun p => f l p.1 := by
  ext p
  unfold haarLiftF
  rw [ite_eq_right_iff.mpr fun h => absurd h.symm C.hil,
    ite_eq_right_iff.mpr fun h => absurd h.symm C.hjl]

lemma haarLift_twistedPolyProd_split {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (C : AdmissibleCocycle T P l) (f : Fin k → X → ℂ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) (n : ℤ) :
    let P_tilde : Fin k → PolyVec (r + 1) := fun m =>
      if m = C.i then Fin.snoc (P C.j) C.q else Fin.snoc (P m) 0
    twistedPolyProd T P l (some C) f p.1 n =
      ∑ c : Fin C.d0, polyProd (haarLiftAct T C) P_tilde (haarLiftF C f c) p n := by
  intro P_tilde
  have hproj_m : ∀ m : Fin k,
      cocycleProjHom C.v (evalPolyVec (P_tilde m) n) = evalPolyVec (P m) n := by
    intro m
    dsimp [P_tilde]
    split_ifs with hmi
    · subst hmi
      ext d
      simp only [cocycleProjHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evalPolyVec,
        Fin.snoc_castSucc, Fin.snoc_last]
      have hq_d := congr_arg (fun p0 : Polynomial ℤ => p0.eval n) (C.hPq d)
      simp only [Pi.sub_apply, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C] at hq_d
      linarith
    · ext d
      simp [cocycleProjHom, evalPolyVec]
  have hfactor_other : ∀ (c : Fin C.d0) (m : Fin k), m ≠ C.i → m ≠ C.j →
      haarLiftF C f c m (haarLiftAct T C (evalPolyVec (P_tilde m) n) p) =
        f m (T.act (evalPolyVec (P m) n) p.1) := by
    intro c m hmi hmj
    unfold haarLiftF
    rw [ite_eq_right_iff.mpr fun h => absurd h hmi,
      ite_eq_right_iff.mpr fun h => absurd h hmj,
      haarLiftAct_fst, hproj_m m]
  have hfactor_i : ∀ c : Fin C.d0,
      haarLiftF C f c C.i (haarLiftAct T C (evalPolyVec (P_tilde C.i) n) p) =
        f C.i (T.act (evalPolyVec (P C.i) n) p.1) *
          ((cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
              (T.act (evalPolyVec (P C.j) n) p.1) *
            p.2 (evalPolyVec (P C.j) n)).1 C.a c) := by
    intro c
    unfold haarLiftF
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h, haarLiftAct_fst, hproj_m C.i,
      haarLiftAct_snd]
    have hw : (fun d : Fin r => evalPolyVec (P_tilde C.i) n d.castSucc) =
        evalPolyVec (P C.j) n := by
      ext d; simp [P_tilde, evalPolyVec]
    have hm_last : evalPolyVec (P_tilde C.i) n (Fin.last r) = C.q.eval n := by
      simp [P_tilde, evalPolyVec]
    rw [hw, hm_last, zero_add]
  have hfactor_j : ∀ c : Fin C.d0,
      haarLiftF C f c C.j (haarLiftAct T C (evalPolyVec (P_tilde C.j) n) p) =
        f C.j (T.act (evalPolyVec (P C.j) n) p.1) *
          starRingEnd ℂ ((p.2 (evalPolyVec (P C.j) n)).1 C.b c) := by
    intro c
    unfold haarLiftF
    rw [ite_eq_right_iff.mpr fun h => absurd h.symm C.hij,
      ite_eq_left_iff.mpr fun h => absurd rfl h,
      haarLiftAct_fst, hproj_m C.j, haarLiftAct_snd]
    have hw : (fun d : Fin r => evalPolyVec (P_tilde C.j) n d.castSucc) =
        evalPolyVec (P C.j) n := by
      ext d; simp [P_tilde, C.hij.symm, evalPolyVec]
    have hm_last : evalPolyVec (P_tilde C.j) n (Fin.last r) = 0 := by
      simp [P_tilde, C.hij.symm, evalPolyVec]
    rw [hw, hm_last, zero_add]
    simp [cocycleInt, cocycleNat]
  let S_rest : Finset (Fin k) := (Finset.univ.erase C.i).erase C.j
  have hj_mem : C.j ∈ Finset.univ.erase C.i :=
    Finset.mem_erase.mpr ⟨C.hij.symm, Finset.mem_univ _⟩
  have hprod_split : polyProd T.act P f p.1 n =
      f C.i (T.act (evalPolyVec (P C.i) n) p.1) *
      (f C.j (T.act (evalPolyVec (P C.j) n) p.1) *
        ∏ m ∈ S_rest, f m (T.act (evalPolyVec (P m) n) p.1)) := by
    unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ C.i),
      ← Finset.mul_prod_erase (Finset.univ.erase C.i) _ hj_mem]
  have hprod_split_lift : ∀ c : Fin C.d0,
      polyProd (haarLiftAct T C) P_tilde (haarLiftF C f c) p n =
        (((cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
              (T.act (evalPolyVec (P C.j) n) p.1) *
            p.2 (evalPolyVec (P C.j) n)).1 C.a c) *
          starRingEnd ℂ ((p.2 (evalPolyVec (P C.j) n)).1 C.b c)) *
        polyProd T.act P f p.1 n := by
    intro c
    conv_lhs => unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ C.i),
      ← Finset.mul_prod_erase (Finset.univ.erase C.i) _ hj_mem,
      hfactor_i c, hfactor_j c]
    have hrest_eq :
        (∏ m ∈ S_rest, haarLiftF C f c m (haarLiftAct T C (evalPolyVec (P_tilde m) n) p)) =
          ∏ m ∈ S_rest, f m (T.act (evalPolyVec (P m) n) p.1) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hmj : m ≠ C.j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ C.i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      exact hfactor_other c m hmi hmj
    rw [hrest_eq, hprod_split]
    ring
  simp_rw [hprod_split_lift, ← Finset.sum_mul]
  dsimp [twistedPolyProd]
  congr 1
  let M_mat := cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
    (T.act (evalPolyVec (P C.j) n) p.1)
  let U_mat := p.2 (evalPolyVec (P C.j) n)
  have hu_self : U_mat.1 * star U_mat.1 = 1 := by
    simp
  have hunit : (M_mat.1 * U_mat.1) * star U_mat.1 = M_mat.1 := by
    rw [Matrix.mul_assoc, hu_self, Matrix.mul_one]
  have hentry := congr_fun (congr_fun hunit C.a) C.b
  rw [Matrix.mul_apply] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (M_mat * U_mat).1 C.a c * starRingEnd ℂ (U_mat.1 C.b c) =
    (M_mat.1 * U_mat.1) C.a c * (star U_mat.1) c C.b
  rw [Submonoid.coe_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, starRingEnd_apply]

end UnitaryHaarLift

/-- Step 1 of Theorem 2(b): Pointwise Gowers uniformity and simultaneous nilsequence reduction
for a single bounded `φ`-martingale difference. -/
lemma theorem_2_b_martingale_diff
    (hHK : HostKraCriterionInput)
    {G X : Type} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k)
    (φ : G →+ ℤ) (hφ : IsPolyTransverse P l (pullbackHom φ T_gens))
    (CF : CovariantFiltration A φ)
    (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (m₀ : ℤ) (hfl_meas : Measurable[CF.F m₀] (f l))
    (hfl_mart : μ[f l | CF.F (m₀ - 1)] =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, GoodPointwise (A.pullbackZr T_gens) P l optA f x := by
  let T := A.pullbackZr T_gens
  let φT := pullbackHom φ T_gens
  have hPl : IsNonconstPolyVec (P l) := hφ.2.1
  have hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m) :=
    fun m hm => (hφ.2.2 m hm).2
  -- Part (i): Pointwise Gowers uniformity for all q ≥ 1
  let spec : Option (CocycleSpec k) := optA.map fun C => ⟨C.i, C.j, C.q, C.d0⟩
  have hspec : MatchesCocycleSpec spec optA := by
    cases optA <;> simp [spec, MatchesCocycleSpec]
  have hdecay_Uk :=
    (theorem_2_a_martingale_decay hr hk P l hPl hdiff spec).2
  have hae_part1_ge2 : ∀ s : ℕ, 1 ≤ s →
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm (s + 1) N (twistedPolyProd T P l optA f x))
        atTop (𝓝 0) := by
    intro s hs
    obtain ⟨γ_s, C_s, hγ_s, hC_s, hbd_s⟩ := hdecay_Uk s hs
    have hbd_s' : ∀ (N : ℕ), 1 ≤ N →
        ∫ x, (gowersNorm (s + 1) N (twistedPolyProd T P l optA f x)) ^ (2 ^ (s + 1)) ∂μ ≤
          C_s * (N : ℝ) ^ (-γ_s) :=
      hbd_s A T_gens φ hφ CF optA hspec f hfm hfb m₀ hfl_meas hfl_mart
    refine remark_10_lacunary_gowers (twistedPolyProd T P l optA f)
      (measurable_twistedPolyProd T P l optA f hfm)
      (twistedPolyProd_norm_le_one T P l optA f hfb)
      (s + 1) (by omega) fun η hη0 _ => ?_
    exact lacunary_summable_of_rpow_decay
      (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _)
      hC_s hγ_s hbd_s' η hη0
  have hae_part1 : ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0) := by
    have hae_all_s : ∀ᵐ x ∂μ, ∀ s : ℕ, 1 ≤ s →
        Tendsto (fun N : ℕ => gowersNorm (s + 1) N (twistedPolyProd T P l optA f x))
          atTop (𝓝 0) := by
      rw [ae_all_iff]
      intro s
      by_cases hs : 1 ≤ s
      · simp only [hs, true_implies]
        exact hae_part1_ge2 s hs
      · exact Eventually.of_forall fun _ h => absurd h hs
    filter_upwards [hae_all_s] with x hx q hq
    by_cases hq1 : q = 1
    · subst hq1
      have hx2 : Tendsto (fun N : ℕ => gowersNorm 2 N (twistedPolyProd T P l optA f x))
          atTop (𝓝 0) := hx 1 le_rfl
      refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg 1 N _)
        ((eventually_ge_atTop 1).mono fun N hN =>
          lemma_7_a_monotone 1 N le_rfl hN (twistedPolyProd T P l optA f x)) ?_
      simpa using hx2.const_mul (Real.rpow 2 (1 / 4 : ℝ))
    · have hs1 : 1 ≤ q - 1 := by omega
      have hsub : (q - 1) + 1 = q := by omega
      have hxs := hx (q - 1) hs1
      rwa [hsub] at hxs
  -- Part (ii): Fixed-y q-fold cube correlation decay outside algebraic bad set Z_q
  let cubeSeq : ∀ (q : ℕ), (Fin q → ℤ) → X → ℤ → ℂ := fun q y x n =>
    ∏ η : Fin q → Bool,
      conjPow (boolCard η) (twistedPolyProd T P l optA f x (n + boolDot η y))
  have hcube_meas : ∀ (q : ℕ) (y : Fin q → ℤ) (n : ℤ),
      Measurable (fun x => cubeSeq q y x n) := fun q y n =>
    Finset.measurable_prod Finset.univ fun η _ =>
      measurable_conjPow_comp _ _ (measurable_twistedPolyProd T P l optA f hfm (n + boolDot η y))
  have hcube_bdd : ∀ (q : ℕ) (y : Fin q → ℤ) (x : X) (n : ℤ),
      ‖cubeSeq q y x n‖ ≤ 1 := fun q y x n =>
    norm_finset_prod_le_one _ _ fun η _ => by
      rw [norm_conjPow]
      exact twistedPolyProd_norm_le_one T P l optA f hfb x _
  have hcube_vanish : ∀ q : ℕ, 1 ≤ q →
      ∃ P_bad : MvPolynomial (Fin q) ℤ, P_bad ≠ 0 ∧
        ∀ y : Fin q → ℤ, MvPolynomial.eval y P_bad ≠ 0 →
          (∀ i : Fin q, y i ≠ 0) ∧
          ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm 1 N (cubeSeq q y x)) atTop (𝓝 0) := by
    intro q _
    cases optA with
    | none =>
        obtain ⟨out, hpet0, hR_ne, hc_ne⟩ := sympet_for_shifted_tuple (q := q) hr P l φT hφ
        obtain ⟨P_bad, hP_bad_ne, hP_bad⟩ :=
          exists_bad_poly_for_sympet φT out.R out.c hR_ne hc_ne
        refine ⟨P_bad, hP_bad_ne, fun y hy => ?_⟩
        obtain ⟨hy_coord, hR_y, hc_y⟩ := hP_bad y hy
        refine ⟨hy_coord, ?_⟩
        let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
        let nO := Fintype.card IdxO
        let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
        let Ql : Fin (2 ^ q) → ParamPolyVec r q := fun a => shiftParamVec (P l) (eL a)
        let σl : Fin (2 ^ q) → ℕ := fun a => boolCard (eL a)
        let Qo : Fin nO → ParamPolyVec r q := fun b => shiftParamVec (P (eO b).1.1) (eO b).2
        let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
        let go : Fin nO → X → ℂ := fun b => f (eO b).1.1
        let D_tot : ℕ :=
          out.L + (∑ j : Fin out.L, (compHomMv φT (specYVec y (out.R j))).totalDegree) +
            ∑ pair ∈ (Finset.univ : Finset (Fin out.S_card)).offDiag,
              (compHomMv φT (specYVec y (out.c pair.1) - specYVec y (out.c pair.2))).totalDegree
        let K_y : ℝ := out.C_Q * (1 + (D_tot : ℝ) * (2 : ℝ) ^ (out.M + out.L - 1))
        have hK_y : 0 < K_y := mul_pos out.hC (by positivity)
        let m_exp : ℕ := 2 ^ (out.M + out.L - 1)
        have hm_exp : 1 ≤ m_exp := Nat.one_le_two_pow
        have hm_inv_pos : 0 < ((m_exp : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm_exp)
        have hL2_decay : ∀ N : ℕ, 1 ≤ N →
            ∫ x, (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1) ∂μ ≤
              (K_y ^ ((m_exp : ℝ)⁻¹)) * (N : ℝ) ^ (-((m_exp : ℝ)⁻¹)) := by
          intro N hN
          have hE_nn : 0 ≤ ∫ x, (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1) ∂μ :=
            integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _
          have hrew : ∀ x : X, (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1) =
              ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
                (∏ a : Fin (2 ^ q), conjPow (σl a)
                  (f l (T.act (evalParamPolyVec (Ql a) n y) x))) *
                (∏ b : Fin nO, conjPow (σo b)
                  (go b (T.act (evalParamPolyVec (Qo b) n y) x))))‖ ^ 2 := by
            intro x
            rw [pow_two, ← sq, gowersNorm_one_eq_norm_intervalAvg]
            congr 3
            ext n
            exact cube_polyProd_reindex T.act P l (fun _ => f) (f l) (fun _ => rfl) y x n
          have h1 := lift_sympet_L2 μ T Ql σl Qo σo out hpet0 N hN y
            (Finset.Icc (1 : ℤ) (N : ℤ)) (isSubintervalOf_full N)
            (f l) (hfm l) (hfb l) go (fun b => hfm _) (fun b => hfb _)
          simp_rw [← hrew] at h1
          have hbox := peeled_box_sum_bound (p := 0) out.hL out.hS A T_gens φ CF
            m₀ (f l) hfl_meas (hfb l) hfl_mart out.tau
            (fun j => specYVec y (out.R j)) (fun η => specYVec y (out.c η))
            hR_y hc_y N hN
          rw [piFinset_fin_zero, Finset.sum_singleton] at hbox
          simp_rw [evalMvPolyVec_specYVec] at hbox
          have h2 := pet_rhs_le_const_div_N out.hC (out.M + out.L) D_tot N
            (by have := out.hL; omega) hN (by simpa only [Nat.zero_add] using hbox)
          exact pow_bound_to_rpow_decay hE_nn hK_y hm_exp hN (h1.trans h2)
        refine remark_10_lacunary_gowers (cubeSeq q y) (hcube_meas q y) (hcube_bdd q y)
          1 le_rfl fun η hη0 _ => ?_
        exact lacunary_summable_of_rpow_decay
          (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _)
          (Real.rpow_pos_of_pos hK_y _) hm_inv_pos hL2_decay η hη0
    | some C =>
        let P_tilde : Fin k → PolyVec (r + 1) := fun m =>
          if m = C.i then Fin.snoc (P C.j) C.q else Fin.snoc (P m) 0
        obtain ⟨_, htrans_all, _, _⟩ :=
          theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q
        have hφ_tilde : IsPolyTransverse P_tilde l (φT.comp (cocycleProjHom C.v)) :=
          (htrans_all C.v C.hPq C.hdeg).2.2 φT hφ
        obtain ⟨out, hpet0, hR_tilde, hc_tilde⟩ :=
          sympet_for_shifted_tuple (q := q) (by omega : 1 ≤ r + 1) P_tilde l
            (φT.comp (cocycleProjHom C.v)) hφ_tilde
        let R_proj : Fin out.L → MvPolyVec r (q + out.M) :=
          fun j => projMvPolyVec C.v (out.R j)
        let c_proj : Fin out.S_card → MvPolyVec r (q + out.M) :=
          fun η => projMvPolyVec C.v (out.c η)
        have hR_proj_ne : ∀ j : Fin out.L, compHomMv φT (R_proj j) ≠ 0 := by
          intro j
          rw [compHomMv_projMvPolyVec]
          exact hR_tilde j
        have hc_proj_ne : ∀ η η' : Fin out.S_card, η ≠ η' →
            compHomMv φT (c_proj η - c_proj η') ≠ 0 := by
          intro η η' hne
          change compHomMv φT (projMvPolyVec C.v (out.c η) - projMvPolyVec C.v (out.c η')) ≠ 0
          rw [← projMvPolyVec_sub, compHomMv_projMvPolyVec]
          exact hc_tilde η η' hne
        obtain ⟨P_bad, hP_bad_ne, hP_bad⟩ :=
          exists_bad_poly_for_sympet φT R_proj c_proj hR_proj_ne hc_proj_ne
        refine ⟨P_bad, hP_bad_ne, fun y hy => ?_⟩
        obtain ⟨hy_coord, hR_y, hc_y⟩ := hP_bad y hy
        refine ⟨hy_coord, ?_⟩
        let U_grp := Matrix.unitaryGroup (Fin C.d0) ℂ
        let Ω_U := (Fin r → ℤ) → U_grp
        let ν_U := Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProb C.d0)
        let μ_lift := μ.prod ν_U
        let T_lift : ZrAction (r + 1) (X × Ω_U) μ_lift := haarLiftAction T C
        let F_tilde : Fin C.d0 → Fin k → (X × Ω_U) → ℂ := haarLiftF C f
        have hFm : ∀ (c : Fin C.d0) (m : Fin k), Measurable (F_tilde c m) :=
          measurable_haarLiftF C hfm
        have hFb : ∀ (c : Fin C.d0) (m : Fin k) (p : X × Ω_U), ‖F_tilde c m p‖ ≤ 1 :=
          norm_haarLiftF_le_one C hfb
        have hFl_eq : ∀ c : Fin C.d0, F_tilde c l = fun p => f l p.1 :=
          haarLiftF_slot_l C f
        have hhaar_split : ∀ (p : X × Ω_U) (n : ℤ),
            twistedPolyProd T P l (some C) f p.1 n =
              ∑ c : Fin C.d0, polyProd T_lift.act P_tilde (F_tilde c) p n := by
          intro p n
          dsimp only [T_lift, F_tilde]
          rw [haarLiftAction_act]
          exact haarLift_twistedPolyProd_split T P l C f p n
        let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
        let nO := Fintype.card IdxO
        let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
        let Ql : Fin (2 ^ q) → ParamPolyVec (r + 1) q := fun a => shiftParamVec (P_tilde l) (eL a)
        let σl : Fin (2 ^ q) → ℕ := fun a => boolCard (eL a)
        let Qo : Fin nO → ParamPolyVec (r + 1) q :=
          fun b => shiftParamVec (P_tilde (eO b).1.1) (eO b).2
        let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
        let fl_lift : (X × Ω_U) → ℂ := fun p => f l p.1
        have hfl_lift_m : Measurable fl_lift := (hfm l).comp measurable_fst
        have hfl_lift_b : ∀ p, ‖fl_lift p‖ ≤ 1 := fun p => hfb l p.1
        let D_tot : ℕ :=
          out.L + (∑ j : Fin out.L, (compHomMv φT (specYVec y (R_proj j))).totalDegree) +
            ∑ pair ∈ (Finset.univ : Finset (Fin out.S_card)).offDiag,
              (compHomMv φT (specYVec y (c_proj pair.1) - specYVec y (c_proj pair.2))).totalDegree
        let K_y : ℝ := out.C_Q * (1 + (D_tot : ℝ) * (2 : ℝ) ^ (out.M + out.L - 1))
        have hK_y : 0 < K_y := mul_pos out.hC (by positivity)
        let m_exp : ℕ := 2 ^ (out.M + out.L - 1)
        have hm_exp : 1 ≤ m_exp := Nat.one_le_two_pow
        have hm_inv_pos : 0 < ((m_exp : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hm_exp)
        let C_tot : ℝ := ((C.d0 ^ (2 ^ q) : ℕ) : ℝ) ^ (2 : ℕ) * (K_y ^ ((m_exp : ℝ)⁻¹))
        have hd0_pos : 0 < C.d0 ^ (2 ^ q) := Nat.pow_pos C.hd0
        have hC_tot : 0 < C_tot := mul_pos (pow_pos (Nat.cast_pos.mpr hd0_pos) 2)
          (Real.rpow_pos_of_pos hK_y _)
        have hL2_decay : ∀ N : ℕ, 1 ≤ N →
            ∫ x, (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1) ∂μ ≤
              C_tot * (N : ℝ) ^ (-((m_exp : ℝ)⁻¹)) := by
          intro N hN
          let cCube : ((Fin q → Bool) → Fin C.d0) → (X × Ω_U) → ℤ → ℂ := fun c_vec p n =>
            ∏ η : Fin q → Bool,
              conjPow (boolCard η)
                (polyProd T_lift.act P_tilde (F_tilde (c_vec η)) p (n + boolDot η y))
          have hcCube_m : ∀ c_vec n, Measurable (fun p => cCube c_vec p n) := fun c_vec n =>
            Finset.measurable_prod Finset.univ fun η _ =>
              measurable_conjPow_comp _ _
                (measurable_polyProd T_lift P_tilde (F_tilde (c_vec η)) (hFm (c_vec η)) _)
          have heach_cvec : ∀ c_vec : (Fin q → Bool) → Fin C.d0,
              ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift ≤
                (K_y ^ ((m_exp : ℝ)⁻¹)) * (N : ℝ) ^ (-((m_exp : ℝ)⁻¹)) := by
            intro c_vec
            let go_c : Fin nO → (X × Ω_U) → ℂ :=
              fun b => F_tilde (c_vec (eO b).2) (eO b).1.1
            have hE_nn : 0 ≤
                ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift :=
              integral_nonneg fun _ => sq_nonneg _
            have hrew : ∀ p : X × Ω_U,
                intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p) =
                intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
                  (∏ a : Fin (2 ^ q), conjPow (σl a)
                    (fl_lift (T_lift.act (evalParamPolyVec (Ql a) n y) p))) *
                  (∏ b : Fin nO, conjPow (σo b)
                    (go_c b (T_lift.act (evalParamPolyVec (Qo b) n y) p)))) := by
              intro p
              congr 1; ext n
              exact cube_polyProd_reindex T_lift.act P_tilde l
                (fun η => F_tilde (c_vec η)) fl_lift (fun η => hFl_eq (c_vec η)) y p n
            have h1 := lift_sympet_L2 μ_lift T_lift Ql σl Qo σo out hpet0 N hN y
              (Finset.Icc (1 : ℤ) (N : ℤ)) (isSubintervalOf_full N)
              fl_lift hfl_lift_m hfl_lift_b go_c (fun b => hFm _ _) (fun b => hFb _ _)
            simp_rw [← hrew] at h1
            have hbox_proj : ∀ (h : Fin out.M → ℤ) (u : Fin out.L → ℤ),
                ∫ p, boxProd T_lift.act
                    (fun j => evalMvPolyVec (out.R j) (appendVec y h)) u
                    (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
                      (fl_lift (T_lift.act (evalMvPolyVec (out.c η) (appendVec y h)) z))) p
                    ∂μ_lift =
                ∫ x, boxProd T.act
                    (fun j => evalMvPolyVec (specYVec y (R_proj j)) (appendVec Fin.elim0 h)) u
                    (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
                      (f l (T.act (evalMvPolyVec (specYVec y (c_proj η)) (appendVec Fin.elim0 h)) z))) x
                    ∂μ := by
              intro h u
              have hm_inner_x : Measurable (fun z : X => ∏ η : Fin out.S_card,
                  conjPow (out.tau η)
                    (f l (T.act (evalMvPolyVec (specYVec y (c_proj η)) (appendVec Fin.elim0 h)) z))) :=
                Finset.measurable_prod Finset.univ fun η _ =>
                  measurable_conjPow_comp _ _ ((hfm l).comp (T.mp _).measurable)
              have hm_box_x := measurable_boxProd T
                (fun j => evalMvPolyVec (specYVec y (R_proj j)) (appendVec Fin.elim0 h))
                u hm_inner_x
              have hfst_map : Measure.map Prod.fst μ_lift = μ :=
                (measurePreserving_fst (μ := μ) (ν := ν_U)).map_eq
              have hmap_int := integral_map (μ := μ_lift) measurable_fst.aemeasurable
                (by rw [hfst_map]; exact hm_box_x.aestronglyMeasurable)
              rw [hfst_map] at hmap_int
              refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans hmap_int.symm
              unfold boxProd
              refine Finset.prod_congr rfl fun ε _ => ?_
              congr 1
              refine Finset.prod_congr rfl fun η _ => ?_
              congr 1
              dsimp only [fl_lift, T_lift, Function.comp_apply]
              rw [haarLiftAction_act, haarLiftAct_fst, haarLiftAct_fst,
                evalMvPolyVec_specYVec, evalMvPolyVec_projMvPolyVec]
              congr 1
              congr 1
              congr 1
              rw [map_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              split_ifs
              · rw [evalMvPolyVec_specYVec, evalMvPolyVec_projMvPolyVec, AddMonoidHom.map_zsmul]
              · exact map_zero (cocycleProjHom C.v)
            have h1' : (∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift)
                  ^ (2 ^ (out.M + out.L - 1)) ≤
                out.C_Q / (N : ℝ) +
                  (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
                    ∑ h ∈ Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)),
                      ∑ u ∈ Fintype.piFinset (fun _ : Fin out.L => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                        ‖∫ x, boxProd T.act
                            (fun j => evalMvPolyVec (specYVec y (R_proj j)) (appendVec Fin.elim0 h)) u
                            (fun z => ∏ η : Fin out.S_card, conjPow (out.tau η)
                              (f l (T.act (evalMvPolyVec (specYVec y (c_proj η)) (appendVec Fin.elim0 h)) z))) x
                            ∂μ‖ := by
              refine h1.trans (le_of_eq ?_)
              congr 2
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
              rw [hbox_proj h u]
            have hbox := peeled_box_sum_bound (p := 0) out.hL out.hS A T_gens φ CF
              m₀ (f l) hfl_meas (hfb l) hfl_mart out.tau
              (fun j => specYVec y (R_proj j)) (fun η => specYVec y (c_proj η))
              hR_y hc_y N hN
            rw [piFinset_fin_zero, Finset.sum_singleton] at hbox
            have h2 := pet_rhs_le_const_div_N out.hC (out.M + out.L) D_tot N
              (by have := out.hL; omega) hN (by simpa only [Nat.zero_add] using hbox)
            exact pow_bound_to_rpow_decay hE_nn hK_y hm_exp hN (h1'.trans h2)
          have hcube_split_avg : ∀ p : X × Ω_U,
              intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y p.1) =
                ∑ c_vec : (Fin q → Bool) → Fin C.d0,
                  intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p) := by
            intro p
            have hpt : ∀ n : ℤ, cubeSeq q y p.1 n =
                ∑ c_vec : (Fin q → Bool) → Fin C.d0, cCube c_vec p n := by
              intro n
              dsimp [cubeSeq, cCube]
              simp_rw [hhaar_split p _, conjPow_sum]
              rw [Fintype.prod_sum]
            unfold intervalAvg
            simp_rw [hpt]
            rw [Finset.sum_comm, Finset.mul_sum]
          have hfst_map : Measure.map Prod.fst μ_lift = μ :=
            (measurePreserving_fst (μ := μ) (ν := ν_U)).map_eq
          have hm_gn_x : Measurable (fun x : X => (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1)) :=
            (measurable_gowersNorm 1 N (hcube_meas q y)).pow_const 2
          have hint_lift :
              ∫ x, (gowersNorm 1 N (cubeSeq q y x)) ^ (2 ^ 1) ∂μ =
              ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y p.1)‖ ^ 2 ∂μ_lift := by
            have hmap_int := integral_map (μ := μ_lift) measurable_fst.aemeasurable
              (by rw [hfst_map]; exact hm_gn_x.aestronglyMeasurable)
            rw [hfst_map] at hmap_int
            refine hmap_int.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
            dsimp only
            rw [pow_one, gowersNorm_one_eq_norm_intervalAvg]
          have hcCube_int : ∀ c_vec : (Fin q → Bool) → Fin C.d0,
              Integrable (fun p =>
                ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2) μ_lift := by
            intro c_vec
            have hm_avg := ((measurable_intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ))
              (hcCube_m c_vec)).norm).pow_const 2
            refine Integrable.of_bound hm_avg.aestronglyMeasurable 1
              (Eventually.of_forall fun p => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have havg_le : ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ≤ 1 := by
              unfold intervalAvg
              rw [norm_mul, norm_inv, Complex.norm_natCast]
              have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
                rw [Int.card_Icc]; omega
              have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
              calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), cCube c_vec p n‖
                _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖cCube c_vec p n‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
                    exact norm_finset_prod_le_one _ _ fun η _ => by
                      rw [norm_conjPow]
                      exact norm_finset_prod_le_one _ _ fun m _ => hFb _ m _
                _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp [hcard]
                _ = 1 := inv_mul_cancel₀ hN_pos.ne'
            have h0 : 0 ≤ ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ :=
              norm_nonneg _
            nlinarith
          have hcard_cvec : (Finset.univ : Finset ((Fin q → Bool) → Fin C.d0)).card =
              C.d0 ^ (2 ^ q) := by simp
          have hint_sum_all : ∀ s : Finset ((Fin q → Bool) → Fin C.d0),
              Integrable (fun p => ∑ c_vec ∈ s,
                ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2) μ_lift ∧
              ∫ p, (∑ c_vec ∈ s,
                ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2) ∂μ_lift =
                ∑ c_vec ∈ s,
                  ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact ⟨(hcCube_int a).add ih.1, by rw [integral_add (hcCube_int a) ih.1, ih.2]⟩
          rw [hint_lift]
          calc ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y p.1)‖ ^ 2 ∂μ_lift
            _ ≤ ∫ p, ((C.d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ c_vec : (Fin q → Bool) → Fin C.d0,
                    ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                  ((hint_sum_all Finset.univ).1.const_mul _)
                  (Eventually.of_forall fun p => ?_)
                dsimp only
                rw [hcube_split_avg p]
                simpa only [hcard_cvec] using
                  norm_finset_sum_sq_le Finset.univ
                    (fun c_vec => intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p))
            _ = ((C.d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ c_vec : (Fin q → Bool) → Fin C.d0,
                    ∫ p, ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec p)‖ ^ 2 ∂μ_lift := by
                rw [integral_const_mul, (hint_sum_all Finset.univ).2]
            _ ≤ ((C.d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ _c_vec : (Fin q → Bool) → Fin C.d0,
                    ((K_y ^ ((m_exp : ℝ)⁻¹)) * (N : ℝ) ^ (-((m_exp : ℝ)⁻¹))) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun c_vec _ => heach_cvec c_vec) (by positivity)
            _ = C_tot * (N : ℝ) ^ (-((m_exp : ℝ)⁻¹)) := by
                simp [C_tot, hcard_cvec, sq]
                ring
        refine remark_10_lacunary_gowers (cubeSeq q y) (hcube_meas q y) (hcube_bdd q y)
          1 le_rfl fun η hη0 _ => ?_
        exact lacunary_summable_of_rpow_decay
          (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonneg _ _ _) _)
          hC_tot hm_inv_pos hL2_decay η hη0
  -- Choose P_bad for every q ≥ 1 and intersect countable conull sets over (q, y)
  have hex_P_bad : ∀ q : ℕ, ∃ P_bad : MvPolynomial (Fin q) ℤ,
      1 ≤ q → P_bad ≠ 0 ∧
        ∀ y : Fin q → ℤ, MvPolynomial.eval y P_bad ≠ 0 →
          (∀ i : Fin q, y i ≠ 0) ∧
          ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => gowersNorm 1 N (cubeSeq q y x)) atTop (𝓝 0) := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨P_bad, h1, h2⟩ := hcube_vanish q hq
      exact ⟨P_bad, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose P_bad hP_bad using hex_P_bad
  have hae_part2 : ∀ᵐ x ∂μ, ∀ q : ℕ, 1 ≤ q →
      ∀ y : Fin q → ℤ, MvPolynomial.eval y (P_bad q) ≠ 0 →
        Tendsto (fun N : ℕ => gowersNorm 1 N (cubeSeq q y x)) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · simp only [hq, true_implies]
      rw [ae_all_iff]
      intro y
      by_cases hy : MvPolynomial.eval y (P_bad q) ≠ 0
      · filter_upwards [((hP_bad q hq).2 y hy).2] with x hx _
        exact hx
      · exact Eventually.of_forall fun _ h => absurd h hy
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [hae_part1, hae_part2] with x hx1 hx2
  refine ⟨hx1, fun w ⟨s, hs, hnil⟩ => ?_⟩
  let q := s + 1
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  let a_nat : ℕ → ℂ := fun m => twistedPolyProd T P l optA f x (m : ℤ)
  have ha_nat_bdd : ∀ m : ℕ, ‖a_nat m‖ ≤ 1 :=
    fun m => twistedPolyProd_norm_le_one T P l optA f hfb x (m : ℤ)
  have hcorr : ∀ ε > 0, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((H : ℝ) ^ q)⁻¹ *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin q → Bool,
              conjPow (boolCard ε_v)
                (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ < ε := by
    intro ε hε
    let D_q : ℕ := (P_bad q).totalDegree * 2 ^ (q - 1)
    obtain ⟨H₁, hH₁⟩ := exists_nat_gt ((D_q : ℝ) / (ε / 2))
    refine ⟨max 1 H₁, fun H hH => ?_⟩
    have hH_ge1 : 1 ≤ H := (le_max_left 1 H₁).trans hH
    have hH_gt : (D_q : ℝ) / (ε / 2) < (H : ℝ) :=
      lt_of_lt_of_le hH₁ (Nat.cast_le.mpr ((le_max_right 1 H₁).trans hH))
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_ge1
    let B_H := Fintype.piFinset (fun _ : Fin q => Finset.range H)
    let termH : (Fin q → ℕ) → ℕ → ℝ := fun h N =>
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ∏ ε_v : Fin q → Bool,
          conjPow (boolCard ε_v)
            (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖
    have hterm_eq_gn : ∀ (h : Fin q → ℕ) (N : ℕ),
        termH h N = gowersNorm 1 N (cubeSeq q (fun i => (h i : ℤ)) x) := by
      intro h N
      rw [gowersNorm_one_eq_norm_intervalAvg]
      dsimp [termH, intervalAvg, cubeSeq, a_nat]
      congr 2
      refine Finset.sum_congr rfl fun n hn => ?_
      refine Finset.prod_congr rfl fun ε_v _ => ?_
      congr 2
      have hdot_nn : 0 ≤ boolDot ε_v (fun i => (h i : ℤ)) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
      have hn_nn : 0 ≤ n + boolDot ε_v (fun i => (h i : ℤ)) := by
        have := (Finset.mem_Icc.mp hn).1
        omega
      exact Int.toNat_of_nonneg hn_nn
    have hterm_le1 : ∀ (h : Fin q → ℕ) (N : ℕ), 1 ≤ N → termH h N ≤ 1 := by
      intro h N hN
      dsimp [termH]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε_v : Fin q → Bool, conjPow (boolCard ε_v)
                (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun n _ => norm_finset_prod_le_one _ _ fun ε_v _ => ?_))
              (by positivity)
            rw [norm_conjPow]
            exact ha_nat_bdd _
        _ = 1 := by simp [hcard, inv_mul_cancel₀ hN_pos.ne']
    let badH := B_H.filter (fun h => MvPolynomial.eval (fun i => (h i : ℤ)) (P_bad q) = 0)
    let goodH := B_H.filter (fun h => MvPolynomial.eval (fun i => (h i : ℤ)) (P_bad q) ≠ 0)
    have hbad_card : badH.card ≤ D_q * H ^ (q - 1) := by
      let castVec : (Fin q → ℕ) → (Fin q → ℤ) := fun h i => (h i : ℤ)
      have hinj : Function.Injective castVec := fun h₁ h₂ heq => by
        ext i; exact Int.ofNat.inj (congr_fun heq i)
      have himg : Finset.image castVec badH ⊆
          (Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(H : ℤ)) (H : ℤ))).filter
            (fun y => MvPolynomial.eval y (P_bad q) = 0) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
        rcases Finset.mem_filter.mp hh with ⟨hhB, hh0⟩
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hh0⟩
        have hi := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hhB) i)
        simp only [Finset.mem_Ioo, castVec]
        omega
      calc badH.card
        _ = (Finset.image castVec badH).card := (Finset.card_image_of_injective badH hinj).symm
        _ ≤ (P_bad q).totalDegree * (2 * H) ^ (q - 1) :=
            (Finset.card_le_card himg).trans
              (zero_count_any_deg (P_bad q) (hP_bad q hq1).1 H hH_ge1)
        _ = D_q * H ^ (q - 1) := by
            dsimp [D_q]
            rw [Nat.mul_pow]
            ring
    have hbad_frac : ((badH.card : ℝ) / ((H : ℝ) ^ q)) < ε / 2 := by
      have hHq : (H : ℝ) ^ q = (H : ℝ) ^ (q - 1) * (H : ℝ) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega]
        rw [pow_succ]
      have hle1 : (badH.card : ℝ) / ((H : ℝ) ^ q) ≤ (D_q : ℝ) / (H : ℝ) := by
        have hc : (badH.card : ℝ) ≤ (D_q : ℝ) * (H : ℝ) ^ (q - 1) := by exact_mod_cast hbad_card
        rw [hHq]
        calc (badH.card : ℝ) / ((H : ℝ) ^ (q - 1) * (H : ℝ))
          _ ≤ ((D_q : ℝ) * (H : ℝ) ^ (q - 1)) / ((H : ℝ) ^ (q - 1) * (H : ℝ)) :=
              div_le_div_of_nonneg_right hc (by positivity)
          _ = (D_q : ℝ) / (H : ℝ) := by
              have hne : (H : ℝ) ^ (q - 1) ≠ 0 := pow_ne_zero _ hH_pos.ne'
              field_simp
      refine lt_of_le_of_lt hle1 ?_
      rw [div_lt_iff₀ hH_pos]
      have hhalf : 0 < ε / 2 := half_pos hε
      have hmul := (div_lt_iff₀ hhalf).mp hH_gt
      linarith
    have hgood_tend :
        Tendsto (fun N : ℕ => ((H : ℝ) ^ q)⁻¹ * ∑ h ∈ goodH, termH h N) atTop (𝓝 0) := by
      have hsum0 : Tendsto (fun N : ℕ => ∑ h ∈ goodH, termH h N) atTop (𝓝 0) := by
        have hterm0 : ∀ h ∈ goodH, Tendsto (fun N : ℕ => termH h N) atTop (𝓝 0) := fun h hh => by
          simp_rw [hterm_eq_gn h]
          exact hx2 q hq1 (fun i => (h i : ℤ)) (Finset.mem_filter.mp hh).2
        have hind : ∀ s : Finset (Fin q → ℕ),
            (∀ h ∈ s, Tendsto (fun N : ℕ => termH h N) atTop (𝓝 0)) →
            Tendsto (fun N : ℕ => ∑ h ∈ s, termH h N) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a s ha ih =>
            intro hs
            simp_rw [Finset.sum_insert ha]
            simpa using (hs a (Finset.mem_insert_self a s)).add
              (ih fun h hh => hs h (Finset.mem_insert_of_mem hh))
        exact hind goodH hterm0
      simpa using hsum0.const_mul (((H : ℝ) ^ q)⁻¹)
    have hgood_ev := (tendsto_order.mp hgood_tend).2 _ (half_pos hε)
    rcases (eventually_atTop.mp ((eventually_ge_atTop 1).and hgood_ev)) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN => ?_⟩
    rcases hN₀ N hN with ⟨hN1, hgood_lt⟩
    have hsplit_sum :
        ∑ h ∈ B_H, termH h N = (∑ h ∈ badH, termH h N) + ∑ h ∈ goodH, termH h N := by
      dsimp [badH, goodH]
      exact (Finset.sum_filter_add_sum_filter_not B_H
        (fun h => MvPolynomial.eval (fun i => (h i : ℤ)) (P_bad q) = 0)
        (fun h => termH h N)).symm
    rw [hsplit_sum, mul_add]
    have hbad_term : ((H : ℝ) ^ q)⁻¹ * ∑ h ∈ badH, termH h N ≤
        (badH.card : ℝ) / ((H : ℝ) ^ q) := by
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ h ∈ badH, termH h N
        _ ≤ ∑ _h ∈ badH, (1 : ℝ) := Finset.sum_le_sum fun h _ => hterm_le1 h N hN1
        _ = (badH.card : ℝ) := by simp
    linarith
  have hhk_out := lemma_7_c_host_kra hHK q hq1 a_nat ha_nat_bdd hcorr w
    (fun h => absurd h (by omega)) (fun _ => by simpa [q] using hnil)
  have hwa_eq : (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) =
      fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n.toNat * a_nat n.toNat := by
    ext N
    unfold weightedAvg
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 2
    have hn_nn : 0 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact (Int.toNat_of_nonneg hn_nn).symm
  rwa [hwa_eq]

end MartingaleL2Approx

/-- Bounded measurable core of Theorem 2(b). -/
private lemma theorem_2_b_halfspace_reduction_bdd
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {G X : Type} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (A : MPAction G X μ) (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k)
    (φ : G →+ ℤ) (hφ : IsPolyTransverse P l (pullbackHom φ T_gens))
    (CF : CovariantFiltration A φ)
    (optA : Option (AdmissibleCocycle (A.pullbackZr T_gens) P l))
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (hfl_top : Measurable[CF.top] (f l))
    (hfl_tail : μ[f l | CF.tail] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  intro T
  change ∀ᵐ x ∂μ, GoodPointwise T P l optA f x
  let cF : ℤ → X → ℂ := fun m => clampFn (μ[f l | CF.F m])
  let g_K : ℕ → X → ℂ := fun K x => cF (K : ℤ) x - cF (-(K : ℤ)) x
  have hgK_meas : ∀ K : ℕ, Measurable (g_K K) := fun K =>
    ((measurable_clampCond_F CF (K : ℤ) (f l)).mono (CF.le_ambient _) le_rfl).sub
      ((measurable_clampCond_F CF (-(K : ℤ)) (f l)).mono (CF.le_ambient _) le_rfl)
  have hgK_bdd : ∀ (K : ℕ) (x : X), ‖g_K K x‖ ≤ 4 := by
    intro K x
    dsimp [g_K, cF]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_clampFn_le (μ[f l | CF.F (K : ℤ)]) x,
                    norm_clampFn_le (μ[f l | CF.F (-(K : ℤ))]) x])
  have hgK_good : ∀ K : ℕ,
      ∀ᵐ x ∂μ, GoodPointwise T P l optA (Function.update f l (g_K K)) x := by
    intro K
    let d_scaled : ℤ → X → ℂ := fun m x => ((4 : ℂ)⁻¹) * (cF m x - cF (m - 1) x)
    have hd_good : ∀ m : ℤ,
        ∀ᵐ x ∂μ, GoodPointwise T P l optA (Function.update f l (fun x => (4 : ℂ) * d_scaled m x)) x := by
      intro m
      have hd_meas_F : Measurable[CF.F m] (d_scaled m) := by
        have h1 : Measurable[CF.F m] (cF m) := measurable_clampCond_F CF m (f l)
        have h2 : Measurable[CF.F m] (cF (m - 1)) :=
          (measurable_clampCond_F CF (m - 1) (f l)).mono (CF.mono (by omega)) le_rfl
        exact measurable_const_mul_of (CF.F m) ((4 : ℂ)⁻¹) (measurable_sub_of (CF.F m) h1 h2)
      have hd_meas : Measurable (d_scaled m) := hd_meas_F.mono (CF.le_ambient m) le_rfl
      have hd_bdd : ∀ x : X, ‖d_scaled m x‖ ≤ 1 := by
        intro x
        dsimp [d_scaled, cF]
        rw [norm_mul]
        have h1 : ‖((4 : ℂ)⁻¹)‖ = (4 : ℝ)⁻¹ := by norm_num
        have h2 : ‖clampFn (μ[f l | CF.F m]) x - clampFn (μ[f l | CF.F (m - 1)]) x‖ ≤ 4 :=
          (norm_sub_le _ _).trans
            (by linarith [norm_clampFn_le (μ[f l | CF.F m]) x,
                          norm_clampFn_le (μ[f l | CF.F (m - 1)]) x])
        rw [h1]
        linarith
      have hd_mart : μ[d_scaled m | CF.F (m - 1)] =ᵐ[μ] 0 := by
        have hae_eq : d_scaled m =ᵐ[μ]
            fun x => ((4 : ℂ)⁻¹) • (μ[f l | CF.F m] x - μ[f l | CF.F (m - 1)] x) := by
          filter_upwards [clampCond_F_ae_eq CF m (hfm l) (hfb l),
            clampCond_F_ae_eq CF (m - 1) (hfm l) (hfb l)] with x hx1 hx2
          dsimp [d_scaled, cF]
          rw [hx1, hx2]
        refine (condExp_congr_ae hae_eq).trans ?_
        have hsub_int : Integrable (fun x => μ[f l | CF.F m] x - μ[f l | CF.F (m - 1)] x) μ :=
          integrable_condExp.sub integrable_condExp
        let L4 : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((4 : ℂ)⁻¹)).restrictScalars ℝ)
        refine (L4.comp_condExp_comm (m := CF.F (m - 1)) hsub_int).symm.trans ?_
        have hce_sub : μ[fun x => μ[f l | CF.F m] x - μ[f l | CF.F (m - 1)] x | CF.F (m - 1)] =ᵐ[μ]
            μ[μ[f l | CF.F m] | CF.F (m - 1)] - μ[μ[f l | CF.F (m - 1)] | CF.F (m - 1)] :=
          condExp_sub integrable_condExp integrable_condExp (CF.F (m - 1))
        have htower1 : μ[μ[f l | CF.F m] | CF.F (m - 1)] =ᵐ[μ] μ[f l | CF.F (m - 1)] :=
          condExp_condExp_of_le (CF.mono (by omega)) (CF.le_ambient m)
        have htower2 : μ[μ[f l | CF.F (m - 1)] | CF.F (m - 1)] =ᵐ[μ] μ[f l | CF.F (m - 1)] :=
          condExp_condExp_of_le le_rfl (CF.le_ambient (m - 1))
        filter_upwards [hce_sub, htower1, htower2] with x hxs hxt1 hxt2
        dsimp [Function.comp_apply, L4]
        rw [hxs]
        simp [Pi.sub_apply, hxt1, hxt2]
      have hfm' : ∀ idx, Measurable (Function.update f l (d_scaled m) idx) := by
        intro idx
        by_cases hidx : idx = l
        · subst hidx; simpa using hd_meas
        · simpa [hidx] using hfm idx
      have hfb' : ∀ idx x, ‖Function.update f l (d_scaled m) idx x‖ ≤ 1 := by
        intro idx x
        by_cases hidx : idx = l
        · subst hidx; simpa using hd_bdd x
        · simpa [hidx] using hfb idx x
      have hfl_m' : Measurable[CF.F m] (Function.update f l (d_scaled m) l) := by
        simpa using hd_meas_F
      have hfl_mart' : μ[Function.update f l (d_scaled m) l | CF.F (m - 1)] =ᵐ[μ] 0 := by
        simpa using hd_mart
      filter_upwards [theorem_2_b_martingale_diff hHK hr hk A T_gens P l φ hφ CF optA
        (Function.update f l (d_scaled m)) hfm' hfb' m hfl_m' hfl_mart'] with x hx
      have hupd : Function.update (Function.update f l (d_scaled m)) l (d_scaled m) =
          Function.update f l (d_scaled m) := by
        ext idx; by_cases h : idx = l <;> simp [h]
      have hx' : GoodPointwise T P l optA
          (Function.update (Function.update f l (d_scaled m)) l (d_scaled m)) x := by
        rwa [hupd]
      have hmul := goodPointwise_const_mul T P l optA (Function.update f l (d_scaled m))
        (4 : ℂ) (d_scaled m) x hx'
      have hupd2 : Function.update (Function.update f l (d_scaled m)) l
          (fun y => (4 : ℂ) * d_scaled m y) =
          Function.update f l (fun y => (4 : ℂ) * d_scaled m y) := by
        ext idx; by_cases h : idx = l <;> simp [h]
      rwa [hupd2] at hmul
    let I_K := Finset.Icc (-(K : ℤ) + 1) (K : ℤ)
    have hae_fin : ∀ᵐ x ∂μ, ∀ m ∈ I_K,
        GoodPointwise T P l optA (Function.update f l (fun y => (4 : ℂ) * d_scaled m y)) x := by
      have hall : ∀ᵐ x ∂μ, ∀ m : ℤ,
          GoodPointwise T P l optA (Function.update f l (fun y => (4 : ℂ) * d_scaled m y)) x :=
        ae_all_iff.mpr hd_good
      filter_upwards [hall] with x hx m _
      exact hx m
    filter_upwards [hae_fin] with x hx
    have hsum_good := goodPointwise_finset_sum T P l optA f I_K
      (fun m y => (4 : ℂ) * d_scaled m y) x hx
    have htele : (fun y => ∑ m ∈ I_K, (4 : ℂ) * d_scaled m y) = g_K K := by
      ext y
      have h4 : ∀ m : ℤ, (4 : ℂ) * d_scaled m y = cF m y - cF (m - 1) y := by
        intro m
        dsimp [d_scaled]
        ring
      simp_rw [h4]
      exact telescoping_sub_sum (fun m => cF m y) K
    rwa [htele] at hsum_good
  -- Show ∫ ‖f l x - g_K K x‖ ^ 2 ∂μ → 0 as K → ∞
  have hL2_tendsto :
      Tendsto (fun K : ℕ => Real.sqrt (∫ x, ‖f l x - g_K K x‖ ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hbound : ∀ K : ℕ,
        ∫ x, ‖f l x - g_K K x‖ ^ 2 ∂μ ≤
          2 * (∫ x, ‖f l x - μ[f l | CF.F (K : ℤ)] x‖ ^ 2 ∂μ) +
            2 * (∫ x, ‖μ[f l | CF.F (-(K : ℤ))] x‖ ^ 2 ∂μ) := by
      intro K
      have h1_int : Integrable (fun x => ‖f l x - μ[f l | CF.F (K : ℤ)] x‖ ^ 2) μ := by
        have hm1 : Measurable (μ[f l | CF.F (K : ℤ)]) :=
          (stronglyMeasurable_condExp.mono (CF.le_ambient (K : ℤ))).measurable
        refine Integrable.of_bound (((hfm l).sub hm1).norm.pow_const 2).aestronglyMeasurable 9 ?_
        filter_upwards [clampCond_F_ae_eq CF (K : ℤ) (hfm l) (hfb l)] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hx]
        have hle : ‖f l x - clampFn (μ[f l | CF.F (K : ℤ)]) x‖ ≤ 3 :=
          (norm_sub_le _ _).trans (by linarith [hfb l x, norm_clampFn_le (μ[f l | CF.F (K : ℤ)]) x])
        have h0 : 0 ≤ ‖f l x - clampFn (μ[f l | CF.F (K : ℤ)]) x‖ := norm_nonneg _
        nlinarith
      have h2_int : Integrable (fun x => ‖μ[f l | CF.F (-(K : ℤ))] x‖ ^ 2) μ := by
        have hm2 : Measurable (μ[f l | CF.F (-(K : ℤ))]) :=
          (stronglyMeasurable_condExp.mono (CF.le_ambient (-(K : ℤ)))).measurable
        refine Integrable.of_bound ((hm2.norm).pow_const 2).aestronglyMeasurable 4 ?_
        filter_upwards [clampCond_F_ae_eq CF (-(K : ℤ)) (hfm l) (hfb l)] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hx]
        have hle := norm_clampFn_le (μ[f l | CF.F (-(K : ℤ))]) x
        have h0 : 0 ≤ ‖clampFn (μ[f l | CF.F (-(K : ℤ))]) x‖ := norm_nonneg _
        nlinarith
      have h0_int : Integrable (fun x => ‖f l x - g_K K x‖ ^ 2) μ := by
        refine Integrable.of_bound (((hfm l).sub (hgK_meas K)).norm.pow_const 2).aestronglyMeasurable
          25 (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖f l x - g_K K x‖ ≤ 5 :=
          (norm_sub_le _ _).trans (by linarith [hfb l x, hgK_bdd K x])
        have h0 : 0 ≤ ‖f l x - g_K K x‖ := norm_nonneg _
        nlinarith
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1_int.const_mul 2) (h2_int.const_mul 2)]
      refine integral_mono_ae h0_int ((h1_int.const_mul 2).add (h2_int.const_mul 2)) ?_
      filter_upwards [clampCond_F_ae_eq CF (K : ℤ) (hfm l) (hfb l),
        clampCond_F_ae_eq CF (-(K : ℤ)) (hfm l) (hfb l)] with x hx1 hx2
      dsimp only [g_K, cF, Pi.add_apply]
      rw [hx1, hx2]
      have htri : ‖f l x - (μ[f l | CF.F (K : ℤ)] x - μ[f l | CF.F (-(K : ℤ))] x)‖ ≤
          ‖f l x - μ[f l | CF.F (K : ℤ)] x‖ + ‖μ[f l | CF.F (-(K : ℤ))] x‖ := by
        calc ‖f l x - (μ[f l | CF.F (K : ℤ)] x - μ[f l | CF.F (-(K : ℤ))] x)‖
          _ = ‖(f l x - μ[f l | CF.F (K : ℤ)] x) + μ[f l | CF.F (-(K : ℤ))] x‖ := by ring_nf
          _ ≤ ‖f l x - μ[f l | CF.F (K : ℤ)] x‖ + ‖μ[f l | CF.F (-(K : ℤ))] x‖ := norm_add_le _ _
      have ha0 : 0 ≤ ‖f l x - (μ[f l | CF.F (K : ℤ)] x - μ[f l | CF.F (-(K : ℤ))] x)‖ :=
        norm_nonneg _
      nlinarith [sq_nonneg (‖f l x - μ[f l | CF.F (K : ℤ)] x‖ - ‖μ[f l | CF.F (-(K : ℤ))] x‖)]
    have hsq_tend : Tendsto (fun K : ℕ => ∫ x, ‖f l x - g_K K x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      refine squeeze_zero (fun K => integral_nonneg fun _ => sq_nonneg _) hbound ?_
      have ht1 := (tendsto_L2_condExp_top CF (hfm l) (hfb l) hfl_top).const_mul 2
      have ht2 := (tendsto_L2_condExp_tail CF (hfm l) (hfb l) hfl_tail).const_mul 2
      simpa using ht1.add ht2
    simpa using hsq_tend.sqrt
  -- Extract subsequence K_seq j with L^2 error ≤ 2^{-j}
  have hex_K : ∀ j : ℕ, ∃ K : ℕ,
      Real.sqrt (∫ x, ‖f l x - g_K K x‖ ^ 2 ∂μ) ≤ ((2 : ℝ)⁻¹) ^ j := by
    intro j
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ j := by positivity
    have hev := (tendsto_order.mp hL2_tendsto).2 _ hpos
    rcases hev.exists with ⟨K, hK⟩
    exact ⟨K, hK.le⟩
  choose K_seq hK_seq using hex_K
  exact goodPointwise_of_L2_approx hMST hr T P l optA f hfm hfb
    (fun j => g_K (K_seq j))
    (fun j => hgK_meas (K_seq j))
    (fun j => ⟨4, by norm_num, hgK_bdd (K_seq j)⟩)
    hK_seq
    (fun j => hgK_good (K_seq j))

private lemma goodPointwise_of_seq_const_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f g : Fin k → X → ℂ)
    (c : ℂ) (x : X)
    (hseq : twistedPolyProd T P l optA f x = fun n => c * twistedPolyProd T P l optA g x n)
    (hg : GoodPointwise T P l optA g x) :
    GoodPointwise T P l optA f x := by
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · simp_rw [hseq]
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonneg q N _)
      ((eventually_ge_atTop 1).mono fun N hN => gowersNorm_const_mul_le q N hq hN c _) ?_
    simpa using (hg.1 q hq).const_mul ‖c‖
  · simp_rw [hseq]
    have hw_eq : ∀ N : ℕ,
        weightedAvg N w (fun n => c * twistedPolyProd T P l optA g x n) =
          c * weightedAvg N w (twistedPolyProd T P l optA g x) := by
      intro N
      unfold weightedAvg
      have : ∀ n : ℤ,
          w n.toNat * (c * twistedPolyProd T P l optA g x n) =
            c * (w n.toNat * twistedPolyProd T P l optA g x n) := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      ring
    simp_rw [hw_eq]
    simpa using (hg.2 w hw).const_mul c

private lemma twistedPolyProd_ae_eq_scale {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f g : Fin k → X → ℂ) (B : Fin k → ℂ)
    (hae : ∀ m, f m =ᵐ[μ] fun x => B m * g m x) :
    ∀ᵐ x ∂μ, twistedPolyProd T P l optA f x =
      fun n => (∏ m : Fin k, B m) * twistedPolyProd T P l optA g x n := by
  have hall : ∀ᵐ x ∂μ, ∀ (m : Fin k) (n : ℤ),
      f m (T.act (evalPolyVec (P m) n) x) = B m * g m (T.act (evalPolyVec (P m) n) x) := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro n
    exact (T.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp (hae m)
  filter_upwards [hall] with x hx
  ext n
  have hpp : polyProd T.act P f x n = (∏ m : Fin k, B m) * polyProd T.act P g x n := by
    unfold polyProd
    calc ∏ m : Fin k, f m (T.act (evalPolyVec (P m) n) x)
      _ = ∏ m : Fin k, (B m * g m (T.act (evalPolyVec (P m) n) x)) :=
          Finset.prod_congr rfl fun m _ => hx m n
      _ = (∏ m : Fin k, B m) * ∏ m : Fin k, g m (T.act (evalPolyVec (P m) n) x) :=
          Finset.prod_mul_distrib
  cases optA with
  | none => exact hpp
  | some C =>
    simp only [twistedPolyProd, hpp]
    ring

/-- Theorem 2(b): Pointwise Gowers uniformity and simultaneous nilsequence reduction
for `f_l ∈ L^∞(F_∞)` with `E[f_l | F_{-∞}] = 0`. -/
theorem theorem_2_b_halfspace_reduction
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
  intro T
  have htop_le : CF.top ≤ mX := iSup_le CF.le_ambient
  have hex : ∀ m : Fin k, ∃ (B : ℝ) (g : X → ℂ),
      1 ≤ B ∧ Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      (f m =ᵐ[μ] fun x => (B : ℂ) * g x) ∧
      (m = l → Measurable[CF.top] g ∧ μ[g | CF.tail] =ᵐ[μ] 0) := by
    intro m
    by_cases hm : m = l
    · subst hm
      let B : ℝ := max 1 (eLpNorm (f m) ⊤ μ).toReal
      have hB1 : 1 ≤ B := le_max_left 1 _
      have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
      let g : X → ℂ := fun x => if ‖f m x‖ ≤ B then ((B : ℂ)⁻¹) * f m x else 0
      have hg_top : Measurable[CF.top] g := by
        have hset : MeasurableSet[CF.top] {x : X | ‖f m x‖ ≤ B} :=
          (measurable_norm.comp hfl_top) measurableSet_Iic
        exact Measurable.ite hset (measurable_const_mul_of CF.top ((B : ℂ)⁻¹) hfl_top)
          measurable_const
      have hg_meas : Measurable g := hg_top.mono htop_le le_rfl
      have hg_bdd : ∀ x, ‖g x‖ ≤ 1 := by
        intro x
        dsimp [g]
        split_ifs with hle
        · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBpos.le]
          exact (inv_mul_le_iff₀ hBpos).mpr (by linarith)
        · simp
      have hbd_ae : ∀ᵐ x ∂μ, ‖f m x‖ ≤ B := by
        have h1 := ae_le_eLpNormEssSup (f := f m) (μ := μ)
        filter_upwards [h1] with x hx
        have hfin : eLpNorm (f m) ⊤ μ ≠ ⊤ := (hf m).eLpNorm_lt_top.ne
        have hle1 : ‖f m x‖ ≤ (eLpNorm (f m) ⊤ μ).toReal := by
          have h2 : ‖f m x‖ₑ ≤ eLpNorm (f m) ⊤ μ := by
            rw [eLpNorm_exponent_top (hf m).aestronglyMeasurable]; exact hx
          simpa using ENNReal.toReal_mono hfin h2
        exact hle1.trans (le_max_right 1 _)
      have hae_fg : f m =ᵐ[μ] fun x => (B : ℂ) * g x := by
        filter_upwards [hbd_ae] with x hx
        dsimp [g]
        rw [ite_eq_left_iff.mpr fun h => absurd hx h]
        have hBne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBpos.ne'
        field_simp [hBne]
      have hg_ae_smul : g =ᵐ[μ] fun x => ((B : ℂ)⁻¹) • f m x := by
        filter_upwards [hbd_ae] with x hx
        dsimp [g]
        rw [ite_eq_left_iff.mpr fun h => absurd hx h]
      have hg_tail : μ[g | CF.tail] =ᵐ[μ] 0 := by
        refine (condExp_congr_ae hg_ae_smul).trans ?_
        have hfl_int : Integrable (f m) μ := (hf m).integrable le_top
        let LB : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((B : ℂ)⁻¹)).restrictScalars ℝ)
        refine (LB.comp_condExp_comm (m := CF.tail) hfl_int).symm.trans ?_
        filter_upwards [hfl_tail] with x hx
        dsimp [Function.comp_apply, LB]
        rw [hx]
        simp
      exact ⟨B, g, hB1, hg_meas, hg_bdd, hae_fg, fun _ => ⟨hg_top, hg_tail⟩⟩
    · obtain ⟨B, g, hB1, hg_meas, hg_bdd, hae⟩ := exists_bdd_ae_eq_of_memLp_top (hf m)
      exact ⟨B, g, hB1, hg_meas, hg_bdd, hae, fun h => absurd h hm⟩
  choose B g _ hgm hgb hae hgl using hex
  have hgood_g := theorem_2_b_halfspace_reduction_bdd hHK hMST hr hk A T_gens P l φ hφ CF optA
    g hgm hgb (hgl l rfl).1 (hgl l rfl).2
  filter_upwards [twistedPolyProd_ae_eq_scale T P l optA f g (fun m => (B m : ℂ)) hae, hgood_g]
    with x hseq hgx
  exact goodPointwise_of_seq_const_mul T P l optA f g (∏ m : Fin k, (B m : ℂ)) x hseq hgx

/-- Sub-`σ`-algebra generated by `μ`-null `mX`-measurable sets. -/
def nullSigma {X : Type*} (mX : MeasurableSpace X) (μ : Measure X) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {s : Set X | MeasurableSet[mX] s ∧ μ s = 0}

lemma nullSigma_le {X : Type*} (mX : MeasurableSpace X) (μ : Measure X) :
    nullSigma mX μ ≤ mX :=
  MeasurableSpace.generateFrom_le fun _ hs => hs.1

lemma measurable_nullComplete_of_ae_eq {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} {A : MPAction G X μ} {φ : G →+ ℤ}
    (CF : CovariantFiltration A φ)
    {f₀ f₁ : X → ℂ} (hf₀ : Measurable f₀) (hf₁_mX : Measurable f₁)
    (hae : f₀ =ᵐ[μ] f₁) (hf₁_sub : Measurable[CF.tail] f₁) :
    Measurable[nullComplete μ CF.tail] f₀ := by
  intro B hB
  refine ⟨hf₀ hB, ?_⟩
  let S₁ : Set X := f₁ ⁻¹' B
  let S₂ : Set X := (f₀ ⁻¹' B) \ (f₁ ⁻¹' B)
  let S₃ : Set X := (f₁ ⁻¹' B) \ (f₀ ⁻¹' B)
  have hsup1 : CF.tail ≤ CF.tail ⊔ nullSigma mX μ := le_sup_left
  have hsup2 : nullSigma mX μ ≤ CF.tail ⊔ nullSigma mX μ := le_sup_right
  have hS₁ : MeasurableSet[CF.tail ⊔ nullSigma mX μ] S₁ :=
    hsup1 S₁ (hf₁_sub hB)
  have hdiff_null : μ {x : X | f₀ x ≠ f₁ x} = 0 := ae_iff.mp hae
  have hS₂_null : μ S₂ = 0 :=
    measure_mono_null (fun x hx => fun heq => hx.2 (by simpa [heq] using hx.1)) hdiff_null
  have hS₃_null : μ S₃ = 0 :=
    measure_mono_null (fun x hx => fun heq => hx.2 (by simpa [← heq] using hx.1)) hdiff_null
  have hS₂ : MeasurableSet[CF.tail ⊔ nullSigma mX μ] S₂ :=
    hsup2 S₂ (MeasurableSpace.measurableSet_generateFrom ⟨(hf₀ hB).diff (hf₁_mX hB), hS₂_null⟩)
  have hS₃ : MeasurableSet[CF.tail ⊔ nullSigma mX μ] S₃ :=
    hsup2 S₃ (MeasurableSpace.measurableSet_generateFrom ⟨(hf₁_mX hB).diff (hf₀ hB), hS₃_null⟩)
  have hset_eq : f₀ ⁻¹' B = (S₁ \ S₃) ∪ S₂ := by
    ext x
    dsimp [S₁, S₂, S₃]
    by_cases hx0 : x ∈ f₀ ⁻¹' B <;> by_cases hx1 : x ∈ f₁ ⁻¹' B <;> simp [hx0, hx1]
  rw [hset_eq]
  exact (hS₁.diff hS₃).union hS₂

private def approxSigma {X : Type*} [mX : MeasurableSpace X] (m : MeasurableSpace X)
    (μ : @Measure X mX) : MeasurableSpace X where
  MeasurableSet' s := ∃ t : Set X, MeasurableSet[m] t ∧ μ (symmDiff s t) = 0
  measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl s := fun ⟨t, ht, h0⟩ =>
    ⟨tᶜ, ht.compl, by
      have hcc : symmDiff sᶜ tᶜ = symmDiff s t := by
        ext x; simp only [symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      rwa [hcc]⟩
  measurableSet_iUnion f hf := by
    choose t ht h0 using hf
    refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, ?_⟩
    have hsub : symmDiff (⋃ i, f i) (⋃ i, t i) ⊆ ⋃ i, symmDiff (f i) (t i) := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨hi, fun hti => h2 (Set.mem_iUnion.mpr ⟨i, hti⟩)⟩⟩
      · rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hi, fun hfi => h2 (Set.mem_iUnion.mpr ⟨i, hfi⟩)⟩⟩
    exact measure_mono_null hsub (measure_iUnion_null h0)

private lemma condExp_eq_self_of_nullComplete_eq {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ mX) (hnc : @nullComplete X mX μ m = mX)
    {g : X → ℂ} (hg : Integrable g μ) :
    μ[g | m] =ᵐ[μ] g := by
  have hle_mS : m ⊔ MeasurableSpace.generateFrom {s : Set X | MeasurableSet[mX] s ∧ μ s = 0} ≤
      @approxSigma X mX m μ := by
    refine sup_le (fun s hs => ⟨s, hs, by simp⟩) ?_
    refine MeasurableSpace.generateFrom_le fun s hs => ⟨∅, MeasurableSet.empty, ?_⟩
    have hse : symmDiff s ∅ = s := by ext x; simp [symmDiff]
    rw [hse]
    exact hs.2
  have hmX_le_mS : mX ≤ @approxSigma X mX m μ :=
    hnc.symm.le.trans (inf_le_right.trans hle_mS)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (fun s _ _ => integrable_condExp.integrableOn) (fun s _ _ => hg.integrableOn) fun s hs _ => ?_
  obtain ⟨t, ht, hst⟩ := hmX_le_mS s hs
  have hae_set : (s : Set X) =ᵐ[μ] t :=
    MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null Set.subset_union_left hst, measure_mono_null Set.subset_union_right hst⟩
  rw [setIntegral_congr_set hae_set, setIntegral_condExp hm hg ht,
      ← setIntegral_congr_set hae_set]

lemma condExp_clampFn_tail_ae_eq {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : MPAction G X μ} {φ : G →+ ℤ} (CF : CovariantFiltration A φ)
    {g : X → ℂ} (hgm : Measurable g) (hgb : ∀ x, ‖g x‖ ≤ 1) :
    clampFn (μ[g | CF.tail]) =ᵐ[μ] μ[g | CF.tail] := by
  have htail_le : CF.tail ≤ mX := (iInf_le CF.F 0).trans (CF.le_ambient 0)
  let A_triv : MPAction ℤ X μ :=
    { act := fun _ x => x
      act_zero := fun _ => rfl
      act_add := fun _ _ _ => rfl
      mp := fun _ => MeasurePreserving.id μ }
  let CF_const : CovariantFiltration A_triv (0 : ℤ →+ ℤ) :=
    { F := fun _ => CF.tail
      le_ambient := fun _ => htail_le
      mono := fun _ _ _ => le_rfl
      covariant := fun _ _ => MeasurableSpace.comap_id }
  exact clampCond_F_ae_eq CF_const 0 hgm hgb

/-- Bounded measurable core of Theorem 2(c). -/
private lemma theorem_2_c_joint_tail_bdd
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
    (f : Fin k → X → ℂ) (hfm : ∀ m, Measurable (f m)) (hfb : ∀ m x, ‖f m x‖ ≤ 1)
    (hfl_joint : μ[f l | jointHalfSpaceTail μ A T_gens P l] =ᵐ[μ] 0) :
    let T := A.pullbackZr T_gens
    ∀ᵐ x ∂μ,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd T P l optA f x)) atTop (𝓝 0)) := by
  let _ := hPl
  let _ := hdiff
  let _ := ‹TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)›
  intro T
  change ∀ᵐ x ∂μ, GoodPointwise T P l optA f x
  have hJ_le : jointHalfSpaceTail μ A T_gens P l ≤ mX := inf_le_left
  haveI : Fact (jointHalfSpaceTail μ A T_gens P l ≤ mX) := ⟨hJ_le⟩
  let Idx :=
    { p : (φ : G →+ ℤ) × CovariantFiltration A φ //
      IsPolyTransverse P l (pullbackHom p.1 T_gens) ∧ nullComplete μ p.2.top = mX }
  let S_gen : Set (Lp ℂ 2 μ) :=
    { u : Lp ℂ 2 μ | ∃ (idx : Idx) (g : X → ℂ),
        Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
        μ[g | idx.1.2.tail] =ᵐ[μ] 0 ∧ (u : X → ℂ) =ᵐ[μ] g }
  -- Every element of (Submodule.span ℂ S_gen)ᗮ lies in lpMeas ℂ ℂ (jointHalfSpaceTail μ ...) 2 μ
  have horth_le_J : (Submodule.span ℂ S_gen)ᗮ ≤
      lpMeas ℂ ℂ (jointHalfSpaceTail μ A T_gens P l) 2 μ := by
    intro w hw
    have hw_each : ∀ idx : Idx, w ∈ lpMeas ℂ ℂ idx.1.2.tail 2 μ := by
      intro idx
      let CF := idx.1.2
      have htail_le : CF.tail ≤ mX := (iInf_le CF.F 0).trans (CF.le_ambient 0)
      haveI : Fact (CF.tail ≤ mX) := ⟨htail_le⟩
      let W_tail : Submodule ℂ (Lp ℂ 2 μ) := lpMeas ℂ ℂ CF.tail 2 μ
      let z : Lp ℂ 2 μ := w - W_tail.starProjection w
      have hz_orth : z ∈ W_tailᗮ := by
        dsimp only [z]
        rw [← Submodule.starProjection_orthogonal_val]
        exact Submodule.coe_mem _
      have hz_ae_meas : AEStronglyMeasurable (z : X → ℂ) μ := Lp.aestronglyMeasurable z
      let z_fn : X → ℂ := hz_ae_meas.mk (z : X → ℂ)
      have hz_fn_m : Measurable z_fn := hz_ae_meas.stronglyMeasurable_mk.measurable
      have hz_fn_ae : (z : X → ℂ) =ᵐ[μ] z_fn := hz_ae_meas.ae_eq_mk
      have htrunc_zero : ∀ R : ℕ, 1 ≤ R →
          ∀ᵐ x ∂μ, (if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) = 0 := by
        intro R hR
        have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
        let b₁ : X → ℂ := fun x =>
          ((R : ℂ)⁻¹) * (if ‖z_fn x‖ ≤ (R : ℝ) then z_fn x else 0)
        have hb₁_m : Measurable b₁ :=
          measurable_const.mul (Measurable.ite (hz_fn_m.norm measurableSet_Iic) hz_fn_m measurable_const)
        have hb₁_b : ∀ x, ‖b₁ x‖ ≤ 1 := by
          intro x
          dsimp [b₁]
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          split_ifs with hle
          · exact (inv_mul_le_iff₀ hR_pos).mpr (by linarith)
          · simp
        let c₁ : X → ℂ := clampFn (μ[b₁ | CF.tail])
        have hc₁_tail_m : Measurable[CF.tail] c₁ :=
          measurable_clampFn_of CF.tail
            (measurable_of_stronglyMeasurable_of CF.tail
              (stronglyMeasurable_condExp (m := CF.tail) (μ := μ) (f := b₁)))
        have hc₁_m : Measurable c₁ := hc₁_tail_m.mono htail_le le_rfl
        have hc₁_b : ∀ x, ‖c₁ x‖ ≤ 2 := norm_clampFn_le _
        have hc₁_ae : c₁ =ᵐ[μ] μ[b₁ | CF.tail] :=
          condExp_clampFn_tail_ae_eq CF hb₁_m hb₁_b
        let g₁ : X → ℂ := fun x => ((3 : ℂ)⁻¹) * (b₁ x - c₁ x)
        have hg₁_m : Measurable g₁ := measurable_const.mul (hb₁_m.sub hc₁_m)
        have hg₁_b : ∀ x, ‖g₁ x‖ ≤ 1 := by
          intro x
          dsimp [g₁]
          rw [norm_mul]
          have h3 : ‖((3 : ℂ)⁻¹)‖ = (3 : ℝ)⁻¹ := by norm_num
          have hsub : ‖b₁ x - c₁ x‖ ≤ 3 :=
            (norm_sub_le _ _).trans (by linarith [hb₁_b x, hc₁_b x])
          rw [h3]; linarith
        have hg₁_tail : μ[g₁ | CF.tail] =ᵐ[μ] 0 := by
          have hae_g : g₁ =ᵐ[μ] fun x => ((3 : ℂ)⁻¹) • (b₁ x - μ[b₁ | CF.tail] x) := by
            filter_upwards [hc₁_ae] with x hx
            dsimp [g₁]; rw [hx]
          refine (condExp_congr_ae hae_g).trans ?_
          have hb₁_int : Integrable b₁ μ :=
            Integrable.of_bound hb₁_m.aestronglyMeasurable 1 (Eventually.of_forall hb₁_b)
          have hsub_int : Integrable (fun x => b₁ x - μ[b₁ | CF.tail] x) μ :=
            hb₁_int.sub integrable_condExp
          let L3 : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((3 : ℂ)⁻¹)).restrictScalars ℝ)
          refine (L3.comp_condExp_comm (m := CF.tail) hsub_int).symm.trans ?_
          have hce_sub := condExp_sub hb₁_int (integrable_condExp (m := CF.tail) (f := b₁)) CF.tail
          have htower := condExp_condExp_of_le (μ := μ) (f := b₁) le_rfl htail_le
          filter_upwards [hce_sub, htower] with x hxs hxt
          dsimp [Function.comp_apply, L3]
          change ((3 : ℂ)⁻¹) * μ[b₁ - μ[b₁ | CF.tail] | CF.tail] x = 0
          rw [hxs]
          simp [Pi.sub_apply, hxt]
        have hg₁_lp : MemLp g₁ 2 μ :=
          (memLp_top_of_bound hg₁_m.aestronglyMeasurable 1 (Eventually.of_forall hg₁_b)).mono_exponent le_top
        have hb₁_lp : MemLp b₁ 2 μ :=
          (memLp_top_of_bound hb₁_m.aestronglyMeasurable 1 (Eventually.of_forall hb₁_b)).mono_exponent le_top
        have hc₁_lp : MemLp c₁ 2 μ :=
          (memLp_top_of_bound hc₁_m.aestronglyMeasurable 2 (Eventually.of_forall hc₁_b)).mono_exponent le_top
        let u₁ : Lp ℂ 2 μ := hg₁_lp.toLp g₁
        let ub₁ : Lp ℂ 2 μ := hb₁_lp.toLp b₁
        let uc₁ : Lp ℂ 2 μ := hc₁_lp.toLp c₁
        have hu₁_S : u₁ ∈ S_gen := ⟨idx, g₁, hg₁_m, hg₁_b, hg₁_tail, hg₁_lp.coeFn_toLp⟩
        have hu₁_H : u₁ ∈ Submodule.span ℂ S_gen := Submodule.subset_span hu₁_S
        have hu₁_orth_tail : u₁ ∈ W_tailᗮ := by
          rw [← Submodule.ker_orthogonalProjectionOnto, LinearMap.mem_ker]
          apply Subtype.ext
          rw [Lp.ext_iff]
          change (condExpL2 ℂ ℂ htail_le u₁ : X → ℂ) =ᵐ[μ] (0 : Lp ℂ 2 μ)
          refine (hg₁_lp.condExpL2_ae_eq_condExp htail_le).trans ?_
          exact hg₁_tail.trans (Lp.coeFn_zero ℂ 2 μ).symm
        have huc₁_tail : uc₁ ∈ W_tail := by
          rw [mem_lpMeas_iff_aestronglyMeasurable]
          exact (stronglyMeasurable_of_measurable_of CF.tail hc₁_tail_m).aestronglyMeasurable.congr
            hc₁_lp.coeFn_toLp.symm
        have hinner_u₁_w : inner ℂ u₁ w = 0 := hw u₁ hu₁_H
        have hinner_u₁_pw : inner ℂ u₁ (W_tail.starProjection w) = 0 := by
          have h0 := hu₁_orth_tail (W_tail.starProjection w) (Submodule.coe_mem _)
          simpa using congr_arg (starRingEnd ℂ) h0
        have hinner_u₁_z : inner ℂ u₁ z = 0 := by
          dsimp [z]
          rw [inner_sub_right, hinner_u₁_w, hinner_u₁_pw, sub_zero]
        have hu₁_decomp : u₁ = ((3 : ℂ)⁻¹) • (ub₁ - uc₁) := by
          rw [Lp.ext_iff]
          filter_upwards [hg₁_lp.coeFn_toLp, Lp.coeFn_smul ((3 : ℂ)⁻¹) (ub₁ - uc₁),
            Lp.coeFn_sub ub₁ uc₁, hb₁_lp.coeFn_toLp, hc₁_lp.coeFn_toLp]
            with x hx1 hx2 hx3 hx4 hx5
          rw [hx1, hx2, Pi.smul_apply, hx3, Pi.sub_apply, hx4, hx5]
          rfl
        have hinner_uc₁_z : inner ℂ uc₁ z = 0 := hz_orth uc₁ huc₁_tail
        have hinner_ub₁_z : inner ℂ ub₁ z = 0 := by
          rw [hu₁_decomp, inner_smul_left, inner_sub_left, hinner_uc₁_z, sub_zero] at hinner_u₁_z
          have h3ne : starRingEnd ℂ ((3 : ℂ)⁻¹) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp hinner_u₁_z).resolve_left h3ne
        have hint_re :
            ((R : ℝ)⁻¹) * ∫ x, (if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) ∂μ = 0 := by
          have hre0 : Complex.reCLM (inner ℂ ub₁ z) = 0 := by rw [hinner_ub₁_z]; simp
          rw [L2.inner_def, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner ub₁ z)] at hre0
          have hae_int : (fun x => Complex.reCLM (inner ℂ ((ub₁ : X → ℂ) x) ((z : X → ℂ) x))) =ᵐ[μ]
              fun x => ((R : ℝ)⁻¹) * (if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) := by
            filter_upwards [hb₁_lp.coeFn_toLp, hz_fn_ae] with x hxb hxz
            rw [hxb, hxz]
            dsimp [b₁]
            split_ifs with hle
            · have h1 : inner ℂ (((R : ℂ)⁻¹) * z_fn x) (z_fn x) =
                  ((R : ℂ)⁻¹) * inner ℂ (z_fn x) (z_fn x) := by
                rw [← smul_eq_mul, inner_smul_left]
                simp
              change (inner ℂ (((R : ℂ)⁻¹) * z_fn x) (z_fn x)).re = _
              rw [h1]
              have hself := inner_self_eq_norm_sq (𝕜 := ℂ) (z_fn x)
              have hcast : (((R : ℂ)⁻¹) * inner ℂ (z_fn x) (z_fn x)).re =
                  ((R : ℝ)⁻¹) * (inner ℂ (z_fn x) (z_fn x)).re := by
                have hR_c : ((R : ℂ)⁻¹) = (((R : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
                rw [hR_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [hcast]
              congr 1
            · simp
          rw [← integral_const_mul, ← integral_congr_ae hae_int]
          exact hre0
        have hint0 : ∫ x, (if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) ∂μ = 0 :=
          (mul_eq_zero.mp hint_re).resolve_left (inv_ne_zero hR_pos.ne')
        have hfn_int : Integrable (fun x => if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) μ := by
          have hm_fn : Measurable (fun x => if ‖z_fn x‖ ≤ (R : ℝ) then ‖z_fn x‖ ^ 2 else 0) :=
            Measurable.ite (hz_fn_m.norm measurableSet_Iic) ((hz_fn_m.norm).pow_const 2)
              measurable_const
          refine Integrable.of_bound hm_fn.aestronglyMeasurable ((R : ℝ) ^ 2)
            (Eventually.of_forall fun x => ?_)
          split_ifs with hle
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          · simp
        exact (integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun x => by split_ifs <;> positivity) hfn_int).mp hint0
      have hz_zero_ae : (z : X → ℂ) =ᵐ[μ] 0 := by
        filter_upwards [hz_fn_ae, ae_all_iff.mpr fun R : ℕ => htrunc_zero (R + 1) (by omega)]
          with x hxz hxR
        rw [hxz]
        let R₀ : ℕ := Nat.floor ‖z_fn x‖
        have hle : ‖z_fn x‖ ≤ ((R₀ + 1 : ℕ) : ℝ) := by
          push_cast
          exact (Nat.lt_floor_add_one ‖z_fn x‖).le
        have hsq0 := hxR R₀
        rw [ite_eq_left_iff.mpr fun h => absurd hle h] at hsq0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hz_eq0 : z = 0 := by
        rw [Lp.ext_iff]
        exact hz_zero_ae.trans (Lp.coeFn_zero ℂ 2 μ).symm
      have hw_eq : w = W_tail.starProjection w := sub_eq_zero.mp hz_eq0
      rw [hw_eq]
      exact Submodule.coe_mem _
    -- Use a single fixed mX-measurable representative of w across all (φ, CF)
    have hw_ae_meas : AEStronglyMeasurable (w : X → ℂ) μ := Lp.aestronglyMeasurable w
    let f₀ : X → ℂ := hw_ae_meas.mk (w : X → ℂ)
    have hf₀_m : Measurable f₀ := hw_ae_meas.stronglyMeasurable_mk.measurable
    have hf₀_ae : (w : X → ℂ) =ᵐ[μ] f₀ := hw_ae_meas.ae_eq_mk
    have hf₀_J : Measurable[jointHalfSpaceTail μ A T_gens P l] f₀ := by
      intro B hB
      refine ⟨hf₀_m hB, ?_⟩
      change MeasurableSet[⨅ (φ : G →+ ℤ)
        (_ : IsPolyTransverse P l (pullbackHom φ T_gens))
        (CF : CovariantFiltration A φ) (_ : nullComplete μ CF.top = mX),
        nullComplete μ CF.tail] (f₀ ⁻¹' B)
      rw [MeasurableSpace.measurableSet_iInf]
      intro φ
      rw [MeasurableSpace.measurableSet_iInf]
      intro hφ_tr
      rw [MeasurableSpace.measurableSet_iInf]
      intro CF
      rw [MeasurableSpace.measurableSet_iInf]
      intro htop
      let idx : Idx := ⟨⟨φ, CF⟩, hφ_tr, htop⟩
      have hw_tail : AEStronglyMeasurable[CF.tail] (w : X → ℂ) μ :=
        mem_lpMeas_iff_aestronglyMeasurable.mp (hw_each idx)
      let f_CF : X → ℂ := hw_tail.mk (w : X → ℂ)
      have hf_CF_tail : Measurable[CF.tail] f_CF :=
        measurable_of_stronglyMeasurable_of CF.tail hw_tail.stronglyMeasurable_mk
      have htail_le : CF.tail ≤ mX := (iInf_le CF.F 0).trans (CF.le_ambient 0)
      have hf_CF_mX : Measurable f_CF := hf_CF_tail.mono htail_le le_rfl
      have hf₀_eq_CF : f₀ =ᵐ[μ] f_CF := hf₀_ae.symm.trans hw_tail.ae_eq_mk
      exact measurable_nullComplete_of_ae_eq CF hf₀_m hf_CF_mX hf₀_eq_CF hf_CF_tail hB
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact (stronglyMeasurable_of_measurable_of
      (jointHalfSpaceTail μ A T_gens P l) hf₀_J).aestronglyMeasurable.congr
      hf₀_ae.symm
  -- Approximate f l in L^2 within 2^{-j} by finite linear combinations from S_gen
  have hfl_lp : MemLp (f l) 2 μ :=
    (memLp_top_of_bound (hfm l).aestronglyMeasurable 1 (Eventually.of_forall (hfb l))).mono_exponent le_top
  let v_fl : Lp ℂ 2 μ := hfl_lp.toLp (f l)
  have hv_orth_J : v_fl ∈ (lpMeas ℂ ℂ (jointHalfSpaceTail μ A T_gens P l) 2 μ)ᗮ := by
    rw [← Submodule.ker_orthogonalProjectionOnto, LinearMap.mem_ker]
    apply Subtype.ext
    rw [Lp.ext_iff]
    change (condExpL2 ℂ ℂ hJ_le v_fl : X → ℂ) =ᵐ[μ] (0 : Lp ℂ 2 μ)
    refine (hfl_lp.condExpL2_ae_eq_condExp hJ_le).trans ?_
    exact hfl_joint.trans (Lp.coeFn_zero ℂ 2 μ).symm
  have hv_in_H : v_fl ∈ (Submodule.span ℂ S_gen).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le horth_le_J hv_orth_J
  have hex_approx : ∀ j : ℕ, ∃ p_fn : X → ℂ,
      Measurable p_fn ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖p_fn x‖ ≤ B) ∧
      Real.sqrt (∫ x, ‖f l x - p_fn x‖ ^ 2 ∂μ) ≤ ((2 : ℝ)⁻¹) ^ j ∧
      (∀ᵐ x ∂μ, GoodPointwise T P l optA (Function.update f l p_fn) x) := by
    intro j
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ j := by positivity
    have hmem_cl : v_fl ∈ closure (Submodule.span ℂ S_gen : Set (Lp ℂ 2 μ)) := hv_in_H
    obtain ⟨P_j, hPj_span, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (((2 : ℝ)⁻¹) ^ j) hpos
    obtain ⟨n_j, c_j, g_sub, rfl⟩ := Submodule.mem_span_set'.mp hPj_span
    choose idx_i g_i hg_im hg_ib hg_itail hg_iae using fun i : Fin n_j => (g_sub i).2
    let p_fn : X → ℂ := fun x => ∑ i : Fin n_j, c_j i * g_i i x
    have hp_m : Measurable p_fn :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (hg_im i)
    have hp_b : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖p_fn x‖ ≤ B := by
      refine ⟨∑ i : Fin n_j, ‖c_j i‖, Finset.sum_nonneg fun i _ => norm_nonneg _, fun x => ?_⟩
      dsimp [p_fn]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg_ib i x)
    have hp_ae : ((∑ i : Fin n_j, c_j i • ((g_sub i : S_gen) : Lp ℂ 2 μ) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        p_fn := by
      have hsum_fn := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n_j))
        (fun i => c_j i • ((g_sub i : S_gen) : Lp ℂ 2 μ))
      have hall_smul : ∀ᵐ x ∂μ, ∀ i : Fin n_j,
          ((c_j i • ((g_sub i : S_gen) : Lp ℂ 2 μ) : Lp ℂ 2 μ) : X → ℂ) x =
            c_j i * g_i i x := by
        rw [ae_all_iff]
        intro i
        filter_upwards [Lp.coeFn_smul (c_j i) ((g_sub i : S_gen) : Lp ℂ 2 μ), hg_iae i]
          with x hx1 hx2
        rw [hx1, Pi.smul_apply, hx2, smul_eq_mul]
      filter_upwards [hsum_fn, hall_smul] with x hxs hxi
      rw [hxs, Finset.sum_apply]
      dsimp [p_fn]
      refine Finset.sum_congr rfl fun i _ => hxi i
    have hL2_le : Real.sqrt (∫ x, ‖f l x - p_fn x‖ ^ 2 ∂μ) ≤ ((2 : ℝ)⁻¹) ^ j := by
      let P_Lp : Lp ℂ 2 μ := ∑ i : Fin n_j, c_j i • ((g_sub i : S_gen) : Lp ℂ 2 μ)
      have hint_eq : ∫ x, ‖f l x - p_fn x‖ ^ 2 ∂μ =
          ∫ x, ‖((v_fl - P_Lp : Lp ℂ 2 μ) : X → ℂ) x‖ ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub v_fl P_Lp, hfl_lp.coeFn_toLp, hp_ae] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
      rw [hint_eq, L2_integral_norm_sq_eq, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm]
      exact hdist.le
    have hp_good : ∀ᵐ x ∂μ, GoodPointwise T P l optA (Function.update f l p_fn) x := by
      have hi_good : ∀ i : Fin n_j,
          ∀ᵐ x ∂μ, GoodPointwise T P l optA
            (Function.update f l (fun y => c_j i * g_i i y)) x := by
        intro i
        let φ_i := (idx_i i).1.1
        let CF_i := (idx_i i).1.2
        have hφ_i : IsPolyTransverse P l (pullbackHom φ_i T_gens) := (idx_i i).2.1
        have htop_i : nullComplete μ CF_i.top = mX := (idx_i i).2.2
        have htop_le_i : CF_i.top ≤ mX := iSup_le CF_i.le_ambient
        have hgi_int : Integrable (g_i i) μ :=
          Integrable.of_bound (hg_im i).aestronglyMeasurable 1 (Eventually.of_forall (hg_ib i))
        have hce_top : μ[g_i i | CF_i.top] =ᵐ[μ] g_i i :=
          condExp_eq_self_of_nullComplete_eq htop_le_i htop_i hgi_int
        let g_i' : X → ℂ := fun x => ((2 : ℂ)⁻¹) * clampFn (μ[g_i i | CF_i.top]) x
        have hgi'_top : Measurable[CF_i.top] g_i' :=
          measurable_const_mul_of CF_i.top ((2 : ℂ)⁻¹)
            (measurable_clampFn_of CF_i.top
              (measurable_of_stronglyMeasurable_of CF_i.top
                (stronglyMeasurable_condExp (m := CF_i.top) (μ := μ) (f := g_i i))))
        have hgi'_m : Measurable g_i' := hgi'_top.mono htop_le_i le_rfl
        have hgi'_b : ∀ x, ‖g_i' x‖ ≤ 1 := by
          intro x
          dsimp [g_i']
          rw [norm_mul]
          have h2 : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
          rw [h2]
          linarith [norm_clampFn_le (μ[g_i i | CF_i.top]) x]
        have hgi_eq_2gi' : g_i i =ᵐ[μ] fun x => (2 : ℂ) * g_i' x := by
          filter_upwards [hce_top] with x hx
          dsimp [g_i', clampFn]
          rw [hx]
          have hle2 : ‖g_i i x‖ ≤ 2 := (hg_ib i x).trans (by norm_num)
          rw [ite_eq_left_iff.mpr fun h => absurd hle2 h]
          ring
        have hgi'_ae : g_i' =ᵐ[μ] fun x => ((2 : ℂ)⁻¹) • g_i i x := by
          filter_upwards [hgi_eq_2gi'] with x hx
          rw [hx, smul_eq_mul]
          ring
        have hgi'_tail : μ[g_i' | CF_i.tail] =ᵐ[μ] 0 := by
          refine (condExp_congr_ae hgi'_ae).trans ?_
          let L2 : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((2 : ℂ)⁻¹)).restrictScalars ℝ)
          refine (L2.comp_condExp_comm (m := CF_i.tail) hgi_int).symm.trans ?_
          filter_upwards [hg_itail i] with x hx
          dsimp [Function.comp_apply, L2]
          rw [hx]; simp
        let f_i := Function.update f l g_i'
        have hf_im : ∀ m, Measurable (f_i m) := by
          intro m; by_cases hm : m = l
          · subst hm; simpa [f_i] using hgi'_m
          · simpa [f_i, hm] using hfm m
        have hf_ib : ∀ m x, ‖f_i m x‖ ≤ 1 := by
          intro m x; by_cases hm : m = l
          · subst hm; simpa [f_i] using hgi'_b x
          · simpa [f_i, hm] using hfb m x
        have hf_itop : Measurable[CF_i.top] (f_i l) := by
          simpa [f_i] using hgi'_top
        have hf_itail : μ[f_i l | CF_i.tail] =ᵐ[μ] 0 := by
          simpa [f_i] using hgi'_tail
        have hscale_i : ∀ᵐ x ∂μ,
            twistedPolyProd T P l optA (Function.update f l (fun y => c_j i * g_i i y)) x =
              fun n => (2 * c_j i) * twistedPolyProd T P l optA f_i x n := by
          have hall_n : ∀ᵐ x ∂μ, ∀ n : ℤ,
              g_i i (T.act (evalPolyVec (P l) n) x) =
                (2 : ℂ) * g_i' (T.act (evalPolyVec (P l) n) x) := by
            rw [ae_all_iff]; intro n
            exact (T.mp (evalPolyVec (P l) n)).quasiMeasurePreserving.ae_eq_comp hgi_eq_2gi'
          filter_upwards [hall_n] with x hx
          ext n
          have h1 := twistedPolyProd_update_const_mul T P l optA f (2 * c_j i) g_i' x n
          have h2 : twistedPolyProd T P l optA (Function.update f l (fun y => c_j i * g_i i y)) x n =
              twistedPolyProd T P l optA (Function.update f l (fun y => (2 * c_j i) * g_i' y)) x n := by
            have hpp : polyProd T.act P (Function.update f l (fun y => c_j i * g_i i y)) x n =
                polyProd T.act P (Function.update f l (fun y => (2 * c_j i) * g_i' y)) x n := by
              unfold polyProd
              refine Finset.prod_congr rfl fun m _ => ?_
              by_cases hm : m = l
              · subst hm
                simp only [Function.update_self]
                rw [hx n]; ring
              · simp only [Function.update_of_ne hm]
            cases optA with
            | none => exact hpp
            | some C => simp only [twistedPolyProd, hpp]
          rw [h2, h1]
        filter_upwards [theorem_2_b_halfspace_reduction_bdd hHK hMST hr hk A T_gens P l
          φ_i hφ_i CF_i optA f_i hf_im hf_ib hf_itop hf_itail, hscale_i] with x hx hseq
        exact goodPointwise_of_seq_const_mul T P l optA _ f_i (2 * c_j i) x hseq hx
      filter_upwards [ae_all_iff.mpr hi_good] with x hx
      exact goodPointwise_finset_sum T P l optA f Finset.univ
        (fun i y => c_j i * g_i i y) x fun i _ => hx i
    exact ⟨p_fn, hp_m, hp_b, hL2_le, hp_good⟩
  choose p_seq hpm hpb hL2 hgood using hex_approx
  exact goodPointwise_of_L2_approx hMST hr T P l optA f hfm hfb p_seq hpm hpb hL2 hgood

/-- Theorem 2(c): Joint polynomial half-space tail factor `Π_{half, l, P}(X)` (modulo `μ`-null sets)
under separability of `L^2(X, μ)`. -/
theorem theorem_2_c_joint_tail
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
  intro T
  choose B g hB1 hgm hgb hae using fun m => exists_bdd_ae_eq_of_memLp_top (hf m)
  have hgl_ae : g l =ᵐ[μ] fun x => ((B l : ℂ)⁻¹) • f l x := by
    have hBne : (B l : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hB1 l)).ne'
    filter_upwards [hae l] with x hx
    rw [hx, smul_eq_mul]
    field_simp [hBne]
  have hgl_joint : μ[g l | jointHalfSpaceTail μ A T_gens P l] =ᵐ[μ] 0 := by
    refine (condExp_congr_ae hgl_ae).trans ?_
    have hfl_int : Integrable (f l) μ := (hf l).integrable le_top
    let LB : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((B l : ℂ)⁻¹)).restrictScalars ℝ)
    refine (LB.comp_condExp_comm (m := jointHalfSpaceTail μ A T_gens P l) hfl_int).symm.trans ?_
    filter_upwards [hfl_joint] with x hx
    dsimp [Function.comp_apply, LB]
    rw [hx]; simp
  have hgood_g := theorem_2_c_joint_tail_bdd hHK hMST hr hk A T_gens P l hPl hdiff optA
    g hgm hgb hgl_joint
  filter_upwards [twistedPolyProd_ae_eq_scale T P l optA f g (fun m => (B m : ℂ)) hae, hgood_g]
    with x hseq hgx
  exact goodPointwise_of_seq_const_mul T P l optA f g (∏ m : Fin k, (B m : ℂ)) x hseq hgx

end PolyGowersPET
