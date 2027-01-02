-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.EdgeCover

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical RealInnerProductSpace

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

/-!
# Theorem 5(b)–(c) (Gaussian actions): Logarithmic and polynomial spectral decay,
and mixed atomic-plus-decaying Gaussian `ℤ^r`-actions
-/

/-- Product `ℤ^r`-action on `Z × X_dec`. -/
def prodZrAction {r : ℕ} {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μZ : Measure Z} {μX : Measure X} [SFinite μZ] [SFinite μX]
    (TZ : ZrAction r Z μZ) (TX : ZrAction r X μX) :
    ZrAction r (Z × X) (μZ.prod μX) where
  act v p := (TZ.act v p.1, TX.act v p.2)
  act_zero p := by simp [TZ.act_zero, TX.act_zero]
  act_add v w p := by simp [TZ.act_add, TX.act_add]
  mp v := (TZ.mp v).prod (TX.mp v)

/-! ### Section 1: Centered Gaussian exponential family, covariance bounds, and `L^2`-density -/

section GaussianExponentialHelpers

def gaussLinComb {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (ω : Xdec) : ℝ :=
  ∑ p ∈ F₀, t p * Gdec.X p ω

lemma measurable_gaussLinComb {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    Measurable (gaussLinComb Gdec F₀ t) :=
  Finset.measurable_sum F₀ fun p _ => measurable_const.mul (Gdec.measurable_X p)

lemma hasGaussianLaw_gaussLinComb {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    HasGaussianLaw (gaussLinComb Gdec F₀ t) μdec := by
  have hsmul : IsGaussianProcess (fun p ω => t p * Gdec.X p ω) μdec :=
    Gdec.isGaussian.smul t
  exact hsmul.hasGaussianLaw_fun_sum (I := F₀)

lemma integral_gaussLinComb_eq_zero {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    ∫ ω, gaussLinComb Gdec F₀ t ω ∂μdec = 0 := by
  unfold gaussLinComb
  rw [integral_finsetSum F₀ fun p _ =>
    ((Gdec.isGaussian.hasGaussianLaw_eval p).integrable).const_mul (t p)]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [integral_const_mul, Gdec.centered p, mul_zero]

private def gaussCharConst {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t ω : ℂ)) ∂μdec

private lemma gaussCharConst_eq_real_exp {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    gaussCharConst Gdec F₀ t =
      ((Real.exp (-(∫ ω, (gaussLinComb Gdec F₀ t ω) ^ 2 ∂μdec) / 2) : ℝ) : ℂ) := by
  let W := gaussLinComb Gdec F₀ t
  have hWG : HasGaussianLaw W μdec := hasGaussianLaw_gaussLinComb Gdec F₀ t
  have hcf := hWG.charFun_map_eq (1 : ℝ)
  have hlhs : charFun (μdec.map W) (1 : ℝ) = gaussCharConst Gdec F₀ t := by
    rw [charFun_apply_real, integral_map hWG.aemeasurable (by fun_prop)]
    unfold gaussCharConst
    congr 1; ext ω; simp [W, mul_comm]
  have hinner : (fun ω => inner ℝ (1 : ℝ) (W ω)) = W := by ext ω; simp
  have hmean : ∫ ω, W ω ∂μdec = 0 := integral_gaussLinComb_eq_zero Gdec F₀ t
  have hvar : variance W μdec = ∫ ω, (W ω) ^ 2 ∂μdec := by
    rw [variance_eq_integral hWG.aemeasurable]
    simp [hmean]
  rw [hlhs, hinner, hmean, hvar] at hcf
  rw [hcf, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private lemma conj_gaussCharConst {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    starRingEnd ℂ (gaussCharConst Gdec F₀ t) = gaussCharConst Gdec F₀ t := by
  rw [gaussCharConst_eq_real_exp, Complex.conj_ofReal]

private lemma norm_gaussCharConst_le_one {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    ‖gaussCharConst Gdec F₀ t‖ ≤ 1 := by
  rw [gaussCharConst_eq_real_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_one_iff.mpr ?_
  have hnn : 0 ≤ ∫ ω, (gaussLinComb Gdec F₀ t ω) ^ 2 ∂μdec :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

private def gaussCenteredExp {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (ω : Xdec) : ℂ :=
  (1 / 2 : ℂ) *
    (Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t ω : ℂ)) - gaussCharConst Gdec F₀ t)

private lemma measurable_gaussCenteredExp {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    Measurable (gaussCenteredExp Gdec F₀ t) :=
  measurable_const.mul
    ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_gaussLinComb Gdec F₀ t)))).sub
      measurable_const)

private lemma norm_gaussCenteredExp_le_one {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (ω : Xdec) :
    ‖gaussCenteredExp Gdec F₀ t ω‖ ≤ 1 := by
  unfold gaussCenteredExp
  rw [norm_mul]
  have h1 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have h2 : ‖Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t ω : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h3 := norm_gaussCharConst_le_one Gdec F₀ t
  have hsub := norm_sub_le (Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t ω : ℂ)))
    (gaussCharConst Gdec F₀ t)
  rw [h1]
  linarith

private lemma integral_gaussCenteredExp_eq_zero {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) :
    ∫ ω, gaussCenteredExp Gdec F₀ t ω ∂μdec = 0 := by
  unfold gaussCenteredExp
  have hint : Integrable (fun ω => Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t ω : ℂ))) μdec :=
    Integrable.of_bound
      ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_gaussLinComb Gdec F₀ t)))).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  rw [integral_const_mul, integral_sub hint (integrable_const _)]
  change (1 / 2 : ℂ) * (gaussCharConst Gdec F₀ t - ∫ _, gaussCharConst Gdec F₀ t ∂μdec) = 0
  simp

private def gaussProdFamily {r : ℕ} {Z Xdec : Type*} [MeasurableSpace Z] [MeasurableSpace Xdec]
    {μdec : Measure Xdec} {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec) : Set (Z × Xdec → ℂ) :=
  { g | ∃ (a : Z → ℂ) (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
      Measurable a ∧ (∀ z, ‖a z‖ ≤ 1) ∧
      g = fun p => a p.1 * gaussCenteredExp Gdec F₀ t p.2 }

private lemma conjPow_mul_local (m : ℕ) (z w : ℂ) :
    conjPow m (z * w) = conjPow m z * conjPow m w := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_prod_local {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℂ) :
    conjPow m (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow m (f i) := by
  unfold conjPow; split_ifs <;> simp

private lemma conjPow_conjPow_local (m n : ℕ) (z : ℂ) :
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

private lemma norm_conjPow_local (m : ℕ) (z : ℂ) : ‖conjPow m z‖ = ‖z‖ := by
  unfold conjPow; split_ifs <;> simp

private lemma measurable_conjPow_local (m : ℕ) : Measurable (conjPow m) := by
  unfold conjPow
  split_ifs
  · exact measurable_id
  · exact Complex.continuous_conj.measurable

private lemma conjPow_gaussCenteredExp {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ) (m : ℕ) (ω : Xdec) :
    conjPow m (gaussCenteredExp Gdec F₀ t ω) =
      (1 / 2 : ℂ) *
        (Complex.exp (Complex.I * (((-1 : ℝ) ^ m * gaussLinComb Gdec F₀ t ω : ℝ) : ℂ)) -
          gaussCharConst Gdec F₀ t) := by
  unfold conjPow gaussCenteredExp
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : Even m := Nat.even_iff.mpr hm
    simp [hm, hev.neg_one_pow]
  · have hodd : Odd m := Nat.odd_iff.mpr hm
    have hnot : ¬ (m % 2 = 0) := by omega
    simp only [hnot, ↓reduceIte, map_mul, map_sub, conj_gaussCharConst]
    have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := Complex.ext (by simp) (by simp)
    rw [hhalf, ← Complex.exp_conj]
    congr 3
    simp only [hodd.neg_one_pow, neg_one_mul, Complex.ofReal_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring

private lemma vecInfNorm_neg {r : ℕ} (w : Fin r → ℤ) : vecInfNorm (-w) = vecInfNorm w := by
  unfold vecInfNorm
  refine Finset.sup_congr rfl fun c _ => ?_
  simp

private lemma vecInfNorm_add_le {r : ℕ} (u w : Fin r → ℤ) :
    vecInfNorm (u + w) ≤ vecInfNorm u + vecInfNorm w := by
  unfold vecInfNorm
  refine Finset.sup_le fun c _ => ?_
  have h1 : (u c).natAbs ≤ Finset.univ.sup (fun d => (u d).natAbs) :=
    Finset.le_sup (f := fun d => (u d).natAbs) (Finset.mem_univ c)
  have h2 : (w c).natAbs ≤ Finset.univ.sup (fun d => (w d).natAbs) :=
    Finset.le_sup (f := fun d => (w d).natAbs) (Finset.mem_univ c)
  have h3 : ((u + w) c).natAbs ≤ (u c).natAbs + (w c).natAbs := Int.natAbs_add_le _ _
  omega

private lemma vecInfNorm_shift_ge {r : ℕ} (d p q : Fin r → ℤ) (R₀ : ℕ)
    (hp : vecInfNorm p ≤ R₀) (hq : vecInfNorm q ≤ R₀) :
    vecInfNorm d - 2 * R₀ ≤ vecInfNorm (d + (p - q)) := by
  have h1 : vecInfNorm d ≤ vecInfNorm (d + (p - q)) + vecInfNorm (q - p) := by
    have heq : d = (d + (p - q)) + (q - p) := by abel
    conv_lhs => rw [heq]
    exact vecInfNorm_add_le _ _
  have h2 : vecInfNorm (q - p) ≤ 2 * R₀ := by
    have heq : q - p = q + (-p) := sub_eq_add_neg q p
    rw [heq]
    have := vecInfNorm_add_le q (-p)
    rw [vecInfNorm_neg] at this
    omega
  omega

/-- Shifted signed Gaussian linear combinations `(v : F) ↦ (-1)^{ε_v} Y(T^v ω)` form a centered
Gaussian process with constant characteristic value `c_Y` and off-diagonal covariance controlled by
`torusFourier σdec`. -/
private lemma shifted_gaussLinComb_process_and_cov
    {r : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (F : Finset (Fin r → ℤ)) (ε_v : (Fin r → ℤ) → ℕ) :
    let Y : F → Xdec → ℝ := fun v ω =>
      (-1 : ℝ) ^ (ε_v v.1) * gaussLinComb Gdec F₀ t (Gdec.T.act v.1 ω)
    IsGaussianProcess Y μdec ∧
    (∀ v : F, Measurable (Y v)) ∧
    (∀ v : F, ∫ ω, Y v ω ∂μdec = 0) ∧
    (∀ v : F, ∫ ω, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μdec = gaussCharConst Gdec F₀ t) ∧
    (∀ u w : F,
      |∫ ω, Y u ω * Y w ω ∂μdec| ≤
        ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖) := by
  intro Y
  have hY_eq : ∀ (v : F) (ω : Xdec),
      Y v ω = ∑ p ∈ F₀, ((-1 : ℝ) ^ (ε_v v.1) * t p) * Gdec.X (p + v.1) ω := by
    intro v ω
    dsimp [Y, gaussLinComb]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Gdec.stationary v.1 p ω]
    ring
  have hGP : IsGaussianProcess Y μdec := by
    refine Gdec.isGaussian.of_isGaussianProcess fun v => ?_
    let Iv : Finset (Fin r → ℤ) := F₀.image (fun p => p + v.1)
    let Lv : (Iv → ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun x =>
          ∑ p ∈ F₀.attach,
            ((-1 : ℝ) ^ (ε_v v.1) * t p.1) * x ⟨p.1 + v.1, Finset.mem_image_of_mem _ p.2⟩
        map_add' := fun x y => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring }
      (∑ p ∈ F₀.attach, |t p.1|)
      (fun x => by
        rw [Real.norm_eq_abs, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_mul, show |(-1 : ℝ) ^ (ε_v v.1)| = 1 by simp, one_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) (abs_nonneg _))
    refine ⟨Iv, Lv, fun ω => ?_⟩
    rw [hY_eq v ω]
    dsimp only [Lv]
    rw [LinearMap.mkContinuous_apply]
    exact (Finset.sum_attach F₀
      (fun p => ((-1 : ℝ) ^ (ε_v v.1) * t p) * Gdec.X (p + v.1) ω)).symm
  have hYm : ∀ v : F, Measurable (Y v) := fun v =>
    measurable_const.mul ((measurable_gaussLinComb Gdec F₀ t).comp (Gdec.T.mp v.1).measurable)
  have hY0 : ∀ v : F, ∫ ω, Y v ω ∂μdec = 0 := by
    intro v
    dsimp [Y]
    rw [integral_const_mul]
    have hmeas : AEStronglyMeasurable (gaussLinComb Gdec F₀ t) μdec :=
      (measurable_gaussLinComb Gdec F₀ t).aestronglyMeasurable
    have hcomp : ∫ ω, gaussLinComb Gdec F₀ t (Gdec.T.act v.1 ω) ∂μdec =
        ∫ ω, gaussLinComb Gdec F₀ t ω ∂μdec := by
      have hmap := integral_map (Gdec.T.mp v.1).measurable.aemeasurable
        (f := gaussLinComb Gdec F₀ t)
        (by rw [(Gdec.T.mp v.1).map_eq]; exact hmeas)
      rw [(Gdec.T.mp v.1).map_eq] at hmap
      exact hmap.symm
    rw [hcomp, integral_gaussLinComb_eq_zero, mul_zero]
  have hYcf : ∀ v : F,
      ∫ ω, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μdec = gaussCharConst Gdec F₀ t := by
    intro v
    have hvG : HasGaussianLaw (Y v) μdec := hGP.hasGaussianLaw_eval v
    have hcf := hvG.charFun_map_eq (1 : ℝ)
    have hlhs : charFun (μdec.map (Y v)) (1 : ℝ) =
        ∫ ω, Complex.exp (Complex.I * (Y v ω : ℂ)) ∂μdec := by
      rw [charFun_apply_real, integral_map hvG.aemeasurable (by fun_prop)]
      congr 1; ext ω; simp [mul_comm]
    have hinner : (fun ω => inner ℝ (1 : ℝ) (Y v ω)) = Y v := by ext ω; simp
    have hvar : variance (Y v) μdec = ∫ ω, (gaussLinComb Gdec F₀ t ω) ^ 2 ∂μdec := by
      rw [variance_eq_integral hvG.aemeasurable]
      simp only [hY0 v, sub_zero]
      have hsq_eq : ∀ ω, (Y v ω) ^ 2 = (gaussLinComb Gdec F₀ t (Gdec.T.act v.1 ω)) ^ 2 := by
        intro ω
        dsimp [Y]
        rw [mul_pow, ← pow_mul, mul_comm (ε_v v.1) 2, pow_mul]
        norm_num
      simp_rw [hsq_eq]
      have hm2 : Measurable (fun ω => (gaussLinComb Gdec F₀ t ω) ^ 2) :=
        (measurable_gaussLinComb Gdec F₀ t).pow_const 2
      have hmap := integral_map (Gdec.T.mp v.1).measurable.aemeasurable
        (f := fun ω => (gaussLinComb Gdec F₀ t ω) ^ 2)
        (by rw [(Gdec.T.mp v.1).map_eq]; exact hm2.aestronglyMeasurable)
      rw [(Gdec.T.mp v.1).map_eq] at hmap
      exact hmap.symm
    rw [hlhs, hinner, hY0 v, hvar] at hcf
    rw [hcf, gaussCharConst_eq_real_exp, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hYcov : ∀ u w : F,
      |∫ ω, Y u ω * Y w ω ∂μdec| ≤
        ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖ := by
    intro u w
    have hexp : ∀ ω, Y u ω * Y w ω =
        ∑ p ∈ F₀, ∑ q ∈ F₀,
          ((-1 : ℝ) ^ (ε_v u.1) * (-1 : ℝ) ^ (ε_v w.1) * t p * t q) *
            (Gdec.X (p + u.1) ω * Gdec.X (q + w.1) ω) := by
      intro ω
      rw [hY_eq u ω, hY_eq w ω, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [hexp]
    have hint_pq : ∀ p q : Fin r → ℤ,
        Integrable (fun ω => Gdec.X (p + u.1) ω * Gdec.X (q + w.1) ω) μdec := fun p q =>
      (Gdec.isGaussian.hasGaussianLaw_eval (p + u.1)).memLp_two.integrable_mul
        (Gdec.isGaussian.hasGaussianLaw_eval (q + w.1)).memLp_two
    rw [integral_finsetSum F₀ fun p _ =>
      integrable_finsetSum F₀ fun q _ => (hint_pq p q).const_mul _]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [integral_finsetSum F₀ fun q _ => (hint_pq p q).const_mul _]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [integral_const_mul, Gdec.cov_eq (p + u.1) (q + w.1)]
    have hdiff_eq : (p + u.1) - (q + w.1) = (u.1 - w.1) + (p - q) := by abel
    rw [hdiff_eq, abs_mul, abs_mul, abs_mul, abs_mul]
    have hs1 : |(-1 : ℝ) ^ (ε_v u.1)| = 1 := by simp
    have hs2 : |(-1 : ℝ) ^ (ε_v w.1)| = 1 := by simp
    rw [hs1, hs2, one_mul, one_mul]
    have hre : |(torusFourier σdec ((u.1 - w.1) + (p - q))).re| ≤
        ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖ := Complex.abs_re_le_norm _
    exact mul_le_mul_of_nonneg_left hre (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact ⟨hGP, hYm, hY0, hYcf, hYcov⟩

/-- Product-measure factorization `(29)` on `Z × X_dec` combined with `lemma_12_edge_cover_bound`. -/
private lemma prod_gaussCenteredExp_integral_le_edgeCover
    {r : ℕ} {Z Xdec : Type*} [MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (a : Z → ℂ) (ha_m : Measurable a) (ha_b : ∀ z, ‖a z‖ ≤ 1)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (F : Finset (Fin r → ℤ)) (hF2 : 2 ≤ F.card) (hFeven : Even F.card)
    (ε_v : (Fin r → ℤ) → ℕ)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hcov_δ : ∀ u w : F, u ≠ w →
      (∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖) ≤ δ) :
    let g : Z × Xdec → ℂ := fun p => a p.1 * gaussCenteredExp Gdec F₀ t p.2
    ‖∫ p, ∏ v ∈ F, conjPow (ε_v v) (g ((prodZrAction TZ Gdec.T).act v p)) ∂(μZ.prod μdec)‖
      ≤ (2 : ℝ) ^ (Nat.choose F.card 2) * ((Real.exp 1 - 1) * δ) ^ (F.card / 2) := by
  intro g
  let fZ : Z → ℂ := fun z => ∏ v ∈ F, conjPow (ε_v v) (a (TZ.act v z))
  let fX : Xdec → ℂ := fun ω => ∏ v ∈ F, conjPow (ε_v v) (gaussCenteredExp Gdec F₀ t (Gdec.T.act v ω))
  have hsplit : ∀ p : Z × Xdec,
      (∏ v ∈ F, conjPow (ε_v v) (g ((prodZrAction TZ Gdec.T).act v p))) = fZ p.1 * fX p.2 := by
    intro p
    dsimp [g, fZ, fX, prodZrAction]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => conjPow_mul_local _ _ _
  simp_rw [hsplit]
  rw [integral_prod_mul, norm_mul]
  have hfZ_norm : ‖∫ z, fZ z ∂μZ‖ ≤ 1 := by
    calc ‖∫ z, fZ z ∂μZ‖
      _ ≤ ∫ z, ‖fZ z‖ ∂μZ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, (1 : ℝ) ∂μZ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun z => ?_)
          dsimp [fZ]
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => by
            rw [norm_conjPow_local]; exact ha_b _
      _ = 1 := by simp
  obtain ⟨hGP, hYm, hY0, hYcf, hYcov⟩ :=
    shifted_gaussLinComb_process_and_cov Gdec F₀ t F ε_v
  let Y : F → Xdec → ℝ := fun v ω =>
    (-1 : ℝ) ^ (ε_v v.1) * gaussLinComb Gdec F₀ t (Gdec.T.act v.1 ω)
  have hfX_eq : ∀ ω : Xdec,
      fX ω = ((1 / 2 : ℂ) ^ F.card) *
        ∏ v : F, (Complex.exp (Complex.I * (Y v ω : ℂ)) -
          ∫ ω', Complex.exp (Complex.I * (Y v ω' : ℂ)) ∂μdec) := by
    intro ω
    dsimp [fX]
    simp_rw [conjPow_gaussCenteredExp, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [← Finset.prod_attach F]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hYcf v]
  have hcard_F : Fintype.card F = F.card := Fintype.card_coe F
  have hV2 : 2 ≤ Fintype.card F := hcard_F ▸ hF2
  have hVeven : Even (Fintype.card F) := hcard_F ▸ hFeven
  have hedge := lemma_12_edge_cover_bound hV2 hVeven Y hGP hYm hY0 δ hδ0 hδhalf
    (fun u w huw => (hYcov u w).trans (hcov_δ u w huw))
  rw [hcard_F] at hedge
  have hfX_bound : ‖∫ ω, fX ω ∂μdec‖ ≤
      (2 : ℝ) ^ (Nat.choose F.card 2) * ((Real.exp 1 - 1) * δ) ^ (F.card / 2) := by
    simp_rw [hfX_eq]
    rw [integral_const_mul, norm_mul, norm_pow]
    have hhalf_le : ‖(1 / 2 : ℂ)‖ ^ F.card ≤ 1 := by
      have h1 : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [h1]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖(1 / 2 : ℂ)‖ ^ F.card *
          ‖∫ ω, ∏ v : F, (Complex.exp (Complex.I * (Y v ω : ℂ)) -
            ∫ ω', Complex.exp (Complex.I * (Y v ω' : ℂ)) ∂μdec) ∂μdec‖
      _ ≤ 1 * ((2 : ℝ) ^ (Nat.choose F.card 2) * ((Real.exp 1 - 1) * δ) ^ (F.card / 2)) :=
          mul_le_mul hhalf_le hedge (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have _ := ha_m
  calc ‖∫ z, fZ z ∂μZ‖ * ‖∫ ω, fX ω ∂μdec‖
    _ ≤ 1 * ((2 : ℝ) ^ (Nat.choose F.card 2) * ((Real.exp 1 - 1) * δ) ^ (F.card / 2)) :=
        mul_le_mul hfZ_norm hfX_bound (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Quantitative multiple-mixing bound `(8)` for `g ∈ gaussProdFamily Gdec` under logarithmic
spectral decay `‖torusFourier σdec w‖ ≤ C_spec * (log (2 + ‖w‖_∞))^{-α}` (`α > 0`). -/
private lemma qmix_of_gaussProdFamily_log
    {r : ℕ} {Z Xdec : Type*} [MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (C_spec α : ℝ) (hC_spec : 0 < C_spec) (hα : 0 < α)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (Real.log (2 + (vecInfNorm w : ℝ))) ^ (-α))
    (K : ℕ) (hK2 : 2 ≤ K) (hKeven : Even K)
    {g : Z × Xdec → ℂ} (hg : g ∈ gaussProdFamily (Z := Z) Gdec) :
    ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
      F.card = K → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ p, ∏ v ∈ F, conjPow (ε_v v) (g ((prodZrAction TZ Gdec.T).act v p)) ∂(μZ.prod μdec)‖
          ≤ Cg * (Real.log (2 + (minInfSep F : ℝ))) ^ (-(((K / 2 : ℕ) : ℝ) * α)) := by
  rcases hg with ⟨a, F₀, t, ha_m, ha_b, rfl⟩
  let R₀ : ℕ := F₀.sup vecInfNorm
  let T_sum : ℝ := ∑ p ∈ F₀, |t p|
  let A_const : ℝ := T_sum ^ 2 * C_spec * (2 : ℝ) ^ α + 1
  have hA_pos : 0 < A_const := by
    have : 0 ≤ T_sum ^ 2 * C_spec * (2 : ℝ) ^ α := by positivity
    linarith
  let Δ₁ : ℝ := Real.exp ((2 * A_const) ^ (α⁻¹))
  let Δ₀ : ℝ := max (4 * (R₀ : ℝ) + 2) Δ₁
  have hΔ₀_nn : 0 ≤ Δ₀ := le_trans (by positivity) (le_max_left _ _)
  let β : ℝ := ((K / 2 : ℕ) : ℝ) * α
  let C_small : ℝ := (Real.log (2 + Δ₀)) ^ β
  let C_large : ℝ :=
    (2 : ℝ) ^ (Nat.choose K 2) * ((Real.exp 1 - 1) * A_const) ^ (K / 2) + 1
  let Cg : ℝ := max C_small C_large
  have hCg_pos : 0 < Cg := by
    have he1 : (0 : ℝ) ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have hcl_pos : 0 < C_large :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg he1 hA_pos.le) _))
        zero_lt_one
    exact lt_of_lt_of_le hcl_pos (le_max_right C_small C_large)
  refine ⟨Cg, hCg_pos, fun F hFcard ε_v => ?_⟩
  let Δ : ℝ := (minInfSep F : ℝ)
  have hΔ_nn : 0 ≤ Δ := Nat.cast_nonneg _
  have hlog_pos : 0 < Real.log (2 + Δ) := Real.log_pos (by linarith)
  by_cases hsmall : Δ < Δ₀
  · -- Trivial bound `≤ 1` for bounded `Δ < Δ₀`
    have htriv : ‖∫ p, ∏ v ∈ F,
        conjPow (ε_v v) ((fun q : Z × Xdec => a q.1 * gaussCenteredExp Gdec F₀ t q.2)
          ((prodZrAction TZ Gdec.T).act v p)) ∂(μZ.prod μdec)‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const 1) (Eventually.of_forall fun p => ?_)).trans (by simp)
      dsimp only [prodZrAction]
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
      rw [norm_conjPow_local, norm_mul]
      have h1 := ha_b (TZ.act v p.1)
      have h2 := norm_gaussCenteredExp_le_one Gdec F₀ t (Gdec.T.act v p.2)
      nlinarith [norm_nonneg (a (TZ.act v p.1)),
        norm_nonneg (gaussCenteredExp Gdec F₀ t (Gdec.T.act v p.2))]
    have hlog_le : Real.log (2 + Δ) ≤ Real.log (2 + Δ₀) :=
      Real.log_le_log (by linarith) (by linarith)
    have hβ_nn : 0 ≤ β := mul_nonneg (Nat.cast_nonneg _) hα.le
    have h1_le : 1 ≤ C_small * (Real.log (2 + Δ)) ^ (-β) := by
      dsimp [C_small]
      rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlog_pos β)]
      exact Real.rpow_le_rpow hlog_pos.le hlog_le hβ_nn
    exact htriv.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hlog_pos.le _)))
  · -- Large separation `Δ ≥ Δ₀`: apply `prod_gaussCenteredExp_integral_le_edgeCover`
    push Not at hsmall
    have hΔ_ge_R : 4 * (R₀ : ℝ) + 2 ≤ Δ := le_trans (le_max_left _ _) hsmall
    have hΔ_ge_1 : Δ₁ ≤ Δ := le_trans (le_max_right _ _) hsmall
    let δ_F : ℝ := A_const * (Real.log (2 + Δ)) ^ (-α)
    have hδ_nn : 0 ≤ δ_F := mul_nonneg hA_pos.le (Real.rpow_nonneg hlog_pos.le _)
    have hδ_half : δ_F ≤ 1 / 2 := by
      have hlog_ge : (2 * A_const) ^ (α⁻¹) ≤ Real.log (2 + Δ) := by
        have h1 : Real.exp ((2 * A_const) ^ (α⁻¹)) ≤ 2 + Δ := by dsimp [Δ₁] at hΔ_ge_1; linarith
        have h2 := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hrpow_le : (Real.log (2 + Δ)) ^ (-α) ≤ ((2 * A_const) ^ (α⁻¹)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hlog_ge
          (neg_nonpos.mpr hα.le)
      have hsimp : ((2 * A_const) ^ (α⁻¹)) ^ (-α) = (2 * A_const)⁻¹ := by
        rw [← Real.rpow_mul (by positivity), mul_neg, inv_mul_cancel₀ hα.ne',
          Real.rpow_neg_one]
      rw [hsimp] at hrpow_le
      dsimp [δ_F]
      calc A_const * (Real.log (2 + Δ)) ^ (-α)
        _ ≤ A_const * (2 * A_const)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hA_pos.le
        _ = 1 / 2 := by field_simp [hA_pos.ne']
    have hlog_half : Real.log (2 + Δ) ≤ 2 * Real.log (2 + Δ / 2) := by
      have hsq : 2 + Δ ≤ (2 + Δ / 2) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hcov_le : ∀ u w : F, u ≠ w →
        (∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖) ≤
          δ_F := by
      intro u w huw
      have huw_ne : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
      have huw_mem : (u.1, w.1) ∈ F.offDiag :=
        Finset.mem_offDiag.mpr ⟨u.2, w.2, huw_ne⟩
      have hmin_le : minInfSep F ≤ vecInfNorm (u.1 - w.1) := by
        have himg : vecInfNorm (u.1 - w.1) ∈ F.offDiag.image (fun p => vecInfNorm (p.1 - p.2)) :=
          Finset.mem_image.mpr ⟨(u.1, w.1), huw_mem, rfl⟩
        obtain ⟨m, hm⟩ := Finset.min_of_nonempty ⟨_, himg⟩
        have hle_m : m ≤ vecInfNorm (u.1 - w.1) := Finset.min_le_of_eq himg hm
        unfold minInfSep
        rw [hm]
        exact hle_m
      have hterm_le : ∀ p ∈ F₀, ∀ q ∈ F₀,
          ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖ ≤
            C_spec * (2 : ℝ) ^ α * (Real.log (2 + Δ)) ^ (-α) := by
        intro p hp q hq
        have hpR : vecInfNorm p ≤ R₀ := Finset.le_sup hp
        have hqR : vecInfNorm q ≤ R₀ := Finset.le_sup hq
        have hge_nat := vecInfNorm_shift_ge (u.1 - w.1) p q R₀ hpR hqR
        have hge_real : Δ / 2 ≤ (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ) := by
          have h1 : (minInfSep F : ℝ) - 2 * (R₀ : ℝ) ≤ (vecInfNorm (u.1 - w.1) : ℝ) - 2 * (R₀ : ℝ) := by
            have : (minInfSep F : ℝ) ≤ (vecInfNorm (u.1 - w.1) : ℝ) := by exact_mod_cast hmin_le
            linarith
          have h2 : (vecInfNorm (u.1 - w.1) : ℝ) - 2 * (R₀ : ℝ) ≤
              (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ) := by
            by_cases hcmp : 2 * R₀ ≤ vecInfNorm (u.1 - w.1)
            · have hcast : ((vecInfNorm (u.1 - w.1) - 2 * R₀ : ℕ) : ℝ) ≤
                  (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ) := by exact_mod_cast hge_nat
              rw [Nat.cast_sub hcmp, Nat.cast_mul, Nat.cast_ofNat] at hcast
              exact hcast
            · push Not at hcmp
              have : (minInfSep F : ℝ) ≤ (vecInfNorm (u.1 - w.1) : ℝ) := by exact_mod_cast hmin_le
              have : (vecInfNorm (u.1 - w.1) : ℝ) < 2 * (R₀ : ℝ) := by exact_mod_cast hcmp
              dsimp [Δ] at hΔ_ge_R
              linarith
          dsimp [Δ] at hΔ_ge_R ⊢
          linarith
        have hlog_z : (Real.log (2 + Δ)) / 2 ≤
            Real.log (2 + (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ)) := by
          have h1 : Real.log (2 + Δ / 2) ≤
              Real.log (2 + (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ)) :=
            Real.log_le_log (by linarith) (by linarith)
          linarith
        have hrpow_z := Real.rpow_le_rpow_of_nonpos (half_pos hlog_pos) hlog_z (neg_nonpos.mpr hα.le)
        rw [Real.div_rpow hlog_pos.le zero_le_two, div_eq_mul_inv,
          Real.rpow_neg zero_le_two, inv_inv] at hrpow_z
        calc ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖
          _ ≤ C_spec * (Real.log (2 + (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ))) ^ (-α) :=
              hdecay _
          _ ≤ C_spec * ((Real.log (2 + Δ)) ^ (-α) * (2 : ℝ) ^ α) :=
              mul_le_mul_of_nonneg_left hrpow_z hC_spec.le
          _ = C_spec * (2 : ℝ) ^ α * (Real.log (2 + Δ)) ^ (-α) := by ring
      calc ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖
        _ ≤ ∑ p ∈ F₀, ∑ q ∈ F₀,
              |t p| * |t q| * (C_spec * (2 : ℝ) ^ α * (Real.log (2 + Δ)) ^ (-α)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
              mul_le_mul_of_nonneg_left (hterm_le p hp q hq)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = T_sum ^ 2 * C_spec * (2 : ℝ) ^ α * (Real.log (2 + Δ)) ^ (-α) := by
            have htsq : T_sum ^ 2 = ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| := by
              dsimp [T_sum]; rw [sq, Finset.sum_mul_sum]
            rw [htsq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ δ_F := by
            dsimp [δ_F, A_const]
            have hnn_rpow : 0 ≤ (Real.log (2 + Δ)) ^ (-α) := Real.rpow_nonneg hlog_pos.le _
            nlinarith
    have hedge := prod_gaussCenteredExp_integral_le_edgeCover TZ Gdec a ha_m ha_b F₀ t
      F (hFcard ▸ hK2) (hFcard ▸ hKeven) ε_v δ_F hδ_nn hδ_half hcov_le
    rw [hFcard] at hedge
    refine hedge.trans ?_
    dsimp [δ_F]
    rw [← mul_assoc, mul_pow, ← Real.rpow_natCast ((Real.log (2 + Δ)) ^ (-α)) (K / 2),
      ← Real.rpow_mul hlog_pos.le]
    have hexp_eq : -α * ((K / 2 : ℕ) : ℝ) = -(((K / 2 : ℕ) : ℝ) * α) := by ring
    rw [hexp_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlog_pos.le _)
    have hle_Clarge : (2 : ℝ) ^ (Nat.choose K 2) * ((Real.exp 1 - 1) * A_const) ^ (K / 2) ≤ C_large := by
      dsimp [C_large]; linarith
    exact hle_Clarge.trans (le_max_right _ _)

/-- Quantitative multiple-mixing bound for `g ∈ gaussProdFamily Gdec` under polynomial spectral
decay `‖torusFourier σdec w‖ ≤ C_spec * (1 + ‖w‖_∞)^{-δ}` (`δ > 0`): yields polynomial decay
`O((1 + minInfSep F)^{-(K/2) δ})`. -/
private lemma qmix_of_gaussProdFamily_poly
    {r : ℕ} {Z Xdec : Type*} [MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (K : ℕ) (hK2 : 2 ≤ K) (hKeven : Even K)
    {g : Z × Xdec → ℂ} (hg : g ∈ gaussProdFamily (Z := Z) Gdec) :
    ∃ Cg > 0, ∀ (F : Finset (Fin r → ℤ)),
      F.card = K → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ p, ∏ v ∈ F, conjPow (ε_v v) (g ((prodZrAction TZ Gdec.T).act v p)) ∂(μZ.prod μdec)‖
          ≤ Cg * (1 + (minInfSep F : ℝ)) ^ (-(((K / 2 : ℕ) : ℝ) * δ)) := by
  rcases hg with ⟨a, F₀, t, ha_m, ha_b, rfl⟩
  let R₀ : ℕ := F₀.sup vecInfNorm
  let T_sum : ℝ := ∑ p ∈ F₀, |t p|
  let A_const : ℝ := T_sum ^ 2 * C_spec * (2 : ℝ) ^ δ + 1
  have hA_pos : 0 < A_const := by
    have : 0 ≤ T_sum ^ 2 * C_spec * (2 : ℝ) ^ δ := by positivity
    linarith
  let Δ₁ : ℝ := (2 * A_const) ^ (δ⁻¹)
  let Δ₀ : ℝ := max (4 * (R₀ : ℝ) + 2) Δ₁
  have hΔ₀_nn : 0 ≤ Δ₀ := le_trans (by positivity) (le_max_left _ _)
  let γ : ℝ := ((K / 2 : ℕ) : ℝ) * δ
  let C_small : ℝ := (1 + Δ₀) ^ γ
  let C_large : ℝ :=
    (2 : ℝ) ^ (Nat.choose K 2) * ((Real.exp 1 - 1) * A_const) ^ (K / 2) + 1
  let Cg : ℝ := max C_small C_large
  have hCg_pos : 0 < Cg := by
    have he1 : (0 : ℝ) ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    have hcl_pos : 0 < C_large :=
      add_pos_of_nonneg_of_pos
        (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg he1 hA_pos.le) _))
        zero_lt_one
    exact lt_of_lt_of_le hcl_pos (le_max_right C_small C_large)
  refine ⟨Cg, hCg_pos, fun F hFcard ε_v => ?_⟩
  let Δ : ℝ := (minInfSep F : ℝ)
  have hΔ_nn : 0 ≤ Δ := Nat.cast_nonneg _
  have h1Δ_pos : 0 < 1 + Δ := by linarith
  by_cases hsmall : Δ < Δ₀
  · have htriv : ‖∫ p, ∏ v ∈ F,
        conjPow (ε_v v) ((fun q : Z × Xdec => a q.1 * gaussCenteredExp Gdec F₀ t q.2)
          ((prodZrAction TZ Gdec.T).act v p)) ∂(μZ.prod μdec)‖ ≤ 1 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const 1) (Eventually.of_forall fun p => ?_)).trans (by simp)
      dsimp only [prodZrAction]
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
      rw [norm_conjPow_local, norm_mul]
      have h1 := ha_b (TZ.act v p.1)
      have h2 := norm_gaussCenteredExp_le_one Gdec F₀ t (Gdec.T.act v p.2)
      nlinarith [norm_nonneg (a (TZ.act v p.1)),
        norm_nonneg (gaussCenteredExp Gdec F₀ t (Gdec.T.act v p.2))]
    have hγ_nn : 0 ≤ γ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    have h1_le : 1 ≤ C_small * (1 + Δ) ^ (-γ) := by
      dsimp [C_small]
      rw [Real.rpow_neg h1Δ_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1Δ_pos γ)]
      exact Real.rpow_le_rpow h1Δ_pos.le (by linarith) hγ_nn
    exact htriv.trans (h1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg h1Δ_pos.le _)))
  · push Not at hsmall
    have hΔ_ge_R : 4 * (R₀ : ℝ) + 2 ≤ Δ := le_trans (le_max_left _ _) hsmall
    have hΔ_ge_1 : Δ₁ ≤ Δ := le_trans (le_max_right _ _) hsmall
    let δ_F : ℝ := A_const * (1 + Δ) ^ (-δ)
    have hδ_nn : 0 ≤ δ_F := mul_nonneg hA_pos.le (Real.rpow_nonneg h1Δ_pos.le _)
    have hδ_half : δ_F ≤ 1 / 2 := by
      have h1_ge : (2 * A_const) ^ (δ⁻¹) ≤ 1 + Δ := by dsimp [Δ₁] at hΔ_ge_1; linarith
      have hrpow_le : (1 + Δ) ^ (-δ) ≤ ((2 * A_const) ^ (δ⁻¹)) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) h1_ge
          (neg_nonpos.mpr hδ.le)
      have hsimp : ((2 * A_const) ^ (δ⁻¹)) ^ (-δ) = (2 * A_const)⁻¹ := by
        rw [← Real.rpow_mul (by positivity), mul_neg, inv_mul_cancel₀ hδ.ne',
          Real.rpow_neg_one]
      rw [hsimp] at hrpow_le
      dsimp [δ_F]
      calc A_const * (1 + Δ) ^ (-δ)
        _ ≤ A_const * (2 * A_const)⁻¹ := mul_le_mul_of_nonneg_left hrpow_le hA_pos.le
        _ = 1 / 2 := by field_simp [hA_pos.ne']
    have hcov_le : ∀ u w : F, u ≠ w →
        (∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖) ≤
          δ_F := by
      intro u w huw
      have huw_ne : u.1 ≠ w.1 := fun h => huw (Subtype.ext h)
      have huw_mem : (u.1, w.1) ∈ F.offDiag :=
        Finset.mem_offDiag.mpr ⟨u.2, w.2, huw_ne⟩
      have hmin_le : minInfSep F ≤ vecInfNorm (u.1 - w.1) := by
        have himg : vecInfNorm (u.1 - w.1) ∈ F.offDiag.image (fun p => vecInfNorm (p.1 - p.2)) :=
          Finset.mem_image.mpr ⟨(u.1, w.1), huw_mem, rfl⟩
        obtain ⟨m, hm⟩ := Finset.min_of_nonempty ⟨_, himg⟩
        have hle_m : m ≤ vecInfNorm (u.1 - w.1) := Finset.min_le_of_eq himg hm
        unfold minInfSep; rw [hm]; exact hle_m
      have hterm_le : ∀ p ∈ F₀, ∀ q ∈ F₀,
          ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖ ≤
            C_spec * (2 : ℝ) ^ δ * (1 + Δ) ^ (-δ) := by
        intro p hp q hq
        have hpR : vecInfNorm p ≤ R₀ := Finset.le_sup hp
        have hqR : vecInfNorm q ≤ R₀ := Finset.le_sup hq
        have hge_nat := vecInfNorm_shift_ge (u.1 - w.1) p q R₀ hpR hqR
        have hge_real : (1 + Δ) / 2 ≤ 1 + (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ) := by
          have h1 : (minInfSep F : ℝ) ≤ (vecInfNorm (u.1 - w.1) : ℝ) := by exact_mod_cast hmin_le
          by_cases hcmp : 2 * R₀ ≤ vecInfNorm (u.1 - w.1)
          · have hcast : ((vecInfNorm (u.1 - w.1) - 2 * R₀ : ℕ) : ℝ) ≤
                (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ) := by exact_mod_cast hge_nat
            rw [Nat.cast_sub hcmp, Nat.cast_mul, Nat.cast_ofNat] at hcast
            dsimp [Δ] at hΔ_ge_R ⊢
            linarith
          · push Not at hcmp
            have : (vecInfNorm (u.1 - w.1) : ℝ) < 2 * (R₀ : ℝ) := by exact_mod_cast hcmp
            dsimp [Δ] at hΔ_ge_R
            linarith
        have hrpow_z := Real.rpow_le_rpow_of_nonpos (half_pos h1Δ_pos) hge_real (neg_nonpos.mpr hδ.le)
        rw [Real.div_rpow h1Δ_pos.le zero_le_two, div_eq_mul_inv,
          Real.rpow_neg zero_le_two, inv_inv] at hrpow_z
        calc ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖
          _ ≤ C_spec * (1 + (vecInfNorm ((u.1 - w.1) + (p - q)) : ℝ)) ^ (-δ) := hdecay _
          _ ≤ C_spec * ((1 + Δ) ^ (-δ) * (2 : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hrpow_z hC_spec.le
          _ = C_spec * (2 : ℝ) ^ δ * (1 + Δ) ^ (-δ) := by ring
      calc ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| * ‖torusFourier σdec ((u.1 - w.1) + (p - q))‖
        _ ≤ ∑ p ∈ F₀, ∑ q ∈ F₀,
              |t p| * |t q| * (C_spec * (2 : ℝ) ^ δ * (1 + Δ) ^ (-δ)) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
              mul_le_mul_of_nonneg_left (hterm_le p hp q hq)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = T_sum ^ 2 * C_spec * (2 : ℝ) ^ δ * (1 + Δ) ^ (-δ) := by
            have htsq : T_sum ^ 2 = ∑ p ∈ F₀, ∑ q ∈ F₀, |t p| * |t q| := by
              dsimp [T_sum]; rw [sq, Finset.sum_mul_sum]
            rw [htsq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ ≤ δ_F := by
            dsimp [δ_F, A_const]
            have hnn_rpow : 0 ≤ (1 + Δ) ^ (-δ) := Real.rpow_nonneg h1Δ_pos.le _
            nlinarith
    have hedge := prod_gaussCenteredExp_integral_le_edgeCover TZ Gdec a ha_m ha_b F₀ t
      F (hFcard ▸ hK2) (hFcard ▸ hKeven) ε_v δ_F hδ_nn hδ_half hcov_le
    rw [hFcard] at hedge
    refine hedge.trans ?_
    dsimp [δ_F]
    rw [← mul_assoc, mul_pow, ← Real.rpow_natCast ((1 + Δ) ^ (-δ)) (K / 2),
      ← Real.rpow_mul h1Δ_pos.le]
    have hexp_eq : -δ * ((K / 2 : ℕ) : ℝ) = -(((K / 2 : ℕ) : ℝ) * δ) := by ring
    rw [hexp_eq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1Δ_pos.le _)
    have hle_Clarge : (2 : ℝ) ^ (Nat.choose K 2) * ((Real.exp 1 - 1) * A_const) ^ (K / 2) ≤ C_large := by
      dsimp [C_large]; linarith
    exact hle_Clarge.trans (le_max_right _ _)

/-! ### `L^2`-density of `Span(gaussProdFamily Gdec)` in `L^2(Z × X_dec) ⊖ L^2(Z)` -/

lemma ae_zero_of_fourier_cyl_orth
    {r : ℕ} {Z Xdec : Type*} [mZ : MeasurableSpace Z] [mXdec : MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (u : Z × Xdec → ℝ) (hu_m : Measurable u) (hu_int : Integrable u (μZ.prod μdec))
    (horth : ∀ (A : Set Z), MeasurableSet A →
      ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
        ∫ p, ((A.indicator (fun _ => (1 : ℝ)) p.1 * u p : ℝ) : ℂ) *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) ∂(μZ.prod μdec) = 0) :
    u =ᵐ[μZ.prod μdec] 0 := by
  let μ := μZ.prod μdec
  let u_pos : Z × Xdec → ℝ := fun p => max (u p) 0
  let u_neg : Z × Xdec → ℝ := fun p => max (-u p) 0
  have hup_m : Measurable u_pos := hu_m.max measurable_const
  have hun_m : Measurable u_neg := hu_m.neg.max measurable_const
  have hup_nn : ∀ p, 0 ≤ u_pos p := fun _ => le_max_right _ _
  have hun_nn : ∀ p, 0 ≤ u_neg p := fun _ => le_max_right _ _
  have hup_int : Integrable u_pos μ := hu_int.pos_part
  have hun_int : Integrable u_neg μ := hu_int.neg_part
  let μ_pos : Measure (Z × Xdec) := μ.withDensity (fun p => ENNReal.ofReal (u_pos p))
  let μ_neg : Measure (Z × Xdec) := μ.withDensity (fun p => ENNReal.ofReal (u_neg p))
  haveI : IsFiniteMeasure μ_pos :=
    isFiniteMeasure_withDensity (((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hup_nn)).mp
      hup_int.hasFiniteIntegral).ne)
  haveI : IsFiniteMeasure μ_neg :=
    isFiniteMeasure_withDensity (((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hun_nn)).mp
      hun_int.hasFiniteIntegral).ne)
  -- Equality of μ_pos and μ_neg on every rectangle A × π_{F₀}⁻¹(E)
  have hrect : ∀ (A : Set Z), MeasurableSet A →
      ∀ (F₀ : Finset (Fin r → ℤ)) (E : Set (F₀ → ℝ)), MeasurableSet E →
        μ_pos (A ×ˢ ((fun ω (i : F₀) => Gdec.X i.1 ω) ⁻¹' E)) =
        μ_neg (A ×ˢ ((fun ω (i : F₀) => Gdec.X i.1 ω) ⁻¹' E)) := by
    intro A hA F₀ E hE
    let AS : Set (Z × Xdec) := A ×ˢ Set.univ
    have hAS : MeasurableSet AS := hA.prod MeasurableSet.univ
    let μ₁ : Measure (Z × Xdec) := μ_pos.restrict AS
    let μ₂ : Measure (Z × Xdec) := μ_neg.restrict AS
    let π_F : Z × Xdec → EuclideanSpace ℝ F₀ :=
      fun p => WithLp.toLp 2 (fun i : F₀ => Gdec.X i.1 p.2)
    have hπF_m : Measurable π_F :=
      (MeasurableEquiv.toLp 2 (F₀ → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i => (Gdec.measurable_X i.1).comp measurable_snd)
    let ν₁ : Measure (EuclideanSpace ℝ F₀) := μ₁.map π_F
    let ν₂ : Measure (EuclideanSpace ℝ F₀) := μ₂.map π_F
    have hcf_eq : charFun ν₁ = charFun ν₂ := by
      ext t_vec
      rw [charFun_apply, charFun_apply,
        integral_map hπF_m.aemeasurable (by fun_prop),
        integral_map hπF_m.aemeasurable (by fun_prop)]
      dsimp only [μ₁, μ₂, μ_pos, μ_neg]
      rw [restrict_withDensity hAS, ← withDensity_indicator hAS,
        restrict_withDensity hAS, ← withDensity_indicator hAS]
      have hf1_m : Measurable (AS.indicator fun p => ENNReal.ofReal (u_pos p)) :=
        (hup_m.ennreal_ofReal).indicator hAS
      have hf2_m : Measurable (AS.indicator fun p => ENNReal.ofReal (u_neg p)) :=
        (hun_m.ennreal_ofReal).indicator hAS
      have hf1_lt : ∀ᵐ p ∂μ, AS.indicator (fun q => ENNReal.ofReal (u_pos q)) p < ⊤ :=
        Eventually.of_forall fun p => by by_cases hp : p ∈ AS <;> simp [hp]
      have hf2_lt : ∀ᵐ p ∂μ, AS.indicator (fun q => ENNReal.ofReal (u_neg q)) p < ⊤ :=
        Eventually.of_forall fun p => by by_cases hp : p ∈ AS <;> simp [hp]
      rw [integral_withDensity_eq_integral_toReal_smul hf1_m hf1_lt,
        integral_withDensity_eq_integral_toReal_smul hf2_m hf2_lt]
      let t' : (Fin r → ℤ) → ℝ := fun q =>
        if hq : q ∈ F₀ then t_vec.ofLp ⟨q, hq⟩ else 0
      have hinner_eq : ∀ p : Z × Xdec,
          inner ℝ (π_F p) t_vec = gaussLinComb Gdec F₀ t' p.2 := by
        intro p
        rw [PiLp.inner_apply]
        dsimp [π_F, gaussLinComb, t']
        rw [← Finset.sum_attach F₀]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [i.2]
      have h1_int : Integrable
          (fun p => ((AS.indicator (fun q => ENNReal.ofReal (u_pos q)) p).toReal) •
            Complex.exp ((inner ℝ (π_F p) t_vec : ℂ) * Complex.I)) μ := by
        refine (hup_int.indicator hAS).norm.mono'
          ((ENNReal.measurable_toReal.comp ((hup_m.ennreal_ofReal).indicator hAS)).smul
            (Complex.continuous_exp.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp
                (continuous_inner.measurable.comp (hπF_m.prodMk measurable_const))).mul
                measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hp : p ∈ AS <;> simp [hp, ENNReal.toReal_ofReal (hup_nn p)]
      have h2_int : Integrable
          (fun p => ((AS.indicator (fun q => ENNReal.ofReal (u_neg q)) p).toReal) •
            Complex.exp ((inner ℝ (π_F p) t_vec : ℂ) * Complex.I)) μ := by
        refine (hun_int.indicator hAS).norm.mono'
          ((ENNReal.measurable_toReal.comp ((hun_m.ennreal_ofReal).indicator hAS)).smul
            (Complex.continuous_exp.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp
                (continuous_inner.measurable.comp (hπF_m.prodMk measurable_const))).mul
                measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hp : p ∈ AS <;> simp [hp, ENNReal.toReal_ofReal (hun_nn p)]
      rw [← sub_eq_zero, ← integral_sub h1_int h2_int]
      have hpt : ∀ p : Z × Xdec,
          ((AS.indicator (fun q => ENNReal.ofReal (u_pos q)) p).toReal) •
            Complex.exp ((inner ℝ (π_F p) t_vec : ℂ) * Complex.I) -
          ((AS.indicator (fun q => ENNReal.ofReal (u_neg q)) p).toReal) •
            Complex.exp ((inner ℝ (π_F p) t_vec : ℂ) * Complex.I) =
          ((A.indicator (fun _ => (1 : ℝ)) p.1 * u p : ℝ) : ℂ) *
            Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t' p.2 : ℂ)) := by
        intro p
        rw [hinner_eq p, mul_comm (Complex.I)]
        have hdiff_u : u_pos p - u_neg p = u p := by
          dsimp [u_pos, u_neg]
          rcases le_total 0 (u p) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        by_cases hpA : p.1 ∈ A
        · have hpAS : p ∈ AS := ⟨hpA, trivial⟩
          simp only [Set.indicator_of_mem hpAS, Set.indicator_of_mem hpA, one_mul,
            ENNReal.toReal_ofReal (hup_nn p), ENNReal.toReal_ofReal (hun_nn p),
            Complex.real_smul]
          rw [← sub_mul, ← Complex.ofReal_sub, hdiff_u]
        · have hpAS : p ∉ AS := fun h => hpA h.1
          simp [Set.indicator_of_notMem hpAS, Set.indicator_of_notMem hpA]
      simp_rw [hpt]
      exact horth A hA F₀ t'
    have hν_eq : ν₁ = ν₂ := Measure.ext_of_charFun hcf_eq
    let E_lp : Set (EuclideanSpace ℝ F₀) := (WithLp.ofLp) ⁻¹' E
    have hE_lp : MeasurableSet E_lp := (MeasurableEquiv.toLp 2 (F₀ → ℝ)).symm.measurable hE
    have hval := congr_arg (fun m => m E_lp) hν_eq
    dsimp only [ν₁, ν₂] at hval
    rw [Measure.map_apply hπF_m hE_lp, Measure.map_apply hπF_m hE_lp,
      Measure.restrict_apply (hπF_m hE_lp), Measure.restrict_apply (hπF_m hE_lp)] at hval
    have hset_eq : (π_F ⁻¹' E_lp) ∩ AS =
        A ×ˢ ((fun ω (i : F₀) => Gdec.X i.1 ω) ⁻¹' E) := by
      ext ⟨z, ω⟩
      simp [π_F, E_lp, AS, and_comm]
    rwa [hset_eq] at hval
  -- Define the π-system of cylinder rectangles generating `mZ.prod mXdec`
  let 𝒞 : Set (Set (Z × Xdec)) :=
    { S | ∃ (A : Set Z) (F₀ : Finset (Fin r → ℤ)) (E : Set (F₀ → ℝ)),
        MeasurableSet A ∧ MeasurableSet E ∧
        S = A ×ˢ ((fun ω (i : F₀) => Gdec.X i.1 ω) ⁻¹' E) }
  have h𝒞_pi : IsPiSystem 𝒞 := by
    rintro S₁ ⟨A₁, F₁, E₁, hA₁, hE₁, rfl⟩ S₂ ⟨A₂, F₂, E₂, hA₂, hE₂, rfl⟩ _
    let F₁₂ : Finset (Fin r → ℤ) := F₁ ∪ F₂
    let r₁ : (F₁₂ → ℝ) → (F₁ → ℝ) := fun y i => y ⟨i.1, Finset.mem_union_left F₂ i.2⟩
    let r₂ : (F₁₂ → ℝ) → (F₂ → ℝ) := fun y i => y ⟨i.1, Finset.mem_union_right F₁ i.2⟩
    have hr₁ : Measurable r₁ := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hr₂ : Measurable r₂ := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    refine ⟨A₁ ∩ A₂, F₁₂, (r₁ ⁻¹' E₁) ∩ (r₂ ⁻¹' E₂), hA₁.inter hA₂,
      (hr₁ hE₁).inter (hr₂ hE₂), ?_⟩
    ext ⟨z, ω⟩
    simp [r₁, r₂, Set.mem_prod, and_assoc, and_left_comm]
  have h𝒞_gen : (inferInstance : MeasurableSpace (Z × Xdec)) = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨A, hA, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨A, ∅, Set.univ, hA, MeasurableSet.univ, ?_⟩
        ext ⟨z, ω⟩; simp
      · rw [← Gdec.generates, MeasurableSpace.comap_iSup]
        refine iSup_le fun w => ?_
        rw [MeasurableSpace.comap_comp]
        rintro _ ⟨U, hU, rfl⟩
        let Fw : Finset (Fin r → ℤ) := {w}
        let Ew : Set (Fw → ℝ) := (fun y : Fw → ℝ => y ⟨w, Finset.mem_singleton_self w⟩) ⁻¹' U
        have hEw : MeasurableSet Ew := (measurable_pi_apply _ ) hU
        refine MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, Fw, Ew, MeasurableSet.univ, hEw, ?_⟩
        ext ⟨z, ω⟩; simp [Ew]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, F₀, E, hA, hE, rfl⟩
      exact hA.prod ((measurable_pi_iff.mpr fun i => Gdec.measurable_X i.1) hE)
  have huniv_eq : μ_pos Set.univ = μ_neg Set.univ := by
    have h := hrect Set.univ MeasurableSet.univ ∅ Set.univ MeasurableSet.univ
    simpa using h
  have hμ_eq : μ_pos = μ_neg :=
    ext_of_generate_finite 𝒞 h𝒞_gen h𝒞_pi
      (by rintro S ⟨A, F₀, E, hA, hE, rfl⟩; exact hrect A hA F₀ E hE) huniv_eq
  -- Deduce `u ≤ 0` a.e. and `u ≥ 0` a.e.
  have hae_le : ∀ᵐ p ∂μ, u p ≤ 0 := by
    let S_pos : Set (Z × Xdec) := {p | 0 < u p}
    have hS_pos : MeasurableSet S_pos := measurableSet_lt measurable_const hu_m
    have hneg0 : μ_neg S_pos = 0 := by
      dsimp [μ_neg]
      rw [withDensity_apply _ hS_pos, lintegral_eq_zero_iff (hun_m.ennreal_ofReal)]
      change ∀ᵐ p ∂(μ.restrict S_pos), ENNReal.ofReal (u_neg p) = 0
      rw [ae_restrict_iff' hS_pos]
      exact Eventually.of_forall fun p hp => by
        dsimp [S_pos] at hp
        have : u_neg p = 0 := max_eq_right (by linarith)
        simp [this]
    have hpos0 : μ_pos S_pos = 0 := by rw [hμ_eq, hneg0]
    dsimp [μ_pos] at hpos0
    rw [withDensity_apply _ hS_pos, lintegral_eq_zero_iff (hup_m.ennreal_ofReal)] at hpos0
    change ∀ᵐ p ∂(μ.restrict S_pos), ENNReal.ofReal (u_pos p) = 0 at hpos0
    rw [ae_restrict_iff' hS_pos] at hpos0
    filter_upwards [hpos0] with p hp
    by_contra hnot
    push Not at hnot
    have h0 := hp hnot
    have hup : 0 < u_pos p := lt_of_lt_of_le hnot (le_max_left _ _)
    have : 0 < ENNReal.ofReal (u_pos p) := ENNReal.ofReal_pos.mpr hup
    rw [h0] at this
    exact lt_irrefl _ this
  have hae_ge : ∀ᵐ p ∂μ, 0 ≤ u p := by
    let S_neg : Set (Z × Xdec) := {p | u p < 0}
    have hS_neg : MeasurableSet S_neg := measurableSet_lt hu_m measurable_const
    have hpos0 : μ_pos S_neg = 0 := by
      dsimp [μ_pos]
      rw [withDensity_apply _ hS_neg, lintegral_eq_zero_iff (hup_m.ennreal_ofReal)]
      change ∀ᵐ p ∂(μ.restrict S_neg), ENNReal.ofReal (u_pos p) = 0
      rw [ae_restrict_iff' hS_neg]
      exact Eventually.of_forall fun p hp => by
        dsimp [S_neg] at hp
        have : u_pos p = 0 := max_eq_right (by linarith)
        simp [this]
    have hneg0 : μ_neg S_neg = 0 := by rw [← hμ_eq, hpos0]
    dsimp [μ_neg] at hneg0
    rw [withDensity_apply _ hS_neg, lintegral_eq_zero_iff (hun_m.ennreal_ofReal)] at hneg0
    change ∀ᵐ p ∂(μ.restrict S_neg), ENNReal.ofReal (u_neg p) = 0 at hneg0
    rw [ae_restrict_iff' hS_neg] at hneg0
    filter_upwards [hneg0] with p hp
    by_contra hnot
    push Not at hnot
    have h0 := hp hnot
    have hun : 0 < u_neg p := lt_of_lt_of_le (neg_pos.mpr hnot) (le_max_left _ _)
    have : 0 < ENNReal.ofReal (u_neg p) := ENNReal.ofReal_pos.mpr hun
    rw [h0] at this
    exact lt_irrefl _ this
  filter_upwards [hae_le, hae_ge] with p hp1 hp2
  dsimp at hp1 hp2 ⊢
  linarith

private lemma condExp_prod_fst_tensor
    {Z Xdec : Type*} [mZ : MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    (a : Z → ℂ) (ha_m : Measurable a) (ha_b : ∀ z, ‖a z‖ ≤ 1)
    (b : Xdec → ℂ) (hb_m : Measurable b) (B : ℝ) (hb_b : ∀ ω, ‖b ω‖ ≤ B) :
    (μZ.prod μdec)[fun p => a p.1 * b p.2 | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec]
      fun p => (∫ ω, b ω ∂μdec) * a p.1 := by
  have hm_le : mZ.comap Prod.fst ≤ (inferInstance : MeasurableSpace (Z × Xdec)) :=
    measurable_fst.comap_le
  have hB_nn : 0 ≤ max B 0 := le_max_right B 0
  have hab_int : Integrable (fun p : Z × Xdec => a p.1 * b p.2) (μZ.prod μdec) :=
    Integrable.of_bound ((ha_m.comp measurable_fst).mul (hb_m.comp measurable_snd)).aestronglyMeasurable
      (max B 0) (Eventually.of_forall fun p => by
        rw [norm_mul]
        calc ‖a p.1‖ * ‖b p.2‖
          _ ≤ 1 * max B 0 := mul_le_mul (ha_b p.1) ((hb_b p.2).trans (le_max_left B 0))
              (norm_nonneg _) zero_le_one
          _ = max B 0 := one_mul _)
  let cand : Z × Xdec → ℂ := fun p => (∫ ω, b ω ∂μdec) * a p.1
  have hcand_sm : StronglyMeasurable[mZ.comap Prod.fst] cand := by
    letI : MeasurableSpace (Z × Xdec) := mZ.comap Prod.fst
    have ha_comap : @Measurable (Z × Xdec) ℂ (mZ.comap Prod.fst) _ (fun p => a p.1) :=
      ha_m.comp (measurable_iff_comap_le.mpr le_rfl)
    exact (measurable_const.mul ha_comap).stronglyMeasurable
  have hcand_int : Integrable cand (μZ.prod μdec) :=
    Integrable.of_bound (hcand_sm.mono hm_le).aestronglyMeasurable ‖∫ ω, b ω ∂μdec‖
      (Eventually.of_forall fun p => by
        dsimp [cand]; rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ha_b p.1))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hab_int
    (fun _ _ _ => hcand_int.integrableOn) ?_ hcand_sm.aestronglyMeasurable
  rintro s ⟨A, hA, rfl⟩ _
  have hset : (Prod.fst : Z × Xdec → Z) ⁻¹' A = A ×ˢ Set.univ := by ext p; simp
  rw [hset, ← integral_indicator (hA.prod MeasurableSet.univ),
    ← integral_indicator (hA.prod MeasurableSet.univ)]
  have hl : ∀ p : Z × Xdec,
      (A ×ˢ (Set.univ : Set Xdec)).indicator cand p =
        (fun z : Z => (∫ ω, b ω ∂μdec) * A.indicator a z) p.1 *
          (fun _ : Xdec => (1 : ℂ)) p.2 := by
    intro p
    by_cases hp : p.1 ∈ A
    · have hp' : p ∈ A ×ˢ (Set.univ : Set Xdec) := ⟨hp, trivial⟩
      simp [hp, hp', cand]
    · have hp' : p ∉ A ×ˢ (Set.univ : Set Xdec) := fun h => hp h.1
      simp [hp, hp', cand]
  have hr : ∀ p : Z × Xdec,
      (A ×ˢ (Set.univ : Set Xdec)).indicator (fun q => a q.1 * b q.2) p =
        (A.indicator a p.1) * b p.2 := by
    intro p
    by_cases hp : p.1 ∈ A
    · have hp' : p ∈ A ×ˢ (Set.univ : Set Xdec) := ⟨hp, trivial⟩
      simp [hp, hp']
    · have hp' : p ∉ A ×ˢ (Set.univ : Set Xdec) := fun h => hp h.1
      simp [hp, hp']
  rw [integral_congr_ae (Eventually.of_forall hl),
    integral_congr_ae (Eventually.of_forall hr)]
  rw [integral_prod_mul (fun z : Z => (∫ ω, b ω ∂μdec) * A.indicator a z)
      (fun _ : Xdec => (1 : ℂ)),
    integral_prod_mul (A.indicator a) b]
  have h1_one : ∫ _ω, (1 : ℂ) ∂μdec = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [h1_one, mul_one, integral_const_mul]
  ring

/-- `L^2`-density of `Span(gaussProdFamily Gdec)` in all `1`-bounded measurable functions
`h : Z × X_dec → ℂ` satisfying `(μZ.prod μdec)[h | mZ.comap Prod.fst] =ᵐ 0`. -/
private lemma dense_span_gaussProdFamily
    {r : ℕ} {Z Xdec : Type} [mZ : MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (h : Z × Xdec → ℂ) (hh_m : Measurable h) (hh_b : ∀ p, ‖h p‖ ≤ 1)
    (hh_cond : (μZ.prod μdec)[h | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (coeff : Fin n → ℂ) (gs : Fin n → Z × Xdec → ℂ),
      (∀ i, gs i ∈ gaussProdFamily (Z := Z) Gdec) ∧
      ∫ p, ‖h p - ∑ i, coeff i * gs i p‖ ^ 2 ∂(μZ.prod μdec) ≤ ε ^ 2 := by
  let μ := μZ.prod μdec
  have hm_le : mZ.comap Prod.fst ≤ (inferInstance : MeasurableSpace (Z × Xdec)) :=
    measurable_fst.comap_le
  -- Uncentered generating set `S₀ ⊂ Lp ℂ 2 μ`
  let uncenteredGen : Set (Z × Xdec → ℂ) :=
    { g | ∃ (A : Set Z) (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
        MeasurableSet A ∧
        g = fun p => A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) }
  have hung_lp : ∀ g ∈ uncenteredGen, MemLp g 2 μ := by
    rintro g ⟨A, F₀, t, hA, rfl⟩
    have hgm : Measurable (fun p : Z × Xdec =>
        A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ))) :=
      ((measurable_const.indicator hA).comp measurable_fst).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            ((measurable_gaussLinComb Gdec F₀ t).comp measurable_snd))))
    refine (memLp_top_of_bound hgm.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)).mono_exponent le_top
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases hp : p.1 ∈ A
    · simp [hp]
    · simp [hp]
  let S₀ : Set (Lp ℂ 2 μ) :=
    { u | ∃ (g : Z × Xdec → ℂ) (hg : g ∈ uncenteredGen), u = (hung_lp g hg).toLp g }
  let V₀ : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ S₀
  have hV₀_orth_bot : V₀ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_orth_gen : ∀ (A : Set Z), MeasurableSet A →
        ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
          ∫ p, A.indicator (fun _ => (1 : ℂ)) p.1 *
            Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
            (w : Z × Xdec → ℂ) p ∂μ = 0 := by
      intro A hA F₀ t
      let g_neg : Z × Xdec → ℂ := fun p =>
        A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ (-t) p.2 : ℂ))
      have hg_neg : g_neg ∈ uncenteredGen := ⟨A, F₀, -t, hA, rfl⟩
      let u_neg : Lp ℂ 2 μ := (hung_lp g_neg hg_neg).toLp g_neg
      have hu_mem : u_neg ∈ V₀ := Submodule.subset_span ⟨g_neg, hg_neg, rfl⟩
      have h0 : inner ℂ u_neg w = 0 := hw u_neg hu_mem
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(hung_lp g_neg hg_neg).coeFn_toLp] with p hup
      rw [hup, RCLike.inner_apply]
      dsimp [g_neg]
      rw [map_mul]
      have hind_conj : (starRingEnd ℂ) (A.indicator (fun _ => (1 : ℂ)) p.1) =
          A.indicator (fun _ => (1 : ℂ)) p.1 := by
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have hexp_conj : (starRingEnd ℂ)
          (Complex.exp (Complex.I * (gaussLinComb Gdec F₀ (-t) p.2 : ℂ))) =
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        have hneg_gl : gaussLinComb Gdec F₀ (-t) p.2 = -gaussLinComb Gdec F₀ t p.2 := by
          simp [gaussLinComb, neg_mul, Finset.sum_neg_distrib]
        rw [hneg_gl]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hind_conj, hexp_conj]
      ring
    have hw_aem : AEStronglyMeasurable (w : Z × Xdec → ℂ) μ := Lp.aestronglyMeasurable w
    let w_fn : Z × Xdec → ℂ := hw_aem.mk (w : Z × Xdec → ℂ)
    have hw_fn_m : Measurable w_fn := hw_aem.stronglyMeasurable_mk.measurable
    have hw_fn_ae : (w : Z × Xdec → ℂ) =ᵐ[μ] w_fn := hw_aem.ae_eq_mk
    have hw_int : Integrable w_fn μ :=
      ((Lp.memLp w).mono_exponent one_le_two |> memLp_one_iff_integrable.mp).congr hw_fn_ae
    have hw_fn_orth : ∀ (A : Set Z), MeasurableSet A →
        ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
          ∫ p, A.indicator (fun _ => (1 : ℂ)) p.1 *
            Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) * w_fn p ∂μ = 0 := by
      intro A hA F₀ t
      rw [← hw_orth_gen A hA F₀ t]
      refine integral_congr_ae ?_
      filter_upwards [hw_fn_ae] with p hp using by rw [hp]
    have hw_conj_orth : ∀ (A : Set Z), MeasurableSet A →
        ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
          ∫ p, A.indicator (fun _ => (1 : ℂ)) p.1 *
            Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
            (starRingEnd ℂ (w_fn p)) ∂μ = 0 := by
      intro A hA F₀ t
      have h1 := congr_arg (starRingEnd ℂ) (hw_fn_orth A hA F₀ (-t))
      simp only [map_zero] at h1
      rw [← integral_conj] at h1
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [map_mul]
      have hind_conj : (starRingEnd ℂ) (A.indicator (fun _ => (1 : ℂ)) p.1) =
          A.indicator (fun _ => (1 : ℂ)) p.1 := by
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have hexp_conj : (starRingEnd ℂ)
          (Complex.exp (Complex.I * (gaussLinComb Gdec F₀ (-t) p.2 : ℂ))) =
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        have hneg_gl : gaussLinComb Gdec F₀ (-t) p.2 = -gaussLinComb Gdec F₀ t p.2 := by
          simp [gaussLinComb, neg_mul, Finset.sum_neg_distrib]
        rw [hneg_gl]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hind_conj, hexp_conj]
    have hre_ae : (fun p => (w_fn p).re) =ᵐ[μ] 0 := by
      refine ae_zero_of_fourier_cyl_orth Gdec (fun p => (w_fn p).re)
        (Complex.continuous_re.measurable.comp hw_fn_m) hw_int.re fun A hA F₀ t => ?_
      have h_int1 : Integrable (fun p => A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) * w_fn p) μ := by
        refine hw_int.norm.mono'
          ((((measurable_const.indicator hA).comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                ((measurable_gaussLinComb Gdec F₀ t).comp measurable_snd))))).mul
            hw_fn_m).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have h_int2 : Integrable (fun p => A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
          (starRingEnd ℂ (w_fn p))) μ := by
        refine hw_int.norm.mono'
          ((((measurable_const.indicator hA).comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                ((measurable_gaussLinComb Gdec F₀ t).comp measurable_snd))))).mul
            (Complex.continuous_conj.measurable.comp hw_fn_m)).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          RCLike.norm_conj]
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have hsum0 : (1 / 2 : ℂ) * (∫ p, (A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) * w_fn p +
          A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
          (starRingEnd ℂ (w_fn p))) ∂μ) = 0 := by
        rw [integral_add h_int1 h_int2, hw_fn_orth A hA F₀ t, hw_conj_orth A hA F₀ t]
        simp
      rw [← integral_const_mul] at hsum0
      rw [← hsum0]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have hre_eq : ((w_fn p).re : ℂ) = (1 / 2 : ℂ) * (w_fn p + starRingEnd ℂ (w_fn p)) := by
        apply Complex.ext <;> simp; ring
      by_cases hp : p.1 ∈ A
      · simp only [Set.indicator_of_mem hp, one_mul, hre_eq]
        ring
      · simp [Set.indicator_of_notMem hp]
    have him_ae : (fun p => (w_fn p).im) =ᵐ[μ] 0 := by
      refine ae_zero_of_fourier_cyl_orth Gdec (fun p => (w_fn p).im)
        (Complex.continuous_im.measurable.comp hw_fn_m) hw_int.im fun A hA F₀ t => ?_
      have h_int1 : Integrable (fun p => A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) * w_fn p) μ := by
        refine hw_int.norm.mono'
          ((((measurable_const.indicator hA).comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                ((measurable_gaussLinComb Gdec F₀ t).comp measurable_snd))))).mul
            hw_fn_m).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have h_int2 : Integrable (fun p => A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
          (starRingEnd ℂ (w_fn p))) μ := by
        refine hw_int.norm.mono'
          ((((measurable_const.indicator hA).comp measurable_fst).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                ((measurable_gaussLinComb Gdec F₀ t).comp measurable_snd))))).mul
            (Complex.continuous_conj.measurable.comp hw_fn_m)).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
          RCLike.norm_conj]
        by_cases hp : p.1 ∈ A <;> simp [hp]
      have hsub0 : (-Complex.I / 2 : ℂ) * (∫ p, (A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) * w_fn p -
          A.indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec F₀ t p.2 : ℂ)) *
          (starRingEnd ℂ (w_fn p))) ∂μ) = 0 := by
        rw [integral_sub h_int1 h_int2, hw_fn_orth A hA F₀ t, hw_conj_orth A hA F₀ t]
        simp
      rw [← integral_const_mul] at hsub0
      rw [← hsub0]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have him_eq : ((w_fn p).im : ℂ) = (-Complex.I / 2 : ℂ) * (w_fn p - starRingEnd ℂ (w_fn p)) := by
        apply Complex.ext <;> simp; ring
      by_cases hp : p.1 ∈ A
      · simp only [Set.indicator_of_mem hp, one_mul, him_eq]
        ring
      · simp [Set.indicator_of_notMem hp]
    rw [Lp.ext_iff]
    filter_upwards [hw_fn_ae, hre_ae, him_ae, Lp.coeFn_zero ℂ 2 μ] with p hp hre him hz
    rw [hp, hz]
    exact Complex.ext hre him
  have hV₀_dense : V₀.topologicalClosure = ⊤ := by
    rw [← V₀.orthogonal_orthogonal_eq_closure, hV₀_orth_bot, Submodule.bot_orthogonal_eq_top]
  -- Approximate `h` in `Lp ℂ 2 μ` within `ε / 2` by `P₀ ∈ V₀`, then subtract `condExpL2`
  have hh_lp : MemLp h 2 μ :=
    (memLp_top_of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall hh_b)).mono_exponent le_top
  let uh : Lp ℂ 2 μ := hh_lp.toLp h
  have huh_mem : uh ∈ closure (V₀ : Set (Lp ℂ 2 μ)) := by
    change uh ∈ (V₀.topologicalClosure : Set (Lp ℂ 2 μ))
    rw [hV₀_dense]
    trivial
  obtain ⟨P₀, hP₀_mem, hdist⟩ := Metric.mem_closure_iff.mp huh_mem (ε / 2) (half_pos hε)
  obtain ⟨n, c, g_sub, rfl⟩ := Submodule.mem_span_set'.mp hP₀_mem
  choose g_raw hg_raw hg_toLp using fun i : Fin n => (g_sub i).2
  choose A_i F_i t_i hA_i hg_raw_eq using fun i : Fin n => hg_raw i
  let gs : Fin n → Z × Xdec → ℂ := fun i p =>
    ((A_i i).indicator (fun _ => (1 : ℂ)) p.1) * gaussCenteredExp Gdec (F_i i) (t_i i) p.2
  have hgs_mem : ∀ i : Fin n, gs i ∈ gaussProdFamily (Z := Z) Gdec := fun i =>
    ⟨(A_i i).indicator (fun _ => (1 : ℂ)), F_i i, t_i i,
      measurable_const.indicator (hA_i i),
      fun z => by by_cases hz : z ∈ A_i i <;> simp [hz, zero_le_one],
      rfl⟩
  let coeff : Fin n → ℂ := fun i => (2 : ℂ) * c i
  refine ⟨n, coeff, gs, hgs_mem, ?_⟩
  let diff_u : Lp ℂ 2 μ := uh - ∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ)
  have hnorm_diff : ‖diff_u - (condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ)‖ ≤ ε := by
    have h1 : ‖diff_u - (condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ)‖ ≤
        ‖diff_u‖ + ‖(condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ)‖ := norm_sub_le _ _
    have h2 : ‖(condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ)‖ ≤ ‖diff_u‖ :=
      norm_condExpL2_coe_le hm_le diff_u
    have h3 : ‖diff_u‖ < ε / 2 := by simpa [diff_u, dist_eq_norm] using hdist
    linarith
  -- Show `(diff_u - condExpL2 diff_u)` equals `h - ∑ i, coeff i * gs i` a.e.
  have hce_uh : (condExpL2 ℂ ℂ hm_le uh : Z × Xdec → ℂ) =ᵐ[μ] 0 :=
    (hh_lp.condExpL2_ae_eq_condExp hm_le).trans hh_cond
  have hce_gi : ∀ i : Fin n,
      (condExpL2 ℂ ℂ hm_le (g_sub i : Lp ℂ 2 μ) : Z × Xdec → ℂ) =ᵐ[μ]
        fun p => gaussCharConst Gdec (F_i i) (t_i i) *
          (A_i i).indicator (fun _ => (1 : ℂ)) p.1 := by
    intro i
    have h1 : (g_sub i : Lp ℂ 2 μ) = (hung_lp (g_raw i) (hg_raw i)).toLp (g_raw i) := hg_toLp i
    rw [h1]
    refine ((hung_lp (g_raw i) (hg_raw i)).condExpL2_ae_eq_condExp hm_le).trans ?_
    rw [hg_raw_eq i]
    exact condExp_prod_fst_tensor
      ((A_i i).indicator (fun _ => (1 : ℂ))) (measurable_const.indicator (hA_i i))
      (fun z => by by_cases hz : z ∈ A_i i <;> simp [hz, zero_le_one])
      (fun ω => Complex.exp (Complex.I * (gaussLinComb Gdec (F_i i) (t_i i) ω : ℂ)))
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_gaussLinComb Gdec (F_i i) (t_i i)))))
      1 (fun ω => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hce_sum : (condExpL2 ℂ ℂ hm_le (∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ)) : Z × Xdec → ℂ) =ᵐ[μ]
      fun p => ∑ i : Fin n, c i * (gaussCharConst Gdec (F_i i) (t_i i) *
        (A_i i).indicator (fun _ => (1 : ℂ)) p.1) := by
    have hcoe_lp : ((condExpL2 ℂ ℂ hm_le (∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ)) : Lp ℂ 2 μ)) =
        ∑ i : Fin n, ((condExpL2 ℂ ℂ hm_le (c i • (g_sub i : Lp ℂ 2 μ))) : Lp ℂ 2 μ) := by
      rw [map_sum]
      exact map_sum (Submodule.subtype _) _ _
    rw [hcoe_lp]
    have hcoe_sum := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
      (fun i => ((condExpL2 ℂ ℂ hm_le (c i • (g_sub i : Lp ℂ 2 μ))) : Lp ℂ 2 μ))
    have hall_i : ∀ᵐ p ∂μ, ∀ i : Fin n,
        (((condExpL2 ℂ ℂ hm_le (c i • (g_sub i : Lp ℂ 2 μ))) : Lp ℂ 2 μ) : Z × Xdec → ℂ) p =
          c i * (gaussCharConst Gdec (F_i i) (t_i i) *
            (A_i i).indicator (fun _ => (1 : ℂ)) p.1) := by
      rw [ae_all_iff]
      intro i
      have hsm : ((condExpL2 ℂ ℂ hm_le (c i • (g_sub i : Lp ℂ 2 μ))) : Lp ℂ 2 μ) =
          c i • ((condExpL2 ℂ ℂ hm_le (g_sub i : Lp ℂ 2 μ)) : Lp ℂ 2 μ) := by
        rw [map_smul]; rfl
      rw [hsm]
      filter_upwards [Lp.coeFn_smul (c i) ((condExpL2 ℂ ℂ hm_le (g_sub i : Lp ℂ 2 μ)) : Lp ℂ 2 μ),
        hce_gi i] with p hp1 hp2
      rw [hp1, Pi.smul_apply, hp2, smul_eq_mul]
    filter_upwards [hcoe_sum, hall_i] with p hps hpi
    rw [hps, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hpi i
  have hsum_fn : ((∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ) : Lp ℂ 2 μ) : Z × Xdec → ℂ) =ᵐ[μ]
      fun p => ∑ i : Fin n, c i * ((A_i i).indicator (fun _ => (1 : ℂ)) p.1 *
        Complex.exp (Complex.I * (gaussLinComb Gdec (F_i i) (t_i i) p.2 : ℂ))) := by
    have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
      (fun i => c i • (g_sub i : Lp ℂ 2 μ))
    have h2 : ∀ᵐ p ∂μ, ∀ i : Fin n,
        ((c i • (g_sub i : Lp ℂ 2 μ) : Lp ℂ 2 μ) : Z × Xdec → ℂ) p =
          c i * ((A_i i).indicator (fun _ => (1 : ℂ)) p.1 *
            Complex.exp (Complex.I * (gaussLinComb Gdec (F_i i) (t_i i) p.2 : ℂ))) := by
      rw [ae_all_iff]
      intro i
      have hgi_ae : ((g_sub i : Lp ℂ 2 μ) : Z × Xdec → ℂ) =ᵐ[μ] g_raw i := by
        rw [hg_toLp i]; exact (hung_lp (g_raw i) (hg_raw i)).coeFn_toLp
      filter_upwards [Lp.coeFn_smul (c i) (g_sub i : Lp ℂ 2 μ), hgi_ae] with p hp1 hp2
      rw [hp1, Pi.smul_apply, hp2, hg_raw_eq i, smul_eq_mul]
    filter_upwards [h1, h2] with p hps hpi
    rw [hps, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hpi i
  have hae_final : ((diff_u - (condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ) : Lp ℂ 2 μ) : Z × Xdec → ℂ) =ᵐ[μ]
      fun p => h p - ∑ i : Fin n, coeff i * gs i p := by
    have hce_diff : ((condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ) : Z × Xdec → ℂ) =ᵐ[μ]
        ((condExpL2 ℂ ℂ hm_le uh : Lp ℂ 2 μ) : Z × Xdec → ℂ) -
        ((condExpL2 ℂ ℂ hm_le (∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ)) : Lp ℂ 2 μ) : Z × Xdec → ℂ) := by
      dsimp only [diff_u]
      rw [map_sub, AddSubgroupClass.coe_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [Lp.coeFn_sub diff_u (condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ),
      Lp.coeFn_sub uh (∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μ)),
      hh_lp.coeFn_toLp, hsum_fn, hce_diff, hce_uh, hce_sum]
      with p hsub1 hsub2 huh_p hsum_p hced hceu hces
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, huh_p, hsum_p, hced, Pi.sub_apply,
      hceu, Pi.zero_apply, hces]
    dsimp [coeff, gs, gaussCenteredExp]
    have hrew : ∑ i : Fin n, (2 : ℂ) * c i *
        ((A_i i).indicator (fun _ => (1 : ℂ)) p.1 *
          ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (gaussLinComb Gdec (F_i i) (t_i i) p.2 : ℂ)) -
            gaussCharConst Gdec (F_i i) (t_i i)))) =
        (∑ i : Fin n, c i * ((A_i i).indicator (fun _ => (1 : ℂ)) p.1 *
          Complex.exp (Complex.I * (gaussLinComb Gdec (F_i i) (t_i i) p.2 : ℂ)))) -
        (∑ i : Fin n, c i * (gaussCharConst Gdec (F_i i) (t_i i) *
          (A_i i).indicator (fun _ => (1 : ℂ)) p.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    ring
  let v_final : Lp ℂ 2 μ := diff_u - (condExpL2 ℂ ℂ hm_le diff_u : Lp ℂ 2 μ)
  have hint_norm_sq : ∫ p, ‖h p - ∑ i : Fin n, coeff i * gs i p‖ ^ 2 ∂μ = ‖v_final‖ ^ 2 := by
    have hcongr : ∫ p, ‖h p - ∑ i : Fin n, coeff i * gs i p‖ ^ 2 ∂μ =
        ∫ p, ‖(v_final : Z × Xdec → ℂ) p‖ ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_final] with p hp using by rw [hp]
    rw [hcongr]
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ) v_final v_final
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    change ∫ p, ‖(v_final : Z × Xdec → ℂ) p‖ ^ 2 ∂μ =
      (∫ p, inner ℂ ((v_final : Z × Xdec → ℂ) p) ((v_final : Z × Xdec → ℂ) p) ∂μ).re
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner v_final v_final)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hint_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2

end GaussianExponentialHelpers

/-! ### Section 2: Shared PET-box separation, lacunary summability, and maximal transfer helpers -/

section SharedPETHelpers

private def vertexMvPolyG {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (p : (Fin L → Bool) × Fin S_card) : MvPolyVec r (P + L) :=
  fun coord =>
    MvPolynomial.rename (Fin.castAdd L) (c p.2 coord) +
      ∑ a : Fin L,
        if p.1 a then MvPolynomial.X (Fin.natAdd P a) * MvPolynomial.rename (Fin.castAdd L) (R a coord)
        else 0

private lemma eval_vertexMvPolyG {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (p : (Fin L → Bool) × Fin S_card) (y : Fin P → ℤ) (u : Fin L → ℤ) :
    evalMvPolyVec (vertexMvPolyG R c p) (appendVec y u) =
      evalMvPolyVec (c p.2) y +
        ∑ a : Fin L, if p.1 a then u a • evalMvPolyVec (R a) y else 0 := by
  ext coord
  simp only [evalMvPolyVec, vertexMvPolyG, Pi.add_apply, Finset.sum_apply, map_add, map_sum,
    MvPolynomial.eval_rename]
  have hcomp : appendVec y u ∘ Fin.castAdd L = y := by ext i; simp [appendVec]
  rw [hcomp]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [evalMvPolyVec, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, hcomp, appendVec,
      Pi.smul_apply]
  · simp

private lemma vertexMvPolyG_diff_exists_deg_pos {r P L S_card : ℕ}
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (hR : ∀ a, R a ≠ 0)
    (hc : ∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η'))
    {p p' : (Fin L → Bool) × Fin S_card} (hne : p ≠ p') :
    ∃ coord : Fin r,
      (vertexMvPolyG R c p - vertexMvPolyG R c p') coord ≠ 0 ∧
      1 ≤ ((vertexMvPolyG R c p - vertexMvPolyG R c p') coord).totalDegree := by
  by_cases hε : p.1 = p'.1
  · have hη : p.2 ≠ p'.2 := fun h => hne (Prod.ext hε h)
    have hdeg := hc p.2 p'.2 hη
    unfold degMvPolyVec at hdeg
    have hex : ∃ coord : Fin r, 1 ≤ ((c p.2 - c p'.2) coord).totalDegree := by
      by_contra hall; push Not at hall
      have hle : Finset.univ.sup (fun coord : Fin r => ((c p.2 - c p'.2) coord).totalDegree) ≤ 0 :=
        Finset.sup_le fun coord _ => (Nat.lt_one_iff.mp (hall coord)).le
      omega
    rcases hex with ⟨coord, hcoord⟩
    have hsub : (vertexMvPolyG R c p - vertexMvPolyG R c p') coord =
        MvPolynomial.rename (Fin.castAdd L) ((c p.2 - c p'.2) coord) := by
      change vertexMvPolyG R c p coord - vertexMvPolyG R c p' coord = _
      simp [vertexMvPolyG, hε, map_sub]
    refine ⟨coord, ?_, ?_⟩
    · rw [hsub]
      have hne0 : (c p.2 - c p'.2) coord ≠ 0 := by
        intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hcoord; omega
      intro h0
      exact hne0 (MvPolynomial.rename_injective _ (Fin.castAdd_injective P L) (by simpa using h0))
    · rw [hsub]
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
        have hsum : (m.mapDomain (Fin.castAdd L)).sum (fun _ e => e) = m.sum (fun _ e => e) :=
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
        rwa [← hsum]
      omega
  · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hε
    have hex_c : ∃ coord : Fin r, R a₀ coord ≠ 0 := by
      by_contra hall; push Not at hall; exact hR a₀ (funext hall)
    rcases hex_c with ⟨coord, hRne⟩
    rcases MvPolynomial.support_nonempty.mpr hRne with ⟨m, hm⟩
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
          simp at this; omega
        omega
      have h0 : d.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨i, hi⟩
        have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
        simp at this; omega
      rw [hd] at h0; omega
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
            simp at this; omega
          omega
        have h0 : d.mapDomain (Fin.castAdd L) (Fin.natAdd P a₀) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          have : (Fin.castAdd L i).val = (Fin.natAdd P a₀).val := congrArg Fin.val hi
          simp at this; omega
        rw [hd] at h0; omega
      · rfl
    have hcoeff_same : ∀ q : MvPolynomial (Fin P) ℤ,
        (MvPolynomial.X (Fin.natAdd P a₀) * MvPolynomial.rename (Fin.castAdd L) q).coeff m' =
          q.coeff m := by
      intro q
      rw [MvPolynomial.coeff_X_mul']
      have hmem : Fin.natAdd P a₀ ∈ m'.support :=
        Finsupp.mem_support_iff.mpr (by simp only [m', add_apply, Finsupp.single_eq_same]; omega)
      rw [ite_eq_left_iff.mpr fun h => absurd hmem h]
      have hsub : m' - Finsupp.single (Fin.natAdd P a₀) 1 = m.mapDomain (Fin.castAdd L) := by
        simp [m']
      rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective P L)]
    have hcoeff_eval : ∀ q_p : (Fin L → Bool) × Fin S_card,
        (vertexMvPolyG R c q_p coord).coeff m' =
          if q_p.1 a₀ then (R a₀ coord).coeff m else 0 := by
      intro q_p
      change (MvPolynomial.rename (Fin.castAdd L) (c q_p.2 coord) +
        ∑ a : Fin L, if q_p.1 a then
          MvPolynomial.X (Fin.natAdd P a) * MvPolynomial.rename (Fin.castAdd L) (R a coord)
        else 0).coeff m' = _
      rw [AddMonoidAlgebra.coeff_add, add_apply, hcoeff_castAdd, zero_add,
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
    have hcoeff_diff : ((vertexMvPolyG R c p - vertexMvPolyG R c p') coord).coeff m' ≠ 0 := by
      change (vertexMvPolyG R c p coord - vertexMvPolyG R c p' coord).coeff m' ≠ 0
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, hcoeff_eval p, hcoeff_eval p']
      cases hp1 : p.1 a₀ <;> cases hp2 : p'.1 a₀
      · exact absurd (hp1.trans hp2.symm) ha₀
      · simp [hm]
      · simp [hm]
      · exact absurd (hp1.trans hp2.symm) ha₀
    refine ⟨coord, ?_, ?_⟩
    · intro h0; rw [h0] at hcoeff_diff; exact hcoeff_diff rfl
    · have hm'_mem : m' ∈ ((vertexMvPolyG R c p - vertexMvPolyG R c p') coord).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff_diff
      have hle : m'.sum (fun _ e => e) ≤
          ((vertexMvPolyG R c p - vertexMvPolyG R c p') coord).totalDegree :=
        Finset.le_sup (f := fun s : Fin (P + L) →₀ ℕ => s.sum fun _ e => e) hm'_mem
      have hpos : m' (Fin.natAdd P a₀) ≤ m'.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun i => m' i) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr (by simp only [m', add_apply, Finsupp.single_eq_same]; omega))
      have hge1 : 1 ≤ m' (Fin.natAdd P a₀) := by
        simp only [m', add_apply, Finsupp.single_eq_same]; omega
      omega

private lemma boxProd_expand_productG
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
  rw [conjPow_prod_local]
  refine Finset.prod_congr rfl fun η _ => ?_
  rw [conjPow_conjPow_local, ← T.act_add]

/-- Generic PET-box separation sum bound against any monotonically non-increasing decay profile
`φ_dec : ℕ → ℝ` (`0 ≤ φ_dec`) satisfying `‖∫ ∏_{v ∈ F} ...‖ ≤ φ_dec (minInfSep F)`. -/
private lemma box_separation_sum_bound_profile
    {r P L S_card : ℕ} (hL : 1 ≤ L) (hS : 1 ≤ S_card)
    {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
    (TX : ZrAction r X μX)
    (R : Fin L → MvPolyVec r P) (c : Fin S_card → MvPolyVec r P)
    (tau : Fin S_card → ℕ)
    (hR : ∀ a, R a ≠ 0)
    (hc : ∀ η η', η ≠ η' → 1 ≤ degMvPolyVec (c η - c η'))
    (g : X → ℂ) (hgb : ∀ x, ‖g x‖ ≤ 1)
    (φ_dec : ℝ → ℝ) (hφ_nn : ∀ t, 0 ≤ t → 0 ≤ φ_dec t)
    (hφ_anti : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → φ_dec t₂ ≤ φ_dec t₁)
    (hqmix : ∀ (F : Finset (Fin r → ℤ)),
      F.card = 2 ^ L * S_card → ∀ (ε_v : (Fin r → ℤ) → ℕ),
        ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖
          ≤ φ_dec (minInfSep F : ℝ)) :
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
          (2 * (N : ℝ)) ^ (P + L) * φ_dec (Real.sqrt (N : ℝ)) := by
  let Vert := (Fin L → Bool) × Fin S_card
  let pairs := (Finset.univ : Finset Vert).offDiag
  choose coord_of hcoord_ne hcoord_deg using fun (q : Vert × Vert) (hq : q ∈ pairs) =>
    vertexMvPolyG_diff_exists_deg_pos R c hR hc (Finset.mem_offDiag.mp hq).2.2
  let D_sum : ℝ := ∑ q ∈ pairs.attach,
    3 * (((vertexMvPolyG R c q.1.1 - vertexMvPolyG R c q.1.2) (coord_of q.1 q.2)).totalDegree : ℝ) *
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
        |((MvPolynomial.eval z ((vertexMvPolyG R c q.1.1 - vertexMvPolyG R c q.1.2)
          (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)
  have hbad_card : (bad.card : ℝ) ≤ D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := by
    have h1_nat : bad.card ≤ ∑ q ∈ pairs.attach,
        (boxPL.filter fun z =>
          |((MvPolynomial.eval z ((vertexMvPolyG R c q.1.1 - vertexMvPolyG R c q.1.2)
            (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)).card :=
      Finset.card_biUnion_le
    have h1 : (bad.card : ℝ) ≤ ∑ q ∈ pairs.attach,
        ((boxPL.filter fun z =>
          |((MvPolynomial.eval z ((vertexMvPolyG R c q.1.1 - vertexMvPolyG R c q.1.2)
            (coord_of q.1 q.2)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)).card : ℝ) := by
      exact_mod_cast h1_nat
    refine le_trans h1 ?_
    have hB1 : 1 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg N)]
      exact_mod_cast hN1
    calc ∑ q ∈ pairs.attach, ((boxPL.filter _).card : ℝ)
      _ ≤ ∑ q ∈ pairs.attach,
            3 * (((vertexMvPolyG R c q.1.1 - vertexMvPolyG R c q.1.2) (coord_of q.1 q.2)).totalDegree : ℝ) *
              ((2 * N : ℝ) ^ (P + L - 1)) * Real.sqrt (N : ℝ) :=
          Finset.sum_le_sum fun q _ =>
            lemma_8_c_small_value_count hPL1 _ (hcoord_ne q.1 q.2) (hcoord_deg q.1 q.2) N hN1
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
      (g (TX.act (evalMvPolyVec (vertexMvPolyG R c p) z) x)) ∂μX‖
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
    rw [boxProd_expand_productG]
    refine Finset.prod_congr rfl fun p _ => by rw [eval_vertexMvPolyG]
  rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not S_PL (fun z => z ∈ bad)]
  have hterm_le1 : ∀ z, term z ≤ 1 := by
    intro z
    calc term z
      _ ≤ ∫ x, ‖∏ p : Vert, conjPow (boolCard p.1 + tau p.2)
            (g (TX.act (evalMvPolyVec (vertexMvPolyG R c p) z) x))‖ ∂μX :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _x, (1 : ℝ) ∂μX := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const 1) (Eventually.of_forall fun x => ?_)
          dsimp only; rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => by
            rw [norm_conjPow_local]; exact hgb _
      _ = 1 := by simp
  have hbad_sum : ∑ z ∈ S_PL.filter (fun z => z ∈ bad), term z ≤
      D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := by
    calc ∑ z ∈ S_PL.filter (fun z => z ∈ bad), term z
      _ ≤ ∑ _z ∈ S_PL.filter (fun z => z ∈ bad), (1 : ℝ) := Finset.sum_le_sum fun z _ => hterm_le1 z
      _ = ((S_PL.filter (fun z => z ∈ bad)).card : ℝ) := by simp
      _ ≤ (bad.card : ℝ) := by
          exact_mod_cast Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ D_sum * (N : ℝ) ^ (P + L - 1) * Real.sqrt (N : ℝ) := hbad_card
  have hgood_sum : ∑ z ∈ S_PL.filter (fun z => z ∉ bad), term z ≤
      (2 * (N : ℝ)) ^ (P + L) * φ_dec (Real.sqrt (N : ℝ)) := by
    have hgood_term : ∀ z ∈ S_PL.filter (fun z => z ∉ bad),
        term z ≤ φ_dec (Real.sqrt (N : ℝ)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      have hz_box : z ∈ boxPL := hSPL_sub hz.1
      have hsep : ∀ p p' : Vert, p ≠ p' →
          Real.sqrt (N : ℝ) ≤ (vecInfNorm (evalMvPolyVec (vertexMvPolyG R c p) z -
            evalMvPolyVec (vertexMvPolyG R c p') z) : ℝ) := by
        intro p p' hpp'
        have hq : (p, p') ∈ pairs :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hpp'⟩
        have hnot : z ∉ boxPL.filter (fun w =>
            |((MvPolynomial.eval w ((vertexMvPolyG R c p - vertexMvPolyG R c p')
              (coord_of (p, p') hq)) : ℤ) : ℝ)| < Real.sqrt (N : ℝ)) :=
          fun hmem => hz.2 (Finset.mem_biUnion.mpr ⟨⟨(p, p'), hq⟩, Finset.mem_attach _ _, hmem⟩)
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        have hge := hnot hz_box
        have hcoord_le : ((MvPolynomial.eval z ((vertexMvPolyG R c p - vertexMvPolyG R c p')
              (coord_of (p, p') hq))).natAbs : ℕ) ≤
            vecInfNorm (evalMvPolyVec (vertexMvPolyG R c p) z -
              evalMvPolyVec (vertexMvPolyG R c p') z) := by
          have hev : MvPolynomial.eval z ((vertexMvPolyG R c p - vertexMvPolyG R c p')
              (coord_of (p, p') hq)) =
              (evalMvPolyVec (vertexMvPolyG R c p) z -
                evalMvPolyVec (vertexMvPolyG R c p') z) (coord_of (p, p') hq) := by
            simp [evalMvPolyVec]
          rw [hev]
          exact Finset.le_sup (f := fun cc => ((evalMvPolyVec (vertexMvPolyG R c p) z -
            evalMvPolyVec (vertexMvPolyG R c p') z) cc).natAbs) (Finset.mem_univ _)
        have hnat_eq : |((MvPolynomial.eval z ((vertexMvPolyG R c p - vertexMvPolyG R c p')
              (coord_of (p, p') hq)) : ℤ) : ℝ)| =
            ((MvPolynomial.eval z ((vertexMvPolyG R c p - vertexMvPolyG R c p')
              (coord_of (p, p') hq))).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hnat_eq] at hge
        exact le_trans hge (by exact_mod_cast hcoord_le)
      let Vmap : Vert → (Fin r → ℤ) := fun p => evalMvPolyVec (vertexMvPolyG R c p) z
      have hVinj : Function.Injective Vmap := by
        intro p p' hEq
        by_contra hne
        have hge := hsep p p' hne
        have h0 : vecInfNorm (Vmap p - Vmap p') = 0 := by rw [hEq, sub_self]; simp [vecInfNorm]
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
        rcases Finset.one_lt_card.mp (by omega : 1 < F.card) with ⟨a, ha, b, hb, hab⟩
        have himg_ne : (F.offDiag.image (fun p => vecInfNorm (p.1 - p.2))).Nonempty :=
          ⟨vecInfNorm (a - b), Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩
        obtain ⟨m, hm⟩ := Finset.min_of_nonempty himg_ne
        have hmin_eq : minInfSep F = m := by unfold minInfSep; rw [hm]; rfl
        rw [hmin_eq]
        rcases Finset.mem_image.mp (Finset.mem_of_min hm) with ⟨⟨v₁, v₂⟩, hv, rfl⟩
        rw [Finset.mem_offDiag] at hv
        rcases Finset.mem_image.mp hv.1 with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hv.2.1 with ⟨p₂, _, rfl⟩
        exact hsep p₁ p₂ (fun h => hv.2.2 (congrArg Vmap h))
      let ε_v : (Fin r → ℤ) → ℕ := fun v =>
        if h : ∃ p : Vert, Vmap p = v then boolCard h.choose.1 + tau h.choose.2 else 0
      have hterm_eq : term z = ‖∫ x, ∏ v ∈ F, conjPow (ε_v v) (g (TX.act v x)) ∂μX‖ := by
        dsimp only [term]
        congr 2; ext x
        rw [Finset.prod_image (fun a _ b _ h => hVinj h)]
        refine Finset.prod_congr rfl fun p _ => ?_
        have hex : ∃ q : Vert, Vmap q = Vmap p := ⟨p, rfl⟩
        have hch : hex.choose = p := hVinj hex.choose_spec
        simp only [ε_v, dite_eq_left_iff.mpr fun h => absurd hex h, hch, Vmap]
      rw [hterm_eq]
      exact (hqmix F hFcard ε_v).trans (hφ_anti _ _ (Real.sqrt_nonneg _) hFmin)
    calc ∑ z ∈ S_PL.filter (fun z => z ∉ bad), term z
      _ ≤ ∑ _z ∈ S_PL.filter (fun z => z ∉ bad), φ_dec (Real.sqrt (N : ℝ)) :=
          Finset.sum_le_sum hgood_term
      _ = ((S_PL.filter (fun z => z ∉ bad)).card : ℝ) * φ_dec (Real.sqrt (N : ℝ)) := by simp
      _ ≤ (2 * (N : ℝ)) ^ (P + L) * φ_dec (Real.sqrt (N : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hφ_nn _ (Real.sqrt_nonneg _))
          have hcard_le : (S_PL.filter (fun z => z ∉ bad)).card ≤ (2 * N) ^ (P + L) := by
            calc (S_PL.filter (fun z => z ∉ bad)).card
              _ ≤ S_PL.card := Finset.card_filter_le _ _
              _ ≤ boxPL.card := Finset.card_le_card hSPL_sub
              _ = (Finset.Ioo (-(N : ℤ)) (N : ℤ)).card ^ (P + L) := by
                  simp [boxPL, Fintype.card_piFinset]
              _ ≤ (2 * N) ^ (P + L) := by
                  refine Nat.pow_le_pow_left ?_ _
                  rw [Int.card_Ioo]
                  omega
          exact_mod_cast hcard_le
  exact add_le_add hbad_sum hgood_sum

private lemma rpow_add_le_add_rpowG {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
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

private lemma summable_lacunary_pow_negG {η : ℚ} (hη0 : 0 < η) {θ : ℝ} (hθ : 0 < θ) :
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

private lemma summable_lacunary_log_pow_negG {η : ℚ} (hη0 : 0 < η) {γ : ℝ} (hγ : 1 < γ) :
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
      have := Real.sqrt_le_sqrt hlow; linarith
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

private lemma unitary_entry_norm_le_oneG {d0 : ℕ}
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

private lemma twistedPolyProd_norm_le_oneG
    {X : Type*} [MeasurableSpace X] {r k : ℕ} {μ : Measure X}
    (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l))
    (f : Fin k → X → ℂ) (hfb : ∀ m x, ‖f m x‖ ≤ 1) (x : X) (n : ℤ) :
    ‖twistedPolyProd T P l optA f x n‖ ≤ 1 := by
  have hpoly : ‖polyProd T.act P f x n‖ ≤ 1 := by
    unfold polyProd; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ => hfb m _
  cases optA with
  | none => exact hpoly
  | some C =>
    simp only [twistedPolyProd, norm_mul]
    have hU := unitary_entry_norm_le_oneG
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n) (T.act (evalPolyVec (P C.j) n) x))
      C.a C.b
    calc _ ≤ 1 * 1 := mul_le_mul hU hpoly (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma twistedPolyProd_sub_norm_leG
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
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun m hm => hb m (Finset.ne_of_mem_erase hm) _)
    exact mul_le_of_le_one_right (norm_nonneg _) hrest_le
  cases optA with
  | none => exact hpoly_sub
  | some C =>
    simp only [twistedPolyProd, ← mul_sub, norm_mul]
    have hU := unitary_entry_norm_le_oneG
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n) (T.act (evalPolyVec (P C.j) n) x))
      C.a C.b
    calc _ ≤ 1 * ‖f₁ l (T.act (evalPolyVec (P l) n) x) - f₂ l (T.act (evalPolyVec (P l) n) x)‖ :=
          mul_le_mul hU hpoly_sub (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

private lemma measurable_cocycleNat_entryG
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
    have hent : Measurable (fun M : Matrix (Fin d0) (Fin d0) ℂ => M a c) :=
      (measurable_pi_apply c).comp (measurable_pi_apply a)
    exact (hent.comp (measurable_subtypeVal.comp (hA.comp (hR.iterate m)))).mul
      (measurable_cocycleNat_entryG hR hA m c b)

private lemma measurable_cocycleInt_entryG
    {X : Type*} [MeasurableSpace X] {d0 : ℕ} {R R_inv : X → X}
    (hR : Measurable R) (hR_inv : Measurable R_inv)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (k : ℤ) (a b : Fin d0) :
    Measurable (fun x => (cocycleInt R R_inv A k x).1 a b) := by
  cases k with
  | ofNat m => exact measurable_cocycleNat_entryG hR hA m a b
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
      ((measurable_cocycleNat_entryG hR hA (m + 1) b a).comp (hR_inv.iterate (m + 1)))

private lemma measurable_twistedPolyProdG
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
    exact ((measurable_cocycleInt_entryG (T.mp C.v).measurable (T.mp (-C.v)).measurable
      C.hA (C.q.eval n) C.a C.b).comp (T.mp (evalPolyVec (P C.j) n)).measurable).mul hpoly

lemma ae_tendsto_zero_of_maximal_L2G
    (hMST : MSTMaximalInput)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) (T : ZrAction r X μ) (P : PolyVec r)
    (h : ℕ → X → ℝ) (hm : ∀ j, Measurable (h j))
    (hL2 : ∀ j, ∫ x, (h j x) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ j) ^ 2)
    (hint : ∀ j, Integrable (fun x => (h j x) ^ 2) μ) :
    ∀ᵐ x ∂μ,
      Summable (fun j : ℕ =>
        ⨆ (N : ℕ) (_ : 1 ≤ N),
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            |h j (T.act (evalPolyVec P n) x)|) ∧
      (∀ ε > 0, ∃ J : ℕ, ∀ (N : ℕ), 1 ≤ N →
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h J (T.act (evalPolyVec P n) x)| < ε) := by
  obtain ⟨C, hCpos, hC⟩ := lemma_7_d_maximal_transfer hMST hr (degPolyVec P)
  let M_enn : ℕ → X → ℝ≥0∞ := fun j x =>
    ⨆ (N : ℕ) (_ : 1 ≤ N),
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |h j (T.act (evalPolyVec P n) x)|)
  have hM_meas : ∀ j, Measurable (M_enn j) := by
    intro j
    refine Measurable.iSup fun N => Measurable.iSup fun _ => ?_
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_))
    exact ((hm j).comp (T.mp (evalPolyVec P n)).measurable).abs
  have hM_l2 : ∀ j : ℕ, ∫⁻ x, (M_enn j x) ^ 2 ∂μ ≤ ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) := by
    intro j
    let hc : X → ℂ := fun x => (h j x : ℂ)
    have hcm : Measurable hc := Complex.continuous_ofReal.measurable.comp (hm j)
    have hclp : MemLp hc 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hcm.aestronglyMeasurable]
      simpa [hc, Complex.norm_real] using hint j
    have hmax := hC T P le_rfl hc hcm hclp
    have hmax_eq : ∫⁻ x, (M_enn j x) ^ 2 ∂μ =
        ∫⁻ x, (⨆ (N : ℕ) (_ : 1 ≤ N), ENNReal.ofReal ((N : ℝ)⁻¹ *
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖hc (T.act (evalPolyVec P n) x)‖)) ^ 2 ∂μ := by
      refine lintegral_congr fun x => ?_
      congr 1; simp [M_enn, hc, Complex.norm_real]
    have hint_eq : ∫ x, ‖hc x‖ ^ 2 ∂μ = ∫ x, (h j x) ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [hc, Complex.norm_real])
    rw [← hmax_eq, hint_eq] at hmax
    exact hmax.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL2 j) (sq_nonneg C)))
  -- Bound `∫⁻ x, M_enn j x ∂μ ≤ ENNReal.ofReal (C * (1/2)^j)` via `a ≤ (1/2)*(r + a^2/r)`
  have hM_l1 : ∀ j : ℕ, ∫⁻ x, M_enn j x ∂μ ≤ ENNReal.ofReal (C * (1 / 2 : ℝ) ^ j) := by
    intro j
    let r_j : ℝ := C * (1 / 2 : ℝ) ^ j
    have hr_pos : 0 < r_j := by dsimp [r_j]; positivity
    let r_enn : ℝ≥0∞ := ENNReal.ofReal r_j
    have hr_ne0 : r_enn ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hr_top : r_enn ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpt : ∀ x : X, 2 * r_enn * M_enn j x ≤ r_enn ^ 2 + (M_enn j x) ^ 2 := by
      intro x
      by_cases htop : M_enn j x = ⊤
      · simp [htop]
      · let m : ℝ := (M_enn j x).toReal
        have hm_eq : M_enn j x = ENNReal.ofReal m := (ENNReal.ofReal_toReal htop).symm
        have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
        rw [hm_eq]
        dsimp only [r_enn]
        have hlhs : 2 * ENNReal.ofReal r_j * ENNReal.ofReal m = ENNReal.ofReal (2 * r_j * m) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by positivity)]
        have hrhs : (ENNReal.ofReal r_j) ^ 2 + (ENNReal.ofReal m) ^ 2 =
            ENNReal.ofReal (r_j ^ 2 + m ^ 2) := by
          rw [← ENNReal.ofReal_pow hr_pos.le 2, ← ENNReal.ofReal_pow hm_nn 2,
            ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        rw [hlhs, hrhs]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (r_j - m)])
    have hlint :
        ∫⁻ x, 2 * r_enn * M_enn j x ∂μ ≤ ∫⁻ x, (r_enn ^ 2 + (M_enn j x) ^ 2) ∂μ :=
      lintegral_mono hpt
    rw [lintegral_const_mul _ (hM_meas j), lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one] at hlint
    have hr2 : r_enn ^ 2 = ENNReal.ofReal (C ^ 2 * ((1 / 2 : ℝ) ^ j) ^ 2) := by
      dsimp [r_enn, r_j]
      rw [← ENNReal.ofReal_pow hr_pos.le 2]
      congr 1; ring
    have hbound2 : 2 * r_enn * ∫⁻ x, M_enn j x ∂μ ≤ 2 * r_enn * r_enn := by
      refine hlint.trans ?_
      have h1 : r_enn ^ 2 + ∫⁻ x, (M_enn j x) ^ 2 ∂μ ≤ r_enn ^ 2 + r_enn ^ 2 := by
        have h2 := hM_l2 j
        rw [← hr2] at h2
        exact add_le_add le_rfl h2
      refine h1.trans_eq ?_
      rw [sq, two_mul, add_mul]
    have h2r_ne0 : 2 * r_enn ≠ 0 := mul_ne_zero (by norm_num) hr_ne0
    have h2r_top : 2 * r_enn ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hr_top
    have hcancel : (2 * r_enn)⁻¹ * (2 * r_enn * ∫⁻ x, M_enn j x ∂μ) ≤
        (2 * r_enn)⁻¹ * (2 * r_enn * r_enn) :=
      mul_le_mul_of_nonneg_left hbound2 bot_le
    rwa [← mul_assoc, ENNReal.inv_mul_cancel h2r_ne0 h2r_top, one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel h2r_ne0 h2r_top, one_mul] at hcancel
  have htsum_lt : ∫⁻ x, (∑' j : ℕ, M_enn j x) ∂μ < ⊤ := by
    rw [lintegral_tsum fun j => (hM_meas j).aemeasurable]
    refine lt_of_le_of_lt
      (Summable.tsum_le_tsum hM_l1 CompleteLattice.summable CompleteLattice.summable) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C)]
    exact ENNReal.ofReal_lt_top
  have htsum_meas : Measurable (fun x => ∑' j : ℕ, M_enn j x) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun j _ => hM_meas j
  filter_upwards [ae_lt_top htsum_meas htsum_lt.ne] with x hx_fin
  have hM_fin : ∀ j : ℕ, M_enn j x < ⊤ := fun j =>
    lt_of_le_of_lt (le_tsum (fun k => M_enn k x) j) hx_fin
  have hsum_toReal : Summable (fun j => (M_enn j x).toReal) :=
    ENNReal.summable_toReal hx_fin.ne
  have hsup_eq : ∀ j : ℕ,
      (⨆ (N : ℕ) (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h j (T.act (evalPolyVec P n) x)|) = (M_enn j x).toReal := by
    intro j
    let A_N : ℕ → ℝ := fun N =>
      if 1 ≤ N then
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |h j (T.act (evalPolyVec P n) x)|
      else 0
    have hA_nn : ∀ N, 0 ≤ A_N N := by
      intro N; dsimp [A_N]; split_ifs
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · exact le_rfl
    have hA_le : ∀ N, A_N N ≤ (M_enn j x).toReal := by
      intro N; dsimp [A_N]; split_ifs with hN1
      · have h1 : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            |h j (T.act (evalPolyVec P n) x)|) ≤ M_enn j x :=
          le_iSup₂_of_le N hN1 le_rfl
        exact (ENNReal.ofReal_le_iff_le_toReal (hM_fin j).ne).mp h1
      · exact ENNReal.toReal_nonneg
    have hbdd : BddAbove (Set.range A_N) := ⟨(M_enn j x).toReal, by rintro _ ⟨N, rfl⟩; exact hA_le N⟩
    have hciSup_eq : (⨆ (N : ℕ) (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h j (T.act (evalPolyVec P n) x)|) = ⨆ N : ℕ, A_N N := by
      apply le_antisymm
      · refine ciSup_le fun N => ?_
        by_cases hN1 : 1 ≤ N
        · rw [ciSup_pos hN1]
          have hAN : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              |h j (T.act (evalPolyVec P n) x)| = A_N N := by simp [A_N, hN1]
          rw [hAN]
          exact le_ciSup hbdd N
        · have hempty : IsEmpty (1 ≤ N) := ⟨hN1⟩
          rw [Real.iSup_of_isEmpty]
          exact (hA_nn 0).trans (le_ciSup hbdd 0)
      · refine ciSup_le fun N => ?_
        dsimp [A_N]
        split_ifs with hN1
        · refine le_trans ?_ (le_ciSup (f := fun M : ℕ => ⨆ (_ : 1 ≤ M),
            (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), |h j (T.act (evalPolyVec P n) x)|)
            ⟨(M_enn j x).toReal, by
              rintro _ ⟨M, rfl⟩
              dsimp only
              by_cases hM1 : 1 ≤ M
              · rw [ciSup_pos hM1]; simpa [A_N, hM1] using hA_le M
              · have : IsEmpty (1 ≤ M) := ⟨hM1⟩
                rw [Real.iSup_of_isEmpty]; exact ENNReal.toReal_nonneg⟩ N)
          rw [ciSup_pos hN1]
        · exact (hA_nn 1).trans (by
            have h1 : A_N 1 ≤ ⨆ (M : ℕ) (_ : 1 ≤ M),
                (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), |h j (T.act (evalPolyVec P n) x)| := by
              refine le_trans ?_ (le_ciSup (f := fun M : ℕ => ⨆ (_ : 1 ≤ M),
                (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), |h j (T.act (evalPolyVec P n) x)|)
                ⟨(M_enn j x).toReal, by
                  rintro _ ⟨M, rfl⟩
                  dsimp only
                  by_cases hM1 : 1 ≤ M
                  · rw [ciSup_pos hM1]; simpa [A_N, hM1] using hA_le M
                  · have : IsEmpty (1 ≤ M) := ⟨hM1⟩
                    rw [Real.iSup_of_isEmpty]; exact ENNReal.toReal_nonneg⟩ 1)
              rw [ciSup_pos le_rfl]; simp [A_N]
            exact h1)
    rw [hciSup_eq]
    apply le_antisymm
    · exact ciSup_le hA_le
    · have hle_ofReal : M_enn j x ≤ ENNReal.ofReal (⨆ N : ℕ, A_N N) := by
        refine iSup₂_le fun N hN1 => ENNReal.ofReal_le_ofReal ?_
        have : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            |h j (T.act (evalPolyVec P n) x)| = A_N N := by simp [A_N, hN1]
        rw [this]
        exact le_ciSup hbdd N
      have hsup_nn : 0 ≤ ⨆ N : ℕ, A_N N := (hA_nn 0).trans (le_ciSup hbdd 0)
      simpa [ENNReal.toReal_ofReal hsup_nn] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal
  have hsum_x : Summable (fun j : ℕ =>
      ⨆ (N : ℕ) (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |h j (T.act (evalPolyVec P n) x)|) :=
    hsum_toReal.congr fun j => (hsup_eq j).symm
  refine ⟨hsum_x, fun ε hε => ?_⟩
  have htend := hsum_toReal.tendsto_atTop_zero
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨J, fun N hN1 => ?_⟩
  have hlt := hJ J le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
  have hle_M : ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      |h J (T.act (evalPolyVec P n) x)|) ≤ M_enn J x := le_iSup₂_of_le N hN1 le_rfl
  exact lt_of_le_of_lt ((ENNReal.ofReal_le_iff_le_toReal (hM_fin J).ne).mp hle_M) hlt

end SharedPETHelpers

/-! ### Section 3: Proof of Theorem 5(b)(i) (Logarithmic spectral decay) -/

/-- Theorem 5(b)(i): Unweighted a.e. single-slot vanishing for stationary real Gaussian `ℤ^r`-actions
under logarithmic spectral decay `|σ̂_dec(w)| ≤ C (log (2 + ‖w‖_∞))^{-α}` with `α > 2^M / |S^*|`,
where `(M, L, |S^*|) = petParamsL2 ...` comes directly from Theorem 1(a)/(d) (zero `hPET` hypothesis). -/
theorem theorem_5_b_i_gaussian_log_decay
    (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {Z Xdec Y : Type} [mZ : MeasurableSpace Z] [MeasurableSpace Xdec] [MeasurableSpace Y]
    {μZ : Measure Z} {μdec : Measure Xdec} {μY : Measure Y}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec] [IsProbabilityMeasure μY]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (TY : ZrAction r Y μY) (π : Y → Z × Xdec)
    (hπ : IsCommutingExtension (prodZrAction TZ Gdec.T) TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (C_spec α : ℝ) (hC_spec : 0 < C_spec)
    (hα : let (M, _, S_card) := petParamsL2 hr hk P l hPl hdiff optA
          (2 : ℝ) ^ M / (S_card : ℝ) < α)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (Real.log (2 + (vecInfNorm w : ℝ))) ^ (-α))
    (f : Fin k → Y → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μY)
    (ft : Z × Xdec → ℂ) (hft : MemLp ft ⊤ (μZ.prod μdec))
    (hfl_eq : ∀ y, f l y = ft (π y))
    (hft_cond : (μZ.prod μdec)[ft | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0) :
    ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f y))
        atTop (𝓝 0) := by
  let TX := prodZrAction TZ Gdec.T
  have hspec := petParamsL2_spec hr hk P l hPl hdiff TX TY π hπ optA
  rcases hparams : petParamsL2 hr hk P l hPl hdiff optA with ⟨M, L, S_card⟩
  rw [hparams] at hspec hα
  rcases hspec with ⟨hL, hS, R, c, tau, C_P, hCP_pos, hR_ne, hc_deg, hPET_bound⟩
  dsimp only at hα
  have hS_pos : (0 : ℝ) < (S_card : ℝ) := Nat.cast_pos.mpr hS
  have hα_pos : 0 < α := lt_trans (by positivity) hα
  let K : ℕ := 2 ^ L * S_card
  have h2L_even : 2 ^ L = 2 * 2 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
  have hK_half : K / 2 = 2 ^ (L - 1) * S_card := by
    dsimp [K]; rw [h2L_even, mul_assoc]; omega
  have hK2 : 2 ≤ K := by
    dsimp [K]; rw [h2L_even, mul_assoc]
    have : 1 ≤ 2 ^ (L - 1) * S_card := Nat.mul_pos Nat.one_le_two_pow hS
    omega
  have hKeven : Even K := ⟨2 ^ (L - 1) * S_card, by dsimp [K]; rw [h2L_even]; ring⟩
  let β : ℝ := ((K / 2 : ℕ) : ℝ) * α
  have hβ_gt : (2 : ℝ) ^ (M + L - 1) < β := by
    dsimp [β]
    rw [hK_half]
    push_cast
    have hML : M + L - 1 = M + (L - 1) := by omega
    rw [hML, pow_add]
    have hmul := (div_lt_iff₀ hS_pos).mp hα
    nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) (L - 1)]
  have hβ_pos : 0 < β := lt_trans (by positivity) hβ_gt
  -- Rescale `MemLp ⊤` inputs to measurable `1`-bounded representatives
  obtain ⟨Bl, ft', hBl1, hft'm, hft'b, hft_ae⟩ := exists_bdd_ae_eq_of_memLp_top hft
  have hft'_cond : (μZ.prod μdec)[ft' | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0 := by
    have hBl_ne : (Bl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hBl1).ne'
    have hae_smul : ft' =ᵐ[μZ.prod μdec] fun p => ((Bl : ℂ)⁻¹) • ft p := by
      filter_upwards [hft_ae] with p hp
      rw [hp, smul_eq_mul]; field_simp [hBl_ne]
    refine (condExp_congr_ae hae_smul).trans ?_
    let LBl : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((Bl : ℂ)⁻¹)).restrictScalars ℝ)
    refine (LBl.comp_condExp_comm (m := mZ.comap Prod.fst) (hft.integrable le_top)).symm.trans ?_
    filter_upwards [hft_cond] with p hp
    dsimp [Function.comp_apply, LBl]; rw [hp]; simp
  choose Bm fm' _ hfm'm hfm'b hfm_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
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
  -- Single-element a.e. vanishing for every `g ∈ gaussProdFamily Gdec`
  have hsingle : ∀ {g : Z × Xdec → ℂ}, g ∈ gaussProdFamily (Z := Z) Gdec →
      ∀ᵐ y ∂μY,
        Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => g (π y))) y))
          atTop (𝓝 0) := by
    intro g hgD
    obtain ⟨Cg, hCg_pos, hCg⟩ :=
      qmix_of_gaussProdFamily_log TZ Gdec C_spec α hC_spec hα_pos hdecay K hK2 hKeven hgD
    rcases hgD with ⟨a_g, F₀_g, t_g, ha_gm, ha_gb, rfl⟩
    let g_fn : Z × Xdec → ℂ := fun p => a_g p.1 * gaussCenteredExp Gdec F₀_g t_g p.2
    have hgm : Measurable g_fn :=
      (ha_gm.comp measurable_fst).mul ((measurable_gaussCenteredExp Gdec F₀_g t_g).comp measurable_snd)
    have hgb : ∀ p, ‖g_fn p‖ ≤ 1 := fun p => by
      dsimp [g_fn]; rw [norm_mul]
      have h1 := ha_gb p.1
      have h2 := norm_gaussCenteredExp_le_one Gdec F₀_g t_g p.2
      nlinarith [norm_nonneg (a_g p.1), norm_nonneg (gaussCenteredExp Gdec F₀_g t_g p.2)]
    let φ_dec : ℝ → ℝ := fun t => Cg * (Real.log (2 + t)) ^ (-β)
    obtain ⟨C_bad, hCbad_nn, hsep⟩ :=
      box_separation_sum_bound_profile hL hS TX R c tau hR_ne hc_deg g_fn hgb φ_dec
        (fun t ht => mul_nonneg hCg_pos.le (Real.rpow_nonneg (Real.log_pos (by linarith)).le _))
        (fun t₁ t₂ ht₁ hle => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
            (Real.log_le_log (by linarith) (by linarith)) (neg_nonpos.mpr hβ_pos.le)) hCg_pos.le)
        hCg
    let f1 : Fin k → Y → ℂ := Function.update f' l (fun y => g_fn (π y))
    have hf1m : ∀ m, Measurable (f1 m) := by
      intro m; by_cases hm : m = l
      · subst hm; simp [f1]; exact hgm.comp hπ.mp.measurable
      · simp [f1, hm, hf'm]
    have hf1b : ∀ m y, ‖f1 m y‖ ≤ 1 := by
      intro m y; by_cases hm : m = l
      · subst hm; simp [f1]; exact hgb (π y)
      · simp [f1, hm, hf'b]
    have hrem10 : ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm 1 N (twistedPolyProd TY P l optA f1 y)) atTop (𝓝 0) := by
      refine remark_10_lacunary_gowers (fun y n => twistedPolyProd TY P l optA f1 y n)
        (fun n => measurable_twistedPolyProdG TY P l optA f1 hf1m n)
        (fun y n => twistedPolyProd_norm_le_oneG TY P l optA f1 hf1b y n)
        1 le_rfl ?_
      intro η hη0 _
      let θ : ℝ := ((2 : ℝ) ^ (M + L - 1))⁻¹
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hγ : 1 < β * θ := by
        dsimp only [θ]; rw [← div_eq_mul_inv, one_lt_div (by positivity)]; exact hβ_gt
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
            ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 :=
          fun y => by simp [gowersNorm, intervalAvg]
        simp_rw [hgow_eq]
        have hI_nn : 0 ≤ ∫ y, ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f1 y)‖ ^ 2 ∂μY :=
          integral_nonneg fun _ => sq_nonneg _
        have hpet := hPET_bound N hN1 f1 hf1m hf1b g_fn hgm (fun y => by simp [f1])
        have hSP_sub : Fintype.piFinset (fun _ : Fin M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) ⊆
            Fintype.piFinset (fun _ : Fin M => Finset.Ioo (-(N : ℤ)) (N : ℤ)) := by
          intro h hh; rw [Fintype.mem_piFinset] at hh ⊢; intro i
          have hi := Finset.mem_Icc.mp (hh i)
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
            have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]; norm_num
            have hp0 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
            have hinv_half : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
              calc (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
                _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [div_eq_mul_inv, hsq]
                _ = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
            have hNm1_ne : (N : ℝ) ^ (M + L - 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
            calc _ = (C_P * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by field_simp
              _ = (C_P * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
          have hterm3 : (C_P / (N : ℝ) ^ (M + L)) *
              ((2 * (N : ℝ)) ^ (M + L) * (Cg * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β))) =
              (C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β) := by
            rw [mul_pow]
            have hNML_ne : (N : ℝ) ^ (M + L) ≠ 0 := pow_ne_zero _ hNpos.ne'
            field_simp
          dsimp [φ_dec] at h1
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
        have h1 : 0 ≤ C_P / (N : ℝ) := by positivity
        have h2 : 0 ≤ (C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (mul_nonneg hCP_pos.le hCbad_nn) (Real.rpow_nonneg hNpos.le _)
        have h3 : 0 ≤ (C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hlog_pos.le _)
        refine (Real.rpow_le_rpow (pow_nonneg hI_nn _) hcomb hθ0.le).trans ?_
        calc (C_P / (N : ℝ) + (C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
              (C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) ^ θ
          _ ≤ (C_P / (N : ℝ) + (C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ θ +
              ((C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) ^ θ :=
              rpow_add_le_add_rpowG (add_nonneg h1 h2) h3 hθ0 hθ1
          _ ≤ ((C_P / (N : ℝ)) ^ θ + ((C_P * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ θ) +
              ((C_P * (2 : ℝ) ^ (M + L) * Cg) * (Real.log (2 + Real.sqrt (N : ℝ))) ^ (-β)) ^ θ :=
              add_le_add (rpow_add_le_add_rpowG h1 h2 hθ0 hθ1) le_rfl
          _ = _ := by
              rw [Real.div_rpow hCP_pos.le hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le,
                Real.mul_rpow (mul_nonneg hCP_pos.le hCbad_nn) (Real.rpow_nonneg hNpos.le _),
                ← Real.rpow_mul hNpos.le,
                Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_pos.le _),
                ← Real.rpow_mul hlog_pos.le]
              ring_nf
      have hs1 := (summable_lacunary_pow_negG hη0 hθ0).mul_left (C_P ^ θ)
      have hs2 := (summable_lacunary_pow_negG hη0 (half_pos hθ0)).mul_left ((C_P * C_bad) ^ θ)
      have hs3 := (summable_lacunary_log_pow_negG hη0 hγ).mul_left ((C_P * (2 : ℝ) ^ (M + L) * Cg) ^ θ)
      have htot := (hs1.add hs2).add hs3
      have hbase : 1 < (1 + (η : ℝ)) := by
        have : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη0
        linarith
      obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hbase).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
      rw [← summable_nat_add_iff J₀] at htot ⊢
      refine Summable.of_nonneg_of_le (fun j => by
        dsimp only; split_ifs
        · exact integral_nonneg fun _ => sq_nonneg _
        · exact le_rfl) (fun j => ?_) htot
      dsimp only
      have h2 : 2 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) :=
        Nat.le_floor (hJ₀ (j + J₀) (Nat.le_add_left J₀ j))
      have h1 : 1 ≤ Nat.floor ((1 + (η : ℝ)) ^ (j + J₀)) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hbound_N _ h2
    filter_upwards [hrem10] with y hy
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hy.congr fun N => ?_
    simp [f1, g_fn, gowersNorm, intervalAvg]
  -- Density transfer from `Span(gaussProdFamily Gdec)` to `ft'`
  choose n_j coeff_j gs_j hgs_j hL2_j using fun j : ℕ =>
    dense_span_gaussProdFamily Gdec ft' hft'm hft'b hft'_cond ((1 / 2 : ℝ) ^ j) (by positivity)
  let p_j : ℕ → Z × Xdec → ℂ := fun j p => ∑ i : Fin (n_j j), coeff_j j i * gs_j j i p
  have hpj_m : ∀ j, Measurable (p_j j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    rcases hgs_j j i with ⟨a_i, F₀_i, t_i, ha_im, _, hge⟩
    rw [hge]
    exact (ha_im.comp measurable_fst).mul
      ((measurable_gaussCenteredExp Gdec F₀_i t_i).comp measurable_snd)
  have hpj_bdd : ∀ j, ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ p, ‖p_j j p‖ ≤ Bp := by
    intro j
    refine ⟨∑ i : Fin (n_j j), ‖coeff_j j i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun p => ?_⟩
    dsimp [p_j]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    rcases hgs_j j i with ⟨a_i, F₀_i, t_i, _, ha_ib, hge⟩
    rw [hge, norm_mul]
    have h1 := ha_ib p.1
    have h2 := norm_gaussCenteredExp_le_one Gdec F₀_i t_i p.2
    have h12 : ‖a_i p.1‖ * ‖gaussCenteredExp Gdec F₀_i t_i p.2‖ ≤ 1 := by
      nlinarith [norm_nonneg (a_i p.1), norm_nonneg (gaussCenteredExp Gdec F₀_i t_i p.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) h12
  have hpj_ae : ∀ j : ℕ, ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N)
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y))
        atTop (𝓝 0) := by
    intro j
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin (n_j j),
        Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun i => hsingle (hgs_j j i)
    filter_upwards [hall] with y hy
    have hlin : ∀ N : ℕ,
        intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y) =
        ∑ i : Fin (n_j j), coeff_j j i *
          intervalAvg N (Finset.Icc 1 N)
            (twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y) := by
      intro N
      have hterm : ∀ n : ℤ,
          twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y n =
          ∑ i : Fin (n_j j), coeff_j j i *
            twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y n := by
        intro n
        have hpoly : polyProd TY.act P (Function.update f' l (fun y => p_j j (π y))) y n =
            ∑ i : Fin (n_j j), coeff_j j i *
              polyProd TY.act P (Function.update f' l (fun y => gs_j j i (π y))) y n := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self, p_j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self]
          have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => p_j j (π y)) m (TY.act (evalPolyVec (P m) n) y) =
              ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => gs_j j i (π y)) m (TY.act (evalPolyVec (P m) n) y) :=
            Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
          rw [hrest]; ring
        cases optA with
        | none => exact hpoly
        | some C =>
          simp only [twistedPolyProd, hpoly, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [intervalAvg]
      simp_rw [hterm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]; ring
    simp_rw [hlin]
    simpa using tendsto_finsetSum Finset.univ fun i _ => (hy i).const_mul (coeff_j j i)
  let err : ℕ → Y → ℝ := fun j y => ‖ft' (π y) - p_j j (π y)‖
  have herr_meas : ∀ j, Measurable (err j) := fun j =>
    ((hft'm.sub (hpj_m j)).comp hπ.mp.measurable).norm
  have herr_L2 : ∀ j, ∫ y, (err j y) ^ 2 ∂μY ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
    intro j
    have hmp : ∫ y, ‖ft' (π y) - p_j j (π y)‖ ^ 2 ∂μY =
        ∫ p, ‖ft' p - p_j j p‖ ^ 2 ∂(μZ.prod μdec) := by
      rw [← hπ.mp.map_eq]
      exact (integral_map hπ.mp.measurable.aemeasurable
        (((hft'm.sub (hpj_m j)).norm.pow_const 2).aestronglyMeasurable)).symm
    simpa only [err, hmp] using hL2_j j
  have herr_int : ∀ j, Integrable (fun y => (err j y) ^ 2) μY := by
    intro j
    obtain ⟨Bp, hBp_nn, hBp⟩ := hpj_bdd j
    refine Integrable.of_bound ((herr_meas j).pow_const 2).aestronglyMeasurable ((1 + Bp) ^ 2)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : err j y ≤ 1 + Bp :=
      (norm_sub_le _ _).trans (add_le_add (hft'b _) (hBp _))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hmax_ae := ae_tendsto_zero_of_maximal_L2G hMST hr TY (P l) err herr_meas herr_L2 herr_int
  have hcore : ∀ᵐ y ∂μY,
      Tendsto (fun N : ℕ => intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f' y))
        atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hpj_ae, hmax_ae] with y hy_pj ⟨_, hy_max⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hMJ⟩ := hy_max (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_pj J) (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    rw [dist_zero_right]
    have hdiff_avg : ‖intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f' y) -
        intervalAvg N (Finset.Icc 1 N)
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y)‖ ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)| := by
      simp only [intervalAvg, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
        (by positivity)
      have hsub := twistedPolyProd_sub_norm_leG TY P l optA f'
        (Function.update f' l (fun y => p_j J (π y)))
        (fun m hm _ => by simp [hm]) (fun m _ z => hf'b m z) y n
      refine hsub.trans ?_
      simp [f', err]
    have hle_sup := hMJ N hN1
    have htri := norm_le_norm_sub_add
      (intervalAvg N (Finset.Icc 1 N) (twistedPolyProd TY P l optA f' y))
      (intervalAvg N (Finset.Icc 1 N)
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y))
    have hpj_lt := hN₀ N hNN0
    rw [dist_zero_right] at hpj_lt
    linarith
  -- Transfer back from `f'` to `f` via a.e. scaling
  have hf_ae_all : ∀ m : Fin k, ∀ n : ℤ,
      ∀ᵐ y ∂μY, f m (TY.act (evalPolyVec (P m) n) y) =
        (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) := by
    intro m n
    have hbase : ∀ᵐ y ∂μY, f m y = (B m : ℂ) * f' m y := by
      by_cases hml : m = l
      · subst hml
        filter_upwards [hπ.mp.quasiMeasurePreserving.ae_eq_comp hft_ae] with y hy
        simp only [B, f', Function.update_self, hfl_eq]; exact hy
      · simp only [B, f', Function.update_of_ne hml]; exact hfm_ae m
    exact (TY.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp hbase
  have hae_prod : ∀ᵐ y ∂μY, ∀ n : ℤ,
      twistedPolyProd TY P l optA f y n =
        (∏ m : Fin k, (B m : ℂ)) * twistedPolyProd TY P l optA f' y n := by
    filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hf_ae_all m n] with y hy n
    have hpoly : polyProd TY.act P f y n = (∏ m : Fin k, (B m : ℂ)) * polyProd TY.act P f' y n := by
      unfold polyProd; rw [← Finset.prod_mul_distrib]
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

/-! ### Section 4: Proof of Theorem 5(b)(ii) (Polynomial spectral decay) -/

section PolyDecayAndHostKraHelpers

private lemma gowersNorm_nonnegG (q N : ℕ) (a : ℤ → ℂ) : 0 ≤ gowersNorm q N a := by
  unfold gowersNorm
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _
  · exact Real.rpow_nonneg (le_max_left 0 _) _

private lemma gowersNorm_zeroG (q N : ℕ) : gowersNorm q N (fun _ => 0) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [gowersNorm]
  by_cases hq1 : q = 1
  · subst hq1; simp [gowersNorm]
  · unfold gowersNorm
    simp only [hq0, hq1, ↓reduceIte]
    have hbox0 : gowersBoxSum q N (fun _ => 0) = 0 := by
      unfold gowersBoxSum
      have hterm0 : ∀ (n : ℤ) (h : Fin q → ℤ),
          (∏ ε : Fin q → Bool,
            conjPow (boolCard ε) (truncSeq N (fun _ => 0) (n + boolDot ε h))) = 0 := by
        intro n h
        refine Finset.prod_eq_zero (Finset.mem_univ (fun _ : Fin q => false)) ?_
        unfold truncSeq conjPow; split_ifs <;> simp
      simp [hterm0]
    rw [hbox0]
    simp only [Complex.zero_re, max_self]
    exact Real.zero_rpow (by positivity)

private lemma gowersNorm_const_mul_leG (q N : ℕ) (hq : 1 ≤ q) (hN : 1 ≤ N) (c : ℂ) (a : ℤ → ℂ) :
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
      dsimp [z_c]; rw [norm_prod]; simp [norm_conjPow_local]
    have hbox_mul : gowersBoxSum q N (fun n => c * a n) = z_c * gowersBoxSum q N a := by
      unfold gowersBoxSum
      have htr : ∀ k : ℤ, truncSeq N (fun n => c * a n) k = c * truncSeq N a k := by
        intro k; unfold truncSeq; split_ifs <;> simp
      have hpr : ∀ (n : ℤ) (h : Fin q → ℤ),
          (∏ ε : Fin q → Bool, conjPow (boolCard ε)
            (truncSeq N (fun m => c * a m) (n + boolDot ε h))) =
            z_c * ∏ ε : Fin q → Bool, conjPow (boolCard ε)
              (truncSeq N a (n + boolDot ε h)) := by
        intro n h; simp_rw [htr, conjPow_mul_local, Finset.prod_mul_distrib]; rfl
      simp_rw [hpr, ← Finset.mul_sum]; ring
    obtain ⟨him, hre_nn⟩ := lemma_7_a_nonneg q N hq2 hN a
    have hbox_eq_re : gowersBoxSum q N a = ((gowersBoxSum q N a).re : ℂ) := by
      apply Complex.ext <;> simp [him]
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
      unfold gowersNorm; simp [hq0, hq1]
    have hgn_rhs : gowersNorm q N a =
        (max 0 (gowersBoxSum q N a).re) ^ (((2 : ℝ) ^ q)⁻¹) := by
      unfold gowersNorm; simp [hq0, hq1]
    rw [hgn_lhs, hgn_rhs]
    refine (Real.rpow_le_rpow (le_max_left 0 _) hre_le (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (le_max_left 0 _),
      ← Real.rpow_natCast ‖c‖ (2 ^ q), ← Real.rpow_mul (norm_nonneg c)]
    have hexp : ((2 ^ q : ℕ) : ℝ) * ((2 : ℝ) ^ q)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hexp, Real.rpow_one]

private lemma gowersNorm_finset_sum_leG {ι : Type*} [DecidableEq ι] (s : Finset ι) (q N : ℕ)
    (hq : 1 ≤ q) (hN : 1 ≤ N) (a : ι → ℤ → ℂ) :
    gowersNorm q N (fun n => ∑ i ∈ s, a i n) ≤ ∑ i ∈ s, gowersNorm q N (a i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : gowersNorm q N (fun n : ℤ => ∑ i ∈ (∅ : Finset ι), a i n) = gowersNorm q N (fun _ => 0) :=
      congrArg (gowersNorm q N) (funext fun _ => Finset.sum_empty)
    rw [h0, Finset.sum_empty]
    exact (gowersNorm_zeroG q N).le
  | @insert i₀ s hi₀ ih =>
    have h1 : gowersNorm q N (fun n : ℤ => ∑ i ∈ insert i₀ s, a i n) =
        gowersNorm q N (fun n : ℤ => a i₀ n + ∑ i ∈ s, a i n) :=
      congrArg (gowersNorm q N) (funext fun _ => Finset.sum_insert hi₀)
    have h2 : ∑ i ∈ insert i₀ s, gowersNorm q N (a i) =
        gowersNorm q N (a i₀) + ∑ i ∈ s, gowersNorm q N (a i) :=
      Finset.sum_insert hi₀
    calc gowersNorm q N (fun n : ℤ => ∑ i ∈ insert i₀ s, a i n)
      _ = gowersNorm q N (fun n : ℤ => a i₀ n + ∑ i ∈ s, a i n) := h1
      _ ≤ gowersNorm q N (a i₀) + gowersNorm q N (fun n : ℤ => ∑ i ∈ s, a i n) :=
          lemma_7_a_triangle q N hq hN (a i₀) (fun n => ∑ i ∈ s, a i n)
      _ ≤ gowersNorm q N (a i₀) + ∑ i ∈ s, gowersNorm q N (a i) := add_le_add le_rfl ih
      _ = ∑ i ∈ insert i₀ s, gowersNorm q N (a i) := h2.symm

private lemma lacunary_summable_of_rpow_decayG {a_seq : ℕ → ℝ} {C γ : ℝ}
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
  let r_base : ℝ := base ^ (-γ)
  have hr_nn : 0 ≤ r_base := Real.rpow_nonneg (by linarith) _
  have hr_lt : r_base < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase (neg_lt_zero.mpr hγ)
  let K_const : ℝ := C * ((2 : ℝ)⁻¹) ^ (-γ)
  have hdom : Summable (fun j : ℕ => K_const * r_base ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left K_const
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
  · dsimp only; split_ifs with hN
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
    have hrpow_eq : ((2 : ℝ)⁻¹ * base ^ j) ^ (-γ) = ((2 : ℝ)⁻¹) ^ (-γ) * r_base ^ j := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1; dsimp [r_base]
      rw [← Real.rpow_natCast base j, ← Real.rpow_mul (by linarith),
        mul_comm (j : ℝ) (-γ), Real.rpow_mul (by linarith), Real.rpow_natCast]
    calc a_seq Nj
      _ ≤ C * (Nj : ℝ) ^ (-γ) := hdecay Nj hNj1
      _ ≤ C * (((2 : ℝ)⁻¹) ^ (-γ) * r_base ^ j) :=
          mul_le_mul_of_nonneg_left (hrpow_eq ▸ hrpow_le) hC.le
      _ = K_const * r_base ^ j := by dsimp [K_const]; ring

lemma isAnyNilsequence_bdd {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ B_w : ℝ, 1 ≤ B_w ∧ ∀ n : ℕ, 1 ≤ n → ‖w n‖ ≤ B_w := by
  rcases hw with ⟨s, _, hnil⟩
  rcases hnil 1 zero_lt_one with ⟨u, hu_basic, hwu⟩
  rcases hu_basic with ⟨d, N_grp, _, _, _, _, _, _, Γ, _, _, _, F, τ, x₀, _, hu_eq⟩
  obtain ⟨C_F, hCF⟩ :=
    isBounded_iff_forall_norm_le.mp (isCompact_univ.image F.continuous).isBounded
  refine ⟨max (C_F + 1) 1, le_max_right _ _, fun n hn => ?_⟩
  have hu_bd : ‖u n‖ ≤ C_F := by
    rw [hu_eq n]
    exact hCF _ ⟨_, Set.mem_univ _, rfl⟩
  have hw_bd : ‖w n‖ ≤ C_F + 1 := by
    have h1 := norm_le_norm_sub_add (w n) (u n)
    have h2 := hwu n hn
    linarith
  exact hw_bd.trans (le_max_left _ _)

private lemma conjPow_sumG {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow m (∑ i ∈ s, f i) = ∑ i ∈ s, conjPow m (f i) := by
  unfold conjPow; split_ifs
  · rfl
  · exact map_sum (starRingEnd ℂ) f s

lemma norm_finset_sum_sq_leG {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (‖f i‖ - ‖f j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (‖f i‖ - ‖f j‖) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 - (∑ i ∈ s, ‖f i‖) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ s, ∑ _j ∈ s, ‖f i‖ ^ 2 = (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ _i ∈ s, ∑ j ∈ s, ‖f j‖ ^ 2 = (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * ‖f i‖ * ‖f j‖ = 2 * (∑ i ∈ s, ‖f i‖) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, h3]; ring
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2]

private lemma measurable_intervalAvgG {X : Type*} [MeasurableSpace X]
    (N : ℕ) (I : Finset ℤ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) :
    Measurable (fun x => intervalAvg N I (a x)) := by
  unfold intervalAvg
  exact measurable_const.mul (Finset.measurable_sum I fun n _ => ha n)

private lemma measurable_boxProdG {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r L : ℕ} (T : ZrAction r X μ) (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ)
    {f : X → ℂ} (hf : Measurable f) :
    Measurable (boxProd T.act R u f) := by
  unfold boxProd
  exact Finset.measurable_prod Finset.univ fun ε _ =>
    (measurable_conjPow_local _).comp (hf.comp (T.mp _).measurable)

private lemma measurable_gowersNormG {X : Type*} [MeasurableSpace X]
    (q N : ℕ) {a : X → ℤ → ℂ} (ha : ∀ n, Measurable (fun x => a x n)) :
    Measurable (fun x => gowersNorm q N (a x)) := by
  unfold gowersNorm
  split_ifs
  · exact measurable_const
  · exact (measurable_const.mul (Finset.measurable_sum _ fun n _ => ha n)).norm
  · have htr : ∀ n : ℤ, Measurable (fun x => truncSeq N (a x) n) := by
      intro n; unfold truncSeq; split_ifs
      · exact ha n
      · exact measurable_const
    have hbox : Measurable (fun x => gowersBoxSum q N (a x)) := by
      unfold gowersBoxSum
      refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
      refine Finset.measurable_sum _ fun h _ => ?_
      exact Finset.measurable_prod _ fun ε _ =>
        (measurable_conjPow_local _).comp (htr (n + boolDot ε h))
    have hre : Measurable (fun x => (gowersBoxSum q N (a x)).re) :=
      Complex.continuous_re.measurable.comp hbox
    have hrpow : Continuous (fun t : ℝ => Real.rpow t (((2 : ℝ) ^ q)⁻¹)) :=
      continuous_id.rpow_const fun _ => Or.inr (by positivity)
    exact hrpow.measurable.comp (measurable_const.max hre)

/-! #### Part 1 of Theorem 5(b)(ii): Pointwise Gowers `U^q` vanishing for all `q ≥ 1` -/

private lemma gowers_vanish_poly_decay
    (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {Z Xdec Y : Type} [mZ : MeasurableSpace Z] [MeasurableSpace Xdec] [MeasurableSpace Y]
    {μZ : Measure Z} {μdec : Measure Xdec} {μY : Measure Y}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec] [IsProbabilityMeasure μY]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (TY : ZrAction r Y μY) (π : Y → Z × Xdec)
    (hπ : IsCommutingExtension (prodZrAction TZ Gdec.T) TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (f' : Fin k → Y → ℂ) (hf'm : ∀ m, Measurable (f' m)) (hf'b : ∀ m y, ‖f' m y‖ ≤ 1)
    (ft' : Z × Xdec → ℂ) (hft'm : Measurable ft') (hft'b : ∀ p, ‖ft' p‖ ≤ 1)
    (hf'l_eq : ∀ y, f' l y = ft' (π y))
    (hft'_cond : (μZ.prod μdec)[ft' | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0) :
    ∀ᵐ y ∂μY, ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f' y)) atTop (𝓝 0) := by
  let TX := prodZrAction TZ Gdec.T
  have hfor_s : ∀ s : ℕ, 1 ≤ s →
      ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
        gowersNorm (s + 1) N (twistedPolyProd TY P l optA f' y)) atTop (𝓝 0) := by
    intro s hs
    have hspec := petParamsGowers_spec hr hk P l hPl hdiff TX TY π hπ optA s hs
    rcases hparams : petParamsGowers hr hk P l hPl hdiff optA s hs with ⟨M_s, L_s, S_s⟩
    rw [hparams] at hspec
    rcases hspec with ⟨hLs, hSs, R, c, tau, C_s, hCs_pos, hR_ne, hc_deg, hPET_s⟩
    let K_s : ℕ := 2 ^ L_s * S_s
    have h2L_even : 2 ^ L_s = 2 * 2 ^ (L_s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hLs, pow_succ']
    have hKs2 : 2 ≤ K_s := by
      dsimp [K_s]; rw [h2L_even, mul_assoc]
      have : 1 ≤ 2 ^ (L_s - 1) * S_s := Nat.mul_pos Nat.one_le_two_pow hSs
      omega
    have hKeven : Even K_s := ⟨2 ^ (L_s - 1) * S_s, by dsimp [K_s]; rw [h2L_even]; ring⟩
    let γ_s : ℝ := ((K_s / 2 : ℕ) : ℝ) * δ
    have hKs_half_pos : 1 ≤ K_s / 2 := by omega
    have hγs_pos : 0 < γ_s := mul_pos (Nat.cast_pos.mpr hKs_half_pos) hδ
    have hsingle : ∀ {g : Z × Xdec → ℂ}, g ∈ gaussProdFamily (Z := Z) Gdec →
        ∀ᵐ y ∂μY, Tendsto (fun N : ℕ =>
          gowersNorm (s + 1) N
            (twistedPolyProd TY P l optA (Function.update f' l (fun y => g (π y))) y))
          atTop (𝓝 0) := by
      intro g hgD
      obtain ⟨Cg, hCg_pos, hCg⟩ :=
        qmix_of_gaussProdFamily_poly TZ Gdec C_spec δ hC_spec hδ hdecay K_s hKs2 hKeven hgD
      rcases hgD with ⟨a_g, F₀_g, t_g, ha_gm, ha_gb, rfl⟩
      let g_fn : Z × Xdec → ℂ := fun p => a_g p.1 * gaussCenteredExp Gdec F₀_g t_g p.2
      have hgm : Measurable g_fn :=
        (ha_gm.comp measurable_fst).mul
          ((measurable_gaussCenteredExp Gdec F₀_g t_g).comp measurable_snd)
      have hgb : ∀ p, ‖g_fn p‖ ≤ 1 := fun p => by
        dsimp [g_fn]; rw [norm_mul]
        have h1 := ha_gb p.1
        have h2 := norm_gaussCenteredExp_le_one Gdec F₀_g t_g p.2
        nlinarith [norm_nonneg (a_g p.1), norm_nonneg (gaussCenteredExp Gdec F₀_g t_g p.2)]
      let φ_dec : ℝ → ℝ := fun t => Cg * (1 + max t 0) ^ (-γ_s)
      obtain ⟨C_bad, hCbad_nn, hsep⟩ :=
        box_separation_sum_bound_profile hLs hSs TX R c tau hR_ne hc_deg g_fn hgb φ_dec
          (fun t _ => mul_nonneg hCg_pos.le (Real.rpow_nonneg (by positivity) _))
          (fun t₁ t₂ ht₁ hle => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity)
              (by rw [max_eq_left ht₁, max_eq_left (ht₁.trans hle)]; linarith)
              (neg_nonpos.mpr hγs_pos.le)) hCg_pos.le)
          (fun F hF ε_v => by
            simpa [φ_dec, max_eq_left (Nat.cast_nonneg (minInfSep F))] using hCg F hF ε_v)
      let f1 : Fin k → Y → ℂ := Function.update f' l (fun y => g_fn (π y))
      have hf1m : ∀ m, Measurable (f1 m) := by
        intro m; by_cases hm : m = l
        · subst hm; simp [f1]; exact hgm.comp hπ.mp.measurable
        · simp [f1, hm, hf'm]
      have hf1b : ∀ m y, ‖f1 m y‖ ≤ 1 := by
        intro m y; by_cases hm : m = l
        · subst hm; simp [f1]; exact hgb (π y)
        · simp [f1, hm, hf'b]
      let θ : ℝ := ((2 : ℝ) ^ (M_s + L_s))⁻¹
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      let η_exp : ℝ := min (θ / 2) (γ_s * θ / 2)
      have hη_exp : 0 < η_exp := lt_min (half_pos hθ0) (by positivity)
      let K_raw : ℝ :=
        C_s ^ θ + (C_s * C_bad) ^ θ + (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ +
          (2 : ℝ) ^ (s + 1) + 1
      have hK_raw : 0 < K_raw := by
        have h1 : 0 ≤ (C_s * C_bad) ^ θ := Real.rpow_nonneg (mul_nonneg hCs_pos.le hCbad_nn) _
        have h2 : 0 ≤ C_s ^ θ := Real.rpow_nonneg hCs_pos.le _
        have h3 : 0 ≤ (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ :=
          Real.rpow_nonneg (by positivity) _
        have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by positivity
        dsimp [K_raw]; linarith
      have hdecay_N : ∀ N : ℕ, 1 ≤ N →
          ∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY ≤
            K_raw * (N : ℝ) ^ (-η_exp) := by
        intro N hN1
        by_cases hN2 : 2 ≤ N
        · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          have hI_nn : 0 ≤ ∫ y,
              (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY :=
            integral_nonneg fun _ => pow_nonneg (gowersNorm_nonnegG _ _ _) _
          have hpet := hPET_s N hN1 f1 hf1m hf1b g_fn hgm (fun y => by simp [f1])
          let boxV := Fintype.piFinset (fun _ : Fin (s + 1) => Finset.Ioo (-(N : ℤ)) (N : ℤ))
          let boxH := Fintype.piFinset (fun _ : Fin M_s => Finset.Icc (1 : ℤ) ((N : ℤ) - 1))
          let S_P : Finset (Fin (s + 1 + M_s) → ℤ) :=
            (boxV ×ˢ boxH).image (fun vh => appendVec vh.1 vh.2)
          have hinj_vh : Function.Injective
              (fun vh : (Fin (s + 1) → ℤ) × (Fin M_s → ℤ) => appendVec vh.1 vh.2) := by
            intro ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ h
            ext i
            · have := congrFun h (Fin.castAdd M_s i); simpa [appendVec] using this
            · have := congrFun h (Fin.natAdd (s + 1) i); simpa [appendVec] using this
          have hSP_sub : S_P ⊆
              Fintype.piFinset (fun _ : Fin (s + 1 + M_s) => Finset.Ioo (-(N : ℤ)) (N : ℤ)) := by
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
                        (g_fn (TX.act (evalMvPolyVec (c η) (appendVec v h)) z))) x ∂(μZ.prod μdec)‖ =
              ∑ y ∈ S_P,
                ∑ u ∈ Fintype.piFinset (fun _ : Fin L_s => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ x, boxProd TX.act
                      (fun a => evalMvPolyVec (R a) y) u
                      (fun z => ∏ η : Fin S_s,
                        conjPow (tau η)
                          (g_fn (TX.act (evalMvPolyVec (c η) y) z))) x ∂(μZ.prod μdec)‖ := by
            rw [← Finset.sum_product']
            symm
            exact Finset.sum_image (fun a _ b _ h => hinj_vh h)
          rw [hsum_vh] at hpet
          have hbox := hsep N hN2 S_P hSP_sub
          have hφ_le : φ_dec (Real.sqrt (N : ℝ)) ≤ Cg * (N : ℝ) ^ (-(γ_s / 2)) := by
            dsimp [φ_dec]
            rw [max_eq_left (Real.sqrt_nonneg _)]
            have h1 : Real.sqrt (N : ℝ) ≤ 1 + Real.sqrt (N : ℝ) := by linarith
            have h2 := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hNpos) h1
              (neg_nonpos.mpr hγs_pos.le)
            conv_rhs at h2 => rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
            have hexp : (1 / 2 : ℝ) * (-γ_s) = -(γ_s / 2) := by ring
            rw [hexp] at h2
            exact mul_le_mul_of_nonneg_left h2 hCg_pos.le
          have hcomb : (∫ y, (gowersNorm (s + 1) N (twistedPolyProd TY P l optA f1 y)) ^ (2 ^ (s + 1)) ∂μY)
              ^ (2 ^ (M_s + L_s)) ≤
              C_s / (N : ℝ) +
              (C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
              (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (N : ℝ) ^ (-(γ_s / 2)) := by
            refine hpet.trans ?_
            have hbox' : ∑ y ∈ S_P,
                ∑ u ∈ Fintype.piFinset (fun _ : Fin L_s => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
                  ‖∫ x, boxProd TX.act (fun a => evalMvPolyVec (R a) y) u
                      (fun z => ∏ η : Fin S_s,
                        conjPow (tau η) (g_fn (TX.act (evalMvPolyVec (c η) y) z))) x ∂(μZ.prod μdec)‖ ≤
                C_bad * (N : ℝ) ^ (s + 1 + M_s + L_s - 1) * Real.sqrt (N : ℝ) +
                (2 * (N : ℝ)) ^ (s + 1 + M_s + L_s) * (Cg * (N : ℝ) ^ (-(γ_s / 2))) :=
              hbox.trans (add_le_add le_rfl
                (mul_le_mul_of_nonneg_left hφ_le
                  (pow_nonneg (mul_nonneg zero_le_two hNpos.le) _)))
            have h1 := mul_le_mul_of_nonneg_left hbox'
              (div_nonneg hCs_pos.le (pow_nonneg hNpos.le (s + 1 + M_s + L_s)))
            have hPL1 : 1 ≤ s + 1 + M_s + L_s := by omega
            have hterm2 : (C_s / (N : ℝ) ^ (s + 1 + M_s + L_s)) *
                (C_bad * (N : ℝ) ^ (s + 1 + M_s + L_s - 1) * Real.sqrt (N : ℝ)) =
                (C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
              have hpow_eq : (N : ℝ) ^ (s + 1 + M_s + L_s) =
                  (N : ℝ) ^ (s + 1 + M_s + L_s - 1) * (N : ℝ) := by
                rw [← pow_succ, Nat.sub_add_cancel hPL1]
              rw [hpow_eq, Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
              have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
                rw [← Real.rpow_add hNpos]; norm_num
              have hp0 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
              have hinv_half : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                calc (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
                  _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                      rw [div_eq_mul_inv, hsq]
                  _ = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
              have hNm1_ne : (N : ℝ) ^ (s + 1 + M_s + L_s - 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
              calc _ = (C_s * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by field_simp
                _ = (C_s * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
            have hterm3 : (C_s / (N : ℝ) ^ (s + 1 + M_s + L_s)) *
                ((2 * (N : ℝ)) ^ (s + 1 + M_s + L_s) * (Cg * (N : ℝ) ^ (-(γ_s / 2)))) =
                (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (N : ℝ) ^ (-(γ_s / 2)) := by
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
          have h1_nn : 0 ≤ C_s / (N : ℝ) := by positivity
          have h2_nn : 0 ≤ (C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_nonneg (mul_nonneg hCs_pos.le hCbad_nn) (Real.rpow_nonneg hNpos.le _)
          have h3_nn : 0 ≤ (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (N : ℝ) ^ (-(γ_s / 2)) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
          refine (Real.rpow_le_rpow (pow_nonneg hI_nn _) hcomb hθ0.le).trans ?_
          have hsplit := (rpow_add_le_add_rpowG (add_nonneg h1_nn h2_nn) h3_nn hθ0 hθ1).trans
            (add_le_add (rpow_add_le_add_rpowG h1_nn h2_nn hθ0 hθ1) le_rfl)
          refine hsplit.trans ?_
          have hr1 : (C_s / (N : ℝ)) ^ θ ≤ C_s ^ θ * (N : ℝ) ^ (-η_exp) := by
            rw [Real.div_rpow hCs_pos.le hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1R ?_) (Real.rpow_nonneg hCs_pos.le _)
            have : η_exp ≤ θ / 2 := min_le_left _ _
            linarith
          have hr2 : ((C_s * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ θ ≤
              (C_s * C_bad) ^ θ * (N : ℝ) ^ (-η_exp) := by
            rw [Real.mul_rpow (mul_nonneg hCs_pos.le hCbad_nn) (Real.rpow_nonneg hNpos.le _),
              ← Real.rpow_mul hNpos.le]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1R ?_)
              (Real.rpow_nonneg (mul_nonneg hCs_pos.le hCbad_nn) _)
            have : η_exp ≤ θ / 2 := min_le_left _ _
            linarith
          have hr3 : ((C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) * (N : ℝ) ^ (-(γ_s / 2))) ^ θ ≤
              (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ * (N : ℝ) ^ (-η_exp) := by
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
              ← Real.rpow_mul hNpos.le]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1R ?_) (by positivity)
            have : η_exp ≤ γ_s * θ / 2 := min_le_right _ _
            linarith
          calc _ ≤ C_s ^ θ * (N : ℝ) ^ (-η_exp) +
                  (C_s * C_bad) ^ θ * (N : ℝ) ^ (-η_exp) +
                  (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ * (N : ℝ) ^ (-η_exp) :=
                add_le_add (add_le_add hr1 hr2) hr3
            _ ≤ K_raw * (N : ℝ) ^ (-η_exp) := by
                rw [← add_mul, ← add_mul]
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
                have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := by positivity
                dsimp [K_raw]; linarith
        · have hNeq1 : N = 1 := by omega
          subst hNeq1
          simp only [Nat.cast_one, Real.one_rpow, mul_one]
          refine (integral_mono_of_nonneg
            (Eventually.of_forall fun _ => pow_nonneg (gowersNorm_nonnegG _ _ _) _)
            (integrable_const ((2 : ℝ) ^ (s + 1)))
            (Eventually.of_forall fun y => ?_)).trans ?_
          · obtain ⟨hgn_bd, _, _⟩ := lemma_7_b_asym_stability (s + 1) 1 (by omega) le_rfl 1
              zero_le_one (twistedPolyProd TY P l optA f1 y) (fun _ => 0)
              (fun n _ _ => twistedPolyProd_norm_le_oneG TY P l optA f1 hf1b y n)
            rw [mul_one] at hgn_bd
            refine (pow_le_pow_left₀ (gowersNorm_nonnegG _ _ _) hgn_bd _).trans ?_
            change ((2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (s + 1))) ^ (2 ^ (s + 1)) ≤
              (2 : ℝ) ^ (s + 1)
            rw [← Real.rpow_natCast _ (2 ^ (s + 1)), ← Real.rpow_mul zero_le_two]
            have hcancel : ((s + 1 : ℕ) : ℝ) / (2 ^ (s + 1) : ℝ) * ((2 ^ (s + 1) : ℕ) : ℝ) =
                ((s + 1 : ℕ) : ℝ) := by
              push_cast; exact div_mul_cancel₀ _ (by positivity)
            rw [hcancel, Real.rpow_natCast]
          · simp only [integral_const, probReal_univ, one_smul]
            have h1 : 0 ≤ (C_s * C_bad) ^ θ := Real.rpow_nonneg (mul_nonneg hCs_pos.le hCbad_nn) _
            have h2 : 0 ≤ C_s ^ θ := Real.rpow_nonneg hCs_pos.le _
            have h3 : 0 ≤ (C_s * (2 : ℝ) ^ (s + 1 + M_s + L_s) * Cg) ^ θ :=
              Real.rpow_nonneg (by positivity) _
            dsimp [K_raw]; linarith
      exact remark_10_lacunary_gowers (fun y n => twistedPolyProd TY P l optA f1 y n)
        (fun n => measurable_twistedPolyProdG TY P l optA f1 hf1m n)
        (fun y n => twistedPolyProd_norm_le_oneG TY P l optA f1 hf1b y n)
        (s + 1) (by omega) fun η hη0 _ =>
          lacunary_summable_of_rpow_decayG
            (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonnegG _ _ _) _)
            hK_raw hη_exp hdecay_N η hη0
    -- Transfer from `Span(gaussProdFamily Gdec)` to `ft'` via `lemma_7_b_asym_stability`
    choose n_j coeff_j gs_j hgs_j hL2_j using fun j : ℕ =>
      dense_span_gaussProdFamily Gdec ft' hft'm hft'b hft'_cond ((1 / 2 : ℝ) ^ j) (by positivity)
    let p_j : ℕ → Z × Xdec → ℂ := fun j p => ∑ i : Fin (n_j j), coeff_j j i * gs_j j i p
    have hpj_m : ∀ j, Measurable (p_j j) := by
      intro j
      refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
      rcases hgs_j j i with ⟨a_i, F₀_i, t_i, ha_im, _, hge⟩
      rw [hge]
      exact (ha_im.comp measurable_fst).mul
        ((measurable_gaussCenteredExp Gdec F₀_i t_i).comp measurable_snd)
    have hpj_bdd : ∀ j, ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ p, ‖p_j j p‖ ≤ Bp := by
      intro j
      refine ⟨∑ i : Fin (n_j j), ‖coeff_j j i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun p => ?_⟩
      dsimp [p_j]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      rcases hgs_j j i with ⟨a_i, F₀_i, t_i, _, ha_ib, hge⟩
      rw [hge, norm_mul]
      have h1 := ha_ib p.1
      have h2 := norm_gaussCenteredExp_le_one Gdec F₀_i t_i p.2
      have h12 : ‖a_i p.1‖ * ‖gaussCenteredExp Gdec F₀_i t_i p.2‖ ≤ 1 := by
        nlinarith [norm_nonneg (a_i p.1), norm_nonneg (gaussCenteredExp Gdec F₀_i t_i p.2)]
      exact mul_le_of_le_one_right (norm_nonneg _) h12
    have hpj_ae : ∀ j : ℕ, ∀ᵐ y ∂μY,
        Tendsto (fun N : ℕ => gowersNorm (s + 1) N
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y))
          atTop (𝓝 0) := by
      intro j
      have hall : ∀ᵐ y ∂μY, ∀ i : Fin (n_j j),
          Tendsto (fun N : ℕ => gowersNorm (s + 1) N
            (twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y))
            atTop (𝓝 0) :=
        ae_all_iff.mpr fun i => hsingle (hgs_j j i)
      filter_upwards [hall] with y hy
      refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonnegG _ _ _)
        (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
        (by simpa using tendsto_finsetSum Finset.univ fun i _ => (hy i).const_mul ‖coeff_j j i‖)
      have hterm : ∀ n : ℤ,
          twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y n =
          ∑ i : Fin (n_j j), coeff_j j i *
            twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y n := by
        intro n
        have hpoly : polyProd TY.act P (Function.update f' l (fun y => p_j j (π y))) y n =
            ∑ i : Fin (n_j j), coeff_j j i *
              polyProd TY.act P (Function.update f' l (fun y => gs_j j i (π y))) y n := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self, p_j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self]
          have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => p_j j (π y)) m (TY.act (evalPolyVec (P m) n) y) =
              ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => gs_j j i (π y)) m (TY.act (evalPolyVec (P m) n) y) :=
            Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
          rw [hrest]; ring
        cases optA with
        | none => exact hpoly
        | some C =>
          simp only [twistedPolyProd, hpoly, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      have heq_fn : twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y =
          fun n => ∑ i : Fin (n_j j), coeff_j j i *
            twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y n :=
        funext hterm
      rw [heq_fn]
      exact (gowersNorm_finset_sum_leG Finset.univ (s + 1) N (by omega) hN1 _).trans
        (Finset.sum_le_sum fun i _ => gowersNorm_const_mul_leG (s + 1) N (by omega) hN1 _ _)
    let err : ℕ → Y → ℝ := fun j y => ‖ft' (π y) - p_j j (π y)‖
    have herr_meas : ∀ j, Measurable (err j) := fun j =>
      ((hft'm.sub (hpj_m j)).comp hπ.mp.measurable).norm
    have herr_L2 : ∀ j, ∫ y, (err j y) ^ 2 ∂μY ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
      intro j
      have hmp : ∫ y, ‖ft' (π y) - p_j j (π y)‖ ^ 2 ∂μY =
          ∫ p, ‖ft' p - p_j j p‖ ^ 2 ∂(μZ.prod μdec) := by
        rw [← hπ.mp.map_eq]
        exact (integral_map hπ.mp.measurable.aemeasurable
          (((hft'm.sub (hpj_m j)).norm.pow_const 2).aestronglyMeasurable)).symm
      simpa only [err, hmp] using hL2_j j
    have herr_int : ∀ j, Integrable (fun y => (err j y) ^ 2) μY := by
      intro j
      obtain ⟨Bp, _, hBp⟩ := hpj_bdd j
      refine Integrable.of_bound ((herr_meas j).pow_const 2).aestronglyMeasurable ((1 + Bp) ^ 2)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hft'b _) (hBp _))) 2
    have hmax_ae := ae_tendsto_zero_of_maximal_L2G hMST hr TY (P l) err herr_meas herr_L2 herr_int
    filter_upwards [ae_all_iff.mpr hpj_ae, hmax_ae] with y hy_pj ⟨_, hy_max⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let q := s + 1
    let C_q : ℝ := (Real.rpow 2 ((q : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q - 1)
    have hCq_pos : 0 < C_q := pow_pos (Real.rpow_pos_of_pos (zero_lt_two : (0 : ℝ) < 2) _) _
    have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    let δ_eps : ℝ := ε ^ (2 ^ q) / 2
    have hδ_pos : 0 < δ_eps := by positivity
    obtain ⟨J, hMJ⟩ := hy_max (δ_eps / (2 : ℝ) ^ q) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_pj J) (δ_eps / C_q) (by positivity)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hgn_nn : 0 ≤ gowersNorm q N (twistedPolyProd TY P l optA f' y) := gowersNorm_nonnegG _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn_nn]
    obtain ⟨hgn_bd, hasym, _⟩ := lemma_7_b_asym_stability q N (by omega) hN1 1 zero_le_one
      (twistedPolyProd TY P l optA f' y)
      (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y)
      (fun n _ _ => twistedPolyProd_norm_le_oneG TY P l optA f' hf'b y n)
    have hpow_bd : (gowersNorm q N (twistedPolyProd TY P l optA f' y)) ^ (2 ^ q - 1) ≤ C_q := by
      rw [mul_one] at hgn_bd
      exact pow_le_pow_left₀ hgn_nn hgn_bd _
    have hpj_nn : 0 ≤ gowersNorm q N
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y) :=
      gowersNorm_nonnegG _ _ _
    have hpj_lt : gowersNorm q N
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y) <
        δ_eps / C_q := by
      have h := hN₀ N hNN0
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hpj_nn] at h
    have hterm1 : gowersNorm q N
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y) *
        (gowersNorm q N (twistedPolyProd TY P l optA f' y)) ^ (2 ^ q - 1) < δ_eps := by
      calc _ ≤ gowersNorm q N
              (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y) * C_q :=
            mul_le_mul_of_nonneg_left hpow_bd hpj_nn
        _ < (δ_eps / C_q) * C_q := mul_lt_mul_of_pos_right hpj_lt hCq_pos
        _ = δ_eps := div_mul_cancel₀ _ hCq_pos.ne'
    have hL1_le : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖twistedPolyProd TY P l optA f' y n -
          twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y n‖ <
        δ_eps / (2 : ℝ) ^ q := by
      have h1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖twistedPolyProd TY P l optA f' y n -
            twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y n‖ ≤
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
        have hsub := twistedPolyProd_sub_norm_leG TY P l optA f'
          (Function.update f' l (fun y => p_j J (π y)))
          (fun m hm _ => by simp [hm]) (fun m _ z => hf'b m z) y n
        refine hsub.trans ?_
        simp [Function.update_self, hf'l_eq, err]
      exact lt_of_le_of_lt h1 (hMJ N hN1)
    have hpow_lt : (gowersNorm q N (twistedPolyProd TY P l optA f' y)) ^ (2 ^ q) < ε ^ (2 ^ q) := by
      rw [one_pow, mul_one] at hasym
      have hterm2 : (2 : ℝ) ^ q * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖twistedPolyProd TY P l optA f' y n -
            twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y n‖) < δ_eps := by
        calc _ < (2 : ℝ) ^ q * (δ_eps / (2 : ℝ) ^ q) := mul_lt_mul_of_pos_left hL1_le h2q_pos
          _ = δ_eps := mul_div_cancel₀ _ h2q_pos.ne'
      dsimp only [δ_eps] at hterm1 hterm2
      linarith
    by_contra hge
    push Not at hge
    have : ε ^ (2 ^ q) ≤ (gowersNorm q N (twistedPolyProd TY P l optA f' y)) ^ (2 ^ q) :=
      pow_le_pow_left₀ hε.le hge _
    linarith
  have hall_s : ∀ᵐ y ∂μY, ∀ s : ℕ, 1 ≤ s →
      Tendsto (fun N : ℕ => gowersNorm (s + 1) N (twistedPolyProd TY P l optA f' y))
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : 1 ≤ s
    · simp only [hs, true_implies]; exact hfor_s s hs
    · exact Eventually.of_forall fun _ h => absurd h hs
  filter_upwards [hall_s] with y hy q hq
  by_cases hq1 : q = 1
  · subst hq1
    refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonnegG 1 N _)
      ((eventually_ge_atTop 1).mono fun N hN =>
        lemma_7_a_monotone 1 N le_rfl hN (twistedPolyProd TY P l optA f' y)) ?_
    simpa using (hy 1 le_rfl).const_mul (Real.rpow 2 (1 / 4 : ℝ))
  · have hs1 : 1 ≤ q - 1 := by omega
    have hsub : (q - 1) + 1 = q := by omega
    simpa [hsub] using hy (q - 1) hs1

/-! #### Polynomial transversality, free `ℤ^r`-Haar cocycle lift, and symbolic PET specialization -/

private lemma compHom_coeffG {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) (d : ℕ) :
    (compHom φ Q).coeff d = φ (fun c => (Q c).coeff d) := by
  unfold compHom
  rw [Polynomial.finsetSum_coeff]
  have hvec : (fun c : Fin r => (Q c).coeff d) =
      ∑ c : Fin r, ((Q c).coeff d) • Pi.single c (1 : ℤ) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Polynomial.coeff_C_mul, map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

private lemma natDegree_compHom_leG {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) :
    (compHom φ Q).natDegree ≤ degPolyVec Q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro d hd
  rw [compHom_coeffG]
  have h0 : (fun c => (Q c).coeff d) = 0 := by
    ext c
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_lt (Finset.le_sup (f := fun c : Fin r => (Q c).natDegree) (Finset.mem_univ c)) hd
  rw [h0, map_zero]

private lemma natDegree_compHom_eq_of_lead_ne_zeroG {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : PolyVec r) (h : φ (leadPolyVec Q) ≠ 0) :
    (compHom φ Q).natDegree = degPolyVec Q := by
  apply le_antisymm (natDegree_compHom_leG φ Q)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [compHom_coeffG]
  exact h

private lemma leadPolyVec_ne_zeroG {r : ℕ} (Q : PolyVec r) (hQ : IsNonconstPolyVec Q) :
    leadPolyVec Q ≠ 0 := by
  intro h0
  have hle : degPolyVec Q ≤ degPolyVec Q - 1 := by
    refine Finset.sup_le fun c _ => ?_
    have hc : (Q c).natDegree ≤ degPolyVec Q :=
      Finset.le_sup (f := fun c : Fin r => (Q c).natDegree) (Finset.mem_univ c)
    by_cases hceq : (Q c).natDegree = degPolyVec Q
    · exfalso
      have hqc_ne : Q c ≠ 0 := by
        intro hqc0; rw [hqc0, Polynomial.natDegree_zero] at hceq
        unfold IsNonconstPolyVec at hQ; omega
      have hlead : (Q c).coeff (degPolyVec Q) ≠ 0 := by
        rw [← hceq]; exact Polynomial.leadingCoeff_ne_zero.mpr hqc_ne
      exact hlead (congrFun h0 c)
    · omega
  unfold IsNonconstPolyVec at hQ; omega

private lemma exists_isPolyTransverseG {r k : ℕ}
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
    · exact leadPolyVec_ne_zeroG (P l) hPl
    · rcases Finset.mem_image.mp hw' with ⟨m, hm, rfl⟩
      exact leadPolyVec_ne_zeroG (P l - P m) (hdiff m (Finset.ne_of_mem_erase hm))
  let M₀ : ℕ := S.sup vecInfNorm
  let B : ℤ := (M₀ : ℤ) + 2
  let φ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ c : Fin r, v c * B ^ (c : ℕ)
      map_zero' := by simp
      map_add' := fun x y => by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib] }
  have hφ_avoid : ∀ w ∈ S, φ w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := hS w hw
    let supp : Finset (Fin r) := Finset.univ.filter (fun c => w c ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases Function.ne_iff.mp hw_ne with ⟨c, hc⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
    let c₀ : Fin r := supp.min' hsupp_ne
    have hc₀_mem : c₀ ∈ supp := Finset.min'_mem supp hsupp_ne
    have hwc₀ : w c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
    have hw_lt : ∀ c : Fin r, c < c₀ → w c = 0 := by
      intro c hlt; by_contra hne
      exact not_le_of_gt hlt (Finset.min'_le supp c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩))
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
        rw [pow_add, pow_add, pow_one]; ring
      rw [hgt]; ring
    intro hφw
    rw [hsum_eq] at hφw
    have hB_ne : B ≠ 0 := by dsimp [B]; omega
    rcases mul_eq_zero.mp hφw with hpow0 | hrem0
    · exact pow_ne_zero _ hB_ne hpow0
    · have hdvd : B ∣ w c₀ := ⟨-(∑ c ∈ Finset.univ.filter (fun c => c₀ < c),
          w c * B ^ ((c : ℕ) - ((c₀ : ℕ) + 1))), by linarith⟩
      have hle1 : B.natAbs ≤ (w c₀).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hwc₀) (Int.natAbs_dvd_natAbs.mpr hdvd)
      have hle2 : (w c₀).natAbs ≤ vecInfNorm w :=
        Finset.le_sup (f := fun c : Fin r => (w c).natAbs) (Finset.mem_univ c₀)
      have hle3 : vecInfNorm w ≤ M₀ := Finset.le_sup hw
      have hB_abs : B.natAbs = M₀ + 2 := by dsimp [B]; omega
      omega
  refine ⟨φ, natDegree_compHom_eq_of_lead_ne_zeroG φ (P l)
    (hφ_avoid _ (Finset.mem_insert_self _ _)), hPl, fun m hm => ⟨?_, hdiff m hm⟩⟩
  exact natDegree_compHom_eq_of_lead_ne_zeroG φ (P l - P m)
    (hφ_avoid _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩))))

section UnitaryHaarLiftG

private instance instSecondCountableMatrixG (d0 : ℕ) :
    SecondCountableTopology (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d0 → Fin d0 → ℂ))

private instance instBorelSpaceMatrixG (d0 : ℕ) :
    BorelSpace (Matrix (Fin d0) (Fin d0) ℂ) :=
  inferInstanceAs (BorelSpace (Fin d0 → Fin d0 → ℂ))

private instance instBorelSpaceUnitaryG (d0 : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin d0) ℂ) :=
  @Subtype.borelSpace (Matrix (Fin d0) (Fin d0) ℂ) _ _ _
    (fun M => M ∈ Matrix.unitaryGroup (Fin d0) ℂ)

private instance instSecondCountableUnitaryG (d0 : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d0) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced
    (Matrix.unitaryGroup (Fin d0) ℂ) (Matrix (Fin d0) (Fin d0) ℂ) Subtype.val

private instance instCompactSpaceUnitaryGroupG (d0 : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin d0) ℂ) := by
  let box : Set (Matrix (Fin d0) (Fin d0) ℂ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin d0) ℂ : Set (Matrix (Fin d0) (Fin d0) ℂ)) := by
    change IsClosed {M : Matrix (Fin d0) (Fin d0) ℂ | star M * M = 1 ∧ M * star M = 1}
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hsub : (Matrix.unitaryGroup (Fin d0) ℂ : Set (Matrix (Fin d0) (Fin d0) ℂ)) ⊆ box := by
    intro U hU i _ j _
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact unitary_entry_norm_le_oneG ⟨U, hU⟩ i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

private def unitaryUnivPosCompactsG (d0 : ℕ) :
    TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d0) ℂ) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

private def unitaryHaarProbG (d0 : ℕ) : Measure (Matrix.unitaryGroup (Fin d0) ℂ) :=
  Measure.haarMeasure (unitaryUnivPosCompactsG d0)

private instance instIsProbabilityMeasureUnitaryHaarProbG (d0 : ℕ) :
    IsProbabilityMeasure (unitaryHaarProbG d0) where
  measure_univ := Measure.haarMeasure_self

private instance instIsMulLeftInvariantUnitaryHaarProbG (d0 : ℕ) :
    Measure.IsMulLeftInvariant (unitaryHaarProbG d0) := by
  unfold unitaryHaarProbG
  infer_instance

private lemma measurable_unitaryEntryG {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) (a b : Fin d0) :
    Measurable (fun x => (U x).1 a b) := by
  have hcont : Continuous (fun u : Matrix.unitaryGroup (Fin d0) ℂ => u.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
  exact hcont.measurable.comp hU

private lemma measurable_unitary_mulG {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U V : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => U x * V x) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  change Measurable (fun x => ∑ c : Fin d0, (U x).1 i c * (V x).1 c j)
  exact Finset.measurable_sum Finset.univ fun c _ =>
    (measurable_unitaryEntryG hU i c).mul (measurable_unitaryEntryG hV c j)

private lemma measurable_unitary_invG {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {U : X → Matrix.unitaryGroup (Fin d0) ℂ} (hU : Measurable U) :
    Measurable (fun x => (U x)⁻¹) := by
  refine Measurable.subtype_mk (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
  change Measurable (fun x => star ((U x).1 j i))
  exact continuous_star.measurable.comp (measurable_unitaryEntryG hU j i)

private lemma measurable_cocycleNatG {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R : X → X} (hR : Measurable R)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) :
    ∀ m : ℕ, Measurable (cocycleNat R A m)
  | 0 => measurable_const
  | m + 1 => measurable_unitary_mulG (hA.comp (hR.iterate m)) (measurable_cocycleNatG hR hA m)

private lemma measurable_cocycleIntG {X : Type*} [MeasurableSpace X] {d0 : ℕ}
    {R R_inv : X → X} (hR : Measurable R) (hR_inv : Measurable R_inv)
    {A : X → Matrix.unitaryGroup (Fin d0) ℂ} (hA : Measurable A) (m : ℤ) :
    Measurable (cocycleInt R R_inv A m) := by
  cases m with
  | ofNat m => exact measurable_cocycleNatG hR hA m
  | negSucc m =>
      exact measurable_unitary_invG
        ((measurable_cocycleNatG hR hA (m + 1)).comp (hR_inv.iterate (m + 1)))

private lemma cocycleNat_succ_rightG {X : Type*} {d0 : ℕ} (R : X → X)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) :
    ∀ (k : ℕ) (y : X), cocycleNat R A (k + 1) y = cocycleNat R A k (R y) * A y
  | 0, y => by simp [cocycleNat]
  | k + 1, y => by
      change A (R^[k + 1] y) * cocycleNat R A (k + 1) y =
        (A (R^[k] (R y)) * cocycleNat R A k (R y)) * A y
      rw [cocycleNat_succ_rightG R A k y, Function.iterate_succ_apply, mul_assoc]

private lemma iterate_act_eqG {X : Type*} [MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (w : Fin r → ℤ) :
    ∀ (k : ℕ) (x : X), (T.act w)^[k] x = T.act ((k : ℤ) • w) x
  | 0, x => by simp [T.act_zero]
  | k + 1, x => by
      rw [Function.iterate_succ_apply', iterate_act_eqG T w k x, ← T.act_add]
      congr 1; push_cast; rw [add_smul, one_smul, add_comm]

private lemma cocycleInt_add_oneG {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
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
      rw [iterate_act_eqG]
  | negSucc n =>
      cases n with
      | zero =>
          have h0 : Int.negSucc 0 + 1 = 0 := rfl
          rw [h0]
          change (1 : Matrix.unitaryGroup (Fin d0) ℂ) =
            A (T.act ((-1 : ℤ) • v) x) * (A (T.act (-v) x) * 1)⁻¹
          rw [neg_one_smul, mul_one, mul_inv_cancel]
      | succ k =>
          have hstep : Int.negSucc (k + 1) + 1 = Int.negSucc k := rfl
          rw [hstep]
          let y := (T.act (-v))^[k + 2] x
          have hy_iter : y = T.act (((k + 2 : ℕ) : ℤ) • (-v)) x :=
            iterate_act_eqG T (-v) (k + 2) x
          have h1_iter : (T.act (-v))^[k + 1] x = T.act (((k + 1 : ℕ) : ℤ) • (-v)) x :=
            iterate_act_eqG T (-v) (k + 1) x
          have hRy : T.act v y = (T.act (-v))^[k + 1] x := by
            rw [hy_iter, h1_iter, ← T.act_add]
            congr 1
            have hk2 : ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
            rw [hk2, add_smul, one_smul]; abel
          have hy_eq : y = T.act (Int.negSucc (k + 1) • v) x := by
            rw [hy_iter]; congr 1
            have hns : (Int.negSucc (k + 1) : ℤ) = -((k + 2 : ℕ) : ℤ) := rfl
            rw [hns, neg_smul, ← smul_neg]
          change (cocycleNat (T.act v) A (k + 1) ((T.act (-v))^[k + 1] x))⁻¹ =
            A (T.act (Int.negSucc (k + 1) • v) x) *
              (cocycleNat (T.act v) A (k + 2) y)⁻¹
          rw [← hy_eq, ← hRy, cocycleNat_succ_rightG (T.act v) A (k + 1) y,
            mul_inv_rev, mul_inv_cancel_left]

private lemma cocycleInt_addG {X : Type*} [MeasurableSpace X] {μ : Measure X} {r d0 : ℕ}
    (T : ZrAction r X μ) (v : Fin r → ℤ)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) (m₁ m₂ : ℤ) (x : X) :
    cocycleInt (T.act v) (T.act (-v)) A (m₁ + m₂) x =
      cocycleInt (T.act v) (T.act (-v)) A m₁ (T.act (m₂ • v) x) *
        cocycleInt (T.act v) (T.act (-v)) A m₂ x := by
  induction m₁ using Int.induction_on with
  | zero => simp [cocycleInt, cocycleNat]
  | succ k ih =>
      have hadd : (k : ℤ) + 1 + m₂ = ((k : ℤ) + m₂) + 1 := by ring
      rw [hadd, cocycleInt_add_oneG, ih, cocycleInt_add_oneG, ← T.act_add, ← add_smul, mul_assoc]
  | pred k ih =>
      have h1 := cocycleInt_add_oneG T v A (-(k : ℤ) - 1 + m₂) x
      have h2 := cocycleInt_add_oneG T v A (-(k : ℤ) - 1) (T.act (m₂ • v) x)
      have heq1 : (-(k : ℤ) - 1 + m₂) + 1 = -(k : ℤ) + m₂ := by ring
      have heq2 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [heq1, ih] at h1
      rw [heq2, ← T.act_add, ← add_smul] at h2
      rw [h2, mul_assoc] at h1
      exact mul_left_cancel h1.symm

private def haarLiftActG {X : Type*} [MeasurableSpace X] {μ : Measure X}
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

private def haarLiftActionG {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {r k : ℕ} (T : ZrAction r X μ) {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) :
    ZrAction (r + 1) (X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ))
      (μ.prod (Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProbG C.d0))) where
  act := haarLiftActG T C
  act_zero p := by
    apply Prod.ext
    · change T.act (cocycleProjHom C.v 0) p.1 = p.1; rw [map_zero, T.act_zero]
    · funext z
      have h0 : (fun c : Fin r => (0 : Fin (r + 1) → ℤ) c.castSucc) = 0 := rfl
      change cocycleInt (T.act C.v) (T.act (-C.v)) C.A 0
          (T.act (z + fun c => (0 : Fin (r + 1) → ℤ) c.castSucc) p.1) *
        p.2 (z + fun c => (0 : Fin (r + 1) → ℤ) c.castSucc) = p.2 z
      rw [h0, add_zero]; simp [cocycleInt, cocycleNat]
  act_add wm₁ wm₂ p := by
    let w₁ : Fin r → ℤ := fun c => wm₁ c.castSucc
    let w₂ : Fin r → ℤ := fun c => wm₂ c.castSucc
    let m₁ : ℤ := wm₁ (Fin.last r)
    let m₂ : ℤ := wm₂ (Fin.last r)
    apply Prod.ext
    · change T.act (cocycleProjHom C.v (wm₁ + wm₂)) p.1 =
        T.act (cocycleProjHom C.v wm₁) (T.act (cocycleProjHom C.v wm₂) p.1)
      rw [map_add, T.act_add]
    · funext z
      have hproj₂ : cocycleProjHom C.v wm₂ = w₂ + m₂ • C.v := by ext c; simp [cocycleProjHom, w₂, m₂]
      have hw_sum : (fun c : Fin r => (wm₁ + wm₂) c.castSucc) = w₁ + w₂ := rfl
      have hm_sum : (wm₁ + wm₂) (Fin.last r) = m₁ + m₂ := rfl
      have hshift : T.act (z + w₁) (T.act (cocycleProjHom C.v wm₂) p.1) =
          T.act (m₂ • C.v) (T.act (z + (w₁ + w₂)) p.1) := by
        rw [hproj₂, ← T.act_add, ← T.act_add]; congr 1; abel
      dsimp only [haarLiftActG]
      rw [hw_sum, hm_sum]
      change cocycleInt (T.act C.v) (T.act (-C.v)) C.A (m₁ + m₂)
          (T.act (z + (w₁ + w₂)) p.1) * p.2 (z + (w₁ + w₂)) =
        cocycleInt (T.act C.v) (T.act (-C.v)) C.A m₁
          (T.act (z + w₁) (T.act (cocycleProjHom C.v wm₂) p.1)) *
        (cocycleInt (T.act C.v) (T.act (-C.v)) C.A m₂
          (T.act ((z + w₁) + w₂) p.1) * p.2 ((z + w₁) + w₂))
      rw [hshift, add_assoc z w₁ w₂, ← mul_assoc,
        ← cocycleInt_addG T C.v C.A m₁ m₂ (T.act (z + (w₁ + w₂)) p.1)]
  mp wm := by
    let U_grp := Matrix.unitaryGroup (Fin C.d0) ℂ
    let ν_U := Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProbG C.d0)
    let w : Fin r → ℤ := fun c => wm c.castSucc
    let m : ℤ := wm (Fin.last r)
    let g : X → ((Fin r → ℤ) → U_grp) → ((Fin r → ℤ) → U_grp) := fun x ω z =>
      cocycleInt (T.act C.v) (T.act (-C.v)) C.A m (T.act (z + w) x) * ω (z + w)
    have hgm : Measurable (Function.uncurry g) := by
      refine Measurable.of_eval fun z => ?_
      have h1 : Measurable (fun p : X × ((Fin r → ℤ) → U_grp) =>
          cocycleInt (T.act C.v) (T.act (-C.v)) C.A m (T.act (z + w) p.1)) :=
        (measurable_cocycleIntG (T.mp C.v).measurable (T.mp (-C.v)).measurable C.hA m).comp
          ((T.mp (z + w)).measurable.comp measurable_fst)
      have h2 : Measurable (fun p : X × ((Fin r → ℤ) → U_grp) => p.2 (z + w)) :=
        (measurable_pi_apply (z + w)).comp measurable_snd
      exact measurable_unitary_mulG h1 h2
    have hg_map : ∀ x : X, Measure.map (g x) ν_U = ν_U := by
      intro x
      have hgx_m : Measurable (g x) :=
        Measurable.of_eval fun z =>
          measurable_unitary_mulG measurable_const (measurable_pi_apply (z + w))
      refine Measure.eq_infinitePi (fun _ : Fin r → ℤ => unitaryHaarProbG C.d0) fun s t ht => ?_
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
        dsimp only [t_sh]; rw [add_sub_cancel_right]
        exact (measurable_unitary_mulG measurable_const measurable_id) (ht z hz)
      dsimp only [ν_U]
      rw [hpre, Measure.infinitePi_pi (fun _ => unitaryHaarProbG C.d0) ht_sh]
      dsimp [s_sh]
      rw [Finset.prod_image (fun z₁ _ z₂ _ h => add_right_cancel h)]
      refine Finset.prod_congr rfl fun z hz => ?_
      dsimp [t_sh]; rw [add_sub_cancel_right]
      have hmul_z : Measurable (fun u : U_grp => U_z z * u) :=
        measurable_unitary_mulG measurable_const measurable_id
      rw [← Measure.map_apply hmul_z (ht z hz),
        map_mul_left_eq_self (unitaryHaarProbG C.d0) (U_z z)]
    exact (T.mp (cocycleProjHom C.v wm)).skew_product hgm (Eventually.of_forall hg_map)

private def haarLiftFG {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} {T : ZrAction r X μ} {P : Fin k → PolyVec r} {l : Fin k}
    (C : AdmissibleCocycle T P l) (f : Fin k → X → ℂ)
    (c : Fin C.d0) (m : Fin k)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) : ℂ :=
  if m = C.i then f C.i p.1 * ((p.2 0).1 C.a c)
  else if m = C.j then f C.j p.1 * starRingEnd ℂ ((p.2 0).1 C.b c)
  else f m p.1

private lemma haarLift_twistedPolyProd_splitG {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r k : ℕ} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (C : AdmissibleCocycle T P l) (f : Fin k → X → ℂ)
    (p : X × ((Fin r → ℤ) → Matrix.unitaryGroup (Fin C.d0) ℂ)) (n : ℤ) :
    let P_tilde : Fin k → PolyVec (r + 1) := fun m =>
      if m = C.i then Fin.snoc (P C.j) C.q else Fin.snoc (P m) 0
    twistedPolyProd T P l (some C) f p.1 n =
      ∑ c : Fin C.d0, polyProd (haarLiftActG T C) P_tilde (haarLiftFG C f c) p n := by
  intro P_tilde
  have hproj_m : ∀ m : Fin k,
      cocycleProjHom C.v (evalPolyVec (P_tilde m) n) = evalPolyVec (P m) n := by
    intro m; dsimp [P_tilde]; split_ifs with hmi
    · subst hmi; ext d
      simp only [cocycleProjHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evalPolyVec,
        Fin.snoc_castSucc, Fin.snoc_last]
      have hq_d := congr_arg (fun p0 : Polynomial ℤ => p0.eval n) (C.hPq d)
      simp only [Pi.sub_apply, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C] at hq_d
      linarith
    · ext d; simp [cocycleProjHom, evalPolyVec]
  have hfactor_other : ∀ (c : Fin C.d0) (m : Fin k), m ≠ C.i → m ≠ C.j →
      haarLiftFG C f c m (haarLiftActG T C (evalPolyVec (P_tilde m) n) p) =
        f m (T.act (evalPolyVec (P m) n) p.1) := by
    intro c m hmi hmj
    unfold haarLiftFG
    rw [ite_eq_right_iff.mpr fun h => absurd h hmi,
      ite_eq_right_iff.mpr fun h => absurd h hmj]
    dsimp [haarLiftActG]; rw [hproj_m m]
  have hfactor_i : ∀ c : Fin C.d0,
      haarLiftFG C f c C.i (haarLiftActG T C (evalPolyVec (P_tilde C.i) n) p) =
        f C.i (T.act (evalPolyVec (P C.i) n) p.1) *
          ((cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
              (T.act (evalPolyVec (P C.j) n) p.1) *
            p.2 (evalPolyVec (P C.j) n)).1 C.a c) := by
    intro c
    unfold haarLiftFG
    rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
    dsimp [haarLiftActG]; rw [hproj_m C.i]
    have hw : (fun d : Fin r => evalPolyVec (P_tilde C.i) n d.castSucc) =
        evalPolyVec (P C.j) n := by ext d; simp [P_tilde, evalPolyVec]
    have hm_last : evalPolyVec (P_tilde C.i) n (Fin.last r) = C.q.eval n := by
      simp [P_tilde, evalPolyVec]
    rw [hw, hm_last, zero_add]
  have hfactor_j : ∀ c : Fin C.d0,
      haarLiftFG C f c C.j (haarLiftActG T C (evalPolyVec (P_tilde C.j) n) p) =
        f C.j (T.act (evalPolyVec (P C.j) n) p.1) *
          starRingEnd ℂ ((p.2 (evalPolyVec (P C.j) n)).1 C.b c) := by
    intro c
    unfold haarLiftFG
    rw [ite_eq_right_iff.mpr fun h => absurd h.symm C.hij,
      ite_eq_left_iff.mpr fun h => absurd rfl h]
    dsimp [haarLiftActG]; rw [hproj_m C.j]
    have hw : (fun d : Fin r => evalPolyVec (P_tilde C.j) n d.castSucc) =
        evalPolyVec (P C.j) n := by ext d; simp [P_tilde, C.hij.symm, evalPolyVec]
    have hm_last : evalPolyVec (P_tilde C.j) n (Fin.last r) = 0 := by
      simp [P_tilde, C.hij.symm, evalPolyVec]
    rw [hw, hm_last, zero_add]; simp [cocycleInt, cocycleNat]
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
      polyProd (haarLiftActG T C) P_tilde (haarLiftFG C f c) p n =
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
        (∏ m ∈ S_rest, haarLiftFG C f c m (haarLiftActG T C (evalPolyVec (P_tilde m) n) p)) =
          ∏ m ∈ S_rest, f m (T.act (evalPolyVec (P m) n) p.1) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hmj : m ≠ C.j := (Finset.mem_erase.mp hm).1
      have hmi : m ≠ C.i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      exact hfactor_other c m hmi hmj
    rw [hrest_eq, hprod_split]; ring
  simp_rw [hprod_split_lift, ← Finset.sum_mul]
  dsimp [twistedPolyProd]
  congr 1
  let M_mat := cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
    (T.act (evalPolyVec (P C.j) n) p.1)
  let U_mat := p.2 (evalPolyVec (P C.j) n)
  have hu_self : U_mat.1 * star U_mat.1 = 1 := by
    simp [Unitary.mul_star_self_of_mem U_mat.2]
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

/-- Unified cocycle-eliminated lift: turns `twistedPolyProd` on `(Y, TY, P, optA)` into a finite
sum of untwisted `polyProd`s on `(X', T', P')` with projection `ρ : ℤ^{r'} →+ ℤ^r`. -/
private lemma exists_lifted_untwisted_system
    {r k : ℕ} (hr : 1 ≤ r)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {Y : Type} [MeasurableSpace Y] {μY : Measure Y} [IsProbabilityMeasure μY]
    (TY : ZrAction r Y μY)
    (optA : Option (AdmissibleCocycle TY P l))
    (f' : Fin k → Y → ℂ) (hf'm : ∀ m, Measurable (f' m)) (hf'b : ∀ m y, ‖f' m y‖ ≤ 1)
    (φT : (Fin r → ℤ) →+ ℤ) (hφT : IsPolyTransverse P l φT) :
    ∃ (r' : ℕ) (_ : 1 ≤ r')
      (X' : Type) (_ : MeasurableSpace X') (μ' : Measure X') (_ : IsProbabilityMeasure μ')
      (T' : ZrAction r' X' μ')
      (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ))
      (projY : X' → Y) (_ : MeasurePreserving projY μ' μY)
      (P' : Fin k → PolyVec r')
      (d0 : ℕ) (_ : 1 ≤ d0)
      (F_base : Fin d0 → Fin k → X' → ℂ),
      IsPolyTransverse P' l (φT.comp ρ) ∧
      degPolyVec (P' l) = degPolyVec (P l) ∧
      (∀ (m : Fin k) (d : Fin r),
        (∑ c : Fin r', Polynomial.C (ρ (Pi.single c 1) d) * P' m c) = P m d) ∧
      (∀ (m : Fin k), m ≠ l → degPolyVec (P' l - P' m) ≤ degPolyVec (P l - P m)) ∧
      (∀ (wm : Fin r' → ℤ) (x' : X'), projY (T'.act wm x') = TY.act (ρ wm) (projY x')) ∧
      (∀ (c : Fin d0) (m : Fin k), Measurable (F_base c m)) ∧
      (∀ (c : Fin d0) (m : Fin k) (x' : X'), ‖F_base c m x'‖ ≤ 1) ∧
      (∀ (c : Fin d0), F_base c l = fun x' => f' l (projY x')) ∧
      (∀ (ψ : Y → ℂ) (x' : X') (n : ℤ),
        twistedPolyProd TY P l optA (Function.update f' l ψ) (projY x') n =
          ∑ c : Fin d0,
            polyProd T'.act P'
              (Function.update (F_base c) l (fun z' => ψ (projY z'))) x' n) := by
  cases optA with
  | none =>
    refine ⟨r, hr, Y, inferInstance, μY, inferInstance, TY, AddMonoidHom.id _, id,
      MeasurePreserving.id μY, P, 1, le_rfl, fun _ => f', hφT, rfl, ?_, fun _ _ => le_rfl,
      fun _ _ => rfl, fun _ => hf'm, fun _ => hf'b, fun _ => rfl, fun ψ y n => ?_⟩
    · intro m d
      rw [Finset.sum_eq_single d]
      · simp
      · intro c _ hcd; simp [Pi.single_eq_of_ne hcd.symm]
      · intro h; exact absurd (Finset.mem_univ d) h
    · simp [twistedPolyProd]
  | some C =>
    let P_tilde : Fin k → PolyVec (r + 1) := fun m =>
      if m = C.i then Fin.snoc (P C.j) C.q else Fin.snoc (P m) 0
    obtain ⟨_, htrans_all, _, _⟩ :=
      theorem_1_d_cocycle_lift hr C.hk P l hPl hdiff C.i C.j C.hij C.hil C.hjl C.q
    have hφ_tilde : IsPolyTransverse P_tilde l (φT.comp (cocycleProjHom C.v)) :=
      (htrans_all C.v C.hPq C.hdeg).2.2 φT hφT
    let U_grp := Matrix.unitaryGroup (Fin C.d0) ℂ
    let Ω_U := (Fin r → ℤ) → U_grp
    let ν_U := Measure.infinitePi (fun _ : Fin r → ℤ => unitaryHaarProbG C.d0)
    refine ⟨r + 1, by omega, Y × Ω_U, inferInstance, μY.prod ν_U, inferInstance,
      haarLiftActionG TY C, cocycleProjHom C.v, Prod.fst, measurePreserving_fst, P_tilde,
      C.d0, C.hd0, haarLiftFG C f', hφ_tilde, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · have hPl_tilde : P_tilde l = Fin.snoc (P l) 0 :=
        ite_eq_right_iff.mpr fun h => absurd h C.hil.symm
      rw [hPl_tilde]
      unfold degPolyVec
      apply le_antisymm
      · refine Finset.sup_le fun c _ => ?_
        refine Fin.lastCases ?_ (fun d => ?_) c
        · simp
        · simp only [Fin.snoc_castSucc]
          exact Finset.le_sup (f := fun d' : Fin r => (P l d').natDegree) (Finset.mem_univ d)
      · refine Finset.sup_le fun d _ => ?_
        have := Finset.le_sup
          (f := fun c : Fin (r + 1) =>
            (Fin.snoc (α := fun _ => Polynomial ℤ) (P l) 0 c).natDegree)
          (Finset.mem_univ d.castSucc)
        simpa using this
    · intro m d
      rw [Fin.sum_univ_castSucc]
      have hcast : ∑ c : Fin r,
          Polynomial.C (cocycleProjHom C.v (Pi.single c.castSucc 1) d) * P_tilde m c.castSucc =
          P_tilde m d.castSucc := by
        rw [Finset.sum_eq_single d]
        · simp [cocycleProjHom]
        · intro c _ hcd
          have hne : c.castSucc ≠ d.castSucc := fun h => hcd (Fin.castSucc_inj.mp h)
          simp [cocycleProjHom, Pi.single_eq_of_ne hne.symm]
        · intro h; exact absurd (Finset.mem_univ d) h
      have hlast : cocycleProjHom C.v (Pi.single (Fin.last r) 1) d = C.v d := by
        simp [cocycleProjHom]
      rw [hcast, hlast]
      dsimp [P_tilde]
      split_ifs with hmi
      · subst hmi
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hqd := C.hPq d
        change P C.i d - P C.j d = C.q * Polynomial.C (C.v d) at hqd
        calc P C.j d + Polynomial.C (C.v d) * C.q
          _ = P C.j d + (P C.i d - P C.j d) := by rw [hqd]; ring
          _ = P C.i d := by ring
      · simp
    · intro m hml
      have hPl_tilde : P_tilde l = Fin.snoc (P l) 0 :=
        ite_eq_right_iff.mpr fun h => absurd h C.hil.symm
      unfold degPolyVec
      refine Finset.sup_le fun c _ => ?_
      change (P_tilde l c - P_tilde m c).natDegree ≤ degPolyVec (P l - P m)
      rw [hPl_tilde]
      by_cases hmi : m = C.i
      · subst hmi
        have hPi_tilde : P_tilde C.i = Fin.snoc (P C.j) C.q :=
          ite_eq_left_iff.mpr fun h => absurd rfl h
        rw [hPi_tilde]
        refine Fin.lastCases ?_ (fun d => ?_) c
        · simp only [Fin.snoc_last]
          simpa using C.hdeg
        · simp only [Fin.snoc_castSucc]
          have heq : P l d - P C.j d = (P l - P C.i) d + C.q * Polynomial.C (C.v d) := by
            have hqd := C.hPq d
            change P C.i d - P C.j d = C.q * Polynomial.C (C.v d) at hqd
            calc P l d - P C.j d = (P l d - P C.i d) + (P C.i d - P C.j d) := by ring
              _ = (P l - P C.i) d + C.q * Polynomial.C (C.v d) := by rw [hqd]; rfl
          rw [heq]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact Finset.le_sup (f := fun d' : Fin r => ((P l - P C.i) d').natDegree)
              (Finset.mem_univ d)
          · exact (Polynomial.natDegree_mul_C_le _ _).trans C.hdeg
      · have hPm_tilde : P_tilde m = Fin.snoc (P m) 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hmi
        rw [hPm_tilde]
        refine Fin.lastCases ?_ (fun d => ?_) c
        · simp
        · simp only [Fin.snoc_castSucc]
          exact Finset.le_sup (f := fun d' : Fin r => ((P l - P m) d').natDegree)
            (Finset.mem_univ d)
    · intro c m
      unfold haarLiftFG
      split_ifs
      · exact ((hf'm C.i).comp measurable_fst).mul
          (measurable_unitaryEntryG ((measurable_pi_apply 0).comp measurable_snd) C.a c)
      · exact ((hf'm C.j).comp measurable_fst).mul
          (Complex.continuous_conj.measurable.comp
            (measurable_unitaryEntryG ((measurable_pi_apply 0).comp measurable_snd) C.b c))
      · exact (hf'm m).comp measurable_fst
    · intro c m p
      unfold haarLiftFG
      split_ifs
      · rw [norm_mul]
        have h1 := hf'b C.i p.1
        have h2 := unitary_entry_norm_le_oneG (p.2 0) C.a c
        nlinarith [norm_nonneg (f' C.i p.1), norm_nonneg ((p.2 0).1 C.a c)]
      · rw [norm_mul, RCLike.norm_conj]
        have h1 := hf'b C.j p.1
        have h2 := unitary_entry_norm_le_oneG (p.2 0) C.b c
        nlinarith [norm_nonneg (f' C.j p.1), norm_nonneg ((p.2 0).1 C.b c)]
      · exact hf'b m p.1
    · intro c; ext p; unfold haarLiftFG
      rw [ite_eq_right_iff.mpr fun (h : l = C.i) => absurd h.symm C.hil,
        ite_eq_right_iff.mpr fun (h : l = C.j) => absurd h.symm C.hjl]
    · intro ψ p n
      have hupd : ∀ c : Fin C.d0,
          haarLiftFG C (Function.update f' l ψ) c =
            Function.update (haarLiftFG C f' c) l (fun z' => ψ z'.1) := by
        intro c; ext m z'
        by_cases hml : m = l
        · subst hml
          simp only [Function.update_self, haarLiftFG,
            ite_eq_right_iff.mpr fun (h : m = C.i) => absurd h.symm C.hil,
            ite_eq_right_iff.mpr fun (h : m = C.j) => absurd h.symm C.hjl]
        · simp only [Function.update_of_ne hml, haarLiftFG]
          split_ifs with hmi hmj
          · subst hmi; simp [Function.update_of_ne C.hil]
          · subst hmj; simp [Function.update_of_ne C.hjl]
          · simp
      rw [haarLift_twistedPolyProd_splitG TY P l C (Function.update f' l ψ) p n]
      exact Finset.sum_congr rfl fun c _ => by rw [hupd c]; rfl

end UnitaryHaarLiftG

/-! #### Multivariate specialization `specY0`, projection `projByHom`, and coefficient extraction -/

private def splitYHG {q M : ℕ} :
    MvPolynomial (Fin (q + M)) ℤ →+* MvPolynomial (Fin M) (MvPolynomial (Fin q) ℤ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (Fin.addCases (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun j => MvPolynomial.X j))

private def unsplitYHG {q M : ℕ} :
    MvPolynomial (Fin M) (MvPolynomial (Fin q) ℤ) →+* MvPolynomial (Fin (q + M)) ℤ :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X (Fin.castAdd M i)))
    (fun j => MvPolynomial.X (Fin.natAdd q j))

private lemma unsplitYHG_splitYHG {q M : ℕ} (F : MvPolynomial (Fin (q + M)) ℤ) :
    unsplitYHG (splitYHG F) = F := by
  have hid : unsplitYHG.comp (splitYHG (q := q) (M := M)) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [splitYHG, unsplitYHG]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [splitYHG, unsplitYHG]
  exact congr_fun (congr_arg DFunLike.coe hid) F

private def specY0 {q M : ℕ} (y : Fin q → ℤ) :
    MvPolynomial (Fin (q + M)) ℤ →+* MvPolynomial (Fin M) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Fin.addCases (fun i => MvPolynomial.C (y i)) (fun j => MvPolynomial.X j))

private def specY0Vec {r q M : ℕ} (y : Fin q → ℤ) (Q : MvPolyVec r (q + M)) : MvPolyVec r M :=
  fun c => specY0 y (Q c)

private lemma eval_specY0 {q M : ℕ} (y : Fin q → ℤ) (F : MvPolynomial (Fin (q + M)) ℤ)
    (h : Fin M → ℤ) :
    MvPolynomial.eval h (specY0 y F) = MvPolynomial.eval (appendVec y h) F := by
  have heq : (MvPolynomial.eval h).comp (specY0 y) = MvPolynomial.eval (appendVec y h) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [specY0]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [specY0, appendVec]
  exact congr_fun (congr_arg DFunLike.coe heq) F

private lemma evalMvPolyVec_specY0Vec {r q M : ℕ} (y : Fin q → ℤ) (Q : MvPolyVec r (q + M))
    (h : Fin M → ℤ) :
    evalMvPolyVec (specY0Vec y Q) h = evalMvPolyVec Q (appendVec y h) := by
  ext c; exact eval_specY0 y (Q c) h

private lemma compHomMv_specY0Vec {r q M : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (y : Fin q → ℤ) (Q : MvPolyVec r (q + M)) :
    compHomMv φ (specY0Vec y Q) = specY0 y (compHomMv φ Q) := by
  unfold compHomMv specY0Vec
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]; congr 1; simp [specY0]

private lemma specY0_eq_map_splitYHG {q M : ℕ} (y : Fin q → ℤ)
    (F : MvPolynomial (Fin (q + M)) ℤ) :
    specY0 y F = MvPolynomial.map (MvPolynomial.eval y) (splitYHG F) := by
  have heq : specY0 (M := M) y =
      (MvPolynomial.map (MvPolynomial.eval y)).comp (splitYHG (q := q) (M := M)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [specY0, splitYHG]
    · intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;> simp [specY0, splitYHG]
  exact congr_fun (congr_arg DFunLike.coe heq) F

private def projByHom {r r' t : ℕ} (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ))
    (R : MvPolyVec r' t) : MvPolyVec r t :=
  fun c => ∑ d : Fin r', MvPolynomial.C (ρ (Pi.single d 1) c) * R d

private lemma evalMvPolyVec_projByHom {r r' t : ℕ} (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ))
    (R : MvPolyVec r' t) (z : Fin t → ℤ) :
    evalMvPolyVec (projByHom ρ R) z = ρ (evalMvPolyVec R z) := by
  have hvec : evalMvPolyVec R z = ∑ d : Fin r', (evalMvPolyVec R z d) • Pi.single d (1 : ℤ) := by
    ext d; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hvec, map_sum]
  simp_rw [map_zsmul]
  ext c
  simp only [evalMvPolyVec, projByHom, map_sum, map_mul, MvPolynomial.eval_C,
    Finset.sum_apply, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun d _ => mul_comm _ _

private lemma projByHom_sub {r r' t : ℕ} (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ))
    (R₁ R₂ : MvPolyVec r' t) :
    projByHom ρ (R₁ - R₂) = projByHom ρ R₁ - projByHom ρ R₂ := by
  ext c : 1
  simp only [projByHom, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma compHomMv_projByHom {r r' t : ℕ} (φT : (Fin r → ℤ) →+ ℤ)
    (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ)) (R : MvPolyVec r' t) :
    compHomMv φT (projByHom ρ R) = compHomMv (φT.comp ρ) R := by
  unfold compHomMv projByHom
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hφρ : φT (ρ (Pi.single d 1)) =
      ∑ c : Fin r, φT (Pi.single c 1) * ρ (Pi.single d 1) c := by
    have hv : ρ (Pi.single d 1) = ∑ c : Fin r, (ρ (Pi.single d 1) c) • Pi.single c (1 : ℤ) := by
      ext c; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
  simp only [AddMonoidHom.comp_apply, hφρ, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, ← map_mul]

private lemma compHomMv_totalDegree_le_degMvPolyVec {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : MvPolyVec r t) :
    (compHomMv φ Q).totalDegree ≤ degMvPolyVec Q := by
  unfold compHomMv degMvPolyVec
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact Finset.le_sup (f := fun d : Fin r => (Q d).totalDegree) (Finset.mem_univ c)

private lemma partialTotalDeg_le_totalDegreeG {t : ℕ} (mask : Fin t → Bool)
    (f : MvPolynomial (Fin t) ℤ) :
    partialTotalDeg mask f ≤ f.totalDegree := by
  unfold partialTotalDeg MvPolynomial.totalDegree
  refine Finset.sup_le fun s hs => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun s : Fin t →₀ ℕ => s.sum fun _ e => e) hs)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma extract_nonzero_y_coeff0 {q M : ℕ} {F : MvPolynomial (Fin (q + M)) ℤ} (hF : F ≠ 0) :
    ∃ p : MvPolynomial (Fin q) ℤ, p ≠ 0 ∧
      ∀ y : Fin q → ℤ, MvPolynomial.eval y p ≠ 0 → specY0 y F ≠ 0 := by
  have hsplit_ne : splitYHG F ≠ 0 := fun h0 => hF (by rw [← unsplitYHG_splitYHG F, h0, map_zero])
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hsplit_ne
  refine ⟨(splitYHG F).coeff α, MvPolynomial.mem_support_iff.mp hα, fun y hy h0 => ?_⟩
  rw [specY0_eq_map_splitYHG] at h0
  have hc : (MvPolynomial.map (MvPolynomial.eval y) (splitYHG F)).coeff α = 0 := by
    rw [h0]; rfl
  rw [MvPolynomial.coeff_map] at hc
  exact hy hc

private lemma extract_pos_h_deg_y_coeff0 {q M : ℕ} {F : MvPolynomial (Fin (q + M)) ℤ}
    (hF : 1 ≤ partialTotalDeg (extendMaskTrue (fun _ : Fin q => false)) F) :
    ∃ p : MvPolynomial (Fin q) ℤ, p ≠ 0 ∧
      ∀ y : Fin q → ℤ, MvPolynomial.eval y p ≠ 0 → 1 ≤ (specY0 y F).totalDegree := by
  have hex_α : ∃ α : Fin M →₀ ℕ,
      1 ≤ α.sum (fun _ e => e) ∧ (splitYHG F).coeff α ≠ 0 := by
    by_contra hall
    push Not at hall
    have htd0 : (splitYHG F).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α hα => ?_)
      by_contra hge1
      exact MvPolynomial.mem_support_iff.mp hα (hall α (by omega))
    let p₀ : MvPolynomial (Fin q) ℤ := (splitYHG F).coeff 0
    have hsplit_C : splitYHG F = MvPolynomial.C p₀ :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hF_ren : F = MvPolynomial.rename (Fin.castAdd M) p₀ := by
      rw [← unsplitYHG_splitYHG F, hsplit_C]
      have hc_eq : (unsplitYHG (q := q) (M := M)).comp MvPolynomial.C =
          (MvPolynomial.rename (Fin.castAdd M)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [unsplitYHG]
        · intro i; simp [unsplitYHG]
      exact congr_fun (congr_arg DFunLike.coe hc_eq) p₀
    have hptd0 : partialTotalDeg (extendMaskTrue (fun _ : Fin q => false)) F ≤ 0 := by
      rw [hF_ren]
      unfold partialTotalDeg
      refine Finset.sup_le fun s hs => ?_
      rw [MvPolynomial.mem_support_iff] at hs
      have hex_d : ∃ d : Fin q →₀ ℕ, d.mapDomain (Fin.castAdd M) = s := by
        by_contra hno; push Not at hno
        exact hs (MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => absurd hu (hno u))
      rcases hex_d with ⟨d, rfl⟩
      have hsum0 : ∑ idx ∈ Finset.univ.filter
          (fun idx : Fin (q + M) => extendMaskTrue (fun _ : Fin q => false) idx = true),
          (d.mapDomain (Fin.castAdd M)) idx = 0 := by
        refine Finset.sum_eq_zero fun idx hidx => ?_
        have htrue := (Finset.mem_filter.mp hidx).2
        rcases Fin.addCases (m := q) (n := M)
          (motive := fun x => (∃ i, x = Fin.castAdd M i) ∨ (∃ j, x = Fin.natAdd q j))
          (fun i => Or.inl ⟨i, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) idx with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exfalso
          have : extendMaskTrue (fun _ : Fin q => false) (Fin.castAdd M i) = false := by
            simp [extendMaskTrue]
          rw [this] at htrue; cases htrue
        · rw [Finsupp.mapDomain_of_notMem_range]
          rintro ⟨i, hi⟩
          have : (Fin.castAdd M i).val = (Fin.natAdd q j).val := congrArg Fin.val hi
          simp at this; omega
      omega
    omega
  rcases hex_α with ⟨α, hα_deg, hα_ne⟩
  refine ⟨(splitYHG F).coeff α, hα_ne, fun y hy => ?_⟩
  rw [specY0_eq_map_splitYHG]
  have hmem : α ∈ (MvPolynomial.map (MvPolynomial.eval y) (splitYHG F)).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact hy
  exact hα_deg.trans
    (Finset.le_sup (f := fun s : Fin M →₀ ℕ => s.sum fun _ e => e) hmem)

/-- Core bridge from Proposition 9's symbolic PET box inequality on `(X', T')` to power-saving
`L^2(μ')` decay for any `g ∈ gaussProdFamily Gdec`. -/
private lemma sympet_poly_box_to_L2_decay
    {r r' p nL nO : ℕ}
    {Z Xdec X' : Type} [MeasurableSpace Z] [MeasurableSpace Xdec] [MeasurableSpace X']
    {μZ : Measure Z} {μdec : Measure Xdec} {μ' : Measure X'}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec] [IsProbabilityMeasure μ']
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (T' : ZrAction r' X' μ')
    (ρ : (Fin r' → ℤ) →+ (Fin r → ℤ))
    (π' : X' → Z × Xdec)
    (hπ'_mp : MeasurePreserving π' μ' (μZ.prod μdec))
    (hπ'_eq : ∀ (wm : Fin r' → ℤ) (x' : X'),
      π' (T'.act wm x') = (prodZrAction TZ Gdec.T).act (ρ wm) (π' x'))
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    {g : Z × Xdec → ℂ} (hg : g ∈ gaussProdFamily (Z := Z) Gdec)
    (Ql : Fin nL → ParamPolyVec r' p) (σl : Fin nL → ℕ)
    (Qo : Fin nO → ParamPolyVec r' p) (σo : Fin nO → ℕ)
    (out : SymPETOutput r' p)
    (hout_ineq : ∀ (X₀ : Type) [MeasurableSpace X₀] (μ₀ : Measure X₀) [IsProbabilityMeasure μ₀]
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
    (y : Fin p → ℤ)
    (hR_y : ∀ j : Fin out.L, specY0Vec y (projByHom ρ (out.R j)) ≠ 0)
    (hc_y : ∀ η η' : Fin out.S_card, η ≠ η' →
      1 ≤ degMvPolyVec (specY0Vec y (projByHom ρ (out.c η)) -
        specY0Vec y (projByHom ρ (out.c η')))) :
    ∃ (K_y γ_y : ℝ), 0 < K_y ∧ 0 < γ_y ∧
      ∀ (go : Fin nO → X' → ℂ), (∀ b, Measurable (go b)) → (∀ b x', ‖go b x'‖ ≤ 1) →
        ∀ N : ℕ, 1 ≤ N →
          ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
            (∏ a : Fin nL, conjPow (σl a)
              (g (π' (T'.act (evalParamPolyVec (Ql a) n y) x')))) *
            (∏ b : Fin nO, conjPow (σo b)
              (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ'
          ≤ K_y * (N : ℝ) ^ (-γ_y) := by
  let TX := prodZrAction TZ Gdec.T
  have hCQ_pos : 0 < out.C_Q := out.hC
  let K : ℕ := 2 ^ out.L * out.S_card
  have h2L_even : 2 ^ out.L = 2 * 2 ^ (out.L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel out.hL, pow_succ']
  have hK2 : 2 ≤ K := by
    dsimp [K]; rw [h2L_even, mul_assoc]
    have : 1 ≤ 2 ^ (out.L - 1) * out.S_card := Nat.mul_pos Nat.one_le_two_pow out.hS
    omega
  have hKeven : Even K := ⟨2 ^ (out.L - 1) * out.S_card, by dsimp [K]; rw [h2L_even]; ring⟩
  let γ₀ : ℝ := ((K / 2 : ℕ) : ℝ) * δ
  have hK_half : 1 ≤ K / 2 := by omega
  have hγ₀_pos : 0 < γ₀ := mul_pos (Nat.cast_pos.mpr hK_half) hδ
  obtain ⟨Cg, hCg_pos, hCg⟩ :=
    qmix_of_gaussProdFamily_poly TZ Gdec C_spec δ hC_spec hδ hdecay K hK2 hKeven hg
  have hgm_b : Measurable g ∧ ∀ p, ‖g p‖ ≤ 1 := by
    rcases hg with ⟨a_g, F₀_g, t_g, ha_gm, ha_gb, rfl⟩
    refine ⟨(ha_gm.comp measurable_fst).mul
      ((measurable_gaussCenteredExp Gdec F₀_g t_g).comp measurable_snd), fun p => ?_⟩
    rw [norm_mul]
    have h1 := ha_gb p.1
    have h2 := norm_gaussCenteredExp_le_one Gdec F₀_g t_g p.2
    nlinarith [norm_nonneg (a_g p.1), norm_nonneg (gaussCenteredExp Gdec F₀_g t_g p.2)]
  let φ_dec : ℝ → ℝ := fun t => Cg * (1 + max t 0) ^ (-γ₀)
  obtain ⟨C_bad, hCbad_nn, hsep⟩ :=
    box_separation_sum_bound_profile out.hL out.hS TX
      (fun j => specY0Vec y (projByHom ρ (out.R j)))
      (fun η => specY0Vec y (projByHom ρ (out.c η)))
      out.tau hR_y hc_y g hgm_b.2 φ_dec
      (fun t _ => mul_nonneg hCg_pos.le (Real.rpow_nonneg (by positivity) _))
      (fun t₁ t₂ ht₁ hle => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by rw [max_eq_left ht₁, max_eq_left (ht₁.trans hle)]; linarith)
          (neg_nonpos.mpr hγ₀_pos.le)) hCg_pos.le)
      (fun F hF ε_v => by
        simpa [φ_dec, max_eq_left (Nat.cast_nonneg (minInfSep F))] using hCg F hF ε_v)
  let θ : ℝ := ((2 : ℝ) ^ (out.M + out.L - 1))⁻¹
  have hθ0 : 0 < θ := inv_pos.mpr (pow_pos zero_lt_two _)
  have hθ1 : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let γ_y : ℝ := min (θ / 2) (γ₀ * θ / 2)
  have hγ_y : 0 < γ_y := lt_min (half_pos hθ0) (by positivity)
  let K_y : ℝ :=
    (out.C_Q) ^ θ + (out.C_Q * C_bad) ^ θ + (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) ^ θ + 2
  have hK_y : 0 < K_y := by
    have h1 : 0 ≤ (out.C_Q * C_bad) ^ θ := Real.rpow_nonneg (mul_nonneg out.hC.le hCbad_nn) _
    have h2 : 0 ≤ (out.C_Q) ^ θ := Real.rpow_nonneg out.hC.le _
    have h3 : 0 ≤ (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) ^ θ :=
      Real.rpow_nonneg (by positivity) _
    dsimp [K_y]; linarith
  refine ⟨K_y, γ_y, hK_y, hγ_y, fun go hgom hgob N hN1 => ?_⟩
  let fl' : X' → ℂ := fun x' => g (π' x')
  have hfl'm : Measurable fl' := hgm_b.1.comp hπ'_mp.measurable
  have hfl'b : ∀ x', ‖fl' x'‖ ≤ 1 := fun x' => hgm_b.2 (π' x')
  by_cases hN2 : 2 ≤ N
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hsubI : IsSubintervalOf N (Finset.Icc (1 : ℤ) (N : ℤ)) :=
      ⟨fun n hn => Finset.mem_Icc.mp hn,
       fun a ha b hb c hac hcb => Finset.mem_Icc.mpr
         ⟨(Finset.mem_Icc.mp ha).1.trans hac, hcb.trans (Finset.mem_Icc.mp hb).2⟩⟩
    have hpet := hout_ineq X' μ' T' N hN1 y (Finset.Icc (1 : ℤ) (N : ℤ)) hsubI
      fl' hfl'm hfl'b go hgom hgob
    have hbox_push : ∀ (h : Fin out.M → ℤ) (u : Fin out.L → ℤ),
        ∫ x', boxProd T'.act
            (fun j => evalMvPolyVec (out.R j) (appendVec y h)) u
            (fun z' => ∏ η : Fin out.S_card,
              conjPow (out.tau η)
                (fl' (T'.act (evalMvPolyVec (out.c η) (appendVec y h)) z'))) x' ∂μ' =
        ∫ x, boxProd TX.act
            (fun j => evalMvPolyVec (specY0Vec y (projByHom ρ (out.R j))) h) u
            (fun z => ∏ η : Fin out.S_card,
              conjPow (out.tau η)
                (g (TX.act (evalMvPolyVec (specY0Vec y (projByHom ρ (out.c η))) h) z))) x
            ∂(μZ.prod μdec) := by
      intro h u
      have hm_inner : Measurable (fun z : Z × Xdec => ∏ η : Fin out.S_card,
          conjPow (out.tau η)
            (g (TX.act (evalMvPolyVec (specY0Vec y (projByHom ρ (out.c η))) h) z))) :=
        Finset.measurable_prod Finset.univ fun η _ =>
          (measurable_conjPow_local _).comp (hgm_b.1.comp (TX.mp _).measurable)
      have hm_box := measurable_boxProdG TX
        (fun j => evalMvPolyVec (specY0Vec y (projByHom ρ (out.R j))) h) u hm_inner
      have hmap_int := integral_map hπ'_mp.measurable.aemeasurable
        (by rw [hπ'_mp.map_eq]; exact hm_box.aestronglyMeasurable)
      rw [hπ'_mp.map_eq] at hmap_int
      refine (integral_congr_ae (Eventually.of_forall fun x' => ?_)).trans hmap_int.symm
      unfold boxProd
      refine Finset.prod_congr rfl fun ε _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun η _ => ?_
      congr 1
      dsimp only [fl', Function.comp_apply]
      rw [hπ'_eq, hπ'_eq, evalMvPolyVec_specY0Vec, evalMvPolyVec_projByHom]
      congr 2; congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · rw [evalMvPolyVec_specY0Vec, evalMvPolyVec_projByHom, map_zsmul]
      · simp
    simp_rw [hbox_push] at hpet
    have hSP_sub : Fintype.piFinset (fun _ : Fin out.M => Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) ⊆
        Fintype.piFinset (fun _ : Fin out.M => Finset.Ioo (-(N : ℤ)) (N : ℤ)) := by
      intro h hh; rw [Fintype.mem_piFinset] at hh ⊢; intro i
      have hi := Finset.mem_Icc.mp (hh i)
      have hN1Z : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN1
      exact Finset.mem_Ioo.mpr ⟨by linarith, by linarith⟩
    have hbox := hsep N hN2 _ hSP_sub
    have hφ_le : φ_dec (Real.sqrt (N : ℝ)) ≤ Cg * (N : ℝ) ^ (-(γ₀ / 2)) := by
      dsimp [φ_dec]; rw [max_eq_left (Real.sqrt_nonneg _)]
      have h2 := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hNpos)
        (by linarith : Real.sqrt (N : ℝ) ≤ 1 + Real.sqrt (N : ℝ)) (neg_nonpos.mpr hγ₀_pos.le)
      conv_rhs at h2 => rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
      have hexp : (1 / 2 : ℝ) * (-γ₀) = -(γ₀ / 2) := by ring
      rw [hexp] at h2
      exact mul_le_mul_of_nonneg_left h2 hCg_pos.le
    have hcomb : (∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
        (∏ a : Fin nL, conjPow (σl a)
          (fl' (T'.act (evalParamPolyVec (Ql a) n y) x'))) *
        (∏ b : Fin nO, conjPow (σo b)
          (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ')
        ^ (2 ^ (out.M + out.L - 1)) ≤
        out.C_Q / (N : ℝ) +
        (out.C_Q * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) +
        (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) * (N : ℝ) ^ (-(γ₀ / 2)) := by
      refine hpet.trans ?_
      have hbox' := hbox.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hφ_le
          (pow_nonneg (mul_nonneg zero_le_two hNpos.le) _)))
      have h1 := mul_le_mul_of_nonneg_left hbox'
        (div_nonneg out.hC.le (pow_nonneg hNpos.le (out.M + out.L)))
      have hML1 : 1 ≤ out.M + out.L := by have := out.hL; omega
      have hterm2 : (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
          (C_bad * (N : ℝ) ^ (out.M + out.L - 1) * Real.sqrt (N : ℝ)) =
          (out.C_Q * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hpow_eq : (N : ℝ) ^ (out.M + out.L) = (N : ℝ) ^ (out.M + out.L - 1) * (N : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hML1]
        rw [hpow_eq, Real.sqrt_eq_rpow, Real.rpow_neg hNpos.le]
        have hsq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hp0 : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hinv_half : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
          calc (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
            _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                rw [div_eq_mul_inv, hsq]
            _ = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
                rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        have hNm1_ne : (N : ℝ) ^ (out.M + out.L - 1) ≠ 0 := pow_ne_zero _ hNpos.ne'
        calc _ = (out.C_Q * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by field_simp
          _ = (out.C_Q * C_bad) * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
      have hterm3 : (out.C_Q / (N : ℝ) ^ (out.M + out.L)) *
          ((2 * (N : ℝ)) ^ (out.M + out.L) * (Cg * (N : ℝ) ^ (-(γ₀ / 2)))) =
          (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) * (N : ℝ) ^ (-(γ₀ / 2)) := by
        rw [mul_pow]
        have hNML_ne : (N : ℝ) ^ (out.M + out.L) ≠ 0 := pow_ne_zero _ hNpos.ne'
        field_simp
      rw [mul_add, hterm2, hterm3] at h1
      linarith
    have hI_nn : 0 ≤ ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
        (∏ a : Fin nL, conjPow (σl a)
          (fl' (T'.act (evalParamPolyVec (Ql a) n y) x'))) *
        (∏ b : Fin nO, conjPow (σo b)
          (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ' :=
      integral_nonneg fun _ => sq_nonneg _
    have hLHS : ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
        (∏ a : Fin nL, conjPow (σl a)
          (fl' (T'.act (evalParamPolyVec (Ql a) n y) x'))) *
        (∏ b : Fin nO, conjPow (σo b)
          (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ' =
        ((∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
          (∏ a : Fin nL, conjPow (σl a)
            (fl' (T'.act (evalParamPolyVec (Ql a) n y) x'))) *
          (∏ b : Fin nO, conjPow (σo b)
            (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ')
          ^ (2 ^ (out.M + out.L - 1))) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn]
      have hmul : ((2 ^ (out.M + out.L - 1) : ℕ) : ℝ) * θ = 1 := by
        dsimp only [θ]; push_cast; exact mul_inv_cancel₀ (by positivity)
      rw [hmul, Real.rpow_one]
    change ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
        (∏ a : Fin nL, conjPow (σl a)
          (fl' (T'.act (evalParamPolyVec (Ql a) n y) x'))) *
        (∏ b : Fin nO, conjPow (σo b)
          (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ^ 2 ∂μ' ≤ _
    rw [hLHS]
    have h1_nn : 0 ≤ out.C_Q / (N : ℝ) := by positivity
    have h2_nn : 0 ≤ (out.C_Q * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (mul_nonneg out.hC.le hCbad_nn) (Real.rpow_nonneg hNpos.le _)
    have h3_nn : 0 ≤ (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) * (N : ℝ) ^ (-(γ₀ / 2)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
    refine (Real.rpow_le_rpow (pow_nonneg hI_nn _) hcomb hθ0.le).trans ?_
    have hsplit := (rpow_add_le_add_rpowG (add_nonneg h1_nn h2_nn) h3_nn hθ0 hθ1).trans
      (add_le_add (rpow_add_le_add_rpowG h1_nn h2_nn hθ0 hθ1) le_rfl)
    refine hsplit.trans ?_
    have hr1 : (out.C_Q / (N : ℝ)) ^ θ ≤ (out.C_Q) ^ θ * (N : ℝ) ^ (-γ_y) := by
      rw [Real.div_rpow out.hC.le hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R ?_) (Real.rpow_nonneg out.hC.le _)
      have : γ_y ≤ θ / 2 := min_le_left _ _
      linarith
    have hr2 : ((out.C_Q * C_bad) * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ θ ≤
        (out.C_Q * C_bad) ^ θ * (N : ℝ) ^ (-γ_y) := by
      rw [Real.mul_rpow (mul_nonneg out.hC.le hCbad_nn) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hNpos.le]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R ?_)
        (Real.rpow_nonneg (mul_nonneg out.hC.le hCbad_nn) _)
      have : γ_y ≤ θ / 2 := min_le_left _ _
      linarith
    have hr3 : ((out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) * (N : ℝ) ^ (-(γ₀ / 2))) ^ θ ≤
        (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) ^ θ * (N : ℝ) ^ (-γ_y) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
        ← Real.rpow_mul hNpos.le]
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R ?_) (by positivity)
      have : γ_y ≤ γ₀ * θ / 2 := min_le_right _ _
      linarith
    calc _ ≤ (out.C_Q) ^ θ * (N : ℝ) ^ (-γ_y) +
            (out.C_Q * C_bad) ^ θ * (N : ℝ) ^ (-γ_y) +
            (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) ^ θ * (N : ℝ) ^ (-γ_y) :=
          add_le_add (add_le_add hr1 hr2) hr3
      _ ≤ K_y * (N : ℝ) ^ (-γ_y) := by
          rw [← add_mul, ← add_mul]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
          dsimp [K_y]; linarith
  · have hNeq1 : N = 1 := by omega
    subst hNeq1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const 1) (Eventually.of_forall fun x' => ?_)).trans ?_
    · have h1 : ‖intervalAvg 1 (Finset.Icc (1 : ℤ) (1 : ℕ)) (fun n =>
          (∏ a : Fin nL, conjPow (σl a) (g (π' (T'.act (evalParamPolyVec (Ql a) n y) x')))) *
          (∏ b : Fin nO, conjPow (σo b) (go b (T'.act (evalParamPolyVec (Qo b) n y) x'))))‖ ≤ 1 := by
        unfold intervalAvg
        simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, inv_one, one_mul, norm_mul]
        have ha1 : ‖∏ a : Fin nL, conjPow (σl a) (g (π' (T'.act (evalParamPolyVec (Ql a) 1 y) x')))‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
            rw [norm_conjPow_local]; exact hfl'b _
        have hb1 : ‖∏ b : Fin nO, conjPow (σo b) (go b (T'.act (evalParamPolyVec (Qo b) 1 y) x'))‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
            rw [norm_conjPow_local]; exact hgob b _
        nlinarith [norm_nonneg (∏ a : Fin nL, conjPow (σl a) (g (π' (T'.act (evalParamPolyVec (Ql a) 1 y) x')))),
          norm_nonneg (∏ b : Fin nO, conjPow (σo b) (go b (T'.act (evalParamPolyVec (Qo b) 1 y) x')))]
      exact pow_le_one₀ (norm_nonneg _) h1
    · simp only [integral_const, probReal_univ, one_smul]
      have h1 : 0 ≤ (out.C_Q * C_bad) ^ θ := Real.rpow_nonneg (mul_nonneg out.hC.le hCbad_nn) _
      have h2 : 0 ≤ (out.C_Q) ^ θ := Real.rpow_nonneg out.hC.le _
      have h3 : 0 ≤ (out.C_Q * (2 : ℝ) ^ (out.M + out.L) * Cg) ^ θ :=
        Real.rpow_nonneg (by positivity) _
      dsimp [K_y]; linarith

/-! #### Shifted polynomial tuple helpers for Case A (`deg ≥ 2`) and Case B (`deg = 1`) -/

private def linShiftG {q : ℕ} (η : Fin q → Bool) : MvPolynomial (Fin q) ℤ :=
  ∑ i : Fin q, if η i then MvPolynomial.X i else 0

private lemma eval_linShiftG {q : ℕ} (η : Fin q → Bool) (y : Fin q → ℤ) :
    MvPolynomial.eval y (linShiftG η) = boolDot η y := by
  unfold linShiftG boolDot
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma linShiftG_sub_ne_zero {q : ℕ} {η η' : Fin q → Bool} (hne : η ≠ η') :
    linShiftG η - linShiftG η' ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  intro hzero
  have hev := congr_arg (MvPolynomial.eval (Pi.single i₀ (1 : ℤ))) hzero
  simp only [map_sub, map_zero, eval_linShiftG, boolDot] at hev
  have hsum : ∀ β : Fin q → Bool,
      (∑ i : Fin q, if β i then (Pi.single i₀ (1 : ℤ) : Fin q → ℤ) i else 0) =
        if β i₀ then 1 else 0 := by
    intro β
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne_i; simp [Pi.single_eq_of_ne hne_i]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum η, hsum η'] at hev
  cases h1 : η i₀ <;> cases h2 : η' i₀ <;> simp_all

private lemma linShiftG_sub_deg_ge_one {q : ℕ} {η η' : Fin q → Bool} (hne : η ≠ η') :
    1 ≤ (linShiftG η - linShiftG η').totalDegree := by
  by_contra hlt
  have htd0 : (linShiftG η - linShiftG η').totalDegree = 0 := by omega
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
  have hev0 : MvPolynomial.eval (0 : Fin q → ℤ) (linShiftG η - linShiftG η') = 0 := by
    rw [map_sub, eval_linShiftG, eval_linShiftG]
    simp [boolDot]
  have hc0 : (linShiftG η - linShiftG η').coeff 0 = 0 := by
    change MvPolynomial.constantCoeff (linShiftG η - linShiftG η') = 0
    rwa [← MvPolynomial.eval_zero]
  rw [hc0, map_zero] at hC
  exact linShiftG_sub_ne_zero hne hC

private def shiftPolyHomG {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    Polynomial ℤ →+* Polynomial (MvPolynomial (Fin q) ℤ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp MvPolynomial.C) (Polynomial.X + Polynomial.C s)

private def shiftParamVecG {r q : ℕ} (Q₀ : PolyVec r) (η : Fin q → Bool) : ParamPolyVec r q :=
  fun c => shiftPolyHomG (linShiftG η) (Q₀ c)

private lemma evalParamPolyVec_shiftParamVecG {r q : ℕ} (Q₀ : PolyVec r) (η : Fin q → Bool)
    (n : ℤ) (y : Fin q → ℤ) :
    evalParamPolyVec (shiftParamVecG Q₀ η) n y = evalPolyVec Q₀ (n + boolDot η y) := by
  have heval : ∀ p : Polynomial ℤ,
      MvPolynomial.eval y ((shiftPolyHomG (linShiftG η) p).eval (MvPolynomial.C n)) =
        p.eval (n + MvPolynomial.eval y (linShiftG η)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂, Polynomial.eval_add]
    | monomial j a =>
        change MvPolynomial.eval y
            ((Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
              (Polynomial.X + Polynomial.C (linShiftG η)) (Polynomial.monomial j a)).eval
              (MvPolynomial.C n)) =
          (Polynomial.monomial j a).eval (n + MvPolynomial.eval y (linShiftG η))
        rw [Polynomial.eval₂_monomial]
        simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_monomial]
  ext c
  dsimp [evalParamPolyVec, shiftParamVecG, evalPolyVec]
  rw [heval (Q₀ c), eval_linShiftG]

private lemma compHomParam_shiftParamVecG {r q : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q₀ : PolyVec r) (η : Fin q → Bool) :
    compHomParam φ (shiftParamVecG Q₀ η) = shiftPolyHomG (linShiftG η) (compHom φ Q₀) := by
  unfold compHomParam compHom shiftParamVecG
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul]; congr 1
  change Polynomial.C (MvPolynomial.C (φ (Pi.single c 1))) =
    Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) _ (Polynomial.C (φ (Pi.single c 1)))
  rw [Polynomial.eval₂_C, RingHom.comp_apply]

private lemma natDegree_X_add_C_pow_leG {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    ∀ j : ℕ, ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).natDegree ≤ j
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ]
      have h1 : (Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      exact Polynomial.natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_X_add_C_pow_leG s j) h1)

private lemma coeff_X_add_C_pow_selfG {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
    ∀ j : ℕ, ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).coeff j = 1
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
        Polynomial.coeff_mul_C, coeff_X_add_C_pow_selfG s j]
      have h0 : ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ j).coeff (j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (Nat.lt_succ_of_le (natDegree_X_add_C_pow_leG s j))
      rw [h0, zero_mul, add_zero]

private lemma coeff_X_add_C_pow_predG {q : ℕ} (s : MvPolynomial (Fin q) ℤ) :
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
        coeff_X_add_C_pow_selfG s (j + 1)]
      have hpred := coeff_X_add_C_pow_predG s hj1
      change ((Polynomial.X + Polynomial.C s) ^ (j + 1)).coeff j =
        MvPolynomial.C ((j + 1 : ℕ) : ℤ) * s at hpred
      rw [hpred, one_mul, ← add_one_mul, ← map_one MvPolynomial.C, ← map_add]
      push_cast; ring_nf

private lemma shiftPolyHomG_as_sum {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    shiftPolyHomG s p =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (MvPolynomial.C (p.coeff j)) *
          (Polynomial.X + Polynomial.C s) ^ j := by
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Polynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (Polynomial.X + Polynomial.C s) (Polynomial.monomial j (p.coeff j)) = _
  rw [Polynomial.eval₂_monomial, RingHom.comp_apply]

private lemma shiftPolyHomG_natDegree_le {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHomG s p).natDegree ≤ p.natDegree := by
  rw [shiftPolyHomG_as_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((natDegree_X_add_C_pow_leG s j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

private lemma shiftPolyHomG_coeff_top {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHomG s p).coeff p.natDegree = MvPolynomial.C (p.coeff p.natDegree) := by
  rw [shiftPolyHomG_as_sum, Finset.sum_range_succ, Polynomial.coeff_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, coeff_X_add_C_pow_selfG, mul_one]
  have h0 : ∑ j ∈ Finset.range p.natDegree,
      (Polynomial.C (MvPolynomial.C (p.coeff j)) *
        (Polynomial.X + Polynomial.C s) ^ j).coeff p.natDegree = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_X_add_C_pow_leG s j).trans_lt (Finset.mem_range.mp hj)),
      mul_zero]
  rw [h0, zero_add]

private lemma shiftPolyHomG_natDegree {q : ℕ} (s : MvPolynomial (Fin q) ℤ) (p : Polynomial ℤ) :
    (shiftPolyHomG s p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine le_antisymm (shiftPolyHomG_natDegree_le s p)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [shiftPolyHomG_coeff_top]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    exact fun hC => hlc (by simpa using congr_arg MvPolynomial.constantCoeff hC)

private lemma shiftPolyHomG_coeff_pred {q : ℕ} (s : MvPolynomial (Fin q) ℤ)
    {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (shiftPolyHomG s p).coeff (p.natDegree - 1) =
      MvPolynomial.C (p.coeff (p.natDegree - 1)) +
        MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) * s := by
  let d := p.natDegree
  have hd_eq : d = (d - 1) + 1 := by omega
  rw [shiftPolyHomG_as_sum]
  change (∑ j ∈ Finset.range (d + 1),
    Polynomial.C (MvPolynomial.C (p.coeff j)) *
      (Polynomial.X + Polynomial.C s) ^ j).coeff (d - 1) = _
  rw [Finset.sum_range_succ]
  conv_lhs => arg 1; arg 1; rw [hd_eq, Finset.sum_range_succ]
  simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  have hlow : ∑ x ∈ Finset.range (d - 1),
      MvPolynomial.C (p.coeff x) *
        ((Polynomial.X + Polynomial.C s : Polynomial (MvPolynomial (Fin q) ℤ)) ^ x).coeff (d - 1) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_X_add_C_pow_leG s x).trans_lt (Finset.mem_range.mp hx)), mul_zero]
  rw [hlow, zero_add, coeff_X_add_C_pow_selfG s (d - 1), mul_one, ← hd_eq,
    coeff_X_add_C_pow_predG s hp, ← mul_assoc, ← map_mul]
  dsimp [d]
  congr 3; ring

private lemma shiftPolyHomG_sub_natDegree_le_pred {q : ℕ} (s₁ s₂ : MvPolynomial (Fin q) ℤ)
    {p : Polynomial ℤ} (D : ℕ) (_ : 1 ≤ D) (hpD : p.natDegree ≤ D) :
    (shiftPolyHomG s₁ p - shiftPolyHomG s₂ p).natDegree ≤ D - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Polynomial.coeff_sub]
  by_cases hgt : p.natDegree < N
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((shiftPolyHomG_natDegree_le s₁ p).trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((shiftPolyHomG_natDegree_le s₂ p).trans_lt hgt), sub_self]
  · have heq : N = p.natDegree := by omega
    rw [heq, shiftPolyHomG_coeff_top, shiftPolyHomG_coeff_top, sub_self]

private lemma shiftPolyHomG_sub_natDegree_eq_pred {q : ℕ} {η η' : Fin q → Bool} (hne : η ≠ η')
    {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p).natDegree =
      p.natDegree - 1 ∧
    (shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p).coeff (p.natDegree - 1) =
      MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) *
        (linShiftG η - linShiftG η') ∧
    shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p ≠ 0 := by
  have hcoeff :
      (shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p).coeff (p.natDegree - 1) =
        MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) *
          (linShiftG η - linShiftG η') := by
    rw [Polynomial.coeff_sub, shiftPolyHomG_coeff_pred (linShiftG η) hp,
      shiftPolyHomG_coeff_pred (linShiftG η') hp]
    ring
  have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hp
  have ha_ne : (p.natDegree : ℤ) * p.coeff p.natDegree ≠ 0 :=
    mul_ne_zero (by omega) (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)
  have hC_ne : (MvPolynomial.C ((p.natDegree : ℤ) * p.coeff p.natDegree) :
      MvPolynomial (Fin q) ℤ) ≠ 0 :=
    fun h0 => ha_ne (by simpa using congr_arg MvPolynomial.constantCoeff h0)
  have hcoeff_ne :
      (shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero hC_ne (linShiftG_sub_ne_zero hne)
  have hpoly_ne : shiftPolyHomG (linShiftG η) p - shiftPolyHomG (linShiftG η') p ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  exact ⟨le_antisymm (shiftPolyHomG_sub_natDegree_le_pred _ _ p.natDegree hp le_rfl)
    (Polynomial.le_natDegree_of_ne_zero hcoeff_ne), hcoeff, hpoly_ne⟩

private lemma compHomParam_natDegree_le_degNG {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ)
    (Q : ParamPolyVec r p) :
    (compHomParam φ Q).natDegree ≤ degN Q := by
  unfold compHomParam degN
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun c hc => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Finset.le_sup (f := fun d : Fin r => (Q d).natDegree) hc)

private lemma sympet_for_shifted_tuple_deg_ge_two {r' k q : ℕ} (hr' : 1 ≤ r')
    (P' : Fin k → PolyVec r') (l : Fin k) (hd2 : 2 ≤ degPolyVec (P' l))
    (φ' : (Fin r' → ℤ) →+ ℤ) (hφ' : IsPolyTransverse P' l φ') :
    let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
    let nO := Fintype.card IdxO
    let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
    let Ql : Fin (2 ^ q) → ParamPolyVec r' q := fun a => shiftParamVecG (P' l) (eL a)
    let σl : Fin (2 ^ q) → ℕ := fun a => boolCard (eL a)
    let Qo : Fin nO → ParamPolyVec r' q := fun b => shiftParamVecG (P' (eO b).1.1) (eO b).2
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
      (∀ η η' : Fin out.S_card, η ≠ η' →
        1 ≤ partialTotalDeg (extendMaskTrue (fun _ : Fin q => false))
          (compHomMv φ' (out.c η - out.c η'))) := by
  intro eL IdxO nO eO Ql σl Qo σo
  let d_l := degPolyVec (P' l)
  have hd_l : 1 ≤ d_l := hφ'.2.1
  have hcomp_l_deg : (compHom φ' (P' l)).natDegree = d_l := hφ'.1
  have hcomp_l_ge1 : 1 ≤ (compHom φ' (P' l)).natDegree := hcomp_l_deg ▸ hd_l
  have hdegN_shift : ∀ Q₀ : PolyVec r', ∀ η : Fin q → Bool,
      degN (shiftParamVecG Q₀ η) = degPolyVec Q₀ := fun Q₀ η =>
    Finset.sup_congr rfl fun c _ => shiftPolyHomG_natDegree (linShiftG η) (Q₀ c)
  have hcomp_sub : ∀ Q₁ Q₂ : ParamPolyVec r' q,
      compHomParam φ' (Q₁ - Q₂) = compHomParam φ' Q₁ - compHomParam φ' Q₂ := by
    intro Q₁ Q₂; unfold compHomParam; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by
      change Polynomial.C (MvPolynomial.C (φ' (Pi.single c 1))) * (Q₁ c - Q₂ c) = _; ring
  have hI1 : ∀ a : Fin (2 ^ q), 1 ≤ degN (Ql a) := fun a => by
    dsimp [Ql]; rw [hdegN_shift]; exact hd_l
  have hP1 : ∀ a : Fin (2 ^ q), (compHomParam φ' (Ql a)).natDegree = degN (Ql a) := fun a => by
    dsimp [Ql]; rw [compHomParam_shiftParamVecG, shiftPolyHomG_natDegree, hdegN_shift, hcomp_l_deg]
  have hQl_diff : ∀ a a' : Fin (2 ^ q), a ≠ a' →
      degN (Ql a - Ql a') = d_l - 1 ∧
      (compHomParam φ' (Ql a - Ql a')).natDegree = d_l - 1 ∧
      compHomParam φ' (Ql a - Ql a') ≠ 0 := by
    intro a a' hne
    have hη_ne : eL a ≠ eL a' := fun h => hne (eL.injective h)
    have hcomp_eq : compHomParam φ' (Ql a - Ql a') =
        shiftPolyHomG (linShiftG (eL a)) (compHom φ' (P' l)) -
          shiftPolyHomG (linShiftG (eL a')) (compHom φ' (P' l)) := by
      rw [hcomp_sub, compHomParam_shiftParamVecG, compHomParam_shiftParamVecG]
    obtain ⟨hdeg_c, _, hne_c⟩ := shiftPolyHomG_sub_natDegree_eq_pred hη_ne hcomp_l_ge1
    rw [hcomp_l_deg] at hdeg_c
    have hdegN_le : degN (Ql a - Ql a') ≤ d_l - 1 :=
      Finset.sup_le fun c _ => shiftPolyHomG_sub_natDegree_le_pred _ _ d_l hd_l
        (Finset.le_sup (f := fun c' : Fin r' => (P' l c').natDegree) (Finset.mem_univ c))
    have hdegN_ge : d_l - 1 ≤ degN (Ql a - Ql a') := by
      rw [← hdeg_c, ← hcomp_eq]; exact compHomParam_natDegree_le_degNG φ' (Ql a - Ql a')
    exact ⟨le_antisymm hdegN_le hdegN_ge, hcomp_eq ▸ hdeg_c, hcomp_eq ▸ hne_c⟩
  have hI3 : ∀ a a' : Fin (2 ^ q), a ≠ a' → Ql a - Ql a' ≠ 0 := by
    intro a a' hne hzero
    exact (hQl_diff a a' hne).2.2 (by rw [hzero]; simp [compHomParam])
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
    let A_vec : ParamPolyVec r' q := shiftParamVecG (P' l) η - shiftParamVecG (P' l) η'
    let B_vec : ParamPolyVec r' q := shiftParamVecG (P' l - P' m) η'
    have hsplit_vec : Ql a - Qo b = A_vec + B_vec := by
      ext c : 1
      dsimp [Ql, Qo, A_vec, B_vec, shiftParamVecG, η, m, η']
      change shiftPolyHomG (linShiftG η) (P' l c) - shiftPolyHomG (linShiftG η') (P' m c) =
        (shiftPolyHomG (linShiftG η) (P' l c) - shiftPolyHomG (linShiftG η') (P' l c)) +
          shiftPolyHomG (linShiftG η') (P' l c - P' m c)
      rw [map_sub]; abel
    have hB_degN : degN B_vec = d_m := hdegN_shift (P' l - P' m) η'
    have hB_comp_deg : (compHomParam φ' B_vec).natDegree = d_m := by
      dsimp [B_vec]; rw [compHomParam_shiftParamVecG, shiftPolyHomG_natDegree, hcomp_m_deg]
    by_cases hη : η = η'
    · have hA0 : A_vec = 0 := by dsimp [A_vec]; rw [hη, sub_self]
      rw [hsplit_vec, hA0, zero_add]
      exact ⟨hB_degN ▸ hd_m, hB_comp_deg.trans hB_degN.symm⟩
    · have hA_c_le : ∀ c : Fin r', (A_vec c).natDegree ≤ d_l - 1 := fun c =>
        shiftPolyHomG_sub_natDegree_le_pred _ _ d_l hd_l
          (Finset.le_sup (f := fun c' : Fin r' => (P' l c').natDegree) (Finset.mem_univ c))
      have hB_c_le : ∀ c : Fin r', (B_vec c).natDegree ≤ d_m := fun c => by
        dsimp [B_vec, shiftParamVecG]; rw [shiftPolyHomG_natDegree]
        exact Finset.le_sup (f := fun c' : Fin r' => ((P' l - P' m) c').natDegree)
          (Finset.mem_univ c)
      have hcomp_add : compHomParam φ' (A_vec + B_vec) =
          compHomParam φ' A_vec + compHomParam φ' B_vec := by
        unfold compHomParam; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => by
          change Polynomial.C (MvPolynomial.C (φ' (Pi.single c 1))) * (A_vec c + B_vec c) = _; ring
      have hA_comp_eq : compHomParam φ' A_vec =
          shiftPolyHomG (linShiftG η) (compHom φ' (P' l)) -
            shiftPolyHomG (linShiftG η') (compHom φ' (P' l)) := by
        dsimp [A_vec]; rw [hcomp_sub, compHomParam_shiftParamVecG, compHomParam_shiftParamVecG]
      obtain ⟨hA_cdeg, hA_ccoeff, _⟩ := shiftPolyHomG_sub_natDegree_eq_pred hη hcomp_l_ge1
      rw [hcomp_l_deg] at hA_cdeg hA_ccoeff
      rw [hsplit_vec]
      rcases lt_trichotomy (d_l - 1) d_m with hlt | heq | hgt
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_m :=
          Finset.sup_le fun c _ => (Polynomial.natDegree_add_le _ _).trans
            (max_le ((hA_c_le c).trans hlt.le) (hB_c_le c))
        have hc_deg : (compHomParam φ' (A_vec + B_vec)).natDegree = d_m := by
          rw [hcomp_add, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · exact hB_comp_deg
          · rw [hA_comp_eq, hA_cdeg, hB_comp_deg]; exact hlt
        have hdeg_eq : degN (A_vec + B_vec) = d_m :=
          le_antisymm hdeg_le (hc_deg ▸ compHomParam_natDegree_le_degNG φ' (A_vec + B_vec))
        exact ⟨hdeg_eq ▸ hd_m, hc_deg.trans hdeg_eq.symm⟩
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_l - 1 :=
          Finset.sup_le fun c _ => (Polynomial.natDegree_add_le _ _).trans
            (max_le (hA_c_le c) (heq ▸ hB_c_le c))
        have htop_ne : (compHomParam φ' (A_vec + B_vec)).coeff (d_l - 1) ≠ 0 := by
          rw [hcomp_add, Polynomial.coeff_add, hA_comp_eq, hA_ccoeff]
          have hB_top : (compHomParam φ' B_vec).coeff (d_l - 1) =
              MvPolynomial.C ((compHom φ' (P' l - P' m)).coeff (d_l - 1)) := by
            dsimp [B_vec]; rw [compHomParam_shiftParamVecG]
            have hdeg_pm : (compHom φ' (P' l - P' m)).natDegree = d_l - 1 :=
              hcomp_m_deg.trans heq.symm
            conv_lhs => rw [← hdeg_pm]
            rw [shiftPolyHomG_coeff_top, hdeg_pm]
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
          have hev_lhs : MvPolynomial.eval (0 : Fin q → ℤ)
              (MvPolynomial.C a₁ * (linShiftG η - linShiftG η') +
                MvPolynomial.C ((compHom φ' (P' l - P' m)).coeff (d_l - 1))) =
              (compHom φ' (P' l - P' m)).coeff (d_l - 1) := by
            rw [map_add, map_mul, map_sub, eval_linShiftG, eval_linShiftG]
            simp [boolDot]
          rw [hev_lhs, map_zero] at hev0
          rw [hev0, map_zero, add_zero] at hsum0
          have hC_ne : (MvPolynomial.C a₁ : MvPolynomial (Fin q) ℤ) ≠ 0 :=
            fun h0 => ha₁_ne (by simpa using congr_arg MvPolynomial.constantCoeff h0)
          exact mul_ne_zero hC_ne (linShiftG_sub_ne_zero hη) hsum0
        have hc_ge : d_l - 1 ≤ (compHomParam φ' (A_vec + B_vec)).natDegree :=
          Polynomial.le_natDegree_of_ne_zero htop_ne
        have hc_le : (compHomParam φ' (A_vec + B_vec)).natDegree ≤ degN (A_vec + B_vec) :=
          compHomParam_natDegree_le_degNG φ' (A_vec + B_vec)
        have hdeg_eq : degN (A_vec + B_vec) = d_l - 1 := le_antisymm hdeg_le (hc_ge.trans hc_le)
        have hc_eq : (compHomParam φ' (A_vec + B_vec)).natDegree = d_l - 1 :=
          le_antisymm (hc_le.trans hdeg_le) hc_ge
        exact ⟨by dsimp [d_l] at hdeg_eq; omega, hc_eq.trans hdeg_eq.symm⟩
      · have hdeg_le : degN (A_vec + B_vec) ≤ d_l - 1 :=
          Finset.sup_le fun c _ => (Polynomial.natDegree_add_le _ _).trans
            (max_le (hA_c_le c) ((hB_c_le c).trans hgt.le))
        have hc_deg' : (compHomParam φ' (A_vec + B_vec)).natDegree = d_l - 1 := by
          rw [hcomp_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · rw [hA_comp_eq]; exact hA_cdeg
          · rw [hA_comp_eq, hA_cdeg, hB_comp_deg]; exact hgt
        have hdeg_eq : degN (A_vec + B_vec) = d_l - 1 :=
          le_antisymm hdeg_le (hc_deg' ▸ compHomParam_natDegree_le_degNG φ' (A_vec + B_vec))
        exact ⟨by dsimp [d_l] at hdeg_eq; omega, hc_deg'.trans hdeg_eq.symm⟩
  obtain ⟨out, hpet0, htrans⟩ := proposition_9_sympet (p := q) hr' Nat.one_le_two_pow
    Ql σl Qo σo hI1 (fun a b => (hQo_diff a b).1) hI3
  obtain ⟨hR_ne, _, hptd⟩ := htrans φ' hP1 (fun a b => (hQo_diff a b).2) hP3
  refine ⟨out, hpet0, hR_ne, hptd (fun _ => false) fun a a' hne => Or.inl ?_⟩
  rw [(hQl_diff a a' hne).1]
  dsimp [d_l]; omega

private lemma cube_polyProd_reindexG {X' : Type*} {r' k q : ℕ}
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
        (fl (act (evalParamPolyVec (shiftParamVecG (P' l) (eL a)) n y) x))) *
    (∏ b : Fin nO,
      conjPow (boolCard (eO b).2)
        (F_fn (eO b).2 (eO b).1.1
          (act (evalParamPolyVec (shiftParamVecG (P' (eO b).1.1) (eO b).2) n y) x))) := by
  intro eL IdxO nO eO
  have hsplit_each : ∀ η : Fin q → Bool,
      conjPow (boolCard η) (polyProd act P' (F_fn η) x (n + boolDot η y)) =
        conjPow (boolCard η) (fl (act (evalPolyVec (P' l) (n + boolDot η y)) x)) *
        ∏ m : {m : Fin k // m ≠ l},
          conjPow (boolCard η)
            (F_fn η m.1 (act (evalPolyVec (P' m.1) (n + boolDot η y)) x)) := by
    intro η
    unfold polyProd
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), conjPow_mul_local,
      hfl_eq η, conjPow_prod_local]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase l) (p := fun m : Fin k => m ≠ l)]
    intro m; simp
  simp_rw [hsplit_each, Finset.prod_mul_distrib, evalParamPolyVec_shiftParamVecG]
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

private lemma zero_count_any_degG {t : ℕ} (Q : MvPolynomial (Fin t) ℤ) (hQ : Q ≠ 0)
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
    have hQ_const : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc_ne : Q.coeff 0 ≠ 0 := by
      intro hc0; apply hQ; rw [hQ_const, hc0, map_zero]
    have hempty : (Fintype.piFinset (fun _ : Fin t => Finset.Ioo (-(N : ℤ)) (N : ℤ))).filter
        (fun x => MvPolynomial.eval x Q = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _; rw [hQ_const, MvPolynomial.eval_C]; exact hc_ne
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-! #### Helpers for Case B (`degPolyVec (P l) = 1`): affine evaluation, binomial expansion, and `μ_y` decay -/

private lemma evalPolyVec_add_of_deg_one {r : ℕ} {Q : PolyVec r}
    (hd : degPolyVec Q = 1) (n m : ℤ) :
    evalPolyVec Q (n + m) = evalPolyVec Q n + m • leadPolyVec Q := by
  ext c
  have hc_le : (Q c).natDegree < 2 := by
    have : (Q c).natDegree ≤ degPolyVec Q :=
      Finset.le_sup (f := fun d : Fin r => (Q d).natDegree) (Finset.mem_univ c)
    omega
  have hsum := Polynomial.as_sum_range' (Q c) 2 hc_le
  dsimp [evalPolyVec, leadPolyVec]
  rw [hd]
  conv_lhs => rw [hsum]
  conv_rhs => arg 1; rw [hsum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_monomial, pow_zero, pow_one, mul_one]
  ring

private def shiftIntPolyVec {r : ℕ} (s : ℤ) (Q : PolyVec r) : PolyVec r :=
  fun c => (Q c).comp (Polynomial.X + Polynomial.C s)

private lemma eval_shiftIntPolyVec {r : ℕ} (s : ℤ) (Q : PolyVec r) (n : ℤ) :
    evalPolyVec (shiftIntPolyVec s Q) n = evalPolyVec Q (n + s) := by
  ext c; simp [evalPolyVec, shiftIntPolyVec, Polynomial.eval_comp]

private lemma shiftIntPoly_natDegree_and_top (s : ℤ) (p : Polynomial ℤ) :
    (p.comp (Polynomial.X + Polynomial.C s)).natDegree = p.natDegree ∧
    (p.comp (Polynomial.X + Polynomial.C s)).coeff p.natDegree = p.coeff p.natDegree := by
  have hq_deg : (Polynomial.X + Polynomial.C s : Polynomial ℤ).natDegree = 1 :=
    Polynomial.natDegree_X_add_C s
  have hq_lc : (Polynomial.X + Polynomial.C s : Polynomial ℤ).leadingCoeff = 1 :=
    Polynomial.leadingCoeff_X_add_C s
  have hnd : (p.comp (Polynomial.X + Polynomial.C s)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, hq_deg, mul_one]
  refine ⟨hnd, ?_⟩
  conv_lhs => rw [← hnd]
  change (p.comp (Polynomial.X + Polynomial.C s)).leadingCoeff = p.leadingCoeff
  rw [Polynomial.leadingCoeff_comp (by rw [hq_deg]; decide), hq_lc, one_pow, mul_one]

private lemma deg_and_lead_sub_shift_of_deg_one {r : ℕ} {Pl Pm : PolyVec r}
    (hd1 : degPolyVec Pl = 1) (hdiff : IsNonconstPolyVec (Pl - Pm)) (s : ℤ) :
    degPolyVec (Pl - shiftIntPolyVec s Pm) = degPolyVec (Pl - Pm) ∧
    leadPolyVec (Pl - shiftIntPolyVec s Pm) = leadPolyVec (Pl - Pm) := by
  let D := degPolyVec (Pl - Pm)
  have hD1 : 1 ≤ D := hdiff
  have hcoord : ∀ c : Fin r,
      ((Pl - shiftIntPolyVec s Pm) c).natDegree ≤ D ∧
      ((Pl - shiftIntPolyVec s Pm) c).coeff D = ((Pl - Pm) c).coeff D := by
    intro c
    have hPl_le1 : (Pl c).natDegree ≤ 1 := by
      rw [← hd1]; exact Finset.le_sup (f := fun d => (Pl d).natDegree) (Finset.mem_univ c)
    have hdiff_leD : ((Pl - Pm) c).natDegree ≤ D :=
      Finset.le_sup (f := fun d => ((Pl - Pm) d).natDegree) (Finset.mem_univ c)
    obtain ⟨hPm_s_deg, hPm_s_top⟩ := shiftIntPoly_natDegree_and_top s (Pm c)
    have hPm_leD : (Pm c).natDegree ≤ D := by
      have heq : Pm c = Pl c - (Pl - Pm) c := by change Pm c = Pl c - (Pl c - Pm c); ring
      rw [heq]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hPl_le1.trans hD1) hdiff_leD)
    refine ⟨?_, ?_⟩
    · change (Pl c - (Pm c).comp (Polynomial.X + Polynomial.C s)).natDegree ≤ D
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (hPl_le1.trans hD1) (hPm_s_deg ▸ hPm_leD))
    · change (Pl c - (Pm c).comp (Polynomial.X + Polynomial.C s)).coeff D =
        (Pl c - Pm c).coeff D
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
      congr 1
      rcases lt_or_eq_of_le hPm_leD with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPm_s_deg ▸ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      · conv_lhs => rw [← heq]
        conv_rhs => rw [← heq]
        exact hPm_s_top
  have hdeg_le : degPolyVec (Pl - shiftIntPolyVec s Pm) ≤ D :=
    Finset.sup_le fun c _ => (hcoord c).1
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp (leadPolyVec_ne_zeroG (Pl - Pm) hdiff)
  have hcoeff_ne : ((Pl - shiftIntPolyVec s Pm) c₀).coeff D ≠ 0 := by
    rw [(hcoord c₀).2]; exact hc₀
  have hdeg_ge : D ≤ degPolyVec (Pl - shiftIntPolyVec s Pm) :=
    (Polynomial.le_natDegree_of_ne_zero hcoeff_ne).trans
      (Finset.le_sup (f := fun d => ((Pl - shiftIntPolyVec s Pm) d).natDegree) (Finset.mem_univ c₀))
  have hdeg_eq : degPolyVec (Pl - shiftIntPolyVec s Pm) = D := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg_eq, ?_⟩
  ext c; unfold leadPolyVec; rw [hdeg_eq]; exact (hcoord c).2

private def constParamPolyVec {r : ℕ} (Q : PolyVec r) : ParamPolyVec r 0 :=
  fun c => (Q c).map MvPolynomial.C

private lemma evalParamPolyVec_constParamPolyVec {r : ℕ} (Q : PolyVec r)
    (n : ℤ) (y : Fin 0 → ℤ) :
    evalParamPolyVec (constParamPolyVec Q) n y = evalPolyVec Q n := by
  ext c
  dsimp [evalParamPolyVec, constParamPolyVec, evalPolyVec]
  induction (Q c) using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.map_add, Polynomial.eval_add, map_add, ih₁, ih₂, Polynomial.eval_add]
  | monomial j a =>
      simp

private lemma degN_constParamPolyVec {r : ℕ} (Q : PolyVec r) :
    degN (constParamPolyVec Q) = degPolyVec Q := by
  unfold degN degPolyVec constParamPolyVec
  refine Finset.sup_congr rfl fun c _ => ?_
  exact Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ) (Q c)

private lemma compHomParam_constParamPolyVec {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : PolyVec r) :
    compHomParam φ (constParamPolyVec Q) = (compHom φ Q).map MvPolynomial.C := by
  unfold compHomParam compHom constParamPolyVec
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C]

/-- Binomial product expansion of `2^q` shifted centered Gaussian exponentials into their expectation
`μ_y` plus a finite linear combination of `gaussCenteredExp Gdec`. -/
private lemma binomial_prod_gaussCenteredExp
    {r q : ℕ} {Xdec : Type*} [MeasurableSpace Xdec]
    {μdec : Measure Xdec} [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (v_l : Fin r → ℤ) (y : Fin q → ℤ) :
    let B_y : Xdec → ℂ := fun ω =>
      ∏ η : Fin q → Bool,
        conjPow (boolCard η) (gaussCenteredExp Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω))
    let F_y : Finset (Fin r → ℤ) :=
      (Finset.univ : Finset (Fin q → Bool)).biUnion
        (fun η => F₀.image (fun p => p + (boolDot η y) • v_l))
    let t_y : Finset (Fin q → Bool) → (Fin r → ℤ) → ℝ := fun S u =>
      ∑ η ∈ S, ∑ p ∈ F₀,
        if p + (boolDot η y) • v_l = u then (-1 : ℝ) ^ (boolCard η) * t p else 0
    let α_y : Finset (Fin q → Bool) → ℂ := fun S =>
      (2 : ℂ) * ((1 / 2 : ℂ) ^ (2 ^ q)) *
        (-gaussCharConst Gdec F₀ t) ^ ((Finset.univ \ S).card)
    ∀ ω : Xdec,
      B_y ω = (∫ ω', B_y ω' ∂μdec) +
        ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
          α_y S * gaussCenteredExp Gdec F_y (t_y S) ω := by
  intro B_y F_y t_y α_y
  have hlin_eq : ∀ (S : Finset (Fin q → Bool)) (ω : Xdec),
      gaussLinComb Gdec F_y (t_y S) ω =
        ∑ η ∈ S, (-1 : ℝ) ^ (boolCard η) *
          gaussLinComb Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω) := by
    intro S ω
    unfold gaussLinComb
    dsimp [t_y]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : p + (boolDot η y) • v_l ∈ F_y :=
      Finset.mem_biUnion.mpr ⟨η, Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
    rw [Finset.sum_eq_single (p + (boolDot η y) • v_l)]
    · simp only [↓reduceIte, Gdec.stationary ((boolDot η y) • v_l) p ω]
      ring
    · intro u _ hne
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne, zero_mul]
    · intro hnot; exact absurd hmem hnot
  let C_const : ℂ := ((1 / 2 : ℂ) ^ (2 ^ q)) *
    ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
      (-gaussCharConst Gdec F₀ t) ^ ((Finset.univ \ S).card) *
        gaussCharConst Gdec F_y (t_y S)
  have hpt : ∀ ω : Xdec,
      B_y ω = C_const +
        ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
          α_y S * gaussCenteredExp Gdec F_y (t_y S) ω := by
    intro ω
    dsimp [B_y]
    simp_rw [conjPow_gaussCenteredExp, Finset.prod_mul_distrib]
    have hcard_univ : (Finset.univ : Finset (Fin q → Bool)).card = 2 ^ q := by simp
    rw [Finset.prod_const, hcard_univ]
    have hexpand := Finset.prod_add (s := (Finset.univ : Finset (Fin q → Bool)))
      (f := fun η => Complex.exp (Complex.I * (((-1 : ℝ) ^ (boolCard η) *
        gaussLinComb Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω) : ℝ) : ℂ)))
      (g := fun _ => -gaussCharConst Gdec F₀ t)
    simp only [← sub_eq_add_neg] at hexpand
    rw [hexpand]
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
        (∏ η ∈ S, Complex.exp (Complex.I * (((-1 : ℝ) ^ (boolCard η) *
          gaussLinComb Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω) : ℝ) : ℂ))) *
        (∏ _η ∈ Finset.univ \ S, (-gaussCharConst Gdec F₀ t)) =
        (-gaussCharConst Gdec F₀ t) ^ ((Finset.univ \ S).card) *
          ((2 : ℂ) * gaussCenteredExp Gdec F_y (t_y S) ω + gaussCharConst Gdec F_y (t_y S)) := by
      intro S _
      rw [Finset.prod_const, mul_comm, ← Complex.exp_sum]
      congr 1
      have hsum_I : (∑ η ∈ S, Complex.I * (((-1 : ℝ) ^ (boolCard η) *
          gaussLinComb Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω) : ℝ) : ℂ)) =
          Complex.I * (gaussLinComb Gdec F_y (t_y S) ω : ℂ) := by
        rw [hlin_eq S ω, Complex.ofReal_sum, Finset.mul_sum]
      rw [hsum_I]
      unfold gaussCenteredExp
      ring
    rw [Finset.sum_congr rfl hterm]
    dsimp [C_const, α_y]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun S _ => by ring
  have hint_S : ∀ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
      Integrable (fun ω => α_y S * gaussCenteredExp Gdec F_y (t_y S) ω) μdec := fun S _ =>
    Integrable.of_bound
      (measurable_const.mul (measurable_gaussCenteredExp Gdec F_y (t_y S))).aestronglyMeasurable
      ‖α_y S‖ (Eventually.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussCenteredExp_le_one _ _ _ _))
  have hint_sum : Integrable
      (fun ω => ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
        α_y S * gaussCenteredExp Gdec F_y (t_y S) ω) μdec :=
    integrable_finsetSum _ hint_S
  have hmean : ∫ ω', B_y ω' ∂μdec = C_const := by
    simp_rw [hpt]
    rw [integral_add (integrable_const C_const) hint_sum, integral_const,
      probReal_univ, one_smul, integral_finsetSum _ hint_S]
    have h0 : ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
        ∫ ω', α_y S * gaussCenteredExp Gdec F_y (t_y S) ω' ∂μdec = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      rw [integral_const_mul, integral_gaussCenteredExp_eq_zero, mul_zero]
    rw [h0, add_zero]
  intro ω
  rw [hmean]
  exact hpt ω

/-- Cesàro cube decay of the `2^q`-point Gaussian expectation `‖μ_y‖` over `y ∈ [0, H)^q`
when `1 ≤ q` and `v_l ≠ 0`. -/
private lemma cesaro_gauss_cube_mean_tendsto_zero
    {r q : ℕ} (hq : 1 ≤ q)
    {Z Xdec : Type*} [MeasurableSpace Z] [MeasurableSpace Xdec]
    {μZ : Measure Z} {μdec : Measure Xdec}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (v_l : Fin r → ℤ) (hv_l : v_l ≠ 0) :
    let B_y : (Fin q → ℤ) → Xdec → ℂ := fun y ω =>
      ∏ η : Fin q → Bool,
        conjPow (boolCard η) (gaussCenteredExp Gdec F₀ t (Gdec.T.act ((boolDot η y) • v_l) ω))
    Tendsto (fun H : ℕ =>
      ((H : ℝ) ^ q)⁻¹ *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
          ‖∫ ω, B_y (fun i => (h i : ℤ)) ω ∂μdec‖)
      atTop (𝓝 0) := by
  intro B_y
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hv_l
  have hvc₀ : 1 ≤ (v_l c₀).natAbs := Int.natAbs_pos.mpr hc₀
  let K : ℕ := 2 ^ q
  have h2q_even : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ']
  have hK2 : 2 ≤ K := by
    dsimp [K]; rw [h2q_even]
    have : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
    omega
  have hKeven : Even K := ⟨2 ^ (q - 1), by dsimp [K]; rw [h2q_even]; ring⟩
  let γ_q : ℝ := ((K / 2 : ℕ) : ℝ) * δ
  have hK_half : 1 ≤ K / 2 := by omega
  have hγ_pos : 0 < γ_q := mul_pos (Nat.cast_pos.mpr hK_half) hδ
  let g_one : Z × Xdec → ℂ := fun p => (1 : ℂ) * gaussCenteredExp Gdec F₀ t p.2
  have hg_one : g_one ∈ gaussProdFamily (Z := Z) Gdec :=
    ⟨fun _ => 1, F₀, t, measurable_const, fun _ => by simp, rfl⟩
  obtain ⟨Cg, hCg_pos, hCg⟩ :=
    qmix_of_gaussProdFamily_poly TZ Gdec C_spec δ hC_spec hδ hdecay K hK2 hKeven hg_one
  let pairs := (Finset.univ : Finset (Fin q → Bool)).offDiag
  let D_sum : ℝ := ∑ pair ∈ pairs.attach,
    3 * (((linShiftG pair.1.1 - linShiftG pair.1.2).totalDegree : ℕ) : ℝ) *
      (2 : ℝ) ^ (q - 1)
  have hD_nn : 0 ≤ D_sum := Finset.sum_nonneg fun _ _ => by positivity
  refine squeeze_zero'
    (Eventually.of_forall fun H => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (Filter.eventually_atTop.mpr ⟨1, fun H hH1 => ?_⟩)
    (by
      have ht1 : Tendsto (fun H : ℕ => D_sum * (H : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul D_sum
      have ht2 : Tendsto (fun H : ℕ => Cg * (H : ℝ) ^ (-(γ_q / 2))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (half_pos hγ_pos)).comp
          tendsto_natCast_atTop_atTop).const_mul Cg
      simpa using ht1.add ht2)
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  let boxQ := Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(H : ℤ)) (H : ℤ))
  let badQ : Finset (Fin q → ℤ) :=
    pairs.attach.biUnion fun pair =>
      boxQ.filter fun y =>
        |((MvPolynomial.eval y (linShiftG pair.1.1 - linShiftG pair.1.2) : ℤ) : ℝ)| <
          Real.sqrt (H : ℝ)
  have hbad_card : (badQ.card : ℝ) ≤ D_sum * (H : ℝ) ^ (q - 1) * Real.sqrt (H : ℝ) := by
    have h1_nat : badQ.card ≤ ∑ pair ∈ pairs.attach,
        (boxQ.filter fun y =>
          |((MvPolynomial.eval y (linShiftG pair.1.1 - linShiftG pair.1.2) : ℤ) : ℝ)| <
            Real.sqrt (H : ℝ)).card :=
      Finset.card_biUnion_le
    have h1 : (badQ.card : ℝ) ≤ ∑ pair ∈ pairs.attach,
        ((boxQ.filter fun y =>
          |((MvPolynomial.eval y (linShiftG pair.1.1 - linShiftG pair.1.2) : ℤ) : ℝ)| <
            Real.sqrt (H : ℝ)).card : ℝ) := by
      exact_mod_cast h1_nat
    have hB1 : 1 ≤ Real.sqrt (H : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg H)]
      exact_mod_cast hH1
    refine h1.trans ?_
    calc ∑ pair ∈ pairs.attach, ((boxQ.filter _).card : ℝ)
      _ ≤ ∑ pair ∈ pairs.attach,
            3 * (((linShiftG pair.1.1 - linShiftG pair.1.2).totalDegree : ℕ) : ℝ) *
              ((2 * H : ℝ) ^ (q - 1)) * Real.sqrt (H : ℝ) :=
          Finset.sum_le_sum fun pair _ =>
            lemma_8_c_small_value_count hq _
              (linShiftG_sub_ne_zero (Finset.mem_offDiag.mp pair.2).2.2)
              (linShiftG_sub_deg_ge_one (Finset.mem_offDiag.mp pair.2).2.2)
              H hH1 (Real.sqrt (H : ℝ)) hB1
      _ = D_sum * (H : ℝ) ^ (q - 1) * Real.sqrt (H : ℝ) := by
          dsimp only [D_sum]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [mul_pow]; ring
  let B_H := Fintype.piFinset (fun _ : Fin q => Finset.range H)
  let castVec : (Fin q → ℕ) → (Fin q → ℤ) := fun h i => (h i : ℤ)
  have hinj : Function.Injective castVec := fun h₁ h₂ heq => by
    ext i; exact Int.ofNat.inj (congr_fun heq i)
  have hcast_mem : ∀ h ∈ B_H, castVec h ∈ boxQ := by
    intro h hh; rw [Fintype.mem_piFinset] at hh ⊢; intro i
    have hi := Finset.mem_range.mp (hh i)
    simp only [Finset.mem_Ioo, castVec]; omega
  rw [← Finset.sum_filter_add_sum_filter_not B_H (fun h => castVec h ∈ badQ)]
  have hBy_le1 : ∀ y : Fin q → ℤ, ‖∫ ω, B_y y ω ∂μdec‖ ≤ 1 := by
    intro y
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const 1) (Eventually.of_forall fun ω => ?_)).trans (by simp)
    dsimp [B_y]; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
      rw [norm_conjPow_local]; exact norm_gaussCenteredExp_le_one _ _ _ _
  have hbad_sum : ∑ h ∈ B_H.filter (fun h => castVec h ∈ badQ),
      ‖∫ ω, B_y (castVec h) ω ∂μdec‖ ≤
      D_sum * (H : ℝ) ^ (q - 1) * Real.sqrt (H : ℝ) := by
    calc ∑ h ∈ B_H.filter (fun h => castVec h ∈ badQ), ‖∫ ω, B_y (castVec h) ω ∂μdec‖
      _ ≤ ∑ _h ∈ B_H.filter (fun h => castVec h ∈ badQ), (1 : ℝ) :=
          Finset.sum_le_sum fun h _ => hBy_le1 (castVec h)
      _ = ((B_H.filter (fun h => castVec h ∈ badQ)).card : ℝ) := by simp
      _ = (((B_H.filter (fun h => castVec h ∈ badQ)).image castVec).card : ℝ) := by
          rw [Finset.card_image_of_injective _ hinj]
      _ ≤ (badQ.card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun y hy => ?_)
          rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
          exact (Finset.mem_filter.mp hh).2
      _ ≤ D_sum * (H : ℝ) ^ (q - 1) * Real.sqrt (H : ℝ) := hbad_card
  have hgood_sum : ∑ h ∈ B_H.filter (fun h => castVec h ∉ badQ),
      ‖∫ ω, B_y (castVec h) ω ∂μdec‖ ≤
      ((H : ℝ) ^ q) * (Cg * (H : ℝ) ^ (-(γ_q / 2))) := by
    have hgood_term : ∀ h ∈ B_H.filter (fun h => castVec h ∉ badQ),
        ‖∫ ω, B_y (castVec h) ω ∂μdec‖ ≤ Cg * (H : ℝ) ^ (-(γ_q / 2)) := by
      intro h hh
      rw [Finset.mem_filter] at hh
      let y := castVec h
      have hy_box : y ∈ boxQ := hcast_mem h hh.1
      let Vmap : (Fin q → Bool) → (Fin r → ℤ) := fun η => (boolDot η y) • v_l
      have hsep : ∀ η η' : Fin q → Bool, η ≠ η' →
          Real.sqrt (H : ℝ) ≤ (vecInfNorm (Vmap η - Vmap η') : ℝ) := by
        intro η η' hne
        have hp_mem : (η, η') ∈ pairs :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
        have hnot : y ∉ boxQ.filter (fun w =>
            |((MvPolynomial.eval w (linShiftG η - linShiftG η') : ℤ) : ℝ)| < Real.sqrt (H : ℝ)) :=
          fun hm => hh.2 (Finset.mem_biUnion.mpr ⟨⟨(η, η'), hp_mem⟩, Finset.mem_attach _ _, hm⟩)
        rw [Finset.mem_filter] at hnot; push Not at hnot
        have hge := hnot hy_box
        rw [map_sub, eval_linShiftG, eval_linShiftG] at hge
        have hnat_eq : |((boolDot η y - boolDot η' y : ℤ) : ℝ)| =
            ((boolDot η y - boolDot η' y).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hnat_eq] at hge
        have hle_nat : (boolDot η y - boolDot η' y).natAbs ≤ vecInfNorm (Vmap η - Vmap η') := by
          calc (boolDot η y - boolDot η' y).natAbs
            _ ≤ (boolDot η y - boolDot η' y).natAbs * (v_l c₀).natAbs :=
                Nat.le_mul_of_pos_right _ hvc₀
            _ = ((Vmap η - Vmap η') c₀).natAbs := by
                dsimp [Vmap]; rw [← Int.natAbs_mul]; congr 1
                simp [sub_mul]
            _ ≤ vecInfNorm (Vmap η - Vmap η') :=
                Finset.le_sup (f := fun c => ((Vmap η - Vmap η') c).natAbs) (Finset.mem_univ c₀)
        exact hge.trans (by exact_mod_cast hle_nat)
      have hVinj : Function.Injective Vmap := by
        intro η η' hEq; by_contra hne
        have hge := hsep η η' hne
        have h0 : vecInfNorm (Vmap η - Vmap η') = 0 := by rw [hEq, sub_self]; simp [vecInfNorm]
        rw [h0, Nat.cast_zero] at hge
        linarith [Real.sqrt_pos.mpr hHpos]
      let F : Finset (Fin r → ℤ) := Finset.univ.image Vmap
      have hFcard : F.card = K := by
        rw [Finset.card_image_of_injective _ hVinj]; simp [K]
      have hFmin : Real.sqrt (H : ℝ) ≤ (minInfSep F : ℝ) := by
        rcases Finset.one_lt_card.mp (by omega : 1 < F.card) with ⟨a, ha, b, hb, hab⟩
        have himg_ne : (F.offDiag.image (fun p => vecInfNorm (p.1 - p.2))).Nonempty :=
          ⟨vecInfNorm (a - b), Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩
        obtain ⟨m, hm⟩ := Finset.min_of_nonempty himg_ne
        have hmin_eq : minInfSep F = m := by unfold minInfSep; rw [hm]; rfl
        rw [hmin_eq]
        rcases Finset.mem_image.mp (Finset.mem_of_min hm) with ⟨⟨v₁, v₂⟩, hv, rfl⟩
        rw [Finset.mem_offDiag] at hv
        rcases Finset.mem_image.mp hv.1 with ⟨η₁, _, rfl⟩
        rcases Finset.mem_image.mp hv.2.1 with ⟨η₂, _, rfl⟩
        exact hsep η₁ η₂ fun h => hv.2.2 (congrArg Vmap h)
      let ε_v : (Fin r → ℤ) → ℕ := fun v =>
        if h : ∃ η : Fin q → Bool, Vmap η = v then boolCard h.choose else 0
      have hint_eq : ∫ ω, B_y y ω ∂μdec =
          ∫ p, ∏ v ∈ F, conjPow (ε_v v) (g_one ((prodZrAction TZ Gdec.T).act v p))
            ∂(μZ.prod μdec) := by
        have hsplit : ∀ p : Z × Xdec,
            (∏ v ∈ F, conjPow (ε_v v) (g_one ((prodZrAction TZ Gdec.T).act v p))) =
              (fun _ : Z => (1 : ℂ)) p.1 * B_y y p.2 := by
          intro p
          dsimp only
          rw [one_mul, Finset.prod_image (fun a _ b _ h => hVinj h)]
          refine Finset.prod_congr rfl fun η _ => ?_
          have hex : ∃ η' : Fin q → Bool, Vmap η' = Vmap η := ⟨η, rfl⟩
          have hch : hex.choose = η := hVinj hex.choose_spec
          simp [ε_v, hch, g_one, prodZrAction, Vmap]
        simp_rw [hsplit]
        rw [integral_prod_mul (fun _ : Z => (1 : ℂ)) (B_y y),
          integral_const, probReal_univ, one_smul, one_mul]
      rw [hint_eq]
      refine (hCg F hFcard ε_v).trans ?_
      have h1 : Real.sqrt (H : ℝ) ≤ 1 + (minInfSep F : ℝ) := by linarith
      have h2 := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hHpos) h1 (neg_nonpos.mpr hγ_pos.le)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hHpos.le] at h2
      have hexp : (1 / 2 : ℝ) * (-γ_q) = -(γ_q / 2) := by ring
      rw [hexp] at h2
      exact mul_le_mul_of_nonneg_left h2 hCg_pos.le
    calc ∑ h ∈ B_H.filter (fun h => castVec h ∉ badQ), ‖∫ ω, B_y (castVec h) ω ∂μdec‖
      _ ≤ ∑ _h ∈ B_H.filter (fun h => castVec h ∉ badQ), (Cg * (H : ℝ) ^ (-(γ_q / 2))) :=
          Finset.sum_le_sum hgood_term
      _ = ((B_H.filter (fun h => castVec h ∉ badQ)).card : ℝ) * (Cg * (H : ℝ) ^ (-(γ_q / 2))) := by simp
      _ ≤ ((H : ℝ) ^ q) * (Cg * (H : ℝ) ^ (-(γ_q / 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCg_pos.le (Real.rpow_nonneg hHpos.le _))
          have hcard : (B_H.filter (fun h => castVec h ∉ badQ)).card ≤ H ^ q :=
            (Finset.card_filter_le _ _).trans (by simp [B_H, Fintype.card_piFinset])
          exact_mod_cast hcard
  have hsum_le := add_le_add hbad_sum hgood_sum
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (pow_nonneg hHpos.le q))
  refine hmul.trans_eq ?_
  rw [mul_add]
  congr 1
  · have hHq : (H : ℝ) ^ q = (H : ℝ) ^ (q - 1) * (H : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    rw [hHq, Real.sqrt_eq_rpow, Real.rpow_neg hHpos.le]
    have hsq : (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ) = (H : ℝ) := by
      rw [← Real.rpow_add hHpos]; norm_num
    have hp0 : (H : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hHpos _).ne'
    have hinv_half : (H : ℝ) ^ (1 / 2 : ℝ) / (H : ℝ) = ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      calc (H : ℝ) ^ (1 / 2 : ℝ) / (H : ℝ)
        _ = (H : ℝ) ^ (1 / 2 : ℝ) * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, hsq]
        _ = ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    have hHm1_ne : (H : ℝ) ^ (q - 1) ≠ 0 := pow_ne_zero _ hHpos.ne'
    calc _ = D_sum * ((H : ℝ) ^ (1 / 2 : ℝ) / (H : ℝ)) := by field_simp
      _ = D_sum * ((H : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hinv_half]
      _ = _ := by norm_num
  · have hHq_ne : (H : ℝ) ^ q ≠ 0 := pow_ne_zero _ hHpos.ne'
    field_simp

/-! #### Single-generator simultaneous nilsequence vanishing via Host–Kra (`lemma_7_c_host_kra`) -/

private lemma single_gen_nilsequence_vanish_poly
    (hHK : HostKraCriterionInput)
    {r k : ℕ} (hr : 1 ≤ r)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {Z Xdec Y : Type} [MeasurableSpace Z] [MeasurableSpace Xdec] [MeasurableSpace Y]
    {μZ : Measure Z} {μdec : Measure Xdec} {μY : Measure Y}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec] [IsProbabilityMeasure μY]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (TY : ZrAction r Y μY) (π : Y → Z × Xdec)
    (hπ : IsCommutingExtension (prodZrAction TZ Gdec.T) TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (f' : Fin k → Y → ℂ) (hf'm : ∀ m, Measurable (f' m)) (hf'b : ∀ m y, ‖f' m y‖ ≤ 1)
    {g : Z × Xdec → ℂ} (hg : g ∈ gaussProdFamily (Z := Z) Gdec) :
    ∀ᵐ y₀ ∂μY, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      Tendsto (fun N : ℕ =>
        weightedAvg N w
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => g (π y))) y₀))
        atTop (𝓝 0) := by
  let TX := prodZrAction TZ Gdec.T
  obtain ⟨φT, hφT⟩ := exists_isPolyTransverseG P l hPl hdiff
  obtain ⟨r', hr', X', mX', μ', hμ'_prob, T', ρ, projY, hprojY_mp, P', d0, hd0, F_base,
    hφ', hdeg_Pl', hP'_proj, hP'_diff_le, hprojY_eq, hF_m, hF_b, _, htwist_split⟩ :=
    exists_lifted_untwisted_system hr P l hPl hdiff TY optA f' hf'm hf'b φT hφT
  letI : MeasurableSpace X' := mX'
  haveI : IsProbabilityMeasure μ' := hμ'_prob
  let π' : X' → Z × Xdec := fun x' => π (projY x')
  have hπ'_mp : MeasurePreserving π' μ' (μZ.prod μdec) := hπ.mp.comp hprojY_mp
  have hπ'_eq : ∀ (wm : Fin r' → ℤ) (x' : X'), π' (T'.act wm x') = TX.act (ρ wm) (π' x') :=
    fun wm x' => by dsimp [π']; rw [hprojY_eq, hπ.equivariant]
  let f1 : Fin k → Y → ℂ := Function.update f' l (fun y => g (π y))
  have hgm_b : Measurable g ∧ ∀ p, ‖g p‖ ≤ 1 := by
    rcases hg with ⟨a_g, F₀_g, t_g, ha_gm, ha_gb, rfl⟩
    refine ⟨(ha_gm.comp measurable_fst).mul
      ((measurable_gaussCenteredExp Gdec F₀_g t_g).comp measurable_snd), fun p => ?_⟩
    rw [norm_mul]
    have h1 := ha_gb p.1
    have h2 := norm_gaussCenteredExp_le_one Gdec F₀_g t_g p.2
    nlinarith [norm_nonneg (a_g p.1), norm_nonneg (gaussCenteredExp Gdec F₀_g t_g p.2)]
  have hf1m : ∀ m, Measurable (f1 m) := by
    intro m; by_cases hm : m = l
    · subst hm; simp [f1]; exact hgm_b.1.comp hπ.mp.measurable
    · simp [f1, hm, hf'm]
  have hf1b : ∀ m y, ‖f1 m y‖ ≤ 1 := by
    intro m y; by_cases hm : m = l
    · subst hm; simp [f1]; exact hgm_b.2 (π y)
    · simp [f1, hm, hf'b]
  let cubeSeq : ∀ q : ℕ, (Fin q → ℤ) → Y → ℤ → ℂ := fun q y y₀ n =>
    ∏ η : Fin q → Bool,
      conjPow (boolCard η) (twistedPolyProd TY P l optA f1 y₀ (n + boolDot η y))
  have hcube_meas : ∀ (q : ℕ) (y : Fin q → ℤ) (n : ℤ),
      Measurable (fun y₀ => cubeSeq q y y₀ n) := fun q y n =>
    Finset.measurable_prod Finset.univ fun η _ =>
      (measurable_conjPow_local _).comp
        (measurable_twistedPolyProdG TY P l optA f1 hf1m (n + boolDot η y))
  have hcube_bdd : ∀ (q : ℕ) (y : Fin q → ℤ) (y₀ : Y) (n : ℤ),
      ‖cubeSeq q y y₀ n‖ ≤ 1 := fun q y y₀ n => by
    dsimp [cubeSeq]; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
      rw [norm_conjPow_local]; exact twistedPolyProd_norm_le_oneG TY P l optA f1 hf1b y₀ _
  -- Unified cube correlation bound covering both `2 ≤ degPolyVec (P l)` and `degPolyVec (P l) = 1`
  have hcube_unified : ∀ q : ℕ, 1 ≤ q →
      ∃ bound_q : (Fin q → ℤ) → ℝ,
        (∀ y, 0 ≤ bound_q y) ∧
        Tendsto (fun H : ℕ =>
          ((H : ℝ) ^ q)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              bound_q (fun i => (h i : ℤ)))
          atTop (𝓝 0) ∧
        (∀ y : Fin q → ℤ, ∀ᵐ y₀ ∂μY, ∀ δ' > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
          gowersNorm 1 N (cubeSeq q y y₀) < bound_q y + δ') := by
    intro q hq
    by_cases hd2 : 2 ≤ degPolyVec (P l)
    · -- Case A: `2 ≤ degPolyVec (P l)`
      have hd2' : 2 ≤ degPolyVec (P' l) := hdeg_Pl'.symm ▸ hd2
      obtain ⟨out, hpet0, hR_ne, hc_ptd⟩ :=
        sympet_for_shifted_tuple_deg_ge_two (q := q) hr' P' l hd2' (φT.comp ρ) hφ'
      let R_proj : Fin out.L → MvPolyVec r (q + out.M) := fun j => projByHom ρ (out.R j)
      let c_proj : Fin out.S_card → MvPolyVec r (q + out.M) := fun η => projByHom ρ (out.c η)
      have hR_proj_ne : ∀ j : Fin out.L, compHomMv φT (R_proj j) ≠ 0 := by
        intro j; rw [compHomMv_projByHom]; exact hR_ne j
      let offS := (Finset.univ : Finset (Fin out.S_card)).offDiag
      have hc_proj_ptd : ∀ pair : offS,
          1 ≤ partialTotalDeg (extendMaskTrue (fun _ : Fin q => false))
            (compHomMv φT (c_proj pair.1.1 - c_proj pair.1.2)) := by
        intro pair
        dsimp [c_proj]
        rw [← projByHom_sub, compHomMv_projByHom]
        exact hc_ptd pair.1.1 pair.1.2 (Finset.mem_offDiag.mp pair.2).2.2
      choose pR hpR_ne hpR_spec using fun j : Fin out.L =>
        extract_nonzero_y_coeff0 (hR_proj_ne j)
      choose pC hpC_ne hpC_spec using fun pair : offS =>
        extract_pos_h_deg_y_coeff0 (hc_proj_ptd pair)
      let P_bad : MvPolynomial (Fin q) ℤ :=
        (∏ i : Fin q, MvPolynomial.X i) * (∏ j : Fin out.L, pR j) * (∏ pair : offS, pC pair)
      have hP_bad_ne : P_bad ≠ 0 :=
        mul_ne_zero
          (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i)
            (Finset.prod_ne_zero_iff.mpr fun j _ => hpR_ne j))
          (Finset.prod_ne_zero_iff.mpr fun pair _ => hpC_ne pair)
      let bound_q : (Fin q → ℤ) → ℝ := fun y =>
        if MvPolynomial.eval y P_bad = 0 then 1 else 0
      refine ⟨bound_q, fun y => by dsimp [bound_q]; split_ifs <;> positivity, ?_, ?_⟩
      · -- Zero count of `P_bad` on `[0, H)^q`
        let D_q : ℕ := P_bad.totalDegree * 2 ^ (q - 1)
        refine squeeze_zero'
          (Eventually.of_forall fun H => mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => by dsimp [bound_q]; split_ifs <;> positivity))
          (Filter.eventually_atTop.mpr ⟨1, fun H hH1 => ?_⟩)
          (by
            have h1 : Tendsto (fun H : ℕ => (D_q : ℝ) * (H : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
              simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
                tendsto_natCast_atTop_atTop).const_mul (D_q : ℝ)
            exact h1)
        have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
        let B_H := Fintype.piFinset (fun _ : Fin q => Finset.range H)
        let castVec : (Fin q → ℕ) → (Fin q → ℤ) := fun h i => (h i : ℤ)
        have hinj : Function.Injective castVec := fun h₁ h₂ heq => by
          ext i; exact Int.ofNat.inj (congr_fun heq i)
        let badH := B_H.filter (fun h => MvPolynomial.eval (castVec h) P_bad = 0)
        have hsum_eq : ∑ h ∈ B_H, bound_q (castVec h) = (badH.card : ℝ) := by
          dsimp [bound_q, badH]; rw [Finset.sum_boole]
        rw [hsum_eq]
        have himg : badH.image castVec ⊆
            (Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(H : ℤ)) (H : ℤ))).filter
              (fun y => MvPolynomial.eval y P_bad = 0) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨h, hh, rfl⟩
          rcases Finset.mem_filter.mp hh with ⟨hhB, hh0⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hh0⟩
          have hi := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hhB) i)
          simp only [Finset.mem_Ioo, castVec]; omega
        have hbad_le : badH.card ≤ D_q * H ^ (q - 1) := by
          calc badH.card
            _ = (badH.image castVec).card := (Finset.card_image_of_injective _ hinj).symm
            _ ≤ P_bad.totalDegree * (2 * H) ^ (q - 1) :=
                (Finset.card_le_card himg).trans (zero_count_any_degG P_bad hP_bad_ne H hH1)
            _ = D_q * H ^ (q - 1) := by dsimp [D_q]; rw [Nat.mul_pow]; ring
        have hc_real : (badH.card : ℝ) ≤ (D_q : ℝ) * (H : ℝ) ^ (q - 1) := by exact_mod_cast hbad_le
        have hHq : (H : ℝ) ^ q = (H : ℝ) ^ (q - 1) * (H : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hq]
        have hHm1_ne : (H : ℝ) ^ (q - 1) ≠ 0 := pow_ne_zero _ hHpos.ne'
        calc ((H : ℝ) ^ q)⁻¹ * (badH.card : ℝ)
          _ ≤ ((H : ℝ) ^ q)⁻¹ * ((D_q : ℝ) * (H : ℝ) ^ (q - 1)) :=
              mul_le_mul_of_nonneg_left hc_real (by positivity)
          _ = (D_q : ℝ) * (H : ℝ) ^ (-(1 : ℝ)) := by
              rw [hHq, Real.rpow_neg hHpos.le, Real.rpow_one]
              field_simp
      · intro y
        by_cases hy0 : MvPolynomial.eval y P_bad = 0
        · refine Eventually.of_forall fun y₀ δ' hδ' => ⟨1, fun N hN1 => ?_⟩
          simp only [bound_q, hy0, ↓reduceIte]
          have hle1 : gowersNorm 1 N (cubeSeq q y y₀) ≤ 1 := by
            unfold gowersNorm
            simp only [one_ne_zero, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast]
            have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
            calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), cubeSeq q y y₀ n‖
              _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖cubeSeq q y y₀ n‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hcube_bdd q y y₀ n)
                    (by positivity)
              _ = 1 := by simp [hcard, inv_mul_cancel₀ hNpos.ne']
          linarith
        · have hy_R : ∀ j : Fin out.L, specY0Vec y (R_proj j) ≠ 0 := by
            intro j h0
            have hc0 : compHomMv φT (specY0Vec y (R_proj j)) = 0 := by
              rw [h0]; simp [compHomMv]
            rw [compHomMv_specY0Vec] at hc0
            apply hpR_spec j y _ hc0
            intro hp0; apply hy0
            dsimp [P_bad]
            rw [map_mul, map_mul, map_prod (MvPolynomial.eval y) pR Finset.univ,
              Finset.prod_eq_zero (f := fun j' => MvPolynomial.eval y (pR j'))
                (Finset.mem_univ j) hp0]
            ring
          have hy_c : ∀ η η' : Fin out.S_card, η ≠ η' →
              1 ≤ degMvPolyVec (specY0Vec y (c_proj η) - specY0Vec y (c_proj η')) := by
            intro η η' hne
            let pair : offS :=
              ⟨(η, η'), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩
            have hp_eval : MvPolynomial.eval y (pC pair) ≠ 0 := by
              intro hp0; apply hy0
              dsimp only [P_bad]
              rw [map_mul, map_prod (MvPolynomial.eval y) pC Finset.univ,
                Finset.prod_eq_zero (f := fun p' => MvPolynomial.eval y (pC p'))
                  (Finset.mem_univ pair) hp0]
              ring
            have htd := hpC_spec pair y hp_eval
            have hsub_eq : specY0Vec y (c_proj η) - specY0Vec y (c_proj η') =
                specY0Vec y (c_proj η - c_proj η') := by
              ext c; simp [specY0Vec, map_sub]
            refine le_trans ?_ (compHomMv_totalDegree_le_degMvPolyVec φT _)
            rw [hsub_eq, compHomMv_specY0Vec]
            exact htd
          let eL : Fin (2 ^ q) ≃ (Fin q → Bool) :=
            (Fintype.equivFinOfCardEq (by simp)).symm
          let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
          let nO := Fintype.card IdxO
          let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
          let Ql : Fin (2 ^ q) → ParamPolyVec r' q := fun a => shiftParamVecG (P' l) (eL a)
          let σl : Fin (2 ^ q) → ℕ := fun a => boolCard (eL a)
          let Qo : Fin nO → ParamPolyVec r' q := fun b => shiftParamVecG (P' (eO b).1.1) (eO b).2
          let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
          obtain ⟨K_y, γ_y, hK_y, hγ_y, hbox_L2⟩ :=
            sympet_poly_box_to_L2_decay TZ Gdec T' ρ π' hπ'_mp hπ'_eq
              C_spec δ hC_spec hδ hdecay hg Ql σl Qo σo out hpet0 y hy_R hy_c
          let C_tot : ℝ := ((d0 ^ (2 ^ q) : ℕ) : ℝ) ^ 2 * K_y
          have hd0_pow : 0 < d0 ^ (2 ^ q) := Nat.pow_pos (by omega)
          have hC_tot : 0 < C_tot := mul_pos (pow_pos (Nat.cast_pos.mpr hd0_pow) 2) hK_y
          have hL2_decay : ∀ N : ℕ, 1 ≤ N →
              ∫ y₀, (gowersNorm 1 N (cubeSeq q y y₀)) ^ (2 ^ 1) ∂μY ≤
                C_tot * (N : ℝ) ^ (-γ_y) := by
            intro N hN1
            let F_upd : Fin d0 → Fin k → X' → ℂ := fun c =>
              Function.update (F_base c) l (fun x' => g (π' x'))
            let cCube : ((Fin q → Bool) → Fin d0) → X' → ℤ → ℂ := fun c_vec x' n =>
              ∏ η : Fin q → Bool,
                conjPow (boolCard η)
                  (polyProd T'.act P' (F_upd (c_vec η)) x' (n + boolDot η y))
            have hF_upd_m : ∀ c m, Measurable (F_upd c m) := by
              intro c m; by_cases hm : m = l
              · subst hm; simp [F_upd]; exact hgm_b.1.comp hπ'_mp.measurable
              · simp [F_upd, hm, hF_m]
            have hF_upd_b : ∀ c m x', ‖F_upd c m x'‖ ≤ 1 := by
              intro c m x'; by_cases hm : m = l
              · subst hm; simp [F_upd]; exact hgm_b.2 _
              · simp [F_upd, hm, hF_b]
            have hcCube_m : ∀ c_vec n, Measurable (fun x' => cCube c_vec x' n) := fun c_vec n =>
              Finset.measurable_prod Finset.univ fun η _ =>
                (measurable_conjPow_local _).comp
                  (Finset.measurable_prod Finset.univ fun m _ =>
                    (hF_upd_m (c_vec η) m).comp (T'.mp _).measurable)
            have hcCube_int : ∀ c_vec,
                Integrable (fun x' =>
                  ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x')‖ ^ 2) μ' := by
              intro c_vec
              refine Integrable.of_bound
                (((measurable_intervalAvgG N _ (hcCube_m c_vec)).norm).pow_const 2).aestronglyMeasurable
                1 (Eventually.of_forall fun x' => ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hle1 : ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x')‖ ≤ 1 := by
                unfold intervalAvg
                rw [norm_mul, norm_inv, Complex.norm_natCast]
                have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
                have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
                calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), cCube c_vec x' n‖
                  _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                        (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
                      dsimp [cCube]; rw [norm_prod]
                      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
                        rw [norm_conjPow_local]; unfold polyProd; rw [norm_prod]
                        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ =>
                          hF_upd_b _ m _
                  _ = 1 := by simp [hcard, inv_mul_cancel₀ hNpos.ne']
              exact pow_le_one₀ (norm_nonneg _) hle1
            have heach : ∀ c_vec : (Fin q → Bool) → Fin d0,
                ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x')‖ ^ 2 ∂μ' ≤
                  K_y * (N : ℝ) ^ (-γ_y) := by
              intro c_vec
              let go_c : Fin nO → X' → ℂ :=
                fun b => F_upd (c_vec (eO b).2) (eO b).1.1
              have hrew : ∀ x' : X',
                  intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x') =
                  intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
                    (∏ a : Fin (2 ^ q), conjPow (σl a)
                      (g (π' (T'.act (evalParamPolyVec (Ql a) n y) x')))) *
                    (∏ b : Fin nO, conjPow (σo b)
                      (go_c b (T'.act (evalParamPolyVec (Qo b) n y) x')))) := by
                intro x'; congr 1; ext n
                exact cube_polyProd_reindexG T'.act P' l
                  (fun η => F_upd (c_vec η)) (fun z' => g (π' z'))
                  (fun η => by simp [F_upd]) y x' n
              simp_rw [hrew]
              exact hbox_L2 go_c (fun b => hF_upd_m _ _) (fun b => hF_upd_b _ _) N hN1
            have hsplit_avg : ∀ x' : X',
                intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y (projY x')) =
                  ∑ c_vec : (Fin q → Bool) → Fin d0,
                    intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x') := by
              intro x'
              have hpt : ∀ n : ℤ, cubeSeq q y (projY x') n =
                  ∑ c_vec : (Fin q → Bool) → Fin d0, cCube c_vec x' n := by
                intro n
                dsimp [cubeSeq, cCube, f1, F_upd, π']
                simp_rw [htwist_split (fun y₀ => g (π y₀)) x' _, conjPow_sumG]
                rw [Fintype.prod_sum]
              unfold intervalAvg; simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
            have hm_gn : Measurable (fun y₀ : Y => (gowersNorm 1 N (cubeSeq q y y₀)) ^ (2 ^ 1)) :=
              (measurable_gowersNormG 1 N (hcube_meas q y)).pow_const 2
            have hint_lift :
                ∫ y₀, (gowersNorm 1 N (cubeSeq q y y₀)) ^ (2 ^ 1) ∂μY =
                ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y (projY x'))‖ ^ 2 ∂μ' := by
              have hmap := integral_map hprojY_mp.measurable.aemeasurable
                (by rw [hprojY_mp.map_eq]; exact hm_gn.aestronglyMeasurable)
              rw [hprojY_mp.map_eq] at hmap
              refine hmap.trans (integral_congr_ae (Eventually.of_forall fun x' => ?_))
              simp [gowersNorm, intervalAvg]
            have hcard_cv : (Finset.univ : Finset ((Fin q → Bool) → Fin d0)).card =
                d0 ^ (2 ^ q) := by simp
            rw [hint_lift]
            calc ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cubeSeq q y (projY x'))‖ ^ 2 ∂μ'
              _ ≤ ∫ x', ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                    ∑ c_vec : (Fin q → Bool) → Fin d0,
                      ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x')‖ ^ 2 ∂μ' := by
                  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                    ((integrable_finsetSum _ fun c_vec _ => hcCube_int c_vec).const_mul _)
                    (Eventually.of_forall fun x' => ?_)
                  dsimp only; rw [hsplit_avg x']
                  simpa only [hcard_cv] using
                    norm_finset_sum_sq_leG Finset.univ
                      (fun c_vec => intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x'))
              _ = ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                    ∑ c_vec : (Fin q → Bool) → Fin d0,
                      ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCube c_vec x')‖ ^ 2 ∂μ' := by
                  rw [integral_const_mul, integral_finsetSum _ fun c_vec _ => hcCube_int c_vec]
              _ ≤ ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                    ∑ _c_vec : (Fin q → Bool) → Fin d0, (K_y * (N : ℝ) ^ (-γ_y)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_vec _ => heach c_vec)
                    (by positivity)
              _ = C_tot * (N : ℝ) ^ (-γ_y) := by
                  simp [C_tot, hcard_cv, sq]; ring
          have hae0 := remark_10_lacunary_gowers (cubeSeq q y) (hcube_meas q y) (hcube_bdd q y)
            1 le_rfl fun η hη0 _ =>
              lacunary_summable_of_rpow_decayG
                (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonnegG _ _ _) _)
                hC_tot hγ_y hL2_decay η hη0
          filter_upwards [hae0] with y₀ hy₀ δ' hδ'
          simp only [bound_q, hy0, ↓reduceIte, zero_add]
          obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hy₀ δ' hδ'
          refine ⟨N₀, fun N hN => ?_⟩
          have h := hN₀ N hN
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gowersNorm_nonnegG _ _ _)] at h
    · -- Case B: `degPolyVec (P l) = 1`
      have hd1 : degPolyVec (P l) = 1 := by
        have : 1 ≤ degPolyVec (P l) := hPl
        omega
      have hd1' : degPolyVec (P' l) = 1 := hdeg_Pl'.trans hd1
      let v_l : Fin r → ℤ := leadPolyVec (P l)
      have hv_l_ne : v_l ≠ 0 := leadPolyVec_ne_zeroG (P l) hPl
      rcases hg with ⟨a_g, F₀_g, t_g, ha_gm, ha_gb, rfl⟩
      let B_y : (Fin q → ℤ) → Xdec → ℂ := fun y ω =>
        ∏ η : Fin q → Bool,
          conjPow (boolCard η)
            (gaussCenteredExp Gdec F₀_g t_g (Gdec.T.act ((boolDot η y) • v_l) ω))
      let bound_q : (Fin q → ℤ) → ℝ := fun y => ‖∫ ω, B_y y ω ∂μdec‖
      refine ⟨bound_q, fun _ => norm_nonneg _,
        cesaro_gauss_cube_mean_tendsto_zero hq TZ Gdec C_spec δ hC_spec hδ hdecay
          F₀_g t_g v_l hv_l_ne, ?_⟩
      intro y
      let A_y : Z → ℂ := fun z =>
        ∏ η : Fin q → Bool, conjPow (boolCard η) (a_g (TZ.act ((boolDot η y) • v_l) z))
      have hAy_m : Measurable A_y :=
        Finset.measurable_prod Finset.univ fun η _ =>
          (measurable_conjPow_local _).comp (ha_gm.comp (TZ.mp _).measurable)
      have hAy_b : ∀ z, ‖A_y z‖ ≤ 1 := fun z => by
        dsimp [A_y]; rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
          rw [norm_conjPow_local]; exact ha_gb _
      let F_y : Finset (Fin r → ℤ) :=
        (Finset.univ : Finset (Fin q → Bool)).biUnion
          (fun η => F₀_g.image (fun p => p + (boolDot η y) • v_l))
      let t_y : Finset (Fin q → Bool) → (Fin r → ℤ) → ℝ := fun S u =>
        ∑ η ∈ S, ∑ p ∈ F₀_g,
          if p + (boolDot η y) • v_l = u then (-1 : ℝ) ^ (boolCard η) * t_g p else 0
      let α_y : Finset (Fin q → Bool) → ℂ := fun S =>
        (2 : ℂ) * ((1 / 2 : ℂ) ^ (2 ^ q)) *
          (-gaussCharConst Gdec F₀_g t_g) ^ ((Finset.univ \ S).card)
      have hBy_expand : ∀ ω : Xdec,
          B_y y ω = (∫ ω', B_y y ω' ∂μdec) +
            ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
              α_y S * gaussCenteredExp Gdec F_y (t_y S) ω :=
        binomial_prod_gaussCenteredExp Gdec F₀_g t_g v_l y
      let g_yS : Finset (Fin q → Bool) → Z × Xdec → ℂ := fun S p =>
        A_y p.1 * gaussCenteredExp Gdec F_y (t_y S) p.2
      have hgyS_mem : ∀ S, g_yS S ∈ gaussProdFamily (Z := Z) Gdec := fun S =>
        ⟨A_y, F_y, t_y S, hAy_m, hAy_b, rfl⟩
      let restProd : Y → ℤ → ℂ := fun y₀ m =>
        twistedPolyProd TY P l optA (Function.update f' l (fun _ => 1)) y₀ m
      have hrest_b : ∀ y₀ m, ‖restProd y₀ m‖ ≤ 1 := fun y₀ m =>
        twistedPolyProd_norm_le_oneG TY P l optA _
          (fun idx z => by by_cases h : idx = l <;> simp [h, hf'b]) y₀ m
      have htwist_factor : ∀ (ψ : Z × Xdec → ℂ) (y₀ : Y) (m : ℤ),
          twistedPolyProd TY P l optA (Function.update f' l (fun z => ψ (π z))) y₀ m =
            ψ (π (TY.act (evalPolyVec (P l) m) y₀)) * restProd y₀ m := by
        intro ψ y₀ m
        have hpoly : polyProd TY.act P (Function.update f' l (fun z => ψ (π z))) y₀ m =
            ψ (π (TY.act (evalPolyVec (P l) m) y₀)) *
              polyProd TY.act P (Function.update f' l (fun _ => 1)) y₀ m := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self, one_mul]
          congr 1
          exact Finset.prod_congr rfl fun idx hidx => by simp [Finset.ne_of_mem_erase hidx]
        cases optA with
        | none => exact hpoly
        | some C => dsimp [restProd, twistedPolyProd]; rw [hpoly]; ring
      -- Run `proposition_9_sympet` (`p = 0`, `nL = 1`) for the merged slot `P' l` vs shifted `P' m`
      let IdxO := {m : Fin k // m ≠ l} × (Fin q → Bool)
      let nO := Fintype.card IdxO
      let eO : Fin nO ≃ IdxO := (Fintype.equivFin IdxO).symm
      let Ql : Fin 1 → ParamPolyVec r' 0 := fun _ => constParamPolyVec (P' l)
      let σl : Fin 1 → ℕ := fun _ => 0
      let Qo : Fin nO → ParamPolyVec r' 0 := fun b =>
        constParamPolyVec (shiftIntPolyVec (boolDot (eO b).2 y) (P' (eO b).1.1))
      let σo : Fin nO → ℕ := fun b => boolCard (eO b).2
      have hI1 : ∀ a : Fin 1, 1 ≤ degN (Ql a) := fun _ => by
        dsimp [Ql]; rw [degN_constParamPolyVec, hd1']
      have hP1 : ∀ a : Fin 1, (compHomParam (φT.comp ρ) (Ql a)).natDegree = degN (Ql a) := fun _ => by
        dsimp [Ql]
        rw [compHomParam_constParamPolyVec, degN_constParamPolyVec,
          Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ), hφ'.1]
      have hQo_trans : ∀ b : Fin nO,
          1 ≤ degN (Ql 0 - Qo b) ∧
          (compHomParam (φT.comp ρ) (Ql 0 - Qo b)).natDegree = degN (Ql 0 - Qo b) := by
        intro b
        let m := (eO b).1.1
        have hm : m ≠ l := (eO b).1.2
        let s_b : ℤ := boolDot (eO b).2 y
        let Δ' : PolyVec r' := P' l - shiftIntPolyVec s_b (P' m)
        have hsub_const : Ql 0 - Qo b = constParamPolyVec Δ' := by
          ext c : 1; dsimp [Ql, Qo, constParamPolyVec, Δ']
          rw [Polynomial.map_sub]
        have hproj_shift : ∀ d : Fin r,
            (∑ c : Fin r', Polynomial.C (ρ (Pi.single c 1) d) *
              shiftIntPolyVec s_b (P' m) c) = shiftIntPolyVec s_b (P m) d := by
          intro d
          dsimp [shiftIntPolyVec]
          conv_rhs => rw [← hP'_proj m d]
          rw [Polynomial.sum_comp]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Polynomial.mul_comp, Polynomial.C_comp]
        have hcomp_Δ' : compHom (φT.comp ρ) Δ' =
            compHom φT (P l - shiftIntPolyVec s_b (P m)) := by
          unfold compHom
          have hφρ : ∀ c : Fin r', (φT.comp ρ) (Pi.single c 1) =
              ∑ d : Fin r, φT (Pi.single d 1) * ρ (Pi.single c 1) d := by
            intro c
            have hv : ρ (Pi.single c 1) =
                ∑ d : Fin r, (ρ (Pi.single c 1) d) • Pi.single d (1 : ℤ) := by
              ext d; simp [Finset.sum_apply, Pi.single_apply]
            change φT (ρ (Pi.single c 1)) = _
            conv_lhs => rw [hv, map_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]
          simp_rw [hφρ, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hrhs : Polynomial.C (φT (Pi.single d 1)) * (P l - shiftIntPolyVec s_b (P m)) d =
              Polynomial.C (φT (Pi.single d 1)) *
                ∑ c : Fin r', Polynomial.C (ρ (Pi.single c 1) d) * Δ' c := by
            congr 1
            change P l d - shiftIntPolyVec s_b (P m) d = _
            rw [← hP'_proj l d, ← hproj_shift d, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun c _ => by dsimp [Δ']; ring
          rw [hrhs, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [← mul_assoc, ← map_mul]
        obtain ⟨hdeg_Pm_s, hlead_Pm_s⟩ :=
          deg_and_lead_sub_shift_of_deg_one hd1 (hdiff m hm) s_b
        have hφ_lead_ne : φT (leadPolyVec (P l - P m)) ≠ 0 := by
          have h1 := (hφT.2.2 m hm).1
          have h2 : 1 ≤ (compHom φT (P l - P m)).natDegree := h1 ▸ (hφT.2.2 m hm).2
          have hp_ne : compHom φT (P l - P m) ≠ 0 := by
            intro h0; rw [h0] at h2; simp at h2
          have hlc := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
          change (compHom φT (P l - P m)).coeff (compHom φT (P l - P m)).natDegree ≠ 0 at hlc
          rw [h1, compHom_coeffG] at hlc
          exact hlc
        have hcomp_deg : (compHom (φT.comp ρ) Δ').natDegree = degPolyVec (P l - P m) := by
          rw [hcomp_Δ', natDegree_compHom_eq_of_lead_ne_zeroG φT _ (hlead_Pm_s.symm ▸ hφ_lead_ne),
            hdeg_Pm_s]
        have hΔ'_le : degPolyVec Δ' ≤ degPolyVec (P l - P m) := by
          have hPm_le : degPolyVec (P' m) ≤ degPolyVec (P l - P m) := by
            refine Finset.sup_le fun c _ => ?_
            have h1 : (P' m c).natDegree ≤ max ((P' l c).natDegree) (((P' l - P' m) c).natDegree) := by
              have heq : P' m c = P' l c - (P' l - P' m) c := by
                change P' m c = P' l c - (P' l c - P' m c); ring
              rw [heq]; exact Polynomial.natDegree_sub_le _ _
            have h2 : (P' l c).natDegree ≤ 1 := by
              rw [← hd1']; exact Finset.le_sup (f := fun d => (P' l d).natDegree) (Finset.mem_univ c)
            have h3 : ((P' l - P' m) c).natDegree ≤ degPolyVec (P l - P m) :=
              (Finset.le_sup (f := fun d => ((P' l - P' m) d).natDegree) (Finset.mem_univ c)).trans
                (hP'_diff_le m hm)
            have h4 : 1 ≤ degPolyVec (P l - P m) := hdiff m hm
            omega
          refine Finset.sup_le fun c _ => ?_
          dsimp [Δ']
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact ((Finset.le_sup (f := fun d => (P' l d).natDegree) (Finset.mem_univ c)).trans
              hd1'.le).trans (hdiff m hm)
          · dsimp only [shiftIntPolyVec]
            rw [(shiftIntPoly_natDegree_and_top s_b (P' m c)).1]
            exact (Finset.le_sup (f := fun d => (P' m d).natDegree) (Finset.mem_univ c)).trans hPm_le
        have hΔ'_ge : degPolyVec (P l - P m) ≤ degPolyVec Δ' :=
          hcomp_deg ▸ natDegree_compHom_leG (φT.comp ρ) Δ'
        have hΔ'_eq : degPolyVec Δ' = degPolyVec (P l - P m) := le_antisymm hΔ'_le hΔ'_ge
        rw [hsub_const, degN_constParamPolyVec, compHomParam_constParamPolyVec,
          Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin 0) ℤ), hcomp_deg, hΔ'_eq]
        exact ⟨hdiff m hm, rfl⟩
      have hI2 : ∀ (a : Fin 1) (b : Fin nO), 1 ≤ degN (Ql a - Qo b) := fun a b => by
        rw [Subsingleton.elim a 0]; exact (hQo_trans b).1
      have hP2 : ∀ (a : Fin 1) (b : Fin nO),
          (compHomParam (φT.comp ρ) (Ql a - Qo b)).natDegree = degN (Ql a - Qo b) := fun a b => by
        rw [Subsingleton.elim a 0]; exact (hQo_trans b).2
      have hI3 : ∀ a a' : Fin 1, a ≠ a' → Ql a - Ql a' ≠ 0 :=
        fun a a' hne => absurd (Subsingleton.elim a a') hne
      have hP3 : ∀ a a' : Fin 1, a ≠ a' →
          (compHomParam (φT.comp ρ) (Ql a - Ql a')).natDegree = degN (Ql a - Ql a') ∧
          compHomParam (φT.comp ρ) (Ql a - Ql a') ≠ 0 :=
        fun a a' hne => absurd (Subsingleton.elim a a') hne
      obtain ⟨out, hpet0, htrans⟩ := proposition_9_sympet (p := 0) hr' le_rfl
        Ql σl Qo σo hI1 hI2 hI3
      obtain ⟨hR_ne, _, hptd⟩ := htrans (φT.comp ρ) hP1 hP2 hP3
      have hc_ptd0 := hptd Fin.elim0 (fun a a' hne => absurd (Subsingleton.elim a a') hne)
      have hR_y0 : ∀ j : Fin out.L, specY0Vec Fin.elim0 (projByHom ρ (out.R j)) ≠ 0 := by
        intro j h0
        have hc0 : compHomMv φT (specY0Vec Fin.elim0 (projByHom ρ (out.R j))) = 0 := by
          rw [h0]; simp [compHomMv]
        rw [compHomMv_specY0Vec, compHomMv_projByHom] at hc0
        have hspec_id : ∀ F : MvPolynomial (Fin (0 + out.M)) ℤ,
            MvPolynomial.rename (Fin.natAdd 0) (specY0 (q := 0) (M := out.M) Fin.elim0 F) = F := by
          intro F
          have hid : (MvPolynomial.rename (R := ℤ) (Fin.natAdd 0 : Fin out.M → Fin (0 + out.M))).toRingHom.comp
              (specY0 (q := 0) (M := out.M) Fin.elim0) =
              RingHom.id (MvPolynomial (Fin (0 + out.M)) ℤ) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [specY0]
            · intro idx; refine Fin.addCases (fun i => Fin.elim0 i) (fun j => ?_) idx
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                RingHom.id_apply, specY0, MvPolynomial.eval₂Hom_X', Fin.addCases_right,
                MvPolynomial.rename_X]
          exact congr_fun (congr_arg DFunLike.coe hid) F
        have hren0 := congr_arg (MvPolynomial.rename (Fin.natAdd 0)) hc0
        rw [hspec_id, map_zero] at hren0
        exact hR_ne j hren0
      have hc_y0 : ∀ η η' : Fin out.S_card, η ≠ η' →
          1 ≤ degMvPolyVec (specY0Vec Fin.elim0 (projByHom ρ (out.c η)) -
            specY0Vec Fin.elim0 (projByHom ρ (out.c η'))) := by
        intro η η' hne
        have hsub_eq : specY0Vec Fin.elim0 (projByHom ρ (out.c η)) -
            specY0Vec Fin.elim0 (projByHom ρ (out.c η')) =
            specY0Vec Fin.elim0 (projByHom ρ (out.c η - out.c η')) := by
          ext c; simp [specY0Vec, projByHom_sub, map_sub]
        refine le_trans ?_ (compHomMv_totalDegree_le_degMvPolyVec φT _)
        rw [hsub_eq, compHomMv_specY0Vec, compHomMv_projByHom]
        have hspec_id : ∀ F : MvPolynomial (Fin (0 + out.M)) ℤ,
            MvPolynomial.rename (Fin.natAdd 0) (specY0 (q := 0) (M := out.M) Fin.elim0 F) = F := by
          intro F
          have hid : (MvPolynomial.rename (R := ℤ) (Fin.natAdd 0 : Fin out.M → Fin (0 + out.M))).toRingHom.comp
              (specY0 (q := 0) (M := out.M) Fin.elim0) =
              RingHom.id (MvPolynomial (Fin (0 + out.M)) ℤ) := by
            apply MvPolynomial.ringHom_ext
            · intro a; simp [specY0]
            · intro idx; refine Fin.addCases (fun i => Fin.elim0 i) (fun j => ?_) idx
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                RingHom.id_apply, specY0, MvPolynomial.eval₂Hom_X', Fin.addCases_right,
                MvPolynomial.rename_X]
          exact congr_fun (congr_arg DFunLike.coe hid) F
        have h1 := (hc_ptd0 η η' hne).trans (partialTotalDeg_le_totalDegreeG _ _)
        rw [← hspec_id (compHomMv (φT.comp ρ) (out.c η - out.c η'))] at h1
        exact h1.trans (MvPolynomial.totalDegree_rename_le _ _)
      -- Show a.e. vanishing of every centered summand `S ∈ powerset univ`
      let centSeq : Finset (Fin q → Bool) → Y → ℤ → ℂ := fun S y₀ n =>
        g_yS S (π (TY.act (evalPolyVec (P l) n) y₀)) *
          ∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))
      have hcent_ae : ∀ S : Finset (Fin q → Bool),
          ∀ᵐ y₀ ∂μY, Tendsto (fun N : ℕ => gowersNorm 1 N (centSeq S y₀)) atTop (𝓝 0) := by
        intro S
        have hcent_m : ∀ n : ℤ, Measurable (fun y₀ => centSeq S y₀ n) := by
          intro n
          have hgmS : Measurable (g_yS S) :=
            (hAy_m.comp measurable_fst).mul
              ((measurable_gaussCenteredExp Gdec F_y (t_y S)).comp measurable_snd)
          refine (hgmS.comp (hπ.mp.measurable.comp (TY.mp _).measurable)).mul ?_
          refine Finset.measurable_prod Finset.univ fun η _ =>
            (measurable_conjPow_local _).comp
              (measurable_twistedPolyProdG TY P l optA _
                (fun idx => by by_cases h : idx = l <;> simp [h, hf'm, measurable_const]) _)
        have hcent_b : ∀ y₀ n, ‖centSeq S y₀ n‖ ≤ 1 := by
          intro y₀ n
          dsimp [centSeq, g_yS]
          rw [norm_mul, norm_mul]
          have h1 := hAy_b (π (TY.act (evalPolyVec (P l) n) y₀)).1
          have h2 := norm_gaussCenteredExp_le_one Gdec F_y (t_y S)
            (π (TY.act (evalPolyVec (P l) n) y₀)).2
          have h3 : ‖∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))‖ ≤ 1 := by
            rw [norm_prod]
            exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
              rw [norm_conjPow_local]; exact hrest_b y₀ _
          have h12 : ‖A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1‖ *
              ‖gaussCenteredExp Gdec F_y (t_y S) (π (TY.act (evalPolyVec (P l) n) y₀)).2‖ ≤ 1 := by
            nlinarith [norm_nonneg (A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1),
              norm_nonneg (gaussCenteredExp Gdec F_y (t_y S) (π (TY.act (evalPolyVec (P l) n) y₀)).2)]
          nlinarith [norm_nonneg (∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y)))]
        obtain ⟨K_S, γ_S, hK_S, hγ_S, hbox_L2⟩ :=
          sympet_poly_box_to_L2_decay TZ Gdec T' ρ π' hπ'_mp hπ'_eq
            C_spec δ hC_spec hδ hdecay (hgyS_mem S) Ql σl Qo σo out hpet0 Fin.elim0 hR_y0 hc_y0
        let C_tot : ℝ := ((d0 ^ (2 ^ q) : ℕ) : ℝ) ^ 2 * K_S
        have hd0_pow : 0 < d0 ^ (2 ^ q) := Nat.pow_pos (by omega)
        have hC_tot : 0 < C_tot := mul_pos (pow_pos (Nat.cast_pos.mpr hd0_pow) 2) hK_S
        have hL2_decay : ∀ N : ℕ, 1 ≤ N →
            ∫ y₀, (gowersNorm 1 N (centSeq S y₀)) ^ (2 ^ 1) ∂μY ≤
              C_tot * (N : ℝ) ^ (-γ_S) := by
          intro N hN1
          let F_one : Fin d0 → Fin k → X' → ℂ := fun c =>
            Function.update (F_base c) l (fun _ => 1)
          let cCent : ((Fin q → Bool) → Fin d0) → X' → ℤ → ℂ := fun c_vec x' n =>
            g_yS S (π' (T'.act (evalPolyVec (P' l) n) x')) *
              ∏ η : Fin q → Bool,
                conjPow (boolCard η)
                  (polyProd T'.act P' (F_one (c_vec η)) x' (n + boolDot η y))
          have hgmS : Measurable (g_yS S) :=
            (hAy_m.comp measurable_fst).mul
              ((measurable_gaussCenteredExp Gdec F_y (t_y S)).comp measurable_snd)
          have hgbS : ∀ p, ‖g_yS S p‖ ≤ 1 := fun p => by
            dsimp [g_yS]; rw [norm_mul]
            have h1 := hAy_b p.1
            have h2 := norm_gaussCenteredExp_le_one Gdec F_y (t_y S) p.2
            nlinarith [norm_nonneg (A_y p.1),
              norm_nonneg (gaussCenteredExp Gdec F_y (t_y S) p.2)]
          have hF_one_m : ∀ c m, Measurable (F_one c m) := by
            intro c m; by_cases hm : m = l <;> simp [F_one, hm, hF_m, measurable_const]
          have hF_one_b : ∀ c m x', ‖F_one c m x'‖ ≤ 1 := by
            intro c m x'; by_cases hm : m = l <;> simp [F_one, hm, hF_b]
          have hcCent_m : ∀ c_vec n, Measurable (fun x' => cCent c_vec x' n) := fun c_vec n =>
            (hgmS.comp (hπ'_mp.measurable.comp (T'.mp _).measurable)).mul
              (Finset.measurable_prod Finset.univ fun η _ =>
                (measurable_conjPow_local _).comp
                  (Finset.measurable_prod Finset.univ fun m _ =>
                    (hF_one_m (c_vec η) m).comp (T'.mp _).measurable))
          have hcCent_int : ∀ c_vec,
              Integrable (fun x' =>
                ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x')‖ ^ 2) μ' := by
            intro c_vec
            refine Integrable.of_bound
              (((measurable_intervalAvgG N _ (hcCent_m c_vec)).norm).pow_const 2).aestronglyMeasurable
              1 (Eventually.of_forall fun x' => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hle1 : ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x')‖ ≤ 1 := by
              unfold intervalAvg
              rw [norm_mul, norm_inv, Complex.norm_natCast]
              have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
              have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
              calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), cCent c_vec x' n‖
                _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                      (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
                    dsimp [cCent]; rw [norm_mul]
                    have ha := hgbS (π' (T'.act (evalPolyVec (P' l) n) x'))
                    have hb : ‖∏ η : Fin q → Bool, conjPow (boolCard η)
                        (polyProd T'.act P' (F_one (c_vec η)) x' (n + boolDot η y))‖ ≤ 1 := by
                      rw [norm_prod]
                      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
                        rw [norm_conjPow_local]; unfold polyProd; rw [norm_prod]
                        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ =>
                          hF_one_b _ m _
                    nlinarith [norm_nonneg (g_yS S (π' (T'.act (evalPolyVec (P' l) n) x'))),
                      norm_nonneg (∏ η : Fin q → Bool, conjPow (boolCard η)
                        (polyProd T'.act P' (F_one (c_vec η)) x' (n + boolDot η y)))]
                _ = 1 := by simp [hcard, inv_mul_cancel₀ hNpos.ne']
            exact pow_le_one₀ (norm_nonneg _) hle1
          have heach : ∀ c_vec : (Fin q → Bool) → Fin d0,
              ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x')‖ ^ 2 ∂μ' ≤
                K_S * (N : ℝ) ^ (-γ_S) := by
            intro c_vec
            let go_c : Fin nO → X' → ℂ := fun b => F_one (c_vec (eO b).2) (eO b).1.1
            have hrew : ∀ x' : X',
                intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x') =
                intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (fun n =>
                  (∏ a : Fin 1, conjPow (σl a)
                    (g_yS S (π' (T'.act (evalParamPolyVec (Ql a) n Fin.elim0) x')))) *
                  (∏ b : Fin nO, conjPow (σo b)
                    (go_c b (T'.act (evalParamPolyVec (Qo b) n Fin.elim0) x')))) := by
              intro x'; congr 1; ext n
              dsimp [cCent]
              congr 1
              · simp [Ql, σl, evalParamPolyVec_constParamPolyVec, conjPow]
              · have hsplit_each : ∀ η : Fin q → Bool,
                    conjPow (boolCard η)
                      (polyProd T'.act P' (F_one (c_vec η)) x' (n + boolDot η y)) =
                    ∏ m : {m : Fin k // m ≠ l},
                      conjPow (boolCard η)
                        (F_one (c_vec η) m.1
                          (T'.act (evalPolyVec (P' m.1) (n + boolDot η y)) x')) := by
                  intro η
                  unfold polyProd
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
                  simp only [F_one, Function.update_self, one_mul, conjPow_prod_local]
                  rw [Finset.prod_subtype (Finset.univ.erase l) (p := fun m : Fin k => m ≠ l)]
                  intro m; simp
                simp_rw [hsplit_each]
                have hprod_pair :
                    (∏ η : Fin q → Bool, ∏ m : {m : Fin k // m ≠ l},
                      conjPow (boolCard η)
                        (F_one (c_vec η) m.1
                          (T'.act (evalPolyVec (P' m.1) (n + boolDot η y)) x'))) =
                    ∏ p : IdxO,
                      conjPow (boolCard p.2)
                        (F_one (c_vec p.2) p.1.1
                          (T'.act (evalPolyVec (P' p.1.1) (n + boolDot p.2 y)) x')) := by
                  rw [Finset.prod_comm]
                  exact (Fintype.prod_prod_type (fun p : IdxO =>
                    conjPow (boolCard p.2)
                      (F_one (c_vec p.2) p.1.1
                        (T'.act (evalPolyVec (P' p.1.1) (n + boolDot p.2 y)) x')))).symm
                rw [hprod_pair]
                refine (Fintype.prod_equiv eO _ _ fun b => ?_).symm
                dsimp [Qo, σo, go_c]
                rw [evalParamPolyVec_constParamPolyVec, eval_shiftIntPolyVec]
            simp_rw [hrew]
            exact hbox_L2 go_c (fun b => hF_one_m _ _) (fun b => hF_one_b _ _) N hN1
          have hρ_Pl : ∀ n : ℤ, ρ (evalPolyVec (P' l) n) = evalPolyVec (P l) n := by
            intro n
            have hvec : evalPolyVec (P' l) n =
                ∑ c : Fin r', (evalPolyVec (P' l) n c) • Pi.single c (1 : ℤ) := by
              ext c; simp [Finset.sum_apply, Pi.single_apply]
            conv_lhs => rw [hvec, map_sum]
            simp_rw [map_zsmul]
            ext d
            simp only [Finset.sum_apply, zsmul_eq_mul, evalPolyVec]
            conv_rhs => rw [← hP'_proj l d]
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
            exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          have hsplit_avg : ∀ x' : X',
              intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (centSeq S (projY x')) =
                ∑ c_vec : (Fin q → Bool) → Fin d0,
                  intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x') := by
            intro x'
            have hpt : ∀ n : ℤ, centSeq S (projY x') n =
                ∑ c_vec : (Fin q → Bool) → Fin d0, cCent c_vec x' n := by
              intro n
              dsimp [centSeq, cCent, restProd, F_one, π']
              have h1 : π (TY.act (evalPolyVec (P l) n) (projY x')) =
                  π (projY (T'.act (evalPolyVec (P' l) n) x')) := by
                rw [hprojY_eq, hρ_Pl]
              rw [h1]
              simp_rw [htwist_split (fun _ => (1 : ℂ)) x' _, conjPow_sumG]
              rw [Fintype.prod_sum, Finset.mul_sum]
            unfold intervalAvg; simp_rw [hpt]; rw [Finset.sum_comm, Finset.mul_sum]
          have hm_gn : Measurable (fun y₀ : Y => (gowersNorm 1 N (centSeq S y₀)) ^ (2 ^ 1)) :=
            (measurable_gowersNormG 1 N hcent_m).pow_const 2
          have hint_lift :
              ∫ y₀, (gowersNorm 1 N (centSeq S y₀)) ^ (2 ^ 1) ∂μY =
              ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (centSeq S (projY x'))‖ ^ 2 ∂μ' := by
            have hmap := integral_map hprojY_mp.measurable.aemeasurable
              (by rw [hprojY_mp.map_eq]; exact hm_gn.aestronglyMeasurable)
            rw [hprojY_mp.map_eq] at hmap
            refine hmap.trans (integral_congr_ae (Eventually.of_forall fun x' => ?_))
            simp [gowersNorm, intervalAvg]
          have hcard_cv : (Finset.univ : Finset ((Fin q → Bool) → Fin d0)).card =
              d0 ^ (2 ^ q) := by simp
          rw [hint_lift]
          calc ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (centSeq S (projY x'))‖ ^ 2 ∂μ'
            _ ≤ ∫ x', ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ c_vec : (Fin q → Bool) → Fin d0,
                    ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x')‖ ^ 2 ∂μ' := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
                  ((integrable_finsetSum _ fun c_vec _ => hcCent_int c_vec).const_mul _)
                  (Eventually.of_forall fun x' => ?_)
                dsimp only; rw [hsplit_avg x']
                simpa only [hcard_cv] using
                  norm_finset_sum_sq_leG Finset.univ
                    (fun c_vec => intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x'))
            _ = ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ c_vec : (Fin q → Bool) → Fin d0,
                    ∫ x', ‖intervalAvg N (Finset.Icc (1 : ℤ) (N : ℤ)) (cCent c_vec x')‖ ^ 2 ∂μ' := by
                rw [integral_const_mul, integral_finsetSum _ fun c_vec _ => hcCent_int c_vec]
            _ ≤ ((d0 ^ (2 ^ q) : ℕ) : ℝ) *
                  ∑ _c_vec : (Fin q → Bool) → Fin d0, (K_S * (N : ℝ) ^ (-γ_S)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c_vec _ => heach c_vec)
                  (by positivity)
            _ = C_tot * (N : ℝ) ^ (-γ_S) := by
                simp [C_tot, hcard_cv, sq]; ring
        exact remark_10_lacunary_gowers (centSeq S) hcent_m hcent_b 1 le_rfl fun η hη0 _ =>
          lacunary_summable_of_rpow_decayG
            (fun N _ => integral_nonneg fun _ => pow_nonneg (gowersNorm_nonnegG _ _ _) _)
            hC_tot hγ_S hL2_decay η hη0
      filter_upwards [ae_all_iff.mpr hcent_ae] with y₀ hy₀ δ' hδ'
      have hsum_zero : Tendsto (fun N : ℕ =>
          ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
            ‖α_y S‖ * gowersNorm 1 N (centSeq S y₀))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset (Fin q → Bool)).powerset
          fun S _ => (hy₀ S).const_mul ‖α_y S‖
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_zero δ' hδ'
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hcube_pt : ∀ n : ℤ,
          cubeSeq q y y₀ n =
            (∫ ω', B_y y ω' ∂μdec) *
              (A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1 *
                ∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))) +
            ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
              α_y S * centSeq S y₀ n := by
        intro n
        dsimp [cubeSeq, f1]
        simp_rw [htwist_factor (fun p => a_g p.1 * gaussCenteredExp Gdec F₀_g t_g p.2) y₀ _,
          conjPow_mul_local, Finset.prod_mul_distrib]
        have hshift_π : ∀ η : Fin q → Bool,
            π (TY.act (evalPolyVec (P l) (n + boolDot η y)) y₀) =
              TX.act ((boolDot η y) • v_l) (π (TY.act (evalPolyVec (P l) n) y₀)) := by
          intro η
          rw [evalPolyVec_add_of_deg_one hd1 n (boolDot η y), add_comm (evalPolyVec (P l) n),
            TY.act_add, hπ.equivariant]
        simp_rw [hshift_π]
        change (A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1 *
            B_y y (π (TY.act (evalPolyVec (P l) n) y₀)).2) *
          (∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))) = _
        rw [hBy_expand]
        dsimp [centSeq, g_yS]
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun S _ => by ring
      have hgn_le : gowersNorm 1 N (cubeSeq q y y₀) ≤
          bound_q y +
            ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
              ‖α_y S‖ * gowersNorm 1 N (centSeq S y₀) := by
        have hfn : cubeSeq q y y₀ = fun n =>
            (∫ ω', B_y y ω' ∂μdec) *
              (A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1 *
                ∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))) +
            ∑ S ∈ (Finset.univ : Finset (Fin q → Bool)).powerset,
              α_y S * centSeq S y₀ n := funext hcube_pt
        rw [hfn]
        refine (lemma_7_a_triangle 1 N le_rfl hN1 _ _).trans (add_le_add ?_ ?_)
        · refine (gowersNorm_const_mul_leG 1 N le_rfl hN1 _ _).trans ?_
          dsimp [bound_q]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          unfold gowersNorm
          simp only [one_ne_zero, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast]
          have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                  A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1 *
                    ∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))‖
            _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 : ℝ) := by
                refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
                rw [norm_mul]
                have h1 := hAy_b (π (TY.act (evalPolyVec (P l) n) y₀)).1
                have h2 : ‖∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y))‖ ≤ 1 := by
                  rw [norm_prod]
                  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun η _ => by
                    rw [norm_conjPow_local]; exact hrest_b y₀ _
                nlinarith [norm_nonneg (A_y (π (TY.act (evalPolyVec (P l) n) y₀)).1),
                  norm_nonneg (∏ η : Fin q → Bool, conjPow (boolCard η) (restProd y₀ (n + boolDot η y)))]
            _ = 1 := by simp [hcard, inv_mul_cancel₀ hNpos.ne']
        · exact (gowersNorm_finset_sum_leG _ 1 N le_rfl hN1 _).trans
            (Finset.sum_le_sum fun S _ => gowersNorm_const_mul_leG 1 N le_rfl hN1 _ _)
      have hlt := hN₀ N hNN0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun S _ => mul_nonneg (norm_nonneg _) (gowersNorm_nonnegG _ _ _))] at hlt
      linarith
  -- Intersect countable conull sets over `(q, y)` and invoke `lemma_7_c_host_kra`
  have hex_bound : ∀ q : ℕ, ∃ bound_q : (Fin q → ℤ) → ℝ,
      1 ≤ q →
        (∀ y, 0 ≤ bound_q y) ∧
        Tendsto (fun H : ℕ =>
          ((H : ℝ) ^ q)⁻¹ *
            ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
              bound_q (fun i => (h i : ℤ)))
          atTop (𝓝 0) ∧
        (∀ y : Fin q → ℤ, ∀ᵐ y₀ ∂μY, ∀ δ' > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
          gowersNorm 1 N (cubeSeq q y y₀) < bound_q y + δ') := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨b_q, h1, h2, h3⟩ := hcube_unified q hq
      exact ⟨b_q, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose bound_q hbound_q using hex_bound
  have hae_all_qy : ∀ᵐ y₀ ∂μY, ∀ q : ℕ, 1 ≤ q → ∀ y : Fin q → ℤ,
      ∀ δ' > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
        gowersNorm 1 N (cubeSeq q y y₀) < bound_q q y + δ' := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 1 ≤ q
    · simp only [hq, true_implies]
      exact ae_all_iff.mpr fun y => (hbound_q q hq).2.2 y
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [hae_all_qy] with y₀ hy₀ w ⟨s, hs, hnil⟩
  let q := s + 1
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  let a_nat : ℕ → ℂ := fun m => twistedPolyProd TY P l optA f1 y₀ (m : ℤ)
  have ha_nat_bdd : ∀ m : ℕ, ‖a_nat m‖ ≤ 1 :=
    fun m => twistedPolyProd_norm_le_oneG TY P l optA f1 hf1b y₀ (m : ℤ)
  have hcorr : ∀ ε > 0, ∃ H₀ : ℕ, ∀ H ≥ H₀, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((H : ℝ) ^ q)⁻¹ *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∏ ε_v : Fin q → Bool,
              conjPow (boolCard ε_v)
                (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ < ε := by
    intro ε hε
    obtain ⟨H₁, hH₁⟩ := Metric.tendsto_atTop.mp (hbound_q q hq1).2.1 (ε / 2) (half_pos hε)
    refine ⟨max H₁ 1, fun H hH => ?_⟩
    have hH_ge1 : 1 ≤ H := le_trans (le_max_right _ _) hH
    have hHH1 : H₁ ≤ H := le_trans (le_max_left _ _) hH
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH_ge1
    let B_H := Fintype.piFinset (fun _ : Fin q => Finset.range H)
    have hmean_lt : ((H : ℝ) ^ q)⁻¹ * ∑ h ∈ B_H, bound_q q (fun i => (h i : ℤ)) < ε / 2 := by
      have h := hH₁ H hHH1
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (hbound_q q hq1).1 _))] at h
    choose N_of hN_of using fun h : Fin q → ℕ =>
      hy₀ q hq1 (fun i => (h i : ℤ)) (ε / 2) (half_pos hε)
    refine ⟨B_H.sup N_of, fun N hN => ?_⟩
    have hterm_lt : ∀ h ∈ B_H,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε_v : Fin q → Bool,
            conjPow (boolCard ε_v)
              (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ <
        bound_q q (fun i => (h i : ℤ)) + ε / 2 := by
      intro h hh
      have hgn_eq : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε_v : Fin q → Bool,
            conjPow (boolCard ε_v)
              (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ =
          gowersNorm 1 N (cubeSeq q (fun i => (h i : ℤ)) y₀) := by
        unfold gowersNorm
        simp only [one_ne_zero, ↓reduceIte]
        congr 2
        refine Finset.sum_congr rfl fun n hn => Finset.prod_congr rfl fun ε_v _ => ?_
        dsimp [a_nat, cubeSeq]
        congr 2
        have hdot_nn : 0 ≤ boolDot ε_v (fun i => (h i : ℤ)) :=
          Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
        have hn_nn : 0 ≤ n + boolDot ε_v (fun i => (h i : ℤ)) := by
          have := (Finset.mem_Icc.mp hn).1; omega
        exact Int.toNat_of_nonneg hn_nn
      rw [hgn_eq]
      exact hN_of h N (le_trans (Finset.le_sup hh) hN)
    have hB_nonempty : B_H.Nonempty :=
      ⟨fun _ => 0, Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (by omega)⟩
    have hB_card : (B_H.card : ℝ) = (H : ℝ) ^ q := by
      simp [B_H, Fintype.card_piFinset]
    have hsum_lt : ∑ h ∈ B_H,
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∏ ε_v : Fin q → Bool,
            conjPow (boolCard ε_v)
              (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖ <
        (∑ h ∈ B_H, bound_q q (fun i => (h i : ℤ))) + ((H : ℝ) ^ q) * (ε / 2) := by
      calc _ < ∑ h ∈ B_H, (bound_q q (fun i => (h i : ℤ)) + ε / 2) :=
            Finset.sum_lt_sum_of_nonempty hB_nonempty hterm_lt
        _ = (∑ h ∈ B_H, bound_q q (fun i => (h i : ℤ))) + ((H : ℝ) ^ q) * (ε / 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hB_card]
    have hHq_pos : (0 : ℝ) < (H : ℝ) ^ q := pow_pos hHpos q
    calc ((H : ℝ) ^ q)⁻¹ * ∑ h ∈ B_H,
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∏ ε_v : Fin q → Bool,
                conjPow (boolCard ε_v)
                  (a_nat (n + boolDot ε_v (fun i => (h i : ℤ))).toNat)‖
      _ < ((H : ℝ) ^ q)⁻¹ *
            ((∑ h ∈ B_H, bound_q q (fun i => (h i : ℤ))) + ((H : ℝ) ^ q) * (ε / 2)) :=
          mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hHq_pos)
      _ = ((H : ℝ) ^ q)⁻¹ * (∑ h ∈ B_H, bound_q q (fun i => (h i : ℤ))) + ε / 2 := by
          rw [mul_add, inv_mul_cancel_left₀ hHq_pos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hhk := lemma_7_c_host_kra hHK q hq1 a_nat ha_nat_bdd hcorr w
    (fun h => absurd h (by omega)) (fun _ => by simpa [q] using hnil)
  refine hhk.congr fun N => ?_
  unfold weightedAvg
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  dsimp [a_nat]
  have hn_nn : 0 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [Int.toNat_of_nonneg hn_nn]

end PolyDecayAndHostKraHelpers

/-- Theorem 5(b)(ii): Simultaneous-nilsequence and Gowers `U^q` vanishing for stationary real
Gaussian `ℤ^r`-actions under arbitrary polynomial spectral decay
`|σ̂_dec(w)| ≤ C (1 + ‖w‖_∞)^{-δ}` for ANY `δ > 0`. -/
theorem theorem_5_b_ii_gaussian_poly_decay
    (hHK : HostKraCriterionInput) (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r) (l : Fin k)
    (hPl : IsNonconstPolyVec (P l))
    (hdiff : ∀ m : Fin k, m ≠ l → IsNonconstPolyVec (P l - P m))
    {Z Xdec Y : Type} [mZ : MeasurableSpace Z] [MeasurableSpace Xdec] [MeasurableSpace Y]
    {μZ : Measure Z} {μdec : Measure Xdec} {μY : Measure Y}
    [IsProbabilityMeasure μZ] [IsProbabilityMeasure μdec] [IsProbabilityMeasure μY]
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    (TZ : ZrAction r Z μZ) (Gdec : StationaryGaussianAction r Xdec μdec σdec)
    (TY : ZrAction r Y μY) (π : Y → Z × Xdec)
    (hπ : IsCommutingExtension (prodZrAction TZ Gdec.T) TY π)
    (optA : Option (AdmissibleCocycle TY P l))
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (f : Fin k → Y → ℂ) (hf : ∀ m, MemLp (f m) ⊤ μY)
    (ft : Z × Xdec → ℂ) (hft : MemLp ft ⊤ (μZ.prod μdec))
    (hfl_eq : ∀ y, f l y = ft (π y))
    (hft_cond : (μZ.prod μdec)[ft | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0) :
    ∀ᵐ y ∂μY,
      (∀ q : ℕ, 1 ≤ q →
        Tendsto (fun N : ℕ => gowersNorm q N (twistedPolyProd TY P l optA f y)) atTop (𝓝 0)) ∧
      (∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f y)) atTop (𝓝 0)) := by
  -- Rescale `MemLp ⊤` inputs to measurable `1`-bounded representatives
  obtain ⟨Bl, ft', hBl1, hft'm, hft'b, hft_ae⟩ := exists_bdd_ae_eq_of_memLp_top hft
  have hft'_cond : (μZ.prod μdec)[ft' | mZ.comap Prod.fst] =ᵐ[μZ.prod μdec] 0 := by
    have hBl_ne : (Bl : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one hBl1).ne'
    have hae_smul : ft' =ᵐ[μZ.prod μdec] fun p => ((Bl : ℂ)⁻¹) • ft p := by
      filter_upwards [hft_ae] with p hp
      rw [hp, smul_eq_mul]; field_simp [hBl_ne]
    refine (condExp_congr_ae hae_smul).trans ?_
    let LBl : ℂ →L[ℝ] ℂ := (((ContinuousLinearMap.lsmul ℂ ℂ) ((Bl : ℂ)⁻¹)).restrictScalars ℝ)
    refine (LBl.comp_condExp_comm (m := mZ.comap Prod.fst) (hft.integrable le_top)).symm.trans ?_
    filter_upwards [hft_cond] with p hp
    dsimp [Function.comp_apply, LBl]; rw [hp]; simp
  choose Bm fm' _ hfm'm hfm'b hfm_ae using fun m : Fin k => exists_bdd_ae_eq_of_memLp_top (hf m)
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
  -- Part 1: Gowers `U^q` vanishing for `f'`
  have hae_gow := gowers_vanish_poly_decay hMST hr hk P l hPl hdiff TZ Gdec TY π hπ optA
    C_spec δ hC_spec hδ hdecay f' hf'm hf'b ft' hft'm hft'b (fun y => by simp [f']) hft'_cond
  -- Part 2: Simultaneous nilsequence vanishing for `f'` via `Span(gaussProdFamily)` + `L^2` maximal transfer
  choose n_j coeff_j gs_j hgs_j hL2_j using fun j : ℕ =>
    dense_span_gaussProdFamily Gdec ft' hft'm hft'b hft'_cond ((1 / 2 : ℝ) ^ j) (by positivity)
  let p_j : ℕ → Z × Xdec → ℂ := fun j p => ∑ i : Fin (n_j j), coeff_j j i * gs_j j i p
  have hpj_m : ∀ j, Measurable (p_j j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    rcases hgs_j j i with ⟨a_i, F₀_i, t_i, ha_im, _, hge⟩
    rw [hge]
    exact (ha_im.comp measurable_fst).mul
      ((measurable_gaussCenteredExp Gdec F₀_i t_i).comp measurable_snd)
  have hpj_bdd : ∀ j, ∃ Bp : ℝ, 0 ≤ Bp ∧ ∀ p, ‖p_j j p‖ ≤ Bp := by
    intro j
    refine ⟨∑ i : Fin (n_j j), ‖coeff_j j i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun p => ?_⟩
    dsimp [p_j]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    rcases hgs_j j i with ⟨a_i, F₀_i, t_i, _, ha_ib, hge⟩
    rw [hge, norm_mul]
    have h1 := ha_ib p.1
    have h2 := norm_gaussCenteredExp_le_one Gdec F₀_i t_i p.2
    have h12 : ‖a_i p.1‖ * ‖gaussCenteredExp Gdec F₀_i t_i p.2‖ ≤ 1 := by
      nlinarith [norm_nonneg (a_i p.1), norm_nonneg (gaussCenteredExp Gdec F₀_i t_i p.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) h12
  have hpj_nil_ae : ∀ j : ℕ, ∀ᵐ y ∂μY, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      Tendsto (fun N : ℕ => weightedAvg N w
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y))
        atTop (𝓝 0) := by
    intro j
    have hall : ∀ᵐ y ∂μY, ∀ i : Fin (n_j j), ∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y))
          atTop (𝓝 0) :=
      ae_all_iff.mpr fun i =>
        single_gen_nilsequence_vanish_poly hHK hr P l hPl hdiff TZ Gdec TY π hπ optA
          C_spec δ hC_spec hδ hdecay f' hf'm hf'b (hgs_j j i)
    filter_upwards [hall] with y hy w hw
    have hlin : ∀ N : ℕ,
        weightedAvg N w
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y) =
        ∑ i : Fin (n_j j), coeff_j j i *
          weightedAvg N w
            (twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y) := by
      intro N
      have hterm : ∀ n : ℤ,
          twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j j (π y))) y n =
          ∑ i : Fin (n_j j), coeff_j j i *
            twistedPolyProd TY P l optA (Function.update f' l (fun y => gs_j j i (π y))) y n := by
        intro n
        have hpoly : polyProd TY.act P (Function.update f' l (fun y => p_j j (π y))) y n =
            ∑ i : Fin (n_j j), coeff_j j i *
              polyProd TY.act P (Function.update f' l (fun y => gs_j j i (π y))) y n := by
          unfold polyProd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self, p_j, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
          simp only [Function.update_self]
          have hrest : ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => p_j j (π y)) m (TY.act (evalPolyVec (P m) n) y) =
              ∏ m ∈ Finset.univ.erase l, Function.update f' l (fun y => gs_j j i (π y)) m (TY.act (evalPolyVec (P m) n) y) :=
            Finset.prod_congr rfl fun m hm => by simp [Finset.ne_of_mem_erase hm]
          rw [hrest]; ring
        cases optA with
        | none => exact hpoly
        | some C =>
          simp only [twistedPolyProd, hpoly, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      unfold weightedAvg
      simp_rw [hterm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hlin]
    simpa using tendsto_finsetSum Finset.univ fun i _ => (hy i w hw).const_mul (coeff_j j i)
  let err : ℕ → Y → ℝ := fun j y => ‖ft' (π y) - p_j j (π y)‖
  have herr_meas : ∀ j, Measurable (err j) := fun j =>
    ((hft'm.sub (hpj_m j)).comp hπ.mp.measurable).norm
  have herr_L2 : ∀ j, ∫ y, (err j y) ^ 2 ∂μY ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
    intro j
    have hmp : ∫ y, ‖ft' (π y) - p_j j (π y)‖ ^ 2 ∂μY =
        ∫ p, ‖ft' p - p_j j p‖ ^ 2 ∂(μZ.prod μdec) := by
      rw [← hπ.mp.map_eq]
      exact (integral_map hπ.mp.measurable.aemeasurable
        (((hft'm.sub (hpj_m j)).norm.pow_const 2).aestronglyMeasurable)).symm
    simpa only [err, hmp] using hL2_j j
  have herr_int : ∀ j, Integrable (fun y => (err j y) ^ 2) μY := by
    intro j
    obtain ⟨Bp, _, hBp⟩ := hpj_bdd j
    refine Integrable.of_bound ((herr_meas j).pow_const 2).aestronglyMeasurable ((1 + Bp) ^ 2)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hft'b _) (hBp _))) 2
  have hmax_ae := ae_tendsto_zero_of_maximal_L2G hMST hr TY (P l) err herr_meas herr_L2 herr_int
  have hae_nil : ∀ᵐ y ∂μY, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      Tendsto (fun N : ℕ => weightedAvg N w (twistedPolyProd TY P l optA f' y)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hpj_nil_ae, hmax_ae] with y hy_pj ⟨_, hy_max⟩ w hw
    obtain ⟨B_w, hBw1, hBw⟩ := isAnyNilsequence_bdd hw
    have hBw_pos : 0 < B_w := lt_of_lt_of_le zero_lt_one hBw1
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨J, hMJ⟩ := hy_max (ε / (2 * B_w)) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hy_pj J w hw) (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    rw [dist_zero_right]
    have hdiff_w : ‖weightedAvg N w (twistedPolyProd TY P l optA f' y) -
        weightedAvg N w
          (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y)‖ ≤
        B_w * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |err J (TY.act (evalPolyVec (P l) n) y)|) := by
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (w n.toNat * twistedPolyProd TY P l optA f' y n -
            w n.toNat *
              twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y n)‖ ≤
          B_w * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)| := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [← mul_sub, norm_mul]
        have hn1 : 1 ≤ n.toNat := by
          have := (Finset.mem_Icc.mp hn).1; omega
        have hsub := twistedPolyProd_sub_norm_leG TY P l optA f'
          (Function.update f' l (fun y => p_j J (π y)))
          (fun m hm _ => by simp [hm]) (fun m _ z => hf'b m z) y n
        have herr_n : ‖twistedPolyProd TY P l optA f' y n -
            twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y n‖ ≤
            |err J (TY.act (evalPolyVec (P l) n) y)| := by
          refine hsub.trans ?_
          simp [f', err]
        exact mul_le_mul (hBw n.toNat hn1) herr_n (norm_nonneg _) hBw_pos.le
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), _‖
        _ ≤ (N : ℝ)⁻¹ *
              (B_w * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), |err J (TY.act (evalPolyVec (P l) n) y)|) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = _ := by ring
    have herr_lt : B_w * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        |err J (TY.act (evalPolyVec (P l) n) y)|) < ε / 2 := by
      calc _ < B_w * (ε / (2 * B_w)) := mul_lt_mul_of_pos_left (hMJ N hN1) hBw_pos
        _ = ε / 2 := by field_simp [hBw_pos.ne']
    have hpj_lt := hN₀ N hNN0
    rw [dist_zero_right] at hpj_lt
    have htri := norm_le_norm_sub_add
      (weightedAvg N w (twistedPolyProd TY P l optA f' y))
      (weightedAvg N w
        (twistedPolyProd TY P l optA (Function.update f' l (fun y => p_j J (π y))) y))
    linarith
  -- Transfer back from `f'` to `f` via a.e. scaling
  have hf_ae_all : ∀ m : Fin k, ∀ n : ℤ,
      ∀ᵐ y ∂μY, f m (TY.act (evalPolyVec (P m) n) y) =
        (B m : ℂ) * f' m (TY.act (evalPolyVec (P m) n) y) := by
    intro m n
    have hbase : ∀ᵐ y ∂μY, f m y = (B m : ℂ) * f' m y := by
      by_cases hml : m = l
      · subst hml
        filter_upwards [hπ.mp.quasiMeasurePreserving.ae_eq_comp hft_ae] with y hy
        simp only [B, f', Function.update_self, hfl_eq]; exact hy
      · simp only [B, f', Function.update_of_ne hml]; exact hfm_ae m
    exact (TY.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp hbase
  have hae_prod : ∀ᵐ y ∂μY, ∀ n : ℤ,
      twistedPolyProd TY P l optA f y n =
        (∏ m : Fin k, (B m : ℂ)) * twistedPolyProd TY P l optA f' y n := by
    filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => hf_ae_all m n] with y hy n
    have hpoly : polyProd TY.act P f y n = (∏ m : Fin k, (B m : ℂ)) * polyProd TY.act P f' y n := by
      unfold polyProd; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => hy m n
    cases optA with
    | none => exact hpoly
    | some C => simp only [twistedPolyProd, hpoly]; ring
  filter_upwards [hae_gow, hae_nil, hae_prod] with y hy_gow hy_nil hy_eq
  let cB : ℂ := ∏ m : Fin k, (B m : ℂ)
  refine ⟨fun q hq => ?_, fun w hw => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun N => gowersNorm_nonnegG q N _)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
      (by simpa using (hy_gow q hq).const_mul ‖cB‖)
    have hfn : twistedPolyProd TY P l optA f y = fun n => cB * twistedPolyProd TY P l optA f' y n :=
      funext hy_eq
    rw [hfn]
    exact gowersNorm_const_mul_leG q N hq hN1 cB _
  · have havg_eq : ∀ N : ℕ,
        weightedAvg N w (twistedPolyProd TY P l optA f y) =
          cB * weightedAvg N w (twistedPolyProd TY P l optA f' y) := by
      intro N
      unfold weightedAvg
      simp_rw [hy_eq]
      have hpull : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w n.toNat * (cB * twistedPolyProd TY P l optA f' y n) =
          cB * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            w n.toNat * twistedPolyProd TY P l optA f' y n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]; ring
    simp_rw [havg_eq]
    simpa using (hy_nil w hw).const_mul cB

/-! ### Section 5: Proof of Theorem 5(c) (Mixed atomic-plus-decaying Gaussian actions) -/

end PolyGowersPET
