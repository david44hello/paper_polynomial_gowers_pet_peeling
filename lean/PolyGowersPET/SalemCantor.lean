-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.GaussianActions5b
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-!
# Theorem 5(c) (Salem–Cantor part): Self-contained zero-entropy singular Salem–Cantor Gaussian action
-/

/-- Product measure `ν^{⊗ r}` on `𝕋^r = Fin r → AddCircle (1 : ℝ)`. -/
def torusProdMeasure (r : ℕ) (ν : Measure (AddCircle (1 : ℝ))) :
    Measure (Fin r → AddCircle (1 : ℝ)) :=
  Measure.pi (fun _ : Fin r => ν)

instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-- Haar probability measure `m_{𝕋^r}` on `𝕋^r`. -/
def torusHaarMeasure (r : ℕ) : Measure (Fin r → AddCircle (1 : ℝ)) :=
  torusProdMeasure r (AddCircle.haarAddCircle (T := (1 : ℝ)))

/-! ## Helper lemmas on `AddCircle (1 : ℝ)` and characters -/

private lemma toCircle_zpow_eq_fourier (θ : AddCircle (1 : ℝ)) (n : ℤ) :
    (AddCircle.toCircle θ : ℂ) ^ n = AddCircle.fourier n θ := by
  have hnorm : ‖(AddCircle.toCircle θ : ℂ)‖ = 1 := Circle.norm_coe (AddCircle.toCircle θ)
  have hne : (AddCircle.toCircle θ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hnat : ∀ k : ℕ, (AddCircle.toCircle θ : ℂ) ^ (k : ℤ) = AddCircle.fourier (k : ℤ) θ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [zpow_add₀ hne, zpow_one, ih, AddCircle.fourier_add, AddCircle.fourier_one]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    change ((AddCircle.toCircle θ : ℂ) ^ ((k + 1 : ℕ) : ℤ))⁻¹ =
      AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ
    rw [hnat (k + 1), AddCircle.fourier_neg]
    have hfnorm : ‖AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ‖ = 1 := by
      rw [AddCircle.fourier_apply]
      exact Circle.norm_coe _
    apply mul_left_cancel₀ (a := AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ)
    · intro h0
      rw [h0, norm_zero] at hfnorm
      norm_num at hfnorm
    · rw [mul_inv_cancel₀]
      · symm
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hfnorm]
        simp
      · intro h0
        rw [h0, norm_zero] at hfnorm
        norm_num at hfnorm

private lemma toCircle_coe_zpow_eq_e (x : ℝ) (n : ℤ) :
    (AddCircle.toCircle (x : AddCircle (1 : ℝ)) : ℂ) ^ n = e ((n : ℝ) * x) := by
  rw [toCircle_zpow_eq_fourier, AddCircle.fourier_coe_apply]
  unfold e
  congr 1
  push_cast
  ring

private lemma toCircle_neg_zpow (θ : AddCircle (1 : ℝ)) (n : ℤ) :
    (AddCircle.toCircle (-θ) : ℂ) ^ n = (AddCircle.toCircle θ : ℂ) ^ (-n) := by
  rw [toCircle_zpow_eq_fourier, toCircle_zpow_eq_fourier, AddCircle.fourier_apply,
    AddCircle.fourier_apply, smul_neg, ← neg_smul]

@[fun_prop]
private lemma continuous_e : Continuous e := by
  unfold e; fun_prop

@[fun_prop]
private lemma measurable_e : Measurable e :=
  continuous_e.measurable

private lemma abs_intCast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rcases Int.natAbs_eq m with h | h <;> rw [h] <;> simp

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_e_sub_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfactor : e x - e y = e y * (e (x - y) - 1) := by
    unfold e
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    simp [Complex.ofReal_sub]
    ring
  rw [hfactor, norm_mul, norm_e, one_mul]
  set t : ℝ := 2 * Real.pi * (x - y)
  have hexp : e (x - y) - 1 = ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I := by
    unfold e
    have harg : 2 * Real.pi * Complex.I * ((x - y : ℝ) : ℂ) = (t : ℂ) * Complex.I := by
      dsimp [t]; push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq : ‖e (x - y) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [hexp, Complex.sq_norm, Complex.normSq_add_mul_I]
    have htrig : (Real.cos t - 1) ^ 2 + Real.sin t ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
      set c : ℝ := Real.cos (t / 2)
      set s : ℝ := Real.sin (t / 2)
      have hc : Real.cos t = c * c - s * s := by
        have ht2 : t = t / 2 + t / 2 := by ring
        conv_lhs => rw [ht2]
        exact Real.cos_add (t / 2) (t / 2)
      have hs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
      have hs2 : Real.sin t = 2 * s * c := by
        have ht2 : t = 2 * (t / 2) := by ring
        conv_lhs => rw [ht2]
        exact Real.sin_two_mul (t / 2)
      rw [hc, hs2]
      linear_combination (s ^ 2 + c ^ 2 - 1) * hs
    rw [htrig, ← sq_abs (2 * Real.sin (t / 2)), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : 2 * |Real.sin (t / 2)| ≤ |t| := by
      have h1 : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      linarith
    exact pow_le_pow_left₀ (by positivity) hle 2
  have hnorm_le : ‖e (x - y) - 1‖ ≤ |t| := by
    by_contra hgt
    have hlt : |t| < ‖e (x - y) - 1‖ := lt_of_not_ge hgt
    have hsq_lt : |t| ^ 2 < ‖e (x - y) - 1‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (abs_nonneg t) (by norm_num)
    linarith
  refine hnorm_le.trans (le_of_eq ?_)
  dsimp [t]
  rw [abs_mul, abs_of_pos Real.two_pi_pos]

private lemma rpow_neg_anti {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p) :
    b ^ (-p) ≤ a ^ (-p) := by
  rw [Real.rpow_neg (ha.trans_le hab).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha p) (Real.rpow_le_rpow ha.le hab hp)

private lemma cosh_le_exp_sq_div_two (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t →
      (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (neg_nonneg.mpr hu)
      simpa [add_comm] using this
  intro t ht
  let h1 : ℝ → ℝ := fun x => (2 * x - 1) * Real.exp (2 * x) + 1
  have hh1_deriv : ∀ x : ℝ, HasDerivAt h1 (4 * x * Real.exp (2 * x)) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ) |>.sub_const 1
    have hd2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
    convert (hd1.mul hd2).add_const 1 using 1
    ring
  have hh1_mono : MonotoneOn h1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hh1_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh1_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hh1_deriv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt hx
      positivity
  let h0 : ℝ → ℝ := fun x => x * (Real.exp (2 * x) + 1) - (Real.exp (2 * x) - 1)
  have hh0_deriv : ∀ x : ℝ, HasDerivAt h0 (h1 x) x := by
    intro x
    have hd1 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
    have hd_prod : HasDerivAt (fun x : ℝ => x * (Real.exp (2 * x) + 1))
        (1 * (Real.exp (2 * x) + 1) + x * (2 * Real.exp (2 * x))) x :=
      (hasDerivAt_id x).mul (hd1.add_const 1)
    convert hd_prod.sub (hd1.sub_const 1) using 1
    dsimp [h1]
    ring
  have hh0_mono : MonotoneOn h0 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hh0_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh0_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hh0_deriv x).deriv]
      have h0_val : h1 0 = 0 := by simp [h1]
      rw [← h0_val]
      exact hh1_mono (Set.mem_Ici.mpr le_rfl) (le_of_lt hx) (le_of_lt hx)
  have hh0_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h0 x := by
    intro x hx
    have h00 : h0 0 = 0 := by simp [h0]
    rw [← h00]
    exact hh0_mono (Set.mem_Ici.mpr le_rfl) hx hx
  let G : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G
      (-(1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2) - x) * h0 x) x := by
    intro x
    have hd_q : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ) |>.neg
      convert this using 1
      ring
    have hd_e1 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := hd_q.exp
    have hd_e2 : HasDerivAt (fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2)
        ((Real.exp x - Real.exp (-x)) / 2) x := by
      have hneg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_id x).neg.exp
      convert ((Real.hasDerivAt_exp x).add hneg).div_const 2 using 1
      ring
    convert hd_e1.mul hd_e2 using 1
    dsimp [h0]
    have hexp1 : Real.exp (-(x ^ 2 / 2) - x) * Real.exp (2 * x) =
        Real.exp (-(x ^ 2 / 2)) * Real.exp x := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hexp2 : Real.exp (-(x ^ 2 / 2) - x) =
        Real.exp (-(x ^ 2 / 2)) * Real.exp (-x) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    linear_combination (-(1 / 2 : ℝ) * x + 1 / 2) * hexp1 + (-(1 / 2 : ℝ) * x - 1 / 2) * hexp2
  have hG_anti : AntitoneOn G (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hG_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hG_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hG_deriv x).deriv]
      have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2) - x) * h0 x :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (hh0_nonneg x (le_of_lt hx))
      linarith
  have hGt : G t ≤ G 0 := hG_anti (Set.mem_Ici.mpr le_rfl) ht ht
  have hG0 : G 0 = 1 := by simp [G]
  rw [hG0] at hGt
  dsimp [G] at hGt
  have hexp_pos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  calc (Real.exp t + Real.exp (-t)) / 2
      = Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hGt hexp_pos.le
    _ = Real.exp (t ^ 2 / 2) := mul_one _

private lemma exp_mul_le_linear_on_Icc_two (lam x : ℝ) (hx : |x| ≤ 2) :
    Real.exp (lam * x) ≤
      ((2 - x) / 4) * Real.exp (-2 * lam) + ((2 + x) / 4) * Real.exp (2 * lam) := by
  have hx1 : -2 ≤ x ∧ x ≤ 2 := abs_le.mp hx
  have ha : 0 ≤ (2 - x) / 4 := by linarith
  have hb : 0 ≤ (2 + x) / 4 := by linarith
  have hab : (2 - x) / 4 + (2 + x) / 4 = 1 := by ring
  have hcomb : ((2 - x) / 4) * (-2 * lam) + ((2 + x) / 4) * (2 * lam) = lam * x := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (-2 * lam)) (Set.mem_univ (2 * lam)) ha hb hab
  simpa only [smul_eq_mul, hcomb] using hconv

/-! ## Randomized Salem–Cantor tree construction (`theorem_5_c_salem_cantor_measure`) -/

private def unif01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif01 := by
  constructor
  rw [unif01, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private def clamp01 (x : ℝ) : ℝ :=
  max 0 (min 1 x)

private lemma clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_max_left 0 _

private lemma clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 x)

@[fun_prop]
private lemma measurable_clamp01 : Measurable clamp01 :=
  measurable_const.max (measurable_const.min measurable_id)

private lemma clamp01_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clamp01 x = x := by
  simp [clamp01, min_eq_right hx.2, max_eq_right hx.1]

private lemma integral_unif01_clamp01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x, f (clamp01 x) ∂unif01 = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  unfold unif01
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro x hx
  dsimp only
  rw [clamp01_eq_of_mem_Icc hx]

private def salemLevelMeasure (j : ℕ) : Measure ((Fin (j + 1) → Bool) → ℝ) :=
  Measure.pi (fun _ : Fin (j + 1) → Bool => unif01)

private instance (j : ℕ) : IsProbabilityMeasure (salemLevelMeasure j) := by
  dsimp [salemLevelMeasure]; infer_instance

private abbrev SalemTreeSpace : Type :=
  ∀ j : ℕ, (Fin (j + 1) → Bool) → ℝ

private def salemTreeMeasure : Measure SalemTreeSpace :=
  Measure.infinitePi salemLevelMeasure

private instance : IsProbabilityMeasure salemTreeMeasure := by
  dsimp [salemTreeMeasure]; infer_instance

private def salemTrunc (m : ℕ) (ω : SalemTreeSpace) :
    ∀ k : Fin m, (Fin (k.1 + 1) → Bool) → ℝ :=
  fun k => ω k.1

private lemma measurePreserving_salemTrunc (m : ℕ) :
    MeasurePreserving (salemTrunc m) salemTreeMeasure
      (Measure.pi (fun k : Fin m => salemLevelMeasure k.1)) := by
  let e : Fin m ≃ Finset.range m :=
    { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Φ : (∀ x : Finset.range m, (Fin (x.1 + 1) → Bool) → ℝ) ≃ᵐ
      (∀ k : Fin m, (Fin (k.1 + 1) → Bool) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun x : Finset.range m => (Fin (x.1 + 1) → Bool) → ℝ) e).symm
  have h1 : MeasurePreserving (Finset.range m).restrict salemTreeMeasure
      (Measure.pi (fun x : Finset.range m => salemLevelMeasure x.1)) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict salemLevelMeasure⟩
  have h2 : MeasurePreserving Φ
      (Measure.pi (fun x : Finset.range m => salemLevelMeasure x.1))
      (Measure.pi (fun k : Fin m => salemLevelMeasure k.1)) :=
    (measurePreserving_piCongrLeft (fun x : Finset.range m => salemLevelMeasure x.1) e).symm
  have hcomp : (⇑Φ ∘ (Finset.range m).restrict) = salemTrunc m := by
    funext ω k
    rfl
  rw [← hcomp]
  exact h2.comp h1

/-- Left endpoint `a_j(w)(ω)` of the random nested interval at depth `j` and word `w`. -/
private def salemLeft : ∀ j : ℕ, (Fin j → Bool) → SalemTreeSpace → ℝ
  | 0, _, _ => 0
  | j + 1, w, ω =>
      salemLeft j (Fin.init w) ω + 3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (ω j w)

/-- Midpoint `c_j(w)(ω) = a_j(w)(ω) + (1/2) * 4^{-j}`. -/
private def salemMid (j : ℕ) (w : Fin j → Bool) (ω : SalemTreeSpace) : ℝ :=
  salemLeft j w ω + (1 / 2 : ℝ) * ((4 : ℝ) ^ j)⁻¹

/-- Truncated Left endpoint depending only on the first `j` levels `Fin j`. -/
private def salemLeftTrunc :
    ∀ j : ℕ, (Fin j → Bool) → (∀ k : Fin j, (Fin (k.1 + 1) → Bool) → ℝ) → ℝ
  | 0, _, _ => 0
  | j + 1, w, y =>
      salemLeftTrunc j (Fin.init w) (fun k => y k.castSucc) +
        3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (y (Fin.last j) w)

private def salemMidTrunc (j : ℕ) (w : Fin j → Bool)
    (y : ∀ k : Fin j, (Fin (k.1 + 1) → Bool) → ℝ) : ℝ :=
  salemLeftTrunc j w y + (1 / 2 : ℝ) * ((4 : ℝ) ^ j)⁻¹

private lemma salemLeft_eq_trunc (j : ℕ) (w : Fin j → Bool) (ω : SalemTreeSpace) :
    salemLeft j w ω = salemLeftTrunc j w (salemTrunc j ω) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [salemLeft, salemLeftTrunc]
    rw [ih (Fin.init w)]
    rfl

private lemma salemMid_eq_trunc (j : ℕ) (w : Fin j → Bool) (ω : SalemTreeSpace) :
    salemMid j w ω = salemMidTrunc j w (salemTrunc j ω) := by
  simp [salemMid, salemMidTrunc, salemLeft_eq_trunc]

private lemma measurable_salemLeftTrunc :
    ∀ j : ℕ, ∀ w : Fin j → Bool, Measurable (salemLeftTrunc j w)
  | 0, _ => measurable_const
  | j + 1, w => by
      change Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
        salemLeftTrunc j (Fin.init w) (fun k => y k.castSucc) +
          3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (y (Fin.last j) w))
      have h1 : Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
          salemLeftTrunc j (Fin.init w) (fun k => y k.castSucc)) :=
        (measurable_salemLeftTrunc j (Fin.init w)).comp
          (measurable_pi_iff.mpr fun k => measurable_pi_apply k.castSucc)
      have h2 : Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
          3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (y (Fin.last j) w)) :=
        measurable_const.mul
          (measurable_clamp01.comp ((measurable_pi_apply w).comp (measurable_pi_apply (Fin.last j))))
      exact h1.add h2

private lemma measurable_salemMidTrunc (j : ℕ) (w : Fin j → Bool) :
    Measurable (salemMidTrunc j w) :=
  (measurable_salemLeftTrunc j w).add measurable_const

private lemma salemMid_succ_sub (j : ℕ) (w : Fin (j + 1) → Bool) (ω : SalemTreeSpace) :
    salemMid (j + 1) w ω - salemMid j (Fin.init w) ω =
      3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2) := by
  simp only [salemMid, salemLeft, pow_succ]
  ring

/-- Empirical Fourier sum `S_j(n)(ω) = 2^{-j} ∑_{w : Fin j → Bool} e(n c_j(w)(ω))`. -/
private def salemSum (j : ℕ) (n : ℤ) (ω : SalemTreeSpace) : ℂ :=
  (((2 : ℝ) ^ j : ℝ) : ℂ)⁻¹ * ∑ w : Fin j → Bool, e ((n : ℝ) * salemMid j w ω)

/-- `c_j(n) = sin(3 π n 4^{-j}) / (3 π n 4^{-j})` (equals `1` for `n = 0`). -/
private def salemSinc (j : ℕ) (n : ℤ) : ℝ :=
  if n = 0 then 1
  else
    Real.sin (3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹) /
      (3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹)

private lemma abs_salemSinc_le_one (j : ℕ) (n : ℤ) : |salemSinc j n| ≤ 1 := by
  unfold salemSinc
  split_ifs with hn
  · norm_num
  · set α : ℝ := 3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹
    have hα : α ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)) (by positivity)
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hα), one_mul]
    exact Real.abs_sin_le_abs

private lemma abs_salemSinc_le_inv (j : ℕ) {n : ℤ} (hn : n ≠ 0) :
    |salemSinc j n| ≤ (4 : ℝ) ^ j / (3 * Real.pi * |(n : ℝ)|) := by
  unfold salemSinc
  simp only [hn, ↓reduceIte, abs_div]
  have h1 : |Real.sin (3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹| =
      3 * Real.pi * |(n : ℝ)| * ((4 : ℝ) ^ j)⁻¹ := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * Real.pi),
      abs_of_pos (by positivity : (0 : ℝ) < ((4 : ℝ) ^ j)⁻¹)]
  rw [h2]
  have hpos : 0 < 3 * Real.pi * |(n : ℝ)| * ((4 : ℝ) ^ j)⁻¹ := by
    have : 0 < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    positivity
  calc |Real.sin (3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ j)⁻¹)| /
          (3 * Real.pi * |(n : ℝ)| * ((4 : ℝ) ^ j)⁻¹)
      ≤ 1 / (3 * Real.pi * |(n : ℝ)| * ((4 : ℝ) ^ j)⁻¹) := by
        exact div_le_div_of_nonneg_right h1 hpos.le
    _ = (4 : ℝ) ^ j / (3 * Real.pi * |(n : ℝ)|) := by field_simp

private lemma integral_unif01_salem_step (j : ℕ) (n : ℤ) :
    ∫ x, e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) ∂unif01 =
      (salemSinc (j + 1) n : ℂ) := by
  rw [integral_unif01_clamp01
    (fun x => e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (x - 1 / 2)))),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hn : n = 0
  · subst hn
    simp [salemSinc, e]
  · set α : ℝ := 3 * Real.pi * (n : ℝ) * ((4 : ℝ) ^ (j + 1))⁻¹
    have hα : α ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)) (by positivity)
    have hexp : ∀ x : ℝ,
        e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (x - 1 / 2))) =
          (Real.cos (α * (2 * x - 1)) : ℂ) + (Real.sin (α * (2 * x - 1)) : ℂ) * Complex.I := by
      intro x
      unfold e
      have harg : 2 * Real.pi * Complex.I *
          (((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (x - 1 / 2)) : ℝ) : ℂ) =
          ((α * (2 * x - 1) : ℝ) : ℂ) * Complex.I := by
        dsimp [α]; push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp_rw [hexp]
    have hc1 : IntervalIntegrable (fun x : ℝ => (Real.cos (α * (2 * x - 1)) : ℂ)) volume 0 1 :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (by fun_prop))).intervalIntegrable _ _
    have hc2 : IntervalIntegrable
        (fun x : ℝ => (Real.sin (α * (2 * x - 1)) : ℂ) * Complex.I) volume 0 1 :=
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))).mul
        continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc1 hc2]
    have hsin_zero : ∫ x in (0 : ℝ)..1, Real.sin (α * (2 * x - 1)) = 0 := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -Real.cos (α * (2 * t - 1)) / (2 * α))
            (Real.sin (α * (2 * x - 1))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => α * (2 * t - 1)) (2 * α) x := by
          convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const 1).const_mul α using 1
          ring
        convert hlin.cos.neg.div_const (2 * α) using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_sin.comp (by fun_prop)).intervalIntegrable _ _)]
      have h0 : α * (2 * (0 : ℝ) - 1) = -α := by ring
      have h1 : α * (2 * (1 : ℝ) - 1) = α := by ring
      rw [h0, h1, Real.cos_neg, sub_self]
    have hcos_val : ∫ x in (0 : ℝ)..1, Real.cos (α * (2 * x - 1)) = Real.sin α / α := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Real.sin (α * (2 * t - 1)) / (2 * α))
            (Real.cos (α * (2 * x - 1))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ => α * (2 * t - 1)) (2 * α) x := by
          convert (((hasDerivAt_id' x).const_mul (2 : ℝ)).sub_const 1).const_mul α using 1
          ring
        convert hlin.sin.div_const (2 * α) using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _)]
      have h0 : α * (2 * (0 : ℝ) - 1) = -α := by ring
      have h1 : α * (2 * (1 : ℝ) - 1) = α := by ring
      rw [h0, h1, Real.sin_neg]
      field_simp
      ring
    have hci1 : (∫ x in (0 : ℝ)..1, (Real.cos (α * (2 * x - 1)) : ℂ)) =
        Complex.ofReal (∫ x in (0 : ℝ)..1, Real.cos (α * (2 * x - 1))) :=
      intervalIntegral.integral_ofReal
    have hci2 : (∫ x in (0 : ℝ)..1, (Real.sin (α * (2 * x - 1)) : ℂ) * Complex.I) =
        Complex.ofReal (∫ x in (0 : ℝ)..1, Real.sin (α * (2 * x - 1))) * Complex.I := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    rw [hci1, hci2, hsin_zero, hcos_val]
    simp [salemSinc, hn, α]

private lemma sum_fin_succ_bool {M : Type*} [AddCommMonoid M] (j : ℕ)
    (f : (Fin j → Bool) → Bool → M) :
    (∑ w : Fin (j + 1) → Bool, f (Fin.init w) (w (Fin.last j))) =
      ∑ w₀ : Fin j → Bool, (f w₀ false + f w₀ true) := by
  let e : ((Fin j → Bool) × Bool) ≃ (Fin (j + 1) → Bool) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last j))
      left_inv := fun p =>
        Prod.ext (by dsimp only; exact Fin.init_snoc (α := fun _ => Bool) p.2 p.1)
          (by dsimp only; exact Fin.snoc_last (α := fun _ => Bool) p.2 p.1)
      right_inv := fun w => Fin.snoc_init_self w }
  rw [← Equiv.sum_comp e]
  dsimp only [e, Equiv.coe_fn_mk]
  simp_rw [Fin.init_snoc, Fin.snoc_last]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w₀ _ => ?_
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.sum_pair Bool.false_ne_true]

private lemma salemSum_diff_eq (j : ℕ) (n : ℤ) (ω : SalemTreeSpace) :
    salemSum (j + 1) n ω - (salemSinc (j + 1) n : ℂ) * salemSum j n ω =
      (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ)⁻¹ *
        ∑ w : Fin (j + 1) → Bool,
          e ((n : ℝ) * salemMid j (Fin.init w) ω) *
            (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2))) -
              (salemSinc (j + 1) n : ℂ)) := by
  unfold salemSum
  have hsplit : (∑ w : Fin (j + 1) → Bool, e ((n : ℝ) * salemMid j (Fin.init w) ω)) =
      2 * ∑ w₀ : Fin j → Bool, e ((n : ℝ) * salemMid j w₀ ω) := by
    have hsum := sum_fin_succ_bool j (fun w₀ (_ : Bool) => e ((n : ℝ) * salemMid j w₀ ω))
    rw [hsum, Finset.sum_add_distrib, two_mul]
  have hstep : ∀ w : Fin (j + 1) → Bool,
      e ((n : ℝ) * salemMid (j + 1) w ω) =
        e ((n : ℝ) * salemMid j (Fin.init w) ω) *
          e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2))) := by
    intro w
    have hmid := salemMid_succ_sub j w ω
    have hEq : salemMid (j + 1) w ω =
        salemMid j (Fin.init w) ω + 3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2) := by
      linarith
    rw [hEq]
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hstep, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsplit]
  have h2 : (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ)⁻¹ * 2 = (((2 : ℝ) ^ j : ℝ) : ℂ)⁻¹ := by
    rw [pow_succ]
    push_cast
    have h2ne : ((2 : ℂ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    field_simp
  rw [mul_sub]
  congr 1
  symm
  calc (((2 : ℝ) ^ (j + 1) : ℝ) : ℂ)⁻¹ *
          ((2 * ∑ w₀ : Fin j → Bool, e ((n : ℝ) * salemMid j w₀ ω)) * (salemSinc (j + 1) n : ℂ))
      = ((((2 : ℝ) ^ (j + 1) : ℝ) : ℂ)⁻¹ * 2) *
          ((salemSinc (j + 1) n : ℂ) * ∑ w₀ : Fin j → Bool, e ((n : ℝ) * salemMid j w₀ ω)) := by ring
    _ = (salemSinc (j + 1) n : ℂ) *
          ((((2 : ℝ) ^ j : ℝ) : ℂ)⁻¹ * ∑ w₀ : Fin j → Bool, e ((n : ℝ) * salemMid j w₀ ω)) := by
          rw [h2]; ring

private lemma salem_mgf_single (j : ℕ) (n : ℤ) (Z : ℂ) (hZ : ‖Z‖ = 1) (lam : ℝ) :
    ∫ x, Real.exp (lam * (Z *
      (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
        (salemSinc (j + 1) n : ℂ))).re) ∂unif01
      ≤ Real.exp (2 * lam ^ 2) := by
  let X : ℝ → ℝ := fun x =>
    (Z * (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
      (salemSinc (j + 1) n : ℂ))).re
  have hX_meas : Measurable X := by
    dsimp [X]
    fun_prop
  have hX_abs : ∀ x : ℝ, |X x| ≤ 2 := by
    intro x
    calc |X x|
        ≤ ‖Z * (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
            (salemSinc (j + 1) n : ℂ))‖ := Complex.abs_re_le_norm _
      _ = ‖Z‖ * ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
            (salemSinc (j + 1) n : ℂ)‖ := norm_mul _ _
      _ = ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
            (salemSinc (j + 1) n : ℂ)‖ := by rw [hZ, one_mul]
      _ ≤ ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2)))‖ +
            ‖(salemSinc (j + 1) n : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_e, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_salemSinc_le_one (j + 1) n]
      _ = 2 := by norm_num
  have hX_int : Integrable X unif01 :=
    Integrable.of_bound hX_meas.aestronglyMeasurable 2 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hX_abs x)
  have hX_zero : ∫ x, X x ∂unif01 = 0 := by
    dsimp [X]
    have hce_int : Integrable (fun x : ℝ =>
        e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
          (salemSinc (j + 1) n : ℂ)) unif01 := by
      refine Integrable.of_bound ?_ 2 (ae_of_all _ fun x => ?_)
      · exact (Measurable.aestronglyMeasurable (by fun_prop))
      · calc ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
              (salemSinc (j + 1) n : ℂ)‖
            ≤ ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2)))‖ +
                ‖(salemSinc (j + 1) n : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_e, Complex.norm_real, Real.norm_eq_abs]
            linarith [abs_salemSinc_le_one (j + 1) n]
          _ = 2 := by norm_num
    have h1 : ∫ x, (Z * (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
        (salemSinc (j + 1) n : ℂ))).re ∂unif01 =
        (∫ x, Z * (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
          (salemSinc (j + 1) n : ℂ)) ∂unif01).re := by
      exact (Complex.reCLM.integral_comp_comm (hce_int.const_mul Z))
    rw [h1, integral_const_mul, integral_sub _ (integrable_const _)]
    · rw [integral_unif01_salem_step, integral_const]
      simp [Measure.real]
    · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => by rw [norm_e])
      exact (Measurable.aestronglyMeasurable (by fun_prop))
  have hexp_int : Integrable (fun x => Real.exp (lam * X x)) unif01 := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (2 * |lam|)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc lam * X x ≤ |lam * X x| := le_abs_self _
      _ = |lam| * |X x| := abs_mul _ _
      _ ≤ |lam| * 2 := mul_le_mul_of_nonneg_left (hX_abs x) (abs_nonneg _)
      _ = 2 * |lam| := by ring
  have hlin_int : Integrable (fun x =>
      ((2 - X x) / 4) * Real.exp (-2 * lam) + ((2 + X x) / 4) * Real.exp (2 * lam)) unif01 := by
    exact (((integrable_const (2 : ℝ)).sub hX_int).div_const 4 |>.mul_const _).add
      (((integrable_const (2 : ℝ)).add hX_int).div_const 4 |>.mul_const _)
  calc ∫ x, Real.exp (lam * X x) ∂unif01
      ≤ ∫ x, (((2 - X x) / 4) * Real.exp (-2 * lam) +
          ((2 + X x) / 4) * Real.exp (2 * lam)) ∂unif01 := by
        exact integral_mono hexp_int hlin_int (fun x => exp_mul_le_linear_on_Icc_two lam (X x) (hX_abs x))
    _ = (Real.exp (2 * lam) + Real.exp (-2 * lam)) / 2 := by
        have hrew : (fun x => ((2 - X x) / 4) * Real.exp (-2 * lam) +
            ((2 + X x) / 4) * Real.exp (2 * lam)) =
            (fun x => (Real.exp (2 * lam) + Real.exp (-2 * lam)) / 2 +
              ((Real.exp (2 * lam) - Real.exp (-2 * lam)) / 4) * X x) := by
          funext x; ring
        rw [hrew, integral_add (integrable_const _) (hX_int.const_mul _),
          integral_const, integral_const_mul, hX_zero]
        simp [Measure.real]
    _ ≤ Real.exp ((2 * lam) ^ 2 / 2) := by
        simpa [neg_mul] using cosh_le_exp_sq_div_two (2 * lam)
    _ = Real.exp (2 * lam ^ 2) := by congr 1; ring

private lemma dep_app_eq_cast {ι : Type*} {β : ι → Type*} (f : ∀ i, β i) {i₁ i₂ : ι}
    (h : i₁ = i₂) : f i₂ = Equiv.cast (congrArg β h) (f i₁) := by
  subst h; rfl

private lemma salem_mgf_step (j : ℕ) (n : ℤ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (μ : ℝ) :
    ∫ ω, Real.exp (μ * (ζ * (salemSum (j + 1) n ω -
      (salemSinc (j + 1) n : ℂ) * salemSum j n ω)).re) ∂salemTreeMeasure
      ≤ Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := by
  set lam : ℝ := ((2 : ℝ) ^ (j + 1))⁻¹ * μ
  let F : (∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ) → ℝ := fun y =>
    ∏ w : Fin (j + 1) → Bool,
      Real.exp (lam * (ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
        (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
          (salemSinc (j + 1) n : ℂ))).re)
  have hF_meas : Measurable F := by
    refine Finset.measurable_prod _ fun w _ => ?_
    have hm_proj : Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
        (fun k : Fin j => y k.castSucc)) := by fun_prop
    have hm1 : Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
        salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) :=
      (measurable_salemMidTrunc j (Fin.init w)).comp hm_proj
    have hm_eval : Measurable (fun y : ∀ k : Fin (j + 1), (Fin (k.1 + 1) → Bool) → ℝ =>
        y (Fin.last j) w) := by fun_prop
    have hm2 := measurable_clamp01.comp hm_eval
    fun_prop
  have hEq : ∀ ω : SalemTreeSpace,
      Real.exp (μ * (ζ * (salemSum (j + 1) n ω -
        (salemSinc (j + 1) n : ℂ) * salemSum j n ω)).re) =
        F (salemTrunc (j + 1) ω) := by
    intro ω
    rw [salemSum_diff_eq]
    have hpull : ζ * ((((2 : ℝ) ^ (j + 1) : ℝ) : ℂ)⁻¹ *
        ∑ w : Fin (j + 1) → Bool,
          e ((n : ℝ) * salemMid j (Fin.init w) ω) *
            (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2))) -
              (salemSinc (j + 1) n : ℂ))) =
        ((((2 : ℝ) ^ (j + 1) : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ w : Fin (j + 1) → Bool,
            ζ * e ((n : ℝ) * salemMid j (Fin.init w) ω) *
              (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (ω j w) - 1 / 2))) -
                (salemSinc (j + 1) n : ℂ)) := by
      rw [Complex.ofReal_inv, mul_left_comm ζ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hpull, Complex.re_ofReal_mul, Complex.re_sum, ← mul_assoc, mul_comm μ, Finset.mul_sum,
      Real.exp_sum]
    dsimp [F, lam]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [salemMid_eq_trunc]
    rfl
  simp_rw [hEq]
  have hmp := measurePreserving_salemTrunc (j + 1)
  have hF_bdd : ∀ y, ‖F y‖ ≤ Real.exp ((2 : ℝ) ^ (j + 1) * (2 * |lam|)) := by
    intro y
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hnonneg : 0 ≤ ∏ w : Fin (j + 1) → Bool,
        Real.exp (lam * (ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
          (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
            (salemSinc (j + 1) n : ℂ))).re) :=
      Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    rw [abs_of_nonneg hnonneg, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    calc ∑ w : Fin (j + 1) → Bool,
          lam * (ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
            (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
              (salemSinc (j + 1) n : ℂ))).re
        ≤ ∑ _w : Fin (j + 1) → Bool, (2 * |lam|) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hre : |(ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
              (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
                (salemSinc (j + 1) n : ℂ))).re| ≤ 2 := by
            calc |(ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
                (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
                  (salemSinc (j + 1) n : ℂ))).re|
                ≤ ‖ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc)) *
                  (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
                    (salemSinc (j + 1) n : ℂ))‖ := Complex.abs_re_le_norm _
              _ = ‖ζ‖ * ‖e ((n : ℝ) * salemMidTrunc j (Fin.init w) (fun k => y k.castSucc))‖ *
                  ‖e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (y (Fin.last j) w) - 1 / 2))) -
                    (salemSinc (j + 1) n : ℂ)‖ := by rw [norm_mul, norm_mul]
              _ ≤ 1 * 1 * (1 + 1) := by
                rw [hζ, norm_e, one_mul, one_mul]
                refine (norm_sub_le _ _).trans ?_
                rw [norm_e, Complex.norm_real, Real.norm_eq_abs]
                linarith [abs_salemSinc_le_one (j + 1) n]
              _ = 2 := by norm_num
          calc lam * _ ≤ |lam * _| := le_abs_self _
            _ = |lam| * |_| := abs_mul _ _
            _ ≤ |lam| * 2 := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
            _ = 2 * |lam| := by ring
      _ = (2 : ℝ) ^ (j + 1) * (2 * |lam|) := by simp
  rw [← integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable, hmp.map_eq]
  let α : Fin (j + 1) → Type := fun k => (Fin (k.1 + 1) → Bool) → ℝ
  let μs : ∀ k : Fin (j + 1), Measure (α k) := fun k => salemLevelMeasure k.1
  have hsplit := (measurePreserving_piFinSuccAbove μs (Fin.last j)).symm
  let Ψ := (MeasurableEquiv.piFinSuccAbove α (Fin.last j)).symm
  rw [← hsplit.map_eq,
    integral_map (MeasurableEquiv.measurable Ψ).aemeasurable hF_meas.aestronglyMeasurable]
  have hFG_int : Integrable (fun p => F (Ψ p))
      ((μs (Fin.last j)).prod (Measure.pi (fun k : Fin j => μs ((Fin.last j).succAbove k)))) :=
    Integrable.of_bound (hF_meas.comp (MeasurableEquiv.measurable Ψ)).aestronglyMeasurable
      (Real.exp ((2 : ℝ) ^ (j + 1) * (2 * |lam|))) (ae_of_all _ fun p => hF_bdd (Ψ p))
  rw [integral_prod_symm _ hFG_int]
  have hinner : ∀ prev : ∀ k : Fin j, α ((Fin.last j).succAbove k),
      ∫ cur : α (Fin.last j), F (Ψ (cur, prev)) ∂(μs (Fin.last j))
        ≤ Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := by
    intro prev
    let prev' : ∀ k : Fin j, α k.castSucc :=
      fun k => Equiv.cast (congrArg α (congrFun Fin.succAbove_last k)) (prev k)
    have hΨ_eval : ∀ cur : α (Fin.last j),
        F (Ψ (cur, prev)) =
          ∏ w : Fin (j + 1) → Bool,
            Real.exp (lam * (ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) prev') *
              (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 (cur w) - 1 / 2))) -
                (salemSinc (j + 1) n : ℂ))).re) := by
      intro cur
      have hΨ_def : Ψ (cur, prev) = Fin.insertNth (Fin.last j) cur prev := rfl
      rw [hΨ_def]
      dsimp [F]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hlast : Fin.insertNth (Fin.last j) cur prev (Fin.last j) = cur :=
        Fin.insertNth_apply_same (Fin.last j) cur prev
      have hprev : (fun k : Fin j => Fin.insertNth (Fin.last j) cur prev k.castSucc) = prev' := by
        funext k
        dsimp [prev']
        rw [dep_app_eq_cast (Fin.insertNth (Fin.last j) cur prev) (congrFun Fin.succAbove_last k),
          Fin.insertNth_apply_succAbove]
        rfl
      rw [hlast, hprev]
    simp_rw [hΨ_eval]
    let gStep : (Fin (j + 1) → Bool) → ℝ → ℝ := fun w x =>
      Real.exp (lam * (ζ * e ((n : ℝ) * salemMidTrunc j (Fin.init w) prev') *
        (e ((n : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹ * (clamp01 x - 1 / 2))) -
          (salemSinc (j + 1) n : ℂ))).re)
    change (∫ cur : (Fin (j + 1) → Bool) → ℝ,
        ∏ w : Fin (j + 1) → Bool, gStep w (cur w) ∂Measure.pi (fun _ => unif01)) ≤ _
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    calc ∏ w : Fin (j + 1) → Bool, ∫ x, gStep w x ∂unif01
        ≤ ∏ _w : Fin (j + 1) → Bool, Real.exp (2 * lam ^ 2) := by
          refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
          · exact integral_nonneg fun _ => (Real.exp_pos _).le
          · dsimp [gStep]
            apply salem_mgf_single j n
            rw [norm_mul, hζ, norm_e, one_mul]
      _ = Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, ← Real.exp_natCast_mul]
          congr 1
          dsimp [lam]
          push_cast
          have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          field_simp
  calc ∫ prev, (∫ cur, F (Ψ (cur, prev)) ∂(μs (Fin.last j)))
          ∂(Measure.pi (fun k : Fin j => μs ((Fin.last j).succAbove k)))
      ≤ ∫ _prev, Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2)
          ∂(Measure.pi (fun k : Fin j => μs ((Fin.last j).succAbove k))) := by
        exact integral_mono hFG_int.integral_prod_right (integrable_const _) hinner
    _ = Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := by
        rw [integral_const]
        simp [Measure.real]

private lemma measurable_salemSum (j : ℕ) (n : ℤ) : Measurable (salemSum j n) := by
  have hrew : salemSum j n = fun ω =>
      (((2 : ℝ) ^ j : ℝ) : ℂ)⁻¹ *
        ∑ w : Fin j → Bool, e ((n : ℝ) * salemMidTrunc j w (salemTrunc j ω)) := by
    funext ω; unfold salemSum; simp_rw [salemMid_eq_trunc]
  rw [hrew]
  refine measurable_const.mul (Finset.measurable_sum _ fun w _ => ?_)
  have hm := (measurable_salemMidTrunc j w).comp (measurePreserving_salemTrunc j).measurable
  unfold e
  fun_prop

private lemma salem_chernoff_dir (j : ℕ) (n : ℤ) (ζ : ℂ) (hζ : ‖ζ‖ = 1) {s : ℝ} (hs : 0 < s) :
    salemTreeMeasure {ω | s < (ζ * (salemSum (j + 1) n ω -
      (salemSinc (j + 1) n : ℂ) * salemSum j n ω)).re}
      ≤ ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8)) := by
  set μ : ℝ := (2 : ℝ) ^ (j + 1) * s / 4
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let Y : SalemTreeSpace → ℝ := fun ω =>
    (ζ * (salemSum (j + 1) n ω - (salemSinc (j + 1) n : ℂ) * salemSum j n ω)).re
  have hY_meas : Measurable Y := by
    dsimp [Y]
    have hm1 := measurable_salemSum (j + 1) n
    have hm2 := measurable_salemSum j n
    fun_prop
  have hY_bdd : ∀ ω, |Y ω| ≤ 2 := by
    intro ω
    dsimp [Y]
    have hsum_le : ∀ k : ℕ, ‖salemSum k n ω‖ ≤ 1 := by
      intro k
      unfold salemSum
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      calc ((2 : ℝ) ^ k)⁻¹ * ‖∑ w : Fin k → Bool, e ((n : ℝ) * salemMid k w ω)‖
          ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ w : Fin k → Bool, ‖e ((n : ℝ) * salemMid k w ω)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := by simp [norm_e]
        _ = 1 := inv_mul_cancel₀ (by positivity)
    calc |(ζ * (salemSum (j + 1) n ω - (salemSinc (j + 1) n : ℂ) * salemSum j n ω)).re|
        ≤ ‖ζ * (salemSum (j + 1) n ω - (salemSinc (j + 1) n : ℂ) * salemSum j n ω)‖ :=
          Complex.abs_re_le_norm _
      _ ≤ 1 * (1 + 1 * 1) := by
          rw [norm_mul, hζ, one_mul]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [hsum_le (j + 1), hsum_le j, abs_salemSinc_le_one (j + 1) n,
            norm_nonneg (salemSum j n ω)]
      _ = 2 := by norm_num
  have hexp_int : Integrable (fun ω => Real.exp (μ * Y ω)) salemTreeMeasure := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (2 * μ)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hY_bdd ω)).2])
  let E : Set SalemTreeSpace := {ω | s < Y ω}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hY_meas
  have hmarkov : Real.exp (μ * s) * (salemTreeMeasure E).toReal ≤
      Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := by
    calc Real.exp (μ * s) * (salemTreeMeasure E).toReal
        = ∫ _ω in E, Real.exp (μ * s) ∂salemTreeMeasure := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, Real.exp (μ * Y ω) ∂salemTreeMeasure := by
          refine setIntegral_mono_on (integrable_const _).integrableOn hexp_int.integrableOn hE_meas ?_
          intro ω hω
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hμ.le)
      _ ≤ ∫ ω, Real.exp (μ * Y ω) ∂salemTreeMeasure := by
          exact setIntegral_le_integral hexp_int (ae_of_all _ fun _ => (Real.exp_pos _).le)
      _ ≤ Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2) := salem_mgf_step j n ζ hζ μ
  have hprob : (salemTreeMeasure E).toReal ≤ Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8) := by
    have hdiv : (salemTreeMeasure E).toReal ≤
        Real.exp (2 * ((2 : ℝ) ^ (j + 1))⁻¹ * μ ^ 2 - μ * s) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov
    refine hdiv.trans (le_of_eq ?_)
    congr 1
    dsimp [μ]
    have h2ne : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [← ENNReal.ofReal_toReal (measure_ne_top salemTreeMeasure E)]
  exact ENNReal.ofReal_le_ofReal hprob

private lemma salem_chernoff_norm (j : ℕ) (n : ℤ) {t : ℝ} (ht : 0 < t) :
    salemTreeMeasure {ω | t < ‖salemSum (j + 1) n ω -
      (salemSinc (j + 1) n : ℂ) * salemSum j n ω‖}
      ≤ ENNReal.ofReal (4 * Real.exp (-(2 : ℝ) ^ (j + 1) * t ^ 2 / 16)) := by
  set s : ℝ := t / Real.sqrt 2
  have hs : 0 < s := div_pos ht (Real.sqrt_pos.mpr two_pos)
  let Δ : SalemTreeSpace → ℂ := fun ω =>
    salemSum (j + 1) n ω - (salemSinc (j + 1) n : ℂ) * salemSum j n ω
  have hsub : {ω | t < ‖Δ ω‖} ⊆
      ({ω | s < ((1 : ℂ) * Δ ω).re} ∪ {ω | s < ((-1 : ℂ) * Δ ω).re}) ∪
      ({ω | s < ((-Complex.I) * Δ ω).re} ∪ {ω | s < (Complex.I * Δ ω).re}) := by
    intro ω hω
    change t < ‖Δ ω‖ at hω
    have hsq : t ^ 2 < (Δ ω).re ^ 2 + (Δ ω).im ^ 2 := by
      have h1 : t ^ 2 < ‖Δ ω‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (Δ ω)]) hω
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h1
    have hs2 : s ^ 2 = t ^ 2 / 2 := by
      dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hor : s < |(Δ ω).re| ∨ s < |(Δ ω).im| := by
      by_contra hnot
      have h1 : (Δ ω).re ^ 2 ≤ s ^ 2 := by
        have ha : |(Δ ω).re| ≤ s := le_of_not_gt (fun h => hnot (Or.inl h))
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      have h2 : (Δ ω).im ^ 2 ≤ s ^ 2 := by
        have hb : |(Δ ω).im| ≤ s := le_of_not_gt (fun h => hnot (Or.inr h))
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      linarith
    have hre1 : ((1 : ℂ) * Δ ω).re = (Δ ω).re := by simp
    have hre2 : ((-1 : ℂ) * Δ ω).re = -(Δ ω).re := by simp
    have him1 : ((-Complex.I) * Δ ω).re = (Δ ω).im := by simp
    have him2 : (Complex.I * Δ ω).re = -(Δ ω).im := by simp
    simp only [Set.mem_union]
    rcases hor with hre | him
    · rcases lt_abs.mp hre with hpos | hneg
      · exact Or.inl (Or.inl (by change s < ((1 : ℂ) * Δ ω).re; rwa [hre1]))
      · exact Or.inl (Or.inr (by change s < ((-1 : ℂ) * Δ ω).re; rwa [hre2]))
    · rcases lt_abs.mp him with hpos | hneg
      · exact Or.inr (Or.inl (by change s < ((-Complex.I) * Δ ω).re; rwa [him1]))
      · exact Or.inr (Or.inr (by change s < (Complex.I * Δ ω).re; rwa [him2]))
  have hs_sq : -(2 : ℝ) ^ (j + 1) * s ^ 2 / 8 = -(2 : ℝ) ^ (j + 1) * t ^ 2 / 16 := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  calc salemTreeMeasure {ω | t < ‖Δ ω‖}
      ≤ salemTreeMeasure (({ω | s < ((1 : ℂ) * Δ ω).re} ∪ {ω | s < ((-1 : ℂ) * Δ ω).re}) ∪
          ({ω | s < ((-Complex.I) * Δ ω).re} ∪ {ω | s < (Complex.I * Δ ω).re})) :=
        measure_mono hsub
    _ ≤ (salemTreeMeasure {ω | s < ((1 : ℂ) * Δ ω).re} +
          salemTreeMeasure {ω | s < ((-1 : ℂ) * Δ ω).re}) +
        (salemTreeMeasure {ω | s < ((-Complex.I) * Δ ω).re} +
          salemTreeMeasure {ω | s < (Complex.I * Δ ω).re}) := by
        exact (measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8)) +
          ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8))) +
        (ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8)) +
          ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8))) := by
        gcongr
        · exact salem_chernoff_dir j n 1 (by simp) hs
        · exact salem_chernoff_dir j n (-1) (by simp) hs
        · exact salem_chernoff_dir j n (-Complex.I) (by simp) hs
        · exact salem_chernoff_dir j n Complex.I (by simp) hs
    _ = ENNReal.ofReal (4 * Real.exp (-(2 : ℝ) ^ (j + 1) * t ^ 2 / 16)) := by
        have hpos : 0 ≤ Real.exp (-(2 : ℝ) ^ (j + 1) * s ^ 2 / 8) := (Real.exp_pos _).le
        rw [← ENNReal.ofReal_add hpos hpos,
          ← ENNReal.ofReal_add (add_nonneg hpos hpos) (add_nonneg hpos hpos), hs_sq]
        congr 1; ring

private def salemJ0 (k : ℕ) : ℕ :=
  3 * Nat.log 2 k / 8

private def salemJ1 (k : ℕ) : ℕ :=
  5 * (Nat.log 2 k + 1) / 8 + 1

private lemma salemJ0_pos {k : ℕ} (hk : 16 ≤ k) : 1 ≤ salemJ0 k := by
  unfold salemJ0
  have hlog : 4 ≤ Nat.log 2 k := by
    have : 4 = Nat.log 2 (2 ^ 4) := (Nat.log_pow one_lt_two 4).symm
    rw [this]
    exact Nat.log_mono_right (by omega)
  omega

private lemma salemJ0_le_J1 (k : ℕ) : salemJ0 k ≤ salemJ1 k := by
  unfold salemJ0 salemJ1; omega

private lemma salemJ1_sub_J0_le (k : ℕ) : salemJ1 k - salemJ0 k ≤ Nat.log 2 k + 3 := by
  unfold salemJ0 salemJ1; omega

private lemma four_pow_salemJ0_le {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℝ) ^ salemJ0 k ≤ (k : ℝ) ^ (3 / 4 : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2pow : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h4 : (4 : ℝ) ^ salemJ0 k = (2 : ℝ) ^ ((2 * salemJ0 k : ℕ) : ℝ) := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, ← pow_mul, ← Real.rpow_natCast]
  rw [h4]
  have hexp_le : ((2 * salemJ0 k : ℕ) : ℝ) ≤ (3 / 4 : ℝ) * (Nat.log 2 k : ℝ) := by
    unfold salemJ0
    have hdiv : 8 * (3 * Nat.log 2 k / 8) ≤ 3 * Nat.log 2 k := Nat.mul_div_le _ _
    have hdiv' : (8 : ℝ) * ((3 * Nat.log 2 k / 8 : ℕ) : ℝ) ≤ 3 * (Nat.log 2 k : ℝ) := by
      exact_mod_cast hdiv
    push_cast
    linarith
  calc (2 : ℝ) ^ ((2 * salemJ0 k : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (Nat.log 2 k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    _ = (((2 ^ Nat.log 2 k : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul two_pos.le, mul_comm]
    _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h2pow (by norm_num)

private lemma two_pow_salemJ0_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (2 : ℝ) ^ salemJ0 k := by
  have hlt : (k : ℝ) ≤ ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self one_lt_two k)
  have hexp_ge : (3 / 8 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) - 2 ≤ (salemJ0 k : ℝ) := by
    unfold salemJ0
    have hmod' : (3 : ℝ) * (Nat.log 2 k : ℝ) ≤ 8 * ((3 * Nat.log 2 k / 8 : ℕ) : ℝ) + 7 := by
      have : 3 * Nat.log 2 k ≤ 8 * (3 * Nat.log 2 k / 8) + 7 := by omega
      exact_mod_cast this
    push_cast
    linarith
  calc (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ)
      ≤ (1 / 4 : ℝ) * (((2 ^ (Nat.log 2 k + 1) : ℕ) : ℝ)) ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlt (by norm_num)) (by norm_num)
    _ = (2 : ℝ) ^ ((3 / 8 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) - 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul two_pos.le, Real.rpow_sub two_pos]
        have hexp_comm : ((Nat.log 2 k + 1 : ℕ) : ℝ) * (3 / 8 : ℝ) =
            (3 / 8 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) := mul_comm _ _
        have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [hexp_comm, h22]
        ring
    _ ≤ (2 : ℝ) ^ ((salemJ0 k : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
    _ = (2 : ℝ) ^ salemJ0 k := Real.rpow_natCast 2 _

private lemma four_pow_salemJ1_ge (k : ℕ) :
    (k : ℝ) ^ (5 / 4 : ℝ) ≤ (4 : ℝ) ^ salemJ1 k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hlt : (k : ℝ) ≤ ((2 ^ (Nat.log 2 k + 1) : ℕ) : ℝ) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self one_lt_two k)
  have hexp_ge : (5 / 4 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ ((2 * salemJ1 k : ℕ) : ℝ) := by
    unfold salemJ1
    have : 5 * (Nat.log 2 k + 1) ≤ 8 * (5 * (Nat.log 2 k + 1) / 8 + 1) := by omega
    have h' : (5 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤
        8 * ((5 * (Nat.log 2 k + 1) / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have h4 : (4 : ℝ) ^ salemJ1 k = (2 : ℝ) ^ ((2 * salemJ1 k : ℕ) : ℝ) := by
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4eq, ← pow_mul, ← Real.rpow_natCast]
  rw [h4]
  calc (k : ℝ) ^ (5 / 4 : ℝ)
      ≤ (((2 ^ (Nat.log 2 k + 1) : ℕ) : ℝ)) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlt (by norm_num)
    _ = (2 : ℝ) ^ ((5 / 4 : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
          ← Real.rpow_mul two_pos.le, mul_comm]
    _ ≤ (2 : ℝ) ^ ((2 * salemJ1 k : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge

private def salemBadEvent (n : ℤ) : Set SalemTreeSpace :=
  ⋃ m ∈ Finset.Icc (salemJ0 n.natAbs) (salemJ1 n.natAbs),
    {ω | (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ)) <
      ‖salemSum m n ω - (salemSinc m n : ℂ) * salemSum (m - 1) n ω‖}

private lemma measure_salemBadEvent_le {n : ℤ} (hn : 16 ≤ n.natAbs) :
    salemTreeMeasure (salemBadEvent n) ≤
      ENNReal.ofReal (4 * ((n.natAbs + 4 : ℕ) : ℝ) *
        Real.exp (-((n.natAbs : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
  set k : ℕ := n.natAbs
  have hk1 : 1 ≤ k := by omega
  have ht_pos : 0 < (k : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast hk1) _
  unfold salemBadEvent
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ m ∈ Finset.Icc (salemJ0 k) (salemJ1 k),
      salemTreeMeasure {ω | (k : ℝ) ^ (-(1 / 8 : ℝ)) <
        ‖salemSum m n ω - (salemSinc m n : ℂ) * salemSum (m - 1) n ω‖}
        ≤ ENNReal.ofReal (4 * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm1 : 1 ≤ m := (salemJ0_pos hn).trans hm.1
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp only [Nat.add_sub_cancel]
    refine (salem_chernoff_norm j n ht_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr 1
    apply Real.exp_le_exp.mpr
    have h2m : (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) ≤ (2 : ℝ) ^ (j + 1) :=
      (two_pow_salemJ0_ge hk1).trans (pow_le_pow_right₀ one_le_two hm.1)
    have ht2 : ((k : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
    have hprod : (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ)) = (k : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast hk1)]
      congr 1; norm_num
    rw [ht2]
    have hge : ((1 / 4 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ)) * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (2 : ℝ) ^ (j + 1) * (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right h2m (by positivity)
    linarith
  calc ∑ m ∈ Finset.Icc (salemJ0 k) (salemJ1 k),
        salemTreeMeasure {ω | (k : ℝ) ^ (-(1 / 8 : ℝ)) <
          ‖salemSum m n ω - (salemSinc m n : ℂ) * salemSum (m - 1) n ω‖}
      ≤ ∑ _m ∈ Finset.Icc (salemJ0 k) (salemJ1 k),
          ENNReal.ofReal (4 * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (salemJ0 k) (salemJ1 k)).card : ℝ≥0∞) *
          ENNReal.ofReal (4 * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
        simp
    _ ≤ ENNReal.ofReal (4 * ((k + 4 : ℕ) : ℝ) *
          Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
        have hcard : (Finset.Icc (salemJ0 k) (salemJ1 k)).card ≤ k + 4 := by
          rw [Nat.card_Icc]
          have h1 := salemJ1_sub_J0_le k
          have h2 : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
          omega
        have hpos : 0 ≤ 4 * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64) := by positivity
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard' : ((Finset.Icc (salemJ0 k) (salemJ1 k)).card : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        nlinarith

private lemma exists_salem_realization :
    ∃ (ω₀ : SalemTreeSpace) (N₀ : ℕ), 16 ≤ N₀ ∧
      ∀ n : ℤ, N₀ ≤ n.natAbs →
        ∀ m ∈ Finset.Icc (salemJ0 n.natAbs) (salemJ1 n.natAbs),
          ‖salemSum m n ω₀ - (salemSinc m n : ℂ) * salemSum (m - 1) n ω₀‖
            ≤ (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ)) := by
  let B : ℕ → Set SalemTreeSpace := fun k =>
    if k < 16 then ∅ else salemBadEvent (k : ℤ) ∪ salemBadEvent (-(k : ℤ))
  have hB_le : ∀ k : ℕ, 16 ≤ k →
      salemTreeMeasure (B k) ≤
        ENNReal.ofReal (8 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
    intro k hk
    have hnot : ¬ k < 16 := by omega
    dsimp [B]
    simp only [hnot, ↓reduceIte]
    have h1 : salemTreeMeasure (salemBadEvent (k : ℤ)) ≤
        ENNReal.ofReal (4 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
      simpa using measure_salemBadEvent_le (n := (k : ℤ)) (by simpa using hk)
    have h2 : salemTreeMeasure (salemBadEvent (-(k : ℤ))) ≤
        ENNReal.ofReal (4 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
      simpa using measure_salemBadEvent_le (n := -(k : ℤ)) (by simpa using hk)
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    have hpos : 0 ≤ 4 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64) := by
      positivity
    rw [← ENNReal.ofReal_add hpos hpos]
    congr 1; ring
  have hsum_real : Summable (fun k : ℕ =>
      8 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64)) := by
    rw [← summable_nat_add_iff 1]
    let C0 : ℝ := 40 * ((Nat.factorial 24 : ℝ) * (64 : ℝ) ^ 24)
    have hg : Summable (fun k : ℕ => C0 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hbase : Summable (fun k : ℕ => (((k : ℝ) ^ 2)⁻¹)) :=
        Real.summable_nat_pow_inv.mpr one_lt_two
      exact ((summable_nat_add_iff 1).mpr hbase).mul_left C0
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
    set m : ℕ := k + 1
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set u : ℝ := (m : ℝ) ^ (1 / 8 : ℝ) / 64
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hpow24 : u ^ 24 / (Nat.factorial 24 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu_pos.le 24
    have hu24 : u ^ 24 = (m : ℝ) ^ (3 : ℕ) / (64 : ℝ) ^ 24 := by
      dsimp [u]
      rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 8 : ℝ)) 24, ← Real.rpow_mul hm_pos.le]
      have hexp : (1 / 8 : ℝ) * ((24 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hexp_inv : Real.exp (-u) ≤
        ((Nat.factorial 24 : ℝ) * (64 : ℝ) ^ 24) * ((m : ℝ) ^ 3)⁻¹ := by
      rw [Real.exp_neg]
      have hpos_lhs : 0 < u ^ 24 / (Nat.factorial 24 : ℝ) := by positivity
      have hinv := inv_anti₀ hpos_lhs hpow24
      refine hinv.trans (le_of_eq ?_)
      rw [hu24]
      field_simp
    have hm4 : ((m + 4 : ℕ) : ℝ) ≤ 5 * (m : ℝ) := by
      push_cast; linarith
    calc 8 * ((m + 4 : ℕ) : ℝ) * Real.exp (-((m : ℝ) ^ (1 / 8 : ℝ)) / 64)
        = 8 * ((m + 4 : ℕ) : ℝ) * Real.exp (-u) := by dsimp [u]; ring_nf
      _ ≤ 8 * (5 * (m : ℝ)) *
          (((Nat.factorial 24 : ℝ) * (64 : ℝ) ^ 24) * ((m : ℝ) ^ 3)⁻¹) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hm4 (by norm_num)) hexp_inv
            (Real.exp_pos _).le (by positivity)
      _ = C0 * (((m : ℝ) ^ 2)⁻¹) := by
          dsimp [C0]
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          field_simp
          ring
  have htsum_ne_top : (∑' k : ℕ, salemTreeMeasure (B k)) ≠ ⊤ := by
    let g : ℕ → ℝ≥0∞ := fun k =>
      ENNReal.ofReal (8 * ((k + 4 : ℕ) : ℝ) * Real.exp (-((k : ℝ) ^ (1 / 8 : ℝ)) / 64))
    have hle : ∀ k : ℕ, salemTreeMeasure (B k) ≤ g k := by
      intro k
      by_cases hk : k < 16
      · dsimp [B]; simp [hk]
      · exact hB_le k (by omega)
    have hg_ne_top : (∑' k : ℕ, g k) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hg_ne_top (tsum_le_tsum hle)
  have hae : ∀ᵐ ω ∂salemTreeMeasure, ∀ᶠ k in atTop, ω ∉ B k :=
    MeasureTheory.ae_eventually_notMem htsum_ne_top
  rcases hae.exists with ⟨ω₀, hω₀⟩
  rw [Filter.eventually_atTop] at hω₀
  rcases hω₀ with ⟨K₀, hK₀⟩
  refine ⟨ω₀, max 16 K₀, le_max_left _ _, ?_⟩
  intro n hn m hm
  set k : ℕ := n.natAbs
  have hk16 : 16 ≤ k := (le_max_left 16 K₀).trans hn
  have hkK : K₀ ≤ k := (le_max_right 16 K₀).trans hn
  have hnotB : ω₀ ∉ B k := hK₀ k hkK
  have hnot16 : ¬ k < 16 := by omega
  dsimp [B] at hnotB
  simp only [hnot16, ↓reduceIte] at hnotB
  have hnotEvent : ω₀ ∉ salemBadEvent n := by
    rcases Int.natAbs_eq n with hpos | hneg
    · rw [hpos]; exact fun h => hnotB (Or.inl h)
    · rw [hneg]; exact fun h => hnotB (Or.inr h)
  by_contra hgt
  have hlt : (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ)) <
      ‖salemSum m n ω₀ - (salemSinc m n : ℂ) * salemSum (m - 1) n ω₀‖ := lt_of_not_ge hgt
  apply hnotEvent
  unfold salemBadEvent
  exact Set.mem_biUnion hm hlt

private lemma salemSum_bound_at_J1 {ω₀ : SalemTreeSpace} {n : ℤ} (hn16 : 16 ≤ n.natAbs)
    (hstep : ∀ m ∈ Finset.Icc (salemJ0 n.natAbs) (salemJ1 n.natAbs),
      ‖salemSum m n ω₀ - (salemSinc m n : ℂ) * salemSum (m - 1) n ω₀‖
        ≤ (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ))) :
    ‖salemSum (salemJ1 n.natAbs) n ω₀‖ ≤
      ((Nat.log 2 n.natAbs + 5 : ℕ) : ℝ) * (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ)) := by
  set k : ℕ := n.natAbs
  have hk_ne : n ≠ 0 := by
    intro h0; subst h0; simp [k] at hn16
  have hk1 : 1 ≤ k := by omega
  have hsum_le_one : ∀ m : ℕ, ‖salemSum m n ω₀‖ ≤ 1 := by
    intro m
    unfold salemSum
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
    calc ((2 : ℝ) ^ m)⁻¹ * ‖∑ w : Fin m → Bool, e ((n : ℝ) * salemMid m w ω₀)‖
        ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ w : Fin m → Bool, ‖e ((n : ℝ) * salemMid m w ω₀)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := by simp [norm_e]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hJ0 : ‖salemSum (salemJ0 k) n ω₀‖ ≤ 2 * (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have hm0 : salemJ0 k ∈ Finset.Icc (salemJ0 k) (salemJ1 k) :=
      Finset.mem_Icc.mpr ⟨le_rfl, salemJ0_le_J1 k⟩
    have h1 := hstep (salemJ0 k) hm0
    have htri : ‖salemSum (salemJ0 k) n ω₀‖ ≤
        ‖(salemSinc (salemJ0 k) n : ℂ) * salemSum (salemJ0 k - 1) n ω₀‖ +
          ‖salemSum (salemJ0 k) n ω₀ -
            (salemSinc (salemJ0 k) n : ℂ) * salemSum (salemJ0 k - 1) n ω₀‖ := by
      simpa using norm_add_le
        ((salemSinc (salemJ0 k) n : ℂ) * salemSum (salemJ0 k - 1) n ω₀)
        (salemSum (salemJ0 k) n ω₀ -
          (salemSinc (salemJ0 k) n : ℂ) * salemSum (salemJ0 k - 1) n ω₀)
    have hsinc : |salemSinc (salemJ0 k) n| ≤ (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
      have habs_n : |(n : ℝ)| = (k : ℝ) := abs_intCast_eq_natAbs n
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      calc |salemSinc (salemJ0 k) n|
          ≤ (4 : ℝ) ^ salemJ0 k / (3 * Real.pi * |(n : ℝ)|) :=
            abs_salemSinc_le_inv (salemJ0 k) hk_ne
        _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) / (3 * Real.pi * (k : ℝ)) := by
            rw [habs_n]
            exact div_le_div_of_nonneg_right (four_pow_salemJ0_le hk1) (by positivity)
        _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) / (1 * (k : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            have hpi : (1 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_three]
            exact mul_le_mul_of_nonneg_right hpi (by positivity)
        _ = (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
        _ = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_sub hk_pos]
            congr 1; norm_num
        _ ≤ (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num)
    have hprod : ‖(salemSinc (salemJ0 k) n : ℂ) * salemSum (salemJ0 k - 1) n ω₀‖ ≤
        (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |salemSinc (salemJ0 k) n| * ‖salemSum (salemJ0 k - 1) n ω₀‖
          ≤ (k : ℝ) ^ (-(1 / 8 : ℝ)) * 1 :=
            mul_le_mul hsinc (hsum_le_one _) (norm_nonneg _) (by positivity)
        _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) := mul_one _
    linarith
  have hind : ∀ d : ℕ, salemJ0 k + d ≤ salemJ1 k →
      ‖salemSum (salemJ0 k + d) n ω₀‖ ≤ ((d + 2 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hJ0
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc] at hd ⊢
      have hd' : salemJ0 k + d ≤ salemJ1 k := by omega
      have hmem : salemJ0 k + d + 1 ∈ Finset.Icc (salemJ0 k) (salemJ1 k) :=
        Finset.mem_Icc.mpr ⟨by omega, hd⟩
      have hst := hstep (salemJ0 k + d + 1) hmem
      simp only [Nat.add_sub_cancel] at hst
      have htri : ‖salemSum (salemJ0 k + d + 1) n ω₀‖ ≤
          ‖(salemSinc (salemJ0 k + d + 1) n : ℂ) * salemSum (salemJ0 k + d) n ω₀‖ +
            ‖salemSum (salemJ0 k + d + 1) n ω₀ -
              (salemSinc (salemJ0 k + d + 1) n : ℂ) * salemSum (salemJ0 k + d) n ω₀‖ := by
        simpa using norm_add_le
          ((salemSinc (salemJ0 k + d + 1) n : ℂ) * salemSum (salemJ0 k + d) n ω₀)
          (salemSum (salemJ0 k + d + 1) n ω₀ -
            (salemSinc (salemJ0 k + d + 1) n : ℂ) * salemSum (salemJ0 k + d) n ω₀)
      have hprod : ‖(salemSinc (salemJ0 k + d + 1) n : ℂ) * salemSum (salemJ0 k + d) n ω₀‖ ≤
          ‖salemSum (salemJ0 k + d) n ω₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_salemSinc_le_one _ _)
      have hih := ih hd'
      have hrew_d : ((d + 1 + 2 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) =
          ((d + 2 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) + (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
        push_cast; ring
      rw [hrew_d]
      linarith
  have heq : salemJ0 k + (salemJ1 k - salemJ0 k) = salemJ1 k :=
    Nat.add_sub_of_le (salemJ0_le_J1 k)
  have h1 := hind (salemJ1 k - salemJ0 k) (by rw [heq])
  rw [heq] at h1
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hdiff := salemJ1_sub_J0_le k
  exact_mod_cast (by omega : salemJ1 k - salemJ0 k + 2 ≤ Nat.log 2 k + 5)

/-! ### Pushforward Cantor measure on `AddCircle (1 : ℝ)` -/

private def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairBoolMeasure)

private instance : IsProbabilityMeasure coinMeasure := by
  dsimp [coinMeasure]; infer_instance

private def coinPrefix (m : ℕ) (b : ℕ → Bool) : Fin m → Bool :=
  fun i => b i.1

private lemma measurePreserving_coinPrefix (m : ℕ) :
    MeasurePreserving (coinPrefix m) coinMeasure
      (Measure.pi (fun _ : Fin m => fairBoolMeasure)) := by
  let e : Fin m ≃ Finset.range m :=
    { toFun := fun k => ⟨k.1, Finset.mem_range.mpr k.2⟩
      invFun := fun x => ⟨x.1, Finset.mem_range.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Φ : (Finset.range m → Bool) ≃ᵐ (Fin m → Bool) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Finset.range m => Bool) e).symm
  have h1 : MeasurePreserving (Finset.range m).restrict coinMeasure
      (Measure.pi (fun _ : Finset.range m => fairBoolMeasure)) :=
    ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict (fun _ : ℕ => fairBoolMeasure)⟩
  have h2 : MeasurePreserving Φ
      (Measure.pi (fun _ : Finset.range m => fairBoolMeasure))
      (Measure.pi (fun _ : Fin m => fairBoolMeasure)) :=
    (measurePreserving_piCongrLeft (fun _ : Finset.range m => fairBoolMeasure) e).symm
  have hcomp : (⇑Φ ∘ (Finset.range m).restrict) = coinPrefix m := by
    funext b k
    rfl
  rw [← hcomp]
  exact h2.comp h1

private lemma integral_coinMeasure_prefix (m : ℕ) (g : (Fin m → Bool) → ℂ) :
    ∫ b, g (coinPrefix m b) ∂coinMeasure =
      (((2 : ℝ) ^ m : ℝ) : ℂ)⁻¹ * ∑ w : Fin m → Bool, g w := by
  have hmp := measurePreserving_coinPrefix m
  have hg_meas : Measurable g := measurable_of_finite g
  rw [← integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable, hmp.map_eq]
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ w : Fin m → Bool,
      (Measure.pi (fun _ : Fin m => fairBoolMeasure)).real {w} = ((2 : ℝ) ^ m)⁻¹ := by
    intro w
    rw [Measure.real]
    have hset : ({w} : Set (Fin m → Bool)) = Set.univ.pi (fun i : Fin m => {w i}) := by
      ext v
      simp [funext_iff]
    rw [hset, Measure.pi_pi]
    have hbool : ∀ s : Bool, fairBoolMeasure {s} = (1 / 2 : ℝ≥0∞) := by
      intro s; cases s <;> simp [fairBoolMeasure]
    simp_rw [hbool]
    simp [ENNReal.toReal_pow]
  simp_rw [hsing, Complex.real_smul, ← Finset.mul_sum]
  push_cast
  rfl

private def salemBranchTerm (ω₀ : SalemTreeSpace) (j : ℕ) (b : ℕ → Bool) : ℝ :=
  3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (ω₀ j (coinPrefix (j + 1) b))

private def salemBranch (ω₀ : SalemTreeSpace) (b : ℕ → Bool) : ℝ :=
  ∑' j : ℕ, salemBranchTerm ω₀ j b

private lemma salemBranchTerm_nonneg (ω₀ : SalemTreeSpace) (j : ℕ) (b : ℕ → Bool) :
    0 ≤ salemBranchTerm ω₀ j b := by
  unfold salemBranchTerm
  have := clamp01_nonneg (ω₀ j (coinPrefix (j + 1) b))
  positivity

private lemma salemBranchTerm_le (ω₀ : SalemTreeSpace) (j : ℕ) (b : ℕ → Bool) :
    salemBranchTerm ω₀ j b ≤ 3 * ((4 : ℝ) ^ (j + 1))⁻¹ := by
  unfold salemBranchTerm
  calc 3 * ((4 : ℝ) ^ (j + 1))⁻¹ * clamp01 (ω₀ j (coinPrefix (j + 1) b))
      ≤ 3 * ((4 : ℝ) ^ (j + 1))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (clamp01_le_one _) (by positivity)
    _ = 3 * ((4 : ℝ) ^ (j + 1))⁻¹ := mul_one _

private lemma summable_salem_bound :
    Summable (fun j : ℕ => 3 * ((4 : ℝ) ^ (j + 1))⁻¹) := by
  have hrew : (fun j : ℕ => 3 * ((4 : ℝ) ^ (j + 1))⁻¹) =
      fun j : ℕ => (3 / 4 : ℝ) * ((1 / 4 : ℝ) ^ j) := by
    funext j
    rw [pow_succ, one_div, inv_pow]
    ring
  rw [hrew]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma continuous_salemBranch (ω₀ : SalemTreeSpace) :
    Continuous (salemBranch ω₀) := by
  unfold salemBranch
  refine continuous_tsum (fun j => ?_) summable_salem_bound (fun j b => ?_)
  · unfold salemBranchTerm
    have hpref : Continuous (coinPrefix (j + 1)) :=
      continuous_pi fun i => continuous_apply i.1
    have hdisc : Continuous (fun w : Fin (j + 1) → Bool => clamp01 (ω₀ j w)) :=
      continuous_of_discreteTopology
    exact continuous_const.mul (hdisc.comp hpref)
  · rw [Real.norm_eq_abs, abs_of_nonneg (salemBranchTerm_nonneg ω₀ j b)]
    exact salemBranchTerm_le ω₀ j b

private lemma salemLeft_coinPrefix_eq_sum (ω₀ : SalemTreeSpace) (m : ℕ) (b : ℕ → Bool) :
    salemLeft m (coinPrefix m b) ω₀ =
      ∑ j ∈ Finset.range m, salemBranchTerm ω₀ j b := by
  induction m with
  | zero => simp [salemLeft]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    unfold salemLeft
    have hinit : Fin.init (coinPrefix (m + 1) b) = coinPrefix m b := by
      ext i; rfl
    rw [hinit, ih]
    rfl

private lemma abs_salemBranch_sub_salemMid_le (ω₀ : SalemTreeSpace) (m : ℕ) (b : ℕ → Bool) :
    |salemBranch ω₀ b - salemMid m (coinPrefix m b) ω₀| ≤
      (1 / 2 : ℝ) * ((4 : ℝ) ^ m)⁻¹ := by
  have hsum : Summable (fun j : ℕ => salemBranchTerm ω₀ j b) :=
    Summable.of_nonneg_of_le (fun j => salemBranchTerm_nonneg ω₀ j b)
      (fun j => salemBranchTerm_le ω₀ j b) summable_salem_bound
  have hsplit : salemBranch ω₀ b =
      (∑ j ∈ Finset.range m, salemBranchTerm ω₀ j b) +
        ∑' k : ℕ, salemBranchTerm ω₀ (k + m) b := by
    unfold salemBranch
    exact (hsum.sum_add_tsum_nat_add m).symm
  rw [hsplit, ← salemLeft_coinPrefix_eq_sum]
  have htail_nonneg : 0 ≤ ∑' k : ℕ, salemBranchTerm ω₀ (k + m) b :=
    tsum_nonneg fun k => salemBranchTerm_nonneg ω₀ (k + m) b
  have htail_le : (∑' k : ℕ, salemBranchTerm ω₀ (k + m) b) ≤ ((4 : ℝ) ^ m)⁻¹ := by
    have hgeom : (fun k : ℕ => 3 * ((4 : ℝ) ^ (k + m + 1))⁻¹) =
        fun k : ℕ => (3 / 4 * ((4 : ℝ) ^ m)⁻¹) * ((1 / 4 : ℝ) ^ k) := by
      funext k
      rw [show k + m + 1 = k + (m + 1) by omega, pow_add, pow_succ, one_div, inv_pow]
      ring
    have hsum_b : Summable (fun k : ℕ => 3 * ((4 : ℝ) ^ (k + m + 1))⁻¹) := by
      rw [hgeom]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc (∑' k : ℕ, salemBranchTerm ω₀ (k + m) b)
        ≤ ∑' k : ℕ, 3 * ((4 : ℝ) ^ (k + m + 1))⁻¹ :=
          Summable.tsum_le_tsum (fun k => salemBranchTerm_le ω₀ (k + m) b)
            ((summable_nat_add_iff m).mpr hsum) hsum_b
      _ = ((4 : ℝ) ^ m)⁻¹ := by
          rw [hgeom, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          ring
  unfold salemMid
  rw [abs_le]
  constructor <;> linarith

/-- Theorem 5(c), Part 2(a): Existence of a symmetric purely singular Borel probability measure
`ν ⊥ m_𝕋` on `𝕋` with polynomial Fourier decay `|ν̂(n)| ≤ C (1 + |n|)^{-1/9}` (constructed via
the self-contained randomized Salem–Cantor tree). -/
theorem theorem_5_c_salem_cantor_measure :
    ∃ (ν : Measure (AddCircle (1 : ℝ))),
      IsProbabilityMeasure ν ∧
      ν.map (fun θ => -θ) = ν ∧
      Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ n : ℤ,
          ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖
            ≤ C * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) := by
  rcases exists_salem_realization with ⟨ω₀, N₀, hN₀_16, hω₀⟩
  let γ : (ℕ → Bool) → AddCircle (1 : ℝ) := fun b => (salemBranch ω₀ b : AddCircle (1 : ℝ))
  have hγ_cont : Continuous γ :=
    (QuotientAddGroup.continuous_mk).comp (continuous_salemBranch ω₀)
  let μ₀ : Measure (AddCircle (1 : ℝ)) := coinMeasure.map γ
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply hγ_cont.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have hhaar_eq_vol : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    have := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
    simpa using this.symm
  have hcantor_null : ∀ center : ∀ m : ℕ, (Fin (m + 1) → Bool) → AddCircle (1 : ℝ),
      (AddCircle.haarAddCircle (T := (1 : ℝ)))
        (⋂ m : ℕ, ⋃ w : Fin (m + 1) → Bool,
          Metric.closedBall (center m w) ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹)) = 0 := by
    intro center
    let K' : Set (AddCircle (1 : ℝ)) :=
      ⋂ m : ℕ, ⋃ w : Fin (m + 1) → Bool,
        Metric.closedBall (center m w) ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹)
    change (AddCircle.haarAddCircle (T := (1 : ℝ))) K' = 0
    rw [hhaar_eq_vol]
    apply le_antisymm _ zero_le
    have hle_m : ∀ m : ℕ, volume K' ≤ ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹) := by
      intro m
      have hsub : K' ⊆ ⋃ w : Fin (m + 1) → Bool,
          Metric.closedBall (center m w) ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹) :=
        Set.iInter_subset _ m
      refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
      have hball : ∀ w : Fin (m + 1) → Bool,
          volume (Metric.closedBall (center m w) ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹)) =
            ENNReal.ofReal (((4 : ℝ) ^ (m + 1))⁻¹) := by
        intro w
        rw [AddCircle.volume_closedBall]
        congr 1
        have hle1 : ((4 : ℝ) ^ (m + 1))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have h2 : 2 * ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹) = ((4 : ℝ) ^ (m + 1))⁻¹ := by ring
        rw [h2, min_eq_right hle1]
      simp_rw [hball]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
      rw [← ENNReal.ofReal_nsmul]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2ne : (2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) two_ne_zero
      have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (((2 : ℝ) ^ (m + 1))⁻¹))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have hrew : (fun m : ℕ => ((2 : ℝ) ^ (m + 1))⁻¹) =
          fun m : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
        funext m; rw [pow_succ, one_div, inv_pow]; ring
      have hp : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rw [hrew]
      simpa using hp.const_mul (1 / 2 : ℝ)
    exact ge_of_tendsto' htend hle_m
  let K : Set (AddCircle (1 : ℝ)) :=
    ⋂ m : ℕ, ⋃ w : Fin (m + 1) → Bool,
      Metric.closedBall (salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ))
        ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹)
  have hK_meas : MeasurableSet K :=
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hγ_in_K : ∀ b : ℕ → Bool, γ b ∈ K := by
    intro b
    refine Set.mem_iInter.mpr fun m => Set.mem_iUnion.mpr ⟨coinPrefix (m + 1) b, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [γ]
    rw [← QuotientAddGroup.mk_sub]
    calc ‖((salemBranch ω₀ b - salemMid (m + 1) (coinPrefix (m + 1) b) ω₀ : ℝ) :
            AddCircle (1 : ℝ))‖
        ≤ ‖salemBranch ω₀ b - salemMid (m + 1) (coinPrefix (m + 1) b) ω₀‖ :=
          QuotientAddGroup.norm_mk_le_norm
      _ = |salemBranch ω₀ b - salemMid (m + 1) (coinPrefix (m + 1) b) ω₀| := Real.norm_eq_abs _
      _ ≤ (1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹ :=
          abs_salemBranch_sub_salemMid_le ω₀ (m + 1) b
  have hμ₀_compl : μ₀ Kᶜ = 0 := by
    rw [Measure.map_apply hγ_cont.measurable hK_meas.compl]
    have hemp : γ ⁻¹' Kᶜ = ∅ := by
      ext b; simp [hγ_in_K b]
    rw [hemp, measure_empty]
  have hhaar_K : (AddCircle.haarAddCircle (T := (1 : ℝ))) K = 0 :=
    hcantor_null (fun m w => (salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ)))
  have hμ₀_fourier : ∀ n : ℤ, N₀ ≤ n.natAbs →
      ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀‖ ≤
        (((Nat.log 2 n.natAbs + 5 : ℕ) : ℝ) * (n.natAbs : ℝ) ^ (-(1 / 8 : ℝ))) +
          Real.pi * (n.natAbs : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro n hn
    set k : ℕ := n.natAbs
    have hk16 : 16 ≤ k := hN₀_16.trans hn
    have hk1 : 1 ≤ k := by omega
    let fn : AddCircle (1 : ℝ) → ℂ := fun θ => (AddCircle.toCircle θ : ℂ) ^ n
    have hfn_cont : Continuous fn := by
      have hrew : fn = fun θ => AddCircle.fourier n θ := by
        funext θ; exact toCircle_zpow_eq_fourier θ n
      rw [hrew]; exact (AddCircle.fourier n).continuous
    rw [show (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀) = ∫ b, fn (γ b) ∂coinMeasure from
      integral_map hγ_cont.measurable.aemeasurable hfn_cont.aestronglyMeasurable]
    have hfnγ : ∀ b : ℕ → Bool, fn (γ b) = e ((n : ℝ) * salemBranch ω₀ b) := by
      intro b; dsimp [fn, γ]; exact toCircle_coe_zpow_eq_e (salemBranch ω₀ b) n
    simp_rw [hfnγ]
    set m₁ : ℕ := salemJ1 k
    have hSj1 : salemSum m₁ n ω₀ =
        ∫ b, e ((n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀) ∂coinMeasure := by
      rw [integral_coinMeasure_prefix m₁ (fun w => e ((n : ℝ) * salemMid m₁ w ω₀))]
      rfl
    have hdiff_norm : ‖(∫ b, e ((n : ℝ) * salemBranch ω₀ b) ∂coinMeasure) - salemSum m₁ n ω₀‖ ≤
        Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [hSj1, ← integral_sub]
      · calc ‖∫ b, (e ((n : ℝ) * salemBranch ω₀ b) -
                e ((n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀)) ∂coinMeasure‖
            ≤ ∫ b, ‖e ((n : ℝ) * salemBranch ω₀ b) -
                e ((n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀)‖ ∂coinMeasure :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _b, (Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ))) ∂coinMeasure := by
              refine integral_mono ?_ (integrable_const _) (fun b => ?_)
              · refine Integrable.of_bound ?_ 2 (ae_of_all _ fun b => ?_)
                · have hc1 : Continuous (fun b => e ((n : ℝ) * salemBranch ω₀ b)) := by
                    have := continuous_salemBranch ω₀; fun_prop
                  have hc2 : Continuous (fun b => e ((n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀)) := by
                    have hpref : Continuous (coinPrefix m₁) :=
                      continuous_pi fun i => continuous_apply i.1
                    have hdisc : Continuous (fun w : Fin m₁ → Bool =>
                        e ((n : ℝ) * salemMid m₁ w ω₀)) := continuous_of_discreteTopology
                    exact hdisc.comp hpref
                  exact (hc1.sub hc2).norm.aestronglyMeasurable
                · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                  refine (norm_sub_le _ _).trans ?_
                  rw [norm_e, norm_e]; norm_num
              · have habs_n : |(n : ℝ)| = (k : ℝ) := abs_intCast_eq_natAbs n
                have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
                calc ‖e ((n : ℝ) * salemBranch ω₀ b) -
                      e ((n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀)‖
                    ≤ 2 * Real.pi * |(n : ℝ) * salemBranch ω₀ b -
                        (n : ℝ) * salemMid m₁ (coinPrefix m₁ b) ω₀| := norm_e_sub_le _ _
                  _ = 2 * Real.pi * ((k : ℝ) *
                        |salemBranch ω₀ b - salemMid m₁ (coinPrefix m₁ b) ω₀|) := by
                      rw [← mul_sub, abs_mul, habs_n]
                  _ ≤ 2 * Real.pi * ((k : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ m₁)⁻¹)) := by
                      gcongr
                      exact abs_salemBranch_sub_salemMid_le ω₀ m₁ b
                  _ = Real.pi * ((k : ℝ) / (4 : ℝ) ^ m₁) := by ring
                  _ ≤ Real.pi * ((k : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
                      gcongr
                      exact four_pow_salemJ1_ge k
                  _ = Real.pi * ((k : ℝ) ^ (1 : ℝ) / (k : ℝ) ^ (5 / 4 : ℝ)) := by
                      rw [Real.rpow_one]
                  _ = Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
                      rw [← Real.rpow_sub hk_pos]
                      congr 1; norm_num
          _ = Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [integral_const]; simp [Measure.real]
      · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun b => by rw [norm_e])
        have := continuous_salemBranch ω₀
        have hc : Continuous (fun b => e ((n : ℝ) * salemBranch ω₀ b)) := by fun_prop
        exact hc.aestronglyMeasurable
      · refine Integrable.of_bound ?_ 1 (ae_of_all _ fun b => by rw [norm_e])
        have hpref : Continuous (coinPrefix m₁) := continuous_pi fun i => continuous_apply i.1
        have hdisc : Continuous (fun w : Fin m₁ → Bool => e ((n : ℝ) * salemMid m₁ w ω₀)) :=
          continuous_of_discreteTopology
        exact (hdisc.comp hpref).aestronglyMeasurable
    have htri : ‖∫ b, e ((n : ℝ) * salemBranch ω₀ b) ∂coinMeasure‖ ≤
        ‖salemSum m₁ n ω₀‖ +
          ‖(∫ b, e ((n : ℝ) * salemBranch ω₀ b) ∂coinMeasure) - salemSum m₁ n ω₀‖ := by
      simpa using norm_add_le (salemSum m₁ n ω₀)
        ((∫ b, e ((n : ℝ) * salemBranch ω₀ b) ∂coinMeasure) - salemSum m₁ n ω₀)
    have hS_bound := salemSum_bound_at_J1 hk16 (hω₀ n hn)
    linarith
  -- Symmetrize `ν = (1/2) μ₀ + (1/2) (μ₀.map (-·))`
  let negMap : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := fun θ => -θ
  have hneg_meas : Measurable negMap := continuous_neg.measurable
  let ν : Measure (AddCircle (1 : ℝ)) :=
    (1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • (μ₀.map negMap)
  have hμ₀neg_prob : IsProbabilityMeasure (μ₀.map negMap) :=
    ⟨by rw [Measure.map_apply hneg_meas MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, ENNReal.inv_two_add_inv_two]
  have hν_symm : ν.map negMap = ν := by
    ext s hs
    rw [Measure.map_apply hneg_meas hs]
    dsimp [ν]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Measure.map_apply hneg_meas (hneg_meas hs), Measure.map_apply hneg_meas hs]
    have hinv : negMap ⁻¹' (negMap ⁻¹' s) = s := by
      ext θ; simp [negMap]
    rw [hinv, add_comm]
  have hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    let Tset : Set (AddCircle (1 : ℝ)) := Kᶜ ∩ (negMap ⁻¹' Kᶜ)
    have hT_meas : MeasurableSet Tset := hK_meas.compl.inter (hneg_meas hK_meas.compl)
    have hν_T : ν Tset = 0 := by
      dsimp [ν]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : μ₀ Tset = 0 := measure_mono_null Set.inter_subset_left hμ₀_compl
      have h2 : (μ₀.map negMap) Tset = 0 := by
        rw [Measure.map_apply hneg_meas hT_meas]
        have hsub : negMap ⁻¹' Tset ⊆ Kᶜ := by
          intro θ hθ; simpa [Tset, negMap] using hθ.2
        exact measure_mono_null hsub hμ₀_compl
      simp [h1, h2]
    have hhaar_Tc : (AddCircle.haarAddCircle (T := (1 : ℝ))) Tsetᶜ = 0 := by
      have hnegK : negMap ⁻¹' K =
          ⋂ m : ℕ, ⋃ w : Fin (m + 1) → Bool,
            Metric.closedBall (-(salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ)))
              ((1 / 2 : ℝ) * ((4 : ℝ) ^ (m + 1))⁻¹) := by
        ext θ
        simp only [K, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, Metric.mem_closedBall,
          dist_eq_norm, negMap]
        refine forall_congr' fun m => exists_congr fun w => ?_
        have hnorm : ‖-θ - (salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ))‖ =
            ‖θ - -(salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ))‖ := by
          rw [← norm_neg]
          congr 1
          abel
        rw [hnorm]
      have hhaar_negK : (AddCircle.haarAddCircle (T := (1 : ℝ))) (negMap ⁻¹' K) = 0 := by
        rw [hnegK]
        exact hcantor_null (fun m w => -(salemMid (m + 1) w ω₀ : AddCircle (1 : ℝ)))
      have hTc : Tsetᶜ = K ∪ (negMap ⁻¹' K) := by
        ext θ; simp [Tset]
      rw [hTc]
      refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
      rw [hhaar_K, hhaar_negK]
      simp
    exact ⟨Tset, hT_meas, hν_T, hhaar_Tc⟩
  -- Constant C for polynomial Fourier decay `(1 + |n|)^{-1/9}`
  let C_tail : ℝ := (2 : ℝ) ^ (1 / 9 : ℝ) * (72 / Real.log 2 + 5 + Real.pi)
  let C_head : ℝ := (1 + (N₀ : ℝ)) ^ (1 / 9 : ℝ)
  let C : ℝ := max C_tail C_head
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp [C_head]; positivity) (le_max_right _ _)
  refine ⟨ν, hν_prob, hν_symm, hν_sing, C, hC_pos, ?_⟩
  intro n
  have hchar_int : ∀ μ' : Measure (AddCircle (1 : ℝ)), [IsFiniteMeasure μ'] →
      ∀ m : ℤ, Integrable (fun θ => (AddCircle.toCircle θ : ℂ) ^ m) μ' := by
    intro μ' _ m
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun θ => ?_)
    · have hc : Continuous (fun θ : AddCircle (1 : ℝ) => (AddCircle.toCircle θ : ℂ) ^ m) := by
        have hrew : (fun θ : AddCircle (1 : ℝ) => (AddCircle.toCircle θ : ℂ) ^ m) =
            fun θ => AddCircle.fourier m θ := by
          funext θ; exact toCircle_zpow_eq_fourier θ m
        rw [hrew]; exact (AddCircle.fourier m).continuous
      exact hc.aestronglyMeasurable
    · rw [toCircle_zpow_eq_fourier, AddCircle.fourier_apply]
      exact (Circle.norm_coe _).le
  have hν_int_eq : (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν) =
      (1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀) +
        (1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ (-n) ∂μ₀) := by
    dsimp [ν]
    rw [integral_add_measure (Integrable.smul_measure (hchar_int μ₀ n) (by simp))
      (Integrable.smul_measure (hchar_int (μ₀.map negMap) n) (by simp))]
    rw [integral_smul_measure, integral_smul_measure]
    have hmap : (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂(μ₀.map negMap)) =
        ∫ θ, (AddCircle.toCircle θ : ℂ) ^ (-n) ∂μ₀ := by
      have hc : Continuous (fun θ : AddCircle (1 : ℝ) => (AddCircle.toCircle θ : ℂ) ^ n) := by
        have hrew : (fun θ : AddCircle (1 : ℝ) => (AddCircle.toCircle θ : ℂ) ^ n) =
            fun θ => AddCircle.fourier n θ := by
          funext θ; exact toCircle_zpow_eq_fourier θ n
        rw [hrew]; exact (AddCircle.fourier n).continuous
      rw [integral_map hneg_meas.aemeasurable hc.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun θ => toCircle_neg_zpow θ n)
    rw [hmap]
    simp [ENNReal.toReal_inv]
  by_cases hnN : n.natAbs < N₀
  · have := hν_prob
    have hnorm_le_one : ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖ ≤ 1 := by
      calc ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖
          ≤ ∫ θ, ‖(AddCircle.toCircle θ : ℂ) ^ n‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _θ, (1 : ℝ) ∂ν := by
            refine integral_mono (hchar_int ν n).norm (integrable_const _) (fun θ => ?_)
            rw [toCircle_zpow_eq_fourier, AddCircle.fourier_apply, Circle.norm_coe]
        _ = 1 := by rw [integral_const]; simp [Measure.real]
    have habs_eq : |(n : ℝ)| = (n.natAbs : ℝ) := abs_intCast_eq_natAbs n
    have h1 : 1 + |(n : ℝ)| ≤ 1 + (N₀ : ℝ) := by
      rw [habs_eq]
      have : (n.natAbs : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hnN
      linarith
    have hrpow : (1 + (N₀ : ℝ)) ^ (-(1 / 9 : ℝ)) ≤ (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) :=
      rpow_neg_anti (by positivity) h1 (by norm_num)
    calc ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖
        ≤ 1 := hnorm_le_one
      _ = C_head * (1 + (N₀ : ℝ)) ^ (-(1 / 9 : ℝ)) := by
          dsimp [C_head]
          rw [← Real.rpow_add (by positivity)]
          norm_num
      _ ≤ C_head * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow (by dsimp [C_head]; positivity)
      _ ≤ C * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hnN' : N₀ ≤ n.natAbs := le_of_not_gt hnN
    set k : ℕ := n.natAbs
    have hk16 : 16 ≤ k := hN₀_16.trans hnN'
    have hk1 : 1 ≤ k := by omega
    have habs_eq : |(n : ℝ)| = (k : ℝ) := abs_intCast_eq_natAbs n
    have hμ₀_both : ∀ m : ℤ, m.natAbs = k →
        ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ m ∂μ₀‖ ≤
          C_tail * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) := by
      intro m hm_abs
      have hmN : N₀ ≤ m.natAbs := by rw [hm_abs]; exact hnN'
      have h1 := hμ₀_fourier m hmN
      rw [hm_abs] at h1
      have hlog_le : (Nat.log 2 k : ℝ) ≤ (72 / Real.log 2) * (k : ℝ) ^ (1 / 72 : ℝ) := by
        have h2pow : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hexp_ge : (Real.log 2 / 72) * (Nat.log 2 k : ℝ) ≤
            (((2 ^ Nat.log 2 k : ℕ) : ℝ)) ^ (1 / 72 : ℝ) := by
          have hrw : (((2 ^ Nat.log 2 k : ℕ) : ℝ)) ^ (1 / 72 : ℝ) =
              Real.exp ((Real.log 2 / 72) * (Nat.log 2 k : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ),
              ← Real.rpow_mul two_pos.le, Real.rpow_def_of_pos two_pos]
            congr 1; ring
          rw [hrw]
          linarith [Real.add_one_le_exp ((Real.log 2 / 72) * (Nat.log 2 k : ℝ))]
        have hle_k : (Real.log 2 / 72) * (Nat.log 2 k : ℝ) ≤ (k : ℝ) ^ (1 / 72 : ℝ) :=
          hexp_ge.trans (Real.rpow_le_rpow (by positivity) h2pow (by norm_num))
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        linarith
      have hterm1 : ((Nat.log 2 k + 5 : ℕ) : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) ≤
          (72 / Real.log 2 + 5) * (k : ℝ) ^ (-(1 / 9 : ℝ)) := by
        push_cast
        rw [add_mul, add_mul]
        have hp1 : (k : ℝ) ^ (1 / 72 : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) =
            (k : ℝ) ^ (-(1 / 9 : ℝ)) := by
          rw [← Real.rpow_add (by exact_mod_cast hk1)]
          congr 1; norm_num
        have ha : (Nat.log 2 k : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ)) ≤
            (72 / Real.log 2) * (k : ℝ) ^ (-(1 / 9 : ℝ)) := by
          calc (Nat.log 2 k : ℝ) * (k : ℝ) ^ (-(1 / 8 : ℝ))
              ≤ ((72 / Real.log 2) * (k : ℝ) ^ (1 / 72 : ℝ)) * (k : ℝ) ^ (-(1 / 8 : ℝ)) :=
                mul_le_mul_of_nonneg_right hlog_le (by positivity)
            _ = (72 / Real.log 2) * (k : ℝ) ^ (-(1 / 9 : ℝ)) := by rw [mul_assoc, hp1]
        have hb : 5 * (k : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 5 * (k : ℝ) ^ (-(1 / 9 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num))
            (by norm_num)
        linarith
      have hterm2 : Real.pi * (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          Real.pi * (k : ℝ) ^ (-(1 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) (by norm_num))
          Real.pi_pos.le
      have hk_vs_1k : (k : ℝ) ^ (-(1 / 9 : ℝ)) ≤
          (2 : ℝ) ^ (1 / 9 : ℝ) * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) := by
        rw [habs_eq]
        have h1k : 1 + (k : ℝ) ≤ 2 * (k : ℝ) := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hr : (2 * (k : ℝ)) ^ (-(1 / 9 : ℝ)) ≤ (1 + (k : ℝ)) ^ (-(1 / 9 : ℝ)) :=
          rpow_neg_anti (by positivity) h1k (by norm_num)
        rw [Real.mul_rpow two_pos.le (by positivity)] at hr
        have h2inv : (2 : ℝ) ^ (1 / 9 : ℝ) * (2 : ℝ) ^ (-(1 / 9 : ℝ)) = 1 := by
          rw [← Real.rpow_add two_pos]; norm_num
        calc (k : ℝ) ^ (-(1 / 9 : ℝ))
            = ((2 : ℝ) ^ (1 / 9 : ℝ) * (2 : ℝ) ^ (-(1 / 9 : ℝ))) *
                (k : ℝ) ^ (-(1 / 9 : ℝ)) := by rw [h2inv, one_mul]
          _ = (2 : ℝ) ^ (1 / 9 : ℝ) * ((2 : ℝ) ^ (-(1 / 9 : ℝ)) * (k : ℝ) ^ (-(1 / 9 : ℝ))) :=
              mul_assoc _ _ _
          _ ≤ (2 : ℝ) ^ (1 / 9 : ℝ) * (1 + (k : ℝ)) ^ (-(1 / 9 : ℝ)) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
      calc ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ m ∂μ₀‖
          ≤ (72 / Real.log 2 + 5 + Real.pi) * (k : ℝ) ^ (-(1 / 9 : ℝ)) := by
            linarith
        _ ≤ (72 / Real.log 2 + 5 + Real.pi) *
              ((2 : ℝ) ^ (1 / 9 : ℝ) * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ))) :=
            mul_le_mul_of_nonneg_left hk_vs_1k (by
              have : 0 < Real.log 2 := Real.log_pos one_lt_two
              positivity)
        _ = C_tail * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) := by dsimp [C_tail]; ring
    rw [hν_int_eq]
    calc ‖(1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀) +
            (1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ (-n) ∂μ₀)‖
        ≤ ‖(1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀)‖ +
            ‖(1 / 2 : ℝ) • (∫ θ, (AddCircle.toCircle θ : ℂ) ^ (-n) ∂μ₀)‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂μ₀‖ +
            (1 / 2 : ℝ) * ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (-n) ∂μ₀‖ := by
          simp
      _ ≤ (1 / 2 : ℝ) * (C_tail * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ))) +
            (1 / 2 : ℝ) * (C_tail * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ))) := by
          gcongr
          · exact hμ₀_both n rfl
          · exact hμ₀_both (-n) (Int.natAbs_neg n)
      _ = C_tail * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) := by ring
      _ ≤ C * (1 + |(n : ℝ)|) ^ (-(1 / 9 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ## Product singularity and product Fourier decay -/

private lemma torusProdMeasure_mutuallySingular
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (r : ℕ) (hr : 1 ≤ r) :
    Measure.MutuallySingular (torusProdMeasure r ν) (torusHaarMeasure r) := by
  rcases hν_sing with ⟨A, hA_meas, hν_A, hhaar_Ac⟩
  let S : Set (Fin r → AddCircle (1 : ℝ)) := Set.univ.pi (fun _ : Fin r => Aᶜ)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => hA_meas.compl
  have hν_Ac : ν Aᶜ = 1 := by
    have h1 := prob_compl_eq_one_sub hA_meas (μ := ν)
    rw [hν_A, tsub_zero] at h1
    exact h1
  have : IsProbabilityMeasure (torusProdMeasure r ν) := by
    unfold torusProdMeasure; infer_instance
  have hν_S : torusProdMeasure r ν S = 1 := by
    unfold torusProdMeasure
    rw [Measure.pi_pi]
    simp [hν_Ac]
  have hν_Sc : torusProdMeasure r ν Sᶜ = 0 := by
    rw [prob_compl_eq_one_sub hS_meas, hν_S, tsub_self]
  have hhaar_S : torusHaarMeasure r S = 0 := by
    unfold torusHaarMeasure torusProdMeasure
    rw [Measure.pi_pi]
    simp [hhaar_Ac, zero_pow (by omega : r ≠ 0)]
  exact ⟨Sᶜ, hS_meas.compl, hν_Sc, by simpa [compl_compl] using hhaar_S⟩

private lemma torusProdMeasure_fourier_decay
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (C δ : ℝ) (hC : 0 < C) (_hδ : 0 < δ)
    (hν_decay : ∀ n : ℤ,
      ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖ ≤ C * (1 + |(n : ℝ)|) ^ (-δ))
    (r : ℕ) (hr : 1 ≤ r) (w : Fin r → ℤ) :
    ‖torusFourier (torusProdMeasure r ν) w‖ ≤ C * (1 + (vecInfNorm w : ℝ)) ^ (-δ) := by
  have htc : ∀ θ : Fin r → AddCircle (1 : ℝ),
      torusChar w θ = ∏ c : Fin r, AddCircle.fourier (w c) (θ c) := by
    intro θ
    unfold torusChar
    refine Finset.prod_congr rfl fun c _ => toCircle_zpow_eq_fourier (θ c) (w c)
  have hfourier_eq : torusFourier (torusProdMeasure r ν) w =
      ∏ c : Fin r, ∫ t, (AddCircle.toCircle t : ℂ) ^ (w c) ∂ν := by
    unfold torusFourier torusProdMeasure
    simp_rw [htc]
    rw [MeasureTheory.integral_fintype_prod_eq_prod]
    refine Finset.prod_congr rfl fun c _ => ?_
    refine integral_congr_ae (ae_of_all _ fun t => (toCircle_zpow_eq_fourier t (w c)).symm)
  rw [hfourier_eq, norm_prod]
  have hle_one : ∀ c : Fin r, ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (w c) ∂ν‖ ≤ 1 := by
    intro c
    calc ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (w c) ∂ν‖
        ≤ ∫ θ, ‖(AddCircle.toCircle θ : ℂ) ^ (w c)‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ _θ, (1 : ℝ) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun θ => ?_)
          dsimp only
          rw [toCircle_zpow_eq_fourier, AddCircle.fourier_apply, Circle.norm_coe]
      _ = 1 := by rw [integral_const]; simp [Measure.real]
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r)) hne
    (fun c => (w c).natAbs)
  have hmax : |(w c₀ : ℝ)| = (vecInfNorm w : ℝ) := by
    unfold vecInfNorm
    rw [hc₀]
    exact abs_intCast_eq_natAbs (w c₀)
  have hprod_rest :
      ∏ c ∈ Finset.univ.erase c₀, ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (w c) ∂ν‖ ≤
        ∏ _c ∈ Finset.univ.erase c₀, (1 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c _ => hle_one c)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)]
  calc ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (w c₀) ∂ν‖ *
        ∏ c ∈ Finset.univ.erase c₀, ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ (w c) ∂ν‖
      ≤ (C * (1 + |(w c₀ : ℝ)|) ^ (-δ)) *
        ∏ _c ∈ Finset.univ.erase c₀, (1 : ℝ) :=
        mul_le_mul (hν_decay (w c₀)) hprod_rest
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = C * (1 + (vecInfNorm w : ℝ)) ^ (-δ) := by
        rw [Finset.prod_const_one, mul_one, hmax]


/-! ## Discrete Shannon entropy calculus and `r = 1` full half-space tail -/

private lemma negMulLog_weighted_sum_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * Real.negMulLog (x i) ≤ Real.negMulLog (∑ i ∈ s, w i * x i) := by
  set m : ℝ := ∑ i ∈ s, w i * x i
  have hm_nonneg : 0 ≤ m := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hzero : ∀ i ∈ s, w i * Real.negMulLog (x i) = 0 := by
      intro i hi
      have hterm0 : w i * x i = 0 := by
        have hsum0 : ∑ j ∈ s, w j * x j = 0 := hm0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun j hj => mul_nonneg (hw j hj) (hx j hj))).mp hsum0 i hi
      rcases mul_eq_zero.mp hterm0 with hwi | hxi
      · simp [hwi]
      · simp [hxi]
    rw [← hm0, Real.negMulLog_zero, Finset.sum_eq_zero hzero]
  · have hterm : ∀ i ∈ s,
        w i * Real.negMulLog (x i) + (w i * x i) * Real.log m ≤ w i * (m - x i) := by
      intro i hi
      by_cases hxi0 : x i = 0
      · simp only [hxi0, Real.negMulLog_zero, mul_zero, zero_mul, add_zero, sub_zero]
        exact mul_nonneg (hw i hi) hm_pos.le
      · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx i hi) (Ne.symm hxi0)
        have hlog : Real.log (m / x i) ≤ m / x i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm_pos hxi_pos)
        have hmul : (w i * x i) * Real.log (m / x i) ≤ (w i * x i) * (m / x i - 1) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (hw i hi) hxi_pos.le)
        have hrhs : (w i * x i) * (m / x i - 1) = w i * (m - x i) := by
          field_simp
        have hlhs : (w i * x i) * Real.log (m / x i) =
            w i * Real.negMulLog (x i) + (w i * x i) * Real.log m := by
          rw [Real.log_div hm_pos.ne' hxi_pos.ne']
          unfold Real.negMulLog
          ring
        linarith
    have hsum := Finset.sum_le_sum hterm
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, one_mul] at hsum
    change (∑ i ∈ s, w i * Real.negMulLog (x i)) + m * Real.log m ≤ m - m at hsum
    change ∑ i ∈ s, w i * Real.negMulLog (x i) ≤ -m * Real.log m
    linarith

private lemma partition_measure_toReal_sum_inter {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : MeasPartition mΩ)
    {E : Set Ω} (hE : MeasurableSet E) :
    ∑ i : Fin Q.n, (μ (E ∩ Q.parts i)).toReal = (μ E).toReal := by
  have hunion : (⋃ i : Fin Q.n, E ∩ Q.parts i) = E := by
    rw [← Set.inter_iUnion, Q.cover, Set.inter_univ]
  have hdisj : Pairwise (fun i j : Fin Q.n => Disjoint (E ∩ Q.parts i) (E ∩ Q.parts j)) :=
    fun i j hij => (Q.disj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hm : ∀ i : Fin Q.n, MeasurableSet (E ∩ Q.parts i) := fun i => hE.inter (Q.meas i)
  have hmeas_eq : μ E = ∑ i : Fin Q.n, μ (E ∩ Q.parts i) := by
    conv_lhs => rw [← hunion]
    rw [measure_iUnion hdisj hm, tsum_fintype]
  rw [hmeas_eq, ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)]

private lemma partition_measure_toReal_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : MeasPartition mΩ) :
    ∑ i : Fin Q.n, (μ (Q.parts i)).toReal = 1 := by
  have h := partition_measure_toReal_sum_inter μ Q MeasurableSet.univ
  simpa [Set.univ_inter] using h

private lemma shannonEntropy_nonneg {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Q : MeasPartition mΩ) :
    0 ≤ shannonEntropy μ Q := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  have hle : μ (Q.parts i) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
  rw [measure_univ] at hle
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

private lemma shannonEntropy_trivial {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    shannonEntropy μ (MeasPartition.trivial mΩ) = 0 := by
  unfold shannonEntropy MeasPartition.trivial
  simp

private lemma shannonEntropy_comap {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (Q : MeasPartition mΩ) {g : Ω → Ω} (hmp : MeasurePreserving g μ μ) :
    shannonEntropy μ (Q.comap hmp.measurable) = shannonEntropy μ Q := by
  unfold shannonEntropy MeasPartition.comap
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hmp.measure_preimage (Q.meas i).nullMeasurableSet]

private lemma join_parts_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P R : MeasPartition mΩ)
    (p : Fin (P.join R).n) :
    (P.join R).parts p =
      P.parts (finProdFinEquiv.symm p).1 ∩ R.parts (finProdFinEquiv.symm p).2 := rfl

private lemma comap_parts_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (Q : MeasPartition mΩ)
    {g : Ω → Ω} (hg : Measurable g) (i : Fin (Q.comap hg).n) :
    (Q.comap hg).parts i = g ⁻¹' (Q.parts i) := rfl

private lemma trivial_parts_eq {Ω : Type*} (mΩ : MeasurableSpace Ω)
    (i : Fin (MeasPartition.trivial mΩ).n) :
    (MeasPartition.trivial mΩ).parts i = Set.univ := rfl

private lemma shannonEntropy_join_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P R : MeasPartition mΩ) :
    shannonEntropy μ (P.join R) =
      ∑ i : Fin P.n, ∑ j : Fin R.n, Real.negMulLog (μ (P.parts i ∩ R.parts j)).toReal := by
  unfold shannonEntropy
  simp only [join_parts_eq]
  exact (Fintype.sum_equiv finProdFinEquiv.symm
    (fun p : Fin (P.join R).n =>
      Real.negMulLog (μ (P.parts (finProdFinEquiv.symm p).1 ∩
        R.parts (finProdFinEquiv.symm p).2)).toReal)
    (fun q : Fin P.n × Fin R.n =>
      Real.negMulLog (μ (P.parts q.1 ∩ R.parts q.2)).toReal)
    (fun _ => rfl)).trans (Fintype.sum_prod_type _)

/-- `P` refines `R` modulo `μ`-null sets if every atom of `P` is a.e. contained in some atom of `R`. -/
private def RefinesAE {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P R : MeasPartition mΩ) : Prop :=
  ∀ i : Fin P.n, ∃ j : Fin R.n, μ (P.parts i \ R.parts j) = 0

private lemma shannonEntropy_join_eq_left_of_refinesAE {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {P R : MeasPartition mΩ} (h : RefinesAE μ P R) :
    shannonEntropy μ (P.join R) = shannonEntropy μ P := by
  rw [shannonEntropy_join_sum]
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with ⟨j₀, hj₀⟩
  rw [Finset.sum_eq_single j₀]
  · have hEq : μ (P.parts i ∩ R.parts j₀) = μ (P.parts i) := by
      refine le_antisymm (measure_mono Set.inter_subset_left) ?_
      have hunion : (P.parts i ∩ R.parts j₀) ∪ (P.parts i \ R.parts j₀) = P.parts i :=
        Set.inter_union_sdiff _ _
      conv_lhs => rw [← hunion]
      have hle := measure_union_le (μ := μ) (P.parts i ∩ R.parts j₀) (P.parts i \ R.parts j₀)
      rwa [hj₀, add_zero] at hle
    rw [hEq]
  · intro j _ hne
    have hsub : P.parts i ∩ R.parts j ⊆ P.parts i \ R.parts j₀ := by
      intro x hx
      refine ⟨hx.1, fun hxj₀ => ?_⟩
      exact Set.disjoint_left.mp (R.disj hne) hx.2 hxj₀
    rw [measure_mono_null hsub hj₀]
    simp
  · intro hnot
    exact absurd (Finset.mem_univ j₀) hnot

private lemma shannonEntropy_join_comm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P R : MeasPartition mΩ) :
    shannonEntropy μ (P.join R) = shannonEntropy μ (R.join P) := by
  rw [shannonEntropy_join_sum, shannonEntropy_join_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Set.inter_comm]

/-- Discrete conditional Shannon entropy `H(A | B) = H(A ∨ B) - H(B)`. -/
private def discCondEntropy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (A B : MeasPartition mΩ) : ℝ :=
  shannonEntropy μ (A.join B) - shannonEntropy μ B

private lemma discCondEntropy_eq_weighted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : MeasPartition mΩ) :
    discCondEntropy μ A B =
      ∑ j : Fin B.n, (μ (B.parts j)).toReal *
        ∑ i : Fin A.n,
          Real.negMulLog (if (μ (B.parts j)).toReal = 0 then 0
            else (μ (A.parts i ∩ B.parts j)).toReal / (μ (B.parts j)).toReal) := by
  unfold discCondEntropy
  rw [shannonEntropy_join_sum, Finset.sum_comm]
  unfold shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  set q : ℝ := (μ (B.parts j)).toReal
  have hsum_i : ∑ i : Fin A.n, (μ (A.parts i ∩ B.parts j)).toReal = q := by
    dsimp [q]
    simpa [Set.inter_comm] using partition_measure_toReal_sum_inter μ A (B.meas j)
  by_cases hq : q = 0
  · have hzero : ∀ i : Fin A.n, (μ (A.parts i ∩ B.parts j)).toReal = 0 := by
      intro i
      have h0 : ∑ k : Fin A.n, (μ (A.parts k ∩ B.parts j)).toReal = 0 := hsum_i.trans hq
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)).mp h0 i
        (Finset.mem_univ i)
    simp [hq, hzero]
  · simp only [hq, ↓reduceIte, Finset.mul_sum]
    have hterm : ∀ i : Fin A.n,
        q * Real.negMulLog ((μ (A.parts i ∩ B.parts j)).toReal / q) =
          Real.negMulLog (μ (A.parts i ∩ B.parts j)).toReal -
            ((μ (A.parts i ∩ B.parts j)).toReal / q) * Real.negMulLog q := by
      intro i
      have hmul := Real.negMulLog_mul q ((μ (A.parts i ∩ B.parts j)).toReal / q)
      have hcancel : q * ((μ (A.parts i ∩ B.parts j)).toReal / q) =
          (μ (A.parts i ∩ B.parts j)).toReal := mul_div_cancel₀ _ hq
      rw [hcancel] at hmul
      linarith
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, hsum_i,
      div_self hq, one_mul]

private lemma discCondEntropy_nonneg {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : MeasPartition mΩ) :
    0 ≤ discCondEntropy μ A B := by
  rw [discCondEntropy_eq_weighted]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs with hq
  · simp
  · have hq_pos : 0 < (μ (B.parts j)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
    have hle : (μ (A.parts i ∩ B.parts j)).toReal ≤ (μ (B.parts j)).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
    exact Real.negMulLog_nonneg (div_nonneg ENNReal.toReal_nonneg hq_pos.le)
      ((div_le_one hq_pos).mpr hle)

private lemma shannonEntropy_le_join_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : MeasPartition mΩ) :
    shannonEntropy μ A ≤ shannonEntropy μ (A.join B) := by
  have h := discCondEntropy_nonneg μ B A
  unfold discCondEntropy at h
  rw [shannonEntropy_join_comm μ B A] at h
  linarith

private lemma shannonEntropy_le_of_refinesAE {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {P R : MeasPartition mΩ} (h : RefinesAE μ P R) :
    shannonEntropy μ R ≤ shannonEntropy μ P := by
  calc shannonEntropy μ R
      ≤ shannonEntropy μ (R.join P) := shannonEntropy_le_join_left μ R P
    _ = shannonEntropy μ (P.join R) := shannonEntropy_join_comm μ R P
    _ = shannonEntropy μ P := shannonEntropy_join_eq_left_of_refinesAE μ h

private lemma shannonEntropy_eq_of_mutual_refinesAE {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {P R : MeasPartition mΩ}
    (h1 : RefinesAE μ P R) (h2 : RefinesAE μ R P) :
    shannonEntropy μ P = shannonEntropy μ R :=
  le_antisymm (shannonEntropy_le_of_refinesAE μ h2) (shannonEntropy_le_of_refinesAE μ h1)

private lemma refinesAE_join_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P R : MeasPartition mΩ) : RefinesAE μ (P.join R) P := by
  intro p
  refine ⟨(finProdFinEquiv.symm p).1, ?_⟩
  have hemp : (P.join R).parts p \ P.parts (finProdFinEquiv.symm p).1 = ∅ := by
    ext x
    simp only [join_parts_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  rw [hemp, measure_empty]

private lemma refinesAE_join_right {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (P R : MeasPartition mΩ) : RefinesAE μ (P.join R) R := by
  intro p
  refine ⟨(finProdFinEquiv.symm p).2, ?_⟩
  have hemp : (P.join R).parts p \ R.parts (finProdFinEquiv.symm p).2 = ∅ := by
    ext x
    simp only [join_parts_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  rw [hemp, measure_empty]

private lemma refinesAE_trans {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {A B C : MeasPartition mΩ}
    (hAB : RefinesAE μ A B) (hBC : RefinesAE μ B C) : RefinesAE μ A C := by
  intro i
  rcases hAB i with ⟨j, hj⟩
  rcases hBC j with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hsub : A.parts i \ C.parts k ⊆ (A.parts i \ B.parts j) ∪ (B.parts j \ C.parts k) := by
    intro x hx
    by_cases hxb : x ∈ B.parts j
    · exact Or.inr ⟨hxb, hx.2⟩
    · exact Or.inl ⟨hx.1, hxb⟩
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
  simp [hj, hk]

private lemma refinesAE_to_join {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {A B C : MeasPartition mΩ}
    (hAB : RefinesAE μ A B) (hAC : RefinesAE μ A C) : RefinesAE μ A (B.join C) := by
  intro i
  rcases hAB i with ⟨j, hj⟩
  rcases hAC i with ⟨k, hk⟩
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  have hsub : A.parts i \ (B.join C).parts (finProdFinEquiv (j, k)) ⊆
      (A.parts i \ B.parts j) ∪ (A.parts i \ C.parts k) := by
    intro x hx
    simp only [MeasPartition.join, Equiv.symm_apply_apply, Set.mem_diff, Set.mem_inter_iff] at hx
    by_cases hxb : x ∈ B.parts j
    · exact Or.inr ⟨hx.1, fun hxc => hx.2 ⟨hxb, hxc⟩⟩
    · exact Or.inl ⟨hx.1, hxb⟩
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
  simp [hj, hk]

private lemma discCondEntropy_le_of_refinesAE_right {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : MeasPartition mΩ)
    {B C : MeasPartition mΩ} (hBC : RefinesAE μ B C) :
    discCondEntropy μ A B ≤ discCondEntropy μ A C := by
  -- First reduce to `B = C.join B`: note `B` and `C.join B` mutually refine each other!
  have hB_eq : shannonEntropy μ B = shannonEntropy μ (C.join B) :=
    shannonEntropy_eq_of_mutual_refinesAE μ
      (refinesAE_to_join μ hBC (fun i => ⟨i, by simp⟩))
      (refinesAE_join_right μ C B)
  have hAB_eq : shannonEntropy μ (A.join B) = shannonEntropy μ (A.join (C.join B)) :=
    shannonEntropy_eq_of_mutual_refinesAE μ
      (refinesAE_to_join μ (refinesAE_join_left μ A B)
        (refinesAE_to_join μ (refinesAE_trans μ (refinesAE_join_right μ A B) hBC)
          (refinesAE_join_right μ A B)))
      (refinesAE_to_join μ (refinesAE_join_left μ A (C.join B))
        (refinesAE_trans μ (refinesAE_join_right μ A (C.join B)) (refinesAE_join_right μ C B)))
  have hcond_eq : discCondEntropy μ A B = discCondEntropy μ A (C.join B) := by
    unfold discCondEntropy; rw [hB_eq, hAB_eq]
  rw [hcond_eq, discCondEntropy_eq_weighted μ A (C.join B), discCondEntropy_eq_weighted μ A C]
  -- Group `(C.join B)` indices `p` by `(k, j) = finProdFinEquiv.symm p`
  have hreindex :
      (∑ p : Fin (C.join B).n, (μ ((C.join B).parts p)).toReal *
        ∑ i : Fin A.n,
          Real.negMulLog (if (μ ((C.join B).parts p)).toReal = 0 then 0
            else (μ (A.parts i ∩ (C.join B).parts p)).toReal /
              (μ ((C.join B).parts p)).toReal)) =
      ∑ k : Fin C.n, ∑ j : Fin B.n,
        (μ (C.parts k ∩ B.parts j)).toReal *
          ∑ i : Fin A.n,
            Real.negMulLog
              (if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
                else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                  (μ (C.parts k ∩ B.parts j)).toReal) := by
    simp only [join_parts_eq]
    refine (Fintype.sum_equiv finProdFinEquiv.symm _
      (fun q : Fin C.n × Fin B.n =>
        (μ (C.parts q.1 ∩ B.parts q.2)).toReal *
          ∑ i : Fin A.n,
            Real.negMulLog
              (if (μ (C.parts q.1 ∩ B.parts q.2)).toReal = 0 then 0
                else (μ (A.parts i ∩ (C.parts q.1 ∩ B.parts q.2))).toReal /
                  (μ (C.parts q.1 ∩ B.parts q.2)).toReal))
      (fun _ => rfl)).trans (Fintype.sum_prod_type _)
  rw [hreindex]
  refine Finset.sum_le_sum fun k _ => ?_
  set qC : ℝ := (μ (C.parts k)).toReal
  by_cases hqC : qC = 0
  · have hzero : ∀ j : Fin B.n, (μ (C.parts k ∩ B.parts j)).toReal = 0 := by
      intro j
      have hle : (μ (C.parts k ∩ B.parts j)).toReal ≤ qC :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_left)
      linarith [ENNReal.toReal_nonneg (a := μ (C.parts k ∩ B.parts j))]
    simp [hqC, hzero]
  · have hqC_pos : 0 < qC := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqC)
    simp only [hqC, ↓reduceIte]
    let w : Fin B.n → ℝ := fun j => (μ (C.parts k ∩ B.parts j)).toReal / qC
    have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin B.n)), 0 ≤ w j :=
      fun j _ => div_nonneg ENNReal.toReal_nonneg hqC_pos.le
    have hw_sum : ∑ j : Fin B.n, w j = 1 := by
      dsimp [w]
      rw [← Finset.sum_div, partition_measure_toReal_sum_inter μ B (C.meas k)]
      exact div_self hqC
    have hpull : ∑ j : Fin B.n,
        (μ (C.parts k ∩ B.parts j)).toReal *
          ∑ i : Fin A.n,
            Real.negMulLog (if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
              else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                (μ (C.parts k ∩ B.parts j)).toReal)
        = qC * ∑ i : Fin A.n, ∑ j : Fin B.n,
            w j * Real.negMulLog
              (if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
                else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                  (μ (C.parts k ∩ B.parts j)).toReal) := by
      have hcomm : (∑ i : Fin A.n, ∑ j : Fin B.n,
          w j * Real.negMulLog
            (if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
              else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                (μ (C.parts k ∩ B.parts j)).toReal)) =
        ∑ j : Fin B.n, ∑ i : Fin A.n,
          w j * Real.negMulLog
            (if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
              else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                (μ (C.parts k ∩ B.parts j)).toReal) := Finset.sum_comm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [w]
      rw [← mul_assoc, mul_div_cancel₀ _ hqC]
    rw [hpull]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hqC_pos.le
    let x : Fin B.n → ℝ := fun j =>
      if (μ (C.parts k ∩ B.parts j)).toReal = 0 then 0
      else (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
        (μ (C.parts k ∩ B.parts j)).toReal
    have hx_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin B.n)), 0 ≤ x j := by
      intro j _
      dsimp [x]
      split_ifs
      · norm_num
      · positivity
    have hwx_sum : ∑ j : Fin B.n, w j * x j = (μ (A.parts i ∩ C.parts k)).toReal / qC := by
      have hterm : ∀ j : Fin B.n,
          w j * x j = (μ ((A.parts i ∩ C.parts k) ∩ B.parts j)).toReal / qC := by
        intro j
        dsimp [w, x]
        split_ifs with hz
        · have hle : (μ ((A.parts i ∩ C.parts k) ∩ B.parts j)).toReal ≤
              (μ (C.parts k ∩ B.parts j)).toReal := by
            rw [Set.inter_assoc]
            exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
          have h0 : (μ ((A.parts i ∩ C.parts k) ∩ B.parts j)).toReal = 0 :=
            le_antisymm (hle.trans (le_of_eq hz)) ENNReal.toReal_nonneg
          simp [hz, h0]
        · rw [Set.inter_assoc]
          have h1 : ((μ (C.parts k ∩ B.parts j)).toReal / qC) *
              ((μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal /
                (μ (C.parts k ∩ B.parts j)).toReal) =
              (μ (A.parts i ∩ (C.parts k ∩ B.parts j))).toReal / qC := by
            field_simp
          exact h1
      simp_rw [hterm, ← Finset.sum_div]
      rw [partition_measure_toReal_sum_inter μ B ((A.meas i).inter (C.meas k))]
    calc ∑ j : Fin B.n, w j * Real.negMulLog (x j)
        ≤ Real.negMulLog (∑ j : Fin B.n, w j * x j) :=
          negMulLog_weighted_sum_le Finset.univ w x hw_nonneg hw_sum hx_nonneg
      _ = Real.negMulLog ((μ (A.parts i ∩ C.parts k)).toReal / qC) := by rw [hwx_sum]

private lemma shannonEntropy_join_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A B : MeasPartition mΩ) :
    shannonEntropy μ (A.join B) ≤ shannonEntropy μ A + shannonEntropy μ B := by
  have htriv : RefinesAE μ B (MeasPartition.trivial mΩ) :=
    fun i => ⟨⟨0, Nat.zero_lt_one⟩, by simp [trivial_parts_eq]⟩
  have h1 := discCondEntropy_le_of_refinesAE_right μ A htriv
  unfold discCondEntropy at h1
  have hA_eq : shannonEntropy μ (A.join (MeasPartition.trivial mΩ)) = shannonEntropy μ A :=
    shannonEntropy_join_eq_left_of_refinesAE μ
      (fun i => ⟨⟨0, Nat.zero_lt_one⟩, by simp [trivial_parts_eq]⟩)
  rw [hA_eq, shannonEntropy_trivial] at h1
  linarith

private lemma refinesAE_joinAlongList_mem {G Ω : Type*} [AddCommGroup G] [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} (A : MPAction G Ω μ) (Q : MeasPartition mΩ) :
    ∀ (L : List G) {g : G}, g ∈ L →
      RefinesAE μ (joinAlongList A Q L) (Q.comap (A.mp g).measurable)
  | [], _, hg => by simp at hg
  | h :: hs, g, hg => by
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hmem
      · exact refinesAE_join_left μ (Q.comap (A.mp g).measurable) (joinAlongList A Q hs)
      · exact refinesAE_trans μ
          (refinesAE_join_right μ (Q.comap (A.mp h).measurable) (joinAlongList A Q hs))
          (refinesAE_joinAlongList_mem A Q hs hmem)

private lemma refinesAE_joinAlongList_subset {G Ω : Type*} [AddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} (A : MPAction G Ω μ) (Q : MeasPartition mΩ)
    (L₂ : List G) :
    ∀ (L₁ : List G), (∀ g ∈ L₁, g ∈ L₂) →
      RefinesAE μ (joinAlongList A Q L₂) (joinAlongList A Q L₁)
  | [], _ => fun i => ⟨⟨0, Nat.zero_lt_one⟩, by simp [joinAlongList, trivial_parts_eq]⟩
  | g :: gs, hsub =>
      refinesAE_to_join μ
        (refinesAE_joinAlongList_mem A Q L₂ (hsub g List.mem_cons_self))
        (refinesAE_joinAlongList_subset A Q L₂ gs (fun x hx => hsub x (List.mem_cons_of_mem g hx)))

private lemma shannonEntropy_joinAlongList_mono {G Ω : Type*} [AddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : MPAction G Ω μ) (Q : MeasPartition mΩ) {L₁ L₂ : List G}
    (hsub : ∀ g ∈ L₁, g ∈ L₂) :
    shannonEntropy μ (joinAlongList A Q L₁) ≤ shannonEntropy μ (joinAlongList A Q L₂) :=
  shannonEntropy_le_of_refinesAE μ (refinesAE_joinAlongList_subset A Q L₂ L₁ hsub)

private lemma shannonEntropy_joinAlongList_append_le {G Ω : Type*} [AddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : MPAction G Ω μ) (Q : MeasPartition mΩ) :
    ∀ (L₁ L₂ : List G),
      shannonEntropy μ (joinAlongList A Q (L₁ ++ L₂)) ≤
        shannonEntropy μ (joinAlongList A Q L₁) + shannonEntropy μ (joinAlongList A Q L₂)
  | [], L₂ => by
      simp only [List.nil_append, joinAlongList, shannonEntropy_trivial, zero_add, le_rfl]
  | g :: gs, L₂ => by
      simp only [List.cons_append, joinAlongList]
      have href : RefinesAE μ
          (((Q.comap (A.mp g).measurable).join (joinAlongList A Q gs)).join
            (joinAlongList A Q L₂))
          ((Q.comap (A.mp g).measurable).join (joinAlongList A Q (gs ++ L₂))) := by
        refine refinesAE_to_join μ
          (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_left μ _ _)) ?_
        have hall : ∀ L : List G,
            (∀ h ∈ L, RefinesAE μ
              (((Q.comap (A.mp g).measurable).join (joinAlongList A Q gs)).join
                (joinAlongList A Q L₂))
              (Q.comap (A.mp h).measurable)) →
            RefinesAE μ
              (((Q.comap (A.mp g).measurable).join (joinAlongList A Q gs)).join
                (joinAlongList A Q L₂))
              (joinAlongList A Q L) := by
          intro L
          induction L with
          | nil =>
              intro _
              exact fun i => ⟨⟨0, Nat.zero_lt_one⟩, by simp [joinAlongList, trivial_parts_eq]⟩
          | cons h hs ih =>
              intro hh
              exact refinesAE_to_join μ (hh h List.mem_cons_self)
                (ih fun x hx => hh x (List.mem_cons_of_mem h hx))
        apply hall (gs ++ L₂)
        intro h hh
        rcases List.mem_append.mp hh with hgs | hL₂
        · exact refinesAE_trans μ
            (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_right μ _ _))
            (refinesAE_joinAlongList_mem A Q gs hgs)
        · exact refinesAE_trans μ (refinesAE_join_right μ _ _)
            (refinesAE_joinAlongList_mem A Q L₂ hL₂)
      exact (shannonEntropy_le_of_refinesAE μ href).trans (shannonEntropy_join_le μ _ _)

private lemma shannonEntropy_joinAlongList_shift {G Ω : Type*} [AddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : MPAction G Ω μ) (Q : MeasPartition mΩ) (v : G) :
    ∀ (L : List G),
      shannonEntropy μ (joinAlongList A Q (L.map (fun g => g + v))) =
        shannonEntropy μ (joinAlongList A Q L)
  | [] => rfl
  | g :: gs => by
      have hact_comm : ∀ (x y : G) (ω : Ω), A.act x (A.act y ω) = A.act y (A.act x ω) := by
        intro x y ω
        rw [← A.act_add, add_comm, A.act_add]
      have hcomap_eq : ∀ M : List G,
          shannonEntropy μ (joinAlongList A Q (M.map (fun x => x + v))) =
            shannonEntropy μ ((joinAlongList A Q M).comap (A.mp v).measurable) := by
        intro M
        apply shannonEntropy_eq_of_mutual_refinesAE μ
        · have hind : ∀ N : List G, (∀ x ∈ N, x + v ∈ M.map (fun y => y + v)) →
              RefinesAE μ (joinAlongList A Q (M.map (fun y => y + v)))
                ((joinAlongList A Q N).comap (A.mp v).measurable) := by
            intro N
            induction N with
            | nil =>
                intro _ i
                refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
                have huniv : ((joinAlongList A Q []).comap (A.mp v).measurable).parts
                    ⟨0, Nat.zero_lt_one⟩ = Set.univ := rfl
                rw [huniv, Set.diff_univ, measure_empty]
            | cons x xs ih =>
                intro hmem
                have h1 : RefinesAE μ (joinAlongList A Q (M.map (fun y => y + v)))
                    (Q.comap (A.mp (x + v)).measurable) :=
                  refinesAE_joinAlongList_mem A Q _ (hmem x List.mem_cons_self)
                have h2 := ih (fun y hy => hmem y (List.mem_cons_of_mem x hy))
                intro i
                rcases h1 i with ⟨j1, hj1⟩
                rcases h2 i with ⟨j2, hj2⟩
                let j1' : Fin (Q.comap (A.mp x).measurable).n := j1
                let j2' : Fin (joinAlongList A Q xs).n := j2
                let p_join : Fin ((Q.comap (A.mp x).measurable).join (joinAlongList A Q xs)).n :=
                  finProdFinEquiv (j1', j2')
                let p_idx : Fin (((Q.comap (A.mp x).measurable).join (joinAlongList A Q xs)).comap
                    (A.mp v).measurable).n := p_join
                refine ⟨p_idx, ?_⟩
                have hp_eq : (((Q.comap (A.mp x).measurable).join (joinAlongList A Q xs)).comap
                    (A.mp v).measurable).parts p_idx =
                    ((Q.comap (A.mp (x + v)).measurable).parts j1) ∩
                    (((joinAlongList A Q xs).comap (A.mp v).measurable).parts j2) := by
                  change (A.act v) ⁻¹'
                      (((Q.comap (A.mp x).measurable).join (joinAlongList A Q xs)).parts p_join) = _
                  rw [join_parts_eq]
                  have hsymm : finProdFinEquiv.symm p_join = (j1', j2') :=
                    Equiv.symm_apply_apply finProdFinEquiv (j1', j2')
                  rw [hsymm]
                  ext ω
                  change A.act x (A.act v ω) ∈ Q.parts j1 ∧
                      A.act v ω ∈ (joinAlongList A Q xs).parts j2 ↔
                    A.act (x + v) ω ∈ Q.parts j1 ∧
                      A.act v ω ∈ (joinAlongList A Q xs).parts j2
                  rw [A.act_add]
                have hsub : (joinAlongList A Q (M.map (fun y => y + v))).parts i \
                    (((Q.comap (A.mp x).measurable).join (joinAlongList A Q xs)).comap
                      (A.mp v).measurable).parts p_idx
                    ⊆ ((joinAlongList A Q (M.map (fun y => y + v))).parts i \
                        (Q.comap (A.mp (x + v)).measurable).parts j1) ∪
                      ((joinAlongList A Q (M.map (fun y => y + v))).parts i \
                        ((joinAlongList A Q xs).comap (A.mp v).measurable).parts j2) := by
                  rw [hp_eq]
                  intro ω hω
                  simp only [Set.mem_sdiff, Set.mem_inter_iff] at hω
                  by_cases h1ω : ω ∈ (Q.comap (A.mp (x + v)).measurable).parts j1
                  · exact Or.inr ⟨hω.1, fun h2ω => hω.2 ⟨h1ω, h2ω⟩⟩
                  · exact Or.inl ⟨hω.1, h1ω⟩
                refine le_antisymm
                  ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
                simp [hj1, hj2]
          exact hind M (fun x hx => List.mem_map_of_mem hx)
        · have hmem_comap : ∀ (N : List G) {x : G}, x ∈ N →
              RefinesAE μ ((joinAlongList A Q N).comap (A.mp v).measurable)
                (Q.comap (A.mp (x + v)).measurable) := by
            intro N
            induction N with
            | nil => intro _ hx; simp at hx
            | cons y ys ih =>
                intro x hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hys
                · intro p
                  let p' : Fin ((Q.comap (A.mp x).measurable).n * (joinAlongList A Q ys).n) := p
                  refine ⟨(finProdFinEquiv.symm p').1, ?_⟩
                  have hemp : ((joinAlongList A Q (x :: ys)).comap
                      (A.mp v).measurable).parts p \
                      (Q.comap (A.mp (x + v)).measurable).parts (finProdFinEquiv.symm p').1 = ∅ := by
                    ext ω
                    change (A.act x (A.act v ω) ∈ Q.parts (finProdFinEquiv.symm p').1 ∧
                        A.act v ω ∈ (joinAlongList A Q ys).parts (finProdFinEquiv.symm p').2) ∧
                        A.act (x + v) ω ∉ Q.parts (finProdFinEquiv.symm p').1 ↔ False
                    rw [A.act_add]
                    tauto
                  rw [hemp, measure_empty]
                · intro p
                  let p' : Fin ((Q.comap (A.mp y).measurable).n * (joinAlongList A Q ys).n) := p
                  rcases ih hys (finProdFinEquiv.symm p').2 with ⟨j, hj⟩
                  refine ⟨j, ?_⟩
                  have hsub : ((joinAlongList A Q (y :: ys)).comap
                      (A.mp v).measurable).parts p \
                      (Q.comap (A.mp (x + v)).measurable).parts j ⊆
                      ((joinAlongList A Q ys).comap (A.mp v).measurable).parts
                        (finProdFinEquiv.symm p').2 \
                      (Q.comap (A.mp (x + v)).measurable).parts j := by
                    intro ω hω
                    have hmem1 : A.act y (A.act v ω) ∈ Q.parts (finProdFinEquiv.symm p').1 ∧
                        A.act v ω ∈ (joinAlongList A Q ys).parts (finProdFinEquiv.symm p').2 :=
                      hω.1
                    exact ⟨hmem1.2, hω.2⟩
                  exact measure_mono_null hsub hj
          have hind2 : ∀ N : List G, (∀ z ∈ N, ∃ x ∈ M, z = x + v) →
              RefinesAE μ ((joinAlongList A Q M).comap (A.mp v).measurable)
                (joinAlongList A Q N) := by
            intro N
            induction N with
            | nil =>
                intro _
                exact fun i => ⟨⟨0, Nat.zero_lt_one⟩, by simp [joinAlongList, trivial_parts_eq]⟩
            | cons z zs ih =>
                intro hz
                rcases hz z List.mem_cons_self with ⟨x, hxM, rfl⟩
                exact refinesAE_to_join μ (hmem_comap M hxM)
                  (ih fun w hw => hz w (List.mem_cons_of_mem _ hw))
          exact hind2 (M.map (fun x => x + v)) (fun z hz => by
            rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
            exact ⟨x, hx, rfl⟩)
      rw [hcomap_eq (g :: gs), shannonEntropy_comap μ _ (A.mp v)]

private lemma discCondEntropy_joinAlongList_le {G Ω : Type*} [AddCommGroup G]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : MPAction G Ω μ) (P R : MeasPartition mΩ) :
    ∀ (L : List G),
      discCondEntropy μ (joinAlongList A P L) (joinAlongList A R L) ≤
        (L.length : ℝ) * discCondEntropy μ P R
  | [] => by
      simp only [List.length_nil, Nat.cast_zero, zero_mul, joinAlongList]
      unfold discCondEntropy
      rw [shannonEntropy_join_eq_left_of_refinesAE μ
        (fun _ => ⟨⟨0, Nat.zero_lt_one⟩, by simp [trivial_parts_eq]⟩), sub_self]
  | g :: gs => by
      -- Use identity `H((P_g ∨ P_gs) | (R_g ∨ R_gs)) = H(P_g | R_g ∨ R_gs) + H(P_gs | P_g ∨ R_g ∨ R_gs)`
      -- `≤ H(P_g | R_g) + H(P_gs | R_gs)`!
      let Pg := P.comap (A.mp g).measurable
      let Rg := R.comap (A.mp g).measurable
      let Pgs := joinAlongList A P gs
      let Rgs := joinAlongList A R gs
      change shannonEntropy μ ((Pg.join Pgs).join (Rg.join Rgs)) - shannonEntropy μ (Rg.join Rgs) ≤
        ((gs.length + 1 : ℕ) : ℝ) * discCondEntropy μ P R
      have hjoin_eq : shannonEntropy μ ((Pg.join Pgs).join (Rg.join Rgs)) =
          shannonEntropy μ (Pgs.join (Pg.join (Rg.join Rgs))) := by
        apply shannonEntropy_eq_of_mutual_refinesAE μ
        · exact refinesAE_to_join μ
            (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_right μ _ _))
            (refinesAE_to_join μ
              (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_left μ _ _))
              (refinesAE_join_right μ _ _))
        · exact refinesAE_to_join μ
            (refinesAE_to_join μ
              (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_left μ _ _))
              (refinesAE_join_left μ _ _))
            (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_right μ _ _))
      have hchain : shannonEntropy μ ((Pg.join Pgs).join (Rg.join Rgs)) -
            shannonEntropy μ (Rg.join Rgs) =
          discCondEntropy μ Pg (Rg.join Rgs) +
            discCondEntropy μ Pgs (Pg.join (Rg.join Rgs)) := by
        unfold discCondEntropy
        rw [hjoin_eq]
        ring
      have h1 : discCondEntropy μ Pg (Rg.join Rgs) ≤ discCondEntropy μ Pg Rg :=
        discCondEntropy_le_of_refinesAE_right μ Pg (refinesAE_join_left μ Rg Rgs)
      have h2 : discCondEntropy μ Pgs (Pg.join (Rg.join Rgs)) ≤ discCondEntropy μ Pgs Rgs :=
        discCondEntropy_le_of_refinesAE_right μ Pgs
          (refinesAE_trans μ (refinesAE_join_right μ Pg (Rg.join Rgs))
            (refinesAE_join_right μ Rg Rgs))
      have hPgRg : discCondEntropy μ Pg Rg = discCondEntropy μ P R := by
        unfold discCondEntropy
        have hjoin_comap : shannonEntropy μ (Pg.join Rg) =
            shannonEntropy μ ((P.join R).comap (A.mp g).measurable) := by
          unfold shannonEntropy
          exact Fintype.sum_equiv (Equiv.refl (Fin (P.n * R.n)))
            (fun p : Fin (Pg.join Rg).n => Real.negMulLog (μ ((Pg.join Rg).parts p)).toReal)
            (fun p : Fin ((P.join R).comap (A.mp g).measurable).n =>
              Real.negMulLog (μ (((P.join R).comap (A.mp g).measurable).parts p)).toReal)
            (fun _ => rfl)
        rw [hjoin_comap, shannonEntropy_comap μ _ (A.mp g), shannonEntropy_comap μ R (A.mp g)]
      have hih := discCondEntropy_joinAlongList_le A P R gs
      push_cast
      linarith

/-- Two-atom partition `{E, Eᶜ}` associated to a measurable set `E`. -/
private def twoPartOfSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (E : Set Ω) (hE : MeasurableSet[mΩ] E) : MeasPartition mΩ where
  n := 2
  parts i := if i.1 = 0 then E else Eᶜ
  meas i := by
    by_cases h : i.1 = 0
    · simp [h, hE]
    · simp [h, hE.compl]
  disj i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
    · exact Set.disjoint_left.mpr fun _ h1 h2 => h1 h2
    · exact absurd rfl hij
  cover := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ E
    · exact ⟨⟨0, by decide⟩, by simp [hx]⟩
    · exact ⟨⟨1, by decide⟩, by simp [hx]⟩

private lemma majority_approx_symmDiff_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q P : MeasPartition mΩ) (i₀ : Fin Q.n) :
    ∃ D : Set Ω, MeasurableSet[P.sigma] D ∧
      Real.log 2 * (μ (symmDiff (Q.parts i₀) D)).toReal ≤ discCondEntropy μ Q P := by
  let E : Set Ω := Q.parts i₀
  have hE : MeasurableSet[mΩ] E := Q.meas i₀
  let S : Finset (Fin P.n) :=
    Finset.univ.filter (fun j => (1 / 2 : ℝ) * (μ (P.parts j)).toReal ≤ (μ (E ∩ P.parts j)).toReal)
  let D : Set Ω := ⋃ j ∈ S, P.parts j
  have hD_sigma : MeasurableSet[P.sigma] D := by
    refine MeasurableSet.biUnion (Finset.countable_toSet S) fun j _ => ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
  have hD_mΩ : MeasurableSet[mΩ] D := by
    have hle : P.sigma ≤ mΩ := MeasurableSpace.generateFrom_le (by rintro _ ⟨j, rfl⟩; exact P.meas j)
    exact hle D hD_sigma
  refine ⟨D, hD_sigma, ?_⟩
  let Epart : MeasPartition mΩ := twoPartOfSet E hE
  have href_QE : RefinesAE μ Q Epart := by
    intro i
    by_cases hi : i = i₀
    · refine ⟨⟨0, Nat.zero_lt_two⟩, ?_⟩
      subst hi
      have hemp : Q.parts i \ Epart.parts ⟨0, Nat.zero_lt_two⟩ = ∅ := by
        ext x; simp [Epart, twoPartOfSet, E]
      rw [hemp, measure_empty]
    · refine ⟨⟨1, Nat.one_lt_two⟩, ?_⟩
      have hemp : Q.parts i \ Epart.parts ⟨1, Nat.one_lt_two⟩ = ∅ := by
        ext x
        simp only [Epart, twoPartOfSet, E, one_ne_zero, ↓reduceIte, Set.mem_sdiff,
          Set.mem_compl_iff, not_not, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxi hxi₀
        exact Set.disjoint_left.mp (Q.disj hi) hxi hxi₀
      rw [hemp, measure_empty]
  have hcond_le : discCondEntropy μ Epart P ≤ discCondEntropy μ Q P := by
    unfold discCondEntropy
    have hle : shannonEntropy μ (Epart.join P) ≤ shannonEntropy μ (Q.join P) :=
      shannonEntropy_le_of_refinesAE μ
        (refinesAE_to_join μ (refinesAE_trans μ (refinesAE_join_left μ Q P) href_QE)
          (refinesAE_join_right μ Q P))
    linarith
  refine le_trans ?_ hcond_le
  rw [discCondEntropy_eq_weighted μ Epart P,
    ← partition_measure_toReal_sum_inter μ P (hE.symmDiff hD_mΩ), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  set q : ℝ := (μ (P.parts j)).toReal
  by_cases hq : q = 0
  · have hle : (μ (symmDiff E D ∩ P.parts j)).toReal ≤ q :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
    have h0 : (μ (symmDiff E D ∩ P.parts j)).toReal = 0 :=
      le_antisymm (hle.trans (le_of_eq hq)) ENNReal.toReal_nonneg
    simp [hq, h0]
  · have hq_pos : 0 < q := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
    simp only [hq, ↓reduceIte]
    have hsum2 : ∑ k : Fin Epart.n,
        Real.negMulLog ((μ (Epart.parts k ∩ P.parts j)).toReal / q) =
        Real.negMulLog ((μ (E ∩ P.parts j)).toReal / q) +
          Real.negMulLog ((μ (Eᶜ ∩ P.parts j)).toReal / q) := by
      change ∑ k : Fin 2, Real.negMulLog ((μ (Epart.parts k ∩ P.parts j)).toReal / q) = _
      rw [Fin.sum_univ_two]
      rfl
    rw [hsum2]
    set p : ℝ := (μ (E ∩ P.parts j)).toReal / q
    have hp0 : 0 ≤ p := div_nonneg ENNReal.toReal_nonneg hq_pos.le
    have hp1 : p ≤ 1 := (div_le_one hq_pos).mpr
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right))
    have hcompl_eq : (μ (Eᶜ ∩ P.parts j)).toReal / q = 1 - p := by
      have htot := partition_measure_toReal_sum_inter μ Epart (P.meas j)
      change ∑ k : Fin 2, (μ (P.parts j ∩ Epart.parts k)).toReal = q at htot
      rw [Fin.sum_univ_two] at htot
      have hp0_eq : Epart.parts ⟨0, Nat.zero_lt_two⟩ = E := rfl
      have hp1_eq : Epart.parts ⟨1, Nat.one_lt_two⟩ = Eᶜ := rfl
      change (μ (P.parts j ∩ Epart.parts ⟨0, Nat.zero_lt_two⟩)).toReal +
        (μ (P.parts j ∩ Epart.parts ⟨1, Nat.one_lt_two⟩)).toReal = q at htot
      rw [hp0_eq, hp1_eq, Set.inter_comm (P.parts j) E, Set.inter_comm (P.parts j) Eᶜ] at htot
      dsimp [p]
      field_simp
      linarith
    rw [hcompl_eq]
    have hbin_ent : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → Real.log 2 * u ≤ Real.negMulLog u := by
      intro u hu0 hu_half
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · simp
      · unfold Real.negMulLog
        have hinv : (2 : ℝ) ≤ u⁻¹ := by
          rw [le_inv_comm₀ (by norm_num) hu_pos]
          linarith
        have hlog : Real.log 2 ≤ Real.log (u⁻¹) := Real.log_le_log two_pos hinv
        rw [Real.log_inv] at hlog
        nlinarith
    by_cases hjS : j ∈ S
    · have hp_ge : 1 / 2 ≤ p := by
        have hm := (Finset.mem_filter.mp hjS).2
        dsimp [p]
        rwa [le_div_iff₀ hq_pos]
      have hPJ_sub_D : P.parts j ⊆ D := fun x hx => Set.mem_biUnion hjS hx
      have hsymm_eq : symmDiff E D ∩ P.parts j = Eᶜ ∩ P.parts j := by
        ext x
        simp only [symmDiff, Set.sdiff_eq, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        constructor
        · rintro ⟨(⟨hxE, hxD⟩ | ⟨hxD, hxE⟩), hxP⟩
          · exact absurd (hPJ_sub_D hxP) hxD
          · exact ⟨hxE, hxP⟩
        · rintro ⟨hxE, hxP⟩
          exact ⟨Or.inr ⟨hPJ_sub_D hxP, hxE⟩, hxP⟩
      rw [hsymm_eq]
      have h1p_le : 1 - p ≤ 1 / 2 := by linarith
      have h1p_ge : 0 ≤ 1 - p := by linarith
      have h1 := hbin_ent (1 - p) h1p_ge h1p_le
      have h2 : 0 ≤ Real.negMulLog p := Real.negMulLog_nonneg hp0 hp1
      have hrew : (μ (Eᶜ ∩ P.parts j)).toReal = q * (1 - p) := by
        rw [← hcompl_eq, mul_div_cancel₀ _ hq]
      rw [hrew]
      nlinarith
    · have hp_le : p ≤ 1 / 2 := by
        have hm : ¬ ((1 / 2 : ℝ) * q ≤ (μ (E ∩ P.parts j)).toReal) := by
          intro hle; exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
        dsimp [p]
        rw [div_le_iff₀ hq_pos]
        linarith
      have hPJ_disj_D : Disjoint D (P.parts j) := by
        rw [Set.disjoint_left]
        intro x hxD hxP
        rcases Set.mem_iUnion₂.mp hxD with ⟨k, hkS, hxPk⟩
        have hne : k ≠ j := fun h => hjS (h ▸ hkS)
        exact Set.disjoint_left.mp (P.disj hne) hxPk hxP
      have hsymm_eq : symmDiff E D ∩ P.parts j = E ∩ P.parts j := by
        ext x
        simp only [symmDiff, Set.sup_eq_union, Set.sdiff_eq]
        constructor
        · rintro ⟨(⟨hxE, _⟩ | ⟨hxD, _⟩), hxP⟩
          · exact ⟨hxE, hxP⟩
          · exact absurd hxP (Set.disjoint_left.mp hPJ_disj_D hxD)
        · rintro ⟨hxE, hxP⟩
          exact ⟨Or.inl ⟨hxE, fun hxD => Set.disjoint_left.mp hPJ_disj_D hxD hxP⟩, hxP⟩
      rw [hsymm_eq]
      have h1 := hbin_ent p hp0 hp_le
      have h2 : 0 ≤ Real.negMulLog (1 - p) :=
        Real.negMulLog_nonneg (by linarith) (by linarith)
      have hrew : (μ (E ∩ P.parts j)).toReal = q * p := by
        dsimp [p]; exact (mul_div_cancel₀ _ hq).symm
      rw [hrew]
      nlinarith

/-! ### `r = 1` full half-space tail from `dynEntropyZr T Q = 0` -/

/-- Sets agreeing `μ`-a.e. with an `m₂`-measurable set form a `σ`-algebra! -/
@[instance_reducible]
private def aeApproxMeasurableSpace {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m₂ : MeasurableSpace Ω) :
    MeasurableSpace Ω where
  MeasurableSet' s := ∃ t : Set Ω, MeasurableSet[m₂] t ∧ μ (symmDiff s t) = 0
  measurableSet_empty := ⟨∅, by letI := m₂; exact MeasurableSet.empty, by simp⟩
  measurableSet_compl := by
    rintro s ⟨t, ht, hst⟩
    refine ⟨tᶜ, (by let _ := m₂; exact ht.compl), ?_⟩
    have hcc : symmDiff sᶜ tᶜ = symmDiff s t := by
      ext x
      simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rwa [hcc]
  measurableSet_iUnion := by
    intro f hf
    choose t ht hft using hf
    refine ⟨⋃ n : ℕ, t n, (by letI := m₂; exact MeasurableSet.iUnion ht), ?_⟩
    have hsub : symmDiff (⋃ n : ℕ, f n) (⋃ n : ℕ, t n) ⊆ ⋃ n : ℕ, symmDiff (f n) (t n) := by
      intro x hx
      simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_compl_iff, not_exists] at hx ⊢
      rcases hx with ⟨⟨n, hfn⟩, hnot_t⟩ | ⟨⟨n, htn⟩, hnot_f⟩
      · exact ⟨n, Or.inl ⟨hfn, hnot_t n⟩⟩
      · exact ⟨n, Or.inr ⟨htn, hnot_f n⟩⟩
    refine le_antisymm ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)) zero_le
    simp [hft]

private def negPrefixVec (d : Fin 1 → ℤ) : ℕ → List (Fin 1 → ℤ)
  | 0 => []
  | m + 1 => (0 : Fin 1 → ℤ) :: (negPrefixVec d m).map (fun g => g + (-1 : ℤ) • d)

private lemma symmDiff_trans_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B C : Set Ω} (hAB : μ (symmDiff A B) = 0) (hBC : μ (symmDiff B C) = 0) :
    μ (symmDiff A C) = 0 := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := symmDiff_triangle A B C
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
  simp [hAB, hBC]

private lemma r1_full_halfSpaceTail_of_tendsto_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ZrAction 1 Ω μ) (Q : MeasPartition mΩ)
    (htend : Tendsto (fun N : ℕ =>
      ((folnerBoxZr 1 N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList T Q (folnerBoxZr 1 N).toList)) atTop (𝓝 0))
    (φ : (Fin 1 → ℤ) →+ ℤ) (hφ : φ ≠ 0) :
    ∀ s : Set Ω,
      MeasurableSet[⨆ v : Fin 1 → ℤ, Q.sigma.comap (T.act v)] s →
      ∃ t : Set Ω, MeasurableSet[halfSpaceTail T φ Q] t ∧ μ (symmDiff s t) = 0 := by
  let e1 : Fin 1 → ℤ := fun _ => 1
  have hv_eq : ∀ v : Fin 1 → ℤ, v = (v 0) • e1 := by
    intro v; ext c; fin_cases c; simp [e1]
  set a : ℤ := φ e1
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hφ
    apply AddMonoidHom.ext
    intro v
    rw [hv_eq v, map_zsmul]
    change v 0 * a = 0
    rw [ha0, mul_zero]
  let σ₀ : ℤ := if 0 < a then 1 else -1
  have hσ₀_sq : σ₀ * σ₀ = 1 := by
    dsimp [σ₀]; split_ifs <;> norm_num
  have ha_abs : a = (a.natAbs : ℤ) * σ₀ := by
    dsimp [σ₀]
    split_ifs with hpos
    · rw [mul_one, Int.natAbs_of_nonneg hpos.le]
    · have hneg : a < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha_ne
      have h1 : (a.natAbs : ℤ) = -a := by omega
      rw [h1]; ring
  let d : Fin 1 → ℤ := σ₀ • e1
  -- Filtration `G_k = ⨆_{u ≤ k} Q.sigma.comap (T.act (u • d))`
  let Gf : ℤ → MeasurableSpace Ω := fun k =>
    ⨆ (u : ℤ) (_ : u ≤ k), Q.sigma.comap (T.act (u • d))
  have hGf_mono : Monotone Gf := by
    intro k₁ k₂ hk
    exact iSup_mono fun u => iSup_mono' fun hu => ⟨hu.trans hk, le_rfl⟩
  have hGf_le_mΩ : ∀ k : ℤ, Gf k ≤ mΩ := by
    intro k
    refine iSup₂_le fun u _ => ?_
    rintro _ ⟨B, hB, rfl⟩
    have hQ_le : Q.sigma ≤ mΩ :=
      MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact Q.meas i)
    exact (T.mp (u • d)).measurable (hQ_le B hB)
  -- Relate `halfSpaceTail T φ Q` to `⨅ k : ℤ, Gf k`
  have hφ_ud : ∀ u : ℤ, φ (u • d) = (a.natAbs : ℤ) * u := by
    intro u
    have h1 : φ (u • d) = u * (σ₀ * a) := by
      dsimp [d, a]
      rw [map_zsmul, map_zsmul, Int.zsmul_eq_mul, Int.zsmul_eq_mul]
    conv_lhs => rw [h1, ha_abs]
    linear_combination (a.natAbs : ℤ) * u * hσ₀_sq
  have htail_le : (⨅ k : ℤ, Gf k) ≤ halfSpaceTail T φ Q := by
    unfold halfSpaceTail halfSpaceSigma
    refine le_iInf fun m => ?_
    let k : ℤ := -((m.natAbs + 1 : ℕ) : ℤ)
    refine (iInf_le Gf k).trans ?_
    refine iSup₂_le fun u hu => ?_
    have hφ_le : φ (u • d) ≤ m := by
      rw [hφ_ud u]
      have ha_ge : (1 : ℤ) ≤ (a.natAbs : ℤ) := by
        have : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
        omega
      have hk_neg : k ≤ 0 := by dsimp [k]; omega
      have h1 : (a.natAbs : ℤ) * u ≤ (a.natAbs : ℤ) * k :=
        Int.mul_le_mul_of_nonneg_left hu (by omega)
      have h2 : (a.natAbs : ℤ) * k ≤ 1 * k := by nlinarith
      have h3 : 1 * k ≤ m := by
        dsimp [k]; omega
      omega
    exact le_iSup₂_of_le (u • d) hφ_le le_rfl
  -- Step 1: Recursive list `negPrefix` giving `0, -d, -2d, ..., -(N-1)d`
  let negPrefix : ℕ → List (Fin 1 → ℤ) := negPrefixVec d
  let pastList : ℕ → List (Fin 1 → ℤ) :=
    fun N => (negPrefix N).map (fun g => g + (-1 : ℤ) • d)
  let pastPart : ℕ → MeasPartition mΩ :=
    fun N => joinAlongList T Q (pastList N)
  have hnegPrefix_mem : ∀ (m : ℕ) (g : Fin 1 → ℤ), g ∈ negPrefix m →
      ∃ j : ℕ, j < m ∧ g = (-(j : ℤ)) • d := by
    intro m
    induction m with
    | zero => intro g hg; simp [negPrefix, negPrefixVec] at hg
    | succ m ih =>
        intro g hg
        simp only [negPrefix, negPrefixVec, List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨h, hh, rfl⟩
        · exact ⟨0, Nat.succ_pos m, by simp⟩
        · rcases ih h hh with ⟨j, hjm, rfl⟩
          refine ⟨j + 1, Nat.succ_lt_succ hjm, ?_⟩
          rw [← add_zsmul]
          congr 1
          push_cast; ring
  have hnegPrefix_mono : ∀ m : ℕ, ∀ g ∈ negPrefix m, g ∈ negPrefix (m + 1) := by
    intro m
    induction m with
    | zero => intro g hg; simp [negPrefix, negPrefixVec] at hg
    | succ m ih =>
        intro g hg
        have hstep1 : negPrefix (m + 1) =
            (0 : Fin 1 → ℤ) :: (negPrefix m).map (fun g => g + (-1 : ℤ) • d) := rfl
        have hstep2 : negPrefix (m + 2) =
            (0 : Fin 1 → ℤ) :: (negPrefix (m + 1)).map (fun g => g + (-1 : ℤ) • d) := rfl
        rw [hstep1] at hg
        rw [hstep2]
        simp only [List.mem_cons, List.mem_map] at hg ⊢
        rcases hg with rfl | ⟨h, hh, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, ih h hh, rfl⟩
  have hnegPrefix_sub : ∀ {m N : ℕ}, m ≤ N → ∀ g ∈ negPrefix m, g ∈ negPrefix N := by
    intro m N hmN
    induction hmN with
    | refl => exact fun _ hg => hg
    | @step l _ ih => exact fun g hg => hnegPrefix_mono l g (ih g hg)
  have hpastPart_refines : ∀ {m N : ℕ}, m ≤ N → RefinesAE μ (pastPart N) (pastPart m) := by
    intro m N hmN
    apply refinesAE_joinAlongList_subset T Q
    intro g hg
    rcases List.mem_map.mp hg with ⟨h, hh, rfl⟩
    exact List.mem_map_of_mem (hnegPrefix_sub hmN h hh)
  have hQ0_eq : Q.comap (T.mp 0).measurable = Q := by
    cases Q with
    | mk n parts meas disj cover =>
      dsimp [MeasPartition.comap]
      congr
      funext i
      ext ω
      simp [T.act_zero]
  have hent_step : ∀ m : ℕ,
      shannonEntropy μ (joinAlongList T Q (negPrefix (m + 1))) -
        shannonEntropy μ (joinAlongList T Q (negPrefix m)) =
      discCondEntropy μ Q (pastPart m) := by
    intro m
    have hshift : shannonEntropy μ (pastPart m) =
        shannonEntropy μ (joinAlongList T Q (negPrefix m)) :=
      shannonEntropy_joinAlongList_shift T Q ((-1 : ℤ) • d) (negPrefix m)
    have hcons : joinAlongList T Q (negPrefix (m + 1)) = Q.join (pastPart m) := by
      change (Q.comap (T.mp 0).measurable).join (pastPart m) = Q.join (pastPart m)
      rw [hQ0_eq]
    rw [hcons, ← hshift]
    rfl
  have hent_ge : ∀ N : ℕ,
      ((N + 1 : ℕ) : ℝ) * discCondEntropy μ Q (pastPart N) ≤
        shannonEntropy μ (joinAlongList T Q (negPrefix (N + 1))) := by
    intro N
    have htel : shannonEntropy μ (joinAlongList T Q (negPrefix (N + 1))) =
        ∑ m ∈ Finset.range (N + 1), discCondEntropy μ Q (pastPart m) := by
      induction N with
      | zero =>
          rw [Finset.sum_range_one, ← hent_step 0]
          have h0 : shannonEntropy μ (joinAlongList T Q (negPrefix 0)) = 0 :=
            shannonEntropy_trivial μ
          linarith
      | succ k ih =>
          rw [Finset.sum_range_succ]
          have hst := hent_step (k + 1)
          linarith
    rw [htel]
    calc ((N + 1 : ℕ) : ℝ) * discCondEntropy μ Q (pastPart N)
        = ∑ _m ∈ Finset.range (N + 1), discCondEntropy μ Q (pastPart N) := by simp
      _ ≤ ∑ m ∈ Finset.range (N + 1), discCondEntropy μ Q (pastPart m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact discCondEntropy_le_of_refinesAE_right μ Q
            (hpastPart_refines (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  have hent_le_folner : ∀ N : ℕ,
      shannonEntropy μ (joinAlongList T Q (negPrefix (N + 1))) ≤
        shannonEntropy μ (joinAlongList T Q (folnerBoxZr 1 (N + 1)).toList) := by
    intro N
    by_cases hpos : 0 < a
    · have hd_eq : d = e1 := by simp [d, σ₀, hpos]
      rw [← shannonEntropy_joinAlongList_shift T Q ((N : ℤ) • e1) (negPrefix (N + 1))]
      apply shannonEntropy_joinAlongList_mono T Q
      intro g hg
      rcases List.mem_map.mp hg with ⟨h, hh, rfl⟩
      rcases hnegPrefix_mem (N + 1) h hh with ⟨j, hj, rfl⟩
      rw [Finset.mem_toList]
      unfold folnerBoxZr
      rw [Fintype.mem_piFinset]
      intro c
      fin_cases c
      simp only [Nat.zero_add, ↓reduceIte, Finset.mem_Ico]
      rw [hd_eq, ← add_zsmul]
      simp only [Pi.smul_apply, e1, smul_eq_mul, mul_one]
      omega
    · have hd_eq : d = (-1 : ℤ) • e1 := by simp [d, σ₀, hpos]
      apply shannonEntropy_joinAlongList_mono T Q
      intro g hg
      rcases hnegPrefix_mem (N + 1) g hg with ⟨j, hj, rfl⟩
      rw [Finset.mem_toList]
      unfold folnerBoxZr
      rw [Fintype.mem_piFinset]
      intro c
      fin_cases c
      simp only [Nat.zero_add, ↓reduceIte, Finset.mem_Ico]
      rw [hd_eq, smul_smul]
      simp only [Pi.smul_apply, e1, smul_eq_mul, mul_one]
      omega
  have hfolner_card : ∀ M : ℕ, (folnerBoxZr 1 M).card = M := by
    intro M
    unfold folnerBoxZr
    simp
  have hcond_tendsto : Tendsto (fun N : ℕ => discCondEntropy μ Q (pastPart N)) atTop (𝓝 0) := by
    have hshift_tend := htend.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun N => discCondEntropy_nonneg μ Q (pastPart N)) (fun N => ?_) hshift_tend
    dsimp only [Function.comp_def]
    rw [hfolner_card (N + 1)]
    have hposN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [le_inv_mul_iff₀ hposN]
    exact (hent_ge N).trans (hent_le_folner N)
  -- Step 2: Every atom of `Q` agrees `μ`-a.e. with a `Gf (-1)`-measurable set
  have hpast_le_Gf : ∀ N : ℕ, (pastPart N).sigma ≤ Gf (-1) := by
    intro N
    have hlist_le : ∀ L : List (Fin 1 → ℤ),
        (∀ g ∈ L, ∃ u : ℤ, u ≤ -1 ∧ g = u • d) →
        (joinAlongList T Q L).sigma ≤ Gf (-1) := by
      intro L
      induction L with
      | nil =>
          intro _
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨i, rfl⟩
          exact @MeasurableSet.univ Ω (Gf (-1))
      | cons g gs ih =>
          intro hL
          rcases hL g List.mem_cons_self with ⟨u, hu, rfl⟩
          have hgs := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
          refine MeasurableSpace.generateFrom_le ?_
          rintro _ ⟨p, rfl⟩
          dsimp [joinAlongList, MeasPartition.join]
          refine @MeasurableSet.inter Ω (Gf (-1)) _ _ ?_ ?_
          · have h1 : MeasurableSet[Q.sigma.comap (T.act (u • d))]
                ((Q.comap (T.mp (u • d)).measurable).parts (finProdFinEquiv.symm p).1) :=
              ⟨Q.parts _, MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩, rfl⟩
            exact le_iSup₂_of_le (f := fun (v : ℤ) (_ : v ≤ -1) => Q.sigma.comap (T.act (v • d)))
              u hu le_rfl _ h1
          · exact hgs _ (MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩)
    apply hlist_le (pastList N)
    intro g hg
    rcases List.mem_map.mp hg with ⟨h, hh, rfl⟩
    rcases hnegPrefix_mem N h hh with ⟨j, _, rfl⟩
    refine ⟨-((j + 1 : ℕ) : ℤ), by omega, ?_⟩
    rw [← add_zsmul]
    congr 1
    push_cast; ring
  have hQ_atom_in_Gf_neg1 : ∀ i : Fin Q.n,
      ∃ D : Set Ω, MeasurableSet[Gf (-1)] D ∧ μ (symmDiff (Q.parts i) D) = 0 := by
    intro i
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hex_N : ∀ m : ℕ, ∃ N : ℕ,
        discCondEntropy μ Q (pastPart N) < Real.log 2 * ((2 : ℝ) ^ m)⁻¹ := by
      intro m
      have hpos : 0 < Real.log 2 * ((2 : ℝ) ^ m)⁻¹ := by positivity
      rcases (Filter.eventually_atTop.mp (hcond_tendsto.eventually (gt_mem_nhds hpos))) with ⟨N, hN⟩
      exact ⟨N, hN N le_rfl⟩
    choose Nseq hNseq using hex_N
    have hex_D : ∀ m : ℕ, ∃ D : Set Ω,
        MeasurableSet[Gf (-1)] D ∧ μ (symmDiff (Q.parts i) D) ≤ ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) := by
      intro m
      rcases majority_approx_symmDiff_le μ Q (pastPart (Nseq m)) i with ⟨Dm, hDm_sig, hDm_le⟩
      refine ⟨Dm, hpast_le_Gf (Nseq m) Dm hDm_sig, ?_⟩
      have htoReal : (μ (symmDiff (Q.parts i) Dm)).toReal ≤ ((2 : ℝ) ^ m)⁻¹ := by
        have := hDm_le.trans (hNseq m).le
        exact le_of_mul_le_mul_left this hlog2_pos
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal htoReal
    choose Dseq hDseq_meas hDseq_le using hex_D
    let D : Set Ω := ⋂ M : ℕ, ⋃ k : ℕ, Dseq (M + k)
    have hD_meas : MeasurableSet[Gf (-1)] D := by
      let _ : MeasurableSpace Ω := Gf (-1)
      exact MeasurableSet.iInter fun M =>
        MeasurableSet.iUnion fun k => hDseq_meas (M + k)
    refine ⟨D, hD_meas, ?_⟩
    have hsum_ne_top : (∑' m : ℕ, μ (symmDiff (Q.parts i) (Dseq m))) ≠ ⊤ := by
      have hgeom : Summable (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) := by
        have hrw : (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) = fun m : ℕ => (1 / 2 : ℝ) ^ m := by
          funext m; rw [one_div, inv_pow]
        rw [hrw]
        exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have hbound_ne_top : (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹)) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hbound_ne_top (tsum_le_tsum hDseq_le)
    have hae := MeasureTheory.ae_eventually_notMem hsum_ne_top
    rw [ae_iff] at hae
    have hsub : symmDiff (Q.parts i) D ⊆
        {ω | ¬ ∀ᶠ m in atTop, ω ∉ symmDiff (Q.parts i) (Dseq m)} := by
      intro ω hω h_ev
      rw [Filter.eventually_atTop] at h_ev
      rcases h_ev with ⟨M₀, hM₀⟩
      have heq_m : ∀ m ≥ M₀, (ω ∈ Q.parts i ↔ ω ∈ Dseq m) := by
        intro m hm
        have hnot := hM₀ m hm
        simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff] at hnot
        tauto
      have hiff_D : ω ∈ D ↔ ω ∈ Q.parts i := by
        simp only [D, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro hall
          rcases hall M₀ with ⟨k, hDm⟩
          exact (heq_m (M₀ + k) (Nat.le_add_right M₀ k)).mpr hDm
        · intro hxQ M
          exact ⟨M₀, (heq_m (M + M₀) (Nat.le_add_left M₀ M)).mp hxQ⟩
      simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff] at hω
      tauto
    exact measure_mono_null hsub hae
  -- Step 3: For every `k : ℤ`, `Gf k ≤ aeApproxMeasurableSpace μ (Gf (k - 1))`
  have hGf_step : ∀ k : ℤ, Gf k ≤ aeApproxMeasurableSpace μ (Gf (k - 1)) := by
    intro k
    refine iSup₂_le fun u hu => ?_
    rcases lt_or_eq_of_le hu with hlt | hu_eq
    · have hu' : u ≤ k - 1 := by omega
      intro s hs
      exact ⟨s, le_iSup₂_of_le (f := fun (v : ℤ) (_ : v ≤ k - 1) => Q.sigma.comap (T.act (v • d)))
        u hu' le_rfl s hs, by simp⟩
    · subst hu_eq
      -- `u = k`: pull `Q.sigma` back by `T.act (u • d)`!
      have hcomap_Gf : (Gf (-1)).comap (T.act (u • d)) ≤ Gf (u - 1) := by
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun v => ?_
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun hv => ?_
        rw [MeasurableSpace.comap_comp]
        have hcomp : (T.act (v • d) ∘ T.act (u • d)) = T.act ((v + u) • d) := by
          funext ω
          rw [Function.comp_apply, ← T.act_add, ← add_zsmul]
        rw [hcomp]
        exact le_iSup₂_of_le (v + u) (by omega) le_rfl
      have hQ_le : Q.sigma ≤ aeApproxMeasurableSpace μ (Gf (-1)) := by
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨i, rfl⟩
        exact hQ_atom_in_Gf_neg1 i
      intro s hs
      rcases hs with ⟨B, hB, rfl⟩
      rcases hQ_le B hB with ⟨D, hD_meas, hBD_null⟩
      refine ⟨(T.act (u • d)) ⁻¹' D, hcomap_Gf _ ⟨D, hD_meas, rfl⟩, ?_⟩
      have hpre_symm : symmDiff ((T.act (u • d)) ⁻¹' B) ((T.act (u • d)) ⁻¹' D) =
          (T.act (u • d)) ⁻¹' (symmDiff B D) := rfl
      rw [hpre_symm]
      have hBD_mΩ : MeasurableSet[mΩ] (symmDiff B D) := by
        have hQ_mΩ : Q.sigma ≤ mΩ :=
          MeasurableSpace.generateFrom_le (by rintro _ ⟨i, rfl⟩; exact Q.meas i)
        exact (hQ_mΩ B hB).symmDiff (hGf_le_mΩ (-1) D hD_meas)
      rw [(T.mp (u • d)).measure_preimage hBD_mΩ.nullMeasurableSet]
      exact hBD_null
  -- Step 4: Every `Gf k` lies inside `aeApproxMeasurableSpace μ (halfSpaceTail T φ Q)`
  have hGf_to_tail : ∀ k : ℤ, Gf k ≤ aeApproxMeasurableSpace μ (halfSpaceTail T φ Q) := by
    intro k s hs
    have hex_seq : ∃ tseq : ℕ → Set Ω,
        (∀ n : ℕ, MeasurableSet[Gf (k - (n : ℤ))] (tseq n)) ∧
        (∀ n : ℕ, μ (symmDiff s (tseq n)) = 0) := by
      have hrec : ∀ n : ℕ, ∃ tn : Set Ω,
          MeasurableSet[Gf (k - (n : ℤ))] tn ∧ μ (symmDiff s tn) = 0 := by
        intro n
        induction n with
        | zero =>
            have h0 : Gf (k - ((0 : ℕ) : ℤ)) = Gf k := by simp
            exact ⟨s, h0 ▸ hs, by simp⟩
        | succ n ih =>
            rcases ih with ⟨tn, htn_meas, hstn⟩
            rcases hGf_step (k - (n : ℤ)) tn htn_meas with ⟨tn1, htn1_meas, htn1_null⟩
            have hsub_eq : k - (n : ℤ) - 1 = k - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hsub_eq] at htn1_meas
            exact ⟨tn1, htn1_meas, symmDiff_trans_null μ hstn htn1_null⟩
      choose tseq ht_meas ht_null using hrec
      exact ⟨tseq, ht_meas, ht_null⟩
    rcases hex_seq with ⟨tseq, ht_meas, ht_null⟩
    let t : Set Ω := ⋂ M : ℕ, ⋃ l : ℕ, tseq (M + l)
    have ht_in_all : MeasurableSet[⨅ j : ℤ, Gf j] t := by
      rw [MeasurableSpace.measurableSet_iInf]
      intro j
      let M₀ : ℕ := (k - j).toNat
      have hkM₀ : k - (M₀ : ℤ) ≤ j := by dsimp [M₀]; omega
      have ht_eq : t = ⋂ m : ℕ, ⋃ l : ℕ, tseq (M₀ + m + l) := by
        ext ω
        simp only [t, Set.mem_iInter, Set.mem_iUnion]
        constructor
        · intro h m; exact h (M₀ + m)
        · intro h M
          by_cases hM : M₀ ≤ M
          · rcases h (M - M₀) with ⟨l, htn⟩
            have heq : M₀ + (M - M₀) + l = M + l := by omega
            rw [heq] at htn
            exact ⟨l, htn⟩
          · rcases h 0 with ⟨l, htn⟩
            exact ⟨M₀ + l - M, by
              have heq : M + (M₀ + l - M) = M₀ + 0 + l := by omega
              rwa [heq]⟩
      rw [ht_eq]
      let _ : MeasurableSpace Ω := Gf j
      refine MeasurableSet.iInter fun m => ?_
      refine MeasurableSet.iUnion fun l => ?_
      have hkj : k - ((M₀ + m + l : ℕ) : ℤ) ≤ j := by omega
      exact hGf_mono hkj (tseq (M₀ + m + l)) (ht_meas (M₀ + m + l))
    have hst_null : μ (symmDiff s t) = 0 := by
      have hsub : symmDiff s t ⊆ ⋃ n : ℕ, symmDiff s (tseq n) := by
        intro ω hω
        simp only [t, symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, not_forall,
          not_exists] at hω ⊢
        rcases hω with ⟨hxs, M, hnot⟩ | ⟨hall, hnxs⟩
        · exact ⟨M, Or.inl ⟨hxs, by simpa using hnot 0⟩⟩
        · rcases hall 0 with ⟨l, htn⟩
          exact ⟨l, Or.inr ⟨by simpa using htn, hnxs⟩⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)) zero_le
      simp [ht_null]
    exact ⟨t, htail_le t ht_in_all, hst_null⟩
  -- Step 5: Conclude `(⨆ v : Fin 1 → ℤ, Q.sigma.comap (T.act v)) ≤ aeApproxMeasurableSpace ...`
  have hall_le : (⨆ v : Fin 1 → ℤ, Q.sigma.comap (T.act v)) ≤
      aeApproxMeasurableSpace μ (halfSpaceTail T φ Q) := by
    refine iSup_le fun v => ?_
    have hv_d : v = (σ₀ * v 0) • d := by
      rw [hv_eq v]
      ext c
      simp only [d, e1, Pi.smul_apply, smul_eq_mul, mul_one]
      linear_combination (v 0) * hσ₀_sq.symm
    rw [hv_d]
    exact (le_iSup₂_of_le (f := fun (u : ℤ) (_ : u ≤ σ₀ * v 0) => Q.sigma.comap (T.act (u • d)))
      (σ₀ * v 0) le_rfl le_rfl).trans (hGf_to_tail (σ₀ * v 0))
  exact fun s hs => hall_le s hs

/-! ## Matrix Hadamard inequality, Szegő prediction, and tensor covariance determinant limit -/

open scoped Matrix

private lemma cont_finset_sum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma my_integrable_finset_sum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a => ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α E μ
  | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma my_integral_finset_sum {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
      have hs_int : Integrable (fun a => ∑ j ∈ s, f j a) μ :=
        my_integrable_finset_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simp_rw [Finset.sum_insert hi]
      rw [integral_add hi_int hs_int, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma real_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have h1 : 1 ≤ f i := hf i (Finset.mem_insert_self i s)
      have h2 : 1 ≤ ∏ j ∈ s, f j := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
      have hgi : f i ≤ g i := hfg i (Finset.mem_insert_self i s)
      have hfs : 0 ≤ ∏ j ∈ s, f j :=
        Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have hih : ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
      exact mul_le_mul hgi hih hfs (hfi.trans hgi)

private lemma posDef_det_le_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    M.det ≤ ∏ i : ι, M i i := by
  have hdiag_pos : ∀ i : ι, 0 < M i i := fun i => hM.diag_pos
  let d : ι → ℝ := fun i => (Real.sqrt (M i i))⁻¹
  have hd_pos : ∀ i : ι, 0 < d i := fun i => inv_pos.mpr (Real.sqrt_pos.mpr (hdiag_pos i))
  let D : Matrix ι ι ℝ := Matrix.diagonal d
  let N : Matrix ι ι ℝ := D * M * D
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hD_inj : Function.Injective D.mulVec := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    simp only [D, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (hd_pos i).ne' hi
  have hN_posDef : N.PosDef := by
    have h1 : (Dᴴ * M * D).PosDef := hM.conjTranspose_mul_mul_same hD_inj
    rwa [hD_herm.eq] at h1
  have hN_diag : ∀ i : ι, N i i = 1 := by
    intro i
    dsimp [N, D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp [d]
    have hsq : Real.sqrt (M i i) * Real.sqrt (M i i) = M i i :=
      Real.mul_self_sqrt (hdiag_pos i).le
    have hs_ne : Real.sqrt (M i i) ≠ 0 := (Real.sqrt_pos.mpr (hdiag_pos i)).ne'
    field_simp
    linarith
  have hN_trace : N.trace = (Fintype.card ι : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, hN_diag, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hN_det_pos : 0 < N.det := by
    rw [hN_posDef.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ => hN_posDef.eigenvalues_pos i
  have hN_det_le_one : N.det ≤ 1 := by
    have hlog_le : Real.log N.det ≤ 0 := by
      rw [hN_posDef.isHermitian.det_eq_prod_eigenvalues]
      dsimp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [Real.log_prod (fun i _ => (hN_posDef.eigenvalues_pos i).ne')]
      calc ∑ i : ι, Real.log (hN_posDef.1.eigenvalues i)
          ≤ ∑ i : ι, (hN_posDef.1.eigenvalues i - 1) :=
            Finset.sum_le_sum fun i _ =>
              Real.log_le_sub_one_of_pos (hN_posDef.eigenvalues_pos i)
        _ = (∑ i : ι, hN_posDef.1.eigenvalues i) - (Fintype.card ι : ℝ) := by
            rw [Finset.sum_sub_distrib]; simp
        _ = N.trace - (Fintype.card ι : ℝ) := by
            have htr := hN_posDef.isHermitian.trace_eq_sum_eigenvalues
            dsimp only [RCLike.ofReal_real_eq_id, id_eq] at htr
            rw [← htr]
        _ = 0 := by rw [hN_trace, sub_self]
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hN_det_pos, Real.exp_zero] at hexp
  have hN_det_eq : N.det = M.det * (∏ i : ι, M i i)⁻¹ := by
    dsimp [N, D]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm _ M.det, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp [d]
    rw [← mul_inv, Real.mul_self_sqrt (hdiag_pos i).le]
  have hprod_pos : 0 < ∏ i : ι, M i i := Finset.prod_pos fun i _ => hdiag_pos i
  rw [hN_det_eq] at hN_det_le_one
  calc M.det = (M.det * (∏ i : ι, M i i)⁻¹) * (∏ i : ι, M i i) := by
        rw [mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
    _ ≤ 1 * (∏ i : ι, M i i) := mul_le_mul_of_nonneg_right hN_det_le_one hprod_pos.le
    _ = ∏ i : ι, M i i := one_mul _

/-! ### Szegő negative-frequency polynomial approximation for singular symmetric `ν` -/

private lemma integral_haarAddCircle_fourier (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) =
      if n = 0 then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := (1 : ℝ))) 0 n
  rw [ContinuousMap.inner_toLp] at horth
  have h0 : ∀ θ : AddCircle (1 : ℝ),
      (starRingEnd ℂ (AddCircle.fourier 0 θ)) * AddCircle.fourier n θ =
        AddCircle.fourier n θ := by
    intro θ
    simp
  -- Note `ContinuousMap.inner_toLp` on `ℂ` is `∫ θ, conj (fourier 0 θ) * fourier n θ`
  convert horth using 1
  · refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp [mul_comm]
  · by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg (Ne.symm hn), if_neg hn]

private lemma integral_haarAddCircle_one_sub_neg_freq_sq (K : ℕ) (x : Fin K → ℝ) :
    ∫ θ : AddCircle (1 : ℝ),
      ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ)))
      = 1 + ∑ j : Fin K, (x j) ^ 2 := by
  let haarT := AddCircle.haarAddCircle (T := (1 : ℝ))
  let g : AddCircle (1 : ℝ) → ℂ := fun θ =>
    (1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ
  have hsq_eq : ∀ θ : AddCircle (1 : ℝ),
      (‖g θ‖ ^ 2 : ℝ) = ((1 : ℂ) -
        ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ -
        ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ +
        ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          ((x j₁ * x j₂ : ℝ) : ℂ) *
            AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ).re := by
    intro θ
    have h1 : (‖g θ‖ ^ 2 : ℝ) = (g θ * starRingEnd ℂ (g θ)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1]
    congr 1
    change ((1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) *
      starRingEnd ℂ ((1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) = _
    have hconj : starRingEnd ℂ ((1 : ℂ) -
        ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) =
        (1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ := by
      rw [map_sub, map_one, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← AddCircle.fourier_neg, neg_neg]
    rw [hconj]
    have hprod : (∑ j₁ : Fin K, (x j₁ : ℂ) * AddCircle.fourier (-((j₁.1 + 1 : ℕ) : ℤ)) θ) *
        (∑ j₂ : Fin K, (x j₂ : ℂ) * AddCircle.fourier (((j₂.1 + 1 : ℕ) : ℤ)) θ) =
        ∑ j₁ : Fin K, ∑ j₂ : Fin K,
          ((x j₁ * x j₂ : ℝ) : ℂ) *
            AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      have hf : AddCircle.fourier (-((j₁.1 + 1 : ℕ) : ℤ)) θ *
          AddCircle.fourier (((j₂.1 + 1 : ℕ) : ℤ)) θ =
          AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ := by
        rw [← AddCircle.fourier_add]
        have hidx : -((j₁.1 + 1 : ℕ) : ℤ) + ((j₂.1 + 1 : ℕ) : ℤ) =
            ((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ) := by ring
        rw [hidx]
      push_cast
      calc (x j₁ : ℂ) * AddCircle.fourier (-((j₁.1 + 1 : ℕ) : ℤ)) θ *
              ((x j₂ : ℂ) * AddCircle.fourier (((j₂.1 + 1 : ℕ) : ℤ)) θ)
          = ((x j₁ : ℂ) * (x j₂ : ℂ)) * (AddCircle.fourier (-((j₁.1 + 1 : ℕ) : ℤ)) θ *
              AddCircle.fourier (((j₂.1 + 1 : ℕ) : ℤ)) θ) := by ring
        _ = ((x j₁ : ℂ) * (x j₂ : ℂ)) *
              AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ := by rw [hf]
    calc ((1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) *
            ((1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ)
        = (1 : ℂ) -
            (∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) -
            (∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ) +
            (∑ j₁ : Fin K, (x j₁ : ℂ) * AddCircle.fourier (-((j₁.1 + 1 : ℕ) : ℤ)) θ) *
              (∑ j₂ : Fin K, (x j₂ : ℂ) * AddCircle.fourier (((j₂.1 + 1 : ℕ) : ℤ)) θ) := by ring
      _ = _ := by rw [hprod]
  change ∫ θ, ‖g θ‖ ^ 2 ∂haarT = _
  simp_rw [hsq_eq]
  let H : AddCircle (1 : ℝ) → ℂ := fun θ =>
    (1 : ℂ) -
      ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ -
      ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ +
      ∑ j₁ : Fin K, ∑ j₂ : Fin K,
        ((x j₁ * x j₂ : ℝ) : ℂ) *
          AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ
  have hH_cont : Continuous H := by
    refine (((continuous_const.sub ?_).sub ?_).add ?_)
    · exact cont_finset_sum _ fun j _ => continuous_const.mul (AddCircle.fourier _).continuous
    · exact cont_finset_sum _ fun j _ => continuous_const.mul (AddCircle.fourier _).continuous
    · exact cont_finset_sum _ fun j₁ _ =>
        cont_finset_sum _ fun j₂ _ => continuous_const.mul (AddCircle.fourier _).continuous
  have hH_int : Integrable H haarT := hH_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace H)
  have hH_comm : (∫ θ, (H θ).re ∂haarT) = (∫ θ, H θ ∂haarT).re :=
    Complex.reCLM.integral_comp_comm hH_int
  change (∫ θ, (H θ).re ∂haarT) = _
  rw [hH_comm]
  have hf_int : ∀ m : ℤ, Integrable (fun θ => AddCircle.fourier m θ) haarT :=
    fun m => (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hH_val : (∫ θ, H θ ∂haarT) = ((1 + ∑ j : Fin K, (x j) ^ 2 : ℝ) : ℂ) := by
    let S1 : AddCircle (1 : ℝ) → ℂ := fun θ =>
      ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ
    let S2 : AddCircle (1 : ℝ) → ℂ := fun θ =>
      ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ
    let S3 : AddCircle (1 : ℝ) → ℂ := fun θ =>
      ∑ j₁ : Fin K, ∑ j₂ : Fin K,
        ((x j₁ * x j₂ : ℝ) : ℂ) *
          AddCircle.fourier ((((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ))) θ
    have hi1 : Integrable S1 haarT :=
      my_integrable_finset_sum _ fun j _ => (hf_int _).const_mul _
    have hi2 : Integrable S2 haarT :=
      my_integrable_finset_sum _ fun j _ => (hf_int _).const_mul _
    have hi3 : Integrable S3 haarT :=
      my_integrable_finset_sum _ fun j₁ _ =>
        my_integrable_finset_sum _ fun j₂ _ => (hf_int _).const_mul _
    have hadd1 := integral_add (μ := haarT) (((integrable_const (1 : ℂ)).sub hi1).sub hi2) hi3
    have hsub1 := integral_sub (μ := haarT) ((integrable_const (1 : ℂ)).sub hi1) hi2
    have hsub2 := integral_sub (μ := haarT) (integrable_const (1 : ℂ)) hi1
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hsub1 hsub2
    change ∫ θ, (((1 : ℂ) - S1 θ - S2 θ) + S3 θ) ∂haarT = _
    rw [hadd1, hsub1, hsub2, integral_const]
    have hs1 : (∫ θ, S1 θ ∂haarT) = 0 := by
      dsimp only [S1]
      rw [my_integral_finset_sum _ fun j _ => (hf_int _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_haarAddCircle_fourier, if_neg (by omega), mul_zero]
    have hs2 : (∫ θ, S2 θ ∂haarT) = 0 := by
      dsimp only [S2]
      rw [my_integral_finset_sum _ fun j _ => (hf_int _).const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_const_mul, integral_haarAddCircle_fourier, if_neg (by omega), mul_zero]
    have hs3 : (∫ θ, S3 θ ∂haarT) = ∑ j : Fin K, ((x j ^ 2 : ℝ) : ℂ) := by
      dsimp only [S3]
      rw [my_integral_finset_sum _ fun j₁ _ =>
        my_integrable_finset_sum _ fun j₂ _ => (hf_int _).const_mul _]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [my_integral_finset_sum _ fun j₂ _ => (hf_int _).const_mul _]
      rw [Finset.sum_eq_single j₁]
      · rw [sub_self, integral_const_mul, integral_haarAddCircle_fourier, if_pos rfl, mul_one]
        push_cast; ring
      · intro j₂ _ hne
        have hdiff_ne : (((j₂.1 + 1 : ℕ) : ℤ) - ((j₁.1 + 1 : ℕ) : ℤ)) ≠ 0 := by
          intro h0
          apply hne
          ext
          omega
        rw [integral_const_mul, integral_haarAddCircle_fourier, if_neg hdiff_ne, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
    rw [hs1, hs2, hs3]
    simp [haarT, Measure.real]
  rw [hH_val, Complex.ofReal_re]

private lemma one_add_neg_freq_pow_range (N : ℕ) (d : ℕ → ℂ) :
    ∀ R : ℕ, ∃ b : ℕ → ℂ, ∀ θ : AddCircle (1 : ℝ),
      ((1 : ℂ) + ∑ k ∈ Finset.range N, d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) ^ R =
        (1 : ℂ) - ∑ j ∈ Finset.range (R * N), b j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ
  | 0 => ⟨fun _ => 0, fun _ => by simp⟩
  | R + 1 => by
      rcases one_add_neg_freq_pow_range N d R with ⟨bR, hbR⟩
      let Sprod : Finset (ℕ × ℕ) := (Finset.range (R * N)) ×ˢ (Finset.range N)
      let bNext : ℕ → ℂ := fun m =>
        (if m < R * N then bR m else 0) -
        (if m < N then d m else 0) +
        ∑ p ∈ Sprod.filter (fun p => p.1 + p.2 + 1 = m), bR p.1 * d p.2
      refine ⟨bNext, fun θ => ?_⟩
      rw [pow_succ, hbR θ]
      have hterm1 : ∑ j ∈ Finset.range (R * N),
            bR j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ =
          ∑ m ∈ Finset.range ((R + 1) * N),
            (if m < R * N then bR m else 0) * AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by nlinarith : R * N ≤ (R + 1) * N))]
        · refine Finset.sum_congr rfl fun m hm => ?_
          simp [Finset.mem_range.mp hm]
        · intro m _ hm_not
          have hlt : ¬ m < R * N := fun h => hm_not (Finset.mem_range.mpr h)
          simp [hlt]
      have hterm2 : ∑ k ∈ Finset.range N,
            d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ =
          ∑ m ∈ Finset.range ((R + 1) * N),
            (if m < N then d m else 0) * AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ := by
        symm
        rw [← Finset.sum_subset (Finset.range_mono (by nlinarith : N ≤ (R + 1) * N))]
        · refine Finset.sum_congr rfl fun m hm => ?_
          simp [Finset.mem_range.mp hm]
        · intro m _ hm_not
          have : ¬ m < N := fun h => hm_not (Finset.mem_range.mpr h)
          simp [this]
      have hterm3 : (∑ j ∈ Finset.range (R * N),
            bR j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ) *
          (∑ k ∈ Finset.range N,
            d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) =
          ∑ m ∈ Finset.range ((R + 1) * N),
            (∑ p ∈ Sprod.filter (fun p => p.1 + p.2 + 1 = m), bR p.1 * d p.2) *
              AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        change ∑ p ∈ Sprod,
            (bR p.1 * AddCircle.fourier (-((p.1 + 1 : ℕ) : ℤ)) θ) *
              (d p.2 * AddCircle.fourier (-((p.2 + 1 : ℕ) : ℤ)) θ) = _
        have hmaps : ∀ p ∈ Sprod, p.1 + p.2 + 1 ∈ Finset.range ((R + 1) * N) := by
          intro p hp
          rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
          rw [Finset.mem_range] at hp1 hp2 ⊢
          nlinarith
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpm : p.1 + p.2 + 1 = m := (Finset.mem_filter.mp hp).2
        have hf : AddCircle.fourier (-((p.1 + 1 : ℕ) : ℤ)) θ *
            AddCircle.fourier (-((p.2 + 1 : ℕ) : ℤ)) θ =
            AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ := by
          rw [← AddCircle.fourier_add, ← hpm]
          have hidx : -((p.1 + 1 : ℕ) : ℤ) + -((p.2 + 1 : ℕ) : ℤ) =
              -(((p.1 + p.2 + 1 + 1 : ℕ) : ℤ)) := by push_cast; ring
          rw [hidx]
        calc (bR p.1 * AddCircle.fourier (-((p.1 + 1 : ℕ) : ℤ)) θ) *
                (d p.2 * AddCircle.fourier (-((p.2 + 1 : ℕ) : ℤ)) θ)
            = (bR p.1 * d p.2) * (AddCircle.fourier (-((p.1 + 1 : ℕ) : ℤ)) θ *
                AddCircle.fourier (-((p.2 + 1 : ℕ) : ℤ)) θ) := by ring
          _ = (bR p.1 * d p.2) * AddCircle.fourier (-((m + 1 : ℕ) : ℤ)) θ := by rw [hf]
      have hsub_expand :
          ((1 : ℂ) - ∑ j ∈ Finset.range (R * N), bR j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ) *
          ((1 : ℂ) + ∑ k ∈ Finset.range N, d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) =
          (1 : ℂ) -
            (∑ j ∈ Finset.range (R * N), bR j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ -
             ∑ k ∈ Finset.range N, d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ +
             (∑ j ∈ Finset.range (R * N), bR j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ) *
               (∑ k ∈ Finset.range N, d k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ)) := by
        ring
      rw [hsub_expand, hterm3, hterm1, hterm2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [bNext]
      ring

private lemma norm_one_add_div_pow_sq_le (z : ℂ) {R : ℕ} (hR : 1 ≤ R) :
    ‖(1 : ℂ) + z / (R : ℂ)‖ ^ (2 * R) ≤
      Real.exp (2 * z.re + ‖z‖ ^ 2 / (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsq : ‖(1 : ℂ) + z / (R : ℂ)‖ ^ 2 =
      1 + (2 * z.re / (R : ℝ) + ‖z‖ ^ 2 / ((R : ℝ) ^ 2)) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) + z / (R : ℂ)).re = 1 + z.re / (R : ℝ) := by simp
    have him : ((1 : ℂ) + z / (R : ℂ)).im = z.im / (R : ℝ) := by simp
    have hnormz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hre, him, hnormz]
    field_simp; ring
  have hle_exp : ‖(1 : ℂ) + z / (R : ℂ)‖ ^ 2 ≤
      Real.exp (2 * z.re / (R : ℝ) + ‖z‖ ^ 2 / ((R : ℝ) ^ 2)) := by
    rw [hsq, add_comm 1]
    exact Real.add_one_le_exp _
  calc ‖(1 : ℂ) + z / (R : ℂ)‖ ^ (2 * R)
      = (‖(1 : ℂ) + z / (R : ℂ)‖ ^ 2) ^ R := pow_mul _ 2 R
    _ ≤ (Real.exp (2 * z.re / (R : ℝ) + ‖z‖ ^ 2 / ((R : ℝ) ^ 2))) ^ R :=
        pow_le_pow_left₀ (sq_nonneg _) hle_exp R
    _ = Real.exp (2 * z.re + ‖z‖ ^ 2 / (R : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        have hR_ne : (R : ℝ) ≠ 0 := hR_pos.ne'
        field_simp

private lemma exists_neg_freq_poly_lt
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    {ε δ₁ : ℝ} (hε : 0 < ε) (hδ₁ : 0 < δ₁) :
    ∃ (K : ℕ) (x : Fin K → ℝ),
      (∫ θ : AddCircle (1 : ℝ),
        ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2 ∂ν) +
        ε * (1 + ∑ j : Fin K, (x j) ^ 2)
        ≤ ε * (1 + δ₁) := by
  let haarT := AddCircle.haarAddCircle (T := (1 : ℝ))
  -- Step 1: Pick large `M : ℕ` (`M ≥ 1`) with `η = (M : ℝ)⁻²` such that the error bound `< ε * δ₁`
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧
      Real.exp (((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹) *
        (Real.exp (-2 * (M : ℝ)) + ((M : ℝ) ^ 2)⁻¹) +
        ε * (Real.exp (((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹) - 1) ≤ ε * δ₁ := by
    have hinv_tend : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hsq : Tendsto (fun M : ℕ => ((M : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hm := hinv_tend.mul hinv_tend
      simpa only [zero_mul, sq, mul_inv] using hm
    have hq_tend : Tendsto (fun M : ℕ => ((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (2 : ℝ) * (M : ℝ)⁻¹ + 5 * ((M : ℝ) ^ 2)⁻¹)
          atTop (𝓝 (2 * 0 + 5 * 0)) :=
        (hinv_tend.const_mul 2).add (hsq.const_mul 5)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    have hexp1 : Tendsto (fun M : ℕ => Real.exp (((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hq_tend
    have hexp2 : Tendsto (fun M : ℕ => Real.exp (-2 * (M : ℝ)) + ((M : ℝ) ^ 2)⁻¹)
        atTop (𝓝 0) := by
      have he : Tendsto (fun M : ℕ => Real.exp (-2 * (M : ℝ))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hinv_tend
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        have hexp_ge : (M : ℝ) ≤ Real.exp (2 * (M : ℝ)) := by
          have := Real.add_one_le_exp (2 * (M : ℝ))
          linarith
        have hrw : Real.exp (-2 * (M : ℝ)) = (Real.exp (2 * (M : ℝ)))⁻¹ := by
          rw [neg_mul, Real.exp_neg]
        rw [hrw]
        exact inv_anti₀ hM_pos hexp_ge
      simpa using he.add hsq
    have htot : Tendsto (fun M : ℕ =>
        Real.exp (((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹) *
          (Real.exp (-2 * (M : ℝ)) + ((M : ℝ) ^ 2)⁻¹) +
          ε * (Real.exp (((2 * M + 5 : ℕ) : ℝ) * ((M : ℝ) ^ 2)⁻¹) - 1))
        atTop (𝓝 0) := by
      have := (hexp1.mul hexp2).add ((hexp1.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul ε)
      simpa using this
    have hev := htot.eventually (gt_mem_nhds (mul_pos hε hδ₁))
    rcases Filter.eventually_atTop.mp hev with ⟨M₀, hM₀⟩
    exact ⟨max 1 M₀, le_max_left _ _, (hM₀ (max 1 M₀) (le_max_right _ _)).le⟩
  rcases hex_M with ⟨M, hM1, hM_err⟩
  set η : ℝ := ((M : ℝ) ^ 2)⁻¹
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hη_pos : 0 < η := inv_pos.mpr (pow_pos hM_pos_real 2)
  -- Step 2: Compact `K₀ ⊆ E` and open `U ⊇ E` via regularity, and Urysohn continuous `f₀`
  rcases hν_sing with ⟨A, hA_meas, hν_A, hhaar_Ac⟩
  let E : Set (AddCircle (1 : ℝ)) := Aᶜ
  have hE_meas : MeasurableSet E := hA_meas.compl
  have hhaar_E : haarT E = 0 := hhaar_Ac
  have hη_enn : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη_pos
  obtain ⟨U, hEU, hU_open, hhaar_U⟩ :=
    Set.exists_isOpen_lt_of_lt (μ := haarT) E (ENNReal.ofReal η) (by rw [hhaar_E]; exact hη_enn)
  obtain ⟨K₀, hK₀E, hK₀_comp, hν_diff⟩ :=
    hE_meas.exists_isCompact_sdiff_lt (μ := ν) (measure_ne_top ν E) hη_enn.ne'
  have hν_K₀c : (ν K₀ᶜ).toReal ≤ η := by
    have hsub : K₀ᶜ ⊆ A ∪ (E \ K₀) := by
      intro θ hθ
      by_cases hθA : θ ∈ A
      · exact Or.inl hθA
      · exact Or.inr ⟨hθA, hθ⟩
    have hle : ν K₀ᶜ ≤ ENNReal.ofReal η := by
      calc ν K₀ᶜ ≤ ν (A ∪ (E \ K₀)) := measure_mono hsub
        _ ≤ ν A + ν (E \ K₀) := measure_union_le _ _
        _ = ν (E \ K₀) := by rw [hν_A, zero_add]
        _ ≤ ENNReal.ofReal η := hν_diff.le
    exact ENNReal.toReal_le_of_le_ofReal hη_pos.le hle
  have hhaar_U_real : (haarT U).toReal ≤ η :=
    ENNReal.toReal_le_of_le_ofReal hη_pos.le hhaar_U.le
  have hdisj : Disjoint Uᶜ K₀ :=
    (Set.disjoint_compl_right_iff_subset.mpr (hK₀E.trans hEU)).symm
  obtain ⟨f₀, hf₀_Uc, hf₀_K₀, hf₀_Icc⟩ :=
    exists_continuous_zero_one_of_isClosed hU_open.isClosed_compl hK₀_comp.isClosed hdisj
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ => ((-(M : ℝ) * f₀ θ : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_const.mul f₀.continuous)⟩
  -- Step 3: Uniformly approximate `f` within `η` by `Submodule.span ℂ (Set.range fourier)`
  have hmem_top : f ∈ (Submodule.span ℂ (Set.range (AddCircle.fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [AddCircle.span_fourier_closure_eq_top]
    trivial
  obtain ⟨p, hp_span, hfp_dist⟩ := Metric.mem_closure_iff.mp hmem_top η hη_pos
  have hfp_le : ∀ θ : AddCircle (1 : ℝ), ‖f θ - p θ‖ ≤ η := by
    intro θ
    calc ‖f θ - p θ‖ = ‖(f - p) θ‖ := rfl
      _ ≤ ‖f - p‖ := ContinuousMap.norm_coe_le_norm (f - p) θ
      _ = dist f p := (dist_eq_norm f p).symm
      _ ≤ η := hfp_dist.le
  obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_span
  let N : ℕ := c.support.sup Int.natAbs + 1
  have hN_pos : 1 ≤ N := Nat.succ_pos _
  -- Decompose `p θ` over `-N ≤ n ≤ N`
  have hp_eval : ∀ θ : AddCircle (1 : ℝ),
      p θ = c 0 + ∑ k ∈ Finset.range N,
        (c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ +
          c (-((k + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) := by
    intro θ
    have hpe : p θ = ∑ n ∈ c.support, c n * AddCircle.fourier n θ := by
      rw [← hc_eq, Finsupp.sum]
      simp
    rw [hpe]
    let S_box : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hsupp_sub : c.support ⊆ S_box := by
      intro n hn
      rw [Finset.mem_Icc]
      have hle : n.natAbs ≤ c.support.sup Int.natAbs := Finset.le_sup hn
      have hlt : (n.natAbs : ℤ) ≤ (N : ℤ) := by dsimp [N]; omega
      have habs := Int.abs_eq_natAbs n
      omega
    rw [Finset.sum_subset hsupp_sub (fun n _ hn => by
      have hc0 : c n = 0 := Finsupp.notMem_support_iff.mp hn
      simp [hc0])]
    have hbox_split : ∀ L : ℕ,
        ∑ n ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), c n * AddCircle.fourier n θ =
          c 0 + ∑ k ∈ Finset.range L,
            (c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ +
              c (-((k + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
          have hIcc : Finset.Icc (-((L + 1 : ℕ) : ℤ)) (((L + 1 : ℕ) : ℤ)) =
              insert (((L + 1 : ℕ) : ℤ))
                (insert (-((L + 1 : ℕ) : ℤ)) (Finset.Icc (-(L : ℤ)) (L : ℤ))) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot1 : (((L + 1 : ℕ) : ℤ)) ∉
              insert (-((L + 1 : ℕ) : ℤ)) (Finset.Icc (-(L : ℤ)) (L : ℤ)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          have hnot2 : (-((L + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
          ring
    exact hbox_split N
  -- Define negative-frequency polynomial `w θ = ∑_{k < N} β_k fourier (-(k+1)) θ`
  let β : ℕ → ℂ := fun k => c (-((k + 1 : ℕ) : ℤ)) + starRingEnd ℂ (c ((k + 1 : ℕ) : ℤ))
  let w : AddCircle (1 : ℝ) → ℂ := fun θ =>
    ∑ k ∈ Finset.range N, β k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ
  have hw_re : ∀ θ : AddCircle (1 : ℝ), (w θ).re = (p θ).re - (c 0).re := by
    intro θ
    rw [hp_eval θ]
    change (∑ k ∈ Finset.range N,
        (c (-((k + 1 : ℕ) : ℤ)) + starRingEnd ℂ (c ((k + 1 : ℕ) : ℤ))) *
          AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ).re =
      (c 0 + ∑ k ∈ Finset.range N,
        (c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ +
          c (-((k + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ)).re - (c 0).re
    rw [Complex.add_re, Complex.re_sum, Complex.re_sum]
    have hpair : ∀ k : ℕ,
        ((c (-((k + 1 : ℕ) : ℤ)) + starRingEnd ℂ (c ((k + 1 : ℕ) : ℤ))) *
          AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ).re =
        (c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ +
          c (-((k + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ).re := by
      intro k
      rw [add_mul, Complex.add_re, Complex.add_re, add_comm]
      congr 1
      have hconj : starRingEnd ℂ (c ((k + 1 : ℕ) : ℤ)) *
          AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ =
          starRingEnd ℂ (c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ) := by
        rw [map_mul, AddCircle.fourier_neg]
      rw [hconj, Complex.conj_re]
    simp_rw [hpair]
    ring
  -- Bound `(c 0).re = ∫ θ, (p θ).re ∂haarT ≥ -(M + 1) * η`
  have hc0_re_eq : (c 0).re = ∫ θ, (p θ).re ∂haarT := by
    have hp_int : Integrable (fun θ => p θ) haarT :=
      p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace p)
    have hcomm : (∫ θ, (p θ).re ∂haarT) = (∫ θ, p θ ∂haarT).re :=
      Complex.reCLM.integral_comp_comm hp_int
    rw [hcomm]
    have hf_int : ∀ m : ℤ, Integrable (fun θ => AddCircle.fourier m θ) haarT :=
      fun m => (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let pairTerm : ℕ → AddCircle (1 : ℝ) → ℂ := fun k θ =>
      c ((k + 1 : ℕ) : ℤ) * AddCircle.fourier ((k + 1 : ℕ) : ℤ) θ +
        c (-((k + 1 : ℕ) : ℤ)) * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ
    have hpair_int : ∀ k : ℕ, Integrable (pairTerm k) haarT :=
      fun k => Integrable.add ((hf_int _).const_mul _) ((hf_int _).const_mul _)
    have hpe : (fun θ => p θ) = fun θ => c 0 + ∑ k ∈ Finset.range N, pairTerm k θ :=
      funext hp_eval
    rw [hpe, integral_add (integrable_const _) (my_integrable_finset_sum _ fun k _ => hpair_int k),
      integral_const, my_integral_finset_sum _ fun k _ => hpair_int k]
    have hsum0 : (∑ k ∈ Finset.range N, ∫ θ, pairTerm k θ ∂haarT) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [pairTerm]
      rw [integral_add ((hf_int _).const_mul _) ((hf_int _).const_mul _),
        integral_const_mul, integral_const_mul, integral_haarAddCircle_fourier,
        integral_haarAddCircle_fourier, if_neg (by omega), if_neg (by omega)]
      simp
    rw [hsum0]
    simp [haarT, Measure.real]
  have hc0_ge : -((M : ℝ) + 1) * η ≤ (c 0).re := by
    have hf_re_ge : ∫ θ, (f θ).re ∂haarT ≥ -(M : ℝ) * η := by
      have hf_eq : ∀ θ : AddCircle (1 : ℝ), (f θ).re = -(M : ℝ) * f₀ θ := fun _ => rfl
      simp_rw [hf_eq]
      have hf₀_int : Integrable f₀ haarT :=
        f₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f₀)
      have hU_ind_le : ∀ θ : AddCircle (1 : ℝ),
          -(M : ℝ) * (U.indicator (fun _ => (1 : ℝ)) θ) ≤ -(M : ℝ) * f₀ θ := by
        intro θ
        by_cases hθU : θ ∈ U
        · simp only [Set.indicator_of_mem hθU]
          have h1 : f₀ θ ≤ 1 := (hf₀_Icc θ).2
          nlinarith
        · have h0 : f₀ θ = 0 := (hf₀_Uc (Set.mem_compl hθU)).trans rfl
          simp [Set.indicator_of_notMem hθU, h0]
      have hind_int : Integrable (fun θ => -(M : ℝ) * U.indicator (fun _ => (1 : ℝ)) θ) haarT :=
        ((integrable_const (1 : ℝ)).indicator hU_open.measurableSet).const_mul _
      calc -(M : ℝ) * η
          ≤ -(M : ℝ) * (haarT U).toReal := by nlinarith
        _ = ∫ θ, -(M : ℝ) * U.indicator (fun _ => (1 : ℝ)) θ ∂haarT := by
            rw [integral_const_mul, integral_indicator_const _ hU_open.measurableSet]
            simp [Measure.real]
        _ ≤ ∫ θ, -(M : ℝ) * f₀ θ ∂haarT :=
            integral_mono hind_int (hf₀_int.const_mul _) hU_ind_le
    have hdiff_le : ∫ θ, ((f θ).re - (p θ).re) ∂haarT ≤ η := by
      have hfi : Integrable (fun θ => (f θ).re) haarT :=
        (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hpi : Integrable (fun θ => (p θ).re) haarT :=
        (Complex.continuous_re.comp p.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ θ, ((f θ).re - (p θ).re) ∂haarT
          ≤ ∫ _θ, η ∂haarT := by
            refine integral_mono (hfi.sub hpi) (integrable_const η) fun θ => ?_
            have h1 : |(f θ - p θ).re| ≤ ‖f θ - p θ‖ := Complex.abs_re_le_norm _
            exact (le_abs_self _).trans (h1.trans (hfp_le θ))
        _ = η := by rw [integral_const]; simp [haarT, Measure.real]
    have hfi : Integrable (fun θ => (f θ).re) haarT :=
      (Complex.continuous_re.comp f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpi : Integrable (fun θ => (p θ).re) haarT :=
      (Complex.continuous_re.comp p.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hfi hpi] at hdiff_le
    rw [hc0_re_eq]
    linarith
  have hw_re_univ : ∀ θ : AddCircle (1 : ℝ), (w θ).re ≤ ((M : ℝ) + 2) * η := by
    intro θ
    have hpre : (p θ).re ≤ (f θ).re + η := by
      have h1 : |(p θ - f θ).re| ≤ ‖f θ - p θ‖ := by
        rw [norm_sub_rev]; exact Complex.abs_re_le_norm _
      have h2 := h1.trans (hfp_le θ)
      linarith [(abs_le.mp h2).2, Complex.sub_re (p θ) (f θ)]
    have hfre : (f θ).re ≤ 0 := by
      change -(M : ℝ) * f₀ θ ≤ 0
      have h0 : 0 ≤ f₀ θ := (hf₀_Icc θ).1
      nlinarith
    rw [hw_re θ]
    linarith
  have hw_re_K₀ : ∀ θ ∈ K₀, (w θ).re ≤ -(M : ℝ) + ((M : ℝ) + 2) * η := by
    intro θ hθ
    have hpre : (p θ).re ≤ (f θ).re + η := by
      have h1 : |(p θ - f θ).re| ≤ ‖f θ - p θ‖ := by
        rw [norm_sub_rev]; exact Complex.abs_re_le_norm _
      have h2 := h1.trans (hfp_le θ)
      linarith [(abs_le.mp h2).2, Complex.sub_re (p θ) (f θ)]
    have hfre : (f θ).re = -(M : ℝ) := by
      have h1 : f₀ θ = 1 := (hf₀_K₀ hθ).trans rfl
      change -(M : ℝ) * f₀ θ = -(M : ℝ)
      rw [h1, mul_one]
    rw [hfre] at hpre
    rw [hw_re θ]
    linarith
  -- Step 4: Set `B := ∑_{k < N} ‖β k‖` and `R := Nat.ceil (B^2 / η) + 1`
  let B : ℝ := ∑ k ∈ Finset.range N, ‖β k‖
  have hw_norm : ∀ θ : AddCircle (1 : ℝ), ‖w θ‖ ≤ B := by
    intro θ
    change ‖∑ k ∈ Finset.range N, β k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ‖ ≤
      ∑ k ∈ Finset.range N, ‖β k‖
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  let R : ℕ := Nat.ceil (B ^ 2 / η) + 1
  have hR_pos : 1 ≤ R := Nat.succ_pos _
  have hw_sq_div_R : ∀ θ : AddCircle (1 : ℝ), ‖w θ‖ ^ 2 / (R : ℝ) ≤ η := by
    intro θ
    have hR_ge : B ^ 2 / η ≤ (R : ℝ) := by
      dsimp [R]
      push_cast
      linarith [Nat.le_ceil (B ^ 2 / η)]
    have hR_pos' : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    rw [div_le_iff₀ hR_pos']
    have h1 : ‖w θ‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hw_norm θ) 2
    have h2 : B ^ 2 ≤ η * (R : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp hR_ge
      linarith
    exact h1.trans h2
  -- Expand `(1 + w θ / R)^R = 1 - ∑_{j < R*N} b j fourier (-(j+1)) θ`
  obtain ⟨b, hb⟩ := one_add_neg_freq_pow_range N (fun k => β k / (R : ℂ)) R
  let P : AddCircle (1 : ℝ) → ℂ := fun θ => ((1 : ℂ) + w θ / (R : ℂ)) ^ R
  have hP_eq : ∀ θ : AddCircle (1 : ℝ),
      P θ = (1 : ℂ) - ∑ j ∈ Finset.range (R * N), b j * AddCircle.fourier (-((j + 1 : ℕ) : ℤ)) θ := by
    intro θ
    change ((1 : ℂ) + (∑ k ∈ Finset.range N, β k * AddCircle.fourier (-((k + 1 : ℕ) : ℤ)) θ) / (R : ℂ)) ^ R = _
    rw [Finset.sum_div]
    simp_rw [mul_div_right_comm]
    exact hb θ
  have hP_cont : Continuous P := by
    refine Continuous.pow (continuous_const.add ((cont_finset_sum _ fun k _ =>
      continuous_const.mul (AddCircle.fourier _).continuous).div_const _)) R
  have hP_univ : ∀ θ : AddCircle (1 : ℝ),
      ‖P θ‖ ^ 2 ≤ Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) := by
    intro θ
    have h1 : ‖P θ‖ ^ 2 = ‖(1 : ℂ) + w θ / (R : ℂ)‖ ^ (2 * R) := by
      dsimp [P]; rw [norm_pow, ← pow_mul, mul_comm R 2]
    rw [h1]
    refine (norm_one_add_div_pow_sq_le (w θ) hR_pos).trans ?_
    apply Real.exp_le_exp.mpr
    have hu := hw_re_univ θ
    have hs := hw_sq_div_R θ
    push_cast
    linarith
  have hP_K₀ : ∀ θ ∈ K₀,
      ‖P θ‖ ^ 2 ≤ Real.exp (-2 * (M : ℝ) + ((2 * M + 5 : ℕ) : ℝ) * η) := by
    intro θ hθ
    have h1 : ‖P θ‖ ^ 2 = ‖(1 : ℂ) + w θ / (R : ℂ)‖ ^ (2 * R) := by
      dsimp [P]; rw [norm_pow, ← pow_mul, mul_comm R 2]
    rw [h1]
    refine (norm_one_add_div_pow_sq_le (w θ) hR_pos).trans ?_
    apply Real.exp_le_exp.mpr
    have hu := hw_re_K₀ θ hθ
    have hs := hw_sq_div_R θ
    push_cast
    linarith
  -- Step 5: Take real coefficients `x : Fin (R * N) → ℝ := fun j => (b j.1).re`
  let K : ℕ := R * N
  let x : Fin K → ℝ := fun j => (b j.1).re
  let Qpoly : AddCircle (1 : ℝ) → ℂ := fun θ =>
    (1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ
  have hQ_half : ∀ θ : AddCircle (1 : ℝ),
      Qpoly θ = ((1 / 2 : ℝ) : ℂ) * (P θ + starRingEnd ℂ (P (-θ))) := by
    intro θ
    change (1 : ℂ) - ∑ j : Fin K, (((b j.1).re : ℝ) : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ = _
    rw [hP_eq θ, hP_eq (-θ), map_sub, map_one, map_sum, ← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range]
    have hconj_term : ∀ j : Fin K,
        starRingEnd ℂ (b j.1 * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) (-θ)) =
          starRingEnd ℂ (b j.1) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ := by
      intro j
      rw [map_mul]
      congr 1
      rw [AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg',
        RCLike.conj_conj]
    simp_rw [hconj_term]
    have hsum_avg : ∀ j : Fin K,
        (((b j.1).re : ℝ) : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ =
          ((1 / 2 : ℝ) : ℂ) * (b j.1 * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ +
            starRingEnd ℂ (b j.1) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) := by
      intro j
      have hre_avg : (((b j.1).re : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (b j.1 + starRingEnd ℂ (b j.1)) := by
        apply Complex.ext <;> simp <;> ring
      rw [hre_avg]
      ring
    simp_rw [hsum_avg, ← Finset.mul_sum, Finset.sum_add_distrib]
    push_cast
    ring
  have hQ_sq_le : ∀ θ : AddCircle (1 : ℝ),
      ‖Qpoly θ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖P θ‖ ^ 2 + (1 / 2 : ℝ) * ‖P (-θ)‖ ^ 2 := by
    intro θ
    rw [hQ_half θ, norm_mul]
    have hhalf_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hhalf_norm]
    have htri : ‖P θ + starRingEnd ℂ (P (-θ))‖ ≤ ‖P θ‖ + ‖P (-θ)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [RCLike.norm_conj]
    have hsq1 : ‖P θ + starRingEnd ℂ (P (-θ))‖ ^ 2 ≤ (‖P θ‖ + ‖P (-θ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖P θ‖ - ‖P (-θ)‖)]
  -- By symmetry `ν.map (-·) = ν`, `∫ ‖Qpoly‖^2 ∂ν ≤ ∫ ‖P‖^2 ∂ν` (and similarly for `haarT`!)
  have hQ_cont : Continuous Qpoly :=
    continuous_const.sub (cont_finset_sum _ fun j _ =>
      continuous_const.mul (AddCircle.fourier _).continuous)
  have hQ_le_P_measure : ∀ (μ' : Measure (AddCircle (1 : ℝ))), [IsFiniteMeasure μ'] →
      μ'.map (fun θ => -θ) = μ' →
      ∫ θ, ‖Qpoly θ‖ ^ 2 ∂μ' ≤ ∫ θ, ‖P θ‖ ^ 2 ∂μ' := by
    intro μ' _ hsymm
    have hQi : Integrable (fun θ => ‖Qpoly θ‖ ^ 2) μ' :=
      (hQ_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPi : Integrable (fun θ => ‖P θ‖ ^ 2) μ' :=
      (hP_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hPnegi : Integrable (fun θ => ‖P (-θ)‖ ^ 2) μ' :=
      ((hP_cont.comp continuous_neg).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hneg_eq : ∫ θ, ‖P (-θ)‖ ^ 2 ∂μ' = ∫ θ, ‖P θ‖ ^ 2 ∂μ' := by
      have hm := integral_map (μ := μ') (φ := fun θ => -θ) continuous_neg.measurable.aemeasurable
        (hP_cont.norm.pow 2).aestronglyMeasurable
      rw [hsymm] at hm
      exact hm.symm
    calc ∫ θ, ‖Qpoly θ‖ ^ 2 ∂μ'
        ≤ ∫ θ, ((1 / 2 : ℝ) * ‖P θ‖ ^ 2 + (1 / 2 : ℝ) * ‖P (-θ)‖ ^ 2) ∂μ' :=
          integral_mono hQi ((hPi.const_mul _).add (hPnegi.const_mul _)) hQ_sq_le
      _ = (1 / 2 : ℝ) * (∫ θ, ‖P θ‖ ^ 2 ∂μ') + (1 / 2 : ℝ) * (∫ θ, ‖P (-θ)‖ ^ 2 ∂μ') := by
          rw [integral_add (hPi.const_mul _) (hPnegi.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ∫ θ, ‖P θ‖ ^ 2 ∂μ' := by rw [hneg_eq]; ring
  have hhaar_symm : haarT.map (fun θ => -θ) = haarT := by
    have hvol : haarT = volume := (by simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm)
    -- `AddCircle.haarAddCircle` is an `IsAddHaarMeasure`, and negation is a continuous automorphism!
    -- Even simpler: check on Fourier basis or `Measure.map_neg_eq_self`!
    exact Measure.map_neg_eq_self haarT
  have hP_int_ν : ∫ θ, ‖P θ‖ ^ 2 ∂ν ≤
      Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) * (Real.exp (-2 * (M : ℝ)) + η) := by
    let g_bound : AddCircle (1 : ℝ) → ℝ := fun θ =>
      K₀.indicator (fun _ => Real.exp (-2 * (M : ℝ) + ((2 * M + 5 : ℕ) : ℝ) * η)) θ +
        K₀ᶜ.indicator (fun _ => Real.exp (((2 * M + 5 : ℕ) : ℝ) * η)) θ
    have hPi : Integrable (fun θ => ‖P θ‖ ^ 2) ν :=
      (hP_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hgi : Integrable g_bound ν :=
      ((integrable_const _).indicator hK₀_comp.isClosed.measurableSet).add
        ((integrable_const _).indicator hK₀_comp.isClosed.measurableSet.compl)
    calc ∫ θ, ‖P θ‖ ^ 2 ∂ν
        ≤ ∫ θ, g_bound θ ∂ν := by
          refine integral_mono hPi hgi fun θ => ?_
          dsimp [g_bound]
          by_cases hθ : θ ∈ K₀
          · rw [Set.indicator_of_mem hθ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hθ),
              add_zero]
            exact hP_K₀ θ hθ
          · rw [Set.indicator_of_notMem hθ, Set.indicator_of_mem (Set.mem_compl hθ), zero_add]
            exact hP_univ θ
      _ = (ν K₀).toReal * Real.exp (-2 * (M : ℝ) + ((2 * M + 5 : ℕ) : ℝ) * η) +
            (ν K₀ᶜ).toReal * Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) := by
          dsimp [g_bound]
          rw [integral_add ((integrable_const _).indicator hK₀_comp.isClosed.measurableSet)
            ((integrable_const _).indicator hK₀_comp.isClosed.measurableSet.compl),
            integral_indicator_const _ hK₀_comp.isClosed.measurableSet,
            integral_indicator_const _ hK₀_comp.isClosed.measurableSet.compl]
          simp [Measure.real]
      _ ≤ 1 * (Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) * Real.exp (-2 * (M : ℝ))) +
            η * Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) := by
          have hνK₀_le : (ν K₀).toReal ≤ 1 := by
            have hle : ν K₀ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
            rw [measure_univ] at hle
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
          rw [add_comm (-2 * (M : ℝ)), Real.exp_add]
          gcongr
      _ = Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) * (Real.exp (-2 * (M : ℝ)) + η) := by ring
  have hP_int_haar : ∫ θ, ‖P θ‖ ^ 2 ∂haarT ≤ Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) := by
    have hPi : Integrable (fun θ => ‖P θ‖ ^ 2) haarT :=
      (hP_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ θ, ‖P θ‖ ^ 2 ∂haarT
        ≤ ∫ _θ, Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) ∂haarT :=
          integral_mono hPi (integrable_const _) hP_univ
      _ = Real.exp (((2 * M + 5 : ℕ) : ℝ) * η) := by
          rw [integral_const]; simp [haarT, Measure.real]
  refine ⟨K, x, ?_⟩
  rw [← integral_haarAddCircle_one_sub_neg_freq_sq K x]
  change (∫ θ, ‖Qpoly θ‖ ^ 2 ∂ν) + ε * (∫ θ, ‖Qpoly θ‖ ^ 2 ∂haarT) ≤ ε * (1 + δ₁)
  have h1 := hQ_le_P_measure ν hν_symm
  have h2 := hQ_le_P_measure haarT hhaar_symm
  nlinarith

/-! ### Toeplitz covariance determinant limit and tensor power determinant limit -/

private def toeplitzCov (ν : Measure (AddCircle (1 : ℝ))) (L : ℕ) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ ∂ν).re

private lemma fourier_integral_im_eq_zero_of_symm
    (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν) (n : ℤ) :
    (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν).im = 0 := by
  have hm := integral_map (μ := ν) (φ := fun θ => -θ) continuous_neg.measurable.aemeasurable
    (AddCircle.fourier n).continuous.aestronglyMeasurable
  rw [hν_symm] at hm
  have hneg : (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n (-θ) ∂ν) =
      starRingEnd ℂ (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    dsimp only
    rw [AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg']
  have heq : (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν) =
      starRingEnd ℂ (∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂ν) := hm.trans hneg
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

private lemma toeplitzCov_quadForm (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (L : ℕ) (v : Fin L → ℝ) :
    ∑ i : Fin L, ∑ j : Fin L, v i * toeplitzCov ν L i j * v j =
      ∫ θ : AddCircle (1 : ℝ),
        ‖∑ i : Fin L, (v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ‖ ^ 2 ∂ν := by
  have hexpand : ∀ θ : AddCircle (1 : ℝ),
      ‖∑ i : Fin L, (v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ‖ ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L,
          v i * v j * (AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ).re := by
    intro θ
    have h1 : ‖∑ i : Fin L, (v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ‖ ^ 2 =
        ((∑ i : Fin L, (v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ) *
          starRingEnd ℂ (∑ j : Fin L, (v j : ℂ) * AddCircle.fourier (-(j.1 : ℤ)) θ)).re := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [h1, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← AddCircle.fourier_neg, neg_neg]
    have hf : AddCircle.fourier (-(i.1 : ℤ)) θ * AddCircle.fourier (j.1 : ℤ) θ =
        AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
      rw [← AddCircle.fourier_add]; congr 1; ring
    have hmul : ((v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ) *
        ((v j : ℂ) * AddCircle.fourier (j.1 : ℤ) θ) =
        ((v i * v j : ℝ) : ℂ) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by
      push_cast
      calc ((v i : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ) *
              ((v j : ℂ) * AddCircle.fourier (j.1 : ℤ) θ)
          = ((v i : ℂ) * (v j : ℂ)) *
              (AddCircle.fourier (-(i.1 : ℤ)) θ * AddCircle.fourier (j.1 : ℤ) θ) := by ring
        _ = ((v i : ℂ) * (v j : ℂ)) * AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ := by rw [hf]
    rw [hmul, Complex.re_ofReal_mul]
    congr 1
    have hneg_idx : ((j.1 : ℤ) - (i.1 : ℤ)) = -((i.1 : ℤ) - (j.1 : ℤ)) := by omega
    rw [hneg_idx, AddCircle.fourier_neg, Complex.conj_re]
  simp_rw [hexpand]
  have hf_int : ∀ m : ℤ, Integrable (fun θ => AddCircle.fourier m θ) ν :=
    fun m => (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_int : ∀ m : ℤ, Integrable (fun θ => (AddCircle.fourier m θ).re) ν :=
    fun m => (Complex.continuous_re.comp (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [my_integral_finset_sum _ fun i _ =>
    my_integrable_finset_sum _ fun j _ => (hre_int _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [my_integral_finset_sum _ fun j _ => (hre_int _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  have hre_comm : (∫ θ, (AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ).re ∂ν) =
      (∫ θ, AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ ∂ν).re :=
    Complex.reCLM.integral_comp_comm (hf_int ((i.1 : ℤ) - (j.1 : ℤ)))
  rw [hre_comm]
  unfold toeplitzCov
  ring

private lemma toeplitzCov_isHermitian (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (L : ℕ) : (toeplitzCov ν L).IsHermitian := by
  ext i j
  change toeplitzCov ν L j i = toeplitzCov ν L i j
  unfold toeplitzCov
  have hf_int : ∀ m : ℤ, Integrable (fun θ => AddCircle.fourier m θ) ν :=
    fun m => (AddCircle.fourier m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc1 : (∫ θ, (AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ).re ∂ν) =
      (∫ θ, AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ ∂ν).re :=
    Complex.reCLM.integral_comp_comm (hf_int _)
  have hc2 : (∫ θ, (AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ).re ∂ν) =
      (∫ θ, AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ ∂ν).re :=
    Complex.reCLM.integral_comp_comm (hf_int _)
  rw [← hc1, ← hc2]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change (AddCircle.fourier ((j.1 : ℤ) - (i.1 : ℤ)) θ).re =
    (AddCircle.fourier ((i.1 : ℤ) - (j.1 : ℤ)) θ).re
  have hneg_idx : ((j.1 : ℤ) - (i.1 : ℤ)) = -((i.1 : ℤ) - (j.1 : ℤ)) := by omega
  rw [hneg_idx, AddCircle.fourier_neg, Complex.conj_re]

private lemma toeplitzCov_posSemidef (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (L : ℕ) : (toeplitzCov ν L).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (toeplitzCov_isHermitian ν L) fun v => ?_
  have hdot : star v ⬝ᵥ (toeplitzCov ν L *ᵥ v) =
      ∑ i : Fin L, ∑ j : Fin L, v i * toeplitzCov ν L i j * v j := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdot, toeplitzCov_quadForm ν L v]
  exact integral_nonneg fun _ => sq_nonneg _

private lemma toeplitzCov_diag (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (L : ℕ) (k : Fin L) : toeplitzCov ν L k k = 1 := by
  unfold toeplitzCov
  rw [sub_self]
  simp [Measure.real]

private lemma one_add_smul_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((1 : Matrix ι ι ℝ) + c • A).PosDef := by
  have hHerm : ((1 : Matrix ι ι ℝ) + c • A).IsHermitian := by
    ext i j
    have hAij : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), hAij]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx => ?_
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hx_pos : 0 < star x ⬝ᵥ x := by
    obtain ⟨i, hxi⟩ : ∃ i : ι, x i ≠ 0 := by
      by_contra hall
      exact hx (funext fun j => Classical.not_not.mp (fun h => hall ⟨j, h⟩))
    simp only [dotProduct, star_trivial]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hxi⟩
  have hAx_nonneg : 0 ≤ star x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
  linarith [mul_nonneg hc hAx_nonneg]

private lemma isHermitian_one_add_smul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c : ℝ) :
    ((1 : Matrix ι ι ℝ) + c • A).det = ∏ i : ι, (1 + c * hA.eigenvalues i) := by
  let U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hU_orth : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : star U * A * U = Matrix.diagonal hA.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hconj : star U * ((1 : Matrix ι ι ℝ) + c • A) * U =
      Matrix.diagonal (fun i : ι => 1 + c * hA.eigenvalues i) := by
    calc star U * ((1 : Matrix ι ι ℝ) + c • A) * U
        = star U * U + c • (star U * A * U) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + c • Matrix.diagonal hA.eigenvalues := by rw [hU_orth, hdiag]
      _ = Matrix.diagonal (fun i : ι => 1 + c * hA.eigenvalues i) := by
            ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]
  have hdet_conj : (star U * ((1 : Matrix ι ι ℝ) + c • A) * U).det =
      ((1 : Matrix ι ι ℝ) + c • A).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc (star U).det * ((1 : Matrix ι ι ℝ) + c • A).det * U.det
        = ((star U).det * U.det) * ((1 : Matrix ι ι ℝ) + c • A).det := by ring
      _ = (star U * U).det * ((1 : Matrix ι ι ℝ) + c • A).det := by rw [← Matrix.det_mul]
      _ = ((1 : Matrix ι ι ℝ) + c • A).det := by rw [hU_orth, Matrix.det_one, one_mul]
  rw [← hdet_conj, hconj, Matrix.det_diagonal]

private lemma tendsto_one_div_log_det_toeplitz
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L : ℕ => (L : ℝ)⁻¹ * Real.log ((1 : Matrix (Fin L) (Fin L) ℝ) +
      ε⁻¹ • toeplitzCov ν L).det) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ₁ : ℝ := η / 2
  have hδ₁ : 0 < δ₁ := half_pos hη
  obtain ⟨K, x, hx_bound⟩ := exists_neg_freq_poly_lt ν hν_symm hν_sing hε hδ₁
  -- Bound for any `L ≥ 1`:
  -- `0 ≤ L⁻¹ * log det(1 + ε⁻¹ • Σ_L) ≤ (K * log(1 + ε⁻¹)) * L⁻¹ + δ₁`
  have hC_tend : Tendsto (fun L : ℕ => ((K : ℝ) * Real.log (1 + ε⁻¹)) * (L : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hC_tend) (η / 2) (half_pos hη)
  refine ⟨max N₀ 1, fun L hL => ?_⟩
  have hL_ge_one : 1 ≤ L := (le_max_right N₀ 1).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let A : Matrix (Fin L) (Fin L) ℝ := (1 : Matrix (Fin L) (Fin L) ℝ) + ε⁻¹ • toeplitzCov ν L
  have hTC_psd : (toeplitzCov ν L).PosSemidef := toeplitzCov_posSemidef ν L
  have hA_posDef : A.PosDef := one_add_smul_posDef hTC_psd (inv_nonneg.mpr hε.le)
  -- Lower bound: `det A ≥ 1`, so `0 ≤ Real.log A.det`
  have hdet_ge_one : 1 ≤ A.det := by
    dsimp [A]
    rw [isHermitian_one_add_smul_det (toeplitzCov_isHermitian ν L) ε⁻¹]
    exact real_one_le_prod Finset.univ fun i _ => by
      have hlam : 0 ≤ (toeplitzCov_isHermitian ν L).eigenvalues i := hTC_psd.eigenvalues_nonneg i
      nlinarith [inv_pos.mpr hε]
  have hlog_nonneg : 0 ≤ (L : ℝ)⁻¹ * Real.log A.det :=
    mul_nonneg (inv_nonneg.mpr hL_pos.le) (Real.log_nonneg hdet_ge_one)
  -- Upper bound via unit upper-triangular `B`
  let Bf : Fin L → Fin L → ℝ := fun i k =>
    if i = k then 1
    else if K ≤ k.1 then
      if h : i.1 < k.1 ∧ k.1 - (i.1 + 1) < K then
        -x ⟨k.1 - (i.1 + 1), h.2⟩
      else 0
    else 0
  let B : Matrix (Fin L) (Fin L) ℝ := Matrix.of Bf
  have hBf_upper : ∀ {i k : Fin L}, k < i → Bf i k = 0 := by
    intro i k hik
    have hne : i ≠ k := ne_of_gt hik
    have hnot : ¬ (i.1 < k.1 ∧ k.1 - (i.1 + 1) < K) := fun h =>
      not_lt_of_gt hik h.1
    by_cases h1 : K ≤ k.1
    · dsimp only [Bf]; rw [if_neg hne, if_pos h1, dif_neg hnot]
    · dsimp only [Bf]; rw [if_neg hne, if_neg h1]
  have hB_upper : B.IsUpperTriangular := fun i k hik => hBf_upper hik
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hB_upper]
    exact Finset.prod_eq_one fun k _ => by simp [B, Bf]
  have hB_inj : Function.Injective B.mulVec := by
    intro u v huv
    by_contra hne
    let S_ne : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => u i ≠ v i)
    have hex : S_ne.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i_max : Fin L := S_ne.max' hex
    have hi_ne : u i_max ≠ v i_max :=
      (Finset.mem_filter.mp (Finset.max'_mem S_ne hex)).2
    have hgt_eq : ∀ j : Fin L, i_max < j → u j = v j := by
      intro j hj
      by_contra hj_ne
      have hj_mem : j ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
      have hj_le := Finset.le_max' S_ne j hj_mem
      exact not_lt_of_ge hj_le hj
    have hrow := congrFun huv i_max
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply] at hrow
    let S_gt : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => i_max < j)
    let S_le : Finset (Fin L) := Finset.univ.filter (fun j : Fin L => ¬ i_max < j)
    have hsum_u : ∑ j : Fin L, Bf i_max j * u j =
        u i_max + ∑ j ∈ S_gt, Bf i_max j * u j := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin L => i_max < j) (fun j => Bf i_max j * u j)).symm
      rw [hsp, add_comm]
      congr 1
      change ∑ j ∈ S_le, Bf i_max j * u j = u i_max
      rw [Finset.sum_eq_single i_max]
      · simp [Bf]
      · intro j hj hji
        have hle : j ≤ i_max := not_lt.mp (Finset.mem_filter.mp hj).2
        have hlt : j < i_max := lt_of_le_of_ne hle hji
        rw [hBf_upper hlt, zero_mul]
      · intro hnot
        have hmem : i_max ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, lt_irrefl i_max⟩
        exact absurd hmem hnot
    have hsum_v : ∑ j : Fin L, Bf i_max j * v j =
        v i_max + ∑ j ∈ S_gt, Bf i_max j * v j := by
      have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin L => i_max < j) (fun j => Bf i_max j * v j)).symm
      rw [hsp, add_comm]
      congr 1
      change ∑ j ∈ S_le, Bf i_max j * v j = v i_max
      rw [Finset.sum_eq_single i_max]
      · simp [Bf]
      · intro j hj hji
        have hle : j ≤ i_max := not_lt.mp (Finset.mem_filter.mp hj).2
        have hlt : j < i_max := lt_of_le_of_ne hle hji
        rw [hBf_upper hlt, zero_mul]
      · intro hnot
        have hmem : i_max ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ i_max, lt_irrefl i_max⟩
        exact absurd hmem hnot
    have htail_eq :
        (∑ j ∈ S_gt, Bf i_max j * u j) =
        (∑ j ∈ S_gt, Bf i_max j * v j) :=
      Finset.sum_congr rfl fun j hj => by rw [hgt_eq j (Finset.mem_filter.mp hj).2]
    rw [hsum_u, hsum_v, htail_eq] at hrow
    exact hi_ne (add_right_cancel hrow)
  let M : Matrix (Fin L) (Fin L) ℝ := Bᴴ * A * B
  have hM_posDef : M.PosDef := hA_posDef.conjTranspose_mul_mul_same hB_inj
  have hM_det : M.det = A.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose, hB_det, one_mul, mul_one]
  -- Evaluate diagonal entries `M k k`
  have hM_diag_formula : ∀ k : Fin L,
      M k k = (∑ i : Fin L, (Bf i k) ^ 2) +
        ε⁻¹ * ∫ θ : AddCircle (1 : ℝ),
          ‖∑ i : Fin L, (Bf i k : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ‖ ^ 2 ∂ν := by
    intro k
    have hquad := toeplitzCov_quadForm ν L (fun i => Bf i k)
    rw [← hquad]
    dsimp [M, A, B]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, smul_eq_mul]
    trans (∑ i : Fin L, (Bf i k) ^ 2) +
        ε⁻¹ * ∑ i : Fin L, ∑ j : Fin L, Bf i k * toeplitzCov ν L i j * Bf j k
    · calc ∑ i : Fin L, (∑ j : Fin L, Bf j k *
              ((if j = i then 1 else 0) + ε⁻¹ * toeplitzCov ν L j i)) * Bf i k
          = ∑ i : Fin L, ((∑ j : Fin L, if j = i then Bf j k else 0) * Bf i k +
              ε⁻¹ * ∑ j : Fin L, Bf j k * toeplitzCov ν L j i * Bf i k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib, add_mul]
            congr 1
            · congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
            · rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ i : Fin L, (Bf i k) ^ 2) +
              ε⁻¹ * ∑ i : Fin L, ∑ j : Fin L, Bf j k * toeplitzCov ν L j i * Bf i k := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [sq]
        _ = (∑ i : Fin L, (Bf i k) ^ 2) +
              ε⁻¹ * ∑ i : Fin L, ∑ j : Fin L, Bf i k * toeplitzCov ν L i j * Bf j k := by
            congr 2
            rw [Finset.sum_comm]
    · rfl
  have hM_diag_lt : ∀ k : Fin L, k.1 < K → M k k = 1 + ε⁻¹ := by
    intro k hk
    rw [hM_diag_formula k]
    have hBk : ∀ i : Fin L, Bf i k = if i = k then 1 else 0 := by
      intro i
      have hnot : ¬ K ≤ k.1 := not_le_of_gt hk
      by_cases hik : i = k <;> simp [Bf, hik, hnot]
    simp_rw [hBk]
    have hs1 : (∑ i : Fin L, (if i = k then (1 : ℝ) else 0) ^ 2) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    have hs2 : ∀ θ : AddCircle (1 : ℝ),
        (∑ i : Fin L, ((if i = k then (1 : ℝ) else 0 : ℝ) : ℂ) *
          AddCircle.fourier (-(i.1 : ℤ)) θ) =
        AddCircle.fourier (-(k.1 : ℤ)) θ := by
      intro θ
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hs1]
    simp_rw [hs2, AddCircle.fourier_apply, Circle.norm_coe, one_pow]
    rw [integral_const]
    simp [Measure.real]
  have hM_diag_ge : ∀ k : Fin L, K ≤ k.1 → M k k ≤ 1 + δ₁ := by
    intro k hk
    rw [hM_diag_formula k]
    let rowOf : Fin K → Fin L := fun j =>
      ⟨k.1 - (j.1 + 1), by have := j.2; have := k.2; omega⟩
    have hrow_inj : Function.Injective rowOf := by
      intro j₁ j₂ h
      have hv : k.1 - (j₁.1 + 1) = k.1 - (j₂.1 + 1) := congrArg Fin.val h
      have hj1 := j₁.2; have hj2 := j₂.2
      ext; omega
    have hk_not_mem : k ∉ Finset.univ.image rowOf := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      have hv : k.1 - (j.1 + 1) = k.1 := congrArg Fin.val hj
      have hj1 := j.2
      omega
    let S_k : Finset (Fin L) := insert k (Finset.univ.image rowOf)
    have hB_zero_outside : ∀ i : Fin L, i ∉ S_k → Bf i k = 0 := by
      intro i hi_not
      have hik : i ≠ k := fun h => hi_not (h ▸ Finset.mem_insert_self k _)
      have hcond : ¬ (i.1 < k.1 ∧ k.1 - (i.1 + 1) < K) := by
        intro h
        apply hi_not
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k.1 - (i.1 + 1), h.2⟩,
          Finset.mem_univ _, ?_⟩)
        ext
        dsimp [rowOf]
        omega
      dsimp only [Bf]
      rw [if_neg hik, if_pos hk, dif_neg hcond]
    have hB_rowOf : ∀ j : Fin K, Bf (rowOf j) k = -x j := by
      intro j
      have hj1 := j.2
      have hne : rowOf j ≠ k := by
        intro h
        have hv : k.1 - (j.1 + 1) = k.1 := congrArg Fin.val h
        omega
      have hcond : (rowOf j).1 < k.1 ∧ k.1 - ((rowOf j).1 + 1) < K := by
        dsimp [rowOf]; omega
      have hidx : (⟨k.1 - ((rowOf j).1 + 1), hcond.2⟩ : Fin K) = j := by
        ext; dsimp [rowOf]; omega
      dsimp only [Bf]
      rw [if_neg hne, if_pos hk, dif_pos hcond, hidx]
    have hs1 : (∑ i : Fin L, (Bf i k) ^ 2) = 1 + ∑ j : Fin K, (x j) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S_k) (fun i _ hi => by
        rw [hB_zero_outside i hi]; norm_num)]
      rw [Finset.sum_insert hk_not_mem, Finset.sum_image (fun j₁ _ j₂ _ h => hrow_inj h)]
      have hBkk : Bf k k = 1 := by simp [Bf]
      rw [hBkk, one_pow]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB_rowOf j, neg_sq]
    have hs2 : ∀ θ : AddCircle (1 : ℝ),
        ‖∑ i : Fin L, (Bf i k : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ‖ ^ 2 =
        ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2 := by
      intro θ
      have hsum_eq : (∑ i : Fin L, (Bf i k : ℂ) * AddCircle.fourier (-(i.1 : ℤ)) θ) =
          AddCircle.fourier (-(k.1 : ℤ)) θ *
            starRingEnd ℂ ((1 : ℂ) - ∑ j : Fin K,
              (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ) := by
        rw [← Finset.sum_subset (Finset.subset_univ S_k) (fun i _ hi => by
          rw [hB_zero_outside i hi]; simp)]
        rw [Finset.sum_insert hk_not_mem, Finset.sum_image (fun j₁ _ j₂ _ h => hrow_inj h)]
        have hBkk : Bf k k = 1 := by simp [Bf]
        rw [hBkk, Complex.ofReal_one, one_mul, map_sub, map_one, map_sum, mul_sub, mul_one,
          Finset.mul_sum]
        have hterms : ∀ j : Fin K,
            (Bf (rowOf j) k : ℂ) * AddCircle.fourier (-((rowOf j).1 : ℤ)) θ =
              -(AddCircle.fourier (-(k.1 : ℤ)) θ *
                starRingEnd ℂ ((x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ)) := by
          intro j
          have hj1 := j.2
          rw [hB_rowOf j, Complex.ofReal_neg, map_mul, Complex.conj_ofReal,
            ← AddCircle.fourier_neg, neg_neg]
          have hf : AddCircle.fourier (-((rowOf j).1 : ℤ)) θ =
              AddCircle.fourier (-(k.1 : ℤ)) θ * AddCircle.fourier (((j.1 + 1 : ℕ) : ℤ)) θ := by
            rw [← AddCircle.fourier_add]
            have hidx : -((rowOf j).1 : ℤ) = -(k.1 : ℤ) + ((j.1 + 1 : ℕ) : ℤ) := by
              dsimp [rowOf]
              omega
            rw [hidx]
          rw [hf]
          ring
        simp_rw [hterms, Finset.sum_neg_distrib]
        ring
      rw [hsum_eq, norm_mul, RCLike.norm_conj, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    rw [hs1]
    simp_rw [hs2]
    have hdiv : (1 + ∑ j : Fin K, (x j) ^ 2) +
        ε⁻¹ * (∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2 ∂ν) =
        ε⁻¹ * ((∫ θ : AddCircle (1 : ℝ),
          ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2 ∂ν) +
          ε * (1 + ∑ j : Fin K, (x j) ^ 2)) := by
      have hε_ne : ε ≠ 0 := hε.ne'
      field_simp
      ring
    rw [hdiv]
    calc ε⁻¹ * ((∫ θ : AddCircle (1 : ℝ),
            ‖(1 : ℂ) - ∑ j : Fin K, (x j : ℂ) * AddCircle.fourier (-((j.1 + 1 : ℕ) : ℤ)) θ‖ ^ 2 ∂ν) +
            ε * (1 + ∑ j : Fin K, (x j) ^ 2))
        ≤ ε⁻¹ * (ε * (1 + δ₁)) := mul_le_mul_of_nonneg_left hx_bound (inv_nonneg.mpr hε.le)
      _ = 1 + δ₁ := inv_mul_cancel_left₀ hε.ne' (1 + δ₁)
  -- Hadamard bound: `log A.det = log M.det ≤ ∑ k : Fin L, log (M k k)`
  have hlog_det_le : Real.log A.det ≤
      (K : ℝ) * Real.log (1 + ε⁻¹) + (L : ℝ) * δ₁ := by
    have hdet_le := posDef_det_le_prod_diag hM_posDef
    rw [hM_det] at hdet_le
    have hA_det_pos : 0 < A.det := by linarith
    have hlog_prod : Real.log A.det ≤ ∑ k : Fin L, Real.log (M k k) := by
      calc Real.log A.det ≤ Real.log (∏ k : Fin L, M k k) :=
            Real.log_le_log hA_det_pos hdet_le
        _ = ∑ k : Fin L, Real.log (M k k) :=
            Real.log_prod fun k _ => (hM_posDef.diag_pos (i := k)).ne'
    have hterm_le : ∀ k : Fin L,
        Real.log (M k k) ≤
          (if k.1 < K then Real.log (1 + ε⁻¹) else 0) + δ₁ := by
      intro k
      by_cases hk : k.1 < K
      · rw [if_pos hk, hM_diag_lt k hk]
        linarith
      · rw [if_neg hk, zero_add]
        have h1 : M k k ≤ 1 + δ₁ := hM_diag_ge k (not_lt.mp hk)
        have h2 : Real.log (M k k) ≤ Real.log (1 + δ₁) :=
          Real.log_le_log hM_posDef.diag_pos h1
        have h3 : Real.log (1 + δ₁) ≤ δ₁ := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ₁)
          linarith
        exact h2.trans h3
    have hcard_lt_K : ((Finset.univ.filter (fun k : Fin L => k.1 < K)).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (by
        calc (Finset.univ.filter (fun k : Fin L => k.1 < K)).card
            ≤ (Finset.range K).card := by
              refine Finset.card_le_card_of_injOn Fin.val
                (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                (fun k₁ _ k₂ _ h => Fin.ext h)
          _ = K := Finset.card_range K)
    calc Real.log A.det ≤ ∑ k : Fin L, Real.log (M k k) := hlog_prod
      _ ≤ ∑ k : Fin L, ((if k.1 < K then Real.log (1 + ε⁻¹) else 0) + δ₁) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = ((Finset.univ.filter (fun k : Fin L => k.1 < K)).card : ℝ) *
            Real.log (1 + ε⁻¹) + (L : ℝ) * δ₁ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (K : ℝ) * Real.log (1 + ε⁻¹) + (L : ℝ) * δ₁ := by
          have hlog_pos : 0 ≤ Real.log (1 + ε⁻¹) :=
            Real.log_nonneg (by linarith [inv_pos.mpr hε])
          nlinarith
  have hupper : (L : ℝ)⁻¹ * Real.log A.det < η := by
    have hdiv_le : (L : ℝ)⁻¹ * Real.log A.det ≤
        ((K : ℝ) * Real.log (1 + ε⁻¹)) * (L : ℝ)⁻¹ + δ₁ := by
      calc (L : ℝ)⁻¹ * Real.log A.det
          ≤ (L : ℝ)⁻¹ * ((K : ℝ) * Real.log (1 + ε⁻¹) + (L : ℝ) * δ₁) :=
            mul_le_mul_of_nonneg_left hlog_det_le (inv_nonneg.mpr hL_pos.le)
        _ = ((K : ℝ) * Real.log (1 + ε⁻¹)) * (L : ℝ)⁻¹ + δ₁ := by
            have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
            field_simp
    have hN₀_lt := hN₀ L ((le_max_left N₀ 1).trans hL)
    rw [Real.dist_eq, sub_zero] at hN₀_lt
    have h1 : ((K : ℝ) * Real.log (1 + ε⁻¹)) * (L : ℝ)⁻¹ < η / 2 :=
      (le_abs_self _).trans_lt hN₀_lt
    dsimp [δ₁] at hdiv_le
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlog_nonneg]
  exact hupper

/-! ### Tensor power covariance matrix and determinant limit -/

private def tensorCov (ν : Measure (AddCircle (1 : ℝ))) (r L : ℕ) :
    Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ :=
  fun u w => ∏ c : Fin r, toeplitzCov ν L (u c) (w c)

private lemma one_add_smul_tensorCov_det_eq_prod
    (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (r L : ℕ) (c : ℝ) :
    ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det =
      ∏ α : Fin r → Fin L,
        (1 + c * ∏ i : Fin r, (toeplitzCov_isHermitian ν L).eigenvalues (α i)) := by
  let hTC := toeplitzCov_isHermitian ν L
  let U : Matrix (Fin L) (Fin L) ℝ := (hTC.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ)
  have hU_orth : Uᵀ * U = 1 := by
    have h1 : star U * U = 1 := Unitary.coe_star_mul_self hTC.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hU_diag : Uᵀ * (toeplitzCov ν L * U) = Matrix.diagonal hTC.eigenvalues := by
    rw [← Matrix.mul_assoc]
    have h1 : star U * toeplitzCov ν L * U = Matrix.diagonal hTC.eigenvalues := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hTC.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  let W : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ :=
    fun u α => ∏ i : Fin r, U (u i) (α i)
  have hWW : Wᵀ * W = 1 := by
    ext α β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W]
    calc ∑ u : Fin r → Fin L, (∏ i : Fin r, U (u i) (α i)) * (∏ i : Fin r, U (u i) (β i))
        = ∑ u : Fin r → Fin L, ∏ i : Fin r, (U (u i) (α i) * U (u i) (β i)) := by
            refine Finset.sum_congr rfl fun u _ => (Finset.prod_mul_distrib).symm
      _ = ∏ i : Fin r, ∑ k : Fin L, U k (α i) * U k (β i) :=
            (Fintype.prod_sum (fun i k => U k (α i) * U k (β i))).symm
      _ = ∏ i : Fin r, (Uᵀ * U) (α i) (β i) := rfl
      _ = ∏ i : Fin r, (1 : Matrix (Fin L) (Fin L) ℝ) (α i) (β i) := by simp_rw [hU_orth]
      _ = (1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) α β := by
            by_cases hαβ : α = β
            · subst hαβ; simp
            · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hαβ
              rw [Matrix.one_apply_ne hαβ]
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Matrix.one_apply_ne hi₀)
  have hTW : tensorCov ν r L * W =
      fun u β => ∏ i : Fin r, (toeplitzCov ν L * U) (u i) (β i) := by
    ext u β
    simp only [Matrix.mul_apply, tensorCov, W]
    calc ∑ w : Fin r → Fin L,
            (∏ i : Fin r, toeplitzCov ν L (u i) (w i)) * (∏ i : Fin r, U (w i) (β i))
        = ∑ w : Fin r → Fin L, ∏ i : Fin r, (toeplitzCov ν L (u i) (w i) * U (w i) (β i)) := by
            refine Finset.sum_congr rfl fun w _ => (Finset.prod_mul_distrib).symm
      _ = ∏ i : Fin r, ∑ k : Fin L, toeplitzCov ν L (u i) k * U k (β i) :=
            (Fintype.prod_sum (fun i k => toeplitzCov ν L (u i) k * U k (β i))).symm
      _ = ∏ i : Fin r, (toeplitzCov ν L * U) (u i) (β i) := rfl
  have hWTW : Wᵀ * tensorCov ν r L * W =
      Matrix.diagonal (fun α : Fin r → Fin L => ∏ i : Fin r, hTC.eigenvalues (α i)) := by
    rw [Matrix.mul_assoc, hTW]
    ext α β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W]
    calc ∑ u : Fin r → Fin L,
            (∏ i : Fin r, U (u i) (α i)) * (∏ i : Fin r, (toeplitzCov ν L * U) (u i) (β i))
        = ∑ u : Fin r → Fin L, ∏ i : Fin r, (U (u i) (α i) * (toeplitzCov ν L * U) (u i) (β i)) := by
            refine Finset.sum_congr rfl fun u _ => (Finset.prod_mul_distrib).symm
      _ = ∏ i : Fin r, ∑ k : Fin L, U k (α i) * (toeplitzCov ν L * U) k (β i) :=
            (Fintype.prod_sum (fun i k => U k (α i) * (toeplitzCov ν L * U) k (β i))).symm
      _ = ∏ i : Fin r, (Uᵀ * (toeplitzCov ν L * U)) (α i) (β i) := rfl
      _ = ∏ i : Fin r, (Matrix.diagonal hTC.eigenvalues) (α i) (β i) := by simp_rw [hU_diag]
      _ = Matrix.diagonal (fun α' : Fin r → Fin L => ∏ i : Fin r, hTC.eigenvalues (α' i)) α β := by
            by_cases hαβ : α = β
            · subst hαβ; simp
            · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hαβ
              rw [Matrix.diagonal_apply_ne _ hαβ]
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Matrix.diagonal_apply_ne _ hi₀)
  have hconj : Wᵀ * ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L) * W =
      Matrix.diagonal (fun α : Fin r → Fin L => 1 + c * ∏ i : Fin r, hTC.eigenvalues (α i)) := by
    calc Wᵀ * ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L) * W
        = Wᵀ * W + c • (Wᵀ * tensorCov ν r L * W) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 + c • Matrix.diagonal (fun α : Fin r → Fin L => ∏ i : Fin r, hTC.eigenvalues (α i)) := by
            rw [hWW, hWTW]
      _ = Matrix.diagonal (fun α : Fin r → Fin L => 1 + c * ∏ i : Fin r, hTC.eigenvalues (α i)) := by
            ext α β
            by_cases hαβ : α = β
            · subst hαβ; simp
            · simp [Matrix.one_apply_ne hαβ, Matrix.diagonal_apply_ne _ hαβ]
  have hdet_conj :
      (Wᵀ * ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L) * W).det =
        ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc Wᵀ.det * ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det * W.det
        = (Wᵀ.det * W.det) *
            ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det := by ring
      _ = (Wᵀ * W).det *
            ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det := by
            rw [← Matrix.det_mul]
      _ = ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) + c • tensorCov ν r L).det := by
            rw [hWW, Matrix.det_one, one_mul]
  rw [← hdet_conj, hconj, Matrix.det_diagonal]

private lemma one_add_prod_le_prod_one_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∏ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp
  | cons a s ha hs_ne ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
      have hs0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
      have hih : 1 + ∏ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) :=
        ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
      have h1 : 1 + f a * ∏ i ∈ s, f i ≤ (1 + f a) * (1 + ∏ i ∈ s, f i) := by
        nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_left hih (by linarith))

private lemma card_exists_coord_mem_le {r L : ℕ} (S : Finset (Fin L)) :
    (Finset.univ.filter (fun α : Fin r → Fin L => ∃ i : Fin r, α i ∈ S)).card ≤
      r * L ^ (r - 1) * S.card := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
  have hsub : (Finset.univ.filter (fun α : Fin r → Fin L => ∃ i : Fin r, α i ∈ S)) ⊆
      Finset.univ.biUnion (fun i : Fin r => Finset.univ.filter (fun α : Fin r → Fin L => α i ∈ S)) := by
    intro α hα
    rcases (Finset.mem_filter.mp hα).2 with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hi⟩⟩
  have hfiber : ∀ i : Fin r,
      (Finset.univ.filter (fun α : Fin r → Fin L => α i ∈ S)).card = S.card * L ^ (r - 1) := by
    intro i
    let e : {α : Fin r → Fin L // α i ∈ S} ≃ (S × ({j : Fin r // j ≠ i} → Fin L)) :=
      { toFun := fun α => (⟨α.1 i, α.2⟩, fun j => α.1 j.1)
        invFun := fun p => ⟨fun j => if h : j = i then p.1.1 else p.2 ⟨j, h⟩,
          by simp⟩
        left_inv := fun α => by
          ext j
          dsimp only
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun p =>
          Prod.ext (Subtype.ext (by dsimp; rw [dif_pos rfl]))
            (funext fun j => by dsimp; rw [dif_neg j.2]) }
    have hcard_compl : Fintype.card ({j : Fin r // j ≠ i}) = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have h1 : (Finset.univ.filter (fun α : Fin r → Fin L => α i ∈ S)).card =
        Fintype.card {α : Fin r → Fin L // α i ∈ S} := by
      rw [Fintype.card_subtype]
    rw [h1, Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, hcard_compl]
  calc (Finset.univ.filter (fun α : Fin r → Fin L => ∃ i : Fin r, α i ∈ S)).card
      ≤ (Finset.univ.biUnion (fun i : Fin r =>
          Finset.univ.filter (fun α : Fin r → Fin L => α i ∈ S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin r, (Finset.univ.filter (fun α : Fin r → Fin L => α i ∈ S)).card :=
        Finset.card_biUnion_le
    _ = ∑ _i : Fin r, (S.card * L ^ (r - 1)) :=
        Finset.sum_congr rfl fun i _ => hfiber i
    _ = r * L ^ (r - 1) * S.card := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        ring

private lemma sum_coord_apply_fin_pi {r L : ℕ} (hr : 1 ≤ r) (f : Fin L → ℝ) :
    ∑ α : Fin r → Fin L, ∑ i : Fin r, f (α i) =
      (r : ℝ) * ((L : ℝ) ^ (r - 1)) * ∑ k : Fin L, f k := by
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin r,
      ∑ α : Fin r → Fin L, f (α i) = ((L : ℝ) ^ (r - 1)) * ∑ k : Fin L, f k := by
    intro i
    let e : (Fin r → Fin L) ≃ (Fin L × ({j : Fin r // j ≠ i} → Fin L)) :=
      { toFun := fun α => (α i, fun j => α j.1)
        invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
        left_inv := fun α => by
          ext j; dsimp; split_ifs with h <;> [subst h; skip] <;> rfl
        right_inv := fun p =>
          Prod.ext (by dsimp; rw [dif_pos rfl])
            (funext fun j => by dsimp; rw [dif_neg j.2]) }
    have hsum_e : ∑ α : Fin r → Fin L, f (α i) =
        ∑ k : Fin L, ∑ _g : ({j : Fin r // j ≠ i} → Fin L), f k :=
      (Fintype.sum_equiv e (fun α => f (α i)) (fun p => f p.1) (fun _ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hsum_e]
    have hcard_compl : Fintype.card ({j : Fin r // j ≠ i}) = r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      hcard_compl, nsmul_eq_mul]
    push_cast
    rw [← Finset.mul_sum]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma tendsto_one_div_log_det_tensor
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    Tendsto (fun L : ℕ => ((L ^ r : ℕ) : ℝ)⁻¹ *
      Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
        ε⁻¹ • tensorCov ν r L).det) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose `δ₀ ∈ (0, 1]` small enough that `Real.log (1 + ε⁻¹ * δ₀ ^ r) ≤ η / 2`
  -- Since `log (1 + x) ≤ x` and `δ₀ ^ r ≤ δ₀` for `δ₀ ∈ (0, 1]` (`r ≥ 1`),
  -- `δ₀ = min 1 (ε * (η / 2))` gives `ε⁻¹ * δ₀ ^ r ≤ ε⁻¹ * δ₀ ≤ η / 2`!
  let δ₀ : ℝ := min 1 (ε * (η / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (mul_pos hε_pos (half_pos hη))
  have hδ₀_le_one : δ₀ ≤ 1 := min_le_left _ _
  have hlog_δ₀_le : Real.log (1 + ε⁻¹ * δ₀ ^ r) ≤ η / 2 := by
    have hpow_le : δ₀ ^ r ≤ δ₀ := by
      simpa using pow_le_pow_of_le_one hδ₀_pos.le hδ₀_le_one hr
    have h1 : ε⁻¹ * δ₀ ^ r ≤ η / 2 := by
      calc ε⁻¹ * δ₀ ^ r ≤ ε⁻¹ * δ₀ := mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hε_pos.le)
        _ ≤ ε⁻¹ * (ε * (η / 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right 1 _) (inv_nonneg.mpr hε_pos.le)
        _ = η / 2 := inv_mul_cancel_left₀ hε_pos.ne' (η / 2)
    have h2 : Real.log (1 + ε⁻¹ * δ₀ ^ r) ≤ ε⁻¹ * δ₀ ^ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ε⁻¹ * δ₀ ^ r)
      linarith
    exact h2.trans h1
  -- Use `1`-D Toeplitz limit at `ε' = 1`:
  have h1D := tendsto_one_div_log_det_toeplitz ν hν_symm hν_sing zero_lt_one
  let K_mult : ℝ := (r : ℝ) * Real.log (ε⁻¹) / Real.log (1 + δ₀) + (r : ℝ)
  have hlog1δ₀_pos : 0 < Real.log (1 + δ₀) := Real.log_pos (by linarith)
  have hlog_εinv_nonneg : 0 ≤ Real.log (ε⁻¹) :=
    Real.log_nonneg (one_le_inv₀ hε_pos |>.mpr hε_le)
  have hK_mult_pos : 0 < K_mult := by
    dsimp [K_mult]
    have h1 : 0 ≤ (r : ℝ) * Real.log (ε⁻¹) / Real.log (1 + δ₀) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg r) hlog_εinv_nonneg) hlog1δ₀_pos.le
    have h2 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h1D) ((η / 2) / K_mult)
    (div_pos (half_pos hη) hK_mult_pos)
  refine ⟨max N₀ 1, fun L hL => ?_⟩
  have hL_ge_one : 1 ≤ L := (le_max_right N₀ 1).trans hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hLr_pos : (0 : ℝ) < ((L ^ r : ℕ) : ℝ) := by
    push_cast; exact pow_pos hL_pos r
  let hTC := toeplitzCov_isHermitian ν L
  have hTC_psd := toeplitzCov_posSemidef ν L
  let lam : Fin L → ℝ := hTC.eigenvalues
  have hlam_nonneg : ∀ k : Fin L, 0 ≤ lam k := fun k => hTC_psd.eigenvalues_nonneg k
  have hdet_eq := one_add_smul_tensorCov_det_eq_prod ν r L ε⁻¹
  have hdet_pos : 0 < ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
      ε⁻¹ • tensorCov ν r L).det := by
    rw [hdet_eq]
    exact Finset.prod_pos fun α _ => by
      have hp : 0 ≤ ∏ i : Fin r, lam (α i) := Finset.prod_nonneg fun i _ => hlam_nonneg (α i)
      have := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp
      linarith
  have hdet_ge_one : 1 ≤ ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
      ε⁻¹ • tensorCov ν r L).det := by
    rw [hdet_eq]
    exact real_one_le_prod Finset.univ fun α _ => by
      have hp : 0 ≤ ∏ i : Fin r, lam (α i) := Finset.prod_nonneg fun i _ => hlam_nonneg (α i)
      have := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp
      linarith
  have hnonneg : 0 ≤ ((L ^ r : ℕ) : ℝ)⁻¹ *
      Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
        ε⁻¹ • tensorCov ν r L).det :=
    mul_nonneg (inv_nonneg.mpr hLr_pos.le) (Real.log_nonneg hdet_ge_one)
  -- Express `log det` as sum over `α : Fin r → Fin L`
  have hlog_sum : Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
      ε⁻¹ • tensorCov ν r L).det =
      ∑ α : Fin r → Fin L, Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i)) := by
    rw [hdet_eq, Real.log_prod]
    intro α _
    have hp : 0 ≤ ∏ i : Fin r, lam (α i) := Finset.prod_nonneg fun i _ => hlam_nonneg (α i)
    have := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp
    linarith
  -- Also `log det(1 + Σ_L) = ∑ k : Fin L, log (1 + lam k)`
  let D1 : ℝ := Real.log ((1 : Matrix (Fin L) (Fin L) ℝ) + (1 : ℝ) • toeplitzCov ν L).det
  have hD1_eq : D1 = ∑ k : Fin L, Real.log (1 + lam k) := by
    dsimp [D1, lam]
    rw [isHermitian_one_add_smul_det hTC 1, Real.log_prod]
    · refine Finset.sum_congr rfl fun k _ => by ring_nf
    · intro k _; linarith [hlam_nonneg k]
  -- Split `α : Fin r → Fin L` according to whether `∃ i, δ₀ < lam (α i)`
  let S_bad : Finset (Fin L) := Finset.univ.filter (fun k : Fin L => δ₀ < lam k)
  have hS_bad_card : (S_bad.card : ℝ) ≤ D1 / Real.log (1 + δ₀) := by
    rw [le_div_iff₀ hlog1δ₀_pos, hD1_eq]
    calc (S_bad.card : ℝ) * Real.log (1 + δ₀)
        = ∑ _k ∈ S_bad, Real.log (1 + δ₀) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S_bad, Real.log (1 + lam k) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hlt : δ₀ < lam k := (Finset.mem_filter.mp hk).2
            exact Real.log_le_log (by linarith) (by linarith)
      _ ≤ ∑ k : Fin L, Real.log (1 + lam k) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun k =>
              Real.log_nonneg (by linarith [hlam_nonneg k])
  have hterm_split : ∀ α : Fin r → Fin L,
      Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i)) ≤
        Real.log (1 + ε⁻¹ * δ₀ ^ r) +
          (if ∃ i : Fin r, α i ∈ S_bad then Real.log (ε⁻¹) else 0) +
          ∑ i : Fin r, Real.log (1 + lam (α i)) := by
    intro α
    have hsum_nonneg : 0 ≤ ∑ i : Fin r, Real.log (1 + lam (α i)) :=
      Finset.sum_nonneg fun i _ => Real.log_nonneg (by linarith [hlam_nonneg (α i)])
    have hlogδ_nonneg : 0 ≤ Real.log (1 + ε⁻¹ * δ₀ ^ r) := by
      have hp : 0 ≤ δ₀ ^ r := pow_nonneg hδ₀_pos.le r
      have hm := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp
      exact Real.log_nonneg (by linarith)
    by_cases hbad : ∃ i : Fin r, α i ∈ S_bad
    · rw [if_pos hbad]
      have hεinv_ge_one : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le
      have huniv_ne : (Finset.univ : Finset (Fin r)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
      have hprod_le : 1 + ε⁻¹ * ∏ i : Fin r, lam (α i) ≤
          ε⁻¹ * ∏ i : Fin r, (1 + lam (α i)) := by
        calc 1 + ε⁻¹ * ∏ i : Fin r, lam (α i)
            ≤ ε⁻¹ + ε⁻¹ * ∏ i : Fin r, lam (α i) := by linarith
          _ = ε⁻¹ * (1 + ∏ i : Fin r, lam (α i)) := by ring
          _ ≤ ε⁻¹ * ∏ i : Fin r, (1 + lam (α i)) :=
              mul_le_mul_of_nonneg_left
                (one_add_prod_le_prod_one_add huniv_ne fun i _ => hlam_nonneg (α i))
                (inv_nonneg.mpr hε_pos.le)
      have hp0 : 0 ≤ ∏ i : Fin r, lam (α i) :=
        Finset.prod_nonneg fun i _ => hlam_nonneg (α i)
      have hpos_lhs : 0 < 1 + ε⁻¹ * ∏ i : Fin r, lam (α i) := by
        have := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp0; linarith
      have hprod_pos : 0 < ∏ i : Fin r, (1 + lam (α i)) :=
        Finset.prod_pos fun i _ => by linarith [hlam_nonneg (α i)]
      have hlog_le : Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i)) ≤
          Real.log (ε⁻¹) + ∑ i : Fin r, Real.log (1 + lam (α i)) := by
        calc Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i))
            ≤ Real.log (ε⁻¹ * ∏ i : Fin r, (1 + lam (α i))) :=
              Real.log_le_log hpos_lhs hprod_le
          _ = Real.log (ε⁻¹) + Real.log (∏ i : Fin r, (1 + lam (α i))) :=
              Real.log_mul (inv_pos.mpr hε_pos).ne' hprod_pos.ne'
          _ = Real.log (ε⁻¹) + ∑ i : Fin r, Real.log (1 + lam (α i)) := by
              rw [Real.log_prod fun i _ => by linarith [hlam_nonneg (α i)]]
      linarith
    · rw [if_neg hbad, add_zero]
      have hall_le : ∀ i : Fin r, lam (α i) ≤ δ₀ := by
        intro i
        by_contra hgt
        exact hbad ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩⟩
      have hprod_le : ∏ i : Fin r, lam (α i) ≤ δ₀ ^ r := by
        calc ∏ i : Fin r, lam (α i)
            ≤ ∏ _i : Fin r, δ₀ :=
              real_prod_le_prod Finset.univ (fun i _ => hlam_nonneg (α i)) (fun i _ => hall_le i)
          _ = δ₀ ^ r := by simp
      have hp0 : 0 ≤ ∏ i : Fin r, lam (α i) :=
        Finset.prod_nonneg fun i _ => hlam_nonneg (α i)
      have hpos_lhs : 0 < 1 + ε⁻¹ * ∏ i : Fin r, lam (α i) := by
        have := mul_nonneg (inv_nonneg.mpr hε_pos.le) hp0; linarith
      have hlog_le : Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i)) ≤
          Real.log (1 + ε⁻¹ * δ₀ ^ r) :=
        Real.log_le_log hpos_lhs (by
          have := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hε_pos.le)
          linarith)
      linarith
  have hsum_bound : Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
      ε⁻¹ • tensorCov ν r L).det ≤
      ((L : ℝ) ^ r) * Real.log (1 + ε⁻¹ * δ₀ ^ r) +
        ((L : ℝ) ^ (r - 1)) * K_mult * D1 := by
    rw [hlog_sum]
    calc ∑ α : Fin r → Fin L, Real.log (1 + ε⁻¹ * ∏ i : Fin r, lam (α i))
        ≤ ∑ α : Fin r → Fin L,
            (Real.log (1 + ε⁻¹ * δ₀ ^ r) +
              (if ∃ i : Fin r, α i ∈ S_bad then Real.log (ε⁻¹) else 0) +
              ∑ i : Fin r, Real.log (1 + lam (α i))) :=
          Finset.sum_le_sum fun α _ => hterm_split α
      _ = ((L : ℝ) ^ r) * Real.log (1 + ε⁻¹ * δ₀ ^ r) +
            ((Finset.univ.filter (fun α : Fin r → Fin L => ∃ i : Fin r, α i ∈ S_bad)).card : ℝ) *
              Real.log (ε⁻¹) +
            (r : ℝ) * ((L : ℝ) ^ (r - 1)) * D1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_coord_apply_fin_pi hr (fun k => Real.log (1 + lam k)), ← hD1_eq,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul]
          push_cast
          rfl
      _ ≤ ((L : ℝ) ^ r) * Real.log (1 + ε⁻¹ * δ₀ ^ r) +
            ((r : ℝ) * ((L : ℝ) ^ (r - 1)) * (D1 / Real.log (1 + δ₀))) * Real.log (ε⁻¹) +
            (r : ℝ) * ((L : ℝ) ^ (r - 1)) * D1 := by
          have hcard_le : ((Finset.univ.filter (fun α : Fin r → Fin L =>
              ∃ i : Fin r, α i ∈ S_bad)).card : ℝ) ≤
              (r : ℝ) * ((L : ℝ) ^ (r - 1)) * (S_bad.card : ℝ) := by
            exact_mod_cast card_exists_coord_mem_le S_bad
          have h1 : ((Finset.univ.filter (fun α : Fin r → Fin L =>
              ∃ i : Fin r, α i ∈ S_bad)).card : ℝ) * Real.log (ε⁻¹) ≤
              ((r : ℝ) * ((L : ℝ) ^ (r - 1)) * (D1 / Real.log (1 + δ₀))) * Real.log (ε⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_εinv_nonneg
            calc ((Finset.univ.filter (fun α : Fin r → Fin L =>
                  ∃ i : Fin r, α i ∈ S_bad)).card : ℝ)
                ≤ (r : ℝ) * ((L : ℝ) ^ (r - 1)) * (S_bad.card : ℝ) := hcard_le
              _ ≤ (r : ℝ) * ((L : ℝ) ^ (r - 1)) * (D1 / Real.log (1 + δ₀)) :=
                  mul_le_mul_of_nonneg_left hS_bad_card (by positivity)
          linarith
      _ = ((L : ℝ) ^ r) * Real.log (1 + ε⁻¹ * δ₀ ^ r) +
            ((L : ℝ) ^ (r - 1)) * K_mult * D1 := by
          dsimp [K_mult]; ring
  -- Divide by `L ^ r = L ^ (r - 1) * L`
  have hpow_split : ((L ^ r : ℕ) : ℝ) = ((L : ℝ) ^ (r - 1)) * (L : ℝ) := by
    push_cast
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hdiv_le : ((L ^ r : ℕ) : ℝ)⁻¹ *
      Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
        ε⁻¹ • tensorCov ν r L).det ≤
      Real.log (1 + ε⁻¹ * δ₀ ^ r) + K_mult * ((L : ℝ)⁻¹ * D1) := by
    calc ((L ^ r : ℕ) : ℝ)⁻¹ *
          Real.log ((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
            ε⁻¹ • tensorCov ν r L).det
        ≤ ((L ^ r : ℕ) : ℝ)⁻¹ *
            (((L : ℝ) ^ r) * Real.log (1 + ε⁻¹ * δ₀ ^ r) +
              ((L : ℝ) ^ (r - 1)) * K_mult * D1) :=
          mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hLr_pos.le)
      _ = Real.log (1 + ε⁻¹ * δ₀ ^ r) + K_mult * ((L : ℝ)⁻¹ * D1) := by
          have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
          have hLr1_ne : (L : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hL_ne
          have hLr_eq : ((L ^ r : ℕ) : ℝ) = (L : ℝ) ^ r := by push_cast; rfl
          rw [mul_add, hLr_eq, inv_mul_cancel_left₀ (pow_ne_zero r hL_ne)]
          congr 1
          rw [← hLr_eq, hpow_split]
          field_simp
  have hN₀_lt := hN₀ L ((le_max_left N₀ 1).trans hL)
  rw [Real.dist_eq, sub_zero] at hN₀_lt
  have h1D_lt : (L : ℝ)⁻¹ * D1 < (η / 2) / K_mult := by
    dsimp [D1]
    have hinv1 : (1 : ℝ)⁻¹ = (1 : ℝ) := inv_one
    rw [← hinv1]
    exact (le_abs_self _).trans_lt hN₀_lt
  have hK_lt : K_mult * ((L : ℝ)⁻¹ * D1) < η / 2 := by
    calc K_mult * ((L : ℝ)⁻¹ * D1)
        < K_mult * ((η / 2) / K_mult) := mul_lt_mul_of_pos_left h1D_lt hK_mult_pos
      _ = η / 2 := mul_div_cancel₀ _ hK_mult_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-! ## Section C: Gaussian smoothing, mutual information bound, and zero `ℤ^r`-entropy -/

open scoped NNReal

private lemma negMulLog_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 2 * Real.sqrt x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · let s : ℝ := Real.sqrt x
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
    have hs_sq : s * s = x := Real.mul_self_sqrt hx
    have hlog_inv : Real.log (s⁻¹) ≤ s⁻¹ :=
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)).trans (by linarith)
    have hlog_x : Real.log x = -2 * Real.log (s⁻¹) := by
      rw [← hs_sq, Real.log_mul hs_pos.ne' hs_pos.ne', Real.log_inv]
      ring
    unfold Real.negMulLog
    rw [hlog_x, ← hs_sq, Real.sqrt_mul_self hs_pos.le]
    have heq : -(s * s) * (-2 * Real.log (s⁻¹)) = (2 * s * s) * Real.log (s⁻¹) := by ring
    rw [heq]
    have hmul : (2 * s * s) * Real.log (s⁻¹) ≤ (2 * s * s) * s⁻¹ :=
      mul_le_mul_of_nonneg_left hlog_inv (by positivity)
    have hcancel : (2 * s * s) * s⁻¹ = 2 * s := by
      have hs_ne : s ≠ 0 := hs_pos.ne'
      field_simp
    linarith

private lemma negMulLog_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.negMulLog (1 - t) ≤ t := by
  by_cases h1 : t = 1
  · subst h1; simp
  · have hpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h1)
    have hlog : Real.log ((1 - t)⁻¹) ≤ (1 - t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    unfold Real.negMulLog
    have hinv : -Real.log (1 - t) = Real.log ((1 - t)⁻¹) := (Real.log_inv (1 - t)).symm
    have hmul : (1 - t) * Real.log ((1 - t)⁻¹) ≤ (1 - t) * ((1 - t)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog hpos.le
    have hcancel : (1 - t) * ((1 - t)⁻¹ - 1) = t := by
      have hne : 1 - t ≠ 0 := hpos.ne'
      field_simp
      ring
    have heq : -(1 - t) * Real.log (1 - t) = (1 - t) * Real.log ((1 - t)⁻¹) := by
      rw [← hinv]; ring
    linarith

private lemma twoPart_discCondEntropy_le_of_symmDiff
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E D : Set Ω} (hE : MeasurableSet E) (hD : MeasurableSet D)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hdiff : (μ (symmDiff E D)).toReal ≤ δ) :
    discCondEntropy μ (twoPartOfSet E hE) (twoPartOfSet D hD) ≤
      2 * (δ + 2 * Real.sqrt δ) := by
  let PE := twoPartOfSet E hE
  let PD := twoPartOfSet D hD
  have hatom_bound : ∀ B : Set Ω, MeasurableSet B →
      ∀ A1 A2 : Set Ω, MeasurableSet A1 → MeasurableSet A2 →
      A1 ∪ A2 = Set.univ → Disjoint A1 A2 →
      (μ (A2 ∩ B)).toReal ≤ δ →
      (μ B).toReal *
        (Real.negMulLog (if (μ B).toReal = 0 then 0 else (μ (A1 ∩ B)).toReal / (μ B).toReal) +
         Real.negMulLog (if (μ B).toReal = 0 then 0 else (μ (A2 ∩ B)).toReal / (μ B).toReal))
      ≤ δ + 2 * Real.sqrt δ := by
    intro B hB A1 A2 hA1 hA2 hcov hdisj ha2_le
    set q : ℝ := (μ B).toReal
    have hsqrt_nonneg : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
    by_cases hq : q = 0
    · simp [hq]; linarith
    · have hq_pos : 0 < q := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq)
      have hq_le_one : q ≤ 1 := by
        have hle : μ B ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        rw [measure_univ] at hle
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      simp only [hq, ↓reduceIte]
      set a : ℝ := (μ (A2 ∩ B)).toReal
      have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
      have haq : a ≤ q := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
      have hsum_ab : (μ (A1 ∩ B)).toReal + a = q := by
        have hunion : (A1 ∩ B) ∪ (A2 ∩ B) = B := by
          rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
        have hdisjB : Disjoint (A1 ∩ B) (A2 ∩ B) :=
          hdisj.mono Set.inter_subset_left Set.inter_subset_left
        have hm : μ B = μ (A1 ∩ B) + μ (A2 ∩ B) := by
          conv_lhs => rw [← hunion]
          exact measure_union hdisjB (hA2.inter hB)
        dsimp [q, a]
        rw [hm, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      have h1_eq : (μ (A1 ∩ B)).toReal / q = 1 - a / q := by
        have : (μ (A1 ∩ B)).toReal = q - a := by linarith
        rw [this, sub_div, div_self hq]
      rw [h1_eq, mul_add]
      have hterm1 : q * Real.negMulLog (1 - a / q) ≤ δ := by
        have ht0 : 0 ≤ a / q := div_nonneg ha0 hq_pos.le
        have ht1 : a / q ≤ 1 := (div_le_one hq_pos).mpr haq
        calc q * Real.negMulLog (1 - a / q)
            ≤ q * (a / q) := mul_le_mul_of_nonneg_left (negMulLog_one_sub_le ht0 ht1) hq_pos.le
          _ = a := mul_div_cancel₀ a hq
          _ ≤ δ := ha2_le
      have hterm2 : q * Real.negMulLog (a / q) ≤ 2 * Real.sqrt δ := by
        have hmul_eq := Real.negMulLog_mul q (a / q)
        rw [mul_div_cancel₀ a hq] at hmul_eq
        have hnonneg_extra : 0 ≤ (a / q) * Real.negMulLog q :=
          mul_nonneg (div_nonneg ha0 hq_pos.le) (Real.negMulLog_nonneg hq_pos.le hq_le_one)
        have hle_a : q * Real.negMulLog (a / q) ≤ Real.negMulLog a := by linarith
        exact hle_a.trans ((negMulLog_le_two_sqrt ha0).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha2_le) zero_le_two))
      linarith
  rw [discCondEntropy_eq_weighted]
  change ∑ j : Fin 2, (μ (PD.parts j)).toReal *
    ∑ i : Fin 2, Real.negMulLog (if (μ (PD.parts j)).toReal = 0 then 0
      else (μ (PE.parts i ∩ PD.parts j)).toReal / (μ (PD.parts j)).toReal) ≤ _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hPE0 : PE.parts (0 : Fin 2) = E := rfl
  have hPE1 : PE.parts (1 : Fin 2) = Eᶜ := rfl
  have hPD0 : PD.parts (0 : Fin 2) = D := rfl
  have hPD1 : PD.parts (1 : Fin 2) = Dᶜ := rfl
  rw [hPE0, hPE1, hPD0, hPD1]
  have hsub0 : Eᶜ ∩ D ⊆ symmDiff E D := by
    intro x hx; exact Or.inr ⟨hx.2, hx.1⟩
  have hsub1 : E ∩ Dᶜ ⊆ symmDiff E D := by
    intro x hx; exact Or.inl ⟨hx.1, hx.2⟩
  have hb0 := hatom_bound D hD E Eᶜ hE hE.compl (Set.union_compl_self E) disjoint_compl_right
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub0)).trans hdiff)
  have hb1 := hatom_bound Dᶜ hD.compl Eᶜ E hE.compl hE (Set.compl_union_self E) disjoint_compl_left
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub1)).trans hdiff)
  rw [add_comm (Real.negMulLog (if (μ Dᶜ).toReal = 0 then 0 else (μ (E ∩ Dᶜ)).toReal / (μ Dᶜ).toReal))]
  linarith

private def pullPartition {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
    (Q : MeasPartition mY) {f : X → Y} (hf : Measurable f) : MeasPartition mX where
  n := Q.n
  parts i := f ⁻¹' Q.parts i
  meas i := hf (Q.meas i)
  disj _ _ hij := (Q.disj hij).preimage f
  cover := by rw [← Set.preimage_iUnion, Q.cover, Set.preimage_univ]

private lemma measPartition_eq_of_parts_eq {X : Type*} {mX : MeasurableSpace X}
    {P Q : MeasPartition mX} (hn : P.n = Q.n)
    (hparts : ∀ i : Fin P.n, P.parts i = Q.parts (Fin.cast hn i)) : P = Q := by
  cases P with
  | mk nP partsP measP disjP coverP =>
    cases Q with
    | mk nQ partsQ measQ disjQ coverQ =>
      dsimp only at hn hparts
      subst hn
      have hp : partsP = partsQ := funext fun i => hparts i
      subst hp
      rfl

private lemma shannonEntropy_map_eq {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] (μ : Measure Ω) {f : Ω → Ω'} (hf : Measurable f)
    (P : MeasPartition mΩ') :
    shannonEntropy (μ.map f) P = shannonEntropy μ (pullPartition P hf) := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Measure.map_apply hf (P.meas i)]
  rfl

private lemma discCondEntropy_map_eq {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ' : MeasurableSpace Ω'] (μ : Measure Ω) {f : Ω → Ω'} (hf : Measurable f)
    (A B : MeasPartition mΩ') :
    discCondEntropy (μ.map f) A B =
      discCondEntropy μ (pullPartition A hf) (pullPartition B hf) := by
  unfold discCondEntropy
  rw [shannonEntropy_map_eq μ hf (A.join B), shannonEntropy_map_eq μ hf B]
  have hjoin : pullPartition (A.join B) hf = (pullPartition A hf).join (pullPartition B hf) :=
    measPartition_eq_of_parts_eq rfl fun _ => rfl
  rw [hjoin]

/-- Universal 1D Gaussian ray smoothing conditional entropy `H({X ≤ q} | {X + Y_ε ≤ q})`
under `(X, Y_ε) ~ N(0, 1) ⊗ N(0, vε)`. -/
private def raySmoothCondEnt (q : ℝ) (vε : ℝ≥0) : ℝ :=
  discCondEntropy ((gaussianReal 0 1).prod (gaussianReal 0 vε))
    (twoPartOfSet {p : ℝ × ℝ | p.1 ≤ q} (measurableSet_le measurable_fst measurable_const))
    (twoPartOfSet {p : ℝ × ℝ | p.1 + p.2 ≤ q}
      (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))

private lemma tendsto_raySmoothCondEnt_zero (q : ℝ) :
    Tendsto (fun m : ℕ => raySmoothCondEnt q ⟨((m + 1 : ℕ) : ℝ)⁻¹, by positivity⟩)
      atTop (𝓝 0) := by
  let P₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let A₀_set : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ q}
  have hA₀_meas : MeasurableSet A₀_set := measurableSet_le measurable_fst measurable_const
  let c_m : ℕ → ℝ := fun m => Real.sqrt (((m + 1 : ℕ) : ℝ)⁻¹)
  let D_set : ℕ → Set (ℝ × ℝ) := fun m => {p : ℝ × ℝ | p.1 + c_m m * p.2 ≤ q}
  have hD_meas : ∀ m : ℕ, MeasurableSet (D_set m) := fun m =>
    measurableSet_le (measurable_fst.add (measurable_const.mul measurable_snd)) measurable_const
  have h_eq_P₀ : ∀ m : ℕ,
      raySmoothCondEnt q ⟨((m + 1 : ℕ) : ℝ)⁻¹, by positivity⟩ =
        discCondEntropy P₀ (twoPartOfSet A₀_set hA₀_meas) (twoPartOfSet (D_set m) (hD_meas m)) := by
    intro m
    let φ : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun y : ℝ => c_m m * y)
    have hφ_meas : Measurable φ := measurable_id.prodMap (measurable_const_mul (c_m m))
    have hmap_P₀ : P₀.map φ =
        (gaussianReal 0 1).prod (gaussianReal 0 ⟨((m + 1 : ℕ) : ℝ)⁻¹, by positivity⟩) := by
      have hprod : P₀.map φ = ((gaussianReal 0 1).map id).prod
          ((gaussianReal 0 1).map (fun y => c_m m * y)) :=
        (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1) measurable_id
          (measurable_const_mul (c_m m))).symm
      rw [hprod, Measure.map_id, gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 2
      ext
      dsimp [c_m]
      exact Real.sq_sqrt (by positivity)
    unfold raySmoothCondEnt
    rw [← hmap_P₀, discCondEntropy_map_eq P₀ hφ_meas]
    congr 1
    · exact measPartition_eq_of_parts_eq rfl fun i => by fin_cases i <;> rfl
    · exact measPartition_eq_of_parts_eq rfl fun i => by fin_cases i <;> rfl
  let F_set : ℕ → Set (ℝ × ℝ) := fun m => {p : ℝ × ℝ | |p.1 - q| ≤ c_m m * |p.2|}
  have hF_meas : ∀ m : ℕ, MeasurableSet (F_set m) := fun m =>
    measurableSet_le ((measurable_fst.sub measurable_const).norm)
      (measurable_const.mul measurable_snd.norm)
  have hsub_F : ∀ m : ℕ, symmDiff A₀_set (D_set m) ⊆ F_set m := by
    intro m p hp
    have hcm_nonneg : 0 ≤ c_m m := Real.sqrt_nonneg _
    have habs_prod : |c_m m * p.2| = c_m m * |p.2| := by
      rw [abs_mul, abs_of_nonneg hcm_nonneg]
    simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      A₀_set, D_set, F_set, Set.mem_setOf_eq, not_le] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · rw [abs_of_nonpos (by linarith), ← habs_prod]
      linarith [(le_abs_self (c_m m * p.2))]
    · rw [abs_of_nonneg (by linarith), ← habs_prod]
      linarith [(neg_le_abs (c_m m * p.2))]
  have hF_anti : Antitone F_set := by
    intro m₁ m₂ hm p hp
    simp only [F_set, Set.mem_setOf_eq] at hp ⊢
    have hle_inv : (((m₂ + 1 : ℕ) : ℝ)⁻¹) ≤ (((m₁ + 1 : ℕ) : ℝ)⁻¹) :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hle_c : c_m m₂ ≤ c_m m₁ := Real.sqrt_le_sqrt hle_inv
    exact hp.trans (mul_le_mul_of_nonneg_right hle_c (abs_nonneg p.2))
  have hF_inter : (⋂ m : ℕ, F_set m) = ({q} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_iInter, F_set, Set.mem_setOf_eq, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true]
    constructor
    · intro hall
      by_contra hne
      have hpos : 0 < |p.1 - q| := abs_pos.mpr (sub_ne_zero.mpr hne)
      by_cases hy : p.2 = 0
      · have h0 := hall 0
        simp [hy] at h0
        exact hne (sub_eq_zero.mp h0)
      · have hy_pos : 0 < |p.2| := abs_pos.mpr hy
        obtain ⟨M, hM⟩ := exists_nat_gt ((|p.2| / |p.1 - q|) ^ 2)
        have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlt_sq : (|p.2| / |p.1 - q|) ^ 2 < ((M + 1 : ℕ) : ℝ) := by
          have : (M : ℝ) < ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact hM.trans this
        have hcm_lt : c_m M * |p.2| < |p.1 - q| := by
          have hdiv_lt : |p.2| / |p.1 - q| < Real.sqrt ((M + 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_sq (div_nonneg hy_pos.le hpos.le)]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
          have h1 : |p.2| < Real.sqrt ((M + 1 : ℕ) : ℝ) * |p.1 - q| :=
            (div_lt_iff₀ hpos).mp hdiv_lt
          dsimp [c_m]
          rw [Real.sqrt_inv]
          have hsq_pos : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM_pos
          calc (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ * |p.2|
              < (Real.sqrt ((M + 1 : ℕ) : ℝ))⁻¹ * (Real.sqrt ((M + 1 : ℕ) : ℝ) * |p.1 - q|) :=
                mul_lt_mul_of_pos_left h1 (inv_pos.mpr hsq_pos)
            _ = |p.1 - q| := inv_mul_cancel_left₀ hsq_pos.ne' _
        linarith [hall M]
    · intro hp1 m
      rw [hp1, sub_self, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hF_inter_null : P₀ (⋂ m : ℕ, F_set m) = 0 := by
    rw [hF_inter, Measure.prod_prod]
    have : NullSingletonClass (gaussianReal 0 1) :=
      nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [measure_singleton q, zero_mul]
  have hF_tend : Tendsto (fun m : ℕ => P₀ (F_set m)) atTop (𝓝 0) := by
    rw [← hF_inter_null]
    exact tendsto_measure_iInter_atTop (fun m => (hF_meas m).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top P₀ _⟩
  have hF_real_tend : Tendsto (fun m : ℕ => (P₀ (F_set m)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF_tend
  have hbound_tend : Tendsto (fun m : ℕ =>
      2 * ((P₀ (F_set m)).toReal + 2 * Real.sqrt (P₀ (F_set m)).toReal)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m : ℕ => Real.sqrt (P₀ (F_set m)).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto).comp hF_real_tend
    simpa using (hF_real_tend.add (hsq.const_mul 2)).const_mul 2
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hbound_tend
  · rw [h_eq_P₀ m]; exact discCondEntropy_nonneg P₀ _ _
  · rw [h_eq_P₀ m]
    exact twoPart_discCondEntropy_le_of_symmDiff P₀ hA₀_meas (hD_meas m) ENNReal.toReal_nonneg
      (ENNReal.toReal_mono (measure_ne_top P₀ _) (measure_mono (hsub_F m)))

/-! ### Product Gaussian density and discrete mutual-information bound -/

private def gaussRatio (v vε : ℝ≥0) (u y : ℝ) : ℝ :=
  Real.sqrt (1 + (v : ℝ) / (vε : ℝ)) *
    Real.exp (-(y - u) ^ 2 / (2 * (vε : ℝ)) + y ^ 2 / (2 * ((v : ℝ) + (vε : ℝ))))

private lemma gaussRatio_pos (v : ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0) (u y : ℝ) :
    0 < gaussRatio v vε u y := by
  unfold gaussRatio
  have hvε_pos : (0 : ℝ) < (vε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvε)
  have h1 : (0 : ℝ) < 1 + (v : ℝ) / (vε : ℝ) := by positivity
  exact mul_pos (Real.sqrt_pos.mpr h1) (Real.exp_pos _)

private lemma measurable_gaussRatio_comp {α : Type*} [MeasurableSpace α]
    (v vε : ℝ≥0) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => gaussRatio v vε (f x) (g x)) := by
  unfold gaussRatio
  exact measurable_const.mul (Real.measurable_exp.comp
    ((((hg.sub hf).pow_const 2).neg.div_const _).add ((hg.pow_const 2).div_const _)))

private lemma gaussRatio_mul_gaussianPDFReal (v : ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0) (u y : ℝ) :
    gaussRatio v vε u y * gaussianPDFReal 0 (v + vε) y = gaussianPDFReal 0 vε (y - u) := by
  have hvε_pos : (0 : ℝ) < (vε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvε)
  have hv_nn : (0 : ℝ) ≤ (v : ℝ) := NNReal.coe_nonneg v
  have hvvε_pos : (0 : ℝ) < (v : ℝ) + (vε : ℝ) := by linarith
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold gaussRatio gaussianPDFReal
  push_cast
  have hcoef : Real.sqrt (1 + (v : ℝ) / (vε : ℝ)) *
      (Real.sqrt (2 * Real.pi * ((v : ℝ) + (vε : ℝ))))⁻¹ =
      (Real.sqrt (2 * Real.pi * (vε : ℝ)))⁻¹ := by
    have hsum : 1 + (v : ℝ) / (vε : ℝ) = ((v : ℝ) + (vε : ℝ)) / (vε : ℝ) := by
      field_simp [hvε_pos.ne']
      ring
    rw [hsum, Real.sqrt_div hvvε_pos.le,
      Real.sqrt_mul hpi_pos.le ((v : ℝ) + (vε : ℝ)),
      Real.sqrt_mul hpi_pos.le (vε : ℝ)]
    have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hs2 : Real.sqrt ((v : ℝ) + (vε : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hvvε_pos).ne'
    have hs3 : Real.sqrt (vε : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hvε_pos).ne'
    field_simp [hs1, hs2, hs3]
  have hexp :
      Real.exp (-(y - u) ^ 2 / (2 * (vε : ℝ)) + y ^ 2 / (2 * ((v : ℝ) + (vε : ℝ)))) *
        Real.exp (-(y - 0) ^ 2 / (2 * ((v : ℝ) + (vε : ℝ)))) =
      Real.exp (-((y - u) - 0) ^ 2 / (2 * (vε : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.sqrt (1 + (v : ℝ) / (vε : ℝ)) *
        Real.exp (-(y - u) ^ 2 / (2 * (vε : ℝ)) + y ^ 2 / (2 * ((v : ℝ) + (vε : ℝ)))) *
      ((Real.sqrt (2 * Real.pi * ((v : ℝ) + (vε : ℝ))))⁻¹ *
        Real.exp (-(y - 0) ^ 2 / (2 * ((v : ℝ) + (vε : ℝ)))))
      = (Real.sqrt (1 + (v : ℝ) / (vε : ℝ)) *
          (Real.sqrt (2 * Real.pi * ((v : ℝ) + (vε : ℝ))))⁻¹) *
        (Real.exp (-(y - u) ^ 2 / (2 * (vε : ℝ)) + y ^ 2 / (2 * ((v : ℝ) + (vε : ℝ)))) *
          Real.exp (-(y - 0) ^ 2 / (2 * ((v : ℝ) + (vε : ℝ))))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (vε : ℝ)))⁻¹ *
          Real.exp (-((y - u) - 0) ^ 2 / (2 * (vε : ℝ))) := by rw [hcoef, hexp]

private lemma measurable_finset_prod_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x : α => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x : α => ∏ i ∈ insert a s, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_gaussianReal_add_eq (v : ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0)
    (u : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g (u + z) ∂(gaussianReal 0 vε) =
      ∫⁻ y, ENNReal.ofReal (gaussRatio v vε u y) * g y ∂(gaussianReal 0 (v + vε)) := by
  have hvvε : v + vε ≠ 0 := by intro h; exact hvε (add_eq_zero.mp h).2
  have hg_shift : Measurable (fun z : ℝ => g (u + z)) := hg.comp (measurable_const_add u)
  have hratio_meas : Measurable (fun y => ENNReal.ofReal (gaussRatio v vε u y)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_gaussRatio_comp v vε measurable_const measurable_id)
  have hprod_meas : Measurable (fun y => ENNReal.ofReal (gaussRatio v vε u y) * g y) :=
    hratio_meas.mul hg
  calc
    ∫⁻ z, g (u + z) ∂(gaussianReal 0 vε)
      = ∫⁻ z, g (u + z) ∂(volume.withDensity (gaussianPDF 0 vε)) := by
          rw [gaussianReal_of_var_ne_zero 0 hvε]
    _ = ∫⁻ z, gaussianPDF 0 vε z * g (u + z) ∂volume :=
          lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 vε) hg_shift
    _ = ∫⁻ y, gaussianPDF 0 vε (y - u) * g y ∂volume :=
          (lintegral_congr fun z => by rw [add_sub_cancel_left]).symm.trans
            (lintegral_add_left_eq_self (fun y => gaussianPDF 0 vε (y - u) * g y) u)
    _ = ∫⁻ y, gaussianPDF 0 (v + vε) y * (ENNReal.ofReal (gaussRatio v vε u y) * g y) ∂volume := by
          refine lintegral_congr fun y => ?_
          change ENNReal.ofReal (gaussianPDFReal 0 vε (y - u)) * g y =
            ENNReal.ofReal (gaussianPDFReal 0 (v + vε) y) * (ENNReal.ofReal (gaussRatio v vε u y) * g y)
          rw [← gaussRatio_mul_gaussianPDFReal v hvε u y,
            ENNReal.ofReal_mul (gaussRatio_pos v hvε u y).le,
            mul_comm (ENNReal.ofReal (gaussRatio v vε u y)), mul_assoc]
    _ = ∫⁻ y, ENNReal.ofReal (gaussRatio v vε u y) * g y ∂(volume.withDensity (gaussianPDF 0 (v + vε))) :=
          (lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 (v + vε)) hprod_meas).symm
    _ = ∫⁻ y, ENNReal.ofReal (gaussRatio v vε u y) * g y ∂(gaussianReal 0 (v + vε)) := by
          rw [gaussianReal_of_var_ne_zero 0 hvvε]

private lemma lintegral_pi_gaussianReal_add_fin :
    ∀ (n : ℕ) (vU : Fin n → ℝ≥0) {vε : ℝ≥0} (_hvε : vε ≠ 0)
      {F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞} (_hF : Measurable F),
      ∫⁻ u, ∫⁻ z, F (u, u + z)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 vε)
          ∂(Measure.pi fun i => gaussianReal 0 (vU i)) =
        ∫⁻ u, ∫⁻ y, ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i) vε (u i) (y i)) * F (u, y)
          ∂(Measure.pi fun i => gaussianReal 0 (vU i + vε))
          ∂(Measure.pi fun i => gaussianReal 0 (vU i))
  | 0, vU, vε, _hvε, F, _hF => by
      have huniq : ∀ x y : Fin 0 → ℝ, x = y := fun x y => Subsingleton.elim x y
      have hμeq : (Measure.pi fun _ : Fin 0 => gaussianReal 0 vε) =
          (Measure.pi fun i : Fin 0 => gaussianReal 0 (vU i + vε)) := by
        ext s _
        by_cases h0 : (Fin.elim0 : Fin 0 → ℝ) ∈ s
        · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => by rwa [huniq x Fin.elim0]
          rw [hs, measure_univ, measure_univ]
        · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h0 (by rwa [huniq Fin.elim0 x])
          rw [hs, measure_empty, measure_empty]
      rw [hμeq]
      refine lintegral_congr fun u => lintegral_congr fun y => ?_
      simp [huniq (u + y) y]
  | n + 1, vU, vε, hvε, F, hF => by
      set μU := Measure.pi fun i : Fin (n + 1) => gaussianReal 0 (vU i)
      set μZ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 vε
      set μY := Measure.pi fun i : Fin (n + 1) => gaussianReal 0 (vU i + vε)
      set μU0 := gaussianReal 0 (vU 0)
      set μU' := Measure.pi fun i : Fin n => gaussianReal 0 (vU i.succ)
      set μZ0 := gaussianReal 0 vε
      set μZ' := Measure.pi fun _ : Fin n => gaussianReal 0 vε
      set μY0 := gaussianReal 0 (vU 0 + vε)
      set μY' := Measure.pi fun i : Fin n => gaussianReal 0 (vU i.succ + vε)
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have heU : MeasurePreserving e.symm (μU0.prod μU') μU :=
        (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (vU i)) 0).symm
      have heZ : MeasurePreserving e.symm (μZ0.prod μZ') μZ :=
        (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 vε) 0).symm
      have heY : MeasurePreserving e.symm (μY0.prod μY') μY :=
        (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (vU i + vε)) 0).symm
      have he_add : ∀ (a c : ℝ) (b d : Fin n → ℝ),
          e.symm (a, b) + e.symm (c, d) = e.symm (a + c, b + d) := by
        intro a c b d; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      have hratio_meas : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (p.1 i) (p.2 i))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_finset_prod_real Finset.univ
            (fun i (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) =>
              gaussRatio (vU i) vε (p.1 i) (p.2 i)) fun i _ =>
            measurable_gaussRatio_comp (vU i) vε
              ((measurable_pi_apply i).comp measurable_fst)
              ((measurable_pi_apply i).comp measurable_snd))
      have hratio'_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (p.1 i) (p.2 i))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_finset_prod_real Finset.univ
            (fun i (p : (Fin n → ℝ) × (Fin n → ℝ)) =>
              gaussRatio (vU i.succ) vε (p.1 i) (p.2 i)) fun i _ =>
            measurable_gaussRatio_comp (vU i.succ) vε
              ((measurable_pi_apply i).comp measurable_fst)
              ((measurable_pi_apply i).comp measurable_snd))
      -- Rewrite LHS via `heU`, `heZ`, `lintegral_prod`, and `lintegral_lintegral_swap`
      have hlhs_inner : ∀ u : Fin (n + 1) → ℝ,
          (∫⁻ z, F (u, u + z) ∂μZ) =
            ∫⁻ z0, ∫⁻ z', F (u, u + e.symm (z0, z')) ∂μZ' ∂μZ0 := by
        intro u
        have h1 : Measurable (fun z : Fin (n + 1) → ℝ => F (u, u + z)) :=
          hF.comp (measurable_const.prodMk (measurable_const_add u))
        have h1e : Measurable (fun a : ℝ × (Fin n → ℝ) => F (u, u + e.symm a)) :=
          h1.comp e.symm.measurable
        rw [← heZ.lintegral_comp h1, lintegral_prod _ h1e.aemeasurable]
      have hlhs_outer_meas : Measurable (fun u : Fin (n + 1) → ℝ => ∫⁻ z, F (u, u + z) ∂μZ) :=
        Measurable.lintegral_prod_right' (hF.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd)))
      have hlhs_outer_e : Measurable (fun a : ℝ × (Fin n → ℝ) =>
          ∫⁻ z, F (e.symm a, e.symm a + z) ∂μZ) :=
        hlhs_outer_meas.comp e.symm.measurable
      have hlhs1 : (∫⁻ u, ∫⁻ z, F (u, u + z) ∂μZ ∂μU) =
          ∫⁻ u0, ∫⁻ u', ∫⁻ z0, ∫⁻ z', F (e.symm (u0, u'), e.symm (u0 + z0, u' + z')) ∂μZ' ∂μZ0 ∂μU' ∂μU0 := by
        rw [← heU.lintegral_comp hlhs_outer_meas, lintegral_prod _ hlhs_outer_e.aemeasurable]
        refine lintegral_congr fun u0 => lintegral_congr fun u' => ?_
        rw [hlhs_inner (e.symm (u0, u'))]
        refine lintegral_congr fun z0 => lintegral_congr fun z' => ?_
        rw [he_add]
      -- Rewrite RHS via `heU`, `heY`, `lintegral_prod`
      have hRF_meas : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (p.1 i) (p.2 i)) * F p) :=
        hratio_meas.mul hF
      have hrhs_inner : ∀ u : Fin (n + 1) → ℝ,
          (∫⁻ y, ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (y i)) * F (u, y) ∂μY) =
            ∫⁻ y0, ∫⁻ y',
              ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (e.symm (y0, y') i)) *
                F (u, e.symm (y0, y')) ∂μY' ∂μY0 := by
        intro u
        have h1 : Measurable (fun y : Fin (n + 1) → ℝ =>
            ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (y i)) * F (u, y)) :=
          (ENNReal.measurable_ofReal.comp
            (measurable_finset_prod_real Finset.univ
              (fun i (y : Fin (n + 1) → ℝ) => gaussRatio (vU i) vε (u i) (y i)) fun i _ =>
              measurable_gaussRatio_comp (vU i) vε measurable_const (measurable_pi_apply i))).mul
            (hF.comp (measurable_const.prodMk measurable_id))
        have h1e : Measurable (fun a : ℝ × (Fin n → ℝ) =>
            ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (e.symm a i)) *
              F (u, e.symm a)) :=
          h1.comp e.symm.measurable
        rw [← heY.lintegral_comp h1, lintegral_prod _ h1e.aemeasurable]
      have hrhs_outer_meas : Measurable (fun u : Fin (n + 1) → ℝ =>
          ∫⁻ y, ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (y i)) * F (u, y) ∂μY) :=
        Measurable.lintegral_prod_right' hRF_meas
      have hrhs_outer_e : Measurable (fun a : ℝ × (Fin n → ℝ) =>
          ∫⁻ y, ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (e.symm a i) (y i)) *
            F (e.symm a, y) ∂μY) :=
        hrhs_outer_meas.comp e.symm.measurable
      have hrhs1 : (∫⁻ u, ∫⁻ y, ENNReal.ofReal (∏ i : Fin (n + 1), gaussRatio (vU i) vε (u i) (y i)) *
            F (u, y) ∂μY ∂μU) =
          ∫⁻ u0, ∫⁻ u', ∫⁻ y0, ∫⁻ y',
            ENNReal.ofReal (gaussRatio (vU 0) vε u0 y0) *
              (ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (u' i) (y' i)) *
                F (e.symm (u0, u'), e.symm (y0, y'))) ∂μY' ∂μY0 ∂μU' ∂μU0 := by
        rw [← heU.lintegral_comp hrhs_outer_meas, lintegral_prod _ hrhs_outer_e.aemeasurable]
        refine lintegral_congr fun u0 => lintegral_congr fun u' => ?_
        rw [hrhs_inner (e.symm (u0, u'))]
        refine lintegral_congr fun y0 => lintegral_congr fun y' => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussRatio_pos (vU 0) hvε u0 y0).le]
        congr 2
        rw [Fin.prod_univ_succ]
        have h0u : e.symm (u0, u') 0 = u0 := by simp [e]
        have h0y : e.symm (y0, y') 0 = y0 := by simp [e]
        have hsu : ∀ i : Fin n, e.symm (u0, u') i.succ = u' i := fun i => by simp [e]
        have hsy : ∀ i : Fin n, e.symm (y0, y') i.succ = y' i := fun i => by simp [e]
        simp_rw [h0u, h0y, hsu, hsy]
      rw [hlhs1, hrhs1]
      refine lintegral_congr fun u0 => ?_
      -- Swap `u'` and `z0` on LHS
      have hswapL_meas : Measurable (fun p : (Fin n → ℝ) × ℝ =>
          ∫⁻ z', F (e.symm (u0, p.1), e.symm (u0 + p.2, p.1 + z')) ∂μZ') := by
        have hinnerL : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
            F (e.symm (u0, q.1.1), e.symm (u0 + q.1.2, q.1.1 + q.2))) :=
          hF.comp
            ((e.symm.measurable.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
             (e.symm.measurable.comp
              ((measurable_const_add u0 |>.comp (measurable_snd.comp measurable_fst)).prodMk
               ((measurable_fst.comp measurable_fst).add measurable_snd))))
        exact Measurable.lintegral_prod_right' hinnerL
      rw [lintegral_lintegral_swap hswapL_meas.aemeasurable]
      -- Apply IH on `(u', z')` for each fixed `z0`
      have hih_step : ∀ z0 : ℝ,
          (∫⁻ u', ∫⁻ z', F (e.symm (u0, u'), e.symm (u0 + z0, u' + z')) ∂μZ' ∂μU') =
          ∫⁻ u', ∫⁻ y', ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (u' i) (y' i)) *
            F (e.symm (u0, u'), e.symm (u0 + z0, y')) ∂μY' ∂μU' := by
        intro z0
        let G : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
          fun p' => F (e.symm (u0, p'.1), e.symm (u0 + z0, p'.2))
        have hG : Measurable G :=
          hF.comp ((e.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
            (e.symm.measurable.comp (measurable_const.prodMk measurable_snd)))
        exact lintegral_pi_gaussianReal_add_fin n (fun i => vU i.succ) hvε hG
      simp_rw [hih_step]
      -- Apply 1D `lintegral_gaussianReal_add_eq` on `z0 ↦ u0 + z0`
      let g0 : ℝ → ℝ≥0∞ := fun y0 =>
        ∫⁻ u', ∫⁻ y', ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (u' i) (y' i)) *
          F (e.symm (u0, u'), e.symm (y0, y')) ∂μY' ∂μU'
      have h1_trip : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (q.1.2 i) (q.2 i))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_finset_prod_real Finset.univ
            (fun i (q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) =>
              gaussRatio (vU i.succ) vε (q.1.2 i) (q.2 i)) fun i _ =>
            measurable_gaussRatio_comp (vU i.succ) vε
              ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
              ((measurable_pi_apply i).comp measurable_snd))
      have h2_trip : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          F (e.symm (u0, q.1.2), e.symm (q.1.1, q.2))) :=
        hF.comp ((e.symm.measurable.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst))).prodMk
          (e.symm.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      have hg0_mid : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ∫⁻ y', ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (p.2 i) (y' i)) *
            F (e.symm (u0, p.2), e.symm (p.1, y')) ∂μY') :=
        Measurable.lintegral_prod_right' (h1_trip.mul h2_trip)
      have hg0 : Measurable g0 := Measurable.lintegral_prod_right' hg0_mid
      change (∫⁻ z0, g0 (u0 + z0) ∂μZ0) = _
      rw [lintegral_gaussianReal_add_eq (vU 0) hvε u0 hg0]
      -- Push `ENNReal.ofReal (gaussRatio (vU 0) vε u0 y0)` inside `u'` and `y'`, then swap `y0` and `u'`
      have hpush : ∀ y0 : ℝ,
          ENNReal.ofReal (gaussRatio (vU 0) vε u0 y0) * g0 y0 =
            ∫⁻ u', ∫⁻ y', ENNReal.ofReal (gaussRatio (vU 0) vε u0 y0) *
              (ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (u' i) (y' i)) *
                F (e.symm (u0, u'), e.symm (y0, y'))) ∂μY' ∂μU' := by
        intro y0
        dsimp only [g0]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun u' => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hpush]
      have hswapR_meas : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ∫⁻ y', ENNReal.ofReal (gaussRatio (vU 0) vε u0 p.1) *
            (ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (p.2 i) (y' i)) *
              F (e.symm (u0, p.2), e.symm (p.1, y'))) ∂μY') := by
        have h0 : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
            ENNReal.ofReal (gaussRatio (vU 0) vε u0 q.1.1)) :=
          ENNReal.measurable_ofReal.comp
            (measurable_gaussRatio_comp (vU 0) vε measurable_const
              (measurable_fst.comp measurable_fst))
        have hinnerR : Measurable (fun q : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
            ENNReal.ofReal (gaussRatio (vU 0) vε u0 q.1.1) *
              (ENNReal.ofReal (∏ i : Fin n, gaussRatio (vU i.succ) vε (q.1.2 i) (q.2 i)) *
                F (e.symm (u0, q.1.2), e.symm (q.1.1, q.2)))) :=
          h0.mul (h1_trip.mul h2_trip)
        exact Measurable.lintegral_prod_right' hinnerR
      exact lintegral_lintegral_swap hswapR_meas.aemeasurable

private lemma lintegral_pi_gaussianReal_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vU : ι → ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0)
    {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.1, p.1 + p.2) ∂((Measure.pi fun α => gaussianReal 0 (vU α)).prod
        (Measure.pi fun _ : ι => gaussianReal 0 vε)) =
      ∫⁻ p, ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (p.1 α) (p.2 α)) * F p
        ∂((Measure.pi fun α => gaussianReal 0 (vU α)).prod
          (Measure.pi fun α => gaussianReal 0 (vU α + vε))) := by
  let eFin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eFin
  have heU : MeasurePreserving ePi
      (Measure.pi fun i : Fin (Fintype.card ι) => gaussianReal 0 (vU (eFin i)))
      (Measure.pi fun α : ι => gaussianReal 0 (vU α)) :=
    measurePreserving_piCongrLeft (fun α : ι => gaussianReal 0 (vU α)) eFin
  have heZ : MeasurePreserving ePi
      (Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 vε)
      (Measure.pi fun _ : ι => gaussianReal 0 vε) :=
    measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 vε) eFin
  have heY : MeasurePreserving ePi
      (Measure.pi fun i : Fin (Fintype.card ι) => gaussianReal 0 (vU (eFin i) + vε))
      (Measure.pi fun α : ι => gaussianReal 0 (vU α + vε)) :=
    measurePreserving_piCongrLeft (fun α : ι => gaussianReal 0 (vU α + vε)) eFin
  have hePi_add : ∀ x y : Fin (Fintype.card ι) → ℝ, ePi x + ePi y = ePi (x + y) := by
    intro x y; ext α; simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hratio_meas : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (p.1 α) (p.2 α))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_finset_prod_real Finset.univ
        (fun α (p : (ι → ℝ) × (ι → ℝ)) =>
          gaussRatio (vU α) vε (p.1 α) (p.2 α)) fun α _ =>
        measurable_gaussRatio_comp (vU α) vε
          ((measurable_pi_apply α).comp measurable_fst)
          ((measurable_pi_apply α).comp measurable_snd))
  have hL_meas : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => F (p.1, p.1 + p.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hRF_meas : Measurable (fun p : (ι → ℝ) × (ι → ℝ) =>
      ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (p.1 α) (p.2 α)) * F p) :=
    hratio_meas.mul hF
  rw [lintegral_prod _ hL_meas.aemeasurable, lintegral_prod _ hRF_meas.aemeasurable]
  have h1 : Measurable (fun u : ι → ℝ => ∫⁻ z, F (u, u + z) ∂(Measure.pi fun _ : ι => gaussianReal 0 vε)) :=
    Measurable.lintegral_prod_right' hL_meas
  have h2 : Measurable (fun u : ι → ℝ => ∫⁻ y, ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (u α) (y α)) * F (u, y)
      ∂(Measure.pi fun α : ι => gaussianReal 0 (vU α + vε))) :=
    Measurable.lintegral_prod_right' hRF_meas
  rw [← heU.lintegral_comp h1, ← heU.lintegral_comp h2]
  have hlhs_in : ∀ u : Fin (Fintype.card ι) → ℝ,
      (∫⁻ z, F (ePi u, ePi u + z) ∂(Measure.pi fun _ : ι => gaussianReal 0 vε)) =
        ∫⁻ z, F (ePi u, ePi (u + z)) ∂(Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 vε) := by
    intro u
    have hFz : Measurable (fun z : ι → ℝ => F (ePi u, ePi u + z)) :=
      hF.comp (measurable_const.prodMk (measurable_const_add (ePi u)))
    rw [← heZ.lintegral_comp hFz]
    refine lintegral_congr fun z => by simp [hePi_add]
  have hrhs_in : ∀ u : Fin (Fintype.card ι) → ℝ,
      (∫⁻ y, ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (ePi u α) (y α)) * F (ePi u, y)
          ∂(Measure.pi fun α : ι => gaussianReal 0 (vU α + vε))) =
        ∫⁻ y, ENNReal.ofReal (∏ i : Fin (Fintype.card ι), gaussRatio (vU (eFin i)) vε (u i) (y i)) *
            F (ePi u, ePi y)
          ∂(Measure.pi fun i : Fin (Fintype.card ι) => gaussianReal 0 (vU (eFin i) + vε)) := by
    intro u
    have hRy : Measurable (fun y : ι → ℝ =>
        ENNReal.ofReal (∏ α : ι, gaussRatio (vU α) vε (ePi u α) (y α)) * F (ePi u, y)) :=
      (ENNReal.measurable_ofReal.comp
        (measurable_finset_prod_real Finset.univ
          (fun α (y : ι → ℝ) => gaussRatio (vU α) vε (ePi u α) (y α)) fun α _ =>
          measurable_gaussRatio_comp (vU α) vε measurable_const (measurable_pi_apply α))).mul
        (hF.comp (measurable_const.prodMk measurable_id))
    rw [← heY.lintegral_comp hRy]
    refine lintegral_congr fun y => ?_
    congr 2
    refine (Fintype.prod_equiv eFin _ _ fun i => ?_).symm
    simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simp_rw [hlhs_in, hrhs_in]
  exact lintegral_pi_gaussianReal_add_fin (Fintype.card ι) (fun i => vU (eFin i)) hvε
    (hF.comp (ePi.measurable.prodMap ePi.measurable))

private lemma lintegral_gaussianReal_conv (v vε : ℝ≥0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, ∫⁻ z, g (u + z) ∂(gaussianReal 0 vε) ∂(gaussianReal 0 v) =
      ∫⁻ y, g y ∂(gaussianReal 0 (v + vε)) := by
  have hconv : ((gaussianReal 0 v).prod (gaussianReal 0 vε)).map (fun p : ℝ × ℝ => p.1 + p.2) =
      gaussianReal 0 (v + vε) := by
    simpa [Measure.conv, zero_add] using
      (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := vε))
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hgadd : Measurable (fun p : ℝ × ℝ => g (p.1 + p.2)) := hg.comp hadd
  rw [← hconv, lintegral_map hg hadd, lintegral_prod _ hgadd.aemeasurable]

private lemma lintegral_pi_gaussianReal_conv_fin :
    ∀ (n : ℕ) (vU : Fin n → ℝ≥0) (vε : ℝ≥0) {g : (Fin n → ℝ) → ℝ≥0∞} (_hg : Measurable g),
      ∫⁻ u, ∫⁻ z, g (u + z)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 vε)
          ∂(Measure.pi fun i => gaussianReal 0 (vU i)) =
        ∫⁻ y, g y ∂(Measure.pi fun i => gaussianReal 0 (vU i + vε))
  | 0, vU, vε, g, _hg => by
      have huniq : ∀ x y : Fin 0 → ℝ, x = y := fun x y => Subsingleton.elim x y
      have hconst : ∀ x : Fin 0 → ℝ, g x = g Fin.elim0 := fun x => congrArg g (huniq x Fin.elim0)
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
  | n + 1, vU, vε, g, hg => by
      set μU := Measure.pi fun i : Fin (n + 1) => gaussianReal 0 (vU i)
      set μZ := Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 vε
      set μY := Measure.pi fun i : Fin (n + 1) => gaussianReal 0 (vU i + vε)
      set μU0 := gaussianReal 0 (vU 0)
      set μU' := Measure.pi fun i : Fin n => gaussianReal 0 (vU i.succ)
      set μZ0 := gaussianReal 0 vε
      set μZ' := Measure.pi fun _ : Fin n => gaussianReal 0 vε
      set μY0 := gaussianReal 0 (vU 0 + vε)
      set μY' := Measure.pi fun i : Fin n => gaussianReal 0 (vU i.succ + vε)
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have heU : MeasurePreserving e.symm (μU0.prod μU') μU :=
        (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (vU i)) 0).symm
      have heZ : MeasurePreserving e.symm (μZ0.prod μZ') μZ :=
        (measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 vε) 0).symm
      have heY : MeasurePreserving e.symm (μY0.prod μY') μY :=
        (measurePreserving_piFinSuccAbove (fun i => gaussianReal 0 (vU i + vε)) 0).symm
      have he_add : ∀ (a c : ℝ) (b d : Fin n → ℝ),
          e.symm (a, b) + e.symm (c, d) = e.symm (a + c, b + d) := by
        intro a c b d; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      have hadd : Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => p.1 + p.2) :=
        measurable_fst.add measurable_snd
      have hout : Measurable (fun u : Fin (n + 1) → ℝ => ∫⁻ z, g (u + z) ∂μZ) :=
        Measurable.lintegral_prod_right' (hg.comp hadd)
      have hout_e : Measurable (fun a : ℝ × (Fin n → ℝ) => ∫⁻ z, g (e.symm a + z) ∂μZ) :=
        hout.comp e.symm.measurable
      have hg_e : Measurable (fun a : ℝ × (Fin n → ℝ) => g (e.symm a)) :=
        hg.comp e.symm.measurable
      rw [← heU.lintegral_comp hout, lintegral_prod _ hout_e.aemeasurable,
        ← heY.lintegral_comp hg, lintegral_prod _ hg_e.aemeasurable]
      have hin : ∀ (u0 : ℝ) (u' : Fin n → ℝ),
          (∫⁻ z, g (e.symm (u0, u') + z) ∂μZ) =
            ∫⁻ z0, ∫⁻ z', g (e.symm (u0 + z0, u' + z')) ∂μZ' ∂μZ0 := by
        intro u0 u'
        have h1 : Measurable (fun z : Fin (n + 1) → ℝ => g (e.symm (u0, u') + z)) :=
          hg.comp (measurable_const_add _)
        have h1e : Measurable (fun a : ℝ × (Fin n → ℝ) => g (e.symm (u0, u') + e.symm a)) :=
          h1.comp e.symm.measurable
        rw [← heZ.lintegral_comp h1, lintegral_prod _ h1e.aemeasurable]
        refine lintegral_congr fun z0 => lintegral_congr fun z' => by rw [he_add]
      simp_rw [hin]
      have hswap : ∀ u0 : ℝ,
          (∫⁻ u', ∫⁻ z0, ∫⁻ z', g (e.symm (u0 + z0, u' + z')) ∂μZ' ∂μZ0 ∂μU') =
            ∫⁻ z0, ∫⁻ u', ∫⁻ z', g (e.symm (u0 + z0, u' + z')) ∂μZ' ∂μU' ∂μZ0 := by
        intro u0
        have hswap_meas : Measurable (fun p : (Fin n → ℝ) × ℝ =>
            ∫⁻ z', g (e.symm (u0 + p.2, p.1 + z')) ∂μZ') := by
          have h3 : Measurable (fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
              g (e.symm (u0 + q.1.2, q.1.1 + q.2))) :=
            hg.comp (e.symm.measurable.comp
              ((measurable_const_add u0 |>.comp (measurable_snd.comp measurable_fst)).prodMk
                ((measurable_fst.comp measurable_fst).add measurable_snd)))
          exact Measurable.lintegral_prod_right' h3
        exact lintegral_lintegral_swap hswap_meas.aemeasurable
      simp_rw [hswap]
      have hih : ∀ (u0 z0 : ℝ),
          (∫⁻ u', ∫⁻ z', g (e.symm (u0 + z0, u' + z')) ∂μZ' ∂μU') =
            ∫⁻ y', g (e.symm (u0 + z0, y')) ∂μY' := by
        intro u0 z0
        exact lintegral_pi_gaussianReal_conv_fin n (fun i => vU i.succ) vε
          (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      simp_rw [hih]
      have hg0 : Measurable (fun y0 : ℝ => ∫⁻ y', g (e.symm (y0, y')) ∂μY') :=
        Measurable.lintegral_prod_right' (hg.comp e.symm.measurable)
      exact lintegral_gaussianReal_conv (vU 0) vε hg0

private lemma map_add_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vU : ι → ℝ≥0) (vε : ℝ≥0) :
    ((Measure.pi fun α : ι => gaussianReal 0 (vU α)).prod
      (Measure.pi fun _ : ι => gaussianReal 0 vε)).map (fun p => p.1 + p.2) =
      Measure.pi fun α : ι => gaussianReal 0 (vU α + vε) := by
  let eFin : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) eFin
  have heU : MeasurePreserving ePi
      (Measure.pi fun i : Fin (Fintype.card ι) => gaussianReal 0 (vU (eFin i)))
      (Measure.pi fun α : ι => gaussianReal 0 (vU α)) :=
    measurePreserving_piCongrLeft (fun α : ι => gaussianReal 0 (vU α)) eFin
  have heZ : MeasurePreserving ePi
      (Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 vε)
      (Measure.pi fun _ : ι => gaussianReal 0 vε) :=
    measurePreserving_piCongrLeft (fun _ : ι => gaussianReal 0 vε) eFin
  have heY : MeasurePreserving ePi
      (Measure.pi fun i : Fin (Fintype.card ι) => gaussianReal 0 (vU (eFin i) + vε))
      (Measure.pi fun α : ι => gaussianReal 0 (vU α + vε)) :=
    measurePreserving_piCongrLeft (fun α : ι => gaussianReal 0 (vU α + vε)) eFin
  have hePi_add : ∀ x y : Fin (Fintype.card ι) → ℝ, ePi x + ePi y = ePi (x + y) := by
    intro x y; ext α; simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  ext s hs
  have hadd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) :=
    measurable_fst.add measurable_snd
  rw [Measure.map_apply hadd hs]
  have hind : Measurable (s.indicator (1 : (ι → ℝ) → ℝ≥0∞)) := measurable_const.indicator hs
  have hlhs : ((Measure.pi fun α : ι => gaussianReal 0 (vU α)).prod
        (Measure.pi fun _ : ι => gaussianReal 0 vε)) ((fun p => p.1 + p.2) ⁻¹' s) =
      ∫⁻ p, s.indicator 1 (p.1 + p.2) ∂((Measure.pi fun α : ι => gaussianReal 0 (vU α)).prod
        (Measure.pi fun _ : ι => gaussianReal 0 vε)) := by
    rw [← lintegral_indicator_one (hadd hs)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p.1 + p.2 ∈ s <;> simp [hp]
  have hind_add : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => s.indicator (1 : (ι → ℝ) → ℝ≥0∞) (p.1 + p.2)) :=
    hind.comp hadd
  rw [hlhs, lintegral_prod _ hind_add.aemeasurable, ← lintegral_indicator_one hs,
    ← heY.lintegral_comp hind]
  have hout : Measurable (fun u : ι → ℝ =>
      ∫⁻ z, s.indicator 1 (u + z) ∂(Measure.pi fun _ : ι => gaussianReal 0 vε)) :=
    Measurable.lintegral_prod_right' (hind.comp hadd)
  rw [← heU.lintegral_comp hout]
  have hin : ∀ u : Fin (Fintype.card ι) → ℝ,
      (∫⁻ z, s.indicator 1 (ePi u + z) ∂(Measure.pi fun _ : ι => gaussianReal 0 vε)) =
        ∫⁻ z, s.indicator 1 (ePi (u + z))
          ∂(Measure.pi fun _ : Fin (Fintype.card ι) => gaussianReal 0 vε) := by
    intro u
    have h1 : Measurable (fun z : ι → ℝ => s.indicator (1 : (ι → ℝ) → ℝ≥0∞) (ePi u + z)) :=
      hind.comp (measurable_const_add (ePi u))
    rw [← heZ.lintegral_comp h1]
    refine lintegral_congr fun z => by simp [hePi_add]
  simp_rw [hin]
  exact lintegral_pi_gaussianReal_conv_fin (Fintype.card ι) (fun i => vU (eFin i)) vε
    (hind.comp ePi.measurable)

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have hv := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
  simpa [integral_id_gaussianReal] using hv

private lemma integral_log_gaussRatio_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vU : ι → ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0) :
    let P := (Measure.pi fun α : ι => gaussianReal 0 (vU α)).prod
      (Measure.pi fun _ : ι => gaussianReal 0 vε)
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      Real.log (∏ α : ι, gaussRatio (vU α) vε (p.1 α) ((p.1 + p.2) α))) P ∧
    ∫ p : (ι → ℝ) × (ι → ℝ),
      Real.log (∏ α : ι, gaussRatio (vU α) vε (p.1 α) ((p.1 + p.2) α)) ∂P =
      (1 / 2 : ℝ) * ∑ α : ι, Real.log (1 + (vU α : ℝ) / (vε : ℝ)) := by
  intro P
  set μU : Measure (ι → ℝ) := Measure.pi (fun α : ι => gaussianReal 0 (vU α))
  set μZ : Measure (ι → ℝ) := Measure.pi (fun _ : ι => gaussianReal 0 vε)
  have hvε_pos : (0 : ℝ) < (vε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvε)
  have hu_mem2 : ∀ α : ι, MemLp (fun p : (ι → ℝ) × (ι → ℝ) => p.1 α) 2 P := by
    intro α
    have hmp : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => p.1 α) P (gaussianReal 0 (vU α)) :=
      (MeasureTheory.measurePreserving_eval (fun α => gaussianReal 0 (vU α)) α).comp
        (MeasureTheory.measurePreserving_fst (μ := μU) (ν := μZ))
    exact (memLp_id_gaussianReal (μ := 0) (v := vU α) 2).comp_measurePreserving hmp
  have hz_mem2 : ∀ α : ι, MemLp (fun p : (ι → ℝ) × (ι → ℝ) => p.2 α) 2 P := by
    intro α
    have hmp : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => p.2 α) P (gaussianReal 0 vε) :=
      (MeasureTheory.measurePreserving_eval (fun _ => gaussianReal 0 vε) α).comp
        (MeasureTheory.measurePreserving_snd (μ := μU) (ν := μZ))
    exact (memLp_id_gaussianReal (μ := 0) (v := vε) 2).comp_measurePreserving hmp
  have hu_sq : ∀ α : ι, ∫ p, (p.1 α) ^ 2 ∂P = (vU α : ℝ) := by
    intro α
    have hmp : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => p.1 α) P (gaussianReal 0 (vU α)) :=
      (MeasureTheory.measurePreserving_eval (fun α => gaussianReal 0 (vU α)) α).comp
        (MeasureTheory.measurePreserving_fst (μ := μU) (ν := μZ))
    have h1 : (∫ p, (p.1 α) ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂(P.map (fun p : (ι → ℝ) × (ι → ℝ) => p.1 α)) :=
      (integral_map hmp.measurable.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [h1, hmp.map_eq, integral_sq_gaussianReal_zero]
  have hz_sq : ∀ α : ι, ∫ p, (p.2 α) ^ 2 ∂P = (vε : ℝ) := by
    intro α
    have hmp : MeasurePreserving (fun p : (ι → ℝ) × (ι → ℝ) => p.2 α) P (gaussianReal 0 vε) :=
      (MeasureTheory.measurePreserving_eval (fun _ => gaussianReal 0 vε) α).comp
        (MeasureTheory.measurePreserving_snd (μ := μU) (ν := μZ))
    have h1 : (∫ p, (p.2 α) ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂(P.map (fun p : (ι → ℝ) × (ι → ℝ) => p.2 α)) :=
      (integral_map hmp.measurable.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [h1, hmp.map_eq, integral_sq_gaussianReal_zero]
  have huz_prod : ∀ α : ι, ∫ p, p.1 α * p.2 α ∂P = 0 := by
    intro α
    have h1 := integral_prod_mul (μ := μU) (ν := μZ) (fun u : ι → ℝ => u α) (fun z : ι → ℝ => z α)
    have hz0 : ∫ z : ι → ℝ, z α ∂μZ = 0 := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 vε) α
      have h2 : (∫ z : ι → ℝ, z α ∂μZ) = ∫ x : ℝ, x ∂(μZ.map (fun z : ι → ℝ => z α)) :=
        (integral_map hmp.measurable.aemeasurable aestronglyMeasurable_id).symm
      rw [h2, hmp.map_eq, integral_id_gaussianReal]
    rw [show P = μU.prod μZ from rfl, h1, hz0, mul_zero]
  have hterm_int : ∀ α : ι, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      (1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) -
        (p.2 α) ^ 2 / (2 * (vε : ℝ)) +
        (p.1 α + p.2 α) ^ 2 / (2 * ((vU α : ℝ) + (vε : ℝ)))) P := by
    intro α
    have hsqZ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.2 α) ^ 2) P := (hz_mem2 α).integrable_sq
    have hsqUZ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 α + p.2 α) ^ 2) P :=
      ((hu_mem2 α).add (hz_mem2 α)).integrable_sq
    exact ((integrable_const _).sub (hsqZ.div_const _)).add (hsqUZ.div_const _)
  have hterm_eq : ∀ α : ι,
      ∫ p : (ι → ℝ) × (ι → ℝ),
        ((1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) -
          (p.2 α) ^ 2 / (2 * (vε : ℝ)) +
          (p.1 α + p.2 α) ^ 2 / (2 * ((vU α : ℝ) + (vε : ℝ)))) ∂P =
        (1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) := by
    intro α
    have hvvε_pos : (0 : ℝ) < (vU α : ℝ) + (vε : ℝ) := by positivity
    have hsqU : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 α) ^ 2) P := (hu_mem2 α).integrable_sq
    have hsqZ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.2 α) ^ 2) P := (hz_mem2 α).integrable_sq
    have hmulUZ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 α * p.2 α) P :=
      (hu_mem2 α).integrable_mul (hz_mem2 α)
    have hsqUZ_int : ∫ p, (p.1 α + p.2 α) ^ 2 ∂P = (vU α : ℝ) + (vε : ℝ) := by
      have hexp : (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 α + p.2 α) ^ 2) =
          fun p => ((p.1 α) ^ 2 + 2 * (p.1 α * p.2 α)) + (p.2 α) ^ 2 := by
        funext p; ring
      have h12 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 α) ^ 2 + 2 * (p.1 α * p.2 α)) P :=
        hsqU.add (hmulUZ.const_mul 2)
      rw [hexp, integral_add h12 hsqZ, integral_add hsqU (hmulUZ.const_mul 2), integral_const_mul,
        hu_sq α, hz_sq α, huz_prod α]
      ring
    have hsqUZ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1 α + p.2 α) ^ 2) P :=
      ((hu_mem2 α).add (hz_mem2 α)).integrable_sq
    have hsub1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        (1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) - (p.2 α) ^ 2 / (2 * (vε : ℝ))) P :=
      (integrable_const _).sub (hsqZ.div_const _)
    rw [integral_add hsub1 (hsqUZ.div_const _),
      integral_sub (integrable_const _) (hsqZ.div_const _),
      integral_const, probReal_univ, one_smul, integral_div, integral_div,
      hz_sq α, hsqUZ_int]
    have h1 : (vε : ℝ) / (2 * (vε : ℝ)) = 1 / 2 := by field_simp [hvε_pos.ne']
    have h2 : ((vU α : ℝ) + (vε : ℝ)) / (2 * ((vU α : ℝ) + (vε : ℝ))) = 1 / 2 := by
      field_simp [hvvε_pos.ne']
    linarith
  have hfun_eq : (fun p : (ι → ℝ) × (ι → ℝ) =>
      Real.log (∏ α : ι, gaussRatio (vU α) vε (p.1 α) ((p.1 + p.2) α))) =
      fun p => ∑ α : ι, ((1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) -
        (p.2 α) ^ 2 / (2 * (vε : ℝ)) +
        (p.1 α + p.2 α) ^ 2 / (2 * ((vU α : ℝ) + (vε : ℝ)))) := by
    funext p
    rw [Real.log_prod fun α _ => (gaussRatio_pos (vU α) hvε (p.1 α) ((p.1 + p.2) α)).ne']
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold gaussRatio
    have h1 : (0 : ℝ) < 1 + (vU α : ℝ) / (vε : ℝ) := by positivity
    rw [Real.log_mul (Real.sqrt_pos.mpr h1).ne' (Real.exp_pos _).ne',
      Real.log_sqrt h1.le, Real.log_exp]
    simp only [Pi.add_apply]
    ring
  rw [hfun_eq]
  have hsum_int : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      ∑ α : ι, ((1 / 2 : ℝ) * Real.log (1 + (vU α : ℝ) / (vε : ℝ)) -
        (p.2 α) ^ 2 / (2 * (vε : ℝ)) +
        (p.1 α + p.2 α) ^ 2 / (2 * ((vU α : ℝ) + (vε : ℝ))))) P := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm_int a).add ih
  refine ⟨hsum_int, ?_⟩
  rw [my_integral_finset_sum Finset.univ fun α _ => hterm_int α]
  simp_rw [hterm_eq, ← Finset.mul_sum]

private lemma disc_mi_gaussian_prod_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (vU : ι → ℝ≥0) {vε : ℝ≥0} (hvε : vε ≠ 0)
    (A_part B_part : MeasPartition (MeasurableSpace.pi : MeasurableSpace (ι → ℝ))) :
    let μU := Measure.pi (fun α : ι => gaussianReal 0 (vU α))
    let μZ := Measure.pi (fun _ : ι => gaussianReal 0 vε)
    let P := μU.prod μZ
    let A_lift := pullPartition A_part
      (measurable_fst : Measurable (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)))
    let B_lift := pullPartition B_part
      (measurable_fst.add measurable_snd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2))
    shannonEntropy P A_lift - discCondEntropy P A_lift B_lift ≤
      (1 / 2 : ℝ) * ∑ α : ι, Real.log (1 + (vU α : ℝ) / (vε : ℝ)) := by
  intro μU μZ P A_lift B_lift
  set μY : Measure (ι → ℝ) := Measure.pi (fun α : ι => gaussianReal 0 (vU α + vε))
  set Q : Measure ((ι → ℝ) × (ι → ℝ)) := μU.prod μY
  let ρ : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => ∏ α : ι, gaussRatio (vU α) vε (p.1 α) (p.2 α)
  have hρ_pos : ∀ p, 0 < ρ p := fun p =>
    Finset.prod_pos fun α _ => gaussRatio_pos (vU α) hvε (p.1 α) (p.2 α)
  have hρ_meas : Measurable ρ :=
    measurable_finset_prod_real Finset.univ
      (fun α (p : (ι → ℝ) × (ι → ℝ)) =>
        gaussRatio (vU α) vε (p.1 α) (p.2 α)) fun α _ =>
      measurable_gaussRatio_comp (vU α) vε
        ((measurable_pi_apply α).comp measurable_fst)
        ((measurable_pi_apply α).comp measurable_snd)
  have hρ_lintegral : ∀ {F : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ p, F (p.1, p.1 + p.2) ∂P = ∫⁻ p, ENNReal.ofReal (ρ p) * F p ∂Q :=
    fun hF => lintegral_pi_gaussianReal_add vU hvε hF
  -- 1. Integrability and transfer of `∫ ρ * h ∂Q = ∫ h (u, u + z) ∂P`
  have hρ_int : Integrable ρ Q := by
    refine ⟨hρ_meas.aestronglyMeasurable, ?_⟩
    have h1 := hρ_lintegral (F := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at h1
    have hnorm : (∫⁻ p, ‖ρ p‖ₑ ∂Q) = ∫⁻ p, ENNReal.ofReal (ρ p) ∂Q :=
      lintegral_congr fun p => by rw [Real.eNorm_eq_ofReal (hρ_pos p).le]
    rw [HasFiniteIntegral, hnorm, ← h1]
    exact ENNReal.one_lt_top
  have htransfer : ∀ {h : (ι → ℝ) × (ι → ℝ) → ℝ}, Measurable h →
      Integrable (fun p => h (p.1, p.1 + p.2)) P →
      Integrable (fun p => ρ p * h p) Q ∧
        ∫ p, ρ p * h p ∂Q = ∫ p, h (p.1, p.1 + p.2) ∂P := by
    intro h hh hIntP
    have hmeas_ρh : Measurable (fun p => ρ p * h p) := hρ_meas.mul hh
    have hfin : HasFiniteIntegral (fun p => ρ p * h p) Q := by
      rw [HasFiniteIntegral]
      have h1 := hρ_lintegral (F := fun p => ‖h p‖ₑ) hh.eNorm
      have h2 : (∫⁻ p, ‖ρ p * h p‖ₑ ∂Q) = ∫⁻ p, ENNReal.ofReal (ρ p) * ‖h p‖ₑ ∂Q := by
        refine lintegral_congr fun p => ?_
        rw [eNorm_mul, Real.eNorm_eq_ofReal (hρ_pos p).le]
      rw [h2, ← h1]
      exact hIntP.2
    have hIntQ : Integrable (fun p => ρ p * h p) Q := ⟨hmeas_ρh.aestronglyMeasurable, hfin⟩
    refine ⟨hIntQ, ?_⟩
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntQ,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntP]
    have hpos_m : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (h p)) :=
      ENNReal.measurable_ofReal.comp hh
    have hneg_m : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (-h p)) :=
      ENNReal.measurable_ofReal.comp hh.neg
    have hpos : (∫⁻ p, ENNReal.ofReal (ρ p * h p) ∂Q) =
        ∫⁻ p, ENNReal.ofReal (h (p.1, p.1 + p.2)) ∂P := by
      rw [hρ_lintegral hpos_m]
      refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_mul (hρ_pos p).le]
    have hneg : (∫⁻ p, ENNReal.ofReal (-(ρ p * h p)) ∂Q) =
        ∫⁻ p, ENNReal.ofReal (-(h (p.1, p.1 + p.2))) ∂P := by
      rw [hρ_lintegral hneg_m]
      refine lintegral_congr fun p => ?_
      rw [← mul_neg, ENNReal.ofReal_mul (hρ_pos p).le]
    rw [hpos, hneg]
  have hlog_P_int_and_eq := integral_log_gaussRatio_prod vU hvε
  have ⟨hρlog_int, hρlog_eq⟩ :=
    htransfer (Real.measurable_log.comp hρ_meas) hlog_P_int_and_eq.1
  -- 2. Relate cell measures `p_{ij}, a_i, b_j` to `Q` and `∫_{A_i × B_j} ρ ∂Q`
  have hP_B : ∀ j : Fin B_part.n, P (B_lift.parts j) = μY (B_part.parts j) := by
    intro j
    have hmap := map_add_pi_gaussianReal vU vε
    have hadd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) :=
      measurable_fst.add measurable_snd
    change P ((fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2) ⁻¹' B_part.parts j) = μY (B_part.parts j)
    rw [← Measure.map_apply hadd (B_part.meas j), hmap]
  have hP_A : ∀ i : Fin A_part.n, P (A_lift.parts i) = μU (A_part.parts i) := by
    intro i
    have hset : A_lift.parts i = A_part.parts i ×ˢ Set.univ := by
      ext p; simp [A_lift, pullPartition]
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
  have hP_cell : ∀ (i : Fin A_part.n) (j : Fin B_part.n),
      (P (A_lift.parts i ∩ B_lift.parts j)).toReal =
        ∫ p in A_part.parts i ×ˢ B_part.parts j, ρ p ∂Q := by
    intro i j
    let S := A_part.parts i ×ˢ B_part.parts j
    have hS : MeasurableSet S := (A_part.meas i).prod (B_part.meas j)
    have h1 := hρ_lintegral (F := S.indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞))
      (measurable_const.indicator hS)
    have hlhs : (∫⁻ p, S.indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞) (p.1, p.1 + p.2) ∂P) =
        P (A_lift.parts i ∩ B_lift.parts j) := by
      have hind : (fun p : (ι → ℝ) × (ι → ℝ) =>
            S.indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞) (p.1, p.1 + p.2)) =
          (A_lift.parts i ∩ B_lift.parts j).indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞) := by
        funext p
        by_cases hp : p ∈ A_lift.parts i ∩ B_lift.parts j
        · have hpS : (p.1, p.1 + p.2) ∈ S := by
            simp only [Set.mem_inter_iff, A_lift, B_lift, pullPartition, Set.mem_preimage] at hp
            exact ⟨hp.1, hp.2⟩
          simp [hp, hpS]
        · have hpS : (p.1, p.1 + p.2) ∉ S := fun h => hp ⟨h.1, h.2⟩
          simp [hp, hpS]
      rw [hind, lintegral_indicator_one ((A_lift.meas i).inter (B_lift.meas j))]
    have hrhs : (∫⁻ p, ENNReal.ofReal (ρ p) * S.indicator 1 p ∂Q) =
        ∫⁻ p in S, ENNReal.ofReal (ρ p) ∂Q := by
      rw [← lintegral_indicator hS]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ S <;> simp [hp]
    rw [hlhs, hrhs] at h1
    rw [h1, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun p => (hρ_pos p).le) hρ_meas.aestronglyMeasurable]
  -- 3. Tangent-line Gibbs inequality on each cell `A_i × B_j`
  have hcell_bound : ∀ (i : Fin A_part.n) (j : Fin B_part.n),
      let pij := (P (A_lift.parts i ∩ B_lift.parts j)).toReal
      let ai := (P (A_lift.parts i)).toReal
      let bj := (P (B_lift.parts j)).toReal
      pij * Real.log pij - pij * Real.log ai - pij * Real.log bj ≤
        ∫ p in A_part.parts i ×ˢ B_part.parts j, ρ p * Real.log (ρ p) ∂Q := by
    intro i j
    dsimp only
    set pij := (P (A_lift.parts i ∩ B_lift.parts j)).toReal
    set ai := (P (A_lift.parts i)).toReal
    set bj := (P (B_lift.parts j)).toReal
    set S := A_part.parts i ×ˢ B_part.parts j
    have hS : MeasurableSet S := (A_part.meas i).prod (B_part.meas j)
    have hQ_S : Q.real S = ai * bj := by
      change (Q S).toReal = ai * bj
      rw [Measure.prod_prod, ENNReal.toReal_mul, ← hP_A i, ← hP_B j]
    by_cases hpij : pij = 0
    · rw [hpij, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero]
      have hQS0 : Q S = 0 := by
        have hint0 : ∫ p in S, ρ p ∂Q = 0 := (hP_cell i j).symm.trans hpij
        have hae0 : ∀ᵐ p ∂(Q.restrict S), ρ p = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun p => (hρ_pos p).le) hρ_int.integrableOn).mp hint0
        have hae_false : ∀ᵐ p ∂(Q.restrict S), False :=
          hae0.mono fun p hp => (hρ_pos p).ne' hp
        have hres0 : Q.restrict S Set.univ = 0 := by
          simpa using (ae_iff.mp hae_false)
        simpa [Measure.restrict_apply_univ] using hres0
      have hrestrict0 : Q.restrict S = 0 := Measure.restrict_eq_zero.mpr hQS0
      rw [hrestrict0, integral_zero_measure]
    · have hpij_pos : 0 < pij := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpij)
      have hai_pos : 0 < ai := hpij_pos.trans_le
        (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_left))
      have hbj_pos : 0 < bj := hpij_pos.trans_le
        (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_right))
      have hqij_pos : 0 < ai * bj := mul_pos hai_pos hbj_pos
      set c : ℝ := pij / (ai * bj)
      have hc_pos : 0 < c := div_pos hpij_pos hqij_pos
      have hpt : ∀ p, ρ p * Real.log c + (ρ p - c) ≤ ρ p * Real.log (ρ p) := by
        intro p
        have hr_pos : 0 < ρ p := hρ_pos p
        have hlog_le : Real.log (c / ρ p) ≤ c / ρ p - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hc_pos hr_pos)
        rw [Real.log_div hc_pos.ne' hr_pos.ne'] at hlog_le
        have hmul := mul_le_mul_of_nonneg_left hlog_le hr_pos.le
        have hdiv : ρ p * (c / ρ p - 1) = c - ρ p := by field_simp [hr_pos.ne']
        linarith
      have hmul_int : IntegrableOn (fun p => ρ p * Real.log c) S Q :=
        (hρ_int.mul_const _).integrableOn
      have hsub_int : IntegrableOn (fun p => ρ p - c) S Q :=
        (hρ_int.sub (integrable_const c)).integrableOn
      have hInt_lhs : IntegrableOn (fun p => ρ p * Real.log c + (ρ p - c)) S Q :=
        hmul_int.add hsub_int
      have hmono := setIntegral_mono_on hInt_lhs hρlog_int.integrableOn hS (fun p _ => hpt p)
      have hlhs_val :
          ∫ p in S, (ρ p * Real.log c + (ρ p - c)) ∂Q =
            pij * Real.log pij - pij * Real.log ai - pij * Real.log bj := by
        rw [integral_add hmul_int hsub_int,
          integral_sub hρ_int.integrableOn (integrable_const c).integrableOn,
          integral_mul_const, setIntegral_const, smul_eq_mul,
          ← hP_cell i j, hQ_S]
        have hcp : ai * bj * c = pij := by
          dsimp only [c]; field_simp [hqij_pos.ne']
        have hlogc : Real.log c = Real.log pij - Real.log ai - Real.log bj := by
          dsimp only [c]
          rw [Real.log_div hpij_pos.ne' hqij_pos.ne', Real.log_mul hai_pos.ne' hbj_pos.ne']
          ring
        rw [hcp, hlogc]
        ring
      rwa [hlhs_val] at hmono
  -- 4. Rewrite `shannonEntropy P A_lift - discCondEntropy P A_lift B_lift` as the double sum
  have hmi_eq :
      shannonEntropy P A_lift - discCondEntropy P A_lift B_lift =
        ∑ i : Fin A_part.n, ∑ j : Fin B_part.n,
          ((P (A_lift.parts i ∩ B_lift.parts j)).toReal *
              Real.log (P (A_lift.parts i ∩ B_lift.parts j)).toReal -
            (P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (A_lift.parts i)).toReal -
            (P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (B_lift.parts j)).toReal) := by
    unfold discCondEntropy
    rw [shannonEntropy_join_sum]
    unfold shannonEntropy
    simp only [Real.negMulLog, neg_mul]
    have hA_sum :
        ∑ i : Fin A_lift.n, -((P (A_lift.parts i)).toReal * Real.log (P (A_lift.parts i)).toReal) =
          ∑ i : Fin A_lift.n, ∑ j : Fin B_lift.n,
            -((P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (A_lift.parts i)).toReal) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul,
        partition_measure_toReal_sum_inter P B_lift (A_lift.meas i)]
    have hB_sum :
        ∑ j : Fin B_lift.n, -((P (B_lift.parts j)).toReal * Real.log (P (B_lift.parts j)).toReal) =
          ∑ i : Fin A_lift.n, ∑ j : Fin B_lift.n,
            -((P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (B_lift.parts j)).toReal) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hsum : ∑ i : Fin A_lift.n, (P (A_lift.parts i ∩ B_lift.parts j)).toReal =
          (P (B_lift.parts j)).toReal := by
        simpa only [Set.inter_comm] using
          (partition_measure_toReal_sum_inter P A_lift (B_lift.meas j))
      rw [hsum]
    change (∑ i : Fin A_lift.n, -((P (A_lift.parts i)).toReal * Real.log (P (A_lift.parts i)).toReal)) -
        ((∑ i : Fin A_lift.n, ∑ j : Fin B_lift.n,
            -((P (A_lift.parts i ∩ B_lift.parts j)).toReal *
              Real.log (P (A_lift.parts i ∩ B_lift.parts j)).toReal)) -
          ∑ j : Fin B_lift.n, -((P (B_lift.parts j)).toReal * Real.log (P (B_lift.parts j)).toReal)) = _
    rw [hA_sum, hB_sum]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- 5. Sum cell bounds over `(i, j)` to recover `∫ ρ * log ρ ∂Q = (1/2) * ∑ log (1 + vU / vε)`
  have hsum_cells :
      ∑ i : Fin A_part.n, ∑ j : Fin B_part.n,
        ∫ p in A_part.parts i ×ˢ B_part.parts j, ρ p * Real.log (ρ p) ∂Q =
      ∫ p, ρ p * Real.log (ρ p) ∂Q := by
    rw [← Fintype.sum_prod_type']
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Fin A_part.n × Fin B_part.n)) : Set (Fin A_part.n × Fin B_part.n))
        (fun q => A_part.parts q.1 ×ˢ B_part.parts q.2) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      rintro p ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩
      by_cases h1 : q₁.1 = q₂.1
      · have h2 : q₁.2 ≠ q₂.2 := fun h => hne (Prod.ext h1 h)
        exact Set.disjoint_left.mp (B_part.disj h2) hp2 hq2
      · exact Set.disjoint_left.mp (A_part.disj h1) hp1 hq1
    have hcover : (⋃ q ∈ (Finset.univ : Finset (Fin A_part.n × Fin B_part.n)),
        A_part.parts q.1 ×ˢ B_part.parts q.2) = Set.univ := by
      ext p
      simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_prod, Set.mem_univ,
        iff_true]
      have h1 : p.1 ∈ ⋃ i, A_part.parts i := by rw [A_part.cover]; trivial
      have h2 : p.2 ∈ ⋃ j, B_part.parts j := by rw [B_part.cover]; trivial
      rcases Set.mem_iUnion.mp h1 with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp h2 with ⟨j, hj⟩
      exact ⟨(i, j), hi, hj⟩
    have hbiUnion : ∀ (t : Finset (Fin A_part.n × Fin B_part.n)),
        ∫ p in ⋃ q ∈ t, A_part.parts q.1 ×ˢ B_part.parts q.2, ρ p * Real.log (ρ p) ∂Q =
          ∑ q ∈ t, ∫ p in A_part.parts q.1 ×ˢ B_part.parts q.2, ρ p * Real.log (ρ p) ∂Q := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | @insert q s hq ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hq, setIntegral_union, ih]
        · exact Set.disjoint_iUnion₂_right.mpr fun q' hq' =>
            hdisj (Finset.mem_univ q) (Finset.mem_univ q') (fun h => hq (h ▸ hq'))
        · exact MeasurableSet.biUnion s.countable_toSet fun q' _ =>
            (A_part.meas q'.1).prod (B_part.meas q'.2)
        · exact hρlog_int.integrableOn
        · exact hρlog_int.integrableOn
    rw [← hbiUnion Finset.univ, hcover, setIntegral_univ]
  calc
    shannonEntropy P A_lift - discCondEntropy P A_lift B_lift
      = ∑ i : Fin A_part.n, ∑ j : Fin B_part.n,
          ((P (A_lift.parts i ∩ B_lift.parts j)).toReal *
              Real.log (P (A_lift.parts i ∩ B_lift.parts j)).toReal -
            (P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (A_lift.parts i)).toReal -
            (P (A_lift.parts i ∩ B_lift.parts j)).toReal * Real.log (P (B_lift.parts j)).toReal) :=
        hmi_eq
    _ ≤ ∑ i : Fin A_part.n, ∑ j : Fin B_part.n,
          ∫ p in A_part.parts i ×ˢ B_part.parts j, ρ p * Real.log (ρ p) ∂Q :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcell_bound i j
    _ = ∫ p, ρ p * Real.log (ρ p) ∂Q := hsum_cells
    _ = ∫ p, Real.log (ρ (p.1, p.1 + p.2)) ∂P := hρlog_eq
    _ = (1 / 2 : ℝ) * ∑ α : ι, Real.log (1 + (vU α : ℝ) / (vε : ℝ)) := hlog_P_int_and_eq.2

/-! ### List join of arbitrary partitions and subadditivity of conditional entropy -/

private def joinPartitionList {X : Type*} {mX : MeasurableSpace X} :
    List (MeasPartition mX) → MeasPartition mX
  | [] => MeasPartition.trivial mX
  | P :: Ps => P.join (joinPartitionList Ps)

private lemma discCondEntropy_joinPartitionList_le {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ (As Bs : List (MeasPartition mX)), As.length = Bs.length →
      discCondEntropy μ (joinPartitionList As) (joinPartitionList Bs) ≤
        ((List.zipWith (discCondEntropy μ) As Bs).sum)
  | [], [], _ => by
      simp only [joinPartitionList, List.zipWith_nil_left, List.sum_nil]
      unfold discCondEntropy
      rw [shannonEntropy_join_eq_left_of_refinesAE μ
        (fun _ => ⟨⟨0, Nat.zero_lt_one⟩, by simp [trivial_parts_eq]⟩), sub_self]
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | A :: As, B :: Bs, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      let Arest := joinPartitionList As
      let Brest := joinPartitionList Bs
      change shannonEntropy μ ((A.join Arest).join (B.join Brest)) -
          shannonEntropy μ (B.join Brest) ≤
        discCondEntropy μ A B + (List.zipWith (discCondEntropy μ) As Bs).sum
      have hjoin_eq : shannonEntropy μ ((A.join Arest).join (B.join Brest)) =
          shannonEntropy μ (Arest.join (A.join (B.join Brest))) := by
        apply shannonEntropy_eq_of_mutual_refinesAE μ
        · exact refinesAE_to_join μ
            (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_right μ _ _))
            (refinesAE_to_join μ
              (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_left μ _ _))
              (refinesAE_join_right μ _ _))
        · exact refinesAE_to_join μ
            (refinesAE_to_join μ
              (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_left μ _ _))
              (refinesAE_join_left μ _ _))
            (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_right μ _ _))
      have hchain : shannonEntropy μ ((A.join Arest).join (B.join Brest)) -
            shannonEntropy μ (B.join Brest) =
          discCondEntropy μ A (B.join Brest) +
            discCondEntropy μ Arest (A.join (B.join Brest)) := by
        unfold discCondEntropy; rw [hjoin_eq]; ring
      have h1 : discCondEntropy μ A (B.join Brest) ≤ discCondEntropy μ A B :=
        discCondEntropy_le_of_refinesAE_right μ A (refinesAE_join_left μ B Brest)
      have h2 : discCondEntropy μ Arest (A.join (B.join Brest)) ≤
          discCondEntropy μ Arest Brest :=
        discCondEntropy_le_of_refinesAE_right μ Arest
          (refinesAE_trans μ (refinesAE_join_right μ A (B.join Brest))
            (refinesAE_join_right μ B Brest))
      have hih := discCondEntropy_joinPartitionList_le μ As Bs hlen
      linarith

/-! ### Cube entropy bound and Følner limit `0` for Gaussian ray partitions -/

private lemma list_sum_map_const {α : Type*} (l : List α) (c : ℝ) :
    (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ tl _ => simp; ring

private lemma stationary_gaussian_cube_ray_entropy_le
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction r Ω μ (torusProdMeasure r ν))
    (L : ℕ) (q : ℝ) {vε : ℝ≥0} (hvε : vε ≠ 0) :
    let cubeEmbed : (Fin r → Fin L) → (Fin r → ℤ) := fun u c => (u c : ℤ)
    let Rq : MeasPartition mΩ :=
      twoPartOfSet {ω : Ω | G.X 0 ω ≤ q} (measurableSet_le (G.measurable_X 0) measurable_const)
    let cubeList : List (Fin r → ℤ) := ((Finset.univ : Finset (Fin r → Fin L)).toList).map cubeEmbed
    shannonEntropy μ (joinAlongList G.T Rq cubeList) ≤
      (1 / 2 : ℝ) * Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
        (vε : ℝ)⁻¹ • tensorCov ν r L).det) +
        ((L ^ r : ℕ) : ℝ) * raySmoothCondEnt q vε := by
  intro cubeEmbed Rq cubeList
  let ι := Fin r → Fin L
  let hTC := toeplitzCov_isHermitian ν L
  have hTC_psd := toeplitzCov_posSemidef ν L
  let lam : Fin L → ℝ := hTC.eigenvalues
  have hlam_nonneg : ∀ k : Fin L, 0 ≤ lam k := fun k => hTC_psd.eigenvalues_nonneg k
  let U_mat : Matrix (Fin L) (Fin L) ℝ := (hTC.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ)
  have hU_orth1 : U_matᵀ * U_mat = 1 := by
    have h1 : star U_mat * U_mat = 1 := Unitary.coe_star_mul_self hTC.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hU_orth2 : U_mat * U_matᵀ = 1 := by
    have h1 : U_mat * star U_mat = 1 := Unitary.coe_mul_star_self hTC.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  have hU_diag : U_matᵀ * (toeplitzCov ν L * U_mat) = Matrix.diagonal lam := by
    rw [← Matrix.mul_assoc]
    have h1 : star U_mat * toeplitzCov ν L * U_mat = Matrix.diagonal lam := by
      simpa [U_mat, lam, Unitary.conjStarAlgAut_apply] using hTC.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
  let W : Matrix ι ι ℝ := fun u α => ∏ c : Fin r, U_mat (u c) (α c)
  have hWWT : W * Wᵀ = 1 := by
    ext u w
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W]
    calc ∑ α : ι, (∏ c : Fin r, U_mat (u c) (α c)) * (∏ c : Fin r, U_mat (w c) (α c))
        = ∑ α : ι, ∏ c : Fin r, (U_mat (u c) (α c) * U_mat (w c) (α c)) :=
            Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
      _ = ∏ c : Fin r, ∑ k : Fin L, U_mat (u c) k * U_mat (w c) k :=
            (Fintype.prod_sum (fun c k => U_mat (u c) k * U_mat (w c) k)).symm
      _ = ∏ c : Fin r, (U_mat * U_matᵀ) (u c) (w c) := rfl
      _ = ∏ c : Fin r, (1 : Matrix (Fin L) (Fin L) ℝ) (u c) (w c) := by simp_rw [hU_orth2]
      _ = (1 : Matrix ι ι ℝ) u w := by
            by_cases huw : u = w
            · subst huw; simp
            · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp huw
              rw [Matrix.one_apply_ne huw]
              exact Finset.prod_eq_zero (Finset.mem_univ c₀) (Matrix.one_apply_ne hc₀)
  have hWTW_cov : Wᵀ * tensorCov ν r L * W =
      Matrix.diagonal (fun α : ι => ∏ c : Fin r, lam (α c)) := by
    have hTW : tensorCov ν r L * W =
        fun u β => ∏ c : Fin r, (toeplitzCov ν L * U_mat) (u c) (β c) := by
      ext u β
      simp only [Matrix.mul_apply, tensorCov, W]
      calc ∑ w : ι, (∏ c : Fin r, toeplitzCov ν L (u c) (w c)) * (∏ c : Fin r, U_mat (w c) (β c))
          = ∑ w : ι, ∏ c : Fin r, (toeplitzCov ν L (u c) (w c) * U_mat (w c) (β c)) :=
              Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
        _ = ∏ c : Fin r, ∑ k : Fin L, toeplitzCov ν L (u c) k * U_mat k (β c) :=
              (Fintype.prod_sum (fun c k => toeplitzCov ν L (u c) k * U_mat k (β c))).symm
        _ = ∏ c : Fin r, (toeplitzCov ν L * U_mat) (u c) (β c) := rfl
    rw [Matrix.mul_assoc, hTW]
    ext α β
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W]
    calc ∑ u : ι, (∏ c : Fin r, U_mat (u c) (α c)) *
            (∏ c : Fin r, (toeplitzCov ν L * U_mat) (u c) (β c))
        = ∑ u : ι, ∏ c : Fin r, (U_mat (u c) (α c) * (toeplitzCov ν L * U_mat) (u c) (β c)) :=
            Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm
      _ = ∏ c : Fin r, ∑ k : Fin L, U_mat k (α c) * (toeplitzCov ν L * U_mat) k (β c) :=
            (Fintype.prod_sum (fun c k => U_mat k (α c) * (toeplitzCov ν L * U_mat) k (β c))).symm
      _ = ∏ c : Fin r, (U_matᵀ * (toeplitzCov ν L * U_mat)) (α c) (β c) := rfl
      _ = ∏ c : Fin r, (Matrix.diagonal lam) (α c) (β c) := by simp_rw [hU_diag]
      _ = Matrix.diagonal (fun α' : ι => ∏ c : Fin r, lam (α' c)) α β := by
            by_cases hαβ : α = β
            · subst hαβ; simp
            · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hαβ
              rw [Matrix.diagonal_apply_ne _ hαβ]
              exact Finset.prod_eq_zero (Finset.mem_univ c₀) (Matrix.diagonal_apply_ne _ hc₀)
  -- Covariance of `U_vec ω u := G.X (cubeEmbed u) ω` is `tensorCov ν r L u w`
  let U_vec : Ω → (ι → ℝ) := fun ω u => G.X (cubeEmbed u) ω
  have hU_cov : ∀ u w : ι, ∫ ω, U_vec ω u * U_vec ω w ∂μ = tensorCov ν r L u w := by
    intro u w
    dsimp [U_vec]
    rw [G.cov_eq (cubeEmbed u) (cubeEmbed w)]
    have htc : ∀ θ : Fin r → AddCircle (1 : ℝ),
        torusChar (cubeEmbed u - cubeEmbed w) θ =
          ∏ c : Fin r, AddCircle.fourier ((u c : ℤ) - (w c : ℤ)) (θ c) := by
      intro θ
      unfold torusChar
      refine Finset.prod_congr rfl fun c _ => toCircle_zpow_eq_fourier (θ c) _
    have htf : torusFourier (torusProdMeasure r ν) (cubeEmbed u - cubeEmbed w) =
        ∏ c : Fin r, ∫ t, AddCircle.fourier ((u c : ℤ) - (w c : ℤ)) t ∂ν := by
      unfold torusFourier torusProdMeasure
      simp_rw [htc]
      exact MeasureTheory.integral_fintype_prod_eq_prod _
    rw [htf]
    have hreal_fac : ∀ c : Fin r,
        (∫ t, AddCircle.fourier ((u c : ℤ) - (w c : ℤ)) t ∂ν) =
          (toeplitzCov ν L (u c) (w c) : ℂ) := by
      intro c
      apply Complex.ext
      · rfl
      · simpa using fourier_integral_im_eq_zero_of_symm ν hν_symm ((u c : ℤ) - (w c : ℤ))
    simp_rw [hreal_fac]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
    rfl
  -- Joint Gaussian law of `U_vec` and eigenbasis rotation `U_tilde ω := Wᵀ *ᵥ U_vec ω`
  let I_fin : Finset (Fin r → ℤ) := Finset.univ.image cubeEmbed
  let L_proj : (I_fin → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f u => f ⟨cubeEmbed u, Finset.mem_image_of_mem cubeEmbed (Finset.mem_univ u)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hU_gauss : HasGaussianLaw U_vec μ := (G.isGaussian.hasGaussianLaw I_fin).map L_proj
  let L_WT : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin Wᵀ)
  let U_tilde : Ω → (ι → ℝ) := L_WT ∘ U_vec
  have hUt_gauss : HasGaussianLaw U_tilde μ := hU_gauss.map L_WT
  have hUt_meas : Measurable U_tilde :=
    L_WT.continuous.measurable.comp (Measurable.of_eval fun u => G.measurable_X (cubeEmbed u))
  have hX_int : ∀ u : ι, Integrable (G.X (cubeEmbed u)) μ :=
    fun u => (G.isGaussian.hasGaussianLaw_eval (cubeEmbed u)).integrable
  have hX_prod_int : ∀ u w : ι, Integrable (fun ω => G.X (cubeEmbed u) ω * G.X (cubeEmbed w) ω) μ :=
    fun u w => (G.isGaussian.hasGaussianLaw_eval (cubeEmbed u)).memLp_two.integrable_mul
      (G.isGaussian.hasGaussianLaw_eval (cubeEmbed w)).memLp_two
  have hUt_mean : ∀ α : ι, ∫ ω, U_tilde ω α ∂μ = 0 := by
    intro α
    have hfun : (fun ω => U_tilde ω α) = fun ω => ∑ u : ι, W u α * G.X (cubeEmbed u) ω := by
      funext ω
      simp only [U_tilde, L_WT, U_vec, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hfun, my_integral_finset_sum Finset.univ fun u _ => (hX_int u).const_mul _]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [integral_const_mul, G.centered (cubeEmbed u), mul_zero]
  have hUt_cov : ∀ α β : ι,
      cov[fun ω => U_tilde ω α, fun ω => U_tilde ω β; μ] =
        (Matrix.diagonal (fun α' : ι => ∏ c : Fin r, lam (α' c))) α β := by
    intro α β
    rw [covariance, hUt_mean α, hUt_mean β]
    simp only [sub_zero]
    have hexp : (fun ω => U_tilde ω α * U_tilde ω β) =
        fun ω => ∑ u : ι, ∑ w : ι,
          (W u α * W w β) * (G.X (cubeEmbed u) ω * G.X (cubeEmbed w) ω) := by
      funext ω
      simp only [U_tilde, L_WT, U_vec, Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hexp, my_integral_finset_sum Finset.univ fun u _ =>
      my_integrable_finset_sum Finset.univ fun w _ => (hX_prod_int u w).const_mul _]
    trans (Wᵀ * tensorCov ν r L * W) α β
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ u : ι, ∫ ω, (∑ w : ι, (W u α * W w β) *
              (G.X (cubeEmbed u) ω * G.X (cubeEmbed w) ω)) ∂μ
          = ∑ u : ι, ∑ w : ι, (W u α * W w β) * tensorCov ν r L u w := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [my_integral_finset_sum Finset.univ fun w _ => (hX_prod_int u w).const_mul _]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [integral_const_mul]
            congr 1
            exact hU_cov u w
        _ = ∑ w : ι, (∑ u : ι, W u α * tensorCov ν r L u w) * W w β := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => by ring
    · rw [hWTW_cov]
  let vU : ι → ℝ≥0 := fun α =>
    ⟨∏ c : Fin r, lam (α c), Finset.prod_nonneg fun c _ => hlam_nonneg (α c)⟩
  have hUt_indep : iIndepFun (fun α ω => U_tilde ω α) μ :=
    hUt_gauss.iIndepFun_of_covariance_eq_zero fun α β hαβ => by
      rw [hUt_cov α β, Matrix.diagonal_apply_ne _ hαβ]
  have hUt_marg : ∀ α : ι, μ.map (fun ω => U_tilde ω α) = gaussianReal 0 (vU α) := by
    intro α
    rw [(hUt_gauss.eval α).map_eq_gaussianReal, hUt_mean α]
    congr 1
    have hvar : Var[fun ω => U_tilde ω α; μ] = (vU α : ℝ) := by
      rw [← covariance_self (X := fun ω => U_tilde ω α)
        (((measurable_pi_apply α).comp hUt_meas).aemeasurable),
        hUt_cov α α, Matrix.diagonal_apply_eq]
      rfl
    rw [hvar]; ext; simp [NNReal.coe_nonneg]
  have hUt_map : μ.map U_tilde = Measure.pi (fun α : ι => gaussianReal 0 (vU α)) := by
    have hind_pi : μ.map (fun ω α => U_tilde ω α) =
        Measure.pi (fun α => μ.map (fun ω => U_tilde ω α)) :=
      (iIndepFun_iff_map_fun_eq_pi_map (f := fun α ω => U_tilde ω α)
        (fun α => ((measurable_pi_apply α).comp hUt_meas).aemeasurable)).mp hUt_indep
    change μ.map (fun ω α => U_tilde ω α) = _
    rw [hind_pi]
    congr 1; funext α; exact hUt_marg α
  -- Build ray partitions on `ι → ℝ` matching `Rq.comap (G.T.act (cubeEmbed u))` via `W *ᵥ x`!
  let rayCoord : ι → MeasPartition (MeasurableSpace.pi : MeasurableSpace (ι → ℝ)) := fun u =>
    twoPartOfSet {x : ι → ℝ | (W *ᵥ x) u ≤ q}
      (measurableSet_le
        (((measurable_pi_apply u).comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)).continuous.measurable))
        measurable_const)
  let L_ι : List ι := (Finset.univ : Finset ι).toList
  let A_part := joinPartitionList (L_ι.map rayCoord)
  let μU := Measure.pi (fun α : ι => gaussianReal 0 (vU α))
  let μZ := Measure.pi (fun _ : ι => gaussianReal 0 vε)
  let P := μU.prod μZ
  let A_lift := pullPartition A_part
    (measurable_fst : Measurable (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)))
  let B_lift := pullPartition A_part
    (measurable_fst.add measurable_snd : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2))
  -- 1. `shannonEntropy μ (joinAlongList G.T Rq cubeList) = shannonEntropy P A_lift`
  have hent_eq : shannonEntropy μ (joinAlongList G.T Rq cubeList) = shannonEntropy P A_lift := by
    have hP_fst : P.map Prod.fst = μU := by
      simp [P, Measure.map_fst_prod, measure_univ]
    rw [← shannonEntropy_map_eq P measurable_fst A_part, hP_fst]
    dsimp only [μU]
    rw [← hUt_map, shannonEntropy_map_eq μ hUt_meas A_part]
    -- Show `joinAlongList G.T Rq (M.map cubeEmbed)` and `pullPartition (joinPartitionList (M.map rayCoord)) hUt_meas`
    -- have identical `.n` and `.parts` for every `M : List ι`!
    have hW_recover : ∀ (ω : Ω) (u : ι), (W *ᵥ U_tilde ω) u = G.X (cubeEmbed u) ω := by
      intro ω u
      have hm : W *ᵥ U_tilde ω = U_vec ω := by
        dsimp [U_tilde, L_WT]
        change W *ᵥ (Wᵀ *ᵥ U_vec ω) = U_vec ω
        rw [Matrix.mulVec_mulVec, hWWT, Matrix.one_mulVec]
      exact congrFun hm u
    have hcoord_part : ∀ (u : ι) (i : Fin 2),
        (Rq.comap (G.T.mp (cubeEmbed u)).measurable).parts i =
          (pullPartition (rayCoord u) hUt_meas).parts i := by
      intro u i
      ext ω
      have hstat : G.X 0 (G.T.act (cubeEmbed u) ω) = G.X (cubeEmbed u) ω := by
        rw [G.stationary (cubeEmbed u) 0 ω, zero_add]
      fin_cases i <;>
        simp [Rq, rayCoord, twoPartOfSet, MeasPartition.comap, pullPartition, hstat,
          hW_recover ω u]
    have hlist_ent : ∀ M : List ι,
        shannonEntropy μ (joinAlongList G.T Rq (M.map cubeEmbed)) =
          shannonEntropy μ (pullPartition (joinPartitionList (M.map rayCoord)) hUt_meas) := by
      intro M
      apply shannonEntropy_eq_of_mutual_refinesAE μ
      · have href1 : ∀ M' : List ι,
            RefinesAE μ (joinAlongList G.T Rq (M'.map cubeEmbed))
              (pullPartition (joinPartitionList (M'.map rayCoord)) hUt_meas) := by
          intro M'
          induction M' with
          | nil =>
              intro i
              refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
              change μ (_ \ Set.univ) = 0
              simp
          | cons u us ih =>
              intro p
              let p' : Fin ((Rq.comap (G.T.mp (cubeEmbed u)).measurable).n *
                  (joinAlongList G.T Rq (us.map cubeEmbed)).n) := p
              rcases ih (finProdFinEquiv.symm p').2 with ⟨j2, hj2⟩
              let j1 : Fin (rayCoord u).n := (finProdFinEquiv.symm p').1
              let j2' : Fin (joinPartitionList (us.map rayCoord)).n := j2
              let p_join : Fin ((rayCoord u).join (joinPartitionList (us.map rayCoord))).n :=
                finProdFinEquiv (j1, j2')
              let q_idx : Fin (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord)))
                  hUt_meas).n := p_join
              refine ⟨q_idx, ?_⟩
              have hcoord_eq : (Rq.comap (G.T.mp (cubeEmbed u)).measurable).parts
                  (finProdFinEquiv.symm p').1 =
                  (pullPartition (rayCoord u) hUt_meas).parts j1 :=
                hcoord_part u j1
              have hsub : (joinAlongList G.T Rq ((u :: us).map cubeEmbed)).parts p \
                  (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hUt_meas).parts q_idx ⊆
                  (joinAlongList G.T Rq (us.map cubeEmbed)).parts (finProdFinEquiv.symm p').2 \
                    (pullPartition (joinPartitionList (us.map rayCoord)) hUt_meas).parts j2 := by
                intro ω hω
                have hq_part : (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord)))
                    hUt_meas).parts q_idx =
                    (pullPartition (rayCoord u) hUt_meas).parts j1 ∩
                      (pullPartition (joinPartitionList (us.map rayCoord)) hUt_meas).parts j2 := by
                  change U_tilde ⁻¹' (((rayCoord u).join (joinPartitionList (us.map rayCoord))).parts p_join) = _
                  rw [join_parts_eq]
                  have hs : finProdFinEquiv.symm p_join = (j1, j2') :=
                    Equiv.symm_apply_apply finProdFinEquiv (j1, j2')
                  rw [hs]; rfl
                rw [hq_part] at hω
                have hp_part : ω ∈ (Rq.comap (G.T.mp (cubeEmbed u)).measurable).parts
                    (finProdFinEquiv.symm p').1 ∧
                    ω ∈ (joinAlongList G.T Rq (us.map cubeEmbed)).parts (finProdFinEquiv.symm p').2 :=
                  hω.1
                rw [hcoord_eq] at hp_part
                exact ⟨hp_part.2, fun h2 => hω.2 ⟨hp_part.1, h2⟩⟩
              exact measure_mono_null hsub hj2
        exact href1 M
      · have href2 : ∀ M' : List ι,
            RefinesAE μ (pullPartition (joinPartitionList (M'.map rayCoord)) hUt_meas)
              (joinAlongList G.T Rq (M'.map cubeEmbed)) := by
          intro M'
          induction M' with
          | nil =>
              intro i
              refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
              change μ (_ \ Set.univ) = 0
              simp
          | cons u us ih =>
              intro p
              let p' : Fin ((rayCoord u).n * (joinPartitionList (us.map rayCoord)).n) := p
              rcases ih (finProdFinEquiv.symm p').2 with ⟨j2, hj2⟩
              let j1 : Fin (Rq.comap (G.T.mp (cubeEmbed u)).measurable).n := (finProdFinEquiv.symm p').1
              let p_join : Fin ((Rq.comap (G.T.mp (cubeEmbed u)).measurable).join
                  (joinAlongList G.T Rq (us.map cubeEmbed))).n := finProdFinEquiv (j1, j2)
              refine ⟨p_join, ?_⟩
              have hcoord_eq : (pullPartition (rayCoord u) hUt_meas).parts (finProdFinEquiv.symm p').1 =
                  (Rq.comap (G.T.mp (cubeEmbed u)).measurable).parts j1 :=
                (hcoord_part u j1).symm
              have hsub : (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hUt_meas).parts p \
                  (joinAlongList G.T Rq ((u :: us).map cubeEmbed)).parts p_join ⊆
                  (pullPartition (joinPartitionList (us.map rayCoord)) hUt_meas).parts (finProdFinEquiv.symm p').2 \
                    (joinAlongList G.T Rq (us.map cubeEmbed)).parts j2 := by
                intro ω hω
                have hq_part : ((Rq.comap (G.T.mp (cubeEmbed u)).measurable).join
                    (joinAlongList G.T Rq (us.map cubeEmbed))).parts p_join =
                    (Rq.comap (G.T.mp (cubeEmbed u)).measurable).parts j1 ∩
                      (joinAlongList G.T Rq (us.map cubeEmbed)).parts j2 := by
                  rw [join_parts_eq]
                  have hs : finProdFinEquiv.symm p_join = (j1, j2) :=
                    Equiv.symm_apply_apply finProdFinEquiv (j1, j2)
                  rw [hs]
                change ω ∈ (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hUt_meas).parts p ∧
                  ω ∉ ((Rq.comap (G.T.mp (cubeEmbed u)).measurable).join
                    (joinAlongList G.T Rq (us.map cubeEmbed))).parts p_join at hω
                rw [hq_part] at hω
                have hp_part : ω ∈ (pullPartition (rayCoord u) hUt_meas).parts (finProdFinEquiv.symm p').1 ∧
                    ω ∈ (pullPartition (joinPartitionList (us.map rayCoord)) hUt_meas).parts
                      (finProdFinEquiv.symm p').2 := hω.1
                rw [hcoord_eq] at hp_part
                exact ⟨hp_part.2, fun h2 => hω.2 ⟨hp_part.1, h2⟩⟩
              exact measure_mono_null hsub hj2
        exact href2 M
    exact hlist_ent L_ι
  -- 2. Bound `discCondEntropy P A_lift B_lift ≤ L^r * raySmoothCondEnt q vε`
  have hcond_le : discCondEntropy P A_lift B_lift ≤
      ((L ^ r : ℕ) : ℝ) * raySmoothCondEnt q vε := by
    -- Identify `A_lift` and `B_lift` with `joinPartitionList` of coordinate pullbacks!
    let A_coord : ι → MeasPartition (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) :=
      fun u => pullPartition (rayCoord u) measurable_fst
    let B_coord : ι → MeasPartition (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) :=
      fun u => pullPartition (rayCoord u) (measurable_fst.add measurable_snd)
    have hcomap_joinList : ∀ (φ : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (hφ : Measurable φ) (M : List ι),
        RefinesAE P (pullPartition (joinPartitionList (M.map rayCoord)) hφ)
          (joinPartitionList (M.map (fun u => pullPartition (rayCoord u) hφ))) ∧
        RefinesAE P (joinPartitionList (M.map (fun u => pullPartition (rayCoord u) hφ)))
          (pullPartition (joinPartitionList (M.map rayCoord)) hφ) := by
      intro φ hφ M
      induction M with
      | nil =>
          refine ⟨fun _ => ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩, fun _ => ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
          · change P (_ \ Set.univ) = 0; simp
          · change P (_ \ Set.univ) = 0; simp
      | cons u us ih =>
          refine ⟨fun p => ?_, fun p => ?_⟩
          · let p' : Fin ((rayCoord u).n * (joinPartitionList (us.map rayCoord)).n) := p
            rcases ih.1 (finProdFinEquiv.symm p').2 with ⟨j2, hj2⟩
            let j1 : Fin (pullPartition (rayCoord u) hφ).n := (finProdFinEquiv.symm p').1
            let q_join : Fin ((pullPartition (rayCoord u) hφ).join
                (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ)))).n :=
              finProdFinEquiv (j1, j2)
            refine ⟨q_join, ?_⟩
            have hsub : (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hφ).parts p \
                ((pullPartition (rayCoord u) hφ).join
                  (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ)))).parts q_join ⊆
                (pullPartition (joinPartitionList (us.map rayCoord)) hφ).parts (finProdFinEquiv.symm p').2 \
                  (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ))).parts j2 := by
              intro x hx
              have hq : ((pullPartition (rayCoord u) hφ).join
                  (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ)))).parts q_join =
                  (pullPartition (rayCoord u) hφ).parts j1 ∩
                    (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ))).parts j2 := by
                rw [join_parts_eq]
                have hs : finProdFinEquiv.symm q_join = (j1, j2) :=
                  Equiv.symm_apply_apply finProdFinEquiv (j1, j2)
                rw [hs]
              rw [hq] at hx
              have hp : x ∈ (pullPartition (rayCoord u) hφ).parts j1 ∧
                  x ∈ (pullPartition (joinPartitionList (us.map rayCoord)) hφ).parts
                    (finProdFinEquiv.symm p').2 := hx.1
              exact ⟨hp.2, fun h2 => hx.2 ⟨hp.1, h2⟩⟩
            exact measure_mono_null hsub hj2
          · let p' : Fin ((pullPartition (rayCoord u) hφ).n *
                (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ))).n) := p
            rcases ih.2 (finProdFinEquiv.symm p').2 with ⟨j2, hj2⟩
            let j1 : Fin (rayCoord u).n := (finProdFinEquiv.symm p').1
            let j2' : Fin (joinPartitionList (us.map rayCoord)).n := j2
            let q_join : Fin ((rayCoord u).join (joinPartitionList (us.map rayCoord))).n :=
              finProdFinEquiv (j1, j2')
            let q_idx : Fin (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hφ).n :=
              q_join
            refine ⟨q_idx, ?_⟩
            have hsub : ((pullPartition (rayCoord u) hφ).join
                  (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ)))).parts p \
                (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hφ).parts q_idx ⊆
                (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ))).parts
                  (finProdFinEquiv.symm p').2 \
                  (pullPartition (joinPartitionList (us.map rayCoord)) hφ).parts j2 := by
              intro x hx
              have hq : (pullPartition ((rayCoord u).join (joinPartitionList (us.map rayCoord))) hφ).parts q_idx =
                  (pullPartition (rayCoord u) hφ).parts j1 ∩
                    (pullPartition (joinPartitionList (us.map rayCoord)) hφ).parts j2 := by
                change φ ⁻¹' (((rayCoord u).join (joinPartitionList (us.map rayCoord))).parts q_join) = _
                rw [join_parts_eq]
                have hs : finProdFinEquiv.symm q_join = (j1, j2') :=
                  Equiv.symm_apply_apply finProdFinEquiv (j1, j2')
                rw [hs]; rfl
              rw [hq] at hx
              have hp : x ∈ (pullPartition (rayCoord u) hφ).parts j1 ∧
                  x ∈ (joinPartitionList (us.map (fun w => pullPartition (rayCoord w) hφ))).parts
                    (finProdFinEquiv.symm p').2 := hx.1
              exact ⟨hp.2, fun h2 => hx.2 ⟨hp.1, h2⟩⟩
            exact measure_mono_null hsub hj2
    have hA_ref := hcomap_joinList Prod.fst measurable_fst L_ι
    have hB_ref := hcomap_joinList (fun p => p.1 + p.2) (measurable_fst.add measurable_snd) L_ι
    have hcond_swap : discCondEntropy P A_lift B_lift =
        discCondEntropy P (joinPartitionList (L_ι.map A_coord))
          (joinPartitionList (L_ι.map B_coord)) := by
      unfold discCondEntropy
      have h1 : shannonEntropy P B_lift = shannonEntropy P (joinPartitionList (L_ι.map B_coord)) :=
        shannonEntropy_eq_of_mutual_refinesAE P hB_ref.1 hB_ref.2
      have h2 : shannonEntropy P (A_lift.join B_lift) =
          shannonEntropy P ((joinPartitionList (L_ι.map A_coord)).join
            (joinPartitionList (L_ι.map B_coord))) :=
        shannonEntropy_eq_of_mutual_refinesAE P
          (refinesAE_to_join P
            (refinesAE_trans P (refinesAE_join_left P _ _) hA_ref.1)
            (refinesAE_trans P (refinesAE_join_right P _ _) hB_ref.1))
          (refinesAE_to_join P
            (refinesAE_trans P (refinesAE_join_left P _ _) hA_ref.2)
            (refinesAE_trans P (refinesAE_join_right P _ _) hB_ref.2))
      rw [h1, h2]
    -- Each single coordinate `u : ι` has conditional entropy `raySmoothCondEnt q vε`!
    have hsingle_u : ∀ u : ι, discCondEntropy P (A_coord u) (B_coord u) = raySmoothCondEnt q vε := by
      intro u
      let f_u : (ι → ℝ) → ℝ := fun x => (W *ᵥ x) u
      have hf_u_lin : ∀ x y : ι → ℝ, f_u (x + y) = f_u x + f_u y := by
        intro x y; dsimp [f_u]; rw [Matrix.mulVec_add]; rfl
      have hf_u_meas : Measurable f_u :=
        (measurable_pi_apply u).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin W)).continuous.measurable
      -- `μU.map f_u = gaussianReal 0 1`:
      have hμU_fu : μU.map f_u = gaussianReal 0 1 := by
        have hcomp : μU.map f_u = μ.map (G.X (cubeEmbed u)) := by
          dsimp only [μU]
          rw [← hUt_map, Measure.map_map hf_u_meas hUt_meas]
          congr 1; funext ω
          dsimp [Function.comp_def, f_u, U_tilde, L_WT]
          change (W *ᵥ (Wᵀ *ᵥ U_vec ω)) u = G.X (cubeEmbed u) ω
          rw [Matrix.mulVec_mulVec, hWWT, Matrix.one_mulVec]
        rw [hcomp, (G.isGaussian.hasGaussianLaw_eval (cubeEmbed u)).map_eq_gaussianReal,
          G.centered (cubeEmbed u)]
        congr 1
        have hvar : Var[G.X (cubeEmbed u); μ] = 1 := by
          rw [variance_of_integral_eq_zero (G.measurable_X _).aemeasurable (G.centered _)]
          have hsq_eq : (fun ω => (G.X (cubeEmbed u) ω) ^ 2) =
              fun ω => G.X (cubeEmbed u) ω * G.X (cubeEmbed u) ω := by
            funext ω; ring
          rw [hsq_eq, G.cov_eq, sub_self]
          have : IsProbabilityMeasure (torusProdMeasure r ν) := by
            unfold torusProdMeasure; infer_instance
          unfold torusFourier torusChar
          simp [Measure.real]
        rw [hvar]; ext; simp
      -- `μZ.map f_u = gaussianReal 0 vε`:
      have hμZ_fu : μZ.map f_u = gaussianReal 0 vε := by
        have hZ_indep : iIndepFun (fun α (z : ι → ℝ) => W u α * z α) μZ := by
          have hid : iIndepFun (fun α (z : ι → ℝ) => z α) μZ := by
            rw [iIndepFun_iff_map_fun_eq_pi_map (fun α => (measurable_pi_apply α).aemeasurable)]
            have hid_fun : (fun (z : ι → ℝ) (α : ι) => z α) = id := rfl
            rw [hid_fun, Measure.map_id]
            dsimp only [μZ]
            congr 1; funext α
            exact ((MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 vε) α).map_eq).symm
          exact hid.comp (fun α x => W u α * x) (fun α => measurable_const_mul (W u α))
        have hZ_law_α : ∀ α : ι, μZ.map (fun z : ι → ℝ => W u α * z α) =
            gaussianReal 0 (⟨(W u α) ^ 2, sq_nonneg _⟩ * vε) := by
          intro α
          have h1 : μZ.map (fun z : ι → ℝ => W u α * z α) =
              (μZ.map (fun z : ι → ℝ => z α)).map (fun x => W u α * x) :=
            (Measure.map_map (measurable_const_mul (W u α)) (measurable_pi_apply α)).symm
          rw [h1, (MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 vε) α).map_eq,
            gaussianReal_map_const_mul, mul_zero]
          rfl
        have hZ_gauss_α : ∀ α : ι, HasGaussianLaw (fun z : ι → ℝ => W u α * z α) μZ := by
          intro α
          exact ⟨((measurable_const_mul (W u α)).comp (measurable_pi_apply α)).aemeasurable,
            by rw [hZ_law_α α]; infer_instance⟩
        have hf_sum : f_u = ∑ α : ι, (fun z : ι → ℝ => W u α * z α) := by
          funext z; simp [f_u, Matrix.mulVec, dotProduct]
        have hf_gauss : HasGaussianLaw f_u μZ := by
          rw [hf_sum]
          exact hZ_indep.hasGaussianLaw_sum hZ_gauss_α
        rw [hf_gauss.map_eq_gaussianReal]
        have hmean0 : ∫ z, f_u z ∂μZ = 0 := by
          have h1 : f_u = fun z : ι → ℝ => ∑ α : ι, W u α * z α := by
            funext z; simp [f_u, Matrix.mulVec, dotProduct]
          rw [h1, my_integral_finset_sum Finset.univ fun α _ => (hZ_gauss_α α).integrable]
          refine Finset.sum_eq_zero fun α _ => ?_
          have hm := (integral_map (φ := fun z : ι → ℝ => W u α * z α)
            ((measurable_const_mul (W u α)).comp (measurable_pi_apply α)).aemeasurable
            aestronglyMeasurable_id (μ := μZ)).symm
          rw [hZ_law_α α] at hm
          exact hm.trans integral_id_gaussianReal
        rw [hmean0]
        congr 1
        have hvar_sum : Var[f_u; μZ] = (vε : ℝ) := by
          rw [hf_sum, IndepFun.variance_sum (fun α _ => (hZ_gauss_α α).memLp_two)
            (fun α _ β _ hne => hZ_indep.indepFun hne)]
          have hterm_v : ∀ α : ι, Var[fun z : ι → ℝ => W u α * z α; μZ] = (W u α) ^ 2 * (vε : ℝ) := by
            intro α
            have hmap_fn : Measurable (fun z : ι → ℝ => W u α * z α) :=
              (measurable_const_mul (W u α)).comp (measurable_pi_apply α)
            rw [← variance_id_map hmap_fn.aemeasurable, hZ_law_α α, variance_id_gaussianReal]
            exact NNReal.coe_mul _ _
          simp_rw [hterm_v, ← Finset.sum_mul]
          have hrow_norm : ∑ α : ι, (W u α) ^ 2 = 1 := by
            have h1 : (W * Wᵀ) u u = 1 := by rw [hWWT]; simp
            simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using h1
          rw [hrow_norm, one_mul]
        rw [hvar_sum]; ext; simp [NNReal.coe_nonneg]
      let Φ_u : (ι → ℝ) × (ι → ℝ) → ℝ × ℝ := Prod.map f_u f_u
      have hΦ_meas : Measurable Φ_u := hf_u_meas.prodMap hf_u_meas
      have hP_Φ : P.map Φ_u = (gaussianReal 0 1).prod (gaussianReal 0 vε) := by
        have h1 : P.map Φ_u = (μU.map f_u).prod (μZ.map f_u) :=
          (Measure.map_prod_map μU μZ hf_u_meas hf_u_meas).symm
        rw [h1, hμU_fu, hμZ_fu]
      unfold raySmoothCondEnt
      rw [← hP_Φ, discCondEntropy_map_eq P hΦ_meas]
      have hA_eq : pullPartition (twoPartOfSet {p : ℝ × ℝ | p.1 ≤ q}
          (measurableSet_le measurable_fst measurable_const)) hΦ_meas = A_coord u :=
        measPartition_eq_of_parts_eq rfl fun i => by fin_cases i <;> rfl
      have hB_eq : pullPartition (twoPartOfSet {p : ℝ × ℝ | p.1 + p.2 ≤ q}
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)) hΦ_meas =
          B_coord u := by
        refine measPartition_eq_of_parts_eq rfl fun i => ?_
        ext p
        fin_cases i <;>
          simp [B_coord, rayCoord, twoPartOfSet, pullPartition, Φ_u, Prod.map, f_u,
            Matrix.mulVec_add]
      rw [hA_eq, hB_eq]
    rw [hcond_swap]
    have hzip : List.zipWith (discCondEntropy P) (L_ι.map A_coord) (L_ι.map B_coord) =
        L_ι.map (fun u => discCondEntropy P (A_coord u) (B_coord u)) := by
      have hgen : ∀ M : List ι,
          List.zipWith (discCondEntropy P) (M.map A_coord) (M.map B_coord) =
            M.map (fun u => discCondEntropy P (A_coord u) (B_coord u)) := by
        intro M
        induction M with
        | nil => rfl
        | cons u us ih => simp [ih]
      exact hgen L_ι
    calc discCondEntropy P (joinPartitionList (L_ι.map A_coord))
            (joinPartitionList (L_ι.map B_coord))
        ≤ (List.zipWith (discCondEntropy P) (L_ι.map A_coord) (L_ι.map B_coord)).sum :=
          discCondEntropy_joinPartitionList_le P _ _ (by simp)
      _ = (L_ι.map (fun _ => raySmoothCondEnt q vε)).sum := by
          rw [hzip]; congr 1; exact List.map_congr_left fun u _ => hsingle_u u
      _ = ((L ^ r : ℕ) : ℝ) * raySmoothCondEnt q vε := by
          rw [list_sum_map_const, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin]
  -- 3. Combine with `disc_mi_gaussian_prod_le` and `one_add_smul_tensorCov_det_eq_prod`!
  have hmi := disc_mi_gaussian_prod_le vU hvε A_part A_part
  have hdet_log : ∑ α : ι, Real.log (1 + (vU α : ℝ) / (vε : ℝ)) =
      Real.log (((1 : Matrix ι ι ℝ) + (vε : ℝ)⁻¹ • tensorCov ν r L).det) := by
    rw [one_add_smul_tensorCov_det_eq_prod ν r L (vε : ℝ)⁻¹, Real.log_prod]
    · refine Finset.sum_congr rfl fun α _ => ?_
      have hvU_coe : (vU α : ℝ) = ∏ c : Fin r, hTC.eigenvalues (α c) := rfl
      rw [hvU_coe, div_eq_inv_mul]
    · intro α _
      have hp : 0 ≤ ∏ c : Fin r, hTC.eigenvalues (α c) :=
        Finset.prod_nonneg fun c _ => hlam_nonneg (α c)
      have hv_pos : (0 : ℝ) < (vε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvε)
      have := mul_nonneg (inv_nonneg.mpr hv_pos.le) hp
      linarith
  rw [hent_eq]
  change shannonEntropy P A_lift ≤ _
  linarith

private lemma folnerBoxZr_card {r : ℕ} (hr : 1 ≤ r) (N : ℕ) :
    (folnerBoxZr r N).card = (2 * N + 1) ^ (r - 1) * N := by
  unfold folnerBoxZr
  rw [Fintype.card_piFinset]
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ lastIdx)]
  have hlast : (if lastIdx.val + 1 = r then Finset.Ico (0 : ℤ) (N : ℤ)
      else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = N := by
    have heq : lastIdx.val + 1 = r := Nat.sub_add_cancel hr
    rw [if_pos heq]
    simp
  have hrest : ∀ c ∈ Finset.univ.erase lastIdx,
      (if c.val + 1 = r then Finset.Ico (0 : ℤ) (N : ℤ)
        else Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    intro c hc
    have hne : c ≠ lastIdx := (Finset.mem_erase.mp hc).1
    have hval_ne : c.val + 1 ≠ r := by
      intro h
      apply hne
      ext
      dsimp [lastIdx]
      omega
    rw [if_neg hval_ne, Int.card_Icc]
    omega
  rw [hlast, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_fin]

private lemma shannonEntropy_joinAlongList_biUnion_shifts_le
    {G Ω : Type*} [AddCommGroup G] [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : MPAction G Ω μ) (Q : MeasPartition mΩ) (base : List G) :
    ∀ (anchors : List G),
      shannonEntropy μ (joinAlongList A Q (anchors.flatMap (fun a => base.map (fun b => b + a)))) ≤
        (anchors.length : ℝ) * shannonEntropy μ (joinAlongList A Q base)
  | [] => by simp [joinAlongList, shannonEntropy_trivial]
  | a :: as => by
      simp only [List.flatMap_cons, List.length_cons]
      calc shannonEntropy μ (joinAlongList A Q
              (base.map (fun b => b + a) ++ as.flatMap (fun a' => base.map (fun b => b + a'))))
          ≤ shannonEntropy μ (joinAlongList A Q (base.map (fun b => b + a))) +
              shannonEntropy μ (joinAlongList A Q
                (as.flatMap (fun a' => base.map (fun b => b + a')))) :=
            shannonEntropy_joinAlongList_append_le A Q _ _
        _ = shannonEntropy μ (joinAlongList A Q base) +
              shannonEntropy μ (joinAlongList A Q
                (as.flatMap (fun a' => base.map (fun b => b + a')))) := by
            rw [shannonEntropy_joinAlongList_shift A Q a base]
        _ ≤ shannonEntropy μ (joinAlongList A Q base) +
              (as.length : ℝ) * shannonEntropy μ (joinAlongList A Q base) := by
            linarith [shannonEntropy_joinAlongList_biUnion_shifts_le A Q base as]
        _ = ((as.length + 1 : ℕ) : ℝ) * shannonEntropy μ (joinAlongList A Q base) := by
            push_cast; ring

private lemma ray_tendsto_folner_entropy_zero
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    {r : ℕ} (hr : 1 ≤ r)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : StationaryGaussianAction r Ω μ (torusProdMeasure r ν)) (q : ℝ) :
    let Rq : MeasPartition mΩ :=
      twoPartOfSet {ω : Ω | G.X 0 ω ≤ q} (measurableSet_le (G.measurable_X 0) measurable_const)
    Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList)) atTop (𝓝 0) := by
  intro Rq
  rw [Metric.tendsto_atTop]
  intro η hη
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := pow_pos two_pos r
  let η₁ : ℝ := η / (2 : ℝ) ^ r
  have hη₁ : 0 < η₁ := div_pos hη h2r_pos
  -- Step 1: Pick `m : ℕ` so `raySmoothCondEnt q vε_m < η₁ / 2`
  have hray_tend := tendsto_raySmoothCondEnt_zero q
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hray_tend) (η₁ / 2) (half_pos hη₁)
  let ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
  let vε : ℝ≥0 := ⟨ε, hε_pos.le⟩
  have hvε_ne : vε ≠ 0 := by
    intro h0
    have h0' : ε = 0 := congrArg NNReal.toReal h0
    exact hε_pos.ne' h0'
  have hray_lt : raySmoothCondEnt q vε < η₁ / 2 := by
    have hm' := hm m le_rfl
    rw [Real.dist_eq, sub_zero] at hm'
    exact (le_abs_self _).trans_lt hm'
  -- Step 2: Pick `L ≥ 1` from `tendsto_one_div_log_det_tensor` so `(1/2) * (L^r)⁻¹ * log det < η₁ / 2`
  have hdet_tend := tendsto_one_div_log_det_tensor ν hν_symm hν_sing hr hε_pos hε_le
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp hdet_tend) η₁ hη₁
  let L : ℕ := max L₀ 1
  have hL_ge_one : 1 ≤ L := le_max_right L₀ 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hLr_pos : (0 : ℝ) < ((L ^ r : ℕ) : ℝ) := by push_cast; exact pow_pos hL_pos r
  have hdet_lt : (1 / 2 : ℝ) * (((L ^ r : ℕ) : ℝ)⁻¹ *
      Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
        ε⁻¹ • tensorCov ν r L).det)) < η₁ / 2 := by
    have h1 := hL₀ L (le_max_left L₀ 1)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : (((L ^ r : ℕ) : ℝ)⁻¹ *
        Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
          ε⁻¹ • tensorCov ν r L).det)) < η₁ := (le_abs_self _).trans_lt h1
    linarith
  let cubeEmbed : (Fin r → Fin L) → (Fin r → ℤ) := fun u c => (u c : ℤ)
  let baseList : List (Fin r → ℤ) :=
    ((Finset.univ : Finset (Fin r → Fin L)).toList).map cubeEmbed
  have hcube_bound := stationary_gaussian_cube_ray_entropy_le ν hν_symm G L q hvε_ne
  have hcube_div_lt : (((L ^ r : ℕ) : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList G.T Rq baseList)) < η₁ := by
    have h1 : (((L ^ r : ℕ) : ℝ)⁻¹ * shannonEntropy μ (joinAlongList G.T Rq baseList)) ≤
        (1 / 2 : ℝ) * (((L ^ r : ℕ) : ℝ)⁻¹ *
          Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
            ε⁻¹ • tensorCov ν r L).det)) +
        raySmoothCondEnt q vε := by
      calc (((L ^ r : ℕ) : ℝ)⁻¹ * shannonEntropy μ (joinAlongList G.T Rq baseList))
          ≤ ((L ^ r : ℕ) : ℝ)⁻¹ *
              ((1 / 2 : ℝ) * Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
                (vε : ℝ)⁻¹ • tensorCov ν r L).det) +
              ((L ^ r : ℕ) : ℝ) * raySmoothCondEnt q vε) :=
            mul_le_mul_of_nonneg_left hcube_bound (inv_nonneg.mpr hLr_pos.le)
        _ = (1 / 2 : ℝ) * (((L ^ r : ℕ) : ℝ)⁻¹ *
              Real.log (((1 : Matrix (Fin r → Fin L) (Fin r → Fin L) ℝ) +
                ε⁻¹ • tensorCov ν r L).det)) +
            raySmoothCondEnt q vε := by
            have hLr_ne : ((L ^ r : ℕ) : ℝ) ≠ 0 := hLr_pos.ne'
            have hvε_coe : (vε : ℝ) = ε := rfl
            change ((L ^ r : ℕ) : ℝ)⁻¹ * ((1 / 2 : ℝ) * Real.log _ + _) = _
            rw [mul_add, inv_mul_cancel_left₀ hLr_ne, hvε_coe]
            ring
    linarith
  -- Step 3: For every `N ≥ L`, tile `folnerBoxZr r N` by translates of `baseList`!
  refine ⟨L, fun N hNL => ?_⟩
  have hN_ge_one : 1 ≤ N := hL_ge_one.trans hNL
  let anchorSide : Fin r → Finset ℤ := fun c =>
    if c.val + 1 = r then
      (Finset.range (N / L + 1)).image (fun m : ℕ => (m : ℤ) * (L : ℤ))
    else
      (Finset.range ((2 * N + 1) / L + 1)).image (fun m : ℕ => -(N : ℤ) + (m : ℤ) * (L : ℤ))
  let anchors : Finset (Fin r → ℤ) := Fintype.piFinset anchorSide
  have hcover : ∀ v ∈ (folnerBoxZr r N).toList,
      v ∈ anchors.toList.flatMap (fun a => baseList.map (fun b => b + a)) := by
    intro v hv
    rw [Finset.mem_toList] at hv
    unfold folnerBoxZr at hv
    rw [Fintype.mem_piFinset] at hv
    -- Decompose each coordinate `v c` by Euclidean division by `(L : ℤ)`!
    let m_of : Fin r → ℕ := fun c =>
      if c.val + 1 = r then (v c).toNat / L else (v c + (N : ℤ)).toNat / L
    let r_of : Fin r → Fin L := fun c =>
      ⟨if c.val + 1 = r then (v c).toNat % L else (v c + (N : ℤ)).toNat % L, by
        have hLp : 0 < L := Nat.pos_of_ne_zero (by omega)
        split_ifs <;> exact Nat.mod_lt _ hLp⟩
    let a : Fin r → ℤ := fun c =>
      if c.val + 1 = r then (m_of c : ℤ) * (L : ℤ)
      else -(N : ℤ) + (m_of c : ℤ) * (L : ℤ)
    have ha_mem : a ∈ anchors := by
      rw [Fintype.mem_piFinset]
      intro c
      have hvc := hv c
      by_cases hlast : c.val + 1 = r
      · simp only [anchorSide, a, m_of, hlast, ↓reduceIte, Finset.mem_image, Finset.mem_range]
        rw [if_pos hlast, Finset.mem_Ico] at hvc
        refine ⟨(v c).toNat / L, ?_, rfl⟩
        have hlt : (v c).toNat < N := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
      · simp only [anchorSide, a, m_of, hlast, ↓reduceIte, Finset.mem_image, Finset.mem_range]
        rw [if_neg hlast, Finset.mem_Icc] at hvc
        refine ⟨(v c + (N : ℤ)).toNat / L, ?_, rfl⟩
        have hle : (v c + (N : ℤ)).toNat ≤ 2 * N := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (hle.trans (Nat.le_succ _)))
    have hv_eq : cubeEmbed r_of + a = v := by
      ext c
      have hvc := hv c
      by_cases hlast : c.val + 1 = r
      · rw [if_pos hlast, Finset.mem_Ico] at hvc
        simp only [Pi.add_apply, cubeEmbed, r_of, a, m_of, hlast, ↓reduceIte]
        have hdiv : (((v c).toNat % L : ℕ) : ℤ) + (((v c).toNat / L : ℕ) : ℤ) * (L : ℤ) =
            (((v c).toNat : ℕ) : ℤ) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, mul_comm, Nat.mod_add_div]
        have htoNat : (((v c).toNat : ℕ) : ℤ) = v c := Int.toNat_of_nonneg hvc.1
        linarith
      · rw [if_neg hlast, Finset.mem_Icc] at hvc
        simp only [Pi.add_apply, cubeEmbed, r_of, a, m_of, hlast, ↓reduceIte]
        have hdiv : (((v c + (N : ℤ)).toNat % L : ℕ) : ℤ) +
            (((v c + (N : ℤ)).toNat / L : ℕ) : ℤ) * (L : ℤ) =
            (((v c + (N : ℤ)).toNat : ℕ) : ℤ) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, mul_comm, Nat.mod_add_div]
        have htoNat : (((v c + (N : ℤ)).toNat : ℕ) : ℤ) = v c + (N : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        linarith
    rw [List.mem_flatMap]
    refine ⟨a, Finset.mem_toList.mpr ha_mem, ?_⟩
    rw [List.mem_map]
    exact ⟨cubeEmbed r_of, List.mem_map.mpr ⟨r_of, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
      hv_eq⟩
  have hent_tile : shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList) ≤
      (anchors.card : ℝ) * shannonEntropy μ (joinAlongList G.T Rq baseList) := by
    calc shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList)
        ≤ shannonEntropy μ (joinAlongList G.T Rq
            (anchors.toList.flatMap (fun a => baseList.map (fun b => b + a)))) :=
          shannonEntropy_joinAlongList_mono G.T Rq hcover
      _ ≤ (anchors.toList.length : ℝ) * shannonEntropy μ (joinAlongList G.T Rq baseList) :=
          shannonEntropy_joinAlongList_biUnion_shifts_le G.T Rq baseList anchors.toList
      _ = (anchors.card : ℝ) * shannonEntropy μ (joinAlongList G.T Rq baseList) := by
          rw [Finset.length_toList]
  -- Bound `(anchors.card : ℝ) ≤ 2^r * (folnerBoxZr r N).card * (L^r)⁻¹` for `N ≥ L`!
  have hanchors_card_le : (anchors.card : ℝ) ≤
      ((2 : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ) * (((L ^ r : ℕ) : ℝ)⁻¹) := by
    have hcard_nat : anchors.card ≤ ((2 * N + 1) / L + 1) ^ (r - 1) * (N / L + 1) := by
      dsimp [anchors]
      rw [Fintype.card_piFinset]
      let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one⟩
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ lastIdx)]
      have h1 : (anchorSide lastIdx).card ≤ N / L + 1 := by
        dsimp [anchorSide]
        rw [if_pos (Nat.sub_add_cancel hr)]
        exact Finset.card_image_le.trans (by simp)
      have h2 : ∏ c ∈ Finset.univ.erase lastIdx, (anchorSide c).card ≤
          ∏ _c ∈ Finset.univ.erase lastIdx, ((2 * N + 1) / L + 1) := by
        refine Finset.prod_le_prod' fun c hc => ?_
        have hne : c ≠ lastIdx := (Finset.mem_erase.mp hc).1
        have hval_ne : c.val + 1 ≠ r := fun h => hne (by ext; dsimp [lastIdx]; omega)
        dsimp [anchorSide]
        rw [if_neg hval_ne]
        exact Finset.card_image_le.trans (by simp)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at h2
      exact Nat.mul_le_mul h2 h1
    have hdiv1 : ((N / L + 1 : ℕ) : ℝ) * (L : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (N / L) * L ≤ N := Nat.div_mul_le_self N L
      have h1r : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have h2r : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNL
      push_cast; linarith
    have hdiv2 : (((2 * N + 1) / L + 1 : ℕ) : ℝ) * (L : ℝ) ≤ 2 * ((2 * N + 1 : ℕ) : ℝ) := by
      have hnat : ((2 * N + 1) / L + 1) * L ≤ 2 * (2 * N + 1) := by
        have h1 : ((2 * N + 1) / L) * L ≤ 2 * N + 1 := Nat.div_mul_le_self (2 * N + 1) L
        have h2 : L ≤ 2 * N + 1 := by omega
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact_mod_cast hnat
    have hpow_side : ((((2 * N + 1) / L + 1 : ℕ) : ℝ) * (L : ℝ)) ^ (r - 1) ≤
        (2 * ((2 * N + 1 : ℕ) : ℝ)) ^ (r - 1) :=
      pow_le_pow_left₀ (by positivity) hdiv2 (r - 1)
    have hmul_all : ((anchors.card : ℝ) * ((L ^ r : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ) := by
      have hLr_split : ((L ^ r : ℕ) : ℝ) = ((L : ℝ) ^ (r - 1)) * (L : ℝ) := by
        push_cast; rw [← pow_succ, Nat.sub_add_cancel hr]
      have hcard_r : (anchors.card : ℝ) ≤
          ((((2 * N + 1) / L + 1 : ℕ) : ℝ) ^ (r - 1)) * ((N / L + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      calc (anchors.card : ℝ) * ((L ^ r : ℕ) : ℝ)
          = (anchors.card : ℝ) * (((L : ℝ) ^ (r - 1)) * (L : ℝ)) := by rw [hLr_split]
        _ ≤ ((((2 * N + 1) / L + 1 : ℕ) : ℝ) ^ (r - 1) * ((N / L + 1 : ℕ) : ℝ)) *
              (((L : ℝ) ^ (r - 1)) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = ((((2 * N + 1) / L + 1 : ℕ) : ℝ) * (L : ℝ)) ^ (r - 1) *
              (((N / L + 1 : ℕ) : ℝ) * (L : ℝ)) := by
            calc ((((2 * N + 1) / L + 1 : ℕ) : ℝ) ^ (r - 1) * ((N / L + 1 : ℕ) : ℝ)) *
                  (((L : ℝ) ^ (r - 1)) * (L : ℝ))
                = ((((2 * N + 1) / L + 1 : ℕ) : ℝ) ^ (r - 1) * ((L : ℝ) ^ (r - 1))) *
                    (((N / L + 1 : ℕ) : ℝ) * (L : ℝ)) := by ring
              _ = ((((2 * N + 1) / L + 1 : ℕ) : ℝ) * (L : ℝ)) ^ (r - 1) *
                    (((N / L + 1 : ℕ) : ℝ) * (L : ℝ)) := by rw [← mul_pow]
        _ ≤ ((2 * ((2 * N + 1 : ℕ) : ℝ)) ^ (r - 1)) * (2 * (N : ℝ)) :=
            mul_le_mul hpow_side hdiv1 (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ r) * (((2 * N + 1 : ℕ) : ℝ) ^ (r - 1) * (N : ℝ)) := by
            rw [mul_pow]
            have h2pow : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by
              rw [← pow_succ, Nat.sub_add_cancel hr]
            calc ((2 : ℝ) ^ (r - 1) * ((2 * N + 1 : ℕ) : ℝ) ^ (r - 1)) * (2 * (N : ℝ))
                = ((2 : ℝ) ^ (r - 1) * 2) * (((2 * N + 1 : ℕ) : ℝ) ^ (r - 1) * (N : ℝ)) := by ring
              _ = ((2 : ℝ) ^ r) * (((2 * N + 1 : ℕ) : ℝ) ^ (r - 1) * (N : ℝ)) := by rw [h2pow]
        _ = ((2 : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ) := by
            rw [folnerBoxZr_card hr N]; push_cast; rfl
    calc (anchors.card : ℝ)
        = ((anchors.card : ℝ) * ((L ^ r : ℕ) : ℝ)) * (((L ^ r : ℕ) : ℝ)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ hLr_pos.ne', mul_one]
      _ ≤ (((2 : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ)) * (((L ^ r : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hmul_all (inv_nonneg.mpr hLr_pos.le)
  have hfol_pos : (0 : ℝ) < ((folnerBoxZr r N).card : ℝ) := by
    rw [folnerBoxZr_card hr N]
    have : 0 < (2 * N + 1) ^ (r - 1) * N :=
      Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pos_of_ne_zero (by omega))
    exact_mod_cast this
  have hnonneg : 0 ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList) :=
    mul_nonneg (inv_nonneg.mpr hfol_pos.le) (shannonEntropy_nonneg μ _)
  have hbase_nonneg : 0 ≤ shannonEntropy μ (joinAlongList G.T Rq baseList) :=
    shannonEntropy_nonneg μ _
  have htot_lt : ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList) < η := by
    calc ((folnerBoxZr r N).card : ℝ)⁻¹ *
          shannonEntropy μ (joinAlongList G.T Rq (folnerBoxZr r N).toList)
        ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
            ((anchors.card : ℝ) * shannonEntropy μ (joinAlongList G.T Rq baseList)) :=
          mul_le_mul_of_nonneg_left hent_tile (inv_nonneg.mpr hfol_pos.le)
      _ ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
            ((((2 : ℝ) ^ r) * ((folnerBoxZr r N).card : ℝ) * (((L ^ r : ℕ) : ℝ)⁻¹)) *
              shannonEntropy μ (joinAlongList G.T Rq baseList)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hanchors_card_le hbase_nonneg)
            (inv_nonneg.mpr hfol_pos.le)
      _ = ((2 : ℝ) ^ r) * ((((L ^ r : ℕ) : ℝ)⁻¹) *
            shannonEntropy μ (joinAlongList G.T Rq baseList)) := by
          have hfol_ne : ((folnerBoxZr r N).card : ℝ) ≠ 0 := hfol_pos.ne'
          field_simp
      _ < ((2 : ℝ) ^ r) * η₁ := mul_lt_mul_of_pos_left hcube_div_lt h2r_pos
      _ = η := mul_div_cancel₀ η h2r_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact htot_lt

/-! ### Extension from coordinate rays to all finite measurable partitions via `hX_gen` -/

private def HasZeroFolnerEntropy {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (T : ZrAction r Ω μ) (P : MeasPartition mΩ) : Prop :=
  Tendsto (fun N : ℕ =>
    ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList T P (folnerBoxZr r N).toList)) atTop (𝓝 0)

private lemma hasZeroFolnerEntropy_trivial {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ZrAction r Ω μ) :
    HasZeroFolnerEntropy μ T (MeasPartition.trivial mΩ) := by
  unfold HasZeroFolnerEntropy
  have hzero : ∀ L : List (Fin r → ℤ),
      shannonEntropy μ (joinAlongList T (MeasPartition.trivial mΩ) L) = 0 := by
    intro L
    refine le_antisymm ?_ (shannonEntropy_nonneg μ _)
    induction L with
    | nil => simp [joinAlongList, shannonEntropy_trivial]
    | cons g gs ih =>
        dsimp only [joinAlongList]
        calc shannonEntropy μ
              (((MeasPartition.trivial mΩ).comap (T.mp g).measurable).join
                (joinAlongList T (MeasPartition.trivial mΩ) gs))
            ≤ shannonEntropy μ ((MeasPartition.trivial mΩ).comap (T.mp g).measurable) +
                shannonEntropy μ (joinAlongList T (MeasPartition.trivial mΩ) gs) :=
              shannonEntropy_join_le μ _ _
          _ ≤ 0 + 0 := by
              rw [shannonEntropy_comap μ _ (T.mp g), shannonEntropy_trivial]
              linarith
          _ = 0 := zero_add 0
  simp_rw [hzero, mul_zero]
  exact tendsto_const_nhds

private lemma hasZeroFolnerEntropy_comap {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ZrAction r Ω μ)
    {P : MeasPartition mΩ} (hP : HasZeroFolnerEntropy μ T P) (u : Fin r → ℤ) :
    HasZeroFolnerEntropy μ T (P.comap (T.mp u).measurable) := by
  unfold HasZeroFolnerEntropy at hP ⊢
  have hent_eq : ∀ L : List (Fin r → ℤ),
      shannonEntropy μ (joinAlongList T (P.comap (T.mp u).measurable) L) =
        shannonEntropy μ (joinAlongList T P L) := by
    intro L
    rw [← shannonEntropy_joinAlongList_shift T P u L]
    apply shannonEntropy_eq_of_mutual_refinesAE μ
    · have h1 : ∀ M : List (Fin r → ℤ),
          RefinesAE μ (joinAlongList T (P.comap (T.mp u).measurable) M)
            (joinAlongList T P (M.map (fun v => v + u))) := by
        intro M
        induction M with
        | nil =>
            intro _
            refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
            change μ (_ \ Set.univ) = 0
            simp
        | cons v vs ih =>
            refine refinesAE_to_join μ ?_ (refinesAE_trans μ (refinesAE_join_right μ _ _) ih)
            refine refinesAE_trans μ (refinesAE_join_left μ _ _) ?_
            intro i
            refine ⟨i, ?_⟩
            have hemp : ((P.comap (T.mp u).measurable).comap (T.mp v).measurable).parts i \
                (P.comap (T.mp (v + u)).measurable).parts i = ∅ := by
              ext ω
              change T.act u (T.act v ω) ∈ P.parts i ∧ T.act (v + u) ω ∉ P.parts i ↔ False
              rw [add_comm v u, T.act_add]
              tauto
            rw [hemp, measure_empty]
      exact h1 L
    · have h2 : ∀ M : List (Fin r → ℤ),
          RefinesAE μ (joinAlongList T P (M.map (fun v => v + u)))
            (joinAlongList T (P.comap (T.mp u).measurable) M) := by
        intro M
        induction M with
        | nil =>
            intro _
            refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
            change μ (_ \ Set.univ) = 0
            simp
        | cons v vs ih =>
            refine refinesAE_to_join μ ?_ (refinesAE_trans μ (refinesAE_join_right μ _ _) ih)
            refine refinesAE_trans μ (refinesAE_join_left μ _ _) ?_
            intro i
            refine ⟨i, ?_⟩
            have hemp : (P.comap (T.mp (v + u)).measurable).parts i \
                ((P.comap (T.mp u).measurable).comap (T.mp v).measurable).parts i = ∅ := by
              ext ω
              change T.act (v + u) ω ∈ P.parts i ∧ T.act u (T.act v ω) ∉ P.parts i ↔ False
              rw [add_comm v u, T.act_add]
              tauto
            rw [hemp, measure_empty]
      exact h2 L
  simp_rw [hent_eq]
  exact hP

private lemma hasZeroFolnerEntropy_join {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ZrAction r Ω μ)
    {P₁ P₂ : MeasPartition mΩ}
    (h1 : HasZeroFolnerEntropy μ T P₁) (h2 : HasZeroFolnerEntropy μ T P₂) :
    HasZeroFolnerEntropy μ T (P₁.join P₂) := by
  unfold HasZeroFolnerEntropy at h1 h2 ⊢
  have hle : ∀ L : List (Fin r → ℤ),
      shannonEntropy μ (joinAlongList T (P₁.join P₂) L) ≤
        shannonEntropy μ (joinAlongList T P₁ L) + shannonEntropy μ (joinAlongList T P₂ L) := by
    intro L
    have href : RefinesAE μ ((joinAlongList T P₁ L).join (joinAlongList T P₂ L))
        (joinAlongList T (P₁.join P₂) L) := by
      induction L with
      | nil =>
          intro _
          refine ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
          change μ (_ \ Set.univ) = 0
          simp
      | cons v vs ih =>
          let A1 := P₁.comap (T.mp v).measurable
          let B1 := joinAlongList T P₁ vs
          let A2 := P₂.comap (T.mp v).measurable
          let B2 := joinAlongList T P₂ vs
          change RefinesAE μ ((A1.join B1).join (A2.join B2))
            (((P₁.join P₂).comap (T.mp v).measurable).join (joinAlongList T (P₁.join P₂) vs))
          refine refinesAE_to_join μ ?_ ?_
          · -- `((P₁_v ∨ P₁_vs) ∨ (P₂_v ∨ P₂_vs))` refines `(P₁ ∨ P₂)_v`
            have hl1 : RefinesAE μ ((A1.join B1).join (A2.join B2)) A1 :=
              refinesAE_trans μ (refinesAE_join_left μ (A1.join B1) (A2.join B2))
                (refinesAE_join_left μ A1 B1)
            have hl2 : RefinesAE μ ((A1.join B1).join (A2.join B2)) A2 :=
              refinesAE_trans μ (refinesAE_join_right μ (A1.join B1) (A2.join B2))
                (refinesAE_join_left μ A2 B2)
            intro i
            rcases hl1 i with ⟨j1, hj1⟩
            rcases hl2 i with ⟨j2, hj2⟩
            let q_idx : Fin ((P₁.join P₂).comap (T.mp v).measurable).n := finProdFinEquiv (j1, j2)
            refine ⟨q_idx, ?_⟩
            have hq_eq : ((P₁.join P₂).comap (T.mp v).measurable).parts q_idx =
                A1.parts j1 ∩ A2.parts j2 := by
              let p_join : Fin (P₁.join P₂).n := finProdFinEquiv (j1, j2)
              change (T.act v) ⁻¹' ((P₁.join P₂).parts p_join) = _
              rw [join_parts_eq]
              have hs : finProdFinEquiv.symm p_join = (j1, j2) :=
                Equiv.symm_apply_apply finProdFinEquiv (j1, j2)
              rw [hs]; rfl
            rw [hq_eq]
            have hsub : ((A1.join B1).join (A2.join B2)).parts i \ (A1.parts j1 ∩ A2.parts j2) ⊆
                (((A1.join B1).join (A2.join B2)).parts i \ A1.parts j1) ∪
                (((A1.join B1).join (A2.join B2)).parts i \ A2.parts j2) := by
              intro ω hω
              by_cases hω1 : ω ∈ A1.parts j1
              · exact Or.inr ⟨hω.1, fun hω2 => hω.2 ⟨hω1, hω2⟩⟩
              · exact Or.inl ⟨hω.1, hω1⟩
            refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
            simp [hj1, hj2]
          · refine refinesAE_trans μ ?_ ih
            exact refinesAE_to_join μ
              (refinesAE_trans μ (refinesAE_join_left μ (A1.join B1) (A2.join B2))
                (refinesAE_join_right μ A1 B1))
              (refinesAE_trans μ (refinesAE_join_right μ (A1.join B1) (A2.join B2))
                (refinesAE_join_right μ A2 B2))
    exact (shannonEntropy_le_of_refinesAE μ href).trans (shannonEntropy_join_le μ _ _)
  have hsum_tend : Tendsto (fun N : ℕ =>
      ((folnerBoxZr r N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList T P₁ (folnerBoxZr r N).toList) +
      ((folnerBoxZr r N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList T P₂ (folnerBoxZr r N).toList))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero
    (fun N => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (shannonEntropy_nonneg μ _))
    (fun N => ?_) hsum_tend
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hle _) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma hasZeroFolnerEntropy_joinPartitionList {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ZrAction r Ω μ) :
    ∀ (Ps : List (MeasPartition mΩ)),
      (∀ P ∈ Ps, HasZeroFolnerEntropy μ T P) →
      HasZeroFolnerEntropy μ T (joinPartitionList Ps)
  | [], _ => hasZeroFolnerEntropy_trivial μ T
  | P :: Ps, hPs =>
      hasZeroFolnerEntropy_join μ T (hPs P List.mem_cons_self)
        (hasZeroFolnerEntropy_joinPartitionList μ T Ps fun P' hP' =>
          hPs P' (List.mem_cons_of_mem P hP'))

private lemma union_atoms_preserved_by_refinement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P R : MeasPartition mΩ)
    (h_exact : ∀ p : Fin P.n, ∃ q : Fin R.n, P.parts p ⊆ R.parts q)
    (S : Finset (Fin R.n)) :
    ∃ S' : Finset (Fin P.n), (⋃ p ∈ S', P.parts p) = (⋃ q ∈ S, R.parts q) := by
  classical
  choose f hf using h_exact
  let S' : Finset (Fin P.n) := Finset.univ.filter (fun p => f p ∈ S)
  refine ⟨S', ?_⟩
  ext ω
  simp only [Set.mem_iUnion, S', Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hfp, hωp⟩
    exact ⟨f p, hfp, hf p hωp⟩
  · rintro ⟨q, hqS, hωq⟩
    have hcov : ω ∈ ⋃ p : Fin P.n, P.parts p := by rw [P.cover]; trivial
    rcases Set.mem_iUnion.mp hcov with ⟨p, hωp⟩
    have hfq : f p = q := by
      by_contra hne
      exact Set.disjoint_left.mp (R.disj hne) (hf p hωp) hωq
    exact ⟨p, hfq ▸ hqS, hωp⟩

private lemma exact_refines_joinPartitionList_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} :
    ∀ (Ps : List (MeasPartition mΩ)) {R : MeasPartition mΩ}, R ∈ Ps →
      ∀ p : Fin (joinPartitionList Ps).n, ∃ q : Fin R.n, (joinPartitionList Ps).parts p ⊆ R.parts q
  | [], _, h => by simp at h
  | P :: Ps, R, h => by
      simp only [List.mem_cons] at h
      intro p
      rcases h with rfl | hmem
      · exact ⟨(finProdFinEquiv.symm p).1, fun _ hω => hω.1⟩
      · rcases exact_refines_joinPartitionList_mem Ps hmem (finProdFinEquiv.symm p).2 with ⟨q, hq⟩
        exact ⟨q, fun _ hω => hq hω.2⟩

/-- Collection of `mΩ`-measurable sets approximable arbitrarily closely in `μ (symmDiff · ·)`
by unions of atoms of `HasZeroFolnerEntropy` partitions; forms a `σ`-algebra! -/
@[instance_reducible]
private def zeroEntropyApproxMeasurableSpace {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ZrAction r Ω μ) :
    MeasurableSpace Ω where
  MeasurableSet' E :=
    MeasurableSet[mΩ] E ∧
    ∀ η : ℝ, 0 < η →
      ∃ (P : MeasPartition mΩ) (S : Finset (Fin P.n)),
        HasZeroFolnerEntropy μ T P ∧
        μ (symmDiff E (⋃ j ∈ S, P.parts j)) < ENNReal.ofReal η
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, fun η hη => ?_⟩
    refine ⟨MeasPartition.trivial mΩ, ∅, hasZeroFolnerEntropy_trivial μ T, ?_⟩
    simp [ENNReal.ofReal_pos.mpr hη]
  measurableSet_compl := by
    rintro E ⟨hE_meas, hE_approx⟩
    refine ⟨hE_meas.compl, fun η hη => ?_⟩
    rcases hE_approx η hη with ⟨P, S, hP_zero, hP_err⟩
    refine ⟨P, Finset.univ \ S, hP_zero, ?_⟩
    have hcompl_eq : (⋃ j ∈ Finset.univ \ S, P.parts j) = (⋃ j ∈ S, P.parts j)ᶜ := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
        not_exists]
      constructor
      · rintro ⟨j, hj_not, hωj⟩ k hkS hωk
        have hne : j ≠ k := fun h => hj_not (h ▸ hkS)
        exact Set.disjoint_left.mp (P.disj hne) hωj hωk
      · intro hnot
        have hcov : ω ∈ ⋃ j : Fin P.n, P.parts j := by rw [P.cover]; trivial
        rcases Set.mem_iUnion.mp hcov with ⟨j, hωj⟩
        exact ⟨j, fun hjS => hnot j hjS hωj, hωj⟩
    have hcc : symmDiff Eᶜ (⋃ j ∈ Finset.univ \ S, P.parts j) =
        symmDiff E (⋃ j ∈ S, P.parts j) := by
      rw [hcompl_eq]
      ext ω
      simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rwa [hcc]
  measurableSet_iUnion := by
    intro f hf
    have hf_meas : ∀ n : ℕ, MeasurableSet[mΩ] (f n) := fun n => (hf n).1
    refine ⟨MeasurableSet.iUnion hf_meas, fun η hη => ?_⟩
    let U : Set Ω := ⋃ n : ℕ, f n
    let R_rem : ℕ → Set Ω := fun M => U \ (⋃ n ∈ Finset.range M, f n)
    have hR_meas : ∀ M : ℕ, MeasurableSet[mΩ] (R_rem M) := fun M =>
      (MeasurableSet.iUnion hf_meas).diff
        ((Finset.range M).measurableSet_biUnion fun n _ => hf_meas n)
    have hR_anti : Antitone R_rem := by
      intro M₁ M₂ hM ω hω
      refine ⟨hω.1, fun hmem => hω.2 ?_⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨n, hn, hfn⟩
      exact Set.mem_biUnion (Finset.range_mono hM hn) hfn
    have hR_inter : (⋂ M : ℕ, R_rem M) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, R_rem, Set.mem_sdiff, U, Set.mem_iUnion, Finset.mem_range,
        Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hU : ∃ n : ℕ, ω ∈ f n
      · rcases hU with ⟨n₀, hn₀⟩
        exact ⟨n₀ + 1, fun h => h.2 ⟨n₀, Nat.lt_succ_self n₀, hn₀⟩⟩
      · exact ⟨0, fun h => hU h.1⟩
    have hR_tend : Tendsto (fun M : ℕ => μ (R_rem M)) atTop (𝓝 0) := by
      have h0 : μ (⋂ M : ℕ, R_rem M) = 0 := by rw [hR_inter, measure_empty]
      rw [← h0]
      exact tendsto_measure_iInter_atTop (fun M => (hR_meas M).nullMeasurableSet) hR_anti
        ⟨0, measure_ne_top μ _⟩
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (half_pos hη)
    rcases Filter.eventually_atTop.mp (hR_tend.eventually (gt_mem_nhds hhalf_pos)) with ⟨M, hM⟩
    have hRM_lt : μ (R_rem M) < ENNReal.ofReal (η / 2) := hM M le_rfl
    -- Approximate each `f n` (`n < M`) within `η / (2 * (M + 1))`!
    let δ_step : ℝ := η / (2 * ((M + 1 : ℕ) : ℝ))
    have hδ_pos : 0 < δ_step := div_pos hη (by positivity)
    choose Pn Sn hPn_zero hPn_err using fun n : Fin M => (hf n.1).2 δ_step hδ_pos
    let Ps_list : List (MeasPartition mΩ) := (List.finRange M).map Pn
    let P_join : MeasPartition mΩ := joinPartitionList Ps_list
    have hP_join_zero : HasZeroFolnerEntropy μ T P_join := by
      apply hasZeroFolnerEntropy_joinPartitionList μ T
      intro P hP
      rcases List.mem_map.mp hP with ⟨k, _, rfl⟩
      exact hPn_zero k
    have hex_S_k : ∀ k : Fin M,
        ∃ Sk' : Finset (Fin P_join.n),
          (⋃ p ∈ Sk', P_join.parts p) = (⋃ q ∈ Sn k, (Pn k).parts q) := by
      intro k
      have hmem : Pn k ∈ Ps_list := List.mem_map_of_mem (List.mem_finRange k)
      exact union_atoms_preserved_by_refinement P_join (Pn k)
        (exact_refines_joinPartitionList_mem Ps_list hmem) (Sn k)
    choose Sk' hSk'_eq using hex_S_k
    let S_tot : Finset (Fin P_join.n) := Finset.univ.biUnion Sk'
    refine ⟨P_join, S_tot, hP_join_zero, ?_⟩
    have hD_eq : (⋃ p ∈ S_tot, P_join.parts p) =
        ⋃ k : Fin M, (⋃ q ∈ Sn k, (Pn k).parts q) := by
      ext ω
      simp only [S_tot, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion]
      constructor
      · rintro ⟨p, ⟨k, hpk⟩, hωp⟩
        refine ⟨k, ?_⟩
        have h1 : ω ∈ ⋃ p' ∈ Sk' k, P_join.parts p' := Set.mem_biUnion hpk hωp
        rw [hSk'_eq k] at h1
        exact Set.mem_iUnion₂.mp h1
      · rintro ⟨k, q, hq, hωq⟩
        have h1 : ω ∈ ⋃ q' ∈ Sn k, (Pn k).parts q' := Set.mem_biUnion hq hωq
        rw [← hSk'_eq k] at h1
        rcases Set.mem_iUnion₂.mp h1 with ⟨p, hpk, hωp⟩
        exact ⟨p, ⟨k, hpk⟩, hωp⟩
    have hsub_tot : symmDiff U (⋃ p ∈ S_tot, P_join.parts p) ⊆
        R_rem M ∪ ⋃ k : Fin M, symmDiff (f k.1) (⋃ q ∈ Sn k, (Pn k).parts q) := by
      rw [hD_eq]
      intro ω hω
      by_cases hω_fin : ω ∈ ⋃ n ∈ Finset.range M, f n
      · right
        simp only [Set.mem_iUnion] at hω_fin ⊢
        by_cases hω_D : ω ∈ ⋃ k : Fin M, ⋃ q ∈ Sn k, (Pn k).parts q
        · have hnotU : ω ∉ U := by
            simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
              Set.mem_compl_iff] at hω
            rcases hω with ⟨_, hnotD⟩ | ⟨_, hnotU⟩
            · exact absurd hω_D hnotD
            · exact hnotU
          rcases hω_fin with ⟨n, hn, hfn⟩
          exact absurd (Set.mem_iUnion.mpr ⟨n, hfn⟩) hnotU
        · rcases hω_fin with ⟨n, hn, hfn⟩
          let k : Fin M := ⟨n, Finset.mem_range.mp hn⟩
          refine ⟨k, Or.inl ⟨hfn, fun hDk => hω_D (Set.mem_iUnion.mpr ⟨k, hDk⟩)⟩⟩
      · simp only [symmDiff, Set.sdiff_eq, Set.mem_union, Set.mem_inter_iff,
          Set.mem_compl_iff] at hω
        rcases hω with ⟨hωU, _⟩ | ⟨hωD, _⟩
        · exact Or.inl ⟨hωU, hω_fin⟩
        · right
          rcases Set.mem_iUnion.mp hωD with ⟨k, hDk⟩
          refine Set.mem_iUnion.mpr ⟨k, Or.inr ⟨hDk, fun hfk => hω_fin ?_⟩⟩
          exact Set.mem_biUnion (Finset.mem_range.mpr k.2) hfk
    calc μ (symmDiff U (⋃ p ∈ S_tot, P_join.parts p))
        ≤ μ (R_rem M ∪ ⋃ k : Fin M, symmDiff (f k.1) (⋃ q ∈ Sn k, (Pn k).parts q)) :=
          measure_mono hsub_tot
      _ ≤ μ (R_rem M) + ∑ k : Fin M, μ (symmDiff (f k.1) (⋃ q ∈ Sn k, (Pn k).parts q)) := by
          refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
          exact measure_iUnion_fintype_le _ _
      _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
          have hsum_le : (∑ k : Fin M, μ (symmDiff (f k.1) (⋃ q ∈ Sn k, (Pn k).parts q))) ≤
              ENNReal.ofReal (η / 2) := by
            calc (∑ k : Fin M, μ (symmDiff (f k.1) (⋃ q ∈ Sn k, (Pn k).parts q)))
                ≤ ∑ _k : Fin M, ENNReal.ofReal δ_step :=
                  Finset.sum_le_sum fun k _ => (hPn_err k).le
              _ = ENNReal.ofReal ((M : ℝ) * δ_step) := by
                  rw [Finset.sum_const, Finset.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
              _ ≤ ENNReal.ofReal (η / 2) := by
                  apply ENNReal.ofReal_le_ofReal
                  dsimp [δ_step]
                  have hM_lt : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
                  have hpos_d : (0 : ℝ) < 2 * ((M + 1 : ℕ) : ℝ) := by positivity
                  rw [mul_div_assoc', div_le_iff₀ hpos_d]
                  nlinarith
          exact ENNReal.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le) hRM_lt hsum_le
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- Complete zero-entropy and `r = 1` full half-space tail theorem under the `σ`-algebra
generation hypothesis `hX_gen` (which equals `G.generates` in the updated main `Defs.lean`). -/
public theorem theorem_5_c_salem_cantor_zero_entropy_of_gen
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hν_decay : ∀ n : ℤ,
      ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖ ≤ C * (1 + |(n : ℝ)|) ^ (-δ))
    (r : ℕ) (hr : 1 ≤ r) :
    Measure.MutuallySingular (torusProdMeasure r ν) (torusHaarMeasure r) ∧
    (∀ w : Fin r → ℤ,
      ‖torusFourier (torusProdMeasure r ν) w‖ ≤ C * (1 + (vecInfNorm w : ℝ)) ^ (-δ)) ∧
    (∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (G : StationaryGaussianAction r Ω μ (torusProdMeasure r ν)),
      (⨆ u : Fin r → ℤ, (inferInstance : MeasurableSpace ℝ).comap (G.X u)) = mΩ →
      (∀ Q : MeasPartition mΩ, dynEntropyZr G.T Q = 0) ∧
      (r = 1 → ∀ (Q : MeasPartition mΩ) (φ : (Fin r → ℤ) →+ ℤ), φ ≠ 0 →
        ∀ s : Set Ω,
          MeasurableSet[⨆ v : Fin r → ℤ, Q.sigma.comap (G.T.act v)] s →
          ∃ t : Set Ω, MeasurableSet[halfSpaceTail G.T φ Q] t ∧ μ (symmDiff s t) = 0)) := by
  refine ⟨torusProdMeasure_mutuallySingular ν hν_sing r hr,
    torusProdMeasure_fourier_decay ν C δ hC hδ hν_decay r hr, ?_⟩
  intro Ω mΩ μ _ G hX_gen
  -- Step 1: Every `mΩ`-measurable set belongs to `zeroEntropyApproxMeasurableSpace μ G.T`!
  have hmΩ_le : mΩ ≤ zeroEntropyApproxMeasurableSpace μ G.T := by
    have hgen_le : (⨆ u : Fin r → ℤ, (inferInstance : MeasurableSpace ℝ).comap (G.X u)) ≤
        zeroEntropyApproxMeasurableSpace μ G.T := by
      refine iSup_le fun u => ?_
      have hborel : (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.generateFrom (Set.range Set.Iic) :=
        (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)
      rw [hborel, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B, ⟨q, rfl⟩, rfl⟩
      have hmeas_u : MeasurableSet[mΩ] ((G.X u) ⁻¹' Set.Iic q) :=
        measurableSet_le (G.measurable_X u) measurable_const
      refine ⟨hmeas_u, fun η hη => ?_⟩
      let Rq : MeasPartition mΩ :=
        twoPartOfSet {ω : Ω | G.X 0 ω ≤ q}
          (measurableSet_le (G.measurable_X 0) measurable_const)
      let P_u : MeasPartition mΩ := Rq.comap (G.T.mp u).measurable
      have hPu_zero : HasZeroFolnerEntropy μ G.T P_u :=
        hasZeroFolnerEntropy_comap μ G.T (ray_tendsto_folner_entropy_zero ν hν_symm hν_sing hr G q) u
      refine ⟨P_u, {⟨0, Nat.zero_lt_two⟩}, hPu_zero, ?_⟩
      have hatom_eq : (⋃ j ∈ ({⟨0, Nat.zero_lt_two⟩} : Finset (Fin P_u.n)), P_u.parts j) =
          (G.X u) ⁻¹' Set.Iic q := by
        ext ω
        simp only [Set.mem_iUnion, Finset.mem_singleton, exists_prop, exists_eq_left,
          Set.mem_preimage, Set.mem_Iic]
        change G.X 0 (G.T.act u ω) ≤ q ↔ G.X u ω ≤ q
        rw [G.stationary u 0 ω, zero_add]
      rw [hatom_eq, symmDiff_self, Set.bot_eq_empty, measure_empty]
      exact ENNReal.ofReal_pos.mpr hη
    intro s hs
    have hs' : MeasurableSet[⨆ u : Fin r → ℤ, (inferInstance : MeasurableSpace ℝ).comap (G.X u)] s := by
      rwa [hX_gen]
    exact hgen_le s hs'
  -- Step 2: Every finite measurable partition `Q : MeasPartition mΩ` has `HasZeroFolnerEntropy`!
  have hall_Q_zero : ∀ Q : MeasPartition mΩ, HasZeroFolnerEntropy μ G.T Q := by
    intro Q
    unfold HasZeroFolnerEntropy
    rw [Metric.tendsto_atTop]
    intro η hη
    -- Handle `Q.n = 0` trivially (`Ω` would be empty, impossible for probability space, or sum is 0):
    by_cases hQn0 : Q.n = 0
    · refine ⟨1, fun N _ => ?_⟩
      have hemp : (Set.univ : Set Ω) = ∅ := by
        rw [← Q.cover]
        ext ω
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        intro i; exact Fin.elim0 (hQn0 ▸ i)
      have h10 : (1 : ℝ≥0∞) = 0 := by
        rw [← measure_univ (μ := μ), hemp, measure_empty]
      exact absurd h10 one_ne_zero
    have hQn_pos : (0 : ℝ) < (Q.n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQn0)
    -- Pick `δ > 0` small enough that `(Q.n : ℝ) * (2 * (δ + 2 * Real.sqrt δ)) < η / 2`
    let target : ℝ := (η / 2) / (2 * (Q.n : ℝ))
    have htarget_pos : 0 < target := div_pos (half_pos hη) (by positivity)
    let δ_a : ℝ := min (target / 2) ((target / 4) ^ 2)
    have hδ_pos : 0 < δ_a := lt_min (half_pos htarget_pos) (sq_pos_of_pos (by positivity))
    have hδ_err : (Q.n : ℝ) * (2 * (δ_a + 2 * Real.sqrt δ_a)) ≤ η / 2 := by
      have h1 : δ_a ≤ target / 2 := min_le_left _ _
      have h2 : Real.sqrt δ_a ≤ target / 4 := by
        calc Real.sqrt δ_a ≤ Real.sqrt ((target / 4) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
          _ = target / 4 := Real.sqrt_sq (by positivity)
      have h3 : δ_a + 2 * Real.sqrt δ_a ≤ target := by linarith
      calc (Q.n : ℝ) * (2 * (δ_a + 2 * Real.sqrt δ_a))
          ≤ (Q.n : ℝ) * (2 * target) := by nlinarith
        _ = η / 2 := by
            dsimp [target]
            have hne : 2 * (Q.n : ℝ) ≠ 0 := by positivity
            field_simp
    choose Pi Si hPi_zero hPi_err using fun i : Fin Q.n =>
      (hmΩ_le (Q.parts i) (Q.meas i)).2 δ_a hδ_pos
    let Ps_list : List (MeasPartition mΩ) := (List.finRange Q.n).map Pi
    let P : MeasPartition mΩ := joinPartitionList Ps_list
    have hP_zero : HasZeroFolnerEntropy μ G.T P := by
      apply hasZeroFolnerEntropy_joinPartitionList μ G.T
      intro R hR
      rcases List.mem_map.mp hR with ⟨i, _, rfl⟩
      exact hPi_zero i
    -- Bound `discCondEntropy μ Q P ≤ η / 2`:
    have hcond_QP : discCondEntropy μ Q P ≤ η / 2 := by
      let Qi_part : Fin Q.n → MeasPartition mΩ := fun i => twoPartOfSet (Q.parts i) (Q.meas i)
      let Q_bin_join : MeasPartition mΩ := joinPartitionList ((List.finRange Q.n).map Qi_part)
      -- `Q_bin_join` refines `Q`!
      have href_Q : RefinesAE μ Q_bin_join Q := by
        intro p
        -- Every `ω ∈ Q_bin_join.parts p` lies in `Q.parts i₀` for some `i₀ : Fin Q.n`;
        -- if `Q_bin_join.parts p` is empty, pick any `⟨0, ...⟩`; otherwise pick `i₀`!
        by_cases hnonemp : (Q_bin_join.parts p).Nonempty
        · rcases hnonemp with ⟨ω₀, hω₀⟩
          have hcov : ω₀ ∈ ⋃ i : Fin Q.n, Q.parts i := by rw [Q.cover]; trivial
          rcases Set.mem_iUnion.mp hcov with ⟨i₀, hω₀_i₀⟩
          refine ⟨i₀, ?_⟩
          have hmem : Qi_part i₀ ∈ (List.finRange Q.n).map Qi_part :=
            List.mem_map_of_mem (List.mem_finRange i₀)
          rcases exact_refines_joinPartitionList_mem _ hmem p with ⟨q₀, hq₀⟩
          have hq₀_eq : (Qi_part i₀).parts q₀ = Q.parts i₀ := by
            fin_cases q₀
            · rfl
            · exfalso
              have hnot : ω₀ ∈ (Q.parts i₀)ᶜ := hq₀ hω₀
              exact hnot hω₀_i₀
          rw [← hq₀_eq, Set.diff_eq_empty.mpr hq₀, measure_empty]
        · rw [Set.not_nonempty_iff_eq_empty] at hnonemp
          exact ⟨⟨0, Nat.pos_of_ne_zero hQn0⟩, by simp [hnonemp]⟩
      have hcond_le_join : discCondEntropy μ Q P ≤ discCondEntropy μ Q_bin_join P := by
        unfold discCondEntropy
        have hle := shannonEntropy_le_of_refinesAE μ
          (refinesAE_to_join μ (refinesAE_trans μ (refinesAE_join_left μ Q_bin_join P) href_Q)
            (refinesAE_join_right μ Q_bin_join P))
        linarith
      -- Bound `discCondEntropy μ Q_bin_join P ≤ ∑ i : Fin Q.n, discCondEntropy μ (Qi_part i) P`!
      have hsubadd_P : ∀ Ms : List (MeasPartition mΩ),
          discCondEntropy μ (joinPartitionList Ms) P ≤
            (Ms.map (fun M => discCondEntropy μ M P)).sum := by
        intro Ms
        induction Ms with
        | nil =>
            simp only [joinPartitionList, List.map_nil, List.sum_nil]
            unfold discCondEntropy
            rw [shannonEntropy_join_comm, shannonEntropy_join_eq_left_of_refinesAE μ
              (fun _ => ⟨⟨0, Nat.zero_lt_one⟩, by simp [trivial_parts_eq]⟩), sub_self]
        | cons M Ms ih =>
            simp only [joinPartitionList, List.map_cons, List.sum_cons]
            let Mrest := joinPartitionList Ms
            have hjoin_eq : shannonEntropy μ ((M.join Mrest).join P) =
                shannonEntropy μ (Mrest.join (M.join P)) :=
              shannonEntropy_eq_of_mutual_refinesAE μ
                (refinesAE_to_join μ
                  (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_right μ _ _))
                  (refinesAE_to_join μ
                    (refinesAE_trans μ (refinesAE_join_left μ _ _) (refinesAE_join_left μ _ _))
                    (refinesAE_join_right μ _ _)))
                (refinesAE_to_join μ
                  (refinesAE_to_join μ
                    (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_left μ _ _))
                    (refinesAE_join_left μ _ _))
                  (refinesAE_trans μ (refinesAE_join_right μ _ _) (refinesAE_join_right μ _ _)))
            have hchain : discCondEntropy μ (M.join Mrest) P =
                discCondEntropy μ M P + discCondEntropy μ Mrest (M.join P) := by
              unfold discCondEntropy; rw [hjoin_eq]; ring
            have hle_rest : discCondEntropy μ Mrest (M.join P) ≤ discCondEntropy μ Mrest P :=
              discCondEntropy_le_of_refinesAE_right μ Mrest (refinesAE_join_right μ M P)
            linarith
      -- For each `i : Fin Q.n`, `P` refines `{D_i, D_iᶜ}` where `D_i = ⋃ q ∈ Si i, (Pi i).parts q`!
      have hterm_i : ∀ i : Fin Q.n,
          discCondEntropy μ (Qi_part i) P ≤ 2 * (δ_a + 2 * Real.sqrt δ_a) := by
        intro i
        let Di : Set Ω := ⋃ q ∈ Si i, (Pi i).parts q
        have hDi_meas : MeasurableSet[mΩ] Di :=
          (Si i).measurableSet_biUnion fun q _ => (Pi i).meas q
        have hmem_Pi : Pi i ∈ Ps_list := List.mem_map_of_mem (List.mem_finRange i)
        rcases union_atoms_preserved_by_refinement P (Pi i)
          (exact_refines_joinPartitionList_mem Ps_list hmem_Pi) (Si i) with ⟨Si', hSi'⟩
        have href_PDi : RefinesAE μ P (twoPartOfSet Di hDi_meas) := by
          intro p
          by_cases hp : p ∈ Si'
          · refine ⟨⟨0, Nat.zero_lt_two⟩, ?_⟩
            have hsub : P.parts p ⊆ Di := by
              dsimp only [Di]; rw [← hSi']; intro ω hω; exact Set.mem_biUnion hp hω
            have h0 : (twoPartOfSet Di hDi_meas).parts ⟨0, Nat.zero_lt_two⟩ = Di := rfl
            rw [h0, Set.sdiff_eq_empty.mpr hsub, measure_empty]
          · refine ⟨⟨1, Nat.one_lt_two⟩, ?_⟩
            have hsub : P.parts p ⊆ Diᶜ := by
              dsimp only [Di]; rw [← hSi']
              intro ω hω hmem_u
              rcases Set.mem_iUnion₂.mp hmem_u with ⟨p', hp', hω'⟩
              have hne : p ≠ p' := fun h => hp (h ▸ hp')
              exact Set.disjoint_left.mp (P.disj hne) hω hω'
            have h1 : (twoPartOfSet Di hDi_meas).parts ⟨1, Nat.one_lt_two⟩ = Diᶜ := rfl
            rw [h1, Set.sdiff_eq_empty.mpr hsub, measure_empty]
        calc discCondEntropy μ (Qi_part i) P
            ≤ discCondEntropy μ (Qi_part i) (twoPartOfSet Di hDi_meas) :=
              discCondEntropy_le_of_refinesAE_right μ _ href_PDi
          _ ≤ 2 * (δ_a + 2 * Real.sqrt δ_a) :=
              twoPart_discCondEntropy_le_of_symmDiff μ (Q.meas i) hDi_meas hδ_pos.le
                (ENNReal.toReal_le_of_le_ofReal hδ_pos.le (hPi_err i).le)
      calc discCondEntropy μ Q P
          ≤ discCondEntropy μ Q_bin_join P := hcond_le_join
        _ ≤ (((List.finRange Q.n).map Qi_part).map (fun M => discCondEntropy μ M P)).sum :=
            hsubadd_P _
        _ = ((List.finRange Q.n).map (fun i => discCondEntropy μ (Qi_part i) P)).sum := by
            rw [List.map_map]; rfl
        _ ≤ ((List.finRange Q.n).map (fun _ => 2 * (δ_a + 2 * Real.sqrt δ_a))).sum :=
            List.sum_le_sum fun i _ => hterm_i i
        _ = (Q.n : ℝ) * (2 * (δ_a + 2 * Real.sqrt δ_a)) := by
            rw [list_sum_map_const, List.length_finRange]
        _ ≤ η / 2 := hδ_err
    -- Pick `N₀` from `hP_zero` so `|B_N|⁻¹ * H(P_{B_N}) < η / 2` for `N ≥ max N₀ 1`!
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hP_zero) (η / 2) (half_pos hη)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
    have hfol_pos : (0 : ℝ) < ((folnerBoxZr r N).card : ℝ) := by
      rw [folnerBoxZr_card hr N]
      have : 0 < (2 * N + 1) ^ (r - 1) * N :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pos_of_ne_zero (by omega))
      exact_mod_cast this
    have hQN_le : shannonEntropy μ (joinAlongList G.T Q (folnerBoxZr r N).toList) ≤
        shannonEntropy μ (joinAlongList G.T P (folnerBoxZr r N).toList) +
          ((folnerBoxZr r N).card : ℝ) * discCondEntropy μ Q P := by
      have h1 := shannonEntropy_le_join_left μ
        (joinAlongList G.T Q (folnerBoxZr r N).toList)
        (joinAlongList G.T P (folnerBoxZr r N).toList)
      have h2 : shannonEntropy μ
          ((joinAlongList G.T Q (folnerBoxZr r N).toList).join
            (joinAlongList G.T P (folnerBoxZr r N).toList)) =
          shannonEntropy μ (joinAlongList G.T P (folnerBoxZr r N).toList) +
            discCondEntropy μ (joinAlongList G.T Q (folnerBoxZr r N).toList)
              (joinAlongList G.T P (folnerBoxZr r N).toList) := by
        unfold discCondEntropy; ring
      have h3 := discCondEntropy_joinAlongList_le G.T Q P (folnerBoxZr r N).toList
      rw [Finset.length_toList] at h3
      linarith
    have hPN_lt : ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList G.T P (folnerBoxZr r N).toList) < η / 2 := by
      have h0 := hN₀ N ((le_max_left N₀ 1).trans hN)
      rw [Real.dist_eq, sub_zero] at h0
      exact (le_abs_self _).trans_lt h0
    have hnonneg : 0 ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList G.T Q (folnerBoxZr r N).toList) :=
      mul_nonneg (inv_nonneg.mpr hfol_pos.le) (shannonEntropy_nonneg μ _)
    have hdiv_lt : ((folnerBoxZr r N).card : ℝ)⁻¹ *
        shannonEntropy μ (joinAlongList G.T Q (folnerBoxZr r N).toList) < η := by
      calc ((folnerBoxZr r N).card : ℝ)⁻¹ *
            shannonEntropy μ (joinAlongList G.T Q (folnerBoxZr r N).toList)
          ≤ ((folnerBoxZr r N).card : ℝ)⁻¹ *
              (shannonEntropy μ (joinAlongList G.T P (folnerBoxZr r N).toList) +
                ((folnerBoxZr r N).card : ℝ) * discCondEntropy μ Q P) :=
            mul_le_mul_of_nonneg_left hQN_le (inv_nonneg.mpr hfol_pos.le)
        _ = ((folnerBoxZr r N).card : ℝ)⁻¹ *
              shannonEntropy μ (joinAlongList G.T P (folnerBoxZr r N).toList) +
            discCondEntropy μ Q P := by
            rw [mul_add, inv_mul_cancel_left₀ hfol_pos.ne']
        _ < η / 2 + η / 2 := add_lt_add_of_lt_of_le hPN_lt hcond_QP
        _ = η := add_halves η
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hdiv_lt
  -- Step 3: Conclude `dynEntropyZr G.T Q = 0` and `r = 1` full half-space tail!
  refine ⟨fun Q => (hall_Q_zero Q).liminf_eq, fun hr1 => ?_⟩
  subst hr1
  intro Q φ hφ s hs
  exact r1_full_halfSpaceTail_of_tendsto_zero μ G.T Q (hall_Q_zero Q) φ hφ s hs

/-! ## Kolmogorov existence of stationary real Gaussian `ℤ^r`-actions & Fix 6 convergence -/

private lemma torusChar_continuous_sc {r : ℕ} (w : Fin r → ℤ) :
    Continuous (torusChar w) := by
  have hfn : torusChar w = ⇑(UnitAddTorus.mFourier (d := Fin r) w) := by
    funext θ
    unfold torusChar UnitAddTorus.mFourier
    exact Finset.prod_congr rfl fun c _ => toCircle_zpow_eq_fourier (θ c) (w c)
  rw [hfn]
  exact (UnitAddTorus.mFourier w).continuous

private lemma torusChar_neg_sc {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar (-w) θ = starRingEnd ℂ (torusChar w θ) := by
  unfold torusChar
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.neg_apply, toCircle_zpow_eq_fourier, toCircle_zpow_eq_fourier, AddCircle.fourier_neg]

private lemma torusChar_add_sc {r : ℕ} (u w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar (u + w) θ = torusChar u θ * torusChar w θ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.add_apply, toCircle_zpow_eq_fourier, toCircle_zpow_eq_fourier, toCircle_zpow_eq_fourier,
    AddCircle.fourier_add]

private lemma torusChar_neg_arg_sc {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar w (-θ) = torusChar (-w) θ := by
  unfold torusChar
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.neg_apply, Pi.neg_apply, toCircle_neg_zpow]

private lemma torusFourier_neg_re_sc {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ_symm : IsSymmetricTorusMeasure σ) (w : Fin r → ℤ) :
    (torusFourier σ (-w)).re = (torusFourier σ w).re := by
  unfold torusFourier
  have h1 : ∫ θ, torusChar (-w) θ ∂σ = ∫ θ, torusChar w (-θ) ∂σ :=
    integral_congr_ae (Eventually.of_forall fun θ => (torusChar_neg_arg_sc w θ).symm)
  rw [h1]
  have hmap := integral_map (continuous_neg.measurable.aemeasurable)
    (f := torusChar w) (by rw [hσ_symm]; exact (torusChar_continuous_sc w).aestronglyMeasurable)
  rw [hσ_symm] at hmap
  rw [← hmap]

private def specCovMatSC {r : ℕ} (σ : Measure (Fin r → AddCircle (1 : ℝ)))
    (I : Finset (Fin r → ℤ)) : Matrix I I ℝ :=
  Matrix.of fun u w => (torusFourier σ (u.1 - w.1)).re

private lemma specCovMatSC_posSemidef {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ_symm : IsSymmetricTorusMeasure σ) (I : Finset (Fin r → ℤ)) :
    (specCovMatSC σ I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext u w
    simp only [Matrix.conjTranspose_apply, star_trivial, specCovMatSC, Matrix.of_apply]
    have hneg : w.1 - u.1 = -(u.1 - w.1) := by abel
    rw [hneg, torusFourier_neg_re_sc σ hσ_symm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, specCovMatSC, Matrix.of_apply,
      Finset.mul_sum]
    have hint_c : ∀ u w : I, Integrable (torusChar (u.1 - w.1)) σ := fun u w =>
      Integrable.of_bound (torusChar_continuous_sc (u.1 - w.1)).aestronglyMeasurable 1
        (Eventually.of_forall fun θ => by
          unfold torusChar; rw [norm_prod]; simp)
    have hrew : ∑ u : I, ∑ w : I, x u * ((torusFourier σ (u.1 - w.1)).re * x w) =
        ∫ θ, ‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 ∂σ := by
      have hterm : ∀ u w : I,
          x u * ((torusFourier σ (u.1 - w.1)).re * x w) =
            (∫ θ, ((x u : ℂ) * torusChar u.1 θ) *
              starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) ∂σ).re := by
        intro u w
        have hpt : ∀ θ, ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) =
            ((x u * x w : ℝ) : ℂ) * torusChar (u.1 - w.1) θ := by
          intro θ
          rw [map_mul, Complex.conj_ofReal, ← torusChar_neg_sc, Complex.ofReal_mul]
          rw [sub_eq_add_neg, torusChar_add_sc]
          ring
        simp_rw [hpt]
        rw [integral_const_mul, Complex.re_ofReal_mul]
        unfold torusFourier; ring
      simp_rw [hterm]
      have hint_term : ∀ u w : I, Integrable
          (fun θ => ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ)) σ := fun u w => by
        refine ((hint_c u w).const_mul ((x u * x w : ℝ) : ℂ)).congr (Eventually.of_forall fun θ => ?_)
        dsimp only
        rw [map_mul, Complex.conj_ofReal, ← torusChar_neg_sc, Complex.ofReal_mul,
          sub_eq_add_neg, torusChar_add_sc]
        ring
      have hsum_re : ∑ u : I, ∑ w : I,
          (∫ θ, ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) ∂σ).re =
          (∑ u : I, ∑ w : I,
            ∫ θ, ((x u : ℂ) * torusChar u.1 θ) *
              starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) ∂σ).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun u _ => (Complex.re_sum _ _).symm
      rw [hsum_re]
      have hsum_int :
          ∑ u : I, ∑ w : I, ∫ θ, ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) ∂σ =
          ∫ θ, ∑ u : I, ∑ w : I, ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) ∂σ := by
        symm
        rw [integral_finsetSum Finset.univ fun u _ =>
          integrable_finsetSum Finset.univ fun w _ => hint_term u w]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact integral_finsetSum Finset.univ fun w _ => hint_term u w
      rw [hsum_int]
      have hnorm : ∀ θ,
          ∑ u : I, ∑ w : I, ((x u : ℂ) * torusChar u.1 θ) *
            starRingEnd ℂ ((x w : ℂ) * torusChar w.1 θ) =
          ((‖∑ u : I, (x u : ℂ) * torusChar u.1 θ‖ ^ 2 : ℝ) : ℂ) := by
        intro θ
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hnorm]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    rw [hrew]
    exact integral_nonneg fun _ => sq_nonneg _

private def specProjFamSC {r : ℕ} (σ : Measure (Fin r → AddCircle (1 : ℝ)))
    (I : Finset (Fin r → ℤ)) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (specCovMatSC σ I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

private instance isGaussian_specProjFamSC {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) (I : Finset (Fin r → ℤ)) :
    IsGaussian (specProjFamSC σ I) := by
  rw [specProjFamSC,
    show ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm = ⇑(EuclideanSpace.equiv I ℝ) from rfl]
  infer_instance

private instance isProb_specProjFamSC {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) (I : Finset (Fin r → ℤ)) :
    IsProbabilityMeasure (specProjFamSC σ I) := by
  unfold specProjFamSC
  infer_instance

private lemma isProjectiveMeasureFamily_specProjFamSC {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ_symm : IsSymmetricTorusMeasure σ) :
    IsProjectiveMeasureFamily (α := fun _ : Fin r → ℤ => ℝ) (specProjFamSC σ) := by
  intro I J hJI
  nth_rw 2 [specProjFamSC]
  rw [Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ => ℝ) hJI ∘
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        WithLp.ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by ext; simp
    have hsub : (specCovMatSC σ I).submatrix
        (fun i : J => ⟨i.1, hJI i.2⟩) (fun i : J => ⟨i.1, hJI i.2⟩) = specCovMatSC σ J := rfl
    have hmp1 := measurePreserving_restrict₂_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ I)) (specCovMatSC_posSemidef σ hσ_symm I) hJI
    have h0 : (0 : EuclideanSpace ℝ I).restrict₂ hJI = 0 := by ext; simp
    rw [h0, hsub] at hmp1
    have hmp2 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ)
        (multivariateGaussian 0 (specCovMatSC σ J)) (specProjFamSC σ J) :=
      ⟨by fun_prop, rfl⟩
    rw [hcomp, (hmp2.comp hmp1).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

private lemma exists_stationaryGaussianAction_of_torusMeasure {r : ℕ}
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ_symm : IsSymmetricTorusMeasure σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
      Nonempty (StationaryGaussianAction r Ω μ σ) := by
  let hfam := isProjectiveMeasureFamily_specProjFamSC σ hσ_symm
  let Ω : Type := (Fin r → ℤ) → ℝ
  let μ : Measure Ω := MeasureTheory.projectiveLimit (specProjFamSC σ) hfam
  have hlim : IsProjectiveLimit μ (specProjFamSC σ) := isProjectiveLimit_projectiveLimit hfam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_projectiveLimit hfam
  -- Shift action `(act v ω) u = ω (u + v)`
  let act : (Fin r → ℤ) → Ω → Ω := fun v ω u => ω (u + v)
  have hact_m : ∀ v, Measurable (act v) := fun v =>
    measurable_pi_iff.mpr fun u => measurable_pi_apply (u + v)
  have hact_mp : ∀ v, MeasurePreserving (act v) μ μ := by
    intro v
    refine ⟨hact_m v, ?_⟩
    refine IsProjectiveLimit.unique (P := specProjFamSC σ) ?_ hlim
    intro I
    let Iv : Finset (Fin r → ℤ) := I.image (fun u => u + v)
    let eI : I ≃ Iv :=
      { toFun := fun u => ⟨u.1 + v, Finset.mem_image_of_mem _ u.2⟩
        invFun := fun w => ⟨w.1 - v, by
          rcases Finset.mem_image.mp w.2 with ⟨u, hu, heq⟩
          rwa [← heq, add_sub_cancel_right]⟩
        left_inv := fun u => Subtype.ext (add_sub_cancel_right u.1 v)
        right_inv := fun w => Subtype.ext (sub_add_cancel w.1 v) }
    let reidx : (Iv → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun u => ContinuousLinearMap.proj (eI u)
    have hcomp : I.restrict ∘ act v = reidx ∘ Iv.restrict := by
      funext ω; ext u; rfl
    rw [Measure.map_map (I.measurable_restrict) (hact_m v), hcomp,
      ← Measure.map_map reidx.continuous.measurable (Iv.measurable_restrict), hlim Iv]
    -- Show `(specProjFamSC σ Iv).map reidx = specProjFamSC σ I` by `IsGaussian.ext` on `EuclideanSpace`
    let L_euc : EuclideanSpace ℝ Iv →L[ℝ] EuclideanSpace ℝ I :=
      ((EuclideanSpace.equiv I ℝ).symm.toContinuousLinearMap.comp reidx).comp
        (EuclideanSpace.equiv Iv ℝ).toContinuousLinearMap
    have hpush : (multivariateGaussian 0 (specCovMatSC σ Iv)).map L_euc =
        multivariateGaussian 0 (specCovMatSC σ I) := by
      apply IsGaussian.ext
      · simp only [id_eq]
        rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id,
          integral_id_multivariateGaussian, integral_id_multivariateGaussian, map_zero]
      · rw [← ContinuousLinearMap.toBilinForm_inj]
        refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis fun i j => ?_
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          covarianceBilin_apply_eq_cov, covariance_map]
        · have hcoord : ∀ k : I,
              (fun u : EuclideanSpace ℝ I => inner ℝ ((EuclideanSpace.basisFun I ℝ).toBasis k) u) ∘
                L_euc = fun u : EuclideanSpace ℝ Iv => u (eI k) := by
            intro k; ext u
            simp [L_euc, PiLp.inner_apply, reidx]
          rw [hcoord i, hcoord j,
            covariance_eval_multivariateGaussian (specCovMatSC_posSemidef σ hσ_symm Iv),
            covarianceBilin_multivariateGaussian (specCovMatSC_posSemidef σ hσ_symm I)]
          simp only [specCovMatSC, Matrix.of_apply, eI, Equiv.coe_fn_mk,
            EuclideanSpace.basisFun_toBasis]
          have hsub : (i.1 + v) - (j.1 + v) = i.1 - j.1 := by abel
          simp [hsub, Matrix.mulVec_single]
        · exact Measurable.aestronglyMeasurable (by fun_prop)
        · exact Measurable.aestronglyMeasurable (by fun_prop)
        · exact L_euc.continuous.aemeasurable
        · exact IsGaussian.memLp_two_id
    have hmap_eq : (specProjFamSC σ Iv).map reidx =
        ((multivariateGaussian 0 (specCovMatSC σ Iv)).map L_euc).map
          (MeasurableEquiv.toLp 2 (I → ℝ)).symm := by
      dsimp only [specProjFamSC]
      rw [Measure.map_map reidx.continuous.measurable (by fun_prop),
        Measure.map_map (by fun_prop) L_euc.continuous.measurable]
      rfl
    rw [hmap_eq, hpush]; rfl
  let T : ZrAction r Ω μ :=
    { act := act
      act_zero := fun ω => by ext u; simp [act]
      act_add := fun v₁ v₂ ω => by ext u; dsimp [act]; rw [add_assoc, add_comm v₁ v₂]
      mp := hact_mp }
  have hGP : IsGaussianProcess (fun u (ω : Ω) => ω u) μ := by
    refine ⟨fun I => ?_⟩
    refine ⟨(I.measurable_restrict).aemeasurable, ?_⟩
    change IsGaussian (μ.map I.restrict)
    rw [hlim I]
    exact isGaussian_specProjFamSC σ I
  have hcentered : ∀ u : Fin r → ℤ, ∫ ω, ω u ∂μ = 0 := by
    intro u
    let I : Finset (Fin r → ℤ) := {u}
    let iu : I := ⟨u, Finset.mem_singleton_self u⟩
    have hmap := integral_map I.measurable_restrict.aemeasurable
      (f := fun y : I → ℝ => y iu)
      (by rw [hlim I]; exact (measurable_pi_apply (X := fun _ : I => ℝ) iu).aestronglyMeasurable)
    rw [hlim I] at hmap
    change ∫ ω, (I.restrict ω) iu ∂μ = 0
    rw [← hmap, specProjFamSC,
      integral_map (MeasurableEquiv.measurable _).aemeasurable
        (f := fun y : I → ℝ => y iu)
        (measurable_pi_apply (X := fun _ : I => ℝ) iu).aestronglyMeasurable]
    let Lu : EuclideanSpace ℝ I →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) iu).comp
        (EuclideanSpace.equiv I ℝ).toContinuousLinearMap
    change ∫ x, Lu x ∂multivariateGaussian 0 (specCovMatSC σ I) = 0
    rw [Lu.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
  have hcov : ∀ u w : Fin r → ℤ, ∫ ω, ω u * ω w ∂μ = (torusFourier σ (u - w)).re := by
    intro u w
    let I : Finset (Fin r → ℤ) := {u, w}
    let iu : I := ⟨u, Finset.mem_insert_self u {w}⟩
    let iw : I := ⟨w, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩
    have hmap := integral_map I.measurable_restrict.aemeasurable
      (f := fun y : I → ℝ => y iu * y iw)
      (by rw [hlim I]
          exact ((measurable_pi_apply (X := fun _ : I => ℝ) iu).mul
            (measurable_pi_apply (X := fun _ : I => ℝ) iw)).aestronglyMeasurable)
    rw [hlim I] at hmap
    change ∫ ω, (I.restrict ω) iu * (I.restrict ω) iw ∂μ = _
    rw [← hmap, specProjFamSC,
      integral_map (MeasurableEquiv.measurable _).aemeasurable
        (f := fun y : I → ℝ => y iu * y iw)
        ((measurable_pi_apply (X := fun _ : I => ℝ) iu).mul
          (measurable_pi_apply (X := fun _ : I => ℝ) iw)).aestronglyMeasurable]
    have hce := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
      (specCovMatSC_posSemidef σ hσ_symm I) iu iw
    have hLp_eval : ∀ k : I,
        MemLp (fun x : EuclideanSpace ℝ I => x k) 2 (multivariateGaussian 0 (specCovMatSC σ I)) := by
      intro k
      let Lk : EuclideanSpace ℝ I →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) k).comp (EuclideanSpace.equiv I ℝ).toContinuousLinearMap
      exact (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 (specCovMatSC σ I))).map Lk |>.memLp_two
    rw [covariance_eq_sub (hLp_eval iu) (hLp_eval iw)] at hce
    have h0u : ∫ x : EuclideanSpace ℝ I, x iu ∂multivariateGaussian 0 (specCovMatSC σ I) = 0 := by
      let Lu : EuclideanSpace ℝ I →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) iu).comp
          (EuclideanSpace.equiv I ℝ).toContinuousLinearMap
      change ∫ x, Lu x ∂multivariateGaussian 0 (specCovMatSC σ I) = 0
      rw [Lu.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
    change ∫ x : EuclideanSpace ℝ I, x iu * x iw ∂multivariateGaussian 0 (specCovMatSC σ I) -
      (∫ x : EuclideanSpace ℝ I, x iu ∂multivariateGaussian 0 (specCovMatSC σ I)) *
      (∫ x : EuclideanSpace ℝ I, x iw ∂multivariateGaussian 0 (specCovMatSC σ I)) = _ at hce
    rw [h0u, zero_mul, sub_zero] at hce
    simpa [specCovMatSC] using hce
  refine ⟨Ω, inferInstance, μ, inferInstance, ⟨{
    T := T
    X := fun u ω => ω u
    isGaussian := hGP
    measurable_X := fun u => measurable_pi_apply u
    generates := rfl
    stationary := fun _ _ _ => rfl
    centered := hcentered
    cov_eq := hcov
    symm := hσ_symm
    finite_σ := inferInstance }⟩⟩

private lemma torusProdMeasure_symm {r : ℕ}
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν) :
    IsSymmetricTorusMeasure (torusProdMeasure r ν) := by
  unfold IsSymmetricTorusMeasure torusProdMeasure
  have h1 : (fun θ : Fin r → AddCircle (1 : ℝ) => -θ) = fun θ c => -(θ c) := rfl
  rw [h1]
  have hmp : ∀ c : Fin r, MeasurePreserving (fun θ : AddCircle (1 : ℝ) => -θ) ν ν :=
    fun _ => ⟨continuous_neg.measurable, hν_symm⟩
  exact (MeasureTheory.measurePreserving_pi _ _ (fun c => hmp c)).map_eq

private lemma nilsequence_const_converges_sc (hLeib : LeibmanPolyInput)
    {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) := by
  rcases hw with ⟨s, _, hws⟩
  have hbasic : ∀ u : ℕ → ℂ, BasicNilsequence s u →
      ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N u (fun _ => 1)) atTop (𝓝 L) := by
    rintro u ⟨d, N_grp, inst1, inst2, inst3, inst4, inst5, inst6, Γ, inst7, inst8, inst9,
      F, τ, x₀, _, hu⟩
    let g : ℤ → N_grp := fun n => τ ^ n
    have hg : IsPolyGroupSeq g := ⟨1, fun _ => τ, fun _ => Polynomial.X, fun n => by simp [g]⟩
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
      congr 1; refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat)‖ ≤ (N : ℝ) * ε := by
      calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (u₁ n.toNat - u₂ n.toNat)‖
          ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖u₁ n.toNat - u₂ n.toNat‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ε :=
            Finset.sum_le_sum fun n hn => hbd n.toNat (by have := (Finset.mem_Icc.mp hn).1; omega)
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
  obtain ⟨N₀, hN₀⟩ := (Metric.cauchySeq_iff.mp hLu.cauchySeq) (ε / 4) (by linarith)
  refine ⟨max 1 N₀, fun M₁ hM₁ M₂ hM₂ => ?_⟩
  have h1 := hAvgDiff w u (ε / 4) (by linarith) hu_approx M₁ ((le_max_left 1 N₀).trans hM₁)
  have h2 := hAvgDiff w u (ε / 4) (by linarith) hu_approx M₂ ((le_max_left 1 N₀).trans hM₂)
  have h3 := hN₀ M₁ ((le_max_right 1 N₀).trans hM₁) M₂ ((le_max_right 1 N₀).trans hM₂)
  rw [dist_eq_norm] at h3 ⊢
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

private lemma fin_prod_telescope_sc {k : ℕ} (a b : Fin k → ℂ) :
    ∏ m : Fin k, a m =
      (∏ m : Fin k, b m) +
      ∑ l : Fin k, ∏ m : Fin k,
        (if m.val < l.val then b m else if m = l then a m - b m else a m) := by
  let P_step : ℕ → ℂ := fun j => ∏ m : Fin k, (if m.val < j then b m else a m)
  have hP0 : P_step 0 = ∏ m : Fin k, a m := Finset.prod_congr rfl fun m _ => by simp
  have hPk : P_step k = ∏ m : Fin k, b m := Finset.prod_congr rfl fun m _ => ite_eq_left m.isLt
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
    change P_step l.val = _ at h1; change P_step (l.val + 1) = _ at h2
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
        ∏ x ∈ Finset.univ.erase l, if x.val < l.val then b x else a x :=
      Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [herase, herase2, ← sub_mul]
  have hsum : ∑ l : Fin k, (P_step l.val - P_step (l.val + 1)) = P_step 0 - P_step k := by
    rw [Fin.sum_univ_eq_sum_range (fun j => P_step j - P_step (j + 1)) k]
    exact Finset.sum_range_sub' P_step k
  rw [← hP0, ← hPk]
  calc P_step 0 = P_step k + (P_step 0 - P_step k) := by ring
    _ = P_step k + ∑ l : Fin k, (P_step l.val - P_step (l.val + 1)) := by rw [← hsum]
    _ = _ := by congr 1; exact Finset.sum_congr rfl fun l _ => hstep l

theorem theorem_5_c_salem_cantor_zero_entropy
    (hHK : HostKraCriterionInput) (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    (ν : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure ν]
    (hν_symm : ν.map (fun θ => -θ) = ν)
    (hν_sing : Measure.MutuallySingular ν (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ)
    (hν_decay : ∀ n : ℤ,
      ‖∫ θ, (AddCircle.toCircle θ : ℂ) ^ n ∂ν‖ ≤ C * (1 + |(n : ℝ)|) ^ (-δ))
    (r : ℕ) (hr : 1 ≤ r) :
    Measure.MutuallySingular (torusProdMeasure r ν) (torusHaarMeasure r) ∧
    (∀ w : Fin r → ℤ,
      ‖torusFourier (torusProdMeasure r ν) w‖ ≤ C * (1 + (vecInfNorm w : ℝ)) ^ (-δ)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
      Nonempty (StationaryGaussianAction r Ω μ (torusProdMeasure r ν))) ∧
    (∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (G : StationaryGaussianAction r Ω μ (torusProdMeasure r ν)),
      (∀ Q : MeasPartition mΩ, dynEntropyZr G.T Q = 0) ∧
      (r = 1 → ∀ (Q : MeasPartition mΩ) (φ : (Fin r → ℤ) →+ ℤ), φ ≠ 0 →
        ∀ s : Set Ω,
          MeasurableSet[⨆ v : Fin r → ℤ, Q.sigma.comap (G.T.act v)] s →
          ∃ t : Set Ω, MeasurableSet[halfSpaceTail G.T φ Q] t ∧ μ (symmDiff s t) = 0) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ (P : Fin k → PolyVec r),
        (∀ m, IsNonconstPolyVec (P m)) →
        (∀ m m', m ≠ m' → IsNonconstPolyVec (P m - P m')) →
        ∀ (f : Fin k → Ω → ℂ), (∀ m, MemLp (f m) ⊤ μ) →
          ∀ᵐ ω ∂μ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
            ∃ L : ℂ,
              Tendsto (fun N : ℕ => weightedAvg N w (fun _ => 1)) atTop (𝓝 L) ∧
              Tendsto (fun N : ℕ => weightedAvg N w (polyProd G.T.act P f ω))
                atTop (𝓝 (L * ∏ m : Fin k, ∫ z, f m z ∂μ)))) := by
  have hfull := theorem_5_c_salem_cantor_zero_entropy_of_gen ν hν_symm hν_sing C δ hC hδ hν_decay r hr
  have : IsProbabilityMeasure (torusProdMeasure r ν) := by
    unfold torusProdMeasure; infer_instance
  refine ⟨hfull.1, hfull.2.1,
    exists_stationaryGaussianAction_of_torusMeasure (torusProdMeasure r ν)
      (torusProdMeasure_symm ν hν_symm),
    fun Ω mΩ μ _ G => ?_⟩
  have hbase := hfull.2.2 Ω μ G G.generates
  refine ⟨hbase.1, hbase.2, ?_⟩
  intro k hk P hP_nc hP_diff f hf
  -- Trivial base `Z = Unit` with `μZ = Measure.dirac ()`, `π ω = ((), ω)`
  let TZ : ZrAction r Unit (Measure.dirac ()) :=
    { act := fun _ u => u
      act_zero := fun _ => rfl
      act_add := fun _ _ _ => rfl
      mp := fun _ => MeasurePreserving.id _ }
  let π : Ω → Unit × Ω := fun ω => ((), ω)
  have hπ_mp : MeasurePreserving π μ ((Measure.dirac ()).prod μ) :=
    { measurable := measurable_const.prodMk measurable_id
      map_eq := (Measure.dirac_prod (x := ()) (ν := μ)).symm }
  have hπ_ext : IsCommutingExtension (prodZrAction TZ G.T) G.T π :=
    { mp := hπ_mp
      equivariant := fun _ _ => rfl }
  -- Telescope `f m` against constant `c_m := ∫ z, f m z ∂μ`
  let c : Fin k → ℂ := fun m => ∫ z, f m z ∂μ
  let g_slot : Fin k → Fin k → Ω → ℂ := fun l m ω =>
    if m.val < l.val then c m else if m = l then f l ω - c l else f m ω
  have hslot_vanish : ∀ l : Fin k, ∀ᵐ ω ∂μ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      Tendsto (fun N : ℕ => weightedAvg N w (polyProd G.T.act P (g_slot l) ω)) atTop (𝓝 0) := by
    intro l
    have hgl_memLp : ∀ m : Fin k, MemLp (g_slot l m) ⊤ μ := by
      intro m
      dsimp only [g_slot]
      split_ifs
      · exact memLp_const (c m)
      · exact (hf l).sub (memLp_const (c l))
      · exact hf m
    let ft : Unit × Ω → ℂ := fun p => f l p.2 - c l
    have hft_memLp : MemLp ft ⊤ ((Measure.dirac ()).prod μ) := by
      have hsnd : MeasurePreserving Prod.snd ((Measure.dirac ()).prod μ) μ :=
        MeasureTheory.measurePreserving_snd
      exact ((hf l).sub (memLp_const (c l))).comp_measurePreserving hsnd
    have hft_eq : ∀ ω, g_slot l l ω = ft (π ω) := fun ω => by
      simp [g_slot, ft, π]
    have hft_cond : ((Measure.dirac ()).prod μ)[ft |
        (inferInstance : MeasurableSpace Unit).comap Prod.fst] =ᵐ[(Measure.dirac ()).prod μ] 0 := by
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq
        (measurable_fst.comap_le) (hft_memLp.integrable le_top)
        (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
      rw [Pi.zero_def, integral_zero]
      rcases hs with ⟨A, _, rfl⟩
      by_cases hA : () ∈ A
      · have hpre : (Prod.fst : Unit × Ω → Unit) ⁻¹' A = Set.univ := by
          ext ⟨u, _⟩; simp [Subsingleton.elim u (), hA]
        rw [hpre, setIntegral_univ]
        have hsnd : MeasurePreserving Prod.snd ((Measure.dirac ()).prod μ) μ :=
          MeasureTheory.measurePreserving_snd
        have h1 : ∫ p, ft p ∂((Measure.dirac ()).prod μ) = ∫ z, (f l z - c l) ∂μ := by
          have := integral_map hsnd.measurable.aemeasurable
            (f := fun z => f l z - c l)
            (by rw [hsnd.map_eq]; exact ((hf l).sub (memLp_const (c l))).aestronglyMeasurable)
          rw [hsnd.map_eq] at this
          exact this.symm
        rw [h1, integral_sub ((hf l).integrable le_top) (integrable_const _), integral_const]
        simp [c, Measure.real]
      · have hpre : (Prod.fst : Unit × Ω → Unit) ⁻¹' A = ∅ := by
          ext ⟨u, _⟩; simp [Subsingleton.elim u (), hA]
        rw [hpre, setIntegral_empty]
    have h5b := theorem_5_b_ii_gaussian_poly_decay hHK hMST hr hk P l (hP_nc l)
      (fun m hne => hP_diff l m hne.symm) TZ G G.T π hπ_ext none C δ hC hδ hfull.2.1
      (g_slot l) hgl_memLp ft hft_memLp hft_eq hft_cond
    filter_upwards [h5b] with ω hω w hw
    exact hω.2 w hw
  filter_upwards [ae_all_iff.mpr hslot_vanish] with ω hω w hw
  obtain ⟨L, hL⟩ := nilsequence_const_converges_sc hLeib hw
  refine ⟨L, hL, ?_⟩
  have hpoint : ∀ N : ℕ,
      weightedAvg N w (polyProd G.T.act P f ω) =
        weightedAvg N w (fun _ => 1) * (∏ m : Fin k, c m) +
        ∑ l : Fin k, weightedAvg N w (polyProd G.T.act P (g_slot l) ω) := by
    intro N
    unfold weightedAvg
    have hsum_tel : ∀ n : ℤ,
        w n.toNat * polyProd G.T.act P f ω n =
          w n.toNat * (∏ m : Fin k, c m) +
          ∑ l : Fin k, w n.toNat * polyProd G.T.act P (g_slot l) ω n := by
      intro n
      have htel := fin_prod_telescope_sc
        (fun m : Fin k => f m (G.T.act (evalPolyVec (P m) n) ω)) c
      dsimp only [polyProd]
      rw [htel, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun m _ => ?_
      dsimp only [g_slot]
      split_ifs with hlt heq
      · rfl
      · subst heq; rfl
      · rfl
    simp_rw [hsum_tel]
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [← Finset.sum_mul, mul_assoc]
      simp only [mul_one]
    · rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [hpoint]
  have hsum_zero : Tendsto (fun N : ℕ =>
      ∑ l : Fin k, weightedAvg N w (polyProd G.T.act P (g_slot l) ω)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun l _ => hω l w hw
  have hconst_prod : Tendsto (fun N : ℕ =>
      weightedAvg N w (fun _ => 1) * (∏ m : Fin k, c m)) atTop (𝓝 (L * ∏ m : Fin k, c m)) :=
    hL.mul_const _
  simpa using hconst_prod.add hsum_zero

end PolyGowersPET
