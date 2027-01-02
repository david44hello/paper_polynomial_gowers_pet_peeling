-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyGowersPET.Defs
public import PolyGowersPET.GowersTools
public import PolyGowersPET.PolyCount
public import PolyGowersPET.SymbolicPET
public import PolyGowersPET.PETTheorem
public import PolyGowersPET.EdgeCover
public import PolyGowersPET.GaussianActions5b

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

/-- Purely atomic Borel measure on `𝕋^r`: supported on a countable set of atoms. -/
def IsPurelyAtomicTorusMeasure {r : ℕ} (σ : Measure (Fin r → AddCircle (1 : ℝ))) : Prop :=
  ∃ S : Set (Fin r → AddCircle (1 : ℝ)), S.Countable ∧ σ Sᶜ = 0

section MixedAtomicGaussianHelpers

open scoped Manifold

private instance instFactZeroLtOneG : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma le_of_sq_le_sqG {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  nonneg_le_nonneg_of_sq_le_sq hb (by simpa only [sq] using h)

private lemma sum_ite_subsetG {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → M) :
    (∑ u ∈ t, if u ∈ s then f u else 0) = ∑ u ∈ s, f u := by
  rw [← Finset.sum_subset hst (fun u _ hu => ite_eq_right_iff.mpr fun h => absurd h hu)]
  exact Finset.sum_congr rfl fun u hu => ite_eq_left_iff.mpr fun h => absurd hu h

/-! #### Torus characters `torusChar` and `UnitAddTorus.mFourier` -/

private lemma toCircle_zpow_eq_fourierG (n : ℤ) (x : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle x : ℂ) ^ n = AddCircle.fourier n x := by
  have hne : (AddCircle.toCircle x : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by simp)
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, AddCircle.fourier_zero]
  | succ k ih =>
      rw [zpow_add_one₀ hne, ih, AddCircle.fourier_add, AddCircle.fourier_one]
  | pred k ih =>
      have hk : -(k : ℤ) - 1 = -(k : ℤ) + (-1 : ℤ) := by ring
      have hinv : ((AddCircle.toCircle x : ℂ))⁻¹ = starRingEnd ℂ (AddCircle.toCircle x : ℂ) := by
        rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
      rw [hk, zpow_add₀ hne, ih, zpow_neg_one, hinv, AddCircle.fourier_add]
      congr 1
      rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, AddCircle.fourier_neg, AddCircle.fourier_one]

private lemma torusChar_eq_mFourierG {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar w θ = UnitAddTorus.mFourier w θ := by
  unfold torusChar UnitAddTorus.mFourier
  exact Finset.prod_congr rfl fun c _ => toCircle_zpow_eq_fourierG (w c) (θ c)

private lemma continuous_torusCharG {r : ℕ} (w : Fin r → ℤ) :
    Continuous (torusChar w) := by
  have hfn : torusChar w = ⇑(UnitAddTorus.mFourier (d := Fin r) w) :=
    funext fun θ => torusChar_eq_mFourierG w θ
  rw [hfn]
  exact (UnitAddTorus.mFourier w).continuous

private lemma torusChar_zeroG {r : ℕ} (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar 0 θ = 1 := by
  rw [torusChar_eq_mFourierG, UnitAddTorus.mFourier_zero]; rfl

private lemma torusChar_zero_rightG {r : ℕ} (v : Fin r → ℤ) :
    torusChar v (0 : Fin r → AddCircle (1 : ℝ)) = 1 := by
  unfold torusChar; simp

private lemma torusChar_addG {r : ℕ} (u w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar (u + w) θ = torusChar u θ * torusChar w θ := by
  simp only [torusChar_eq_mFourierG, UnitAddTorus.mFourier_add]

private lemma torusChar_negG {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar (-w) θ = starRingEnd ℂ (torusChar w θ) := by
  simp only [torusChar_eq_mFourierG, UnitAddTorus.mFourier_neg]

private lemma torusChar_neg_argG {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    torusChar w (-θ) = starRingEnd ℂ (torusChar w θ) := by
  unfold torusChar
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.neg_apply, toCircle_zpow_eq_fourierG, toCircle_zpow_eq_fourierG,
    AddCircle.fourier_apply, smul_neg, ← neg_smul, ← AddCircle.fourier_apply,
    AddCircle.fourier_neg]

private lemma torusChar_add_argG {r : ℕ} (w : Fin r → ℤ) (θ₁ θ₂ : Fin r → AddCircle (1 : ℝ)) :
    torusChar w (θ₁ + θ₂) = torusChar w θ₁ * torusChar w θ₂ := by
  unfold torusChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Pi.add_apply, toCircle_zpow_eq_fourierG, toCircle_zpow_eq_fourierG,
    toCircle_zpow_eq_fourierG, AddCircle.fourier_apply, AddCircle.fourier_apply,
    AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private lemma norm_torusCharG {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) :
    ‖torusChar w θ‖ = 1 := by
  unfold torusChar
  rw [norm_prod]
  simp

private lemma torusFourier_conj_of_symmG {r : ℕ}
    {σ : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σ]
    (hsymm : IsSymmetricTorusMeasure σ) (w : Fin r → ℤ) :
    starRingEnd ℂ (torusFourier σ w) = torusFourier σ w := by
  unfold torusFourier
  rw [← integral_conj]
  simp_rw [← torusChar_neg_argG]
  have hneg_m : Measurable (fun θ : Fin r → AddCircle (1 : ℝ) => -θ) := continuous_neg.measurable
  have hmap := integral_map hneg_m.aemeasurable
    (f := torusChar w)
    (by rw [hsymm]; exact (continuous_torusCharG w).aestronglyMeasurable)
  rw [hsymm] at hmap
  exact hmap.symm

private lemma torusFourier_eq_ofReal_reG {r : ℕ}
    {σ : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σ]
    (hsymm : IsSymmetricTorusMeasure σ) (w : Fin r → ℤ) :
    torusFourier σ w = ((torusFourier σ w).re : ℂ) := by
  have h := torusFourier_conj_of_symmG hsymm w
  apply Complex.ext
  · rfl
  · have him := congr_arg Complex.im h
    simp only [Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private lemma torusChar_eq_e_sum_of_liftG {r : ℕ} (w : Fin r → ℤ)
    (θ : Fin r → AddCircle (1 : ℝ)) (α : Fin r → ℝ)
    (hα : ∀ c : Fin r, (α c : AddCircle (1 : ℝ)) = θ c) :
    torusChar w θ = e (∑ c : Fin r, (w c : ℝ) * α c) := by
  unfold torusChar e
  simp only [← hα, toCircle_zpow_eq_fourierG, AddCircle.fourier_coe_apply, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast; ring

/-! #### Step 5a: Wiener's lemma (zero atoms under polynomial Fourier decay) & symmetric atom set -/

private lemma cesaro_unit_pow_tendstoG {z : ℂ} (hz1 : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, z ^ m) atTop (𝓝 0) := by
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hsub_ne
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
    (by
      have h1 : Tendsto (fun N : ℕ => (2 / ‖z - 1‖) * (N : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
          tendsto_natCast_atTop_atTop).const_mul (2 / ‖z - 1‖)
      exact h1)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hgeom := mul_geom_sum z N
  have hsum_norm : ‖∑ m ∈ Finset.range N, z ^ m‖ ≤ 2 / ‖z - 1‖ := by
    rw [le_div_iff₀ hsub_pos, mul_comm, ← norm_mul, hgeom]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  rw [norm_mul, norm_inv, Complex.norm_natCast, Real.rpow_neg hNpos.le, Real.rpow_one]
  calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, z ^ m‖
    _ ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = (2 / ‖z - 1‖) * (N : ℝ)⁻¹ := mul_comm _ _

private lemma wiener_no_atoms_of_poly_decay
    {r : ℕ} (hr : 1 ≤ r)
    {σdec : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σdec]
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (θ₀ : Fin r → AddCircle (1 : ℝ)) :
    σdec {θ₀} = 0 := by
  let castW : (Fin r → ℕ) → (Fin r → ℤ) := fun w c => (w c : ℤ)
  let K_fn : ℕ → (Fin r → AddCircle (1 : ℝ)) → ℂ := fun N θ =>
    if N = 0 then 0
    else (((N : ℂ) ^ r)⁻¹) *
      ∑ w ∈ Fintype.piFinset (fun _ : Fin r => Finset.range N),
        torusChar (-(castW w)) θ₀ * torusChar (castW w) θ
  have hK_prod : ∀ {N : ℕ}, 1 ≤ N → ∀ θ : Fin r → AddCircle (1 : ℝ),
      K_fn N θ = ∏ c : Fin r,
        ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
          ((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ m)) := by
    intro N hN1 θ
    have hN0 : N ≠ 0 := by omega
    simp only [K_fn, hN0, ↓reduceIte]
    have hterm : ∀ w : Fin r → ℕ,
        torusChar (-(castW w)) θ₀ * torusChar (castW w) θ =
          ∏ c : Fin r, ((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ (w c)) := by
      intro w
      unfold torusChar
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [Pi.neg_apply]
      dsimp [castW]
      rw [toCircle_zpow_eq_fourierG, toCircle_zpow_eq_fourierG]
      symm
      rw [← zpow_natCast, toCircle_zpow_eq_fourierG]
      simp only [AddCircle.fourier_apply]
      rw [smul_sub, sub_eq_add_neg, AddCircle.toCircle_add, Circle.coe_mul,
        ← neg_smul, mul_comm]
    simp_rw [hterm]
    rw [Finset.sum_prod_piFinset (Finset.range N)
      (fun c m => ((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ m))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hfactor_le1 : ∀ {N : ℕ}, 1 ≤ N → ∀ (θ : Fin r → AddCircle (1 : ℝ)) (c : Fin r),
      ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
        ((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ m)‖ ≤ 1 := by
    intro N hN1 θ c
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ m ∈ Finset.range N, ((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ m)‖
      _ ≤ (N : ℝ)⁻¹ * ∑ m ∈ Finset.range N, ‖((AddCircle.toCircle (θ c - θ₀ c) : ℂ) ^ m)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hK_meas : ∀ N, AEStronglyMeasurable (K_fn N) σdec := by
    intro N
    dsimp [K_fn]
    split_ifs
    · exact aestronglyMeasurable_const
    · exact (continuous_const.mul (continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_torusCharG (castW w)))).aestronglyMeasurable
  have hK_bdd : ∀ N, ∀ᵐ θ ∂σdec, ‖K_fn N θ‖ ≤ (1 : ℝ) := by
    intro N; refine Eventually.of_forall fun θ => ?_
    by_cases hN1 : 1 ≤ N
    · rw [hK_prod hN1 θ, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun c _ => hfactor_le1 hN1 θ c
    · have hN0 : N = 0 := by omega
      subst hN0; simp [K_fn]
  have hK_pt : ∀ θ : Fin r → AddCircle (1 : ℝ),
      Tendsto (fun N => K_fn N θ) atTop (𝓝 (({θ₀} : Set _).indicator (fun _ => (1 : ℂ)) θ)) := by
    intro θ
    by_cases hθ : θ = θ₀
    · subst hθ
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem]
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩)
      dsimp only
      rw [hK_prod hN1 θ]
      have hNpos : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      symm
      refine Finset.prod_eq_one fun c _ => ?_
      simp [sub_self, AddCircle.toCircle_zero, inv_mul_cancel₀ hNpos]
    · simp only [Set.mem_singleton_iff, hθ, not_false_eq_true, Set.indicator_of_notMem]
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hθ
      have hz_ne1 : (AddCircle.toCircle (θ c₀ - θ₀ c₀) : ℂ) ≠ 1 := by
        intro h1
        have h1' : AddCircle.toCircle (θ c₀ - θ₀ c₀) = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
          rw [AddCircle.toCircle_zero]
          exact Subtype.ext h1
        have hsub0 := AddCircle.injective_toCircle one_ne_zero h1'
        exact hc₀ (sub_eq_zero.mp hsub0)
      have hfac0 := cesaro_unit_pow_tendstoG (Circle.norm_coe _) hz_ne1
      rw [tendsto_zero_iff_norm_tendsto_zero] at hfac0 ⊢
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.eventually_atTop.mpr ⟨1, fun N hN1 => ?_⟩) hfac0
      rw [hK_prod hN1 θ, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀),
        norm_mul, norm_prod]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun c _ => hfactor_le1 hN1 θ c)
  have htend_dct := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    hK_meas (integrable_const 1) hK_bdd (Eventually.of_forall hK_pt)
  have hlim_ind : ∫ θ, ({θ₀} : Set _).indicator (fun _ => (1 : ℂ)) θ ∂σdec =
      ((σdec {θ₀}).toReal : ℂ) := by
    rw [integral_indicator (measurableSet_singleton θ₀), setIntegral_const,
      Measure.real, Complex.real_smul, mul_one]
  rw [hlim_ind] at htend_dct
  -- Show `∫ θ, K_fn N θ ∂σdec → 0` using `hdecay`
  have htend_zero : Tendsto (fun N => ∫ θ, K_fn N θ ∂σdec) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM_tend : Tendsto (fun M : ℕ => C_spec * (1 + (M : ℝ)) ^ (-δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (1 : ℝ) + (M : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop
      simpa using ((tendsto_rpow_neg_atTop hδ).comp h1).const_mul C_spec
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hM_tend (ε / 2) (half_pos hε)
    let M : ℕ := max M₀ 1
    have hM_lt : C_spec * (1 + (M : ℝ)) ^ (-δ) < ε / 2 := by
      have h := hM₀ M (le_max_left _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    let A_low : ℝ := C_spec * ((M : ℝ) ^ r)
    have hN_tend : Tendsto (fun N : ℕ => A_low * ((N : ℝ) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp
        tendsto_natCast_atTop_atTop).const_mul A_low
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hN_tend (ε / 2) (half_pos hε)
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN0 : N ≠ 0 := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlow_lt : A_low * (N : ℝ)⁻¹ < ε / 2 := by
      have h := hN₁ N hNN1
      rw [Real.dist_eq, sub_zero, Real.rpow_neg hNpos.le, Real.rpow_one,
        abs_of_nonneg (by positivity)] at h
      exact h
    let boxN := Fintype.piFinset (fun _ : Fin r => Finset.range N)
    have hint_K : ∫ θ, K_fn N θ ∂σdec =
        (((N : ℂ) ^ r)⁻¹) * ∑ w ∈ boxN,
          torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w) := by
      simp only [K_fn, hN0, ↓reduceIte]
      rw [integral_const_mul]
      congr 1
      rw [integral_finsetSum boxN fun w _ =>
        ((continuous_torusCharG (castW w)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).const_mul _]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_const_mul]; rfl
    rw [dist_zero_right, hint_K, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    rw [← Finset.sum_filter_add_sum_filter_not boxN (fun w => vecInfNorm (castW w) < M)]
    have hlow_card : (boxN.filter (fun w => vecInfNorm (castW w) < M)).card ≤ M ^ r := by
      have hsub : boxN.filter (fun w => vecInfNorm (castW w) < M) ⊆
          Fintype.piFinset (fun _ : Fin r => Finset.range M) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨_, hwM⟩
        rw [Fintype.mem_piFinset]
        intro c
        rw [Finset.mem_range]
        have hle : w c ≤ vecInfNorm (castW w) := by
          have : ((w c : ℤ)).natAbs = w c := Int.natAbs_natCast (w c)
          rw [← this]
          exact Finset.le_sup (f := fun d => (castW w d).natAbs) (Finset.mem_univ c)
        exact lt_of_le_of_lt hle hwM
      exact (Finset.card_le_card hsub).trans (by simp [Fintype.card_piFinset])
    have hterm_norm : ∀ w : Fin r → ℕ,
        ‖torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w)‖ ≤
          C_spec * (1 + (vecInfNorm (castW w) : ℝ)) ^ (-δ) := by
      intro w
      rw [norm_mul, norm_torusCharG, one_mul]
      exact hdecay (castW w)
    have hlow_sum : ‖∑ w ∈ boxN.filter (fun w => vecInfNorm (castW w) < M),
        torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w)‖ ≤ A_low := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w ∈ boxN.filter (fun w => vecInfNorm (castW w) < M),
              ‖torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w)‖
        _ ≤ ∑ _w ∈ boxN.filter (fun w => vecInfNorm (castW w) < M), C_spec := by
            refine Finset.sum_le_sum fun w _ => (hterm_norm w).trans ?_
            have hr1 : (1 + (vecInfNorm (castW w) : ℝ)) ^ (-δ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos
                (by have : (0 : ℝ) ≤ (vecInfNorm (castW w) : ℝ) := Nat.cast_nonneg _; linarith)
                (neg_nonpos.mpr hδ.le)
            exact mul_le_of_le_one_right hC_spec.le hr1
        _ = ((boxN.filter (fun w => vecInfNorm (castW w) < M)).card : ℝ) * C_spec := by simp
        _ ≤ ((M : ℝ) ^ r) * C_spec :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlow_card) hC_spec.le
        _ = A_low := mul_comm _ _
    have hhigh_sum : ‖∑ w ∈ boxN.filter (fun w => ¬ vecInfNorm (castW w) < M),
        torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w)‖ ≤
        ((N : ℝ) ^ r) * (C_spec * (1 + (M : ℝ)) ^ (-δ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ w ∈ boxN.filter (fun w => ¬ vecInfNorm (castW w) < M),
              ‖torusChar (-(castW w)) θ₀ * torusFourier σdec (castW w)‖
        _ ≤ ∑ _w ∈ boxN.filter (fun w => ¬ vecInfNorm (castW w) < M),
              (C_spec * (1 + (M : ℝ)) ^ (-δ)) := by
            refine Finset.sum_le_sum fun w hw => (hterm_norm w).trans ?_
            have hge : M ≤ vecInfNorm (castW w) := Nat.le_of_not_lt (Finset.mem_filter.mp hw).2
            have hgeR : (1 : ℝ) + (M : ℝ) ≤ 1 + (vecInfNorm (castW w) : ℝ) := by
              have : (M : ℝ) ≤ (vecInfNorm (castW w) : ℝ) := by exact_mod_cast hge
              linarith
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hgeR (neg_nonpos.mpr hδ.le))
              hC_spec.le
        _ = ((boxN.filter (fun w => ¬ vecInfNorm (castW w) < M)).card : ℝ) *
              (C_spec * (1 + (M : ℝ)) ^ (-δ)) := by simp
        _ ≤ ((N : ℝ) ^ r) * (C_spec * (1 + (M : ℝ)) ^ (-δ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : (boxN.filter (fun w => ¬ vecInfNorm (castW w) < M)).card ≤ N ^ r :=
              (Finset.card_filter_le _ _).trans (by simp [boxN, Fintype.card_piFinset])
            exact_mod_cast hc
    have hNr_ge_N : (N : ℝ) ≤ (N : ℝ) ^ r := by
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ r := pow_le_pow_right₀ hN1R hr
    have hNr_pos : 0 < (N : ℝ) ^ r := pow_pos hNpos r
    calc ((N : ℝ) ^ r)⁻¹ * ‖(∑ w ∈ boxN.filter _, _) + (∑ w ∈ boxN.filter _, _)‖
      _ ≤ ((N : ℝ) ^ r)⁻¹ * (A_low + ((N : ℝ) ^ r) * (C_spec * (1 + (M : ℝ)) ^ (-δ))) :=
          mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans (add_le_add hlow_sum hhigh_sum)) (by positivity)
      _ = ((N : ℝ) ^ r)⁻¹ * A_low + C_spec * (1 + (M : ℝ)) ^ (-δ) := by
          rw [mul_add, inv_mul_cancel_left₀ hNr_pos.ne']
      _ ≤ A_low * (N : ℝ)⁻¹ + C_spec * (1 + (M : ℝ)) ^ (-δ) := by
          rw [mul_comm ((N : ℝ) ^ r)⁻¹ A_low]
          have hA_nn : 0 ≤ A_low := by dsimp [A_low]; positivity
          exact add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hNpos hNr_ge_N) hA_nn) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hlow_lt hM_lt
      _ = ε := add_halves ε
  have heq0 : ((σdec {θ₀}).toReal : ℂ) = 0 := tendsto_nhds_unique htend_dct htend_zero
  have hreal0 : (σdec {θ₀}).toReal = 0 := Complex.ofReal_eq_zero.mp heq0
  exact (ENNReal.toReal_eq_zero_iff (σdec {θ₀})).mp hreal0 |>.resolve_right (measure_ne_top σdec _)

private lemma exists_symmetric_countable_atom_set
    {r : ℕ} (hr : 1 ≤ r)
    {σat σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    [IsFiniteMeasure σat] [IsFiniteMeasure σdec]
    (hσat : IsPurelyAtomicTorusMeasure σat)
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ)) :
    ∃ S : Set (Fin r → AddCircle (1 : ℝ)),
      S.Countable ∧ MeasurableSet S ∧ (∀ θ, -θ ∈ S ↔ θ ∈ S) ∧
      σat Sᶜ = 0 ∧ σdec S = 0 ∧
      (σat + σdec).restrict S = σat ∧ (σat + σdec).restrict Sᶜ = σdec := by
  rcases hσat with ⟨S₀, hS₀_cnt, hσat_S₀c⟩
  let S : Set (Fin r → AddCircle (1 : ℝ)) := S₀ ∪ ((fun θ => -θ) ⁻¹' S₀)
  have hS_cnt : S.Countable := hS₀_cnt.union (hS₀_cnt.preimage neg_injective)
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  have hS_symm : ∀ θ, -θ ∈ S ↔ θ ∈ S := by
    intro θ
    simp only [S, Set.mem_union, Set.mem_preimage, neg_neg]
    exact Or.comm
  have hσat_Sc : σat Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hσat_S₀c
  have hσdec_S : σdec S = 0 := by
    have h1 : S = ⋃ θ ∈ S, ({θ} : Set (Fin r → AddCircle (1 : ℝ))) :=
      (Set.biUnion_of_singleton S).symm
    rw [h1]
    exact (measure_biUnion_null_iff hS_cnt).mpr fun θ _ =>
      wiener_no_atoms_of_poly_decay hr C_spec δ hC_spec hδ hdecay θ
  have hrest_S : (σat + σdec).restrict S = σat := by
    ext E hE
    rw [Measure.restrict_apply hE, add_apply,
      measure_mono_null Set.inter_subset_right hσdec_S, add_zero]
    have hsplit := measure_inter_add_sdiff E hS_meas (μ := σat)
    have hdiff0 : σat (E \ S) = 0 := measure_mono_null (fun x hx => hx.2) hσat_Sc
    rw [hdiff0, add_zero] at hsplit
    exact hsplit
  have hrest_Sc : (σat + σdec).restrict Sᶜ = σdec := by
    ext E hE
    rw [Measure.restrict_apply hE, add_apply,
      measure_mono_null Set.inter_subset_right hσat_Sc, zero_add]
    have hsplit := measure_inter_add_sdiff E hS_meas.compl (μ := σdec)
    have hdiff0 : σdec (E \ Sᶜ) = 0 :=
      measure_mono_null (fun x hx => Classical.not_not.mp hx.2) hσdec_S
    rw [hdiff0, add_zero] at hsplit
    exact hsplit
  exact ⟨S, hS_cnt, hS_meas, hS_symm, hσat_Sc, hσdec_S, hrest_S, hrest_Sc⟩

/-! #### Step 5b: Complex & real first-chaos `L^2`-isometry, Gaussian limit law, and splitting -/

private lemma dense_trig_poly_L2_torusG
    {r : ℕ} (ν : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (ϕ : (Fin r → AddCircle (1 : ℝ)) → ℂ) (hϕ_m : Measurable ϕ)
    (B : ℝ) (hϕ_b : ∀ θ, ‖ϕ θ‖ ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (F₀ : Finset (Fin r → ℤ)) (c : (Fin r → ℤ) → ℂ),
      ∫ θ, ‖ϕ θ - ∑ w ∈ F₀, c w * torusChar w θ‖ ^ 2 ∂ν ≤ ε ^ 2 := by
  have hϕ_lp : MemLp ϕ 2 ν :=
    (memLp_top_of_bound hϕ_m.aestronglyMeasurable (max B 0)
      (Eventually.of_forall fun θ => (hϕ_b θ).trans (le_max_left B 0))).mono_exponent le_top
  let u_ϕ : Lp ℂ 2 ν := hϕ_lp.toLp ϕ
  have hdense_C := ContinuousMap.toLp_denseRange (α := UnitAddTorus (Fin r))
    (p := 2) ℂ ν ℂ (by norm_num)
  obtain ⟨_, ⟨g, rfl⟩, hg_dist⟩ := Metric.mem_closure_iff.mp (hdense_C u_ϕ) (ε / 2) (half_pos hε)
  let δ_c : ℝ := (ε / 2) / (Real.sqrt (ν.real Set.univ) + 1)
  have hδ_c : 0 < δ_c := div_pos (half_pos hε) (by positivity)
  have hg_mem_span : g ∈ closure ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin r))) : Submodule ℂ C(UnitAddTorus (Fin r), ℂ)) :
      Set C(UnitAddTorus (Fin r), ℂ)) := by
    change g ∈ ((Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure :
      Set C(UnitAddTorus (Fin r), ℂ))
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  obtain ⟨p_c, hp_span, hgp_dist⟩ := Metric.mem_closure_iff.mp hg_mem_span δ_c hδ_c
  obtain ⟨fc, hfc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp_span
  let F₀ : Finset (Fin r → ℤ) := fc.support
  let c : (Fin r → ℤ) → ℂ := fun w => fc w
  have hpc_eval : ∀ θ : Fin r → AddCircle (1 : ℝ),
      p_c θ = ∑ w ∈ F₀, c w * torusChar w θ := by
    intro θ
    rw [← hfc_eq]
    simp only [Finsupp.sum, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [torusChar_eq_mFourierG]
  let u_p : Lp ℂ 2 ν := ContinuousMap.toLp 2 ν ℂ p_c
  have hgp_lp : ‖ContinuousMap.toLp 2 ν ℂ g - u_p‖ ≤ ε / 2 := by
    have hnorm_sq : ‖ContinuousMap.toLp 2 ν ℂ g - u_p‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := ν)
        (ContinuousMap.toLp 2 ν ℂ g - u_p) (ContinuousMap.toLp 2 ν ℂ g - u_p)
      have hre := congr_arg RCLike.re hinner
      rw [inner_self_eq_norm_sq] at hre
      rw [hre]
      change (∫ θ, inner ℂ (((ContinuousMap.toLp 2 ν ℂ g - u_p : Lp ℂ 2 ν) : _ → ℂ) θ)
        (((ContinuousMap.toLp 2 ν ℂ g - u_p : Lp ℂ 2 ν) : _ → ℂ) θ) ∂ν).re ≤ (ε / 2) ^ 2
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      have hae_gp : ((ContinuousMap.toLp 2 ν ℂ g - u_p : Lp ℂ 2 ν) : _ → ℂ) =ᵐ[ν]
          fun θ => g θ - p_c θ := by
        rw [← map_sub]
        exact ContinuousMap.coeFn_toLp ν (g - p_c)
      have hint_eq : ∫ x, Complex.reCLM
          (inner ℂ (((ContinuousMap.toLp 2 ν ℂ g - u_p : Lp ℂ 2 ν) : _ → ℂ) x)
            (((ContinuousMap.toLp 2 ν ℂ g - u_p : Lp ℂ 2 ν) : _ → ℂ) x)) ∂ν =
          ∫ θ, ‖g θ - p_c θ‖ ^ 2 ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hae_gp] with θ hθ
        dsimp only [Function.comp_apply, Complex.reCLM_apply]
        rw [hθ, RCLike.inner_apply, Complex.mul_conj]
        simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [hint_eq]
      have hpt_le : ∀ θ, ‖g θ - p_c θ‖ ^ 2 ≤ δ_c ^ 2 := fun θ => by
        have h1 : ‖(g - p_c) θ‖ ≤ ‖g - p_c‖ := ContinuousMap.norm_coe_le_norm (g - p_c) θ
        have h2 : ‖g - p_c‖ ≤ δ_c := (dist_eq_norm g p_c ▸ hgp_dist).le
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const (δ_c ^ 2)) (Eventually.of_forall hpt_le)).trans ?_
      rw [integral_const, smul_eq_mul]
      have hsqrt_sq : ν.real Set.univ ≤ (Real.sqrt (ν.real Set.univ) + 1) ^ 2 := by
        have hnn : 0 ≤ ν.real Set.univ := ENNReal.toReal_nonneg
        have hsq : (Real.sqrt (ν.real Set.univ)) ^ 2 = ν.real Set.univ := Real.sq_sqrt hnn
        nlinarith [Real.sqrt_nonneg (ν.real Set.univ)]
      calc ν.real Set.univ * δ_c ^ 2
        _ ≤ (Real.sqrt (ν.real Set.univ) + 1) ^ 2 * δ_c ^ 2 :=
            mul_le_mul_of_nonneg_right hsqrt_sq (sq_nonneg _)
        _ = (ε / 2) ^ 2 := by
            dsimp [δ_c]
            have hne : Real.sqrt (ν.real Set.univ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    exact le_of_sq_le_sqG (half_pos hε).le hnorm_sq
  have htot_norm : ‖u_ϕ - u_p‖ ≤ ε := by
    have h1 : ‖u_ϕ - ContinuousMap.toLp 2 ν ℂ g‖ ≤ ε / 2 :=
      (dist_eq_norm u_ϕ (ContinuousMap.toLp 2 ν ℂ g) ▸ hg_dist).le
    calc ‖u_ϕ - u_p‖
      _ = ‖(u_ϕ - ContinuousMap.toLp 2 ν ℂ g) + (ContinuousMap.toLp 2 ν ℂ g - u_p)‖ := by
          congr 1; abel
      _ ≤ ‖u_ϕ - ContinuousMap.toLp 2 ν ℂ g‖ + ‖ContinuousMap.toLp 2 ν ℂ g - u_p‖ :=
          norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 hgp_lp
      _ = ε := add_halves ε
  refine ⟨F₀, c, ?_⟩
  have hint_norm : ∫ θ, ‖ϕ θ - ∑ w ∈ F₀, c w * torusChar w θ‖ ^ 2 ∂ν = ‖u_ϕ - u_p‖ ^ 2 := by
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := ν) (u_ϕ - u_p) (u_ϕ - u_p)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    change _ = (∫ θ, inner ℂ (((u_ϕ - u_p : Lp ℂ 2 ν) : _ → ℂ) θ)
      (((u_ϕ - u_p : Lp ℂ 2 ν) : _ → ℂ) θ) ∂ν).re
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u_ϕ u_p, hϕ_lp.coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν p_c] with θ hsub h1 h2
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hsub, Pi.sub_apply, h1, h2, hpc_eval θ,
      RCLike.inner_apply, Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hint_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) htot_norm 2

/-- Symmetrized real-coefficient trigonometric polynomial approximation in `L^2(ν)` for bounded
measurable Hermitian functions `ϕ(-θ) = conj(ϕ(θ))` under `ν.map (-·) = ν`. -/
private lemma dense_real_trig_poly_of_hermitianG
    {r : ℕ} (ν : Measure (Fin r → AddCircle (1 : ℝ))) [IsFiniteMeasure ν]
    (hsymm : IsSymmetricTorusMeasure ν)
    (ϕ : (Fin r → AddCircle (1 : ℝ)) → ℂ) (hϕ_m : Measurable ϕ)
    (B : ℝ) (hϕ_b : ∀ θ, ‖ϕ θ‖ ≤ B)
    (hϕ_herm : ∀ θ, ϕ (-θ) = starRingEnd ℂ (ϕ θ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (F₀ : Finset (Fin r → ℤ)) (a : (Fin r → ℤ) → ℝ),
      ∫ θ, ‖ϕ θ - ∑ w ∈ F₀, (a w : ℂ) * torusChar w θ‖ ^ 2 ∂ν ≤ ε ^ 2 := by
  obtain ⟨F₀, c, hc⟩ := dense_trig_poly_L2_torusG ν ϕ hϕ_m B hϕ_b ε hε
  let a : (Fin r → ℤ) → ℝ := fun w => (c w).re
  refine ⟨F₀, a, ?_⟩
  let P_c : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun θ => ∑ w ∈ F₀, c w * torusChar w θ
  have hre_sym : ∀ θ,
      (∑ w ∈ F₀, (a w : ℂ) * torusChar w θ) =
        (1 / 2 : ℂ) * (P_c θ + starRingEnd ℂ (P_c (-θ))) := by
    intro θ
    dsimp [P_c, a]
    rw [map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, torusChar_neg_argG, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hre_c : ((c w).re : ℂ) = (1 / 2 : ℂ) * (c w + starRingEnd ℂ (c w)) := by
      apply Complex.ext <;> simp <;> ring
    rw [hre_c]; ring
  have hϕ_sym : ∀ θ, ϕ θ = (1 / 2 : ℂ) * (ϕ θ + starRingEnd ℂ (ϕ (-θ))) := by
    intro θ
    rw [hϕ_herm θ, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hpt_le : ∀ θ,
      ‖ϕ θ - ∑ w ∈ F₀, (a w : ℂ) * torusChar w θ‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖ϕ θ - P_c θ‖ ^ 2 + (1 / 2 : ℝ) * ‖ϕ (-θ) - P_c (-θ)‖ ^ 2 := by
    intro θ
    have hdiff : ϕ θ - ∑ w ∈ F₀, (a w : ℂ) * torusChar w θ =
        (1 / 2 : ℂ) * ((ϕ θ - P_c θ) + starRingEnd ℂ (ϕ (-θ) - P_c (-θ))) := by
      conv_lhs => rw [hϕ_sym θ, hre_sym θ]
      rw [map_sub]; ring
    rw [hdiff, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    have htri : ‖(ϕ θ - P_c θ) + starRingEnd ℂ (ϕ (-θ) - P_c (-θ))‖ ≤
        ‖ϕ θ - P_c θ‖ + ‖ϕ (-θ) - P_c (-θ)‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [RCLike.norm_conj]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖ϕ θ - P_c θ‖ - ‖ϕ (-θ) - P_c (-θ)‖)]
  have hint_P : Integrable (fun θ => ‖ϕ θ - P_c θ‖ ^ 2) ν := by
    let B_P : ℝ := max B 0 + ∑ w ∈ F₀, ‖c w‖
    refine Integrable.of_bound
      (((hϕ_m.sub (Finset.measurable_sum F₀ fun w _ =>
        measurable_const.mul (continuous_torusCharG w).measurable)).norm).pow_const 2).aestronglyMeasurable
      (B_P ^ 2) (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖ϕ θ - P_c θ‖ ≤ B_P := by
      refine (norm_sub_le _ _).trans (add_le_add ((hϕ_b θ).trans (le_max_left B 0)) ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      rw [norm_mul, norm_torusCharG, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hint_neg : Integrable (fun θ => ‖ϕ (-θ) - P_c (-θ)‖ ^ 2) ν := by
    rw [← hsymm] at hint_P
    exact hint_P.comp_measurable continuous_neg.measurable
  have hneg_eq : ∫ θ, ‖ϕ (-θ) - P_c (-θ)‖ ^ 2 ∂ν = ∫ θ, ‖ϕ θ - P_c θ‖ ^ 2 ∂ν := by
    have hmap := integral_map continuous_neg.measurable.aemeasurable
      (f := fun θ => ‖ϕ θ - P_c θ‖ ^ 2)
      (by rw [hsymm]; exact hint_P.aestronglyMeasurable)
    rw [hsymm] at hmap
    exact hmap.symm
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hint_P.const_mul (1 / 2)).add (hint_neg.const_mul (1 / 2)))
    (Eventually.of_forall hpt_le)).trans ?_
  dsimp only [Pi.add_apply]
  rw [integral_add (hint_P.const_mul _) (hint_neg.const_mul _),
    integral_const_mul, integral_const_mul, hneg_eq]
  linarith

/-- Complex first-chaos linear combination `∑ u ∈ F₀, γ u * (H.X u ω : ℂ)`. -/
private def gaussComplexComb {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (F₀ : Finset (Fin r → ℤ)) (γ : (Fin r → ℤ) → ℂ) (ω : Ω) : ℂ :=
  ∑ u ∈ F₀, γ u * (H.X u ω : ℂ)

private lemma gaussComplexComb_inner_eq_spectralG
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (F₁ F₂ : Finset (Fin r → ℤ)) (γ₁ γ₂ : (Fin r → ℤ) → ℂ) :
    haveI : IsFiniteMeasure ν := H.finite_σ
    ∫ ω, gaussComplexComb H F₁ γ₁ ω * starRingEnd ℂ (gaussComplexComb H F₂ γ₂ ω) ∂μ =
      ∫ θ, (∑ u ∈ F₁, γ₁ u * torusChar u θ) *
        starRingEnd ℂ (∑ w ∈ F₂, γ₂ w * torusChar w θ) ∂ν := by
  haveI : IsFiniteMeasure ν := H.finite_σ
  unfold gaussComplexComb
  have hlhs_exp : ∀ ω,
      (∑ u ∈ F₁, γ₁ u * (H.X u ω : ℂ)) * starRingEnd ℂ (∑ w ∈ F₂, γ₂ w * (H.X w ω : ℂ)) =
        ∑ u ∈ F₁, ∑ w ∈ F₂, (γ₁ u * starRingEnd ℂ (γ₂ w)) * ((H.X u ω * H.X w ω : ℝ) : ℂ) := by
    intro ω
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hrhs_exp : ∀ θ,
      (∑ u ∈ F₁, γ₁ u * torusChar u θ) * starRingEnd ℂ (∑ w ∈ F₂, γ₂ w * torusChar w θ) =
        ∑ u ∈ F₁, ∑ w ∈ F₂, (γ₁ u * starRingEnd ℂ (γ₂ w)) * torusChar (u - w) θ := by
    intro θ
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, ← torusChar_negG, sub_eq_add_neg, torusChar_addG]
    ring
  simp_rw [hlhs_exp, hrhs_exp]
  have hint_uw : ∀ u w : Fin r → ℤ,
      Integrable (fun ω => ((H.X u ω * H.X w ω : ℝ) : ℂ)) μ := fun u w =>
    ((H.isGaussian.hasGaussianLaw_eval u).memLp_two.integrable_mul
      (H.isGaussian.hasGaussianLaw_eval w).memLp_two).ofReal
  have hint_char : ∀ u w : Fin r → ℤ,
      Integrable (torusChar (u - w)) ν := fun u w =>
    (continuous_torusCharG (u - w)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum F₁ fun u _ =>
      integrable_finsetSum F₂ fun w _ => (hint_uw u w).const_mul _,
    integral_finsetSum F₁ fun u _ =>
      integrable_finsetSum F₂ fun w _ => (hint_char u w).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum F₂ fun w _ => (hint_uw u w).const_mul _,
    integral_finsetSum F₂ fun w _ => (hint_char u w).const_mul _]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  rw [integral_complex_ofReal, H.cov_eq u w, ← torusFourier_eq_ofReal_reG H.symm (u - w)]
  rfl

private lemma gaussComplexComb_norm_sq_eqG
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (F₀ : Finset (Fin r → ℤ)) (γ : (Fin r → ℤ) → ℂ) :
    haveI : IsFiniteMeasure ν := H.finite_σ
    ∫ ω, ‖gaussComplexComb H F₀ γ ω‖ ^ 2 ∂μ =
      ∫ θ, ‖∑ u ∈ F₀, γ u * torusChar u θ‖ ^ 2 ∂ν := by
  haveI : IsFiniteMeasure ν := H.finite_σ
  have h := congr_arg Complex.re (gaussComplexComb_inner_eq_spectralG H F₀ F₀ γ γ)
  have hl : (∫ ω, gaussComplexComb H F₀ γ ω *
      starRingEnd ℂ (gaussComplexComb H F₀ γ ω) ∂μ).re =
      ∫ ω, ‖gaussComplexComb H F₀ γ ω‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, gaussComplexComb H F₀ γ ω *
        starRingEnd ℂ (gaussComplexComb H F₀ γ ω) = ((‖gaussComplexComb H F₀ γ ω‖ ^ 2 : ℝ) : ℂ) :=
      fun ω => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hr : (∫ θ, (∑ u ∈ F₀, γ u * torusChar u θ) *
      starRingEnd ℂ (∑ w ∈ F₀, γ w * torusChar w θ) ∂ν).re =
      ∫ θ, ‖∑ u ∈ F₀, γ u * torusChar u θ‖ ^ 2 ∂ν := by
    have hpt : ∀ θ, (∑ u ∈ F₀, γ u * torusChar u θ) *
        starRingEnd ℂ (∑ w ∈ F₀, γ w * torusChar w θ) =
        ((‖∑ u ∈ F₀, γ u * torusChar u θ‖ ^ 2 : ℝ) : ℂ) :=
      fun θ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hpt]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  linarith

private lemma gaussComplexComb_sub_norm_sq_eqG
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (F₁ F₂ : Finset (Fin r → ℤ)) (γ₁ γ₂ : (Fin r → ℤ) → ℂ) :
    haveI : IsFiniteMeasure ν := H.finite_σ
    ∫ ω, ‖gaussComplexComb H F₁ γ₁ ω - gaussComplexComb H F₂ γ₂ ω‖ ^ 2 ∂μ =
      ∫ θ, ‖(∑ u ∈ F₁, γ₁ u * torusChar u θ) - (∑ w ∈ F₂, γ₂ w * torusChar w θ)‖ ^ 2 ∂ν := by
  haveI : IsFiniteMeasure ν := H.finite_σ
  let F₁₂ : Finset (Fin r → ℤ) := F₁ ∪ F₂
  let δ_c : (Fin r → ℤ) → ℂ := fun u =>
    (if u ∈ F₁ then γ₁ u else 0) - (if u ∈ F₂ then γ₂ u else 0)
  have hcomb : ∀ ω, gaussComplexComb H F₁ γ₁ ω - gaussComplexComb H F₂ γ₂ ω =
      gaussComplexComb H F₁₂ δ_c ω := by
    intro ω
    dsimp [gaussComplexComb, δ_c]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp_rw [ite_zero_mul]
      exact (sum_ite_subsetG Finset.subset_union_left _).symm
    · simp_rw [ite_zero_mul]
      exact (sum_ite_subsetG Finset.subset_union_right _).symm
  have htrig : ∀ θ, (∑ u ∈ F₁, γ₁ u * torusChar u θ) - (∑ w ∈ F₂, γ₂ w * torusChar w θ) =
      ∑ u ∈ F₁₂, δ_c u * torusChar u θ := by
    intro θ
    dsimp [δ_c]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp_rw [ite_zero_mul]
      exact (sum_ite_subsetG Finset.subset_union_left _).symm
    · simp_rw [ite_zero_mul]
      exact (sum_ite_subsetG Finset.subset_union_right _).symm
  simp_rw [hcomb, htrig]
  exact gaussComplexComb_norm_sq_eqG H F₁₂ δ_c

/-- An `L^2`-limit of centered Gaussian processes on a probability space is a centered Gaussian
process. -/
private lemma isGaussianProcess_of_L2_limitG
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z_n : ℕ → ι → Ω → ℝ) (Z : ι → Ω → ℝ)
    (hGP : ∀ n, IsGaussianProcess (Z_n n) μ)
    (hZnm : ∀ n i, Measurable (Z_n n i))
    (hZn0 : ∀ n i, ∫ ω, Z_n n i ω ∂μ = 0)
    (hZm : ∀ i, Measurable (Z i))
    (hZ_mem : ∀ i, MemLp (Z i) 2 μ)
    (hL2 : ∀ i, Tendsto (fun n => ∫ ω, (Z_n n i ω - Z i ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    IsGaussianProcess Z μ ∧ (∀ i, ∫ ω, Z i ω ∂μ = 0) := by
  have hZ1_tend : ∀ i, Tendsto (fun n => ∫ ω, |Z_n n i ω - Z i ω| ∂μ) atTop (𝓝 0) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hL2 i) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun n hn => ?_⟩
    have hsq_lt : ∫ ω, (Z_n n i ω - Z i ω) ^ 2 ∂μ < ε ^ 2 := by
      have h := hN₀ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    have hdiff_int : Integrable (fun ω => (Z_n n i ω - Z i ω) ^ 2) μ :=
      (((hGP n).hasGaussianLaw_eval i).memLp_two.sub (hZ_mem i)).integrable_sq
    have hpt : ∀ ω, |Z_n n i ω - Z i ω| ≤
        ε / 2 + (Z_n n i ω - Z i ω) ^ 2 / (2 * ε) := fun ω => by
      have h1 : 0 ≤ (|Z_n n i ω - Z i ω| - ε) ^ 2 := sq_nonneg _
      rw [sub_sq, sq_abs] at h1
      have h2 : 2 * ε * |Z_n n i ω - Z i ω| ≤ ε ^ 2 + (Z_n n i ω - Z i ω) ^ 2 := by linarith
      have h3 : |Z_n n i ω - Z i ω| ≤ (ε ^ 2 + (Z_n n i ω - Z i ω) ^ 2) / (2 * ε) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * ε)).mpr h2
      refine h3.trans_eq ?_
      field_simp [hε.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    have hle := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      ((integrable_const (ε / 2)).add (hdiff_int.div_const (2 * ε)))
      (Eventually.of_forall hpt)
    dsimp only [Pi.add_apply] at hle
    rw [integral_add (integrable_const _) (hdiff_int.div_const _),
      integral_const, probReal_univ, one_smul, integral_div] at hle
    have hdiv_lt : (∫ ω, (Z_n n i ω - Z i ω) ^ 2 ∂μ) / (2 * ε) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)]
      linarith
    linarith
  have hZ0 : ∀ i, ∫ ω, Z i ω ∂μ = 0 := by
    intro i
    have ht : Tendsto (fun n => ∫ ω, Z_n n i ω ∂μ) atTop (𝓝 (∫ ω, Z i ω ∂μ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hZ1_tend i)
      have hint1 : Integrable (Z_n n i) μ := ((hGP n).hasGaussianLaw_eval i).integrable
      have hint2 : Integrable (Z i) μ :=
        (hZ_mem i).mono_exponent one_le_two |> memLp_one_iff_integrable.mp
      rw [← integral_sub hint1 hint2, Real.norm_eq_abs]
      exact abs_integral_le_integral_abs
    have hc : Tendsto (fun n => ∫ ω, Z_n n i ω ∂μ) atTop (𝓝 0) := by
      simp_rw [hZn0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hc
  refine ⟨⟨fun I => ?_⟩, hZ0⟩
  have hIZ_m : Measurable (fun ω => I.restrict (Z · ω)) :=
    measurable_pi_iff.mpr fun i => hZm i.1
  rw [hasGaussianLaw_iff_charFunDual_map_eq hIZ_m.aemeasurable]
  intro L
  let ξ_n : ℕ → Ω → ℝ := fun n ω => L (I.restrict (Z_n n · ω))
  let ξ : Ω → ℝ := fun ω => L (I.restrict (Z · ω))
  have hL_decomp : ∀ x : I → ℝ, L x = ∑ i : I, x i * L (Pi.single i 1) := by
    intro x
    have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hξn_m : ∀ n, Measurable (ξ_n n) := fun n =>
    L.continuous.measurable.comp (measurable_pi_iff.mpr fun i => hZnm n i.1)
  have hξ_m : Measurable ξ := L.continuous.measurable.comp hIZ_m
  have hξn_lp : ∀ n, MemLp (ξ_n n) 2 μ := by
    intro n
    have hfn : ξ_n n = fun ω => ∑ i : I, L (Pi.single i 1) * Z_n n i.1 ω := by
      ext ω; dsimp [ξ_n]; rw [hL_decomp]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hfn]
    exact memLp_finsetSum Finset.univ fun i _ =>
      (((hGP n).hasGaussianLaw_eval i.1).memLp_two).const_mul _
  have hξ_lp : MemLp ξ 2 μ := by
    have hfn : ξ = fun ω => ∑ i : I, L (Pi.single i 1) * Z i.1 ω := by
      ext ω; dsimp [ξ]; rw [hL_decomp]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hfn]
    exact memLp_finsetSum Finset.univ fun i _ => (hZ_mem i.1).const_mul _
  have hξn_0 : ∀ n, ∫ ω, ξ_n n ω ∂μ = 0 := by
    intro n
    have hfn : ξ_n n = fun ω => ∑ i : I, L (Pi.single i 1) * Z_n n i.1 ω := by
      ext ω; dsimp [ξ_n]; rw [hL_decomp]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hfn, integral_finsetSum Finset.univ fun i _ =>
      (((hGP n).hasGaussianLaw_eval i.1).integrable).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hZn0 n i.1, mul_zero]
  have hξ_0 : ∫ ω, ξ ω ∂μ = 0 := by
    have hfn : ξ = fun ω => ∑ i : I, L (Pi.single i 1) * Z i.1 ω := by
      ext ω; dsimp [ξ]; rw [hL_decomp]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hfn, integral_finsetSum Finset.univ fun i _ =>
      ((hZ_mem i.1).mono_exponent one_le_two |> memLp_one_iff_integrable.mp).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hZ0 i.1, mul_zero]
  have hξ_L2 : Tendsto (fun n => ∫ ω, (ξ_n n ω - ξ ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpt_sq : ∀ n ω, (ξ_n n ω - ξ ω) ^ 2 ≤
        (Fintype.card I : ℝ) * ∑ i : I, (L (Pi.single i 1)) ^ 2 * (Z_n n i.1 ω - Z i.1 ω) ^ 2 := by
      intro n ω
      have hdiff : ξ_n n ω - ξ ω = ∑ i : I, L (Pi.single i 1) * (Z_n n i.1 ω - Z i.1 ω) := by
        dsimp [ξ_n, ξ]; rw [hL_decomp, hL_decomp, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [Finset.restrict]; ring
      rw [hdiff]
      have hcs := norm_finset_sum_sq_leG (Finset.univ : Finset I)
        (fun i => ((L (Pi.single i 1) * (Z_n n i.1 ω - Z i.1 ω) : ℝ) : ℂ))
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.card_univ] at hcs
      refine hcs.trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by
        have hs : Tendsto (fun n => (Fintype.card I : ℝ) *
            ∑ i : I, (L (Pi.single i 1)) ^ 2 * ∫ ω, (Z_n n i.1 ω - Z i.1 ω) ^ 2 ∂μ)
            atTop (𝓝 0) := by
          simpa using (tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
            (hL2 i.1).const_mul ((L (Pi.single i 1)) ^ 2)).const_mul (Fintype.card I : ℝ)
        exact hs)
    have hint_i : ∀ i : I, Integrable (fun ω => (Z_n n i.1 ω - Z i.1 ω) ^ 2) μ := fun i =>
      (((hGP n).hasGaussianLaw_eval i.1).memLp_two.sub (hZ_mem i.1)).integrable_sq
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((integrable_finsetSum Finset.univ fun i _ => (hint_i i).const_mul _).const_mul _)
      (Eventually.of_forall (hpt_sq n))).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (hint_i i).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hξ_L1 : Tendsto (fun n => ∫ ω, |ξ_n n ω - ξ ω| ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_)
      (by
        simpa using tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
          (hZ1_tend i.1).const_mul |L (Pi.single i 1)|)
    have hpt1 : ∀ ω, |ξ_n n ω - ξ ω| ≤ ∑ i : I, |L (Pi.single i 1)| * |Z_n n i.1 ω - Z i.1 ω| := by
      intro ω
      have hdiff : ξ_n n ω - ξ ω = ∑ i : I, L (Pi.single i 1) * (Z_n n i.1 ω - Z i.1 ω) := by
        dsimp [ξ_n, ξ]; rw [hL_decomp, hL_decomp, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [Finset.restrict]; ring
      rw [hdiff]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul])
    have hint_i1 : ∀ i : I, Integrable (fun ω => |Z_n n i.1 ω - Z i.1 ω|) μ := fun i =>
      ((((hGP n).hasGaussianLaw_eval i.1).integrable).sub
        ((hZ_mem i.1).mono_exponent one_le_two |> memLp_one_iff_integrable.mp)).abs
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_finsetSum Finset.univ fun i _ => (hint_i1 i).const_mul _)
      (Eventually.of_forall hpt1)).trans_eq ?_
    rw [integral_finsetSum Finset.univ fun i _ => (hint_i1 i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  -- Convergence of variances `Var[ξ_n; μ] → Var[ξ; μ]`
  have hvar_tend : Tendsto (fun n => Var[ξ_n n; μ]) atTop (𝓝 (Var[ξ; μ])) := by
    have hvar_n : ∀ n, Var[ξ_n n; μ] = ‖(hξn_lp n).toLp (ξ_n n)‖ ^ 2 := by
      intro n
      rw [variance_eq_integral (hξn_m n).aemeasurable, hξn_0 n]
      simp_rw [sub_zero]
      have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ)
        ((hξn_lp n).toLp (ξ_n n)) ((hξn_lp n).toLp (ξ_n n))
      rw [real_inner_self_eq_norm_sq] at hinner
      rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [(hξn_lp n).coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial]; ring
    have hvar_lim : Var[ξ; μ] = ‖hξ_lp.toLp ξ‖ ^ 2 := by
      rw [variance_eq_integral hξ_m.aemeasurable, hξ_0]
      simp_rw [sub_zero]
      have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ)
        (hξ_lp.toLp ξ) (hξ_lp.toLp ξ)
      rw [real_inner_self_eq_norm_sq] at hinner
      rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [hξ_lp.coeFn_toLp] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial]; ring
    simp_rw [hvar_n, hvar_lim]
    have hlp_tend : Tendsto (fun n => (hξn_lp n).toLp (ξ_n n)) atTop (𝓝 (hξ_lp.toLp ξ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_eq : ∀ n, ‖(hξn_lp n).toLp (ξ_n n) - hξ_lp.toLp ξ‖ ^ 2 =
          ∫ ω, (ξ_n n ω - ξ ω) ^ 2 ∂μ := by
        intro n
        have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ)
          ((hξn_lp n).toLp (ξ_n n) - hξ_lp.toLp ξ) ((hξn_lp n).toLp (ξ_n n) - hξ_lp.toLp ξ)
        rw [real_inner_self_eq_norm_sq] at hinner
        rw [hinner]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hξn_lp n).toLp (ξ_n n)) (hξ_lp.toLp ξ),
          (hξn_lp n).coeFn_toLp, hξ_lp.coeFn_toLp] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hξ_L2
      rw [Real.sqrt_zero] at hsqrt
      refine hsqrt.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [← hsq_eq n, Real.sqrt_sq (norm_nonneg _)]
    exact ((continuous_norm.tendsto _).comp hlp_tend).pow 2
  -- Convergence of `charFunDual`
  have hcf_n : ∀ n, charFunDual (μ.map (fun ω => I.restrict (Z_n n · ω))) L =
      Complex.exp (((∫ ω, ξ_n n ω ∂μ : ℝ) : ℂ) * Complex.I - (Var[ξ_n n; μ] : ℂ) / 2) := by
    intro n
    exact ((hasGaussianLaw_iff_charFunDual_map_eq
      (measurable_pi_iff.mpr fun i => hZnm n i.1).aemeasurable).mp
      ((hGP n).hasGaussianLaw I)) L
  have hcf_tend_lhs : Tendsto (fun n => charFunDual (μ.map (fun ω => I.restrict (Z_n n · ω))) L)
      atTop (𝓝 (charFunDual (μ.map (fun ω => I.restrict (Z · ω))) L)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hξ_L1
    have h1 : charFunDual (μ.map (fun ω => I.restrict (Z_n n · ω))) L =
        ∫ ω, Complex.exp ((ξ_n n ω : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply]
      exact integral_map (measurable_pi_iff.mpr fun (i : I) => hZnm n i.1).aemeasurable
        (f := fun v : I → ℝ => Complex.exp ((L v : ℂ) * Complex.I))
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    have h2 : charFunDual (μ.map (fun ω => I.restrict (Z · ω))) L =
        ∫ ω, Complex.exp ((ξ ω : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply]
      exact integral_map hIZ_m.aemeasurable
        (f := fun v : I → ℝ => Complex.exp ((L v : ℂ) * Complex.I))
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).aestronglyMeasurable
    rw [h1, h2, ← integral_sub
      (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I]))
      (Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I]))]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((((hξn_lp n).mono_exponent one_le_two |> memLp_one_iff_integrable.mp).sub
          (hξ_lp.mono_exponent one_le_two |> memLp_one_iff_integrable.mp)).abs)
        (Eventually.of_forall fun ω => ?_))
    dsimp only
    have hlip : ‖Complex.exp ((ξ_n n ω : ℂ) * Complex.I) -
        Complex.exp ((ξ ω : ℂ) * Complex.I)‖ ≤ |ξ_n n ω - ξ ω| := by
      have hfac : Complex.exp ((ξ_n n ω : ℂ) * Complex.I) -
          Complex.exp ((ξ ω : ℂ) * Complex.I) =
          Complex.exp ((ξ ω : ℂ) * Complex.I) *
            (Complex.exp (((ξ_n n ω - ξ ω : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa [mul_comm, Real.norm_eq_abs] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := ξ_n n ω - ξ ω)
    exact hlip
  have hcf_tend_rhs : Tendsto (fun n =>
      Complex.exp (((∫ ω, ξ_n n ω ∂μ : ℝ) : ℂ) * Complex.I - (Var[ξ_n n; μ] : ℂ) / 2))
      atTop (𝓝 (Complex.exp (((∫ ω, ξ ω ∂μ : ℝ) : ℂ) * Complex.I - (Var[ξ; μ] : ℂ) / 2))) := by
    simp_rw [hξn_0, hξ_0]
    refine (Complex.continuous_exp.tendsto _).comp ?_
    exact tendsto_const_nhds.sub
      (((Complex.continuous_ofReal.tendsto _).comp hvar_tend).div_const 2)
  simp_rw [hcf_n] at hcf_tend_lhs
  exact tendsto_nhds_unique hcf_tend_lhs hcf_tend_rhs

/-- Real first-chaos `L^2`-limit constructor for a bounded measurable Hermitian spectral profile. -/
private lemma exists_first_chaos_realG
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (ϕ : (Fin r → AddCircle (1 : ℝ)) → ℂ) (hϕ_m : Measurable ϕ)
    (B : ℝ) (hϕ_b : ∀ θ, ‖ϕ θ‖ ≤ B)
    (hϕ_herm : ∀ θ, ϕ (-θ) = starRingEnd ℂ (ϕ θ)) :
    haveI : IsFiniteMeasure ν := H.finite_σ
    ∃ (ξ : Ω → ℝ) (F_n : ℕ → Finset (Fin r → ℤ)) (a_n : ℕ → (Fin r → ℤ) → ℝ),
      Measurable ξ ∧ MemLp ξ 2 μ ∧
      (∀ n, ∫ θ, ‖ϕ θ - ∑ u ∈ F_n n, (a_n n u : ℂ) * torusChar u θ‖ ^ 2 ∂ν ≤
        ((1 / 2 : ℝ) ^ n) ^ 2) ∧
      Tendsto (fun n => ∫ ω, (gaussLinComb H (F_n n) (a_n n) ω - ξ ω) ^ 2 ∂μ) atTop (𝓝 0) := by
  haveI : IsFiniteMeasure ν := H.finite_σ
  choose F_n a_n ha_n using fun n : ℕ =>
    dense_real_trig_poly_of_hermitianG ν H.symm ϕ hϕ_m B hϕ_b hϕ_herm
      ((1 / 2 : ℝ) ^ n) (by positivity)
  let W_n : ℕ → Ω → ℝ := fun n => gaussLinComb H (F_n n) (a_n n)
  have hWn_lp : ∀ n, MemLp (W_n n) 2 μ := fun n =>
    (hasGaussianLaw_gaussLinComb H (F_n n) (a_n n)).memLp_two
  let u_n : ℕ → Lp ℝ 2 μ := fun n => (hWn_lp n).toLp (W_n n)
  have hdist_sq : ∀ m n : ℕ,
      ‖u_n m - u_n n‖ ^ 2 ≤
        2 * ((1 / 2 : ℝ) ^ m) ^ 2 + 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by
    intro m n
    have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ) (u_n m - u_n n) (u_n m - u_n n)
    rw [real_inner_self_eq_norm_sq] at hinner
    have hint_eq : ‖u_n m - u_n n‖ ^ 2 = ∫ ω, (W_n m ω - W_n n ω) ^ 2 ∂μ := by
      rw [hinner]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_n m) (u_n n), (hWn_lp m).coeFn_toLp,
        (hWn_lp n).coeFn_toLp] with ω hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring
    have hreal_c : ∀ ω, (W_n m ω - W_n n ω) ^ 2 =
        ‖gaussComplexComb H (F_n m) (fun u => (a_n m u : ℂ)) ω -
          gaussComplexComb H (F_n n) (fun u => (a_n n u : ℂ)) ω‖ ^ 2 := by
      intro ω
      have hc1 : gaussComplexComb H (F_n m) (fun u => (a_n m u : ℂ)) ω = (W_n m ω : ℂ) := by
        simp [gaussComplexComb, W_n, gaussLinComb]
      have hc2 : gaussComplexComb H (F_n n) (fun u => (a_n n u : ℂ)) ω = (W_n n ω : ℂ) := by
        simp [gaussComplexComb, W_n, gaussLinComb]
      rw [hc1, hc2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hint_eq]
    simp_rw [hreal_c]
    rw [gaussComplexComb_sub_norm_sq_eqG]
    let Pm : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun θ =>
      ∑ u ∈ F_n m, (a_n m u : ℂ) * torusChar u θ
    let Pn : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun θ =>
      ∑ u ∈ F_n n, (a_n n u : ℂ) * torusChar u θ
    have hpt : ∀ θ, ‖Pm θ - Pn θ‖ ^ 2 ≤ 2 * ‖ϕ θ - Pm θ‖ ^ 2 + 2 * ‖ϕ θ - Pn θ‖ ^ 2 := by
      intro θ
      have h1 : ‖Pm θ - Pn θ‖ ≤ ‖ϕ θ - Pm θ‖ + ‖ϕ θ - Pn θ‖ := by
        calc ‖Pm θ - Pn θ‖ = ‖(Pm θ - ϕ θ) + (ϕ θ - Pn θ)‖ := by congr 1; abel
          _ ≤ ‖Pm θ - ϕ θ‖ + ‖ϕ θ - Pn θ‖ := norm_add_le _ _
          _ = ‖ϕ θ - Pm θ‖ + ‖ϕ θ - Pn θ‖ := by rw [norm_sub_rev]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖ϕ θ - Pm θ‖ - ‖ϕ θ - Pn θ‖)]
    have hint_k : ∀ k, Integrable (fun θ => ‖ϕ θ - ∑ u ∈ F_n k, (a_n k u : ℂ) * torusChar u θ‖ ^ 2) ν := by
      intro k
      let Bk := max B 0 + ∑ u ∈ F_n k, |a_n k u|
      refine Integrable.of_bound
        (((hϕ_m.sub (Finset.measurable_sum (F_n k) fun u _ =>
          measurable_const.mul (continuous_torusCharG u).measurable)).norm).pow_const 2).aestronglyMeasurable
        (Bk ^ 2) (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖ϕ θ - ∑ u ∈ F_n k, (a_n k u : ℂ) * torusChar u θ‖ ≤ Bk := by
        refine (norm_sub_le _ _).trans (add_le_add ((hϕ_b θ).trans (le_max_left B 0)) ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul, norm_torusCharG, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((hint_k m).const_mul 2).add ((hint_k n).const_mul 2))
      (Eventually.of_forall hpt)).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add ((hint_k m).const_mul 2) ((hint_k n).const_mul 2),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha_n m) zero_le_two)
      (mul_le_mul_of_nonneg_left (ha_n n) zero_le_two)
  have hcauchy : CauchySeq u_n := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun N : ℕ => 4 * ((1 / 2 : ℝ) ^ N) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2
      simpa using h1.const_mul 4
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hn_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hN0_lt : 4 * ((1 / 2 : ℝ) ^ N₀) ^ 2 < ε ^ 2 := by
      have h := hN₀ N₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hsq_lt : ‖u_n m - u_n n‖ ^ 2 < ε ^ 2 := by
      have hm2 := pow_le_pow_left₀ (by positivity) hm_le 2
      have hn2 := pow_le_pow_left₀ (by positivity) hn_le 2
      linarith [hdist_sq m n]
    nlinarith [norm_nonneg (u_n m - u_n n)]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_aem : AEStronglyMeasurable (u_lim : Ω → ℝ) μ := Lp.aestronglyMeasurable u_lim
  let ξ : Ω → ℝ := hu_aem.mk (u_lim : Ω → ℝ)
  have hξ_m : Measurable ξ := hu_aem.stronglyMeasurable_mk.measurable
  have hξ_ae : (u_lim : Ω → ℝ) =ᵐ[μ] ξ := hu_aem.ae_eq_mk
  have hξ_lp : MemLp ξ 2 μ := (Lp.memLp u_lim).ae_eq hξ_ae
  refine ⟨ξ, F_n, a_n, hξ_m, hξ_lp, ha_n, ?_⟩
  have hnorm_sq_tend : Tendsto (fun n => ‖u_n n - u_lim‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).pow 2)
  refine hnorm_sq_tend.congr fun n => ?_
  have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ) (u_n n - u_lim) (u_n n - u_lim)
  rw [real_inner_self_eq_norm_sq] at hinner
  rw [hinner]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u_n n) u_lim, (hWn_lp n).coeFn_toLp, hξ_ae]
    with ω hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring

/-- Complex first-chaos `L^2`-limit constructor for ANY bounded measurable spectral profile `ψ`. -/
private lemma exists_first_chaos_complexG
    {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (Fin r → AddCircle (1 : ℝ))}
    (H : StationaryGaussianAction r Ω μ ν)
    (ψ : (Fin r → AddCircle (1 : ℝ)) → ℂ) (hψ_m : Measurable ψ)
    (B : ℝ) (hψ_b : ∀ θ, ‖ψ θ‖ ≤ B) :
    haveI : IsFiniteMeasure ν := H.finite_σ
    ∃ (Z : Ω → ℂ) (F_n : ℕ → Finset (Fin r → ℤ)) (γ_n : ℕ → (Fin r → ℤ) → ℂ),
      Measurable Z ∧ MemLp Z 2 μ ∧
      (∀ n, ∫ θ, ‖ψ θ - ∑ u ∈ F_n n, γ_n n u * torusChar u θ‖ ^ 2 ∂ν ≤
        ((1 / 2 : ℝ) ^ n) ^ 2) ∧
      Tendsto (fun n => ∫ ω, ‖gaussComplexComb H (F_n n) (γ_n n) ω - Z ω‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
  haveI : IsFiniteMeasure ν := H.finite_σ
  choose F_n γ_n hγ_n using fun n : ℕ =>
    dense_trig_poly_L2_torusG ν ψ hψ_m B hψ_b ((1 / 2 : ℝ) ^ n) (by positivity)
  let W_n : ℕ → Ω → ℂ := fun n => gaussComplexComb H (F_n n) (γ_n n)
  have hWn_lp : ∀ n, MemLp (W_n n) 2 μ := fun n =>
    memLp_finsetSum (F_n n) fun u _ =>
      (((H.isGaussian.hasGaussianLaw_eval u).memLp_two).ofReal).const_mul (γ_n n u)
  let u_n : ℕ → Lp ℂ 2 μ := fun n => (hWn_lp n).toLp (W_n n)
  have hdist_sq : ∀ m n : ℕ,
      ‖u_n m - u_n n‖ ^ 2 ≤
        2 * ((1 / 2 : ℝ) ^ m) ^ 2 + 2 * ((1 / 2 : ℝ) ^ n) ^ 2 := by
    intro m n
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ) (u_n m - u_n n) (u_n m - u_n n)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    have hint_eq : ‖u_n m - u_n n‖ ^ 2 = ∫ ω, ‖W_n m ω - W_n n ω‖ ^ 2 ∂μ := by
      rw [hre]
      change (∫ ω, inner ℂ (((u_n m - u_n n : Lp ℂ 2 μ) : Ω → ℂ) ω)
        (((u_n m - u_n n : Lp ℂ 2 μ) : Ω → ℂ) ω) ∂μ).re = _
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_n m) (u_n n), (hWn_lp m).coeFn_toLp,
        (hWn_lp n).coeFn_toLp] with ω hsub h1 h2
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hint_eq]
    dsimp only [W_n]
    rw [gaussComplexComb_sub_norm_sq_eqG]
    let Pm : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun θ =>
      ∑ u ∈ F_n m, γ_n m u * torusChar u θ
    let Pn : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun θ =>
      ∑ u ∈ F_n n, γ_n n u * torusChar u θ
    have hpt : ∀ θ, ‖Pm θ - Pn θ‖ ^ 2 ≤ 2 * ‖ψ θ - Pm θ‖ ^ 2 + 2 * ‖ψ θ - Pn θ‖ ^ 2 := by
      intro θ
      have h1 : ‖Pm θ - Pn θ‖ ≤ ‖ψ θ - Pm θ‖ + ‖ψ θ - Pn θ‖ := by
        calc ‖Pm θ - Pn θ‖ = ‖(Pm θ - ψ θ) + (ψ θ - Pn θ)‖ := by congr 1; abel
          _ ≤ ‖Pm θ - ψ θ‖ + ‖ψ θ - Pn θ‖ := norm_add_le _ _
          _ = ‖ψ θ - Pm θ‖ + ‖ψ θ - Pn θ‖ := by rw [norm_sub_rev]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖ψ θ - Pm θ‖ - ‖ψ θ - Pn θ‖)]
    have hint_k : ∀ k, Integrable (fun θ => ‖ψ θ - ∑ u ∈ F_n k, γ_n k u * torusChar u θ‖ ^ 2) ν := by
      intro k
      let Bk := max B 0 + ∑ u ∈ F_n k, ‖γ_n k u‖
      refine Integrable.of_bound
        (((hψ_m.sub (Finset.measurable_sum (F_n k) fun u _ =>
          measurable_const.mul (continuous_torusCharG u).measurable)).norm).pow_const 2).aestronglyMeasurable
        (Bk ^ 2) (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖ψ θ - ∑ u ∈ F_n k, γ_n k u * torusChar u θ‖ ≤ Bk := by
        refine (norm_sub_le _ _).trans (add_le_add ((hψ_b θ).trans (le_max_left B 0)) ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        rw [norm_mul, norm_torusCharG, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (((hint_k m).const_mul 2).add ((hint_k n).const_mul 2))
      (Eventually.of_forall hpt)).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add ((hint_k m).const_mul 2) ((hint_k n).const_mul 2),
      integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hγ_n m) zero_le_two)
      (mul_le_mul_of_nonneg_left (hγ_n n) zero_le_two)
  have hcauchy : CauchySeq u_n := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun N : ℕ => 4 * ((1 / 2 : ℝ) ^ N) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ N) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2
      simpa using h1.const_mul 4
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hn_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have hN0_lt : 4 * ((1 / 2 : ℝ) ^ N₀) ^ 2 < ε ^ 2 := by
      have h := hN₀ N₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hsq_lt : ‖u_n m - u_n n‖ ^ 2 < ε ^ 2 := by
      have hm2 := pow_le_pow_left₀ (by positivity) hm_le 2
      have hn2 := pow_le_pow_left₀ (by positivity) hn_le 2
      linarith [hdist_sq m n]
    nlinarith [norm_nonneg (u_n m - u_n n)]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_aem : AEStronglyMeasurable (u_lim : Ω → ℂ) μ := Lp.aestronglyMeasurable u_lim
  let Z : Ω → ℂ := hu_aem.mk (u_lim : Ω → ℂ)
  have hZ_m : Measurable Z := hu_aem.stronglyMeasurable_mk.measurable
  have hZ_ae : (u_lim : Ω → ℂ) =ᵐ[μ] Z := hu_aem.ae_eq_mk
  have hZ_lp : MemLp Z 2 μ := (Lp.memLp u_lim).ae_eq hZ_ae
  refine ⟨Z, F_n, γ_n, hZ_m, hZ_lp, hγ_n, ?_⟩
  have hnorm_sq_tend : Tendsto (fun n => ‖u_n n - u_lim‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hu_lim).pow 2)
  refine hnorm_sq_tend.congr fun n => ?_
  have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ) (u_n n - u_lim) (u_n n - u_lim)
  have hre := congr_arg RCLike.re hinner
  rw [inner_self_eq_norm_sq] at hre
  rw [hre]
  change (∫ ω, inner ℂ (((u_n n - u_lim : Lp ℂ 2 μ) : Ω → ℂ) ω)
    (((u_n n - u_lim : Lp ℂ 2 μ) : Ω → ℂ) ω) ∂μ).re = _
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u_n n) u_lim, (hWn_lp n).coeFn_toLp, hZ_ae]
    with ω hsub h1 h2
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [hsub, Pi.sub_apply, h1, h2, RCLike.inner_apply, Complex.mul_conj]
  simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rfl

/-- Inner product continuity helper: if `∫ (A_n - A)^2 → 0` and `∫ (B_n - B)^2 → 0` in `L^2(μ)`,
then `∫ A_n * B_n → ∫ A * B`. -/
private lemma tendsto_integral_mul_of_L2_tendsto_realG
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A_n B_n : ℕ → Ω → ℝ} {A B : Ω → ℝ}
    (hAn : ∀ n, MemLp (A_n n) 2 μ) (hBn : ∀ n, MemLp (B_n n) 2 μ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hA_tend : Tendsto (fun n => ∫ ω, (A_n n ω - A ω) ^ 2 ∂μ) atTop (𝓝 0))
    (hB_tend : Tendsto (fun n => ∫ ω, (B_n n ω - B ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, A_n n ω * B_n n ω ∂μ) atTop (𝓝 (∫ ω, A ω * B ω ∂μ)) := by
  let uA_n : ℕ → Lp ℝ 2 μ := fun n => (hAn n).toLp (A_n n)
  let uB_n : ℕ → Lp ℝ 2 μ := fun n => (hBn n).toLp (B_n n)
  let uA : Lp ℝ 2 μ := hA.toLp A
  let uB : Lp ℝ 2 μ := hB.toLp B
  have huA_tend : Tendsto uA_n atTop (𝓝 uA) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hA_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ) (uA_n n - uA) (uA_n n - uA)
    rw [real_inner_self_eq_norm_sq] at hinner
    have heq : ‖uA_n n - uA‖ ^ 2 = ∫ ω, (A_n n ω - A ω) ^ 2 ∂μ := by
      rw [hinner]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uA_n n) uA, (hAn n).coeFn_toLp, hA.coeFn_toLp]
        with ω hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  have huB_tend : Tendsto uB_n atTop (𝓝 uB) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hB_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hinner := L2.inner_def (𝕜 := ℝ) (E := ℝ) (μ := μ) (uB_n n - uB) (uB_n n - uB)
    rw [real_inner_self_eq_norm_sq] at hinner
    have heq : ‖uB_n n - uB‖ ^ 2 = ∫ ω, (B_n n ω - B ω) ^ 2 ∂μ := by
      rw [hinner]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uB_n n) uB, (hBn n).coeFn_toLp, hB.coeFn_toLp]
        with ω hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, RCLike.inner_apply, conj_trivial]; ring
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  have hinner_tend : Tendsto (fun n => inner ℝ (uA_n n) (uB_n n)) atTop (𝓝 (inner ℝ uA uB)) :=
    Filter.Tendsto.inner huA_tend huB_tend
  have hlim_eq : inner ℝ uA uB = ∫ ω, A ω * B ω ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hlim_eq] at hinner_tend
  refine hinner_tend.congr fun n => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hAn n).coeFn_toLp, (hBn n).coeFn_toLp] with ω h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma tendsto_integral_mul_conj_of_L2_tendsto_complexG
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {P_n Q_n : ℕ → α → ℂ} {P Q : α → ℂ}
    (hPn : ∀ n, MemLp (P_n n) 2 ν) (hQn : ∀ n, MemLp (Q_n n) 2 ν)
    (hP : MemLp P 2 ν) (hQ : MemLp Q 2 ν)
    (hP_tend : Tendsto (fun n => ∫ θ, ‖P_n n θ - P θ‖ ^ 2 ∂ν) atTop (𝓝 0))
    (hQ_tend : Tendsto (fun n => ∫ θ, ‖Q_n n θ - Q θ‖ ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ, P_n n θ * starRingEnd ℂ (Q_n n θ) ∂ν)
      atTop (𝓝 (∫ θ, P θ * starRingEnd ℂ (Q θ) ∂ν)) := by
  let uP_n : ℕ → Lp ℂ 2 ν := fun n => (hPn n).toLp (P_n n)
  let uQ_n : ℕ → Lp ℂ 2 ν := fun n => (hQn n).toLp (Q_n n)
  let uP : Lp ℂ 2 ν := hP.toLp P
  let uQ : Lp ℂ 2 ν := hQ.toLp Q
  have huP_tend : Tendsto uP_n atTop (𝓝 uP) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hP_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := ν) (uP_n n - uP) (uP_n n - uP)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    have heq : ‖uP_n n - uP‖ ^ 2 = ∫ θ, ‖P_n n θ - P θ‖ ^ 2 ∂ν := by
      rw [hre]
      change (∫ θ, inner ℂ (((uP_n n - uP : Lp ℂ 2 ν) : α → ℂ) θ)
        (((uP_n n - uP : Lp ℂ 2 ν) : α → ℂ) θ) ∂ν).re = _
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uP_n n) uP, (hPn n).coeFn_toLp, hP.coeFn_toLp]
        with θ hs h1 h2
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [hs, Pi.sub_apply, h1, h2, RCLike.inner_apply, Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  have huQ_tend : Tendsto uQ_n atTop (𝓝 uQ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hQ_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := ν) (uQ_n n - uQ) (uQ_n n - uQ)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    have heq : ‖uQ_n n - uQ‖ ^ 2 = ∫ θ, ‖Q_n n θ - Q θ‖ ^ 2 ∂ν := by
      rw [hre]
      change (∫ θ, inner ℂ (((uQ_n n - uQ : Lp ℂ 2 ν) : α → ℂ) θ)
        (((uQ_n n - uQ : Lp ℂ 2 ν) : α → ℂ) θ) ∂ν).re = _
      rw [← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uQ_n n) uQ, (hQn n).coeFn_toLp, hQ.coeFn_toLp]
        with θ hs h1 h2
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [hs, Pi.sub_apply, h1, h2, RCLike.inner_apply, Complex.mul_conj]
      simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  have hinner_tend : Tendsto (fun n => inner ℂ (uQ_n n) (uP_n n)) atTop (𝓝 (inner ℂ uQ uP)) :=
    Filter.Tendsto.inner huQ_tend huP_tend
  have hlim_eq : inner ℂ uQ uP = ∫ θ, P θ * starRingEnd ℂ (Q θ) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hP.coeFn_toLp, hQ.coeFn_toLp] with θ h1 h2
    rw [h1, h2, RCLike.inner_apply]
  rw [hlim_eq] at hinner_tend
  refine hinner_tend.congr fun n => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hPn n).coeFn_toLp, (hQn n).coeFn_toLp] with θ h1 h2
  rw [h1, h2, RCLike.inner_apply]

/-- Canonical shift action on `(Fin r → ℤ) → ℝ` with pushforward probability measure from an
equivariant centered stationary Gaussian process on `(Xσ, μσ, G.T)`. -/
private def canonicalGaussianShiftActionG
    {r : ℕ} {Xσ : Type*} [MeasurableSpace Xσ] {μσ : Measure Xσ} [IsProbabilityMeasure μσ]
    (Tσ : ZrAction r Xσ μσ)
    (Y : (Fin r → ℤ) → Xσ → ℝ) (hYm : ∀ u, Measurable (Y u))
    (hY_stat : ∀ v u x, Y u (Tσ.act v x) = Y (u + v) x)
    (hY_GP : IsGaussianProcess Y μσ)
    (hY_0 : ∀ u, ∫ x, Y u x ∂μσ = 0)
    {ν : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure ν]
    (hν_symm : IsSymmetricTorusMeasure ν)
    (hY_cov : ∀ u w, ∫ x, Y u x * Y w x ∂μσ = (torusFourier ν (u - w)).re) :
    StationaryGaussianAction r ((Fin r → ℤ) → ℝ) (μσ.map (fun x u => Y u x)) ν := by
  let π_Y : Xσ → ((Fin r → ℤ) → ℝ) := fun x u => Y u x
  let μY : Measure ((Fin r → ℤ) → ℝ) := μσ.map π_Y
  have hπ_m : Measurable π_Y := measurable_pi_iff.mpr hYm
  let actY : (Fin r → ℤ) → ((Fin r → ℤ) → ℝ) → ((Fin r → ℤ) → ℝ) :=
    fun v ω u => ω (u + v)
  have hact_m : ∀ v, Measurable (actY v) := fun v =>
    measurable_pi_iff.mpr fun u => measurable_pi_apply (u + v)
  have hπ_eq : ∀ v x, actY v (π_Y x) = π_Y (Tσ.act v x) := by
    intro v x; ext u; dsimp [actY, π_Y]; exact (hY_stat v u x).symm
  let TY : ZrAction r ((Fin r → ℤ) → ℝ) μY :=
    { act := actY
      act_zero := fun ω => by ext u; simp [actY]
      act_add := fun v₁ v₂ ω => by ext u; dsimp [actY]; rw [add_assoc, add_comm v₁ v₂]
      mp := fun v =>
        { measurable := hact_m v
          map_eq := by
            dsimp [μY]
            rw [Measure.map_map (hact_m v) hπ_m]
            have hcomp : actY v ∘ π_Y = π_Y ∘ Tσ.act v := funext (hπ_eq v)
            rw [hcomp, ← Measure.map_map hπ_m (Tσ.mp v).measurable, (Tσ.mp v).map_eq] } }
  refine
    { T := TY
      X := fun u ω => ω u
      isGaussian := ⟨fun I => ?_⟩
      measurable_X := fun u => measurable_pi_apply u
      generates := rfl
      stationary := fun _ _ _ => rfl
      centered := fun u => ?_
      cov_eq := fun u w => ?_
      symm := hν_symm
      finite_σ := inferInstance }
  · have hI_m : Measurable (fun ω : (Fin r → ℤ) → ℝ => I.restrict (fun u => ω u)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
    refine ⟨hI_m.aemeasurable, ?_⟩
    rw [Measure.map_map hI_m hπ_m]
    exact (hY_GP.hasGaussianLaw I).isGaussian_map
  · rw [integral_map hπ_m.aemeasurable (measurable_pi_apply u).aestronglyMeasurable]
    exact hY_0 u
  · rw [integral_map hπ_m.aemeasurable
      (f := fun ω : (Fin r → ℤ) → ℝ => ω u * ω w)
      ((measurable_pi_apply u).mul (measurable_pi_apply w)).aestronglyMeasurable]
    exact hY_cov u w

/-- First-chaos orthogonal product splitting of a mixed atomic-plus-decaying Gaussian action `G`. -/
private lemma exists_orthogonal_gaussian_splittingG
    {r : ℕ} (hr : 1 ≤ r)
    {Xσ : Type} [mXσ : MeasurableSpace Xσ] {μσ : Measure Xσ} [IsProbabilityMeasure μσ]
    {σat σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    [IsFiniteMeasure σat] [IsFiniteMeasure σdec]
    (hσat_symm : IsSymmetricTorusMeasure σat) (hσat : IsPurelyAtomicTorusMeasure σat)
    (hσdec_symm : IsSymmetricTorusMeasure σdec)
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (G : StationaryGaussianAction r Xσ μσ (σat + σdec)) :
    ∃ (S : Set (Fin r → AddCircle (1 : ℝ)))
      (Xat Xdec : Type) (mAt : MeasurableSpace Xat) (mDec : MeasurableSpace Xdec)
      (μat : Measure Xat) (μdec : Measure Xdec)
      (_ : IsProbabilityMeasure μat) (_ : IsProbabilityMeasure μdec)
      (Gat : StationaryGaussianAction r Xat μat σat)
      (Gdec : StationaryGaussianAction r Xdec μdec σdec)
      (π : Xσ → Xat × Xdec),
      S.Countable ∧ MeasurableSet S ∧ σat Sᶜ = 0 ∧
      IsCommutingExtension (prodZrAction Gat.T Gdec.T) G.T π ∧
      ((mAt.prod mDec).comap π = mXσ) := by
  obtain ⟨S, hS_cnt, hS_meas, hS_symm, hσat_Sc, _, hrest_S, hrest_Sc⟩ :=
    exists_symmetric_countable_atom_set hr hσat C_spec δ hC_spec hδ hdecay
  let σ : Measure (Fin r → AddCircle (1 : ℝ)) := σat + σdec
  let ϕ_at : (Fin r → AddCircle (1 : ℝ)) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hϕ_m : Measurable ϕ_at := measurable_const.indicator hS_meas
  have hϕ_b : ∀ θ, ‖ϕ_at θ‖ ≤ 1 := fun θ => by
    dsimp [ϕ_at]; by_cases h : θ ∈ S <;> simp [h]
  have hϕ_herm : ∀ θ, ϕ_at (-θ) = starRingEnd ℂ (ϕ_at θ) := by
    intro θ; dsimp [ϕ_at]
    by_cases h : θ ∈ S
    · have h' : -θ ∈ S := (hS_symm θ).mpr h
      simp [h, h']
    · have h' : -θ ∉ S := fun hm => h ((hS_symm θ).mp hm)
      simp [h, h']
  obtain ⟨X_at_0, F_n, a_n, hXat0_m, hXat0_lp, ha_n_L2, hXat0_L2⟩ :=
    exists_first_chaos_realG G ϕ_at hϕ_m 1 hϕ_b hϕ_herm
  let X_at : (Fin r → ℤ) → Xσ → ℝ := fun u x => X_at_0 (G.T.act u x)
  let X_dec : (Fin r → ℤ) → Xσ → ℝ := fun u x => G.X u x - X_at u x
  have hXat_m : ∀ u, Measurable (X_at u) := fun u => hXat0_m.comp (G.T.mp u).measurable
  have hXdec_m : ∀ u, Measurable (X_dec u) := fun u => (G.measurable_X u).sub (hXat_m u)
  have hXat_stat : ∀ v u x, X_at u (G.T.act v x) = X_at (u + v) x := by
    intro v u x; dsimp [X_at]; rw [← G.T.act_add]
  have hXdec_stat : ∀ v u x, X_dec u (G.T.act v x) = X_dec (u + v) x := by
    intro v u x; dsimp [X_dec]; rw [G.stationary, hXat_stat]
  have hXat_lp : ∀ u, MemLp (X_at u) 2 μσ := fun u =>
    hXat0_lp.comp_measurePreserving (G.T.mp u)
  have hXdec_lp : ∀ u, MemLp (X_dec u) 2 μσ := fun u =>
    ((G.isGaussian.hasGaussianLaw_eval u).memLp_two).sub (hXat_lp u)
  -- Shifted Gaussian approximants for `(X_at, X_dec)`
  let W_n : ℕ → (Fin r → ℤ) → Xσ → ℝ := fun n u x =>
    gaussLinComb G (F_n n) (a_n n) (G.T.act u x)
  have hWn_m : ∀ n u, Measurable (W_n n u) := fun n u =>
    (measurable_gaussLinComb G (F_n n) (a_n n)).comp (G.T.mp u).measurable
  have hWn_0 : ∀ n u, ∫ x, W_n n u x ∂μσ = 0 := by
    intro n u
    dsimp [W_n]
    have hmap := integral_map (G.T.mp u).measurable.aemeasurable
      (f := gaussLinComb G (F_n n) (a_n n))
      (by rw [(G.T.mp u).map_eq]
          exact (measurable_gaussLinComb G (F_n n) (a_n n)).aestronglyMeasurable)
    rw [(G.T.mp u).map_eq] at hmap
    exact hmap.symm.trans (integral_gaussLinComb_eq_zero G (F_n n) (a_n n))
  have hWn_L2 : ∀ u, Tendsto (fun n => ∫ x, (W_n n u x - X_at u x) ^ 2 ∂μσ) atTop (𝓝 0) := by
    intro u
    refine hXat0_L2.congr fun n => ?_
    have hmap := integral_map (G.T.mp u).measurable.aemeasurable
      (f := fun x => (gaussLinComb G (F_n n) (a_n n) x - X_at_0 x) ^ 2)
      (by rw [(G.T.mp u).map_eq]
          exact (((measurable_gaussLinComb G (F_n n) (a_n n)).sub hXat0_m).pow_const 2).aestronglyMeasurable)
    rw [(G.T.mp u).map_eq] at hmap
    exact hmap
  let Z_n : ℕ → ((Fin r → ℤ) ⊕ (Fin r → ℤ)) → Xσ → ℝ :=
    fun n => Sum.elim (W_n n) (fun w x => G.X w x - W_n n w x)
  have hZn_GP : ∀ n, IsGaussianProcess (Z_n n) μσ := by
    intro n
    refine G.isGaussian.of_isGaussianProcess fun idx => ?_
    cases idx with
    | inl u =>
      let Iu : Finset (Fin r → ℤ) := (F_n n).image (fun p => p + u)
      let Lu : (Iu → ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun y =>
            ∑ p ∈ (F_n n).attach, a_n n p.1 * y ⟨p.1 + u, Finset.mem_image_of_mem _ p.2⟩
          map_add' := fun y₁ y₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring }
        (∑ p ∈ (F_n n).attach, |a_n n p.1|)
        (fun y => by
          rw [Real.norm_eq_abs, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (abs_nonneg _))
      refine ⟨Iu, Lu, fun x => ?_⟩
      dsimp [Z_n, W_n, gaussLinComb, Lu]
      rw [← Finset.sum_attach (F_n n)]
      exact Finset.sum_congr rfl fun p _ => by rw [G.stationary u p.1 x]
    | inr w =>
      let Iw : Finset (Fin r → ℤ) := insert w ((F_n n).image (fun p => p + w))
      let Lw : (Iw → ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun y =>
            y ⟨w, Finset.mem_insert_self _ _⟩ -
              ∑ p ∈ (F_n n).attach, a_n n p.1 *
                y ⟨p.1 + w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)⟩
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c y => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have h1 : ∑ p ∈ (F_n n).attach, a_n n p.1 *
                (c * y ⟨p.1 + w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)⟩) =
                c * ∑ p ∈ (F_n n).attach, a_n n p.1 *
                  y ⟨p.1 + w, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ p.2)⟩ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [h1]; ring }
        (1 + ∑ p ∈ (F_n n).attach, |a_n n p.1|)
        (fun y => by
          rw [Real.norm_eq_abs, add_mul, one_mul, Finset.sum_mul]
          refine (abs_sub _ _).trans (add_le_add (norm_le_pi_norm y _) ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y _) (abs_nonneg _))
      refine ⟨Iw, Lw, fun x => ?_⟩
      dsimp [Z_n, W_n, gaussLinComb, Lw]
      congr 1
      rw [← Finset.sum_attach (F_n n)]
      exact Finset.sum_congr rfl fun p _ => by rw [G.stationary w p.1 x]
  have hJoint_GP_0 := isGaussianProcess_of_L2_limitG Z_n (Sum.elim X_at X_dec) hZn_GP
    (fun n idx => by cases idx with | inl u => exact hWn_m n u | inr w => exact (G.measurable_X w).sub (hWn_m n w))
    (fun n idx => by
      cases idx with
      | inl u => exact hWn_0 n u
      | inr w =>
          dsimp only [Z_n, Sum.elim_inr]
          have h1 : Integrable (G.X w) μσ := (G.isGaussian.hasGaussianLaw_eval w).integrable
          have h2 : Integrable (W_n n w) μσ :=
            ((hZn_GP n).hasGaussianLaw_eval (Sum.inl w)).integrable
          rw [integral_sub h1 h2, G.centered w, hWn_0 n w, sub_self])
    (fun idx => by cases idx with | inl u => exact hXat_m u | inr w => exact hXdec_m w)
    (fun idx => by cases idx with | inl u => exact hXat_lp u | inr w => exact hXdec_lp w)
    (fun idx => by
      cases idx with
      | inl u => exact hWn_L2 u
      | inr w =>
          refine (hWn_L2 w).congr fun n => integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp [Z_n, X_dec]; ring)
  have hJoint_GP : IsGaussianProcess (Sum.elim X_at X_dec) μσ := hJoint_GP_0.1
  have hXat_0 : ∀ u, ∫ x, X_at u x ∂μσ = 0 := fun u => hJoint_GP_0.2 (Sum.inl u)
  have hXdec_0 : ∀ w, ∫ x, X_dec w x ∂μσ = 0 := fun w => hJoint_GP_0.2 (Sum.inr w)
  have hXat_GP : IsGaussianProcess X_at μσ :=
    ⟨fun I => by
      let embL : (Fin r → ℤ) ↪ ((Fin r → ℤ) ⊕ (Fin r → ℤ)) := Function.Embedding.inl
      have h := hJoint_GP.hasGaussianLaw (I.map embL)
      let Lproj : ((I.map embL) → ℝ) →L[ℝ] (I → ℝ) :=
        ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I.map embL => ℝ)
            ⟨Sum.inl i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      have hm := h.map Lproj
      convert hm using 1
      ext ω i; rfl⟩
  have hXdec_GP : IsGaussianProcess X_dec μσ :=
    ⟨fun I => by
      let embR : (Fin r → ℤ) ↪ ((Fin r → ℤ) ⊕ (Fin r → ℤ)) := Function.Embedding.inr
      have h := hJoint_GP.hasGaussianLaw (I.map embR)
      let Lproj : ((I.map embR) → ℝ) →L[ℝ] (I → ℝ) :=
        ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I.map embR => ℝ)
            ⟨Sum.inr i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      have hm := h.map Lproj
      convert hm using 1
      ext ω i; rfl⟩
  -- Compute inner products of `(X_at u, X_at w)` and `(X_at u, G.X w)` via spectral limit
  let P_n : ℕ → (Fin r → ℤ) → (Fin r → AddCircle (1 : ℝ)) → ℂ := fun n u θ =>
    torusChar u θ * ∑ p ∈ F_n n, (a_n n p : ℂ) * torusChar p θ
  have hWn_eq_comb : ∀ n u x,
      (W_n n u x : ℂ) =
        gaussComplexComb G ((F_n n).image (fun p => p + u))
          (fun q => (a_n n (q - u) : ℂ)) x := by
    intro n u x
    dsimp [W_n, gaussLinComb, gaussComplexComb]
    rw [Complex.ofReal_sum, Finset.sum_image (fun p₁ _ p₂ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_sub_cancel_right, G.stationary u p x, Complex.ofReal_mul]
  have hPn_eq_sum : ∀ n u θ,
      P_n n u θ = ∑ q ∈ (F_n n).image (fun p => p + u), (a_n n (q - u) : ℂ) * torusChar q θ := by
    intro n u θ
    dsimp [P_n]
    rw [Finset.mul_sum, Finset.sum_image (fun p₁ _ p₂ _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_sub_cancel_right, torusChar_addG]; ring
  have hPn_L2 : ∀ u, Tendsto (fun n => ∫ θ, ‖P_n n u θ - torusChar u θ * ϕ_at θ‖ ^ 2 ∂σ)
      atTop (𝓝 0) := by
    intro u
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (by
        have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2
        exact h1)
    have hpt : ∀ θ, ‖P_n n u θ - torusChar u θ * ϕ_at θ‖ ^ 2 =
        ‖ϕ_at θ - ∑ p ∈ F_n n, (a_n n p : ℂ) * torusChar p θ‖ ^ 2 := by
      intro θ
      dsimp [P_n]
      rw [← mul_sub, norm_mul, norm_torusCharG, one_mul, norm_sub_rev]
    simp_rw [hpt]
    exact ha_n_L2 n
  have hPn_lp : ∀ n u, MemLp (P_n n u) 2 σ := fun n u =>
    (memLp_top_of_bound
      ((continuous_torusCharG u).measurable.mul
        (Finset.measurable_sum (F_n n) fun p _ =>
          measurable_const.mul (continuous_torusCharG p).measurable)).aestronglyMeasurable
      (∑ p ∈ F_n n, |a_n n p|)
      (Eventually.of_forall fun θ => by
        dsimp [P_n]; rw [norm_mul, norm_torusCharG, one_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        rw [norm_mul, norm_torusCharG, mul_one, Complex.norm_real, Real.norm_eq_abs])).mono_exponent
      le_top
  have hϕu_lp : ∀ u, MemLp (fun θ => torusChar u θ * ϕ_at θ) 2 σ := fun u =>
    (memLp_top_of_bound
      (((continuous_torusCharG u).measurable).mul hϕ_m).aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by
        dsimp only [Pi.mul_apply]
        rw [norm_mul, norm_torusCharG, one_mul]; exact hϕ_b θ)).mono_exponent le_top
  have hcov_at_at : ∀ u w, ∫ x, X_at u x * X_at w x ∂μσ = (torusFourier σat (u - w)).re := by
    intro u w
    have ht1 := tendsto_integral_mul_of_L2_tendsto_realG
      (fun n => (hZn_GP n).hasGaussianLaw_eval (Sum.inl u) |>.memLp_two)
      (fun n => (hZn_GP n).hasGaussianLaw_eval (Sum.inl w) |>.memLp_two)
      (hXat_lp u) (hXat_lp w) (hWn_L2 u) (hWn_L2 w)
    have ht2 := (Complex.continuous_re.tendsto _).comp
      (tendsto_integral_mul_conj_of_L2_tendsto_complexG
        (fun n => hPn_lp n u) (fun n => hPn_lp n w)
        (hϕu_lp u) (hϕu_lp w) (hPn_L2 u) (hPn_L2 w))
    have hstep_eq : ∀ n, ∫ x, W_n n u x * W_n n w x ∂μσ =
        (∫ θ, P_n n u θ * starRingEnd ℂ (P_n n w θ) ∂σ).re := by
      intro n
      have hc := congr_arg Complex.re (gaussComplexComb_inner_eq_spectralG G
        ((F_n n).image (fun p => p + u)) ((F_n n).image (fun p => p + w))
        (fun q => (a_n n (q - u) : ℂ)) (fun q => (a_n n (q - w) : ℂ)))
      simp_rw [← hWn_eq_comb, ← hPn_eq_sum] at hc
      rw [← hc]
      have hpt : ∀ x, (W_n n u x : ℂ) * starRingEnd ℂ (W_n n w x : ℂ) =
          ((W_n n u x * W_n n w x : ℝ) : ℂ) := fun x => by simp
      simp_rw [hpt]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hval := tendsto_nhds_unique ht1 (ht2.congr fun n => (hstep_eq n).symm)
    rw [hval]
    congr 1
    rw [← hrest_S]
    unfold torusFourier
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp [ϕ_at]
    by_cases hθ : θ ∈ S
    · simp only [Set.indicator_of_mem hθ, mul_one, map_one, ← torusChar_negG,
        ← torusChar_addG, sub_eq_add_neg]
    · simp [hθ]
  have hcov_at_X : ∀ u w, ∫ x, X_at u x * G.X w x ∂μσ = (torusFourier σat (u - w)).re := by
    intro u w
    have hXw_lp : MemLp (G.X w) 2 μσ := (G.isGaussian.hasGaussianLaw_eval w).memLp_two
    have ht1 := tendsto_integral_mul_of_L2_tendsto_realG
      (fun n => (hZn_GP n).hasGaussianLaw_eval (Sum.inl u) |>.memLp_two)
      (fun _ => hXw_lp) (hXat_lp u) hXw_lp (hWn_L2 u)
      (by simp only [sub_self, sq, mul_zero, integral_zero]; exact tendsto_const_nhds)
    have hchar_w_lp : MemLp (torusChar w) 2 σ :=
      (memLp_top_of_bound (continuous_torusCharG w).measurable.aestronglyMeasurable 1
        (Eventually.of_forall fun θ => (norm_torusCharG w θ).le)).mono_exponent le_top
    have ht2 := (Complex.continuous_re.tendsto _).comp
      (tendsto_integral_mul_conj_of_L2_tendsto_complexG
        (fun n => hPn_lp n u) (fun _ => hchar_w_lp)
        (hϕu_lp u) hchar_w_lp (hPn_L2 u)
        (by simp only [sub_self, norm_zero, sq, mul_zero, integral_zero]; exact tendsto_const_nhds))
    have hstep_eq : ∀ n, ∫ x, W_n n u x * G.X w x ∂μσ =
        (∫ θ, P_n n u θ * starRingEnd ℂ (torusChar w θ) ∂σ).re := by
      intro n
      have hc := congr_arg Complex.re (gaussComplexComb_inner_eq_spectralG G
        ((F_n n).image (fun p => p + u)) ({w} : Finset (Fin r → ℤ))
        (fun q => (a_n n (q - u) : ℂ)) (fun _ => (1 : ℂ)))
      simp_rw [← hWn_eq_comb, ← hPn_eq_sum] at hc
      have h1 : ∀ x, gaussComplexComb G {w} (fun _ => (1 : ℂ)) x = (G.X w x : ℂ) :=
        fun x => by simp [gaussComplexComb]
      have h2 : ∀ θ, (∑ q ∈ ({w} : Finset (Fin r → ℤ)), (1 : ℂ) * torusChar q θ) = torusChar w θ :=
        fun θ => by simp
      simp_rw [h1, h2] at hc
      rw [← hc]
      have hpt : ∀ x, (W_n n u x : ℂ) * starRingEnd ℂ (G.X w x : ℂ) =
          ((W_n n u x * G.X w x : ℝ) : ℂ) := fun x => by simp
      simp_rw [hpt]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hval := tendsto_nhds_unique ht1 (ht2.congr fun n => (hstep_eq n).symm)
    rw [hval]
    congr 1
    rw [← hrest_S]
    unfold torusFourier
    rw [← integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp [ϕ_at]
    by_cases hθ : θ ∈ S
    · simp only [Set.indicator_of_mem hθ, mul_one, ← torusChar_negG,
        ← torusChar_addG, sub_eq_add_neg]
    · simp [hθ]
  have hcov_at_dec : ∀ u w, ∫ x, X_at u x * X_dec w x ∂μσ = 0 := by
    intro u w
    have hpt : ∀ x, X_at u x * X_dec w x = X_at u x * G.X w x - X_at u x * X_at w x :=
      fun x => by dsimp [X_dec]; ring
    simp_rw [hpt]
    have hi_a : Integrable (fun x => X_at u x * G.X w x) μσ :=
      (hXat_lp u).integrable_mul (G.isGaussian.hasGaussianLaw_eval w).memLp_two
    have hi_b : Integrable (fun x => X_at u x * X_at w x) μσ :=
      (hXat_lp u).integrable_mul (hXat_lp w)
    rw [integral_sub hi_a hi_b, hcov_at_X u w, hcov_at_at u w, sub_self]
  have hcov_dec_dec : ∀ u w, ∫ x, X_dec u x * X_dec w x ∂μσ = (torusFourier σdec (u - w)).re := by
    intro u w
    have hpt : ∀ x, X_dec u x * X_dec w x =
        (G.X u x * G.X w x - X_at u x * G.X w x) - X_at w x * X_dec u x :=
      fun x => by dsimp [X_dec]; ring
    simp_rw [hpt]
    have hi1 : Integrable (fun x => G.X u x * G.X w x) μσ :=
      ((G.isGaussian.hasGaussianLaw_eval u).memLp_two).integrable_mul
        ((G.isGaussian.hasGaussianLaw_eval w).memLp_two)
    have hi2 : Integrable (fun x => X_at u x * G.X w x) μσ :=
      (hXat_lp u).integrable_mul ((G.isGaussian.hasGaussianLaw_eval w).memLp_two)
    have hi3 : Integrable (fun x => X_at w x * X_dec u x) μσ :=
      (hXat_lp w).integrable_mul (hXdec_lp u)
    have hi12 : Integrable (fun x => G.X u x * G.X w x - X_at u x * G.X w x) μσ :=
      hi1.sub hi2
    rw [integral_sub hi12 hi3, integral_sub hi1 hi2,
      G.cov_eq u w, hcov_at_X u w, hcov_at_dec w u, sub_zero]
    have hsum_f : torusFourier σ (u - w) =
        torusFourier σat (u - w) + torusFourier σdec (u - w) := by
      unfold torusFourier
      exact integral_add_measure
        ((continuous_torusCharG (u - w)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_torusCharG (u - w)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [hsum_f, Complex.add_re]; ring
  -- Independence of `X_at` and `X_dec`
  have hindep : IndepFun (fun x u => X_at u x) (fun x w => X_dec w x) μσ := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hJoint_GP
      (fun u => (hXat_m u).aemeasurable) (fun w => (hXdec_m w).aemeasurable) fun u w => ?_
    rw [covariance_eq_sub (hXat_lp u) (hXdec_lp w)]
    simp only [Pi.mul_apply]
    rw [hcov_at_dec u w, hXat_0 u, zero_mul, sub_zero]
  let Xat : Type := (Fin r → ℤ) → ℝ
  let Xdec : Type := (Fin r → ℤ) → ℝ
  let π_at : Xσ → Xat := fun x u => X_at u x
  let π_dec : Xσ → Xdec := fun x w => X_dec w x
  let π : Xσ → Xat × Xdec := fun x => (π_at x, π_dec x)
  have hπat_m : Measurable π_at := measurable_pi_iff.mpr hXat_m
  have hπdec_m : Measurable π_dec := measurable_pi_iff.mpr hXdec_m
  have hπ_m : Measurable π := hπat_m.prodMk hπdec_m
  let μat : Measure Xat := μσ.map π_at
  let μdec : Measure Xdec := μσ.map π_dec
  let Gat : StationaryGaussianAction r Xat μat σat :=
    canonicalGaussianShiftActionG G.T X_at hXat_m hXat_stat hXat_GP hXat_0 hσat_symm hcov_at_at
  let Gdec : StationaryGaussianAction r Xdec μdec σdec :=
    canonicalGaussianShiftActionG G.T X_dec hXdec_m hXdec_stat hXdec_GP hXdec_0 hσdec_symm hcov_dec_dec
  have hπ_mp : MeasurePreserving π μσ (μat.prod μdec) :=
    { measurable := hπ_m
      map_eq := hindep.map_prod_eq_prod_map_map hπat_m.aemeasurable hπdec_m.aemeasurable }
  have hπ_ext : IsCommutingExtension (prodZrAction Gat.T Gdec.T) G.T π :=
    { mp := hπ_mp
      equivariant := fun v x => by
        apply Prod.ext
        · ext u; exact hXat_stat v u x
        · ext w; exact hXdec_stat v w x }
  have hcomap_eq : ((inferInstance : MeasurableSpace Xat).prod
      (inferInstance : MeasurableSpace Xdec)).comap π = mXσ := by
    apply le_antisymm
    · exact hπ_m.comap_le
    · rw [← G.generates]
      refine iSup_le fun u => ?_
      have hXu_eq : G.X u = (fun p : Xat × Xdec => p.1 u + p.2 u) ∘ π := by
        ext x; dsimp [π, π_at, π_dec, X_dec]; ring
      rw [hXu_eq, ← MeasurableSpace.comap_comp]
      have hsum_m : Measurable (fun p : Xat × Xdec => p.1 u + p.2 u) :=
        ((measurable_pi_apply u).comp measurable_fst).add
          ((measurable_pi_apply u).comp measurable_snd)
      exact MeasurableSpace.comap_mono hsum_m.comap_le
  exact ⟨S, Xat, Xdec, inferInstance, inferInstance, μat, μdec, inferInstance, inferInstance,
    Gat, Gdec, π, hS_cnt, hS_meas, hσat_Sc, hπ_ext, hcomap_eq⟩

/-! #### Step 5c: Doob–Dynkin `comap` factorization & finite-product slot telescoping -/

private lemma exists_measurable_comp_of_comap_ennrealG
    {α β : Type*} [mβ : MeasurableSpace β] (p : α → β)
    {g : α → ℝ≥0∞} (hg : @Measurable α ℝ≥0∞ (mβ.comap p) _ g) :
    ∃ h : β → ℝ≥0∞, Measurable h ∧ ∀ x : α, g x = h (p x) := by
  letI mα : MeasurableSpace α := mβ.comap p
  let s : ℕ → @SimpleFunc α mα ℝ≥0∞ := fun n => @SimpleFunc.eapprox α mα g n
  have hpre_ex : ∀ (n : ℕ) (v : ℝ≥0∞),
      ∃ B : Set β, MeasurableSet B ∧ p ⁻¹' B = (s n) ⁻¹' {v} := by
    intro n v
    exact (s n).measurableSet_fiber v
  choose B_of hB_meas hB_pre using hpre_ex
  let h_n : ℕ → β → ℝ≥0∞ := fun n y =>
    (s n).range.sup fun v => (B_of n v).indicator (fun _ => v) y
  have hhn_m : ∀ n, Measurable (h_n n) := by
    intro n
    dsimp only [h_n]
    induction (s n).range using Finset.cons_induction with
    | empty => simp [measurable_const]
    | cons v₀ sv hv₀ ih =>
        simp_rw [Finset.sup_cons]
        exact (measurable_const.indicator (hB_meas n v₀)).sup ih
  have hhn_eq : ∀ n (x : α), h_n n (p x) = s n x := by
    intro n x
    dsimp only [h_n]
    apply le_antisymm
    · refine Finset.sup_le fun v _ => ?_
      by_cases hp : p x ∈ B_of n v
      · rw [Set.indicator_of_mem hp]
        have hx : x ∈ (s n) ⁻¹' {v} := hB_pre n v ▸ hp
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
        exact hx.symm.le
      · rw [Set.indicator_of_notMem hp]; exact zero_le
    · have hv_mem : s n x ∈ (s n).range := (s n).mem_range_self x
      have hx : p x ∈ B_of n (s n x) := by
        change x ∈ p ⁻¹' B_of n (s n x)
        rw [hB_pre n (s n x)]; rfl
      refine le_trans ?_
        (Finset.le_sup (f := fun v => (B_of n v).indicator (fun _ => v) (p x)) hv_mem)
      rw [Set.indicator_of_mem hx]
  let h : β → ℝ≥0∞ := fun y => ⨆ n : ℕ, h_n n y
  refine ⟨h, Measurable.iSup hhn_m, fun x => ?_⟩
  dsimp [h]
  simp_rw [hhn_eq _ x]
  exact (@SimpleFunc.iSup_eapprox_apply α mα g hg x).symm

private lemma exists_bdd_measurable_comp_of_comap_complexG
    {α β : Type*} [mβ : MeasurableSpace β] (p : α → β)
    {g : α → ℂ} (hg : @Measurable α ℂ (mβ.comap p) _ g)
    {B : ℝ} (hB_nn : 0 ≤ B) (hg_b : ∀ x, ‖g x‖ ≤ B) :
    ∃ h : β → ℂ, Measurable h ∧ (∀ y, ‖h y‖ ≤ B) ∧ (∀ x, g x = h (p x)) := by
  letI mα : MeasurableSpace α := mβ.comap p
  have hre_pos : @Measurable α ℝ≥0∞ mα _ (fun x => ENNReal.ofReal (g x).re) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_re.measurable.comp hg)
  have hre_neg : @Measurable α ℝ≥0∞ mα _ (fun x => ENNReal.ofReal (-(g x).re)) :=
    ENNReal.measurable_ofReal.comp ((Complex.continuous_re.measurable.comp hg).neg)
  have him_pos : @Measurable α ℝ≥0∞ mα _ (fun x => ENNReal.ofReal (g x).im) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_im.measurable.comp hg)
  have him_neg : @Measurable α ℝ≥0∞ mα _ (fun x => ENNReal.ofReal (-(g x).im)) :=
    ENNReal.measurable_ofReal.comp ((Complex.continuous_im.measurable.comp hg).neg)
  obtain ⟨hr1, hmr1, her1⟩ := exists_measurable_comp_of_comap_ennrealG p hre_pos
  obtain ⟨hr2, hmr2, her2⟩ := exists_measurable_comp_of_comap_ennrealG p hre_neg
  obtain ⟨hi1, hmi1, hei1⟩ := exists_measurable_comp_of_comap_ennrealG p him_pos
  obtain ⟨hi2, hmi2, hei2⟩ := exists_measurable_comp_of_comap_ennrealG p him_neg
  let h₀ : β → ℂ := fun y =>
    (((hr1 y).toReal - (hr2 y).toReal : ℝ) : ℂ) +
      Complex.I * (((hi1 y).toReal - (hi2 y).toReal : ℝ) : ℂ)
  have hh₀_m : Measurable h₀ :=
    (Complex.continuous_ofReal.measurable.comp
      ((ENNReal.measurable_toReal.comp hmr1).sub (ENNReal.measurable_toReal.comp hmr2))).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        ((ENNReal.measurable_toReal.comp hmi1).sub (ENNReal.measurable_toReal.comp hmi2))))
  have hh₀_eq : ∀ x : α, g x = h₀ (p x) := by
    intro x
    dsimp [h₀]
    rw [← her1 x, ← her2 x, ← hei1 x, ← hei2 x]
    have hreal_id : ∀ t : ℝ, (ENNReal.ofReal t).toReal - (ENNReal.ofReal (-t)).toReal = t := by
      intro t
      rcases le_total 0 t with ht | ht
      · rw [ENNReal.toReal_ofReal ht, ENNReal.ofReal_eq_zero.mpr (by linarith),
          ENNReal.toReal_zero, sub_zero]
      · rw [ENNReal.ofReal_eq_zero.mpr ht, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]
    rw [hreal_id (g x).re, hreal_id (g x).im]
    apply Complex.ext <;> simp
  let S_bdd : Set β := {y : β | ‖h₀ y‖ ≤ B}
  have hS_bdd : MeasurableSet S_bdd := measurableSet_le hh₀_m.norm measurable_const
  let h : β → ℂ := S_bdd.indicator h₀
  refine ⟨h, hh₀_m.indicator hS_bdd, fun y => ?_, fun x => ?_⟩
  · dsimp [h]
    by_cases hy : y ∈ S_bdd
    · rw [Set.indicator_of_mem hy]; exact hy
    · rw [Set.indicator_of_notMem hy, norm_zero]; exact hB_nn
  · dsimp [h]
    have hx : p x ∈ S_bdd := by dsimp [S_bdd]; rw [← hh₀_eq x]; exact hg_b x
    rw [Set.indicator_of_mem hx, hh₀_eq x]

private lemma fin_prod_sub_prod_telescopeG :
    ∀ (n : ℕ) (a b : Fin n → ℂ),
      (∏ m : Fin n, a m) - (∏ m : Fin n, b m) =
        ∑ l : Fin n, ∏ m : Fin n,
          (if m < l then b m else if m = l then a l - b l else a m)
  | 0, _, _ => by simp
  | n + 1, a, b => by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      have hih := fin_prod_sub_prod_telescopeG n (fun i => a i.castSucc) (fun i => b i.castSucc)
      have hsplit :
          (∏ i : Fin n, a i.castSucc) * a (Fin.last n) -
            (∏ i : Fin n, b i.castSucc) * b (Fin.last n) =
          ((∏ i : Fin n, a i.castSucc) - (∏ i : Fin n, b i.castSucc)) * a (Fin.last n) +
            (∏ i : Fin n, b i.castSucc) * (a (Fin.last n) - b (Fin.last n)) := by ring
      rw [hsplit, hih, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Fin.prod_univ_castSucc]
        have hnot_lt : ¬ (Fin.last n < l.castSucc) := not_lt_of_ge (Fin.le_last _)
        have hne_last : Fin.last n ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
        simp only [hnot_lt, hne_last, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        have hlt_iff : (i.castSucc < l.castSucc) ↔ (i < l) := Fin.castSucc_lt_castSucc_iff
        have heq_iff : (i.castSucc = l.castSucc) ↔ (i = l) := Fin.castSucc_inj
        by_cases hilt : i < l
        · simp [hlt_iff.mpr hilt, hilt]
        · by_cases hieq : i = l
          · subst hieq; simp
          · simp [hilt, hieq, mt hlt_iff.mp hilt, mt heq_iff.mp hieq]
      · rw [Fin.prod_univ_castSucc]
        simp only [lt_irrefl, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [Fin.castSucc_lt_last i]

/-! #### Step 5d-1: Polynomial phase convergence against arbitrary nilsequences via `hLeib` -/

private lemma leibman_poly_phase_basicNilsequence_convergesG
    (hLeib : LeibmanPolyInput) {s : ℕ} {u : ℕ → ℂ} (hu : BasicNilsequence s u)
    (Q : Polynomial ℝ) :
    ∃ L : ℂ, Tendsto (fun M : ℕ =>
      weightedAvg M u (fun n => e (Q.eval (n : ℝ)))) atTop (𝓝 L) := by
  rcases hu with ⟨d, N_grp, instTopN, instT2N, instSCN, instChartN, instGrpN, instLieN,
    Γ, instDiscΓ, instNilN, instCompN, F, τ, x₀, _, hu_eq⟩
  letI : TopologicalSpace N_grp := instTopN
  haveI : T2Space N_grp := instT2N
  haveI : SecondCountableTopology N_grp := instSCN
  letI : ChartedSpace (EuclideanSpace ℝ (Fin d)) N_grp := instChartN
  letI : Group N_grp := instGrpN
  haveI : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) N_grp := instLieN
  haveI : ContinuousMul N_grp :=
    ⟨(contMDiff_mul (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (G := N_grp)).continuous⟩
  haveI : ContinuousInv N_grp :=
    ⟨(contMDiff_inv (I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (G := N_grp)).continuous⟩
  haveI : IsTopologicalGroup N_grp := {}
  haveI : DiscreteTopology Γ := instDiscΓ
  haveI : Group.IsNilpotent N_grp := instNilN
  haveI : CompactSpace (N_grp ⧸ Γ) := instCompN
  let Ed := EuclideanSpace ℝ (Fin d)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let Ed1 := EuclideanSpace ℝ (Fin (d + 1))
  let e1 : E1 ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  -- Continuous linear equivalence `L_cle : (Ed × E1) ≃L[ℝ] Ed1`
  let L_lin : (Ed × E1) ≃ₗ[ℝ] Ed1 :=
    { toFun := fun p => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) p.1.ofLp (p.2.ofLp 0))
      map_add' := fun p q => by
        ext i
        change Fin.snoc (α := fun _ => ℝ) (p.1 + q.1).ofLp ((p.2 + q.2).ofLp 0) i =
          Fin.snoc (α := fun _ => ℝ) p.1.ofLp (p.2.ofLp 0) i +
            Fin.snoc (α := fun _ => ℝ) q.1.ofLp (q.2.ofLp 0) i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> (simp; rfl)
      map_smul' := fun c p => by
        ext i
        change Fin.snoc (α := fun _ => ℝ) (c • p.1).ofLp ((c • p.2).ofLp 0) i =
          c • Fin.snoc (α := fun _ => ℝ) p.1.ofLp (p.2.ofLp 0) i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> (simp; rfl)
      invFun := fun z =>
        (WithLp.toLp 2 (fun j : Fin d => z.ofLp j.castSucc),
         WithLp.toLp 2 (fun _ : Fin 1 => z.ofLp (Fin.last d)))
      left_inv := fun p => by
        apply Prod.ext
        · ext j; simp [Fin.snoc_castSucc]
        · ext j; rw [Subsingleton.elim j 0]; simp [Fin.snoc_last]
      right_inv := fun z => by
        ext i
        change Fin.snoc (α := fun _ => ℝ) (fun j : Fin d => z.ofLp j.castSucc)
          (z.ofLp (Fin.last d)) i = z.ofLp i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  let L_cle : (Ed × E1) ≃L[ℝ] Ed1 :=
    { L_lin with
      continuous_toFun :=
        (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp
          (continuous_pi fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.snoc_last]
              exact (continuous_apply (0 : Fin 1)).comp
                ((PiLp.continuous_ofLp 2 (fun _ : Fin 1 => ℝ)).comp continuous_snd)
            · simp only [Fin.snoc_castSucc]
              exact (continuous_apply j).comp
                ((PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).comp continuous_fst))
      continuous_invFun :=
        ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
          (continuous_pi fun j =>
            (continuous_apply j.castSucc).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ)))).prodMk
        ((PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
          (continuous_pi fun _ =>
            (continuous_apply (Fin.last d)).comp
              (PiLp.continuous_ofLp 2 (fun _ : Fin (d + 1) => ℝ)))) }
  let M_grp := N_grp × Multiplicative E1
  let chartM : M_grp → OpenPartialHomeomorph M_grp Ed1 := fun p =>
    ((chartAt Ed p.1).prod (OpenPartialHomeomorph.refl (Multiplicative E1))).transHomeomorph
      L_cle.toHomeomorph
  let instChartM : ChartedSpace Ed1 M_grp :=
    { atlas := Set.range chartM
      chartAt := chartM
      mem_chart_source := fun p => by
        dsimp [chartM]
        exact ⟨mem_chart_source Ed p.1, trivial⟩
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  letI : ChartedSpace Ed1 M_grp := instChartM
  have hchart_eq : ∀ p : M_grp, chartAt Ed1 p = chartM p := fun _ => rfl
  have hchartM_target : ∀ (p : M_grp) (u : Ed1),
      u ∈ (chartM p).target ↔ (L_cle.symm u).1 ∈ (chartAt Ed p.1).target :=
    fun _ _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hchartM_source : ∀ (p : M_grp) (x : M_grp),
      x ∈ (chartM p).source ↔ x.1 ∈ (chartAt Ed p.1).source :=
    fun _ _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hchartM_symm : ∀ (p : M_grp) (u : Ed1),
      (chartM p).symm u = ((chartAt Ed p.1).symm (L_cle.symm u).1, (L_cle.symm u).2) :=
    fun _ _ => rfl
  have hHasGrpM : HasGroupoid M_grp
      (contDiffGroupoid ((⊤ : ℕ∞) : WithTop ℕ∞) (modelWithCornersSelf ℝ Ed1)) := by
    refine ⟨?_⟩
    rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
    have hN12 : (chartAt Ed p₁.1).symm ≫ₕ chartAt Ed p₂.1 ∈
        contDiffGroupoid ((⊤ : ℕ∞) : WithTop ℕ∞) (modelWithCornersSelf ℝ Ed) :=
      (contDiffGroupoid ((⊤ : ℕ∞) : WithTop ℕ∞) (modelWithCornersSelf ℝ Ed)).compatible
        (chart_mem_atlas Ed p₁.1) (chart_mem_atlas Ed p₂.1)
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hN12 ⊢
    rcases hN12 with ⟨hN_fwd, hN_bwd⟩
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.range_id, Set.inter_univ, Set.preimage_id_eq,
      id_eq] at hN_fwd hN_bwd ⊢
    let eN := (chartAt Ed p₁.1).symm ≫ₕ chartAt Ed p₂.1
    let fstL : Ed1 →L[ℝ] Ed :=
      (ContinuousLinearMap.fst ℝ Ed E1).comp L_cle.symm.toContinuousLinearMap
    let sndL : Ed1 →L[ℝ] E1 :=
      (ContinuousLinearMap.snd ℝ Ed E1).comp L_cle.symm.toContinuousLinearMap
    refine ⟨?_, ?_⟩
    · have hsrc : ((chartM p₁).symm ≫ₕ chartM p₂).source = fstL ⁻¹' eN.source := by
        ext u
        change u ∈ (chartM p₁).target ∧ (chartM p₁).symm u ∈ (chartM p₂).source ↔
          (L_cle.symm u).1 ∈ (chartAt Ed p₁.1).target ∧
            (chartAt Ed p₁.1).symm (L_cle.symm u).1 ∈ (chartAt Ed p₂.1).source
        rw [hchartM_target, hchartM_source, hchartM_symm]
      have hfn : ∀ u ∈ ((chartM p₁).symm ≫ₕ chartM p₂).source,
          ((chartM p₁).symm ≫ₕ chartM p₂) u = L_cle (eN (fstL u), sndL u) := by
        intro u _
        dsimp [chartM, eN, fstL, sndL]
        rfl
      refine (L_cle.contDiff.comp_contDiffOn
        ((hN_fwd.comp fstL.contDiff.contDiffOn (by rw [hsrc]; exact fun _ h => h)).prodMk
          sndL.contDiff.contDiffOn)).congr fun u hu => hfn u hu
    · have htgt : ((chartM p₁).symm ≫ₕ chartM p₂).target = fstL ⁻¹' eN.target := by
        ext u
        change u ∈ (chartM p₂).target ∧ (chartM p₂).symm u ∈ (chartM p₁).source ↔
          (L_cle.symm u).1 ∈ (chartAt Ed p₂.1).target ∧
            (chartAt Ed p₂.1).symm (L_cle.symm u).1 ∈ (chartAt Ed p₁.1).source
        rw [hchartM_target, hchartM_source, hchartM_symm]
      have hfn : ∀ u ∈ ((chartM p₁).symm ≫ₕ chartM p₂).target,
          ((chartM p₁).symm ≫ₕ chartM p₂).symm u = L_cle (eN.symm (fstL u), sndL u) := by
        intro u _
        dsimp [chartM, eN, fstL, sndL]
        rfl
      refine (L_cle.contDiff.comp_contDiffOn
        ((hN_bwd.comp fstL.contDiff.contDiffOn (by rw [htgt]; exact fun _ h => h)).prodMk
          sndL.contDiff.contDiffOn)).congr fun u hu => hfn u hu
  haveI : HasGroupoid M_grp
      (contDiffGroupoid ((⊤ : ℕ∞) : WithTop ℕ∞) (modelWithCornersSelf ℝ Ed1)) := hHasGrpM
  haveI : IsManifold (modelWithCornersSelf ℝ Ed1) ((⊤ : ℕ∞) : WithTop ℕ∞) M_grp := ⟨⟩
  have hcont_mul_E1 : Continuous (fun pq : Multiplicative E1 × Multiplicative E1 => pq.1 * pq.2) :=
    by exact continuous_add (M := E1)
  have hcont_inv_E1 : Continuous (Inv.inv : Multiplicative E1 → Multiplicative E1) :=
    by exact continuous_neg (G := E1)
  haveI : ContinuousMul (Multiplicative E1) := ⟨hcont_mul_E1⟩
  haveI : ContinuousInv (Multiplicative E1) := ⟨hcont_inv_E1⟩
  haveI : IsTopologicalGroup (Multiplicative E1) := {}
  have hLieM : LieGroup (modelWithCornersSelf ℝ Ed1) ((⊤ : ℕ∞) : WithTop ℕ∞) M_grp := by
    let fstL : Ed1 →L[ℝ] Ed :=
      (ContinuousLinearMap.fst ℝ Ed E1).comp L_cle.symm.toContinuousLinearMap
    let sndL : Ed1 →L[ℝ] E1 :=
      (ContinuousLinearMap.snd ℝ Ed E1).comp L_cle.symm.toContinuousLinearMap
    refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
    · rw [contMDiff_iff]
      refine ⟨continuous_mul, fun p q => ?_⟩
      obtain ⟨_, hmulN⟩ := (contMDiff_iff.mp
        (contMDiff_mul (I := modelWithCornersSelf ℝ Ed)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (G := N_grp)))
      have hN_pq := hmulN (p.1.1, p.2.1) q.1
      let proj12 : (Ed1 × Ed1) →L[ℝ] (Ed × Ed) :=
        (fstL.comp (ContinuousLinearMap.fst ℝ Ed1 Ed1)).prod
          (fstL.comp (ContinuousLinearMap.snd ℝ Ed1 Ed1))
      let add2 : (Ed1 × Ed1) →L[ℝ] E1 :=
        sndL.comp (ContinuousLinearMap.fst ℝ Ed1 Ed1) +
          sndL.comp (ContinuousLinearMap.snd ℝ Ed1 Ed1)
      let S_dom := (extChartAt ((modelWithCornersSelf ℝ Ed1).prod (modelWithCornersSelf ℝ Ed1)) p).target ∩
        (extChartAt ((modelWithCornersSelf ℝ Ed1).prod (modelWithCornersSelf ℝ Ed1)) p).symm ⁻¹'
          (fun z : M_grp × M_grp => z.1 * z.2) ⁻¹'
            (extChartAt (modelWithCornersSelf ℝ Ed1) q).source
      have hmaps : Set.MapsTo proj12 S_dom
          ((extChartAt ((modelWithCornersSelf ℝ Ed).prod (modelWithCornersSelf ℝ Ed))
              (p.1.1, p.2.1)).target ∩
            (extChartAt ((modelWithCornersSelf ℝ Ed).prod (modelWithCornersSelf ℝ Ed))
              (p.1.1, p.2.1)).symm ⁻¹'
              (fun z : N_grp × N_grp => z.1 * z.2) ⁻¹'
                (extChartAt (modelWithCornersSelf ℝ Ed) q.1).source) := by
        rintro ⟨u₁, u₂⟩ ⟨ht1, hs1⟩
        have ht1' : u₁ ∈ (chartM p.1).target ∧ u₂ ∈ (chartM p.2).target := by
          simp [extChartAt_target, prodChartedSpace_chartAt, hchart_eq] at ht1
          exact ht1
        have hs1' : (chartM p.1).symm u₁ * (chartM p.2).symm u₂ ∈ (chartM q).source := by
          simp [extChartAt_source, extChartAt_coe_symm, prodChartedSpace_chartAt, hchart_eq] at hs1
          exact hs1
        refine ⟨?_, ?_⟩
        · simp [extChartAt_target, prodChartedSpace_chartAt, proj12, fstL]
          exact ⟨(hchartM_target p.1 u₁).mp ht1'.1, (hchartM_target p.2 u₂).mp ht1'.2⟩
        · have h2' := (hchartM_source q _).mp hs1'
          rw [hchartM_symm, hchartM_symm] at h2'
          simp [extChartAt_source, extChartAt_coe_symm, prodChartedSpace_chartAt, proj12, fstL]
          exact h2'
      refine (L_cle.contDiff.comp_contDiffOn
        ((hN_pq.comp proj12.contDiff.contDiffOn hmaps).prodMk add2.contDiff.contDiffOn)).congr ?_
      rintro ⟨u₁, u₂⟩ _
      simp only [extChartAt, OpenPartialHomeomorph.extend, prodChartedSpace_chartAt, chartAt,
        instChartM, chartM, proj12, add2, fstL, sndL]
      rfl
    · rw [contMDiff_iff]
      refine ⟨continuous_inv, fun p q => ?_⟩
      obtain ⟨_, hinvN⟩ := (contMDiff_iff.mp
        (contMDiff_inv (I := modelWithCornersSelf ℝ Ed)
          (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (G := N_grp)))
      have hN_pq := hinvN p.1 q.1
      let S_dom := (extChartAt (modelWithCornersSelf ℝ Ed1) p).target ∩
        (extChartAt (modelWithCornersSelf ℝ Ed1) p).symm ⁻¹'
          (Inv.inv : M_grp → M_grp) ⁻¹'
            (extChartAt (modelWithCornersSelf ℝ Ed1) q).source
      have hmaps : Set.MapsTo fstL S_dom
          ((extChartAt (modelWithCornersSelf ℝ Ed) p.1).target ∩
            (extChartAt (modelWithCornersSelf ℝ Ed) p.1).symm ⁻¹'
              (Inv.inv : N_grp → N_grp) ⁻¹'
                (extChartAt (modelWithCornersSelf ℝ Ed) q.1).source) := by
        intro u ⟨ht1, hs1⟩
        have ht1' : u ∈ (chartM p).target := by simpa [extChartAt_target, hchart_eq] using ht1
        have hs1' : ((chartM p).symm u)⁻¹ ∈ (chartM q).source := by
          simpa [extChartAt_source, extChartAt_coe_symm, hchart_eq] using hs1
        refine ⟨?_, ?_⟩
        · simpa [extChartAt_target, fstL] using (hchartM_target p u).mp ht1'
        · have h2' := (hchartM_source q _).mp hs1'
          rw [hchartM_symm] at h2'
          change ((chartAt Ed p.1).symm (L_cle.symm u).1)⁻¹ ∈ (chartAt Ed q.1).source at h2'
          simpa [extChartAt_source, extChartAt_coe_symm, fstL] using h2'
      refine (L_cle.contDiff.comp_contDiffOn
        ((hN_pq.comp fstL.contDiff.contDiffOn hmaps).prodMk
          ((-sndL).contDiff.contDiffOn))).congr ?_
      intro u _
      dsimp [extChartAt, OpenPartialHomeomorph.extend, chartAt, instChartM, chartM, fstL, sndL]
      rfl
  haveI : LieGroup (modelWithCornersSelf ℝ Ed1) ((⊤ : ℕ∞) : WithTop ℕ∞) M_grp := hLieM
  -- Product discrete cocompact subgroup `Γ_prod = Γ.prod Γ1`
  let Γ1 : Subgroup (Multiplicative E1) :=
    Subgroup.zpowers (Multiplicative.ofAdd (e1.symm 1))
  have hΓ1_disc : DiscreteTopology Γ1 := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have hball : IsOpen {x : Multiplicative E1 | ‖(Multiplicative.toAdd x : E1)‖ < (1 / 2 : ℝ)} :=
      isOpen_lt ((continuous_norm (E := E1)).comp
        (by exact continuous_id : Continuous (Multiplicative.toAdd : Multiplicative E1 → E1)))
        continuous_const
    have hpre : ((↑) : Γ1 → Multiplicative E1) ⁻¹'
        {x : Multiplicative E1 | ‖(Multiplicative.toAdd x : E1)‖ < (1 / 2 : ℝ)} = {1} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
        Subgroup.coe_one]
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
      have hnorm : ‖(Multiplicative.toAdd ((Multiplicative.ofAdd (e1.symm 1)) ^ k) : E1)‖ =
          |(k : ℝ)| := by
        have h1 : (Multiplicative.toAdd ((Multiplicative.ofAdd (e1.symm 1)) ^ k) : E1) =
            k • e1.symm 1 := by simp
        rw [h1, ← Int.cast_smul_eq_zsmul ℝ k, norm_smul, Real.norm_eq_abs]
        have hnorm1 : ‖e1.symm (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [e1]; left; rfl
        rw [hnorm1, mul_one]
      rw [hnorm]
      constructor
      · intro hk
        have hk0 : k = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          linarith
        subst hk0; simp
      · intro h1
        have hk0 : k = 0 := by
          have := congrArg (fun z => e1 (Multiplicative.toAdd z)) h1
          simp at this; exact_mod_cast this
        subst hk0; norm_num
    rw [← hpre]
    exact hball.preimage continuous_subtypeVal
  have hΓ1_comp : CompactSpace (Multiplicative E1 ⧸ Γ1) := by
    let K : Set (Multiplicative E1) :=
      (fun t : ℝ => Multiplicative.ofAdd (e1.symm t)) '' Set.Icc (0 : ℝ) 1
    have hKc : IsCompact K := isCompact_Icc.image e1.symm.continuous
    have hsurj : ((QuotientGroup.mk (s := Γ1)) '' K) = Set.univ := by
      ext q
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let t : ℝ := e1 (Multiplicative.toAdd x)
      let k : ℤ := ⌊t⌋
      refine ⟨Multiplicative.ofAdd (e1.symm (t - k)),
        ⟨t - k, ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, rfl⟩, ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      apply Multiplicative.toAdd.injective
      apply e1.injective
      simp [t]
    rw [← isCompact_univ_iff, ← hsurj]
    exact hKc.image QuotientGroup.continuous_mk
  let Γ_prod : Subgroup M_grp := Γ.prod Γ1
  have hΓ_prod_disc : DiscreteTopology Γ_prod := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have ho1 := discreteTopology_iff_isOpen_singleton_one.mp instDiscΓ
    have ho2 := discreteTopology_iff_isOpen_singleton_one.mp hΓ1_disc
    rcases isOpen_induced_iff.mp ho1 with ⟨U₁, hU₁_open, hU₁_eq⟩
    rcases isOpen_induced_iff.mp ho2 with ⟨U₂, hU₂_open, hU₂_eq⟩
    refine isOpen_induced_iff.mpr ⟨U₁ ×ˢ U₂, hU₁_open.prod hU₂_open, ?_⟩
    ext ⟨⟨g₁, g₂⟩, hg⟩
    rcases hg with ⟨hg₁, hg₂⟩
    have h1 := Set.ext_iff.mp hU₁_eq ⟨g₁, hg₁⟩
    have h2 := Set.ext_iff.mp hU₂_eq ⟨g₂, hg₂⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one] at h1 h2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one]
    have hmem : ((g₁, g₂) : M_grp) ∈ U₁ ×ˢ U₂ ↔ g₁ ∈ U₁ ∧ g₂ ∈ U₂ := Set.mem_prod
    have hone : ((g₁, g₂) : M_grp) = 1 ↔ g₁ = 1 ∧ g₂ = 1 := Prod.mk_eq_one
    rw [hmem, hone]
    exact and_congr h1 h2
  haveI : DiscreteTopology Γ_prod := hΓ_prod_disc
  haveI : CompactSpace (Multiplicative E1 ⧸ Γ1) := hΓ1_comp
  have hCompProd : CompactSpace (M_grp ⧸ Γ_prod) := by
    let Φ : (N_grp ⧸ Γ) × (Multiplicative E1 ⧸ Γ1) → M_grp ⧸ Γ_prod := fun pq =>
      Quotient.liftOn₂ pq.1 pq.2 (fun a b => QuotientGroup.mk (s := Γ_prod) (a, b))
        (fun a₁ b₁ a₂ b₂ h1 h2 => by
          rw [QuotientGroup.eq]
          exact ⟨QuotientGroup.leftRel_apply.mp h1, QuotientGroup.leftRel_apply.mp h2⟩)
    have hΦ_cont : Continuous Φ := by
      have hq1 : IsOpenQuotientMap (QuotientGroup.mk : N_grp → N_grp ⧸ Γ) :=
        QuotientGroup.isOpenQuotientMap_mk
      have hq2 : IsOpenQuotientMap (QuotientGroup.mk : Multiplicative E1 → Multiplicative E1 ⧸ Γ1) :=
        QuotientGroup.isOpenQuotientMap_mk
      have hqp : IsOpenQuotientMap
          (Prod.map (QuotientGroup.mk (s := Γ)) (QuotientGroup.mk (s := Γ1))) :=
        ⟨hq1.surjective.prodMap hq2.surjective,
         hq1.continuous.prodMap hq2.continuous,
         hq1.isOpenMap.prodMap hq2.isOpenMap⟩
      rw [hqp.isQuotientMap.continuous_iff]
      exact QuotientGroup.continuous_mk
    have hsurj : Set.range Φ = Set.univ := by
      ext q
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨⟨a, b⟩, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨(QuotientGroup.mk a, QuotientGroup.mk b), rfl⟩
    rw [← isCompact_univ_iff, ← hsurj]
    exact isCompact_range hΦ_cont
  haveI : CompactSpace (M_grp ⧸ Γ_prod) := hCompProd
  -- Continuous observable `F_prod : C(M_grp ⧸ Γ_prod, ℂ)`
  let F_raw : M_grp → ℂ := fun p =>
    F (QuotientGroup.mk p.1) * e (e1 (Multiplicative.toAdd p.2))
  have hF_inv : ∀ p₁ p₂ : M_grp, QuotientGroup.leftRel Γ_prod p₁ p₂ → F_raw p₁ = F_raw p₂ := by
    intro p₁ p₂ hp
    rw [QuotientGroup.leftRel_apply] at hp
    rcases hp with ⟨hp1, hp2⟩
    have hq1 : (QuotientGroup.mk p₁.1 : N_grp ⧸ Γ) = QuotientGroup.mk p₂.1 :=
      QuotientGroup.eq.mpr hp1
    rcases Subgroup.mem_zpowers_iff.mp hp2 with ⟨k, hk⟩
    have hsub : e1 (Multiplicative.toAdd p₂.2) = e1 (Multiplicative.toAdd p₁.2) + (k : ℝ) := by
      have h1 := congrArg (fun z => e1 (Multiplicative.toAdd z)) hk
      have h2 : (p₁⁻¹ * p₂).2 = p₁.2⁻¹ * p₂.2 := rfl
      rw [h2] at h1
      simp only [toAdd_zpow, toAdd_ofAdd, map_zsmul,
        ContinuousLinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one,
        toAdd_mul, toAdd_inv, map_add, map_neg] at h1
      linarith
    dsimp [F_raw]
    rw [hq1, hsub]
    congr 1
    unfold e
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(k : ℝ)) = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * ↑(k : ℝ) : ℂ) = ↑k * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi, mul_one]
  have hFraw_cont : Continuous F_raw :=
    (F.continuous.comp (QuotientGroup.continuous_mk.comp
      (continuous_fst : Continuous (Prod.fst : M_grp → N_grp)))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (e1.continuous.comp
              ((by exact continuous_id : Continuous (Multiplicative.toAdd : Multiplicative E1 → E1)).comp
                (continuous_snd : Continuous (Prod.snd : M_grp → Multiplicative E1)))))))
  let F_prod : C(M_grp ⧸ Γ_prod, ℂ) :=
    ⟨Quotient.lift F_raw hF_inv, hFraw_cont.quotient_lift _⟩
  -- Polynomial group sequence `g : ℤ → M_grp` realizing `(τ ^ n, ofAdd (Q.eval n))`
  obtain ⟨x₀_rep, rfl⟩ := QuotientGroup.mk_surjective x₀
  let m_deg : ℕ := Q.natDegree + 1
  let a_seq : Fin (m_deg + 1) → M_grp :=
    Fin.cases (τ, 1)
      (fun j : Fin m_deg => (1, Multiplicative.ofAdd (e1.symm (Q.coeff j.1))))
  let p_seq : Fin (m_deg + 1) → Polynomial ℤ :=
    Fin.cases Polynomial.X
      (fun j : Fin m_deg => Polynomial.X ^ j.1)
  let g_seq : ℤ → M_grp := fun n =>
    (List.ofFn (fun idx => (a_seq idx) ^ ((p_seq idx).eval n))).prod
  have hg_poly : IsPolyGroupSeq g_seq := ⟨m_deg + 1, a_seq, p_seq, fun _ => rfl⟩
  have hg_eval : ∀ n : ℤ,
      (g_seq n).1 = τ ^ n ∧
      e1 (Multiplicative.toAdd (g_seq n).2) = Q.eval (n : ℝ) := by
    intro n
    dsimp only [g_seq]
    rw [List.ofFn_succ, List.prod_cons]
    simp only [a_seq, p_seq, Fin.cases_zero, Fin.cases_succ, Polynomial.eval_X,
      Polynomial.eval_pow]
    have hhead : ((τ, (1 : Multiplicative E1)) : M_grp) ^ n = (τ ^ n, 1) := by
      apply Prod.ext
      · exact (MonoidHom.fst N_grp (Multiplicative E1)).map_zpow (τ, (1 : Multiplicative E1)) n
      · have h2 := (MonoidHom.snd N_grp (Multiplicative E1)).map_zpow
          (τ, (1 : Multiplicative E1)) n
        change ((τ, (1 : Multiplicative E1)) ^ n).2 = (1 : Multiplicative E1) ^ n at h2
        rw [h2, one_zpow]
    rw [hhead]
    have htail : ∀ (m : ℕ) (f : Fin m → ℝ) (e_p : Fin m → ℤ),
        (List.ofFn (fun j : Fin m =>
          (((1 : N_grp), (Multiplicative.ofAdd (e1.symm (f j))) ^ (e_p j)) : M_grp))).prod.1 = 1 ∧
        e1 (Multiplicative.toAdd
          (List.ofFn (fun j : Fin m =>
            (((1 : N_grp), (Multiplicative.ofAdd (e1.symm (f j))) ^ (e_p j)) : M_grp))).prod.2) =
          ∑ j : Fin m, (e_p j : ℝ) * f j := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ m ih =>
          intro f e_p
          rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
          obtain ⟨ih1, ih2⟩ := ih (fun j => f j.succ) (fun j => e_p j.succ)
          refine ⟨by simp [Prod.fst_mul, ih1], ?_⟩
          simp only [Prod.snd_mul, toAdd_mul, map_add, toAdd_zpow, toAdd_ofAdd, map_zsmul,
            ContinuousLinearEquiv.apply_symm_apply, zsmul_eq_mul, ih2]
    have hcast_list :
        List.ofFn (fun i : Fin m_deg =>
          ((1 : N_grp), Multiplicative.ofAdd (e1.symm (Q.coeff i.1))) ^ (n ^ i.1)) =
        List.ofFn (fun i : Fin m_deg =>
          (((1 : N_grp), (Multiplicative.ofAdd (e1.symm (Q.coeff i.1))) ^ (n ^ i.1)) : M_grp)) := by
      congr 1; ext i : 1
      apply Prod.ext
      · have h1 := (MonoidHom.fst N_grp (Multiplicative E1)).map_zpow
          ((1 : N_grp), Multiplicative.ofAdd (e1.symm (Q.coeff i.1))) (n ^ i.1)
        change (((1 : N_grp), Multiplicative.ofAdd (e1.symm (Q.coeff i.1))) ^ (n ^ i.1)).1 =
          (1 : N_grp) ^ (n ^ i.1) at h1
        rw [h1, one_zpow]
      · exact (MonoidHom.snd N_grp (Multiplicative E1)).map_zpow
          ((1 : N_grp), Multiplicative.ofAdd (e1.symm (Q.coeff i.1))) (n ^ i.1)
    rw [hcast_list]
    obtain ⟨ht1, ht2⟩ := htail m_deg (fun j => Q.coeff j.1) (fun j => n ^ j.1)
    refine ⟨by rw [Prod.fst_mul, ht1, mul_one], ?_⟩
    rw [Prod.snd_mul, one_mul, ht2]
    rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i => ((n ^ i : ℤ) : ℝ) * Q.coeff i) m_deg]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  let x_prod : M_grp ⧸ Γ_prod := QuotientGroup.mk (x₀_rep, 1)
  obtain ⟨L, hL⟩ := hLeib (d + 1) M_grp Γ_prod g_seq hg_poly F_prod x_prod
  refine ⟨L, hL.congr fun M => ?_⟩
  unfold weightedAvg
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_nat : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hsmul : g_seq n • x_prod = QuotientGroup.mk ((g_seq n).1 * x₀_rep, (g_seq n).2) := by
    change QuotientGroup.mk (g_seq n * (x₀_rep, 1)) = _
    congr 1
    exact Prod.ext rfl (mul_one _)
  rw [hsmul]
  change F_raw ((g_seq n).1 * x₀_rep, (g_seq n).2) = _
  dsimp only [F_raw]
  rw [(hg_eval n).1, (hg_eval n).2, hu_eq n.toNat]
  congr 1
  rw [← hn_nat, zpow_natCast]
  rfl

private lemma leibman_poly_phase_nilsequence_convergesG
    (hLeib : LeibmanPolyInput) {w : ℕ → ℂ} (hw : IsAnyNilsequence w)
    (Q : Polynomial ℝ) :
    ∃ L : ℂ, Tendsto (fun M : ℕ =>
      weightedAvg M w (fun n => e (Q.eval (n : ℝ)))) atTop (𝓝 L) := by
  rcases hw with ⟨s, _, hnil⟩
  have hcauchy : CauchySeq (fun M : ℕ => weightedAvg M w (fun n => e (Q.eval (n : ℝ)))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨u, hu_basic, hwu⟩ := hnil (ε / 4) (by positivity)
    obtain ⟨Lu, hLu⟩ := leibman_poly_phase_basicNilsequence_convergesG hLeib hu_basic Q
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hLu (ε / 4) (by positivity)
    have hdiff_wu : ∀ M : ℕ, 1 ≤ M →
        ‖weightedAvg M w (fun n => e (Q.eval (n : ℝ))) -
          weightedAvg M u (fun n => e (Q.eval (n : ℝ)))‖ ≤ ε / 4 := by
      intro M hM1
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hcard : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
          (w n.toNat * e (Q.eval (n : ℝ)) - u n.toNat * e (Q.eval (n : ℝ)))‖ ≤
          (M : ℝ) * (ε / 4) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
                ‖w n.toNat * e (Q.eval (n : ℝ)) - u n.toNat * e (Q.eval (n : ℝ))‖
          _ ≤ ∑ _n ∈ Finset.Icc (1 : ℤ) (M : ℤ), (ε / 4) := by
              refine Finset.sum_le_sum fun n hn => ?_
              rw [← sub_mul, norm_mul]
              have he1 : ‖e (Q.eval (n : ℝ))‖ = 1 := by
                unfold e
                have : (2 * ↑Real.pi * Complex.I * ↑(Q.eval (n : ℝ)) : ℂ) =
                    ((2 * Real.pi * Q.eval (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
              rw [he1, mul_one]
              have hn1 : 1 ≤ n.toNat := by have := (Finset.mem_Icc.mp hn).1; omega
              exact hwu n.toNat hn1
          _ = (M : ℝ) * (ε / 4) := by simp [hcard]
      calc (M : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), _‖
        _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (ε / 4)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hMpos.le)
        _ = ε / 4 := inv_mul_cancel_left₀ hMpos.ne' _
    refine ⟨max M₀ 1, fun M₁ hM₁ M₂ hM₂ => ?_⟩
    have h1_ge1 : 1 ≤ M₁ := le_trans (le_max_right _ _) hM₁
    have h2_ge1 : 1 ≤ M₂ := le_trans (le_max_right _ _) hM₂
    have h1_u := hM₀ M₁ (le_trans (le_max_left _ _) hM₁)
    have h2_u := hM₀ M₂ (le_trans (le_max_left _ _) hM₂)
    rw [dist_eq_norm] at h1_u h2_u ⊢
    have hd1 := hdiff_wu M₁ h1_ge1
    have hd2 := hdiff_wu M₂ h2_ge1
    have htri :
        ‖weightedAvg M₁ w (fun n => e (Q.eval (n : ℝ))) -
          weightedAvg M₂ w (fun n => e (Q.eval (n : ℝ)))‖ ≤
        (‖weightedAvg M₁ w (fun n => e (Q.eval (n : ℝ))) -
            weightedAvg M₁ u (fun n => e (Q.eval (n : ℝ)))‖ +
          (‖weightedAvg M₁ u (fun n => e (Q.eval (n : ℝ))) - Lu‖ +
            ‖weightedAvg M₂ u (fun n => e (Q.eval (n : ℝ))) - Lu‖)) +
          ‖weightedAvg M₂ w (fun n => e (Q.eval (n : ℝ))) -
            weightedAvg M₂ u (fun n => e (Q.eval (n : ℝ)))‖ := by
      have heq :
          weightedAvg M₁ w (fun n => e (Q.eval (n : ℝ))) -
            weightedAvg M₂ w (fun n => e (Q.eval (n : ℝ))) =
          (weightedAvg M₁ w (fun n => e (Q.eval (n : ℝ))) -
            weightedAvg M₁ u (fun n => e (Q.eval (n : ℝ)))) +
          ((weightedAvg M₁ u (fun n => e (Q.eval (n : ℝ))) - Lu) -
            (weightedAvg M₂ u (fun n => e (Q.eval (n : ℝ))) - Lu)) -
          (weightedAvg M₂ w (fun n => e (Q.eval (n : ℝ))) -
            weightedAvg M₂ u (fun n => e (Q.eval (n : ℝ)))) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)
    linarith
  exact cauchySeq_tendsto_of_complete hcauchy

/-! #### Step 5d-2: Eigenfunction-over-invariant-factor algebra `InEigenSpan` & `L^2`-density -/

private def IsAtomicEigenTerm {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) (ϕ : Xat → ℂ) : Prop :=
  ∃ (ψ χ : Xat → ℂ) (θ : Fin r → AddCircle (1 : ℝ)) (B : ℝ),
    0 ≤ B ∧ Measurable ψ ∧ (∀ z, ‖ψ z‖ ≤ B) ∧ (∀ v z, ψ (T.act v z) = ψ z) ∧
    Measurable χ ∧ (∀ z, ‖χ z‖ ≤ 1) ∧ (∀ v z, χ (T.act v z) = torusChar v θ * χ z) ∧
    ϕ = fun z => ψ z * χ z

private def InEigenSpan {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) (f : Xat → ℂ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (ϕ : Fin n → Xat → ℂ),
    (∀ i, IsAtomicEigenTerm T (ϕ i)) ∧
    f = fun z => ∑ i : Fin n, c i * ϕ i z

private lemma inEigenSpan_zeroG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) :
    InEigenSpan T (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by ext z; simp⟩

private lemma inEigenSpan_invG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat)
    {ψ : Xat → ℂ} (hψ_m : Measurable ψ) (B : ℝ) (hB : 0 ≤ B)
    (hψ_b : ∀ z, ‖ψ z‖ ≤ B) (hψ_inv : ∀ v z, ψ (T.act v z) = ψ z) :
    InEigenSpan T ψ := by
  refine ⟨1, fun _ => 1, fun _ => ψ, fun _ => ?_, by ext z; simp⟩
  refine ⟨ψ, fun _ => 1, 0, B, hB, hψ_m, hψ_b, hψ_inv, measurable_const,
    fun _ => by simp, fun v _ => by rw [torusChar_zero_rightG, one_mul], by ext z; simp⟩

private lemma inEigenSpan_constG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) (c : ℂ) :
    InEigenSpan T (fun _ => c) :=
  inEigenSpan_invG T measurable_const ‖c‖ (norm_nonneg c) (fun _ => le_rfl) (fun _ _ => rfl)

private lemma inEigenSpan_smulG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) (a : ℂ) {f : Xat → ℂ}
    (hf : InEigenSpan T f) :
    InEigenSpan T (fun z => a * f z) := by
  rcases hf with ⟨n, c, ϕ, hϕ, rfl⟩
  refine ⟨n, fun i => a * c i, ϕ, hϕ, ?_⟩
  ext z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma inEigenSpan_addG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) {f₁ f₂ : Xat → ℂ}
    (hf₁ : InEigenSpan T f₁) (hf₂ : InEigenSpan T f₂) :
    InEigenSpan T (fun z => f₁ z + f₂ z) := by
  rcases hf₁ with ⟨n₁, c₁, ϕ₁, hϕ₁, rfl⟩
  rcases hf₂ with ⟨n₂, c₂, ϕ₂, hϕ₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.addCases c₁ c₂, Fin.addCases ϕ₁ ϕ₂,
    fun idx => Fin.addCases (motive := fun idx => IsAtomicEigenTerm T (Fin.addCases ϕ₁ ϕ₂ idx))
      (fun i => by simpa using hϕ₁ i) (fun j => by simpa using hϕ₂ j) idx, ?_⟩
  ext z
  rw [Fin.sum_univ_add]
  simp

private lemma inEigenSpan_finset_sumG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat)
    {ι : Type*} (s : Finset ι) (f : ι → Xat → ℂ)
    (hf : ∀ i ∈ s, InEigenSpan T (f i)) :
    InEigenSpan T (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.cons_induction with
  | empty =>
      simpa using inEigenSpan_zeroG T
  | cons i₀ s hi₀ ih =>
      simp_rw [Finset.sum_cons]
      exact inEigenSpan_addG T (hf i₀ (Finset.mem_cons_self i₀ s))
        (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma isAtomicEigenTerm_mulG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) {ϕ₁ ϕ₂ : Xat → ℂ}
    (h₁ : IsAtomicEigenTerm T ϕ₁) (h₂ : IsAtomicEigenTerm T ϕ₂) :
    IsAtomicEigenTerm T (fun z => ϕ₁ z * ϕ₂ z) := by
  rcases h₁ with ⟨ψ₁, χ₁, θ₁, B₁, hB₁, hψ₁m, hψ₁b, hψ₁i, hχ₁m, hχ₁b, hχ₁e, rfl⟩
  rcases h₂ with ⟨ψ₂, χ₂, θ₂, B₂, hB₂, hψ₂m, hψ₂b, hψ₂i, hχ₂m, hχ₂b, hχ₂e, rfl⟩
  refine ⟨fun z => ψ₁ z * ψ₂ z, fun z => χ₁ z * χ₂ z, θ₁ + θ₂, B₁ * B₂,
    mul_nonneg hB₁ hB₂, hψ₁m.mul hψ₂m,
    fun z => by rw [norm_mul]; exact mul_le_mul (hψ₁b z) (hψ₂b z) (norm_nonneg _) hB₁,
    fun v z => by dsimp; rw [hψ₁i, hψ₂i],
    hχ₁m.mul hχ₂m,
    fun z => by
      rw [norm_mul]
      have h1 := hχ₁b z; have h2 := hχ₂b z
      nlinarith [norm_nonneg (χ₁ z), norm_nonneg (χ₂ z)],
    fun v z => by dsimp; rw [hχ₁e, hχ₂e, torusChar_add_argG]; ring,
    by ext z; ring⟩

private lemma inEigenSpan_mulG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) {f₁ f₂ : Xat → ℂ}
    (hf₁ : InEigenSpan T f₁) (hf₂ : InEigenSpan T f₂) :
    InEigenSpan T (fun z => f₁ z * f₂ z) := by
  rcases hf₁ with ⟨n₁, c₁, ϕ₁, hϕ₁, rfl⟩
  rcases hf₂ with ⟨n₂, c₂, ϕ₂, hϕ₂, rfl⟩
  let e := finProdFinEquiv (m := n₁) (n := n₂)
  refine ⟨n₁ * n₂,
    fun k => c₁ (e.symm k).1 * c₂ (e.symm k).2,
    fun k z => ϕ₁ (e.symm k).1 z * ϕ₂ (e.symm k).2 z,
    fun k => isAtomicEigenTerm_mulG T (hϕ₁ _) (hϕ₂ _), ?_⟩
  ext z
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_equiv e]
  intro p
  simp only [Equiv.symm_apply_apply]
  ring

private lemma inEigenSpan_powG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) {f : Xat → ℂ}
    (hf : InEigenSpan T f) :
    ∀ d : ℕ, InEigenSpan T (fun z => (f z) ^ d)
  | 0 => by simpa [pow_zero] using inEigenSpan_constG T 1
  | d + 1 => by
      simp_rw [pow_succ]
      exact inEigenSpan_mulG T (inEigenSpan_powG T hf d) hf

private lemma inEigenSpan_meas_bddG {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} (T : ZrAction r Xat μat) {f : Xat → ℂ}
    (hf : InEigenSpan T f) :
    Measurable f ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  rcases hf with ⟨n, c, ϕ, hϕ, rfl⟩
  choose ψ χ θ B_i hBi_nn hψm hψb _ hχm hχb _ hϕ_eq using hϕ
  have hfm : Measurable (fun z => ∑ i : Fin n, c i * ϕ i z) := by
    refine Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul ?_
    rw [hϕ_eq i]; exact (hψm i).mul (hχm i)
  refine ⟨hfm, 1 + ∑ i : Fin n, ‖c i‖ * B_i i, ?_, fun z => ?_⟩
  · have : 0 ≤ ∑ i : Fin n, ‖c i‖ * B_i i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hBi_nn i)
    linarith
  · refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ i : Fin n, ‖c i * ϕ i z‖ ≤ ∑ i : Fin n, ‖c i‖ * B_i i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hϕ_eq i, norm_mul, norm_mul]
      have ha : ‖ψ i z‖ * ‖χ i z‖ ≤ B_i i * 1 :=
        mul_le_mul (hψb i z) (hχb i z) (norm_nonneg _) (hBi_nn i)
      rw [mul_one] at ha
      exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
    linarith

/-- Pointwise simultaneous-nilsequence convergence of `polyProd` when every slot belongs to
`InEigenSpan T`. -/
private lemma eigenSpan_polyProd_nilsequence_convergesG
    (hLeib : LeibmanPolyInput)
    {r k : ℕ} (P : Fin k → PolyVec r)
    {Xat : Type*} [MeasurableSpace Xat] {μat : Measure Xat}
    (T : ZrAction r Xat μat)
    (g : Fin k → Xat → ℂ) (hg : ∀ m, InEigenSpan T (g m))
    (z : Xat) {w : ℕ → ℂ} (hw : IsAnyNilsequence w) :
    ∃ L : ℂ, Tendsto (fun M : ℕ => weightedAvg M w (polyProd T.act P g z)) atTop (𝓝 L) := by
  choose n_m c_m ϕ_m hϕ_m hg_eq using hg
  choose ψ_m χ_m θ_m B_m _ _ _ hψ_inv _ _ hχ_eig hϕ_eq using fun m i => hϕ_m m i
  have hgm_shift : ∀ (m : Fin k) (n : ℤ),
      g m (T.act (evalPolyVec (P m) n) z) =
        ∑ i : Fin (n_m m),
          (c_m m i * ψ_m m i z * χ_m m i z) *
            torusChar (evalPolyVec (P m) n) (θ_m m i) := by
    intro m n
    have h1 := congr_fun (hg_eq m) (T.act (evalPolyVec (P m) n) z)
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := congr_fun (hϕ_eq m i) (T.act (evalPolyVec (P m) n) z)
    rw [h2, hψ_inv m i, hχ_eig m i]; ring
  let Idx := ∀ m : Fin k, Fin (n_m m)
  let C_idx : Idx → ℂ := fun idx =>
    ∏ m : Fin k, (c_m m (idx m) * ψ_m m (idx m) z * χ_m m (idx m) z)
  have hpoly_sum : ∀ n : ℤ,
      polyProd T.act P g z n =
        ∑ idx : Idx, C_idx idx *
          ∏ m : Fin k, torusChar (evalPolyVec (P m) n) (θ_m m (idx m)) := by
    intro n
    unfold polyProd
    simp_rw [hgm_shift, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib]
  have hterm_conv : ∀ idx : Idx,
      ∃ L_idx : ℂ, Tendsto (fun M : ℕ =>
        weightedAvg M w (fun n =>
          ∏ m : Fin k, torusChar (evalPolyVec (P m) n) (θ_m m (idx m))))
        atTop (𝓝 L_idx) := by
    intro idx
    choose α_mc hα_mc using fun (m : Fin k) (c : Fin r) =>
      QuotientAddGroup.mk_surjective (θ_m m (idx m) c)
    let Q_idx : Polynomial ℝ :=
      ∑ m : Fin k, ∑ c : Fin r,
        Polynomial.C (α_mc m c) * (P m c).map (Int.castRingHom ℝ)
    have hprod_eq_e : ∀ n : ℤ,
        (∏ m : Fin k, torusChar (evalPolyVec (P m) n) (θ_m m (idx m))) =
          e (Q_idx.eval (n : ℝ)) := by
      intro n
      have heach : ∀ m : Fin k,
          torusChar (evalPolyVec (P m) n) (θ_m m (idx m)) =
            e (∑ c : Fin r, ((evalPolyVec (P m) n c : ℤ) : ℝ) * α_mc m c) :=
        fun m => torusChar_eq_e_sum_of_liftG _ _ (α_mc m) (hα_mc m)
      simp_rw [heach]
      unfold e
      rw [← Complex.exp_sum]
      congr 1
      have hQ_eval : Q_idx.eval (n : ℝ) =
          ∑ m : Fin k, ∑ c : Fin r, ((evalPolyVec (P m) n c : ℤ) : ℝ) * α_mc m c := by
        dsimp [Q_idx, evalPolyVec]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_intCast_map (Int.castRingHom ℝ) (P m c) n]
        simp [mul_comm]
      rw [hQ_eval, Complex.ofReal_sum, Finset.mul_sum]
    simp_rw [hprod_eq_e]
    exact leibman_poly_phase_nilsequence_convergesG hLeib hw Q_idx
  choose L_idx hL_idx using hterm_conv
  refine ⟨∑ idx : Idx, C_idx idx * L_idx idx, ?_⟩
  have havg_sum : ∀ M : ℕ,
      weightedAvg M w (polyProd T.act P g z) =
        ∑ idx : Idx, C_idx idx *
          weightedAvg M w (fun n =>
            ∏ m : Fin k, torusChar (evalPolyVec (P m) n) (θ_m m (idx m))) := by
    intro M
    unfold weightedAvg
    simp_rw [hpoly_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => ?_
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [havg_sum]
  exact tendsto_finsetSum Finset.univ fun idx _ => (hL_idx idx).const_mul (C_idx idx)

/-- Uncentered Gaussian exponential span is `L^2(μat)`-dense on any `StationaryGaussianAction`. -/
private lemma dense_uncentered_gaussExp_L2G
    {r : ℕ} {Xat : Type} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gat : StationaryGaussianAction r Xat μat σat)
    (h : Xat → ℂ) (hh_m : Measurable h) (hh_b : ∀ z, ‖h z‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (F_i : Fin n → Finset (Fin r → ℤ))
      (t_i : Fin n → (Fin r → ℤ) → ℝ),
      ∫ z, ‖h z - ∑ i : Fin n, c i *
        Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ))‖ ^ 2 ∂μat ≤
        ε ^ 2 := by
  let expGen : Set (Xat → ℂ) :=
    { g | ∃ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
        g = fun z => Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) }
  have hexp_lp : ∀ g ∈ expGen, MemLp g 2 μat := by
    rintro g ⟨F₀, t, rfl⟩
    have hgm : Measurable (fun z => Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (measurable_gaussLinComb Gat F₀ t)))
    exact (memLp_top_of_bound hgm.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  let S₀ : Set (Lp ℂ 2 μat) :=
    { u | ∃ (g : Xat → ℂ) (hg : g ∈ expGen), u = (hexp_lp g hg).toLp g }
  let V₀ : Submodule ℂ (Lp ℂ 2 μat) := Submodule.span ℂ S₀
  have hV₀_orth_bot : V₀ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_aem : AEStronglyMeasurable (w : Xat → ℂ) μat := Lp.aestronglyMeasurable w
    let w_fn : Xat → ℂ := hw_aem.mk (w : Xat → ℂ)
    have hw_fn_m : Measurable w_fn := hw_aem.stronglyMeasurable_mk.measurable
    have hw_fn_ae : (w : Xat → ℂ) =ᵐ[μat] w_fn := hw_aem.ae_eq_mk
    have hw_int : Integrable w_fn μat :=
      ((Lp.memLp w).mono_exponent one_le_two |> memLp_one_iff_integrable.mp).congr hw_fn_ae
    have hw_orth : ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
        ∫ z, Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) * w_fn z ∂μat = 0 := by
      intro F₀ t
      let g_neg : Xat → ℂ := fun z =>
        Complex.exp (Complex.I * (gaussLinComb Gat F₀ (-t) z : ℂ))
      have hg_neg : g_neg ∈ expGen := ⟨F₀, -t, rfl⟩
      let u_neg : Lp ℂ 2 μat := (hexp_lp g_neg hg_neg).toLp g_neg
      have h0 : inner ℂ u_neg w = 0 := hw u_neg (Submodule.subset_span ⟨g_neg, hg_neg, rfl⟩)
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [(hexp_lp g_neg hg_neg).coeFn_toLp, hw_fn_ae] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply]
      dsimp [g_neg]
      rw [← Complex.exp_conj]
      have hneg_gl : gaussLinComb Gat F₀ (-t) z = -gaussLinComb Gat F₀ t z := by
        simp [gaussLinComb, neg_mul, Finset.sum_neg_distrib]
      rw [hneg_gl]
      simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
      rw [neg_mul_neg, mul_comm]
    have hw_conj_orth : ∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
        ∫ z, Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) *
          starRingEnd ℂ (w_fn z) ∂μat = 0 := by
      intro F₀ t
      have h1 := congr_arg (starRingEnd ℂ) (hw_orth F₀ (-t))
      simp only [map_zero, ← integral_conj] at h1
      rw [← h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj]
      have hneg_gl : gaussLinComb Gat F₀ (-t) z = -gaussLinComb Gat F₀ t z := by
        simp [gaussLinComb, neg_mul, Finset.sum_neg_distrib]
      rw [hneg_gl]
      simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
      rw [neg_mul_neg]
    -- Deduce `(w_fn ·).re =ᵐ 0` and `(w_fn ·).im =ᵐ 0` via `ae_zero_of_fourier_cyl_orth` on `Unit × Xat`
    have hreal_zero : ∀ (u : Xat → ℝ), Measurable u → Integrable u μat →
        (∀ (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ),
          ∫ z, (u z : ℂ) * Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) ∂μat = 0) →
        u =ᵐ[μat] 0 := by
      intro u hu_m hu_int hu_orth
      let μZ : Measure Unit := Measure.dirac ()
      have hae_prod := ae_zero_of_fourier_cyl_orth (Z := Unit) (μZ := μZ) Gat
        (fun p : Unit × Xat => u p.2) (hu_m.comp measurable_snd)
        (by
          have h1 : Integrable (fun _ : Unit => (1 : ℝ)) μZ := integrable_const 1
          simpa using h1.mul_prod hu_int)
        (fun A hA F₀ t => by
          have hsplit : ∀ p : Unit × Xat,
              ((A.indicator (fun _ => (1 : ℝ)) p.1 * u p.2 : ℝ) : ℂ) *
                Complex.exp (Complex.I * (gaussLinComb Gat F₀ t p.2 : ℂ)) =
              ((A.indicator (fun _ => (1 : ℝ)) p.1 : ℝ) : ℂ) *
                ((u p.2 : ℂ) * Complex.exp (Complex.I * (gaussLinComb Gat F₀ t p.2 : ℂ))) :=
            fun p => by push_cast; ring
          simp_rw [hsplit]
          rw [integral_prod_mul (fun x : Unit => ((A.indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ))
            (fun z : Xat => (u z : ℂ) * Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ))),
            hu_orth F₀ t, mul_zero])
      rw [Filter.EventuallyEq, ae_iff] at hae_prod ⊢
      simp only [Pi.zero_apply, ne_eq] at hae_prod ⊢
      have hset : {p : Unit × Xat | ¬ u p.2 = 0} = (Set.univ : Set Unit) ×ˢ {z : Xat | ¬ u z = 0} := by
        ext ⟨_, z⟩; simp
      rw [hset, Measure.prod_prod, measure_univ, one_mul] at hae_prod
      exact hae_prod
    have hre_ae : (fun z => (w_fn z).re) =ᵐ[μat] 0 := by
      refine hreal_zero _ (Complex.continuous_re.measurable.comp hw_fn_m) hw_int.re fun F₀ t => ?_
      have hi1 : Integrable (fun z =>
          Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) * w_fn z) μat :=
        hw_int.norm.mono'
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_gaussLinComb Gat F₀ t)))).mul hw_fn_m).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hi2 : Integrable (fun z =>
          Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) *
            starRingEnd ℂ (w_fn z)) μat :=
        hw_int.norm.mono'
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_gaussLinComb Gat F₀ t)))).mul
            (Complex.continuous_conj.measurable.comp hw_fn_m)).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
              RCLike.norm_conj])
      have hsum : (1 / 2 : ℂ) * ∫ z,
          (Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) * w_fn z +
            Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) *
              starRingEnd ℂ (w_fn z)) ∂μat = 0 := by
        rw [integral_add hi1 hi2, hw_orth F₀ t, hw_conj_orth F₀ t]; simp
      rw [← integral_const_mul] at hsum
      rw [← hsum]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hre_z : ((w_fn z).re : ℂ) = (1 / 2 : ℂ) * (w_fn z + starRingEnd ℂ (w_fn z)) := by
        apply Complex.ext <;> simp <;> ring
      rw [hre_z]; ring
    have him_ae : (fun z => (w_fn z).im) =ᵐ[μat] 0 := by
      refine hreal_zero _ (Complex.continuous_im.measurable.comp hw_fn_m) hw_int.im fun F₀ t => ?_
      have hi1 : Integrable (fun z =>
          Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) * w_fn z) μat :=
        hw_int.norm.mono'
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_gaussLinComb Gat F₀ t)))).mul hw_fn_m).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
      have hi2 : Integrable (fun z =>
          Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) *
            starRingEnd ℂ (w_fn z)) μat :=
        hw_int.norm.mono'
          ((Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_gaussLinComb Gat F₀ t)))).mul
            (Complex.continuous_conj.measurable.comp hw_fn_m)).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
              RCLike.norm_conj])
      have hsub : (-Complex.I / 2 : ℂ) * ∫ z,
          (Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) * w_fn z -
            Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) *
              starRingEnd ℂ (w_fn z)) ∂μat = 0 := by
        rw [integral_sub hi1 hi2, hw_orth F₀ t, hw_conj_orth F₀ t]; simp
      rw [← integral_const_mul] at hsub
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have him_z : ((w_fn z).im : ℂ) = (-Complex.I / 2 : ℂ) * (w_fn z - starRingEnd ℂ (w_fn z)) := by
        apply Complex.ext <;> simp <;> ring
      rw [him_z]; ring
    rw [Lp.ext_iff]
    filter_upwards [hw_fn_ae, hre_ae, him_ae, Lp.coeFn_zero ℂ 2 μat] with z hz hre him h0
    rw [hz, h0]; exact Complex.ext hre him
  have hV₀_dense : V₀.topologicalClosure = ⊤ := by
    rw [← V₀.orthogonal_orthogonal_eq_closure, hV₀_orth_bot, Submodule.bot_orthogonal_eq_top]
  have hh_lp : MemLp h 2 μat :=
    (memLp_top_of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall hh_b)).mono_exponent le_top
  let uh : Lp ℂ 2 μat := hh_lp.toLp h
  have huh_mem : uh ∈ closure (V₀ : Set (Lp ℂ 2 μat)) := by
    change uh ∈ (V₀.topologicalClosure : Set (Lp ℂ 2 μat))
    rw [hV₀_dense]; trivial
  obtain ⟨P₀, hP₀_mem, hdist⟩ := Metric.mem_closure_iff.mp huh_mem ε hε
  obtain ⟨n, c, g_sub, rfl⟩ := Submodule.mem_span_set'.mp hP₀_mem
  choose g_raw hg_raw hg_toLp using fun i : Fin n => (g_sub i).2
  choose F_i t_i hg_raw_eq using fun i : Fin n => hg_raw i
  refine ⟨n, c, F_i, t_i, ?_⟩
  let u_sum : Lp ℂ 2 μat := ∑ i : Fin n, c i • (g_sub i : Lp ℂ 2 μat)
  have hnorm_le : ‖uh - u_sum‖ ≤ ε := (dist_eq_norm uh u_sum ▸ hdist).le
  have hint_eq : ∫ z, ‖h z - ∑ i : Fin n, c i *
      Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ))‖ ^ 2 ∂μat =
      ‖uh - u_sum‖ ^ 2 := by
    have hsum_ae : (u_sum : Xat → ℂ) =ᵐ[μat] fun z =>
        ∑ i : Fin n, c i *
          Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ)) := by
      have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
        (fun i => c i • (g_sub i : Lp ℂ 2 μat))
      have h2 : ∀ᵐ z ∂μat, ∀ i : Fin n,
          ((c i • (g_sub i : Lp ℂ 2 μat) : Lp ℂ 2 μat) : Xat → ℂ) z =
            c i * Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ)) := by
        rw [ae_all_iff]
        intro i
        have hgi : ((g_sub i : Lp ℂ 2 μat) : Xat → ℂ) =ᵐ[μat] g_raw i := by
          rw [hg_toLp i]; exact (hexp_lp (g_raw i) (hg_raw i)).coeFn_toLp
        filter_upwards [Lp.coeFn_smul (c i) (g_sub i : Lp ℂ 2 μat), hgi] with z hz1 hz2
        rw [hz1, Pi.smul_apply, hz2, hg_raw_eq i, smul_eq_mul]
      filter_upwards [h1, h2] with z hzs hzi
      rw [hzs, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hzi i
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μat) (uh - u_sum) (uh - u_sum)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    change _ = (∫ z, inner ℂ (((uh - u_sum : Lp ℂ 2 μat) : Xat → ℂ) z)
      (((uh - u_sum : Lp ℂ 2 μat) : Xat → ℂ) z) ∂μat).re
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub uh u_sum, hh_lp.coeFn_toLp, hsum_ae] with z hsub hz1 hz2
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hsub, Pi.sub_apply, hz1, hz2, RCLike.inner_apply, Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hint_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2

/-- Everywhere-covariant complex first-chaos mode `(Z, χ)` associated to a single atom `θ` on `Gat`. -/
private lemma exists_atomic_eigenmodeG
    {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σat]
    (Gat : StationaryGaussianAction r Xat μat σat)
    (θ : Fin r → AddCircle (1 : ℝ)) :
    ∃ (Z χ : Xat → ℂ) (F_n : ℕ → Finset (Fin r → ℤ)) (γ_n : ℕ → (Fin r → ℤ) → ℂ),
      Measurable Z ∧ MemLp Z 2 μat ∧
      Measurable χ ∧ (∀ z, ‖χ z‖ ≤ 1) ∧
      (∀ v z, ‖Z (Gat.T.act v z)‖ = ‖Z z‖) ∧
      (∀ v z, χ (Gat.T.act v z) = torusChar v θ * χ z) ∧
      (∀ z, Z z = (‖Z z‖ : ℂ) * χ z) ∧
      (∀ n, ∫ x, ‖({θ} : Set _).indicator (fun _ => (1 : ℂ)) x -
        ∑ u ∈ F_n n, γ_n n u * torusChar u x‖ ^ 2 ∂σat ≤ ((1 / 2 : ℝ) ^ n) ^ 2) ∧
      Tendsto (fun n => ∫ z, ‖gaussComplexComb Gat (F_n n) (γ_n n) z - Z z‖ ^ 2 ∂μat)
        atTop (𝓝 0) := by
  let ind_θ : (Fin r → AddCircle (1 : ℝ)) → ℂ := ({θ} : Set _).indicator (fun _ => (1 : ℂ))
  have hind_m : Measurable ind_θ := measurable_const.indicator (measurableSet_singleton θ)
  have hind_b : ∀ x, ‖ind_θ x‖ ≤ 1 := fun x => by
    dsimp [ind_θ]; by_cases hx : x = θ <;> simp [hx]
  obtain ⟨Z_raw, F_n, γ_n, hZraw_m, hZraw_lp, hγ_L2, hZraw_L2⟩ :=
    exists_first_chaos_complexG Gat ind_θ hind_m 1 hind_b
  -- Show `Z_raw (Gat.T.act v z) = torusChar v θ * Z_raw z` for `μat`-a.e. `z`
  have hae_cov : ∀ v : Fin r → ℤ,
      ∀ᵐ z ∂μat, Z_raw (Gat.T.act v z) = torusChar v θ * Z_raw z := by
    intro v
    have hint0 : ∫ z, ‖Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z‖ ^ 2 ∂μat = 0 := by
      let W_n : ℕ → Xat → ℂ := fun n => gaussComplexComb Gat (F_n n) (γ_n n)
      have hWn_shift : ∀ n z,
          W_n n (Gat.T.act v z) =
            gaussComplexComb Gat ((F_n n).image (fun u => u + v))
              (fun q => γ_n n (q - v)) z := by
        intro n z
        dsimp [W_n, gaussComplexComb]
        rw [Finset.sum_image (fun u₁ _ u₂ _ h => add_right_cancel h)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [add_sub_cancel_right, Gat.stationary v u z]
      have hmid_tend : Tendsto (fun n =>
          ∫ z, ‖W_n n (Gat.T.act v z) - torusChar v θ * W_n n z‖ ^ 2 ∂μat)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
          (by
            have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
                (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2
            have h2 : Tendsto (fun n : ℕ => 4 * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
              simpa using h1.const_mul 4
            exact h2)
        have hmid_eq : ∫ z, ‖W_n n (Gat.T.act v z) - torusChar v θ * W_n n z‖ ^ 2 ∂μat =
            ∫ x, ‖(∑ q ∈ (F_n n).image (fun u => u + v), γ_n n (q - v) * torusChar q x) -
              (∑ u ∈ F_n n, (torusChar v θ * γ_n n u) * torusChar u x)‖ ^ 2 ∂σat := by
          have h1 : ∀ z, torusChar v θ * W_n n z =
              gaussComplexComb Gat (F_n n) (fun u => torusChar v θ * γ_n n u) z := by
            intro z; dsimp [W_n, gaussComplexComb]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          simp_rw [hWn_shift n, h1]
          exact gaussComplexComb_sub_norm_sq_eqG Gat _ _ _ _
        rw [hmid_eq]
        let Pn : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun x =>
          ∑ u ∈ F_n n, γ_n n u * torusChar u x
        have hpt : ∀ x,
            ‖(∑ q ∈ (F_n n).image (fun u => u + v), γ_n n (q - v) * torusChar q x) -
              (∑ u ∈ F_n n, (torusChar v θ * γ_n n u) * torusChar u x)‖ ^ 2 ≤
              4 * ‖ind_θ x - Pn x‖ ^ 2 := by
          intro x
          have hs1 : (∑ q ∈ (F_n n).image (fun u => u + v), γ_n n (q - v) * torusChar q x) =
              torusChar v x * Pn x := by
            dsimp [Pn]
            rw [Finset.mul_sum, Finset.sum_image (fun u₁ _ u₂ _ h => add_right_cancel h)]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [add_sub_cancel_right, torusChar_addG]; ring
          have hs2 : (∑ u ∈ F_n n, (torusChar v θ * γ_n n u) * torusChar u x) =
              torusChar v θ * Pn x := by
            dsimp [Pn]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hind_eq : torusChar v x * ind_θ x = torusChar v θ * ind_θ x := by
            dsimp [ind_θ]
            by_cases hx : x = θ
            · subst hx; rfl
            · simp [hx]
          rw [hs1, hs2]
          have hsplit : torusChar v x * Pn x - torusChar v θ * Pn x =
              torusChar v x * (Pn x - ind_θ x) + torusChar v θ * (ind_θ x - Pn x) := by
            rw [mul_sub, mul_sub, hind_eq]; abel
          have htri : ‖torusChar v x * Pn x - torusChar v θ * Pn x‖ ≤
              2 * ‖ind_θ x - Pn x‖ := by
            rw [hsplit]
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_torusCharG, norm_torusCharG, one_mul, one_mul,
              norm_sub_rev (Pn x) (ind_θ x)]
            linarith
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith
        have hint_Pn : Integrable (fun x => ‖ind_θ x - Pn x‖ ^ 2) σat := by
          let Bn := 1 + ∑ u ∈ F_n n, ‖γ_n n u‖
          refine Integrable.of_bound
            (((hind_m.sub (Finset.measurable_sum (F_n n) fun u _ =>
              measurable_const.mul (continuous_torusCharG u).measurable)).norm).pow_const 2).aestronglyMeasurable
            (Bn ^ 2) (Eventually.of_forall fun x => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : ‖ind_θ x - Pn x‖ ≤ Bn := by
            refine (norm_sub_le _ _).trans (add_le_add (hind_b x) ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
            rw [norm_mul, norm_torusCharG, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (hint_Pn.const_mul 4) (Eventually.of_forall hpt)).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hγ_L2 n) (by norm_num)
      have hconst_tend : Tendsto
          (fun _ : ℕ => ∫ z, ‖Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z‖ ^ 2 ∂μat)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
          (by
            simpa using ((hZraw_L2.const_mul 3).add (hmid_tend.const_mul 3)).add
              (hZraw_L2.const_mul 3))
        have hpt3 : ∀ z,
            ‖Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z‖ ^ 2 ≤
              3 * ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ ^ 2 +
              3 * ‖W_n n (Gat.T.act v z) - torusChar v θ * W_n n z‖ ^ 2 +
              3 * ‖W_n n z - Z_raw z‖ ^ 2 := by
          intro z
          let a := Z_raw (Gat.T.act v z) - W_n n (Gat.T.act v z)
          let b := W_n n (Gat.T.act v z) - torusChar v θ * W_n n z
          let c := torusChar v θ * (W_n n z - Z_raw z)
          have heq : Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z = a + b + c := by
            dsimp [a, b, c]; ring
          have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
            (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          have ha : ‖a‖ = ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ := norm_sub_rev _ _
          have hc : ‖c‖ = ‖W_n n z - Z_raw z‖ := by
            dsimp [c]; rw [norm_mul, norm_torusCharG, one_mul]
          rw [ha, hc] at hsq
          rw [heq]
          change ‖a + b + c‖ ^ 2 ≤
            3 * ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ ^ 2 + 3 * ‖b‖ ^ 2 +
            3 * ‖W_n n z - Z_raw z‖ ^ 2
          nlinarith [sq_nonneg (‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ - ‖b‖),
            sq_nonneg (‖b‖ - ‖W_n n z - Z_raw z‖),
            sq_nonneg (‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ - ‖W_n n z - Z_raw z‖)]
        have hWn_lp : MemLp (W_n n) 2 μat :=
          memLp_finsetSum (F_n n) fun u _ =>
            (((Gat.isGaussian.hasGaussianLaw_eval u).memLp_two).ofReal).const_mul _
        have hi1 : Integrable (fun z => ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ ^ 2) μat :=
          ((hWn_lp.comp_measurePreserving (Gat.T.mp v)).sub
            (hZraw_lp.comp_measurePreserving (Gat.T.mp v))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          |> fun h => by simpa using h
        have hi2 : Integrable (fun z => ‖W_n n (Gat.T.act v z) - torusChar v θ * W_n n z‖ ^ 2) μat :=
          ((hWn_lp.comp_measurePreserving (Gat.T.mp v)).sub
            (hWn_lp.const_mul (torusChar v θ))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          |> fun h => by simpa using h
        have hi3 : Integrable (fun z => ‖W_n n z - Z_raw z‖ ^ 2) μat :=
          (hWn_lp.sub hZraw_lp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          |> fun h => by simpa using h
        have hsh_eq : ∫ z, ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ ^ 2 ∂μat =
            ∫ z, ‖W_n n z - Z_raw z‖ ^ 2 ∂μat := by
          have hWn_m : Measurable (W_n n) := Finset.measurable_sum (F_n n) fun u _ =>
            measurable_const.mul (Complex.continuous_ofReal.measurable.comp (Gat.measurable_X u))
          have hmap := integral_map (Gat.T.mp v).measurable.aemeasurable
            (f := fun z => ‖W_n n z - Z_raw z‖ ^ 2)
            (by rw [(Gat.T.mp v).map_eq]
                exact (((hWn_m.sub hZraw_m).norm).pow_const 2).aestronglyMeasurable)
          rw [(Gat.T.mp v).map_eq] at hmap
          exact hmap.symm
        refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
          (((hi1.const_mul 3).add (hi2.const_mul 3)).add (hi3.const_mul 3))
          (Eventually.of_forall hpt3)).trans_eq ?_
        have hi12 : Integrable (fun z =>
            3 * ‖W_n n (Gat.T.act v z) - Z_raw (Gat.T.act v z)‖ ^ 2 +
            3 * ‖W_n n (Gat.T.act v z) - torusChar v θ * W_n n z‖ ^ 2) μat :=
          (hi1.const_mul 3).add (hi2.const_mul 3)
        dsimp only [Pi.add_apply]
        rw [integral_add hi12 (hi3.const_mul 3),
          integral_add (hi1.const_mul 3) (hi2.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul, hsh_eq]
      exact tendsto_nhds_unique tendsto_const_nhds hconst_tend
    have hint_f : Integrable (fun z => ‖Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z‖ ^ 2) μat := by
      have h := ((hZraw_lp.comp_measurePreserving (Gat.T.mp v)).sub
        (hZraw_lp.const_mul (torusChar v θ))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa using h
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) hint_f).mp hint0
    filter_upwards [hae0] with z hz
    have hnorm0 : ‖Z_raw (Gat.T.act v z) - torusChar v θ * Z_raw z‖ = 0 :=
      sq_eq_zero_iff.mp hz
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  -- Upgrade to an EVERYWHERE `Gat.T`-invariant conull set `Good`
  let Good : Set Xat :=
    ⋂ (u : Fin r → ℤ) (v : Fin r → ℤ),
      {z : Xat | Z_raw (Gat.T.act (u + v) z) = torusChar v θ * Z_raw (Gat.T.act u z)}
  have hGood_meas : MeasurableSet Good :=
    MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      measurableSet_eq_fun (hZraw_m.comp (Gat.T.mp (u + v)).measurable)
        (measurable_const.mul (hZraw_m.comp (Gat.T.mp u).measurable))
  have hGood_ae : ∀ᵐ z ∂μat, z ∈ Good := by
    simp only [Good, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [ae_all_iff]; intro u
    rw [ae_all_iff]; intro v
    filter_upwards [(Gat.T.mp u).quasiMeasurePreserving.ae_eq_comp (hae_cov v)] with z hz
    dsimp [Function.comp_apply] at hz
    rwa [← Gat.T.act_add, add_comm v u] at hz
  have hGood_inv : ∀ (w : Fin r → ℤ) (z : Xat), Gat.T.act w z ∈ Good ↔ z ∈ Good := by
    intro w z
    simp only [Good, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h u v
      have h1 := h (u - w) v
      rw [← Gat.T.act_add, ← Gat.T.act_add] at h1
      have ha : (u - w + v) + w = u + v := by abel
      have hb : (u - w) + w = u := by abel
      rwa [ha, hb] at h1
    · intro h u v
      have h1 := h (u + w) v
      rw [← Gat.T.act_add, ← Gat.T.act_add]
      have ha : (u + v) + w = (u + w) + v := by abel
      rwa [ha]
  let Z : Xat → ℂ := Good.indicator Z_raw
  have hZ_m : Measurable Z := hZraw_m.indicator hGood_meas
  have hZ_ae : Z =ᵐ[μat] Z_raw := by
    filter_upwards [hGood_ae] with z hz
    simp [Z, Set.indicator_of_mem hz]
  have hZ_lp : MemLp Z 2 μat := hZraw_lp.ae_eq hZ_ae.symm
  have hZ_cov : ∀ (v : Fin r → ℤ) (z : Xat), Z (Gat.T.act v z) = torusChar v θ * Z z := by
    intro v z
    dsimp [Z]
    by_cases hz : z ∈ Good
    · have hzv : Gat.T.act v z ∈ Good := (hGood_inv v z).mpr hz
      rw [Set.indicator_of_mem hzv, Set.indicator_of_mem hz]
      have h0v := Set.mem_iInter.mp (Set.mem_iInter.mp hz 0) v
      dsimp only [Set.mem_ofPred_eq] at h0v
      rwa [zero_add, Gat.T.act_zero] at h0v
    · have hzv : Gat.T.act v z ∉ Good := fun hm => hz ((hGood_inv v z).mp hm)
      rw [Set.indicator_of_notMem hzv, Set.indicator_of_notMem hz, mul_zero]
  have hZ_norm_inv : ∀ (v : Fin r → ℤ) (z : Xat), ‖Z (Gat.T.act v z)‖ = ‖Z z‖ := by
    intro v z
    rw [hZ_cov v z, norm_mul, norm_torusCharG, one_mul]
  let χ : Xat → ℂ := fun z => if Z z = 0 then 0 else Z z / (‖Z z‖ : ℂ)
  have hZ0_meas : MeasurableSet {z : Xat | Z z = 0} :=
    measurableSet_eq_fun hZ_m measurable_const
  have hχ_m : Measurable χ :=
    Measurable.ite hZ0_meas measurable_const
      (hZ_m.div (Complex.continuous_ofReal.measurable.comp hZ_m.norm))
  have hχ_b : ∀ z, ‖χ z‖ ≤ 1 := by
    intro z; dsimp [χ]
    by_cases hz : Z z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
  have hχ_cov : ∀ (v : Fin r → ℤ) (z : Xat), χ (Gat.T.act v z) = torusChar v θ * χ z := by
    intro v z; dsimp [χ]
    have hne : torusChar v θ ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_torusCharG]; exact one_ne_zero)
    rw [hZ_norm_inv v z, hZ_cov v z]
    by_cases hz : Z z = 0
    · simp [hz]
    · have hprod_ne : torusChar v θ * Z z ≠ 0 := mul_ne_zero hne hz
      simp only [hprod_ne, hz, ↓reduceIte, mul_div_assoc]
  have hZ_fac : ∀ z, Z z = (‖Z z‖ : ℂ) * χ z := by
    intro z; dsimp [χ]
    by_cases hz : Z z = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hne : (‖Z z‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      exact (mul_div_cancel₀ _ hne).symm
  have hZ_L2 : Tendsto (fun n => ∫ z, ‖gaussComplexComb Gat (F_n n) (γ_n n) z - Z z‖ ^ 2 ∂μat)
      atTop (𝓝 0) := by
    refine hZraw_L2.congr fun n => integral_congr_ae ?_
    filter_upwards [hZ_ae] with z hz using by rw [hz]
  exact ⟨Z, χ, F_n, γ_n, hZ_m, hZ_lp, hχ_m, hχ_b, hZ_norm_inv, hχ_cov, hZ_fac, hγ_L2, hZ_L2⟩

set_option maxHeartbeats 800000 in
/-- Every single Gaussian exponential `exp(I * gaussLinComb Gat F₀ t z)` on a purely atomic
stationary Gaussian action `Gat` lies in the `L^2(μat)`-closure of `InEigenSpan Gat.T`. -/
private lemma approx_gaussExp_by_eigenSpanG
    {r : ℕ} {Xat : Type*} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σat]
    (Gat : StationaryGaussianAction r Xat μat σat)
    {S : Set (Fin r → AddCircle (1 : ℝ))} (hS_cnt : S.Countable) (hσat_Sc : σat Sᶜ = 0)
    (F₀ : Finset (Fin r → ℤ)) (t : (Fin r → ℤ) → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f_eig : Xat → ℂ,
      InEigenSpan Gat.T f_eig ∧
      ∫ z, ‖Complex.exp (Complex.I * (gaussLinComb Gat F₀ t z : ℂ)) - f_eig z‖ ^ 2 ∂μat ≤
        ε ^ 2 := by
  let W : Xat → ℝ := gaussLinComb Gat F₀ t
  let Φ : (Fin r → AddCircle (1 : ℝ)) → ℂ := fun x => ∑ u ∈ F₀, (t u : ℂ) * torusChar u x
  have hΦ_m : Measurable Φ :=
    Finset.measurable_sum F₀ fun u _ => measurable_const.mul (continuous_torusCharG u).measurable
  let B_Φ : ℝ := ∑ u ∈ F₀, |t u|
  have hΦ_b : ∀ x, ‖Φ x‖ ≤ B_Φ := fun x =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
      rw [norm_mul, norm_torusCharG, mul_one, Complex.norm_real, Real.norm_eq_abs])
  -- Step 1: Pick a finite subset `A ⊆ S` capturing `Φ` within `ε / 3` in `L^2(σat)`
  have hex_A : ∃ A : Finset (Fin r → AddCircle (1 : ℝ)),
      ∫ x, ‖Φ x - (↑A : Set _).indicator Φ x‖ ^ 2 ∂σat ≤ (ε / 3) ^ 2 := by
    by_cases hSne : S.Nonempty
    · obtain ⟨e_S, he_S⟩ := hS_cnt.exists_eq_range hSne
      let A_m : ℕ → Finset (Fin r → AddCircle (1 : ℝ)) := fun m => (Finset.range m).image e_S
      have htend0 : Tendsto (fun m =>
          ∫ x, ‖Φ x - (↑(A_m m) : Set _).indicator Φ x‖ ^ 2 ∂σat) atTop (𝓝 0) := by
        have hzero : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂σat := by simp
        rw [hzero]
        refine tendsto_integral_of_dominated_convergence (fun _ => B_Φ ^ 2)
          (fun m => (((hΦ_m.sub (hΦ_m.indicator (A_m m).measurableSet)).norm).pow_const 2).aestronglyMeasurable)
          (integrable_const (B_Φ ^ 2))
          (fun m => Eventually.of_forall fun x => ?_) ?_
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ A_m m
          · simp [hx, sq_nonneg B_Φ]
          · simp only [Finset.mem_coe, hx, not_false_eq_true, Set.indicator_of_notMem, sub_zero]
            exact pow_le_pow_left₀ (norm_nonneg _) (hΦ_b x) 2
        · filter_upwards [ae_iff.mpr hσat_Sc] with x hxS
          rw [he_S] at hxS
          rcases hxS with ⟨j, rfl⟩
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨j + 1, fun m hm => ?_⟩)
          have hmem : e_S j ∈ A_m m :=
            Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
          simp [hmem]
      obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htend0 ((ε / 3) ^ 2) (by positivity)
      refine ⟨A_m m₀, ?_⟩
      have h := hm₀ m₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h.le
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      rw [Set.compl_empty] at hσat_Sc
      have hσ0 : σat = 0 := Measure.measure_univ_eq_zero.mp hσat_Sc
      refine ⟨∅, ?_⟩
      rw [hσ0, integral_zero_measure]
      positivity
  rcases hex_A with ⟨A, hA_L2⟩
  -- Step 2: Construct `Z_A = ∑ θ ∈ A, Φ θ * Z_θ` and bound `∫ ‖exp(I*W) - exp(I*W_A)‖^2 ≤ (ε/3)^2`
  choose Z_θ χ_θ F_θ γ_θ hZθ_m hZθ_lp hχθ_m hχθ_b hZθ_ninv hχθ_cov hZθ_fac hγθ_L2 hZθ_L2
    using fun θ : Fin r → AddCircle (1 : ℝ) => exists_atomic_eigenmodeG Gat θ
  let Z_A : Xat → ℂ := fun z => ∑ θ ∈ A, Φ θ * Z_θ θ z
  let W_A : Xat → ℝ := fun z => (Z_A z).re
  have hZA_m : Measurable Z_A :=
    Finset.measurable_sum A fun θ _ => measurable_const.mul (hZθ_m θ)
  have hWA_m : Measurable W_A := Complex.continuous_re.measurable.comp hZA_m
  have hW_WA_L2 : ∫ z, (W z - W_A z) ^ 2 ∂μat ≤ (ε / 3) ^ 2 := by
    -- Approximate `Z_A` by `W_A_n := ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n)`
    have hZA_diff_eq :
        ∫ z, ‖(W z : ℂ) - Z_A z‖ ^ 2 ∂μat =
          ∫ x, ‖Φ x - (↑A : Set _).indicator Φ x‖ ^ 2 ∂σat := by
      let F_tot : ℕ → Finset (Fin r → ℤ) := fun n => F₀ ∪ A.biUnion (fun θ => F_θ θ n)
      let γ_tot : ℕ → (Fin r → ℤ) → ℂ := fun n u =>
        (if u ∈ F₀ then (t u : ℂ) else 0) -
          ∑ θ ∈ A, if u ∈ F_θ θ n then Φ θ * γ_θ θ n u else 0
      have hcomb_eq : ∀ n z,
          gaussComplexComb Gat (F_tot n) (γ_tot n) z =
            (W z : ℂ) - ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z := by
        intro n z
        dsimp [gaussComplexComb, γ_tot, W, gaussLinComb]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Complex.ofReal_sum]
          simp_rw [Complex.ofReal_mul, ite_zero_mul]
          exact sum_ite_subsetG Finset.subset_union_left _
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ hθ => ?_
          rw [Finset.mul_sum]
          simp_rw [ite_zero_mul]
          refine (sum_ite_subsetG
            (Finset.Subset.trans (Finset.subset_biUnion_of_mem (fun θ' => F_θ θ' n) hθ)
              Finset.subset_union_right) _).trans ?_
          exact Finset.sum_congr rfl fun _ _ => by ring
      have htrig_eq : ∀ n x,
          (∑ u ∈ F_tot n, γ_tot n u * torusChar u x) =
            Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x) := by
        intro n x
        dsimp [γ_tot]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib]
        congr 1
        · dsimp [Φ]
          simp_rw [ite_zero_mul]
          exact sum_ite_subsetG Finset.subset_union_left _
        · simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun θ hθ => ?_
          rw [Finset.mul_sum]
          simp_rw [ite_zero_mul]
          refine (sum_ite_subsetG
            (Finset.Subset.trans (Finset.subset_biUnion_of_mem (fun θ' => F_θ θ' n) hθ)
              Finset.subset_union_right) _).trans ?_
          exact Finset.sum_congr rfl fun _ _ => by ring
      have hiso_n : ∀ n,
          ∫ z, ‖(W z : ℂ) - ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z‖ ^ 2 ∂μat =
          ∫ x, ‖Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)‖ ^ 2 ∂σat := by
        intro n
        simp_rw [← hcomb_eq n, ← htrig_eq n]
        exact gaussComplexComb_norm_sq_eqG Gat (F_tot n) (γ_tot n)
      -- Both LHS and RHS of `hiso_n` converge in `Lp ℂ 2` norm squared!
      have hW_c_lp : MemLp (fun z => (W z : ℂ)) 2 μat :=
        ((hasGaussianLaw_gaussLinComb Gat F₀ t).memLp_two).ofReal
      have hZA_lp : MemLp Z_A 2 μat :=
        memLp_finsetSum A fun θ _ => (hZθ_lp θ).const_mul (Φ θ)
      have hgc_lp : ∀ n θ, MemLp (gaussComplexComb Gat (F_θ θ n) (γ_θ θ n)) 2 μat := fun n θ => by
        unfold gaussComplexComb
        exact memLp_finsetSum (F_θ θ n) fun u _ =>
          (((Gat.isGaussian.hasGaussianLaw_eval u).memLp_two).ofReal).const_mul (γ_θ θ n u)
      have hcomb_n_lp : ∀ n,
          MemLp (fun z => (W z : ℂ) -
            ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z) 2 μat := fun n =>
        hW_c_lp.sub (memLp_finsetSum A fun θ _ => (hgc_lp n θ).const_mul (Φ θ))
      have hlhs_tend : Tendsto
          (fun n => ∫ z, ‖(W z : ℂ) -
            ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z‖ ^ 2 ∂μat)
          atTop (𝓝 (∫ z, ‖(W z : ℂ) - Z_A z‖ ^ 2 ∂μat)) := by
        have hdiff_L2 : Tendsto (fun n =>
            ∫ z, ‖((W z : ℂ) - ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z) -
              ((W z : ℂ) - Z_A z)‖ ^ 2 ∂μat) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
            (by
              simpa using (tendsto_finsetSum A fun θ _ =>
                (hZθ_L2 θ).const_mul (‖Φ θ‖ ^ 2)).const_mul (A.card : ℝ))
          have hpt : ∀ z,
              ‖((W z : ℂ) - ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z) -
                ((W z : ℂ) - Z_A z)‖ ^ 2 ≤
                (A.card : ℝ) * ∑ θ ∈ A, ‖Φ θ‖ ^ 2 *
                  ‖gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z - Z_θ θ z‖ ^ 2 := by
            intro z
            have heq : ((W z : ℂ) - ∑ θ ∈ A, Φ θ * gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z) -
                ((W z : ℂ) - Z_A z) =
                ∑ θ ∈ A, Φ θ * (Z_θ θ z - gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z) := by
              dsimp [Z_A]; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [heq]
            refine (norm_finset_sum_sq_leG A _).trans_eq ?_
            congr 1; refine Finset.sum_congr rfl fun θ _ => ?_
            rw [norm_mul, mul_pow, norm_sub_rev]
          have hint_θ : ∀ θ,
              Integrable (fun z => ‖gaussComplexComb Gat (F_θ θ n) (γ_θ θ n) z - Z_θ θ z‖ ^ 2) μat := by
            intro θ
            have h1 := ((hgc_lp n θ).sub (hZθ_lp θ)).integrable_norm_rpow
              two_ne_zero ENNReal.ofNat_ne_top
            simpa using h1
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            ((integrable_finsetSum A fun θ _ => (hint_θ θ).const_mul _).const_mul _)
            (Eventually.of_forall hpt)).trans_eq ?_
          rw [integral_const_mul, integral_finsetSum A fun θ _ => (hint_θ θ).const_mul _]
          congr 1; exact Finset.sum_congr rfl fun θ _ => integral_const_mul _ _
        have h1 := tendsto_integral_mul_conj_of_L2_tendsto_complexG
          hcomb_n_lp hcomb_n_lp (hW_c_lp.sub hZA_lp) (hW_c_lp.sub hZA_lp) hdiff_L2 hdiff_L2
        have hre_t := (Complex.continuous_re.tendsto _).comp h1
        have hnorm_re : ∀ (f : Xat → ℂ),
            (∫ z, f z * starRingEnd ℂ (f z) ∂μat).re = ∫ z, ‖f z‖ ^ 2 ∂μat := fun f => by
          have hp : ∀ z, f z * starRingEnd ℂ (f z) = ((‖f z‖ ^ 2 : ℝ) : ℂ) :=
            fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [hp]; rw [integral_complex_ofReal, Complex.ofReal_re]
        rw [hnorm_re] at hre_t
        exact hre_t.congr fun n => hnorm_re _
      have hΦ_lp : MemLp Φ 2 σat :=
        (memLp_top_of_bound hΦ_m.aestronglyMeasurable (max B_Φ 0)
          (Eventually.of_forall fun x => (hΦ_b x).trans (le_max_left _ _))).mono_exponent le_top
      have hAΦ_lp : MemLp ((↑A : Set _).indicator Φ) 2 σat :=
        MemLp.indicator A.measurableSet.nullMeasurableSet hΦ_lp
      have htrig_θ_lp : ∀ n θ,
          MemLp (fun x => ∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x) 2 σat := fun n θ =>
        memLp_finsetSum (F_θ θ n) fun u _ =>
          ((memLp_top_of_bound (continuous_torusCharG u).measurable.aestronglyMeasurable 1
            (Eventually.of_forall fun x => (norm_torusCharG u x).le)).mono_exponent le_top).const_mul _
      have htrig_n_lp : ∀ n,
          MemLp (fun x => Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)) 2 σat :=
        fun n => hΦ_lp.sub (memLp_finsetSum A fun θ _ => (htrig_θ_lp n θ).const_mul (Φ θ))
      have hrhs_tend : Tendsto
          (fun n => ∫ x, ‖Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)‖ ^ 2 ∂σat)
          atTop (𝓝 (∫ x, ‖Φ x - (↑A : Set _).indicator Φ x‖ ^ 2 ∂σat)) := by
        have hind_sum : ∀ x, (↑A : Set _).indicator Φ x =
            ∑ θ ∈ A, Φ θ * ({θ} : Set _).indicator (fun _ => (1 : ℂ)) x := by
          intro x
          by_cases hx : x ∈ A
          · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Finset.sum_eq_single x]
            · simp
            · intro θ _ hne
              rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne.symm), mul_zero]
            · intro hnot; exact absurd hx hnot
          · rw [Set.indicator_of_notMem (by simpa using hx)]
            symm
            refine Finset.sum_eq_zero fun θ hθ => ?_
            have hne : x ≠ θ := fun h => hx (h ▸ hθ)
            rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hne), mul_zero]
        have hdiff_L2 : Tendsto (fun n =>
            ∫ x, ‖(Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)) -
              (Φ x - (↑A : Set _).indicator Φ x)‖ ^ 2 ∂σat) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
            (by
              have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
                  (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).pow 2
              have h2 : Tendsto (fun n : ℕ => (A.card : ℝ) *
                  ∑ θ ∈ A, ‖Φ θ‖ ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 0) := by
                simpa using (tendsto_finsetSum A fun θ _ =>
                  h1.const_mul (‖Φ θ‖ ^ 2)).const_mul (A.card : ℝ)
              exact h2)
          have hpt : ∀ x,
              ‖(Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)) -
                (Φ x - (↑A : Set _).indicator Φ x)‖ ^ 2 ≤
                (A.card : ℝ) * ∑ θ ∈ A, ‖Φ θ‖ ^ 2 *
                  ‖({θ} : Set _).indicator (fun _ => (1 : ℂ)) x -
                    ∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x‖ ^ 2 := by
            intro x
            have heq : (Φ x - ∑ θ ∈ A, Φ θ * (∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x)) -
                (Φ x - (↑A : Set _).indicator Φ x) =
                ∑ θ ∈ A, Φ θ * (({θ} : Set _).indicator (fun _ => (1 : ℂ)) x -
                  ∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x) := by
              rw [sub_sub_sub_cancel_left, hind_sum x, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [heq]
            refine (norm_finset_sum_sq_leG A _).trans_eq ?_
            congr 1; refine Finset.sum_congr rfl fun θ _ => ?_
            rw [norm_mul, mul_pow]
          have hint_θ : ∀ θ, Integrable (fun x =>
              ‖({θ} : Set _).indicator (fun _ => (1 : ℂ)) x -
                ∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x‖ ^ 2) σat := by
            intro θ
            let Bn := 1 + ∑ u ∈ F_θ θ n, ‖γ_θ θ n u‖
            refine Integrable.of_bound
              (((((measurable_const.indicator (measurableSet_singleton θ)).sub
                (Finset.measurable_sum (F_θ θ n) fun u _ =>
                  measurable_const.mul (continuous_torusCharG u).measurable)).norm).pow_const 2)).aestronglyMeasurable
              (Bn ^ 2) (Eventually.of_forall fun x => ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have h1 : ‖({θ} : Set _).indicator (fun _ => (1 : ℂ)) x -
                ∑ u ∈ F_θ θ n, γ_θ θ n u * torusChar u x‖ ≤ Bn := by
              refine (norm_sub_le _ _).trans (add_le_add (by by_cases hx : x = θ <;> simp [hx]) ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
              rw [norm_mul, norm_torusCharG, mul_one]
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            ((integrable_finsetSum A fun θ _ => (hint_θ θ).const_mul _).const_mul _)
            (Eventually.of_forall hpt)).trans ?_
          rw [integral_const_mul, integral_finsetSum A fun θ _ => (hint_θ θ).const_mul _]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => ?_) (Nat.cast_nonneg _)
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hγθ_L2 θ n) (sq_nonneg _)
        have h1 := tendsto_integral_mul_conj_of_L2_tendsto_complexG
          htrig_n_lp htrig_n_lp (hΦ_lp.sub hAΦ_lp) (hΦ_lp.sub hAΦ_lp) hdiff_L2 hdiff_L2
        have hre_t := (Complex.continuous_re.tendsto _).comp h1
        have hnorm_re : ∀ (f : (Fin r → AddCircle (1 : ℝ)) → ℂ),
            (∫ x, f x * starRingEnd ℂ (f x) ∂σat).re = ∫ x, ‖f x‖ ^ 2 ∂σat := fun f => by
          have hp : ∀ x, f x * starRingEnd ℂ (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
            fun x => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [hp]; rw [integral_complex_ofReal, Complex.ofReal_re]
        rw [hnorm_re] at hre_t
        exact hre_t.congr fun n => hnorm_re _
      simp_rw [hiso_n] at hlhs_tend
      exact tendsto_nhds_unique hlhs_tend hrhs_tend
    have hW_c_lp2 : MemLp (fun z => (W z : ℂ)) 2 μat :=
      ((hasGaussianLaw_gaussLinComb Gat F₀ t).memLp_two).ofReal
    have hZA_lp2 : MemLp Z_A 2 μat :=
      memLp_finsetSum A fun θ _ => (hZθ_lp θ).const_mul (Φ θ)
    have hW_ZA_int : Integrable (fun z => ‖(W z : ℂ) - Z_A z‖ ^ 2) μat := by
      have h := (hW_c_lp2.sub hZA_lp2).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      simpa using h
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      hW_ZA_int (Eventually.of_forall fun z => ?_)).trans (hZA_diff_eq ▸ hA_L2)
    dsimp only [W_A]
    have hre_le : |W z - (Z_A z).re| ≤ ‖(W z : ℂ) - Z_A z‖ := by
      simpa using Complex.abs_re_le_norm ((W z : ℂ) - Z_A z)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hre_le 2
  have hexp_W_WA :
      ∫ z, ‖Complex.exp (Complex.I * (W z : ℂ)) -
        Complex.exp (Complex.I * (W_A z : ℂ))‖ ^ 2 ∂μat ≤ (ε / 3) ^ 2 := by
    have hZA_lp3 : MemLp Z_A 2 μat :=
      memLp_finsetSum A fun θ _ => (hZθ_lp θ).const_mul (Φ θ)
    have hWA_lp3 : MemLp W_A 2 μat :=
      hZA_lp3.norm.mono' hWA_m.aestronglyMeasurable
        (Eventually.of_forall fun z => by
          simpa [W_A, Real.norm_eq_abs] using Complex.abs_re_le_norm (Z_A z))
    have hW_WA_int : Integrable (fun z => (W z - W_A z) ^ 2) μat :=
      ((hasGaussianLaw_gaussLinComb Gat F₀ t).memLp_two.sub hWA_lp3).integrable_sq
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      hW_WA_int (Eventually.of_forall fun z => ?_)).trans hW_WA_L2
    dsimp only
    have hlip : ‖Complex.exp (Complex.I * (W z : ℂ)) -
        Complex.exp (Complex.I * (W_A z : ℂ))‖ ≤ |W z - W_A z| := by
      have hfac : Complex.exp (Complex.I * (W z : ℂ)) -
          Complex.exp (Complex.I * (W_A z : ℂ)) =
          Complex.exp (Complex.I * (W_A z : ℂ)) *
            (Complex.exp (((W z - W_A z : ℝ) : ℂ) * Complex.I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hfac, norm_mul, mul_comm Complex.I (W_A z : ℂ),
        Complex.norm_exp_ofReal_mul_I, one_mul]
      simpa [mul_comm, Real.norm_eq_abs] using
        Real.norm_exp_I_mul_ofReal_sub_one_le (x := W z - W_A z)
    simpa only [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
  -- Step 3: Truncate on `Gat.T`-invariant set `Ω_R = {z | ∀ θ ∈ A, ‖Z_θ θ z‖ ≤ R}`
  let Ω_R : ℕ → Set Xat := fun R => ⋂ θ ∈ A, {z : Xat | ‖Z_θ θ z‖ ≤ (R : ℝ)}
  have hΩR_meas : ∀ R, MeasurableSet (Ω_R R) := fun R =>
    MeasurableSet.biInter A.countable_toSet fun θ _ =>
      measurableSet_le (hZθ_m θ).norm measurable_const
  have hΩR_inv : ∀ R (v : Fin r → ℤ) (z : Xat), Gat.T.act v z ∈ Ω_R R ↔ z ∈ Ω_R R := by
    intro R v z
    simp only [Ω_R, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun θ => forall_congr' fun _ => ?_
    rw [hZθ_ninv θ v z]
  have htrunc_tend : Tendsto (fun R : ℕ =>
      ∫ z, ‖Complex.exp (Complex.I * (W_A z : ℂ)) -
        (Ω_R R).indicator (fun _ => (1 : ℂ)) z *
          Complex.exp (Complex.I * (W_A z : ℂ))‖ ^ 2 ∂μat) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _z, (0 : ℝ) ∂μat := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun R =>
        have hm1 : Measurable (fun z => Complex.exp (Complex.I * (W_A z : ℂ))) :=
          Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hWA_m))
        (((hm1.sub ((measurable_const.indicator (hΩR_meas R)).mul hm1)).norm).pow_const 2).aestronglyMeasurable)
      (integrable_const 1)
      (fun R => Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hz : z ∈ Ω_R R
        · simp [hz]
        · simp [hz, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun z => ?_)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Nat.ceil (∑ θ ∈ A, ‖Z_θ θ z‖), fun R hR => ?_⟩)
    have hzR : z ∈ Ω_R R := by
      simp only [Ω_R, Set.mem_iInter, Set.mem_ofPred_eq]
      intro θ hθ
      have h1 : ‖Z_θ θ z‖ ≤ ∑ θ' ∈ A, ‖Z_θ θ' z‖ :=
        Finset.single_le_sum (f := fun θ' => ‖Z_θ θ' z‖) (fun _ _ => norm_nonneg _) hθ
      exact h1.trans ((Nat.le_ceil _).trans (by exact_mod_cast hR))
    simp [hzR]
  obtain ⟨R, hR_lt⟩ := Metric.tendsto_atTop.mp htrunc_tend ((ε / 3) ^ 2) (by positivity)
  have htrunc_L2 : ∫ z, ‖Complex.exp (Complex.I * (W_A z : ℂ)) -
      (Ω_R R).indicator (fun _ => (1 : ℂ)) z *
        Complex.exp (Complex.I * (W_A z : ℂ))‖ ^ 2 ∂μat ≤ (ε / 3) ^ 2 := by
    have h := hR_lt R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h.le
  -- Step 4: Taylor partial sums of `(Ω_R R).indicator 1 * exp(I * W_A)` belong to `InEigenSpan Gat.T`
  let ind_R : Xat → ℂ := (Ω_R R).indicator (fun _ => (1 : ℂ))
  have hindR_eig : InEigenSpan Gat.T ind_R :=
    inEigenSpan_invG Gat.T (measurable_const.indicator (hΩR_meas R)) 1 zero_le_one
      (fun z => by dsimp [ind_R]; by_cases hz : z ∈ Ω_R R <;> simp [hz])
      (fun v z => by
        dsimp [ind_R]
        by_cases hz : z ∈ Ω_R R
        · simp [hz, (hΩR_inv R v z).mpr hz]
        · have hzv : Gat.T.act v z ∉ Ω_R R := fun hm => hz ((hΩR_inv R v z).mp hm)
          simp [hz, hzv])
  let U_R : Xat → ℂ := fun z => Complex.I * (ind_R z * (W_A z : ℂ))
  have hUR_eig : InEigenSpan Gat.T U_R := by
    have hpt_UR : ∀ z, ind_R z * (W_A z : ℂ) =
        (∑ θ ∈ A, ((1 / 2 : ℂ) * Φ θ) *
          (((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) * χ_θ θ z)) +
        (∑ θ ∈ A, ((1 / 2 : ℂ) * starRingEnd ℂ (Φ θ)) *
          (((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) *
            starRingEnd ℂ (χ_θ θ z))) := by
      intro z
      have hre_ZA : (W_A z : ℂ) = (1 / 2 : ℂ) * (Z_A z + starRingEnd ℂ (Z_A z)) := by
        dsimp [W_A]; apply Complex.ext <;> simp <;> ring
      rw [hre_ZA]
      dsimp [Z_A, ind_R]
      rw [map_sum]
      by_cases hz : z ∈ Ω_R R
      · simp only [Set.indicator_of_mem hz, one_mul, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun θ _ => ?_
          conv_lhs => rw [hZθ_fac θ z]
          ring
        · refine Finset.sum_congr rfl fun θ _ => ?_
          conv_lhs => rw [hZθ_fac θ z, map_mul, map_mul, Complex.conj_ofReal]
          ring
      · simp [Set.indicator_of_notMem hz]
    have hfn_eq : (fun z => ind_R z * (W_A z : ℂ)) = fun z =>
        (∑ θ ∈ A, ((1 / 2 : ℂ) * Φ θ) *
          (((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) * χ_θ θ z)) +
        (∑ θ ∈ A, ((1 / 2 : ℂ) * starRingEnd ℂ (Φ θ)) *
          (((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) *
            starRingEnd ℂ (χ_θ θ z))) := funext hpt_UR
    refine inEigenSpan_smulG Gat.T Complex.I ?_
    rw [hfn_eq]
    refine inEigenSpan_addG Gat.T
      (inEigenSpan_finset_sumG Gat.T A _ fun θ hθ => inEigenSpan_smulG Gat.T _ ?_)
      (inEigenSpan_finset_sumG Gat.T A _ fun θ hθ => inEigenSpan_smulG Gat.T _ ?_)
    · refine ⟨1, fun _ => 1, fun _ z => ((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) * χ_θ θ z,
        fun _ => ⟨_, χ_θ θ, θ, R, Nat.cast_nonneg R,
          (Complex.continuous_ofReal.measurable.comp (hZθ_m θ).norm).indicator (hΩR_meas R),
          fun z => by
            by_cases hz : z ∈ Ω_R R
            · rw [Set.indicator_of_mem hz]
              dsimp only [Function.comp_apply]
              rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              exact Set.mem_iInter.mp (Set.mem_iInter.mp hz θ) hθ
            · simp [Set.indicator_of_notMem hz],
          fun v z => by
            by_cases hz : z ∈ Ω_R R
            · rw [Set.indicator_of_mem ((hΩR_inv R v z).mpr hz), Set.indicator_of_mem hz]
              dsimp only [Function.comp_apply]
              rw [hZθ_ninv θ v z]
            · have hzv : Gat.T.act v z ∉ Ω_R R := fun hm => hz ((hΩR_inv R v z).mp hm)
              simp [Set.indicator_of_notMem hzv, Set.indicator_of_notMem hz],
          hχθ_m θ, hχθ_b θ, hχθ_cov θ, rfl⟩,
        by ext z; simp⟩
    · refine ⟨1, fun _ => 1,
        fun _ z => ((Ω_R R).indicator (fun z' => (‖Z_θ θ z'‖ : ℂ)) z) * starRingEnd ℂ (χ_θ θ z),
        fun _ => ⟨_, fun z => starRingEnd ℂ (χ_θ θ z), -θ, R, Nat.cast_nonneg R,
          (Complex.continuous_ofReal.measurable.comp (hZθ_m θ).norm).indicator (hΩR_meas R),
          fun z => by
            by_cases hz : z ∈ Ω_R R
            · rw [Set.indicator_of_mem hz]
              dsimp only [Function.comp_apply]
              rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
              exact Set.mem_iInter.mp (Set.mem_iInter.mp hz θ) hθ
            · simp [Set.indicator_of_notMem hz],
          fun v z => by
            by_cases hz : z ∈ Ω_R R
            · rw [Set.indicator_of_mem ((hΩR_inv R v z).mpr hz), Set.indicator_of_mem hz]
              dsimp only [Function.comp_apply]
              rw [hZθ_ninv θ v z]
            · have hzv : Gat.T.act v z ∉ Ω_R R := fun hm => hz ((hΩR_inv R v z).mp hm)
              simp [Set.indicator_of_notMem hzv, Set.indicator_of_notMem hz],
          Complex.continuous_conj.measurable.comp (hχθ_m θ),
          fun z => by rw [RCLike.norm_conj]; exact hχθ_b θ z,
          fun v z => by dsimp; rw [hχθ_cov θ v z, map_mul, ← torusChar_neg_argG],
          rfl⟩,
        by ext z; simp⟩
  let B_R : ℝ := (∑ θ ∈ A, ‖Φ θ‖) * (R : ℝ)
  have hBR_nn : 0 ≤ B_R := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg R)
  have hUR_b : ∀ z, ‖U_R z‖ ≤ B_R := by
    intro z
    dsimp [U_R, ind_R]
    rw [norm_mul, Complex.norm_I, one_mul]
    by_cases hz : z ∈ Ω_R R
    · rw [Set.indicator_of_mem hz, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm (Z_A z)).trans ?_
      dsimp [Z_A, B_R]
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun θ hθ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (Set.mem_iInter.mp (Set.mem_iInter.mp hz θ) hθ) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz, zero_mul, norm_zero]; exact hBR_nn
  let E_D : ℕ → Xat → ℂ := fun D z =>
    ind_R z * ∑ d ∈ Finset.range D, ((Nat.factorial d : ℂ)⁻¹) * (U_R z) ^ d
  have hED_eig : ∀ D, InEigenSpan Gat.T (E_D D) := fun D =>
    inEigenSpan_mulG Gat.T hindR_eig
      (inEigenSpan_finset_sumG Gat.T (Finset.range D) _ fun d _ =>
        inEigenSpan_smulG Gat.T _ (inEigenSpan_powG Gat.T hUR_eig d))
  have htaylor_tend : Tendsto (fun D : ℕ =>
      ∫ z, ‖ind_R z * Complex.exp (Complex.I * (W_A z : ℂ)) - E_D D z‖ ^ 2 ∂μat)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _z, (0 : ℝ) ∂μat := by simp
    rw [hzero]
    let M_exp : ℝ := 1 + Real.exp B_R
    refine tendsto_integral_of_dominated_convergence (fun _ => M_exp ^ 2)
      (fun D =>
        have hm1 : Measurable (fun z => ind_R z * Complex.exp (Complex.I * (W_A z : ℂ))) :=
          (measurable_const.indicator (hΩR_meas R)).mul
            (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hWA_m)))
        have hm2 : Measurable (E_D D) := (inEigenSpan_meas_bddG Gat.T (hED_eig D)).1
        (((hm1.sub hm2).norm).pow_const 2).aestronglyMeasurable)
      (integrable_const (M_exp ^ 2))
      (fun D => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖ind_R z * Complex.exp (Complex.I * (W_A z : ℂ)) - E_D D z‖ ≤ M_exp := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
          dsimp [ind_R]; by_cases hz : z ∈ Ω_R R <;> simp [hz]
        · dsimp [E_D, ind_R]
          rw [norm_mul]
          have hind1 : ‖(Ω_R R).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
            by_cases hz : z ∈ Ω_R R <;> simp [hz]
          have hsum_le : ‖∑ d ∈ Finset.range D, ((Nat.factorial d : ℂ)⁻¹) * (U_R z) ^ d‖ ≤
              Real.exp B_R := by
            refine (norm_sum_le _ _).trans ?_
            have hle_B : ∑ d ∈ Finset.range D, ‖((Nat.factorial d : ℂ)⁻¹) * (U_R z) ^ d‖ ≤
                ∑ d ∈ Finset.range D, B_R ^ d / (Nat.factorial d : ℝ) := by
              refine Finset.sum_le_sum fun d _ => ?_
              rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hUR_b z) d) (Nat.cast_nonneg _)
            have hhas : HasSum (fun d : ℕ => B_R ^ d / (Nat.factorial d : ℝ)) (Real.exp B_R) := by
              rw [Real.exp_eq_exp_ℝ]
              exact NormedSpace.expSeries_div_hasSum_exp B_R
            exact hle_B.trans (sum_le_hasSum (Finset.range D) (fun d _ => by positivity) hhas)
          calc ‖(Ω_R R).indicator (fun _ => (1 : ℂ)) z‖ * _
            _ ≤ 1 * Real.exp B_R :=
                mul_le_mul hind1 hsum_le (norm_nonneg _) zero_le_one
            _ = Real.exp B_R := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · dsimp [E_D, ind_R, U_R]
      by_cases hz : z ∈ Ω_R R
      · simp only [Set.indicator_of_mem hz, one_mul]
        have hhas : HasSum (fun d : ℕ => ((Complex.I * (W_A z : ℂ)) ^ d) / (Nat.factorial d : ℂ))
            (Complex.exp (Complex.I * (W_A z : ℂ))) := by
          rw [Complex.exp_eq_exp_ℂ]
          exact NormedSpace.expSeries_div_hasSum_exp (Complex.I * (W_A z : ℂ))
        have ht := hhas.tendsto_sum_nat
        have ht_sub : Tendsto (fun D : ℕ =>
            ‖Complex.exp (Complex.I * (W_A z : ℂ)) -
              ∑ d ∈ Finset.range D,
                ((Nat.factorial d : ℂ)⁻¹) * (Complex.I * (W_A z : ℂ)) ^ d‖ ^ 2)
            atTop (𝓝 0) := by
          have h1 := tendsto_iff_norm_sub_tendsto_zero.mp ht
          have h2 : Tendsto (fun D : ℕ =>
              ‖Complex.exp (Complex.I * (W_A z : ℂ)) -
                ∑ d ∈ Finset.range D,
                  ((Complex.I * (W_A z : ℂ)) ^ d) / (Nat.factorial d : ℂ)‖ ^ 2)
              atTop (𝓝 0) := by
            simpa [norm_sub_rev] using (h1.pow 2)
          refine h2.congr fun D => ?_
          congr 2; congr 1
          exact Finset.sum_congr rfl fun d _ => div_eq_inv_mul _ _
        exact ht_sub
      · simp [Set.indicator_of_notMem hz]
  obtain ⟨D, hD_lt⟩ := Metric.tendsto_atTop.mp htaylor_tend ((ε / 3) ^ 2) (by positivity)
  have htaylor_L2 : ∫ z, ‖ind_R z * Complex.exp (Complex.I * (W_A z : ℂ)) - E_D D z‖ ^ 2 ∂μat ≤
      (ε / 3) ^ 2 := by
    have h := hD_lt D le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
    exact h.le
  -- Wait: combine the 3 `L^2` distances `≤ ε / 3` via triangle inequality in `Lp ℂ 2 μat`!
  refine ⟨E_D D, hED_eig D, ?_⟩
  have hm_eW : Measurable (fun z => Complex.exp (Complex.I * (W z : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_gaussLinComb Gat F₀ t)))
  have hm_eWA : Measurable (fun z => Complex.exp (Complex.I * (W_A z : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hWA_m))
  have hm_tr : Measurable (fun z => ind_R z * Complex.exp (Complex.I * (W_A z : ℂ))) :=
    (measurable_const.indicator (hΩR_meas R)).mul hm_eWA
  obtain ⟨hm_ED, B_ED, _, hB_ED⟩ := inEigenSpan_meas_bddG Gat.T (hED_eig D)
  have hlp1 : MemLp (fun z => Complex.exp (Complex.I * (W z : ℂ))) 2 μat :=
    (memLp_top_of_bound hm_eW.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  have hlp2 : MemLp (fun z => Complex.exp (Complex.I * (W_A z : ℂ))) 2 μat :=
    (memLp_top_of_bound hm_eWA.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  have hlp3 : MemLp (fun z => ind_R z * Complex.exp (Complex.I * (W_A z : ℂ))) 2 μat :=
    (memLp_top_of_bound hm_tr.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        dsimp [ind_R]; by_cases hz : z ∈ Ω_R R <;> simp [hz])).mono_exponent le_top
  have hlp4 : MemLp (E_D D) 2 μat :=
    (memLp_top_of_bound hm_ED.aestronglyMeasurable B_ED
      (Eventually.of_forall hB_ED)).mono_exponent le_top
  have hnorm_sq_toLp : ∀ {f₁ f₂ : Xat → ℂ} (h₁ : MemLp f₁ 2 μat) (h₂ : MemLp f₂ 2 μat),
      ‖h₁.toLp f₁ - h₂.toLp f₂‖ ^ 2 = ∫ z, ‖f₁ z - f₂ z‖ ^ 2 ∂μat := by
    intro f₁ f₂ h₁ h₂
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μat)
      (h₁.toLp f₁ - h₂.toLp f₂) (h₁.toLp f₁ - h₂.toLp f₂)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    change (∫ z, inner ℂ (((h₁.toLp f₁ - h₂.toLp f₂ : Lp ℂ 2 μat) : Xat → ℂ) z)
      (((h₁.toLp f₁ - h₂.toLp f₂ : Lp ℂ 2 μat) : Xat → ℂ) z) ∂μat).re = _
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h₁.toLp f₁) (h₂.toLp f₂), h₁.coeFn_toLp, h₂.coeFn_toLp]
      with z hs ha hb
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hs, Pi.sub_apply, ha, hb, RCLike.inner_apply, Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hnorm_sq_toLp hlp1 hlp4]
  have hn12 : ‖hlp1.toLp _ - hlp2.toLp _‖ ≤ ε / 3 :=
    le_of_sq_le_sqG (by positivity) ((hnorm_sq_toLp hlp1 hlp2).trans_le hexp_W_WA)
  have hn23 : ‖hlp2.toLp _ - hlp3.toLp _‖ ≤ ε / 3 :=
    le_of_sq_le_sqG (by positivity) ((hnorm_sq_toLp hlp2 hlp3).trans_le htrunc_L2)
  have hn34 : ‖hlp3.toLp _ - hlp4.toLp _‖ ≤ ε / 3 :=
    le_of_sq_le_sqG (by positivity) ((hnorm_sq_toLp hlp3 hlp4).trans_le htaylor_L2)
  have htot : ‖hlp1.toLp _ - hlp4.toLp _‖ ≤ ε := by
    have heq : hlp1.toLp _ - hlp4.toLp _ =
        (hlp1.toLp _ - hlp2.toLp _) + (hlp2.toLp _ - hlp3.toLp _) +
          (hlp3.toLp _ - hlp4.toLp _) := by abel
    rw [heq]
    have htri : ‖(hlp1.toLp _ - hlp2.toLp _) + (hlp2.toLp _ - hlp3.toLp _) +
        (hlp3.toLp _ - hlp4.toLp _)‖ ≤
        ‖hlp1.toLp _ - hlp2.toLp _‖ + ‖hlp2.toLp _ - hlp3.toLp _‖ +
          ‖hlp3.toLp _ - hlp4.toLp _‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  exact pow_le_pow_left₀ (norm_nonneg _) htot 2

/-- `InEigenSpan Gat.T` is `L^2(μat)`-dense in all `1`-bounded measurable `h : Xat → ℂ` on a purely
atomic stationary Gaussian action `Gat`. -/
private lemma dense_eigenSpan_pure_atomicG
    {r : ℕ} {Xat : Type} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σat]
    (Gat : StationaryGaussianAction r Xat μat σat)
    {S : Set (Fin r → AddCircle (1 : ℝ))} (hS_cnt : S.Countable) (hσat_Sc : σat Sᶜ = 0)
    (h : Xat → ℂ) (hh_m : Measurable h) (hh_b : ∀ z, ‖h z‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f_eig : Xat → ℂ,
      InEigenSpan Gat.T f_eig ∧
      ∫ z, ‖h z - f_eig z‖ ^ 2 ∂μat ≤ ε ^ 2 := by
  obtain ⟨n, c, F_i, t_i, hsum_L2⟩ :=
    dense_uncentered_gaussExp_L2G Gat h hh_m hh_b (ε / 2) (half_pos hε)
  let C_sum : ℝ := 1 + ∑ i : Fin n, ‖c i‖
  have hC_pos : 0 < C_sum := by
    have : 0 ≤ ∑ i : Fin n, ‖c i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [C_sum]; linarith
  let η : ℝ := (ε / 2) / C_sum
  have hη : 0 < η := div_pos (half_pos hε) hC_pos
  choose f_i hf_i_eig hf_i_L2 using fun i : Fin n =>
    approx_gaussExp_by_eigenSpanG Gat hS_cnt hσat_Sc (F_i i) (t_i i) η hη
  let f_eig : Xat → ℂ := fun z => ∑ i : Fin n, c i * f_i i z
  have hfeig : InEigenSpan Gat.T f_eig :=
    inEigenSpan_finset_sumG Gat.T Finset.univ _ fun i _ =>
      inEigenSpan_smulG Gat.T (c i) (hf_i_eig i)
  refine ⟨f_eig, hfeig, ?_⟩
  have hh_lp : MemLp h 2 μat :=
    (memLp_top_of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall hh_b)).mono_exponent le_top
  let exp_sum : Xat → ℂ := fun z =>
    ∑ i : Fin n, c i * Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ))
  have hexp_i_lp : ∀ i : Fin n,
      MemLp (fun z => Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ))) 2 μat :=
    fun i =>
      (memLp_top_of_bound
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_gaussLinComb Gat (F_i i) (t_i i))))).aestronglyMeasurable
        1 (Eventually.of_forall fun z => by
          dsimp only [Function.comp_apply, Pi.mul_apply]
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])).mono_exponent le_top
  have hfi_lp : ∀ i : Fin n, MemLp (f_i i) 2 μat := fun i => by
    obtain ⟨hm, Bi, _, hBi⟩ := inEigenSpan_meas_bddG Gat.T (hf_i_eig i)
    exact (memLp_top_of_bound hm.aestronglyMeasurable Bi
      (Eventually.of_forall hBi)).mono_exponent le_top
  have hexp_sum_lp : MemLp exp_sum 2 μat :=
    memLp_finsetSum Finset.univ fun i _ => (hexp_i_lp i).const_mul (c i)
  have hfeig_lp : MemLp f_eig 2 μat :=
    memLp_finsetSum Finset.univ fun i _ => (hfi_lp i).const_mul (c i)
  have hnorm_sq_toLp : ∀ {g₁ g₂ : Xat → ℂ} (h₁ : MemLp g₁ 2 μat) (h₂ : MemLp g₂ 2 μat),
      ‖h₁.toLp g₁ - h₂.toLp g₂‖ ^ 2 = ∫ z, ‖g₁ z - g₂ z‖ ^ 2 ∂μat := by
    intro g₁ g₂ h₁ h₂
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μat)
      (h₁.toLp g₁ - h₂.toLp g₂) (h₁.toLp g₁ - h₂.toLp g₂)
    have hre := congr_arg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    rw [hre]
    change (∫ z, inner ℂ (((h₁.toLp g₁ - h₂.toLp g₂ : Lp ℂ 2 μat) : Xat → ℂ) z)
      (((h₁.toLp g₁ - h₂.toLp g₂ : Lp ℂ 2 μat) : Xat → ℂ) z) ∂μat).re = _
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (h₁.toLp g₁) (h₂.toLp g₂), h₁.coeFn_toLp, h₂.coeFn_toLp]
      with z hs ha hb
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hs, Pi.sub_apply, ha, hb, RCLike.inner_apply, Complex.mul_conj]
    simp only [Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hnorm_sq_toLp hh_lp hfeig_lp]
  have hn1 : ‖hh_lp.toLp h - hexp_sum_lp.toLp exp_sum‖ ≤ ε / 2 :=
    le_of_sq_le_sqG (half_pos hε).le
      ((hnorm_sq_toLp hh_lp hexp_sum_lp).trans_le hsum_L2)
  have hn2 : ‖hexp_sum_lp.toLp exp_sum - hfeig_lp.toLp f_eig‖ ≤ ε / 2 := by
    have hsum_eq : hexp_sum_lp.toLp exp_sum - hfeig_lp.toLp f_eig =
        ∑ i : Fin n, c i • ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i)) := by
      rw [Lp.ext_iff]
      have hl := Lp.coeFn_sub (hexp_sum_lp.toLp exp_sum) (hfeig_lp.toLp f_eig)
      have hr := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin n))
        (fun i => c i • ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i)))
      have hri : ∀ᵐ z ∂μat, ∀ i : Fin n,
          ((c i • ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i)) : Lp ℂ 2 μat) : Xat → ℂ) z =
            c i * (Complex.exp (Complex.I * (gaussLinComb Gat (F_i i) (t_i i) z : ℂ)) - f_i i z) := by
        rw [ae_all_iff]; intro i
        filter_upwards [Lp.coeFn_smul (c i) ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i)),
          Lp.coeFn_sub ((hexp_i_lp i).toLp _) ((hfi_lp i).toLp (f_i i)),
          (hexp_i_lp i).coeFn_toLp, (hfi_lp i).coeFn_toLp] with z h1 h2 h3 h4
        rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, h4, smul_eq_mul]
      filter_upwards [hl, hexp_sum_lp.coeFn_toLp, hfeig_lp.coeFn_toLp, hr, hri]
        with z h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, h4, Finset.sum_apply]
      dsimp [exp_sum, f_eig]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h5 i]; ring
    rw [hsum_eq]
    calc ‖∑ i : Fin n, c i • ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i))‖
      _ ≤ ∑ i : Fin n, ‖c i • ((hexp_i_lp i).toLp _ - (hfi_lp i).toLp (f_i i))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ‖c i‖ * η := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact le_of_sq_le_sqG hη.le
            ((hnorm_sq_toLp (hexp_i_lp i) (hfi_lp i)).trans_le (hf_i_L2 i))
      _ = (∑ i : Fin n, ‖c i‖) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ C_sum * η := mul_le_mul_of_nonneg_right (by dsimp [C_sum]; linarith) hη.le
      _ = ε / 2 := mul_div_cancel₀ _ hC_pos.ne'
  have htot : ‖hh_lp.toLp h - hfeig_lp.toLp f_eig‖ ≤ ε := by
    calc ‖hh_lp.toLp h - hfeig_lp.toLp f_eig‖
      _ = ‖(hh_lp.toLp h - hexp_sum_lp.toLp exp_sum) +
            (hexp_sum_lp.toLp exp_sum - hfeig_lp.toLp f_eig)‖ := by congr 1; abel
      _ ≤ ‖hh_lp.toLp h - hexp_sum_lp.toLp exp_sum‖ +
            ‖hexp_sum_lp.toLp exp_sum - hfeig_lp.toLp f_eig‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hn1 hn2
      _ = ε := add_halves ε
  exact pow_le_pow_left₀ (norm_nonneg _) htot 2

/-! #### Step 5d-3: Multi-slot `L^2` maximal transfer on pure-atomic Gaussian actions -/

private structure PartialEigenApproxG
    {r k : ℕ} {Xat : Type} [MeasurableSpace Xat]
    {μat : Measure Xat}
    {σat : Measure (Fin r → AddCircle (1 : ℝ))}
    (Gat : StationaryGaussianAction r Xat μat σat)
    (g : Fin k → Xat → ℂ) (j : ℕ) (t : ℕ) where
  fn : Fin k → Xat → ℂ
  bd : Fin k → ℝ
  hbd1 : ∀ m, 1 ≤ bd m
  heig : ∀ m : Fin k, m.1 < t → InEigenSpan Gat.T (fn m)
  hbound : ∀ m : Fin k, m.1 < t → ∀ z, ‖fn m z‖ ≤ bd m
  herr : ∀ m : Fin k, m.1 < t →
    (∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m), bd s) ^ 2 *
      ∫ z, ‖g m z - fn m z‖ ^ 2 ∂μat ≤ ((1 / 2 : ℝ) ^ j) ^ 2

private lemma exists_partialEigenApproxG
    {r k : ℕ} {Xat : Type} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σat]
    (Gat : StationaryGaussianAction r Xat μat σat)
    {S : Set (Fin r → AddCircle (1 : ℝ))} (hS_cnt : S.Countable) (hσat_Sc : σat Sᶜ = 0)
    (g : Fin k → Xat → ℂ) (hg_m : ∀ m, Measurable (g m)) (hg_b : ∀ m z, ‖g m z‖ ≤ 1)
    (j : ℕ) :
    ∀ t : ℕ, t ≤ k → Nonempty (PartialEigenApproxG (σat := σat) Gat g j t)
  | 0, _ =>
      ⟨{ fn := fun _ _ => 0
         bd := fun _ => 1
         hbd1 := fun _ => le_rfl
         heig := fun _ h => absurd h (Nat.not_lt_zero _)
         hbound := fun _ h => absurd h (Nat.not_lt_zero _)
         herr := fun _ h => absurd h (Nat.not_lt_zero _) }⟩
  | t + 1, htk => by
      obtain ⟨prev⟩ := exists_partialEigenApproxG Gat hS_cnt hσat_Sc g hg_m hg_b j t (by omega)
      let m₀ : Fin k := ⟨t, htk⟩
      let P₀ : ℝ := ∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m₀), prev.bd s
      have hP₀_pos : 0 < P₀ :=
        Finset.prod_pos fun s _ => lt_of_lt_of_le zero_lt_one (prev.hbd1 s)
      obtain ⟨f_new, hf_eig, hf_L2⟩ :=
        dense_eigenSpan_pure_atomicG Gat hS_cnt hσat_Sc (g m₀) (hg_m m₀) (hg_b m₀)
          (((1 / 2 : ℝ) ^ j) / P₀) (div_pos (by positivity) hP₀_pos)
      obtain ⟨_, B_new, hB_new1, hB_new⟩ := inEigenSpan_meas_bddG Gat.T hf_eig
      refine ⟨
        { fn := Function.update prev.fn m₀ f_new
          bd := Function.update prev.bd m₀ B_new
          hbd1 := fun m => by
            by_cases hm : m = m₀
            · subst hm; simp [hB_new1]
            · simp [hm, prev.hbd1 m]
          heig := fun m hm => by
            by_cases hmeq : m = m₀
            · subst hmeq; simpa using hf_eig
            · have hlt : m.1 < t := by
                have : m.1 ≠ t := fun h => hmeq (Fin.ext h)
                omega
              simpa [hmeq] using prev.heig m hlt
          hbound := fun m hm z => by
            by_cases hmeq : m = m₀
            · subst hmeq; simpa using hB_new z
            · have hlt : m.1 < t := by
                have : m.1 ≠ t := fun h => hmeq (Fin.ext h)
                omega
              simpa [hmeq] using prev.hbound m hlt z
          herr := fun m hm => by
            have hprod_eq : ∀ m' : Fin k, m'.1 ≤ t →
                (∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m'),
                  Function.update prev.bd m₀ B_new s) =
                (∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m'), prev.bd s) := by
              intro m' hm'
              refine Finset.prod_congr rfl fun s hs => ?_
              have hslt : s.1 < m'.1 := (Finset.mem_filter.mp hs).2
              have hsne : s ≠ m₀ := fun h => by
                have : s.1 = t := congrArg Fin.val h
                omega
              simp [hsne]
            by_cases hmeq : m = m₀
            · subst hmeq
              rw [hprod_eq m₀ le_rfl]
              simp only [Function.update_self]
              calc P₀ ^ 2 * ∫ z, ‖g m₀ z - f_new z‖ ^ 2 ∂μat
                _ ≤ P₀ ^ 2 * (((1 / 2 : ℝ) ^ j) / P₀) ^ 2 :=
                    mul_le_mul_of_nonneg_left hf_L2 (sq_nonneg _)
                _ = ((1 / 2 : ℝ) ^ j) ^ 2 := by
                    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hP₀_pos.ne')]
            · have hlt : m.1 < t := by
                have : m.1 ≠ t := fun h => hmeq (Fin.ext h)
                omega
              rw [hprod_eq m hlt.le, Function.update_of_ne hmeq]
              exact prev.herr m hlt }⟩

/-- Simultaneous-nilsequence a.e. convergence on a purely atomic stationary Gaussian action `Gat`. -/
private lemma pure_atomic_gaussian_nilsequence_convergesG
    (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (P : Fin k → PolyVec r)
    {Xat : Type} [MeasurableSpace Xat]
    {μat : Measure Xat} [IsProbabilityMeasure μat]
    {σat : Measure (Fin r → AddCircle (1 : ℝ))} [IsFiniteMeasure σat]
    (Gat : StationaryGaussianAction r Xat μat σat)
    {S : Set (Fin r → AddCircle (1 : ℝ))} (hS_cnt : S.Countable) (hσat_Sc : σat Sᶜ = 0)
    (g : Fin k → Xat → ℂ) (hg_m : ∀ m, Measurable (g m))
    (B : Fin k → ℝ) (hB1 : ∀ m, 1 ≤ B m) (hg_b : ∀ m z, ‖g m z‖ ≤ B m) :
    ∀ᵐ z ∂μat, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (polyProd Gat.T.act P g z))
        atTop (𝓝 L) := by
  -- Rescale `g m` by `(B m)⁻¹` so each slot is `1`-bounded
  let g₁ : Fin k → Xat → ℂ := fun m z => ((B m : ℂ)⁻¹) * g m z
  have hg₁_m : ∀ m, Measurable (g₁ m) := fun m => measurable_const.mul (hg_m m)
  have hg₁_b : ∀ m z, ‖g₁ m z‖ ≤ 1 := fun m z => by
    have hBm_pos : 0 < B m := lt_of_lt_of_le zero_lt_one (hB1 m)
    dsimp [g₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBm_pos.le, inv_mul_eq_div]
    exact (div_le_one hBm_pos).mpr (hg_b m z)
  let approx_j : (j : ℕ) → PartialEigenApproxG (σat := σat) Gat g₁ j k := fun j =>
    Classical.choice (exists_partialEigenApproxG Gat hS_cnt hσat_Sc g₁ hg₁_m hg₁_b j k le_rfl)
  let g_ap : ℕ → Fin k → Xat → ℂ := fun j => (approx_j j).fn
  let bd_ap : ℕ → Fin k → ℝ := fun j => (approx_j j).bd
  let P_ap : ℕ → Fin k → ℝ := fun j m =>
    ∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m), bd_ap j s
  let err_m : Fin k → ℕ → Xat → ℝ := fun m j z =>
    P_ap j m * ‖g₁ m z - g_ap j m z‖
  have herr_meas : ∀ m j, Measurable (err_m m j) := fun m j =>
    measurable_const.mul
      ((hg₁_m m).sub (inEigenSpan_meas_bddG Gat.T ((approx_j j).heig m m.2)).1).norm
  have herr_L2 : ∀ m j, ∫ z, (err_m m j z) ^ 2 ∂μat ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
    intro m j
    dsimp [err_m, P_ap, bd_ap, g_ap]
    simp_rw [mul_pow]
    rw [integral_const_mul]
    exact (approx_j j).herr m m.2
  have herr_int : ∀ m j, Integrable (fun z => (err_m m j z) ^ 2) μat := by
    intro m j
    have hP_nn : 0 ≤ P_ap j m :=
      Finset.prod_nonneg fun s _ => (lt_of_lt_of_le zero_lt_one ((approx_j j).hbd1 s)).le
    let C_mj : ℝ := P_ap j m * (1 + bd_ap j m)
    refine Integrable.of_bound ((herr_meas m j).pow_const 2).aestronglyMeasurable (C_mj ^ 2)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : err_m m j z ≤ C_mj :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hg₁_b m z) ((approx_j j).hbound m m.2 z))) hP_nn
    exact pow_le_pow_left₀ (mul_nonneg hP_nn (norm_nonneg _)) hle 2
  have hmax_all : ∀ᵐ z ∂μat, ∀ m : Fin k,
      Summable (fun j : ℕ =>
        ⨆ (N : ℕ) (_ : 1 ≤ N),
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            |err_m m j (Gat.T.act (evalPolyVec (P m) n) z)|) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [ae_tendsto_zero_of_maximal_L2G hMST hr Gat.T (P m) (err_m m)
      (herr_meas m) (herr_L2 m) (herr_int m)] with z hz
    exact hz.1
  filter_upwards [hmax_all] with z hz_sum w hw
  obtain ⟨B_w, hBw1, hBw⟩ := isAnyNilsequence_bdd hw
  have hBw_pos : 0 < B_w := lt_of_lt_of_le zero_lt_one hBw1
  -- Convergence for `g₁` via Cauchy completeness
  have hcauchy₁ : CauchySeq (fun N : ℕ => weightedAvg N w (polyProd Gat.T.act P g₁ z)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let sup_m : Fin k → ℕ → ℝ := fun m j =>
      ⨆ (N : ℕ) (_ : 1 ≤ N),
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          |err_m m j (Gat.T.act (evalPolyVec (P m) n) z)|
    have hsup_nn : ∀ m j, 0 ≤ sup_m m j := fun m j =>
      Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have htot_tend : Tendsto (fun j : ℕ => ∑ m : Fin k, sup_m m j) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun m _ => (hz_sum m).tendsto_atTop_zero
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp htot_tend (ε / (4 * B_w))
      (div_pos hε (by positivity))
    have hJ_lt : ∑ m : Fin k, sup_m m J < ε / (4 * B_w) := by
      have h := hJ J le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun m _ => hsup_nn m J)] at h
    obtain ⟨L_J, hLJ⟩ := eigenSpan_polyProd_nilsequence_convergesG hLeib P Gat.T (g_ap J)
      (fun m => (approx_j J).heig m m.2) z hw
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hLJ (ε / 4) (by positivity)
    -- Bound `‖weightedAvg N w (polyProd g₁) - weightedAvg N w (polyProd (g_ap J))‖ < ε / 4`
    have hdiff_N : ∀ N : ℕ, 1 ≤ N →
        ‖weightedAvg N w (polyProd Gat.T.act P g₁ z) -
          weightedAvg N w (polyProd Gat.T.act P (g_ap J) z)‖ < ε / 4 := by
      intro N hN1
      have hpt_n : ∀ n : ℤ,
          ‖polyProd Gat.T.act P g₁ z n - polyProd Gat.T.act P (g_ap J) z n‖ ≤
            ∑ m : Fin k, |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)| := by
        intro n
        unfold polyProd
        rw [fin_prod_sub_prod_telescopeG k]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
        rw [norm_prod, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m)]
        simp only [lt_irrefl, ↓reduceIte]
        have herase :
            ∏ s ∈ Finset.univ.erase m,
              ‖if s < m then g_ap J s (Gat.T.act (evalPolyVec (P s) n) z)
               else if s = m then
                 g₁ m (Gat.T.act (evalPolyVec (P m) n) z) -
                   g_ap J m (Gat.T.act (evalPolyVec (P m) n) z)
               else g₁ s (Gat.T.act (evalPolyVec (P s) n) z)‖ ≤ P_ap J m := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase m) (fun s => s < m)]
          have hfilt_eq : (Finset.univ.erase m).filter (fun s => s < m) =
              Finset.univ.filter (fun s : Fin k => s < m) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
              and_iff_right_iff_imp]
            exact fun hlt => ⟨hlt.ne, trivial⟩
          rw [hfilt_eq]
          have h1 : ∏ s ∈ Finset.univ.filter (fun s : Fin k => s < m),
              ‖if s < m then g_ap J s (Gat.T.act (evalPolyVec (P s) n) z)
               else if s = m then
                 g₁ m (Gat.T.act (evalPolyVec (P m) n) z) -
                   g_ap J m (Gat.T.act (evalPolyVec (P m) n) z)
               else g₁ s (Gat.T.act (evalPolyVec (P s) n) z)‖ ≤ P_ap J m := by
            dsimp [P_ap]
            have hprod_mono : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℝ),
                (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) →
                ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
              intro α _ s f g hf hfg
              induction s using Finset.induction with
              | empty => simp
              | insert a t ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
                    (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
                        (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
                    (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
                    ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
            apply hprod_mono
            · intro _ _; exact norm_nonneg _
            · intro s hs
              rw [if_pos (Finset.mem_filter.mp hs).2]
              exact (approx_j J).hbound s s.2 _
          have h2 : ∏ s ∈ (Finset.univ.erase m).filter (fun s => ¬ s < m),
              ‖if s < m then g_ap J s (Gat.T.act (evalPolyVec (P s) n) z)
               else if s = m then
                 g₁ m (Gat.T.act (evalPolyVec (P m) n) z) -
                   g_ap J m (Gat.T.act (evalPolyVec (P m) n) z)
               else g₁ s (Gat.T.act (evalPolyVec (P s) n) z)‖ ≤ 1 := by
            refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun s hs => ?_
            rcases Finset.mem_filter.mp hs with ⟨hse, hnotlt⟩
            have hsne : s ≠ m := Finset.ne_of_mem_erase hse
            simp only [hnotlt, hsne, ↓reduceIte]
            exact hg₁_b s _
          have hP_nn : 0 ≤ P_ap J m :=
            Finset.prod_nonneg fun s _ => (lt_of_lt_of_le zero_lt_one ((approx_j J).hbd1 s)).le
          calc _ ≤ P_ap J m * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hP_nn
            _ = P_ap J m := mul_one _
        have hP_nn : 0 ≤ P_ap J m :=
          Finset.prod_nonneg fun s _ => (lt_of_lt_of_le zero_lt_one ((approx_j J).hbd1 s)).le
        have herr_abs : |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)| =
            P_ap J m * ‖g₁ m (Gat.T.act (evalPolyVec (P m) n) z) -
              g_ap J m (Gat.T.act (evalPolyVec (P m) n) z)‖ :=
          abs_of_nonneg (mul_nonneg hP_nn (norm_nonneg _))
        rw [herr_abs]
        exact mul_le_mul_of_nonneg_right herase (norm_nonneg _)
      -- Average over `n ∈ Icc 1 N` weighted by `w n.toNat`
      have havg_le_sup : ∀ m : Fin k,
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)| ≤ sup_m m J := by
        intro m
        -- `err_m m J` is uniformly bounded by `P_ap J m * (1 + bd_ap J m)` everywhere on `Xat`.
        let C_mJ : ℝ := P_ap J m * (1 + bd_ap J m)
        have hC_nn : 0 ≤ C_mJ :=
          mul_nonneg (Finset.prod_nonneg fun s _ =>
            (lt_of_lt_of_le zero_lt_one ((approx_j J).hbd1 s)).le)
            (by have := (approx_j J).hbd1 m; linarith)
        have hbdd_M : BddAbove (Set.range fun M : ℕ =>
            ⨆ (_ : 1 ≤ M), (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
              |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)|) := by
          refine ⟨C_mJ, ?_⟩
          rintro _ ⟨M, rfl⟩
          dsimp only
          by_cases hM1 : 1 ≤ M
          · rw [ciSup_pos hM1]
            have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
            have hcard : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by rw [Int.card_Icc]; omega
            calc (M : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
                    |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)|
              _ ≤ (M : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc (1 : ℤ) (M : ℤ), C_mJ := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
                  rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun s _ =>
                    (lt_of_lt_of_le zero_lt_one ((approx_j J).hbd1 s)).le) (norm_nonneg _))]
                  exact mul_le_mul_of_nonneg_left
                    ((norm_sub_le _ _).trans (add_le_add (hg₁_b m _)
                      ((approx_j J).hbound m m.2 _)))
                    (Finset.prod_nonneg fun s _ =>
                      (lt_of_lt_of_le zero_lt_one ((approx_j J).hbd1 s)).le)
              _ = C_mJ := by simp [hcard, inv_mul_cancel_left₀ hMpos.ne']
          · have : IsEmpty (1 ≤ M) := ⟨hM1⟩
            rw [Real.iSup_of_isEmpty]; exact hC_nn
        refine le_trans ?_ (le_ciSup hbdd_M N)
        rw [ciSup_pos hN1]
      unfold weightedAvg
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum_w : ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (w n.toNat * polyProd Gat.T.act P g₁ z n -
            w n.toNat * polyProd Gat.T.act P (g_ap J) z n)‖ ≤
          B_w * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            ∑ m : Fin k, |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)| := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        rw [← mul_sub, norm_mul]
        have hn1 : 1 ≤ n.toNat := by have := (Finset.mem_Icc.mp hn).1; omega
        exact mul_le_mul (hBw n.toNat hn1) (hpt_n n) (norm_nonneg _) hBw_pos.le
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), _‖
        _ ≤ (N : ℝ)⁻¹ * (B_w * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              ∑ m : Fin k, |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)|) :=
            mul_le_mul_of_nonneg_left hsum_w (by positivity)
        _ = B_w * ∑ m : Fin k,
              ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                |err_m m J (Gat.T.act (evalPolyVec (P m) n) z)|) := by
            rw [Finset.sum_comm, ← mul_assoc, mul_comm (N : ℝ)⁻¹ B_w, mul_assoc]
            congr 1
            exact Finset.mul_sum _ _ _
        _ ≤ B_w * ∑ m : Fin k, sup_m m J :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => havg_le_sup m) hBw_pos.le
        _ < B_w * (ε / (4 * B_w)) := mul_lt_mul_of_pos_left hJ_lt hBw_pos
        _ = ε / 4 := by field_simp [hBw_pos.ne']
    refine ⟨max N₀ 1, fun N₁ hN₁ N₂ hN₂ => ?_⟩
    have h1_ge1 : 1 ≤ N₁ := le_trans (le_max_right _ _) hN₁
    have h2_ge1 : 1 ≤ N₂ := le_trans (le_max_right _ _) hN₂
    have h1_J := hN₀ N₁ (le_trans (le_max_left _ _) hN₁)
    have h2_J := hN₀ N₂ (le_trans (le_max_left _ _) hN₂)
    rw [dist_eq_norm] at h1_J h2_J ⊢
    have hd1 := hdiff_N N₁ h1_ge1
    have hd2 := hdiff_N N₂ h2_ge1
    have htri :
        ‖weightedAvg N₁ w (polyProd Gat.T.act P g₁ z) -
          weightedAvg N₂ w (polyProd Gat.T.act P g₁ z)‖ ≤
        (‖weightedAvg N₁ w (polyProd Gat.T.act P g₁ z) -
            weightedAvg N₁ w (polyProd Gat.T.act P (g_ap J) z)‖ +
          (‖weightedAvg N₁ w (polyProd Gat.T.act P (g_ap J) z) - L_J‖ +
            ‖weightedAvg N₂ w (polyProd Gat.T.act P (g_ap J) z) - L_J‖)) +
          ‖weightedAvg N₂ w (polyProd Gat.T.act P g₁ z) -
            weightedAvg N₂ w (polyProd Gat.T.act P (g_ap J) z)‖ := by
      have heq :
          weightedAvg N₁ w (polyProd Gat.T.act P g₁ z) -
            weightedAvg N₂ w (polyProd Gat.T.act P g₁ z) =
          (weightedAvg N₁ w (polyProd Gat.T.act P g₁ z) -
            weightedAvg N₁ w (polyProd Gat.T.act P (g_ap J) z)) +
          ((weightedAvg N₁ w (polyProd Gat.T.act P (g_ap J) z) - L_J) -
            (weightedAvg N₂ w (polyProd Gat.T.act P (g_ap J) z) - L_J)) -
          (weightedAvg N₂ w (polyProd Gat.T.act P g₁ z) -
            weightedAvg N₂ w (polyProd Gat.T.act P (g_ap J) z)) := by abel
      rw [heq]
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)
    linarith
  obtain ⟨L₁, hL₁⟩ := cauchySeq_tendsto_of_complete hcauchy₁
  let cB : ℂ := ∏ m : Fin k, (B m : ℂ)
  refine ⟨cB * L₁, ?_⟩
  have hscale : ∀ N : ℕ,
      weightedAvg N w (polyProd Gat.T.act P g z) =
        cB * weightedAvg N w (polyProd Gat.T.act P g₁ z) := by
    intro N
    have hpoly : ∀ n : ℤ,
        polyProd Gat.T.act P g z n = cB * polyProd Gat.T.act P g₁ z n := by
      intro n
      unfold polyProd
      dsimp [cB, g₁]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hne : (B m : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (hB1 m)).ne'
      exact (mul_inv_cancel_left₀ hne _).symm
    unfold weightedAvg
    simp_rw [hpoly]
    have hpull : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        w n.toNat * (cB * polyProd Gat.T.act P g₁ z n) =
        cB * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          w n.toNat * polyProd Gat.T.act P g₁ z n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    ring
  simp_rw [hscale]
  exact hL₁.const_mul cB

end MixedAtomicGaussianHelpers

/-- Theorem 5(c), Part 1: Mixed atomic-plus-decaying Gaussian `ℤ^r`-actions starting from a
single action `G` with spectral measure `σ = σ_at + σ_dec` (`σ_at` purely atomic,
`|σ̂_dec(w)| = O((1 + ‖w‖_∞)^{-δ})` for `δ > 0`): proves `σ_at ⊥ σ_dec`, constructs the
orthogonal product isomorphism `X_σ ≃ᵐ X_{σ_at} × X_{σ_dec}`, and proves simultaneous-nilsequence
convergence with the same limit as the projected functions `E[f_m | X_{σ_at}]`. -/
theorem theorem_5_c_mixed_atomic_gaussian
    (hHK : HostKraCriterionInput) (hLeib : LeibmanPolyInput) (hMST : MSTMaximalInput)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (P : Fin k → PolyVec r)
    (hP_nc : ∀ m : Fin k, IsNonconstPolyVec (P m))
    (hP_diff : ∀ m m' : Fin k, m ≠ m' → IsNonconstPolyVec (P m - P m'))
    {Xσ : Type} [mXσ : MeasurableSpace Xσ] {μσ : Measure Xσ} [IsProbabilityMeasure μσ]
    {σat σdec : Measure (Fin r → AddCircle (1 : ℝ))}
    [IsFiniteMeasure σat] [IsFiniteMeasure σdec]
    (hσat_symm : IsSymmetricTorusMeasure σat) (hσat : IsPurelyAtomicTorusMeasure σat)
    (hσdec_symm : IsSymmetricTorusMeasure σdec)
    (C_spec δ : ℝ) (hC_spec : 0 < C_spec) (hδ : 0 < δ)
    (hdecay : ∀ w : Fin r → ℤ,
      ‖torusFourier σdec w‖ ≤ C_spec * (1 + (vecInfNorm w : ℝ)) ^ (-δ))
    (G : StationaryGaussianAction r Xσ μσ (σat + σdec)) :
    ∃ (Xat Xdec : Type) (mAt : MeasurableSpace Xat) (mDec : MeasurableSpace Xdec)
      (μat : Measure Xat) (μdec : Measure Xdec)
      (_ : IsProbabilityMeasure μat) (_ : IsProbabilityMeasure μdec)
      (Gat : StationaryGaussianAction r Xat μat σat)
      (Gdec : StationaryGaussianAction r Xdec μdec σdec)
      (π : Xσ → Xat × Xdec),
      IsCommutingExtension (prodZrAction Gat.T Gdec.T) G.T π ∧
      ((mAt.prod mDec).comap π = mXσ) ∧
      (∀ (f : Fin k → Xσ → ℂ), (∀ m, MemLp (f m) ⊤ μσ) →
         let f_proj : Fin k → Xσ → ℂ := fun m => μσ[f m | mAt.comap (fun x => (π x).1)]
         ∀ᵐ x ∂μσ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
           ∃ L : ℂ,
             Tendsto (fun N : ℕ => weightedAvg N w (polyProd G.T.act P f x)) atTop (𝓝 L) ∧
             Tendsto (fun N : ℕ => weightedAvg N w (polyProd G.T.act P f_proj x))
               atTop (𝓝 L)) := by
  obtain ⟨S, Xat, Xdec, mAt, mDec, μat, μdec, hμat_prob, hμdec_prob, Gat, Gdec, π,
    hS_cnt, _, hσat_Sc, hπ_ext, hcomap_eq⟩ :=
    exists_orthogonal_gaussian_splittingG hr hσat_symm hσat hσdec_symm
      C_spec δ hC_spec hδ hdecay G
  letI : MeasurableSpace Xat := mAt
  letI : MeasurableSpace Xdec := mDec
  haveI : IsProbabilityMeasure μat := hμat_prob
  haveI : IsProbabilityMeasure μdec := hμdec_prob
  refine ⟨Xat, Xdec, mAt, mDec, μat, μdec, hμat_prob, hμdec_prob, Gat, Gdec, π,
    hπ_ext, hcomap_eq, ?_⟩
  intro f hf f_proj
  -- Extract bounded measurable representatives `f'_m` and factor through `π : Xσ → Xat × Xdec`
  choose B_m fm₁ hBm1 hfm₁_m hfm₁_b hfm_ae using fun m : Fin k =>
    exists_bdd_ae_eq_of_memLp_top (hf m)
  let f' : Fin k → Xσ → ℂ := fun m x => (B_m m : ℂ) * fm₁ m x
  have hf'_m : ∀ m, Measurable (f' m) := fun m => measurable_const.mul (hfm₁_m m)
  have hf'_b : ∀ m x, ‖f' m x‖ ≤ B_m m := fun m x => by
    have hBm_nn : 0 ≤ B_m m := (lt_of_lt_of_le zero_lt_one (hBm1 m)).le
    dsimp [f']; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hBm_nn]
    exact mul_le_of_le_one_right hBm_nn (hfm₁_b m x)
  have hf'_comap : ∀ m, @Measurable Xσ ℂ ((mAt.prod mDec).comap π) _ (f' m) := by
    intro m; rw [hcomap_eq]; exact hf'_m m
  choose F_m hFm_m hFm_b hFm_eq using fun m : Fin k =>
    exists_bdd_measurable_comp_of_comap_complexG π (hf'_comap m)
      ((lt_of_lt_of_le zero_lt_one (hBm1 m)).le) (hf'_b m)
  -- Fubini projection `g_m : Xat → ℂ` and decaying remainder `ft_m : Xat × Xdec → ℂ`
  let g_m : Fin k → Xat → ℂ := fun m z => ∫ ω, F_m m (z, ω) ∂μdec
  have hgm_m : ∀ m, Measurable (g_m m) := fun m =>
    ((hFm_m m).stronglyMeasurable.integral_prod_right').measurable
  have hgm_b : ∀ m z, ‖g_m m z‖ ≤ B_m m := fun m z => by
    dsimp [g_m]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const (B_m m)) (Eventually.of_forall fun ω => hFm_b m (z, ω))).trans ?_
    simp
  -- Verify `f_proj m =ᵐ[μσ] fun x => g_m m (π x).1`
  have hmAt_le : mAt.comap (fun x => (π x).1) ≤ mXσ :=
    (measurable_fst.comp hπ_ext.mp.measurable).comap_le
  have hfproj_ae : ∀ m : Fin k, f_proj m =ᵐ[μσ] fun x => g_m m (π x).1 := by
    intro m
    dsimp [f_proj]
    have hcand_sm : StronglyMeasurable[mAt.comap (fun x => (π x).1)] (fun x => g_m m (π x).1) := by
      letI : MeasurableSpace Xσ := mAt.comap (fun x => (π x).1)
      have hm_comp : @Measurable Xσ ℂ (mAt.comap (fun x => (π x).1)) _ (fun x => g_m m (π x).1) :=
        (hgm_m m).comp (measurable_iff_comap_le.mpr le_rfl)
      exact hm_comp.stronglyMeasurable
    have hcand_int : Integrable (fun x => g_m m (π x).1) μσ :=
      Integrable.of_bound ((hgm_m m).comp (measurable_fst.comp hπ_ext.mp.measurable)).aestronglyMeasurable
        (B_m m) (Eventually.of_forall fun x => hgm_b m (π x).1)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmAt_le ((hf m).integrable le_top)
      (fun _ _ _ => hcand_int.integrableOn) ?_ hcand_sm.aestronglyMeasurable
    rintro s ⟨A, hA, rfl⟩ _
    have hset_eq : (fun x : Xσ => (π x).1) ⁻¹' A = π ⁻¹' (A ×ˢ Set.univ) := by
      ext x; simp
    have hs_meas : MeasurableSet ((fun x : Xσ => (π x).1) ⁻¹' A) :=
      (measurable_fst.comp hπ_ext.mp.measurable) hA
    have hrhs_ae : ∫ x in (fun x : Xσ => (π x).1) ⁻¹' A, f m x ∂μσ =
        ∫ x in (fun x : Xσ => (π x).1) ⁻¹' A, F_m m (π x) ∂μσ := by
      refine setIntegral_congr_ae hs_meas ?_
      filter_upwards [hfm_ae m] with x hx _
      rw [hx]; exact hFm_eq m x
    rw [hrhs_ae, hset_eq,
      ← integral_indicator (hπ_ext.mp.measurable (hA.prod MeasurableSet.univ)),
      ← integral_indicator (hπ_ext.mp.measurable (hA.prod MeasurableSet.univ))]
    have hind_pull1 : ∀ x : Xσ,
        (π ⁻¹' (A ×ˢ Set.univ)).indicator (fun x' => g_m m (π x').1) x =
          ((A ×ˢ (Set.univ : Set Xdec)).indicator (fun p => g_m m p.1)) (π x) :=
      fun x => by by_cases h : π x ∈ A ×ˢ (Set.univ : Set Xdec) <;> simp [h]
    have hind_pull2 : ∀ x : Xσ,
        (π ⁻¹' (A ×ˢ Set.univ)).indicator (fun x' => F_m m (π x')) x =
          ((A ×ˢ (Set.univ : Set Xdec)).indicator (F_m m)) (π x) :=
      fun x => by by_cases h : π x ∈ A ×ˢ (Set.univ : Set Xdec) <;> simp [h]
    simp_rw [hind_pull1, hind_pull2]
    have hmap1 := integral_map hπ_ext.mp.measurable.aemeasurable
      (f := (A ×ˢ (Set.univ : Set Xdec)).indicator (fun p => g_m m p.1))
      (by rw [hπ_ext.mp.map_eq]
          exact (((hgm_m m).comp measurable_fst).indicator
            (hA.prod MeasurableSet.univ)).aestronglyMeasurable)
    have hmap2 := integral_map hπ_ext.mp.measurable.aemeasurable
      (f := (A ×ˢ (Set.univ : Set Xdec)).indicator (F_m m))
      (by rw [hπ_ext.mp.map_eq]
          exact ((hFm_m m).indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable)
    rw [hπ_ext.mp.map_eq] at hmap1 hmap2
    rw [← hmap1, ← hmap2]
    have hFm_int : Integrable ((A ×ˢ (Set.univ : Set Xdec)).indicator (F_m m)) (μat.prod μdec) :=
      Integrable.of_bound ((hFm_m m).indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable
        (B_m m) (Eventually.of_forall fun p => by
          by_cases hp : p ∈ A ×ˢ (Set.univ : Set Xdec)
          · rw [Set.indicator_of_mem hp]; exact hFm_b m p
          · rw [Set.indicator_of_notMem hp, norm_zero]
            exact (lt_of_lt_of_le zero_lt_one (hBm1 m)).le)
    have hgm_int : Integrable ((A ×ˢ (Set.univ : Set Xdec)).indicator (fun p => g_m m p.1))
        (μat.prod μdec) :=
      Integrable.of_bound
        (((hgm_m m).comp measurable_fst).indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable
        (B_m m) (Eventually.of_forall fun p => by
          by_cases hp : p ∈ A ×ˢ (Set.univ : Set Xdec)
          · rw [Set.indicator_of_mem hp]; exact hgm_b m p.1
          · rw [Set.indicator_of_notMem hp, norm_zero]
            exact (lt_of_lt_of_le zero_lt_one (hBm1 m)).le)
    rw [integral_prod _ hgm_int, integral_prod _ hFm_int]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hz : z ∈ A
    · have hp1 : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (fun p => g_m m p.1) (z, ω)) =
          fun _ => g_m m z := by ext ω; simp [hz]
      have hp2 : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (F_m m) (z, ω)) =
          fun ω => F_m m (z, ω) := by ext ω; simp [hz]
      rw [hp1, hp2, integral_const, probReal_univ, one_smul]
    · have hp1 : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (fun p => g_m m p.1) (z, ω)) =
          fun _ => 0 := by ext ω; simp [hz]
      have hp2 : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (F_m m) (z, ω)) =
          fun _ => 0 := by ext ω; simp [hz]
      rw [hp1, hp2, integral_zero]
  -- Apply `theorem_5_b_ii_gaussian_poly_decay` (`optA := none`) to every telescoping slot `l : Fin k`
  let ft_m : Fin k → Xat × Xdec → ℂ := fun l p => F_m l p - g_m l p.1
  have hft_mem : ∀ l, MemLp (ft_m l) ⊤ (μat.prod μdec) := fun l =>
    memLp_top_of_bound
      ((hFm_m l).sub ((hgm_m l).comp measurable_fst)).aestronglyMeasurable
      (2 * B_m l) (Eventually.of_forall fun p => by
        dsimp [ft_m]
        calc ‖F_m l p - g_m l p.1‖ ≤ ‖F_m l p‖ + ‖g_m l p.1‖ := norm_sub_le _ _
          _ ≤ B_m l + B_m l := add_le_add (hFm_b l p) (hgm_b l p.1)
          _ = 2 * B_m l := (two_mul _).symm)
  have hft_cond : ∀ l,
      (μat.prod μdec)[ft_m l | mAt.comap Prod.fst] =ᵐ[μat.prod μdec] 0 := by
    intro l
    have hm_fst : mAt.comap Prod.fst ≤ mAt.prod mDec := measurable_fst.comap_le
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_fst ((hft_mem l).integrable le_top)
      (fun _ _ _ => integrableOn_zero) ?_ stronglyMeasurable_zero.aestronglyMeasurable
    rintro s ⟨A, hA, rfl⟩ _
    simp only [Pi.zero_apply, integral_zero]
    have hset : (Prod.fst : Xat × Xdec → Xat) ⁻¹' A = A ×ˢ Set.univ := by ext p; simp
    rw [hset, ← integral_indicator (hA.prod MeasurableSet.univ)]
    have hft_ind_int : Integrable ((A ×ˢ (Set.univ : Set Xdec)).indicator (ft_m l))
        (μat.prod μdec) :=
      ((hft_mem l).integrable le_top).indicator (hA.prod MeasurableSet.univ)
    rw [integral_prod _ hft_ind_int]
    symm
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hz : z ∈ A
    · have hp : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (ft_m l) (z, ω)) =
          fun ω => F_m l (z, ω) - g_m l z := by ext ω; simp [hz, ft_m]
      rw [hp]
      have hFi : Integrable (fun ω => F_m l (z, ω)) μdec :=
        Integrable.of_bound ((hFm_m l).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (B_m l) (Eventually.of_forall fun ω => hFm_b l (z, ω))
      rw [integral_sub hFi (integrable_const (g_m l z)), integral_const, probReal_univ, one_smul]
      dsimp [g_m]; exact sub_self _
    · have hp : (fun ω : Xdec => (A ×ˢ (Set.univ : Set Xdec)).indicator (ft_m l) (z, ω)) =
          fun _ => 0 := by ext ω; simp [hz]
      rw [hp, integral_zero]
  let f_slot : Fin k → Fin k → Xσ → ℂ := fun l m x =>
    if m < l then g_m m (π x).1
    else if m = l then ft_m l (π x)
    else f' m x
  have hslot_vanish : ∀ l : Fin k,
      ∀ᵐ x ∂μσ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
        Tendsto (fun N : ℕ => weightedAvg N w (polyProd G.T.act P (f_slot l) x))
          atTop (𝓝 0) := by
    intro l
    have hslot_mem : ∀ m : Fin k, MemLp (f_slot l m) ⊤ μσ := by
      intro m
      dsimp [f_slot]
      split_ifs with hlt heq
      · exact memLp_top_of_bound
          ((hgm_m m).comp (measurable_fst.comp hπ_ext.mp.measurable)).aestronglyMeasurable
          (B_m m) (Eventually.of_forall fun x => hgm_b m (π x).1)
      · exact (hft_mem l).comp_measurePreserving hπ_ext.mp
      · exact memLp_top_of_bound (hf'_m m).aestronglyMeasurable
          (B_m m) (Eventually.of_forall fun x => hf'_b m x)
    have h5b := theorem_5_b_ii_gaussian_poly_decay hHK hMST hr hk P l
      (hP_nc l) (fun m hm => hP_diff l m hm.symm)
      Gat.T Gdec G.T π hπ_ext none
      C_spec δ hC_spec hδ hdecay
      (f_slot l) hslot_mem (ft_m l) (hft_mem l)
      (fun x => by simp [f_slot]) (hft_cond l)
    filter_upwards [h5b] with x hx
    exact hx.2
  -- Pure-atomic convergence on `Gat` pushed back along `(π ·).1 : Xσ → Xat`
  have hat_conv := pure_atomic_gaussian_nilsequence_convergesG hLeib hMST hr P
    Gat hS_cnt hσat_Sc g_m hgm_m B_m hBm1 hgm_b
  have hπ1_mp : MeasurePreserving (fun x : Xσ => (π x).1) μσ μat :=
    measurePreserving_fst.comp hπ_ext.mp
  have hat_pull : ∀ᵐ x ∂μσ, ∀ w : ℕ → ℂ, IsAnyNilsequence w →
      ∃ L : ℂ, Tendsto (fun N : ℕ => weightedAvg N w (polyProd Gat.T.act P g_m (π x).1))
        atTop (𝓝 L) :=
    hπ1_mp.quasiMeasurePreserving.ae hat_conv
  -- Combine a.e. equalities `f =ᵐ f'` and `f_proj =ᵐ g_m ∘ π₁` along all polynomial shifts
  have hshift_f : ∀ᵐ x ∂μσ, ∀ (m : Fin k) (n : ℤ),
      f m (G.T.act (evalPolyVec (P m) n) x) = f' m (G.T.act (evalPolyVec (P m) n) x) := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro n
    exact (G.T.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp (hfm_ae m)
  have hshift_proj : ∀ᵐ x ∂μσ, ∀ (m : Fin k) (n : ℤ),
      f_proj m (G.T.act (evalPolyVec (P m) n) x) =
        g_m m (Gat.T.act (evalPolyVec (P m) n) (π x).1) := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro n
    filter_upwards [(G.T.mp (evalPolyVec (P m) n)).quasiMeasurePreserving.ae_eq_comp
      (hfproj_ae m)] with x hx
    dsimp [Function.comp_apply] at hx
    rw [hx, hπ_ext.equivariant]; rfl
  filter_upwards [ae_all_iff.mpr hslot_vanish, hat_pull, hshift_f, hshift_proj]
    with x hx_slot hx_at hxf hxproj w hw
  obtain ⟨L, hL⟩ := hx_at w hw
  have hproj_eq : polyProd G.T.act P f_proj x = polyProd Gat.T.act P g_m (π x).1 := by
    ext n; unfold polyProd; exact Finset.prod_congr rfl fun m _ => hxproj m n
  have hf_tele : ∀ n : ℤ,
      polyProd G.T.act P f x n =
        polyProd Gat.T.act P g_m (π x).1 n +
          ∑ l : Fin k, polyProd G.T.act P (f_slot l) x n := by
    intro n
    have h1 : polyProd G.T.act P f x n = polyProd G.T.act P f' x n := by
      unfold polyProd; exact Finset.prod_congr rfl fun m _ => hxf m n
    have h2 : polyProd Gat.T.act P g_m (π x).1 n =
        ∏ m : Fin k, g_m m (π (G.T.act (evalPolyVec (P m) n) x)).1 := by
      unfold polyProd
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [hπ_ext.equivariant]; rfl
    rw [h1, h2, ← sub_eq_iff_eq_add']
    unfold polyProd
    rw [fin_prod_sub_prod_telescopeG k]
    refine Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun m _ => ?_
    dsimp [f_slot]
    split_ifs with hlt heq
    · rfl
    · subst heq
      dsimp [ft_m]
      rw [← hFm_eq m (G.T.act (evalPolyVec (P m) n) x)]
    · rfl
  have havg_tele : ∀ N : ℕ,
      weightedAvg N w (polyProd G.T.act P f x) =
        weightedAvg N w (polyProd Gat.T.act P g_m (π x).1) +
          ∑ l : Fin k, weightedAvg N w (polyProd G.T.act P (f_slot l) x) := by
    intro N
    unfold weightedAvg
    simp_rw [hf_tele, mul_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  refine ⟨L, ?_, by rwa [hproj_eq]⟩
  simp_rw [havg_tele]
  have hzero_sum : Tendsto (fun N : ℕ =>
      ∑ l : Fin k, weightedAvg N w (polyProd G.T.act P (f_slot l) x)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun l _ => hx_slot l w hw
  simpa using hL.add hzero_sum

end PolyGowersPET
