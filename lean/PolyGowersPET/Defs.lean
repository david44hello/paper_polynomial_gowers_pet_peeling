-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.CategoryTheory.Countable
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section

namespace PolyGowersPET

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Classical

set_option warn.classDefReducibility false

/-!
# Core Definitions for Polynomial Ergodic Averages and Degree-Preserving PET Peeling

All definitions used across the main theorems, corollaries, propositions, and lemmas of
*Polynomial Ergodic Averages of Commuting Maps Reduce Pointwise to the Pinsker Factor*
(version 1, 2026-12-31).

External published results (`[HK]`, `[Leibman]`, `[MST]`) appear solely as explicit typed
hypotheses (`Prop`), never as Lean axioms.
-/

/-! ## 1. Elementary characters, conjugation, vectors, and finite-difference notation -/

/-- Additive character `e(t) = exp(2π i t)`. -/
def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- Iterated complex conjugation `C^m z`: `z` for even `m`, `conj z` for odd `m`. -/
def conjPow (m : ℕ) (z : ℂ) : ℂ :=
  if m % 2 = 0 then z else starRingEnd ℂ z

/-- Supremum norm `‖w‖_∞ = max_{c} |w_c|` on `ℤ^r`. -/
def vecInfNorm {r : ℕ} (w : Fin r → ℤ) : ℕ :=
  Finset.univ.sup (fun c => (w c).natAbs)

/-- Hamming weight `|ε| = #{a : ε a = true}` of a cube vertex `ε : Fin L → Bool`. -/
def boolCard {L : ℕ} (ε : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun a => ε a = true)).card

/-- Inner product `ε · h = ∑_{ε a = true} h a` for `ε : Fin L → Bool` and `h : Fin L → ℤ`. -/
def boolDot {L : ℕ} (ε : Fin L → Bool) (h : Fin L → ℤ) : ℤ :=
  ∑ a : Fin L, if ε a then h a else 0

/-- Subinterval of `[1, N]` as a finite subset of `ℤ` satisfying `[a, b] ⊆ [1, N]`. -/
def IsSubintervalOf (N : ℕ) (I : Finset ℤ) : Prop :=
  (∀ n ∈ I, (1 : ℤ) ≤ n ∧ n ≤ (N : ℤ)) ∧
    ∀ a ∈ I, ∀ b ∈ I, ∀ c : ℤ, a ≤ c → c ≤ b → c ∈ I

/-! ## 2. Measure-preserving group actions and commuting extensions -/

/-- Measure-preserving action of an additive abelian group `G` on `(X, μ)`. -/
structure MPAction (G X : Type*) [AddCommGroup G] [MeasurableSpace X] (μ : Measure X) where
  act : G → X → X
  act_zero : ∀ x, act 0 x = x
  act_add : ∀ g h x, act (g + h) x = act g (act h x)
  mp : ∀ g, MeasurePreserving (act g) μ μ

/-- Measure-preserving `ℤ^r`-action on `(X, μ)`. -/
abbrev ZrAction (r : ℕ) (X : Type*) [MeasurableSpace X] (μ : Measure X) :=
  MPAction (Fin r → ℤ) X μ

/-- Pullback of a `G`-action to a `ℤ^r`-action via generators `T_gens : Fin r → G`. -/
def MPAction.pullbackZr {G X : Type*} [AddCommGroup G] [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} (A : MPAction G X μ) (T_gens : Fin r → G) : ZrAction r X μ where
  act v x := A.act (∑ c : Fin r, v c • T_gens c) x
  act_zero x := by simp [A.act_zero]
  act_add v w x := by
    have hsum : (∑ c : Fin r, (v + w) c • T_gens c) =
        (∑ c : Fin r, v c • T_gens c) + ∑ c : Fin r, w c • T_gens c := by
      simp [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
    rw [hsum, A.act_add]
  mp v := A.mp (∑ c : Fin r, v c • T_gens c)

/-- Pullback homomorphism `φ_T : ℤ^r →+ ℤ` defined by `φ_T(v) = φ(∑ c, v c • T_gens c)`. -/
def pullbackHom {G : Type*} [AddCommGroup G] {r : ℕ}
    (φ : G →+ ℤ) (T_gens : Fin r → G) : (Fin r → ℤ) →+ ℤ where
  toFun v := φ (∑ c : Fin r, v c • T_gens c)
  map_zero' := by simp
  map_add' v w := by
    simp [Pi.add_apply, add_zsmul, Finset.sum_add_distrib, map_add]

/-- Commuting measure-preserving factor map `π : (Y, μY, TY) → (X, μX, TX)`. -/
structure IsCommutingExtension {G X Y : Type*} [AddCommGroup G]
    [MeasurableSpace X] [MeasurableSpace Y] {μX : Measure X} {μY : Measure Y}
    (TX : MPAction G X μX) (TY : MPAction G Y μY) (π : Y → X) : Prop where
  mp : MeasurePreserving π μY μX
  equivariant : ∀ g y, π (TY.act g y) = TX.act g (π y)

/-! ## 3. Integer polynomial vectors, multivariate parameter polynomials, and transversality -/

/-- Integer-coefficient polynomial vector `P ∈ ℤ^r[n]`. -/
abbrev PolyVec (r : ℕ) := Fin r → Polynomial ℤ

/-- Evaluation `P(n) ∈ ℤ^r` at `n : ℤ`. -/
def evalPolyVec {r : ℕ} (P : PolyVec r) (n : ℤ) : Fin r → ℤ :=
  fun c => (P c).eval n

/-- Degree `deg(P) = max_c deg(P_c)` (with `deg(0) = 0`). -/
def degPolyVec {r : ℕ} (P : PolyVec r) : ℕ :=
  Finset.univ.sup (fun c => (P c).natDegree)

/-- Leading vector `lead(P) ∈ ℤ^r` (the coefficient vector of `n^{deg(P)}`). -/
def leadPolyVec {r : ℕ} (P : PolyVec r) : Fin r → ℤ :=
  fun c => (P c).coeff (degPolyVec P)

/-- Nonconstancy of `P ∈ ℤ^r[n]`: `deg(P) ≥ 1`. -/
def IsNonconstPolyVec {r : ℕ} (P : PolyVec r) : Prop :=
  1 ≤ degPolyVec P

/-- Composition `φ ∘ P ∈ ℤ[n]` of a homomorphism `φ : ℤ^r →+ ℤ` with `P ∈ ℤ^r[n]`. -/
def compHom {r : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (P : PolyVec r) : Polynomial ℤ :=
  ∑ c : Fin r, Polynomial.C (φ (Pi.single c 1)) * P c

/-- Polynomial `l`-transversality `(6)`:
`deg(φ ∘ P_l) = deg(P_l) ≥ 1` and `deg(φ ∘ (P_l - P_m)) = deg(P_l - P_m) ≥ 1` for all `m ≠ l`. -/
def IsPolyTransverse {r k : ℕ} (P : Fin k → PolyVec r) (l : Fin k)
    (φ : (Fin r → ℤ) →+ ℤ) : Prop :=
  (compHom φ (P l)).natDegree = degPolyVec (P l) ∧
  1 ≤ degPolyVec (P l) ∧
  ∀ m : Fin k, m ≠ l →
    (compHom φ (P l - P m)).natDegree = degPolyVec (P l - P m) ∧
    1 ≤ degPolyVec (P l - P m)

/-- Multivariate integer polynomial vector `R ∈ ℤ^r[x_1, …, x_t]`. -/
abbrev MvPolyVec (r t : ℕ) := Fin r → MvPolynomial (Fin t) ℤ

/-- Evaluation `R(x) ∈ ℤ^r` at `x : Fin t → ℤ`. -/
def evalMvPolyVec {r t : ℕ} (R : MvPolyVec r t) (x : Fin t → ℤ) : Fin r → ℤ :=
  fun c => MvPolynomial.eval x (R c)

/-- Total degree `deg(R) = max_c totalDegree(R_c)` of `R ∈ ℤ^r[x_1, …, x_t]`. -/
def degMvPolyVec {r t : ℕ} (R : MvPolyVec r t) : ℕ :=
  Finset.univ.sup (fun c => (R c).totalDegree)

/-- Composition `φ ∘ R ∈ ℤ[x_1, …, x_t]` of `φ : ℤ^r →+ ℤ` with `R ∈ ℤ^r[x_1, …, x_t]`. -/
def compHomMv {r t : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (R : MvPolyVec r t) : MvPolynomial (Fin t) ℤ :=
  ∑ c : Fin r, MvPolynomial.C (φ (Pi.single c 1)) * R c

/-- Partial total degree of `f ∈ ℤ[x_1, …, x_t]` in the subset of active variables `mask`. -/
def partialTotalDeg {t : ℕ} (mask : Fin t → Bool) (f : MvPolynomial (Fin t) ℤ) : ℕ :=
  f.support.sup (fun s => ∑ i ∈ Finset.univ.filter (fun i => mask i = true), s i)

/-- Partial total degree of a multivariate polynomial vector `R ∈ ℤ^r[x_1, …, x_t]`. -/
def partialTotalDegVec {r t : ℕ} (mask : Fin t → Bool) (R : MvPolyVec r t) : ℕ :=
  Finset.univ.sup (fun c => partialTotalDeg mask (R c))

/-- Parameterized polynomial vector `Q(n; y) ∈ ℤ^r[n, y_1, …, y_p]`,
represented as `Fin r → (ℤ[y_1, …, y_p])[n]`. -/
abbrev ParamPolyVec (r p : ℕ) := Fin r → Polynomial (MvPolynomial (Fin p) ℤ)

/-- `n`-degree `deg_n(Q)` of `Q ∈ ℤ^r[n, y_1, …, y_p]`. -/
def degN {r p : ℕ} (Q : ParamPolyVec r p) : ℕ :=
  Finset.univ.sup (fun c => (Q c).natDegree)

/-- Leading vector `lead_n(Q) ∈ ℤ^r[y_1, …, y_p]` of `Q`. -/
def leadN {r p : ℕ} (Q : ParamPolyVec r p) : MvPolyVec r p :=
  fun c => (Q c).coeff (degN Q)

/-- Evaluation `Q(n; y) ∈ ℤ^r` at `n : ℤ` and `y : Fin p → ℤ`. -/
def evalParamPolyVec {r p : ℕ} (Q : ParamPolyVec r p) (n : ℤ) (y : Fin p → ℤ) : Fin r → ℤ :=
  fun c => MvPolynomial.eval y ((Q c).eval (MvPolynomial.C n))

/-- Composition `φ ∘ Q ∈ (ℤ[y_1, …, y_p])[n]` of `φ : ℤ^r →+ ℤ` with `Q`. -/
def compHomParam {r p : ℕ} (φ : (Fin r → ℤ) →+ ℤ) (Q : ParamPolyVec r p) :
    Polynomial (MvPolynomial (Fin p) ℤ) :=
  ∑ c : Fin r, Polynomial.C (MvPolynomial.C (φ (Pi.single c 1))) * Q c

/-- Projection `ρ(w, m) = w + m v` from `ℤ^{r+1}` to `ℤ^r` (Theorem 1(d)). -/
def cocycleProjHom {r : ℕ} (v : Fin r → ℤ) : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun x c := x c.castSucc + x (Fin.last r) * v c
  map_zero' := by ext c; simp
  map_add' x y := by ext c; simp [add_mul]; ring

/-- Projection of a multivariate polynomial vector in `ℤ^{r+1}[x]` along `ρ(w, m) = w + m v`. -/
def projMvPolyVec {r t : ℕ} (v : Fin r → ℤ) (R : MvPolyVec (r + 1) t) : MvPolyVec r t :=
  fun c => R c.castSucc + MvPolynomial.C (v c) * R (Fin.last r)

/-! ## 4. Multiplicative box differences, ergodic averages, Gowers norms, and cocycle twists -/

/-- `L`-fold multiplicative box difference
`(Δ_{T^{R_0}}^{u_0} ⋯ Δ_{T^{R_{L-1}}}^{u_{L-1}} f)(x)`. -/
def boxProd {X : Type*} {r L : ℕ} (T : (Fin r → ℤ) → X → X)
    (R : Fin L → Fin r → ℤ) (u : Fin L → ℤ) (f : X → ℂ) (x : X) : ℂ :=
  ∏ ε : Fin L → Bool,
    conjPow (boolCard ε) (f (T (∑ a : Fin L, if ε a then u a • R a else 0) x))

/-- Untwisted polynomial multiple ergodic product `g_x(n) = ∏_m f_m(T^{P_m(n)} x)`. -/
def polyProd {X : Type*} {r k : ℕ} (T : (Fin r → ℤ) → X → X)
    (P : Fin k → PolyVec r) (f : Fin k → X → ℂ) (x : X) (n : ℤ) : ℂ :=
  ∏ m : Fin k, f m (T (evalPolyVec (P m) n) x)

/-- Weighted polynomial ergodic average `A_N(x; w) = N⁻¹ ∑_{n=1}^N w_n a(n)`. -/
def weightedAvg (N : ℕ) (w : ℕ → ℂ) (a : ℤ → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), w n.toNat * a n

/-- Unweighted interval average `N⁻¹ ∑_{n ∈ I} a(n)`. -/
def intervalAvg (N : ℕ) (I : Finset ℤ) (a : ℤ → ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ I, a n

/-- Truncated sequence `ã(n) = a(n) 1_{[1, N]}(n)`. -/
def truncSeq (N : ℕ) (a : ℤ → ℂ) (n : ℤ) : ℂ :=
  if (1 : ℤ) ≤ n ∧ n ≤ (N : ℤ) then a n else 0

/-- Raw Gowers box sum `N^{-(q+1)} ∑_{n ∈ [1,N]} ∑_{h ∈ (-N,N)^q} ∏_ε C^{|ε|} ã(n + ε·h)`
for `q ≥ 1` and `N ≥ 1`. -/
def gowersBoxSum (q N : ℕ) (a : ℤ → ℂ) : ℂ :=
  ((N : ℂ) ^ (q + 1))⁻¹ *
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.Ioo (-(N : ℤ)) (N : ℤ)),
        ∏ ε : Fin q → Bool, conjPow (boolCard ε) (truncSeq N a (n + boolDot ε h))

/-- Normalized finite-interval Gowers uniformity norm `‖ã‖_{U^q([1, N])}` `(2)`. -/
def gowersNorm (q N : ℕ) (a : ℤ → ℂ) : ℝ :=
  if q = 0 then 0
  else if q = 1 then ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), a n‖
  else Real.rpow (max 0 (gowersBoxSum q N a).re) (((2 : ℝ) ^ q)⁻¹)

/-- Nonnegative-time unitary cocycle `A_m(x)` (`m ≥ 0`) along `R`. -/
def cocycleNat {X : Type*} {d0 : ℕ} (R : X → X)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) :
    ℕ → X → Matrix.unitaryGroup (Fin d0) ℂ
  | 0, _ => 1
  | m + 1, x => A (R^[m] x) * cocycleNat R A m x

/-- Two-sided unitary `ℤ`-cocycle `A_m(x)` `(3)` along an invertible transformation `R`. -/
def cocycleInt {X : Type*} {d0 : ℕ} (R R_inv : X → X)
    (A : X → Matrix.unitaryGroup (Fin d0) ℂ) :
    ℤ → X → Matrix.unitaryGroup (Fin d0) ℂ
  | Int.ofNat m, x => cocycleNat R A m x
  | Int.negSucc m, x => (cocycleNat R A (m + 1) (R_inv^[m + 1] x))⁻¹

/-- Admissible unitary `ℤ`-cocycle twist relative to slot `l` (Theorem 1(d)). -/
structure AdmissibleCocycle {X : Type*} [MeasurableSpace X] {r k : ℕ}
    {μ : Measure X} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k) where
  hk : 3 ≤ k
  d0 : ℕ
  hd0 : 1 ≤ d0
  i : Fin k
  j : Fin k
  hij : i ≠ j
  hil : i ≠ l
  hjl : j ≠ l
  v : Fin r → ℤ
  q : Polynomial ℤ
  hPq : ∀ c : Fin r, (P i - P j) c = q * Polynomial.C (v c)
  hdeg : q.natDegree ≤ degPolyVec (P l - P i)
  A : X → Matrix.unitaryGroup (Fin d0) ℂ
  hA : Measurable A
  a : Fin d0
  b : Fin d0

/-- Optionally cocycle-twisted polynomial product `g_x^{(A)}(n)`.
When `optA = none`, this equals the untwisted product `polyProd T P f x n`. -/
def twistedPolyProd {X : Type*} [MeasurableSpace X] {r k : ℕ}
    {μ : Measure X} (T : ZrAction r X μ) (P : Fin k → PolyVec r) (l : Fin k)
    (optA : Option (AdmissibleCocycle T P l)) (f : Fin k → X → ℂ) (x : X) (n : ℤ) : ℂ :=
  match optA with
  | none => polyProd T.act P f x n
  | some C =>
      (cocycleInt (T.act C.v) (T.act (-C.v)) C.A (C.q.eval n)
        (T.act (evalPolyVec (P C.j) n) x)).1 C.a C.b *
      polyProd T.act P f x n

/-! ## 5. Nilsequences and the three published external inputs (`[HK]`, `[Leibman]`, `[MST]`) -/

/-- A basic `s`-step nilsequence `w_n = F(τ^n · x_0)` on a compact `s`-step Lie nilmanifold `N / Γ`,
where `N` is a finite-dimensional real nilpotent Lie group of class `≤ s` and `Γ` is a discrete
cocompact subgroup (Host–Kra [HK, Definitions 1.1–1.2]). -/
def BasicNilsequence (s : ℕ) (w : ℕ → ℂ) : Prop :=
  ∃ (d : ℕ) (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin d)) N) (_ : Group N)
    (_ : LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
           ((⊤ : ℕ∞) : WithTop ℕ∞) N)
    (Γ : Subgroup N) (_ : DiscreteTopology Γ)
    (_ : Group.IsNilpotent N) (_ : CompactSpace (N ⧸ Γ))
    (F : C(N ⧸ Γ, ℂ)) (τ : N) (x₀ : N ⧸ Γ),
      Group.nilpotencyClass N ≤ s ∧ ∀ n : ℕ, w n = F (τ ^ n • x₀)

/-- An `s`-step nilsequence: uniform limit in `ℓ^∞(ℕ)` of basic `s`-step nilsequences. -/
def IsNilsequence (s : ℕ) (w : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℂ, BasicNilsequence s u ∧ ∀ n : ℕ, 1 ≤ n → ‖w n - u n‖ ≤ ε

/-- A nilsequence of some finite step `s ≥ 1`. -/
def IsAnyNilsequence (w : ℕ → ℂ) : Prop :=
  ∃ s : ℕ, 1 ≤ s ∧ IsNilsequence s w

/-- External published input `[HK]` (Host–Kra 2009, Prop. 2.2, Def. 2.3, Cor. 2.14):
for `q ≥ 2`, if a `1`-bounded sequence `a` has property `P(q)` along a strictly increasing
sequence `Nseq` with cube correlation limits `c_h` whose Cesàro mean vanishes as `H → ∞`,
then `Nseq(j)⁻¹ ∑_{n=1}^{Nseq(j)} w_n a(n) → 0` for every `(q - 1)`-step nilsequence `w`. -/
def HostKraCriterionInput : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
    ∀ (a : ℕ → ℂ), (∀ n, ‖a n‖ ≤ 1) →
    ∀ (Nseq : ℕ → ℕ), StrictMono Nseq →
    ∀ (c : (Fin q → ℤ) → ℂ),
      (∀ h : Fin q → ℤ,
        Tendsto (fun j : ℕ =>
          ((Nseq j : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ),
            ∏ ε : Fin q → Bool,
              conjPow (boolCard ε)
                (if 1 ≤ n + boolDot ε h then a (n + boolDot ε h).toNat else 0))
          atTop (𝓝 (c h))) →
      Tendsto (fun H : ℕ =>
        (((H : ℝ) ^ q)⁻¹) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin q => Finset.range H),
            ‖c (fun i => (h i : ℤ))‖)
        atTop (𝓝 0) →
      ∀ (w : ℕ → ℂ), IsNilsequence (q - 1) w →
        Tendsto (fun j : ℕ =>
          ((Nseq j : ℂ)⁻¹) * ∑ n ∈ Finset.Icc (1 : ℤ) (Nseq j : ℤ),
            w n.toNat * a n.toNat)
          atTop (𝓝 0)

/-- Integer-exponent polynomial sequence `g(n) = a_0^{p_0(n)} ⋯ a_{m-1}^{p_{m-1}(n)}` in a group `N`
(Leibman [Leibman, §1.1]). -/
def IsPolyGroupSeq {N : Type*} [Group N] (g : ℤ → N) : Prop :=
  ∃ (m : ℕ) (a : Fin m → N) (p : Fin m → Polynomial ℤ),
    ∀ n : ℤ, g n = (List.ofFn (fun i => (a i) ^ ((p i).eval n))).prod

/-- External published input `[Leibman]` (Leibman 2005, Theorem A):
for every compact nilmanifold `N / Γ`, every polynomial sequence `g : ℤ → N`, every `F ∈ C(N / Γ)`,
and every `x₀ ∈ N / Γ`, the averages `M⁻¹ ∑_{n=1}^M F(g(n) · x₀)` converge as `M → ∞`. -/
def LeibmanPolyInput : Prop :=
  ∀ (d : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [Group N]
    [LieGroup (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      ((⊤ : ℕ∞) : WithTop ℕ∞) N]
    (Γ : Subgroup N) [DiscreteTopology Γ] [Group.IsNilpotent N] [CompactSpace (N ⧸ Γ)]
    (g : ℤ → N), IsPolyGroupSeq g →
    ∀ (F : C(N ⧸ Γ, ℂ)) (x₀ : N ⧸ Γ),
      ∃ L : ℂ, Tendsto (fun M : ℕ =>
        (M : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ), F (g n • x₀))
        atTop (𝓝 L)

/-- External published input `[MST]` (Mirek–Stein–Trojan 2019, Theorem C & §4):
for every `r ≥ 1` and degree bound `D`, there is a constant `C > 0` (independent of coefficients)
such that for every `P0 ∈ ℤ^r[n]` with `deg(P0) ≤ D` and `P0(0) = 0`, the discrete polynomial
Radon maximal operator is bounded on `ℓ^2(ℤ^r)`. -/
def MSTMaximalInput : Prop :=
  ∀ (r D : ℕ), 1 ≤ r →
    ∃ C : ℝ, 0 < C ∧
      ∀ (P0 : PolyVec r), degPolyVec P0 ≤ D → evalPolyVec P0 0 = 0 →
        ∀ (F : (Fin r → ℤ) → ℝ), (Function.support F).Finite →
          (∑' v : Fin r → ℤ,
            (⨆ (N : ℕ) (_ : 1 ≤ N),
              ENNReal.ofReal |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
                F (v + evalPolyVec P0 n)|) ^ 2)
          ≤ ENNReal.ofReal (C ^ 2 * ∑' v : Fin r → ℤ, (F v) ^ 2)

/-! ## 6. Covariant filtrations, finite measurable partitions, Shannon/dynamical entropy, Pinsker -/

/-- A `G`-covariant `φ`-filtration `(F_m)_{m ∈ ℤ}` on `(X, mX, μ)` satisfying `(7)`:
`F_{m-1} ≤ F_m ≤ mX` and `g⁻¹ F_m = F_{m + φ(g)}`. -/
structure CovariantFiltration {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    {μ : Measure X} (A : MPAction G X μ) (φ : G →+ ℤ) where
  F : ℤ → MeasurableSpace X
  le_ambient : ∀ m : ℤ, F m ≤ mX
  mono : Monotone F
  covariant : ∀ g : G, ∀ m : ℤ, (F m).comap (A.act g) = F (m + φ g)

/-- Join `F_∞ = ⨆_m F_m` of a covariant filtration. -/
def CovariantFiltration.top {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {A : MPAction G X μ} {φ : G →+ ℤ}
    (CF : CovariantFiltration A φ) : MeasurableSpace X :=
  ⨆ m : ℤ, CF.F m

/-- Tail `F_{-∞} = ⨅_m F_m` of a covariant filtration. -/
def CovariantFiltration.tail {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} {A : MPAction G X μ} {φ : G →+ ℤ}
    (CF : CovariantFiltration A φ) : MeasurableSpace X :=
  ⨅ m : ℤ, CF.F m

/-- `μ`-null completion of a sub-`σ`-algebra `m ≤ mX`. -/
def nullComplete {X : Type*} [mX : MeasurableSpace X] (μ : Measure X)
    (m : MeasurableSpace X) : MeasurableSpace X :=
  mX ⊓ (m ⊔ MeasurableSpace.generateFrom {s : Set X | MeasurableSet[mX] s ∧ μ s = 0})

/-- Joint polynomial half-space tail factor `Π_{half, l, P}(X)` (modulo `μ`-null sets, Theorem 2(c)). -/
def jointHalfSpaceTail {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X]
    (μ : Measure X) {r k : ℕ} (A : MPAction G X μ) (T_gens : Fin r → G)
    (P : Fin k → PolyVec r) (l : Fin k) : MeasurableSpace X :=
  mX ⊓ ⨅ (φ : G →+ ℤ) (_ : IsPolyTransverse P l (pullbackHom φ T_gens))
         (CF : CovariantFiltration A φ) (_ : nullComplete μ CF.top = mX),
           nullComplete μ CF.tail

/-- A finite measurable partition `Q` of `(X, mX)`. -/
structure MeasPartition {X : Type*} (mX : MeasurableSpace X) where
  n : ℕ
  parts : Fin n → Set X
  meas : ∀ i, MeasurableSet[mX] (parts i)
  disj : Pairwise (fun i j => Disjoint (parts i) (parts j))
  cover : ⋃ i, parts i = Set.univ

/-- The finite sub-`σ`-algebra generated by a finite measurable partition `Q`. -/
def MeasPartition.sigma {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) : MeasurableSpace X :=
  MeasurableSpace.generateFrom (Set.range Q.parts)

/-- Pullback of a finite measurable partition by a measurable map `g : X → X`. -/
def MeasPartition.comap {X : Type*} {mX : MeasurableSpace X}
    (Q : MeasPartition mX) {g : X → X} (hg : Measurable[mX, mX] g) : MeasPartition mX where
  n := Q.n
  parts i := g ⁻¹' (Q.parts i)
  meas i := hg (Q.meas i)
  disj i j hij := (Q.disj hij).preimage g
  cover := by rw [← Set.preimage_iUnion, Q.cover, Set.preimage_univ]

/-- Join `Q ∨ R` of two finite measurable partitions. -/
def MeasPartition.join {X : Type*} {mX : MeasurableSpace X}
    (Q R : MeasPartition mX) : MeasPartition mX where
  n := Q.n * R.n
  parts p :=
    let e := finProdFinEquiv.symm p
    Q.parts e.1 ∩ R.parts e.2
  meas p := (Q.meas _).inter (R.meas _)
  disj p q hpq := by
    have hne : finProdFinEquiv.symm p ≠ finProdFinEquiv.symm q :=
      fun h => hpq (finProdFinEquiv.symm.injective h)
    by_cases h1 : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · have h2 : (finProdFinEquiv.symm p).2 ≠ (finProdFinEquiv.symm q).2 :=
        fun h => hne (Prod.ext h1 h)
      exact (R.disj h2).mono Set.inter_subset_right Set.inter_subset_right
    · exact (Q.disj h1).mono Set.inter_subset_left Set.inter_subset_left
  cover := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hxQ : x ∈ ⋃ i, Q.parts i := by rw [Q.cover]; trivial
    have hxR : x ∈ ⋃ j, R.parts j := by rw [R.cover]; trivial
    rcases Set.mem_iUnion.mp hxQ with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hxR with ⟨j, hj⟩
    exact ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩

/-- Trivial one-atom partition `{Set.univ}`. -/
def MeasPartition.trivial {X : Type*} (mX : MeasurableSpace X) : MeasPartition mX where
  n := 1
  parts _ := Set.univ
  meas _ := MeasurableSet.univ
  disj i j hij := absurd (Subsingleton.elim i j) hij
  cover := Set.iUnion_const Set.univ

/-- Shannon entropy `H(Q) = ∑_i -μ(Q_i) log μ(Q_i)` (natural logarithm, `0 log 0 = 0`). -/
def shannonEntropy {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (Q : MeasPartition mX) : ℝ :=
  ∑ i : Fin Q.n, Real.negMulLog (μ (Q.parts i)).toReal

/-- Conditional Shannon entropy `H(Q | mG) = ∫ ∑_i -E[1_{Q_i} | mG] log E[1_{Q_i} | mG] dμ`. -/
def condEntropy {X : Type*} [mX : MeasurableSpace X]
    (μ : Measure X) (Q : MeasPartition mX) (mG : MeasurableSpace X) : ℝ :=
  ∫ x, ∑ i : Fin Q.n,
    Real.negMulLog ((μ[(Q.parts i).indicator (fun _ => (1 : ℝ)) | mG]) x) ∂μ

/-- Finite-list join of pullbacks `⋁_{g ∈ L} g⁻¹ Q` for an action `A`. -/
def joinAlongList {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X] {μ : Measure X}
    (A : MPAction G X μ) (Q : MeasPartition mX) : List G → MeasPartition mX
  | [] => MeasPartition.trivial mX
  | g :: gs => (Q.comap (A.mp g).measurable).join (joinAlongList A Q gs)

/-- Følner box `B_N = [-N, N]^{r-1} × [0, N-1]` in `ℤ^r` (when `r ≥ 1`, else `{0}`). -/
def folnerBoxZr (r N : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset (fun c : Fin r =>
    if c.val + 1 = r then Finset.Ico (0 : ℤ) (N : ℤ)
    else Finset.Icc (-(N : ℤ)) (N : ℤ))

/-- Dynamical entropy `h_{ℤ^r}(Q)` of a finite partition along the Følner boxes `B_N`. -/
def dynEntropyZr {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (Q : MeasPartition mX) : ℝ :=
  Filter.liminf (fun N : ℕ =>
    ((folnerBoxZr r N).card : ℝ)⁻¹ *
      shannonEntropy μ (joinAlongList T Q (folnerBoxZr r N).toList)) atTop

/-- Dynamical entropy `h_G(Q)` for a finitely generated abelian group `G` along a Følner
sequence `F : ℕ → Finset G` (defined as the infimum over finite Følner averages or along
a fixed Følner sequence; for `G = F_tor × ℤ^{r_1}` this equals `h_{G_1}(Q') / |F_tor|`). -/
def IsFolnerSeq {G : Type*} [AddCommGroup G] (F : ℕ → Finset G) : Prop :=
  (∀ N, 1 ≤ (F N).card) ∧
  ∀ g : G, Tendsto (fun N : ℕ =>
    (((F N).filter (fun x => x + g ∉ F N)).card : ℝ) / ((F N).card : ℝ))
    atTop (𝓝 0)

/-- Dynamical entropy `h_G(Q)` along a Følner sequence `F`. -/
def dynEntropyFolner {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X] {μ : Measure X}
    (A : MPAction G X μ) (F : ℕ → Finset G) (Q : MeasPartition mX) : ℝ :=
  Filter.liminf (fun N : ℕ =>
    ((F N).card : ℝ)⁻¹ * shannonEntropy μ (joinAlongList A Q (F N).toList)) atTop

/-- Pinsker `σ`-algebra `Π_{ℤ^r}(X)` generated by all finite partitions with `h_{ℤ^r}(Q) = 0`. -/
def pinskerZr {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) : MeasurableSpace X :=
  ⨆ (Q : MeasPartition mX) (_ : dynEntropyZr T Q = 0), Q.sigma

/-- Pinsker `σ`-algebra `Π_G(X)` for an infinite finitely generated abelian group `G`
(along a Følner sequence `F`; `mX` when `G` is finite). -/
def pinskerG {G X : Type*} [AddCommGroup G] [mX : MeasurableSpace X] {μ : Measure X}
    (A : MPAction G X μ) (F : ℕ → Finset G) : MeasurableSpace X :=
  if Finite G then mX
  else ⨆ (Q : MeasPartition mX) (_ : dynEntropyFolner A F Q = 0), Q.sigma

/-- Half-space `σ`-algebra `H_m(Q) = ⋁_{φ(v) ≤ m} T^{-v} Q`. -/
def halfSpaceSigma {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (φ : (Fin r → ℤ) →+ ℤ) (Q : MeasPartition mX) (m : ℤ) :
    MeasurableSpace X :=
  ⨆ (v : Fin r → ℤ) (_ : φ v ≤ m), (Q.sigma).comap (T.act v)

/-- Half-space tail `T_φ(Q) = ⋂_{m ∈ ℤ} H_m(Q)`. -/
def halfSpaceTail {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {r : ℕ}
    (T : ZrAction r X μ) (φ : (Fin r → ℤ) →+ ℤ) (Q : MeasPartition mX) :
    MeasurableSpace X :=
  ⨅ m : ℤ, halfSpaceSigma T φ Q m

/-! ## 7. Order-5 non-associative loop, bipermutive CA, and Ledrappier system (Theorem 4) -/

/-- Explicit order-5 non-associative loop multiplication table from Section 4. -/
def loop5Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, _ => y
  | _, 0 => x
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 4
  | 1, 4 => 2
  | 2, 1 => 3
  | 2, 2 => 4
  | 2, 3 => 0
  | 2, 4 => 1
  | 3, 1 => 4
  | 3, 2 => 1
  | 3, 3 => 2
  | 3, 4 => 0
  | 4, 1 => 2
  | 4, 2 => 0
  | 4, 3 => 1
  | 4, 4 => 3
  | _, _ => 0

/-- A finite quasigroup `(A_0, *)`: left and right multiplication by every element is bijective. -/
def IsQuasigroup {A₀ : Type*} (op : A₀ → A₀ → A₀) : Prop :=
  (∀ a : A₀, Function.Bijective (fun b => op a b)) ∧
  (∀ b : A₀, Function.Bijective (fun a => op a b))

/-- Isotopy between two binary operations on `A` and `B`. -/
def AreIsotopic {A B : Type*} (opA : A → A → A) (opB : B → B → B) : Prop :=
  ∃ (α β γ : A ≃ B), ∀ x y : A, γ (opA x y) = opB (α x) (β y)

/-- Bipermutive cellular automaton `Φ(x)_n = x_n * x_{n+1}` on `A_0^ℤ`. -/
def bipermutiveCA {A₀ : Type*} (op : A₀ → A₀ → A₀) (x : ℤ → A₀) : ℤ → A₀ :=
  fun n => op (x n) (x (n + 1))

/-- Spatial shift `σ(x)_n = x_{n+1}` on `A_0^ℤ`. -/
def spatialShift {A₀ : Type*} (x : ℤ → A₀) : ℤ → A₀ :=
  fun n => x (n + 1)

/-- Laurent polynomial ring `K[u_1^{±1}, …, u_d^{±1}]` as `AddMonoidAlgebra K (Fin d → ℤ)`. -/
abbrev LaurentPoly (K : Type*) [CommRing K] (d : ℕ) :=
  AddMonoidAlgebra K (Fin d → ℤ)

/-- Ledrappier's three-dot system `X_Led ⊂ (ℤ/2ℤ)^{ℤ^2}`:
configurations `x : (Fin 2 → ℤ) → ZMod 2` satisfying `x(a,b) + x(a+1,b) + x(a,b+1) = 0`. -/
def LedrappierSpace : Type :=
  { x : (Fin 2 → ℤ) → ZMod 2 //
    ∀ v : Fin 2 → ℤ, x v + x (v + Pi.single 0 1) + x (v + Pi.single 1 1) = 0 }

/-- `ℤ^2`-shift action on Ledrappier's three-dot system. -/
def ledrappierShift (w : Fin 2 → ℤ) (x : LedrappierSpace) : LedrappierSpace :=
  ⟨fun v => x.1 (v + w), fun v => by
    dsimp only
    have h := x.2 (v + w)
    have h0 : v + Pi.single 0 1 + w = v + w + Pi.single 0 1 := by abel
    have h1 : v + Pi.single 1 1 + w = v + w + Pi.single 1 1 := by abel
    rw [h0, h1]
    exact h⟩

/-! ## 8. Stationary real Gaussian `ℤ^r`-actions and Fourier coefficients on `𝕋^r` (Theorem 5) -/

/-- Fourier coefficient `σ̂(w) = ∫_{𝕋^r} e(w · θ) dσ(θ)` of a finite Borel measure `σ` on `𝕋^r`,
where `𝕋 = AddCircle (1 : ℝ)` is parameterized via `[0, 1) → AddCircle 1` or `AddCircle.toCircle`. -/
def torusChar {r : ℕ} (w : Fin r → ℤ) (θ : Fin r → AddCircle (1 : ℝ)) : ℂ :=
  ∏ c : Fin r, (AddCircle.toCircle (θ c) : ℂ) ^ (w c)

/-- Fourier transform `σ̂(w) = ∫_{𝕋^r} e(w · θ) dσ(θ)` of a measure `σ` on `𝕋^r`. -/
def torusFourier {r : ℕ} (σ : Measure (Fin r → AddCircle (1 : ℝ))) (w : Fin r → ℤ) : ℂ :=
  ∫ θ, torusChar w θ ∂σ

/-- A measure `σ` on `𝕋^r` is symmetric if pushforward by `θ ↦ -θ` preserves `σ`. -/
def IsSymmetricTorusMeasure {r : ℕ} (σ : Measure (Fin r → AddCircle (1 : ℝ))) : Prop :=
  σ.map (fun θ => -θ) = σ

/-- A stationary centered real Gaussian `ℤ^r`-action with spectral measure `σ` on `𝕋^r`. -/
structure StationaryGaussianAction (r : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (σ : Measure (Fin r → AddCircle (1 : ℝ))) where
  T : ZrAction r Ω μ
  X : (Fin r → ℤ) → Ω → ℝ
  isGaussian : IsGaussianProcess X μ
  measurable_X : ∀ u, Measurable (X u)
  generates : (⨆ u : Fin r → ℤ, (inferInstance : MeasurableSpace ℝ).comap (X u)) = mΩ
  stationary : ∀ v u ω, X u (T.act v ω) = X (u + v) ω
  centered : ∀ u, ∫ ω, X u ω ∂μ = 0
  cov_eq : ∀ u w, ∫ ω, X u ω * X w ω ∂μ = (torusFourier σ (u - w)).re
  symm : IsSymmetricTorusMeasure σ
  finite_σ : IsFiniteMeasure σ

/-- Minimum `ℓ^∞`-separation `Δ(F) = min_{u ≠ w ∈ F} ‖u - w‖_∞` of a finite subset `F ⊂ ℤ^r`
(equals `0` when `F.card ≤ 1`). -/
def minInfSep {r : ℕ} (F : Finset (Fin r → ℤ)) : ℕ :=
  ((F.offDiag).image (fun p => vecInfNorm (p.1 - p.2))).min.getD 0

/-! ## 9. Explicit Bernoulli product space for Sharpness (Theorem 6) -/

/-- Fair coin probability measure on `Bool` (`1/2` on `true`, `1/2` on `false`). -/
def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]

/-- Two-sided fair Bernoulli sequence space `{-1, 1}^ℤ` encoded as `ℤ → Bool`. -/
abbrev BernoulliSeq := ℤ → Bool

/-- Fair product measure on `ℤ → Bool`. -/
def bernoulliMeasure : Measure BernoulliSeq :=
  Measure.infinitePi (fun _ : ℤ => fairBoolMeasure)

instance : IsProbabilityMeasure bernoulliMeasure := by
  dsimp [bernoulliMeasure]
  infer_instance

/-- Left shift `(S x)_j = x_{j + 1}` on `ℤ → Bool`. -/
def bernoulliShift (x : BernoulliSeq) : BernoulliSeq :=
  fun j => x (j + 1)

/-- Sign observable `±1` at coordinate `j` of a Bernoulli sequence. -/
def bernoulliCoordSign (j : ℤ) (x : BernoulliSeq) : ℂ :=
  if x j then 1 else -1

/-- Product Bernoulli space `X = X_1 × X_2` for Theorem 6. -/
abbrev SharpnessSpace := BernoulliSeq × BernoulliSeq

/-- Product fair Bernoulli measure on `X_1 × X_2`. -/
def sharpnessMeasure : Measure SharpnessSpace :=
  bernoulliMeasure.prod bernoulliMeasure

instance : IsProbabilityMeasure sharpnessMeasure := by
  dsimp [sharpnessMeasure]
  infer_instance

/-- `ℤ^2`-action `T_1 = S × id`, `T_2 = id × Q` on `X_1 × X_2`. -/
def sharpnessShift (v : Fin 2 → ℤ) (x : SharpnessSpace) : SharpnessSpace :=
  (fun j => x.1 (j + v 0), fun j => x.2 (j + v 1))

/-! ## 10. Non-vacuous concrete witnesses (verifying definitions & hypotheses are non-empty) -/

/-- Witness 1: `loop5Op` is a finite quasigroup with two-sided identity `0`, non-associative,
and containing the `2 × 2` Latin subsquare `{0, 1} × {0, 1}`. -/
theorem witness_loop5_basic :
    IsQuasigroup loop5Op ∧
    (∀ x, loop5Op 0 x = x ∧ loop5Op x 0 = x) ∧
    loop5Op (loop5Op 1 2) 3 ≠ loop5Op 1 (loop5Op 2 3) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_⟩
    · intro x y h; revert a x y h; decide
    · intro y; revert a y; decide
  · intro b
    refine ⟨?_, ?_⟩
    · intro x y h; revert b x y h; decide
    · intro y; revert b y; decide
  · decide
  · decide

/-- Witness 2: Non-trivial equal-degree polynomial tuple `(n^2, 2 n^2)` in `ℤ^1[n]`
is polynomially `0`-transverse under `φ(a) = a`. -/
theorem witness_poly_transverse :
    let P : Fin 2 → PolyVec 1 := fun m _ =>
      if m = 0 then Polynomial.X ^ 2 else Polynomial.C 2 * Polynomial.X ^ 2
    let φ : (Fin 1 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) 0
    IsPolyTransverse P 0 φ := by
  intro P φ
  have h0 : compHom φ (P 0) = Polynomial.X ^ 2 := by
    simp [compHom, P, φ]
  have hd0 : degPolyVec (P 0) = 2 := by
    simp [degPolyVec, P]
  refine ⟨by rw [h0, hd0]; simp, by rw [hd0]; decide, ?_⟩
  intro m hm
  have hm1 : m = 1 := by fin_cases m <;> simp_all
  subst hm1
  have hdiff : (P 0 - P 1) 0 = -(Polynomial.X ^ 2 : Polynomial ℤ) := by
    change P 0 0 - P 1 0 = _
    simp only [P, ↓reduceIte, one_ne_zero]
    have h2 : (Polynomial.C (2 : ℤ) : Polynomial ℤ) = 2 := rfl
    rw [h2]
    ring
  have hc : compHom φ (P 0 - P 1) = -(Polynomial.X ^ 2 : Polynomial ℤ) := by
    simp [compHom, φ]
    exact hdiff
  have hdd : degPolyVec (P 0 - P 1) = 2 := by
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    unfold degPolyVec
    rw [huniv, Finset.sup_singleton, hdiff]
    simp
  rw [hc, hdd]
  simp

/-- Witness 3: Non-trivial `BasicNilsequence 1` (`w_n = e(n α)` on the 1D compact Lie nilmanifold
`Multiplicative ℝ / ℤ`). -/
theorem witness_basicNilsequence_rot (α : ℝ) :
    BasicNilsequence 1 (fun n => e ((n : ℝ) * α)) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e1 : E1 ≃L[ℝ] ℝ := (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let _instChart : ChartedSpace E1 (Multiplicative E1) := chartedSpaceSelf E1
  let _instLie : LieGroup (modelWithCornersSelf ℝ E1) ((⊤ : ℕ∞) : WithTop ℕ∞) (Multiplicative E1) :=
    { compatible := (hasGroupoid_model_space E1
        (contDiffGroupoid ((⊤ : ℕ∞) : WithTop ℕ∞) (modelWithCornersSelf ℝ E1))).compatible
      contMDiff_mul := by
        change ContMDiff ((modelWithCornersSelf ℝ E1).prod (modelWithCornersSelf ℝ E1))
          (modelWithCornersSelf ℝ E1) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : E1 × E1 => p.1 + p.2)
        exact contMDiff_add (modelWithCornersSelf ℝ E1) ((⊤ : ℕ∞) : WithTop ℕ∞)
      contMDiff_inv := by
        change ContMDiff (modelWithCornersSelf ℝ E1) (modelWithCornersSelf ℝ E1)
          ((⊤ : ℕ∞) : WithTop ℕ∞) (fun a : E1 => -a)
        exact contMDiff_neg (modelWithCornersSelf ℝ E1) ((⊤ : ℕ∞) : WithTop ℕ∞) }
  let Γ : Subgroup (Multiplicative E1) :=
    Subgroup.zpowers (Multiplicative.ofAdd (e1.symm 1))
  have hΓ_disc : DiscreteTopology Γ := by
    rw [discreteTopology_iff_isOpen_singleton_one]
    have hball : IsOpen {x : Multiplicative E1 | ‖(Multiplicative.toAdd x : E1)‖ < (1 / 2 : ℝ)} :=
      isOpen_lt ((continuous_norm (E := E1)).comp (by exact continuous_id : Continuous (Multiplicative.toAdd : Multiplicative E1 → E1))) continuous_const
    have hpre : ((↑) : Γ → Multiplicative E1) ⁻¹' {x : Multiplicative E1 | ‖(Multiplicative.toAdd x : E1)‖ < (1 / 2 : ℝ)} = {1} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
        Subgroup.coe_one]
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
      have hnorm : ‖(Multiplicative.toAdd ((Multiplicative.ofAdd (e1.symm 1)) ^ k) : E1)‖ = |(k : ℝ)| := by
        have h1 : (Multiplicative.toAdd ((Multiplicative.ofAdd (e1.symm 1)) ^ k) : E1) = k • e1.symm 1 := by
          simp
        rw [h1, ← Int.cast_smul_eq_zsmul ℝ k, norm_smul, Real.norm_eq_abs]
        have hnorm1 : ‖e1.symm (1 : ℝ)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]
          simp [e1]
          left; rfl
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
          simp at this
          exact_mod_cast this
        subst hk0; norm_num
    rw [← hpre]
    exact hball.preimage continuous_subtypeVal
  have hcomp : CompactSpace (Multiplicative E1 ⧸ Γ) := by
    let K : Set (Multiplicative E1) := (fun t : ℝ => Multiplicative.ofAdd (e1.symm t)) '' Set.Icc (0 : ℝ) 1
    have hKc : IsCompact K := isCompact_Icc.image (e1.symm.continuous)
    have hsurj : ((QuotientGroup.mk (s := Γ)) '' K) = Set.univ := by
      ext q
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      let t : ℝ := e1 (Multiplicative.toAdd x)
      let k : ℤ := ⌊t⌋
      refine ⟨Multiplicative.ofAdd (e1.symm (t - k)), ⟨t - k, ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, rfl⟩, ?_⟩
      rw [QuotientGroup.eq]
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨k, ?_⟩
      apply Multiplicative.toAdd.injective
      apply e1.injective
      simp [t]
    rw [← isCompact_univ_iff, ← hsurj]
    exact hKc.image QuotientGroup.continuous_mk
  let F_aux : Multiplicative E1 → ℂ := fun x => e (e1 (Multiplicative.toAdd x))
  have hF_inv : ∀ x y : Multiplicative E1, QuotientGroup.leftRel Γ x y → F_aux x = F_aux y := by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy
    rcases Subgroup.mem_zpowers_iff.mp hxy with ⟨k, hk⟩
    have hsub : e1 (Multiplicative.toAdd y) = e1 (Multiplicative.toAdd x) + (k : ℝ) := by
      have h1 := congrArg (fun z => e1 (Multiplicative.toAdd z)) hk
      simp only [toAdd_zpow, toAdd_ofAdd, map_zsmul, ContinuousLinearEquiv.apply_symm_apply,
        zsmul_eq_mul, mul_one, toAdd_mul, toAdd_inv, map_add, map_neg] at h1
      linarith
    simp only [F_aux, e, hsub]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
    have h2pi : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(k : ℝ)) = 1 := by
      rw [show (2 * ↑Real.pi * Complex.I * ↑(k : ℝ) : ℂ) = ↑k * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h2pi, mul_one]
  let F : C(Multiplicative E1 ⧸ Γ, ℂ) :=
    ⟨Quotient.lift F_aux hF_inv,
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp e1.continuous))).quotient_lift _⟩
  refine ⟨1, Multiplicative E1, inferInstance, inferInstance, inferInstance, _instChart,
    inferInstance, _instLie, Γ, hΓ_disc, inferInstance, hcomp, F,
    Multiplicative.ofAdd (e1.symm α), 1, ?_, ?_⟩
  · rw [Group.nilpotencyClass_def]
    refine Nat.find_min' _ ?_
    rw [Subgroup.eq_top_iff']
    intro x
    change ∀ y : Multiplicative E1, x * y * x⁻¹ * y⁻¹ ∈ _
    intro y
    rw [show x * y * x⁻¹ * y⁻¹ = 1 by rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]]
    exact one_mem _
  · intro n
    have hsmul : (Multiplicative.ofAdd (e1.symm α)) ^ n • (1 : Multiplicative E1 ⧸ Γ) =
        QuotientGroup.mk ((Multiplicative.ofAdd (e1.symm α)) ^ n) := by
      change QuotientGroup.mk ((Multiplicative.ofAdd (e1.symm α)) ^ n * 1) = _
      rw [mul_one]
    rw [hsmul]
    simp only [F, F_aux]
    congr 1
    simp [nsmul_eq_mul]

/-- Witness 4: Non-trivial `MeasPartition` on `Bool` with positive Shannon entropy `log 2 > 0`. -/
def witnessBoolPartition : MeasPartition (inferInstance : MeasurableSpace Bool) where
  n := 2
  parts i := if i = 0 then {true} else {false}
  meas i := by fin_cases i <;> simp
  disj i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  cover := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases b
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

theorem witness_shannonEntropy_pos :
    0 < shannonEntropy fairBoolMeasure witnessBoolPartition := by
  have h0 : (fairBoolMeasure {true}).toReal = (1 / 2 : ℝ) := by
    simp [fairBoolMeasure]
  have h1 : (fairBoolMeasure {false}).toReal = (1 / 2 : ℝ) := by
    simp [fairBoolMeasure]
  have hsum : shannonEntropy fairBoolMeasure witnessBoolPartition =
      Real.negMulLog (1 / 2 : ℝ) + Real.negMulLog (1 / 2 : ℝ) := by
    unfold shannonEntropy
    change (∑ i : Fin 2, Real.negMulLog (fairBoolMeasure (witnessBoolPartition.parts i)).toReal) = _
    rw [Fin.sum_univ_two]
    simp [witnessBoolPartition, h0, h1]
  rw [hsum]
  simp only [Real.negMulLog]
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  nlinarith

end PolyGowersPET
