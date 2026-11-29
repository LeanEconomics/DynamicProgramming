import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import NumericalMethods
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import HMFunctionApproximation
import HMDifferentiationIntegration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import SearchAndMatching
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The analytical framework of weighted residuals methods

HM, §5.1–§5.2.3, pp. 231–240. The residual function `R(h, ·) : X → ℝ` of a policy function `h`,
the weighted space `L²_w` with the inner product (5.3), and the three test functions.

Proved:
* least squares as a projection (p. 231): the residual `e = y − Xb` is orthogonal to every
  `Xc` (`fw_ols_projection`, from Miao's `ni_normal_equations`);
* the inner product (5.3) of `L²(µ)` is `∫ f g dµ`, and `‖f‖ = 0` iff `f = 0` `µ`-a.e.
  (footnote 5; `eq_5_3`, `fw_norm_eq_zero_iff`);
* (5.4): `R = 0` `µ`-a.e. iff `∫ R² dµ = 0`, also in the density form `∫ R² w dλ = 0`
  (`eq_5_4`, `eq_5_4_density`);
* the Weierstrass bound below (5.4): a continuous residual on a compact set attains `m` and `M`,
  is square integrable, and `∫ R² dµ ≤ max(m², M²) µ(X)` (`fw_residual_bound`);
* (5.5)–(5.6): for any Hilbert basis `ψₙ`, `R = ∑ cₙψₙ` with `cₙ = ⟨R, ψₙ⟩`, and `R = 0` iff
  every `cₙ = 0`; in `L²(µ)`, `R = 0` a.e. iff `∫ R ψₙ dµ = 0` for all `n`
  (`eq_5_5`, `eq_5_6`, `eq_5_6_L2`);
* p. 239: the truncated conditions `cₙ = 0`, `n ≤ K`, say that `R` is orthogonal to the span of
  `ψ₁, …, ψ_K` (`fw_projection_iff`);
* §5.2.3: a (local) least-squares minimiser of a quadrature version of (5.9) satisfies
  `∑ ωᵢ R(γ, xᵢ) ∂R(γ, xᵢ)/∂γₖ = 0` (`fw_least_squares_foc`); the Galerkin conditions (5.10)
  are orthogonality to the span of the basis (`eq_5_10`); collocation (5.11) is integration
  against Dirac measures (`eq_5_11`).

The existence of a Hilbert basis of `L²_w` is Mathlib's `exists_hilbertBasis`; the completeness
of the Chebyshev polynomials in `L²_w` is not in Mathlib and is not claimed (the book does not
use it beyond the remark on p. 239).
-/

namespace HM.WeightedResiduals

open MeasureTheory

/-- HM, p. 231: the least-squares estimator `b = (XᵀX)⁻¹Xᵀy` solves `Xᵀe = 0`, `e = y − Xb`, so
the residual vector is orthogonal to every vector `Xc` of the column space (least squares is a
projection method in `ℝᴺ`). -/
theorem fw_ols_projection {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (h : IsUnit (X.transpose * X).det) (c : Fin n → ℝ) :
    X.transpose.mulVec (y - X.mulVec ((X.transpose * X)⁻¹.mulVec (X.transpose.mulVec y))) = 0 ∧
      dotProduct (X.mulVec c)
        (y - X.mulVec ((X.transpose * X)⁻¹.mulVec (X.transpose.mulVec y))) = 0 := by
  have h0 := Miao.NumericalMethods.ni_normal_equations X y h
  refine ⟨h0, ?_⟩
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h0,
    zero_dotProduct]

/-- **HM, (5.3)**, p. 237: in `L²(µ)` the inner product is `⟨f, g⟩ = ∫ f g dµ`; with
`µ = w dλ` this is `∫ f(x) g(x) w(x) dx`. -/
theorem eq_5_3 {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ) :
    inner ℝ f g = ∫ a, f a * g a ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- HM, p. 237, footnote 5: `‖f‖_w = 0` if and only if `f = 0` almost everywhere with respect
to `µ`. -/
theorem fw_norm_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ = 0 ↔ (f : α → ℝ) =ᵐ[μ] 0 :=
  norm_eq_zero.trans (Lp.eq_zero_iff_ae_eq_zero)

/-- **HM, (5.4)**, p. 237: if `R²` is integrable, then `R = 0` `µ`-almost everywhere if and
only if `∫ R² dµ = 0`. -/
theorem eq_5_4 {α : Type*} [MeasurableSpace α] {μ : Measure α} (R : α → ℝ)
    (hR : Integrable (fun x => R x ^ 2) μ) :
    (∀ᵐ x ∂μ, R x = 0) ↔ ∫ x, R x ^ 2 ∂μ = 0 := by
  rw [integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (R x)) hR]
  constructor
  · intro h
    filter_upwards [h] with x hx
    simp [hx]
  · intro h
    filter_upwards [h] with x hx
    simpa using hx

/-- **HM, (5.4)**, p. 237, density form: for `µ = w dλ` with a measurable density
`w : X → [0, ∞]`, finite almost everywhere, `R = 0` `µ`-a.e. iff `∫ R(x)² w(x) dλ(x) = 0`. -/
theorem eq_5_4_density {α : Type*} [MeasurableSpace α] {ν : Measure α} {w : α → ENNReal}
    (hw : Measurable w) (hwf : ∀ᵐ x ∂ν, w x < ⊤) (R : α → ℝ)
    (hR : Integrable (fun x => R x ^ 2) (ν.withDensity w)) :
    (∀ᵐ x ∂(ν.withDensity w), R x = 0) ↔ ∫ x, R x ^ 2 * (w x).toReal ∂ν = 0 := by
  rw [eq_5_4 R hR, integral_withDensity_eq_integral_toReal_smul hw hwf]
  simp only [smul_eq_mul, mul_comm]

/-- HM, pp. 237–238: if `R` is continuous on a nonempty compact set `X` and `µ(X) < ∞`, then
`R` attains a minimum `m` and a maximum `M` on `X`, `R²` is integrable on `X`, and
`∫_X R² dµ ≤ max(m², M²) µ(X) < ∞`. -/
theorem fw_residual_bound {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [T2Space α] {μ : Measure α} {X : Set α} (hX : IsCompact X)
    (hne : X.Nonempty) (hμ : μ X < ⊤) {R : α → ℝ} (hR : ContinuousOn R X) :
    ∃ m M : ℝ, (∀ x ∈ X, m ≤ R x ∧ R x ≤ M) ∧ IntegrableOn (fun x => R x ^ 2) X μ ∧
      ∫ x in X, R x ^ 2 ∂μ ≤ max (m ^ 2) (M ^ 2) * μ.real X := by
  obtain ⟨xm, -, hxm⟩ := hX.exists_isMinOn hne hR
  obtain ⟨xM, -, hxM⟩ := hX.exists_isMaxOn hne hR
  have hb : ∀ x ∈ X, R xm ≤ R x ∧ R x ≤ R xM := fun x hx => ⟨hxm hx, hxM hx⟩
  have hsq : ∀ x ∈ X, ‖R x ^ 2‖ ≤ max (R xm ^ 2) (R xM ^ 2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hb x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total 0 (R x) with h | h
    · exact le_max_of_le_right (by nlinarith)
    · exact le_max_of_le_left (by nlinarith)
  have hmeas : MeasurableSet X := hX.isClosed.measurableSet
  refine ⟨R xm, R xM, hb, ?_, ?_⟩
  · have h := Measure.integrableOn_of_bounded (μ := μ.restrict X) (s := Set.univ)
      (f := fun x => R x ^ 2) (by simpa using hμ.ne)
      ((hR.pow 2).aestronglyMeasurable hmeas) (M := max (R xm ^ 2) (R xM ^ 2))
      (by simpa using (ae_restrict_iff' hmeas).mpr (Filter.Eventually.of_forall hsq))
    simpa [IntegrableOn] using h
  · calc ∫ x in X, R x ^ 2 ∂μ ≤ ‖∫ x in X, R x ^ 2 ∂μ‖ := Real.le_norm_self _
      _ ≤ max (R xm ^ 2) (R xM ^ 2) * μ.real X := norm_setIntegral_le_of_norm_le_const hμ hsq

/-- **HM, (5.5)**, p. 238: for a Hilbert basis `ψₙ` (orthonormal and complete) the residual has
the expansion `R = ∑ₙ cₙψₙ` with Fourier coefficients `cₙ = ⟨R, ψₙ⟩` (5.5b). -/
theorem eq_5_5 {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : HilbertBasis ι ℝ E) (R : E) : HasSum (fun n => inner ℝ R (ψ n) • ψ n) R := by
  have h := ψ.hasSum_repr R
  simp only [HilbertBasis.repr_apply_apply, real_inner_comm] at h
  exact h

/-- **HM, (5.6)**, p. 238: for a Hilbert basis `ψₙ`, `R = 0` if and only if every Fourier
coefficient `⟨R, ψₙ⟩` vanishes. -/
theorem eq_5_6 {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : HilbertBasis ι ℝ E) (R : E) : R = 0 ↔ ∀ n, inner ℝ R (ψ n) = 0 := by
  constructor
  · rintro rfl n
    exact inner_zero_left _
  · intro h
    have h0 : ψ.repr R = 0 := by
      ext n
      rw [HilbertBasis.repr_apply_apply, real_inner_comm, h n]
      rfl
    exact ψ.repr.injective (h0.trans (map_zero ψ.repr).symm)

/-- **HM, (5.6)**, p. 238, in `L²(µ)`: for any Hilbert basis `ψₙ` of `L²(µ)` (one exists by
`exists_hilbertBasis`), `R = 0` `µ`-a.e. iff `∫ R ψₙ dµ = 0` for every `n`. -/
theorem eq_5_6_L2 {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (ψ : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (R : Lp ℝ 2 μ) :
    (R : α → ℝ) =ᵐ[μ] 0 ↔ ∀ n, ∫ a, R a * ψ n a ∂μ = 0 := by
  rw [← Lp.eq_zero_iff_ae_eq_zero, eq_5_6 ψ R]
  simp only [eq_5_3]

/-- HM, p. 239: the truncated conditions `cₙ = ⟨R, ψₙ⟩ = 0`, `n = 1, …, K`, hold iff `R` is
orthogonal to `span{ψ₁, …, ψ_K}` (the projection conditions). -/
theorem fw_projection_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (ψ : Fin K → E) (R : E) :
    (∀ n, inner ℝ R (ψ n) = 0) ↔ R ∈ (Submodule.span ℝ (Set.range ψ))ᗮ :=
  Miao.NumericalMethods.NP.np_galerkin_iff_orthogonal ψ R

/-- **HM, §5.2.3**, pp. 239–240: a (local) minimiser `γ` of the least-squares criterion (5.9),
evaluated with a quadrature rule `∑ᵢ ωᵢ R(γ, xᵢ)²`, satisfies the first-order condition
`2 ∑ᵢ ωᵢ R(γ, xᵢ) ∂R(γ, xᵢ)/∂γₖ = 0` for each coefficient `k`: least squares is the weighted
residuals method with test functions `∂R/∂γₖ`. -/
theorem fw_least_squares_foc {D : Type*} {K I : ℕ} (ω : Fin I → ℝ) (x : Fin I → D)
    (R : (Fin K → ℝ) → D → ℝ) (γ : Fin K → ℝ)
    (hmin : IsLocalMin (fun g => ∑ i, ω i * R g (x i) ^ 2) γ) (k : Fin K) (dR : Fin I → ℝ)
    (hd : ∀ i, HasDerivAt (fun t : ℝ => R (γ + t • Pi.single k 1) (x i)) (dR i) 0) :
    2 * ∑ i, ω i * R γ (x i) * dR i = 0 := by
  have hc : Continuous fun t : ℝ => γ + t • (Pi.single k 1 : Fin K → ℝ) := by fun_prop
  have hmin' : IsLocalMin (fun t : ℝ => ∑ i, ω i * R (γ + t • Pi.single k 1) (x i) ^ 2) 0 := by
    have h := IsLocalMin.comp_continuous (g := fun t : ℝ => γ + t • (Pi.single k 1 : Fin K → ℝ))
      (b := 0) (by simpa using hmin) hc.continuousAt
    simpa [Function.comp_def] using h
  have hder : HasDerivAt (fun t : ℝ => ∑ i, ω i * R (γ + t • Pi.single k 1) (x i) ^ 2)
      (∑ i, ω i * (2 * R γ (x i) * dR i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h2 := ((hd i).pow 2).const_mul (ω i)
    simpa using h2
  have h0 := hmin'.hasDerivAt_eq_zero hder
  rw [Finset.mul_sum]
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **HM, (5.10)**, p. 240: the Galerkin conditions `⟨R(ĥ, ·), φₖ⟩ = 0`, `k = 1, …, K`, say that
the residual is orthogonal to the span of the basis functions (Miao's
`np_galerkin_iff_orthogonal`). -/
theorem eq_5_10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (φ : Fin K → E) (R : E) :
    (∀ k, inner ℝ R (φ k) = 0) ↔ R ∈ (Submodule.span ℝ (Set.range φ))ᗮ :=
  Miao.NumericalMethods.NP.np_galerkin_iff_orthogonal φ R

/-- **HM, (5.11)–(5.12)**, p. 240: collocation is the weighted residuals method with the Dirac
measures `δ_{xₖ}`: `∫ R dδ_{xₖ} = R(xₖ)`, so the conditions are `R(xₖ) = 0`, `k = 1, …, K`. -/
theorem eq_5_11 {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ}
    (x : Fin K → α) (R : α → ℝ) :
    (∀ k, ∫ y, R y ∂(Measure.dirac (x k)) = 0) ↔ ∀ k, R (x k) = 0 := by
  simp only [integral_dirac]

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The illustration `x' + x = 0`

HM, §5.2.5, pp. 241–243. The differential equation `x'(t) + x(t) = 0`, `x(0) = 1`, on
`X = [0, 2]`, with exact solution `e^{−t}`, approximated by a spectral and a finite element
collocation solution.

Proved:
* the exact solution (`ill_exact`);
* (5.13): with `x̂(t) = 1 + γ₁t + γ₂t²` the residual is `γ₁ + 2γ₂t + 1 + γ₁t + γ₂t²`
  (`eq_5_13`);
* the collocation system at `t = 1, 2` is `−1 = 2γ₁ + 3γ₂`, `−1 = 3γ₁ + 8γ₂`, with the unique
  solution `γ₁ = −5/7`, `γ₂ = 1/7` (`ill_collocation_system`, `ill_collocation_unique`);
* (5.14) and the finite element step: the midpoint condition gives
  `bᵢ = −aᵢ/(1 + (tᵢ₊₁ − tᵢ)/2)`, continuity gives `aᵢ₊₁ = aᵢ + bᵢ(tᵢ₊₁ − tᵢ)`, so
  `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)` and on `I` equal elements of `[0, 2]`
  `aᵢ = ((I − 1)/(I + 1))^{i−1}` (`eq_5_14`, `ill_fe_midpoint`, `ill_fe_step`, `ill_fe_closed`);
* footnote 7 (an exercise): the cubic `1 + γ₁t + γ₂t² + γ₃t³` collocated at `t = 2/3, 4/3, 2`
  (the cubic analogue of the points `1, 2`; the book leaves the points open) has the unique
  solution `γ₁ = −85/93`, `γ₂ = 21/62`, `γ₃ = −3/62` (`ill_cubic_unique`).
-/

namespace HM.WeightedResiduals

/-- HM, p. 241: `x(t) = e^{−t}` solves `x' + x = 0` with `x(0) = 1`. -/
theorem ill_exact (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t ∧ Real.exp (-(0 : ℝ)) = 1 := by
  refine ⟨?_, by simp⟩
  have h := (hasDerivAt_neg t).exp
  simpa using h

/-- The residual (5.13) of the quadratic `x̂(t) = 1 + γ₁t + γ₂t²`. -/
noncomputable def illResidual (γ₁ γ₂ t : ℝ) : ℝ := γ₁ + 2 * γ₂ * t + 1 + γ₁ * t + γ₂ * t ^ 2

/-- **HM, (5.13)**, p. 241: with `x̂_γ(t) = γ₀ + γ₁t + γ₂t²` and `γ₀ = 1` (from `x̂(0) = 1`),
`dx̂/dt = γ₁ + 2γ₂t` and the residual `dx̂/dt + x̂` is `γ₁ + 2γ₂t + 1 + γ₁t + γ₂t²`. -/
theorem eq_5_13 (γ₀ γ₁ γ₂ t : ℝ) (h0 : γ₀ + γ₁ * 0 + γ₂ * 0 ^ 2 = 1) :
    γ₀ = 1 ∧ HasDerivAt (fun s => γ₀ + γ₁ * s + γ₂ * s ^ 2) (γ₁ + 2 * γ₂ * t) t ∧
      (γ₁ + 2 * γ₂ * t) + (γ₀ + γ₁ * t + γ₂ * t ^ 2) = illResidual γ₁ γ₂ t := by
  have hγ : γ₀ = 1 := by simpa using h0
  refine ⟨hγ, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s => γ₁ * s) (γ₁ * 1) t := (hasDerivAt_id t).const_mul γ₁
    have h2 : HasDerivAt (fun s => γ₂ * s ^ 2) (γ₂ * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul γ₂
    have h3 := (h1.const_add γ₀).add h2
    convert h3 using 1
    ring
  · rw [illResidual, hγ]
    ring

/-- HM, p. 242: the collocation conditions `R(x̂_γ, 1) = R(x̂_γ, 2) = 0` are the two equations
`−1 = 2γ₁ + 3γ₂` and `−1 = 3γ₁ + 8γ₂`. -/
theorem ill_collocation_system (γ₁ γ₂ : ℝ) :
    (illResidual γ₁ γ₂ 1 = 0 ∧ illResidual γ₁ γ₂ 2 = 0) ↔
      (-1 = 2 * γ₁ + 3 * γ₂ ∧ -1 = 3 * γ₁ + 8 * γ₂) := by
  simp only [illResidual]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- HM, p. 242: the collocation system has the unique solution `γ₁ = −5/7`, `γ₂ = 1/7`
(determinant `2·8 − 3·3 = 7`). -/
theorem ill_collocation_unique (γ₁ γ₂ : ℝ) :
    (illResidual γ₁ γ₂ 1 = 0 ∧ illResidual γ₁ γ₂ 2 = 0) ↔ (γ₁ = -5 / 7 ∧ γ₂ = 1 / 7) := by
  rw [ill_collocation_system]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **HM, (5.14)**, p. 242: on `[tᵢ, tᵢ₊₁]` the linear piece `x̂(t) = aᵢ + bᵢ(t − tᵢ)` has
derivative `bᵢ`, so its residual is `bᵢ + aᵢ + bᵢ(t − tᵢ)`. -/
theorem eq_5_14 (a b tᵢ t : ℝ) :
    HasDerivAt (fun s => a + b * (s - tᵢ)) b t ∧
      b + (a + b * (t - tᵢ)) = b + a + b * (t - tᵢ) := by
  refine ⟨?_, by ring⟩
  have h := (((hasDerivAt_id t).sub_const tᵢ).const_mul b).const_add a
  simpa using h

/-- HM, p. 242: the residual (5.14) vanishes at the midpoint `(tᵢ + tᵢ₊₁)/2` iff
`bᵢ = −aᵢ/(1 + (tᵢ₊₁ − tᵢ)/2)` (for `tᵢ < tᵢ₊₁`). -/
theorem ill_fe_midpoint {tᵢ tᵢ₁ : ℝ} (h : tᵢ < tᵢ₁) (a b : ℝ) :
    b + a + b * ((tᵢ₁ + tᵢ) / 2 - tᵢ) = 0 ↔ b = -a / (1 + (tᵢ₁ - tᵢ) / 2) := by
  have hpos : 0 < 1 + (tᵢ₁ - tᵢ) / 2 := by linarith
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h' <;> linarith

/-- HM, pp. 242–243: joining the pieces, `x̂_{aᵢ,bᵢ}(tᵢ₊₁) = x̂_{aᵢ₊₁,bᵢ₊₁}(tᵢ₊₁)` gives
`aᵢ₊₁ = aᵢ + bᵢ(tᵢ₊₁ − tᵢ)`; with the midpoint slope this is `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)`,
`Δ = tᵢ₊₁ − tᵢ`. -/
theorem ill_fe_step {Δ : ℝ} (hΔ : 0 < Δ) (a b a' b' : ℝ) (hb : b = -a / (1 + Δ / 2))
    (hjoin : a + b * Δ = a' + b' * 0) : a' = a * (1 - Δ / 2) / (1 + Δ / 2) := by
  have hpos : 0 < 1 + Δ / 2 := by linarith
  rw [hb] at hjoin
  field_simp at hjoin ⊢
  linarith

/-- The finite element levels `aᵢ` of `I` equal elements on `[0, 2]` (`Δ = 2/I`), indexed from
`a₁ = 1`: `aᵢ₊₁ = aᵢ(1 − Δ/2)/(1 + Δ/2)`. -/
noncomputable def illFE (I : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => illFE I i * (1 - (2 / I) / 2) / (1 + (2 / I) / 2)

/-- HM, pp. 242–243: on `I ≥ 1` equal elements of `[0, 2]` the levels are
`a_{i+1} = ((I − 1)/(I + 1))^i`; for the book's `I = 4`, `(3/5)^i`. -/
theorem ill_fe_closed {I : ℕ} (hI : 1 ≤ I) (i : ℕ) :
    illFE I i = (((I : ℝ) - 1) / (I + 1)) ^ i := by
  have hI' : (0 : ℝ) < I := by exact_mod_cast hI
  induction i with
  | zero => simp [illFE]
  | succ n ih =>
    rw [illFE, ih, pow_succ]
    field_simp

/-- The residual of the cubic `1 + γ₁t + γ₂t² + γ₃t³` of footnote 7. -/
noncomputable def illCubicResidual (γ₁ γ₂ γ₃ t : ℝ) : ℝ :=
  (γ₁ + 2 * γ₂ * t + 3 * γ₃ * t ^ 2) + (1 + γ₁ * t + γ₂ * t ^ 2 + γ₃ * t ^ 3)

/-- HM, p. 243, footnote 7 (exercise): the cubic spectral solution collocated at
`t = 2/3, 4/3, 2` has the unique coefficients `γ₁ = −85/93`, `γ₂ = 21/62`, `γ₃ = −3/62`
(`γ₀ = 1`). -/
theorem ill_cubic_unique (γ₁ γ₂ γ₃ : ℝ) :
    (illCubicResidual γ₁ γ₂ γ₃ (2 / 3) = 0 ∧ illCubicResidual γ₁ γ₂ γ₃ (4 / 3) = 0 ∧
        illCubicResidual γ₁ γ₂ γ₃ 2 = 0) ↔
      (γ₁ = -85 / 93 ∧ γ₂ = 21 / 62 ∧ γ₃ = -3 / 62) := by
  simp only [illCubicResidual]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Basis functions, collocation nodes and Gauss–Chebyshev Galerkin integrals

HM, §5.3.2 and §5.3.4, pp. 246–255. Multivariate bases from univariate Chebyshev polynomials,
the collocation nodes (5.16) and the Gauss–Chebyshev evaluation (5.18) of the Galerkin and
least-squares integrals (5.17).

Proved:
* the tensor product basis `{0, …, d}ⁿ` has `(1 + d)ⁿ` members, `9` for `n = d = 2`, and with
  degrees `Kᵢ` it has `∏(1 + Kᵢ)` (footnote 11) (`bs_tensor_card`, `bs_tensor_card_degrees`);
* the complete set `∑ kᵢ ≤ d` has `C(n + d, d)` members, `1 + n + n(n + 1)/2` for `d = 2`, and
  in two dimensions `6` (`d = 2`) and `10` (`d = 3`); the index set of (5.23)–(5.24),
  `k₁ ≤ d`, `k₂ ≤ d − k₁`, is the same set (`bs_complete_card`, `bs_complete_card_two`,
  `bs_complete_2d`, `bs_complete_23_card`);
* the collocation nodes (5.16) lie in the box `X` (`eq_5_16`);
* the change of variables: `ξ⁻¹ = ξᵢ⁻¹` has derivative `(x̄ᵢ − xᵢ)/2` in each coordinate, so
  the Jacobian is `2⁻ⁿ ∏(x̄ᵢ − xᵢ)` (`bs_xi_deriv`, `bs_jacobian`);
* (5.18): with the weight `w(x) = ∏ 1/√(1 − ξᵢ(xᵢ)²)` the multiple sum
  `πⁿ/2ⁿ ∏(x̄ᵢ − xᵢ)/L ∑ ∏ pᵢ(z⁰_{lᵢ})` is exact for products of polynomials `pᵢ(ξᵢ(xᵢ))` of
  degree `< 2L` in each dimension (`eq_5_18`, from Theorem 14.3.1 via `eq_14_23`);
* the node counts quoted on p. 255: `3¹⁶ = 43 046 721`, and `2·16 + 2¹⁶ + 1 = 65 569` for the
  degree-5 rule (14.26) (`bs_node_counts`).

Departure: (5.18) is proved with the same number `L` of nodes in every dimension (the book
allows `Lᵢ`), as in `eq_14_23`.
-/

namespace HM.WeightedResiduals

open Polynomial Real

/-- HM, p. 247: the tensor product of `{0, 1, …, d}` has `(1 + d)ⁿ` members (`9` for
`n = d = 2`), from `multi_tensor_card`. -/
theorem bs_tensor_card (n d : ℕ) :
    Fintype.card (Fin n → Fin (d + 1)) = (1 + d) ^ n ∧ Fintype.card (Fin 2 → Fin 3) = 9 :=
  ⟨HM.FunctionApproximation.multi_tensor_card n d, by simp⟩

/-- HM, p. 251 and footnote 11: with degree `Kᵢ` in dimension `i` the tensor product basis has
`K = ∏ᵢ(1 + Kᵢ)` members. -/
theorem bs_tensor_card_degrees {n : ℕ} (K : Fin n → ℕ) :
    Fintype.card ((i : Fin n) → Fin (K i + 1)) = ∏ i, (1 + K i) := by
  simp [Fintype.card_pi, add_comm]

/-- HM, p. 248: the complete set `{k ∈ ℕⁿ : ∑ kᵢ ≤ d}` has `C(n + d, d)` members, which is
`1 + n + n(n + 1)/2` for `d = 2` (Judd's Table 6.6), from `multi_complete_card`. -/
theorem bs_complete_card (n d : ℕ) :
    (HM.FunctionApproximation.multiComplete n d).card = (n + d).choose d ∧
      (HM.FunctionApproximation.multiComplete n 2).card = 1 + n + n * (n + 1) / 2 :=
  ⟨HM.FunctionApproximation.multi_complete_card n d,
    HM.FunctionApproximation.multi_complete_card_two n⟩

/-- HM, p. 248 and Table 5.2: in two dimensions the complete set has `6` members for `d = 2`
(the book's list `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0)`) and `10` for `d = 3`
(p. 252: "the 10 nodes of the complete set"). -/
theorem bs_complete_card_two :
    (HM.FunctionApproximation.multiComplete 2 2).card = 6 ∧
      (HM.FunctionApproximation.multiComplete 2 3).card = 10 := by
  rw [HM.FunctionApproximation.multi_complete_card, HM.FunctionApproximation.multi_complete_card]
  decide

/-- The index set of the complete basis (5.23): `k₁ = 0, …, d`, `k₂ = 0, …, d − k₁`. -/
def bsComplete2 (d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter fun k => k.1 + k.2 ≤ d

/-- **HM, (5.23)**, p. 261: the index set `k₂ ≤ d − k₁` of the complete product basis is the
complete set `k₁ + k₂ ≤ d`. -/
theorem bs_complete_2d (d k₁ k₂ : ℕ) :
    (k₁, k₂) ∈ bsComplete2 d ↔ k₁ ≤ d ∧ k₂ ≤ d - k₁ := by
  simp only [bsComplete2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- HM, p. 263: the complete product bases of (5.23) with `d = 2` and `d = 3` have `6` and `10`
coefficients (against `9` and `16` for the tensor bases with `K₁ = K₂ = 2, 3`). -/
theorem bs_complete_23_card :
    (bsComplete2 2).card = 6 ∧ (bsComplete2 3).card = 10 ∧
      Fintype.card (Fin 2 → Fin 3) = 9 ∧ Fintype.card (Fin 2 → Fin 4) = 16 := by
  refine ⟨by decide, by decide, by simp, by simp⟩

/-- **HM, (5.16)**, p. 252: the collocation nodes `xⱼ = (x_{1l₁}, …, x_{nlₙ})`,
`x_{i,l} = ξ(z⁰_{i,l})`, built from the zeros of `T_{Kᵢ+1}`, lie in the box
`X = [x₁, x̄₁] × ⋯ × [xₙ, x̄ₙ]`. -/
theorem eq_5_16 {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (K : Fin n → ℕ)
    (l : (i : Fin n) → Fin (K i + 1)) (i : Fin n) :
    HM.FunctionApproximation.chebXi (a i) (b i)
        (Miao.NumericalMethods.nqChebNode (K i + 1) (l i)) ∈ Set.Icc (a i) (b i) :=
  (HM.FunctionApproximation.eq_13_28 (hab i)).1
    (Set.Ioo_subset_Icc_self (HM.DifferentiationIntegration.gcv_node_mem (l i)))

/-- HM, p. 254: the map `z ↦ ξ⁻¹(z) = x + (1 + z)(x̄ − x)/2` (`chebXi` in the code) has
derivative `(x̄ − x)/2`. -/
theorem bs_xi_deriv (a b z : ℝ) :
    HasDerivAt (HM.FunctionApproximation.chebXi a b) ((b - a) / 2) z := by
  have h := ((((hasDerivAt_id z).const_add 1).mul_const (b - a)).div_const 2).const_add a
  convert h using 1
  · ext y
    simp [HM.FunctionApproximation.chebXi]
  · simp

/-- HM, p. 254: the Jacobian of the coordinatewise map `ξ⁻¹ : [−1, 1]ⁿ → X` is the product of
the derivatives, `∏ᵢ (x̄ᵢ − xᵢ)/2 = 2⁻ⁿ (x̄₁ − x₁) ⋯ (x̄ₙ − xₙ)`. -/
theorem bs_jacobian {n : ℕ} (a b : Fin n → ℝ) :
    ∏ i, (b i - a i) / 2 = (∏ i, (b i - a i)) / 2 ^ n := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **HM, (5.18)**, pp. 254–255: with the Chebyshev weight `w(x) = ∏ᵢ 1/√(1 − ξᵢ(xᵢ)²)` the
Galerkin integral over the box is evaluated exactly by the product Gauss–Chebyshev sum
`πⁿ/2ⁿ ∏ᵢ (x̄ᵢ − xᵢ)/L ∑_{l₁…lₙ} ∏ᵢ pᵢ(z⁰_{lᵢ})` whenever the integrand is a product
`∏ᵢ pᵢ(ξᵢ(xᵢ))` of polynomials of degree `< 2L` (`ξᵢ` maps `[xᵢ, x̄ᵢ]` to `[−1, 1]`). -/
theorem eq_5_18 {d m : ℕ} (hm : 0 < m) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {p : Fin d → ℝ[X]} (hp : ∀ i, (p i).natDegree < 2 * m) :
    ∫ x, ∏ i, (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) (x i)) /
        √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) (x i) ^ 2)
        ∂(MeasureTheory.Measure.pi fun i => MeasureTheory.volume.restrict (Set.Ioc (a i) (b i))) =
      π ^ d / 2 ^ d * (∏ i, (b i - a i)) / (m : ℝ) ^ d *
        ∑ k : Fin d → Fin m, ∏ i, (p i).eval (Miao.NumericalMethods.nqChebNode m (k i)) := by
  have hinv : ∀ i z, HM.FunctionApproximation.chebXiInv (a i) (b i)
      (HM.FunctionApproximation.chebXi (a i) (b i) z) = z :=
    fun i => (HM.FunctionApproximation.eq_13_28 (hab i)).2.2.1
  have hcancel : ∀ i, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (fun x => (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) x) /
        √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) x ^ 2))
          (HM.FunctionApproximation.chebXi (a i) (b i) z) * √(1 - z ^ 2) = (p i).eval z := by
    intro i z hz
    have hpos : 0 < √(1 - z ^ 2) := by
      apply Real.sqrt_pos.mpr
      nlinarith [hz.1, hz.2]
    simp only [hinv]
    field_simp
  refine (HM.DifferentiationIntegration.eq_14_23 (f := fun i x =>
    (p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i) x) /
      √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i) x ^ 2)) hm hab hp hcancel).trans ?_
  have hsum : ∀ k : Fin d → Fin m,
      ∏ i, ((p i).eval (HM.FunctionApproximation.chebXiInv (a i) (b i)
          (HM.FunctionApproximation.chebXi (a i) (b i)
            (Miao.NumericalMethods.nqChebNode m (k i)))) /
          √(1 - HM.FunctionApproximation.chebXiInv (a i) (b i)
            (HM.FunctionApproximation.chebXi (a i) (b i)
              (Miao.NumericalMethods.nqChebNode m (k i))) ^ 2) *
          √(1 - Miao.NumericalMethods.nqChebNode m (k i) ^ 2)) =
        ∏ i, (p i).eval (Miao.NumericalMethods.nqChebNode m (k i)) := by
    intro k
    refine Finset.prod_congr rfl fun i _ => ?_
    exact hcancel i _ (HM.DifferentiationIntegration.gcv_node_mem (k i))
  simp only [hsum]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_pow]
  field_simp

/-- HM, p. 255: the node counts quoted for the 16-dimensional Galerkin problem: three nodes per
dimension give `3¹⁶ = 43 046 721` evaluations, and the degree-5 monomial rule (14.26), with
`2n + 2ⁿ + 1` nodes, has `2¹⁶ + 33 = 65 569` at `n = 16`. -/
theorem bs_node_counts : 3 ^ 16 = 43046721 ∧ 2 * 16 + 2 ^ 16 + 1 = 65569 ∧
    2 ^ 16 + 33 = 65569 := by
  norm_num

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The matrix form of the tensor-product Galerkin conditions

HM, §5.5 (pp. 261–262) and §5.6.3 (pp. 270–272). With `T_{K,L} = (T_k(z_l))` the
`(K + 1) × L` matrix of Chebyshev polynomials at the `L` zeros of `T_L` and `Γ = (γ_{k₁,k₂})`
the coefficient matrix (5.25):

* `H = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂}` is the tensor polynomial (5.22) on the node grid
  (`eq_5_25`);
* the Galerkin conditions (5.24), with any nonzero prefactor such as
  `π²(k̄ − k)(ln Z̄ − ln Z)/(4L₁L₂)`,
  are `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0` (`eq_5_24`);
* discrete orthogonality (13.32): `T_{K,L}T_{K,L}ᵀ = diag(L, L/2, …, L/2)` for `K < L`
  (`gm_orthogonality`);
* p. 271: for the residual `R = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂} − RHS` of the search model the Galerkin
  conditions are equivalent to the fixed-point form `Γ = D₁ T_{K₁,L₁} RHS T_{K₂,L₂}ᵀ D₂`,
  `Dᵢ = diag(1/Lᵢ, 2/Lᵢ, …, 2/Lᵢ)` (`gm_galerkin_fixed_point`).

Correction: the zero matrix of the conditions is `(K₁ + 1) × (K₂ + 1)`, not `K₁ × K₂` as printed
on pp. 262 and 271 (the polynomial degrees run from `0` to `Kᵢ`).
-/

namespace HM.WeightedResiduals

open Polynomial Polynomial.Chebyshev

/-- The matrix `T_{K,L}` of (5.25): `T_k(z_l)` at the zeros `z_l = cos((2l + 1)π/(2L))` of
`T_L`. -/
noncomputable def gmT (K L : ℕ) : Matrix (Fin (K + 1)) (Fin L) ℝ :=
  fun k l => (T ℝ (k : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l)

/-- **HM, (5.25)**, p. 262: the entries of `H = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂}` are the values
`∑_{k₁,k₂} γ_{k₁,k₂} T_{k₁}(z_{l₁}) T_{k₂}(z_{l₂})` of the tensor polynomial (5.22) on the
`L₁ × L₂` grid of integration nodes. -/
theorem eq_5_25 {K₁ K₂ L₁ L₂ : ℕ} (Γ : Matrix (Fin (K₁ + 1)) (Fin (K₂ + 1)) ℝ)
    (l₁ : Fin L₁) (l₂ : Fin L₂) :
    ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂) l₁ l₂ =
      ∑ k₁, ∑ k₂, Γ k₁ k₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
        (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => ?_
  ring

/-- **HM, (5.24)**, p. 262: for any nonzero prefactor `c` (in the book
`π²(k̄ − k)(ln Z̄ − ln Z)/(4L₁L₂)`), the Galerkin conditions
`c ∑_{l₁,l₂} R(l₁, l₂) T_{k₁}(z_{l₁}) T_{k₂}(z_{l₂}) = 0` for all `k₁ ≤ K₁`, `k₂ ≤ K₂` are the
matrix equation `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0`, a `(K₁ + 1) × (K₂ + 1)` system. -/
theorem eq_5_24 {K₁ K₂ L₁ L₂ : ℕ} {c : ℝ} (hc : c ≠ 0) (R : Matrix (Fin L₁) (Fin L₂) ℝ) :
    (∀ k₁ : Fin (K₁ + 1), ∀ k₂ : Fin (K₂ + 1),
        c * ∑ l₁, ∑ l₂, R l₁ l₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
          (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) = 0) ↔
      gmT K₁ L₁ * R * (gmT K₂ L₂).transpose = 0 := by
  have hentry : ∀ k₁ k₂, (gmT K₁ L₁ * R * (gmT K₂ L₂).transpose) k₁ k₂ =
      ∑ l₁, ∑ l₂, R l₁ l₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
        (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) := by
    intro k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
    ring
  constructor
  · intro h
    ext k₁ k₂
    rw [hentry, Matrix.zero_apply]
    exact (mul_eq_zero.mp (h k₁ k₂)).resolve_left hc
  · intro h k₁ k₂
    rw [← hentry, h, Matrix.zero_apply, mul_zero]

/-- HM, (13.32) as used on p. 271: for `K < L` the rows of `T_{K,L}` are orthogonal,
`T_{K,L} T_{K,L}ᵀ = diag(L, L/2, …, L/2)`. -/
theorem gm_orthogonality {K L : ℕ} (hKL : K + 1 ≤ L) :
    gmT K L * (gmT K L).transpose =
      Matrix.diagonal fun k : Fin (K + 1) => if (k : ℕ) = 0 then (L : ℝ) else L / 2 := by
  ext i j
  have hi : (i : ℕ) < L := by omega
  have hj : (j : ℕ) < L := by omega
  have h := Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hj
  have hsum : ∑ k ∈ Finset.Icc 1 L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.ni_chebNode L k) *
      (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.ni_chebNode L k) =
      ∑ l : Fin L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) *
        (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) := by
    have e : ∑ l : Fin L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) *
        (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) =
        ∑ l ∈ Finset.range L, (T ℝ (i : ℕ)).eval
          (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) * (T ℝ (j : ℕ)).eval
            (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) :=
      Fin.sum_univ_eq_sum_range (fun l : ℕ => (T ℝ (i : ℕ)).eval
          (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) * (T ℝ (j : ℕ)).eval
            (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L)))) L
    rw [e]
    have hI : Finset.Icc 1 L = Finset.Ico (0 + 1) (L + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [Finset.range_eq_Ico, hI, ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Miao.NumericalMethods.ni_chebNode_succ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Matrix.diagonal_apply]
  rw [← hsum, h]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    simp [hij, hij']

/-- The diagonal matrix `D = diag(1/L, 2/L, …, 2/L)` of p. 271. -/
noncomputable def gmD (K L : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.diagonal fun k => if (k : ℕ) = 0 then 1 / (L : ℝ) else 2 / L

/-- **HM, p. 271**: with `R = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂} − RHS` (the residual of the search model on
the node grid) and `Kᵢ < Lᵢ`, the Galerkin conditions `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0` hold iff
`Γ = D₁ T_{K₁,L₁} RHS T_{K₂,L₂}ᵀ D₂`: at each step of the solver only the right-hand side of the
Euler equation must be computed. -/
theorem gm_galerkin_fixed_point {K₁ K₂ L₁ L₂ : ℕ} (h₁ : K₁ + 1 ≤ L₁) (h₂ : K₂ + 1 ≤ L₂)
    (Γ : Matrix (Fin (K₁ + 1)) (Fin (K₂ + 1)) ℝ) (RHS : Matrix (Fin L₁) (Fin L₂) ℝ) :
    gmT K₁ L₁ * ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂ - RHS) * (gmT K₂ L₂).transpose = 0 ↔
      Γ = gmD K₁ L₁ * gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose * gmD K₂ L₂ := by
  have hDG : ∀ {K L : ℕ}, K + 1 ≤ L → gmD K L * (gmT K L * (gmT K L).transpose) = 1 := by
    intro K L hKL
    have hL : (L : ℝ) ≠ 0 := by
      have : 0 < L := by omega
      exact_mod_cast this.ne'
    rw [gm_orthogonality hKL, gmD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    split_ifs <;> field_simp
  have hGD : ∀ {K L : ℕ}, K + 1 ≤ L → (gmT K L * (gmT K L).transpose) * gmD K L = 1 := by
    intro K L hKL
    have hL : (L : ℝ) ≠ 0 := by
      have : 0 < L := by omega
      exact_mod_cast this.ne'
    rw [gm_orthogonality hKL, gmD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    split_ifs <;> field_simp
  set G₁ := gmT K₁ L₁ * (gmT K₁ L₁).transpose
  set G₂ := gmT K₂ L₂ * (gmT K₂ L₂).transpose
  have hexp : gmT K₁ L₁ * ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂ - RHS) *
      (gmT K₂ L₂).transpose = G₁ * Γ * G₂ - gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose := by
    simp only [G₁, G₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hexp, sub_eq_zero]
  constructor
  · intro h
    calc Γ = (gmD K₁ L₁ * G₁) * Γ * (G₂ * gmD K₂ L₂) := by
          rw [hDG h₁, hGD h₂, Matrix.one_mul, Matrix.mul_one]
      _ = gmD K₁ L₁ * (G₁ * Γ * G₂) * gmD K₂ L₂ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc]
  · intro h
    rw [h]
    calc G₁ * (gmD K₁ L₁ * gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose * gmD K₂ L₂) * G₂ =
        (G₁ * gmD K₁ L₁) * (gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose) * (gmD K₂ L₂ * G₂) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          have h1 : G₁ * gmD K₁ L₁ = 1 := hGD h₁
          have h2 : gmD K₂ L₂ * G₂ = 1 := hDG h₂
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Residual functions and the deterministic growth model

HM, §5.2.1 (pp. 234–235), §5.3.3 (pp. 248–251) and §5.4 (pp. 256–260).

Proved:
* p. 235: the conditional expectation minimises the mean squared forecast error; in the
  finite-support form, `∑ pⱼ(yⱼ − c)² = ∑ pⱼ(yⱼ − ȳ)² + (c − ȳ)²` with `ȳ = ∑ pⱼyⱼ`, so `ȳ` is
  the unique minimiser (`res_condexp_minimises`);
* p. 250: the Gauss–Hermite evaluation of `rhs` in (5.2a) with nodes `ρz + √2σxᵢ` and weights
  `ω̃ᵢ = ωᵢ/√π` (`res_gauss_hermite`, from (14.31));
* (5.15): the normalised residual `β u'(C') f'(K')/u'(C) − 1` and the unnormalised residual
  `u'(C) − β u'(C') f'(K')` satisfy `R_un = −u'(C) R_norm`, so they have the same zeros when
  `u' > 0` (`eq_5_15_same_zeros`);
* (5.15) as printed evaluates next-period consumption at `f(ĥ(K_{t+1})) − ĥ(ĥ(K_t))`, i.e. at
  `f(K_{t+2})`; it should be `f(ĥ(K_t)) − ĥ(ĥ(K_t))`. In the `AK` model with log utility the
  exact policy has zero corrected residual but nonzero printed residual
  (`eq_5_15_exact_zero`, `eq_5_15_printed_counterexample`);
* §5.4: the steady state `K = (αβ/(1 − β(1 − δ)))^{1/(1−α)}`, `C = K^α − δK` solves (5.20)
  (`dg_steady_state`);
* (5.21): the residual is zero iff the Euler equation (5.20b) holds at `C_t = ĥ(K)`,
  `C_{t+1} = ĥ(K̃)` (`eq_5_21`), and the Euler equation residual of p. 259 is
  `EER = (1 − R)^{−1/η} − 1`, so `EER = 0` iff `R = 0` (`dg_eer_residual`, `dg_eer_zero_iff`);
* p. 249: from (5.1a)–(5.1b) consumption is `c = [(1 − L)^{θ(1−η)}/λ]^{1/η}`; the book prints
  the exponent `η`, which is wrong unless `η = 1` (`res_hours_consumption`,
  `res_hours_printed_counterexample`).
-/

namespace HM.WeightedResiduals

open Real

/-- HM, p. 235: the conditional expectation minimises the expected squared forecast error. For
a finite-support conditional distribution `pⱼ ≥ 0`, `∑ pⱼ = 1`, with mean `ȳ = ∑ pⱼyⱼ`:
`∑ pⱼ(yⱼ − c)² = ∑ pⱼ(yⱼ − ȳ)² + (c − ȳ)²`, so `ȳ` minimises and is the unique minimiser. -/
theorem res_condexp_minimises {n : ℕ} (p y : Fin n → ℝ) (hp : ∑ j, p j = 1) (c : ℝ) :
    ∑ j, p j * (y j - c) ^ 2 =
        ∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 + (c - ∑ i, p i * y i) ^ 2 ∧
      (∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 ≤ ∑ j, p j * (y j - c) ^ 2) ∧
      (∑ j, p j * (y j - c) ^ 2 = ∑ j, p j * (y j - ∑ i, p i * y i) ^ 2 ↔
        c = ∑ i, p i * y i) := by
  set m := ∑ i, p i * y i with hm
  have hid : ∑ j, p j * (y j - c) ^ 2 = ∑ j, p j * (y j - m) ^ 2 + (c - m) ^ 2 := by
    have e : ∀ j, p j * (y j - c) ^ 2 =
        p j * (y j - m) ^ 2 + (c - m) ^ 2 * p j - 2 * (c - m) * (p j * y j - p j * m) := by
      intro j
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hp, ← hm]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid]
    nlinarith [sq_nonneg (c - m)]
  · rw [hid]
    constructor
    · intro h
      have : (c - m) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero) |>.mp this)
    · intro h
      rw [h, sub_self]
      ring

/-- HM, p. 250: with Gauss–Hermite nodes `xᵢ` and weights `ωᵢ` (exact to degree `2m − 1` for
the weight `e^{−x²}`), the expectation over `ε ∼ N(0, σ²)` in (5.2a) of `g(ρz + ε)` is
`π^{−1/2} ∫ g(ρz + √2σy)e^{−y²} dy`, and the rule `∑ᵢ ω̃ᵢ g(ρz + √2σxᵢ)`, `ω̃ᵢ = ωᵢ/√π`, is exact
for polynomial `g` of degree `< 2m` (from (14.31)). -/
theorem res_gauss_hermite (ρz : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ω x : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule MeasureTheory.volume (fun y => Real.exp (-y ^ 2))
      ω x) :
    (∫ e, g e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
      (√π)⁻¹ * ∫ y, g (√2 * σ * y + ρz) * Real.exp (-y ^ 2)) ∧
    ∀ q : Polynomial ℝ, q.natDegree < 2 * m →
      ∫ e, q.eval e ∂(ProbabilityTheory.gaussianReal ρz (Real.toNNReal (σ ^ 2))) =
        ∑ i, ω i / √π * q.eval (ρz + √2 * σ * x i) :=
  HM.DifferentiationIntegration.eq_14_31 ρz hσ g hG

/-- **HM, (5.15)**, p. 249: the normalised residual `β u'(C') f'(K')/u'(C) − 1` and the
unnormalised one `u'(C) − β u'(C') f'(K')` satisfy `R_un = −u'(C) · R_norm`; hence, when
`u'(C) > 0`, they vanish at the same points. -/
theorem eq_5_15_same_zeros {β up up' fp : ℝ} (hup : 0 < up) :
    up - β * up' * fp = -up * (β * up' / up * fp - 1) ∧
      (up - β * up' * fp = 0 ↔ β * up' / up * fp - 1 = 0) := by
  have h : up - β * up' * fp = -up * (β * up' / up * fp - 1) := by
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro h0
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hup.ne')
  · intro h0
    rw [h0, mul_zero]

/-- The corrected residual (5.15) of a capital policy `h`: next-period consumption is
`f(h(K)) − h(h(K))`. -/
noncomputable def resEuler (β : ℝ) (u' f f' h : ℝ → ℝ) (K : ℝ) : ℝ :=
  β * u' (f (h K) - h (h K)) / u' (f K - h K) * f' (h K) - 1

/-- (5.15) as printed: next-period consumption at `f(h(K_{t+1})) − h(h(K_t))`,
`K_{t+1} = h(K_t)`. -/
noncomputable def resEulerPrinted (β : ℝ) (u' f f' h : ℝ → ℝ) (K : ℝ) : ℝ :=
  β * u' (f (h (h K)) - h (h K)) / u' (f K - h K) * f' (h K) - 1

/-- HM, (5.15), p. 249: in the `AK` model `f(K) = AK` (`A > 1`) with log utility, `u'(C) = 1/C`,
the exact capital policy `h(K) = βAK` has zero (corrected) residual at every `K > 0`. -/
theorem eq_5_15_exact_zero {β A K : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hA : 0 < A) (hK : 0 < K) :
    resEuler β (fun C => 1 / C) (fun K => A * K) (fun _ => A) (fun K => β * A * K) K = 0 := by
  simp only [resEuler]
  have h1 : 0 < 1 - β := by linarith
  have hne : A * K - β * A * K ≠ 0 := by
    have : 0 < A * K - β * A * K := by nlinarith [mul_pos hA hK]
    exact this.ne'
  have hne2 : A * (β * A * K) - β * A * (β * A * K) ≠ 0 := by
    have : 0 < A * (β * A * K) - β * A * (β * A * K) := by
      have := mul_pos (mul_pos hβ hA) (mul_pos hA hK)
      nlinarith
    exact this.ne'
  field_simp
  ring

/-- Correction to HM, (5.15), p. 249: the printed residual, which evaluates next-period
consumption at `f(ĥ(K_{t+1})) − ĥ(ĥ(K_t))`, does not vanish at the exact solution: with `A = 3`,
`β = 1/2`, `K = 1` it equals `−1/2`. -/
theorem eq_5_15_printed_counterexample :
    resEuler (1 / 2) (fun C => 1 / C) (fun K => 3 * K) (fun _ => 3) (fun K => 1 / 2 * 3 * K) 1 = 0 ∧
      resEulerPrinted (1 / 2) (fun C => 1 / C) (fun K => 3 * K) (fun _ => 3)
        (fun K => 1 / 2 * 3 * K) 1 = -1 / 2 := by
  refine ⟨eq_5_15_exact_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  simp only [resEulerPrinted]
  norm_num

/-- **HM, §5.4**, p. 257: the steady state `K = (αβ/(1 − β(1 − δ)))^{1/(1−α)}` and
`C = K^α − δK` solve the resource constraint (5.20a) and the Euler equation (5.20b) with
`K_t = K_{t+1} = K`, `C_t = C_{t+1} = C`. -/
theorem dg_steady_state {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) :
    let K := (α * β / (1 - β * (1 - δ))) ^ (1 / (1 - α))
    0 = K ^ α + (1 - δ) * K - (K ^ α - δ * K) - K ∧
      β * (1 - δ + α * K ^ (α - 1)) - 1 = 0 := by
  intro K
  refine ⟨by ring, ?_⟩
  have hden : 0 < 1 - β * (1 - δ) := by nlinarith
  have hx : 0 < α * β / (1 - β * (1 - δ)) := by positivity
  have h1α : 1 - α ≠ 0 := by linarith
  have hK : K ^ (α - 1) = (α * β / (1 - β * (1 - δ)))⁻¹ := by
    simp only [K]
    rw [← Real.rpow_mul hx.le]
    have : 1 / (1 - α) * (α - 1) = -1 := by field_simp; ring
    rw [this, Real.rpow_neg_one]
  rw [hK, inv_div]
  field_simp
  ring

/-- **HM, (5.21)**, p. 257: with `K̃ = K^α + (1 − δ)K − ĥ(K)` (5.21a), the residual (5.21b)
`1 − β(ĥ(K)/ĥ(K̃))^η(1 − δ + αK̃^{α−1})` vanishes iff the Euler equation (5.20b) holds at
`C_t = ĥ(K)`, `C_{t+1} = ĥ(K̃)`. -/
theorem eq_5_21 {β η α δ C C' Kt : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    1 - β * (C / C') ^ η * (1 - δ + α * Kt ^ (α - 1)) = 0 ↔
      (C' / C) ^ (-η) * β * (1 - δ + α * Kt ^ (α - 1)) - 1 = 0 := by
  have h : (C / C') ^ η = (C' / C) ^ (-η) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [h]
  constructor <;> intro h' <;> linarith

/-- HM, p. 259: the Euler equation residual `EER = C̃/ĥ(K) − 1` with
`C̃ = ĥ(K̃)[β(1 − δ + αK̃^{α−1})]^{−1/η}` equals `(1 − R)^{−1/η} − 1`, `R` the residual (5.21b). -/
theorem dg_eer_residual {β η C C' Rk : ℝ} (hβ : 0 < β) (hη : 0 < η) (hC : 0 < C)
    (hC' : 0 < C') (hR : 0 < Rk) :
    C' * (β * Rk) ^ (-1 / η) / C - 1 =
      (1 - (1 - β * (C / C') ^ η * Rk)) ^ (-1 / η) - 1 := by
  congr 1
  have hcc : 0 < C / C' := by positivity
  have e1 : β * (C / C') ^ η * Rk = (β * Rk) * (C / C') ^ η := by ring
  rw [sub_sub_cancel, e1, Real.mul_rpow (x := β * Rk) (y := (C / C') ^ η) (by positivity)
      (by positivity),
    ← Real.rpow_mul hcc.le, show η * (-1 / η) = -1 by field_simp, Real.rpow_neg_one, inv_div]
  field_simp

/-- HM, p. 259: the Euler equation residual vanishes iff the residual (5.21b) does. -/
theorem dg_eer_zero_iff {β η C C' Rk : ℝ} (hβ : 0 < β) (hη : 0 < η) (hC : 0 < C)
    (hC' : 0 < C') (hR : 0 < Rk) :
    C' * (β * Rk) ^ (-1 / η) / C - 1 = 0 ↔ 1 - β * (C / C') ^ η * Rk = 0 := by
  rw [dg_eer_residual hβ hη hC hC' hR, sub_sub_cancel]
  have hpos : 0 < β * (C / C') ^ η * Rk := by positivity
  constructor
  · intro h
    have h1 : (β * (C / C') ^ η * Rk) ^ (-1 / η) = 1 := by linarith
    have h2 : ((β * (C / C') ^ η * Rk) ^ (-1 / η)) ^ (-η) = β * (C / C') ^ η * Rk := by
      rw [← Real.rpow_mul hpos.le, show -1 / η * -η = 1 by field_simp, Real.rpow_one]
    rw [h1, Real.one_rpow] at h2
    linarith
  · intro h
    have h1 : β * (C / C') ^ η * Rk = 1 := by linarith
    rw [h1, Real.one_rpow, sub_self]

/-- HM, p. 249 (corrected): from (5.1a) `λ = c^{−η}(1 − L)^{θ(1−η)}`, consumption is
`c = [(1 − L)^{θ(1−η)}/λ]^{1/η}`; combined with (5.1b) the hours equation reads
`[(1 − L)^{θ(1−η)}/h^λ]^{1/η} = ((1 − α)/θ)(1 − L)Z L^{−α}k^α`. -/
theorem res_hours_consumption {c η X lam : ℝ} (hc : 0 < c) (hη : 0 < η) (hX : 0 < X)
    (hlam : lam = c ^ (-η) * X) : c = (X / lam) ^ (1 / η) := by
  have e : X / lam = c ^ η := by
    rw [hlam, Real.rpow_neg hc.le]
    have : 0 < c ^ η := by positivity
    field_simp
  rw [e, ← Real.rpow_mul hc.le, mul_one_div_cancel hη.ne', Real.rpow_one]

/-- Correction to HM, p. 249: the hours equation is printed with the exponent `η` instead of
`1/η`. With `η = 2`, `c = 2`, `(1 − L)^{θ(1−η)} = 1` (so `λ = 1/4`) the printed left side is
`16 ≠ c = 2`. -/
theorem res_hours_printed_counterexample :
    let lam : ℝ := (2 : ℝ) ^ (-(2 : ℝ)) * 1
    (1 / lam) ^ (2 : ℝ) = 16 ∧ (1 / lam) ^ (1 / (2 : ℝ)) = 2 := by
  intro lam
  have hl : lam = 1 / 4 := by
    simp only [lam, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
    norm_num
  rw [hl]
  refine ⟨by norm_num, ?_⟩
  rw [show (1 : ℝ) / (1 / 4) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark model reduced to the policy function for hours

HM, §5.2.1, pp. 232–235, and §5.3.3, pp. 248–249. Given hours `L_t = h^L(k_t, z_t)`, the
system (5.1a)–(5.1g) determines all other variables of the benchmark business cycle model, so
the Euler equation (5.1h) becomes a functional equation in `h^L` alone (`n(u) = 1`).

Proved:
* given `(k, Z, L)` with `L < 1`, the equations (5.1a)–(5.1g) hold iff
  `y = Zk^αL^{1−α}`, `w = (1 − α)y/L`, `r = αy/k`, `c = w(1 − L)/θ`, `i = y − c`,
  `k' = ((1 − δ)k + i)/a` and `λ = c^{−η}(1 − L)^{θ(1−η)}`: the recursive solution exists and is
  unique (`eq_5_1_reduction`);
* the residual (5.2b) is zero iff the Euler equation (5.1h) holds, for any expectation operator
  (`eq_5_2b`);
* beyond the text (the book only says the hours equation of p. 249 "must be solved
  numerically"): written as `λ^{−1/η} = ((1 − α)Zk^α/θ) L^{−α}(1 − L)^e` with
  `e = 1 − θ(1 − η)/η`, its right side is strictly decreasing in `L ∈ (0, 1)` when `e > 0`
  (in particular for `η ≥ 1`), so it has at most one root (`rbc_hours_strictAnti`,
  `rbc_hours_at_most_one`, `rbc_hours_exponent_pos`).
-/

namespace HM.WeightedResiduals

open Real

/-- **HM, (5.1a)–(5.1g)**, pp. 233–234: given `k`, `Z`, hours `L < 1`, `θ > 0` and
`a ≠ 0`, the seven equations hold iff output, the wage, the rental rate, consumption,
investment, next-period capital and marginal utility are given by the recursive solution of
p. 233. -/
theorem eq_5_1_reduction {α δ η θ a k Z L y w r c i k' lam : ℝ} (hL1 : L < 1) (hθ : 0 < θ)
    (ha : a ≠ 0) :
    (0 = c ^ (-η) * (1 - L) ^ (θ * (1 - η)) - lam ∧ 0 = θ * c - w * (1 - L) ∧
      0 = y - Z * k ^ α * L ^ (1 - α) ∧ 0 = w - (1 - α) * y / L ∧ 0 = r - α * y / k ∧
      0 = y - c - i ∧ 0 = a * k' - (1 - δ) * k - i) ↔
    (y = Z * k ^ α * L ^ (1 - α) ∧ w = (1 - α) * y / L ∧ r = α * y / k ∧
      c = w * (1 - L) / θ ∧ i = y - c ∧ k' = ((1 - δ) * k + i) / a ∧
      lam = c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
  have h1L : 0 < 1 - L := by linarith
  constructor
  · rintro ⟨ha', hb, hc, hd, he, hf, hg⟩
    refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, ?_, by linarith⟩
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨hy, hw, hr, hc, hi, hk', hlam⟩
    refine ⟨by linarith, ?_, by linarith, by linarith, by linarith, by linarith, ?_⟩
    · rw [hc]
      field_simp
      ring
    · rw [hk']
      field_simp
      ring

/-- **HM, (5.2b)**, p. 234: with `rhs = E_t λ_{t+1}(1 − δ + r_{t+1})` (5.2a), the residual
`hλ − βa^{−η} rhs` vanishes iff the Euler equation (5.1h) `0 = λ_t − βa^{−η} E_t λ_{t+1}(1 − δ +
r_{t+1})` holds; for a finite-state expectation `E_t X = ∑ pⱼXⱼ`. -/
theorem eq_5_2b {n : ℕ} (β a η lam δ : ℝ) (p lam' r' : Fin n → ℝ) :
    lam - β * a ^ (-η) * (∑ j, p j * (lam' j * (1 - δ + r' j))) = 0 ↔
      lam = β * a ^ (-η) * ∑ j, p j * (lam' j * (1 - δ + r' j)) := sub_eq_zero

/-- The exponent `e = 1 − θ(1 − η)/η` of `(1 − L)` in the hours equation is positive when
`η ≥ 1` (`θ > 0`). -/
theorem rbc_hours_exponent_pos {θ η : ℝ} (hθ : 0 < θ) (hη : 1 ≤ η) : 0 < 1 - θ * (1 - η) / η := by
  have hη0 : 0 < η := by linarith
  have : θ * (1 - η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη0.le
  linarith

/-- Beyond the text (p. 249): for `α > 0` and `e > 0`, `L ↦ L^{−α}(1 − L)^e` is strictly
decreasing on `(0, 1)`. -/
theorem rbc_hours_strictAnti {α e : ℝ} (hα : 0 < α) (he : 0 < e) :
    StrictAntiOn (fun L : ℝ => L ^ (-α) * (1 - L) ^ e) (Set.Ioo 0 1) := by
  intro L₁ h₁ L₂ h₂ h12
  have ha : L₂ ^ (-α) < L₁ ^ (-α) := Real.rpow_lt_rpow_of_neg h₁.1 h12 (by linarith)
  have hb : (1 - L₂) ^ e < (1 - L₁) ^ e :=
    Real.rpow_lt_rpow (by linarith [h₂.2]) (by linarith) he
  have hpa : 0 < L₂ ^ (-α) := Real.rpow_pos_of_pos h₂.1 _
  have hpb : 0 < (1 - L₂) ^ e := Real.rpow_pos_of_pos (by linarith [h₂.2]) _
  exact mul_lt_mul'' ha hb hpa.le hpb.le

/-- Beyond the text (p. 249): the hours equation `λ^{−1/η} = A L^{−α}(1 − L)^e`, `A ≠ 0`,
has at most one root `L ∈ (0, 1)` when `α > 0` and `e > 0`. -/
theorem rbc_hours_at_most_one {α e A rhs L₁ L₂ : ℝ} (hα : 0 < α) (he : 0 < e) (hA : A ≠ 0)
    (h₁ : L₁ ∈ Set.Ioo (0 : ℝ) 1) (h₂ : L₂ ∈ Set.Ioo (0 : ℝ) 1)
    (e₁ : rhs = A * (L₁ ^ (-α) * (1 - L₁) ^ e)) (e₂ : rhs = A * (L₂ ^ (-α) * (1 - L₂) ^ e)) :
    L₁ = L₂ := by
  have h : L₁ ^ (-α) * (1 - L₁) ^ e = L₂ ^ (-α) * (1 - L₂) ^ e :=
    mul_left_cancel₀ hA (e₁.symm.trans e₂)
  exact (rbc_hours_strictAnti hα he).injOn h₁ h₂ h

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark search and matching model

HM, §5.6, pp. 264–272: the Petrosky-Nadeau–Zhang / Heiberger version of the DMP model.

Proved:
* the matching function `M = UV/(U^τ + V^τ)^{1/τ}` of p. 268 satisfies `0 < M ≤ min(U, V)`, so
  `κ_w = M/U` and `κ_f = M/V` lie in `(0, 1]` (`sm_match_le_min`);
* the CES mean `(U^τ + V^τ)^{1/τ}` is strictly decreasing in `τ > 0` (`sm_ces_strictAnti`);
  hence for `0 < M < min(U, V)` there is exactly one `τ > 0` with `M = UV/(U^τ + V^τ)^{1/τ}`
  (`sm_tau_existsUnique`) — the calibration `U = 0.1`, `κ_w = 0.45`, `κ_f = 0.71` meets this
  condition and gives `ω = 0.05` (`sm_calibration`); the value `1.2897` is numeric;
* (5.31d) as printed, `UV/(U^τ + V^τ)^{1−τ}`, gives `κ_w > 1` at `τ = 2`, `U = V = 0.9`
  (`eq_5_31d_printed_counterexample`);
* the aggregate resource constraint `C = Y − cV` from the budget (5.26), zero retained earnings
  and `T = Ub` (`sm_resource_constraint`);
* the envelope recursion for the net value of a job: with `M' = βu'(C')/u'(C)` it is
  `ψ = w − b + (1 − ω − κ_w)E[M'ψ']`; (5.30) as printed carries an extra `β` (the stochastic
  discount factor already contains `β`), as does the definition `ζ̃ = βE[M'ζ']` on p. 267,
  while (5.31i) is the single-`β` form (`eq_5_30`, `eq_5_30_printed_counterexample`,
  `eq_5_31i`);
* Nash bargaining: `w` maximises `ζ^{1−ϕ}ψ^ϕ` iff `ϕζ = (1 − ϕ)ψ` (Miao's `dm_nash_solution`);
  with the same sharing next period this yields (5.31g), `w = (1 − ϕ)b + ϕ(Z + cV/U)`
  (`sm_nash_sharing`, `sm_sharing_expectation`, `eq_5_31g`);
* the stationary system: `ω = M/N` (5.32e) and
  `ζ̃ = β(1 − ϕ)(1 − b)/(1 − β(1 − ω) + βϕκ_w)` (5.32f); the vacancy condition is `c = κ_fζ̃`,
  and the printed (5.32g) `c = κ_fζ` differs since `ζ̃ = βζ` (`eq_5_32`,
  `eq_5_32g_printed`).
-/

namespace HM.WeightedResiduals

open Real

/-- The CES mean `(U^τ + V^τ)^{1/τ}`. -/
noncomputable def smCES (τ U V : ℝ) : ℝ := (U ^ τ + V ^ τ) ^ (1 / τ)

/-- The matching function of p. 268, `M = UV/(U^τ + V^τ)^{1/τ}`. -/
noncomputable def smMatch (τ U V : ℝ) : ℝ := U * V / smCES τ U V

/-- `(x^τ)^{1/τ} = x` for `x ≥ 0`, `τ ≠ 0`. -/
theorem sm_rpow_inv {x τ : ℝ} (hx : 0 ≤ x) (hτ : τ ≠ 0) : (x ^ τ) ^ (1 / τ) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hτ, Real.rpow_one]

/-- HM, p. 268: for `U, V, τ > 0` the CES mean is at least `max(U, V)`; hence
`0 < M ≤ min(U, V)` and the rates `κ_w = M/U`, `κ_f = M/V` lie in `(0, 1]`. -/
theorem sm_match_le_min {τ U V : ℝ} (hτ : 0 < τ) (hU : 0 < U) (hV : 0 < V) :
    max U V ≤ smCES τ U V ∧ 0 < smMatch τ U V ∧ smMatch τ U V ≤ min U V ∧
      smMatch τ U V / U ≤ 1 ∧ smMatch τ U V / V ≤ 1 := by
  have hUτ : 0 < U ^ τ := Real.rpow_pos_of_pos hU τ
  have hVτ : 0 < V ^ τ := Real.rpow_pos_of_pos hV τ
  have hge : ∀ x, 0 < x → x ^ τ ≤ U ^ τ + V ^ τ → x ≤ smCES τ U V := by
    intro x hx h
    rw [smCES, ← sm_rpow_inv hx.le hτ.ne']
    exact Real.rpow_le_rpow (by positivity) h (by positivity)
  have h1 : U ≤ smCES τ U V := hge U hU (by linarith)
  have h2 : V ≤ smCES τ U V := hge V hV (by linarith)
  have hpos : 0 < smCES τ U V := lt_of_lt_of_le hU h1
  have hmU : smMatch τ U V ≤ U := by
    rw [smMatch, div_le_iff₀ hpos]
    nlinarith
  have hmV : smMatch τ U V ≤ V := by
    rw [smMatch, div_le_iff₀ hpos]
    nlinarith
  refine ⟨max_le h1 h2, by unfold smMatch; positivity, le_min hmU hmV, ?_, ?_⟩
  · rw [div_le_one hU]; exact hmU
  · rw [div_le_one hV]; exact hmV

/-- HM, p. 270: for `U, V > 0` the CES mean `(U^τ + V^τ)^{1/τ}` is strictly decreasing in
`τ > 0`. -/
theorem sm_ces_strictAnti {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    StrictAntiOn (fun τ => smCES τ U V) (Set.Ioi 0) := by
  set m := max U V with hmdef
  have hm : 0 < m := lt_max_of_lt_left hU
  set s₁ := U / m
  set s₂ := V / m
  have hs₁ : 0 < s₁ := div_pos hU hm
  have hs₂ : 0 < s₂ := div_pos hV hm
  have hs₁1 : s₁ ≤ 1 := (div_le_one hm).mpr (le_max_left U V)
  have hs₂1 : s₂ ≤ 1 := (div_le_one hm).mpr (le_max_right U V)
  have hfac : ∀ τ, 0 < τ → smCES τ U V = m * (s₁ ^ τ + s₂ ^ τ) ^ (1 / τ) := by
    intro τ hτ
    have hU' : U = m * s₁ := by simp only [s₁]; field_simp
    have hV' : V = m * s₂ := by simp only [s₂]; field_simp
    rw [smCES, hU', hV', Real.mul_rpow hm.le hs₁.le, Real.mul_rpow hm.le hs₂.le, ← mul_add,
      Real.mul_rpow (by positivity) (by positivity), sm_rpow_inv hm.le hτ.ne']
  have hB : ∀ τ : ℝ, 1 < s₁ ^ τ + s₂ ^ τ := by
    intro τ
    rcases max_choice U V with h | h
    · have : s₁ = 1 := by
        change U / m = 1
        rw [hmdef, h]
        exact div_self hU.ne'
      rw [this, Real.one_rpow]
      linarith [Real.rpow_pos_of_pos hs₂ τ]
    · have : s₂ = 1 := by
        change V / m = 1
        rw [hmdef, h]
        exact div_self hV.ne'
      rw [this, Real.one_rpow]
      linarith [Real.rpow_pos_of_pos hs₁ τ]
  intro τ₁ h₁ τ₂ h₂ h12
  have h₁' : 0 < τ₁ := h₁
  have h₂' : 0 < τ₂ := h₂
  simp only
  rw [hfac τ₁ h₁', hfac τ₂ h₂']
  refine mul_lt_mul_of_pos_left ?_ hm
  have hle : s₁ ^ τ₂ + s₂ ^ τ₂ ≤ s₁ ^ τ₁ + s₂ ^ τ₁ :=
    add_le_add (Real.rpow_le_rpow_of_exponent_ge hs₁ hs₁1 h12.le)
      (Real.rpow_le_rpow_of_exponent_ge hs₂ hs₂1 h12.le)
  calc (s₁ ^ τ₂ + s₂ ^ τ₂) ^ (1 / τ₂) ≤ (s₁ ^ τ₁ + s₂ ^ τ₁) ^ (1 / τ₂) :=
        Real.rpow_le_rpow (by linarith [hB τ₂]) hle (by positivity)
    _ < (s₁ ^ τ₁ + s₂ ^ τ₁) ^ (1 / τ₁) :=
        Real.rpow_lt_rpow_of_exponent_lt (hB τ₁) (one_div_lt_one_div_of_lt h₁' h12)

/-- HM, pp. 268–270: if `0 < M < min(U, V)` there is exactly one `τ > 0` with
`M = UV/(U^τ + V^τ)^{1/τ}`; the book's `τ = 1.2897` is this root, computed numerically. -/
theorem sm_tau_existsUnique {U V M : ℝ} (hU : 0 < U) (hV : 0 < V) (hM : 0 < M) (hMU : M < U)
    (hMV : M < V) : ∃! τ, 0 < τ ∧ smMatch τ U V = M := by
  set T := U * V / M with hT
  have hiff : ∀ τ, 0 < τ → (smMatch τ U V = M ↔ smCES τ U V = T) := by
    intro τ hτ
    have hpos : 0 < smCES τ U V :=
      lt_of_lt_of_le hU ((sm_match_le_min hτ hU hV).1.trans' (le_max_left U V))
    rw [smMatch, hT, div_eq_iff hpos.ne', eq_div_iff hM.ne']
    constructor <;> intro h <;> linarith
  set m := max U V
  set n := min U V
  have hn : 0 < n := lt_min hU hV
  have hm : 0 < m := lt_max_of_lt_left hU
  have hTm : m < T := by
    rw [hT, lt_div_iff₀ hM]
    change max U V * M < U * V
    rcases max_choice U V with h | h <;> rw [h] <;> nlinarith
  have hnm : n ≤ m := min_le_max
  -- the bounds `2^{1/τ} n ≤ smCES τ ≤ 2^{1/τ} m`
  have hupper : ∀ τ, 0 < τ → smCES τ U V ≤ 2 ^ (1 / τ) * m := by
    intro τ hτ
    have h1 : U ^ τ ≤ m ^ τ := Real.rpow_le_rpow hU.le (le_max_left U V) hτ.le
    have h2 : V ^ τ ≤ m ^ τ := Real.rpow_le_rpow hV.le (le_max_right U V) hτ.le
    calc smCES τ U V ≤ (2 * m ^ τ) ^ (1 / τ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 2 ^ (1 / τ) * m := by
          rw [Real.mul_rpow (by norm_num) (by positivity), sm_rpow_inv hm.le hτ.ne']
  have hlower : ∀ τ, 0 < τ → 2 ^ (1 / τ) * n ≤ smCES τ U V := by
    intro τ hτ
    have h1 : n ^ τ ≤ U ^ τ := Real.rpow_le_rpow hn.le (min_le_left U V) hτ.le
    have h2 : n ^ τ ≤ V ^ τ := Real.rpow_le_rpow hn.le (min_le_right U V) hτ.le
    calc 2 ^ (1 / τ) * n = (2 * n ^ τ) ^ (1 / τ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), sm_rpow_inv hn.le hτ.ne']
      _ ≤ smCES τ U V := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- a large `τ₂` with `smCES τ₂ < T`
  set q := T / m
  have hq : 1 < q := (one_lt_div hm).mpr hTm
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set τ₂ := 2 * Real.log 2 / Real.log q
  have hτ₂ : 0 < τ₂ := by positivity
  have hf₂ : smCES τ₂ U V < T := by
    have h2 : (2 : ℝ) ^ (1 / τ₂) = Real.exp (Real.log q / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      simp only [τ₂]
      field_simp
    have h3 : Real.exp (Real.log q / 2) < q := by
      calc Real.exp (Real.log q / 2) < Real.exp (Real.log q) := Real.exp_lt_exp.mpr (by linarith)
        _ = q := Real.exp_log (by linarith)
    calc smCES τ₂ U V ≤ 2 ^ (1 / τ₂) * m := hupper τ₂ hτ₂
      _ < q * m := by rw [h2]; exact mul_lt_mul_of_pos_right h3 hm
      _ = T := by simp only [q]; field_simp
  -- a small `τ₁` with `T < smCES τ₁`
  set r := 2 * T / n
  have hTn : n < T := lt_of_le_of_lt hnm hTm
  have hr : 1 < r := by
    simp only [r]
    rw [one_lt_div hn]
    linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  set τ₁ := Real.log 2 / Real.log r
  have hτ₁ : 0 < τ₁ := by positivity
  have hf₁ : T < smCES τ₁ U V := by
    have h2 : (2 : ℝ) ^ (1 / τ₁) = r := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 * (1 / τ₁) = Real.log r := by
        simp only [τ₁]
        field_simp
      rw [this, Real.exp_log (by linarith)]
    calc T < 2 * T := by linarith
      _ = 2 ^ (1 / τ₁) * n := by rw [h2]; simp only [r]; field_simp
      _ ≤ smCES τ₁ U V := hlower τ₁ hτ₁
  have hanti := sm_ces_strictAnti hU hV
  have h12 : τ₁ < τ₂ := by
    by_contra hcon
    have hle : τ₂ ≤ τ₁ := le_of_not_gt hcon
    have := hanti.antitoneOn hτ₂ hτ₁ hle
    linarith
  have hcont : ContinuousOn (fun τ => smCES τ U V) (Set.Icc τ₁ τ₂) := by
    have hpos : ∀ τ ∈ Set.Icc τ₁ τ₂, 0 < τ := fun τ hτ => lt_of_lt_of_le hτ₁ hτ.1
    refine ContinuousOn.rpow ?_ ?_ ?_
    · refine ContinuousOn.add ?_ ?_
      · exact (continuous_const.rpow continuous_id fun _ => Or.inl hU.ne').continuousOn
      · exact (continuous_const.rpow continuous_id fun _ => Or.inl hV.ne').continuousOn
    · exact continuousOn_const.div continuousOn_id fun τ hτ => (hpos τ hτ).ne'
    · intro τ _
      left
      exact (add_pos (Real.rpow_pos_of_pos hU τ) (Real.rpow_pos_of_pos hV τ)).ne'
  obtain ⟨τ, hτmem, hτval⟩ :=
    intermediate_value_Icc' h12.le hcont ⟨hf₂.le, hf₁.le⟩
  have hτpos : 0 < τ := lt_of_lt_of_le hτ₁ hτmem.1
  refine ⟨τ, ⟨hτpos, (hiff τ hτpos).mpr hτval⟩, ?_⟩
  rintro τ' ⟨hτ'pos, hτ'val⟩
  have h' : smCES τ' U V = T := (hiff τ' hτ'pos).mp hτ'val
  exact hanti.injOn hτ'pos hτpos (h'.trans hτval.symm)

/-- HM, p. 270 and Table 5.4: with `U = 0.1`, `κ_w = 0.45`, `κ_f = 0.71`, the stationary flows
are `M = κ_wU = 0.045` and `V = M/κ_f`, so `0 < M < min(U, V)` and a unique `τ > 0` exists;
the separation rate is `ω = M/N = κ_wU/(1 − U) = 0.05`. -/
theorem sm_calibration :
    let M : ℝ := 0.45 * 0.1
    let V : ℝ := M / 0.71
    M / (1 - 0.1) = 0.05 ∧ (∃! τ, 0 < τ ∧ smMatch τ 0.1 V = M) := by
  intro M V
  refine ⟨by norm_num [M], ?_⟩
  exact sm_tau_existsUnique (by norm_num) (by norm_num [V, M]) (by norm_num [M])
    (by norm_num [M]) (by norm_num [V, M])

/-- Correction to HM, (5.31d), p. 269: the matching function is printed
`M = UV/(U^τ + V^τ)^{1−τ}`; with `τ = 2` and `U = V = 0.9` this gives `M = 1.3122 > U`, i.e.
`κ_w > 1`. The text (p. 268) and the calibration use the exponent `1/τ`. -/
theorem eq_5_31d_printed_counterexample :
    (0.9 : ℝ) * 0.9 / ((0.9 : ℝ) ^ (2 : ℝ) + (0.9 : ℝ) ^ (2 : ℝ)) ^ (1 - (2 : ℝ)) = 1.3122 ∧
      (1.3122 : ℝ) / 0.9 > 1 := by
  refine ⟨?_, by norm_num⟩
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
  norm_num

/-- HM, p. 268: from the budget constraint (5.26) with equality, zero retained earnings
`v(S' − S) + RE = 0`, `RE = Y − wN − cV − dS`, and `T = Ub`, `U = 1 − N`, the aggregate resource
constraint is `C = Y − cV`. -/
theorem sm_resource_constraint {d S w N b T C v S' Y c V U : ℝ}
    (hbud : d * S + w * N + (1 - N) * b - T - C = v * (S' - S))
    (hRE : v * (S' - S) + (Y - w * N - c * V - d * S) = 0) (hT : T = U * b) (hU : U = 1 - N) :
    C = Y - c * V := by
  subst hT hU
  linarith

/-- **HM, (5.30)**, p. 266, from the envelope theorem: if the household's marginal value of an
employed member satisfies `J_N = u'(C)(w − b) + β(1 − ω − κ_w) ∑ₛ pₛ J'_N(s)` (one more employed
member raises next-period employment by `1 − ω − κ_w`), then `ψ := J_N/u'(C)` satisfies
`ψ = w − b + (1 − ω − κ_w) ∑ₛ pₛ Mₛψₛ'` with the stochastic discount factor
`Mₛ = βu'(C'ₛ)/u'(C)` (which already contains `β`) and `ψ'ₛ = J'_N(s)/u'(C'ₛ)`. -/
theorem eq_5_30 {n : ℕ} {β up w b ω κ JN : ℝ} (p up' JN' : Fin n → ℝ) (hup : 0 < up)
    (hup' : ∀ s, 0 < up' s)
    (henv : JN = up * (w - b) + β * (1 - ω - κ) * ∑ s, p s * JN' s) :
    JN / up = w - b + (1 - ω - κ) * ∑ s, p s * (β * up' s / up) * (JN' s / up' s) := by
  rw [henv]
  have e : ∀ s, p s * (β * up' s / up) * (JN' s / up' s) = β / up * (p s * JN' s) := by
    intro s
    have := hup' s
    field_simp
  simp only [e, ← Finset.mul_sum]
  field_simp

/-- Correction to HM, (5.30), p. 266: the printed recursion
`ψ = w − b + β(1 − ω − κ_w)E[Mψ']` discounts twice, since `M = β(C'/C)^{−η}` already contains
`β`. Example: one state, `β = 1/2`, `M = 1/2`, `ψ' = 1`, `1 − ω − κ_w = 1/2`: the envelope
recursion gives `ψ − (w − b) = 1/4`, the printed one `1/8`. -/
theorem eq_5_30_printed_counterexample :
    (1 / 2 : ℝ) * ((1 / 2) * 1) = 1 / 4 ∧ (1 / 2 : ℝ) * (1 / 2) * ((1 / 2) * 1) = 1 / 8 := by
  norm_num

/-- **HM, (5.31i)**, p. 269: with `M'ₛ = β(C'ₛ/C)^{−η}`, the expected discounted value
`ζ̃ = E[M'ζ']`, `ζ' = Z' − w' + (1 − ω)ζ̃'`, equals the printed single-`β` form
`β E[(C/C')^η (Z' − w' + (1 − ω)ζ̃')]`. -/
theorem eq_5_31i {n : ℕ} {β C η ω : ℝ} (p C' Z' w' ζ' : Fin n → ℝ) (hC : 0 < C)
    (hC' : ∀ s, 0 < C' s) :
    ∑ s, p s * (β * (C' s / C) ^ (-η)) * (Z' s - w' s + (1 - ω) * ζ' s) =
      β * ∑ s, p s * ((C / C' s) ^ η * (Z' s - w' s + (1 - ω) * ζ' s)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : (C' s / C) ^ (-η) = (C / C' s) ^ η := by
    rw [Real.rpow_neg (div_pos (hC' s) hC).le, ← Real.inv_rpow (div_pos (hC' s) hC).le, inv_div]
  rw [h]
  ring

/-- HM, p. 268 (Nash bargaining): for `0 < ϕ < 1`, with the firm's value `ζ = A − w` and the
worker's net value `ψ = w − B`, the wage `w` maximises `ψ^ϕ ζ^{1−ϕ}` over `ψ, ζ ≥ 0` iff
`ϕζ = (1 − ϕ)ψ` (Miao's `dm_nash_solution`). -/
theorem sm_nash_sharing {ϕ A B w : ℝ} (hϕ0 : 0 < ϕ) (hϕ1 : ϕ < 1) (hs : 0 < A - B) :
    (0 ≤ w - B ∧ 0 ≤ A - w ∧
      IsMaxOn (fun w' => (-B + w') ^ ϕ * (A - w') ^ (1 - ϕ)) {w' | 0 ≤ -B + w' ∧ 0 ≤ A - w'} w) ↔
      ϕ * (A - w) = (1 - ϕ) * (w - B) := by
  have h := Miao.SearchAndMatching.dm_nash_solution (x₀ := -B) (y₀ := A) (w := w) hϕ0 hϕ1
    (by linarith)
  rw [show w - B = -B + w by ring]
  exact h

/-- HM, p. 268: if the surplus is shared as `ψ'ₛ = (ϕ/(1 − ϕ))ζ'ₛ` in every state next period,
then `E[M'ψ'] = (ϕ/(1 − ϕ))E[M'ζ'] = (ϕ/(1 − ϕ))ζ̃`. -/
theorem sm_sharing_expectation {n : ℕ} {ϕ : ℝ} (p M ψ' ζ' : Fin n → ℝ)
    (h : ∀ s, ψ' s = ϕ / (1 - ϕ) * ζ' s) :
    ∑ s, p s * M s * ψ' s = ϕ / (1 - ϕ) * ∑ s, p s * M s * ζ' s := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  ring

/-- **HM, (5.31g)**, p. 268: with `ζ = Z − w + (1 − ω)ζ̃`,
`ψ = w − b + (1 − ω − κ_w)E[M'ψ']`, the sharing rule `ϕζ = (1 − ϕ)ψ` now and next period
(`E[M'ψ'] = (ϕ/(1 − ϕ))ζ̃`), the vacancy condition `c = κ_fζ̃` and consistent matching
`κ_wU = κ_fV`, the wage is `w = (1 − ϕ)b + ϕ(Z + cV/U)`. -/
theorem eq_5_31g {ϕ Z w ω ζt b κw κf c U V X : ℝ} (hϕ1 : ϕ < 1) (hU : U ≠ 0)
    (hshare : ϕ * (Z - w + (1 - ω) * ζt) = (1 - ϕ) * (w - b + (1 - ω - κw) * X))
    (hX : X = ϕ / (1 - ϕ) * ζt) (hc : c = κf * ζt) (hmatch : κw * U = κf * V) :
    w = (1 - ϕ) * b + ϕ * (Z + c * V / U) := by
  have h1 : 1 - ϕ ≠ 0 := by linarith
  have hX' : (1 - ϕ) * X = ϕ * ζt := by rw [hX]; field_simp
  have hcV : c * V / U = κw * ζt := by
    rw [hc]
    field_simp
    linear_combination ζt * hmatch.symm
  rw [hcV]
  linear_combination -hshare - (1 - ω - κw) * hX'

/-- **HM, (5.32e)–(5.32f)**, p. 269: in the stationary equilibrium (`Z = 1`, constant `C`, so
`ζ̃ = βζ`), with `ζ = 1 − w + (1 − ω)ζ̃`, the wage (5.32h) `w = (1 − ϕ)b + ϕ(1 + cV/U)`,
`c = κ_fζ̃` and `M = κ_wU = κ_fV`, `N = 1 − U`, `N = (1 − ω)N + M`:
`ω = M/N` and `ζ̃ = β(1 − ϕ)(1 − b)/(1 − β(1 − ω) + βϕκ_w)`. -/
theorem eq_5_32 {β ϕ b ω ζ ζt w c κw κf U V N M : ℝ} (hU : U ≠ 0) (hN : N ≠ 0)
    (hden : 1 - β * (1 - ω) + β * ϕ * κw ≠ 0)
    (hζt : ζt = β * ζ) (hζ : ζ = 1 - w + (1 - ω) * ζt)
    (hw : w = (1 - ϕ) * b + ϕ * (1 + c * V / U)) (hc : c = κf * ζt)
    (hMU : M = κw * U) (hMV : M = κf * V) (hNs : N = (1 - ω) * N + M) :
    ω = M / N ∧ ζt = β * (1 - ϕ) * (1 - b) / (1 - β * (1 - ω) + β * ϕ * κw) := by
  refine ⟨by field_simp; linarith, ?_⟩
  have hcV : c * V / U = κw * ζt := by
    rw [hc]
    field_simp
    linear_combination ζt * (hMV.symm.trans hMU)
  rw [eq_div_iff hden]
  rw [hcV] at hw
  linear_combination hζt + β * hζ - β * hw

/-- Correction to HM, (5.32g), p. 269: the vacancy condition is `c = κ_fζ̃`, not `c = κ_fζ`.
In the stationary equilibrium `ζ̃ = βζ`, so the two differ whenever `β ≠ 1`, `κ_f ≠ 0` and
`ζ ≠ 0`. -/
theorem eq_5_32g_printed {β κf ζ : ℝ} (hβ : β ≠ 1) (hκ : κf ≠ 0) (hζ : ζ ≠ 0) :
    κf * (β * ζ) ≠ κf * ζ := by
  intro h
  have : β * ζ = ζ := mul_left_cancel₀ hκ h
  have : (β - 1) * ζ = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hβ (by linarith)
  · exact hζ h1

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The benchmark business cycle model with disaster risk

HM, §5.7.1–§5.7.2, pp. 275–285.

Proved:
* Table 5.5 (p. 276): the equity premium over bills is `6.88 − 1.03 = 5.85`, not the printed
  `5.75` (the bonds premium `6.88 − 2.53 = 4.35` is consistent); with `5.85` the Sharpe ratio
  rounds to `0.27`, not `0.26` (`dis_table_5_5`);
* p. 278–279: the binary disaster indicator has mean `p` and variance `p(1 − p)`, and
  `d̃ = p + √(p(1 − p)) s` (5.38) has the same two moments for any `s` with mean `0` and
  variance `1` (`dis_bernoulli_moments`, `eq_5_38`);
* the scaling `λ_t = Λ_t A_{t−1}^η` turns `Λ_{t+1}/Λ_t` into `a_t^{−η}λ_{t+1}/λ_t`, which gives
  (5.37i) (`dis_lambda_scaling`);
* the deterministic stationary solution (5.39a)–(5.39f) (`eq_5_39b`, `eq_5_39c`, `eq_5_39de`,
  `eq_5_39f`); (5.39e) follows from (5.37h), not from (5.37f) as stated;
* p. 282: the printed residual of (5.37i) has `+pβa^{−η}∑…` without `e^{−ω}`; it exceeds the
  residual of (5.37i) by `pβa^{−η}(1 + e^{−ω})∑ⱼ(νⱼ/√π)(λⱼ₁/λ)(1 − δ + rⱼ₁) > 0`
  (`dis_residual_printed`);
* (5.44)–(5.45): (5.37i) says `E_t[m_{t+1}R_{t+1}] = 1`, and `R^f = 1/E_t m_{t+1}` is the price
  of a riskless bond (`eq_5_45`);
* p. 284: the deterministic riskless rate is `a^η/β` with `a = āe^{−ωp}`, strictly below
  `ā^η/β` when `ωp > 0` (`dis_riskless_deterministic`). The quoted `3.91%` is the annualised
  `ā^η/β`; at `ω = 0.067` the deterministic rate is below `3.69%`, and at `ω = 0.5108` it lies
  in `(2.0%, 2.2%)`, below the `2.55%` of the stochastic simulations — so the drop of the
  riskless rate is not something that "appears only in stochastic simulations"
  (`dis_riskless_391`, `dis_riskless_numbers`).
-/

namespace HM.WeightedResiduals

open Real

/-- Correction to HM, Table 5.5, p. 276: with the table's mean returns the equity premium over
bills is `6.88 − 1.03 = 5.85` (printed `5.75`, also in the text on p. 275), the premium over
bonds is `6.88 − 2.53 = 4.35`; the Sharpe ratios are `5.85/21.79 ∈ (0.265, 0.27)` (printed
`0.26`, which corresponds to `5.75/21.79 < 0.265`) and `4.35/21.79 ∈ (0.195, 0.205)`. -/
theorem dis_table_5_5 :
    (6.88 : ℝ) - 1.03 = 5.85 ∧ (6.88 : ℝ) - 2.53 = 4.35 ∧
      (0.265 : ℝ) < 5.85 / 21.79 ∧ (5.85 : ℝ) / 21.79 < 0.27 ∧ (5.75 : ℝ) / 21.79 < 0.265 ∧
      (0.195 : ℝ) < 4.35 / 21.79 ∧ (4.35 : ℝ) / 21.79 < 0.205 := by
  norm_num

/-- HM, pp. 278–279: the binary disaster indicator with `Prob(d = 1) = p` has mean
`µ = p·1 + (1 − p)·0 = p` and variance `σ² = p(1 − p)² + (1 − p)(0 − p)² = p(1 − p)`. -/
theorem dis_bernoulli_moments (p : ℝ) :
    p * 1 + (1 - p) * 0 = p ∧ p * (1 - p) ^ 2 + (1 - p) * (0 - p) ^ 2 = p * (1 - p) := by
  constructor <;> ring

/-- **HM, (5.38)**, p. 279: if `s` takes values `sⱼ` with probabilities `qⱼ` (`∑ qⱼ = 1`), mean
`0` and variance `1`, then `d̃ = p + √(p(1 − p)) s` has mean `p` and variance `p(1 − p)`, the
moments of the binary disaster indicator. -/
theorem eq_5_38 {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q s : Fin n → ℝ)
    (hq : ∑ j, q j = 1) (hs1 : ∑ j, q j * s j = 0) (hs2 : ∑ j, q j * s j ^ 2 = 1) :
    ∑ j, q j * (p + √(p * (1 - p)) * s j) = p ∧
      ∑ j, q j * (p + √(p * (1 - p)) * s j - p) ^ 2 = p * (1 - p) := by
  have hpp : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  constructor
  · have e : ∀ j, q j * (p + √(p * (1 - p)) * s j) = p * q j + √(p * (1 - p)) * (q j * s j) := by
      intro j; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hq, hs1]
    ring
  · have e : ∀ j, q j * (p + √(p * (1 - p)) * s j - p) ^ 2 =
        √(p * (1 - p)) ^ 2 * (q j * s j ^ 2) := by
      intro j; ring
    simp only [e, ← Finset.mul_sum, hs2, Real.sq_sqrt hpp, mul_one]

/-- HM, p. 277: with `λ_t := Λ_t A_{t−1}^η` (i.e. `Λ_t = λ_t A_{t−1}^{−η}`) and `A_t = a_tA_{t−1}`,
the marginal-utility ratio is `Λ_{t+1}/Λ_t = a_t^{−η} λ_{t+1}/λ_t`; this turns the Euler equation
`Λ_t = βE_tΛ_{t+1}e^{−ωd_{t+1}}(1 − δ + r_{t+1})` into (5.37i). -/
theorem dis_lambda_scaling {η a A lam lam' : ℝ} (ha : 0 < a) (hA : 0 < A) (hlam : lam ≠ 0) :
    lam' * (a * A) ^ (-η) / (lam * A ^ (-η)) = a ^ (-η) * (lam' / lam) := by
  rw [Real.mul_rpow ha.le hA.le]
  have : 0 < A ^ (-η) := Real.rpow_pos_of_pos hA _
  field_simp

/-- **HM, (5.39b)**, p. 279: in the deterministic stationary solution (`d̃ = p`, `z = 0`), the
Euler equation (5.37i) `1 = βa^{−η}e^{−ωp}(1 − δ + r)` and (5.37f) `r = αy/k` give
`y/k = (a^ηe^{ωp} − β(1 − δ))/(αβ)`. -/
theorem eq_5_39b {α β δ η ω p a yk : ℝ} (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (heul : 1 = β * a ^ (-η) * Real.exp (-(ω * p)) * (1 - δ + α * yk)) :
    yk = (a ^ η * Real.exp (ω * p) - β * (1 - δ)) / (α * β) := by
  have hae : a ^ (-η) * Real.exp (-(ω * p)) * (a ^ η * Real.exp (ω * p)) = 1 := by
    rw [Real.rpow_neg ha.le, Real.exp_neg]
    have h1 : 0 < a ^ η := Real.rpow_pos_of_pos ha _
    have h2 : 0 < Real.exp (ω * p) := Real.exp_pos _
    field_simp
  rw [eq_div_iff (by positivity)]
  have := congrArg (fun x => x * (a ^ η * Real.exp (ω * p))) heul
  linear_combination -this - (β * (1 - δ + α * yk)) * hae

/-- **HM, (5.39c)**, p. 279: from (5.37d) `y = k^α(aL)^{1−α}` the capital-labour ratio is
`k/L = a(y/k)^{1/(α−1)}`. -/
theorem eq_5_39c {α a k L : ℝ} (hα : α < 1) (ha : 0 < a) (hk : 0 < k) (hL : 0 < L) :
    k / L = a * ((k ^ α * (a * L) ^ (1 - α)) / k) ^ (1 / (α - 1)) := by
  have haL : 0 < a * L := mul_pos ha hL
  have hα1 : α - 1 ≠ 0 := by linarith
  have hyk : (k ^ α * (a * L) ^ (1 - α)) / k = (k / (a * L)) ^ (α - 1) := by
    rw [Real.div_rpow hk.le haL.le, Real.rpow_sub hk, Real.rpow_one,
      show (1 : ℝ) - α = -(α - 1) by ring, Real.rpow_neg haL.le, Real.rpow_sub haL,
      Real.rpow_one]
    have h1 : 0 < k ^ α := Real.rpow_pos_of_pos hk _
    have h2 : 0 < (a * L) ^ α := Real.rpow_pos_of_pos haL _
    field_simp
  rw [hyk, ← Real.rpow_mul (div_pos hk haL).le, mul_one_div_cancel hα1, Real.rpow_one]
  field_simp

/-- **HM, (5.39d)–(5.39e)**, pp. 279–280: in the stationary solution `k = e^{−ωp}k̃` (5.37c) gives
`k̃ = e^{ωp}k`, and the scaled capital law (5.37h) `ak̃ = (1 − δ)k + i` with `a = āe^{−ωp}` (5.39a)
gives `i = (ā − 1 + δ)k`. (The book attributes (5.39e) to (5.37f).) -/
theorem eq_5_39de {ω p a ā δ k kt i : ℝ} (hc : k = Real.exp (-(ω * p)) * kt)
    (ha : a = ā * Real.exp (-(ω * p))) (hh : a * kt = (1 - δ) * k + i) :
    kt = Real.exp (ω * p) * k ∧ i = (ā - 1 + δ) * k := by
  have hkt : kt = Real.exp (ω * p) * k := by
    rw [hc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  refine ⟨hkt, ?_⟩
  have hak : a * kt = ā * k := by
    rw [ha, hkt, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  linarith

/-- **HM, (5.39f)**, p. 280: (5.37b) `θc = w(1 − L)` gives `θ = (1 − L)w/c`. -/
theorem eq_5_39f {θ c w L : ℝ} (hc : c ≠ 0) (h : 0 = θ * c - w * (1 - L)) :
    θ = (1 - L) * w / c := by
  rw [eq_div_iff hc]
  linarith

/-- Correction to HM, p. 282: the residual of (5.37i) with Gauss–Hermite nodes is
`1 − βa^{−η}[(1 − p)∑ⱼ ν̃ⱼ(λⱼ₀/λ)(1 − δ + rⱼ₀) + p∑ⱼ ν̃ⱼ(λⱼ₁/λ)e^{−ω}(1 − δ + rⱼ₁)]`
(`ν̃ⱼ = νⱼ/√π`); the printed formula has `+pβa^{−η}∑ⱼ ν̃ⱼ(λⱼ₁/λ)(1 − δ + rⱼ₁)`. The printed residual
exceeds the correct one by `pβa^{−η}(1 + e^{−ω})∑ⱼ ν̃ⱼ(λⱼ₁/λ)(1 − δ + rⱼ₁)`, which is positive
for positive weights, multipliers and gross returns, so the two never vanish together. -/
theorem dis_residual_printed {n : ℕ} {p β a η ω lam δ : ℝ} (ν lam0 lam1 r0 r1 : Fin n → ℝ)
    (hp : 0 < p) (hβ : 0 < β) (ha : 0 < a) (hlam : 0 < lam) (hn : 0 < n)
    (hν : ∀ j, 0 < ν j) (hl1 : ∀ j, 0 < lam1 j) (hr1 : ∀ j, 0 < 1 - δ + r1 j) :
    let S0 := ∑ j, ν j / √π * (lam0 j / lam) * (1 - δ + r0 j)
    let S1 := ∑ j, ν j / √π * (lam1 j / lam) * (1 - δ + r1 j)
    let correct := 1 - β * a ^ (-η) * ((1 - p) * S0 + p * Real.exp (-ω) * S1)
    let printed := 1 - (1 - p) * β * a ^ (-η) * S0 + p * β * a ^ (-η) * S1
    printed - correct = p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 ∧ correct < printed := by
  intro S0 S1 correct printed
  have hdiff : printed - correct = p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 := by
    simp only [printed, correct]
    ring
  refine ⟨hdiff, ?_⟩
  have hS1 : 0 < S1 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    refine Finset.sum_pos (fun j _ => ?_) hne
    have := hν j
    have := hl1 j
    have := hr1 j
    have : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hpos : 0 < p * β * a ^ (-η) * (1 + Real.exp (-ω)) * S1 := by
    have : 0 < a ^ (-η) := Real.rpow_pos_of_pos ha _
    have : 0 < Real.exp (-ω) := Real.exp_pos _
    positivity
  linarith

/-- **HM, (5.44)–(5.45)**, p. 282: with `m = βa^{−η}λ'/λ` and the return on capital
`R = e^{−ωd'}(1 − δ + r')` (5.44), the Euler equation (5.37i), in a finite-state form
`1 = ∑ₛ qₛ mₛRₛ`, says `E[mR] = 1`; a bond paying one unit in every state has the price
`E[m]`, so its gross return is `R^f = 1/E[m]` (5.45), and `E[m R^f] = 1`. -/
theorem eq_5_45 {n : ℕ} (q m R : Fin n → ℝ) (hm : ∑ s, q s * m s ≠ 0)
    (heul : 1 = ∑ s, q s * (m s * R s)) :
    ∑ s, q s * (m s * R s) = 1 ∧ ∑ s, q s * (m s * (1 / ∑ s', q s' * m s')) = 1 := by
  refine ⟨heul.symm, ?_⟩
  have e : ∑ s, q s * (m s * (1 / ∑ s', q s' * m s')) = (∑ s, q s * m s) / ∑ s', q s' * m s' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [e, div_self hm]

/-- HM, p. 284: in the deterministic version of the model (`d̃ = p`, `λ' = λ`) `E m = βa^{−η}`, so
the gross riskless rate is `a^η/β`; with `a = āe^{−ωp}` (5.39a) it equals `ā^ηe^{−ηωp}/β`, strictly
below `ā^η/β` when `η, ω, p > 0`. -/
theorem dis_riskless_deterministic {β η ω p ā : ℝ} (hβ : 0 < β) (hη : 0 < η) (hω : 0 < ω)
    (hp : 0 < p) (hā : 0 < ā) :
    1 / (β * (ā * Real.exp (-(ω * p))) ^ (-η)) = ā ^ η * Real.exp (-(η * ω * p)) / β ∧
      ā ^ η * Real.exp (-(η * ω * p)) / β < ā ^ η / β := by
  have he : (ā * Real.exp (-(ω * p))) ^ (-η) = ā ^ (-η) * Real.exp (η * ω * p) := by
    rw [Real.mul_rpow hā.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h1 : 0 < ā ^ η := Real.rpow_pos_of_pos hā _
  refine ⟨?_, ?_⟩
  · rw [he, Real.rpow_neg hā.le, Real.exp_neg]
    have : 0 < Real.exp (η * ω * p) := Real.exp_pos _
    field_simp
  · apply div_lt_div_of_pos_right _ hβ
    have : Real.exp (-(η * ω * p)) < 1 := by
      rw [← Real.exp_zero]
      have : 0 < η * ω * p := by positivity
      exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith

/-- HM, p. 284: at `ā = 1.0028`, `η = 2`, `β = 0.996` the annualised `(ā^η/β)⁴ − 1` lies in
`(3.91%, 3.92%)`: the quoted `3.91%` is the rate without disasters. -/
theorem dis_riskless_391 :
    (0.0391 : ℝ) < ((1.0028 : ℝ) ^ 2 / 0.996) ^ 4 - 1 ∧
      ((1.0028 : ℝ) ^ 2 / 0.996) ^ 4 - 1 < 0.0392 := by
  norm_num

/-- Correction to HM, p. 284: with `a = āe^{−ωp}` (5.39a), `p = 0.0043`, the deterministic
riskless rate `(a^η/β)⁴ − 1` (with `η = 2`) is below `3.69%` at `ω = 0.067` and lies in
`(2.0%, 2.2%)` at `ω = 0.5108`, already below the simulated `2.55%` of Table 5.7. -/
theorem dis_riskless_numbers :
    ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.067 * 0.0043)) / 0.996) ^ 4 - 1 < 0.0369 ∧
      (0.020 : ℝ) < ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 ∧
      ((1.0028 : ℝ) ^ 2 * Real.exp (-(2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 < 0.022 := by
  have hup : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 / (1 + x) := by
    intro x hx
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  have hlo : ∀ x : ℝ, 1 - x ≤ Real.exp (-x) := by
    intro x
    linarith [Real.add_one_le_exp (-x)]
  have hpos : ∀ x : ℝ, 0 < Real.exp (-x) := fun x => Real.exp_pos _
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → ((1.0028 : ℝ) ^ 2 * u / 0.996) ^ 4 ≤
      ((1.0028 : ℝ) ^ 2 * v / 0.996) ^ 4 := by
    intro u v hu huv
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left huv (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h := hmono _ _ (hpos _).le (hup (2 * 0.067 * 0.0043) (by norm_num))
    have : ((1.0028 : ℝ) ^ 2 * (1 / (1 + 2 * 0.067 * 0.0043)) / 0.996) ^ 4 - 1 < 0.0369 := by
      norm_num
    linarith
  · have h := hmono _ _ (by norm_num) (hlo (2 * 0.5108 * 0.0043))
    have : (0.020 : ℝ) < ((1.0028 : ℝ) ^ 2 * (1 - 2 * 0.5108 * 0.0043) / 0.996) ^ 4 - 1 := by
      norm_num
    linarith
  · have h := hmono _ _ (hpos _).le (hup (2 * 0.5108 * 0.0043) (by norm_num))
    have : ((1.0028 : ℝ) ^ 2 * (1 / (1 + 2 * 0.5108 * 0.0043)) / 0.996) ^ 4 - 1 < 0.022 := by
      norm_num
    linarith

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Generalized expected utility (Epstein–Zin) with disaster risk

HM, §5.7.3, pp. 285–291. The recursive utility (5.47)
`Ũ_t = [(1 − βa^{1−η})(C_t(1 − L_t)^θ)^{1−η} + β(E_tŨ_{t+1}^{1−γ})^{(1−η)/(1−γ)}]^{1/(1−η)}`.

Proved:
* (5.51): `χ := 1 − (1 − γ)/(1 − η) = (γ − η)/(1 − η)`; `χ = 0` iff `η = γ` (the time-additive
  case, p. 285); `χ = −3` at `(η, γ) = (2, 5)` (footnote 21) and `χ = 21` at `η = 0.8` (p. 304)
  (`eq_5_51`, `ez_chi_zero_iff`, `ez_chi_values`);
* (5.50): with `U = Ũ^{1−η}`, `Ũ'^{1−γ} = U'^{1−χ}` and (5.47) becomes
  `U = (1 − βa^{1−η})(C(1 − L)^θ)^{1−η} + β(E U'^{1−χ})^{1/(1−χ)}` (`ez_power_identity`,
  `eq_5_50`);
* (5.53): with `u = UA_{t−1}^{η−1}`, `v = E u'^{1−χ}` (5.52) and `A_t = a_tA_{t−1}`, the scaled
  recursion `u = (1 − βa^{1−η})c^{1−η}(1 − L)^{θ(1−η)} + βa_t^{1−η}v^{1/(1−χ)}` (`eq_5_53`);
* (5.49) ⇒ (5.54): the factor `[Ũ'^{1−γ}/EŨ'^{1−γ}]^{(η−γ)/(1−γ)}` equals
  `(U'/(EU'^{1−χ})^{1/(1−χ)})^{−χ}`, is invariant to the scaling, and is `1` when `η = γ`
  (`eq_5_54_factor`, `ez_factor_scale`, `ez_factor_additive`);
* (5.55): the stationary utility is `u = c^{1−η}(1 − L)^{θ(1−η)}` (`eq_5_55`);
* (5.48a): the derivative of the current bundle `C(L)(1 − L)^θ`, `C(L) = C₀ + WL`, is
  `(1 − L)^θ(W − θC/(1 − L))`, so the labour first-order condition is `W = θC/(1 − L)` as in the
  benchmark model (`eq_5_48a`);
* p. 289 and (5.60): the one-dimensional Gauss–Hermite weights `νⱼ` sum to `√π`, so the
  expectation weights are `νⱼ/√π`; the printed `νⱼ/π` sum to `1/√π ≠ 1` (`ez_weights_printed`).

Not formalised: the coefficient of relative risk aversion `γ − θ(1 − γ)` is quoted from Swanson
(2018) without derivation.
-/

namespace HM.WeightedResiduals

open Real

/-- The parameter `χ` of (5.51). -/
noncomputable def ezChi (η γ : ℝ) : ℝ := 1 - (1 - γ) / (1 - η)

/-- **HM, (5.51)**, p. 287: `χ = 1 − (1 − γ)/(1 − η) = (γ − η)/(1 − η)` for `η ≠ 1`. -/
theorem eq_5_51 {η γ : ℝ} (hη : η ≠ 1) : ezChi η γ = (γ - η) / (1 - η) := by
  have h : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [ezChi]
  field_simp
  ring

/-- HM, p. 285: (5.47) reduces to the time-additive utility function iff `η = γ`, i.e. iff
`χ = 0`, when the certainty equivalent `(E U'^{1−χ})^{1/(1−χ)}` is the expectation. -/
theorem ez_chi_zero_iff {η γ : ℝ} (hη : η ≠ 1) : ezChi η γ = 0 ↔ η = γ := by
  have h : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [eq_5_51 hη, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · linarith
    · exact absurd h1 h
  · intro h1
    left
    linarith

/-- HM, footnote 21 (p. 290) and p. 304: `χ = −3` at `η = 2`, `γ = 5`, and `χ = 21` at
`η = 0.8`, `γ = 5`. -/
theorem ez_chi_values : ezChi 2 5 = -3 ∧ ezChi 0.8 5 = 21 := by
  constructor <;> norm_num [ezChi]

/-- HM, (5.50), p. 287: for `Ũ' > 0`, `η, γ ≠ 1`: `Ũ'^{1−γ} = (Ũ'^{1−η})^{1−χ}` and
`(1 − η)/(1 − γ) = 1/(1 − χ)`. -/
theorem ez_power_identity {η γ x : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (hx : 0 < x) :
    x ^ (1 - γ) = (x ^ (1 - η)) ^ (1 - ezChi η γ) ∧
      (1 - η) / (1 - γ) = 1 / (1 - ezChi η γ) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1 - ezChi η γ = (1 - γ) / (1 - η) := by rw [ezChi]; ring
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_mul hx.le, hc]
    congr 1
    field_simp
  · rw [hc]
    field_simp

/-- **HM, (5.50)**, p. 287: if `Ũ = W^{1/(1−η)}` with
`W = X + β(∑ₛ qₛŨ'ₛ^{1−γ})^{(1−η)/(1−γ)} > 0` (the recursion (5.47) with a finite-state
expectation), then `U = Ũ^{1−η}` and `U'ₛ = Ũ'ₛ^{1−η}` satisfy
`U = X + β(∑ₛ qₛU'ₛ^{1−χ})^{1/(1−χ)}`. -/
theorem eq_5_50 {n : ℕ} {η γ β X : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (q Ut' : Fin n → ℝ)
    (hU' : ∀ s, 0 < Ut' s)
    (hW : 0 < X + β * (∑ s, q s * Ut' s ^ (1 - γ)) ^ ((1 - η) / (1 - γ))) :
    ((X + β * (∑ s, q s * Ut' s ^ (1 - γ)) ^ ((1 - η) / (1 - γ))) ^ (1 / (1 - η))) ^ (1 - η) =
      X + β * (∑ s, q s * (Ut' s ^ (1 - η)) ^ (1 - ezChi η γ)) ^ (1 / (1 - ezChi η γ)) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  rw [← Real.rpow_mul hW.le, one_div_mul_cancel h1, Real.rpow_one]
  have hs : ∀ s, (Ut' s ^ (1 - η)) ^ (1 - ezChi η γ) = Ut' s ^ (1 - γ) :=
    fun s => ((ez_power_identity hη hγ (hU' s)).1).symm
  rw [(ez_power_identity hη hγ one_pos).2]
  simp only [hs]

/-- **HM, (5.53)**, p. 287: with `C = cA_{t−1}`, `A_t = a_tA_{t−1}`, `U'ₛ = u'ₛA_t^{1−η}` and the
recursion (5.50), the scaled utility `u = UA_{t−1}^{η−1}` satisfies
`u = (1 − βa^{1−η})c^{1−η}(1 − L)^{θ(1−η)} + βa_t^{1−η}v^{1/(1−χ)}` with
`v = ∑ₛ qₛu'ₛ^{1−χ}` (5.52) (`κ := 1 − βa^{1−η}` and `ℓ := (1 − L)^{θ(1−η)}` are constants). -/
theorem eq_5_53 {n : ℕ} {η χ β κ ℓ c A at_ : ℝ} (hχ : χ ≠ 1) (hA : 0 < A) (hat : 0 < at_)
    (hc : 0 < c) (q u' : Fin n → ℝ) (hq : ∀ s, 0 ≤ q s) (hu' : ∀ s, 0 < u' s) :
    (κ * (c * A) ^ (1 - η) * ℓ +
        β * (∑ s, q s * (u' s * (at_ * A) ^ (1 - η)) ^ (1 - χ)) ^ (1 / (1 - χ))) *
        A ^ (η - 1) =
      κ * c ^ (1 - η) * ℓ + β * at_ ^ (1 - η) * (∑ s, q s * u' s ^ (1 - χ)) ^ (1 / (1 - χ)) := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  have hB : 0 < (at_ * A) ^ (1 - η) := Real.rpow_pos_of_pos (mul_pos hat hA) _
  have hsum : ∑ s, q s * (u' s * (at_ * A) ^ (1 - η)) ^ (1 - χ) =
      ((at_ * A) ^ (1 - η)) ^ (1 - χ) * ∑ s, q s * u' s ^ (1 - χ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.mul_rpow (hu' s).le hB.le]
    ring
  have hv : 0 ≤ ∑ s, q s * u' s ^ (1 - χ) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hq s) (Real.rpow_nonneg (hu' s).le _)
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hB.le _) hv, ← Real.rpow_mul hB.le,
    mul_one_div_cancel h1, Real.rpow_one]
  have hAA : A ^ (1 - η) * A ^ (η - 1) = 1 := by
    rw [← Real.rpow_add hA]
    simp
  have e1 : (c * A) ^ (1 - η) = c ^ (1 - η) * A ^ (1 - η) := Real.mul_rpow hc.le hA.le
  have e2 : (at_ * A) ^ (1 - η) = at_ ^ (1 - η) * A ^ (1 - η) := Real.mul_rpow hat.le hA.le
  rw [e1, e2]
  linear_combination (κ * c ^ (1 - η) * ℓ +
    β * at_ ^ (1 - η) * (∑ s, q s * u' s ^ (1 - χ)) ^ (1 / (1 - χ))) * hAA

/-- **HM, (5.49) ⇒ (5.54)**, p. 287: for `U' > 0` and `E > 0` (`E = E U'^{1−χ}`, `η, γ ≠ 1`),
`[U'^{1−χ}/E]^{(η−γ)/(1−γ)} = (U'/E^{1/(1−χ)})^{−χ}`, because `(1 − χ)(η − γ)/(1 − γ) = −χ`;
with `Ũ'^{1−γ} = U'^{1−χ}` this turns the bracket of (5.49) into the factor of (5.54). -/
theorem eq_5_54_factor {η γ x E : ℝ} (hη : η ≠ 1) (hγ : γ ≠ 1) (hx : 0 < x) (hE : 0 < E) :
    (x ^ (1 - ezChi η γ) / E) ^ ((η - γ) / (1 - γ)) =
      (x / E ^ (1 / (1 - ezChi η γ))) ^ (-ezChi η γ) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h2 : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  have hc : 1 - ezChi η γ = (1 - γ) / (1 - η) := by rw [ezChi]; ring
  have hc0 : 1 - ezChi η γ ≠ 0 := by rw [hc]; exact div_ne_zero h2 h1
  have hexp : -ezChi η γ = (1 - ezChi η γ) * ((η - γ) / (1 - γ)) := by
    rw [hc, ezChi]
    field_simp
    ring
  have hE' : 0 < E ^ (1 / (1 - ezChi η γ)) := Real.rpow_pos_of_pos hE _
  rw [hexp, Real.rpow_mul (div_pos hx hE').le, Real.div_rpow hx.le hE'.le,
    ← Real.rpow_mul hE.le, one_div_mul_cancel hc0, Real.rpow_one]

/-- HM, p. 287: the factor of (5.54) is invariant to the scaling `U' = u'B`,
`E U'^{1−χ} = B^{1−χ} v` (`B > 0`): `U'/(EU'^{1−χ})^{1/(1−χ)} = u'/v^{1/(1−χ)}`. -/
theorem ez_factor_scale {χ u B v : ℝ} (hχ : χ ≠ 1) (hB : 0 < B) (hv : 0 < v) :
    u * B / (B ^ (1 - χ) * v) ^ (1 / (1 - χ)) = u / v ^ (1 / (1 - χ)) := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [Real.mul_rpow (Real.rpow_nonneg hB.le _) hv.le, ← Real.rpow_mul hB.le,
    mul_one_div_cancel h1, Real.rpow_one]
  have : 0 < v ^ (1 / (1 - χ)) := Real.rpow_pos_of_pos hv _
  field_simp

/-- HM, p. 287: for `η = γ` the bracket of (5.49) drops out (its exponent is `0`) and the Euler
equation is that of the benchmark model. -/
theorem ez_factor_additive {γ y : ℝ} : y ^ ((γ - γ) / (1 - γ)) = 1 := by
  simp

/-- **HM, (5.55)**, p. 287: in the deterministic stationary solution `v = u^{1−χ}` (5.52), and
(5.53) `u = (1 − βa^{1−η})X + βa^{1−η}v^{1/(1−χ)}` with `βa^{1−η} ≠ 1` gives `u = X`, where
`X = c^{1−η}(1 − L)^{θ(1−η)}`. -/
theorem eq_5_55 {χ b X u : ℝ} (hχ : χ ≠ 1) (hb : b ≠ 1) (hu : 0 < u)
    (h : u = (1 - b) * X + b * (u ^ (1 - χ)) ^ (1 / (1 - χ))) : u = X := by
  have h1 : 1 - χ ≠ 0 := sub_ne_zero.mpr (Ne.symm hχ)
  rw [← Real.rpow_mul hu.le, mul_one_div_cancel h1, Real.rpow_one] at h
  have h2 : (1 - b) * (u - X) = 0 := by linarith
  have h3 : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have := (mul_eq_zero.mp h2).resolve_left h3
  linarith

/-- **HM, (5.48a)**, p. 286: with `C(L) = C₀ + WL` (the budget with given capital) the bundle
`C(L)(1 − L)^θ` has derivative `(1 − L)^θ(W − θC/(1 − L))` at `L < 1`; since (5.47) is strictly
increasing in the bundle, the labour first-order condition is `W = θC/(1 − L)`, as in the
benchmark model. -/
theorem eq_5_48a {C₀ W θ L : ℝ} (hL : L < 1) :
    HasDerivAt (fun l => (C₀ + W * l) * (1 - l) ^ θ)
      ((1 - L) ^ θ * (W - θ * (C₀ + W * L) / (1 - L))) L := by
  have h1L : 0 < 1 - L := by linarith
  have hC : HasDerivAt (fun l => C₀ + W * l) W L := by
    simpa using ((hasDerivAt_id L).const_mul W).const_add C₀
  have hP : HasDerivAt (fun l => (1 - l) ^ θ) (-1 * θ * (1 - L) ^ (θ - 1)) L := by
    have h := ((hasDerivAt_id L).const_sub 1).rpow_const (p := θ) (Or.inl h1L.ne')
    simpa using h
  convert hC.mul hP using 1
  rw [Real.rpow_sub h1L, Real.rpow_one]
  field_simp
  ring

/-- Correction to HM, p. 289 and (5.60): if the one-dimensional Gauss–Hermite weights satisfy
`∑ νⱼ = √π` (exactness for constants), the expectation weights `νⱼ/√π` sum to one, while the
printed weights `νⱼ/π` of (5.60) sum to `1/√π ≠ 1`. -/
theorem ez_weights_printed {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ j, ν j = √π) :
    ∑ j, ν j / √π = 1 ∧ ∑ j, ν j / π ≠ 1 := by
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨by rw [← Finset.sum_div, hν, div_self hs.ne'], ?_⟩
  rw [← Finset.sum_div, hν]
  intro h
  have hpi : π = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  have : √π = π := by
    rw [div_eq_one_iff_eq Real.pi_pos.ne'] at h
    exact h
  rw [this] at hpi
  have hpi1 : π = 1 := by
    have h' : π * 1 = π * π := by linarith
    exact (mul_left_cancel₀ Real.pi_pos.ne' h').symm
  linarith [Real.pi_gt_three]

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Jermann's adjustment costs of capital

HM, §5.7.4, pp. 291–294. The capital law (5.61) `K̃_{t+1} = (1 − δ)K_t + Φ(I_t/K_t)K_t` with
`Φ(x) = φ₁x^{1−κ}/(1 − κ) + φ₂` (5.62), `κ ≥ 0`, `κ ≠ 1`.

Proved:
* `Φ'(x) = φ₁x^{−κ}` (`adj_deriv`); (5.63): `Φ(x̄) = x̄` and `Φ'(x̄) = 1` iff
  `φ₁ = x̄^κ` and `φ₂ = κx̄/(κ − 1)` (`eq_5_63`);
* for `φ₁ > 0`, `Φ` is strictly increasing on `(0, ∞)` (`adj_strictMono`); its inverse is
  `Φ⁻¹(y) = ((y − φ₂)(1 − κ)/φ₁)^{1/(1−κ)}` (`adj_inv_left`, `adj_inv_right`) and is
  differentiable with derivative `1/Φ'(Φ⁻¹(y))` (`adj_inv_deriv`);
* (5.64): `I = Φ⁻¹(K̃'/K − 1 + δ)K` has `∂I/∂K̃' = 1/Φ'(I/K) =: q` (`eq_5_64`);
* (5.66): the scaled capital law (`eq_5_66`);
* (5.67): the return on investment
  `e^{−ωd'}[r' − i'/k' + q'(1 − δ + Φ(i'/k'))]/q` equals `e^{−ωd'}(αy' − i' + q'a'k̃'')/(qk')`
  (`eq_5_67`);
* p. 291 and p. 293: with (5.63) and `x̄ = ā − 1 + δ`, the deterministic stationary solution is
  unchanged: `i/k = x̄`, `q = 1`, and (5.65) reduces to the steady-state Euler equation of
  §5.7.2 (`adj_steady_state`).

The book's "`y := (K̃_{t+1} − 1 + δ)/K_t`" (p. 292) should read `K̃_{t+1}/K_t − 1 + δ`, as in the
next display.
-/

namespace HM.WeightedResiduals

open Real

/-- Jermann's function (5.62), `Φ(x) = φ₁x^{1−κ}/(1 − κ) + φ₂`. -/
noncomputable def adjPhi (φ₁ φ₂ κ x : ℝ) : ℝ := φ₁ / (1 - κ) * x ^ (1 - κ) + φ₂

/-- The inverse `Φ⁻¹(y) = ((y − φ₂)(1 − κ)/φ₁)^{1/(1−κ)}`. -/
noncomputable def adjPhiInv (φ₁ φ₂ κ y : ℝ) : ℝ := ((y - φ₂) * (1 - κ) / φ₁) ^ (1 / (1 - κ))

/-- HM, (5.62), p. 291: for `x > 0`, `Φ'(x) = φ₁x^{−κ}`. -/
theorem adj_deriv {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hx : 0 < x) :
    HasDerivAt (adjPhi φ₁ φ₂ κ) (φ₁ * x ^ (-κ)) x := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - κ) (Or.inl hx.ne')).const_mul
    (φ₁ / (1 - κ))).add_const φ₂
  have hf : adjPhi φ₁ φ₂ κ = fun y => φ₁ / (1 - κ) * y ^ (1 - κ) + φ₂ := rfl
  rw [hf]
  convert h using 1
  rw [show 1 - κ - 1 = -κ by ring]
  field_simp

/-- **HM, (5.63)**, p. 291: for `x̄ > 0` and `κ ≠ 1`, `Φ(x̄) = x̄` and `Φ'(x̄) = 1` iff
`φ₁ = x̄^κ` and `φ₂ = κx̄/(κ − 1)`. -/
theorem eq_5_63 {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hx : 0 < x) :
    (adjPhi φ₁ φ₂ κ x = x ∧ φ₁ * x ^ (-κ) = 1) ↔ (φ₁ = x ^ κ ∧ φ₂ = κ / (κ - 1) * x) := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have h2 : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ
  have hxk : 0 < x ^ κ := Real.rpow_pos_of_pos hx _
  have hsplit : x ^ (1 - κ) = x / x ^ κ := by rw [Real.rpow_sub hx, Real.rpow_one]
  have hneg : x ^ (-κ) = 1 / x ^ κ := by rw [Real.rpow_neg hx.le, one_div]
  rw [adjPhi, hsplit, hneg]
  constructor
  · rintro ⟨hΦ, hd⟩
    have hφ : φ₁ = x ^ κ := by field_simp at hd; linarith
    refine ⟨hφ, ?_⟩
    rw [hφ] at hΦ
    field_simp at hΦ ⊢
    linarith
  · rintro ⟨hφ, hφ₂⟩
    rw [hφ, hφ₂]
    refine ⟨?_, by field_simp⟩
    field_simp
    ring

/-- HM, p. 291: for `φ₁ > 0` and `κ ≠ 1`, `Φ` is strictly increasing on `(0, ∞)`. -/
theorem adj_strictMono {φ₁ φ₂ κ : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁) :
    StrictMonoOn (adjPhi φ₁ φ₂ κ) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (adj_deriv (φ₂ := φ₂) hκ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(adj_deriv (φ₂ := φ₂) hκ hx).deriv]
    exact mul_pos hφ (Real.rpow_pos_of_pos hx _)

/-- HM, p. 292: `Φ⁻¹(Φ(x)) = x` for `x > 0` (`φ₁ ≠ 0`, `κ ≠ 1`). -/
theorem adj_inv_left {φ₁ φ₂ κ x : ℝ} (hκ : κ ≠ 1) (hφ : φ₁ ≠ 0) (hx : 0 < x) :
    adjPhiInv φ₁ φ₂ κ (adjPhi φ₁ φ₂ κ x) = x := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  have hb : (adjPhi φ₁ φ₂ κ x - φ₂) * (1 - κ) / φ₁ = x ^ (1 - κ) := by
    rw [adjPhi]
    field_simp
    ring
  rw [adjPhiInv, hb, ← Real.rpow_mul hx.le, mul_one_div_cancel h1, Real.rpow_one]

/-- HM, p. 292: `Φ(Φ⁻¹(y)) = y` whenever `(y − φ₂)(1 − κ)/φ₁ > 0` (`y` in the range of `Φ`). -/
theorem adj_inv_right {φ₁ φ₂ κ y : ℝ} (hκ : κ ≠ 1) (hφ : φ₁ ≠ 0)
    (hy : 0 < (y - φ₂) * (1 - κ) / φ₁) : adjPhi φ₁ φ₂ κ (adjPhiInv φ₁ φ₂ κ y) = y := by
  have h1 : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
  rw [adjPhi, adjPhiInv, ← Real.rpow_mul hy.le, one_div_mul_cancel h1, Real.rpow_one]
  field_simp
  ring

/-- HM, p. 292 (Lang's inverse function theorem): `Φ⁻¹` is differentiable at every `y` with
`(y − φ₂)(1 − κ)/φ₁ > 0`, with derivative `1/Φ'(Φ⁻¹(y))`. -/
theorem adj_inv_deriv {φ₁ φ₂ κ y : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁)
    (hy : 0 < (y - φ₂) * (1 - κ) / φ₁) :
    HasDerivAt (adjPhiInv φ₁ φ₂ κ) (1 / (φ₁ * adjPhiInv φ₁ φ₂ κ y ^ (-κ))) y := by
  have hbase : Continuous fun z => (z - φ₂) * (1 - κ) / φ₁ := by fun_prop
  have hcont : ContinuousAt (adjPhiInv φ₁ φ₂ κ) y :=
    (hbase.continuousAt).rpow_const (Or.inl hy.ne')
  have hg : 0 < adjPhiInv φ₁ φ₂ κ y := Real.rpow_pos_of_pos hy _
  have hd := adj_deriv (φ₁ := φ₁) (φ₂ := φ₂) hκ hg
  have hne : φ₁ * adjPhiInv φ₁ φ₂ κ y ^ (-κ) ≠ 0 :=
    (mul_pos hφ (Real.rpow_pos_of_pos hg _)).ne'
  have hev : ∀ᶠ z in nhds y, adjPhi φ₁ φ₂ κ (adjPhiInv φ₁ φ₂ κ z) = z := by
    have hopen : ∀ᶠ z in nhds y, 0 < (z - φ₂) * (1 - κ) / φ₁ :=
      hbase.continuousAt.eventually (lt_mem_nhds hy)
    filter_upwards [hopen] with z hz
    exact adj_inv_right hκ hφ.ne' hz
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hcont hd hne hev

/-- **HM, (5.64)**, p. 292: investment `I(K̃') = Φ⁻¹(K̃'/K − 1 + δ)K` has derivative
`∂I/∂K̃' = 1/Φ'(I/K) =: q`. -/
theorem eq_5_64 {φ₁ φ₂ κ δ K Kt : ℝ} (hκ : κ ≠ 1) (hφ : 0 < φ₁) (hK : 0 < K)
    (hy : 0 < (Kt / K - 1 + δ - φ₂) * (1 - κ) / φ₁) :
    HasDerivAt (fun Kt' => adjPhiInv φ₁ φ₂ κ (Kt' / K - 1 + δ) * K)
      (1 / (φ₁ * (adjPhiInv φ₁ φ₂ κ (Kt / K - 1 + δ) * K / K) ^ (-κ))) Kt := by
  have hin : HasDerivAt (fun Kt' => Kt' / K - 1 + δ) (1 / K) Kt := by
    have h := (((hasDerivAt_id Kt).div_const K).sub_const 1).add_const δ
    simpa [one_div] using h
  have h := ((adj_inv_deriv hκ hφ hy).comp Kt hin).mul_const K
  rw [mul_div_cancel_right₀ _ hK.ne']
  convert h using 1
  · rfl
  · field_simp

/-- **HM, (5.66)**, p. 292: dividing (5.61) by `A_{t−1}`, with `K = kA_{t−1}`, `I = iA_{t−1}`,
`K̃' = k̃'A_t` and `A_t = a_tA_{t−1}`, gives `a_tk̃' = (1 − δ)k + Φ(i/k)k`. -/
theorem eq_5_66 {φ₁ φ₂ κ δ k i kt' A at_ : ℝ} (hA : 0 < A) :
    kt' * (at_ * A) = (1 - δ) * (k * A) + adjPhi φ₁ φ₂ κ (i * A / (k * A)) * (k * A) ↔
      at_ * kt' = (1 - δ) * k + adjPhi φ₁ φ₂ κ (i / k) * k := by
  rw [mul_div_mul_right _ _ hA.ne']
  constructor
  · intro h
    have : (at_ * kt') * A = ((1 - δ) * k + adjPhi φ₁ φ₂ κ (i / k) * k) * A := by linarith
    exact mul_right_cancel₀ hA.ne' this
  · intro h
    linear_combination A * h

/-- **HM, (5.67)**, p. 293: with `r' = αy'/k'` (5.37f) and the scaled capital law (5.66)
`a'k̃'' = (1 − δ)k' + Φ(i'/k')k'`, the return on one unit of investment
`e^{−ωd'}[r' − i'/k' + q'(1 − δ + Φ(i'/k'))]/q` equals `e^{−ωd'}(αy' − i' + q'a'k̃'')/(qk')`. -/
theorem eq_5_67 {ω d α δ y' i' k' q q' a' kt'' Φ' : ℝ} (hk : k' ≠ 0) (hq : q ≠ 0)
    (hcap : a' * kt'' = (1 - δ) * k' + Φ' * k') :
    Real.exp (-(ω * d)) * (α * y' / k' - i' / k' + q' * (1 - δ + Φ')) / q =
      Real.exp (-(ω * d)) * (α * y' - i' + q' * a' * kt'') / (q * k') := by
  rw [mul_assoc q' a', hcap]
  field_simp

/-- HM, pp. 291 and 293: with the parameters (5.63) at `x̄ = ā − 1 + δ > 0` (`φ₁ = x̄^κ`), the
stationary capital law `ak̃ = (1 − δ)k + Φ(i/k)k` with `k̃ = e^{ωp}k`, `a = āe^{−ωp}` and
`k, i > 0` forces `i/k = x̄` and `q = 1/Φ'(i/k) = 1`; the steady-state version of (5.65),
`1 = βa^{−η}e^{−ωp}(r − i/k + q(1 − δ + Φ(i/k)))`, is then
`1 = βa^{−η}e^{−ωp}(1 − δ + r)`, the Euler equation of §5.7.2. -/
theorem adj_steady_state {φ₂ κ δ ā ω p k i β η a r : ℝ} (hκ : κ ≠ 1) (hx : 0 < ā - 1 + δ)
    (hφ₂ : φ₂ = κ / (κ - 1) * (ā - 1 + δ)) (hk : 0 < k) (hi : 0 < i)
    (ha : a = ā * Real.exp (-(ω * p)))
    (hcap : a * (Real.exp (ω * p) * k) =
      (1 - δ) * k + adjPhi ((ā - 1 + δ) ^ κ) φ₂ κ (i / k) * k) :
    i / k = ā - 1 + δ ∧ 1 / ((ā - 1 + δ) ^ κ * (i / k) ^ (-κ)) = 1 ∧
      β * a ^ (-η) * Real.exp (-(ω * p)) * (r - i / k + 1 * (1 - δ +
        adjPhi ((ā - 1 + δ) ^ κ) φ₂ κ (i / k))) =
        β * a ^ (-η) * Real.exp (-(ω * p)) * (1 - δ + r) := by
  set x := ā - 1 + δ
  have h63 := (eq_5_63 (φ₁ := x ^ κ) (φ₂ := φ₂) hκ hx).mpr ⟨rfl, hφ₂⟩
  have hΦ : adjPhi (x ^ κ) φ₂ κ (i / k) = x := by
    have hak : a * (Real.exp (ω * p) * k) = ā * k := by
      rw [ha, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
    have : adjPhi (x ^ κ) φ₂ κ (i / k) * k = x * k := by simp only [x]; linarith
    exact mul_right_cancel₀ hk.ne' this
  have hik : i / k = x :=
    (adj_strictMono (φ₂ := φ₂) hκ (Real.rpow_pos_of_pos hx κ)).injOn (div_pos hi hk) hx
      (hΦ.trans h63.1.symm)
  refine ⟨hik, ?_, ?_⟩
  · rw [hik, h63.2, div_one]
  · rw [hΦ, hik]
    ring

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Variable disaster size, conditional and time-varying disaster probability

HM, §5.7.5–§5.7.6, pp. 294–304.

Proved:
* footnote 23 and (5.69): a stationary Gaussian AR(1) `ω̂_t = ρω̂_{t−1} + ε_t`, `|ρ| < 1`, has
  variance `σ²/(1 − ρ²)`, and for `ω̂ ∼ N(0, σ²/(1 − ρ²))`,
  `E(ω_t) = ω̄E e^{ω̂} = ω̄e^{σ²/(2(1−ρ²))}` (`dx_ar1_variance`, `dx_lognormal_mean`, `eq_5_69`);
  the same formula gives `E p_t = p̄e^{σ_p²/(2(1−ρ_p²))}` (p. 300);
* p. 302: Table 5.12 sets `σ_ω = 0.025` against `0.67` in Table 5.10, so the expected disaster
  size is below `0.1251` (Table 5.12) but above `0.153` (Table 5.11 rows five–six with
  `ω̄ = 0.125`): the text's claim that they are the same is false (`dx_expected_size`);
* (5.75): the two-state chain has stationary disaster probability `p₀/(1 − p₁ + p₀)`; it is iid
  (the model (5.36)) iff `p₁ = p₀`; the "constant probability" case `p₁ = 0` of p. 297 and
  Tables 5.11–5.13 violates the stated `p₁ > p₀` and is not iid (`eq_5_75_stationary`,
  `eq_5_75_iid_iff`, `eq_5_75_p1_zero`);
* (5.77): the transition probabilities lie in `[0, 1]` and each row sums to one (`eq_5_77`);
* p. 301: the printed `E_t m_{t+1}` weights the two disaster branches by `1 − p_t` and
  `max{p₁, p_t}`; these sum to more than one when `p₁ > p_t` (`dx_weights_printed`); the
  consistent weights are `1 − p_t, p_t` after a normal period and `1 − max{p₁, p_t}`,
  `max{p₁, p_t}` after a disaster;
* p. 301: the triple Gauss–Hermite weights `νⱼ₁νⱼ₂νⱼ₃/π^{3/2}` sum to one (`dx_triple_weights`);
* p. 302: the degree-5 rule (14.38) in the `n = 3` shock dimensions has `2n² + 1 = 19` nodes,
  not `(n_s − 1)² + 1 = 10`; the rule (14.40) used for Table 5.13 has `2n + 2ⁿ = 14`
  (`dx_monomial_count`).
-/

namespace HM.WeightedResiduals

open Real MeasureTheory

/-- HM, footnote 23, p. 295: the variance `v` of a stationary AR(1) `ω̂_t = ρω̂_{t−1} + ε_t` with
innovation variance `σ²` and `|ρ| < 1` solves `v = ρ²v + σ²`, i.e. `v = σ²/(1 − ρ²)`. -/
theorem dx_ar1_variance {ρ σ v : ℝ} (hρ : |ρ| < 1) :
    v = ρ ^ 2 * v + σ ^ 2 ↔ v = σ ^ 2 / (1 - ρ ^ 2) := by
  have h : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  rw [eq_div_iff h.ne']
  constructor <;> intro h' <;> linarith

/-- HM, footnote 23, p. 295: if `ln X ∼ N(0, v)` then `E X = e^{v/2}` (Mathlib's Gaussian moment
generating function). -/
theorem dx_lognormal_mean (v : NNReal) :
    ∫ x, Real.exp x ∂(ProbabilityTheory.gaussianReal 0 v) = Real.exp ((v : ℝ) / 2) := by
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := v)) 1
  simp only [ProbabilityTheory.mgf, id, one_mul, zero_add, one_pow, mul_one] at h
  exact h

/-- **HM, (5.69)**, p. 295: with `ω_t = ω̄e^{ω̂_t}` and the stationary `ω̂_t ∼ N(0, σ²/(1 − ρ²))`,
the expected disaster size is `E(ω_t) = ω̄e^{0.5σ²/(1−ρ²)}`. -/
theorem eq_5_69 (ωbar : ℝ) {ρ σ : ℝ} (hρ : |ρ| < 1) :
    ∫ x, ωbar * Real.exp x
        ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (1 - ρ ^ 2)))) =
      ωbar * Real.exp (0.5 * σ ^ 2 / (1 - ρ ^ 2)) := by
  have h : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  rw [integral_const_mul, dx_lognormal_mean, Real.coe_toNNReal _ (by positivity)]
  congr 2
  ring

/-- Correction to HM, p. 302: with `ω̄ = 0.125` the expected disaster size `ω̄e^{0.5σ_ω²}`
(`ρ_ω = 0`) is below `0.1251` for Table 5.12's `σ_ω = 0.025`, but above `0.153` for the
`σ_ω = 0.67` of Table 5.10 used in rows five–six of Table 5.11. -/
theorem dx_expected_size :
    0.125 * Real.exp (0.5 * 0.025 ^ 2) < (0.1251 : ℝ) ∧
      (0.153 : ℝ) < 0.125 * Real.exp (0.5 * 0.67 ^ 2) := by
  constructor
  · have hx : (0.5 : ℝ) * 0.025 ^ 2 < 1 := by norm_num
    have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 0.5 * 0.025 ^ 2) hx
    have : (0.125 : ℝ) * (1 / (1 - 0.5 * 0.025 ^ 2)) < 0.1251 := by norm_num
    nlinarith
  · have h := Real.add_one_le_exp (0.5 * 0.67 ^ 2 : ℝ)
    nlinarith

/-- **HM, (5.75)**, p. 296: the two-state chain with `Prob(d' = 1 | d = 0) = p₀`,
`Prob(d' = 1 | d = 1) = p₁` has the stationary disaster probability `π₁ = p₀/(1 − p₁ + p₀)`:
`π₁ = (1 − π₁)p₀ + π₁p₁`. -/
theorem eq_5_75_stationary {p₀ p₁ : ℝ} (h : 1 - p₁ + p₀ ≠ 0) :
    p₀ / (1 - p₁ + p₀) = (1 - p₀ / (1 - p₁ + p₀)) * p₀ + p₀ / (1 - p₁ + p₀) * p₁ := by
  field_simp
  ring

/-- HM, (5.36) and (5.75), pp. 277 and 296: the chain (5.75) is the iid model (5.36) — both rows
of the transition matrix equal — iff `p₁ = p₀`. -/
theorem eq_5_75_iid_iff {p₀ p₁ : ℝ} : (p₀ = p₁ ∧ 1 - p₀ = 1 - p₁) ↔ p₁ = p₀ := by
  constructor
  · rintro ⟨h, -⟩
    exact h.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Correction to HM, p. 297: the "constant probability" case `p₁ = 0` (Tables 5.11–5.13, with
`p₀ = 0.0043`) violates the requirement `p₁ > p₀` of (5.75), and it is not the iid model (5.36)
(which needs `p₁ = p₀`): every disaster ends after one period. -/
theorem eq_5_75_p1_zero : ¬ ((0 : ℝ) > 0.0043) ∧ (0 : ℝ) ≠ 0.0043 := by
  norm_num

/-- **HM, (5.77)**, p. 300: for `p_t ≥ 0` and `p₁ ∈ [0, 1]` the transition probabilities
`min{p_t, 1}` and `max{p₁, min{p_t, 1}}` lie in `[0, 1]`, and so do their complements. -/
theorem eq_5_77 {pt p₁ : ℝ} (hpt : 0 ≤ pt) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    (0 ≤ min pt 1 ∧ min pt 1 ≤ 1) ∧ (0 ≤ max p₁ (min pt 1) ∧ max p₁ (min pt 1) ≤ 1) ∧
      (0 ≤ 1 - min pt 1 ∧ 0 ≤ 1 - max p₁ (min pt 1)) := by
  have h1 : 0 ≤ min pt 1 := le_min hpt zero_le_one
  have h2 : min pt 1 ≤ 1 := min_le_right _ _
  have h3 : max p₁ (min pt 1) ≤ 1 := max_le hp₁1 h2
  exact ⟨⟨h1, h2⟩, ⟨le_max_of_le_left hp₁0, h3⟩, ⟨by linarith, by linarith⟩⟩

/-- Correction to HM, p. 301: the printed `E_t m_{t+1}` weights the no-disaster branch by
`1 − p_t` and the disaster branch by `max{p₁, p_t}`; when `p₁ > p_t` these sum to more than one
(e.g. `p₁ = 0.4`, `p_t = 0.0043`, Table 5.13), so the formula is not an expectation. The
consistent weights after a disaster are `1 − max{p₁, p_t}` and `max{p₁, p_t}`. -/
theorem dx_weights_printed {pt p₁ : ℝ} (h : pt < p₁) :
    1 < (1 - pt) + max p₁ pt ∧ (1 - max p₁ pt) + max p₁ pt = 1 ∧
      (1 - (0.0043 : ℝ)) + max 0.4 0.0043 = 1.3957 := by
  refine ⟨?_, by ring, by norm_num⟩
  rw [max_eq_left h.le]
  linarith

/-- HM, p. 301: if the one-dimensional Gauss–Hermite weights satisfy `∑ νⱼ = √π`, the product
weights `νⱼ₁νⱼ₂νⱼ₃/π^{3/2}` of the triple sum sum to one. -/
theorem dx_triple_weights {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ j, ν j = √π) :
    ∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃ / (√π) ^ 3 = 1 := by
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have e : ∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃ / (√π) ^ 3 =
      (∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃) / (√π) ^ 3 := by
    simp only [Finset.sum_div]
  rw [e]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hν]
  field_simp

/-- Correction to HM, p. 302: for the `n = 3` shocks `(z, ω̂, p̂)` of the full model, the
degree-5 rule (14.38) has `2n² + 1 = 19` nodes (`eq_14_38_card`), not `(n_s − 1)² + 1 = 10`;
the rule (14.40) named for Table 5.13 has `2n + 2ⁿ = 14`. -/
theorem dx_monomial_count (s : ℝ) :
    1 + 2 * (3 : ℝ) + HM.DifferentiationIntegration.msPairSum (n := 3) s (fun _ => 1) = 19 ∧
      ((4 - 1) ^ 2 + 1 : ℕ) = 10 ∧ (19 : ℕ) ≠ 10 ∧ 2 * 3 + 2 ^ 3 = 14 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have h := HM.DifferentiationIntegration.eq_14_38_card (n := 3) (by norm_num) s
  norm_num at h ⊢
  linarith

end HM.WeightedResiduals

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems 5.1–5.4

HM, pp. 305–310: the analytic parts of the end-of-chapter Problems.

* **Problem 5.1** (finite elements for the benchmark model): the per-node recursion is
  (5.1b)–(5.1g) with `Z = e^z` (`problem_5_1_recursion`), and the residual `RE_ij` vanishes iff
  the Markov-chain Euler equation holds with `r' = αy'/k'` (`problem_5_1_residual_iff`). The
  rest (spline, solver) is computational.
* **Problem 5.2** (search with disutility of work): part 1, the envelope recursion
  `ψ = w − b − ν₀C^ηN^{ν₁} + (1 − ω − κ_w)E[M'ψ']` (the printed version again carries an extra
  `β`) (`problem_5_2_1`); part 2, the wage `w = ϕ(Z + cV/U) + (1 − ϕ)(b + ν₀C^ηN^{ν₁})`
  (`problem_5_2_2`), while the printed objective `ζ^{1−ϕ}ψ^{1−ϕ}` is maximised by the equal split
  for every `ϕ` (`problem_5_2_2_printed`); part 3, with `b̃ = b + ν₀C^ηN^{ν₁}` fixed the
  stationary `ζ̃` and `C` are those of the baseline model, and `b = b̃ − 1/3`
  (`problem_5_2_3`). Parts 4–8 are computational.
* **Problem 5.3** (oil price shocks): parts 1 and 4, the utilisation first-order condition
  `α(a_tL/k)^{1−α} = u^{γ−α} + pu^{ζ−α}` (`problem_5_3_foc`); for `γ, ζ > α` (Finn's values) it
  has exactly one root `u > 0` (`problem_5_3_unique`, `problem_5_3_finn`), and the root falls
  when the oil price rises (`problem_5_3_price`), which is the claim the Problem asks to verify.
  Parts 2 (the scaled system), 3, 5 and 6 are computational or routine.
* **Problem 5.4** (sticky wages and habits): part 2, `M' = βΛ'/Λ` prices shares
  (`problem_5_4_2`); part 3, `λ = (c − c^h)^{−η}(B + (1 − L − F^h)^ν)^{1−η}` is the marginal
  utility of consumption (`problem_5_4_3_lambda`), the scaled wage is
  `w_t = (a w_{t−1}/a_{t−1})^μ (w^f_t)^{1−μ}` — the printed version lacks `w_{t−1}`
  (`problem_5_4_3_wage`, `problem_5_4_3_wage_printed`) — and with `q' = 1/Φ'(x')` the bracket of
  the Euler equation is the return term of (5.65) (`problem_5_4_3_bracket`); part 4, the
  stationary habits `c^h = χ_Cc`, `F^h = χ_L(1 − L)` (`problem_5_4_4`), and the calibration
  condition is `Φ(a − 1 + δ) = a − 1 + δ`, not the printed `Φ(a − 1 − δ)`
  (`problem_5_4_phi_printed`); part 6 is `eq_5_45` and `eq_5_67` with `d = 0`. Parts 1, 5 and 7
  are derivations or computations not formalised further.
-/

namespace HM.WeightedResiduals

open Real

/-- **Problem 5.1**, p. 305: the per-node recursion `y = e^zk^αL^{1−α}`, `w = (1 − α)y/L`,
`c = (1 − L)w/θ`, `λ = c^{−η}(1 − L)^{θ(1−η)}`, `k' = (y + (1 − δ)k − c)/a` is the reduction
(5.1a)–(5.1g) with `Z = e^z`. -/
theorem problem_5_1_recursion {α δ η θ a k z L : ℝ} (hL1 : L < 1) (hθ : 0 < θ) (ha : a ≠ 0) :
    let y := Real.exp z * k ^ α * L ^ (1 - α)
    let w := (1 - α) * y / L
    let c := (1 - L) * w / θ
    0 = c ^ (-η) * (1 - L) ^ (θ * (1 - η)) - c ^ (-η) * (1 - L) ^ (θ * (1 - η)) ∧
      0 = θ * c - w * (1 - L) ∧ 0 = y - Real.exp z * k ^ α * L ^ (1 - α) ∧
      0 = w - (1 - α) * y / L ∧ 0 = α * y / k - α * y / k ∧ 0 = y - c - (y - c) ∧
      0 = a * ((y + (1 - δ) * k - c) / a) - (1 - δ) * k - (y - c) := by
  intro y w c
  have h := (eq_5_1_reduction (α := α) (δ := δ) (η := η) (k := k) (Z := Real.exp z) (y := y)
    (w := w) (r := α * y / k) (c := c) (i := y - c) (k' := (y + (1 - δ) * k - c) / a)
    (lam := c ^ (-η) * (1 - L) ^ (θ * (1 - η))) hL1 hθ ha).mpr
    ⟨rfl, rfl, rfl, by simp only [c]; ring, rfl, by ring, rfl⟩
  exact h

/-- **Problem 5.1**, p. 305: the residual
`RE_ij = 1 − βa^{−η}∑ₗ p_jl (λ_ij,l/λ_ij)(1 − δ + αy_ij,l/k'_ij)` vanishes iff the Euler equation
(5.1h) holds with the Markov-chain expectation and `r' = αy'/k'`. -/
theorem problem_5_1_residual_iff {m : ℕ} {β a η lam δ α k' : ℝ} (hlam : lam ≠ 0)
    (p lam' y' : Fin m → ℝ) :
    1 - β * a ^ (-η) * ∑ l, p l * (lam' l / lam) * (1 - δ + α * y' l / k') = 0 ↔
      lam = β * a ^ (-η) * ∑ l, p l * (lam' l * (1 - δ + α * y' l / k')) := by
  set S := ∑ l, p l * (lam' l * (1 - δ + α * y' l / k'))
  have e : ∑ l, p l * (lam' l / lam) * (1 - δ + α * y' l / k') = S / lam := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
  have e2 : 1 - β * a ^ (-η) * (S / lam) = (lam - β * a ^ (-η) * S) / lam := by
    field_simp
  rw [e, e2, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hlam
  · intro h
    exact Or.inl h

/-- **Problem 5.2.1**, p. 306: with `u(C, N) = (C^{1−η} − 1)/(1 − η) − ν₀N^{1+ν₁}/(1 + ν₁)`, the
envelope condition `J_N = C^{−η}(w − b) − ν₀N^{ν₁} + β(1 − ω − κ_w)∑ₛ pₛJ'_N(s)` gives, for
`ψ = J_N/C^{−η}` and `Mₛ = βC'ₛ^{−η}/C^{−η}`,
`ψ = w − b − ν₀C^ηN^{ν₁} + (1 − ω − κ_w)∑ₛ pₛMₛψ'ₛ` (no extra `β`, as for (5.30)). -/
theorem problem_5_2_1 {n : ℕ} {β C η w b ν₀ N ν₁ ω κ JN : ℝ} (p Cn JN' : Fin n → ℝ)
    (hC : 0 < C) (hCn : ∀ s, 0 < Cn s)
    (henv : JN = C ^ (-η) * (w - b) - ν₀ * N ^ ν₁ + β * (1 - ω - κ) * ∑ s, p s * JN' s) :
    JN / C ^ (-η) = w - b - ν₀ * C ^ η * N ^ ν₁ +
      (1 - ω - κ) * ∑ s, p s * (β * Cn s ^ (-η) / C ^ (-η)) * (JN' s / Cn s ^ (-η)) := by
  have hCe : 0 < C ^ (-η) := Real.rpow_pos_of_pos hC _
  have hinv : C ^ η * C ^ (-η) = 1 := by
    rw [← Real.rpow_add hC]
    simp
  have e : ∀ s, p s * (β * Cn s ^ (-η) / C ^ (-η)) * (JN' s / Cn s ^ (-η)) =
      β / C ^ (-η) * (p s * JN' s) := by
    intro s
    have := Real.rpow_pos_of_pos (hCn s) (-η)
    field_simp
  simp only [e, ← Finset.mul_sum]
  rw [henv]
  field_simp
  linear_combination (ν₀ * N ^ ν₁) * hinv

/-- **Problem 5.2.2**, p. 306: with `ψ^ϕ` in the Nash product the sharing rule
`ϕζ = (1 − ϕ)ψ` (now and next period), `c = κ_fζ̃` and `κ_wU = κ_fV` give
`w = ϕ(Z + cV/U) + (1 − ϕ)(b + ν₀C^ηN^{ν₁})`, i.e. (5.31g) with `b` replaced by the period value
of unemployment `b̃ = b + ν₀C^ηN^{ν₁}`. -/
theorem problem_5_2_2 {ϕ Z w ω ζt b d κw κf c U V X : ℝ} (hϕ1 : ϕ < 1) (hU : U ≠ 0)
    (hshare : ϕ * (Z - w + (1 - ω) * ζt) = (1 - ϕ) * (w - b - d + (1 - ω - κw) * X))
    (hX : X = ϕ / (1 - ϕ) * ζt) (hc : c = κf * ζt) (hmatch : κw * U = κf * V) :
    w = ϕ * (Z + c * V / U) + (1 - ϕ) * (b + d) := by
  have h := eq_5_31g (b := b + d) hϕ1 hU (by rw [hshare]; ring) hX hc hmatch
  rw [h]
  ring

/-- Correction to **Problem 5.2.2**, p. 306: the printed objective `ζ^{1−ϕ}ψ^{1−ϕ}` is
`(ζψ)^{1−ϕ}`; with `ζ = A − w`, `ψ = w − B` it is maximised at the equal split
`w = (A + B)/2` for every `ϕ < 1`, so it cannot give a wage that depends on `ϕ`. -/
theorem problem_5_2_2_printed {ϕ A B : ℝ} (hϕ : ϕ < 1) :
    IsMaxOn (fun w => (A - w) ^ (1 - ϕ) * (w - B) ^ (1 - ϕ)) {w | B ≤ w ∧ w ≤ A}
      ((A + B) / 2) := by
  intro w hw
  obtain ⟨h1, h2⟩ := hw
  change (A - w) ^ (1 - ϕ) * (w - B) ^ (1 - ϕ) ≤
    (A - (A + B) / 2) ^ (1 - ϕ) * ((A + B) / 2 - B) ^ (1 - ϕ)
  rw [← Real.mul_rpow (by linarith) (by linarith), ← Real.mul_rpow (by linarith) (by linarith)]
  exact Real.rpow_le_rpow (by nlinarith) (by nlinarith [sq_nonneg (w - (A + B) / 2)])
    (by linarith)

/-- **Problem 5.2.3**, pp. 306–307: in the stationary equilibrium the model with disutility of
work differs from the baseline only through `b̃ = b + ν₀C^ηN^{ν₁}`: (5.32f) holds with `b̃` and
consumption `C = N − cV = (1 − U) − κ_wUζ̃` is the baseline value when `b̃ = 0.85`; with
`ν₀C^ηN^{ν₁} = 1/3`, `b = b̃ − 1/3`. -/
theorem problem_5_2_3 {β ϕ bt ω ζ ζt w c κw κf U V N M C : ℝ} (hU : U ≠ 0) (hN : N ≠ 0)
    (hden : 1 - β * (1 - ω) + β * ϕ * κw ≠ 0)
    (hζt : ζt = β * ζ) (hζ : ζ = 1 - w + (1 - ω) * ζt)
    (hw : w = (1 - ϕ) * bt + ϕ * (1 + c * V / U)) (hc : c = κf * ζt)
    (hMU : M = κw * U) (hMV : M = κf * V) (hNs : N = (1 - ω) * N + M) (hNU : N = 1 - U)
    (hC : C = N - c * V) :
    ζt = β * (1 - ϕ) * (1 - bt) / (1 - β * (1 - ω) + β * ϕ * κw) ∧
      C = (1 - U) - κw * U * (β * (1 - ϕ) * (1 - bt) / (1 - β * (1 - ω) + β * ϕ * κw)) ∧
      ((0.85 : ℝ) - 1 / 3 + 1 / 3 = 0.85) := by
  have h := (eq_5_32 hU hN hden hζt hζ hw hc hMU hMV hNs).2
  refine ⟨h, ?_, by norm_num⟩
  rw [hC, hNU, ← h, hc]
  linear_combination ζt * (hMU.symm.trans hMV)

/-- **Problem 5.3.1/4**, pp. 307–308: with `δ(u) = u^γ/γ` and `Q = Ku^ζ/ζ`, the derivative of
output net of depreciation and oil costs, `(uK)^α X − δ(u)K − pQ(u)` (`X = (AL)^{1−α}`), with
respect to utilisation is `αu^{α−1}K^αX − u^{γ−1}K − pu^{ζ−1}K`; it vanishes iff
`αK^{α−1}X = u^{γ−α} + pu^{ζ−α}`, which with `A_t = a_tA_{t−1}`, `K = kA_{t−1}` is
`α(a_tL/k)^{1−α} = u^{γ−α} + pu^{ζ−α}`. -/
theorem problem_5_3_foc {α γ ζ p K X u : ℝ} (hK : 0 < K) (hu : 0 < u) (hγ : γ ≠ 0)
    (hζ : ζ ≠ 0) :
    HasDerivAt (fun v => (v * K) ^ α * X - v ^ γ / γ * K - p * (K * v ^ ζ / ζ))
      (α * u ^ (α - 1) * K ^ α * X - u ^ (γ - 1) * K - p * (u ^ (ζ - 1) * K)) u ∧
    (α * u ^ (α - 1) * K ^ α * X - u ^ (γ - 1) * K - p * (u ^ (ζ - 1) * K) = 0 ↔
      α * K ^ (α - 1) * X = u ^ (γ - α) + p * u ^ (ζ - α)) := by
  constructor
  · have h1 : HasDerivAt (fun v => (v * K) ^ α * X) (α * u ^ (α - 1) * K ^ α * X) u := by
      have h := (hasDerivAt_mul_const (x := u) K).rpow_const (p := α)
        (Or.inl (mul_pos hu hK).ne')
      have h' := h.mul_const X
      convert h' using 1
      rw [Real.mul_rpow hu.le hK.le, Real.rpow_sub hK, Real.rpow_one]
      have : 0 < K ^ α := Real.rpow_pos_of_pos hK _
      field_simp
    have h2 : HasDerivAt (fun v => v ^ γ / γ * K) (u ^ (γ - 1) * K) u := by
      have h := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hu.ne')).div_const γ).mul_const K
      convert h using 1
      field_simp
    have h3 : HasDerivAt (fun v => p * (K * v ^ ζ / ζ)) (p * (u ^ (ζ - 1) * K)) u := by
      have h := (((Real.hasDerivAt_rpow_const (p := ζ) (Or.inl hu.ne')).const_mul K).div_const
        ζ).const_mul p
      convert h using 1
      field_simp
    exact (h1.sub h2).sub h3
  · have hua : 0 < u ^ (α - 1) := Real.rpow_pos_of_pos hu _
    have hg : u ^ (γ - 1) = u ^ (γ - α) * u ^ (α - 1) := by
      rw [← Real.rpow_add hu]; ring_nf
    have hz : u ^ (ζ - 1) = u ^ (ζ - α) * u ^ (α - 1) := by
      rw [← Real.rpow_add hu]; ring_nf
    have hKa : K ^ α = K ^ (α - 1) * K := by
      rw [Real.rpow_sub hK, Real.rpow_one]; field_simp
    rw [hg, hz, hKa]
    constructor
    · intro h
      have h' : (u ^ (α - 1) * K) *
          (α * K ^ (α - 1) * X - (u ^ (γ - α) + p * u ^ (ζ - α))) = 0 := by
        linear_combination h
      have := (mul_eq_zero.mp h').resolve_left (mul_pos hua hK).ne'
      linarith
    · intro h
      linear_combination (u ^ (α - 1) * K) * h

/-- **Problem 5.3.4**, p. 308: for `γ > α`, `ζ > α`, `p > 0` and `c > 0`, the utilisation
equation `c = u^{γ−α} + pu^{ζ−α}` has exactly one root `u > 0` (its right side increases strictly
from `0` to `∞`). -/
theorem problem_5_3_unique {α γ ζ p c : ℝ} (hγ : α < γ) (hζ : α < ζ) (hp : 0 < p) (hc : 0 < c) :
    ∃! u, 0 < u ∧ u ^ (γ - α) + p * u ^ (ζ - α) = c := by
  set g := fun u : ℝ => u ^ (γ - α) + p * u ^ (ζ - α)
  have hg1 : 0 < γ - α := by linarith
  have hg2 : 0 < ζ - α := by linarith
  have hmono : StrictMonoOn g (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h1 : x ^ (γ - α) < y ^ (γ - α) := Real.rpow_lt_rpow (le_of_lt hx) hxy hg1
    have h2 : x ^ (ζ - α) < y ^ (ζ - α) := Real.rpow_lt_rpow (le_of_lt hx) hxy hg2
    simp only [g]
    nlinarith
  -- a small `u₁` with `g u₁ < c`
  set r₁ := (c / 2) ^ (1 / (γ - α))
  set r₂ := (c / (2 * p)) ^ (1 / (ζ - α))
  have hr₁ : 0 < r₁ := Real.rpow_pos_of_pos (by positivity) _
  have hr₂ : 0 < r₂ := Real.rpow_pos_of_pos (by positivity) _
  set u₁ := min r₁ r₂ / 2
  have hu₁ : 0 < u₁ := by positivity
  have hgu₁ : g u₁ < c := by
    have hlt₁ : u₁ < r₁ := by
      have := min_le_left r₁ r₂
      simp only [u₁]; linarith [lt_min hr₁ hr₂]
    have hlt₂ : u₁ < r₂ := by
      have := min_le_right r₁ r₂
      simp only [u₁]; linarith [lt_min hr₁ hr₂]
    have e₁ : r₁ ^ (γ - α) = c / 2 := by
      simp only [r₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg1.ne', Real.rpow_one]
    have e₂ : r₂ ^ (ζ - α) = c / (2 * p) := by
      simp only [r₂]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hg2.ne', Real.rpow_one]
    have a₁ : u₁ ^ (γ - α) < c / 2 := e₁ ▸ Real.rpow_lt_rpow hu₁.le hlt₁ hg1
    have a₂ : u₁ ^ (ζ - α) < c / (2 * p) := e₂ ▸ Real.rpow_lt_rpow hu₁.le hlt₂ hg2
    have a₃ : p * u₁ ^ (ζ - α) < c / 2 := by
      calc p * u₁ ^ (ζ - α) < p * (c / (2 * p)) := mul_lt_mul_of_pos_left a₂ hp
        _ = c / 2 := by field_simp
    simp only [g]
    linarith
  -- a large `u₂` with `c < g u₂`
  set u₂ := c ^ (1 / (γ - α)) + 1
  have hc' : 0 < c ^ (1 / (γ - α)) := Real.rpow_pos_of_pos hc _
  have hu₂ : 0 < u₂ := by positivity
  have hgu₂ : c < g u₂ := by
    have e : (c ^ (1 / (γ - α))) ^ (γ - α) = c := by
      rw [← Real.rpow_mul hc.le, one_div_mul_cancel hg1.ne', Real.rpow_one]
    have h1 : c < u₂ ^ (γ - α) := e ▸ Real.rpow_lt_rpow hc'.le (by simp only [u₂]; linarith) hg1
    have h2 : 0 < p * u₂ ^ (ζ - α) := mul_pos hp (Real.rpow_pos_of_pos hu₂ _)
    simp only [g]
    linarith
  have h12 : u₁ ≤ u₂ := by
    by_contra hcon
    have := hmono hu₂ hu₁ (lt_of_not_ge hcon)
    linarith
  have hcont : ContinuousOn g (Set.Icc u₁ u₂) := by
    have hpos : ∀ x ∈ Set.Icc u₁ u₂, x ≠ 0 := fun x hx => (lt_of_lt_of_le hu₁ hx.1).ne'
    refine ContinuousOn.add ?_ (ContinuousOn.mul continuousOn_const ?_)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx)
    · exact continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx)
  obtain ⟨u, hu, hgu⟩ := intermediate_value_Icc h12 hcont ⟨hgu₁.le, hgu₂.le⟩
  have hupos : 0 < u := lt_of_lt_of_le hu₁ hu.1
  refine ⟨u, ⟨hupos, hgu⟩, ?_⟩
  rintro v ⟨hv, hgv⟩
  exact hmono.injOn hv hupos (hgv.trans hgu.symm)

/-- **Problem 5.3**, p. 307: Finn's values `α = 0.7`, `γ = 1.4435`, `ζ = 1.726` satisfy
`γ > α` and `ζ > α`, so the utilisation equation has a unique positive root for every positive
oil price. -/
theorem problem_5_3_finn : (0.7 : ℝ) < 1.4435 ∧ (0.7 : ℝ) < 1.726 := by norm_num

/-- **Problem 5.3**, p. 307 ("if the price of oil rises capital utilization will decrease"):
for `γ, ζ > α`, if `u₁` solves the utilisation equation at the oil price `p₁` and `u₂` at
`p₂ > p₁`, then `u₂ < u₁`. -/
theorem problem_5_3_price {α γ ζ p₁ p₂ c u₁ u₂ : ℝ} (hγ : α < γ) (hζ : α < ζ)
    (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂) (hu₁ : 0 < u₁)
    (h₁ : u₁ ^ (γ - α) + p₁ * u₁ ^ (ζ - α) = c) (h₂ : u₂ ^ (γ - α) + p₂ * u₂ ^ (ζ - α) = c) :
    u₂ < u₁ := by
  by_contra hcon
  have hle : u₁ ≤ u₂ := le_of_not_gt hcon
  have a₁ : u₁ ^ (γ - α) ≤ u₂ ^ (γ - α) := Real.rpow_le_rpow hu₁.le hle (by linarith)
  have a₂ : u₁ ^ (ζ - α) ≤ u₂ ^ (ζ - α) := Real.rpow_le_rpow hu₁.le hle (by linarith)
  have a₃ : 0 < u₁ ^ (ζ - α) := Real.rpow_pos_of_pos hu₁ _
  have a₄ : p₂ * u₁ ^ (ζ - α) ≤ p₂ * u₂ ^ (ζ - α) := mul_le_mul_of_nonneg_left a₂ (by linarith)
  have a₅ : p₁ * u₁ ^ (ζ - α) < p₂ * u₁ ^ (ζ - α) := mul_lt_mul_of_pos_right hp a₃
  linarith

/-- **Problem 5.4.2**, p. 309: with `Λ` the multiplier of the budget constraint, the share
first-order condition `Λv = β∑ₛ qₛΛ'ₛ(d'ₛ + v'ₛ)` is `v = ∑ₛ qₛM'ₛ(d'ₛ + v'ₛ)` with
`M'ₛ = βΛ'ₛ/Λ`. -/
theorem problem_5_4_2 {n : ℕ} {β lam v : ℝ} (hlam : lam ≠ 0) (q lam' d' v' : Fin n → ℝ) :
    lam * v = β * ∑ s, q s * (lam' s * (d' s + v' s)) ↔
      v = ∑ s, q s * (β * lam' s / lam) * (d' s + v' s) := by
  have e : ∑ s, q s * (β * lam' s / lam) * (d' s + v' s) =
      β * (∑ s, q s * (lam' s * (d' s + v' s))) / lam := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [e, eq_div_iff hlam]
  constructor <;> intro h <;> linarith

/-- **Problem 5.4.3**, p. 310: with the bundle `(C − C^h)(B + (1 − L − F^h)^ν)` and utility
`bundle^{1−η}/(1 − η)`, the marginal utility of consumption `bundle^{−η}(B + (1 − L − F^h)^ν)`
equals `(C − C^h)^{−η}(B + (1 − L − F^h)^ν)^{1−η}`, the printed `λ`. -/
theorem problem_5_4_3_lambda {η x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x * y) ^ (-η) * y = x ^ (-η) * y ^ (1 - η) := by
  rw [Real.mul_rpow hx.le hy.le, Real.rpow_sub hy, Real.rpow_one, Real.rpow_neg hy.le]
  have : 0 < y ^ η := Real.rpow_pos_of_pos hy _
  field_simp

/-- **Problem 5.4.3**, p. 310: dividing the wage rule `W_t = (aW_{t−1})^μ(W^f_t)^{1−μ}` by
`A_{t−1} = a_{t−1}A_{t−2}`, with `W_{t−1} = w_{t−1}A_{t−2}` and `W^f_t = w^f_tA_{t−1}`, gives
`w_t = (a w_{t−1}/a_{t−1})^μ(w^f_t)^{1−μ}`. -/
theorem problem_5_4_3_wage {a w₀ a₁ wf A μ : ℝ} (ha : 0 < a) (hw₀ : 0 < w₀) (ha₁ : 0 < a₁)
    (hwf : 0 < wf) (hA : 0 < A) :
    (a * (w₀ * A)) ^ μ * (wf * (a₁ * A)) ^ (1 - μ) / (a₁ * A) =
      (a * w₀ / a₁) ^ μ * wf ^ (1 - μ) := by
  have haA : 0 < a₁ * A := mul_pos ha₁ hA
  have e1 : a * (w₀ * A) = (a * w₀ / a₁) * (a₁ * A) := by field_simp
  rw [e1, Real.mul_rpow (by positivity) haA.le, Real.mul_rpow hwf.le haA.le]
  have e2 : (a₁ * A) ^ μ * (a₁ * A) ^ (1 - μ) = a₁ * A := by
    rw [← Real.rpow_add haA]; simp
  rw [show (a * w₀ / a₁) ^ μ * (a₁ * A) ^ μ * (wf ^ (1 - μ) * (a₁ * A) ^ (1 - μ)) =
      (a * w₀ / a₁) ^ μ * wf ^ (1 - μ) * ((a₁ * A) ^ μ * (a₁ * A) ^ (1 - μ)) by ring, e2,
    mul_div_assoc, div_self haA.ne', mul_one]

/-- Correction to **Problem 5.4.3**, p. 310: the printed scaled wage
`w_t = (a/a_{t−1})^μ(w^f_t)^{1−μ}` omits `w_{t−1}`: with `a = a_{t−1} = w^f_t = 1`, `w_{t−1} = 4`,
`μ = 1/2` the correct value is `2`, the printed one `1`. -/
theorem problem_5_4_3_wage_printed :
    ((1 : ℝ) * 4 / 1) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - 1 / 2 : ℝ) = 2 ∧
      ((1 : ℝ) / 1) ^ (1 / 2 : ℝ) * (1 : ℝ) ^ (1 - 1 / 2 : ℝ) = 1 := by
  refine ⟨?_, by simp⟩
  rw [Real.one_rpow, mul_one, show (1 : ℝ) * 4 / 1 = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Problem 5.4.3 and 5.4.6**, p. 310: with `q' = 1/Φ'(x')`, `x' = i'/k'`, the bracket of the
Euler equation `αy'/k' + q'(1 − δ + Φ(x') − Φ'(x')x')` equals the return term
`αy'/k' − i'/k' + q'(1 − δ + Φ(x'))` of (5.65), so the return on equity is (5.67) with `d = 0`. -/
theorem problem_5_4_3_bracket {α y' k' i' q' δ Φx dΦ : ℝ} (hq : q' * dΦ = 1) :
    α * y' / k' + q' * (1 - δ + Φx - dΦ * (i' / k')) =
      α * y' / k' - i' / k' + q' * (1 - δ + Φx) := by
  have : q' * (dΦ * (i' / k')) = i' / k' := by rw [← mul_assoc, hq, one_mul]
  linear_combination -this

/-- **Problem 5.4.4**, p. 310: in the stationary solution (`a_t = a_{t−1} = a`) the habit laws
`c^h = (a/a)[(1 − λ_C)χ_Cc + λ_Cc^h]` and `F^h = (1 − λ_L)χ_L(1 − L) + λ_LF^h` give
`c^h = χ_Cc` and `F^h = χ_L(1 − L)` (for `λ_C, λ_L ≠ 1`). -/
theorem problem_5_4_4 {a lC χC c ch lL χL L Fh : ℝ} (ha : a ≠ 0) (hlC : lC ≠ 1) (hlL : lL ≠ 1)
    (hc : ch = a / a * ((1 - lC) * χC * c + lC * ch))
    (hF : Fh = (1 - lL) * χL * (1 - L) + lL * Fh) :
    ch = χC * c ∧ Fh = χL * (1 - L) := by
  rw [div_self ha, one_mul] at hc
  have h1 : 1 - lC ≠ 0 := sub_ne_zero.mpr (Ne.symm hlC)
  have h2 : 1 - lL ≠ 0 := sub_ne_zero.mpr (Ne.symm hlL)
  constructor
  · have : (1 - lC) * (ch - χC * c) = 0 := by linear_combination hc
    have := (mul_eq_zero.mp this).resolve_left h1
    linarith
  · have : (1 - lL) * (Fh - χL * (1 - L)) = 0 := by linear_combination hF
    have := (mul_eq_zero.mp this).resolve_left h2
    linarith

/-- Correction to **Problem 5.4**, p. 309: the parameters of (5.62) must give
`Φ(a − 1 + δ) = a − 1 + δ` (with `q = 1`, as in (5.63)); the printed `Φ(a − 1 − δ) = a − 1 + δ`
is incompatible with it for `δ > 0`, since `Φ` is strictly increasing:
`Φ(a − 1 − δ) < Φ(a − 1 + δ) = a − 1 + δ` when `a − 1 − δ > 0`. -/
theorem problem_5_4_phi_printed {κ a δ : ℝ} (hκ : κ ≠ 1) (hδ : 0 < δ) (hx : 0 < a - 1 - δ) :
    adjPhi ((a - 1 + δ) ^ κ) (κ / (κ - 1) * (a - 1 + δ)) κ (a - 1 - δ) < a - 1 + δ := by
  have hx' : 0 < a - 1 + δ := by linarith
  have h63 := (eq_5_63 (φ₁ := (a - 1 + δ) ^ κ) (φ₂ := κ / (κ - 1) * (a - 1 + δ)) hκ hx').mpr
    ⟨rfl, rfl⟩
  have hm := adj_strictMono (φ₂ := κ / (κ - 1) * (a - 1 + δ)) hκ (Real.rpow_pos_of_pos hx' κ)
  have := hm hx hx' (by linarith)
  rw [h63.1] at this
  exact this

end HM.WeightedResiduals

set_option linter.style.longLine false
#print axioms HM.WeightedResiduals.fw_ols_projection
#print axioms HM.WeightedResiduals.eq_5_3
#print axioms HM.WeightedResiduals.fw_norm_eq_zero_iff
#print axioms HM.WeightedResiduals.eq_5_4
#print axioms HM.WeightedResiduals.eq_5_4_density
#print axioms HM.WeightedResiduals.fw_residual_bound
#print axioms HM.WeightedResiduals.eq_5_5
#print axioms HM.WeightedResiduals.eq_5_6
#print axioms HM.WeightedResiduals.eq_5_6_L2
#print axioms HM.WeightedResiduals.fw_projection_iff
#print axioms HM.WeightedResiduals.fw_least_squares_foc
#print axioms HM.WeightedResiduals.eq_5_10
#print axioms HM.WeightedResiduals.eq_5_11
#print axioms HM.WeightedResiduals.ill_exact
#print axioms HM.WeightedResiduals.illResidual
#print axioms HM.WeightedResiduals.eq_5_13
#print axioms HM.WeightedResiduals.ill_collocation_system
#print axioms HM.WeightedResiduals.ill_collocation_unique
#print axioms HM.WeightedResiduals.eq_5_14
#print axioms HM.WeightedResiduals.ill_fe_midpoint
#print axioms HM.WeightedResiduals.ill_fe_step
#print axioms HM.WeightedResiduals.illFE
#print axioms HM.WeightedResiduals.ill_fe_closed
#print axioms HM.WeightedResiduals.illCubicResidual
#print axioms HM.WeightedResiduals.ill_cubic_unique
#print axioms HM.WeightedResiduals.bs_tensor_card
#print axioms HM.WeightedResiduals.bs_tensor_card_degrees
#print axioms HM.WeightedResiduals.bs_complete_card
#print axioms HM.WeightedResiduals.bs_complete_card_two
#print axioms HM.WeightedResiduals.bsComplete2
#print axioms HM.WeightedResiduals.bs_complete_2d
#print axioms HM.WeightedResiduals.bs_complete_23_card
#print axioms HM.WeightedResiduals.eq_5_16
#print axioms HM.WeightedResiduals.bs_xi_deriv
#print axioms HM.WeightedResiduals.bs_jacobian
#print axioms HM.WeightedResiduals.eq_5_18
#print axioms HM.WeightedResiduals.bs_node_counts
#print axioms HM.WeightedResiduals.gmT
#print axioms HM.WeightedResiduals.eq_5_25
#print axioms HM.WeightedResiduals.eq_5_24
#print axioms HM.WeightedResiduals.gm_orthogonality
#print axioms HM.WeightedResiduals.gmD
#print axioms HM.WeightedResiduals.gm_galerkin_fixed_point
#print axioms HM.WeightedResiduals.res_condexp_minimises
#print axioms HM.WeightedResiduals.res_gauss_hermite
#print axioms HM.WeightedResiduals.eq_5_15_same_zeros
#print axioms HM.WeightedResiduals.resEuler
#print axioms HM.WeightedResiduals.resEulerPrinted
#print axioms HM.WeightedResiduals.eq_5_15_exact_zero
#print axioms HM.WeightedResiduals.eq_5_15_printed_counterexample
#print axioms HM.WeightedResiduals.dg_steady_state
#print axioms HM.WeightedResiduals.eq_5_21
#print axioms HM.WeightedResiduals.dg_eer_residual
#print axioms HM.WeightedResiduals.dg_eer_zero_iff
#print axioms HM.WeightedResiduals.res_hours_consumption
#print axioms HM.WeightedResiduals.res_hours_printed_counterexample
#print axioms HM.WeightedResiduals.eq_5_1_reduction
#print axioms HM.WeightedResiduals.eq_5_2b
#print axioms HM.WeightedResiduals.rbc_hours_exponent_pos
#print axioms HM.WeightedResiduals.rbc_hours_strictAnti
#print axioms HM.WeightedResiduals.rbc_hours_at_most_one
#print axioms HM.WeightedResiduals.smCES
#print axioms HM.WeightedResiduals.smMatch
#print axioms HM.WeightedResiduals.sm_rpow_inv
#print axioms HM.WeightedResiduals.sm_match_le_min
#print axioms HM.WeightedResiduals.sm_ces_strictAnti
#print axioms HM.WeightedResiduals.sm_tau_existsUnique
#print axioms HM.WeightedResiduals.sm_calibration
#print axioms HM.WeightedResiduals.eq_5_31d_printed_counterexample
#print axioms HM.WeightedResiduals.sm_resource_constraint
#print axioms HM.WeightedResiduals.eq_5_30
#print axioms HM.WeightedResiduals.eq_5_30_printed_counterexample
#print axioms HM.WeightedResiduals.eq_5_31i
#print axioms HM.WeightedResiduals.sm_nash_sharing
#print axioms HM.WeightedResiduals.sm_sharing_expectation
#print axioms HM.WeightedResiduals.eq_5_31g
#print axioms HM.WeightedResiduals.eq_5_32
#print axioms HM.WeightedResiduals.eq_5_32g_printed
#print axioms HM.WeightedResiduals.dis_table_5_5
#print axioms HM.WeightedResiduals.dis_bernoulli_moments
#print axioms HM.WeightedResiduals.eq_5_38
#print axioms HM.WeightedResiduals.dis_lambda_scaling
#print axioms HM.WeightedResiduals.eq_5_39b
#print axioms HM.WeightedResiduals.eq_5_39c
#print axioms HM.WeightedResiduals.eq_5_39de
#print axioms HM.WeightedResiduals.eq_5_39f
#print axioms HM.WeightedResiduals.dis_residual_printed
#print axioms HM.WeightedResiduals.eq_5_45
#print axioms HM.WeightedResiduals.dis_riskless_deterministic
#print axioms HM.WeightedResiduals.dis_riskless_391
#print axioms HM.WeightedResiduals.dis_riskless_numbers
#print axioms HM.WeightedResiduals.ezChi
#print axioms HM.WeightedResiduals.eq_5_51
#print axioms HM.WeightedResiduals.ez_chi_zero_iff
#print axioms HM.WeightedResiduals.ez_chi_values
#print axioms HM.WeightedResiduals.ez_power_identity
#print axioms HM.WeightedResiduals.eq_5_50
#print axioms HM.WeightedResiduals.eq_5_53
#print axioms HM.WeightedResiduals.eq_5_54_factor
#print axioms HM.WeightedResiduals.ez_factor_scale
#print axioms HM.WeightedResiduals.ez_factor_additive
#print axioms HM.WeightedResiduals.eq_5_55
#print axioms HM.WeightedResiduals.eq_5_48a
#print axioms HM.WeightedResiduals.ez_weights_printed
#print axioms HM.WeightedResiduals.adjPhi
#print axioms HM.WeightedResiduals.adjPhiInv
#print axioms HM.WeightedResiduals.adj_deriv
#print axioms HM.WeightedResiduals.eq_5_63
#print axioms HM.WeightedResiduals.adj_strictMono
#print axioms HM.WeightedResiduals.adj_inv_left
#print axioms HM.WeightedResiduals.adj_inv_right
#print axioms HM.WeightedResiduals.adj_inv_deriv
#print axioms HM.WeightedResiduals.eq_5_64
#print axioms HM.WeightedResiduals.eq_5_66
#print axioms HM.WeightedResiduals.eq_5_67
#print axioms HM.WeightedResiduals.adj_steady_state
#print axioms HM.WeightedResiduals.dx_ar1_variance
#print axioms HM.WeightedResiduals.dx_lognormal_mean
#print axioms HM.WeightedResiduals.eq_5_69
#print axioms HM.WeightedResiduals.dx_expected_size
#print axioms HM.WeightedResiduals.eq_5_75_stationary
#print axioms HM.WeightedResiduals.eq_5_75_iid_iff
#print axioms HM.WeightedResiduals.eq_5_75_p1_zero
#print axioms HM.WeightedResiduals.eq_5_77
#print axioms HM.WeightedResiduals.dx_weights_printed
#print axioms HM.WeightedResiduals.dx_triple_weights
#print axioms HM.WeightedResiduals.dx_monomial_count
#print axioms HM.WeightedResiduals.problem_5_1_recursion
#print axioms HM.WeightedResiduals.problem_5_1_residual_iff
#print axioms HM.WeightedResiduals.problem_5_2_1
#print axioms HM.WeightedResiduals.problem_5_2_2
#print axioms HM.WeightedResiduals.problem_5_2_2_printed
#print axioms HM.WeightedResiduals.problem_5_2_3
#print axioms HM.WeightedResiduals.problem_5_3_foc
#print axioms HM.WeightedResiduals.problem_5_3_unique
#print axioms HM.WeightedResiduals.problem_5_3_finn
#print axioms HM.WeightedResiduals.problem_5_3_price
#print axioms HM.WeightedResiduals.problem_5_4_2
#print axioms HM.WeightedResiduals.problem_5_4_3_lambda
#print axioms HM.WeightedResiduals.problem_5_4_3_wage
#print axioms HM.WeightedResiduals.problem_5_4_3_wage_printed
#print axioms HM.WeightedResiduals.problem_5_4_3_bracket
#print axioms HM.WeightedResiduals.problem_5_4_4
#print axioms HM.WeightedResiduals.problem_5_4_phi_printed
