/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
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
