/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant

/-!
# The implicit function theorem

HM, §13.4, pp. 752–753. For `g : ℝⁿ × ℝᵐ → ℝᵐ` of class `Cᵖ`, `p ≥ 1`, with `g(x̄, ȳ) = 0` and
invertible partial Jacobian `D_y g(x̄, ȳ)`:

* **Theorem 13.4.1** (`theorem_13_4_1`): there are a ball `B` about `x̄` and a map `f` with
  `f(x̄) = ȳ`, `g(x, f(x)) = 0` on `B`, `f` continuous and `Cᵖ` at every point of `B`, and `f`
  unique: near `(x̄, ȳ)`, `g(x, y) = 0` only for `y = f(x)`.
* **(13.12)** (`eq_13_12`, `eq_13_12_matrix`): `f′(x̄) = −D_y⁻¹ D_x`, as linear maps and as
  matrices (`D_y J = −D_x` and `J = −D_y⁻¹ D_x` for the Jacobian `J` of `f`).

The proofs rest on Mathlib's implicit function theorem (`ContDiffAt.implicitFunction`).

Correction: the theorem prints `D_y(g(x̄, ȳ)) ∈ ℝ^{m×n}`; an invertible matrix is square, and the
text below the theorem has it right: `D_y` is `m × m` (here it is a map `ℝᵐ → ℝᵐ`).
-/

namespace HM.FunctionApproximation

open Filter Topology

/-- **Theorem 13.4.1** (Implicit Function Theorem, HM, p. 752). Let `g : ℝⁿ × ℝᵐ → ℝᵐ` be `p`
times continuously differentiable at `(x̄, ȳ)` (`p ≥ 1`), `g(x̄, ȳ) = 0`, and let `D_y g(x̄, ȳ)` be
invertible. Then there are `r > 0` and `f` with `f(x̄) = ȳ`, `g(x, f(x)) = 0` and `f` of class `Cᵖ`
at every `x` of the ball `B(x̄, r)`, `f` continuous on `B`, and, for some `s > 0`, every zero
`g(x, y) = 0` with `x ∈ B` and `‖y − ȳ‖ < s` has `y = f(x)`. -/
theorem theorem_13_4_1 {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u) (h0 : g u = 0)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    ∃ f : (Fin n → ℝ) → Fin m → ℝ, f u.1 = u.2 ∧ ∃ r > 0,
      (∀ x ∈ Metric.ball u.1 r, g (x, f x) = 0 ∧ ContDiffAt ℝ p f x) ∧
      ContinuousOn f (Metric.ball u.1 r) ∧
      ∃ s > 0, ∀ x ∈ Metric.ball u.1 r, ∀ y ∈ Metric.ball u.2 s, g (x, y) = 0 → y = f x := by
  have pn : (p : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hp
  set f := hg.implicitFunction pn hinv with hf
  have hself : f u.1 = u.2 := hg.implicitFunction_apply_self pn hinv
  have hev1 := hg.eventually_apply_implicitFunction pn hinv
  have hev2 := (hg.contDiffAt_implicitFunction pn hinv).eventually (by simp)
  have hev3 := hg.eventually_apply_eq_iff_implicitFunction pn hinv
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  obtain ⟨r₂, hr₂, h3⟩ := Metric.eventually_nhds_iff_ball.mp hev3
  refine ⟨f, hself, min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, r₂, hr₂, ?_⟩
  · intro x hx
    have := h1 x (Metric.ball_subset_ball (min_le_left _ _) hx)
    exact ⟨by rw [this.1, h0], this.2⟩
  · intro x hx
    exact (h1 x (Metric.ball_subset_ball (min_le_left _ _) hx)).2.continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have hmem : (x, y) ∈ Metric.ball u r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _), Metric.mem_ball.mp hy⟩
    exact ((h3 (x, y) hmem).mp (by rw [hxy, h0])).symm

/-- **HM, (13.12)**, p. 753: the implicit function of Theorem 13.4.1 has derivative
`f′(x̄) = −D_y g(x̄, ȳ)⁻¹ D_x g(x̄, ȳ)`. -/
theorem eq_13_12 {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    HasFDerivAt (hg.implicitFunction (by exact_mod_cast hp) hinv)
      (-(fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ _ _).inverse ∘L
        (fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ _ _)) u.1 :=
  (hg.hasStrictFDerivAt_implicitFunction _ hinv).hasFDerivAt

/-- **HM, (13.12)**, p. 753, in matrix form: with `D_x`, `D_y` the matrices of the partial
derivatives of `g` at `(x̄, ȳ)` and `J` the Jacobian of `f` at `x̄`, differentiating
`g(x, f(x)) = 0` gives `D_y J = −D_x`, hence `J = −D_y⁻¹ D_x`. -/
theorem eq_13_12_matrix {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    let Dx := LinearMap.toMatrix'
      ((fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ))
    let Dy := LinearMap.toMatrix'
      ((fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ))
    let J := LinearMap.toMatrix'
      ((fderiv ℝ (hg.implicitFunction (by exact_mod_cast hp) hinv) u.1 :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ))
    Dy * J = -Dx ∧ J = -(Dy⁻¹ * Dx) := by
  intro Dx Dy J
  have pn : (p : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hp
  set f := hg.implicitFunction pn hinv with hf
  have hself : f u.1 = u.2 := hg.implicitFunction_apply_self pn hinv
  have hfd : HasFDerivAt f (fderiv ℝ f u.1) u.1 :=
    (hg.hasStrictFDerivAt_implicitFunction pn hinv).hasFDerivAt.differentiableAt.hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g u) (u.1, f u.1) := by
    rw [hself]
    exact (hg.differentiableAt pn).hasFDerivAt
  have hcomp := hgd.comp u.1 ((hasFDerivAt_id u.1).prodMk hfd)
  have hzero : HasFDerivAt (fun x => g (x, f x)) (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) u.1 := by
    have hev := hg.eventually_apply_implicitFunction pn hinv
    have hconst : HasFDerivAt (fun _ : Fin n → ℝ => g u)
        (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) u.1 := hasFDerivAt_const _ _
    exact hconst.congr_of_eventuallyEq hev
  have huniq := hcomp.unique hzero
  have hlin : ((fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ) ∘ₗ (fderiv ℝ f u.1 : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)) =
      -((fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have hv := congrArg (fun L : (Fin n → ℝ) →L[ℝ] Fin m → ℝ => L v i) huniq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq] at hv
    rw [← (fderiv ℝ g u).comp_inl_add_comp_inr (v, fderiv ℝ f u.1 v)] at hv
    simp only [Pi.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply] at hv
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.neg_apply, Pi.neg_apply, ContinuousLinearMap.coe_comp]
    have h00 : (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) v i = 0 := rfl
    rw [h00] at hv
    linarith
  have h1 : Dy * J = -Dx := by
    simp only [Dy, J, Dx]
    rw [← LinearMap.toMatrix'_comp, hlin, map_neg]
  refine ⟨h1, ?_⟩
  have hdet : IsUnit Dy.det := by
    obtain ⟨e, he⟩ := hinv
    simp only [Dy]
    rw [LinearMap.det_toMatrix', ← he]
    exact LinearEquiv.isUnit_det' e.toLinearEquiv
  calc J = (Dy⁻¹ * Dy) * J := by rw [Matrix.nonsing_inv_mul Dy hdet, Matrix.one_mul]
    _ = Dy⁻¹ * (Dy * J) := by rw [Matrix.mul_assoc]
    _ = -(Dy⁻¹ * Dx) := by rw [h1, Matrix.mul_neg]

end HM.FunctionApproximation
