/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMNonlinearEquations.LineSearch
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Gauss–Newton method

HM, §15.4.2, pp. 831–834, Algorithm 15.4.2. Nonlinear least squares: minimise
`S(γ) = (1/m) ∑ᵢ (yᵢ − f(γ, xᵢ))²` (15.27). Write `F(γ) = (f(γ, xᵢ))ᵢ` with Jacobian `X̄`
(an `m × p` matrix) and residual `ȳ = y − F(γ)`.

* `∇S(γ) = −(2/m)X̄ᵀȳ` (`gn_gradient`), so a minimiser solves the first-order conditions (15.28)
  (`eq_15_28`).
* Any solution `γ̄` of the normal equations `X̄ᵀX̄γ̄ = X̄ᵀȳ` minimises the linearised problem
  (`gn_normal_equations_min`); with full column rank, `X̄ᵀX̄` is invertible and
  `γ̄ = (X̄ᵀX̄)⁻¹X̄ᵀȳ` (`gn_step_exists`).
* Descent: `∇S(γ)ᵀγ̄ = −(2/m)‖X̄γ̄‖² < 0` when `X̄` has full column rank and `X̄ᵀȳ ≠ 0`
  (`gn_descent`), so the backtracking line search of Algorithm 15.4.2, Step 3, ends after
  finitely many trials (`algorithm_15_4_2_step`).

Departures. The book's `ȳ`, `X̄` use `T`, `t` and `m`, `i` interchangeably; the formulas are the
same. The book's justification for Dennis–Schnabel's Theorem 6.3.3 ("the gradient of a polynomial
is continuously differentiable and thus Lipschitz") is wrong on both counts: `f` is not a
polynomial, and a `C¹` (even polynomial) gradient need not be Lipschitz
(`gn_polynomial_gradient_not_lipschitz`: the derivative `4x³` of `x⁴`). The global convergence of
damped Gauss–Newton (Dennis–Schnabel Theorem 6.3.3) is beyond the text and deferred.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {m p : ℕ}

/-- HM, (15.27), p. 832: the sum of squares `S(γ) = (1/m) ∑ᵢ (yᵢ − Fᵢ(γ))²`. -/
noncomputable def gnS (F : (Fin p → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (γ : Fin p → ℝ) : ℝ :=
  (1 / m) * ∑ i, (y i - F γ i) ^ 2

/-- HM, p. 833: if `F` has Jacobian matrix `X̄` at `γ`, then `S` is differentiable at `γ` with
gradient `∇S(γ) = −(2/m)X̄ᵀȳ`, `ȳ = y − F(γ)`. -/
theorem gn_gradient {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) :
    ∃ S' : (Fin p → ℝ) →L[ℝ] ℝ, HasFDerivAt (gnS F y) S' γ ∧
      ∀ v, S' v = ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ))) ⬝ᵥ v := by
  have hi : ∀ i, HasFDerivAt (fun g => y i - F g i) (-((ContinuousLinearMap.proj i).comp F')) γ :=
    fun i => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt.comp
      γ hF).const_sub (y i)
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).pow 2)).const_mul
    (1 / (m : ℝ))
  refine ⟨_, hsum, fun v => ?_⟩
  rw [smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec, ← hX v]
  simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, _root_.neg_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum, Pi.sub_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

/-- HM, (15.28), p. 832: at a (local) minimiser `γ*` of `S` the first-order conditions hold:
`X̄ᵀȳ = 0`, i.e. `−(2/m) ∑ᵢ (yᵢ − f(γ*, xᵢ)) ∂f(γ*, xᵢ)/∂γⱼ = 0` for every `j`. -/
theorem eq_15_28 {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) (hmin : IsLocalMin (gnS F y) γ) :
    (-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ)) = 0 := by
  obtain ⟨S', hS, hS'⟩ := gn_gradient hF hX y
  have h0 := hmin.hasFDerivAt_eq_zero hS
  funext j
  have := hS' (Pi.single j 1)
  rw [h0, _root_.zero_apply, dotProduct_single, mul_one] at this
  exact this.symm

/-- HM, p. 832: any solution `γ̄` of the normal equations `X̄ᵀX̄γ̄ = X̄ᵀȳ` minimises the linear
least-squares problem `‖ȳ − X̄γ‖²`. -/
theorem gn_normal_equations_min (X : Matrix (Fin m) (Fin p) ℝ) (ybar : Fin m → ℝ)
    {gbar : Fin p → ℝ} (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ ybar) (g : Fin p → ℝ) :
    (ybar - X *ᵥ gbar) ⬝ᵥ (ybar - X *ᵥ gbar) ≤ (ybar - X *ᵥ g) ⬝ᵥ (ybar - X *ᵥ g) := by
  set r := ybar - X *ᵥ gbar
  set u := X *ᵥ (gbar - g)
  have hsplit : ybar - X *ᵥ g = r + u := by
    simp only [r, u, mulVec_sub]; abel
  have hXr : Xᵀ *ᵥ r = 0 := by
    simp only [r]; rw [mulVec_sub, mulVec_mulVec, hn, sub_self]
  have horth : r ⬝ᵥ u = 0 := by
    change r ⬝ᵥ (X *ᵥ (gbar - g)) = 0
    rw [dotProduct_mulVec, ← mulVec_transpose, hXr, zero_dotProduct]
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm u r, horth]
  have : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
  linarith

/-- HM, p. 832: with full column rank (`X̄γ = 0 ⇒ γ = 0`), `X̄ᵀX̄` is invertible and
`γ̄ = (X̄ᵀX̄)⁻¹X̄ᵀȳ` solves the normal equations. -/
theorem gn_step_exists {X : Matrix (Fin m) (Fin p) ℝ}
    (hX : Function.Injective (X *ᵥ ·)) (ybar : Fin m → ℝ) :
    IsUnit (Xᵀ * X) ∧ (Xᵀ * X) *ᵥ ((Xᵀ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ybar)) = Xᵀ *ᵥ ybar := by
  have hinj : Function.Injective ((Xᵀ * X) *ᵥ ·) := by
    intro a b hab
    have h0 : (Xᵀ * X) *ᵥ (a - b) = 0 := by
      simp only at hab; rw [mulVec_sub, hab, sub_self]
    have h1 : (X *ᵥ (a - b)) ⬝ᵥ (X *ᵥ (a - b)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0, zero_dotProduct]
    have h2 : X *ᵥ (a - b) = 0 := dotProduct_self_eq_zero.1 h1
    have h3 : a - b = 0 := hX (by simp only; rw [h2, mulVec_zero])
    exact sub_eq_zero.1 h3
  have hu : IsUnit (Xᵀ * X) := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hu, ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]

/-- HM, p. 833: the Gauss–Newton step is a descent direction. If `X̄ᵀX̄γ̄ = X̄ᵀȳ`, then
`∇S(γ)ᵀγ̄ = −(2/m)‖X̄γ̄‖²`, which is negative when `X̄` has full column rank and
`z = X̄ᵀȳ ≠ 0` (and `m > 0`). -/
theorem gn_descent {X : Matrix (Fin m) (Fin p) ℝ} (hX : Function.Injective (X *ᵥ ·))
    (hm : 0 < m) {gbar : Fin p → ℝ} {yb : Fin m → ℝ}
    (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ yb) (hz : Xᵀ *ᵥ yb ≠ 0) :
    ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar = -(2 / (m : ℝ)) * ((X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar)) ∧
      ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar < 0 := by
  have hval : ((-(2 / (m : ℝ))) • (Xᵀ *ᵥ yb)) ⬝ᵥ gbar =
      -(2 / (m : ℝ)) * ((X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar)) := by
    rw [smul_dotProduct, smul_eq_mul, ← hn, ← mulVec_mulVec, mulVec_transpose,
      ← dotProduct_mulVec, dotProduct_comm]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hg : gbar ≠ 0 := by
    rintro rfl
    rw [mulVec_zero] at hn
    exact hz hn.symm
  have hXg : X *ᵥ gbar ≠ 0 := fun h => hg (hX (by simp only; rw [h, mulVec_zero]))
  have hpos : 0 < (X *ᵥ gbar) ⬝ᵥ (X *ᵥ gbar) :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))
      (Ne.symm (fun h0 => hXg (dotProduct_self_eq_zero.1 h0)))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have : 0 < 2 / (m : ℝ) := by positivity
  nlinarith

/-- HM, Algorithm 15.4.2, Step 3, p. 834: if `F` has Jacobian `X̄` at `γ`, `X̄` has full column
rank, `X̄ᵀȳ ≠ 0`, and `γ̄` solves the normal equations, then for `α < 1` the backtracking line
search (`λ₀ = 1`, `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]`) along `γ̄` finds a step satisfying (15.19)
after finitely many trials. -/
theorem algorithm_15_4_2_step {F : (Fin p → ℝ) → Fin m → ℝ} {F' : (Fin p → ℝ) →L[ℝ] Fin m → ℝ}
    {X : Matrix (Fin m) (Fin p) ℝ} {γ : Fin p → ℝ} (hF : HasFDerivAt F F' γ)
    (hX : ∀ v, F' v = X *ᵥ v) (y : Fin m → ℝ) (hinj : Function.Injective (X *ᵥ ·))
    (hm : 0 < m) {gbar : Fin p → ℝ} (hn : (Xᵀ * X) *ᵥ gbar = Xᵀ *ᵥ (y - F γ))
    (hz : Xᵀ *ᵥ (y - F γ) ≠ 0) {α : ℝ} (hα : α < 1) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    ∃ k, gnS F y (γ + lam k • gbar) ≤
      gnS F y γ + α * lam k * (((-(2 / (m : ℝ))) • (Xᵀ *ᵥ (y - F γ))) ⬝ᵥ gbar) := by
  obtain ⟨S', hS, hS'⟩ := gn_gradient hF hX y
  have hline : HasDerivAt (fun t : ℝ => γ + t • gbar) gbar 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const gbar).const_add γ
  have hS0 : HasFDerivAt (gnS F y) S' (γ + (0 : ℝ) • gbar) := by simpa using hS
  have hh := hS0.comp_hasDerivAt (0 : ℝ) hline
  rw [hS' gbar] at hh
  have hd := (gn_descent hinj hm hn hz).2
  have := algorithm_15_3_3_terminates hh hd hα h0 hstep
  simpa using this

/-- HM, p. 833, correction: a polynomial's gradient is `C¹` but need not be Lipschitz: the
derivative `4x³` of `x⁴` is not Lipschitz on `ℝ`. -/
theorem gn_polynomial_gradient_not_lipschitz :
    ¬ ∃ K : ℝ, ∀ x y : ℝ, |4 * x ^ 3 - 4 * y ^ 3| ≤ K * |x - y| := by
  rintro ⟨K, hK⟩
  have h := hK (|K| + 1) 0
  have hp : 0 < |K| + 1 := by positivity
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    abs_of_pos hp] at h
  rw [abs_of_pos (by positivity)] at h
  have hK' : K ≤ |K| := le_abs_self K
  nlinarith [abs_nonneg K, mul_pos hp hp]

end HM.NonlinearEquations
