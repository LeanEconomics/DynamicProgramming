/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSLinearProjections.LinearProjection
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# A concrete instance of §B.1

Ljungqvist and Sargent, Appendix B, §B.1, pp. 1385–1386: the hypotheses of Theorems
B.1.1–B.1.4 hold in a concrete model, so those theorems are not vacuous. Two fair coins
`Ω = Bool × Bool` with the uniform law; the regressors are `X_true = ±1` (first coin) and
`X_false = ±1` (second coin), and `Y = X_true + 2 X_false + 3`.

Proved: `E X = 0` (`lpex_mean`), `Σ_xx = I` (`lpex_cov`), so `Σ_xx` is invertible
(`lpex_cov_isUnit`) and the regressors are orthogonal (`lpex_orthogonal`); the linear projection
of `Y` on `X` has coefficients `(1, 2)` and constant `3` (`lpex_projection`), and Theorem B.1.4
applies (`lpex_theorem_B_1_4`).
-/

namespace LS.LinearProjections

open MeasureTheory Matrix

/-- The uniform law on two fair coins. -/
noncomputable abbrev lpex_mu : Measure (Bool × Bool) :=
  (PMF.uniformOfFintype (Bool × Bool)).toMeasure

/-- `±1` from a coin. -/
def lpex_sgn (b : Bool) : ℝ := if b then 1 else -1

/-- The regressors: `X_true` is the first coin, `X_false` the second, as `±1`. -/
def lpex_X (ω : Bool × Bool) : Bool → ℝ := fun b => lpex_sgn (if b then ω.1 else ω.2)

/-- The dependent variable `Y = X_true + 2 X_false + 3`. -/
def lpex_Y (ω : Bool × Bool) : Unit → ℝ := fun _ => lpex_X ω true + 2 * lpex_X ω false + 3

/-- The coefficient matrix `(1, 2)`. -/
def lpex_C : Matrix Unit Bool ℝ := of fun _ b => if b then 1 else 2

/-- Integrals against the uniform law are averages: `∫ f = (1/4) Σ_ω f(ω)`. -/
theorem lpex_integral (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂lpex_mu = (1 / 4) * ∑ ω, f ω := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  simp [lpex_mu, Measure.real, PMF.uniformOfFintype_apply]

/-- `E X = 0`. -/
theorem lpex_mean : lp_mean lpex_mu lpex_X = 0 := by
  funext b
  simp only [lp_mean, lpex_integral]
  cases b <;> simp [lpex_X, lpex_sgn, Fintype.sum_prod_type]

/-- `Σ_xx = I`. -/
theorem lpex_cov : lp_cov lpex_mu lpex_X lpex_X = 1 := by
  ext j k
  simp only [lp_cov, lpex_mean, Pi.zero_apply, sub_zero, lpex_integral]
  cases j <;> cases k <;> simp [lpex_X, lpex_sgn, Fintype.sum_prod_type] <;> norm_num

/-- `Σ_xx` is invertible. -/
theorem lpex_cov_isUnit : IsUnit (lp_cov lpex_mu lpex_X lpex_X) := by
  rw [lpex_cov]
  exact isUnit_one

/-- The two regressors are orthogonal: `E(X_j − μ_j)(X_k − μ_k) = 0` for `j ≠ k`. -/
theorem lpex_orthogonal : ∀ j k, j ≠ k → lp_cov lpex_mu lpex_X lpex_X j k = 0 := by
  intro j k h
  rw [lpex_cov, one_apply_ne h]

/-- The regressors are square integrable. -/
theorem lpex_memLp : ∀ j, MemLp (fun ω => lpex_X ω j) 2 lpex_mu :=
  fun _ => MemLp.of_discrete

/-- LS, Theorem B.1.1, p. 1385, in the example: the linear projection of
`Y = X_true + 2 X_false + 3` on `X` has coefficients `(1, 2)` and constant `3`, and these are
the only ones. -/
theorem lpex_projection :
    lp_IsLinearProjection lpex_mu lpex_Y lpex_X lpex_C (fun _ => 3) ∧
      lp_coef lpex_mu lpex_Y lpex_X = lpex_C ∧ lp_proj lpex_mu lpex_Y lpex_X = lpex_Y := by
  have hY : ∀ ω, lpex_Y ω = lpex_C *ᵥ lpex_X ω + fun _ => 3 := by
    intro ω
    funext u
    simp [lpex_Y, lpex_C, mulVec, dotProduct]
  exact ⟨lp_isLinearProjection_of_affine _ _ _ _ _ hY,
    lp_proj_of_affine lpex_memLp lpex_cov_isUnit _ _ hY⟩

/-- LS, Theorem B.1.4, p. 1386, in the example: the projection on both regressors is the sum of
the two single-regressor projections minus `μ_Y`. -/
theorem lpex_theorem_B_1_4 (ω : Bool × Bool) :
    lp_proj lpex_mu lpex_Y lpex_X ω =
      ∑ k, lp_proj lpex_mu lpex_Y (fun ω (_ : Unit) => lpex_X ω k) ω -
        ((Fintype.card Bool : ℝ) - 1) • lp_mean lpex_mu lpex_Y :=
  theorem_B_1_4 lpex_mu lpex_Y lpex_X lpex_orthogonal lpex_cov_isUnit ω

end LS.LinearProjections
