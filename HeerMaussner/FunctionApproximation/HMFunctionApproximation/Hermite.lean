/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NumericalMethods.NIHermite

/-!
# Hermite polynomials

HM, §13.7.4, p. 766. The (physicists') Hermite polynomials are Miao's `ni_hermite`, defined by
Rodrigues' formula `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`.

* (13.23) (`eq_13_23`): `H₀ = 1`, `H₁ = 2x`, `Hₖ = 2xHₖ₋₁ − 2(k − 1)Hₖ₋₂`, from
  `Hₙ₊₁ = 2xHₙ − Hₙ′` (`hermite_succ`) and `Hₙ₊₁′ = 2(n + 1)Hₙ` (`hermite_derivative`).
* (13.24) (`eq_13_24`): `∫ e^{−x²} Hₖ Hⱼ dx = √π 2ʲ j!` for `k = j` and `0` otherwise; the norm
  uses `Hⱼ⁽ʲ⁾ = 2ʲ j!` (`hermite_iterate_derivative`) and the Gaussian integral.
-/

namespace HM.FunctionApproximation

open Polynomial MeasureTheory Real Nat Miao.NumericalMethods

/-- `Hₙ₊₁ = 2xHₙ − Hₙ′`. -/
theorem hermite_succ (n : ℕ) :
    ni_hermite (n + 1) = 2 * X * ni_hermite n - derivative (ni_hermite n) := by
  simp only [ni_hermite, Function.iterate_succ_apply', ni_hermOp, derivative_mul,
    derivative_C, zero_mul, zero_add, pow_succ, C_mul, C_neg, C_1]
  ring

/-- `Hₙ₊₁′ = 2(n + 1)Hₙ`. -/
theorem hermite_derivative (n : ℕ) :
    derivative (ni_hermite (n + 1)) = C (2 * (n + 1 : ℝ)) * ni_hermite n := by
  induction n with
  | zero =>
    rw [hermite_succ, ni_hermite_zero]
    simp only [mul_one, derivative_one, sub_zero, derivative_mul, derivative_X, derivative_ofNat]
    simp only [zero_mul, zero_add, mul_one, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_mul, ih,
      derivative_mul, derivative_C, hermite_succ n]
    simp only [derivative_X, derivative_ofNat, zero_mul, zero_add, mul_one]
    push_cast
    rw [show C (2 * ((n : ℝ) + 1 + 1)) = C 2 + C (2 * ((n : ℝ) + 1)) by
      rw [← C_add]; ring_nf]
    rw [show (C 2 : ℝ[X]) = 2 by rfl]
    ring

/-- **HM, (13.23)**, p. 766: `H₀ = 1`, `H₁ = 2x` and `Hₖ₊₂ = 2xHₖ₊₁ − 2(k + 1)Hₖ`. -/
theorem eq_13_23 :
    ni_hermite 0 = 1 ∧ ni_hermite 1 = 2 * X ∧
      ∀ k : ℕ, ni_hermite (k + 2) =
        2 * X * ni_hermite (k + 1) - C (2 * (k + 1 : ℝ)) * ni_hermite k := by
  refine ⟨ni_hermite_zero, ?_, fun k => ?_⟩
  · rw [hermite_succ, ni_hermite_zero]; simp
  · rw [hermite_succ (k + 1), hermite_derivative]

/-- The `j`-th derivative of `Hⱼ` is the constant `2ʲ j!`. -/
theorem hermite_iterate_derivative (j : ℕ) :
    derivative^[j] (ni_hermite j) = C ((2 : ℝ) ^ j * j !) := by
  induction j with
  | zero => simp [ni_hermite_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, hermite_derivative, iterate_derivative_C_mul, ih, ← C_mul]
    congr 1
    push_cast [Nat.factorial_succ]
    ring

/-- **HM, (13.24)**, p. 766: the Hermite polynomials are orthogonal for the weight `e^{−x²}` on
`ℝ`: `∫ e^{−x²} Hₖ(x) Hⱼ(x) dx = √π 2ʲ j!` if `k = j` and `0` otherwise. -/
theorem eq_13_24 (k j : ℕ) :
    ∫ x, exp (-x ^ 2) * (ni_hermite k).eval x * (ni_hermite j).eval x =
      if k = j then √π * 2 ^ j * j ! else 0 := by
  split_ifs with hkj
  · subst hkj
    have e : ∀ x, exp (-x ^ 2) * (ni_hermite k).eval x * (ni_hermite k).eval x =
        (-1 : ℝ) ^ k * ((ni_hermite k).eval x * (ni_hermOp^[k] 1).eval x * exp (-x ^ 2)) := by
      intro x
      simp only [ni_hermite, eval_mul, eval_C]
      ring
    simp_rw [e]
    rw [integral_const_mul, ni_hermite_parts k, hermite_iterate_derivative]
    simp only [eval_C]
    rw [integral_const_mul]
    have hg : ∫ x : ℝ, exp (-x ^ 2) = √π := by
      have := integral_gaussian 1
      simp only [neg_mul, one_mul, div_one] at this
      exact this
    rw [hg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
    ring
  · rcases lt_or_gt_of_ne hkj with h | h
    · have := ni_hermite_orthogonal_low j (ni_hermite k) ((ni_hermite_natDegree_le k).trans_lt h)
      rw [← this]
      congr 1; funext x; ring
    · have := ni_hermite_orthogonal_low k (ni_hermite j) ((ni_hermite_natDegree_le j).trans_lt h)
      rw [← this]
      congr 1; funext x; ring

end HM.FunctionApproximation
