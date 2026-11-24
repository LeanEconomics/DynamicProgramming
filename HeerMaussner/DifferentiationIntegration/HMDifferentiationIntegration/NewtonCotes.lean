/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Newton–Cotes formulas

HM, §14.3.1, pp. 798–799, (14.15)–(14.18).

* (14.15): the linear Lagrange polynomial `P₁` interpolates `f` at `a` and `b` (`eq_14_15`).
* (14.16): `∫ₐᵇ P₁ = (b − a)(f(a) + f(b))/2` (`eq_14_16`), so the trapezoid rule is exact for
  affine functions; the error bound `|b − a|³ζ/12` for `|f″| ≤ ζ` is Mathlib's
  `trapezoidal_error_le_of_c2` (`eq_14_16_error`); the rule is not exact for `x²`
  (`eq_14_16_not_exact`).
* (14.17): the Newton–Cotes weights `wₖ = ∫₀ⁿ ∏_{i ≠ k}(t − i)/(k − i) dt` (`ncWeight`) and the
  rule `h ∑ₖ wₖ f(a + kh)`, `h = (b − a)/n` (`ncRule`); the rule is exact for every polynomial of
  degree `≤ n` (`eq_14_17`), via Lagrange interpolation on the nodes `0, 1, …, n` and the change
  of variables `x = a + th`.
* (14.18): for `n = 2` the weights are `1/3, 4/3, 1/3` (`simpson_weights`), giving Simpson's rule
  (`eq_14_18`), which is exact even for cubics (`eq_14_18_cubic`).

**Departures.** The book states the rules with "≈"; we prove the exactness classes and, for the
trapezoid rule, the error bound. The book's "Lagrange polynomial of order `n`" on each
subinterval is the single interpolating polynomial on all `n + 1` nodes, as (14.17) uses.
-/

namespace HM.DifferentiationIntegration

open Polynomial Finset intervalIntegral

/-- HM, (14.15), p. 798: the linear Lagrange polynomial through `(a, f(a))` and `(b, f(b))`. -/
noncomputable def ncP1 (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  (x - b) / (a - b) * f a + (x - a) / (b - a) * f b

/-- HM, (14.15), p. 798: `P₁(a) = f(a)` and `P₁(b) = f(b)` for `a ≠ b`. -/
theorem eq_14_15 (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    ncP1 f a b a = f a ∧ ncP1 f a b b = f b := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  constructor <;> · rw [ncP1]; field_simp; ring

/-- HM, (14.16), p. 798: integrating `P₁` over `[a, b]` gives the trapezoid rule
`(b − a)(f(a) + f(b))/2`. -/
theorem eq_14_16 (f : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    ∫ x in a..b, ncP1 f a b x = (b - a) / 2 * (f a + f b) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have e : ∀ x, ncP1 f a b x =
      (f a / (a - b) + f b / (b - a)) * x + (-b * f a / (a - b) - a * f b / (b - a)) := by
    intro x; rw [ncP1]; field_simp; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add 
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp
  ring

/-- HM, (14.16), p. 798 (error of the trapezoid rule, Mathlib's `trapezoidal_error_le_of_c2`):
for `f ∈ C²` on `[a, b]` with `|f″| ≤ ζ`,
`|(b − a)(f(a) + f(b))/2 − ∫ₐᵇ f| ≤ |b − a|³ζ/12`. -/
theorem eq_14_16_error {f : ℝ → ℝ} {a b ζ : ℝ} (hf : ContDiffOn ℝ 2 f (Set.uIcc a b))
    (hζ : ∀ x, |iteratedDerivWithin 2 f (Set.uIcc a b) x| ≤ ζ) :
    |(b - a) / 2 * (f a + f b) - ∫ x in a..b, f x| ≤ |b - a| ^ 3 * ζ / 12 := by
  have h := trapezoidal_error_le_of_c2 hf hζ one_pos
  rw [trapezoidal_error, trapezoidal_integral_one] at h
  simpa using h

/-- HM, p. 799 (the trapezoid rule has degree one): it is not exact for `x²` on `[0, 1]`. -/
theorem eq_14_16_not_exact :
    (1 - 0) / 2 * ((0 : ℝ) ^ 2 + 1 ^ 2) ≠ ∫ x in (0 : ℝ)..1, x ^ 2 := by
  rw [integral_pow]; norm_num

/-- HM, (14.17), p. 798: the Newton–Cotes weight `wₖ = ∫₀ⁿ ∏_{i ≤ n, i ≠ k} (t − i)/(k − i) dt`. -/
noncomputable def ncWeight (n k : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..n, ∏ i ∈ (range (n + 1)).erase k, (t - i) / ((k : ℝ) - i)

/-- HM, (14.17), p. 798: the Newton–Cotes rule `h ∑_{k=0}^n wₖ f(a + kh)`, `h = (b − a)/n`. -/
noncomputable def ncRule (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / n * ∑ k ∈ range (n + 1), ncWeight n k * f (a + k * ((b - a) / n))

/-- The Lagrange basis on the nodes `0, 1, …, n` evaluated at `t` is
`∏_{i ≠ k} (t − i)/(k − i)`. -/
theorem nc_basis_eval (n k : ℕ) (t : ℝ) :
    (Lagrange.basis (range (n + 1)) (fun i : ℕ => (i : ℝ)) k).eval t =
      ∏ i ∈ (range (n + 1)).erase k, (t - i) / ((k : ℝ) - i) := by
  rw [Lagrange.basis, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C]
  ring

/-- HM, (14.17), p. 798: for `n ≥ 1` the Newton–Cotes rule is exact for every polynomial of degree
`≤ n`: `∫ₐᵇ p(x) dx = h ∑ₖ wₖ p(a + kh)`. -/
theorem eq_14_17 {n : ℕ} (hn : 0 < n) (a b : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    ∫ x in a..b, p.eval x = ncRule p.eval a b n := by
  set h : ℝ := (b - a) / n with hh
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set q : ℝ[X] := p.comp (C h * X + C a) with hq
  have hqe : ∀ t, q.eval t = p.eval (h * t + a) := fun t => by simp [hq]
  have hqd : q.degree < #(range (n + 1)) := by
    rw [card_range]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    have : q.natDegree ≤ n := natDegree_comp_le.trans (by
      calc p.natDegree * (C h * X + C a).natDegree ≤ n * 1 :=
            Nat.mul_le_mul hp natDegree_linear_le
        _ = n := mul_one n)
    exact_mod_cast Nat.lt_succ_of_le this
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (range (n + 1)) := fun i _ j _ e =>
    Nat.cast_injective e
  have hint := Lagrange.eq_interpolate hinj hqd
  have hqt : ∀ t, q.eval t = ∑ k ∈ range (n + 1),
      q.eval (k : ℝ) * ∏ i ∈ (range (n + 1)).erase k, (t - i) / ((k : ℝ) - i) := by
    intro t
    conv_lhs => rw [hint]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, nc_basis_eval]
  -- change of variables `x = h t + a`
  by_cases hab : a = b
  · subst hab
    simp [ncRule]
  have hh0 : h ≠ 0 := by
    rw [hh]; exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) hn'
  have hcv : ∫ t in (0 : ℝ)..n, p.eval (h * t + a) = h⁻¹ * ∫ x in a..b, p.eval x := by
    rw [intervalIntegral.integral_comp_mul_add (fun x => p.eval x) hh0, smul_eq_mul]
    congr 2
    · ring
    · rw [hh]; field_simp; ring
  have hI : ∫ x in a..b, p.eval x = h * ∫ t in (0 : ℝ)..n, q.eval t := by
    simp_rw [hqe]
    rw [hcv]
    field_simp
  rw [hI, intervalIntegral.integral_congr (fun t _ => hqt t),
    intervalIntegral.integral_finsetSum (fun k _ => by
      exact (continuous_const.mul (continuous_finsetProd _ fun i _ => by
        fun_prop)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [ncRule]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hqe, ncWeight, mul_comm, hh]
  congr 2
  ring

/-- HM, (14.18), p. 799 (Stoer and Bulirsch): for `n = 2` the Newton–Cotes weights are
`w₀ = 1/3`, `w₁ = 4/3`, `w₂ = 1/3`. -/
theorem simpson_weights : ncWeight 2 0 = 1 / 3 ∧ ncWeight 2 1 = 4 / 3 ∧ ncWeight 2 2 = 1 / 3 := by
  have r0 : (range (2 + 1)).erase 0 = {1, 2} := by decide
  have r1 : (range (2 + 1)).erase 1 = {0, 2} := by decide
  have r2 : (range (2 + 1)).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [ncWeight, r0]
    have e : ∀ t : ℝ, ∏ i ∈ ({1, 2} : Finset ℕ), (t - i) / (((0 : ℕ) : ℝ) - i) =
        t ^ 2 / 2 - 3 / 2 * t + 1 := by
      intro t; rw [prod_insert (by decide), prod_singleton]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_add 
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_sub 
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_div,
      integral_pow, intervalIntegral.integral_const_mul, integral_id]
    norm_num
  · rw [ncWeight, r1]
    have e : ∀ t : ℝ, ∏ i ∈ ({0, 2} : Finset ℕ), (t - i) / (((1 : ℕ) : ℝ) - i) =
        2 * t - t ^ 2 := by
      intro t; rw [prod_insert (by decide), prod_singleton]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub 
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    norm_num
  · rw [ncWeight, r2]
    have e : ∀ t : ℝ, ∏ i ∈ ({0, 1} : Finset ℕ), (t - i) / (((2 : ℕ) : ℝ) - i) =
        t ^ 2 / 2 - t / 2 := by
      intro t; rw [prod_insert (by decide), prod_singleton]; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub 
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_div,
      intervalIntegral.integral_div, integral_pow, integral_id]
    norm_num

/-- HM, (14.18), p. 799: the Newton–Cotes rule with `n = 2` is Simpson's rule
`(h/3)[f(a) + 4f(a + h) + f(b)]`, `h = (b − a)/2`. -/
theorem eq_14_18 (f : ℝ → ℝ) (a b : ℝ) :
    ncRule f a b 2 = (b - a) / 2 / 3 * (f a + 4 * f (a + (b - a) / 2) + f b) := by
  obtain ⟨w0, w1, w2⟩ := simpson_weights
  rw [ncRule]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, w0, w1, w2]
  push_cast
  have e : a + 2 * ((b - a) / 2) = b := by ring
  rw [e]
  ring_nf

/-- HM, p. 799 (Simpson's rule has degree three): Simpson's rule is exact for every polynomial of
degree `≤ 3`, one more than the Newton–Cotes guarantee of `eq_14_17`. -/
theorem eq_14_18_cubic (a b : ℝ) {p : ℝ[X]} (hp : p.natDegree < 4) :
    ∫ x in a..b, p.eval x =
      (b - a) / 2 / 3 * (p.eval a + 4 * p.eval (a + (b - a) / 2) + p.eval b) := by
  simp_rw [eval_eq_sum_range' hp]
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

end HM.DifferentiationIntegration
