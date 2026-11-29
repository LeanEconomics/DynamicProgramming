import HMFunctionApproximation.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import NumericalMethods.NQQuadrature
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort
import HMFunctionApproximation.Lagrange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import HMFunctionApproximation.Chebyshev
import NumericalMethods.NQChebyshev
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Pi
import NumericalMethods.NQHermite
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension
import HMFunctionApproximation.Hermite
import NumericalMethods.NIHermite
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Finite differences

HM, §14.2.1, pp. 792–796 and (14.11), p. 796. Difference formulas for first and second
derivatives derived from Taylor's theorem 13.3.1, the round-off trade-off and the step sizes
`h*` and `h**`, and the central-difference Jacobian and Hessian diagonal.

* (14.1)–(14.2): forward difference `D_FD f(x̄, h) = (f(x̄ + h) − f(x̄))/h` with error
  `f⁽²⁾(ξ) h/2` (`eq_14_1`, `eq_14_2`); the backward difference has error `−f⁽²⁾(ξ) h/2`
  (`fd_backward_error`).
* (14.3)–(14.4): central difference `D_CD f(x̄, h) = (f(x̄ + h) − f(x̄ − h))/(2h)`, error
  `(f⁽³⁾(ξ₁) + f⁽³⁾(ξ₂)) h²/12`, bounded by `M h²/6` when `|f⁽³⁾| ≤ M` (`eq_14_3`, `eq_14_4`,
  `eq_14_4_bound`).
* (14.5): second central difference, error `(f⁽³⁾(ξ₁) − f⁽³⁾(ξ₂)) h/6`, bounded by `M h/3`
  (`eq_14_5`, `eq_14_5_bound`); for `C⁴` functions the error is `O(h²)` (`eq_14_5_bound_C4`),
  sharper than the book's "first order".
* Round-off (p. 793): `E(δ, h) ≤ Ch + 2δ/h` with the corrected sign (`fd_roundoff_bound`); the
  printed numerator `f̃(x̄) − f̃(x̄ + h)` gives a false bound
  (`fd_roundoff_printed_counterexample`).
* (14.6): `h* = √(2δ/C)` is the unique minimiser of `Ch + 2δ/h` (`eq_14_6`).
* (14.7): for the central formula the error is at most `Ch²/2 + δ/h` (`eq_14_7_bound`), with
  `C = max |f⁽³⁾(ξ₁) + f⁽³⁾(ξ₂)|/6`, whose minimiser is `(δ/C)^{1/3}` (`eq_14_7`); the printed
  `h** = (2δ/C)^{1/3}` minimises the looser bound `Ch²/2 + 2δ/h` (`eq_14_7_printed`). For (14.5)
  the bound `Mh/3 + 4δ/h²` has a minimiser proportional to `δ^{1/3}`
  (`fd_second_roundoff_bound`, `fd_min_linear_inv_sq`). The minimisers exist
  (`fd_cube_root_exists`).
* (14.9)–(14.10): the central-difference Jacobian entry and its error (`eq_14_9`), the steps
  `h_j = h̄ max{|x_j|, 1}` (`eq_14_10`).
* (14.11): the Hessian diagonal by the second central difference (`eq_14_11`).

**Departures.** The book's `ξ ∈ [x̄, x̄ + h]` is sharpened to the open interval. Error constants
are stated as bounds `M` on `|f⁽ᵏ⁾|` over `[x̄ − h, x̄ + h]`. Perturbations `ē, e_h` are bounded
in absolute value (`|ē|, |e_h| ≤ δ`), which the printed `ē, e_h ≤ δ` intends.
-/

namespace HM.DifferentiationIntegration

open Finset Nat

/-- HM, (14.2), p. 792: the forward difference `(f(x̄ + h) − f(x̄))/h`. -/
noncomputable def dFD (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x + h) - f x) / h

/-- HM, p. 792: the backward difference `(f(x̄) − f(x̄ − h))/h`. -/
noncomputable def dBD (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f x - f (x - h)) / h

/-- HM, (14.4), p. 793: the central difference `(f(x̄ + h) − f(x̄ − h))/(2h)`. -/
noncomputable def dCD (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x + h) - f (x - h)) / (2 * h)

/-- HM, (14.5), p. 793: the second central difference `(f(x̄ + h) + f(x̄ − h) − 2f(x̄))/h²`. -/
noncomputable def dC2D (f : ℝ → ℝ) (x h : ℝ) : ℝ := (f (x + h) + f (x - h) - 2 * f x) / h ^ 2

/-- Taylor's theorem 13.3.1 for a globally `Cᵏ⁺¹` function, in the form used in §14.2. -/
theorem fd_taylor {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ (k + 1) f) (x : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    ∃ ξ ∈ Set.uIoo x (x + h), f (x + h) =
      (∑ i ∈ range (k + 1), iteratedDeriv i f x * h ^ i / i !) +
        iteratedDeriv (k + 1) f ξ * h ^ (k + 1) / (k + 1)! :=
  HM.FunctionApproximation.theorem_13_3_1 isOpen_univ hf.contDiffOn hh (Set.subset_univ _)

/-- HM, (14.1), p. 792: for `f ∈ C²` and `h > 0` there is `ξ ∈ (x̄, x̄ + h)` with
`f(x̄ + h) = f(x̄) + f′(x̄)h + f⁽²⁾(ξ)h²/2`. -/
theorem eq_14_1 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo x (x + h),
      f (x + h) = f x + deriv f x * h + iteratedDeriv 2 f ξ * h ^ 2 / 2 := by
  obtain ⟨ξ, hξ, e⟩ := fd_taylor (k := 1) hf x hh.ne'
  rw [Set.uIoo_of_lt (by linarith)] at hξ
  refine ⟨ξ, hξ, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one] at e
  norm_num at e
  linarith

/-- HM, (14.2), p. 792: the forward-difference error is `f⁽²⁾(ξ) h/2` for some `ξ ∈ (x̄, x̄ + h)`:
the error is of first order. -/
theorem eq_14_2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo x (x + h), dFD f x h - deriv f x = iteratedDeriv 2 f ξ / 2 * h := by
  obtain ⟨ξ, hξ, e⟩ := eq_14_1 hf x hh
  refine ⟨ξ, hξ, ?_⟩
  rw [dFD, e]
  field_simp
  ring

/-- HM, p. 792: the backward-difference error is `−f⁽²⁾(ξ) h/2` for some `ξ ∈ (x̄ − h, x̄)`. -/
theorem fd_backward_error {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ ∈ Set.Ioo (x - h) x, dBD f x h - deriv f x = -(iteratedDeriv 2 f ξ / 2 * h) := by
  obtain ⟨ξ, hξ, e⟩ := fd_taylor (k := 1) hf x (h := -h) (by linarith)
  rw [Set.uIoo_of_gt (by linarith), ← sub_eq_add_neg] at hξ
  refine ⟨ξ, hξ, ?_⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one, ← sub_eq_add_neg] at e
  norm_num at e
  rw [dBD, e]
  field_simp
  ring

/-- HM, (14.3a)–(14.3b), p. 792: for `f ∈ C³` and `h > 0` there are `ξ₁ ∈ (x̄, x̄ + h)` and
`ξ₂ ∈ (x̄ − h, x̄)` with the two third-order Taylor expansions. -/
theorem eq_14_3 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ₁ ∈ Set.Ioo x (x + h), ∃ ξ₂ ∈ Set.Ioo (x - h) x,
      f (x + h) = f x + deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 +
        iteratedDeriv 3 f ξ₁ * h ^ 3 / 6 ∧
      f (x - h) = f x - deriv f x * h + iteratedDeriv 2 f x * h ^ 2 / 2 -
        iteratedDeriv 3 f ξ₂ * h ^ 3 / 6 := by
  obtain ⟨ξ₁, h1, e1⟩ := fd_taylor (k := 2) hf x hh.ne'
  obtain ⟨ξ₂, h2, e2⟩ := fd_taylor (k := 2) hf x (h := -h) (by linarith)
  rw [Set.uIoo_of_lt (by linarith)] at h1
  rw [Set.uIoo_of_gt (by linarith), ← sub_eq_add_neg] at h2
  refine ⟨ξ₁, h1, ξ₂, h2, ?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one] at e1
    norm_num at e1
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
      iteratedDeriv_one, ← sub_eq_add_neg] at e2
    norm_num at e2
    linarith

/-- HM, (14.4), p. 793: the central-difference error is
`(f⁽³⁾(ξ₁) + f⁽³⁾(ξ₂)) h²/12`, `ξ₁ ∈ (x̄, x̄ + h)`, `ξ₂ ∈ (x̄ − h, x̄)`: second order. -/
theorem eq_14_4 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ₁ ∈ Set.Ioo x (x + h), ∃ ξ₂ ∈ Set.Ioo (x - h) x,
      dCD f x h - deriv f x = (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) / 12 * h ^ 2 := by
  obtain ⟨ξ₁, h1, ξ₂, h2, e1, e2⟩ := eq_14_3 hf x hh
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  rw [dCD, e1, e2]
  field_simp
  ring

/-- HM, (14.4), p. 793 (error bound): if `|f⁽³⁾| ≤ M` on `[x̄ − h, x̄ + h]` then
`|D_CD f(x̄, h) − f′(x̄)| ≤ M h²/6`. -/
theorem eq_14_4_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M) :
    |dCD f x h - deriv f x| ≤ M * h ^ 2 / 6 := by
  obtain ⟨ξ₁, h1, ξ₂, h2, e⟩ := eq_14_4 hf x hh
  have b1 := hM ξ₁ ⟨by linarith [h1.1], h1.2.le⟩
  have b2 := hM ξ₂ ⟨h2.1.le, by linarith [h2.2]⟩
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  have hh2 : 0 < h ^ 2 := by positivity
  calc |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| / 12 * h ^ 2 ≤ 2 * M / 12 * h ^ 2 := by
        gcongr
    _ = M * h ^ 2 / 6 := by ring

/-- HM, (14.5), p. 793: the second central difference has error
`(f⁽³⁾(ξ₁) − f⁽³⁾(ξ₂)) h/6`. -/
theorem eq_14_5 {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ ξ₁ ∈ Set.Ioo x (x + h), ∃ ξ₂ ∈ Set.Ioo (x - h) x,
      dC2D f x h - iteratedDeriv 2 f x = (iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂) / 6 * h := by
  obtain ⟨ξ₁, h1, ξ₂, h2, e1, e2⟩ := eq_14_3 hf x hh
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  rw [dC2D, e1, e2]
  field_simp
  ring

/-- HM, (14.5), p. 793: "the approximation error is bounded by `Ch`": if `|f⁽³⁾| ≤ M` on
`[x̄ − h, x̄ + h]` then `|D_C2D f(x̄, h) − f″(x̄)| ≤ M h/3`. -/
theorem eq_14_5_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M) :
    |dC2D f x h - iteratedDeriv 2 f x| ≤ M * h / 3 := by
  obtain ⟨ξ₁, h1, ξ₂, h2, e⟩ := eq_14_5 hf x hh
  have b1 := hM ξ₁ ⟨by linarith [h1.1], h1.2.le⟩
  have b2 := hM ξ₂ ⟨h2.1.le, by linarith [h2.2]⟩
  rw [e, abs_mul, abs_of_pos hh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have : |iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂| ≤ 2 * M :=
    (abs_sub _ _).trans (by linarith)
  calc |iteratedDeriv 3 f ξ₁ - iteratedDeriv 3 f ξ₂| / 6 * h ≤ 2 * M / 6 * h := by gcongr
    _ = M * h / 3 := by ring

/-- HM, (14.5), p. 793, sharpened: for `f ∈ C⁴` with `|f⁽⁴⁾| ≤ M` on `[x̄ − h, x̄ + h]`, the second
central difference has error at most `M h²/12`, i.e. it is of second order. -/
theorem eq_14_5_bound_C4 {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 4 f t| ≤ M) :
    |dC2D f x h - iteratedDeriv 2 f x| ≤ M * h ^ 2 / 12 := by
  obtain ⟨ξ₁, h1, e1⟩ := fd_taylor (k := 3) hf x hh.ne'
  obtain ⟨ξ₂, h2, e2⟩ := fd_taylor (k := 3) hf x (h := -h) (by linarith)
  rw [Set.uIoo_of_lt (by linarith)] at h1
  rw [Set.uIoo_of_gt (by linarith), ← sub_eq_add_neg] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one] at e1 e2
  rw [← sub_eq_add_neg] at e2
  norm_num at e1 e2
  have b1 := hM ξ₁ ⟨by linarith [h1.1], h1.2.le⟩
  have b2 := hM ξ₂ ⟨h2.1.le, by linarith [h2.2]⟩
  have e : dC2D f x h - iteratedDeriv 2 f x =
      (iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂) / 24 * h ^ 2 := by
    rw [dC2D, e1, e2]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have : |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  have hh2 : 0 < h ^ 2 := by positivity
  calc |iteratedDeriv 4 f ξ₁ + iteratedDeriv 4 f ξ₂| / 24 * h ^ 2 ≤ 2 * M / 24 * h ^ 2 := by
        gcongr
    _ = M * h ^ 2 / 12 := by ring

/-- HM, p. 793 (round-off, corrected sign): with computed values `f̃(x̄) = f(x̄) + ē` and
`f̃(x̄ + h) = f(x̄ + h) + e_h`, `|ē|, |e_h| ≤ δ`, and `|f⁽²⁾|/2 ≤ C` on `[x̄, x̄ + h]`,
`E(δ, h) = |f′(x̄) − (f̃(x̄ + h) − f̃(x̄))/h| ≤ Ch + 2δ/h`. -/
theorem fd_roundoff_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) {h C δ e₀ e₁ : ℝ}
    (hh : 0 < h) (hC : ∀ t ∈ Set.Icc x (x + h), |iteratedDeriv 2 f t| / 2 ≤ C)
    (he₀ : |e₀| ≤ δ) (he₁ : |e₁| ≤ δ) :
    |deriv f x - ((f (x + h) + e₁) - (f x + e₀)) / h| ≤ C * h + 2 * δ / h := by
  obtain ⟨ξ, hξ, e⟩ := eq_14_2 hf x hh
  have hb := hC ξ ⟨hξ.1.le, hξ.2.le⟩
  have split : deriv f x - ((f (x + h) + e₁) - (f x + e₀)) / h =
      -(dFD f x h - deriv f x) - (e₁ - e₀) / h := by
    rw [dFD]; field_simp; ring
  rw [split]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg, e, abs_mul, abs_of_pos hh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hb hh.le
  · rw [abs_div, abs_of_pos hh]
    have : |e₁ - e₀| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
    exact div_le_div_of_nonneg_right this hh.le

/-- HM, p. 793, as printed: with the numerator `f̃(x̄) − f̃(x̄ + h)` the bound
`|f′(x̄) − (f̃(x̄) − f̃(x̄ + h))/h| ≤ Ch + 2δ/h` fails: for `f(x) = x`, exact values (`δ = 0`) and
`C = 0` the left side is `2`. -/
theorem fd_roundoff_printed_counterexample :
    ¬ ∀ h : ℝ, 0 < h →
      |deriv (fun x : ℝ => x) 0 - (((0 : ℝ) + 0) - ((0 + h) + 0)) / h| ≤ 0 * h + 2 * 0 / h := by
  intro H
  have := H 1 one_pos
  simp only [deriv_id''] at this
  norm_num at this

/-- HM, (14.6), p. 794: for `C, δ > 0` the bound `E(h) = Ch + 2δ/h` is minimised over `h > 0`
exactly at `h* = √(2δ/C)`. -/
theorem eq_14_6 {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) {h : ℝ} (hh : 0 < h) :
    C * √(2 * δ / C) + 2 * δ / √(2 * δ / C) ≤ C * h + 2 * δ / h ∧
      (C * √(2 * δ / C) + 2 * δ / √(2 * δ / C) = C * h + 2 * δ / h → h = √(2 * δ / C)) := by
  set s := √(2 * δ / C) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * δ / C := Real.sq_sqrt (by positivity)
  have h2δ : 2 * δ = C * s ^ 2 := by rw [hs2]; field_simp
  have key : C * h + 2 * δ / h - (C * s + 2 * δ / s) = C * (h - s) ^ 2 / h := by
    rw [h2δ]; field_simp; ring
  constructor
  · have : 0 ≤ C * (h - s) ^ 2 / h := by positivity
    linarith
  · intro heq
    have h0 : C * (h - s) ^ 2 / h = 0 := by rw [← key]; linarith
    rcases div_eq_zero_iff.mp h0 with h1 | h1
    · have := (mul_eq_zero.mp h1).resolve_left hC.ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    · linarith

/-- The minimiser of `A h² + B/h` over `h > 0` (`A, B > 0`): `h₀ > 0` with `h₀³ = B/(2A)`. -/
theorem fd_min_sq_inv {A B h₀ : ℝ} (hA : 0 < A) (hh₀ : 0 < h₀) (h3 : h₀ ^ 3 = B / (2 * A))
    {h : ℝ} (hh : 0 < h) : A * h₀ ^ 2 + B / h₀ ≤ A * h ^ 2 + B / h ∧
      (A * h₀ ^ 2 + B / h₀ = A * h ^ 2 + B / h → h = h₀) := by
  have hB : B = 2 * A * h₀ ^ 3 := by rw [h3]; field_simp
  have key : A * h ^ 2 + B / h - (A * h₀ ^ 2 + B / h₀) = A * (h - h₀) ^ 2 * (h + 2 * h₀) / h := by
    rw [hB]; field_simp; ring
  constructor
  · have : 0 ≤ A * (h - h₀) ^ 2 * (h + 2 * h₀) / h := by positivity
    linarith
  · intro heq
    have h0 : A * (h - h₀) ^ 2 * (h + 2 * h₀) / h = 0 := by rw [← key]; linarith
    have hpos : 0 < A * (h + 2 * h₀) := by positivity
    have : (h - h₀) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp h0 with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 hA.ne'
          · exact h3
        · linarith
      · linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith

/-- The minimiser of `A h + B/h²` over `h > 0` (`A, B > 0`): `h₀ > 0` with `h₀³ = 2B/A`. -/
theorem fd_min_linear_inv_sq {A B h₀ : ℝ} (hA : 0 < A) (hh₀ : 0 < h₀) (h3 : h₀ ^ 3 = 2 * B / A)
    {h : ℝ} (hh : 0 < h) : A * h₀ + B / h₀ ^ 2 ≤ A * h + B / h ^ 2 := by
  have hB : B = A * h₀ ^ 3 / 2 := by rw [h3]; field_simp
  have key : A * h + B / h ^ 2 - (A * h₀ + B / h₀ ^ 2) =
      A * (h - h₀) ^ 2 * (2 * h + h₀) / (2 * h ^ 2) := by
    rw [hB]; field_simp; ring
  have : 0 ≤ A * (h - h₀) ^ 2 * (2 * h + h₀) / (2 * h ^ 2) := by positivity
  linarith

/-- The cube roots used for `h**` exist: every `c > 0` has a positive `h₀` with `h₀³ = c`. -/
theorem fd_cube_root_exists {c : ℝ} (hc : 0 < c) : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ^ 3 = c :=
  ⟨c ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hc _,
    Real.rpow_inv_natCast_pow hc.le (by norm_num)⟩

/-- HM, (14.7), p. 794 (round-off for the central difference): with `|ẽ₊|, |ẽ₋| ≤ δ` and
`|f⁽³⁾| ≤ M` on `[x̄ − h, x̄ + h]`, the computed central difference has total error at most
`Ch²/2 + δ/h` with `C = M/3 ≥ max |f⁽³⁾(ξ₁) + f⁽³⁾(ξ₂)|/6`. -/
theorem eq_14_7_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) {h M δ ep em : ℝ}
    (hh : 0 < h) (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M)
    (hep : |ep| ≤ δ) (hem : |em| ≤ δ) :
    |deriv f x - ((f (x + h) + ep) - (f (x - h) + em)) / (2 * h)| ≤
      (M / 3) * h ^ 2 / 2 + δ / h := by
  have hb := eq_14_4_bound hf x hh hM
  have split : deriv f x - ((f (x + h) + ep) - (f (x - h) + em)) / (2 * h) =
      -(dCD f x h - deriv f x) - (ep - em) / (2 * h) := by
    rw [dCD]; field_simp; ring
  rw [split]
  refine (abs_sub _ _).trans ?_
  have h2 : |(ep - em) / (2 * h)| ≤ δ / h := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
    have : |ep - em| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
    calc |ep - em| / (2 * h) ≤ 2 * δ / (2 * h) := div_le_div_of_nonneg_right this (by positivity)
      _ = δ / h := by field_simp
  rw [abs_neg]
  have : M * h ^ 2 / 6 = M / 3 * h ^ 2 / 2 := by ring
  linarith

/-- HM, (14.7), p. 794 (corrected): the sharp bound `Ch²/2 + δ/h` of `eq_14_7_bound` is
minimised over `h > 0` at `h** = (δ/C)^{1/3}`. -/
theorem eq_14_7 {C δ h₀ : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀) (h3 : h₀ ^ 3 = δ / C) {h : ℝ}
    (hh : 0 < h) : C / 2 * h₀ ^ 2 + δ / h₀ ≤ C / 2 * h ^ 2 + δ / h :=
  (fd_min_sq_inv (by positivity) hh₀ (by rw [h3]; field_simp) hh).1

/-- HM, (14.7), p. 794, as printed: `h** = (2δ/C)^{1/3}` minimises `Ch²/2 + 2δ/h`, i.e. the bound
with the round-off term `2δ/h` of the forward formula; it is not the minimiser of the sharp bound
`Ch²/2 + δ/h` (`eq_14_7`). Both steps are proportional to `δ^{1/3}`. -/
theorem eq_14_7_printed {C δ h₀ : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀) (h3 : h₀ ^ 3 = 2 * δ / C)
    {h : ℝ} (hh : 0 < h) : C / 2 * h₀ ^ 2 + 2 * δ / h₀ ≤ C / 2 * h ^ 2 + 2 * δ / h :=
  (fd_min_sq_inv (by positivity) hh₀ (by rw [h3]; field_simp) hh).1

/-- HM, p. 794 (round-off for (14.5)): with `|ẽ₊|, |ẽ₋|, |ē| ≤ δ` and `|f⁽³⁾| ≤ M` on
`[x̄ − h, x̄ + h]`, the computed second central difference has error at most `Mh/3 + 4δ/h²`;
its minimiser `h₀³ = 24δ/M` is proportional to `δ^{1/3}` (`fd_min_linear_inv_sq`). -/
theorem fd_second_roundoff_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ)
    {h M δ ep em e₀ : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (x - h) (x + h), |iteratedDeriv 3 f t| ≤ M)
    (hep : |ep| ≤ δ) (hem : |em| ≤ δ) (he₀ : |e₀| ≤ δ) :
    |iteratedDeriv 2 f x - ((f (x + h) + ep) + (f (x - h) + em) - 2 * (f x + e₀)) / h ^ 2| ≤
      M * h / 3 + 4 * δ / h ^ 2 := by
  have hb := eq_14_5_bound hf x hh hM
  have split : iteratedDeriv 2 f x - ((f (x + h) + ep) + (f (x - h) + em) - 2 * (f x + e₀)) /
      h ^ 2 = -(dC2D f x h - iteratedDeriv 2 f x) - (ep + em - 2 * e₀) / h ^ 2 := by
    rw [dC2D]; field_simp; ring
  rw [split]
  refine (abs_sub _ _).trans ?_
  have h2 : |(ep + em - 2 * e₀) / h ^ 2| ≤ 4 * δ / h ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2)]
    have : |ep + em - 2 * e₀| ≤ 4 * δ := by
      refine (abs_sub _ _).trans ?_
      have := abs_add_le ep em
      rw [abs_mul, abs_two]
      linarith
    exact div_le_div_of_nonneg_right this (by positivity)
  rw [abs_neg]
  linarith

/-- The line `t ↦ F(x̄ + t eⱼ)` has derivative `∂F/∂xⱼ(x̄)` at `0`. -/
theorem fd_deriv_line {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (x : Fin n → ℝ)
    (j : Fin n) :
    deriv (fun t : ℝ => F (x + t • Pi.single j 1)) 0 = fderiv ℝ F x (Pi.single j 1) := by
  have h := HM.FunctionApproximation.taylor_iteratedDeriv_line isOpen_univ hF.contDiffOn x
    (Pi.single j 1) (t := 0) (Set.mem_univ _) (j := 1) le_rfl
  rw [iteratedDeriv_one, zero_smul, add_zero] at h
  rw [h, iteratedFDeriv_one_apply]

/-- HM, (14.9), p. 795: the central-difference approximation of the Jacobian entry
`∂fⁱ(x̄)/∂xⱼ`: if `f ∈ C³` and the line `g(t) = fⁱ(x̄ + t eⱼ)` has `|g⁽³⁾| ≤ M` on `[−h, h]`, then
`|(fⁱ(x̄ + eⱼh) − fⁱ(x̄ − eⱼh))/(2h) − J(f)(x̄)ᵢⱼ| ≤ M h²/6`. -/
theorem eq_14_9 {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} (hf : ContDiff ℝ 3 f)
    (x : Fin n → ℝ) (i : Fin m) (j : Fin n) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (-h) h,
      |iteratedDeriv 3 (fun s : ℝ => f (x + s • Pi.single j 1) i) t| ≤ M) :
    |(f (x + h • Pi.single j 1) i - f (x - h • Pi.single j 1) i) / (2 * h) -
        HM.FunctionApproximation.jacobian f x i j| ≤ M * h ^ 2 / 6 := by
  have hfi : ContDiff ℝ 3 (fun y => f y i) := (contDiff_apply ℝ ℝ i).comp hf
  set g : ℝ → ℝ := fun s => f (x + s • Pi.single j 1) i with hg
  have hgc : ContDiff ℝ 3 g :=
    hfi.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hb := eq_14_4_bound hgc 0 hh (by simpa using hM)
  rw [HM.FunctionApproximation.eq_13_10_entry (hf.differentiable (by norm_num) x),
    ← fd_deriv_line (hfi.of_le (by norm_num)) x j]
  have e1 : g (0 + h) = f (x + h • Pi.single j 1) i := by simp [hg]
  have e2 : g (0 - h) = f (x - h • Pi.single j 1) i := by
    simp only [hg, zero_sub, neg_smul, ← sub_eq_add_neg]
  rw [dCD, e1, e2] at hb
  exact hb

/-- HM, (14.10), p. 796: the steps `hⱼ = h̄ max{|xⱼ|, 1}` are positive and at least `h̄`. -/
theorem eq_14_10 {n : ℕ} (x : Fin n → ℝ) {hbar : ℝ} (hb : 0 < hbar) (j : Fin n) :
    0 < hbar * max |x j| 1 ∧ hbar ≤ hbar * max |x j| 1 :=
  ⟨mul_pos hb (lt_max_of_lt_right one_pos),
    le_mul_of_one_le_right hb.le (le_max_right _ _)⟩

/-- HM, (14.11), p. 796: the diagonal Hessian entry by the second central difference: if the line
`g(t) = f(x̄ + t eᵢ)` has `|g⁽³⁾| ≤ M` on `[−hᵢ, hᵢ]` then
`|(f(x̄ + eᵢhᵢ) + f(x̄ − eᵢhᵢ) − 2f(x̄))/hᵢ² − g″(0)| ≤ M hᵢ/3`, where
`g″(0) = D²f(x̄)(eᵢ, eᵢ) = ∂²f(x̄)/∂xᵢ∂xᵢ`. -/
theorem eq_14_11 {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 3 f) (x : Fin n → ℝ)
    (i : Fin n) {h M : ℝ} (hh : 0 < h)
    (hM : ∀ t ∈ Set.Icc (-h) h, |iteratedDeriv 3 (fun s : ℝ => f (x + s • Pi.single i 1)) t| ≤ M) :
    |(f (x + h • Pi.single i 1) + f (x - h • Pi.single i 1) - 2 * f x) / h ^ 2 -
        iteratedFDeriv ℝ 2 f x (fun _ => Pi.single i 1)| ≤ M * h / 3 := by
  set g : ℝ → ℝ := fun s => f (x + s • Pi.single i 1) with hg
  have hgc : ContDiff ℝ 3 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hb := eq_14_5_bound hgc 0 hh (by simpa using hM)
  have hd := HM.FunctionApproximation.taylor_iteratedDeriv_line isOpen_univ hf.contDiffOn x
    (Pi.single i 1) (t := 0) (Set.mem_univ _) (j := 2) (by norm_num)
  rw [zero_smul, add_zero] at hd
  rw [← hd]
  have e1 : g (0 + h) = f (x + h • Pi.single i 1) := by simp [hg]
  have e2 : g (0 - h) = f (x - h • Pi.single i 1) := by
    simp only [hg, zero_sub, neg_smul, ← sub_eq_add_neg]
  have e0 : g 0 = f x := by simp [hg]
  rw [dC2D, e1, e2, e0] at hb
  exact hb

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Richardson's extrapolation

HM, §14.2.1, pp. 794–795: (14.8) and Algorithm 14.2.1.

A formula `D(h)` approximates `D̄` to order `k` in the variable `h^q` (`q = 1` in (14.8), `q = 2`
for the central difference) when `D(h) − D̄ = ∑_{j ≤ N} cⱼ h^{q(k + j)} + R(h)` with
`|R(h)| ≤ M h^{q(k + N + 1)}` for `0 < h ≤ h₀`. The extrapolation
`D_{k+1}(h) = D(h/2) + (D(h/2) − D(h))/(2^{qk} − 1)` (`richStep`) kills the leading term:

* `eq_14_8`: `D_{k+1}` has an expansion of order `k + 1` with the coefficients `richCoef` and an
  explicit remainder constant;
* `eq_14_8_coeffs`: for `q = 1` the two leading coefficients are `−c₂/(2(2ᵏ − 1))` and
  `−3c₃/(4(2ᵏ − 1))`, as printed in the book's error formula (the book's `c₁, c₂, c₃` are our
  `c 0, c 1, c 2`);
* `algorithm_14_2_1`: the columns of the table of Algorithm 14.2.1 (`richCol`) have order
  `k + j` after `j` extrapolations (by induction, as the book suggests), so `a_{1,k+1}` has order
  `k + 1` for a first-order `D`; the even-power variant with `4ʲ − 1` is the case `q = 2`;
* `algorithm_14_2_1_table`: the table entries `a_{i,j} = richCol j (h/2^{i−1})` obey Step 3.

**Departures.** The book writes the expansion as an infinite series
`c₁hᵏ + c₂hᵏ⁺¹ + c₃hᵏ⁺³ + …`; we use a finite expansion with a bounded remainder (no
convergence of the series is needed), and the printed exponent `k + 3` is `k + 2` (the book's
own error formula uses `hᵏ⁺²`). The relative-error stopping rule after Step 3 is a heuristic
with no claim attached and is not formalised.
-/

namespace HM.DifferentiationIntegration

open Finset

/-- HM, (14.8), p. 794: one Richardson step `D(h/2) + (D(h/2) − D(h))/(r − 1)` with ratio
`r = 2^{qk}`. -/
noncomputable def richStep (D : ℝ → ℝ) (r h : ℝ) : ℝ := D (h / 2) + (D (h / 2) - D h) / (r - 1)

/-- HM, p. 794: the coefficients of the extrapolated expansion,
`c′ⱼ = c_{j+1} (2^{−q(j+1)} − 1)/(2^{qk} − 1)`. -/
noncomputable def richCoef (c : ℕ → ℝ) (q k j : ℕ) : ℝ :=
  c (j + 1) * (((2 : ℝ) ^ (q * (j + 1)))⁻¹ - 1) / (2 ^ (q * k) - 1)

/-- HM, (14.8), p. 794: if `D(h) − D̄ = ∑_{j ≤ N} cⱼ h^{q(k+j)} + R(h)` with
`|R(h)| ≤ M h^{q(k+N+1)}` on `(0, h₀]` (`q, k ≥ 1`), then the extrapolation with `r = 2^{qk}`
satisfies `D_{k+1}(h) − D̄ = ∑_{j < N} c′ⱼ h^{q(k+1+j)} + R′(h)` with
`|R′(h)| ≤ M (2^{−q(N+1)} + 1)/(2^{qk} − 1) · h^{q(k+N+1)}`: the order rises from `k` to `k + 1`. -/
theorem eq_14_8 {D : ℝ → ℝ} {Dbar M h₀ : ℝ} {c : ℕ → ℝ} {q k N : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hexp : ∀ h ∈ Set.Ioc 0 h₀,
      |D h - Dbar - ∑ j ∈ range (N + 1), c j * h ^ (q * (k + j))| ≤ M * h ^ (q * (k + N + 1))) :
    ∀ h ∈ Set.Ioc 0 h₀,
      |richStep D (2 ^ (q * k)) h - Dbar - ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j))|
        ≤ M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) / (2 ^ (q * k) - 1) * h ^ (q * (k + N + 1)) := by
  intro h hh
  have hh2 : h / 2 ∈ Set.Ioc 0 h₀ := ⟨by linarith [hh.1], by linarith [hh.1, hh.2]⟩
  set r : ℝ := 2 ^ (q * k) with hr
  have hr1 : 1 < r := one_lt_pow₀ (by norm_num) (Nat.mul_ne_zero hq.ne' hk.ne')
  have hr0 : 0 < r - 1 := by linarith
  set E : ℝ → ℝ := fun t => D t - Dbar - ∑ j ∈ range (N + 1), c j * t ^ (q * (k + j)) with hE
  have hsplit : richStep D r h - Dbar -
      ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j)) =
        (r * E (h / 2) - E h) / (r - 1) := by
    have hterm : ∀ j : ℕ, r * (h / 2) ^ (q * (k + j)) =
        h ^ (q * (k + j)) * (((2 : ℝ) ^ (q * j))⁻¹) := by
      intro j
      rw [hr, div_pow, show q * (k + j) = q * k + q * j by ring, pow_add, pow_add]
      field_simp
    have hsum : ∑ j ∈ range (N + 1), c j * (r * (h / 2) ^ (q * (k + j)) - h ^ (q * (k + j))) =
        (r - 1) * ∑ j ∈ range N, richCoef c q k j * h ^ (q * (k + 1 + j)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have h0 : c 0 * (r * (h / 2) ^ (q * (k + 0)) - h ^ (q * (k + 0))) = 0 := by
        rw [hterm 0]; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hterm (j + 1), richCoef, ← hr, show k + 1 + j = k + (j + 1) by ring]
      field_simp [hr0.ne']
    have hs : ∑ j ∈ range (N + 1), c j * (r * (h / 2) ^ (q * (k + j)) - h ^ (q * (k + j))) =
        r * ∑ j ∈ range (N + 1), c j * (h / 2) ^ (q * (k + j)) -
          ∑ j ∈ range (N + 1), c j * h ^ (q * (k + j)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hQ : (D (h / 2) - D h) / (r - 1) * (r - 1) = D (h / 2) - D h :=
      div_mul_cancel₀ _ hr0.ne'
    simp only [hE, richStep]
    rw [eq_div_iff hr0.ne']
    linear_combination hQ + hsum - hs
  rw [hsplit, abs_div, abs_of_pos hr0]
  have b1 := hexp (h / 2) hh2
  have b2 := hexp h hh
  have hrE : |r * E (h / 2) - E h| ≤
      M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) := by
    have e1 : r * (h / 2) ^ (q * (k + N + 1)) =
        h ^ (q * (k + N + 1)) * ((2 : ℝ) ^ (q * (N + 1)))⁻¹ := by
      rw [hr, div_pow, show q * (k + N + 1) = q * k + q * (N + 1) by ring, pow_add, pow_add]
      field_simp
    calc |r * E (h / 2) - E h| ≤ |r * E (h / 2)| + |E h| := abs_sub _ _
      _ = r * |E (h / 2)| + |E h| := by rw [abs_mul, abs_of_pos (by linarith)]
      _ ≤ r * (M * (h / 2) ^ (q * (k + N + 1))) + M * h ^ (q * (k + N + 1)) := by
          gcongr
      _ = M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) := by
          rw [mul_left_comm, e1]; ring
  calc |r * E (h / 2) - E h| / (r - 1)
      ≤ M * (((2 : ℝ) ^ (q * (N + 1)))⁻¹ + 1) * h ^ (q * (k + N + 1)) / (r - 1) :=
        div_le_div_of_nonneg_right hrE hr0.le
    _ = _ := by ring

/-- HM, p. 794: for `q = 1` the leading coefficients of `D_{k+1} − D̄` are
`−c₂/(2(2ᵏ − 1))` (at `hᵏ⁺¹`) and `−3c₃/(4(2ᵏ − 1))` (at `hᵏ⁺²`). -/
theorem eq_14_8_coeffs (c : ℕ → ℝ) (k : ℕ) :
    richCoef c 1 k 0 = -c 1 / (2 * (2 ^ k - 1)) ∧
      richCoef c 1 k 1 = -(3 * c 2) / (4 * (2 ^ k - 1)) := by
  constructor
  · rw [richCoef, show ((2 : ℝ) ^ (1 * (0 + 1)))⁻¹ - 1 = -1 / 2 by norm_num,
      div_mul_eq_div_div, one_mul]
    congr 1
    ring
  · rw [richCoef, show ((2 : ℝ) ^ (1 * (1 + 1)))⁻¹ - 1 = -3 / 4 by norm_num,
      div_mul_eq_div_div, one_mul]
    congr 1
    ring

/-- HM, Algorithm 14.2.1, p. 795: column `j` of the extrapolation table, as a function of the
step: `richCol 0 = D` and `richCol (j + 1) h = richCol j (h/2) + (richCol j (h/2) − richCol j h)/
(2^{q(k+j)} − 1)` (the book: `k = q = 1`, divisor `2ʲ − 1`; the even-power variant `q = 2`,
divisor `4ʲ − 1`). -/
noncomputable def richCol (D : ℝ → ℝ) (q k : ℕ) : ℕ → ℝ → ℝ
  | 0 => D
  | j + 1 => fun h => richStep (richCol D q k j) (2 ^ (q * (k + j))) h

/-- HM, Algorithm 14.2.1, Steps 2–3, p. 795: the entries `a_{i,j} = richCol (j−1) (h/2^{i−1})`
(here 0-based: `a i j = richCol j (h/2^i)`) satisfy the recursion of Step 3,
`a_{i,j+1} = a_{i+1,j} + (a_{i+1,j} − a_{i,j})/(2^{q(k+j)} − 1)`, and `a_{i,0} = D(h/2^i)`. -/
theorem algorithm_14_2_1_table (D : ℝ → ℝ) (q k i j : ℕ) (h : ℝ) :
    richCol D q k 0 (h / 2 ^ i) = D (h / 2 ^ i) ∧
      richCol D q k (j + 1) (h / 2 ^ i) = richCol D q k j (h / 2 ^ (i + 1)) +
        (richCol D q k j (h / 2 ^ (i + 1)) - richCol D q k j (h / 2 ^ i)) /
          (2 ^ (q * (k + j)) - 1) := by
  refine ⟨rfl, ?_⟩
  have e : h / 2 ^ i / 2 = h / 2 ^ (i + 1) := by rw [pow_succ, div_div]
  simp only [richCol, richStep, e]

/-- HM, Algorithm 14.2.1, p. 795 (the order claim, by induction over the columns): if `D` has an
expansion of order `k` in `h^q` with `N + j + 1` terms and remainder `O(h^{q(k+N+j+1)})` on
`(0, h₀]`, then column `j` has an expansion of order `k + j` with `N + 1` terms and a remainder of
the same order. With `k = q = 1` the returned `a_{1,k+1}` has order `k + 1`; with `q = 2` (the
central difference, divisor `4ʲ − 1`) it has order `2(k + 1)` in `h`. -/
theorem algorithm_14_2_1 {D : ℝ → ℝ} {Dbar h₀ : ℝ} {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    ∀ j N : ℕ, ∀ (c : ℕ → ℝ) (M : ℝ), (∀ h ∈ Set.Ioc 0 h₀,
      |D h - Dbar - ∑ l ∈ range (N + j + 1), c l * h ^ (q * (k + l))| ≤
        M * h ^ (q * (k + N + j + 1))) →
    ∃ (c' : ℕ → ℝ) (M' : ℝ), ∀ h ∈ Set.Ioc 0 h₀,
      |richCol D q k j h - Dbar - ∑ l ∈ range (N + 1), c' l * h ^ (q * (k + j + l))| ≤
        M' * h ^ (q * (k + N + j + 1)) := by
  intro j
  induction j with
  | zero =>
    intro N c M hD
    exact ⟨c, M, fun h hh => by simpa [richCol] using hD h hh⟩
  | succ j ih =>
    intro N c M hD
    obtain ⟨c', M', hc'⟩ := ih (N + 1) c M (by
      intro h hh
      have := hD h hh
      rw [show N + (j + 1) + 1 = N + 1 + j + 1 by ring,
        show k + N + (j + 1) + 1 = k + (N + 1) + j + 1 by ring] at this
      exact this)
    have hstep := eq_14_8 (D := richCol D q k j) (k := k + j) (N := N + 1) (c := c') (M := M') hq
      (by omega) (by
        intro h hh
        have := hc' h hh
        rw [show k + (N + 1) + j + 1 = k + j + (N + 1) + 1 by ring] at this
        exact this)
    refine ⟨richCoef c' q (k + j), M' * (((2 : ℝ) ^ (q * (N + 1 + 1)))⁻¹ + 1) /
      (2 ^ (q * (k + j)) - 1), fun h hh => ?_⟩
    have := hstep h hh
    have e1 : ∀ l, k + j + 1 + l = k + (j + 1) + l := fun l => by ring
    have e2 : k + j + (N + 1) + 1 = k + N + (j + 1) + 1 := by ring
    simp only [e1, e2] at this
    exact this

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The four-point formula for mixed partial derivatives

HM, §14.2.2, pp. 796–797, (14.12)–(14.14). For `f : ℝⁿ → ℝ` of class `C⁴`, `i ≠ j`, steps
`hᵢ, hⱼ > 0`, write `v = eᵢhᵢ + eⱼhⱼ` and `w = −eᵢhᵢ + eⱼhⱼ`.

* `mp_even_part`: for a `C⁴` function `g` of one variable,
  `g(1) + g(−1) = 2g(0) + g″(0) + R` with `|R| ≤ M/12` when `|g⁽⁴⁾| ≤ M` on `[−1, 1]`; applied to
  `g(t) = f(x̄ + t v)` this is the book's "third-order terms drop out".
* `eq_14_12`, `eq_14_13`: `f(x̄ + v) + f(x̄ − v) = 2f + fᵢᵢhᵢ² + fⱼⱼhⱼ² ± (fᵢⱼ + fⱼᵢ)hᵢhⱼ + R` with
  `|R| ≤ B(hᵢ + hⱼ)⁴/12`, where `B` bounds `‖D⁴f‖` on the ball of radius `hᵢ + hⱼ`.
* `eq_14_14`: with Young's theorem `fᵢⱼ = fⱼᵢ` (Mathlib's symmetry of second derivatives), the
  corrected four-point formula has error at most `B(hᵢ + hⱼ)⁴/(24hᵢhⱼ)`;
  `eq_14_14_order`: for `hᵢ = hⱼ = h` this is `(2/3)Bh²`, second order as the book states.
* `eq_14_14_printed_counterexample`: the printed (14.14), whose last term repeats
  `f(x̄ − eᵢhᵢ + eⱼhⱼ)`, fails already for a linear `f`.

**Departures.** The book's "terms of order four" `C₁, …, C₄` are bounded explicitly through `‖D⁴f‖`.
The second partial `fᵢⱼ` is `D²f(x̄)(eᵢ, eⱼ)` (`mpD2`).
-/

namespace HM.DifferentiationIntegration

open Finset

/-- HM, p. 796: the second partial derivative `fᵢⱼ = D²f(x̄)(eᵢ, eⱼ)`. -/
noncomputable def mpD2 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)

/-- HM, (14.14), p. 797 (corrected): the four-point formula
`[f(x̄ + eᵢhᵢ + eⱼhⱼ) + f(x̄ − eᵢhᵢ − eⱼhⱼ) − f(x̄ − eᵢhᵢ + eⱼhⱼ) − f(x̄ + eᵢhᵢ − eⱼhⱼ)]`
divided by `4hᵢhⱼ`. -/
noncomputable def fourPoint {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (a b : ℝ) : ℝ :=
  (f (x + a • Pi.single i 1 + b • Pi.single j 1) + f (x - a • Pi.single i 1 - b • Pi.single j 1)
    - f (x - a • Pi.single i 1 + b • Pi.single j 1)
    - f (x + a • Pi.single i 1 - b • Pi.single j 1)) / (4 * a * b)

/-- HM, (14.14), p. 797, as printed: the last term repeats `f(x̄ − eᵢhᵢ + eⱼhⱼ)`. -/
noncomputable def fourPointPrinted {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n)
    (a b : ℝ) : ℝ :=
  (f (x + a • Pi.single i 1 + b • Pi.single j 1) + f (x - a • Pi.single i 1 - b • Pi.single j 1)
    - f (x - a • Pi.single i 1 + b • Pi.single j 1)
    - f (x - a • Pi.single i 1 + b • Pi.single j 1)) / (4 * a * b)

/-- HM, p. 797 (the third-order terms drop out): for `g ∈ C⁴` with `|g⁽⁴⁾| ≤ M` on `[−1, 1]`,
`|g(1) + g(−1) − 2g(0) − g″(0)| ≤ M/12`. -/
theorem mp_even_part {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 4 g t| ≤ M) :
    |g 1 + g (-1) - 2 * g 0 - iteratedDeriv 2 g 0| ≤ M / 12 := by
  obtain ⟨ξ₁, h1, e1⟩ := fd_taylor (k := 3) hg 0 (h := 1) one_ne_zero
  obtain ⟨ξ₂, h2, e2⟩ := fd_taylor (k := 3) hg 0 (h := -1) (by norm_num)
  rw [Set.uIoo_of_lt (by norm_num)] at h1
  rw [Set.uIoo_of_gt (by norm_num)] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    iteratedDeriv_one] at e1 e2
  norm_num at e1 e2 h1 h2
  have b1 := hM ξ₁ ⟨by linarith [h1.1], h1.2.le⟩
  have b2 := hM ξ₂ ⟨h2.1.le, by linarith [h2.2]⟩
  have e : g 1 + g (-1) - 2 * g 0 - iteratedDeriv 2 g 0 =
      (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) / 24 := by
    rw [e1, e2]; ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have : |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  linarith

/-- The norm of `a eᵢ + b eⱼ` is at most `|a| + |b|`. -/
theorem mp_norm_le {n : ℕ} (i j : Fin n) (a b : ℝ) :
    ‖a • (Pi.single i 1 : Fin n → ℝ) + b • Pi.single j 1‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Pi.norm_single, Pi.norm_single, norm_one, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one]

/-- The even part of `f` along the line through `x̄` in the direction `u`: if `‖D⁴f‖ ≤ B` on the
ball of radius `ρ ≥ ‖u‖`, then `|f(x̄ + u) + f(x̄ − u) − 2f(x̄) − D²f(x̄)(u, u)| ≤ Bρ⁴/12`. -/
theorem mp_line_even {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (x u : Fin n → ℝ)
    {B ρ : ℝ} (hρ : ‖u‖ ≤ ρ) (hB : ∀ y, ‖y - x‖ ≤ ρ → ‖iteratedFDeriv ℝ 4 f y‖ ≤ B) :
    |f (x + u) + f (x - u) - 2 * f x - fderiv ℝ (fderiv ℝ f) x u u| ≤ B * ρ ^ 4 / 12 := by
  set g : ℝ → ℝ := fun t => f (x + t • u) with hg
  have hgc : ContDiff ℝ 4 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x (by simpa using (norm_nonneg u).trans hρ))
  have hM : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 4 g t| ≤ B * ρ ^ 4 := by
    intro t ht
    have hd := HM.FunctionApproximation.taylor_iteratedDeriv_line isOpen_univ hf.contDiffOn x u
      (t := t) (Set.mem_univ _) (j := 4) le_rfl
    rw [hd, ← Real.norm_eq_abs]
    have ht1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
    have hy : ‖x + t • u - x‖ ≤ ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_nonneg u, abs_nonneg t]
    refine ((iteratedFDeriv ℝ 4 f (x + t • u)).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hB _ hy) (pow_le_pow_left₀ (norm_nonneg _) hρ 4) (by positivity) hB0
  have h := mp_even_part hgc hM
  have hd2 := HM.FunctionApproximation.taylor_iteratedDeriv_line isOpen_univ hf.contDiffOn x u
    (t := 0) (Set.mem_univ _) (j := 2) (by norm_num)
  rw [zero_smul, add_zero, iteratedFDeriv_two_apply] at hd2
  have e1 : g 1 = f (x + u) := by simp [hg]
  have e2 : g (-1) = f (x - u) := by simp [hg, sub_eq_add_neg]
  have e0 : g 0 = f x := by simp [hg]
  rw [e1, e2, e0, hd2] at h
  simpa using h

/-- HM, (14.12), p. 797: `f(x̄ + eᵢhᵢ + eⱼhⱼ) + f(x̄ − eᵢhᵢ − eⱼhⱼ) =
2f(x̄) + fᵢᵢhᵢ² + fⱼⱼhⱼ² + (fᵢⱼ + fⱼᵢ)hᵢhⱼ + R` with `|R| ≤ B(hᵢ + hⱼ)⁴/12`, `B` a bound on
`‖D⁴f‖` over the ball of radius `hᵢ + hⱼ`. -/
theorem eq_14_12 {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin n → ℝ)
    (i j : Fin n) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ y, ‖y - x‖ ≤ a + b → ‖iteratedFDeriv ℝ 4 f y‖ ≤ B) :
    |f (x + a • Pi.single i 1 + b • Pi.single j 1) + f (x - a • Pi.single i 1 - b • Pi.single j 1)
      - (2 * f x + mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 +
        (mpD2 f x i j + mpD2 f x j i) * a * b)| ≤ B * (a + b) ^ 4 / 12 := by
  have hu := mp_norm_le i j a b
  rw [abs_of_pos ha, abs_of_pos hb] at hu
  have h := mp_line_even hf x (a • Pi.single i 1 + b • Pi.single j 1) hu hB
  have e1 : x + (a • Pi.single i 1 + b • Pi.single j 1) =
      x + a • Pi.single i 1 + b • Pi.single j 1 := by module
  have e2 : x - (a • Pi.single i 1 + b • Pi.single j 1) =
      x - a • Pi.single i 1 - b • Pi.single j 1 := by module
  have e3 : fderiv ℝ (fderiv ℝ f) x (a • Pi.single i 1 + b • Pi.single j 1)
      (a • Pi.single i 1 + b • Pi.single j 1) = mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 +
        (mpD2 f x i j + mpD2 f x j i) * a * b := by
    simp only [mpD2, map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [e1, e2, e3] at h
  convert h using 2
  ring

/-- HM, (14.13), p. 797: `f(x̄ − eᵢhᵢ + eⱼhⱼ) + f(x̄ + eᵢhᵢ − eⱼhⱼ) =
2f(x̄) + fᵢᵢhᵢ² + fⱼⱼhⱼ² − (fᵢⱼ + fⱼᵢ)hᵢhⱼ + R` with `|R| ≤ B(hᵢ + hⱼ)⁴/12`. -/
theorem eq_14_13 {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin n → ℝ)
    (i j : Fin n) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ y, ‖y - x‖ ≤ a + b → ‖iteratedFDeriv ℝ 4 f y‖ ≤ B) :
    |f (x - a • Pi.single i 1 + b • Pi.single j 1) + f (x + a • Pi.single i 1 - b • Pi.single j 1)
      - (2 * f x + mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 -
        (mpD2 f x i j + mpD2 f x j i) * a * b)| ≤ B * (a + b) ^ 4 / 12 := by
  have hu := mp_norm_le i j (-a) b
  rw [abs_neg, abs_of_pos ha, abs_of_pos hb] at hu
  have h := mp_line_even hf x ((-a) • Pi.single i 1 + b • Pi.single j 1) hu hB
  have e1 : x + ((-a) • Pi.single i 1 + b • Pi.single j 1) =
      x - a • Pi.single i 1 + b • Pi.single j 1 := by module
  have e2 : x - ((-a) • Pi.single i 1 + b • Pi.single j 1) =
      x + a • Pi.single i 1 - b • Pi.single j 1 := by module
  have e3 : fderiv ℝ (fderiv ℝ f) x ((-a) • Pi.single i 1 + b • Pi.single j 1)
      ((-a) • Pi.single i 1 + b • Pi.single j 1) = mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 -
        (mpD2 f x i j + mpD2 f x j i) * a * b := by
    simp only [mpD2, map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [e1, e2, e3] at h
  convert h using 2
  ring

/-- HM, (14.14), p. 797 (corrected, with Young's theorem `fᵢⱼ = fⱼᵢ`): for `f ∈ C⁴` and
`hᵢ, hⱼ > 0`, the four-point formula approximates `fᵢⱼ` with error at most
`B(hᵢ + hⱼ)⁴/(24hᵢhⱼ)`, `B` a bound on `‖D⁴f‖` over the ball of radius `hᵢ + hⱼ`. -/
theorem eq_14_14 {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin n → ℝ)
    (i j : Fin n) {a b B : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ y, ‖y - x‖ ≤ a + b → ‖iteratedFDeriv ℝ 4 f y‖ ≤ B) :
    |fourPoint f x i j a b - mpD2 f x i j| ≤ B * (a + b) ^ 4 / (24 * a * b) := by
  have h1 := eq_14_12 hf x i j ha hb hB
  have h2 := eq_14_13 hf x i j ha hb hB
  have hsym : mpD2 f x j i = mpD2 f x i j :=
    ((hf.contDiffAt).isSymmSndFDerivAt (by simp; norm_num)) _ _
  rw [hsym] at h1 h2
  have hab : 0 < 4 * a * b := by positivity
  have e : fourPoint f x i j a b - mpD2 f x i j =
      ((f (x + a • Pi.single i 1 + b • Pi.single j 1) +
          f (x - a • Pi.single i 1 - b • Pi.single j 1) -
        (2 * f x + mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 +
          (mpD2 f x i j + mpD2 f x i j) * a * b)) -
       (f (x - a • Pi.single i 1 + b • Pi.single j 1) +
          f (x + a • Pi.single i 1 - b • Pi.single j 1) -
        (2 * f x + mpD2 f x i i * a ^ 2 + mpD2 f x j j * b ^ 2 -
          (mpD2 f x i j + mpD2 f x i j) * a * b))) / (4 * a * b) := by
    rw [fourPoint]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hab]
  have := (abs_sub _ _).trans (add_le_add h1 h2)
  calc _ ≤ (B * (a + b) ^ 4 / 12 + B * (a + b) ^ 4 / 12) / (4 * a * b) :=
        div_le_div_of_nonneg_right this hab.le
    _ = B * (a + b) ^ 4 / (24 * a * b) := by field_simp; ring

/-- HM, p. 797: "this error is of order two": with `hᵢ = hⱼ = h` the four-point error is at most
`(2/3)Bh²`. -/
theorem eq_14_14_order {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin n → ℝ)
    (i j : Fin n) {h B : ℝ} (hh : 0 < h)
    (hB : ∀ y, ‖y - x‖ ≤ h + h → ‖iteratedFDeriv ℝ 4 f y‖ ≤ B) :
    |fourPoint f x i j h h - mpD2 f x i j| ≤ 2 / 3 * B * h ^ 2 := by
  have := eq_14_14 hf x i j hh hh hB
  have e : B * (h + h) ^ 4 / (24 * h * h) = 2 / 3 * B * h ^ 2 := by field_simp; ring
  linarith

/-- HM, (14.14), p. 797, as printed: the formula with the repeated term does not approximate
`fᵢⱼ`: for `f(y) = y₀` on `ℝ²` (all second partials zero) at `x̄ = 0` it equals `1/(2hⱼ)` for
every `hᵢ, hⱼ > 0`. -/
theorem eq_14_14_printed_counterexample {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    fourPointPrinted (fun y : Fin 2 → ℝ => y 0) 0 0 1 a b = 1 / (2 * b) ∧
      fourPoint (fun y : Fin 2 → ℝ => y 0) 0 0 1 a b = 0 := by
  constructor
  · simp only [fourPointPrinted, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    field_simp
    ring
  · simp only [fourPoint, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    ring

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian quadrature: existence, positivity and exactness

HM, §14.3.2, p. 799 and §14.4.2, pp. 804–806: "the resulting Gaussian quadrature formulas have
twice the order of the Newton–Cotes formulas"; Gauss–Hermite integration "derives its weights and
nodes from the zeros of the Hermite polynomials". The book cites these facts; following the
proposal (decision 5) we prove them for a general weight.

Setting: a measure `μ` on `ℝ` and a weight `ω` with all moments `∫ yᵏ ω dμ` finite, and the
moment functional positive on nonnegative polynomials (`gqPositive`): `∫ g ω dμ > 0` whenever
`g ≠ 0` and `g ≥ 0` on `ℝ`. Let `φ` be a polynomial of degree `m` orthogonal to all polynomials of
lower degree (`gqOrth`).

* `gq_roots`: `φ` has `m` distinct real zeros (the classical sign-change argument);
* `gq_exact_of_roots`: with nodes the zeros `x₁, …, x_m` of `φ` and weights
  `wᵢ = ∫ ℓᵢ ω dμ` (`gqWeight`, `ℓᵢ` the Lagrange basis), the rule is exact for every polynomial
  of degree `≤ 2m − 1`;
* `gq_weight_pos`: the weights are positive (`wᵢ = ∫ ℓᵢ² ω dμ`);
* `gq_exists`: the `m`-point Gaussian rule exists, with increasing nodes, the zeros of `φ`,
  positive weights, and it is a Gaussian rule in the sense of Miao's `nqIsGaussRule`;
* `gq_not_exact`: no `m`-point rule is exact for all polynomials of degree `2m`;
* `gq_positive_of_Ioo`: the positivity hypothesis holds whenever `ω ≥ 0`, `ω > 0` on an open
  interval charged by `μ` like Lebesgue measure (used for Gauss–Hermite and Gauss–Chebyshev).
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset

/-- The moment functional is positive: `∫ g ω dμ > 0` for every nonzero polynomial `g ≥ 0`. -/
def gqPositive (μ : Measure ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ g : ℝ[X], g ≠ 0 → (∀ y, 0 ≤ g.eval y) → 0 < ∫ y, g.eval y * ω y ∂μ

/-- `φ` is orthogonal (for `ω dμ`) to every polynomial of lower degree. -/
def gqOrth (μ : Measure ℝ) (ω : ℝ → ℝ) (φ : ℝ[X]) : Prop :=
  ∀ q : ℝ[X], q.natDegree < φ.natDegree → ∫ y, φ.eval y * q.eval y * ω y ∂μ = 0

/-- The Gaussian weights `wᵢ = ∫ ℓᵢ ω dμ`, `ℓᵢ` the Lagrange basis on the nodes `x`. -/
noncomputable def gqWeight {m : ℕ} (μ : Measure ℝ) (ω : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∫ y, (Lagrange.basis univ x i).eval y * ω y ∂μ

variable {μ : Measure ℝ} {ω : ℝ → ℝ}

/-- With all moments finite, `p ω` is integrable for every polynomial `p`. -/
theorem gq_integrable (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (p : ℝ[X]) :
    Integrable (fun y => p.eval y * ω y) μ := by
  have e : (fun y => p.eval y * ω y) =
      fun y => ∑ k ∈ range (p.natDegree + 1), p.coeff k * (y ^ k * ω y) := by
    funext y
    rw [eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun k _ => (hI k).const_mul _

/-- A polynomial without real roots has constant sign. -/
theorem gq_const_sign {g : ℝ[X]} (hg : ∀ y, g.eval y ≠ 0) (y : ℝ) : 0 < g.eval y * g.eval 0 := by
  by_contra hle
  push Not at hle
  have h0 : (0 : ℝ) ∈ Set.uIcc (g.eval y) (g.eval 0) := by
    rcases mul_nonpos_iff.mp hle with h | h
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h.2, h.1⟩)
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h.1, h.2⟩)
  obtain ⟨z, -, hz⟩ := intermediate_value_uIcc (g.continuous.continuousOn) h0
  exact hg z hz

/-- `∏_{r} (y − r)^{c_r} · ∏_{r, c_r odd} (y − r) ≥ 0`: every exponent becomes even. -/
theorem gq_even_prod_nonneg (T : Finset ℝ) (c : ℝ → ℕ) (y : ℝ) :
    0 ≤ (∏ r ∈ T, (y - r) ^ c r) * ∏ r ∈ T.filter (fun r => Odd (c r)), (y - r) := by
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_nonneg fun r _ => ?_
  split_ifs with h
  · rw [← pow_succ]; exact (h.add_one).pow_nonneg _
  · rw [mul_one]; exact (Nat.not_odd_iff_even.mp h).pow_nonneg _

/-- HM, p. 804 (cited): a polynomial `φ ≠ 0` orthogonal to all polynomials of lower degree, for a
positive moment functional, has `deg φ` distinct real zeros: its roots are simple and there are
`deg φ` of them. -/
theorem gq_roots (hpos : gqPositive μ ω) {φ : ℝ[X]} (hφ : φ ≠ 0) (horth : gqOrth μ ω φ) :
    φ.roots.Nodup ∧ Multiset.card φ.roots = φ.natDegree := by
  classical
  obtain ⟨g, hfac, -, hg0⟩ := exists_prod_multiset_X_sub_C_mul φ
  have hgnz : g ≠ 0 := by rintro rfl; rw [mul_zero] at hfac; exact hφ hfac.symm
  have hgne : ∀ y, g.eval y ≠ 0 := by
    intro y hy
    have : y ∈ g.roots := (mem_roots hgnz).mpr hy
    rw [hg0] at this
    simp at this
  set c := g.eval 0 with hc
  have hc0 : c ≠ 0 := hgne 0
  set T := φ.roots.toFinset with hT
  set S := T.filter (fun r => Odd (φ.roots.count r)) with hS
  set s : ℝ[X] := ∏ r ∈ S, (X - C r) with hs
  have hsdeg : s.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S id
  have hsne : s ≠ 0 := (monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r).ne_zero
  have hprod : ∀ y, (φ.roots.map fun a => X - C a).prod.eval y =
      ∏ r ∈ T, (y - r) ^ φ.roots.count r := by
    intro y
    rw [eval_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    simp [hT]
  have hnonneg : ∀ y, 0 ≤ (φ * (s * C c)).eval y := by
    intro y
    rw [← hfac]
    simp only [eval_mul, eval_C, hs, eval_prod, eval_sub, eval_X]
    rw [hprod y]
    have h1 := gq_even_prod_nonneg T (fun r => φ.roots.count r) y
    have h2 := gq_const_sign hgne y
    rw [← hc] at h2
    have : (∏ r ∈ T, (y - r) ^ φ.roots.count r) * g.eval y * ((∏ r ∈ S, (y - r)) * c) =
        ((∏ r ∈ T, (y - r) ^ φ.roots.count r) * ∏ r ∈ S, (y - r)) * (g.eval y * c) := by ring
    rw [this]
    exact mul_nonneg h1 h2.le
  have hne : φ * (s * C c) ≠ 0 := mul_ne_zero hφ (mul_ne_zero hsne (C_ne_zero.mpr hc0))
  have hcard : φ.natDegree ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hdeg : (s * C c).natDegree < φ.natDegree := by
      rw [natDegree_mul_C hc0, hsdeg]; exact hlt
    have h0 := horth (s * C c) hdeg
    have hp := hpos _ hne hnonneg
    simp only [eval_mul, eval_C] at hp
    have e : ∀ y, φ.eval y * ((s * C c).eval y) * ω y = φ.eval y * (s.eval y * c) * ω y := by
      intro y; simp
    simp_rw [e] at h0
    linarith
  have h1 : S.card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : T.card ≤ Multiset.card φ.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card φ.roots ≤ φ.natDegree := card_roots' φ
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [← hT]; omega), by omega⟩

/-- HM, p. 799 (Gaussian quadrature is exact to degree `2m − 1`): if `φ` has degree `m`, is
orthogonal to lower degrees, and `x₁, …, x_m` are distinct zeros of `φ`, then
`∫ p ω dμ = ∑ᵢ wᵢ p(xᵢ)` with `wᵢ = ∫ ℓᵢ ω dμ`, for every polynomial `p` of degree `< 2m`. -/
theorem gq_exact_of_roots (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) {m : ℕ}
    {φ : ℝ[X]} (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) {x : Fin m → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, φ.eval (x i) = 0) {p : ℝ[X]}
    (hp : p.natDegree < 2 * m) :
    ∫ y, p.eval y * ω y ∂μ = ∑ i, gqWeight μ ω x i * p.eval (x i) := by
  classical
  have hm : 0 < m := by omega
  have hφ : φ ≠ 0 := by rintro rfl; simp at hdeg; omega
  have hlc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hφ
  set g : ℝ[X] := φ * C φ.leadingCoeff⁻¹ with hg
  have hgm : g.Monic := monic_mul_leadingCoeff_inv hφ
  have hgdeg : g.natDegree = m := by rw [hg, natDegree_mul_C (inv_ne_zero hlc), hdeg]
  set r := p %ₘ g with hr
  set d := p /ₘ g with hd
  have hpd : p = r + g * d := (modByMonic_add_div p g).symm
  have hddeg : d.natDegree < φ.natDegree := by
    rw [hd, natDegree_divByMonic p hgm, hgdeg, hdeg]; omega
  have hrdeg : r.degree < #(univ : Finset (Fin m)) := by
    rw [card_univ, Fintype.card_fin]
    have := degree_modByMonic_lt p hgm
    rwa [degree_eq_natDegree hgm.ne_zero, hgdeg] at this
  have hinj : Set.InjOn x (univ : Finset (Fin m)) := hx.injOn
  have hint := Lagrange.eq_interpolate hinj hrdeg
  have hrsum : ∀ y, r.eval y = ∑ i, r.eval (x i) * (Lagrange.basis univ x i).eval y := by
    intro y
    conv_lhs => rw [hint]
    rw [Lagrange.interpolate_apply, eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_mul, eval_C]
  have hgd : ∫ y, (g * d).eval y * ω y ∂μ = 0 := by
    have e : ∀ y, (g * d).eval y * ω y = φ.leadingCoeff⁻¹ * (φ.eval y * d.eval y * ω y) := by
      intro y; simp only [hg, eval_mul, eval_C]; ring
    simp_rw [e]
    rw [integral_const_mul, horth d hddeg, mul_zero]
  have hrI : ∫ y, r.eval y * ω y ∂μ = ∑ i, gqWeight μ ω x i * r.eval (x i) := by
    have e : ∀ y, r.eval y * ω y =
        ∑ i, r.eval (x i) * ((Lagrange.basis univ x i).eval y * ω y) := by
      intro y; rw [hrsum y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ => (gq_integrable hI _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, gqWeight, mul_comm]
  have hval : ∀ i, p.eval (x i) = r.eval (x i) := by
    intro i
    rw [hpd, eval_add, eval_mul, hg, eval_mul, hroot i]
    ring
  have e : ∀ y, p.eval y * ω y = r.eval y * ω y + (g * d).eval y * ω y := by
    intro y; rw [hpd, eval_add]; ring_nf
  simp_rw [e]
  rw [integral_add (gq_integrable hI r) (gq_integrable hI _), hgd, add_zero, hrI]
  exact Finset.sum_congr rfl fun i _ => by rw [hval]

/-- HM, p. 799 (positive weights): under positivity, the Gaussian weights are positive; indeed
`wᵢ = ∫ ℓᵢ² ω dμ`. -/
theorem gq_weight_pos (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hpos : gqPositive μ ω)
    {m : ℕ} {φ : ℝ[X]} (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) {x : Fin m → ℝ}
    (hx : Function.Injective x) (hroot : ∀ i, φ.eval (x i) = 0) (i : Fin m) :
    0 < gqWeight μ ω x i := by
  classical
  have hinj : Set.InjOn x (univ : Finset (Fin m)) := hx.injOn
  set ℓ := Lagrange.basis univ x i with hℓ
  have hℓdeg : ℓ.natDegree = m - 1 := by
    rw [hℓ, Lagrange.natDegree_basis hinj (mem_univ i), card_univ, Fintype.card_fin]
  have hsq : (ℓ ^ 2).natDegree < 2 * m := by
    have : 0 < m := Fin.pos i
    rw [natDegree_pow, hℓdeg]; omega
  have hex := gq_exact_of_roots hI hdeg horth hx hroot hsq
  have hsum : ∑ j, gqWeight μ ω x j * (ℓ ^ 2).eval (x j) = gqWeight μ ω x i := by
    rw [Finset.sum_eq_single i]
    · rw [eval_pow, hℓ, Lagrange.eval_basis_self hinj (mem_univ i)]; ring
    · intro j _ hji
      rw [eval_pow, hℓ, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]; ring
    · intro h; exact absurd (mem_univ i) h
  rw [← hsum, ← hex]
  refine hpos _ (pow_ne_zero 2 (Lagrange.basis_ne_zero hinj (mem_univ i))) fun y => ?_
  rw [eval_pow]; positivity

/-- HM, p. 799 and p. 804 (existence of the `m`-point Gaussian rule): for a positive moment
functional and `φ` of degree `m` orthogonal to lower degrees, there are increasing nodes
`x₁ < ⋯ < x_m`, the zeros of `φ`, with positive weights, forming a Gaussian rule (exact for
degree `≤ 2m − 1`). -/
theorem gq_exists (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hpos : gqPositive μ ω)
    {m : ℕ} {φ : ℝ[X]} (hφ : φ ≠ 0) (hdeg : φ.natDegree = m) (horth : gqOrth μ ω φ) :
    ∃ x : Fin m → ℝ, StrictMono x ∧ (∀ i, φ.eval (x i) = 0) ∧ (∀ i, 0 < gqWeight μ ω x i) ∧
      Miao.NumericalMethods.nqIsGaussRule μ ω (gqWeight μ ω x) x := by
  classical
  obtain ⟨hnd, hcard⟩ := gq_roots hpos hφ horth
  have hT : φ.roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnd, hcard, hdeg]
  set x : Fin m → ℝ := fun i => φ.roots.toFinset.orderEmbOfFin hT i with hxdef
  have hmono : StrictMono x := (φ.roots.toFinset.orderEmbOfFin hT).strictMono
  have hroot : ∀ i, φ.eval (x i) = 0 := by
    intro i
    have hm := Finset.orderEmbOfFin_mem φ.roots.toFinset hT i
    rw [Multiset.mem_toFinset, mem_roots hφ] at hm
    exact hm
  refine ⟨x, hmono, hroot, gq_weight_pos hI hpos hdeg horth hmono.injective hroot, ?_⟩
  intro k hk
  refine ⟨hI k, ?_⟩
  have h := gq_exact_of_roots hI hdeg horth hmono.injective hroot (p := X ^ k)
    (by rw [natDegree_X_pow]; exact hk)
  simp only [eval_pow, eval_X] at h
  rw [h, Miao.NumericalMethods.nqQuad]

/-- HM, p. 799 (the degree `2m − 1` cannot be raised): for a positive moment functional, no
`m`-point rule is exact for all polynomials of degree `2m`; the witness is `∏ᵢ (X − xᵢ)²`. -/
theorem gq_not_exact (hpos : gqPositive μ ω) {m : ℕ} (w x : Fin m → ℝ) :
    ∃ p : ℝ[X], p.natDegree = 2 * m ∧ ∫ y, p.eval y * ω y ∂μ ≠ ∑ i, w i * p.eval (x i) := by
  set q : ℝ[X] := ∏ i, (X - C (x i)) with hq
  have hqm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
  refine ⟨q ^ 2, ?_, ?_⟩
  · rw [natDegree_pow, hq, natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  · have hz : ∑ i, w i * (q ^ 2).eval (x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [eval_pow, hq, eval_prod, Finset.prod_eq_zero (mem_univ i) (by simp)]
      ring
    rw [hz]
    refine (hpos _ (pow_ne_zero 2 hqm.ne_zero) fun y => ?_).ne'
    rw [eval_pow]; positivity

/-- The positivity hypothesis holds when `ω ≥ 0`, `ω > 0` on an open interval `(c, d)`, all
moments are finite, and `μ` charges `(c, d)` at least like Lebesgue measure. -/
theorem gq_positive_of_Ioo (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (hω : ∀ y, 0 ≤ ω y) {c d : ℝ} (hcd : c < d) (hωpos : ∀ y ∈ Set.Ioo c d, 0 < ω y)
    (hμ : ∀ A : Set ℝ, volume (A ∩ Set.Ioo c d) ≤ μ A) : gqPositive μ ω := by
  intro g hg hg0
  have hF : 0 ≤ fun y => g.eval y * ω y := fun y => mul_nonneg (hg0 y) (hω y)
  rw [integral_pos_iff_support_of_nonneg hF (gq_integrable hI g)]
  set Z : Set ℝ := {y | IsRoot g y} with hZ
  have hZf : Z.Finite := finite_setOfPred_isRoot hg
  have hsub : Set.Ioo c d \ Z ⊆ Function.support (fun y => g.eval y * ω y) ∩ Set.Ioo c d := by
    intro y hy
    refine ⟨?_, hy.1⟩
    rw [Function.mem_support]
    exact mul_ne_zero (fun h => hy.2 h) (hωpos y hy.1).ne'
  have hvol : volume (Set.Ioo c d \ Z) = volume (Set.Ioo c d) :=
    measure_sdiff_null (hZf.measure_zero volume)
  have hpos' : 0 < volume (Set.Ioo c d \ Z) := by
    rw [hvol, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos'.trans_le ((measure_mono hsub).trans (hμ _))

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The remainder of Gaussian quadrature

HM, p. 800 (Gauss–Chebyshev) and (14.30), p. 805 (Gauss–Hermite) state remainders of the form
`c · f⁽²ᵐ⁾(ξ)/(2m)!`. Following the proposal (decision 5) we prove the general remainder of an
`m`-point Gaussian rule, through Hermite interpolation on the doubled nodes.

* `gr_hermite_unique`, `gr_hermite_exists`: for distinct nodes there is a polynomial of degree
  `< 2m` with prescribed values and derivatives at the nodes (and only one);
* `gr_monic_iterate`: the `N`-th derivative of a monic polynomial of degree `N` is `N!`;
* `gr_hermite_error`: the Hermite interpolation error
  `f(t) − p(t) = f⁽²ᵐ⁾(ξ)/(2m)! · ∏ᵢ (t − xᵢ)²`, `ξ` in any interval containing `t` and the nodes
  (Rolle once, then the iterated Rolle theorem `lagrange_rolle_iter` of Chapter 13);
* `gr_mean_value`: a mean value theorem for integrals against a nonnegative weight, with values in
  an interval;
* `gr_remainder`: for a Gaussian rule `(w, x)` (Miao's `nqIsGaussRule`) and `f ∈ C²ᵐ`,
  `∫ f ω dμ − ∑ᵢ wᵢ f(xᵢ) = (∫ ∏ᵢ (y − xᵢ)² ω dμ) · f⁽²ᵐ⁾(ξ)/(2m)!` with `ξ` in any interval
  carrying `μ` and containing the nodes.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Nat

/-- A polynomial of degree `< 2m` with double zeros at `m` distinct points vanishes. -/
theorem gr_hermite_unique {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) {p : ℝ[X]}
    (hp : p.degree < ((2 * m : ℕ) : WithBot ℕ)) (h0 : ∀ i, p.eval (x i) = 0)
    (h1 : ∀ i, (derivative p).eval (x i) = 0) : p = 0 := by
  by_contra hne
  have hdvd : ∀ i ∈ (univ : Finset (Fin m)), (X - C (x i)) ^ 2 ∣ p := by
    intro i _
    have h := (one_lt_rootMultiplicity_iff_isRoot hne).mpr ⟨h0 i, h1 i⟩
    exact (pow_dvd_pow _ h).trans (pow_rootMultiplicity_dvd p (x i))
  have hcop : ((univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      (Function.onFun IsCoprime fun i => (X - C (x i)) ^ 2) := by
    intro i _ j _ hij
    exact (pairwise_coprime_X_sub_C hx hij).pow
  have hd := Finset.prod_dvd_of_coprime hcop hdvd
  have hle := natDegree_le_of_dvd hd hne
  rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow 2)] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle
  have hlt := (natDegree_lt_iff_degree_lt hne).mpr hp
  omega

/-- Hermite interpolation: for distinct nodes `x₁, …, x_m` and any values `aᵢ`, slopes `bᵢ` there
is a polynomial of degree `< 2m` with `p(xᵢ) = aᵢ` and `p′(xᵢ) = bᵢ`. -/
theorem gr_hermite_exists {m : ℕ} {x : Fin m → ℝ} (hx : Function.Injective x) (a b : Fin m → ℝ) :
    ∃ p : ℝ[X], p.degree < ((2 * m : ℕ) : WithBot ℕ) ∧ (∀ i, p.eval (x i) = a i) ∧
      ∀ i, (derivative p).eval (x i) = b i := by
  set V := degreeLT ℝ (2 * m) with hV
  have hfd : FiniteDimensional ℝ V :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ (2 * m)).symm
  let Φ : V →ₗ[ℝ] (Fin m → ℝ) × (Fin m → ℝ) :=
    LinearMap.prod (LinearMap.pi fun i => (leval (x i)).comp V.subtype)
      (LinearMap.pi fun i => (leval (x i)).comp (derivative.comp V.subtype))
  have hΦ : ∀ p : V, Φ p = (fun i => (p : ℝ[X]).eval (x i),
      fun i => (derivative (p : ℝ[X])).eval (x i)) := fun p => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hΦ, Prod.mk_eq_zero] at hp
    exact Subtype.ext (gr_hermite_unique hx (mem_degreeLT.mp p.2)
      (fun i => congrFun hp.1 i) (fun i => congrFun hp.2 i))
  have hfin : Module.finrank ℝ V = Module.finrank ℝ ((Fin m → ℝ) × (Fin m → ℝ)) := by
    rw [(degreeLTEquiv ℝ (2 * m)).finrank_eq, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    ring
  obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj (a, b)
  rw [hΦ, Prod.mk.injEq] at hp
  exact ⟨p, mem_degreeLT.mp p.2, fun i => congrFun hp.1 i, fun i => congrFun hp.2 i⟩

/-- The `N`-th derivative of a monic polynomial of degree `N` is the constant `N!`. -/
theorem gr_monic_iterate {q : ℝ[X]} (hq : q.Monic) :
    derivative^[q.natDegree] q = C (q.natDegree ! : ℝ) := by
  have h := natDegree_iterate_derivative q q.natDegree
  have hle : (derivative^[q.natDegree] q).natDegree ≤ 0 := by omega
  rw [eq_C_of_natDegree_le_zero hle, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    hq.coeff_natDegree, nsmul_eq_mul, mul_one]

/-- HM, p. 800 and (14.30), p. 805 (the Hermite interpolation error behind the Gaussian
remainders): if `p` (degree `< 2n + 2`) matches `f` and `f′` at the distinct nodes
`x₀, …, x_n` and `f ∈ C²ⁿ⁺²`, then for every `t` in an interval `U` containing the nodes there is
`ξ ∈ U` with `f(t) − p(t) = f⁽²ⁿ⁺²⁾(ξ)/(2n + 2)! · ∏ᵢ (t − xᵢ)²`. -/
theorem gr_hermite_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) {p : ℝ[X]} (hp : p.natDegree < 2 * n + 2)
    (h0 : ∀ i, p.eval (x i) = f (x i)) (h1 : ∀ i, (derivative p).eval (x i) = deriv f (x i))
    {U : Set ℝ} (hU : U.OrdConnected) (hxU : ∀ i, x i ∈ U) {t : ℝ} (ht : t ∈ U) :
    ∃ ξ ∈ U, f t - p.eval t =
      iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! * (∏ i, (t - x i)) ^ 2 := by
  classical
  by_cases htn : ∃ i, x i = t
  · obtain ⟨i, hi⟩ := htn
    refine ⟨t, ht, ?_⟩
    rw [← hi, h0 i, sub_self, Finset.prod_eq_zero (mem_univ i) (sub_self _)]
    ring
  push Not at htn
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hωm : ω.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
  have hωe : ∀ s, ω.eval s = ∏ i, (s - x i) := fun s => by simp [hω, eval_prod]
  have hz : ∀ i, ∏ j, (x i - x j) = 0 := fun i => Finset.prod_eq_zero (mem_univ i) (sub_self _)
  set W : ℝ[X] := ω ^ 2 with hW
  have hWm : W.Monic := hωm.pow 2
  have hWdeg : W.natDegree = 2 * n + 2 := by
    rw [hW, natDegree_pow, hω, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hWt : W.eval t ≠ 0 := by
    rw [hW, eval_pow, hωe]
    exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (htn i).symm)
  set K : ℝ := (f t - p.eval t) / W.eval t with hK
  set P : ℝ[X] := p + C K * W with hP
  set F : ℝ → ℝ := fun s => f s - P.eval s with hF
  have hPs : ContDiff ℝ (2 * n + 2) (fun s => P.eval s) := by
    exact_mod_cast HM.FunctionApproximation.lagrange_contDiff_eval P (2 * n + 2)
  have hFc : ContDiff ℝ (2 * n + 2) F := hf.sub hPs
  -- zeros of `F`
  have hFx : ∀ i, F (x i) = 0 := by
    intro i
    simp only [hF, hP, eval_add, eval_mul, eval_C, hW, eval_pow, hωe,
      hz i, h0 i]
    ring
  have hFt : F t = 0 := by
    simp only [hF, hP, eval_add, eval_mul, eval_C, hK]
    field_simp
    ring
  have hdF : ∀ s, deriv F s = deriv f s - (derivative P).eval s := by
    intro s
    rw [hF, deriv_fun_sub (hf.differentiable (by norm_num) s) (P.differentiable s),
      Polynomial.deriv]
  have hdFx : ∀ i, deriv F (x i) = 0 := by
    intro i
    rw [hdF, hP, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, hW,
      derivative_pow]
    simp only [eval_add, eval_mul, eval_C, eval_pow, hωe,
      hz i, h1 i]
    ring
  -- the points `Z = {x₀, …, x_n, t}` in increasing order
  set Z : Finset ℝ := insert t (univ.image x) with hZ
  have hZc : Z.card = n + 2 := by
    rw [hZ, card_insert_of_notMem (by simpa using fun i => htn i),
      card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  set z := Z.orderEmbOfFin hZc with hz
  have hzZ : ∀ k, z k ∈ Z := fun k => orderEmbOfFin_mem Z hZc k
  have hZz : ∀ v ∈ Z, ∃ k, z k = v := by
    intro v hv
    have : v ∈ Set.range z := by rw [hz, range_orderEmbOfFin]; exact hv
    exact this
  have hFz : ∀ k, F (z k) = 0 := by
    intro k
    rcases mem_insert.mp (hzZ k) with h | h
    · rw [h]; exact hFt
    · obtain ⟨i, -, hi⟩ := mem_image.mp h; rw [← hi]; exact hFx i
  -- Rolle on each gap
  have hrolle : ∀ k : Fin (n + 1), ∃ η ∈ Set.Ioo (z k.castSucc) (z k.succ), deriv F η = 0 := by
    intro k
    exact exists_deriv_eq_zero (z.strictMono Fin.castSucc_lt_succ)
      hFc.continuous.continuousOn (by rw [hFz, hFz])
  choose η hη hηF using hrolle
  have hηinj : Function.Injective η := by
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : z k.succ ≤ z l.castSucc := z.monotone (by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      linarith [(hη k).2, (hη l).1]
    · have : z l.succ ≤ z k.castSucc := z.monotone (by
        rw [Fin.le_iff_val_le_val]; simp; omega)
      linarith [(hη l).2, (hη k).1]
  have hdisj : Disjoint (univ.image x) (univ.image η) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨k, -, hk⟩ := mem_image.mp hv'
    obtain ⟨j, hj⟩ := hZz (x i) (mem_insert_of_mem (mem_image_of_mem x (mem_univ i)))
    have h1 := (hη k).1
    have h2 := (hη k).2
    rw [hk, ← hj] at h1 h2
    have a1 := z.lt_iff_lt.mp h1
    have a2 := z.lt_iff_lt.mp h2
    rw [Fin.lt_def] at a1 a2
    simp at a1 a2
    omega
  set Y : Finset ℝ := univ.image x ∪ univ.image η with hY
  have hYc : Y.card = 2 * n + 2 := by
    rw [hY, card_union_of_disjoint hdisj, card_image_of_injective _ hx,
      card_image_of_injective _ hηinj, Finset.card_univ, Fintype.card_fin]
    ring
  set y := Y.orderEmbOfFin hYc with hy
  have hdFy : ∀ j, deriv F (y j) = 0 := by
    intro j
    rcases mem_union.mp (orderEmbOfFin_mem Y hYc j) with h | h
    · obtain ⟨i, -, hi⟩ := mem_image.mp h; rw [← hi]; exact hdFx i
    · obtain ⟨k, -, hk⟩ := mem_image.mp h; rw [← hk]; exact hηF k
  have hdFc : ContDiff ℝ (2 * n + 1) (deriv F) := by
    have : ContDiff ℝ ((2 * n + 1 : ℕ) + 1) F := by exact_mod_cast hFc
    exact (contDiff_succ_iff_deriv.mp this).2.2
  obtain ⟨ξ, hξ, hξ0⟩ := HM.FunctionApproximation.lagrange_rolle_iter (2 * n)
    (G := deriv F) hdFc y y.strictMono hdFy
  rw [← iteratedDeriv_succ'] at hξ0
  -- `ξ` lies in `U`
  have hZb : ∀ v ∈ Z, z 0 ≤ v ∧ v ≤ z (Fin.last (n + 1)) := by
    intro v hv
    obtain ⟨k, rfl⟩ := hZz v hv
    exact ⟨z.monotone (Fin.zero_le k), z.monotone (Fin.le_last k)⟩
  have hYb : ∀ v ∈ Y, z 0 ≤ v ∧ v ≤ z (Fin.last (n + 1)) := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact hZb v (mem_insert_of_mem h)
    · obtain ⟨k, -, rfl⟩ := mem_image.mp h
      have a := hZb _ (hzZ k.castSucc)
      have b := hZb _ (hzZ k.succ)
      exact ⟨a.1.trans (hη k).1.le, (hη k).2.le.trans b.2⟩
  have hZU : ∀ v ∈ Z, v ∈ U := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · rw [h]; exact ht
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h; exact hxU i
  have hξU : ξ ∈ U := by
    have a := hYb _ (orderEmbOfFin_mem Y hYc 0)
    have b := hYb _ (orderEmbOfFin_mem Y hYc (Fin.last _))
    exact hU.out (hZU _ (hzZ 0)) (hZU _ (hzZ _)) ⟨a.1.trans hξ.1.le, hξ.2.le.trans b.2⟩
  refine ⟨ξ, hξU, ?_⟩
  -- the `(2n + 2)`-th derivative of `F`
  have hiter : iteratedDeriv (2 * n + 2) F ξ =
      iteratedDeriv (2 * n + 2) f ξ - K * (2 * n + 2)! := by
    have hPc : ContDiffAt ℝ (2 * n + 2) (fun s => P.eval s) ξ := hPs.contDiffAt
    have e := iteratedDeriv_sub (hf.contDiffAt (x := ξ)) hPc
    have hFe : F = f - fun s => P.eval s := rfl
    have hW' : derivative^[2 * n + 2] W = C ((2 * n + 2)! : ℝ) := by
      rw [← hWdeg]; exact gr_monic_iterate hWm
    rw [hFe, e, HM.FunctionApproximation.lagrange_iteratedDeriv_eval]
    beta_reduce
    rw [hP, iterate_map_add, iterate_derivative_C_mul, iterate_derivative_eq_zero hp, zero_add,
      hW']
    simp
  rw [hiter] at hξ0
  have hKv : K = iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! := by
    have : ((2 * n + 2)! : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have e2 : f t - p.eval t = K * W.eval t := by rw [hK]; field_simp
  rw [e2, hKv, hW, eval_pow, hωe]

/-- A mean value theorem for integrals: if `F = r_y · V` pointwise on a set `U` carrying `μ`, with
`V ≥ 0` on `U`, `∫ V dμ > 0` and every `r_y` in an interval `R`, then `∫ F dμ / ∫ V dμ ∈ R`. -/
theorem gr_mean_value {μ : Measure ℝ} {U R : Set ℝ} (hR : R.OrdConnected) {F V : ℝ → ℝ}
    (hF : Integrable F μ) (hV : Integrable V μ) (hU : ∀ᵐ y ∂μ, y ∈ U)
    (hV0 : ∀ y ∈ U, 0 ≤ V y) (hVpos : 0 < ∫ y, V y ∂μ)
    (hFV : ∀ y ∈ U, ∃ r ∈ R, F y = r * V y) :
    (∫ y, F y ∂μ) / (∫ y, V y ∂μ) ∈ R := by
  set A := (∫ y, F y ∂μ) / (∫ y, V y ∂μ) with hA
  have hAV : A * ∫ y, V y ∂μ = ∫ y, F y ∂μ := by rw [hA]; field_simp
  have hVz : ¬ (V =ᵐ[μ] 0) := by
    intro h
    rw [integral_eq_zero_of_ae h] at hVpos
    exact lt_irrefl 0 hVpos
  have lower : ∃ r ∈ R, r ≤ A := by
    by_contra hc
    push Not at hc
    have hH0 : 0 ≤ᵐ[μ] fun y => F y - A * V y := by
      filter_upwards [hU] with y hy
      obtain ⟨r, hr, e⟩ := hFV y hy
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (hc r hr).le) (hV0 y hy) |>.trans_eq (by ring)
    have hHi : Integrable (fun y => F y - A * V y) μ := hF.sub (hV.const_mul A)
    have hint : ∫ y, (F y - A * V y) ∂μ = 0 := by
      rw [integral_sub hF (hV.const_mul A), integral_const_mul, hAV, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hH0 hHi).mp hint
    refine hVz ?_
    filter_upwards [hU, hae] with y hy hz
    obtain ⟨r, hr, e⟩ := hFV y hy
    have : (r - A) * V y = 0 := by
      have : F y - A * V y = 0 := hz
      rw [e] at this; linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hc r hr).ne')
  have upper : ∃ r ∈ R, A ≤ r := by
    by_contra hc
    push Not at hc
    have hH0 : 0 ≤ᵐ[μ] fun y => A * V y - F y := by
      filter_upwards [hU] with y hy
      obtain ⟨r, hr, e⟩ := hFV y hy
      rw [e]
      exact mul_nonneg (sub_nonneg.mpr (hc r hr).le) (hV0 y hy) |>.trans_eq (by ring)
    have hHi : Integrable (fun y => A * V y - F y) μ := (hV.const_mul A).sub hF
    have hint : ∫ y, (A * V y - F y) ∂μ = 0 := by
      rw [integral_sub (hV.const_mul A) hF, integral_const_mul, hAV, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hH0 hHi).mp hint
    refine hVz ?_
    filter_upwards [hU, hae] with y hy hz
    obtain ⟨r, hr, e⟩ := hFV y hy
    have : (A - r) * V y = 0 := by
      have : A * V y - F y = 0 := hz
      rw [e] at this; linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (hc r hr).ne')
  obtain ⟨r₁, h₁, hr₁⟩ := lower
  obtain ⟨r₂, h₂, hr₂⟩ := upper
  exact hR.out h₁ h₂ ⟨hr₁, hr₂⟩

/-- HM, p. 800 and (14.30), p. 805 (the remainder of Gaussian quadrature, in general): let
`(w, x)` be an `(n + 1)`-point Gaussian rule for `ω dμ` with distinct nodes, `ω ≥ 0`, the moment
functional positive, `μ` carried by an interval `U` containing the nodes, and `f ∈ C²ⁿ⁺²` with
`f ω` integrable. Then for some `ξ ∈ U`
`∫ f ω dμ − ∑ᵢ wᵢ f(xᵢ) = (∫ ∏ᵢ (y − xᵢ)² ω dμ) · f⁽²ⁿ⁺²⁾(ξ)/(2n + 2)!`. -/
theorem gr_remainder {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (hω : ∀ y, 0 ≤ ω y)
    (hpos : gqPositive μ ω) {n : ℕ} {w x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (hG : Miao.NumericalMethods.nqIsGaussRule μ ω w x) {U : Set ℝ} (hU : U.OrdConnected)
    (hxU : ∀ i, x i ∈ U) (hμU : ∀ᵐ y ∂μ, y ∈ U) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f)
    (hfi : Integrable (fun y => f y * ω y) μ) :
    ∃ ξ ∈ U, ∫ y, f y * ω y ∂μ - ∑ i, w i * f (x i) =
      (∫ y, (∏ i, (y - x i)) ^ 2 * ω y ∂μ) * iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)! := by
  classical
  obtain ⟨p, hpd, hp0, hp1⟩ := gr_hermite_exists hx (fun i => f (x i)) (fun i => deriv f (x i))
  have hpn : p.natDegree < 2 * n + 2 := by
    by_cases hp : p = 0
    · rw [hp, natDegree_zero]; omega
    · have := (natDegree_lt_iff_degree_lt hp).mpr hpd; omega
  have hex := Miao.NumericalMethods.nq_gauss_exact hG (p := p) (by omega)
  rw [Miao.NumericalMethods.nqQuad] at hex
  have hsum : ∑ i, w i * f (x i) = ∫ y, p.eval y * ω y ∂μ := by
    rw [hex]; exact Finset.sum_congr rfl fun i _ => by rw [hp0]
  set ωp : ℝ[X] := ∏ i, (X - C (x i)) with hωp
  have hωe : ∀ s, (ωp ^ 2).eval s = (∏ i, (s - x i)) ^ 2 := fun s => by
    simp [hωp, eval_prod]
  have hWi : Integrable (fun y => (∏ i, (y - x i)) ^ 2 * ω y) μ := by
    have := gq_integrable hI (ωp ^ 2)
    simp_rw [hωe] at this
    exact this
  have hK0 : 0 < ∫ y, (∏ i, (y - x i)) ^ 2 * ω y ∂μ := by
    have hne : ωp ^ 2 ≠ 0 :=
      pow_ne_zero 2 (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)).ne_zero
    have := hpos _ hne fun y => by rw [hωe]; positivity
    simp_rw [hωe] at this
    exact this
  set N : ℝ := ((2 * n + 2)! : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set R := iteratedDeriv (2 * n + 2) f '' U with hR
  have hRc : R.OrdConnected := by
    rw [← isPreconnected_iff_ordConnected]
    exact hU.isPreconnected.image _ (hf.continuous_iteratedDeriv _ le_rfl).continuousOn
  have hFi : Integrable (fun y => (f y - p.eval y) * ω y) μ := by
    have := hfi.sub (gq_integrable hI p)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hVi : Integrable (fun y => (∏ i, (y - x i)) ^ 2 * ω y / N) μ := hWi.div_const N
  have hmv := gr_mean_value hRc hFi hVi hμU
    (fun y _ => div_nonneg (mul_nonneg (by positivity) (hω y)) hN0.le)
    (by rw [integral_div]; exact div_pos hK0 hN0)
    (fun y hy => by
      obtain ⟨ξ, hξ, e⟩ := gr_hermite_error hf hx hpn hp0 hp1 hU hxU hy
      refine ⟨iteratedDeriv (2 * n + 2) f ξ, ⟨ξ, hξ, rfl⟩, ?_⟩
      rw [e, hN]; ring)
  obtain ⟨ξ, hξU, hξ⟩ := hmv
  refine ⟨ξ, hξU, ?_⟩
  rw [hξ, integral_div, hsum, ← integral_sub hfi (gq_integrable hI p)]
  have e : ∫ y, (f y * ω y - p.eval y * ω y) ∂μ = ∫ y, (f y - p.eval y) * ω y ∂μ := by
    congr 1; funext y; ring
  rw [e]
  field_simp

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gauss–Chebyshev quadrature

HM, §14.3.2, pp. 799–800: Theorem 14.3.1, its use for (13.32), the remainder, and the
Gauss–Lobatto rule (14.20). The weight is `w(z) = (1 − z²)^{−1/2}` on `[−1, 1]`, written
`(√(1 − z²))⁻¹`; integrals are over `[−1, 1]` (the endpoints are null).

* `theorem_14_3_1`: with the zeros `z⁰ₖ` of `T_K` and weights `π/K` the rule is exact for every
  polynomial of degree `≤ 2K − 1` (Miao's `nq_chebyshev_exact`, with the nodes identified as the
  zeros of `T_K`).
* `eq_13_32_gauss`: hence the discrete sum (13.32) equals the integral (13.31) when `i + j < 2K`.
* `gc_T_eq_prod`: `T_K = 2^{K−1} ∏ₖ (X − z⁰ₖ)`.
* `theorem_14_3_1_remainder`: for `f ∈ C²ᴷ`,
  `I − I_K = π f⁽²ᴷ⁾(ξ)/(2^{2K−1}(2K)!)` for some `ξ ∈ [−1, 1]` (from `gr_remainder`).
* `gc_exact_of_T`: a rule that is exact on `T₀, …, T_{N−1}` (in the `θ`-form) is exact on all
  polynomials of degree `< N`.
* (14.20): the Gauss–Lobatto rule on the extrema `z̄ₖ = cos(kπ/K)` (`gcLobatto`), its printed form
  (`eq_14_20`), and its exactness for degree `≤ 2K − 1` (`eq_14_20_exact`).

**Departures.** The book's remainder is written `I − Iₙ` and `f^{2K}`; we read `I − I_K` and the
`2K`-th derivative, and require `f ∈ C²ᴷ` on `ℝ`. The book's sum in (14.19) runs over `i`; it is
`k`. The book gives no exactness degree for (14.20); it is `2K − 1`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real
open Polynomial.Chebyshev (T)

/-- HM, (14.19), p. 799: the Gauss–Chebyshev nodes `z⁰ₖ = cos((2k − 1)π/(2K))`, `k = 1, …, K`
(0-based: Miao's `nqChebNode`), are the zeros of `T_K`. -/
theorem gc_node_zero (K : ℕ) (k : Fin K) :
    (T ℝ K).eval (Miao.NumericalMethods.nqChebNode K k) = 0 := by
  rw [HM.FunctionApproximation.eq_13_29]
  refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [Miao.NumericalMethods.nqChebNode]
  congr 1
  push_cast
  ring

/-- **Theorem 14.3.1** (HM, p. 799): let `z⁰ₖ` be the zeros of `T_K` and `ωₖ = π/K`. The
approximation `∫₋₁¹ w(z) f(z) dz ≃ ∑ₖ ωₖ f(z⁰ₖ)` is exact for all polynomials of degree `2K − 1`
or less. -/
theorem theorem_14_3_1 {K : ℕ} (hK : 0 < K) {p : ℝ[X]} (hp : p.natDegree < 2 * K) :
    (∀ k : Fin K, (T ℝ K).eval (Miao.NumericalMethods.nqChebNode K k) = 0) ∧
      ∫ z in Set.Icc (-1) 1, p.eval z * (√(1 - z ^ 2))⁻¹ =
        ∑ k : Fin K, π / K * p.eval (Miao.NumericalMethods.nqChebNode K k) :=
  ⟨gc_node_zero K, Miao.NumericalMethods.nq_chebyshev_exact hK hp⟩

/-- HM, p. 799: since `deg(TᵢTⱼ) = i + j`, Theorem 14.3.1 implies that the discrete sum (13.32)
equals the integral (13.31) whenever `i + j < 2K`. -/
theorem eq_13_32_gauss {K i j : ℕ} (hK : 0 < K) (hij : i + j < 2 * K) :
    ∫ z in Set.Icc (-1) 1, (T ℝ i).eval z * (T ℝ j).eval z * (√(1 - z ^ 2))⁻¹ =
      π / K * ∑ k : Fin K, (T ℝ i).eval (Miao.NumericalMethods.nqChebNode K k) *
        (T ℝ j).eval (Miao.NumericalMethods.nqChebNode K k) := by
  have hd : (T ℝ i * T ℝ j).natDegree < 2 * K := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [Polynomial.Chebyshev.natDegree_T, Polynomial.Chebyshev.natDegree_T]
    simpa using hij
  have h := (theorem_14_3_1 hK hd).2
  simp only [eval_mul] at h
  rw [h, Finset.mul_sum]

/-- `T_K = 2^{K−1} ∏ₖ (X − z⁰ₖ)` for `K ≥ 1`. -/
theorem gc_T_eq_prod {K : ℕ} (hK : 0 < K) :
    T ℝ K =
      C ((2 : ℝ) ^ (K - 1)) * ∏ k : Fin K, (X - C (Miao.NumericalMethods.nqChebNode K k)) := by
  set Q : ℝ[X] := ∏ k : Fin K, (X - C (Miao.NumericalMethods.nqChebNode K k)) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQd : Q.natDegree = K := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hTd : (T ℝ K).natDegree = K := by rw [Polynomial.Chebyshev.natDegree_T]; simp
  have hTl : (T ℝ K).leadingCoeff = 2 ^ (K - 1) := by
    rw [Polynomial.Chebyshev.leadingCoeff_T]; simp
  have hinj : Function.Injective (Miao.NumericalMethods.nqChebNode K) := by
    intro a b hab
    have ha : (2 * (a : ℝ) + 1) * π / (2 * K) ∈ Set.Icc 0 π := by
      have : (a : ℝ) + 1 ≤ K := by exact_mod_cast a.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hb : (2 * (b : ℝ) + 1) * π / (2 * K) ∈ Set.Icc 0 π := by
      have : (b : ℝ) + 1 ≤ K := by exact_mod_cast b.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have e := Real.injOn_cos ha hb hab
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    field_simp at e
    have : (a : ℝ) = b := by nlinarith [pi_pos]
    exact Fin.ext (by exact_mod_cast this)
  set D : ℝ[X] := T ℝ K - C ((2 : ℝ) ^ (K - 1)) * Q with hD
  have hD0 : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hinj (fun k => ?_) ?_
    · simp only [hD, eval_sub, eval_mul, eval_C, gc_node_zero K k, hQ, eval_prod, eval_X]
      rw [Finset.prod_eq_zero (mem_univ k) (sub_self _)]
      ring
    · rw [Fintype.card_fin]
      by_cases hD0 : D = 0
      · rw [hD0, natDegree_zero]; exact hK
      · have hdeg : (C ((2 : ℝ) ^ (K - 1)) * Q).degree = (T ℝ K).degree := by
          rw [degree_C_mul (by positivity), degree_eq_natDegree hQm.ne_zero,
            degree_eq_natDegree (fun h => by rw [h] at hTd; simp at hTd; omega), hQd, hTd]
        have hlc : (T ℝ K).leadingCoeff = (C ((2 : ℝ) ^ (K - 1)) * Q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hQm.leadingCoeff, mul_one, hTl]
        have hlt := degree_sub_lt_left hdeg.symm
          (fun h => by rw [h] at hTd; simp at hTd; omega) hlc
        rw [← hTd]
        exact natDegree_lt_natDegree hD0 hlt
  rw [hD, sub_eq_zero] at hD0
  exact hD0

/-- The Chebyshev weight has finite moments on `[−1, 1]`. -/
theorem gc_moments (k : ℕ) :
    Integrable (fun y => y ^ k * (√(1 - y ^ 2))⁻¹) (volume.restrict (Set.Icc (-1) 1)) :=
  Miao.NumericalMethods.nq_chebyshev_integrableOn
    ((continuous_pow k).comp Real.continuous_cos).integrableOn_Icc

/-- The Chebyshev moment functional is positive. -/
theorem gc_positive :
    gqPositive (volume.restrict (Set.Icc (-1) 1)) (fun y => (√(1 - y ^ 2))⁻¹) := by
  refine gq_positive_of_Ioo gc_moments (fun y => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (by norm_num : (-1 : ℝ) < 1) (fun y hy => ?_) (fun A => ?_)
  · have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact inv_pos.mpr (Real.sqrt_pos.mpr this)
  · exact (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Icc_self)).trans
      (Measure.le_restrict_apply _ _)

/-- HM, p. 800 (Chawla; Judd (7.2.4)): for `f ∈ C²ᴷ` (`K ≥ 1`) the Gauss–Chebyshev error is
`I − I_K = π f⁽²ᴷ⁾(ξ)/(2^{2K−1}(2K)!)` for some `ξ ∈ [−1, 1]`. -/
theorem theorem_14_3_1_remainder {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f) :
    ∃ ξ ∈ Set.Icc (-1 : ℝ) 1,
      (∫ z in Set.Icc (-1) 1, f z * (√(1 - z ^ 2))⁻¹) -
          ∑ k : Fin (n + 1), π / (n + 1 : ℕ) * f (Miao.NumericalMethods.nqChebNode (n + 1) k) =
        π * iteratedDeriv (2 * n + 2) f ξ / (2 ^ (2 * n + 1) * (2 * n + 2).factorial) := by
  have hK : 0 < n + 1 := Nat.succ_pos n
  have hinj : Function.Injective (Miao.NumericalMethods.nqChebNode (n + 1)) := by
    intro a b hab
    by_contra hne
    have ha : (2 * (a : ℝ) + 1) * π / (2 * (n + 1 : ℕ)) ∈ Set.Icc 0 π := by
      have : (a : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast a.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have hb : (2 * (b : ℝ) + 1) * π / (2 * (n + 1 : ℕ)) ∈ Set.Icc 0 π := by
      have : (b : ℝ) + 1 ≤ (n + 1 : ℕ) := by exact_mod_cast b.isLt
      constructor
      · positivity
      · rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
    have e := Real.injOn_cos ha hb hab
    field_simp at e
    have : (a : ℝ) = b := by nlinarith [pi_pos]
    exact hne (Fin.ext (by exact_mod_cast this))
  have hfi : Integrable (fun y => f y * (√(1 - y ^ 2))⁻¹) (volume.restrict (Set.Icc (-1) 1)) :=
    Miao.NumericalMethods.nq_chebyshev_integrableOn
      ((hf.continuous.comp Real.continuous_cos).integrableOn_Icc)
  obtain ⟨ξ, hξ, e⟩ := gr_remainder gc_moments (fun y => inv_nonneg.mpr (Real.sqrt_nonneg _))
    gc_positive hinj (Miao.NumericalMethods.nq_chebyshev_isGaussRule hK) Set.ordConnected_Icc
    (fun k => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (ae_restrict_mem measurableSet_Icc)
    hf hfi
  refine ⟨ξ, hξ, ?_⟩
  rw [e]
  -- the constant `∫ ∏ₖ (y − z⁰ₖ)² w = π/2^{2K−1}`
  have hprod : ∀ y, ∏ k, (y - Miao.NumericalMethods.nqChebNode (n + 1) k) =
      (T ℝ (n + 1 : ℕ)).eval y / 2 ^ n := by
    intro y
    rw [gc_T_eq_prod hK, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C, Nat.add_sub_cancel]
    field_simp
  have hT2 : ∫ z in Set.Icc (-1 : ℝ) 1, (T ℝ (n + 1 : ℕ)).eval z ^ 2 * (√(1 - z ^ 2))⁻¹ =
      π / 2 := by
    have h := HM.FunctionApproximation.eq_13_31 (n + 1) (n + 1)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_one_ne_zero] at h
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at h
    rw [← h]
    congr 1
    funext z
    rw [div_eq_mul_inv, sq]
  have hK2 : ∫ y in Set.Icc (-1 : ℝ) 1,
      (∏ k, (y - Miao.NumericalMethods.nqChebNode (n + 1) k)) ^ 2 * (√(1 - y ^ 2))⁻¹ =
      π / 2 ^ (2 * n + 1) := by
    simp_rw [hprod]
    have e2 : ∀ z : ℝ, ((T ℝ (n + 1 : ℕ)).eval z / 2 ^ n) ^ 2 * (√(1 - z ^ 2))⁻¹ =
        (4 ^ n)⁻¹ * ((T ℝ (n + 1 : ℕ)).eval z ^ 2 * (√(1 - z ^ 2))⁻¹) := by
      intro z
      rw [div_pow, ← pow_mul, show (4 : ℝ) ^ n = 2 ^ (n * 2) by rw [pow_mul']; norm_num]
      ring
    simp_rw [e2]
    rw [integral_const_mul, hT2, pow_succ, pow_mul]
    norm_num
    ring
  rw [hK2]
  field_simp

/-- A rule `∑ⱼ cⱼ p(yⱼ)` that reproduces `∫₀^π Tₖ(cos θ) dθ` for `k < N` reproduces
`∫₀^π p(cos θ) dθ` for every polynomial of degree `< N` (expansion in the Chebyshev basis). -/
theorem gc_exact_of_T {ι : Type*} (s : Finset ι) (c y : ι → ℝ) {N : ℕ}
    (hT : ∀ k < N, ∫ θ in (0 : ℝ)..π, (T ℝ k).eval (Real.cos θ) =
      ∑ j ∈ s, c j * (T ℝ k).eval (y j)) :
    ∀ d, ∀ p : ℝ[X], p.natDegree = d → d < N →
      ∫ θ in (0 : ℝ)..π, p.eval (Real.cos θ) = ∑ j ∈ s, c j * p.eval (y j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd hd
  rcases Nat.eq_zero_or_pos d with rfl | hd1
  · have h0 := hT 0 hd
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one, mul_one] at h0
    rw [eq_C_of_natDegree_eq_zero hpd]
    simp only [eval_C, intervalIntegral.integral_const, smul_eq_mul]
    rw [← Finset.sum_mul, ← h0]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · have hp0 : p ≠ 0 := by rintro rfl; simp at hpd; omega
    set T' : ℝ[X] := T ℝ (d : ℤ)
    have hTd : T'.natDegree = d := by simp [T']
    have hTl : T'.leadingCoeff = 2 ^ (d - 1) := by simp [T']
    have hT0 : T' ≠ 0 := by intro h; rw [h] at hTd; simp at hTd; omega
    set a : ℝ := p.leadingCoeff / 2 ^ (d - 1)
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp0) (by positivity)
    set q : ℝ[X] := p - C a * T'
    have hdegCT : (C a * T').degree = p.degree := by
      rw [degree_C_mul ha, degree_eq_natDegree hT0, degree_eq_natDegree hp0, hTd, hpd]
    have hlcCT : p.leadingCoeff = (C a * T').leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, hTl]
      simp only [a]
      field_simp
    have hqlt : q.degree < p.degree := degree_sub_lt_left hdegCT.symm hp0 hlcCT
    have hqd : q.natDegree < d := by
      by_cases hq0 : q = 0
      · rw [hq0, natDegree_zero]; exact hd1
      · rw [← hpd]; exact natDegree_lt_natDegree hq0 hqlt
    have hIq := ih q.natDegree hqd q rfl (by omega)
    have hIT := hT d hd
    have hpq : p = q + C a * T' := by simp [q]
    rw [hpq]
    simp only [eval_add, eval_mul, eval_C]
    have i1 : IntervalIntegrable (fun θ => q.eval (Real.cos θ)) volume 0 π :=
      (q.continuous.comp Real.continuous_cos).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => a * T'.eval (Real.cos θ)) volume 0 π :=
      (continuous_const.mul (T'.continuous.comp Real.continuous_cos)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, hIq, hIT,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- HM, (14.20), p. 800: the Gauss–Chebyshev formula on the extrema `z̄ₖ = cos(kπ/K)` of `T_K`,
`(π/K) ∑ₖ f(z̄ₖ)/cₖ` with `c₀ = c_K = 2` and `cₖ = 1` otherwise. -/
noncomputable def gcLobatto (K : ℕ) (f : ℝ → ℝ) : ℝ :=
  π / K * ∑ k ∈ range (K + 1), f (Real.cos (k * π / K)) / HM.FunctionApproximation.chebLobC K k

/-- HM, (14.20), p. 800, the printed form: for `K ≥ 1`,
`I_K = (π/K)[½ f(z̄₀) + f(z̄₁) + ⋯ + f(z̄_{K−1}) + ½ f(z̄_K)]`. -/
theorem eq_14_20 {K : ℕ} (hK : 0 < K) (f : ℝ → ℝ) :
    gcLobatto K f = π / K * (f (Real.cos (0 * π / K)) / 2 +
      ∑ k ∈ range (K - 1), f (Real.cos ((k + 1 : ℕ) * π / K)) + f (Real.cos (K * π / K)) / 2) := by
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by omega⟩
  rw [gcLobatto, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [HM.FunctionApproximation.chebLobC, Nat.cast_zero, true_or, ↓reduceIte, or_true,
    Nat.add_sub_cancel]
  have hmid : ∀ k ∈ range N, f (Real.cos (((k + 1 : ℕ) : ℝ) * π / ((N + 1 : ℕ) : ℝ))) /
      (if k + 1 = 0 ∨ k + 1 = N + 1 then (2 : ℝ) else 1) =
      f (Real.cos (((k + 1 : ℕ) : ℝ) * π / ((N + 1 : ℕ) : ℝ))) := by
    intro k hk
    have : ¬ (k + 1 = 0 ∨ k + 1 = N + 1) := by
      have := Finset.mem_range.mp hk; omega
    simp only [this, ↓reduceIte, div_one]
  rw [Finset.sum_congr rfl hmid]
  push_cast
  ring

/-- HM, (14.20), p. 800: the Gauss–Lobatto–Chebyshev rule is exact for every polynomial of degree
`≤ 2K − 1` (`K ≥ 1`). -/
theorem eq_14_20_exact {K : ℕ} (hK : 0 < K) {p : ℝ[X]} (hp : p.natDegree < 2 * K) :
    ∫ z in Set.Icc (-1) 1, p.eval z * (√(1 - z ^ 2))⁻¹ = gcLobatto K p.eval := by
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  rw [Miao.NumericalMethods.nq_chebyshev_substitution]
  have hT : ∀ k < 2 * K, ∫ θ in (0 : ℝ)..π, (T ℝ k).eval (Real.cos θ) =
      ∑ j ∈ range (K + 1), (π / K / HM.FunctionApproximation.chebLobC K j) *
        (T ℝ k).eval (Real.cos (j * π / K)) := by
    intro k hk
    simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    rw [Miao.NumericalMethods.nq_integral_cos_nat_mul]
    have e : ∀ j ∈ range (K + 1), π / K / HM.FunctionApproximation.chebLobC K j *
        Real.cos (k * (j * π / K)) =
        π / K * (Real.cos ((k : ℝ) * (j * π / K)) / HM.FunctionApproximation.chebLobC K j) := by
      intro j _; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [HM.FunctionApproximation.cheb_lobatto_cos_sum_zero hK 0 (Or.inl rfl)]
      simp only [↓reduceIte]
      field_simp
    · rw [HM.FunctionApproximation.cheb_lobatto_cos_sum hk1 hk]
      simp [hk1.ne']
  rw [gc_exact_of_T (range (K + 1)) _ _ hT p.natDegree p rfl hp, gcLobatto, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Change of variables and Gauss–Chebyshev rules on boxes

HM, §14.3.2, pp. 800–801, (14.21)–(14.23).

* (14.21): the change of variables formula `∫_{h(X)} f(y) dy = ∫_X f(h(x)) |det J(h)(x)| dx` for
  `h` injective and differentiable on a measurable `X ⊆ ℝⁿ` (`eq_14_21`, Mathlib's
  `integral_image_eq_integral_abs_det_fderiv_smul`).
* p. 801: with `ψ = ξ` of (13.28a), `ψ′ = (b − a)/2` and `∫ₐᵇ f = ((b − a)/2) ∫₋₁¹ f(ψ(z)) dz`
  (`gcv_interval`).
* (14.22), corrected: if `f(ψ(z))√(1 − z²)` is a polynomial of degree `< 2K` on `(−1, 1)`, then
  `∫ₐᵇ f = π(b − a)/(2K) ∑ₖ f(ψ(z⁰ₖ))√(1 − (z⁰ₖ)²)` (`eq_14_22`); the printed prefactor
  `π(b − a)/(2n)` is right only for `n = K` (`eq_14_22_printed`).
* (14.23): the product rule on `[a₁, b₁] × ⋯ × [a_d, b_d]` is exact for products
  `∏ᵢ fᵢ(xᵢ)` of functions each satisfying the hypothesis of (14.22) (`eq_14_23`).

**Departures.** The book requires `X, Y` bounded and `J(h)` nonsingular; Mathlib's formula needs
neither. The box integral is the integral against the product of the Lebesgue measures on the
`(aᵢ, bᵢ]` (the endpoints are null).
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real

/-- HM, (14.21), p. 800: for `h` injective on a measurable `X ⊆ ℝⁿ` with derivative `J(h)(x)`
within `X`, `∫_{h(X)} f(y) dy = ∫_X |det J(h)(x)| f(h(x)) dx` (every `f`). -/
theorem eq_14_21 {n : ℕ} {X : Set (Fin n → ℝ)} (hX : MeasurableSet X)
    {h : (Fin n → ℝ) → Fin n → ℝ} {J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hJ : ∀ x ∈ X, HasFDerivWithinAt h (J x) X x) (hinj : Set.InjOn h X)
    (f : (Fin n → ℝ) → ℝ) :
    ∫ y in h '' X, f y = ∫ x in X, |(J x).det| * f (h x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hX hJ hinj f]
  rfl

/-- HM, p. 801: with `ψ(z) = a + (1 + z)(b − a)/2` (13.28a), `ψ′(z) = (b − a)/2` and
`∫ₐᵇ f(x) dx = ((b − a)/2) ∫₋₁¹ f(ψ(z)) dz`. -/
theorem gcv_interval {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) :
    HasDerivAt (HM.FunctionApproximation.chebXi a b) ((b - a) / 2) 0 ∧
      ∫ x in a..b, f x =
        (b - a) / 2 * ∫ z in (-1 : ℝ)..1, f (HM.FunctionApproximation.chebXi a b z) := by
  have hc : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) two_ne_zero
  have hψ : ∀ z, HM.FunctionApproximation.chebXi a b z = (b - a) / 2 * z + (a + b) / 2 := by
    intro z; rw [HM.FunctionApproximation.chebXi]; ring
  constructor
  · have : HM.FunctionApproximation.chebXi a b = fun z => (b - a) / 2 * z + (a + b) / 2 :=
      funext hψ
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((b - a) / 2)).add_const ((a + b) / 2)
  · simp_rw [hψ]
    rw [intervalIntegral.integral_comp_mul_add (fun x => f x) hc, smul_eq_mul]
    have e1 : (b - a) / 2 * -1 + (a + b) / 2 = a := by ring
    have e2 : (b - a) / 2 * 1 + (a + b) / 2 = b := by ring
    rw [e1, e2]
    field_simp

/-- The Gauss–Chebyshev nodes lie in `(−1, 1)`. -/
theorem gcv_node_mem {K : ℕ} (k : Fin K) :
    Miao.NumericalMethods.nqChebNode K k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos k
  have h1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  set θ := (2 * (k : ℝ) + 1) * π / (2 * K) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < π := by rw [hθ, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  rw [Miao.NumericalMethods.nqChebNode, ← hθ]
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rwa [Real.cos_pi] at this
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
    rwa [Real.cos_zero] at this

/-- HM, (14.22), p. 801 (corrected prefactor `π(b − a)/(2K)`): if `f(ψ(z))√(1 − z²) = q(z)` on
`(−1, 1)` for a polynomial `q` of degree `< 2K`, then
`∫ₐᵇ f(x) dx = π(b − a)/(2K) ∑ₖ f(ψ(z⁰ₖ)) √(1 − (z⁰ₖ)²)`. -/
theorem eq_14_22 {K : ℕ} (hK : 0 < K) {a b : ℝ} (hab : a ≠ b) {f : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree < 2 * K)
    (hfq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, f (HM.FunctionApproximation.chebXi a b z) * √(1 - z ^ 2) =
      q.eval z) :
    ∫ x in a..b, f x = π * (b - a) / (2 * K) *
      ∑ k : Fin K, f (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
        √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) := by
  rw [(gcv_interval hab f).2]
  have hI : ∫ z in (-1 : ℝ)..1, f (HM.FunctionApproximation.chebXi a b z) =
      ∫ z in Set.Icc (-1) 1, q.eval z * (√(1 - z ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
    rw [← hfq z hz]
    field_simp
  rw [hI, Miao.NumericalMethods.nq_chebyshev_exact hK hq, Miao.NumericalMethods.nqQuad,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hfq _ (gcv_node_mem k)]
  ring

/-- HM, (14.22), p. 801, as printed: with `f(x) = (1 − ψ⁻¹(x)²)^{−1/2}` (so `f(ψ(z))√(1 − z²) = 1`)
the formula with prefactor `π(b − a)/(2n)` and `K` nodes equals `∫ₐᵇ f` if and only if `n = K`. -/
theorem eq_14_22_printed {K n : ℕ} (hK : 0 < K) (hn : 0 < n) {a b : ℝ} (hab : a < b) :
    π * (b - a) / (2 * n) *
        ∑ k : Fin K, (fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹)
          (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
          √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) =
      ∫ x in a..b, (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹ ↔ n = K := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hinv : ∀ z, HM.FunctionApproximation.chebXiInv a b
      (HM.FunctionApproximation.chebXi a b z) = z := by
    intro z
    rw [HM.FunctionApproximation.chebXiInv, HM.FunctionApproximation.chebXi]
    field_simp
    ring
  have hone : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (√(1 - HM.FunctionApproximation.chebXiInv a b (HM.FunctionApproximation.chebXi a b z) ^ 2))⁻¹
        * √(1 - z ^ 2) = (1 : ℝ[X]).eval z := by
    intro z hz
    rw [hinv, eval_one]
    have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
    field_simp
  have hex := eq_14_22 hK hab.ne
    (f := fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹) (q := 1)
    (by rw [natDegree_one]; omega) hone
  have hsum : ∑ k : Fin K, (fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹)
      (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
        √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) = K := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hone _ (gcv_node_mem k), eval_one]]
    simp
  rw [hex, hsum]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpba : 0 < π * (b - a) := mul_pos pi_pos (by linarith)
  constructor
  · intro h
    field_simp at h
    have : (K : ℝ) = n := by nlinarith
    exact_mod_cast this.symm
  · intro h; rw [h]

/-- HM, (14.23), p. 801: on the box `[a₁, b₁] × ⋯ × [a_d, b_d]` the Gauss–Chebyshev product rule
`π^d ∏ᵢ(bᵢ − aᵢ)/(2m)^d ∑_{k₁…k_d} f(ψ(z⁰_{k₁}), …) ∏ᵢ √(1 − (z⁰_{kᵢ})²)` is exact for
`f(x) = ∏ᵢ fᵢ(xᵢ)` when each `fᵢ(ψᵢ(z))√(1 − z²)` is a polynomial of degree `< 2m` on `(−1, 1)`. -/
theorem eq_14_23 {d m : ℕ} (hm : 0 < m) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {f : Fin d → ℝ → ℝ} {q : Fin d → ℝ[X]} (hq : ∀ i, (q i).natDegree < 2 * m)
    (hfq : ∀ i, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      f i (HM.FunctionApproximation.chebXi (a i) (b i) z) * √(1 - z ^ 2) = (q i).eval z) :
    ∫ x, ∏ i, f i (x i) ∂(Measure.pi fun i => volume.restrict (Set.Ioc (a i) (b i))) =
      π ^ d * (∏ i, (b i - a i)) / (2 * m) ^ d *
        ∑ k : Fin d → Fin m, ∏ i, (f i (HM.FunctionApproximation.chebXi (a i) (b i)
          (Miao.NumericalMethods.nqChebNode m (k i))) *
            √(1 - Miao.NumericalMethods.nqChebNode m (k i) ^ 2)) := by
  rw [integral_fintype_prod_eq_prod]
  have h1 : ∀ i, ∫ x, f i x ∂(volume.restrict (Set.Ioc (a i) (b i))) =
      π * (b i - a i) / (2 * m) * ∑ k : Fin m, f i (HM.FunctionApproximation.chebXi (a i) (b i)
        (Miao.NumericalMethods.nqChebNode m k)) *
          √(1 - Miao.NumericalMethods.nqChebNode m k ^ 2) := by
    intro i
    rw [← eq_14_22 hm (hab i).ne (hq i) (hfq i), intervalIntegral.integral_of_le (hab i).le]
  have hc : ∏ i, π * (b i - a i) / (2 * m) = π ^ d * (∏ i, (b i - a i)) / (2 * m) ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ, hc]

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Fully symmetric monomial rules

HM, §14.3.3, pp. 801–803 and §14.4.3, pp. 806–809: Stroud's monomial rules. All six rules of the
chapter, (14.25), (14.26), (14.34), (14.36), (14.38) and (14.40), are of the form

`A₀ g(0) + A₁ ∑ᵢ [g(r eᵢ) + g(−r eᵢ)] + A₂ ∑_{v ∈ V} g(t v) + A₃ ∑_{s ∈ S} g(s)`

with `V = {−1, 1}ⁿ` (the `2ⁿ` vertices) and `S` the `2n(n − 1)` points with two nonzero
coordinates `±s` (`msRule`). A rule has degree `d` (HM, p. 802, after Stroud) if it is exact for all
monomials `z^α = ∏ₖ zₖ^{αₖ}` with `|α| ≤ d` and not for some monomial of degree `d + 1`
(`msHasDegree`). For a product weight whose one-dimensional moments `G(k)` vanish for odd `k`,
the integral of `z^α` is `∏ₖ G(αₖ)`.

* `ms_rule_odd`: the rule vanishes on every monomial with an odd exponent;
* `ms_rule_zero`, `ms_rule_single`, `ms_rule_pair22`: its values on `1`, `z_p^a` (`a` even) and
  `z_p² z_q²`;
* `ms_even_classify`: an even `α` with `|α| ≤ 5` is `0`, `2e_p`, `4e_p` or `2e_p + 2e_q`;
* `ms_exact3`, `ms_exact5`: two (respectively four) scalar moment conditions make the rule exact
  for every monomial of degree `≤ 3` (respectively `≤ 5`);
* `ms_pairSum_card`: `S` has `2n(n − 1)` points, as the book states.
-/

namespace HM.DifferentiationIntegration

open Finset

/-- HM, p. 802: the monomial `z^α = z₁^{α₁} ⋯ zₙ^{αₙ}`. -/
def msMono {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℝ) : ℝ := ∏ k, z k ^ α k

/-- The sign `+1` or `−1` attached to a Boolean. -/
def msSgn (b : Bool) : ℝ := if b then 1 else -1

/-- The axis sum `∑ᵢ [g(r eᵢ) + g(−r eᵢ)]`. -/
def msAxisSum {n : ℕ} (r : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i, (g (Pi.single i r) + g (Pi.single i (-r)))

/-- The vertex `t v` of `t · {−1, 1}ⁿ` indexed by `σ`. -/
def msVertex {n : ℕ} (t : ℝ) (σ : Fin n → Bool) : Fin n → ℝ := fun k => t * msSgn (σ k)

/-- The vertex sum `∑_{v ∈ V} g(t v)`, `V = {−1, 1}ⁿ` (HM, p. 803). -/
def msVertexSum {n : ℕ} (t : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, g (msVertex t σ)

/-- The point of `S` with `±s` in coordinates `i < j` (HM, p. 807). -/
def msPairNode {n : ℕ} (s : ℝ) (i j : Fin n) (b : Bool × Bool) : Fin n → ℝ :=
  Pi.single i (s * msSgn b.1) + Pi.single j (s * msSgn b.2)

/-- HM, p. 807: the sum over `S`, the points obtained by replacing two coordinates `i < j` of the
zero vector by `(±s, ±s)`. -/
def msPairSum {n : ℕ} (s : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool, g (msPairNode s i j b)

/-- The fully symmetric rule
`A₀ g(0) + A₁ ∑ᵢ [g(reᵢ) + g(−reᵢ)] + A₂ ∑_{v ∈ V} g(tv) + A₃ ∑_{s ∈ S} g(s)`. -/
def msRule {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  A₀ * g 0 + A₁ * msAxisSum r g + A₂ * msVertexSum t g + A₃ * msPairSum s g

/-- HM, p. 802 (Stroud): a rule `R` has degree `d` for the integral `I` if it is exact for all
monomials of degree `≤ d` and not exact for some monomial of degree `d + 1`. -/
def msHasDegree {n : ℕ} (R I : (Fin n → ℕ) → ℝ) (d : ℕ) : Prop :=
  (∀ α : Fin n → ℕ, ∑ k, α k ≤ d → R α = I α) ∧ ∃ α : Fin n → ℕ, ∑ k, α k = d + 1 ∧ R α ≠ I α

/-- `∑_b (c · sgn b)^a = cᵃ (1 + (−1)ᵃ)`. -/
theorem ms_sgn_pow_sum (c : ℝ) (a : ℕ) :
    ∑ b : Bool, (c * msSgn b) ^ a = c ^ a * (1 + (-1) ^ a) := by
  rw [Fintype.sum_bool]
  simp only [msSgn, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg, neg_pow c]
  ring

/-- Flipping the sign of coordinate `k` multiplies `z^α` by `(−1)^{αₖ}`. -/
theorem ms_mono_flip {n : ℕ} (α : Fin n → ℕ) (z : Fin n → ℝ) (k : Fin n) :
    msMono α (Function.update z k (-z k)) = (-1) ^ α k * msMono α z := by
  unfold msMono
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), ← Finset.mul_prod_erase univ _ (mem_univ k),
    Function.update_self]
  rw [Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]]
  rw [neg_pow]
  ring

/-- `z^α = 0` when `zₖ = 0` and `αₖ ≠ 0`. -/
theorem ms_mono_eq_zero {n : ℕ} {α : Fin n → ℕ} {z : Fin n → ℝ} {k : Fin n} (hz : z k = 0)
    (hα : α k ≠ 0) : msMono α z = 0 :=
  Finset.prod_eq_zero (mem_univ k) (by rw [hz]; exact zero_pow hα)

/-- `z^α` for `α = a e_p` is `z_pᵃ`. -/
theorem ms_mono_single {n : ℕ} (p : Fin n) (a : ℕ) (z : Fin n → ℝ) :
    msMono (Pi.single p a) z = z p ^ a := by
  unfold msMono
  rw [Finset.prod_eq_single p (fun k _ hk => by rw [Pi.single_eq_of_ne hk, pow_zero])
    (fun h => absurd (mem_univ p) h), Pi.single_eq_same]

/-- `z^α` for `α = a e_p + b e_q` is `z_pᵃ z_qᵇ`. -/
theorem ms_mono_two {n : ℕ} (p q : Fin n) (a b : ℕ) (z : Fin n → ℝ) :
    msMono (Pi.single p a + Pi.single q b) z = z p ^ a * z q ^ b := by
  have : msMono (Pi.single p a + Pi.single q b) z =
      msMono (Pi.single p a) z * msMono (Pi.single q b) z := by
    unfold msMono
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by rw [Pi.add_apply, pow_add]
  rw [this, ms_mono_single, ms_mono_single]

/-- The vertex sum of a monomial: `∑_{v ∈ V} (tv)^α = t^{|α|} ∏ₖ (1 + (−1)^{αₖ})`. -/
theorem ms_vertexSum_mono {n : ℕ} (α : Fin n → ℕ) (t : ℝ) :
    msVertexSum t (msMono α) = t ^ (∑ k, α k) * ∏ k, (1 + (-1) ^ α k) := by
  unfold msVertexSum msMono msVertex
  have h := Finset.prod_univ_sum (t := fun _ : Fin n => (univ : Finset Bool))
    (fun (k : Fin n) (b : Bool) => (t * msSgn b) ^ α k)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp_rw [ms_sgn_pow_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- The number of points of `S`: `∑ᵢ #{j > i} = n(n − 1)/2`, so `S` has `2n(n − 1)` points. -/
theorem ms_pairSum_card (n : ℕ) : 2 * ∑ i : Fin n, #(Ioi i) = n * (n - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
  have h : ∑ j ∈ range n, (n - 1 - j) = ∑ j ∈ range n, j := Finset.sum_range_reflect (fun i => i) n
  rw [h, mul_comm, Finset.sum_range_id_mul_two]

/-- HM, p. 807: the set `S` has `2n(n − 1)` elements (counting the sum's terms). -/
theorem ms_pairSum_one (n : ℕ) (s : ℝ) :
    msPairSum (n := n) s (fun _ => 1) = 2 * n * (n - 1 : ℕ) := by
  have h' : (2 : ℝ) * ∑ i : Fin n, (#(Ioi i) : ℝ) = n * (n - 1 : ℕ) := by
    exact_mod_cast ms_pairSum_card n
  unfold msPairSum
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_mul]
  push_cast
  linear_combination 2 * h'

/-- `∑ᵢ ∑_{j > i} ([p = i] + [p = j]) = n − 1`: the points of `S` with a nonzero `p`-th coordinate
come from `n − 1` pairs. -/
theorem ms_pair_count {n : ℕ} (p : Fin n) :
    ∑ i : Fin n, ∑ j ∈ Ioi i, ((if p = i then 1 else 0) + (if p = j then 1 else 0) : ℝ) =
      (n - 1 : ℕ) := by
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ _j ∈ Ioi i, (if p = i then (1 : ℝ) else 0) = #(Ioi p) := by
    simp only [sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have h2 : ∑ i : Fin n, ∑ j ∈ Ioi i, (if p = j then (1 : ℝ) else 0) = #(Iio p) := by
    simp_rw [Finset.sum_ite_eq, Finset.mem_Ioi]
    rw [Finset.sum_boole]
    congr 2
    ext i
    simp
  rw [h1, h2, Fin.card_Ioi, Fin.card_Iio]
  have := p.isLt
  rw [← Nat.cast_add]
  congr 1
  omega

/-- On a monomial with an odd exponent the rule vanishes. -/
theorem ms_rule_odd {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) {α : Fin n → ℕ} {k : Fin n}
    (hk : Odd (α k)) : msRule A₀ A₁ r A₂ t A₃ s (msMono α) = 0 := by
  have hk0 : α k ≠ 0 := fun h => by rw [h] at hk; exact Nat.not_odd_zero hk
  have hneg : (-1 : ℝ) ^ α k = -1 := hk.neg_one_pow
  -- the origin
  have h0 : msMono α 0 = 0 := ms_mono_eq_zero (k := k) rfl hk0
  -- the axis sum
  have hax : msAxisSum r (msMono α) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = k
    · subst hi
      have e : (Pi.single i (-r) : Fin n → ℝ) = Function.update (Pi.single i r) i
          (-(Pi.single i r : Fin n → ℝ) i) := by
        rw [Pi.single_eq_same]; ext l; by_cases hl : l = i <;> simp [hl]
      rw [e, ms_mono_flip, hneg]; ring
    · rw [ms_mono_eq_zero (k := k) (Pi.single_eq_of_ne (Ne.symm hi) _) hk0,
        ms_mono_eq_zero (k := k) (Pi.single_eq_of_ne (Ne.symm hi) _) hk0, add_zero]
  -- the vertex sum
  have hv : msVertexSum t (msMono α) = 0 := by
    rw [ms_vertexSum_mono]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ k) ?_)
    rw [hneg]; ring
  -- the pair sum
  have hp : msPairSum s (msMono α) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    rw [Fintype.sum_prod_type]
    by_cases hki : k = i
    · subst hki
      rw [Fintype.sum_bool]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      have e : msPairNode s k j (false, b) = Function.update (msPairNode s k j (true, b)) k
          (-(msPairNode s k j (true, b)) k) := by
        ext l
        by_cases hl : l = k
        · subst hl; simp [msPairNode, msSgn, Pi.single_eq_of_ne hij]
        · simp [msPairNode, Function.update_of_ne hl, Pi.single_eq_of_ne hl]
      rw [e, ms_mono_flip, hneg]; ring
    · by_cases hkj : k = j
      · subst hkj
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Fintype.sum_bool]
        have e : msPairNode s i k (a, false) = Function.update (msPairNode s i k (a, true)) k
            (-(msPairNode s i k (a, true)) k) := by
          ext l
          by_cases hl : l = k
          · subst hl; simp [msPairNode, msSgn, Pi.single_eq_of_ne (Ne.symm hij)]
          · simp [msPairNode, Function.update_of_ne hl, Pi.single_eq_of_ne hl]
        rw [e, ms_mono_flip, hneg]; ring
      · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        refine ms_mono_eq_zero ?_ hk0
        simp [msPairNode, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  rw [msRule, h0, hax, hv, hp]
  ring

/-- The rule on the constant `1`: `A₀ + 2nA₁ + 2ⁿA₂ + 2n(n − 1)A₃`. -/
theorem ms_rule_zero {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (0 : Fin n → ℕ)) =
      A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ := by
  have h1 : msMono (0 : Fin n → ℕ) = fun _ => 1 := by
    funext z; simp [msMono]
  rw [msRule, h1, ms_pairSum_one]
  simp only [msAxisSum, msVertexSum, sum_const, card_univ, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_bool, prod_const, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The rule on `z_pᵃ`, `a > 0` even: `2rᵃA₁ + 2ⁿtᵃA₂ + 4(n − 1)sᵃA₃`. -/
theorem ms_rule_single {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) (p : Fin n) {a : ℕ} (ha : 0 < a)
    (hae : Even a) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (Pi.single p a)) =
      2 * r ^ a * A₁ + 2 ^ n * t ^ a * A₂ + 4 * (n - 1 : ℕ) * s ^ a * A₃ := by
  have hpow : ∀ c : ℝ, (-c) ^ a = c ^ a := fun c => hae.neg_pow c
  have h0 : msMono (Pi.single p a) (0 : Fin n → ℝ) = 0 := by
    rw [ms_mono_single]; simp [zero_pow ha.ne']
  have hax : msAxisSum r (msMono (Pi.single p a)) = 2 * r ^ a := by
    unfold msAxisSum
    simp_rw [ms_mono_single]
    rw [Finset.sum_eq_single p]
    · rw [Pi.single_eq_same, Pi.single_eq_same, hpow]; ring
    · intro i _ hi
      rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne (Ne.symm hi), zero_pow ha.ne']
      ring
    · intro h; exact absurd (mem_univ p) h
  have hv : msVertexSum t (msMono (Pi.single p a)) = 2 ^ n * t ^ a := by
    rw [ms_vertexSum_mono]
    have hs : ∑ k, (Pi.single p a : Fin n → ℕ) k = a := by
      rw [Finset.sum_eq_single p (fun k _ hk => Pi.single_eq_of_ne hk _)
        (fun h => absurd (mem_univ p) h), Pi.single_eq_same]
    have hprod : ∏ k, (1 + (-1 : ℝ) ^ (Pi.single p a : Fin n → ℕ) k) = 2 ^ n := by
      rw [Finset.prod_eq_pow_card (b := 2) fun k _ => ?_]
      · simp
      · by_cases hk : k = p
        · subst hk; rw [Pi.single_eq_same, hae.neg_one_pow]; norm_num
        · rw [Pi.single_eq_of_ne hk]; norm_num
    rw [hs, hprod]; ring
  have hp : msPairSum s (msMono (Pi.single p a)) = 4 * (n - 1 : ℕ) * s ^ a := by
    unfold msPairSum
    simp_rw [ms_mono_single]
    have hterm : ∀ i, ∀ j ∈ Ioi i, ∑ b : Bool × Bool, (msPairNode s i j b p) ^ a =
        4 * s ^ a * ((if p = i then 1 else 0) + (if p = j then 1 else 0)) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      rw [Fintype.sum_prod_type]
      by_cases hpi : p = i
      · subst hpi
        simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
          ↓reduceIte, hij, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
        rw [← Finset.mul_sum, ms_sgn_pow_sum, hae.neg_one_pow]
        push_cast; ring
      · by_cases hpj : p = j
        · subst hpj
          simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpi, zero_add,
            ↓reduceIte, hpi]
          simp_rw [ms_sgn_pow_sum, hae.neg_one_pow]
          simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj,
            add_zero, zero_pow ha.ne', sum_const_zero, hpi, hpj, ↓reduceIte]
          ring
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i)]
    simp_rw [← Finset.mul_sum]
    rw [ms_pair_count]
    ring
  rw [msRule, h0, hax, hv, hp]
  ring

/-- The rule on `z_p² z_q²`, `p ≠ q`: `2ⁿt⁴A₂ + 4s⁴A₃`. -/
theorem ms_rule_pair22 {n : ℕ} (A₀ A₁ r A₂ t A₃ s : ℝ) {p q : Fin n} (hpq : p ≠ q) :
    msRule A₀ A₁ r A₂ t A₃ s (msMono (Pi.single p 2 + Pi.single q 2)) =
      2 ^ n * t ^ 4 * A₂ + 4 * s ^ 4 * A₃ := by
  have h0 : msMono (Pi.single p 2 + Pi.single q 2) (0 : Fin n → ℝ) = 0 := by
    rw [ms_mono_two]; simp
  have hax : msAxisSum r (msMono (Pi.single p 2 + Pi.single q 2)) = 0 := by
    unfold msAxisSum
    simp_rw [ms_mono_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = p
    · subst hi
      rw [Pi.single_eq_of_ne (Ne.symm hpq), Pi.single_eq_of_ne (Ne.symm hpq)]; ring
    · rw [Pi.single_eq_of_ne (Ne.symm hi), Pi.single_eq_of_ne (Ne.symm hi)]; ring
  have hv : msVertexSum t (msMono (Pi.single p 2 + Pi.single q 2)) = 2 ^ n * t ^ 4 := by
    rw [ms_vertexSum_mono]
    have hs : ∑ k, (Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k = 4 := by
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [Finset.sum_pi_single', Finset.sum_pi_single']
      simp
    have hprod : ∏ k, (1 + (-1 : ℝ) ^ (Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) = 2 ^ n := by
      rw [Finset.prod_eq_pow_card (b := 2) fun k _ => ?_]
      · simp
      · have he : Even ((Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) := by
          simp only [Pi.add_apply]
          refine Even.add ?_ ?_ <;>
          · rw [Pi.single_apply]; split_ifs <;> simp
        rw [he.neg_one_pow]; norm_num
    rw [hs, hprod]; ring
  have hp : msPairSum s (msMono (Pi.single p 2 + Pi.single q 2)) = 4 * s ^ 4 := by
    unfold msPairSum
    simp_rw [ms_mono_two]
    have hterm : ∀ i, ∀ j ∈ Ioi i, ∑ b : Bool × Bool,
        (msPairNode s i j b p) ^ 2 * (msPairNode s i j b q) ^ 2 =
        if (p = i ∧ q = j) ∨ (q = i ∧ p = j) then 4 * s ^ 4 else 0 := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      have hsq : ∀ b : Bool, (s * msSgn b) ^ 2 = s ^ 2 := by
        intro b; cases b <;> simp [msSgn]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne (Ne.symm hij), add_zero, zero_add, hsq]
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
        · simp only [msPairNode, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne (Ne.symm hij), add_zero, zero_add, hsq]
          simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      · push Not at h
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hpi : p = i
        · have hqj : q ≠ j := h.1 hpi
          have hqi : q ≠ i := fun e => hpq (hpi.trans e.symm)
          simp [msPairNode, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj]
        · by_cases hpj : p = j
          · have hqi : q ≠ i := fun e => h.2 e hpj
            have hqj : q ≠ j := fun e => hpq (hpj.trans e.symm)
            simp [msPairNode, Pi.single_eq_of_ne hqi, Pi.single_eq_of_ne hqj]
          · simp [msPairNode, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hpj]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hterm i)]
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro j _ hj; simp [Ne.symm hj, Ne.symm hpq]
        · intro h; exact absurd (Finset.mem_Ioi.mpr hlt) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij := Finset.mem_Ioi.mp hj
        have : ¬ ((p = i ∧ q = j) ∨ (q = i ∧ p = j)) := by
          rintro (⟨h1, -⟩ | ⟨rfl, rfl⟩)
          · exact hi h1.symm
          · exact absurd (hlt.trans hij) (lt_irrefl _)
        simp [this]
      · intro h; exact absurd (mem_univ p) h
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro j _ hj; simp [Ne.symm hj, hpq]
        · intro h; exact absurd (Finset.mem_Ioi.mpr hlt) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j hj => ?_
        have hij := Finset.mem_Ioi.mp hj
        have : ¬ ((p = i ∧ q = j) ∨ (q = i ∧ p = j)) := by
          rintro (⟨rfl, rfl⟩ | ⟨h1, -⟩)
          · exact absurd (hlt.trans hij) (lt_irrefl _)
          · exact hi h1.symm
        simp [this]
      · intro h; exact absurd (mem_univ q) h
  rw [msRule, h0, hax, hv, hp]
  ring

/-- `∏ₖ G((a e_p)ₖ) = G(a) G(0)^{n−1}`. -/
theorem ms_prod_single {n : ℕ} (G : ℕ → ℝ) (p : Fin n) (a : ℕ) :
    ∏ k, G ((Pi.single p a : Fin n → ℕ) k) = G a * G 0 ^ (n - 1) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ p), Pi.single_eq_same]
  rw [Finset.prod_congr rfl fun k hk => by rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)],
    Finset.prod_const, Finset.card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]

/-- `∏ₖ G((2e_p + 2e_q)ₖ) = G(2)² G(0)^{n−2}` for `p ≠ q`. -/
theorem ms_prod_pair {n : ℕ} (G : ℕ → ℝ) {p q : Fin n} (hpq : p ≠ q) :
    ∏ k, G ((Pi.single p 2 + Pi.single q 2 : Fin n → ℕ) k) = G 2 * G 2 * G 0 ^ (n - 2) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ p),
    ← Finset.mul_prod_erase (univ.erase p) _ (Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩)]
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq,
    Pi.single_eq_of_ne (Ne.symm hpq), add_zero, zero_add]
  rw [Finset.prod_congr rfl fun k hk => by
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
      Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpq, mem_univ q⟩),
    Finset.card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin,
    show n - 1 - 1 = n - 2 by omega]
  ring

/-- An exponent vector with all entries even and `|α| ≤ 5` is `0`, `2e_p`, `4e_p` or
`2e_p + 2e_q` with `p ≠ q`. -/
theorem ms_even_classify {n : ℕ} {α : Fin n → ℕ} (he : ∀ k, Even (α k)) (hd : ∑ k, α k ≤ 5) :
    α = 0 ∨ (∃ p, α = Pi.single p 2) ∨ (∃ p, α = Pi.single p 4) ∨
      ∃ p q, p ≠ q ∧ α = Pi.single p 2 + Pi.single q 2 := by
  classical
  set S := univ.filter (fun k => α k ≠ 0) with hS
  have hsum : ∑ k, α k = ∑ k ∈ S, α k := (Finset.sum_filter_ne_zero _).symm
  have h2 : ∀ k ∈ S, 2 ≤ α k := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    obtain ⟨m, hm⟩ := he k
    omega
  have hcard : S.card * 2 ≤ ∑ k ∈ S, α k := by
    have := Finset.card_nsmul_le_sum S α 2 h2
    rwa [smul_eq_mul] at this
  have hzero : ∀ k, k ∉ S → α k = 0 := fun k hk => by simpa [hS] using hk
  obtain hc | hc | hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · left
    funext k
    exact hzero k (by rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty k)
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hsp : ∑ k, α k = α p := by rw [hsum, hp, Finset.sum_singleton]
    have hfun : α = Pi.single p (α p) := by
      funext k
      by_cases hk : k = p
      · subst hk; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk]
        exact hzero k (by rw [hp]; simpa using hk)
    have hpS : p ∈ S := by rw [hp]; exact Finset.mem_singleton_self p
    have h2p := h2 p hpS
    obtain ⟨m, hm⟩ := he p
    rcases (by omega : α p = 2 ∨ α p = 4) with h | h
    · exact Or.inr (Or.inl ⟨p, by rw [hfun, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, by rw [hfun, h]⟩))
  · obtain ⟨p, q, hpq, hpqS⟩ := Finset.card_eq_two.mp hc
    have hsp : ∑ k, α k = α p + α q := by rw [hsum, hpqS, Finset.sum_pair hpq]
    have hpS : p ∈ S := by rw [hpqS]; simp
    have hqS : q ∈ S := by rw [hpqS]; simp
    have hp2 := h2 p hpS
    have hq2 := h2 q hqS
    obtain ⟨m₁, hm₁⟩ := he p
    obtain ⟨m₂, hm₂⟩ := he q
    have hap : α p = 2 := by omega
    have haq : α q = 2 := by omega
    refine Or.inr (Or.inr (Or.inr ⟨p, q, hpq, ?_⟩))
    funext k
    simp only [Pi.add_apply]
    by_cases hk : k = p
    · subst hk; rw [Pi.single_eq_same, Pi.single_eq_of_ne hpq, hap]; rfl
    · by_cases hk' : k = q
      · subst hk'; rw [Pi.single_eq_same, Pi.single_eq_of_ne hk, haq]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk']
        exact hzero k (by rw [hpqS]; simp [hk, hk'])

/-- Exactness to degree 3: if the one-dimensional moments `G` vanish at odd orders and the rule
matches the integrals of `1` and `z₁²`, it is exact for every monomial of degree `≤ 3`. -/
theorem ms_exact3 {n : ℕ} {A₀ A₁ r A₂ t A₃ s : ℝ} (G : ℕ → ℝ) (hG : ∀ k, Odd k → G k = 0)
    (C0 : A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ = G 0 ^ n)
    (C2 : 2 * r ^ 2 * A₁ + 2 ^ n * t ^ 2 * A₂ + 4 * (n - 1 : ℕ) * s ^ 2 * A₃ =
      G 2 * G 0 ^ (n - 1)) :
    ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → msRule A₀ A₁ r A₂ t A₃ s (msMono α) = ∏ k, G (α k) := by
  intro α hα
  by_cases hodd : ∃ k, Odd (α k)
  · obtain ⟨k, hk⟩ := hodd
    rw [ms_rule_odd _ _ _ _ _ _ _ hk]
    exact (Finset.prod_eq_zero (mem_univ k) (hG _ hk)).symm
  push Not at hodd
  have he : ∀ k, Even (α k) := fun k => Nat.not_odd_iff_even.mp (hodd k)
  rcases ms_even_classify he (by omega) with h | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, q, hpq, h⟩
  · subst h
    rw [ms_rule_zero, C0]
    simp
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) even_two, ms_prod_single, ← C2]
  · subst h
    rw [Finset.sum_eq_single p (fun k _ hk => Pi.single_eq_of_ne hk _)
      (fun h => absurd (mem_univ p) h), Pi.single_eq_same] at hα
    omega
  · subst h
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hα
    rw [Finset.sum_pi_single', Finset.sum_pi_single'] at hα
    simp at hα

/-- Exactness to degree 5: with the further conditions on `z₁⁴` and `z₁²z₂²`, the rule is exact
for every monomial of degree `≤ 5`. -/
theorem ms_exact5 {n : ℕ} {A₀ A₁ r A₂ t A₃ s : ℝ} (G : ℕ → ℝ) (hG : ∀ k, Odd k → G k = 0)
    (C0 : A₀ + 2 * n * A₁ + 2 ^ n * A₂ + 2 * n * (n - 1 : ℕ) * A₃ = G 0 ^ n)
    (C2 : 2 * r ^ 2 * A₁ + 2 ^ n * t ^ 2 * A₂ + 4 * (n - 1 : ℕ) * s ^ 2 * A₃ =
      G 2 * G 0 ^ (n - 1))
    (C4 : 2 * r ^ 4 * A₁ + 2 ^ n * t ^ 4 * A₂ + 4 * (n - 1 : ℕ) * s ^ 4 * A₃ =
      G 4 * G 0 ^ (n - 1))
    (C22 : 2 ≤ n → 2 ^ n * t ^ 4 * A₂ + 4 * s ^ 4 * A₃ = G 2 * G 2 * G 0 ^ (n - 2)) :
    ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → msRule A₀ A₁ r A₂ t A₃ s (msMono α) = ∏ k, G (α k) := by
  intro α hα
  by_cases hodd : ∃ k, Odd (α k)
  · obtain ⟨k, hk⟩ := hodd
    rw [ms_rule_odd _ _ _ _ _ _ _ hk]
    exact (Finset.prod_eq_zero (mem_univ k) (hG _ hk)).symm
  push Not at hodd
  have he : ∀ k, Even (α k) := fun k => Nat.not_odd_iff_even.mp (hodd k)
  rcases ms_even_classify he hα with h | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, q, hpq, h⟩
  · subst h
    rw [ms_rule_zero, C0]
    simp
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) even_two, ms_prod_single, ← C2]
  · subst h
    rw [ms_rule_single _ _ _ _ _ _ _ p (by norm_num) (by decide), ms_prod_single, ← C4]
  · subst h
    have hn : 2 ≤ n := by
      have h1 : (p : ℕ) < n := p.isLt
      have h2 : (q : ℕ) < n := q.isLt
      have h3 : (p : ℕ) ≠ q := fun e => hpq (Fin.ext e)
      omega
    rw [ms_rule_pair22 _ _ _ _ _ _ _ hpq, ms_prod_pair G hpq, C22 hn]

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Monomial rules on the hypercube

HM, §14.3.3, pp. 801–803, (14.24)–(14.26) (Stroud (1971), pp. 230, 233). The integral over
`Cₙ = [−1, 1]ⁿ` with weight `1` (`cubeInt`) of a monomial is `∏ₖ ∫₋₁¹ z^{αₖ} dz`
(`cube_mono_integral`), with the one-dimensional moments `2/(k + 1)` for even `k` and `0` for odd
`k` (`cubeMoment`, `cube_moment_odd`, `cube_moment_even`).

* (14.25): the rule `B₀ f(0) + B₁ ∑ᵢ (f(eᵢ) + f(−eᵢ))`, `B₀ = 2ⁿ(3 − n)/3`, `B₁ = 2ⁿ/6`, has
  degree 3 (`eq_14_25`).
* (14.26): the rule with `r = √(2/5)`, `B₀ = 2ⁿ(8 − 5n)/9`, `B₁ = 2ⁿ·5/18`, `B₂ = 1/9` and the
  vertices `V` has degree 5 (`eq_14_26`).
* `cube_vertex_card`: `V` has `2ⁿ` distinct points (p. 803).

Both printed rules are correct; the node counts `2n + 1` and `2n + 2ⁿ + 1` are those of the sums.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Finset

/-- HM, p. 802: `I_{Cₙ}(f) = ∫_{[−1,1]ⁿ} f(x) dx`, the integral against the product of the
Lebesgue measures on `[−1, 1]`. -/
noncomputable def cubeInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ x, f x ∂(Measure.pi fun _ : Fin n => volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- The one-dimensional moments `∫₋₁¹ zᵏ dz`. -/
noncomputable def cubeMoment (k : ℕ) : ℝ := ∫ z in Set.Icc (-1 : ℝ) 1, z ^ k

/-- `∫₋₁¹ zᵏ dz = (1 − (−1)^{k+1})/(k + 1)`. -/
theorem cube_moment_eq (k : ℕ) : cubeMoment k = (1 - (-1) ^ (k + 1)) / (k + 1) := by
  rw [cubeMoment, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_pow]
  norm_num

/-- Odd moments vanish. -/
theorem cube_moment_odd {k : ℕ} (hk : Odd k) : cubeMoment k = 0 := by
  rw [cube_moment_eq, (hk.add_one).neg_one_pow]; ring

/-- Even moments are `2/(k + 1)`. -/
theorem cube_moment_even {k : ℕ} (hk : Even k) : cubeMoment k = 2 / (k + 1) := by
  rw [cube_moment_eq, (hk.add_one).neg_one_pow]; ring

/-- HM, p. 802: the integral of a monomial over `Cₙ` is `∏ₖ ∫₋₁¹ z^{αₖ} dz`. -/
theorem cube_mono_integral {n : ℕ} (α : Fin n → ℕ) :
    cubeInt (msMono α) = ∏ k, cubeMoment (α k) := by
  rw [cubeInt]
  exact integral_fintype_prod_eq_prod (fun k (x : ℝ) => x ^ α k)

/-- HM, p. 803: the set `V = {−1, 1}ⁿ` (scaled by `t ≠ 0`) has `2ⁿ` distinct points. -/
theorem cube_vertex_card (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (univ.image (msVertex (n := n) t)).card = 2 ^ n := by
  rw [card_image_of_injective _ (fun σ σ' h => ?_), card_univ, Fintype.card_pi,
    Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
  funext k
  have e := congrFun h k
  simp only [msVertex, mul_right_inj' ht, msSgn] at e
  cases hσ : σ k <;> cases hσ' : σ' k <;> simp_all <;> norm_num at e

/-- **(14.25)** (HM, p. 802; Stroud, p. 230): for `n ≥ 1` the rule
`B₀ f(0) + B₁ ∑ᵢ (f(eᵢ) + f(−eᵢ))`, `B₀ = 2ⁿ(3 − n)/3`, `B₁ = 2ⁿ/6`, has degree 3 for `I_{Cₙ}`. -/
theorem eq_14_25 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule (2 ^ n * (3 - n) / 3) (2 ^ n / 6) 1 0 0 0 0 (msMono α))
      (fun α => cubeInt (msMono α)) 3 := by
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  constructor
  · intro α hα
    beta_reduce
    rw [cube_mono_integral]
    refine ms_exact3 cubeMoment (fun k hk => cube_moment_odd hk) ?_ ?_ α hα
    · rw [cube_moment_even (by decide)]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow]; norm_num; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 4, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), cube_mono_integral,
      ms_prod_single, cube_moment_even (by decide), cube_moment_even (by decide)]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    norm_num
    intro h
    rw [pow_succ] at h
    have : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith

/-- **(14.26)** (HM, p. 802; Stroud, p. 233): for `n ≥ 1` the rule with `r = √(2/5)`,
`B₀ = 2ⁿ(8 − 5n)/9`, `B₁ = 2ⁿ·5/18`, `B₂ = 1/9`,
`B₀ f(0) + B₁ ∑ᵢ (f(reᵢ) + f(−reᵢ)) + B₂ ∑_{v ∈ V} f(v)`, has degree 5 for `I_{Cₙ}`. -/
theorem eq_14_26 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule (2 ^ n * (8 - 5 * n) / 9) (2 ^ n * 5 / 18) √(2 / 5)
        (1 / 9) 1
        0 0 (msMono α)) (fun α => cubeInt (msMono α)) 5 := by
  have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hr2 : √(2 / 5 : ℝ) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  have hr4 : √(2 / 5 : ℝ) ^ 4 = 4 / 25 := by
    rw [show √(2 / 5 : ℝ) ^ 4 = (√(2 / 5 : ℝ) ^ 2) ^ 2 by ring, hr2]; norm_num
  have hr6 : √(2 / 5 : ℝ) ^ 6 = 8 / 125 := by
    rw [show √(2 / 5 : ℝ) ^ 6 = (√(2 / 5 : ℝ) ^ 2) ^ 3 by ring, hr2]; norm_num
  constructor
  · intro α hα
    beta_reduce
    rw [cube_mono_integral]
    refine ms_exact5 cubeMoment (fun k hk => cube_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [cube_moment_even (by decide)]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow, hr2]; norm_num; ring
    · rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow, hr4]; norm_num; ring
    · intro h2
      have hpow2 : (2 : ℝ) ^ n = 4 * 2 ^ (n - 2) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      rw [cube_moment_even (by decide), cube_moment_even (by decide), hpow2]; norm_num; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), cube_mono_integral,
      ms_prod_single, cube_moment_even (by decide), cube_moment_even (by decide), hr6]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    norm_num
    intro h
    have : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Expectations of functions of Gaussian vectors

HM, §14.4.1, pp. 803–804, (14.27)–(14.29). For `x ~ N(µ, Σ)` with `Σ = ΩΩᵀ`, `Ω` nonsingular,
the density is `f(x) = (2π)^{−n/2} |Σ|^{−1/2} exp(−½ (x − µ)ᵀ Σ⁻¹ (x − µ))` (`geDensity`).

* `ge_quad`, `eq_14_28_standardise`: with `x = µ + √2 Ω z`, the exponent is `−zᵀz` and
  `|Σ|^{−1/2} = |Ω|⁻¹` (p. 804).
* `ge_gauss_integral`: `∫_{ℝⁿ} e^{−zᵀz} dz = π^{n/2}`.
* `eq_14_29`: `E g(x) = π^{−n/2} ∫ g(√2 Ωz + µ) e^{−zᵀz} dz` for every `g` (the change of
  variables (14.21) with Jacobian `√2 Ω`).
* `eq_14_27_mass`: the corrected density integrates to one; `eq_14_27_printed`: the printed
  constant `π^{−n/2}` gives total mass `2^{n/2} ≠ 1`.

**Departures.** (14.27) is printed with `π^{−n/2}`; the constant is `(2π)^{−n/2}` (the later
(14.29) with `π^{−n/2}` is correct, the `2^{n/2}` of the Jacobian cancels the 2). The book's
`var(x) := E(xxᵀ)` is `E[(x − µ)(x − µ)ᵀ]` (see `GaussHermite.gh_second_moment`). The integrals are
Bochner integrals over `ℝⁿ`; the existence of `Ω` (Cholesky or Jordan factor, Chapter 12) is
assumed.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real

/-- HM, (14.27), p. 803 (corrected constant): the density of `N(µ, ΩΩᵀ)`,
`(2π)^{−n/2} |ΩΩᵀ|^{−1/2} exp(−½ (x − µ)ᵀ (ΩΩᵀ)⁻¹ (x − µ))`. -/
noncomputable def geDensity {n : ℕ} (m : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ((√(2 * π)) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹ *
    Real.exp (-((x - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (x - m))) / 2)

/-- HM, (14.27), p. 803, as printed: the constant `π^{−n/2}` in place of `(2π)^{−n/2}`. -/
noncomputable def geDensityPrinted {n : ℕ} (m : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ((√π) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹ *
    Real.exp (-((x - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (x - m))) / 2)

/-- HM, p. 804: `(cΩz)ᵀ (ΩΩᵀ)⁻¹ (cΩz) = c² zᵀz` for nonsingular `Ω`. -/
theorem ge_quad {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det) (c : ℝ)
    (z : Fin n → ℝ) :
    ((c • Ω) *ᵥ z) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ ((c • Ω) *ᵥ z)) = c ^ 2 * (z ⬝ᵥ z) := by
  have hT : IsUnit Ωᵀ.det := by rwa [det_transpose]
  have key : Ωᵀ * ((Ω * Ωᵀ)⁻¹ * Ω) = 1 := by
    rw [Matrix.mul_inv_rev]
    calc Ωᵀ * (Ωᵀ⁻¹ * Ω⁻¹ * Ω) = (Ωᵀ * Ωᵀ⁻¹) * (Ω⁻¹ * Ω) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hΩ, Matrix.one_mul]
  have h1 : (Ω *ᵥ z) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (Ω *ᵥ z)) = z ⬝ᵥ z := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, key,
      one_mulVec]
  rw [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, h1, smul_eq_mul, smul_eq_mul]
  ring

/-- HM, p. 804 (standardisation): with `z = Ω⁻¹(x − µ)/√2`, i.e. `x − µ = √2 Ωz`,
`−½ (x − µ)ᵀ Σ⁻¹ (x − µ) = −zᵀz` and `|Σ|^{−1/2} = |Ω|⁻¹` for `Σ = ΩΩᵀ`. -/
theorem eq_14_28_standardise {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det)
    (m z : Fin n → ℝ) :
    -((((√2 • Ω) *ᵥ z + m) - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (((√2 • Ω) *ᵥ z + m) - m))) / 2 =
        -(z ⬝ᵥ z) ∧ (√|(Ω * Ωᵀ).det|)⁻¹ = |Ω.det|⁻¹ := by
  constructor
  · rw [add_sub_cancel_right, ge_quad hΩ, Real.sq_sqrt (by norm_num)]
    ring
  · rw [det_mul, det_transpose, ← sq, abs_sq, Real.sqrt_sq_eq_abs]

/-- `∫_{ℝⁿ} e^{−zᵀz} dz = π^{n/2}`. -/
theorem ge_gauss_integral (n : ℕ) : ∫ z : Fin n → ℝ, Real.exp (-(z ⬝ᵥ z)) = (√π) ^ n := by
  have e : ∀ z : Fin n → ℝ, Real.exp (-(z ⬝ᵥ z)) = ∏ k, Real.exp (-(z k) ^ 2) := by
    intro z
    rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  simp_rw [e]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Real.exp (-x ^ 2))]
  simp_rw [Miao.NumericalMethods.nq_integral_exp_neg_sq]
  simp

/-- **(14.29)** (HM, p. 804): for `x ~ N(µ, ΩΩᵀ)` with `Ω` nonsingular and every `g`,
`E g(x) = π^{−n/2} ∫ g(√2 Ωz + µ) e^{−zᵀz} dz`. -/
theorem eq_14_29 {n : ℕ} (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ x, g x * geDensity m Ω x =
      ((√π) ^ n)⁻¹ * ∫ z, g ((√2 • Ω) *ᵥ z + m) * Real.exp (-(z ⬝ᵥ z)) := by
  set A : Matrix (Fin n) (Fin n) ℝ := √2 • Ω with hA
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have hdetA : A.det = √2 ^ n * Ω.det := by rw [hA, det_smul, Fintype.card_fin]
  have hAu : IsUnit A.det := by
    rw [hdetA]; exact (IsUnit.mk0 _ (pow_ne_zero _ hs2)).mul hΩ
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hL : ∀ z, L z = A *ᵥ z := fun z => by simp [L]
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun z => L z + m with hT
  have hderiv : ∀ z ∈ Set.univ, HasFDerivWithinAt T L Set.univ z :=
    fun z _ => (L.hasFDerivAt.add_const m).hasFDerivWithinAt
  have hinj : Set.InjOn T Set.univ := by
    intro a _ b _ h
    have h' : A *ᵥ a = A *ᵥ b := by
      have := h; simp only [hT, hL] at this; exact add_right_cancel this
    exact (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hAu)) h'
  have himg : T '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨A⁻¹ *ᵥ (x - m), Set.mem_univ _, ?_⟩
    simp only [hT, hL, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec, sub_add_cancel]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hderiv
    hinj (fun x => g x * geDensity m Ω x)
  rw [himg] at h
  simp only [Measure.restrict_univ] at h
  rw [h]
  have hdet : L.det = A.det := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_toLin']
  have hpt : ∀ z, |L.det| • (g (T z) * geDensity m Ω (T z)) =
      (|A.det| * ((√(2 * π)) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹) *
        (g (A *ᵥ z + m) * Real.exp (-(z ⬝ᵥ z))) := by
    intro z
    have hq := (eq_14_28_standardise hΩ m z).1
    rw [smul_eq_mul, hdet, geDensity]
    simp only [hT, hL]
    rw [← hA] at hq
    rw [hq]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hdetΩ : Ω.det ≠ 0 := hΩ.ne_zero
  rw [(eq_14_28_standardise hΩ m 0).2, hdetA, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < √2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  have hpi : (√π : ℝ) ≠ 0 := by positivity
  have habs : |Ω.det| ≠ 0 := abs_ne_zero.mpr hdetΩ
  field_simp

/-- HM, (14.27), p. 803: the (corrected) density integrates to one. -/
theorem eq_14_27_mass {n : ℕ} (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) : ∫ x, geDensity m Ω x = 1 := by
  have h := eq_14_29 m hΩ (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ge_gauss_integral]
  have : (√π : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- HM, (14.27), p. 803, as printed: with the constant `π^{−n/2}` the "density" has total mass
`2^{n/2}`, which is not one for `n ≥ 1`. -/
theorem eq_14_27_printed {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) :
    ∫ x, geDensityPrinted m Ω x = (√2) ^ n ∧ ∫ x, geDensityPrinted m Ω x ≠ 1 := by
  have e : ∀ x, geDensityPrinted m Ω x = (√2) ^ n * geDensity m Ω x := by
    intro x
    rw [geDensityPrinted, geDensity, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    have : (√2 : ℝ) ^ n ≠ 0 := by positivity
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  simp_rw [e]
  rw [integral_const_mul, eq_14_27_mass m hΩ, mul_one]
  refine ⟨rfl, ?_⟩
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (one_lt_pow₀ h1 (by omega)).ne'

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gauss–Hermite integration

HM, §14.4.2, pp. 804–806, (14.30), (14.31), (14.33). The weight is `e^{−z²}` on `ℝ` and the
Hermite polynomials `Hₘ` are those of §13.7.4 (Miao's `ni_hermite`).

* `gh_hermite_coeff`, `gh_hermite_natDegree`: `Hₘ` has degree `m` and leading coefficient `2ᵐ`.
* `gh_exists`: the `m`-point Gauss–Hermite rule exists: nodes the `m` zeros of `Hₘ`, positive
  weights, exact for degree `≤ 2m − 1` ((14.30), "the remainder vanishes").
* `gh_hermite_eq_prod`: `Hₘ = 2ᵐ ∏ₖ (X − zₖ)`.
* `eq_14_30`: for `g ∈ C²ᵐ` with `g e^{−z²}` integrable,
  `∫ g e^{−z²} dz − ∑ₖ ωₖ g(zₖ) = m! √π/(2ᵐ (2m)!) g⁽²ᵐ⁾(ξ)` for some `ξ ∈ ℝ`.
* `eq_14_31`: for `x ~ N(µ, σ²)`, `E g(x) = π^{−1/2} ∫ g(µ + √2σz) e^{−z²} dz` for every `g`, and
  `E p(x) = ∑ₖ ω̃ₖ p(µ + √2σzₖ)`, `ω̃ₖ = ωₖ/√π`, for polynomials of degree `≤ 2m − 1`.
* `gh_second_moment`: `E x² = σ² + µ²`, so the book's `var(x) := E(xxᵀ)` holds only for `µ = 0`
  (`gh_var_printed_counterexample`).
* `eq_14_33`: the product Gauss–Hermite rule for `x ~ N(µ, ΩΩᵀ)` is exact for every `g` with
  `g(√2Ωz + µ) = ∏ₖ pₖ(zₖ)`, `deg pₖ ≤ 2n_GH − 1`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real Matrix
open Miao.NumericalMethods (ni_hermite)

/-- `Hₙ` has coefficient `2ⁿ` at `Xⁿ`. -/
theorem gh_hermite_coeff (n : ℕ) : (ni_hermite n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [Miao.NumericalMethods.ni_hermite_zero]
  | succ n ih =>
    rw [HM.FunctionApproximation.hermite_succ, coeff_sub, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (p := ni_hermite n) (n := n + 1 + 1)
        (by have := Miao.NumericalMethods.ni_hermite_natDegree_le n; omega),
      zero_mul, sub_zero, show (2 : ℝ[X]) * X * ni_hermite n = C 2 * (X * ni_hermite n) by
        rw [← mul_assoc]; rfl, coeff_C_mul, coeff_X_mul, ih, pow_succ]
    ring

/-- `Hₙ` has degree `n`. -/
theorem gh_hermite_natDegree (n : ℕ) : (ni_hermite n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (Miao.NumericalMethods.ni_hermite_natDegree_le n)
    (by rw [gh_hermite_coeff]; positivity)

/-- The Gauss–Hermite weight has finite moments. -/
theorem gh_moments (k : ℕ) : Integrable (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) :=
  Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq k

/-- The Gauss–Hermite moment functional is positive. -/
theorem gh_positive : gqPositive volume (fun y : ℝ => Real.exp (-y ^ 2)) :=
  gq_positive_of_Ioo gh_moments (fun y => (Real.exp_pos _).le) (by norm_num : (0 : ℝ) < 1)
    (fun y _ => Real.exp_pos _) (fun A => measure_mono Set.inter_subset_left)

/-- `Hₘ` is orthogonal to every polynomial of lower degree. -/
theorem gh_orth (m : ℕ) : gqOrth volume (fun y : ℝ => Real.exp (-y ^ 2)) (ni_hermite m) := by
  intro q hq
  rw [gh_hermite_natDegree] at hq
  have h := Miao.NumericalMethods.ni_hermite_orthogonal_low m q hq
  rw [← h]
  congr 1; funext y; ring

/-- HM, (14.30), p. 805 (existence and exactness): the `m`-point Gauss–Hermite rule exists: its
nodes `z₁ < ⋯ < z_m` are the zeros of `Hₘ`, its weights are positive, and it is exact for every
polynomial of degree `≤ 2m − 1`. -/
theorem gh_exists (m : ℕ) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ k, (ni_hermite m).eval (z k) = 0) ∧
      (∀ k, 0 < gqWeight volume (fun y => Real.exp (-y ^ 2)) z k) ∧
      Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2))
        (gqWeight volume (fun y => Real.exp (-y ^ 2)) z) z := by
  refine gq_exists gh_moments gh_positive ?_ (gh_hermite_natDegree m) (gh_orth m)
  intro h
  have := gh_hermite_coeff m
  rw [h, coeff_zero] at this
  exact (pow_ne_zero m two_ne_zero) this.symm

/-- `Hₘ = 2ᵐ ∏ₖ (X − zₖ)` for distinct zeros `z₁, …, z_m` of `Hₘ`. -/
theorem gh_hermite_eq_prod {m : ℕ} {z : Fin m → ℝ} (hz : Function.Injective z)
    (hroot : ∀ k, (ni_hermite m).eval (z k) = 0) :
    ni_hermite m = C ((2 : ℝ) ^ m) * ∏ k, (X - C (z k)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Miao.NumericalMethods.ni_hermite_zero]
  set Q : ℝ[X] := ∏ k, (X - C (z k)) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQd : Q.natDegree = m := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hHl : (ni_hermite m).leadingCoeff = 2 ^ m := by
    rw [leadingCoeff, gh_hermite_natDegree, gh_hermite_coeff]
  have hH0 : ni_hermite m ≠ 0 := by
    intro h; have := hHl; rw [h, leadingCoeff_zero] at this
    exact (pow_ne_zero m two_ne_zero) this.symm
  set D : ℝ[X] := ni_hermite m - C ((2 : ℝ) ^ m) * Q with hD
  have hD0 : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hz (fun k => ?_) ?_
    · simp only [hD, eval_sub, eval_mul, eval_C, hroot k, hQ, eval_prod, eval_X]
      rw [Finset.prod_eq_zero (mem_univ k) (sub_self _)]
      ring
    · rw [Fintype.card_fin]
      by_cases hDz : D = 0
      · rw [hDz, natDegree_zero]; exact hm
      · have hdeg : (C ((2 : ℝ) ^ m) * Q).degree = (ni_hermite m).degree := by
          rw [degree_C_mul (by positivity), degree_eq_natDegree hQm.ne_zero,
            degree_eq_natDegree hH0, hQd, gh_hermite_natDegree]
        have hlc : (ni_hermite m).leadingCoeff = (C ((2 : ℝ) ^ m) * Q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hQm.leadingCoeff, mul_one, hHl]
        have hlt := degree_sub_lt_left hdeg.symm hH0 hlc
        rw [← gh_hermite_natDegree m]
        exact natDegree_lt_natDegree hDz hlt
  rw [hD, sub_eq_zero] at hD0
  exact hD0

/-- **(14.30)** (HM, p. 805): for the Gauss–Hermite rule with `m = n + 1` points and every
`g ∈ C²ᵐ` with `g e^{−z²}` integrable,
`∫ g(z) e^{−z²} dz = ∑ₖ ωₖ g(zₖ) + m! √π/(2ᵐ (2m)!) g⁽²ᵐ⁾(ξ)` for some `ξ ∈ ℝ`. -/
theorem eq_14_30 (n : ℕ) :
    ∃ z ω : Fin (n + 1) → ℝ, StrictMono z ∧ (∀ k, (ni_hermite (n + 1)).eval (z k) = 0) ∧
      (∀ k, 0 < ω k) ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ (2 * n + 2) g → Integrable (fun y => g y * Real.exp (-y ^ 2)) →
        ∃ ξ : ℝ, ∫ y, g y * Real.exp (-y ^ 2) = ∑ k, ω k * g (z k) +
          (n + 1).factorial * √π / (2 ^ (n + 1) * (2 * n + 2).factorial) *
            iteratedDeriv (2 * n + 2) g ξ := by
  obtain ⟨z, hmono, hroot, hpos, hG⟩ := gh_exists (n + 1)
  refine ⟨z, _, hmono, hroot, hpos, fun g hg hgi => ?_⟩
  obtain ⟨ξ, -, e⟩ := gr_remainder gh_moments (fun y => (Real.exp_pos _).le) gh_positive
    hmono.injective hG Set.ordConnected_univ (fun _ => Set.mem_univ _)
    (ae_of_all _ fun _ => Set.mem_univ _) hg hgi
  refine ⟨ξ, ?_⟩
  have hprod : ∀ y, ∏ k, (y - z k) = (ni_hermite (n + 1)).eval y / 2 ^ (n + 1) := by
    intro y
    rw [gh_hermite_eq_prod hmono.injective hroot, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    field_simp
  have hK : ∫ y, (∏ k, (y - z k)) ^ 2 * Real.exp (-y ^ 2) =
      √π * (n + 1).factorial / 2 ^ (n + 1) := by
    simp_rw [hprod]
    have h := HM.FunctionApproximation.eq_13_24 (n + 1) (n + 1)
    simp only [↓reduceIte] at h
    have e2 : ∀ y : ℝ, ((ni_hermite (n + 1)).eval y / 2 ^ (n + 1)) ^ 2 * Real.exp (-y ^ 2) =
        (4 ^ (n + 1))⁻¹ * (Real.exp (-y ^ 2) * (ni_hermite (n + 1)).eval y *
          (ni_hermite (n + 1)).eval y) := by
      intro y
      rw [div_pow, ← pow_mul, show (4 : ℝ) ^ (n + 1) = 2 ^ ((n + 1) * 2) by
        rw [pow_mul']; norm_num]
      ring
    simp_rw [e2]
    rw [integral_const_mul, h, show (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) by
      rw [← mul_pow]; norm_num]
    field_simp
  rw [hK] at e
  have : (2 * n + 2).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [← sub_eq_iff_eq_add', e]
  field_simp

/-- **(14.31)** (HM, p. 805): for `x ~ N(µ, σ²)`, `σ > 0`,
`E g(x) = π^{−1/2} ∫ g(µ + √2σz) e^{−z²} dz` for every `g`; and with an `m`-point Gauss–Hermite
rule `(zₖ, ωₖ)`, `E p(x) = ∑ₖ ω̃ₖ p(µ + √2σzₖ)` with `ω̃ₖ = ωₖ/√π` for every polynomial `p` of
degree `≤ 2m − 1`. -/
theorem eq_14_31 (mu : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ω z : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2)) ω z) :
    (∫ x, g x ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) =
      (√π)⁻¹ * ∫ y, g (√2 * σ * y + mu) * Real.exp (-y ^ 2)) ∧
    ∀ p : ℝ[X], p.natDegree < 2 * m →
      ∫ x, p.eval x ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) =
        ∑ k, ω k / √π * p.eval (mu + √2 * σ * z k) := by
  refine ⟨Miao.NumericalMethods.nq_normal_expectation_hermite mu hσ g, fun p hp => ?_⟩
  rw [Miao.NumericalMethods.nq_normal_expectation_gauss_hermite hG mu hσ hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm mu]; ring

/-- For `x ~ N(µ, σ²)`, `E x² = σ² + µ²`. -/
theorem gh_second_moment (mu : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) = σ ^ 2 + mu ^ 2 := by
  rw [Miao.NumericalMethods.nq_normal_expectation_hermite mu hσ (fun x => x ^ 2)]
  have e : ∀ y : ℝ, (√2 * σ * y + mu) ^ 2 * Real.exp (-y ^ 2) =
      (2 * σ ^ 2) * (y ^ 2 * Real.exp (-y ^ 2)) + (2 * √2 * σ * mu) * (y * Real.exp (-y ^ 2)) +
        mu ^ 2 * Real.exp (-y ^ 2) := by
    intro y
    have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [this]; ring
  simp_rw [e]
  have i2 := (gh_moments 2).const_mul (2 * σ ^ 2)
  have i1 : Integrable (fun y : ℝ => (2 * √2 * σ * mu) * (y * Real.exp (-y ^ 2))) := by
    have := (gh_moments 1).const_mul (2 * √2 * σ * mu); simpa using this
  have i0 : Integrable (fun y : ℝ => mu ^ 2 * Real.exp (-y ^ 2)) := by
    have := (gh_moments 0).const_mul (mu ^ 2); simpa using this
  have hodd : ∫ y : ℝ, y * Real.exp (-y ^ 2) = 0 :=
    Miao.NumericalMethods.nq_integral_odd_eq_zero (g := fun y => y * Real.exp (-y ^ 2))
      (fun y => by simp)
  rw [integral_add (i2.fun_add i1) i0, integral_add i2 i1, integral_const_mul, integral_const_mul,
    integral_const_mul, Miao.NumericalMethods.nq_integral_sq_mul_exp_neg_sq,
    Miao.NumericalMethods.nq_integral_exp_neg_sq, hodd]
  have : (√π : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- HM, p. 803, as printed: `var(x) := E(xxᵀ)` is false: for `x ~ N(1, 1)`,
`E x² = 2 ≠ 1 = var(x)`. -/
theorem gh_var_printed_counterexample :
    ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal 1 (Real.toNNReal (1 ^ 2))) ≠ 1 := by
  rw [gh_second_moment 1 one_pos]; norm_num

/-- **(14.33)** (HM, p. 806): for `x ~ N(µ, ΩΩᵀ)` and a one-dimensional Gauss–Hermite rule
`(z, ω)` with `n_GH` points, the product rule
`π^{−n/2} ∑_{i₁…iₙ} ω_{i₁} ⋯ ω_{iₙ} g(√2Ω(z_{i₁}, …, z_{iₙ})ᵀ + µ)` equals `E g(x)` whenever
`g(√2Ωz + µ) = ∏ₖ pₖ(zₖ)` with `deg pₖ ≤ 2n_GH − 1`. -/
theorem eq_14_33 {n nGH : ℕ} (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) {ω z : Fin nGH → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2)) ω z)
    {g : (Fin n → ℝ) → ℝ} (p : Fin n → ℝ[X]) (hp : ∀ k, (p k).natDegree < 2 * nGH)
    (hgp : ∀ y, g ((√2 • Ω) *ᵥ y + mu) = ∏ k, (p k).eval (y k)) :
    ∫ x, g x * geDensity mu Ω x =
      ((√π) ^ n)⁻¹ * ∑ i : Fin n → Fin nGH,
        (∏ k, ω (i k)) * g ((√2 • Ω) *ᵥ (fun k => z (i k)) + mu) := by
  rw [eq_14_29 mu hΩ g]
  congr 1
  have e : ∀ y : Fin n → ℝ, g ((√2 • Ω) *ᵥ y + mu) * Real.exp (-(y ⬝ᵥ y)) =
      (∏ k, (p k).eval (y k)) * ∏ k, Real.exp (-(y k) ^ 2) := by
    intro y
    rw [hgp, dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  simp_rw [e]
  rw [volume_pi]
  have h := Miao.NumericalMethods.nq_prod_gauss_exact (μ := fun _ : Fin n => (volume : Measure ℝ))
    (ω := fun _ y => Real.exp (-y ^ 2)) (w := fun _ => ω) (x := fun _ => z) (fun _ => hG) p hp
  rw [h, Miao.NumericalMethods.nqProdQuad]
  exact Finset.sum_congr rfl fun i _ => by rw [hgp]

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Monomial rules for Gaussian expectations

HM, §14.4.3, pp. 806–809, (14.34)–(14.41) (Stroud (1971), pp. 315–317). The weight is
`w(z) = e^{−zᵀz}` on `ℝⁿ` and `I(g) = ∫ g(z) e^{−zᵀz} dz` (`gaussInt`). The integral of a
monomial is `∏ₖ G(αₖ)` with `G(k) = ∫ zᵏ e^{−z²} dz` (`gauss_mono_integral`): `G(0) = √π`,
`G(2) = √π/2`, `G(4) = 3√π/4`, `G(6) = 15√π/8`, `G(odd) = 0` (`gauss_moment_*`).

* (14.34): `(π^{n/2}/(2n)) ∑ᵢ [g(√(n/2) eᵢ) + g(−√(n/2) eᵢ)]` has degree 3 (`eq_14_34`);
  (14.35) is its expectation form (`eq_14_35`).
* (14.36): `(π^{n/2}/2ⁿ) ∑_{v ∈ V} g(v/√2)` has degree 3 (`eq_14_36`); (14.37) (`eq_14_37`).
* (14.38), corrected `s = √(n + 2)/2`: degree 5 with `2n² + 1` nodes (`eq_14_38`,
  `eq_14_38_card`); with the printed `s = √((n + 2)/2)` the rule is not even exact for `z₁²`
  when `n ≥ 2` (`eq_14_38_printed_counterexample`); (14.39) (`eq_14_39`).
* (14.40) (`n ≥ 3`): degree 5 with `2n + 2ⁿ` nodes (`eq_14_40`); (14.41) with the corrected
  weight `(n − 2)²/(2ⁿ(n + 2)²)` (`eq_14_41`); with the printed weight `(n − 2)/(2ⁿ(n + 2)²)` the
  rule fails for `g = 1` when `n ≥ 4` (`eq_14_41_printed_counterexample`).

Each expectation form is `π^{−n/2}` times the `I(z)` rule applied to `z ↦ g(√2Ωz + µ)`, so by
(14.29) it is exact for every `g` with `g(√2Ωz + µ)` a monomial of degree `≤ d` (`eq_14_35`, …).
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real Finset

/-- HM, p. 807: `I(g) = ∫_{ℝⁿ} g(z) e^{−zᵀz} dz`. -/
noncomputable def gaussInt {n : ℕ} (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ z, g z * Real.exp (-(z ⬝ᵥ z))

/-- The one-dimensional moments `G(k) = ∫ zᵏ e^{−z²} dz`. -/
noncomputable def gaussMoment (k : ℕ) : ℝ := ∫ z : ℝ, z ^ k * Real.exp (-z ^ 2)

/-- `G(k + 2) = (k + 1)/2 · G(k)` (integration by parts, Miao's `ni_integral_hermOp`). -/
theorem gauss_moment_rec (k : ℕ) : gaussMoment (k + 2) = (k + 1) / 2 * gaussMoment k := by
  have h := Miao.NumericalMethods.ni_integral_hermOp (Polynomial.X ^ (k + 1))
  have e : ∀ x : ℝ, (Miao.NumericalMethods.ni_hermOp (Polynomial.X ^ (k + 1))).eval x *
      Real.exp (-x ^ 2) = (k + 1) * (x ^ k * Real.exp (-x ^ 2)) -
        2 * (x ^ (k + 2) * Real.exp (-x ^ 2)) := by
    intro x
    simp [Miao.NumericalMethods.ni_hermOp]
    ring
  simp_rw [e] at h
  rw [integral_sub ((Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq k).const_mul _)
    ((Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq (k + 2)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  rw [gaussMoment, gaussMoment]
  linarith

/-- Odd moments vanish. -/
theorem gauss_moment_odd {k : ℕ} (hk : Odd k) : gaussMoment k = 0 :=
  Miao.NumericalMethods.nq_integral_odd_eq_zero (g := fun z => z ^ k * Real.exp (-z ^ 2))
    (fun z => by simp [hk.neg_pow])

/-- The even moments used by the rules. -/
theorem gauss_moment_values :
    gaussMoment 0 = √π ∧ gaussMoment 2 = √π / 2 ∧ gaussMoment 4 = 3 * √π / 4 ∧
      gaussMoment 6 = 15 * √π / 8 := by
  have h0 : gaussMoment 0 = √π := by
    rw [gaussMoment]; simpa using Miao.NumericalMethods.nq_integral_exp_neg_sq
  have h2 : gaussMoment 2 = √π / 2 := by rw [gauss_moment_rec 0, h0]; norm_num; ring
  have h4 : gaussMoment 4 = 3 * √π / 4 := by rw [gauss_moment_rec 2, h2]; norm_num; ring
  exact ⟨h0, h2, h4, by rw [gauss_moment_rec 4, h4]; norm_num; ring⟩

/-- HM, p. 807: the integral of a monomial against `e^{−zᵀz}` is `∏ₖ G(αₖ)`. -/
theorem gauss_mono_integral {n : ℕ} (α : Fin n → ℕ) :
    gaussInt (msMono α) = ∏ k, gaussMoment (α k) := by
  have e : ∀ z : Fin n → ℝ, msMono α z * Real.exp (-(z ⬝ᵥ z)) =
      ∏ k, (z k ^ α k * Real.exp (-(z k) ^ 2)) := by
    intro z
    rw [msMono, dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  rw [gaussInt]
  simp_rw [e]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod (fun _ (x : ℝ) => x ^ _ * Real.exp (-x ^ 2))

/-- The weight sums `(√π)ⁿ = G(0)ⁿ`, `G(2)G(0)ⁿ⁻¹ = (√π)ⁿ/2`, and so on, for `n ≥ 1`. -/
theorem gauss_moment_pow {n : ℕ} (hn : 1 ≤ n) :
    gaussMoment 2 * gaussMoment 0 ^ (n - 1) = (√π) ^ n / 2 ∧
      gaussMoment 4 * gaussMoment 0 ^ (n - 1) = 3 * (√π) ^ n / 4 ∧
      gaussMoment 6 * gaussMoment 0 ^ (n - 1) = 15 * (√π) ^ n / 8 := by
  obtain ⟨h0, h2, h4, h6⟩ := gauss_moment_values
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, h0, h2, h4, h6, pow_succ]
  refine ⟨by ring, by ring, by ring⟩

/-- `G(2)²G(0)ⁿ⁻² = (√π)ⁿ/4` for `n ≥ 2`. -/
theorem gauss_moment_pow22 {n : ℕ} (hn : 2 ≤ n) :
    gaussMoment 2 * gaussMoment 2 * gaussMoment 0 ^ (n - 2) = (√π) ^ n / 4 := by
  obtain ⟨h0, h2, -, -⟩ := gauss_moment_values
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, h0, h2, pow_succ]
  ring

/-- `(√2Ω)(c eⱼ) = (√2 c) Ω eⱼ`. -/
theorem mg_axis_map {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (c : ℝ) :
    (√2 • Ω) *ᵥ Pi.single j c = (√2 * c) • (Ω *ᵥ Pi.single j 1) := by
  have : (Pi.single j c : Fin n → ℝ) = c • Pi.single j 1 := by
    ext i; by_cases h : i = j <;> simp [h]
  rw [this, smul_mulVec, mulVec_smul, smul_smul]

/-- `(√2Ω)(t v) = (√2 t) Ω v` for the vertex `v` of `{−1, 1}ⁿ`. -/
theorem mg_vertex_map {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (σ : Fin n → Bool) :
    (√2 • Ω) *ᵥ msVertex t σ = (√2 * t) • (Ω *ᵥ msVertex 1 σ) := by
  have : msVertex t σ = t • msVertex 1 σ := by ext i; simp [msVertex]
  rw [this, smul_mulVec, mulVec_smul, smul_smul]

/-- **(14.34)** (HM, p. 807; Stroud, p. 315): for `n ≥ 1` the rule
`(π^{n/2}/(2n)) ∑ᵢ [g(√(n/2) eᵢ) + g(−√(n/2) eᵢ)]` has degree 3 for `I`. -/
theorem eq_14_34 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0 (msMono α))
      (fun α => gaussInt (msMono α)) 3 := by
  obtain ⟨h0, h2, h4, -⟩ := gauss_moment_values
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hr2 : √((n : ℝ) / 2) ^ 2 = n / 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral]
    refine ms_exact3 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [(gauss_moment_pow hn).1, hr2]; field_simp; ring
  · by_cases h1 : n = 1
    · subst h1
      refine ⟨Pi.single 0 4, by simp, ?_⟩
      beta_reduce
      rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
        ms_prod_single, h4]
      have hr4 : √((1 : ℕ) / 2 : ℝ) ^ 4 = 1 / 4 := by
        rw [show √((1 : ℕ) / 2 : ℝ) ^ 4 = (√((1 : ℕ) / 2 : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]; norm_num
      rw [hr4]
      have : (0 : ℝ) < √π := by positivity
      norm_num
      intro h; nlinarith
    · have hn2 : 2 ≤ n := by omega
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      refine ⟨Pi.single ⟨0, by omega⟩ 2 + Pi.single ⟨1, by omega⟩ 2, ?_, ?_⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [Finset.sum_pi_single', Finset.sum_pi_single']; simp
      · beta_reduce
        rw [ms_rule_pair22 _ _ _ _ _ _ _ h01, gauss_mono_integral, ms_prod_pair _ h01,
          gauss_moment_pow22 hn2]
        have : (0 : ℝ) < (√π) ^ n := by positivity
        intro h; nlinarith

/-- HM, (14.35), p. 807: the expectation form
`(1/(2n)) ∑ⱼ [g(√n Ωeⱼ + µ) + g(−√n Ωeⱼ + µ)]`. -/
noncomputable def mgRule35 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  1 / (2 * n) * ∑ j, (g (√n • (Ω *ᵥ Pi.single j 1) + mu) + g ((-√n) • (Ω *ᵥ Pi.single j 1) + mu))

/-- **(14.35)** (HM, p. 807): (14.35) is `π^{−n/2}` times (14.34) applied to `g(√2Ωz + µ)`; hence
for `x ~ N(µ, ΩΩᵀ)` it gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 3`. -/
theorem eq_14_35 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule35 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0
        (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule35 Ω mu g := by
  have hs : √2 * √((n : ℝ) / 2) = √n := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hform : mgRule35 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0
      (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule35, msRule, msAxisSum]
    simp only [zero_mul, zero_add, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mg_axis_map, mg_axis_map, hs, show √2 * -√((n : ℝ) / 2) = -√n by rw [mul_neg, hs]]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_34 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- **(14.36)** (HM, p. 807; Stroud, p. 316): for `n ≥ 1` the rule
`(π^{n/2}/2ⁿ) ∑_{v ∈ V} g(v √(1/2))` has degree 3 for `I` (the book writes `f` for `g`). -/
theorem eq_14_36 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0 (msMono α))
      (fun α => gaussInt (msMono α)) 3 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  have ht2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht4 : (1 / √2 : ℝ) ^ 4 = 1 / 4 := by
    rw [show (1 / √2 : ℝ) ^ 4 = ((1 / √2) ^ 2) ^ 2 by ring, ht2]; norm_num
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral]
    refine ms_exact3 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [(gauss_moment_pow hn).1, ht2]; field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 4, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, (gauss_moment_pow hn).2.1, ht4]
    have : (0 : ℝ) < (√π) ^ (m + 1) := by positivity
    field_simp
    intro h; nlinarith

/-- HM, (14.37), p. 807: the expectation form `(1/2ⁿ) ∑_{v ∈ V} g(Ωv + µ)`. -/
noncomputable def mgRule37 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  1 / 2 ^ n * ∑ σ : Fin n → Bool, g (Ω *ᵥ msVertex 1 σ + mu)

/-- **(14.37)** (HM, p. 807): (14.37) is `π^{−n/2}` times (14.36) applied to `g(√2Ωz + µ)`, and
gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 3`. -/
theorem eq_14_37 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule37 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0
        (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule37 Ω mu g := by
  have hform : mgRule37 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0
      (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule37, msRule, msVertexSum]
    simp only [zero_mul, zero_add, add_zero]
    simp_rw [mg_vertex_map, show √2 * (1 / √2 : ℝ) = 1 by field_simp, one_smul]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_36 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Degree-5 monomial rules for Gaussian expectations

HM, §14.4.3, pp. 807–809, (14.38)–(14.41) (Stroud (1971), p. 317). Write `P = π^{n/2}`.

* (14.38), corrected: with `r = √((n + 2)/2)` and `s = √(n + 2)/2`,
  `2P/(n + 2) g(0) + (4 − n)P/(2(n + 2)²) ∑ⱼ [g(reⱼ) + g(−reⱼ)] + P/(n + 2)² ∑_{s ∈ S} g(s)` has
  degree 5 (`eq_14_38`) and `2n² + 1` nodes (`eq_14_38_card`). The printed `s = √((n + 2)/2)`
  makes the rule wrong already for `z₁²` when `n ≥ 2` (`eq_14_38_printed_counterexample`).
* (14.39): the expectation form, exact for `g(√2Ωz + µ) = z^α`, `|α| ≤ 5` (`eq_14_39`).
* (14.40), `n ≥ 3`: `4P/(n + 2)² ∑ⱼ [g(qeⱼ) + g(−qeⱼ)] + (n − 2)²P/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(tv)`,
  `q = √((n + 2)/4)`, `t = √((n + 2)/(2(n − 2)))`, has degree 5 (`eq_14_40`).
* (14.41): the expectation form with the corrected weight `(n − 2)²/(2ⁿ(n + 2)²)` (`eq_14_41`);
  the printed weight `(n − 2)/(2ⁿ(n + 2)²)` gives total weight `(9n − 2)/(n + 2)² ≠ 1` for `n ≥ 4`
  (`eq_14_41_printed_counterexample`).

**Departures.** The book's text calls (14.38) "the formula of degree 5 with `2ⁿ + 1` nodes" (its
heading says `2n² + 1`, which is right) and heads (14.40) "Degree 5, `2N² + 2N` nodes" (it has
`2n + 2ⁿ`); (14.40)–(14.41) need `n ≥ 3`, which is unstated. In (14.41) the stray `1` in
`√(n + 2)1Ωeⱼ` is dropped and `√(n + 2)Ωeⱼ/√2` is written `√((n + 2)/2) Ωeⱼ`.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real Finset

/-- The corrected (14.38) as an `msRule`. -/
noncomputable def mgRule38 (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule (2 * (√π) ^ n / (n + 2)) ((4 - n) * (√π) ^ n / (2 * (n + 2) ^ 2)) √((n + 2) / 2) 0 0
    ((√π) ^ n / (n + 2) ^ 2) (√(n + 2) / 2) g

/-- (14.38) as printed, with `s = √((n + 2)/2)`. -/
noncomputable def mgRule38Printed (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule (2 * (√π) ^ n / (n + 2)) ((4 - n) * (√π) ^ n / (2 * (n + 2) ^ 2)) √((n + 2) / 2) 0 0
    ((√π) ^ n / (n + 2) ^ 2) √((n + 2) / 2) g

/-- **(14.38)** (HM, p. 808; Stroud, p. 317), corrected node `s = √(n + 2)/2`: for `n ≥ 1` the
rule has degree 5 for `I`. -/
theorem eq_14_38 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => mgRule38 n (msMono α)) (fun α => gaussInt (msMono α)) 5 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  obtain ⟨p2, p4, p6⟩ := gauss_moment_pow hn
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  have hN : (0 : ℝ) < n + 2 := by positivity
  have hr2 : √(((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 2 := Real.sq_sqrt (by positivity)
  have hs2 : (√((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have sq6 : ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 := fun x => by ring
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral, mgRule38]
    refine ms_exact5 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [h0, hn1]; field_simp; ring
    · rw [p2, hn1, hr2, hs2]; field_simp; ring
    · rw [p4, hn1, show √(((n : ℝ) + 2) / 2) ^ 4 = (√(((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring,
        show (√((n : ℝ) + 2) / 2) ^ 4 = ((√((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring, hr2, hs2]
      field_simp; ring
    · intro h2
      rw [gauss_moment_pow22 h2,
        show (√((n : ℝ) + 2) / 2) ^ 4 = ((√((n : ℝ) + 2) / 2) ^ 2) ^ 2 by ring, hs2]
      field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
    rw [mgRule38, ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, p6, hn1, sq6 (√((N + 2) / 2)), sq6 (√(N + 2) / 2), hr2, hs2]
    intro h
    have hL : 2 * ((N + 2) / 2) ^ 3 * ((4 - N) * (√π) ^ (m + 1) / (2 * (N + 2) ^ 2)) +
        2 ^ (m + 1) * 0 ^ 6 * 0 + 4 * (N - 1) * ((N + 2) / 4) ^ 3 *
          ((√π) ^ (m + 1) / (N + 2) ^ 2) =
        (√π) ^ (m + 1) * ((N + 2) * (7 - N) / 16) := by
      field_simp; ring
    rw [hL] at h
    have h' : (N + 2) * (7 - N) = 30 := by
      have := mul_left_cancel₀ hP.ne' (h.trans (by ring : 15 * (√π) ^ (m + 1) / 8 =
        (√π) ^ (m + 1) * (30 / 16)))
      linarith
    nlinarith [sq_nonneg (N - 5 / 2)]

/-- HM, p. 807: (14.38) has `1 + 2n + 2n(n − 1) = 2n² + 1` nodes (the set `S` has `2n(n − 1)`). -/
theorem eq_14_38_card {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    1 + 2 * (n : ℝ) + msPairSum (n := n) s (fun _ => 1) = 2 * n ^ 2 + 1 := by
  rw [ms_pairSum_one, Nat.cast_sub hn]
  push_cast
  ring

/-- HM, (14.38), p. 807, as printed (`s = √((n + 2)/2)`): for `n ≥ 2` the rule is not exact for
`z₁²`; it gives `3nπ^{n/2}/(2(n + 2))` instead of `π^{n/2}/2`. -/
theorem eq_14_38_printed_counterexample {n : ℕ} (hn : 2 ≤ n) :
    mgRule38Printed n (msMono (Pi.single ⟨0, by omega⟩ 2)) ≠
      gaussInt (msMono (Pi.single (⟨0, by omega⟩ : Fin n) 2)) := by
  obtain ⟨p2, -, -⟩ := gauss_moment_pow (n := n) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr2 : √(((n : ℝ) + 2) / 2) ^ 2 = (n + 2) / 2 := Real.sq_sqrt (by positivity)
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [mgRule38Printed, ms_rule_single _ _ _ _ _ _ _ _ (by norm_num) even_two, gauss_mono_integral,
    ms_prod_single, p2, hn1, hr2]
  intro h
  have hL : 2 * (((n : ℝ) + 2) / 2) * ((4 - (n : ℝ)) * (√π) ^ n / (2 * ((n : ℝ) + 2) ^ 2)) +
      2 ^ n * 0 ^ 2 * 0 + 4 * ((n : ℝ) - 1) * (((n : ℝ) + 2) / 2) * ((√π) ^ n / ((n : ℝ) + 2) ^ 2) =
      (√π) ^ n * (3 * n / (2 * (n + 2))) := by
    field_simp; ring
  rw [hL] at h
  have h' : 3 * (n : ℝ) / (2 * (n + 2)) = 1 / 2 := by
    have := mul_left_cancel₀ hP.ne' (h.trans (by ring : (√π) ^ n / 2 = (√π) ^ n * (1 / 2)))
    exact this
  field_simp at h'
  linarith

/-- HM, (14.39), p. 808: the expectation form of (14.38),
`2/(n + 2) g(µ) + (4 − n)/(2(n + 2)²) ∑ⱼ [g(√(n + 2)Ωeⱼ + µ) + g(−√(n + 2)Ωeⱼ + µ)] +
1/(n + 2)² ∑_{s ∈ S} g(√2Ωs + µ)`. -/
noncomputable def mgRule39 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  2 / (n + 2) * g mu + (4 - n) / (2 * (n + 2) ^ 2) *
    ∑ j, (g (√(n + 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√(n + 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    1 / (n + 2) ^ 2 * ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool,
      g (√2 • (Ω *ᵥ msPairNode (√(n + 2) / 2) i j b) + mu)

/-- **(14.39)** (HM, p. 808): (14.39) is `π^{−n/2}` times the corrected (14.38) applied to
`g(√2Ωz + µ)`, and gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 5`. -/
theorem eq_14_39 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule39 Ω mu g = ((√π) ^ n)⁻¹ * mgRule38 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule39 Ω mu g := by
  have hs : √2 * √(((n : ℝ) + 2) / 2) = √(n + 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have ha : g ((√2 • Ω) *ᵥ 0 + mu) = g mu := by simp
  have hb : msAxisSum √(((n : ℝ) + 2) / 2) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ j, (g (√(n + 2) • (Ω *ᵥ Pi.single j 1) + mu) +
        g ((-√(n + 2)) • (Ω *ᵥ Pi.single j 1) + mu)) := by
    unfold msAxisSum
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [mg_axis_map, mg_axis_map, hs, mul_neg, hs]
  have hc : msPairSum (√((n : ℝ) + 2) / 2) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ i, ∑ j ∈ Ioi i, ∑ b : Bool × Bool,
        g (√2 • (Ω *ᵥ msPairNode (√(n + 2) / 2) i j b) + mu) := by
    unfold msPairSum
    simp only [smul_mulVec]
  have hform : mgRule39 Ω mu g = ((√π) ^ n)⁻¹ * mgRule38 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule39, mgRule38, msRule, ha, hb, hc]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_38 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- The rule (14.40) as an `msRule` (`n ≥ 3`). -/
noncomputable def mgRule40 (n : ℕ) (g : (Fin n → ℝ) → ℝ) : ℝ :=
  msRule 0 (4 * (√π) ^ n / (n + 2) ^ 2) √((n + 2) / 4)
    ((n - 2) ^ 2 * (√π) ^ n / (2 ^ n * (n + 2) ^ 2)) √((n + 2) / (2 * (n - 2))) 0 0 g

/-- **(14.40)** (HM, p. 808): for `n ≥ 3` the rule
`4π^{n/2}/(n + 2)² ∑ⱼ [g(√((n + 2)/4)eⱼ) + g(−√((n + 2)/4)eⱼ)] +
(n − 2)²π^{n/2}/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(v√((n + 2)/(2(n − 2))))` has degree 5 for `I`. -/
theorem eq_14_40 {n : ℕ} (hn : 3 ≤ n) :
    msHasDegree (n := n) (fun α => mgRule40 n (msMono α)) (fun α => gaussInt (msMono α)) 5 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  obtain ⟨p2, p4, p6⟩ := gauss_moment_pow (n := n) (by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n - 2 := by linarith
  have hr2 : √(((n : ℝ) + 2) / 4) ^ 2 = (n + 2) / 4 := Real.sq_sqrt (by positivity)
  have ht2 : √(((n : ℝ) + 2) / (2 * (n - 2))) ^ 2 = (n + 2) / (2 * (n - 2)) :=
    Real.sq_sqrt (by positivity)
  have hP : (0 : ℝ) < (√π) ^ n := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have sq4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  have sq6 : ∀ x : ℝ, x ^ 6 = (x ^ 2) ^ 3 := fun x => by ring
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral, mgRule40]
    refine ms_exact5 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [p2, hr2, ht2]; field_simp; ring
    · rw [p4, sq4, sq4, hr2, ht2]; field_simp; ring
    · intro h2
      rw [gauss_moment_pow22 h2, sq4, ht2]; field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 6, by simp, ?_⟩
    beta_reduce
    rw [mgRule40, ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, p6, sq6, sq6, hr2, ht2]
    intro h
    set N : ℝ := ((m + 1 : ℕ) : ℝ) with hNdef
    have hL : 2 * ((N + 2) / 4) ^ 3 * (4 * (√π) ^ (m + 1) / (N + 2) ^ 2) +
        2 ^ (m + 1) * ((N + 2) / (2 * (N - 2))) ^ 3 *
          ((N - 2) ^ 2 * (√π) ^ (m + 1) / (2 ^ (m + 1) * (N + 2) ^ 2)) +
        4 * ((m + 1 - 1 : ℕ) : ℝ) * 0 ^ 6 * 0 =
        (√π) ^ (m + 1) * ((N + 2) * (N - 1) / (8 * (N - 2))) := by
      field_simp; ring
    rw [hL] at h
    have h' : (N + 2) * (N - 1) = 15 * (N - 2) := by
      have := mul_left_cancel₀ hP.ne' (h.trans (by ring : 15 * (√π) ^ (m + 1) / 8 =
        (√π) ^ (m + 1) * (15 / 8)))
      field_simp at this
      linarith
    -- `(N − 7)² = 21` has no natural solution
    have key : (N - 7) ^ 2 = 21 := by nlinarith
    rcases (by omega : m + 1 ≤ 2 ∨ (3 ≤ m + 1 ∧ m + 1 ≤ 11) ∨ 12 ≤ m + 1) with h1 | h1 | h1
    · have : N ≤ 2 := by rw [hNdef]; exact_mod_cast h1
      nlinarith
    · have a : 3 ≤ N := by rw [hNdef]; exact_mod_cast h1.1
      have b : N ≤ 11 := by rw [hNdef]; exact_mod_cast h1.2
      -- then `N ∈ {3, …, 11}` and `(N − 7)² ∈ {0, 1, 4, 9, 16}`
      have hint : ∃ k : ℕ, N = k ∧ 3 ≤ k ∧ k ≤ 11 := ⟨m + 1, rfl, h1.1, h1.2⟩
      obtain ⟨k, hk, hk3, hk11⟩ := hint
      rw [hk] at key
      interval_cases k <;> norm_num at key
    · have : 12 ≤ N := by rw [hNdef]; exact_mod_cast h1
      nlinarith

/-- HM, (14.41), p. 809 (corrected weight `(n − 2)²/(2ⁿ(n + 2)²)`): the expectation form
`4/(n + 2)² ∑ⱼ [g(√((n + 2)/2)Ωeⱼ + µ) + g(−√((n + 2)/2)Ωeⱼ + µ)] +
(n − 2)²/(2ⁿ(n + 2)²) ∑_{v ∈ V} g(√((n + 2)/(n − 2)) Ωv + µ)`. -/
noncomputable def mgRule41 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  4 / (n + 2) ^ 2 * ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    (n - 2) ^ 2 / (2 ^ n * (n + 2) ^ 2) *
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu)

/-- HM, (14.41), p. 809, as printed: the vertex weight `(n − 2)/(2ⁿ(n + 2)²)`. -/
noncomputable def mgRule41Printed {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  4 / (n + 2) ^ 2 * ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
      g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) +
    (n - 2) / (2 ^ n * (n + 2) ^ 2) *
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu)

/-- **(14.41)** (HM, p. 809), corrected: for `n ≥ 3`, (14.41) is `π^{−n/2}` times (14.40) applied
to `g(√2Ωz + µ)`, and gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 5`. -/
theorem eq_14_41 {n : ℕ} (hn : 3 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule41 Ω mu g = ((√π) ^ n)⁻¹ * mgRule40 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 5 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule41 Ω mu g := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √2 * √(((n : ℝ) + 2) / 4) = √((n + 2) / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have ht : √2 * √(((n : ℝ) + 2) / (2 * (n - 2))) = √((n + 2) / (n - 2)) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp
  have hb : msAxisSum √(((n : ℝ) + 2) / 4) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ j, (g (√((n + 2) / 2) • (Ω *ᵥ Pi.single j 1) + mu) +
        g ((-√((n + 2) / 2)) • (Ω *ᵥ Pi.single j 1) + mu)) := by
    unfold msAxisSum
    refine Finset.sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [mg_axis_map, mg_axis_map, hr, mul_neg, hr]
  have hv : msVertexSum √(((n : ℝ) + 2) / (2 * (n - 2))) (fun z => g ((√2 • Ω) *ᵥ z + mu)) =
      ∑ σ : Fin n → Bool, g (√((n + 2) / (n - 2)) • (Ω *ᵥ msVertex 1 σ) + mu) := by
    unfold msVertexSum
    refine Finset.sum_congr rfl fun σ _ => ?_
    beta_reduce
    rw [mg_vertex_map, ht]
  have hform : mgRule41 Ω mu g = ((√π) ^ n)⁻¹ * mgRule40 n (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule41, mgRule40, msRule, hb, hv]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_40 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- HM, (14.41), p. 809, as printed: for `n ≥ 4` the printed weights do not sum to one, so the
rule fails for `g = 1`: it gives `(9n − 2)/(n + 2)²` while `E 1 = 1`. -/
theorem eq_14_41_printed_counterexample {n : ℕ} (hn : 4 ≤ n) (mu : Fin n → ℝ)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det) :
    mgRule41Printed Ω mu (fun _ => 1) = (9 * n - 2) / (n + 2) ^ 2 ∧
      mgRule41Printed Ω mu (fun _ => 1) ≠ ∫ x, (fun _ => (1 : ℝ)) x * geDensity mu Ω x := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hval : mgRule41Printed Ω mu (fun _ => 1) = (9 * n - 2) / (n + 2) ^ 2 := by
    rw [mgRule41Printed]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, nsmul_eq_mul]
    have : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  refine ⟨hval, ?_⟩
  simp only [one_mul]
  rw [eq_14_27_mass mu hΩ, hval]
  intro h
  have : (0 : ℝ) < (n + 2) ^ 2 := by positivity
  field_simp at h
  nlinarith

end HM.DifferentiationIntegration

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Golub–Welsch: Gaussian nodes and weights from the Jacobi matrix

HM, §14.4.2, pp. 805–806 (Golub and Welsch (1969)). Let `φ₀ = 1`, `φ₁ = a₁x + b₁` and
`φₖ = (aₖx + bₖ)φₖ₋₁ − cₖφₖ₋₂` (13.22), with `aₖ > 0` and `cₖ > 0` (`k ≥ 2`). Put
`αₖ = −bₖ/aₖ`, `βₖ = √(c_{k+1}/(aₖa_{k+1}))` and let `J` be the symmetric tridiagonal `m × m`
matrix with diagonal `α₁, …, α_m` and off-diagonal `β₁, …, β_{m−1}` (`gwJ`). With
`dⱼ = ∏_{l ≤ j} a_lβ_l` and `qⱼ = φⱼ/dⱼ` (`gwQ`):

* `gw_three_term`: `x qᵢ = βᵢqᵢ₋₁ + α_{i+1}qᵢ + β_{i+1}q_{i+1}` (the symmetrised recurrence);
* `gw_mulVec`: the rows of `J v`;
* `gw_eigen_of_root`: every zero `x` of `φ_m` is an eigenvalue of `J`, with eigenvector
  `(q₀(x), …, q_{m−1}(x))`;
* `gw_root_of_eigen`: every eigenvalue of `J` is a zero of `φ_m`, and its eigenvectors are
  multiples of that vector — so the nodes of the Gaussian rule are exactly the eigenvalues of `J`;
* `gw_weight`: if the `φⱼ` are orthogonal for `ω dμ` and `(w, x)` is the Gaussian rule on the
  zeros of `φ_m`, then `wₖ = µ₀ v₀²/‖v‖²` for every eigenvector `v` of `J` for `xₖ`, where
  `µ₀ = ∫ ω dμ`: the weights are `µ₀` times the squared first components of the orthonormal
  eigenvectors;
* `eq_14_32`: for the Hermite polynomials `aᵢ = 2`, `bᵢ = 0`, `cᵢ = 2(i − 1)`, so `αᵢ = 0` and
  `βᵢ = √(i/2)`; `eq_14_32_nodes_weights`: the Gauss–Hermite nodes are the eigenvalues of this `J`
  and `ω̃ₖ = ωₖ/√π = v₀²/‖v‖²`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Matrix Real

/-- HM, p. 805: `αₖ = −bₖ/aₖ`. -/
noncomputable def gwAlpha (a b : ℕ → ℝ) (k : ℕ) : ℝ := -b k / a k

/-- HM, p. 805: `βₖ = √(c_{k+1}/(aₖ a_{k+1}))`. -/
noncomputable def gwBeta (a c : ℕ → ℝ) (k : ℕ) : ℝ := √(c (k + 1) / (a k * a (k + 1)))

/-- The entries of the Jacobi matrix, 0-based: `J i i = α_{i+1}` and
`J i (i+1) = J (i+1) i = β_{i+1}`. -/
noncomputable def gwJfun (a b c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j = i then gwAlpha a b (i + 1) else if j = i + 1 then gwBeta a c (i + 1)
    else if i = j + 1 then gwBeta a c (j + 1) else 0

/-- HM, p. 805: the `m × m` Jacobi matrix `J`. -/
noncomputable def gwJ (a b c : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => gwJfun a b c i j

/-- The normalising constants `dⱼ = ∏_{l=1}^{j} a_l β_l`. -/
noncomputable def gwD (a c : ℕ → ℝ) (j : ℕ) : ℝ := ∏ l ∈ Ico 1 (j + 1), (a l * gwBeta a c l)

/-- The symmetrised polynomials `qⱼ = φⱼ/dⱼ`. -/
noncomputable def gwQ (a c : ℕ → ℝ) (φ : ℕ → ℝ[X]) (j : ℕ) : ℝ[X] := C (gwD a c j)⁻¹ * φ j

/-- The recurrence (13.22) with `φ₀ = 1`, `φ₁ = a₁x + b₁`. -/
def gwRec (a b c : ℕ → ℝ) (φ : ℕ → ℝ[X]) : Prop :=
  φ 0 = 1 ∧ φ 1 = C (a 1) * X + C (b 1) ∧
    ∀ k, φ (k + 2) = (C (a (k + 2)) * X + C (b (k + 2))) * φ (k + 1) - C (c (k + 2)) * φ k

variable {a b c : ℕ → ℝ} {φ : ℕ → ℝ[X]}

theorem gw_beta_pos (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) {k : ℕ} (hk : 1 ≤ k) :
    0 < gwBeta a c k :=
  Real.sqrt_pos.mpr (div_pos (hc _ (by omega)) (mul_pos (ha _) (ha _)))

theorem gw_beta_sq (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) {k : ℕ} (hk : 1 ≤ k) :
    gwBeta a c k ^ 2 = c (k + 1) / (a k * a (k + 1)) :=
  Real.sq_sqrt (div_pos (hc _ (by omega)) (mul_pos (ha _) (ha _))).le

theorem gw_D_succ (j : ℕ) : gwD a c (j + 1) = gwD a c j * (a (j + 1) * gwBeta a c (j + 1)) := by
  rw [gwD, gwD, Finset.prod_Ico_succ_top (by omega)]

theorem gw_D_pos (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (j : ℕ) : 0 < gwD a c j :=
  Finset.prod_pos fun l hl =>
    mul_pos (ha l) (gw_beta_pos ha hc (Finset.mem_Ico.mp hl).1)

/-- HM, p. 805 (the symmetrised three-term recurrence):
`X qᵢ = βᵢ qᵢ₋₁ + α_{i+1} qᵢ + β_{i+1} q_{i+1}`
(with no `qᵢ₋₁` term for `i = 0`). -/
theorem gw_three_term (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    (i : ℕ) :
    X * gwQ a c φ i = (if i = 0 then 0 else C (gwBeta a c i) * gwQ a c φ (i - 1)) +
      C (gwAlpha a b (i + 1)) * gwQ a c φ i + C (gwBeta a c (i + 1)) * gwQ a c φ (i + 1) := by
  obtain ⟨h0, h1, hk⟩ := hφ
  have hD := gw_D_pos ha hc
  rcases i with _ | k
  · have hd1 : gwD a c 1 = a 1 * gwBeta a c 1 := by rw [gw_D_succ]; simp [gwD]
    have hb1 := (gw_beta_pos ha hc (le_refl 1)).ne'
    have ha1 := (ha 1).ne'
    simp only [↓reduceIte, zero_add, gwQ, h0, h1, hd1, gwAlpha]
    have hd0 : gwD a c 0 = 1 := by simp [gwD]
    rw [hd0]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_one, inv_one]
    field_simp
    ring
  · have hb1 := (gw_beta_pos ha hc (show 1 ≤ k + 1 by omega)).ne'
    have hb2 := (gw_beta_pos ha hc (show 1 ≤ k + 2 by omega)).ne'
    have hsq := gw_beta_sq ha hc (show 1 ≤ k + 1 by omega)
    have hdk := (hD k).ne'
    have hk1 : gwD a c (k + 1) = gwD a c k * (a (k + 1) * gwBeta a c (k + 1)) := gw_D_succ k
    have hk2 : gwD a c (k + 2) = gwD a c (k + 1) * (a (k + 2) * gwBeta a c (k + 2)) :=
      gw_D_succ (k + 1)
    have ha1 := (ha (k + 1)).ne'
    have ha2 := (ha (k + 2)).ne'
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, gwQ, gwAlpha]
    rw [show k + 1 + 1 = k + 2 by ring, hk k, hk2, hk1]
    apply Polynomial.funext
    intro x
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_sub]
    have hc' : c (k + 2) = gwBeta a c (k + 1) ^ 2 * (a (k + 1) * a (k + 2)) := by
      rw [hsq, show k + 1 + 1 = k + 2 by ring]; field_simp
    rw [hc']
    field_simp
    ring

/-- The rows of `J v` (with `w` the extension of `v` by zero):
`(Jv)ᵢ = βᵢ wᵢ₋₁ + α_{i+1} wᵢ + β_{i+1} w_{i+1}`. -/
theorem gw_mulVec {m : ℕ} (w : ℕ → ℝ) (hw : w m = 0) (i : Fin m) :
    (gwJ a b c m *ᵥ fun j : Fin m => w j) i =
      (if (i : ℕ) = 0 then 0 else gwBeta a c i * w (i - 1)) + gwAlpha a b (i + 1) * w i +
        gwBeta a c (i + 1) * w (i + 1) := by
  simp only [Matrix.mulVec, dotProduct, gwJ]
  rw [Fin.sum_univ_eq_sum_range (fun j => gwJfun a b c i j * w j) m]
  have e : ∀ j, gwJfun a b c i j * w j = (if j = i then gwAlpha a b (i + 1) * w j else 0) +
      (if j = i + 1 then gwBeta a c (i + 1) * w j else 0) +
      (if (i : ℕ) = j + 1 then gwBeta a c (j + 1) * w j else 0) := by
    intro j
    unfold gwJfun
    split_ifs <;> first | omega | ring
  simp_rw [e, Finset.sum_add_distrib]
  have hi := i.isLt
  rw [Finset.sum_ite_eq' (range m) (i : ℕ), Finset.sum_ite_eq' (range m) ((i : ℕ) + 1)]
  simp only [Finset.mem_range.mpr hi, ↓reduceIte]
  have h3 : ∑ j ∈ range m, (if (i : ℕ) = j + 1 then gwBeta a c (j + 1) * w j else 0) =
      if (i : ℕ) = 0 then 0 else gwBeta a c i * w (i - 1) := by
    split_ifs with h0
    · exact Finset.sum_eq_zero fun j _ => by
        have : ¬ ((i : ℕ) = j + 1) := by omega
        simp only [this, ↓reduceIte]
    · obtain ⟨p, hp⟩ : ∃ p, (i : ℕ) = p + 1 := ⟨(i : ℕ) - 1, by omega⟩
      rw [hp]
      simp_rw [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq (range m) p]
      have hp' : p ∈ range m := Finset.mem_range.mpr (by omega)
      simp only [hp', ↓reduceIte, Nat.add_sub_cancel]
  rw [h3]
  by_cases hm : (i : ℕ) + 1 < m
  · simp only [Finset.mem_range.mpr hm, ↓reduceIte]; ring
  · have : (i : ℕ) + 1 = m := by omega
    have hn : ¬ ((i : ℕ) + 1 ∈ range m) := by simpa using hm
    simp only [hn, ↓reduceIte]
    rw [this, hw]; ring

/-- HM, p. 805 (Golub–Welsch): every zero `x` of `φ_m` (`m ≥ 1`) is an eigenvalue of `J`, with
the nonzero eigenvector `(q₀(x), …, q_{m−1}(x))`. -/
theorem gw_eigen_of_root (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : (φ m).eval x = 0) :
    gwJ a b c m *ᵥ (fun j : Fin m => (gwQ a c φ j).eval x) =
        x • (fun j : Fin m => (gwQ a c φ j).eval x) ∧
      (fun j : Fin m => (gwQ a c φ j).eval x) ≠ 0 := by
  have hqm : (gwQ a c φ m).eval x = 0 := by simp [gwQ, hx]
  constructor
  · funext i
    rw [gw_mulVec (fun j => (gwQ a c φ j).eval x) hqm i]
    have h := congrArg (Polynomial.eval x) (gw_three_term ha hc hφ i)
    simp only [eval_mul, eval_X, eval_add, eval_C] at h
    rw [Pi.smul_apply, smul_eq_mul, h]
    split_ifs <;> simp
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp only [Pi.zero_apply, gwQ, hφ.1, gwD] at this
    simp at this

/-- HM, p. 805 (Golub–Welsch, converse): if `J v = λ v` with `v ≠ 0`, then `φ_m(λ) = 0` and
`vᵢ = v₀ qᵢ(λ)` for all `i`: the eigenvalues of `J` are exactly the zeros of `φ_m` and each
eigenspace is spanned by `(q₀(λ), …, q_{m−1}(λ))`. -/
theorem gw_root_of_eigen (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {m : ℕ} {lam : ℝ} {v : Fin m → ℝ} (hv : v ≠ 0) (hJ : gwJ a b c m *ᵥ v = lam • v) :
    (φ m).eval lam = 0 ∧ ∀ i : Fin m, v i = v ⟨0, by
      by_contra h; exact hv (funext fun i => absurd i.isLt (by omega))⟩ *
        (gwQ a c φ i).eval lam := by
  have hm : 0 < m := by
    by_contra h; exact hv (funext fun i => absurd i.isLt (by omega))
  set w : ℕ → ℝ := fun j => if h : j < m then v ⟨j, h⟩ else 0 with hw
  have hwm : w m = 0 := by simp [hw]
  have hvw : v = fun j : Fin m => w j := by funext j; simp [hw, j.isLt]
  set Q : ℕ → ℝ := fun j => (gwQ a c φ j).eval lam with hQ
  have hQ0 : Q 0 = 1 := by simp [hQ, gwQ, hφ.1, gwD]
  have hrow : ∀ i, i < m → (if i = 0 then 0 else gwBeta a c i * w (i - 1)) +
      gwAlpha a b (i + 1) * w i + gwBeta a c (i + 1) * w (i + 1) = lam * w i := by
    intro i hi
    have h := congrFun hJ ⟨i, hi⟩
    rw [hvw, gw_mulVec w hwm] at h
    simpa [hw, hi] using h
  have hQrow : ∀ i, (if i = 0 then 0 else gwBeta a c i * Q (i - 1)) +
      gwAlpha a b (i + 1) * Q i + gwBeta a c (i + 1) * Q (i + 1) = lam * Q i := by
    intro i
    rcases i with _ | k
    · have h := congrArg (Polynomial.eval lam) (gw_three_term ha hc hφ 0)
      simp only [↓reduceIte, zero_add, eval_mul, eval_X, eval_add, eval_C] at h
      simp only [↓reduceIte, zero_add, hQ]
      linarith
    · have h := congrArg (Polynomial.eval lam) (gw_three_term ha hc hφ (k + 1))
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, eval_mul, eval_X,
        eval_add, eval_C] at h
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hQ]
      linarith
  -- `w i = w 0 · Q i` for `i ≤ m`, two steps at a time
  have key : ∀ i, i + 1 ≤ m → w i = w 0 * Q i ∧ w (i + 1) = w 0 * Q (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨by rw [hQ0, mul_one], ?_⟩
      have r := hrow 0 hm
      have q := hQrow 0
      simp only [↓reduceIte, zero_add] at r q
      have hb := (gw_beta_pos ha hc (le_refl 1)).ne'
      have : gwBeta a c 1 * (w 1 - w 0 * Q 1) = 0 := by
        rw [hQ0] at q; linear_combination r - w 0 * q
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have r := hrow (k + 1) (by omega)
      have q := hQrow (k + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at r q
      have hb := (gw_beta_pos ha hc (show 1 ≤ k + 1 + 1 by omega)).ne'
      have : gwBeta a c (k + 1 + 1) * (w (k + 1 + 1) - w 0 * Q (k + 1 + 1)) = 0 := by
        rw [h1, h2] at r; linear_combination r - w 0 * q
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
  have hall : ∀ i : Fin m, v i = v ⟨0, hm⟩ * Q i := by
    intro i
    have := (key i (by omega)).1
    rw [hvw]
    simpa [hw, i.isLt, hm] using this
  refine ⟨?_, fun i => hall i⟩
  have hlast := (key (m - 1) (by omega)).2
  rw [show m - 1 + 1 = m by omega, hwm] at hlast
  have hv0 : v ⟨0, hm⟩ ≠ 0 := by
    intro h0
    apply hv
    funext i
    rw [hall i, h0, zero_mul]; rfl
  have hw0 : w 0 = v ⟨0, hm⟩ := by simp [hw, hm]
  rw [hw0] at hlast
  have hQm : Q m = 0 := (mul_eq_zero.mp hlast.symm).resolve_left hv0
  simp only [hQ, gwQ, eval_mul, eval_C] at hQm
  exact (mul_eq_zero.mp hQm).resolve_left (inv_ne_zero (gw_D_pos ha hc m).ne')

/-- `deg φⱼ ≤ j` under the recurrence. -/
theorem gw_natDegree_le (hφ : gwRec a b c φ) : ∀ j, (φ j).natDegree ≤ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  rcases j with _ | _ | k
  · rw [hφ.1]; simp
  · rw [hφ.2.1]
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      (by simp))
  · rw [hφ.2.2 k]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 : (C (a (k + 2)) * X + C (b (k + 2))).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
          (by simp))
      have := ih (k + 1) (by omega)
      omega
    · exact (natDegree_C_mul_le _ _).trans ((ih k (by omega)).trans (by omega))

/-- The moment functional `L(p) = ∫ p ω dμ` as a linear map (all moments finite). -/
noncomputable def gwL {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ y, p.eval y * ω y ∂μ
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add (gq_integrable hI p) (gq_integrable hI q)
  map_smul' r p := by
    simp only [eval_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact integral_const_mul r _

theorem gwL_apply {μ : Measure ℝ} {ω : ℝ → ℝ}
    (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ) (p : ℝ[X]) :
    gwL hI p = ∫ y, p.eval y * ω y ∂μ := rfl

/-- The `qⱼ` have equal norms: `∫ qⱼ² ω dμ = ∫ ω dμ` for all `j`, when the `φⱼ` are orthogonal. -/
theorem gw_norms (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {μ : Measure ℝ} {ω : ℝ → ℝ} (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (horth : ∀ i j, i ≠ j → gwL hI (φ i * φ j) = 0) :
    (∀ i j, i ≠ j → gwL hI (gwQ a c φ i * gwQ a c φ j) = 0) ∧
      ∀ j, gwL hI (gwQ a c φ j * gwQ a c φ j) = gwL hI 1 := by
  have hq : ∀ i j, i ≠ j → gwL hI (gwQ a c φ i * gwQ a c φ j) = 0 := by
    intro i j hij
    have : gwQ a c φ i * gwQ a c φ j = C ((gwD a c i)⁻¹ * (gwD a c j)⁻¹) * (φ i * φ j) := by
      simp only [gwQ, C_mul]; ring
    rw [this, C_mul', map_smul, horth i j hij, smul_zero]
  refine ⟨hq, fun j => ?_⟩
  induction j with
  | zero => simp [gwQ, hφ.1, gwD]
  | succ k ih =>
    rw [← ih]
    have hb := (gw_beta_pos ha hc (show 1 ≤ k + 1 by omega)).ne'
    have hLhs : gwL hI ((X * gwQ a c φ k) * gwQ a c φ (k + 1)) =
        gwBeta a c (k + 1) * gwL hI (gwQ a c φ (k + 1) * gwQ a c φ (k + 1)) := by
      rw [gw_three_term ha hc hφ k, add_mul, add_mul, map_add, map_add]
      have e1 : gwL hI ((if k = 0 then 0 else C (gwBeta a c k) * gwQ a c φ (k - 1)) *
          gwQ a c φ (k + 1)) = 0 := by
        split_ifs with h0
        · simp
        · rw [mul_assoc, C_mul', map_smul, hq (k - 1) (k + 1) (by omega), smul_zero]
      have e2 : gwL hI (C (gwAlpha a b (k + 1)) * gwQ a c φ k * gwQ a c φ (k + 1)) = 0 := by
        rw [mul_assoc, C_mul', map_smul, hq k (k + 1) (by omega), smul_zero]
      rw [e1, e2, mul_assoc, C_mul', map_smul, smul_eq_mul]
      ring
    have hRhs : gwL hI (gwQ a c φ k * (X * gwQ a c φ (k + 1))) =
        gwBeta a c (k + 1) * gwL hI (gwQ a c φ k * gwQ a c φ k) := by
      rw [gw_three_term ha hc hφ (k + 1)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [mul_add, mul_add, map_add, map_add]
      have e2 : gwL hI (gwQ a c φ k * (C (gwAlpha a b (k + 1 + 1)) * gwQ a c φ (k + 1))) = 0 := by
        rw [mul_left_comm, C_mul', map_smul, hq k (k + 1) (by omega), smul_zero]
      have e3 : gwL hI (gwQ a c φ k * (C (gwBeta a c (k + 1 + 1)) * gwQ a c φ (k + 1 + 1))) =
          0 := by
        rw [mul_left_comm, C_mul', map_smul, hq k (k + 1 + 1) (by omega), smul_zero]
      rw [e2, e3, mul_left_comm, C_mul', map_smul, smul_eq_mul]
      ring
    have hcomm : gwL hI ((X * gwQ a c φ k) * gwQ a c φ (k + 1)) =
        gwL hI (gwQ a c φ k * (X * gwQ a c φ (k + 1))) := by
      congr 1; ring
    rw [hLhs, hRhs] at hcomm
    exact mul_left_cancel₀ hb hcomm

/-- HM, p. 806 (Golub–Welsch weights): let the `φⱼ` be orthogonal for `ω dμ`, `µ₀ = ∫ ω dμ > 0`,
and `(w, x)` an `m`-point Gaussian rule. Then for every node `xₖ` that is an eigenvalue of `J`
(by `gw_eigen_of_root` every zero of `φ_m` is) and every eigenvector `v` of `J` for `xₖ`,
`wₖ = µ₀ v₀²/‖v‖²`: the weight is `µ₀` times the
squared first component of the normalised eigenvector. -/
theorem gw_weight (ha : ∀ k, 0 < a k) (hc : ∀ k, 2 ≤ k → 0 < c k) (hφ : gwRec a b c φ)
    {μ : Measure ℝ} {ω : ℝ → ℝ} (hI : ∀ k : ℕ, Integrable (fun y => y ^ k * ω y) μ)
    (horth : ∀ i j, i ≠ j → gwL hI (φ i * φ j) = 0) (hmu : 0 < ∫ y, ω y ∂μ) {m : ℕ}
    {w x : Fin m → ℝ} (hG : Miao.NumericalMethods.nqIsGaussRule μ ω w x)
    (k : Fin m) {v : Fin m → ℝ} (hv : v ≠ 0)
    (hJ : gwJ a b c m *ᵥ v = x k • v) :
    w k = (∫ y, ω y ∂μ) * v ⟨0, Fin.pos k⟩ ^ 2 / ∑ i, v i ^ 2 := by
  have hm : 0 < m := Fin.pos k
  have hL1 : gwL hI 1 = ∫ y, ω y ∂μ := by rw [gwL_apply]; simp
  obtain ⟨hq, hN⟩ := gw_norms ha hc hφ hI horth
  set mu0 := ∫ y, ω y ∂μ with hmu0
  -- exactness on products `qᵢqⱼ`, `i, j < m`
  have hex : ∀ i j : Fin m, ∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l)) =
      if i = j then mu0 else 0 := by
    intro i j
    have hdeg : (gwQ a c φ i * gwQ a c φ j).natDegree < 2 * m := by
      refine natDegree_mul_le.trans_lt ?_
      have h1 : (gwQ a c φ i).natDegree ≤ i :=
        (natDegree_C_mul_le _ _).trans (gw_natDegree_le hφ i)
      have h2 : (gwQ a c φ j).natDegree ≤ j :=
        (natDegree_C_mul_le _ _).trans (gw_natDegree_le hφ j)
      have := i.isLt; have := j.isLt; omega
    have h := Miao.NumericalMethods.nq_gauss_exact hG hdeg
    rw [Miao.NumericalMethods.nqQuad] at h
    rw [show (∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l))) =
      ∑ l, w l * (gwQ a c φ i * gwQ a c φ j).eval (x l) by simp only [eval_mul], ← h,
      ← gwL_apply hI]
    split_ifs with hij
    · rw [hij, hN, hL1]
    · exact hq i j (fun e => hij (Fin.ext e))
  -- the Christoffel identity `wₖ ∑ⱼ qⱼ(xₖ)² = µ₀`
  set A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j l => (gwQ a c φ j).eval (x l)
  set B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun l j => w l * (gwQ a c φ j).eval (x l) / mu0
  have hAB : A * B = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    have := hex i j
    have e : ∑ l, (gwQ a c φ i).eval (x l) * (w l * (gwQ a c φ j).eval (x l) / mu0) =
        (∑ l, w l * ((gwQ a c φ i).eval (x l) * (gwQ a c φ j).eval (x l))) / mu0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, this]
    split_ifs
    · exact div_self hmu.ne'
    · exact zero_div _
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hchr : w k * ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 = mu0 := by
    have := congrFun (congrFun hBA k) k
    simp only [A, B, Matrix.mul_apply, Matrix.one_apply_eq, Matrix.of_apply] at this
    rw [Finset.mul_sum]
    have e : ∑ j : Fin m, w k * (gwQ a c φ j).eval (x k) / mu0 * (gwQ a c φ j).eval (x k) =
        (∑ j : Fin m, w k * (gwQ a c φ j).eval (x k) ^ 2) / mu0 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, div_eq_one_iff_eq hmu.ne'] at this
    exact this
  -- the eigenvector is a multiple of `(qⱼ(xₖ))ⱼ`
  obtain ⟨-, hvq⟩ := gw_root_of_eigen ha hc hφ hv hJ
  have hv0 : v ⟨0, hm⟩ ≠ 0 := by
    intro h0; apply hv; funext i; rw [hvq i, h0, zero_mul]; rfl
  have hsum : ∑ i, v i ^ 2 = v ⟨0, hm⟩ ^ 2 * ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hvq i]; ring
  have hSpos : ∑ j : Fin m, (gwQ a c φ j).eval (x k) ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at hchr; exact hmu.ne' hchr.symm
  rw [hsum]
  field_simp
  linear_combination hchr

/-- HM, p. 805, (13.23) in the form (13.22): the Hermite polynomials satisfy the recurrence with
`aᵢ = 2`, `bᵢ = 0`, `cᵢ = 2(i − 1)`. -/
theorem gw_hermite_rec :
    gwRec (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1))
      Miao.NumericalMethods.ni_hermite := by
  obtain ⟨h0, h1, h2⟩ := HM.FunctionApproximation.eq_13_23
  refine ⟨h0, ?_, fun k => ?_⟩
  · rw [h1, map_zero, add_zero, map_ofNat C 2]
  · rw [h2 k]
    beta_reduce
    rw [show (2 : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) = 2 * ((k : ℝ) + 1) by push_cast; ring,
      map_zero, add_zero, map_ofNat C 2]

/-- **(14.32)** (HM, p. 806): for the Hermite polynomials `αᵢ = 0` and `βᵢ = √(i/2)` (`i ≥ 1`). -/
theorem eq_14_32 (i : ℕ) :
    gwAlpha (fun _ => 2) (fun _ => 0) i = 0 ∧
      gwBeta (fun _ => 2) (fun i => 2 * ((i : ℝ) - 1)) i = √(i / 2) := by
  refine ⟨by simp [gwAlpha], ?_⟩
  rw [gwBeta]
  congr 1
  push_cast
  ring

/-- HM, pp. 805–806 (Golub–Welsch for Gauss–Hermite): for `m ≥ 1`, the nodes of the `m`-point
Gauss–Hermite rule are exactly the eigenvalues of the matrix `J` of (14.32), and the weights
`ω̃ₖ = ωₖ/√π` are the squared first components of the normalised eigenvectors. -/
theorem eq_14_32_nodes_weights {m : ℕ} (hm : 1 ≤ m) :
    ∃ z : Fin m → ℝ, StrictMono z ∧
      Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2))
        (gqWeight volume (fun y => Real.exp (-y ^ 2)) z) z ∧
      (∀ k, ∃ v : Fin m → ℝ, v ≠ 0 ∧
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = z k • v) ∧
      (∀ (lam : ℝ) (v : Fin m → ℝ), v ≠ 0 →
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = lam • v →
          ∃ k, lam = z k) ∧
      ∀ (k : Fin m) (v : Fin m → ℝ), v ≠ 0 →
        gwJ (fun _ => 2) (fun _ => 0) (fun i => 2 * ((i : ℝ) - 1)) m *ᵥ v = z k • v →
          gqWeight volume (fun y => Real.exp (-y ^ 2)) z k / √π =
            v ⟨0, Fin.pos k⟩ ^ 2 / ∑ i, v i ^ 2 := by
  have ha : ∀ k : ℕ, (0 : ℝ) < (fun _ => (2 : ℝ)) k := fun _ => two_pos
  have hc : ∀ k : ℕ, 2 ≤ k → (0 : ℝ) < (fun i : ℕ => 2 * ((i : ℝ) - 1)) k := by
    intro k hk
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only; linarith
  obtain ⟨z, hmono, hroot, -, hG⟩ := gh_exists m
  refine ⟨z, hmono, hG, fun k => ?_, fun lam v hv hJ => ?_, fun k v hv hJ => ?_⟩
  · exact ⟨_, (gw_eigen_of_root ha hc gw_hermite_rec hm (hroot k)).2,
      (gw_eigen_of_root ha hc gw_hermite_rec hm (hroot k)).1⟩
  · have h := (gw_root_of_eigen ha hc gw_hermite_rec hv hJ).1
    rw [gh_hermite_eq_prod hmono.injective hroot, eval_mul, eval_C, eval_prod] at h
    have h2 : ∏ k, (Polynomial.eval lam (X - C (z k))) = 0 :=
      (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ two_ne_zero)
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp h2
    simp only [eval_sub, eval_X, eval_C] at hk
    exact ⟨k, sub_eq_zero.mp hk⟩
  · have horth : ∀ i j, i ≠ j →
        gwL gh_moments (Miao.NumericalMethods.ni_hermite i *
          Miao.NumericalMethods.ni_hermite j) = 0 := by
      intro i j hij
      rw [gwL_apply]
      have h := HM.FunctionApproximation.eq_13_24 i j
      simp only [hij, ↓reduceIte] at h
      rw [← h]
      congr 1; funext y; rw [eval_mul]; ring
    have hmu : 0 < ∫ y : ℝ, Real.exp (-y ^ 2) := by
      rw [Miao.NumericalMethods.nq_integral_exp_neg_sq]; positivity
    have h := gw_weight ha hc gw_hermite_rec gh_moments horth hmu hG k hv hJ
    rw [h, Miao.NumericalMethods.nq_integral_exp_neg_sq]
    have : (√π : ℝ) ≠ 0 := by positivity
    field_simp

end HM.DifferentiationIntegration

set_option linter.style.longLine false
#print axioms HM.DifferentiationIntegration.dFD
#print axioms HM.DifferentiationIntegration.dBD
#print axioms HM.DifferentiationIntegration.dCD
#print axioms HM.DifferentiationIntegration.dC2D
#print axioms HM.DifferentiationIntegration.fd_taylor
#print axioms HM.DifferentiationIntegration.eq_14_1
#print axioms HM.DifferentiationIntegration.eq_14_2
#print axioms HM.DifferentiationIntegration.fd_backward_error
#print axioms HM.DifferentiationIntegration.eq_14_3
#print axioms HM.DifferentiationIntegration.eq_14_4
#print axioms HM.DifferentiationIntegration.eq_14_4_bound
#print axioms HM.DifferentiationIntegration.eq_14_5
#print axioms HM.DifferentiationIntegration.eq_14_5_bound
#print axioms HM.DifferentiationIntegration.eq_14_5_bound_C4
#print axioms HM.DifferentiationIntegration.fd_roundoff_bound
#print axioms HM.DifferentiationIntegration.fd_roundoff_printed_counterexample
#print axioms HM.DifferentiationIntegration.eq_14_6
#print axioms HM.DifferentiationIntegration.fd_min_sq_inv
#print axioms HM.DifferentiationIntegration.fd_min_linear_inv_sq
#print axioms HM.DifferentiationIntegration.fd_cube_root_exists
#print axioms HM.DifferentiationIntegration.eq_14_7_bound
#print axioms HM.DifferentiationIntegration.eq_14_7
#print axioms HM.DifferentiationIntegration.eq_14_7_printed
#print axioms HM.DifferentiationIntegration.fd_second_roundoff_bound
#print axioms HM.DifferentiationIntegration.fd_deriv_line
#print axioms HM.DifferentiationIntegration.eq_14_9
#print axioms HM.DifferentiationIntegration.eq_14_10
#print axioms HM.DifferentiationIntegration.eq_14_11
#print axioms HM.DifferentiationIntegration.richStep
#print axioms HM.DifferentiationIntegration.richCoef
#print axioms HM.DifferentiationIntegration.eq_14_8
#print axioms HM.DifferentiationIntegration.eq_14_8_coeffs
#print axioms HM.DifferentiationIntegration.richCol
#print axioms HM.DifferentiationIntegration.algorithm_14_2_1_table
#print axioms HM.DifferentiationIntegration.algorithm_14_2_1
#print axioms HM.DifferentiationIntegration.mpD2
#print axioms HM.DifferentiationIntegration.fourPoint
#print axioms HM.DifferentiationIntegration.fourPointPrinted
#print axioms HM.DifferentiationIntegration.mp_even_part
#print axioms HM.DifferentiationIntegration.mp_norm_le
#print axioms HM.DifferentiationIntegration.mp_line_even
#print axioms HM.DifferentiationIntegration.eq_14_12
#print axioms HM.DifferentiationIntegration.eq_14_13
#print axioms HM.DifferentiationIntegration.eq_14_14
#print axioms HM.DifferentiationIntegration.eq_14_14_order
#print axioms HM.DifferentiationIntegration.eq_14_14_printed_counterexample
#print axioms HM.DifferentiationIntegration.ncP1
#print axioms HM.DifferentiationIntegration.eq_14_15
#print axioms HM.DifferentiationIntegration.eq_14_16
#print axioms HM.DifferentiationIntegration.eq_14_16_error
#print axioms HM.DifferentiationIntegration.eq_14_16_not_exact
#print axioms HM.DifferentiationIntegration.ncWeight
#print axioms HM.DifferentiationIntegration.ncRule
#print axioms HM.DifferentiationIntegration.nc_basis_eval
#print axioms HM.DifferentiationIntegration.eq_14_17
#print axioms HM.DifferentiationIntegration.simpson_weights
#print axioms HM.DifferentiationIntegration.eq_14_18
#print axioms HM.DifferentiationIntegration.eq_14_18_cubic
#print axioms HM.DifferentiationIntegration.gqPositive
#print axioms HM.DifferentiationIntegration.gqOrth
#print axioms HM.DifferentiationIntegration.gqWeight
#print axioms HM.DifferentiationIntegration.gq_integrable
#print axioms HM.DifferentiationIntegration.gq_const_sign
#print axioms HM.DifferentiationIntegration.gq_even_prod_nonneg
#print axioms HM.DifferentiationIntegration.gq_roots
#print axioms HM.DifferentiationIntegration.gq_exact_of_roots
#print axioms HM.DifferentiationIntegration.gq_weight_pos
#print axioms HM.DifferentiationIntegration.gq_exists
#print axioms HM.DifferentiationIntegration.gq_not_exact
#print axioms HM.DifferentiationIntegration.gq_positive_of_Ioo
#print axioms HM.DifferentiationIntegration.gr_hermite_unique
#print axioms HM.DifferentiationIntegration.gr_hermite_exists
#print axioms HM.DifferentiationIntegration.gr_monic_iterate
#print axioms HM.DifferentiationIntegration.gr_hermite_error
#print axioms HM.DifferentiationIntegration.gr_mean_value
#print axioms HM.DifferentiationIntegration.gr_remainder
#print axioms HM.DifferentiationIntegration.gc_node_zero
#print axioms HM.DifferentiationIntegration.theorem_14_3_1
#print axioms HM.DifferentiationIntegration.eq_13_32_gauss
#print axioms HM.DifferentiationIntegration.gc_T_eq_prod
#print axioms HM.DifferentiationIntegration.gc_moments
#print axioms HM.DifferentiationIntegration.gc_positive
#print axioms HM.DifferentiationIntegration.theorem_14_3_1_remainder
#print axioms HM.DifferentiationIntegration.gc_exact_of_T
#print axioms HM.DifferentiationIntegration.gcLobatto
#print axioms HM.DifferentiationIntegration.eq_14_20
#print axioms HM.DifferentiationIntegration.eq_14_20_exact
#print axioms HM.DifferentiationIntegration.eq_14_21
#print axioms HM.DifferentiationIntegration.gcv_interval
#print axioms HM.DifferentiationIntegration.gcv_node_mem
#print axioms HM.DifferentiationIntegration.eq_14_22
#print axioms HM.DifferentiationIntegration.eq_14_22_printed
#print axioms HM.DifferentiationIntegration.eq_14_23
#print axioms HM.DifferentiationIntegration.msMono
#print axioms HM.DifferentiationIntegration.msSgn
#print axioms HM.DifferentiationIntegration.msAxisSum
#print axioms HM.DifferentiationIntegration.msVertex
#print axioms HM.DifferentiationIntegration.msVertexSum
#print axioms HM.DifferentiationIntegration.msPairNode
#print axioms HM.DifferentiationIntegration.msPairSum
#print axioms HM.DifferentiationIntegration.msRule
#print axioms HM.DifferentiationIntegration.msHasDegree
#print axioms HM.DifferentiationIntegration.ms_sgn_pow_sum
#print axioms HM.DifferentiationIntegration.ms_mono_flip
#print axioms HM.DifferentiationIntegration.ms_mono_eq_zero
#print axioms HM.DifferentiationIntegration.ms_mono_single
#print axioms HM.DifferentiationIntegration.ms_mono_two
#print axioms HM.DifferentiationIntegration.ms_vertexSum_mono
#print axioms HM.DifferentiationIntegration.ms_pairSum_card
#print axioms HM.DifferentiationIntegration.ms_pairSum_one
#print axioms HM.DifferentiationIntegration.ms_pair_count
#print axioms HM.DifferentiationIntegration.ms_rule_odd
#print axioms HM.DifferentiationIntegration.ms_rule_zero
#print axioms HM.DifferentiationIntegration.ms_rule_single
#print axioms HM.DifferentiationIntegration.ms_rule_pair22
#print axioms HM.DifferentiationIntegration.ms_prod_single
#print axioms HM.DifferentiationIntegration.ms_prod_pair
#print axioms HM.DifferentiationIntegration.ms_even_classify
#print axioms HM.DifferentiationIntegration.ms_exact3
#print axioms HM.DifferentiationIntegration.ms_exact5
#print axioms HM.DifferentiationIntegration.cubeInt
#print axioms HM.DifferentiationIntegration.cubeMoment
#print axioms HM.DifferentiationIntegration.cube_moment_eq
#print axioms HM.DifferentiationIntegration.cube_moment_odd
#print axioms HM.DifferentiationIntegration.cube_moment_even
#print axioms HM.DifferentiationIntegration.cube_mono_integral
#print axioms HM.DifferentiationIntegration.cube_vertex_card
#print axioms HM.DifferentiationIntegration.eq_14_25
#print axioms HM.DifferentiationIntegration.eq_14_26
#print axioms HM.DifferentiationIntegration.geDensity
#print axioms HM.DifferentiationIntegration.geDensityPrinted
#print axioms HM.DifferentiationIntegration.ge_quad
#print axioms HM.DifferentiationIntegration.eq_14_28_standardise
#print axioms HM.DifferentiationIntegration.ge_gauss_integral
#print axioms HM.DifferentiationIntegration.eq_14_29
#print axioms HM.DifferentiationIntegration.eq_14_27_mass
#print axioms HM.DifferentiationIntegration.eq_14_27_printed
#print axioms HM.DifferentiationIntegration.gh_hermite_coeff
#print axioms HM.DifferentiationIntegration.gh_hermite_natDegree
#print axioms HM.DifferentiationIntegration.gh_moments
#print axioms HM.DifferentiationIntegration.gh_positive
#print axioms HM.DifferentiationIntegration.gh_orth
#print axioms HM.DifferentiationIntegration.gh_exists
#print axioms HM.DifferentiationIntegration.gh_hermite_eq_prod
#print axioms HM.DifferentiationIntegration.eq_14_30
#print axioms HM.DifferentiationIntegration.eq_14_31
#print axioms HM.DifferentiationIntegration.gh_second_moment
#print axioms HM.DifferentiationIntegration.gh_var_printed_counterexample
#print axioms HM.DifferentiationIntegration.eq_14_33
#print axioms HM.DifferentiationIntegration.gaussInt
#print axioms HM.DifferentiationIntegration.gaussMoment
#print axioms HM.DifferentiationIntegration.gauss_moment_rec
#print axioms HM.DifferentiationIntegration.gauss_moment_odd
#print axioms HM.DifferentiationIntegration.gauss_moment_values
#print axioms HM.DifferentiationIntegration.gauss_mono_integral
#print axioms HM.DifferentiationIntegration.gauss_moment_pow
#print axioms HM.DifferentiationIntegration.gauss_moment_pow22
#print axioms HM.DifferentiationIntegration.mg_axis_map
#print axioms HM.DifferentiationIntegration.mg_vertex_map
#print axioms HM.DifferentiationIntegration.eq_14_34
#print axioms HM.DifferentiationIntegration.mgRule35
#print axioms HM.DifferentiationIntegration.eq_14_35
#print axioms HM.DifferentiationIntegration.eq_14_36
#print axioms HM.DifferentiationIntegration.mgRule37
#print axioms HM.DifferentiationIntegration.eq_14_37
#print axioms HM.DifferentiationIntegration.mgRule38
#print axioms HM.DifferentiationIntegration.mgRule38Printed
#print axioms HM.DifferentiationIntegration.eq_14_38
#print axioms HM.DifferentiationIntegration.eq_14_38_card
#print axioms HM.DifferentiationIntegration.eq_14_38_printed_counterexample
#print axioms HM.DifferentiationIntegration.mgRule39
#print axioms HM.DifferentiationIntegration.eq_14_39
#print axioms HM.DifferentiationIntegration.mgRule40
#print axioms HM.DifferentiationIntegration.eq_14_40
#print axioms HM.DifferentiationIntegration.mgRule41
#print axioms HM.DifferentiationIntegration.mgRule41Printed
#print axioms HM.DifferentiationIntegration.eq_14_41
#print axioms HM.DifferentiationIntegration.eq_14_41_printed_counterexample
#print axioms HM.DifferentiationIntegration.gwAlpha
#print axioms HM.DifferentiationIntegration.gwBeta
#print axioms HM.DifferentiationIntegration.gwJfun
#print axioms HM.DifferentiationIntegration.gwJ
#print axioms HM.DifferentiationIntegration.gwD
#print axioms HM.DifferentiationIntegration.gwQ
#print axioms HM.DifferentiationIntegration.gwRec
#print axioms HM.DifferentiationIntegration.gw_beta_pos
#print axioms HM.DifferentiationIntegration.gw_beta_sq
#print axioms HM.DifferentiationIntegration.gw_D_succ
#print axioms HM.DifferentiationIntegration.gw_D_pos
#print axioms HM.DifferentiationIntegration.gw_three_term
#print axioms HM.DifferentiationIntegration.gw_mulVec
#print axioms HM.DifferentiationIntegration.gw_eigen_of_root
#print axioms HM.DifferentiationIntegration.gw_root_of_eigen
#print axioms HM.DifferentiationIntegration.gw_natDegree_le
#print axioms HM.DifferentiationIntegration.gwL
#print axioms HM.DifferentiationIntegration.gwL_apply
#print axioms HM.DifferentiationIntegration.gw_norms
#print axioms HM.DifferentiationIntegration.gw_weight
#print axioms HM.DifferentiationIntegration.gw_hermite_rec
#print axioms HM.DifferentiationIntegration.eq_14_32
#print axioms HM.DifferentiationIntegration.eq_14_32_nodes_weights
