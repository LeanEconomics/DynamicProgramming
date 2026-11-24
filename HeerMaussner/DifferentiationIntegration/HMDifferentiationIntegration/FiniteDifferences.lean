/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMFunctionApproximation.Taylor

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
