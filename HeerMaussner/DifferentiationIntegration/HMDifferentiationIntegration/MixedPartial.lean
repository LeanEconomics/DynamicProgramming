/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.FiniteDifferences
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Module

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
