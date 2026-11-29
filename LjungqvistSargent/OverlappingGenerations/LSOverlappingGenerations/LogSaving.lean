/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The two-period log-utility household

LS, Example 5 (p. 340), §9.4.1 (p. 344), §9.5.1 (p. 347), §9.8 (p. 359). Every log example of
Chapter 9 rests on one fact: with `ln c₁ + ln c₂` and budget `c₁ + αc₂ ≤ W` (`α > 0`, `W` the
wealth in date-1 goods), the unique optimum is `c₁ = W/2`, `c₂ = W/(2α)`. We prove it by AM–GM
(`4αc₁c₂ ≤ (c₁ + αc₂)² ≤ W²`), without calculus: `ls_log_argmax_iff`. With endowment
`(e₁, e₂)`, `W = e₁ + αe₂` and the saving function is `e₁ − c₁ = (e₁ − αe₂)/2`
(`ls_log_saving`): the offer curve `cᵢ = ½(yᵢ + αᵢy_{i+1})`, `c_{i+1} = cᵢ/αᵢ` of Example 5,
`s(α) = ½(w₁ − αw₂)` of §9.4.1, and `f(R) = ½(w₁ − w₂/R)` of §9.5.1 and §9.8.
-/

namespace LS.OverlappingGenerations

/-- AM–GM: on `x + αy ≤ W`, `xy ≤ (W/2)(W/(2α))`. -/
theorem ls_log_prod_le {W α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ W) : x * y ≤ W / 2 * (W / (2 * α)) := by
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  have h1 : (x + α * y) * (x + α * y) ≤ W * W := mul_self_le_mul_self (by positivity) hb
  nlinarith [sq_nonneg (x - α * y)]

/-- **The log household's optimum** (LS, pp. 340, 344). On the budget `x + αy ≤ W`, the bundle
`(x, y)` maximises `ln x + ln y` iff `x = W/2` and `y = W/(2α)`. -/
theorem ls_log_argmax_iff {W α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ W) :
    (∀ x' y', 0 < x' → 0 < y' → x' + α * y' ≤ W →
      Real.log x' + Real.log y' ≤ Real.log x + Real.log y) ↔
      x = W / 2 ∧ y = W / (2 * α) := by
  have hW : 0 < W := by nlinarith
  constructor
  · intro h
    have h1 := h (W / 2) (W / (2 * α)) (by positivity) (by positivity)
      (by field_simp; linarith)
    rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul hx.ne' hy.ne',
      Real.log_le_log_iff (by positivity) (by positivity)] at h1
    have h2 := ls_log_prod_le hα hx hy hb
    have he : x * y = W / 2 * (W / (2 * α)) := le_antisymm h2 h1
    have he' : 4 * α * (x * y) = W * W := by rw [he]; field_simp; ring
    have h3 : (x + α * y) * (x + α * y) ≤ W * W := mul_self_le_mul_self (by positivity) hb
    have h4 : (x - α * y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - α * y)]
    have h5 : x = α * y := by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h4]
    have h6 : x = W / 2 := by
      rw [h5] at he' hb
      have : (2 * (α * y) - W) * (2 * (α * y) + W) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h7 | h7
      · rw [h5]; linarith
      · nlinarith [mul_pos hα hy]
    refine ⟨h6, ?_⟩
    rw [h6] at h5
    field_simp
    linarith
  · rintro ⟨rfl, rfl⟩ x' y' hx' hy' hb'
    rw [← Real.log_mul hx'.ne' hy'.ne', ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (ls_log_prod_le hα hx' hy' hb')

/-- **The log saving function** (LS, (9.4.5), p. 344; (9.5.3), p. 345). With endowment
`(e₁, e₂)` and price `α` of second-period goods, the optimum is `c₁ = ½(e₁ + αe₂)`,
`c₂ = c₁/α`, and saving is `e₁ − c₁ = ½(e₁ − αe₂)`. -/
theorem ls_log_saving {e₁ e₂ α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y)
    (hb : x + α * y ≤ e₁ + α * e₂) :
    (∀ x' y', 0 < x' → 0 < y' → x' + α * y' ≤ e₁ + α * e₂ →
      Real.log x' + Real.log y' ≤ Real.log x + Real.log y) ↔
      x = (e₁ + α * e₂) / 2 ∧ y = x / α := by
  rw [ls_log_argmax_iff hα hx hy hb]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, h1]; field_simp
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, h1]; field_simp

/-- The saving of the log household: `e₁ − ½(e₁ + αe₂) = ½(e₁ − αe₂)`. -/
theorem ls_log_saving_eq (e₁ e₂ α : ℝ) : e₁ - (e₁ + α * e₂) / 2 = (e₁ - α * e₂) / 2 := by ring

end LS.OverlappingGenerations
