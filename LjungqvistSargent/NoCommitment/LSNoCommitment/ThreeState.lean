/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-!
# A three-state example

LS, §22.11, pp. 965–973. Endowments `{1 − y, ½, y}` with probabilities `{Π/2, 1 − Π, Π/2}` (here
`r` for `Π`). In the stationary allocation the household with the binding constraint consumes
`c`, the household that last had `y` consumes `ĉ` in state 2, and we write `u_c = u(c)`,
`u_{1c} = u(1 − c)`, `u_h = u(ĉ)`, `u_{1h} = u(1 − ĉ)`.

Proved: (22.11.4a,b) make `w̄⁺ = ŵ⁺` and `w̄⁻ = ŵ⁻` (`eq_22_11_4`); the closed forms (22.11.5a)
(`eq_22_11_5a`) and (22.11.5b) (`eq_22_11_5b`) with `κ = [1 − (1 − Π/2)β]⁻¹`; and the Pareto
frontier of §22.11.2: both pairs of formulas, at `c△ = ĉ` and at `c△ = c`, give the initial
assignment `{w⁺, P(w⁺)} = {w⁺, w⁻}` (`th_frontier_low`, `th_frontier_high`), the flat stretch where
the frontier is not differentiable.

Not formalised: the optimisation (22.11.6) and Figures 22.11.1–22.11.4 (computed for
`(β, γ, Π, y) = (.7, 1.1, .6, .7)`), the thresholds `Π ≈ .4` and `Π ≈ .94` (numerical).
-/

namespace LS.NoCommitment

/-- LS, (22.11.4a,b), p. 967: the right sides for `w̄⁺` and `ŵ⁺` coincide, and so do those for
`w̄⁻` and `ŵ⁻`; hence `w̄⁺ = ŵ⁺ ≡ w⁺` and `w̄⁻ = ŵ⁻ ≡ w⁻`. -/
theorem eq_22_11_4 {r β uc u1c uh u1h wbp whp wbm whm : ℝ}
    (h1 : wbp = r / 2 * (uc + β * wbp) + (1 - r) * (uh + β * whp) + r / 2 * (u1c + β * wbm))
    (h2 : whp = r / 2 * (uc + β * wbp) + (1 - r) * (uh + β * whp) + r / 2 * (u1c + β * wbm))
    (h3 : wbm = r / 2 * (uc + β * wbp) + (1 - r) * (u1h + β * whm) + r / 2 * (u1c + β * wbm))
    (h4 : whm = r / 2 * (uc + β * wbp) + (1 - r) * (u1h + β * whm) + r / 2 * (u1c + β * wbm)) :
    wbp = whp ∧ wbm = whm := by
  exact ⟨by rw [h1, ← h2], by rw [h3, ← h4]⟩

/-- LS, (22.11.5b), p. 967: `w⁻ = w⁺ − (1 − Π)/(1 − β(1 − Π)) [u(ĉ) − u(1 − ĉ)]`. -/
theorem eq_22_11_5b {r β uc u1c uh u1h wp wm : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm)) :
    wm = wp - (1 - r) / (1 - β * (1 - r)) * (uh - u1h) := by
  have hD : (wp - wm) * (1 - β * (1 - r)) = (1 - r) * (uh - u1h) := by
    linear_combination hp - hm
  have : wp - wm = (1 - r) / (1 - β * (1 - r)) * (uh - u1h) := by
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination hD
  linarith

/-- LS, (22.11.5a), p. 967: with `κ = [1 − (1 − Π/2)β]⁻¹`,
`w⁺ = {(Π/2)[1 + βκΠ/2][u(c) + u(1 − c)] + (1 − Π)[u(ĉ) + βκΠu(1 − ĉ)/2]} /
{[1 − β(1 − Π)](1 − β)κ}`. -/
theorem eq_22_11_5a {r β uc u1c uh u1h wp wm : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hβ1 : β ≠ 1) (hk : 1 - (1 - r / 2) * β ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm)) :
    wp = (r / 2 * (1 + β * (1 - (1 - r / 2) * β)⁻¹ * r / 2) * (uc + u1c) +
        (1 - r) * (uh + β * (1 - (1 - r / 2) * β)⁻¹ * r * u1h / 2)) /
      ((1 - β * (1 - r)) * (1 - β) * (1 - (1 - r / 2) * β)⁻¹) := by
  have hD : (wp - wm) * (1 - β * (1 - r)) = (1 - r) * (uh - u1h) := by
    linear_combination hp - hm
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have key : wp * ((1 - β) * (1 - β * (1 - r))) = (1 - β * (1 - r)) *
      (r / 2 * (uc + u1c) + (1 - r) * uh) - β * r / 2 * ((1 - r) * (uh - u1h)) := by
    linear_combination (1 - β * (1 - r)) * hp - β * r / 2 * hD
  set k := (1 - (1 - r / 2) * β)⁻¹ with hkdef
  have hk' : k * (1 - (1 - r / 2) * β) = 1 := inv_mul_cancel₀ hk
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero hden h1) (inv_ne_zero hk))]
  linear_combination k * key + (r / 2 * (uc + u1c) + (1 - r) * uh) * hk'

/-- LS, §22.11.2, p. 972, the range `c△ ∈ [½, ĉ]` evaluated at `c△ = ĉ`: the formulas give
`v = w⁺` and `P(v) = w⁻`. -/
theorem th_frontier_low {r β uc u1c uh u1h wp wm v Pv : ℝ} (hden : 1 - β * (1 - r) ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm))
    (hv : v = r / 2 * (u1c + β * wm) + (1 - r) * (uh + β * v) + r / 2 * (uc + β * wp))
    (hP : Pv = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * Pv) + r / 2 * (u1c + β * wm)) :
    v = wp ∧ Pv = wm := by
  have e1 : (v - wp) * (1 - β * (1 - r)) = 0 := by linear_combination hv - hp
  have e2 : (Pv - wm) * (1 - β * (1 - r)) = 0 := by linear_combination hP - hm
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hden),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hden)⟩

/-- LS, §22.11.2, p. 973, the range `c△ ∈ [c, y]` evaluated at `c△ = c`: the formulas again give
`v = w⁺` and `P(v) = w⁻`; so the initial assignment is `{w⁺, P(w⁺)} = {w⁺, w⁻}` for every
`c△ ∈ [ĉ, c]`. -/
theorem th_frontier_high {r β uc u1c uh u1h wp wm v Pv : ℝ} (hden : 1 - β * r / 2 ≠ 0)
    (hp : wp = r / 2 * (uc + β * wp) + (1 - r) * (uh + β * wp) + r / 2 * (u1c + β * wm))
    (hm : wm = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * wm))
    (hv : v = r / 2 * (u1c + β * wm) + (1 - r) * (uh + β * wp) + r / 2 * (uc + β * v))
    (hP : Pv = r / 2 * (uc + β * wp) + (1 - r) * (u1h + β * wm) + r / 2 * (u1c + β * Pv)) :
    v = wp ∧ Pv = wm := by
  have e1 : (v - wp) * (1 - β * r / 2) = 0 := by linear_combination hv - hp
  have e2 : (Pv - wm) * (1 - β * r / 2) = 0 := by linear_combination hP - hm
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hden),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right hden)⟩

end LS.NoCommitment
