/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# §9.1: the policy instruments

Pissarides, §9.1, pp. 205–207. The worker pays the linear wage tax (9.1),
`T(w) = tw − (1 − t)τ` (marginal rate `t`, tax subsidy `τ`), so the net wage is `(1 − t)(w + τ)`.
Unemployment benefits are the net replacement `b = ρ[w − T(w)]` (9.2), or, in the models with
a wage distribution, `b = ρ[p − T(p)] = ρ(1 − t)(p + τ)` (9.3), (9.22).

* `instruments_T`, `eq_9_1`: the tax schedule and the net wage `w − T(w) = (1 − t)(w + τ)`.
* `instruments_avgRate`: the average tax rate is `T(w)/w = t − (1 − t)τ/w`.
* `instruments_progressive`, `instruments_regressive`, `instruments_proportional`: for `t < 1` the
  average tax rate rises with `w > 0` iff `τ > 0`, falls iff `τ < 0`, and is the constant `t`
  when `τ = 0` (p. 206).
* `eq_9_2`, `eq_9_3`, `eq_9_21`, `eq_9_22`: the benefit definitions.

The firing tax is written `pF` throughout. The book prints `pT` once on p. 206; this is a misprint
for `pF` (`docs/corrections.md`).
-/

namespace Pissarides.Policy

/-- Pissarides, (9.1), p. 205: the net transfer from a worker earning `w` to the tax authorities,
`T(w) = tw − (1 − t)τ`. -/
def instruments_T (t τ w : ℝ) : ℝ := t * w - (1 - t) * τ

/-- Pissarides, (9.1), p. 205: "the net wage received by the worker is `(1 − t)(w + τ)`":
`w − T(w) = (1 − t)(w + τ)`. -/
theorem eq_9_1 (t τ w : ℝ) : w - instruments_T t τ w = (1 - t) * (w + τ) := by
  unfold instruments_T; ring

/-- Pissarides, p. 206: the average tax rate is `T(w)/w = t − (1 − t)τ/w` for `w ≠ 0`. -/
theorem instruments_avgRate {t τ w : ℝ} (hw : w ≠ 0) :
    instruments_T t τ w / w = t - (1 - t) * τ / w := by
  unfold instruments_T; field_simp

/-- Pissarides, p. 206: "If `τ > 0`, taxation is progressive, since the average tax rate rises
with the wage": for `t < 1`, `w ↦ T(w)/w` is strictly increasing on `w > 0` iff `τ > 0`. -/
theorem instruments_progressive {t τ : ℝ} (ht : t < 1) :
    StrictMonoOn (fun w => instruments_T t τ w / w) (Set.Ioi 0) ↔ 0 < τ := by
  have h1t : 0 < 1 - t := by linarith
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only [instruments_avgRate one_ne_zero, instruments_avgRate two_ne_zero] at h12
    nlinarith
  · intro hτ w₁ hw₁ w₂ hw₂ hlt
    simp only [Set.mem_Ioi] at hw₁ hw₂
    simp only [instruments_avgRate hw₁.ne', instruments_avgRate hw₂.ne']
    have hk : 0 < (1 - t) * τ := mul_pos h1t hτ
    have : (1 - t) * τ / w₂ < (1 - t) * τ / w₁ := div_lt_div_of_pos_left hk hw₁ hlt
    linarith

/-- Pissarides, p. 206: "if `τ < 0`, taxation is regressive": for `t < 1`, `w ↦ T(w)/w` is
strictly decreasing on `w > 0` iff `τ < 0`. -/
theorem instruments_regressive {t τ : ℝ} (ht : t < 1) :
    StrictAntiOn (fun w => instruments_T t τ w / w) (Set.Ioi 0) ↔ τ < 0 := by
  have h1t : 0 < 1 - t := by linarith
  constructor
  · intro h
    have h12 := h (show (1 : ℝ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos)
      (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
    simp only [instruments_avgRate one_ne_zero, instruments_avgRate two_ne_zero] at h12
    nlinarith
  · intro hτ w₁ hw₁ w₂ hw₂ hlt
    simp only [Set.mem_Ioi] at hw₁ hw₂
    simp only [instruments_avgRate hw₁.ne', instruments_avgRate hw₂.ne']
    have hk : 0 < (1 - t) * (-τ) := mul_pos h1t (by linarith)
    have : (1 - t) * (-τ) / w₂ < (1 - t) * (-τ) / w₁ := div_lt_div_of_pos_left hk hw₁ hlt
    have e : ∀ w, (1 - t) * (-τ) / w = -((1 - t) * τ / w) := fun w => by ring
    rw [e, e] at this
    linarith

/-- Pissarides, p. 206: "if `τ = 0`, it is proportional": the average tax rate is `t` at every
`w ≠ 0`. -/
theorem instruments_proportional {t w : ℝ} (hw : w ≠ 0) : instruments_T t 0 w / w = t := by
  unfold instruments_T; field_simp; ring

/-- Pissarides, (9.2), p. 206: the net unemployment benefit `b = ρ[w − T(w)] = ρ(1 − t)(w + τ)`. -/
theorem eq_9_2 {ρ t τ w b : ℝ} (h : b = ρ * (w - instruments_T t τ w)) :
    b = ρ * (1 - t) * (w + τ) := by
  rw [h, eq_9_1]; ring

/-- Pissarides, (9.3), p. 207: benefits defined on general productivity,
`b = ρ[p − T(p)] = ρ(1 − t)(p + τ)`. -/
theorem eq_9_3 {ρ t τ p b : ℝ} (h : b = ρ * (p - instruments_T t τ p)) :
    b = ρ * (1 - t) * (p + τ) :=
  eq_9_2 h

/-- Pissarides, (9.21), p. 214: with a wage distribution, `b = ρ(1 − t)[E(w(x) | x ≥ R) + τ]` is
(9.2) evaluated at the mean wage `E`. -/
theorem eq_9_21 {ρ t τ E b : ℝ} (h : b = ρ * (E - instruments_T t τ E)) :
    b = ρ * (1 - t) * (E + τ) :=
  eq_9_2 h

/-- Pissarides, (9.22), p. 214: "`b = ρ(1 − t)(p + τ)`" is (9.3); benefits are positive iff
`p + τ > 0` (for `0 < ρ`, `t < 1`). -/
theorem eq_9_22 {ρ t τ p : ℝ} (hρ : 0 < ρ) (ht : t < 1) :
    ρ * (p - instruments_T t τ p) = ρ * (1 - t) * (p + τ) ∧
      (0 < ρ * (1 - t) * (p + τ) ↔ 0 < p + τ) := by
  refine ⟨by rw [eq_9_1]; ring, ?_⟩
  have h : 0 < ρ * (1 - t) := mul_pos hρ (by linarith)
  constructor
  · intro hb; by_contra hc; nlinarith
  · intro hb; exact mul_pos h hb

end Pissarides.Policy
