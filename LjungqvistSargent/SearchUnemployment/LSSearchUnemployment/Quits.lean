/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.McCall

/-!
# Allowing quits (LS §6.3.3, p. 167)

With the McCall value function `v` and reservation wage `w̄`,
`w̄/(1 − β) = c + β∫v dF` (`eq_6_3_7`). An offer `w` in hand can be

* A1, accepted forever: `w/(1 − β)`;
* A2, accepted and quit after `t` periods:
  `(w − βᵗw)/(1 − β) + βᵗ(c + β∫v dF) = w/(1 − β) − βᵗ(w − w̄)/(1 − β)` (`quit_A2_eq`), the
  present value of `t` wages followed by search (`quit_A2_sum`);
* A3, rejected: `c + β∫v dF = w̄/(1 − β)`.

For `t ≥ 1` and `0 < β < 1`: `A1 < A2 < A3` if `w < w̄`, `A1 > A2 > A3` if `w > w̄`, and all are
equal at `w = w̄` (`quit_order`), so a worker who has accepted never quits.
-/

namespace LS.SearchUnemployment

open MeasureTheory
open SargentStachurski.AdditionalApplications (hstar wstar)

variable {φ : Measure ℝ} [IsProbabilityMeasure φ]

/-- **(6.3.7)** (LS, p. 167): `v(w̄) = w̄/(1 − β) = c + β∫v(w′) dF(w′)`. -/
theorem eq_6_3_7 (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    mcVal φ hi c hβ0 hβ1 (wstar φ hi c hβ0 hβ1) = wstar φ hi c hβ0 hβ1 / (1 - β) ∧
      wstar φ hi c hβ0 hβ1 / (1 - β) = c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ :=
  (eq_6_3_2 hi c hβ0 hβ1).1 _ le_rfl

/-- The value A2 of accepting `w` and quitting after `t` periods (LS, p. 167). -/
noncomputable def quitA2 (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) (w : ℝ) : ℝ :=
  (w - β ^ t * w) / (1 - β) + β ^ t * (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ)

/-- A2 (LS, p. 167): `A2 = w/(1 − β) − βᵗ(w − w̄)/(1 − β)`. -/
theorem quit_A2_eq (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ)
    (w : ℝ) : quitA2 φ hi c hβ0 hβ1 t w =
      w / (1 - β) - β ^ t * ((w - wstar φ hi c hβ0 hβ1) / (1 - β)) := by
  rw [quitA2, ← (eq_6_3_7 hi c hβ0 hβ1).2]
  ring

/-- A2 (LS, p. 167) is the present value `∑_{s<t} βˢw + βᵗ(c + β∫v dF)`. -/
theorem quit_A2_sum (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ)
    (w : ℝ) : quitA2 φ hi c hβ0 hβ1 t w =
      (∑ s ∈ Finset.range t, β ^ s * w) + β ^ t * (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ) := by
  have hp : (1 : ℝ) - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [quitA2, ← Finset.sum_mul, geom_sum_eq (by intro h; rw [h] at hβ1; exact lt_irrefl _ hβ1)]
  have hq : β - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; rw [h] at hβ1; exact lt_irrefl _ hβ1
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff hp hq]
  ring

/-- LS, p. 167: for `t ≥ 1`, `A1 ≺ A2 ≺ A3` if `w < w̄`, `A1 ≻ A2 ≻ A3` if `w > w̄`, and the three
coincide at `w = w̄`. -/
theorem quit_order (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℕ}
    (ht : 1 ≤ t) (w : ℝ) :
    let A1 := w / (1 - β)
    let A2 := quitA2 φ hi c hβ0.le hβ1 t w
    let A3 := c + β * ∫ x, mcVal φ hi c hβ0.le hβ1 x ∂φ
    (w < wstar φ hi c hβ0.le hβ1 → A1 < A2 ∧ A2 < A3) ∧
      (wstar φ hi c hβ0.le hβ1 < w → A2 < A1 ∧ A3 < A2) ∧
        (w = wstar φ hi c hβ0.le hβ1 → A1 = A2 ∧ A2 = A3) := by
  intro A1 A2 A3
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hbt0 : 0 < β ^ t := pow_pos hβ0 t
  have hbt1 : β ^ t < 1 := pow_lt_one₀ hβ0.le hβ1 (by omega)
  have e2 : A2 = w / (1 - β) - β ^ t * ((w - wstar φ hi c hβ0.le hβ1) / (1 - β)) :=
    quit_A2_eq hi c hβ0.le hβ1 t w
  have e3 : A3 = wstar φ hi c hβ0.le hβ1 / (1 - β) := (eq_6_3_7 hi c hβ0.le hβ1).2.symm
  set ws := wstar φ hi c hβ0.le hβ1
  have key : A2 - A3 = (1 - β ^ t) * ((w - ws) / (1 - β)) := by
    rw [e2, e3]
    field_simp
    ring
  have key1 : A1 - A2 = β ^ t * ((w - ws) / (1 - β)) := by
    rw [e2]
    ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hneg : (w - ws) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) hp
    constructor
    · nlinarith
    · nlinarith
  · have hpos : 0 < (w - ws) / (1 - β) := div_pos (by linarith) hp
    constructor
    · nlinarith
    · nlinarith
  · have h0 : (w - ws) / (1 - β) = 0 := by rw [h, sub_self, zero_div]
    rw [h0, mul_zero] at key key1
    constructor <;> linarith

end LS.SearchUnemployment
