/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises1
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Exercise 8.27: corners with Markov endowments

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.27, pp. 328–329.

Type 1 has linear utility `Σ βᵗ c¹_t π_t`, type 2 logarithmic utility `Σ βᵗ log(c²_t) π_t`;
consumption must be nonnegative.

* (a) The Pareto problem with weights `α, 1 − α` separates across histories into
  `max α c¹ + (1 − α) log c²` subject to `c¹ + c² ≤ Y`, `c¹ ≥ 0`. With `k = (1 − α)/α`:
  if `Y ≥ k` the solution is `c² = k`, `c¹ = Y − k` (`exercise_8_27_a_interior`); if `Y ≤ k`
  the constraint `c¹ ≥ 0` binds and type 2 consumes the whole aggregate endowment, `c² = Y`,
  `c¹ = 0` (`exercise_8_27_a_corner`). So the constraint binds exactly at histories with
  `y¹ + y² ≤ (1 − α)/α`.
* (c) Auxiliary assumption 1 (the constraints never bind): type 1's Euler equation gives the
  Arrow prices `Q(s'|s) = β P(s'|s)`; then type 2's Euler equation
  `Q(s'|s) = β P(s'|s) c²(s)/c²(s')` forces `c²(s') = c²(s)` on every transition of positive
  probability (`exercise_8_27_c_aux1`): type 2's consumption is constant, `c̄²`. Its holdings
  `a²(s) = c̄²/(1 − β) − v²(s)`, with `v² = y² + βPv²` the value of its endowment, satisfy the
  budget `c̄² + β Σ_{s'} P(s'|s) a²(s') = y²(s) + a²(s)` (`exercise_8_27_c_budget`).
* (c) Auxiliary assumption 2 (type 1's constraint always binds, `c¹ ≡ 0`): type 2 consumes the
  aggregate endowment, the Arrow prices are `Q(s'|s) = β P(s'|s) Y(s)/Y(s')`
  (`exercise_8_27_c_aux2_prices`), and type 1's budget `Σ q⁰ y¹ = Σ q⁰ c¹ = 0` with positive
  prices forces `y¹ = 0` at every node (`exercise_8_27_c_aux2`): the assumption is consistent only
  if type 1 owns nothing.
-/

namespace LS.CompleteMarkets

open Finset Real

/-- LS, Exercise 8.27(a), p. 328, interior case: with `k = (1 − α)/α ≤ Y`, the allocation
`c¹ = Y − k ≥ 0`, `c² = k` is feasible, and every feasible `(c¹, c²)` (`c² > 0`, `c¹ + c² ≤ Y`)
gives `α c¹ + (1 − α) log c² ≤ α(Y − k) + (1 − α) log k`. -/
theorem exercise_8_27_a_interior {α Y c1 c2 : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hY : (1 - α) / α ≤ Y) (hc2 : 0 < c2) (hfeas : c1 + c2 ≤ Y) :
    0 ≤ Y - (1 - α) / α ∧
      α * c1 + (1 - α) * log c2 ≤ α * (Y - (1 - α) / α) + (1 - α) * log ((1 - α) / α) := by
  refine ⟨by linarith, ?_⟩
  have hk : 0 < (1 - α) / α := div_pos (by linarith) hα0
  have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hk) (by linarith : (0 : ℝ) ≤ 1 - α)
  have k1 : (1 - α) * (c2 / ((1 - α) / α)) = α * c2 := by
    have : (1 - α) ≠ 0 := by linarith
    field_simp
  have k2 : α * ((1 - α) / α) = 1 - α := by field_simp
  nlinarith

/-- LS, Exercise 8.27(a), p. 328, corner: if `0 < Y ≤ (1 − α)/α`, then `c¹ = 0`, `c² = Y` is
optimal: every feasible `(c¹ ≥ 0, c² > 0)` gives `α c¹ + (1 − α) log c² ≤ (1 − α) log Y`. -/
theorem exercise_8_27_a_corner {α Y c1 c2 : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hY0 : 0 < Y)
    (hY : Y ≤ (1 - α) / α) (hc1 : 0 ≤ c1) (hc2 : 0 < c2) (hfeas : c1 + c2 ≤ Y) :
    α * c1 + (1 - α) * log c2 ≤ α * 0 + (1 - α) * log Y := by
  have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le hc2 hY0) (by linarith : (0 : ℝ) ≤ 1 - α)
  have hαY : α * Y ≤ 1 - α := by rwa [le_div_iff₀ hα0, mul_comm] at hY
  have k1 : (1 - α) * (c2 / Y) = (1 - α) / Y * c2 := by ring
  have k2 : α ≤ (1 - α) / Y := by rw [le_div_iff₀ hY0]; linarith
  have hc1' : c1 ≤ Y - c2 := by linarith
  have : α * c1 ≤ (1 - α) / Y * (Y - c2) :=
    calc α * c1 ≤ α * (Y - c2) := mul_le_mul_of_nonneg_left hc1' hα0.le
      _ ≤ (1 - α) / Y * (Y - c2) := mul_le_mul_of_nonneg_right k2 (by linarith)
  have k3 : (1 - α) / Y * Y = 1 - α := by field_simp
  nlinarith

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 1: if type 1 is interior (its Euler
equation gives `Q(s'|s) = β P(s'|s)`) and type 2's Euler equation
`Q(s'|s) = β P(s'|s) c²(s)/c²(s')` holds, then `c²(s') = c²(s)` whenever `P(s'|s) > 0`. -/
theorem exercise_8_27_c_aux1 {β P Q c c' : ℝ} (hβ : 0 < β) (hP : 0 < P) (hc' : 0 < c')
    (h1 : Q = β * P) (h2 : Q = β * P * c / c') : c' = c := by
  have : β * P * c / c' = β * P := h2.symm.trans h1
  have hbP : 0 < β * P := mul_pos hβ hP
  field_simp at this
  nlinarith [this]

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 1: with constant consumption `c̄²` and
Arrow prices `βP`, the holdings `a²(s) = c̄²/(1 − β) − v²(s)`, where `v² = y² + βPv²` is the
value of type 2's endowment, satisfy the period budget in every state. -/
theorem exercise_8_27_c_budget {S : Type*} [Fintype S] {β cbar : ℝ} (hβ1 : β < 1)
    {P : S → S → ℝ} (hP1 : ∀ s, ∑ s', P s s' = 1) {y v : S → ℝ}
    (hv : ∀ s, v s = y s + β * ∑ s', P s s' * v s') (s : S) :
    cbar + β * ∑ s', P s s' * (cbar / (1 - β) - v s') = y s + (cbar / (1 - β) - v s) := by
  have h : 1 - β ≠ 0 := by linarith
  have e : ∑ s', P s s' * (cbar / (1 - β) - v s') =
      cbar / (1 - β) - ∑ s', P s s' * v s' := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1, one_mul]
  rw [e, hv s]
  field_simp
  ring

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 2: if type 2 consumes the aggregate
endowment, its Euler equation gives the Arrow prices `Q(s'|s) = β P(s'|s) Y(s)/Y(s')`. -/
theorem exercise_8_27_c_aux2_prices {β P Ys Ys' : ℝ} (hY : 0 < Ys) (hY' : 0 < Ys') :
    β * P * (1 / Ys') / (1 / Ys) = β * P * Ys / Ys' := by
  field_simp

/-- LS, Exercise 8.27(c), p. 329, auxiliary assumption 2: if type 1 consumes nothing, its
budget says the value of its endowment `Σ q⁰ y¹` is zero; with positive prices and `y¹ ≥ 0` this
forces `y¹ = 0` at every node. -/
theorem exercise_8_27_c_aux2 {H : Type*} {q y1 : H → ℝ} (hq : ∀ x, 0 < q x) (hy : ∀ x, 0 ≤ y1 x)
    (hbud : HasSum (fun x ↦ q x * y1 x) 0) : ∀ x, y1 x = 0 := by
  have h := (hasSum_zero_iff_of_nonneg fun x ↦ mul_nonneg (hq x).le (hy x)).mp hbud
  intro x
  have := congrFun h x
  simp only [Pi.zero_apply, mul_eq_zero] at this
  rcases this with h' | h'
  · exact absurd h' (hq x).ne'
  · exact h'

end LS.CompleteMarkets
