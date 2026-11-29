/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Appendix C: incomplete markets (the Beker–Chattopadhyay example), node by node

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.1–C.2, pp. 295–300.

Two consumers trade one asset with payoff `μ_{t+1}(s^{t+1}) > 0` at price `p_t`; consumer `i`
has wealth `aⁱ_t = μ_t bⁱ_t + yⁱ_t` (8.C.3) and budget `cⁱ_t + p_t bⁱ_{t+1} ≤ aⁱ_t` (8.C.2).
Consumer 1 has CRRA utility with parameter `γ`, consumer 2 log utility and endowment only at
date 0. This module proves the one-node algebra; the almost-sure limit is in
`IncompleteMarketsLimit`.

* Footnote 21 (the guess-and-verify Bellman step): with the guess
  `v_{t+1}(a', s') = log a'/(1−β₂) + v̂_{t+1}(s')`, the right side of the Bellman equation (⋆) is
  uniquely maximised at `b = β₂a/p` (8.C.5b) (`ls_footnote21_argmax`,
  `ls_footnote21_unique`), consumption is then `c = (1−β₂)a` (8.C.5a) (`eq_8_C_5a`), and the
  maximised value is `log a/(1−β₂) + v̂_t` with `v̂_t` as printed (`ls_footnote21_value`).
* (8.C.6): substituting the rule into consumer 2's Euler equation (8.C.4), the expectation
  collapses and `p_t = β₂ μ_{t+1}(s̃) [c²_{t+1}(s̃)]⁻¹ / [c²_t]⁻¹` for every successor `s̃`
  (`eq_8_C_6`); the decision rules satisfy (8.C.4) at any beliefs (`ls_log_rule_euler`).
* (8.C.7)–(8.C.8): market clearing gives `c¹_t = Y_t − (1−β₂) μ_t b²_t` (`eq_8_C_8`).
* (8.C.9): `ξⁱ` has conditional mean one (`eq_8_C_9`), and `ξ² ≡ 1` (`ls_xi_const`).
* (8.C.11): with `μ_t = Y_t` i.i.d., `ξ¹(s̃) = Y(s̃)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}` (`eq_8_C_11`).
* (8.C.12)–(8.C.13): equating the two Euler equations,
  `[c¹_{t+1}]^γ / c²_{t+1} = (β₁/(β₂ ξ¹_{t+1})) [c¹_t]^γ / c²_t` (`eq_8_C_13_step`), and iterating,
  `[c¹_t]^γ / c²_t = (β₁/β₂)^t (Π_{j=1}^t ξ¹(s̃_j))⁻¹ [c¹₀]^γ / c²₀` (`eq_8_C_13`).
-/

namespace LS.CompleteMarkets

open Real Finset

variable {S : Type*} [Fintype S]

/-- LS, footnote 21, p. 297: the right side of the Bellman equation (⋆) for the logarithmic
consumer 2 at wealth `a` and price `p`, under the guess `v_{t+1}(a', s') = log a'/(1−β) + v̂'(s')`,
as a function of the asset purchase `b`; `q` are consumer 2's conditional beliefs, `μ'` the
asset payoffs next period. -/
noncomputable def ls_bellmanRHS (β a p : ℝ) (q μ' vhat' : S → ℝ) (b : ℝ) : ℝ :=
  log (a - p * b) + β * ∑ s, q s * (log (μ' s * b) / (1 - β) + vhat' s)

/-- LS, footnote 21, p. 298: the constant `v̂_t = log(1−β) + β Σ q (log(βμ'/p)/(1−β) + v̂')`. -/
noncomputable def ls_vhat (β p : ℝ) (q μ' vhat' : S → ℝ) : ℝ :=
  log (1 - β) + β * ∑ s, q s * (log (β * μ' s / p) / (1 - β) + vhat' s)

/-- The Bellman right side is `log(a − pb) + (β/(1−β)) log b + const`. -/
theorem ls_bellmanRHS_eq {β a p : ℝ} {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1)
    (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b) :
    ls_bellmanRHS β a p q μ' vhat' b = log (a - p * b) + β / (1 - β) * log b +
      β * ∑ s, q s * (log (μ' s) / (1 - β) + vhat' s) := by
  rw [ls_bellmanRHS, add_assoc]
  congr 1
  have : ∑ s, q s * (log (μ' s * b) / (1 - β) + vhat' s) =
      log b / (1 - β) + ∑ s, q s * (log (μ' s) / (1 - β) + vhat' s) := by
    rw [show log b / (1 - β) = ∑ s, q s * (log b / (1 - β)) by rw [← sum_mul, hq1, one_mul],
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [log_mul (hμ' s).ne' hb.ne']; ring
  rw [this]; ring

/-- The two-term inequality behind footnote 21: on `0 < b < a/p`,
`log(a − pb) + (β/(1−β)) log b ≤ log((1−β)a) + (β/(1−β)) log(βa/p)`, strictly unless
`b = βa/p`. -/
theorem ls_log_saving_ineq {β a p b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    (hb : 0 < b) (hb' : p * b < a) (hne : b ≠ β * a / p) :
    log (a - p * b) + β / (1 - β) * log b <
      log ((1 - β) * a) + β / (1 - β) * log (β * a / p) := by
  have h1β : 0 < 1 - β := by linarith
  have hx : 0 < (a - p * b) / ((1 - β) * a) := div_pos (by linarith) (mul_pos h1β ha)
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  have hy : 0 < b / (β * a / p) := div_pos hb hbs
  have hy1 : b / (β * a / p) ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hbs.ne').mp h)
  have e1 := log_le_sub_one_of_pos hx
  have e2 := log_lt_sub_one_of_pos hy hy1
  rw [log_div (by linarith) (mul_pos h1β ha).ne'] at e1
  rw [log_div hb.ne' hbs.ne'] at e2
  have hk : 0 < β / (1 - β) := div_pos hβ0 h1β
  have e2' := mul_lt_mul_of_pos_left e2 hk
  have key : (a - p * b) / ((1 - β) * a) - 1 + β / (1 - β) * (b / (β * a / p) - 1) = 0 := by
    field_simp
    ring
  nlinarith

/-- LS, (8.C.5b) and footnote 21, p. 297–298: `b = β a/p` maximises the Bellman right side over
feasible purchases `0 < b < a/p`. -/
theorem ls_footnote21_argmax {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b)
    (hb' : p * b < a) :
    ls_bellmanRHS β a p q μ' vhat' b ≤ ls_bellmanRHS β a p q μ' vhat' (β * a / p) := by
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [ls_bellmanRHS_eq hq1 hμ' hb, ls_bellmanRHS_eq hq1 hμ' hbs]
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [e]
  by_cases h : b = β * a / p
  · rw [h, e]
  · linarith [ls_log_saving_ineq hβ0 hβ1 ha hp hb hb' h]

/-- LS, footnote 21, p. 298: the maximiser `b = βa/p` of the Bellman right side is unique. -/
theorem ls_footnote21_unique {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) {b : ℝ} (hb : 0 < b)
    (hb' : p * b < a)
    (hmax : ls_bellmanRHS β a p q μ' vhat' (β * a / p) ≤ ls_bellmanRHS β a p q μ' vhat' b) :
    b = β * a / p := by
  by_contra h
  have hbs : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [ls_bellmanRHS_eq hq1 hμ' hb, ls_bellmanRHS_eq hq1 hμ' hbs] at hmax
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [e] at hmax
  linarith [ls_log_saving_ineq hβ0 hβ1 ha hp hb hb' h]

/-- LS, footnote 21, p. 298: at the maximiser the Bellman right side equals
`log a/(1−β) + v̂_t`, which verifies the guessed form of the value function. -/
theorem ls_footnote21_value {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' vhat' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) :
    ls_bellmanRHS β a p q μ' vhat' (β * a / p) = log a / (1 - β) + ls_vhat β p q μ' vhat' := by
  have h1β : 0 < 1 - β := by linarith
  have e : a - p * (β * a / p) = (1 - β) * a := by field_simp
  rw [ls_bellmanRHS, ls_vhat, e, log_mul h1β.ne' ha.ne']
  have : ∑ s, q s * (log (μ' s * (β * a / p)) / (1 - β) + vhat' s) =
      log a / (1 - β) + ∑ s, q s * (log (β * μ' s / p) / (1 - β) + vhat' s) := by
    rw [show log a / (1 - β) = ∑ s, q s * (log a / (1 - β)) by rw [← sum_mul, hq1, one_mul],
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    have hm := hμ' s
    rw [show μ' s * (β * a / p) = (β * μ' s / p) * a by ring,
      log_mul (div_pos (mul_pos hβ0 hm) hp).ne' ha.ne']
    ring
  rw [this]
  have h2 : 1 + β / (1 - β) = 1 / (1 - β) := by
    rw [eq_div_iff h1β.ne', add_mul, div_mul_cancel₀ _ h1β.ne']; ring
  linear_combination (log a) * h2

/-- LS, (8.C.5a), p. 297: with `b = βa/p`, the budget constraint (8.C.2) gives `c = (1−β)a`. -/
theorem eq_8_C_5a {β a p : ℝ} (hp : 0 < p) : a - p * (β * a / p) = (1 - β) * a := by
  field_simp

/-- LS, (8.C.6), p. 298 (first equality): if next period's consumption follows the rule (8.C.5a)
with the wealth (8.C.3), `c'(s') = (1−β) μ'(s') b`, then the expectation in consumer 2's Euler
equation (8.C.4) collapses: `β Σ_{s'} q(s') μ'(s') [c'(s')]⁻¹ / c⁻¹ = β [(1−β) b]⁻¹ / c⁻¹`. -/
theorem eq_8_C_6_sum {β b c : ℝ} (hβ1 : β < 1) (hb : 0 < b) {q μ' c' : S → ℝ}
    (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s) (hc' : ∀ s, c' s = (1 - β) * μ' s * b) :
    β * (∑ s, q s * μ' s * (c' s)⁻¹) / c⁻¹ = β * ((1 - β) * b)⁻¹ / c⁻¹ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hconst : ∀ s, μ' s * (c' s)⁻¹ = ((1 - β) * b)⁻¹ := fun s ↦ by
    rw [hc' s]; have := (hμ' s).ne'; have := hb.ne'; field_simp
  congr 2
  rw [show ((1 - β) * b)⁻¹ = ∑ s, q s * ((1 - β) * b)⁻¹ by rw [← sum_mul, hq1, one_mul]]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_assoc, hconst s]

omit [Fintype S] in
/-- LS, (8.C.6), p. 298 (second equality): under the same rule, `μ'(s')[c'(s')]⁻¹` is the same
for every successor, so `β [(1−β) b]⁻¹ / c⁻¹ = β μ'(s̃) [c'(s̃)]⁻¹ / c⁻¹` for any `s̃`: the product
of two `s^{t+1}`-measurable variables is `sᵗ`-measurable. -/
theorem eq_8_C_6 {β b c : ℝ} (hβ1 : β < 1) (hb : 0 < b) {μ' c' : S → ℝ}
    (hμ' : ∀ s, 0 < μ' s) (hc' : ∀ s, c' s = (1 - β) * μ' s * b) (st : S) :
    β * ((1 - β) * b)⁻¹ / c⁻¹ = β * (μ' st * (c' st)⁻¹) / c⁻¹ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [hc' st]; have := (hμ' st).ne'; have := hb.ne'
  field_simp

/-- LS, (8.C.5)–(8.C.6), p. 298: the decision rules `c = (1−β)a`, `b = βa/p` satisfy consumer 2's
Euler equation (8.C.4), `p = β Σ q μ' [c']⁻¹ / c⁻¹`, whatever consumer 2's beliefs `q`. -/
theorem ls_log_rule_euler {β a p : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (hp : 0 < p)
    {q μ' c' : S → ℝ} (hq1 : ∑ s, q s = 1) (hμ' : ∀ s, 0 < μ' s)
    (hc' : ∀ s, c' s = (1 - β) * μ' s * (β * a / p)) :
    p = β * (∑ s, q s * μ' s * (c' s)⁻¹) / ((1 - β) * a)⁻¹ := by
  have hb : 0 < β * a / p := div_pos (mul_pos hβ0 ha) hp
  rw [eq_8_C_6_sum hβ1 hb hq1 hμ' hc']
  have h1β : (1 - β) ≠ 0 := by linarith
  field_simp

/-- LS, (8.C.7a) and (8.C.8), p. 298: for `t > 0` consumer 2 has no endowment, so with the rule
(8.C.5a) and the wealth (8.C.3), market clearing `c¹_t = Y_t − c²_t` reads
`c¹_t = Y_t − (1−β₂) μ_t b²_t`; and (8.C.7b) `b¹ = −b²` clears the asset market. -/
theorem eq_8_C_8 {β₂ Y μ b2 c1 c2 a2 : ℝ} (hc2 : c2 = (1 - β₂) * a2) (ha2 : a2 = μ * b2 + 0)
    (hclear : c1 = Y - c2) : c1 = Y - (1 - β₂) * μ * b2 := by
  rw [hclear, hc2, ha2]; ring

/-- LS, (8.C.9), p. 299: the random variable
`ξ(s̃) = w(s̃) / Σ_s q(s) w(s)`, with `w = μ_t [cⁱ_t]^{−γ}` and conditional beliefs `q`. -/
noncomputable def ls_xi (q w : S → ℝ) (st : S) : ℝ := w st / ∑ s, q s * w s

/-- LS, (8.C.9), p. 299: `ξ` has conditional mean one, `Σ_s q(s) ξ(s) = 1`. -/
theorem eq_8_C_9 {q w : S → ℝ} (hq : ∀ s, 0 ≤ q s) (hw : ∀ s, 0 < w s)
    (hpos : ∃ s, 0 < q s) : ∑ s, q s * ls_xi q w s = 1 := by
  obtain ⟨s₀, hs₀⟩ := hpos
  have hA : 0 < ∑ s, q s * w s :=
    (mul_pos hs₀ (hw s₀)).trans_le
      (single_le_sum (fun s _ ↦ mul_nonneg (hq s) (hw s).le) (mem_univ s₀))
  simp only [ls_xi, mul_div_assoc', ← sum_div]
  exact div_self hA.ne'

/-- LS, p. 299: for consumer 2, (8.C.6) makes `w = μ_t [c²_t]⁻¹` constant across `s̃`, hence
`ξ² ≡ 1` (given beliefs summing to one). -/
theorem ls_xi_const {q w : S → ℝ} (hq1 : ∑ s, q s = 1) {k : ℝ} (hk : 0 < k)
    (hw : ∀ s, w s = k) (st : S) : ls_xi q w st = 1 := by
  simp only [ls_xi, hw, ← sum_mul, hq1, one_mul]
  exact div_self hk.ne'

/-- LS, (8.C.10)–(8.C.11), p. 299: with asset payoff equal to the i.i.d. aggregate endowment,
`μ_t = Y_t = Y(s_t)`, and consumer 1's consumption `c¹ = Y − (1−β₂) Y b²` from (8.C.8) (where
`b² = b²_t(s^{t−1})` does not depend on `s̃` and `1 − (1−β₂) b² > 0`), the factor
`[1 − (1−β₂)b²]^{−γ}` cancels: `ξ¹(s̃) = Y(s̃)^{1−γ} / Σ_s π¹(s) Y(s)^{1−γ}`. -/
theorem eq_8_C_11 {q Y : S → ℝ} (hY : ∀ s, 0 < Y s) {β₂ b2 γ : ℝ}
    (hc1 : 0 < 1 - (1 - β₂) * b2) (st : S) :
    ls_xi q (fun s ↦ Y s * (Y s - (1 - β₂) * Y s * b2) ^ (-γ)) st =
      Y st ^ (1 - γ) / ∑ s, q s * Y s ^ (1 - γ) := by
  set k := 1 - (1 - β₂) * b2
  have e : ∀ s, Y s * (Y s - (1 - β₂) * Y s * b2) ^ (-γ) = Y s ^ (1 - γ) * k ^ (-γ) := by
    intro s
    rw [show Y s - (1 - β₂) * Y s * b2 = Y s * k by ring, mul_rpow (hY s).le hc1.le,
      sub_eq_add_neg, rpow_add (hY s), rpow_one]
    ring
  have hk : 0 < k ^ (-γ) := rpow_pos_of_pos hc1 _
  simp only [ls_xi, e, ← mul_assoc, ← sum_mul]
  exact mul_div_mul_right _ _ hk.ne'

/-- LS, (8.C.11), p. 299: with logarithmic utility for consumer 1 too (`γ = 1`), `ξ¹ ≡ 1`
(used in §8.C.3). -/
theorem ls_xi_log {q Y : S → ℝ} (hq1 : ∑ s, q s = 1) (st : S) :
    Y st ^ (1 - (1 : ℝ)) / ∑ s, q s * Y s ^ (1 - (1 : ℝ)) = 1 := by
  simp [hq1]

/-- LS, (8.C.12)–(8.C.13), p. 299–300 (one step): equating consumer 1's Euler equation
`p = β₁ Σ π¹ Y' [c¹']^{−γ} / [c¹]^{−γ}` with consumer 2's (8.C.6)
`p = β₂ Y'(s̃) [c²'(s̃)]⁻¹ / [c²]⁻¹`, and writing
`ξ¹(s̃) = Y'(s̃)[c¹'(s̃)]^{−γ} / Σ π¹ Y'[c¹']^{−γ}`,
gives `[c¹'(s̃)]^γ / c²'(s̃) = (β₁/(β₂ ξ¹(s̃))) [c¹]^γ / c²`. -/
theorem eq_8_C_13_step {β₁ β₂ γ c1 c2 p : ℝ} (hβ₂ : 0 < β₂) (hc1 : 0 < c1) (hc2 : 0 < c2)
    {q Y c1' c2' : S → ℝ} (hq : ∀ s, 0 ≤ q s) (hpos : ∃ s, 0 < q s) (hY : ∀ s, 0 < Y s)
    (hc1' : ∀ s, 0 < c1' s) (hc2' : ∀ s, 0 < c2' s) (st : S)
    (heu1 : p = β₁ * (∑ s, q s * Y s * c1' s ^ (-γ)) / c1 ^ (-γ))
    (heu2 : p = β₂ * (Y st * (c2' st)⁻¹) / c2⁻¹) :
    c1' st ^ γ / c2' st =
      β₁ / (β₂ * ls_xi q (fun s ↦ Y s * c1' s ^ (-γ)) st) * (c1 ^ γ / c2) := by
  obtain ⟨s₀, hs₀⟩ := hpos
  have hA : 0 < ∑ s, q s * (Y s * c1' s ^ (-γ)) :=
    (mul_pos hs₀ (mul_pos (hY s₀) (rpow_pos_of_pos (hc1' s₀) _))).trans_le
      (single_le_sum (fun s _ ↦ mul_nonneg (hq s)
        (mul_pos (hY s) (rpow_pos_of_pos (hc1' s) _)).le) (mem_univ s₀))
  have hsum : ∑ s, q s * Y s * c1' s ^ (-γ) = ∑ s, q s * (Y s * c1' s ^ (-γ)) :=
    sum_congr rfl fun s _ ↦ by ring
  rw [hsum] at heu1
  have hx1 : 0 < c1' st ^ γ := rpow_pos_of_pos (hc1' st) _
  have hx0 : 0 < c1 ^ γ := rpow_pos_of_pos hc1 _
  have hYs := hY st
  have hc2s := hc2' st
  rw [rpow_neg hc1.le] at heu1
  simp only [ls_xi, rpow_neg (hc1' _).le] at heu1 ⊢
  set A := ∑ s, q s * (Y s * (c1' s ^ γ)⁻¹)
  have heq : β₁ * A / (c1 ^ γ)⁻¹ = β₂ * (Y st * (c2' st)⁻¹) / c2⁻¹ := heu1.symm.trans heu2
  field_simp at heq ⊢
  linarith

/-- LS, (8.C.13), p. 300 (iterating): if `r_t = [c¹_t]^γ / c²_t` obeys
`r_{t+1} = (β₁/(β₂ ξ_{t+1})) r_t`, then `r_t = (β₁/β₂)^t / Π_{j=1}^t ξ_j · r₀`. -/
theorem eq_8_C_13 {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) {ξ r : ℕ → ℝ} (hξ : ∀ j, 0 < ξ j)
    (hrec : ∀ t, r (t + 1) = β₁ / (β₂ * ξ (t + 1)) * r t) (t : ℕ) :
    r t = (β₁ / β₂) ^ t / (∏ j ∈ range t, ξ (j + 1)) * r 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih, prod_range_succ, pow_succ]
    have := hξ (n + 1)
    have : 0 < ∏ j ∈ range n, ξ (j + 1) := prod_pos fun j _ ↦ hξ (j + 1)
    field_simp

end LS.CompleteMarkets
