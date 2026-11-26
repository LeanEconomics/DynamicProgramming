/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises1
import LSCompleteMarkets.TermStructure
import Mathlib.Data.Fin.VecNotation

/-!
# Exercises 8.7, 8.13 and 8.17: Markov economies with logarithmic and general utility

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.7, 8.13, 8.17, pp. 309–311, 315–316, 319–320.

* The node-wise logarithmic Pareto problem: maximising `Σᵢ aᵢ log cᵢ` subject to `Σᵢ cᵢ ≤ Y`
  gives `cᵢ = aᵢ Y/Σⱼ aⱼ` (`ls_log_pareto_node`); with `aᵢ = λᵢ πⁱ_t(sᵗ) βᵗ` this is the Pareto
  problem history by history.

Exercise 8.7 (`y¹ = s ∈ {0, 1}`, `y² = 1`, log utility):
* (b) `c¹ = θY`, `c² = (1 − θ)Y` (`exercise_8_7_b`);
* (d), (f) the prices `q⁰_t = βᵗ π_t Y(s₀)/Y(s_t)` satisfy both consumers' first-order conditions
  for every `θ` (`exercise_8_7_d`): they can be computed before the allocation; `θ` is then
  consumer 1's share of the value of the aggregate endowment (`exercise_8_7_theta`);
* (h) the Arrow prices `Q(s'|s) = β π(s'|s) Y(s)/Y(s')`, four numbers, for `β = .95`,
  `P = [.8 .2; .3 .7]`: `.76, .095, .57, .665` (`exercise_8_7_h`);
* (i) one-period risk-free prices `.855` (`s = 0`) and `1.235` (`s = 1`) (`exercise_8_7_i`);
* (j) two-period risk-free prices `.767125` and `1.308625` (`exercise_8_7_j`);
* (k) five-period claims `Q⁵(s''|s) = β⁵ (Y(s)/Y(s'')) P⁵(s''|s)` (`exercise_8_7_k`).

Exercise 8.13 = Exercise 8.17 Part I (states `{0, 1, 2}`, `s₀ = 1`, `P = [1 0 0; .5 0 .5; 0 0 1]`,
`y¹ = s/2`, `y² = 1 − s/2`): the aggregate endowment is `1` at every state, so consumption is
constant, Arrow prices are `Q = βP` (Euler equation for any utility), the natural debt limits are
`Ā¹ = (0, 1/2, 1)/(1 − β)` (`exercise_8_13_debt_limits`), and the equilibrium is `c¹ = c² = 1/2`
with holdings `a¹ = (1/2, 0, −1/2)/(1 − β)`, `a² = −a¹`, which satisfy every budget and lie
within the debt limits (`exercise_8_13_b`). Along the two possible histories `1, 0, 0, …` and
`1, 2, 2, …` consumption is `1/2` and wealth `a¹_t` is `0` at `t = 0` and `±1/(2(1 − β))` after
(`exercise_8_13_c`).

Exercise 8.17 Part II (consumer 2 believes `P̂(·|1) = (.4, 0, .6)`): (e) consumer 2's history
probabilities (`exercise_8_17_e`); (f) the Pareto allocation `c¹ = λ₁π¹/(λ₁π¹ + λ₂π²)`
(`ls_log_pareto_node`); (g)–(h) the time-0 equilibrium: with `w₁ = (5 + β)/(10 + β)`, `w₂ = 1 − w₁`,
`q_t = βᵗ (w₁π¹_t + w₂π²_t)`, both first-order conditions hold and consumer 1's budget holds
(`exercise_8_17_h`); (i) with sequential trading the Arrow prices at `t = 0` are
`β(.5w₁ + .4w₂)` and `β(.5w₁ + .6w₂)`, consumer 1's holdings at `t = 1` are `c¹(s)/(1 − β)` and
`(c¹(s) − 1)/(1 − β)`, and the date-0 sequential budget holds (`exercise_8_17_i`).
-/

namespace LS.CompleteMarkets

open Finset Real Matrix

/-- The node-wise logarithmic Pareto problem: with weights `aᵢ ≥ 0`, `A = Σ aᵢ > 0`, `Y > 0`,
every `c ≥ 0` (positive where `aᵢ > 0`) with `Σ cᵢ ≤ Y` gives
`Σ aᵢ log cᵢ ≤ Σ aᵢ log(aᵢ Y/A)`. -/
theorem ls_log_pareto_node {ι : Type*} [Fintype ι] {a c : ι → ℝ} {Y : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hA : 0 < ∑ i, a i) (hY : 0 < Y) (hc : ∀ i, 0 ≤ c i)
    (hcpos : ∀ i, 0 < a i → 0 < c i) (hfeas : ∑ i, c i ≤ Y) :
    ∑ i, a i * log (c i) ≤ ∑ i, a i * log (a i * Y / ∑ j, a j) := by
  set A := ∑ j, a j
  have hpt : ∀ i, a i * log (c i) ≤ a i * log (a i * Y / A) + (A / Y * c i - a i) := by
    intro i
    rcases (ha i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero, zero_add]
      exact mul_nonneg (div_nonneg hA.le hY.le) (hc i)
    · have hs : 0 < a i * Y / A := by positivity
      have e := mul_le_mul_of_nonneg_left (ls_ex1_log_le (hcpos i hpos) hs) hpos.le
      have : a i * (c i / (a i * Y / A)) = A / Y * c i := by field_simp
      nlinarith
  have hs := sum_le_sum fun i (_ : i ∈ univ) ↦ hpt i
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hs
  have : A / Y * ∑ i, c i ≤ A := by
    calc A / Y * ∑ i, c i ≤ A / Y * Y := mul_le_mul_of_nonneg_left hfeas (by positivity)
      _ = A := by field_simp
  linarith

/-- LS, Exercise 8.7(b), p. 310: with logarithmic utility and Pareto weight `θ`, the Pareto
allocation at every history is `c¹ = θY`, `c² = (1 − θ)Y` (the common probability `π_t` and
discount `βᵗ` scale both weights). -/
theorem exercise_8_7_b {θ Y wt : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hY : 0 < Y) (hw : 0 < wt)
    {c : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hfeas : c 0 + c 1 ≤ Y) :
    wt * θ * log (c 0) + wt * (1 - θ) * log (c 1) ≤
      wt * θ * log (θ * Y) + wt * (1 - θ) * log ((1 - θ) * Y) := by
  have h := ls_log_pareto_node (a := ![wt * θ, wt * (1 - θ)]) (c := c) (Y := Y)
    (fun i ↦ by fin_cases i <;> simp <;> nlinarith) (by simp; nlinarith) hY
    (fun i ↦ (hc i).le) (fun i _ ↦ hc i) (by simpa [Fin.sum_univ_two] using hfeas)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : wt * θ + wt * (1 - θ) = wt := by ring
  rw [e] at h
  have e1 : wt * θ * Y / wt = θ * Y := by field_simp
  have e2 : wt * (1 - θ) * Y / wt = (1 - θ) * Y := by field_simp
  rwa [e1, e2] at h

/-- LS, Exercise 8.7(d), (f), p. 310: the price system `q⁰_t = βᵗ π_t Y(s₀)/Y(s_t)` satisfies the
first-order condition `βᵗ π_t u'(cⁱ_t) = μᵢ q⁰_t` of both consumers, `u'(c) = 1/c`, with
`c¹ = θY`, `c² = (1 − θ)Y` and `μᵢ = u'(cⁱ₀)`, for every `θ ∈ (0, 1)`: the prices are computed
from the aggregate endowment alone, before the allocation. -/
theorem exercise_8_7_d {θ bt pr Y0 Yt : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hY0 : 0 < Y0)
    (hYt : 0 < Yt) :
    bt * pr * (θ * Yt)⁻¹ = (θ * Y0)⁻¹ * (bt * pr * Y0 / Yt) ∧
      bt * pr * ((1 - θ) * Yt)⁻¹ = ((1 - θ) * Y0)⁻¹ * (bt * pr * Y0 / Yt) := by
  have : 0 < 1 - θ := by linarith
  constructor <;> field_simp

/-- LS, Exercise 8.7(d)–(e), p. 310: consumer 1's budget `Σ q c¹ = Σ q y¹` with `c¹ = θY`
determines `θ` as consumer 1's share of the value of the aggregate endowment. -/
theorem exercise_8_7_theta {θ VY V1 : ℝ} (hVY : 0 < VY) : θ * VY = V1 ↔ θ = V1 / VY := by
  constructor
  · intro h; rw [← h]; field_simp
  · intro h; rw [h]; field_simp

/-- The Arrow prices of Exercise 8.7(h), `Q(s'|s) = β P(s'|s) Y(s)/Y(s')` with `Y = (1, 2)`,
`β = .95`, `P = [.8 .2; .3 .7]`. -/
noncomputable def ls_ex87Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s s' ↦ 95 / 100 * (!![8 / 10, 2 / 10; 3 / 10, 7 / 10] : Matrix (Fin 2) (Fin 2) ℝ)
    s s' * ![1, 2] s / ![1, 2] s'

/-- LS, Exercise 8.7(h), p. 310: the four one-period Arrow prices. -/
theorem exercise_8_7_h :
    ls_ex87Q 0 0 = 76 / 100 ∧ ls_ex87Q 0 1 = 95 / 1000 ∧ ls_ex87Q 1 0 = 57 / 100 ∧
      ls_ex87Q 1 1 = 665 / 1000 := by
  simp only [ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(i), p. 310: the one-period risk-free claim costs `Σ_{s'} Q(s'|s)`:
`.855` when `s_t = 0` and `1.235` when `s_t = 1`. -/
theorem exercise_8_7_i :
    ls_riskfreePrice ls_ex87Q 1 0 = 855 / 1000 ∧ ls_riskfreePrice ls_ex87Q 1 1 = 1235 / 1000 := by
  simp only [ls_riskfreePrice, pow_one, Fin.sum_univ_two, ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(j), p. 311: the two-period risk-free claim costs `Σ_{s''} Q²(s''|s)`:
`.767125` when `s_t = 0` and `1.308625` when `s_t = 1`. -/
theorem exercise_8_7_j :
    ls_riskfreePrice ls_ex87Q 2 0 = 767125 / 1000000 ∧
      ls_riskfreePrice ls_ex87Q 2 1 = 1308625 / 1000000 := by
  simp only [ls_riskfreePrice, sq, mul_apply, Fin.sum_univ_two, ls_ex87Q, of_apply]
  norm_num

/-- LS, Exercise 8.7(k), p. 311: the price at `s_t = s` of a claim to one unit at `t + 5`
contingent on `s_{t+5} = s''` is `Q⁵(s''|s) = β⁵ (Y(s)/Y(s'')) P⁵(s''|s)` ((8.10.2) with
`u'(c) = 1/(θY)`). -/
theorem exercise_8_7_k {β : ℝ} {Y : Fin 2 → ℝ} (hY : ∀ s, Y s ≠ 0) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (s s'' : Fin 2) :
    ((Matrix.of fun s s' ↦ β * (Y s')⁻¹ / (Y s)⁻¹ * P s s') ^ 5) s s'' =
      β ^ 5 * (Y s'')⁻¹ / (Y s)⁻¹ * (P ^ 5) s s'' :=
  eq_8_10_2 (fun s ↦ inv_ne_zero (hY s)) P 5 s s''

/-- The transition matrix of Exercises 8.13 and 8.17 on the states `{0, 1, 2}`. -/
noncomputable def ls_ex813P : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

/-- Consumer 1's endowment `y¹ = s/2` in Exercises 8.13 and 8.17. -/
noncomputable def ls_ex813y1 : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- LS, Exercise 8.13, p. 315: the aggregate endowment `s/2 + (1 − s/2)` equals `1` in every
state, and `ls_ex813P` is a stochastic matrix. -/
theorem exercise_8_13_aggregate :
    (∀ s, ls_ex813y1 s + (1 - ls_ex813y1 s) = 1) ∧ ∀ s, ∑ s', ls_ex813P s s' = 1 := by
  refine ⟨fun s ↦ by ring, fun s ↦ ?_⟩
  fin_cases s <;> norm_num [ls_ex813P, Fin.sum_univ_three]

/-- LS, Exercise 8.13(a)–(b), p. 316: with constant consumption, the Euler equation
`Q(s'|s) = β P(s'|s) u'(c̄)/u'(c̄) = β P(s'|s)` holds for any utility with `u'(c̄) ≠ 0`. -/
theorem exercise_8_13_euler {β du : ℝ} (hdu : du ≠ 0) (s s' : Fin 3) :
    β * ls_ex813P s s' * du / du = β * ls_ex813P s s' := by field_simp

/-- LS, Exercise 8.13(a), p. 316: the natural debt limits of consumer 1,
`Ā¹ = (0, 1/2, 1)/(1 − β)`, solve `Ā¹(s) = y¹(s) + Σ_{s'} Q(s'|s) Ā¹(s')` with `Q = βP`, and those
of consumer 2 are `1/(1 − β) − Ā¹`. -/
theorem exercise_8_13_debt_limits {β : ℝ} (hβ1 : β < 1) (s : Fin 3) :
    let A1 : Fin 3 → ℝ := ![0, 1 / 2 / (1 - β), 1 / (1 - β)]
    A1 s = ls_ex813y1 s + ∑ s', β * ls_ex813P s s' * A1 s' ∧
      1 / (1 - β) - A1 s =
        (1 - ls_ex813y1 s) + ∑ s', β * ls_ex813P s s' * (1 / (1 - β) - A1 s') := by
  intro A1
  have h : 1 - β ≠ 0 := by linarith
  constructor <;> fin_cases s <;>
    simp [A1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring

/-- LS, Exercise 8.13(b), p. 316: the equilibrium with Arrow securities. Consumption is
`c¹ = c² = 1/2` in every state, Arrow prices are `βP`, consumer 1 holds
`a¹ = (1/2, 0, −1/2)/(1 − β)` and consumer 2 holds `a² = −a¹`; each consumer's budget
`c + Σ_{s'} Q(s'|s) a(s') = y(s) + a(s)` holds in every state, the Arrow markets clear, initial
wealth is zero (`s₀ = 1`), and holdings respect the natural debt limits `a ≥ −Ā`. -/
theorem exercise_8_13_b {β : ℝ} (hβ1 : β < 1) (s : Fin 3) :
    let a1 : Fin 3 → ℝ := ![1 / 2 / (1 - β), 0, -(1 / 2 / (1 - β))]
    let A1 : Fin 3 → ℝ := ![0, 1 / 2 / (1 - β), 1 / (1 - β)]
    1 / 2 + ∑ s', β * ls_ex813P s s' * a1 s' = ls_ex813y1 s + a1 s ∧
      1 / 2 + ∑ s', β * ls_ex813P s s' * (-a1 s') = (1 - ls_ex813y1 s) + -a1 s ∧
      a1 s + -a1 s = 0 ∧ a1 1 = 0 ∧ -A1 s ≤ a1 s ∧ -(1 / (1 - β) - A1 s) ≤ -a1 s := by
  intro a1 A1
  have h : 0 < 1 - β := by linarith
  have h' : 1 - β ≠ 0 := h.ne'
  have hp : 0 < (2 : ℝ)⁻¹ / (1 - β) := by positivity
  have hp1 : 1 / 2 / (1 - β) ≤ 1 / (1 - β) := by
    rw [div_le_div_iff_of_pos_right h]; norm_num
  refine ⟨?_, ?_, by ring, by simp [a1], ?_, ?_⟩
  · fin_cases s <;> simp [a1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring
  · fin_cases s <;> simp [a1, ls_ex813y1, ls_ex813P, Fin.sum_univ_three] <;> field_simp <;> ring
  · fin_cases s <;> simp [a1, A1] at hp1 ⊢ <;> linarith
  · fin_cases s <;> simp [a1, A1] at hp1 ⊢ <;> linarith

/-- LS, Exercise 8.13(c), p. 316: "simulating by hand". The only histories of positive
probability are `1, 0, 0, …` and `1, 2, 2, …`; along them `c¹_t = c²_t = 1/2` and consumer 1's
wealth is `a¹₀ = 0` and `a¹_t = 1/(2(1 − β))`, respectively `−1/(2(1 − β))`, for `t ≥ 1`;
consumer 2's wealth is the negative. -/
theorem exercise_8_13_c {β : ℝ} (t : ℕ) (ht : 1 ≤ t) :
    let a1 : Fin 3 → ℝ := ![1 / 2 / (1 - β), 0, -(1 / 2 / (1 - β))]
    let path0 : ℕ → Fin 3 := fun t ↦ if t = 0 then 1 else 0
    let path2 : ℕ → Fin 3 := fun t ↦ if t = 0 then 1 else 2
    a1 (path0 0) = 0 ∧ a1 (path2 0) = 0 ∧ a1 (path0 t) = 1 / (2 * (1 - β)) ∧
      a1 (path2 t) = -(1 / (2 * (1 - β))) ∧
      (∀ τ, ls_ex813P (path0 τ) (path0 (τ + 1)) ≠ 0) ∧
      ∀ τ, ls_ex813P (path2 τ) (path2 (τ + 1)) ≠ 0 := by
  intro a1 path0 path2
  have ht0 : t ≠ 0 := by omega
  refine ⟨by simp [a1, path0], by simp [a1, path2], ?_, ?_, fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simp only [a1, path0, ht0, ↓reduceIte]; simp; ring
  · simp only [a1, path2, ht0, ↓reduceIte]; simp; ring
  · rcases Nat.eq_zero_or_pos τ with rfl | hτ
    · simp [path0, ls_ex813P]
    · simp [path0, ls_ex813P, hτ.ne']
  · rcases Nat.eq_zero_or_pos τ with rfl | hτ
    · simp [path2, ls_ex813P]
    · simp [path2, ls_ex813P, hτ.ne']

/-- LS, Exercise 8.17(e), p. 320: consumer 2's beliefs. Under `(π₀, P̂)`, the history
`1, s, s, …, s` (`s ∈ {0, 2}`, length `t + 1 ≥ 2`) has probability `P̂(s|1) = .4` or `.6`, the
product of the transition probabilities along it; every other history has probability zero. -/
theorem exercise_8_17_e (t : ℕ) :
    (∏ k ∈ range (t + 1), (!![1, 0, 0; 4 / 10, 0, 6 / 10; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (if k = 0 then 1 else 0) 0) = 4 / 10 ∧
      (∏ k ∈ range (t + 1), (!![1, 0, 0; 4 / 10, 0, 6 / 10; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ)
        (if k = 0 then 1 else 2) 2) = 6 / 10 := by
  constructor
  · rw [prod_range_succ']
    simp
  · rw [prod_range_succ']
    simp

/-- Consumer 1's normalised wealth in Exercise 8.17(h): `w₁ = (5 + β)/(10 + β)`. -/
noncomputable def ls_ex817w (β : ℝ) : ℝ := (5 + β) / (10 + β)

/-- LS, Exercise 8.17(g)–(h), p. 320: the time-0 equilibrium under diverse beliefs. With
`w₁ = (5 + β)/(10 + β)`, `w₂ = 1 − w₁`, the prices `q_t(h) = βᵗ (w₁π¹(h) + w₂π²(h))` (`π¹ = .5`,
`π² = .4` on the history ending in state `0`; `.5`, `.6` on the one ending in state `2`) and the
allocation `c¹(h) = w₁π¹(h)/(w₁π¹(h) + w₂π²(h))`, `c² = 1 − c¹` (from date 1; `c¹₀ = w₁`):
both consumers' first-order conditions `βᵗπⁱ/cⁱ = μᵢ q` hold with `μᵢ = 1/wᵢ`, and consumer 1's
budget `w₁/(1 − β) = 1/2 + β/(1 − β) (.5w₁ + .6w₂)` holds (the value of `c¹` equals the value of
`y¹`; consumer 2's budget follows from market clearing). -/
theorem exercise_8_17_h {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (bt : ℝ) (p1 p2 : ℝ) (hp1 : 0 < p1)
    (hp2 : 0 < p2) :
    let w1 := ls_ex817w β
    let q := bt * (w1 * p1 + (1 - w1) * p2)
    let c1 := w1 * p1 / (w1 * p1 + (1 - w1) * p2)
    0 < w1 ∧ w1 < 1 ∧ bt * p1 / c1 = w1⁻¹ * q ∧ bt * p2 / (1 - c1) = (1 - w1)⁻¹ * q ∧
      w1 / (1 - β) = 1 / 2 + β / (1 - β) * (1 / 2 * w1 + 6 / 10 * (1 - w1)) := by
  intro w1 q c1
  have h10 : 0 < 10 + β := by linarith
  have hw0 : 0 < w1 := by simp only [w1, ls_ex817w]; positivity
  have hw1 : w1 < 1 := by
    simp only [w1, ls_ex817w]; rw [div_lt_one h10]; linarith
  have hw1' : 0 < 1 - w1 := by linarith
  have hden : 0 < w1 * p1 + (1 - w1) * p2 := by positivity
  have hc1 : 1 - c1 = (1 - w1) * p2 / (w1 * p1 + (1 - w1) * p2) := by
    simp only [c1]; field_simp; ring
  refine ⟨hw0, hw1, ?_, ?_, ?_⟩
  · simp only [c1, q]; field_simp
  · rw [hc1]; simp only [q]; field_simp
  · have h : 1 - β ≠ 0 := by linarith
    simp only [w1, ls_ex817w]
    field_simp
    ring

/-- LS, Exercise 8.17(i), p. 320: sequential trading. At `t = 0` the Arrow prices are
`Q(0|1) = β(.5w₁ + .4w₂)` and `Q(2|1) = β(.5w₁ + .6w₂)`; from `t = 1` on the state is absorbing and
consumption constant, so consumer 1's holdings are `a¹(0) = c¹(0)/(1 − β)` (endowment `0`) and
`a¹(2) = (c¹(2) − 1)/(1 − β)` (endowment `1`), and the date-0 budget
`c¹₀ + Q(0|1) a¹(0) + Q(2|1) a¹(2) = y¹₀ = 1/2` holds with `c¹₀ = w₁`. -/
theorem exercise_8_17_i {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let w1 := ls_ex817w β
    let c10 := w1 * (1 / 2) / (w1 * (1 / 2) + (1 - w1) * (4 / 10))
    let c12 := w1 * (1 / 2) / (w1 * (1 / 2) + (1 - w1) * (6 / 10))
    w1 + β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) +
        β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) = 1 / 2 := by
  intro w1 c10 c12
  have h10 : 0 < 10 + β := by linarith
  have hw0 : 0 < w1 := by simp only [w1, ls_ex817w]; positivity
  have hw1 : 0 < 1 - w1 := by
    simp only [w1, ls_ex817w]; rw [sub_pos, div_lt_one h10]; linarith
  have hd0 : 0 < w1 * (1 / 2) + (1 - w1) * (4 / 10) := by positivity
  have hd2 : 0 < w1 * (1 / 2) + (1 - w1) * (6 / 10) := by positivity
  have h : 1 - β ≠ 0 := by linarith
  have e0 : (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * c10 = w1 * (1 / 2) := by
    simp only [c10]; field_simp
  have e2 : (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * (c12 - 1) = -((1 - w1) * (6 / 10)) := by
    simp only [c12]; field_simp; ring
  have key : β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) +
      β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) =
      β * (w1 * (1 / 2) - (1 - w1) * (6 / 10)) / (1 - β) := by
    rw [show β * (w1 * (1 / 2) + (1 - w1) * (4 / 10)) * (c10 / (1 - β)) =
        β * ((w1 * (1 / 2) + (1 - w1) * (4 / 10)) * c10) / (1 - β) by ring,
      show β * (w1 * (1 / 2) + (1 - w1) * (6 / 10)) * ((c12 - 1) / (1 - β)) =
        β * ((w1 * (1 / 2) + (1 - w1) * (6 / 10)) * (c12 - 1)) / (1 - β) by ring, e0, e2]
    ring
  rw [add_assoc, key]
  simp only [w1, ls_ex817w]
  field_simp
  ring

end LS.CompleteMarkets
