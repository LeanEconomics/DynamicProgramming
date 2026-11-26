/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises5
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Exercises 8.15, 8.16, 8.18 and 8.19: diverse beliefs

Ljungqvist and Sargent (LS), Chapter 8, Exercises 8.15, 8.16, 8.18, 8.19, pp. 317–322.

Exercise 8.16 (`I` log consumers with beliefs `πⁱ`, Pareto weights `λᵢ`):
* (a) `cⁱ_t = λᵢπⁱ_t/(Σⱼ λⱼπʲ_t) · Y_t` solves the Pareto problem history by history
  (`exercise_8_16_a`);
* (b) shares are the same at two histories iff all likelihood ratios `πⁱ/π¹` are
  (`exercise_8_16_b`): complete risk sharing iff the consumers' beliefs are proportional;
* (c) with `Y_t(sᵗ) = Y_t(s̃ᵗ)` the allocation is the same iff the likelihood ratios are
  (`exercise_8_16_c`);
* (d)–(e) the prices `q⁰_t = βᵗ Σⱼ λⱼπʲ_t/Y_t = βᵗ λᵢ πⁱ_t/cⁱ_t` (for every `i`) support the
  allocation, with date-`t` wealth `βᵗ λᵢ`, i.e. initial wealth `λᵢ/(1 − β)` (`exercise_8_16_d`,
  `exercise_8_16_e`);
* (f) as `λ₂/λ₁ → ∞`, the price kernel `(λ₁π¹ + λ₂π²)/(λ₁ + λ₂)` tends to consumer 2's beliefs
  (`exercise_8_16_f`).

Two-history economies (`s₀ = .5`; history 1: `s = 1` from date 1 on, history 2: `s = 0`):
* Exercise 8.15 (beliefs `(1/3, 2/3)` and `(2/3, 1/3)`, `y¹ = s`, `y² = 1 − s`): wealth shares are
  `1/2` each, prices `q_t = βᵗ/2` on each history, consumer 1 consumes `1/2`, then `1/3` on
  history 1 and `2/3` on history 2; first-order conditions, budgets, the Arrow prices `β/2` and
  the date-1 holdings `−2/(3(1 − β))`, `2/(3(1 − β))` are verified (`exercise_8_15_b`); the
  allocation is Pareto optimal with weights `(1/2, 1/2)` (`exercise_8_15_c`).
* Exercise 8.18 (consumer 1 is sure of history 1, consumer 2 of history 2, `y¹ = s`): the Pareto
  allocation gives each consumer everything on the history he believes in (`exercise_8_18_a`); an
  equilibrium exists and is autarky, with prices `βᵗ/2` (`exercise_8_18_c`).
* Exercise 8.19 (same beliefs, `y¹ = 1 − s`): an equilibrium exists, with the same allocation and
  prices; consumer 1 sells his whole endowment on history 2, and his date-1 debt there,
  `1/(1 − β)`, equals his natural debt limit (`exercise_8_19_c`).
Zero-probability histories are handled by `ls_log_optimal`, which allows zero weights.
-/

namespace LS.CompleteMarkets

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι]

/-- LS, Exercise 8.16(a), p. 318: at every history, `cⁱ = λᵢπⁱ Y/Σⱼ λⱼπʲ` maximises
`Σᵢ λᵢ πⁱ log cⁱ` subject to `Σᵢ cⁱ ≤ Y` (the Pareto problem is separable across histories). -/
theorem exercise_8_16_a {lam pr c : ι → ℝ} {Y : ℝ} (hlam : ∀ i, 0 < lam i) (hpr : ∀ i, 0 ≤ pr i)
    (hA : 0 < ∑ i, lam i * pr i) (hY : 0 < Y) (hc : ∀ i, 0 ≤ c i)
    (hcpos : ∀ i, 0 < pr i → 0 < c i) (hfeas : ∑ i, c i ≤ Y) :
    ∑ i, lam i * pr i * log (c i) ≤
      ∑ i, lam i * pr i * log (lam i * pr i * Y / ∑ j, lam j * pr j) :=
  ls_log_pareto_node (fun i ↦ mul_nonneg (hlam i).le (hpr i)) hA hY hc
    (fun i h ↦ hcpos i (pos_of_mul_pos_right h (hlam i).le)) hfeas

/-- The Pareto share `λᵢπⁱ/Σⱼ λⱼπʲ` of consumer `i`. -/
noncomputable def ls_share (lam pr : ι → ℝ) (i : ι) : ℝ := lam i * pr i / ∑ j, lam j * pr j

theorem ls_share_eq_ratio {lam pr : ι → ℝ} (i₀ : ι) (hpr : ∀ i, 0 < pr i) (i : ι) :
    ls_share lam pr i = lam i * (pr i / pr i₀) / ∑ j, lam j * (pr j / pr i₀) := by
  have h0 := (hpr i₀).ne'
  have e : ∑ j, lam j * (pr j / pr i₀) = (∑ j, lam j * pr j) / pr i₀ := by
    rw [Finset.sum_div]; exact sum_congr rfl fun j _ ↦ by ring
  rw [e, ls_share, mul_div_assoc', div_div_div_cancel_right₀ h0]

/-- LS, Exercise 8.16(b), p. 318: at two histories with positive beliefs, every consumer's
share of the aggregate endowment is the same iff every likelihood ratio `πⁱ/π¹` is the same. So
the Pareto plan shares risk completely (constant shares) iff all consumers' beliefs are
proportional to one another, i.e. (being probabilities) equal. -/
theorem exercise_8_16_b {lam pr pr' : ι → ℝ} (i₀ : ι) (hlam : ∀ i, 0 < lam i)
    (hpr : ∀ i, 0 < pr i) (hpr' : ∀ i, 0 < pr' i) :
    (∀ i, ls_share lam pr i = ls_share lam pr' i) ↔
      ∀ i, pr i / pr i₀ = pr' i / pr' i₀ := by
  have hS : ∀ q : ι → ℝ, (∀ i, 0 < q i) → 0 < ∑ j, lam j * q j := fun q hq ↦
    (mul_pos (hlam i₀) (hq i₀)).trans_le
      (single_le_sum (fun j _ ↦ (mul_pos (hlam j) (hq j)).le) (mem_univ i₀))
  constructor
  · intro h i
    have hi := h i
    have h0 := h i₀
    simp only [ls_share] at hi h0
    have a := hS pr hpr; have b := hS pr' hpr'
    have := hlam i; have := hlam i₀; have := hpr i₀; have := hpr' i₀
    have hq : lam i * pr i / (lam i₀ * pr i₀) = lam i * pr' i / (lam i₀ * pr' i₀) := by
      rw [← div_div_div_cancel_right₀ a.ne', hi, h0, div_div_div_cancel_right₀ b.ne']
    field_simp at hq ⊢
    nlinarith [hq]
  · intro h i
    rw [ls_share_eq_ratio i₀ hpr, ls_share_eq_ratio i₀ hpr']
    simp only [h]

/-- LS, Exercise 8.16(c), p. 318: if `Y_t(sᵗ) = Y_t(s̃ᵗ)`, the Pareto allocation is the same at
the two histories iff all likelihood ratios are the same there. -/
theorem exercise_8_16_c {lam pr pr' : ι → ℝ} (i₀ : ι) (hlam : ∀ i, 0 < lam i)
    (hpr : ∀ i, 0 < pr i) (hpr' : ∀ i, 0 < pr' i) {Y : ℝ} (hY : 0 < Y) :
    (∀ i, ls_share lam pr i * Y = ls_share lam pr' i * Y) ↔
      ∀ i, pr i / pr i₀ = pr' i / pr' i₀ := by
  rw [← exercise_8_16_b i₀ hlam hpr hpr']
  exact forall_congr' fun i ↦ mul_left_inj' hY.ne'

/-- LS, Exercise 8.16(e), p. 319: the price `q⁰_t = βᵗ Σⱼ λⱼπʲ_t/Y_t` equals
`βᵗ λᵢ πⁱ_t/cⁱ_t` for every consumer `i` with `πⁱ_t > 0`: it is consumer `i`'s first-order
condition `βᵗ πⁱ_t u'(cⁱ_t) = μᵢ q⁰_t` with `μᵢ = 1/λᵢ`. -/
theorem exercise_8_16_e {lam pr : ι → ℝ} (hlam : ∀ i, 0 < lam i) {Y bt : ℝ} (hY : 0 < Y)
    (hA : 0 < ∑ j, lam j * pr j) (i : ι) (hi : 0 < pr i) :
    bt * (∑ j, lam j * pr j) / Y = bt * lam i * pr i / (ls_share lam pr i * Y) := by
  have := hlam i
  simp only [ls_share]
  field_simp

/-- LS, Exercise 8.16(d), p. 319: at these prices consumer `i`'s date-`t` consumption costs
`Σ_{sᵗ} q⁰_t cⁱ_t = βᵗ λᵢ` (beliefs sum to one), so the time-0 wealth `λᵢ/(1 − β)` makes the
Pareto allocation a competitive equilibrium. -/
theorem exercise_8_16_d {N : Type*} [Fintype N] {lam : ι → ℝ} {pr : ι → N → ℝ} {Y : N → ℝ}
    (hY : ∀ s, 0 < Y s) (hA : ∀ s, 0 < ∑ j, lam j * pr j s) (hpr1 : ∀ i, ∑ s, pr i s = 1)
    (bt : ℝ) (i : ι) :
    ∑ s, bt * (∑ j, lam j * pr j s) / Y s * (ls_share lam (fun j ↦ pr j s) i * Y s) =
      bt * lam i := by
  have h : ∀ s, bt * (∑ j, lam j * pr j s) / Y s * (ls_share lam (fun j ↦ pr j s) i * Y s) =
      bt * lam i * pr i s := by
    intro s
    have := (hY s).ne'; have := (hA s).ne'
    simp only [ls_share]; field_simp
  simp only [h, ← mul_sum, hpr1, mul_one]

/-- LS, Exercise 8.16(f), p. 319: with two consumers, as `κ = λ₂/λ₁ → ∞` the normalised price
kernel `(π¹ + κπ²)/(1 + κ)` converges to consumer 2's beliefs `π²`. -/
theorem exercise_8_16_f (p1 p2 : ℝ) :
    Tendsto (fun κ : ℝ ↦ (p1 + κ * p2) / (1 + κ)) atTop (𝓝 p2) := by
  have h1 : Tendsto (fun κ : ℝ ↦ (p1 - p2) / (1 + κ)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_add p2
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with κ hκ
  have : 1 + κ ≠ 0 := by linarith
  field_simp
  ring

/-- LS, Exercise 8.15(b), p. 318: the equilibrium. Wealth shares `w₁ = w₂ = 1/2`; on each
history the price is `q_t = βᵗ (w₁π¹ + w₂π²) = βᵗ/2`; consumer 1 consumes `π¹(h)`, i.e. `1/3` on
history 1 and `2/3` on history 2 (and `1/2` at date 0). Verified: consumer 1's first-order
conditions `βᵗ π¹(h) = μ₁ q_t c¹` (`μ₁ = 2`) on both histories, consumer 2's likewise; his budget
`1/2 + β/(2(1 − β)) = 1/2 + β/(2(1 − β))` (value of consumption `= ` value of endowment, which is
`1` on history 1); the Arrow prices at date 0 are `β/2`, his date-1 holdings `a(h) = (c¹(h) −
y¹(h))/(1 − β)` are `−2/(3(1 − β))` and `2/(3(1 − β))`, and the date-0 sequential budget holds. -/
theorem exercise_8_15_b {β : ℝ} (hβ1 : β < 1) (bt : ℝ) :
    let p1 : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p2 : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let c1 : Fin 2 → ℝ := fun h ↦ (1 / 2) * p1 h / ((1 / 2) * p1 h + (1 / 2) * p2 h)
    let y1 : Fin 2 → ℝ := ![1, 0]
    let a1 : Fin 2 → ℝ := fun h ↦ (c1 h - y1 h) / (1 - β)
    (∀ h, (1 / 2) * p1 h + (1 / 2) * p2 h = 1 / 2) ∧ c1 0 = 1 / 3 ∧ c1 1 = 2 / 3 ∧
      (∀ h, bt * p1 h = 2 * (bt / 2) * c1 h) ∧ (∀ h, bt * p2 h = 2 * (bt / 2) * (1 - c1 h)) ∧
      ∑ h, (1 / 2) * c1 h = ∑ h, (1 / 2) * y1 h ∧
      1 / 2 + ∑ h, β / 2 * a1 h = 1 / 2 ∧ a1 0 = -(2 / (3 * (1 - β))) ∧
      a1 1 = 2 / (3 * (1 - β)) := by
  intro p1 p2 c1 y1 a1
  have h : 1 - β ≠ 0 := by linarith
  have hc0 : c1 0 = 1 / 3 := by simp [c1, p1, p2]; norm_num
  have hc1 : c1 1 = 2 / 3 := by simp [c1, p1, p2]; norm_num
  refine ⟨fun h ↦ ?_, hc0, hc1, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases h <;> simp [p1, p2] <;> norm_num
  · fin_cases h
    · simp only [Fin.zero_eta, hc0]; simp [p1]; ring
    · simp only [Fin.mk_one, hc1]; simp [p1]; ring
  · fin_cases h
    · simp only [Fin.zero_eta, hc0]; simp [p2]; ring
    · simp only [Fin.mk_one, hc1]; simp [p2]; ring
  · simp [Fin.sum_univ_two, hc0, hc1, y1]; norm_num
  · simp only [Fin.sum_univ_two, a1, hc0, hc1, y1]; simp; field_simp; ring
  · simp only [a1, hc0, y1]; simp; field_simp; ring
  · simp only [a1, hc1, y1]; simp; field_simp

/-- LS, Exercise 8.15(c), p. 318: the equilibrium allocation is Pareto optimal: at every
history it solves the planner's problem with weights `λ = (1/2, 1/2)` (`exercise_8_16_a`), the
allocation `c¹ = λ₁π¹/(λ₁π¹ + λ₂π²)` being the one computed in `exercise_8_15_b`. -/
theorem exercise_8_15_c {pr : Fin 2 → ℝ} (hpr : ∀ i, 0 < pr i) {c : Fin 2 → ℝ}
    (hc : ∀ i, 0 < c i) (hfeas : c 0 + c 1 ≤ 1) :
    ∑ i, (1 / 2 : ℝ) * pr i * log (c i) ≤
      ∑ i, (1 / 2 : ℝ) * pr i * log ((1 / 2) * pr i * 1 / ∑ j, (1 / 2 : ℝ) * pr j) :=
  exercise_8_16_a (fun _ ↦ by norm_num) (fun i ↦ (hpr i).le)
    (by simp [Fin.sum_univ_two]; linarith [hpr 0, hpr 1]) one_pos (fun i ↦ (hc i).le)
    (fun i _ ↦ hc i) (by simpa [Fin.sum_univ_two] using hfeas)

/-- LS, Exercise 8.18(a), p. 321: with beliefs `π¹ = (1, 0)` and `π² = (0, 1)` on the two
histories, the Pareto allocation at dates `t ≥ 1` gives consumer 1 everything on history 1 and
nothing on history 2, for any weights; at date 0 the shares are `λ₁/(λ₁ + λ₂)`. -/
theorem exercise_8_18_a {l1 l2 : ℝ} (h1 : 0 < l1) (h2 : 0 < l2) :
    l1 * 1 / (l1 * 1 + l2 * 0) = 1 ∧ l1 * 0 / (l1 * 0 + l2 * 1) = 0 ∧
      l1 * 1 / (l1 * 1 + l2 * 1) = l1 / (l1 + l2) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> simp

/-- LS, Exercise 8.18(b)–(c), p. 321: an equilibrium exists, and it is autarky. With prices
`q₀ = 1`, `q_t(h) = βᵗ/2` (`t ≥ 1`) and `c¹ = y¹ = (1/2; 1 on history 1, 0 on history 2)`,
`c² = y²`, the first-order conditions `βᵗ πⁱ(h) = μᵢ q_t(h) cⁱ_t(h)` of `ls_log_optimal` hold with
`μᵢ = 2` at every node, including the zero-probability ones (both sides `0`), and consumption is
positive wherever the consumer's weight is; budgets hold trivially (no trade). The one-period
Arrow prices at date 0 are `β/2`. -/
theorem exercise_8_18_c (bt : ℝ) :
    let p1 : Fin 2 → ℝ := ![1, 0]
    let p2 : Fin 2 → ℝ := ![0, 1]
    let c1 : Fin 2 → ℝ := ![1, 0]
    (1 : ℝ) = 2 * 1 * (1 / 2) ∧ (∀ h, bt * p1 h = 2 * (bt / 2) * c1 h) ∧
      (∀ h, bt * p2 h = 2 * (bt / 2) * (1 - c1 h)) ∧ (∀ h, 0 < p1 h → 0 < c1 h) ∧
      ∀ h, 0 < p2 h → 0 < 1 - c1 h := by
  intro p1 p2 c1
  refine ⟨by norm_num, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    fin_cases h <;> simp [p1, p2, c1] <;> ring

/-- LS, Exercise 8.19(b)–(c), p. 322: an equilibrium exists. With `y¹ = 1 − s` (`0` on history 1,
`1` on history 2) the prices and allocation of `exercise_8_18_c` remain an equilibrium:
consumer 1's budget `1/2 + Σ_{t≥1} βᵗ/2 · 1 = 1/2 + Σ_{t≥1} βᵗ/2 · 1` holds (he sells his whole
history-2 endowment for history-1 consumption); with Arrow securities his date-1 holdings are
`1/(1 − β)` on history 1 and `−1/(1 − β)` on history 2, the latter exactly his natural debt
limit there (the value of his endowment `1` forever), and the date-0 budget
`1/2 + (β/2)(a(1) + a(2)) = 1/2` holds. -/
theorem exercise_8_19_c {β : ℝ} (hβ1 : β < 1) :
    let c1 : Fin 2 → ℝ := ![1, 0]
    let y1 : Fin 2 → ℝ := ![0, 1]
    let a1 : Fin 2 → ℝ := fun h ↦ (c1 h - y1 h) / (1 - β)
    ∑ h, (1 / 2 : ℝ) * c1 h = ∑ h, (1 / 2 : ℝ) * y1 h ∧ a1 0 = 1 / (1 - β) ∧
      a1 1 = -(1 / (1 - β)) ∧ a1 1 = -(y1 1 / (1 - β)) ∧ 1 / 2 + ∑ h, β / 2 * a1 h = 1 / 2 := by
  intro c1 y1 a1
  have h : 1 - β ≠ 0 := by linarith
  refine ⟨by simp [Fin.sum_univ_two, c1, y1], by simp [a1, c1, y1], ?_, ?_, ?_⟩
  · simp [a1, c1, y1]; ring
  · simp [a1, c1, y1]; ring
  · simp [Fin.sum_univ_two, a1, c1, y1]; ring

end LS.CompleteMarkets
