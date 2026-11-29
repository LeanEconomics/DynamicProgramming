/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exercises 16.1 and 16.2: a small open economy and consumption taxes (LS, pp. 741–742)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16.

* **Exercise 16.1** (Razin and Sadka): in a small open economy the domestic capital stock `k_t`
  enters the Ramsey problem only through the national resource constraint, as
  `F(k_t, n_t) − r_t^* k_t`, because the household's prices and hence the implementability
  condition are pinned down by the world rental rate. The first-order condition for `k_t` is
  production efficiency `F_k = r^*`; with the firm's condition `F_k = (1 + τ̂_t^k) r^*` the
  optimal source-based capital tax is zero in every period, including `t = 0`
  (`exercise_16_1_a`). For concave `F` the condition is a global maximum of
  `F(k) − r^*k` (`exercise_16_1_efficiency`). In the closed economy the zero tax holds only in
  the limit (`pr_zero_capital_tax`) and `τ_0^k` is a levy.
* **Exercise 16.2**: with consumption and labour taxes, the household's first-order conditions
  give the prices `q_t⁰ = βᵗu_c(t)(1 + τ_0^c)/(u_c(0)(1 + τ_t^c))` and the wedge
  `(1 − τ_tⁿ)w_t/(1 + τ_t^c) = u_ℓ/u_c` (`exercise_16_2_a_prices`); the implementability condition
  is `∑βᵗ(u_c c − u_ℓ n) = u_c(0)W_0/(1 + τ_0^c)` (`exercise_16_2_a_impl`), so `τ_0^c` acts like a
  capital levy. In a steady state of the Ramsey plan the consumption tax is constant
  (`exercise_16_2_b`). With `τ_t^c = τ` and `τ_tⁿ = −τ` neither margin is distorted, the
  household's budget becomes `∑q(c − wn) = W_0/(1 + τ)` and the government raises
  `τW_0/(1 + τ)`, which tends to the whole initial wealth `W_0` as `τ → ∞`
  (`exercise_16_2_c_wedges`, `exercise_16_2_c_budget`, `exercise_16_2_c_levy`): hence the need
  for an upper bound on `τ_0^c`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.1(a), p. 741: the terms of the Ramsey Lagrangian involving domestic capital
`k_t` are `θ_t[F(k_t, n_t) − r_t^* k_t]`; their derivative is `θ_t(F_k − r^*)`. If it vanishes,
`θ_t ≠ 0`, `r^* ≠ 0` and the firm rents capital where `F_k = (1 + τ̂_t^k)r^*`, then
`τ̂_t^k = 0`. -/
theorem exercise_16_1_a {θ rstar Fk k τk : ℝ} {F : ℝ → ℝ} (hθ : θ ≠ 0) (hr : rstar ≠ 0)
    (hF : HasDerivAt F Fk k) (hfirm : Fk = (1 + τk) * rstar) :
    HasDerivAt (fun x => θ * (F x - rstar * x)) (θ * (Fk - rstar)) k ∧
      (θ * (Fk - rstar) = 0 → τk = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · have := (hF.sub ((hasDerivAt_id' k).const_mul rstar)).const_mul θ
    simpa using this
  · have h1 := (mul_eq_zero.1 h).resolve_left hθ
    rw [hfirm] at h1
    have : τk * rstar = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hr

/-- LS, Exercise 16.1, p. 741: production efficiency. If `F` is concave on `[0, ∞)` and
differentiable at `k ≥ 0` with `F'(k) = r^*`, then `k` maximises `F(x) − r^*x` over `x ≥ 0`. -/
theorem exercise_16_1_efficiency {rstar k : ℝ} {F : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) F)
    (hk : 0 ≤ k) (hF : HasDerivAt F rstar k) {x : ℝ} (hx : 0 ≤ x) :
    F x - rstar * x ≤ F k - rstar * k := by
  rcases lt_trichotomy x k with hxk | rfl | hxk
  · have h := hconc.le_slope_of_hasDerivAt (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hk) hxk hF
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith
  · exact le_rfl
  · have h := hconc.slope_le_of_hasDerivAt (Set.mem_Ici.2 hk) (Set.mem_Ici.2 hx) hxk hF
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith

/-- LS, Exercise 16.2(a), p. 742: with consumption and labour taxes the household's
first-order conditions `βᵗu_c(t) = λq_t⁰(1 + τ_t^c)` and `βᵗu_ℓ(t) = λq_t⁰(1 − τ_tⁿ)w_t`, with
`q_0⁰ = 1`, give `q_t⁰ = βᵗu_c(t)(1 + τ_0^c)/(u_c(0)(1 + τ_t^c))` and
`(1 − τ_tⁿ)w_t/(1 + τ_t^c) = u_ℓ(t)/u_c(t)`. -/
theorem exercise_16_2_a_prices {β lam uc0 τc0 q uc ul τc τn w : ℝ} (t : ℕ) (hβ : β ≠ 0)
    (hlam : lam ≠ 0) (huc : uc ≠ 0) (h1 : 1 + τc ≠ 0) (h10 : 1 + τc0 ≠ 0)
    (h0 : β ^ 0 * uc0 = lam * 1 * (1 + τc0)) (hc : β ^ t * uc = lam * q * (1 + τc))
    (hn : β ^ t * ul = lam * q * ((1 - τn) * w)) :
    q = β ^ t * uc * (1 + τc0) / (uc0 * (1 + τc)) ∧ (1 - τn) * w / (1 + τc) = ul / uc := by
  have hl : lam = uc0 / (1 + τc0) := by
    rw [eq_div_iff h10]; simpa using h0.symm
  have huc0 : uc0 ≠ 0 := by
    intro h; rw [h, zero_div] at hl; exact hlam hl
  have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ
  constructor
  · rw [hl] at hc
    field_simp at hc ⊢
    linarith
  · rw [div_eq_div_iff h1 huc]
    have : β ^ t * ((1 - τn) * w * uc - ul * (1 + τc)) = 0 := by
      linear_combination (1 - τn) * w * hc - (1 + τc) * hn
    have := (mul_eq_zero.1 this).resolve_left hb
    linarith

/-- LS, Exercise 16.2(a), p. 742: the implementability condition. With the prices of
`exercise_16_2_a_prices` each term of the household's present-value budget is
`q_t⁰[(1 + τ_t^c)c_t − (1 − τ_tⁿ)w_t n_t] = βᵗ[u_c c_t − u_ℓ n_t](1 + τ_0^c)/u_c(0)`, so the budget
`∑ q_t⁰(1 + τ_t^c)c_t = ∑ q_t⁰(1 − τ_tⁿ)w_t n_t + W_0` is equivalent to
`∑βᵗ[u_c c_t − u_ℓ n_t] = u_c(0)W_0/(1 + τ_0^c)`. -/
theorem exercise_16_2_a_impl {β uc0 τc0 W0 : ℝ} {q uc ul τc τn w c n : ℕ → ℝ}
    (huc0 : uc0 ≠ 0) (h10 : 1 + τc0 ≠ 0) (h1 : ∀ t, 1 + τc t ≠ 0) (huc : ∀ t, uc t ≠ 0)
    (hq : ∀ t, q t = β ^ t * uc t * (1 + τc0) / (uc0 * (1 + τc t)))
    (hw : ∀ t, (1 - τn t) * w t / (1 + τc t) = ul t / uc t) :
    HasSum (fun t => q t * ((1 + τc t) * c t - (1 - τn t) * w t * n t)) W0 ↔
      HasSum (fun t => β ^ t * (uc t * c t - ul t * n t)) (uc0 * W0 / (1 + τc0)) := by
  have e : ∀ t, β ^ t * (uc t * c t - ul t * n t) =
      uc0 / (1 + τc0) * (q t * ((1 + τc t) * c t - (1 - τn t) * w t * n t)) := by
    intro t
    have hw' : (1 - τn t) * w t = ul t / uc t * (1 + τc t) := by
      rw [← hw t]; field_simp [h1 t]
    rw [hq t, mul_assoc ((1 - τn t)), ← mul_assoc ((1 - τn t)) (w t), hw']
    field_simp [h1 t, huc t]
  simp_rw [e]
  have hk : uc0 / (1 + τc0) ≠ 0 := div_ne_zero huc0 h10
  rw [show uc0 * W0 / (1 + τc0) = uc0 / (1 + τc0) * W0 by ring]
  exact (hasSum_mul_left_iff hk).symm

/-- LS, Exercise 16.2(b), p. 742: if the Ramsey allocation is in a steady state, the planner's
condition (16.5.9a) with constant `V_c ≠ 0` gives `1 = β(F_k + 1 − δ)`; the household's Euler
equation without capital taxes, `u_c(t)/(1 + τ_t^c) = βu_c(t+1)(F_k + 1 − δ)/(1 + τ_{t+1}^c)`,
then forces a constant consumption tax `τ_{t+1}^c = τ_t^c`. -/
theorem exercise_16_2_b {β δ Vc uc Fk τc τc1 : ℝ} (hV : Vc ≠ 0) (huc : uc ≠ 0)
    (h1 : 1 + τc ≠ 0) (h11 : 1 + τc1 ≠ 0) (h9a : Vc = β * Vc * (Fk + 1 - δ))
    (heul : uc / (1 + τc) = β * uc * (Fk + 1 - δ) / (1 + τc1)) : τc1 = τc := by
  have e1 : β * (Fk + 1 - δ) = 1 := by
    have : Vc * (β * (Fk + 1 - δ) - 1) = 0 := by linear_combination -h9a
    linarith [(mul_eq_zero.1 this).resolve_left hV]
  rw [show β * uc * (Fk + 1 - δ) = uc * (β * (Fk + 1 - δ)) by ring, e1, mul_one,
    div_eq_div_iff h1 h11] at heul
  have : uc * (τc1 - τc) = 0 := by linear_combination heul
  linarith [(mul_eq_zero.1 this).resolve_left huc]

/-- LS, Exercise 16.2(c), p. 742: with `τ_t^c = τ` and `τ_tⁿ = −τ` (`τ ≠ −1`) the intratemporal
wedge `(1 − τⁿ)/(1 + τ^c)` is one and the intertemporal wedge `(1 + τ_t^c)/(1 + τ_{t+1}^c)` is
one: no margin is distorted. -/
theorem exercise_16_2_c_wedges {τ : ℝ} (h : 1 + τ ≠ 0) :
    (1 - -τ) / (1 + τ) = 1 ∧ (1 + τ) / (1 + τ) = 1 := by
  constructor
  · rw [sub_neg_eq_add]; exact div_self h
  · exact div_self h

/-- LS, Exercise 16.2(c), p. 742: with `τ_t^c = τ` and `τ_tⁿ = −τ` the household's budget
`∑ q(1 + τ)c = ∑ q(1 + τ)wn + W_0` is `∑ q(c − wn) = W_0/(1 + τ)`, and the present value of tax
revenue `∑ q(τc − τwn)` is `τW_0/(1 + τ)`. -/
theorem exercise_16_2_c_budget {τ W0 : ℝ} {q c wn : ℕ → ℝ} (h : 1 + τ ≠ 0)
    (hbud : HasSum (fun t => q t * (1 + τ) * c t - q t * (1 + τ) * wn t) W0) :
    HasSum (fun t => q t * (c t - wn t)) (W0 / (1 + τ)) ∧
      HasSum (fun t => q t * (τ * c t + -τ * wn t)) (τ * W0 / (1 + τ)) := by
  have e : ∀ t, q t * (c t - wn t) =
      (1 + τ)⁻¹ * (q t * (1 + τ) * c t - q t * (1 + τ) * wn t) := by
    intro t; field_simp
  have h1 : HasSum (fun t => q t * (c t - wn t)) (W0 / (1 + τ)) := by
    simp_rw [e]
    rw [div_eq_inv_mul]
    exact hbud.mul_left _
  refine ⟨h1, ?_⟩
  have := h1.mul_left τ
  convert this using 1
  · funext t; ring
  · ring

/-- LS, Exercise 16.2(c), p. 742: the revenue `τW_0/(1 + τ)` raised by `τ^c = −τⁿ = τ` tends to
the household's whole initial wealth `W_0` as `τ → ∞`: an unbounded `τ_0^c` mimics a lump-sum
levy. -/
theorem exercise_16_2_c_levy (W0 : ℝ) :
    Tendsto (fun τ : ℝ => τ * W0 / (1 + τ)) atTop (𝓝 W0) := by
  have h1 : Tendsto (fun τ : ℝ => 1 + τ) atTop atTop := tendsto_atTop_add_const_left _ 1 tendsto_id
  have h2 : Tendsto (fun τ : ℝ => W0 / (1 + τ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := (tendsto_const_nhds (x := W0)).sub h2
  rw [sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  have : 1 + τ ≠ 0 := by linarith
  field_simp
  ring

end LS.OptimalTaxation
