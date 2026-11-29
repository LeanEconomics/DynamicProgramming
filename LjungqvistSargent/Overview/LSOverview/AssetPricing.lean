/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import CompleteMarkets.BPAssetPricing

/-!
# Asset pricing and the stochastic discount factor

Ljungqvist and Sargent (LS), §1.3.8–§1.3.9, pp. 13–15. Conditional moments at a date are Miao's
`bp_E`, `bp_Cov`, `bp_sd` (Miao, Ch 13) under a finite conditional distribution `w` on the
successor states (`w ≥ 0`, `∑ w = 1`).

* `eq_1_3_14`: for a Lucas tree with consumption `c_t = g(X_t)` and price `p_t = p(X_t)`, the
  Euler equation (1.3.14) at state `x` is equivalent to Lucas's functional equation
  `p(x) u'(g(x)) = β ∑_{x'} π(x'|x) u'(g(x')) (p(x') + g(x'))`.
* `eq_1_3_17`: (1.3.15) is (1.3.17) for the stochastic discount factor (1.3.16)
  `m = β u'(c_{t+1})/u'(c_t)`.
* `eq_1_3_18`: with `R = o/q`, (1.3.17) is equivalent to `q = E_t[m o]`;
  `overview_riskfree_price`: setting `o = 1`, `E_t m` is the price of a risk-free claim.
* `eq_1_3_19`: `q/E_t m ≥ E_t o − (σ_t(m)/E_t m) σ_t(o)` (covariance and Cauchy–Schwarz, Miao's
  `bp_cov_ge_neg_sd`), for `E_t m > 0`; `eq_1_3_19_tight`: the bound is attained by a payout
  perfectly negatively correlated with `m`.

**Departures.** (1.3.19) divides by `E_t m`, which must be positive (true for `m > 0`); this is a
hypothesis. The printed `E_t m_{t+1,1}` (p. 15) is a typo for `E_t m_{t+1,t}`.
-/

namespace LS.Overview

open Miao.CompleteMarkets

variable {Ω : Type*} [Fintype Ω]

/-- LS, (1.3.14), p. 13: with `c = g(X)` and `p = p(X)` on a finite Markov chain with
transition probabilities `π(·|x)`, `u'(g) > 0` and `p > 0`, the Euler equation
`E_t[β u'(c_{t+1})/u'(c_t) (p_{t+1} + c_{t+1})/p_t] = 1` at `x` is equivalent to Lucas's
functional equation `p(x) u'(g(x)) = β ∑_{x'} π(x'|x) u'(g(x'))(p(x') + g(x'))`. -/
theorem eq_1_3_14 (π : Ω → Ω → ℝ) (u' : ℝ → ℝ) (β : ℝ) (g p : Ω → ℝ) (x : Ω)
    (hu : 0 < u' (g x)) (hp : 0 < p x) :
    bp_E (π x) (fun x' => β * (u' (g x') / u' (g x)) * ((p x' + g x') / p x)) = 1 ↔
      p x * u' (g x) = β * bp_E (π x) (fun x' => u' (g x') * (p x' + g x')) := by
  have h : bp_E (π x) (fun x' => β * (u' (g x') / u' (g x)) * ((p x' + g x') / p x)) =
      (β * bp_E (π x) (fun x' => u' (g x') * (p x' + g x'))) / (p x * u' (g x)) := by
    unfold bp_E
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x' _ => ?_
    field_simp
  rw [h, div_eq_one_iff_eq (mul_pos hp hu).ne', eq_comm]

/-- LS, (1.3.16)–(1.3.17), p. 14: with the stochastic discount factor
`m_{t+1,t} = β u'(c_{t+1})/u'(c_t)`, (1.3.15) `E_t[β u'(c_{t+1})/u'(c_t) R_{j,t+1}] = 1` is
`E_t[m_{t+1,t} R_{j,t+1}] = 1`. -/
theorem eq_1_3_17 (w : Ω → ℝ) (u' : ℝ → ℝ) (β c : ℝ) (c' Rj : Ω → ℝ) :
    let m : Ω → ℝ := fun ω => β * u' (c' ω) / u' c
    (bp_E w (fun ω => β * (u' (c' ω) / u' c) * Rj ω) = 1 ↔ bp_E w (fun ω => m ω * Rj ω) = 1) := by
  intro m
  have : (fun ω => β * (u' (c' ω) / u' c) * Rj ω) = fun ω => m ω * Rj ω := by
    funext ω
    simp only [m]
    ring
  rw [this]

/-- LS, (1.3.18), p. 14: with gross return `R_{t+1} = o_{t+1}/q_t`, `q_t ≠ 0`, (1.3.17) is
equivalent to `q_t = E_t[m_{t+1,t} o_{t+1}]`. -/
theorem eq_1_3_18 (w m o : Ω → ℝ) (q : ℝ) (hq : q ≠ 0) :
    bp_E w (fun ω => m ω * (o ω / q)) = 1 ↔ q = bp_E w (fun ω => m ω * o ω) := by
  have : (fun ω => m ω * (o ω / q)) = fun ω => q⁻¹ * (m ω * o ω) := by
    funext ω
    field_simp
  rw [this, bp_E_mul_left]
  constructor
  · intro h
    field_simp at h
    exact h.symm
  · intro h
    rw [← h, inv_mul_cancel₀ hq]

/-- LS, p. 15: setting `o_{t+1} = 1` in (1.3.18) shows that `E_t m_{t+1,t}` is the time-`t`
price of a risk-free one-period security. -/
theorem overview_riskfree_price (w m : Ω → ℝ) (q : ℝ) (h : q = bp_E w (fun ω => m ω * 1)) :
    q = bp_E w m := by
  simpa using h

/-- LS, (1.3.19), p. 14: if `q = E_t[m o]` and `E_t m > 0`, then
`q/E_t m ≥ E_t o − (σ_t(m)/E_t m) σ_t(o)`. -/
theorem eq_1_3_19 (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (hw : ∑ ω, w ω = 1) (m o : Ω → ℝ) (q : ℝ)
    (hq : q = bp_E w (fun ω => m ω * o ω)) (hm : 0 < bp_E w m) :
    bp_E w o - bp_sd w m / bp_E w m * bp_sd w o ≤ q / bp_E w m := by
  have hc := bp_cov_ge_neg_sd w hw0 hw m o
  have hq' : q = bp_Cov w m o + bp_E w m * bp_E w o := by
    rw [hq]
    unfold bp_Cov
    ring
  rw [le_div_iff₀ hm]
  have he : bp_sd w m / bp_E w m * bp_sd w o * bp_E w m = bp_sd w m * bp_sd w o := by
    field_simp
  rw [sub_mul, he, hq']
  linarith

/-- LS, (1.3.19), p. 14: the bound is attained. Under the uniform distribution on two states,
`m = (1, 3)` and the payout `o = (1, 0)` (perfectly negatively correlated with `m`) have
`q = E[m o] = 1/2`, `E m = 2`, `E o = 1/2`, `σ(m) = 1`, `σ(o) = 1/2`, and both sides of (1.3.19)
equal `1/4`. -/
theorem eq_1_3_19_tight :
    let w : Fin 2 → ℝ := fun _ => 1 / 2
    let m : Fin 2 → ℝ := ![1, 3]
    let o : Fin 2 → ℝ := ![1, 0]
    bp_E w (fun ω => m ω * o ω) / bp_E w m = 1 / 4 ∧
      bp_E w o - bp_sd w m / bp_E w m * bp_sd w o = 1 / 4 := by
  intro w m o
  have hEm : bp_E w m = 2 := by
    simp [bp_E, w, m, Fin.sum_univ_two]
    norm_num
  have hEo : bp_E w o = 1 / 2 := by
    simp [bp_E, w, o, Fin.sum_univ_two]
  have hEmo : bp_E w (fun ω => m ω * o ω) = 1 / 2 := by
    simp [bp_E, w, m, o, Fin.sum_univ_two]
  have hsdm : bp_sd w m = 1 := by
    simp only [bp_sd, bp_Var, bp_Cov, hEm]
    simp [bp_E, w, m, Fin.sum_univ_two]
    norm_num
  have hsdo : bp_sd w o = 1 / 2 := by
    have hv : bp_Var w o = (1 / 2) ^ 2 := by
      simp only [bp_Var, bp_Cov, hEo]
      norm_num [bp_E, w, o, Fin.sum_univ_two]
    rw [bp_sd, hv, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [hEmo, hEm]
    norm_num
  · rw [hEo, hsdm, hEm, hsdo]
    norm_num

end LS.Overview
