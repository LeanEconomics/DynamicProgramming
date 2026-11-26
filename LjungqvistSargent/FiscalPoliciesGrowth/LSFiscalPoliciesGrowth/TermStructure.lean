/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The term structure of interest rates (LS §11.3, pp. 394–395)

Time-0 prices `q_t > 0` of time-`t` goods embed a term structure. We prove:

* the one-period discount factors `m_{t,t+1} = q_{t+1}/q_t = R_{t,t+1}⁻¹` multiply to
  `q_t = q₀ m_{0,1} ⋯ m_{t−1,t}` (`ts_prod_discount`);
* the book's "≈" in (11.3.1): `exp(−r) ≤ 1/(1 + r)` for `r > −1`, with equality only at `r = 0`
  (`eq_11_3_1_approx`, `eq_11_3_1_approx_strict`);
* with the continuously compounded one-period rates `r_{t,t+1} := log(q_t/q_{t+1})` the
  representation `q_t = q₀ exp(−t r_{0,t})` of (11.3.2) is exact, as is its `s`-period
  generalisation (11.3.3) `q_{t+s} = q_t exp(−s r_{t,t+s})` (`eq_11_3_2`, `eq_11_3_3`), and with
  `q_t = βᵗc_t^{−γ}` the short rate is `−log(β(c_{t+1}/c_t)^{−γ})` (`ts_crra_rate`, p. 416);
* one-period holding returns `q_s/q_{s+1}` are the same for zero-coupon bonds of every
  maturity (`ts_holding_return`), and a constant discount factor gives a flat yield curve
  (`ts_flat_yield_curve`).

Departure: the book writes `m_{t,t+1} ≈ exp(−r_{t,t+1})` with `r` the net rate and then uses
exponentials as if exact. We define `r` as the continuously compounded rate, for which (11.3.2)
and (11.3.3) are identities; the relation to the net rate is `eq_11_3_1_approx`.
-/

namespace LS.FiscalPoliciesGrowth

open Finset

/-- The one-period discount factor `m_{t,t+1} = q_{t+1}/q_t` (LS, p. 394). -/
noncomputable def tsDiscount (q : ℕ → ℝ) (t : ℕ) : ℝ := q (t + 1) / q t

/-- The gross one-period interest rate `R_{t,t+1} = q_t/q_{t+1}` (LS, (11.3.1), p. 394). -/
noncomputable def tsGross (q : ℕ → ℝ) (t : ℕ) : ℝ := q t / q (t + 1)

/-- The continuously compounded one-period rate `r_{t,t+1} = log(q_t/q_{t+1})`. -/
noncomputable def tsRate (q : ℕ → ℝ) (t : ℕ) : ℝ := Real.log (tsGross q t)

/-- The `s`-period rate at `t`, `r_{t,t+s} = s⁻¹(r_{t,t+1} + ⋯ + r_{t+s−1,t+s})`
(LS, (11.3.3), p. 394). -/
noncomputable def tsLongRate (q : ℕ → ℝ) (t s : ℕ) : ℝ :=
  (s : ℝ)⁻¹ * ∑ i ∈ range s, tsRate q (t + i)

/-- LS, (11.3.1), p. 394: `m_{t,t+1} = R_{t,t+1}⁻¹`. -/
theorem ts_discount_eq_inv_gross (q : ℕ → ℝ) (t : ℕ) : tsDiscount q t = (tsGross q t)⁻¹ := by
  unfold tsDiscount tsGross
  rw [inv_div]

/-- LS, p. 394: `q_t = q₀ m_{0,1} m_{1,2} ⋯ m_{t−1,t}` when all prices are positive. -/
theorem ts_prod_discount {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) :
    q t = q 0 * ∏ s ∈ range t, tsDiscount q s := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    unfold tsDiscount
    field_simp [(hq n).ne']

/-- LS, (11.3.1), p. 394, the approximation `1/(1 + r) ≈ exp(−r)`: for a net rate `r > −1`,
`exp(−r) ≤ 1/(1 + r)`. -/
theorem eq_11_3_1_approx {r : ℝ} (hr : -1 < r) : Real.exp (-r) ≤ 1 / (1 + r) := by
  have h1 : 0 < 1 + r := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ h1 (by linarith [Real.add_one_le_exp r])

/-- LS, (11.3.1), p. 394: the approximation is exact only at `r = 0`. -/
theorem eq_11_3_1_approx_strict {r : ℝ} (hr : -1 < r) (h0 : r ≠ 0) :
    Real.exp (-r) < 1 / (1 + r) := by
  have h1 : 0 < 1 + r := by linarith
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ h1 (by linarith [Real.add_one_lt_exp h0])

/-- LS, p. 394: with positive prices, `q_{t+1} = q_t exp(−r_{t,t+1})`. -/
theorem ts_step {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) :
    q (t + 1) = q t * Real.exp (-tsRate q t) := by
  unfold tsRate tsGross
  rw [Real.exp_neg, Real.exp_log (div_pos (hq t) (hq (t + 1)))]
  field_simp [(hq t).ne', (hq (t + 1)).ne']

/-- LS, p. 394: `q_{t+s} = q_t exp(−(r_{t,t+1} + ⋯ + r_{t+s−1,t+s}))`. -/
theorem ts_sum_rates {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t s : ℕ) :
    q (t + s) = q t * Real.exp (-∑ i ∈ range s, tsRate q (t + i)) := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ts_step hq, ih, sum_range_succ, neg_add, Real.exp_add, mul_assoc]

/-- **(11.3.3)** (LS, p. 394): `q_{t+s} = q_t exp(−s r_{t,t+s})` for `s ≥ 1`. -/
theorem eq_11_3_3 {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) {s : ℕ} (hs : s ≠ 0) :
    q (t + s) = q t * Real.exp (-(s * tsLongRate q t s)) := by
  rw [ts_sum_rates hq, tsLongRate, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hs),
    one_mul]

/-- **(11.3.2)** (LS, p. 394): `q_t = q₀ exp(−t r_{0,t})`, where `r_{0,t}` is the average of the
one-period rates, the expectations theory of the term structure. -/
theorem eq_11_3_2 {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) {t : ℕ} (ht : t ≠ 0) :
    q t = q 0 * Real.exp (-(t * tsLongRate q 0 t)) := by
  have h := eq_11_3_3 hq 0 ht
  rwa [zero_add] at h

/-- LS, p. 395: buying a zero-coupon claim on time-`t` goods at `s` and selling it at `s + 1`
earns the gross return `q_s/q_{s+1}`, the same for every maturity `t`. -/
theorem ts_holding_return {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (s t : ℕ) :
    (q t / q (s + 1)) / (q t / q s) = tsGross q s := by
  unfold tsGross
  field_simp [(hq t).ne', (hq s).ne', (hq (s + 1)).ne']

/-- LS, p. 395: at time 0 the one-period return is `q₀/q₁` for bonds of all maturities. -/
theorem ts_holding_return_zero {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) :
    (q t / q 1) / (q t / q 0) = q 0 / q 1 :=
  ts_holding_return hq 0 t

/-- LS, p. 416: when `q_{t+1} = βq_t` for all `t` (a steady state), the yield curve is flat:
`r_{t,t+s} = −log β` for every `t` and every maturity `s ≥ 1`. -/
theorem ts_flat_yield_curve {q : ℕ → ℝ} {β : ℝ} (hstep : ∀ t, q (t + 1) = β * q t)
    (hq : ∀ t, 0 < q t) (t : ℕ) {s : ℕ} (hs : s ≠ 0) : tsLongRate q t s = -Real.log β := by
  have hr : ∀ i, tsRate q i = -Real.log β := by
    intro i
    unfold tsRate tsGross
    rw [hstep i, div_mul_cancel_right₀ (hq i).ne', Real.log_inv]
  unfold tsLongRate
  simp only [hr, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- LS, p. 416: with `q_t = βᵗc_t^{−γ}` (CRRA, no consumption tax, `µ = 1`) and positive
consumption, the one-period rate is `r_{t,t+1} = −log(β(c_{t+1}/c_t)^{−γ})`. -/
theorem ts_crra_rate {β γ : ℝ} {c : ℕ → ℝ} (hβ : 0 < β) (hc : ∀ t, 0 < c t) (t : ℕ) :
    tsRate (fun s => β ^ s * c s ^ (-γ)) t = -Real.log (β * (c (t + 1) / c t) ^ (-γ)) := by
  unfold tsRate tsGross
  have h1 : 0 < c t ^ (-γ) := Real.rpow_pos_of_pos (hc t) _
  have h2 : 0 < c (t + 1) ^ (-γ) := Real.rpow_pos_of_pos (hc (t + 1)) _
  have hb : 0 < β ^ t := pow_pos hβ t
  rw [← Real.log_inv, Real.div_rpow (hc (t + 1)).le (hc t).le]
  congr 1
  beta_reduce
  rw [pow_succ]
  field_simp

end LS.FiscalPoliciesGrowth
