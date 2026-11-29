import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import EulerTransversality
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import AKMMFiscalPolicy
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The sequential government budget constraint (LS §11.4, pp. 395–399)

Given positive time-0 prices `q_t`, tax collections `T_t` and purchases `g_t` with a summable
present value of surpluses, we define government debt
`B_t = ∑_{s>t} (q_s/q_t)(T_s − g_s)` (11.4.3) and prove:

* the time-0 deficit equals the present value of future surpluses under (11.4.1)
  (`eq_11_4_1_deficit`), and (11.4.2) holds at `t = 0` with `B_{−1} = 0` (`footnote_5`);
* the period-by-period budget constraints (11.4.2) and (11.4.4) (`eq_11_4_2`, `eq_11_4_4`);
* the finite-horizon representation
  `B_t = ∑_{s=t+1}^{t+n} (q_s/q_t)(T_s − g_s) + (q_{t+n}/q_t)B_{t+n}`
  (`gd_finite_horizon`) and the no-Ponzi condition `q_T B_T → 0`, with `q_T B_{T+1} → 0` when gross
  interest rates are bounded (`gd_no_ponzi`, `gd_no_ponzi_shift`);
* irrelevance of the maturity structure (§11.4.1): one-period debt and consols both satisfy
  (11.4.6) (`gd_one_period_value`, `gd_consol_value`), and for every payment stream with value
  `B_t` the one-period holding return is `R_{t,t+1}B_t`, so net returns `r_{t,t+1}B_t` do not
  depend on the maturity structure (`gd_holding_return`, `gd_net_return_independent`).

Departure: the book's no-Ponzi limit is `q_T B_{T+1} → 0`; it follows from `q_T B_T → 0` only
when the gross rates `q_T/q_{T+1}` are bounded, which we assume for that version.
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The present value at `t`, in time-`t` goods, of payments `x_s` for `s > t`:
`(q_t)⁻¹ ∑_{s ≥ t+1} q_s x_s` (LS, (11.4.3) and (11.4.5), pp. 396 and 398). -/
noncomputable def gdValue (q x : ℕ → ℝ) (t : ℕ) : ℝ :=
  (q t)⁻¹ * ∑' s, q (s + (t + 1)) * x (s + (t + 1))

/-- Government debt `B_t = ∑_{s>t} (q_s/q_t)(T_s − g_s)` (LS, (11.4.3), p. 396). -/
noncomputable def govDebt (q T g : ℕ → ℝ) (t : ℕ) : ℝ := gdValue q (fun s => T s - g s) t

/-- The one-step recursion behind (11.4.2): `q_t V_t = q_{t+1} x_{t+1} + q_{t+1} V_{t+1}`. -/
theorem gd_value_step {q x : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hs : Summable fun s => q s * x s)
    (t : ℕ) : q t * gdValue q x t = q (t + 1) * x (t + 1) + q (t + 1) * gdValue q x (t + 1) := by
  unfold gdValue
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hq t).ne', mul_inv_cancel₀ (hq (t + 1)).ne',
    one_mul, one_mul]
  have h1 : Summable fun s => q (s + (t + 1)) * x (s + (t + 1)) :=
    (summable_nat_add_iff (t + 1)).mpr hs
  rw [h1.tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  refine tsum_congr fun s => ?_
  rw [show s + 1 + (t + 1) = s + (t + 1 + 1) by ring]

/-- LS, p. 396: under (11.4.1), `∑ q_t(g_t − T_t) = 0`, the time-0 deficit `g₀ − T₀` equals the
present value `B₀` of future surpluses. -/
theorem eq_11_4_1_deficit {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (h411 : ∑' s, q s * (g s - T s) = 0) :
    g 0 - T 0 = govDebt q T g 0 := by
  have h0 : ∑' s, q s * (T s - g s) = 0 := by
    have : (fun s => q s * (T s - g s)) = fun s => -(q s * (g s - T s)) := by
      funext s
      ring
    rw [this, tsum_neg, h411, neg_zero]
  rw [hs.tsum_eq_zero_add] at h0
  unfold govDebt gdValue
  simp only [zero_add] at h0 ⊢
  have hq0 := (hq 0).ne'
  field_simp
  linarith

/-- LS, p. 396, footnote 5: with `B_{−1} = 0`, (11.4.2) also holds at `t = 0`:
`g₀ = T₀ + B₀`. -/
theorem footnote_5 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (h411 : ∑' s, q s * (g s - T s) = 0) :
    g 0 + 0 = T 0 + govDebt q T g 0 := by
  have := eq_11_4_1_deficit hq hs h411
  linarith

/-- **(11.4.2)** (LS, p. 396): `g_{t+1} + R_{t,t+1}B_t = T_{t+1} + B_{t+1}`, where
`R_{t,t+1} = q_t/q_{t+1}`. -/
theorem eq_11_4_2 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t : ℕ) :
    g (t + 1) + q t / q (t + 1) * govDebt q T g t = T (t + 1) + govDebt q T g (t + 1) := by
  have h := gd_value_step hq hs t
  unfold govDebt at h ⊢
  have hq1 := (hq (t + 1)).ne'
  rw [div_mul_eq_mul_div, h]
  field_simp
  ring

/-- **(11.4.4)** (LS, p. 397): `B_{t+1} − B_t = g_{t+1} − T_{t+1} + r_{t,t+1}B_t`, where
`r_{t,t+1} = R_{t,t+1} − 1`: the change in debt is the gross-of-interest deficit. -/
theorem eq_11_4_4 {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t : ℕ) :
    govDebt q T g (t + 1) - govDebt q T g t =
      g (t + 1) - T (t + 1) + (q t / q (t + 1) - 1) * govDebt q T g t := by
  have := eq_11_4_2 hq hs t
  linarith

/-- LS, p. 397: `B_t = ∑_{i<n} (q_{t+1+i}/q_t)(T_{t+1+i} − g_{t+1+i}) + (q_{t+n}/q_t)B_{t+n}`. -/
theorem gd_finite_horizon {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hs : Summable fun s => q s * (T s - g s)) (t n : ℕ) :
    govDebt q T g t = ∑ i ∈ range n, q (t + 1 + i) / q t * (T (t + 1 + i) - g (t + 1 + i))
      + q (t + n) / q t * govDebt q T g (t + n) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, zero_add, add_zero]
    rw [div_self (hq t).ne', one_mul]
  | succ n ih =>
    have h := gd_value_step hq hs (t + n)
    unfold govDebt at h ih ⊢
    rw [ih, sum_range_succ, show t + (n + 1) = t + n + 1 by ring,
      show t + 1 + n = t + n + 1 by ring]
    have hqt := (hq t).ne'
    have key : q (t + n) / q t * gdValue q (fun s => T s - g s) (t + n) =
        q (t + n + 1) / q t * (T (t + n + 1) - g (t + n + 1)) +
          q (t + n + 1) / q t * gdValue q (fun s => T s - g s) (t + n + 1) := by
      rw [div_mul_eq_mul_div, h]
      field_simp
    rw [key]
    ring

/-- LS, p. 397: `q_T B_T` is the tail `∑_{s>T} q_s(T_s − g_s)`. -/
theorem gd_qB_tail {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) (t : ℕ) :
    q t * govDebt q T g t = ∑' s, q (s + (t + 1)) * (T (s + (t + 1)) - g (s + (t + 1))) := by
  unfold govDebt gdValue
  rw [← mul_assoc, mul_inv_cancel₀ (hq t).ne', one_mul]

/-- LS, p. 397: the Arrow–Debreu budget enforces the no-Ponzi condition `q_T B_T → 0`. -/
theorem gd_no_ponzi {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) :
    Tendsto (fun t => q t * govDebt q T g t) atTop (𝓝 0) := by
  simp only [gd_qB_tail hq]
  have h := tendsto_sum_nat_add fun s => q s * (T s - g s)
  exact (h.comp (tendsto_add_atTop_nat 1)).congr fun t => rfl

/-- LS, p. 397: `lim_T q_T B_{T+1} = 0`, when the gross rates `q_T/q_{T+1}` are bounded. -/
theorem gd_no_ponzi_shift {q T g : ℕ → ℝ} (hq : ∀ t, 0 < q t) {M : ℝ}
    (hM : ∀ t, q t / q (t + 1) ≤ M) :
    Tendsto (fun t => q t * govDebt q T g (t + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun t => q (t + 1) * govDebt q T g (t + 1)) atTop (𝓝 0) :=
    (gd_no_ponzi (T := T) (g := g) hq).comp (tendsto_add_atTop_nat 1)
  have hb : ∀ t, |q t * govDebt q T g (t + 1)| ≤ M * |q (t + 1) * govDebt q T g (t + 1)| := by
    intro t
    have he : q t * govDebt q T g (t + 1) =
        q t / q (t + 1) * (q (t + 1) * govDebt q T g (t + 1)) := by
      field_simp [(hq (t + 1)).ne']
    rw [he, abs_mul, abs_of_pos (div_pos (hq t) (hq (t + 1)))]
    exact mul_le_mul_of_nonneg_right (hM t) (abs_nonneg _)
  have h2 : Tendsto (fun t => M * |q (t + 1) * govDebt q T g (t + 1)|) atTop (𝓝 0) := by
    simpa using h.abs.const_mul M
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun t => abs_nonneg _) hb h2)

/-- One-period debt (LS, §11.4.1, item 1, p. 398): the stream paying
`ξ̄ᵗ = (q_t/q_{t+1})B_t` at `t + 1` and nothing later. -/
noncomputable def gdOnePeriod (q : ℕ → ℝ) (B : ℝ) (t : ℕ) (s : ℕ) : ℝ :=
  if s = t + 1 then q t / q (t + 1) * B else 0

/-- LS, p. 398: one-period debt satisfies (11.4.6): its value at `t` is `B`. -/
theorem gd_one_period_value {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (B : ℝ) (t : ℕ) :
    gdValue q (gdOnePeriod q B t) t = B := by
  unfold gdValue gdOnePeriod
  rw [tsum_eq_single 0]
  · simp only [zero_add, ↓reduceIte]
    field_simp [(hq t).ne', (hq (t + 1)).ne']
  · intro s hs
    have : s + (t + 1) ≠ t + 1 := by omega
    simp only [this, ↓reduceIte, mul_zero]

/-- A consol (LS, §11.4.1, item 2, p. 398): a constant coupon `ξ̂ᵗ` at every `s > t` with
`ξ̂ᵗ ∑_{s>t} q_s/q_t = B`. -/
noncomputable def gdConsol (q : ℕ → ℝ) (B : ℝ) (t : ℕ) (_s : ℕ) : ℝ :=
  B / gdValue q (fun _ => 1) t

/-- LS, p. 398: consols satisfy (11.4.6), provided the annuity value `∑_{s>t} q_s/q_t` is
finite and positive. -/
theorem gd_consol_value {q : ℕ → ℝ} (hq : ∀ t, 0 < q t) (B : ℝ) (t : ℕ)
    (ha : Summable q) : gdValue q (gdConsol q B t) t = B := by
  have hpos : 0 < gdValue q (fun _ => 1) t := by
    unfold gdValue
    simp only [mul_one]
    have hsum : Summable fun s => q (s + (t + 1)) := (summable_nat_add_iff (t + 1)).mpr ha
    exact mul_pos (inv_pos.mpr (hq t)) (hsum.tsum_pos (fun s => (hq _).le) 0 (hq _))
  have : gdValue q (gdConsol q B t) t = B / gdValue q (fun _ => 1) t *
      gdValue q (fun _ => 1) t := by
    unfold gdConsol gdValue
    simp only [mul_one]
    rw [tsum_mul_right]
    ring
  rw [this, div_mul_cancel₀ _ hpos.ne']

/-- LS, p. 399: for any payment stream `ξ` of finite value with `V_t(ξ) = B_t`, the one-period
holding return — the payment at `t + 1` plus the value of the rest — is `R_{t,t+1}B_t`. -/
theorem gd_holding_return {q ξ : ℕ → ℝ} (hq : ∀ t, 0 < q t) (hs : Summable fun s => q s * ξ s)
    {B : ℝ} (t : ℕ) (hB : gdValue q ξ t = B) :
    ξ (t + 1) + gdValue q ξ (t + 1) = q t / q (t + 1) * B := by
  have h := gd_value_step hq hs t
  rw [hB] at h
  have hq1 := (hq (t + 1)).ne'
  field_simp
  linarith

/-- LS, p. 399: the net return `r_{t,t+1}B_t` on government debt is the same for every maturity
structure `ξ` satisfying (11.4.6). -/
theorem gd_net_return_independent {q ξ ζ : ℕ → ℝ} (hq : ∀ t, 0 < q t)
    (hξ : Summable fun s => q s * ξ s) (hζ : Summable fun s => q s * ζ s) (t : ℕ)
    (h : gdValue q ξ t = gdValue q ζ t) :
    ξ (t + 1) + gdValue q ξ (t + 1) - gdValue q ξ t =
      ζ (t + 1) + gdValue q ζ (t + 1) - gdValue q ζ t := by
  rw [gd_holding_return hq hξ t rfl, gd_holding_return hq hζ t rfl, h]

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The household: no-arbitrage, user cost and first-order conditions (LS §11.5, pp. 399–402)

* (11.5.1): the finite-horizon rearrangement of the budget (11.2.4) that collects capital terms
  (`eq_11_5_1_capital`, `eq_11_5_1`).
* (11.5.2): if the household's wealth is bounded above over all (finitely supported) capital
  plans, every arbitrage coefficient vanishes, `q_t/q_{t+1} = (1 − τ_{k,t+1})(η_{t+1} − δ) + 1`
  (`eq_11_5_2`); conversely, under (11.5.2) wealth does not depend on the capital plan
  (`hh_capital_indifferent`).
* (11.5.4): the user cost of capital (`eq_11_5_4`, `eq_11_5_4_rate`); (11.5.3): the terminal
  condition in terms of marginal utility (`eq_11_5_3`).
* (11.5.5a)/(11.5.6): in the consumption problem with wealth `W` and prices
  `p_t = q_t(1 + τ_{ct})`, an interior optimum has `βᵗu'(c_t) = μp_t` for one `μ`
  (`eq_11_5_5a`, `eq_11_5_6b`); conversely with concave `u` these conditions and a binding
  budget are sufficient (`hh_foc_sufficient`), with a log-utility instance (`hh_log_instance`).
* (11.5.5b): the labour condition, with equality in the interior and the inequality at the
  corner `n_t = 1` (`eq_11_5_5b_interior`, `eq_11_5_5b_corner`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **(11.2.3)** (LS, p. 393): eliminating gross investment `x_t` from (11.2.2a)–(11.2.2b),
`g_t + c_t + x_t ≤ F(k_t, n_t)` with `k_{t+1} = (1 − δ)k_t + x_t` is
`g_t + c_t + k_{t+1} ≤ F(k_t, n_t) + (1 − δ)k_t`. -/
theorem eq_11_2_3 {δ g c x k k1 Fkn : ℝ} (hx : k1 = (1 - δ) * k + x) :
    g + c + x ≤ Fkn ↔ g + c + k1 ≤ Fkn + (1 - δ) * k := by
  rw [hx]
  constructor <;> intro h <;> linarith

/-- The time-`t` gross value of a unit of capital, `[(1 − τ_{kt})(η_t − δ) + 1]q_t`
(LS, (11.5.1), p. 399). -/
def hhGross (δ : ℝ) (q τk η : ℕ → ℝ) (t : ℕ) : ℝ := ((1 - τk t) * (η t - δ) + 1) * q t

/-- **(11.5.1)**, capital terms (LS, p. 399): over dates `0, …, T`, the after-tax rentals plus
undepreciated capital minus purchases of capital equal
`[(1 − τ_{k0})(η₀ − δ) + 1]q₀k₀ + ∑_{t=1}^{T} ([(1 − τ_{kt})(η_t − δ) + 1]q_t − q_{t−1})k_t`
`− q_T k_{T+1}`. -/
theorem eq_11_5_1_capital (δ : ℝ) (q τk η k : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), q t * (η t * k t - τk t * (η t - δ) * k t - (k (t + 1) - (1 - δ) * k t))
      = hhGross δ q τk η 0 * k 0 + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1)
        - q T * k (T + 1) := by
  induction T with
  | zero => simp [hhGross]; ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    unfold hhGross
    ring

/-- **(11.5.1)** (LS, p. 399): the household budget (11.2.4) over dates `0, …, T`, rearranged:
income minus spending equals labour income minus lump-sum taxes minus consumption spending plus
the capital terms of `eq_11_5_1_capital`. -/
theorem eq_11_5_1 (δ : ℝ) (q τc τk τn τh η w c n k : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range (T + 1), q t * (η t * k t - τk t * (η t - δ) * k t + (1 - τn t) * w t * n t
        - τh t)
      - ∑ t ∈ range (T + 1), q t * ((1 + τc t) * c t + (k (t + 1) - (1 - δ) * k t))
      = ∑ t ∈ range (T + 1), q t * (1 - τn t) * w t * n t - ∑ t ∈ range (T + 1), q t * τh t
        - ∑ t ∈ range (T + 1), q t * (1 + τc t) * c t
        + (hhGross δ q τk η 0 * k 0
          + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1) - q T * k (T + 1)) := by
  rw [← eq_11_5_1_capital]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring

/-- The capital part of the household's wealth from a capital plan `k` over `0, …, T`
(LS, (11.5.1), p. 399). -/
def hhCapitalWealth (δ : ℝ) (q τk η k : ℕ → ℝ) (T : ℕ) : ℝ :=
  hhGross δ q τk η 0 * k 0 + ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1)
    - q T * k (T + 1)

/-- **(11.5.2)** (LS, p. 400): if the right side of (11.5.1) is bounded above over all capital
plans (with `k₀` given), then `q_t = [(1 − τ_{k,t+1})(η_{t+1} − δ) + 1]q_{t+1}` for all `t`:
otherwise buying (or short-selling) capital at one date is an arbitrage. -/
theorem eq_11_5_2 {δ : ℝ} {q τk η : ℕ → ℝ} {k₀ M : ℝ}
    (hbdd : ∀ (k : ℕ → ℝ) (T : ℕ), k 0 = k₀ → hhCapitalWealth δ q τk η k T ≤ M) (t : ℕ) :
    q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1) := by
  set a := hhGross δ q τk η (t + 1) - q t with ha
  by_contra hne
  have ha0 : a ≠ 0 := by
    intro h
    apply hne
    rw [ha, hhGross] at h
    linarith
  set x := (M + 1 - hhGross δ q τk η 0 * k₀) / a
  let k : ℕ → ℝ := fun s => if s = 0 then k₀ else if s = t + 1 then x else 0
  have h := hbdd k (t + 1) (by simp [k])
  unfold hhCapitalWealth at h
  have hsum : ∑ s ∈ range (t + 1), (hhGross δ q τk η (s + 1) - q s) * k (s + 1) = a * x := by
    rw [sum_eq_single t]
    · simp [k, ha]
    · intro s _ hs
      have : s + 1 ≠ t + 1 := by omega
      simp only [k, Nat.add_one_ne_zero, this, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (mem_range.mpr (Nat.lt_succ_self t)) h
  have hk0 : k 0 = k₀ := by simp [k]
  have hkT : k (t + 1 + 1) = 0 := by simp [k]
  rw [hsum, hk0, hkT, mul_zero, sub_zero] at h
  have : a * x = M + 1 - hhGross δ q τk η 0 * k₀ := by
    simp only [x]
    field_simp
  linarith

/-- LS, p. 402: under the no-arbitrage conditions (11.5.2), wealth does not depend on the
capital plan: only the initial value `[(1 − τ_{k0})(η₀ − δ) + 1]q₀k₀` and the terminal term
remain, so "households are indifferent about how much capital they hold". -/
theorem hh_capital_indifferent {δ : ℝ} {q τk η : ℕ → ℝ}
    (hna : ∀ t, q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1)) (k : ℕ → ℝ)
    (T : ℕ) : hhCapitalWealth δ q τk η k T = hhGross δ q τk η 0 * k 0 - q T * k (T + 1) := by
  unfold hhCapitalWealth
  have : ∑ t ∈ range T, (hhGross δ q τk η (t + 1) - q t) * k (t + 1) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    rw [hhGross, ← hna t, sub_self, zero_mul]
  rw [this, add_zero]

/-- **(11.5.4)** (LS, p. 401): with `τ_{k,t+1} ≠ 1`, the no-arbitrage condition (11.5.2) is
equivalent to the user-cost formula `η_{t+1} = δ + (1 − τ_{k,t+1})⁻¹(q_t/q_{t+1} − 1)`. -/
theorem eq_11_5_4 {δ qt qt1 τk1 η1 : ℝ} (hq : 0 < qt1) (hτ : τk1 ≠ 1) :
    qt / qt1 = (1 - τk1) * (η1 - δ) + 1 ↔ η1 = δ + 1 / (1 - τk1) * (qt / qt1 - 1) := by
  have h1 : 1 - τk1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  constructor
  · intro h
    rw [h]
    field_simp
    ring
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 401: in terms of the net rate `r_{t,t+1} = q_t/q_{t+1} − 1`, the user cost is
`η_{t+1} = δ + r_{t,t+1}/(1 − τ_{k,t+1})`. -/
theorem eq_11_5_4_rate {δ qt qt1 τk1 η1 : ℝ} (hq : 0 < qt1) (hτ : τk1 ≠ 1)
    (h : qt / qt1 = (1 - τk1) * (η1 - δ) + 1) : η1 = δ + (qt / qt1 - 1) / (1 - τk1) := by
  rw [(eq_11_5_4 hq hτ).mp h]
  ring

/-- **(11.5.3)** (LS, p. 401): with `μq_T = β^T U_{1T}/(1 + τ_{cT})` and `μ > 0` (11.5.5a), the
terminal condition `lim q_T k_{T+1} = 0` is `lim β^T U_{1T}/(1 + τ_{cT}) k_{T+1} = 0`. -/
theorem eq_11_5_3 {β μ : ℝ} {q U1 τc k : ℕ → ℝ} (hμ : 0 < μ)
    (hq : ∀ T, μ * q T = β ^ T * U1 T / (1 + τc T)) :
    Tendsto (fun T => q T * k (T + 1)) atTop (𝓝 0) ↔
      Tendsto (fun T => β ^ T * U1 T / (1 + τc T) * k (T + 1)) atTop (𝓝 0) := by
  have he : (fun T => β ^ T * U1 T / (1 + τc T) * k (T + 1)) =
      fun T => μ * (q T * k (T + 1)) := by
    funext T
    rw [← hq T, mul_assoc]
  rw [he]
  constructor
  · intro h
    simpa using h.const_mul μ
  · intro h
    have := h.const_mul μ⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at this
    exact this

/-- The consumption problem left to the household once (11.5.2) holds (LS, §11.5.3, p. 402):
`c` is feasible (values in `S`, budget `∑ p_t c_t ≤ W` with `p_t = q_t(1 + τ_{ct})`), has a
summable utility, and no feasible `c'` does better. -/
def HHOptimal (β : ℝ) (u : ℝ → ℝ) (p : ℕ → ℝ) (W : ℝ) (S : Set ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ t, c t ∈ S) ∧ Summable (fun t => p t * c t) ∧ ∑' t, p t * c t ≤ W ∧
    Summable (fun t => β ^ t * u (c t)) ∧
    ∀ c' : ℕ → ℝ, (∀ t, c' t ∈ S) → Summable (fun t => p t * c' t) → ∑' t, p t * c' t ≤ W →
      Summable (fun t => β ^ t * u (c' t)) → ∑' t, β ^ t * u (c' t) ≤ ∑' t, β ^ t * u (c t)

/-- **(11.5.5a)** (LS, p. 402): at an optimum interior to `S`, `βᵗu'(c_t)/p_t` is the same at
every date: `βᵗu'(c_t) = μp_t` with `μ = u'(c₀)/p₀`. Proof: shift consumption between dates 0
and `t` along the budget line. -/
theorem eq_11_5_5a {β : ℝ} {u du : ℝ → ℝ} {p : ℕ → ℝ} {W : ℝ} {S : Set ℝ} {c : ℕ → ℝ}
    (hopt : HHOptimal β u p W S c) (hp : ∀ t, 0 < p t) (hS : ∀ t, S ∈ 𝓝 (c t))
    (hd : ∀ t, HasDerivAt u (du (c t)) (c t)) (t : ℕ) :
    β ^ t * du (c t) = du (c 0) / p 0 * p t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · field_simp [(hp 0).ne']
  have ht0 : t ≠ 0 := ht.ne'
  obtain ⟨hcS, hsp, hW, hsu, hbest⟩ := hopt
  -- the perturbed plan
  let c' : ℝ → ℕ → ℝ := fun ε s =>
    c s + (if s = 0 then ε / p 0 else 0) - (if s = t then ε / p t else 0)
  let g : ℝ → ℝ := fun ε => (u (c 0 + ε / p 0) - u (c 0)) + β ^ t * (u (c t - ε / p t) - u (c t))
  have hc'0 : ∀ ε, c' ε 0 = c 0 + ε / p 0 := by intro ε; simp [c', Ne.symm ht0]
  have hc't : ∀ ε, c' ε t = c t - ε / p t := by intro ε; simp [c', ht0]
  have hc'o : ∀ ε s, s ≠ 0 → s ≠ t → c' ε s = c s := by intro ε s h0 h1; simp [c', h0, h1]
  -- utility of the perturbed plan
  have hutil : ∀ ε, HasSum (fun s => β ^ s * u (c' ε s)) (∑' s, β ^ s * u (c s) + g ε) := by
    intro ε
    have h1 := hsu.hasSum.add ((hasSum_ite_eq 0 (u (c 0 + ε / p 0) - u (c 0))).add
      (hasSum_ite_eq t (β ^ t * (u (c t - ε / p t) - u (c t)))))
    convert h1 using 1
    · funext s
      by_cases h0 : s = 0
      · subst h0
        simp [hc'0, Ne.symm ht0]
      · by_cases h1 : s = t
        · subst h1
          simp [hc't, h0]
          ring
        · simp [hc'o ε s h0 h1, h0, h1]
  have hbudget : ∀ ε, HasSum (fun s => p s * c' ε s) (∑' s, p s * c s) := by
    intro ε
    have h1 := hsp.hasSum.add ((hasSum_ite_eq 0 ε).sub (hasSum_ite_eq t ε))
    rw [sub_self, add_zero] at h1
    · convert h1 using 1
      funext s
      simp only [c']
      by_cases h0 : s = 0
      · subst h0
        simp [Ne.symm ht0]
        field_simp [(hp 0).ne']
      · by_cases h1 : s = t
        · subst h1
          simp [h0]
          field_simp [(hp s).ne']
          ring
        · simp [h0, h1]
  -- g has a local maximum at 0
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s, c' ε s ∈ S := by
    have e0 : ∀ᶠ ε in 𝓝 (0 : ℝ), c 0 + ε / p 0 ∈ S := by
      have hc : Continuous fun ε : ℝ => c 0 + ε / p 0 := by fun_prop
      have := hc.tendsto 0
      simp only [zero_div, add_zero] at this
      exact this (hS 0)
    have et : ∀ᶠ ε in 𝓝 (0 : ℝ), c t - ε / p t ∈ S := by
      have hc : Continuous fun ε : ℝ => c t - ε / p t := by fun_prop
      have := hc.tendsto 0
      simp only [zero_div, sub_zero] at this
      exact this (hS t)
    filter_upwards [e0, et] with ε h0 h1 s
    by_cases hs0 : s = 0
    · subst hs0
      rw [hc'0]
      exact h0
    · by_cases hst : s = t
      · subst hst
        rw [hc't]
        exact h1
      · rw [hc'o ε s hs0 hst]
        exact hcS s
  have hmax : IsLocalMax g 0 := by
    filter_upwards [hmem] with ε hε
    have hle := hbest (c' ε) hε (hbudget ε).summable (by rw [(hbudget ε).tsum_eq]; exact hW)
      (hutil ε).summable
    rw [(hutil ε).tsum_eq] at hle
    have : g 0 = 0 := by simp [g]
    linarith
  have hg : HasDerivAt g (du (c 0) * (1 / p 0) + β ^ t * (du (c t) * (-(1 / p t)))) 0 := by
    have h0 : HasDerivAt (fun ε : ℝ => c 0 + ε / p 0) (1 / p 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (p 0)).const_add (c 0)
    have h1 : HasDerivAt (fun ε : ℝ => c t - ε / p t) (-(1 / p t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (p t)).const_sub (c t)
    have hu0 : HasDerivAt u (du (c 0)) (c 0 + 0 / p 0) := by simpa using hd 0
    have hut : HasDerivAt u (du (c t)) (c t - 0 / p t) := by simpa using hd t
    exact (((hu0.comp 0 h0).sub_const (u (c 0))).add
      (((hut.comp 0 h1).sub_const (u (c t))).const_mul (β ^ t)))
  have := hmax.hasDerivAt_eq_zero hg
  have hpt := (hp t).ne'
  have hp0 := (hp 0).ne'
  field_simp at this ⊢
  linarith

/-- **(11.5.6b)** (LS, p. 402): with `p_t = q_t(1 + τ_{ct})` and the numeraire chosen so that
`μ = 1`, (11.5.5a) gives `q_t = βᵗu'(c_t)/(1 + τ_{ct})`. -/
theorem eq_11_5_6b {β μ qt τct dut : ℝ} (ht : 0 < 1 + τct) (h : β * dut = μ * (qt * (1 + τct)))
    (hμ : μ = 1) : qt = β * dut / (1 + τct) := by
  rw [h, hμ, one_mul]
  field_simp

/-- LS, p. 402: the first-order conditions (11.5.5a) with `μ ≥ 0` and a binding budget are
sufficient for optimality when `u` is concave on `S`. -/
theorem hh_foc_sufficient {β μ : ℝ} {u du : ℝ → ℝ} {p : ℕ → ℝ} {W : ℝ} {S : Set ℝ}
    {c : ℕ → ℝ} (hu : ConcaveOn ℝ S u) (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hcS : ∀ t, c t ∈ S)
    (hd : ∀ t, HasDerivAt u (du (c t)) (c t)) (hfoc : ∀ t, β ^ t * du (c t) = μ * p t)
    (hsp : Summable fun t => p t * c t) (hbind : ∑' t, p t * c t = W)
    (hsu : Summable fun t => β ^ t * u (c t)) : HHOptimal β u p W S c := by
  refine ⟨hcS, hsp, hbind.le, hsu, fun c' hc'S hsp' hW' hsu' => ?_⟩
  have hpt : ∀ t, β ^ t * u (c' t) ≤ β ^ t * u (c t) + μ * (p t * c' t - p t * c t) := by
    intro t
    have h := DPExtensions.EulerTransversality.concave_tangent hu (hcS t) (hc'S t) (hd t)
    have hb : 0 ≤ β ^ t := pow_nonneg hβ t
    calc β ^ t * u (c' t) ≤ β ^ t * (u (c t) + du (c t) * (c' t - c t)) :=
          mul_le_mul_of_nonneg_left h hb
      _ = β ^ t * u (c t) + β ^ t * du (c t) * (c' t - c t) := by ring
      _ = β ^ t * u (c t) + μ * (p t * c' t - p t * c t) := by rw [hfoc t]; ring
  have hsr : Summable fun t => β ^ t * u (c t) + μ * (p t * c' t - p t * c t) :=
    hsu.add ((hsp'.sub hsp).mul_left μ)
  calc ∑' t, β ^ t * u (c' t) ≤ ∑' t, (β ^ t * u (c t) + μ * (p t * c' t - p t * c t)) :=
        hsu'.tsum_le_tsum hpt hsr
    _ = ∑' t, β ^ t * u (c t) + μ * (∑' t, p t * c' t - ∑' t, p t * c t) := by
        rw [hsu.tsum_add ((hsp'.sub hsp).mul_left μ), tsum_mul_left, hsp'.tsum_sub hsp]
    _ ≤ ∑' t, β ^ t * u (c t) := by
        have : ∑' t, p t * c' t - ∑' t, p t * c t ≤ 0 := by rw [hbind]; linarith
        nlinarith

/-- A non-vacuous instance (LS, §11.5.3): with `u = log`, `p_t = βᵗ` and `W = ∑βᵗ`, constant
consumption `c_t = 1` is optimal. -/
theorem hh_log_instance {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    HHOptimal β Real.log (fun t => β ^ t) (∑' t, β ^ t) (Set.Ioi 0) (fun _ => 1) := by
  have hs : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0.le hβ1
  refine hh_foc_sufficient (μ := 1) (du := fun x => x⁻¹) (StrictConcaveOn.concaveOn
    strictConcaveOn_log_Ioi) hβ0.le zero_le_one (fun _ => Set.mem_Ioi.mpr one_pos)
    (fun _ => by simpa using Real.hasDerivAt_log one_ne_zero) (fun t => by simp)
    (by simpa using hs) (by simp) (by simp)

/-- **(11.5.5b)**, interior case (LS, p. 402): if `n ↦ U(c_t + a(n − n_t), 1 − n)`, with
`a = w_t(1 − τ_{nt})/(1 + τ_{ct})` the after-tax consumption value of an hour, is maximised on
`[0, 1]` at `n_t ∈ (0, 1)` and has derivative `aU₁ − U₂` there, then `U₂ = aU₁`; with (11.5.5a)
this is `βᵗU_{2t} = μq_t w_t(1 − τ_{nt})`. -/
theorem eq_11_5_5b_interior {ψ : ℝ → ℝ} {n a U1 U2 : ℝ} (hn0 : 0 < n) (hn1 : n < 1)
    (hmax : IsMaxOn ψ (Set.Icc 0 1) n) (hd : HasDerivAt ψ (a * U1 - U2) n) : U2 = a * U1 := by
  have hloc : IsLocalMax ψ n :=
    hmax.isLocalMax (Icc_mem_nhds hn0 hn1)
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- **(11.5.5b)**, corner case (LS, p. 402): at `n_t = 1` the condition is the inequality
`U₂ ≤ aU₁`. -/
theorem eq_11_5_5b_corner {ψ : ℝ → ℝ} {a U1 U2 : ℝ} (hmax : IsMaxOn ψ (Set.Icc 0 1) 1)
    (hd : HasDerivAt ψ (a * U1 - U2) 1) : U2 ≤ a * U1 := by
  have hloc : IsLocalMaxOn ψ (Set.Icc 0 1) 1 := hmax.isLocalMaxOn
  have hseg : segment ℝ (1 : ℝ) (1 + -1) ⊆ Set.Icc 0 1 := by
    rw [add_neg_cancel, segment_symm, segment_eq_Icc zero_le_one]
  have hy := mem_posTangentConeAt_of_segment_subset hseg
  have h := hloc.hasFDerivWithinAt_nonpos (hd.hasDerivWithinAt.hasFDerivWithinAt) hy
  simp at h
  linarith

/-- **(11.5.5b)** combined with (11.5.5a) (LS, p. 402): `βᵗU_{2t} ≤ μq_t w_t(1 − τ_{nt})`. -/
theorem eq_11_5_5b {β μ q w τc τn U1 U2 : ℝ} (hτc : 0 < 1 + τc) (hβ : 0 ≤ β)
    (h5a : β * U1 = μ * q * (1 + τc)) (hle : U2 ≤ w * (1 - τn) / (1 + τc) * U1) :
    β * U2 ≤ μ * q * w * (1 - τn) := by
  have h := mul_le_mul_of_nonneg_left hle hβ
  have : β * (w * (1 - τn) / (1 + τc) * U1) = μ * q * w * (1 - τn) := by
    rw [show β * (w * (1 - τn) / (1 + τc) * U1) = w * (1 - τn) / (1 + τc) * (β * U1) by ring,
      h5a]
    field_simp
  linarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The firm (LS §11.5.5, p. 403, and §11.6.1, p. 404)

For a linearly homogeneous production function `F(k, n)`, differentiable at `(k, n)` with
derivative `L` (so `F_k = L(1, 0)`, `F_n = L(0, 1)`):

* Euler's theorem `F(k, n) = F_k k + F_n n` (`firm_euler`), hence the firm's present value is
  `∑ q_t[(F_{kt} − η_t)k_t + (F_{nt} − w_t)n_t]` (`firm_value`);
* the firm's first-order and zero-profit conditions (11.5.7): at a profit maximum `η = F_k`,
  `w = F_n`, and profits are zero (`eq_11_5_7`, `firm_zero_profit`);
* with `f(k) = F(k, 1)`: `F_k(k, 1) = f'(k)` and `F_n(k, 1) = f(k) − f'(k)k` (`firm_intensive`);
* the intensive form `F(k, n) = nf(k/n)` and its partials `F_k = f'(k/n)`,
  `F_n = f(k/n) − (k/n)f'(k/n)` (`firm_intensive_form`, `firm_partial_k`, `firm_partial_n`),
  used in §11.11 and §11.12.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- Linear homogeneity of `F` (LS, p. 392): `F(λk, λn) = λF(k, n)` for `λ > 0`. -/
def FirmHomogeneous (F : ℝ × ℝ → ℝ) : Prop := ∀ (lam : ℝ) (x : ℝ × ℝ), 0 < lam →
  F (lam • x) = lam * F x

/-- **Euler's theorem** (LS, p. 403): a linearly homogeneous `F` differentiable at `x = (k, n)`
satisfies `F(k, n) = F_k k + F_n n`. -/
theorem firm_euler {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) : F x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
  have h1 : HasDerivAt (fun lam : ℝ => F (lam • x)) (L x) 1 := by
    have hl : HasDerivAt (fun lam : ℝ => lam • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hd' : HasFDerivAt F L ((1 : ℝ) • x) := by simpa using hd
    exact hd'.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun lam : ℝ => F (lam • x)) (F x) 1 := by
    have h3 : HasDerivAt (fun lam : ℝ => lam * F x) (F x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (F x)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with lam hlam
    exact hF lam x hlam
  have hx : L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
    have : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [← hx]
  exact h2.unique h1

/-- LS, p. 403: by Euler's theorem the firm's period-`t` profit is
`(F_{kt} − η_t)k_t + (F_{nt} − w_t)n_t`. -/
theorem firm_value {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) (η w : ℝ) :
    F x - w * x.2 - η * x.1 = (L (1, 0) - η) * x.1 + (L (0, 1) - w) * x.2 := by
  rw [firm_euler hF hd]
  ring

/-- **(11.5.7)** (LS, p. 403): at an (unconstrained local) profit maximum, `η = F_k` and
`w = F_n`. -/
theorem eq_11_5_7 {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (hd : HasFDerivAt F L x)
    {η w : ℝ} (hmax : IsLocalMax (fun y : ℝ × ℝ => F y - η * y.1 - w * y.2) x) :
    η = L (1, 0) ∧ w = L (0, 1) := by
  have hπ : HasFDerivAt (fun y : ℝ × ℝ => F y - η * y.1 - w * y.2)
      (L - η • ContinuousLinearMap.fst ℝ ℝ ℝ - w • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_smul η
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_smul w
    exact (hd.sub h1).sub h2
  have h0 := hmax.hasFDerivAt_eq_zero hπ
  have e1 := congrArg (fun l => l ((1 : ℝ), (0 : ℝ))) h0
  have e2 := congrArg (fun l => l ((0 : ℝ), (1 : ℝ))) h0
  simp at e1 e2
  constructor <;> linarith

/-- LS, p. 403: with `η = F_k`, `w = F_n` and constant returns, the firm earns zero profit. -/
theorem firm_zero_profit {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ}
    {x : ℝ × ℝ} (hd : HasFDerivAt F L x) : F x - L (0, 1) * x.2 - L (1, 0) * x.1 = 0 := by
  rw [firm_value hF hd]
  ring

/-- LS, p. 404: with `f(k) = F(k, 1)`, `F_k(k, 1) = f'(k)` and `F_n(k, 1) = f(k) − f'(k)k`. -/
theorem firm_intensive {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {L : ℝ × ℝ →L[ℝ] ℝ} {k : ℝ}
    (hd : HasFDerivAt F L (k, 1)) :
    HasDerivAt (fun k' => F (k', 1)) (L (1, 0)) k ∧ L (0, 1) = F (k, 1) - L (1, 0) * k := by
  constructor
  · have hl : HasDerivAt (fun k' : ℝ => (k', (1 : ℝ))) ((1 : ℝ), (0 : ℝ)) k :=
      (hasDerivAt_id k).prodMk (hasDerivAt_const k 1)
    exact hd.comp_hasDerivAt k hl
  · have := firm_euler hF hd
    simp only [mul_one] at this
    linarith

/-- LS, p. 431: the intensive form `F(k, n) = n f(k/n)` for `n > 0`, `f(k) = F(k, 1)`. -/
theorem firm_intensive_form {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {k n : ℝ} (hn : 0 < n) :
    F (k, n) = n * F (k / n, 1) := by
  rw [← hF n (k / n, 1) hn]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one]
  rw [mul_div_cancel₀ k hn.ne']

/-- LS, p. 431: `F_k(k, n) = f'(k/n)` for `n > 0`, where `f(k) = F(k, 1)` has derivative
`f'(k/n)` at `k/n`. -/
theorem firm_partial_k {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {f' : ℝ} {k n : ℝ} (hn : 0 < n)
    (hf : HasDerivAt (fun x => F (x, 1)) f' (k / n)) :
    HasDerivAt (fun x => F (x, n)) f' k := by
  have h1 : HasDerivAt (fun x => n * F (x / n, 1)) f' k := by
    have hd : HasDerivAt (fun x : ℝ => x / n) (1 / n) k := by
      simpa using (hasDerivAt_id k).div_const n
    have := (hf.comp k hd).const_mul n
    exact this.congr_deriv (by field_simp)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact firm_intensive_form hF hn

/-- LS, p. 431: `F_n(k, n) = f(k/n) − (k/n)f'(k/n)` for `n > 0`. -/
theorem firm_partial_n {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {f' : ℝ} {k n : ℝ} (hn : 0 < n)
    (hf : HasDerivAt (fun x => F (x, 1)) f' (k / n)) :
    HasDerivAt (fun m => F (k, m)) (F (k / n, 1) - k / n * f') n := by
  have hd : HasDerivAt (fun m : ℝ => k / m) (-(k / n ^ 2)) n := by
    have := (hasDerivAt_inv hn.ne').const_mul k
    convert this using 1
    · funext m
      rw [div_eq_mul_inv]
    · ring
  have h1 : HasDerivAt (fun m => m * F (k / m, 1)) (F (k / n, 1) - k / n * f') n := by
    have := (hasDerivAt_id n).mul (hf.comp n hd)
    exact this.congr_deriv (by simp only [id, Function.comp_apply]; field_simp; ring)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hn] with m hm
  exact firm_intensive_form hF hm

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Computing equilibria with inelastic labour (LS §11.6, pp. 403–408)

With `U(c, 1 − n) = u(c)`, `n = 1` and `f(k) = F(k, 1)`:

* the equilibrium Euler equation (11.6.2)/(11.6.3) follows from (11.5.2), (11.5.6b), (11.5.7)
  and feasibility (11.6.1), and conversely (11.6.3) gives back the no-arbitrage condition
  (`eq_11_6_2`, `eq_11_6_3`, `eq_11_6_3_converse`);
* the price and return formulas (11.6.8b)–(11.6.8h) (`eq_11_6_8e`, `eq_11_6_8f`, `eq_11_6_8g`,
  `eq_11_6_8h`, `eq_11_6_8h_inv`) and the CRRA consumption-growth formula (11.6.9) for every
  `γ > 0` (`eq_11_6_9`);
* the steady state: `H(k, k, k, z, z) = 0` iff `δ + ρ/(1 − τ_k) = f'(k)` (11.6.6)–(11.6.7)
  (`eq_11_6_6_iff`, `eq_11_6_7`), independent of `g` and `τ_c`; uniqueness for strictly
  decreasing `f'` (`eq_ss_unique`); the augmented golden rule (`eq_golden_rule`); the steady
  state `R̄ = 1 + ρ` (11.6.10) (`eq_11_6_10`);
* for `f(k) = k^α` the steady state exists, is `k̄ = (α(1 − τ_k)/(ρ + δ(1 − τ_k)))^{1/(1−α)}`
  (AKMM's `lrRatio`) and is strictly decreasing in `τ_k` (`eq_cd_steady_state`,
  `eq_cd_steady_unique`, `eq_cd_steady_antitone`).

The book states (11.6.9) for `γ ≥ 1`; it holds for every `γ > 0`.
-/

namespace LS.FiscalPoliciesGrowth

/-- Consumption from feasibility (11.6.1)/(11.6.8a) (LS, pp. 404 and 407):
`c_t = f(k_t) + (1 − δ)k_t − g_t − k_{t+1}`. -/
def eqCons (f : ℝ → ℝ) (δ kt gt kt1 : ℝ) : ℝ := f kt + (1 - δ) * kt - gt - kt1

/-- The after-tax gross return on capital, `(1 − τ_k)(f'(k) − δ) + 1` (LS, (11.6.2), p. 404). -/
def eqGrossCap (f' : ℝ → ℝ) (δ τk k : ℝ) : ℝ := (1 - τk) * (f' k - δ) + 1

/-- `R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})·[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]`
(LS, (11.6.8e), p. 407). -/
noncomputable def eqRbar (f' : ℝ → ℝ) (δ τct τct1 τkt1 kt1 : ℝ) : ℝ :=
  (1 + τct) / (1 + τct1) * eqGrossCap f' δ τkt1 kt1

/-- The function `H(k_t, k_{t+1}, k_{t+2}; z_t, z_{t+1})` of (11.6.4) (LS, p. 405), the left
side of (11.6.2), with `z = (g, τ_k, τ_c)`. -/
noncomputable def eqH (β δ : ℝ) (f f' du : ℝ → ℝ) (kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ) : ℝ :=
  du (eqCons f δ kt gt kt1) / (1 + τct)
    - β * (du (eqCons f δ kt1 gt1 kt2) / (1 + τct1)) * eqGrossCap f' δ τkt1 kt1

/-- **(11.6.2)** (LS, p. 404): substituting (11.5.6b) `q_t = βᵗu'(c_t)/(1 + τ_{ct})`, (11.5.7)
`η_t = f'(k_t)` and (11.6.1) into the no-arbitrage condition (11.5.2) gives
`H(k_t, k_{t+1}, k_{t+2}; z_t, z_{t+1}) = 0`. -/
theorem eq_11_6_2 {β δ : ℝ} {f f' du : ℝ → ℝ} {q k g τc τk η : ℕ → ℝ} (hβ : 0 < β)
    (hq : ∀ t, q t = β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t))
    (hη : ∀ t, η t = f' (k t))
    (hna : ∀ t, q t = ((1 - τk (t + 1)) * (η (t + 1) - δ) + 1) * q (t + 1)) (t : ℕ) :
    eqH β δ f f' du (k t) (k (t + 1)) (k (t + 2)) (g t) (τc t) (g (t + 1)) (τk (t + 1))
      (τc (t + 1)) = 0 := by
  have h := hna t
  rw [hq t, hq (t + 1), hη (t + 1)] at h
  unfold eqH eqGrossCap
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  rw [pow_succ] at h
  have : β ^ t * (du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t)
      - β * (du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) / (1 + τc (t + 1)))
        * ((1 - τk (t + 1)) * (f' (k (t + 1)) - δ) + 1)) = 0 := by
    rw [mul_sub, mul_div_assoc', h]
    ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · exact h0

/-- **(11.6.3)** (LS, p. 404): with `1 + τ_{c,t+1} ≠ 0`, (11.6.2) is
`u'(c_t) = βu'(c_{t+1})(1 + τ_{ct})/(1 + τ_{c,t+1})[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]`,
i.e. `u'(c_t) = βu'(c_{t+1})R̄_{t+1}`. -/
theorem eq_11_6_3 {β δ : ℝ} {f f' du : ℝ → ℝ} {kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ}
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) :
    eqH β δ f f' du kt kt1 kt2 gt τct gt1 τkt1 τct1 = 0 ↔
      du (eqCons f δ kt gt kt1) =
        β * du (eqCons f δ kt1 gt1 kt2) * eqRbar f' δ τct τct1 τkt1 kt1 := by
  unfold eqH eqRbar
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 404 (converse direction): if prices are (11.5.6b) and (11.6.3) holds, then the
no-arbitrage condition (11.5.2) holds with `η = f'(k)`. -/
theorem eq_11_6_3_converse {β δ : ℝ} {f f' du : ℝ → ℝ} {q k g τc τk : ℕ → ℝ}
    (hq : ∀ t, q t = β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) / (1 + τc t))
    (hτ : ∀ t, 1 + τc t ≠ 0)
    (heu : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) *
        eqRbar f' δ (τc t) (τc (t + 1)) (τk (t + 1)) (k (t + 1))) (t : ℕ) :
    q t = ((1 - τk (t + 1)) * (f' (k (t + 1)) - δ) + 1) * q (t + 1) := by
  rw [hq t, hq (t + 1), heu t]
  unfold eqRbar eqGrossCap
  have h0 := hτ t
  have h1 := hτ (t + 1)
  field_simp
  ring

/-- **(11.6.8e)** (LS, p. 407): under no-arbitrage,
`R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})·R_{t,t+1}`
with `R_{t,t+1} = q_t/q_{t+1}`. -/
theorem eq_11_6_8e {δ qt qt1 τct τct1 τkt1 kt1 : ℝ} {f' : ℝ → ℝ} (hq : 0 < qt1)
    (hna : qt = eqGrossCap f' δ τkt1 kt1 * qt1) :
    eqRbar f' δ τct τct1 τkt1 kt1 = (1 + τct) / (1 + τct1) * (qt / qt1) := by
  unfold eqRbar
  rw [hna, mul_div_cancel_right₀ _ hq.ne']

/-- **(11.6.8f)** (LS, p. 407):
`R_{t,t+1}⁻¹ = m_{t,t+1} = βu'(c_{t+1})/u'(c_t)·(1 + τ_{ct})/(1 + τ_{c,t+1})`
when `q_t = βᵗu'(c_t)/(1 + τ_{ct})`. -/
theorem eq_11_6_8f {β dut dut1 τct τct1 : ℝ} (t : ℕ) (hβ : 0 < β) (hdu : dut ≠ 0)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) :
    (β ^ (t + 1) * dut1 / (1 + τct1)) / (β ^ t * dut / (1 + τct)) =
      β * dut1 / dut * ((1 + τct) / (1 + τct1)) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  rw [pow_succ]
  field_simp

/-- **(11.6.8g)** (LS, p. 407): `r_{t,t+1} ≡ R_{t,t+1} − 1 = (1 − τ_{k,t+1})(f'(k_{t+1}) − δ)`. -/
theorem eq_11_6_8g {δ qt qt1 τkt1 kt1 : ℝ} {f' : ℝ → ℝ} (hq : 0 < qt1)
    (hna : qt = eqGrossCap f' δ τkt1 kt1 * qt1) : qt / qt1 - 1 = (1 - τkt1) * (f' kt1 - δ) := by
  rw [hna, mul_div_cancel_right₀ _ hq.ne']
  unfold eqGrossCap
  ring

/-- **(11.6.8h)** (LS, p. 407): `u'(c_t) = βu'(c_{t+1})R̄_{t+1}` is (11.6.3). -/
theorem eq_11_6_8h {β δ : ℝ} {f f' du : ℝ → ℝ} {kt kt1 kt2 gt τct gt1 τkt1 τct1 : ℝ}
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0)
    (hH : eqH β δ f f' du kt kt1 kt2 gt τct gt1 τkt1 τct1 = 0) :
    du (eqCons f δ kt gt kt1) =
      β * du (eqCons f δ kt1 gt1 kt2) * eqRbar f' δ τct τct1 τkt1 kt1 :=
  (eq_11_6_3 hτ0 hτ1).mp hH

/-- LS, p. 407: equivalently `R̄_{t+1}⁻¹ = βu'(c_{t+1})/u'(c_t)` (when
`u'(c_t) ≠ 0`). -/
theorem eq_11_6_8h_inv {β dut dut1 Rb : ℝ} (hdu : dut ≠ 0)
    (h : dut = β * dut1 * Rb) : Rb⁻¹ = β * dut1 / dut := by
  have hb : β * dut1 ≠ 0 := by
    intro h0
    apply hdu
    rw [h, h0, zero_mul]
  rw [h, div_mul_eq_div_div, div_self hb, one_div]

/-- **(11.6.9)** (LS, p. 407): with CRRA marginal utility `u'(c) = c^{−γ}`, `γ > 0`, positive
consumption and `R̄_{t+1} > 0`, (11.6.8h) gives
`log(c_{t+1}/c_t) = γ⁻¹ log β + γ⁻¹ log R̄_{t+1}`. -/
theorem eq_11_6_9 {β γ ct ct1 Rb : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < ct) (hc1 : 0 < ct1)
    (hR : 0 < Rb) (h : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) :
    Real.log (ct1 / ct) = γ⁻¹ * Real.log β + γ⁻¹ * Real.log Rb := by
  have hl := congrArg Real.log h
  rw [Real.log_rpow hc, Real.log_mul (by positivity) hR.ne', Real.log_mul hβ.ne'
    (by positivity), Real.log_rpow hc1] at hl
  rw [Real.log_div hc1.ne' hc.ne']
  field_simp
  linarith

/-- **(11.6.6)–(11.6.7)** (LS, p. 405): at a steady state with constant policy `z = (g, τ_k, τ_c)`,
`u'(c̄) ≠ 0` and `1 + τ_c ≠ 0`, `H(k, k, k, z, z) = 0` iff `1 = β[(1 − τ_k)(f'(k) − δ) + 1]`.
Neither `g` nor `τ_c` enters the right side. -/
theorem eq_11_6_6_iff {β δ k g τc τk : ℝ} {f f' du : ℝ → ℝ}
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τc ≠ 0) :
    eqH β δ f f' du k k k g τc g τk τc = 0 ↔ 1 = β * eqGrossCap f' δ τk k := by
  unfold eqH
  constructor
  · intro h
    have : du (eqCons f δ k g k) / (1 + τc) * (1 - β * eqGrossCap f' δ τk k) = 0 := by
      rw [← h]
      ring
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (div_ne_zero hdu hτ)
    · linarith
  · intro h
    rw [mul_comm β, mul_assoc, ← h, mul_one, sub_self]

/-- **(11.6.7)** (LS, p. 405): with `β = 1/(1 + ρ)`, `ρ > −1` and `τ_k ≠ 1`, the steady-state
condition `1 = β[(1 − τ_k)(f'(k) − δ) + 1]` is `δ + ρ/(1 − τ_k) = f'(k)`. -/
theorem eq_11_6_7 {ρ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k ↔ δ + ρ / (1 - τk) = f' k := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  unfold eqGrossCap
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

/-- LS, p. 405: `H(k, k, k, z, z)` does not depend on `g` or `τ_c` once `u'(c̄) ≠ 0`: a steady
state for one `(g, τ_c)` is a steady state for every other (with the same `τ_k`). -/
theorem eq_ss_indep_g_tauc {β δ k g g' τc τc' τk : ℝ} {f f' du : ℝ → ℝ}
    (hdu : du (eqCons f δ k g k) ≠ 0) (hdu' : du (eqCons f δ k g' k) ≠ 0) (hτ : 1 + τc ≠ 0)
    (hτ' : 1 + τc' ≠ 0) :
    eqH β δ f f' du k k k g τc g τk τc = 0 ↔ eqH β δ f f' du k k k g' τc' g' τk τc' = 0 := by
  rw [eq_11_6_6_iff hdu hτ, eq_11_6_6_iff hdu' hτ']

/-- LS, p. 405: when `f'` is strictly decreasing and `β(1 − τ_k) ≠ 0`, there is at most one
steady state. -/
theorem eq_ss_unique {β δ τk k k' : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f') (hβ : β ≠ 0)
    (hτ : τk ≠ 1) (h : 1 = β * eqGrossCap f' δ τk k) (h' : 1 = β * eqGrossCap f' δ τk k') :
    k = k' := by
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  have : f' k = f' k' := by
    unfold eqGrossCap at h h'
    have : β * (1 - τk) * (f' k - f' k') = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hβ
      · exact absurd h1 h2
    · linarith
  exact hf.injective this

/-- LS, p. 405: with `τ_k = 0` the steady state is the "augmented golden rule" `ρ + δ = f'(k)`,
the asymptotic capital stock of the planner with `g_t` deducted from output. -/
theorem eq_golden_rule {ρ δ k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ 0 k ↔ ρ + δ = f' k := by
  rw [eq_11_6_7 hρ zero_ne_one, sub_zero, div_one, add_comm]

/-- **(11.6.10)** (LS, p. 408): at a steady state with constant taxes, `R̄ = 1 + ρ`. -/
theorem eq_11_6_10 {ρ δ τc τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτc : 1 + τc ≠ 0)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) : eqRbar f' δ τc τc τk k = 1 + ρ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  unfold eqRbar
  rw [div_self hτc, one_mul]
  field_simp at hss
  linarith

/-- LS, p. 405, with `f(k) = k^α` (`f'(k) = αk^{α−1}`) as in §11.9: the steady state exists and
is AKMM's `lrRatio`, `k̄ = (α(1 − τ_k)/(ρ + δ(1 − τ_k)))^{1/(1−α)}` with `ρ = (1 − β)/β`. -/
theorem eq_cd_steady_state {α β δ τk : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) (hτ : τk < 1) :
    0 < AKMM.FiscalPolicy.lrRatio α β δ τk ∧
      1 = β * eqGrossCap (fun x => α * x ^ (α - 1)) δ τk (AKMM.FiscalPolicy.lrRatio α β δ τk) := by
  have hρ : 0 < AKMM.FiscalPolicy.lrRho β := div_pos (by linarith) hβ0
  have h1 : 0 < 1 - τk := by linarith
  have hs : 0 < AKMM.FiscalPolicy.lrS α β δ τk := by
    unfold AKMM.FiscalPolicy.lrS
    positivity
  have hpos : 0 < AKMM.FiscalPolicy.lrRatio α β δ τk := by
    unfold AKMM.FiscalPolicy.lrRatio
    positivity
  refine ⟨hpos, ?_⟩
  have hpow : AKMM.FiscalPolicy.lrRatio α β δ τk ^ (α - 1) =
      (AKMM.FiscalPolicy.lrS α β δ τk)⁻¹ := by
    unfold AKMM.FiscalPolicy.lrRatio
    have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
    rw [← Real.rpow_mul hs.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
      Real.rpow_neg_one]
  unfold eqGrossCap
  beta_reduce
  rw [hpow]
  unfold AKMM.FiscalPolicy.lrS AKMM.FiscalPolicy.lrRho
  field_simp
  ring

/-- LS, p. 405, `f(k) = k^α`: every positive steady state is `lrRatio` (AKMM's (15.11)). -/
theorem eq_cd_steady_unique {α β δ τk k : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hτ : τk < 1) (hk : 0 < k) (h : 1 = β * eqGrossCap (fun x => α * x ^ (α - 1)) δ τk k) :
    k = AKMM.FiscalPolicy.lrRatio α β δ τk := by
  refine AKMM.FiscalPolicy.eq_15_11 hα0 hα1 hβ hτ hk ?_
  unfold eqGrossCap at h
  beta_reduce at h
  linarith

/-- LS, p. 410 (§11.8, item 4) and p. 405: with `f(k) = k^α` the steady-state capital stock is
strictly decreasing in `τ_k < 1`, so a constant capital tax distorts. -/
theorem eq_cd_steady_antitone {α β δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) :
    StrictAntiOn (AKMM.FiscalPolicy.lrRatio α β δ) (Set.Iio 1) :=
  AKMM.FiscalPolicy.lr_ratio_strictAntiOn hα0 hα1 hβ0 hβ1 hδ

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Effects of taxes on equilibrium allocations (LS §11.8, p. 410)

The four doctrines of §11.8 for the inelastic-labour economy of §11.6.

1. **Lump-sum taxes and Ricardian equivalence.** With no distorting taxes the equilibrium Euler
   equation is the planner's Euler equation with `g_t` deducted from output
   (`doctrine_1_euler`); Euler plus transversality are sufficient for the planner's problem, by
   concavity (`doctrine_1_planner_bound`, `doctrine_1_planner_optimal`); and the household's
   budget depends on lump-sum taxes only through their present value (`doctrine_1_timing`).
2. **Constant `τ_c` is not distorting** (`doctrine_2_const_tauc`); with `n = 1`, labour income
   `(1 − τ_n)w_t` is not affected by any household choice, so `τ_n` is lump-sum
   (`doctrine_2_tau_n`).
3. **Variations in `τ_c` distort**: a rise from `t` to `t + 1` lowers `R̄_{t+1}` below the
   untaxed return (`doctrine_3_rise_lowers`), exactly as a capital tax `τ'_k` would
   (`doctrine_3_as_capital_tax`).
4. **Capital taxation distorts**: `r_{t,t+1} = (1 − τ_k)(f' − δ)` differs from `f' − δ`
   (`doctrine_4_rate`), and a positive constant `τ_k` lowers the steady-state capital stock for
   any strictly decreasing `f'` (`doctrine_4_steady_lower`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **§11.8, doctrine 1** (LS, p. 410): with all distorting taxes zero, the equilibrium Euler
equation (11.6.3) is the planner's Euler equation
`u'(c_t) = βu'(c_{t+1})(f'(k_{t+1}) + 1 − δ)` with `c_t = f(k_t) + (1 − δ)k_t − g_t − k_{t+1}`. -/
theorem doctrine_1_euler {β δ kt kt1 kt2 gt gt1 : ℝ} {f f' du : ℝ → ℝ} :
    eqH β δ f f' du kt kt1 kt2 gt 0 gt1 0 0 = 0 ↔
      du (eqCons f δ kt gt kt1) = β * du (eqCons f δ kt1 gt1 kt2) * (f' kt1 + 1 - δ) := by
  rw [eq_11_6_3 (by norm_num) (by norm_num)]
  unfold eqRbar eqGrossCap
  constructor <;> intro h <;> rw [h] <;> ring

/-- The planner's finite-horizon bound (LS, p. 410): if `u` and `f` are concave on `[0, ∞)`,
`u' ≥ 0`, `f' + 1 − δ ≥ 0` and the planner's Euler equation holds along `k`, then every feasible
`k'` from the same `k₀` with `k'_t ≥ 0` and `c'_t ≥ 0` satisfies
`∑_{t<T} βᵗu(c'_t) ≤ ∑_{t<T} βᵗu(c_t) + β^T u'(c_T)(f'(k_T) + 1 − δ)k_T`. -/
theorem doctrine_1_planner_bound {β δ : ℝ} {u f du df : ℝ → ℝ} {k k' g : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : ∀ t, HasDerivAt u (du (eqCons f δ (k t) (g t) (k (t + 1))))
      (eqCons f δ (k t) (g t) (k (t + 1))))
    (hdf : ∀ t, HasDerivAt f (df (k t)) (k t))
    (hdu0 : ∀ t, 0 ≤ du (eqCons f δ (k t) (g t) (k (t + 1))))
    (hR0 : ∀ t, 0 ≤ df (k t) + 1 - δ)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) (g t) (k (t + 1)))
    (heuler : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) * (df (k (t + 1)) + 1 - δ))
    (h0 : k' 0 = k 0) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) (g t) (k' (t + 1)))
    (T : ℕ) :
    ∑ t ∈ range T, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) ≤
      ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) +
        β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) * (df (k T) + 1 - δ) * k T := by
  set P : ℕ → ℝ := fun t => β ^ t * du (eqCons f δ (k t) (g t) (k (t + 1))) * (df (k t) + 1 - δ)
  have key : ∀ T, ∑ t ∈ range T, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) + P T * k' T ≤
      ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) + P T * k T := by
    intro T
    induction T with
    | zero => simp [h0]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      have h1 := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr (hc T))
        (Set.mem_Ici.mpr (hc' T)) (hdu T)
      have h2 := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr (hk T))
        (Set.mem_Ici.mpr (hk' T)) (hdf T)
      have hb : 0 ≤ β ^ T := pow_nonneg hβ T
      have hmu : 0 ≤ β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) := mul_nonneg hb (hdu0 T)
      -- one-period inequality
      have hstep : β ^ T * u (eqCons f δ (k' T) (g T) (k' (T + 1))) ≤
          β ^ T * u (eqCons f δ (k T) (g T) (k (T + 1))) +
            β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) *
              ((df (k T) + 1 - δ) * (k' T - k T) - (k' (T + 1) - k (T + 1))) := by
        have hc_diff : eqCons f δ (k' T) (g T) (k' (T + 1)) - eqCons f δ (k T) (g T) (k (T + 1))
            ≤ (df (k T) + 1 - δ) * (k' T - k T) - (k' (T + 1) - k (T + 1)) := by
          unfold eqCons
          nlinarith
        have := mul_le_mul_of_nonneg_left h1 hb
        have h3 := mul_le_mul_of_nonneg_left hc_diff hmu
        nlinarith
      have hlink : β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) = P (T + 1) := by
        simp only [P]
        rw [heuler T, pow_succ]
        ring
      rw [← hlink]
      simp only [P] at ih
      nlinarith [hstep, ih]
  have hT := key T
  have hnn : 0 ≤ P T * k' T := mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hβ T)
    (hdu0 T)) (hR0 T)) (hk' T)
  simp only [P] at hT hnn ⊢
  linarith

/-- **§11.8, doctrine 1** (LS, p. 410): with the transversality condition
`β^T u'(c_T)(f'(k_T) + 1 − δ)k_T → 0`, a path satisfying the planner's Euler equation attains at
least the lifetime utility of every feasible path, when both are summable. -/
theorem doctrine_1_planner_optimal {β δ : ℝ} {u f du df : ℝ → ℝ} {k k' g : ℕ → ℝ} (hβ : 0 ≤ β)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : ∀ t, HasDerivAt u (du (eqCons f δ (k t) (g t) (k (t + 1))))
      (eqCons f δ (k t) (g t) (k (t + 1))))
    (hdf : ∀ t, HasDerivAt f (df (k t)) (k t))
    (hdu0 : ∀ t, 0 ≤ du (eqCons f δ (k t) (g t) (k (t + 1))))
    (hR0 : ∀ t, 0 ≤ df (k t) + 1 - δ)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) (g t) (k (t + 1)))
    (heuler : ∀ t, du (eqCons f δ (k t) (g t) (k (t + 1))) =
      β * du (eqCons f δ (k (t + 1)) (g (t + 1)) (k (t + 2))) * (df (k (t + 1)) + 1 - δ))
    (htvc : Tendsto (fun T => β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) *
      (df (k T) + 1 - δ) * k T) atTop (𝓝 0))
    (h0 : k' 0 = k 0) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) (g t) (k' (t + 1)))
    (hs : Summable fun t => β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))))
    (hs' : Summable fun t => β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1)))) :
    ∑' t, β ^ t * u (eqCons f δ (k' t) (g t) (k' (t + 1))) ≤
      ∑' t, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) := by
  have hb := doctrine_1_planner_bound hβ hu hf hdu hdf hdu0 hR0 hk hc heuler h0 hk' hc'
  have hlim : Tendsto (fun T => ∑ t ∈ range T, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) +
      β ^ T * du (eqCons f δ (k T) (g T) (k (T + 1))) * (df (k T) + 1 - δ) * k T) atTop
      (𝓝 (∑' t, β ^ t * u (eqCons f δ (k t) (g t) (k (t + 1))) + 0)) :=
    hs.hasSum.tendsto_sum_nat.add htvc
  rw [add_zero] at hlim
  exact le_of_tendsto_of_tendsto' hs'.hasSum.tendsto_sum_nat hlim hb

/-- **§11.8, doctrine 1** (LS, p. 410): only the present value `∑ q_tτ_{ht}` of lump-sum taxes
enters the household budget, so two lump-sum schedules with the same present value give the same
budget for every plan. -/
theorem doctrine_1_timing {q τh τh' inc : ℕ → ℝ} {P : ℝ} (hP : HasSum (fun t => q t * τh t) P)
    (hP' : HasSum (fun t => q t * τh' t) P) (hinc : Summable fun t => q t * inc t) :
    ∑' t, q t * (inc t - τh t) = ∑' t, q t * (inc t - τh' t) := by
  simp only [mul_sub]
  rw [hinc.tsum_sub hP.summable, hinc.tsum_sub hP'.summable, hP.tsum_eq, hP'.tsum_eq]

/-- **§11.8, doctrine 2** (LS, p. 410): a constant consumption tax `τ_c` (with `1 + τ_c ≠ 0`)
leaves `R̄` and hence the Euler equation (11.6.3) unchanged. -/
theorem doctrine_2_const_tauc {δ τc τk k : ℝ} {f' : ℝ → ℝ} (hτ : 1 + τc ≠ 0) :
    eqRbar f' δ τc τc τk k = eqRbar f' δ 0 0 τk k := by
  unfold eqRbar
  rw [div_self hτ]
  norm_num

/-- **§11.8, doctrine 2** (LS, p. 410): with inelastic labour (`n_t = 1`), the after-tax labour
income `(1 − τ_{nt})w_t n_t` does not depend on any household choice, so `τ_n` acts as a
lump-sum tax: changing `τ_n` changes the budget by a constant independent of the plan. -/
theorem doctrine_2_tau_n {q τn τn' w : ℕ → ℝ} (hs : Summable fun t => q t * (1 - τn t) * w t * 1)
    (hs' : Summable fun t => q t * (1 - τn' t) * w t * 1) (spend : ℝ) :
    spend - ∑' t, q t * (1 - τn' t) * w t * 1 =
      spend - ∑' t, q t * (1 - τn t) * w t * 1 +
        (∑' t, q t * (1 - τn t) * w t * 1 - ∑' t, q t * (1 - τn' t) * w t * 1) := by
  have := hs.tsum_sub hs'
  ring

/-- **§11.8, doctrine 3** (LS, p. 410): if `τ_c` rises from `t` to `t + 1`
(`τ_{c,t+1} > τ_{ct} > −1`) and the untaxed gross return is positive, then `R̄_{t+1}` is strictly
below it. -/
theorem doctrine_3_rise_lowers {δ τct τct1 τk k : ℝ} {f' : ℝ → ℝ} (h0 : 0 < 1 + τct)
    (hrise : τct < τct1) (hG : 0 < eqGrossCap f' δ τk k) :
    eqRbar f' δ τct τct1 τk k < eqGrossCap f' δ τk k := by
  unfold eqRbar
  have h1 : 0 < 1 + τct1 := by linarith
  have : (1 + τct) / (1 + τct1) < 1 := (div_lt_one h1).mpr (by linarith)
  nlinarith

/-- **§11.8, doctrine 3** (LS, p. 410 and p. 416): a change in `τ_c` acts like a capital tax: when
`f'(k) ≠ δ`, `R̄_{t+1}` equals the gross return under the capital tax
`τ'_k = 1 − ((1 + τ_{ct})/(1 + τ_{c,t+1})·[(1 − τ_k)(f'(k) − δ) + 1] − 1)/(f'(k) − δ)`. -/
theorem doctrine_3_as_capital_tax {δ τct τct1 τk k : ℝ} {f' : ℝ → ℝ} (hf : f' k ≠ δ) :
    eqRbar f' δ τct τct1 τk k = eqGrossCap f' δ
      (1 - (eqRbar f' δ τct τct1 τk k - 1) / (f' k - δ)) k := by
  have h : f' k - δ ≠ 0 := sub_ne_zero.mpr hf
  unfold eqGrossCap
  field_simp
  ring

/-- **§11.8, doctrine 4** (LS, p. 410): by (11.6.8g) a capital tax `τ_k ≠ 0` drives a wedge
between the after-tax net return `(1 − τ_k)(f'(k) − δ)` and the net marginal product
`f'(k) − δ ≠ 0`. -/
theorem doctrine_4_rate {δ τk k : ℝ} {f' : ℝ → ℝ} (hτ : τk ≠ 0) (hf : f' k ≠ δ) :
    (1 - τk) * (f' k - δ) ≠ f' k - δ := by
  intro h
  have : τk * (f' k - δ) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hτ h1
  · exact hf (by linarith)

/-- **§11.8, doctrine 4** (LS, p. 410, with (11.6.7)): for strictly decreasing `f'`, `ρ > 0` and
`0 < τ_k < 1`, the steady state with the tax is strictly below the untaxed one. -/
theorem doctrine_4_steady_lower {ρ δ τk k0 kτ : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f') (hρ : 0 < ρ)
    (hτ0 : 0 < τk) (hτ1 : τk < 1) (h0 : δ + ρ / (1 - 0) = f' k0)
    (hτ : δ + ρ / (1 - τk) = f' kτ) : kτ < k0 := by
  have h1 : 0 < 1 - τk := by linarith
  have : ρ < ρ / (1 - τk) := by
    rw [lt_div_iff₀ h1]
    nlinarith
  have hlt : f' k0 < f' kτ := by
    rw [← h0, ← hτ, sub_zero, div_one]
    linarith
  exact (StrictAnti.lt_iff_gt hf).mp hlt

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear approximation and its lag-operator solution (LS §11.10, pp. 418–422)

The linearised Euler equation (11.10.2) `φ₀k_{t+2} + φ₁k_{t+1} + φ₂k_t = b_t`, with
`b_t = A₀ + A₁z_t + A₂z_{t+1}` and `φ(L) = φ₀(1 − λ₁L)(1 − λ₂L)` (11.10.4). We prove:

* the factorisation (11.10.4)–(11.10.5) and the roots `1/λᵢ` of `φ` (`eq_11_10_4`,
  `eq_11_10_4_coeffs`, `eq_11_10_5`, `la_roots`), and footnote 19 (`footnote_19`);
* **existence** (11.10.7)–(11.10.8): inverting `(1 − λ₁L)` forward, the path
  `k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹∑_j λ₁^{−j}b_{t+j}` solves (11.10.2) whenever the forward sums
  converge (`eq_11_10_8`), and for `b` in weighted `ℓ²(β)` and `βλ₁² > 1 > βλ₂²` it lies in
  `ℓ²(β)` (`la_solution_wl2`), as claimed on p. 421 (`la_forcing_wl2`, `la_p421_claim`);
* **uniqueness** (beyond the text, proposal decision 5): with `βλ₁² > 1`, two solutions in
  `ℓ²(β)` with the same `k₀` coincide (`la_unique`), so with split roots (11.10.8) is the unique
  `ℓ²(β)` solution (`la_split_exists_unique`);
* the root classification of §11.10.2: both roots small gives a solution in `ℓ²(β)` for every
  `k₁` (`la_both_small`, a continuum); both roots large gives at most one solution in `ℓ²(β)`,
  whatever `k₀` (`la_both_large_unique`), hence none when `b = 0` and `k₀ ≠ 0`
  (`la_both_large_none`) — but the book's "there exists no equilibrium allocation" is false as
  printed (`la_both_large_printed_false`);
* §11.10.1: `λ₁λ₂ = 1/β` puts one root on each side of `β^{−1/2}`, and `λ₁⁻¹ = βλ₂`
  (`la_planner_split`, `la_planner_inv`).

`ℓ²(β)` is `∑ βᵗx_t² < ∞` (`LaWL2`). The analytic engine is a pair of discrete Gronwall-type
estimates for `x_{t+1} = θx_t + w_t` and `y_t = w_t + θy_{t+1}` with `θ² < 1`.
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The linearised Euler equation (11.10.2) (LS, p. 419):
`φ₀k_{t+2} + φ₁k_{t+1} + φ₂k_t = b_t` for all `t`. -/
def LaSolves (φ0 φ1 φ2 : ℝ) (b k : ℕ → ℝ) : Prop :=
  ∀ t, φ0 * k (t + 2) + φ1 * k (t + 1) + φ2 * k t = b t

/-- The weighted square-summability `∑ βᵗx_t² < ∞` (LS, p. 421). -/
def LaWL2 (β : ℝ) (x : ℕ → ℝ) : Prop := Summable fun t => β ^ t * x t ^ 2

/-- A first-order recursion `k₀` given, `k_{t+1} = r k_t + y_t`. -/
def laPath (k0 r : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => r * laPath k0 r y t + y t

/-- The forward sum `∑_j θʲw_{t+j}` (LS, (11.10.7)–(11.10.8), p. 420). -/
noncomputable def laFwd (θ : ℝ) (w : ℕ → ℝ) (t : ℕ) : ℝ := ∑' j, θ ^ j * w (t + j)

/-- **(11.10.4)** (LS, p. 419): with `φ₁ = −φ₀(λ₁ + λ₂)` and `φ₂ = φ₀λ₁λ₂`,
`φ₀ + φ₁x + φ₂x² = φ₀(1 − λ₁x)(1 − λ₂x)`. -/
theorem eq_11_10_4 {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (x : ℝ) : φ0 + φ1 * x + φ2 * x ^ 2 = φ0 * (1 - l1 * x) * (1 - l2 * x) := by
  rw [hφ1, hφ2]
  ring

/-- LS, p. 419: the factorisation (11.10.4) holds for all `x` exactly when
`φ₁ = −φ₀(λ₁ + λ₂)` and `φ₂ = φ₀λ₁λ₂`; in particular `φ₂ = λ₁λ₂φ₀`. -/
theorem eq_11_10_4_coeffs {φ0 φ1 φ2 l1 l2 : ℝ} :
    (∀ x : ℝ, φ0 + φ1 * x + φ2 * x ^ 2 = φ0 * (1 - l1 * x) * (1 - l2 * x)) ↔
      (φ1 = -φ0 * (l1 + l2) ∧ φ2 = φ0 * l1 * l2) := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩ x
    exact eq_11_10_4 h1 h2 x

/-- **(11.10.5)** (LS, p. 419): `φ(x) = φ₂(x − 1/λ₁)(x − 1/λ₂)` when `λ₁, λ₂ ≠ 0`. -/
theorem eq_11_10_5 {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (x : ℝ) :
    φ0 + φ1 * x + φ2 * x ^ 2 = φ2 * (x - 1 / l1) * (x - 1 / l2) := by
  rw [eq_11_10_4 hφ1 hφ2, hφ2]
  field_simp
  ring

/-- LS, p. 419: `1/λ₁` and `1/λ₂` are the zeros of `φ`. -/
theorem la_roots {φ0 φ1 φ2 l1 l2 : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) :
    φ0 + φ1 * (1 / l1) + φ2 * (1 / l1) ^ 2 = 0 ∧ φ0 + φ1 * (1 / l2) + φ2 * (1 / l2) ^ 2 = 0 := by
  constructor <;> rw [eq_11_10_5 hφ1 hφ2 h1 h2] <;> ring

/-- LS, p. 420, footnote 19: `(1 − λ₁L) = −λ₁L(1 − λ₁⁻¹L⁻¹)` applied to a sequence:
`x_{t+1} − λ₁x_t = −λ₁(x_t − λ₁⁻¹x_{t+1})`. -/
theorem footnote_19 {l1 : ℝ} (h1 : l1 ≠ 0) (x : ℕ → ℝ) (t : ℕ) :
    x (t + 1) - l1 * x t = -l1 * (x t - l1⁻¹ * x (t + 1)) := by
  field_simp
  ring

/-- `laPath` starts at `k₀`. -/
theorem laPath_zero (k0 r : ℝ) (y : ℕ → ℝ) : laPath k0 r y 0 = k0 := rfl

/-- `laPath` satisfies its recursion. -/
theorem laPath_succ (k0 r : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    laPath k0 r y (t + 1) = r * laPath k0 r y t + y t := rfl

/-- The forward sum satisfies `F_t = w_t + θF_{t+1}` when the series converge. -/
theorem la_fwd_step {θ : ℝ} {w : ℕ → ℝ} (hs : ∀ t, Summable fun j => θ ^ j * w (t + j)) (t : ℕ) :
    laFwd θ w t = w t + θ * laFwd θ w (t + 1) := by
  unfold laFwd
  rw [(hs t).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  refine tsum_congr fun j => ?_
  rw [pow_succ, show t + (j + 1) = t + 1 + j by ring]
  ring

/-- The forward series converge for bounded `w` and `|θ| < 1`. -/
theorem la_fwd_summable {θ M : ℝ} {w : ℕ → ℝ} (hθ : |θ| < 1) (hM : ∀ t, |w t| ≤ M) (t : ℕ) :
    Summable fun j => θ ^ j * w (t + j) := by
  refine Summable.of_norm_bounded (g := fun j => M * |θ| ^ j)
    ((summable_geometric_of_lt_one (abs_nonneg θ) hθ).mul_left M) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM (t + j)) (pow_nonneg (abs_nonneg θ) j)

/-- The forward sum of a bounded `w` is bounded by `M/(1 − |θ|)`. -/
theorem la_fwd_bound {θ M : ℝ} {w : ℕ → ℝ} (hθ : |θ| < 1) (hM : ∀ t, |w t| ≤ M) (t : ℕ) :
    |laFwd θ w t| ≤ M * (1 - |θ|)⁻¹ := by
  have hg : HasSum (fun j => M * |θ| ^ j) (M * (1 - |θ|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg θ) hθ).mul_left M
  have := tsum_of_norm_bounded (f := fun j => θ ^ j * w (t + j)) hg fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM (t + j)) (pow_nonneg (abs_nonneg θ) j)
  rwa [Real.norm_eq_abs] at this

/-- A square-summable sequence is bounded by `√(∑ w²)`. -/
theorem la_l2_bounded {w : ℕ → ℝ} (hw : Summable fun t => w t ^ 2) (t : ℕ) :
    |w t| ≤ Real.sqrt (∑' s, w s ^ 2) :=
  Real.abs_le_sqrt (hw.le_tsum t fun s _ => sq_nonneg (w s))

/-- The key one-step estimate: for `θ² < m² `, `0 < m < 1`,
`(θa + b)² ≤ (θ²/m)a² + b²/(1 − m)`. -/
theorem la_step_estimate {θ m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (a b : ℝ) :
    (θ * a + b) ^ 2 ≤ θ ^ 2 / m * a ^ 2 + b ^ 2 / (1 - m) := by
  have h1 : 0 < 1 - m := by linarith
  have : θ ^ 2 / m * a ^ 2 + b ^ 2 / (1 - m) - (θ * a + b) ^ 2 =
      ((1 - m) * θ * a - m * b) ^ 2 / (m * (1 - m)) := by
    field_simp
    ring
  have h2 : 0 ≤ ((1 - m) * θ * a - m * b) ^ 2 / (m * (1 - m)) := by positivity
  linarith

/-- Choice of `m` for the estimate: `|θ| < 1` gives `0 < m < 1` with `θ²/m < 1`. -/
theorem la_choose_m {θ : ℝ} (hθ : θ ^ 2 < 1) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ θ ^ 2 / m < 1 := by
  have habs : |θ| < 1 := (sq_lt_one_iff_abs_lt_one θ).mp hθ
  refine ⟨(1 + |θ|) / 2, by positivity, by linarith, ?_⟩
  have hm : 0 < (1 + |θ|) / 2 := by positivity
  rw [div_lt_one hm, ← sq_abs]
  nlinarith [abs_nonneg θ]

/-- **Backward stability in `ℓ²`**: if `x_{t+1} = θx_t + w_t` with `θ² < 1` and `w ∈ ℓ²`, then
`x ∈ ℓ²`. -/
theorem la_backward_l2 {θ : ℝ} {x w : ℕ → ℝ} (hθ : θ ^ 2 < 1)
    (hrec : ∀ t, x (t + 1) = θ * x t + w t) (hw : Summable fun t => w t ^ 2) :
    Summable fun t => x t ^ 2 := by
  obtain ⟨m, hm0, hm1, ha⟩ := la_choose_m hθ
  set a := θ ^ 2 / m
  set C := 1 / (1 - m)
  have hC : 0 ≤ C := by simp only [C]; exact (one_div_pos.mpr (by linarith)).le
  set W := ∑' t, w t ^ 2
  refine summable_of_sum_range_le (c := (x 0 ^ 2 + C * W) / (1 - a)) (fun t => sq_nonneg _)
    fun n => ?_
  have hstep : ∀ t, x (t + 1) ^ 2 ≤ a * x t ^ 2 + C * w t ^ 2 := by
    intro t
    rw [hrec t]
    have := la_step_estimate hm0 hm1 (θ := θ) (x t) (w t)
    simp only [a, C]
    rw [one_div_mul_eq_div]
    exact this
  have h1 : ∑ t ∈ range n, x (t + 1) ^ 2 ≤ a * ∑ t ∈ range n, x t ^ 2 + C * W := by
    calc ∑ t ∈ range n, x (t + 1) ^ 2 ≤ ∑ t ∈ range n, (a * x t ^ 2 + C * w t ^ 2) :=
          sum_le_sum fun t _ => hstep t
      _ = a * ∑ t ∈ range n, x t ^ 2 + C * ∑ t ∈ range n, w t ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * ∑ t ∈ range n, x t ^ 2 + C * W := by
          have := hw.sum_le_tsum (range n) fun t _ => sq_nonneg (w t)
          nlinarith
  have h2 : ∑ t ∈ range n, x t ^ 2 ≤ x 0 ^ 2 + ∑ t ∈ range n, x (t + 1) ^ 2 := by
    rw [add_comm, ← sum_range_succ' (fun t => x t ^ 2), sum_range_succ]
    nlinarith [sq_nonneg (x n)]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Forward stability in `ℓ²`**: if `y_t = w_t + θy_{t+1}` with `θ² < 1`, `y` bounded and
`w ∈ ℓ²`, then `y ∈ ℓ²`. -/
theorem la_forward_l2 {θ M : ℝ} {y w : ℕ → ℝ} (hθ : θ ^ 2 < 1)
    (hrec : ∀ t, y t = w t + θ * y (t + 1)) (hM : ∀ t, |y t| ≤ M)
    (hw : Summable fun t => w t ^ 2) : Summable fun t => y t ^ 2 := by
  obtain ⟨m, hm0, hm1, ha⟩ := la_choose_m hθ
  set a := θ ^ 2 / m
  have ha0 : 0 ≤ a := by positivity
  set C := 1 / (1 - m)
  set W := ∑' t, w t ^ 2
  refine summable_of_sum_range_le (c := (a * M ^ 2 + C * W) / (1 - a)) (fun t => sq_nonneg _)
    fun n => ?_
  have hstep : ∀ t, y t ^ 2 ≤ a * y (t + 1) ^ 2 + C * w t ^ 2 := by
    intro t
    rw [hrec t, add_comm]
    have := la_step_estimate hm0 hm1 (θ := θ) (y (t + 1)) (w t)
    simp only [a, C]
    rw [one_div_mul_eq_div]
    exact this
  have hMsq : y n ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM n) 2
  have h1 : ∑ t ∈ range n, y t ^ 2 ≤ a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * W := by
    calc ∑ t ∈ range n, y t ^ 2 ≤ ∑ t ∈ range n, (a * y (t + 1) ^ 2 + C * w t ^ 2) :=
          sum_le_sum fun t _ => hstep t
      _ = a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * ∑ t ∈ range n, w t ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ a * ∑ t ∈ range n, y (t + 1) ^ 2 + C * W := by
          have := hw.sum_le_tsum (range n) fun t _ => sq_nonneg (w t)
          have hC : 0 ≤ C := by simp only [C]; exact (one_div_pos.mpr (by linarith)).le
          nlinarith
  have h2 : ∑ t ∈ range n, y (t + 1) ^ 2 ≤ ∑ t ∈ range n, y t ^ 2 + M ^ 2 := by
    have : ∑ t ∈ range n, y (t + 1) ^ 2 + y 0 ^ 2 = ∑ t ∈ range n, y t ^ 2 + y n ^ 2 := by
      rw [← sum_range_succ' (fun t => y t ^ 2), sum_range_succ]
    nlinarith [sq_nonneg (y 0)]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Weighted square-summability is square-summability of `(√β)ᵗx_t`. -/
theorem la_wl2_iff_scaled {β : ℝ} (hβ : 0 ≤ β) (x : ℕ → ℝ) :
    LaWL2 β x ↔ Summable fun t => (Real.sqrt β ^ t * x t) ^ 2 := by
  unfold LaWL2
  have : ∀ t, (Real.sqrt β ^ t * x t) ^ 2 = β ^ t * x t ^ 2 := by
    intro t
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul, Real.sq_sqrt hβ]
  simp only [this]

/-- **Backward stability in `ℓ²(β)`**: if `x_{t+1} = rx_t + w_t` with `βr² < 1` and
`w ∈ ℓ²(β)`, then `x ∈ ℓ²(β)`. -/
theorem la_backward_wl2 {β r : ℝ} (hβ : 0 < β) {x w : ℕ → ℝ} (hr : β * r ^ 2 < 1)
    (hrec : ∀ t, x (t + 1) = r * x t + w t) (hw : LaWL2 β w) : LaWL2 β x := by
  set s := Real.sqrt β
  have hs : 0 < s := Real.sqrt_pos.mpr hβ
  rw [la_wl2_iff_scaled hβ.le] at hw ⊢
  have hθ : (s * r) ^ 2 < 1 := by rw [mul_pow, Real.sq_sqrt hβ.le]; exact hr
  refine la_backward_l2 (θ := s * r) (w := fun t => s * (s ^ t * w t)) hθ (fun t => ?_) ?_
  · rw [hrec t, pow_succ]
    ring
  · have := hw.mul_left (s ^ 2)
    simpa [mul_pow] using this

/-- If `x_t = rᵗx₀` with `βr² > 1` and `x ∈ ℓ²(β)`, then `x₀ = 0`. -/
theorem la_geom_wl2_zero {β r : ℝ} {x : ℕ → ℝ} (hr : 1 < β * r ^ 2)
    (hx : ∀ t, x t = r ^ t * x 0) (hw : LaWL2 β x) : x 0 = 0 := by
  have hlim := hw.tendsto_atTop_zero
  have hle : ∀ t, x 0 ^ 2 ≤ β ^ t * x t ^ 2 := by
    intro t
    rw [hx t, mul_pow, ← pow_mul, mul_comm t 2, pow_mul, ← mul_assoc, ← mul_pow]
    have : 1 ≤ (β * r ^ 2) ^ t := one_le_pow₀ hr.le
    nlinarith [sq_nonneg (x 0)]
  have := ge_of_tendsto' hlim hle
  have h0 : x 0 ^ 2 = 0 := le_antisymm this (sq_nonneg _)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp h0

/-- `ℓ²(β)` is closed under differences. -/
theorem la_wl2_sub {β : ℝ} (hβ : 0 ≤ β) {x y : ℕ → ℝ} (hx : LaWL2 β x) (hy : LaWL2 β y) :
    LaWL2 β (fun t => x t - y t) := by
  unfold LaWL2 at *
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t) (sq_nonneg _))
    (fun t => ?_) ((hx.mul_left 2).add (hy.mul_left 2))
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  nlinarith [sq_nonneg (x t + y t)]

/-- `ℓ²(β)` is closed under addition. -/
theorem la_wl2_add {β : ℝ} (hβ : 0 ≤ β) {x y : ℕ → ℝ} (hx : LaWL2 β x) (hy : LaWL2 β y) :
    LaWL2 β (fun t => x t + y t) := by
  unfold LaWL2 at *
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ t) (sq_nonneg _))
    (fun t => ?_) ((hx.mul_left 2).add (hy.mul_left 2))
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  nlinarith [sq_nonneg (x t - y t)]

/-- `ℓ²(β)` is closed under scalar multiplication. -/
theorem la_wl2_smul {β : ℝ} (c : ℝ) {x : ℕ → ℝ} (hx : LaWL2 β x) :
    LaWL2 β (fun t => c * x t) := by
  unfold LaWL2 at *
  have := hx.mul_left (c ^ 2)
  refine this.congr fun t => ?_
  ring

/-- `ℓ²(β)` is closed under the forward shift `x ↦ x_{t+1}` (for `β > 0`). -/
theorem la_wl2_shift {β : ℝ} (hβ : 0 < β) {x : ℕ → ℝ} (hx : LaWL2 β x) :
    LaWL2 β (fun t => x (t + 1)) := by
  unfold LaWL2 at *
  have h := ((summable_nat_add_iff 1).mpr hx).mul_left β⁻¹
  refine h.congr fun t => ?_
  rw [pow_succ]
  field_simp

/-- Constants lie in `ℓ²(β)` for `0 ≤ β < 1`. -/
theorem la_wl2_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) : LaWL2 β (fun _ => c) := by
  unfold LaWL2
  exact (summable_geometric_of_lt_one hβ0 hβ1).mul_right _

/-- `ℓ²(β)` is closed under finite sums. -/
theorem la_wl2_sum {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} (s : Finset ι) {x : ι → ℕ → ℝ}
    (hx : ∀ i ∈ s, LaWL2 β (x i)) : LaWL2 β (fun t => ∑ i ∈ s, x i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [LaWL2]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact la_wl2_add hβ (hx a (mem_insert_self a s))
      (ih fun i hi => hx i (mem_insert_of_mem hi))

/-- LS, p. 421: if every component of `z_t ∈ ℝᵐ` satisfies `∑ βᵗz_{it}² < ∞` (equivalently
`∑ βᵗz_t·z_t < ∞`) and `0 < β < 1`, the forcing `b_t = A₀ + A₁·z_t + A₂·z_{t+1}` lies in
`ℓ²(β)`. -/
theorem la_forcing_wl2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {m : ℕ} (A0 : ℝ)
    (A1 A2 : Fin m → ℝ) {z : ℕ → Fin m → ℝ} (hz : ∀ i, LaWL2 β (fun t => z t i)) :
    LaWL2 β (fun t => A0 + A1 ⬝ᵥ z t + A2 ⬝ᵥ z (t + 1)) := by
  have hsh : ∀ i, LaWL2 β (fun t => z (t + 1) i) := fun i =>
    la_wl2_shift (x := fun t => z t i) hβ0 (hz i)
  have h1 : LaWL2 β (fun t => A1 ⬝ᵥ z t) := by
    have : LaWL2 β (fun t => ∑ i, A1 i * z t i) :=
      la_wl2_sum (x := fun i t => A1 i * z t i) hβ0.le Finset.univ
        fun i _ => la_wl2_smul (A1 i) (hz i)
    exact this
  have h2 : LaWL2 β (fun t => A2 ⬝ᵥ z (t + 1)) := by
    have : LaWL2 β (fun t => ∑ i, A2 i * z (t + 1) i) :=
      la_wl2_sum (x := fun i t => A2 i * z (t + 1) i) hβ0.le Finset.univ
        fun i _ => la_wl2_smul (A2 i) (hsh i)
    exact this
  exact la_wl2_add hβ0.le (la_wl2_add hβ0.le (la_wl2_const hβ0.le hβ1 A0) h1) h2

/-- The solution (11.10.8): `k₀` given and
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹∑_{j≥0} λ₁^{−j}b_{t+j}`. -/
noncomputable def laSolution (φ0 l1 l2 k0 : ℝ) (b : ℕ → ℝ) : ℕ → ℝ :=
  laPath k0 l2 (fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t)

/-- LS, p. 420: the coefficient `−λ₂φ₂⁻¹` of (11.10.8) is `−(φ₀λ₁)⁻¹` when `φ₂ = φ₀λ₁λ₂` and
`λ₂ ≠ 0`. -/
theorem la_coeff {φ0 φ2 l1 l2 : ℝ} (hφ2 : φ2 = φ0 * l1 * l2) (h2 : l2 ≠ 0) (hφ0 : φ0 ≠ 0)
    (h1 : l1 ≠ 0) : -l2 * φ2⁻¹ = -(φ0 * l1)⁻¹ := by
  rw [hφ2]
  field_simp

/-- **(11.10.7)–(11.10.8)** (LS, p. 420): if `φ₀, λ₁ ≠ 0` and the forward sums
`∑_j λ₁^{−j}b_{t+j}` converge, the path `laSolution` solves (11.10.2) from any `k₀`: the stable
root is solved backward and the unstable root forward. -/
theorem eq_11_10_8 {φ0 φ1 φ2 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hφ0 : φ0 ≠ 0) (h1 : l1 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (hs : ∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j)) :
    LaSolves φ0 φ1 φ2 b (laSolution φ0 l1 l2 k0 b) ∧ laSolution φ0 l1 l2 k0 b 0 = k0 := by
  refine ⟨fun t => ?_, rfl⟩
  subst hφ1 hφ2
  set y : ℕ → ℝ := fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t
  have key : φ0 * (y (t + 1) - l1 * y t) = b t := by
    simp only [y]
    rw [la_fwd_step hs t]
    field_simp
    ring
  have e1 : laSolution φ0 l1 l2 k0 b (t + 2) =
      l2 * laSolution φ0 l1 l2 k0 b (t + 1) + y (t + 1) := laPath_succ _ _ _ (t + 1)
  have e2 : laSolution φ0 l1 l2 k0 b (t + 1) = l2 * laSolution φ0 l1 l2 k0 b t + y t :=
    laPath_succ _ _ _ t
  linear_combination φ0 * e1 - φ0 * l1 * e2 + key

/-- LS, p. 421 (with the forward inversion of (11.10.7)): if `b ∈ ℓ²(β)`, `0 < β`,
`βλ₁² > 1` and `βλ₂² < 1`, the forward sums converge and the solution (11.10.8) lies in
`ℓ²(β)`. -/
theorem la_solution_wl2 {β φ0 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β) (h1 : 1 < β * l1 ^ 2)
    (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) :
    (∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j)) ∧ LaWL2 β (laSolution φ0 l1 l2 k0 b) := by
  set s := Real.sqrt β
  have hs : 0 < s := Real.sqrt_pos.mpr hβ
  have hss : s ^ 2 = β := Real.sq_sqrt hβ.le
  have hl1 : l1 ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  set θ := (s * l1)⁻¹
  have hθ : θ ^ 2 < 1 := by
    simp only [θ]
    rw [inv_pow, mul_pow, hss]
    exact inv_lt_one_of_one_lt₀ h1
  have hθa : |θ| < 1 := (sq_lt_one_iff_abs_lt_one θ).mp hθ
  set B : ℕ → ℝ := fun t => s ^ t * b t
  have hB : Summable fun t => B t ^ 2 := (la_wl2_iff_scaled hβ.le b).mp hb
  set M := Real.sqrt (∑' t, B t ^ 2)
  have hBM : ∀ t, |B t| ≤ M := la_l2_bounded hB
  have hsG : ∀ t, Summable fun j => θ ^ j * B (t + j) := la_fwd_summable hθa hBM
  have hterm : ∀ t j, l1⁻¹ ^ j * b (t + j) = (s ^ t)⁻¹ * (θ ^ j * B (t + j)) := by
    intro t j
    simp only [θ, B, inv_pow, mul_pow, pow_add]
    field_simp
  have hsum : ∀ t, Summable fun j => l1⁻¹ ^ j * b (t + j) := by
    intro t
    simp only [hterm t]
    exact (hsG t).mul_left _
  refine ⟨hsum, ?_⟩
  have hF : ∀ t, laFwd l1⁻¹ b t = (s ^ t)⁻¹ * laFwd θ B t := by
    intro t
    unfold laFwd
    simp only [hterm t]
    rw [tsum_mul_left]
  -- the forward sum of `B` is in `ℓ²`
  have hG : Summable fun t => laFwd θ B t ^ 2 :=
    la_forward_l2 hθ (la_fwd_step hsG) (la_fwd_bound hθa hBM) hB
  -- the forcing of the backward recursion is in `ℓ²(β)`
  have hy : LaWL2 β (fun t => -(φ0 * l1)⁻¹ * laFwd l1⁻¹ b t) := by
    rw [la_wl2_iff_scaled hβ.le]
    have := hG.mul_left ((φ0 * l1)⁻¹ ^ 2)
    refine this.congr fun t => ?_
    rw [hF t]
    have : s ^ t ≠ 0 := pow_ne_zero t hs.ne'
    field_simp
    rfl
  exact la_backward_wl2 hβ h2 (fun t => laPath_succ _ _ _ t) hy

/-- **Uniqueness by forward inversion** (LS, §11.10.2, p. 422; beyond the text, proposal
decision 5): if `φ₀ ≠ 0`, the factorisation (11.10.4) holds and `βλ₁² > 1`, two solutions of
(11.10.2) in `ℓ²(β)` with the same `k₀` are equal. -/
theorem la_unique {β φ0 φ1 φ2 l1 l2 : ℝ} {b k k' : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : 1 < β * l1 ^ 2)
    (hk : LaSolves φ0 φ1 φ2 b k) (hk' : LaSolves φ0 φ1 φ2 b k') (h0 : k 0 = k' 0)
    (hw : LaWL2 β k) (hw' : LaWL2 β k') : k = k' := by
  set d : ℕ → ℝ := fun t => k t - k' t
  have hd : LaWL2 β d := la_wl2_sub hβ.le hw hw'
  set e : ℕ → ℝ := fun t => d (t + 1) - l2 * d t
  have he_step : ∀ t, e (t + 1) = l1 * e t := by
    intro t
    have h := hk t
    have h' := hk' t
    rw [hφ1, hφ2] at h h'
    have : φ0 * (e (t + 1) - l1 * e t) = 0 := by
      simp only [e, d]
      rw [show t + 1 + 1 = t + 2 by ring]
      linear_combination h - h'
    rcases mul_eq_zero.mp this with h0' | h0'
    · exact absurd h0' hφ0
    · linarith
  have he_geom : ∀ t, e t = l1 ^ t * e 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [he_step n, ih, pow_succ]; ring
  have hew : LaWL2 β e := by
    have := la_wl2_sub hβ.le (la_wl2_shift hβ hd) (la_wl2_smul l2 hd)
    exact this
  have he0 : e 0 = 0 := la_geom_wl2_zero h1 he_geom hew
  have hd_step : ∀ t, d (t + 1) = l2 * d t := by
    intro t
    have := he_geom t
    rw [he0, mul_zero] at this
    simp only [e] at this
    linarith
  have hd0 : ∀ t, d t = 0 := by
    intro t
    induction t with
    | zero => simp [d, h0]
    | succ n ih => rw [hd_step n, ih, mul_zero]
  funext t
  have := hd0 t
  simp only [d] at this
  linarith

/-- LS, §11.10.2, p. 422: when the roots split (`βλ₁² > 1 > βλ₂²`), for every `k₀` and every
`b ∈ ℓ²(β)` there is exactly one solution of (11.10.2) in `ℓ²(β)` starting at `k₀`, namely
(11.10.8). -/
theorem la_split_exists_unique {β φ0 φ1 φ2 l1 l2 k0 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β)
    (hφ0 : φ0 ≠ 0) (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : 1 < β * l1 ^ 2) (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) :
    ∃! k : ℕ → ℝ, LaSolves φ0 φ1 φ2 b k ∧ k 0 = k0 ∧ LaWL2 β k := by
  have hl1 : l1 ≠ 0 := by
    rintro rfl
    simp at h1
    linarith
  obtain ⟨hs, hw⟩ := la_solution_wl2 (φ0 := φ0) (k0 := k0) hβ h1 h2 hb
  obtain ⟨hsol, h0⟩ := eq_11_10_8 (k0 := k0) hφ0 hl1 hφ1 hφ2 hs
  refine ⟨laSolution φ0 l1 l2 k0 b, ⟨hsol, h0, hw⟩, fun k ⟨hk, hk0, hkw⟩ => ?_⟩
  exact la_unique hβ hφ0 hφ1 hφ2 h1 hk hsol (by rw [hk0, h0]) hkw hw

/-- LS, §11.10.2, p. 422: if both roots are below `β^{−1/2}` (`βλᵢ² < 1`), then for every `k₀`
and every `k₁` there is a solution of (11.10.2) in `ℓ²(β)`: a continuum of equilibria. -/
theorem la_both_small {β φ0 φ1 φ2 l1 l2 : ℝ} {b : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : β * l1 ^ 2 < 1)
    (h2 : β * l2 ^ 2 < 1) (hb : LaWL2 β b) (k0 k1 : ℝ) :
    ∃ k : ℕ → ℝ, LaSolves φ0 φ1 φ2 b k ∧ k 0 = k0 ∧ k 1 = k1 ∧ LaWL2 β k := by
  set x := laPath (k1 - l2 * k0) l1 (fun t => b t / φ0)
  set k := laPath k0 l2 x
  have hx : LaWL2 β x := by
    refine la_backward_wl2 hβ h1 (fun t => laPath_succ _ _ _ t) ?_
    have := la_wl2_smul φ0⁻¹ hb
    refine this.congr fun t => ?_
    simp only [div_eq_inv_mul]
  refine ⟨k, fun t => ?_, rfl, ?_, la_backward_wl2 hβ h2 (fun t => laPath_succ _ _ _ t) hx⟩
  · have e1 : k (t + 2) = l2 * k (t + 1) + x (t + 1) := laPath_succ _ _ _ (t + 1)
    have e2 : k (t + 1) = l2 * k t + x t := laPath_succ _ _ _ t
    have e3 : x (t + 1) = l1 * x t + b t / φ0 := laPath_succ _ _ _ t
    rw [e1, e2, e3, hφ1, hφ2]
    field_simp
    ring
  · change l2 * k0 + x 0 = k1
    simp only [x, laPath_zero]
    ring

/-- LS, §11.10.2, p. 422: if both roots exceed `β^{−1/2}` (`βλᵢ² > 1`), there is at most one
solution of (11.10.2) in `ℓ²(β)` — whatever its initial value. -/
theorem la_both_large_unique {β φ0 φ1 φ2 l1 l2 : ℝ} {b k k' : ℕ → ℝ} (hβ : 0 < β)
    (hφ0 : φ0 ≠ 0) (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2)
    (h1 : 1 < β * l1 ^ 2) (h2 : 1 < β * l2 ^ 2) (hk : LaSolves φ0 φ1 φ2 b k)
    (hk' : LaSolves φ0 φ1 φ2 b k') (hw : LaWL2 β k) (hw' : LaWL2 β k') : k = k' := by
  set d : ℕ → ℝ := fun t => k t - k' t
  have hd : LaWL2 β d := la_wl2_sub hβ.le hw hw'
  set e : ℕ → ℝ := fun t => d (t + 1) - l2 * d t
  have he_step : ∀ t, e (t + 1) = l1 * e t := by
    intro t
    have h := hk t
    have h' := hk' t
    rw [hφ1, hφ2] at h h'
    have : φ0 * (e (t + 1) - l1 * e t) = 0 := by
      simp only [e, d]
      rw [show t + 1 + 1 = t + 2 by ring]
      linear_combination h - h'
    rcases mul_eq_zero.mp this with h0' | h0'
    · exact absurd h0' hφ0
    · linarith
  have he_geom : ∀ t, e t = l1 ^ t * e 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih => rw [he_step n, ih, pow_succ]; ring
  have he0 : e 0 = 0 :=
    la_geom_wl2_zero h1 he_geom (la_wl2_sub hβ.le (la_wl2_shift hβ hd) (la_wl2_smul l2 hd))
  have hd_geom : ∀ t, d t = l2 ^ t * d 0 := by
    intro t
    induction t with
    | zero => simp
    | succ n ih =>
      have := he_geom n
      rw [he0, mul_zero] at this
      simp only [e] at this
      rw [show d (n + 1) = l2 * d n by linarith, ih, pow_succ]
      ring
  have hd0 := la_geom_wl2_zero h2 hd_geom hd
  funext t
  have := hd_geom t
  rw [hd0, mul_zero] at this
  simp only [d] at this
  linarith

/-- LS, §11.10.2, p. 422 (corrected): with both roots above `β^{−1/2}` and `b = 0`, no solution
from `k₀ ≠ 0` lies in `ℓ²(β)`. -/
theorem la_both_large_none {β φ0 φ1 φ2 l1 l2 : ℝ} {k : ℕ → ℝ} (hβ : 0 < β) (hφ0 : φ0 ≠ 0)
    (hφ1 : φ1 = -φ0 * (l1 + l2)) (hφ2 : φ2 = φ0 * l1 * l2) (h1 : 1 < β * l1 ^ 2)
    (h2 : 1 < β * l2 ^ 2) (hk : LaSolves φ0 φ1 φ2 (fun _ => 0) k) (hk0 : k 0 ≠ 0) :
    ¬ LaWL2 β k := by
  intro hw
  have h0 : LaSolves φ0 φ1 φ2 (fun _ => 0) (fun _ => 0) := fun t => by simp
  have hw0 : LaWL2 β (fun _ => (0 : ℝ)) := by simp [LaWL2]
  have := la_both_large_unique hβ hφ0 hφ1 hφ2 h1 h2 hk h0 hw hw0
  exact hk0 (congrFun this 0)

/-- LS, §11.10.2, p. 422: the printed claim "if both `λᵢ`'s exceed `1/√β`, there exists no
equilibrium allocation for which `∑ βᵗk_t² < ∞`" is false as stated: with `β = 1/2`,
`λ₁ = λ₂ = 2`, `φ₀ = 1` and `b = 0`, the path `k ≡ 0` solves (11.10.2) and lies in `ℓ²(β)`. -/
theorem la_both_large_printed_false :
    ∃ (β φ0 φ1 φ2 l1 l2 : ℝ) (b k : ℕ → ℝ), 0 < β ∧ β < 1 ∧ φ0 ≠ 0 ∧
      φ1 = -φ0 * (l1 + l2) ∧ φ2 = φ0 * l1 * l2 ∧ 1 < β * l1 ^ 2 ∧ 1 < β * l2 ^ 2 ∧
      LaSolves φ0 φ1 φ2 b k ∧ LaWL2 β k := by
  refine ⟨1 / 2, 1, -4, 4, 2, 2, fun _ => 0, fun _ => 0, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun t => by simp, ?_⟩
  simp [LaWL2]

/-- §11.10.1 (LS, p. 421): if `λ₁λ₂ = 1/β` with `0 < λ₂ < λ₁` (and `0 < β < 1`), then
`λ₂ < β^{−1/2} < λ₁`, i.e. `βλ₂² < 1 < βλ₁²`, and `λ₁ > 1`. -/
theorem la_planner_split {β l1 l2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h2 : 0 < l2)
    (h12 : l2 < l1) (hprod : l1 * l2 = 1 / β) :
    β * l2 ^ 2 < 1 ∧ 1 < β * l1 ^ 2 ∧ 1 < l1 := by
  have hb : β * (l1 * l2) = 1 := by rw [hprod]; field_simp
  have h1 : 0 < l1 := by linarith
  have hgt : 1 < l1 * l2 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  by_contra h
  have h' : l1 ≤ 1 := not_lt.mp h
  nlinarith [mul_lt_mul_of_pos_left h12 h1, mul_le_mul h' h' h1.le zero_le_one]

/-- §11.10.1 (LS, p. 421): when `λ₁λ₂ = 1/β`, the feedforward decay rate is `λ₁⁻¹ = βλ₂`. -/
theorem la_planner_inv {β l1 l2 : ℝ} (hβ : β ≠ 0) (hprod : l1 * l2 = 1 / β) : l1⁻¹ = β * l2 := by
  have h1 : l1 ≠ 0 := by
    rintro rfl
    simp at hprod
    exact hβ (by simpa using hprod.symm)
  field_simp
  field_simp at hprod
  linarith

/-- LS, p. 421: the book's claim — with `λ₂ < β^{−1/2}` (and the split of §11.10.1) the
linear approximation satisfies `∑ βᵗk_t² < ∞` for all `z_t` with `∑ βᵗz_t·z_t < ∞`. -/
theorem la_p421_claim {β φ0 l1 l2 k0 A0 : ℝ} {m : ℕ} {A1 A2 : Fin m → ℝ}
    {z : ℕ → Fin m → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h1 : 1 < β * l1 ^ 2)
    (h2 : β * l2 ^ 2 < 1) (hz : ∀ i, LaWL2 β (fun t => z t i)) :
    LaWL2 β (laSolution φ0 l1 l2 k0 (fun t => A0 + A1 ⬝ᵥ z t + A2 ⬝ᵥ z (t + 1))) :=
  (la_solution_wl2 hβ0 h1 h2 (la_forcing_wl2 hβ0 hβ1 A0 A1 A2 hz)).2

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linearised Euler equation at the steady state (LS §11.10, pp. 418–422)

Steps 1–3 of the linear approximation (LS, p. 419) for the inelastic-labour economy: at a
steady state `k̄` with constant policy `(g, τ_k, τ_c)`, we compute the three partial derivatives
of `H(k_t, k_{t+1}, k_{t+2}; z, z)` of (11.6.4), i.e. the coefficients `φ₀ = H_{k_{t+2}}`,
`φ₁ = H_{k_{t+1}}`, `φ₂ = H_{k_t}` of (11.10.1)–(11.10.2) (`lin_phi0`, `lin_phi1`, `lin_phi2`).

* At the steady state `φ₂ = (f'(k̄) + 1 − δ)φ₀` (`lin_phi_ratio`), so whenever `φ` factors as in
  (11.10.4), `λ₁λ₂ = f'(k̄) + 1 − δ = 1 + ρ/(1 − τ_k)` (`lin_lambda_prod`).
* **§11.10.1** (LS, p. 421): without distorting taxes — the case in which the equilibrium solves
  the planning problem — `λ₁λ₂ = 1/β` (`lin_lambda_prod_planner`).
* **§11.10.2** (LS, p. 422): with a capital tax `τ_k ≠ 0` (and `ρ > 0`), `λ₁λ₂ ≠ 1/β`
  (`lin_lambda_prod_distorted`).
* With CRRA `u'(c) = c^{−γ}` and no taxes, `λ₁ + λ₂ = 1 + 1/β + K/γ` with `K = −βc̄f''(k̄)`
  (`lin_crra_sum`), the input of the closed form (11.10.16).
-/

namespace LS.FiscalPoliciesGrowth

/-- LS, (11.10.1), p. 419: `φ₂ = H_{k_t}` at the steady state:
`u''(c̄)(f'(k̄) + 1 − δ)/(1 + τ_c)`. -/
theorem lin_phi2 {β δ kb g τc τk d2u : ℝ} {f f' du : ℝ → ℝ} (hf : HasDerivAt f (f' kb) kb)
    (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du x kb kb g τc g τk τc)
      (d2u * (f' kb + 1 - δ) / (1 + τc)) kb := by
  unfold eqH
  have hc : HasDerivAt (fun x => eqCons f δ x g kb) (f' kb + 1 - δ) kb := by
    unfold eqCons
    have := ((hf.add ((hasDerivAt_id kb).const_mul (1 - δ))).sub_const g).sub_const kb
    exact this.congr_deriv (by simp; ring)
  have := ((hu.comp (h := fun x => eqCons f δ x g kb) kb hc).div_const (1 + τc)).sub_const
    (β * (du (eqCons f δ kb g kb) / (1 + τc)) * eqGrossCap f' δ τk kb)
  exact this.congr_deriv (by ring)

/-- LS, (11.10.1), p. 419: `φ₀ = H_{k_{t+2}}` at the steady state:
`βu''(c̄)[(1 − τ_k)(f'(k̄) − δ) + 1]/(1 + τ_c)`. -/
theorem lin_phi0 {β δ kb g τc τk d2u : ℝ} {f f' du : ℝ → ℝ}
    (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du kb kb x g τc g τk τc)
      (β * d2u * eqGrossCap f' δ τk kb / (1 + τc)) kb := by
  unfold eqH
  have hc : HasDerivAt (fun x => eqCons f δ kb g x) (-1) kb := by
    unfold eqCons
    exact (hasDerivAt_id kb).const_sub _ |>.congr_deriv (by simp)
  have hcomp := hu.comp (h := fun x => eqCons f δ kb g x) kb hc
  have := ((hcomp.div_const (1 + τc)).const_mul β).mul_const
    (eqGrossCap f' δ τk kb) |>.const_sub (du (eqCons f δ kb g kb) / (1 + τc))
  exact this.congr_deriv (by simp; ring)

/-- LS, (11.10.1), p. 419: `φ₁ = H_{k_{t+1}}` at the steady state:
`−u''(c̄)/(1 + τ_c) − β[u''(c̄)(f'(k̄) + 1 − δ)G(k̄) + u'(c̄)(1 − τ_k)f''(k̄)]/(1 + τ_c)` with
`G(k) = (1 − τ_k)(f'(k) − δ) + 1`. -/
theorem lin_phi1 {β δ kb g τc τk d2u d2f : ℝ} {f f' du : ℝ → ℝ} (hf : HasDerivAt f (f' kb) kb)
    (hf' : HasDerivAt f' d2f kb) (hu : HasDerivAt du d2u (eqCons f δ kb g kb)) :
    HasDerivAt (fun x => eqH β δ f f' du kb x kb g τc g τk τc)
      (-d2u / (1 + τc) - β * (d2u * (f' kb + 1 - δ) * eqGrossCap f' δ τk kb
        + du (eqCons f δ kb g kb) * ((1 - τk) * d2f)) / (1 + τc)) kb := by
  unfold eqH
  have hc1 : HasDerivAt (fun x => eqCons f δ kb g x) (-1) kb := by
    unfold eqCons
    exact (hasDerivAt_id kb).const_sub _ |>.congr_deriv (by simp)
  have hc2 : HasDerivAt (fun x => eqCons f δ x g kb) (f' kb + 1 - δ) kb := by
    unfold eqCons
    have := ((hf.add ((hasDerivAt_id kb).const_mul (1 - δ))).sub_const g).sub_const kb
    exact this.congr_deriv (by simp; ring)
  have hG : HasDerivAt (fun x => eqGrossCap f' δ τk x) ((1 - τk) * d2f) kb := by
    unfold eqGrossCap
    have := ((hf'.sub_const δ).const_mul (1 - τk)).add_const 1
    exact this
  have h1 := (hu.comp (h := fun x => eqCons f δ kb g x) kb hc1).div_const (1 + τc)
  have hcomp := hu.comp (h := fun x => eqCons f δ x g kb) kb hc2
  have h2 := ((hcomp.div_const (1 + τc)).const_mul β).mul hG
  have := h1.sub h2
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- LS, p. 421: at a steady state (`βG(k̄) = 1`), `φ₀ = u''(c̄)/(1 + τ_c)` and
`φ₂ = (f'(k̄) + 1 − δ)φ₀`. -/
theorem lin_phi_ratio {β δ kb τc τk d2u : ℝ} {f' : ℝ → ℝ}
    (hss : 1 = β * eqGrossCap f' δ τk kb) :
    β * d2u * eqGrossCap f' δ τk kb / (1 + τc) = d2u / (1 + τc) ∧
      d2u * (f' kb + 1 - δ) / (1 + τc) = (f' kb + 1 - δ) * (d2u / (1 + τc)) := by
  constructor
  · rw [mul_comm β, mul_assoc, ← hss, mul_one]
  · ring

/-- LS, p. 421: if `φ₂ = Rφ₀` with `φ₀ ≠ 0` and `φ` factors as `φ₀(1 − λ₁L)(1 − λ₂L)`, then
`λ₁λ₂ = R`; at the steady state `R = f'(k̄) + 1 − δ = 1 + ρ/(1 − τ_k)`. -/
theorem lin_lambda_prod {φ0 φ2 l1 l2 R : ℝ} (hφ0 : φ0 ≠ 0) (hφ2 : φ2 = φ0 * l1 * l2)
    (hR : φ2 = R * φ0) : l1 * l2 = R := by
  have : φ0 * (l1 * l2 - R) = 0 := by linear_combination hφ2.symm.trans hR
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hφ0
  · linarith

/-- **§11.10.1** (LS, p. 421): with no distorting taxes, at the steady state
`f'(k̄) + 1 − δ = 1/β`, so `λ₁λ₂ = 1/β`. -/
theorem lin_lambda_prod_planner {β δ kb l1 l2 φ0 : ℝ} {f' : ℝ → ℝ} (hβ : β ≠ 0)
    (hφ0 : φ0 ≠ 0) (hss : 1 = β * eqGrossCap f' δ 0 kb)
    (hφ2 : (f' kb + 1 - δ) * φ0 = φ0 * l1 * l2) : l1 * l2 = 1 / β := by
  have hR : f' kb + 1 - δ = 1 / β := by
    unfold eqGrossCap at hss
    field_simp
    linarith
  rw [← hR]
  exact lin_lambda_prod hφ0 hφ2 rfl

/-- **§11.10.2** (LS, p. 422): with a capital tax `τ_k ≠ 0`, `τ_k < 1`, and `β = 1/(1 + ρ)`,
`ρ > 0`, the steady state gives `λ₁λ₂ = 1 + ρ/(1 − τ_k) ≠ 1/β`: the equilibrium does not solve a
planning problem. -/
theorem lin_lambda_prod_distorted {ρ δ τk kb l1 l2 φ0 : ℝ} {f' : ℝ → ℝ} (hρ : 0 < ρ)
    (hτ : τk ≠ 0) (hτ1 : τk < 1) (hφ0 : φ0 ≠ 0)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk kb)
    (hφ2 : (f' kb + 1 - δ) * φ0 = φ0 * l1 * l2) :
    l1 * l2 = 1 + ρ / (1 - τk) ∧ l1 * l2 ≠ 1 / (1 / (1 + ρ)) := by
  have h1 : 1 - τk ≠ 0 := by linarith [show (0 : ℝ) < 1 - τk by linarith]
  have hfk : δ + ρ / (1 - τk) = f' kb :=
    (eq_11_6_7 (by linarith) (by linarith : τk ≠ 1)).mp hss
  have hprod := lin_lambda_prod hφ0 hφ2 rfl
  refine ⟨by rw [hprod, ← hfk]; ring, ?_⟩
  rw [hprod, ← hfk, one_div_one_div]
  intro h
  have : ρ / (1 - τk) = ρ := by linarith
  rw [div_eq_iff h1] at this
  have : ρ * τk = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact hτ h0

/-- LS, (11.10.16), p. 424 (input): with CRRA `u'(c) = c^{−γ}`, `u''(c) = −γc^{−γ−1}`, no taxes,
and the steady state `f'(k̄) + 1 − δ = G(k̄) = 1/β`, the coefficients of `lin_phi0`–`lin_phi1`
satisfy `−φ₁/φ₀ = 1 + 1/β + K/γ` with `K = −βc̄f''(k̄)`. -/
theorem lin_crra_sum {β γ c d2f : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) :
    -(-(-γ * c ^ (-γ - 1)) / (1 + 0) - β * ((-γ * c ^ (-γ - 1)) * (1 / β) * (1 / β)
        + c ^ (-γ) * ((1 - 0) * d2f)) / (1 + 0)) / ((-γ * c ^ (-γ - 1)) / (1 + 0))
      = 1 + 1 / β + (-β * c * d2f) / γ := by
  have hcp : c ^ (-γ) = c * c ^ (-γ - 1) := by
    rw [show -γ = 1 + (-γ - 1) by ring, Real.rpow_add hc, Real.rpow_one]
    ring_nf
  have hpos : 0 < c ^ (-γ - 1) := Real.rpow_pos_of_pos hc _
  rw [hcp]
  field_simp
  ring

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The feedback coefficient `λ₂(γ)` (LS §11.10.6, (11.10.16), pp. 424–425)

With CRRA utility, `f(k) = k^α` and no taxes, the linearised Euler equation has
`λ₁λ₂ = 1/β` and `λ₁ + λ₂ = S(γ) = 1 + 1/β + K/γ`, where `K = −βc̄f''(k̄) > 0`
(`lin_crra_sum`). So `λ₂` is the smaller root of `x² − S(γ)x + 1/β`. We prove the closed form

`λ₂(γ) = γ / (a₁γ + a₂ + (a₃γ + a₄γ² + a₅)^{1/2})`

with `a₁ = (1 + β)/2`, `a₂ = βK/2`, `a₃ = βK(1 + β)/2`, `a₄ = (1 − β)²/4`, `a₅ = β²K²/4`
(`lam2_root`, `eq_11_10_16`), and the claims of p. 425: `0 < λ₂ < 1`, the split
`βλ₂² < 1 < βλ₁²` with `λ₁ = 1/(βλ₂)` (`lam2_split`), `λ₂` strictly increasing in `γ`
(`lam2_strictMonoOn`), `λ₂ → 0` as `γ → 0` (`lam2_tendsto_zero`) and `λ₂ → 1` as `γ → ∞`
(`lam2_tendsto_one`).

**Correction.** The printed (11.10.16) is `γ/[a₁γ⁻¹ + a₂ + a₃(γ⁻¹ + a₄γ⁻² + a₅)^{1/2}]`. With the
printed coefficients it gives `λ₂(2) > 1` (`eq_11_10_16_printed_false`), impossible for the stable
root (`lam2_lt_one`), and it diverges as `γ → ∞`. The book's `a₁ = .975 = (1 + β)/2` and
`a₄ = .00063 ≈ (1 − β)²/4` at `β = .95` agree with the corrected form.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- The corrected closed form (11.10.16) (LS, p. 424). -/
noncomputable def lam2 (β K γ : ℝ) : ℝ :=
  γ / ((1 + β) / 2 * γ + β * K / 2 +
    Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4))

/-- The sum of the roots, `S(γ) = 1 + 1/β + K/γ` (LS, p. 424). -/
noncomputable def lamSum (β K γ : ℝ) : ℝ := 1 + 1 / β + K / γ

/-- The denominator of `lam2` is positive. -/
theorem lam2_den_pos {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    0 < (1 + β) / 2 * γ + β * K / 2 +
      Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) := by
  have := Real.sqrt_nonneg (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4)
  positivity

/-- `λ₂(γ) > 0`. -/
theorem lam2_pos {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) : 0 < lam2 β K γ :=
  div_pos hγ (lam2_den_pos hβ hK hγ)

/-- **(11.10.16)**, corrected (LS, p. 424): `λ₂(γ)` is a root of `x² − S(γ)x + 1/β`. -/
theorem lam2_root {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam2 β K γ ^ 2 - lamSum β K γ * lam2 β K γ + 1 / β = 0 := by
  set Q := β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4
  set r := Real.sqrt Q
  have hQ : 0 ≤ Q := by positivity
  have hr : r ^ 2 = Q := Real.sq_sqrt hQ
  set den := (1 + β) / 2 * γ + β * K / 2 + r
  have hden : 0 < den := lam2_den_pos hβ hK hγ
  have key : β * γ ^ 2 - (β * γ + γ + β * K) * den + den ^ 2 = 0 := by
    simp only [den]
    linear_combination hr
  have hl : lam2 β K γ = γ / den := rfl
  have : (γ / den) ^ 2 - (1 + 1 / β + K / γ) * (γ / den) + 1 / β =
      (β * γ ^ 2 - (β * γ + γ + β * K) * den + den ^ 2) / (β * den ^ 2) := by
    field_simp
  rw [hl, lamSum, this, key, zero_div]

/-- The companion root `λ₁ = 1/(βλ₂)`. -/
noncomputable def lam1 (β K γ : ℝ) : ℝ := 1 / (β * lam2 β K γ)

/-- LS, p. 421 and p. 424: `λ₁ + λ₂ = S(γ)` and `λ₁λ₂ = 1/β`, so
`φ(L) = φ₀(1 − λ₁L)(1 − λ₂L)` with `φ₁ = −φ₀S(γ)`, `φ₂ = φ₀/β`. -/
theorem lam_sum_prod {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam1 β K γ + lam2 β K γ = lamSum β K γ ∧ lam1 β K γ * lam2 β K γ = 1 / β := by
  have hl := lam2_pos hβ hK hγ
  have hroot := lam2_root hβ hK hγ
  constructor
  · unfold lam1
    field_simp
    field_simp at hroot
    linarith
  · unfold lam1
    field_simp

/-- `λ₂(γ) < 1` for every `γ > 0` (LS, Figure 11.10.1, p. 425). -/
theorem lam2_lt_one {β K γ : ℝ} (hβ0 : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam2 β K γ < 1 := by
  have hden := lam2_den_pos hβ0 hK hγ
  unfold lam2
  rw [div_lt_one hden]
  have hQ : (1 - β) / 2 * γ ≤ Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2
      + β ^ 2 * K ^ 2 / 4) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_pos hβ0 hK, mul_pos (mul_pos hβ0 hK) hγ]
  nlinarith [mul_pos hβ0 hK]

/-- LS, p. 421 with p. 424: `βλ₂² < 1 < βλ₁²` (the roots split around `β^{−1/2}`) and
`λ₂ < λ₁`. -/
theorem lam2_split {β K γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hγ : 0 < γ) :
    β * lam2 β K γ ^ 2 < 1 ∧ 1 < β * lam1 β K γ ^ 2 ∧ lam2 β K γ < lam1 β K γ := by
  have hl := lam2_pos hβ0 hK hγ
  have hl1 := lam2_lt_one hβ0 hK hγ
  have hsq : β * lam2 β K γ ^ 2 < 1 := by nlinarith
  have hl1' : lam1 β K γ = 1 / (β * lam2 β K γ) := rfl
  have hpos : 0 < β * lam2 β K γ := mul_pos hβ0 hl
  refine ⟨hsq, ?_, ?_⟩
  · rw [hl1', div_pow, one_pow, mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [hl1', lt_div_iff₀ hpos]
    nlinarith

/-- **(11.10.16)** (LS, p. 424): if `λ₁ + λ₂ = S(γ)`, `λ₁λ₂ = 1/β` and `λ₂ ≤ λ₁`, then
`λ₂ = λ₂(γ)`, the corrected closed form. -/
theorem eq_11_10_16 {β K γ l1 l2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hγ : 0 < γ)
    (hsum : l1 + l2 = lamSum β K γ) (hprod : l1 * l2 = 1 / β) (hle : l2 ≤ l1) :
    l2 = lam2 β K γ := by
  obtain ⟨hs, hp⟩ := lam_sum_prod hβ0 hK hγ
  obtain ⟨-, -, hlt⟩ := lam2_split hβ0 hβ1 hK hγ
  have hfac : (l2 - lam2 β K γ) * (l2 - lam1 β K γ) = 0 := by
    have : l1 = lamSum β K γ - l2 := by linarith
    rw [this] at hprod
    linear_combination (-l2) * hs + hp - hprod
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have : l1 = lam2 β K γ := by linarith
    linarith

/-- `1/λ₂(γ) = a₁ + a₂/γ + (a₃/γ + a₄ + a₅/γ²)^{1/2}` for `γ > 0`. -/
theorem lam2_inv_eq {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    (lam2 β K γ)⁻¹ = (1 + β) / 2 + β * K / 2 / γ +
      Real.sqrt (β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2) := by
  have hs : Real.sqrt (β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2) =
      Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) / γ := by
    have hA : β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2 =
        (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) / γ ^ 2 := by
      field_simp
    rw [hA, Real.sqrt_div (by positivity), Real.sqrt_sq hγ.le]
  rw [hs]
  unfold lam2
  rw [inv_div]
  field_simp

/-- LS, p. 425: `λ₂(γ)` is strictly increasing in `γ > 0`. -/
theorem lam2_strictMonoOn {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    StrictMonoOn (lam2 β K) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hinv : (lam2 β K y)⁻¹ < (lam2 β K x)⁻¹ := by
    rw [lam2_inv_eq hβ hK hx0, lam2_inv_eq hβ hK hy0]
    have h1 : β * K / 2 / y < β * K / 2 / x := div_lt_div_of_pos_left (by positivity) hx0 hxy
    have h2 : β * K * (1 + β) / 2 / y ≤ β * K * (1 + β) / 2 / x :=
      div_le_div_of_nonneg_left (by positivity) hx0 hxy.le
    have h3 : β ^ 2 * K ^ 2 / 4 / y ^ 2 ≤ β ^ 2 * K ^ 2 / 4 / x ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx0.le hxy.le 2)
    have h4 := Real.sqrt_le_sqrt (show β * K * (1 + β) / 2 / y + (1 - β) ^ 2 / 4 +
      β ^ 2 * K ^ 2 / 4 / y ^ 2 ≤ β * K * (1 + β) / 2 / x + (1 - β) ^ 2 / 4 +
        β ^ 2 * K ^ 2 / 4 / x ^ 2 by linarith)
    linarith
  exact (inv_lt_inv₀ (lam2_pos hβ hK hy0) (lam2_pos hβ hK hx0)).mp hinv

/-- LS, p. 424: as `γ → 0⁺`, `λ₂ → 0`: with linear utility the return to the steady state is
immediate. -/
theorem lam2_tendsto_zero {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    Tendsto (lam2 β K) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun γ : ℝ => γ / (β * K / 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun γ : ℝ => γ / (β * K / 2)) (𝓝 0) (𝓝 (0 / (β * K / 2))) :=
      (continuous_id.div_const _).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (lam2_pos hβ hK hγ).le
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ0 : 0 < γ := hγ
    unfold lam2
    apply div_le_div_of_nonneg_left hγ0.le (by positivity)
    have := Real.sqrt_nonneg (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 +
      β ^ 2 * K ^ 2 / 4)
    nlinarith

/-- LS, p. 425: as `γ → ∞`, `λ₂ → 1`, the root of `λ² − (1 + R)λ + R` with `R = 1/β`. -/
theorem lam2_tendsto_one {β K : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) :
    Tendsto (lam2 β K) atTop (𝓝 1) := by
  have hinv0 : Tendsto (fun γ : ℝ => γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsq0 : Tendsto (fun γ : ℝ => (γ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlim : Tendsto (fun γ : ℝ => (1 + β) / 2 + β * K / 2 * γ⁻¹ +
      Real.sqrt (β * K * (1 + β) / 2 * γ⁻¹ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * (γ ^ 2)⁻¹))
      atTop (𝓝 ((1 + β) / 2 + β * K / 2 * 0 +
        Real.sqrt (β * K * (1 + β) / 2 * 0 + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * 0))) := by
    refine (tendsto_const_nhds.add (hinv0.const_mul _)).add ?_
    exact (Real.continuous_sqrt.tendsto _).comp
      (((hinv0.const_mul _).add tendsto_const_nhds).add (hsq0.const_mul _))
  have hval : (1 + β) / 2 + β * K / 2 * 0 +
      Real.sqrt (β * K * (1 + β) / 2 * 0 + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * 0) = 1 := by
    have : (1 - β) ^ 2 / 4 = ((1 - β) / 2) ^ 2 := by ring
    simp only [mul_zero, zero_add, add_zero]
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  rw [hval] at hlim
  have h := hlim.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  rw [← inv_inv (lam2 β K γ), lam2_inv_eq hβ0 hK hγ]
  simp only [div_eq_mul_inv]

/-- The printed (11.10.16) (LS, p. 424) with the printed coefficients `a₁ = .975`, `a₂ = .0329`,
`a₃ = .0642`, `a₄ = .00063`, `a₅ = .0011`. -/
noncomputable def lam2Printed (γ : ℝ) : ℝ :=
  γ / (0.975 * γ⁻¹ + 0.0329 + 0.0642 * Real.sqrt (γ⁻¹ + 0.00063 * (γ ^ 2)⁻¹ + 0.0011))

/-- **(11.10.16) is false as printed** (LS, p. 424): at `γ = 2` the printed formula exceeds 1,
whereas the stable root always lies in `(0, 1)` (`lam2_lt_one`). -/
theorem eq_11_10_16_printed_false : 1 < lam2Printed 2 := by
  unfold lam2Printed
  have hs : Real.sqrt ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hs0 := Real.sqrt_nonneg ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011)
  set r := Real.sqrt ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011)
  have hden : 0 < 0.975 * (2 : ℝ)⁻¹ + 0.0329 + 0.0642 * r := by positivity
  rw [one_lt_div hden]
  norm_num
  linarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Once-and-for-all jumps, pulses and the state-space form (LS §11.10.3–§11.10.5, pp. 422–424)

* (11.10.9)–(11.10.11): for a component of `z_t` that jumps from 0 to `z̄` at `T`, the forward
  sums `v_t = ∑ λ₁^{−i}z_{t+i}` and `h_t = ∑ λ₁^{−i}z_{t+i+1}` in closed form (`eq_11_10_10`,
  `eq_11_10_11`), and Hall's formulas for `k_{t+1}` (`hall_k_before`, `hall_k_after`).
* (11.10.12)–(11.10.13): if `x̄_{t+1} = A_x x̄_t` and `z_t = G_z x̄_t`, the forward sum
  `w_t = ∑ λ₁^{−j}x̄_{t+j}` solves `(I − λ₁⁻¹A_x)w_t = x̄_t`, so
  `∑ λ₁^{−j}z_{t+j} = G_z(I − λ₁⁻¹A_x)⁻¹x̄_t` and `∑ λ₁^{−j}z_{t+j+1} = G_z(I − λ₁⁻¹A_x)⁻¹A_x x̄_t`
  (`eq_11_10_13_fixed`, `eq_11_10_13a`, `eq_11_10_13b`).
* (11.10.14)–(11.10.15): the shift matrices. On `ℝ^{n+1}` started at the last unit vector, the
  first coordinate of `x̄_t` is `1` exactly for `t ≥ n` (jump) and exactly at `t = n` (pulse)
  (`eq_11_10_14`, `eq_11_10_15`).

**Correction.** The book's `T × T` matrix (11.10.14) with `x̄₀ = e_T` switches `z_t` on at
`t = T − 1`, not at `T` (`eq_11_10_14_printed_off_by_one`); a `(T + 1) × (T + 1)` matrix gives the
jump at `T` (`eq_11_10_14_corrected`). "At `T = 0`" in the text is a typo for "at `t = T`".
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology Matrix

/-- The path (11.10.9) (LS, p. 422): `z_t = 0` for `t ≤ T − 1` and `z̄` for `t ≥ T`. -/
def hallStep (T : ℕ) (zbar : ℝ) (t : ℕ) : ℝ := if T ≤ t then zbar else 0

/-- The forward sum of the step path converges for `|θ| < 1`. -/
theorem hall_summable {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    Summable fun i => θ ^ i * hallStep T zbar (t + i) := by
  refine la_fwd_summable (M := |zbar|) hθ (fun s => ?_) t
  unfold hallStep
  split_ifs <;> simp

/-- **(11.10.10)** (LS, p. 422), with `θ = λ₁⁻¹`, `|θ| < 1`: for `t ≤ T`,
`v_t = θ^{T−t}z̄/(1 − θ)`; for `t ≥ T`, `v_t = z̄/(1 − θ)`. -/
theorem eq_11_10_10 {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    laFwd θ (hallStep T zbar) t =
      if t ≤ T then θ ^ (T - t) * zbar / (1 - θ) else zbar / (1 - θ) := by
  have hθ1 : θ < 1 := lt_of_le_of_lt (le_abs_self θ) hθ
  have hgeo : ∑' i : ℕ, θ ^ i = (1 - θ)⁻¹ := tsum_geometric_of_abs_lt_one hθ
  unfold laFwd
  have hs := hall_summable (zbar := zbar) hθ T t
  rw [← hs.sum_add_tsum_nat_add (T - t)]
  have hfin : ∑ i ∈ range (T - t), θ ^ i * hallStep T zbar (t + i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have : ¬ T ≤ t + i := by have := mem_range.mp hi; omega
    simp [hallStep, this]
  have htail : ∀ i, θ ^ (i + (T - t)) * hallStep T zbar (t + (i + (T - t))) =
      θ ^ (T - t) * (θ ^ i * zbar) := by
    intro i
    have : T ≤ t + (i + (T - t)) := by omega
    simp only [hallStep, this, ↓reduceIte, pow_add]
    ring
  rw [hfin, zero_add]
  simp only [htail]
  rw [tsum_mul_left, tsum_mul_right, hgeo]
  split_ifs with h
  · field_simp
  · have : T - t = 0 := by omega
    rw [this, pow_zero, one_mul]
    field_simp

/-- **(11.10.11)** (LS, p. 422): `h_t = ∑ θⁱz_{t+i+1} = v_{t+1}`; for `t ≤ T − 1` it is
`θ^{T−(t+1)}z̄/(1 − θ)`, for `t ≥ T − 1` it is `z̄/(1 − θ)`. -/
theorem eq_11_10_11 {θ zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    ∑' i, θ ^ i * hallStep T zbar (t + i + 1) =
      if t + 1 ≤ T then θ ^ (T - (t + 1)) * zbar / (1 - θ) else zbar / (1 - θ) := by
  rw [← eq_11_10_10 hθ T (t + 1)]
  unfold laFwd
  refine tsum_congr fun i => ?_
  rw [show t + i + 1 = t + 1 + i by ring]

/-- The forcing of (11.10.2) along a Hall jump: `b_t = A₀ + A₁z_t + A₂z_{t+1}`. -/
def hallForcing (A0 A1 A2 : ℝ) (T : ℕ) (zbar : ℝ) (t : ℕ) : ℝ :=
  A0 + A1 * hallStep T zbar t + A2 * hallStep T zbar (t + 1)

/-- The forward sum of the Hall forcing: `A₀/(1 − θ) + A₁v_t + A₂h_t`. -/
theorem hall_fwd_forcing {θ A0 A1 A2 zbar : ℝ} (hθ : |θ| < 1) (T t : ℕ) :
    laFwd θ (hallForcing A0 A1 A2 T zbar) t = A0 / (1 - θ) + A1 * laFwd θ (hallStep T zbar) t
      + A2 * ∑' i, θ ^ i * hallStep T zbar (t + i + 1) := by
  have hgeo : HasSum (fun i : ℕ => θ ^ i) (1 - θ)⁻¹ := hasSum_geometric_of_abs_lt_one hθ
  have h1 := hall_summable (zbar := zbar) hθ T t
  have h2 := hall_summable (zbar := zbar) hθ T (t + 1)
  have h2' : Summable fun i => θ ^ i * hallStep T zbar (t + i + 1) := by
    refine h2.congr fun i => ?_
    rw [show t + 1 + i = t + i + 1 by ring]
  unfold laFwd hallForcing
  have : (fun i => θ ^ i * (A0 + A1 * hallStep T zbar (t + i) + A2 *
      hallStep T zbar (t + i + 1))) = fun i => (A0 * θ ^ i + A1 * (θ ^ i * hallStep T zbar (t + i)))
        + A2 * (θ ^ i * hallStep T zbar (t + i + 1)) := by
    funext i
    ring
  rw [this, ((hgeo.summable.mul_left A0).add (h1.mul_left A1)).tsum_add (h2'.mul_left A2),
    (hgeo.summable.mul_left A0).tsum_add (h1.mul_left A1), tsum_mul_left, tsum_mul_left,
    tsum_mul_left, hgeo.tsum_eq, div_eq_mul_inv]

/-- **Hall's formula before the jump** (LS, p. 423): for `t ≤ T − 1`,
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹A₀/(1 − λ₁⁻¹) − (φ₀λ₁)⁻¹λ₁^{−(T−t)}/(1 − λ₁⁻¹)(A₁ + A₂λ₁)z̄`. -/
theorem hall_k_before {φ0 l1 l2 k0 A0 A1 A2 zbar : ℝ} (hl1 : 1 < |l1|) {T t : ℕ} (ht : t < T) :
    laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) (t + 1) =
      l2 * laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) t
        - (φ0 * l1)⁻¹ * A0 / (1 - l1⁻¹)
        - (φ0 * l1)⁻¹ * (l1⁻¹ ^ (T - t) / (1 - l1⁻¹)) * (A1 + A2 * l1) * zbar := by
  have hθ : |l1⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl1
  have hl0 : l1 ≠ 0 := by rintro rfl; norm_num at hl1
  have hθ1 : 1 - l1⁻¹ ≠ 0 := by
    intro h
    have : l1⁻¹ = 1 := by linarith
    rw [this, abs_one] at hθ
    exact lt_irrefl _ hθ
  unfold laSolution
  rw [laPath_succ, hall_fwd_forcing hθ, eq_11_10_10 hθ, eq_11_10_11 hθ]
  have h1 : t ≤ T := ht.le
  have h2 : t + 1 ≤ T := ht
  simp only [h1, h2, ↓reduceIte]
  have hp : l1⁻¹ ^ (T - t) = l1⁻¹ * l1⁻¹ ^ (T - (t + 1)) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hp]
  field_simp
  ring

/-- **Hall's formula after the jump** (LS, p. 423): for `t ≥ T`,
`k_{t+1} = λ₂k_t − (φ₀λ₁)⁻¹[A₀ + (A₁ + A₂)z̄]/(1 − λ₁⁻¹)`. -/
theorem hall_k_after {φ0 l1 l2 k0 A0 A1 A2 zbar : ℝ} (hl1 : 1 < |l1|) {T t : ℕ} (ht : T ≤ t) :
    laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) (t + 1) =
      l2 * laSolution φ0 l1 l2 k0 (hallForcing A0 A1 A2 T zbar) t
        - (φ0 * l1)⁻¹ * (A0 + (A1 + A2) * zbar) / (1 - l1⁻¹) := by
  have hθ : |l1⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hl1
  unfold laSolution
  rw [laPath_succ, hall_fwd_forcing hθ, eq_11_10_10 hθ, eq_11_10_11 hθ]
  by_cases h1 : t ≤ T
  · have hTt : t = T := le_antisymm h1 ht
    subst hTt
    have h2 : ¬ t + 1 ≤ t := by omega
    simp only [h1, h2, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    ring
  · have h2 : ¬ t + 1 ≤ T := by omega
    simp only [h1, h2, ↓reduceIte]
    ring

/-- A dot product of a convergent vector series converges. -/
theorem hall_dot_summable {n : ℕ} (a : Fin n → ℝ) {v : ℕ → Fin n → ℝ} (hv : Summable v) :
    Summable fun j => a ⬝ᵥ v j := by
  have hc : ∀ i, Summable fun j => v j i := fun i => Pi.summable.mp hv i
  simp only [dotProduct]
  exact summable_sum fun i _ => (hc i).mul_left (a i)

/-- A dot product commutes with a convergent vector series. -/
theorem hall_dot_tsum {n : ℕ} (a : Fin n → ℝ) {v : ℕ → Fin n → ℝ} (hv : Summable v) :
    a ⬝ᵥ (∑' j, v j) = ∑' j, a ⬝ᵥ v j := by
  have hc : ∀ i, Summable fun j => v j i := fun i => Pi.summable.mp hv i
  simp only [dotProduct]
  rw [Summable.tsum_finsetSum fun i _ => (hc i).mul_left (a i)]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.tsum_apply hv, tsum_mul_left]

/-- The image of a convergent vector series under a matrix converges. -/
theorem hall_mulVec_summable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {v : ℕ → Fin n → ℝ}
    (hv : Summable v) : Summable fun j => A *ᵥ v j :=
  Pi.summable.mpr fun i => hall_dot_summable (A i) hv

/-- A matrix commutes with a convergent vector series. -/
theorem hall_mulVec_tsum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {v : ℕ → Fin n → ℝ}
    (hv : Summable v) : A *ᵥ (∑' j, v j) = ∑' j, A *ᵥ v j := by
  funext i
  rw [Pi.tsum_apply (hall_mulVec_summable A hv)]
  exact hall_dot_tsum (A i) hv

/-- **(11.10.13)**, the fixed-point form (LS, p. 423): if `x̄_{t+1} = A_x x̄_t` and the vector
series `w_t = ∑ θʲx̄_{t+j}` converge, then `(I − θA_x)w_t = x̄_t`. -/
theorem eq_11_10_13_fixed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} {x : ℕ → Fin n → ℝ}
    (hx : ∀ t, x (t + 1) = A *ᵥ x t) (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (t : ℕ) :
    (1 - θ • A) *ᵥ (∑' j, θ ^ j • x (t + j)) = x t := by
  have hstep : ∑' j, θ ^ j • x (t + j) = x t + θ • ∑' j, θ ^ j • x (t + 1 + j) := by
    rw [(hs t).tsum_eq_zero_add, ← Summable.tsum_const_smul θ (hs (t + 1))]
    simp only [pow_zero, one_smul, add_zero]
    congr 1
    refine tsum_congr fun j => ?_
    rw [pow_succ, mul_comm, mul_smul, show t + (j + 1) = t + 1 + j by ring]
  have hshift : ∑' j, θ ^ j • x (t + 1 + j) = A *ᵥ ∑' j, θ ^ j • x (t + j) := by
    rw [hall_mulVec_tsum A (hs t)]
    refine tsum_congr fun j => ?_
    rw [Matrix.mulVec_smul, show t + 1 + j = t + j + 1 by ring, hx]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← hshift]
  nth_rewrite 1 [hstep]
  abel

/-- **(11.10.13a)** (LS, p. 423): if moreover `I − θA_x` is invertible (`θ = λ₁⁻¹`), then
`∑_j θʲz_{t+j} = G_z(I − θA_x)⁻¹x̄_t` for `z_t = G_z x̄_t`. -/
theorem eq_11_10_13a {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t)
    (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    ∑' j, θ ^ j • (G *ᵥ x (t + j)) = G *ᵥ ((1 - θ • A)⁻¹ *ᵥ x t) := by
  have hw := eq_11_10_13_fixed hx hs t
  have hinv : ∑' j, θ ^ j • x (t + j) = (1 - θ • A)⁻¹ *ᵥ x t := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [← hinv, hall_mulVec_tsum G (hs t)]
  refine tsum_congr fun j => ?_
  rw [Matrix.mulVec_smul]

/-- **(11.10.13b)** (LS, p. 423): `∑_j θʲz_{t+j+1} = G_z(I − θA_x)⁻¹A_x x̄_t`. -/
theorem eq_11_10_13b {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ : ℝ} {x : ℕ → Fin n → ℝ} (hx : ∀ t, x (t + 1) = A *ᵥ x t)
    (hs : ∀ t, Summable fun j => θ ^ j • x (t + j)) (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    ∑' j, θ ^ j • (G *ᵥ x (t + j + 1)) = G *ᵥ ((1 - θ • A)⁻¹ *ᵥ (A *ᵥ x t)) := by
  rw [← hx t, ← eq_11_10_13a hx hs hdet (t + 1)]
  refine tsum_congr fun j => ?_
  rw [show t + j + 1 = t + 1 + j by ring]

/-- **(11.10.13c)** (LS, p. 423): with `b_t = A₀ + A₁·z_t + A₂·z_{t+1}`, `z_t = G_z x̄_t` and
`|θ| < 1`, the forward sum in (11.10.8) is
`A₀/(1 − θ) + A₁·G_z(I − θA_x)⁻¹x̄_t + A₂·G_z(I − θA_x)⁻¹A_x x̄_t`. -/
theorem eq_11_10_13c {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin n) ℝ}
    {θ A0 : ℝ} {A1 A2 : Fin m → ℝ} {x : ℕ → Fin n → ℝ} (hθ : |θ| < 1)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t) (hs : ∀ t, Summable fun j => θ ^ j • x (t + j))
    (hdet : IsUnit (1 - θ • A).det) (t : ℕ) :
    laFwd θ (fun s => A0 + A1 ⬝ᵥ (G *ᵥ x s) + A2 ⬝ᵥ (G *ᵥ x (s + 1))) t =
      A0 / (1 - θ) + A1 ⬝ᵥ (G *ᵥ ((1 - θ • A)⁻¹ *ᵥ x t))
        + A2 ⬝ᵥ (G *ᵥ ((1 - θ • A)⁻¹ *ᵥ (A *ᵥ x t))) := by
  have hgeo : HasSum (fun i : ℕ => θ ^ i) (1 - θ)⁻¹ := hasSum_geometric_of_abs_lt_one hθ
  have hGs : ∀ t, Summable fun j => θ ^ j • (G *ᵥ x (t + j)) := by
    intro t
    refine (hall_mulVec_summable G (hs t)).congr fun j => ?_
    rw [Matrix.mulVec_smul]
  have hGs1 : Summable fun j => θ ^ j • (G *ᵥ x (t + j + 1)) := by
    refine (hGs (t + 1)).congr fun j => ?_
    rw [show t + 1 + j = t + j + 1 by ring]
  have e1 := hall_dot_tsum A1 (hGs t)
  have e2 := hall_dot_tsum A2 hGs1
  have s1 := hall_dot_summable A1 (hGs t)
  have s2 := hall_dot_summable A2 hGs1
  rw [eq_11_10_13a hx hs hdet t] at e1
  rw [eq_11_10_13b hx hs hdet t] at e2
  simp only [dotProduct_smul, smul_eq_mul] at e1 e2 s1 s2
  unfold laFwd
  have : (fun j => θ ^ j * (A0 + A1 ⬝ᵥ (G *ᵥ x (t + j)) + A2 ⬝ᵥ (G *ᵥ x (t + j + 1)))) =
      fun j => (A0 * θ ^ j + θ ^ j * A1 ⬝ᵥ (G *ᵥ x (t + j))) +
        θ ^ j * A2 ⬝ᵥ (G *ᵥ x (t + j + 1)) := by
    funext j
    ring
  rw [this, ((hgeo.summable.mul_left A0).add s1).tsum_add s2,
    (hgeo.summable.mul_left A0).tsum_add s1, tsum_mul_left, hgeo.tsum_eq, ← e1, ← e2,
    div_eq_mul_inv]

/-- The jump matrix (11.10.14) on `ℝ^{n+1}` (LS, p. 424): `[0 I; 0 1]`, i.e. ones on the
superdiagonal and in the bottom-right corner. -/
def hallJumpMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  if (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) = n ∧ (j : ℕ) = n) then 1 else 0

/-- The pulse matrix (11.10.15) on `ℝ^{n+1}` (LS, p. 424): `[0 I; 0 0]`. -/
def hallPulseMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j =>
  if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- LS, (11.10.14), p. 424: started at the last unit vector, the jump system has
`x̄_{t,i} = 1` iff `i + t ≥ n`. -/
theorem hall_jump_path (n : ℕ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallJumpMat n *ᵥ x t) :
    ∀ t (i : Fin (n + 1)), x t i = if n ≤ (i : ℕ) + t then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [hx0]
    have hi := i.isLt
    by_cases h : i = Fin.last n
    · subst h
      simp
    · have : ¬ n ≤ (i : ℕ) + 0 := by
        intro h'
        apply h
        ext
        simp only [Fin.val_last]
        omega
      simp [h]
      omega
  | succ t ih =>
    intro i
    rw [hx t]
    simp only [mulVec, dotProduct, ih]
    have hi := i.isLt
    by_cases hin : (i : ℕ) < n
    · rw [sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1))]
      · simp only [hallJumpMat, true_or, ↓reduceIte, one_mul]
        simp only [show (i : ℕ) + 1 + t = i + (t + 1) by ring]
      · intro j _ hj
        have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
        have h2 : ¬ ((i : ℕ) = n ∧ (j : ℕ) = n) := fun h => by omega
        simp [hallJumpMat, h1, h2]
      · intro h
        exact absurd (mem_univ _) h
    · have hin' : (i : ℕ) = n := by omega
      rw [sum_eq_single (Fin.last n)]
      · simp only [hallJumpMat, Fin.val_last, hin', and_self, or_true, ↓reduceIte, one_mul]
        have : n ≤ n + (t + 1) := by omega
        have : n ≤ n + t := by omega
        simp [*]
      · intro j _ hj
        have hjl : (j : ℕ) ≠ n := fun h => hj (Fin.ext (by simp [h]))
        have hj1 : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.isLt; omega
        simp [hallJumpMat, hj1, hjl]
      · intro h
        exact absurd (mem_univ _) h

/-- **(11.10.14)** (LS, p. 424): with `x̄₀` the last unit vector of `ℝ^{n+1}` and
`G_z = [z̄ 0 ⋯ 0]`, `z_t = G_z x̄_t` is `0` for `t < n` and `z̄` for `t ≥ n`. -/
theorem eq_11_10_14 (n : ℕ) (zbar : ℝ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallJumpMat n *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = hallStep n zbar t := by
  rw [hall_jump_path n hx0 hx t 0, hallStep]
  simp only [Fin.val_zero, zero_add]
  split_ifs <;> ring

/-- LS, p. 424 (printed error): with the book's `T × T` matrix (`n + 1 = T`) and `x̄₀ = e_T`,
the jump happens at `t = T − 1`, one period early: `z_{T−1} = z̄`. -/
theorem eq_11_10_14_printed_off_by_one (T : ℕ) (zbar : ℝ)
    {x : ℕ → Fin (T - 1 + 1) → ℝ} (hx0 : x 0 = Pi.single (Fin.last (T - 1)) 1)
    (hx : ∀ t, x (t + 1) = hallJumpMat (T - 1) *ᵥ x t) :
    zbar * x (T - 1) 0 = zbar ∧ ∀ t, t < T - 1 → zbar * x t 0 = 0 := by
  have h := eq_11_10_14 (T - 1) zbar hx0 hx
  refine ⟨by rw [h, hallStep]; simp, fun t ht => ?_⟩
  rw [h, hallStep]
  have : ¬ T - 1 ≤ t := by omega
  simp [this]

/-- LS, p. 424 (corrected): a `(T + 1) × (T + 1)` jump matrix started at `e_{T+1}` switches `z_t`
on exactly at `t = T`, as (11.10.9) requires. -/
theorem eq_11_10_14_corrected (T : ℕ) (zbar : ℝ) {x : ℕ → Fin (T + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last T) 1) (hx : ∀ t, x (t + 1) = hallJumpMat T *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = hallStep T zbar t :=
  eq_11_10_14 T zbar hx0 hx t

/-- LS, (11.10.15), p. 424: the pulse system started at the last unit vector has
`x̄_{t,i} = 1` iff `i + t = n`. -/
theorem hall_pulse_path (n : ℕ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallPulseMat n *ᵥ x t) :
    ∀ t (i : Fin (n + 1)), x t i = if (i : ℕ) + t = n then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [hx0]
    by_cases h : i = Fin.last n
    · subst h
      simp
    · have : (i : ℕ) + 0 ≠ n := by
        intro h'
        apply h
        ext
        simp only [Fin.val_last]
        omega
      simp [h]
      omega
  | succ t ih =>
    intro i
    rw [hx t]
    simp only [mulVec, dotProduct, ih]
    have hi := i.isLt
    by_cases hin : (i : ℕ) < n
    · rw [sum_eq_single (⟨(i : ℕ) + 1, by omega⟩ : Fin (n + 1))]
      · simp only [hallPulseMat, ↓reduceIte, one_mul]
        simp only [show (i : ℕ) + 1 + t = i + (t + 1) by ring]
      · intro j _ hj
        have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
        simp [hallPulseMat, h1]
      · intro h
        exact absurd (mem_univ _) h
    · have h0 : ∀ j : Fin (n + 1), hallPulseMat n i j = 0 := by
        intro j
        have : (j : ℕ) ≠ (i : ℕ) + 1 := by have := j.isLt; omega
        simp [hallPulseMat, this]
      have : (i : ℕ) + (t + 1) ≠ n := by omega
      simp [h0, this]

/-- **(11.10.15)** (LS, p. 424): with the pulse matrix on `ℝ^{n+1}`, `z_t = z̄` at `t = n` and
`0` otherwise: a one-time pulse at `t = n` (the book's `T × T` version pulses at `T − 1`). -/
theorem eq_11_10_15 (n : ℕ) (zbar : ℝ) {x : ℕ → Fin (n + 1) → ℝ}
    (hx0 : x 0 = Pi.single (Fin.last n) 1) (hx : ∀ t, x (t + 1) = hallPulseMat n *ᵥ x t)
    (t : ℕ) : zbar * x t 0 = if t = n then zbar else 0 := by
  rw [hall_pulse_path n hx0 hx t 0]
  simp only [Fin.val_zero, zero_add]
  split_ifs <;> ring

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Growth (LS §11.11, pp. 426–429)

Labour-augmenting technical change `Y_t = F(K_t, A_t n_t)`, `A_{t+1} = µ_{t+1}A_t`, with inelastic
labour `n_t = 1` and variables per effective unit of labour (`k_t = K_t/A_t`, …).

* (11.11.3)–(11.11.4): detrended technology `y = f(k)` and feasibility
  `k_{t+1} = µ_{t+1}⁻¹[f(k_t) + (1 − δ)k_t − g_t − c_t]` (`eq_11_11_3`, `eq_11_11_4`);
* (11.11.6): with `u'(c) = c^{−γ}`, (11.11.5) is `(c_{t+1}/c_t)^γ = βµ_{t+1}^{−γ}R̄_{t+1}`
  (`eq_11_11_6`);
* (11.11.7)–(11.11.9): the steady state `1 = µ^{−γ}β[(1 − τ_k)(f'(k) − δ) + 1]`, equivalently
  `f'(k) = δ + ((1 + ρ)µ^γ − 1)/(1 − τ_k)`, and `R̄ = (1 + ρ)µ^γ` (`eq_11_11_7`, `eq_11_11_8`,
  `eq_11_11_9`);
* comparative statics (pp. 427–428): `R̄` rises and the steady-state capital per effective worker
  falls with `µ` (`growth_Rbar_strictMono`, `growth_k_strictAnti`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.11.3)** (LS, p. 426): with `F` linearly homogeneous and `A_t n_t > 0`,
`Y_t/(A_t n_t) = f(K_t/(A_t n_t))` with `f(k) = F(k, 1)`. -/
theorem eq_11_11_3 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {K A n : ℝ} (hAn : 0 < A * n) :
    F (K, A * n) / (A * n) = F (K / (A * n), 1) := by
  rw [firm_intensive_form hF hAn, mul_div_cancel_left₀ _ hAn.ne']

/-- **(11.11.4)** (LS, p. 426): aggregate feasibility
`G_t + C_t + K_{t+1} = F(K_t, A_t) + (1 − δ)K_t` with `n_t = 1`, `A_{t+1} = µA_t`, `A_t, µ > 0`
becomes `k_{t+1} = µ⁻¹[f(k_t) + (1 − δ)k_t − g_t − c_t]` per effective worker. -/
theorem eq_11_11_4 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {δ μ Kt Kt1 At Gt Ct : ℝ}
    (hA : 0 < At) (hμ : 0 < μ) (hfeas : Gt + Ct + Kt1 = F (Kt, At) + (1 - δ) * Kt) :
    Kt1 / (μ * At) = μ⁻¹ * (F (Kt / At, 1) + (1 - δ) * (Kt / At) - Gt / At - Ct / At) := by
  have h := firm_intensive_form hF (k := Kt) hA
  have hfe : Kt1 = At * F (Kt / At, 1) + (1 - δ) * Kt - Gt - Ct := by rw [← h]; linarith
  rw [hfe]
  field_simp

/-- **(11.11.6)** (LS, p. 427): with `u'(c) = c^{−γ}`, `A_{t+1} = µA_t` and positive
quantities, (11.11.5) `(c_tA_t)^{−γ} = β(c_{t+1}A_{t+1})^{−γ}R̄_{t+1}` is equivalent to
`(c_{t+1}/c_t)^γ = βµ^{−γ}R̄_{t+1}`. -/
theorem eq_11_11_6 {β γ μ ct ct1 At Rb : ℝ} (hc : 0 < ct) (hc1 : 0 < ct1) (hA : 0 < At)
    (hμ : 0 < μ) :
    (ct * At) ^ (-γ) = β * (ct1 * (μ * At)) ^ (-γ) * Rb ↔
      (ct1 / ct) ^ γ = β * μ ^ (-γ) * Rb := by
  rw [Real.mul_rpow hc.le hA.le, Real.mul_rpow hc1.le (by positivity),
    Real.mul_rpow hμ.le hA.le, Real.div_rpow hc1.le hc.le]
  have hAp : 0 < At ^ (-γ) := Real.rpow_pos_of_pos hA _
  have hcp : 0 < ct ^ γ := Real.rpow_pos_of_pos hc _
  have hc1p : 0 < ct1 ^ γ := Real.rpow_pos_of_pos hc1 _
  rw [Real.rpow_neg hc.le, Real.rpow_neg hc1.le]
  constructor
  · intro h
    have h' : (ct ^ γ)⁻¹ = β * (ct1 ^ γ)⁻¹ * μ ^ (-γ) * Rb := by
      have := mul_right_cancel₀ hAp.ne' (show (ct ^ γ)⁻¹ * At ^ (-γ) =
        (β * (ct1 ^ γ)⁻¹ * μ ^ (-γ) * Rb) * At ^ (-γ) by rw [h]; ring)
      exact this
    field_simp at h' ⊢
    linarith
  · intro h
    field_simp at h ⊢
    rw [← h]

/-- **(11.11.7)** (LS, p. 427): in a steady state `c_{t+1} = c_t`, (11.11.6) with constant taxes
reads `1 = µ^{−γ}β[(1 − τ_k)(f'(k) − δ) + 1]`. -/
theorem eq_11_11_7 {β γ μ δ τc τk k c : ℝ} {f' : ℝ → ℝ} (hc : 0 < c) (hτ : 1 + τc ≠ 0)
    (h : (c / c) ^ γ = β * μ ^ (-γ) * eqRbar f' δ τc τc τk k) :
    1 = μ ^ (-γ) * β * eqGrossCap f' δ τk k := by
  rw [div_self hc.ne', Real.one_rpow] at h
  unfold eqRbar at h
  rw [div_self hτ, one_mul] at h
  linarith

/-- **(11.11.8)** (LS, p. 427): with `β = 1/(1 + ρ)`, `ρ > −1`, `µ > 0`, `τ_k ≠ 1`, (11.11.7)
is `f'(k) = δ + ((1 + ρ)µ^γ − 1)/(1 − τ_k)`. -/
theorem eq_11_11_8 {ρ γ μ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hμ : 0 < μ) (hτ : τk ≠ 1) :
    1 = μ ^ (-γ) * (1 / (1 + ρ)) * eqGrossCap f' δ τk k ↔
      f' k = δ + ((1 + ρ) * μ ^ γ - 1) / (1 - τk) := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  have hp : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  rw [Real.rpow_neg hμ.le]
  unfold eqGrossCap
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **(11.11.9)** (LS, p. 427): at the steady state `R̄ = (1 + ρ)µ^γ`, so a rise in the growth
rate `µ` raises `R̄` (for `γ > 0`). -/
theorem eq_11_11_9 {ρ γ μ δ τc τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hμ : 0 < μ)
    (hτc : 1 + τc ≠ 0) (hss : 1 = μ ^ (-γ) * (1 / (1 + ρ)) * eqGrossCap f' δ τk k) :
    eqRbar f' δ τc τc τk k = (1 + ρ) * μ ^ γ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have hp : 0 < μ ^ γ := Real.rpow_pos_of_pos hμ γ
  unfold eqRbar
  rw [div_self hτc, one_mul]
  rw [Real.rpow_neg hμ.le] at hss
  field_simp at hss
  linarith

/-- LS, p. 427: `R̄ = (1 + ρ)µ^γ` is strictly increasing in `µ > 0` when `γ > 0`, `ρ > −1`. -/
theorem growth_Rbar_strictMono {ρ γ : ℝ} (hρ : -1 < ρ) (hγ : 0 < γ) :
    StrictMonoOn (fun μ : ℝ => (1 + ρ) * μ ^ γ) (Set.Ioi 0) := by
  intro a ha b _ hab
  have h1 : 0 < 1 + ρ := by linarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt ha) hab hγ) h1

/-- LS, p. 428: for strictly decreasing `f'`, `γ > 0`, `ρ > −1` and `τ_k < 1`, a higher growth
rate lowers the steady-state capital per effective worker. -/
theorem growth_k_strictAnti {ρ γ δ τk μ μ' k k' : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρ : -1 < ρ) (hγ : 0 < γ) (hτ : τk < 1) (hμ : 0 < μ) (hμμ : μ < μ')
    (hk : f' k = δ + ((1 + ρ) * μ ^ γ - 1) / (1 - τk))
    (hk' : f' k' = δ + ((1 + ρ) * μ' ^ γ - 1) / (1 - τk)) : k' < k := by
  have h1 : 0 < 1 - τk := by linarith
  have hlt : (1 + ρ) * μ ^ γ < (1 + ρ) * μ' ^ γ :=
    growth_Rbar_strictMono hρ hγ hμ (lt_trans hμ hμμ) hμμ
  have : f' k < f' k' := by
    rw [hk, hk']
    have := div_lt_div_of_pos_right (show (1 + ρ) * μ ^ γ - 1 < (1 + ρ) * μ' ^ γ - 1 by
      linarith) h1
    linarith
  exact (StrictAnti.lt_iff_gt hf).mp this

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Elastic labour supply (LS §11.12, pp. 430–436)

* The two Euler equations: (11.12.1) from the no-arbitrage condition and
  `µq_t = βᵗU_{1t}/(1 + τ_{ct})`
  (`eq_11_12_1`), (11.12.2) from (11.5.5) with `n_t < 1` and `w_t = F_{nt}` (`eq_11_12_2`).
* The linearisation (11.12.3)–(11.12.4) reduces to a second-order equation in `k` of the form
  (11.10.2) (`elastic_reduce`).
* Steady state (§11.12.1): (11.12.5) (`eq_11_12_5`), (11.12.8) (`eq_11_12_8`), (11.12.9) with
  `F_k(k, n) = f'(k/n)` (`eq_11_12_9`); the capital–labour ratio is unique for strictly
  decreasing `f'` and does not involve `τ_c`, `τ_n` (`elastic_ratio_unique`); the wedges
  `1 − τ̌_c = (1 − τ_n)/(1 + τ_c)` and `1 + τ̌_k = 1/(1 − τ_k)` (`elastic_wedges`).
* Hansen–Rogerson preferences `U = ln c + B(1 − n)` (§11.12.2): (11.12.11) (`eq_11_12_11`); the
  recursive solution of (11.12.12)–(11.12.14) (`hr_solution`, `hr_solution_unique`);
  comparative statics: a rise in `g` leaves `k̃` and `c` unchanged and raises `n` and `k`
  ("grows the economy", `hr_g_grows`); a rise in `τ_n` leaves `k̃` unchanged and lowers `c`,
  `n` and `k` ("shrinks the economy", `hr_tau_n_shrinks`).
* The dynamic system (11.12.15) (`eq_11_12_15a`, `eq_11_12_15c`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.12.1)** (LS, p. 430): with `µq_t = βᵗU_{1t}/(1 + τ_{ct})` and the no-arbitrage condition
(11.5.2) with `η = F_k`,
`U_{1t}/(1 + τ_{ct}) = βU_{1,t+1}/(1 + τ_{c,t+1})[(1 − τ_{k,t+1})(F_{k,t+1} − δ) + 1]`. -/
theorem eq_11_12_1 {β μ δ qt qt1 U1t U1t1 τct τct1 τkt1 Fk1 : ℝ} (t : ℕ) (hβ : 0 < β)
    (hq : μ * qt = β ^ t * U1t / (1 + τct))
    (hq1 : μ * qt1 = β ^ (t + 1) * U1t1 / (1 + τct1))
    (hna : qt = ((1 - τkt1) * (Fk1 - δ) + 1) * qt1) :
    U1t / (1 + τct) = β * (U1t1 / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  have h : μ * qt = μ * (((1 - τkt1) * (Fk1 - δ) + 1) * qt1) := by rw [hna]
  rw [hq, show μ * (((1 - τkt1) * (Fk1 - δ) + 1) * qt1) =
    ((1 - τkt1) * (Fk1 - δ) + 1) * (μ * qt1) by ring, hq1, pow_succ] at h
  have : β ^ t * (U1t / (1 + τct) - β * (U1t1 / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1))
      = 0 := by
    rw [mul_sub, mul_div_assoc', h]
    ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · linarith

/-- **(11.12.2)** (LS, p. 430): (11.5.5a) and (11.5.5b) with equality (`n_t < 1`) and
`w_t = F_{nt}` give `U_{2t} = (1 − τ_{nt})/(1 + τ_{ct})·F_{nt}U_{1t}`, i.e.
`U_{2t}/U_{1t} = (1 − τ_{nt})/(1 + τ_{ct})·F_{nt}` (here `βt` stands for `βᵗ ≠ 0`). -/
theorem eq_11_12_2 {βt μ q τc τn U1 U2 Fn : ℝ} (hτ : 1 + τc ≠ 0) (hβt : βt ≠ 0)
    (h5a : βt * U1 = μ * q * (1 + τc)) (h5b : βt * U2 = μ * q * Fn * (1 - τn)) :
    U2 = (1 - τn) / (1 + τc) * Fn * U1 := by
  have h : βt * (U2 * (1 + τc) - U1 * Fn * (1 - τn)) = 0 := by
    linear_combination (1 + τc) * h5b - Fn * (1 - τn) * h5a
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hβt
  · field_simp
    linarith

/-- **(11.12.3)–(11.12.4)** (LS, p. 430): solving the linearised labour condition (11.12.4) for
`n_t − n` (with `G_n ≠ 0`) at `t` and `t + 1` and substituting into (11.12.3) gives a
second-order equation in capital of the form (11.10.2), with the coefficients displayed. -/
theorem elastic_reduce {Hk Hk1 Hk2 Hn Hn1 Hz Hz1 Gk Gk1 Gn Gz dk0 dk1 dk2 dn0 dn1 dz0 dz1 : ℝ}
    (hGn : Gn ≠ 0)
    (h3 : Hk * dk0 + Hk1 * dk1 + Hn1 * dn1 + Hk2 * dk2 + Hn * dn0 + Hz * dz0 + Hz1 * dz1 = 0)
    (h4 : Gk * dk0 + Gn * dn0 + Gk1 * dk1 + Gz * dz0 = 0)
    (h4' : Gk * dk1 + Gn * dn1 + Gk1 * dk2 + Gz * dz1 = 0) :
    (Hk2 - Hn1 * Gk1 / Gn) * dk2 + (Hk1 - Hn1 * Gk / Gn - Hn * Gk1 / Gn) * dk1
      + (Hk - Hn * Gk / Gn) * dk0 = -(Hz - Hn * Gz / Gn) * dz0 - (Hz1 - Hn1 * Gz / Gn) * dz1 := by
  have e0 : dn0 = -(Gk * dk0 + Gk1 * dk1 + Gz * dz0) / Gn := by
    field_simp
    linarith
  have e1 : dn1 = -(Gk * dk1 + Gk1 * dk2 + Gz * dz1) / Gn := by
    field_simp
    linarith
  rw [e0, e1] at h3
  field_simp at h3 ⊢
  linarith

/-- **(11.12.5)** (LS, p. 431): at a steady state with `U₁ ≠ 0`, (11.12.1) is
`1 = β[1 + (1 − τ_k)(F_k(k, n) − δ)]`. -/
theorem eq_11_12_5 {β δ τc τk U1 Fk : ℝ} (hU : U1 / (1 + τc) ≠ 0)
    (h : U1 / (1 + τc) = β * (U1 / (1 + τc)) * ((1 - τk) * (Fk - δ) + 1)) :
    1 = β * (1 + (1 - τk) * (Fk - δ)) := by
  have : U1 / (1 + τc) * (1 - β * (1 + (1 - τk) * (Fk - δ))) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hU
  · linarith

/-- **(11.12.8)** (LS, p. 431): with `F(k, n) = nf(k̃)`, `k̃ = k/n`, `n > 0`, the steady-state
feasibility condition (11.12.7) `c + g + δk = F(k, n)` is `(c + g)/n = f(k̃) − δk̃`. -/
theorem eq_11_12_8 {F : ℝ × ℝ → ℝ} (hF : FirmHomogeneous F) {c g δ k n : ℝ} (hn : 0 < n) :
    c + g + δ * k = F (k, n) ↔ (c + g) / n = F (k / n, 1) - δ * (k / n) := by
  rw [firm_intensive_form hF hn]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    field_simp at h
    linarith

/-- **(11.12.9)** (LS, p. 431): since `F_k(k, n) = f'(k̃)`, (11.12.5) with `β = 1/(1 + ρ)` is
`δ + ρ/(1 − τ_k) = f'(k̃)`. -/
theorem eq_11_12_9 {ρ δ τk fk : ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1) :
    1 = 1 / (1 + ρ) * (1 + (1 - τk) * (fk - δ)) ↔ δ + ρ / (1 - τk) = fk := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have h2 : 1 - τk ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ)
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

/-- LS, p. 431: (11.12.9) determines the capital–labour ratio uniquely when `f'` is strictly
decreasing; the condition involves neither `τ_c` nor `τ_n`. -/
theorem elastic_ratio_unique {ρ δ τk x y : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hx : δ + ρ / (1 - τk) = f' x) (hy : δ + ρ / (1 - τk) = f' y) : x = y :=
  hf.injective (hx.symm.trans hy)

/-- LS, p. 431: the wedges `τ̌_c = (τ_n + τ_c)/(1 + τ_c)` and `τ̌_k = τ_k/(1 − τ_k)` satisfy
`(1 − τ_n)/(1 + τ_c) = 1 − τ̌_c` and `1/(1 − τ_k) = 1 + τ̌_k`. -/
theorem elastic_wedges {τc τn τk : ℝ} (hc : 1 + τc ≠ 0) (hk : 1 - τk ≠ 0) :
    (1 - τn) / (1 + τc) = 1 - (τn + τc) / (1 + τc) ∧ 1 / (1 - τk) = 1 + τk / (1 - τk) := by
  constructor <;> field_simp <;> ring

/-- **(11.12.11)** (LS, p. 432): with `U(c, 1 − n) = ln c + B(1 − n)`, `U₁ = 1/c`, `U₂ = B`,
so (11.12.6) with `F_n = f(k̃) − k̃f'(k̃)` reads `Bc = (1 − τ_n)/(1 + τ_c)[f(k̃) − k̃f'(k̃)]`. -/
theorem eq_11_12_11 {B c τc τn w : ℝ} :
    B / (1 / c) = (1 - τn) / (1 + τc) * w ↔ B * c = (1 - τn) / (1 + τc) * w := by
  rw [div_div_eq_mul_div, div_one]

/-- The recursive steady state of (11.12.12)–(11.12.14) given `k̃` (LS, p. 432):
`c = (1 − τ_n)w̃/((1 + τ_c)B)` with `w̃ = f(k̃) − k̃f'(k̃)`, `n = (c + g)/(f(k̃) − δk̃)`,
`k = nk̃`. -/
noncomputable def hrCons (B τc τn w : ℝ) : ℝ := (1 - τn) / (1 + τc) * w / B

/-- Hours in the Hansen–Rogerson steady state. -/
noncomputable def hrHours (B τc τn w g y : ℝ) : ℝ := (hrCons B τc τn w + g) / y

/-- **(11.12.12)–(11.12.14)** (LS, p. 432): with `B ≠ 0` and `y = f(k̃) − δk̃ ≠ 0`, the recursive
values satisfy (11.12.13) and (11.12.14). -/
theorem hr_solution {B τc τn w g y kt : ℝ} (hB : B ≠ 0) (hy : y ≠ 0) :
    B * hrCons B τc τn w = (1 - τn) / (1 + τc) * w ∧
      hrCons B τc τn w = hrHours B τc τn w g y * y - g ∧
      hrHours B τc τn w g y * kt = (hrCons B τc τn w + g) / y * kt := by
  refine ⟨?_, ?_, rfl⟩
  · unfold hrCons
    field_simp
  · unfold hrHours
    field_simp
    ring

/-- LS, p. 432: (11.12.13)–(11.12.14) determine `c` and `n` uniquely (given `k̃`). -/
theorem hr_solution_unique {B τc τn w g y c n : ℝ} (hB : B ≠ 0) (hy : y ≠ 0)
    (h13 : B * c = (1 - τn) / (1 + τc) * w) (h14 : c = n * y - g) :
    c = hrCons B τc τn w ∧ n = hrHours B τc τn w g y := by
  have hc : c = hrCons B τc τn w := by
    unfold hrCons
    rw [eq_div_iff hB, mul_comm]
    exact h13
  refine ⟨hc, ?_⟩
  unfold hrHours
  rw [← hc]
  field_simp
  linarith

/-- LS, pp. 432–433, **"g grows the economy"**: a rise in `g` (financed by lump-sum taxes)
leaves `c` unchanged and, for `y = f(k̃) − δk̃ > 0` and `k̃ > 0`, strictly raises
hours `n` and capital `k = nk̃`. -/
theorem hr_g_grows {B τc τn w y kt g g' : ℝ} (hy : 0 < y) (hkt : 0 < kt) (hg : g < g') :
    hrCons B τc τn w = hrCons B τc τn w ∧
      hrHours B τc τn w g y < hrHours B τc τn w g' y ∧
      hrHours B τc τn w g y * kt < hrHours B τc τn w g' y * kt := by
  have h : hrHours B τc τn w g y < hrHours B τc τn w g' y := by
    unfold hrHours
    exact div_lt_div_of_pos_right (by linarith) hy
  exact ⟨rfl, h, mul_lt_mul_of_pos_right h hkt⟩

/-- LS, pp. 433, **"τ_n shrinks the economy"**: with `B > 0`, `1 + τ_c > 0`, `w̃ > 0`, `y > 0`,
`k̃ > 0`, a rise in `τ_n` strictly lowers consumption, hours and capital (`k̃` is unchanged, being
determined by (11.12.12) alone). -/
theorem hr_tau_n_shrinks {B τc τn τn' w g y kt : ℝ} (hB : 0 < B) (hτc : 0 < 1 + τc)
    (hw : 0 < w) (hy : 0 < y) (hkt : 0 < kt) (hτ : τn < τn') :
    hrCons B τc τn' w < hrCons B τc τn w ∧
      hrHours B τc τn' w g y < hrHours B τc τn w g y ∧
      hrHours B τc τn' w g y * kt < hrHours B τc τn w g y * kt := by
  have hc : hrCons B τc τn' w < hrCons B τc τn w := by
    unfold hrCons
    apply div_lt_div_of_pos_right _ hB
    apply mul_lt_mul_of_pos_right _ hw
    exact div_lt_div_of_pos_right (by linarith) hτc
  have hn : hrHours B τc τn' w g y < hrHours B τc τn w g y := by
    unfold hrHours
    exact div_lt_div_of_pos_right (by linarith) hy
  exact ⟨hc, hn, mul_lt_mul_of_pos_right hn hkt⟩

/-- **(11.12.15a)** (LS, p. 435): with `U₁ = 1/c`, (11.12.1) is `c_{t+1} = βR̄_{t+1}c_t`, where
`R̄_{t+1} = (1 + τ_{ct})/(1 + τ_{c,t+1})[1 + (1 − τ_{k,t+1})(F_{k,t+1} − δ)]` (11.12.15b). -/
theorem eq_11_12_15a {β δ ct ct1 τct τct1 τkt1 Fk1 : ℝ} (hc : 0 < ct) (hc1 : 0 < ct1)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0)
    (h : (1 / ct) / (1 + τct) = β * ((1 / ct1) / (1 + τct1)) * ((1 - τkt1) * (Fk1 - δ) + 1)) :
    ct1 = β * ((1 + τct) / (1 + τct1) * (1 + (1 - τkt1) * (Fk1 - δ))) * ct := by
  field_simp at h ⊢
  linarith

/-- **(11.12.15c)** (LS, p. 435): with `U = ln c + B(1 − n)`, (11.12.2) is
`Bc_t = (1 − τ_{nt})/(1 + τ_{ct})F_n(k_t, n_t)`. -/
theorem eq_11_12_15c {B ct τct τnt Fn : ℝ}
    (h : B / (1 / ct) = (1 - τnt) / (1 + τct) * Fn) : B * ct = (1 - τnt) / (1 + τct) * Fn :=
  eq_11_12_11.mp h

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A two-country model (LS §11.13, pp. 436–446)

* No arbitrage: (11.13.3) in both countries gives equal after-tax rental rates (11.13.4)
  (`eq_11_13_4`), the date-0 condition is the same equality (`tc_date0_iff`), bonds earn the same
  gross return (11.13.5) (`eq_11_13_5`), so portfolios are indeterminate (`tc_portfolio_indet`).
* Debt dynamics (11.13.6)–(11.13.7) add up to world feasibility (11.13.1) (`eq_11_13_1`).
* Euler equations: (11.13.9) and no-arbitrage give the national Euler equations with the factor
  `(1 + τ_{ct})/(1 + τ_{c,t+1})` (`eq_11_13_10`, `eq_11_13_11`), and each implies the other
  (`tc_euler_redundant`). **Correction**: the printed (11.13.10)–(11.13.11) have the inverse factor
  `(1 + τ_{c,t+1})/(1 + τ_{ct})`, which fails whenever `τ_c` changes (`eq_11_13_10_printed_false`).
* Steady states (11.13.12)–(11.13.15) (`eq_11_13_12`, `eq_11_13_15`, `tc_foreign_cons`,
  `eq_11_13_14`) and `c − c* = −2ρB^f` for identical countries (`tc_cons_gap`).
* Initial conditions (11.13.16)–(11.13.19): with no initial taxes and injective `f'`, capital is
  split equally (`tc_initial_equal`); the price of capital (11.13.18) is the common gross return
  (`eq_11_13_18`); (11.13.19) leaves both countries' wealth unchanged (`eq_11_13_19`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.13.4)** (LS, p. 438): the no-arbitrage conditions (11.13.3) for domestic and foreign
capital, with `q_t ≠ 0`, imply `(1 − τ*_{kt})(η*_t − δ) = (1 − τ_{kt})(η_t − δ)`. -/
theorem eq_11_13_4 {δ qt1 qt τk τks η ηs : ℝ} (hq : qt ≠ 0)
    (h : qt1 = ((1 - τk) * (η - δ) + 1) * qt) (hs : qt1 = ((1 - τks) * (ηs - δ) + 1) * qt) :
    (1 - τks) * (ηs - δ) = (1 - τk) * (η - δ) := by
  have : ((1 - τks) * (ηs - δ) - (1 - τk) * (η - δ)) * qt = 0 := by linear_combination h - hs
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 hq

/-- LS, p. 437: the date-0 no-arbitrage condition
`(1 − τ_{k0})η₀ + δτ_{k0} = (1 − τ*_{k0})η*₀ + δτ*_{k0}`
is the equality of after-tax net rentals. -/
theorem tc_date0_iff {δ τk τks η ηs : ℝ} :
    (1 - τk) * η + δ * τk = (1 - τks) * ηs + δ * τks ↔
      (1 - τk) * (η - δ) = (1 - τks) * (ηs - δ) := by
  constructor <;> intro h <;> linarith

/-- **(11.13.5)** (LS, p. 438): the bond no-arbitrage condition `q_t = q_{t+1}R_{t,t+1}` defines
`R_{t,t+1} = q_t/q_{t+1}`, and capital earns the same gross return. -/
theorem eq_11_13_5 {δ qt qt1 τk1 η1 : ℝ} (hq : qt1 ≠ 0)
    (hna : qt = ((1 - τk1) * (η1 - δ) + 1) * qt1) :
    qt = qt1 * (qt / qt1) ∧ qt / qt1 = (1 - τk1) * (η1 - δ) + 1 := by
  refine ⟨by field_simp, ?_⟩
  rw [hna]
  field_simp

/-- LS, p. 438: domestic capital, foreign capital and loans bear the same return, so the present
value of a portfolio's payoff does not depend on its composition: `x` units of domestic capital,
`y` of foreign capital and `b` of bonds bought at `t − 1` pay `q_{t−1}(x + y + b)` in present
value. -/
theorem tc_portfolio_indet {δ qt1 qt τk τks η ηs R x y b : ℝ}
    (h : qt1 = ((1 - τk) * (η - δ) + 1) * qt) (hs : qt1 = ((1 - τks) * (ηs - δ) + 1) * qt)
    (hR : qt1 = qt * R) :
    qt * (((1 - τk) * (η - δ) + 1) * x + ((1 - τks) * (ηs - δ) + 1) * y + R * b) =
      qt1 * (x + y + b) := by
  rw [show qt * (((1 - τk) * (η - δ) + 1) * x + ((1 - τks) * (ηs - δ) + 1) * y + R * b) =
    ((1 - τk) * (η - δ) + 1) * qt * x + ((1 - τks) * (ηs - δ) + 1) * qt * y + qt * R * b by ring,
    ← h, ← hs, ← hR]
  ring

/-- **(11.13.1)** (LS, p. 437): the debt dynamics (11.13.6) and (11.13.7) imply world
feasibility. -/
theorem eq_11_13_1 {δ R Bm B c cs k k1 ks ks1 g gs fk fks : ℝ}
    (h6 : B = R * Bm + c + (k1 - (1 - δ) * k) + g - fk)
    (h7 : cs + (ks1 - (1 - δ) * ks) + gs - R * Bm = fks - B) :
    (c + cs) + (g + gs) + (k1 - (1 - δ) * k) + (ks1 - (1 - δ) * ks) = fk + fks := by
  linarith

/-- **(11.13.10)**, corrected (LS, p. 439): from (11.13.9) `q_t/βᵗ = u'(c_t)/(1 + τ_{ct})` and the
no-arbitrage condition `q_t = [(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]q_{t+1}`,
`u'(c_t) = βu'(c_{t+1})[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1](1 + τ_{ct})/(1 + τ_{c,t+1})`. -/
theorem eq_11_13_10 {β qt qt1 dut dut1 τct τct1 G : ℝ} (t : ℕ) (hβ : 0 < β)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hq : qt / β ^ t = dut / (1 + τct))
    (hq1 : qt1 / β ^ (t + 1) = dut1 / (1 + τct1)) (hna : qt = G * qt1) :
    dut = β * dut1 * G * ((1 + τct) / (1 + τct1)) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  have e0 : qt = β ^ t * (dut / (1 + τct)) := by rw [← hq]; field_simp
  have e1 : qt1 = β ^ (t + 1) * (dut1 / (1 + τct1)) := by
    rw [← hq1]; field_simp
  rw [e0, e1, pow_succ] at hna
  have : β ^ t * (dut / (1 + τct) - β * G * (dut1 / (1 + τct1))) = 0 := by
    linear_combination hna
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · field_simp at h0 ⊢
    linarith

/-- **(11.13.11)**, corrected (LS, p. 439): the same for the foreign country, using
`q_t/βᵗ = µ*u'(c*_t)/(1 + τ*_{ct})` with `µ* ≠ 0`. -/
theorem eq_11_13_11 {β μs qt qt1 dut dut1 τct τct1 G : ℝ} (t : ℕ) (hβ : 0 < β) (hμ : μs ≠ 0)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hq : qt / β ^ t = μs * (dut / (1 + τct)))
    (hq1 : qt1 / β ^ (t + 1) = μs * (dut1 / (1 + τct1))) (hna : qt = G * qt1) :
    dut = β * dut1 * G * ((1 + τct) / (1 + τct1)) := by
  have h := eq_11_13_10 (qt := qt / μs) (qt1 := qt1 / μs) t hβ hτ0 hτ1
    (by rw [div_right_comm, hq, mul_div_cancel_left₀ _ hμ])
    (by rw [div_right_comm, hq1, mul_div_cancel_left₀ _ hμ])
    (by rw [hna]; ring)
  exact h

/-- LS, p. 439: given (11.13.9) at `t` and `t + 1` and equal after-tax gross returns
(11.13.4), the domestic Euler equation implies the foreign one (and symmetrically), so one of
them is redundant. -/
theorem tc_euler_redundant {β μs dut dut1 duts duts1 τct τct1 τcst τcst1 G Gs : ℝ}
    (hβ : 0 < β) (hμ : μs ≠ 0) (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hs0 : 1 + τcst ≠ 0)
    (hs1 : 1 + τcst1 ≠ 0) (h9 : dut / (1 + τct) = μs * (duts / (1 + τcst)))
    (h9' : dut1 / (1 + τct1) = μs * (duts1 / (1 + τcst1))) (hG : G = Gs)
    (heu : dut = β * dut1 * G * ((1 + τct) / (1 + τct1))) :
    duts = β * duts1 * Gs * ((1 + τcst) / (1 + τcst1)) := by
  rw [← hG]
  have e0 : duts = dut / (1 + τct) / μs * (1 + τcst) := by
    rw [h9]; field_simp
  have e1 : duts1 = dut1 / (1 + τct1) / μs * (1 + τcst1) := by
    rw [h9']; field_simp
  rw [e0, e1, heu]
  field_simp

/-- LS, p. 439 (printed error): the printed (11.13.10) with factor `(1 + τ_{c,t+1})/(1 + τ_{ct})`
is incompatible with the corrected equation whenever `τ_c` changes: if `u'(c_{t+1})`, the gross
return `G`, `β` are nonzero and `1 + τ_{ct}`, `1 + τ_{c,t+1}` are distinct positive numbers, both
cannot hold. -/
theorem eq_11_13_10_printed_false {β dut dut1 τct τct1 G : ℝ} (hβ : β ≠ 0) (hdu : dut1 ≠ 0)
    (hG : G ≠ 0) (h0 : 0 < 1 + τct) (h1 : 0 < 1 + τct1) (hne : τct ≠ τct1)
    (hcorr : dut = β * dut1 * G * ((1 + τct) / (1 + τct1))) :
    dut ≠ β * dut1 * G * ((1 + τct1) / (1 + τct)) := by
  intro hpr
  have hk : β * dut1 * G ≠ 0 := mul_ne_zero (mul_ne_zero hβ hdu) hG
  have : (1 + τct) / (1 + τct1) = (1 + τct1) / (1 + τct) :=
    mul_left_cancel₀ hk (hcorr.symm.trans hpr)
  field_simp at this
  have hsq : (1 + τct - (1 + τct1)) * (1 + τct + (1 + τct1)) = 0 := by linear_combination this
  rcases mul_eq_zero.mp hsq with h | h
  · exact hne (by linarith)
  · linarith

/-- **(11.13.12)–(11.13.13)** (LS, p. 439): each country's steady state satisfies
`f'(k) = δ + ρ/(1 − τ_k)` (the one-country (11.6.7)). -/
theorem eq_11_13_12 {ρ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) : f' k = δ + ρ / (1 - τk) :=
  ((eq_11_6_7 hρ hτ).mp hss).symm

/-- **(11.13.15)** (LS, p. 439): in a steady state with `R = 1 + ρ`, the debt dynamics (11.13.6)
give the trade balance `c = f(k) − δk − g − ρB^f`. -/
theorem eq_11_13_15 {ρ δ B c k g fk : ℝ} (h6 : B = (1 + ρ) * B + c + (k - (1 - δ) * k) + g - fk) :
    c = fk - δ * k - g - ρ * B := by
  linarith

/-- LS, p. 439: the foreign steady state from (11.13.7): `c* = f(k*) − δk* − g* + ρB^f`. -/
theorem tc_foreign_cons {ρ δ B cs ks gs fks : ℝ}
    (h7 : cs + (ks - (1 - δ) * ks) + gs - (1 + ρ) * B = fks - B) :
    cs = fks - δ * ks - gs + ρ * B := by
  linarith

/-- **(11.13.14)** (LS, p. 439): steady-state world feasibility
`c + c* = f(k) + f(k*) − δ(k + k*) − (g + g*)`. -/
theorem eq_11_13_14 {ρ δ B c cs k ks g gs fk fks : ℝ} (hc : c = fk - δ * k - g - ρ * B)
    (hcs : cs = fks - δ * ks - gs + ρ * B) : c + cs = fk + fks - δ * (k + ks) - (g + gs) := by
  rw [hc, hcs]
  ring

/-- LS, p. 443: with identical technologies and policies (`k = k*`, `g = g*`), steady-state
consumption differs by `c − c* = −2ρB^f`. -/
theorem tc_cons_gap {ρ δ B c cs k g fk : ℝ} (hc : c = fk - δ * k - g - ρ * B)
    (hcs : cs = fk - δ * k - g + ρ * B) : c - cs = -2 * ρ * B := by
  rw [hc, hcs]
  ring

/-- **(11.13.16)–(11.13.17)** (LS, p. 440): with no initial capital taxes and an injective `f'`,
the initial world capital stock is split equally, `k₀ = k*₀ = (ǩ₀ + ǩ*₀)/2`. -/
theorem tc_initial_equal {δ k0 ks0 kc kcs : ℝ} {f' : ℝ → ℝ} (hf : Function.Injective f')
    (h16 : k0 + ks0 = kc + kcs) (h17 : (1 - 0) * f' k0 + δ * 0 = (1 - 0) * f' ks0 + δ * 0) :
    k0 = (kc + kcs) / 2 ∧ ks0 = (kc + kcs) / 2 := by
  have : f' k0 = f' ks0 := by simpa using h17
  have he := hf this
  constructor <;> linarith

/-- **(11.13.18)** (LS, p. 440): under (11.13.17), the time-0 price of a unit of capital
`p_{k0} = (1 − τ_{k0})f'(k₀) + (1 − δ) + δτ_{k0}` is the same in both countries. -/
theorem eq_11_13_18 {δ τk0 τks0 fk0 fks0 : ℝ}
    (h17 : (1 - τk0) * fk0 + δ * τk0 = (1 - τks0) * fks0 + δ * τks0) :
    (1 - τk0) * fk0 + (1 - δ) + δ * τk0 = (1 - τks0) * fks0 + (1 - δ) + δ * τks0 := by
  linarith

/-- **(11.13.19)** (LS, p. 440): with `B^f₀ = p_{k0}(k₀ − ǩ₀)` and (11.13.16), each country's
time-0 net worth equals the value of its pre-trade capital: the domestic country finances its
capital imports by borrowing. -/
theorem eq_11_13_19 {pk0 k0 ks0 kc kcs : ℝ} (h16 : k0 + ks0 = kc + kcs) :
    pk0 * k0 - pk0 * (k0 - kc) = pk0 * kc ∧ pk0 * ks0 + pk0 * (k0 - kc) = pk0 * kcs := by
  constructor
  · ring
  · have : ks0 + (k0 - kc) = kcs := by linarith
    rw [← mul_add, this]

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Log-linear approximations (LS Appendix 11.A, pp. 448–449)

With `k_t = exp k̃_t`, the steady state is unchanged (`loglin_steady`), and by the chain rule each
coefficient of the log-linear system (11.A.1)–(11.A.2) is the corresponding linear coefficient
times `k̄` (`eq_11_A_1`): `H_{k̃} = H_k·k̄`. Hence the characteristic polynomial (11.A.3) is a
multiple of that of (11.10.3) and has the same roots `λ₁, λ₂` (`eq_11_A_3`), so the
log-linear solution is computed "exactly as before", with the same feedback and feedforward
decay rates. The same scaling `H_{g̃} = H_g·ḡ` applies to `g` (`eq_11_A_1`).
-/

namespace LS.FiscalPoliciesGrowth

/-- LS, p. 448, step 1: `H(exp k̃, …) = 0` at `k̃∞ = log k̄` exactly when `H(k̄, …) = 0`
(`k̄ > 0`): the steady state of the original variables is unchanged. -/
theorem loglin_steady {H : ℝ → ℝ} {kb : ℝ} (hk : 0 < kb) :
    H (Real.exp (Real.log kb)) = 0 ↔ H kb = 0 := by
  rw [Real.exp_log hk]

/-- **(11.A.1)** (LS, p. 448): if `H` has partial derivative `H_k` at `k̄ = exp k̃∞`, then
`k̃ ↦ H(exp k̃)` has derivative `H_k·k̄` at `k̃∞`. -/
theorem eq_11_A_1 {H : ℝ → ℝ} {Hk x : ℝ} (hd : HasDerivAt H Hk (Real.exp x)) :
    HasDerivAt (fun y => H (Real.exp y)) (Hk * Real.exp x) x :=
  hd.comp x (Real.hasDerivAt_exp x)

/-- **(11.A.2)–(11.A.3)** (LS, pp. 448–449): if `φ₀, φ₁, φ₂` factor as
`φ₀(1 − λ₁L)(1 − λ₂L)`, the log-linear coefficients `k̄φᵢ` factor with the same `λ₁, λ₂`. -/
theorem eq_11_A_3 {φ0 φ1 φ2 l1 l2 kb : ℝ} (hφ1 : φ1 = -φ0 * (l1 + l2))
    (hφ2 : φ2 = φ0 * l1 * l2) :
    φ1 * kb = -(φ0 * kb) * (l1 + l2) ∧ φ2 * kb = (φ0 * kb) * l1 * l2 := by
  constructor <;> [rw [hφ1]; rw [hφ2]] <;> ring

/-- LS, p. 449, step 3: for `k̄ ≠ 0`, `k̃` solves the log-linear difference equation with
coefficients `k̄φᵢ` and forcing `b` iff it solves (11.10.2) with coefficients `φᵢ` and forcing
`b/k̄`; so the lag-operator solution (11.10.8) applies unchanged. -/
theorem loglin_solves_iff {φ0 φ1 φ2 kb : ℝ} (hk : kb ≠ 0) (b x : ℕ → ℝ) :
    LaSolves (φ0 * kb) (φ1 * kb) (φ2 * kb) b x ↔ LaSolves φ0 φ1 φ2 (fun t => b t / kb) x := by
  unfold LaSolves
  constructor
  · intro h t
    change _ = b t / kb
    rw [← h t]
    field_simp
  · intro h t
    have : φ0 * x (t + 2) + φ1 * x (t + 1) + φ2 * x t = b t / kb := h t
    rw [eq_div_iff hk] at this
    rw [← this]
    ring

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.1–11.2: tax reforms (LS, pp. 449–452)

The Cobb–Douglas steady state used throughout the exercises: for `f(k) = zk^α`,
`k̄ = (αz/(ρ + δ))^{1/(1−α)}` is the unique positive solution of `αzk^{α−1} = ρ + δ`
(`exCdSteady`, `ex_cd_steady`, `ex_cd_steady_unique`).

**Exercise 11.1** (consumption tax versus lump-sum taxes).
* b: with lump-sum finance the steady state is `ρ + δ = f'(k)` (`exercise_11_1_b`);
* c: only the present value of lump-sum taxes enters the household budget
  (`exercise_11_1_c`);
* d: the constant consumption tax balancing (1) at the old steady state is `τ̄_c = g/c̄`
  (`exercise_11_1_d_tax`), and the old steady state remains an equilibrium path: there is no
  transition (`exercise_11_1_d_steady`);
* e: the delayed tax has the same steady state (`exercise_11_1_e_steady`), but the old steady
  state is no longer an equilibrium path: the Euler equation fails at `t = 9`
  (`exercise_11_1_e_transition`), because `R̄_{10} < 1 + ρ` (`exercise_11_1_e_return`);
* f: the policy of d delivers the constant path, which is optimal among all feasible paths
  (`exercise_11_1_f`), so it is at least as good as e.

**Exercise 11.2** (capital tax versus consumption tax).
* b: steady state `δ + ρ/(1 − τ_k) = f'(k)`, `c = f(k) − δk − g`, `R̄ = 1 + ρ`, and the pre-tax
  net return is `ρ/(1 − τ_k)` (`exercise_11_2_b`);
* c: repealing `τ_k` raises the steady-state capital stock and consumption, leaves `R̄ = 1 + ρ`
  and lowers the pre-tax return to `ρ` (`exercise_11_2_c_capital`, `exercise_11_2_c_cons`,
  `exercise_11_2_c_return`);
* d: the steady-state value is `u(c)/(1 − β)` (`exercise_11_2_d_value`), but from `k̄₀` the new
  steady state cannot be entered at `t = 0`: consumption must first fall below `c̄₁`
  (`exercise_11_2_d_infeasible`), so comparing steady-state utilities ignores the transition.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- The Cobb–Douglas steady state `k̄ = (αz/(ρ + δ))^{1/(1−α)}` (LS, Exercises 11.4–11.14). -/
noncomputable def exCdSteady (z α ρ δ : ℝ) : ℝ := (α * z / (ρ + δ)) ^ (1 / (1 - α))

/-- LS, Exercises 11.4b, 11.5a, 11.6a, 11.7a, 11.14b: for `f(k) = zk^α` with `z > 0`,
`0 < α < 1` and `ρ + δ > 0`, `k̄ = exCdSteady z α ρ δ` is positive and solves
`αzk̄^{α−1} = ρ + δ`. -/
theorem ex_cd_steady {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρδ : 0 < ρ + δ) :
    0 < exCdSteady z α ρ δ ∧ α * z * exCdSteady z α ρ δ ^ (α - 1) = ρ + δ := by
  have hs : 0 < α * z / (ρ + δ) := by positivity
  refine ⟨Real.rpow_pos_of_pos hs _, ?_⟩
  unfold exCdSteady
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  rw [← Real.rpow_mul hs.le, show 1 / (1 - α) * (α - 1) = -1 by field_simp; ring,
    Real.rpow_neg_one]
  field_simp

/-- LS, Exercises 11.4–11.14: every positive solution of `αzk^{α−1} = ρ + δ` is
`exCdSteady z α ρ δ`. -/
theorem ex_cd_steady_unique {z α ρ δ k : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hk : 0 < k) (h : α * z * k ^ (α - 1) = ρ + δ) :
    k = exCdSteady z α ρ δ := by
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  have hpow : k ^ (α - 1) = (α * z / (ρ + δ))⁻¹ := by
    have : α * z ≠ 0 := by positivity
    rw [inv_div]
    field_simp
    linarith
  unfold exCdSteady
  have hb : α * z / (ρ + δ) = (k ^ (α - 1))⁻¹ := by rw [hpow, inv_inv]
  rw [hb, ← Real.rpow_neg hk.le, ← Real.rpow_mul hk.le,
    show -(α - 1) * (1 / (1 - α)) = 1 by field_simp; ring, Real.rpow_one]

/-- At a steady state, feasibility (11.6.1) gives `c = f(k) − δk − g` (LS, Exercises 11.1–11.18). -/
theorem ex_cons_steady (f : ℝ → ℝ) (δ k g : ℝ) : eqCons f δ k g k = f k - δ * k - g := by
  unfold eqCons
  ring

/-- **Exercise 11.1b** (LS, p. 450): with lump-sum finance (`τ_c = τ_k = 0`), `β = 1/(1 + ρ)`,
`ρ > −1` and `u'(c̄) ≠ 0`, `k` is a steady state iff `ρ + δ = f'(k)`. -/
theorem exercise_11_1_b {ρ δ k g : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ↔ ρ + δ = f' k := by
  rw [eq_11_6_6_iff hdu (by norm_num), eq_golden_rule hρ]

/-- **Exercise 11.1c** (LS, p. 450): the timing of lump-sum taxes is irrelevant: two schedules
`τ_h`, `τ'_h` with the same present value give the same household budget set. -/
theorem exercise_11_1_c {q τh τh' inc : ℕ → ℝ} {P S : ℝ} (hP : HasSum (fun t => q t * τh t) P)
    (hP' : HasSum (fun t => q t * τh' t) P) (hinc : Summable fun t => q t * inc t) :
    S ≤ ∑' t, q t * (inc t - τh t) ↔ S ≤ ∑' t, q t * (inc t - τh' t) := by
  rw [doctrine_1_timing hP hP' hinc]

/-- **Exercise 11.1d** (LS, p. 450): at the old steady state (`q_t = βᵗ`, constant `c̄ ≠ 0`)
the constant consumption tax satisfying the government budget (1) is `τ̄_c = g/c̄`. -/
theorem exercise_11_1_d_tax {β τ c g : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : c ≠ 0) :
    ∑' t : ℕ, β ^ t * (τ * c) = ∑' t : ℕ, β ^ t * g ↔ τ = g / c := by
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have h : (1 - β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  constructor
  · intro h1
    have := mul_left_cancel₀ h h1
    field_simp
    linarith
  · intro h1
    rw [h1, div_mul_cancel₀ g hc]

/-- **Exercise 11.1d** (LS, p. 450): a constant consumption tax `τ̄_c` (`1 + τ̄_c ≠ 0`) imposed
from `t = 0` leaves the old steady state `ρ + δ = f'(k̄₀)` an equilibrium path: the constant
path satisfies `H = 0` at every date, so the new steady state is `k̄₀` and there is no
transition. -/
theorem exercise_11_1_d_steady {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g τ g 0 τ = 0 := by
  rw [eq_11_6_6_iff hdu hτ]
  exact (eq_golden_rule hρ).mpr hss

/-- **Exercise 11.1e** (LS, p. 451): the delayed consumption tax has the same steady state as
the lump-sum economy: from `t = 10` on policy is constant, and `H(k, k, k, z, z) = 0` does not
depend on `τ_c`. -/
theorem exercise_11_1_e_steady {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g τ g 0 τ = 0 ↔ ρ + δ = f' k := by
  rw [eq_11_6_6_iff hdu hτ, eq_golden_rule hρ]

/-- **Exercise 11.1e** (LS, p. 451): under the delayed tax (`τ_{c9} = 0`, `τ_{c,10} = τ̄ ≠ 0`)
the old steady state is not an equilibrium path: at `t = 9` the constant path gives
`H = u'(c̄)τ̄/(1 + τ̄) ≠ 0`, so the economy has a nontrivial transition. -/
theorem exercise_11_1_e_transition {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hτ : 1 + τ ≠ 0) (hτ0 : τ ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 τ ≠ 0 := by
  have hg : 1 / (1 + ρ) * eqGrossCap f' δ 0 k = 1 := ((eq_golden_rule hρ).mpr hss).symm
  have h1 : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 τ =
      du (eqCons f δ k g k) * τ / (1 + τ) := by
    unfold eqH
    rw [show 1 / (1 + ρ) * (du (eqCons f δ k g k) / (1 + τ)) * eqGrossCap f' δ 0 k =
      du (eqCons f δ k g k) / (1 + τ) * (1 / (1 + ρ) * eqGrossCap f' δ 0 k) by ring, hg]
    field_simp
    ring
  rw [h1]
  exact div_ne_zero (mul_ne_zero hdu hτ0) hτ

/-- **Exercise 11.1e** (LS, p. 451): the rise of `τ_c` at `t = 10` (`0 < τ̄`) lowers
`R̄_{10}` strictly below the untaxed steady-state return `1 + ρ`. -/
theorem exercise_11_1_e_return {ρ δ k τ : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : 0 < τ)
    (hss : ρ + δ = f' k) : eqRbar f' δ 0 τ 0 k < 1 + ρ := by
  have hG : eqGrossCap f' δ 0 k = 1 + ρ := by
    unfold eqGrossCap
    linarith
  rw [← hG]
  exact doctrine_3_rise_lowers (by norm_num) hτ (by rw [hG]; linarith)

/-- **Exercise 11.1f** (LS, p. 451): the constant path `k_t = k̄₀` delivered by policy d is
optimal among all feasible paths from `k̄₀` (with `g` deducted from output), when `u` and `f` are
concave on `[0, ∞)`, `u'(c̄) ≥ 0`, `ρ > 0` and `ρ + δ = f'(k̄₀)`. In particular it is at least as
good as the allocation of policy e. -/
theorem exercise_11_1_f {ρ δ kb g : ℝ} {u f du df : ℝ → ℝ} {k' : ℕ → ℝ} (hρ : 0 < ρ)
    (hu : ConcaveOn ℝ (Set.Ici 0) u) (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hdu : HasDerivAt u (du (eqCons f δ kb g kb)) (eqCons f δ kb g kb))
    (hdf : HasDerivAt f (df kb) kb) (hdu0 : 0 ≤ du (eqCons f δ kb g kb)) (hk : 0 ≤ kb)
    (hc : 0 ≤ eqCons f δ kb g kb) (hss : ρ + δ = df kb)
    (h0 : k' 0 = kb) (hk' : ∀ t, 0 ≤ k' t) (hc' : ∀ t, 0 ≤ eqCons f δ (k' t) g (k' (t + 1)))
    (hs' : Summable fun t => (1 / (1 + ρ)) ^ t * u (eqCons f δ (k' t) g (k' (t + 1)))) :
    ∑' t, (1 / (1 + ρ)) ^ t * u (eqCons f δ (k' t) g (k' (t + 1))) ≤
      ∑' t : ℕ, (1 / (1 + ρ)) ^ t * u (eqCons f δ kb g kb) := by
  have hβ0 : 0 ≤ 1 / (1 + ρ) := by positivity
  have hβ1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hR : df kb + 1 - δ = 1 + ρ := by linarith
  have key := doctrine_1_planner_optimal (k := fun _ => kb) (g := fun _ => g) (k' := k') hβ0 hu hf
    (fun _ => hdu) (fun _ => hdf) (fun _ => hdu0) (fun _ => by rw [hR]; linarith) (fun _ => hk)
    (fun _ => hc) (fun _ => by rw [hR]; field_simp) ?_ h0 hk' hc' ?_ hs'
  · exact key
  · have ht : Tendsto (fun T : ℕ => (1 / (1 + ρ)) ^ T) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
    have := ht.mul_const (du (eqCons f δ kb g kb) * (df kb + 1 - δ) * kb)
    rw [zero_mul] at this
    refine this.congr (fun T => ?_)
    ring
  · exact (summable_geometric_of_lt_one hβ0 hβ1).mul_right _

/-- **Exercise 11.2b** (LS, p. 452): at a steady state with a constant capital tax `τ_k ≠ 1`,
`β = 1/(1 + ρ)`: `δ + ρ/(1 − τ_k) = f'(k)`, `c = f(k) − δk − g`, `R̄ = 1 + ρ`, and the pre-tax
net return on capital is `f'(k) − δ = ρ/(1 − τ_k)`. -/
theorem exercise_11_2_b {ρ δ τk k g : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) :
    δ + ρ / (1 - τk) = f' k ∧ eqCons f δ k g k = f k - δ * k - g ∧
      eqRbar f' δ 0 0 τk k = 1 + ρ ∧ f' k - δ = ρ / (1 - τk) := by
  have h7 := (eq_11_6_7 hρ hτ).mp hss
  exact ⟨h7, ex_cons_steady f δ k g, eq_11_6_10 hρ (by norm_num) hss, by linarith⟩

/-- **Exercise 11.2c** (LS, p. 452): repealing a capital tax `0 < τ_k < 1` raises the
steady-state capital stock (`ρ > 0`, `f'` strictly decreasing). -/
theorem exercise_11_2_c_capital {ρ δ τk k0 k1 : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρ : 0 < ρ) (hτ0 : 0 < τk) (hτ1 : τk < 1) (h0 : δ + ρ / (1 - τk) = f' k0)
    (h1 : ρ + δ = f' k1) : k0 < k1 :=
  doctrine_4_steady_lower hf hρ hτ0 hτ1 (by rw [sub_zero, div_one]; linarith) h0

/-- **Exercise 11.2c** (LS, p. 452): steady-state consumption `f(k) − δk − g` rises with the
capital stock below the golden rule: for `f` concave on `[0, ∞)`, `0 ≤ k₀ < k₁` and
`f'(k₁) > δ`, `c̄(k₀) < c̄(k₁)`. -/
theorem exercise_11_2_c_cons {δ k0 k1 g f1 : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hd : HasDerivAt f f1 k1) (hk0 : 0 ≤ k0) (hlt : k0 < k1) (hδ : δ < f1) :
    eqCons f δ k0 g k0 < eqCons f δ k1 g k1 := by
  have h := DPExtensions.EulerTransversality.concave_tangent hf
    (Set.mem_Ici.mpr (hk0.trans hlt.le)) (Set.mem_Ici.mpr hk0) hd
  rw [ex_cons_steady, ex_cons_steady]
  nlinarith

/-- **Exercise 11.2c** (LS, p. 452): in both steady states `R̄ = 1 + ρ`, while the pre-tax net
return falls from `ρ/(1 − τ_k)` to `ρ` when `0 < τ_k < 1` and `ρ > 0`. -/
theorem exercise_11_2_c_return {ρ τk : ℝ} (hρ : 0 < ρ) (hτ0 : 0 < τk) (hτ1 : τk < 1) :
    ρ < ρ / (1 - τk) := by
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- **Exercise 11.2d** (LS, p. 452): the discounted utility of a constant consumption stream is
`∑ βᵗu(c) = u(c)/(1 − β)`. -/
theorem exercise_11_2_d_value {β uc : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∑' t : ℕ, β ^ t * uc = uc / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  field_simp

/-- **Exercise 11.2d** (LS, p. 452): starting from `k₀ = k̄₀ < k̄₁` with `f` strictly increasing
and `δ < 1`, the new steady state cannot be entered at `t = 0`: choosing `k₁ = k̄₁` leaves
consumption strictly below `c̄₁`. Comparing `u(c̄)/(1 − β)` across steady states ignores this
transition. -/
theorem exercise_11_2_d_infeasible {δ k0 k1 g : ℝ} {f : ℝ → ℝ} (hf : StrictMono f) (hδ : δ < 1)
    (hlt : k0 < k1) : eqCons f δ k0 g k1 < eqCons f δ k1 g k1 := by
  unfold eqCons
  have := hf hlt
  nlinarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.3–11.4: investment-specific change and a capital levy (LS, pp. 453–455)

**Exercise 11.3** (`c_t + x_t ≤ f(k_t)`, `k_{t+1} = (1 − δ)k_t + ψ_t x_t`), so that
`c_t = f(k_t) − (k_{t+1} − (1 − δ)k_t)/ψ_t` (`exPsiCons`).
* a: the planner's first-order condition in `k_{t+1}` (`exercise_11_3_a_foc`); with constant
  `ψ` the steady state is `ψf'(k) = ρ + δ` (`exercise_11_3_a_steady`); a permanent rise in `ψ`
  raises `k` and `c` (`exercise_11_3_a_capital`, `exercise_11_3_a_cons`), and for
  `f(k) = zk^α` it raises `x` (`exercise_11_3_a_invest_cd`);
* b: the state is `(k_t, s_t)` with `s_t = 4 − t` (truncated) the time until the switch:
  `ψ_t` is a function of `s_t` and `s_{t+1} = s_t − 1` (`exercise_11_3_b`);
* c–d: with `q_t = βᵗu'(c_t)`, `η_t = f'(k_t)` and price of installed capital `1/ψ_t`, the
  household's no-arbitrage condition is the planner's Euler equation (`exercise_11_3_d`);
* e: the old steady state is not optimal after the switch: the constant path violates the
  Euler equation at every `t ≥ 4` (`exercise_11_3_e`).

**Exercise 11.4** (`f(k) = Ak^α`, one-time capital levy).
* b: the initial steady state is `exCdSteady A α ρ δ` (`exercise_11_4_b`);
* c: a levy at `T = 0` falls on the given `k₀` and is lump-sum: the constant path `k̄` remains
  an equilibrium with `c = f(k̄) − δk̄ − g > 0` and `R̄ = 1 + ρ` (`exercise_11_4_c_path`), and
  the levy rate solves `φk̄ = ∑ βᵗg`, i.e. `φ = g/((1 − β)k̄)` (`exercise_11_4_c_levy`);
* d: a foreseen levy at `T = 10` multiplies the gross return on `k_{10}` by `1 − φ`, so the
  constant path violates the Euler equation at `t = 9` (`exercise_11_4_d_distorts`); from
  `t = 10` on there are no taxes and the steady state is again `k̄` (`exercise_11_4_b`).
-/

namespace LS.FiscalPoliciesGrowth

/-- Consumption in Exercise 11.3 (LS, p. 453): `c_t = f(k_t) − (k_{t+1} − (1 − δ)k_t)/ψ_t`. -/
noncomputable def exPsiCons (f : ℝ → ℝ) (δ ψ kt kt1 : ℝ) : ℝ := f kt - (kt1 - (1 - δ) * kt) / ψ

/-- **Exercise 11.3a** (LS, p. 453): the derivative of
`βᵗu(c_t) + β^{t+1}u(c_{t+1})` in `k_{t+1}` is
`βᵗ[−u'(c_t)/ψ_t + βu'(c_{t+1})(f'(k_{t+1}) + (1 − δ)/ψ_{t+1})]`; setting it to zero is the
planner's Euler equation. -/
theorem exercise_11_3_a_foc {β δ ψ ψ1 kt kt2 x : ℝ} {u f du : ℝ → ℝ} {f1 : ℝ} (t : ℕ)
    (hu0 : HasDerivAt u (du (exPsiCons f δ ψ kt x)) (exPsiCons f δ ψ kt x))
    (hu1 : HasDerivAt u (du (exPsiCons f δ ψ1 x kt2)) (exPsiCons f δ ψ1 x kt2))
    (hf : HasDerivAt f f1 x) :
    HasDerivAt (fun y => β ^ t * u (exPsiCons f δ ψ kt y) + β ^ (t + 1) *
      u (exPsiCons f δ ψ1 y kt2))
      (β ^ t * (-(du (exPsiCons f δ ψ kt x)) / ψ + β * du (exPsiCons f δ ψ1 x kt2) *
        (f1 + (1 - δ) / ψ1))) x := by
  have hc0 : HasDerivAt (fun y => exPsiCons f δ ψ kt y) (-(1 / ψ)) x :=
    ((((hasDerivAt_id' x).sub_const ((1 - δ) * kt)).div_const ψ).const_sub (f kt)).congr_deriv
      (by ring)
  have hc1 : HasDerivAt (fun y => exPsiCons f δ ψ1 y kt2) (f1 + (1 - δ) / ψ1) x :=
    (hf.sub ((((hasDerivAt_id' x).const_mul (1 - δ)).const_sub kt2).div_const ψ1)).congr_deriv
      (by ring)
  have h0 := (hu0.comp x hc0).const_mul (β ^ t)
  have h1 := (hu1.comp x hc1).const_mul (β ^ (t + 1))
  exact (h0.add h1).congr_deriv (by rw [pow_succ]; ring)

/-- **Exercise 11.3a** (LS, p. 453): with constant `ψ > 0`, `β = 1/(1 + ρ)`, `ρ > −1` and
`u'(c̄) ≠ 0`, the constant path `k` satisfies the Euler equation
`u'(c)/ψ = βu'(c)(f'(k) + (1 − δ)/ψ)` iff `ψf'(k) = ρ + δ`. -/
theorem exercise_11_3_a_steady {ρ δ ψ duc fk : ℝ} (hρ : -1 < ρ) (hψ : 0 < ψ) (hdu : duc ≠ 0) :
    duc / ψ = 1 / (1 + ρ) * duc * (fk + (1 - δ) / ψ) ↔ ψ * fk = ρ + δ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    have e : fk = (ρ + δ) / ψ := by field_simp; linarith
    rw [e]
    field_simp
    ring

/-- **Exercise 11.3a** (LS, p. 453): a permanent rise `ψ₁ < ψ₂` raises the steady-state
capital stock when `f'` is strictly decreasing and `ρ + δ > 0`. -/
theorem exercise_11_3_a_capital {ρ δ ψ1 ψ2 k1 k2 : ℝ} {f' : ℝ → ℝ} (hf : StrictAnti f')
    (hρδ : 0 < ρ + δ) (hψ1 : 0 < ψ1) (hψ : ψ1 < ψ2) (h1 : ψ1 * f' k1 = ρ + δ)
    (h2 : ψ2 * f' k2 = ρ + δ) : k1 < k2 := by
  have hψ2 : 0 < ψ2 := hψ1.trans hψ
  have e1 : f' k1 = (ρ + δ) / ψ1 := by field_simp; linarith
  have e2 : f' k2 = (ρ + δ) / ψ2 := by field_simp; linarith
  have : f' k2 < f' k1 := by
    rw [e1, e2]
    exact div_lt_div_of_pos_left hρδ hψ1 hψ
  exact hf.lt_iff_gt.mp this

/-- **Exercise 11.3a** (LS, p. 453): steady-state consumption `c = f(k) − δk/ψ` rises with `ψ`:
if `f` is concave on `[0, ∞)`, `0 < ψ₁ < ψ₂`, `0 < k₁ < k₂`, `ψ₂f'(k₂) = ρ + δ`, `ρ ≥ 0` and
`δ > 0`, then `c₁ < c₂`. -/
theorem exercise_11_3_a_cons {ρ δ ψ1 ψ2 k1 k2 f2 : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hd : HasDerivAt f f2 k2) (hρ : 0 ≤ ρ) (hδ : 0 < δ)
    (hψ1 : 0 < ψ1) (hψ : ψ1 < ψ2) (hk1 : 0 < k1) (hk : k1 < k2) (h2 : ψ2 * f2 = ρ + δ) :
    exPsiCons f δ ψ1 k1 k1 < exPsiCons f δ ψ2 k2 k2 := by
  have hψ2 : 0 < ψ2 := hψ1.trans hψ
  have ht := DPExtensions.EulerTransversality.concave_tangent hf
    (Set.mem_Ici.mpr (hk1.trans hk).le) (Set.mem_Ici.mpr hk1.le) hd
  have hc : ∀ ψ k, 0 < ψ → exPsiCons f δ ψ k k = f k - δ * k / ψ := by
    intro ψ k hψ
    unfold exPsiCons
    ring
  rw [hc ψ1 k1 hψ1, hc ψ2 k2 hψ2]
  have hf2 : f2 = (ρ + δ) / ψ2 := by field_simp; linarith
  have hlow : δ / ψ2 * (k2 - k1) ≤ f k2 - f k1 := by
    have : δ / ψ2 ≤ f2 := by rw [hf2]; exact div_le_div_of_nonneg_right (by linarith) hψ2.le
    nlinarith
  have hinv : δ * k1 / ψ2 < δ * k1 / ψ1 := div_lt_div_of_pos_left (by positivity) hψ1 hψ
  have e : δ * k2 / ψ2 = δ / ψ2 * (k2 - k1) + δ * k1 / ψ2 := by ring
  linarith

/-- **Exercise 11.3a** (LS, p. 453), `f(k) = zk^α`: the steady state with `ψ` is
`exCdSteady (zψ) α ρ δ`, and steady-state investment `x = δk/ψ` is strictly increasing in
`ψ > 0`. -/
theorem exercise_11_3_a_invest_cd {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρδ : 0 < ρ + δ) (hδ : 0 < δ) :
    StrictMonoOn (fun ψ => δ * exCdSteady (z * ψ) α ρ δ / ψ) (Set.Ioi 0) := by
  have hα : (1 : ℝ) - α ≠ 0 := (by linarith : (0 : ℝ) < 1 - α).ne'
  set C : ℝ := (α * z / (ρ + δ)) ^ (1 / (1 - α))
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have key : ∀ ψ : ℝ, 0 < ψ → δ * exCdSteady (z * ψ) α ρ δ / ψ =
      δ * C * ψ ^ (α / (1 - α)) := by
    intro ψ hψ
    unfold exCdSteady
    rw [show α * (z * ψ) / (ρ + δ) = α * z / (ρ + δ) * ψ by ring,
      Real.mul_rpow (by positivity) hψ.le,
      show α / (1 - α) = 1 / (1 - α) - 1 by field_simp; ring,
      Real.rpow_sub hψ, Real.rpow_one]
    field_simp
    rfl
  intro a ha b hb hab
  simp only [key a ha, key b hb]
  have hexp : 0 < α / (1 - α) := div_pos hα0 (by linarith)
  have := Real.rpow_lt_rpow (le_of_lt ha) hab hexp
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- `ψ_t` of Exercise 11.3 (LS, p. 453): `1` for `t < 4`, `2` for `t ≥ 4`. -/
def exPsi (t : ℕ) : ℝ := if t < 4 then 1 else 2

/-- **Exercise 11.3b** (LS, p. 453): with the clock `s_t = 4 − t` (truncated at `0`), `ψ_t` is a
function of `s_t` (`2` if `s_t = 0`, else `1`) and `s_{t+1} = s_t − 1`; so `(k_t, s_t)` is a
state for the planner's Bellman equation. -/
theorem exercise_11_3_b (t : ℕ) :
    exPsi t = (if 4 - t = 0 then 2 else 1) ∧ 4 - (t + 1) = 4 - t - 1 := by
  refine ⟨?_, by omega⟩
  unfold exPsi
  by_cases h : t < 4
  · have h' : ¬ (4 - t = 0) := by omega
    simp only [h, h', ↓reduceIte]
  · have h' : 4 - t = 0 := by omega
    simp only [h, h', ↓reduceIte]

/-- **Exercise 11.3c–d** (LS, pp. 453–454): with prices `q_t = βᵗu'(c_t)`, rental `η = f'(k)`
and price `1/ψ_t` of a unit of installed capital, the household's no-arbitrage condition
`q_t/ψ_t = q_{t+1}(η_{t+1} + (1 − δ)/ψ_{t+1})` is the planner's Euler equation. -/
theorem exercise_11_3_d {β δ ψ ψ1 dut dut1 η1 qt qt1 : ℝ} (t : ℕ) (hβ : 0 < β)
    (hq : qt = β ^ t * dut) (hq1 : qt1 = β ^ (t + 1) * dut1) :
    qt / ψ = qt1 * (η1 + (1 - δ) / ψ1) ↔ dut / ψ = β * dut1 * (η1 + (1 - δ) / ψ1) := by
  have hb : 0 < β ^ t := pow_pos hβ t
  rw [hq, hq1, pow_succ]
  constructor
  · intro h
    have : β ^ t * (dut / ψ) = β ^ t * (β * dut1 * (η1 + (1 - δ) / ψ1)) := by
      rw [← mul_div_assoc, h]
      ring
    exact mul_left_cancel₀ hb.ne' this
  · intro h
    rw [mul_div_assoc, h]
    ring

/-- **Exercise 11.3e** (LS, p. 454): if `k̄` is the old steady state (`f'(k̄) = ρ + δ`,
`ρ + δ ≠ 0`), the constant path violates the Euler equation for `t ≥ 4` (`ψ = 2`), so the
economy must move away from `k̄`. -/
theorem exercise_11_3_e {ρ δ duc fk : ℝ} (hρ : -1 < ρ) (hρδ : ρ + δ ≠ 0) (hdu : duc ≠ 0)
    (hss : fk = ρ + δ) : duc / 2 ≠ 1 / (1 + ρ) * duc * (fk + (1 - δ) / 2) := by
  intro h
  have := (exercise_11_3_a_steady hρ (by norm_num : (0 : ℝ) < 2) hdu).mp h
  apply hρδ
  linarith

/-- **Exercise 11.4b** (LS, p. 455): with `f(k) = Ak^α`, no taxes, `β = 1/(1 + ρ)`,
`ρ + δ > 0`: a positive `k` is a steady state iff `k = exCdSteady A α ρ δ`. -/
theorem exercise_11_4_b {A α ρ δ k : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : -1 < ρ) (hρδ : 0 < ρ + δ) (hk : 0 < k) :
    1 = 1 / (1 + ρ) * eqGrossCap (fun x => α * A * x ^ (α - 1)) δ 0 k ↔
      k = exCdSteady A α ρ δ := by
  rw [eq_golden_rule hρ]
  constructor
  · intro h
    exact ex_cd_steady_unique hA hα0 hα1 hk h.symm
  · intro h
    rw [h]
    exact (ex_cd_steady hA hα0 hα1 hρδ).2.symm

/-- **Exercise 11.4c** (LS, p. 455): a levy at `T = 0` is lump-sum, so from the old steady
state `k̄` (`ρ + δ = f'(k̄)`) the constant path remains an equilibrium after `g` rises:
`H = 0` at every date, consumption `c = f(k̄) − δk̄ − g` is positive when `g + δk̄ < f(k̄)`, and
`R̄ = 1 + ρ`. -/
theorem exercise_11_4_c_path {ρ δ k g : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : du (eqCons f δ k g k) ≠ 0) (hss : ρ + δ = f' k) (hg : g + δ * k < f k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ∧ 0 < eqCons f δ k g k ∧
      eqRbar f' δ 0 0 0 k = 1 + ρ := by
  refine ⟨(exercise_11_1_b hρ hdu).mpr hss, ?_, ?_⟩
  · rw [ex_cons_steady]
    linarith
  · exact eq_11_6_10 hρ (by norm_num) ((eq_golden_rule hρ).mpr hss)

/-- **Exercise 11.4c** (LS, p. 455): at the steady state (`q_t = βᵗ`), the levy at `T = 0`
finances `g` forever iff `φk̄ = ∑ βᵗg`, i.e. `φ = g/((1 − β)k̄)`. -/
theorem exercise_11_4_c_levy {β g φ k : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : k ≠ 0) :
    φ * k = ∑' t : ℕ, β ^ t * g ↔ φ = g / ((1 - β) * k) := by
  rw [exercise_11_2_d_value hβ0 hβ1]
  have h1 : 1 - β ≠ 0 := by linarith
  constructor
  · intro h
    field_simp
    rw [eq_div_iff h1] at h
    linarith
  · intro h
    rw [h]
    field_simp

/-- **Exercise 11.4d** (LS, p. 455): a levy `φ ≠ 0` at `T = 10` multiplies the gross return on
`k_{10}` by `1 − φ`; at the old steady state (`ρ + δ = f'(k̄)`, `u'(c̄) ≠ 0`) the Euler equation
`u'(c_9) = βu'(c_{10})(1 − φ)(f'(k_{10}) + 1 − δ)` fails for the constant path. -/
theorem exercise_11_4_d_distorts {ρ δ φ duc fk : ℝ} (hρ : -1 < ρ) (hφ : φ ≠ 0) (hdu : duc ≠ 0)
    (hss : ρ + δ = fk) : duc ≠ 1 / (1 + ρ) * duc * ((1 - φ) * (fk + 1 - δ)) := by
  intro h
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : 1 / (1 + ρ) * duc * ((1 - φ) * (fk + 1 - δ)) = duc * (1 - φ) := by
    rw [show fk + 1 - δ = 1 + ρ by linarith]
    field_simp
  rw [e] at h
  have : duc * φ = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hdu h0
  · exact hφ h0

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.5–11.6: the golden rule, a jump in `g`, and trade and growth (LS, pp. 456–458)

Two tools: net output `f(k) − ak` is strictly increasing on `[lo, hi]` when `f' > a` on
`(lo, hi)` (`ex_net_strictMonoOn`), and for `f(k) = zk^α` the marginal product `αzk^{α−1}` is
strictly decreasing on `(0, ∞)` (`ex_cd_marginal_strictAntiOn`).

**Exercise 11.5** (`u = log`, `f(k) = zk^α`, lump-sum taxes).
* a: the steady state is `exCdSteady z α ρ δ` (`exercise_11_4_b` with `A = z`);
* b: the golden rule `k̃ = exCdSteady z α 0 δ` exceeds `k̄` because `ρ > 0`
  (`exercise_11_5_b_capital`), and `c̃ > c̄` (`exercise_11_5_b_cons`): impatience makes the
  planner stop accumulating before net output is maximal;
* c: when `g` jumps to `c̄/2`, `k_t = k̄` for all `t`, `c_t = c̄/2` and `R̄ = 1 + ρ`
  (`exercise_11_5_c`; optimality from `exercise_11_1_f`).

**Exercise 11.6** (CRRA, `f(k) = zk^α`).
* Part I: `k̄ = exCdSteady z α ρ δ`; the steady-state `R̄ = 1 + ρ` (`exercise_11_6_c`); below the
  steady state `R̄_{t+1} > 1 + ρ` (`exercise_11_6_d`) and consumption rises
  (`exercise_11_6_b_cons`).
* Part II (small open economy, `R = β⁻¹`): the bond and capital Euler equations force
  `f'(k_{t+1}) = ρ + δ`, so `k` jumps to `k̄` (`exercise_11_6_open_capital`) and consumption is
  constant (`exercise_11_6_open_cons`); the plan `k_t = k̄`, `B_t = k̄ − k⁰`,
  `c = f(k̄) − δk̄ − ρ(k̄ − k⁰)` is feasible (`exercise_11_6_open_plan`); and welfare is at least as
  high as under any closed-economy plan (`exercise_11_6_welfare`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- Net output `f(k) − ak` is strictly increasing on `[lo, hi]` (`0 < lo`) when `f` has
derivative `f'` on `(0, ∞)` and `f' > a` on `(lo, hi)` (LS, Exercises 11.2, 11.5, 11.13). -/
theorem ex_net_strictMonoOn {f f' : ℝ → ℝ} {a lo hi : ℝ} (hlo : 0 < lo)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo lo hi, a < f' x) :
    StrictMonoOn (fun x => f x - a * x) (Set.Icc lo hi) := by
  have hd' : ∀ x, 0 < x → HasDerivAt (fun x => f x - a * x) (f' x - a) x := fun x hx =>
    ((hd x hx).sub ((hasDerivAt_id' x).const_mul a)).congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc lo hi) ?_ ?_
  · intro x hx
    exact (hd' x (hlo.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hd' x (hlo.trans hx.1)).deriv]
    linarith [hpos x hx]

/-- For `f(k) = zk^α` (`z > 0`, `0 < α < 1`) the marginal product `αzk^{α−1}` is strictly
decreasing on `(0, ∞)` (LS, Exercises 11.4–11.14). -/
theorem ex_cd_marginal_strictAntiOn {z α : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAntiOn (fun x => α * z * x ^ (α - 1)) (Set.Ioi 0) := by
  intro a ha b _ hab
  have := Real.rpow_lt_rpow_of_neg ha hab (by linarith : α - 1 < 0)
  exact mul_lt_mul_of_pos_left this (by positivity)

/-- `f(k) = zk^α` has derivative `αzk^{α−1}` at every `k > 0`. -/
theorem ex_cd_hasDerivAt {z α x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => z * x ^ α) (α * z * x ^ (α - 1)) x :=
  ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul z).congr_deriv (by ring)

/-- **Exercise 11.5b** (LS, p. 456): the golden-rule capital stock `k̃ = exCdSteady z α 0 δ`
(`αzk̃^{α−1} = δ`) strictly exceeds the steady state `k̄ = exCdSteady z α ρ δ` when `ρ > 0`. -/
theorem exercise_11_5_b_capital {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) : exCdSteady z α ρ δ < exCdSteady z α 0 δ := by
  obtain ⟨h1, e1⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < 0 + δ)
  refine lt_of_not_ge fun hle => ?_
  have := Real.rpow_le_rpow_of_nonpos h2 hle (by linarith : α - 1 ≤ 0)
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ α * z)
  linarith

/-- **Exercise 11.5b** (LS, p. 456): golden-rule consumption exceeds steady-state consumption,
`c̄ = f(k̄) − δk̄ < c̃ = f(k̃) − δk̃`, for `f(k) = zk^α` and `ρ > 0`. -/
theorem exercise_11_5_b_cons {z α ρ δ : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    z * exCdSteady z α ρ δ ^ α - δ * exCdSteady z α ρ δ <
      z * exCdSteady z α 0 δ ^ α - δ * exCdSteady z α 0 δ := by
  obtain ⟨h1, _⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < 0 + δ)
  have hlt := exercise_11_5_b_capital hz hα0 hα1 hρ hδ
  have hm := ex_net_strictMonoOn (f := fun x => z * x ^ α) (a := δ) h1
    (fun x hx => ex_cd_hasDerivAt hx) (fun x hx => by
      have := ex_cd_marginal_strictAntiOn hz hα0 hα1 (h1.trans hx.1) h2 hx.2
      simp only at this
      linarith)
  exact hm ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- **Exercise 11.5c** (LS, p. 456): with `u = log` and lump-sum finance, when `g` jumps to
`g = c̄/2` (`c̄ = f(k̄) − δk̄ > 0`) the constant path `k_t = k̄` solves the Euler equation, with
`c_t = c̄/2 > 0` and `R̄_{t+1} = 1 + ρ`. -/
theorem exercise_11_5_c {ρ δ k : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ) (hss : ρ + δ = f' k)
    (hc : 0 < f k - δ * k) :
    eqH (1 / (1 + ρ)) δ f f' (fun c => 1 / c) k k k ((f k - δ * k) / 2) 0
        ((f k - δ * k) / 2) 0 0 = 0 ∧
      eqCons f δ k ((f k - δ * k) / 2) k = (f k - δ * k) / 2 ∧
      eqRbar f' δ 0 0 0 k = 1 + ρ := by
  have hcons : eqCons f δ k ((f k - δ * k) / 2) k = (f k - δ * k) / 2 := by
    rw [ex_cons_steady]
    ring
  have hdu : (fun c : ℝ => 1 / c) (eqCons f δ k ((f k - δ * k) / 2) k) ≠ 0 := by
    simp only [hcons]
    positivity
  obtain ⟨h1, _, h3⟩ := exercise_11_4_c_path hρ hdu hss (by linarith)
  exact ⟨h1, hcons, h3⟩

/-- **Exercise 11.6c** (LS, p. 457): at the closed-economy steady state `ρ + δ = f'(k̄)`,
`R̄ = 1 − δ + f'(k̄) = 1 + ρ`. -/
theorem exercise_11_6_c {ρ δ k : ℝ} {f' : ℝ → ℝ} (hss : ρ + δ = f' k) :
    1 - δ + f' k = 1 + ρ := by
  linarith

/-- **Exercise 11.6d** (LS, p. 457): with `f'` strictly decreasing on `(0, ∞)`, if
`0 < k_{t+1} < k̄` then `R̄_{t+1} = 1 − δ + f'(k_{t+1})` exceeds its steady-state value `1 + ρ`.
-/
theorem exercise_11_6_d {ρ δ k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hss : ρ + δ = f' kb) (hk : 0 < k) (hlt : k < kb) : 1 + ρ < 1 - δ + f' k := by
  have := hf hk (hk.trans hlt) hlt
  linarith

/-- **Exercise 11.6b** (LS, p. 457): with CRRA marginal utility `c^{−γ}`, `γ > 0`, the Euler
equation `c_t^{−γ} = βc_{t+1}^{−γ}R̄_{t+1}` and `βR̄_{t+1} > 1` imply `c_t < c_{t+1}`:
consumption rises while capital is below the steady state. -/
theorem exercise_11_6_b_cons {β γ ct ct1 Rb : ℝ} (hγ : 0 < γ) (hc1 : 0 < ct1)
    (heu : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) (hR : 1 < β * Rb) : ct < ct1 := by
  refine lt_of_not_ge fun hle => ?_
  have h1 := Real.rpow_le_rpow_of_nonpos hc1 hle (by linarith : -γ ≤ 0)
  have h2 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos hc1 _
  nlinarith

/-- **Exercise 11.6, Part II** (LS, pp. 457–458): with the world gross rate `R = β⁻¹`, the bond
Euler equation `u'(c_t) = βRu'(c_{t+1})` and the capital Euler equation
`u'(c_t) = βu'(c_{t+1})(f'(k_{t+1}) + 1 − δ)` with `u'(c_{t+1}) ≠ 0` give
`f'(k_{t+1}) = ρ + δ`: capital is at `k̄` at every date, including `k₀`. -/
theorem exercise_11_6_open_capital {ρ δ dut dut1 fk : ℝ} (hρ : -1 < ρ) (hdu : dut1 ≠ 0)
    (hbond : dut = 1 / (1 + ρ) * (1 + ρ) * dut1)
    (hcap : dut = 1 / (1 + ρ) * dut1 * (fk + 1 - δ)) : fk = ρ + δ := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  rw [hbond] at hcap
  field_simp at hcap
  linarith

/-- **Exercise 11.6, Part II** (LS, p. 458): with `R = β⁻¹` the bond Euler equation and a
strictly decreasing `u'` give constant consumption, `c_{t+1} = c_t`. -/
theorem exercise_11_6_open_cons {ρ ct ct1 : ℝ} {du : ℝ → ℝ} (hρ : -1 < ρ)
    (hdu : Function.Injective du) (hbond : du ct = 1 / (1 + ρ) * (1 + ρ) * du ct1) :
    ct = ct1 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  apply hdu
  rw [hbond]
  field_simp

/-- **Exercise 11.6, Part II** (LS, p. 458): the plan `k₀ = k⁰ + B_{−1}` with
`B_{−1} = k̄ − k⁰`, `k_t = k̄`, `B_t = B_{−1}` and `c_t = f(k̄) − δk̄ − ρ(k̄ − k⁰)` satisfies
`c_t + k_{t+1} + RB_{t−1} = f(k_t) + (1 − δ)k_t + B_t` with `R = 1 + ρ`. -/
theorem exercise_11_6_open_plan {ρ δ kb k0 : ℝ} {f : ℝ → ℝ} :
    k0 + (kb - k0) = kb ∧
      (f kb - δ * kb - ρ * (kb - k0)) + kb + (1 + ρ) * (kb - k0) =
        f kb + (1 - δ) * kb + (kb - k0) := by
  constructor <;> ring

/-- **Exercise 11.6, Part II** (LS, p. 458): welfare is at least as high in the open economy.
Let `f` be concave on `[0, ∞)` with `f'(k̄) = ρ + δ`, `ρ > 0`, `β = 1/(1 + ρ)`, and `u` concave on
`[0, ∞)` with `u'(c°) ≥ 0` at the open-economy consumption `c° = f(k̄) − δk̄ − ρ(k̄ − k⁰) ≥ 0`.
Then every closed-economy plan `c_t + k_{t+1} = f(k_t) + (1 − δ)k_t`, `k₀ = k⁰`, `k_t ≥ 0`,
`c_t ≥ 0` (with summable discounted consumption and utility) has
`∑ βᵗu(c_t) ≤ ∑ βᵗu(c°)`. -/
theorem exercise_11_6_welfare {ρ δ kb k0 du0 : ℝ} {u f : ℝ → ℝ} {c k : ℕ → ℝ} (hρ : 0 < ρ)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hdf : HasDerivAt f (ρ + δ) kb) (hkb : 0 ≤ kb)
    (hu : ConcaveOn ℝ (Set.Ici 0) u)
    (hdu : HasDerivAt u du0 (f kb - δ * kb - ρ * (kb - k0))) (hdu0 : 0 ≤ du0)
    (hco : 0 ≤ f kb - δ * kb - ρ * (kb - k0))
    (hfeas : ∀ t, c t + k (t + 1) = f (k t) + (1 - δ) * k t) (h0 : k 0 = k0)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ c t)
    (hs : Summable fun t => (1 / (1 + ρ)) ^ t * c t)
    (hsu : Summable fun t => (1 / (1 + ρ)) ^ t * u (c t)) :
    ∑' t, (1 / (1 + ρ)) ^ t * u (c t) ≤
      ∑' t : ℕ, (1 / (1 + ρ)) ^ t * u (f kb - δ * kb - ρ * (kb - k0)) := by
  set β : ℝ := 1 / (1 + ρ) with hβ
  set co : ℝ := f kb - δ * kb - ρ * (kb - k0) with hco_def
  set A : ℝ := f kb - (ρ + δ) * kb with hA
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by rw [hβ, div_lt_one (by linarith)]; linarith
  have hβR : β * (1 + ρ) = 1 := by rw [hβ]; field_simp
  -- finite-horizon present-value bound
  have key : ∀ T, ∑ t ∈ range T, β ^ t * c t + β ^ T * ((1 + ρ) * k T) ≤
      ∑ t ∈ range T, β ^ t * A + (1 + ρ) * k0 := by
    intro T
    induction T with
    | zero => simp [h0]
    | succ T ih =>
      rw [sum_range_succ, sum_range_succ]
      have ht := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb)
        (Set.mem_Ici.mpr (hk T)) hdf
      have hb : 0 ≤ β ^ T := pow_nonneg hβ0 T
      have hstep : β ^ T * c T + β ^ (T + 1) * ((1 + ρ) * k (T + 1)) -
          β ^ T * ((1 + ρ) * k T) ≤ β ^ T * A := by
        have e : β ^ T * c T + β ^ (T + 1) * ((1 + ρ) * k (T + 1)) - β ^ T * ((1 + ρ) * k T) =
            β ^ T * (f (k T) - (ρ + δ) * k T) := by
          rw [pow_succ, show β ^ T * β * ((1 + ρ) * k (T + 1)) =
            β ^ T * (β * (1 + ρ)) * k (T + 1) by ring, hβR]
          have := hfeas T
          linear_combination β ^ T * this
        rw [e]
        apply mul_le_mul_of_nonneg_left _ hb
        rw [hA]
        linarith
      linarith
  -- pass to the limit
  have hlimR : Tendsto (fun T => ∑ t ∈ range T, β ^ t * A + (1 + ρ) * k0) atTop
      (𝓝 ((1 - β)⁻¹ * A + (1 + ρ) * k0)) := by
    have h := ((hasSum_geometric_of_lt_one hβ0 hβ1).mul_right A).tendsto_sum_nat
    exact h.add_const _
  have hpv : ∑' t, β ^ t * c t ≤ (1 - β)⁻¹ * A + (1 + ρ) * k0 := by
    refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat hlimR (fun T => ?_)
    have := key T
    have : 0 ≤ β ^ T * ((1 + ρ) * k T) := mul_nonneg (pow_nonneg hβ0 T)
      (mul_nonneg (by linarith) (hk T))
    linarith
  have hL : (1 - β)⁻¹ * A + (1 + ρ) * k0 = (1 - β)⁻¹ * co := by
    have : ρ ≠ 0 := hρ.ne'
    have e : (1 - β)⁻¹ = (1 + ρ) / ρ := by
      rw [hβ, one_sub_div (by linarith), inv_div, show 1 + ρ - 1 = ρ by ring]
    rw [e, hA, hco_def]
    field_simp
    ring
  rw [hL] at hpv
  -- utility comparison by concavity
  have htan : ∀ t, β ^ t * u (c t) ≤ β ^ t * u co + du0 * (β ^ t * c t) - du0 * (β ^ t * co) := by
    intro t
    have := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr hco)
      (Set.mem_Ici.mpr (hc t)) hdu
    have hb : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left this hb]
  have hg : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have hsum : Summable fun t => β ^ t * u co + du0 * (β ^ t * c t) - du0 * (β ^ t * co) :=
    ((hg.mul_right _).add (hs.mul_left du0)).sub ((hg.mul_right co).mul_left du0)
  have h1 := hsu.tsum_le_tsum htan hsum
  rw [(hg.mul_right _).add (hs.mul_left du0) |>.tsum_sub ((hg.mul_right co).mul_left du0),
    (hg.mul_right _).tsum_add (hs.mul_left du0), tsum_mul_left, tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one hβ0 hβ1] at h1
  have hco_sum : ∑' t : ℕ, β ^ t * co = (1 - β)⁻¹ * co := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  rw [hco_sum] at h1
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  have : du0 * ∑' t, β ^ t * c t ≤ du0 * ((1 - β)⁻¹ * co) := mul_le_mul_of_nonneg_left hpv hdu0
  nlinarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.7–11.8: a rise in `τ_k`, and trade and growth II (LS, pp. 458–461)

**Exercise 11.7** (CRRA, `f(k) = zk^α`, lump-sum taxes adjust).
* a: `k̄ = exCdSteady z α ρ δ`, `c̄ = zk̄^α − δk̄ − ḡ`, `R̄ = 1 + ρ` (`exercise_11_7_a`);
* b: the new steady state is `k̄_τ = exCdSteady z α (ρ/(1 − τ_k)) δ < k̄`
  (`exercise_11_7_b_steady`); while `k_{t+1} > k̄_τ`, `R̄_{t+1} < 1 + ρ`
  (`exercise_11_7_b_return`) and consumption falls (`exercise_11_7_b_cons`);
* c: in the linear approximation `k_t − k̄_τ = λ₂ᵗ(k₀ − k̄_τ)`, and `λ₂` increases with `γ`, so a
  higher `γ` gives a slower approach (`exercise_11_7_c`);
* d: an increase announced for `t = 10` has the same steady state (`exercise_11_7_b_steady`),
  and the old steady state is abandoned before `t = 10`: the Euler equation fails at `t = 9`
  for the constant path (`exercise_11_7_d_anticipation`).

**Exercise 11.8** (`k₀ > k̄`).
* Part I: above the steady state `R̄_{t+1} < 1 + ρ` (`exercise_11_8_d`) and consumption falls
  (`exercise_11_7_b_cons`); `k̄` and the steady-state `R̄` are as in Exercise 11.6.
* e: with `c_t + βA_{t+1} = A_t`, the budget gives `∑_{t<T} βᵗc_t = A₀ − β^T A_T`
  (`exercise_11_8_e_budget`), the plan `c_t = (1 − β)A₀`, `A_t = A₀` is feasible
  (`exercise_11_8_e_plan`) and optimal under no-Ponzi (`exercise_11_8_e_optimal`);
* g: keeping `k̄` in the technology and selling the rest is feasible with
  `c = (1 − β)(k⁰ − k̄) + f(k̄) − δk̄` (`exercise_11_8_g_plan`); `k̄` maximises
  `f(k) − (ρ + δ)k` (`exercise_11_8_g_kbar`); this beats shutting down
  (`exercise_11_8_g_beats_shutdown`); and the hint: `aε < zε^α` for all small `ε > 0`, for any
  `a > 0` (`exercise_11_8_g_hint`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- **Exercise 11.7a** (LS, p. 459): with `f(k) = zk^α`, lump-sum finance and `ρ > −1`,
`ρ + δ > 0`, the steady state `k̄ = exCdSteady z α ρ δ` satisfies `1 = β(f'(k̄) + 1 − δ)`,
`c̄ = zk̄^α − δk̄ − ḡ` and `R̄ = 1 − δ + f'(k̄) = 1 + ρ`. -/
theorem exercise_11_7_a {z α ρ δ g : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : -1 < ρ) (hρδ : 0 < ρ + δ) :
    1 = 1 / (1 + ρ) * eqGrossCap (fun x => α * z * x ^ (α - 1)) δ 0 (exCdSteady z α ρ δ) ∧
      eqCons (fun x => z * x ^ α) δ (exCdSteady z α ρ δ) g (exCdSteady z α ρ δ) =
        z * exCdSteady z α ρ δ ^ α - δ * exCdSteady z α ρ δ - g ∧
      1 - δ + α * z * exCdSteady z α ρ δ ^ (α - 1) = 1 + ρ := by
  obtain ⟨_, e⟩ := ex_cd_steady hz hα0 hα1 hρδ
  refine ⟨(eq_golden_rule hρ).mpr e.symm, ex_cons_steady _ _ _ _, by linarith⟩

/-- **Exercise 11.7b** (LS, p. 459): with `0 < τ_k < 1` and `ρ > 0`, `δ ≥ 0`, the new steady
state `k̄_τ = exCdSteady z α (ρ/(1 − τ_k)) δ` satisfies `δ + ρ/(1 − τ_k) = f'(k̄_τ)` and lies
strictly below `k̄ = exCdSteady z α ρ δ`. -/
theorem exercise_11_7_b_steady {z α ρ δ τk : ℝ} (hz : 0 < z) (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hτ0 : 0 < τk) (hτ1 : τk < 1) :
    δ + ρ / (1 - τk) = α * z * exCdSteady z α (ρ / (1 - τk)) δ ^ (α - 1) ∧
      exCdSteady z α (ρ / (1 - τk)) δ < exCdSteady z α ρ δ := by
  have hlt : ρ < ρ / (1 - τk) := exercise_11_2_c_return hρ hτ0 hτ1
  obtain ⟨h1, e1⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ / (1 - τk) + δ)
  obtain ⟨h2, e2⟩ := ex_cd_steady hz hα0 hα1 (by linarith : 0 < ρ + δ)
  refine ⟨by linarith, ?_⟩
  have hm := ex_cd_marginal_strictAntiOn hz hα0 hα1
  refine (hm.lt_iff_gt (Set.mem_Ioi.mpr h2) (Set.mem_Ioi.mpr h1)).mp ?_
  linarith

/-- **Exercise 11.7b** (LS, p. 459): with `f'` strictly decreasing on `(0, ∞)`, `τ_k < 1` and
the new steady state `δ + ρ/(1 − τ_k) = f'(k̄_τ)`, every `k_{t+1} > k̄_τ > 0` gives
`R̄_{t+1} = (1 − τ_k)(f'(k_{t+1}) − δ) + 1 < 1 + ρ`. -/
theorem exercise_11_7_b_return {ρ δ τk k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hτ : τk < 1) (hss : δ + ρ / (1 - τk) = f' kb) (hkb : 0 < kb) (hlt : kb < k) :
    eqGrossCap f' δ τk k < 1 + ρ := by
  have h1 : 0 < 1 - τk := by linarith
  have hd := hf hkb (hkb.trans hlt) hlt
  unfold eqGrossCap
  have : (1 - τk) * (f' k - δ) < (1 - τk) * (ρ / (1 - τk)) :=
    mul_lt_mul_of_pos_left (by linarith) h1
  rw [mul_div_cancel₀ ρ h1.ne'] at this
  linarith

/-- **Exercise 11.7b** (LS, p. 459), and Exercise 11.8b: with CRRA marginal utility `c^{−γ}`,
`γ > 0`, the Euler equation `c_t^{−γ} = βc_{t+1}^{−γ}R̄_{t+1}` with `βR̄_{t+1} < 1` implies
`c_{t+1} < c_t`. -/
theorem exercise_11_7_b_cons {β γ ct ct1 Rb : ℝ} (hγ : 0 < γ) (hc : 0 < ct)
    (heu : ct ^ (-γ) = β * ct1 ^ (-γ) * Rb) (hR : β * Rb < 1) : ct1 < ct := by
  refine lt_of_not_ge fun hle => ?_
  have h1 := Real.rpow_le_rpow_of_nonpos hc hle (by linarith : -γ ≤ 0)
  have h3 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos (hc.trans_le hle) _
  have h4 : β * Rb * ct1 ^ (-γ) < 1 * ct1 ^ (-γ) := mul_lt_mul_of_pos_right hR h3
  have h5 : ct ^ (-γ) = β * Rb * ct1 ^ (-γ) := by rw [heu]; ring
  linarith

/-- **Exercise 11.7c** (LS, p. 459; via (11.10.16)): along the linear approximation
`k_t − k̄ = λ₂(γ)ᵗ(k₀ − k̄)`, for `0 < γ < γ'`, `t ≥ 1` and `k₀ ≠ k̄`, the deviation is strictly
smaller under `γ`: a higher curvature `γ` slows the approach to the steady state. -/
theorem exercise_11_7_c {β K γ γ' k0 kb : ℝ} {t : ℕ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ)
    (hγγ : γ < γ') (ht : t ≠ 0) (hk : k0 ≠ kb) :
    |lam2 β K γ ^ t * (k0 - kb)| < |lam2 β K γ' ^ t * (k0 - kb)| := by
  have hl := lam2_strictMonoOn hβ hK (Set.mem_Ioi.mpr hγ) (Set.mem_Ioi.mpr (hγ.trans hγγ)) hγγ
  have hp := pow_lt_pow_left₀ hl (lam2_pos hβ hK hγ).le ht
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos (lam2_pos hβ hK hγ) t),
    abs_of_pos (pow_pos (lam2_pos hβ hK (hγ.trans hγγ)) t)]
  exact mul_lt_mul_of_pos_right hp (abs_pos.mpr (sub_ne_zero.mpr hk))

/-- **Exercise 11.7d** (LS, p. 459): when `τ_k > 0` is announced at `t = 0` to start at
`t = 10`, the constant path at the old steady state (`ρ + δ = f'(k̄)`, `u'(c̄) ≠ 0`, `ρ ≠ 0`)
violates the Euler equation (11.6.2) at `t = 9`: the economy responds before the tax arrives. -/
theorem exercise_11_7_d_anticipation {ρ δ k g τ : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hρ0 : ρ ≠ 0) (hτ : τ ≠ 0) (hdu : du (eqCons f δ k g k) ≠ 0) (hss : ρ + δ = f' k) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g τ 0 ≠ 0 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g τ 0 =
      du (eqCons f δ k g k) * (τ * ρ / (1 + ρ)) := by
    unfold eqH eqGrossCap
    rw [show f' k - δ = ρ by linarith]
    field_simp
    ring
  rw [e]
  exact mul_ne_zero hdu (div_ne_zero (mul_ne_zero hτ hρ0) h1)

/-- **Exercise 11.8d** (LS, p. 460): with `f'` strictly decreasing on `(0, ∞)` and
`ρ + δ = f'(k̄)`, `k_{t+1} > k̄ > 0` gives `R̄_{t+1} = 1 − δ + f'(k_{t+1}) < 1 + ρ`. -/
theorem exercise_11_8_d {ρ δ k kb : ℝ} {f' : ℝ → ℝ} (hf : StrictAntiOn f' (Set.Ioi 0))
    (hss : ρ + δ = f' kb) (hkb : 0 < kb) (hlt : kb < k) : 1 - δ + f' k < 1 + ρ := by
  have := hf hkb (hkb.trans hlt) hlt
  linarith

/-- **Exercise 11.8e** (LS, p. 461): the period budget `c_t + βA_{t+1} = A_t` gives
`∑_{t<T} βᵗc_t = A₀ − β^T A_T`. -/
theorem exercise_11_8_e_budget {β : ℝ} {c A : ℕ → ℝ} (hb : ∀ t, c t + β * A (t + 1) = A t)
    (T : ℕ) : ∑ t ∈ range T, β ^ t * c t = A 0 - β ^ T * A T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih, pow_succ]
    have := hb T
    linear_combination β ^ T * this

/-- **Exercise 11.8e** (LS, p. 461): `c_t = (1 − β)A₀`, `A_t = A₀` satisfies
`c_t + βA_{t+1} = A_t`. -/
theorem exercise_11_8_e_plan (β A0 : ℝ) (t : ℕ) :
    (fun _ : ℕ => (1 - β) * A0) t + β * (fun _ : ℕ => A0) (t + 1) = (fun _ : ℕ => A0) t := by
  ring

/-- **Exercise 11.8e** (LS, p. 461): the constant plan `c̄ = (1 − β)A₀` is optimal. If `u` is
concave on `[0, ∞)` and differentiable at `c̄`, `0 ≤ β < 1`, `A₀ ≥ 0`, and a plan `c_t ≥ 0`
satisfies the
budget with `β^T A_T → 0` (and summable discounted consumption and utility), then
`∑ βᵗu(c_t) ≤ ∑ βᵗu(c̄)`. -/
theorem exercise_11_8_e_optimal {β du0 : ℝ} {u : ℝ → ℝ} {c A : ℕ → ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hu : ConcaveOn ℝ (Set.Ici 0) u) (hA0 : 0 ≤ A 0)
    (hdu : HasDerivAt u du0 ((1 - β) * A 0))
    (hb : ∀ t, c t + β * A (t + 1) = A t) (hnp : Tendsto (fun T => β ^ T * A T) atTop (𝓝 0))
    (hc : ∀ t, 0 ≤ c t) (hs : Summable fun t => β ^ t * c t)
    (hsu : Summable fun t => β ^ t * u (c t)) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t : ℕ, β ^ t * u ((1 - β) * A 0) := by
  set cb : ℝ := (1 - β) * A 0
  have hcb : 0 ≤ cb := mul_nonneg (by linarith) hA0
  -- present value of consumption equals `A₀`
  have hpv : ∑' t, β ^ t * c t = A 0 := by
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun T => ∑ t ∈ range T, β ^ t * c t) atTop (𝓝 (A 0 - 0)) := by
      have := hnp.const_sub (A 0)
      exact this.congr (fun T => (exercise_11_8_e_budget hb T).symm)
    rw [sub_zero] at h2
    exact tendsto_nhds_unique h1 h2
  have hg : Summable fun t : ℕ => β ^ t := summable_geometric_of_lt_one hβ0 hβ1
  have htan : ∀ t, β ^ t * u (c t) ≤ β ^ t * u cb + du0 * (β ^ t * c t) - du0 * (β ^ t * cb) := by
    intro t
    have := DPExtensions.EulerTransversality.concave_tangent hu (Set.mem_Ici.mpr hcb)
      (Set.mem_Ici.mpr (hc t)) hdu
    have hbt : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left this hbt]
  have hsum : Summable fun t => β ^ t * u cb + du0 * (β ^ t * c t) - du0 * (β ^ t * cb) :=
    ((hg.mul_right _).add (hs.mul_left du0)).sub ((hg.mul_right cb).mul_left du0)
  have h1 := hsu.tsum_le_tsum htan hsum
  rw [(hg.mul_right _).add (hs.mul_left du0) |>.tsum_sub ((hg.mul_right cb).mul_left du0),
    (hg.mul_right _).tsum_add (hs.mul_left du0), tsum_mul_left, tsum_mul_left, hpv] at h1
  have hcs : ∑' t : ℕ, β ^ t * cb = A 0 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
    have : 1 - β ≠ 0 := by linarith
    rw [show cb = (1 - β) * A 0 from rfl]
    field_simp
  rw [hcs] at h1
  linarith

/-- **Exercise 11.8g** (LS, p. 461): keeping `k_t = k̄` and selling `k⁰ − k̄`
(`A₀ = k⁰ − k̄`, `A_t = A₀`) satisfies `c_t + k_{t+1} + βA_{t+1} = A_t + f(k_t) + (1 − δ)k_t`
with `c = (1 − β)(k⁰ − k̄) + f(k̄) − δk̄`. -/
theorem exercise_11_8_g_plan (β δ kb k0 : ℝ) (f : ℝ → ℝ) :
    ((1 - β) * (k0 - kb) + f kb - δ * kb) + kb + β * (k0 - kb) =
      (k0 - kb) + f kb + (1 - δ) * kb := by
  ring

/-- **Exercise 11.8g** (LS, p. 461): with `f` concave on `[0, ∞)` and `f'(k̄) = ρ + δ`,
`k̄ ≥ 0` maximises the net income `f(k) − (ρ + δ)k` of operating the technology over
`k ≥ 0`. -/
theorem exercise_11_8_g_kbar {ρ δ kb k : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hd : HasDerivAt f (ρ + δ) kb) (hkb : 0 ≤ kb) (hk : 0 ≤ k) :
    f k - (ρ + δ) * k ≤ f kb - (ρ + δ) * kb := by
  have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb)
    (Set.mem_Ici.mpr hk) hd
  linarith

/-- **Exercise 11.8g(ii)** (LS, p. 461): it is optimal not to shut down. With `f` concave on
`[0, ∞)`, `f(0) ≥ 0`, `f'(k̄) = ρ + δ`, `k̄ > 0`, `ρ > 0` and `β = 1/(1 + ρ)`, consumption with
`k̄` kept, `(1 − β)(k⁰ − k̄) + f(k̄) − δk̄`, strictly exceeds `(1 − β)k⁰` from selling
everything. -/
theorem exercise_11_8_g_beats_shutdown {ρ δ kb k0 : ℝ} {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hd : HasDerivAt f (ρ + δ) kb) (hf0 : 0 ≤ f 0)
    (hkb : 0 < kb) (hρ : 0 < ρ) :
    (1 - 1 / (1 + ρ)) * k0 < (1 - 1 / (1 + ρ)) * (k0 - kb) + f kb - δ * kb := by
  have h0 := exercise_11_8_g_kbar hf hd hkb.le le_rfl
  have hβ : 1 - 1 / (1 + ρ) < ρ := by
    rw [one_sub_div (by linarith), div_lt_iff₀ (by linarith)]
    nlinarith
  have : (1 - 1 / (1 + ρ)) * kb < ρ * kb := mul_lt_mul_of_pos_right hβ hkb
  simp only [mul_zero, sub_zero] at h0
  nlinarith

/-- **Exercise 11.8g(ii)**, the hint (LS, p. 461): for `a > 0`, `z > 0` and `α < 1` there is
`ε₀ > 0` with `aε < zε^α` for every `0 < ε < ε₀`. (The per-period cost of `ε` units of capital is
`(ρ + δ)ε`, not `ρε`; the claim holds for every `a > 0`.) -/
theorem exercise_11_8_g_hint {a z α : ℝ} (ha : 0 < a) (hz : 0 < z) (hα1 : α < 1) :
    ∃ ε0 > 0, ∀ ε, 0 < ε → ε < ε0 → a * ε < z * ε ^ α := by
  have hα : α - 1 ≠ 0 := (by linarith : α - 1 < 0).ne
  refine ⟨(a / z) ^ (1 / (α - 1)), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro ε hε hlt
  have h1 := Real.rpow_lt_rpow_of_neg hε hlt (by linarith : α - 1 < 0)
  rw [← Real.rpow_mul (by positivity), show 1 / (α - 1) * (α - 1) = 1 by field_simp,
    Real.rpow_one] at h1
  have h2 : ε ^ α = ε ^ (α - 1) * ε := by
    rw [← Real.rpow_add_one hε.ne', sub_add_cancel]
  rw [h2, div_lt_iff₀ hz] at *
  nlinarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.9–11.10: linear utility, and the term structure (LS, pp. 461–463)

**Exercise 11.9** (maximise `∑_{t≤T} βᵗc_t` subject to `∑_{t≤T} R^{−t}(c_t − y_t) = 0`,
`c_t ≥ 0`), with `W = ∑ R^{−t}y_t`.
* a: if `βR ≤ 1` every feasible plan has `∑βᵗc_t ≤ W` (`exercise_11_9_a_bound`), attained by
  consuming `W` at `t = 0` (`exercise_11_9_a_attain`); if `βR < 1` every optimal plan consumes
  nothing after `t = 0` (`exercise_11_9_a_unique`);
* b: if `βR ≥ 1` every feasible plan has `∑βᵗc_t ≤ (βR)^T W` (`exercise_11_9_b_bound`),
  attained by consuming `R^T W` at `T` (`exercise_11_9_b_attain`); if `βR > 1` every optimal
  plan consumes nothing before `T` (`exercise_11_9_b_unique`);
* c: if `βR = 1` every feasible plan gives `∑βᵗc_t = W`: the optimum is indeterminate
  (`exercise_11_9_c`).

**Exercise 11.10.**
* a: at the steady state (constant `c > 0`) `q_t ∝ βᵗ` and the yield curve is flat at
  `log(1 + ρ)`: `r_{t,t+1} = r_{t,t+s} = log(1 + ρ)` (`exercise_11_10_a`);
* d: after the unforeseen rise in `τ_k` consumption falls (`exercise_11_7_b_cons`), and
  falling consumption pushes `r_{t,t+1}` below `log(1 + ρ)` (`exercise_11_10_d_rate`); a long
  rate averages short rates, so it is also below `log(1 + ρ)` (`exercise_11_10_d_long`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset

/-- `βᵗ = (βR)ᵗ(R⁻¹)ᵗ` for `R ≠ 0` (LS, Exercise 11.9). -/
theorem ex_lin_weight {β R : ℝ} (hR : R ≠ 0) (t : ℕ) : β ^ t = (β * R) ^ t * (R⁻¹) ^ t := by
  rw [← mul_pow, mul_assoc, mul_inv_cancel₀ hR, mul_one]

/-- The budget of Exercise 11.9 gives `∑ R^{−t}c_t = ∑ R^{−t}y_t`. -/
theorem ex_lin_pv {R : ℝ} {c y : ℕ → ℝ} {T : ℕ}
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  simp only [mul_sub, sum_sub_distrib] at hb
  linarith

/-- **Exercise 11.9a** (LS, p. 461): if `0 ≤ βR ≤ 1` and `R > 0`, every feasible plan
(`c_t ≥ 0`, budget balanced) has `∑_{t≤T} βᵗc_t ≤ ∑_{t≤T} R^{−t}y_t`. -/
theorem exercise_11_9_a_bound {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t ≤ ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb]
  refine sum_le_sum fun t _ => ?_
  rw [ex_lin_weight hR.ne', mul_assoc]
  have h0 : 0 ≤ (R⁻¹) ^ t * c t := mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) t) (hc t)
  exact mul_le_of_le_one_left h0 (pow_le_one₀ (mul_nonneg hβ hR.le) hβR)

/-- **Exercise 11.9a** (LS, p. 461): consuming `W = ∑ R^{−t}y_t` at `t = 0` and nothing after
is feasible and attains `∑ βᵗc_t = W`. -/
theorem exercise_11_9_a_attain {β R : ℝ} {y : ℕ → ℝ} {T : ℕ} :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * ((if t = 0 then ∑ s ∈ range (T + 1), (R⁻¹) ^ s * y s
      else 0) - y t) = 0 ∧
    ∑ t ∈ range (T + 1), β ^ t * (if t = 0 then ∑ s ∈ range (T + 1), (R⁻¹) ^ s * y s else 0) =
      ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  have h0 : 0 ∈ range (T + 1) := mem_range.mpr (Nat.succ_pos T)
  constructor
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', h0, ↓reduceIte, pow_zero,
      one_mul, sub_self]
  · simp only [mul_ite, mul_zero, sum_ite_eq', h0, ↓reduceIte, pow_zero, one_mul]

/-- **Exercise 11.9a** (LS, p. 461): if `0 ≤ βR < 1` and `R > 0`, a feasible plan attaining
`∑ βᵗc_t = W` has `c_t = 0` for every `1 ≤ t ≤ T`: all consumption at `t = 0`. -/
theorem exercise_11_9_a_unique {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hβR : β * R < 1) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0)
    (hopt : ∑ t ∈ range (T + 1), β ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t)
    {t : ℕ} (ht0 : t ≠ 0) (htT : t ≤ T) : c t = 0 := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  set d : ℕ → ℝ := fun s => (1 - (β * R) ^ s) * ((R⁻¹) ^ s * c s)
  have hd0 : ∀ s ∈ range (T + 1), 0 ≤ d s := fun s _ =>
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hβ hR.le) hβR.le))
      (mul_nonneg (pow_nonneg hRi.le s) (hc s))
  have hsum : ∑ s ∈ range (T + 1), d s = 0 := by
    have e : ∀ s, d s = (R⁻¹) ^ s * c s - β ^ s * c s := fun s => by
      have hRs : R ^ s * (R⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
      simp only [d]
      rw [mul_pow]
      linear_combination (-(β ^ s) * c s) * hRs
    simp only [e, sum_sub_distrib, ex_lin_pv hb, hopt, sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg hd0).mp hsum t (mem_range.mpr (by omega))
  have h1 : 0 < 1 - (β * R) ^ t := sub_pos.mpr (pow_lt_one₀ (mul_nonneg hβ hR.le) hβR ht0)
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_pos hRi t).ne'
    · exact h'

/-- **Exercise 11.9b** (LS, p. 461): if `βR ≥ 1` and `R > 0`, every feasible plan has
`∑_{t≤T} βᵗc_t ≤ (βR)^T ∑_{t≤T} R^{−t}y_t`. -/
theorem exercise_11_9_b_bound {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : 0 < R)
    (hβR : 1 ≤ β * R) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t ≤ (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [ex_lin_weight hR.ne', mul_assoc]
  have h0 : 0 ≤ (R⁻¹) ^ t * c t := mul_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) t) (hc t)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hβR (Nat.lt_succ_iff.mp (mem_range.mp ht))) h0

/-- **Exercise 11.9b** (LS, p. 461): consuming `R^T W` at `T` and nothing before is feasible and
attains `∑ βᵗc_t = (βR)^T W` (`R ≠ 0`). -/
theorem exercise_11_9_b_attain {β R : ℝ} {y : ℕ → ℝ} {T : ℕ} (hR : R ≠ 0) :
    ∑ t ∈ range (T + 1), (R⁻¹) ^ t * ((if t = T then R ^ T * ∑ s ∈ range (T + 1),
      (R⁻¹) ^ s * y s else 0) - y t) = 0 ∧
    ∑ t ∈ range (T + 1), β ^ t * (if t = T then R ^ T * ∑ s ∈ range (T + 1),
      (R⁻¹) ^ s * y s else 0) = (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  have hT : T ∈ range (T + 1) := mem_range.mpr (Nat.lt_succ_self T)
  have hRT : (R⁻¹) ^ T * R ^ T = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR, one_pow]
  constructor
  · simp only [mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', hT, ↓reduceIte]
    rw [← mul_assoc, hRT, one_mul, sub_self]
  · simp only [mul_ite, mul_zero, sum_ite_eq', hT, ↓reduceIte]
    rw [mul_pow, mul_assoc]

/-- **Exercise 11.9b** (LS, p. 461): if `βR > 1` and `R > 0`, a feasible plan attaining
`(βR)^T W` has `c_t = 0` for every `t < T`: all consumption at `T`. -/
theorem exercise_11_9_b_unique {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : 0 < R)
    (hβR : 1 < β * R) (hc : ∀ t, 0 ≤ c t)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0)
    (hopt : ∑ t ∈ range (T + 1), β ^ t * c t =
      (β * R) ^ T * ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t)
    {t : ℕ} (htT : t < T) : c t = 0 := by
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  set d : ℕ → ℝ := fun s => ((β * R) ^ T - (β * R) ^ s) * ((R⁻¹) ^ s * c s)
  have hd0 : ∀ s ∈ range (T + 1), 0 ≤ d s := fun s hs =>
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hβR.le (Nat.lt_succ_iff.mp (mem_range.mp hs))))
      (mul_nonneg (pow_nonneg hRi.le s) (hc s))
  have hsum : ∑ s ∈ range (T + 1), d s = 0 := by
    have e : ∀ s, d s = (β * R) ^ T * ((R⁻¹) ^ s * c s) - β ^ s * c s := fun s => by
      have hRs : R ^ s * (R⁻¹) ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
      simp only [d]
      rw [mul_pow β R s]
      linear_combination (-(β ^ s) * c s) * hRs
    simp only [e, sum_sub_distrib, ← mul_sum, ex_lin_pv hb, hopt, sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg hd0).mp hsum t (mem_range.mpr (by omega))
  have h1 : 0 < (β * R) ^ T - (β * R) ^ t := sub_pos.mpr (pow_lt_pow_right₀ hβR htT)
  rcases mul_eq_zero.mp hz with h | h
  · linarith
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_pos hRi t).ne'
    · exact h'

/-- **Exercise 11.9c** (LS, p. 461): if `βR = 1` every feasible plan gives
`∑_{t≤T} βᵗc_t = ∑_{t≤T} R^{−t}y_t`, so every feasible plan is optimal. -/
theorem exercise_11_9_c {β R : ℝ} {c y : ℕ → ℝ} {T : ℕ} (hR : R ≠ 0) (hβR : β * R = 1)
    (hb : ∑ t ∈ range (T + 1), (R⁻¹) ^ t * (c t - y t) = 0) :
    ∑ t ∈ range (T + 1), β ^ t * c t = ∑ t ∈ range (T + 1), (R⁻¹) ^ t * y t := by
  rw [← ex_lin_pv hb]
  refine sum_congr rfl fun t _ => ?_
  rw [ex_lin_weight hR t, hβR, one_pow, one_mul]

/-- **Exercise 11.10a** (LS, p. 462): at the steady state (constant `c > 0`, `β = 1/(1 + ρ)`,
`ρ > −1`), the prices `q_t = βᵗc^{−γ}` give a flat yield curve:
`r_{t,t+1} = log(1 + ρ)` and `r_{t,t+s} = log(1 + ρ)` for every `s ≥ 1`. -/
theorem exercise_11_10_a {ρ γ c : ℝ} (hρ : -1 < ρ) (hc : 0 < c) (t : ℕ) {s : ℕ} (hs : s ≠ 0) :
    tsRate (fun i => (1 / (1 + ρ)) ^ i * c ^ (-γ)) t = Real.log (1 + ρ) ∧
      tsLongRate (fun i => (1 / (1 + ρ)) ^ i * c ^ (-γ)) t s = Real.log (1 + ρ) := by
  have h1 : 0 < 1 + ρ := by linarith
  have hcp : 0 < c ^ (-γ) := Real.rpow_pos_of_pos hc _
  have hq : ∀ i, 0 < (1 / (1 + ρ)) ^ i * c ^ (-γ) := fun i => by positivity
  have hstep : ∀ i, (1 / (1 + ρ)) ^ (i + 1) * c ^ (-γ) =
      1 / (1 + ρ) * ((1 / (1 + ρ)) ^ i * c ^ (-γ)) := fun i => by rw [pow_succ]; ring
  have hlog : -Real.log (1 / (1 + ρ)) = Real.log (1 + ρ) := by
    rw [one_div, Real.log_inv, neg_neg]
  constructor
  · unfold tsRate tsGross
    beta_reduce
    rw [hstep t, div_mul_cancel_right₀ (hq t).ne', one_div, inv_inv]
  · rw [ts_flat_yield_curve hstep hq t hs, hlog]

/-- **Exercise 11.10d(i)** (LS, p. 463): with `q_t = βᵗc_t^{−γ}`, `γ > 0` and `β > 0`, falling
consumption `c_{t+1} < c_t` gives `r_{t,t+1} < −log β = log(1 + ρ)`. -/
theorem exercise_11_10_d_rate {β γ : ℝ} {c : ℕ → ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hc : ∀ t, 0 < c t) {t : ℕ} (hfall : c (t + 1) < c t) :
    tsRate (fun s => β ^ s * c s ^ (-γ)) t < -Real.log β := by
  rw [ts_crra_rate hβ hc t]
  have hr : 0 < c (t + 1) / c t := div_pos (hc (t + 1)) (hc t)
  have hr1 : c (t + 1) / c t < 1 := (div_lt_one (hc t)).mpr hfall
  have h1 : 1 < (c (t + 1) / c t) ^ (-γ) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hr1 (by linarith)
  have h2 : Real.log β < Real.log (β * (c (t + 1) / c t) ^ (-γ)) :=
    Real.log_lt_log hβ (by nlinarith)
  linarith

/-- **Exercise 11.10d(ii)** (LS, p. 463): the `s`-period rate averages one-period rates
(11.3.3), so if `r_{t+i,t+i+1} < r̄` for every `i < s` (`s ≥ 1`), then `r_{t,t+s} < r̄`. -/
theorem exercise_11_10_d_long {q : ℕ → ℝ} {rb : ℝ} {t s : ℕ} (hs : s ≠ 0)
    (hr : ∀ i < s, tsRate q (t + i) < rb) : tsLongRate q t s < rb := by
  unfold tsLongRate
  have hsp : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs
  have hlt : ∑ i ∈ range s, tsRate q (t + i) < ∑ _i ∈ range s, rb :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hs) (fun i hi => hr i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  rw [inv_mul_lt_iff₀ hsp]
  linarith

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 11.13: the growth model with linear utility (LS, pp. 464–465)

Preferences `∑ βᵗc_t`, `β = 1/(1 + ρ)`, feasibility `c_t + k_{t+1} = f(k_t) + (1 − δ)k_t`,
`c_t ≥ 0`. Write `G(k) = f(k) + (1 − δ)k` and `h(k) = f(k) − (ρ + δ)k`.

* a: with interior consumption the Euler equation is `1 = β(f'(k_{t+1}) + 1 − δ)`, i.e.
  `f'(k̄) = ρ + δ` (`exercise_11_13_a`); for every path,
  `∑_{t<T} βᵗc_t + β^T(1 + ρ)k_T = (1 + ρ)k₀ + ∑_{t<T} βᵗh(k_t)` (`exercise_11_13_value`).
  The most-rapid-approach path `m₀ = k₀`, `m_{t+1} = min(G(m_t), k̄)` (`exMrap`) is feasible
  (`exercise_11_13_mrap_feasible`) and optimal: its discounted consumption is at least that of
  every feasible path (`exercise_11_13_optimal`), because `h(k_t) ≤ h(m_t)` at every date
  (`exercise_11_13_h_le`).
* b: if `G(k₀) ≥ k̄` (in particular if `k₀ > k̄`), capital is `k̄` from `t = 1` on
  (`exercise_11_13_b`);
* c: while `G(m_t) < k̄` the planner consumes nothing (`exercise_11_13_c`);
* d: the saving rate `s_t = (k_{t+1} − (1 − δ)k_t)/f(k_t)` is `1` while `k̄` is out of reach
  (`exercise_11_13_d_one`) and `(k̄ − (1 − δ)k_t)/f(k_t)` once `k_{t+1} = k̄`, which is
  decreasing in `k_t` (`exercise_11_13_d_decreasing`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The most-rapid-approach path of Exercise 11.13 (LS, p. 464): `m₀ = k₀`,
`m_{t+1} = min(f(m_t) + (1 − δ)m_t, k̄)`. -/
noncomputable def exMrap (f : ℝ → ℝ) (δ kb k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => min (f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t) kb

/-- **Exercise 11.13a** (LS, p. 464): with `c_t, c_{t+1} > 0` the planner's Euler equation is
`1 = β(f'(k_{t+1}) + 1 − δ)`; with `β = 1/(1 + ρ)` it says `ρ + δ = f'(k_{t+1})`, so interior
consumption is only possible at `k̄`. -/
theorem exercise_11_13_a {ρ δ k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ 0 k ↔ ρ + δ = f' k :=
  eq_golden_rule hρ

/-- **Exercise 11.13a** (LS, p. 464): for every path, with `c_t = f(k_t) + (1 − δ)k_t − k_{t+1}`
and `β = 1/(1 + ρ)`,
`∑_{t<T} βᵗc_t + β^T(1 + ρ)k_T = (1 + ρ)k₀ + ∑_{t<T} βᵗ(f(k_t) − (ρ + δ)k_t)`. -/
theorem exercise_11_13_value {ρ δ : ℝ} {f : ℝ → ℝ} {k : ℕ → ℝ} (hρ : -1 < ρ) (T : ℕ) :
    ∑ t ∈ range T, (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)) +
        (1 / (1 + ρ)) ^ T * ((1 + ρ) * k T) =
      (1 + ρ) * k 0 + ∑ t ∈ range T, (1 / (1 + ρ)) ^ t * (f (k t) - (ρ + δ) * k t) := by
  have hβR : 1 / (1 + ρ) * (1 + ρ) = 1 := by field_simp [(by linarith : 1 + ρ ≠ 0)]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ]
    have e : (1 / (1 + ρ)) ^ T * (1 / (1 + ρ)) * ((1 + ρ) * k (T + 1)) =
        (1 / (1 + ρ)) ^ T * k (T + 1) := by
      rw [mul_assoc, ← mul_assoc (1 / (1 + ρ)), hβR, one_mul]
    rw [e]
    unfold eqCons at ih ⊢
    linear_combination ih

/-- The most-rapid-approach path is feasible: `0 ≤ m_t` and `c_t ≥ 0` (LS, Exercise 11.13),
when `f ≥ 0` on `[0, ∞)`, `δ ≤ 1`, `k₀ ≥ 0` and `k̄ ≥ 0`. -/
theorem exercise_11_13_mrap_feasible {δ kb k0 : ℝ} {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hδ : δ ≤ 1) (hk0 : 0 ≤ k0) (hkb : 0 ≤ kb) (t : ℕ) :
    0 ≤ exMrap f δ kb k0 t ∧ 0 ≤ eqCons f δ (exMrap f δ kb k0 t) 0 (exMrap f δ kb k0 (t + 1)) := by
  have hpos : ∀ t, 0 ≤ exMrap f δ kb k0 t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih =>
      simp only [exMrap]
      exact le_min (add_nonneg (hf0 _ ih) (mul_nonneg (by linarith) ih)) hkb
  refine ⟨hpos t, ?_⟩
  unfold eqCons
  have : exMrap f δ kb k0 (t + 1) ≤ f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t := by
    simp only [exMrap]
    exact min_le_left _ _
  linarith

/-- **Exercise 11.13** (LS, p. 464): `h(k_t) ≤ h(m_t)` for every feasible path. Hypotheses:
`f` concave and monotone on `[0, ∞)`, differentiable on `(0, ∞)` with `f' ≥ ρ + δ` on `(0, k̄]`
and `f'(k̄) = ρ + δ`, `k̄ > 0`, `f(k̄) ≥ δk̄`, `δ ≤ 1`; the path has `k₀` given, `k_t ≥ 0` and
`c_t ≥ 0`. -/
theorem exercise_11_13_h_le {ρ δ kb : ℝ} {f f' : ℝ → ℝ} {k : ℕ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hfk : ∀ y, 0 < y → y ≤ kb → ρ + δ ≤ f' y)
    (hss : f' kb = ρ + δ) (hkb : 0 < kb) (hG : kb ≤ f kb + (1 - δ) * kb) (hδ : δ ≤ 1)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) 0 (k (t + 1))) (t : ℕ) :
    f (k t) - (ρ + δ) * k t ≤
      f (exMrap f δ kb (k 0) t) - (ρ + δ) * exMrap f δ kb (k 0) t := by
  set m := exMrap f δ kb (k 0)
  set G : ℝ → ℝ := fun x => f x + (1 - δ) * x
  have hGm : ∀ x y, 0 ≤ x → x ≤ y → G x ≤ G y := fun x y hx hxy => by
    have := hfm (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans hxy)) hxy
    simp only [G]
    nlinarith
  have hkG : ∀ t, k (t + 1) ≤ G (k t) := fun t => by
    have := hc t
    unfold eqCons at this
    simp only [G]
    linarith
  -- `k_t ≤ m_t` or `m_t = k̄`
  have hP : ∀ t, k t ≤ m t ∨ m t = kb := by
    intro t
    induction t with
    | zero => exact Or.inl le_rfl
    | succ t ih =>
      have hm : m (t + 1) = min (G (m t)) kb := rfl
      by_cases hlt : G (m t) < kb
      · left
        rw [hm, min_eq_left hlt.le]
        rcases ih with h | h
        · exact (hkG t).trans (hGm _ _ (hk t) h)
        · rw [h] at hlt
          simp only [G] at hlt
          linarith
      · right
        rw [hm, min_eq_right (not_lt.mp hlt)]
  -- `m_t ≤ k̄` for `t ≥ 1`
  have hmle : ∀ t, m (t + 1) ≤ kb := fun t => min_le_right _ _
  -- net output is maximal at `k̄` and increasing below it
  have hmax : ∀ x, 0 ≤ x → f x - (ρ + δ) * x ≤ f kb - (ρ + δ) * kb := fun x hx => by
    have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb.le)
      (Set.mem_Ici.mpr hx) (hss ▸ hd kb hkb)
    linarith
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ kb →
      f x - (ρ + δ) * x ≤ f y - (ρ + δ) * y := fun x y hx hxy hy => by
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · have hy0 : 0 < y := hx.trans_lt h
      have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hy0.le)
        (Set.mem_Ici.mpr hx) (hd y hy0)
      have h2 := hfk y hy0 hy
      nlinarith
  rcases hP t with h | h
  · cases t with
    | zero => exact le_rfl
    | succ t => exact hmono _ _ (hk _) h (hmle t)
  · rw [h]
    exact hmax _ (hk t)

/-- **Exercise 11.13a** (LS, p. 464): the most-rapid-approach path is optimal: under the
hypotheses of `exercise_11_13_h_le`, `f ≥ 0` on `[0, ∞)`, `ρ > 0` and summable discounted
consumption along both paths, `∑ βᵗc_t ≤ ∑ βᵗc^m_t`. -/
theorem exercise_11_13_optimal {ρ δ kb : ℝ} {f f' : ℝ → ℝ} {k : ℕ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hfk : ∀ y, 0 < y → y ≤ kb → ρ + δ ≤ f' y)
    (hss : f' kb = ρ + δ) (hkb : 0 < kb) (hG : kb ≤ f kb + (1 - δ) * kb) (hδ : δ ≤ 1)
    (hρ : 0 < ρ) (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) 0 (k (t + 1)))
    (hs : Summable fun t => (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)))
    (hsm : Summable fun t => (1 / (1 + ρ)) ^ t *
      eqCons f δ (exMrap f δ kb (k 0) t) 0 (exMrap f δ kb (k 0) (t + 1))) :
    ∑' t, (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)) ≤
      ∑' t, (1 / (1 + ρ)) ^ t *
        eqCons f δ (exMrap f δ kb (k 0) t) 0 (exMrap f δ kb (k 0) (t + 1)) := by
  set m := exMrap f δ kb (k 0)
  set β : ℝ := 1 / (1 + ρ)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by simp only [β]; rw [div_lt_one (by linarith)]; linarith
  have hm0 : ∀ t, 0 ≤ m t := fun t => (exercise_11_13_mrap_feasible hf0 hδ (hk 0) hkb.le t).1
  have hmb : ∀ t, m t ≤ max (k 0) kb := fun t => by
    cases t with
    | zero => exact le_max_left _ _
    | succ t => exact (min_le_right _ _).trans (le_max_right _ _)
  -- the terminal term of the candidate vanishes
  have hterm : Tendsto (fun T => β ^ T * ((1 + ρ) * m T)) atTop (𝓝 0) := by
    have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const
      ((1 + ρ) * max (k 0) kb)
    rw [zero_mul] at hb
    refine squeeze_zero (fun T => ?_) (fun T => ?_) hb
    · exact mul_nonneg (pow_nonneg hβ0 T) (mul_nonneg (by linarith) (hm0 T))
    · have := hmb T
      have : (1 + ρ) * m T ≤ (1 + ρ) * max (k 0) kb := by nlinarith
      calc β ^ T * ((1 + ρ) * m T) ≤ β ^ T * ((1 + ρ) * max (k 0) kb) :=
            mul_le_mul_of_nonneg_left this (pow_nonneg hβ0 T)
        _ = β ^ T * ((1 + ρ) * max (k 0) kb) := rfl
  have hlimm : Tendsto (fun T => ∑ t ∈ range T, β ^ t * eqCons f δ (m t) 0 (m (t + 1)) +
      β ^ T * ((1 + ρ) * m T)) atTop
      (𝓝 (∑' t, β ^ t * eqCons f δ (m t) 0 (m (t + 1)) + 0)) :=
    hsm.hasSum.tendsto_sum_nat.add hterm
  rw [add_zero] at hlimm
  refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat hlimm (fun T => ?_)
  have h1 := exercise_11_13_value (ρ := ρ) (f := f) (δ := δ) (k := k) (by linarith) T
  have h2 := exercise_11_13_value (ρ := ρ) (f := f) (δ := δ) (k := m) (by linarith) T
  have hm00 : m 0 = k 0 := rfl
  rw [hm00] at h2
  have hsum : ∑ t ∈ range T, β ^ t * (f (k t) - (ρ + δ) * k t) ≤
      ∑ t ∈ range T, β ^ t * (f (m t) - (ρ + δ) * m t) :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (exercise_11_13_h_le hf hfm hd hfk hss hkb hG hδ hk hc t) (pow_nonneg hβ0 t)
  have hkT : 0 ≤ β ^ T * ((1 + ρ) * k T) :=
    mul_nonneg (pow_nonneg hβ0 T) (mul_nonneg (by linarith) (hk T))
  simp only [β] at hsum hkT ⊢
  linarith

/-- **Exercise 11.13b** (LS, p. 464): if `k̄ ≤ f(k₀) + (1 − δ)k₀` (in particular when `k₀ > k̄`,
`f` is monotone and `f(k̄) ≥ δk̄`), the most-rapid-approach path is at `k̄` from `t = 1` on. -/
theorem exercise_11_13_b {δ kb k0 : ℝ} {f : ℝ → ℝ} (h0 : kb ≤ f k0 + (1 - δ) * k0)
    (hG : kb ≤ f kb + (1 - δ) * kb) (t : ℕ) : exMrap f δ kb k0 (t + 1) = kb := by
  induction t with
  | zero => exact min_eq_right h0
  | succ t ih =>
    change min (f (exMrap f δ kb k0 (t + 1)) + (1 - δ) * exMrap f δ kb k0 (t + 1)) kb = kb
    rw [ih]
    exact min_eq_right hG

/-- **Exercise 11.13c** (LS, p. 464): while `f(m_t) + (1 − δ)m_t < k̄` (capital below the
steady state and `k̄` out of reach), the planner consumes nothing: `c_t = 0`. -/
theorem exercise_11_13_c {δ kb k0 : ℝ} {f : ℝ → ℝ} {t : ℕ}
    (hlt : f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t < kb) :
    eqCons f δ (exMrap f δ kb k0 t) 0 (exMrap f δ kb k0 (t + 1)) = 0 := by
  change f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t - 0 -
    min (f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t) kb = 0
  rw [min_eq_left hlt.le]
  ring

/-- **Exercise 11.13d** (LS, p. 465): when `k_{t+1} = f(k_t) + (1 − δ)k_t` (no consumption) and
`f(k_t) ≠ 0`, the saving rate is `s_t = 1`. -/
theorem exercise_11_13_d_one {δ kt kt1 : ℝ} {f : ℝ → ℝ} (hf : f kt ≠ 0)
    (h : kt1 = f kt + (1 - δ) * kt) : (kt1 - (1 - δ) * kt) / f kt = 1 := by
  rw [h, add_sub_cancel_right, div_self hf]

/-- **Exercise 11.13d** (LS, p. 465): once `k_{t+1} = k̄`, the saving rate
`s(k) = (k̄ − (1 − δ)k)/f(k)` is decreasing in `k`: for `k ≤ k'`, `δ ≤ 1`,
`0 < f(k) ≤ f(k')` and `k̄ − (1 − δ)k' ≥ 0`, `s(k') ≤ s(k)` (it turns negative once
`(1 − δ)k > k̄`). -/
theorem exercise_11_13_d_decreasing {δ kb k k' : ℝ} {f : ℝ → ℝ} (hδ : δ ≤ 1) (hk : k ≤ k')
    (hf : 0 < f k) (hff : f k ≤ f k') (hn : 0 ≤ kb - (1 - δ) * k') :
    (kb - (1 - δ) * k') / f k' ≤ (kb - (1 - δ) * k) / f k := by
  have hn' : kb - (1 - δ) * k' ≤ kb - (1 - δ) * k := by nlinarith
  calc (kb - (1 - δ) * k') / f k' ≤ (kb - (1 - δ) * k') / f k :=
        div_le_div_of_nonneg_left hn hf hff
    _ ≤ (kb - (1 - δ) * k) / f k := div_le_div_of_nonneg_right hn' hf.le

end LS.FiscalPoliciesGrowth

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 11.14, 11.16–11.18 (LS, pp. 465–469)

**Exercise 11.14** (CRRA, `f(k) = zk^α`).
* b: at `k̄` the saving rate is `x/f(k) = δk̄/f(k̄) = αδ/(ρ + δ)` (`exercise_11_14_b`);
* c: from `k₀ = k̄/2`, `R̄_{t+1} > 1 + ρ` and consumption rises (`exercise_11_6_d`,
  `exercise_11_6_b_cons`);
* d: with lump-sum `ḡ` the steady-state capital and `R̄` are unchanged and steady-state
  consumption is lower by `ḡ` (`exercise_11_14_d_steady`), but the transition paths differ:
  the same capital path cannot satisfy the CRRA Euler equation in both economies while
  consumption changes (`exercise_11_14_d_paths_differ`).

**Exercise 11.16**: `λ₂` rises with `γ` (`lam2_strictMonoOn`), so the high-`γ` economy
converges more slowly (`exercise_11_7_c`).

**Exercise 11.17** (`g` jumps at `t = 10`, lump-sum taxes).
* unanticipated: before and after the surprise the constant path `k̄` solves the Euler
  equation, and consumption drops by the jump in `g` at `t = 10` (`exercise_11_17_unanticipated`);
* anticipated: the constant path violates the Euler equation at `t = 9`, so consumption and
  capital move before `t = 10` (`exercise_11_17_anticipated`).

**Exercise 11.18** (`∑ βᵗu(c_t − αc_{t−1})`).
* a: the derivative of the objective in `c_t` is `βᵗ[u'(x_t) − αβu'(x_{t+1})]`
  (`exercise_11_18_a`);
* b–c: at an optimal steady state the multiplier is `(1 − αβ)u'((1 − α)c) > 0`, and
  `f'(k) = ρ + δ`, `c = f(k) − δk`, independently of `α` (`exercise_11_18_c`);
* the printed `lim_{c↓0} u'(c) = 0` is false for the stated `u`: `u'(c) → +∞`
  (`exercise_11_18_inada`, `exercise_11_18_printed_false`).
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- **Exercise 11.14b** (LS, p. 465): at the steady state `αzk̄^{α−1} = ρ + δ` (`k̄ > 0`,
`α ≠ 0`, `z ≠ 0`) the saving rate is `x/f(k̄) = δk̄/(zk̄^α) = αδ/(ρ + δ)`. -/
theorem exercise_11_14_b {z α ρ δ k : ℝ} (hz : z ≠ 0) (hα : α ≠ 0) (hk : 0 < k)
    (hss : α * z * k ^ (α - 1) = ρ + δ) : δ * k / (z * k ^ α) = α * δ / (ρ + δ) := by
  have hka : k ^ α = k ^ (α - 1) * k := by rw [← Real.rpow_add_one hk.ne', sub_add_cancel]
  have hp : 0 < k ^ (α - 1) := Real.rpow_pos_of_pos hk _
  rw [← hss, hka]
  field_simp

/-- **Exercise 11.14d** (LS, pp. 465–466): lump-sum `ḡ` leaves the steady state unchanged
(`ρ + δ = f'(k̄)` does not involve `g`; `R̄ = 1 + ρ`) and lowers steady-state consumption by
exactly `ḡ`. -/
theorem exercise_11_14_d_steady {ρ δ k g : ℝ} {f f' : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) :
    eqRbar f' δ 0 0 0 k = 1 + ρ ∧ eqCons f δ k g k = eqCons f δ k 0 k - g := by
  refine ⟨eq_11_6_10 hρ (by norm_num) ((eq_golden_rule hρ).mpr hss), ?_⟩
  unfold eqCons
  ring

/-- **Exercise 11.14d** (LS, pp. 465–466): if the capital path (hence `R̄_{t+1}`) were the same with
and without lump-sum `ḡ ≠ 0`, the CRRA Euler equations `c_t^{−γ} = βR̄c_{t+1}^{−γ}` and
`(c_t − ḡ)^{−γ} = βR̄(c_{t+1} − ḡ)^{−γ}` (`γ ≠ 0`, all consumptions positive) would force
`c_t = c_{t+1}`. Along the transition from `k̄/2` consumption rises strictly, so the paths of
`k`, `c` and `R̄` differ across the two economies. -/
theorem exercise_11_14_d_paths_differ {β γ Rb ct ct1 g : ℝ} (hγ : γ ≠ 0) (hg : g ≠ 0)
    (hc : 0 < ct - g) (hc1 : 0 < ct1 - g) (hg0 : 0 < g)
    (h1 : ct ^ (-γ) = β * Rb * ct1 ^ (-γ)) (h2 : (ct - g) ^ (-γ) = β * Rb * (ct1 - g) ^ (-γ)) :
    ct = ct1 := by
  have hct : 0 < ct := by linarith
  have hct1 : 0 < ct1 := by linarith
  have hp1 : 0 < ct1 ^ (-γ) := Real.rpow_pos_of_pos hct1 _
  have hp2 : 0 < (ct1 - g) ^ (-γ) := Real.rpow_pos_of_pos hc1 _
  have e : (ct / ct1) ^ (-γ) = ((ct - g) / (ct1 - g)) ^ (-γ) := by
    rw [Real.div_rpow hct.le hct1.le, Real.div_rpow hc.le hc1.le, h1, h2]
    field_simp
  have hinj : ct / ct1 = (ct - g) / (ct1 - g) := Real.rpow_left_injOn (neg_ne_zero.mpr hγ)
    (div_pos hct hct1).le (div_pos hc hc1).le e
  rw [div_eq_div_iff hct1.ne' hc1.ne'] at hinj
  have : g * (ct1 - ct) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hg
  · linarith

/-- **Exercise 11.17** (LS, p. 468), unanticipated jump: at the steady state `ρ + δ = f'(k̄)`
the constant path solves the Euler equation for the old `g` (before `t = 10`) and for the new
`g'` (after the surprise), provided `u'` does not vanish; consumption at `t = 10` drops by
`g' − g`. -/
theorem exercise_11_17_unanticipated {ρ δ k g g' : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) (hdu : du (eqCons f δ k g k) ≠ 0) (hdu' : du (eqCons f δ k g' k) ≠ 0) :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g 0 0 = 0 ∧
      eqH (1 / (1 + ρ)) δ f f' du k k k g' 0 g' 0 0 = 0 ∧
      eqCons f δ k g' k = eqCons f δ k g k - (g' - g) := by
  refine ⟨(exercise_11_1_b hρ hdu).mpr hss, (exercise_11_1_b hρ hdu').mpr hss, ?_⟩
  unfold eqCons
  ring

/-- **Exercise 11.17** (LS, p. 468), anticipated jump: if the jump `g → g' ≠ g` at `t = 10` is
known at `t = 0` and `u'` is injective, the constant path `k̄` (`ρ + δ = f'(k̄)`) violates the
Euler equation at `t = 9`: consumption must start to adjust before the jump. -/
theorem exercise_11_17_anticipated {ρ δ k g g' : ℝ} {f f' du : ℝ → ℝ} (hρ : -1 < ρ)
    (hss : ρ + δ = f' k) (hdu : Function.Injective du) (hg : g ≠ g') :
    eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g' 0 0 ≠ 0 := by
  have h1 : 1 + ρ ≠ 0 := by linarith
  have e : eqH (1 / (1 + ρ)) δ f f' du k k k g 0 g' 0 0 =
      du (eqCons f δ k g k) - du (eqCons f δ k g' k) := by
    unfold eqH eqGrossCap
    rw [show f' k - δ = ρ by linarith]
    field_simp
    ring
  rw [e, sub_ne_zero]
  intro h
  have := hdu h
  unfold eqCons at this
  exact hg (by linarith)

/-- **Exercise 11.18a** (LS, p. 469): with `x_t = c_t − αc_{t−1}`, the derivative of
`βᵗu(c_t − αc_{t−1}) + β^{t+1}u(c_{t+1} − αc_t)` in `c_t` is `βᵗ[u'(x_t) − αβu'(x_{t+1})]`;
setting it equal to the multiplier `βᵗλ_t` on feasibility gives the first-order condition. -/
theorem exercise_11_18_a {β α cm c cp : ℝ} {u du : ℝ → ℝ} (t : ℕ)
    (h0 : HasDerivAt u (du (c - α * cm)) (c - α * cm))
    (h1 : HasDerivAt u (du (cp - α * c)) (cp - α * c)) :
    HasDerivAt (fun y => β ^ t * u (y - α * cm) + β ^ (t + 1) * u (cp - α * y))
      (β ^ t * (du (c - α * cm) - α * β * du (cp - α * c))) c := by
  have hx0 : HasDerivAt (fun y => y - α * cm) 1 c := (hasDerivAt_id' c).sub_const _
  have hx1 : HasDerivAt (fun y => cp - α * y) (-α) c :=
    (((hasDerivAt_id' c).const_mul α).const_sub cp).congr_deriv (by ring)
  have a0 := (h0.comp c hx0).const_mul (β ^ t)
  have a1 := (h1.comp c hx1).const_mul (β ^ (t + 1))
  exact (a0.add a1).congr_deriv (by rw [pow_succ]; ring)

/-- **Exercise 11.18b–c** (LS, p. 469): at an optimal steady state, the first-order conditions
`λ = u'(x) − αβu'(x)` (`x = (1 − α)c`) and `λ = βλ(f'(k) + 1 − δ)`, with `u'(x) > 0`,
`α ∈ (−1, 1)`, `β = 1/(1 + ρ) ∈ (0, 1)`, and feasibility `k + c = f(k) + (1 − δ)k`, give
`λ = (1 − αβ)u'(x) > 0`, `f'(k) = ρ + δ` and `c = f(k) − δk`: the steady state does not depend
on `α`. -/
theorem exercise_11_18_c {ρ α δ k c lam dux fk : ℝ} {f : ℝ → ℝ} (hρ : 0 < ρ) (hα0 : -1 < α)
    (hα1 : α < 1) (hdu : 0 < dux) (hlam : lam = dux - α * (1 / (1 + ρ)) * dux)
    (heu : lam = 1 / (1 + ρ) * lam * (fk + 1 - δ)) (hfeas : k + c = f k + (1 - δ) * k) :
    0 < lam ∧ fk = ρ + δ ∧ c = f k - δ * k := by
  have hβ0 : 0 < 1 / (1 + ρ) := by positivity
  have hβ1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hαβ : α * (1 / (1 + ρ)) < 1 := by
    rcases le_or_gt α 0 with h | h
    · nlinarith
    · nlinarith
  have hl : 0 < lam := by
    rw [hlam]
    nlinarith
  refine ⟨hl, ?_, by linarith⟩
  have h1 : 1 + ρ ≠ 0 := by linarith
  have : lam * (1 + ρ) = lam * (fk + 1 - δ) := by
    have e : 1 / (1 + ρ) * lam * (fk + 1 - δ) * (1 + ρ) = lam * (fk + 1 - δ) := by field_simp
    calc lam * (1 + ρ) = 1 / (1 + ρ) * lam * (fk + 1 - δ) * (1 + ρ) := by rw [← heu]
      _ = lam * (fk + 1 - δ) := e
  have := mul_left_cancel₀ hl.ne' this
  linarith

/-- **Exercise 11.18** (LS, p. 469), correct Inada condition: for `u(x) = x^{1−γ}/(1 − γ)` (or
`log x` when `γ = 1`), `u'(x) = x^{−γ}` with `γ > 0`, and `u'(x) → +∞` as `x ↓ 0`. -/
theorem exercise_11_18_inada {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun x : ℝ => x ^ (-γ)) (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- **Exercise 11.18** (LS, p. 469): the printed condition `lim_{c↓0} u'(c) = 0` is false for
the stated utility: `x^{−γ}` does not tend to `0` as `x ↓ 0` for any `γ > 0`. -/
theorem exercise_11_18_printed_false {γ : ℝ} (hγ : 0 < γ) :
    ¬ Tendsto (fun x : ℝ => x ^ (-γ)) (𝓝[>] 0) (𝓝 0) :=
  not_tendsto_nhds_of_tendsto_atTop (exercise_11_18_inada hγ) 0

end LS.FiscalPoliciesGrowth

set_option linter.style.longLine false
#print axioms LS.FiscalPoliciesGrowth.tsDiscount
#print axioms LS.FiscalPoliciesGrowth.tsGross
#print axioms LS.FiscalPoliciesGrowth.tsRate
#print axioms LS.FiscalPoliciesGrowth.tsLongRate
#print axioms LS.FiscalPoliciesGrowth.ts_discount_eq_inv_gross
#print axioms LS.FiscalPoliciesGrowth.ts_prod_discount
#print axioms LS.FiscalPoliciesGrowth.eq_11_3_1_approx
#print axioms LS.FiscalPoliciesGrowth.eq_11_3_1_approx_strict
#print axioms LS.FiscalPoliciesGrowth.ts_step
#print axioms LS.FiscalPoliciesGrowth.ts_sum_rates
#print axioms LS.FiscalPoliciesGrowth.eq_11_3_3
#print axioms LS.FiscalPoliciesGrowth.eq_11_3_2
#print axioms LS.FiscalPoliciesGrowth.ts_holding_return
#print axioms LS.FiscalPoliciesGrowth.ts_holding_return_zero
#print axioms LS.FiscalPoliciesGrowth.ts_flat_yield_curve
#print axioms LS.FiscalPoliciesGrowth.ts_crra_rate
#print axioms LS.FiscalPoliciesGrowth.gdValue
#print axioms LS.FiscalPoliciesGrowth.govDebt
#print axioms LS.FiscalPoliciesGrowth.gd_value_step
#print axioms LS.FiscalPoliciesGrowth.eq_11_4_1_deficit
#print axioms LS.FiscalPoliciesGrowth.footnote_5
#print axioms LS.FiscalPoliciesGrowth.eq_11_4_2
#print axioms LS.FiscalPoliciesGrowth.eq_11_4_4
#print axioms LS.FiscalPoliciesGrowth.gd_finite_horizon
#print axioms LS.FiscalPoliciesGrowth.gd_qB_tail
#print axioms LS.FiscalPoliciesGrowth.gd_no_ponzi
#print axioms LS.FiscalPoliciesGrowth.gd_no_ponzi_shift
#print axioms LS.FiscalPoliciesGrowth.gdOnePeriod
#print axioms LS.FiscalPoliciesGrowth.gd_one_period_value
#print axioms LS.FiscalPoliciesGrowth.gdConsol
#print axioms LS.FiscalPoliciesGrowth.gd_consol_value
#print axioms LS.FiscalPoliciesGrowth.gd_holding_return
#print axioms LS.FiscalPoliciesGrowth.gd_net_return_independent
#print axioms LS.FiscalPoliciesGrowth.eq_11_2_3
#print axioms LS.FiscalPoliciesGrowth.hhGross
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_1_capital
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_1
#print axioms LS.FiscalPoliciesGrowth.hhCapitalWealth
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_2
#print axioms LS.FiscalPoliciesGrowth.hh_capital_indifferent
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_4
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_4_rate
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_3
#print axioms LS.FiscalPoliciesGrowth.HHOptimal
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_5a
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_6b
#print axioms LS.FiscalPoliciesGrowth.hh_foc_sufficient
#print axioms LS.FiscalPoliciesGrowth.hh_log_instance
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_5b_interior
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_5b_corner
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_5b
#print axioms LS.FiscalPoliciesGrowth.FirmHomogeneous
#print axioms LS.FiscalPoliciesGrowth.firm_euler
#print axioms LS.FiscalPoliciesGrowth.firm_value
#print axioms LS.FiscalPoliciesGrowth.eq_11_5_7
#print axioms LS.FiscalPoliciesGrowth.firm_zero_profit
#print axioms LS.FiscalPoliciesGrowth.firm_intensive
#print axioms LS.FiscalPoliciesGrowth.firm_intensive_form
#print axioms LS.FiscalPoliciesGrowth.firm_partial_k
#print axioms LS.FiscalPoliciesGrowth.firm_partial_n
#print axioms LS.FiscalPoliciesGrowth.eqCons
#print axioms LS.FiscalPoliciesGrowth.eqGrossCap
#print axioms LS.FiscalPoliciesGrowth.eqRbar
#print axioms LS.FiscalPoliciesGrowth.eqH
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_2
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_3
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_3_converse
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_8e
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_8f
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_8g
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_8h
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_8h_inv
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_9
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_6_iff
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_7
#print axioms LS.FiscalPoliciesGrowth.eq_ss_indep_g_tauc
#print axioms LS.FiscalPoliciesGrowth.eq_ss_unique
#print axioms LS.FiscalPoliciesGrowth.eq_golden_rule
#print axioms LS.FiscalPoliciesGrowth.eq_11_6_10
#print axioms LS.FiscalPoliciesGrowth.eq_cd_steady_state
#print axioms LS.FiscalPoliciesGrowth.eq_cd_steady_unique
#print axioms LS.FiscalPoliciesGrowth.eq_cd_steady_antitone
#print axioms LS.FiscalPoliciesGrowth.doctrine_1_euler
#print axioms LS.FiscalPoliciesGrowth.doctrine_1_planner_bound
#print axioms LS.FiscalPoliciesGrowth.doctrine_1_planner_optimal
#print axioms LS.FiscalPoliciesGrowth.doctrine_1_timing
#print axioms LS.FiscalPoliciesGrowth.doctrine_2_const_tauc
#print axioms LS.FiscalPoliciesGrowth.doctrine_2_tau_n
#print axioms LS.FiscalPoliciesGrowth.doctrine_3_rise_lowers
#print axioms LS.FiscalPoliciesGrowth.doctrine_3_as_capital_tax
#print axioms LS.FiscalPoliciesGrowth.doctrine_4_rate
#print axioms LS.FiscalPoliciesGrowth.doctrine_4_steady_lower
#print axioms LS.FiscalPoliciesGrowth.LaSolves
#print axioms LS.FiscalPoliciesGrowth.LaWL2
#print axioms LS.FiscalPoliciesGrowth.laPath
#print axioms LS.FiscalPoliciesGrowth.laFwd
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_4
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_4_coeffs
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_5
#print axioms LS.FiscalPoliciesGrowth.la_roots
#print axioms LS.FiscalPoliciesGrowth.footnote_19
#print axioms LS.FiscalPoliciesGrowth.laPath_zero
#print axioms LS.FiscalPoliciesGrowth.laPath_succ
#print axioms LS.FiscalPoliciesGrowth.la_fwd_step
#print axioms LS.FiscalPoliciesGrowth.la_fwd_summable
#print axioms LS.FiscalPoliciesGrowth.la_fwd_bound
#print axioms LS.FiscalPoliciesGrowth.la_l2_bounded
#print axioms LS.FiscalPoliciesGrowth.la_step_estimate
#print axioms LS.FiscalPoliciesGrowth.la_choose_m
#print axioms LS.FiscalPoliciesGrowth.la_backward_l2
#print axioms LS.FiscalPoliciesGrowth.la_forward_l2
#print axioms LS.FiscalPoliciesGrowth.la_wl2_iff_scaled
#print axioms LS.FiscalPoliciesGrowth.la_backward_wl2
#print axioms LS.FiscalPoliciesGrowth.la_geom_wl2_zero
#print axioms LS.FiscalPoliciesGrowth.la_wl2_sub
#print axioms LS.FiscalPoliciesGrowth.la_wl2_add
#print axioms LS.FiscalPoliciesGrowth.la_wl2_smul
#print axioms LS.FiscalPoliciesGrowth.la_wl2_shift
#print axioms LS.FiscalPoliciesGrowth.la_wl2_const
#print axioms LS.FiscalPoliciesGrowth.la_wl2_sum
#print axioms LS.FiscalPoliciesGrowth.la_forcing_wl2
#print axioms LS.FiscalPoliciesGrowth.laSolution
#print axioms LS.FiscalPoliciesGrowth.la_coeff
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_8
#print axioms LS.FiscalPoliciesGrowth.la_solution_wl2
#print axioms LS.FiscalPoliciesGrowth.la_unique
#print axioms LS.FiscalPoliciesGrowth.la_split_exists_unique
#print axioms LS.FiscalPoliciesGrowth.la_both_small
#print axioms LS.FiscalPoliciesGrowth.la_both_large_unique
#print axioms LS.FiscalPoliciesGrowth.la_both_large_none
#print axioms LS.FiscalPoliciesGrowth.la_both_large_printed_false
#print axioms LS.FiscalPoliciesGrowth.la_planner_split
#print axioms LS.FiscalPoliciesGrowth.la_planner_inv
#print axioms LS.FiscalPoliciesGrowth.la_p421_claim
#print axioms LS.FiscalPoliciesGrowth.lin_phi2
#print axioms LS.FiscalPoliciesGrowth.lin_phi0
#print axioms LS.FiscalPoliciesGrowth.lin_phi1
#print axioms LS.FiscalPoliciesGrowth.lin_phi_ratio
#print axioms LS.FiscalPoliciesGrowth.lin_lambda_prod
#print axioms LS.FiscalPoliciesGrowth.lin_lambda_prod_planner
#print axioms LS.FiscalPoliciesGrowth.lin_lambda_prod_distorted
#print axioms LS.FiscalPoliciesGrowth.lin_crra_sum
#print axioms LS.FiscalPoliciesGrowth.lam2
#print axioms LS.FiscalPoliciesGrowth.lamSum
#print axioms LS.FiscalPoliciesGrowth.lam2_den_pos
#print axioms LS.FiscalPoliciesGrowth.lam2_pos
#print axioms LS.FiscalPoliciesGrowth.lam2_root
#print axioms LS.FiscalPoliciesGrowth.lam1
#print axioms LS.FiscalPoliciesGrowth.lam_sum_prod
#print axioms LS.FiscalPoliciesGrowth.lam2_lt_one
#print axioms LS.FiscalPoliciesGrowth.lam2_split
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_16
#print axioms LS.FiscalPoliciesGrowth.lam2_inv_eq
#print axioms LS.FiscalPoliciesGrowth.lam2_strictMonoOn
#print axioms LS.FiscalPoliciesGrowth.lam2_tendsto_zero
#print axioms LS.FiscalPoliciesGrowth.lam2_tendsto_one
#print axioms LS.FiscalPoliciesGrowth.lam2Printed
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_16_printed_false
#print axioms LS.FiscalPoliciesGrowth.hallStep
#print axioms LS.FiscalPoliciesGrowth.hall_summable
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_10
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_11
#print axioms LS.FiscalPoliciesGrowth.hallForcing
#print axioms LS.FiscalPoliciesGrowth.hall_fwd_forcing
#print axioms LS.FiscalPoliciesGrowth.hall_k_before
#print axioms LS.FiscalPoliciesGrowth.hall_k_after
#print axioms LS.FiscalPoliciesGrowth.hall_dot_summable
#print axioms LS.FiscalPoliciesGrowth.hall_dot_tsum
#print axioms LS.FiscalPoliciesGrowth.hall_mulVec_summable
#print axioms LS.FiscalPoliciesGrowth.hall_mulVec_tsum
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_13_fixed
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_13a
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_13b
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_13c
#print axioms LS.FiscalPoliciesGrowth.hallJumpMat
#print axioms LS.FiscalPoliciesGrowth.hallPulseMat
#print axioms LS.FiscalPoliciesGrowth.hall_jump_path
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_14
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_14_printed_off_by_one
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_14_corrected
#print axioms LS.FiscalPoliciesGrowth.hall_pulse_path
#print axioms LS.FiscalPoliciesGrowth.eq_11_10_15
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_3
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_4
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_6
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_7
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_8
#print axioms LS.FiscalPoliciesGrowth.eq_11_11_9
#print axioms LS.FiscalPoliciesGrowth.growth_Rbar_strictMono
#print axioms LS.FiscalPoliciesGrowth.growth_k_strictAnti
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_1
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_2
#print axioms LS.FiscalPoliciesGrowth.elastic_reduce
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_5
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_8
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_9
#print axioms LS.FiscalPoliciesGrowth.elastic_ratio_unique
#print axioms LS.FiscalPoliciesGrowth.elastic_wedges
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_11
#print axioms LS.FiscalPoliciesGrowth.hrCons
#print axioms LS.FiscalPoliciesGrowth.hrHours
#print axioms LS.FiscalPoliciesGrowth.hr_solution
#print axioms LS.FiscalPoliciesGrowth.hr_solution_unique
#print axioms LS.FiscalPoliciesGrowth.hr_g_grows
#print axioms LS.FiscalPoliciesGrowth.hr_tau_n_shrinks
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_15a
#print axioms LS.FiscalPoliciesGrowth.eq_11_12_15c
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_4
#print axioms LS.FiscalPoliciesGrowth.tc_date0_iff
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_5
#print axioms LS.FiscalPoliciesGrowth.tc_portfolio_indet
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_1
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_10
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_11
#print axioms LS.FiscalPoliciesGrowth.tc_euler_redundant
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_10_printed_false
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_12
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_15
#print axioms LS.FiscalPoliciesGrowth.tc_foreign_cons
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_14
#print axioms LS.FiscalPoliciesGrowth.tc_cons_gap
#print axioms LS.FiscalPoliciesGrowth.tc_initial_equal
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_18
#print axioms LS.FiscalPoliciesGrowth.eq_11_13_19
#print axioms LS.FiscalPoliciesGrowth.loglin_steady
#print axioms LS.FiscalPoliciesGrowth.eq_11_A_1
#print axioms LS.FiscalPoliciesGrowth.eq_11_A_3
#print axioms LS.FiscalPoliciesGrowth.loglin_solves_iff
#print axioms LS.FiscalPoliciesGrowth.exCdSteady
#print axioms LS.FiscalPoliciesGrowth.ex_cd_steady
#print axioms LS.FiscalPoliciesGrowth.ex_cd_steady_unique
#print axioms LS.FiscalPoliciesGrowth.ex_cons_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_d_tax
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_d_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_e_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_e_transition
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_e_return
#print axioms LS.FiscalPoliciesGrowth.exercise_11_1_f
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_c_capital
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_c_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_c_return
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_d_value
#print axioms LS.FiscalPoliciesGrowth.exercise_11_2_d_infeasible
#print axioms LS.FiscalPoliciesGrowth.exPsiCons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_a_foc
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_a_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_a_capital
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_a_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_a_invest_cd
#print axioms LS.FiscalPoliciesGrowth.exPsi
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_d
#print axioms LS.FiscalPoliciesGrowth.exercise_11_3_e
#print axioms LS.FiscalPoliciesGrowth.exercise_11_4_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_4_c_path
#print axioms LS.FiscalPoliciesGrowth.exercise_11_4_c_levy
#print axioms LS.FiscalPoliciesGrowth.exercise_11_4_d_distorts
#print axioms LS.FiscalPoliciesGrowth.ex_net_strictMonoOn
#print axioms LS.FiscalPoliciesGrowth.ex_cd_marginal_strictAntiOn
#print axioms LS.FiscalPoliciesGrowth.ex_cd_hasDerivAt
#print axioms LS.FiscalPoliciesGrowth.exercise_11_5_b_capital
#print axioms LS.FiscalPoliciesGrowth.exercise_11_5_b_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_5_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_d
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_b_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_open_capital
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_open_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_open_plan
#print axioms LS.FiscalPoliciesGrowth.exercise_11_6_welfare
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_a
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_b_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_b_return
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_b_cons
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_7_d_anticipation
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_d
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_e_budget
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_e_plan
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_e_optimal
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_g_plan
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_g_kbar
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_g_beats_shutdown
#print axioms LS.FiscalPoliciesGrowth.exercise_11_8_g_hint
#print axioms LS.FiscalPoliciesGrowth.ex_lin_weight
#print axioms LS.FiscalPoliciesGrowth.ex_lin_pv
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_a_bound
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_a_attain
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_a_unique
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_b_bound
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_b_attain
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_b_unique
#print axioms LS.FiscalPoliciesGrowth.exercise_11_9_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_10_a
#print axioms LS.FiscalPoliciesGrowth.exercise_11_10_d_rate
#print axioms LS.FiscalPoliciesGrowth.exercise_11_10_d_long
#print axioms LS.FiscalPoliciesGrowth.exMrap
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_a
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_value
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_mrap_feasible
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_h_le
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_optimal
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_d_one
#print axioms LS.FiscalPoliciesGrowth.exercise_11_13_d_decreasing
#print axioms LS.FiscalPoliciesGrowth.exercise_11_14_b
#print axioms LS.FiscalPoliciesGrowth.exercise_11_14_d_steady
#print axioms LS.FiscalPoliciesGrowth.exercise_11_14_d_paths_differ
#print axioms LS.FiscalPoliciesGrowth.exercise_11_17_unanticipated
#print axioms LS.FiscalPoliciesGrowth.exercise_11_17_anticipated
#print axioms LS.FiscalPoliciesGrowth.exercise_11_18_a
#print axioms LS.FiscalPoliciesGrowth.exercise_11_18_c
#print axioms LS.FiscalPoliciesGrowth.exercise_11_18_inada
#print axioms LS.FiscalPoliciesGrowth.exercise_11_18_printed_false
