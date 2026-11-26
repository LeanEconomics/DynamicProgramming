import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import LSFiscalPoliciesGrowth.Firm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import LSCompleteMarkets.EventTree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The nonstochastic economy: households and firms (LS §16.2, pp. 664–667)

Ljungqvist and Sargent (LS), §16.2. A household with flat-rate taxes on capital and labour
income trades capital and one-period government bonds. This module proves:

* Euler's theorem (16.2.4) for the constant-returns technology, by the Chapter 11 result
  `LS.FiscalPoliciesGrowth.firm_euler` (`eq_16_2_4`);
* the household's first-order conditions (16.2.11a,b) from (16.2.7)–(16.2.10) and the
  no-arbitrage condition (16.2.12) (`eq_16_2_11`, `eq_16_2_12`);
* the consolidation of two consecutive budget constraints (16.2.13) (`eq_16_2_13`), and the
  text's argument that a bounded budget set forces (16.2.12): when the coefficient of `k_{t+1}`
  in (16.2.13) is not zero the household's resources are unbounded (`hh_unbounded_of_arbitrage`,
  `eq_16_2_12_of_bounded`);
* the present-value budget constraint (16.2.14) by repeated substitution, for a general
  non-asset income `y_t` (`hh_pv_finite`, `hh_pv_partial`), and, under the transversality
  conditions (16.2.15)–(16.2.16), convergence of the partial sums of the present value of
  `c_t − (1 − τ_tⁿ)w_t n_t` to initial wealth (`eq_16_2_14_partial`), hence (16.2.14) whenever
  both present values converge (`eq_16_2_14`);
* the firm's conditions (16.2.18) and zero profits under constant returns (`eq_16_2_18`,
  `hh_firm_zero_profit`), from Chapter 11, and nonnegative bounded profits along rays are zero
  (`hh_profit_bounded_ray`).

The price of time-`t` goods is `q_t = ∏_{i<t} R_i⁻¹` (`hhQ`), as in (16.5.2).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- **(16.2.4)** (LS, p. 664): Euler's theorem `F(k, n) = F_k k + F_n n` for a linearly
homogeneous `F` differentiable at `(k, n)` with derivative `L` (`F_k = L(1,0)`, `F_n = L(0,1)`);
this is Chapter 11's `firm_euler`. -/
theorem eq_16_2_4 {F : ℝ × ℝ → ℝ} (hF : LS.FiscalPoliciesGrowth.FirmHomogeneous F)
    {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (hd : HasFDerivAt F L x) :
    F x = L (1, 0) * x.1 + L (0, 1) * x.2 :=
  LS.FiscalPoliciesGrowth.firm_euler hF hd

/-- **(16.2.11a,b)** (LS, p. 665): substituting `u_c(t) = λ_t` (16.2.7) into (16.2.8) and
(16.2.9) gives `u_ℓ(t) = u_c(t)(1 − τ_tⁿ)w_t` and
`u_c(t) = βu_c(t+1)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]`. -/
theorem eq_16_2_11 {β δ uc uc1 ul lam lam1 τn w τk1 r1 : ℝ} (h7 : uc = lam) (h7' : uc1 = lam1)
    (h8 : ul = lam * (1 - τn) * w) (h9 : lam = β * lam1 * ((1 - τk1) * r1 + 1 - δ)) :
    ul = uc * (1 - τn) * w ∧ uc = β * uc1 * ((1 - τk1) * r1 + 1 - δ) := by
  subst h7 h7'
  exact ⟨h8, h9⟩

/-- **(16.2.12)** (LS, p. 666): the first-order conditions (16.2.9) and (16.2.10) for capital
and bonds imply the no-arbitrage condition `R_t = (1 − τ_{t+1}^k)r_{t+1} + 1 − δ`. -/
theorem eq_16_2_12 {β δ lam lam1 τk1 r1 R : ℝ} (hlam : lam ≠ 0) (hR : R ≠ 0)
    (h9 : lam = β * lam1 * ((1 - τk1) * r1 + 1 - δ)) (h10 : lam * (1 / R) = β * lam1) :
    R = (1 - τk1) * r1 + 1 - δ := by
  have h10' : β * lam1 = lam / R := by rw [← h10]; ring
  have h : lam = lam / R * ((1 - τk1) * r1 + 1 - δ) := by nth_rewrite 1 [h9]; rw [h10']
  rw [div_mul_eq_mul_div, eq_div_iff hR] at h
  exact mul_left_cancel₀ hlam h

/-- **(16.2.13)** (LS, p. 666): consolidating the budget constraints (16.2.6) of dates `t` and
`t + 1` by eliminating `b_{t+1}`. -/
theorem eq_16_2_13 {δ c c1 k k1 k2 b b1 b2 R R1 τn τn1 w w1 n n1 τk τk1 r r1 : ℝ}
    (hR : R ≠ 0) (hR1 : R1 ≠ 0)
    (h0 : c + k1 + b1 / R = (1 - τn) * w * n + ((1 - τk) * r + 1 - δ) * k + b)
    (h1 : c1 + k2 + b2 / R1 = (1 - τn1) * w1 * n1 + ((1 - τk1) * r1 + 1 - δ) * k1 + b1) :
    c + c1 / R + k2 / R + b2 / (R * R1) =
      (1 - τn) * w * n + (1 - τn1) * w1 * n1 / R
        + (((1 - τk1) * r1 + 1 - δ) / R - 1) * k1 + ((1 - τk) * r * k + (1 - δ) * k + b) := by
  have e : b2 / (R * R1) = (b2 / R1) / R := by field_simp
  rw [e]
  have e1 : b1 = c1 + k2 + b2 / R1 - (1 - τn1) * w1 * n1 - ((1 - τk1) * r1 + 1 - δ) * k1 := by
    linarith
  rw [e1] at h0
  field_simp at h0 ⊢
  linarith

/-- LS, p. 666: if the coefficient of `k_{t+1}` in (16.2.13) is not zero, the household's
resources `Y + a k_{t+1}` exceed any bound for a suitable (long or short) position `k_{t+1}`. -/
theorem hh_unbounded_of_arbitrage {Y a : ℝ} (ha : a ≠ 0) (M : ℝ) : ∃ k1 : ℝ, M < Y + a * k1 :=
  ⟨(M - Y + 1) / a, by field_simp; linarith⟩

/-- **(16.2.12)** (LS, p. 666): a bounded budget set forces the no-arbitrage condition: if the
right side of (16.2.13) is bounded in `k_{t+1}`, then `R_t = (1 − τ_{t+1}^k)r_{t+1} + 1 − δ`. -/
theorem eq_16_2_12_of_bounded {Y R X : ℝ} (hR : R ≠ 0)
    (hb : ∃ B, ∀ k1 : ℝ, Y + (X / R - 1) * k1 ≤ B) : R = X := by
  by_contra hne
  have ha : X / R - 1 ≠ 0 := by
    intro h
    apply hne
    have : X / R = 1 := by linarith
    field_simp at this
    linarith
  obtain ⟨B, hB⟩ := hb
  obtain ⟨k1, hk1⟩ := hh_unbounded_of_arbitrage (Y := Y) ha B
  linarith [hB k1]

/-- The price of time-`t` goods in units of time-0 goods, `q_t = ∏_{i<t} R_i⁻¹` (16.5.2). -/
noncomputable def hhQ (R : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ Finset.range t, (R i)⁻¹

/-- `q_{t+1} = q_t / R_t`. -/
theorem hhQ_succ (R : ℕ → ℝ) (t : ℕ) : hhQ R (t + 1) = hhQ R t / R t := by
  simp [hhQ, Finset.prod_range_succ, div_eq_mul_inv, mul_comm]

/-- LS, p. 666: the household's beginning-of-period wealth
`[(1 − τ_t^k)r_t + 1 − δ]k_t + b_t`. -/
def hhWealth (δ : ℝ) (τk r k b : ℕ → ℝ) (t : ℕ) : ℝ := ((1 - τk t) * r t + 1 - δ) * k t + b t

/-- LS, p. 666, repeated substitution behind (16.2.14): under budget constraints with
non-asset income `y_t` (in (16.2.6), `y_t = (1 − τ_tⁿ)w_t n_t`) and no-arbitrage (16.2.12), for
every horizon `T`, `∑_{t<T} q_t c_t + q_T a_T = ∑_{t<T} q_t y_t + a_0` with `a_t` the wealth. -/
theorem hh_pv_finite {δ : ℝ} {c k b R y τk r : ℕ → ℝ} (hR : ∀ t, R t ≠ 0)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t = y t + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ) (T : ℕ) :
    ∑ t ∈ Finset.range T, hhQ R t * c t + hhQ R T * hhWealth δ τk r k b T =
      ∑ t ∈ Finset.range T, hhQ R t * y t + hhWealth δ τk r k b 0 := by
  induction T with
  | zero => simp [hhQ]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hq : hhQ R (T + 1) * hhWealth δ τk r k b (T + 1) =
        hhQ R T * (k (T + 1) + b (T + 1) / R T) := by
      rw [hhQ_succ]
      unfold hhWealth
      rw [← hna T]
      field_simp [hR T]
    have hT := hbud T
    rw [hq]
    unfold hhWealth at ih ⊢
    have : hhQ R T * (c T + (k (T + 1) + b (T + 1) / R T)) =
        hhQ R T * (y T + ((1 - τk T) * r T + 1 - δ) * k T + b T) := by
      rw [← hT]; ring
    linarith

/-- LS, (16.2.14)–(16.2.16), pp. 666–667, for a general non-asset income `y_t`: under the budget
constraints, no-arbitrage and the transversality conditions `q_T k_{T+1} → 0` (16.2.15) and
`q_T b_{T+1}/R_T → 0` (16.2.16), the partial sums of `∑ q_t(c_t − y_t)` converge to the initial
wealth `[(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0`. -/
theorem hh_pv_partial {δ : ℝ} {c k b R y τk r : ℕ → ℝ} (hR : ∀ t, R t ≠ 0)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t = y t + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ)
    (htk : Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0))
    (htb : Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, hhQ R t * (c t - y t)) atTop
      (𝓝 (((1 - τk 0) * r 0 + 1 - δ) * k 0 + b 0)) := by
  have hrem : Tendsto (fun T => hhQ R (T + 1) * hhWealth δ τk r k b (T + 1)) atTop (𝓝 0) := by
    have e : ∀ T, hhQ R (T + 1) * hhWealth δ τk r k b (T + 1) =
        hhQ R T * k (T + 1) + hhQ R T * (b (T + 1) / R T) := by
      intro T
      rw [hhQ_succ]
      unfold hhWealth
      rw [← hna T]
      field_simp [hR T]
    simp_rw [e]
    simpa using htk.add htb
  have hrem' : Tendsto (fun T => hhQ R T * hhWealth δ τk r k b T) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hrem
  have hid : ∀ T, ∑ t ∈ Finset.range T, hhQ R t * (c t - y t) =
      hhWealth δ τk r k b 0 - hhQ R T * hhWealth δ τk r k b T := by
    intro T
    have := hh_pv_finite hR hbud hna T
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  simp_rw [hid]
  have := (tendsto_const_nhds (x := hhWealth δ τk r k b 0)).sub hrem'
  simpa [hhWealth] using this

/-- LS, (16.2.14)–(16.2.16), pp. 666–667: under (16.2.6), (16.2.12) and the transversality
conditions (16.2.15)–(16.2.16), the partial sums of `∑ q_t[c_t − (1 − τ_tⁿ)w_t n_t]` converge to
the initial wealth `[(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0`. -/
theorem eq_16_2_14_partial {δ : ℝ} {c k b R τn w n τk r : ℕ → ℝ} (hR : ∀ t, R t ≠ 0)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t =
      (1 - τn t) * w t * n t + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ)
    (htk : Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0))
    (htb : Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, hhQ R t * (c t - (1 - τn t) * w t * n t)) atTop
      (𝓝 (((1 - τk 0) * r 0 + 1 - δ) * k 0 + b 0)) :=
  hh_pv_partial (y := fun t => (1 - τn t) * w t * n t) hR hbud hna htk htb

/-- **(16.2.14)** (LS, p. 666): the household's present-value budget constraint
`∑ q_t c_t = ∑ q_t(1 − τ_tⁿ)w_t n_t + [(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0`, under (16.2.6),
(16.2.12) and the transversality conditions (16.2.15)–(16.2.16), whenever the two present values
converge. -/
theorem eq_16_2_14 {δ C Y : ℝ} {c k b R τn w n τk r : ℕ → ℝ} (hR : ∀ t, R t ≠ 0)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t =
      (1 - τn t) * w t * n t + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ)
    (htk : Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0))
    (htb : Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0))
    (hC : HasSum (fun t => hhQ R t * c t) C)
    (hY : HasSum (fun t => hhQ R t * ((1 - τn t) * w t * n t)) Y) :
    C = Y + (((1 - τk 0) * r 0 + 1 - δ) * k 0 + b 0) := by
  have h1 := eq_16_2_14_partial hR hbud hna htk htb
  have h2 : Tendsto (fun T => ∑ t ∈ Finset.range T, hhQ R t * (c t - (1 - τn t) * w t * n t))
      atTop (𝓝 (C - Y)) := by
    have := (hC.sub hY).tendsto_sum_nat
    simpa [mul_sub] using this
  have := tendsto_nhds_unique h2 h1
  linarith

/-- **(16.2.18)** (LS, p. 667): at a profit maximum of `F(k, n) − rk − wn` the firm pays
factors their marginal products, `r = F_k`, `w = F_n` (Chapter 11's `eq_11_5_7`). -/
theorem eq_16_2_18 {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (hd : HasFDerivAt F L x)
    {r w : ℝ} (hmax : IsLocalMax (fun y : ℝ × ℝ => F y - r * y.1 - w * y.2) x) :
    r = L (1, 0) ∧ w = L (0, 1) :=
  LS.FiscalPoliciesGrowth.eq_11_5_7 hd hmax

/-- LS, p. 667: by (16.2.4), profits are `Π = [F_k − r]k + [F_n − w]n`, so with (16.2.18)
pure profits are zero. -/
theorem hh_firm_zero_profit {F : ℝ × ℝ → ℝ} (hF : LS.FiscalPoliciesGrowth.FirmHomogeneous F)
    {L : ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ} (hd : HasFDerivAt F L x) (r w : ℝ) :
    F x - r * x.1 - w * x.2 = (L (1, 0) - r) * x.1 + (L (0, 1) - w) * x.2 ∧
      F x - L (1, 0) * x.1 - L (0, 1) * x.2 = 0 := by
  rw [eq_16_2_4 hF hd]
  constructor <;> ring

/-- LS, p. 667: with constant returns, profits are nonnegative and bounded along rays only if
they are zero: if `Π(λx) = λΠ(x)` for `λ > 0` and `Π` is bounded above on the ray, then
`Π(x) ≤ 0`; together with `Π(x) ≥ 0` this gives `Π(x) = 0`. -/
theorem hh_profit_bounded_ray {P : ℝ → ℝ} {p B : ℝ} (hhom : ∀ lam : ℝ, 0 < lam → P lam = lam * p)
    (hB : ∀ lam : ℝ, 0 < lam → P lam ≤ B) (hp : 0 ≤ p) : p = 0 := by
  by_contra hne
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hne)
  have hl : 0 < (|B| + 1) / p := by positivity
  have := hB _ hl
  rw [hhom _ hl] at this
  field_simp at this
  linarith [le_abs_self B]

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Ramsey problem and the zero limiting capital tax (LS §16.3–§16.4, pp. 668–670)

Ljungqvist and Sargent (LS), §16.3 and §16.4.

* §16.3: the economy's primitives (`RamseyEconomy`: `β`, `δ`, the technology `F(k, n)` with its
  partial derivatives, and the marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`), feasible allocations
  (`rmFeasible`, (16.2.3)), competitive equilibria (`rmIsCE`) and the Ramsey problem
  (`rmIsRamsey`). The household's problem enters the competitive equilibrium through its
  first-order conditions (16.2.10)–(16.2.12), its budget constraints (16.2.6) and the
  transversality conditions (16.2.15)–(16.2.16) (the characterisation the chapter works with,
  §16.2.2 and §16.5); the price system is not required to be bounded.
* §16.4: Chamley's revenue identity `τ^k r k + τⁿ w n = F − r̃k − w̃n` (`rm_chamley_revenue`); the
  household's budget is implied by the government's budget and feasibility (`rm_household_budget`,
  "redundant", p. 669); the first-order condition (16.4.2) for `k_{t+1}` from the Lagrangian
  (16.4.1) (`eq_16_4_2`); the steady-state conditions (16.4.3)–(16.4.5) and **Proposition 1**:
  in a steady state the capital tax is zero (`eq_16_4_3`, `eq_16_4_4`, `eq_16_4_5`,
  `proposition_1`, `proposition_1_seq`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, §16.2–§16.3, pp. 664–668: the primitives of the nonstochastic economy: the discount
factor `β`, the depreciation rate `δ`, the technology `F(k, n)` with partial derivatives
`F_k`, `F_n`, and the marginal utilities `u_c(c, ℓ)`, `u_ℓ(c, ℓ)`. -/
structure RamseyEconomy where
  /-- The discount factor. -/
  β : ℝ
  /-- The depreciation rate. -/
  δ : ℝ
  /-- The technology `F(k, n)`. -/
  F : ℝ → ℝ → ℝ
  /-- The marginal product of capital `F_k(k, n)`. -/
  Fk : ℝ → ℝ → ℝ
  /-- The marginal product of labour `F_n(k, n)`. -/
  Fn : ℝ → ℝ → ℝ
  /-- The marginal utility of consumption `u_c(c, ℓ)`. -/
  uc : ℝ → ℝ → ℝ
  /-- The marginal utility of leisure `u_ℓ(c, ℓ)`. -/
  ul : ℝ → ℝ → ℝ

/-- LS, Definition (p. 668): a feasible allocation satisfies the technology (16.2.3),
`c_t + g_t + k_{t+1} = F(k_t, n_t) + (1 − δ)k_t`. -/
def rmFeasible (E : RamseyEconomy) (c n k g : ℕ → ℝ) : Prop :=
  ∀ t, c t + g t + k (t + 1) = E.F (k t) (n t) + (1 - E.δ) * k t

/-- LS, Definition (p. 668): a competitive equilibrium: a feasible allocation `(c, n, k)` given
`g`, a price system `(w, r, R)` and a government policy `(g, τ^k, τⁿ, b)` such that the firm
pays marginal products (16.2.18), the household's first-order conditions (16.2.10), (16.2.11a),
no-arbitrage (16.2.12), its budget constraints (16.2.6) and the transversality conditions
(16.2.15)–(16.2.16) hold (leisure is `ℓ_t = 1 − n_t`), and the government budget (16.2.5) holds
every period. -/
def rmIsCE (E : RamseyEconomy) (c n k g τk τn b r w R : ℕ → ℝ) : Prop :=
  rmFeasible E c n k g ∧
  (∀ t, r t = E.Fk (k t) (n t) ∧ w t = E.Fn (k t) (n t)) ∧
  (∀ t, 0 < R t) ∧
  (∀ t, E.uc (c t) (1 - n t) = E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * R t) ∧
  (∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * (1 - τn t) * w t) ∧
  (∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - E.δ) ∧
  (∀ t, c t + k (t + 1) + b (t + 1) / R t =
    (1 - τn t) * w t * n t + ((1 - τk t) * r t + 1 - E.δ) * k t + b t) ∧
  Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0) ∧
  Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0) ∧
  (∀ t, g t = τk t * r t * k t + τn t * w t * n t + b (t + 1) / R t - b t)

/-- LS, Definition (p. 668): given `k₀`, `b₀` and the restricted initial capital tax `τ₀^k`,
the Ramsey problem is to choose a competitive equilibrium maximizing (16.2.1): the welfare
`∑ βᵗ u(c_t, 1 − n_t)` of the chosen equilibrium is at least that of every competitive
equilibrium with the same `g`, `k₀`, `b₀` and `τ₀^k` whose welfare converges. -/
def rmIsRamsey (E : RamseyEconomy) (u : ℝ → ℝ → ℝ) (c n k g τk τn b r w R : ℕ → ℝ) : Prop :=
  rmIsCE E c n k g τk τn b r w R ∧
  ∃ W, HasSum (fun t => E.β ^ t * u (c t) (1 - n t)) W ∧
    ∀ c' n' k' τk' τn' b' r' w' R' : ℕ → ℝ, ∀ W' : ℝ,
      rmIsCE E c' n' k' g τk' τn' b' r' w' R' → k' 0 = k 0 → b' 0 = b 0 → τk' 0 = τk 0 →
      HasSum (fun t => E.β ^ t * u (c' t) (1 - n' t)) W' → W' ≤ W

/-- LS, §16.4, p. 669: Chamley's revenue identity. With `r = F_k`, `w = F_n`, constant returns
(16.2.4), `r̃ = (1 − τ^k)r` and `w̃ = (1 − τⁿ)w`,
`τ^k r k + τⁿ w n = (r − r̃)k + (w − w̃)n = F(k, n) − r̃k − w̃n`. -/
theorem rm_chamley_revenue {F Fk Fn r w τk τn k n : ℝ} (hr : r = Fk) (hw : w = Fn)
    (heul : F = Fk * k + Fn * n) :
    τk * r * k + τn * w * n = (r - (1 - τk) * r) * k + (w - (1 - τn) * w) * n ∧
      τk * r * k + τn * w * n = F - (1 - τk) * r * k - (1 - τn) * w * n := by
  subst hr hw heul
  constructor <;> ring

/-- LS, §16.4, p. 669: the household's budget constraint (16.2.6) is redundant: it follows from
the government budget (16.2.5), the resource constraint (16.2.3) and the firm's conditions with
constant returns, `F(k, n) = rk + wn`. -/
theorem rm_household_budget {δ c g k k1 n b b1 R r w τk τn F : ℝ}
    (hgov : g = τk * r * k + τn * w * n + b1 / R - b)
    (hres : c + g + k1 = F + (1 - δ) * k) (heul : F = r * k + w * n) :
    c + k1 + b1 / R = (1 - τn) * w * n + ((1 - τk) * r + 1 - δ) * k + b := by
  subst heul
  linarith

/-- The terms of Chamley's Lagrangian (16.4.1) that involve `k_{t+1}` (all others are constant
in `k_{t+1}`): `−βᵗθ_t k_{t+1}` from the date-`t` resource constraint, and
`β^{t+1}{Ψ_{t+1}[F(k_{t+1}, n_{t+1}) − r̃_{t+1}k_{t+1}] + θ_{t+1}[F(k_{t+1}, n_{t+1}) +
(1 − δ)k_{t+1}]}` from date `t + 1`. -/
noncomputable def rmChamleyK (β δ θ θ1 Ψ1 rt1 : ℝ) (G : ℝ → ℝ) (t : ℕ) (x : ℝ) : ℝ :=
  β ^ t * θ * (-x) + β ^ (t + 1) * (Ψ1 * (G x - rt1 * x) + θ1 * (G x + (1 - δ) * x))

/-- **(16.4.2)** (LS, p. 669): the derivative of the Lagrangian (16.4.1) with respect to
`k_{t+1}` is `βᵗ{−θ_t + β[Ψ_{t+1}(F_k(t+1) − r̃_{t+1}) + θ_{t+1}(F_k(t+1) + 1 − δ)]}`, so the
first-order condition is `θ_t = β{Ψ_{t+1}[F_k(t+1) − r̃_{t+1}] + θ_{t+1}[F_k(t+1) + 1 − δ]}`. -/
theorem eq_16_4_2 {β δ θ θ1 Ψ1 rt1 Fk1 k1 : ℝ} {G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (rmChamleyK β δ θ θ1 Ψ1 rt1 G t)
        (β ^ t * (-θ + β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ)))) k1 ∧
      (β ^ t * (-θ + β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ))) = 0 ↔
        θ = β * (Ψ1 * (Fk1 - rt1) + θ1 * (Fk1 + 1 - δ))) := by
  constructor
  · have h1 : HasDerivAt (fun x => β ^ t * θ * (-x)) (β ^ t * θ * (-1)) k1 :=
      ((hasDerivAt_id k1).neg).const_mul _
    have h2 : HasDerivAt (fun x => G x - rt1 * x) (Fk1 - rt1 * 1) k1 :=
      hG.sub ((hasDerivAt_id k1).const_mul rt1)
    have h3 : HasDerivAt (fun x => G x + (1 - δ) * x) (Fk1 + (1 - δ) * 1) k1 :=
      hG.add ((hasDerivAt_id k1).const_mul (1 - δ))
    have h4 := h1.add (((h2.const_mul Ψ1).add (h3.const_mul θ1)).const_mul (β ^ (t + 1)))
    convert h4 using 1
    · funext x
      simp only [rmChamleyK, Pi.add_apply]
    · ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hb
      linarith
    · intro h
      rw [h]
      ring

/-- **(16.4.3)** (LS, p. 670): in a steady state with `r = F_k`, (16.4.2) reads
`θ = β[Ψ(r − r̃) + θ(r + 1 − δ)]`. -/
theorem eq_16_4_3 {β δ θ Ψ r rt Fk : ℝ} (hr : r = Fk)
    (h : θ = β * (Ψ * (Fk - rt) + θ * (Fk + 1 - δ))) :
    θ = β * (Ψ * (r - rt) + θ * (r + 1 - δ)) := by
  subst hr
  exact h

/-- **(16.4.4)** (LS, p. 670): with constant consumption the household's Euler equation
(16.2.11b), `u_c = βu_c(r̃ + 1 − δ)` with `u_c ≠ 0`, gives `1 = β(r̃ + 1 − δ)`. -/
theorem eq_16_4_4 {β δ uc rt : ℝ} (huc : uc ≠ 0) (h : uc = β * uc * (rt + 1 - δ)) :
    1 = β * (rt + 1 - δ) := by
  have : uc * 1 = uc * (β * (rt + 1 - δ)) := by rw [mul_one]; nth_rewrite 1 [h]; ring
  exact mul_left_cancel₀ huc this

/-- **(16.4.5)** (LS, p. 670): substituting (16.4.4) into (16.4.3) gives `(θ + Ψ)(r − r̃) = 0`. -/
theorem eq_16_4_5 {β δ θ Ψ r rt : ℝ} (h3 : θ = β * (Ψ * (r - rt) + θ * (r + 1 - δ)))
    (h4 : 1 = β * (rt + 1 - δ)) : (θ + Ψ) * (r - rt) = 0 := by
  have hβ : β * ((θ + Ψ) * (r - rt)) = 0 := by linear_combination -h3 + θ * h4
  rcases mul_eq_zero.1 hβ with h | h
  · rw [h] at h4
    linarith
  · exact h

/-- **Proposition 1** (LS, p. 670), steady-state form: if `θ > 0`, `Ψ ≥ 0`, `r > 0` and the
steady-state conditions (16.4.3)–(16.4.4) hold with `r̃ = (1 − τ^k)r`, then `τ^k = 0`. -/
theorem proposition_1 {β δ θ Ψ r τk : ℝ} (hθ : 0 < θ) (hΨ : 0 ≤ Ψ) (hr : 0 < r)
    (h3 : θ = β * (Ψ * (r - (1 - τk) * r) + θ * (r + 1 - δ)))
    (h4 : 1 = β * ((1 - τk) * r + 1 - δ)) : τk = 0 := by
  have h5 := eq_16_4_5 h3 h4
  have hpos : θ + Ψ ≠ 0 := by linarith
  have := (mul_eq_zero.1 h5).resolve_left hpos
  have : τk * r = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hr.ne'

/-- **Proposition 1** (LS, p. 670): if government expenditures and the Ramsey allocation are
constant from date `T` on (a steady state: `θ_t`, `Ψ_t`, `r_t = F_k(t)`, `u_c(t)` and `τ_t^k`
constant), the first-order condition (16.4.2) and the household's Euler equation (16.2.11b) hold
with `θ > 0`, `Ψ ≥ 0`, `r > 0`, `u_c ≠ 0`, then the limiting capital tax is zero: `τ_t^k = 0`
for all `t > T`. -/
theorem proposition_1_seq {β δ : ℝ} {θ Ψ r τk uc : ℕ → ℝ} {T : ℕ}
    (hθc : ∀ t, T ≤ t → θ t = θ T) (hΨc : ∀ t, T ≤ t → Ψ t = Ψ T)
    (hrc : ∀ t, T ≤ t → r t = r T) (hτc : ∀ t, T ≤ t → τk t = τk T)
    (hucc : ∀ t, T ≤ t → uc t = uc T)
    (hθ : 0 < θ T) (hΨ : 0 ≤ Ψ T) (hr : 0 < r T) (huc : uc T ≠ 0)
    (h42 : ∀ t, θ t = β * (Ψ (t + 1) * (r (t + 1) - (1 - τk (t + 1)) * r (t + 1)) +
      θ (t + 1) * (r (t + 1) + 1 - δ)))
    (heuler : ∀ t, uc t = β * uc (t + 1) * ((1 - τk (t + 1)) * r (t + 1) + 1 - δ)) :
    ∀ t, T < t → τk t = 0 := by
  have hτ : τk T = 0 := by
    have h3 := h42 T
    have h4 := heuler T
    rw [hθc (T + 1) (by omega), hΨc (T + 1) (by omega), hrc (T + 1) (by omega),
      hτc (T + 1) (by omega)] at h3
    rw [hucc (T + 1) (by omega), hrc (T + 1) (by omega), hτc (T + 1) (by omega)] at h4
    have h4' : 1 = β * ((1 - τk T) * r T + 1 - δ) :=
      eq_16_4_4 (rt := (1 - τk T) * r T) huc h4
    exact proposition_1 hθ hΨ hr h3 h4'
  intro t ht
  rw [hτc t ht.le, hτ]

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The primal approach to the Ramsey problem (LS §16.5, pp. 671–675)

Ljungqvist and Sargent (LS), §16.5. The government chooses an allocation directly, subject to
feasibility and an implementability condition that guarantees prices and taxes supporting it as
a competitive equilibrium.

* Step 1: the household's first-order conditions give the Arrow–Debreu prices
  `q_t⁰ = βᵗu_c(t)/u_c(0)` and the after-tax wage `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)` (16.5.3), and the
  arbitrage condition (16.5.4) (`eq_16_5_3`, `eq_16_5_3a`, `eq_16_5_4`).
* Step 2: in every competitive equilibrium the implementability condition (16.5.5)–(16.5.6)
  holds, `∑ βᵗ[u_c(t)c_t − u_ℓ(t)n_t] = A` with `A = u_c(0){[(1 − τ_0^k)F_k(0) + 1 − δ]k_0 + b_0}`
  (`eq_16_5_5`).
* **The primal approach** on the infinite horizon (`pr_implementable_ce`, `pr_primal_approach`):
  an allocation is a competitive-equilibrium allocation for some policy with the given `τ_0^k`
  and `b_0` if and only if it is feasible, satisfies the implementability condition and the
  capital transversality condition `βᵗu_c(t)k_{t+1} → 0`. Prices and taxes are recovered as in
  Step 4, and the debt from the present value of the remaining primary surpluses. The capital
  transversality condition is needed in the converse, which the book's Step 3 leaves implicit.
  Hence the Ramsey problem is the primal problem (`pr_ramsey_iff_primal`); a concrete competitive
  equilibrium shows the definitions are not vacuous (`pr_ce_instance`).
* Step 3: the function `V` (16.5.7), the first-order conditions of the Lagrangian (16.5.8)
  (`pr_J_deriv_c`, `pr_J_deriv_n`, `pr_J_deriv_k`, `pr_J_deriv_c0`, `pr_J_deriv_n0`) and their
  consequences (16.5.9a–d) (`eq_16_5_9`); with `Φ = 0`, `V = u` and the conditions are the
  planner's (`pr_V_phi_zero`).
* §16.5.2: with a time-invariant limit, (16.5.11) and (16.5.12) hold and the limiting capital
  tax is zero (`eq_16_5_11`, `eq_16_5_12`, `pr_zero_capital_tax`).

The capital levy of §16.6 is in `LSOptimalTaxation.Levy`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- The summand of the implementability condition (16.5.5), `βᵗ[u_c(t)c_t − u_ℓ(t)n_t]`. -/
noncomputable def prImpl (E : RamseyEconomy) (c n : ℕ → ℝ) (t : ℕ) : ℝ :=
  E.β ^ t * (E.uc (c t) (1 - n t) * c t - E.ul (c t) (1 - n t) * n t)

/-- LS, (16.5.6), p. 673: `A = u_c(0){[(1 − τ_0^k)F_k(0) + 1 − δ]k_0 + b_0}`. -/
noncomputable def prA (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) : ℝ :=
  E.uc (c 0) (1 - n 0) * (((1 - τk0) * E.Fk (k 0) (n 0) + 1 - E.δ) * k 0 + b0)

/-- **(16.5.3)** (LS, p. 672): from the household's first-order conditions
`βᵗu_c(t) − λq_t⁰ = 0` and `−βᵗu_ℓ(t) + λq_t⁰(1 − τ_tⁿ)w_t = 0` with `q_0⁰ = 1`:
`q_t⁰ = βᵗu_c(t)/u_c(0)` and `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)`. -/
theorem eq_16_5_3 {β lam q q0 uc uc0 ul τn w : ℝ} (t : ℕ) (hβ : β ≠ 0) (hq0 : q0 = 1)
    (huc0 : uc0 ≠ 0) (huc : uc ≠ 0) (h0 : β ^ 0 * uc0 - lam * q0 = 0)
    (hc : β ^ t * uc - lam * q = 0) (hn : -(β ^ t * ul) + lam * q * (1 - τn) * w = 0) :
    q = β ^ t * uc / uc0 ∧ (1 - τn) * w = ul / uc := by
  subst hq0
  have hlam : lam = uc0 := by simp at h0; linarith
  rw [hlam] at hc hn
  have hq : q = β ^ t * uc / uc0 := by field_simp; linarith
  refine ⟨hq, ?_⟩
  have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ
  have hq' : uc0 * q = β ^ t * uc := by rw [hq]; field_simp
  have h2 : β ^ t * (uc * (1 - τn) * w - ul) = 0 := by
    linear_combination hn - (1 - τn) * w * hq'
  have := (mul_eq_zero.1 h2).resolve_left hb
  rw [eq_div_iff huc]
  linarith

/-- **(16.5.3a)** (LS, p. 672): with `u_c(t) = βu_c(t+1)R_t` (16.2.10), the price
`q_t⁰ = ∏_{i<t} R_i⁻¹` is `βᵗu_c(t)/u_c(0)`. -/
theorem eq_16_5_3a {β : ℝ} {uc R : ℕ → ℝ} (hβ : β ≠ 0) (huc : ∀ t, uc t ≠ 0)
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t) (t : ℕ) : hhQ R t = β ^ t * uc t / uc 0 := by
  induction t with
  | zero => simp [hhQ, huc 0]
  | succ t ih =>
    rw [hhQ_succ, ih]
    have hR : R t = uc t / (β * uc (t + 1)) := by
      field_simp [huc (t + 1)]
      linarith [hfoc t]
    rw [hR]
    field_simp [huc t, huc (t + 1), huc 0]
    ring

/-- **(16.5.4)** (LS, p. 672): `q_t⁰/q_{t+1}⁰ = (1 − τ_{t+1}^k)r_{t+1} + 1 − δ`. -/
theorem eq_16_5_4 {δ : ℝ} {R τk r : ℕ → ℝ} (t : ℕ) (hq : hhQ R t ≠ 0) (hR : R t ≠ 0)
    (hna : R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ) :
    hhQ R t / hhQ R (t + 1) = (1 - τk (t + 1)) * r (t + 1) + 1 - δ := by
  rw [hhQ_succ, ← hna]
  field_simp

/-- **(16.5.5)** (LS, p. 673), Step 2: in every competitive equilibrium with positive marginal
utility of consumption, the implementability condition holds:
`∑_{t=0}^∞ βᵗ[u_c(t)c_t − u_ℓ(t)n_t] = A(c_0, n_0, τ_0^k, b_0)`, as the limit of partial sums. -/
theorem eq_16_5_5 {E : RamseyEconomy} {c n k g τk τn b r w R : ℕ → ℝ} (hβ : E.β ≠ 0)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hce : rmIsCE E c n k g τk τn b r w R) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
      (𝓝 (prA E c n k (τk 0) (b 0))) := by
  obtain ⟨_, hfirm, hRpos, hfoc, hul, hna, hbud, htk, htb, _⟩ := hce
  have hR : ∀ t, R t ≠ 0 := fun t => (hRpos t).ne'
  have h := eq_16_2_14_partial hR hbud hna htk htb
  have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ (fun t => (huc t).ne') hfoc
  have huc0 := (huc 0).ne'
  have e : ∀ t, prImpl E c n t =
      E.uc (c 0) (1 - n 0) * (hhQ R t * (c t - (1 - τn t) * w t * n t)) := by
    intro t
    rw [hq t]
    unfold prImpl
    rw [hul t]
    field_simp
  simp_rw [e, ← Finset.mul_sum]
  have := h.const_mul (E.uc (c 0) (1 - n 0))
  unfold prA
  rwa [← (hfirm 0).1]

/-- The return `R_t = u_c(t)/(βu_c(t+1))` supporting an allocation (Step 4, from (16.5.3a)). -/
noncomputable def prR (E : RamseyEconomy) (c n : ℕ → ℝ) (t : ℕ) : ℝ :=
  E.uc (c t) (1 - n t) / (E.β * E.uc (c (t + 1)) (1 - n (t + 1)))

/-- The labour tax from (16.5.3b): `τ_tⁿ = 1 − u_ℓ(t)/(u_c(t)F_n(t))`. -/
noncomputable def prTauN (E : RamseyEconomy) (c n k : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - E.ul (c t) (1 - n t) / (E.uc (c t) (1 - n t) * E.Fn (k t) (n t))

/-- The capital tax from (16.5.4): `τ_0^k` given and
`τ_{t+1}^k = 1 − (R_t − 1 + δ)/F_k(t+1)`. -/
noncomputable def prTauK (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 : ℝ) : ℕ → ℝ
  | 0 => τk0
  | t + 1 => 1 - (prR E c n t - 1 + E.δ) / E.Fk (k (t + 1)) (n (t + 1))

/-- The household's wealth at `t` implied by the implementability condition:
`a_t = (A − ∑_{s<t} βˢ[u_c c − u_ℓ n](s))/(βᵗu_c(t))`, the value of the remaining present
value of consumption net of labour income. -/
noncomputable def prWealth (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) (t : ℕ) : ℝ :=
  (prA E c n k τk0 b0 - ∑ s ∈ Finset.range t, prImpl E c n s) /
    (E.β ^ t * E.uc (c t) (1 - n t))

/-- The government debt `b_t = a_t − [(1 − τ_t^k)F_k(t) + 1 − δ]k_t` supporting the allocation. -/
noncomputable def prDebt (E : RamseyEconomy) (c n k : ℕ → ℝ) (τk0 b0 : ℝ) (t : ℕ) : ℝ :=
  prWealth E c n k τk0 b0 t -
    ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t

/-- LS, §16.5.1, Step 4 (p. 674), on the infinite horizon: a feasible allocation satisfying the
implementability condition (16.5.5) and the capital transversality condition
`βᵗu_c(t)k_{t+1} → 0` is a competitive equilibrium, supported by the prices `r = F_k`, `w = F_n`,
`R_t = u_c(t)/(βu_c(t+1))`, the taxes (16.5.3b), (16.5.4) and the debt `prDebt`, with the given
`τ_0^k` and `b_0`. -/
theorem pr_implementable_ce {E : RamseyEconomy} {c n k g : ℕ → ℝ} {τk0 b0 : ℝ}
    (hβ : 0 < E.β) (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (heul : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t)
    (hfeas : rmFeasible E c n k g)
    (himpl : Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
      (𝓝 (prA E c n k τk0 b0)))
    (htvc : Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0)) :
    rmIsCE E c n k g (prTauK E c n k τk0) (prTauN E c n k) (prDebt E c n k τk0 b0)
      (fun t => E.Fk (k t) (n t)) (fun t => E.Fn (k t) (n t)) (prR E c n) := by
  set A := prA E c n k τk0 b0 with hA
  set S : ℕ → ℝ := fun T => ∑ t ∈ Finset.range T, prImpl E c n t with hS
  have hβ0 : E.β ≠ 0 := hβ.ne'
  have hucne : ∀ t, E.uc (c t) (1 - n t) ≠ 0 := fun t => (huc t).ne'
  have hRpos : ∀ t, 0 < prR E c n t := fun t => by
    unfold prR
    have := huc t
    have := huc (t + 1)
    positivity
  have hfoc : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * prR E c n t := by
    intro t
    unfold prR
    field_simp [hucne (t + 1)]
  have hna : ∀ t, prR E c n t =
      (1 - prTauK E c n k τk0 (t + 1)) * E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ := by
    intro t
    simp only [prTauK]
    field_simp [hFk (t + 1)]
    ring
  have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ0 hucne hfoc
  -- wealth identities
  have hW : ∀ t, prWealth E c n k τk0 b0 t =
      ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t +
        prDebt E c n k τk0 b0 t := by
    intro t; unfold prDebt; ring
  have hWsucc : ∀ t, prWealth E c n k τk0 b0 (t + 1) / prR E c n t =
      (A - S (t + 1)) / (E.β ^ t * E.uc (c t) (1 - n t)) := by
    intro t
    unfold prWealth prR
    rw [← hA]
    field_simp [hucne t, hucne (t + 1)]
    ring
  have hbud : ∀ t, c t + k (t + 1) + prDebt E c n k τk0 b0 (t + 1) / prR E c n t =
      (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t +
        ((1 - prTauK E c n k τk0 t) * E.Fk (k t) (n t) + 1 - E.δ) * k t +
          prDebt E c n k τk0 b0 t := by
    intro t
    have hd : prDebt E c n k τk0 b0 (t + 1) =
        prWealth E c n k τk0 b0 (t + 1) - prR E c n t * k (t + 1) := by
      unfold prDebt; rw [hna t]
    have e1 : k (t + 1) + prDebt E c n k τk0 b0 (t + 1) / prR E c n t =
        prWealth E c n k τk0 b0 (t + 1) / prR E c n t := by
      rw [hd]; field_simp [(hRpos t).ne']; ring
    have e2 : (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t =
        E.ul (c t) (1 - n t) / E.uc (c t) (1 - n t) * n t := by
      unfold prTauN; field_simp [hFn t, hucne t]; ring
    have e3 : S (t + 1) = S t + prImpl E c n t := by
      simp only [hS, Finset.sum_range_succ]
    have e4 : prWealth E c n k τk0 b0 t = (A - S t) / (E.β ^ t * E.uc (c t) (1 - n t)) := by
      unfold prWealth; rw [← hA]
    have key : c t + prWealth E c n k τk0 b0 (t + 1) / prR E c n t =
        (1 - prTauN E c n k t) * E.Fn (k t) (n t) * n t + prWealth E c n k τk0 b0 t := by
      rw [hWsucc t, e2, e4, e3]
      unfold prImpl
      have hbt : E.β ^ t ≠ 0 := pow_ne_zero _ hβ0
      field_simp [hucne t, hbt]
      ring
    linarith [hW t, e1, key]
  refine ⟨hfeas, fun t => ⟨rfl, rfl⟩, hRpos, hfoc, ?_, hna, hbud, ?_, ?_, ?_⟩
  · intro t
    unfold prTauN
    field_simp [hFn t, hucne t]
    ring
  · have e : ∀ T, hhQ (prR E c n) T * k (T + 1) =
        (E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) / E.uc (c 0) (1 - n 0) := by
      intro T; rw [hq T]; ring
    simp_rw [e]
    simpa using htvc.div_const (E.uc (c 0) (1 - n 0))
  · have e : ∀ T, hhQ (prR E c n) T * (prDebt E c n k τk0 b0 (T + 1) / prR E c n T) =
        (A - S (T + 1)) / E.uc (c 0) (1 - n 0) -
          (E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) / E.uc (c 0) (1 - n 0) := by
      intro T
      have hd : prDebt E c n k τk0 b0 (T + 1) =
          prWealth E c n k τk0 b0 (T + 1) - prR E c n T * k (T + 1) := by
        unfold prDebt; rw [hna T]
      have hRT := (hRpos T).ne'
      have : prDebt E c n k τk0 b0 (T + 1) / prR E c n T =
          prWealth E c n k τk0 b0 (T + 1) / prR E c n T - k (T + 1) := by
        rw [hd]; field_simp
      rw [this, mul_sub, hWsucc T, hq T]
      have hbt : E.β ^ T ≠ 0 := pow_ne_zero _ hβ0
      field_simp [hucne T, hucne 0, hbt]
    simp_rw [e]
    have h1 : Tendsto (fun T => A - S (T + 1)) atTop (𝓝 0) := by
      have := ((tendsto_add_atTop_iff_nat 1).2 himpl)
      simpa using (tendsto_const_nhds (x := A)).sub this
    simpa using (h1.div_const (E.uc (c 0) (1 - n 0))).sub
      (htvc.div_const (E.uc (c 0) (1 - n 0)))
  · intro t
    have hb := hbud t
    have hf := hfeas t
    have he := heul t
    unfold prTauN at hb ⊢
    linarith

/-- The supporting debt starts at the given `b_0`, and the capital tax at the given `τ_0^k`. -/
theorem pr_initial {E : RamseyEconomy} {c n k : ℕ → ℝ} {τk0 b0 : ℝ}
    (huc0 : E.uc (c 0) (1 - n 0) ≠ 0) :
    prDebt E c n k τk0 b0 0 = b0 ∧ prTauK E c n k τk0 0 = τk0 := by
  refine ⟨?_, rfl⟩
  unfold prDebt prWealth prA
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, prTauK]
  field_simp
  ring

/-- **The primal approach** (LS, §16.5, pp. 671–674), on the infinite horizon: given `τ_0^k` and
`b_0`, an allocation `(c, n, k)` is a competitive-equilibrium allocation for some policy with
these initial values if and only if it is feasible (16.2.3), satisfies the implementability
condition (16.5.5) and the capital transversality condition `βᵗu_c(t)k_{t+1} → 0`. -/
theorem pr_primal_approach {E : RamseyEconomy} {c n k g : ℕ → ℝ} {τk0 b0 : ℝ}
    (hβ : 0 < E.β) (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (heul : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t) :
    (∃ τk τn b r w R : ℕ → ℝ, rmIsCE E c n k g τk τn b r w R ∧ τk 0 = τk0 ∧ b 0 = b0) ↔
      rmFeasible E c n k g ∧
      Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop
        (𝓝 (prA E c n k τk0 b0)) ∧
      Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨τk, τn, b, r, w, R, hce, hτ, hb⟩
    have himpl := eq_16_5_5 hβ.ne' huc hce
    rw [hτ, hb] at himpl
    refine ⟨hce.1, himpl, ?_⟩
    obtain ⟨_, _, _, hfoc, _, _, _, htk, _⟩ := hce
    have hq := eq_16_5_3a (uc := fun t => E.uc (c t) (1 - n t)) hβ.ne'
      (fun t => (huc t).ne') hfoc
    have e : ∀ T, E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1) =
        E.uc (c 0) (1 - n 0) * (hhQ R T * k (T + 1)) := by
      intro T; rw [hq T]; field_simp [(huc 0).ne']
    simp_rw [e]
    simpa using htk.const_mul (E.uc (c 0) (1 - n 0))
  · rintro ⟨hfeas, himpl, htvc⟩
    have hi := pr_initial (k := k) (τk0 := τk0) (b0 := b0) (huc 0).ne'
    exact ⟨_, _, _, _, _, _, pr_implementable_ce hβ huc hFk hFn heul hfeas himpl htvc,
      hi.2, hi.1⟩

/-- LS, §16.5.1, Step 3 (p. 673): the primal problem: maximize `∑ βᵗu(c_t, 1 − n_t)` over
feasible allocations with the given `k_0` satisfying the implementability condition (16.5.5)
(with the given `τ_0^k`, `b_0`) and the capital transversality condition. -/
def prIsPrimalOpt (E : RamseyEconomy) (u : ℝ → ℝ → ℝ) (c n k g : ℕ → ℝ) (τk0 b0 : ℝ) : Prop :=
  rmFeasible E c n k g ∧
  Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop (𝓝 (prA E c n k τk0 b0)) ∧
  Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0) ∧
  ∃ W, HasSum (fun t => E.β ^ t * u (c t) (1 - n t)) W ∧
    ∀ c' n' k' : ℕ → ℝ, ∀ W' : ℝ, k' 0 = k 0 → rmFeasible E c' n' k' g →
      Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c' n' t) atTop
        (𝓝 (prA E c' n' k' τk0 b0)) →
      Tendsto (fun T => E.β ^ T * E.uc (c' T) (1 - n' T) * k' (T + 1)) atTop (𝓝 0) →
      HasSum (fun t => E.β ^ t * u (c' t) (1 - n' t)) W' → W' ≤ W

/-- LS, §16.5, p. 673: the Ramsey problem is the primal problem. When marginal utility of
consumption is positive, the marginal products are nonzero and `F` has constant returns
everywhere, an allocation is the allocation of a Ramsey plan with initial values `τ_0^k`, `b_0`
if and only if it solves the primal problem of Step 3. -/
theorem pr_ramsey_iff_primal {E : RamseyEconomy} {u : ℝ → ℝ → ℝ} {c n k g : ℕ → ℝ}
    {τk0 b0 : ℝ} (hβ : 0 < E.β) (huc : ∀ x l, 0 < E.uc x l) (hFk : ∀ x m, E.Fk x m ≠ 0)
    (hFn : ∀ x m, E.Fn x m ≠ 0) (heul : ∀ x m, E.F x m = E.Fk x m * x + E.Fn x m * m) :
    (∃ τk τn b r w R : ℕ → ℝ, rmIsRamsey E u c n k g τk τn b r w R ∧ τk 0 = τk0 ∧ b 0 = b0) ↔
      prIsPrimalOpt E u c n k g τk0 b0 := by
  constructor
  · rintro ⟨τk, τn, b, r, w, R, ⟨hce, W, hW, hopt⟩, hτ, hb⟩
    obtain ⟨hfeas, himpl, htvc⟩ := (pr_primal_approach (g := g) (τk0 := τk0) (b0 := b0) hβ
      (fun t => huc _ _) (fun t => hFk _ _) (fun t => hFn _ _) (fun t => heul _ _)).1
      ⟨τk, τn, b, r, w, R, hce, hτ, hb⟩
    refine ⟨hfeas, himpl, htvc, W, hW, ?_⟩
    intro c' n' k' W' hk0 hfeas' himpl' htvc' hW'
    have hce' := pr_implementable_ce hβ (fun t => huc _ _) (fun t => hFk _ _)
      (fun t => hFn _ _) (fun t => heul _ _) hfeas' himpl' htvc'
    have hi := pr_initial (c := c') (n := n') (k := k') (τk0 := τk0) (b0 := b0) (huc _ _).ne'
    exact hopt _ _ _ _ _ _ _ _ _ W' hce' hk0 (by rw [hi.1, hb]) (by rw [hi.2, hτ]) hW'
  · rintro ⟨hfeas, himpl, htvc, W, hW, hopt⟩
    have hi := pr_initial (c := c) (n := n) (k := k) (τk0 := τk0) (b0 := b0) (huc _ _).ne'
    refine ⟨_, _, _, _, _, _, ⟨pr_implementable_ce hβ (fun t => huc _ _) (fun t => hFk _ _)
      (fun t => hFn _ _) (fun t => heul _ _) hfeas himpl htvc, W, hW, ?_⟩, hi.2, hi.1⟩
    intro c' n' k' τk' τn' b' r' w' R' W' hce' hk0 hb0 hτ0 hW'
    have himpl' := eq_16_5_5 hβ.ne' (fun t => huc _ _) hce'
    rw [hτ0, hb0, hi.1, hi.2] at himpl'
    obtain ⟨hfeas', himpl'', htvc'⟩ := (pr_primal_approach (g := g) (τk0 := τk0) (b0 := b0) hβ
      (fun t => huc _ _) (fun t => hFk _ _) (fun t => hFn _ _) (fun t => heul _ _)).1
      ⟨τk', τn', b', r', w', R', hce', by rw [hτ0, hi.2], by rw [hb0, hi.1]⟩
    exact hopt c' n' k' W' hk0 hfeas' himpl'' htvc' hW'

/-- A concrete economy: `β = 1/2`, `δ = 1/2`, the linear technology `F(k, n) = (3/2)k + 2n` and
`u = log c + log ℓ` (`u_c = 1/c`, `u_ℓ = 1/ℓ`). -/
noncomputable def prExample : RamseyEconomy where
  β := 1 / 2
  δ := 1 / 2
  F := fun x m => 3 / 2 * x + 2 * m
  Fk := fun _ _ => 3 / 2
  Fn := fun _ _ => 2
  uc := fun x _ => 1 / x
  ul := fun _ l => 1 / l

/-- LS, Definition (p. 668), not vacuous: in `prExample` the stationary allocation `c = 1`,
`n = 1/2`, `k = 1` with `g = 1`, `τ_0^k = 0` and `b_0 = −2` (the government owns claims whose
interest finances its purchases) is a competitive equilibrium. -/
theorem pr_ce_instance :
    ∃ τk τn b r w R : ℕ → ℝ, rmIsCE prExample (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1)
      (fun _ => 1) τk τn b r w R ∧ τk 0 = 0 ∧ b 0 = -2 := by
  refine (pr_primal_approach (E := prExample) (by norm_num [prExample])
    (fun t => by norm_num [prExample]) (fun t => by norm_num [prExample])
    (fun t => by norm_num [prExample]) (fun t => by norm_num [prExample])).2 ⟨?_, ?_, ?_⟩
  · intro t
    norm_num [prExample]
  · have e : ∀ t, prImpl prExample (fun _ => 1) (fun _ => 1 / 2) t = 0 := by
      intro t; norm_num [prImpl, prExample]
    simp_rw [e]
    norm_num [prA, prExample]
  · have e : ∀ T, prExample.β ^ T * prExample.uc 1 (1 - 1 / 2) * 1 = (1 / 2 : ℝ) ^ T := by
      intro T; norm_num [prExample]
    simp_rw [e]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- LS, (16.5.7), p. 673: `V(c, n, Φ) = u(c, 1 − n) + Φ[u_c c − u_ℓ n]`. -/
noncomputable def prV (u uc ul : ℝ → ℝ → ℝ) (Φ x m : ℝ) : ℝ :=
  u x (1 - m) + Φ * (uc x (1 - m) * x - ul x (1 - m) * m)

/-- LS, p. 675: with `Φ = 0`, `V = u`, so the Ramsey first-order conditions are the planner's. -/
theorem pr_V_phi_zero (u uc ul : ℝ → ℝ → ℝ) (x m : ℝ) : prV u uc ul 0 x m = u x (1 - m) := by
  simp [prV]

/-- LS, p. 673: the first-order condition of (16.5.8) for `c_t`, `t ≥ 1`: the terms
`βᵗ[V(c_t, n_t, Φ) − θ_t c_t]` have derivative `βᵗ[V_c(t) − θ_t]`, zero iff `V_c(t) = θ_t`. -/
theorem pr_J_deriv_c {β θ Vc x : ℝ} {V : ℝ → ℝ} (hβ : 0 < β) (t : ℕ) (hV : HasDerivAt V Vc x) :
    HasDerivAt (fun y => β ^ t * (V y - θ * y)) (β ^ t * (Vc - θ)) x ∧
      (β ^ t * (Vc - θ) = 0 ↔ Vc = θ) := by
  refine ⟨?_, ?_⟩
  · simpa using (hV.sub ((hasDerivAt_id x).const_mul θ)).const_mul (β ^ t)
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    rw [mul_eq_zero, sub_eq_zero]
    tauto

/-- LS, p. 673: the first-order condition of (16.5.8) for `n_t`, `t ≥ 1`: the terms
`βᵗ[V(c_t, n_t, Φ) + θ_t F(k_t, n_t)]` have derivative `βᵗ[V_n(t) + θ_t F_n(t)]`, zero iff
`V_n(t) = −θ_t F_n(t)`. -/
theorem pr_J_deriv_n {β θ Vn Fn x : ℝ} {V G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hV : HasDerivAt V Vn x) (hG : HasDerivAt G Fn x) :
    HasDerivAt (fun y => β ^ t * (V y + θ * G y)) (β ^ t * (Vn + θ * Fn)) x ∧
      (β ^ t * (Vn + θ * Fn) = 0 ↔ Vn = -θ * Fn) := by
  refine ⟨(hV.add (hG.const_mul θ)).const_mul (β ^ t), ?_⟩
  have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
  constructor
  · intro h
    have := (mul_eq_zero.1 h).resolve_left hb
    linarith
  · intro h
    rw [h]
    ring

/-- LS, p. 673: the first-order condition of (16.5.8) for `k_{t+1}`, `t ≥ 0`,
`θ_t = βθ_{t+1}[F_k(t+1) + 1 − δ]`: Chamley's condition (16.4.2) with `Ψ = 0`. -/
theorem pr_J_deriv_k {β δ θ θ1 Fk1 k1 : ℝ} {G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (rmChamleyK β δ θ θ1 0 0 G t) (β ^ t * (-θ + β * (θ1 * (Fk1 + 1 - δ)))) k1 ∧
      (β ^ t * (-θ + β * (θ1 * (Fk1 + 1 - δ))) = 0 ↔ θ = β * θ1 * (Fk1 + 1 - δ)) := by
  have h := eq_16_4_2 (Ψ1 := 0) (rt1 := 0) (θ := θ) (θ1 := θ1) (δ := δ) hβ t hG
  simp only [zero_mul, zero_add] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, mul_assoc]

/-- LS, p. 673: the first-order condition of (16.5.8) for `c_0`: the terms
`V(c_0, n_0, Φ) − θ_0 c_0 − ΦA(c_0)` give `V_c(0) = θ_0 + ΦA_c`. -/
theorem pr_J_deriv_c0 {θ Φ Vc Ac x : ℝ} {V A : ℝ → ℝ} (hV : HasDerivAt V Vc x)
    (hA : HasDerivAt A Ac x) :
    HasDerivAt (fun y => V y - θ * y - Φ * A y) (Vc - θ - Φ * Ac) x ∧
      (Vc - θ - Φ * Ac = 0 ↔ Vc = θ + Φ * Ac) := by
  refine ⟨?_, by constructor <;> intro h <;> linarith⟩
  have h := (hV.sub ((hasDerivAt_id' x).const_mul θ)).sub (hA.const_mul Φ)
  rw [mul_one] at h
  exact h

/-- LS, p. 673: the first-order condition of (16.5.8) for `n_0`: the terms
`V(c_0, n_0, Φ) + θ_0F(k_0, n_0) − ΦA(n_0)` give `V_n(0) = −θ_0F_n(0) + ΦA_n`. -/
theorem pr_J_deriv_n0 {θ Φ Vn Fn An x : ℝ} {V G A : ℝ → ℝ} (hV : HasDerivAt V Vn x)
    (hG : HasDerivAt G Fn x) (hA : HasDerivAt A An x) :
    HasDerivAt (fun y => V y + θ * G y - Φ * A y) (Vn + θ * Fn - Φ * An) x ∧
      (Vn + θ * Fn - Φ * An = 0 ↔ Vn = -θ * Fn + Φ * An) :=
  ⟨(hV.add (hG.const_mul θ)).sub (hA.const_mul Φ), by constructor <;> intro h <;> linarith⟩

/-- **(16.5.9a–d)** (LS, p. 674): the first-order conditions of the Lagrangian (16.5.8) imply
`V_c(t) = βV_c(t+1)[F_k(t+1) + 1 − δ]` and `V_n(t) = −V_c(t)F_n(t)` for `t ≥ 1`,
`V_c(0) − ΦA_c = βV_c(1)[F_k(1) + 1 − δ]` and `V_n(0) = [ΦA_c − V_c(0)]F_n(0) + ΦA_n`. -/
theorem eq_16_5_9 {β δ Φ Ac An : ℝ} {Vc Vn θ Fk Fn : ℕ → ℝ}
    (hc : ∀ t, 1 ≤ t → Vc t = θ t) (hn : ∀ t, 1 ≤ t → Vn t = -θ t * Fn t)
    (hk : ∀ t, θ t = β * θ (t + 1) * (Fk (t + 1) + 1 - δ)) (hc0 : Vc 0 = θ 0 + Φ * Ac)
    (hn0 : Vn 0 = -θ 0 * Fn 0 + Φ * An) :
    (∀ t, 1 ≤ t → Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ)) ∧
      (∀ t, 1 ≤ t → Vn t = -Vc t * Fn t) ∧
      Vc 0 - Φ * Ac = β * Vc 1 * (Fk 1 + 1 - δ) ∧
      Vn 0 = (Φ * Ac - Vc 0) * Fn 0 + Φ * An := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [hc t ht, hc (t + 1) (by omega)]
    exact hk t
  · rw [hn t ht, hc t ht]
  · rw [hc 1 le_rfl, ← hk 0]
    linarith
  · have : θ 0 = Vc 0 - Φ * Ac := by linarith
    rw [hn0, this]
    ring

/-- **(16.5.11)** (LS, p. 675): if `V_c(t)` converges to a nonzero constant and the allocation
is time invariant, the stationary version of (16.5.9a) gives `1 = β(F_k + 1 − δ)`. -/
theorem eq_16_5_11 {β δ Vc Fk : ℝ} (hV : Vc ≠ 0) (h : Vc = β * Vc * (Fk + 1 - δ)) :
    1 = β * (Fk + 1 - δ) :=
  eq_16_4_4 hV h

/-- **(16.5.12)** (LS, p. 675): with constant consumption `q_t⁰/q_{t+1}⁰ = β⁻¹`, and the
no-arbitrage condition (16.5.4) becomes `1 = β[(1 − τ^k)F_k + 1 − δ]`. -/
theorem eq_16_5_12 {β δ uc R τk Fk : ℝ} (huc : uc ≠ 0) (hfoc : uc = β * uc * R)
    (hna : R = (1 - τk) * Fk + 1 - δ) : 1 = β * ((1 - τk) * Fk + 1 - δ) := by
  rw [← hna]
  have : uc * 1 = uc * (β * R) := by rw [mul_one]; nth_rewrite 1 [hfoc]; ring
  exact mul_left_cancel₀ huc this

/-- LS, §16.5.2, p. 675: if from date `T` on the allocation is time invariant (`u_c(t)`, `V_c(t)`
and `F_k(t)` constant, `V_c ≠ 0`, `u_c ≠ 0`, `F_k ≠ 0`), (16.5.9a), (16.2.10) and (16.5.4)
give a zero capital tax: `τ_{t+1}^k = 0` for all `t ≥ T`. -/
theorem pr_zero_capital_tax {β δ : ℝ} {uc Vc Fk R τk : ℕ → ℝ} {T : ℕ}
    (hucc : ∀ t, T ≤ t → uc t = uc T) (hVc : ∀ t, T ≤ t → Vc t = Vc T)
    (hFkc : ∀ t, T ≤ t → Fk t = Fk T) (huc : uc T ≠ 0) (hV : Vc T ≠ 0) (hF : Fk T ≠ 0)
    (h9a : ∀ t, Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ))
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * Fk (t + 1) + 1 - δ) :
    ∀ t, T ≤ t → τk (t + 1) = 0 := by
  intro t ht
  have e1 : 1 = β * (Fk T + 1 - δ) := by
    have := h9a t
    rw [hVc t ht, hVc (t + 1) (by omega), hFkc (t + 1) (by omega)] at this
    exact eq_16_5_11 hV this
  have e2 : 1 = β * ((1 - τk (t + 1)) * Fk T + 1 - δ) := by
    have h1 := hfoc t
    rw [hucc t ht, hucc (t + 1) (by omega)] at h1
    have h2 := hna t
    rw [hFkc (t + 1) (by omega)] at h2
    exact eq_16_5_12 huc h1 h2
  have hβ : β ≠ 0 := by
    intro h; rw [h] at e1; simp at e1
  have : β * (τk (t + 1) * Fk T) = 0 := by linear_combination e2 - e1
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hβ)).resolve_right hF

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Taxation of initial capital (LS §16.6, pp. 675–676)

Ljungqvist and Sargent (LS), §16.6.

* (16.6.1): the Lagrangian (16.5.8) depends on `τ_0^k` only through `−ΦA`, and
  `∂J/∂τ_0^k = Φu_c(0)F_k(0)k_0`, strictly positive when `Φ > 0` (`eq_16_6_1`).
* The capital levy attains the first best: if an allocation satisfies the planner's conditions
  `u_ℓ = u_cF_n` and `u_c(t) = βu_c(t+1)[F_k(t+1) + 1 − δ]`, the taxes recovered in Step 4 are
  `τ_tⁿ = 0` for all `t` and `τ_t^k = 0` for `t ≥ 1` (`lv_first_best_taxes`); and a suitable
  capital levy `τ_0^k` makes the allocation implementable, so it is a competitive equilibrium
  with no distorting taxes after date 0 (`lv_capital_levy`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- **(16.6.1)** (LS, p. 675): the term `−ΦA(c_0, n_0, τ_0^k, b_0)` of (16.5.8) has derivative
`Φu_c(0)F_k(0)k_0` in `τ_0^k`, which is strictly positive when `Φ`, `u_c(0)`, `F_k(0)` and `k_0`
are. -/
theorem eq_16_6_1 {Φ uc0 Fk0 k0 b0 δ : ℝ} (τ : ℝ) :
    HasDerivAt (fun x => -Φ * (uc0 * (((1 - x) * Fk0 + 1 - δ) * k0 + b0))) (Φ * uc0 * Fk0 * k0)
      τ ∧ (0 < Φ → 0 < uc0 → 0 < Fk0 → 0 < k0 → 0 < Φ * uc0 * Fk0 * k0) := by
  refine ⟨?_, fun h1 h2 h3 h4 => by positivity⟩
  have h : HasDerivAt (fun x : ℝ => (1 - x) * Fk0) ((0 - 1) * Fk0) τ :=
    ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const Fk0
  have h' := ((((h.add_const (1 - δ)).mul_const k0).add_const b0).const_mul uc0).const_mul (-Φ)
  convert h' using 1
  · funext x
    ring
  · ring

/-- LS, p. 676: if the allocation satisfies the planner's conditions `u_ℓ(t) = u_c(t)F_n(t)` and
`u_c(t) = βu_c(t+1)[F_k(t+1) + 1 − δ]`, the taxes of Step 4 vanish: `τ_tⁿ = 0` for all `t` and
`τ_{t+1}^k = 0` for all `t`. -/
theorem lv_first_best_taxes {E : RamseyEconomy} {c n k : ℕ → ℝ} {τk0 : ℝ} (hβ : 0 < E.β)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (hmrs : ∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * E.Fn (k t) (n t))
    (heul : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * (E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ)) :
    (∀ t, prTauN E c n k t = 0) ∧ (∀ t, prTauK E c n k τk0 (t + 1) = 0) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · unfold prTauN
    rw [hmrs t]
    field_simp [(huc t).ne', hFn t]
    ring
  · simp only [prTauK, prR]
    have h1 := (huc (t + 1)).ne'
    have hb := hβ.ne'
    rw [heul t]
    field_simp [h1, hb, hFk (t + 1)]
    ring

/-- LS, §16.6, p. 676: the capital levy. If a feasible allocation satisfies the planner's
conditions and the capital transversality condition, the implementability sum converges to some
`X`, and `u_c(0)F_k(0)k_0 ≠ 0`, then for a suitable initial capital tax `τ_0^k` the allocation is
a competitive equilibrium with the given `b_0` and with `τ_tⁿ = 0` for all `t` and `τ_t^k = 0`
for all `t ≥ 1`: all revenue is raised by the levy on `k_0`. -/
theorem lv_capital_levy {E : RamseyEconomy} {c n k g : ℕ → ℝ} {b0 X : ℝ} (hβ : 0 < E.β)
    (huc : ∀ t, 0 < E.uc (c t) (1 - n t)) (hFk : ∀ t, E.Fk (k t) (n t) ≠ 0)
    (hFn : ∀ t, E.Fn (k t) (n t) ≠ 0)
    (hcrs : ∀ t, E.F (k t) (n t) = E.Fk (k t) (n t) * k t + E.Fn (k t) (n t) * n t)
    (hk0 : k 0 ≠ 0) (hfeas : rmFeasible E c n k g)
    (hmrs : ∀ t, E.ul (c t) (1 - n t) = E.uc (c t) (1 - n t) * E.Fn (k t) (n t))
    (heul : ∀ t, E.uc (c t) (1 - n t) =
      E.β * E.uc (c (t + 1)) (1 - n (t + 1)) * (E.Fk (k (t + 1)) (n (t + 1)) + 1 - E.δ))
    (hX : Tendsto (fun T => ∑ t ∈ Finset.range T, prImpl E c n t) atTop (𝓝 X))
    (htvc : Tendsto (fun T => E.β ^ T * E.uc (c T) (1 - n T) * k (T + 1)) atTop (𝓝 0)) :
    ∃ τk0 : ℝ, ∃ τk τn b r w R : ℕ → ℝ, rmIsCE E c n k g τk τn b r w R ∧ τk 0 = τk0 ∧
      b 0 = b0 ∧ (∀ t, τn t = 0) ∧ (∀ t, τk (t + 1) = 0) := by
  set u0 := E.uc (c 0) (1 - n 0)
  set F0 := E.Fk (k 0) (n 0)
  have hu0 : u0 ≠ 0 := (huc 0).ne'
  have hF0 : F0 ≠ 0 := hFk 0
  set τ := 1 - (X / u0 - (1 - E.δ) * k 0 - b0) / (F0 * k 0) with hτ
  have hA : prA E c n k τ b0 = X := by
    unfold prA
    rw [hτ]
    field_simp
    ring
  rw [← hA] at hX
  have hi := pr_initial (c := c) (n := n) (k := k) (τk0 := τ) (b0 := b0) hu0
  have ht := lv_first_best_taxes (τk0 := τ) hβ huc hFk hFn hmrs heul
  exact ⟨τ, _, _, _, _, _, _, pr_implementable_ce hβ huc hFk hFn hcrs hfeas hX htvc, hi.2, hi.1,
    ht.1, ht.2⟩

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonzero capital tax due to incomplete taxation (LS §16.7, pp. 676–677)

Ljungqvist and Sargent (LS), §16.7, following Correia (1996): a third factor `z_t = Z` in fixed
supply, paid its marginal product `p_t^z = F_z(t)`, cannot be taxed.

* The implementability condition (16.7.1),
  `∑ βᵗ{u_c(t)[c_t − F_z(t)Z] − u_ℓ(t)n_t} = A`, from the present-value budget with the extra
  income `∑ q_t⁰p_t^zZ` (`eq_16_7_1`).
* `V` of (16.7.2) now depends on `k` through `F_z`, with `V_k = −Φu_cZF_{zk}` (`eq_16_7_2`).
* The first-order condition (16.7.3) for `k_{t+1}` (`eq_16_7_3`), its steady state (16.7.4)
  (`eq_16_7_4`) and the limiting capital tax
  `τ^k = −V_k/(θF_k) = Φu_cZF_{zk}/(θF_k)` (`cr_capital_tax`), whose sign is that of `F_{zk}`
  (`cr_capital_tax_sign`): positive when `k` and `Z` are complements, zero only if `F_{zk} = 0`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- **(16.7.1)** (LS, p. 676): with the untaxed factor income `p_t^zZ = F_z(t)Z` added to the
household's budget, the first-order conditions `q_t⁰ = βᵗu_c(t)/u_c(0)` (via `u_c(t) =
βu_c(t+1)R_t`) and `(1 − τ_tⁿ)w_t = u_ℓ(t)/u_c(t)`, no-arbitrage and the transversality
conditions give the implementability condition
`∑ βᵗ{u_c(t)[c_t − F_z(t)Z] − u_ℓ(t)n_t} = A` (as the limit of partial sums). -/
theorem eq_16_7_1 {β δ Z : ℝ} {c n k b R τn w τk r uc ul Fz : ℕ → ℝ} (hβ : β ≠ 0)
    (huc : ∀ t, uc t ≠ 0) (hR : ∀ t, R t ≠ 0) (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hul : ∀ t, ul t = uc t * (1 - τn t) * w t)
    (hbud : ∀ t, c t + k (t + 1) + b (t + 1) / R t =
      ((1 - τn t) * w t * n t + Fz t * Z) + ((1 - τk t) * r t + 1 - δ) * k t + b t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * r (t + 1) + 1 - δ)
    (htk : Tendsto (fun T => hhQ R T * k (T + 1)) atTop (𝓝 0))
    (htb : Tendsto (fun T => hhQ R T * (b (T + 1) / R T)) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T,
        β ^ t * (uc t * (c t - Fz t * Z) - ul t * n t)) atTop
      (𝓝 (uc 0 * (((1 - τk 0) * r 0 + 1 - δ) * k 0 + b 0))) := by
  have h := hh_pv_partial hR hbud hna htk htb
  have hq := eq_16_5_3a hβ huc hfoc
  have e : ∀ t, β ^ t * (uc t * (c t - Fz t * Z) - ul t * n t) =
      uc 0 * (hhQ R t * (c t - ((1 - τn t) * w t * n t + Fz t * Z))) := by
    intro t
    rw [hq t, hul t]
    field_simp [huc 0]
    ring
  simp_rw [e, ← Finset.mul_sum]
  exact h.const_mul (uc 0)

/-- LS, (16.7.2), p. 676: `V(c, n, k, Φ) = u(c, 1 − n) + Φ{u_c[c − F_z(k, n)Z] − u_ℓ n}`. -/
noncomputable def crV (u uc ul : ℝ → ℝ → ℝ) (Fz : ℝ → ℝ → ℝ) (Φ Z x m kk : ℝ) : ℝ :=
  u x (1 - m) + Φ * (uc x (1 - m) * (x - Fz kk m * Z) - ul x (1 - m) * m)

/-- **(16.7.2)** (LS, p. 677): `k` enters `V` through the marginal product of `Z`, with
`V_k = −Φu_cZF_{zk}`. -/
theorem eq_16_7_2 {u uc ul Fz : ℝ → ℝ → ℝ} {Φ Z x m kk Fzk : ℝ}
    (hF : HasDerivAt (fun y => Fz y m) Fzk kk) :
    HasDerivAt (fun y => crV u uc ul Fz Φ Z x m y) (-(Φ * uc x (1 - m) * Z * Fzk)) kk := by
  have h := ((((hF.mul_const Z).const_sub x).const_mul (uc x (1 - m))).sub_const
    (ul x (1 - m) * m)).const_mul Φ |>.const_add (u x (1 - m))
  exact h.congr_deriv (by ring)

/-- **(16.7.3)** (LS, p. 677): the terms of the Lagrangian involving `k_{t+1}`,
`−βᵗθ_t k_{t+1} + β^{t+1}{V(c_{t+1}, n_{t+1}, k_{t+1}, Φ) + θ_{t+1}[F(k_{t+1}, n_{t+1}) +
(1 − δ)k_{t+1}]}`, have a zero derivative iff `θ_t = βV_k(t+1) + βθ_{t+1}[F_k(t+1) + 1 − δ]`. -/
theorem eq_16_7_3 {β δ θ θ1 Vk1 Fk1 k1 : ℝ} {W G : ℝ → ℝ} (hβ : 0 < β) (t : ℕ)
    (hW : HasDerivAt W Vk1 k1) (hG : HasDerivAt G Fk1 k1) :
    HasDerivAt (fun x => β ^ t * θ * (-x) + β ^ (t + 1) * (W x + θ1 * (G x + (1 - δ) * x)))
        (β ^ t * (-θ + β * Vk1 + β * θ1 * (Fk1 + 1 - δ))) k1 ∧
      (β ^ t * (-θ + β * Vk1 + β * θ1 * (Fk1 + 1 - δ)) = 0 ↔
        θ = β * Vk1 + β * θ1 * (Fk1 + 1 - δ)) := by
  constructor
  · have h1 : HasDerivAt (fun x => β ^ t * θ * (-x)) (β ^ t * θ * (-1)) k1 :=
      ((hasDerivAt_id' k1).neg).const_mul _
    have h3 : HasDerivAt (fun x => G x + (1 - δ) * x) (Fk1 + (1 - δ) * 1) k1 :=
      hG.add ((hasDerivAt_id' k1).const_mul (1 - δ))
    have h4 := h1.add ((hW.add (h3.const_mul θ1)).const_mul (β ^ (t + 1)))
    convert h4 using 1
    ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    constructor
    · intro h
      have := (mul_eq_zero.1 h).resolve_left hb
      linarith
    · intro h
      rw [h]
      ring

/-- **(16.7.4)** (LS, p. 677): in a steady state (16.7.3) reads
`1 = β(F_k + 1 − δ) + βV_k/θ`. -/
theorem eq_16_7_4 {β δ θ Vk Fk : ℝ} (hθ : θ ≠ 0) (h : θ = β * Vk + β * θ * (Fk + 1 - δ)) :
    1 = β * (Fk + 1 - δ) + β * (Vk / θ) := by
  field_simp
  linarith

/-- LS, p. 677: (16.7.4) and the no-arbitrage condition (16.5.12) give the limiting capital tax
`τ^k = −V_k/(θF_k)`, and with `V_k = −Φu_cZF_{zk}` (16.7.2), `τ^k = Φu_cZF_{zk}/(θF_k)`. -/
theorem cr_capital_tax {β δ θ Vk Fk τk Φ uc Z Fzk : ℝ} (hβ : β ≠ 0) (hθ : θ ≠ 0)
    (hF : Fk ≠ 0) (h74 : 1 = β * (Fk + 1 - δ) + β * (Vk / θ))
    (h512 : 1 = β * ((1 - τk) * Fk + 1 - δ)) :
    τk = -Vk / (θ * Fk) ∧ (Vk = -(Φ * uc * Z * Fzk) → τk = Φ * uc * Z * Fzk / (θ * Fk)) := by
  have hτ : τk = -Vk / (θ * Fk) := by
    have : β * (τk * Fk + Vk / θ) = 0 := by linear_combination h512 - h74
    have h2 := (mul_eq_zero.1 this).resolve_left hβ
    field_simp at h2 ⊢
    linarith
  refine ⟨hτ, fun hV => ?_⟩
  rw [hτ, hV]
  ring

/-- LS, p. 677: with `Φ > 0` (distorting taxes), `u_c > 0`, `Z > 0`, `θ > 0` and `F_k > 0`, the
limiting capital tax `Φu_cZF_{zk}/(θF_k)` has the sign of `F_{zk}`: positive iff `k` and `Z` are
complements, zero iff `F_{zk} = 0`, negative iff they are substitutes. -/
theorem cr_capital_tax_sign {θ Fk Φ uc Z Fzk : ℝ} (hΦ : 0 < Φ) (huc : 0 < uc) (hZ : 0 < Z)
    (hθ : 0 < θ) (hF : 0 < Fk) :
    (0 < Φ * uc * Z * Fzk / (θ * Fk) ↔ 0 < Fzk) ∧
      (Φ * uc * Z * Fzk / (θ * Fk) = 0 ↔ Fzk = 0) ∧
      (Φ * uc * Z * Fzk / (θ * Fk) < 0 ↔ Fzk < 0) := by
  have hc : 0 < Φ * uc * Z / (θ * Fk) := by positivity
  have e : Φ * uc * Z * Fzk / (θ * Fk) = Φ * uc * Z / (θ * Fk) * Fzk := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun h => pos_of_mul_pos_right h hc.le, fun h => mul_pos hc h⟩
  · rw [mul_eq_zero]
    exact ⟨fun h => h.resolve_left hc.ne', Or.inr⟩
  · exact ⟨fun h => neg_of_mul_neg_right h hc.le, fun h => mul_neg_of_pos_of_neg hc h⟩

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A stochastic economy (LS §16.8, pp. 678–681, and (16.10.1), p. 683)

Ljungqvist and Sargent (LS), §16.8. Histories are Chapter 8's event tree (Miao's `POProb`): a
history `sᵗ` is the list of shocks after `s₀`, newest first, its successors are `s :: h`, and
`P.pr h` is `π_t(sᵗ)`.

* `stNodeSum G h t` is the sum of `G` over the date-`t` descendants of `h`; its recursion and
  linearity (`st_nodeSum_succ`, `st_nodeSum_add`, ...).
* The household's first-order conditions (16.8.5a–c) from the Lagrangian of (16.8.1) subject to
  (16.8.4) (`eq_16_8_5`), the no-arbitrage condition (16.8.6) (`eq_16_8_6`), the Arrow–Debreu
  prices (16.8.8) (`eq_16_8_8`) and (16.8.9) (`eq_16_8_9`).
* The consolidation of the budget at `sᵗ` with the price-weighted budgets at its successors: the
  coefficient of `k_{t+1}(sᵗ)` is `∑ p_t(s_{t+1}|sᵗ)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ] − 1`, and a
  bounded budget set forces it to vanish (`st_consolidate`, `eq_16_8_6_of_bounded`).
* **The present-value budget (16.8.7)** by repeated substitution (`st_pv_finite`,
  `eq_16_8_7`), under transversality conditions summed over the date-`T` nodes. The printed
  conditions (16.8.10) are path by path; they do not control the date-`T` remainder: a node
  family vanishes along every infinite history while its date sums all equal one
  (`st_pathwise_tvc_insufficient`).
* The implementability condition (16.10.1) (`eq_16_10_1`).
-/

namespace LS.OptimalTaxation

open Filter Topology Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- The sum of `G` over the date-`t` descendants of the node `h` (`t` periods later):
`stNodeSum G h 0 = G h` and `stNodeSum G h (t+1) = ∑ s, stNodeSum G (s :: h) t`. At the root,
`stNodeSum G [] t = ∑_{sᵗ} G(sᵗ)`. -/
noncomputable def stNodeSum (G : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => G h
  | h, t + 1 => ∑ s, stNodeSum G (s :: h) t

/-- Summing the successor values `∑_s G(s :: h)` over the date-`t` nodes is summing `G` over
the date-`(t+1)` nodes. -/
theorem st_nodeSum_succ (G : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => ∑ s, G (s :: h')) h t = stNodeSum G h (t + 1) := by
  induction t generalizing h with
  | zero => simp [stNodeSum]
  | succ t ih =>
    change ∑ s, stNodeSum (fun h' => ∑ s, G (s :: h')) (s :: h) t =
      ∑ s, stNodeSum G (s :: h) (t + 1)
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums are additive. -/
theorem st_nodeSum_add (G K : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => G h' + K h') h t = stNodeSum G h t + stNodeSum K h t := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [stNodeSum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums commute with multiplication by a constant. -/
theorem st_nodeSum_const_mul (a : ℝ) (G : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => a * G h') h t = a * stNodeSum G h t := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [stNodeSum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => ih (s :: h)

/-- Node sums are subtractive. -/
theorem st_nodeSum_sub (G K : List S → ℝ) (t : ℕ) (h : List S) :
    stNodeSum (fun h' => G h' - K h') h t = stNodeSum G h t - stNodeSum K h t := by
  have e : (fun h' => G h' - K h') = fun h' => G h' + (-1) * K h' := by funext h'; ring
  rw [e, st_nodeSum_add, st_nodeSum_const_mul]
  ring

/-- Node sums only see the node's date-`t` descendants `l ++ h`, `|l| = t`. -/
theorem st_nodeSum_eq_zero {G : List S → ℝ} {t : ℕ} {h : List S}
    (hG : ∀ l : List S, l.length = t → G (l ++ h) = 0) : stNodeSum G h t = 0 := by
  induction t generalizing h with
  | zero => simpa [stNodeSum] using hG [] rfl
  | succ t ih =>
    simp only [stNodeSum]
    refine Finset.sum_eq_zero fun s _ => ih fun l hl => ?_
    have := hG (l ++ [s]) (by simp [hl])
    simpa using this

/-- Node sums are congruent in the summand. -/
theorem st_nodeSum_congr {G K : List S → ℝ} (hGK : ∀ h, G h = K h) (t : ℕ) (h : List S) :
    stNodeSum G h t = stNodeSum K h t := by
  rw [show G = K from funext hGK]

/-- **(16.8.5a–c)** (LS, p. 679): with multiplier `βᵗπ_t(sᵗ)λ(sᵗ)` on the budget (16.8.4), the
household's first-order conditions `u_c = λ`, `u_ℓ = λ(1 − τⁿ)w` (at `sᵗ`), for
`b_{t+1}(s_{t+1}|sᵗ)`: `λ(sᵗ)p_t(s_{t+1}|sᵗ) = β[π_{t+1}(sᵗ⁺¹)/π_t(sᵗ)]λ(sᵗ⁺¹)`, and for
`k_{t+1}(sᵗ)`: `λ(sᵗ) = β∑[π_{t+1}/π_t]λ(sᵗ⁺¹)[(1 − τ^k)r + 1 − δ](sᵗ⁺¹)`, give
`u_ℓ/u_c = (1 − τⁿ)w`, `p_t(s_{t+1}|sᵗ) = β[π_{t+1}/π_t]u_c(sᵗ⁺¹)/u_c(sᵗ)` and
`u_c(sᵗ) = βE_t{u_c(sᵗ⁺¹)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]}`. -/
theorem eq_16_8_5 {β uc ul lam τn w : ℝ} {pc ucs lams Rk p : S → ℝ} (huc : uc ≠ 0)
    (hc : uc = lam) (hcs : ∀ s, ucs s = lams s) (hn : ul = lam * (1 - τn) * w)
    (hb : ∀ s, lam * p s = β * pc s * lams s) (hk : lam = β * ∑ s, pc s * lams s * Rk s) :
    ul / uc = (1 - τn) * w ∧ (∀ s, p s = β * pc s * ucs s / uc) ∧
      uc = β * ∑ s, pc s * ucs s * Rk s := by
  subst hc
  refine ⟨?_, fun s => ?_, ?_⟩
  · rw [hn]; field_simp
  · rw [hcs s, ← hb s]; field_simp
  · rw [hk]; simp_rw [hcs]

/-- **(16.8.6)** (LS, p. 679): (16.8.5b) and (16.8.5c) imply
`1 = ∑_{s_{t+1}} p_t(s_{t+1}|sᵗ)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]`. -/
theorem eq_16_8_6 {β uc : ℝ} {pc ucs Rk p : S → ℝ} (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (he : uc = β * ∑ s, pc s * ucs s * Rk s) :
    1 = ∑ s, p s * Rk s := by
  simp_rw [hp]
  have : ∑ s, β * pc s * ucs s / uc * Rk s = (β * ∑ s, pc s * ucs s * Rk s) / uc := by
    rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [this, ← he, div_self huc]

/-- The Arrow–Debreu price of a node, `q_t⁰(sᵗ)`, from the one-period prices:
`q⁰ = 1` at the root and `q_{t+1}⁰(sᵗ⁺¹) = p_t(s_{t+1}|sᵗ)q_t⁰(sᵗ)` (16.8.8); `p (s :: h)` is
`p_t(s|h)`. -/
noncomputable def stQ (p : List S → ℝ) : List S → ℝ
  | [] => 1
  | s :: h => p (s :: h) * stQ p h

/-- **(16.8.8)** (LS, p. 680): with the prices (16.8.5b), `π_0 = 1` at the root and positive
probabilities, `q_t⁰(sᵗ) = βᵗπ_t(sᵗ)u_c(sᵗ)/u_c(s⁰)`. -/
theorem eq_16_8_8 {β : ℝ} {P : POProb S} {p uc : List S → ℝ} (hP : ∀ h, 0 < P.pr h)
    (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h) (h : List S) :
    stQ p h = β ^ h.length * P.pr h * uc h / uc [] := by
  induction h with
  | nil => simp [stQ, P.root, huc []]
  | cons s h ih =>
    simp only [stQ, ih, hp, List.length_cons]
    have := (hP h).ne'
    field_simp [huc h, huc []]
    ring

/-- **(16.8.9)** (LS, p. 680): the no-arbitrage condition (16.8.6) in Arrow–Debreu prices,
`q_t⁰(sᵗ) = ∑_{s_{t+1}} q_{t+1}⁰(sᵗ⁺¹)[(1 − τ_{t+1}^k)r_{t+1} + 1 − δ]`. -/
theorem eq_16_8_9 {p Rk : List S → ℝ} (h : List S) (hna : 1 = ∑ s, p (s :: h) * Rk (s :: h)) :
    stQ p h = ∑ s, stQ p (s :: h) * Rk (s :: h) := by
  simp only [stQ]
  calc stQ p h = stQ p h * ∑ s, p (s :: h) * Rk (s :: h) := by rw [← hna, mul_one]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring

/-- The capital available at node `h`: `k₀` at the root, `k_{t+1}(sᵗ)` at a successor of `sᵗ`
(`kk h` is the capital `k_{t+1}(sᵗ)` carried out of `h`). -/
def stKin (k0 : ℝ) (kk : List S → ℝ) : List S → ℝ
  | [] => k0
  | _ :: h => kk h

/-- The household's wealth at node `h`, `[(1 − τ^k)r + 1 − δ]k + b`. -/
def stWealth (δ k0 : ℝ) (kk τk r b : List S → ℝ) (h : List S) : ℝ :=
  ((1 - τk h) * r h + 1 - δ) * stKin k0 kk h + b h

/-- LS, p. 680: consolidating the budget (16.8.4) at `sᵗ` with the budgets at its successors,
weighted by `p_t(s_{t+1}|sᵗ)`: the use of funds equals the resources
`y(sᵗ) + a(sᵗ) + ∑ p y(sᵗ⁺¹) + (∑ p[(1 − τ^k)r + 1 − δ](sᵗ⁺¹) − 1)k_{t+1}(sᵗ)`. -/
theorem st_consolidate {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ} (h : List S)
    (hbud : ∀ h', c h' + kk h' + ∑ s, p (s :: h') * b (s :: h') =
      y h' + stWealth δ k0 kk τk r b h') :
    c h + ∑ s, p (s :: h) * (c (s :: h) + kk (s :: h) +
        ∑ s', p (s' :: s :: h) * b (s' :: s :: h)) =
      y h + stWealth δ k0 kk τk r b h + ∑ s, p (s :: h) * y (s :: h) +
        (∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) - 1) * kk h := by
  have h0 := hbud h
  have h1 : ∀ s, p (s :: h) * (c (s :: h) + kk (s :: h) +
      ∑ s', p (s' :: s :: h) * b (s' :: s :: h)) =
      p (s :: h) * y (s :: h) + p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
        p (s :: h) * b (s :: h) := by
    intro s
    rw [hbud (s :: h)]
    simp only [stWealth, stKin]
    ring
  rw [Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e : ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h =
      (∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ)) * kk h := by
    rw [Finset.sum_mul]
  rw [e]
  linarith

/-- **(16.8.6)** (LS, p. 680): a bounded budget set forces no-arbitrage: if the consolidated
resources `Y + (X − 1)k_{t+1}` are bounded in `k_{t+1}`, then `X = ∑ p[(1 − τ^k)r + 1 − δ] = 1`. -/
theorem eq_16_8_6_of_bounded {Y X : ℝ} (hb : ∃ B, ∀ x : ℝ, Y + (X - 1) * x ≤ B) : X = 1 := by
  by_contra hne
  obtain ⟨B, hB⟩ := hb
  obtain ⟨x, hx⟩ := hh_unbounded_of_arbitrage (Y := Y) (sub_ne_zero.2 hne) B
  linarith [hB x]

/-- LS, p. 680, repeated substitution behind (16.8.7): under the budgets (16.8.4) with
non-asset income `y` and no-arbitrage (16.8.6), for every horizon `T`,
`∑_{t<T} ∑_{sᵗ} q⁰[c − y] = a(s⁰) − ∑_{s^T} q⁰ a`. -/
theorem st_pv_finite {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ}
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, stNodeSum (fun h => stQ p h * (c h - y h)) [] t =
      stWealth δ k0 kk τk r b [] -
        stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] T := by
  have key : ∀ h, stQ p h * (c h - y h) = stQ p h * stWealth δ k0 kk τk r b h -
      ∑ s, stQ p (s :: h) * stWealth δ k0 kk τk r b (s :: h) := by
    intro h
    have e : ∑ s, stQ p (s :: h) * stWealth δ k0 kk τk r b (s :: h) =
        stQ p h * (kk h + ∑ s, p (s :: h) * b (s :: h)) := by
      simp only [stQ, stWealth, stKin]
      have e3 : ∑ s, p (s :: h) * stQ p h * (((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
          b (s :: h)) = stQ p h * kk h * ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) +
            1 - δ) + ∑ s, stQ p h * (p (s :: h) * b (s :: h)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [e3, hna h, mul_one, mul_add, Finset.mul_sum]
    rw [e]
    have := hbud h
    linear_combination (stQ p h) * this
  induction T with
  | zero => simp [stNodeSum, stQ]
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    rw [st_nodeSum_congr key, st_nodeSum_sub, st_nodeSum_succ
      (fun h => stQ p h * stWealth δ k0 kk τk r b h)]
    ring

/-- **(16.8.7)** (LS, p. 680): the household's present-value budget
`∑_t ∑_{sᵗ} q_t⁰(sᵗ)[c_t(sᵗ) − y_t(sᵗ)] = [(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0` (the limit of the
partial sums over dates), under (16.8.4), (16.8.6) and the transversality conditions summed
over the date-`T` nodes: `∑_{s^T} q_T⁰k_{T+1} → 0` and
`∑_{s^T} ∑_{s_{T+1}} q_{T+1}⁰ b_{T+1} → 0`. -/
theorem eq_16_8_7 {δ k0 : ℝ} {c kk b p y τk r : List S → ℝ}
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1)
    (htk : Tendsto (fun T => stNodeSum (fun h => stQ p h * kk h) [] T) atTop (𝓝 0))
    (htb : Tendsto (fun T => stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T) atTop
      (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, stNodeSum (fun h => stQ p h * (c h - y h)) [] t)
      atTop (𝓝 (((1 - τk []) * r [] + 1 - δ) * k0 + b [])) := by
  have hrem : ∀ T, stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] (T + 1) =
      stNodeSum (fun h => stQ p h * kk h) [] T +
        stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T := by
    intro T
    rw [← st_nodeSum_succ, ← st_nodeSum_add]
    refine st_nodeSum_congr (fun h => ?_) T []
    simp only [stQ, stWealth, stKin]
    have e3 : ∑ s, p (s :: h) * stQ p h * (((1 - τk (s :: h)) * r (s :: h) + 1 - δ) * kk h +
        b (s :: h)) = stQ p h * kk h * ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) +
          1 - δ) + ∑ s, p (s :: h) * stQ p h * b (s :: h) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e3, hna h, mul_one]
  have hR : Tendsto (fun T => stNodeSum (fun h => stQ p h * stWealth δ k0 kk τk r b h) [] T)
      atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp_rw [hrem]
    simpa using htk.add htb
  simp_rw [st_pv_finite hbud hna]
  have := (tendsto_const_nhds (x := stWealth δ k0 kk τk r b [])).sub hR
  simpa [stWealth, stKin] using this

/-- The date-`t` history `[ω_{t−1}, …, ω_0]` (newest first) along an infinite history `ω`. -/
def stPath {T : Type*} (ω : ℕ → T) : ℕ → List T
  | 0 => []
  | t + 1 => ω t :: stPath ω t

/-- Every earlier event of an infinite history belongs to its date-`t` history. -/
theorem st_mem_path {T : Type*} (ω : ℕ → T) {i t : ℕ} (hi : i < t) : ω i ∈ stPath ω t := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [stPath, List.mem_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact Or.inr (ih h)
    · exact Or.inl (by rw [h])

/-- The indicator of the histories `[true, false, …, false]` (a first `true` at the newest
date). -/
def stFirstTrue : List Bool → ℝ
  | true :: rest => if rest.all (fun x => !x) then 1 else 0
  | _ => 0

/-- `stFirstTrue` vanishes at every history that has a `true` strictly before its newest event,
and at every history whose newest event is `false`. -/
theorem st_firstTrue_eq_zero {x : Bool} {rest : List Bool} (h : x = false ∨ true ∈ rest) :
    stFirstTrue (x :: rest) = 0 := by
  rcases h with h | h
  · subst h; rfl
  · cases x
    · rfl
    · have : rest.all (fun x => !x) = false := by
        rw [List.all_eq_false]
        exact ⟨true, h, by simp⟩
      simp [stFirstTrue, this]

/-- LS, (16.8.10), p. 680, as printed (path by path) is weaker than what the derivation of
(16.8.7) uses: on the binary tree, the nonnegative family `stFirstTrue` tends to zero along every
infinite history, yet its sum over the date-`t` nodes is one at every date `t ≥ 1`. So a
remainder `q_T⁰(sᵀ)a(sᵀ)` can satisfy the pathwise conditions while its date sums, which the
repeated substitution must send to zero, do not vanish. -/
theorem st_pathwise_tvc_insufficient :
    (∀ ω : ℕ → Bool, Tendsto (fun t => stFirstTrue (stPath ω t)) atTop (𝓝 0)) ∧
      ∀ t, stNodeSum stFirstTrue [] (t + 1) = 1 := by
  constructor
  · intro ω
    by_cases hex : ∃ i, ω i = true
    · obtain ⟨i, hi⟩ := hex
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 2)] with t ht
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      simp only [stPath]
      refine (st_firstTrue_eq_zero (Or.inr ?_)).symm
      rw [← hi]
      exact st_mem_path ω (by omega)
    · simp only [not_exists, Bool.not_eq_true] at hex
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t => ?_)
      cases t with
      | zero => rfl
      | succ t =>
        simp only [stPath]
        exact (st_firstTrue_eq_zero (Or.inl (hex t))).symm
  · have hz : ∀ t (h : List Bool), true ∈ h → stNodeSum stFirstTrue h (t + 1) = 0 := by
      intro t h hh
      refine st_nodeSum_eq_zero fun l hl => ?_
      obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
        cases l with
        | nil => simp at hl
        | cons x l' => exact ⟨x, l', rfl⟩
      exact st_firstTrue_eq_zero (Or.inr (List.mem_append_right _ hh))
    have hone : ∀ t m, stNodeSum stFirstTrue (List.replicate m false) (t + 1) = 1 := by
      intro t
      induction t with
      | zero =>
        intro m
        simp [stNodeSum, stFirstTrue]
      | succ t ih =>
        intro m
        change ∑ s, stNodeSum stFirstTrue (s :: List.replicate m false) (t + 1) = 1
        rw [Fintype.sum_bool, hz t _ List.mem_cons_self, ← List.replicate_succ, ih (m + 1),
          zero_add]
    intro t
    simpa using hone t 0

/-- **(16.10.1)** (LS, p. 683): substituting the prices (16.8.8) and the after-tax wage (16.8.5a)
into the present-value budget (16.8.7) gives the implementability condition
`∑_t ∑_{sᵗ} βᵗπ_t(sᵗ)[u_c(sᵗ)c_t(sᵗ) − u_ℓ(sᵗ)n_t(sᵗ)] = A`, with
`A = u_c(s⁰){[(1 − τ_0^k)r_0 + 1 − δ]k_0 + b_0}` (as the limit of partial sums over dates). -/
theorem eq_16_10_1 {β δ k0 : ℝ} {P : POProb S} {c n kk b p τk τn r w uc ul : List S → ℝ}
    (hP : ∀ h, 0 < P.pr h) (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hul : ∀ h, ul h = uc h * (1 - τn h) * w h)
    (hbud : ∀ h, c h + kk h + ∑ s, p (s :: h) * b (s :: h) =
      (1 - τn h) * w h * n h + stWealth δ k0 kk τk r b h)
    (hna : ∀ h, ∑ s, p (s :: h) * ((1 - τk (s :: h)) * r (s :: h) + 1 - δ) = 1)
    (htk : Tendsto (fun T => stNodeSum (fun h => stQ p h * kk h) [] T) atTop (𝓝 0))
    (htb : Tendsto (fun T => stNodeSum (fun h => ∑ s, stQ p (s :: h) * b (s :: h)) [] T) atTop
      (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, stNodeSum
        (fun h => β ^ h.length * P.pr h * (uc h * c h - ul h * n h)) [] t) atTop
      (𝓝 (uc [] * (((1 - τk []) * r [] + 1 - δ) * k0 + b []))) := by
  have h := eq_16_8_7 (y := fun h => (1 - τn h) * w h * n h) hbud hna htk htb
  have e : ∀ h, β ^ h.length * P.pr h * (uc h * c h - ul h * n h) =
      uc [] * (stQ p h * (c h - (1 - τn h) * w h * n h)) := by
    intro h
    rw [eq_16_8_8 hP huc hp h, hul h]
    field_simp [huc []]
  have e2 : ∀ t, stNodeSum (fun h => β ^ h.length * P.pr h * (uc h * c h - ul h * n h)) [] t =
      uc [] * stNodeSum (fun h => stQ p h * (c h - (1 - τn h) * w h * n h)) [] t := by
    intro t
    rw [st_nodeSum_congr e, st_nodeSum_const_mul]
  simp_rw [e2, ← Finset.mul_sum]
  exact h.const_mul (uc [])

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Indeterminacy of debt and capital taxes (LS §16.9, pp. 681–683)

Ljungqvist and Sargent (LS), §16.9, following Zhu (1992). At a node `sᵗ` the conditional
probabilities are `pc (s :: h) = π_{t+1}(s|sᵗ)`, and prices are (16.8.5b),
`p_t(s|sᵗ) = βπ(s|sᵗ)u_c(sᵗ⁺¹)/u_c(sᵗ)`.

* For any `ε` with `E_t[u_c ε r] = 0` (16.9.1), the policy (16.9.2) leaves unchanged (1) the
  Euler equation (16.8.5c), (2) the market value of the debt issued at `t` and (3) the capital
  tax revenue net of maturing debt in every state (`zh_euler`, `zh_debt_value`,
  `zh_net_revenue`). On the whole tree, the household's budgets (16.8.4), its Euler equations
  and the government's budgets (16.8.3) hold for the new policy iff they hold for the old, so
  the allocation stays a competitive one (`zh_alternative_policy`).
* There are infinitely many such `ε` once two successor states carry nonzero weight
  `π u_c r` (`zh_infinitely_many`), but only `ε = 0` with a single successor state
  (`zh_one_state_unique`).
* Risk-free debt (16.9.3)–(16.9.4) and capital taxes set one period ahead (16.9.5) are the two
  special cases (`eq_16_9_3`, `eq_16_9_4`, `eq_16_9_5`).
-/

namespace LS.OptimalTaxation

variable {S : Type*} [Fintype S]

/-- LS, p. 682, invariance 1: under (16.9.1), `∑ π u_c ε r = 0`, the policy
`τ̂^k = τ^k + ε` (16.9.2b) leaves `E_t{u_c[(1 − τ^k)r + 1 − δ]}`, hence (16.8.5c), unchanged. -/
theorem zh_euler {δ : ℝ} {pc ucs r τ ε : S → ℝ} (h91 : ∑ s, pc s * ucs s * ε s * r s = 0) :
    ∑ s, pc s * ucs s * ((1 - (τ s + ε s)) * r s + 1 - δ) =
      ∑ s, pc s * ucs s * ((1 - τ s) * r s + 1 - δ) := by
  have e : ∀ s, pc s * ucs s * ((1 - (τ s + ε s)) * r s + 1 - δ) =
      pc s * ucs s * ((1 - τ s) * r s + 1 - δ) - pc s * ucs s * ε s * r s := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, h91, sub_zero]

/-- LS, p. 682, invariance 2: under (16.9.1) and the prices (16.8.5b), the debt (16.9.2c)
`b̂ = b + εrk` has the same market value `∑ p b̂ = ∑ p b`. -/
theorem zh_debt_value {β uc kh : ℝ} {pc ucs r ε b p : S → ℝ}
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (h91 : ∑ s, pc s * ucs s * ε s * r s = 0) :
    ∑ s, p s * (b s + ε s * r s * kh) = ∑ s, p s * b s := by
  have e : ∀ s, p s * (b s + ε s * r s * kh) =
      p s * b s + β * kh / uc * (pc s * ucs s * ε s * r s) := fun s => by rw [hp s]; ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum, h91,
    mul_zero, add_zero]

/-- LS, p. 682, invariance 3: in every state the capital tax revenue net of maturing debt is
unchanged: `τ̂^k r k − b̂ = τ^k r k − b`. -/
theorem zh_net_revenue (τ ε r kh b : ℝ) :
    (τ + ε) * r * kh - (b + ε * r * kh) = τ * r * kh - b := by ring

/-- The capital tax of (16.9.2a,b): `τ̂_0^k = τ_0^k` and `τ̂^k(sᵗ⁺¹) = τ^k(sᵗ⁺¹) + ε(sᵗ⁺¹)`. -/
def zhTau (τ ε : List S → ℝ) : List S → ℝ
  | [] => τ []
  | s :: h => τ (s :: h) + ε (s :: h)

/-- The debt of (16.9.2c): `b̂_0 = b_0` and `b̂(s|sᵗ) = b(s|sᵗ) + ε(sᵗ⁺¹)r(sᵗ⁺¹)k_{t+1}(sᵗ)`. -/
def zhDebt (b ε r kk : List S → ℝ) : List S → ℝ
  | [] => b []
  | s :: h => b (s :: h) + ε (s :: h) * r (s :: h) * kk h

omit [Fintype S] in
/-- The policy (16.9.2) leaves the household's wealth unchanged at every node. -/
theorem zh_wealth (δ k0 : ℝ) (kk τ r b ε : List S → ℝ) (h : List S) :
    stWealth δ k0 kk (zhTau τ ε) r (zhDebt b ε r kk) h = stWealth δ k0 kk τ r b h := by
  cases h with
  | nil => rfl
  | cons s h => simp only [stWealth, stKin, zhTau, zhDebt]; ring

omit [Fintype S] in
/-- The policy (16.9.2) leaves the revenue from capital net of maturing debt unchanged at
every node: `τ̂^k r k − b̂ = τ^k r k − b`. -/
theorem zh_revenue (k0 : ℝ) (kk τ r b ε : List S → ℝ) (h : List S) :
    zhTau τ ε h * r h * stKin k0 kk h - zhDebt b ε r kk h = τ h * r h * stKin k0 kk h - b h := by
  cases h with
  | nil => rfl
  | cons s h => simp only [stKin, zhTau, zhDebt]; ring

/-- LS, p. 682: Zhu's alternative policy. If at every node (16.9.1) holds,
`∑_s π(s|sᵗ)u_c(sᵗ⁺¹)ε(sᵗ⁺¹)r(sᵗ⁺¹) = 0`, and prices are (16.8.5b), then at every node the
household's budget (16.8.4), its Euler equation (16.8.5c) and the government budget (16.8.3)
hold for the policy (16.9.2) iff they hold for the original one: the alternative policy is
feasible and supports the same competitive allocation. -/
theorem zh_alternative_policy {β δ k0 : ℝ} {c kk g y tn pc uc r τ b ε p : List S → ℝ}
    (hp : ∀ s h, p (s :: h) = β * pc (s :: h) * uc (s :: h) / uc h)
    (h91 : ∀ h, ∑ s, pc (s :: h) * uc (s :: h) * ε (s :: h) * r (s :: h) = 0) (h : List S) :
    ((c h + kk h + ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) =
        y h + stWealth δ k0 kk (zhTau τ ε) r (zhDebt b ε r kk) h) ↔
      (c h + kk h + ∑ s, p (s :: h) * b (s :: h) = y h + stWealth δ k0 kk τ r b h)) ∧
    ((uc h = β * ∑ s, pc (s :: h) * uc (s :: h) * ((1 - zhTau τ ε (s :: h)) * r (s :: h) + 1 - δ))
      ↔ (uc h = β * ∑ s, pc (s :: h) * uc (s :: h) * ((1 - τ (s :: h)) * r (s :: h) + 1 - δ))) ∧
    ((g h = zhTau τ ε h * r h * stKin k0 kk h + tn h +
        ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) - zhDebt b ε r kk h) ↔
      (g h = τ h * r h * stKin k0 kk h + tn h + ∑ s, p (s :: h) * b (s :: h) - b h)) := by
  have hv : ∑ s, p (s :: h) * zhDebt b ε r kk (s :: h) = ∑ s, p (s :: h) * b (s :: h) := by
    simp only [zhDebt]
    exact zh_debt_value (pc := fun s => pc (s :: h)) (ucs := fun s => uc (s :: h))
      (r := fun s => r (s :: h)) (ε := fun s => ε (s :: h)) (b := fun s => b (s :: h))
      (p := fun s => p (s :: h)) (uc := uc h) (fun s => hp s h) (h91 h)
  have he : ∑ s, pc (s :: h) * uc (s :: h) * ((1 - zhTau τ ε (s :: h)) * r (s :: h) + 1 - δ) =
      ∑ s, pc (s :: h) * uc (s :: h) * ((1 - τ (s :: h)) * r (s :: h) + 1 - δ) := by
    simp only [zhTau]
    exact zh_euler (pc := fun s => pc (s :: h)) (ucs := fun s => uc (s :: h))
      (r := fun s => r (s :: h)) (ε := fun s => ε (s :: h)) (τ := fun s => τ (s :: h)) (h91 h)
  have hr := zh_revenue k0 kk τ r b ε h
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, zh_wealth]
  · rw [he]
  · constructor <;> intro H <;> linarith

/-- LS, p. 682: there are infinitely many processes `ε` satisfying (16.9.1) at a node with two
distinct successor states whose weights `π u_c r` are nonzero: an injective family indexed by
`ℝ`. -/
theorem zh_infinitely_many {wt : S → ℝ} {s1 s2 : S} (hs : s1 ≠ s2)
    (h1 : wt s1 ≠ 0) (h2 : wt s2 ≠ 0) :
    ∃ f : ℝ → S → ℝ, Function.Injective f ∧ ∀ x, ∑ s, wt s * f x s = 0 := by
  classical
  refine ⟨fun x => Pi.single s1 (x / wt s1) - Pi.single s2 (x / wt s2), ?_, fun x => ?_⟩
  · intro x x' hxx
    have := congrFun hxx s1
    simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hs, sub_zero] at this
    field_simp at this
    exact this
  · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
    ring

/-- LS, p. 682: with a single successor state of nonzero weight `π u_c r`, (16.9.1) forces
`ε = 0`, so the indeterminacy needs at least two states. -/
theorem zh_one_state_unique {wt ε : Unit → ℝ} (hw : wt () ≠ 0)
    (h91 : ∑ s, wt s * ε s = 0) : ε = 0 := by
  funext u
  simp only [Finset.univ_unique, Finset.sum_singleton] at h91
  have := (mul_eq_zero.1 h91).resolve_left hw
  simpa using this

/-- **(16.9.3)** (LS, p. 682): risk-free debt with the market value of the original
state-contingent debt, `b̄ = E_t[u_c b]/E_t[u_c]`, satisfies `∑ p b̄ = ∑ p b`. -/
theorem eq_16_9_3 {β uc : ℝ} {pc ucs b p : S → ℝ} (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (hE : ∑ s, pc s * ucs s ≠ 0) :
    ∑ s, p s * ((∑ s', pc s' * ucs s' * b s') / ∑ s', pc s' * ucs s') = ∑ s, p s * b s := by
  simp_rw [hp]
  rw [← Finset.sum_mul]
  have e1 : ∑ s, β * pc s * ucs s / uc = β / uc * ∑ s, pc s * ucs s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  have e2 : ∑ s, β * pc s * ucs s / uc * b s = β / uc * ∑ s, pc s * ucs s * b s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2]
  field_simp

/-- **(16.9.4)** (LS, p. 682): the capital-tax change `ε = (b̄ − b)/(rk)` offsetting the shift to
risk-free debt satisfies (16.9.1), and the new debt (16.9.2c) is the constant `b̄`. -/
theorem eq_16_9_4 {kh : ℝ} {pc ucs r b : S → ℝ} (hrk : ∀ s, r s * kh ≠ 0)
    (hE : ∑ s, pc s * ucs s ≠ 0) :
    let bbar := (∑ s', pc s' * ucs s' * b s') / ∑ s', pc s' * ucs s'
    (∑ s, pc s * ucs s * ((bbar - b s) / (r s * kh)) * r s = 0) ∧
      ∀ s, b s + (bbar - b s) / (r s * kh) * r s * kh = bbar := by
  intro bbar
  refine ⟨?_, fun s => ?_⟩
  · have hk : kh ≠ 0 := fun h => by
      obtain ⟨s⟩ : Nonempty S := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        exact hE (by simp)
      exact hrk s (by rw [h, mul_zero])
    have e : ∀ s, pc s * ucs s * ((bbar - b s) / (r s * kh)) * r s =
        (pc s * ucs s * bbar - pc s * ucs s * b s) / kh := by
      intro s
      have := hrk s
      have hr : r s ≠ 0 := left_ne_zero_of_mul this
      field_simp
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul]
    have : (∑ s, pc s * ucs s) * bbar = ∑ s, pc s * ucs s * b s := by
      simp only [bbar]; field_simp
    rw [this, sub_self, zero_div]
  · have := hrk s
    have hr := left_ne_zero_of_mul this
    have hk := right_ne_zero_of_mul this
    field_simp
    ring

/-- **(16.9.5)** (LS, p. 683): the capital tax set one period ahead,
`τ̄ = E_t[u_c τ^k r]/E_t[u_c r]`, leaves (16.8.5c) unchanged, and `ε = τ̄ − τ^k` satisfies
(16.9.1). -/
theorem eq_16_9_5 {δ : ℝ} {pc ucs r τ : S → ℝ} (hE : ∑ s, pc s * ucs s * r s ≠ 0) :
    let τbar := (∑ s, pc s * ucs s * τ s * r s) / ∑ s, pc s * ucs s * r s
    (∑ s, pc s * ucs s * ((1 - τbar) * r s + 1 - δ) =
        ∑ s, pc s * ucs s * ((1 - τ s) * r s + 1 - δ)) ∧
      ∑ s, pc s * ucs s * (τbar - τ s) * r s = 0 := by
  intro τbar
  have h91 : ∑ s, pc s * ucs s * (τbar - τ s) * r s = 0 := by
    have e : ∀ s, pc s * ucs s * (τbar - τ s) * r s =
        τbar * (pc s * ucs s * r s) - pc s * ucs s * τ s * r s := fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [τbar]
    field_simp
    ring
  refine ⟨?_, h91⟩
  have := zh_euler (δ := δ) (pc := pc) (ucs := ucs) (r := r) (τ := τ)
    (ε := fun s => τbar - τ s) h91
  simpa using this

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A Ramsey plan under uncertainty and the ex ante capital tax (LS §16.10–§16.11, pp. 683–688)

Ljungqvist and Sargent (LS), §16.10 and §16.11 up to (16.11.6). At a node `sᵗ` the successors'
conditional probabilities are `pc s = π(s|sᵗ)`.

* The first-order condition of the Lagrangian (16.10.3) for `k_{t+1}(sᵗ)` (`ea_J_deriv_k`) and
  the Ramsey conditions (16.10.4a,b) (`eq_16_10_4`).
* The ex ante capital tax (16.11.1) equals (16.9.5) (`eq_16_11_1`); its sign is given by
  (16.11.2) (`eq_16_11_2`); with `H = V_c/u_c` (16.11.3), (16.10.4a) becomes (16.11.4)
  (`eq_16_11_4`), and the sign of the ex ante tax is that of `H − ΓH` (16.11.5)–(16.11.6)
  (`eq_16_11_5`, `eq_16_11_6`). The book leaves implicit that `H > 0` (that is `V_c = θ > 0`):
  with `H < 0` the equivalence (16.11.5) fails (`ea_eq_16_11_5_needs_H_pos`).
* The example of p. 686: for `u = c^{1−σ}/(1−σ) + v(ℓ)`, `V_c/u_c = 1 + Φ(1 − σ)`
  (`ea_crra_H`).
* Footnote 6: the capital bound `k̄` (`ea_capital_bound_concave`, `ea_capital_bound`).
-/

namespace LS.OptimalTaxation

open Filter Topology

variable {S : Type*} [Fintype S]

/-- LS, p. 684: the terms of the Lagrangian (16.10.3) involving `k_{t+1}(sᵗ)`,
`−βᵗπ_t θ_t x + ∑_{s} β^{t+1}π_{t+1}(s)θ_{t+1}(s)[F(x, n_{t+1}(s), s) + (1 − δ)x]`, have the
derivative `βᵗ{−π_tθ_t + β∑ π_{t+1}θ_{t+1}[F_k + 1 − δ]}`; it vanishes iff
`θ_t = β∑_{s}(π_{t+1}/π_t)θ_{t+1}[F_k(sᵗ⁺¹) + 1 − δ]`. -/
theorem ea_J_deriv_k {β δ prh θ x : ℝ} {pr θs Fks : S → ℝ} {G : S → ℝ → ℝ} (hβ : 0 < β)
    (hpr : 0 < prh) (t : ℕ) (hG : ∀ s, HasDerivAt (G s) (Fks s) x) :
    HasDerivAt (fun y => β ^ t * prh * θ * (-y) +
        ∑ s, β ^ (t + 1) * pr s * θs s * (G s y + (1 - δ) * y))
      (β ^ t * (-(prh * θ) + β * ∑ s, pr s * θs s * (Fks s + 1 - δ))) x ∧
    (β ^ t * (-(prh * θ) + β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) = 0 ↔
      θ = β * ∑ s, pr s / prh * θs s * (Fks s + 1 - δ)) := by
  constructor
  · have h1 : HasDerivAt (fun y => β ^ t * prh * θ * (-y)) (β ^ t * prh * θ * (-1)) x :=
      ((hasDerivAt_id' x).neg).const_mul _
    have h2 : HasDerivAt (fun y => ∑ s, β ^ (t + 1) * pr s * θs s * (G s y + (1 - δ) * y))
        (∑ s, β ^ (t + 1) * pr s * θs s * (Fks s + (1 - δ) * 1)) x := by
      refine HasDerivAt.fun_sum fun s _ => ?_
      exact ((hG s).add ((hasDerivAt_id' x).const_mul (1 - δ))).const_mul _
    convert h1.add h2 using 1
    have e : ∑ s, β ^ (t + 1) * pr s * θs s * (Fks s + (1 - δ) * 1) =
        β ^ t * (β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    ring
  · have hb : β ^ t ≠ 0 := pow_ne_zero _ hβ.ne'
    have e : β * ∑ s, pr s / prh * θs s * (Fks s + 1 - δ) =
        (β * ∑ s, pr s * θs s * (Fks s + 1 - δ)) / prh := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by field_simp
    rw [e, mul_eq_zero, or_iff_right hb, eq_div_iff hpr.ne']
    constructor <;> intro h <;> linarith

/-- **(16.10.4a,b)** (LS, p. 684): for `t ≥ 1`, with `θ_t = V_c(sᵗ)` at the node and its
successors, the first-order conditions give
`V_c(sᵗ) = βE_t{V_c(sᵗ⁺¹)[F_k(sᵗ⁺¹) + 1 − δ]}` and `V_n(sᵗ) = −V_c(sᵗ)F_n(sᵗ)`. -/
theorem eq_16_10_4 {β δ θ Vc Vn Fn : ℝ} {pc θs Vcs Fks : S → ℝ} (hc : Vc = θ)
    (hcs : ∀ s, Vcs s = θs s) (hk : θ = β * ∑ s, pc s * θs s * (Fks s + 1 - δ))
    (hn : Vn = -θ * Fn) :
    Vc = β * ∑ s, pc s * Vcs s * (Fks s + 1 - δ) ∧ Vn = -Vc * Fn := by
  subst hc
  simp_rw [hcs]
  exact ⟨hk, hn⟩

/-- **(16.11.1)** (LS, p. 685): with the prices (16.8.5b), the ex ante capital tax
`∑ p τ^k r / ∑ p r` equals (16.9.5), `E_t[u_c τ^k r]/E_t[u_c r]`. -/
theorem eq_16_11_1 {β uc : ℝ} {pc ucs r τ p : S → ℝ} (hβ : β ≠ 0) (huc : uc ≠ 0)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) :
    (∑ s, p s * τ s * r s) / ∑ s, p s * r s =
      (∑ s, pc s * ucs s * τ s * r s) / ∑ s, pc s * ucs s * r s := by
  have e1 : ∑ s, p s * τ s * r s = β / uc * ∑ s, pc s * ucs s * τ s * r s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  have e2 : ∑ s, p s * r s = β / uc * ∑ s, pc s * ucs s * r s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  rw [e1, e2, mul_div_mul_left _ _ (div_ne_zero hβ huc)]

/-- **(16.11.2)** (LS, p. 687): with the prices (16.8.5b), `r = F_k` (16.8.11a), the
no-arbitrage condition (16.8.6) and positive market value of capital income `∑ p r > 0`, the ex
ante tax `τ̄ = ∑ p τ r/∑ p r` is `≥ 0` iff `u_c(sᵗ) ≤ βE_t{u_c[F_k + 1 − δ]}`, and `≤ 0` iff the
reverse inequality holds. -/
theorem eq_16_11_2 {β δ uc : ℝ} {pc ucs Fk τ p : S → ℝ} (huc : 0 < uc)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (hpr : 0 < ∑ s, p s * Fk s)
    (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ)) :
    (0 ≤ (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ↔
        uc ≤ β * ∑ s, pc s * ucs s * (Fk s + 1 - δ)) ∧
      ((∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ≤ 0 ↔
        β * ∑ s, pc s * ucs s * (Fk s + 1 - δ) ≤ uc) := by
  have e1 : ∑ s, p s * τ s * Fk s = ∑ s, p s * (Fk s + 1 - δ) - 1 := by
    have : ∑ s, p s * τ s * Fk s =
        ∑ s, p s * (Fk s + 1 - δ) - ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, ← hna]
  have e2 : ∑ s, p s * (Fk s + 1 - δ) = (β * ∑ s, pc s * ucs s * (Fk s + 1 - δ)) / uc := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by rw [hp s]; ring
  rw [e1, e2]
  constructor
  · rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · rw [sub_nonneg, one_le_div huc] at h; exact h
      · exact absurd h (not_le.2 hpr)
    · intro h
      left
      exact ⟨by rw [sub_nonneg, one_le_div huc]; exact h, hpr.le⟩
  · rw [div_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd h (not_le.2 hpr)
      · rw [sub_nonpos, div_le_one huc] at h; exact h
    · intro h
      right
      exact ⟨by rw [sub_nonpos, div_le_one huc]; exact h, hpr.le⟩

/-- **(16.11.3)–(16.11.4)** (LS, p. 687): with `H = V_c/u_c`, i.e. `V_c = Hu_c`, the Ramsey
condition (16.10.4a) reads `u_c(sᵗ)H(sᵗ) = βE_t{u_c(sᵗ⁺¹)H(sᵗ⁺¹)[F_k(sᵗ⁺¹) + 1 − δ]}`. -/
theorem eq_16_11_4 {β δ uc H Vc : ℝ} {pc ucs Hs Vcs Fks : S → ℝ} (hH : Vc = H * uc)
    (hHs : ∀ s, Vcs s = Hs s * ucs s) (h104 : Vc = β * ∑ s, pc s * Vcs s * (Fks s + 1 - δ)) :
    uc * H = β * ∑ s, pc s * ucs s * Hs s * (Fks s + 1 - δ) := by
  rw [mul_comm, ← hH, h104]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [hHs s]; ring

/-- **(16.11.5)** (LS, p. 687): given (16.11.4), with `ω = u_c[F_k + 1 − δ]`, `E_tω > 0`,
`β > 0` and `H(sᵗ) > 0`: `u_c ≤ βE_tω` iff `H ≥ E_t[ωH]/E_tω`, and `u_c ≥ βE_tω` iff
`H ≤ E_t[ωH]/E_tω`. -/
theorem eq_16_11_5 {β uc H : ℝ} {pc ω Hs : S → ℝ} (hβ : 0 < β) (hH : 0 < H)
    (hω : 0 < ∑ s, pc s * ω s) (h114 : uc * H = β * ∑ s, pc s * ω s * Hs s) :
    (uc ≤ β * ∑ s, pc s * ω s ↔ (∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s ≤ H) ∧
      (β * ∑ s, pc s * ω s ≤ uc ↔ H ≤ (∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s) := by
  have hY : ∑ s, pc s * ω s * Hs s = uc * H / β := by rw [h114]; field_simp
  rw [hY, div_le_iff₀ hω, le_div_iff₀ hω, div_le_iff₀ hβ, le_div_iff₀ hβ]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- **(16.11.6)** (LS, p. 687): combining (16.11.2) and (16.11.5): the ex ante capital tax is
`≥ 0` iff `H ≥ ΓH`, and `≤ 0` iff `H ≤ ΓH`, where `ΓH = E_t[ωH]/E_tω` and
`ω = u_c[F_k + 1 − δ]`. -/
theorem eq_16_11_6 {β δ uc H : ℝ} {pc ucs Fk τ p Hs : S → ℝ} (hβ : 0 < β) (huc : 0 < uc)
    (hH : 0 < H) (hp : ∀ s, p s = β * pc s * ucs s / uc) (hpr : 0 < ∑ s, p s * Fk s)
    (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ))
    (hω : 0 < ∑ s, pc s * (ucs s * (Fk s + 1 - δ)))
    (h114 : uc * H = β * ∑ s, pc s * ucs s * Hs s * (Fk s + 1 - δ)) :
    (0 ≤ (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ↔
        (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s) /
          ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) ≤ H) ∧
      ((∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s ≤ 0 ↔
        H ≤ (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s) /
          ∑ s, pc s * (ucs s * (Fk s + 1 - δ))) := by
  have h2 := eq_16_11_2 (δ := δ) huc hp hpr hna
  have h114' : uc * H = β * ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Hs s := by
    rw [h114]; congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  have h5 := eq_16_11_5 hβ hH hω h114'
  have e : ∑ s, pc s * ucs s * (Fk s + 1 - δ) = ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) :=
    Finset.sum_congr rfl fun s _ => by ring
  rw [e] at h2
  exact ⟨h2.1.trans h5.1, h2.2.trans h5.2⟩

/-- LS, (16.11.5), p. 687: the step needs `H(sᵗ) > 0`. With one successor state, `β = 1`,
`u_c = 1`, `ω = 2`, `H(sᵗ⁺¹) = −1` and `H(sᵗ) = −2` (16.11.4) holds and `u_c < βE_tω`, yet
`H < E_t[ωH]/E_tω`. -/
theorem ea_eq_16_11_5_needs_H_pos :
    let pc : Unit → ℝ := fun _ => 1
    let ω : Unit → ℝ := fun _ => 2
    let Hs : Unit → ℝ := fun _ => -1
    (1 : ℝ) * (-2) = 1 * ∑ s, pc s * ω s * Hs s ∧ (1 : ℝ) < 1 * ∑ s, pc s * ω s ∧
      ¬ ((∑ s, pc s * ω s * Hs s) / ∑ s, pc s * ω s ≤ -2) := by
  norm_num

/-- LS, p. 686: for `u(c, ℓ) = c^{1−σ}/(1 − σ) + v(ℓ)` (`u_c = c^{−σ}`, `u_ℓ = v'(ℓ)`), the
function `V` of (16.10.2) has `V_c = c^{−σ}[1 + Φ(1 − σ)]`, so `V_c/u_c = 1 + Φ(1 − σ)` is
constant (the `Λ` of Proposition 2). -/
theorem ea_crra_H {σ Φ x m : ℝ} {v v' : ℝ → ℝ} (hσ : σ ≠ 1) (hx : 0 < x) :
    HasDerivAt (fun y => prV (fun c l => c ^ (1 - σ) / (1 - σ) + v l) (fun c _ => c ^ (-σ))
        (fun _ l => v' l) Φ y m) (x ^ (-σ) * (1 + Φ * (1 - σ))) x ∧
      x ^ (-σ) * (1 + Φ * (1 - σ)) / x ^ (-σ) = 1 + Φ * (1 - σ) := by
  have hσ' : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  have hxσ : 0 < x ^ (-σ) := Real.rpow_pos_of_pos hx _
  refine ⟨?_, by field_simp⟩
  have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 1 - σ) (Or.inl hx.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl hx.ne')
  have h3 := ((h1.div_const (1 - σ)).add_const (v (1 - m))).add
    ((((h2.mul (hasDerivAt_id' x)).sub_const (v' (1 - m) * m))).const_mul Φ)
  unfold prV
  convert h3 using 1
  have e1 : x ^ (1 - σ - 1) = x ^ (-σ) := by congr 1; ring
  have e2 : x ^ (-σ - 1) = x ^ (-σ) / x := Real.rpow_sub_one hx.ne' _
  rw [e1, e2]
  field_simp
  ring

/-- LS, footnote 6, p. 685: if `f = F(·, 1, s)` is concave on `[0, ∞)` with `f(0) ≥ 0` and
`f(k̄(s)) = δk̄(s)`, `k̄(s) > 0`, then `f(k) ≤ δk` for all `k ≥ k̄(s)`. -/
theorem ea_capital_bound_concave {f : ℝ → ℝ} {δ kb : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (h0 : 0 ≤ f 0) (hkb : 0 < kb) (hfix : f kb = δ * kb) {k : ℝ} (hk : kb ≤ k) :
    f k ≤ δ * k := by
  have hk0 : 0 < k := lt_of_lt_of_le hkb hk
  have ha : 0 ≤ kb / k := by positivity
  have hb : 0 ≤ 1 - kb / k := by rw [sub_nonneg, div_le_one hk0]; exact hk
  have hc := hf.2 (Set.mem_Ici.2 hk0.le) (Set.mem_Ici.2 le_rfl) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero] at hc
  have e : kb / k * k = kb := by field_simp
  rw [e, hfix] at hc
  have : kb / k * f k ≤ δ * kb := by nlinarith
  have h2 : f k = k / kb * (kb / k * f k) := by field_simp
  rw [h2]
  calc k / kb * (kb / k * f k) ≤ k / kb * (δ * kb) := by
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ = δ * k := by field_simp

/-- LS, footnote 6, p. 685: `k̄` bounds the capital stock. If `F` is nondecreasing in `k` and
in `n`, `F(k, 1, s) ≤ δk` for `k ≥ k̄` (as `ea_capital_bound_concave` gives for
`k̄ ≥ k̄(s)`), `δ ≤ 1`, and the allocation is feasible with `c, g ≥ 0`, `n ≤ 1`, then `k ≤ k̄`
implies `k' ≤ k̄`. -/
theorem ea_capital_bound {F : ℝ → ℝ → ℝ} {δ kb k n c g k' : ℝ} (hδ : δ ≤ 1)
    (hmk : ∀ x y m, x ≤ y → F x m ≤ F y m) (hmn : ∀ x m m', m ≤ m' → F x m ≤ F x m')
    (hb : F kb 1 ≤ δ * kb) (hk : k ≤ kb) (hn : n ≤ 1) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hfeas : c + g + k' = F k n + (1 - δ) * k) : k' ≤ kb := by
  have h1 : F k n ≤ F kb 1 := (hmn k n 1 hn).trans (hmk k kb 1 hk)
  have h2 : (1 - δ) * k ≤ (1 - δ) * kb := mul_le_mul_of_nonneg_left hk (by linarith)
  linarith

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Proposition 2: the ex ante capital tax varies around zero (LS §16.11, pp. 685–688)

Ljungqvist and Sargent (LS), §16.11 and §16.11.1, following Zhu (1992). The stationary Ramsey
equilibrium is a Markov chain on the states `x = (s, k)` with transition weights
`Q x y = π(s'|s)` when `y = (s', k'(s, k))`, and the operator of (16.11.6) is
`ΓH(x) = ∑_y Q x y ω(y)H(y) / ∑_y Q x y ω(y)` (`zpGamma`), a weighted average with
`ΓH* = H*` for constants (`zp_gamma_const`).

Setting. The state space of the stationary equilibrium is a finite type `X`, the support of the
stationary distribution `P^∞` (weights `μ x > 0`, `∑ μ = 1`), and ergodicity is irreducibility
of the chain on it. On a finite support the minimum `H⁻` and maximum `H⁺` of (16.11.7) are
attained, the "regularity conditions" the book invokes. The book states the result for a
stationary ergodic process on `S × [0, k̄]`; the case of a continuum of recurrent states (where
essential extrema need not be attained) is not covered.

* The proof of §16.11.1: if `H ≥ ΓH` everywhere (16.11.8a), the minimum propagates to all
  successors and, by irreducibility, `H` is constant (16.11.8c) (`zp_min_step`,
  `zp_constant_of_le`); likewise for `H ≤ ΓH` (16.11.8b) via the maximum (`zp_constant_of_ge`).
* **Proposition 2** (a) and (b) (`proposition_2`), from the sign correspondence (16.11.6); and
  in terms of the economy's stationary primitives, with the correspondence derived from
  (16.11.2) and (16.11.4) (`proposition_2_econ`). With `H` constant (the CRRA-separable class,
  `ea_crra_H`), the ex ante tax is zero everywhere (`proposition_2_const`).
-/

namespace LS.OptimalTaxation

variable {X : Type*} [Fintype X]

/-- LS, (16.11.6), p. 687: `ΓH(x) = ∑_y Q(x, y)ω(y)H(y) / ∑_y Q(x, y)ω(y)`. -/
noncomputable def zpGamma (Q : X → X → ℝ) (ω H : X → ℝ) (x : X) : ℝ :=
  (∑ y, Q x y * ω y * H y) / ∑ y, Q x y * ω y

/-- LS, p. 688: `ΓH* = H*` for any constant `H*`. -/
theorem zp_gamma_const {Q : X → X → ℝ} {ω : X → ℝ} {x : X} (hpos : 0 < ∑ y, Q x y * ω y)
    (Λ : ℝ) : zpGamma Q ω (fun _ => Λ) x = Λ := by
  unfold zpGamma
  rw [← Finset.sum_mul]
  field_simp

/-- `Γ` is odd: `Γ(−H) = −ΓH`. -/
theorem zp_gamma_neg (Q : X → X → ℝ) (ω H : X → ℝ) (x : X) :
    zpGamma Q ω (fun y => -H y) x = -zpGamma Q ω H x := by
  unfold zpGamma
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- LS, p. 688: the minimum propagates. If `H ≥ m` everywhere, `H(x) = m` and `ΓH(x) ≤ H(x)`,
then `H(y) = m` at every successor `y` of `x` (`Q(x, y) > 0`). -/
theorem zp_min_step {Q : X → X → ℝ} {ω H : X → ℝ} {x : X} {m : ℝ} (hQ : ∀ y, 0 ≤ Q x y)
    (hω : ∀ y, 0 < ω y) (hpos : 0 < ∑ y, Q x y * ω y) (hmin : ∀ y, m ≤ H y) (hx : H x = m)
    (hle : zpGamma Q ω H x ≤ H x) : ∀ y, 0 < Q x y → H y = m := by
  have hsum : ∑ y, Q x y * ω y * (H y - m) ≤ 0 := by
    have e : ∑ y, Q x y * ω y * (H y - m) =
        (zpGamma Q ω H x - m) * ∑ y, Q x y * ω y := by
      unfold zpGamma
      rw [sub_mul, div_mul_cancel₀ _ hpos.ne', Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ Q x y * ω y * (H y - m) := fun y _ =>
    mul_nonneg (mul_nonneg (hQ y) (hω y).le) (by linarith [hmin y])
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum
    (Finset.sum_nonneg hnn))
  intro y hy
  have := hz y (Finset.mem_univ y)
  have hqw : Q x y * ω y ≠ 0 := (mul_pos hy (hω y)).ne'
  have := (mul_eq_zero.1 this).resolve_left hqw
  linarith

/-- LS, (16.11.8a) ⇒ (16.11.8c), p. 688: on an irreducible chain, if `H ≥ ΓH` everywhere then
`H` is constant (`H* = H⁻`). -/
theorem zp_constant_of_le [Nonempty X] {Q : X → X → ℝ} {ω H : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hle : ∀ x, zpGamma Q ω H x ≤ H x) : ∃ Λ, ∀ x, H x = Λ := by
  obtain ⟨x0, hx0⟩ := Finite.exists_min H
  refine ⟨H x0, fun y => ?_⟩
  induction hirr x0 y with
  | refl => rfl
  | tail _ hbc ih => exact zp_min_step (hQ _) hω (hpos _) hx0 ih (hle _) _ hbc

/-- LS, (16.11.8b) ⇒ (16.11.8c), p. 688: on an irreducible chain, if `H ≤ ΓH` everywhere then
`H` is constant (`H* = H⁺`), by the argument for the maximum. -/
theorem zp_constant_of_ge [Nonempty X] {Q : X → X → ℝ} {ω H : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hge : ∀ x, H x ≤ zpGamma Q ω H x) : ∃ Λ, ∀ x, H x = Λ := by
  obtain ⟨Λ, hΛ⟩ := zp_constant_of_le (H := fun y => -H y) hirr hQ hω hpos fun x => by
    rw [zp_gamma_neg]
    linarith [hge x]
  exact ⟨-Λ, fun x => by linarith [hΛ x]⟩

/-- With full-support weights summing to one, an event has probability one iff it holds at
every state. -/
theorem zp_prob_one {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) (p : X → Prop)
    [DecidablePred p] : ∑ x ∈ Finset.univ.filter p, μ x = 1 ↔ ∀ x, p x := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ p μ
  rw [hμ1] at hsplit
  constructor
  · intro h x
    by_contra hx
    have hpos : 0 < ∑ y ∈ Finset.univ.filter (fun y => ¬p y), μ y :=
      Finset.sum_pos (fun y _ => hμ y) ⟨x, by simp [hx]⟩
    linarith
  · intro h
    have : Finset.univ.filter (fun y => ¬p y) = ∅ := by
      ext x; simp [h x]
    rw [this, Finset.sum_empty] at hsplit
    linarith

/-- With full-support weights, an event has positive probability iff it holds at some state. -/
theorem zp_prob_pos {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (p : X → Prop) [DecidablePred p] :
    0 < ∑ x ∈ Finset.univ.filter p, μ x ↔ ∃ x, p x := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have : Finset.univ.filter p = ∅ := by ext x; simp [hne x]
    rw [this, Finset.sum_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨x, hx⟩
    exact Finset.sum_pos (fun y _ => hμ y) ⟨x, by simp [hx]⟩

/-- **Proposition 2** (LS, p. 686), on a finite irreducible stationary chain with full-support
stationary weights `μ` (`P^∞`): if the ex ante tax `τ̄` has the sign of `H − ΓH` (16.11.6), then
(a) either `P^∞(τ̄ = 0) = 1`, or `P^∞(τ̄ > 0) > 0` and `P^∞(τ̄ < 0) > 0`; and
(b) `P^∞(τ̄ = 0) = 1` iff `P^∞(H = Λ) = 1` for some constant `Λ`. -/
theorem proposition_2 {Q : X → X → ℝ} {ω H τ μ : X → ℝ}
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hsign : ∀ x, (0 ≤ τ x ↔ zpGamma Q ω H x ≤ H x) ∧ (τ x ≤ 0 ↔ H x ≤ zpGamma Q ω H x))
    (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) :
    (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ∨
        (0 < ∑ x ∈ Finset.univ.filter (fun x => 0 < τ x), μ x ∧
          0 < ∑ x ∈ Finset.univ.filter (fun x => τ x < 0), μ x)) ∧
      (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ↔
        ∃ Λ, ∑ x ∈ Finset.univ.filter (fun x => H x = Λ), μ x = 1) := by
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hμ1
  have hconst : ∀ Λ, (∀ x, H x = Λ) → ∀ x, τ x = 0 := by
    intro Λ hΛ x
    have hH : H = fun _ => Λ := funext hΛ
    have hg : zpGamma Q ω H x = H x := by rw [hH, zp_gamma_const (hpos x)]
    exact le_antisymm ((hsign x).2.2 hg.ge) ((hsign x).1.2 hg.le)
  have hb : (∀ x, τ x = 0) ↔ ∃ Λ, ∀ x, H x = Λ := by
    constructor
    · intro h
      exact zp_constant_of_le hirr hQ hω hpos fun x => (hsign x).1.1 (h x).ge
    · rintro ⟨Λ, hΛ⟩
      exact hconst Λ hΛ
  rw [zp_prob_one hμ hμ1, zp_prob_pos hμ, zp_prob_pos hμ]
  refine ⟨?_, ?_⟩
  · by_cases hall : ∀ x, τ x = 0
    · exact Or.inl hall
    · right
      by_contra hn
      apply hall
      rw [not_and_or] at hn
      rcases hn with h | h
      · push Not at h
        obtain ⟨Λ, hΛ⟩ := zp_constant_of_ge hirr hQ hω hpos fun x => (hsign x).2.1 (h x)
        exact hconst Λ hΛ
      · push Not at h
        obtain ⟨Λ, hΛ⟩ := zp_constant_of_le hirr hQ hω hpos fun x => (hsign x).1.1 (h x)
        exact hconst Λ hΛ
  · rw [hb]
    simp_rw [zp_prob_one hμ hμ1]

/-- **Proposition 2** (LS, p. 686) in terms of the stationary Ramsey equilibrium's primitives:
at every state `x`, `u_c(x) > 0`, `H(x) = V_c/u_c > 0`, `ω = u_c[F_k + 1 − δ] > 0`, the
stationary (16.11.4) `u_c(x)H(x) = β∑_y Q(x, y)ω(y)H(y)` holds, and the ex ante tax satisfies
the stationary (16.11.2): `τ̄(x) ≥ 0` iff `u_c(x) ≤ β∑_y Q(x, y)ω(y)`, `τ̄(x) ≤ 0` iff the
reverse. Then (a) and (b) of Proposition 2 hold. -/
theorem proposition_2_econ {β : ℝ} {Q : X → X → ℝ} {ω H τ μ uc : X → ℝ} (hβ : 0 < β)
    (hirr : ∀ x y, Relation.ReflTransGen (fun a b => 0 < Q a b) x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (hω : ∀ y, 0 < ω y) (hpos : ∀ x, 0 < ∑ y, Q x y * ω y)
    (hH : ∀ x, 0 < H x) (h114 : ∀ x, uc x * H x = β * ∑ y, Q x y * ω y * H y)
    (h112 : ∀ x, (0 ≤ τ x ↔ uc x ≤ β * ∑ y, Q x y * ω y) ∧
      (τ x ≤ 0 ↔ β * ∑ y, Q x y * ω y ≤ uc x))
    (hμ : ∀ x, 0 < μ x) (hμ1 : ∑ x, μ x = 1) :
    (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ∨
        (0 < ∑ x ∈ Finset.univ.filter (fun x => 0 < τ x), μ x ∧
          0 < ∑ x ∈ Finset.univ.filter (fun x => τ x < 0), μ x)) ∧
      (∑ x ∈ Finset.univ.filter (fun x => τ x = 0), μ x = 1 ↔
        ∃ Λ, ∑ x ∈ Finset.univ.filter (fun x => H x = Λ), μ x = 1) := by
  refine proposition_2 hirr hQ hω hpos (fun x => ?_) hμ hμ1
  have h5 := eq_16_11_5 (pc := Q x) (ω := ω) (Hs := H) hβ (hH x) (hpos x) (h114 x)
  exact ⟨(h112 x).1.trans h5.1, (h112 x).2.trans h5.2⟩

/-- LS, p. 686: when `V_c/u_c` is a constant `Λ` (for `u = c^{1−σ}/(1 − σ) + v(ℓ)`,
`Λ = 1 + Φ(1 − σ)`, `ea_crra_H`), `ΓH = H` and the ex ante capital tax is zero in every state. -/
theorem proposition_2_const {Q : X → X → ℝ} {ω H τ : X → ℝ} {Λ : ℝ}
    (hpos : ∀ x, 0 < ∑ y, Q x y * ω y) (hH : ∀ x, H x = Λ)
    (hsign : ∀ x, (0 ≤ τ x ↔ zpGamma Q ω H x ≤ H x) ∧ (τ x ≤ 0 ↔ H x ≤ zpGamma Q ω H x)) :
    ∀ x, τ x = 0 := by
  intro x
  have hH' : H = fun _ => Λ := funext hH
  have hg : zpGamma Q ω H x = H x := by rw [hH', zp_gamma_const (hpos x)]
  exact le_antisymm ((hsign x).2.2 hg.ge) ((hsign x).1.2 hg.le)

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A stochastic economy without capital (LS §16.12, pp. 689–696)

Ljungqvist and Sargent (LS), §16.12, the Lucas–Stokey (1983) economy: technology
`c_t + g_t = n_t` (16.12.1), wage one, the implementability condition (16.12.2). Histories are
those of §16.8 (`stNodeSum`, Miao's `POProb`); `luW β P h = βᵗπ_t(sᵗ)` is the discounted
probability of a node, and `luB0 b₀` is the initial debt `b₀` at the root and zero elsewhere, so
that the date-0 conditions (16.12.3c,d) are the date-`t` conditions (16.12.3a,b) with `c`
replaced by `c − b₀`.

* Eliminating the multiplier `θ_t` gives (16.12.4) and (16.12.5) (`eq_16_12_4`, `eq_16_12_5`).
  History independence: the allocation at `t ≥ 1` is a function of `g` alone, provided (16.12.4)
  has one root in `c` for each `g`, which the book takes for granted (`lu_history_independent`;
  an instance, `lu_log_unique`).
* (16.12.6) (`eq_16_12_6`), (16.12.7a,b) (`eq_16_12_7a`, `eq_16_12_7b`), footnote 8: the
  quadratic form is negative under strict concavity (`lu_fn8_square`, `lu_fn8`, `lu_fn8_le`).
* **(16.12.8)** on the event tree (`eq_16_12_8`); with `Φ = 0`, `u_c = u_ℓ = θ` (16.12.9), the
  labour tax is zero and the present value of `g` is `−b₀` (`eq_16_12_9`, `lu_phi_zero_tax`,
  `lu_phi_zero_pv`); with `b₀ = 0` and some `g > 0`, `Φ > 0` (`lu_phi_pos`).
* (16.12.10a) (`eq_16_12_10a`), the budget (16.12.11) (`eq_16_12_11`), and the finite Markov
  case: `I − βΠ` is invertible for a stochastic matrix `Π` and `β ∈ [0, 1)`, and (16.12.13) has
  the unique solution (16.12.14) (`lu_fixed_zero`, `lu_isUnit`, `eq_16_12_14`).
-/

namespace LS.OptimalTaxation

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- The discounted probability `βᵗπ_t(sᵗ)` of a node `sᵗ` (`t` is the length of the history). -/
noncomputable def luW (β : ℝ) (P : POProb S) (h : List S) : ℝ := β ^ h.length * P.pr h

/-- The initial debt seen at a node: `b₀` at the root `s⁰`, zero at every later node. -/
def luB0 (b0 : ℝ) : List S → ℝ
  | [] => b0
  | _ :: _ => 0

/-- **(16.12.4)** (LS, p. 690): eliminating `θ_t` from (16.12.3a,b), with `n = c + g` and
`ℓ = 1 − c − g` (`ucl` is the cross partial `u_{cℓ} = u_{ℓc}`). -/
theorem eq_16_12_4 {Φ θ uc ul ucc ucl ull c g : ℝ}
    (ha : (1 + Φ) * uc + Φ * (ucc * c - ucl * (c + g)) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * c - ull * (c + g)) + θ = 0) :
    (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull) := by
  linear_combination ha + hb

/-- **(16.12.5)** (LS, p. 691): eliminating `θ₀` from (16.12.3c,d). -/
theorem eq_16_12_5 {Φ θ uc ul ucc ucl ull c0 g0 b0 : ℝ}
    (hc : (1 + Φ) * uc + Φ * (ucc * c0 - ucl * (c0 + g0)) - θ - Φ * ucc * b0 = 0)
    (hd : -(1 + Φ) * ul - Φ * (ucl * c0 - ull * (c0 + g0)) + θ + Φ * ucl * b0 = 0) :
    (1 + Φ) * uc + Φ * (c0 * ucc - (c0 + g0) * ucl) - Φ * ucc * b0 =
      (1 + Φ) * ul + Φ * (c0 * ucl - (c0 + g0) * ull) - Φ * ucl * b0 := by
  linear_combination hc + hd

omit [Fintype S] in
/-- LS, p. 690: history independence. If the residual `D(c, g)` of (16.12.4) has at most one
root in `c` for each `g`, then two nodes after `t ≥ 1` with the same government purchases have
the same consumption and the same leisure `1 − c − g` (the book assumes the uniqueness). -/
theorem lu_history_independent {D : ℝ → ℝ → ℝ} (huniq : ∀ g c c', D c g = 0 → D c' g = 0 → c = c')
    {c g : List S → ℝ} (hD : ∀ s h, D (c (s :: h)) (g (s :: h)) = 0) {s s' : S} {h h' : List S}
    (hg : g (s :: h) = g (s' :: h')) :
    c (s :: h) = c (s' :: h') ∧ 1 - c (s :: h) - g (s :: h) = 1 - c (s' :: h') - g (s' :: h') := by
  have hc : c (s :: h) = c (s' :: h') := huniq _ _ _ (hD s h) (hg ▸ hD s' h')
  exact ⟨hc, by rw [hc, hg]⟩

/-- LS, p. 699: for `u = log c + κℓ` the residual of (16.12.4) is `1/c − (1 + Φ)κ` (see
`eq_16_13_1a`); it has at most one root in `c` (`c = 1/((1 + Φ)κ)`), so the uniqueness
hypothesis of `lu_history_independent` holds. -/
theorem lu_log_unique (Φ κ : ℝ) :
    ∀ g c c' : ℝ, (fun (c _ : ℝ) => 1 / c - (1 + Φ) * κ) c g = 0 →
      (fun (c _ : ℝ) => 1 / c - (1 + Φ) * κ) c' g = 0 → c = c' := by
  intro g c c' hc hc'
  have e1 : 1 / c = (1 + Φ) * κ := by simp only at hc; linarith
  have e2 : 1 / c' = (1 + Φ) * κ := by simp only at hc'; linarith
  have : c⁻¹ = c'⁻¹ := by rw [← one_div, ← one_div, e1, e2]
  simpa using this

/-- **(16.12.6)** (LS, p. 691): with (16.12.1) and (16.8.5a) at wage one,
`u_c c − u_ℓ n = u_c(τⁿn − g)`, node by node; summing gives (16.12.6) from (16.12.2). -/
theorem eq_16_12_6 {uc ul c n g τ : ℝ} (hf : c + g = n) (h5a : ul = uc * (1 - τ)) :
    uc * c - ul * n = uc * (τ * n - g) := by
  subst hf h5a
  ring

/-- **(16.12.7a)** (LS, p. 691): multiplying (16.12.3a) by `c` and (16.12.3b) by `n` and
adding. -/
theorem eq_16_12_7a {Φ θ uc ul ucc ucl ull c n : ℝ}
    (ha : (1 + Φ) * uc + Φ * (ucc * c - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * c - ull * n) + θ = 0) :
    (1 + Φ) * (c * uc - n * ul) + Φ * (c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull) -
      θ * (c - n) = 0 := by
  linear_combination c * ha + n * hb

/-- **(16.12.7b)** (LS, p. 691): multiplying (16.12.3c) by `c₀ − b₀` and (16.12.3d) by `n₀` and
adding. -/
theorem eq_16_12_7b {Φ θ uc ul ucc ucl ull c0 n0 b0 : ℝ}
    (hc : (1 + Φ) * uc + Φ * (ucc * c0 - ucl * n0) - θ - Φ * ucc * b0 = 0)
    (hd : -(1 + Φ) * ul - Φ * (ucl * c0 - ull * n0) + θ + Φ * ucl * b0 = 0) :
    (1 + Φ) * ((c0 - b0) * uc - n0 * ul) +
      Φ * ((c0 - b0) ^ 2 * ucc - 2 * n0 * (c0 - b0) * ucl + n0 ^ 2 * ull) -
      θ * (c0 - b0 - n0) = 0 := by
  linear_combination (c0 - b0) * hc + n0 * hd

/-- LS, footnote 8, p. 692: completing the square in the quadratic form of (16.12.7). -/
theorem lu_fn8_square {ucc ucl ull c n : ℝ} (h : ucc ≠ 0) :
    c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull =
      ucc * (c - ucl / ucc * n) ^ 2 + (ucc * ull - ucl ^ 2) / ucc * n ^ 2 := by
  field_simp
  ring

/-- LS, footnote 8, p. 692: for strictly concave `u` (`u_cc < 0`, `u_cc u_ℓℓ − u_cℓ² > 0`) the
quadratic form of (16.12.7) is nonpositive. -/
theorem lu_fn8_le {ucc ucl ull c n : ℝ} (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2) :
    c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull ≤ 0 := by
  rw [lu_fn8_square hcc.ne]
  have h1 : ucc * (c - ucl / ucc * n) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c - ucl / ucc * n)]
  have h2 : (ucc * ull - ucl ^ 2) / ucc * n ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_neg_of_pos_of_neg hdet hcc).le (sq_nonneg n)
  linarith

/-- LS, footnote 8, p. 692: under strict concavity the quadratic form of (16.12.7) is negative
at every `(c, n) ≠ 0`. -/
theorem lu_fn8 {ucc ucl ull c n : ℝ} (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2)
    (hcn : c ≠ 0 ∨ n ≠ 0) : c ^ 2 * ucc - 2 * n * c * ucl + n ^ 2 * ull < 0 := by
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hc : c ≠ 0 := by tauto
    have : 0 < c ^ 2 := by positivity
    nlinarith
  · rw [lu_fn8_square hcc.ne]
    have h1 : ucc * (c - ucl / ucc * n) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (c - ucl / ucc * n)]
    have h2 : (ucc * ull - ucl ^ 2) / ucc * n ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hdet hcc) (by positivity)
    linarith

/-- Node sums are monotone in the summand. -/
theorem lu_nodeSum_mono {G K : List S → ℝ} (hGK : ∀ h, G h ≤ K h) (t : ℕ) (h : List S) :
    stNodeSum G h t ≤ stNodeSum K h t := by
  induction t generalizing h with
  | zero => exact hGK h
  | succ t ih => exact Finset.sum_le_sum fun s _ => ih (s :: h)

/-- The node sum of the zero function vanishes. -/
theorem lu_nodeSum_zero (t : ℕ) (h : List S) : stNodeSum (fun _ => (0 : ℝ)) h t = 0 :=
  st_nodeSum_eq_zero fun _ _ => rfl

/-- A nonnegative summand's node sum dominates its value at any date-`t` descendant. -/
theorem lu_le_nodeSum {G : List S → ℝ} (hG : ∀ h, 0 ≤ G h) (l : List S) :
    ∀ h, G (l ++ h) ≤ stNodeSum G h l.length := by
  induction l using List.reverseRecOn with
  | nil => intro h; simp [stNodeSum]
  | append_singleton l s ih =>
    intro h
    have hnn : ∀ s', 0 ≤ stNodeSum G (s' :: h) l.length := fun s' => by
      simpa [lu_nodeSum_zero] using lu_nodeSum_mono hG l.length (s' :: h)
    rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
    calc G (l ++ s :: h) ≤ stNodeSum G (s :: h) l.length := ih (s :: h)
      _ ≤ ∑ s', stNodeSum G (s' :: h) l.length :=
        Finset.single_le_sum (fun s' _ => hnn s') (Finset.mem_univ s)

/-- **(16.12.8)** (LS, p. 692): on the event tree, if the first-order conditions (16.12.3) hold
at every node (at the root with `c₀ − b₀`), the allocation is feasible (16.12.1) and satisfies
the implementability condition (16.12.2), then `ΦQ + ∑ βᵗπ_tθ_t g_t + θ₀b₀ = 0`, where `Q` is the
discounted sum of the quadratic forms of (16.12.7). -/
theorem eq_16_12_8 {β Φ b0 Q G : ℝ} {P : POProb S} {c n g θ uc ul ucc ucl ull : List S → ℝ}
    (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 b0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 b0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0))
    (hQ : HasSum (fun t => stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t) Q)
    (hG : HasSum (fun t => stNodeSum (fun h => luW β P h * θ h * g h) [] t) G) :
    Φ * Q + G + θ [] * b0 = 0 := by
  have node : ∀ h, (1 + Φ) * (luW β P h * (uc h * c h - ul h * n h)) +
      Φ * (luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) + luW β P h * θ h * g h =
      luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h := by
    intro h
    have e := eq_16_12_7a (ha h) (hb h)
    linear_combination (luW β P h) * e + luW β P h * θ h * hfeas h
  have hseq : ∀ t, (1 + Φ) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t +
      Φ * stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t +
      stNodeSum (fun h => luW β P h * θ h * g h) [] t =
      stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] t := by
    intro t
    rw [← st_nodeSum_congr node, st_nodeSum_add, st_nodeSum_add, st_nodeSum_const_mul,
      st_nodeSum_const_mul]
  have hR : HasSum (fun t => stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) *
      luB0 b0 h) [] t) (((1 + Φ) * uc [] - θ []) * b0) := by
    have h0 : stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] 0 =
        ((1 + Φ) * uc [] - θ []) * b0 := by
      simp [stNodeSum, luW, luB0, P.root]
    rw [← h0]
    refine hasSum_single 0 fun t ht => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    refine st_nodeSum_eq_zero fun l hl => ?_
    cases l with
    | nil => simp at hl
    | cons a l => simp [luB0]
  have hsum := ((hImpl.mul_left (1 + Φ)).add (hQ.mul_left Φ)).add hG
  have hfun : (fun t => (1 + Φ) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h))
      [] t + Φ * stNodeSum (fun h => luW β P h * ((c h - luB0 b0 h) ^ 2 * ucc h -
        2 * n h * (c h - luB0 b0 h) * ucl h + n h ^ 2 * ull h)) [] t +
      stNodeSum (fun h => luW β P h * θ h * g h) [] t) =
      fun t => stNodeSum (fun h => luW β P h * ((1 + Φ) * uc h - θ h) * luB0 b0 h) [] t :=
    funext hseq
  rw [hfun] at hsum
  have := hsum.unique hR
  linear_combination this

/-- **(16.12.9)** (LS, p. 692): with `Φ = 0`, the first-order conditions (16.12.3) give
`u_c = u_ℓ = θ` at every node. -/
theorem eq_16_12_9 {Φ θ uc ul ucc ucl ull x n : ℝ} (hΦ : Φ = 0)
    (ha : (1 + Φ) * uc + Φ * (ucc * x - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * x - ull * n) + θ = 0) : uc = θ ∧ ul = θ := by
  subst hΦ
  constructor <;> linarith

/-- LS, p. 693: when `u_c = u_ℓ ≠ 0`, (16.8.5a) at wage one gives `τⁿ = 0`. -/
theorem lu_phi_zero_tax {uc ul τ : ℝ} (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ)) (he : uc = ul) :
    τ = 0 := by
  have : uc * τ = 0 := by linear_combination he + h5a
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h huc
  · exact h

/-- LS, p. 693: with `Φ = 0`, the present value of government purchases equals the government's
initial claims, `∑ q_t⁰ g_t = −b₀` with `q_t⁰ = βᵗπ_t u_c/u_c(s⁰)` (16.8.8). -/
theorem lu_phi_zero_pv {β b0 : ℝ} {P : POProb S} {c n g θ uc ul : List S → ℝ}
    (hfeas : ∀ h, c h + g h = n h) (hu : ∀ h, uc h = θ h ∧ ul h = θ h) (huc : uc [] ≠ 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0)) :
    HasSum (fun t => stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t) (-b0) := by
  have node : ∀ h, luW β P h * uc h / uc [] * g h =
      (-1 / uc []) * (luW β P h * (uc h * c h - ul h * n h)) := by
    intro h
    rw [← hfeas h, (hu h).1, (hu h).2]
    field_simp
    ring
  have hfun : (fun t => stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t) =
      fun t => (-1 / uc []) * stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t :=
    funext fun t => by rw [st_nodeSum_congr node, st_nodeSum_const_mul]
  rw [hfun]
  convert hImpl.mul_left (-1 / uc []) using 1
  field_simp

/-- LS, p. 693: with `b₀ = 0`, positive multipliers `θ`, nonnegative purchases that are positive
at some node of positive probability, and strictly concave `u`, (16.12.8) forces `Φ > 0`. -/
theorem lu_phi_pos {β Φ Q G : ℝ} {P : POProb S} {c n g θ uc ul ucc ucl ull : List S → ℝ}
    (hβ : 0 < β) (hθ : ∀ h, 0 < θ h) (hg : ∀ h, 0 ≤ g h) {h0 : List S} (hg0 : 0 < g h0)
    (hp0 : 0 < P.pr h0) (hconc : ∀ h, ucc h < 0 ∧ 0 < ucc h * ull h - ucl h ^ 2)
    (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * 0))
    (hQ : HasSum (fun t => stNodeSum (fun h => luW β P h * ((c h - luB0 0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 0 h) * ucl h + n h ^ 2 * ull h)) [] t) Q)
    (hG : HasSum (fun t => stNodeSum (fun h => luW β P h * θ h * g h) [] t) G) : 0 < Φ := by
  have h8 := eq_16_12_8 hfeas ha hb hImpl hQ hG
  have hw : ∀ h, 0 ≤ luW β P h := fun h => mul_nonneg (pow_nonneg hβ.le _) (P.nonneg h)
  have hQle : Q ≤ 0 := by
    refine hQ.nonpos fun t => ?_
    have := lu_nodeSum_mono (G := fun h => luW β P h * ((c h - luB0 0 h) ^ 2 * ucc h -
      2 * n h * (c h - luB0 0 h) * ucl h + n h ^ 2 * ull h)) (K := fun _ => 0)
      (fun h => mul_nonpos_of_nonneg_of_nonpos (hw h) (lu_fn8_le (hconc h).1 (hconc h).2)) t []
    rwa [lu_nodeSum_zero] at this
  have hGnn : ∀ h, 0 ≤ luW β P h * θ h * g h := fun h =>
    mul_nonneg (mul_nonneg (hw h) (hθ h).le) (hg h)
  have hGpos : 0 < G := by
    have h1 := lu_le_nodeSum hGnn h0 []
    rw [List.append_nil] at h1
    have h2 := le_hasSum hG h0.length fun t _ => by
      simpa [lu_nodeSum_zero] using lu_nodeSum_mono hGnn t []
    have h3 : 0 < luW β P h0 * θ h0 * g h0 :=
      mul_pos (mul_pos (mul_pos (pow_pos hβ _) hp0) (hθ h0)) hg0
    linarith
  rcases le_or_gt Φ 0 with hc | hc
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) (neg_nonneg.2 hQle)]
  · exact hc

/-- **(16.12.10a)** (LS, p. 694): the labour tax recovered from the allocation,
`1 − τⁿ = u_ℓ/u_c`. -/
theorem eq_16_12_10a {uc ul τ : ℝ} (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ)) :
    1 - τ = ul / uc := by
  rw [h5a]
  field_simp

/-- **(16.12.11)** (LS, p. 694): the household budget at a node, `c + ∑ p b' = (1 − τⁿ)n + b`,
with the prices (16.12.10b) `p(s) = βπ(s|sᵗ)u_c(s)/u_c`, `c = n − g` and (16.8.5a), becomes
`u_c(n − g) + β∑ π u_c' b' − u_ℓ n = u_c b`. -/
theorem eq_16_12_11 {β uc ul c n g τ b : ℝ} {pc ucs bs p : S → ℝ} (huc : uc ≠ 0)
    (hbud : c + ∑ s, p s * bs s = (1 - τ) * n + b) (hfeas : c + g = n)
    (hp : ∀ s, p s = β * pc s * ucs s / uc) (h5a : ul = uc * (1 - τ)) :
    uc * (n - g) + β * ∑ s, pc s * (ucs s * bs s) - ul * n = uc * b := by
  have e : uc * ∑ s, p s * bs s = β * ∑ s, pc s * (ucs s * bs s) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hp]
    field_simp
  linear_combination uc * hbud - e - uc * hfeas - n * h5a

/-- LS, p. 695, footnote 10: for a stochastic matrix `Π` and `0 ≤ β < 1`, the only solution of
`y = βΠy` is `y = 0` (the sup-norm argument). -/
theorem lu_fixed_zero {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) {y : S → ℝ}
    (hy : (β • Pm).mulVec y = y) : y = 0 := by
  funext i
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|)
    ⟨i, Finset.mem_univ i⟩
  have e : y i0 = β * ∑ j, Pm i0 j * y j := by
    rw [← congrFun hy i0]
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hb : |∑ j, Pm i0 j * y j| ≤ |y i0| := by
    calc |∑ j, Pm i0 j * y j| ≤ ∑ j, |Pm i0 j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, Pm i0 j * |y j| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hP0 i0 j)]
      _ ≤ ∑ j, Pm i0 j * |y i0| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi0 j (Finset.mem_univ j))
          (hP0 i0 j)
      _ = |y i0| := by rw [← Finset.sum_mul, hP1, one_mul]
  have h1 : |y i0| ≤ β * |y i0| := by
    calc |y i0| = β * |∑ j, Pm i0 j * y j| := by rw [e, abs_mul, abs_of_nonneg hβ0]
      _ ≤ β * |y i0| := mul_le_mul_of_nonneg_left hb hβ0
  have h2 : |y i0| ≤ 0 := by nlinarith [abs_nonneg (y i0)]
  have h3 : |y i| ≤ 0 := (hi0 i (Finset.mem_univ i)).trans h2
  simpa using abs_nonpos_iff.1 h3

variable [DecidableEq S]

/-- LS, p. 695, footnote 10: `I − βΠ` is invertible (the resolvent exists). -/
theorem lu_isUnit {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) : IsUnit (1 - β • Pm) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h : (β • Pm).mulVec (x - y) = x - y := by
    have : (1 - β • Pm).mulVec (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this.symm
  exact sub_eq_zero.1 (lu_fixed_zero hβ0 hβ1 hP0 hP1 h)

/-- **(16.12.13)–(16.12.14)** (LS, p. 695): with `v = u_c(n − g) − u_ℓn`, the linear system
(16.12.13) `v + βΠx = x` holds iff `x = (I − βΠ)⁻¹v`; debt is then `b = x/u_c` (16.12.15). -/
theorem eq_16_12_14 {β : ℝ} {Pm : Matrix S S ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hP0 : ∀ i j, 0 ≤ Pm i j) (hP1 : ∀ i, ∑ j, Pm i j = 1) (v x : S → ℝ) :
    v + (β • Pm).mulVec x = x ↔ x = (1 - β • Pm)⁻¹.mulVec v := by
  have hdet : IsUnit (1 - β • Pm).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (lu_isUnit hβ0 hβ1 hP0 hP1)
  constructor
  · intro h
    have hA : (1 - β • Pm).mulVec x = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add h.symm
    rw [← hA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h
    have hA : (1 - β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hA
    rw [h]
    calc v + (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) =
        ((1 - β • Pm)⁻¹.mulVec v - (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v)) +
          (β • Pm).mulVec ((1 - β • Pm)⁻¹.mulVec v) := by rw [hA]
      _ = (1 - β • Pm)⁻¹.mulVec v := sub_add_cancel _ _

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Labour tax smoothing and lessons for debt policy (LS §16.13–§16.14, pp. 697–704)

Ljungqvist and Sargent (LS), §16.13 (examples of Lucas and Stokey, 1983) and §16.14.

* Example 1 (`g` constant): the allocation and the tax are the same at every node and the budget
  is balanced each period (`sm_ex1_constant`, `sm_ex1_tax`, `sm_ex1_balanced`).
* Example 2 (`g_t = 0` for `t ≠ T`): tax revenue is positive away from `T`
  (`sm_ex2_revenue`); the government accumulates assets before `T`, `b_t < b_{t−1} < 0`
  (`sm_ex2_debt`), and after `T` it rolls over a constant debt whose interest equals the tax
  revenue (`sm_ex2_rollover`).
* §16.13.4: with `u = log c + κℓ`, (16.12.4)–(16.12.5) become (16.13.1a,b) (`eq_16_13_1a`,
  `eq_16_13_1b`); `c₀ > c` iff `b₀ > 0` (`sm_c0_vs_c`), the period-0 tax is lower and the
  period-0 bond price higher (`sm_tax_order`, `sm_price_order`). The time inconsistency of the
  Ramsey plan (the "key outcome" of §16.12.3) at the level of first-order conditions: the
  constant continuation allocation satisfies a time-`t` Ramsey planner's conditions only if the
  debt it inherits is zero (`sm_time_inconsistent`).
* §16.14: repeated substitution of the budgets (`sm_forward`, `sm_forward_tendsto`), the weighted
  budget (`sm_weighted_budget`) and **(16.14.1)** (`eq_16_14_1`); with Markov purchases the
  conditional sums depend on the current state only (`sm_markov_nodeSum`) and so does the debt
  (`eq_16_14_1_markov`); (16.14.2) and (16.14.3) with capital (`eq_16_14_2`, `eq_16_14_3`).
-/

namespace LS.OptimalTaxation

open Filter Topology Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- LS, §16.13.1, p. 697: with `g_t = g` at every node and `b₀ = 0`, the conditions (16.12.4)
(and (16.12.5), which coincide when `b₀ = 0`) are the same at every node, so the allocation is
constant if their residual has one root in `c`. -/
theorem sm_ex1_constant {D : ℝ → ℝ → ℝ} (huniq : ∀ g c c', D c g = 0 → D c' g = 0 → c = c')
    {g : ℝ} {c : List S → ℝ} (hD : ∀ h, D (c h) g = 0) (h h' : List S) : c h = c h' :=
  huniq _ _ _ (hD h) (hD h')

omit [Fintype S] in
/-- LS, §16.13.1, p. 697: a constant allocation is implemented by a constant tax, by (16.12.10a)
`1 − τⁿ = u_ℓ/u_c` with the marginal utilities functions of the allocation. -/
theorem sm_ex1_tax {Uc Ul : ℝ → ℝ} {c τ : List S → ℝ} (huc : ∀ h, Uc (c h) ≠ 0)
    (h5a : ∀ h, Ul (c h) = Uc (c h) * (1 - τ h)) (hc : ∀ h h', c h = c h') (h h' : List S) :
    τ h = τ h' := by
  have e1 := eq_16_12_10a (huc h) (h5a h)
  have e2 := eq_16_12_10a (huc h') (h5a h')
  rw [hc h h'] at e1
  linarith

/-- LS, §16.13.1, p. 697: with a constant allocation and tax, the period surplus `d = τⁿn − g`
is constant; with `b₀ = 0` the present-value condition (16.12.6) `∑ βᵗu_c d = 0` forces `d = 0`:
the budget is balanced each period. -/
theorem sm_ex1_balanced {β uc d : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (huc : uc ≠ 0)
    (h : HasSum (fun t : ℕ => β ^ t * (uc * d)) 0) : d = 0 := by
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (uc * d)
  have e := hg.unique h
  have h1 : (1 - β)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  rcases mul_eq_zero.1 e with h2 | h2
  · exact absurd h2 h1
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 huc
    · exact h3

/-- LS, §16.13.2, p. 697: in a period with `g = 0` (so `c = n`), if `Φ > 0`, `u` is strictly
concave, `u_c > 0`, `n > 0` and (16.12.3a,b) hold, then tax revenue is positive:
`0 < c − (u_ℓ/u_c)n = τⁿn`. -/
theorem sm_ex2_revenue {Φ θ uc ul ucc ucl ull n τ : ℝ} (hΦ : 0 < Φ) (huc : 0 < uc) (hn : 0 < n)
    (hcc : ucc < 0) (hdet : 0 < ucc * ull - ucl ^ 2) (h5a : ul = uc * (1 - τ))
    (ha : (1 + Φ) * uc + Φ * (ucc * n - ucl * n) - θ = 0)
    (hb : -(1 + Φ) * ul - Φ * (ucl * n - ull * n) + θ = 0) : 0 < τ * n := by
  have e := eq_16_12_7a ha hb
  have hq := lu_fn8 (c := n) (n := n) hcc hdet (Or.inr hn.ne')
  have h1 : 0 < n * uc - n * ul := by nlinarith
  rw [h5a] at h1
  have h2 : 0 < uc * (τ * n) := by linarith
  exact pos_of_mul_pos_right h2 huc.le

/-- LS, §16.13.2, p. 698: before `T` the allocation is constant, the one-period bond price is
`β` and revenue `r = τ̂ⁿn̂ > 0`; the budgets `b_t = r + βb_{t+1}` with `b₀ = 0` give
`b_{t+1} < b_t` and `b_{t+1} < 0`: the government runs surpluses and accumulates assets. -/
theorem sm_ex2_debt {β r : ℝ} {N : ℕ} {b : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hr : 0 < r)
    (hb0 : b 0 = 0) (hrec : ∀ t < N, b t = r + β * b (t + 1)) :
    ∀ t < N, b (t + 1) < b t ∧ b (t + 1) < 0 := by
  intro t
  induction t with
  | zero =>
    intro hN
    have e := hrec 0 hN
    rw [hb0] at e
    have h1 : β * b 1 < 0 := by linarith
    have h2 : b 1 < 0 := neg_of_mul_neg_right h1 hβ0.le
    exact ⟨by rw [hb0]; exact h2, h2⟩
  | succ t ih =>
    intro hN
    have hneg := (ih (by omega)).2
    have e := hrec (t + 1) hN
    have h1 : β * (b (t + 1 + 1) - b (t + 1)) < 0 := by nlinarith
    have h2 := neg_of_mul_neg_right h1 hβ0.le
    exact ⟨by linarith, by linarith⟩

/-- LS, §16.13.2, p. 698: after `T` the government rolls over a constant debt `b = r + βb`;
its interest payments `(1 − β)b` (`(R − 1)b/R` with `R = β⁻¹`) equal the tax revenue `r`, and
the debt is positive when `r > 0`. -/
theorem sm_ex2_rollover {β r b : ℝ} (hβ1 : β < 1) (hr : 0 < r) (h : b = r + β * b) :
    (1 - β) * b = r ∧ 0 < b := by
  have e : (1 - β) * b = r := by linarith
  refine ⟨e, ?_⟩
  have := e ▸ hr
  exact pos_of_mul_pos_right this (by linarith)

/-- **(16.13.1a)** (LS, p. 699): for `u = log c + κℓ` (`u_c = 1/c`, `u_cc = −1/c²`, `u_ℓ = κ`,
`u_cℓ = u_ℓℓ = 0`), condition (16.12.4) is `1/c = (1 + Φ)κ`. -/
theorem eq_16_13_1a {Φ κ c g : ℝ} (hc : c ≠ 0) :
    (1 + Φ) * (1 / c) + Φ * (c * (-1 / c ^ 2) - (c + g) * 0) =
        (1 + Φ) * κ + Φ * (c * 0 - (c + g) * 0) ↔ 1 / c = (1 + Φ) * κ := by
  have e : (1 + Φ) * (1 / c) + Φ * (c * (-1 / c ^ 2) - (c + g) * 0) = 1 / c := by
    field_simp
    ring
  rw [e]
  simp

/-- **(16.13.1b)** (LS, p. 699): for `u = log c + κℓ`, condition (16.12.5) is
`1/c₀ + Φb₀/c₀² = (1 + Φ)κ`. -/
theorem eq_16_13_1b {Φ κ c0 g0 b0 : ℝ} (hc : c0 ≠ 0) :
    (1 + Φ) * (1 / c0) + Φ * (c0 * (-1 / c0 ^ 2) - (c0 + g0) * 0) - Φ * (-1 / c0 ^ 2) * b0 =
        (1 + Φ) * κ + Φ * (c0 * 0 - (c0 + g0) * 0) - Φ * 0 * b0 ↔
      1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ := by
  have e : (1 + Φ) * (1 / c0) + Φ * (c0 * (-1 / c0 ^ 2) - (c0 + g0) * 0) -
      Φ * (-1 / c0 ^ 2) * b0 = 1 / c0 + Φ * b0 / c0 ^ 2 := by
    field_simp
    ring
  rw [e]
  simp

/-- LS, p. 699: from (16.13.1a,b) with `Φ > 0`: `c₀ > c` iff `b₀ > 0`, and `c₀ < c` iff
`b₀ < 0`. -/
theorem sm_c0_vs_c {Φ κ c c0 b0 : ℝ} (hΦ : 0 < Φ) (hc : 0 < c) (hc0 : 0 < c0)
    (h1a : 1 / c = (1 + Φ) * κ) (h1b : 1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ) :
    (c < c0 ↔ 0 < b0) ∧ (c0 < c ↔ b0 < 0) := by
  have key : 1 / c - 1 / c0 = Φ * b0 / c0 ^ 2 := by linarith
  have hsq : 0 < c0 ^ 2 := by positivity
  constructor
  · rw [← one_div_lt_one_div hc0 hc, ← sub_pos, key, div_pos_iff_of_pos_right hsq,
      mul_pos_iff_of_pos_left hΦ]
  · rw [← one_div_lt_one_div hc hc0, ← sub_neg, key, div_lt_iff₀ hsq, zero_mul]
    constructor <;> intro h <;> nlinarith

/-- LS, p. 699: by (16.12.10a), `1 − τⁿ = u_ℓ/u_c = κc`; so `τ₀ⁿ < τⁿ` iff `c < c₀`. -/
theorem sm_tax_order {κ c c0 τ τ0 : ℝ} (hκ : 0 < κ) (h : 1 - τ = κ * c) (h0 : 1 - τ0 = κ * c0) :
    τ0 < τ ↔ c < c0 := by
  constructor
  · intro hlt
    nlinarith
  · intro hlt
    nlinarith

/-- LS, p. 700: by (16.12.10b) the period-0 bond price is `p₀ = βu_c(c)/u_c(c₀) = βc₀/c`, which
exceeds the later price `p = β` iff `c < c₀`. -/
theorem sm_price_order {β c c0 : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    β < β * (1 / c) / (1 / c0) ↔ c < c0 := by
  have e : β * (1 / c) / (1 / c0) = β * c0 / c := by
    rcases eq_or_ne c0 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [e, lt_div_iff₀ hc]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- LS, §16.12.3, p. 696, the "key outcome", at the level of first-order conditions (example
of §16.13.4): a time-`t` Ramsey planner who inherits debt `b` has, by (16.13.1a,b), a
multiplier `Φ' > 0` with `1/c_{t+j} = (1 + Φ')κ` for `j ≥ 1` and `1/c_t + Φ'b/c_t² = (1 + Φ')κ`.
The continuation of the time-0 plan is a constant `c`; it can satisfy both conditions only if
`b = 0`. So with nonzero inherited debt the continuation is not a time-`t` Ramsey plan. -/
theorem sm_time_inconsistent {κ c b : ℝ} (hc : c ≠ 0)
    (h : ∃ Φ', 0 < Φ' ∧ 1 / c = (1 + Φ') * κ ∧ 1 / c + Φ' * b / c ^ 2 = (1 + Φ') * κ) :
    b = 0 := by
  obtain ⟨Φ', hΦ', h1, h2⟩ := h
  have e : Φ' * b / c ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 ((div_eq_zero_iff).1 e |>.resolve_right (by positivity)) with h3 | h3
  · exact absurd h3 hΦ'.ne'
  · exact h3

/-- LS, §16.14 (and §16.15): repeated substitution of a forward recursion
`X(sᵗ) = Z(sᵗ) + ∑_{s} X(s, sᵗ)` on the event tree:
`X(sᵗ) = ∑_{j<J} ∑_{date t+j} Z + ∑_{date t+J} X`. -/
theorem sm_forward {X Z : List S → ℝ} (hrec : ∀ h, X h = Z h + ∑ s, X (s :: h)) (J : ℕ)
    (h : List S) : X h = ∑ j ∈ Finset.range J, stNodeSum Z h j + stNodeSum X h J := by
  induction J with
  | zero => simp [stNodeSum]
  | succ J ih =>
    rw [ih, Finset.sum_range_succ, st_nodeSum_congr hrec J h, st_nodeSum_add, st_nodeSum_succ]
    ring

/-- LS, §16.14: if the date-`t+J` remainder vanishes (the transversality/debt-limit condition),
`X(sᵗ)` is the limit of the forward sums. -/
theorem sm_forward_tendsto {X Z : List S → ℝ} (hrec : ∀ h, X h = Z h + ∑ s, X (s :: h))
    (h : List S) (htvc : Tendsto (fun J => stNodeSum X h J) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum Z h j) atTop (𝓝 (X h)) := by
  have e : (fun J => ∑ j ∈ Finset.range J, stNodeSum Z h j) =
      fun J => X h - stNodeSum X h J := funext fun J => by rw [sm_forward hrec J h]; ring
  rw [e]
  simpa using (tendsto_const_nhds (x := X h)).sub htvc

/-- LS, (16.14.1), p. 702: the budget `b = (τⁿn − g) + ∑ p b'` at a node with
`p(s) = βπ(s|sᵗ)u_c(s)/u_c`, multiplied by `βᵗπ_t u_c`, is the forward recursion of
`sm_forward` for `X = βᵗπ_t u_c b`. -/
theorem sm_weighted_budget {β : ℝ} {P : POProb S} {uc b d p : List S → ℝ} {h : List S}
    (hP : P.pr h ≠ 0) (huc : uc h ≠ 0)
    (hp : ∀ s, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hbud : b h = d h + ∑ s, p (s :: h) * b (s :: h)) :
    β ^ h.length * P.pr h * uc h * b h = β ^ h.length * P.pr h * uc h * d h +
      ∑ s, β ^ (s :: h).length * P.pr (s :: h) * uc (s :: h) * b (s :: h) := by
  rw [hbud, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hp, List.length_cons, pow_succ]
  field_simp

/-- **(16.14.1)** (LS, p. 702): with state-contingent debt, the debt at `sᵗ` times `βᵗπ_t u_c` is
the limit of the discounted surpluses `(1 − u_ℓ/u_c)(c + g) − g` (by (16.12.1) and (16.8.5a)),
weighted by `βʲπ u_c`, given the budgets and a vanishing remainder. -/
theorem eq_16_14_1 {β : ℝ} {P : POProb S} {c n g τ uc ul b p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0) (hfeas : ∀ h, c h + g h = n h)
    (h5a : ∀ h, ul h = uc h * (1 - τ h))
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hbud : ∀ h, b h = (τ h * n h - g h) + ∑ s, p (s :: h) * b (s :: h)) (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h') h J)
      atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum (fun h' => β ^ h'.length * P.pr h' *
      uc h' * ((1 - ul h' / uc h') * (c h' + g h') - g h')) h j) atTop
      (𝓝 (β ^ h.length * P.pr h * uc h * b h)) := by
  have hsur : ∀ h', τ h' * n h' - g h' = (1 - ul h' / uc h') * (c h' + g h') - g h' := by
    intro h'
    rw [h5a, hfeas]
    field_simp [huc h']
    ring
  refine sm_forward_tendsto (X := fun h' => β ^ h'.length * P.pr h' * uc h' * b h') ?_ h htvc
  intro h'
  have := sm_weighted_budget (d := fun h => τ h * n h - g h) (hP h') (huc h') (fun s => hp s h')
    (hbud h')
  simpa only [hsur] using this

variable [DecidableEq S]

/-- LS, p. 702: with Markov shocks, `π_{t+1}(s, sᵗ) = π_t(sᵗ)Π(s_t, s)` (the current state of a
history `h` is `h.headD s₀`), the discounted node sums of a function of the state are
`β^{t+j}π_t(sᵗ)(Πʲf)(s_t)`: they depend on the history only through `π_t` and `s_t`. -/
theorem sm_markov_nodeSum {β : ℝ} {P : POProb S} {Pm : Matrix S S ℝ} {s0 : S}
    (hP : ∀ s h, P.pr (s :: h) = P.pr h * Pm (h.headD s0) s) (f : S → ℝ) (j : ℕ) (h : List S) :
    stNodeSum (fun h' => β ^ h'.length * P.pr h' * f (h'.headD s0)) h j =
      β ^ (h.length + j) * P.pr h * ((Pm ^ j).mulVec f) (h.headD s0) := by
  induction j generalizing h with
  | zero => simp [stNodeSum]
  | succ j ih =>
    simp only [stNodeSum]
    simp_rw [ih, hP, List.length_cons, List.headD_cons]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show h.length + 1 + j = h.length + (j + 1) by ring]
    ring_nf

omit [DecidableEq S] in
/-- **(16.14.1)**, Markov case (LS, p. 702): if `g` (hence the allocation, `u_c` and the
surplus) is a function of a Markov state, the beginning-of-period debt is a function of the
current state only: two histories with the same current state carry the same debt. Here
`v = u_c z` is the weighted surplus and `hPV` is (16.14.1) (`eq_16_14_1`). -/
theorem eq_16_14_1_markov {β : ℝ} {P : POProb S} {Pm : Matrix S S ℝ} {s0 : S} {v ucs : S → ℝ}
    {b : List S → ℝ} (hβ : 0 < β) (hP : ∀ s h, P.pr (s :: h) = P.pr h * Pm (h.headD s0) s)
    (hpos : ∀ h, 0 < P.pr h) (huc : ∀ s, ucs s ≠ 0)
    (hPV : ∀ h, Tendsto (fun J => ∑ j ∈ Finset.range J, stNodeSum
      (fun h' => β ^ h'.length * P.pr h' * v (h'.headD s0)) h j) atTop
      (𝓝 (β ^ h.length * P.pr h * ucs (h.headD s0) * b h)))
    {h h' : List S} (hs : h.headD s0 = h'.headD s0) : b h = b h' := by
  classical
  have red : ∀ k : List S, Tendsto (fun J => ∑ j ∈ Finset.range J,
      β ^ j * ((Pm ^ j).mulVec v) (k.headD s0)) atTop (𝓝 (ucs (k.headD s0) * b k)) := by
    intro k
    have hpk : P.pr k ≠ 0 := (hpos k).ne'
    have hβk : β ^ k.length ≠ 0 := (pow_pos hβ _).ne'
    have e : (fun J => ∑ j ∈ Finset.range J, stNodeSum
        (fun h' => β ^ h'.length * P.pr h' * v (h'.headD s0)) k j) =
        fun J => (β ^ k.length * P.pr k) * ∑ j ∈ Finset.range J,
          β ^ j * ((Pm ^ j).mulVec v) (k.headD s0) := by
      funext J
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sm_markov_nodeSum hP, pow_add]
      ring
    have h0 := hPV k
    rw [e] at h0
    have h1 := h0.const_mul (β ^ k.length * P.pr k)⁻¹
    have e2 : (β ^ k.length * P.pr k)⁻¹ * (β ^ k.length * P.pr k * ucs (k.headD s0) * b k) =
        ucs (k.headD s0) * b k := by field_simp
    rw [e2] at h1
    refine h1.congr fun J => ?_
    field_simp
  have h1 := red h
  have h2 := red h'
  rw [← hs] at h2
  have := tendsto_nhds_unique h1 h2
  exact mul_left_cancel₀ (huc _) (by rw [this, hs])

omit [DecidableEq S] in
/-- **(16.14.2)** (LS, p. 703): multiplying the budgets (16.8.4) at the successors `s` of
`sᵗ⁻¹`, `c + k' + E = y + R^k k + b` (with `y = (1 − τⁿ)wn`, `R^k = (1 − τ^k)r + 1 − δ`,
`E = ∑ p b''` the value of new debt), by `p(s)` and summing, the no-arbitrage condition
`∑ p R^k = 1` (from (16.8.5b,c)) gives
`k + ∑ p b = ∑ p [c − (1 − τⁿ)wn + k' + ∑ p' b'']`. -/
theorem eq_16_14_2 {k : ℝ} {p c y kk E b Rk : S → ℝ}
    (hbud : ∀ s, c s + kk s + E s = y s + Rk s * k + b s) (hna : ∑ s, p s * Rk s = 1) :
    k + ∑ s, p s * b s = ∑ s, p s * (c s - y s + kk s + E s) := by
  have e : ∀ s, p s * (c s - y s + kk s + E s) = k * (p s * Rk s) + p s * b s := by
    intro s
    have := hbud s
    linear_combination p s * this
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_add_distrib, ← Finset.mul_sum, hna,
    mul_one]

omit [DecidableEq S] in
/-- **(16.14.3)** (LS, p. 703): if the end-of-period wealth `A(sᵗ) = k_{t+1} + ∑ p b` satisfies
(16.14.2) at every node and the date-`T` remainder `∑ q⁰A` vanishes (16.8.10), then
`q⁰(sᵗ)A(sᵗ)` is the limit of the Arrow–Debreu values of `c − (1 − τⁿ)wn` at later nodes; with
(16.8.5a) and (16.8.8) these are `βʲπ(u_c c − u_ℓ n)/u_c(s⁰)`. -/
theorem eq_16_14_3 {p A c y : List S → ℝ}
    (h214 : ∀ h, A h = ∑ s, p (s :: h) * (c (s :: h) - y (s :: h) + A (s :: h))) (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => stQ p h' * A h') h J) atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => stQ p h' * (c h' - y h')) h (j + 1)) atTop (𝓝 (stQ p h * A h)) := by
  have hrec : ∀ h', stQ p h' * A h' = (∑ s, stQ p (s :: h') * (c (s :: h') - y (s :: h'))) +
      ∑ s, stQ p (s :: h') * A (s :: h') := by
    intro h'
    rw [h214 h', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [stQ]
    ring
  have := sm_forward_tendsto (X := fun h' => stQ p h' * A h')
    (Z := fun h' => ∑ s, stQ p (s :: h') * (c (s :: h') - y (s :: h'))) hrec h htvc
  refine this.congr fun J => Finset.sum_congr rfl fun j _ => ?_
  exact st_nodeSum_succ (fun h' => stQ p h' * (c h' - y h')) j h

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Taxation without state-contingent debt (LS §16.15, pp. 705–716)

Ljungqvist and Sargent (LS), §16.15, following Aiyagari, Marcet, Sargent and Seppälä (2002):
the Lucas–Stokey economy with one-period risk-free debt only. On the event tree the debt
maturing at every successor of `sᵗ` is the same number `b_{t+1}(sᵗ)`.

* The Euler equation (16.15.3) and the surplus (16.15.4) (`eq_16_15_3`, `eq_16_15_4`); the
  budget (16.15.5) (`eq_16_15_5`); **the forward solution (16.15.6)–(16.15.8)** under the
  natural debt limit (`eq_16_15_6`) and the measurability restriction: the right side of
  (16.15.8) divided by `βᵗπ u_c` is the same at all successors of a node (`eq_16_15_8`).
* Abel summation on the event tree: with the cumulative multiplier `Ψ(sᵗ) = Ψ(sᵗ⁻¹) + γ(sᵗ)`
  (16.15.10b), `∑ Ψ a = ∑_{nodes} γ · (sum of a over the descendants)`, for any horizon
  (`amTree`, `amPsi`, `amGam`, `am_tree_eq`, `am_abel`), hence the Lagrangian (16.15.10a)
  (`eq_16_15_10a`).
* The first-order conditions (16.15.11a,b) (`eq_16_15_11a`, `eq_16_15_11b`) and the
  covariance decomposition (16.15.12) (`eq_16_15_12`); with quasi-linear utility `Ψ` is a
  martingale on the tree (`am_martingale_tree`), and a nonnegative martingale converges almost
  surely (Doob; `am_doob`). Without uncertainty the multiplier stops moving
  (`am_deterministic`). If `γ = 0`, (16.15.11a) is the Lucas–Stokey condition (16.12.4) with
  `Φ = Ψ` (`am_tail_is_ls`); if `Ψ = γ = 0` the labour tax is zero (`am_tail_first_best`).
* Example 3 revisited: (16.15.13) for `u = c + H(ℓ)` (`eq_16_15_13`), and from (16.15.14)–
  (16.15.15), `c̃ < c₀` and the labour tax rises after `g_T = g > 0` (`am_ctilde_lt_c0`).

The limit `Ψ_∞ = 0` claimed for sufficiently random purchases (AMSS, p. 711) is not formalised:
it is beyond the text (footnote 18 disputes the published argument).
-/

namespace LS.OptimalTaxation

open Filter Topology MeasureTheory Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- **(16.15.3)** (LS, p. 706): the Euler equation for the risk-free bond, `u_c/R = β∑π u_c'`,
gives `1/R = ∑ βπ u_c'/u_c`. -/
theorem eq_16_15_3 {β uc R : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0)
    (heul : uc / R = β * ∑ s, pc s * ucs s) : 1 / R = ∑ s, β * pc s * ucs s / uc := by
  have e : ∑ s, β * pc s * ucs s / uc = (β * ∑ s, pc s * ucs s) / uc := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, ← heul]
  field_simp

/-- **(16.15.4)** (LS, p. 706): with (16.12.1) and (16.15.2) the net-of-interest surplus is
`τⁿn − g − T = (1 − u_ℓ/u_c)(c + g) − g − T = z(c, g, T)`. -/
theorem eq_16_15_4 {uc ul c n g τ T : ℝ} (huc : uc ≠ 0) (hfeas : c + g = n)
    (h5a : ul = uc * (1 - τ)) : τ * n - g - T = (1 - ul / uc) * (c + g) - g - T := by
  subst hfeas h5a
  field_simp
  ring

/-- **(16.15.5)** (LS, p. 706): substituting (16.15.3) and (16.15.4) into (16.15.1),
`b_t = z + b_{t+1}∑ βπ u_c'/u_c`. -/
theorem eq_16_15_5 {β uc R b bn z : ℝ} {pc ucs : S → ℝ} (huc : uc ≠ 0)
    (heul : uc / R = β * ∑ s, pc s * ucs s) (h151 : b = z + bn / R) :
    b = z + bn * ∑ s, β * pc s * ucs s / uc := by
  rw [h151, ← eq_16_15_3 huc heul]
  ring

/-- **(16.15.6)–(16.15.8)** (LS, pp. 706–707): with risk-free debt (`b(s, sᵗ) = b_{t+1}(sᵗ)` at
every successor), the budgets (16.15.5) and a vanishing remainder (the natural debt limit),
`βᵗπ_t u_c b_t` is the limit of the discounted surpluses `∑ βʲπ u_c z`; at the root this is
(16.15.7) and at every node (16.15.8). -/
theorem eq_16_15_6 {β : ℝ} {P : POProb S} {uc b bn z p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hrf : ∀ s h, b (s :: h) = bn h) (hbud : ∀ h, b h = z h + bn h * ∑ s, p (s :: h))
    (h : List S)
    (htvc : Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h') h J)
      atTop (𝓝 0)) :
    Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * z h') h j) atTop
      (𝓝 (β ^ h.length * P.pr h * uc h * b h)) := by
  refine sm_forward_tendsto (X := fun h' => β ^ h'.length * P.pr h' * uc h' * b h') ?_ h htvc
  intro h'
  refine sm_weighted_budget (hP h') (huc h') (fun s => hp s h') ?_
  rw [hbud h', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [hrf]; ring

/-- **(16.15.8)**, measurability (LS, p. 707): under the hypotheses of `eq_16_15_6`, the limits
`L(s)` of the forward sums at the successors `s` of `sᵗ`, divided by `β^{t+1}π u_c(s)`, coincide:
the right side of (16.15.8) is measurable with respect to `sᵗ`. -/
theorem eq_16_15_8 {β : ℝ} {P : POProb S} {uc b bn z p : List S → ℝ}
    (hP : ∀ h, P.pr h ≠ 0) (huc : ∀ h, uc h ≠ 0) (hβ : β ≠ 0)
    (hp : ∀ s h, p (s :: h) = β * (P.pr (s :: h) / P.pr h) * uc (s :: h) / uc h)
    (hrf : ∀ s h, b (s :: h) = bn h) (hbud : ∀ h, b h = z h + bn h * ∑ s, p (s :: h))
    (h : List S) (L : S → ℝ)
    (htvc : ∀ s, Tendsto (fun J => stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * b h')
      (s :: h) J) atTop (𝓝 0))
    (hL : ∀ s, Tendsto (fun J => ∑ j ∈ Finset.range J,
      stNodeSum (fun h' => β ^ h'.length * P.pr h' * uc h' * z h') (s :: h) j) atTop (𝓝 (L s)))
    (s s' : S) :
    L s / (β ^ (s :: h).length * P.pr (s :: h) * uc (s :: h)) =
      L s' / (β ^ (s' :: h).length * P.pr (s' :: h) * uc (s' :: h)) := by
  have key : ∀ r, L r / (β ^ (r :: h).length * P.pr (r :: h) * uc (r :: h)) = bn h := by
    intro r
    have e := tendsto_nhds_unique (hL r) (eq_16_15_6 hP huc hp hrf hbud (r :: h) (htvc r))
    rw [e, hrf]
    have := hP (r :: h)
    have := huc (r :: h)
    field_simp
  rw [key, key]

/-- The sum of `a` over the node `h` and its descendants up to `n` periods later. -/
noncomputable def amTree (a : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => a h
  | h, n + 1 => a h + ∑ s, amTree a (s :: h) n

/-- The cumulative multiplier (16.15.10b): `Ψ(s⁰) = γ(s⁰)`, `Ψ(s, sᵗ) = Ψ(sᵗ) + γ(s, sᵗ)`. -/
def amPsi (γ : List S → ℝ) : List S → ℝ
  | [] => γ []
  | s :: h => amPsi γ h + γ (s :: h)

/-- The finite-horizon multiplier terms of (16.15.10a): every node within `n` periods of `h`
contributes `γ` times the sum of `a` over its descendants up to the horizon. -/
noncomputable def amGam (γ a : List S → ℝ) : List S → ℕ → ℝ
  | h, 0 => γ h * a h
  | h, n + 1 => γ h * amTree a h (n + 1) + ∑ s, amGam γ a (s :: h) n

/-- `amTree a h n` is the sum of the node sums of `a` at dates `0, …, n` after `h`. -/
theorem am_tree_eq (a : List S → ℝ) (n : ℕ) (h : List S) :
    amTree a h n = ∑ j ∈ Finset.range (n + 1), stNodeSum a h j := by
  induction n generalizing h with
  | zero => simp [amTree, stNodeSum]
  | succ n ih =>
    rw [amTree, Finset.sum_range_succ' _ (n + 1)]
    simp only [ih, stNodeSum]
    rw [Finset.sum_comm, add_comm]

/-- Abel summation on the event tree (LS, (16.15.10), p. 708, footnote 16): for every node and
horizon, `∑ Ψ a = (Ψ(h) − γ(h)) ∑ a + ∑_{nodes h'} γ(h') ∑_{descendants of h'} a`. -/
theorem am_abel (γ a : List S → ℝ) (n : ℕ) (h : List S) :
    amTree (fun h' => amPsi γ h' * a h') h n =
      (amPsi γ h - γ h) * amTree a h n + amGam γ a h n := by
  induction n generalizing h with
  | zero => simp only [amTree, amGam]; ring
  | succ n ih =>
    have e : ∀ s, (amPsi γ (s :: h) - γ (s :: h)) * amTree a (s :: h) n + amGam γ a (s :: h) n =
        amPsi γ h * amTree a (s :: h) n + amGam γ a (s :: h) n := fun s => by
      simp only [amPsi, add_sub_cancel_right]
    simp only [amTree, amGam]
    rw [Finset.sum_congr rfl fun s _ => (ih (s :: h)).trans (e s), Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring

/-- **(16.15.10a)** (LS, p. 708), for every horizon `n`: with `a = βᵗπ u_c z`, `D = βᵗπ u_c b`
and the cumulative multiplier `Ψ` of (16.15.10b), the Lagrangian with the multipliers `γ` on the
constraints (16.15.9) (each constraint's sum taken to the horizon) equals
`∑ [βᵗπ u + Ψ a − γ D]`. -/
theorem eq_16_15_10a (U γ a D : List S → ℝ) (n : ℕ) :
    amTree U [] n + amGam γ a [] n - amTree (fun h => γ h * D h) [] n =
      amTree (fun h => U h + amPsi γ h * a h - γ h * D h) [] n := by
  have e := am_abel γ a n []
  simp only [amPsi, sub_self, zero_mul, zero_add] at e
  rw [← e]
  simp only [am_tree_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← st_nodeSum_add,
    ← st_nodeSum_sub]

/-- **(16.15.11a)** (LS, p. 709): along `c ↦ (c, 1 − c − g)`, with `U' = u_c − u_ℓ`,
`(u_c)' = u_cc − u_cℓ` and `z' = z_c`, the node term `u + Ψ u_c z − γ u_c b` of (16.15.10a) has
derivative `u_c − u_ℓ + Ψ[(u_cc − u_cℓ)z + u_c z_c] − γ(u_cc − u_cℓ)b`. -/
theorem eq_16_15_11a {Ψ γ b c uc ul ucc ucl zc : ℝ} {U Uc z : ℝ → ℝ}
    (hU : HasDerivAt U (uc - ul) c) (hUc : HasDerivAt Uc (ucc - ucl) c) (hz : HasDerivAt z zc c)
    (h1 : Uc c = uc) :
    HasDerivAt (fun x => U x + Ψ * (Uc x * z x) - γ * (Uc x * b))
      (uc - ul + Ψ * ((ucc - ucl) * z c + uc * zc) - γ * ((ucc - ucl) * b)) c := by
  have := (hU.add ((hUc.mul hz).const_mul Ψ)).sub ((hUc.mul_const b).const_mul γ)
  convert this using 1
  rw [h1]

/-- **(16.15.11b)** (LS, p. 709): `b_{t+1}(sᵗ)` enters (16.15.10a) through
`−∑_{s} κπ(s)γ(s)u_c(s)b_{t+1}` (`κ = β^{t+1}π_t > 0`); its derivative is
`−κ E_t[γ_{t+1}u_{c,t+1}]`, which vanishes iff `E_t[γ_{t+1}u_{c,t+1}] = 0`. -/
theorem eq_16_15_11b {κ x : ℝ} {pc γ ucs : S → ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun y => -∑ s, κ * pc s * γ s * ucs s * y)
      (-(κ * ∑ s, pc s * (γ s * ucs s))) x ∧
      (-(κ * ∑ s, pc s * (γ s * ucs s)) = 0 ↔ ∑ s, pc s * (γ s * ucs s) = 0) := by
  constructor
  · have e : (fun y => -∑ s, κ * pc s * γ s * ucs s * y) =
        fun y => (-(κ * ∑ s, pc s * (γ s * ucs s))) * y := by
      funext y
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]
    simpa using (hasDerivAt_id x).const_mul (-(κ * ∑ s, pc s * (γ s * ucs s)))
  · rw [neg_eq_zero, mul_eq_zero]
    exact ⟨fun h => h.resolve_left hκ, Or.inr⟩

/-- **(16.15.12)** (LS, p. 711): substituting (16.15.10b) into (16.15.11b),
`E_t[(Ψ_{t+1} − Ψ_t)u_{c,t+1}] = 0`, gives `Ψ_t = E_t[Ψ_{t+1}u_c]/E_t u_c
= E_tΨ_{t+1} + cov_t(Ψ_{t+1}, u_c)/E_t u_c`. -/
theorem eq_16_15_12 {Ψ : ℝ} {pc Ψs ucs : S → ℝ} (hp : ∑ s, pc s = 1)
    (hE : ∑ s, pc s * ucs s ≠ 0) (h11b : ∑ s, pc s * ((Ψs s - Ψ) * ucs s) = 0) :
    Ψ = (∑ s, pc s * (Ψs s * ucs s)) / ∑ s, pc s * ucs s ∧
      Ψ = ∑ s, pc s * Ψs s + (∑ s, pc s * ((Ψs s - ∑ r, pc r * Ψs r) *
        (ucs s - ∑ r, pc r * ucs r))) / ∑ s, pc s * ucs s := by
  have e1 : ∑ s, pc s * (Ψs s * ucs s) = Ψ * ∑ s, pc s * ucs s := by
    have : ∀ s, pc s * ((Ψs s - Ψ) * ucs s) = pc s * (Ψs s * ucs s) - Ψ * (pc s * ucs s) :=
      fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_sub_distrib, ← Finset.mul_sum]
      at h11b
    linarith
  set A := ∑ r, pc r * Ψs r
  set B := ∑ r, pc r * ucs r
  have ecov : ∑ s, pc s * ((Ψs s - A) * (ucs s - B)) = ∑ s, pc s * (Ψs s * ucs s) - A * B := by
    have : ∀ s, pc s * ((Ψs s - A) * (ucs s - B)) =
        pc s * (Ψs s * ucs s) - A * (pc s * ucs s) - B * (pc s * Ψs s) + A * B * pc s :=
      fun s => by ring
    rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp]
    ring
  refine ⟨by rw [e1]; field_simp, ?_⟩
  rw [ecov, e1]
  field_simp
  ring

/-- LS, p. 711: with utility linear in consumption, `u_c` is a constant `u ≠ 0` and (16.15.12)
reduces to `Ψ_t = E_tΨ_{t+1}`: `Ψ` is a martingale on the event tree. -/
theorem am_martingale_tree {Ψ u : ℝ} {pc Ψs : S → ℝ} (hp : ∑ s, pc s = 1) (hu : u ≠ 0)
    (h11b : ∑ s, pc s * ((Ψs s - Ψ) * u) = 0) : Ψ = ∑ s, pc s * Ψs s := by
  have e : ∀ s, pc s * ((Ψs s - Ψ) * u) = u * (pc s * Ψs s) - Ψ * u * pc s := fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp] at h11b
  have h11b : u * (∑ s, pc s * Ψs s - Ψ) = 0 := by linear_combination h11b
  rcases mul_eq_zero.1 h11b with h | h
  · exact absurd h hu
  · linarith

/-- LS, p. 711: by Doob's theorem a nonnegative martingale `Ψ_t` converges almost surely (it is
bounded in `L¹`, `E|Ψ_t| = EΨ_t = EΨ₀`). -/
theorem am_doob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {Ψ : ℕ → Ω → ℝ} (hm : Martingale Ψ ℱ μ)
    (hnn : ∀ n ω, 0 ≤ Ψ n ω) : ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => Ψ n ω) atTop (𝓝 c) := by
  refine hm.submartingale.exists_ae_tendsto_of_bdd (R := (∫ ω, Ψ 0 ω ∂μ).toNNReal)
    fun n => le_of_eq ?_
  change _ = ENNReal.ofReal _
  have hint : ∫ ω, Ψ n ω ∂μ = ∫ ω, Ψ 0 ω ∂μ := by
    have := hm.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simpa using this.symm
  rw [eLpNorm_one_eq_lintegral_enorm (hm.integrable n).aestronglyMeasurable, ← hint,
    ofReal_integral_eq_lintegral_ofReal (hm.integrable n) (Filter.Eventually.of_forall (hnn n))]
  exact lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)

/-- LS, §16.15.1, p. 710: once purchases are deterministic, a single successor state carries
all the probability; (16.15.11b) then forces `γ_{t+1} = 0`, so `Ψ_{t+1} = Ψ_t`. -/
theorem am_deterministic [DecidableEq S] {Ψ : ℝ} {pc γ ucs : S → ℝ} {s1 : S}
    (hpc : ∀ s, pc s = if s = s1 then 1 else 0) (hu : ucs s1 ≠ 0)
    (h11b : ∑ s, pc s * (γ s * ucs s) = 0) : γ s1 = 0 ∧ Ψ + γ s1 = Ψ := by
  simp only [hpc, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at h11b
  have : γ s1 = 0 := (mul_eq_zero.1 h11b).resolve_right hu
  exact ⟨this, by rw [this, add_zero]⟩

/-- LS, p. 712: with `Ψ = γ = 0`, (16.15.11a) gives `u_c = u_ℓ`, hence by (16.15.2) `τⁿ = 0`. -/
theorem am_tail_first_best {Ψ γ b uc ul ucc ucl z zc τ : ℝ} (hΨ : Ψ = 0) (hγ : γ = 0)
    (huc : uc ≠ 0) (h5a : ul = uc * (1 - τ))
    (h11a : uc - ul + Ψ * ((ucc - ucl) * z + uc * zc) - γ * ((ucc - ucl) * b) = 0) : τ = 0 := by
  subst hΨ hγ
  exact lu_phi_zero_tax huc h5a (by linarith)

/-- LS, pp. 709–710: if `γ_t = 0` (and `T = 0`), the first-order condition (16.15.11a), with
`z(c) = c − u_ℓ(c + g)/u_c` from (16.15.4) and its derivative `z_c`, is the Lucas–Stokey condition
(16.12.4) with `Φ = Ψ`. -/
theorem am_tail_is_ls {Ψ uc ul ucc ucl ull c g zc : ℝ} {Uc Ul : ℝ → ℝ}
    (hUc : HasDerivAt Uc (ucc - ucl) c) (hUl : HasDerivAt Ul (ucl - ull) c) (h1 : Uc c = uc)
    (h2 : Ul c = ul) (huc : uc ≠ 0) (hz : HasDerivAt (fun x => x - Ul x * (x + g) / Uc x) zc c) :
    uc - ul + Ψ * ((ucc - ucl) * (c - ul * (c + g) / uc) + uc * zc) = 0 ↔
      (1 + Ψ) * uc + Ψ * (c * ucc - (c + g) * ucl) =
        (1 + Ψ) * ul + Ψ * (c * ucl - (c + g) * ull) := by
  have hz' := (hasDerivAt_id c).sub ((hUl.mul ((hasDerivAt_id c).add_const g)).div hUc
    (h1 ▸ huc))
  have ezc := hz.unique hz'
  simp only [id, Pi.mul_apply, h1, h2, mul_one] at ezc
  have key : uc - ul + Ψ * ((ucc - ucl) * (c - ul * (c + g) / uc) + uc * zc) =
      (1 + Ψ) * uc + Ψ * (c * ucc - (c + g) * ucl) -
        ((1 + Ψ) * ul + Ψ * (c * ucl - (c + g) * ull)) := by
    rw [ezc]
    field_simp
    ring
  rw [key, sub_eq_zero]

/-- **(16.15.13)** (LS, p. 713): for `u = c + H(ℓ)` (`u_c = 1`, `u_cc = u_cℓ = 0`,
`u_ℓ = H_ℓ`), the surplus `z(c) = (1 − H_ℓ(1 − c − g))(c + g) − g − T` has
`z_c = 1 − H_ℓ + H_ℓℓ(c + g)`, and (16.15.11a) becomes
`(1 + Ψ)(1 − H_ℓ) = −ΨH_ℓℓ(c + g)`. -/
theorem eq_16_15_13 {Ψ γ c g T b Hlv Hllv zc : ℝ} {Hl : ℝ → ℝ}
    (hH : HasDerivAt Hl Hllv (1 - c - g)) (hHl : Hl (1 - c - g) = Hlv)
    (hz : HasDerivAt (fun x => (1 - Hl (1 - x - g)) * (x + g) - g - T) zc c) :
    1 - Hlv + Ψ * ((0 - 0) * ((1 - Hlv) * (c + g) - g - T) + 1 * zc) - γ * ((0 - 0) * b) = 0 ↔
      (1 + Ψ) * (1 - Hlv) = -Ψ * Hllv * (c + g) := by
  have hin : HasDerivAt (fun x => 1 - x - g) (-1) c := by
    simpa using ((hasDerivAt_id c).const_sub 1).sub_const g
  have hcomp : HasDerivAt (fun x => Hl (1 - x - g)) (Hllv * -1) c := hH.comp c hin
  have hz' := (((hcomp.const_sub 1).mul ((hasDerivAt_id c).add_const g)).sub_const g).sub_const T
  have ezc := hz.unique hz'
  simp only [id, hHl] at ezc
  rw [ezc]
  constructor <;> intro h <;> linarith

/-- LS, §16.15.3, p. 714: with `H_ℓℓ < 0`, `H_ℓℓℓ > 0` on `(0, 1)`, `Ψ₀ > 0` and `γ_T > 0`,
the consumption levels `c₀` (16.15.14) and `c̃` (16.15.15) satisfy `c̃ < c₀`, and the labour tax
rate `τⁿ = 1 − H_ℓ(1 − c)` is higher after `g_T = g > 0`. -/
theorem am_ctilde_lt_c0 {Hl Hll Hlll : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Hl (Hll x) x)
    (hd2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Hll (Hlll x) x)
    (hneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Hll x < 0) (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Hlll x)
    {Ψ0 γ c0 ct : ℝ} (hΨ : 0 < Ψ0) (hγ : 0 < γ) (hc0 : c0 ∈ Set.Ioo (0 : ℝ) 1)
    (hct : ct ∈ Set.Ioo (0 : ℝ) 1)
    (h14 : (1 + Ψ0) * (1 - Hl (1 - c0)) = -Ψ0 * Hll (1 - c0) * c0)
    (h15 : (1 + Ψ0 + γ) * (1 - Hl (1 - ct)) = -(Ψ0 + γ) * Hll (1 - ct) * ct) :
    ct < c0 ∧ 1 - Hl (1 - c0) < 1 - Hl (1 - ct) := by
  have hI : interior (Set.Ioo (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Ioo
  have hanti : StrictAntiOn Hl (Set.Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun x hx => (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [hI] at hx; rw [(hd1 x hx).deriv]; exact hneg x hx)
  have hmono : StrictMonoOn Hll (Set.Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [hI] at hx; rw [(hd2 x hx).deriv]; exact hpos x hx)
  have m0 : 1 - c0 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hc0.2], by linarith [hc0.1]⟩
  have mt : 1 - ct ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hct.2], by linarith [hct.1]⟩
  have hD0 : 0 < -Hll (1 - c0) * c0 := mul_pos (neg_pos.2 (hneg _ m0)) hc0.1
  have hlt : ct < c0 := by
    by_contra hge
    have hge : c0 ≤ ct := le_of_not_gt hge
    have hN : Hl (1 - c0) ≤ Hl (1 - ct) := hanti.antitoneOn mt m0 (by linarith)
    have hHll : Hll (1 - ct) ≤ Hll (1 - c0) := hmono.monotoneOn mt m0 (by linarith)
    have hD : -Hll (1 - c0) * c0 ≤ -Hll (1 - ct) * ct :=
      mul_le_mul (by linarith) hge hc0.1.le (by linarith [hneg _ mt])
    have k1 : (Ψ0 + γ) * (-Hll (1 - ct) * ct) ≤ (1 + Ψ0 + γ) * (1 - Hl (1 - c0)) := by
      have := mul_le_mul_of_nonneg_left (show 1 - Hl (1 - ct) ≤ 1 - Hl (1 - c0) by linarith)
        (show (0 : ℝ) ≤ 1 + Ψ0 + γ by linarith)
      linarith
    have k2 : (Ψ0 + γ) * (-Hll (1 - c0) * c0) ≤ (Ψ0 + γ) * (-Hll (1 - ct) * ct) :=
      mul_le_mul_of_nonneg_left hD (by linarith)
    have k3 : (1 + Ψ0) * ((Ψ0 + γ) * (-Hll (1 - c0) * c0)) ≤
        (1 + Ψ0 + γ) * (Ψ0 * (-Hll (1 - c0) * c0)) := by
      have := mul_le_mul_of_nonneg_left (k2.trans k1) (show (0 : ℝ) ≤ 1 + Ψ0 by linarith)
      nlinarith
    nlinarith
  refine ⟨hlt, ?_⟩
  have := hanti m0 mt (by linarith)
  linarith

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nominal debt as state-contingent real debt and the fiscal theory (LS §16.16–§16.17,
pp. 717–732)

Ljungqvist and Sargent (LS), §16.16 (Lucas and Stokey, 1983; Chari, Christiano and Kehoe, 1996)
and §16.17. Successor states of a node are indexed by `S` with conditional probabilities `pc`;
`lam` is the multiplier `λ_t` and `lamN = ∑ λ_{t+1}` (`λ` is a reserved token).

* Household: (16.16.6) (`eq_16_16_6`), the marginal rates of substitution and `u₁/u₂ = R`
  (`ck_mrs`), the zero lower bound `R ≥ 1` (`ck_R_ge_one`), the nominal rate (16.16.7)
  (`eq_16_16_7`).
* The debt recursion (16.16.10) is misprinted: the corrected closed form (`eq_16_16_10`) and a
  counterexample to the printed one (`ck_eq_16_16_10_printed_false`).
* Assumption 1: homotheticity gives footnote 22 (`ck_homothetic`), `u_{3i}/u_i = V₁₂/V₁`
  (`ck_assumption1`); the nonmonetary Ramsey problem (16.16.13)–(16.16.17) (`eq_16_16_13`,
  `eq_16_16_14`, `eq_16_16_16`, `eq_16_16_17`) and the zero tax on the cash good (`ck_tau_c1_zero`).
* The price-level rule: (16.16.20) (`eq_16_16_20`), the verification `R_t = 1` of p. 725
  (`ck_R_one`), and why Assumption 2 is needed: the rule cannot deliver real debt of both signs
  across successor states (`ck_sign_problem`).
* §16.17: (16.17.1) (`eq_16_17_1`); scaling all nominal quantities leaves (16.16.7), (16.16.4)
  and (16.16.8) intact (`fp_scale_R`, `fp_scale_budget`); sunspot indeterminacy under a peg
  (`fp_sunspot`); with `R > 1` the cash-in-advance constraint binds (`fp_cia_binds`); the fiscal
  rule (16.17.4) is the budget (16.17.2) and pins down `P_t` when `M_t > 0`
  (`eq_16_17_4`, `fp_fiscal_determinate`), but at `t = 0`, with `M₀ = 0`, every `P₀ > 0` is
  consistent with (16.17.3)–(16.17.5) (`eq_16_17_5`).
-/

namespace LS.OptimalTaxation

open Filter Topology

variable {S : Type*} [Fintype S]

/-- **(16.16.6)** (LS, p. 719): substituting (16.16.5d) into (16.16.5a) and (16.16.5e) into
(16.16.5b,c), with `w = βᵗπ_t`: `wu₁ = Pλ`, `wu₂ = Pλ/R`, `wu₃ = P(1 − τⁿ)λ/R`. -/
theorem eq_16_16_6 {w P lam μ lamN R u1 u2 u3 τ : ℝ} (h5a : w * u1 = P * (μ + lamN))
    (h5b : w * u2 = P * lamN) (h5c : w * u3 = P * (1 - τ) * lamN) (h5d : lam = μ + lamN)
    (h5e : lam / R = lamN) :
    w * u1 = P * lam ∧ w * u2 = P * lam / R ∧ w * u3 = P * (1 - τ) * lam / R := by
  refine ⟨by rw [h5a, h5d], ?_, ?_⟩
  · rw [h5b, ← h5e]; ring
  · rw [h5c, ← h5e]; ring

/-- LS, p. 719: from (16.16.6), `u₁/u₂ = R` and `u₁/(Ru₃) = u₂/u₃ = 1/(1 − τⁿ)`. -/
theorem ck_mrs {w P lam R u1 u2 u3 τ : ℝ} (hw : w ≠ 0) (hP : P ≠ 0) (hl : lam ≠ 0) (hR : R ≠ 0)
    (hτ : 1 - τ ≠ 0) (h6a : w * u1 = P * lam) (h6b : w * u2 = P * lam / R)
    (h6c : w * u3 = P * (1 - τ) * lam / R) :
    u1 / u2 = R ∧ u1 / (R * u3) = u2 / u3 ∧ u2 / u3 = 1 / (1 - τ) := by
  have e1 : u1 = P * lam / w := by rw [← h6a]; field_simp
  have e2 : u2 = P * lam / R / w := by rw [← h6b]; field_simp
  have e3 : u3 = P * (1 - τ) * lam / R / w := by rw [← h6c]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]; field_simp
  · rw [e1, e2, e3]; field_simp
  · rw [e2, e3]; field_simp

/-- LS, p. 720: the zero lower bound. With `μ ≥ 0` (the multiplier on the cash-in-advance
constraint) and `∑ λ_{t+1} > 0`, (16.16.5d,e) give `R ≥ 1`. -/
theorem ck_R_ge_one {lam μ lamN R : ℝ} (hμ : 0 ≤ μ) (hN : 0 < lamN) (hR : 0 < R)
    (h5d : lam = μ + lamN) (h5e : lam / R = lamN) : 1 ≤ R := by
  have : lam = R * lamN := by field_simp at h5e; linarith
  nlinarith

/-- **(16.16.7)** (LS, p. 720): with `λ = wu₁/P` (16.16.6a) at `t` and at the successors
(`w' = βwπ(s|sᵗ)`), (16.16.5e) gives `R = (u₁/P)/(β∑ π u₁'/P')`. -/
theorem eq_16_16_7 {β w P u1 lam R : ℝ} {pc u1s Ps lams : S → ℝ} (hw : w ≠ 0) (hP : P ≠ 0)
    (hR : R ≠ 0) (hD : β * ∑ s, pc s * u1s s / Ps s ≠ 0) (h6a : lam = w * u1 / P)
    (h6a' : ∀ s, lams s = β * w * pc s * u1s s / Ps s) (h5e : lam / R = ∑ s, lams s) :
    R = (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) := by
  have e : ∑ s, lams s = w * (β * ∑ s, pc s * u1s s / Ps s) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [h6a']; ring
  rw [e, h6a] at h5e
  field_simp at h5e
  rw [eq_div_iff hD, h5e]
  field_simp

/-- **(16.16.10)**, corrected (LS, p. 721): from (16.16.9) `M₁ + B₁/R₀ = 0` and (16.16.8)
`M_{t+1} − M_t + B_{t+1}/R_t = B_t + D_{t−1}` (`D_j = P_j(g_j − τ_jⁿn_j)`),
`B_{t+1} = ∑_{j<t} (∏_{k=j+1}^{t} R_k)D_j + ∑_{j=1}^{t} (∏_{k=j}^{t} R_k)(1 − R_{j−1})M_j
− R_tM_{t+1}`. The book prints `∏_{k=j}^{t}` in the first sum and stops the second at `t − 1`. -/
theorem eq_16_16_10 {R M B D : ℕ → ℝ} (hR : ∀ t, R t ≠ 0) (h9 : M 1 + B 1 / R 0 = 0)
    (h8 : ∀ t, M (t + 2) - M (t + 1) + B (t + 2) / R (t + 1) = B (t + 1) + D t) (t : ℕ) :
    B (t + 1) = ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j t, R k) * D j +
      ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j t, R k) * (1 - R (j - 1)) * M j -
      R t * M (t + 1) := by
  induction t with
  | zero =>
    have := hR 0
    have e : B 1 = -(R 0 * M 1) := by field_simp at h9; linarith
    simp [e]
  | succ t ih =>
    have hB : B (t + 2) = R (t + 1) * (B (t + 1) + D t + M (t + 1) - M (t + 2)) := by
      have := hR (t + 1)
      have e : B (t + 2) / R (t + 1) = B (t + 1) + D t + M (t + 1) - M (t + 2) := by
        linarith [h8 t]
      rw [← e]
      field_simp
    have s1 : ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j (t + 1), R k) * D j =
        R (t + 1) * ∑ j ∈ Finset.range t, (∏ k ∈ Finset.Ioc j t, R k) * D j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Ioc_succ_top (by have := Finset.mem_range.1 hj; omega)]
      ring
    have s2 : ∏ k ∈ Finset.Ioc t (t + 1), R k = R (t + 1) := by
      rw [Finset.prod_Ioc_succ_top le_rfl, Finset.Ioc_self, Finset.prod_empty, one_mul]
    have s3 : ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j (t + 1), R k) * (1 - R (j - 1)) * M j =
        R (t + 1) * ∑ j ∈ Finset.Icc 1 t, (∏ k ∈ Finset.Icc j t, R k) * (1 - R (j - 1)) * M j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_Icc_succ_top (by have := (Finset.mem_Icc.1 hj).2; omega)]
      ring
    have s4 : ∏ k ∈ Finset.Icc (t + 1) (t + 1), R k = R (t + 1) := by
      rw [Finset.Icc_self, Finset.prod_singleton]
    rw [hB, ih, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), s1, s2,
      s3, s4, Nat.add_sub_cancel]
    ring

/-- LS, (16.16.10), p. 721, as printed, is false: with `R₀ = 2`, `R_t = 1` (`t ≥ 1`), `M ≡ 0`,
`D₀ = 1`, `D_t = 0` (`t ≥ 1`), (16.16.8)–(16.16.9) give `B₂ = 1`, while the printed formula at
`t = 1`, `∑_{j=0}^{0} (∏_{k=j}^{1} R_k)D_j + ∑_{j=1}^{0}(…) − R₁M₂`, gives `2`. -/
theorem ck_eq_16_16_10_printed_false : ∃ R M B D : ℕ → ℝ, (∀ t, R t ≠ 0) ∧
    M 1 + B 1 / R 0 = 0 ∧
    (∀ t, M (t + 2) - M (t + 1) + B (t + 2) / R (t + 1) = B (t + 1) + D t) ∧
    B 2 ≠ ∑ j ∈ Finset.range 1, (∏ k ∈ Finset.Icc j 1, R k) * D j +
      ∑ j ∈ Finset.Icc 1 0, (∏ k ∈ Finset.Icc j 1, R k) * (1 - R (j - 1)) * M j - R 1 * M 2 := by
  refine ⟨fun t => if t = 0 then 2 else 1, fun _ => 0, fun t => if 2 ≤ t then 1 else 0,
    fun t => if t = 0 then 1 else 0, fun t => by dsimp only; split_ifs <;> norm_num,
    by norm_num, ?_, ?_⟩
  · intro t
    rcases t with _ | t
    · norm_num
    · simp only [show ¬ t + 1 + 1 = 0 by omega, show 2 ≤ t + 1 + 2 by omega,
        show ¬ t + 1 = 0 by omega, show 2 ≤ t + 1 + 1 by omega, ↓reduceIte]
      norm_num
  · simp

/-- LS, footnote 22, p. 723: if `u₁/u₂` is constant along rays, `g_i(κ) = u_i(κc₁, κc₂, n)`
with `g_i'(1) = ∑_j u_{ji}c_j` (Assumption 1, homothetic `f`), then
`∑_j u_{j1}c_j/u₁ = ∑_j u_{j2}c_j/u₂`. -/
theorem ck_homothetic {g1 g2 : ℝ → ℝ} {d1 d2 : ℝ} (hd1 : HasDerivAt g1 d1 1)
    (hd2 : HasDerivAt g2 d2 1) (hhom : ∀ κ > 0, g1 κ * g2 1 = g1 1 * g2 κ) (hg1 : g1 1 ≠ 0)
    (hg2 : g2 1 ≠ 0) : d1 / g1 1 = d2 / g2 1 := by
  have hF : HasDerivAt (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) (d1 * g2 1 - g1 1 * d2) 1 :=
    (hd1.mul_const (g2 1)).sub (hd2.const_mul (g1 1))
  have hev : (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) =ᶠ[𝓝 1] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds one_pos] with κ hκ
    rw [hhom κ hκ, sub_self]
  have h0 : HasDerivAt (fun κ => g1 κ * g2 1 - g1 1 * g2 κ) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  have e := hF.unique h0
  field_simp
  linarith

/-- LS, p. 723: under Assumption 1, `u(c₁, c₂, ℓ) = V(f(c₁, c₂), ℓ)` gives `u_i = V₁f_i` and
`u_{3i} = V₁₂f_i`, so `u_{3i}/u_i = V₁₂/V₁` for `i = 1, 2`. -/
theorem ck_assumption1 {V1 V12 fi ui u3i : ℝ} (hV : V1 ≠ 0) (hf : fi ≠ 0) (hu : ui = V1 * fi)
    (hu3 : u3i = V12 * fi) : u3i / ui = V12 / V1 := by
  rw [hu, hu3]
  field_simp

/-- **(16.16.13)** (LS, pp. 722–723): the household's conditions for (16.16.12) with multiplier
`λ`, `wu₁ = λq(1 + τ^{c1})`, `wu₂ = λq`, `wu₃ = λq(1 − τⁿ)` (`w = βᵗπ_t`), and at the root
(`w = q = 1`, `τ^{c1}₀ = 0`) `λ = u₂(s⁰)`, give `q = wu₂/u₂(s⁰)`, `1 + τ^{c1} = u₁/u₂`,
`1 − τⁿ = u₃/u₂`. -/
theorem eq_16_16_13 {w q u1 u2 u3 u20 τc τn : ℝ} (hw : w ≠ 0) (hu2 : u2 ≠ 0) (hu20 : u20 ≠ 0)
    (h1 : w * u1 = u20 * q * (1 + τc)) (h2 : w * u2 = u20 * q) (h3 : w * u3 = u20 * q * (1 - τn)) :
    q = w * u2 / u20 ∧ 1 + τc = u1 / u2 ∧ 1 - τn = u3 / u2 := by
  refine ⟨by field_simp; linarith, ?_, ?_⟩
  · rw [eq_div_iff hu2]
    refine mul_left_cancel₀ hw ?_
    rw [h1]
    linear_combination (1 + τc) * h2
  · rw [eq_div_iff hu2]
    refine mul_left_cancel₀ hw ?_
    rw [h3]
    linear_combination (1 - τn) * h2

/-- **(16.16.14)** (LS, p. 723): with (16.16.13), the summand of the present-value budget
(16.16.12) is `q[(1 + τ^{c1})c₁ + c₂ − (1 − τⁿ)n] = w[u₁c₁ + u₂c₂ − u₃n]/u₂(s⁰)`; summing gives
the implementability condition (16.16.14). -/
theorem eq_16_16_14 {w q u1 u2 u3 u20 τc τn c1 c2 n : ℝ} (hu2 : u2 ≠ 0)
    (hq : q = w * u2 / u20) (hc : 1 + τc = u1 / u2) (hn : 1 - τn = u3 / u2) :
    q * ((1 + τc) * c1 + c2 - (1 - τn) * n) = w * (u1 * c1 + u2 * c2 - u3 * n) / u20 := by
  rw [hq, hc, hn]
  field_simp

/-- **(16.16.16)** (LS, p. 723): dividing the Ramsey first-order condition (16.16.15)
`(1 + Φ)u_i + Φ(∑_j u_{ji}c_j − u_{3i}n) = θ` by `u_i`. -/
theorem eq_16_16_16 {Φ θ ui Si u3i n : ℝ} (hu : ui ≠ 0)
    (h15 : (1 + Φ) * ui + Φ * (Si - u3i * n) = θ) :
    (1 + Φ) + Φ * (Si / ui - u3i / ui * n) = θ / ui := by
  rw [← h15]
  field_simp

/-- LS, p. 724: by footnote 22 and Assumption 1 the left sides of (16.16.16) for `i = 1, 2`
coincide; with `θ ≠ 0` this gives `u₁ = u₂`, and by (16.16.13b) `τ^{c1} = 0`. -/
theorem ck_tau_c1_zero {Φ θ u1 u2 S1 S2 u31 u32 n τc : ℝ} (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0)
    (hθ : θ ≠ 0) (h1 : (1 + Φ) + Φ * (S1 / u1 - u31 / u1 * n) = θ / u1)
    (h2 : (1 + Φ) + Φ * (S2 / u2 - u32 / u2 * n) = θ / u2) (hS : S1 / u1 = S2 / u2)
    (hV : u31 / u1 = u32 / u2) (h13b : 1 + τc = u1 / u2) : u1 = u2 ∧ τc = 0 := by
  have e : θ / u1 = θ / u2 := by rw [← h1, ← h2, hS, hV]
  have hu : u1 = u2 := by
    field_simp at e
    linarith
  refine ⟨hu, ?_⟩
  rw [hu, div_self hu2] at h13b
  linarith

/-- **(16.16.17)** (LS, p. 724): with `τ^{c1} = 0`, `n = c₁ + c₂ + g` and (16.16.13c), the
period surplus is `τⁿn − g = (1 − u₃/u₂)(c₁ + c₂ + g) − g`; the present value is then that of
(16.14.1) (`eq_16_14_1`). -/
theorem eq_16_16_17 {u2 u3 c1 c2 g n τ : ℝ} (hfeas : c1 + c2 + g = n)
    (hn : 1 - τ = u3 / u2) : τ * n - g = (1 - u3 / u2) * (c1 + c2 + g) - g := by
  rw [← hn, hfeas]
  ring

/-- **(16.16.20)** (LS, p. 725): the price-level rule (16.16.18) at `t`,
`P_t b_t = P_{t−1}(g_{t−1} − τ_{t−1}ⁿn_{t−1}) + M_t + B_t`, and the budget (16.16.8) with
`R_t = 1` give `(M_{t+1} + B_{t+1})/P_t = b_t`. -/
theorem eq_16_16_20 {P b Pm1 Dm1 M B M' B' : ℝ} (hP : P ≠ 0)
    (hrule : P * b = Pm1 * Dm1 + M + B) (h8 : M' - M + B' / 1 = B + Pm1 * Dm1) :
    (M' + B') / P = b := by
  rw [div_eq_iff hP]
  linarith

/-- LS, p. 725: the verification that the Friedman rule `R_t = 1` is an equilibrium. With
`K = g_t − τ_tⁿn_t + b_t`, the rule (16.16.18) at `t + 1` and (16.16.20) give
`P_{t+1}(s)b_{t+1}(s) = P_tK`; with the prices (16.16.13a) `q(s) = βπ(s)u₁(s)/u₁` (as
`u₁ = u₂`) and the nonmonetary budget (16.16.11) `∑ q b_{t+1} = K`, the nominal rate
(16.16.7) is `1`. (The book's display drops `n_t` twice, writing `g_t − τ_tⁿ`.) -/
theorem ck_R_one {β P u1 K : ℝ} {pc u1s bs Ps : S → ℝ} (hP : 0 < P) (hu : u1 ≠ 0) (hK : K ≠ 0)
    (hb : ∀ s, bs s ≠ 0) (hrule : ∀ s, Ps s * bs s = P * K)
    (hbud : ∑ s, β * pc s * u1s s / u1 * bs s = K) :
    (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) = 1 := by
  have hPs : ∀ s, Ps s = P * K / bs s := fun s => by
    rw [eq_div_iff (hb s)]
    exact hrule s
  have e : β * ∑ s, pc s * u1s s / Ps s =
      u1 / (P * K) * ∑ s, β * pc s * u1s s / u1 * bs s := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hPs]
    have := hb s
    field_simp
  rw [e, hbud]
  have hP' := hP.ne'
  field_simp

omit [Fintype S] in
/-- LS, pp. 721–722, why Assumption 2 is needed: the rule (16.16.18) sets
`P_{t+1}(s)b_{t+1}(s)` equal to one number `N` at all successors `s`; with positive price
levels, real debt cannot be positive in one successor state and negative in another. -/
theorem ck_sign_problem {N : ℝ} {Ps bs : S → ℝ} (hP : ∀ s, 0 < Ps s)
    (hrule : ∀ s, Ps s * bs s = N) (s1 s2 : S) : ¬ (0 < bs s1 ∧ bs s2 < 0) := by
  rintro ⟨h1, h2⟩
  have a := mul_pos (hP s1) h1
  have b := mul_neg_of_pos_of_neg (hP s2) h2
  rw [hrule] at a b
  linarith

/-- **(16.17.1)** (LS, p. 728): solving the rule (16.16.18) for `b_t` and substituting into
(16.16.17): the beginning-of-period nominal liabilities over the price level equal the real value
`V` of current and future surpluses. -/
theorem eq_16_17_1 {P b Pm1 Dm1 M B V : ℝ} (hP : P ≠ 0) (hrule : P * b = Pm1 * Dm1 + M + B)
    (h1617 : b = V) : (M + B + Pm1 * Dm1) / P = V := by
  rw [← h1617, div_eq_iff hP]
  linarith

/-- LS, §16.17.2–§16.17.3, pp. 729–730: the nominal rate (16.16.7) is unchanged when all price
levels are multiplied by `κ ≠ 0`. -/
theorem fp_scale_R {β κ P u1 : ℝ} {pc u1s Ps : S → ℝ} (hκ : κ ≠ 0) :
    (u1 / (κ * P)) / (β * ∑ s, pc s * u1s s / (κ * Ps s)) =
      (u1 / P) / (β * ∑ s, pc s * u1s s / Ps s) := by
  have e : β * ∑ s, pc s * u1s s / (κ * Ps s) = κ⁻¹ * (β * ∑ s, pc s * u1s s / Ps s) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by field_simp
  rw [e]
  rcases eq_or_ne (β * ∑ s, pc s * u1s s / Ps s) 0 with hX | hX
  · simp [hX]
  · field_simp

/-- LS, §16.17.2, p. 729: multiplying money, bonds and prices by `κ > 0` preserves the
cash-in-advance constraint (16.16.4) and the government budget (16.16.8); in particular the
quantity equation `P₀c₁₀ = M₁` scales: a time-0 open-market operation raises all prices
proportionately. -/
theorem fp_scale_budget {κ P c1 M' M B B' R Pm1 Dm1 : ℝ} (hκ : 0 < κ) :
    (κ * P * c1 ≤ κ * M' ↔ P * c1 ≤ M') ∧
      (κ * M' - κ * M + κ * B' / R = κ * B + κ * Pm1 * Dm1 ↔ M' - M + B' / R = B + Pm1 * Dm1) := by
  constructor
  · rw [mul_assoc]
    exact mul_le_mul_iff_of_pos_left hκ
  · constructor
    · intro h
      have : κ * (M' - M + B' / R) = κ * (B + Pm1 * Dm1) := by
        rw [mul_div_assoc] at h
        linarith
      exact mul_left_cancel₀ hκ.ne' this
    · intro h
      rw [mul_div_assoc]
      linear_combination κ * h

/-- LS, §16.17.3, pp. 730–731: sunspot indeterminacy under an interest-rate peg. Given the peg
and `P_t`, (16.16.7) fixes only `∑ a(s)/P_{t+1}(s)` (`a = βπu₁ > 0`); with two successor states
there are infinitely many positive price pairs with `a₁/P₁ + a₂/P₂ = V`. -/
theorem fp_sunspot {a1 a2 V : ℝ} (ha1 : 0 < a1) (ha2 : 0 < a2) (hV : 0 < V) :
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ a1 / p.1 + a2 / p.2 = V}.Infinite := by
  let f : ℝ → ℝ × ℝ := fun y => (1 / y, a2 / (V - a1 * y))
  have hinj : Set.InjOn f (Set.Ioo 0 (V / a1)) := by
    intro y _ y' _ hyy
    have := congrArg Prod.fst hyy
    simpa [f] using this
  have hmaps : f '' Set.Ioo 0 (V / a1) ⊆
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ a1 / p.1 + a2 / p.2 = V} := by
    rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have hy : a1 * y < V := by rwa [lt_div_iff₀ ha1, mul_comm] at hy1
    have hpos : 0 < V - a1 * y := by linarith
    refine ⟨one_div_pos.2 hy0, div_pos ha2 hpos, ?_⟩
    simp only [f]
    field_simp
    ring
  exact ((Set.Ioo_infinite (div_pos hV ha1)).image hinj).mono hmaps

/-- LS, §16.17.4, p. 731: with `R > 1` and `λ > 0`, (16.16.5d,e) give `μ = λ(1 − 1/R) > 0`, so
the cash-in-advance constraint binds (complementary slackness) and `P_t = M_{t+1}/c_{1t}`. -/
theorem fp_cia_binds {lam μ lamN R P c1 M' : ℝ} (hR : 1 < R) (hl : 0 < lam) (hc : c1 ≠ 0)
    (h5d : lam = μ + lamN) (h5e : lam / R = lamN) (hcs : μ * (M' - P * c1) = 0) :
    0 < μ ∧ P = M' / c1 := by
  have hR0 : 0 < R := by linarith
  have hμ : μ = lam * (1 - 1 / R) := by rw [← h5e] at h5d; field_simp at h5d ⊢; linarith
  have hpos : 0 < μ := by
    rw [hμ]
    have : 1 / R < 1 := by rw [div_lt_one hR0]; exact hR
    exact mul_pos hl (by linarith)
  refine ⟨hpos, ?_⟩
  have := (mul_eq_zero.1 hcs).resolve_left hpos.ne'
  rw [eq_div_iff hc]
  linarith

/-- **(16.17.4)** (LS, p. 731): the fiscal rule `τ^h = M_t/P_t − c_{1t}` together with the
cash-in-advance constraint at equality, `M_{t+1} = P_tc_{1t}`, is the budget (16.17.2),
`M_{t+1} − M_t = −P_tτ^h`. -/
theorem eq_16_17_4 {P M M' c1 τh : ℝ} (hP : P ≠ 0) (hrule : τh = M / P - c1)
    (hcia : M' = P * c1) : M' - M = -P * τh := by
  rw [hrule, hcia]
  field_simp
  ring

/-- LS, p. 731: for `t ≥ 1`, given the real transfer `τ^h` and `c_{1t}`, the fiscal rule
(16.17.4) with `M_t > 0` determines the price level: `P_t = M_t/(τ^h + c_{1t})`. -/
theorem fp_fiscal_determinate {M c1 τh P P' : ℝ} (hM : 0 < M) (hP : 0 < P) (hP' : 0 < P')
    (h : τh = M / P - c1) (h' : τh = M / P' - c1) : P = P' := by
  have e : M / P = M / P' := by linarith
  rw [div_eq_div_iff hP.ne' hP'.ne'] at e
  exact mul_left_cancel₀ hM.ne' (by linarith)

/-- **(16.17.5)** (LS, p. 732): at `t = 0`, with `M₀ = 0`, the fiscal rule is
`τ₀^h = −c₁₀`; every `P₀ > 0`, with `M₁ = P₀c₁₀`, satisfies (16.17.3), the cash-in-advance
constraint at equality and (16.17.4): the initial price level is indeterminate. -/
theorem eq_16_17_5 (c10 : ℝ) :
    {P0 : ℝ | 0 < P0 ∧ ∃ M1 τ0 : ℝ, τ0 = 0 / P0 - c10 ∧ M1 = -P0 * τ0 ∧ P0 * c10 = M1} =
      Set.Ioi 0 := by
  ext P0
  simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, P0 * c10, -c10, by simp, by ring, rfl⟩

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Zero tax on human capital; should all taxes be zero? (LS §16.18–§16.19, pp. 733–739)

Ljungqvist and Sargent (LS), §16.18 (Jones, Manuelli and Rossi, 1997) and §16.19. The
household accumulates human capital `h_{t+1} = (1 − δ_h)h_t + H(x_h, h, n_h)` (16.18.1) and
supplies efficiency units `e = M(x_m, h, n_m)` (16.18.2), `H`, `M` homogeneous of degree one in
`(x, h)`.

* Euler's theorem for degree-one homogeneity (`jm_euler_homog`); the household's conditions
  (16.18.5e,f) give (16.18.6) (`eq_16_18_6`); the present-value simplification (16.18.7)
  (`eq_16_18_7`), which with (16.18.6) and a transversality condition leaves the value of
  initial human capital (`jm_pv_human_capital`).
* Prices and taxes from the allocation (16.18.8a–d) (`eq_16_18_8`), the extra constraint
  (16.18.9) (`eq_16_18_9`) and the implementability condition (16.18.10) (`eq_16_18_10`).
* At a steady state of (16.18.12), `V_{nm} = V_{nh}` (`jm_V_n_equal`), (16.18.14)–(16.18.17)
  (`eq_16_18_14`, `eq_16_18_15`, `jm_steady_constraint`, `eq_16_18_16`, `eq_16_18_17`) and
  `τⁿ = τ^m = 0` (`jm_tau_zero`). The book substitutes (16.18.14) "into (16.18.13g)"; it goes
  into (16.18.13f), the condition for `h`.
* §16.19: the consumption tax (16.19.1)–(16.19.3) (`jm_V_derivs`, `eq_16_19_1`, `eq_16_19_2`,
  `eq_16_19_3`); `τ^c = 0` when `Φ = 0` and, for `Φ ≠ 0`, iff (16.19.4) (`jm_tau_c_first_best`,
  `eq_16_19_4`); the class `c^{1−σ}v(ℓ)/(1 − σ)` and `log c + v(ℓ)` satisfies (16.19.4)
  (`jm_crra_partials`, `jm_crra_class`, `jm_log_class`).
* The steady-state debt with zero taxes is `b = g/(β − 1)`, not the printed `βg/(β − 1)` (which
  is its market value `b/R`) (`jm_steady_debt`, `jm_steady_debt_printed_false`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, p. 734: Euler's theorem. If `H(κx, κh, n) = κH(x, h, n)` for `κ > 0` and the ray
derivative at `κ = 1` is `H_x x + H_h h` (chain rule), then `H = H_x x + H_h h`; so (16.18.1)
reads `h_{t+1} = (1 − δ_h)h_t + H_x x_h + H_h h_t`, and likewise `M = M_x x_m + M_h h`. -/
theorem jm_euler_homog {H : ℝ → ℝ → ℝ → ℝ} {x h n Hx Hh : ℝ}
    (hhom : ∀ κ > 0, H (κ * x) (κ * h) n = κ * H x h n)
    (hd : HasDerivAt (fun κ => H (κ * x) (κ * h) n) (Hx * x + Hh * h) 1) :
    H x h n = Hx * x + Hh * h := by
  have hev : (fun κ => κ * H x h n) =ᶠ[𝓝 1] fun κ => H (κ * x) (κ * h) n := by
    filter_upwards [Ioi_mem_nhds one_pos] with κ hκ
    rw [hhom κ hκ]
  have h1 : HasDerivAt (fun κ => H (κ * x) (κ * h) n) (1 * H x h n) 1 :=
    ((hasDerivAt_id (1 : ℝ)).mul_const (H x h n)).congr_of_eventuallyEq hev.symm
  rw [one_mul] at h1
  exact h1.unique hd

/-- **(16.18.6)** (LS, p. 734): substituting (16.18.5e) `λq_t⁰ = α_tH_x(t)` (at `t` and `t + 1`)
into (16.18.5f), `q_t⁰/H_x(t) = q_{t+1}⁰{[1 − δ_h + H_h(t+1)]/H_x(t+1)
+ (1 − τ_{t+1}ⁿ)w_{t+1}M_h(t+1)}`. -/
theorem eq_16_18_6 {lam q q' α α' Hx Hx' Hh' τ' w' Mh' δh : ℝ} (hl : lam ≠ 0) (hx : Hx ≠ 0)
    (hx' : Hx' ≠ 0) (h5e : lam * q = α * Hx) (h5e' : lam * q' = α' * Hx')
    (h5f : -α + lam * q' * (1 - τ') * w' * Mh' + α' * (1 - δh + Hh') = 0) :
    q / Hx = q' * ((1 - δh + Hh') / Hx' + (1 - τ') * w' * Mh') := by
  have ea : α = lam * q / Hx := by rw [h5e]; field_simp
  have ea' : α' = lam * q' / Hx' := by rw [h5e']; field_simp
  rw [ea, ea'] at h5f
  have : lam * (q' * ((1 - δh + Hh') / Hx' + (1 - τ') * w' * Mh') - q / Hx) = 0 := by
    rw [← h5f]
    ring
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hl)).symm

/-- **(16.18.7)** (LS, p. 734), finite horizon: with `e = M_x x_m + M_h h` and
`x_h = [h_{t+1} − (1 − δ_h + H_h)h_t]/H_x` (homogeneity) and (16.18.5d)
`(1 − τⁿ)wM_x = 1 + τ^m`, the sum on the right of (16.18.4) up to `T` is
`a₀h₀ − ∑_{t=1}^{T} h_t[q_{t−1}⁰/H_x(t−1) − a_t] − q_T⁰h_{T+1}/H_x(T)`, where
`a_t = q_t⁰{[1 − δ_h + H_h(t)]/H_x(t) + (1 − τ_tⁿ)w_tM_h(t)}`. -/
theorem eq_16_18_7 {δh : ℝ} {q τ w Mx Mh xm τm h Hx Hh : ℕ → ℝ}
    (h5d : ∀ t, (1 - τ t) * w t * Mx t = 1 + τm t) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t * (Mx t * xm t + Mh t * h t) -
        (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) / Hx t) =
      q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0 -
        ∑ t ∈ Finset.range T, h (t + 1) * (q t / Hx t -
          q (t + 1) * ((1 - δh + Hh (t + 1)) / Hx (t + 1) + (1 - τ (t + 1)) * w (t + 1) *
            Mh (t + 1))) - q T * h (T + 1) / Hx T := by
  induction T with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero]
    linear_combination q 0 * xm 0 * h5d 0
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    linear_combination q (T + 1) * xm (T + 1) * h5d (T + 1)

/-- LS, pp. 734–735: with (16.18.6) the braces of (16.18.7) vanish, and if
`q_T⁰h_{T+1}/H_x(T) → 0` the right side of (16.18.4) is the value of initial human capital,
`a₀h₀`. -/
theorem jm_pv_human_capital {δh : ℝ} {q τ w Mx Mh xm τm h Hx Hh : ℕ → ℝ}
    (h5d : ∀ t, (1 - τ t) * w t * Mx t = 1 + τm t)
    (h186 : ∀ t, q t / Hx t =
      q (t + 1) * ((1 - δh + Hh (t + 1)) / Hx (t + 1) + (1 - τ (t + 1)) * w (t + 1) * Mh (t + 1)))
    (htvc : Tendsto (fun T => q T * h (T + 1) / Hx T) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t *
        (Mx t * xm t + Mh t * h t) - (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) /
        Hx t)) atTop (𝓝 (q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0)) := by
  have e : ∀ T, ∑ t ∈ Finset.range (T + 1), q t * ((1 - τ t) * w t *
        (Mx t * xm t + Mh t * h t) - (1 + τm t) * xm t - (h (t + 1) - (1 - δh + Hh t) * h t) /
        Hx t) = q 0 * ((1 - δh + Hh 0) / Hx 0 + (1 - τ 0) * w 0 * Mh 0) * h 0 -
          q T * h (T + 1) / Hx T := by
    intro T
    rw [eq_16_18_7 h5d T, Finset.sum_eq_zero fun t _ => by rw [h186 t, sub_self, mul_zero],
      sub_zero]
  simp_rw [e]
  simpa using (tendsto_const_nhds (x := q 0 * ((1 - δh + Hh 0) / Hx 0 +
    (1 - τ 0) * w 0 * Mh 0) * h 0)).sub htvc

/-- **(16.18.8a–d)** (LS, p. 735): from (16.18.5a–e) with `w = F_e`, `q₀⁰ = 1` and zero
time-0 taxes (so `λ = u_c(0)`), and `b = βᵗ`: (a) `q = βᵗu_c/[u_c(0)(1 + τ^c)]`,
(b) `(1 + τ^c)u_ℓ/u_c = (1 − τⁿ)F_eM_n`, (c) `(1 + τ^c)u_ℓ/u_c = H_n/H_x`,
(d) `1 + τ^m = (1 − τⁿ)F_eM_x`. -/
theorem eq_16_18_8 {b uc ul uc0 q τc τn τm Fe Mn Mx Hn Hx α : ℝ} (hb : b ≠ 0) (huc : uc ≠ 0)
    (huc0 : uc0 ≠ 0) (hq : q ≠ 0) (hc : 1 + τc ≠ 0) (hx : Hx ≠ 0)
    (h5a : b * uc = uc0 * q * (1 + τc)) (h5b : b * ul = uc0 * q * (1 - τn) * Fe * Mn)
    (h5c : b * ul = α * Hn) (h5d : uc0 * q * ((1 - τn) * Fe * Mx - (1 + τm)) = 0)
    (h5e : uc0 * q = α * Hx) :
    q = b * uc / (uc0 * (1 + τc)) ∧ (1 + τc) * ul / uc = (1 - τn) * Fe * Mn ∧
      (1 + τc) * ul / uc = Hn / Hx ∧ 1 + τm = (1 - τn) * Fe * Mx := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero huc0 hc)]
    linarith
  · rw [div_eq_iff huc]
    refine mul_left_cancel₀ hb ?_
    linear_combination (1 + τc) * h5b - (1 - τn) * Fe * Mn * h5a
  · rw [div_eq_iff huc]
    refine mul_left_cancel₀ hb ?_
    have hα : α = uc0 * q / Hx := by rw [h5e]; field_simp
    rw [hα] at h5c
    linear_combination (1 + τc) * h5c - Hn / Hx * h5a
  · have := (mul_eq_zero.1 h5d).resolve_left (mul_ne_zero huc0 hq)
    linarith

/-- **(16.18.9)** (LS, p. 736): the extra constraint. With (16.18.8a,c) at dates `t − 1` (`p`)
and `t`, (16.18.8b) at `t`, and (16.18.6) between them (`bp = β^{t−1}`):
`u_ℓ(t−1)H_n(t) = βu_ℓ(t)H_n(t−1)[1 − δ_h + H_h(t) + H_n(t)M_h(t)/M_n(t)]`. -/
theorem eq_16_18_9 {β bp U0 δh ucp ulp τcp Hnp Hxp qp uct ult τct τnt Fet Mnt Hnt Hxt Hht Mht
    qt : ℝ} (hβ : β ≠ 0) (hbp : bp ≠ 0) (hU0 : U0 ≠ 0) (hcp : 1 + τcp ≠ 0) (hct : 1 + τct ≠ 0)
    (hucp : ucp ≠ 0) (huct : uct ≠ 0) (hHnp : Hnp ≠ 0) (hHnt : Hnt ≠ 0) (hxp : Hxp ≠ 0)
    (hxt : Hxt ≠ 0) (hMn : Mnt ≠ 0)
    (h8ap : qp = bp * ucp / (U0 * (1 + τcp))) (h8at : qt = β * bp * uct / (U0 * (1 + τct)))
    (h8cp : (1 + τcp) * ulp / ucp = Hnp / Hxp) (h8ct : (1 + τct) * ult / uct = Hnt / Hxt)
    (h8bt : (1 + τct) * ult / uct = (1 - τnt) * Fet * Mnt)
    (h186 : qp / Hxp = qt * ((1 - δh + Hht) / Hxt + (1 - τnt) * Fet * Mht)) :
    ulp * Hnt = β * ult * Hnp * (1 - δh + Hht + Hnt * Mht / Mnt) := by
  have e1 : qp / Hxp = bp * ulp / (U0 * Hnp) := by
    have : ulp = Hnp * ucp / (Hxp * (1 + τcp)) := by
      field_simp at h8cp ⊢
      linarith
    rw [h8ap, this]
    field_simp
  have e2 : qt = β * bp * ult * Hxt / (U0 * Hnt) := by
    have : uct = (1 + τct) * ult * Hxt / Hnt := by
      field_simp at h8ct ⊢
      linarith
    rw [h8at, this]
    field_simp
  have e3 : (1 - τnt) * Fet = Hnt / (Hxt * Mnt) := by
    rw [h8ct] at h8bt
    field_simp at h8bt ⊢
    linarith
  have e3' : (1 - τnt) * Fet * Mht = Hnt / (Hxt * Mnt) * Mht := by rw [e3]
  rw [e1, e2, e3'] at h186
  have key : ulp * Hnt - β * ult * Hnp * (1 - δh + Hht + Hnt * Mht / Mnt) =
      (U0 * Hnp * Hnt / bp) * (bp * ulp / (U0 * Hnp) - β * bp * ult * Hxt / (U0 * Hnt) *
        ((1 - δh + Hht) / Hxt + Hnt / (Hxt * Mnt) * Mht)) := by
    field_simp
  rw [← sub_eq_zero, key, h186, sub_self, mul_zero]

/-- **(16.18.10)** (LS, p. 736): with (16.18.8a) `q_t⁰(1 + τ_t^c) = βᵗu_c(t)/u_c(0)`, the
budget (16.18.4) with the right side simplified by (16.18.7) to
`a₀h₀ + [F_k(0) + 1 − δ_k]k₀ + b₀` becomes `∑ βᵗu_c(t)c_t = Ã` with
`Ã = u_c(0){a₀h₀ + [F_k(0) + 1 − δ_k]k₀ + b₀}`. -/
theorem eq_16_18_10 {β uc0 A0 : ℝ} {q τc uc c : ℕ → ℝ} (huc0 : uc0 ≠ 0)
    (h8a : ∀ t, q t * (1 + τc t) = β ^ t * uc t / uc0)
    (hPV : HasSum (fun t => q t * (1 + τc t) * c t) A0) :
    HasSum (fun t => β ^ t * uc t * c t) (uc0 * A0) := by
  have e : (fun t => β ^ t * uc t * c t) = fun t => uc0 * (q t * (1 + τc t) * c t) := by
    funext t
    rw [h8a]
    field_simp
  rw [e]
  exact hPV.mul_left uc0

/-- LS, p. 737: `V(c, n_m, n_h, Φ)` (16.18.11) depends on `n_m, n_h` only through
`ℓ = 1 − n_m − n_h`, so with `V = W(n_m + n_h)` the two partials coincide:
`V_{nm} = V_{nh} = W'`. -/
theorem jm_V_n_equal {W : ℝ → ℝ} {W' nm nh : ℝ} (hW : HasDerivAt W W' (nm + nh)) :
    HasDerivAt (fun x => W (x + nh)) W' nm ∧ HasDerivAt (fun y => W (nm + y)) W' nh := by
  constructor
  · exact hW.comp_add_const nm nh
  · exact hW.comp_const_add nm nh

/-- **(16.18.14)** (LS, p. 737): with `V_{nm} = V_{nh}`, (16.18.13b,c) give
`θ/ν = H_n/(F_eM_n)`. -/
theorem eq_16_18_14 {θ ν Vnm Vnh Fe Mn Hn : ℝ} (hν : ν ≠ 0) (hFM : Fe * Mn ≠ 0)
    (heq : Vnm = Vnh) (h13b : Vnm = -θ * Fe * Mn) (h13c : Vnh = -ν * Hn) :
    θ / ν = Hn / (Fe * Mn) := by
  rw [div_eq_div_iff hν hFM]
  linarith

/-- **(16.18.15)** (LS, p. 737): substituting (16.18.14) into the `h` condition (16.18.13f)
`1 = β[1 − δ_h + H_h + (θ/ν)F_eM_h]` (the book says "(16.18.13g)", which is the `k` condition):
`1 = β[1 − δ_h + H_h + H_nM_h/M_n]`. -/
theorem eq_16_18_15 {β θ ν δh Hh Fe Mh Mn Hn : ℝ} (hFe : Fe ≠ 0) (hMn : Mn ≠ 0)
    (h13f : 1 = β * (1 - δh + Hh + θ / ν * Fe * Mh)) (h14 : θ / ν = Hn / (Fe * Mn)) :
    1 = β * (1 - δh + Hh + Hn * Mh / Mn) := by
  have e : Hn / (Fe * Mn) * Fe * Mh = Hn * Mh / Mn := by field_simp
  rw [h14, e] at h13f
  exact h13f

/-- LS, p. 737: at a steady state (`u_ℓ`, `H_n` constant, `u_ℓH_n ≠ 0`) the constraint (16.18.9)
is (16.18.15); so it is satisfied at a steady state of (16.18.12). -/
theorem jm_steady_constraint {β δh ul Hn Hh Mh Mn : ℝ} (h : ul * Hn ≠ 0) :
    ul * Hn = β * ul * Hn * (1 - δh + Hh + Hn * Mh / Mn) ↔
      1 = β * (1 - δh + Hh + Hn * Mh / Mn) := by
  constructor
  · intro e
    refine mul_left_cancel₀ h ?_
    linear_combination e
  · intro e
    linear_combination (ul * Hn) * e

/-- **(16.18.16)** (LS, p. 737): substituting (16.18.13e) `θ = νH_x` into (16.18.14):
`H_x = H_n/(F_eM_n)`. -/
theorem eq_16_18_16 {θ ν Hx Hn Fe Mn : ℝ} (hν : ν ≠ 0) (h13e : θ = ν * Hx)
    (h14 : θ / ν = Hn / (Fe * Mn)) : Hx = Hn / (Fe * Mn) := by
  rw [← h14, h13e]
  field_simp

/-- **(16.18.17)** (LS, p. 737): at a steady state (16.18.8b,c) give
`(1 − τⁿ)H_x = H_n/(F_eM_n)`. -/
theorem eq_16_18_17 {τc τn ul uc Fe Mn Hn Hx : ℝ} (hFM : Fe * Mn ≠ 0) (hx : Hx ≠ 0)
    (h8b : (1 + τc) * ul / uc = (1 - τn) * Fe * Mn) (h8c : (1 + τc) * ul / uc = Hn / Hx) :
    (1 - τn) * Hx = Hn / (Fe * Mn) := by
  rw [h8b] at h8c
  rw [eq_div_iff hFM]
  field_simp at h8c
  linarith

/-- LS, pp. 737–738: (16.18.16) and (16.18.17) give `τⁿ = 0`; then (16.18.8d) and (16.18.13d)
`1 = F_eM_x` give `τ^m = 0`. -/
theorem jm_tau_zero {τn τm Hx Hn Fe Mn Mx : ℝ} (hx : Hx ≠ 0) (h16 : Hx = Hn / (Fe * Mn))
    (h17 : (1 - τn) * Hx = Hn / (Fe * Mn)) (h8d : 1 + τm = (1 - τn) * Fe * Mx)
    (h13d : 1 = Fe * Mx) : τn = 0 ∧ τm = 0 := by
  have hn : τn = 0 := by
    rw [← h16] at h17
    have : τn * Hx = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hx
  refine ⟨hn, ?_⟩
  rw [hn, sub_zero, one_mul, ← h13d] at h8d
  linarith

/-- LS, p. 738: the partial derivatives of `V = u(c, 1 − n) + Φu_c(c, 1 − n)c` (16.18.11):
`V_c = u_c + Φ(u_c + u_cc c)` and `V_{nm} = −(u_ℓ + Φu_cℓ c)`. -/
theorem jm_V_derivs {Φ c n uc ucc ul ucl : ℝ} {U Uc : ℝ → ℝ} {U' Uc' : ℝ → ℝ}
    (hU : HasDerivAt U uc c) (hUc : HasDerivAt Uc ucc c) (h1 : Uc c = uc)
    (hU' : HasDerivAt U' (-ul) n) (hUc' : HasDerivAt Uc' (-ucl) n) :
    HasDerivAt (fun x => U x + Φ * (Uc x * x)) (uc + Φ * (uc + ucc * c)) c ∧
      HasDerivAt (fun y => U' y + Φ * (Uc' y * c)) (-(ul + Φ * ucl * c)) n := by
  constructor
  · have := hU.add ((hUc.mul (hasDerivAt_id' c)).const_mul Φ)
    convert this using 1
    rw [h1]
    ring
  · have := hU'.add ((hUc'.mul_const c).const_mul Φ)
    convert this using 1
    ring

/-- **(16.19.1)** (LS, p. 738): (16.18.8b) with `τⁿ = 0`, `1 + τ^c = (u_c/u_ℓ)F_eM_n`. -/
theorem eq_16_19_1 {τc ul uc Fe Mn : ℝ} (hul : ul ≠ 0) (huc : uc ≠ 0)
    (h8b : (1 + τc) * ul / uc = (1 - 0) * Fe * Mn) : 1 + τc = uc / ul * (Fe * Mn) := by
  field_simp at h8b ⊢
  linarith

/-- **(16.19.2)** (LS, p. 738): (16.18.13a,b) `V_c = θ`, `V_{nm} = −θF_eM_n` give
`F_eM_n = −V_{nm}/V_c = (u_ℓ + Φu_cℓ c)/(u_c + Φ(u_c + u_cc c))`. -/
theorem eq_16_19_2 {θ Φ c uc ucc ul ucl Vc Vnm Fe Mn : ℝ} (hθ : θ ≠ 0)
    (hVc : Vc = uc + Φ * (uc + ucc * c)) (hVn : Vnm = -(ul + Φ * ucl * c)) (h13a : Vc = θ)
    (h13b : Vnm = -θ * Fe * Mn) :
    Fe * Mn = -Vnm / Vc ∧ Fe * Mn = (ul + Φ * ucl * c) / (uc + Φ * (uc + ucc * c)) := by
  have h1 : Fe * Mn = -Vnm / Vc := by
    rw [h13a, h13b]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1, hVn, hVc]
  ring

/-- **(16.19.3)** (LS, p. 738): combining (16.19.1) and (16.19.2),
`1 + τ^c = (u_cu_ℓ + Φu_cu_cℓ c)/(u_cu_ℓ + Φ(u_cu_ℓ + u_ccu_ℓ c))`. -/
theorem eq_16_19_3 {τc Φ c uc ucc ul ucl Fe Mn : ℝ} (hul : ul ≠ 0)
    (h1 : 1 + τc = uc / ul * (Fe * Mn))
    (h2 : Fe * Mn = (ul + Φ * ucl * c) / (uc + Φ * (uc + ucc * c))) :
    1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c)) := by
  rw [h1, h2]
  rcases eq_or_ne (uc + Φ * (uc + ucc * c)) 0 with hd | hd
  · have : uc * ul + Φ * (uc * ul + ucc * ul * c) = ul * (uc + Φ * (uc + ucc * c)) := by ring
    rw [this, hd]
    simp
  · field_simp

/-- LS, p. 738: in the first best (`Φ = 0`), (16.19.3) gives `τ^c = 0`. -/
theorem jm_tau_c_first_best {τc Φ c uc ucc ul ucl : ℝ} (hΦ : Φ = 0) (h : uc * ul ≠ 0)
    (h3 : 1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c))) :
    τc = 0 := by
  subst hΦ
  simp only [zero_mul, add_zero, div_self h] at h3
  linarith

/-- **(16.19.4)** (LS, p. 738): for `Φ ≠ 0` (and a nonzero denominator in (16.19.3)),
`τ^c = 0` iff `u_cu_cℓ c = u_cu_ℓ + u_ccu_ℓ c`. -/
theorem eq_16_19_4 {τc Φ c uc ucc ul ucl : ℝ} (hΦ : Φ ≠ 0)
    (hD : uc * ul + Φ * (uc * ul + ucc * ul * c) ≠ 0)
    (h3 : 1 + τc = (uc * ul + Φ * uc * ucl * c) / (uc * ul + Φ * (uc * ul + ucc * ul * c))) :
    τc = 0 ↔ uc * ucl * c = uc * ul + ucc * ul * c := by
  rw [eq_div_iff hD] at h3
  constructor
  · intro h
    rw [h, add_zero, one_mul] at h3
    exact mul_left_cancel₀ hΦ (by linarith)
  · intro h
    have hND : uc * ul + Φ * (uc * ul + ucc * ul * c) = uc * ul + Φ * uc * ucl * c := by
      rw [← h]
      ring
    have : τc * (uc * ul + Φ * (uc * ul + ucc * ul * c)) = 0 := by
      linear_combination h3 - hND
    exact (mul_eq_zero.1 this).resolve_right hD

/-- LS, p. 738: for `u = c^{1−σ}v(ℓ)/(1 − σ)`, `σ ≠ 1`, `c > 0`: `u_c = c^{−σ}v` and
`u_cc = −σc^{−σ−1}v`. -/
theorem jm_crra_partials {σ c v : ℝ} (hσ : σ ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun x => x ^ (1 - σ) * v / (1 - σ)) (c ^ (-σ) * v) c ∧
      HasDerivAt (fun x => x ^ (-σ) * v) (-σ * c ^ (-σ - 1) * v) c := by
  constructor
  · have := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hc.ne')).mul_const v).div_const
      (1 - σ)
    convert this using 1
    rw [show 1 - σ - 1 = -σ by ring]
    have : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
    field_simp
  · simpa using (Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hc.ne')).mul_const v

/-- LS, p. 738: the class `u = c^{1−σ}v(ℓ)/(1 − σ)` satisfies (16.19.4): with `u_c = c^{−σ}v`,
`u_cc = −σc^{−σ−1}v`, `u_ℓ = c^{1−σ}v'/(1 − σ)`, `u_cℓ = c^{−σ}v'`,
`u_cu_cℓ c = u_cu_ℓ + u_ccu_ℓ c`. -/
theorem jm_crra_class {σ c v v' : ℝ} (hσ : σ ≠ 1) (hc : 0 < c) :
    (c ^ (-σ) * v) * (c ^ (-σ) * v') * c =
      (c ^ (-σ) * v) * (c ^ (1 - σ) * v' / (1 - σ)) +
        (-σ * c ^ (-σ - 1) * v) * (c ^ (1 - σ) * v' / (1 - σ)) * c := by
  have e1 : c ^ (1 - σ) = c ^ (-σ) * c := by
    rw [show 1 - σ = -σ + 1 by ring, Real.rpow_add_one hc.ne']
  have e2 : c ^ (-σ - 1) = c ^ (-σ) / c := Real.rpow_sub_one hc.ne' (-σ)
  have : 1 - σ ≠ 0 := sub_ne_zero.2 (Ne.symm hσ)
  rw [e1, e2]
  field_simp
  ring

/-- LS, p. 738: `u = log c + v(ℓ)` (`u_c = 1/c`, `u_cc = −1/c²`, `u_ℓ = v'`, `u_cℓ = 0`)
satisfies (16.19.4). -/
theorem jm_log_class {c v' : ℝ} (hc : c ≠ 0) :
    (1 / c) * 0 * c = (1 / c) * v' + (-1 / c ^ 2) * v' * c := by
  field_simp
  ring

/-- LS, p. 739: with zero taxes and `R = β⁻¹`, the government budget (16.2.5)
`g = b_{t+1}/R − b_t` at a constant debt gives `b = g/(β − 1)` (negative for `g > 0`); the
printed `βg/(β − 1)` is the end-of-period market value `b/R`. -/
theorem jm_steady_debt {β g b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (h : g = b / β⁻¹ - b) :
    b = g / (β - 1) ∧ b / β⁻¹ = β * g / (β - 1) ∧ (0 < g → b < 0) := by
  have hb1 : β - 1 ≠ 0 := by linarith
  have e : g = b * (β - 1) := by rw [h]; field_simp
  have hb : b = g / (β - 1) := by rw [e]; field_simp
  refine ⟨hb, by rw [hb]; field_simp, fun hg => ?_⟩
  rw [hb]
  exact div_neg_of_pos_of_neg hg (by linarith)

/-- LS, p. 739: the printed steady-state debt `b = βg/(β − 1)` is false: with `β = 1/2`, `g = 1`,
`b = g/(β − 1) = −2` solves (16.2.5) with zero taxes and `R = β⁻¹`, while `βg/(β − 1) = −1`. -/
theorem jm_steady_debt_printed_false :
    ∃ β g b : ℝ, 0 < β ∧ β < 1 ∧ g = b / β⁻¹ - b ∧ b ≠ β * g / (β - 1) :=
  ⟨1 / 2, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num⟩

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 16.3 and 16.4: Chamley's utility function and two labour inputs (LS, pp. 742–743)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16.

* **Exercise 16.3** (Chamley, 1986): for `u = c^{1−σ}/(1 − σ) + v(ℓ)` the function `V` of
  (16.5.7) has `V_c = Λu_c` with `Λ = 1 + Φ(1 − σ)` (`ea_crra_H`; for `σ = 1`, `u = log c + v(ℓ)`,
  `Λ = 1`, `exercise_16_3_log`). Comparing (16.5.9a) with the household's arbitrage condition
  (16.5.4) then gives `τ_t^k = 0` for all `t ≥ 2` (`exercise_16_3_a`); `τ_1^k` is not pinned to
  zero because (16.5.9c) contains `ΦA_c`. Under uncertainty, `V_c/u_c = Λ` at every node of date
  `t ≥ 1`, so the ex ante capital tax (16.11.1) is zero from `t = 2` on (`exercise_16_3_b`).
* **Exercise 16.4** (Jones, Manuelli and Rossi, 1997): with two labour inputs and
  `ℓ = 1 − n_1 − n_2`, the Ramsey conditions for `n_1, n_2` at `t ≥ 1` give `F_{n1} = F_{n2}` and
  equal labour taxes (`exercise_16_4_a`); at `t = 0` the derivatives `A_{n_i}` of the initial
  wealth term differ, and when `k` and `n_1` are complements while `k` and `n_2` are substitutes,
  labour `1` is taxed more heavily (`exercise_16_4_a_zero`). With separate leisures, equal taxes
  are equivalent to `u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` (`exercise_16_4_b`); in a steady state where
  this constraint binds the limiting capital tax is `τ^k = −μG_k/(θF_k)`, zero if and only if
  `F_{n1}F_{n2k} = F_{n2}F_{n1k}` (`exercise_16_4_c_foc`, `exercise_16_4_c`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.3, p. 742: for `u(c, ℓ) = log c + v(ℓ)` (`u_c = 1/c`, `u_ℓ = v'(ℓ)`) the
function `V` of (16.5.7) has `V_c = 1/c = u_c`, so `V_c/u_c = 1` (the case `σ = 1`). -/
theorem exercise_16_3_log {Φ x m : ℝ} {v v' : ℝ → ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => prV (fun c l => Real.log c + v l) (fun c _ => c⁻¹) (fun _ l => v' l)
      Φ y m) x⁻¹ x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 := (hasDerivAt_inv hx.ne').mul (hasDerivAt_id' x)
  have h3 := (h1.add_const (v (1 - m))).add ((h2.sub_const (v' (1 - m) * m)).const_mul Φ)
  unfold prV
  convert h3 using 1
  field_simp
  ring

/-- LS, Exercise 16.3(a), p. 742: if `V_c(t) = Λu_c(t)` for `t ≥ 1` with `Λ ≠ 0` (as for
`u = c^{1−σ}/(1 − σ) + v(ℓ)`, `ea_crra_H`), the Ramsey condition (16.5.9a)
`V_c(t) = βV_c(t+1)[F_k(t+1) + 1 − δ]` for `t ≥ 1`, the household's Euler equation
`u_c(t) = βu_c(t+1)R_t` and the arbitrage condition (16.5.4)
`R_t = (1 − τ_{t+1}^k)F_k(t+1) + 1 − δ` give `τ_t^k = 0` for all `t ≥ 2`. -/
theorem exercise_16_3_a {β δ Λ : ℝ} {uc Vc Fk R τk : ℕ → ℝ} (hβ : β ≠ 0) (hΛ : Λ ≠ 0)
    (huc : ∀ t, uc t ≠ 0) (hF : ∀ t, Fk t ≠ 0) (hH : ∀ t, 1 ≤ t → Vc t = Λ * uc t)
    (h9a : ∀ t, 1 ≤ t → Vc t = β * Vc (t + 1) * (Fk (t + 1) + 1 - δ))
    (hfoc : ∀ t, uc t = β * uc (t + 1) * R t)
    (hna : ∀ t, R t = (1 - τk (t + 1)) * Fk (t + 1) + 1 - δ) :
    ∀ t, 2 ≤ t → τk t = 0 := by
  intro t ht
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  have e1 := h9a s hs
  rw [hH s hs, hH (s + 1) (by omega)] at e1
  have e1' : uc s = β * uc (s + 1) * (Fk (s + 1) + 1 - δ) := by
    have : Λ * (uc s - β * uc (s + 1) * (Fk (s + 1) + 1 - δ)) = 0 := by
      linear_combination e1
    linarith [(mul_eq_zero.1 this).resolve_left hΛ]
  have e2 := hfoc s
  rw [hna s] at e2
  have : (β * uc (s + 1)) * (τk (s + 1) * Fk (s + 1)) = 0 := by linear_combination e2 - e1'
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hβ (huc _))
  · exact (mul_eq_zero.1 h).resolve_right (hF _)

/-- LS, Exercise 16.3(b), p. 742: under uncertainty, with `V_c/u_c = Λ > 0` at a node of date
`t ≥ 1` and at all its successors, (16.11.4) reads `u_cΛ = βE_t{u_c Λ[F_k + 1 − δ]}`; with the
prices (16.8.5b) and the no-arbitrage condition (16.8.6) the ex ante capital tax (16.11.1) at
`t + 1 ≥ 2` is zero. -/
theorem exercise_16_3_b {S : Type*} [Fintype S] {β δ uc Λ : ℝ} {pc ucs Fk τ p : S → ℝ}
    (hβ : 0 < β) (huc : 0 < uc) (hΛ : 0 < Λ) (hp : ∀ s, p s = β * pc s * ucs s / uc)
    (hpr : 0 < ∑ s, p s * Fk s) (hna : 1 = ∑ s, p s * ((1 - τ s) * Fk s + 1 - δ))
    (hω : 0 < ∑ s, pc s * (ucs s * (Fk s + 1 - δ)))
    (h114 : uc * Λ = β * ∑ s, pc s * ucs s * Λ * (Fk s + 1 - δ)) :
    (∑ s, p s * τ s * Fk s) / ∑ s, p s * Fk s = 0 := by
  have h := eq_16_11_6 (Hs := fun _ => Λ) hβ huc hΛ hp hpr hna hω h114
  have e : (∑ s, pc s * (ucs s * (Fk s + 1 - δ)) * Λ) / ∑ s, pc s * (ucs s * (Fk s + 1 - δ)) =
      Λ := by
    rw [← Finset.sum_mul, mul_div_right_comm, div_self hω.ne', one_mul]
  rw [e] at h
  exact le_antisymm (h.2.2 le_rfl) (h.1.2 le_rfl)

/-- LS, Exercise 16.4(a), p. 743: with `ℓ = 1 − n_1 − n_2`, `V` depends on `n_1 + n_2`, so for
`t ≥ 1` the Ramsey conditions are `V_n = −θF_{n1}` and `V_n = −θF_{n2}`; with `θ ≠ 0` they give
`F_{n1} = F_{n2}`, and the household's conditions `u_ℓ = u_c(1 − τ_iⁿ)F_{ni}` then give
`τ_1ⁿ = τ_2ⁿ`. -/
theorem exercise_16_4_a {θ Vn Fn1 Fn2 uc ul τ1 τ2 : ℝ} (hθ : θ ≠ 0) (huc : uc ≠ 0)
    (hF : Fn1 ≠ 0) (h1 : Vn = -θ * Fn1) (h2 : Vn = -θ * Fn2) (hh1 : ul = uc * (1 - τ1) * Fn1)
    (hh2 : ul = uc * (1 - τ2) * Fn2) : Fn1 = Fn2 ∧ τ1 = τ2 := by
  have hF12 : Fn1 = Fn2 := by
    have : θ * (Fn2 - Fn1) = 0 := by linear_combination h2 - h1
    linarith [(mul_eq_zero.1 this).resolve_left hθ]
  refine ⟨hF12, ?_⟩
  rw [← hF12] at hh2
  have : (uc * Fn1) * (τ2 - τ1) = 0 := by linear_combination hh2 - hh1
  linarith [(mul_eq_zero.1 this).resolve_left (mul_ne_zero huc hF)]

/-- LS, Exercise 16.4(a), p. 743, period `0`: the Ramsey conditions for `n_{i0}` are
`V_n(0) = −θ_0F_{ni}(0) + ΦA_{ni}` with `A_{ni} = u_c(0)(1 − τ_0^k)F_{kni}(0)k_0`. If `k` and
`n_1` are complements (`F_{kn1} > 0`) while `k` and `n_2` are substitutes (`F_{kn2} < 0`), and
`Φ, θ_0, u_c, u_ℓ, F_{n2}, (1 − τ_0^k)k_0 > 0`, then `F_{n1}(0) > F_{n2}(0)` and
`τ_{10}ⁿ > τ_{20}ⁿ`. -/
theorem exercise_16_4_a_zero {θ Φ Vn Fn1 Fn2 uc ul τ1 τ2 uc0 τk0 k0 Fkn1 Fkn2 : ℝ}
    (hθ : 0 < θ) (hΦ : 0 < Φ) (huc0 : 0 < uc0) (hk : 0 < (1 - τk0) * k0) (h1c : 0 < Fkn1)
    (h2c : Fkn2 < 0) (huc : 0 < uc) (hul : 0 < ul) (hF2 : 0 < Fn2)
    (h1 : Vn = -θ * Fn1 + Φ * (uc0 * (1 - τk0) * Fkn1 * k0))
    (h2 : Vn = -θ * Fn2 + Φ * (uc0 * (1 - τk0) * Fkn2 * k0))
    (hh1 : ul = uc * (1 - τ1) * Fn1) (hh2 : ul = uc * (1 - τ2) * Fn2) :
    Fn2 < Fn1 ∧ τ2 < τ1 := by
  have e : θ * (Fn1 - Fn2) = Φ * (uc0 * ((1 - τk0) * k0) * (Fkn1 - Fkn2)) := by
    linear_combination h1 - h2
  have hpos : 0 < Φ * (uc0 * ((1 - τk0) * k0) * (Fkn1 - Fkn2)) := by
    have : 0 < Fkn1 - Fkn2 := by linarith
    positivity
  have hF : Fn2 < Fn1 := by
    rw [← e] at hpos
    have := (pos_iff_pos_of_mul_pos hpos).1 hθ
    linarith
  refine ⟨hF, ?_⟩
  have hF1 : 0 < Fn1 := by linarith
  have ha : 0 < 1 - τ2 := by
    by_contra hc
    push Not at hc
    have : uc * (1 - τ2) * Fn2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos huc.le hc) hF2.le
    linarith
  by_contra hc
  push Not at hc
  have i1 : 0 < uc * (1 - τ2) * (Fn1 - Fn2) := mul_pos (mul_pos huc ha) (by linarith)
  have i2 : 0 ≤ uc * (τ2 - τ1) * Fn1 := mul_nonneg (mul_nonneg huc.le (by linarith)) hF1.le
  nlinarith

/-- LS, Exercise 16.4(b), p. 743: with leisures `ℓ_i = 1 − n_i` and the household's conditions
`u_{ℓi} = u_c(1 − τ_iⁿ)F_{ni}`, equal labour taxes `τ_1ⁿ = τ_2ⁿ` are equivalent to the
constraint `u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` of the hint (`u_c, F_{n1}, F_{n2} ≠ 0`). -/
theorem exercise_16_4_b {uc ul1 ul2 Fn1 Fn2 τ1 τ2 : ℝ} (huc : uc ≠ 0) (hF1 : Fn1 ≠ 0)
    (hF2 : Fn2 ≠ 0) (hh1 : ul1 = uc * (1 - τ1) * Fn1) (hh2 : ul2 = uc * (1 - τ2) * Fn2) :
    τ1 = τ2 ↔ ul1 * Fn2 = ul2 * Fn1 := by
  have e : ul1 * Fn2 - ul2 * Fn1 = uc * Fn1 * Fn2 * (τ2 - τ1) := by
    rw [hh1, hh2]; ring
  have hne : uc * Fn1 * Fn2 ≠ 0 := mul_ne_zero (mul_ne_zero huc hF1) hF2
  constructor
  · intro h; rw [h, sub_self, mul_zero, sub_eq_zero] at e; exact e
  · intro h
    rw [h, sub_self] at e
    linarith [(mul_eq_zero.1 e.symm).resolve_left hne]

/-- LS, Exercise 16.4(c), p. 743: the terms of the Ramsey Lagrangian involving `k_{t+1}`,
`−θ_t x + β{θ_{t+1}[F(x) + (1 − δ)x] + μ_{t+1}[u_{ℓ1}F_{n2}(x) − u_{ℓ2}F_{n1}(x)]}` (`μ` the
multiplier on the equal-tax constraint, `u_ℓ` independent of `k`), have the derivative
`−θ_t + β{θ_{t+1}[F_k + 1 − δ] + μ_{t+1}G_k}` with `G_k = u_{ℓ1}F_{n2k} − u_{ℓ2}F_{n1k}`. -/
theorem exercise_16_4_c_foc {β δ θ θ1 μ1 ul1 ul2 Fk Fn1k Fn2k x : ℝ} {F G1 G2 : ℝ → ℝ}
    (hF : HasDerivAt F Fk x) (h1 : HasDerivAt G1 Fn1k x) (h2 : HasDerivAt G2 Fn2k x) :
    HasDerivAt (fun y => -θ * y + β * (θ1 * (F y + (1 - δ) * y) +
        μ1 * (ul1 * G2 y - ul2 * G1 y)))
      (-θ + β * (θ1 * (Fk + 1 - δ) + μ1 * (ul1 * Fn2k - ul2 * Fn1k))) x := by
  have := ((hasDerivAt_id' x).const_mul (-θ)).add
    (((hF.add ((hasDerivAt_id' x).const_mul (1 - δ))).const_mul θ1 |>.add
      (((h2.const_mul ul1).sub (h1.const_mul ul2)).const_mul μ1)).const_mul β)
  convert this using 1
  ring

/-- LS, Exercise 16.4(c), p. 743: in a steady state where the equal-tax constraint binds
(`μ ≠ 0`), the Ramsey condition `θ = β{θ[F_k + 1 − δ] + μG_k}` and the household's
`1 = β[(1 − τ^k)F_k + 1 − δ]` give `τ^k = −μG_k/(θF_k)`; with the constraint
`u_{ℓ1}F_{n2} = u_{ℓ2}F_{n1}` and `u_{ℓ2}, F_{n2} ≠ 0`, the limiting capital tax is zero iff
`F_{n1}F_{n2k} = F_{n2}F_{n1k}`. -/
theorem exercise_16_4_c {β δ θ μ ul1 ul2 Fk Fn1 Fn2 Fn1k Fn2k τk : ℝ} (hβ : β ≠ 0)
    (hθ : θ ≠ 0) (hμ : μ ≠ 0) (hFk : Fk ≠ 0) (hul2 : ul2 ≠ 0) (hF2 : Fn2 ≠ 0)
    (hk : θ = β * (θ * (Fk + 1 - δ) + μ * (ul1 * Fn2k - ul2 * Fn1k)))
    (hhh : 1 = β * ((1 - τk) * Fk + 1 - δ)) (hcon : ul1 * Fn2 = ul2 * Fn1) :
    τk = -(μ * (ul1 * Fn2k - ul2 * Fn1k)) / (θ * Fk) ∧
      (τk = 0 ↔ Fn1 * Fn2k = Fn2 * Fn1k) := by
  have e : β * (θ * Fk * τk + μ * (ul1 * Fn2k - ul2 * Fn1k)) = 0 := by
    linear_combination θ * hhh - hk
  have e2 := (mul_eq_zero.1 e).resolve_left hβ
  have hτ : τk = -(μ * (ul1 * Fn2k - ul2 * Fn1k)) / (θ * Fk) := by
    rw [eq_div_iff (mul_ne_zero hθ hFk)]; linarith
  refine ⟨hτ, ?_⟩
  have eG : (ul1 * Fn2k - ul2 * Fn1k) * Fn2 = ul2 * (Fn1 * Fn2k - Fn2 * Fn1k) := by
    linear_combination Fn2k * hcon
  rw [hτ, div_eq_zero_iff, neg_eq_zero]
  constructor
  · rintro (h | h)
    · have hG := (mul_eq_zero.1 h).resolve_left hμ
      rw [hG, zero_mul] at eG
      linarith [(mul_eq_zero.1 eG.symm).resolve_left hul2]
    · exact absurd h (mul_ne_zero hθ hFk)
  · intro h
    left
    have : (ul1 * Fn2k - ul2 * Fn1k) * Fn2 = 0 := by rw [eG, sub_eq_zero.2 h, mul_zero]
    rw [(mul_eq_zero.1 this).resolve_right hF2, mul_zero]

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 16.5 and 16.6: tax smoothing with quasi-linear utility (LS, pp. 743–746)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16. Both exercises have
preferences linear in consumption and quadratic in labour and a linear technology, so the
interest rate is fixed at `β⁻¹` and the Ramsey problem separates across dates.

* **Exercise 16.6** (`c − u₁n − .5u₂n²`, `y = n`): in a competitive equilibrium `q_t = βᵗ` and
  `1 − τ_t = u₁ + u₂n_t` (`exercise_16_6_a`). Welfare is `∑βᵗ[w(n_t) − g_t]` with
  `w(n) = (1 − u₁)n − .5u₂n²` and tax revenue is `r(n) = τn = (1 − u₁)n − u₂n²`. For a multiplier
  `λ > −1/2`, `w + λr` is maximised at `n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂)`
  (`exercise_16_6_b_pointwise`), so a constant `n*` that balances the budget beats every
  budget-feasible plan (`exercise_16_6_b`): the Ramsey plan sets constant labour and a constant
  tax rate (tax smoothing). Sequences A `{0, g, 0, g, …}` and B `{βg, 0, βg, 0, …}` have the
  same present value `βg/(1 − β²)` (`exercise_16_6_c`), and on the side of the Laffer curve where
  `n*` lies revenue determines labour (`exercise_16_6_c_unique`), so the Ramsey tax rates are
  the same and the interest rate is `β⁻¹ − 1` in both equilibria.
* **Exercise 16.5** (`u = c − .5(1 − x)²`, the case `u₁ = 0`, `u₂ = 1`, `n = 1 − x`):
  `q_t = β`, `x_t = τ_t` (`exercise_16_5_a`); the sequence of budgets with `b₀ = 0` and
  `βᵗb_t → 0` gives the single intertemporal constraint (`exercise_16_5_b`); the Ramsey
  condition gives `τ_t = λ/(1 + 2λ)` at every date (`exercise_16_5_c_foc`), the constant tax is
  optimal (`exercise_16_5_c_optimal`) and solves `τ(1 − τ) = (1 − β)PV(g)` on the low side of the
  Laffer curve, `τ = (1 − √(1 − 4(1 − β)PV(g)))/2` (`exercise_16_5_closed`). For `β = .95`:
  in (c) `(1 − β)PV(g) = 19/195`, `τ = (1 − √(119/195))/2 ≈ .109405` (`exercise_16_5_c`); in
  (d) `(1 − β)PV(g) = 4/39`, `τ = (1 − √(23/39))/2 ≈ .116026` (`exercise_16_5_d`), larger
  because purchases come earlier. `τ = 0` iff `g ≡ 0` (`exercise_16_5_f`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- Present value of an alternating sequence: `∑βᵗ{a if t even, b if t odd} = (a + βb)/(1 − β²)`
for `0 ≤ β < 1` (used for the purchase sequences of Exercises 16.5 and 16.6). -/
theorem exercise_16_5_alternating_pv {β : ℝ} (a b : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * (if Even t then a else b)) ((a + β * b) / (1 - β ^ 2)) := by
  have hb2 : β ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (sq_nonneg β) hb2
  set f : ℕ → ℝ := fun t => β ^ t * (if Even t then a else b) with hf
  have he : HasSum (fun k : ℕ => f (2 * k)) (a * (1 - β ^ 2)⁻¹) := by
    have e : ∀ k : ℕ, f (2 * k) = a * (β ^ 2) ^ k := by
      intro k
      have hk : Even (2 * k) := even_two_mul k
      simp only [hf, hk, ↓reduceIte, pow_mul]
      ring
    simp_rw [e]
    exact hg.mul_left a
  have ho : HasSum (fun k : ℕ => f (2 * k + 1)) (β * b * (1 - β ^ 2)⁻¹) := by
    have e : ∀ k : ℕ, f (2 * k + 1) = β * b * (β ^ 2) ^ k := by
      intro k
      have hk : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      simp only [hf, hk, ↓reduceIte, pow_succ, pow_mul]
      ring
    simp_rw [e]
    exact hg.mul_left (β * b)
  have := he.even_add_odd ho
  rw [show (a + β * b) / (1 - β ^ 2) = a * (1 - β ^ 2)⁻¹ + β * b * (1 - β ^ 2)⁻¹ by ring]
  exact this

/-- LS, Exercise 16.6(a), p. 746: in a competitive equilibrium the household's first-order
conditions `βᵗ = λq_t` (consumption) and `βᵗ(u₁ + u₂n_t) = λq_t(1 − τ_t)` (labour), with
`q_0 = 1`, give `q_t = βᵗ` and `1 − τ_t = u₁ + u₂n_t`. -/
theorem exercise_16_6_a {β lam q u1 u2 n τ : ℝ} (t : ℕ) (hβ : β ≠ 0) (h0 : β ^ 0 = lam * 1)
    (hc : β ^ t = lam * q) (hn : β ^ t * (u1 + u2 * n) = lam * q * (1 - τ)) :
    q = β ^ t ∧ 1 - τ = u1 + u2 * n := by
  have hl : lam = 1 := by simpa using h0.symm
  subst hl
  have hq : q = β ^ t := by linarith
  refine ⟨hq, ?_⟩
  have e : β ^ t * ((u1 + u2 * n) - (1 - τ)) = 0 := by
    rw [hq] at hn; linear_combination hn
  linarith [(mul_eq_zero.1 e).resolve_left (pow_ne_zero t hβ)]

/-- LS, Exercise 16.6(b), p. 746: for `u₂ > 0` and `1 + 2λ > 0`, the period Lagrangian
`w(n) + λr(n)`, with `w(n) = (1 − u₁)n − .5u₂n²` and `r(n) = (1 − u₁)n − u₂n²`, is maximised at
`n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂)`; indeed `[w + λr](n*) − [w + λr](n) = (1/2 + λ)u₂(n − n*)²`. -/
theorem exercise_16_6_b_pointwise {u1 u2 lam : ℝ} (hu2 : 0 < u2) (hl : 0 < 1 + 2 * lam)
    (n : ℝ) :
    let ns := (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)
    ((1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2)) -
        ((1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2)) =
      (1 / 2 + lam) * u2 * (n - ns) ^ 2 ∧
    (1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2) ≤
      (1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2) := by
  intro ns
  have e : ((1 - u1) * ns - u2 / 2 * ns ^ 2 + lam * ((1 - u1) * ns - u2 * ns ^ 2)) -
      ((1 - u1) * n - u2 / 2 * n ^ 2 + lam * ((1 - u1) * n - u2 * n ^ 2)) =
      (1 / 2 + lam) * u2 * (n - ns) ^ 2 := by
    have hns : ns * ((1 + 2 * lam) * u2) = (1 + lam) * (1 - u1) := by
      have h1 : 1 + 2 * lam ≠ 0 := hl.ne'
      have h2 : u2 ≠ 0 := hu2.ne'
      exact div_mul_cancel₀ _ (mul_ne_zero h1 h2)
    linear_combination (n - ns) * hns
  refine ⟨e, ?_⟩
  have : 0 ≤ (1 / 2 + lam) * u2 * (n - ns) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) hu2.le) (sq_nonneg _)
  linarith

/-- LS, Exercise 16.6(b), p. 746: the Ramsey plan. Let `n*` maximise `w + λr` with `1 + 2λ > 0`
and balance the budget, `∑βᵗr(n*) = G` (`G` the present value of purchases). Every
budget-feasible labour plan, `∑βᵗr(n_t) = G`, has welfare `∑βᵗw(n_t) ≤ ∑βᵗw(n*)`: constant
labour and hence the constant tax `τ = 1 − u₁ − u₂n*` are optimal (tax smoothing). -/
theorem exercise_16_6_b {β u1 u2 lam G W : ℝ} {n : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hu2 : 0 < u2) (hl : 0 < 1 + 2 * lam)
    (hW : HasSum (fun t => β ^ t * ((1 - u1) * n t - u2 / 2 * n t ^ 2)) W)
    (hG : HasSum (fun t => β ^ t * ((1 - u1) * n t - u2 * n t ^ 2)) G)
    (hGs : HasSum (fun t : ℕ => β ^ t * ((1 - u1) * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2))
      - u2 * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) ^ 2)) G) :
    W ≤ ((1 - u1) * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) -
      u2 / 2 * ((1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2)) ^ 2) / (1 - β) := by
  set ns := (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2) with hns
  have hgeo := hasSum_geometric_of_lt_one hβ0 hβ1
  have hWs : HasSum (fun t : ℕ => β ^ t * ((1 - u1) * ns - u2 / 2 * ns ^ 2))
      (((1 - u1) * ns - u2 / 2 * ns ^ 2) / (1 - β)) := by
    have := hgeo.mul_right ((1 - u1) * ns - u2 / 2 * ns ^ 2)
    convert this using 1
    rw [div_eq_mul_inv, mul_comm]
  have h1 := hW.add (hG.mul_left lam)
  have h2 := hWs.add (hGs.mul_left lam)
  have hle := hasSum_le (fun t => ?_) h1 h2
  · linarith
  · have hp := (exercise_16_6_b_pointwise (u1 := u1) hu2 hl (n t)).2
    have hb : 0 ≤ β ^ t := pow_nonneg hβ0 t
    nlinarith [mul_le_mul_of_nonneg_left hp hb]

/-- LS, Exercise 16.6(c), p. 746: sequences A `g_t = {0, g, 0, g, …}` and
B `g_t = {βg, 0, βg, 0, …}` have the same present value `βg/(1 − β²)` at the Ramsey prices
`q_t = βᵗ`. -/
theorem exercise_16_6_c {β g : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * (if Even t then 0 else g)) (β * g / (1 - β ^ 2)) ∧
      HasSum (fun t : ℕ => β ^ t * (if Even t then β * g else 0)) (β * g / (1 - β ^ 2)) := by
  constructor
  · simpa using exercise_16_5_alternating_pv 0 g hβ0 hβ1
  · simpa using exercise_16_5_alternating_pv (β * g) 0 hβ0 hβ1

/-- LS, Exercise 16.6(c), p. 746: on the side of the Laffer curve `r(n) = (1 − u₁)n − u₂n²` at or
beyond its peak `n ≥ (1 − u₁)/(2u₂)` (where `n*` of `exercise_16_6_b_pointwise` lies), equal
revenue means equal labour; so equal present values of purchases give the same constant Ramsey
labour supply and tax rate. -/
theorem exercise_16_6_c_unique {u1 u2 n1 n2 : ℝ} (hu2 : 0 < u2) (h1 : (1 - u1) / (2 * u2) ≤ n1)
    (h2 : (1 - u1) / (2 * u2) ≤ n2)
    (hr : (1 - u1) * n1 - u2 * n1 ^ 2 = (1 - u1) * n2 - u2 * n2 ^ 2) : n1 = n2 := by
  have h1' : 1 - u1 ≤ 2 * u2 * n1 := by rwa [div_le_iff₀ (by positivity), mul_comm] at h1
  have h2' : 1 - u1 ≤ 2 * u2 * n2 := by rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have e : (n1 - n2) * ((1 - u1) - u2 * (n1 + n2)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · nlinarith

/-- LS, Exercise 16.6(b), p. 746: the Ramsey labour supply lies beyond the revenue peak. For
`u₁ < 1`, `u₂ > 0` and `1 + 2λ > 0`, `n* = (1 + λ)(1 − u₁)/((1 + 2λ)u₂) ≥ (1 − u₁)/(2u₂)`. -/
theorem exercise_16_6_b_beyond_peak {u1 u2 lam : ℝ} (hu1 : u1 < 1) (hu2 : 0 < u2)
    (hl : 0 < 1 + 2 * lam) :
    (1 - u1) / (2 * u2) ≤ (1 + lam) * (1 - u1) / ((1 + 2 * lam) * u2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 < 1 - u1 := by linarith
  nlinarith [mul_pos this hu2]

/-- LS, Exercise 16.5(a), p. 744: with `u = c − .5(1 − x)²`, `u_c = 1` and `u_x = 1 − x`; the
household's Euler equation `q_t u_c(t) = βu_c(t+1)` and labour condition
`(1 − τ_t)u_c = u_x` give `q_t = β` and `x_t = τ_t`. -/
theorem exercise_16_5_a {β q x τ : ℝ} (hq : q * 1 = β * 1) (hx : (1 - τ) * 1 = 1 - x) :
    q = β ∧ x = τ :=
  ⟨by linarith, by linarith⟩

/-- LS, Exercise 16.5(b), p. 744: if the budgets (2) hold with equality and `q_t = β`,
`c_t − (1 − x_t)(1 − τ_t) = b_t − βb_{t+1}`, then with `b₀ = 0` and `βᵗb_t → 0` the partial sums
of `∑βᵗ[c_t − (1 − x_t)(1 − τ_t)]` tend to `0`. -/
theorem exercise_16_5_b {β : ℝ} {c x τ b : ℕ → ℝ} (hb0 : b 0 = 0)
    (hbud : ∀ t, c t + β * b (t + 1) = (1 - τ t) * (1 - x t) + b t)
    (htvc : Tendsto (fun t => β ^ t * b t) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ t ∈ Finset.range T, β ^ t * (c t - (1 - x t) * (1 - τ t))) atTop
      (𝓝 0) := by
  have e : ∀ T, ∑ t ∈ Finset.range T, β ^ t * (c t - (1 - x t) * (1 - τ t)) =
      b 0 - β ^ T * b T := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      have := hbud T
      rw [pow_succ]
      linear_combination β ^ T * this
  simp_rw [e, hb0, zero_sub]
  simpa using htvc.neg

/-- LS, Exercise 16.5(c), p. 744: with `c_t = 1 − τ_t − g_t` (from (0) and (4)), the period
terms of the Ramsey Lagrangian `u + λ[τ(1 − τ) − g]` are
`L(τ) = 1 − τ − g − .5(1 − τ)² + λ[τ(1 − τ) − g]`, with derivative `−τ + λ(1 − 2τ)`; it vanishes
iff `τ = λ/(1 + 2λ)` (`1 + 2λ ≠ 0`), the same at every date. -/
theorem exercise_16_5_c_foc {lam g τ : ℝ} (hl : 1 + 2 * lam ≠ 0) :
    HasDerivAt (fun y => 1 - y - g - (1 - y) ^ 2 / 2 + lam * (y * (1 - y) - g))
      (-τ + lam * (1 - 2 * τ)) τ ∧ (-τ + lam * (1 - 2 * τ) = 0 ↔ τ = lam / (1 + 2 * lam)) := by
  constructor
  · have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) τ := by
      simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' τ)
    have h2 := HasDerivAt.add (HasDerivAt.sub (HasDerivAt.sub_const g h1)
      (HasDerivAt.div_const (h1.pow 2) 2))
      (HasDerivAt.const_mul lam (HasDerivAt.sub_const g (HasDerivAt.mul (hasDerivAt_id' τ) h1)))
    convert h2 using 1
    push_cast
    ring
  · rw [eq_div_iff hl]
    constructor <;> intro h <;> linarith

/-- LS, Exercise 16.5(c), p. 744: optimality of the constant tax. Let `1 + 2λ > 0`,
`τ* = λ/(1 + 2λ)`, and let `τ*` raise the present value `G` of purchases,
`∑βᵗτ*(1 − τ*) = G`. Every plan with `∑βᵗτ_t(1 − τ_t) = G` has
`∑βᵗ[(1 − τ_t) − .5(1 − τ_t)²] ≤ ∑βᵗ[(1 − τ*) − .5(1 − τ*)²]`: the Ramsey tax is constant. -/
theorem exercise_16_5_c_optimal {β lam G W : ℝ} {τ : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hl : 0 < 1 + 2 * lam)
    (hW : HasSum (fun t => β ^ t * ((1 - τ t) - 1 / 2 * (1 - τ t) ^ 2)) W)
    (hG : HasSum (fun t => β ^ t * (τ t * (1 - τ t))) G)
    (hGs : HasSum (fun t : ℕ => β ^ t * (lam / (1 + 2 * lam) * (1 - lam / (1 + 2 * lam)))) G) :
    W ≤ ((1 - lam / (1 + 2 * lam)) - 1 / 2 * (1 - lam / (1 + 2 * lam)) ^ 2) / (1 - β) := by
  have hns : (1 + lam) * (1 - 0) / ((1 + 2 * lam) * 1) = 1 - lam / (1 + 2 * lam) := by
    rw [sub_zero, mul_one, mul_one, eq_sub_iff_add_eq, ← add_div,
      show 1 + lam + lam = 1 + 2 * lam by ring, div_self hl.ne']
  have h := exercise_16_6_b (u1 := 0) (u2 := 1) (lam := lam) (G := G) (W := W)
    (n := fun t => 1 - τ t) hβ0 hβ1 one_pos hl ?_ ?_ ?_
  · rw [hns] at h
    convert h using 2
    ring
  · convert hW using 2; ring
  · convert hG using 2; ring
  · rw [hns]; convert hGs using 2; ring

/-- LS, Exercise 16.5(c), p. 744: a constant tax `τ ≤ 1/2` (the low side of the Laffer curve,
where `τ* = λ/(1 + 2λ) < 1/2` lies) with `τ(1 − τ) = R` is `τ = (1 − √(1 − 4R))/2`. -/
theorem exercise_16_5_closed {τ R : ℝ} (hτ : τ ≤ 1 / 2) (h : τ * (1 - τ) = R) :
    τ = (1 - Real.sqrt (1 - 4 * R)) / 2 := by
  have e : 1 - 4 * R = (1 - 2 * τ) ^ 2 := by rw [← h]; ring
  rw [e, Real.sqrt_sq (by linarith)]
  ring

/-- LS, Exercise 16.5(c), p. 744, with `β = .95` and `g = 0, .2, 0, .2, …`:
`(1 − β)PV(g) = 19/195` and the Ramsey tax `τ = (1 − √(119/195))/2` lies in
`(.10940, .10941)`. -/
theorem exercise_16_5_c {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (h : τ * (1 - τ) = (1 - 19 / 20) * (19 / 20 * (1 / 5) / (1 - (19 / 20) ^ 2))) :
    HasSum (fun t : ℕ => (19 / 20 : ℝ) ^ t * (if Even t then 0 else 1 / 5))
        (19 / 20 * (1 / 5) / (1 - (19 / 20) ^ 2)) ∧
      τ = (1 - Real.sqrt (119 / 195)) / 2 ∧ 0.10940 < τ ∧ τ < 0.10941 := by
  have hs := exercise_16_5_alternating_pv (β := (19 / 20 : ℝ)) 0 (1 / 5) (by norm_num)
    (by norm_num)
  refine ⟨by simpa using hs, ?_, ?_, ?_⟩
  · rw [exercise_16_5_closed hτ h]; norm_num
  · norm_num at h; nlinarith
  · norm_num at h; nlinarith

/-- LS, Exercise 16.5(d), p. 745, with `β = .95` and `g = .2, 0, .2, 0, …`:
`(1 − β)PV(g) = 4/39`, the Ramsey tax `τ = (1 − √(23/39))/2` lies in `(.11602, .11603)`, and
it exceeds the tax of part (c). -/
theorem exercise_16_5_d {τ τc : ℝ} (hτ : τ ≤ 1 / 2)
    (h : τ * (1 - τ) = (1 - 19 / 20) * (1 / 5 / (1 - (19 / 20) ^ 2)))
    (hc : τc < 0.10941) :
    HasSum (fun t : ℕ => (19 / 20 : ℝ) ^ t * (if Even t then 1 / 5 else 0))
        (1 / 5 / (1 - (19 / 20) ^ 2)) ∧
      τ = (1 - Real.sqrt (23 / 39)) / 2 ∧ 0.11602 < τ ∧ τ < 0.11603 ∧ τc < τ := by
  have hlo : 0.11602 < τ := by norm_num at h; nlinarith
  have hs := exercise_16_5_alternating_pv (β := (19 / 20 : ℝ)) (1 / 5) 0 (by norm_num)
    (by norm_num)
  refine ⟨by simpa using hs, ?_, hlo, ?_, by linarith⟩
  · rw [exercise_16_5_closed hτ h]; norm_num
  · norm_num at h; nlinarith

/-- LS, Exercise 16.5(f), p. 745: with `τ < 1` and `τ(1 − τ) = (1 − β)G`, `β < 1`, the Ramsey
tax is zero iff `G = 0`; with `g_t ≥ 0` and `β > 0`, `G = ∑βᵗg_t = 0` iff `g_t = 0` for all `t`. -/
theorem exercise_16_5_f {β G τ : ℝ} {g : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hτ : τ < 1)
    (h : τ * (1 - τ) = (1 - β) * G) (hg : ∀ t, 0 ≤ g t) (hG : HasSum (fun t => β ^ t * g t) G) :
    (τ = 0 ↔ G = 0) ∧ (G = 0 ↔ ∀ t, g t = 0) := by
  constructor
  · constructor
    · intro h0
      rw [h0, zero_mul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (by linarith)
    · intro h0
      rw [h0, mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (by linarith)
  · constructor
    · intro h0
      rw [h0] at hG
      have := (hasSum_zero_iff_of_nonneg (fun t => mul_nonneg (pow_nonneg hβ0.le t) (hg t))).1 hG
      intro t
      have ht := congrFun this t
      exact (mul_eq_zero.1 ht).resolve_left (pow_ne_zero t hβ0.ne')
    · intro h0
      have : (fun t => β ^ t * g t) = fun _ => 0 := funext fun t => by rw [h0 t, mul_zero]
      rw [this] at hG
      exact hG.unique hasSum_zero

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 16.7–16.9: comparing and replicating tax systems (LS, pp. 746–749)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16. Throughout, `R_t = r_t + 1 − δ`
is the gross return on capital, `D_t = (1 − τ_t^k)r_t + 1 − δ` its after-tax version.

* **Exercise 16.7**: labour and wealth taxes `{τⁿ, τ^a}` versus consumption and wealth taxes
  `{τ̃^c, τ̃^a}`, with `τ_0 = 0` and `b_0 = 0`. (b) In a steady state of the Ramsey plan the
  wealth tax is zero (`exercise_16_7_b`). (a, c, d) At the respective household prices the
  terms of both households' present-value budgets equal `βᵗ[u_c c − u_ℓ n]/u_c(0)`, so the two
  Ramsey problems have the same implementability condition and the same feasibility constraint,
  hence the same Ramsey allocation (`exercise_16_7_d`). (e) Supporting the same allocation
  requires `τ̃_t^c = τ_tⁿ/(1 − τ_tⁿ)` and
  `1 − τ̃_{t+1}^a = (1 − τ_{t+1}^a)(1 − τ_tⁿ)/(1 − τ_{t+1}ⁿ)` (`exercise_16_7_e`). (f) The
  second economy's prices are `q̃_t = (1 − τ_tⁿ)q_t` and its household budget is, term by term,
  the first economy's (`exercise_16_7_f`); in each economy the government's present-value
  budget is the household's one given feasibility.
* **Exercises 16.8 and 16.9**: with three taxes `{τ^c, τⁿ, τ^k}` the household's conditions
  involve only the wedges `(1 − τ_tⁿ)/(1 + τ_t^c)` and `D_{t+1}(1 + τ_t^c)/(1 + τ_{t+1}^c)`. Any
  path of capital taxes `τ'^k` can therefore replicate a given equilibrium, with
  `1 + τ_t'^c = κ(1 + τ_t^c)∏_{s=1}^t D_s'/D_s`, `1 − τ_t'ⁿ = (1 − τ_tⁿ)(1 + τ_t'^c)/(1 + τ_t^c)`
  and `κ` the ratio of the initial wealths (`exercise_16_8_a`): the Ramsey tax system is not
  unique. With `τ^c = 0`, `τⁿ = τ̂ⁿ`, `τ^k = τ̂^k` and `τ'^k = 0` this is part (b)
  (`exercise_16_8_b`); the replicating consumption tax rises and the labour tax falls every
  period (`exercise_16_8_c`). Conversely, freezing `τ^k = τ̂^k > 0` the Ramsey allocation is
  still implementable (Exercise 16.9(c), `exercise_16_8_a`), but once the Ramsey plan is
  stationary (`τ^k = 0`, constant `τ^c`) the required `1 + τ'^c` falls geometrically to zero
  (`exercise_16_9_c`).

The printed present-value budgets of Exercises 16.8 and 16.9 contain `r_0(1 − τ_t^k)`; the
initial wealth term is `[r_0(1 − τ_0^k) + 1 − δ]k_0 + b_0`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.7(b), p. 747: in a steady state the Ramsey condition (16.5.9a) with constant
`V_c ≠ 0` gives `1 = β(F_k + 1 − δ)`; the household's Euler equation with the wealth tax,
`u_c = βu_c(1 − τ^a)(r + 1 − δ)` with `r = F_k` and `u_c ≠ 0`, then gives `τ^a = 0`. -/
theorem exercise_16_7_b {β δ Vc uc Fk τa : ℝ} (hV : Vc ≠ 0) (huc : uc ≠ 0)
    (h9a : Vc = β * Vc * (Fk + 1 - δ)) (heul : uc = β * uc * ((1 - τa) * (Fk + 1 - δ))) :
    τa = 0 := by
  have e1 : β * (Fk + 1 - δ) = 1 := by
    have : Vc * (β * (Fk + 1 - δ) - 1) = 0 := by linear_combination -h9a
    linarith [(mul_eq_zero.1 this).resolve_left hV]
  have e2 : uc * τa * (β * (Fk + 1 - δ)) = uc * (β * (Fk + 1 - δ)) - uc := by
    linear_combination heul
  rw [e1] at e2
  have : uc * τa = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left huc

/-- LS, Exercise 16.7(a, c, d), pp. 747: in the first economy the household's conditions give
`q_t = βᵗu_c(t)/u_c(0)` and `u_ℓ/u_c = (1 − τ_tⁿ)w_t`; in the second economy
`q̃_t = βᵗu_c(t)/((1 + τ̃_t^c)u_c(0))` (with `τ̃_0^c = 0`) and `u_ℓ/u_c = w_t/(1 + τ̃_t^c)`. For
the same allocation both budget terms equal `βᵗ[u_c c_t − u_ℓ n_t]/u_c(0)`:
`q_t[c_t − (1 − τ_tⁿ)w_t n_t] = q̃_t[(1 + τ̃_t^c)c_t − w_t n_t]`. With `τ_0 = 0`, `b_0 = 0` both
initial wealths are `(r_0 + 1 − δ)k_0`, so the two implementability conditions coincide. -/
theorem exercise_16_7_d {β uc0 uc ul c n w τn τc q q' : ℝ} (t : ℕ) (huc0 : uc0 ≠ 0)
    (huc : uc ≠ 0) (h1 : 1 + τc ≠ 0) (hq : q = β ^ t * uc / uc0)
    (hq' : q' = β ^ t * uc / ((1 + τc) * uc0)) (hw : ul / uc = (1 - τn) * w)
    (hw' : ul / uc = w / (1 + τc)) :
    q * (c - (1 - τn) * w * n) = β ^ t * (uc * c - ul * n) / uc0 ∧
      q' * ((1 + τc) * c - w * n) = β ^ t * (uc * c - ul * n) / uc0 := by
  have hul : ul = uc * ((1 - τn) * w) := by rw [← hw]; field_simp
  have hul' : ul * (1 + τc) = uc * w := by
    have := hw'; field_simp at this; linarith
  constructor
  · rw [hq, hul]; field_simp
  · rw [hq']
    field_simp
    linear_combination (β ^ t * n) * hul'

/-- LS, Exercise 16.7(e), p. 747: if the same allocation and factor prices satisfy the first
economy's conditions `u_ℓ/u_c = (1 − τ_tⁿ)w_t`,
`u_c(t) = βu_c(t+1)(1 − τ_{t+1}^a)R_{t+1}` and the second economy's
`u_ℓ/u_c = w_t/(1 + τ̃_t^c)`,
`u_c(t)/(1 + τ̃_t^c) = βu_c(t+1)(1 − τ̃_{t+1}^a)R_{t+1}/(1 + τ̃_{t+1}^c)`, then
`τ̃_t^c = τ_tⁿ/(1 − τ_tⁿ)` and `1 − τ̃_{t+1}^a = (1 − τ_{t+1}^a)(1 − τ_tⁿ)/(1 − τ_{t+1}ⁿ)`. -/
theorem exercise_16_7_e {β uc uc1 ul ul1 w w1 R1 τn τn1 τa1 τc τc1 τ'a1 : ℝ} (hβ : β ≠ 0)
    (huc1 : uc1 ≠ 0) (hw0 : w ≠ 0) (hw10 : w1 ≠ 0) (hR : R1 ≠ 0)
    (hn : 1 - τn ≠ 0) (hn1 : 1 - τn1 ≠ 0) (h1 : 1 + τc ≠ 0) (h11 : 1 + τc1 ≠ 0)
    (hw : ul / uc = (1 - τn) * w) (hw1 : ul1 / uc1 = (1 - τn1) * w1)
    (hw' : ul / uc = w / (1 + τc)) (hw1' : ul1 / uc1 = w1 / (1 + τc1))
    (heul : uc = β * uc1 * ((1 - τa1) * R1))
    (heul' : uc / (1 + τc) = β * uc1 * ((1 - τ'a1) * R1) / (1 + τc1)) :
    τc = τn / (1 - τn) ∧ 1 - τ'a1 = (1 - τa1) * (1 - τn) / (1 - τn1) := by
  have key : ∀ {x y z : ℝ}, x ≠ 0 → 1 - y ≠ 0 → 1 + z ≠ 0 → (1 - y) * x = x / (1 + z) →
      1 + z = 1 / (1 - y) := by
    intro x y z hx hy hz h
    field_simp at h ⊢
    linarith
  have e0 := key hw0 hn h1 (hw.symm.trans hw')
  have e1 := key hw10 hn1 h11 (hw1.symm.trans hw1')
  constructor
  · rw [eq_div_iff hn]
    have := e0; field_simp at this; linarith
  · rw [e0, e1] at heul'
    rw [heul] at heul'
    field_simp at heul'
    rw [eq_div_iff hn1]
    linarith

/-- LS, Exercise 16.7(f), p. 747: with `q̃_t = (1 − τ_tⁿ)q_t` and `1 + τ̃_t^c = 1/(1 − τ_tⁿ)`, the
second household's budget term equals the first one's:
`q̃_t[(1 + τ̃_t^c)c_t − w_t n_t] = q_t[c_t − (1 − τ_tⁿ)w_t n_t]`. -/
theorem exercise_16_7_f {q q' c n w τn τc : ℝ} (hn : 1 - τn ≠ 0) (hq : q' = (1 - τn) * q)
    (hc : 1 + τc = 1 / (1 - τn)) :
    q' * ((1 + τc) * c - w * n) = q * (c - (1 - τn) * w * n) := by
  rw [hq, hc]
  field_simp

/-- LS, Exercise 16.8(a), p. 748 (and 16.9(c)): replication of an equilibrium by any capital
tax path. Let `D_t = (1 − τ_t^k)r_t + 1 − δ` and `D'_t = (1 − τ_t'^k)r_t + 1 − δ` be nonzero,
`q_t = ∏_{s=1}^t D_s⁻¹` and `q'_t = ∏_{s=1}^t D_s'⁻¹` the Arrow–Debreu prices, and define
`1 + τ_t'^c = κ(1 + τ_t^c)∏_{s=1}^t D'_s/D_s` (`κ ≠ 0`) and
`1 − τ_t'ⁿ = (1 − τ_tⁿ)(1 + τ_t'^c)/(1 + τ_t^c)`. Then the household's conditions under
`(τ^c, τⁿ, τ^k)` hold under `(τ'^c, τ'ⁿ, τ'^k)`, and `q'_t(1 + τ_t'^c) = κq_t(1 + τ_t^c)`, so the
budget `∑q(1 + τ^c)c = ∑q(1 − τⁿ)wn + W_0` becomes `∑q'(1 + τ'^c)c = ∑q'(1 − τ'ⁿ)wn + κW_0`;
with `κ = W_0'/W_0` the right side is the initial wealth under `τ_0'^k`. -/
theorem exercise_16_8_a {β κ W0 C Y : ℝ} {uc ul w c n D D' τc τn τc' τn' q q' : ℕ → ℝ}
    (hκ : κ ≠ 0) (hD : ∀ t, D t ≠ 0) (hD' : ∀ t, D' t ≠ 0) (h1 : ∀ t, 1 + τc t ≠ 0)
    (hc' : ∀ t, 1 + τc' t = κ * (1 + τc t) * ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)))
    (hn' : ∀ t, 1 - τn' t = (1 - τn t) * (1 + τc' t) / (1 + τc t))
    (hq : ∀ t, q t = ∏ i ∈ Finset.range t, (D (i + 1))⁻¹)
    (hq' : ∀ t, q' t = ∏ i ∈ Finset.range t, (D' (i + 1))⁻¹)
    (hintra : ∀ t, ul t / uc t = (1 - τn t) * w t / (1 + τc t))
    (hinter : ∀ t, uc t / (1 + τc t) = β * uc (t + 1) / (1 + τc (t + 1)) * D (t + 1))
    (hC : HasSum (fun t => q t * (1 + τc t) * c t) C)
    (hY : HasSum (fun t => q t * (1 - τn t) * w t * n t) Y) (hbud : C = Y + W0) :
    (∀ t, ul t / uc t = (1 - τn' t) * w t / (1 + τc' t)) ∧
      (∀ t, uc t / (1 + τc' t) = β * uc (t + 1) / (1 + τc' (t + 1)) * D' (t + 1)) ∧
      (∀ t, q' t * (1 + τc' t) = κ * (q t * (1 + τc t))) ∧
      HasSum (fun t => q' t * (1 + τc' t) * c t) (κ * C) ∧
      HasSum (fun t => q' t * (1 - τn' t) * w t * n t) (κ * Y) ∧ κ * C = κ * Y + κ * W0 := by
  have hP : ∀ t, ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)) ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (hD' _) (hD _)
  have h1' : ∀ t, 1 + τc' t ≠ 0 := fun t => by
    rw [hc' t]; exact mul_ne_zero (mul_ne_zero hκ (h1 t)) (hP t)
  have hwedge : ∀ t, (1 - τn' t) / (1 + τc' t) = (1 - τn t) / (1 + τc t) := fun t => by
    rw [hn' t]; field_simp [h1' t, h1 t]
  have hprice : ∀ t, q' t * (1 + τc' t) = κ * (q t * (1 + τc t)) := by
    intro t
    rw [hq' t, hc' t, hq t]
    have e : (∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
        ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)) = ∏ i ∈ Finset.range t, (D (i + 1))⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by field_simp [hD' (i + 1), hD (i + 1)]
    calc (∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
          (κ * (1 + τc t) * ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)))
        = κ * (1 + τc t) * ((∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
          ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1))) := by ring
      _ = _ := by rw [e]; ring
  refine ⟨fun t => ?_, fun t => ?_, hprice, ?_, ?_, by rw [hbud]; ring⟩
  · rw [hintra t, mul_div_right_comm, mul_div_right_comm (1 - τn' t), hwedge t]
  · have hs : 1 + τc' (t + 1) = (1 + τc' t) * ((1 + τc (t + 1)) / (1 + τc t)) *
        (D' (t + 1) / D (t + 1)) := by
      rw [hc' (t + 1), hc' t, Finset.prod_range_succ]
      field_simp [h1 t]
    rw [hs]
    have e := hinter t
    have hb : uc t = β * uc (t + 1) * (1 + τc t) / (1 + τc (t + 1)) * D (t + 1) := by
      rw [div_eq_iff (h1 t)] at e; rw [e]; field_simp [h1 (t + 1)]
    rw [hb]
    field_simp [h1 t, h1 (t + 1), h1' t, hD (t + 1), hD' (t + 1)]
  · have := hC.mul_left κ
    convert this using 1
    funext t
    rw [hprice t]; ring
  · have := hY.mul_left κ
    convert this using 1
    funext t
    have e : q' t * (1 - τn' t) = κ * (q t * (1 - τn t)) := by
      have h := hprice t
      rw [hn' t]
      field_simp [h1 t] at h ⊢
      linear_combination (1 - τn t) * h
    rw [e]; ring

/-- LS, Exercise 16.8(b), p. 748: from `τ^c = 0`, `τⁿ = τ̂ⁿ`, `τ^k = τ̂^k` to `τ'^k = 0`: the
replicating taxes are `1 + τ_t'^c = κ∏_{s=1}^t R_s/((1 − τ̂^k)r_s + 1 − δ)` and
`1 − τ_t'ⁿ = (1 − τ̂ⁿ)(1 + τ_t'^c)`, and they support the same allocation
(`exercise_16_8_a` with these taxes). -/
theorem exercise_16_8_b {δ κ τnh τkh : ℝ} {r τc' τn' : ℕ → ℝ}
    (hc' : ∀ t, 1 + τc' t = κ * ∏ i ∈ Finset.range t,
      ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)))
    (hn' : ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t)) :
    (∀ t, 1 + τc' t = κ * (1 + 0) * ∏ i ∈ Finset.range t,
      (((1 - 0) * r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ))) ∧
      ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t) / (1 + 0) := by
  constructor
  · intro t; rw [hc' t]; simp
  · intro t; rw [hn' t]; simp

/-- LS, Exercise 16.8(c), p. 748: if `0 < τ̂^k`, `r_t > 0`, `(1 − τ̂^k)r_t + 1 − δ > 0`, `κ > 0` and
`τ̂ⁿ < 1`, the replicating consumption tax strictly rises and the labour tax strictly falls:
a constant capital tax is a growing tax on later consumption relative to earlier. -/
theorem exercise_16_8_c {δ κ τnh τkh : ℝ} {r τc' τn' : ℕ → ℝ} (hκ : 0 < κ) (hτk : 0 < τkh)
    (hτn : τnh < 1) (hr : ∀ t, 0 < r t) (hD : ∀ t, 0 < (1 - τkh) * r t + 1 - δ)
    (hc' : ∀ t, 1 + τc' t = κ * ∏ i ∈ Finset.range t,
      ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)))
    (hn' : ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t)) (t : ℕ) :
    τc' t < τc' (t + 1) ∧ τn' (t + 1) < τn' t := by
  have hρ : ∀ i, 1 < (r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ) := fun i => by
    rw [one_lt_div (hD _)]
    nlinarith [hr (i + 1)]
  have hP : 0 < ∏ i ∈ Finset.range t, ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)) :=
    Finset.prod_pos fun i _ => lt_trans one_pos (hρ i)
  have hlt : 1 + τc' t < 1 + τc' (t + 1) := by
    rw [hc' t, hc' (t + 1), Finset.prod_range_succ]
    have := mul_lt_mul_of_pos_left (hρ t) (mul_pos hκ hP)
    linarith
  refine ⟨by linarith, ?_⟩
  have := mul_lt_mul_of_pos_left hlt (sub_pos.2 hτn)
  have e1 := hn' t
  have e2 := hn' (t + 1)
  linarith

/-- LS, Exercise 16.9(c), p. 749: freezing `τ^k = τ̂^k`, replicate a Ramsey plan that from
date `T` on has `τ^k = 0` and constant `τ^c`. Then
`1 + τ'^c_{T+j} = (1 + τ'^c_T)ρʲ` with `ρ = ((1 − τ̂^k)r + 1 − δ)/(r + 1 − δ)`; for `τ̂^k > 0`,
`r > 0` and `(1 − τ̂^k)r + 1 − δ > 0`, `ρ ∈ (0, 1)` and `1 + τ'^c` falls to zero: implementing
the Ramsey allocation with a frozen positive capital tax requires consumption subsidies
approaching 100%. -/
theorem exercise_16_9_c {δ τkh r : ℝ} {T : ℕ} {τc' : ℕ → ℝ} (hτk : 0 < τkh) (hr : 0 < r)
    (hD : 0 < (1 - τkh) * r + 1 - δ)
    (hrec : ∀ j, 1 + τc' (T + j + 1) =
      (1 + τc' (T + j)) * (((1 - τkh) * r + 1 - δ) / ((1 - 0) * r + 1 - δ))) :
    (∀ j, 1 + τc' (T + j) = (1 + τc' T) * (((1 - τkh) * r + 1 - δ) / (r + 1 - δ)) ^ j) ∧
      Tendsto (fun j => 1 + τc' (T + j)) atTop (𝓝 0) := by
  have hρ0 : 0 < ((1 - τkh) * r + 1 - δ) / (r + 1 - δ) := div_pos hD (by nlinarith)
  have hρ1 : ((1 - τkh) * r + 1 - δ) / (r + 1 - δ) < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  have hform : ∀ j, 1 + τc' (T + j) =
      (1 + τc' T) * (((1 - τkh) * r + 1 - δ) / (r + 1 - δ)) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hrec j, ih, pow_succ, sub_zero, one_mul]
      ring
  refine ⟨hform, ?_⟩
  simp_rw [hform]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (1 + τc' T)

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 16.10 and 16.13: quasi-linear Lucas–Stokey and positive initial debt (LS, pp. 749–755)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16.

* **Exercise 16.10**: `u = c + H(ℓ)`, `c + g = 1 − ℓ`, a labour tax and state-contingent debt.
  (a) With `u_c = 1` the implementability condition is `∑βᵗπ[c − H'(ℓ)(1 − ℓ)] = b₀`; substituting
  `c = 1 − ℓ − g`, the derivative in `ℓ` of each node's term of the Lagrangian is
  `(1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)`, which does not involve `g` (and, since `u_c(0) = 1`, the
  date-0 term is the same) (`exercise_16_10_a`). (b) Whenever this residual has one root, leisure
  and the tax `τ = 1 − H'(ℓ)` are the same at every node and consumption absorbs `g` one for one
  (`exercise_16_10_b`). (c) With `g = 0` before `T` and, from `T` on, `g = .5` forever with
  probability `α` (else `0` forever), the constant revenue `x = τn` satisfies
  `x = (1 − β)b₀ + αβᵀ/2`; the debt is `b_H = (x − 1/2)/(1 − β)` and `b_L = x/(1 − β)` after `T`
  (insurance: `b_H < b_L`) and `b_t = (x − αβ^{T−t}/2)/(1 − β)` before `T`; with `b₀ = 0` the
  government accumulates assets until `T` (`exercise_16_10_c`, `exercise_16_10_c_assets`).
* **Exercise 16.13** (examples 1–3 of §16.13 with `b₀ > 0`): `Φ ≠ 0` even with `g ≡ 0`
  (`exercise_16_13_phi`); the allocation at dates `t ≥ 1` obeys (16.12.4), so it depends on `g_t`
  only exactly as with `b₀ = 0`, but the date-0 allocation differs from the continuation one for
  the same `g` (`exercise_16_13_period0`); with `u = log c + κℓ`, `c₀ > c`, `τ₀ < τ` and
  `p₀ > β` (`exercise_16_13_log`). In example 2 the debt between `1` and `T` follows
  `b_t = r + βb_{t+1}`, so it falls exactly while `(1 − β)b_t < r`: with `b₀ > 0` it need not be
  negative (`exercise_16_13_ex2`).
-/

namespace LS.OptimalTaxation

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S]

/-- LS, Exercise 16.10(a), p. 750: with `u = c + H(ℓ)` and `c = 1 − ℓ − g`, a node's term of the
Ramsey Lagrangian is `1 − ℓ − g + H(ℓ) + Φ[1 − ℓ − g − H'(ℓ)(1 − ℓ)]`; its derivative in `ℓ` is
`(1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)`, independent of `g`. -/
theorem exercise_16_10_a {Φ g l Hp Hpp : ℝ} {H H' : ℝ → ℝ} (hH : HasDerivAt H Hp l)
    (hH' : HasDerivAt H' Hpp l) (hHp : H' l = Hp) :
    HasDerivAt (fun y => 1 - y - g + H y + Φ * (1 - y - g - H' y * (1 - y)))
      ((1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l)) l := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) l := by
    simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id' l)
  have h2 := ((h1.sub_const g).add hH).add
    (((h1.sub_const g).sub (hH'.mul h1)).const_mul Φ)
  convert h2 using 1
  rw [hHp]
  ring

omit [Fintype S] in
/-- LS, Exercise 16.10(b), p. 750: if the residual `D(ℓ) = (1 + Φ)(H'(ℓ) − 1) − ΦH''(ℓ)(1 − ℓ)` of
`exercise_16_10_a` has at most one root and vanishes at every node, then leisure, the labour
tax `τ = 1 − H'(ℓ)` (the household's condition with `u_c = 1`, wage one) and `c + g` are the
same at every node: `c` falls one for one with `g`. -/
theorem exercise_16_10_b {D H' : ℝ → ℝ} (huniq : ∀ l l', D l = 0 → D l' = 0 → l = l')
    {l τ c g : List S → ℝ} (hD : ∀ h, D (l h) = 0) (hτ : ∀ h, H' (l h) = 1 - τ h)
    (hfeas : ∀ h, c h + g h = 1 - l h) (h h' : List S) :
    l h = l h' ∧ τ h = τ h' ∧ c h - c h' = g h' - g h := by
  have hl := huniq _ _ (hD h) (hD h')
  refine ⟨hl, ?_, ?_⟩
  · have e1 := hτ h
    have e2 := hτ h'
    rw [hl] at e1
    linarith
  · have e1 := hfeas h
    have e2 := hfeas h'
    rw [hl] at e1
    linarith

/-- LS, Exercise 16.10(c), p. 750: debt under the Ramsey plan with constant revenue `x = τn`.
After `T` the budgets `b_H = x − 1/2 + βb_H` and `b_L = x + βb_L` give
`b_H = (x − 1/2)/(1 − β)`, `b_L = x/(1 − β)` and `b_H < b_L`. Before `T`, with
`b_t = x + βb_{t+1}` (`t < T`) and `b_T = αb_H + (1 − α)b_L` the expected debt at `T`,
`b_t = (x − αβ^{T−t}/2)/(1 − β)` for `t ≤ T`, and so `x = (1 − β)b₀ + αβᵀ/2`. -/
theorem exercise_16_10_c {β α x bH bL : ℝ} {T : ℕ} {b : ℕ → ℝ} (hβ1 : β < 1)
    (hH : bH = x - 1 / 2 + β * bH) (hL : bL = x + β * bL) (hT : b T = α * bH + (1 - α) * bL)
    (hrec : ∀ t < T, b t = x + β * b (t + 1)) :
    bH = (x - 1 / 2) / (1 - β) ∧ bL = x / (1 - β) ∧ bH < bL ∧
      (∀ t ≤ T, b t = (x - α * β ^ (T - t) / 2) / (1 - β)) ∧
      x = (1 - β) * b 0 + α * β ^ T / 2 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have eH : bH = (x - 1 / 2) / (1 - β) := by rw [eq_div_iff h1]; linarith
  have eL : bL = x / (1 - β) := by rw [eq_div_iff h1]; linarith
  have hlt : bH < bL := by
    rw [eH, eL]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hb : ∀ k ≤ T, b (T - k) = (x - α * β ^ k / 2) / (1 - β) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hT, eH, eL, pow_zero]
      field_simp
      ring
    | succ k ih =>
      intro hk
      have e := hrec (T - (k + 1)) (by omega)
      rw [show T - (k + 1) + 1 = T - k by omega, ih (by omega)] at e
      rw [e, pow_succ]
      field_simp
      ring
  have hb' : ∀ t ≤ T, b t = (x - α * β ^ (T - t) / 2) / (1 - β) := by
    intro t ht
    have := hb (T - t) (by omega)
    rwa [show T - (T - t) = t by omega] at this
  refine ⟨eH, eL, hlt, hb', ?_⟩
  have := hb' 0 (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  rw [this]
  field_simp
  ring

/-- LS, Exercise 16.10(c), p. 750: with `b₀ = 0`, `0 < α`, `0 < β < 1`, the government holds
assets from date `1` until `T` and they grow: `b_{t+1} < b_t` and `b_{t+1} < 0` for `t < T`; at
`T` it is insured: it holds assets in the high-purchase state, `b_H < 0`, and owes debt in the
low state, `b_L > 0`. -/
theorem exercise_16_10_c_assets {β α x bH bL : ℝ} {T : ℕ} {b : ℕ → ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α < 1) (hb0 : b 0 = 0)
    (hH : bH = x - 1 / 2 + β * bH) (hL : bL = x + β * bL) (hT : b T = α * bH + (1 - α) * bL)
    (hrec : ∀ t < T, b t = x + β * b (t + 1)) :
    (∀ t < T, b (t + 1) < b t ∧ b (t + 1) < 0) ∧ bH < 0 ∧ 0 < bL := by
  obtain ⟨eH, eL, -, hb, hx⟩ := exercise_16_10_c hβ1 hH hL hT hrec
  rw [hb0, mul_zero, zero_add] at hx
  have h1 : 0 < 1 - β := by linarith
  have hβT : β ^ T ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [hb t ht.le, hb (t + 1) ht, hx]
    have hp : β ^ T < β ^ (T - (t + 1)) :=
      pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 (show T - (t + 1) < T by omega)
    have hp' : β ^ (T - t) < β ^ (T - (t + 1)) :=
      pow_lt_pow_right_of_lt_one₀ hβ0 hβ1 (show T - (t + 1) < T - t by omega)
    have i1 := mul_lt_mul_of_pos_left hp' hα0
    have i2 := mul_lt_mul_of_pos_left hp hα0
    constructor
    · apply div_lt_div_of_pos_right _ h1; linarith
    · apply div_neg_of_neg_of_pos _ h1
      have : 0 < α * β ^ (T - (t + 1)) := mul_pos hα0 (pow_pos hβ0 _)
      nlinarith
  · rw [eH, hx]; apply div_neg_of_neg_of_pos _ h1; nlinarith
  · rw [eL, hx]; positivity

/-- LS, Exercise 16.13, p. 755: with `b₀ > 0`, nonnegative purchases and `u_c > 0`, the
multiplier on the implementability condition is nonzero even when `g ≡ 0`: with `Φ = 0`,
(16.12.9) would make the present value of purchases equal to `−b₀ < 0`. -/
theorem exercise_16_13_phi {β Φ b0 : ℝ} {P : POProb S}
    {c n g θ uc ul ucc ucl ull : List S → ℝ} (hβ : 0 ≤ β) (hb0 : 0 < b0) (hg : ∀ h, 0 ≤ g h)
    (huc : ∀ h, 0 < uc h) (hfeas : ∀ h, c h + g h = n h)
    (ha : ∀ h, (1 + Φ) * uc h + Φ * (ucc h * (c h - luB0 b0 h) - ucl h * n h) - θ h = 0)
    (hb : ∀ h, -(1 + Φ) * ul h - Φ * (ucl h * (c h - luB0 b0 h) - ull h * n h) + θ h = 0)
    (hImpl : HasSum (fun t => stNodeSum (fun h => luW β P h * (uc h * c h - ul h * n h)) [] t)
      (uc [] * b0)) : Φ ≠ 0 := by
  intro hΦ
  have hu : ∀ h, uc h = θ h ∧ ul h = θ h := fun h => eq_16_12_9 hΦ (ha h) (hb h)
  have hpv := lu_phi_zero_pv hfeas hu (huc []).ne' hImpl
  have hnn : ∀ t, 0 ≤ stNodeSum (fun h => luW β P h * uc h / uc [] * g h) [] t := by
    intro t
    have hG : ∀ h, (fun _ : List S => (0 : ℝ)) h ≤ luW β P h * uc h / uc [] * g h := by
      intro h
      have hw : 0 ≤ luW β P h := mul_nonneg (pow_nonneg hβ _) (P.nonneg h)
      exact mul_nonneg (div_nonneg (mul_nonneg hw (huc h).le) (huc []).le) (hg h)
    simpa [lu_nodeSum_zero] using lu_nodeSum_mono hG t []
  have := hasSum_le hnn hasSum_zero hpv
  linarith

/-- LS, Exercise 16.13, p. 755: the date-0 allocation differs from the continuation allocation
for the same purchases. If (16.12.4) and (16.12.5) hold at the same `(c, g)` with the same
marginal utilities, then `Φb₀(u_cc − u_cℓ) = 0`; so with `Φ ≠ 0`, `b₀ ≠ 0` and `u_cc ≠ u_cℓ`,
`c₀ ≠ c`. -/
theorem exercise_16_13_period0 {Φ uc ul ucc ucl ull c g b0 : ℝ} (hΦ : Φ ≠ 0) (hb0 : b0 ≠ 0)
    (hu : ucc ≠ ucl)
    (h4 : (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull))
    (h5 : (1 + Φ) * uc + Φ * (c * ucc - (c + g) * ucl) - Φ * ucc * b0 =
      (1 + Φ) * ul + Φ * (c * ucl - (c + g) * ull) - Φ * ucl * b0) : False := by
  have : Φ * b0 * (ucc - ucl) = 0 := by linear_combination h4 - h5
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact hΦ h'
    · exact hb0 h'
  · exact hu (sub_eq_zero.1 h)

/-- LS, Exercise 16.13, p. 755, with `u = log c + κℓ` (§16.13.4): for `b₀ > 0` and `Φ, κ > 0`,
(16.13.1a,b) give `c₀ > c`, the period-0 labour tax is below the continuation tax
(`1 − τ = κc`), and the period-0 one-period bond price `β(1/c)/(1/c₀)` exceeds `β`. -/
theorem exercise_16_13_log {β Φ κ c c0 b0 τ τ0 : ℝ} (hβ : 0 < β) (hΦ : 0 < Φ) (hκ : 0 < κ)
    (hc : 0 < c) (hc0 : 0 < c0) (hb0 : 0 < b0) (h1a : 1 / c = (1 + Φ) * κ)
    (h1b : 1 / c0 + Φ * b0 / c0 ^ 2 = (1 + Φ) * κ) (ht : 1 - τ = κ * c)
    (ht0 : 1 - τ0 = κ * c0) : c < c0 ∧ τ0 < τ ∧ β < β * (1 / c) / (1 / c0) := by
  have hcc := (sm_c0_vs_c hΦ hc hc0 h1a h1b).1.2 hb0
  exact ⟨hcc, (sm_tax_order hκ ht ht0).2 hcc, (sm_price_order hβ hc).2 hcc⟩

/-- LS, Exercise 16.13, p. 755, example 2 with `b₀ > 0`: between date `1` and `T` the allocation
and the bond price `β` are constant, so the debt satisfies `b_t = r + βb_{t+1}` with `r > 0` the
constant revenue. Then `b_{t+1} = (b_t − r)/β`, and the debt falls, `b_{t+1} < b_t`, iff
`(1 − β)b_t < r`; in particular it is not negative in general (compare `sm_ex2_debt` for
`b₀ = 0`). -/
theorem exercise_16_13_ex2 {β r bt bt1 : ℝ} (hβ0 : 0 < β) (hrec : bt = r + β * bt1) :
    bt1 = (bt - r) / β ∧ (bt1 < bt ↔ (1 - β) * bt < r) := by
  have e : bt1 = (bt - r) / β := by rw [eq_div_iff hβ0.ne']; linarith
  refine ⟨e, ?_⟩
  rw [e, div_lt_iff₀ hβ0]
  constructor <;> intro h <;> linarith

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 16.11: a Lucas–Stokey economy with a consumption tax (LS, pp. 750–752)

Ljungqvist and Sargent (LS), Exercise 16.11: `u = c + H(l)`, `y = n = 1 − l`, a consumption tax
`τ^c` and history-contingent debt; `g = .1` except at `t = 2`, where `g = .2` or `.1` with
probability `.5` each. States `1, …, 5` = `(0, g_L), (1, g_L), (2, g_L), (2, g_H), (t ≥ 3, g_L)` are
`Fin 5` values `0, …, 4`.

* (a) The chain: `π₀ = e₁`, `P(1,2) = 1`, `P(2,3) = P(2,4) = 1/2`, `P(3,5) = P(4,5) = P(5,5) = 1`
  (`exercise_16_11_a`). (b) The probability of a history: `Π_1 = 1` on `(1, 2)`, and for `t ≥ 2`
  exactly the histories `(1, 2, 3, 5, …, 5)` and `(1, 2, 4, 5, …, 5)` have probability `1/2`, all
  others `0` (`exercise_16_11_b1`, `exercise_16_11_b`).
* The printed conditions `H(0) > 1, H(1) > 0` do not give an interior labour supply: a concave
  increasing `H` satisfying them can have `H' > 1` on `[0, 1]`, so that `H'(l) = 1/(1 + τ)` has no
  solution for any `τ ≥ 0` (`exercise_16_11_H_printed`); what is needed is
  `H'(1) < 1/(1 + τ) < H'(0)`, which gives a unique interior root (`exercise_16_11_H_interior`).
* (c–e) With `u_c = 1` the household's conditions give `H'(l_t) = 1/(1 + τ_t)` and the Arrow
  prices `p(s'|sᵗ) = βP(s, s')(1 + τ_t)/(1 + τ_{t+1})` (`exercise_16_11_e`).
* (f) Rolling over `b₀`: `τc = g + b₀(1 − ∑p)` and, where the tax is the same next period,
  `τc = g + (1 − β)b₀` (`exercise_16_11_f`).
* (g, h) A constant tax `τ̄`: the expected purchases have present value
  `.1/(1 − β) + β²/20`, and the budget (2) is
  `b₀ = τ̄n/(1 − β) − (1 + τ̄)(.1/(1 − β) + β²/20)` (`exercise_16_11_g`); the state-contingent
  debt satisfies `b₃ = b₅` and `b₄ = b₃ − (1 + τ̄)(g_H − g_L) < b₃`: the securities pay less after
  the history `(1, 2, 4, 5, …)` than after `(1, 2, 3, 5, …)`, only at `t = 2`
  (`exercise_16_11_h`).
* (i–k) The implementability condition is `∑βᵗΠ[c − H'(l)n] = H'(l₀)b₀`
  (`exercise_16_11_i_impl`); the node conditions at `t ≥ 1` are those of `exercise_16_10_a`
  (independent of `g`, so `l` and `τ` are constant for `t ≥ 1`), and at `t = 0` the term
  `−ΦH''(l₀)b₀` is added (`exercise_16_11_i_zero`). A continuation of the Ramsey plan is not a
  Ramsey plan for an inherited debt `b ≠ 0` (`exercise_16_11_k`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.11(a), p. 751: the transition matrix on the states
`(0, g_L), (1, g_L), (2, g_L), (2, g_H), (t ≥ 3, g_L)`. -/
noncomputable def exercise_16_11_P (i j : Fin 5) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ (j.val = 2 ∨ j.val = 3) then 1 / 2
  else if 2 ≤ i.val ∧ j.val = 4 then 1 else 0

/-- LS, Exercise 16.11(a), p. 751: the initial distribution, concentrated on `(0, g_L)`. -/
noncomputable def exercise_16_11_pi0 (i : Fin 5) : ℝ := if i.val = 0 then 1 else 0

/-- LS, Exercise 16.11(b), p. 751: the probability `Π_t` of the history `s_0, …, s_t`. -/
noncomputable def exercise_16_11_prob (s : ℕ → Fin 5) (t : ℕ) : ℝ :=
  exercise_16_11_pi0 (s 0) * ∏ i ∈ Finset.range t, exercise_16_11_P (s i) (s (i + 1))

/-- LS, Exercise 16.11(a), p. 751: `P` is a stochastic matrix and `π₀` a distribution. -/
theorem exercise_16_11_a :
    (∀ i j, 0 ≤ exercise_16_11_P i j) ∧ (∀ i, ∑ j, exercise_16_11_P i j = 1) ∧
      (∀ i, 0 ≤ exercise_16_11_pi0 i) ∧ ∑ i, exercise_16_11_pi0 i = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold exercise_16_11_P; split_ifs <;> norm_num
  · rw [Fin.sum_univ_five]; fin_cases i <;> norm_num [exercise_16_11_P]
  · unfold exercise_16_11_pi0; split_ifs <;> norm_num
  · rw [Fin.sum_univ_five]; norm_num [exercise_16_11_pi0]

/-- LS, Exercise 16.11(b), p. 751: `Π_1(s_0, s_1) = 1` if `(s_0, s_1) = (1, 2)` and `0`
otherwise. -/
theorem exercise_16_11_b1 (s : ℕ → Fin 5) :
    exercise_16_11_prob s 1 = if (s 0).val = 0 ∧ (s 1).val = 1 then 1 else 0 := by
  unfold exercise_16_11_prob
  rw [Finset.prod_range_one]
  generalize s 0 = a
  generalize s 1 = b
  fin_cases a <;> fin_cases b <;> norm_num [exercise_16_11_P, exercise_16_11_pi0]

/-- LS, Exercise 16.11(b), p. 751: for `t ≥ 2`, `Π_t = 1/2` on the histories
`(1, 2, 3, 5, …, 5)` and `(1, 2, 4, 5, …, 5)` and `0` on every other history. -/
theorem exercise_16_11_b (s : ℕ → Fin 5) (t : ℕ) (ht : 2 ≤ t) :
    exercise_16_11_prob s t = if (s 0).val = 0 ∧ (s 1).val = 1 ∧
      ((s 2).val = 2 ∨ (s 2).val = 3) ∧ ∀ i, 3 ≤ i → i ≤ t → (s i).val = 4 then 1 / 2 else 0 := by
  have h4 : ∀ x y : Fin 5, 2 ≤ x.val → exercise_16_11_P x y = if y.val = 4 then 1 else 0 := by
    intro x y hx
    fin_cases x <;> fin_cases y <;> simp_all [exercise_16_11_P]
  induction t, ht using Nat.le_induction with
  | base =>
    have e : exercise_16_11_prob s 2 = exercise_16_11_pi0 (s 0) *
        exercise_16_11_P (s 0) (s 1) * exercise_16_11_P (s 1) (s 2) := by
      unfold exercise_16_11_prob
      rw [Finset.prod_range_succ, Finset.prod_range_one]; ring
    rw [e]
    have hv : ∀ i, 3 ≤ i → i ≤ 2 → (s i).val = 4 := fun i h1 h2 => by omega
    have hiff : ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
        ∀ i, 3 ≤ i → i ≤ 2 → (s i).val = 4) ↔
        ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3)) :=
      ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, hv⟩⟩
    simp only [hiff]
    generalize s 0 = a
    generalize s 1 = b
    generalize s 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      norm_num [exercise_16_11_P, exercise_16_11_pi0]
  | succ t ht ih =>
    have e : exercise_16_11_prob s (t + 1) =
        exercise_16_11_prob s t * exercise_16_11_P (s t) (s (t + 1)) := by
      unfold exercise_16_11_prob
      rw [Finset.prod_range_succ]; ring
    rw [e, ih]
    by_cases hc : (s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
        ∀ i, 3 ≤ i → i ≤ t → (s i).val = 4
    · have hst : 2 ≤ (s t).val := by
        rcases Nat.lt_or_ge t 3 with h | h
        · have : t = 2 := by omega
          subst this; rcases hc.2.2.1 with h' | h' <;> omega
        · have := hc.2.2.2 t h le_rfl; omega
      rw [h4 _ _ hst]
      by_cases hl : (s (t + 1)).val = 4
      · have hc' : (s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
            ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4 := by
          refine ⟨hc.1, hc.2.1, hc.2.2.1, fun i h1 h2 => ?_⟩
          rcases Nat.lt_or_ge i (t + 1) with h | h
          · exact hc.2.2.2 i h1 (by omega)
          · rwa [show i = t + 1 by omega]
        rw [ite_eq_left hc, ite_eq_left hc',
          ite_eq_left hl]
        norm_num
      · have hc' : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
            ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4) := fun h =>
          hl (h.2.2.2 (t + 1) (by omega) le_rfl)
        rw [ite_eq_right hl, mul_zero, ite_eq_right hc']
    · have hc' : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
          ∀ i, 3 ≤ i → i ≤ t + 1 → (s i).val = 4) := fun h =>
        hc ⟨h.1, h.2.1, h.2.2.1, fun i h1 h2 => h.2.2.2 i h1 (by omega)⟩
      rw [ite_eq_right hc, ite_eq_right hc', zero_mul]

/-- LS, Exercise 16.11, p. 751: the printed conditions on `H` do not deliver an interior labour
supply. `H(l) = 2 + 2l − l²/4` has `H' > 0`, `H'' < 0`, `H(0) > 1`, `H(1) > 0`, yet
`H'(l) = 2 − l/2 > 1 ≥ 1/(1 + τ)` on `[0, 1]` for every `τ ≥ 0`, so the household's condition
`H'(l) = 1/(1 + τ)` has no solution. -/
theorem exercise_16_11_H_printed :
    (∀ l : ℝ, HasDerivAt (fun x : ℝ => 2 + 2 * x - x ^ 2 / 4) (2 - l / 2) l) ∧
      (∀ l : ℝ, HasDerivAt (fun x : ℝ => 2 - x / 2) (-1 / 2) l) ∧
      (2 + 2 * 0 - (0 : ℝ) ^ 2 / 4 > 1) ∧ (2 + 2 * 1 - (1 : ℝ) ^ 2 / 4 > 0) ∧
      ∀ l τ : ℝ, 0 ≤ l → l ≤ 1 → 0 ≤ τ → 0 < 2 - l / 2 ∧ 2 - l / 2 ≠ 1 / (1 + τ) := by
  refine ⟨fun l => ?_, fun l => ?_, by norm_num, by norm_num, fun l τ h0 h1 hτ => ?_⟩
  · have := (((hasDerivAt_id' l).const_mul 2).const_add 2).sub ((hasDerivAt_pow 2 l).div_const 4)
    convert this using 1; push_cast; ring
  · have := ((hasDerivAt_id' l).div_const 2).const_sub 2
    convert this using 1; ring
  · refine ⟨by linarith, fun h => ?_⟩
    have : 1 / (1 + τ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith

/-- LS, Exercise 16.11, p. 751: if `H'` is continuous and strictly decreasing on `[0, 1]` and
`H'(1) < a < H'(0)`, the household's condition `H'(l) = a` (`a = 1/(1 + τ)`) has exactly one
solution, and it lies in `(0, 1)`. -/
theorem exercise_16_11_H_interior {Hp : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn Hp (Set.Icc 0 1))
    (hd : StrictAntiOn Hp (Set.Icc 0 1)) (h1 : Hp 1 < a) (h0 : a < Hp 0) :
    ∃ l ∈ Set.Ioo (0 : ℝ) 1, Hp l = a ∧ ∀ l' ∈ Set.Icc (0 : ℝ) 1, Hp l' = a → l' = l := by
  obtain ⟨l, hl, hla⟩ := intermediate_value_Ioo' zero_le_one hc ⟨h1, h0⟩
  refine ⟨l, hl, hla, fun l' hl' h' => ?_⟩
  exact hd.injOn hl' (Set.Ioo_subset_Icc_self hl) (h'.trans hla.symm)

/-- LS, Exercise 16.11(c–e), p. 751: with `u_c = 1` and a consumption tax the household's
Arrow–Debreu conditions are `βᵗΠ_t = λq_t(1 + τ_t)` and `βᵗΠ_t H'(l_t) = λq_t` (wage one), so
`H'(l_t) = 1/(1 + τ_t)`; with `Π_{t+1} = Π_t P(s, s')` the Arrow price is
`p(s'|sᵗ) = q_{t+1}/q_t = βP(s, s')(1 + τ_t)/(1 + τ_{t+1})`. -/
theorem exercise_16_11_e {β lam pr Pss q q1 τ τ1 Hp : ℝ} (t : ℕ) (hβ : β ≠ 0)
    (hpr : pr ≠ 0) (hlam : lam ≠ 0) (h1 : 1 + τ ≠ 0) (h11 : 1 + τ1 ≠ 0)
    (hc : β ^ t * pr = lam * q * (1 + τ)) (hn : β ^ t * pr * Hp = lam * q)
    (hc1 : β ^ (t + 1) * (pr * Pss) = lam * q1 * (1 + τ1)) :
    Hp = 1 / (1 + τ) ∧ q1 / q = β * Pss * (1 + τ) / (1 + τ1) := by
  have hb : β ^ t * pr ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hpr
  have hq : q ≠ 0 := by
    intro h; rw [h, mul_zero, zero_mul] at hc; exact hb hc
  constructor
  · rw [eq_div_iff h1]
    have : β ^ t * pr * (Hp * (1 + τ) - 1) = 0 := by
      linear_combination (1 + τ) * hn - hc
    linarith [(mul_eq_zero.1 this).resolve_left hb]
  · rw [div_eq_div_iff hq h11]
    have e : q1 * (1 + τ1) = β * Pss * q * (1 + τ) := by
      have : lam * (q1 * (1 + τ1) - β * Pss * q * (1 + τ)) = 0 := by
        rw [pow_succ] at hc1; linear_combination β * Pss * hc - hc1
      linarith [(mul_eq_zero.1 this).resolve_left hlam]
    linarith

/-- LS, Exercise 16.11(f), p. 752: rolling over `b₀`: the node budget
`g + b₀ = τc + ∑_{s'} p(s')b₀` gives `τc = g + b₀(1 − ∑p)` (the gross return on the debt is
`1/∑p`); where the tax is the same next period, `p = βP` and `∑p = β`, so `τc = g + (1 − β)b₀`,
increasing in `b₀`. -/
theorem exercise_16_11_f {S : Type*} [Fintype S] {β g b0 τc : ℝ} {p Pm : S → ℝ}
    (hbud : g + b0 = τc + ∑ s, p s * b0) :
    τc = g + b0 * (1 - ∑ s, p s) ∧
      ((∀ s, p s = β * Pm s) → ∑ s, Pm s = 1 → τc = g + (1 - β) * b0) := by
  have e : ∑ s, p s * b0 = b0 * ∑ s, p s := by rw [Finset.mul_sum]; simp [mul_comm]
  have h1 : τc = g + b0 * (1 - ∑ s, p s) := by rw [e] at hbud; linarith
  refine ⟨h1, fun hp hP => ?_⟩
  have : ∑ s, p s = β := by simp_rw [hp, ← Finset.mul_sum, hP, mul_one]
  rw [h1, this]; ring

/-- LS, Exercise 16.11(g), p. 752: under a constant tax `τ̄`, `p = βP`, `l` is constant
(`H'(l) = 1/(1 + τ̄)`), `c_t = n − g_t` and `q_t = βᵗΠ_t`. Expected purchases are `.1` except
`.15` at `t = 2`, with present value `.1/(1 − β) + β²/20`; the budget (2),
`∑βᵗE[τ̄n − (1 + τ̄)g_t] = b₀`, is `b₀ = τ̄n/(1 − β) − (1 + τ̄)(.1/(1 − β) + β²/20)`. -/
theorem exercise_16_11_g {β τ n b0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbud : HasSum (fun t : ℕ => β ^ t * (τ * n - (1 + τ) *
      (1 / 10 + if t = 2 then 1 / 20 else 0))) b0) :
    HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 then 1 / 20 else 0))
        (1 / 10 / (1 - β) + β ^ 2 / 20) ∧
      b0 = τ * n / (1 - β) - (1 + τ) * (1 / 10 / (1 - β) + β ^ 2 / 20) := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hpv : HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 then 1 / 20 else 0))
      (1 / 10 / (1 - β) + β ^ 2 / 20) := by
    have h2 := (hg.mul_right (1 / 10)).add (hasSum_ite_eq 2 (β ^ 2 / 20))
    convert h2 using 1
    · funext t
      by_cases ht : t = 2
      · subst ht; simp; ring
      · simp [ht]
    · rw [div_eq_mul_inv]; ring
  refine ⟨hpv, ?_⟩
  have h3 := (hg.mul_right (τ * n)).sub (hpv.mul_left (1 + τ))
  have e := hbud.unique (by convert h3 using 1; funext t; ring)
  rw [e]; rw [div_eq_mul_inv]; ring

/-- LS, Exercise 16.11(g, h), p. 752: under the constant tax the government's state-contingent
debt is the value of its future surpluses `σ(g) = τ̄n − (1 + τ̄)g`:
`b₅ = σ_L + βb₅`, `b₃ = σ_L + βb₅`, `b₄ = σ_H + βb₅`. Then `b₃ = b₅` and
`b₄ = b₃ − (1 + τ̄)(g_H − g_L) < b₃`: along `(1, 2, 4, 5, …)` the securities pay less at
`t = 2` than along `(1, 2, 3, 5, …)`, and the same at every other date. -/
theorem exercise_16_11_h {β τ n gL gH b3 b4 b5 : ℝ} (h1 : 0 < 1 + τ) (hg : gL < gH)
    (h5 : b5 = τ * n - (1 + τ) * gL + β * b5) (h3 : b3 = τ * n - (1 + τ) * gL + β * b5)
    (h4 : b4 = τ * n - (1 + τ) * gH + β * b5) :
    b3 = b5 ∧ b4 = b3 - (1 + τ) * (gH - gL) ∧ b4 < b3 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have : 0 < (1 + τ) * (gH - gL) := mul_pos h1 (by linarith)
  linarith

/-- LS, Exercise 16.11(i), p. 752: with `q(1 + τ) = βᵗΠ/λ` and `q = βᵗΠH'(l)/λ`, each term of the
household's budget `∑q[(1 + τ)c − n] = b₀` is `βᵗΠ[c − H'(l)n]/λ`, so the budget is the
implementability condition `∑βᵗΠ[c − H'(l)n] = λb₀`, and `q₀ = 1` gives `λ = H'(l₀)`. -/
theorem exercise_16_11_i_impl {ι : Type*} {lam b0 : ℝ} {w q τ c n Hp : ι → ℝ} (hlam : lam ≠ 0)
    (hc : ∀ i, q i * (1 + τ i) = w i / lam) (hn : ∀ i, q i = w i * Hp i / lam) :
    HasSum (fun i => q i * ((1 + τ i) * c i - n i)) b0 ↔
      HasSum (fun i => w i * (c i - Hp i * n i)) (lam * b0) := by
  have e : ∀ i, w i * (c i - Hp i * n i) = lam * (q i * ((1 + τ i) * c i - n i)) := by
    intro i
    have h1 : q i * ((1 + τ i) * c i - n i) = q i * (1 + τ i) * c i - q i * n i := by ring
    rw [h1, hc i, hn i]; field_simp
  simp_rw [e]
  exact (hasSum_mul_left_iff hlam).symm

/-- LS, Exercise 16.11(i), p. 752: the date-0 term of the Ramsey Lagrangian adds `−ΦH'(l₀)b₀`
to the node term of `exercise_16_10_a`, so its derivative is
`(1 + Φ)(H'(l₀) − 1) − ΦH''(l₀)(1 − l₀) − ΦH''(l₀)b₀`. -/
theorem exercise_16_11_i_zero {Φ g b0 l Hp Hpp : ℝ} {H H' : ℝ → ℝ} (hH : HasDerivAt H Hp l)
    (hH' : HasDerivAt H' Hpp l) (hHp : H' l = Hp) :
    HasDerivAt (fun y => 1 - y - g + H y + Φ * (1 - y - g - H' y * (1 - y)) - Φ * H' y * b0)
      ((1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l) - Φ * Hpp * b0) l := by
  have h := (exercise_16_10_a (Φ := Φ) (g := g) hH hH' hHp).sub
    ((hH'.const_mul Φ).mul_const b0)
  convert h using 1

/-- LS, Exercise 16.11(k), p. 752: a continuation of the Ramsey plan is not a Ramsey plan. The
continuation leisure `l` satisfies the date-`t ≥ 1` condition; a Ramsey planner starting at `t`
with inherited debt `b` would impose the date-0 condition with `b`. Both hold only if
`ΦH''(l)b = 0`, so with `Φ ≠ 0`, `H''(l) ≠ 0` only if `b = 0`. -/
theorem exercise_16_11_k {Φ Φ' b Hp Hpp l : ℝ} (hΦ' : Φ' ≠ 0) (hH : Hpp ≠ 0)
    (h1 : (1 + Φ) * (Hp - 1) - Φ * Hpp * (1 - l) = 0)
    (h0 : (1 + Φ') * (Hp - 1) - Φ' * Hpp * (1 - l) - Φ' * Hpp * b = 0) (hΦ : Φ' = Φ) :
    b = 0 := by
  subst hΦ
  have : Φ' * Hpp * b = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hΦ' hH)

end LS.OptimalTaxation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 16.12: a Lucas–Stokey economy with a labour tax (LS, pp. 752–755)

Ljungqvist and Sargent (LS), Exercise 16.12: `u(c) + l`, `y = n = 1 − l`, a labour tax and
history-contingent debt; `g = .1` except at `t = 2` and `t = 3`, where `g = .2` or `.1` with
probability `.5` (read as independent draws).

* (a) The printed hint reuses the five states of Exercise 16.11, in which `g_3 = g_L` for sure:
  every history with `g_3 = g_H` has probability zero (`exercise_16_12_a_hint`). Seven states are
  needed, `(0, g_L), (1, g_L), (2, g_L), (2, g_H), (3, g_L), (3, g_H), (t ≥ 4, g_L)` (`Fin 7`
  values `0, …, 6`): `exercise_16_12_a` (stochastic matrix) and (b) `exercise_16_12_b`: each of
  the four histories `(1, 2, {3, 4}, {5, 6})` has probability `1/4` at `t = 3`, all others zero.
* (c–e) With `u_ℓ = 1` the household's conditions give `(1 − τ_t)u'(c_t) = 1` and the Arrow prices
  `p(s'|sᵗ) = βP(s, s')u'(c_{t+1})/u'(c_t)` (`exercise_16_12_e`).
* (g, h) A constant tax `τ̄` fixes `c` (`u'(c) = 1/(1 − τ̄)`), so `p = βP`; expected purchases
  have present value `.1/(1 − β) + (β² + β³)/20` and the budget (2) is
  `b₀ = τ̄c/(1 − β) − (1 − τ̄)(.1/(1 − β) + (β² + β³)/20)` (`exercise_16_12_g`); the
  state-contingent debt pays `(1 − τ̄)(g_H − g_L)` less after each high draw, at `t = 2` and at
  `t = 3` (`exercise_16_12_h`).
* (i–k) With `n = c + g` the node term of the Ramsey Lagrangian has derivative
  `u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`, independent of `g`; at `t = 0` the term `−Φu''(c₀)b₀` is
  added (`exercise_16_12_i`). Consumption and the tax are constant for `t ≥ 1` while labour
  absorbs `g` (`exercise_16_12_i_const`), and a continuation of the Ramsey plan is a Ramsey plan
  only if the inherited debt is zero (`exercise_16_12_k`).
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.12(a), p. 754: the printed five-state hint cannot represent the economy:
with `g = g_H` only in state `(2, g_H)`, every history `s_0, …, s_3` with `g_3 = g_H` has
probability zero under the chain of Exercise 16.11, whereas `Pr(g_3 = g_H) = .5`. -/
theorem exercise_16_12_a_hint (s : ℕ → Fin 5) (h3 : (s 3).val = 3) :
    exercise_16_11_prob s 3 = 0 := by
  rw [exercise_16_11_b s 3 (by norm_num)]
  have : ¬ ((s 0).val = 0 ∧ (s 1).val = 1 ∧ ((s 2).val = 2 ∨ (s 2).val = 3) ∧
      ∀ i, 3 ≤ i → i ≤ 3 → (s i).val = 4) := fun h => by
    have := h.2.2.2 3 le_rfl le_rfl; omega
  rw [ite_eq_right this]

/-- LS, Exercise 16.12(a), p. 754: the transition matrix on the seven states
`(0, g_L), (1, g_L), (2, g_L), (2, g_H), (3, g_L), (3, g_H), (t ≥ 4, g_L)`. -/
noncomputable def exercise_16_12_P (i j : Fin 7) : ℝ :=
  if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ (j.val = 2 ∨ j.val = 3) then 1 / 2
  else if (i.val = 2 ∨ i.val = 3) ∧ (j.val = 4 ∨ j.val = 5) then 1 / 2
  else if 4 ≤ i.val ∧ j.val = 6 then 1 else 0

/-- LS, Exercise 16.12(a), p. 754: the initial distribution, concentrated on `(0, g_L)`. -/
noncomputable def exercise_16_12_pi0 (i : Fin 7) : ℝ := if i.val = 0 then 1 else 0

/-- LS, Exercise 16.12(a), p. 754: `P` is a stochastic matrix and `π₀` a distribution. -/
theorem exercise_16_12_a :
    (∀ i j, 0 ≤ exercise_16_12_P i j) ∧ (∀ i, ∑ j, exercise_16_12_P i j = 1) ∧
      (∀ i, 0 ≤ exercise_16_12_pi0 i) ∧ ∑ i, exercise_16_12_pi0 i = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · unfold exercise_16_12_P; split_ifs <;> norm_num
  · rw [Fin.sum_univ_seven]; fin_cases i <;> norm_num [exercise_16_12_P]
  · unfold exercise_16_12_pi0; split_ifs <;> norm_num
  · rw [Fin.sum_univ_seven]; norm_num [exercise_16_12_pi0]

/-- LS, Exercise 16.12(b), p. 754: the probability of a history `s_0, s_1, s_2, s_3` is `1/4` if it
is one of `(1, 2, {3, 4}, {5, 6})` and `0` otherwise; so `g_2` and `g_3` are independent and each
equals `g_H` with probability `1/2`. -/
theorem exercise_16_12_b (a b c d : Fin 7) :
    exercise_16_12_pi0 a * exercise_16_12_P a b * exercise_16_12_P b c * exercise_16_12_P c d =
      if a.val = 0 ∧ b.val = 1 ∧ (c.val = 2 ∨ c.val = 3) ∧ (d.val = 4 ∨ d.val = 5) then 1 / 4
      else 0 := by
  have hab : exercise_16_12_pi0 a * exercise_16_12_P a b =
      if a.val = 0 ∧ b.val = 1 then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [exercise_16_12_P, exercise_16_12_pi0]
  rw [hab]
  by_cases h1 : a.val = 0 ∧ b.val = 1
  · have hb : b = 1 := Fin.ext h1.2
    subst hb
    have hc : exercise_16_12_P 1 c = if c.val = 2 ∨ c.val = 3 then 1 / 2 else 0 := by
      fin_cases c <;> norm_num [exercise_16_12_P]
    rw [ite_eq_left h1, one_mul, hc]
    by_cases h2 : c.val = 2 ∨ c.val = 3
    · have hd : exercise_16_12_P c d = if d.val = 4 ∨ d.val = 5 then 1 / 2 else 0 := by
        have h' : ∀ c' d' : Fin 7, (c'.val = 2 ∨ c'.val = 3) →
            exercise_16_12_P c' d' = if d'.val = 4 ∨ d'.val = 5 then 1 / 2 else 0 := by
          intro c' d' hc'
          fin_cases c' <;> fin_cases d' <;> simp_all [exercise_16_12_P]
        exact h' c d h2
      rw [ite_eq_left h2, hd]
      by_cases h3 : d.val = 4 ∨ d.val = 5
      · rw [ite_eq_left h3, ite_eq_left ⟨h1.1, rfl, h2, h3⟩]; norm_num
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.2.2.2), mul_zero]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.2.1), zero_mul]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), zero_mul, zero_mul]

/-- LS, Exercise 16.12(c–e), p. 754: with `u_ℓ = 1` and wage one the household's conditions
`βᵗΠ_t u'(c_t) = λq_t` and `βᵗΠ_t = λq_t(1 − τ_t)` give `(1 − τ_t)u'(c_t) = 1`; with
`Π_{t+1} = Π_tP(s, s')` the Arrow price is `p(s'|sᵗ) = βP(s, s')u'(c_{t+1})/u'(c_t)`. -/
theorem exercise_16_12_e {β lam pr Pss q q1 τ up up1 : ℝ} (t : ℕ) (hβ : β ≠ 0) (hpr : pr ≠ 0)
    (hlam : lam ≠ 0) (hup : up ≠ 0) (hc : β ^ t * pr * up = lam * q)
    (hn : β ^ t * pr = lam * q * (1 - τ)) (hc1 : β ^ (t + 1) * (pr * Pss) * up1 = lam * q1) :
    (1 - τ) * up = 1 ∧ q1 / q = β * Pss * up1 / up := by
  have hb : β ^ t * pr ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) hpr
  have hq : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; exact mul_ne_zero hb hup hc
  constructor
  · have : β ^ t * pr * ((1 - τ) * up - 1) = 0 := by linear_combination (1 - τ) * hc - hn
    linarith [(mul_eq_zero.1 this).resolve_left hb]
  · rw [div_eq_div_iff hq hup]
    have : lam * (q1 * up - β * Pss * up1 * q) = 0 := by
      rw [pow_succ] at hc1; linear_combination β * Pss * up1 * hc - up * hc1
    linarith [(mul_eq_zero.1 this).resolve_left hlam]

/-- LS, Exercise 16.12(g), p. 754: under a constant tax `τ̄`, `c` is constant and `q_t = βᵗΠ_t`.
Expected purchases are `.1` except `.15` at `t = 2, 3`, with present value
`.1/(1 − β) + (β² + β³)/20`; the budget (2), `∑βᵗE[τ̄(c + g_t) − g_t] = b₀`, is
`b₀ = τ̄c/(1 − β) − (1 − τ̄)(.1/(1 − β) + (β² + β³)/20)`. -/
theorem exercise_16_12_g {β τ c b0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hbud : HasSum (fun t : ℕ => β ^ t * (τ * c - (1 - τ) *
      (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))) b0) :
    HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))
        (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) ∧
      b0 = τ * c / (1 - β) - (1 - τ) * (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) := by
  have hg := hasSum_geometric_of_lt_one hβ0 hβ1
  have hpv : HasSum (fun t : ℕ => β ^ t * (1 / 10 + if t = 2 ∨ t = 3 then 1 / 20 else 0))
      (1 / 10 / (1 - β) + (β ^ 2 + β ^ 3) / 20) := by
    have h2 := ((hg.mul_right (1 / 10)).add (hasSum_ite_eq 2 (β ^ 2 / 20))).add
      (hasSum_ite_eq 3 (β ^ 3 / 20))
    convert h2 using 1
    · funext t
      by_cases h2 : t = 2
      · subst h2; simp; ring
      · by_cases h3 : t = 3
        · subst h3; simp; ring
        · simp [h2, h3]
    · rw [div_eq_mul_inv]; ring
  refine ⟨hpv, ?_⟩
  have h3 := (hg.mul_right (τ * c)).sub (hpv.mul_left (1 - τ))
  have e := hbud.unique (by convert h3 using 1; funext t; ring)
  rw [e, div_eq_mul_inv]; ring

/-- LS, Exercise 16.12(g, h), p. 754: under the constant tax the debt is the value of future
surpluses `σ(g) = τ̄(c + g) − g`: `b₆ = σ_L + βb₆`, `b₄ = σ_L + βb₆`, `b₅ = σ_H + βb₆`,
`b₂ = σ_L + β(b₄ + b₅)/2`, `b₃ = σ_H + β(b₄ + b₅)/2`. Then `b₄ = b₆` and each high draw lowers
the payout by `(1 − τ̄)(g_H − g_L) > 0` (for `τ̄ < 1`): `b₅ < b₄` at `t = 3` and `b₃ < b₂` at
`t = 2`; every history `(1, 2, a, d, 7, 7, …)` receives `b_a` at `t = 2`, `b_d` at `t = 3` and
`b₆ = b₄` afterwards. -/
theorem exercise_16_12_h {β τ c gL gH b2 b3 b4 b5 b6 : ℝ} (hτ : τ < 1) (hg : gL < gH)
    (h6 : b6 = τ * (c + gL) - gL + β * b6) (h4 : b4 = τ * (c + gL) - gL + β * b6)
    (h5 : b5 = τ * (c + gH) - gH + β * b6)
    (h2 : b2 = τ * (c + gL) - gL + β * ((b4 + b5) / 2))
    (h3 : b3 = τ * (c + gH) - gH + β * ((b4 + b5) / 2)) :
    b4 = b6 ∧ b5 = b4 - (1 - τ) * (gH - gL) ∧ b3 = b2 - (1 - τ) * (gH - gL) ∧ b5 < b4 ∧
      b3 < b2 := by
  have hp : 0 < (1 - τ) * (gH - gL) := mul_pos (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- LS, Exercise 16.12(i), p. 755: with `n = c + g`, the node term of the Ramsey Lagrangian,
`u(c) + 1 − c − g + Φ[u'(c)c − c − g]`, has derivative `u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`
(independent of `g`); the date-0 term, which adds `−Φu'(c₀)b₀`, has the extra derivative
`−Φu''(c₀)b₀`. -/
theorem exercise_16_12_i {Φ g b0 c up upp : ℝ} {u u' : ℝ → ℝ} (hu : HasDerivAt u up c)
    (hu' : HasDerivAt u' upp c) (hup : u' c = up) :
    HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)))
        (up - 1 + Φ * (upp * c + up - 1)) c ∧
      HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)) - Φ * u' y * b0)
        (up - 1 + Φ * (upp * c + up - 1) - Φ * upp * b0) c := by
  have hy : HasDerivAt (fun y : ℝ => y + g) 1 c := (hasDerivAt_id' c).add_const g
  have h1 := ((hu.add_const 1).sub hy).add (((hu'.mul (hasDerivAt_id' c)).sub hy).const_mul Φ)
  have h1' : HasDerivAt (fun y => u y + 1 - (y + g) + Φ * (u' y * y - (y + g)))
      (up - 1 + Φ * (upp * c + up - 1)) c := by
    convert h1 using 1; rw [hup]; ring
  exact ⟨h1', h1'.sub ((hu'.const_mul Φ).mul_const b0)⟩

/-- LS, Exercise 16.12(i, j), p. 755: if the residual `D(c) = u'(c) − 1 + Φ[u''(c)c + u'(c) − 1]`
has one root and vanishes at every node of date `t ≥ 1`, then consumption and the labour tax
`τ = 1 − 1/u'(c)` (from `(1 − τ)u'(c) = 1`) are the same at all those nodes while labour
`n = c + g` moves one for one with `g`. -/
theorem exercise_16_12_i_const {ι : Type*} {D up : ℝ → ℝ}
    (huniq : ∀ x y, D x = 0 → D y = 0 → x = y) {c τ n g : ι → ℝ} (hD : ∀ i, D (c i) = 0)
    (hτ : ∀ i, (1 - τ i) * up (c i) = 1) (hn : ∀ i, n i = c i + g i) (i j : ι) :
    c i = c j ∧ τ i = τ j ∧ n i - n j = g i - g j := by
  have hc := huniq _ _ (hD i) (hD j)
  refine ⟨hc, ?_, by rw [hn i, hn j, hc]; ring⟩
  have e1 := hτ i
  have e2 := hτ j
  rw [hc] at e1
  have hne : up (c j) ≠ 0 := by intro h; rw [h, mul_zero] at e2; exact zero_ne_one e2
  have : up (c j) * (τ j - τ i) = 0 := by linear_combination e1 - e2
  linarith [(mul_eq_zero.1 this).resolve_left hne]

/-- LS, Exercise 16.12(k), p. 755: a continuation of the Ramsey plan is not a Ramsey plan. If the
continuation consumption satisfies the date-`t ≥ 1` condition and also the date-0 condition of
a planner inheriting debt `b` (with the same `Φ ≠ 0`), then `Φu''(c)b = 0`, so `b = 0` when
`u'' ≠ 0`. -/
theorem exercise_16_12_k {Φ b c up upp : ℝ} (hΦ : Φ ≠ 0) (hu : upp ≠ 0)
    (h1 : up - 1 + Φ * (upp * c + up - 1) = 0)
    (h0 : up - 1 + Φ * (upp * c + up - 1) - Φ * upp * b = 0) : b = 0 := by
  have : Φ * upp * b = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hΦ hu)

end LS.OptimalTaxation

set_option linter.style.longLine false
#print axioms LS.OptimalTaxation.eq_16_2_4
#print axioms LS.OptimalTaxation.eq_16_2_11
#print axioms LS.OptimalTaxation.eq_16_2_12
#print axioms LS.OptimalTaxation.eq_16_2_13
#print axioms LS.OptimalTaxation.hh_unbounded_of_arbitrage
#print axioms LS.OptimalTaxation.eq_16_2_12_of_bounded
#print axioms LS.OptimalTaxation.hhQ
#print axioms LS.OptimalTaxation.hhQ_succ
#print axioms LS.OptimalTaxation.hhWealth
#print axioms LS.OptimalTaxation.hh_pv_finite
#print axioms LS.OptimalTaxation.hh_pv_partial
#print axioms LS.OptimalTaxation.eq_16_2_14_partial
#print axioms LS.OptimalTaxation.eq_16_2_14
#print axioms LS.OptimalTaxation.eq_16_2_18
#print axioms LS.OptimalTaxation.hh_firm_zero_profit
#print axioms LS.OptimalTaxation.hh_profit_bounded_ray
#print axioms LS.OptimalTaxation.RamseyEconomy
#print axioms LS.OptimalTaxation.RamseyEconomy.mk
#print axioms LS.OptimalTaxation.RamseyEconomy.β
#print axioms LS.OptimalTaxation.RamseyEconomy.δ
#print axioms LS.OptimalTaxation.RamseyEconomy.F
#print axioms LS.OptimalTaxation.RamseyEconomy.Fk
#print axioms LS.OptimalTaxation.RamseyEconomy.Fn
#print axioms LS.OptimalTaxation.RamseyEconomy.uc
#print axioms LS.OptimalTaxation.RamseyEconomy.ul
#print axioms LS.OptimalTaxation.rmFeasible
#print axioms LS.OptimalTaxation.rmIsCE
#print axioms LS.OptimalTaxation.rmIsRamsey
#print axioms LS.OptimalTaxation.rm_chamley_revenue
#print axioms LS.OptimalTaxation.rm_household_budget
#print axioms LS.OptimalTaxation.rmChamleyK
#print axioms LS.OptimalTaxation.eq_16_4_2
#print axioms LS.OptimalTaxation.eq_16_4_3
#print axioms LS.OptimalTaxation.eq_16_4_4
#print axioms LS.OptimalTaxation.eq_16_4_5
#print axioms LS.OptimalTaxation.proposition_1
#print axioms LS.OptimalTaxation.proposition_1_seq
#print axioms LS.OptimalTaxation.prImpl
#print axioms LS.OptimalTaxation.prA
#print axioms LS.OptimalTaxation.eq_16_5_3
#print axioms LS.OptimalTaxation.eq_16_5_3a
#print axioms LS.OptimalTaxation.eq_16_5_4
#print axioms LS.OptimalTaxation.eq_16_5_5
#print axioms LS.OptimalTaxation.prR
#print axioms LS.OptimalTaxation.prTauN
#print axioms LS.OptimalTaxation.prTauK
#print axioms LS.OptimalTaxation.prWealth
#print axioms LS.OptimalTaxation.prDebt
#print axioms LS.OptimalTaxation.pr_implementable_ce
#print axioms LS.OptimalTaxation.pr_initial
#print axioms LS.OptimalTaxation.pr_primal_approach
#print axioms LS.OptimalTaxation.prIsPrimalOpt
#print axioms LS.OptimalTaxation.pr_ramsey_iff_primal
#print axioms LS.OptimalTaxation.prExample
#print axioms LS.OptimalTaxation.pr_ce_instance
#print axioms LS.OptimalTaxation.prV
#print axioms LS.OptimalTaxation.pr_V_phi_zero
#print axioms LS.OptimalTaxation.pr_J_deriv_c
#print axioms LS.OptimalTaxation.pr_J_deriv_n
#print axioms LS.OptimalTaxation.pr_J_deriv_k
#print axioms LS.OptimalTaxation.pr_J_deriv_c0
#print axioms LS.OptimalTaxation.pr_J_deriv_n0
#print axioms LS.OptimalTaxation.eq_16_5_9
#print axioms LS.OptimalTaxation.eq_16_5_11
#print axioms LS.OptimalTaxation.eq_16_5_12
#print axioms LS.OptimalTaxation.pr_zero_capital_tax
#print axioms LS.OptimalTaxation.eq_16_6_1
#print axioms LS.OptimalTaxation.lv_first_best_taxes
#print axioms LS.OptimalTaxation.lv_capital_levy
#print axioms LS.OptimalTaxation.eq_16_7_1
#print axioms LS.OptimalTaxation.crV
#print axioms LS.OptimalTaxation.eq_16_7_2
#print axioms LS.OptimalTaxation.eq_16_7_3
#print axioms LS.OptimalTaxation.eq_16_7_4
#print axioms LS.OptimalTaxation.cr_capital_tax
#print axioms LS.OptimalTaxation.cr_capital_tax_sign
#print axioms LS.OptimalTaxation.stNodeSum
#print axioms LS.OptimalTaxation.st_nodeSum_succ
#print axioms LS.OptimalTaxation.st_nodeSum_add
#print axioms LS.OptimalTaxation.st_nodeSum_const_mul
#print axioms LS.OptimalTaxation.st_nodeSum_sub
#print axioms LS.OptimalTaxation.st_nodeSum_eq_zero
#print axioms LS.OptimalTaxation.st_nodeSum_congr
#print axioms LS.OptimalTaxation.eq_16_8_5
#print axioms LS.OptimalTaxation.eq_16_8_6
#print axioms LS.OptimalTaxation.stQ
#print axioms LS.OptimalTaxation.eq_16_8_8
#print axioms LS.OptimalTaxation.eq_16_8_9
#print axioms LS.OptimalTaxation.stKin
#print axioms LS.OptimalTaxation.stWealth
#print axioms LS.OptimalTaxation.st_consolidate
#print axioms LS.OptimalTaxation.eq_16_8_6_of_bounded
#print axioms LS.OptimalTaxation.st_pv_finite
#print axioms LS.OptimalTaxation.eq_16_8_7
#print axioms LS.OptimalTaxation.stPath
#print axioms LS.OptimalTaxation.st_mem_path
#print axioms LS.OptimalTaxation.stFirstTrue
#print axioms LS.OptimalTaxation.st_firstTrue_eq_zero
#print axioms LS.OptimalTaxation.st_pathwise_tvc_insufficient
#print axioms LS.OptimalTaxation.eq_16_10_1
#print axioms LS.OptimalTaxation.zh_euler
#print axioms LS.OptimalTaxation.zh_debt_value
#print axioms LS.OptimalTaxation.zh_net_revenue
#print axioms LS.OptimalTaxation.zhTau
#print axioms LS.OptimalTaxation.zhDebt
#print axioms LS.OptimalTaxation.zh_wealth
#print axioms LS.OptimalTaxation.zh_revenue
#print axioms LS.OptimalTaxation.zh_alternative_policy
#print axioms LS.OptimalTaxation.zh_infinitely_many
#print axioms LS.OptimalTaxation.zh_one_state_unique
#print axioms LS.OptimalTaxation.eq_16_9_3
#print axioms LS.OptimalTaxation.eq_16_9_4
#print axioms LS.OptimalTaxation.eq_16_9_5
#print axioms LS.OptimalTaxation.ea_J_deriv_k
#print axioms LS.OptimalTaxation.eq_16_10_4
#print axioms LS.OptimalTaxation.eq_16_11_1
#print axioms LS.OptimalTaxation.eq_16_11_2
#print axioms LS.OptimalTaxation.eq_16_11_4
#print axioms LS.OptimalTaxation.eq_16_11_5
#print axioms LS.OptimalTaxation.eq_16_11_6
#print axioms LS.OptimalTaxation.ea_eq_16_11_5_needs_H_pos
#print axioms LS.OptimalTaxation.ea_crra_H
#print axioms LS.OptimalTaxation.ea_capital_bound_concave
#print axioms LS.OptimalTaxation.ea_capital_bound
#print axioms LS.OptimalTaxation.zpGamma
#print axioms LS.OptimalTaxation.zp_gamma_const
#print axioms LS.OptimalTaxation.zp_gamma_neg
#print axioms LS.OptimalTaxation.zp_min_step
#print axioms LS.OptimalTaxation.zp_constant_of_le
#print axioms LS.OptimalTaxation.zp_constant_of_ge
#print axioms LS.OptimalTaxation.zp_prob_one
#print axioms LS.OptimalTaxation.zp_prob_pos
#print axioms LS.OptimalTaxation.proposition_2
#print axioms LS.OptimalTaxation.proposition_2_econ
#print axioms LS.OptimalTaxation.proposition_2_const
#print axioms LS.OptimalTaxation.luW
#print axioms LS.OptimalTaxation.luB0
#print axioms LS.OptimalTaxation.eq_16_12_4
#print axioms LS.OptimalTaxation.eq_16_12_5
#print axioms LS.OptimalTaxation.lu_history_independent
#print axioms LS.OptimalTaxation.lu_log_unique
#print axioms LS.OptimalTaxation.eq_16_12_6
#print axioms LS.OptimalTaxation.eq_16_12_7a
#print axioms LS.OptimalTaxation.eq_16_12_7b
#print axioms LS.OptimalTaxation.lu_fn8_square
#print axioms LS.OptimalTaxation.lu_fn8_le
#print axioms LS.OptimalTaxation.lu_fn8
#print axioms LS.OptimalTaxation.lu_nodeSum_mono
#print axioms LS.OptimalTaxation.lu_nodeSum_zero
#print axioms LS.OptimalTaxation.lu_le_nodeSum
#print axioms LS.OptimalTaxation.eq_16_12_8
#print axioms LS.OptimalTaxation.eq_16_12_9
#print axioms LS.OptimalTaxation.lu_phi_zero_tax
#print axioms LS.OptimalTaxation.lu_phi_zero_pv
#print axioms LS.OptimalTaxation.lu_phi_pos
#print axioms LS.OptimalTaxation.eq_16_12_10a
#print axioms LS.OptimalTaxation.eq_16_12_11
#print axioms LS.OptimalTaxation.lu_fixed_zero
#print axioms LS.OptimalTaxation.lu_isUnit
#print axioms LS.OptimalTaxation.eq_16_12_14
#print axioms LS.OptimalTaxation.sm_ex1_constant
#print axioms LS.OptimalTaxation.sm_ex1_tax
#print axioms LS.OptimalTaxation.sm_ex1_balanced
#print axioms LS.OptimalTaxation.sm_ex2_revenue
#print axioms LS.OptimalTaxation.sm_ex2_debt
#print axioms LS.OptimalTaxation.sm_ex2_rollover
#print axioms LS.OptimalTaxation.eq_16_13_1a
#print axioms LS.OptimalTaxation.eq_16_13_1b
#print axioms LS.OptimalTaxation.sm_c0_vs_c
#print axioms LS.OptimalTaxation.sm_tax_order
#print axioms LS.OptimalTaxation.sm_price_order
#print axioms LS.OptimalTaxation.sm_time_inconsistent
#print axioms LS.OptimalTaxation.sm_forward
#print axioms LS.OptimalTaxation.sm_forward_tendsto
#print axioms LS.OptimalTaxation.sm_weighted_budget
#print axioms LS.OptimalTaxation.eq_16_14_1
#print axioms LS.OptimalTaxation.sm_markov_nodeSum
#print axioms LS.OptimalTaxation.eq_16_14_1_markov
#print axioms LS.OptimalTaxation.eq_16_14_2
#print axioms LS.OptimalTaxation.eq_16_14_3
#print axioms LS.OptimalTaxation.eq_16_15_3
#print axioms LS.OptimalTaxation.eq_16_15_4
#print axioms LS.OptimalTaxation.eq_16_15_5
#print axioms LS.OptimalTaxation.eq_16_15_6
#print axioms LS.OptimalTaxation.eq_16_15_8
#print axioms LS.OptimalTaxation.amTree
#print axioms LS.OptimalTaxation.amPsi
#print axioms LS.OptimalTaxation.amGam
#print axioms LS.OptimalTaxation.am_tree_eq
#print axioms LS.OptimalTaxation.am_abel
#print axioms LS.OptimalTaxation.eq_16_15_10a
#print axioms LS.OptimalTaxation.eq_16_15_11a
#print axioms LS.OptimalTaxation.eq_16_15_11b
#print axioms LS.OptimalTaxation.eq_16_15_12
#print axioms LS.OptimalTaxation.am_martingale_tree
#print axioms LS.OptimalTaxation.am_doob
#print axioms LS.OptimalTaxation.am_deterministic
#print axioms LS.OptimalTaxation.am_tail_first_best
#print axioms LS.OptimalTaxation.am_tail_is_ls
#print axioms LS.OptimalTaxation.eq_16_15_13
#print axioms LS.OptimalTaxation.am_ctilde_lt_c0
#print axioms LS.OptimalTaxation.eq_16_16_6
#print axioms LS.OptimalTaxation.ck_mrs
#print axioms LS.OptimalTaxation.ck_R_ge_one
#print axioms LS.OptimalTaxation.eq_16_16_7
#print axioms LS.OptimalTaxation.eq_16_16_10
#print axioms LS.OptimalTaxation.ck_eq_16_16_10_printed_false
#print axioms LS.OptimalTaxation.ck_homothetic
#print axioms LS.OptimalTaxation.ck_assumption1
#print axioms LS.OptimalTaxation.eq_16_16_13
#print axioms LS.OptimalTaxation.eq_16_16_14
#print axioms LS.OptimalTaxation.eq_16_16_16
#print axioms LS.OptimalTaxation.ck_tau_c1_zero
#print axioms LS.OptimalTaxation.eq_16_16_17
#print axioms LS.OptimalTaxation.eq_16_16_20
#print axioms LS.OptimalTaxation.ck_R_one
#print axioms LS.OptimalTaxation.ck_sign_problem
#print axioms LS.OptimalTaxation.eq_16_17_1
#print axioms LS.OptimalTaxation.fp_scale_R
#print axioms LS.OptimalTaxation.fp_scale_budget
#print axioms LS.OptimalTaxation.fp_sunspot
#print axioms LS.OptimalTaxation.fp_cia_binds
#print axioms LS.OptimalTaxation.eq_16_17_4
#print axioms LS.OptimalTaxation.fp_fiscal_determinate
#print axioms LS.OptimalTaxation.eq_16_17_5
#print axioms LS.OptimalTaxation.jm_euler_homog
#print axioms LS.OptimalTaxation.eq_16_18_6
#print axioms LS.OptimalTaxation.eq_16_18_7
#print axioms LS.OptimalTaxation.jm_pv_human_capital
#print axioms LS.OptimalTaxation.eq_16_18_8
#print axioms LS.OptimalTaxation.eq_16_18_9
#print axioms LS.OptimalTaxation.eq_16_18_10
#print axioms LS.OptimalTaxation.jm_V_n_equal
#print axioms LS.OptimalTaxation.eq_16_18_14
#print axioms LS.OptimalTaxation.eq_16_18_15
#print axioms LS.OptimalTaxation.jm_steady_constraint
#print axioms LS.OptimalTaxation.eq_16_18_16
#print axioms LS.OptimalTaxation.eq_16_18_17
#print axioms LS.OptimalTaxation.jm_tau_zero
#print axioms LS.OptimalTaxation.jm_V_derivs
#print axioms LS.OptimalTaxation.eq_16_19_1
#print axioms LS.OptimalTaxation.eq_16_19_2
#print axioms LS.OptimalTaxation.eq_16_19_3
#print axioms LS.OptimalTaxation.jm_tau_c_first_best
#print axioms LS.OptimalTaxation.eq_16_19_4
#print axioms LS.OptimalTaxation.jm_crra_partials
#print axioms LS.OptimalTaxation.jm_crra_class
#print axioms LS.OptimalTaxation.jm_log_class
#print axioms LS.OptimalTaxation.jm_steady_debt
#print axioms LS.OptimalTaxation.jm_steady_debt_printed_false
#print axioms LS.OptimalTaxation.exercise_16_1_a
#print axioms LS.OptimalTaxation.exercise_16_1_efficiency
#print axioms LS.OptimalTaxation.exercise_16_2_a_prices
#print axioms LS.OptimalTaxation.exercise_16_2_a_impl
#print axioms LS.OptimalTaxation.exercise_16_2_b
#print axioms LS.OptimalTaxation.exercise_16_2_c_wedges
#print axioms LS.OptimalTaxation.exercise_16_2_c_budget
#print axioms LS.OptimalTaxation.exercise_16_2_c_levy
#print axioms LS.OptimalTaxation.exercise_16_3_log
#print axioms LS.OptimalTaxation.exercise_16_3_a
#print axioms LS.OptimalTaxation.exercise_16_3_b
#print axioms LS.OptimalTaxation.exercise_16_4_a
#print axioms LS.OptimalTaxation.exercise_16_4_a_zero
#print axioms LS.OptimalTaxation.exercise_16_4_b
#print axioms LS.OptimalTaxation.exercise_16_4_c_foc
#print axioms LS.OptimalTaxation.exercise_16_4_c
#print axioms LS.OptimalTaxation.exercise_16_5_alternating_pv
#print axioms LS.OptimalTaxation.exercise_16_6_a
#print axioms LS.OptimalTaxation.exercise_16_6_b_pointwise
#print axioms LS.OptimalTaxation.exercise_16_6_b
#print axioms LS.OptimalTaxation.exercise_16_6_c
#print axioms LS.OptimalTaxation.exercise_16_6_c_unique
#print axioms LS.OptimalTaxation.exercise_16_6_b_beyond_peak
#print axioms LS.OptimalTaxation.exercise_16_5_a
#print axioms LS.OptimalTaxation.exercise_16_5_b
#print axioms LS.OptimalTaxation.exercise_16_5_c_foc
#print axioms LS.OptimalTaxation.exercise_16_5_c_optimal
#print axioms LS.OptimalTaxation.exercise_16_5_closed
#print axioms LS.OptimalTaxation.exercise_16_5_c
#print axioms LS.OptimalTaxation.exercise_16_5_d
#print axioms LS.OptimalTaxation.exercise_16_5_f
#print axioms LS.OptimalTaxation.exercise_16_7_b
#print axioms LS.OptimalTaxation.exercise_16_7_d
#print axioms LS.OptimalTaxation.exercise_16_7_e
#print axioms LS.OptimalTaxation.exercise_16_7_f
#print axioms LS.OptimalTaxation.exercise_16_8_a
#print axioms LS.OptimalTaxation.exercise_16_8_b
#print axioms LS.OptimalTaxation.exercise_16_8_c
#print axioms LS.OptimalTaxation.exercise_16_9_c
#print axioms LS.OptimalTaxation.exercise_16_10_a
#print axioms LS.OptimalTaxation.exercise_16_10_b
#print axioms LS.OptimalTaxation.exercise_16_10_c
#print axioms LS.OptimalTaxation.exercise_16_10_c_assets
#print axioms LS.OptimalTaxation.exercise_16_13_phi
#print axioms LS.OptimalTaxation.exercise_16_13_period0
#print axioms LS.OptimalTaxation.exercise_16_13_log
#print axioms LS.OptimalTaxation.exercise_16_13_ex2
#print axioms LS.OptimalTaxation.exercise_16_11_P
#print axioms LS.OptimalTaxation.exercise_16_11_pi0
#print axioms LS.OptimalTaxation.exercise_16_11_prob
#print axioms LS.OptimalTaxation.exercise_16_11_a
#print axioms LS.OptimalTaxation.exercise_16_11_b1
#print axioms LS.OptimalTaxation.exercise_16_11_b
#print axioms LS.OptimalTaxation.exercise_16_11_H_printed
#print axioms LS.OptimalTaxation.exercise_16_11_H_interior
#print axioms LS.OptimalTaxation.exercise_16_11_e
#print axioms LS.OptimalTaxation.exercise_16_11_f
#print axioms LS.OptimalTaxation.exercise_16_11_g
#print axioms LS.OptimalTaxation.exercise_16_11_h
#print axioms LS.OptimalTaxation.exercise_16_11_i_impl
#print axioms LS.OptimalTaxation.exercise_16_11_i_zero
#print axioms LS.OptimalTaxation.exercise_16_11_k
#print axioms LS.OptimalTaxation.exercise_16_12_a_hint
#print axioms LS.OptimalTaxation.exercise_16_12_P
#print axioms LS.OptimalTaxation.exercise_16_12_pi0
#print axioms LS.OptimalTaxation.exercise_16_12_a
#print axioms LS.OptimalTaxation.exercise_16_12_b
#print axioms LS.OptimalTaxation.exercise_16_12_e
#print axioms LS.OptimalTaxation.exercise_16_12_g
#print axioms LS.OptimalTaxation.exercise_16_12_h
#print axioms LS.OptimalTaxation.exercise_16_12_i
#print axioms LS.OptimalTaxation.exercise_16_12_i_const
#print axioms LS.OptimalTaxation.exercise_16_12_k
