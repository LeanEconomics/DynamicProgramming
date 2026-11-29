/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field
import LSFiscalPoliciesGrowth.Firm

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
