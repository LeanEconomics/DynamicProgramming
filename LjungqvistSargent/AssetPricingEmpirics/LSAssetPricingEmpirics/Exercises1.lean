/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercises 14.2–14.3: regime switching and growth slowdowns

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.2–14.3,
pp. 611–613.

* Exercise 14.2: consumption grows by `exp(α₀ − α₁s + ε')`, `ε' ∼ N(µ, τ²)` independent of the
  two-state chain `s ∈ {0, 1}`. The one-period bond price is
  `q₁(s) = β exp(−γ(α₀ − α₁s) − γµ + γ²τ²/2)` (`exercise_14_2_a`), the two-period price is
  `q₂(s) = q₁(s) ∑_{s'} P(s, s') q₁(s')` (`exercise_14_2_b`), with the explicit two-state form
  (`ex142_q2_zero`, `ex142_q2_one`). Short rates are procyclical: `q₁(0) < q₁(1)`
  (`exercise_14_2_d`); so are long rates, for every transition matrix:
  `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0` (`exercise_14_2_e`). The long rate's
  cyclical swing (per period) never exceeds the short rate's (`exercise_14_2_e_amplitude`) and
  exceeds half of it iff `π₀ + π₁ > 1`, i.e. iff regimes are persistent
  (`exercise_14_2_e_permanence`).
* Exercise 14.3 (the dividend growth factor, printed both as `γ` and as `ν`, is written `ν`;
  `γ` is risk aversion): once growth stops the price is `βd/(1 − β)`
  (`exercise_14_3_stopped`, `exercise_14_3_stopped_sum`); while growing it is `kd` with
  `k = β(πν^{1−γ} + (1 − π)/(1 − β))/(1 − βπν^{1−γ})` (`exercise_14_3_b`, unique among linear
  pricing functions: `exercise_14_3_b_unique`). The price is not a function of the dividend alone
  unless `γ = 1` (`exercise_14_3_b_not_markov`). At the first stop the price falls,
  `p_{T−1} > p_T`, iff `γ < 1` (`exercise_14_3_c`), and rises iff `γ > 1`
  (`exercise_14_3_c_rise`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

/-- `∫ exp(a + tx) dN(µ, v) = exp(a + µt + vt²/2)`. -/
theorem ex142_integral_exp (μ : ℝ) (v : NNReal) (a t : ℝ) :
    ∫ x, Real.exp (a + t * x) ∂(gaussianReal μ v) = Real.exp (a + μ * t + v * t ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) t
  simp only [mgf] at h
  simp only [Real.exp_add, integral_const_mul]
  rw [h, Real.exp_add, mul_assoc]

/-- LS, Exercise 14.2(a): the one-period bond price
`q₁(s) = β exp(−γ(α₀ − α₁s) − γµ + γ²τ²/2)`. -/
noncomputable def ex142_q1 (β γ α₀ α₁ μ τ s : ℝ) : ℝ :=
  β * Real.exp (-γ * (α₀ - α₁ * s) - γ * μ + γ ^ 2 * τ ^ 2 / 2)

/-- LS, Exercise 14.2(a), p. 611: with `ε' ∼ N(µ, τ²)`,
`E[β(C'/C)^{−γ}] = β E exp(−γ(α₀ − α₁s + ε')) = q₁(s)`, and the short rate is `1/q₁(s)` with
`log(1/q₁(s)) = −log β + γ(α₀ − α₁s) + γµ − γ²τ²/2`. -/
theorem exercise_14_2_a {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ s : ℝ) :
    ∫ x, β * Real.exp (-γ * (α₀ - α₁ * s + x)) ∂(gaussianReal μ (τ ^ 2).toNNReal) =
      ex142_q1 β γ α₀ α₁ μ τ s ∧
    Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ s) =
      -Real.log β + γ * (α₀ - α₁ * s) + γ * μ - γ ^ 2 * τ ^ 2 / 2 := by
  constructor
  · have e : (fun x => β * Real.exp (-γ * (α₀ - α₁ * s + x))) =
        fun x => β * Real.exp (-γ * (α₀ - α₁ * s) + (-γ) * x) := by
      funext x; congr 2; ring
    rw [e, integral_const_mul, ex142_integral_exp, Real.coe_toNNReal _ (sq_nonneg τ), ex142_q1]
    congr 2
    ring
  · rw [ex142_q1, one_div, Real.log_inv, Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- The two-state transition matrix `P = [[π₀, 1 − π₀], [1 − π₁, π₁]]` of Exercise 14.2(iii). -/
def ex142_P (π₀ π₁ : ℝ) : Fin 2 → Fin 2 → ℝ := ![![π₀, 1 - π₀], ![1 - π₁, π₁]]

/-- LS, Exercise 14.2(b): the two-period bond price
`q₂(s) = ∑_{s'} P(s, s') E[m'm'' | s, s']`, the expectation over the independent pair
`(ε', ε'') ∼ N(µ, τ²) ⊗ N(µ, τ²)`. -/
noncomputable def ex142_q2 (β γ α₀ α₁ μ τ π₀ π₁ : ℝ) (i : Fin 2) : ℝ :=
  ∑ j, ex142_P π₀ π₁ i j * ∫ p : ℝ × ℝ, β * Real.exp (-γ * (α₀ - α₁ * (i : ℕ) + p.1)) *
    (β * Real.exp (-γ * (α₀ - α₁ * (j : ℕ) + p.2)))
    ∂((gaussianReal μ (τ ^ 2).toNNReal).prod (gaussianReal μ (τ ^ 2).toNNReal))

/-- LS, Exercise 14.2(b), p. 611: `q₂(s) = q₁(s) ∑_{s'} P(s, s') q₁(s')`; the two-period gross
rate in one-period units is `q₂(s)^{−1/2}`. -/
theorem exercise_14_2_b {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) (i : Fin 2) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ i = ex142_q1 β γ α₀ α₁ μ τ (i : ℕ) *
      ∑ j, ex142_P π₀ π₁ i j * ex142_q1 β γ α₀ α₁ μ τ (j : ℕ) := by
  rw [ex142_q2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (fun x => β * Real.exp (-γ * (α₀ - α₁ * (i : ℕ) + x)))
    (fun y => β * Real.exp (-γ * (α₀ - α₁ * (j : ℕ) + y))),
    (exercise_14_2_a hβ γ α₀ α₁ μ τ _).1, (exercise_14_2_a hβ γ α₀ α₁ μ τ _).1]
  ring

/-- LS, Exercise 14.2(b): in good times, `q₂(0) = q₁(0)(π₀q₁(0) + (1 − π₀)q₁(1))`. -/
theorem ex142_q2_zero {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 = ex142_q1 β γ α₀ α₁ μ τ 0 *
      (π₀ * ex142_q1 β γ α₀ α₁ μ τ 0 + (1 - π₀) * ex142_q1 β γ α₀ α₁ μ τ 1) := by
  rw [exercise_14_2_b hβ, Fin.sum_univ_two]
  simp [ex142_P]

/-- LS, Exercise 14.2(b): in bad times, `q₂(1) = q₁(1)((1 − π₁)q₁(0) + π₁q₁(1))`. -/
theorem ex142_q2_one {β : ℝ} (hβ : 0 < β) (γ α₀ α₁ μ τ π₀ π₁ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 = ex142_q1 β γ α₀ α₁ μ τ 1 *
      ((1 - π₁) * ex142_q1 β γ α₀ α₁ μ τ 0 + π₁ * ex142_q1 β γ α₀ α₁ μ τ 1) := by
  rw [exercise_14_2_b hβ, Fin.sum_univ_two]
  simp [ex142_P]

/-- LS, Exercise 14.2(d), p. 612: short rates are procyclical: the bond price is lower (the rate
higher) in good times, `q₁(0) < q₁(1)`; the log short rate is `γα₁` higher at the peak. -/
theorem exercise_14_2_d {β γ α₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁) (α₀ μ τ : ℝ) :
    ex142_q1 β γ α₀ α₁ μ τ 0 < ex142_q1 β γ α₀ α₁ μ τ 1 ∧
      Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ 0) - Real.log (1 / ex142_q1 β γ α₀ α₁ μ τ 1) =
        γ * α₁ := by
  refine ⟨?_, ?_⟩
  · unfold ex142_q1
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith
  · rw [(exercise_14_2_a hβ γ α₀ α₁ μ τ 0).2, (exercise_14_2_a hβ γ α₀ α₁ μ τ 1).2]
    ring

/-- LS, Exercise 14.2(e), p. 612: long rates are procyclical for every transition matrix:
`q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0`. -/
theorem exercise_14_2_e {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀ : 0 < π₀) (h₁ : 0 < π₁) (α₀ μ τ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 - ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 =
      (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
        (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) ∧
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 < ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  have ha : 0 < ex142_q1 β γ α₀ α₁ μ τ 0 := mul_pos hβ (Real.exp_pos _)
  have key : ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 - ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 =
      (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
        (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) := by
    rw [ex142_q2_zero hβ, ex142_q2_one hβ]
    ring
  refine ⟨key, ?_⟩
  have : 0 < (ex142_q1 β γ α₀ α₁ μ τ 1 - ex142_q1 β γ α₀ α₁ μ τ 0) *
      (π₁ * ex142_q1 β γ α₀ α₁ μ τ 1 + π₀ * ex142_q1 β γ α₀ α₁ μ τ 0) := by
    apply mul_pos (by linarith)
    have := mul_pos h₁ (ha.trans hd)
    have := mul_pos h₀ ha
    linarith
  linarith

/-- LS, Exercise 14.2(e), p. 612: the per-period cyclical swing of the long rate,
`½ log(q₂(1)/q₂(0))`, never exceeds that of the short rate, `log(q₁(1)/q₁(0))`, and is strictly
smaller when `π₀, π₁ < 1`: `q₂(1)/q₂(0) < (q₁(1)/q₁(0))²`. -/
theorem exercise_14_2_e_amplitude {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀' : π₀ < 1) (h₁' : π₁ < 1) (α₀ μ τ : ℝ) :
    ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 / ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 <
      (ex142_q1 β γ α₀ α₁ μ τ 1 / ex142_q1 β γ α₀ α₁ μ τ 0) ^ 2 := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  set a := ex142_q1 β γ α₀ α₁ μ τ 0
  set b := ex142_q1 β γ α₀ α₁ μ τ 1
  have ha : 0 < a := mul_pos hβ (Real.exp_pos _)
  have hb : 0 < b := ha.trans hd
  rw [ex142_q2_zero hβ, ex142_q2_one hβ]
  have hden : 0 < a * (π₀ * a + (1 - π₀) * b) := by
    apply mul_pos ha; nlinarith
  rw [div_lt_iff₀ hden, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  have h1 : (1 - π₁) * a + π₁ * b < b := by nlinarith
  have h2 : a < π₀ * a + (1 - π₀) * b := by nlinarith
  have h3 : b * ((1 - π₁) * a + π₁ * b) * a ^ 2 < b * b * a ^ 2 := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_left h1 hb
  have h4 : b * b * a ^ 2 < b ^ 2 * (a * (π₀ * a + (1 - π₀) * b)) := by
    have : b ^ 2 * (a * a) < b ^ 2 * (a * (π₀ * a + (1 - π₀) * b)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 ha) (by positivity)
    nlinarith
  linarith

/-- LS, Exercise 14.2(e), p. 612, "permanence": the per-period swing of the long rate exceeds
half the swing of the short rate, `q₂(1)/q₂(0) > q₁(1)/q₁(0)`, iff `π₀ + π₁ > 1` (the regime
`s` is positively autocorrelated). -/
theorem exercise_14_2_e_permanence {β γ α₁ π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α₁)
    (h₀ : 0 < π₀) (h₀' : π₀ < 1) (α₀ μ τ : ℝ) :
    ex142_q1 β γ α₀ α₁ μ τ 1 / ex142_q1 β γ α₀ α₁ μ τ 0 <
        ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 1 / ex142_q2 β γ α₀ α₁ μ τ π₀ π₁ 0 ↔ 1 < π₀ + π₁ := by
  have hd := (exercise_14_2_d hβ hγ hα α₀ μ τ).1
  set a := ex142_q1 β γ α₀ α₁ μ τ 0
  set b := ex142_q1 β γ α₀ α₁ μ τ 1
  have ha : 0 < a := mul_pos hβ (Real.exp_pos _)
  have hb : 0 < b := ha.trans hd
  rw [ex142_q2_zero hβ, ex142_q2_one hβ]
  have hX : 0 < π₀ * a + (1 - π₀) * b := by nlinarith
  rw [div_lt_div_iff₀ ha (mul_pos ha hX)]
  have e : b * (a * (π₀ * a + (1 - π₀) * b)) < b * ((1 - π₁) * a + π₁ * b) * a ↔
      π₀ * a + (1 - π₀) * b < (1 - π₁) * a + π₁ * b := by
    constructor
    · intro h
      have := lt_of_mul_lt_mul_left (by nlinarith : (a * b) * (π₀ * a + (1 - π₀) * b) <
        (a * b) * ((1 - π₁) * a + π₁ * b)) (mul_pos ha hb).le
      exact this
    · intro h
      nlinarith [mul_pos ha hb]
  rw [e]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- LS, Exercise 14.3(b), p. 613: once growth has stopped, dividends are constant and the price
`p = βd/(1 − β)` solves the Euler equation `p = β(d/d)^{−γ}(p + d)`. -/
theorem exercise_14_3_stopped {β : ℝ} (hβ : β ≠ 1) {d : ℝ} (hd : 0 < d) (γ : ℝ) :
    β * d / (1 - β) = β * (d / d) ^ (-γ) * (β * d / (1 - β) + d) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [div_self hd.ne', Real.one_rpow]
  field_simp
  ring

/-- LS, Exercise 14.3(b): the stopped-state price is the present value of the constant
dividend, `∑_{j ≥ 1} β^j d = βd/(1 − β)`. -/
theorem exercise_14_3_stopped_sum {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (d : ℝ) :
    ∑' j : ℕ, β ^ (j + 1) * d = β * d / (1 - β) := by
  have h := tsum_geometric_of_lt_one h0 h1
  simp only [pow_succ]
  rw [show (fun j : ℕ => β ^ j * β * d) = fun j => β ^ j * (β * d) by funext j; ring,
    tsum_mul_right, h]
  field_simp

/-- LS, Exercise 14.3(b): the price–dividend ratio while dividends are still growing,
`k = β(πν^{1−γ} + (1 − π)/(1 − β))/(1 − βπν^{1−γ})`. -/
noncomputable def ex143_k (β γ ν π : ℝ) : ℝ :=
  β * (π * ν ^ (1 - γ) + (1 - π) / (1 - β)) / (1 - β * π * ν ^ (1 - γ))

/-- `ν^{−γ} · ν = ν^{1−γ}`. -/
theorem ex143_rpow {ν : ℝ} (hν : 0 < ν) (γ : ℝ) : ν ^ (-γ) * ν = ν ^ (1 - γ) := by
  rw [show (1 - γ) = -γ + 1 by ring, Real.rpow_add hν, Real.rpow_one]

/-- LS, Exercise 14.3(b), p. 613: while dividends grow, `p_g(d) = kd` solves the Euler equation
`p_g(d) = β[π(νd/d)^{−γ}(p_g(νd) + νd) + (1 − π)(d/d)^{−γ}(βd/(1 − β) + d)]`: with probability
`π` growth continues, otherwise it stops forever. -/
theorem exercise_14_3_b {β γ ν π d : ℝ} (hβ : β ≠ 1) (hν : 0 < ν) (hd : 0 < d)
    (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0) :
    ex143_k β γ ν π * d = β * (π * (ν * d / d) ^ (-γ) * (ex143_k β γ ν π * (ν * d) + ν * d) +
      (1 - π) * (d / d) ^ (-γ) * (β * d / (1 - β) + d)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [mul_div_assoc, div_self hd.ne', mul_one, Real.one_rpow]
  have e : π * ν ^ (-γ) * (ex143_k β γ ν π * (ν * d) + ν * d) =
      π * (ν ^ (-γ) * ν) * (ex143_k β γ ν π + 1) * d := by ring
  rw [e, ex143_rpow hν, ex143_k]
  field_simp
  ring

/-- LS, Exercise 14.3(b): the growing-state price–dividend ratio is unique: if `p_g(d) = κd`
solves the Euler equation then `κ = k`. -/
theorem exercise_14_3_b_unique {β γ ν π d κ : ℝ} (hβ : β ≠ 1) (hν : 0 < ν) (hd : 0 < d)
    (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0)
    (h : κ * d = β * (π * (ν * d / d) ^ (-γ) * (κ * (ν * d) + ν * d) +
      (1 - π) * (d / d) ^ (-γ) * (β * d / (1 - β) + d))) :
    κ = ex143_k β γ ν π := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [mul_div_assoc, div_self hd.ne', mul_one, Real.one_rpow] at h
  have e : π * ν ^ (-γ) * (κ * (ν * d) + ν * d) = π * (ν ^ (-γ) * ν) * (κ + 1) * d := by ring
  rw [e, ex143_rpow hν] at h
  have h' : κ * (1 - β * π * ν ^ (1 - γ)) = β * (π * ν ^ (1 - γ) + (1 - π) / (1 - β)) := by
    have := mul_right_cancel₀ hd.ne' (show κ * d = (β * (π * ν ^ (1 - γ) * (κ + 1) +
      (1 - π) * (β / (1 - β) + 1))) * d by rw [h]; field_simp)
    field_simp at this ⊢
    linear_combination this
  rw [ex143_k, eq_div_iff hk, h']

/-- `k − β/(1 − β) = βπ(ν^{1−γ} − 1)/((1 − β)(1 − βπν^{1−γ}))`. -/
theorem ex143_k_sub {β γ ν π : ℝ} (hβ : β ≠ 1) (hk : 1 - β * π * ν ^ (1 - γ) ≠ 0) :
    ex143_k β γ ν π - β / (1 - β) =
      β * π * (ν ^ (1 - γ) - 1) / ((1 - β) * (1 - β * π * ν ^ (1 - γ))) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [ex143_k]
  field_simp
  ring

/-- LS, Exercise 14.3(b), p. 613: the price is not Markov in the dividend alone: at the same
dividend `d` the growing and stopped prices differ, `kd ≠ βd/(1 − β)`, unless `γ = 1`. -/
theorem exercise_14_3_b_not_markov {β γ ν π d : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν)
    (hπ : 0 < π) (hk : β * π * ν ^ (1 - γ) < 1) (hd : 0 < d) :
    ex143_k β γ ν π * d = β * d / (1 - β) ↔ γ = 1 := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    have h0 : ex143_k β γ ν π - β / (1 - β) = 0 := by
      have := mul_right_cancel₀ hd.ne' (show ex143_k β γ ν π * d = β / (1 - β) * d by
        rw [h]; ring)
      linarith
    rw [hs, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have h2 : ν ^ (1 - γ) = 1 := by
        rcases mul_eq_zero.1 h0 with h3 | h3
        · exact absurd h3 (mul_pos hβ0 hπ).ne'
        · linarith
      rcases lt_trichotomy γ 1 with h4 | h4 | h4
      · have := Real.one_lt_rpow hν (by linarith : (0 : ℝ) < 1 - γ)
        linarith
      · exact h4
      · have := Real.rpow_lt_one_of_one_lt_of_neg hν (by linarith : 1 - γ < 0)
        linarith
    · exact absurd h0 hpos.ne'
  · intro h
    subst h
    have : ex143_k β 1 ν π - β / (1 - β) = 0 := by
      rw [hs]; simp
    have e : ex143_k β 1 ν π = β / (1 - β) := by linarith
    rw [e]; ring

/-- LS, Exercise 14.3(c), p. 613: at the first time `T` with `d_{T−1} = d_T = ν^{T−1}`, the price
falls, `p_{T−1} = kν^{T−1} > p_T = βν^{T−1}/(1 − β)`, iff `γ < 1`: with `γ < 1` the end of growth
is a crash. -/
theorem exercise_14_3_c {β γ ν π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν) (hπ : 0 < π)
    (hk : β * π * ν ^ (1 - γ) < 1) (T : ℕ) :
    β * ν ^ (T - 1 : ℕ) / (1 - β) < ex143_k β γ ν π * ν ^ (T - 1 : ℕ) ↔ γ < 1 := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  have hνT : 0 < ν ^ (T - 1 : ℕ) := pow_pos (by linarith) _
  rw [mul_div_right_comm, mul_lt_mul_iff_left₀ hνT]
  rw [← sub_pos, hs, div_pos_iff_of_pos_right hpos, mul_pos_iff_of_pos_left (mul_pos hβ0 hπ),
    sub_pos]
  constructor
  · intro h
    by_contra hγ
    have : ν ^ (1 - γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hν.le (by linarith)
    linarith
  · intro h
    exact Real.one_lt_rpow hν (by linarith)

/-- LS, Exercise 14.3(c): with `γ > 1` the price rises when growth stops,
`p_{T−1} < p_T`: lower expected growth lowers the interest rate by more than it lowers expected
dividends. -/
theorem exercise_14_3_c_rise {β γ ν π : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hν : 1 < ν) (hπ : 0 < π)
    (hk : β * π * ν ^ (1 - γ) < 1) (hγ : 1 < γ) (T : ℕ) :
    ex143_k β γ ν π * ν ^ (T - 1 : ℕ) < β * ν ^ (T - 1 : ℕ) / (1 - β) := by
  have hk' : 1 - β * π * ν ^ (1 - γ) ≠ 0 := by linarith
  have hs := ex143_k_sub hβ1.ne hk'
  have hpos : 0 < (1 - β) * (1 - β * π * ν ^ (1 - γ)) := mul_pos (by linarith) (by linarith)
  have hνT : 0 < ν ^ (T - 1 : ℕ) := pow_pos (by linarith) _
  rw [mul_div_right_comm, mul_lt_mul_iff_left₀ hνT, ← sub_neg, hs,
    div_neg_iff]
  right
  refine ⟨?_, hpos⟩
  have : ν ^ (1 - γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hν (by linarith)
  have := mul_pos hβ0 hπ
  nlinarith

end LS.AssetPricingEmpirics
