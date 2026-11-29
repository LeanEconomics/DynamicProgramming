/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import RecursiveUtility.PALogNormal

/-!
# The equity premium puzzle

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.3, pp. 552–555.

The Hansen–Singleton lognormal setting: under the time-`t` conditional probability `P`, the
shocks `X 0 = ε_i` (return on asset `i`) and `X 1 = ε_c` (consumption growth) are jointly
Gaussian with mean zero and covariance matrix `V` (Miao's `pa_JointGaussian`, with the concrete
instance `Miao.RecursiveUtility.pa_jointGaussian_rank_one`); `σ_i² = V 0 0`, `σ_c² = V 1 1`,
`cov(ε_i, ε_c) = V 0 1 = V 1 0`. Consumption growth is `C'/C = c̄ exp(ε_c − σ_c²/2)` (14.3.2)
and the return `1 + r = (1 + r̄) exp(ε_i − σ_i²/2)` (14.3.3).

* p. 553: the means of `C'/C` and `1 + r` are `c̄` and `1 + r̄` (`equity_mean_growth`).
* (14.3.4): `βE[(1 + r)(C'/C)^{−γ}] = β(1 + r̄)c̄^{−γ}exp((1+γ)γσ_c²/2 − γ cov(ε_i, ε_c))`
  (`eq_14_3_4`).
* (14.3.5): the Euler equation in logs (`eq_14_3_5`); its readings on p. 554: risk neutrality
  gives `1 + r̄ = β⁻¹` (`equity_risk_neutral`), and with `cov(ε_b, ε_c) = 0`, `σ_c² > 0` the
  safe rate is eventually decreasing in `γ` (fn. 3: `equity_fn3_eventually_decreasing`).
* (14.3.6)–(14.3.7): the premium `log(1 + r̄_s) − log(1 + r̄_b) = γ[cov(ε_s, ε_c) −
  cov(ε_b, ε_c)]` (`eq_14_3_6`, `eq_14_3_7`), and with Table 14.3.1's `cov = 0.00219` a premium
  of `0.06` needs `γ ∈ (27, 28)` (`equity_gamma_27`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Miao.RecursiveUtility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The quadratic form of `V` on `(a₀, a₁)`. -/
theorem equity_quad_two {V : Fin 2 → Fin 2 → ℝ} (hV : V 1 0 = V 0 1) (a : Fin 2 → ℝ) :
    pa_quad V a = a 0 ^ 2 * V 0 0 + 2 * a 0 * a 1 * V 0 1 + a 1 ^ 2 * V 1 1 := by
  simp only [pa_quad, Fin.sum_univ_two, hV]
  ring

/-- LS, p. 553: `E exp(c + a₀ε_i + a₁ε_c) = exp(c + ½(a₀²σ_i² + 2a₀a₁cov + a₁²σ_c²))`. -/
theorem equity_integral_exp {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (c a0 a1 : ℝ) :
    ∫ ω, Real.exp (c + a0 * X 0 ω + a1 * X 1 ω) ∂P =
      Real.exp (c + (a0 ^ 2 * V 0 0 + 2 * a0 * a1 * V 0 1 + a1 ^ 2 * V 1 1) / 2) := by
  have h := pa_integral_exp_lin hG hpsd c ![a0, a1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [equity_quad_two hV] at h
  simp only [pa_lin, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  congr 1
  funext ω
  ring_nf

/-- LS, p. 553: under (14.3.2)–(14.3.3) the means of consumption growth and of the return are
`c̄` and `1 + r̄`: `E exp(ε − σ²/2) = 1` for each of the two shocks. -/
theorem equity_mean_growth {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (cbar R : ℝ) :
    ∫ ω, cbar * Real.exp (X 1 ω - V 1 1 / 2) ∂P = cbar ∧
      ∫ ω, R * Real.exp (X 0 ω - V 0 0 / 2) ∂P = R := by
  have h1 := equity_integral_exp hG hpsd hV (-(V 1 1) / 2) 0 1
  have h0 := equity_integral_exp hG hpsd hV (-(V 0 0) / 2) 1 0
  constructor
  · rw [integral_const_mul]
    have e : (fun ω => Real.exp (X 1 ω - V 1 1 / 2)) =
        fun ω => Real.exp (-(V 1 1) / 2 + 0 * X 0 ω + 1 * X 1 ω) := by
      funext ω; congr 1; ring
    rw [e, h1]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero,
      one_pow, one_mul, zero_add]
    rw [show -V 1 1 / 2 + V 1 1 / 2 = (0 : ℝ) by ring, Real.exp_zero, mul_one]
  · rw [integral_const_mul]
    have e : (fun ω => Real.exp (X 0 ω - V 0 0 / 2)) =
        fun ω => Real.exp (-(V 0 0) / 2 + 1 * X 0 ω + 0 * X 1 ω) := by
      funext ω; congr 1; ring
    rw [e, h0]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, mul_zero,
      one_pow, one_mul, add_zero]
    rw [show -V 0 0 / 2 + V 0 0 / 2 = (0 : ℝ) by ring, Real.exp_zero, mul_one]

/-- LS, (14.3.4), p. 553: with `C'/C = c̄ exp(ε_c − σ_c²/2)` and
`1 + r = (1 + r̄) exp(ε_i − σ_i²/2)`,
`βE[(1 + r)(C'/C)^{−γ}] = β(1 + r̄)c̄^{−γ} exp((1 + γ)γσ_c²/2 − γ cov(ε_i, ε_c))`. -/
theorem eq_14_3_4 {X : Fin 2 → Ω → ℝ} {V : Fin 2 → Fin 2 → ℝ}
    (hG : pa_JointGaussian P X 0 V) (hpsd : ∀ a, 0 ≤ pa_quad V a) (hV : V 1 0 = V 0 1)
    (β Rbar cbar γ : ℝ) (hc : 0 < cbar) :
    β * ∫ ω, Rbar * Real.exp (X 0 ω - V 0 0 / 2) *
        (cbar * Real.exp (X 1 ω - V 1 1 / 2)) ^ (-γ) ∂P =
      β * Rbar * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * V 1 1 / 2 - γ * V 0 1) := by
  have h := equity_integral_exp hG hpsd hV (-(V 0 0) / 2 + γ * V 1 1 / 2) 1 (-γ)
  have e : ∀ ω, Rbar * Real.exp (X 0 ω - V 0 0 / 2) *
      (cbar * Real.exp (X 1 ω - V 1 1 / 2)) ^ (-γ) =
      Rbar * cbar ^ (-γ) *
        Real.exp (-(V 0 0) / 2 + γ * V 1 1 / 2 + 1 * X 0 ω + -γ * X 1 ω) := by
    intro ω
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (X 0 ω - V 0 0 / 2) * Real.exp ((X 1 ω - V 1 1 / 2) * -γ) =
        Real.exp (-(V 0 0) / 2 + γ * V 1 1 / 2 + 1 * X 0 ω + -γ * X 1 ω) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]
    ring
  simp only [e]
  rw [integral_const_mul, h]
  have : -(V 0 0) / 2 + γ * V 1 1 / 2 +
      (1 ^ 2 * V 0 0 + 2 * 1 * -γ * V 0 1 + (-γ) ^ 2 * V 1 1) / 2 =
      (1 + γ) * γ * V 1 1 / 2 - γ * V 0 1 := by ring
  rw [this]
  ring

/-- LS, (14.3.5), p. 554: if the Euler equation `1 = β(1 + r̄)c̄^{−γ}exp((1+γ)γσ_c²/2 −
γ cov)` holds (with `β, 1 + r̄, c̄ > 0`), then
`log(1 + r̄) = −log β + γ log c̄ − (1 + γ)γσ_c²/2 + γ cov`. -/
theorem eq_14_3_5 {β R cbar γ σc2 cv : ℝ} (hβ : 0 < β) (hR : 0 < R) (hc : 0 < cbar)
    (h : 1 = β * R * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cv)) :
    Real.log R = -Real.log β + γ * Real.log cbar - (1 + γ) * γ * σc2 / 2 + γ * cv := by
  have hl := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hc _).ne',
    Real.log_mul hβ.ne' hR.ne', Real.log_rpow hc, Real.log_exp] at hl
  linarith

/-- LS, p. 554: with risk-neutral agents (`γ = 0`) the interest rate is `β⁻¹`, whatever the
uncertainty. -/
theorem equity_risk_neutral {β R cbar σc2 cv : ℝ} (hβ : 0 < β) (hR : 0 < R) (hc : 0 < cbar)
    (h : 1 = β * R * cbar ^ (-(0 : ℝ)) * Real.exp ((1 + 0) * 0 * σc2 / 2 - 0 * cv)) :
    R = β⁻¹ := by
  have := eq_14_3_5 hβ hR hc h
  simp only [zero_mul, add_zero, mul_zero] at this
  rw [← Real.exp_log hR, this, zero_div, sub_zero, Real.exp_neg, Real.exp_log hβ]

/-- LS, fn. 3, p. 554: with `cov(ε_b, ε_c) = 0` and `σ_c² > 0`, the safe rate
`log(1 + r̄_b) = −log β + γ log c̄ − (1 + γ)γσ_c²/2` is strictly decreasing in `γ` for
`γ ≥ log c̄/σ_c²` ("eventually a decreasing function of `γ`"). -/
theorem equity_fn3_eventually_decreasing {β cbar σc2 : ℝ} (hσ : 0 < σc2) :
    StrictAntiOn (fun γ => -Real.log β + γ * Real.log cbar - (1 + γ) * γ * σc2 / 2)
      (Set.Ici (Real.log cbar / σc2)) := by
  intro γ1 h1 γ2 h2 hlt
  simp only [Set.mem_Ici] at h1 h2
  rw [div_le_iff₀ hσ] at h1 h2
  have hd : 0 < γ2 - γ1 := sub_pos.2 hlt
  nlinarith [mul_pos hd hσ]

/-- LS, (14.3.6), p. 554: the premium of stocks over bonds,
`log(1 + r̄_s) − log(1 + r̄_b) = γ[cov(ε_s, ε_c) − cov(ε_b, ε_c)]`, from (14.3.5) for both. -/
theorem eq_14_3_6 {β Rs Rb cbar γ σc2 cs cb : ℝ} (hβ : 0 < β) (hs : 0 < Rs) (hb : 0 < Rb)
    (hc : 0 < cbar)
    (h_s : 1 = β * Rs * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cs))
    (h_b : 1 = β * Rb * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cb)) :
    Real.log Rs - Real.log Rb = γ * (cs - cb) := by
  rw [eq_14_3_5 hβ hs hc h_s, eq_14_3_5 hβ hb hc h_b]
  ring

/-- LS, (14.3.7), p. 554: with `cov(ε_b, ε_c) = 0`, the premium is `γ cov(ε_s, ε_c)`. -/
theorem eq_14_3_7 {β Rs Rb cbar γ σc2 cs : ℝ} (hβ : 0 < β) (hs : 0 < Rs) (hb : 0 < Rb)
    (hc : 0 < cbar)
    (h_s : 1 = β * Rs * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * cs))
    (h_b : 1 = β * Rb * cbar ^ (-γ) * Real.exp ((1 + γ) * γ * σc2 / 2 - γ * 0)) :
    Real.log Rs - Real.log Rb = γ * cs := by
  rw [eq_14_3_6 hβ hs hb hc h_s h_b, sub_zero]

/-- LS, p. 554: with Table 14.3.1's covariance `0.00219`, an equity premium of `0.06` in
(14.3.7) requires `γ = 0.06/0.00219 ∈ (27, 28)` ("a `γ` of 27"). -/
theorem equity_gamma_27 {γ : ℝ} (h : γ * 0.00219 = 0.06) : 27 < γ ∧ γ < 28 := by
  constructor <;> nlinarith

end LS.AssetPricingEmpirics
