/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal

/-!
# Market price of risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.4, pp. 555–556.

The time-`t` conditional distribution is a probability measure `P`; `m` is the stochastic
discount factor and `p` a square-integrable payoff; `σ(·) = (Var ·)^{1/2}`.

* (14.4.1) and the covariance form `q = E m E p + cov(m, p)` (`eq_14_4_1`).
* (14.4.2): `q/E m ≥ E p − (σ(m)/E m) σ(p)` by the Cauchy–Schwarz branch of fn. 6
  (`eq_14_4_2`).
* (14.4.3): for a return (`q = 1`), `E R ≤ R_f + (σ(m)/E m) σ(R)` with `R_f = 1/E m`
  (`eq_14_4_3`); equivalently the Sharpe ratio is at most the market price of risk (fn. 7,
  `mpr_sharpe_le`).
* fn. 7: the bound is attained by returns perfectly negatively correlated with `m`
  (`R = a − bm`, `b > 0`): `mpr_bound_attained`.

The same bound in Miao's finite-state setting is `Miao.CompleteMarkets.bp_hansen_jagannathan`;
here it is proved for an arbitrary probability space.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- LS, (14.4.1), p. 555: by the definition of a covariance, the Euler equation
`q = E(mp)` reads `q = E m E p + cov(m, p)`. -/
theorem eq_14_4_1 {m p : Ω → ℝ} (hm : MemLp m 2 P) (hp : MemLp p 2 P) :
    ∫ ω, m ω * p ω ∂P = (∫ ω, m ω ∂P) * (∫ ω, p ω ∂P) + cov[m, p; P] := by
  rw [covariance_eq_sub hm hp]
  simp only [Pi.mul_apply]
  ring

/-- LS, (14.4.2), p. 556: if `q = E(mp)` and `E m > 0` then
`q/E m ≥ E p − (σ(m)/E m) σ(p)`. -/
theorem eq_14_4_2 {m p : Ω → ℝ} (hm : MemLp m 2 P) (hp : MemLp p 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) :
    (∫ ω, p ω ∂P) - Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[p; P] ≤
      (∫ ω, m ω * p ω ∂P) / ∫ ω, m ω ∂P := by
  rw [eq_14_4_1 hm hp, div_mul_eq_mul_div, le_div_iff₀ hEm]
  have hc := lognormal_cov_ge_neg_sd hm hp
  have e : ((∫ ω, p ω ∂P) - Real.sqrt Var[m; P] * Real.sqrt Var[p; P] / ∫ ω, m ω ∂P) *
      ∫ ω, m ω ∂P =
      (∫ ω, p ω ∂P) * ∫ ω, m ω ∂P - Real.sqrt Var[m; P] * Real.sqrt Var[p; P] := by
    field_simp
  rw [e]
  linarith

/-- LS, (14.4.3), p. 556: for a return `R` (`E(mR) = 1`) and `E m > 0`,
`E R ≤ R_f + (σ(m)/E m) σ(R)` where `R_f = 1/E m` is the risk-free rate. -/
theorem eq_14_4_3 {m R : Ω → ℝ} (hm : MemLp m 2 P) (hR : MemLp R 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) (hE : ∫ ω, m ω * R ω ∂P = 1) :
    ∫ ω, R ω ∂P ≤ 1 / (∫ ω, m ω ∂P) + Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[R; P] :=
  by
  have h := eq_14_4_2 hm hR hEm
  rw [hE] at h
  linarith

/-- LS, fn. 7, p. 556: the Sharpe ratio `(E R − R_f)/σ(R)` is at most the market price of
risk `σ(m)/E m`. -/
theorem mpr_sharpe_le {m R : Ω → ℝ} (hm : MemLp m 2 P) (hR : MemLp R 2 P)
    (hEm : 0 < ∫ ω, m ω ∂P) (hE : ∫ ω, m ω * R ω ∂P = 1) (hσ : 0 < Real.sqrt Var[R; P]) :
    ((∫ ω, R ω ∂P) - 1 / ∫ ω, m ω ∂P) / Real.sqrt Var[R; P] ≤
      Real.sqrt Var[m; P] / ∫ ω, m ω ∂P := by
  rw [div_le_iff₀ hσ]
  have := eq_14_4_3 hm hR hEm hE
  linarith

/-- LS, fn. 7, p. 556: a return perfectly negatively correlated with the discount factor,
`R = a − bm` with `b > 0`, attains (14.4.3) with equality: it is on the efficient
mean–standard deviation frontier. -/
theorem mpr_bound_attained {m : Ω → ℝ} (hm : MemLp m 2 P) (hEm : 0 < ∫ ω, m ω ∂P) {a b : ℝ}
    (hb : 0 < b) (hE : ∫ ω, m ω * (a - b * m ω) ∂P = 1) :
    ∫ ω, (a - b * m ω) ∂P = 1 / (∫ ω, m ω ∂P) +
      Real.sqrt Var[m; P] / (∫ ω, m ω ∂P) * Real.sqrt Var[fun ω => a - b * m ω; P] := by
  have hR : MemLp (fun ω => a - b * m ω) 2 P := (memLp_const a).sub (hm.const_mul b)
  have h1 := eq_14_4_1 hm hR
  rw [hE] at h1
  have hcov : cov[m, fun ω => a - b * m ω; P] = -(b * Var[m; P]) := by
    rw [covariance_const_sub_right ((hm.const_mul b).integrable one_le_two),
      covariance_const_mul_right, covariance_self hm.aemeasurable]
  have hvar : Var[fun ω => a - b * m ω; P] = b ^ 2 * Var[m; P] := by
    rw [variance_const_sub (hm.const_mul b).aestronglyMeasurable, variance_const_mul]
  rw [hvar, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  rw [hcov] at h1
  have hs : Real.sqrt Var[m; P] * Real.sqrt Var[m; P] = Var[m; P] :=
    Real.mul_self_sqrt (variance_nonneg m P)
  field_simp
  nlinarith [hs]

end LS.AssetPricingEmpirics
