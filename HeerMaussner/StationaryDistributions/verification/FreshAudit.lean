import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import IncompleteMarkets.AYComputation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import HMDifferenceEquations.MarkovChains
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import StationaryDistributions.CDF
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import HMNonlinearEquations.Secant
import Mathlib.Data.Matrix.Mul
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Easy aggregation (García-Peñalosa–Turnovsky economy)

Heer and Maußner (HM), §8.1 and §8.2.1, pp. 413–425. Households `i` with measures `µⁱ`
(`Σµⁱ = 1`) have utility (8.2) `u(c, l) = (c(1 − l)^γ)^{1−η}/(1 − η)`, face the budget (8.3)
and the flat income tax `τ` with lump-sum rebate `tr`. Proved here:

* the first-order conditions (8.4a)–(8.4b) are the partial derivatives of `u`
  (`eq_8_4a`, `eq_8_4b`); together they give the labour condition (8.5) (`eq_8_5`), and with
  (8.4c) the Euler equation (`eq_8_4c_euler`);
* the common growth laws: consumption growth (8.6) (`eq_8_6`, `eq_8_6_common`) and leisure
  growth (8.7) (`eq_8_7`) do not depend on the household; labour supply then grows at a common
  rate only if leisure is constant or equal across households (`labour_growth_not_common`);
* factor prices and Euler's theorem (`gp_factor_shares`), the transfers (8.13) (`eq_8_13`),
  the aggregation of the budgets (8.11)–(8.12) with heterogeneous productivities `aⁱ`,
  `Σµⁱaⁱ = 1`, `L = Σµⁱaⁱlⁱ` (`eq_8_12`), the aggregate law (8.14) (`eq_8_14`), the aggregate
  leisure law and (8.15) (`eq_8_15_leisure`, `eq_8_15`): the aggregate dynamics do not depend on
  the distribution;
* the steady state: `β = 1/(1 + (1 − τ)r)` (`gp_steady_beta`),
  `K = L(α/(r + δ))^{1/(1−α)}` (`gp_steady_capital`), `γ = (1 − τ)w(1 − L)/C`
  (`gp_steady_gamma`), individual labour (8.17) (`eq_8_17`), decreasing in wealth
  (`eq_8_17_antitone`), and the backward recursions of p. 423 (`gp_backward_leisure`,
  `gp_backward_capital`);
* the discrete Gini (8.16) (`weightedGini`), which with equal weights is Miao's Lorenz-curve
  Gini (`eq_8_16_equal_weights`), and the reported three-type distribution (`gp_three_types`);
* footnote 1 (Jensen): with strictly convex saving, mean saving exceeds saving at mean income
  (`fn1_jensen`).

**Corrections.** p. 418 prints `C = Y − δK = 0.4134`; the printed inputs give `0.43136`, and
only this value gives the printed `γ = 1.618` (`gp_steady_C_value`, `gp_steady_gamma_value`).
The printed `K = (α/(r + δ))^{1/(1−α)} = 1.913` omits the factor `L`: without it the value lies
in `(6.37, 6.38)` (`gp_steady_K_value`). p. 421 calibrates `µ¹ = 0.4`, `k¹/K = 0.0135`, which
gives the two poorest quintiles `0.54%` of wealth, not the stated `1.35%`
(`gp_bottom_share_value`).
-/

namespace HM.StationaryDistributions

open Finset

/-! ### Utility and first-order conditions -/

/-- HM, (8.2), p. 415: the period utility `u(c, l) = (c(1 − l)^γ)^{1−η}/(1 − η)`. -/
noncomputable def gpUtil (γ η c l : ℝ) : ℝ := (c * (1 - l) ^ γ) ^ (1 - η) / (1 - η)

/-- For `c > 0`, `l < 1`: `u(c, l) = c^{1−η}(1 − l)^{γ(1−η)}/(1 − η)`. -/
theorem gpUtil_eq {γ η c l : ℝ} (hc : 0 < c) (hl : l < 1) :
    gpUtil γ η c l = c ^ (1 - η) * (1 - l) ^ (γ * (1 - η)) / (1 - η) := by
  rw [gpUtil, Real.mul_rpow hc.le (Real.rpow_nonneg (by linarith) _),
    ← Real.rpow_mul (by linarith)]

/-- HM, (8.4a), p. 416: the marginal utility of consumption is
`u_c = c^{−η}(1 − l)^{γ(1−η)}` (the multiplier `λ` of (8.4a)). -/
theorem eq_8_4a {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun c' => gpUtil γ η c' l) (c ^ (-η) * (1 - l) ^ (γ * (1 - η))) c := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).mul_const
    ((1 - l) ^ (γ * (1 - η)))).div_const (1 - η)
  have heq : (fun c' => gpUtil γ η c' l) =ᶠ[nhds c]
      fun c' => c' ^ (1 - η) * (1 - l) ^ (γ * (1 - η)) / (1 - η) := by
    filter_upwards [lt_mem_nhds hc] with c' hc' using gpUtil_eq hc' hl
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [show 1 - η - 1 = -η by ring]
  field_simp

/-- HM, (8.4b), p. 416: the marginal disutility of labour is
`−u_l = γc^{1−η}(1 − l)^{γ(1−η)−1}`. -/
theorem eq_8_4b {γ η c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) (hl : l < 1) :
    HasDerivAt (fun l' => gpUtil γ η c l')
      (-(γ * c ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1))) l := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hl' : (1 - l) ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id l).const_sub 1).rpow_const (p := γ * (1 - η))
    (Or.inl hl')).const_mul (c ^ (1 - η))).div_const (1 - η)
  have heq : (fun l' => gpUtil γ η c l') =ᶠ[nhds l]
      fun l' => c ^ (1 - η) * (1 - l') ^ (γ * (1 - η)) / (1 - η) := by
    filter_upwards [gt_mem_nhds hl] with l' hl'' using gpUtil_eq hc hl''
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [id]
  field_simp

/-- HM, (8.5), p. 416: (8.4a) and (8.4b) give the labour condition `γc/(1 − l) = (1 − τ)w`. -/
theorem eq_8_5 {γ η c l lam τ w : ℝ} (hc : 0 < c) (hl : l < 1)
    (h4a : lam = c ^ (-η) * (1 - l) ^ (γ * (1 - η)))
    (h4b : lam * ((1 - τ) * w) = γ * c ^ (1 - η) * (1 - l) ^ (γ * (1 - η) - 1)) :
    γ * c / (1 - l) = (1 - τ) * w := by
  have hL : 0 < 1 - l := by linarith
  have hlam : 0 < lam := by rw [h4a]; positivity
  have e1 : c ^ (1 - η) = c * c ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_one]
  have e2 : (1 - l) ^ (γ * (1 - η) - 1) = (1 - l) ^ (γ * (1 - η)) / (1 - l) := by
    rw [Real.rpow_sub hL, Real.rpow_one]
  rw [e1, e2] at h4b
  have : lam * ((1 - τ) * w) = lam * (γ * c / (1 - l)) := by
    rw [h4b, h4a]; ring
  exact (mul_left_cancel₀ hlam.ne' this).symm

/-- HM, p. 416: substituting (8.4a) into (8.4c), `λₜ = βλₜ₊₁R'` with `R' = 1 + (1 − τ)rₜ₊₁`,
gives `(c'/c)^η ((1 − l')/(1 − l))^{−γ(1−η)} = βR'`. -/
theorem eq_8_4c_euler {γ η β R c c' l l' : ℝ} (hc : 0 < c) (hc' : 0 < c') (hl : l < 1)
    (hl' : l' < 1)
    (h4c : c ^ (-η) * (1 - l) ^ (γ * (1 - η)) =
      β * (c' ^ (-η) * (1 - l') ^ (γ * (1 - η))) * R) :
    (c' / c) ^ η * ((1 - l') / (1 - l)) ^ (-(γ * (1 - η))) = β * R := by
  have hL : 0 < 1 - l := by linarith
  have hL' : 0 < 1 - l' := by linarith
  rw [Real.div_rpow hc'.le hc.le, Real.div_rpow hL'.le hL.le, Real.rpow_neg hL'.le,
    Real.rpow_neg hL.le]
  rw [Real.rpow_neg hc.le, Real.rpow_neg hc'.le] at h4c
  have a1 : 0 < c ^ η := Real.rpow_pos_of_pos hc _
  have a2 : 0 < c' ^ η := Real.rpow_pos_of_pos hc' _
  have a3 : 0 < (1 - l) ^ (γ * (1 - η)) := Real.rpow_pos_of_pos hL _
  have a4 : 0 < (1 - l') ^ (γ * (1 - η)) := Real.rpow_pos_of_pos hL' _
  field_simp at h4c ⊢
  linarith [h4c]

/-- HM, (8.6), p. 416: with the labour condition (8.5) in both periods, `1 − l = γc/((1 − τ)w)`,
the consumption growth factor `x = c'/c` solves `x^{η−γ+γη} = βR'(w'/w)^{−γ(1−η)}`. -/
theorem eq_8_6 {γ η β R τ c c' l l' w w' : ℝ} (hγ : 0 < γ) (hτ : τ < 1) (hc : 0 < c)
    (hc' : 0 < c') (hw : 0 < w) (hw' : 0 < w')
    (h5 : 1 - l = γ * c / ((1 - τ) * w)) (h5' : 1 - l' = γ * c' / ((1 - τ) * w'))
    (heul : (c' / c) ^ η * ((1 - l') / (1 - l)) ^ (-(γ * (1 - η))) = β * R) :
    (c' / c) ^ (η - γ + γ * η) = β * R * (w' / w) ^ (-(γ * (1 - η))) := by
  have hτ' : 0 < 1 - τ := by linarith
  have hratio : (1 - l') / (1 - l) = (c' / c) / (w' / w) := by
    rw [h5, h5']; field_simp
  have hx : 0 < c' / c := div_pos hc' hc
  have hy : 0 < w' / w := div_pos hw' hw
  rw [hratio, Real.div_rpow hx.le hy.le] at heul
  rw [← heul, show η - γ + γ * η = η + -(γ * (1 - η)) by ring, Real.rpow_add hx]
  have : 0 < (w' / w) ^ (-(γ * (1 - η))) := Real.rpow_pos_of_pos hy _
  field_simp

/-- HM, p. 416: the growth factor of consumption is the same for all households: two positive
solutions of (8.6) with the same prices coincide when `η − γ + γη ≠ 0`. -/
theorem eq_8_6_common {γ η x₁ x₂ : ℝ} (hD : η - γ + γ * η ≠ 0) (h₁ : 0 < x₁) (h₂ : 0 < x₂)
    (h : x₁ ^ (η - γ + γ * η) = x₂ ^ (η - γ + γ * η)) : x₁ = x₂ := by
  rw [← Real.rpow_rpow_inv h₁.le hD, h, Real.rpow_rpow_inv h₂.le hD]

/-- HM, (8.7), p. 416: with (8.5) in both periods the leisure growth factor is
`(1 − l')/(1 − l) = (1 + g^c)/(1 + g^w)`, the same for all households; with heterogeneous
productivity `aⁱ` (p. 425) the factor `aⁱ` cancels. -/
theorem eq_8_7 {γ τ a c c' l l' w w' : ℝ} (hγ : 0 < γ) (hτ : τ < 1) (ha : 0 < a) (hc : 0 < c)
    (hw : 0 < w) (hw' : 0 < w')
    (h5 : γ * c / (1 - l) = (1 - τ) * a * w) (h5' : γ * c' / (1 - l') = (1 - τ) * a * w')
    (hl : l < 1) (hl' : l' < 1) :
    (1 - l') / (1 - l) = (c' / c) / (w' / w) := by
  have hL : (1 - l) ≠ 0 := by linarith
  have hL' : (1 - l') ≠ 0 := by linarith
  have hτ' : (1 - τ) ≠ 0 := by linarith
  have e : 1 - l = γ * c / ((1 - τ) * a * w) := by
    field_simp at h5 ⊢; linarith
  have e' : 1 - l' = γ * c' / ((1 - τ) * a * w') := by
    field_simp at h5' ⊢; linarith
  rw [e, e']
  field_simp

/-- HM, p. 416: "the equal growth rate of individual leisure implies that individual labor supply
does not grow at the same rate (except for the cases that leisure is constant or equal for all
individuals)": if `1 − lᵢ' = G(1 − lᵢ)` and `lᵢ' = s lᵢ` for two households, then `G = 1` or
`l₁ = l₂`. -/
theorem labour_growth_not_common {G s l₁ l₂ l₁' l₂' : ℝ} (h₁ : 1 - l₁' = G * (1 - l₁))
    (h₂ : 1 - l₂' = G * (1 - l₂)) (h₁' : l₁' = s * l₁) (h₂' : l₂' = s * l₂) :
    G = 1 ∨ l₁ = l₂ := by
  by_cases hs : s = G
  · left; subst hs; nlinarith
  · right
    have : (l₁ - l₂) * (s - G) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (sub_eq_zero.1 h) hs

/-! ### Production and aggregation -/

/-- HM, (8.8)–(8.9), p. 417: with `r + δ = α(L/K)^{1−α}` and `w = (1 − α)(K/L)^α`, factor
payments exhaust output: `wL + (r + δ)K = K^αL^{1−α}` (Euler's theorem). -/
theorem gp_factor_shares {α K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    (1 - α) * (K / L) ^ α * L + α * (L / K) ^ (1 - α) * K = K ^ α * L ^ (1 - α) := by
  rw [Real.div_rpow hK.le hL.le, Real.div_rpow hL.le hK.le, Real.rpow_sub hL, Real.rpow_sub hK,
    Real.rpow_one, Real.rpow_one]
  have h1 : 0 < L ^ α := Real.rpow_pos_of_pos hL _
  have h2 : 0 < K ^ α := Real.rpow_pos_of_pos hK _
  field_simp
  ring

/-- HM, (8.13), p. 417: transfers `tr = τ(wL + rK) = τ(K^αL^{1−α} − δK)`. -/
theorem eq_8_13 {α δ τ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    τ * ((1 - α) * (K / L) ^ α * L + (α * (L / K) ^ (1 - α) - δ) * K) =
      τ * (K ^ α * L ^ (1 - α) - δ * K) := by
  rw [← gp_factor_shares (α := α) hK hL]; ring

/-- HM, (8.11)–(8.12), pp. 417 and 425: summing the individual budgets
`k'ᵢ = (1 − τ)aᵢwlᵢ + (1 + (1 − τ)r)kᵢ − (1/γ)(1 − τ)aᵢw(1 − lᵢ) + tr` (the budget (8.3) with
consumption from (8.5)) with weights `µᵢ`, `Σµᵢ = 1`, `Σµᵢaᵢ = 1`, gives the aggregate law
(8.12) with `K = Σµᵢkᵢ` and efficient labour `L = Σµᵢaᵢlᵢ`: it involves only aggregates. -/
theorem eq_8_12 {ι : Type*} [Fintype ι] (μ a k k' l : ι → ℝ) {γ τ r w tr : ℝ}
    (hμ : ∑ i, μ i = 1) (hμa : ∑ i, μ i * a i = 1)
    (hb : ∀ i, k' i = (1 - τ) * a i * w * l i + (1 + (1 - τ) * r) * k i -
      1 / γ * (1 - τ) * a i * w * (1 - l i) + tr) :
    ∑ i, μ i * k' i = (1 - τ) * w * (∑ i, μ i * a i * l i) +
      (1 + (1 - τ) * r) * (∑ i, μ i * k i) -
      1 / γ * (1 - τ) * w * (1 - ∑ i, μ i * a i * l i) + tr := by
  have e : ∀ i, μ i * k' i = (1 - τ) * w * (μ i * a i * l i) + (1 + (1 - τ) * r) * (μ i * k i)
      - 1 / γ * (1 - τ) * w * (μ i * a i) + 1 / γ * (1 - τ) * w * (μ i * a i * l i)
      + tr * μ i := fun i => by rw [hb]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ, hμa]
  ring

/-- HM, (8.14), p. 417: substituting the factor prices (8.9) and transfers (8.13) into (8.12),
`K' = K^αL^{1−α} + (1 − δ)K − (1/γ)(1 − τ)(1 − α)K^αL^{−α}(1 − L)`. -/
theorem eq_8_14 {α δ γ τ K L K' : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h12 : K' = (1 - τ) * ((1 - α) * (K / L) ^ α) * L +
      (1 + (1 - τ) * (α * (L / K) ^ (1 - α) - δ)) * K -
      1 / γ * (1 - τ) * ((1 - α) * (K / L) ^ α) * (1 - L) +
      τ * ((1 - α) * (K / L) ^ α * L + (α * (L / K) ^ (1 - α) - δ) * K)) :
    K' = K ^ α * L ^ (1 - α) + (1 - δ) * K -
      1 / γ * (1 - τ) * (1 - α) * K ^ α * L ^ (-α) * (1 - L) := by
  have hs := gp_factor_shares (α := α) hK hL
  have hw : (K / L) ^ α = K ^ α * L ^ (-α) := by
    rw [Real.div_rpow hK.le hL.le, Real.rpow_neg hL.le, div_eq_mul_inv]
  rw [h12, ← hs, hw]
  ring

/-- HM, p. 418 (and p. 425 with weights `aᵢµᵢ`): if every household's leisure grows by the common
factor `G`, `1 − lᵢ' = G(1 − lᵢ)`, then aggregate (efficient) leisure does too:
`1 − L' = G(1 − L)` with `L = Σµᵢaᵢlᵢ`, `Σµᵢaᵢ = 1`. -/
theorem eq_8_15_leisure {ι : Type*} [Fintype ι] (μ a l l' : ι → ℝ) {G : ℝ}
    (hμa : ∑ i, μ i * a i = 1) (h : ∀ i, 1 - l' i = G * (1 - l i)) :
    1 - ∑ i, μ i * a i * l' i = G * (1 - ∑ i, μ i * a i * l i) := by
  have e : ∀ i, μ i * a i * l' i = μ i * a i - G * (μ i * a i) + G * (μ i * a i * l i) :=
    fun i => by have := h i; linear_combination (-(μ i * a i)) * this
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμa]
  ring

/-- HM, (8.15), p. 418: with `D = η − γ + γη > 0`, the consumption growth law (8.6)
`(1 + g^c)^D = βR'(1 + g^w)^{−γ(1−η)}` and the leisure law `1 − L' = (1 + g^c)/(1 + g^w)·(1 − L)`
give `1 − L' = (βR')^{1/D}(1 + g^w)^{−η/D}(1 − L)`. -/
theorem eq_8_15 {γ η β R gc gw L L' : ℝ} (hD : η - γ + γ * η ≠ 0) (hgc : 0 < 1 + gc)
    (hgw : 0 < 1 + gw) (hβR : 0 < β * R)
    (h6 : (1 + gc) ^ (η - γ + γ * η) = β * R * (1 + gw) ^ (-(γ * (1 - η))))
    (hL : 1 - L' = (1 + gc) / (1 + gw) * (1 - L)) :
    1 - L' = (β * R) ^ (1 / (η - γ + γ * η)) * (1 + gw) ^ (-η / (η - γ + γ * η)) * (1 - L) := by
  set D := η - γ + γ * η with hDdef
  have hc : 1 + gc = (β * R) ^ (1 / D) * (1 + gw) ^ (-(γ * (1 - η)) / D) := by
    rw [← Real.rpow_rpow_inv hgc.le hD, h6, Real.mul_rpow hβR.le (Real.rpow_nonneg hgw.le _),
      ← Real.rpow_mul hgw.le, one_div, div_eq_mul_inv]
  rw [hL, hc]
  have e : -η / D = -(γ * (1 - η)) / D - 1 := by
    field_simp
    rw [hDdef]; ring
  rw [e, Real.rpow_sub hgw, Real.rpow_one]
  ring

/-! ### Steady state and calibration (pp. 418–423) -/

/-- HM, p. 418: in a steady state (`g^c = g^w = 0`), (8.6) gives `β = 1/(1 + (1 − τ)r)`. -/
theorem gp_steady_beta {γ η β τ r : ℝ} (hR : 0 < 1 + (1 - τ) * r)
    (h6 : (1 : ℝ) ^ (η - γ + γ * η) = β * (1 + (1 - τ) * r) * (1 : ℝ) ^ (-(γ * (1 - η)))) :
    β = 1 / (1 + (1 - τ) * r) := by
  simp only [Real.one_rpow, mul_one] at h6
  field_simp
  linarith

/-- HM, p. 418: (8.9a) `r = α(L/K)^{1−α} − δ` is solved by
`K = L(α/(r + δ))^{1/(1−α)}`. -/
theorem gp_steady_capital {α δ r K L : ℝ} (hα : α < 1) (hK : 0 < K) (hL : 0 < L)
    (h9 : r = α * (L / K) ^ (1 - α) - δ) (hα0 : 0 < α) :
    K = L * (α / (r + δ)) ^ (1 / (1 - α)) := by
  have h1 : (1 - α) ≠ 0 := by linarith
  have hrd : r + δ = α * (L / K) ^ (1 - α) := by linarith
  have hp : 0 < (L / K) ^ (1 - α) := Real.rpow_pos_of_pos (div_pos hL hK) _
  have e : α / (r + δ) = ((L / K) ^ (1 - α))⁻¹ := by
    rw [hrd]; field_simp
  rw [e, ← Real.rpow_neg (div_pos hL hK).le, ← Real.rpow_mul (div_pos hL hK).le,
    show -(1 - α) * (1 / (1 - α)) = (-1 : ℝ) by field_simp, Real.rpow_neg_one]
  field_simp

/-- HM, p. 419: summing the steady-state labour conditions `γcᵢ = (1 − τ)w(1 − lᵢ)` with
weights `µᵢ` (`Σµᵢ = 1`) gives `γC = (1 − τ)w(1 − L)`, so `γ = (1 − τ)w(1 − L)/C`. -/
theorem gp_steady_gamma {ι : Type*} [Fintype ι] (μ c l : ι → ℝ) {γ τ w : ℝ}
    (hμ : ∑ i, μ i = 1) (h5 : ∀ i, γ * c i = (1 - τ) * w * (1 - l i))
    (hC : 0 < ∑ i, μ i * c i) :
    γ = (1 - τ) * w * (1 - ∑ i, μ i * l i) / ∑ i, μ i * c i := by
  have e : γ * ∑ i, μ i * c i = (1 - τ) * w * (1 - ∑ i, μ i * l i) := by
    rw [mul_sum]
    have : ∀ i, γ * (μ i * c i) = (1 - τ) * w * μ i - (1 - τ) * w * (μ i * l i) := fun i => by
      linear_combination μ i * h5 i
    simp only [this, sum_sub_distrib, ← mul_sum, hμ]
    ring
  field_simp
  linarith

/-- HM, p. 418, printed numbers: `Y − δK = 0.5844 − 0.08·1.913 = 0.43136`, not the printed
`C = 0.4134`. -/
theorem gp_steady_C_value : (0.5844 : ℝ) - 0.08 * 1.913 = 0.43136 ∧
    (0.5844 : ℝ) - 0.08 * 1.913 ≠ 0.4134 := by
  constructor <;> norm_num

/-- HM, p. 419, printed numbers: with `w = (1 − α)Y/L`, `α = 0.36`, `Y = 0.5844`, `L = 0.3`,
`τ = 0.2`, the formula `γ = (1 − τ)w(1 − L)/C` gives `1.618…` with `C = 0.43136` and `1.688…`
with the printed `C = 0.4134`. -/
theorem gp_steady_gamma_value :
    (1.618 : ℝ) < (1 - 0.2) * ((1 - 0.36) * 0.5844 / 0.3) * (1 - 0.3) / 0.43136 ∧
    (1 - 0.2) * ((1 - 0.36) * 0.5844 / 0.3) * (1 - 0.3) / 0.43136 < (1.619 : ℝ) ∧
    (1.688 : ℝ) < (1 - 0.2) * ((1 - 0.36) * 0.5844 / 0.3) * (1 - 0.3) / 0.4134 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- HM, p. 418, printed numbers: `(α/(r + δ))^{1/(1−α)}` with `α = 0.36`, `r = 0.03`,
`δ = 0.08` lies in `(6.37, 6.38)`, so `K = 1.913` requires the factor `L = 0.3` of
`gp_steady_capital` (`0.3·6.37 > 1.91`, `0.3·6.38 < 1.915`). -/
theorem gp_steady_K_value :
    (6.37 : ℝ) < (0.36 / (0.03 + 0.08)) ^ (1 / (1 - 0.36) : ℝ) ∧
    (0.36 / (0.03 + 0.08) : ℝ) ^ (1 / (1 - 0.36) : ℝ) < 6.38 ∧
    (1.91 : ℝ) < 0.3 * 6.37 ∧ (0.3 : ℝ) * 6.38 < 1.915 := by
  set y : ℝ := (0.36 / (0.03 + 0.08)) ^ (1 / (1 - 0.36) : ℝ) with hy
  have hb : (0 : ℝ) < 0.36 / (0.03 + 0.08) := by norm_num
  have hy0 : 0 < y := Real.rpow_pos_of_pos hb _
  have hy16 : y ^ (16 : ℕ) = (36 / 11 : ℝ) ^ (25 : ℕ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · by_contra h
    have := pow_le_pow_left₀ hy0.le (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this
  · by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this

/-- HM, (8.17), p. 422: in the final steady state (`kᵢ' = kᵢ` in (8.11)) individual labour is
`lᵢ = ((1/γ)(1 − τ)w − tr − (1 − τ)rkᵢ)/((1 + 1/γ)(1 − τ)w)`. -/
theorem eq_8_17 {γ τ r w tr k l : ℝ} (hγ : 0 < γ) (hτ : τ < 1) (hw : 0 < w)
    (hb : k = (1 - τ) * w * l + (1 + (1 - τ) * r) * k - 1 / γ * (1 - τ) * w * (1 - l) + tr) :
    l = (1 / γ * (1 - τ) * w - tr - (1 - τ) * r * k) / ((1 + 1 / γ) * (1 - τ) * w) := by
  have hτ' : 0 < 1 - τ := by linarith
  field_simp
  field_simp at hb
  linarith

/-- HM, p. 422: "the wealth-rich households supply substantially less labor than the wealth-poor
households due to the income effect": (8.17) is strictly decreasing in `kᵢ` when
`(1 − τ)r > 0`. -/
theorem eq_8_17_antitone {γ τ r w tr : ℝ} (hγ : 0 < γ) (hτ : τ < 1) (hw : 0 < w) (hr : 0 < r) :
    StrictAnti fun k : ℝ =>
      (1 / γ * (1 - τ) * w - tr - (1 - τ) * r * k) / ((1 + 1 / γ) * (1 - τ) * w) := by
  have hτ' : 0 < 1 - τ := by linarith
  intro k₁ k₂ hk
  have hd : 0 < (1 + 1 / γ) * (1 - τ) * w := by positivity
  apply div_lt_div_of_pos_right _ hd
  nlinarith [mul_pos hτ' hr]

/-- HM, p. 423: individual leisure is recovered backwards from
`(1 − lᵢₜ₊₁)/(1 − lᵢₜ) = (1 − Lₜ₊₁)/(1 − Lₜ)`. -/
theorem gp_backward_leisure {l l' L L' : ℝ} (hL' : L' < 1)
    (h : (1 - l') / (1 - l) = (1 - L') / (1 - L)) (hl : l < 1) (hL : L < 1) :
    1 - l = (1 - l') * (1 - L) / (1 - L') := by
  have h1 : (1 - l) ≠ 0 := by linarith
  have h2 : (1 - L') ≠ 0 := by linarith
  have h3 : (1 - L) ≠ 0 := by linarith
  field_simp at h ⊢
  linarith

/-- HM, p. 423: the budget (8.11) determines `kᵢₜ` from `kᵢₜ₊₁` when `1 + (1 − τ)rₜ ≠ 0`. -/
theorem gp_backward_capital {γ τ r w tr k k' l : ℝ} (hR : 1 + (1 - τ) * r ≠ 0)
    (hb : k' = (1 - τ) * w * l + (1 + (1 - τ) * r) * k - 1 / γ * (1 - τ) * w * (1 - l) + tr) :
    k = (k' - (1 - τ) * w * l + 1 / γ * (1 - τ) * w * (1 - l) - tr) / (1 + (1 - τ) * r) := by
  rw [eq_div_iff hR]
  linear_combination -hb

/-! ### The discrete Gini coefficient (8.16) -/

/-- Cumulative wealth `S_i = Σ_{j<i} µⱼkⱼ` of the poorest `i` types (HM, p. 421). -/
noncomputable def cumWealth (μ k : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, μ j * k j

/-- HM, (8.16), p. 421: the Gini coefficient of `n` types with measures `µᵢ` and sorted wealth
`kᵢ`: `1 − Σᵢ µᵢ(S_{i−1} + S_i)/S_n` (indices from `0` here). -/
noncomputable def weightedGini (μ k : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - (∑ i ∈ range n, μ i * (cumWealth μ k i + cumWealth μ k (i + 1))) / cumWealth μ k n

/-- HM, (8.16): with equal weights `1/n` the formula is the Lorenz-curve Gini of Miao, p. 568
(`Miao.IncompleteMarkets.ay_gini`). -/
theorem eq_8_16_equal_weights (k : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    weightedGini (fun _ => 1 / n) k n = Miao.IncompleteMarkets.ay_gini k n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  set T : ℕ → ℝ := fun i => ∑ j ∈ range i, k j with hT
  have hc : ∀ i, cumWealth (fun _ => 1 / (n : ℝ)) k i = 1 / n * T i := fun i => by
    simp only [cumWealth, hT, Finset.mul_sum]
  have hl : ∀ i, Miao.IncompleteMarkets.ay_lorenz k n i = T i / T n := fun _ => rfl
  rw [weightedGini, Miao.IncompleteMarkets.ay_gini]
  simp only [hc, hl]
  by_cases h0 : T n = 0
  · simp [h0]
  · rw [sub_right_inj]
    rw [Finset.sum_div]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

/-- HM, p. 421: the reported final distribution `(k¹, k², k³) = (0.0258, 0.530, 12.288)`,
`(µ¹, µ², µ³) = (0.400, 0.465, 0.135)` has Gini `0.7799…` (target `0.78`), mean
`Σµⁱkⁱ = 1.91565` (target `K = 1.913`) and mean/median `1.913/0.530 ∈ (3.60, 3.61)`. -/
theorem gp_three_types :
    let μ : ℕ → ℝ := fun i => if i = 0 then 0.4 else if i = 1 then 0.465 else 0.135
    let k : ℕ → ℝ := fun i => if i = 0 then 0.0258 else if i = 1 then 0.530 else 12.288
    0.7799 < weightedGini μ k 3 ∧ weightedGini μ k 3 < 0.7800 ∧
      cumWealth μ k 3 = 1.91565 ∧ (3.60 : ℝ) < 1.913 / 0.530 ∧ (1.913 : ℝ) / 0.530 < 3.61 := by
  intro μ k
  have hc : ∀ i, cumWealth μ k i = ∑ j ∈ range i, μ j * k j := fun _ => rfl
  simp only [weightedGini, hc, sum_range_succ, sum_range_zero, μ, k]
  norm_num

/-- HM, p. 421: the calibration `µ¹ = 0.4`, `k¹/K = 0.0135` gives the poorest 40% the wealth
share `µ¹k¹/K = 0.0054`, not the stated `1.35%`; a share of `1.35%` needs
`k¹/K = 0.03375`. -/
theorem gp_bottom_share_value : (0.4 : ℝ) * 0.0135 = 0.0054 ∧ (0.4 : ℝ) * 0.03375 = 0.0135 := by
  constructor <;> norm_num

/-! ### Footnote 1: Jensen -/

/-- HM, p. 413, footnote 1: if saving `s` is strictly convex in income and incomes `yᵢ` (weights
`µᵢ > 0`, `Σµᵢ = 1`) are not all equal, saving at mean income is strictly below mean saving, so
a representative household with average income understates aggregate saving. -/
theorem fn1_jensen {ι : Type*} (t : Finset ι) (μ y : ι → ℝ) {s : ℝ → ℝ} {I : Set ℝ}
    (hs : StrictConvexOn ℝ I s) (hμ : ∀ i ∈ t, 0 < μ i) (h1 : ∑ i ∈ t, μ i = 1)
    (hy : ∀ i ∈ t, y i ∈ I) (hne : ∃ i ∈ t, ∃ j ∈ t, y i ≠ y j) :
    s (∑ i ∈ t, μ i * y i) < ∑ i ∈ t, μ i * s (y i) := by
  simpa only [smul_eq_mul] using hs.map_sum_lt hμ h1 hy hne

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gorman preferences

Heer and Maußner (HM), §8.2.2, pp. 425–429 (following Chatterjee 1994). Household `i` has
budget (8.18) `aᵢₜ₊₁ = yᵢₜ + (1 + rₜ)aᵢₜ − cᵢₜ`. Proved here:

* the present-value form of the iterated budget, `pₜaₜ₊₁ = a₀ + Σ_{τ≤t} p_τ(y_τ − c_τ)` with
  `pₜ = 1/Π_{j≤t}(1 + r_j)` (`eq_8_18_pv`), and the intertemporal budget (8.19) under the
  transversality condition (`eq_8_19`);
* sufficiency of the first-order conditions for any utility with the tangent-line (concavity)
  inequality: if `βᵗu′(c*ₜ) = λpₜ`, `λ ≥ 0`, then `c*` maximises `Σβᵗu(cₜ)` among positive plans
  that cost no more (`gorman_foc_sufficient`);
* logarithmic utility (8.21): the first-order condition (8.23) and the multiplier (8.24) give
  `cₜ = βᵗ(1 − β)W/pₜ` (8.25) with `W = a₀ + Σp_τy_τ` (`eq_8_24`, `eq_8_25_budget`), and this plan
  is optimal (`eq_8_25_optimal`);
* CRRA utility `c^{1−η}/(1 − η)` (`η > 0`, `η ≠ 1`): the tangent inequality (`crra_tangent`),
  the plan `cₜ = (βᵗ/pₜ)^{1/η}W/S`, `S = Σpₜ(βᵗ/pₜ)^{1/η}`, satisfies the first-order condition
  and the budget (`gorman_crra_foc`, `gorman_crra_budget`) and is optimal
  (`gorman_crra_optimal`) — the book's "one can easily show" (p. 428);
* Gorman aggregation (8.26): consumption is linear in wealth with a slope common to all
  households, so mean consumption depends only on mean wealth `A₀ + Σpₜȳₜ`
  (`eq_8_26`, `gorman_mean_wealth`).

**Departures.** The book takes the limit in (8.19) without summability hypotheses; here the
present values of income and consumption are summable and the objective sums are assumed to
exist. With `pₜ = 1/Π_{j=0}^{t}(1 + r_j)`, `p₀ = 1/(1 + r₀)` (`gormanPrice_zero`), so `pₜ` is the
price of period-`t` consumption in units of beginning-of-period-0 wealth, not "of the good at
time 0" (p. 426); the formulas (8.24)–(8.26) are unaffected.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-! ### The intertemporal budget -/

/-- HM, p. 426: the price `pₜ = 1/Π_{j=0}^{t}(1 + r_j)`. -/
noncomputable def gormanPrice (r : ℕ → ℝ) (t : ℕ) : ℝ := 1 / ∏ j ∈ range (t + 1), (1 + r j)

/-- HM, p. 426: `p₀ = 1/(1 + r₀)`, so `p₀ ≠ 1` unless `r₀ = 0`. -/
theorem gormanPrice_zero (r : ℕ → ℝ) : gormanPrice r 0 = 1 / (1 + r 0) := by
  simp [gormanPrice]

/-- `p_{t+1}(1 + r_{t+1}) = pₜ`. -/
theorem gormanPrice_succ {r : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0) (t : ℕ) :
    gormanPrice r (t + 1) * (1 + r (t + 1)) = gormanPrice r t := by
  have hp : ∏ j ∈ range (t + 1), (1 + r j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => hr j
  simp only [gormanPrice, prod_range_succ _ (t + 1)]
  field_simp [hr (t + 1)]

/-- HM, p. 426: iterating the budget (8.18), `aₜ₊₁ = yₜ + (1 + rₜ)aₜ − cₜ`, and dividing by
`Π_{j≤t}(1 + r_j)` gives `pₜaₜ₊₁ = a₀ + Σ_{τ≤t} p_τ(y_τ − c_τ)`. -/
theorem eq_8_18_pv {r a y c : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0)
    (h18 : ∀ t, a (t + 1) = y t + (1 + r t) * a t - c t) (t : ℕ) :
    gormanPrice r t * a (t + 1) =
      a 0 + ∑ τ ∈ range (t + 1), gormanPrice r τ * (y τ - c τ) := by
  induction t with
  | zero =>
    rw [h18 0, gormanPrice_zero]
    simp only [zero_add, range_one, sum_singleton, gormanPrice_zero]
    field_simp [hr 0]
    ring
  | succ t ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, h18 (t + 1), ← gormanPrice_succ hr t]
    ring

/-- HM, (8.19), p. 427: with the transversality condition `pₜaₜ₊₁ → 0` and summable present
values, `a₀ + Σpₜyₜ = Σpₜcₜ`. -/
theorem eq_8_19 {r a y c : ℕ → ℝ} (hr : ∀ t, 1 + r t ≠ 0)
    (h18 : ∀ t, a (t + 1) = y t + (1 + r t) * a t - c t)
    (htvc : Tendsto (fun t => gormanPrice r t * a (t + 1)) atTop (𝓝 0))
    (hy : Summable fun t => gormanPrice r t * y t) (hc : Summable fun t => gormanPrice r t * c t) :
    a 0 + ∑' t, gormanPrice r t * y t = ∑' t, gormanPrice r t * c t := by
  have hs : HasSum (fun t => gormanPrice r t * (y t - c t))
      (∑' t, gormanPrice r t * y t - ∑' t, gormanPrice r t * c t) := by
    simp only [mul_sub]
    exact hy.hasSum.sub hc.hasSum
  have h1 := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_add (a 0)
  have h2 : Tendsto (fun t => gormanPrice r t * a (t + 1)) atTop
      (𝓝 (a 0 + (∑' t, gormanPrice r t * y t - ∑' t, gormanPrice r t * c t))) := by
    refine h1.congr fun t => ?_
    simp only [Function.comp]
    rw [eq_8_18_pv hr h18 t]
  have := tendsto_nhds_unique htvc h2
  linarith

/-! ### Sufficiency of the first-order conditions -/

/-- HM, (8.22)–(8.23), p. 427: if `u` lies below its tangent lines on `(0, ∞)`
(`u(x) ≤ u(d) + u′(d)(x − d)`), `c*` is positive and satisfies `βᵗu′(c*ₜ) = λpₜ` with
`λ ≥ 0`, then every positive plan `c` with `Σpₜcₜ ≤ Σpₜc*ₜ` has `Σβᵗu(cₜ) ≤ Σβᵗu(c*ₜ)`. -/
theorem gorman_foc_sufficient {u u' : ℝ → ℝ} {β lam : ℝ} {p c cs : ℕ → ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (htan : ∀ x, 0 < x → ∀ d, 0 < d → u x ≤ u d + u' d * (x - d))
    (hc : ∀ t, 0 < c t) (hcs : ∀ t, 0 < cs t) (hfoc : ∀ t, β ^ t * u' (cs t) = lam * p t)
    (hpc : Summable fun t => p t * c t) (hpcs : Summable fun t => p t * cs t)
    (hbud : ∑' t, p t * c t ≤ ∑' t, p t * cs t)
    (hU : Summable fun t => β ^ t * u (c t)) (hUs : Summable fun t => β ^ t * u (cs t)) :
    ∑' t, β ^ t * u (c t) ≤ ∑' t, β ^ t * u (cs t) := by
  have hpt : ∀ t, β ^ t * u (c t) ≤
      β ^ t * u (cs t) + lam * (p t * c t - p t * cs t) := fun t => by
    have h := mul_le_mul_of_nonneg_left (htan (c t) (hc t) (cs t) (hcs t)) (pow_nonneg hβ t)
    have e : β ^ t * (u (cs t) + u' (cs t) * (c t - cs t)) =
        β ^ t * u (cs t) + (β ^ t * u' (cs t)) * (c t - cs t) := by ring
    rw [e, hfoc t] at h
    linarith
  have hR : Summable fun t => β ^ t * u (cs t) + lam * (p t * c t - p t * cs t) :=
    hUs.add ((hpc.sub hpcs).mul_left lam)
  calc ∑' t, β ^ t * u (c t) ≤ ∑' t, (β ^ t * u (cs t) + lam * (p t * c t - p t * cs t)) :=
        hU.tsum_le_tsum hpt hR
    _ = ∑' t, β ^ t * u (cs t) + lam * (∑' t, p t * c t - ∑' t, p t * cs t) := by
        rw [hUs.tsum_add ((hpc.sub hpcs).mul_left lam), tsum_mul_left, hpc.tsum_sub hpcs]
    _ ≤ ∑' t, β ^ t * u (cs t) := by
        have : lam * (∑' t, p t * c t - ∑' t, p t * cs t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlam (by linarith)
        linarith

/-! ### Logarithmic utility -/

/-- HM, (8.25), p. 427: the log-utility consumption plan `cₜ = βᵗ(1 − β)W/pₜ`. -/
noncomputable def gormanLogPlan (β W : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ := β ^ t * (1 - β) * W / p t

/-- HM, (8.23)–(8.24), p. 427: the plan (8.25) satisfies the first-order condition
`βᵗ/cₜ = λpₜ` with the multiplier `λ = 1/(1 − β) · 1/W` of (8.24). -/
theorem eq_8_24 {β W : ℝ} {p : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hW : 0 < W)
    (hp : ∀ t, 0 < p t) (t : ℕ) :
    β ^ t / gormanLogPlan β W p t = 1 / (1 - β) * (1 / W) * p t := by
  have h1 : 0 < 1 - β := by linarith
  have := hp t
  have : 0 < β ^ t := pow_pos hβ0 t
  rw [gormanLogPlan]
  field_simp

/-- HM, (8.25), p. 427: the plan exhausts the lifetime budget, `Σpₜcₜ = W`. -/
theorem eq_8_25_budget {β W : ℝ} {p : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ t, 0 < p t) :
    HasSum (fun t => p t * gormanLogPlan β W p t) W := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (fun t => p t * gormanLogPlan β W p t) = fun t => ((1 - β) * W) * β ^ t := by
    funext t
    have := (hp t).ne'
    rw [gormanLogPlan]
    field_simp
  rw [e]
  have := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_left ((1 - β) * W)
  convert this using 1
  field_simp

/-- The tangent-line inequality for `log`: `log x ≤ log d + (x − d)/d`. -/
theorem log_tangent {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    Real.log x ≤ Real.log d + 1 / d * (x - d) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hd)
  rw [Real.log_div hx.ne' hd.ne'] at h
  have e : x / d - 1 = 1 / d * (x - d) := by field_simp
  linarith

/-- HM, (8.25), p. 427: with log utility (8.21) the plan `cₜ = βᵗ(1 − β)W/pₜ` maximises
`Σβᵗ log cₜ` subject to (8.19), `Σpₜcₜ ≤ W`, among positive plans (with summable objectives). -/
theorem eq_8_25_optimal {β W : ℝ} {p c : ℕ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hW : 0 < W)
    (hp : ∀ t, 0 < p t) (hc : ∀ t, 0 < c t) (hpc : Summable fun t => p t * c t)
    (hbud : ∑' t, p t * c t ≤ W) (hU : Summable fun t => β ^ t * Real.log (c t))
    (hUs : Summable fun t => β ^ t * Real.log (gormanLogPlan β W p t)) :
    ∑' t, β ^ t * Real.log (c t) ≤ ∑' t, β ^ t * Real.log (gormanLogPlan β W p t) := by
  have h1 : 0 < 1 - β := by linarith
  have hB := eq_8_25_budget (W := W) hβ0.le hβ1 hp
  have hpos : ∀ t, 0 < gormanLogPlan β W p t := fun t => by
    have := hp t; have := pow_pos hβ0 t; rw [gormanLogPlan]; positivity
  refine gorman_foc_sufficient (u' := fun d => 1 / d) (lam := 1 / (1 - β) * (1 / W)) hβ0.le
    (by positivity) (fun x hx d hd => log_tangent hx hd) hc hpos (fun t => ?_) hpc
    hB.summable (by rw [hB.tsum_eq]; exact hbud) hU hUs
  rw [← eq_8_24 hβ0 hβ1 hW hp t]
  ring

/-! ### CRRA utility -/

/-- Bernoulli-type bound `(x^q − 1)/q ≤ x − 1` for `x > 0`, `q < 1`, `q ≠ 0`. -/
theorem crra_bernoulli {x q : ℝ} (hx : 0 < x) (hq1 : q < 1) (hq0 : q ≠ 0) :
    (x ^ q - 1) / q ≤ x - 1 := by
  rcases lt_or_gt_of_ne hq0 with hq | hq
  · -- q < 0: show `x^q ≥ 1 + q(x − 1)`
    set p := -q with hpdef
    have hp : 0 < p := by linarith
    have key : 1 + q * (x - 1) ≤ x ^ q := by
      rcases le_or_gt 1 p with hp1 | hp1
      · have hb := one_add_mul_self_le_rpow_one_add (s := 1 / x - 1)
          (by have : 0 < 1 / x := by positivity
              linarith) hp1
        rw [show 1 + (1 / x - 1) = x⁻¹ by field_simp; ring, Real.inv_rpow hx.le,
          ← Real.rpow_neg hx.le, show -p = q by linarith] at hb
        have hamgm : 1 - x ≤ 1 / x - 1 := by
          rw [show 1 / x - 1 = (1 - x) + (x - 1) ^ 2 / x by field_simp; ring]
          have : 0 ≤ (x - 1) ^ 2 / x := by positivity
          linarith
        have : q * (x - 1) ≤ p * (1 / x - 1) := by
          rw [hpdef]; nlinarith
        linarith
      · have hb := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hp.le hp1.le
        rw [show 1 + (x - 1) = x by ring] at hb
        set D := 1 + p * (x - 1) with hD
        have hDpos : 0 < D := by
          have : 0 < x ^ p := Real.rpow_pos_of_pos hx _
          linarith
        have hxq : x ^ q = 1 / x ^ p := by
          rw [show q = -p by linarith, Real.rpow_neg hx.le, one_div]
        have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx _
        rw [hxq, show 1 + q * (x - 1) = 2 - D by rw [hD]; linarith]
        calc 2 - D ≤ 1 / D := by
              rw [le_div_iff₀ hDpos]; nlinarith [sq_nonneg (D - 1)]
          _ ≤ 1 / x ^ p := one_div_le_one_div_of_le hxp hb
    rw [div_le_iff_of_neg hq]
    nlinarith
  · have hb := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hq.le hq1.le
    rw [show 1 + (x - 1) = x by ring] at hb
    rw [div_le_iff₀ hq]
    nlinarith

/-- HM, (8.28), p. 428: the CRRA utility `u(c) = c^{1−η}/(1 − η)` lies below its tangent lines:
`u(x) ≤ u(d) + d^{−η}(x − d)` for `x, d > 0`, `η > 0`, `η ≠ 1`. -/
theorem crra_tangent {η x d : ℝ} (hη : 0 < η) (hη1 : η ≠ 1) (hx : 0 < x) (hd : 0 < d) :
    x ^ (1 - η) / (1 - η) ≤ d ^ (1 - η) / (1 - η) + d ^ (-η) * (x - d) := by
  have hq0 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have hb := crra_bernoulli (div_pos hx hd) (by linarith : 1 - η < 1) hq0
  have hdq : 0 < d ^ (1 - η) := Real.rpow_pos_of_pos hd _
  have e1 : (x / d) ^ (1 - η) = x ^ (1 - η) / d ^ (1 - η) := Real.div_rpow hx.le hd.le _
  have e2 : d ^ (-η) = d ^ (1 - η) / d := by
    rw [show -η = (1 - η) - 1 by ring, Real.rpow_sub hd, Real.rpow_one]
  rw [e1] at hb
  have hm := mul_le_mul_of_nonneg_left hb hdq.le
  have l1 : d ^ (1 - η) * ((x ^ (1 - η) / d ^ (1 - η) - 1) / (1 - η)) =
      x ^ (1 - η) / (1 - η) - d ^ (1 - η) / (1 - η) := by field_simp
  have l2 : d ^ (1 - η) * (x / d - 1) = d ^ (-η) * (x - d) := by rw [e2]; field_simp
  rw [l1, l2] at hm
  linarith

/-- HM, p. 428: the CRRA Gorman plan `cₜ = (βᵗ/pₜ)^{1/η}W/S` with
`S = Σ_τ p_τ(β^τ/p_τ)^{1/η}` (the book's `β^{t/η}pₜ^{−1/η}W/Σβ^{τ/η}p_τ^{1−1/η}`). -/
noncomputable def gormanCrraPlan (β η W S : ℝ) (p : ℕ → ℝ) (t : ℕ) : ℝ :=
  (β ^ t / p t) ^ (1 / η) * W / S

/-- HM, p. 428: the CRRA plan satisfies the first-order condition `βᵗcₜ^{−η} = λpₜ` with the
common multiplier `λ = (W/S)^{−η}`. -/
theorem gorman_crra_foc {β η W S : ℝ} {p : ℕ → ℝ} (hβ : 0 < β) (hη : 0 < η) (hW : 0 < W)
    (hS : 0 < S) (hp : ∀ t, 0 < p t) (t : ℕ) :
    β ^ t * gormanCrraPlan β η W S p t ^ (-η) = (W / S) ^ (-η) * p t := by
  have hb : 0 < β ^ t / p t := div_pos (pow_pos hβ t) (hp t)
  have hWS : 0 < W / S := div_pos hW hS
  rw [gormanCrraPlan, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hb.le _) hWS.le,
    ← Real.rpow_mul hb.le, show 1 / η * -η = (-1 : ℝ) by field_simp, Real.rpow_neg_one]
  have := hp t
  have := pow_pos hβ t
  field_simp

/-- HM, p. 428: the CRRA plan exhausts the budget: `Σpₜcₜ = W` when
`S = Σpₜ(βᵗ/pₜ)^{1/η} > 0`. -/
theorem gorman_crra_budget {β η W S : ℝ} {p : ℕ → ℝ}
    (hS : HasSum (fun t => p t * (β ^ t / p t) ^ (1 / η)) S) (hS0 : S ≠ 0) :
    HasSum (fun t => p t * gormanCrraPlan β η W S p t) W := by
  have e : (fun t => p t * gormanCrraPlan β η W S p t) =
      fun t => (W / S) * (p t * (β ^ t / p t) ^ (1 / η)) := by
    funext t; rw [gormanCrraPlan]; ring
  rw [e]
  convert hS.mul_left (W / S) using 1
  field_simp

/-- HM, p. 428: the CRRA plan is optimal: it maximises `Σβᵗcₜ^{1−η}/(1 − η)` among positive
plans with `Σpₜcₜ ≤ W` (summable objectives). -/
theorem gorman_crra_optimal {β η W S : ℝ} {p c : ℕ → ℝ} (hβ : 0 < β) (hη : 0 < η) (hη1 : η ≠ 1)
    (hW : 0 < W) (hp : ∀ t, 0 < p t)
    (hS : HasSum (fun t => p t * (β ^ t / p t) ^ (1 / η)) S) (hS0 : 0 < S)
    (hc : ∀ t, 0 < c t) (hpc : Summable fun t => p t * c t) (hbud : ∑' t, p t * c t ≤ W)
    (hU : Summable fun t => β ^ t * (c t ^ (1 - η) / (1 - η)))
    (hUs : Summable fun t => β ^ t * (gormanCrraPlan β η W S p t ^ (1 - η) / (1 - η))) :
    ∑' t, β ^ t * (c t ^ (1 - η) / (1 - η)) ≤
      ∑' t, β ^ t * (gormanCrraPlan β η W S p t ^ (1 - η) / (1 - η)) := by
  have hB := gorman_crra_budget (W := W) hS hS0.ne'
  have hpos : ∀ t, 0 < gormanCrraPlan β η W S p t := fun t => by
    have := pow_pos hβ t
    have := hp t
    rw [gormanCrraPlan]
    have : 0 < (β ^ t / p t) ^ (1 / η) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  exact gorman_foc_sufficient (u := fun x => x ^ (1 - η) / (1 - η)) (u' := fun d => d ^ (-η))
    (lam := (W / S) ^ (-η)) hβ.le (Real.rpow_nonneg (div_pos hW hS0).le _)
    (fun x hx d hd => crra_tangent hη hη1 hx hd) hc hpos
    (fun t => gorman_crra_foc hβ hη hW hS0 hp t) hpc hB.summable
    (by rw [hB.tsum_eq]; exact hbud) hU hUs

/-! ### Aggregation (8.26) -/

/-- HM, (8.26), p. 428: if every household consumes `cᵢₜ = κₜWᵢ` with a slope `κₜ` common to
all households (log: `κₜ = βᵗ(1 − β)/pₜ`; CRRA: `κₜ = (βᵗ/pₜ)^{1/η}/S`), mean consumption is
`κₜ` times mean wealth: the distribution of wealth does not matter. -/
theorem eq_8_26 {N : ℕ} (κ : ℝ) (W c : Fin N → ℝ) (hc : ∀ i, c i = κ * W i) :
    (1 / N) * ∑ i, c i = κ * ((1 / N) * ∑ i, W i) := by
  simp only [hc, ← mul_sum]
  ring

/-- HM, (8.25)–(8.26), p. 428: the log plan is linear in wealth with the common slope
`βᵗ(1 − β)/pₜ`. -/
theorem gormanLogPlan_linear (β W : ℝ) (p : ℕ → ℝ) (t : ℕ) :
    gormanLogPlan β W p t = β ^ t * (1 - β) / p t * W := by
  rw [gormanLogPlan]; ring

/-- HM, p. 428: the CRRA plan is linear in wealth with the common slope `(βᵗ/pₜ)^{1/η}/S`
(`S` does not depend on the household). -/
theorem gormanCrraPlan_linear (β η W S : ℝ) (p : ℕ → ℝ) (t : ℕ) :
    gormanCrraPlan β η W S p t = (β ^ t / p t) ^ (1 / η) / S * W := by
  rw [gormanCrraPlan]; ring

/-- HM, (8.26), p. 428: mean wealth is `A₀ + Σpₜȳₜ` with `A₀ = (1/N)Σaᵢ₀` and
`ȳₜ = (1/N)Σyᵢₜ`, when each `Σpₜyᵢₜ` is summable. -/
theorem gorman_mean_wealth {N : ℕ} (a0 : Fin N → ℝ) (y : Fin N → ℕ → ℝ) (p : ℕ → ℝ)
    (hy : ∀ i, Summable fun t => p t * y i t) :
    (1 / N) * ∑ i, (a0 i + ∑' t, p t * y i t) =
      (1 / N) * ∑ i, a0 i + ∑' t, p t * ((1 / N) * ∑ i, y i t) := by
  have e : ∀ t, p t * ((1 / N) * ∑ i, y i t) = (1 / N) * ∑ i, p t * y i t := fun t => by
    rw [mul_sum, mul_sum, mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [e]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ => hy i, sum_add_distrib]
  ring

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The stationary interest rate lies below the time-preference rate

Heer and Maußner (HM), p. 445 and p. 463. The book states on p. 463 that "the risk-free rate is
strictly less than the time preference rate in a heterogeneous agent economy with incomplete
insurance markets", but on p. 445 that "Huggett and Ospina (2001) show that the stationary
interest rate is always *larger*", and it reports for Example 8.4.1 an equilibrium with
`β(1 + (1 − τ)r) = 1.000016 ≥ 1`, attributed to round-off. The correct statement is
`β(1 + (1 − τ)r) < 1`, proved here for stationary distributions with finite support
(the discretised distributions of §8.4) in an economy with a Markov income chain whose
transition probabilities are all positive (Example 8.4.1 and Huggett's economy of §8.5):

* the stationarity condition (8.38)/(8.52) in test-function form (`IsStationaryFin`), and the
  support is closed under transitions (`stationaryFin_closed`);
* integrating the Euler inequality `u′(c(x)) ≥ βR E[u′(c(x′)) | x]` (which holds for
  constrained and unconstrained agents alike, (8.31)) against the stationary distribution gives
  `βR ≤ 1` (`stationary_beta_R_le_one`);
* if income is not constant across states, `βR < 1` (`stationary_beta_R_lt_one`). Proof: if
  `βR = 1` every Euler inequality binds, the marginal utility is a martingale, and the
  stationarity of `m²` forces `m(x′) = m(x)` along every transition; then consumption is constant
  along paths, and since `R = 1/β > 1` the asset orbit of an agent who stays in income state `e`
  is the orbit of an expanding affine map inside a finite set, so next-period assets equal the
  fixed point `(κc̄ − y(e))/(R − 1)` for every `e`, forcing `y` constant.
* a concrete economy satisfying all hypotheses (`stationary_beta_R_instance`).

The budget is `a′ = Ra + y(ε) − κc`: `κ = 1`, `R = 1 + (1 − τ)r` for (8.30); `κ = R = 1/q`,
`y = Re` for (8.49). This is the finite-state counterpart of Miao's `ay_beta_R_lt_one`
(iid income, general measures), which does not cover Markov income.
-/

namespace HM.StationaryDistributions

open Finset Filter

variable {E : Type*} [Fintype E]

/-- HM, (8.38), p. 435 and (8.52), p. 458: the finitely supported distribution `f` on `D` is
stationary for the employment chain `p` and the asset policy `a′`: for every test function
`g`, `Σ_{z∈D} f(z)g(z) = Σ_{x∈D} f(x) Σ_{ε′} p(ε, ε′) g(ε′, a′(x))`. -/
def IsStationaryFin (p : E → E → ℝ) (a' : E × ℝ → ℝ) (D : Finset (E × ℝ)) (f : E × ℝ → ℝ) :
    Prop :=
  ∀ g : E × ℝ → ℝ, ∑ z ∈ D, f z * g z = ∑ x ∈ D, f x * ∑ e', p x.1 e' * g (e', a' x)

/-- The support of a stationary distribution is closed: if `x ∈ D` and `p(ε, ε′) > 0`, then
`(ε′, a′(x)) ∈ D`. -/
theorem stationaryFin_closed {p : E → E → ℝ} {a' : E × ℝ → ℝ} {D : Finset (E × ℝ)}
    {f : E × ℝ → ℝ} (hp : ∀ e e', 0 ≤ p e e') (hf : ∀ x ∈ D, 0 < f x)
    (hst : IsStationaryFin p a' D f) {x : E × ℝ} (hx : x ∈ D) {e' : E} (he : 0 < p x.1 e') :
    (e', a' x) ∈ D := by
  classical
  by_contra hnot
  have h := hst fun z => if z = (e', a' x) then 1 else 0
  have hL : ∑ z ∈ D, f z * (if z = (e', a' x) then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun z hz => by
      have : z ≠ (e', a' x) := fun h => hnot (h ▸ hz)
      simp [this]
  have hterm : ∀ w ∈ D, 0 ≤ f w * ∑ e'', p w.1 e'' *
      (if ((e'', a' w) : E × ℝ) = (e', a' x) then (1 : ℝ) else 0) := fun w hw =>
    mul_nonneg (hf w hw).le (sum_nonneg fun e'' _ =>
      mul_nonneg (hp _ _) (by split_ifs <;> norm_num))
  have hx' : 0 < f x * ∑ e'', p x.1 e'' *
      (if ((e'', a' x) : E × ℝ) = (e', a' x) then (1 : ℝ) else 0) := by
    refine mul_pos (hf x hx) ?_
    rw [sum_eq_single e']
    · simp [he]
    · intro b _ hb
      have : ((b, a' x) : E × ℝ) ≠ (e', a' x) := fun h => hb (Prod.ext_iff.1 h).1
      simp [this]
    · simp
  have := single_le_sum hterm hx
  linarith

/-- HM, (8.31) integrated against (8.38): if `m > 0` on the support and the Euler inequality
`m(x) ≥ βR Σ_{ε′} p(ε, ε′) m(ε′, a′(x))` holds on `D`, then `βR ≤ 1`. -/
theorem stationary_beta_R_le_one {p : E → E → ℝ} {a' : E × ℝ → ℝ} {D : Finset (E × ℝ)}
    {f m : E × ℝ → ℝ} {β R : ℝ} (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty)
    (hst : IsStationaryFin p a' D f) (hm : ∀ x ∈ D, 0 < m x)
    (heul : ∀ x ∈ D, β * R * ∑ e', p x.1 e' * m (e', a' x) ≤ m x) :
    β * R ≤ 1 := by
  have hpos : 0 < ∑ x ∈ D, f x * m x := sum_pos (fun x hx => mul_pos (hf x hx) (hm x hx)) hD
  have hle : β * R * ∑ x ∈ D, f x * m x ≤ ∑ x ∈ D, f x * m x := by
    nth_rewrite 1 [hst m]
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [show β * R * (f x * ∑ e', p x.1 e' * m (e', a' x)) =
      f x * (β * R * ∑ e', p x.1 e' * m (e', a' x)) by ring]
    exact mul_le_mul_of_nonneg_left (heul x hx) (hf x hx).le
  by_contra h
  have : ∑ x ∈ D, f x * m x < β * R * ∑ x ∈ D, f x * m x := by
    nlinarith
  linarith

/-- A sequence `s` with `s (n + 1) = R s n + b`, `R > 1`, that stays bounded is constant at the
fixed point: `s 0 = b/(1 − R)`. -/
theorem affine_orbit_bounded {R b M : ℝ} {s : ℕ → ℝ} (hR : 1 < R)
    (hs : ∀ n, s (n + 1) = R * s n + b) (hM : ∀ n, |s n| ≤ M) :
    s 0 = b / (1 - R) := by
  set q := b / (1 - R) with hq
  have h1R : (1 - R) ≠ 0 := by linarith
  have hgeo : ∀ n, s n - q = R ^ n * (s 0 - q) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hs, pow_succ]
      have : q = R * q + b := by rw [hq]; field_simp; ring
      linear_combination R * ih + (-1 : ℝ) * this
  by_contra hne
  have hd : 0 < |s 0 - q| := abs_pos.2 (sub_ne_zero.2 hne)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hR).eventually_gt_atTop ((M + |q| + 1) / |s 0 - q|)
  obtain ⟨n, hn⟩ := ht.exists
  have h1 : M + |q| + 1 < R ^ n * |s 0 - q| := by
    rwa [div_lt_iff₀ hd] at hn
  have h2 : R ^ n * |s 0 - q| = |s n - q| := by
    rw [hgeo n, abs_mul, abs_of_pos (pow_pos (by linarith : (0 : ℝ) < R) n)]
  have h3 : |s n - q| ≤ |s n| + |q| := by
    have := abs_sub (s n) q
    linarith
  linarith [hM n]

/-- HM, p. 463 (and the correction of p. 445): **in a stationary distribution with finite
support, `β(1 + r) < 1`.** The income chain `p` has all transition probabilities positive,
income `y` is not constant, the budget is `a′ = Ra + y(ε) − κc`, marginal utility `μ` is
positive and injective on `(0, ∞)`, consumption is positive on `D`, and the Euler inequality
`μ(c(x)) ≥ βR Σ p(ε, ε′) μ(c(ε′, a′(x)))` holds on `D`. -/
theorem stationary_beta_R_lt_one {p : E → E → ℝ} {a' c : E × ℝ → ℝ} {y : E → ℝ}
    {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {μ : ℝ → ℝ} {β R κ : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, a' x = R * x.2 + y x.1 - κ * c x)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * R * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (hy : ∃ e₁ e₂, y e₁ ≠ y e₂) :
    β * R < 1 := by
  set m : E × ℝ → ℝ := fun x => μ (c x) with hmdef
  have hm : ∀ x ∈ D, 0 < m x := fun x hx => hμ _ (hc x hx)
  have hle := stationary_beta_R_le_one hf hD hst hm heul
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  exfalso
  have hcl : ∀ x ∈ D, ∀ e', (e', a' x) ∈ D := fun x hx e' =>
    stationaryFin_closed (fun e e' => (hp e e').le) hf hst hx (hp x.1 e')
  -- every Euler inequality binds
  have hbind : ∀ x ∈ D, ∑ e', p x.1 e' * m (e', a' x) = m x := by
    have hsum : ∑ x ∈ D, f x * (m x - ∑ e', p x.1 e' * m (e', a' x)) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      rw [← hst m]; ring
    have hnn : ∀ x ∈ D, 0 ≤ f x * (m x - ∑ e', p x.1 e' * m (e', a' x)) := fun x hx => by
      have := heul x hx
      rw [heq, one_mul] at this
      exact mul_nonneg (hf x hx).le (by linarith)
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum x hx
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hf x hx).ne'
    · linarith
  -- the variance of marginal utility along transitions vanishes
  have hvar : ∑ x ∈ D, f x * ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 = 0 := by
    have e1 : ∀ x ∈ D, f x * ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 =
        f x * ∑ e', p x.1 e' * (m (e', a' x)) ^ 2 - f x * (m x) ^ 2 := fun x hx => by
      have hexp : ∑ e', p x.1 e' * (m (e', a' x) - m x) ^ 2 =
          ∑ e', p x.1 e' * (m (e', a' x)) ^ 2 - 2 * m x * ∑ e', p x.1 e' * m (e', a' x) +
            (m x) ^ 2 * ∑ e', p x.1 e' := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun e' _ => ?_
        ring
      rw [hexp, hbind x hx, hp1]
      ring
    rw [sum_congr rfl e1, sum_sub_distrib, ← hst fun z => (m z) ^ 2]
    simp
  have hzero : ∀ x ∈ D, ∀ e', m (e', a' x) = m x := by
    intro x hx e'
    have hnn : ∀ w ∈ D, 0 ≤ f w * ∑ e', p w.1 e' * (m (e', a' w) - m w) ^ 2 := fun w hw =>
      mul_nonneg (hf w hw).le (sum_nonneg fun _ _ => mul_nonneg (hp _ _).le (sq_nonneg _))
    have h1 := (sum_eq_zero_iff_of_nonneg hnn).1 hvar x hx
    have h2 : ∑ e'', p x.1 e'' * (m (e'', a' x) - m x) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (hf x hx).ne'
      · exact h
    have h3 := (sum_eq_zero_iff_of_nonneg fun e'' _ =>
      mul_nonneg (hp x.1 e'').le (sq_nonneg (m (e'', a' x) - m x))).1 h2 e' (mem_univ _)
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (hp x.1 e').ne'
    · nlinarith [sq_nonneg (m (e', a' x) - m x)]
  -- consumption is constant along transitions
  have hcon : ∀ x ∈ D, ∀ e', c (e', a' x) = c x := fun x hx e' =>
    hinj (hc _ (hcl x hx e')) (hc x hx) (hzero x hx e')
  have hR : 1 < R := by
    by_contra h
    have : β * R < 1 := by nlinarith
    linarith
  obtain ⟨x0, hx0⟩ := hD
  -- next-period assets equal the fixed point of the always-`e` orbit
  have hfix : ∀ e, a' x0 = (y e - κ * c x0) / (1 - R) := by
    intro e
    let z : ℕ → E × ℝ := fun n => Nat.rec (e, a' x0) (fun _ w => (e, a' w)) n
    have hz0 : z 0 = (e, a' x0) := rfl
    have hzs : ∀ n, z (n + 1) = (e, a' (z n)) := fun _ => rfl
    have hzD : ∀ n, z n ∈ D ∧ c (z n) = c x0 := by
      intro n
      induction n with
      | zero => exact ⟨hz0 ▸ hcl x0 hx0 e, hz0 ▸ hcon x0 hx0 e⟩
      | succ n ih =>
        rw [hzs]
        exact ⟨hcl _ ih.1 e, (hcon _ ih.1 e).trans ih.2⟩
    have hrec : ∀ n, (z (n + 1)).2 = R * (z n).2 + (y e - κ * c x0) := fun n => by
      rw [hzs]
      have h1 := hbud (z n) (hzD n).1
      have h2 : (z n).1 = e := by
        cases n with
        | zero => rfl
        | succ n => rfl
      simp only
      rw [h1, h2, (hzD n).2]
      ring
    have hbd : ∀ n, |(z n).2| ≤ ∑ w ∈ D, |w.2| := fun n =>
      single_le_sum (f := fun w : E × ℝ => |w.2|) (fun _ _ => abs_nonneg _) (hzD n).1
    have := affine_orbit_bounded hR hrec hbd
    rwa [hz0] at this
  obtain ⟨e₁, e₂, hne⟩ := hy
  have h1 := hfix e₁
  have h2 := hfix e₂
  have h1R : (1 - R) ≠ 0 := by linarith
  rw [h1] at h2
  field_simp at h2
  exact hne (by linarith)

/-- The hypotheses of `stationary_beta_R_lt_one` are satisfiable: two income states
`y = (1, 2)`, `p ≡ 1/2`, every agent at the borrowing limit `a = 0` consuming his income
(`κ = 1`, `R = 1`, `a′ = 0`), `f = 1/2` on `D = {(0, 0), (1, 0)}`, `μ(c) = 1/c`, `β = 1/2`:
the distribution is stationary and the Euler inequality holds (here `βR = 1/2 < 1`). -/
theorem stationary_beta_R_instance :
    IsStationaryFin (fun _ _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 0)
      ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ))
      (fun _ => 1 / 2) ∧
    (∀ x ∈ ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ)),
      (fun _ : Fin 2 × ℝ => (0 : ℝ)) x = 1 * x.2 + ![1, 2] x.1 - 1 * ![(1 : ℝ), 2] x.1) ∧
    (∀ x ∈ ({((0 : Fin 2), (0 : ℝ)), ((1 : Fin 2), (0 : ℝ))} : Finset (Fin 2 × ℝ)),
      (1 / 2 : ℝ) * 1 * ∑ e' : Fin 2, (1 / 2 : ℝ) * (1 / ![(1 : ℝ), 2] e') ≤
        1 / ![(1 : ℝ), 2] x.1) := by
  refine ⟨fun g => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [sum_pair (by simp), sum_pair (by simp)]
    simp only [Fin.sum_univ_two]
    ring
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> norm_num [Fin.sum_univ_two]

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A heterogeneous-agent model with aggregate certainty (Example 8.4.1)

Heer and Maußner (HM), §8.3 and the opening of §8.4, pp. 429–449. Households face uninsurable
unemployment risk with the employment chain (8.29)/(8.39), the budget (8.30), a borrowing limit,
and an income tax financing unemployment compensation. Proved here:

* Step 1 of Algorithm 8.4.1: employment follows (8.41) and converges geometrically to
  `L = p_ue/(1 + p_ue − p_ee)` (`eq_8_41_stationary`, `eq_8_41_converges`); with (8.39)
  `L = 1000/1087 ∈ (0.91996, 0.91997)` (`eq_8_39_employment`, reusing
  `HM.DifferenceEquations.employment_stationary`), and the expected duration of unemployment is
  `1/(1 − p_uu) = 2` (`fn22_duration`);
* the equilibrium conditions: Walras' law (8.37) follows from the budgets (8.30), the
  stationarity (8.38), the aggregates (8.36) and the government budget `T = B`
  (`eq_8_37_walras`); Step 7's tax rate `τ = (1 − L)b/(wL + rK)` balances the budget
  (`alg_8_4_1_step7`); damped updating (footnote 31) has the same fixed points (`damped_fixed_iff`);
* the initialisations of Step 2 and Step 4: the representative-agent capital
  `K = (α/(1/β − 1 + δ))^{1/(1−α)}L` (`alg_8_4_1_initial_K`, `alg_8_4_1_initial_K_value`:
  `247.56 < K < 247.66`), the calibration `b = w/4 ∈ (1.199, 1.2)` (`calibration_b_value`), and
  the perpetuity value `u(c)/(1 − β)` of constant consumption (`alg_8_4_1_initial_value`);
* the stationary rate: `β(1 + (1 − τ)r) < 1` in every stationary equilibrium with finite support
  (`example_8_4_1_beta_R_lt_one`, from `stationary_beta_R_lt_one`), so the reported equilibrium
  with `β(1 + (1 − τ)r) = 1.000016` (`example_8_4_1_printed_rate`) cannot be one; the replacement
  rate `ζ = b/((1 − τ)w) ∈ (25.57%, 25.58%)` (`replacement_rate_value`).

**Corrections.** p. 445: "the stationary interest rate is always larger" should read "smaller"
(the book's own p. 463 statement); `β(1 + (1 − τ)r) = 1.000016` is not round-off around an
equality but excluded by `example_8_4_1_beta_R_lt_one`. p. 447 writes `b = 1.299` for
`b = 1.199`. p. 439 says the representative household consists of "`L` employed workers and
`1 − L` employed workers": the latter are unemployed.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-! ### Step 1: stationary employment -/

/-- HM, (8.41), p. 439: `Lₜ = p_ue(1 − Lₜ₋₁) + p_ee Lₜ₋₁` has the fixed point
`L = p_ue/(1 + p_ue − p_ee)`. -/
theorem eq_8_41_stationary {pue pee : ℝ} (h : 1 + pue - pee ≠ 0) :
    pue * (1 - pue / (1 + pue - pee)) + pee * (pue / (1 + pue - pee)) =
      pue / (1 + pue - pee) := by
  field_simp
  ring

/-- HM, (8.41), p. 439: the deviation from `L` shrinks by `p_ee − p_ue` each period,
`Lₜ − L = (p_ee − p_ue)ᵗ(L₀ − L)`, so `Lₜ → L` when `|p_ee − p_ue| < 1`. -/
theorem eq_8_41_converges {pue pee : ℝ} (h : 1 + pue - pee ≠ 0) (hc : |pee - pue| < 1)
    (L : ℕ → ℝ) (hL : ∀ t, L (t + 1) = pue * (1 - L t) + pee * L t) :
    (∀ t, L t - pue / (1 + pue - pee) = (pee - pue) ^ t * (L 0 - pue / (1 + pue - pee))) ∧
      Tendsto L atTop (𝓝 (pue / (1 + pue - pee))) := by
  set Ls := pue / (1 + pue - pee) with hLs
  have hfix : pue * (1 - Ls) + pee * Ls = Ls := eq_8_41_stationary h
  have hgeo : ∀ t, L t - Ls = (pee - pue) ^ t * (L 0 - Ls) := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hL, pow_succ]
      linear_combination (pee - pue) * ih + hfix
  refine ⟨hgeo, ?_⟩
  have h0 : Tendsto (fun t => (pee - pue) ^ t * (L 0 - Ls)) atTop (𝓝 (0 * (L 0 - Ls))) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).mul_const _
  rw [zero_mul] at h0
  have := h0.const_add Ls
  rw [add_zero] at this
  refine this.congr fun t => ?_
  rw [← hgeo t]
  ring

/-- HM, (8.39), p. 436 and p. 439: with `p_ue = 0.5`, `p_ee = 0.9565`,
`L = 0.5/(1 + 0.5 − 0.9565) = 1000/1087 ∈ (0.91996, 0.91997)`, the second component of the
stationary distribution `(87/1087, 1000/1087)` of the chain (8.39) (states `u`, `e`). -/
theorem eq_8_39_employment :
    (0.5 : ℝ) / (1 + 0.5 - 0.9565) = 1000 / 1087 ∧ (0.91996 : ℝ) < 1000 / 1087 ∧
      (1000 / 1087 : ℝ) < 0.91997 ∧
      Matrix.vecMul ![87 / 1087, 1000 / 1087]
        (HM.DifferenceEquations.twoState (1 / 2) (435 / 10000)) =
        ![87 / 1087, 1000 / 1087] := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  exact HM.DifferenceEquations.employment_stationary.1

/-- HM, footnote 22, p. 436: an unemployment spell lasts `k + 1` periods with probability
`p_uuᵏ(1 − p_uu)`, so its expected length is `Σ(k + 1)p_uuᵏ(1 − p_uu) = 1/(1 − p_uu)`; with
`p_uu = 0.5` it is `2`. -/
theorem fn22_duration {puu : ℝ} (h0 : 0 ≤ puu) (h1 : puu < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * puu ^ k * (1 - puu)) (1 / (1 - puu)) ∧
      (1 : ℝ) / (1 - 0.5) = 2 := by
  refine ⟨?_, by norm_num⟩
  have hn : ‖puu‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one h0 h1)
  have h3 := h2.mul_right (1 - puu)
  have hne : (1 - puu) ≠ 0 := by linarith
  convert h3 using 1
  · funext k; ring
  · field_simp
    ring

/-! ### Equilibrium conditions -/

/-- HM, (8.37), p. 435 (Walras' law): with a finitely supported stationary distribution `f` on
`D` (employment `ε ∈ {u, e}` = `Bool`, `true` = employed), the budgets (8.30)
`a′ = (1 + (1 − τ)r)a + (1 − τ)w·1_e + b·1_u − c`, the aggregates (8.36)
`K = Σfa`, `L = Σf1_e`, `C = Σfc`, a balanced government budget `τ(wL + rK) = (1 − L)b`
(8.34), and factor payments exhausting output `wL + (r + δ)K = Y`, the goods market clears:
`Y + (1 − δ)K = C + K`. -/
theorem eq_8_37_walras {p : Bool → Bool → ℝ} {a' c : Bool × ℝ → ℝ} {D : Finset (Bool × ℝ)}
    {f : Bool × ℝ → ℝ} {τ r w b δ Y : ℝ} (hp1 : ∀ e, ∑ e', p e e' = 1)
    (hst : IsStationaryFin p a' D f) (hf1 : ∑ x ∈ D, f x = 1)
    (hbud : ∀ x ∈ D, a' x = (1 + (1 - τ) * r) * x.2 + (if x.1 then (1 - τ) * w else b) - c x)
    (hgov : τ * (w * (∑ x ∈ D, f x * (if x.1 then 1 else 0)) + r * ∑ x ∈ D, f x * x.2) =
      (1 - ∑ x ∈ D, f x * (if x.1 then 1 else 0)) * b)
    (hY : w * (∑ x ∈ D, f x * (if x.1 then 1 else 0)) + (r + δ) * ∑ x ∈ D, f x * x.2 = Y) :
    Y + (1 - δ) * ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * c x + ∑ x ∈ D, f x * x.2 := by
  have hKs : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * a' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have hinc : ∀ x ∈ D, f x * a' x = (1 + (1 - τ) * r) * (f x * x.2) +
      ((1 - τ) * w - b) * (f x * (if x.1 then 1 else 0)) + b * f x - f x * c x := fun x hx => by
    rw [hbud x hx]
    cases x.1 <;> simp <;> ring
  have hsum : ∑ x ∈ D, f x * a' x = (1 + (1 - τ) * r) * ∑ x ∈ D, f x * x.2 +
      ((1 - τ) * w - b) * ∑ x ∈ D, f x * (if x.1 then (1 : ℝ) else 0) + b -
      ∑ x ∈ D, f x * c x := by
    rw [sum_congr rfl hinc]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hf1, mul_one]
  rw [← hY]
  linear_combination (-1 : ℝ) * hKs + (-1 : ℝ) * hsum + hgov

/-- HM, Algorithm 8.4.1, Step 7, p. 438: given `(K, L, w, r)`, the tax rate
`τ = (1 − L)b/(wL + rK)` balances the government budget `T = τ(wL + rK) = (1 − L)b = B`. -/
theorem alg_8_4_1_step7 {L K w r b : ℝ} (h : w * L + r * K ≠ 0) :
    (1 - L) * b / (w * L + r * K) * (w * L + r * K) = (1 - L) * b :=
  div_mul_cancel₀ _ h

/-- HM, footnote 31, p. 448 (and the damping of §8.5.2, p. 462): the damped update
`x ↦ φT(x) + (1 − φ)x` has the same fixed points as `T` when `φ ≠ 0`. -/
theorem damped_fixed_iff {X : Type*} (T : X → ℝ) (x : X) (y : ℝ) {φ : ℝ} (hφ : φ ≠ 0) :
    φ * T x + (1 - φ) * y = y ↔ T x = y := by
  constructor
  · intro h
    have : φ * (T x - y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hφ
    · linarith
  · intro h; rw [h]; ring

/-- HM, p. 439: the initial capital stock of Algorithm 8.4.1 is the steady state of the
representative-agent economy: `1 = β(1 + r)` and `r = α(L/K)^{1−α} − δ` give
`K = (α/(1/β − 1 + δ))^{1/(1−α)}L`. -/
theorem alg_8_4_1_initial_K {α β δ K L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hK : 0 < K) (hL : 0 < L) (hr : 1 / β - 1 = α * (L / K) ^ (1 - α) - δ) :
    K = (α / (1 / β - 1 + δ)) ^ (1 / (1 - α)) * L := by
  rw [gp_steady_capital hα1 hK hL hr hα0]
  ring

/-- HM, p. 439, printed numbers: with `α = 0.36`, `β = 0.995`, `δ = 0.005` and
`L = 1000/1087`, `(α/(1/β − 1 + δ))^{1/(1−α)}L ∈ (247.56, 247.66)` (printed `247.62`). -/
theorem alg_8_4_1_initial_K_value :
    (247.56 : ℝ) < (0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ) * (1000 / 1087) ∧
    (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ) * (1000 / 1087) < 247.66 := by
  set y : ℝ := (0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ) with hy
  have hb : (0 : ℝ) < 0.36 / (1 / 0.995 - 1 + 0.005) := by norm_num
  have hy0 : 0 < y := Real.rpow_pos_of_pos hb _
  have hy16 : y ^ (16 : ℕ) = (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (25 : ℕ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  have hlo : 269.1 < y := by
    by_contra h
    have := pow_le_pow_left₀ hy0.le (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this
  have hhi : y < 269.2 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 16
    rw [hy16] at this
    norm_num at this
  constructor <;> nlinarith

/-- HM, p. 436, calibration: `b` is one fourth of the representative-agent wage
`w = (1 − α)(K/L)^α` with `K/L = (α/(1/β − 1 + δ))^{1/(1−α)}`; at the calibration
`b ∈ (1.199, 1.2)`, so the `b = 1.299` of p. 447 is a misprint for `1.199`. -/
theorem calibration_b_value :
    (1.199 : ℝ) < (1 - 0.36) * ((0.36 / (1 / 0.995 - 1 + 0.005)) ^ (1 / (1 - 0.36) : ℝ)) ^
      (0.36 : ℝ) / 4 ∧
    (1 - 0.36) * ((0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ)) ^
      (0.36 : ℝ) / 4 < 1.2 := by
  have hb : (0 : ℝ) < 0.36 / (1 / 0.995 - 1 + 0.005) := by norm_num
  set z : ℝ := ((0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (1 / (1 - 0.36) : ℝ)) ^ (0.36 : ℝ)
    with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hb _) _
  have hz16 : z ^ (16 : ℕ) = (0.36 / (1 / 0.995 - 1 + 0.005) : ℝ) ^ (9 : ℕ) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul hb.le]
    norm_num
  have hlo : 1199 / 160 < z := by
    by_contra h
    have := pow_le_pow_left₀ hz0.le (not_lt.1 h) 16
    rw [hz16] at this
    norm_num at this
  have hhi : z < 7.5 := by
    by_contra h
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 16
    rw [hz16] at this
    norm_num at this
  constructor <;> nlinarith

/-- HM, p. 440: the initial value function of Step 4 is the value of consuming `c` forever,
`Σβᵗu(c) = u(c)/(1 − β)`. -/
theorem alg_8_4_1_initial_value {β u : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * u) (1 / (1 - β) * u) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_right u
  rwa [one_div]

/-! ### The stationary interest rate -/

/-- HM, p. 445 corrected (p. 463): in Example 8.4.1 every stationary equilibrium with finitely
supported distribution has `β(1 + (1 − τ)r) < 1`: employment `true`, unemployment `false`,
net incomes `(1 − τ)w ≠ b`, budget (8.30), positive transition probabilities as in (8.39),
and the Euler inequality (8.31) for `u′`. -/
theorem example_8_4_1_beta_R_lt_one {p : Bool → Bool → ℝ} {a' c : Bool × ℝ → ℝ}
    {D : Finset (Bool × ℝ)} {f : Bool × ℝ → ℝ} {μ : ℝ → ℝ} {β τ r w b : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, a' x = (1 + (1 - τ) * r) * x.2 + (if x.1 then (1 - τ) * w else b) - c x)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * (1 + (1 - τ) * r) * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (hwb : (1 - τ) * w ≠ b) :
    β * (1 + (1 - τ) * r) < 1 :=
  stationary_beta_R_lt_one (y := fun e => if e then (1 - τ) * w else b) (κ := 1) hp hp1 hβ0 hβ1
    hf hD hst (fun x hx => by rw [hbud x hx]; ring) hc hμ hinj heul
    ⟨true, false, by simpa using hwb⟩

/-- HM, p. 445, printed numbers: `β = 0.995`, `τ = 1.724%` (`1 − τ = 0.98276`), `r = 0.513%`
give `β(1 + (1 − τ)r) > 1`, which `example_8_4_1_beta_R_lt_one` excludes; and
`1/(1 + (1 − τ)r) ∈ (0.99498, 0.99499)`. -/
theorem example_8_4_1_printed_rate :
    1 < (0.995 : ℝ) * (1 + 0.98276 * 0.00513) ∧
      (0.99498 : ℝ) < 1 / (1 + 0.98276 * 0.00513) ∧
      (1 : ℝ) / (1 + 0.98276 * 0.00513) < 0.99499 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- HM, p. 445, printed numbers: the replacement rate `ζ = b/((1 − τ)w)` with `b = 1.199`,
`1 − τ = 0.98276`, `w = 4.770` lies in `(25.57%, 25.58%)` (printed `25.58%`). -/
theorem replacement_rate_value :
    (0.2557 : ℝ) < 1.199 / (0.98276 * 4.770) ∧ (1.199 : ℝ) / (0.98276 * 4.770) < 0.2558 := by
  constructor <;> norm_num

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Discretisation of the distribution function (Algorithm 8.4.2)

Heer and Maußner (HM), §8.4.1, pp. 442–449. The distribution of agents over the grid
`a₀ < a₁ < ⋯ < aₙ` (indices from `0`) in employment state `ε` has masses `ψ(ε, i)`; the
policy `a′(ε, aᵢ) = σ(ε, i)` is a real number, not necessarily on the grid. Proved here:

* the generalised inverse of a nondecreasing policy: `invIdx σ n y` is the number of grid
  points whose next-period assets are `≤ y`; for monotone `σ` these points are exactly the first
  `invIdx` ones (`invIdx_filter`), so the next-period CDF of the employment-`ε` agents at `y` is
  the current CDF at the generalised inverse `a′^{−1}(ε, y) = a_{invIdx−1}` (`eq_8_42_inverse`,
  `cdfAt_grid`), even when `a′` is not invertible (p. 443, footnote 21);
* the operator (8.42): `F′(ε′, y) = Σ_ε π(ε′|ε) F(ε, a′^{−1}(ε, y))` is the CDF of the
  next-period distribution (`eq_8_42`), with the book's boundary conventions: `F = 0` if the
  inverse is below `a_min` (`invIdx_eq_zero`) and `F = ` the whole mass if it is above `a_max`
  (`invIdx_eq_top`); mass is preserved and the normalisation of p. 444 restores the ergodic
  masses (`eq_8_42_mass`, `cdf_normalize`);
* the uniform-within-cell formulas: the density `ΔF/Δa` integrates to `ΔF` and (8.43)
  `∫ a f = ½ΔF(a_j + a_{j−1})` (`eq_8_43_mass`, `eq_8_43`), and the capital formula (8.44) is the
  exact mean of the distribution with these cell densities and an atom `F(a₀)` at `a₀`
  (`eq_8_44`).

The book makes no convergence claim for Algorithm 8.4.2 (it reports that convergence is "rather
the exception than the rule", p. 445); none is formalised.
-/

namespace HM.StationaryDistributions

open Finset

/-! ### The generalised inverse of a monotone policy -/

/-- The generalised inverse index: the first index `i` with `i > n` or `σ(i) > y`. For
nondecreasing `σ`, `{i ≤ n : σ(i) ≤ y} = {0, …, invIdx − 1}` and the generalised inverse
`a′^{−1}(y) = max{aᵢ : σ(i) ≤ y}` of p. 443 is `a_{invIdx−1}`. -/
noncomputable def invIdx (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℕ := by
  classical
  exact Nat.find (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i)

theorem invIdx_spec (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    n < invIdx σ n y ∨ y < σ (invIdx σ n y) := by
  classical
  unfold invIdx
  convert Nat.find_spec (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i)

theorem lt_invIdx {σ : ℕ → ℝ} {n : ℕ} {y : ℝ} {i : ℕ} (hi : i < invIdx σ n y) :
    i ≤ n ∧ σ i ≤ y := by
  classical
  have h : ¬ (n < i ∨ y < σ i) := by
    unfold invIdx at hi
    convert Nat.find_min (⟨n + 1, Or.inl (Nat.lt_succ_self n)⟩ : ∃ i, n < i ∨ y < σ i) hi
  rw [not_or, not_lt, not_lt] at h
  exact h

theorem invIdx_le (σ : ℕ → ℝ) (n : ℕ) (y : ℝ) : invIdx σ n y ≤ n + 1 := by
  classical
  unfold invIdx
  exact Nat.find_min' _ (Or.inl (Nat.lt_succ_self n))

/-- For `σ` nondecreasing on `{0, …, n}`, the grid points whose next-period assets are `≤ y`
are exactly the first `invIdx σ n y`. -/
theorem invIdx_filter {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j) (y : ℝ) :
    (range (n + 1)).filter (fun i => σ i ≤ y) = range (invIdx σ n y) := by
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hy⟩
    by_contra h
    rw [not_lt] at h
    rcases invIdx_spec σ n y with h' | h'
    · omega
    · have := hσ _ _ h (by omega)
      linarith
  · intro hi
    have := lt_invIdx hi
    exact ⟨by omega, this.2⟩

/-- HM, (8.42), p. 443: for nondecreasing `a′(ε, ·)`, the mass of agents with next-period assets
`≤ y` is the current cumulative mass up to the generalised inverse:
`Σ_{i≤n, σ(i)≤y} ψᵢ = Σ_{i<invIdx} ψᵢ`. -/
theorem eq_8_42_inverse {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j)
    (ψ : ℕ → ℝ) (y : ℝ) :
    ∑ i ∈ range (n + 1), (if σ i ≤ y then ψ i else 0) = ∑ i ∈ range (invIdx σ n y), ψ i := by
  rw [← sum_filter, invIdx_filter hσ]

/-- HM, p. 444, boundary condition 1): if the inverse lies below `a_min` (`y < a′(a₀)`), the
next-period CDF is `0`. -/
theorem invIdx_eq_zero {σ : ℕ → ℝ} {n : ℕ} {y : ℝ} (h : y < σ 0) : invIdx σ n y = 0 := by
  by_contra h0
  have := (lt_invIdx (Nat.pos_of_ne_zero h0)).2
  linarith

/-- HM, p. 444, boundary condition 2): if the inverse lies above `a_max` (`a′(aₙ) ≤ y`), the
next-period CDF is the whole mass `Σ_{i≤n} ψᵢ`. -/
theorem invIdx_eq_top {σ : ℕ → ℝ} {n : ℕ} (hσ : ∀ i j, i ≤ j → j ≤ n → σ i ≤ σ j) {y : ℝ}
    (h : σ n ≤ y) : invIdx σ n y = n + 1 := by
  refine le_antisymm (invIdx_le σ n y) ?_
  by_contra hlt
  rw [not_le] at hlt
  rcases invIdx_spec σ n y with h' | h'
  · omega
  · have := hσ _ _ (by omega : invIdx σ n y ≤ n) le_rfl
    linarith

/-- The CDF of a grid distribution at a real argument: `F(x) = Σ_{aᵢ ≤ x} ψᵢ`. -/
noncomputable def cdfAt (a : ℕ → ℝ) (n : ℕ) (ψ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), if a i ≤ x then ψ i else 0

/-- On a strictly increasing grid, `F(a_j) = Σ_{i≤j} ψᵢ` (the `cdf` of
`DPExtensions.StationaryDistributions`); hence for `invIdx ≥ 1` the right side of
`eq_8_42_inverse` is `F(a′^{−1}(y))` with `a′^{−1}(y) = a_{invIdx−1}`. -/
theorem cdfAt_grid {a : ℕ → ℝ} (ha : StrictMono a) {n j : ℕ} (hj : j ≤ n) (ψ : ℕ → ℝ) :
    cdfAt a n ψ (a j) = DPExtensions.StationaryDistributions.cdf ψ j := by
  rw [cdfAt, DPExtensions.StationaryDistributions.cdf, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range, ha.le_iff_le]
  omega

/-- HM, (8.42), p. 443: the next-period CDF `F′(ε′, y) = Σ_ε π(ε′|ε) Σ_{i≤n, a′(ε,aᵢ)≤y} ψ(ε, i)`
(the push-forward of the current distribution) equals
`Σ_ε π(ε′|ε) F(ε, a′^{−1}(ε, y))` for nondecreasing policies. -/
theorem eq_8_42 {E : Type*} [Fintype E] (π : E → E → ℝ) {σ : E → ℕ → ℝ} {n : ℕ}
    (hσ : ∀ e i j, i ≤ j → j ≤ n → σ e i ≤ σ e j) (ψ : E → ℕ → ℝ) (e' : E) (y : ℝ) :
    ∑ e, π e e' * ∑ i ∈ range (n + 1), (if σ e i ≤ y then ψ e i else 0) =
      ∑ e, π e e' * ∑ i ∈ range (invIdx (σ e) n y), ψ e i := by
  refine sum_congr rfl fun e _ => ?_
  rw [eq_8_42_inverse (hσ e)]

/-- HM, p. 444: above the largest next-period asset level, (8.42) returns the masses
`Σ_ε π(ε′|ε)g(ε)`, which is `g(ε′)` when `g` is the ergodic distribution of `π`. -/
theorem eq_8_42_mass {E : Type*} [Fintype E] (π : E → E → ℝ) {σ : E → ℕ → ℝ} {n : ℕ}
    (hσ : ∀ e i j, i ≤ j → j ≤ n → σ e i ≤ σ e j) (ψ : E → ℕ → ℝ) (g : E → ℝ)
    (hg : ∀ e, ∑ i ∈ range (n + 1), ψ e i = g e) (hstat : ∀ e', ∑ e, π e e' * g e = g e')
    (e' : E) {y : ℝ} (hy : ∀ e, σ e n ≤ y) :
    ∑ e, π e e' * ∑ i ∈ range (n + 1), (if σ e i ≤ y then ψ e i else 0) = g e' := by
  rw [eq_8_42 π hσ]
  simp only [invIdx_eq_top (hσ _) (hy _), hg]
  rw [← hstat e']

/-- HM, p. 444: the normalisation `F(ε, ·) ↦ g(ε)/F(ε, a_max) · F(ε, ·)` restores the ergodic
mass `g(ε)` at `a_max`. -/
theorem cdf_normalize {Fmax g : ℝ} (h : Fmax ≠ 0) : g / Fmax * Fmax = g :=
  div_mul_cancel₀ g h

/-! ### Uniform density within cells: (8.43)–(8.44) -/

/-- HM, p. 448: the uniform density `ΔF/(a_j − a_{j−1})` on `[a_{j−1}, a_j]` integrates to
`ΔF`. -/
theorem eq_8_43_mass {lo hi Δ : ℝ} (h : lo ≠ hi) : ∫ _ in lo..hi, Δ / (hi - lo) = Δ := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have : hi - lo ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp

/-- HM, (8.43), p. 444: `∫_{a_{j−1}}^{a_j} a · ΔF/(a_j − a_{j−1}) da = ½ΔF(a_j + a_{j−1})`. -/
theorem eq_8_43 {lo hi Δ : ℝ} (h : lo ≠ hi) :
    ∫ x in lo..hi, x * (Δ / (hi - lo)) = Δ * (hi + lo) / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]
  have : hi - lo ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  field_simp
  ring

/-- HM, (8.44), p. 445: the capital formula
`Σ_{j=1}^{m}(F(a_j) − F(a_{j−1}))(a_j + a_{j−1})/2 + F(a₀)a₀` is the exact mean of the
distribution with an atom `F(a₀)` at `a₀` and uniform densities on the cells. -/
theorem eq_8_44 {a F : ℕ → ℝ} (ha : StrictMono a) (m : ℕ) :
    ∑ j ∈ range m, (∫ x in a j..a (j + 1), x * ((F (j + 1) - F j) / (a (j + 1) - a j))) +
        F 0 * a 0 =
      ∑ j ∈ range m, (F (j + 1) - F j) * (a (j + 1) + a j) / 2 + F 0 * a 0 := by
  rw [add_left_inj]
  exact Finset.sum_congr rfl fun j _ => eq_8_43 (ha (Nat.lt_add_one j)).ne

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Discretisation of the density function (Algorithm 8.4.3)

Heer and Maußner (HM), §8.4.2, pp. 449–451. Next-period assets `a′(ε, aᵢ)` between the grid
points `a_j ≤ a′ ≤ a_{j+1}` are replaced by the two-point lottery that puts probability
`(a_{j+1} − a′)/(a_{j+1} − a_j)` on `a_j` and `(a′ − a_j)/(a_{j+1} − a_j)` on `a_{j+1}`
(indices from `0`, grid `a₀ < ⋯ < a_{n+1}`, cells `j ≤ n`). Proved here:

* every `a′ ∈ [a₀, a_{n+1}]` lies in a cell (`exists_cell`); the lottery weights are
  nonnegative, sum to one and preserve the mean, `Σ_k a_k w_k = a′` (`lottery_nonneg`,
  `lottery_sum_one`, `lottery_mean`); at a grid point the two adjacent cells give the same
  lottery (`lottery_cell_indep`);
* the Step 3 update is `f_{i+1} = f_i Q` for the transition matrix
  `Q((ε, i), (ε′, k)) = π(ε′|ε) w_k(a′(ε, aᵢ))` on the `2(n + 2)` states (`alg_8_4_3_step3`);
  `Q` is row-stochastic (`lotteryKernel_stochastic`), the update preserves mass
  (`alg_8_4_3_mass`) and aggregate capital: the mean of `f_{i+1}` is `Σf_i a′`, the mean of the
  next-period assets chosen (`alg_8_4_3_mean`);
* a stationary discrete density exists (`alg_8_4_3_exists_stationary`, from Miao's
  `mc_exists_stationary`), and if some power of `Q` is positive the iteration converges to the
  unique one from every initial density (`alg_8_4_3_converges`, from
  `HM.DifferenceEquations.markov_ergodic`). The book states no convergence claim.
-/

namespace HM.StationaryDistributions

open Finset Matrix

/-! ### The two-point lottery -/

/-- HM, p. 449: the lottery weight on grid index `k` for next-period assets `x` in the cell
`[a_j, a_{j+1}]`. -/
noncomputable def lotteryWeight (a : ℕ → ℝ) (j : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (if k = j then (a (j + 1) - x) / (a (j + 1) - a j) else 0) +
    (if k = j + 1 then (x - a j) / (a (j + 1) - a j) else 0)

/-- Every `x ∈ [a₀, a_{n+1}]` lies in some cell `[a_j, a_{j+1}]` with `j ≤ n`. -/
theorem exists_cell (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (h0 : a 0 ≤ x) (h1 : x ≤ a (n + 1)) :
    ∃ j ≤ n, a j ≤ x ∧ x ≤ a (j + 1) := by
  classical
  have hex : ∃ j, x ≤ a (j + 1) := ⟨n, h1⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h1, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hz
  · rw [hz]; exact h0
  · have := Nat.find_min hex (Nat.sub_lt hz one_pos)
    rw [not_le, show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact this.le

/-- The lottery weights are nonnegative for `x` in the cell. -/
theorem lottery_nonneg {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j < a (j + 1)) (h0 : a j ≤ x)
    (h1 : x ≤ a (j + 1)) (k : ℕ) : 0 ≤ lotteryWeight a j x k := by
  have hd : 0 < a (j + 1) - a j := by linarith
  unfold lotteryWeight
  apply add_nonneg <;> split_ifs <;>
    first | exact le_rfl | exact div_nonneg (by linarith) hd.le

/-- HM, p. 449: the two probabilities sum to one: `Σ_{k ≤ m} w_k = 1` for `j + 1 ≤ m`. -/
theorem lottery_sum_one {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j ≠ a (j + 1)) {m : ℕ}
    (hm : j + 1 < m) : ∑ k ∈ range m, lotteryWeight a j x k = 1 := by
  have hd : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [lotteryWeight, sum_add_distrib, sum_ite_eq', mem_range,
    show j < m by omega, hm, ↓reduceIte]
  field_simp
  ring

/-- HM, p. 449: the lottery preserves the mean: `Σ_k a_k w_k = x`. -/
theorem lottery_mean {a : ℕ → ℝ} {j : ℕ} {x : ℝ} (ha : a j ≠ a (j + 1)) {m : ℕ}
    (hm : j + 1 < m) : ∑ k ∈ range m, a k * lotteryWeight a j x k = x := by
  have hd : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  simp only [lotteryWeight, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [sum_ite_eq' (range m) j, sum_ite_eq' (range m) (j + 1)]
  simp only [mem_range, show j < m by omega, hm, ↓reduceIte]
  field_simp
  ring

/-- At a grid point `x = a_{j+1}` the cells `j` and `j + 1` give the same lottery (all mass on
`a_{j+1}`), so the algorithm does not depend on the choice of cell. -/
theorem lottery_cell_indep {a : ℕ → ℝ} (ha : StrictMono a) (j k : ℕ) :
    lotteryWeight a j (a (j + 1)) k = lotteryWeight a (j + 1) (a (j + 1)) k := by
  have h1 : a (j + 1) - a j ≠ 0 := sub_ne_zero.2 (ha (Nat.lt_add_one j)).ne'
  have h2 : a (j + 1 + 1) - a (j + 1) ≠ 0 := sub_ne_zero.2 (ha (Nat.lt_add_one (j + 1))).ne'
  unfold lotteryWeight
  by_cases hk : k = j
  · subst hk; simp
  · by_cases hk1 : k = j + 1
    · subst hk1; simp [h1, h2]
    · by_cases hk2 : k = j + 1 + 1
      · subst hk2; simp
      · simp [hk, hk1, hk2]

/-! ### The transition matrix of Algorithm 8.4.3 -/

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- HM, Algorithm 8.4.3, Step 3, p. 450: the transition matrix on states `(ε, i)`,
`Q((ε, i), (ε′, k)) = π(ε′|ε) w_k(a′(ε, aᵢ))`, with `J(ε, i)` the cell of `a′(ε, aᵢ)`. -/
noncomputable def lotteryKernel (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ) :
    Matrix (E × Fin (n + 2)) (E × Fin (n + 2)) ℝ :=
  fun x z => π x.1 z.1 * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) z.2

omit [DecidableEq E] in
/-- Row sums of the lottery kernel: `Σ_{(ε′, k)} Q((ε, i), (ε′, k)) = Σ_{ε′} π(ε′|ε)`. -/
theorem lotteryKernel_row (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ)
    (x : E × Fin (n + 2)) (g : ℕ → ℝ) :
    ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z * g z.2 =
      ∑ e', π x.1 e' * ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * g k := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e' _ => ?_
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun k => π x.1 e' * (lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * g k))]
  refine sum_congr rfl fun k _ => ?_
  simp only [lotteryKernel]
  ring

omit [DecidableEq E] in
/-- Row sums of the lottery kernel: `Σ_{(ε′, k)} Q((ε, i), (ε′, k)) = Σ_{ε′} π(ε′|ε)` when
`a′(ε, aᵢ)` lies in a cell `j ≤ n`. -/
theorem lotteryKernel_rowsum {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (x : E × Fin (n + 2)) : ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z = 1 := by
  have hs : ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k = 1 :=
    lottery_sum_one (ha (Nat.lt_add_one _)).ne (by have := hJ x.1 x.2; omega)
  rw [Fintype.sum_prod_type]
  have e : ∀ e', ∑ k : Fin (n + 2), lotteryKernel π a σ J x (e', k) = π x.1 e' := fun e' => by
    rw [← mul_one (π x.1 e'), ← hs, mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun k => π x.1 e' * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k)]
    rfl
  simp only [e, hπ1]

/-- HM, Algorithm 8.4.3: the lottery kernel is row-stochastic when `π` is and every
`a′(ε, aᵢ)` lies in its cell. -/
theorem lotteryKernel_stochastic {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1)) :
    lotteryKernel π a σ J ∈ rowStochastic ℝ (E × Fin (n + 2)) := by
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun x z => mul_nonneg (hπ0 _ _) (lottery_nonneg (ha (Nat.lt_add_one _))
    (hcell x.1 x.2).1 (hcell x.1 x.2).2 _), lotteryKernel_rowsum hπ1 ha hJ⟩

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3, Step 3, p. 450: the two sums of Step 3 are the entries of `f_iQ`:
`f_{i+1}(ε′, a_k) = Σ_{(ε, a)} π(ε′|ε) w_k(a′(ε, a)) f_i(ε, a)`. -/
theorem alg_8_4_3_step3 (π : E → E → ℝ) (a : ℕ → ℝ) (σ : E → ℕ → ℝ) (J : E → ℕ → ℕ)
    (f : E × Fin (n + 2) → ℝ) (z : E × Fin (n + 2)) :
    (f ᵥ* lotteryKernel π a σ J) z =
      ∑ x, π x.1 z.1 * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) z.2 * f x := by
  simp only [vecMul, dotProduct, lotteryKernel]
  exact sum_congr rfl fun x _ => by ring

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3: the update preserves total mass. -/
theorem alg_8_4_3_mass {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (f : E × Fin (n + 2) → ℝ) :
    ∑ z, (f ᵥ* lotteryKernel π a σ J) z = ∑ x, f x := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum, lotteryKernel_rowsum hπ1 ha hJ, mul_one]

omit [DecidableEq E] in
/-- HM, §8.4.2, p. 450: the lottery update preserves aggregate capital: the mean of `f_{i+1}`
is `Σ f_i(ε, aᵢ) a′(ε, aᵢ)` (so both discretisation methods target `∫a′ dF`). -/
theorem alg_8_4_3_mean {π : E → E → ℝ} (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ}
    (ha : StrictMono a) {σ : E → ℕ → ℝ} {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (f : E × Fin (n + 2) → ℝ) :
    ∑ z, (f ᵥ* lotteryKernel π a σ J) z * a z.2 = ∑ x, f x * σ x.1 x.2 := by
  simp only [vecMul, dotProduct, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e : ∑ z : E × Fin (n + 2), f x * lotteryKernel π a σ J x z * a z.2 =
      f x * ∑ z : E × Fin (n + 2), lotteryKernel π a σ J x z * a z.2 := by
    rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  rw [e, lotteryKernel_row π a σ J x a]
  have hs : ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * a k =
      σ x.1 x.2 := by
    calc ∑ k ∈ range (n + 2), lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k * a k
        = ∑ k ∈ range (n + 2), a k * lotteryWeight a (J x.1 x.2) (σ x.1 x.2) k :=
          sum_congr rfl fun k _ => mul_comm _ _
      _ = σ x.1 x.2 := lottery_mean (ha (Nat.lt_add_one (J x.1 x.2))).ne
          (by have := hJ x.1 x.2; omega)
  simp only [hs, ← sum_mul, hπ1, one_mul]

omit [DecidableEq E] in
/-- HM, Algorithm 8.4.3, Step 4, p. 450: a stationary discrete density exists. -/
theorem alg_8_4_3_exists_stationary [Nonempty E] {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1)) :
    ∃ f, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel (n := n) π a σ J) f := by
  classical
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨f, hf, -⟩ := Miao.MarkovProcesses.mc_exists_stationary
    (lotteryKernel_stochastic hπ0 hπ1 ha hJ hcell) (e, 0)
  exact ⟨f, hf⟩

/-- HM, Algorithm 8.4.3, Step 4: if some power of the lottery kernel is positive, the
stationary density is unique and the iteration `f_{i+1} = f_iQ` converges to it from every
initial density (`HM.DifferenceEquations.markov_ergodic`). -/
theorem alg_8_4_3_converges [Nonempty E] {π : E → E → ℝ} (hπ0 : ∀ e e', 0 ≤ π e e')
    (hπ1 : ∀ e, ∑ e', π e e' = 1) {a : ℕ → ℝ} (ha : StrictMono a) {σ : E → ℕ → ℝ}
    {J : E → ℕ → ℕ} (hJ : ∀ e (i : Fin (n + 2)), J e i ≤ n)
    (hcell : ∀ e (i : Fin (n + 2)), a (J e i) ≤ σ e i ∧ σ e i ≤ a (J e i + 1))
    (hk : ∃ k, 0 < k ∧ ∀ x z, 0 < (lotteryKernel (n := n) π a σ J ^ k) x z) :
    ∃ f, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel (n := n) π a σ J) f ∧
      (∀ g, Miao.MarkovProcesses.mc_IsStationary (lotteryKernel π a σ J) g → g = f) ∧
      ∀ f₀ : E × Fin (n + 2) → ℝ, ∑ x, f₀ x = 1 →
        Filter.Tendsto (fun t : ℕ => f₀ ᵥ* (lotteryKernel π a σ J ^ t)) Filter.atTop
          (nhds f) := by
  obtain ⟨f, h1, -, h3, h4⟩ := HM.DifferenceEquations.markov_ergodic _
    (lotteryKernel_stochastic hπ0 hπ1 ha hJ hcell) hk
  exact ⟨f, h1, h3, h4⟩

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Function approximation by an exponential family (Algorithm 8.4.5)

Heer and Maußner (HM), §8.4.4, pp. 453–456. The wealth distribution is approximated by
`F(ε, a) = ρ₀ ∫_{−∞}^{a} exp(ρ₁x + ⋯ + ρₙxⁿ) dx` (8.45), and the coefficients are found from
the first `n` moments (8.46). The book computes the integrals by Gauss–Chebyshev quadrature
(p. 455), i.e. on finitely many nodes `x_k` with positive weights `w_k`; this is the setting
here: `p_θ(k) = w_k exp(Σᵢθᵢxₖ^{i+1})/Z(θ)`. Proved here:

* Gibbs' inequality and its equality case (`gibbs_le`, `gibbs_eq`);
* "for the exponential family, the first `n` moments capture the same information as the
  `n + 1` coefficients" (p. 454): two members with the same moments `Σp T` of the statistics are
  the same distribution (`expFamily_moments_inj`); with at least `n + 1` distinct nodes the
  distribution determines `θ` (`expFamily_coeff_inj`, a root count of a degree-`n` polynomial),
  and `ρ₀` is then fixed by the mass (8.46a); hence equal moments give equal coefficients
  (`moments_determine_coefficients`).
* the initialisation of p. 455, `ρ₁ = ρ₂ = 0`, `ρ₀ = 1/(a_max − a_min)`, does not fit (8.46a),
  whose integral runs from `−∞`: a nonzero constant is not integrable on `(−∞, a_max]`
  (`eq_8_46a_divergent`); it is the uniform density on `[a_min, a_max]`
  (`uniform_init_mass`).

The book makes no convergence claim for Algorithm 8.4.5; none is formalised.
-/

namespace HM.StationaryDistributions

open Finset Real Polynomial

variable {ι : Type*} [Fintype ι]

/-- Gibbs' inequality: for positive `p`, `q` with `Σp = Σq`,
`Σ pₖ log(qₖ/pₖ) ≤ 0`. -/
theorem gibbs_le {p q : ι → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hs : ∑ k, p k = ∑ k, q k) : ∑ k, p k * Real.log (q k / p k) ≤ 0 := by
  have h : ∀ k, p k * Real.log (q k / p k) ≤ q k - p k := fun k => by
    have := Real.log_le_sub_one_of_pos (div_pos (hq k) (hp k))
    have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
    nlinarith [hp k]
  calc ∑ k, p k * Real.log (q k / p k) ≤ ∑ k, (q k - p k) := sum_le_sum fun k _ => h k
    _ = 0 := by rw [sum_sub_distrib, hs, sub_self]

/-- Equality in Gibbs' inequality forces `p = q`. -/
theorem gibbs_eq {p q : ι → ℝ} (hp : ∀ k, 0 < p k) (hq : ∀ k, 0 < q k)
    (hs : ∑ k, p k = ∑ k, q k) (h0 : ∑ k, p k * Real.log (q k / p k) = 0) : p = q := by
  have hterm : ∀ k, 0 ≤ (q k - p k) - p k * Real.log (q k / p k) := fun k => by
    have := Real.log_le_sub_one_of_pos (div_pos (hq k) (hp k))
    have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
    nlinarith [hp k]
  have hsum : ∑ k, ((q k - p k) - p k * Real.log (q k / p k)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, hs, h0]; ring
  funext k
  have hk := (sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hsum k (mem_univ k)
  by_contra hne
  have hne' : q k / p k ≠ 1 := fun h => hne ((div_eq_one_iff_eq (hp k).ne').1 h).symm
  have := Real.log_lt_sub_one_of_pos (div_pos (hq k) (hp k)) hne'
  have e : p k * (q k / p k - 1) = q k - p k := by field_simp [(hp k).ne']
  nlinarith [hp k]

/-- HM, (8.45), p. 453, on quadrature nodes: the exponential-family weights
`p_θ(k) = w_k exp(Σᵢ θᵢ Tₖᵢ)/Z(θ)` with statistics `Tₖᵢ` (moments: `Tₖᵢ = xₖ^{i+1}`). -/
noncomputable def expFamily {n : ℕ} (w : ι → ℝ) (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) (k : ι) :
    ℝ :=
  w k * Real.exp (∑ i, θ i * T k i) / ∑ j, w j * Real.exp (∑ i, θ i * T j i)

theorem expFamily_pos [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) (k : ι) : 0 < expFamily w T θ k := by
  have hZ : 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) :=
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  exact div_pos (mul_pos (hw k) (Real.exp_pos _)) hZ

theorem expFamily_sum [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ : Fin n → ℝ) : ∑ k, expFamily w T θ k = 1 := by
  have hZ : 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) :=
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  simp only [expFamily, ← sum_div]
  exact div_self hZ.ne'

/-- The log-likelihood ratio of two members is affine in the statistics:
`log(p_{θ'}(k)/p_θ(k)) = Σᵢ(θ'ᵢ − θᵢ)Tₖᵢ + log Z(θ) − log Z(θ')`. -/
theorem expFamily_log_ratio [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) (θ θ' : Fin n → ℝ) (k : ι) :
    Real.log (expFamily w T θ' k / expFamily w T θ k) =
      ∑ i, (θ' i - θ i) * T k i + (Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
        Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))) := by
  have hZ : ∀ θ : Fin n → ℝ, 0 < ∑ j, w j * Real.exp (∑ i, θ i * T j i) := fun θ =>
    sum_pos (fun j _ => mul_pos (hw j) (Real.exp_pos _)) univ_nonempty
  have hwk := hw k
  rw [expFamily, expFamily, Real.log_div (by have := hZ θ'; positivity)
    (by have := hZ θ; positivity), Real.log_div (by positivity) (hZ θ').ne',
    Real.log_div (by positivity) (hZ θ).ne', Real.log_mul hwk.ne' (Real.exp_pos _).ne',
    Real.log_mul hwk.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  simp only [sub_mul, sum_sub_distrib]
  ring

/-- HM, p. 454: **for the exponential family, the moments determine the distribution**: if
`p_θ` and `p_{θ'}` have the same expectations of every statistic `Tᵢ`, they are equal. -/
theorem expFamily_moments_inj [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    (T : ι → Fin n → ℝ) {θ θ' : Fin n → ℝ}
    (hm : ∀ i, ∑ k, expFamily w T θ k * T k i = ∑ k, expFamily w T θ' k * T k i) :
    expFamily w T θ = expFamily w T θ' := by
  set p := expFamily w T θ with hpdef
  set q := expFamily w T θ' with hqdef
  have hp := expFamily_pos hw T θ
  have hq := expFamily_pos hw T θ'
  have hs : ∑ k, p k = ∑ k, q k := by rw [expFamily_sum hw, expFamily_sum hw]
  set c := Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
    Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))
  have hl : ∀ k, Real.log (q k / p k) = ∑ i, (θ' i - θ i) * T k i + c := fun k =>
    expFamily_log_ratio hw T θ θ' k
  have hl' : ∀ k, Real.log (p k / q k) = -(∑ i, (θ' i - θ i) * T k i + c) := fun k => by
    rw [← hl k, ← Real.log_inv, inv_div]
  have hlin : ∑ k, p k * (∑ i, (θ' i - θ i) * T k i) =
      ∑ k, q k * (∑ i, (θ' i - θ i) * T k i) := by
    simp only [mul_sum]
    rw [sum_comm, sum_comm (f := fun k i => q k * ((θ' i - θ i) * T k i))]
    refine sum_congr rfl fun i _ => ?_
    have := hm i
    calc ∑ k, p k * ((θ' i - θ i) * T k i) = (θ' i - θ i) * ∑ k, p k * T k i := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ = (θ' i - θ i) * ∑ k, q k * T k i := by rw [this]
      _ = ∑ k, q k * ((θ' i - θ i) * T k i) := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  have h1 := gibbs_le hp hq hs
  have h2 := gibbs_le hq hp hs.symm
  have hsum : ∑ k, p k * Real.log (q k / p k) + ∑ k, q k * Real.log (p k / q k) = 0 := by
    simp only [hl, hl', mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, ← sum_mul, hs]
    rw [hlin]; ring
  exact gibbs_eq hp hq hs (by linarith)

/-- HM, p. 454: with at least `n + 1` distinct nodes and moment statistics `Tₖᵢ = xₖ^{i+1}`,
the distribution determines the coefficients `θ = (ρ₁, …, ρₙ)`. -/
theorem expFamily_coeff_inj [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k) {x : ι → ℝ}
    (hx : Function.Injective x) (hN : n < Fintype.card ι) {θ θ' : Fin n → ℝ}
    (h : expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ =
      expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ') : θ = θ' := by
  set T : ι → Fin n → ℝ := fun k i => x k ^ ((i : ℕ) + 1) with hT
  set c := Real.log (∑ j, w j * Real.exp (∑ i, θ i * T j i)) -
    Real.log (∑ j, w j * Real.exp (∑ i, θ' i * T j i))
  have hroot : ∀ k, ∑ i, (θ' i - θ i) * T k i + c = 0 := fun k => by
    rw [← expFamily_log_ratio hw T θ θ' k, h, div_self (expFamily_pos hw T θ' k).ne',
      Real.log_one]
  set P : ℝ[X] := ∑ i : Fin n, C (θ' i - θ i) * X ^ ((i : ℕ) + 1) + C c with hP
  have hdeg : P.natDegree ≤ n := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hP0 : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx (fun k => ?_) (by omega)
    rw [← hroot k, hP, eval_add, eval_finsetSum, eval_C]
    simp only [eval_mul, eval_C, eval_pow, eval_X, hT]
  funext j
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff ((j : ℕ) + 1)) hP0
  simp only [hP, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_C, coeff_zero,
    Nat.succ_ne_zero, ↓reduceIte, add_zero] at hc
  rw [sum_eq_single j (fun i _ hij => by
    have : ((j : ℕ) + 1) ≠ (i : ℕ) + 1 := fun h => hij (Fin.ext (by omega))
    exact ite_eq_right_of_eq_false _ _ (eq_false this)) (by simp)] at hc
  simp only [↓reduceIte] at hc
  linarith

/-- HM, p. 454: **the first `n` moments determine the `n` exponents** (and `ρ₀` is then
fixed by the mass (8.46a)): on at least `n + 1` distinct nodes, equal moments
`Σₖ p(k)xₖ^{i+1}`, `i < n`, give equal coefficients. -/
theorem moments_determine_coefficients [Nonempty ι] {n : ℕ} {w : ι → ℝ} (hw : ∀ k, 0 < w k)
    {x : ι → ℝ} (hx : Function.Injective x) (hN : n < Fintype.card ι) {θ θ' : Fin n → ℝ}
    (hm : ∀ i : Fin n,
      ∑ k, expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ k * x k ^ ((i : ℕ) + 1) =
        ∑ k, expFamily w (fun k i => x k ^ ((i : ℕ) + 1)) θ' k * x k ^ ((i : ℕ) + 1)) :
    θ = θ' :=
  expFamily_coeff_inj hw hx hN (expFamily_moments_inj hw _ hm)

/-- HM, (8.46a), p. 454 and p. 455: with `ρ₁ = ρ₂ = 0` and `ρ₀ ≠ 0` the integrand of (8.46a)
is the constant `ρ₀`, which is not integrable on `(−∞, a_max]`: the initialisation
`ρ₀ = 1/(a_max − a_min)` is inconsistent with integrals from `−∞`. -/
theorem eq_8_46a_divergent {ρ₀ amax : ℝ} (h : ρ₀ ≠ 0) :
    ¬ MeasureTheory.IntegrableOn (fun _ : ℝ => ρ₀) (Set.Iic amax) := by
  rw [MeasureTheory.integrableOn_const_iff]
  simp [h, Real.volume_Iic]

/-- HM, p. 455: the initialisation `ρ₀ = 1/(a_max − a_min)` is the uniform density on
`[a_min, a_max]`, whose mass is one. -/
theorem uniform_init_mass {amin amax : ℝ} (h : amin < amax) :
    (amax - amin) * (1 / (amax - amin)) = 1 := by
  have : amax - amin ≠ 0 := by linarith
  field_simp

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The risk-free rate in Huggett's exchange economy

Heer and Maußner (HM), §8.5, pp. 456–463. Agents receive endowments `e ∈ {e_h, e_l}` following
a Markov chain with positive transition probabilities, trade one-period credit at price `q`
(`r = 1/q − 1`) subject to the limit `a′ ≥ ā`, and have CRRA utility. Proved here:

* the budget (8.49) `c + qa′ = a + e` as `a′ = R(a + e − c)`, `R = 1/q = 1 + r`
  (`eq_8_49_budget`);
* Walras' law for the exchange economy: asset-market clearing (8.51b), stationarity (8.52)
  and the budgets give goods-market clearing (8.51a) (`eq_8_51a_of_8_51b`);
* the risk-free rate is strictly below the time-preference rate in every stationary
  equilibrium with finitely supported distribution, `r < (1 − β)/β` (p. 463,
  `huggett_rate_lt_time_preference`, from `stationary_beta_R_lt_one`);
* the credit-limit comparative statics of Table 8.2 and Problem 8.4: if aggregate asset demand
  `A(r, ā)` is strictly increasing in `r` and nondecreasing in `ā`, the market-clearing rate is
  lower under a stricter limit (`huggett_rate_mono_limit`; the monotonicity of `A` is not
  proved in the book);
* the secant update (8.53) is the secant step (15.11) on `r ↦ A(r)` (`eq_8_53`), with local
  superlinear convergence from `HM.NonlinearEquations.eq_15_11_converges`
  (`eq_8_53_converges`);
* calibration arithmetic: the unemployment rate `0.075/0.575 ∈ (13.04%, 13.05%)`, annual
  endowment `∈ (5.29, 5.30)`, `β⁶ ∈ (0.95999, 0.96001)`, `(1 − β)/β ∈ (0.6826%, 0.6827%)`, the
  annual rate `1.006826⁶ − 1 ∈ (4.16%, 4.17%)` (`huggett_calibration`), and the prices
  `p = (1 + r)^{−1/6}` of Table 8.2 (`table_8_2_prices`).

**Corrections (numerical).** In Table 8.2 the price for `r = 1.18%` is `(1.0118)^{−1/6} ∈
(0.9980, 0.9981)`, not the printed `0.9983`, which corresponds to `r ∈ (1.02%, 1.03%)`; for
`r = 3.08%` the price `(1.0308)^{−1/6} ∈ (0.99495, 0.99500)` rounds to `0.9950`, not `0.9949`.
-/

namespace HM.StationaryDistributions

open Finset Filter Topology

/-- HM, (8.49), p. 458: the budget `c + qa′ = a + e` is `a′ = R(a + e − c)` with
`R = 1/q = 1 + r`, `r = 1/q − 1`. -/
theorem eq_8_49_budget {q a e c a' : ℝ} (hq : q ≠ 0) (h : c + a' * q = a + e) :
    a' = (1 + (1 / q - 1)) * (a + e - c) := by
  field_simp
  linarith

/-- HM, (8.51), p. 458 (Walras' law): with a finitely supported stationary distribution (8.52),
the budgets `c = a + e − qa′`, and asset-market clearing `Σ f a′ = 0` (8.51b), the goods market
clears: `Σ f c = Σ f e` (8.51a). -/
theorem eq_8_51a_of_8_51b {E : Type*} [Fintype E] {p : E → E → ℝ} {a' c : E × ℝ → ℝ}
    {e : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {q : ℝ} (hp1 : ∀ e, ∑ e', p e e' = 1)
    (hst : IsStationaryFin p a' D f) (hbud : ∀ x ∈ D, c x = x.2 + e x.1 - q * a' x)
    (hclear : ∑ x ∈ D, f x * a' x = 0) :
    ∑ x ∈ D, f x * c x = ∑ x ∈ D, f x * e x.1 := by
  have hK : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * a' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have e1 : ∀ x ∈ D, f x * c x = f x * x.2 + f x * e x.1 - q * (f x * a' x) := fun x hx => by
    rw [hbud x hx]; ring
  rw [sum_congr rfl e1, sum_sub_distrib, sum_add_distrib, ← mul_sum, hK, hclear]
  ring

/-- HM, p. 463: **in Huggett's economy the risk-free rate is strictly below the
time-preference rate**, `r = 1/q − 1 < (1 − β)/β`, in every stationary equilibrium with
finitely supported distribution: positive transition probabilities, `e_h ≠ e_l`, budgets
`a′ = (a + e − c)/q`, and the Euler inequality `u′(c) ≥ (β/q) E u′(c′)`. -/
theorem huggett_rate_lt_time_preference {E : Type*} [Fintype E] {p : E → E → ℝ}
    {a' c : E × ℝ → ℝ} {e : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {μ : ℝ → ℝ} {β q : ℝ}
    (hp : ∀ e e', 0 < p e e') (hp1 : ∀ e, ∑ e', p e e' = 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 0 < q) (hf : ∀ x ∈ D, 0 < f x) (hD : D.Nonempty) (hst : IsStationaryFin p a' D f)
    (hbud : ∀ x ∈ D, c x + q * a' x = x.2 + e x.1)
    (hc : ∀ x ∈ D, 0 < c x) (hμ : ∀ x, 0 < x → 0 < μ x) (hinj : Set.InjOn μ (Set.Ioi 0))
    (heul : ∀ x ∈ D, β * (1 / q) * ∑ e', p x.1 e' * μ (c (e', a' x)) ≤ μ (c x))
    (he : ∃ e₁ e₂, e e₁ ≠ e e₂) :
    1 / q - 1 < (1 - β) / β := by
  have h := stationary_beta_R_lt_one (y := fun ε => e ε / q) (κ := 1 / q) hp hp1 hβ0 hβ1 hf hD
    hst (fun x hx => by
      have := hbud x hx
      field_simp
      linarith) hc hμ hinj heul (by
      obtain ⟨e₁, e₂, hne⟩ := he
      exact ⟨e₁, e₂, fun h => hne (by field_simp at h; exact h)⟩)
  have h' : β / q < 1 := by rw [show β / q = β * (1 / q) by ring]; exact h
  rw [lt_div_iff₀ hβ0, show (1 / q - 1) * β = β / q - β by ring]
  linarith

/-- HM, Table 8.2, p. 463 and Problem 8.4: if aggregate asset demand `A(r, ā)` is strictly
increasing in `r` and nondecreasing in the credit limit `ā` (a tighter limit, i.e. a higher `ā`,
reduces borrowing), the market-clearing rate `A(r*(ā), ā) = 0` is lower under the tighter
limit: `ā₁ ≤ ā₂ → r*(ā₂) ≤ r*(ā₁)`. -/
theorem huggett_rate_mono_limit {A : ℝ → ℝ → ℝ} (hr : ∀ ab, StrictMono fun r => A r ab)
    (hab : ∀ r, Monotone fun ab => A r ab) {ab₁ ab₂ r₁ r₂ : ℝ} (h12 : ab₁ ≤ ab₂)
    (h1 : A r₁ ab₁ = 0) (h2 : A r₂ ab₂ = 0) : r₂ ≤ r₁ := by
  by_contra h
  have := hr ab₂ (lt_of_not_ge h)
  have := hab r₁ h12
  simp only at *
  linarith

/-- HM, (8.53), p. 462: the update `r_{s+2} = r_{s+1} − (r_{s+1} − r_s)/(a_{s+1} − a_s)·a_{s+1}`
with `a_s = A(r_s)` is the secant step (15.11) on `A`. -/
theorem eq_8_53 (A : ℝ → ℝ) {r0 r1 : ℝ} (h : A r1 ≠ A r0) :
    r1 - (r1 - r0) / (A r1 - A r0) * A r1 = HM.NonlinearEquations.secantStep A r0 r1 :=
  (HM.NonlinearEquations.eq_15_11 A h).symm

/-- HM, (8.53), p. 462: near a market-clearing rate `r*` at which `A′` is Lipschitz and bounded
away from zero, the secant iterations converge (`HM.NonlinearEquations.eq_15_11_converges`). -/
theorem eq_8_53_converges {A A' : ℝ → ℝ} {rs ρ L m : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hL0 : 0 ≤ L)
    (hd : ∀ x ∈ Metric.ball rs ρ, HasDerivAt A (A' x) x)
    (hL : ∀ u ∈ Metric.ball rs ρ, ∀ v ∈ Metric.ball rs ρ, |A' u - A' v| ≤ L * |u - v|)
    (hmin : ∀ u ∈ Metric.ball rs ρ, m ≤ |A' u|) (hroot : A rs = 0) :
    ∃ δ > 0, ∀ r : ℕ → ℝ, r 0 ∈ Metric.ball rs δ → r 1 ∈ Metric.ball rs δ → r 0 ≠ r 1 →
      (∀ s, r (s + 2) = HM.NonlinearEquations.secantStep A (r s) (r (s + 1))) →
      Tendsto r atTop (𝓝 rs) := by
  obtain ⟨δ, hδ, H⟩ := HM.NonlinearEquations.eq_15_11_converges hρ hm hL0 hd hL hmin hroot
  exact ⟨δ, hδ, fun r h0 h1 h01 hs => (H r h0 h1 h01 hs).2.2⟩

/-- If `x > 0`, `x⁶ = c` and `lo⁶ < c < hi⁶` with `hi ≥ 0`, then `lo < x < hi`. -/
theorem sixth_root_bounds {x c lo hi : ℝ} (hx : 0 < x) (hhi : 0 ≤ hi)
    (h6 : x ^ 6 = c) (h1 : lo ^ 6 < c) (h2 : c < hi ^ 6) : lo < x ∧ x < hi := by
  constructor
  · by_contra h
    have := pow_le_pow_left₀ hx.le (not_lt.1 h) 6
    linarith
  · by_contra h
    have := pow_le_pow_left₀ hhi (not_lt.1 h) 6
    linarith

/-- `((1 + r)^{−1/6})⁶ = 1/(1 + r)`. -/
theorem price_pow_six {r : ℝ} (hr : 0 < 1 + r) :
    ((1 + r) ^ (-(1 / 6) : ℝ)) ^ 6 = 1 / (1 + r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  norm_num
  rw [Real.rpow_neg_one]

/-- HM, Table 8.2, p. 463: the per-period prices `p = (1 + r)^{−1/6}` for the printed annual
rates: `−7.38% ↦ (1.0128, 1.0129)`, `1.18% ↦ (0.9980, 0.9981)` (printed `0.9983`),
`3.08% ↦ (0.99495, 0.99500)` (printed `0.9949`), `3.82% ↦ (0.9937, 0.9938)`; and the printed
`0.9983` corresponds to an annual rate `0.9983^{−6} − 1 ∈ (1.02%, 1.03%)`. -/
theorem table_8_2_prices :
    ((1.0128 : ℝ) < (1 - 0.0738) ^ (-(1 / 6) : ℝ) ∧ (1 - 0.0738 : ℝ) ^ (-(1 / 6) : ℝ) < 1.0129) ∧
    ((0.9980 : ℝ) < (1 + 0.0118) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0118 : ℝ) ^ (-(1 / 6) : ℝ) < 0.9981) ∧
    ((0.99495 : ℝ) < (1 + 0.0308) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0308 : ℝ) ^ (-(1 / 6) : ℝ) < 0.995) ∧
    ((0.9937 : ℝ) < (1 + 0.0382) ^ (-(1 / 6) : ℝ) ∧ (1 + 0.0382 : ℝ) ^ (-(1 / 6) : ℝ) < 0.9938) ∧
    (0.0102 : ℝ) < 1 / 0.9983 ^ 6 - 1 ∧ (1 : ℝ) / 0.9983 ^ 6 - 1 < 0.0103 := by
  have go : ∀ r lo hi : ℝ, 0 < 1 + r → 0 ≤ lo → 0 ≤ hi → lo ^ 6 < 1 / (1 + r) →
      1 / (1 + r) < hi ^ 6 → lo < (1 + r) ^ (-(1 / 6) : ℝ) ∧ (1 + r) ^ (-(1 / 6) : ℝ) < hi :=
    fun r lo hi hr _ hhi h1 h2 =>
      sixth_root_bounds (Real.rpow_pos_of_pos hr _) hhi (price_pow_six hr) h1 h2
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · have := go (-0.0738) 1.0128 1.0129 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    rwa [← sub_eq_add_neg] at this
  · exact go 0.0118 0.9980 0.9981 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact go 0.0308 0.99495 0.995 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  · exact go 0.0382 0.9937 0.9938 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- HM, pp. 459 and 463, calibration arithmetic: with `π = [0.925 0.075; 0.5 0.5]` the
stationary unemployment rate is `0.075/0.575 ∈ (13.04%, 13.05%)`; average annual endowment
`6(0.5·1 + 0.075·0.1)/0.575 ∈ (5.29, 5.30)` ("`5.3`"); `β⁶ = 0.99322⁶ ∈ (0.95999, 0.96001)`;
`(1 − β)/β ∈ (0.6826%, 0.6827%)` and `1.006826⁶ − 1 ∈ (4.16%, 4.17%)`. -/
theorem huggett_calibration :
    (0.1304 : ℝ) < 0.075 / 0.575 ∧ (0.075 : ℝ) / 0.575 < 0.1305 ∧
    (5.29 : ℝ) < 6 * ((0.5 * 1 + 0.075 * 0.1) / 0.575) ∧
      (6 : ℝ) * ((0.5 * 1 + 0.075 * 0.1) / 0.575) < 5.30 ∧
    (0.95999 : ℝ) < 0.99322 ^ 6 ∧ (0.99322 : ℝ) ^ 6 < 0.96001 ∧
    (0.006826 : ℝ) < (1 - 0.99322) / 0.99322 ∧ (1 - 0.99322 : ℝ) / 0.99322 < 0.006827 ∧
    (0.0416 : ℝ) < 1.006826 ^ 6 - 1 ∧ (1.006826 : ℝ) ^ 6 - 1 < 0.0417 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Heterogeneous productivity and the income distribution

Heer and Maußner (HM), §8.6, pp. 463–480 (the Heer–Trede model). Proved here:

* the mobility matrices (8.54)–(8.55): the diagonal entries of (8.54) are the row maxima and lie
  in `[0.409, 0.858]` (`eq_8_54_diagonal`); those of (8.55) are row maxima too
  (`eq_8_55_diagonal`); (8.55)'s first row sums to `1.02` and (8.54)'s first column to `1.248`
  (`eq_8_54_8_55_sums`);
* the productivities (8.59) average one (`eq_8_59_mean`); the transition matrix (8.60): rows
  1–4 sum to one but row 5 sums to `1.0001` (`eq_8_60_row_sums`); its re-employment
  probability is `π(ε₂|0) = 0.65 = 1 − π(0|0)` (`eq_8_60_reentry`); every stationary
  distribution has unemployment `8/73 ∈ (10.95%, 10.96%)` (`eq_8_60_unemployment`); the printed
  ergodic vector is stationary up to `10⁻⁴` (`eq_8_60_printed_ergodic`);
* the Gini coefficient of productivities (p. 476): `0.2540…` with equal quartile weights,
  `0.2768…` with the ergodic weights of the employed, `0.3560…` including the unemployed
  (`productivity_gini_values`);
* separable utility (8.64): its derivatives (`eq_8_64_deriv_c`, `eq_8_64_deriv_l`), the labour
  condition (8.65) (`eq_8_65`), its unique interior solution in closed form and the corner
  `l = 0` (`eq_8_65_solution`, `eq_8_65_unique`, `eq_8_65_corner`), the residual `R₁`
  (`residual_R1_zero_iff`), and the balanced-growth claim of p. 474: with constant hours,
  `η = 1` or `g = 0` (`balanced_growth_eta_one`);
* the equilibrium conditions: Walras' law (8.71) from the budgets (8.61)–(8.62), stationarity
  (8.72), the aggregates (8.69) and `G + B = T` (`eq_8_71_walras`); the value function
  solving the Bellman equation (8.70) is increasing in wealth (`value_monotone_in_k`, p. 477);
  Table 8.3's `K/Y = 4.57` gives `r = α Y/K − δ ∈ (3.87%, 3.88%)` (`table_8_3_rate`).

**Corrections.** p. 472 sets "`π(ε′ = ε₂|ε = 0) = 1 − π(ε′ = 0|ε = 0) = 0.35`"; by (8.60)
`π(0|0) = 0.35` and `π(ε₂|0) = 0.65`. The diagonal of (8.54) ranges over `0.409–0.858`
(p. 468), not `0.409–0.885` (p. 472). Row 5 of (8.60) sums to `1.0001`. The unemployment rate
is `8/73 = 10.959%` (printed `10.95%`, ergodic share `0.1095`). p. 476's wage Gini `0.254` is
the Gini of the four productivities with equal weights; with the stated ergodic distribution it
is `0.277` among the employed and `0.356` including the unemployed.
-/

namespace HM.StationaryDistributions

open Finset Matrix

/-! ### Mobility matrices and the productivity chain -/

/-- HM, (8.54), p. 468: US earnings mobility between quintiles, 1984–1989. -/
noncomputable def mobilityUS : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.858, 0.116, 0.014, 0.006, 0.005; 0.186, 0.409, 0.300, 0.071, 0.034;
    0.071, 0.120, 0.470, 0.262, 0.076; 0.075, 0.068, 0.175, 0.465, 0.217;
    0.058, 0.041, 0.055, 0.183, 0.663]

/-- HM, (8.55), p. 468: German earnings mobility between quintiles, 2003–2007. -/
noncomputable def mobilityDE : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.61, 0.23, 0.09, 0.04, 0.05; 0.18, 0.46, 0.24, 0.09, 0.02;
    0.08, 0.20, 0.44, 0.20, 0.08; 0.03, 0.07, 0.20, 0.46, 0.23;
    0.03, 0.04, 0.07, 0.22, 0.64]

/-- HM, p. 468: in (8.54) each diagonal entry is the maximum of its row, and the diagonal
ranges over `[0.409, 0.858]` (attained), so `0.885` (p. 472) is a misprint. -/
theorem eq_8_54_diagonal :
    (∀ i j, mobilityUS i j ≤ mobilityUS i i) ∧ (∀ i, 0.409 ≤ mobilityUS i i ∧
      mobilityUS i i ≤ 0.858) ∧ mobilityUS 0 0 = 0.858 ∧ mobilityUS 1 1 = 0.409 := by
  refine ⟨fun i j => ?_, fun i => ?_, by simp [mobilityUS], by simp [mobilityUS]⟩
  · fin_cases i <;> fin_cases j <;> norm_num [mobilityUS]
  · fin_cases i <;> norm_num [mobilityUS]

/-- HM, p. 468: in (8.55) each diagonal entry is the maximum of its row. -/
theorem eq_8_55_diagonal : ∀ i j, mobilityDE i j ≤ mobilityDE i i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [mobilityDE]

/-- HM, (8.54)–(8.55): the printed matrices are not exactly stochastic in the sense a
quintile-to-quintile matrix of a fixed population must be: (8.55)'s first row sums to `1.02`
and (8.54)'s first column to `1.248`. -/
theorem eq_8_54_8_55_sums :
    ∑ j, mobilityDE 0 j = 1.02 ∧ ∑ i, mobilityUS i 0 = 1.248 := by
  constructor <;> simp [Fin.sum_univ_five, mobilityDE, mobilityUS] <;> norm_num

/-- HM, (8.59), p. 471: the four nonzero productivities average one. -/
theorem eq_8_59_mean : ((0.4476 : ℝ) + 0.7851 + 1.0544 + 1.7129) / 4 = 1 := by norm_num

/-- HM, (8.60), p. 472: the productivity transition matrix (states `0, ε₂, …, ε₅`). -/
noncomputable def heerTredeP : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.35, 0.65, 0, 0, 0; 0.08, 0.6751, 0.1702, 0.0364, 0.0383;
    0.08, 0.1651, 0.5162, 0.2003, 0.0384; 0.08, 0.0422, 0.1995, 0.5224, 0.1559;
    0.08, 0.0371, 0.0345, 0.1606, 0.6879]

/-- HM, (8.60): rows 1–4 sum to one; row 5 sums to `1.0001`. -/
theorem eq_8_60_row_sums :
    (∀ i : Fin 4, ∑ j, heerTredeP i.castSucc j = 1) ∧ ∑ j, heerTredeP 4 j = 1.0001 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_five, heerTredeP] <;> norm_num
  · simp [Fin.sum_univ_five, heerTredeP]; norm_num

/-- HM, p. 472: by (8.60), `π(0|0) = 0.35` and `π(ε₂|0) = 0.65 = 1 − π(0|0)`, not `0.35`;
re-employment is only into `ε₂`. -/
theorem eq_8_60_reentry :
    heerTredeP 0 0 = 0.35 ∧ heerTredeP 0 1 = 0.65 ∧ heerTredeP 0 1 = 1 - heerTredeP 0 0 ∧
      heerTredeP 0 1 ≠ 0.35 ∧ heerTredeP 0 2 = 0 ∧ heerTredeP 0 3 = 0 ∧ heerTredeP 0 4 = 0 := by
  simp [heerTredeP]; norm_num

/-- HM, pp. 472 and 476: every distribution `π` with `Σπ = 1` that is stationary in the
unemployment column of (8.60) has unemployment `π₀ = 8/73 ∈ (0.1095, 0.1096)`, since every
employed state loses its job with probability `0.08`. -/
theorem eq_8_60_unemployment (π : Fin 5 → ℝ) (hs : ∑ i, π i = 1)
    (hst : (π ᵥ* heerTredeP) 0 = π 0) :
    π 0 = 8 / 73 ∧ (0.1095 : ℝ) < 8 / 73 ∧ (8 / 73 : ℝ) < 0.1096 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [vecMul, dotProduct, Fin.sum_univ_five, heerTredeP] at hst hs
  norm_num at hst
  linarith

/-- HM, p. 476: the printed ergodic distribution `(0.1095, 0.3637, 0.2074, 0.1662, 0.1532)`
sums to one and is stationary for (8.60) up to `10⁻⁴` in every component. -/
theorem eq_8_60_printed_ergodic :
    let π : Fin 5 → ℝ := ![0.1095, 0.3637, 0.2074, 0.1662, 0.1532]
    ∑ i, π i = 1 ∧ ∀ j, |(π ᵥ* heerTredeP) j - π j| < 0.0001 := by
  intro π
  refine ⟨by simp [π, Fin.sum_univ_five]; norm_num, fun j => ?_⟩
  fin_cases j <;> simp [π, vecMul, dotProduct, Fin.sum_univ_five, heerTredeP] <;>
    norm_num [abs_lt]

/-- HM, p. 476: the Gini coefficient (8.16) of the productivities
`(0.4476, 0.7851, 1.0544, 1.7129)`: with equal weights `1/4` it is in `(0.2540, 0.2541)`
(the printed `0.254`); with the ergodic weights of the employed
`(0.3637, 0.2074, 0.1662, 0.1532)/0.8905` it is in `(0.2768, 0.2769)`; including the unemployed
(weight `0.1095`, productivity `0`) it is in `(0.3560, 0.3561)`. -/
theorem productivity_gini_values :
    let x4 : ℕ → ℝ := fun i => if i = 0 then 0.4476 else if i = 1 then 0.7851 else
      if i = 2 then 1.0544 else 1.7129
    let eq4 : ℕ → ℝ := fun _ => 1 / 4
    let emp : ℕ → ℝ := fun i => (if i = 0 then 0.3637 else if i = 1 then 0.2074 else
      if i = 2 then 0.1662 else 0.1532) / 0.8905
    let x5 : ℕ → ℝ := fun i => if i = 0 then 0 else x4 (i - 1)
    let all : ℕ → ℝ := fun i => if i = 0 then 0.1095 else emp (i - 1) * 0.8905
    (0.2540 < weightedGini eq4 x4 4 ∧ weightedGini eq4 x4 4 < 0.2541) ∧
    (0.2768 < weightedGini emp x4 4 ∧ weightedGini emp x4 4 < 0.2769) ∧
    (0.3560 < weightedGini all x5 5 ∧ weightedGini all x5 5 < 0.3561) := by
  intro x4 eq4 emp x5 all
  simp only [weightedGini, cumWealth, sum_range_succ, sum_range_zero, x4, eq4, emp, x5, all]
  norm_num

/-! ### Preferences and the labour condition -/

/-- HM, (8.64), p. 473: `u(c, 1 − l) = c^{1−η}/(1 − η) + γ₀(1 − l)^{1−γ₁}/(1 − γ₁)`. -/
noncomputable def htUtil (η γ0 γ1 c l : ℝ) : ℝ :=
  c ^ (1 - η) / (1 - η) + γ0 * (1 - l) ^ (1 - γ1) / (1 - γ1)

/-- HM, (8.64): `u_c = c^{−η}`. -/
theorem eq_8_64_deriv_c {η γ0 γ1 c l : ℝ} (hη : η ≠ 1) (hc : 0 < c) :
    HasDerivAt (fun c' => htUtil η γ0 γ1 c' l) (c ^ (-η)) c := by
  have h1 : (1 - η) ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
  have hd := ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hc.ne')).div_const (1 - η)).add_const
    (γ0 * (1 - l) ^ (1 - γ1) / (1 - γ1))
  refine hd.congr_deriv ?_
  rw [show 1 - η - 1 = -η by ring]
  field_simp

/-- HM, (8.64): `∂u/∂l = −γ₀(1 − l)^{−γ₁}`. -/
theorem eq_8_64_deriv_l {η γ0 γ1 c l : ℝ} (hγ : γ1 ≠ 1) (hl : l < 1) :
    HasDerivAt (fun l' => htUtil η γ0 γ1 c l') (-(γ0 * (1 - l) ^ (-γ1))) l := by
  have h1 : (1 - γ1) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hl' : (1 - l) ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id l).const_sub 1).rpow_const (p := 1 - γ1)
    (Or.inl hl')).const_mul γ0).div_const (1 - γ1) |>.const_add (c ^ (1 - η) / (1 - η))
  refine hd.congr_deriv ?_
  simp only [id]
  rw [show 1 - γ1 - 1 = -γ1 by ring]
  field_simp

/-- HM, (8.65), p. 474: from `u_c = λ(1 + τ_c)` and `γ₀(1 − l)^{−γ₁} = λ(1 − τ_y)εw`,
`γ₀(1 − l)^{−γ₁}/c^{−η} = (1 − τ_y)εw/(1 + τ_c)`. -/
theorem eq_8_65 {η γ0 γ1 c l lam τc τy ε w : ℝ} (hc : 0 < c) (hτ : 0 < 1 + τc)
    (hfc : c ^ (-η) = lam * (1 + τc)) (hfl : γ0 * (1 - l) ^ (-γ1) = lam * ((1 - τy) * ε * w)) :
    γ0 * (1 - l) ^ (-γ1) / c ^ (-η) = (1 - τy) * ε * w / (1 + τc) := by
  have hp : 0 < c ^ (-η) := Real.rpow_pos_of_pos hc _
  rw [hfl, hfc]
  have : lam ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hfc
    linarith
  field_simp

/-- HM, (8.65) and Problem 8.6: for `c > 0` and `ω = (1 − τ_y)εw/(1 + τ_c) > 0`, the interior
labour supply `l = 1 − (γ₀c^η/ω)^{1/γ₁}` solves `γ₀(1 − l)^{−γ₁}c^η = ω`. -/
theorem eq_8_65_solution {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) :
    γ0 * (1 - (1 - (γ0 * c ^ η / ω) ^ (1 / γ1))) ^ (-γ1) * c ^ η = ω := by
  have hb : 0 < γ0 * c ^ η / ω := by have := Real.rpow_pos_of_pos hc η; positivity
  rw [sub_sub_cancel, ← Real.rpow_mul hb.le, show 1 / γ1 * -γ1 = (-1 : ℝ) by field_simp,
    Real.rpow_neg_one]
  have := Real.rpow_pos_of_pos hc η
  field_simp

/-- HM, (8.65) and Problem 8.6: the labour condition has at most one solution `l < 1`, because
its left side `γ₀(1 − l)^{−γ₁}c^η` is strictly increasing in `l`. -/
theorem eq_8_65_unique {η γ0 γ1 c ω l₁ l₂ : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (h₁ : l₁ < 1) (h₂ : l₂ < 1) (e₁ : γ0 * (1 - l₁) ^ (-γ1) * c ^ η = ω)
    (e₂ : γ0 * (1 - l₂) ^ (-γ1) * c ^ η = ω) : l₁ = l₂ := by
  have hk : 0 < γ0 * c ^ η := mul_pos hγ0 (Real.rpow_pos_of_pos hc η)
  have h : (1 - l₁) ^ (-γ1) = (1 - l₂) ^ (-γ1) := by
    have : γ0 * c ^ η * (1 - l₁) ^ (-γ1) = γ0 * c ^ η * (1 - l₂) ^ (-γ1) := by
      linear_combination e₁ - e₂
    exact mul_left_cancel₀ hk.ne' this
  have hne : -γ1 ≠ 0 := by linarith
  have : ((1 - l₁) ^ (-γ1)) ^ (-γ1)⁻¹ = ((1 - l₂) ^ (-γ1)) ^ (-γ1)⁻¹ := by rw [h]
  rw [Real.rpow_rpow_inv (by linarith) hne, Real.rpow_rpow_inv (by linarith) hne] at this
  linarith

/-- HM, Problem 8.6: the interior solution satisfies `0 ≤ l` iff `γ₀c^η ≤ ω`; otherwise the
constraint `l ≥ 0` binds and labour is the corner `l = 0`. -/
theorem eq_8_65_corner {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) : 0 ≤ 1 - (γ0 * c ^ η / ω) ^ (1 / γ1) ↔ γ0 * c ^ η ≤ ω := by
  have hb : 0 < γ0 * c ^ η / ω := by have := Real.rpow_pos_of_pos hc η; positivity
  rw [sub_nonneg]
  constructor
  · intro h
    by_contra hlt
    have h1 : 1 < γ0 * c ^ η / ω := (one_lt_div hω).2 (lt_of_not_ge hlt)
    have := Real.one_lt_rpow h1 (by positivity : 0 < 1 / γ1)
    linarith
  · intro h
    exact Real.rpow_le_one hb.le ((div_le_one hω).2 h) (by positivity)

/-- HM, p. 478: the residual `R₁ = u_l(1 + τ_c)/(u_c(1 − τ_y)wε) − 1` vanishes exactly when the
labour condition (8.65) holds. -/
theorem residual_R1_zero_iff {ul uc τc τy w ε : ℝ} (huc : uc ≠ 0) (hd : (1 - τy) * w * ε ≠ 0)
    (hτ : 1 + τc ≠ 0) :
    ul * (1 + τc) / (uc * ((1 - τy) * w * ε)) - 1 = 0 ↔
      ul / uc = (1 - τy) * w * ε / (1 + τc) := by
  rw [sub_eq_zero, div_eq_one_iff_eq (mul_ne_zero huc hd), div_eq_div_iff huc hτ]
  constructor <;> intro h <;> linarith

/-- HM, p. 474: with exogenous growth `c_{t+1}/c_t = w_{t+1}/w_t = 1 + g > 0` and constant
hours, (8.65) in two consecutive periods forces `(1 + g)^η = 1 + g`, hence `η = 1` or `g = 0`. -/
theorem balanced_growth_eta_one {η g : ℝ} (hg : 0 < 1 + g) (h : (1 + g) ^ η = 1 + g) :
    η = 1 ∨ g = 0 := by
  have hl := congrArg Real.log h
  rw [Real.log_rpow hg] at hl
  by_cases h0 : Real.log (1 + g) = 0
  · right
    rcases Real.log_eq_zero.1 h0 with h1 | h1 | h1 <;> linarith
  · left
    exact (mul_left_inj' h0).1 (by rw [one_mul]; exact hl)

/-! ### Equilibrium -/

/-- HM, (8.71), p. 476 (Walras' law): with a finitely supported stationary distribution (8.72)
over `(ε, k)`, the budgets (8.61)–(8.62)
`k′ = (1 + r)k + wεl − (1 + τ_c)c − τ_y(rk + wεl) + b·1_{ε=ε₁}` (unemployment pay `ub(ε)`),
the aggregates (8.69) `K = Σfk`, `L = Σfεl`, `C = Σfc`, `B = Σf ub`, tax revenue
`T = τ_y(rK + wL) + τ_cC` and the budget `G + B = T` (8.68), and factor payments
`wL + (r + δ)K = Y`, the goods market clears: `Y + (1 − δ)K = C + K + G`. -/
theorem eq_8_71_walras {E : Type*} [Fintype E] {p : E → E → ℝ} {k' c l : E × ℝ → ℝ}
    {ε ub : E → ℝ} {D : Finset (E × ℝ)} {f : E × ℝ → ℝ} {r w τc τy δ G Y : ℝ}
    (hp1 : ∀ e, ∑ e', p e e' = 1) (hst : IsStationaryFin p k' D f)
    (hbud : ∀ x ∈ D, k' x = (1 + r) * x.2 + w * ε x.1 * l x - (1 + τc) * c x -
      τy * (r * x.2 + w * ε x.1 * l x) + ub x.1)
    (hgov : G + ∑ x ∈ D, f x * ub x.1 = τy * (r * ∑ x ∈ D, f x * x.2 +
      w * ∑ x ∈ D, f x * (ε x.1 * l x)) + τc * ∑ x ∈ D, f x * c x)
    (hY : w * ∑ x ∈ D, f x * (ε x.1 * l x) + (r + δ) * ∑ x ∈ D, f x * x.2 = Y) :
    Y + (1 - δ) * ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * c x + ∑ x ∈ D, f x * x.2 + G := by
  have hK : ∑ x ∈ D, f x * x.2 = ∑ x ∈ D, f x * k' x := by
    rw [hst Prod.snd]
    refine sum_congr rfl fun x _ => ?_
    simp only [← sum_mul, hp1, one_mul]
  have e1 : ∀ x ∈ D, f x * k' x = (1 + r - τy * r) * (f x * x.2) +
      (w - τy * w) * (f x * (ε x.1 * l x)) - (1 + τc) * (f x * c x) + f x * ub x.1 :=
    fun x hx => by rw [hbud x hx]; ring
  have hsum : ∑ x ∈ D, f x * k' x = (1 + r - τy * r) * ∑ x ∈ D, f x * x.2 +
      (w - τy * w) * ∑ x ∈ D, f x * (ε x.1 * l x) - (1 + τc) * ∑ x ∈ D, f x * c x +
      ∑ x ∈ D, f x * ub x.1 := by
    rw [sum_congr rfl e1]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [← hY]
  linear_combination (-1 : ℝ) * hK + (-1 : ℝ) * hsum - hgov

/-- HM, p. 477: "the value function is a monotone increasing function of assets": if, for each
choice `ch = (k′, l)`, consumption `c(k, ch)` is nondecreasing in `k`, utility `U` is
nondecreasing, choices are feasible when `c > 0`, and `v(k)` is the maximum of
`U(c(k, ch)) + W(ch)` over feasible choices (`W(ch)` the discounted continuation value, which
does not depend on `k`), then `v` is nondecreasing. -/
theorem value_monotone_in_k {Ch : Type*} {c : ℝ → Ch → ℝ} {U : ℝ → ℝ} {W : Ch → ℝ}
    {v : ℝ → ℝ} (hc : ∀ ch, Monotone fun k => c k ch) (hU : Monotone U)
    (hv : ∀ k, IsGreatest {x | ∃ ch, 0 < c k ch ∧ x = U (c k ch) + W ch} (v k)) :
    Monotone v := by
  intro k₁ k₂ hk
  obtain ⟨⟨ch, hch, hx⟩, -⟩ := hv k₁
  have hc2 : c k₁ ch ≤ c k₂ ch := hc ch hk
  calc v k₁ = U (c k₁ ch) + W ch := hx
    _ ≤ U (c k₂ ch) + W ch := by linarith [hU hc2]
    _ ≤ v k₂ := (hv k₂).2 ⟨ch, lt_of_lt_of_le hch hc2, rfl⟩

/-- HM, Table 8.3 and p. 480: `K/Y = 4.57` with `α = 0.36`, `δ = 0.04` gives
`r = αY/K − δ ∈ (3.877%, 3.878%)` (printed `3.88%`). -/
theorem table_8_3_rate :
    (0.03877 : ℝ) < 0.36 / 4.57 - 0.04 ∧ (0.36 : ℝ) / 4.57 - 0.04 < 0.03878 := by
  constructor <;> norm_num

end HM.StationaryDistributions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Problems of Chapter 8

Heer and Maußner (HM), Problems 8.1–8.7, pp. 481–484: the analytic parts.

* Problem 8.1: the calibrated steady state is a fixed point of the aggregate system
  (8.14)–(8.15) (`problem_8_1_steady_state`); the linearisation itself is computational.
* Problem 8.4, part 1: the equilibrium rate falls when the credit constraint tightens, given
  monotone excess asset supply (`problem_8_4_rate_mono`).
* Problem 8.6, part 1: the labour condition (8.65) with the constraint `0 ≤ l < 1` has exactly
  one solution, interior or at the corner `l = 0` (`problem_8_6_labour`).
* Problem 8.7, parts 1–2: the homogeneous-agent Sidrauski steady state
  (`SidrauskiSteadyState`) exists for every money growth rate `θ` with `(1 + θ)/β > 1`
  (`problem_8_7_exists`), and its real variables do not depend on `θ`: money is superneutral
  (`problem_8_7_superneutral`). With the printed seigniorage timing
  `trₜ = (Mₜ − Mₜ₋₁)/Pₜ` the steady-state budget gives `c + δk = Y − θ²m/(1 + θ)`
  (`problem_8_7_printed_timing`), so goods-market clearing fails for `θ ≠ 0`; with
  `trₜ = (Mₜ₊₁ − Mₜ)/Pₜ` it gives `c + δk = Y` (`problem_8_7_resource`).

Problems 8.2, 8.3, 8.5 and the remaining parts are computational.
-/

namespace HM.StationaryDistributions

/-- HM, Problem 8.1, p. 481: the steady state of §8.2.1 is a fixed point of (8.14)–(8.15):
if `γC = (1 − τ)w(1 − L)` with `C = Y − δK` and `w = (1 − α)K^αL^{−α}`, then (8.14) returns
`K′ = K`; and with `βR = 1`, `g^w = 0`, (8.15) returns `L′ = L`. -/
theorem problem_8_1_steady_state {α δ γ τ β R K L : ℝ} (hγ : 0 < γ)
    (hC : γ * (K ^ α * L ^ (1 - α) - δ * K) = (1 - τ) * ((1 - α) * K ^ α * L ^ (-α)) * (1 - L))
    (hβR : β * R = 1) (η : ℝ) :
    K = K ^ α * L ^ (1 - α) + (1 - δ) * K -
        1 / γ * (1 - τ) * (1 - α) * K ^ α * L ^ (-α) * (1 - L) ∧
      1 - L = (β * R) ^ (1 / (η - γ + γ * η)) * (1 + 0) ^ (-η / (η - γ + γ * η)) * (1 - L) := by
  constructor
  · have h1 : 1 / γ * (1 - τ) * (1 - α) * K ^ α * L ^ (-α) * (1 - L) =
        K ^ α * L ^ (1 - α) - δ * K := by
      field_simp
      linarith
    rw [h1]; ring
  · rw [hβR, add_zero, Real.one_rpow, Real.one_rpow, one_mul, one_mul]

/-- HM, Problem 8.4, part 1, p. 481: in the production economy, if the excess supply of assets
`A(r, a_min) − K^d(r)` is strictly increasing in `r` and nondecreasing in `a_min`, the
equilibrium rate is lower under a more binding constraint (higher `a_min`). -/
theorem problem_8_4_rate_mono {A Kd : ℝ → ℝ → ℝ}
    (hr : ∀ ab, StrictMono fun r => A r ab - Kd r ab)
    (hab : ∀ r, Monotone fun ab => A r ab - Kd r ab) {ab₁ ab₂ r₁ r₂ : ℝ} (h12 : ab₁ ≤ ab₂)
    (h1 : A r₁ ab₁ - Kd r₁ ab₁ = 0) (h2 : A r₂ ab₂ - Kd r₂ ab₂ = 0) : r₂ ≤ r₁ :=
  huggett_rate_mono_limit (A := fun r ab => A r ab - Kd r ab) hr hab h12 h1 h2

/-- HM, Problem 8.6, part 1, p. 482: for `c > 0` and `ω = (1 − τ_y)εw/(1 + τ_c) > 0` there is
exactly one `l ∈ [0, 1)` satisfying the Kuhn–Tucker conditions of (8.65): either `l > 0` and
`γ₀(1 − l)^{−γ₁}c^η = ω`, or `l = 0` and `ω ≤ γ₀c^η`. -/
theorem problem_8_6_labour {η γ0 γ1 c ω : ℝ} (hγ0 : 0 < γ0) (hγ1 : 0 < γ1) (hc : 0 < c)
    (hω : 0 < ω) :
    ∃! l : ℝ, 0 ≤ l ∧ l < 1 ∧
      ((0 < l ∧ γ0 * (1 - l) ^ (-γ1) * c ^ η = ω) ∨ (l = 0 ∧ ω ≤ γ0 * c ^ η)) := by
  have hk : 0 < γ0 * c ^ η := mul_pos hγ0 (Real.rpow_pos_of_pos hc η)
  have hb : 0 < γ0 * c ^ η / ω := div_pos hk hω
  -- interior solutions satisfy `ω > γ₀c^η`
  have hint : ∀ l, 0 < l → l < 1 → γ0 * (1 - l) ^ (-γ1) * c ^ η = ω → γ0 * c ^ η < ω := by
    intro l hl0 hl1 he
    have : 1 < (1 - l) ^ (-γ1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by linarith) (by linarith) (by linarith)
    rw [← he]
    nlinarith
  rcases lt_or_ge (γ0 * c ^ η) ω with hlt | hge
  · set ls := 1 - (γ0 * c ^ η / ω) ^ (1 / γ1) with hls
    have hpos : 0 < ls := by
      rw [hls, sub_pos]
      exact Real.rpow_lt_one hb.le ((div_lt_one hω).2 hlt) (by positivity)
    have hlt1 : ls < 1 := by
      rw [hls]; have := Real.rpow_pos_of_pos hb (1 / γ1); linarith
    have hsol := eq_8_65_solution (η := η) hγ0 hγ1 hc hω
    refine ⟨ls, ⟨hpos.le, hlt1, Or.inl ⟨hpos, hsol⟩⟩, ?_⟩
    rintro l ⟨hl0, hl1, (⟨hlp, he⟩ | ⟨rfl, hle⟩)⟩
    · exact eq_8_65_unique hγ0 hγ1 hc hl1 hlt1 he hsol
    · linarith
  · refine ⟨0, ⟨le_rfl, by norm_num, Or.inr ⟨rfl, hge⟩⟩, ?_⟩
    rintro l ⟨hl0, hl1, (⟨hlp, he⟩ | ⟨rfl, -⟩)⟩
    · have := hint l hlp hl1 he; linarith
    · rfl

/-- HM, Problem 8.7, p. 483: the stationary equilibrium of the homogeneous-agent Sidrauski
model (`u = γ ln c + (1 − γ) ln m`, effective labour `L`, money growth `θ`): the capital Euler
equation `β(1 + r) = 1` with `r = α(L/K)^{1−α} − δ`, the resource constraint
`c + δK = K^αL^{1−α}`, and the money condition `u_m/u_c = (1 + θ)/β − 1` (with inflation
`π = θ` in the steady state). -/
def SidrauskiSteadyState (α β δ γ L θ K c m : ℝ) : Prop :=
  0 < K ∧ 0 < c ∧ 0 < m ∧ β * (1 + (α * (L / K) ^ (1 - α) - δ)) = 1 ∧
    c + δ * K = K ^ α * L ^ (1 - α) ∧ (1 - γ) / m = γ / c * ((1 + θ) / β - 1)

/-- HM, Problem 8.7, part 2, p. 483: **money is superneutral** in the homogeneous-agent
Sidrauski model: two steady states for money growth rates `θ₁`, `θ₂` have the same capital,
consumption and output. -/
theorem problem_8_7_superneutral {α β δ γ L θ₁ θ₂ K₁ c₁ m₁ K₂ c₂ m₂ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hβ : 0 < β) (hL : 0 < L)
    (h₁ : SidrauskiSteadyState α β δ γ L θ₁ K₁ c₁ m₁)
    (h₂ : SidrauskiSteadyState α β δ γ L θ₂ K₂ c₂ m₂) :
    K₁ = K₂ ∧ c₁ = c₂ ∧ K₁ ^ α * L ^ (1 - α) = K₂ ^ α * L ^ (1 - α) := by
  obtain ⟨hK₁, -, -, he₁, hr₁, -⟩ := h₁
  obtain ⟨hK₂, -, -, he₂, hr₂, -⟩ := h₂
  have hr : ∀ K, 0 < K → β * (1 + (α * (L / K) ^ (1 - α) - δ)) = 1 →
      K = L * (α / ((1 / β - 1) + δ)) ^ (1 / (1 - α)) := fun K hK he => by
    refine gp_steady_capital hα1 hK hL ?_ hα0
    field_simp at he ⊢
    linarith
  have hK : K₁ = K₂ := by rw [hr K₁ hK₁ he₁, hr K₂ hK₂ he₂]
  subst hK
  exact ⟨rfl, by linarith, rfl⟩

/-- HM, Problem 8.7: for every money growth rate with `(1 + θ)/β > 1`, a steady state exists
(`α ∈ (0, 1)`, `β ∈ (0, 1)`, `δ ≥ 0`, `γ ∈ (0, 1)`, `L > 0`); real money balances
`m = (1 − γ)c/(γ((1 + θ)/β − 1))` are the only variable that depends on `θ`. -/
theorem problem_8_7_exists {α β δ γ L θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hδ : 0 ≤ δ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hL : 0 < L)
    (hθ : 1 < (1 + θ) / β) :
    ∃ K c m, SidrauskiSteadyState α β δ γ L θ K c m := by
  set ρ := 1 / β - 1 with hρ
  have hρ0 : 0 < ρ := by rw [hρ, sub_pos, lt_div_iff₀ hβ0]; linarith
  have hρδ : 0 < ρ + δ := by linarith
  set K := L * (α / (ρ + δ)) ^ (1 / (1 - α)) with hK
  have hb : 0 < α / (ρ + δ) := div_pos hα0 hρδ
  have hK0 : 0 < K := mul_pos hL (Real.rpow_pos_of_pos hb _)
  have h1α : (1 - α) ≠ 0 := by linarith
  -- `(L/K)^{1−α} = (ρ + δ)/α`
  have hLK : (L / K) ^ (1 - α) = (ρ + δ) / α := by
    have e : L / K = ((α / (ρ + δ)) ^ (1 / (1 - α)))⁻¹ := by
      rw [hK]; field_simp
    rw [e, Real.inv_rpow (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le,
      show 1 / (1 - α) * (1 - α) = (1 : ℝ) by field_simp, Real.rpow_one, inv_div]
  have hY : K ^ α * L ^ (1 - α) = K * ((ρ + δ) / α) := by
    rw [← hLK, Real.div_rpow hL.le hK0.le, Real.rpow_sub hK0, Real.rpow_one]
    have := Real.rpow_pos_of_pos hK0 α
    field_simp
  set c := K * ((ρ + δ) / α) - δ * K with hc
  have hc0 : 0 < c := by
    rw [hc, show K * ((ρ + δ) / α) - δ * K = K * ((ρ + δ - α * δ) / α) by field_simp]
    have : 0 < ρ + δ - α * δ := by nlinarith
    positivity
  have hd : 0 < (1 + θ) / β - 1 := by linarith
  refine ⟨K, c, (1 - γ) * c / (γ * ((1 + θ) / β - 1)), hK0, hc0, ?_, ?_, ?_, ?_⟩
  · have : 0 < 1 - γ := by linarith
    positivity
  · rw [hLK, hρ]; field_simp; ring
  · rw [hY, hc]; ring
  · have : 0 < 1 - γ := by linarith
    field_simp

/-- HM, Problem 8.7: with the printed seigniorage `trₜ = (Mₜ − Mₜ₋₁)/Pₜ`, in a steady state
(`Mₜ = (1 + θ)Mₜ₋₁`, `Pₜ = (1 + θ)Pₜ₋₁`, `m = Mₜ/Pₜ`, so `tr = θm/(1 + θ)`) the budget
`k + (1 + θ)m = (1 + r)k + m + wL + tr − c` gives `c + δk = Y − θ²m/(1 + θ)` when
`wL + (r + δ)k = Y`: the goods market clears only if `θ = 0` (or `m = 0`). -/
theorem problem_8_7_printed_timing {θ m k r w L c δ Y : ℝ} (hθ : 1 + θ ≠ 0)
    (hbud : k + (1 + θ) * m = (1 + r) * k + m + w * L + θ * m / (1 + θ) - c)
    (hY : w * L + (r + δ) * k = Y) :
    c + δ * k = Y - θ ^ 2 * m / (1 + θ) := by
  have e : θ * m / (1 + θ) - θ * m = -(θ ^ 2 * m / (1 + θ)) := by field_simp; ring
  linarith

/-- HM, Problem 8.7: with seigniorage `trₜ = (Mₜ₊₁ − Mₜ)/Pₜ = θm` in the steady state, the
budget gives the resource constraint `c + δk = Y` used in `SidrauskiSteadyState`. -/
theorem problem_8_7_resource {θ m k r w L c δ Y : ℝ}
    (hbud : k + (1 + θ) * m = (1 + r) * k + m + w * L + θ * m - c)
    (hY : w * L + (r + δ) * k = Y) : c + δ * k = Y := by
  linarith

end HM.StationaryDistributions

set_option linter.style.longLine false
#print axioms HM.StationaryDistributions.gpUtil
#print axioms HM.StationaryDistributions.gpUtil_eq
#print axioms HM.StationaryDistributions.eq_8_4a
#print axioms HM.StationaryDistributions.eq_8_4b
#print axioms HM.StationaryDistributions.eq_8_5
#print axioms HM.StationaryDistributions.eq_8_4c_euler
#print axioms HM.StationaryDistributions.eq_8_6
#print axioms HM.StationaryDistributions.eq_8_6_common
#print axioms HM.StationaryDistributions.eq_8_7
#print axioms HM.StationaryDistributions.labour_growth_not_common
#print axioms HM.StationaryDistributions.gp_factor_shares
#print axioms HM.StationaryDistributions.eq_8_13
#print axioms HM.StationaryDistributions.eq_8_12
#print axioms HM.StationaryDistributions.eq_8_14
#print axioms HM.StationaryDistributions.eq_8_15_leisure
#print axioms HM.StationaryDistributions.eq_8_15
#print axioms HM.StationaryDistributions.gp_steady_beta
#print axioms HM.StationaryDistributions.gp_steady_capital
#print axioms HM.StationaryDistributions.gp_steady_gamma
#print axioms HM.StationaryDistributions.gp_steady_C_value
#print axioms HM.StationaryDistributions.gp_steady_gamma_value
#print axioms HM.StationaryDistributions.gp_steady_K_value
#print axioms HM.StationaryDistributions.eq_8_17
#print axioms HM.StationaryDistributions.eq_8_17_antitone
#print axioms HM.StationaryDistributions.gp_backward_leisure
#print axioms HM.StationaryDistributions.gp_backward_capital
#print axioms HM.StationaryDistributions.cumWealth
#print axioms HM.StationaryDistributions.weightedGini
#print axioms HM.StationaryDistributions.eq_8_16_equal_weights
#print axioms HM.StationaryDistributions.gp_three_types
#print axioms HM.StationaryDistributions.gp_bottom_share_value
#print axioms HM.StationaryDistributions.fn1_jensen
#print axioms HM.StationaryDistributions.gormanPrice
#print axioms HM.StationaryDistributions.gormanPrice_zero
#print axioms HM.StationaryDistributions.gormanPrice_succ
#print axioms HM.StationaryDistributions.eq_8_18_pv
#print axioms HM.StationaryDistributions.eq_8_19
#print axioms HM.StationaryDistributions.gorman_foc_sufficient
#print axioms HM.StationaryDistributions.gormanLogPlan
#print axioms HM.StationaryDistributions.eq_8_24
#print axioms HM.StationaryDistributions.eq_8_25_budget
#print axioms HM.StationaryDistributions.log_tangent
#print axioms HM.StationaryDistributions.eq_8_25_optimal
#print axioms HM.StationaryDistributions.crra_bernoulli
#print axioms HM.StationaryDistributions.crra_tangent
#print axioms HM.StationaryDistributions.gormanCrraPlan
#print axioms HM.StationaryDistributions.gorman_crra_foc
#print axioms HM.StationaryDistributions.gorman_crra_budget
#print axioms HM.StationaryDistributions.gorman_crra_optimal
#print axioms HM.StationaryDistributions.eq_8_26
#print axioms HM.StationaryDistributions.gormanLogPlan_linear
#print axioms HM.StationaryDistributions.gormanCrraPlan_linear
#print axioms HM.StationaryDistributions.gorman_mean_wealth
#print axioms HM.StationaryDistributions.IsStationaryFin
#print axioms HM.StationaryDistributions.stationaryFin_closed
#print axioms HM.StationaryDistributions.stationary_beta_R_le_one
#print axioms HM.StationaryDistributions.affine_orbit_bounded
#print axioms HM.StationaryDistributions.stationary_beta_R_lt_one
#print axioms HM.StationaryDistributions.stationary_beta_R_instance
#print axioms HM.StationaryDistributions.eq_8_41_stationary
#print axioms HM.StationaryDistributions.eq_8_41_converges
#print axioms HM.StationaryDistributions.eq_8_39_employment
#print axioms HM.StationaryDistributions.fn22_duration
#print axioms HM.StationaryDistributions.eq_8_37_walras
#print axioms HM.StationaryDistributions.alg_8_4_1_step7
#print axioms HM.StationaryDistributions.damped_fixed_iff
#print axioms HM.StationaryDistributions.alg_8_4_1_initial_K
#print axioms HM.StationaryDistributions.alg_8_4_1_initial_K_value
#print axioms HM.StationaryDistributions.calibration_b_value
#print axioms HM.StationaryDistributions.alg_8_4_1_initial_value
#print axioms HM.StationaryDistributions.example_8_4_1_beta_R_lt_one
#print axioms HM.StationaryDistributions.example_8_4_1_printed_rate
#print axioms HM.StationaryDistributions.replacement_rate_value
#print axioms HM.StationaryDistributions.invIdx
#print axioms HM.StationaryDistributions.invIdx_spec
#print axioms HM.StationaryDistributions.lt_invIdx
#print axioms HM.StationaryDistributions.invIdx_le
#print axioms HM.StationaryDistributions.invIdx_filter
#print axioms HM.StationaryDistributions.eq_8_42_inverse
#print axioms HM.StationaryDistributions.invIdx_eq_zero
#print axioms HM.StationaryDistributions.invIdx_eq_top
#print axioms HM.StationaryDistributions.cdfAt
#print axioms HM.StationaryDistributions.cdfAt_grid
#print axioms HM.StationaryDistributions.eq_8_42
#print axioms HM.StationaryDistributions.eq_8_42_mass
#print axioms HM.StationaryDistributions.cdf_normalize
#print axioms HM.StationaryDistributions.eq_8_43_mass
#print axioms HM.StationaryDistributions.eq_8_43
#print axioms HM.StationaryDistributions.eq_8_44
#print axioms HM.StationaryDistributions.lotteryWeight
#print axioms HM.StationaryDistributions.exists_cell
#print axioms HM.StationaryDistributions.lottery_nonneg
#print axioms HM.StationaryDistributions.lottery_sum_one
#print axioms HM.StationaryDistributions.lottery_mean
#print axioms HM.StationaryDistributions.lottery_cell_indep
#print axioms HM.StationaryDistributions.lotteryKernel
#print axioms HM.StationaryDistributions.lotteryKernel_row
#print axioms HM.StationaryDistributions.lotteryKernel_rowsum
#print axioms HM.StationaryDistributions.lotteryKernel_stochastic
#print axioms HM.StationaryDistributions.alg_8_4_3_step3
#print axioms HM.StationaryDistributions.alg_8_4_3_mass
#print axioms HM.StationaryDistributions.alg_8_4_3_mean
#print axioms HM.StationaryDistributions.alg_8_4_3_exists_stationary
#print axioms HM.StationaryDistributions.alg_8_4_3_converges
#print axioms HM.StationaryDistributions.gibbs_le
#print axioms HM.StationaryDistributions.gibbs_eq
#print axioms HM.StationaryDistributions.expFamily
#print axioms HM.StationaryDistributions.expFamily_pos
#print axioms HM.StationaryDistributions.expFamily_sum
#print axioms HM.StationaryDistributions.expFamily_log_ratio
#print axioms HM.StationaryDistributions.expFamily_moments_inj
#print axioms HM.StationaryDistributions.expFamily_coeff_inj
#print axioms HM.StationaryDistributions.moments_determine_coefficients
#print axioms HM.StationaryDistributions.eq_8_46a_divergent
#print axioms HM.StationaryDistributions.uniform_init_mass
#print axioms HM.StationaryDistributions.eq_8_49_budget
#print axioms HM.StationaryDistributions.eq_8_51a_of_8_51b
#print axioms HM.StationaryDistributions.huggett_rate_lt_time_preference
#print axioms HM.StationaryDistributions.huggett_rate_mono_limit
#print axioms HM.StationaryDistributions.eq_8_53
#print axioms HM.StationaryDistributions.eq_8_53_converges
#print axioms HM.StationaryDistributions.sixth_root_bounds
#print axioms HM.StationaryDistributions.price_pow_six
#print axioms HM.StationaryDistributions.table_8_2_prices
#print axioms HM.StationaryDistributions.huggett_calibration
#print axioms HM.StationaryDistributions.mobilityUS
#print axioms HM.StationaryDistributions.mobilityDE
#print axioms HM.StationaryDistributions.eq_8_54_diagonal
#print axioms HM.StationaryDistributions.eq_8_55_diagonal
#print axioms HM.StationaryDistributions.eq_8_54_8_55_sums
#print axioms HM.StationaryDistributions.eq_8_59_mean
#print axioms HM.StationaryDistributions.heerTredeP
#print axioms HM.StationaryDistributions.eq_8_60_row_sums
#print axioms HM.StationaryDistributions.eq_8_60_reentry
#print axioms HM.StationaryDistributions.eq_8_60_unemployment
#print axioms HM.StationaryDistributions.eq_8_60_printed_ergodic
#print axioms HM.StationaryDistributions.productivity_gini_values
#print axioms HM.StationaryDistributions.htUtil
#print axioms HM.StationaryDistributions.eq_8_64_deriv_c
#print axioms HM.StationaryDistributions.eq_8_64_deriv_l
#print axioms HM.StationaryDistributions.eq_8_65
#print axioms HM.StationaryDistributions.eq_8_65_solution
#print axioms HM.StationaryDistributions.eq_8_65_unique
#print axioms HM.StationaryDistributions.eq_8_65_corner
#print axioms HM.StationaryDistributions.residual_R1_zero_iff
#print axioms HM.StationaryDistributions.balanced_growth_eta_one
#print axioms HM.StationaryDistributions.eq_8_71_walras
#print axioms HM.StationaryDistributions.value_monotone_in_k
#print axioms HM.StationaryDistributions.table_8_3_rate
#print axioms HM.StationaryDistributions.problem_8_1_steady_state
#print axioms HM.StationaryDistributions.problem_8_4_rate_mono
#print axioms HM.StationaryDistributions.problem_8_6_labour
#print axioms HM.StationaryDistributions.SidrauskiSteadyState
#print axioms HM.StationaryDistributions.problem_8_7_superneutral
#print axioms HM.StationaryDistributions.problem_8_7_exists
#print axioms HM.StationaryDistributions.problem_8_7_printed_timing
#print axioms HM.StationaryDistributions.problem_8_7_resource
