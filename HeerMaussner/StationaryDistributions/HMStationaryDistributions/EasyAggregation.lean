/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import IncompleteMarkets.AYComputation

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
