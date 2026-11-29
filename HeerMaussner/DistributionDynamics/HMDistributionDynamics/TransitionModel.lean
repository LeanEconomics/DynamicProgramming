/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMStationaryDistributions.HeterogeneousModel
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Example 9.3.1: prices, the balanced budget and labour supply (HM §9.3)

Heer and Maußner (HM), §9.2–9.3.1, pp. 486–500.

* Prices (9.6)–(9.7) with Cobb–Douglas technology, `r = α(L/K)^{1−α} − δ`,
  `w = (1 − α)(K/L)^α`: factor payments exhaust output net of depreciation,
  `wL + (r + δ)K = K^αL^{1−α}` (`ex_9_3_1_factor_income`).
* The balanced budget (9.4) and the replacement rate `ζ = b/((1 − τ)w)`, p. 492: the unique
  solution `τ = ζ(1 − N)w/(Y + ζ(1 − N)w)`, `b = ζwY/(Y + ζ(1 − N)w)`, with `0 ≤ τ < 1`
  (`p492_tax_closed_form`, `p492_tax_unit_interval`).
* Correction: Example 9.3.1 (p. 490) taxes `T = τ(wL + rK)`, but p. 492 and (9.4) tax
  `τK^αL^{1−α} = τY`; the bases differ by `δK` (`ex_9_3_1_tax_base`), so the two budgets give
  different tax rates whenever `δK > 0` (`ex_9_3_1_tax_rates_differ`).
* Correction: p. 492 prints `b = ζ(1 − τ)(1 − α)(K/L)^{−α}`; the wage is `(1 − α)(K/L)^α`, and the
  two agree only when `K = L` (`p492_b_printed`).
* The initial value function, p. 494: consuming current income forever is worth
  `Σβᵗu(y) = u(y)/(1 − β)` (`p494_initial_value`, from Ch 8's `alg_8_4_1_initial_value`).
* Labour supply with utility (9.14), `u = (c(1 − l)^θ)^{1−η}/(1 − η)`, p. 499: with
  `c = y + ωl` the derivative of the Cobb–Douglas aggregate `c(1 − l)^θ` in `l` vanishes iff
  `ω(1 − l) = θc` (`eq_9_14_foc`), so the interior labour supply is
  `l = (ω − θy)/((1 + θ)ω)` (`eq_9_14_labour_supply`), strictly decreasing in non-labour income
  `y` (`eq_9_14_labour_wealth`): labour supply depends on wealth, which is why (9.15) makes
  `L` depend on the distribution, pp. 499–500.
-/

namespace HM.DistributionDynamics

open Real

/-- HM, (9.7) with Example 9.3.1, p. 489: the interest rate `r = α(L/K)^{1−α} − δ`. -/
noncomputable def tm_r (α δ K L : ℝ) : ℝ := α * (L / K) ^ (1 - α) - δ

/-- HM, (9.6) with Example 9.3.1, p. 489: the wage `w = (1 − α)(K/L)^α`. -/
noncomputable def tm_w (α K L : ℝ) : ℝ := (1 - α) * (K / L) ^ α

/-- HM, Example 9.3.1, p. 489: factor payments exhaust output net of depreciation,
`wL + (r + δ)K = K^αL^{1−α}`. -/
theorem ex_9_3_1_factor_income {α δ K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    tm_w α K L * L + (tm_r α δ K L + δ) * K = K ^ α * L ^ (1 - α) := by
  have h1 : (K / L) ^ α * L = K ^ α * L ^ (1 - α) := by
    rw [div_rpow hK.le hL.le, rpow_sub hL, rpow_one]
    field_simp
  have h2 : (L / K) ^ (1 - α) * K = K ^ α * L ^ (1 - α) := by
    rw [div_rpow hL.le hK.le, rpow_sub hK, rpow_one]
    field_simp
  unfold tm_w tm_r
  linear_combination (1 - α) * h1 + α * h2

/-- HM, Example 9.3.1 (p. 490) against (9.4) and p. 492: the tax base `wL + rK` of the example
is output less depreciation, `τ(wL + rK) = τY − τδK`. -/
theorem ex_9_3_1_tax_base {α δ K L τ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    τ * (tm_w α K L * L + tm_r α δ K L * K) = τ * (K ^ α * L ^ (1 - α)) - τ * δ * K := by
  rw [← ex_9_3_1_factor_income (δ := δ) hK hL]
  ring

/-- HM, pp. 490 and 492: the two budget rules give different tax rates. If `τ₁Y = B` (p. 492)
and `τ₂(wL + rK) = B` (Example 9.3.1) with `B > 0` and `0 < δK < Y`, then `τ₂ > τ₁`. -/
theorem ex_9_3_1_tax_rates_differ {α δ K L τ₁ τ₂ B : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hδ : 0 < δ) (hB : 0 < B) (hY : δ * K < K ^ α * L ^ (1 - α))
    (h₁ : τ₁ * (K ^ α * L ^ (1 - α)) = B) (h₂ : τ₂ * (tm_w α K L * L + tm_r α δ K L * K) = B) :
    τ₁ < τ₂ := by
  have hb := ex_9_3_1_factor_income (α := α) (δ := δ) hK hL
  set Y := K ^ α * L ^ (1 - α)
  have hbase : tm_w α K L * L + tm_r α δ K L * K = Y - δ * K := by linarith
  rw [hbase] at h₂
  have hpos : 0 < Y - δ * K := by linarith
  have hYpos : 0 < Y := by nlinarith [mul_pos hδ hK]
  have ht1 : τ₁ = B / Y := by field_simp; linarith
  have ht2 : τ₂ = B / (Y - δ * K) := by field_simp; linarith
  rw [ht1, ht2]
  exact div_lt_div_of_pos_left hB hpos (by nlinarith [mul_pos hδ hK])

/-- HM, p. 492: the balanced budget `τY = (1 − N)b` with the replacement rate
`b = ζ(1 − τ)w` has the unique solution `τ = ζ(1 − N)w/(Y + ζ(1 − N)w)`,
`b = ζwY/(Y + ζ(1 − N)w)`. -/
theorem p492_tax_closed_form {Y N w ζ τ b : ℝ} (hD : Y + ζ * (1 - N) * w ≠ 0) :
    (τ * Y = (1 - N) * b ∧ b = ζ * (1 - τ) * w) ↔
      (τ = ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) ∧
        b = ζ * w * Y / (Y + ζ * (1 - N) * w)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hτ : τ = ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) := by
      rw [eq_div_iff hD]; rw [h2] at h1; linarith
    refine ⟨hτ, ?_⟩
    rw [h2, hτ]; field_simp; ring
  · rintro ⟨h1, h2⟩
    have hk : 1 - ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) = Y / (Y + ζ * (1 - N) * w) := by
      field_simp; ring
    constructor
    · rw [h1, h2]; field_simp
    · rw [h1, h2, mul_assoc ζ, hk]; field_simp

/-- HM, p. 492: with output `Y > 0`, wage `w ≥ 0`, replacement rate `ζ ≥ 0` and employment
`N ≤ 1`, the budget-balancing tax rate lies in `[0, 1)`. -/
theorem p492_tax_unit_interval {Y N w ζ : ℝ} (hY : 0 < Y) (hw : 0 ≤ w) (hζ : 0 ≤ ζ)
    (hN : N ≤ 1) :
    0 ≤ ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) ∧ ζ * (1 - N) * w / (Y + ζ * (1 - N) * w) < 1 := by
  have h0 : 0 ≤ ζ * (1 - N) * w := mul_nonneg (mul_nonneg hζ (by linarith)) hw
  have hD : 0 < Y + ζ * (1 - N) * w := by linarith
  refine ⟨div_nonneg h0 hD.le, ?_⟩
  rw [div_lt_one hD]; linarith

/-- HM, p. 492, printed formula: `b = ζ(1 − τ)(1 − α)(K/L)^{−α}` equals the replacement rule
`b = ζ(1 − τ)w`, `w = (1 − α)(K/L)^α`, only if `K = L` (for `0 < α < 1`, `ζ(1 − τ) ≠ 0`);
the exponent should be `α`. -/
theorem p492_b_printed {α ζ τ K L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hζ : ζ * (1 - τ) ≠ 0)
    (hK : 0 < K) (hL : 0 < L)
    (h : ζ * (1 - τ) * (1 - α) * (K / L) ^ (-α) = ζ * (1 - τ) * tm_w α K L) : K = L := by
  have hx : 0 < K / L := div_pos hK hL
  have hy : 0 < (K / L) ^ α := rpow_pos_of_pos hx α
  have h1 : (1 - α) ≠ 0 := by linarith
  have h2 : ((K / L) ^ α)⁻¹ = (K / L) ^ α := by
    rw [← rpow_neg hx.le]
    unfold tm_w at h
    have := mul_left_cancel₀ (mul_ne_zero hζ h1) (by linarith [h] : ζ * (1 - τ) * (1 - α) *
      (K / L) ^ (-α) = ζ * (1 - τ) * (1 - α) * (K / L) ^ α)
    exact this
  have hsq : (K / L) ^ α * (K / L) ^ α = 1 := by
    calc (K / L) ^ α * (K / L) ^ α = ((K / L) ^ α)⁻¹ * (K / L) ^ α := by rw [h2]
      _ = 1 := inv_mul_cancel₀ hy.ne'
  have hone : (K / L) ^ α = 1 := by nlinarith
  rcases lt_trichotomy (K / L) 1 with hlt | heq | hgt
  · have := rpow_lt_one hx.le hlt hα0; linarith
  · rw [div_eq_one_iff_eq hL.ne'] at heq; exact heq
  · have := one_lt_rpow hgt hα0; linarith

/-- HM, p. 494: the initial value function of Algorithm 9.3.1 is the value of consuming
current income `y` forever, `Σβᵗu(y) = u(y)/(1 − β)` (Ch 8's `alg_8_4_1_initial_value`). -/
theorem p494_initial_value {β uy : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * uy) (uy / (1 - β)) := by
  have := HM.StationaryDistributions.alg_8_4_1_initial_value (u := uy) h0 h1
  rwa [one_div_mul_eq_div] at this

/-- HM, (9.14), p. 499: with consumption `c = y + ωl` (non-labour income `y`, net wage `ω`),
the Cobb–Douglas aggregate `φ(l) = c(1 − l)^θ` of (9.14) has derivative
`ω(1 − l)^θ − θc(1 − l)^{θ−1}` at `l < 1`, which vanishes iff `ω(1 − l) = θc` (the
intratemporal condition `u_l/u_c = θc/(1 − l) = ω`). -/
theorem eq_9_14_foc {θ y ω l : ℝ} (hl : l < 1) :
    HasDerivAt (fun x => (y + ω * x) * (1 - x) ^ θ)
      (ω * (1 - l) ^ θ - θ * (y + ω * l) * (1 - l) ^ (θ - 1)) l ∧
    (ω * (1 - l) ^ θ - θ * (y + ω * l) * (1 - l) ^ (θ - 1) = 0 ↔
      ω * (1 - l) = θ * (y + ω * l)) := by
  have hpos : 0 < 1 - l := by linarith
  constructor
  · have h1 : HasDerivAt (fun x => y + ω * x) ω l := by
      simpa using ((hasDerivAt_id l).const_mul ω).const_add y
    have h2 : HasDerivAt (fun x => 1 - x) (-1) l := by
      simpa using (hasDerivAt_id l).const_sub 1
    have h3 : HasDerivAt (fun x => (1 - x) ^ θ) (-1 * θ * (1 - l) ^ (θ - 1)) l :=
      h2.rpow_const (Or.inl hpos.ne')
    convert h1.mul h3 using 1
    ring
  · have hp : (1 - l) ^ θ = (1 - l) ^ (θ - 1) * (1 - l) := by
      rw [← rpow_add_one hpos.ne']; ring_nf
    have hq : 0 < (1 - l) ^ (θ - 1) := rpow_pos_of_pos hpos _
    rw [hp]
    constructor
    · intro h
      have : (1 - l) ^ (θ - 1) * (ω * (1 - l) - θ * (y + ω * l)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    · intro h
      have : ω * ((1 - l) ^ (θ - 1) * (1 - l)) = (1 - l) ^ (θ - 1) * (ω * (1 - l)) := by ring
      rw [this, h]; ring

/-- HM, (9.14)–(9.15), pp. 499–500: the interior labour supply solving `ω(1 − l) = θ(y + ωl)`
is `l = (ω − θy)/((1 + θ)ω)`. -/
theorem eq_9_14_labour_supply {θ y ω l : ℝ} (hω : ω ≠ 0) (hθ : 1 + θ ≠ 0) :
    ω * (1 - l) = θ * (y + ω * l) ↔ l = (ω - θ * y) / ((1 + θ) * ω) := by
  rw [eq_div_iff (mul_ne_zero hθ hω)]
  constructor <;> intro h <;> linarith

/-- HM, pp. 499–500: individual labour supply `l = (ω − θy)/((1 + θ)ω)` is strictly decreasing
in non-labour income `y` (which contains wealth `(1 + (1 − τ)r)a`) when `θ, ω > 0`: labour
supply depends on individual wealth, so aggregate labour (9.15) depends on the distribution. -/
theorem eq_9_14_labour_wealth {θ ω : ℝ} (hθ : 0 < θ) (hω : 0 < ω) :
    StrictAnti fun y : ℝ => (ω - θ * y) / ((1 + θ) * ω) := by
  intro y₁ y₂ h
  have hD : 0 < (1 + θ) * ω := by positivity
  exact div_lt_div_of_pos_right (by nlinarith) hD

end HM.DistributionDynamics
