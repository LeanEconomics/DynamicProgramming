/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Tallarini

/-!
# Costs of aggregate fluctuations

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.9, pp. 584–587.

* (14.9.1): `E exp(µ + σ_cε) = exp(µ + σ_c²/2)`, so the deterministic process growing at
  `µ + σ_c²/2` has the same expected growth (`eq_14_9_1`).
* (14.9.2): with `θ^{−1} = −(1−γ)(1−β)` the risk-sensitive value (14.7.9) is
  `U = β/(1−β)²(µ + σ_c²(1−γ)/2) + c/(1−β)` (`eq_14_9_2`); for the deterministic process it is
  `β/(1−β)²(µ + σ_c²/2) + c^d/(1−β)` (`fluct_deterministic_value`).
* (14.9.3): equating the two values, `c₀ − c₀^d = β/(1−β) · γσ_c²/2`, proportional to `γ`
  (`eq_14_9_3`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.9.1), p. 585: `E exp(µ + σ_cε) = exp(µ + σ_c²/2)`. -/
theorem eq_14_9_1 {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (μ σ : ℝ) :
    ∫ ω, Real.exp (μ + σ * ε ω) ∂P = Real.exp (μ + σ ^ 2 / 2) :=
  lognormal_integral_exp_affine hε μ σ

/-- LS, (14.9.2), p. 585: with `θ` from (14.7.5) the constant of (14.7.9) is
`β/(1−β)²(µ + σ_c²(1−γ)/2)`. -/
theorem eq_14_9_2 {β γ : ℝ} (hβ : β ≠ 1) (hγ : γ ≠ 1) (μ σ : ℝ) :
    β / (1 - β) ^ 2 * (μ - σ ^ 2 / (2 * tallarini_theta β γ * (1 - β))) =
      β / (1 - β) ^ 2 * (μ + σ ^ 2 * (1 - γ) / 2) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  have h2 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  unfold tallarini_theta
  field_simp
  ring

/-- LS, p. 585: for the deterministic process `c^d_{t+1} = c^d_t + µ + σ_c²/2`, the linear value
`U^d = β/(1−β)²(µ + σ_c²/2) + c^d/(1−β)` solves the risk-sensitive recursion (any `θ ≠ 0`). -/
theorem fluct_deterministic_value {β θ : ℝ} (hβ : β ≠ 1) (hθ : θ ≠ 0) (μ σ c : ℝ) :
    β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * c =
      c - β * θ * Real.log (Real.exp
        (-(β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * (μ + σ ^ 2 / 2 + c)) / θ)) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  rw [Real.log_exp]
  field_simp
  ring

/-- LS, (14.9.3), p. 585: equating the time-0 values of the deterministic and the random-walk
processes, `c₀ − c₀^d = β/(1−β) · γσ_c²/2`: the cost of fluctuations is proportional to `γ`. -/
theorem eq_14_9_3 {β γ μ σ c₀ c₀d : ℝ} (hβ : β ≠ 1)
    (h : β / (1 - β) ^ 2 * (μ + σ ^ 2 / 2) + 1 / (1 - β) * c₀d =
      β / (1 - β) ^ 2 * (μ + σ ^ 2 * (1 - γ) / 2) + 1 / (1 - β) * c₀) :
    c₀ - c₀d = β / (1 - β) * (γ * σ ^ 2 / 2) := by
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.2 (Ne.symm hβ)
  field_simp at h ⊢
  linear_combination -h

end LS.AssetPricingEmpirics
