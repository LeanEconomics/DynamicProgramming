/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import HMDifferentiationIntegration

/-!
# Variable disaster size, conditional and time-varying disaster probability

HM, §5.7.5–§5.7.6, pp. 294–304.

Proved:
* footnote 23 and (5.69): a stationary Gaussian AR(1) `ω̂_t = ρω̂_{t−1} + ε_t`, `|ρ| < 1`, has
  variance `σ²/(1 − ρ²)`, and for `ω̂ ∼ N(0, σ²/(1 − ρ²))`,
  `E(ω_t) = ω̄E e^{ω̂} = ω̄e^{σ²/(2(1−ρ²))}` (`dx_ar1_variance`, `dx_lognormal_mean`, `eq_5_69`);
  the same formula gives `E p_t = p̄e^{σ_p²/(2(1−ρ_p²))}` (p. 300);
* p. 302: Table 5.12 sets `σ_ω = 0.025` against `0.67` in Table 5.10, so the expected disaster
  size is below `0.1251` (Table 5.12) but above `0.153` (Table 5.11 rows five–six with
  `ω̄ = 0.125`): the text's claim that they are the same is false (`dx_expected_size`);
* (5.75): the two-state chain has stationary disaster probability `p₀/(1 − p₁ + p₀)`; it is iid
  (the model (5.36)) iff `p₁ = p₀`; the "constant probability" case `p₁ = 0` of p. 297 and
  Tables 5.11–5.13 violates the stated `p₁ > p₀` and is not iid (`eq_5_75_stationary`,
  `eq_5_75_iid_iff`, `eq_5_75_p1_zero`);
* (5.77): the transition probabilities lie in `[0, 1]` and each row sums to one (`eq_5_77`);
* p. 301: the printed `E_t m_{t+1}` weights the two disaster branches by `1 − p_t` and
  `max{p₁, p_t}`; these sum to more than one when `p₁ > p_t` (`dx_weights_printed`); the
  consistent weights are `1 − p_t, p_t` after a normal period and `1 − max{p₁, p_t}`,
  `max{p₁, p_t}` after a disaster;
* p. 301: the triple Gauss–Hermite weights `νⱼ₁νⱼ₂νⱼ₃/π^{3/2}` sum to one (`dx_triple_weights`);
* p. 302: the degree-5 rule (14.38) in the `n = 3` shock dimensions has `2n² + 1 = 19` nodes,
  not `(n_s − 1)² + 1 = 10`; the rule (14.40) used for Table 5.13 has `2n + 2ⁿ = 14`
  (`dx_monomial_count`).
-/

namespace HM.WeightedResiduals

open Real MeasureTheory

/-- HM, footnote 23, p. 295: the variance `v` of a stationary AR(1) `ω̂_t = ρω̂_{t−1} + ε_t` with
innovation variance `σ²` and `|ρ| < 1` solves `v = ρ²v + σ²`, i.e. `v = σ²/(1 − ρ²)`. -/
theorem dx_ar1_variance {ρ σ v : ℝ} (hρ : |ρ| < 1) :
    v = ρ ^ 2 * v + σ ^ 2 ↔ v = σ ^ 2 / (1 - ρ ^ 2) := by
  have h : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  rw [eq_div_iff h.ne']
  constructor <;> intro h' <;> linarith

/-- HM, footnote 23, p. 295: if `ln X ∼ N(0, v)` then `E X = e^{v/2}` (Mathlib's Gaussian moment
generating function). -/
theorem dx_lognormal_mean (v : NNReal) :
    ∫ x, Real.exp x ∂(ProbabilityTheory.gaussianReal 0 v) = Real.exp ((v : ℝ) / 2) := by
  have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := v)) 1
  simp only [ProbabilityTheory.mgf, id, one_mul, zero_add, one_pow, mul_one] at h
  exact h

/-- **HM, (5.69)**, p. 295: with `ω_t = ω̄e^{ω̂_t}` and the stationary `ω̂_t ∼ N(0, σ²/(1 − ρ²))`,
the expected disaster size is `E(ω_t) = ω̄e^{0.5σ²/(1−ρ²)}`. -/
theorem eq_5_69 (ωbar : ℝ) {ρ σ : ℝ} (hρ : |ρ| < 1) :
    ∫ x, ωbar * Real.exp x
        ∂(ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2 / (1 - ρ ^ 2)))) =
      ωbar * Real.exp (0.5 * σ ^ 2 / (1 - ρ ^ 2)) := by
  have h : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ρ]
    linarith
  rw [integral_const_mul, dx_lognormal_mean, Real.coe_toNNReal _ (by positivity)]
  congr 2
  ring

/-- Correction to HM, p. 302: with `ω̄ = 0.125` the expected disaster size `ω̄e^{0.5σ_ω²}`
(`ρ_ω = 0`) is below `0.1251` for Table 5.12's `σ_ω = 0.025`, but above `0.153` for the
`σ_ω = 0.67` of Table 5.10 used in rows five–six of Table 5.11. -/
theorem dx_expected_size :
    0.125 * Real.exp (0.5 * 0.025 ^ 2) < (0.1251 : ℝ) ∧
      (0.153 : ℝ) < 0.125 * Real.exp (0.5 * 0.67 ^ 2) := by
  constructor
  · have hx : (0.5 : ℝ) * 0.025 ^ 2 < 1 := by norm_num
    have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 0.5 * 0.025 ^ 2) hx
    have : (0.125 : ℝ) * (1 / (1 - 0.5 * 0.025 ^ 2)) < 0.1251 := by norm_num
    nlinarith
  · have h := Real.add_one_le_exp (0.5 * 0.67 ^ 2 : ℝ)
    nlinarith

/-- **HM, (5.75)**, p. 296: the two-state chain with `Prob(d' = 1 | d = 0) = p₀`,
`Prob(d' = 1 | d = 1) = p₁` has the stationary disaster probability `π₁ = p₀/(1 − p₁ + p₀)`:
`π₁ = (1 − π₁)p₀ + π₁p₁`. -/
theorem eq_5_75_stationary {p₀ p₁ : ℝ} (h : 1 - p₁ + p₀ ≠ 0) :
    p₀ / (1 - p₁ + p₀) = (1 - p₀ / (1 - p₁ + p₀)) * p₀ + p₀ / (1 - p₁ + p₀) * p₁ := by
  field_simp
  ring

/-- HM, (5.36) and (5.75), pp. 277 and 296: the chain (5.75) is the iid model (5.36) — both rows
of the transition matrix equal — iff `p₁ = p₀`. -/
theorem eq_5_75_iid_iff {p₀ p₁ : ℝ} : (p₀ = p₁ ∧ 1 - p₀ = 1 - p₁) ↔ p₁ = p₀ := by
  constructor
  · rintro ⟨h, -⟩
    exact h.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Correction to HM, p. 297: the "constant probability" case `p₁ = 0` (Tables 5.11–5.13, with
`p₀ = 0.0043`) violates the requirement `p₁ > p₀` of (5.75), and it is not the iid model (5.36)
(which needs `p₁ = p₀`): every disaster ends after one period. -/
theorem eq_5_75_p1_zero : ¬ ((0 : ℝ) > 0.0043) ∧ (0 : ℝ) ≠ 0.0043 := by
  norm_num

/-- **HM, (5.77)**, p. 300: for `p_t ≥ 0` and `p₁ ∈ [0, 1]` the transition probabilities
`min{p_t, 1}` and `max{p₁, min{p_t, 1}}` lie in `[0, 1]`, and so do their complements. -/
theorem eq_5_77 {pt p₁ : ℝ} (hpt : 0 ≤ pt) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    (0 ≤ min pt 1 ∧ min pt 1 ≤ 1) ∧ (0 ≤ max p₁ (min pt 1) ∧ max p₁ (min pt 1) ≤ 1) ∧
      (0 ≤ 1 - min pt 1 ∧ 0 ≤ 1 - max p₁ (min pt 1)) := by
  have h1 : 0 ≤ min pt 1 := le_min hpt zero_le_one
  have h2 : min pt 1 ≤ 1 := min_le_right _ _
  have h3 : max p₁ (min pt 1) ≤ 1 := max_le hp₁1 h2
  exact ⟨⟨h1, h2⟩, ⟨le_max_of_le_left hp₁0, h3⟩, ⟨by linarith, by linarith⟩⟩

/-- Correction to HM, p. 301: the printed `E_t m_{t+1}` weights the no-disaster branch by
`1 − p_t` and the disaster branch by `max{p₁, p_t}`; when `p₁ > p_t` these sum to more than one
(e.g. `p₁ = 0.4`, `p_t = 0.0043`, Table 5.13), so the formula is not an expectation. The
consistent weights after a disaster are `1 − max{p₁, p_t}` and `max{p₁, p_t}`. -/
theorem dx_weights_printed {pt p₁ : ℝ} (h : pt < p₁) :
    1 < (1 - pt) + max p₁ pt ∧ (1 - max p₁ pt) + max p₁ pt = 1 ∧
      (1 - (0.0043 : ℝ)) + max 0.4 0.0043 = 1.3957 := by
  refine ⟨?_, by ring, by norm_num⟩
  rw [max_eq_left h.le]
  linarith

/-- HM, p. 301: if the one-dimensional Gauss–Hermite weights satisfy `∑ νⱼ = √π`, the product
weights `νⱼ₁νⱼ₂νⱼ₃/π^{3/2}` of the triple sum sum to one. -/
theorem dx_triple_weights {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ j, ν j = √π) :
    ∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃ / (√π) ^ 3 = 1 := by
  have hs : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have e : ∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃ / (√π) ^ 3 =
      (∑ j₁, ∑ j₂, ∑ j₃, ν j₁ * ν j₂ * ν j₃) / (√π) ^ 3 := by
    simp only [Finset.sum_div]
  rw [e]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hν]
  field_simp

/-- Correction to HM, p. 302: for the `n = 3` shocks `(z, ω̂, p̂)` of the full model, the
degree-5 rule (14.38) has `2n² + 1 = 19` nodes (`eq_14_38_card`), not `(n_s − 1)² + 1 = 10`;
the rule (14.40) named for Table 5.13 has `2n + 2ⁿ = 14`. -/
theorem dx_monomial_count (s : ℝ) :
    1 + 2 * (3 : ℝ) + HM.DifferentiationIntegration.msPairSum (n := 3) s (fun _ => 1) = 19 ∧
      ((4 - 1) ^ 2 + 1 : ℕ) = 10 ∧ (19 : ℕ) ≠ 10 ∧ 2 * 3 + 2 ^ 3 = 14 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have h := HM.DifferentiationIntegration.eq_14_38_card (n := 3) (by norm_num) s
  norm_num at h ⊢
  linarith

end HM.WeightedResiduals
