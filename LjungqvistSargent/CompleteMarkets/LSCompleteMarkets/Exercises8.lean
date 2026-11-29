/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises3
import LSCompleteMarkets.Examples
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exercise 8.14 (Weill): CRRA risk sharing, spanning with bonds, and default

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.14, pp. 316–317.

Two types with CRRA utility `c^{1−γ}/(1−γ)` and endowments `y⁰ = (1 − s)ȳ⁰`, `y¹ = s ȳ¹`.

* (a) With constant shares `cʲ = αⱼ y`, the prices `q⁰_t = βᵗ π_t (y_t/y_0)^{−γ}` satisfy both
  types' first-order conditions with `μⱼ = (αⱼ y_0)^{−γ}` (`exercise_8_14_a`); `αⱼ` is type `j`'s
  share of the value of the aggregate endowment (`ls_alpha_wealth_share`, §8.6).
* (b) The same prices are those of the single-agent economy `(Ū, y)` with `Ū = E₀ Σ βᵗ u(c_t)`
  and the same `u`: its first-order condition holds whatever the distribution of endowments
  (`exercise_8_14_b`).
* (c)(iii) Two risk-free bonds (one- and two-period) span the two Arrow securities at `t + 1` iff
  the next-period price of the one-period bond differs across states, `p₁(0) ≠ p₁(1)`
  (`exercise_8_14_c`); without aggregate uncertainty `p₁ ≡ β` and they do not
  (`exercise_8_14_c_no_aggregate`).
* (d) With the deterministic alternation `s = 1, 0, 1, 0, …`: the wealths are
  `W¹ = ȳ¹/(1 − β²)` and `W⁰ = β (ȳ⁰/ȳ¹)^{−γ} ȳ⁰/(1 − β²)` (`exercise_8_14_d_wealth`), so
  `α₁ = 1/(1 + β (ȳ⁰/ȳ¹)^{1−γ})` (`exercise_8_14_d_share`); type 1 consumes the larger share iff
  `β (ȳ⁰/ȳ¹)^{1−γ} < 1`, which always holds for `γ ≤ 1` (`exercise_8_14_d_le_one`) but can fail
  for `γ > 1` (`exercise_8_14_d_counterexample`: `γ = 2`, `β = 1/2`, `ȳ⁰ = 1`, `ȳ¹ = 4`).
* (e) Default at `t = 1`: for `γ ≥ 1` the autarky value is `−∞` (zero consumption in even
  periods; `u(c) → −∞` as `c ↓ 0`, `exercise_8_14_e_never`), so type 0 never defaults; for
  `γ < 1` the contract and autarky values are `α₀^{1−γ}(ȳ₀^{1−γ} + β ȳ₁^{1−γ})/((1−γ)(1−β²))` and
  `ȳ₀^{1−γ}/((1−γ)(1−β²))` (`exercise_8_14_e_values`), and default can occur
  (`exercise_8_14_e_default`: `γ = 1/2`, `β = 1/4`, `ȳ⁰ = 1`, `ȳ¹ = 4`).

Correction. The exercise says "booms `y_t(1) = ȳ⁰`"; booms are `y_t(1) = ȳ¹`.
-/

namespace LS.CompleteMarkets

open Real Filter Topology

/-- LS, Exercise 8.14(a), p. 316: with `cʲ_t = αⱼ y_t` and `μⱼ = (αⱼ y₀)^{−γ}`, the prices
`q⁰_t = βᵗ π_t (y_t/y₀)^{−γ}` satisfy `βᵗ π_t (cʲ_t)^{−γ} = μⱼ q⁰_t` for every type `j`. -/
theorem exercise_8_14_a {γ bt pr α y0 yt : ℝ} (hα : 0 < α) (hy0 : 0 < y0) (hyt : 0 < yt) :
    bt * pr * (α * yt) ^ (-γ) = (α * y0) ^ (-γ) * (bt * pr * (yt / y0) ^ (-γ)) := by
  rw [mul_rpow hα.le hyt.le, mul_rpow hα.le hy0.le, div_rpow hyt.le hy0.le]
  have := rpow_pos_of_pos hy0 (-γ)
  field_simp

/-- LS, Exercise 8.14(b), p. 316: the representative consumer with the same CRRA `u`, consuming
the aggregate endowment, has the first-order condition `βᵗ π_t u'(y_t)/u'(y₀) = q⁰_t` — the same
prices, whatever the distribution of the endowment between the two types. -/
theorem exercise_8_14_b {γ bt pr y0 yt : ℝ} (hy0 : 0 < y0) (hyt : 0 < yt) :
    bt * pr * yt ^ (-γ) / y0 ^ (-γ) = bt * pr * (yt / y0) ^ (-γ) := by
  rw [div_rpow hyt.le hy0.le]; ring

/-- LS, Exercise 8.14(c)(iii), p. 317: at `t + 1` the one-period bond pays `1` in both states
and the two-period bond is worth `p₁(s_{t+1})`; the payoff matrix `[1 p₁(0); 1 p₁(1)]` is
invertible, so the two bonds span the two one-period Arrow securities, iff `p₁(0) ≠ p₁(1)`. -/
theorem exercise_8_14_c (p0 p1 : ℝ) :
    (!![1, p0; 1, p1] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 ↔ p0 ≠ p1 := by
  rw [Matrix.det_fin_two_of, sub_ne_zero]
  constructor
  · intro h h'; exact h (by rw [h']; ring)
  · intro h h'; exact h (by linarith)

/-- LS, Exercise 8.14(c), p. 317: the one-period bond price is
`p₁(s) = β Σ_{s'} π(s'|s) (y(s')/y(s))^{−γ}`; without aggregate uncertainty (`y` constant) it is
`β` in both states, so the two bonds do not span the Arrow securities. -/
theorem exercise_8_14_c_no_aggregate {β γ y : ℝ} (hy : 0 < y) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : ∀ s, ∑ s', P s s' = 1) (s : Fin 2) :
    β * ∑ s', P s s' * (y / y) ^ (-γ) = β ∧
      (!![1, β; 1, β] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  refine ⟨?_, by simp [Matrix.det_fin_two_of]⟩
  rw [div_self hy.ne', one_rpow]
  simp [hP s]

/-- LS, Exercise 8.14(d), p. 317: with `s = 1, 0, 1, 0, …` and `q_t = βᵗ (y_t/y₀)^{−γ}`
(`q_t = βᵗ` at even and `βᵗ x` at odd dates, `x = (ȳ⁰/ȳ¹)^{−γ}`), type 1's endowment
(`ȳ¹` at even dates) is worth `ȳ¹/(1 − β²)` and type 0's (`ȳ⁰` at odd dates)
`x ȳ⁰ β/(1 − β²)`. -/
theorem exercise_8_14_d_wealth {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x y0 y1 : ℝ) :
    HasSum (fun t ↦ β ^ t * (if t % 2 = 1 then 0 else y1)) (y1 * (1 - β ^ 2)⁻¹) ∧
      HasSum (fun t ↦ β ^ t * ls_ex89y2 (x * y0) t) (x * y0 * (β * (1 - β ^ 2)⁻¹)) :=
  ⟨ls_hasSum_even hβ0 hβ1 y1, ls_hasSum_odd hβ0 hβ1 (x * y0)⟩

/-- LS, Exercise 8.14(d), p. 317: type 1's share is
`α₁ = W¹/(W⁰ + W¹) = 1/(1 + β (ȳ⁰/ȳ¹)^{1−γ})`. -/
theorem exercise_8_14_d_share {β γ y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy0 : 0 < y0)
    (hy1 : 0 < y1) :
    y1 * (1 - β ^ 2)⁻¹ / ((y0 / y1) ^ (-γ) * y0 * (β * (1 - β ^ 2)⁻¹) + y1 * (1 - β ^ 2)⁻¹) =
      1 / (1 + β * (y0 / y1) ^ (1 - γ)) := by
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  have hr : 0 < y0 / y1 := div_pos hy0 hy1
  have e : (y0 / y1) ^ (1 - γ) = (y0 / y1) ^ (-γ) * (y0 / y1) := by
    rw [show 1 - γ = -γ + 1 by ring, rpow_add_one hr.ne']
  have hx := rpow_pos_of_pos hr (-γ)
  rw [e]
  field_simp
  ring

/-- LS, Exercise 8.14(d), p. 317: if `γ ≤ 1`, type 1 (whose endowment `ȳ¹ > ȳ⁰` comes first)
always consumes the larger share, `α₁ > 1/2`. -/
theorem exercise_8_14_d_le_one {β γ y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy0 : 0 < y0)
    (hy01 : y0 < y1) (hγ : γ ≤ 1) : 1 / 2 < 1 / (1 + β * (y0 / y1) ^ (1 - γ)) := by
  have hr : 0 < y0 / y1 := div_pos hy0 (hy0.trans hy01)
  have hr1 : y0 / y1 < 1 := (div_lt_one (hy0.trans hy01)).mpr hy01
  have hx : (y0 / y1) ^ (1 - γ) ≤ 1 := rpow_le_one hr.le hr1.le (by linarith)
  have hx0 := rpow_pos_of_pos hr (1 - γ)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

/-- LS, Exercise 8.14(d), p. 317: for `γ > 1` type 1 need not consume the larger share. With
`γ = 2`, `β = 1/2`, `ȳ⁰ = 1`, `ȳ¹ = 4`: `β (ȳ⁰/ȳ¹)^{1−γ} = 2`, so `α₁ = 1/3 < 1/2`. -/
theorem exercise_8_14_d_counterexample :
    1 / (1 + (1 / 2 : ℝ) * (1 / 4) ^ (1 - (2 : ℝ))) = 1 / 3 := by
  rw [show (1 : ℝ) - 2 = -1 by norm_num, rpow_neg_one]
  norm_num

/-- LS, Exercise 8.14(e), p. 317: for `γ > 1`, `u(c) = c^{1−γ}/(1−γ) → −∞` as `c ↓ 0`; autarky,
with zero consumption in every even period, is infinitely bad, so type 0 never defaults (for
`γ = 1`, `log c → −∞` likewise). -/
theorem exercise_8_14_e_never {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun c : ℝ ↦ c ^ (1 - γ) / (1 - γ)) (𝓝[>] 0) atBot ∧
      Tendsto log (𝓝[>] 0) atBot := by
  refine ⟨?_, tendsto_log_nhdsGT_zero⟩
  have h := tendsto_rpow_neg_nhdsGT_zero (y := 1 - γ) (by linarith)
  have e : ∀ c : ℝ, c ^ (1 - γ) / (1 - γ) = c ^ (1 - γ) * (1 - γ)⁻¹ := fun c ↦ div_eq_mul_inv _ _
  simp_rw [e]
  exact h.atTop_mul_const_of_neg (inv_lt_zero.mpr (by linarith))

/-- LS, Exercise 8.14(e), p. 317: for `0 < γ < 1` (`ρ = 1 − γ`), from `t = 1` the contract gives
`α₀ȳ⁰` at odd and `α₀ȳ¹` at even dates, autarky `ȳ⁰` and `0`; their values are
`α₀^ρ(ȳ⁰^ρ + β ȳ¹^ρ)/(ρ(1 − β²))` and `ȳ⁰^ρ/(ρ(1 − β²))`. -/
theorem exercise_8_14_e_values {β ρ a0 y0 y1 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hρ : 0 < ρ)
    (ha0 : 0 ≤ a0) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) :
    HasSum (fun k : ℕ ↦ β ^ k *
        ((if k % 2 = 1 then a0 * y1 else a0 * y0) ^ ρ / ρ))
      (a0 ^ ρ * (y0 ^ ρ + β * y1 ^ ρ) / (ρ * (1 - β ^ 2))) ∧
      HasSum (fun k : ℕ ↦ β ^ k * ((if k % 2 = 1 then 0 else y0) ^ ρ / ρ))
        (y0 ^ ρ / (ρ * (1 - β ^ 2))) := by
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  have hz : (0 : ℝ) ^ ρ = 0 := zero_rpow hρ.ne'
  constructor
  · have h := (ls_hasSum_even hβ0 hβ1 ((a0 * y0) ^ ρ / ρ)).add
      (ls_hasSum_odd hβ0 hβ1 ((a0 * y1) ^ ρ / ρ))
    convert h using 1
    · funext k; simp only [ls_ex89y2]; split_ifs <;> ring
    · rw [mul_rpow ha0 hy0, mul_rpow ha0 hy1]; field_simp
  · convert ls_hasSum_even hβ0 hβ1 (y0 ^ ρ / ρ) using 1
    · funext k; split_ifs <;> simp [hz]
    · field_simp

/-- LS, Exercise 8.14(e), p. 317: type 0 can gain by defaulting. With `γ = 1/2`, `β = 1/4`,
`ȳ⁰ = 1`, `ȳ¹ = 4`: `α₀ = 1 − α₁ = 1/9` and the contract value
`α₀^{1/2}(1 + β · 4^{1/2}) = 1/2` is below the autarky value `1^{1/2} = 1`. -/
theorem exercise_8_14_e_default :
    1 - 1 / (1 + (1 / 4 : ℝ) * (1 / 4) ^ (1 - (1 / 2 : ℝ))) = 1 / 9 ∧
      (1 / 9 : ℝ) ^ (1 / 2 : ℝ) * ((1 : ℝ) ^ (1 / 2 : ℝ) + 1 / 4 * (4 : ℝ) ^ (1 / 2 : ℝ)) =
        1 / 2 ∧ (1 / 2 : ℝ) < (1 : ℝ) ^ (1 / 2 : ℝ) := by
  have s4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  have s14 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [div_rpow (by norm_num) (by norm_num), s4, one_rpow]
  have s9 : (1 / 9 : ℝ) ^ (1 / 2 : ℝ) = 1 / 3 := by
    rw [div_rpow (by norm_num) (by norm_num), one_rpow,
      show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, s14]; norm_num
  · rw [s9, one_rpow, s4]; norm_num
  · rw [one_rpow]; norm_num

end LS.CompleteMarkets
