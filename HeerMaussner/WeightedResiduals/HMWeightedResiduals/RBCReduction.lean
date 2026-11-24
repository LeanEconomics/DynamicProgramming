/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The benchmark model reduced to the policy function for hours

HM, §5.2.1, pp. 232–235, and §5.3.3, pp. 248–249. Given hours `L_t = h^L(k_t, z_t)`, the
system (5.1a)–(5.1g) determines all other variables of the benchmark business cycle model, so
the Euler equation (5.1h) becomes a functional equation in `h^L` alone (`n(u) = 1`).

Proved:
* given `(k, Z, L)` with `L < 1`, the equations (5.1a)–(5.1g) hold iff
  `y = Zk^αL^{1−α}`, `w = (1 − α)y/L`, `r = αy/k`, `c = w(1 − L)/θ`, `i = y − c`,
  `k' = ((1 − δ)k + i)/a` and `λ = c^{−η}(1 − L)^{θ(1−η)}`: the recursive solution exists and is
  unique (`eq_5_1_reduction`);
* the residual (5.2b) is zero iff the Euler equation (5.1h) holds, for any expectation operator
  (`eq_5_2b`);
* beyond the text (the book only says the hours equation of p. 249 "must be solved
  numerically"): written as `λ^{−1/η} = ((1 − α)Zk^α/θ) L^{−α}(1 − L)^e` with
  `e = 1 − θ(1 − η)/η`, its right side is strictly decreasing in `L ∈ (0, 1)` when `e > 0`
  (in particular for `η ≥ 1`), so it has at most one root (`rbc_hours_strictAnti`,
  `rbc_hours_at_most_one`, `rbc_hours_exponent_pos`).
-/

namespace HM.WeightedResiduals

open Real

/-- **HM, (5.1a)–(5.1g)**, pp. 233–234: given `k`, `Z`, hours `L < 1`, `θ > 0` and
`a ≠ 0`, the seven equations hold iff output, the wage, the rental rate, consumption,
investment, next-period capital and marginal utility are given by the recursive solution of
p. 233. -/
theorem eq_5_1_reduction {α δ η θ a k Z L y w r c i k' lam : ℝ} (hL1 : L < 1) (hθ : 0 < θ)
    (ha : a ≠ 0) :
    (0 = c ^ (-η) * (1 - L) ^ (θ * (1 - η)) - lam ∧ 0 = θ * c - w * (1 - L) ∧
      0 = y - Z * k ^ α * L ^ (1 - α) ∧ 0 = w - (1 - α) * y / L ∧ 0 = r - α * y / k ∧
      0 = y - c - i ∧ 0 = a * k' - (1 - δ) * k - i) ↔
    (y = Z * k ^ α * L ^ (1 - α) ∧ w = (1 - α) * y / L ∧ r = α * y / k ∧
      c = w * (1 - L) / θ ∧ i = y - c ∧ k' = ((1 - δ) * k + i) / a ∧
      lam = c ^ (-η) * (1 - L) ^ (θ * (1 - η))) := by
  have h1L : 0 < 1 - L := by linarith
  constructor
  · rintro ⟨ha', hb, hc, hd, he, hf, hg⟩
    refine ⟨by linarith, by linarith, by linarith, ?_, by linarith, ?_, by linarith⟩
    · field_simp
      linarith
    · field_simp
      linarith
  · rintro ⟨hy, hw, hr, hc, hi, hk', hlam⟩
    refine ⟨by linarith, ?_, by linarith, by linarith, by linarith, by linarith, ?_⟩
    · rw [hc]
      field_simp
      ring
    · rw [hk']
      field_simp
      ring

/-- **HM, (5.2b)**, p. 234: with `rhs = E_t λ_{t+1}(1 − δ + r_{t+1})` (5.2a), the residual
`hλ − βa^{−η} rhs` vanishes iff the Euler equation (5.1h) `0 = λ_t − βa^{−η} E_t λ_{t+1}(1 − δ +
r_{t+1})` holds; for a finite-state expectation `E_t X = ∑ pⱼXⱼ`. -/
theorem eq_5_2b {n : ℕ} (β a η lam δ : ℝ) (p lam' r' : Fin n → ℝ) :
    lam - β * a ^ (-η) * (∑ j, p j * (lam' j * (1 - δ + r' j))) = 0 ↔
      lam = β * a ^ (-η) * ∑ j, p j * (lam' j * (1 - δ + r' j)) := sub_eq_zero

/-- The exponent `e = 1 − θ(1 − η)/η` of `(1 − L)` in the hours equation is positive when
`η ≥ 1` (`θ > 0`). -/
theorem rbc_hours_exponent_pos {θ η : ℝ} (hθ : 0 < θ) (hη : 1 ≤ η) : 0 < 1 - θ * (1 - η) / η := by
  have hη0 : 0 < η := by linarith
  have : θ * (1 - η) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη0.le
  linarith

/-- Beyond the text (p. 249): for `α > 0` and `e > 0`, `L ↦ L^{−α}(1 − L)^e` is strictly
decreasing on `(0, 1)`. -/
theorem rbc_hours_strictAnti {α e : ℝ} (hα : 0 < α) (he : 0 < e) :
    StrictAntiOn (fun L : ℝ => L ^ (-α) * (1 - L) ^ e) (Set.Ioo 0 1) := by
  intro L₁ h₁ L₂ h₂ h12
  have ha : L₂ ^ (-α) < L₁ ^ (-α) := Real.rpow_lt_rpow_of_neg h₁.1 h12 (by linarith)
  have hb : (1 - L₂) ^ e < (1 - L₁) ^ e :=
    Real.rpow_lt_rpow (by linarith [h₂.2]) (by linarith) he
  have hpa : 0 < L₂ ^ (-α) := Real.rpow_pos_of_pos h₂.1 _
  have hpb : 0 < (1 - L₂) ^ e := Real.rpow_pos_of_pos (by linarith [h₂.2]) _
  exact mul_lt_mul'' ha hb hpa.le hpb.le

/-- Beyond the text (p. 249): the hours equation `λ^{−1/η} = A L^{−α}(1 − L)^e`, `A ≠ 0`,
has at most one root `L ∈ (0, 1)` when `α > 0` and `e > 0`. -/
theorem rbc_hours_at_most_one {α e A rhs L₁ L₂ : ℝ} (hα : 0 < α) (he : 0 < e) (hA : A ≠ 0)
    (h₁ : L₁ ∈ Set.Ioo (0 : ℝ) 1) (h₂ : L₂ ∈ Set.Ioo (0 : ℝ) 1)
    (e₁ : rhs = A * (L₁ ^ (-α) * (1 - L₁) ^ e)) (e₂ : rhs = A * (L₂ ^ (-α) * (1 - L₂) ^ e)) :
    L₁ = L₂ := by
  have h : L₁ ^ (-α) * (1 - L₁) ^ e = L₂ ^ (-α) * (1 - L₂) ^ e :=
    mul_left_cancel₀ hA (e₁.symm.trans e₂)
  exact (rbc_hours_strictAnti hα he).injOn h₁ h₂ h

end HM.WeightedResiduals
