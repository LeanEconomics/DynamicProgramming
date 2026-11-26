/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.IncompleteMarkets
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Appendix C.3: "beneficial" market incompleteness

Ljungqvist and Sargent (LS), Chapter 8, Appendix C.3, pp. 301–304.

Both consumers have logarithmic utility and the same discount factor `β`; the single asset pays
the aggregate endowment; consumer 2 owns `Y₀` at date 0 and consumer 1 owns `Y_t` for `t ≥ 1`.

* Complete markets with correct beliefs: the Arrow–Debreu prices (8.C.15)
  `q⁰_t = βᵗ π_t [λᵢY_t]⁻¹/[λᵢY₀]⁻¹ = βᵗ π_t Y₀/Y_t` (`eq_8_C_15`), the date-`t` value of the
  endowment `Σ_{sᵗ} q⁰_t Y_t = βᵗ Y₀` (`ls_date_value`), and the wealth shares (8.C.16)
  `λ₂ = Y₀/(Y₀ + Σ_{t≥1} Σ_{sᵗ} q⁰_t Y_t) = 1 − β`, `λ₁ = β` (`eq_8_C_16`).
* Incomplete markets: consumer 2's Euler equation (8.C.6) at the conjectured shares gives
  `p_t = βY_t` (8.C.17) (`eq_8_C_17`); then `b²_{t+1} = βa²_t/p_t = 1` and `a²_{t+1} = Y_{t+1}`
  (`ls_beneficial_asset`), and the conjectured allocation `(c¹, c²) = (βY, (1−β)Y)` with
  `b² = 1 = −b¹` satisfies both consumers' Euler equations whatever their beliefs (footnote 23),
  both budget constraints and market clearing at every node (`ls_beneficial_node`,
  `ls_beneficial_date0`). So the incomplete-markets allocation equals the complete-markets one
  with correct beliefs, `c²/c¹ = (1−β)/β` constant.
-/

namespace LS.CompleteMarkets

open Finset

/-- LS, (8.C.15), p. 302: with logarithmic utility and constant consumption shares `λᵢY_t`, the
Arrow–Debreu prices with numeraire date-0 consumption are
`q⁰_t = βᵗ π_t [λᵢY_t]⁻¹ / [λᵢY₀]⁻¹ = βᵗ π_t Y₀ / Y_t`. -/
theorem eq_8_C_15 {β pt lam Y0 Yt : ℝ} {t : ℕ} (hlam : 0 < lam) (hY0 : 0 < Y0) (hYt : 0 < Yt) :
    β ^ t * pt * ((lam * Yt)⁻¹ / (lam * Y0)⁻¹) = β ^ t * pt * (Y0 / Yt) := by
  congr 1
  field_simp

/-- LS, p. 302: the value at the prices (8.C.15) of the date-`t` endowment is
`Σ_{sᵗ} q⁰_t(sᵗ) Y_t(sᵗ) = βᵗ Y₀`, because `Σ_{sᵗ} π_t(sᵗ) = 1`. -/
theorem ls_date_value {H : Type*} [Fintype H] {β Y0 : ℝ} (t : ℕ) {pt Yt : H → ℝ}
    (hpt1 : ∑ h, pt h = 1) (hYt : ∀ h, 0 < Yt h) :
    ∑ h, β ^ t * pt h * (Y0 / Yt h) * Yt h = β ^ t * Y0 := by
  have e : ∀ h, β ^ t * pt h * (Y0 / Yt h) * Yt h = β ^ t * Y0 * pt h := fun h ↦ by
    have := (hYt h).ne'; field_simp
  simp only [e, ← mul_sum, hpt1, mul_one]

/-- LS, (8.C.16), p. 302: consumer 1's wealth `Σ_{t≥1} Σ_{sᵗ} q⁰_t Y_t = βY₀/(1−β)`, so consumer
2's share of aggregate wealth is `λ₂ = Y₀/(Y₀ + βY₀/(1−β)) = 1 − β`, and consumer 1's is
`λ₁ = β`. Histories of date `t` form a finite type `H t` with probabilities `pt t` summing to one
and endowments `Y t > 0`. -/
theorem eq_8_C_16 {H : ℕ → Type*} [∀ t, Fintype (H t)] {β Y0 : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hY0 : 0 < Y0) (pt Y : ∀ t, H t → ℝ) (hpt1 : ∀ t, ∑ h, pt t h = 1)
    (hY : ∀ t h, 0 < Y t h) :
    (∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h) =
        β * Y0 / (1 - β) ∧
      Y0 / (Y0 + ∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) *
        Y (t + 1) h) = 1 - β ∧
      1 - Y0 / (Y0 + ∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) *
        Y (t + 1) h) = β := by
  have h1β : 0 < 1 - β := by linarith
  have hw : (∑' t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h) =
      β * Y0 / (1 - β) := by
    have e : ∀ t : ℕ, ∑ h, β ^ (t + 1) * pt (t + 1) h * (Y0 / Y (t + 1) h) * Y (t + 1) h =
        β * Y0 * β ^ t := fun t ↦ by
      rw [ls_date_value (t + 1) (hpt1 (t + 1)) (hY (t + 1)), pow_succ]; ring
    simp only [e]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_mul_inv]
  refine ⟨hw, ?_, ?_⟩ <;> rw [hw]
  · field_simp; ring
  · have : Y0 / (Y0 + β * Y0 / (1 - β)) = 1 - β := by field_simp; ring
    rw [this]; ring

/-- LS, (8.C.17), p. 303: consumer 2's Euler equation (8.C.6) at the conjectured consumption
`c² = λ₂Y` gives the asset price `p_t = β Y_{t+1}(s̃)[λ₂Y_{t+1}(s̃)]⁻¹ / [λ₂Y_t]⁻¹ = βY_t`. -/
theorem eq_8_C_17 {β lam2 Yt Yn : ℝ} (hlam : 0 < lam2) (hYt : 0 < Yt) (hYn : 0 < Yn) :
    β * (Yn * (lam2 * Yn)⁻¹) / (lam2 * Yt)⁻¹ = β * Yt := by
  field_simp

/-- LS, p. 303: at the price `p_t = βY_t`, consumer 2's rule (8.C.5b) buys
`b²_{t+1} = βa²_t/p_t = 1` unit when `a²_t = Y_t`, so next period's wealth (8.C.3) is
`a²_{t+1} = μ_{t+1} b²_{t+1} + 0 = Y_{t+1}`, and consumption (8.C.5a) is `(1−β)Y_t`. -/
theorem ls_beneficial_asset {β Yt Yn : ℝ} (hβ : 0 < β) (hYt : 0 < Yt) :
    β * Yt / (β * Yt) = 1 ∧ Yn * (β * Yt / (β * Yt)) + 0 = Yn ∧
      Yt - β * Yt * (β * Yt / (β * Yt)) = (1 - β) * Yt := by
  have h : β * Yt / (β * Yt) = 1 := div_self (mul_pos hβ hYt).ne'
  refine ⟨h, by rw [h]; ring, by rw [h]; ring⟩

variable {S : Type*} [Fintype S]

/-- LS, pp. 302–303 and footnote 23: at a node with endowment `Y_t > 0` and successor endowments
`Y' > 0`, the conjectured allocation `c¹ = βY`, `c² = (1−β)Y`, holdings `b² = 1`, `b¹ = −1` and
price `p = βY_t` satisfy, for any beliefs `q₁, q₂` of the two consumers (summing to one):
consumer 2's Euler equation (8.C.4) (`γ = 1`), consumer 1's Euler equation (`γ = 1`), the budget
constraints (8.C.2)–(8.C.3) of both consumers for `t ≥ 1` (consumer 1 owns `Y_t`, consumer 2 has
wealth `a² = Y_t · 1`), and market clearing (8.C.7). -/
theorem ls_beneficial_node {β Yt : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hYt : 0 < Yt)
    {q1 q2 Y' : S → ℝ} (hq1 : ∑ s, q1 s = 1) (hq2 : ∑ s, q2 s = 1) (hY' : ∀ s, 0 < Y' s) :
    β * Yt = β * (∑ s, q2 s * Y' s * ((1 - β) * Y' s)⁻¹) / ((1 - β) * Yt)⁻¹ ∧
      β * Yt = β * (∑ s, q1 s * Y' s * (β * Y' s)⁻¹) / (β * Yt)⁻¹ ∧
      (1 - β) * Yt + β * Yt * 1 = Yt * 1 + 0 ∧
      β * Yt + β * Yt * (-1) = Yt * (-1) + Yt ∧
      β * Yt + (1 - β) * Yt = Yt := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have e2 : ∀ s, q2 s * Y' s * ((1 - β) * Y' s)⁻¹ = q2 s * (1 - β)⁻¹ := fun s ↦ by
    have := (hY' s).ne'; field_simp
  have e1 : ∀ s, q1 s * Y' s * (β * Y' s)⁻¹ = q1 s * β⁻¹ := fun s ↦ by
    have := (hY' s).ne'; have := hβ0.ne'; field_simp
  simp only [e1, e2, ← sum_mul, hq1, hq2, one_mul]
  refine ⟨?_, ?_, by ring, by ring, by ring⟩
  · field_simp
  · have := hβ0.ne'; field_simp

/-- LS, p. 303: at date 0 consumer 2 owns the whole endowment, `a²₀ = Y₀`, and consumes
`(1−β)Y₀ = λ₂Y₀` by (8.C.5a); consumer 1 has no wealth and consumes `βY₀` by selling one unit of
the asset at `p₀ = βY₀`, so `c¹₀ + p₀ b¹₁ = 0` and `c¹₀ + c²₀ = Y₀`. -/
theorem ls_beneficial_date0 {β Y0 : ℝ} (hβ : 0 < β) (hY0 : 0 < Y0) :
    Y0 - β * Y0 * (β * Y0 / (β * Y0)) = (1 - β) * Y0 ∧
      β * Y0 + β * Y0 * (-1) = 0 ∧ β * Y0 + (1 - β) * Y0 = Y0 := by
  rw [div_self (mul_pos hβ hY0).ne']
  refine ⟨by ring, by ring, by ring⟩

end LS.CompleteMarkets
