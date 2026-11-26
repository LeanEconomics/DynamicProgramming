/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.Technology
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field

/-!
# Appendix 12.A: the permanent income model revisited

Ljungqvist and Sargent (LS), Appendix 12.A, pp. 497–501.

The planner's budget (12.A.2) `c̄_t + b_t = R⁻¹b_{t+1} + y_t` with `k̄_t = −R⁻¹b_t`, `R⁻¹ = β`,
and the endowment `z_{t+1} = A₂₂z_t + C₂w_{t+1}`, `y_t = U_y z_t` (12.A.3). Write
`h = U_y(I − βA₂₂)⁻¹` (a row vector, `piH`).

* (12.A.2) in terms of capital is `c̄_t + k̄_{t+1} = Rk̄_t + y_t` (`eq_12_A_2`).
* The solution (12.A.4)–(12.A.5) obtained by substituting `b = −Rk̄` into Chapter 2's (2.12.9)
  and (2.12.20) (`eq_12_A_4`, `eq_12_A_5`); the corrected (12.A.4) together with the budget
  implies the corrected (12.A.5) (`pi_law_of_motion`), and the linear representations
  (12.A.6)–(12.A.8) (`eq_12_A_6`, `eq_12_A_7`, `eq_12_A_8`).
* Consumption is a martingale: `c̄_{t+1} − c̄_t = (1 − β)hC₂w_{t+1}` (`pi_consumption_increment`,
  `pi_consumption_martingale`), so is the marginal utility `p⁰_t = γ − c̄_t`
  (`pi_price_martingale`).
* Scaled prices (12.A.9) (`eq_12_A_9`); the firm's zero profit (12.A.16) (`eq_12_A_16`); the
  consumer's budget with (12.A.17) reproduces (12.A.2) under `b = −Rk` (`eq_12_A_17`); the
  consumer's first-order condition for capital holds at the planner's allocation
  (`pi_capital_foc`).

Corrections:
* (12.A.4)–(12.A.5) as printed have `−Rk̄_t` and `+RU_y(…)`; with `k̄ = −R⁻¹b` the correct
  rules are `c̄_t = (1 − β)[hz_t + Rk̄_t]` and `k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t`. The printed
  pair violates the budget (12.A.2) (`pi_printed_12_A_45_false`).
* p. 500: "remember that `b_t ≡ Rk_t`" has the wrong sign; only `b_t = −Rk_t` reproduces
  (12.A.2) (`pi_printed_b_sign_false`).
* (12.A.16) `r_t⁰ = α` is the rental rate in units of time-`t` output; as a scaled price in the
  sense of (12.A.9) the firm's zero-profit condition is `r_t⁰ = αp_t⁰`
  (`eq_12_A_16`, `eq_12_A_16_printed_false`).
-/

namespace LS.RecursiveEquilibriumII

open Matrix

variable {m : ℕ}

/-- `h = U_y(I − βA₂₂)⁻¹`, the row vector in (12.A.4)–(12.A.5). -/
noncomputable def piH (β : ℝ) (A22 : Matrix (Fin m) (Fin m) ℝ) (Uy : Fin m → ℝ) : Fin m → ℝ :=
  Uy ᵥ* (1 - β • A22)⁻¹

/-- LS, (12.A.2), p. 497: with `k̄_t = −R⁻¹b_t` the budget `c̄_t + b_t = R⁻¹b_{t+1} + y_t` is
`c̄_t + k̄_{t+1} = Rk̄_t + y_t`. -/
theorem eq_12_A_2 {R c b b' y : ℝ} (hR : R ≠ 0) :
    c + b = R⁻¹ * b' + y ↔ c + (-R⁻¹ * b') = R * (-R⁻¹ * b) + y := by
  have : R * (-R⁻¹ * b) = -b := by field_simp
  rw [this]
  constructor <;> intro h <;> linarith

/-- LS, (12.A.4), p. 497 (corrected): substituting `b_t = −Rk̄_t` into Chapter 2's (2.12.9)
`c_t = (1 − β)[hz_t − b_t]` gives `c̄_t = (1 − β)[hz_t + Rk̄_t]`. -/
theorem eq_12_A_4 {β R c b kbar : ℝ} {h z : Fin m → ℝ} (hc : c = (1 - β) * (h ⬝ᵥ z - b))
    (hb : b = -R * kbar) : c = (1 - β) * (h ⬝ᵥ z + R * kbar) := by
  rw [hc, hb]
  ring

/-- LS, (12.A.5), p. 497 (corrected): substituting `b_t = −Rk̄_t` into Chapter 2's (2.12.20)
`b_{t+1} − b_t = h(A₂₂ − I)z_t` gives `k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t`. -/
theorem eq_12_A_5 {R b b' kbar kbar' : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {h z : Fin m → ℝ}
    (hR : R ≠ 0) (hbb : b' - b = h ⬝ᵥ ((A22 - 1) *ᵥ z)) (hb : b = -R * kbar)
    (hb' : b' = -R * kbar') : kbar' = kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  rw [← hbb, hb, hb']
  field_simp
  ring

/-- The identity behind (12.A.5): `U_y z − (1 − β)hz = −βh(A₂₂ − I)z` when `I − βA₂₂` is
invertible. -/
theorem pi_key {β : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {Uy z : Fin m → ℝ}
    (hM : IsUnit (1 - β • A22).det) :
    Uy ⬝ᵥ z - (1 - β) * (piH β A22 Uy ⬝ᵥ z) =
      -β * (piH β A22 Uy ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  have e1 : Uy ⬝ᵥ z = piH β A22 Uy ⬝ᵥ ((1 - β • A22) *ᵥ z) := by
    rw [piH, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ hM, vecMul_one]
  rw [e1, sub_mulVec, one_mulVec, smul_mulVec, sub_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- LS, (12.A.4)–(12.A.5), p. 497: the corrected consumption rule and the budget
`c̄_t + k̄_{t+1} = Rk̄_t + U_y z_t` imply the corrected law of motion
`k̄_{t+1} = k̄_t − R⁻¹h(A₂₂ − I)z_t` when `βR = 1`. -/
theorem pi_law_of_motion {β R c kbar kbar' : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {Uy z : Fin m → ℝ} (hM : IsUnit (1 - β • A22).det) (hβR : β * R = 1)
    (hc : c = (1 - β) * (piH β A22 Uy ⬝ᵥ z + R * kbar))
    (hbud : c + kbar' = R * kbar + Uy ⬝ᵥ z) :
    kbar' = kbar - R⁻¹ * (piH β A22 Uy ⬝ᵥ ((A22 - 1) *ᵥ z)) := by
  have hR : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hβR
    exact zero_ne_one hβR
  have hβ : β = R⁻¹ := by field_simp; linarith
  have hk := pi_key (Uy := Uy) (z := z) hM
  rw [← hβ]
  have : kbar' = R * kbar + Uy ⬝ᵥ z - c := by linarith
  rw [this, hc]
  linear_combination hk + kbar * hβR

/-- LS, (12.A.6), p. 498: the state `[k̄_t, z_t]` follows a linear law: `k̄_{t+1}` is linear in
`[k̄_t, z_t]` (with coefficient `1` on `k̄_t`) and `z_{t+1} = A₂₂z_t + C₂w_{t+1}`. -/
theorem eq_12_A_6 {R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ} {h z : Fin m → ℝ} :
    kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)) = 1 * kbar + (-R⁻¹ • (h ᵥ* (A22 - 1))) ⬝ᵥ z := by
  rw [smul_dotProduct, ← dotProduct_mulVec, smul_eq_mul]
  ring

/-- LS, (12.A.7), p. 498: `c̄_t = S_c[k̄_t, z_t]` with `S_c = [(1 − β)R, (1 − β)h]`. -/
theorem eq_12_A_7 {β R kbar : ℝ} {h z : Fin m → ℝ} :
    (1 - β) * (h ⬝ᵥ z + R * kbar) = ((1 - β) * R) * kbar + ((1 - β) • h) ⬝ᵥ z := by
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- LS, (12.A.8), p. 498: the marginal utility `p⁰_t = γ − c̄_t` is affine in `[k̄_t, z_t]`
(linear `S_p[k̄_t, z_t]` once `z_t` contains a constant component). -/
theorem eq_12_A_8 {β R γ kbar : ℝ} {h z : Fin m → ℝ} :
    γ - (1 - β) * (h ⬝ᵥ z + R * kbar) = γ + (-(1 - β) * R) * kbar + (-(1 - β) • h) ⬝ᵥ z := by
  rw [smul_dotProduct, smul_eq_mul]
  ring

/-- LS, §12.A.4, p. 501 (the random walk): along the corrected rules with
`z_{t+1} = A₂₂z_t + C₂w_{t+1}`, `c̄_{t+1} − c̄_t = (1 − β)hC₂w_{t+1}`. -/
theorem pi_consumption_increment {p : ℕ} {β R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {C2 : Matrix (Fin m) (Fin p) ℝ} {h z : Fin m → ℝ} {w : Fin p → ℝ} (hR : R ≠ 0) :
    (1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w) + R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)))) -
      (1 - β) * (h ⬝ᵥ z + R * kbar) = (1 - β) * (h ⬝ᵥ (C2 *ᵥ w)) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_add]
  field_simp
  ring

/-- LS, §12.A.4, p. 501: consumption is a martingale. For a shock `w_{t+1}` taking finitely many
values `w i` with probabilities `μ i` and mean zero, `E_t c̄_{t+1} = c̄_t`. -/
theorem pi_consumption_martingale {p n : ℕ} {β R kbar : ℝ} {A22 : Matrix (Fin m) (Fin m) ℝ}
    {C2 : Matrix (Fin m) (Fin p) ℝ} {h z : Fin m → ℝ} {w : Fin n → Fin p → ℝ} {μ : Fin n → ℝ}
    (hR : R ≠ 0) (hμ : ∑ i, μ i = 1) (hmean : ∀ j, ∑ i, μ i * w i j = 0) :
    ∑ i, μ i * ((1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w i) +
        R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z))))) = (1 - β) * (h ⬝ᵥ z + R * kbar) := by
  have hinc : ∀ i, (1 - β) * (h ⬝ᵥ (A22 *ᵥ z + C2 *ᵥ w i) +
      R * (kbar - R⁻¹ * (h ⬝ᵥ ((A22 - 1) *ᵥ z)))) =
      (1 - β) * (h ⬝ᵥ z + R * kbar) + (1 - β) * ((h ᵥ* C2) ⬝ᵥ w i) := by
    intro i
    rw [← dotProduct_mulVec, ← pi_consumption_increment hR]
    ring
  have h0 : ∑ i, μ i * ((1 - β) * ((h ᵥ* C2) ⬝ᵥ w i)) = 0 := by
    simp only [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := hmean j
    calc ∑ i, μ i * ((1 - β) * ((h ᵥ* C2) j * w i j))
        = (1 - β) * (h ᵥ* C2) j * ∑ i, μ i * w i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero]
  set Cst := (1 - β) * (h ⬝ᵥ z + R * kbar) with hCst
  simp only [hinc]
  rw [Finset.sum_congr rfl fun i _ => mul_add (μ i) Cst _, Finset.sum_add_distrib, h0, add_zero,
    ← Finset.sum_mul, hμ, one_mul]

/-- LS, (12.A.8) and §12.A.4: the marginal utility `p⁰_t = γ − c̄_t` is a martingale too. -/
theorem pi_price_martingale {n : ℕ} {γ c : ℝ} {c' μ : Fin n → ℝ} (hμ : ∑ i, μ i = 1)
    (hc : ∑ i, μ i * c' i = c) : ∑ i, μ i * (γ - c' i) = γ - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, hc]

/-- LS, (12.A.2) and (12.A.4)–(12.A.5) as printed (printed error): with `m = 1`, `A₂₂ = 0`,
`U_y = 1` (so `h = 1`), `k̄_t = 0`, `z_t = 1` and `R = 1/β`, `β > 0`, the printed rules
`c̄_t = (1 − β)[hz_t − Rk̄_t]`, `k̄_{t+1} = k̄_t + Rh(A₂₂ − I)z_t` violate the budget
`c̄_t + k̄_{t+1} = Rk̄_t + y_t`; the corrected rules satisfy it. -/
theorem pi_printed_12_A_45_false {β R : ℝ} (hβ : 0 < β) (hβR : β * R = 1) :
    (1 - β) * (1 * 1 - R * 0) + (0 + R * 1 * (0 - 1) * 1) ≠ R * 0 + 1 ∧
      (1 - β) * (1 * 1 + R * 0) + (0 - R⁻¹ * (1 * (0 - 1) * 1)) = R * 0 + 1 := by
  have hR : 0 < R := by
    rcases le_or_gt R 0 with h | h
    · nlinarith
    · exact h
  constructor
  · intro h
    nlinarith
  · have hβ' : R⁻¹ = β := by
      field_simp
      linarith
    rw [hβ']
    ring

/-- LS, p. 500 (printed error): "remember that `b_t ≡ Rk_t`". With `b_t = Rk_t` the budget
(12.A.2) is not the decentralised budget `c_t + k_{t+1} = Rk_t + y_t`: at `c = 1`, `k_t = 0`,
`y = 0`, `k_{t+1} = −1` the decentralised budget holds but (12.A.2) fails; with `b_t = −Rk_t`
the two coincide for every plan (`eq_12_A_2`). -/
theorem pi_printed_b_sign_false {R : ℝ} (hR : R ≠ 0) :
    (1 : ℝ) + (-1) = R * 0 + 0 ∧ ¬ ((1 : ℝ) + R * 0 = R⁻¹ * (R * (-1)) + 0) := by
  constructor
  · ring
  · field_simp
    norm_num

/-- LS, (12.A.9), p. 498: the scaled Arrow–Debreu price `p⁰_t = q⁰_t/(βᵗπ_t)`, so that
`q⁰_t c_t = βᵗπ_t p⁰_t c_t` and present values are expected discounted sums. -/
theorem eq_12_A_9 {β q pr c : ℝ} (t : ℕ) (hβ : β ≠ 0) (hpr : pr ≠ 0) :
    q * c = β ^ t * pr * (q / (β ^ t * pr)) * c := by
  have : β ^ t ≠ 0 := pow_ne_zero _ hβ
  field_simp

/-- LS, (12.A.14)–(12.A.16), p. 500 (corrected): the firm's profit with technology
`o = αk + y` (12.A.15) is `(p⁰α − r⁰)k`; it has a positive finite optimal `k` iff
`r⁰ = αp⁰`. In units of time-`t` output the rental rate is `r⁰/p⁰ = α`. -/
theorem eq_12_A_16 {α p r y : ℝ} :
    (∃ k > 0, ∀ k' ≥ 0, p * (α * k' + y) - p * y - r * k' ≤ p * (α * k + y) - p * y - r * k) ↔
      r = α * p := by
  have e : ∀ k, p * (α * k + y) - p * y - r * k = (p * α - r) * k := fun k => by ring
  simp only [e]
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-- LS, (12.A.16), p. 500 (imprecise as printed): with scaled prices `r⁰_t = α` is the
zero-profit condition only when `p⁰_t = 1`; if `p⁰_t ≠ 1` and `α ≠ 0`, the per-unit profit
`p⁰α − α` is not zero, so the firm either shuts down or has unbounded profit. -/
theorem eq_12_A_16_printed_false {α p : ℝ} (hα : α ≠ 0) (hp : p ≠ 1) : p * α - α ≠ 0 := by
  intro h
  apply hp
  have : α * (p - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hα
  · linarith

/-- LS, (12.A.11)–(12.A.13) and (12.A.17), pp. 499–500: with `r⁰ = αp⁰`, `p⁰ ≠ 0` and
`α + 1 − δ = R`, the consumer's date-`t` budget `p⁰(c + x) = p⁰y + r⁰k` with
`k_{t+1} = (1 − δ)k_t + x_t` is `c_t + k_{t+1} = Rk_t + y_t`, which with `b_t = −Rk_t` is
(12.A.2). -/
theorem eq_12_A_17 {α δ R p c k k' y : ℝ} (hp : p ≠ 0) (hR : α + (1 - δ) = R) :
    p * (c + (k' - (1 - δ) * k)) = p * y + (α * p) * k ↔ c + k' = R * k + y := by
  rw [← hR]
  constructor
  · intro h
    apply mul_left_cancel₀ hp
    linear_combination h
  · intro h
    linear_combination p * h

/-- LS, §12.A.3, p. 500: the consumer's first-order condition for `k_{t+1}`,
`p⁰_t = βE_t[r⁰_{t+1} + p⁰_{t+1}(1 − δ)]`, holds at the planner's allocation: with
`r⁰ = αp⁰`, `α + 1 − δ = R`, `βR = 1` and `E_t p⁰_{t+1} = p⁰_t` (`pi_price_martingale`). -/
theorem pi_capital_foc {n : ℕ} {α δ β R p : ℝ} {p' μ : Fin n → ℝ} (hR : α + (1 - δ) = R)
    (hβR : β * R = 1) (hmart : ∑ i, μ i * p' i = p) :
    p = β * ∑ i, μ i * (α * p' i + p' i * (1 - δ)) := by
  have : ∑ i, μ i * (α * p' i + p' i * (1 - δ)) = R * ∑ i, μ i * p' i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hR]
    ring
  rw [this, hmart, ← mul_assoc, hβR, one_mul]

end LS.RecursiveEquilibriumII
