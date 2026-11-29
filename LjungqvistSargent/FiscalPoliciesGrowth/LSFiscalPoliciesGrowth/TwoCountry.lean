/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Equilibrium

/-!
# A two-country model (LS §11.13, pp. 436–446)

* No arbitrage: (11.13.3) in both countries gives equal after-tax rental rates (11.13.4)
  (`eq_11_13_4`), the date-0 condition is the same equality (`tc_date0_iff`), bonds earn the same
  gross return (11.13.5) (`eq_11_13_5`), so portfolios are indeterminate (`tc_portfolio_indet`).
* Debt dynamics (11.13.6)–(11.13.7) add up to world feasibility (11.13.1) (`eq_11_13_1`).
* Euler equations: (11.13.9) and no-arbitrage give the national Euler equations with the factor
  `(1 + τ_{ct})/(1 + τ_{c,t+1})` (`eq_11_13_10`, `eq_11_13_11`), and each implies the other
  (`tc_euler_redundant`). **Correction**: the printed (11.13.10)–(11.13.11) have the inverse factor
  `(1 + τ_{c,t+1})/(1 + τ_{ct})`, which fails whenever `τ_c` changes (`eq_11_13_10_printed_false`).
* Steady states (11.13.12)–(11.13.15) (`eq_11_13_12`, `eq_11_13_15`, `tc_foreign_cons`,
  `eq_11_13_14`) and `c − c* = −2ρB^f` for identical countries (`tc_cons_gap`).
* Initial conditions (11.13.16)–(11.13.19): with no initial taxes and injective `f'`, capital is
  split equally (`tc_initial_equal`); the price of capital (11.13.18) is the common gross return
  (`eq_11_13_18`); (11.13.19) leaves both countries' wealth unchanged (`eq_11_13_19`).
-/

namespace LS.FiscalPoliciesGrowth

/-- **(11.13.4)** (LS, p. 438): the no-arbitrage conditions (11.13.3) for domestic and foreign
capital, with `q_t ≠ 0`, imply `(1 − τ*_{kt})(η*_t − δ) = (1 − τ_{kt})(η_t − δ)`. -/
theorem eq_11_13_4 {δ qt1 qt τk τks η ηs : ℝ} (hq : qt ≠ 0)
    (h : qt1 = ((1 - τk) * (η - δ) + 1) * qt) (hs : qt1 = ((1 - τks) * (ηs - δ) + 1) * qt) :
    (1 - τks) * (ηs - δ) = (1 - τk) * (η - δ) := by
  have : ((1 - τks) * (ηs - δ) - (1 - τk) * (η - δ)) * qt = 0 := by linear_combination h - hs
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · exact absurd h0 hq

/-- LS, p. 437: the date-0 no-arbitrage condition
`(1 − τ_{k0})η₀ + δτ_{k0} = (1 − τ*_{k0})η*₀ + δτ*_{k0}`
is the equality of after-tax net rentals. -/
theorem tc_date0_iff {δ τk τks η ηs : ℝ} :
    (1 - τk) * η + δ * τk = (1 - τks) * ηs + δ * τks ↔
      (1 - τk) * (η - δ) = (1 - τks) * (ηs - δ) := by
  constructor <;> intro h <;> linarith

/-- **(11.13.5)** (LS, p. 438): the bond no-arbitrage condition `q_t = q_{t+1}R_{t,t+1}` defines
`R_{t,t+1} = q_t/q_{t+1}`, and capital earns the same gross return. -/
theorem eq_11_13_5 {δ qt qt1 τk1 η1 : ℝ} (hq : qt1 ≠ 0)
    (hna : qt = ((1 - τk1) * (η1 - δ) + 1) * qt1) :
    qt = qt1 * (qt / qt1) ∧ qt / qt1 = (1 - τk1) * (η1 - δ) + 1 := by
  refine ⟨by field_simp, ?_⟩
  rw [hna]
  field_simp

/-- LS, p. 438: domestic capital, foreign capital and loans bear the same return, so the present
value of a portfolio's payoff does not depend on its composition: `x` units of domestic capital,
`y` of foreign capital and `b` of bonds bought at `t − 1` pay `q_{t−1}(x + y + b)` in present
value. -/
theorem tc_portfolio_indet {δ qt1 qt τk τks η ηs R x y b : ℝ}
    (h : qt1 = ((1 - τk) * (η - δ) + 1) * qt) (hs : qt1 = ((1 - τks) * (ηs - δ) + 1) * qt)
    (hR : qt1 = qt * R) :
    qt * (((1 - τk) * (η - δ) + 1) * x + ((1 - τks) * (ηs - δ) + 1) * y + R * b) =
      qt1 * (x + y + b) := by
  rw [show qt * (((1 - τk) * (η - δ) + 1) * x + ((1 - τks) * (ηs - δ) + 1) * y + R * b) =
    ((1 - τk) * (η - δ) + 1) * qt * x + ((1 - τks) * (ηs - δ) + 1) * qt * y + qt * R * b by ring,
    ← h, ← hs, ← hR]
  ring

/-- **(11.13.1)** (LS, p. 437): the debt dynamics (11.13.6) and (11.13.7) imply world
feasibility. -/
theorem eq_11_13_1 {δ R Bm B c cs k k1 ks ks1 g gs fk fks : ℝ}
    (h6 : B = R * Bm + c + (k1 - (1 - δ) * k) + g - fk)
    (h7 : cs + (ks1 - (1 - δ) * ks) + gs - R * Bm = fks - B) :
    (c + cs) + (g + gs) + (k1 - (1 - δ) * k) + (ks1 - (1 - δ) * ks) = fk + fks := by
  linarith

/-- **(11.13.10)**, corrected (LS, p. 439): from (11.13.9) `q_t/βᵗ = u'(c_t)/(1 + τ_{ct})` and the
no-arbitrage condition `q_t = [(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1]q_{t+1}`,
`u'(c_t) = βu'(c_{t+1})[(1 − τ_{k,t+1})(f'(k_{t+1}) − δ) + 1](1 + τ_{ct})/(1 + τ_{c,t+1})`. -/
theorem eq_11_13_10 {β qt qt1 dut dut1 τct τct1 G : ℝ} (t : ℕ) (hβ : 0 < β)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hq : qt / β ^ t = dut / (1 + τct))
    (hq1 : qt1 / β ^ (t + 1) = dut1 / (1 + τct1)) (hna : qt = G * qt1) :
    dut = β * dut1 * G * ((1 + τct) / (1 + τct1)) := by
  have hb : β ^ t ≠ 0 := pow_ne_zero t hβ.ne'
  have e0 : qt = β ^ t * (dut / (1 + τct)) := by rw [← hq]; field_simp
  have e1 : qt1 = β ^ (t + 1) * (dut1 / (1 + τct1)) := by
    rw [← hq1]; field_simp
  rw [e0, e1, pow_succ] at hna
  have : β ^ t * (dut / (1 + τct) - β * G * (dut1 / (1 + τct1))) = 0 := by
    linear_combination hna
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hb
  · field_simp at h0 ⊢
    linarith

/-- **(11.13.11)**, corrected (LS, p. 439): the same for the foreign country, using
`q_t/βᵗ = µ*u'(c*_t)/(1 + τ*_{ct})` with `µ* ≠ 0`. -/
theorem eq_11_13_11 {β μs qt qt1 dut dut1 τct τct1 G : ℝ} (t : ℕ) (hβ : 0 < β) (hμ : μs ≠ 0)
    (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hq : qt / β ^ t = μs * (dut / (1 + τct)))
    (hq1 : qt1 / β ^ (t + 1) = μs * (dut1 / (1 + τct1))) (hna : qt = G * qt1) :
    dut = β * dut1 * G * ((1 + τct) / (1 + τct1)) := by
  have h := eq_11_13_10 (qt := qt / μs) (qt1 := qt1 / μs) t hβ hτ0 hτ1
    (by rw [div_right_comm, hq, mul_div_cancel_left₀ _ hμ])
    (by rw [div_right_comm, hq1, mul_div_cancel_left₀ _ hμ])
    (by rw [hna]; ring)
  exact h

/-- LS, p. 439: given (11.13.9) at `t` and `t + 1` and equal after-tax gross returns
(11.13.4), the domestic Euler equation implies the foreign one (and symmetrically), so one of
them is redundant. -/
theorem tc_euler_redundant {β μs dut dut1 duts duts1 τct τct1 τcst τcst1 G Gs : ℝ}
    (hβ : 0 < β) (hμ : μs ≠ 0) (hτ0 : 1 + τct ≠ 0) (hτ1 : 1 + τct1 ≠ 0) (hs0 : 1 + τcst ≠ 0)
    (hs1 : 1 + τcst1 ≠ 0) (h9 : dut / (1 + τct) = μs * (duts / (1 + τcst)))
    (h9' : dut1 / (1 + τct1) = μs * (duts1 / (1 + τcst1))) (hG : G = Gs)
    (heu : dut = β * dut1 * G * ((1 + τct) / (1 + τct1))) :
    duts = β * duts1 * Gs * ((1 + τcst) / (1 + τcst1)) := by
  rw [← hG]
  have e0 : duts = dut / (1 + τct) / μs * (1 + τcst) := by
    rw [h9]; field_simp
  have e1 : duts1 = dut1 / (1 + τct1) / μs * (1 + τcst1) := by
    rw [h9']; field_simp
  rw [e0, e1, heu]
  field_simp

/-- LS, p. 439 (printed error): the printed (11.13.10) with factor `(1 + τ_{c,t+1})/(1 + τ_{ct})`
is incompatible with the corrected equation whenever `τ_c` changes: if `u'(c_{t+1})`, the gross
return `G`, `β` are nonzero and `1 + τ_{ct}`, `1 + τ_{c,t+1}` are distinct positive numbers, both
cannot hold. -/
theorem eq_11_13_10_printed_false {β dut dut1 τct τct1 G : ℝ} (hβ : β ≠ 0) (hdu : dut1 ≠ 0)
    (hG : G ≠ 0) (h0 : 0 < 1 + τct) (h1 : 0 < 1 + τct1) (hne : τct ≠ τct1)
    (hcorr : dut = β * dut1 * G * ((1 + τct) / (1 + τct1))) :
    dut ≠ β * dut1 * G * ((1 + τct1) / (1 + τct)) := by
  intro hpr
  have hk : β * dut1 * G ≠ 0 := mul_ne_zero (mul_ne_zero hβ hdu) hG
  have : (1 + τct) / (1 + τct1) = (1 + τct1) / (1 + τct) :=
    mul_left_cancel₀ hk (hcorr.symm.trans hpr)
  field_simp at this
  have hsq : (1 + τct - (1 + τct1)) * (1 + τct + (1 + τct1)) = 0 := by linear_combination this
  rcases mul_eq_zero.mp hsq with h | h
  · exact hne (by linarith)
  · linarith

/-- **(11.13.12)–(11.13.13)** (LS, p. 439): each country's steady state satisfies
`f'(k) = δ + ρ/(1 − τ_k)` (the one-country (11.6.7)). -/
theorem eq_11_13_12 {ρ δ τk k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) (hτ : τk ≠ 1)
    (hss : 1 = 1 / (1 + ρ) * eqGrossCap f' δ τk k) : f' k = δ + ρ / (1 - τk) :=
  ((eq_11_6_7 hρ hτ).mp hss).symm

/-- **(11.13.15)** (LS, p. 439): in a steady state with `R = 1 + ρ`, the debt dynamics (11.13.6)
give the trade balance `c = f(k) − δk − g − ρB^f`. -/
theorem eq_11_13_15 {ρ δ B c k g fk : ℝ} (h6 : B = (1 + ρ) * B + c + (k - (1 - δ) * k) + g - fk) :
    c = fk - δ * k - g - ρ * B := by
  linarith

/-- LS, p. 439: the foreign steady state from (11.13.7): `c* = f(k*) − δk* − g* + ρB^f`. -/
theorem tc_foreign_cons {ρ δ B cs ks gs fks : ℝ}
    (h7 : cs + (ks - (1 - δ) * ks) + gs - (1 + ρ) * B = fks - B) :
    cs = fks - δ * ks - gs + ρ * B := by
  linarith

/-- **(11.13.14)** (LS, p. 439): steady-state world feasibility
`c + c* = f(k) + f(k*) − δ(k + k*) − (g + g*)`. -/
theorem eq_11_13_14 {ρ δ B c cs k ks g gs fk fks : ℝ} (hc : c = fk - δ * k - g - ρ * B)
    (hcs : cs = fks - δ * ks - gs + ρ * B) : c + cs = fk + fks - δ * (k + ks) - (g + gs) := by
  rw [hc, hcs]
  ring

/-- LS, p. 443: with identical technologies and policies (`k = k*`, `g = g*`), steady-state
consumption differs by `c − c* = −2ρB^f`. -/
theorem tc_cons_gap {ρ δ B c cs k g fk : ℝ} (hc : c = fk - δ * k - g - ρ * B)
    (hcs : cs = fk - δ * k - g + ρ * B) : c - cs = -2 * ρ * B := by
  rw [hc, hcs]
  ring

/-- **(11.13.16)–(11.13.17)** (LS, p. 440): with no initial capital taxes and an injective `f'`,
the initial world capital stock is split equally, `k₀ = k*₀ = (ǩ₀ + ǩ*₀)/2`. -/
theorem tc_initial_equal {δ k0 ks0 kc kcs : ℝ} {f' : ℝ → ℝ} (hf : Function.Injective f')
    (h16 : k0 + ks0 = kc + kcs) (h17 : (1 - 0) * f' k0 + δ * 0 = (1 - 0) * f' ks0 + δ * 0) :
    k0 = (kc + kcs) / 2 ∧ ks0 = (kc + kcs) / 2 := by
  have : f' k0 = f' ks0 := by simpa using h17
  have he := hf this
  constructor <;> linarith

/-- **(11.13.18)** (LS, p. 440): under (11.13.17), the time-0 price of a unit of capital
`p_{k0} = (1 − τ_{k0})f'(k₀) + (1 − δ) + δτ_{k0}` is the same in both countries. -/
theorem eq_11_13_18 {δ τk0 τks0 fk0 fks0 : ℝ}
    (h17 : (1 - τk0) * fk0 + δ * τk0 = (1 - τks0) * fks0 + δ * τks0) :
    (1 - τk0) * fk0 + (1 - δ) + δ * τk0 = (1 - τks0) * fks0 + (1 - δ) + δ * τks0 := by
  linarith

/-- **(11.13.19)** (LS, p. 440): with `B^f₀ = p_{k0}(k₀ − ǩ₀)` and (11.13.16), each country's
time-0 net worth equals the value of its pre-trade capital: the domestic country finances its
capital imports by borrowing. -/
theorem eq_11_13_19 {pk0 k0 ks0 kc kcs : ℝ} (h16 : k0 + ks0 = kc + kcs) :
    pk0 * k0 - pk0 * (k0 - kc) = pk0 * kc ∧ pk0 * ks0 + pk0 * (k0 - kc) = pk0 * kcs := by
  constructor
  · ring
  · have : ks0 + (k0 - kc) = kcs := by linarith
    rw [← mul_add, this]

end LS.FiscalPoliciesGrowth
