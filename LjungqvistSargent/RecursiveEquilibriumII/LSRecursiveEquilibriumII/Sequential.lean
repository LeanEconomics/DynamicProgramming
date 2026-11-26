/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSRecursiveEquilibriumII.Wealth

/-!
# Sequential trading in Arrow securities

Ljungqvist and Sargent (LS), §12.5, pp. 481–486.

A sequential price system is an Arrow-security pricing kernel `Q̃_t(s_{t+1}|sᵗ)` (`Qt h s`), a
wage `w̃_t(sᵗ)` and a rental rate `r̃_t(sᵗ)`.

* The household's first-order conditions (12.5.2) with slack debt limits (`ν = 0`) give
  (12.5.3) (`eq_12_5_3a`, `eq_12_5_3b`).
* The type I firm's zero-profit conditions (12.5.6) are (12.4.9) with `q = 1` (`eq_12_4_9`);
  the type II firm's problem (12.5.7) has a positive finite solution iff (12.5.8) holds
  (`eq_12_5_8`), and it then finances itself exactly by its state-contingent debt (§12.5.5,
  `seq_typeII_financing`).
* The price guesses (12.5.9) built from the Arrow–Debreu prices satisfy (12.5.3), (12.5.6) and
  (12.5.8) (`eq_12_5_9_household`, `eq_12_5_9_firmI`, `eq_12_5_9_firmII`).
* The portfolio `ã_{t+1}(s_{t+1}) = [r̃_{t+1} + 1 − δ]k_{t+1}(sᵗ)`, which is `Υ_{t+1}` of
  (12.4.16), together with the Arrow–Debreu allocation satisfies every budget constraint (12.5.1)
  with equality (`eq_12_5_1`, `seq_portfolio_eq_wealth`), starting from
  `ã₀ = [r₀⁰ + 1 − δ]k₀ = p_{k0}k₀` (`seq_initial_wealth`), and the zero debt limit is slack
  (`seq_debt_limit_slack`).

This is the equivalence of §12.5.4 that the book "leaves to the reader", at the level of the
first-order conditions and budget constraints, which is the level at which §12.4 is argued.
-/

namespace LS.RecursiveEquilibriumII

open Filter Topology

variable {S : Type*} [Fintype S]

namespace TreeEconomy

variable (E : TreeEconomy S)

omit [Fintype S] in
/-- LS, (12.5.3a), p. 483: with (12.5.2a) `η_t = βᵗu_cπ_t` and (12.5.2b)
`−βᵗu_ℓπ_t + η_t w̃_t = 0`, the wage is `w̃_t = u_ℓ/u_c`. -/
theorem eq_12_5_3a {c n : List S → ℝ} {η wt : List S → ℝ} (h : List S) (hβ : E.β ≠ 0)
    (hU : E.Uc c n h ≠ 0) (hpr : E.pr h ≠ 0)
    (h2a : E.β ^ h.length * E.Uc c n h * E.pr h - η h = 0)
    (h2b : -(E.β ^ h.length * E.Ul c n h * E.pr h) + η h * wt h = 0) :
    wt h = E.Ul c n h / E.Uc c n h := by
  have hη : η h = E.β ^ h.length * E.Uc c n h * E.pr h := by linarith
  rw [hη] at h2b
  have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  rw [eq_div_iff hU]
  have h3 : E.β ^ h.length * E.pr h * (wt h * E.Uc c n h - E.Ul c n h) = 0 := by
    linear_combination h2b
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (mul_ne_zero hb hpr)
  · linarith

omit [Fintype S] in
/-- LS, (12.5.3b), p. 483: with (12.5.2a) and (12.5.2c) at `ν = 0`,
`−η_t Q̃_t(s'|sᵗ) + η_{t+1}(s', sᵗ) = 0`, the Arrow price is
`Q̃_t(s'|sᵗ) = β [u_c(s^{t+1})/u_c(sᵗ)] π_t(s^{t+1}|sᵗ)`. -/
theorem eq_12_5_3b {c n : List S → ℝ} {η : List S → ℝ} {Qt : List S → S → ℝ} (h : List S)
    (s : S) (hβ : E.β ≠ 0) (hU : E.Uc c n h ≠ 0) (hpr : E.pr h ≠ 0)
    (h2a : ∀ g, E.β ^ g.length * E.Uc c n g * E.pr g - η g = 0)
    (h2c : -(η h * Qt h s) + 0 + η (s :: h) = 0) :
    Qt h s = E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) := by
  have hη : ∀ g, η g = E.β ^ g.length * E.Uc c n g * E.pr g := fun g => by linarith [h2a g]
  rw [hη, hη, List.length_cons, pow_succ] at h2c
  have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
  have hne : E.β ^ h.length * E.Uc c n h * E.pr h ≠ 0 := mul_ne_zero (mul_ne_zero hb hU) hpr
  have key : Qt h s * (E.β ^ h.length * E.Uc c n h * E.pr h) =
      E.β ^ h.length * (E.β * E.Uc c n (s :: h) * E.pr (s :: h)) := by
    linear_combination (-1 : ℝ) * h2c
  have hr : E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) =
      E.β ^ h.length * (E.β * E.Uc c n (s :: h) * E.pr (s :: h)) /
        (E.β ^ h.length * E.Uc c n h * E.pr h) := by
    field_simp
  rw [hr, eq_div_iff hne]
  exact key

/-- LS, (12.5.7)–(12.5.8), p. 484: the type II firm's profit
`k̃^{II}_{t+1}{−1 + Σ Q̃_t(s'|sᵗ)[r̃_{t+1}(s') + 1 − δ]}` has a positive finite optimum iff the
zero-profit condition (12.5.8) holds. -/
theorem eq_12_5_8 {Qt : List S → S → ℝ} {rt : List S → ℝ} (h : List S) :
    (∃ x > 0, ∀ y ≥ 0, (-1 + ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * y ≤
        (-1 + ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * x) ↔
      1 = ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ)) := by
  rw [tech_linear_profit_iff]
  constructor <;> intro h <;> linarith

/-- LS, §12.5.5, p. 485: a type II firm that buys `k̃^{II}_{t+1}` and issues claims paying
`[r̃_{t+1}(s') + 1 − δ]k̃^{II}_{t+1}` in each state `s'` raises exactly `k̃^{II}_{t+1}`
by (12.5.8): it breaks even. -/
theorem seq_typeII_financing {Qt : List S → S → ℝ} {rt : List S → ℝ} (h : List S) (k : ℝ)
    (h8 : 1 = ∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) :
    ∑ s, Qt h s * ((rt (s :: h) + (1 - E.δ)) * k) = k := by
  calc ∑ s, Qt h s * ((rt (s :: h) + (1 - E.δ)) * k)
      = (∑ s, Qt h s * (rt (s :: h) + (1 - E.δ))) * k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = k := by rw [← h8, one_mul]

/-- LS, (12.5.1), p. 482, and §12.5.4–§12.5.5: with the zero-profit conditions (12.5.6) and
(12.5.8), feasibility and Euler's theorem, the portfolio `ã_t = [r̃_t + 1 − δ]k_t` satisfies
every budget constraint with equality:
`c̃_t + Σ_{s'} ã_{t+1}(s') Q̃_t(s'|sᵗ) = w̃_t ñ_t + ã_t`. -/
theorem eq_12_5_1 {k0 : ℝ} {c n K : List S → ℝ} {Qt : List S → S → ℝ} {wt rt : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h6a : ∀ g, rt g = E.A g * E.Fk (kin k0 K g) (n g))
    (h6b : ∀ g, wt g = E.A g * E.Fn (kin k0 K g) (n g))
    (h8 : ∀ g, 1 = ∑ s, Qt g s * (rt (s :: g) + (1 - E.δ))) (h : List S) :
    c h + ∑ s, (rt (s :: h) + (1 - E.δ)) * kin k0 K (s :: h) * Qt h s =
      wt h * n h + (rt h + (1 - E.δ)) * kin k0 K h := by
  have hfin := E.seq_typeII_financing h (K h) (h8 h)
  have hs : ∑ s, (rt (s :: h) + (1 - E.δ)) * kin k0 K (s :: h) * Qt h s = K h := by
    rw [← hfin]
    exact Finset.sum_congr rfl fun s _ => by simp only [kin_cons]; ring
  rw [hs, h6a h, h6b h]
  have := hfeas h
  rw [heuler h] at this
  linarith

/-- LS, (12.5.9a–c), p. 485: the sequential prices guessed from Arrow–Debreu prices,
`Q̃_t(s'|sᵗ) = q_{t+1}^t(s^{t+1}) = q_{t+1}⁰/q_t⁰`. -/
noncomputable def seqQ (q : List S → ℝ) (h : List S) (s : S) : ℝ := q (s :: h) / q h

/-- LS, (12.5.9b, c), p. 485: `w̃_t = w_t^t = w_t⁰/q_t⁰` and `r̃_t = r_t^t = r_t⁰/q_t⁰`. -/
noncomputable def seqPrice (q p : List S → ℝ) (h : List S) : ℝ := p h / q h

/-- LS, (12.5.9), p. 485: the guessed prices satisfy the household's conditions (12.5.3a, b) at
the Arrow–Debreu allocation. -/
theorem eq_12_5_9_household {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hη : η ≠ 0) (hβ : E.β ≠ 0)
    (hU : ∀ g, E.Uc c n g ≠ 0) (hpr : ∀ g, E.pr g ≠ 0) (h : List S) (s : S) :
    seqPrice q w h = E.Ul c n h / E.Uc c n h ∧
      seqQ q h s = E.β * (E.Uc c n (s :: h) / E.Uc c n h) * (E.pr (s :: h) / E.pr h) := by
  constructor
  · have h1 := hAD.1 h
    have h2 := hAD.2.1 h
    have hb : E.β ^ h.length ≠ 0 := pow_ne_zero _ hβ
    have hq : q h ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact mul_ne_zero (mul_ne_zero hb (hU h)) (hpr h) h1
    unfold seqPrice
    rw [div_eq_div_iff hq (hU h)]
    apply mul_left_cancel₀ hη
    linear_combination (-E.Uc c n h) * h2 + E.Ul c n h * h1
  · have h1 := E.eq_12_4_15a hAD hη hβ hU hpr [s] h
    simpa [seqQ, pow_one] using h1

/-- LS, (12.5.9) and (12.5.6), pp. 483–485: the guessed factor prices are the marginal products,
`r̃_t = A_tF_k`, `w̃_t = A_tF_n`. -/
theorem eq_12_5_9_firmI {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (h : List S) (hq : q h ≠ 0) :
    seqPrice q r h = E.A h * E.Fk (kin k0 K h) (n h) ∧
      seqPrice q w h = E.A h * E.Fn (kin k0 K h) (n h) := by
  unfold seqPrice
  rw [← hAD.2.2.1 h, ← hAD.2.2.2.1 h]
  constructor <;> field_simp

/-- LS, (12.5.9) and (12.5.8), pp. 484–485: the guessed prices satisfy the type II firm's
zero-profit condition `1 = Σ Q̃_t(s'|sᵗ)[r̃_{t+1}(s') + 1 − δ]`, by (12.4.13b). -/
theorem eq_12_5_9_firmII {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hq : ∀ g, q g ≠ 0) (h : List S) :
    1 = ∑ s, seqQ q h s * (seqPrice q r (s :: h) + (1 - E.δ)) := by
  have h13 := hAD.2.2.2.2.2 h
  unfold seqQ seqPrice
  have : ∑ s, q (s :: h) / q h * (r (s :: h) / q (s :: h) + (1 - E.δ)) =
      (∑ s, (r (s :: h) + q (s :: h) * (1 - E.δ))) / q h := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := hq (s :: h)
    field_simp
  rw [this, ← h13, div_self (hq h)]

/-- LS, §12.5.4, p. 485: the initial wealth required in the sequential economy is
`ã₀ = [r₀⁰ + 1 − δ]k₀ = p_{k0}k₀` (with `q₀⁰ = 1`). -/
theorem seq_initial_wealth {k0 pk0 η : ℝ} {c n K q w r : List S → ℝ}
    (hAD : E.ADConditions k0 c n K q w r pk0 η) (hq0 : q [] = 1) :
    (seqPrice q r [] + (1 - E.δ)) * kin k0 K [] = pk0 * k0 := by
  rw [hAD.2.2.2.2.1, hq0]
  simp [seqPrice, hq0]

/-- LS, §12.5.4–§12.5.5, pp. 485–486: the household's portfolio
`ã_{t+1}(s^{t+1}) = [r̃_{t+1} + 1 − δ]k_{t+1}(sᵗ)` is the wealth `Υ_{t+1}(s^{t+1})` of (12.4.16):
under the hypotheses of (12.4.16) the series defining `Υ` converges to it. -/
theorem seq_portfolio_eq_wealth {k0 : ℝ} {c n K q w r : List S → ℝ}
    (hfeas : E.Feasible k0 c n K)
    (heuler : ∀ g, E.F (kin k0 K g) (n g) =
      E.Fk (kin k0 K g) (n g) * kin k0 K g + E.Fn (kin k0 K g) (n g) * n g)
    (h9a : ∀ g, q g * E.A g * E.Fk (kin k0 K g) (n g) = r g)
    (h9b : ∀ g, q g * E.A g * E.Fn (kin k0 K g) (n g) = w g)
    (h13b : ∀ g, q g = ∑ s, (r (s :: g) + q (s :: g) * (1 - E.δ))) (h : List S)
    (hq : q h ≠ 0)
    (htvc : Tendsto (fun N => wealth_depthSum (fun g => q g * K g) h N) atTop (𝓝 0)) :
    Tendsto (wealth c n q w h) atTop (𝓝 ((seqPrice q r h + (1 - E.δ)) * kin k0 K h)) :=
  E.eq_12_4_16 hfeas heuler h9a h9b h13b h hq htvc

omit [Fintype S] in
/-- LS, p. 486: the zero debt limit does not bind: the portfolio is strictly positive when the
gross return `r̃ + 1 − δ` and the capital stock are positive. -/
theorem seq_debt_limit_slack {rt K : ℝ} (hr : 0 < rt + (1 - E.δ)) (hK : 0 < K) :
    0 < (rt + (1 - E.δ)) * K :=
  mul_pos hr hK

end TreeEconomy

end LS.RecursiveEquilibriumII
