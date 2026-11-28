/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Bond–Park trade model: allocations, welfare and the Nash tariff

Ljungqvist and Sargent (LS), §26.3.1–§26.3.4, pp. 1095–1100.

* The closed economy (§26.3.1): `χ̃(γ) = γ/(1+γ)` (26.3.4) (`eq_26_3_4`), leisure
  `L(γ) = (1−γ)/(1+γ)` (26.3.5) (`eq_26_3_5`), `χ(γ) = χ̃(γ)(1 − L(γ)) = 2γ²/(1+γ)²` (26.3.6)
  (`eq_26_3_6`). The closed-economy allocation is optimal for the household among all feasible
  allocations (`tm_closed_optimal`), and uses the whole time endowment (`tm_closed_time`).
* Autarky and free trade (§26.3.1–§26.3.2): the allocations of `L` (`tm_autarky_L`) and the
  free-trade labour split `n₁ᴸ = (N−1)/(2N)` (`tm_freeTrade_n1L`); `L`'s welfare is the same
  under autarky and free trade (`tm_freeTrade_L_same`), while `S` gains (`tm_freeTrade_S_gains`).
* Trade with a tariff (§26.3.3): the allocations (26.3.7)–(26.3.8) clear all markets
  (`eq_26_3_7`, `eq_26_3_8_good1`, `eq_26_3_8_good2`, `eq_26_3_8_cons`).
* Welfare (§26.3.4): the indirect utilities (26.3.9) (`eq_26_3_9`, closed forms `tm_uS_eq`,
  `tm_uL_eq`), the derivatives (26.3.10a–c) and (26.3.12a–b) (`eq_26_3_10a`, `eq_26_3_10b`,
  `eq_26_3_10c`, `eq_26_3_12a`, `eq_26_3_12b`), the Nash tariff (26.3.11)
  `t^N = min{2/3, 1 − γ_S}` (`eq_26_3_11`), the Remark (`tm_remark_gain`, `tm_remark_no_gain`)
  and Proposition 1 (`proposition_26_1`).

Departure: tariffs are taken in `[0, 1)`; the book evaluates everything at `t ≤ 1 − γ_S < 1`.
The function `u_L` is the book's `N(ȳ+1) + t χ(1−t)/(1−t)`; its closed form holds for `t < 1`.
-/

namespace LS.InternationalTrade

open Set

/-- (26.3.4), LS p. 1095: the amount of each intermediate good per unit of labour, `χ̃(γ)`. -/
noncomputable def tm_chiT (γ : ℝ) : ℝ := γ / (1 + γ)

/-- (26.3.5), LS p. 1096: equilibrium leisure `L(γ) = (1 − γ)/(1 + γ)`. -/
noncomputable def tm_L (γ : ℝ) : ℝ := (1 - γ) / (1 + γ)

/-- (26.3.6), LS p. 1096: each intermediate good per capita, `χ(γ) = 2γ²/(1 + γ)²`. -/
noncomputable def tm_chi (γ : ℝ) : ℝ := 2 * γ ^ 2 / (1 + γ) ^ 2

/-- (26.3.1), LS p. 1095: the period utility `u(c, ℓ) = c + ℓ − 0.5 ℓ²`. -/
noncomputable def tm_u (c ℓ : ℝ) : ℝ := c + ℓ - 1 / 2 * ℓ ^ 2

/-- LS, (26.3.4), p. 1095: `χ̃ + χ̃/γ = 1` holds exactly at `χ̃ = γ/(1+γ)`. -/
theorem eq_26_3_4 {γ x : ℝ} (hγ : 0 < γ) : x + x / γ = 1 ↔ x = tm_chiT γ := by
  unfold tm_chiT
  have h1 : (1 + γ) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 1095: the marginal utility of leisure, `d(ℓ − 0.5ℓ²)/dℓ = 1 − ℓ`. -/
theorem tm_leisure_deriv (ℓ : ℝ) : HasDerivAt (fun x : ℝ => x - 1 / 2 * x ^ 2) (1 - ℓ) ℓ := by
  convert ((hasDerivAt_id' ℓ).sub ((hasDerivAt_pow 2 ℓ).const_mul (1 / 2 : ℝ))) using 1
  push_cast
  ring

/-- LS, (26.3.5), p. 1096: the leisure condition `2χ̃(γ) = 1 − ℓ` gives `ℓ = L(γ)`. -/
theorem eq_26_3_5 {γ ℓ : ℝ} (hγ : 0 ≤ γ) : 2 * tm_chiT γ = 1 - ℓ ↔ ℓ = tm_L γ := by
  unfold tm_chiT tm_L
  have h1 : (1 + γ) ≠ 0 := by positivity
  constructor
  · intro h
    field_simp
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, (26.3.6), p. 1096: `χ(γ) = χ̃(γ)[1 − L(γ)] = 2γ²/(1+γ)²`. -/
theorem eq_26_3_6 {γ : ℝ} (hγ : 0 ≤ γ) : tm_chiT γ * (1 - tm_L γ) = tm_chi γ := by
  unfold tm_chiT tm_L tm_chi
  have h1 : (1 + γ) ≠ 0 := by positivity
  field_simp
  ring

/-- LS, p. 1096: the closed-economy allocation `(L(γ), χ(γ), χ(γ)/γ)` uses one unit of time. -/
theorem tm_closed_time {γ : ℝ} (hγ : 0 < γ) : tm_L γ + tm_chi γ + tm_chi γ / γ = 1 := by
  unfold tm_L tm_chi
  have h1 : (1 + γ) ≠ 0 := by positivity
  field_simp
  ring

/-- LS, §26.3.1, pp. 1095–1096: the closed-economy allocation `ℓ = L(γ)`, `n₁ = χ(γ)`,
`n₂ = χ(γ)/γ`, `c = ȳ + 2χ(γ)` maximises `u(c, ℓ)` over all `ℓ, n₁, n₂` with
`ℓ + n₁ + n₂ = 1` and `c = ȳ + 2 min{n₁, γ n₂}` (26.3.2)–(26.3.3). -/
theorem tm_closed_optimal {γ ybar ℓ n1 n2 : ℝ} (hγ : 0 < γ) (htime : ℓ + n1 + n2 = 1) :
    tm_u (ybar + 2 * min n1 (γ * n2)) ℓ ≤ tm_u (ybar + 2 * tm_chi γ) (tm_L γ) := by
  unfold tm_u tm_chi tm_L
  have h1 : (0 : ℝ) < 1 + γ := by positivity
  have hmin : min n1 (γ * n2) ≤ γ / (1 + γ) * (n1 + n2) := by
    rcases le_total n1 (γ * n2) with h | h
    · rw [min_eq_left h, div_mul_eq_mul_div, le_div_iff₀ h1]
      nlinarith
    · rw [min_eq_right h, div_mul_eq_mul_div, le_div_iff₀ h1]
      nlinarith
  have hkey : 2 * (γ / (1 + γ) * (1 - ℓ)) + ℓ - 1 / 2 * ℓ ^ 2 ≤
      2 * (2 * γ ^ 2 / (1 + γ) ^ 2) + (1 - γ) / (1 + γ) - 1 / 2 * ((1 - γ) / (1 + γ)) ^ 2 := by
    have : 2 * (2 * γ ^ 2 / (1 + γ) ^ 2) + (1 - γ) / (1 + γ) - 1 / 2 * ((1 - γ) / (1 + γ)) ^ 2
        - (2 * (γ / (1 + γ) * (1 - ℓ)) + ℓ - 1 / 2 * ℓ ^ 2) =
        1 / 2 * (ℓ - (1 - γ) / (1 + γ)) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (ℓ - (1 - γ) / (1 + γ))]
  have : n1 + n2 = 1 - ℓ := by linarith
  rw [this] at hmin
  nlinarith

/-- LS, p. 1096: country `L` (`γ = 1`) under autarky: `ℓ = 0`, `n₁ = n₂ = 0.5`, `c = ȳ + 1`. -/
theorem tm_autarky_L (ybar : ℝ) :
    tm_L 1 = 0 ∧ tm_chi 1 = 1 / 2 ∧ tm_chi 1 / 1 = 1 / 2 ∧ ybar + 2 * tm_chi 1 = ybar + 1 := by
  unfold tm_L tm_chi
  norm_num

/-- LS, p. 1097: free-trade market clearing `N n₁ᴸ + 1 = 0.5(N + 1)` gives
`n₁ᴸ = (N − 1)/(2N)`, and then `n₂ᴸ = 1 − n₁ᴸ = (N + 1)/(2N)`. -/
theorem tm_freeTrade_n1L {N n1L : ℝ} (hN : 0 < N) :
    N * n1L + 1 = 1 / 2 * (N + 1) ↔ n1L = (N - 1) / (2 * N) := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- LS, p. 1097: under free trade the world supply of good 2, `N n₂ᴸ = (N+1)/2`, equals world
demand `0.5(N+1)`, and `n₁ᴸ + n₂ᴸ = 1`. -/
theorem tm_freeTrade_clearing {N : ℝ} (hN : 0 < N) :
    N * ((N + 1) / (2 * N)) = 1 / 2 * (N + 1) ∧ (N - 1) / (2 * N) + (N + 1) / (2 * N) = 1 := by
  constructor
  · field_simp
  · field_simp
    ring

/-- LS, p. 1097: a household of `L` gets the same utility `u(ȳ + 1, 0)` under autarky and
under free trade. -/
theorem tm_freeTrade_L_same (ybar : ℝ) :
    tm_u (ybar + 2 * tm_chi 1) (tm_L 1) = tm_u (ybar + 1) 0 := by
  rw [(tm_autarky_L ybar).1, (tm_autarky_L ybar).2.2.2]

/-- The indirect utility of country `S` at tariff `t` (26.3.9), LS p. 1099:
`u_S(t) = ȳ + 2χ(1 − t) + L(1 − t) − 0.5 L(1 − t)²`. -/
noncomputable def tm_uS (ybar t : ℝ) : ℝ :=
  ybar + 2 * tm_chi (1 - t) + tm_L (1 - t) - 1 / 2 * tm_L (1 - t) ^ 2

/-- The indirect utility of country `L` at tariff `t` (26.3.9), LS p. 1099:
`u_L(t) = N(ȳ + 1) + t χ(1 − t)/(1 − t)`. -/
noncomputable def tm_uL (N ybar t : ℝ) : ℝ := N * (ybar + 1) + t * tm_chi (1 - t) / (1 - t)

/-- World welfare `u_W = u_S + u_L`, LS p. 1100. -/
noncomputable def tm_uW (N ybar t : ℝ) : ℝ := tm_uS ybar t + tm_uL N ybar t

/-- Closed form of `u_S`: `u_S(t) = ȳ + (5(1−t)² + 2(1−t) + 1)/(2(2−t)²)` for `t ≠ 2`. -/
theorem tm_uS_eq (ybar : ℝ) {t : ℝ} (ht : t ≠ 2) :
    tm_uS ybar t = ybar + (5 * (1 - t) ^ 2 + 2 * (1 - t) + 1) / (2 * (2 - t) ^ 2) := by
  unfold tm_uS tm_chi tm_L
  have h2 : (2 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have h3 : (1 + (1 - t)) ≠ 0 := by
    intro h
    apply h2
    linarith
  field_simp
  ring

/-- Closed form of `u_L`: `u_L(t) = N(ȳ + 1) + 2t(1−t)/(2−t)²` for `t < 1`. -/
theorem tm_uL_eq (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    tm_uL N ybar t = N * (ybar + 1) + 2 * t * (1 - t) / (2 - t) ^ 2 := by
  unfold tm_uL tm_chi
  have h1 : (1 - t) ≠ 0 := by
    intro h
    linarith
  have h2 : (2 - t) ≠ 0 := by
    intro h
    linarith
  have h3 : (1 + (1 - t)) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- LS, (26.3.7), p. 1098: with tariff `t < 1`, `S` sets `ℓ = L(1−t)`, `n₁ = 1 − L(1−t)`,
`n₂ = 0`; its production of good 1 equals what it keeps, `χ(1−t)`, plus its exports
`χ(1−t)/(1−t)`, and its consumption is `ȳ + 2χ(1−t)`. -/
theorem eq_26_3_7 {t : ℝ} (ht : t < 1) :
    tm_L (1 - t) + (1 - tm_L (1 - t)) + 0 = 1 ∧
      1 - tm_L (1 - t) = tm_chi (1 - t) + tm_chi (1 - t) / (1 - t) ∧
      (1 - t) * (tm_chi (1 - t) / (1 - t)) = tm_chi (1 - t) := by
  have h1 : (1 - t) ≠ 0 := by
    intro h
    linarith
  have h3 : (1 + (1 - t)) ≠ 0 := by
    intro h
    linarith
  refine ⟨by ring, ?_, ?_⟩
  · unfold tm_L tm_chi
    field_simp
    ring
  · field_simp

/-- `L`'s per-capita labour in good 1 under the tariff `t` (26.3.8). -/
noncomputable def tm_n1L (N t : ℝ) : ℝ := 1 / 2 - (1 - t / 2) * tm_chi (1 - t) / ((1 - t) * N)

/-- `L`'s per-capita labour in good 2 under the tariff `t` (26.3.8). -/
noncomputable def tm_n2L (N t : ℝ) : ℝ := 1 / 2 + (1 - t / 2) * tm_chi (1 - t) / ((1 - t) * N)

/-- `L`'s per-capita consumption under the tariff `t` (26.3.8). -/
noncomputable def tm_cL (N ybar t : ℝ) : ℝ := ybar + 1 + t * tm_chi (1 - t) / ((1 - t) * N)

/-- LS, (26.3.8), p. 1098, good 1: `L`'s production `N n₁ᴸ` plus its imports `χ/(1−t)` equals
its own use `N/2 + 0.5 t χ/(1−t)`; and `n₁ᴸ + n₂ᴸ = 1`. -/
theorem eq_26_3_8_good1 {N t : ℝ} (hN : 0 < N) (ht : t < 1) :
    N * tm_n1L N t + tm_chi (1 - t) / (1 - t) =
        N / 2 + 1 / 2 * t * tm_chi (1 - t) / (1 - t) ∧
      tm_n1L N t + tm_n2L N t = 1 := by
  have h1 : (1 - t) ≠ 0 := by
    intro h
    linarith
  unfold tm_n1L tm_n2L
  constructor
  · field_simp
    ring
  · ring

/-- LS, (26.3.8), p. 1098, good 2: `L`'s production `N n₂ᴸ` equals its exports `χ(1−t)` plus
its own use `N/2 + 0.5 t χ/(1−t)`, the same as its own use of good 1. -/
theorem eq_26_3_8_good2 {N t : ℝ} (hN : 0 < N) (ht : t < 1) :
    N * tm_n2L N t = tm_chi (1 - t) + (N / 2 + 1 / 2 * t * tm_chi (1 - t) / (1 - t)) := by
  have h1 : (1 - t) ≠ 0 := by
    intro h
    linarith
  unfold tm_n2L
  field_simp
  ring

/-- LS, (26.3.8), p. 1098: per-capita consumption in `L` is `ȳ` plus twice the per-capita use of
each intermediate good, `c_L = ȳ + 1 + t χ(1−t)/((1−t)N)`. -/
theorem eq_26_3_8_cons {N t ybar : ℝ} (hN : 0 < N) (ht : t < 1) :
    tm_cL N ybar t = ybar + 2 * ((N / 2 + 1 / 2 * t * tm_chi (1 - t) / (1 - t)) / N) := by
  have h1 : (1 - t) ≠ 0 := by
    intro h
    linarith
  unfold tm_cL
  field_simp
  ring

/-- LS, (26.3.9), p. 1099: `u_S(t) = u(c_S, ℓ_S)` and `u_L(t) = N u(c_L, ℓ_L)` at the
allocations (26.3.7)–(26.3.8). -/
theorem eq_26_3_9 {N ybar t : ℝ} (hN : 0 < N) :
    tm_uS ybar t = tm_u (ybar + 2 * tm_chi (1 - t)) (tm_L (1 - t)) ∧
      tm_uL N ybar t = N * tm_u (tm_cL N ybar t) 0 := by
  constructor
  · unfold tm_uS tm_u
    ring
  · unfold tm_uL tm_u tm_cL
    field_simp
    ring

/-- `S`'s autarky utility is `u_S(1 − γ_S)`: replacing `γ` by `1 − t` (LS p. 1098). -/
theorem tm_uS_autarky (ybar γS : ℝ) :
    tm_uS ybar (1 - γS) = tm_u (ybar + 2 * tm_chi γS) (tm_L γS) := by
  unfold tm_uS tm_u
  simp only [sub_sub_cancel]

/-- `S`'s free-trade utility is `u_S(0) = ȳ + 1`: `ℓ_S = 0`, `c_S = ȳ + 1` (LS p. 1097). -/
theorem tm_uS_zero (ybar : ℝ) : tm_uS ybar 0 = tm_u (ybar + 1) 0 := by
  unfold tm_uS tm_u tm_chi tm_L
  norm_num

/-- The closed-form derivative of `u_S` on `t < 2`. -/
theorem tm_uS_hasDerivAt (ybar : ℝ) {t : ℝ} (ht : t < 2) :
    HasDerivAt (tm_uS ybar) (-(4 * (1 - t)) / (2 - t) ^ 3) t := by
  have hne : ∀ s : ℝ, s < 2 → (2 - s) ≠ 0 := fun s hs h => by linarith
  have hev : (fun s => ybar + (5 * (1 - s) ^ 2 + 2 * (1 - s) + 1) / (2 * (2 - s) ^ 2)) =ᶠ[nhds t]
      tm_uS ybar := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (tm_uS_eq ybar (ne_of_lt hs)).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hp : HasDerivAt (fun s : ℝ => 5 * (1 - s) ^ 2 + 2 * (1 - s) + 1)
      (5 * (2 * (1 - t) * (-1)) + 2 * (-1)) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have := ((h1.pow 2).const_mul 5).add (h1.const_mul 2)
    convert this.add_const 1 using 1
    push_cast
    ring
  have hq : HasDerivAt (fun s : ℝ => 2 * (2 - s) ^ 2) (2 * (2 * (2 - t) * (-1))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    convert (h1.pow 2).const_mul 2 using 1
    push_cast
    ring
  have hq0 : 2 * (2 - t) ^ 2 ≠ 0 := by
    have := hne t ht
    positivity
  have := (hp.div hq hq0).const_add ybar
  convert this using 1
  have := hne t ht
  field_simp
  ring

/-- The closed-form derivative of `u_L` on `t < 1`. -/
theorem tm_uL_hasDerivAt (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (tm_uL N ybar) (2 * (2 - 3 * t) / (2 - t) ^ 3) t := by
  have hev : (fun s => N * (ybar + 1) + 2 * s * (1 - s) / (2 - s) ^ 2) =ᶠ[nhds t]
      tm_uL N ybar := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (tm_uL_eq N ybar hs).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hp : HasDerivAt (fun s : ℝ => 2 * s * (1 - s)) (2 * (1 - t) + 2 * t * (-1)) t := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact h2.mul h1
  have hq : HasDerivAt (fun s : ℝ => (2 - s) ^ 2) (2 * (2 - t) * (-1)) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    convert h1.pow 2 using 1
    push_cast
    ring
  have h2 : (2 - t) ≠ 0 := by
    intro h
    linarith
  have hq0 : (2 - t) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  have := (hp.div hq hq0).const_add (N * (ybar + 1))
  convert this using 1
  field_simp
  ring

/-- LS, (26.3.10a), p. 1099: `du_S/dt = −4(1 − t)/(2 − t)³ < 0` for tariffs `0 ≤ t < 1`. -/
theorem eq_26_3_10a (ybar : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (tm_uS ybar) (-(4 * (1 - t)) / (2 - t) ^ 3) t ∧
      -(4 * (1 - t)) / (2 - t) ^ 3 < 0 := by
  refine ⟨tm_uS_hasDerivAt ybar (by linarith), ?_⟩
  have h2 : 0 < 2 - t := by linarith
  have : 0 < 4 * (1 - t) := by linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- LS, (26.3.10b), p. 1099: `du_L/dt = 2(2 − 3t)/(2 − t)³`, positive for `t < 2/3` and
nonpositive for `2/3 ≤ t < 1`. -/
theorem eq_26_3_10b (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (tm_uL N ybar) (2 * (2 - 3 * t) / (2 - t) ^ 3) t ∧
      (t < 2 / 3 → 0 < 2 * (2 - 3 * t) / (2 - t) ^ 3) ∧
      (2 / 3 ≤ t → 2 * (2 - 3 * t) / (2 - t) ^ 3 ≤ 0) := by
  have h2 : 0 < 2 - t := by linarith
  refine ⟨tm_uL_hasDerivAt N ybar ht, fun h => ?_, fun h => ?_⟩
  · have : 0 < 2 * (2 - 3 * t) := by linarith
    positivity
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The derivative of `u_L` agrees with its closed form near any `t < 1`. -/
theorem tm_deriv_uL_eventually (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    (fun s => 2 * (2 - 3 * s) / (2 - s) ^ 3) =ᶠ[nhds t] deriv (tm_uL N ybar) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact (tm_uL_hasDerivAt N ybar hs).deriv.symm

/-- The derivative of `u_S` agrees with its closed form near any `t < 2`. -/
theorem tm_deriv_uS_eventually (ybar : ℝ) {t : ℝ} (ht : t < 2) :
    (fun s => -(4 * (1 - s)) / (2 - s) ^ 3) =ᶠ[nhds t] deriv (tm_uS ybar) := by
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact (tm_uS_hasDerivAt ybar hs).deriv.symm

/-- The derivative of `2(2 − 3s)/(2 − s)³` is `−12s/(2 − s)⁴`. -/
theorem tm_hasDerivAt_dL {t : ℝ} (ht : t < 2) :
    HasDerivAt (fun s => 2 * (2 - 3 * s) / (2 - s) ^ 3) (-(12 * t) / (2 - t) ^ 4) t := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * (2 - 3 * s)) (2 * (-3)) t := by
    have := ((hasDerivAt_id t).const_mul 3).const_sub 2
    simpa using this.const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => (2 - s) ^ 3) (3 * (2 - t) ^ 2 * (-1)) t := by
    have h : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    convert h.pow 3 using 1
  have hne : (2 - t) ≠ 0 := by
    intro h
    linarith
  convert h1.div h2 (pow_ne_zero 3 hne) using 1
  field_simp
  ring

/-- LS, (26.3.10c), p. 1099: `d²u_L/dt² = −12t/(2 − t)⁴ ≤ 0` for `0 ≤ t < 1`. -/
theorem eq_26_3_10c (N ybar : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    HasDerivAt (deriv (tm_uL N ybar)) (-(12 * t) / (2 - t) ^ 4) t ∧
      -(12 * t) / (2 - t) ^ 4 ≤ 0 := by
  refine ⟨(tm_hasDerivAt_dL (by linarith)).congr_of_eventuallyEq
    (tm_deriv_uL_eventually N ybar ht).symm, ?_⟩
  have h2 : 0 < 2 - t := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The closed-form derivative of `u_W` on `t < 1`. -/
theorem tm_uW_hasDerivAt (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (tm_uW N ybar) (-(2 * t) / (2 - t) ^ 3) t := by
  have := (tm_uS_hasDerivAt ybar (by linarith : t < 2)).add (tm_uL_hasDerivAt N ybar ht)
  refine this.congr_deriv ?_
  ring

/-- LS, (26.3.12a), p. 1100: `du_W/dt = −2t/(2 − t)³ ≤ 0` for `0 ≤ t < 1`. -/
theorem eq_26_3_12a (N ybar : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    HasDerivAt (tm_uW N ybar) (-(2 * t) / (2 - t) ^ 3) t ∧ -(2 * t) / (2 - t) ^ 3 ≤ 0 := by
  refine ⟨tm_uW_hasDerivAt N ybar ht, ?_⟩
  have h2 : 0 < 2 - t := by linarith
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- The derivative of `−2s/(2 − s)³` is `−4(1 + s)/(2 − s)⁴`. -/
theorem tm_hasDerivAt_dW {t : ℝ} (ht : t < 2) :
    HasDerivAt (fun s => -(2 * s) / (2 - s) ^ 3) (-(4 * (1 + t)) / (2 - t) ^ 4) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) t := by
    have := ((hasDerivAt_id' t).const_mul (2 : ℝ)).neg
    convert this using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ => (2 - s) ^ 3) (3 * (2 - t) ^ 2 * (-1)) t := by
    have h : HasDerivAt (fun s : ℝ => 2 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 2
    convert h.pow 3 using 1
  have hne : (2 - t) ≠ 0 := by
    intro h
    linarith
  convert h1.div h2 (pow_ne_zero 3 hne) using 1
  field_simp
  ring

/-- LS, (26.3.12b), p. 1100: `d²u_W/dt² = −4(1 + t)/(2 − t)⁴ < 0` for `0 ≤ t < 1`. -/
theorem eq_26_3_12b (N ybar : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) :
    HasDerivAt (deriv (tm_uW N ybar)) (-(4 * (1 + t)) / (2 - t) ^ 4) t ∧
      -(4 * (1 + t)) / (2 - t) ^ 4 < 0 := by
  have hev : (fun s => -(2 * s) / (2 - s) ^ 3) =ᶠ[nhds t] deriv (tm_uW N ybar) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (tm_uW_hasDerivAt N ybar hs).deriv.symm
  refine ⟨(tm_hasDerivAt_dW (by linarith)).congr_of_eventuallyEq hev.symm, ?_⟩
  have h2 : 0 < 2 - t := by linarith
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- `u_L` is continuous on `t < 1`. -/
theorem tm_uL_continuousOn (N ybar : ℝ) : ContinuousOn (tm_uL N ybar) (Iio 1) :=
  fun _ hs => (tm_uL_hasDerivAt N ybar hs).continuousAt.continuousWithinAt

/-- `u_S` is continuous on `t < 2`. -/
theorem tm_uS_continuousOn (ybar : ℝ) : ContinuousOn (tm_uS ybar) (Iio 2) :=
  fun _ hs => (tm_uS_hasDerivAt ybar hs).continuousAt.continuousWithinAt

/-- `u_W` is continuous on `t < 1`. -/
theorem tm_uW_continuousOn (N ybar : ℝ) : ContinuousOn (tm_uW N ybar) (Iio 1) :=
  fun _ hs => (tm_uW_hasDerivAt N ybar hs).continuousAt.continuousWithinAt

/-- LS, p. 1099: `u_L` attains its maximum over tariffs `t < 1` at `t = 2/3`, and only there:
`u_L(2/3) − u_L(t) = (3t − 2)²/(4(2 − t)²)`. -/
theorem tm_uL_max (N ybar : ℝ) {t : ℝ} (ht : t < 1) :
    tm_uL N ybar (2 / 3) - tm_uL N ybar t = (3 * t - 2) ^ 2 / (4 * (2 - t) ^ 2) := by
  rw [tm_uL_eq N ybar ht, tm_uL_eq N ybar (by norm_num)]
  have hne : (2 - t) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `u_L` is strictly increasing on `[0, 2/3]`. -/
theorem tm_uL_strictMonoOn (N ybar : ℝ) : StrictMonoOn (tm_uL N ybar) (Icc 0 (2 / 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (2 / 3)) ?_ ?_
  · exact (tm_uL_continuousOn N ybar).mono (fun s hs => by
      simp only [mem_Icc] at hs
      simp only [mem_Iio]
      linarith [hs.2])
  · intro x hx
    rw [interior_Icc] at hx
    rw [(tm_uL_hasDerivAt N ybar (by linarith [hx.2])).deriv]
    exact (eq_26_3_10b N ybar (by linarith [hx.2])).2.1 hx.2

/-- `u_S` is strictly decreasing on `[0, 1]`. -/
theorem tm_uS_strictAntiOn (ybar : ℝ) : StrictAntiOn (tm_uS ybar) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · exact (tm_uS_continuousOn ybar).mono (fun s hs => by
      simp only [mem_Icc] at hs
      simp only [mem_Iio]
      linarith [hs.2])
  · intro x hx
    rw [interior_Icc] at hx
    rw [(tm_uS_hasDerivAt ybar (by linarith [hx.2])).deriv]
    exact (eq_26_3_10a ybar hx.2).2

/-- The Nash tariff `t^N = min{2/3, 1 − γ_S}` (LS p. 1099). -/
noncomputable def tm_tN (γS : ℝ) : ℝ := min (2 / 3) (1 - γS)

/-- LS, (26.3.11), p. 1099: for `0 < γ_S < 1`, `t^N = min{2/3, 1 − γ_S}` is the unique
maximiser of `u_L` over the admissible tariffs `[0, 1 − γ_S]`. -/
theorem eq_26_3_11 (N ybar : ℝ) {γS : ℝ} (hγ0 : 0 < γS) (hγ1 : γS < 1) :
    tm_tN γS ∈ Icc 0 (1 - γS) ∧
      ∀ t ∈ Icc 0 (1 - γS), t ≠ tm_tN γS → tm_uL N ybar t < tm_uL N ybar (tm_tN γS) := by
  unfold tm_tN
  refine ⟨⟨le_min (by norm_num) (by linarith), min_le_right _ _⟩, ?_⟩
  intro t ht hne
  rcases le_total (2 / 3 : ℝ) (1 - γS) with h | h
  · rw [min_eq_left h] at hne ⊢
    have hlt : t < 1 := by linarith [ht.2]
    have := tm_uL_max N ybar hlt
    have hpos : 0 < (3 * t - 2) ^ 2 / (4 * (2 - t) ^ 2) := by
      have : 3 * t - 2 ≠ 0 := by
        intro h0
        apply hne
        linarith
      have h2 : 0 < 2 - t := by linarith
      positivity
    linarith
  · rw [min_eq_right h] at hne ⊢
    refine tm_uL_strictMonoOn N ybar ⟨ht.1, by linarith [ht.2]⟩ ⟨by linarith, h⟩ ?_
    exact lt_of_le_of_ne ht.2 hne

/-- `0 < t^N` for `γ_S < 1`. -/
theorem tm_tN_pos {γS : ℝ} (hγ1 : γS < 1) : 0 < tm_tN γS :=
  lt_min (by norm_num) (by linarith)

/-- LS, Remark, p. 1099: at the Nash tariff, `S` gains from trade (relative to its autarky utility
`u_S(1 − γ_S)`) if `2/3 < 1 − γ_S`. -/
theorem tm_remark_gain (ybar : ℝ) {γS : ℝ} (hγ0 : 0 < γS) (h : 2 / 3 < 1 - γS) :
    tm_u (ybar + 2 * tm_chi γS) (tm_L γS) < tm_uS ybar (tm_tN γS) := by
  rw [← tm_uS_autarky]
  unfold tm_tN
  rw [min_eq_left h.le]
  exact tm_uS_strictAntiOn ybar ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ h

/-- LS, Remark, p. 1099: `S` gets no gains from trade at the Nash tariff if `1 − γ_S ≤ 2/3`. -/
theorem tm_remark_no_gain (ybar : ℝ) {γS : ℝ} (h : 1 - γS ≤ 2 / 3) :
    tm_uS ybar (tm_tN γS) = tm_u (ybar + 2 * tm_chi γS) (tm_L γS) := by
  rw [← tm_uS_autarky]
  unfold tm_tN
  rw [min_eq_right h]

/-- LS, p. 1097: `S` gains from free trade: `u_S(0) > u_S(1 − γ_S)`, its autarky utility. -/
theorem tm_freeTrade_S_gains (ybar : ℝ) {γS : ℝ} (hγ0 : 0 < γS) (hγ1 : γS < 1) :
    tm_u (ybar + 2 * tm_chi γS) (tm_L γS) < tm_u (ybar + 1) 0 := by
  rw [← tm_uS_autarky, ← tm_uS_zero]
  exact tm_uS_strictAntiOn ybar ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

/-- `u_W` is strictly decreasing on `[0, 1)`. -/
theorem tm_uW_strictAntiOn (N ybar : ℝ) : StrictAntiOn (tm_uW N ybar) (Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 1) ?_ ?_
  · exact (tm_uW_continuousOn N ybar).mono (fun s hs => hs.2)
  · intro x hx
    rw [interior_Ico] at hx
    rw [(tm_uW_hasDerivAt N ybar hx.2).deriv]
    have h2 : 0 < 2 - x := by linarith [hx.2]
    exact div_neg_of_neg_of_pos (by linarith [hx.1]) (by positivity)

/-- `u_W` is strictly concave on `[0, 1)`. -/
theorem tm_uW_strictConcaveOn (N ybar : ℝ) : StrictConcaveOn ℝ (Ico 0 1) (tm_uW N ybar) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico 0 1)
    ((tm_uW_continuousOn N ybar).mono (fun s hs => hs.2)) ?_
  rw [interior_Ico]
  have hk : StrictAntiOn (fun s : ℝ => -(2 * s) / (2 - s) ^ 3) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
    · intro s hs
      exact (tm_hasDerivAt_dW (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(tm_hasDerivAt_dW (by linarith [hx.2])).deriv]
      have h2 : 0 < 2 - x := by linarith [hx.2]
      exact div_neg_of_neg_of_pos (by linarith [hx.1]) (by positivity)
  intro x hx y hy hxy
  rw [(tm_uW_hasDerivAt N ybar hx.2).deriv, (tm_uW_hasDerivAt N ybar hy.2).deriv]
  exact hk ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

/-- `u_L` is strictly concave on `[0, 1)`. -/
theorem tm_uL_strictConcaveOn (N ybar : ℝ) : StrictConcaveOn ℝ (Ico 0 1) (tm_uL N ybar) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ico 0 1)
    ((tm_uL_continuousOn N ybar).mono (fun s hs => hs.2)) ?_
  rw [interior_Ico]
  have hk : StrictAntiOn (fun s : ℝ => 2 * (2 - 3 * s) / (2 - s) ^ 3) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
    · intro s hs
      exact (tm_hasDerivAt_dL (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(tm_hasDerivAt_dL (by linarith [hx.2])).deriv]
      have h2 : 0 < 2 - x := by linarith [hx.2]
      exact div_neg_of_neg_of_pos (by linarith [hx.1]) (by positivity)
  intro x hx y hy hxy
  rw [(tm_uL_hasDerivAt N ybar hx.2).deriv, (tm_uL_hasDerivAt N ybar hy.2).deriv]
  exact hk ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

/-- **Proposition 1** (LS, p. 1100). For `0 < γ_S < 1`: world welfare `u_W` is strictly concave and
strictly decreasing on tariffs `t ∈ [0, 1)`, so it is maximised at `t = 0`; `u_L` is strictly
concave and maximised over `[0, 1 − γ_S]` at `t^N > 0`; therefore `u_L(t^N) > u_L(0)`. -/
theorem proposition_26_1 (N ybar : ℝ) {γS : ℝ} (hγ0 : 0 < γS) (hγ1 : γS < 1) :
    StrictConcaveOn ℝ (Ico 0 1) (tm_uW N ybar) ∧ StrictAntiOn (tm_uW N ybar) (Ico 0 1) ∧
      (∀ t ∈ Ioo 0 1, tm_uW N ybar t < tm_uW N ybar 0) ∧
      StrictConcaveOn ℝ (Ico 0 1) (tm_uL N ybar) ∧ 0 < tm_tN γS ∧
      (∀ t ∈ Icc 0 (1 - γS), tm_uL N ybar t ≤ tm_uL N ybar (tm_tN γS)) ∧
      tm_uL N ybar 0 < tm_uL N ybar (tm_tN γS) := by
  have h11 := eq_26_3_11 N ybar hγ0 hγ1
  refine ⟨tm_uW_strictConcaveOn N ybar, tm_uW_strictAntiOn N ybar, ?_,
    tm_uL_strictConcaveOn N ybar, tm_tN_pos hγ1, ?_, ?_⟩
  · intro t ht
    exact tm_uW_strictAntiOn N ybar ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2⟩ ht.1
  · intro t ht
    by_cases h : t = tm_tN γS
    · rw [h]
    · exact (h11.2 t ht h).le
  · exact h11.2 0 ⟨le_rfl, by linarith⟩ (tm_tN_pos hγ1).ne

end LS.InternationalTrade
