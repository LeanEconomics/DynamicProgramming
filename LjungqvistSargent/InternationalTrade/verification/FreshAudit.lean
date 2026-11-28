import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import DynamicGames.RGSimple
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The repeated tariff game and time-invariant transfers

Ljungqvist and Sargent (LS), §26.3.5–§26.3.7, pp. 1100–1104.

* `TGEnv`: the primitives the book uses from §26.3.4 on — indirect utilities `u_L, u_S`, the largest
  admissible tariff `τ = 1 − γ_S`, the Nash tariff `t^N ∈ (0, τ]` maximising `u_L`, `u_L` strictly
  increasing on `[0, t^N]`, `u_W = u_S + u_L` decreasing with `u_W(t) < u_W(0)` for `t > 0`,
  continuity and concavity. The Bond–Park economy of §26.3.1–§26.3.4 is an instance
  (`tg_bpEnv`), and so is the economy of Exercise 26.1 (`ex_env` in `Exercises`).
* The payoffs (26.3.13) and the one-period Nash equilibrium `(t^N, 0)` (`tg_stageNash`,
  `tg_stageNash_char`).
* The repeated game (§26.3.6) is Miao's repeated game (`Miao.DynamicGames.rg_IsSPE`, dependency
  `DynamicGames`), with actions `t ∈ [0, τ]` and `e ∈ [0, Ē]`; repeating the static Nash
  equilibrium is an SPE (`tg_nash_isSPE`).
* Time-invariant transfers (§26.3.7): (26.3.15)–(26.3.23) (`eq_26_3_17`, `eq_26_3_19`,
  `eq_26_3_21`, `eq_26_3_22`, `eq_26_3_23`, `tg_betac_mem`), the frontier (26.3.24)
  (`eq_26_3_24`), and **Proposition 2**: the grim-trigger profile supporting `(0, e_S)` is an SPE
  iff `e_min ≤ e_S ≤ e_max` (`proposition_26_2_trigger`), so every `v_L ∈ [v*_L, v**_L]` is
  attained on the unconstrained frontier with `e_S > 0` when `β > β_c` (`proposition_26_2`).
* (26.3.25): `v*_L = v^N_L + β⁻¹(u_L(t^N) − u_L(0)) > v^N_L` (`eq_26_3_25`).

Departures: Miao's payoffs are discounted averages `(1 − β) Σ βᵗ rᵢ`, so the book's values (26.3.14)
are these divided by `1 − β`; transfers are bounded by an arbitrary `Ē ≥ e_max` (bounded stage
payoffs are needed for the one-shot deviation principle). (26.3.23) prints `u_S(t_t^N)` for
`u_S(t_L^N)`.
-/

namespace LS.InternationalTrade

open Set Miao.DynamicGames

/-- The primitives of the Bond–Park tariff problem (LS, §26.3.4–§26.3.5). Player `L` sets a tariff
`t ∈ [0, τ]`; `t^N` maximises `u_L` there. -/
structure TGEnv where
  /-- `L`'s indirect utility `u_L(t)`. -/
  uL : ℝ → ℝ
  /-- `S`'s indirect utility `u_S(t)`. -/
  uS : ℝ → ℝ
  /-- The largest admissible tariff (`1 − γ_S` in the book). -/
  τ : ℝ
  /-- The Nash tariff. -/
  tN : ℝ
  tN_pos : 0 < tN
  tN_le : tN ≤ τ
  uL_le : ∀ t ∈ Icc 0 τ, uL t ≤ uL tN
  uL_strictMonoOn : StrictMonoOn uL (Icc 0 tN)
  uW_antitoneOn : AntitoneOn (fun t => uS t + uL t) (Icc 0 τ)
  uW_lt : ∀ t ∈ Ioc 0 τ, uS t + uL t < uS 0 + uL 0
  uL_cont : ContinuousOn uL (Icc 0 τ)
  uS_cont : ContinuousOn uS (Icc 0 τ)
  uL_concave : ConcaveOn ℝ (Icc 0 τ) uL
  uW_concave : ConcaveOn ℝ (Icc 0 τ) (fun t => uS t + uL t)

/-- The Bond–Park economy of §26.3.1–§26.3.4 with `0 < γ_S < 1` as a `TGEnv`: `τ = 1 − γ_S`,
`t^N = min{2/3, 1 − γ_S}`. -/
noncomputable def tg_bpEnv (N ybar : ℝ) {γS : ℝ} (h0 : 0 < γS) (h1 : γS < 1) : TGEnv where
  uL := tm_uL N ybar
  uS := tm_uS ybar
  τ := 1 - γS
  tN := tm_tN γS
  tN_pos := tm_tN_pos h1
  tN_le := min_le_right _ _
  uL_le := fun t ht => (proposition_26_1 N ybar h0 h1).2.2.2.2.2.1 t ht
  uL_strictMonoOn := (tm_uL_strictMonoOn N ybar).mono (Icc_subset_Icc le_rfl (min_le_left _ _))
  uW_antitoneOn := (tm_uW_strictAntiOn N ybar).antitoneOn.mono
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
  uW_lt := fun t ht => tm_uW_strictAntiOn N ybar ⟨le_rfl, by norm_num⟩
    ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
  uL_cont := (tm_uL_continuousOn N ybar).mono (fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2])
  uS_cont := (tm_uS_continuousOn ybar).mono (fun t ht => by
    simp only [mem_Iio]
    linarith [ht.2])
  uL_concave := (tm_uL_strictConcaveOn N ybar).concaveOn.subset
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (convex_Icc 0 _)
  uW_concave := (tm_uW_strictConcaveOn N ybar).concaveOn.subset
    (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) (convex_Icc 0 _)

/-- LS, (26.3.13a), p. 1100: `r_L(t, e) = u_L(t) + e`. -/
def tg_rL (E : TGEnv) (t e : ℝ) : ℝ := E.uL t + e

/-- LS, (26.3.13b), p. 1100: `r_S(t, e) = u_S(t) − e`. -/
def tg_rS (E : TGEnv) (t e : ℝ) : ℝ := E.uS t - e

/-- LS, §26.3.5, p. 1101: `(t^N, 0)` is a one-period Nash equilibrium of the game with payoffs
(26.3.13): `t^N` is a best reply of `L` to every transfer and `e = 0` is a best reply of `S` to
every tariff. -/
theorem tg_stageNash (E : TGEnv) :
    (∀ t ∈ Icc 0 E.τ, ∀ e, tg_rL E t e ≤ tg_rL E E.tN e) ∧
      (∀ t e, 0 ≤ e → tg_rS E t e ≤ tg_rS E t 0) := by
  refine ⟨fun t ht e => ?_, fun t e he => ?_⟩
  · unfold tg_rL
    linarith [E.uL_le t ht]
  · unfold tg_rS
    linarith

/-- LS, §26.3.5, p. 1101: in every one-period Nash equilibrium `(t, e)` the transfer is `e = 0`
and `t` maximises `u_L` (so `u_L(t) = u_L(t^N)`); hence `u_L(t) > u_L(0)` and `u_S(0) > u_S(t)`. -/
theorem tg_stageNash_char (E : TGEnv) {t e : ℝ} (ht : t ∈ Icc 0 E.τ) (he : 0 ≤ e)
    (hL : ∀ t' ∈ Icc 0 E.τ, tg_rL E t' e ≤ tg_rL E t e)
    (hS : ∀ e', 0 ≤ e' → tg_rS E t e' ≤ tg_rS E t e) :
    e = 0 ∧ E.uL t = E.uL E.tN ∧ E.uL 0 < E.uL t ∧ E.uS t < E.uS 0 := by
  have he0 : e = 0 := by
    have := hS 0 le_rfl
    unfold tg_rS at this
    linarith
  have hmax : E.uL t = E.uL E.tN := by
    have h1 := hL E.tN ⟨E.tN_pos.le, E.tN_le⟩
    have h2 := E.uL_le t ht
    unfold tg_rL at h1
    linarith
  have hL0 : E.uL 0 < E.uL E.tN :=
    E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨E.tN_pos.le, le_rfl⟩ E.tN_pos
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hmax
      linarith
    · exact h
  refine ⟨he0, hmax, by linarith, ?_⟩
  have := E.uW_lt t ⟨ht0, ht.2⟩
  linarith

/-- `Δ_L = u_L(t^N) − u_L(0)`, what `L` loses by moving from the Nash tariff to free trade. -/
def tg_DL (E : TGEnv) : ℝ := E.uL E.tN - E.uL 0

/-- `Δ_S = u_S(0) − u_S(t^N)`, what `S` gains by moving from the Nash tariff to free trade. -/
def tg_DS (E : TGEnv) : ℝ := E.uS 0 - E.uS E.tN

/-- `0 < Δ_L` (Proposition 1: `u_L(t^N) > u_L(0)`). -/
theorem tg_DL_pos (E : TGEnv) : 0 < tg_DL E := by
  unfold tg_DL
  linarith [E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨E.tN_pos.le, le_rfl⟩ E.tN_pos]

/-- LS, p. 1103: `Δ_L < Δ_S`: `S` gains more from free trade than `L` loses, because `u_W` is
maximised at `0`. -/
theorem tg_DL_lt_DS (E : TGEnv) : tg_DL E < tg_DS E := by
  unfold tg_DL tg_DS
  linarith [E.uW_lt E.tN ⟨E.tN_pos, E.tN_le⟩]

/-- Nash values `v^N_i = u_i(t^N)/(1 − β)` (LS p. 1102). -/
noncomputable def tg_vNL (E : TGEnv) (β : ℝ) : ℝ := E.uL E.tN / (1 - β)

/-- `S`'s Nash value `v^N_S = u_S(t^N)/(1 − β)`. -/
noncomputable def tg_vNS (E : TGEnv) (β : ℝ) : ℝ := E.uS E.tN / (1 - β)

/-- (26.3.18): `e_min = (u_L(t^N) − u_L(0))/β`. -/
noncomputable def tg_emin (E : TGEnv) (β : ℝ) : ℝ := tg_DL E / β

/-- (26.3.20): `e_max = β(u_S(0) − u_S(t^N))`. -/
noncomputable def tg_emax (E : TGEnv) (β : ℝ) : ℝ := β * tg_DS E

/-- (26.3.21): `v*_L = β⁻¹(v^N_L − u_L(0))`. -/
noncomputable def tg_vstar (E : TGEnv) (β : ℝ) : ℝ := (tg_vNL E β - E.uL 0) / β

/-- (26.3.22): `v**_L = (u_L(0) + β(u_S(0) − u_S(t^N)))/(1 − β)`. -/
noncomputable def tg_vss (E : TGEnv) (β : ℝ) : ℝ := (E.uL 0 + β * tg_DS E) / (1 - β)

/-- (26.3.23) (corrected): `β_c = √((u_L(t^N) − u_L(0))/(u_S(0) − u_S(t^N)))`. -/
noncomputable def tg_betac (E : TGEnv) : ℝ := Real.sqrt (tg_DL E / tg_DS E)

/-- The unconstrained frontier's total `W = u_W(0)/(1 − β)` (LS p. 1111). -/
noncomputable def tg_W (E : TGEnv) (β : ℝ) : ℝ := (E.uS 0 + E.uL 0) / (1 - β)

/-- LS, (26.3.15) ⟺ (26.3.17), p. 1102: `L` prefers free trade with the constant transfer `e`,
`(u_L(0) + e)/(1 − β) ≥ u_L(t^N) + e + βv^N_L`, iff `e ≥ (u_L(t^N) − u_L(0))/β = e_min`. -/
theorem eq_26_3_17 (E : TGEnv) {β e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    E.uL E.tN + e + β * tg_vNL E β ≤ (E.uL 0 + e) / (1 - β) ↔ tg_emin E β ≤ e := by
  unfold tg_vNL tg_emin tg_DL
  have h1 : 0 < 1 - β := by linarith
  rw [div_le_iff₀ hβ0, le_div_iff₀ h1]
  have : (E.uL E.tN + e + β * (E.uL E.tN / (1 - β))) * (1 - β) =
      E.uL E.tN + e * (1 - β) := by
    field_simp
    ring
  rw [this]
  constructor <;> intro h <;> nlinarith

/-- LS, (26.3.16) ⟺ (26.3.19), p. 1103: `S` prefers free trade with the constant transfer `e`,
`(u_S(0) − e)/(1 − β) ≥ u_S(0) + βv^N_S`, iff `e ≤ β(u_S(0) − u_S(t^N)) = e_max`. -/
theorem eq_26_3_19 (E : TGEnv) {β e : ℝ} (hβ1 : β < 1) :
    E.uS 0 + β * tg_vNS E β ≤ (E.uS 0 - e) / (1 - β) ↔ e ≤ tg_emax E β := by
  unfold tg_vNS tg_emax tg_DS
  have h1 : 0 < 1 - β := by linarith
  rw [le_div_iff₀ h1]
  have : (E.uS 0 + β * (E.uS E.tN / (1 - β))) * (1 - β) =
      E.uS 0 * (1 - β) + β * E.uS E.tN := by
    field_simp
  rw [this]
  constructor <;> intro h <;> nlinarith

/-- LS, (26.3.21), p. 1103: the value `v_L` delivered by the transfer `e_min` is `v*_L`. -/
theorem eq_26_3_21 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (E.uL 0 + tg_emin E β) / (1 - β) = tg_vstar E β := by
  unfold tg_emin tg_vstar tg_vNL tg_DL
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- LS, (26.3.22), p. 1103: the value `v_L` delivered by the transfer `e_max` is `v**_L`. -/
theorem eq_26_3_22 (E : TGEnv) (β : ℝ) :
    (E.uL 0 + tg_emax E β) / (1 - β) = tg_vss E β := rfl

/-- LS, (26.3.25), p. 1104: `v*_L = β⁻¹(u_L(t^N) + βv^N_L − u_L(0)) = v^N_L + β⁻¹Δ_L > v^N_L`. -/
theorem eq_26_3_25 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    tg_vstar E β = (E.uL E.tN + β * tg_vNL E β - E.uL 0) / β ∧
      tg_vstar E β = tg_vNL E β + tg_DL E / β ∧ tg_vNL E β < tg_vstar E β := by
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hb : β ≠ 0 := hβ0.ne'
  have e2 : tg_vstar E β = tg_vNL E β + tg_DL E / β := by
    unfold tg_vstar tg_vNL tg_DL
    field_simp
    ring
  refine ⟨?_, e2, ?_⟩
  · unfold tg_vstar tg_vNL
    field_simp
    ring
  · rw [e2]
    have := div_pos (tg_DL_pos E) hβ0
    linarith

/-- LS, (26.3.23), p. 1103: `v*_L < v**_L` (the interval `[v*_L, v**_L]` is nonempty) iff
`β > β_c`, and `v*_L = v**_L` exactly at `β = β_c`. -/
theorem eq_26_3_23 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (tg_vstar E β < tg_vss E β ↔ tg_betac E < β) ∧
      (tg_vstar E β = tg_vss E β ↔ β = tg_betac E) := by
  have h1 : 0 < 1 - β := by linarith
  have hDS : 0 < tg_DS E := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  have hv : tg_vstar E β = (E.uL 0 + tg_emin E β) / (1 - β) := (eq_26_3_21 E hβ0 hβ1).symm
  have hmono : ∀ x y : ℝ, (E.uL 0 + x) / (1 - β) < (E.uL 0 + y) / (1 - β) ↔ x < y := by
    intro x y
    rw [div_lt_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hmin : tg_emin E β = tg_DL E / β := rfl
  have hmax : tg_emax E β = β * tg_DS E := rfl
  have hq0 : 0 ≤ tg_DL E / tg_DS E := div_nonneg (tg_DL_pos E).le hDS.le
  have hlt : tg_emin E β < tg_emax E β ↔ tg_DL E / tg_DS E < β ^ 2 := by
    rw [hmin, hmax, div_lt_iff₀ hβ0, div_lt_iff₀ hDS]
    constructor <;> intro h <;> nlinarith
  have heq : tg_emin E β = tg_emax E β ↔ tg_DL E / tg_DS E = β ^ 2 := by
    rw [hmin, hmax, div_eq_iff hβ0.ne', div_eq_iff hDS.ne']
    constructor <;> intro h <;> nlinarith
  have hsqrt : tg_betac E < β ↔ tg_DL E / tg_DS E < β ^ 2 := by
    unfold tg_betac
    exact Real.sqrt_lt' hβ0
  have hsqrt_eq : β = tg_betac E ↔ tg_DL E / tg_DS E = β ^ 2 := by
    unfold tg_betac
    constructor
    · intro h
      rw [h, Real.sq_sqrt hq0]
    · intro h
      rw [h, Real.sqrt_sq hβ0.le]
  constructor
  · rw [hv, ← eq_26_3_22, hmono, hlt, hsqrt]
  · rw [hv, ← eq_26_3_22, div_left_inj' h1.ne', add_right_inj, heq, hsqrt_eq]

/-- LS, p. 1103: `β_c ∈ (0, 1)`. -/
theorem tg_betac_mem (E : TGEnv) : 0 < tg_betac E ∧ tg_betac E < 1 := by
  have hDS : 0 < tg_DS E := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  have hq : 0 < tg_DL E / tg_DS E := div_pos (tg_DL_pos E) hDS
  have hq1 : tg_DL E / tg_DS E < 1 := (div_lt_one hDS).2 (tg_DL_lt_DS E)
  refine ⟨Real.sqrt_pos.2 hq, ?_⟩
  unfold tg_betac
  rw [Real.sqrt_lt' one_pos]
  linarith

/-- LS, (26.3.24), p. 1103: a constant free-trade policy `(0, e)` gives the pair
`v_L = (u_L(0) + e)/(1 − β)`, `v_S = (u_S(0) − e)/(1 − β)` on the unconstrained frontier
`v_S = u_W(0)/(1 − β) − v_L`. -/
theorem eq_26_3_24 (E : TGEnv) (β e : ℝ) :
    (E.uS 0 - e) / (1 - β) = tg_W E β - (E.uL 0 + e) / (1 - β) := by
  unfold tg_W
  ring

/-! ### The repeated game -/

/-- Action bounds: tariffs in `[0, τ]` (player `0 = L`), transfers in `[0, Ē]` (player `1 = S`). -/
def tg_bd (E : TGEnv) (Ebar : ℝ) : Fin 2 → ℝ := ![E.τ, Ebar]

/-- The action sets of the repeated tariff game. -/
abbrev tg_A (E : TGEnv) (Ebar : ℝ) : Fin 2 → Type := fun i => ↥(Icc (0 : ℝ) (tg_bd E Ebar i))

/-- The stage payoffs (26.3.13) as a function of the action profile. -/
noncomputable def tg_pay (E : TGEnv) (Ebar : ℝ) (a : rg_Prof (tg_A E Ebar)) : Fin 2 → ℝ :=
  ![tg_rL E (a 0) (a 1), tg_rS E (a 0) (a 1)]

/-- The profile `(t, e)`. -/
def tg_prof (E : TGEnv) (Ebar t e : ℝ) (ht : t ∈ Icc 0 E.τ) (he : e ∈ Icc 0 Ebar) :
    rg_Prof (tg_A E Ebar) :=
  fun i => ⟨![t, e] i, by
    fin_cases i
    · exact ht
    · exact he⟩

/-- Stage payoffs are bounded. -/
theorem tg_pay_bound (E : TGEnv) {Ebar : ℝ} :
    ∃ M, ∀ (a : rg_Prof (tg_A E Ebar)) (j : Fin 2), |tg_pay E Ebar a j| ≤ M := by
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uL_cont
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uS_cont
  refine ⟨K1 + K2 + |Ebar|, fun a j => ?_⟩
  have ht : ((a 0 : ℝ)) ∈ Icc 0 E.τ := (a 0).2
  have he : ((a 1 : ℝ)) ∈ Icc 0 Ebar := (a 1).2
  have h1 := hK1 _ ht
  have h2 := hK2 _ ht
  rw [Real.norm_eq_abs] at h1 h2
  have he' : |((a 1 : ℝ))| ≤ |Ebar| := by
    rw [abs_of_nonneg he.1]
    exact he.2.trans (le_abs_self _)
  have hK1n : 0 ≤ K1 := (abs_nonneg _).trans h1
  have hK2n : 0 ≤ K2 := (abs_nonneg _).trans h2
  fin_cases j
  · change |E.uL (a 0) + (a 1 : ℝ)| ≤ _
    calc |E.uL (a 0) + (a 1 : ℝ)| ≤ |E.uL (a 0)| + |((a 1 : ℝ))| := abs_add_le _ _
      _ ≤ _ := by linarith
  · change |E.uS (a 0) - (a 1 : ℝ)| ≤ _
    calc |E.uS (a 0) - (a 1 : ℝ)| ≤ |E.uS (a 0)| + |((a 1 : ℝ))| := abs_sub _ _
      _ ≤ _ := by linarith

open Classical in
/-- The grim-trigger transition: stay cooperative (`true`) while the cooperative profile `c` is
played, revert forever to the Nash state (`false`) after any deviation. -/
noncomputable def tg_trans {A : Fin 2 → Type} (c : rg_Prof A) (s : Bool) (a : rg_Prof A) : Bool :=
  if s = true ∧ a = c then true else false

/-- The output of the grim-trigger automaton: `c` in state `true`, `n` in state `false`. -/
def tg_out {A : Fin 2 → Type} (c n : rg_Prof A) (s : Bool) : rg_Prof A := bif s then c else n

/-- The Nash profile `(t^N, 0)`. -/
def tg_nashProf (E : TGEnv) {Ebar : ℝ} (hE : 0 ≤ Ebar) : rg_Prof (tg_A E Ebar) :=
  tg_prof E Ebar E.tN 0 ⟨E.tN_pos.le, E.tN_le⟩ ⟨le_rfl, hE⟩

/-- The cooperative profile `(0, e)`. -/
def tg_coopProf (E : TGEnv) {Ebar e : ℝ} (he : e ∈ Icc 0 Ebar) : rg_Prof (tg_A E Ebar) :=
  tg_prof E Ebar 0 e ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ he

/-- The grim-trigger strategy profile of Proposition 2: play `(0, e)` until someone deviates,
then `(t^N, 0)` forever. -/
noncomputable def tg_grim (E : TGEnv) {Ebar e : ℝ} (he : e ∈ Icc 0 Ebar) :
    rg_Strat (tg_A E Ebar) :=
  rg_autStrat true (tg_out (tg_coopProf E he) (tg_nashProf E (he.1.trans he.2)))
    (tg_trans (tg_coopProf E he))

/-- The value of a state of an automaton whose transitions on the prescribed profile stay put. -/
theorem tg_aut_const {β M : ℝ} {A : Fin 2 → Type} {u : rg_Prof A → Fin 2 → ℝ}
    (hM : ∀ a j, |u a j| ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (f : Bool → rg_Prof A)
    (τ : Bool → rg_Prof A → Bool) (s : Bool) (hs : τ s (f s) = s) (j : Fin 2) :
    rg_U β u (rg_autStrat s f τ) j = u (f s) j := by
  have h := rg_autVal_rec hM hβ0 hβ1 f τ s j
  rw [hs] at h
  have h1 : 0 < 1 - β := by linarith
  have : (1 - β) * (rg_U β u (rg_autStrat s f τ) j - u (f s) j) = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · linarith

/-- Updating player `0` (`L`) of a profile `(t, e)` to `x` gives `(x, e)`. -/
theorem tg_upd0 (E : TGEnv) {Ebar : ℝ} (a : rg_Prof (tg_A E Ebar)) (x : tg_A E Ebar 0) :
    ((rg_upd a 0 x 0 : ℝ)) = x ∧ ((rg_upd a 0 x 1 : ℝ)) = a 1 := by
  refine ⟨by rw [rg_upd_self], ?_⟩
  rw [rg_upd_ne a x (by decide)]

/-- Updating player `1` (`S`) of a profile `(t, e)` to `y` gives `(t, y)`. -/
theorem tg_upd1 (E : TGEnv) {Ebar : ℝ} (a : rg_Prof (tg_A E Ebar)) (y : tg_A E Ebar 1) :
    ((rg_upd a 1 y 0 : ℝ)) = a 0 ∧ ((rg_upd a 1 y 1 : ℝ)) = y := by
  refine ⟨?_, by rw [rg_upd_self]⟩
  rw [rg_upd_ne a y (by decide)]

/-- The two states of the grim-trigger automaton have values `u(0, e)` and `u(t^N, 0)`. -/
theorem tg_grim_values (E : TGEnv) {β Ebar e : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (he : e ∈ Icc 0 Ebar) (j : Fin 2) :
    rg_U β (tg_pay E Ebar) (tg_grim E he) j = tg_pay E Ebar (tg_coopProf E he) j ∧
      rg_U β (tg_pay E Ebar) (rg_autStrat false (tg_out (tg_coopProf E he)
        (tg_nashProf E (he.1.trans he.2))) (tg_trans (tg_coopProf E he))) j =
        tg_pay E Ebar (tg_nashProf E (he.1.trans he.2)) j := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  constructor
  · exact tg_aut_const hM hβ0 hβ1 _ _ true (by simp [tg_trans, tg_out]) j
  · exact tg_aut_const hM hβ0 hβ1 _ _ false (by simp [tg_trans]) j

/-- LS, p. 1101: forever repeating the static Nash equilibrium `(t^N, 0)` is a subgame perfect
equilibrium. -/
theorem tg_nash_isSPE (E : TGEnv) {β Ebar : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hE : 0 ≤ Ebar) :
    rg_IsSPE β (tg_pay E Ebar) (rg_autStrat false (tg_out (tg_nashProf E hE) (tg_nashProf E hE))
      (tg_trans (tg_nashProf E hE))) := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  have hfalse : ∀ a, tg_trans (tg_nashProf E hE) false a = false := by
    intro a
    simp [tg_trans]
  refine rg_aut_isSPE hM hβ0 hβ1 false _ _ {false} rfl (fun s hs a => by
    rw [mem_singleton_iff.1 hs, hfalse]
    rfl) ?_
  intro s hs i x _
  rw [mem_singleton_iff.1 hs, hfalse,
    tg_aut_const hM hβ0 hβ1 _ _ false (hfalse _) i]
  have hb : (1 - β) * tg_pay E Ebar (rg_upd (tg_nashProf E hE) i x) i ≤
      (1 - β) * tg_pay E Ebar (tg_nashProf E hE) i := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    fin_cases i
    · have hx := tg_upd0 E (tg_nashProf E hE) x
      change tg_rL E (rg_upd (tg_nashProf E hE) 0 x 0) (rg_upd (tg_nashProf E hE) 0 x 1) ≤
        tg_rL E (tg_nashProf E hE 0) (tg_nashProf E hE 1)
      rw [hx.1, hx.2]
      unfold tg_rL
      have := E.uL_le x x.2
      exact add_le_add_left this _
    · have hy := tg_upd1 E (tg_nashProf E hE) x
      change tg_rS E (rg_upd (tg_nashProf E hE) 1 x 0) (rg_upd (tg_nashProf E hE) 1 x 1) ≤
        tg_rS E (tg_nashProf E hE 0) (tg_nashProf E hE 1)
      rw [hy.1, hy.2]
      unfold tg_rS
      have : (0 : ℝ) ≤ x := x.2.1
      change E.uS E.tN - (x : ℝ) ≤ E.uS E.tN - 0
      linarith
  change (1 - β) * tg_pay E Ebar (rg_upd (tg_nashProf E hE) i x) i +
      β * tg_pay E Ebar (tg_out (tg_nashProf E hE) (tg_nashProf E hE) false) i ≤
    tg_pay E Ebar (tg_out (tg_nashProf E hE) (tg_nashProf E hE) false) i
  change _ + β * tg_pay E Ebar (tg_nashProf E hE) i ≤ tg_pay E Ebar (tg_nashProf E hE) i
  linarith

/-- **Proposition 2** (LS, p. 1104), the trigger part. For `0 < β < 1` and a transfer
`e ∈ [0, Ē]`, the grim-trigger profile (play `(0, e)`, revert forever to `(t^N, 0)` after any
deviation) is a subgame perfect equilibrium iff both participation constraints (26.3.15) and
(26.3.16) hold, i.e. iff `e_min ≤ e ≤ e_max`. -/
theorem proposition_26_2_trigger (E : TGEnv) {β Ebar e : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (he : e ∈ Icc 0 Ebar) :
    rg_IsSPE β (tg_pay E Ebar) (tg_grim E he) ↔ tg_emin E β ≤ e ∧ e ≤ tg_emax E β := by
  obtain ⟨M, hM⟩ := tg_pay_bound E (Ebar := Ebar)
  have hE : 0 ≤ Ebar := he.1.trans he.2
  set c := tg_coopProf E he with hc
  set n := tg_nashProf E hE with hn
  have h1 : 0 < 1 - β := by linarith
  have hfalse : ∀ a, tg_trans c false a = false := by
    intro a
    simp [tg_trans]
  have hVn : ∀ j, rg_U β (tg_pay E Ebar) (rg_autStrat false (tg_out c n) (tg_trans c)) j =
      tg_pay E Ebar n j := fun j =>
    tg_aut_const hM hβ0.le hβ1 _ _ false (hfalse _) j
  have hVc : ∀ j, rg_U β (tg_pay E Ebar) (rg_autStrat true (tg_out c n) (tg_trans c)) j =
      tg_pay E Ebar c j := fun j =>
    tg_aut_const hM hβ0.le hβ1 _ _ true (by simp [tg_trans, tg_out]) j
  have hc0 : ((c 0 : ℝ)) = 0 := rfl
  have hc1 : ((c 1 : ℝ)) = e := rfl
  have hn0 : ((n 0 : ℝ)) = E.tN := rfl
  have hn1 : ((n 1 : ℝ)) = 0 := rfl
  have hpc0 : tg_pay E Ebar c 0 = E.uL 0 + e := rfl
  have hpc1 : tg_pay E Ebar c 1 = E.uS 0 - e := rfl
  have hpn0 : tg_pay E Ebar n 0 = E.uL E.tN + 0 := rfl
  have hpn1 : tg_pay E Ebar n 1 = E.uS E.tN - 0 := rfl
  have hDL := tg_DL_pos E
  rw [show tg_emin E β ≤ e ↔ tg_DL E ≤ β * e by
    unfold tg_emin
    rw [div_le_iff₀ hβ0, mul_comm]]
  unfold tg_emax tg_DS
  unfold tg_DL at hDL ⊢
  constructor
  · intro hspe
    constructor
    · -- `L` deviates to `t^N` in the first period
      have h := rg_aut_ic_of_isSPE hM hβ0.le hβ1 true (tg_out c n) (tg_trans c) hspe [] 0
        ⟨E.tN, E.tN_pos.le, E.tN_le⟩
      have hne : rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 0
          (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0) ≠ c := by
        intro hh
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => ((a 0 : ℝ))) hh
        simp only [rg_autState, tg_out, Bool.cond_true, rg_upd_self] at this
        rw [hc0] at this
        exact E.tN_pos.ne' this
      have htr : tg_trans c (rg_autState true (tg_trans c) [])
          (rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 0
            (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0)) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn] at h
      simp only [rg_autState, tg_out, Bool.cond_true] at h
      rw [hVc, hpc0, hpn0] at h
      have hx := tg_upd0 E c (⟨E.tN, E.tN_pos.le, E.tN_le⟩ : tg_A E Ebar 0)
      change (1 - β) * tg_rL E (rg_upd c 0 _ 0) (rg_upd c 0 _ 1) + _ ≤ _ at h
      rw [hx.1, hx.2, hc1] at h
      unfold tg_rL at h
      change (1 - β) * (E.uL E.tN + e) + β * (E.uL E.tN + 0) ≤ E.uL 0 + e at h
      nlinarith
    · -- `S` deviates to `0` in the first period
      by_cases he0 : e = 0
      · rw [he0]
        have := (tg_DL_lt_DS E)
        unfold tg_DL tg_DS at this
        nlinarith
      have h := rg_aut_ic_of_isSPE hM hβ0.le hβ1 true (tg_out c n) (tg_trans c) hspe [] 1
        ⟨0, le_rfl, hE⟩
      have hne : rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 1
          (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1) ≠ c := by
        intro hh
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => ((a 1 : ℝ))) hh
        simp only [rg_autState, tg_out, Bool.cond_true, rg_upd_self] at this
        rw [hc1] at this
        exact he0 this.symm
      have htr : tg_trans c (rg_autState true (tg_trans c) [])
          (rg_upd (tg_out c n (rg_autState true (tg_trans c) [])) 1
            (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1)) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn] at h
      simp only [rg_autState, tg_out, Bool.cond_true] at h
      rw [hVc, hpc1, hpn1] at h
      have hy := tg_upd1 E c (⟨0, le_rfl, hE⟩ : tg_A E Ebar 1)
      change (1 - β) * tg_rS E (rg_upd c 1 _ 0) (rg_upd c 1 _ 1) + _ ≤ _ at h
      rw [hy.1, hy.2, hc0] at h
      unfold tg_rS at h
      change (1 - β) * (E.uS 0 - 0) + β * (E.uS E.tN - 0) ≤ E.uS 0 - e at h
      nlinarith
  · rintro ⟨hL, hS⟩
    refine rg_aut_isSPE hM hβ0.le hβ1 true _ _ univ (mem_univ _) (fun _ _ _ => mem_univ _) ?_
    intro s _ i x hx
    cases s with
    | false =>
      rw [hfalse, hVn i]
      change (1 - β) * tg_pay E Ebar (rg_upd n i x) i + β * tg_pay E Ebar n i ≤
        tg_pay E Ebar n i
      have hb : tg_pay E Ebar (rg_upd n i x) i ≤ tg_pay E Ebar n i := by
        fin_cases i
        · have hx' := tg_upd0 E n x
          change tg_rL E (rg_upd n 0 x 0) (rg_upd n 0 x 1) ≤ tg_rL E (n 0) (n 1)
          rw [hx'.1, hx'.2]
          unfold tg_rL
          exact add_le_add_left (E.uL_le x x.2) _
        · have hy' := tg_upd1 E n x
          change tg_rS E (rg_upd n 1 x 0) (rg_upd n 1 x 1) ≤ tg_rS E (n 0) (n 1)
          rw [hy'.1, hy'.2]
          unfold tg_rS
          have : (0 : ℝ) ≤ x := x.2.1
          rw [hn1]
          linarith
      nlinarith
    | true =>
      have hne : rg_upd (tg_out c n true) i x ≠ c := by
        intro hh
        apply hx
        have := congrArg (fun a : rg_Prof (tg_A E Ebar) => a i) hh
        simp only [tg_out, Bool.cond_true, rg_upd_self] at this
        rw [this]
        rfl
      have htr : tg_trans c true (rg_upd (tg_out c n true) i x) = false := by
        simp only [tg_trans, hne, and_false, ite_false]
      rw [htr, hVn i, hVc i]
      change (1 - β) * tg_pay E Ebar (rg_upd c i x) i + β * tg_pay E Ebar n i ≤
        tg_pay E Ebar c i
      fin_cases i
      · have hx' := tg_upd0 E c x
        change (1 - β) * tg_rL E (rg_upd c 0 x 0) (rg_upd c 0 x 1) + β * (E.uL E.tN + 0) ≤
          E.uL 0 + e
        rw [hx'.1, hx'.2, hc1]
        unfold tg_rL
        have := E.uL_le x x.2
        nlinarith
      · have hy' := tg_upd1 E c x
        change (1 - β) * tg_rS E (rg_upd c 1 x 0) (rg_upd c 1 x 1) + β * (E.uS E.tN - 0) ≤
          E.uS 0 - e
        rw [hy'.1, hy'.2, hc0]
        unfold tg_rS
        have : (0 : ℝ) ≤ x := x.2.1
        nlinarith

/-- **Proposition 2** (LS, p. 1104). If `β_c < β < 1`, the interval `[v*_L, v**_L]` is nonempty,
and every `v_L` in it is attained on the unconstrained frontier (26.3.24) by the time-invariant
policy `(0, e_S)` with `e_S = (1 − β)v_L − u_L(0) > 0`, supported (for any transfer bound
`Ē ≥ e_max`) by the grim-trigger subgame perfect equilibrium. -/
theorem proposition_26_2 (E : TGEnv) {β Ebar vL : ℝ} (hβc : tg_betac E < β) (hβ1 : β < 1)
    (hEbar : tg_emax E β ≤ Ebar) (hv : vL ∈ Icc (tg_vstar E β) (tg_vss E β)) :
    tg_vstar E β < tg_vss E β ∧ 0 < (1 - β) * vL - E.uL 0 ∧
      ∃ he : (1 - β) * vL - E.uL 0 ∈ Icc 0 Ebar,
        rg_IsSPE β (tg_pay E Ebar) (tg_grim E he) ∧
        (E.uL 0 + ((1 - β) * vL - E.uL 0)) / (1 - β) = vL ∧
        (E.uS 0 - ((1 - β) * vL - E.uL 0)) / (1 - β) = tg_W E β - vL := by
  have hβ0 : 0 < β := (tg_betac_mem E).1.trans hβc
  have h1 : 0 < 1 - β := by linarith
  set e := (1 - β) * vL - E.uL 0 with he_def
  have hvL : (E.uL 0 + e) / (1 - β) = vL := by
    rw [he_def]
    field_simp
    ring
  have hmono : ∀ x y : ℝ, (E.uL 0 + x) / (1 - β) ≤ (E.uL 0 + y) / (1 - β) ↔ x ≤ y := by
    intro x y
    rw [div_le_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hlo : tg_emin E β ≤ e := by
    rw [← hmono, eq_26_3_21 E hβ0 hβ1, hvL]
    exact hv.1
  have hhi : e ≤ tg_emax E β := by
    rw [← hmono, eq_26_3_22, hvL]
    exact hv.2
  have hepos : 0 < e := lt_of_lt_of_le (div_pos (tg_DL_pos E) hβ0) hlo
  have hmem : e ∈ Icc 0 Ebar := ⟨hepos.le, hhi.trans hEbar⟩
  refine ⟨(eq_26_3_23 E hβ0 hβ1).1.2 hβc, hepos, hmem,
    (proposition_26_2_trigger E hβ0 hβ1 hmem).2 ⟨hlo, hhi⟩, hvL, ?_⟩
  rw [eq_26_3_24, hvL]

end LS.InternationalTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gradualism: the constrained Pareto frontier `P(v_L)`

Ljungqvist and Sargent (LS), §26.3.8–§26.3.9, pp. 1104–1110.

A *policy* is a pair of sequences `(t_n, e_n)` of tariffs in `[0, τ]` and bounded nonnegative
transfers. Its continuation values are `v_{L,n} = Σ_j βʲ r_L(t_{n+j}, e_{n+j})` and
`v_{S,n} = Σ_j βʲ r_S(t_{n+j}, e_{n+j})` (26.3.14). It is *sustainable* if at every date both
participation constraints (26.3.27b) and (26.3.27c) hold against reversion to the static Nash
equilibrium (`gr_Sust`). `P(v)` is the largest value of `S` over sustainable policies that give
`L` the value `v` (`gr_P`).

Proved, for `0 < β < 1` and `v*_L ≤ v**_L` (the book's standing assumption `β > β_c`):

* the domain of `P` is `[v^N_L, v_max]` with `v_max = v**_L + (u_L(t^N) − u_L(0))`
  (`gr_vL_ge_vN`, `gr_vL_le_vmax`);
* the closed form `P(v) = βW − v + g(c(v))`, where `c(v) = v − β(W − v^N_S)` and `g(c)` is the
  largest world welfare `u_W(t)` over tariffs with `u_L(t) ≥ c`; the maximum is attained
  (`gr_P_isGreatest`, `gr_P_eq`);
* region I and III: `P(v) = W − v` on `[v^N_L, v**_L]`, attained by free trade (`gr_P_frontier`);
  region II: for `v ∈ (v**_L, v_max]`, `P(v) = u_S(t*) + βv^N_S` with `t* ∈ (0, t^N]` solving
  `u_L(t*) = u_L(0) + v − v**_L`, strictly inside the frontier (`gr_P_regionII`);
* (26.3.31) `P(v**_L) > v^N_S` (`eq_26_3_31`);
* `P` is concave and strictly decreasing on its domain (`gr_P_concave`, `gr_P_strictAnti`);
* the functional equation (26.3.26)–(26.3.27) (`eq_26_3_26`).

Departures. (1) The book's region II is `v_L > v**_L`; the frontier ends at
`v_max = v**_L + u_L(t^N) − u_L(0)` and no sustainable policy gives more (`gr_vL_le_vmax`), and at
`v_max` the tariff is `t^N` (the book's `0 < t_L < t^N` holds for `v_L < v_max`). (2) The book
asserts concavity of `P` because "the constraint set is convex and the objective is concave"; the
objective `u_S(t) − e + βP(y)` is not concave in `t` for the Bond–Park `u_S` (`u_S'' > 0` for
`t > 1/2`, `gr_uS_not_concave`). Concavity holds because `u_L` and `u_W` are concave
(`gr_g_concave`).
-/

namespace LS.InternationalTrade

open Set

/-- A policy is admissible: tariffs in `[0, τ]` and bounded nonnegative transfers. -/
def gr_Adm (E : TGEnv) (t e : ℕ → ℝ) : Prop :=
  (∀ n, t n ∈ Icc 0 E.τ) ∧ (∀ n, 0 ≤ e n) ∧ ∃ K, ∀ n, e n ≤ K

/-- `L`'s continuation value at date `n`, (26.3.14): `Σ_j βʲ (u_L(t_{n+j}) + e_{n+j})`. -/
noncomputable def gr_vL (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, β ^ j * tg_rL E (t (n + j)) (e (n + j))

/-- `S`'s continuation value at date `n`, (26.3.14): `Σ_j βʲ (u_S(t_{n+j}) − e_{n+j})`. -/
noncomputable def gr_vS (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, β ^ j * tg_rS E (t (n + j)) (e (n + j))

/-- A policy is sustainable: at every date the participation constraints of `L` (26.3.27b) and
of `S` (26.3.27c) hold against a one-period deviation followed by Nash reversion. -/
def gr_Sust (E : TGEnv) (β : ℝ) (t e : ℕ → ℝ) : Prop :=
  gr_Adm E t e ∧ ∀ n, E.uL E.tN + e n + β * tg_vNL E β ≤ gr_vL E β t e n ∧
    E.uS (t n) + β * tg_vNS E β ≤ gr_vS E β t e n

/-- The constrained Pareto frontier (26.3.26): the largest value of `S` over sustainable policies
giving `L` the value `v`. -/
noncomputable def gr_P (E : TGEnv) (β v : ℝ) : ℝ :=
  sSup {x | ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = x}

/-- Discounted sums of bounded sequences are summable. -/
theorem gr_summable {β M : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ M) :
    Summable (fun j => β ^ j * f j) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 j)]
  exact mul_le_mul_of_nonneg_left (hf j) (pow_nonneg hβ0 j)

/-- The recursion `Σ βʲ f_j = f_0 + β Σ βʲ f_{j+1}`. -/
theorem gr_tsum_succ {β : ℝ} {f : ℕ → ℝ} (hs : Summable (fun j => β ^ j * f j)) :
    ∑' j, β ^ j * f j = f 0 + β * ∑' j, β ^ j * f (j + 1) := by
  rw [hs.tsum_eq_zero_add]
  have : ∀ j : ℕ, β ^ (j + 1) * f (j + 1) = β * (β ^ j * f (j + 1)) := by
    intro j
    ring
  simp only [this, tsum_mul_left, pow_zero, one_mul]

/-- `Σ βʲ c = c/(1 − β)`. -/
theorem gr_tsum_const {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (c : ℝ) :
    ∑' j : ℕ, β ^ j * c = c / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]
  ring

/-- Payoffs of an admissible policy are bounded. -/
theorem gr_bound (E : TGEnv) {t e : ℕ → ℝ} (h : gr_Adm E t e) :
    ∃ M, ∀ n, |tg_rL E (t n) (e n)| ≤ M ∧ |tg_rS E (t n) (e n)| ≤ M ∧
      |E.uS (t n) + E.uL (t n)| ≤ M := by
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uL_cont
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn E.uS_cont
  obtain ⟨K, hK⟩ := h.2.2
  refine ⟨K1 + K2 + |K|, fun n => ?_⟩
  have h1 := hK1 _ (h.1 n)
  have h2 := hK2 _ (h.1 n)
  rw [Real.norm_eq_abs] at h1 h2
  have he : |e n| ≤ |K| := by
    rw [abs_of_nonneg (h.2.1 n)]
    exact (hK n).trans (le_abs_self _)
  have hK1n : 0 ≤ K1 := (abs_nonneg _).trans h1
  have hK2n : 0 ≤ K2 := (abs_nonneg _).trans h2
  have hKn : 0 ≤ |K| := abs_nonneg _
  unfold tg_rL tg_rS
  refine ⟨(abs_add_le _ _).trans (by linarith), (abs_sub _ _).trans (by linarith),
    (abs_add_le _ _).trans (by linarith)⟩

/-- The continuation-value recursion `v_{L,n} = r_L(t_n, e_n) + βv_{L,n+1}`. -/
theorem gr_vL_rec (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) :
    gr_vL E β t e n = tg_rL E (t n) (e n) + β * gr_vL E β t e (n + 1) := by
  obtain ⟨M, hM⟩ := gr_bound E h
  unfold gr_vL
  rw [gr_tsum_succ (gr_summable hβ0 hβ1 (fun j => (hM (n + j)).1)), Nat.add_zero]
  refine congrArg (fun x => _ + β * x) (tsum_congr fun j => ?_)
  rw [show n + (j + 1) = n + 1 + j by omega]

/-- The continuation-value recursion `v_{S,n} = r_S(t_n, e_n) + βv_{S,n+1}`. -/
theorem gr_vS_rec (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) :
    gr_vS E β t e n = tg_rS E (t n) (e n) + β * gr_vS E β t e (n + 1) := by
  obtain ⟨M, hM⟩ := gr_bound E h
  unfold gr_vS
  rw [gr_tsum_succ (gr_summable hβ0 hβ1 (fun j => (hM (n + j)).2.1)), Nat.add_zero]
  refine congrArg (fun x => _ + β * x) (tsum_congr fun j => ?_)
  rw [show n + (j + 1) = n + 1 + j by omega]

/-- LS, p. 1111: no policy gives more than the unconstrained frontier,
`v_{L,n} + v_{S,n} = Σ βʲ u_W(t_{n+j}) ≤ W = u_W(0)/(1 − β)`. -/
theorem gr_sum_le_W (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Adm E t e) (n : ℕ) : gr_vL E β t e n + gr_vS E β t e n ≤ tg_W E β := by
  obtain ⟨M, hM⟩ := gr_bound E h
  have hsL := gr_summable hβ0 hβ1 (fun j => (hM (n + j)).1)
  have hsS := gr_summable hβ0 hβ1 (fun j => (hM (n + j)).2.1)
  unfold gr_vL gr_vS
  rw [← hsL.tsum_add hsS]
  have hW : tg_W E β = ∑' j : ℕ, β ^ j * (E.uS 0 + E.uL 0) := by
    rw [gr_tsum_const hβ0 hβ1]
    rfl
  rw [hW]
  refine (hsL.add hsS).tsum_le_tsum (fun j => ?_)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right _)
  have hle := E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ (h.1 (n + j)) (h.1 (n + j)).1
  unfold tg_rL tg_rS
  have : β ^ j * (E.uL (t (n + j)) + e (n + j)) + β ^ j * (E.uS (t (n + j)) - e (n + j)) =
      β ^ j * (E.uS (t (n + j)) + E.uL (t (n + j))) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg hβ0 j)

/-- `W = u_W(0) + βW`. -/
theorem gr_W_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_W E β = E.uS 0 + E.uL 0 + β * tg_W E β := by
  unfold tg_W
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `v^N_L = u_L(t^N) + βv^N_L`. -/
theorem gr_vNL_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_vNL E β = E.uL E.tN + β * tg_vNL E β := by
  unfold tg_vNL
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `v^N_S = u_S(t^N) + βv^N_S`. -/
theorem gr_vNS_rec (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    tg_vNS E β = E.uS E.tN + β * tg_vNS E β := by
  unfold tg_vNS
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `β(W − v^N_S) = v**_L − u_L(0)`. -/
theorem gr_key (E : TGEnv) {β : ℝ} (hβ1 : β < 1) :
    β * (tg_W E β - tg_vNS E β) = tg_vss E β - E.uL 0 := by
  unfold tg_W tg_vNS tg_vss tg_DS
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  field_simp
  ring

/-- `βv*_L = v^N_L − u_L(0)`. -/
theorem gr_vstar_mul (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) :
    β * tg_vstar E β = tg_vNL E β - E.uL 0 := by
  unfold tg_vstar
  field_simp

/-- The upper end of the domain of `P`, `v_max = v**_L + u_L(t^N) − u_L(0)`. -/
noncomputable def gr_vmax (E : TGEnv) (β : ℝ) : ℝ := tg_vss E β + tg_DL E

/-- The bound on `u_L(t_0)` implied by `S`'s participation constraint: `c(v) = v − β(W − v^N_S)`. -/
noncomputable def gr_c (E : TGEnv) (β v : ℝ) : ℝ := v - β * (tg_W E β - tg_vNS E β)

/-- `g(c)`: the largest world welfare `u_W(t)` over tariffs `t ∈ [0, τ]` with `u_L(t) ≥ c`. -/
noncomputable def gr_g (E : TGEnv) (c : ℝ) : ℝ :=
  sSup ((fun t => E.uS t + E.uL t) '' {t | t ∈ Icc 0 E.τ ∧ c ≤ E.uL t})

/-- The set defining `g(c)` is bounded above by `u_W(0)`. -/
theorem gr_g_bdd (E : TGEnv) (c : ℝ) :
    BddAbove ((fun t => E.uS t + E.uL t) '' {t | t ∈ Icc 0 E.τ ∧ c ≤ E.uL t}) := by
  refine ⟨E.uS 0 + E.uL 0, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ ht.1 ht.1.1

/-- `u_W(t) ≤ g(c)` for every tariff with `u_L(t) ≥ c`. -/
theorem gr_le_g (E : TGEnv) {c t : ℝ} (ht : t ∈ Icc 0 E.τ) (hc : c ≤ E.uL t) :
    E.uS t + E.uL t ≤ gr_g E c :=
  le_csSup (gr_g_bdd E c) ⟨t, ⟨ht, hc⟩, rfl⟩

/-- For `c ≤ u_L(0)`, `g(c) = u_W(0)` (free trade is allowed). -/
theorem gr_g_of_le (E : TGEnv) {c : ℝ} (hc : c ≤ E.uL 0) : gr_g E c = E.uS 0 + E.uL 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 E.τ := ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, ⟨h0, hc⟩, rfl⟩⟩ ?_) (gr_le_g E h0 hc)
  rintro _ ⟨t, ht, rfl⟩
  exact E.uW_antitoneOn h0 ht.1 ht.1.1

/-- For `u_L(0) ≤ c ≤ u_L(t^N)` there is `t* ∈ [0, t^N]` with `u_L(t*) = c`. -/
theorem gr_tstar_exists (E : TGEnv) {c : ℝ} (hc : c ∈ Icc (E.uL 0) (E.uL E.tN)) :
    ∃ t ∈ Icc 0 E.tN, E.uL t = c :=
  intermediate_value_Icc E.tN_pos.le (E.uL_cont.mono (Icc_subset_Icc le_rfl E.tN_le)) hc

/-- If `t* ∈ [0, t^N]` and `u_L(t*) = c` then `g(c) = u_W(t*)`. -/
theorem gr_g_of_tstar (E : TGEnv) {c ts : ℝ} (hts : ts ∈ Icc 0 E.tN) (hc : E.uL ts = c) :
    gr_g E c = E.uS ts + E.uL ts := by
  have hts' : ts ∈ Icc 0 E.τ := ⟨hts.1, hts.2.trans E.tN_le⟩
  refine le_antisymm (csSup_le ⟨_, ⟨ts, ⟨hts', hc.ge⟩, rfl⟩⟩ ?_) (gr_le_g E hts' hc.ge)
  rintro _ ⟨t, ht, rfl⟩
  have hle : ts ≤ t := by
    by_cases htn : t ≤ E.tN
    · exact (E.uL_strictMonoOn.le_iff_le hts ⟨ht.1.1, htn⟩).1 (hc ▸ ht.2)
    · exact hts.2.trans (le_of_not_ge htn)
  exact E.uW_antitoneOn hts' ht.1 hle

/-- `g(c)` is attained for every `c ≤ u_L(t^N)`. -/
theorem gr_g_attained (E : TGEnv) {c : ℝ} (hc : c ≤ E.uL E.tN) :
    ∃ t ∈ Icc 0 E.τ, c ≤ E.uL t ∧ gr_g E c = E.uS t + E.uL t := by
  have h0 : (0 : ℝ) ∈ Icc 0 E.τ := ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩
  by_cases h : c ≤ E.uL 0
  · exact ⟨0, h0, h, gr_g_of_le E h⟩
  · obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E ⟨(not_le.1 h).le, hc⟩
    exact ⟨ts, ⟨hts.1, hts.2.trans E.tN_le⟩, htc.ge, gr_g_of_tstar E hts htc⟩

/-- `g` is antitone: a tighter lower bound on `u_L` leaves fewer tariffs. -/
theorem gr_g_anti (E : TGEnv) {c c' : ℝ} (hcc : c ≤ c') (hc' : c' ≤ E.uL E.tN) :
    gr_g E c' ≤ gr_g E c := by
  obtain ⟨t, ht, htc, hg⟩ := gr_g_attained E hc'
  rw [hg]
  exact gr_le_g E ht (hcc.trans htc)

/-- `g` is concave on `c ≤ u_L(t^N)`, because `u_L` and `u_W` are concave: mixing two
tariffs keeps `u_L` above the mixed bound and `u_W` above the mixed welfare. -/
theorem gr_g_concave (E : TGEnv) : ConcaveOn ℝ (Iic (E.uL E.tN)) (gr_g E) := by
  refine ⟨convex_Iic _, fun c1 hc1 c2 hc2 a b ha hb hab => ?_⟩
  obtain ⟨t1, ht1, htc1, hg1⟩ := gr_g_attained E hc1
  obtain ⟨t2, ht2, htc2, hg2⟩ := gr_g_attained E hc2
  have hmix : a • t1 + b • t2 ∈ Icc 0 E.τ := (convex_Icc 0 E.τ) ht1 ht2 ha hb hab
  have hL := E.uL_concave.2 ht1 ht2 ha hb hab
  have hW := E.uW_concave.2 ht1 ht2 ha hb hab
  simp only [smul_eq_mul] at hL hW hmix ⊢
  rw [hg1, hg2]
  have hc : a * c1 + b * c2 ≤ E.uL (a * t1 + b * t2) := by
    have := add_le_add (mul_le_mul_of_nonneg_left htc1 ha) (mul_le_mul_of_nonneg_left htc2 hb)
    linarith
  exact hW.trans (gr_le_g E hmix hc)

/-- The upper bound from any sustainable policy: with `v = v_{L,0}`,
`v_{S,0} ≤ βW − v + u_W(t_0)` and `u_L(t_0) ≥ c(v)`. -/
theorem gr_upper (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) :
    gr_vS E β t e 0 ≤ β * tg_W E β - gr_vL E β t e 0 + (E.uS (t 0) + E.uL (t 0)) ∧
      gr_c E β (gr_vL E β t e 0) ≤ E.uL (t 0) := by
  have hL := gr_vL_rec E hβ0 hβ1 h.1 0
  have hS := gr_vS_rec E hβ0 hβ1 h.1 0
  have hW := gr_sum_le_W E hβ0 hβ1 h.1 1
  have hPC := (h.2 0).2
  unfold tg_rL at hL
  unfold tg_rS at hS
  unfold gr_c
  constructor
  · nlinarith
  · nlinarith

/-- LS, (26.3.29), p. 1105: every sustainable policy gives `L` at least its Nash value,
`v_{L,0} ≥ v^N_L`. -/
theorem gr_vL_ge_vN (E : TGEnv) {β : ℝ} (hβ1 : β < 1) {t e : ℕ → ℝ} (h : gr_Sust E β t e) :
    tg_vNL E β ≤ gr_vL E β t e 0 := by
  have := (h.2 0).1
  have h0 := h.1.2.1 0
  rw [gr_vNL_rec E hβ1]
  linarith

/-- No sustainable policy gives `L` more than `v_max = v**_L + u_L(t^N) − u_L(0)`. -/
theorem gr_vL_le_vmax (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) : gr_vL E β t e 0 ≤ gr_vmax E β := by
  have h1 := (gr_upper E hβ0 hβ1 h).2
  have h2 := E.uL_le (t 0) (h.1.1 0)
  unfold gr_c at h1
  rw [gr_key E hβ1] at h1
  unfold gr_vmax tg_DL
  linarith

/-- The policy that plays `x` at date `0` and then follows `f`. -/
def gr_cons (x : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun n => Nat.casesOn n x f

/-- Continuation values of `gr_cons` from date `n + 1` are those of the tail from date `n`. -/
theorem gr_vL_cons (E : TGEnv) (β : ℝ) (x y : ℝ) (t e : ℕ → ℝ) (n : ℕ) :
    gr_vL E β (gr_cons x t) (gr_cons y e) (n + 1) = gr_vL E β t e n := by
  unfold gr_vL
  have : ∀ j, n + 1 + j = (n + j) + 1 := by
    intro j
    omega
  simp only [this]
  rfl

/-- Continuation values of `gr_cons` from date `n + 1` are those of the tail from date `n`. -/
theorem gr_vS_cons (E : TGEnv) (β : ℝ) (x y : ℝ) (t e : ℕ → ℝ) (n : ℕ) :
    gr_vS E β (gr_cons x t) (gr_cons y e) (n + 1) = gr_vS E β t e n := by
  unfold gr_vS
  have : ∀ j, n + 1 + j = (n + j) + 1 := by
    intro j
    omega
  simp only [this]
  rfl

/-- Prepending a first period `(t₀, e₀)` to a sustainable policy with values `(y, z)` gives a
sustainable policy with values `(u_L(t₀) + e₀ + βy, u_S(t₀) − e₀ + βz)`, provided the date-0
participation constraints `y ≥ β⁻¹(u_L(t^N) + βv^N_L − u_L(t₀))` and `e₀ ≤ β(z − v^N_S)` hold. -/
theorem gr_cons_sust (E : TGEnv) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {t e : ℕ → ℝ}
    (h : gr_Sust E β t e) {t0 e0 : ℝ} (ht0 : t0 ∈ Icc 0 E.τ) (he0 : 0 ≤ e0)
    (hL : E.uL E.tN + β * tg_vNL E β ≤ E.uL t0 + β * gr_vL E β t e 0)
    (hS : e0 ≤ β * (gr_vS E β t e 0 - tg_vNS E β)) :
    gr_Sust E β (gr_cons t0 t) (gr_cons e0 e) ∧
      gr_vL E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uL t0 + e0 + β * gr_vL E β t e 0 ∧
      gr_vS E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uS t0 - e0 + β * gr_vS E β t e 0 := by
  obtain ⟨K, hK⟩ := h.1.2.2
  have hadm : gr_Adm E (gr_cons t0 t) (gr_cons e0 e) := by
    refine ⟨fun n => ?_, fun n => ?_, ⟨max e0 K, fun n => ?_⟩⟩
    · cases n with
      | zero => exact ht0
      | succ n => exact h.1.1 n
    · cases n with
      | zero => exact he0
      | succ n => exact h.1.2.1 n
    · cases n with
      | zero => exact le_max_left _ _
      | succ n => exact (hK n).trans (le_max_right _ _)
  have hvL0 : gr_vL E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uL t0 + e0 + β * gr_vL E β t e 0 := by
    rw [gr_vL_rec E hβ0 hβ1 hadm 0, gr_vL_cons]
    rfl
  have hvS0 : gr_vS E β (gr_cons t0 t) (gr_cons e0 e) 0 = E.uS t0 - e0 + β * gr_vS E β t e 0 := by
    rw [gr_vS_rec E hβ0 hβ1 hadm 0, gr_vS_cons]
    rfl
  refine ⟨⟨hadm, fun n => ?_⟩, hvL0, hvS0⟩
  cases n with
  | zero =>
    rw [hvL0, hvS0]
    change E.uL E.tN + e0 + β * tg_vNL E β ≤ _ ∧ E.uS t0 + β * tg_vNS E β ≤ _
    constructor <;> linarith
  | succ n =>
    rw [gr_vL_cons, gr_vS_cons]
    exact h.2 n

/-- The constant free-trade policy `(0, c)`. Its values are `(u_L(0) + c)/(1 − β)` and
`(u_S(0) − c)/(1 − β)`, and it is sustainable when `e_min ≤ c ≤ e_max` (Proposition 2). -/
theorem gr_stat_sust (E : TGEnv) {β c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlo : tg_emin E β ≤ c) (hhi : c ≤ tg_emax E β) :
    gr_Sust E β (fun _ => 0) (fun _ => c) ∧
      (∀ n, gr_vL E β (fun _ => 0) (fun _ => c) n = (E.uL 0 + c) / (1 - β)) ∧
      ∀ n, gr_vS E β (fun _ => 0) (fun _ => c) n = (E.uS 0 - c) / (1 - β) := by
  have hc0 : 0 ≤ c := (div_pos (tg_DL_pos E) hβ0).le.trans hlo
  have hvL : ∀ n, gr_vL E β (fun _ => 0) (fun _ => c) n = (E.uL 0 + c) / (1 - β) := by
    intro n
    exact gr_tsum_const hβ0.le hβ1 _
  have hvS : ∀ n, gr_vS E β (fun _ => 0) (fun _ => c) n = (E.uS 0 - c) / (1 - β) := by
    intro n
    exact gr_tsum_const hβ0.le hβ1 _
  refine ⟨⟨⟨fun _ => ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩, fun _ => hc0, ⟨c, fun _ => le_rfl⟩⟩,
    fun n => ?_⟩, hvL, hvS⟩
  rw [hvL, hvS]
  have hL := (eq_26_3_17 E hβ0 hβ1).2 hlo
  have hS := (eq_26_3_19 E (e := c) hβ1).2 hhi
  exact ⟨hL, hS⟩

/-- `v^N_L ≤ v*_L ≤ v**_L` under the standing assumption. -/
theorem gr_chain (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) : tg_vNL E β ≤ tg_vstar E β ∧ tg_vstar E β ≤ tg_vss E β :=
  ⟨(eq_26_3_25 E hβ0 hβ1).2.2.le, hβc⟩

/-- `e_min ≤ e_max` under the standing assumption. -/
theorem gr_emin_le_emax (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) : tg_emin E β ≤ tg_emax E β := by
  rw [← eq_26_3_21 E hβ0 hβ1, ← eq_26_3_22] at hβc
  have h1 : 0 < 1 - β := by linarith
  rw [div_le_div_iff_of_pos_right h1] at hβc
  linarith

/-- LS, (26.3.39), p. 1113 (and §26.3.9, regions I and III): for `v ∈ [v^N_L, v**_L]` and any
continuation value `y ∈ [v*_L, v**_L]` with `e₀ = v − u_L(0) − βy ≥ 0`, free trade with
the transfer `e₀` today and the constant transfer `(1 − β)y − u_L(0)` from tomorrow on is
sustainable and puts `(v, W − v)` on the unconstrained frontier. -/
theorem gr_frontier_policy (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {v y : ℝ}
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) (hy : y ∈ Icc (tg_vstar E β) (tg_vss E β))
    (he0 : 0 ≤ v - E.uL 0 - β * y) :
    gr_Sust E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) ∧
      gr_vL E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) 0 = v ∧
      gr_vS E β (gr_cons 0 (fun _ => 0)) (gr_cons (v - E.uL 0 - β * y)
        (fun _ => (1 - β) * y - E.uL 0)) 0 = tg_W E β - v := by
  have h1 : 0 < 1 - β := by linarith
  have h1' : (1 - β) ≠ 0 := h1.ne'
  have hmono : ∀ x z : ℝ, (E.uL 0 + x) / (1 - β) ≤ (E.uL 0 + z) / (1 - β) ↔ x ≤ z := by
    intro x z
    rw [div_le_div_iff_of_pos_right h1]
    constructor <;> intro h <;> linarith
  have hyval : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
    field_simp
    ring
  have hlo : tg_emin E β ≤ (1 - β) * y - E.uL 0 := by
    rw [← hmono, eq_26_3_21 E hβ0 hβ1, hyval]
    exact hy.1
  have hhi : (1 - β) * y - E.uL 0 ≤ tg_emax E β := by
    rw [← hmono, eq_26_3_22, hyval]
    exact hy.2
  obtain ⟨hst, hvL, hvS⟩ := gr_stat_sust E hβ0 hβ1 hlo hhi
  have hvL0 : gr_vL E β (fun _ => 0) (fun _ => (1 - β) * y - E.uL 0) 0 = y := by
    rw [hvL, hyval]
  have hvS0 : gr_vS E β (fun _ => 0) (fun _ => (1 - β) * y - E.uL 0) 0 = tg_W E β - y := by
    rw [hvS, eq_26_3_24, hyval]
  have hstar := (eq_26_3_25 E hβ0 hβ1).2.1
  have hk := gr_key E hβ1
  have hWr := gr_W_rec E hβ1
  have hNL := gr_vNL_rec E hβ1
  obtain ⟨hs, hv0, hs0⟩ := gr_cons_sust E hβ0.le hβ1 hst (t0 := 0) ⟨le_rfl,
    E.tN_pos.le.trans E.tN_le⟩ he0 (by
      rw [hvL0]
      have : tg_vstar E β ≤ y := hy.1
      have hb : β * tg_vstar E β ≤ β * y := mul_le_mul_of_nonneg_left this hβ0.le
      rw [gr_vstar_mul E hβ0] at hb
      linarith) (by
      rw [hvS0]
      have : β * (tg_W E β - y - tg_vNS E β) = tg_vss E β - E.uL 0 - β * y := by
        rw [← hk]
        ring
      rw [this]
      linarith [hv.2])
  refine ⟨hs, ?_, ?_⟩
  · rw [hv0, hvL0]
    ring
  · rw [hs0, hvS0]
    linarith

/-- LS, §26.3.9, regions I and III: every `v ∈ [v^N_L, v**_L]` is attained on the unconstrained
frontier by a sustainable free-trade policy. -/
theorem gr_frontier_exists (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = tg_W E β - v := by
  have hy : max v (tg_vstar E β) ∈ Icc (tg_vstar E β) (tg_vss E β) :=
    ⟨le_max_right _ _, max_le hv.2 hβc⟩
  have he0 : 0 ≤ v - E.uL 0 - β * max v (tg_vstar E β) := by
    rcases le_total v (tg_vstar E β) with h | h
    · rw [max_eq_right h, gr_vstar_mul E hβ0]
      linarith [hv.1]
    · rw [max_eq_left h]
      have h2 : β * tg_vstar E β ≤ β * v := mul_le_mul_of_nonneg_left h hβ0.le
      rw [gr_vstar_mul E hβ0] at h2
      have := (eq_26_3_25 E hβ0 hβ1).2.2
      have h3 := gr_vNL_rec E hβ1
      have hD := tg_DL_pos E
      unfold tg_DL at hD
      nlinarith
  exact ⟨_, _, gr_frontier_policy E hβ0 hβ1 hv hy he0⟩

/-- LS, (26.3.35), p. 1107, attained: for `v ∈ (v**_L, v_max]`, the tariff `t*` with
`u_L(t*) = c(v)` today and free trade at `v**_L` from tomorrow on is sustainable, gives `L` the
value `v`, and gives `S` the value `u_S(t*) + βv^N_S`. -/
theorem gr_regionII_policy (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v ts : ℝ} (hts : ts ∈ Icc 0 E.tN)
    (hc : E.uL ts = gr_c E β v) (hv : tg_vss E β ≤ v) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧
      gr_vS E β t e 0 = E.uS ts + β * tg_vNS E β := by
  obtain ⟨q, f, hq, hqL, hqS⟩ := gr_frontier_exists E hβ0 hβ1 hβc
    ⟨(gr_chain E hβ0 hβ1 hβc).1.trans hβc, le_rfl⟩
  have hk := gr_key E hβ1
  have hNL := gr_vNL_rec E hβ1
  have hm := gr_vstar_mul E hβ0
  have hts' : ts ∈ Icc 0 E.τ := ⟨hts.1, hts.2.trans E.tN_le⟩
  have hL0 : E.uL 0 ≤ E.uL ts := E.uL_strictMonoOn.monotoneOn ⟨le_rfl, E.tN_pos.le⟩ hts hts.1
  unfold gr_c at hc
  have he0 : 0 ≤ tg_vss E β - E.uL 0 - β * tg_vss E β := by
    have := eq_26_3_22 E β
    have h1 : 0 < 1 - β := by linarith
    have h2 : tg_vss E β - E.uL 0 - β * tg_vss E β = tg_emax E β := by
      rw [← this]
      field_simp
      ring
    rw [h2]
    exact mul_nonneg hβ0.le ((tg_DL_pos E).trans (tg_DL_lt_DS E)).le
  obtain ⟨hs, hv0, hs0⟩ := gr_cons_sust E hβ0.le hβ1 hq hts' he0 (by
      rw [hqL]
      have : β * tg_vstar E β ≤ β * tg_vss E β := mul_le_mul_of_nonneg_left hβc hβ0.le
      linarith) (by
      rw [hqS]
      have : β * (tg_W E β - tg_vss E β - tg_vNS E β) =
          tg_vss E β - E.uL 0 - β * tg_vss E β := by
        rw [← hk]
        ring
      rw [this])
  refine ⟨_, _, hs, ?_, ?_⟩
  · rw [hv0, hqL]
    linarith
  · rw [hs0, hqS]
    have : β * (tg_W E β - tg_vss E β) =
        β * tg_vNS E β + (tg_vss E β - E.uL 0 - β * tg_vss E β) := by
      rw [← hk]
      ring
    linarith

/-- The value `S` gets is `βW − v + g(c(v))` at best, and this is attained, for every
`v ∈ [v^N_L, v_max]` (LS, §26.3.8–§26.3.9). -/
theorem gr_P_isGreatest (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    IsGreatest {x | ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = x}
      (β * tg_W E β - v + gr_g E (gr_c E β v)) := by
  constructor
  · by_cases h : v ≤ tg_vss E β
    · obtain ⟨t, e, hs, hL, hS⟩ := gr_frontier_exists E hβ0 hβ1 hβc ⟨hv.1, h⟩
      refine ⟨t, e, hs, hL, ?_⟩
      have hc : gr_c E β v ≤ E.uL 0 := by
        unfold gr_c
        rw [gr_key E hβ1]
        linarith
      rw [hS, gr_g_of_le E hc]
      linarith [gr_W_rec E hβ1]
    · have hc : gr_c E β v ∈ Icc (E.uL 0) (E.uL E.tN) := by
        unfold gr_c
        rw [gr_key E hβ1]
        have := hv.2
        unfold gr_vmax tg_DL at this
        constructor <;> linarith
      obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E hc
      obtain ⟨t, e, hs, hL, hS⟩ := gr_regionII_policy E hβ0 hβ1 hβc hts htc (not_le.1 h).le
      refine ⟨t, e, hs, hL, ?_⟩
      rw [hS, gr_g_of_tstar E hts htc, htc]
      unfold gr_c
      ring
  · rintro x ⟨t, e, hs, hL, rfl⟩
    have hu := gr_upper E hβ0.le hβ1 hs
    rw [hL] at hu
    exact hu.1.trans (by linarith [gr_le_g E (hs.1.1 0) hu.2])

/-- LS, (26.3.26), p. 1104: the closed form `P(v) = βW − v + g(c(v))` on `[v^N_L, v_max]`. -/
theorem gr_P_eq (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    gr_P E β v = β * tg_W E β - v + gr_g E (gr_c E β v) :=
  (gr_P_isGreatest E hβ0 hβ1 hβc hv).csSup_eq

/-- LS, §26.3.9, regions I and III (26.3.29)–(26.3.30), (26.3.36a): `P(v) = W − v` on
`[v^N_L, v**_L]`: the constrained frontier coincides with the unconstrained one. -/
theorem gr_P_frontier (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    gr_P E β v = tg_W E β - v := by
  have hv' : v ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    ⟨hv.1, hv.2.trans (by unfold gr_vmax; linarith [tg_DL_pos E])⟩
  have hc : gr_c E β v ≤ E.uL 0 := by
    unfold gr_c
    rw [gr_key E hβ1]
    linarith [hv.2]
  rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_le E hc]
  linarith [gr_W_rec E hβ1]

/-- LS, §26.3.9, region II (26.3.32)–(26.3.35): for `v ∈ (v**_L, v_max]` there is `t* ∈ (0, t^N]`
with `u_L(t*) = u_L(0) + v − v**_L`; `P(v) = u_S(t*) + βv^N_S < W − v`, so the pair is strictly
inside the unconstrained frontier; and `t* < t^N` when `v < v_max`. -/
theorem gr_P_regionII (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Ioc (tg_vss E β) (gr_vmax E β)) :
    ∃ ts ∈ Ioc 0 E.tN, E.uL ts = E.uL 0 + v - tg_vss E β ∧
      gr_P E β v = E.uS ts + β * tg_vNS E β ∧ gr_P E β v < tg_W E β - v ∧
      (v < gr_vmax E β → ts < E.tN) := by
  have hk := gr_key E hβ1
  have hc : gr_c E β v ∈ Icc (E.uL 0) (E.uL E.tN) := by
    unfold gr_c
    rw [hk]
    have := hv.2
    unfold gr_vmax tg_DL at this
    constructor <;> linarith [hv.1]
  obtain ⟨ts, hts, htc⟩ := gr_tstar_exists E hc
  have hcv : gr_c E β v = E.uL 0 + v - tg_vss E β := by
    unfold gr_c
    rw [hk]
    ring
  have hts0 : 0 < ts := by
    rcases eq_or_lt_of_le hts.1 with h | h
    · rw [← h, hcv] at htc
      linarith [hv.1]
    · exact h
  have hv' : v ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    ⟨((gr_chain E hβ0 hβ1 hβc).1.trans hβc).trans hv.1.le, hv.2⟩
  have hP : gr_P E β v = E.uS ts + β * tg_vNS E β := by
    rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_tstar E hts htc, htc]
    unfold gr_c
    ring
  refine ⟨ts, ⟨hts0, hts.2⟩, htc.trans hcv, hP, ?_, fun hlt => ?_⟩
  · rw [gr_P_eq E hβ0 hβ1 hβc hv', gr_g_of_tstar E hts htc]
    have := E.uW_lt ts ⟨hts0, hts.2.trans E.tN_le⟩
    linarith [gr_W_rec E hβ1]
  · rcases eq_or_lt_of_le hts.2 with h | h
    · rw [h, hcv] at htc
      unfold gr_vmax tg_DL at hlt
      linarith
    · exact h

/-- LS, (26.3.31), p. 1106: `P(v**_L) = W − v**_L = u_S(0) + βu_S(t^N)/(1 − β) > v^N_S`. -/
theorem eq_26_3_31 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    gr_P E β (tg_vss E β) = tg_W E β - tg_vss E β ∧
      tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) ∧
      tg_vNS E β < gr_P E β (tg_vss E β) := by
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hP := gr_P_frontier E hβ0 hβ1 hβc ⟨(gr_chain E hβ0 hβ1 hβc).1.trans hβc, le_rfl⟩
  have hW : tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) := by
    unfold tg_W tg_vss tg_DS
    field_simp
    ring
  refine ⟨hP, hW, ?_⟩
  rw [hP, hW, gr_vNS_rec E hβ1]
  unfold tg_vNS
  have := (tg_DL_pos E).trans (tg_DL_lt_DS E)
  unfold tg_DS at this
  linarith

/-- LS, p. 1105: `P` is concave on its domain `[v^N_L, v_max]`. -/
theorem gr_P_concave (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    ConcaveOn ℝ (Icc (tg_vNL E β) (gr_vmax E β)) (gr_P E β) := by
  refine ⟨convex_Icc _ _, fun v1 hv1 v2 hv2 a b ha hb hab => ?_⟩
  have hmix : a • v1 + b • v2 ∈ Icc (tg_vNL E β) (gr_vmax E β) :=
    (convex_Icc _ _) hv1 hv2 ha hb hab
  simp only [smul_eq_mul] at hmix ⊢
  rw [gr_P_eq E hβ0 hβ1 hβc hv1, gr_P_eq E hβ0 hβ1 hβc hv2, gr_P_eq E hβ0 hβ1 hβc hmix]
  have hdom : ∀ v ∈ Icc (tg_vNL E β) (gr_vmax E β), gr_c E β v ∈ Iic (E.uL E.tN) := by
    intro v hv
    unfold gr_c
    rw [gr_key E hβ1]
    have := hv.2
    unfold gr_vmax tg_DL at this
    simp only [mem_Iic]
    linarith
  have hg := (gr_g_concave E).2 (hdom v1 hv1) (hdom v2 hv2) ha hb hab
  simp only [smul_eq_mul] at hg
  have hcmix : gr_c E β (a * v1 + b * v2) = a * gr_c E β v1 + b * gr_c E β v2 := by
    unfold gr_c
    have : b = 1 - a := by linarith
    subst this
    ring
  rw [hcmix]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- `P` is strictly decreasing on its domain. -/
theorem gr_P_strictAnti (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    StrictAntiOn (gr_P E β) (Icc (tg_vNL E β) (gr_vmax E β)) := by
  intro v hv v' hv' hlt
  rw [gr_P_eq E hβ0 hβ1 hβc hv, gr_P_eq E hβ0 hβ1 hβc hv']
  have hc' : gr_c E β v' ≤ E.uL E.tN := by
    unfold gr_c
    rw [gr_key E hβ1]
    have := hv'.2
    unfold gr_vmax tg_DL at this
    linarith
  have := gr_g_anti E (c := gr_c E β v) (by unfold gr_c; linarith) hc'
  linarith

/-- LS, (26.3.26)–(26.3.27), p. 1104: `P` satisfies its functional equation
`P(v) = max {u_S(t) − e + βP(y)}` over `t ∈ [0, τ]`, `e ≥ 0`, `y ∈ [v^N_L, v_max]` subject to
promise keeping (26.3.27a) `u_L(t) + e + βy ≥ v` and the participation constraints (26.3.27b)
and (26.3.27c); the maximum is attained. -/
theorem eq_26_3_26 (E : TGEnv) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβc : tg_vstar E β ≤ tg_vss E β) {v : ℝ} (hv : v ∈ Icc (tg_vNL E β) (gr_vmax E β)) :
    IsGreatest {x | ∃ t e y, t ∈ Icc 0 E.τ ∧ 0 ≤ e ∧ y ∈ Icc (tg_vNL E β) (gr_vmax E β) ∧
      v ≤ E.uL t + e + β * y ∧ E.uL E.tN + e + β * tg_vNL E β ≤ E.uL t + e + β * y ∧
      E.uS t + β * tg_vNS E β ≤ E.uS t - e + β * gr_P E β y ∧ x = E.uS t - e + β * gr_P E β y}
      (gr_P E β v) := by
  constructor
  · -- the date-0 action and date-1 continuation of an optimal policy
    obtain ⟨⟨t, e, hs, hL, hS⟩, _⟩ := gr_P_isGreatest E hβ0 hβ1 hβc hv
    have hPv : gr_P E β v = gr_vS E β t e 0 := by
      rw [hS]
      exact gr_P_eq E hβ0 hβ1 hβc hv
    have hrL := gr_vL_rec E hβ0.le hβ1 hs.1 0
    have hrS := gr_vS_rec E hβ0.le hβ1 hs.1 0
    unfold tg_rL at hrL
    unfold tg_rS at hrS
    have hs1 : gr_Sust E β (fun n => t (n + 1)) (fun n => e (n + 1)) := by
      obtain ⟨K, hK⟩ := hs.1.2.2
      refine ⟨⟨fun n => hs.1.1 _, fun n => hs.1.2.1 _, ⟨K, fun n => hK _⟩⟩, fun n => ?_⟩
      have h2 := hs.2 (n + 1)
      have hL' : gr_vL E β (fun n => t (n + 1)) (fun n => e (n + 1)) n = gr_vL E β t e (n + 1) := by
        unfold gr_vL
        have : ∀ j, n + j + 1 = n + 1 + j := by
          intro j
          omega
        simp only [this]
      have hS' : gr_vS E β (fun n => t (n + 1)) (fun n => e (n + 1)) n = gr_vS E β t e (n + 1) := by
        unfold gr_vS
        have : ∀ j, n + j + 1 = n + 1 + j := by
          intro j
          omega
        simp only [this]
      rw [hL', hS']
      exact h2
    have hL1 : gr_vL E β (fun n => t (n + 1)) (fun n => e (n + 1)) 0 = gr_vL E β t e 1 := by
      unfold gr_vL
      simp only [zero_add]
      have : ∀ j, j + 1 = 1 + j := by
        intro j
        omega
      simp only [this]
    have hS1 : gr_vS E β (fun n => t (n + 1)) (fun n => e (n + 1)) 0 = gr_vS E β t e 1 := by
      unfold gr_vS
      simp only [zero_add]
      have : ∀ j, j + 1 = 1 + j := by
        intro j
        omega
      simp only [this]
    have hy : gr_vL E β t e 1 ∈ Icc (tg_vNL E β) (gr_vmax E β) := by
      rw [← hL1]
      exact ⟨gr_vL_ge_vN E hβ1 hs1, gr_vL_le_vmax E hβ0.le hβ1 hs1⟩
    have hPy : gr_vS E β t e 1 ≤ gr_P E β (gr_vL E β t e 1) := by
      rw [← hS1, ← hL1]
      exact le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc (hL1 ▸ hy)).2⟩ ⟨_, _, hs1, rfl, rfl⟩
    have hPC := hs.2 0
    simp only [zero_add] at hrL hrS
    have hbP := mul_le_mul_of_nonneg_left hPy hβ0.le
    refine ⟨t 0, e 0, gr_vL E β t e 1, hs.1.1 0, hs.1.2.1 0, hy, ?_, ?_, ?_, ?_⟩
    · rw [← hrL, hL]
    · rw [← hrL]
      exact hPC.1
    · linarith [hPC.2]
    · apply le_antisymm
      · rw [hPv, hrS]
        linarith
      · -- `S`'s value is the largest over sustainable policies with `L`'s value `v`
        obtain ⟨q, f, hq, hqL, hqS⟩ := (gr_P_isGreatest E hβ0 hβ1 hβc hy).1
        rw [← gr_P_eq E hβ0 hβ1 hβc hy] at hqS
        have hc := gr_cons_sust E hβ0.le hβ1 hq (hs.1.1 0) (hs.1.2.1 0)
          (by rw [hqL]; linarith [hPC.1]) (by rw [hqS]; linarith [hPC.2])
        have hv2 : gr_vL E β (gr_cons (t 0) q) (gr_cons (e 0) f) 0 = v := by
          rw [hc.2.1, hqL, ← hL, hrL]
        have hle : gr_vS E β (gr_cons (t 0) q) (gr_cons (e 0) f) 0 ≤ gr_P E β v :=
          le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc hv).2⟩ ⟨_, _, hc.1, hv2, rfl⟩
        rw [hc.2.2, hqS] at hle
        exact hle
  · rintro x ⟨t, e, y, ht, he, hy, hpk, hPCL, hPCS, rfl⟩
    obtain ⟨q, f, hq, hqL, hqS⟩ := (gr_P_isGreatest E hβ0 hβ1 hβc hy).1
    rw [← gr_P_eq E hβ0 hβ1 hβc hy] at hqS
    have hc := gr_cons_sust E hβ0.le hβ1 hq ht he (by rw [hqL]; linarith) (by
      rw [hqS]
      nlinarith)
    set v' := E.uL t + e + β * y with hv'
    have hv'dom : v' ∈ Icc (tg_vNL E β) (gr_vmax E β) := by
      have h1 := gr_vL_ge_vN E hβ1 hc.1
      have h2 := gr_vL_le_vmax E hβ0.le hβ1 hc.1
      rw [hc.2.1, hqL] at h1 h2
      exact ⟨h1, h2⟩
    have hle : gr_vS E β (gr_cons t q) (gr_cons e f) 0 ≤ gr_P E β v' := by
      exact le_csSup ⟨_, (gr_P_isGreatest E hβ0 hβ1 hβc hv'dom).2⟩
        ⟨_, _, hc.1, by rw [hc.2.1, hqL], rfl⟩
    rw [hc.2.2, hqS] at hle
    rcases eq_or_lt_of_le hpk with h | h
    · rw [h]
      exact hle
    · exact hle.trans (gr_P_strictAnti E hβ0 hβ1 hβc hv hv'dom h).le

/-- LS, p. 1105 (departure 2): the Bond–Park `u_S` is not concave on admissible tariffs: with
`ȳ = 0`, `u_S(0.9) + u_S(0.5) > 2u_S(0.7)` (`u_S'' = −4(1 − 2t)/(2 − t)⁴ > 0` for `t > 1/2`),
so the objective `u_S(t) − e + βP(y)` of (26.3.26) is not jointly concave. -/
theorem gr_uS_not_concave : ¬ ConcaveOn ℝ (Icc 0 (9 / 10)) (tm_uS 0) := by
  intro h
  have hc := h.2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 (9 / 10))
    (⟨by norm_num, by norm_num⟩ : (9 / 10 : ℝ) ∈ Icc 0 (9 / 10))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [tm_uS_eq 0 (by norm_num), tm_uS_eq 0 (by norm_num), tm_uS_eq 0 (by norm_num)] at hc
  norm_num at hc

end LS.InternationalTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gradualism: first-order conditions, the three regions, and multiplicity

Ljungqvist and Sargent (LS), §26.3.8–§26.3.10, pp. 1105–1114.

The first-order conditions (26.3.28) of the Lagrangian for (26.3.26)–(26.3.27), with multipliers
`θ` (promise keeping) and `μ_L, μ_S` (participation), are taken as given numbers, as in the book;
`d_S, d_L` stand for `u_S'(t_L), u_L'(t_L)`. Their consequences:

* region I (26.3.29)–(26.3.30): `θ = 1`, `t_L = 0`, `y = v_L`, `e_S > 0` (`rgn_regionI_kkt`,
  `eq_26_3_29`, `eq_26_3_30`);
* region II (26.3.32)–(26.3.35): `θ = 1 + μ_S > 1`, `t_L > 0`, `P'(y) = −1` (`eq_26_3_32`,
  `eq_26_3_33`, `rgn_regionII_slope`); the system (26.3.35) leaves `y` free and fixes
  `v_L = u_L(t_L) + β(W − v^N_S)` and `e_S = β(P(y) − v^N_S) > 0`, transfers are nonincreasing
  (`eq_26_3_35`, `rgn_regionII_transfers`); for the Bond–Park utilities (26.3.35a) has the closed
  form `t_L = 2(θ − 1)/(3θ − 2) ∈ (0, 2/3)` (`rgn_bp_35a`);
* region III (26.3.36): the system has rank four (`eq_26_3_36_rank`), `y = v*_L` and transfers
  rise, `e'_S − e_S = y − v_L > 0` (`eq_26_3_36`);
* multiplicity (§26.3.10): the annuity decomposition and `Δ_S = β(v'_S − v_S) = −β(v'_L − v_L)`
  (`rgn_annuity`, `rgn_delta`); (26.3.38) (`eq_26_3_38`); the admissible continuation values
  (26.3.39) in regions I and III (`eq_26_3_39`, each attained by a sustainable policy,
  `rgn_regionI_multiplicity`), the degenerate case `v_L = v^N_L` (`rgn_regionIII_degenerate`)
  and the nondegenerate one (`rgn_regionIII_multiple`); region II (26.3.40) (`eq_26_3_40`), whose
  lower bound lies in region III (`rgn_regionII_lower_in_III`).

The Bond–Park instances of the derivative hypotheses: `rgn_bp_uW_deriv`.
-/

namespace LS.InternationalTrade

open Set

/-- LS, §26.3.9, region I, pp. 1105–1106. With `μ_L = μ_S = 0` and `e_S > 0`, (26.3.28c) gives
`θ = 1`, and (26.3.28a) becomes `u_W'(t) ≤ 0, = 0 if t > 0`; since `u_W'(t) < 0` for `t > 0`
(Proposition 1), `t_L = 0`. Here `d_S, d_L` are `u_S'(t_L), u_L'(t_L)`. -/
theorem rgn_regionI_kkt {t e θ μL μS dS dL : ℝ} (ht : 0 ≤ t) (he : 0 < e) (hμL : μL = 0)
    (hμS : μS = 0) (hW : 0 < t → dS + dL < 0)
    (h28a : 0 < t → dS + (θ + μL) * dL = 0)
    (h28c : 0 < e → -1 + θ - μS = 0) : θ = 1 ∧ t = 0 := by
  have hθ : θ = 1 := by
    have := h28c he
    rw [hμS] at this
    linarith
  refine ⟨hθ, ?_⟩
  rcases eq_or_lt_of_le ht with h | h
  · exact h.symm
  · have h1 := h28a h
    have h2 := hW h
    rw [hθ, hμL] at h1
    linarith

/-- LS, (26.3.28b), region I, p. 1105: with `μ_S = μ_L = 0`, `P'(y) = −θ = P'(v_L)` (the
envelope property `P'(v_L) = −θ`). -/
theorem rgn_regionI_y {θ μL μS dPy dPv : ℝ} (hμL : μL = 0) (hμS : μS = 0)
    (h28b : dPy * (1 + μS) + (θ + μL) = 0) (henv : dPv = -θ) : dPy = dPv := by
  rw [hμL, hμS] at h28b
  rw [henv]
  linarith

/-- LS, (26.3.29), p. 1105: with `y = v_L` and promise keeping `v_L = u_L(t) + e + βy`,
`v_L = (u_L(t) + e)/(1 − β)`; and since `u_L(t) ≤ u_L(t^N)`, `v_L > v^N_L` forces `e_S > 0`. -/
theorem eq_26_3_29 (E : TGEnv) {β t e v : ℝ} (hβ1 : β < 1) (ht : t ∈ Icc 0 E.τ)
    (hpk : v = E.uL t + e + β * v) :
    v = (E.uL t + e) / (1 - β) ∧ (tg_vNL E β < v → 0 < e) := by
  have h1 : 0 < 1 - β := by linarith
  have hv : v = (E.uL t + e) / (1 - β) := by
    rw [eq_div_iff h1.ne']
    linarith
  refine ⟨hv, fun hlt => ?_⟩
  by_contra hcon
  have he : e ≤ 0 := not_lt.1 hcon
  have := E.uL_le t ht
  unfold tg_vNL at hlt
  rw [hv, div_lt_div_iff_of_pos_right h1] at hlt
  linarith

/-- LS, (26.3.30), p. 1106: with `t_L = 0` the transfer is `e_S = (1 − β)v_L − u_L(0)`, and
`P(v_L) = (u_S(0) − e_S)/(1 − β) = W − v_L`. -/
theorem eq_26_3_30 (E : TGEnv) {β e v : ℝ} (hβ1 : β < 1) (hv : v = (E.uL 0 + e) / (1 - β)) :
    e = (1 - β) * v - E.uL 0 ∧ (E.uS 0 - e) / (1 - β) = tg_W E β - v := by
  have h1 : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · rw [hv]
    field_simp
    ring
  · rw [eq_26_3_24, hv]

/-- LS, (26.3.32), p. 1106: in region II, `μ_S > 0` and `e_S > 0` give `θ = 1 + μ_S > 1`. -/
theorem eq_26_3_32 {e θ μS : ℝ} (he : 0 < e) (hμS : 0 < μS)
    (h28c : 0 < e → -1 + θ - μS = 0) : θ = 1 + μS ∧ 1 < θ := by
  have := h28c he
  constructor <;> linarith

/-- LS, (26.3.33), p. 1107: (26.3.28a) with `μ_L = 0` reads
`u_W'(t_L) + (θ − 1)u_L'(t_L) ≤ 0, = 0 if t_L > 0`; since `u_W'(0) = 0` and `u_L'(0) > 0`, it
fails at `t_L = 0` when `θ > 1`, so `t_L > 0`. Here `d_S, d_L` are the derivatives at `0`. -/
theorem eq_26_3_33 {θ dS dL : ℝ} (hθ : 1 < θ) (hW0 : dS + dL = 0) (hL0 : 0 < dL) :
    dS + θ * dL = (dS + dL) + (θ - 1) * dL ∧ ¬ (dS + θ * dL ≤ 0) := by
  refine ⟨by ring, fun h => ?_⟩
  nlinarith

/-- LS, p. 1107: in region II, (26.3.28b) with `μ_L = 0` and `θ = 1 + μ_S` gives
`P'(y) = −(1 + μ_S)⁻¹θ = −1`: the continuation value is in the flat part `[v*_L, v**_L]`. -/
theorem rgn_regionII_slope {θ μS dPy : ℝ} (hμS : 0 ≤ μS) (hθ : θ = 1 + μS)
    (h28b : dPy * (1 + μS) + (θ + 0) = 0) : dPy = -(1 + μS)⁻¹ * θ ∧ dPy = -1 := by
  have h1 : (1 + μS) ≠ 0 := by
    intro h
    linarith
  have hd : dPy = -(1 + μS)⁻¹ * θ := by
    field_simp
    linarith
  refine ⟨hd, ?_⟩
  rw [hd, hθ]
  field_simp

/-- LS, (26.3.35), p. 1107: the equations (26.3.35b), (26.3.35c), (26.3.35e) leave `y` free:
they imply `v_L = u_L(t_L) + β(W − v^N_S)` and `e_S = β(P(y) − v^N_S)`, and with (26.3.35d)
`P(v_L) = u_S(t_L) + βv^N_S`. -/
theorem eq_26_3_35 (E : TGEnv) {β t e y Py v Pv : ℝ} (hb : v = E.uL t + e + β * y)
    (hc : -e + β * Py = β * tg_vNS E β) (hd : Pv = E.uS t - e + β * Py)
    (he : y + Py = tg_W E β) :
    v = E.uL t + β * (tg_W E β - tg_vNS E β) ∧ e = β * (Py - tg_vNS E β) ∧
      Pv = E.uS t + β * tg_vNS E β := by
  refine ⟨?_, ?_, ?_⟩
  · have : Py = tg_W E β - y := by linarith
    rw [this] at hc
    nlinarith
  · linarith
  · linarith

/-- LS, pp. 1107–1108: in region II with `y ∈ [v^N_L, v**_L]` on the frontier (`P(y) = W − y`),
the period-0 transfer is `e_S = β(P(y) − v^N_S) ≥ β(P(v**_L) − v^N_S) > 0`, the constant transfer
`e'_S = (1 − β)y − u_L(0)` from date 1 on satisfies `e'_S ≤ β(P(y) − v^N_S) = e_S` (transfers are
nonincreasing), and `y = v_L + (u_L(0) − u_L(t_L)) + (e'_S − e_S)`. -/
theorem rgn_regionII_transfers (E : TGEnv) {β t e y v : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : y ≤ tg_vss E β) (he : e = β * (tg_W E β - y - tg_vNS E β))
    (hb : v = E.uL t + e + β * y) :
    0 < e ∧ (1 - β) * y - E.uL 0 ≤ e ∧
      y = v + (E.uL 0 - E.uL t) + (((1 - β) * y - E.uL 0) - e) := by
  have hk := gr_key E hβ1
  have hpos : tg_vNS E β < tg_W E β - tg_vss E β := by
    have h31 : tg_W E β - tg_vss E β = E.uS 0 + β * (E.uS E.tN / (1 - β)) := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      unfold tg_W tg_vss tg_DS
      field_simp
      ring
    rw [h31, gr_vNS_rec E hβ1]
    unfold tg_vNS
    have := (tg_DL_pos E).trans (tg_DL_lt_DS E)
    unfold tg_DS at this
    linarith
  refine ⟨?_, ?_, by linarith⟩
  · rw [he]
    have : 0 < tg_W E β - y - tg_vNS E β := by linarith
    positivity
  · rw [he]
    have : β * (tg_W E β - y - tg_vNS E β) = tg_vss E β - E.uL 0 - β * y := by
      rw [show β * (tg_W E β - y - tg_vNS E β) = β * (tg_W E β - tg_vNS E β) - β * y by ring,
        hk]
    rw [this]
    linarith

/-- LS, (26.3.35a), p. 1107, for the Bond–Park utilities (26.3.10a–b): for `θ > 1`,
`u_S'(t) + θu_L'(t) = 0` has the solution `t = 2(θ − 1)/(3θ − 2) ∈ (0, 2/3)`. -/
theorem rgn_bp_35a {θ t : ℝ} (hθ : 1 < θ) (ht : t = 2 * (θ - 1) / (3 * θ - 2)) :
    -(4 * (1 - t)) / (2 - t) ^ 3 + θ * (2 * (2 - 3 * t) / (2 - t) ^ 3) = 0 ∧
      0 < t ∧ t < 2 / 3 := by
  have h3 : 0 < 3 * θ - 2 := by linarith
  have ht0 : 0 < t := by
    rw [ht]
    have : 0 < 2 * (θ - 1) := by linarith
    positivity
  have ht1 : t < 2 / 3 := by
    rw [ht, div_lt_iff₀ h3]
    linarith
  have h2 : (2 - t) ≠ 0 := by
    intro h
    linarith
  refine ⟨?_, ht0, ht1⟩
  have hmul : t * (3 * θ - 2) = 2 * (θ - 1) := by
    rw [ht, div_mul_cancel₀ _ h3.ne']
  have key : -(4 * (1 - t)) + θ * (2 * (2 - 3 * t)) = 0 := by
    linear_combination (-2) * hmul
  have : -(4 * (1 - t)) / (2 - t) ^ 3 + θ * (2 * (2 - 3 * t) / (2 - t) ^ 3) =
      (-(4 * (1 - t)) + θ * (2 * (2 - 3 * t))) / (2 - t) ^ 3 := by
    field_simp
  rw [this, key, zero_div]

/-- The Bond–Park instances of the derivative hypotheses: `u_W'(0) = 0`, `u_L'(0) = 1/2 > 0`,
and `u_W'(t) < 0` for `0 < t < 1`. -/
theorem rgn_bp_uW_deriv (N ybar : ℝ) :
    HasDerivAt (tm_uW N ybar) (0 : ℝ) 0 ∧ HasDerivAt (tm_uL N ybar) (1 / 2 : ℝ) 0 ∧
      ∀ t : ℝ, 0 < t → t < 1 → -(2 * t) / (2 - t) ^ 3 < 0 := by
  refine ⟨?_, ?_, fun t ht0 ht1 => ?_⟩
  · have := tm_uW_hasDerivAt N ybar (t := 0) (by norm_num)
    norm_num at this
    exact this
  · have := tm_uL_hasDerivAt N ybar (t := 0) (by norm_num)
    norm_num at this
    exact this
  · have h2 : 0 < 2 - t := by linarith
    exact div_neg_of_neg_of_pos (by linarith : -(2 * t) < 0) (by positivity)

/-- LS, (26.3.36), p. 1109 (rank deficiency): (26.3.36a), (26.3.36b) and (26.3.36d) imply
(26.3.36e), so the five equations are only four independent ones. -/
theorem eq_26_3_36_rank (E : TGEnv) {β e y Py v Pv : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : Pv + v = tg_W E β) (hb : v = E.uL 0 + e + β * y) (hd : Pv = E.uS 0 - e + β * Py) :
    Py + y = tg_W E β := by
  have hW := gr_W_rec E hβ1
  have : β * (Py + y) = β * tg_W E β := by linarith
  exact mul_left_cancel₀ hβ0.ne' this

/-- LS, (26.3.36), pp. 1108–1109: in region III, (26.3.36c) gives `y = v*_L`; then with the
constant transfer `e'_S` from date 1 on (`y = u_L(0) + e'_S + βy`), `y − v_L = e'_S − e_S`, which is
positive for `v_L < v*_L`: transfers rise between periods 0 and 1. -/
theorem eq_26_3_36 (E : TGEnv) {β e e' y v : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hb : v = E.uL 0 + e + β * y)
    (hc : E.uL 0 + e + β * y = E.uL E.tN + e + β * tg_vNL E β)
    (he' : y = E.uL 0 + e' + β * y) (hv : v < tg_vstar E β) :
    y = tg_vstar E β ∧ y - v = e' - e ∧ 0 < e' - e := by
  have hy : y = tg_vstar E β := by
    have h1 := (eq_26_3_25 E hβ0 hβ1).1
    rw [h1, eq_div_iff hβ0.ne']
    linarith
  refine ⟨hy, by linarith, by linarith⟩

/-- LS, p. 1111: the annuity decomposition `r_i = (1 − β)v_i`, `v'_i = v_i` delivers `v_i`. -/
theorem rgn_annuity (β v : ℝ) : (1 - β) * v + β * v = v := by ring

/-- LS, p. 1111: shifting `Δ_S` of current payoff from `S` to `L` with compensating continuation
values requires `Δ_S = β(v'_S − v_S) = −β(v'_L − v_L)`. -/
theorem rgn_delta {β vS vL vS' vL' Δ : ℝ} (hS : (1 - β) * vS - Δ + β * vS' = vS)
    (hL : (1 - β) * vL + Δ + β * vL' = vL) :
    Δ = β * (vS' - vS) ∧ Δ = -β * (vL' - vL) := by
  constructor <;> linarith

/-- LS, (26.3.38), p. 1112: in region I, `S`'s participation constraint (26.3.37c) with
`P(y) = W − y` is `e_S + βy ≤ β(W − v^N_S)`. -/
theorem eq_26_3_38 (E : TGEnv) (β e y : ℝ) :
    E.uS 0 + β * tg_vNS E β ≤ E.uS 0 - e + β * (tg_W E β - y) ↔
      e + β * y ≤ β * (tg_W E β - tg_vNS E β) := by
  constructor <;> intro h <;> linarith

/-- LS, (26.3.37)–(26.3.39), pp. 1112–1113: for `v_L ∈ [v^N_L, v**_L]` and a continuation value
`y ∈ [v^N_L, v**_L]` on the frontier, there is a transfer `e_S ≥ 0` satisfying (26.3.37a–c) iff
`y ∈ [v*_L, min{β⁻¹(v_L − u_L(0)), v**_L}]`. In particular `y ≥ v*_L`: no transition from
region I into region III. -/
theorem eq_26_3_39 (E : TGEnv) {β v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β)) (hy : y ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    (∃ e, 0 ≤ e ∧ E.uL 0 + e + β * y = v ∧
        E.uL E.tN + e + β * tg_vNL E β ≤ E.uL 0 + e + β * y ∧
        E.uS 0 + β * tg_vNS E β ≤ E.uS 0 - e + β * (tg_W E β - y)) ↔
      y ∈ Icc (tg_vstar E β) (min ((v - E.uL 0) / β) (tg_vss E β)) := by
  have hm := gr_vstar_mul E hβ0
  have hNL := gr_vNL_rec E hβ1
  have hk := gr_key E hβ1
  constructor
  · rintro ⟨e, he, ha, hb, _⟩
    refine ⟨?_, le_min ?_ hy.2⟩
    · have : β * tg_vstar E β ≤ β * y := by linarith
      exact le_of_mul_le_mul_left this hβ0
    · rw [le_div_iff₀ hβ0]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨v - E.uL 0 - β * y, ?_, by ring, ?_, ?_⟩
    · have := (le_div_iff₀ hβ0).1 (h2.trans (min_le_left _ _))
      linarith
    · have : β * tg_vstar E β ≤ β * y := mul_le_mul_of_nonneg_left h1 hβ0.le
      linarith
    · rw [eq_26_3_38]
      linarith [hv.2]

/-- LS, (26.3.39), p. 1113: every admissible continuation value of `eq_26_3_39` is part of a
sustainable policy attaining `(v_L, W − v_L)`. -/
theorem rgn_regionI_multiplicity (E : TGEnv) {β v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vss E β))
    (hy : y ∈ Icc (tg_vstar E β) (min ((v - E.uL 0) / β) (tg_vss E β))) :
    ∃ t e, gr_Sust E β t e ∧ gr_vL E β t e 0 = v ∧ gr_vS E β t e 0 = tg_W E β - v ∧
      gr_vL E β t e 1 = y := by
  have he0 : 0 ≤ v - E.uL 0 - β * y := by
    have := (le_div_iff₀ hβ0).1 (hy.2.trans (min_le_left _ _))
    linarith
  obtain ⟨hs, hL, hS⟩ := gr_frontier_policy E hβ0 hβ1 hv ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
    he0
  refine ⟨_, _, hs, hL, hS, ?_⟩
  rw [gr_vL_cons]
  rw [(gr_stat_sust E hβ0 hβ1 (c := (1 - β) * y - E.uL 0) ?_ ?_).2.1 0]
  · have h1 : (1 - β) ≠ 0 := by
      intro h
      linarith
    field_simp
    ring
  · rw [← div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - β), ← add_le_add_iff_left
      (E.uL 0 / (1 - β)), ← add_div, ← add_div, eq_26_3_21 E hβ0 hβ1]
    have : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      field_simp
      ring
    rw [this]
    exact hy.1
  · rw [← div_le_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 - β), ← add_le_add_iff_left
      (E.uL 0 / (1 - β)), ← add_div, ← add_div, eq_26_3_22]
    have : (E.uL 0 + ((1 - β) * y - E.uL 0)) / (1 - β) = y := by
      have h1 : (1 - β) ≠ 0 := by
        intro h
        linarith
      field_simp
      ring
    rw [this]
    exact hy.2.trans (min_le_right _ _)

/-- LS, p. 1114, region III revisited: at the lowest value `v_L = v^N_L` the admissible set
(26.3.39) is the single point `y = v*_L`, with transfer `e_S = 0`. -/
theorem rgn_regionIII_degenerate (E : TGEnv) {β : ℝ} (hβ0 : 0 < β)
    (hβc : tg_vstar E β ≤ tg_vss E β) :
    Icc (tg_vstar E β) (min ((tg_vNL E β - E.uL 0) / β) (tg_vss E β)) = {tg_vstar E β} ∧
      tg_vNL E β - E.uL 0 - β * tg_vstar E β = 0 := by
  have hm := gr_vstar_mul E hβ0
  have hq : (tg_vNL E β - E.uL 0) / β = tg_vstar E β := by
    rw [div_eq_iff hβ0.ne']
    linarith
  rw [hq, min_eq_left hβc, Icc_self]
  exact ⟨rfl, by linarith⟩

/-- LS, p. 1114, region III revisited: for `v_L ∈ (v^N_L, v*_L]` (and `β > β_c`) the admissible
set (26.3.39) is a nondegenerate interval, so it contains values `y > v*_L` at which `L`'s
participation constraint does not bind. -/
theorem rgn_regionIII_multiple (E : TGEnv) {β v : ℝ} (hβ0 : 0 < β)
    (hβc : tg_vstar E β < tg_vss E β) (hv : tg_vNL E β < v) :
    tg_vstar E β < min ((v - E.uL 0) / β) (tg_vss E β) := by
  have hm := gr_vstar_mul E hβ0
  refine lt_min ?_ hβc
  rw [lt_div_iff₀ hβ0]
  linarith

/-- LS, (26.3.40), p. 1113: in region II with `0 < t_L < t^N` and `y ∈ [v^N_L, v**_L]` on the
frontier, a transfer `e_S ≥ 0` satisfying (26.3.40a–c) exists iff
`v_L = u_L(t_L) + β(W − v^N_S)` and `y ≥ β⁻¹(v^N_L − u_L(t_L))`. -/
theorem eq_26_3_40 (E : TGEnv) {β t v y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : y ∈ Icc (tg_vNL E β) (tg_vss E β)) :
    (∃ e, 0 ≤ e ∧ E.uL t + e + β * y = v ∧
        E.uL E.tN + e + β * tg_vNL E β ≤ E.uL t + e + β * y ∧
        E.uS t - e + β * (tg_W E β - y) = E.uS t + β * tg_vNS E β) ↔
      v = E.uL t + β * (tg_W E β - tg_vNS E β) ∧ (tg_vNL E β - E.uL t) / β ≤ y := by
  have hNL := gr_vNL_rec E hβ1
  have hk := gr_key E hβ1
  constructor
  · rintro ⟨e, _, ha, hb, hc⟩
    refine ⟨by nlinarith, ?_⟩
    rw [div_le_iff₀ hβ0]
    linarith
  · rintro ⟨hv, hy'⟩
    rw [div_le_iff₀ hβ0] at hy'
    refine ⟨β * (tg_W E β - tg_vNS E β) - β * y, ?_, by rw [hv]; ring, by linarith,
      by ring⟩
    have : β * y ≤ β * tg_vss E β := mul_le_mul_of_nonneg_left hy.2 hβ0.le
    have hv1 : tg_vss E β ≤ tg_W E β - tg_vNS E β := by
      have h1 : 0 < 1 - β := by linarith
      have : tg_W E β - tg_vNS E β - tg_vss E β = (1 - β) * tg_DS E / (1 - β) := by
        unfold tg_W tg_vNS tg_vss tg_DS
        field_simp
        ring
      have h2 : 0 ≤ (1 - β) * tg_DS E / (1 - β) := by
        have := ((tg_DL_pos E).trans (tg_DL_lt_DS E)).le
        positivity
      linarith
    nlinarith

/-- LS, pp. 1113–1114: for `0 < t_L < t^N` the lower bound `β⁻¹(v^N_L − u_L(t_L))` of (26.3.40)
lies in region III: `v^N_L < β⁻¹(v^N_L − u_L(t_L)) < v*_L`. -/
theorem rgn_regionII_lower_in_III (E : TGEnv) {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : t ∈ Ioo 0 E.tN) :
    tg_vNL E β < (tg_vNL E β - E.uL t) / β ∧ (tg_vNL E β - E.uL t) / β < tg_vstar E β := by
  have hm := gr_vstar_mul E hβ0
  have hNL := gr_vNL_rec E hβ1
  have h1 : E.uL t < E.uL E.tN :=
    E.uL_strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨E.tN_pos.le, le_rfl⟩ ht.2
  have h2 : E.uL 0 < E.uL t := E.uL_strictMonoOn ⟨le_rfl, E.tN_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  constructor
  · rw [lt_div_iff₀ hβ0]
    linarith
  · rw [div_lt_iff₀ hβ0]
    linarith

end LS.InternationalTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 26.1 and 26.2

Ljungqvist and Sargent (LS), Exercises, p. 1119.

* Exercise 26.1: `γ_S = 0.4`, `u_L(t) = −0.5(t − 0.5)²`, `u_W(t) = −0.5t²`, so
  `u_S(t) = 1/8 − t/2`; this economy is a `TGEnv` (`ex_env`) with `τ = 0.6` and `t^N = 0.5`.
  (a) `Δ_L = 1/8`, `Δ_S = 1/4`, `β_c = 1/√2`, `v*_L = 1/(8β)`, `v**_L = (2β − 1)/(8(1 − β))`
  (`exercise_26_1_a`). (b) The constrained Pareto frontier: `P(v) = −v` on `[0, v**_L]`, and on
  `(v**_L, v**_L + 1/8]` `P(v) = 1/8 − t*/2 − β/(8(1 − β))` with
  `t* = 1/2 − √(1/4 − 2(v − v**_L))` (`exercise_26_1_b`); in terms of the multiplier,
  (26.3.35a) gives `t = (θ − 1)/(2θ)` (`exercise_26_1_b_theta`). (c) For `v ∈ (v^N_L, v*_L)`:
  `e_S = v`, `e'_S = 1/(8β)`, `y = 1/(8β)` (`exercise_26_1_c`).
* Exercise 26.2: in region III, `μ_L > 0` and `μ_S = 0` lead to a contradiction: the pair
  `(v_L, P(v_L))` would be both on and off the unconstrained frontier (`exercise_26_2`).

The "compute" parts of Exercise 26.1 have closed forms, proved here; plotting the frontier is not
formalised.
-/

namespace LS.InternationalTrade

open Set

/-- Exercise 26.1's `u_L(t) = −0.5(t − 0.5)²`. -/
noncomputable def ex_uL (t : ℝ) : ℝ := -(1 / 2) * (t - 1 / 2) ^ 2

/-- Exercise 26.1's `u_S = u_W − u_L` with `u_W(t) = −0.5t²`: `u_S(t) = 1/8 − t/2`. -/
noncomputable def ex_uS (t : ℝ) : ℝ := -(1 / 2) * t ^ 2 - ex_uL t

/-- `u_S(t) = 1/8 − t/2`. -/
theorem ex_uS_eq (t : ℝ) : ex_uS t = 1 / 8 - t / 2 := by
  unfold ex_uS ex_uL
  ring

/-- The economy of Exercise 26.1 as a `TGEnv`: `τ = 1 − γ_S = 0.6`, `t^N = 0.5`. -/
noncomputable def ex_env : TGEnv where
  uL := ex_uL
  uS := ex_uS
  τ := 3 / 5
  tN := 1 / 2
  tN_pos := by norm_num
  tN_le := by norm_num
  uL_le := fun t _ => by
    unfold ex_uL
    nlinarith [sq_nonneg (t - 1 / 2)]
  uL_strictMonoOn := fun a ha b hb hab => by
    unfold ex_uL
    simp only [mem_Icc] at ha hb
    nlinarith
  uW_antitoneOn := fun a ha b hb hab => by
    simp only [mem_Icc] at ha hb
    simp only [ex_uS, sub_add_cancel]
    nlinarith
  uW_lt := fun t ht => by
    simp only [mem_Ioc] at ht
    simp only [ex_uS, sub_add_cancel]
    nlinarith
  uL_cont := by
    unfold ex_uL
    exact Continuous.continuousOn (by fun_prop)
  uS_cont := by
    unfold ex_uS ex_uL
    exact Continuous.continuousOn (by fun_prop)
  uL_concave := ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => by
    unfold ex_uL
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  uW_concave := ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => by
    simp only [ex_uS, sub_add_cancel, smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩

/-- LS, Exercise 26.1, p. 1119: `t^N = min{arg max u_L, 1 − γ_S} = min{0.5, 0.6} = 0.5`. -/
theorem exercise_26_1_tN : ex_env.tN = min (1 / 2) (1 - 2 / 5) ∧
    ∀ t, ex_uL t ≤ ex_uL (1 / 2) := by
  refine ⟨by norm_num [ex_env], fun t => ?_⟩
  unfold ex_uL
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- LS, Exercise 26.1(a), p. 1119: `Δ_L = 1/8`, `Δ_S = 1/4`, the cutoff (26.3.23) is
`β_c = √(1/2) = 1/√2`, and for `β ∈ (β_c, 1)`, `v*_L = 1/(8β)` and
`v**_L = (2β − 1)/(8(1 − β))`, with `v*_L < v**_L`. -/
theorem exercise_26_1_a {β : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1) :
    tg_DL ex_env = 1 / 8 ∧ tg_DS ex_env = 1 / 4 ∧ tg_betac ex_env = 1 / Real.sqrt 2 ∧
      tg_vstar ex_env β = 1 / (8 * β) ∧ tg_vss ex_env β = (2 * β - 1) / (8 * (1 - β)) ∧
      tg_vstar ex_env β < tg_vss ex_env β := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hDL : tg_DL ex_env = 1 / 8 := by
    simp only [tg_DL, ex_env, ex_uL]
    norm_num
  have hDS : tg_DS ex_env = 1 / 4 := by
    simp only [tg_DS, ex_env, ex_uS_eq]
    norm_num
  refine ⟨hDL, hDS, ?_, ?_, ?_, (eq_26_3_23 ex_env hβ0 hβ1).1.2 hβc⟩
  · unfold tg_betac
    rw [hDL, hDS, show (1 / 8 : ℝ) / (1 / 4) = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]
  · simp only [tg_vstar, tg_vNL, ex_env, ex_uL]
    field_simp
    ring
  · unfold tg_vss
    rw [hDS]
    simp only [ex_env, ex_uL]
    field_simp
    ring

/-- LS, Exercise 26.1(b), p. 1119, the frontier: with `β ∈ (β_c, 1)`, `P(v) = −v` on
`[v^N_L, v**_L] = [0, v**_L]` (regions I and III), and on region II `(v**_L, v**_L + 1/8]`
`P(v) = 1/8 − t*/2 − β/(8(1 − β))` with `t* = 1/2 − √(1/4 − 2(v − v**_L))`. -/
theorem exercise_26_1_b {β : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1) :
    (∀ v ∈ Icc 0 (tg_vss ex_env β), gr_P ex_env β v = -v) ∧
      ∀ v ∈ Ioc (tg_vss ex_env β) (tg_vss ex_env β + 1 / 8),
        gr_P ex_env β v = 1 / 8 - (1 / 2 - Real.sqrt (1 / 4 - 2 * (v - tg_vss ex_env β))) / 2 -
          β / (8 * (1 - β)) := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have hlt := (eq_26_3_23 ex_env hβ0 hβ1).1.2 hβc
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hvN : tg_vNL ex_env β = 0 := by
    simp only [tg_vNL, ex_env, ex_uL]
    norm_num
  have hW : tg_W ex_env β = 0 := by
    simp only [tg_W, ex_env, ex_uS, ex_uL]
    norm_num
  have hDL : tg_DL ex_env = 1 / 8 := (exercise_26_1_a hβc hβ1).1
  constructor
  · intro v hv
    rw [gr_P_frontier ex_env hβ0 hβ1 hlt.le (hvN ▸ hv), hW, zero_sub]
  · intro v hv
    have hv' : v ∈ Ioc (tg_vss ex_env β) (gr_vmax ex_env β) := by
      unfold gr_vmax
      rw [hDL]
      exact hv
    obtain ⟨ts, hts, htc, hP, _, _⟩ := gr_P_regionII ex_env hβ0 hβ1 hlt.le hv'
    rw [hP]
    change ex_uL ts = ex_uL 0 + v - tg_vss ex_env β at htc
    unfold ex_uL at htc
    have hts2 : ts ≤ 1 / 2 := hts.2
    have hsq : (1 / 2 - ts) ^ 2 = 1 / 4 - 2 * (v - tg_vss ex_env β) := by nlinarith
    have hroot : Real.sqrt (1 / 4 - 2 * (v - tg_vss ex_env β)) = 1 / 2 - ts := by
      rw [← hsq, Real.sqrt_sq (by linarith)]
    rw [hroot]
    change ex_uS ts + β * (ex_uS (1 / 2) / (1 - β)) = _
    rw [ex_uS_eq, ex_uS_eq]
    field_simp
    ring

/-- LS, Exercise 26.1(b), p. 1119, via (26.3.35a): for `θ > 1`, `u_S'(t) + θu_L'(t) = 0` with
`u_S' = −1/2` and `u_L'(t) = 1/2 − t` has the solution `t = (θ − 1)/(2θ) ∈ (0, 1/2)`; these are the
derivatives of `ex_uS` and `ex_uL`. -/
theorem exercise_26_1_b_theta {θ : ℝ} (hθ : 1 < θ) :
    (∀ t, HasDerivAt ex_uS (-(1 / 2)) t ∧ HasDerivAt ex_uL (1 / 2 - t) t) ∧
      -(1 / 2) + θ * (1 / 2 - (θ - 1) / (2 * θ)) = 0 ∧ 0 < (θ - 1) / (2 * θ) ∧
      (θ - 1) / (2 * θ) < 1 / 2 := by
  have hθ0 : 0 < θ := by linarith
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have : ex_uS = fun s => 1 / 8 - s / 2 := funext ex_uS_eq
    rw [this]
    have := ((hasDerivAt_id' t).div_const 2).const_sub (1 / 8 : ℝ)
    convert this using 1
  · unfold ex_uL
    have h := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 2
    have := h.const_mul (-(1 / 2) : ℝ)
    convert this using 1
    push_cast
    ring
  · field_simp
    ring
  · have : 0 < θ - 1 := by linarith
    positivity
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- LS, Exercise 26.1(c), p. 1119: for `v ∈ (v^N_L, v*_L) = (0, 1/(8β))` the baseline policy of
region III (26.3.36) — free trade, period-0 transfer `e_S = v`, transfers `e'_S = 1/(8β)` from
date 1 on, continuation value `y = v*_L = 1/(8β)` — is sustainable and attains
`(v, P(v)) = (v, −v)`; transfers rise, `e'_S − e_S = y − v > 0`. -/
theorem exercise_26_1_c {β v : ℝ} (hβc : tg_betac ex_env < β) (hβ1 : β < 1)
    (hv : v ∈ Ioo 0 (1 / (8 * β))) :
    gr_Sust ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) ∧
      gr_vL ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 0 = v ∧
      gr_vS ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 0 = -v ∧
      gr_vL ex_env β (gr_cons 0 (fun _ => 0)) (gr_cons v (fun _ => 1 / (8 * β))) 1 =
        1 / (8 * β) ∧ gr_P ex_env β v = -v ∧ 0 < 1 / (8 * β) - v := by
  have hβ0 : 0 < β := (tg_betac_mem ex_env).1.trans hβc
  have ha := exercise_26_1_a hβc hβ1
  have hlt := ha.2.2.2.2.2
  have hvs := ha.2.2.2.1
  have h1 : (1 - β) ≠ 0 := by
    intro h
    linarith
  have hvN : tg_vNL ex_env β = 0 := by
    simp only [tg_vNL, ex_env, ex_uL]
    norm_num
  have hW : tg_W ex_env β = 0 := by
    simp only [tg_W, ex_env, ex_uS, ex_uL]
    norm_num
  have huL0 : ex_env.uL 0 = -(1 / 8) := by
    simp only [ex_env, ex_uL]
    norm_num
  have hvdom : v ∈ Icc (tg_vNL ex_env β) (tg_vss ex_env β) :=
    ⟨by rw [hvN]; exact hv.1.le, by rw [← hvs] at hv; exact hv.2.le.trans hlt.le⟩
  have hy : tg_vstar ex_env β ∈ Icc (tg_vstar ex_env β) (tg_vss ex_env β) := ⟨le_rfl, hlt.le⟩
  have he0 : v - ex_env.uL 0 - β * tg_vstar ex_env β = v := by
    rw [huL0, hvs]
    field_simp
    ring
  have he' : (1 - β) * tg_vstar ex_env β - ex_env.uL 0 = 1 / (8 * β) := by
    rw [huL0, hvs]
    field_simp
    ring
  obtain ⟨hs, hL, hS⟩ := gr_frontier_policy ex_env hβ0 hβ1 hvdom hy (by rw [he0]; exact hv.1.le)
  rw [he0, he'] at hs hL hS
  refine ⟨hs, hL, by rw [hS, hW, zero_sub], ?_, ?_, by linarith [hv.2]⟩
  · rw [gr_vL_cons]
    exact (gr_tsum_const hβ0.le hβ1 _).trans (by
      change (ex_uL 0 + 1 / (8 * β)) / (1 - β) = 1 / (8 * β)
      unfold ex_uL
      field_simp
      ring)
  · rw [gr_P_frontier ex_env hβ0 hβ1 hlt.le hvdom, hW, zero_sub]

/-- LS, Exercise 26.2, p. 1119. Assume, in region III (`v ∈ [v^N_L, v*_L]`, with `β > β_c`),
that the period-0 choice `(t, e, y)` of an optimal policy satisfies promise keeping
`v = u_L(t) + e + βy`, delivers `P(v) = u_S(t) − e + βP(y)`, has `e > 0`, and satisfies the
first-order conditions (26.3.28a) and (26.3.28c) with `μ_L > 0` and `μ_S = 0`. Then `θ = 1`;
(26.3.28a) fails at `t = 0` (because `u_W'(0) = 0 < u_L'(0)`), so `t > 0`, and then
`v + P(v) = u_W(t) + β(y + P(y)) < W` — but `P(v) = W − v` in region III. Contradiction. -/
theorem exercise_26_2 (E : TGEnv) {β v t e y θ μL μS dS dL dS0 dL0 : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hβc : tg_vstar E β ≤ tg_vss E β)
    (hv : v ∈ Icc (tg_vNL E β) (tg_vstar E β)) (ht : t ∈ Icc 0 E.τ) (he : 0 < e)
    (hy : y ∈ Icc (tg_vNL E β) (gr_vmax E β)) (hpk : v = E.uL t + e + β * y)
    (hval : gr_P E β v = E.uS t - e + β * gr_P E β y)
    (hdS : HasDerivAt E.uS dS t) (hdL : HasDerivAt E.uL dL t)
    (hdS0 : HasDerivAt E.uS dS0 0) (hdL0 : HasDerivAt E.uL dL0 0)
    (hW0 : dS0 + dL0 = 0) (hL0 : 0 < dL0)
    (h28a : dS + (θ + μL) * dL ≤ 0) (h28c : 0 < e → -1 + θ - μS = 0) (hμL : 0 < μL) (hμS : μS = 0) :
    False := by
  have hθ : θ = 1 := by linarith [h28c he]
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hdS hdL
      have e1 := hdS.unique hdS0
      have e2 := hdL.unique hdL0
      rw [e1, e2, hθ] at h28a
      nlinarith
    · exact h
  have hvdom : v ∈ Icc (tg_vNL E β) (tg_vss E β) := ⟨hv.1, hv.2.trans hβc⟩
  have hPv := gr_P_frontier E hβ0 hβ1 hβc hvdom
  have hPy : gr_P E β y ≤ tg_W E β - y := by
    rw [gr_P_eq E hβ0 hβ1 hβc hy]
    have hc : gr_c E β y ≤ E.uL E.tN := by
      unfold gr_c
      rw [gr_key E hβ1]
      have := hy.2
      unfold gr_vmax tg_DL at this
      linarith
    obtain ⟨t', ht', _, hg⟩ := gr_g_attained E hc
    rw [hg]
    have := E.uW_antitoneOn ⟨le_rfl, E.tN_pos.le.trans E.tN_le⟩ ht' ht'.1
    linarith [gr_W_rec E hβ1]
  have hlt := E.uW_lt t ⟨htpos, ht.2⟩
  have hWr := gr_W_rec E hβ1
  nlinarith [mul_le_mul_of_nonneg_left hPy hβ0.le]

end LS.InternationalTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Atkeson's lending model: technology, autarky and full insurance

Ljungqvist and Sargent (LS), §26.2–§26.2.2, pp. 1084–1088.

* `AtkEnv n`: outputs `Y₁ < ⋯ < Yₙ` (nonnegative), densities `g₀, g₁ > 0` with a monotone
  likelihood ratio `g₀/g₁`, the mixing weight `λ(I) ∈ [0, 1]` (continuous, nondecreasing, concave),
  utility `u` (continuous, strictly increasing, concave on `c ≥ 0`), `δ ∈ (0, 1)`, `M > 0`. A
  concrete instance: `am_toyEnv`.
* (26.2.2)–(26.2.3): the mixture `g(Y, I)` and `g_I = λ'(I)(g₀ − g₁)` (`am_g`, `eq_26_2_3`).
* (26.2.4): a monotone likelihood ratio implies `Σ Yᵢ(g₀(Yᵢ) − g₁(Yᵢ)) > 0` (`eq_26_2_4`).
* The score `g_I/g` is nondecreasing in `i`, negative exactly where `g₀ < g₁`, and takes both signs
  (`am_score_mono`, `am_score_neg_iff`, `am_score_signs`) — the property used after (26.2.18).
* Autarky (26.2.5)–(26.2.6): the value function exists (a contraction on the vector of values
  at the output levels, then one more maximisation), satisfies its Bellman equation with an
  attained maximum (`eq_26_2_5`), is strictly increasing (`am_U_strictMono`), and the investment
  first-order condition (26.2.6) holds (`eq_26_2_6`).
* Full insurance (26.2.7)–(26.2.13): Arrow prices and the risk-free rate (`eq_26_2_7`); investment
  separation (26.2.8)–(26.2.9): the first-order condition (`eq_26_2_9`), its sufficiency
  (`am_PV_foc_sufficient`), uniqueness under strict concavity of `λ` (`am_PV_unique`) and its
  failure when `λ'` merely does not increase (`am_PV_not_unique`); the value
  `W(Q) = u((1 − δ)Q + max_I PV(I))` solves the full-insurance Bellman equation, with the
  constant-consumption solution `d(Y') = Y' − Q` (26.2.13) attaining it (`am_W_bellman`,
  `eq_26_2_13`), Benveniste–Scheinkman `W' = (1 − δ)u'` (`am_W_deriv`), and `U ≤ W`
  (`am_U_le_W`).

Departures: the book's "this condition uniquely determines `I`" needs `λ` strictly concave
(corrections); the full-insurance value is computed for the problem with investment chosen too,
which by separation is the book's (26.2.11).
-/

namespace LS.InternationalTrade

open Set Filter Topology

/-- The primitives of Atkeson's model (LS, pp. 1084–1085). -/
structure AtkEnv (n : ℕ) where
  /-- Output levels `Y₁ < ⋯ < Yₙ`. -/
  Y : Fin n → ℝ
  /-- The density favoured by investment. -/
  g0 : Fin n → ℝ
  /-- The other density. -/
  g1 : Fin n → ℝ
  /-- The weight `λ(I)` on `g₀`. -/
  lam : ℝ → ℝ
  /-- Period utility. -/
  u : ℝ → ℝ
  /-- The discount factor. -/
  δ : ℝ
  /-- The lender's endowment. -/
  M : ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1
  M_pos : 0 < M
  Y_nonneg : ∀ i, 0 ≤ Y i
  Y_strictMono : StrictMono Y
  g0_pos : ∀ i, 0 < g0 i
  g1_pos : ∀ i, 0 < g1 i
  g0_sum : ∑ i, g0 i = 1
  g1_sum : ∑ i, g1 i = 1
  mlrp : Monotone (fun i => g0 i / g1 i)
  lam_mem : ∀ I, lam I ∈ Icc (0 : ℝ) 1
  lam_cont : Continuous lam
  lam_mono : Monotone lam
  lam_concave : ConcaveOn ℝ (Ici 0) lam
  u_cont : ContinuousOn u (Ici 0)
  u_strictMono : StrictMonoOn u (Ici 0)
  u_concave : ConcaveOn ℝ (Ici 0) u

variable {n : ℕ}

/-- LS, (26.2.2), p. 1085: `g(Y, I) = λ(I)g₀(Y) + [1 − λ(I)]g₁(Y)`. -/
noncomputable def am_g (A : AtkEnv n) (I : ℝ) (i : Fin n) : ℝ :=
  A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i

/-- `g(Y, I) > 0`: no output level reveals the investment. -/
theorem am_g_pos (A : AtkEnv n) (I : ℝ) (i : Fin n) : 0 < am_g A I i := by
  unfold am_g
  have h := A.lam_mem I
  have h0 := A.g0_pos i
  have h1 := A.g1_pos i
  rcases eq_or_lt_of_le h.2 with he | hl
  · rw [he]
    linarith
  · have : 0 < 1 - A.lam I := by linarith
    have := mul_pos this h1
    nlinarith [mul_nonneg h.1 h0.le]

/-- `Σᵢ g(Yᵢ, I) = 1`. -/
theorem am_g_sum (A : AtkEnv n) (I : ℝ) : ∑ i, am_g A I i = 1 := by
  unfold am_g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.g0_sum, A.g1_sum]
  ring

/-- `Σᵢ xᵢ g(Yᵢ, I) = Σᵢ xᵢ g₁(Yᵢ) + λ(I) Σᵢ xᵢ(g₀(Yᵢ) − g₁(Yᵢ))`. -/
theorem am_sum_g (A : AtkEnv n) (x : Fin n → ℝ) (I : ℝ) :
    ∑ i, x i * am_g A I i = ∑ i, x i * A.g1 i + A.lam I * ∑ i, x i * (A.g0 i - A.g1 i) := by
  unfold am_g
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-- LS, (26.2.3), p. 1085: `g_I(Y, I) = λ'(I)[g₀(Y) − g₁(Y)]`. -/
theorem eq_26_2_3 (A : AtkEnv n) {I l : ℝ} (hl : HasDerivAt A.lam l I) (i : Fin n) :
    HasDerivAt (fun J => am_g A J i) (l * (A.g0 i - A.g1 i)) I := by
  unfold am_g
  have h := (hl.mul_const (A.g0 i)).add ((hl.const_sub 1).mul_const (A.g1 i))
  convert h using 1
  ring

/-- `Σ xᵢ g(Yᵢ, ·)` has derivative `λ'(I) Σ xᵢ(g₀ − g₁)`. -/
theorem am_sum_g_hasDerivAt (A : AtkEnv n) (x : Fin n → ℝ) {I l : ℝ}
    (hl : HasDerivAt A.lam l I) :
    HasDerivAt (fun J => ∑ i, x i * am_g A J i) (l * ∑ i, x i * (A.g0 i - A.g1 i)) I := by
  have h : (fun J => ∑ i, x i * am_g A J i) =
      fun J => ∑ i, x i * A.g1 i + A.lam J * ∑ i, x i * (A.g0 i - A.g1 i) := by
    funext J
    exact am_sum_g A x J
  rw [h]
  exact (hl.mul_const _).const_add _

/-- A sum `Σ hᵢ = 0` whose terms change sign once along an increasing `Y` has
`Σ Yᵢ hᵢ ≥ 0`, strictly if some `hᵢ ≠ 0`. -/
theorem am_single_crossing {Y h : Fin n → ℝ} (hY : StrictMono Y) (hsum : ∑ i, h i = 0)
    (hcross : ∀ i j, i ≤ j → 0 < h i → 0 ≤ h j) (hne : ∃ i, h i ≠ 0) :
    0 < ∑ i, Y i * h i := by
  classical
  -- some term is positive
  have hpos : ∃ k, 0 < h k := by
    by_contra hno
    push Not at hno
    obtain ⟨i, hi⟩ := hne
    have hlt : h i < 0 := lt_of_le_of_ne (hno i) hi
    have : ∑ j, h j < 0 := by
      have := Finset.sum_lt_sum (s := Finset.univ) (f := h) (g := fun _ => 0)
        (fun j _ => hno j) ⟨i, Finset.mem_univ _, hlt⟩
      simpa using this
    linarith
  -- the first index with a positive term
  let S := Finset.univ.filter (fun k => 0 < h k)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hpos
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  set k0 := S.min' hS with hk0
  have hk0S : 0 < h k0 := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hterm : ∀ i, 0 ≤ (Y i - Y k0) * h i := by
    intro i
    rcases le_or_gt k0 i with hi | hi
    · exact mul_nonneg (sub_nonneg.2 (hY.monotone hi)) (hcross k0 i hi hk0S)
    · have hhi : h i ≤ 0 := by
        by_contra hc
        have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hc⟩
        exact absurd (S.min'_le i hmem) (not_le.2 hi)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hY hi).le) hhi
  have hneg : ∃ i, h i < 0 := by
    by_contra hno
    push Not at hno
    have : 0 < ∑ j, h j :=
      Finset.sum_pos' (fun j _ => hno j) ⟨k0, Finset.mem_univ _, hk0S⟩
    linarith
  obtain ⟨i1, hi1⟩ := hneg
  have hi1lt : i1 < k0 := by
    by_contra hc
    exact absurd (hcross k0 i1 (not_lt.1 hc) hk0S) (not_le.2 hi1)
  have hstrict : 0 < (Y i1 - Y k0) * h i1 :=
    mul_pos_of_neg_of_neg (sub_neg.2 (hY hi1lt)) hi1
  have hrw : ∑ i, Y i * h i = ∑ i, (Y i - Y k0) * h i := by
    have : ∑ i, (Y i - Y k0) * h i = ∑ i, Y i * h i - Y k0 * ∑ i, h i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, hsum]
    ring
  rw [hrw]
  exact Finset.sum_pos' (fun i _ => hterm i) ⟨i1, Finset.mem_univ _, hstrict⟩

/-- LS, (26.2.4), p. 1085: with a monotone likelihood ratio `g₀/g₁` and `g₀ ≠ g₁`, investment
shifts the distribution toward higher returns: `Σᵢ Yᵢ[g₀(Yᵢ) − g₁(Yᵢ)] > 0`. -/
theorem eq_26_2_4 (A : AtkEnv n) (hne : A.g0 ≠ A.g1) :
    0 < ∑ i, A.Y i * (A.g0 i - A.g1 i) := by
  refine am_single_crossing A.Y_strictMono ?_ ?_ ?_
  · rw [Finset.sum_sub_distrib, A.g0_sum, A.g1_sum, sub_self]
  · intro i j hij hi
    have h1 : 1 < A.g0 i / A.g1 i := by
      rw [one_lt_div (A.g1_pos i)]
      linarith
    have h2 := A.mlrp hij
    simp only at h2
    have h3 : 1 ≤ A.g0 j / A.g1 j := by linarith
    rw [one_le_div (A.g1_pos j)] at h3
    linarith
  · by_contra h
    push Not at h
    exact hne (funext fun i => by linarith [h i])

/-- The score `g_I/g = λ'(g₀ − g₁)/g` of (26.2.18) at the level `l = λ'(I)`. -/
noncomputable def am_score (A : AtkEnv n) (l I : ℝ) (i : Fin n) : ℝ :=
  l * (A.g0 i - A.g1 i) / am_g A I i

/-- LS, p. 1092: for `λ' > 0` the score `g_I/g` is negative exactly at the outputs where
`g₀ < g₁`. -/
theorem am_score_neg_iff (A : AtkEnv n) {l : ℝ} (hl : 0 < l) (I : ℝ) (i : Fin n) :
    am_score A l I i < 0 ↔ A.g0 i < A.g1 i := by
  unfold am_score
  rw [div_neg_iff]
  have hg := am_g_pos A I i
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · by_contra hc
      push Not at hc
      have : 0 ≤ l * (A.g0 i - A.g1 i) := mul_nonneg hl.le (by linarith)
      linarith
  · intro h
    right
    exact ⟨mul_neg_of_pos_of_neg hl (by linarith), hg⟩

/-- LS, p. 1092: under the monotone likelihood ratio the score `g_I/g` is nondecreasing in the
output level: `g_I/g = λ'(r − 1)/(λr + 1 − λ)` with `r = g₀/g₁` nondecreasing. -/
theorem am_score_mono (A : AtkEnv n) {l : ℝ} (hl : 0 ≤ l) (I : ℝ) :
    Monotone (am_score A l I) := by
  intro i j hij
  have hr := A.mlrp hij
  simp only at hr
  have hlam := A.lam_mem I
  have gi := A.g1_pos i
  have gj := A.g1_pos j
  have ki := am_g_pos A I i
  have kj := am_g_pos A I j
  unfold am_score
  rw [div_le_div_iff₀ ki kj]
  rw [div_le_div_iff₀ gi gj] at hr
  unfold am_g
  -- `(g0ᵢ − g1ᵢ)(λg0ⱼ + (1−λ)g1ⱼ) ≤ (g0ⱼ − g1ⱼ)(λg0ᵢ + (1−λ)g1ᵢ)` reduces to `g0ᵢg1ⱼ ≤ g0ⱼg1ᵢ`
  have key : (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j) ≤
      (A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i) := by
    have : (A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i) -
        (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j) =
        A.g0 j * A.g1 i - A.g0 i * A.g1 j := by ring
    nlinarith
  calc l * (A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j)
      = l * ((A.g0 i - A.g1 i) * (A.lam I * A.g0 j + (1 - A.lam I) * A.g1 j)) := by ring
    _ ≤ l * ((A.g0 j - A.g1 j) * (A.lam I * A.g0 i + (1 - A.lam I) * A.g1 i)) :=
        mul_le_mul_of_nonneg_left key hl
    _ = _ := by ring

/-- LS, p. 1092: if `g₀ ≠ g₁` and `λ' > 0`, the score `g_I/g` is negative for some (low) and
positive for some (high) output level, and every negative one comes before every positive one. -/
theorem am_score_signs (A : AtkEnv n) (hne : A.g0 ≠ A.g1) {l : ℝ} (hl : 0 < l) (I : ℝ) :
    (∃ i, am_score A l I i < 0) ∧ (∃ j, 0 < am_score A l I j) ∧
      ∀ i j, am_score A l I i < 0 → 0 < am_score A l I j → i < j := by
  have hsum : ∑ i, (A.g0 i - A.g1 i) = 0 := by
    rw [Finset.sum_sub_distrib, A.g0_sum, A.g1_sum, sub_self]
  have hpos_iff : ∀ j, 0 < am_score A l I j ↔ A.g1 j < A.g0 j := by
    intro j
    unfold am_score
    rw [div_pos_iff_of_pos_right (am_g_pos A I j)]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have : l * (A.g0 j - A.g1 j) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)
      linarith
    · intro h
      exact mul_pos hl (by linarith)
  have hex : ∃ i, A.g0 i ≠ A.g1 i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have hneg : ∃ i, A.g0 i < A.g1 i := by
    by_contra h
    push Not at h
    have : 0 < ∑ i, (A.g0 i - A.g1 i) := Finset.sum_pos' (fun i _ => by linarith [h i])
      ⟨i0, Finset.mem_univ _, by
        rcases lt_or_gt_of_ne hi0 with h' | h'
        · linarith [h i0]
        · linarith⟩
    linarith
  have hposx : ∃ j, A.g1 j < A.g0 j := by
    by_contra h
    push Not at h
    have : ∑ i, (A.g0 i - A.g1 i) < 0 := by
      have := Finset.sum_lt_sum (s := Finset.univ) (f := fun i => A.g0 i - A.g1 i)
        (g := fun _ => 0) (fun i _ => by linarith [h i]) ⟨i0, Finset.mem_univ _, by
          rcases lt_or_gt_of_ne hi0 with h' | h'
          · linarith
          · linarith [h i0]⟩
      simpa using this
    linarith
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨j, hj⟩ := hposx
  refine ⟨⟨i, (am_score_neg_iff A hl I i).2 hi⟩, ⟨j, (hpos_iff j).2 hj⟩, fun a b ha hb => ?_⟩
  by_contra hc
  have := am_score_mono A hl.le I (not_lt.1 hc)
  linarith

/-! ### Autarky -/

/-- The right side of the autarky Bellman equation (26.2.5) with continuation values `kᵢ = U(Yᵢ)`:
`(1 − δ)u(Q − I) + δ Σᵢ kᵢ g(Yᵢ, I)`. -/
noncomputable def am_aobj (A : AtkEnv n) (k : Fin n → ℝ) (Q I : ℝ) : ℝ :=
  (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, k i * am_g A I i

/-- The autarky objective is continuous in `I ∈ [0, Q]`. -/
theorem am_aobj_cont (A : AtkEnv n) (k : Fin n → ℝ) (Q : ℝ) :
    ContinuousOn (am_aobj A k Q) (Icc 0 Q) := by
  have hu : ContinuousOn (fun I => A.u (Q - I)) (Icc 0 Q) :=
    A.u_cont.comp (continuousOn_const.sub continuousOn_id) (fun I hI => by
      simp only [mem_Ici]
      linarith [hI.2])
  have hg : Continuous (fun I => ∑ i, k i * am_g A I i) := by
    unfold am_g
    have := A.lam_cont
    fun_prop
  exact (continuousOn_const.mul hu).add (continuousOn_const.mul hg.continuousOn)

/-- A continuous function on `[0, Q]` attains its supremum there. -/
theorem am_sSup_attained {Q : ℝ} (hQ : 0 ≤ Q) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 Q)) :
    ∃ I ∈ Icc 0 Q, sSup (φ '' Icc 0 Q) = φ I ∧ ∀ J ∈ Icc 0 Q, φ J ≤ φ I := by
  obtain ⟨I, hI, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hQ⟩ hφ
  refine ⟨I, hI, ?_, fun J hJ => hmax hJ⟩
  refine IsGreatest.csSup_eq ⟨mem_image_of_mem _ hI, ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  exact hmax hJ

/-- The operator on the vector of autarky values at the output levels:
`Φ(k)ⱼ = max_{I ∈ [0, Yⱼ]} {(1 − δ)u(Yⱼ − I) + δ Σᵢ kᵢ g(Yᵢ, I)}`. -/
noncomputable def am_Phi (A : AtkEnv n) (k : Fin n → ℝ) (j : Fin n) : ℝ :=
  sSup (am_aobj A k (A.Y j) '' Icc 0 (A.Y j))

/-- `Φ` is a `δ`-contraction in the sup norm. -/
theorem am_Phi_contracting (A : AtkEnv n) :
    ContractingWith ⟨A.δ, A.δ_pos.le⟩ (am_Phi A) := by
  refine ⟨by
    change A.δ < 1
    exact A.δ_lt, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
  change dist (am_Phi A k) (am_Phi A k') ≤ A.δ * dist k k'
  have hd0 : 0 ≤ A.δ * dist k k' := mul_nonneg A.δ_pos.le dist_nonneg
  rw [dist_pi_le_iff hd0]
  intro j
  have hbound : ∀ (a b : Fin n → ℝ), dist a b ≤ dist k k' → ∀ I,
      am_aobj A a (A.Y j) I ≤ am_aobj A b (A.Y j) I + A.δ * dist k k' := by
    intro a b hab I
    unfold am_aobj
    have : ∑ i, a i * am_g A I i ≤ ∑ i, b i * am_g A I i + dist k k' := by
      have h1 : ∑ i, a i * am_g A I i - ∑ i, b i * am_g A I i =
          ∑ i, (a i - b i) * am_g A I i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : ∑ i, (a i - b i) * am_g A I i ≤ ∑ i, dist k k' * am_g A I i := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (am_g_pos A I i).le
        have := (dist_le_pi_dist a b i).trans hab
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans this
      rw [← Finset.mul_sum, am_g_sum, mul_one] at h2
      linarith
    nlinarith [A.δ_pos]
  have hY := A.Y_nonneg j
  obtain ⟨I1, hI1, hs1, hm1⟩ := am_sSup_attained hY (am_aobj_cont A k (A.Y j))
  obtain ⟨I2, hI2, hs2, hm2⟩ := am_sSup_attained hY (am_aobj_cont A k' (A.Y j))
  unfold am_Phi
  rw [hs1, hs2, Real.dist_eq, abs_le]
  constructor
  · have := hbound k' k (by rw [dist_comm]) I2
    have := hm1 I2 hI2
    linarith
  · have := hbound k k' le_rfl I1
    have := hm2 I1 hI1
    linarith

/-- The vector of autarky values `kᵢ = U(Yᵢ)`: the fixed point of `Φ`. -/
noncomputable def am_kstar (A : AtkEnv n) : Fin n → ℝ :=
  ContractingWith.fixedPoint (am_Phi A) (am_Phi_contracting A)

/-- The autarky value function `U(Q) = max_{I ∈ [0, Q]} (1 − δ)u(Q − I) + δ Σᵢ U(Yᵢ)g(Yᵢ, I)`. -/
noncomputable def am_U (A : AtkEnv n) (Q : ℝ) : ℝ := sSup (am_aobj A (am_kstar A) Q '' Icc 0 Q)

/-- The fixed point: `U(Yⱼ) = kⱼ`. -/
theorem am_U_Y (A : AtkEnv n) (j : Fin n) : am_U A (A.Y j) = am_kstar A j := by
  have h := (ContractingWith.fixedPoint_isFixedPt (f := am_Phi A) (am_Phi_contracting A))
  exact (congrFun h j)

/-- LS, (26.2.5), p. 1086: the autarky value function satisfies its Bellman equation
`U(Q) = max_{Q ≥ I ≥ 0} {(1 − δ)u(Q − I) + δ Σ U(Q')g(Q', I)}`, the maximum being attained. -/
theorem eq_26_2_5 (A : AtkEnv n) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∃ I ∈ Icc 0 Q, am_U A Q = (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i ∧
      ∀ J ∈ Icc 0 Q,
        (1 - A.δ) * A.u (Q - J) + A.δ * ∑ i, am_U A (A.Y i) * am_g A J i ≤ am_U A Q := by
  obtain ⟨I, hI, hs, hm⟩ := am_sSup_attained hQ (am_aobj_cont A (am_kstar A) Q)
  simp only [am_U_Y]
  refine ⟨I, hI, hs, fun J hJ => ?_⟩
  unfold am_U
  rw [hs]
  exact hm J hJ

/-- The autarky value is strictly increasing in the state `Q ≥ 0` (LS p. 1093: "U is
increasing"). -/
theorem am_U_strictMono (A : AtkEnv n) : StrictMonoOn (am_U A) (Ici 0) := by
  intro Q hQ Q' hQ' hlt
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hQ
  obtain ⟨_, _, _, hmax'⟩ := eq_26_2_5 A hQ'
  have hI' : I ∈ Icc 0 Q' := ⟨hI.1, hI.2.trans hlt.le⟩
  have h := hmax' I hI'
  have hu : A.u (Q - I) < A.u (Q' - I) :=
    A.u_strictMono (show (0 : ℝ) ≤ Q - I by linarith [hI.2]) (show (0 : ℝ) ≤ Q' - I by
      linarith [hI.2]) (by linarith)
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have := mul_lt_mul_of_pos_left hu h1
  linarith

/-- At a maximiser `x` of `φ` on `[x, x + ε)` the derivative is `≤ 0`. -/
theorem am_deriv_nonpos_of_right {φ : ℝ → ℝ} {x D ε : ℝ} (hε : 0 < ε) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Ioo x (x + ε), φ y ≤ φ x) : D ≤ 0 := by
  have ht : Tendsto (slope φ x) (𝓝[>] x) (𝓝 D) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : x < x + ε)] with y hy
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [hmax y hy]) (by linarith [hy.1])

/-- At a maximiser `x` of `φ` on `(x − ε, x]` the derivative is `≥ 0`. -/
theorem am_deriv_nonneg_of_left {φ : ℝ → ℝ} {x D ε : ℝ} (hε : 0 < ε) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Ioo (x - ε) x, φ y ≤ φ x) : 0 ≤ D := by
  have ht : Tendsto (slope φ x) (𝓝[<] x) (𝓝 D) :=
    hφ.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_lt hy))
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : x - ε < x)] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [hmax y hy]) (by linarith [hy.2])

/-- KKT conditions at a maximiser on `[0, Q]`: if `x ∈ [0, Q)` maximises `φ` on `[0, Q]` and
`φ'(x) = D`, then `D ≤ 0`, and `D = 0` if `x > 0`. -/
theorem am_kkt_of_max {φ : ℝ → ℝ} {x D Q : ℝ} (hx : x ∈ Ico 0 Q) (hφ : HasDerivAt φ D x)
    (hmax : ∀ y ∈ Icc 0 Q, φ y ≤ φ x) : D ≤ 0 ∧ (0 < x → D = 0) := by
  have hD : D ≤ 0 := am_deriv_nonpos_of_right (by linarith [hx.2] : 0 < Q - x) hφ
    (fun y hy => hmax y ⟨by linarith [hy.1, hx.1], by linarith [hy.2]⟩)
  refine ⟨hD, fun hpos => le_antisymm hD ?_⟩
  exact am_deriv_nonneg_of_left hpos hφ
    (fun y hy => hmax y ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩)

/-- LS, (26.2.6), p. 1086: at the optimal autarky investment `I ∈ [0, Q)` (consumption positive),
`−(1 − δ)u'(Q − I) + δ Σ U(Q')g_I(Q', I) ≤ 0`, with equality if `I > 0`. -/
theorem eq_26_2_6 (A : AtkEnv n) {Q I u' l : ℝ} (hI : I ∈ Ico 0 Q)
    (hmax : ∀ J ∈ Icc 0 Q, (1 - A.δ) * A.u (Q - J) + A.δ * ∑ i, am_U A (A.Y i) * am_g A J i ≤
      (1 - A.δ) * A.u (Q - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i)
    (hu : HasDerivAt A.u u' (Q - I)) (hl : HasDerivAt A.lam l I) :
    -(1 - A.δ) * u' + A.δ * ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) ≤ 0 ∧
      (0 < I → -(1 - A.δ) * u' + A.δ * ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) = 0) := by
  have hc : HasDerivAt (fun J => A.u (Q - J)) (u' * (-1)) I := by
    exact hu.comp I ((hasDerivAt_id' I).const_sub Q)
  have hd := ((hc.const_mul (1 - A.δ)).add
    ((am_sum_g_hasDerivAt A (fun i => am_U A (A.Y i)) hl).const_mul A.δ))
  have hsum : ∑ i, am_U A (A.Y i) * (l * (A.g0 i - A.g1 i)) =
      l * ∑ i, am_U A (A.Y i) * (A.g0 i - A.g1 i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [hsum]
  have key := am_kkt_of_max hI hd hmax
  constructor
  · linarith [key.1]
  · intro hpos
    linarith [key.2 hpos]

/-! ### Full insurance -/

/-- LS, (26.2.7), p. 1086: Arrow prices `q(Y', I) = δg(Y', I)`; their sum is `δ`, i.e. the gross
risk-free rate is `δ⁻¹` (p. 1087). -/
theorem eq_26_2_7 (A : AtkEnv n) (I : ℝ) : ∑ i, A.δ * am_g A I i = A.δ := by
  rw [← Finset.mul_sum, am_g_sum, mul_one]

/-- The present value of the project (26.2.8) at Arrow prices: `−I + δ Σ Y' g(Y', I)`. -/
noncomputable def am_PV (A : AtkEnv n) (I : ℝ) : ℝ := -I + A.δ * ∑ i, A.Y i * am_g A I i

/-- LS, (26.2.9), p. 1087: at an optimal investment, `λ'(I) Σ Y'[g₀ − g₁] ≤ δ⁻¹`, with equality
if `I > 0`. -/
theorem eq_26_2_9 (A : AtkEnv n) {I l : ℝ} (hI : 0 ≤ I) (hl : HasDerivAt A.lam l I)
    (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I) :
    l * ∑ i, A.Y i * (A.g0 i - A.g1 i) ≤ A.δ⁻¹ ∧
      (0 < I → l * ∑ i, A.Y i * (A.g0 i - A.g1 i) = A.δ⁻¹) := by
  have hd : HasDerivAt (am_PV A) (-1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i))) I :=
    ((hasDerivAt_id' I).neg).add ((am_sum_g_hasDerivAt A A.Y hl).const_mul A.δ)
  have key := am_kkt_of_max (Q := I + 1) ⟨hI, by linarith⟩ hd (fun J hJ => hmax J hJ.1)
  have hδ := A.δ_pos
  have hinv : A.δ * A.δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  constructor
  · have := key.1
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hδ
    linarith
  · intro hpos
    have := key.2 hpos
    have h2 : A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) = A.δ * A.δ⁻¹ := by linarith
    exact mul_left_cancel₀ hδ.ne' h2

/-- `PV(I) = −I + δ Σ Y g₁ + δλ(I) Σ Y(g₀ − g₁)`. -/
theorem am_PV_eq (A : AtkEnv n) (I : ℝ) :
    am_PV A I = -I + A.δ * ∑ i, A.Y i * A.g1 i +
      A.δ * A.lam I * ∑ i, A.Y i * (A.g0 i - A.g1 i) := by
  unfold am_PV
  rw [am_sum_g]
  ring

/-- The project value is concave in `I ≥ 0` (`λ` concave and (26.2.4)). -/
theorem am_PV_concave (A : AtkEnv n) (hne : A.g0 ≠ A.g1) : ConcaveOn ℝ (Ici 0) (am_PV A) := by
  have hm := eq_26_2_4 A hne
  have h : am_PV A = fun I => (-I + A.δ * ∑ i, A.Y i * A.g1 i) +
      (A.δ * ∑ i, A.Y i * (A.g0 i - A.g1 i)) • A.lam I := by
    funext I
    rw [am_PV_eq, smul_eq_mul]
    ring
  rw [h]
  have hc : ConcaveOn ℝ (Ici 0) (fun I : ℝ => -I + A.δ * ∑ i, A.Y i * A.g1 i) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have hb : b = 1 - a := by linarith
    subst hb
    linarith
  exact hc.add (A.lam_concave.smul (mul_pos A.δ_pos hm).le)

/-- A concave function lies below its tangent: `φ(y) ≤ φ(x) + φ'(x)(y − x)`. -/
theorem am_concave_tangent {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ) {x y D : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt φ D x) : φ y ≤ φ x + D * (y - x) := by
  rcases lt_trichotomy x y with h | h | h
  · have := hφ.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · rw [h]
    simp
  · have := hφ.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- LS, p. 1087: with `λ` concave, the first-order condition (26.2.9) is also sufficient: an `I ≥ 0`
satisfying it maximises the project value. -/
theorem am_PV_foc_sufficient (A : AtkEnv n) (hne : A.g0 ≠ A.g1) {I l : ℝ} (hI : 0 ≤ I)
    (hl : HasDerivAt A.lam l I) (hfoc : l * ∑ i, A.Y i * (A.g0 i - A.g1 i) ≤ A.δ⁻¹)
    (hfoc' : 0 < I → l * ∑ i, A.Y i * (A.g0 i - A.g1 i) = A.δ⁻¹) :
    ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I := by
  intro J hJ
  have hd : HasDerivAt (am_PV A) (-1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i))) I :=
    ((hasDerivAt_id' I).neg).add ((am_sum_g_hasDerivAt A A.Y hl).const_mul A.δ)
  have ht := am_concave_tangent (am_PV_concave A hne) (mem_Ici.2 hI) (mem_Ici.2 hJ) hd
  have hδ := A.δ_pos
  have hinv : A.δ * A.δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
  rcases eq_or_lt_of_le hI with h0 | hpos
  · have hD : -1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_left hfoc hδ.le
      linarith
    rw [← h0] at ht ⊢
    nlinarith
  · have hD : -1 + A.δ * (l * ∑ i, A.Y i * (A.g0 i - A.g1 i)) = 0 := by
      rw [hfoc' hpos, hinv]
      ring
    rw [hD] at ht
    linarith

/-- LS, p. 1087 (corrected): if `λ` is strictly concave, the optimal investment is unique. -/
theorem am_PV_unique (A : AtkEnv n) (hne : A.g0 ≠ A.g1) (hsc : StrictConcaveOn ℝ (Ici 0) A.lam)
    {I I' : ℝ} (hI : 0 ≤ I) (hI' : 0 ≤ I') (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I)
    (hmax' : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A I') : I = I' := by
  by_contra hne'
  have hm := eq_26_2_4 A hne
  have hs := hsc.2 (mem_Ici.2 hI) (mem_Ici.2 hI') hne' (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hs
  have hmid : 0 ≤ 1 / 2 * I + 1 / 2 * I' := by positivity
  have h1 := hmax _ hmid
  have h2 := hmax' I hI
  rw [am_PV_eq, am_PV_eq] at h1
  rw [am_PV_eq, am_PV_eq] at h2
  have hc := mul_pos A.δ_pos hm
  have := mul_lt_mul_of_pos_left hs hc
  nlinarith

/-- The `λ` of the counterexample `am_PV_not_unique`: `I/4` on `[0, 1]`, then `1/2 − 1/(4I)`. -/
noncomputable def am_lamC (I : ℝ) : ℝ := if I ≤ 1 then I / 4 else 1 / 2 - 1 / (4 * I)

/-- LS, p. 1087: "This condition uniquely determines the investment level" fails when `λ'` is only
nonincreasing (`λ'' ≤ 0`). For `λ = am_lamC`, which is continuously differentiable with
`λ' > 0` nonincreasing on `I > 0` and `0 ≤ λ ≤ 1/2`, if `δ Σ Y(g₀ − g₁) = 4` and
`Σ Y g₁ = 0` the project value `−I + δ Σ Y g(Y, I)` equals `0` on all of `[0, 1]` and is `≤ 0`
for every `I ≥ 0`: every `I ∈ [0, 1]` is optimal. -/
theorem am_PV_not_unique {m0 m1 δ : ℝ} (hm : δ * (m0 - m1) = 4) (hm1 : m1 = 0) :
    (∀ I, 0 < I → HasDerivAt am_lamC (if I ≤ 1 then 1 / 4 else 1 / (4 * I ^ 2)) I) ∧
      (∀ I, 0 < I → 0 < (if I ≤ 1 then (1 : ℝ) / 4 else 1 / (4 * I ^ 2))) ∧
      AntitoneOn (fun I : ℝ => if I ≤ 1 then (1 : ℝ) / 4 else 1 / (4 * I ^ 2)) (Ioi 0) ∧
      (∀ I, 0 ≤ I → am_lamC I ∈ Icc (0 : ℝ) (1 / 2)) ∧
      (∀ I ∈ Icc (0 : ℝ) 1, -I + δ * (m1 + am_lamC I * (m0 - m1)) = 0) ∧
      ∀ I, 0 ≤ I → -I + δ * (m1 + am_lamC I * (m0 - m1)) ≤ 0 := by
  subst hm1
  have hpv : ∀ I, -I + δ * (0 + am_lamC I * (m0 - 0)) = -I + 4 * am_lamC I := by
    intro I
    have : δ * (0 + am_lamC I * (m0 - 0)) = am_lamC I * (δ * (m0 - 0)) := by ring
    rw [this, hm]
    ring
  refine ⟨fun I hI => ?_, fun I hI => ?_, ?_, fun I hI => ?_, fun I hI => ?_, fun I hI => ?_⟩
  · -- derivative
    have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) I := by
      simpa using (hasDerivAt_id' I).div_const 4
    have hhyp : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => 1 / 2 - 1 / (4 * x))
        (1 / (4 * x ^ 2)) x := by
      intro x hx
      have h4 : HasDerivAt (fun x : ℝ => 4 * x) 4 x := by
        convert (hasDerivAt_id' x).const_mul (4 : ℝ) using 1
        ring
      have := (h4.inv (by positivity)).const_sub (1 / 2 : ℝ)
      convert this using 1
      · funext y
        simp [one_div]
      · field_simp
    rcases lt_trichotomy I 1 with h | h | h
    · simp only [h.le, ite_true]
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with x hx
      simp only [am_lamC, (mem_Iio.1 hx).le, ite_true]
    · subst h
      simp only [le_refl, ite_true]
      have hL : HasDerivWithinAt am_lamC (1 / 4) (Iic 1) 1 := by
        refine hlin.hasDerivWithinAt.congr (fun x hx => ?_) ?_
        · simp only [am_lamC, mem_Iic.1 hx, ite_true]
        · simp only [am_lamC, le_refl, ite_true]
      have hR : HasDerivWithinAt am_lamC (1 / 4) (Ici 1) 1 := by
        have h1 := (hhyp 1 one_pos).hasDerivWithinAt (s := Ici 1)
        norm_num at h1
        refine h1.congr (fun x hx => ?_) ?_
        · rcases eq_or_lt_of_le (mem_Ici.1 hx) with h' | h'
          · subst h'
            simp only [am_lamC, le_refl, ite_true]
            norm_num
          · simp only [am_lamC, not_le.2 h', ite_false]
            ring
        · simp only [am_lamC, le_refl, ite_true]
          norm_num
      have := hL.union hR
      rw [Iic_union_Ici] at this
      exact this.hasDerivAt univ_mem
    · simp only [not_le.2 h, ite_false]
      refine (hhyp I hI).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp only [am_lamC, not_le.2 (mem_Ioi.1 hx), ite_false]
  · split_ifs
    · norm_num
    · positivity
  · intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hxy hxy hx.le hy.le]
  · unfold am_lamC
    split_ifs with h
    · constructor <;> linarith
    · have h1 : 1 < I := lt_of_not_ge h
      have : 0 < 1 / (4 * I) := by positivity
      have : 1 / (4 * I) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      constructor <;> linarith
  · rw [hpv]
    simp only [am_lamC, hI.2, ite_true]
    ring
  · rw [hpv]
    unfold am_lamC
    split_ifs with h
    · linarith
    · have h1 : 1 < I := lt_of_not_ge h
      have hI0 : 0 < I := by linarith
      have key : -I + 4 * (1 / 2 - 1 / (4 * I)) = -((I - 1) ^ 2 / I) := by
        field_simp
        ring
      rw [key]
      have : 0 ≤ (I - 1) ^ 2 / I := by positivity
      linarith

/-- The largest project value `π* = sup_{I ≥ 0} PV(I)`. -/
noncomputable def am_piStar (A : AtkEnv n) : ℝ := sSup (am_PV A '' Ici 0)

/-- `PV` is bounded above by `δ Σ |Yᵢ|`. -/
theorem am_PV_bdd (A : AtkEnv n) : BddAbove (am_PV A '' Ici 0) := by
  refine ⟨A.δ * ∑ i, |A.Y i|, ?_⟩
  rintro _ ⟨I, hI, rfl⟩
  unfold am_PV
  have : ∑ i, A.Y i * am_g A I i ≤ ∑ i, |A.Y i| := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hg := am_g_pos A I i
    have hg1 : am_g A I i ≤ 1 := by
      have := am_g_sum A I
      calc am_g A I i ≤ ∑ j, am_g A I j :=
            Finset.single_le_sum (fun j _ => (am_g_pos A I j).le) (Finset.mem_univ i)
        _ = 1 := this
    calc A.Y i * am_g A I i ≤ |A.Y i| * am_g A I i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hg.le
      _ ≤ |A.Y i| * 1 := mul_le_mul_of_nonneg_left hg1 (abs_nonneg _)
      _ = |A.Y i| := mul_one _
  have := mul_le_mul_of_nonneg_left this A.δ_pos.le
  simp only [mem_Ici] at hI
  linarith

/-- `PV(I) ≤ π*` and `0 ≤ PV(0) ≤ π*`. -/
theorem am_PV_le_piStar (A : AtkEnv n) {I : ℝ} (hI : 0 ≤ I) : am_PV A I ≤ am_piStar A :=
  le_csSup (am_PV_bdd A) ⟨I, hI, rfl⟩

/-- `π* ≥ 0`. -/
theorem am_piStar_nonneg (A : AtkEnv n) : 0 ≤ am_piStar A := by
  refine le_trans ?_ (am_PV_le_piStar A le_rfl)
  unfold am_PV
  have : 0 ≤ ∑ i, A.Y i * am_g A 0 i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (A.Y_nonneg i) (am_g_pos A 0 i).le)
  have := mul_nonneg A.δ_pos.le this
  linarith

/-- The full-insurance value `W(Q) = u((1 − δ)Q + π*)` (LS p. 1117, item 2: "since `c` is
constant, `W(Q) = u[c(Q)]`"). -/
noncomputable def am_W (A : AtkEnv n) (Q : ℝ) : ℝ := A.u ((1 - A.δ) * Q + am_piStar A)

/-- `W` is nondecreasing on `Q ≥ 0`. -/
theorem am_W_mono (A : AtkEnv n) : MonotoneOn (am_W A) (Ici 0) := by
  intro Q hQ Q' hQ' hle
  unfold am_W
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hp := am_piStar_nonneg A
  simp only [mem_Ici] at hQ hQ'
  exact A.u_strictMono.monotoneOn (by simp only [mem_Ici]; positivity)
    (by simp only [mem_Ici]; positivity) (by nlinarith)

/-- LS, (26.2.10)–(26.2.11), p. 1087: the full-insurance Bellman inequality. For any investment
`I ≥ 0`, consumption `c ≥ 0` and Arrow-security issues `d(Y')` with `Y' − d(Y') ≥ 0` satisfying
the budget `c + I ≤ Q + Σ q(Y', I)d(Y')`, `(1 − δ)u(c) + δ Σ W(Y' − d(Y'))g(Y', I) ≤ W(Q)`. -/
theorem am_W_bellman (A : AtkEnv n) {Q I c : ℝ} {d : Fin n → ℝ} (hI : 0 ≤ I) (hc : 0 ≤ c)
    (hd : ∀ i, d i ≤ A.Y i) (hbud : c + I ≤ Q + ∑ i, A.δ * am_g A I i * d i) :
    (1 - A.δ) * A.u c + A.δ * ∑ i, am_W A (A.Y i - d i) * am_g A I i ≤ am_W A Q := by
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hp := am_piStar_nonneg A
  set x : Fin n → ℝ := fun i => (1 - A.δ) * (A.Y i - d i) + am_piStar A with hx
  have hxs : ∀ i, x i ∈ Ici (0 : ℝ) := by
    intro i
    simp only [hx, mem_Ici]
    have := hd i
    have : 0 ≤ A.Y i - d i := by linarith
    positivity
  -- Jensen over the output states
  have hJ := A.u_concave.le_map_sum (t := Finset.univ) (w := am_g A I) (p := x)
    (fun i _ => (am_g_pos A I i).le) (am_g_sum A I) (fun i _ => hxs i)
  simp only [smul_eq_mul] at hJ
  set xbar := ∑ i, am_g A I i * x i with hxbar
  have hxbar0 : 0 ≤ xbar :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (am_g_pos A I i).le (hxs i))
  -- Jensen over today and tomorrow
  have hJ2 := A.u_concave.2 (mem_Ici.2 hc) (mem_Ici.2 hxbar0) h1.le A.δ_pos.le
    (by ring : (1 - A.δ) + A.δ = 1)
  simp only [smul_eq_mul] at hJ2
  have hsum : ∑ i, am_W A (A.Y i - d i) * am_g A I i = ∑ i, am_g A I i * A.u (x i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold am_W
    ring
  rw [hsum]
  have step1 : (1 - A.δ) * A.u c + A.δ * ∑ i, am_g A I i * A.u (x i) ≤
      (1 - A.δ) * A.u c + A.δ * A.u xbar := by
    have := mul_le_mul_of_nonneg_left hJ A.δ_pos.le
    linarith
  refine step1.trans (hJ2.trans ?_)
  -- the aggregate is at most `(1 − δ)Q + π*`
  have hagg : (1 - A.δ) * c + A.δ * xbar ≤ (1 - A.δ) * Q + am_piStar A := by
    have hxb : xbar = (1 - A.δ) * (∑ i, am_g A I i * A.Y i - ∑ i, am_g A I i * d i) +
        am_piStar A := by
      rw [hxbar]
      simp only [hx]
      have : ∀ i, am_g A I i * ((1 - A.δ) * (A.Y i - d i) + am_piStar A) =
          (1 - A.δ) * (am_g A I i * A.Y i - am_g A I i * d i) + am_g A I i * am_piStar A := by
        intro i
        ring
      simp only [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, am_g_sum, one_mul,
        Finset.sum_sub_distrib]
    have hbud' : c ≤ Q - I + A.δ * ∑ i, am_g A I i * d i := by
      have : ∑ i, A.δ * am_g A I i * d i = A.δ * ∑ i, am_g A I i * d i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      linarith
    have hPV := am_PV_le_piStar A hI
    have hPVe : am_PV A I = -I + A.δ * ∑ i, am_g A I i * A.Y i := by
      unfold am_PV
      congr 2
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hxb]
    nlinarith [mul_le_mul_of_nonneg_left hbud' h1.le, A.δ_pos]
  have hpos : 0 ≤ (1 - A.δ) * c + A.δ * xbar := by
    have := A.δ_pos
    positivity
  have hQ : 0 ≤ (1 - A.δ) * Q + am_piStar A := le_trans hpos hagg
  exact A.u_strictMono.monotoneOn (mem_Ici.2 hpos) (mem_Ici.2 hQ) hagg

/-- LS, (26.2.13), p. 1088: if `I*` maximises the project value, the constant-consumption plan
`c = (1 − δ)Q + PV(I*)`, `d(Y') = Y' − Q` satisfies the budget (26.2.13a) with equality, keeps the
state `Q' = Q` and consumption `c' = c`, borrows the constant `Σ q d = δ(E[Y'] − Q)`, and attains
`W(Q)`. -/
theorem eq_26_2_13 (A : AtkEnv n) {Q Is : ℝ} (hIs : 0 ≤ Is)
    (hmax : ∀ J, 0 ≤ J → am_PV A J ≤ am_PV A Is) :
    (1 - A.δ) * Q + am_PV A Is + Is = Q + ∑ i, A.δ * am_g A Is i * (A.Y i - Q) ∧
      (∀ i, A.Y i - (A.Y i - Q) = Q) ∧
      ∑ i, A.δ * am_g A Is i * (A.Y i - Q) = A.δ * (∑ i, A.Y i * am_g A Is i - Q) ∧
      (1 - A.δ) * A.u ((1 - A.δ) * Q + am_PV A Is) +
          A.δ * ∑ i, am_W A (A.Y i - (A.Y i - Q)) * am_g A Is i = am_W A Q := by
  have hps : am_piStar A = am_PV A Is :=
    IsGreatest.csSup_eq ⟨⟨Is, hIs, rfl⟩, by rintro _ ⟨J, hJ, rfl⟩; exact hmax J hJ⟩
  have hsum : ∑ i, A.δ * am_g A Is i * (A.Y i - Q) = A.δ * (∑ i, A.Y i * am_g A Is i - Q) := by
    have : ∑ i, A.δ * am_g A Is i * (A.Y i - Q) =
        A.δ * ∑ i, A.Y i * am_g A Is i - A.δ * Q * ∑ i, am_g A Is i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, am_g_sum]
    ring
  refine ⟨?_, fun i => by ring, hsum, ?_⟩
  · rw [hsum]
    unfold am_PV
    ring
  · have : ∀ i, am_W A (A.Y i - (A.Y i - Q)) = am_W A Q := fun i => by
      rw [show A.Y i - (A.Y i - Q) = Q by ring]
    simp only [this]
    rw [← Finset.mul_sum, am_g_sum, mul_one]
    unfold am_W
    rw [hps]
    ring

/-- LS, p. 1088 (Benveniste–Scheinkman): `W'(Q) = (1 − δ)u'(c(Q))` with
`c(Q) = (1 − δ)Q + π*`; so the first-order condition `−W'(Y' − d(Y')) + (1 − δ)u'(c) = 0` gives
`u'(c') = u'(c)`. -/
theorem am_W_deriv (A : AtkEnv n) {Q u' : ℝ}
    (hu : HasDerivAt A.u u' ((1 - A.δ) * Q + am_piStar A)) :
    HasDerivAt (am_W A) ((1 - A.δ) * u') Q := by
  have h : HasDerivAt (fun x => (1 - A.δ) * x + am_piStar A) (1 - A.δ) Q := by
    simpa using ((hasDerivAt_id' Q).const_mul (1 - A.δ)).add_const (am_piStar A)
  have e : am_W A = A.u ∘ (fun x => (1 - A.δ) * x + am_piStar A) := rfl
  rw [e]
  exact (hu.comp Q h).congr_deriv (by ring)

/-- The vector of autarky values lies below `W` at the output levels. -/
theorem am_kstar_le_W (A : AtkEnv n) [NeZero n] (j : Fin n) : am_kstar A j ≤ am_W A (A.Y j) := by
  set k := am_kstar A
  set w : Fin n → ℝ := fun i => am_W A (A.Y i)
  obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image Finset.univ (fun i => k i - w i)
    Finset.univ_nonempty
  set m := k j0 - w j0
  have hkm : ∀ i, k i ≤ w i + m := fun i => by linarith [hj0 i (Finset.mem_univ i)]
  -- `k = Φ(k) ≤ w + δm`
  have hfix : ∀ i, k i = am_Phi A k i := fun i =>
    (congrFun (ContractingWith.fixedPoint_isFixedPt (f := am_Phi A) (am_Phi_contracting A)) i).symm
  have hle : ∀ i, am_Phi A k i ≤ w i + A.δ * m := by
    intro i
    obtain ⟨I, hI, hs, _⟩ := am_sSup_attained (A.Y_nonneg i) (am_aobj_cont A k (A.Y i))
    unfold am_Phi
    rw [hs]
    unfold am_aobj
    have hsk : ∑ l, k l * am_g A I l ≤ ∑ l, w l * am_g A I l + m := by
      have : ∑ l, k l * am_g A I l ≤ ∑ l, (w l + m) * am_g A I l :=
        Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (hkm l) (am_g_pos A I l).le)
      have h2 : ∑ l, (w l + m) * am_g A I l = ∑ l, w l * am_g A I l + m := by
        rw [show (fun l => (w l + m) * am_g A I l) = fun l => w l * am_g A I l + m * am_g A I l
          from funext fun l => by ring, Finset.sum_add_distrib, ← Finset.mul_sum, am_g_sum,
          mul_one]
      linarith
    have hb := am_W_bellman A (Q := A.Y i) (I := I) (c := A.Y i - I) (d := fun _ => 0) hI.1
      (by linarith [hI.2]) (fun l => A.Y_nonneg l) (by simp)
    simp only [sub_zero] at hb
    have := mul_le_mul_of_nonneg_left hsk A.δ_pos.le
    linarith
  have hm : m ≤ A.δ * m := by
    have := hle j0
    rw [← hfix j0] at this
    linarith
  have hm0 : m ≤ 0 := by nlinarith [A.δ_lt, A.δ_pos]
  linarith [hkm j]

/-- LS, p. 1088: the autarky value lies below the full-insurance value, `U(Q) ≤ W(Q)`. -/
theorem am_U_le_W (A : AtkEnv n) [NeZero n] {Q : ℝ} (hQ : 0 ≤ Q) : am_U A Q ≤ am_W A Q := by
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hQ
  rw [hval]
  have hb := am_W_bellman A (Q := Q) (I := I) (c := Q - I) (d := fun _ => 0) hI.1
    (by linarith [hI.2]) (fun l => A.Y_nonneg l) (by simp)
  simp only [sub_zero] at hb
  have hs : ∑ i, am_U A (A.Y i) * am_g A I i ≤ ∑ i, am_W A (A.Y i) * am_g A I i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
      (by rw [am_U_Y]; exact am_kstar_le_W A i) (am_g_pos A I i).le)
  have := mul_le_mul_of_nonneg_left hs A.δ_pos.le
  linarith

/-- A concrete Atkeson environment: two outputs `Y = (1, 2)`, `g₀ = (1/3, 2/3)`,
`g₁ = (2/3, 1/3)`, `λ(I) = min{max{I, 0}, 1}/2`, `u(c) = 1 + √c`, `δ = 9/10`, `M = 1`. -/
noncomputable def am_toyEnv : AtkEnv 2 where
  Y := ![1, 2]
  g0 := ![1 / 3, 2 / 3]
  g1 := ![2 / 3, 1 / 3]
  lam := fun I => min (max I 0) 1 / 2
  u := fun c => 1 + Real.sqrt c
  δ := 9 / 10
  M := 1
  δ_pos := by norm_num
  δ_lt := by norm_num
  M_pos := by norm_num
  Y_nonneg := fun i => by fin_cases i <;> norm_num
  Y_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  g0_pos := fun i => by fin_cases i <;> norm_num
  g1_pos := fun i => by fin_cases i <;> norm_num
  g0_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  g1_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  mlrp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    all_goals norm_num
  lam_mem := fun I => by
    constructor
    · have : 0 ≤ min (max I 0) 1 := le_min (le_max_right _ _) zero_le_one
      positivity
    · have : min (max I 0) 1 ≤ 1 := min_le_right _ _
      linarith
  lam_cont := by fun_prop
  lam_mono := fun a b hab => by
    have : min (max a 0) 1 ≤ min (max b 0) 1 := min_le_min_right _ (max_le_max_right _ hab)
    linarith
  lam_concave := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [mem_Ici] at hx hy
    simp only [smul_eq_mul]
    have hxy : 0 ≤ a * x + b * y := by positivity
    rw [max_eq_left hx, max_eq_left hy, max_eq_left hxy]
    have h1 : a * min x 1 + b * min y 1 ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    have h2 : a * min x 1 + b * min y 1 ≤ 1 := by
      have := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x 1) ha)
        (mul_le_mul_of_nonneg_left (min_le_right y 1) hb)
      linarith
    have := le_min h1 h2
    linarith
  u_cont := (continuous_const.add Real.continuous_sqrt).continuousOn
  u_strictMono := fun a ha b _ hab => add_lt_add_right (Real.sqrt_lt_sqrt ha hab) 1
  u_concave := (concaveOn_const 1 (convex_Ici 0)).add Real.strictConcaveOn_sqrt.concaveOn

end LS.InternationalTrade

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Atkeson's contract: the largest fixed point, the first-order approach and capital outflows

Ljungqvist and Sargent (LS), §26.2.3–§26.2.4 and Appendix A, pp. 1089–1094, 1117–1118.

* Largest fixed points of monotone operators (`ac_gfp`, `ac_iterate`): a monotone operator on the
  order interval `[L, B]` of functions with `L ≤ T L` and `T B ≤ B` has a largest fixed point,
  which is the largest `V ∈ [L, B]` with `V ≤ T V` (self-generation); iterating from `B` gives a
  decreasing sequence above it whose limit, if a fixed point, is it (Knaster–Tarski; no
  contraction is used).
* The contract operator (26.2.15): states `Q ≥ 0`; an action is an investment `I`, a loan `b`,
  repayments `d(Y')` and continuation values `w(Y')` chosen with `U(Y') ≤ w(Y') ≤ V(Y' − d(Y'))`
  (Atkeson's formulation with `U_d` as a choice, p. 1092); feasibility (26.2.15b), the lender's
  participation (26.2.15c), the borrower's participation (26.2.15d) and incentive compatibility
  (26.2.15e) (`ac_Feas`, `ac_T`). It is monotone and maps `[U, W]` into itself
  (`ac_T_mono`, `ac_T_ge_U`, `ac_T_le_W`).
* `ac_contract`: the optimal contract value `V*` exists, `U ≤ V* ≤ W`, it solves the Bellman
  equation (26.2.15), it is the largest such solution and the largest self-generating function,
  and iterations from `W` stay above it (LS pp. 1088–1090, 1117).
* The first-order approach (p. 1091, footnote 3, and (26.A.1)): for `u, λ` concave,
  incentive compatibility (26.2.15e) is *equivalent* to the first-order condition with
  complementary slackness (`ac_first_order_approach`); when `X = Σ w(g₀ − g₁) < 0`, `I = 0`
  (`ac_X_neg`). (26.2.16) makes repayments increase in investment (`eq_26_2_16`).
* (26.2.17)–(26.2.18): the derivative of the Lagrangian in `U_d(Yᵢ)` and the multiplier condition
  (`eq_26_2_18`); a negative left side forces `μ₃ > 0` and a binding participation constraint
  (`ac_mu3_pos`).
* (26.2.19)–(26.2.20) corrected: `V(Q) ≥ U(Q + b)` (`eq_26_2_20`); the printed version without
  the weight `1 − δ` is false (`ac_eq_26_2_20_printed_false`). Capital outflows under distress:
  where the participation constraint binds, `b' ≤ d(Yᵢ)` (`ac_capital_outflow`).
* Appendix A: the investment rule (26.A.2) corrected (`eq_26_A_2`), the printed one refuted
  (`ac_eq_26_A_2_printed_false`) and identified as the rule for `λ = (I(Yₙ + 2M))^{1/2}`
  (`ac_A_2_printed_lambda`); the first-order condition's inequality reversed
  (`ac_A_foc_printed_false`); `α₁ = α₂` removes the moral hazard (`ac_A_alpha_equal`), while
  `α₀ < α₁` gives the monotone likelihood ratio (`ac_A_alpha_mlrp`).

Departures. Repayments satisfy `d(Y') ≤ Y'` (the state `Q' = Y' − d(Y')` is nonnegative); the
contract's continuation values are chosen subject to `w ≤ V(Y' − d)` as in Atkeson's
formulation (26.2.17), which makes the operator monotone. That `V*` is the supremum over all
history-dependent contracts (the APS factorisation cited from Atkeson 1988, 1991) is not
formalised.
-/

namespace LS.InternationalTrade

open Set Filter Topology

/-! ### Largest fixed points -/

/-- Knaster–Tarski on an order interval of functions: if `T` is monotone on `[L, B]`, maps it into
itself, `L ≤ B`, then `T` has a fixed point `V* ∈ [L, B]` that is the largest `V ∈ [L, B]` with
`V ≤ T V` (in particular the largest fixed point there). -/
theorem ac_gfp {X : Type*} (T : (X → ℝ) → (X → ℝ)) {L B : X → ℝ} (hLB : L ≤ B)
    (hmaps : ∀ V, L ≤ V → V ≤ B → L ≤ T V ∧ T V ≤ B)
    (hmono : ∀ V V', L ≤ V → V ≤ V' → V' ≤ B → T V ≤ T V') :
    ∃ V, L ≤ V ∧ V ≤ B ∧ T V = V ∧ ∀ V', L ≤ V' → V' ≤ B → V' ≤ T V' → V' ≤ V := by
  have hF : Fact (L ≤ B) := ⟨hLB⟩
  let _ : CompleteLattice (Icc L B) := Set.Icc.completeLattice
  let f : Icc L B →o Icc L B :=
    ⟨fun V => ⟨T V.1, hmaps V.1 V.2.1 V.2.2⟩, fun V W h => hmono V.1 W.1 V.2.1 h W.2.2⟩
  refine ⟨(OrderHom.gfp f).1, (OrderHom.gfp f).2.1, (OrderHom.gfp f).2.2, ?_, ?_⟩
  · exact congrArg Subtype.val (OrderHom.map_gfp f)
  · intro V' hL' hB' hself
    have : (⟨V', hL', hB'⟩ : Icc L B) ≤ OrderHom.gfp f := OrderHom.le_gfp f hself
    exact this

/-- Iterating from the upper bound `B` (LS p. 1090: "begin from a large enough initial value
function"): `Tᵏ B` decreases, stays above every self-generating `V ∈ [L, B]` (so above the
largest fixed point), converges pointwise, and if its limit is a fixed point it is the largest
fixed point. -/
theorem ac_iterate {X : Type*} (T : (X → ℝ) → (X → ℝ)) {L B : X → ℝ} (hLB : L ≤ B)
    (hmaps : ∀ V, L ≤ V → V ≤ B → L ≤ T V ∧ T V ≤ B)
    (hmono : ∀ V V', L ≤ V → V ≤ V' → V' ≤ B → T V ≤ T V') {V : X → ℝ} (hVL : L ≤ V)
    (hVB : V ≤ B) (hVfix : T V = V)
    (hVgreat : ∀ V', L ≤ V' → V' ≤ B → V' ≤ T V' → V' ≤ V) :
    Antitone (fun k => T^[k] B) ∧ (∀ k, V ≤ T^[k] B) ∧
      (∀ x, Tendsto (fun k => T^[k] B x) atTop (𝓝 (⨅ k, T^[k] B x))) ∧
      (T (fun x => ⨅ k, T^[k] B x) = (fun x => ⨅ k, T^[k] B x) →
        (fun x => ⨅ k, T^[k] B x) = V) := by
  have hmem : ∀ k, L ≤ T^[k] B ∧ T^[k] B ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨hLB, le_rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih.1 ih.2
  have hstep : ∀ k, T (T^[k] B) ≤ T^[k] B := by
    intro k
    induction k with
    | zero => exact (hmaps B hLB le_rfl).2
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hmono _ _ (hmaps _ (hmem k).1 (hmem k).2).1 ih (hmem k).2
  have hanti : Antitone (fun k => T^[k] B) := antitone_nat_of_succ_le (fun k => by
    rw [Function.iterate_succ_apply']
    exact hstep k)
  have habove : ∀ k, V ≤ T^[k] B := by
    intro k
    induction k with
    | zero => exact hVB
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hVfix]
      exact hmono _ _ hVL ih (hmem k).2
  have hbdd : ∀ x, BddBelow (Set.range fun k => T^[k] B x) :=
    fun x => ⟨V x, by rintro _ ⟨k, rfl⟩; exact habove k x⟩
  have htend : ∀ x, Tendsto (fun k => T^[k] B x) atTop (𝓝 (⨅ k, T^[k] B x)) :=
    fun x => tendsto_atTop_ciInf (fun a b hab => hanti hab x) (hbdd x)
  refine ⟨hanti, habove, htend, fun hfix => ?_⟩
  have hge : V ≤ fun x => ⨅ k, T^[k] B x := fun x => le_ciInf (fun k => habove k x)
  have hle : (fun x => ⨅ k, T^[k] B x) ≤ B := fun x => (ciInf_le (hbdd x) 0).trans le_rfl
  exact le_antisymm (hVgreat _ (hVL.trans hge) hle hfix.ge) hge

/-! ### The contract operator -/

variable {n : ℕ}

/-- The state space `Q ≥ 0`. -/
abbrev ac_X : Type := ↥(Ici (0 : ℝ))

/-- The borrower's objective (26.2.15e) with resources `R = Q + b` and continuation values `w`:
`(1 − δ)u(R − I) + δ Σ w(Y') g(Y', I)`. -/
noncomputable def ac_bobj (A : AtkEnv n) (w : Fin n → ℝ) (R I : ℝ) : ℝ :=
  (1 - A.δ) * A.u (R - I) + A.δ * ∑ i, w i * am_g A I i

/-- An admissible contract action at state `Q` given the continuation value function `V`
(26.2.15b–e): `0 ≤ I ≤ Q + b` (so `c = Q + b − I ≥ 0`), `b ≤ M`, `−d ≤ M`,
`b ≤ δ Σ d g(·, I)` (26.2.15c), `U(Y') ≤ w(Y') ≤ V(Y' − d(Y'))` (26.2.15d), `d(Y') ≤ Y'`, and
`I` maximises the borrower's objective (26.2.15e). -/
def ac_Feas (A : AtkEnv n) (V : ac_X → ℝ) (Q : ac_X) (I b : ℝ) (d w : Fin n → ℝ) : Prop :=
  0 ≤ I ∧ I ≤ Q.1 + b ∧ b ≤ A.M ∧ (∀ i, -A.M ≤ d i) ∧ b ≤ A.δ * ∑ i, d i * am_g A I i ∧
    (∀ i, am_U A (A.Y i) ≤ w i) ∧
    (∃ hd : ∀ i, d i ≤ A.Y i, ∀ i, w i ≤ V ⟨A.Y i - d i, sub_nonneg.2 (hd i)⟩) ∧
    ∀ J ∈ Icc 0 (Q.1 + b), ac_bobj A w (Q.1 + b) J ≤ ac_bobj A w (Q.1 + b) I

/-- The values of admissible actions at `Q`. -/
def ac_S (A : AtkEnv n) (V : ac_X → ℝ) (Q : ac_X) : Set ℝ :=
  {x | ∃ I b d w, ac_Feas A V Q I b d w ∧ x = ac_bobj A w (Q.1 + b) I}

/-- The contract operator (26.2.15a): `(TV)(Q) = sup` of the admissible values. -/
noncomputable def ac_T (A : AtkEnv n) (V : ac_X → ℝ) : ac_X → ℝ := fun Q => sSup (ac_S A V Q)

/-- The autarky value on the state space. -/
noncomputable def ac_U (A : AtkEnv n) : ac_X → ℝ := fun Q => am_U A Q.1

/-- The full-insurance value on the state space. -/
noncomputable def ac_W (A : AtkEnv n) : ac_X → ℝ := fun Q => am_W A Q.1

/-- Autarky (`b = 0`, `d = 0`, `w = U(Y')`, autarky investment) is admissible for every
`V ≥ U`, with value `U(Q)`. -/
theorem ac_U_mem_S (A : AtkEnv n) {V : ac_X → ℝ} (hV : ac_U A ≤ V) (Q : ac_X) :
    am_U A Q.1 ∈ ac_S A V Q := by
  obtain ⟨I, hI, hval, hmax⟩ := eq_26_2_5 A Q.2
  refine ⟨I, 0, fun _ => 0, fun i => am_U A (A.Y i), ⟨hI.1, by simpa using hI.2, A.M_pos.le,
    fun i => by linarith [A.M_pos], by simp, fun i => le_rfl, ⟨fun i => A.Y_nonneg i,
    fun i => ?_⟩, fun J hJ => ?_⟩, ?_⟩
  · have := hV ⟨A.Y i - 0, sub_nonneg.2 (A.Y_nonneg i)⟩
    simpa [ac_U] using this
  · simp only [add_zero] at hJ ⊢
    unfold ac_bobj
    rw [← hval]
    exact hmax J hJ
  · unfold ac_bobj
    simp only [add_zero]
    exact hval

/-- Every admissible value under `V ≤ W` is at most `W(Q)` (full insurance relaxes all the
constraints): the full-insurance Bellman inequality `am_W_bellman`. -/
theorem ac_S_le_W (A : AtkEnv n) {V : ac_X → ℝ} (hV : V ≤ ac_W A) (Q : ac_X) :
    ∀ x ∈ ac_S A V Q, x ≤ am_W A Q.1 := by
  rintro x ⟨I, b, d, w, ⟨hI0, hIR, _, _, hlend, _, ⟨hd, hw⟩, _⟩, rfl⟩
  have hb := am_W_bellman A (Q := Q.1) (I := I) (c := Q.1 + b - I) (d := d) hI0
    (by linarith) hd (by
      have : ∑ i, A.δ * am_g A I i * d i = A.δ * ∑ i, d i * am_g A I i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [this]
      linarith)
  unfold ac_bobj
  have hs : ∑ i, w i * am_g A I i ≤ ∑ i, am_W A (A.Y i - d i) * am_g A I i := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ?_ (am_g_pos A I i).le)
    exact (hw i).trans (hV _)
  have := mul_le_mul_of_nonneg_left hs A.δ_pos.le
  linarith

/-- `T V ≥ U` for `U ≤ V ≤ W`. -/
theorem ac_T_ge_U (A : AtkEnv n) {V : ac_X → ℝ} (hU : ac_U A ≤ V) (hW : V ≤ ac_W A) :
    ac_U A ≤ ac_T A V :=
  fun Q => le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩ (ac_U_mem_S A hU Q)

/-- `T V ≤ W` for `U ≤ V ≤ W`. -/
theorem ac_T_le_W (A : AtkEnv n) {V : ac_X → ℝ} (hU : ac_U A ≤ V) (hW : V ≤ ac_W A) :
    ac_T A V ≤ ac_W A :=
  fun Q => csSup_le ⟨_, ac_U_mem_S A hU Q⟩ (ac_S_le_W A hW Q)

/-- The contract operator is monotone on `[U, W]`: a larger continuation value function allows
more continuation values (LS p. 1090). -/
theorem ac_T_mono (A : AtkEnv n) {V V' : ac_X → ℝ} (hU : ac_U A ≤ V) (hVV : V ≤ V')
    (hW : V' ≤ ac_W A) : ac_T A V ≤ ac_T A V' := by
  intro Q
  refine csSup_le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩ ⟨_, ac_U_mem_S A hU Q⟩ ?_
  rintro x ⟨I, b, d, w, ⟨h1, h2, h3, h4, h5, h6, ⟨hd, hw⟩, h8⟩, rfl⟩
  exact ⟨I, b, d, w, ⟨h1, h2, h3, h4, h5, h6, ⟨hd, fun i => (hw i).trans (hVV _)⟩, h8⟩, rfl⟩

/-- LS, §26.2.3, pp. 1088–1090, and Appendix A, p. 1117: the optimal contract value `V*` exists,
lies between autarky and full insurance (`U ≤ V* ≤ W`), satisfies the Bellman equation
(26.2.15), is the largest solution in `[U, W]` and the largest self-generating `V` there
(`V ≤ TV`), and the iterations `Tᵏ W` from the full-insurance value decrease and stay above it;
their limit, if a fixed point, is `V*`. -/
theorem ac_contract (A : AtkEnv n) [NeZero n] :
    ∃ Vs : ac_X → ℝ, ac_U A ≤ Vs ∧ Vs ≤ ac_W A ∧ ac_T A Vs = Vs ∧
      (∀ V, ac_U A ≤ V → V ≤ ac_W A → V ≤ ac_T A V → V ≤ Vs) ∧
      Antitone (fun k => (ac_T A)^[k] (ac_W A)) ∧ (∀ k, Vs ≤ (ac_T A)^[k] (ac_W A)) ∧
      ((ac_T A (fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) = fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) →
        (fun x => ⨅ k, (ac_T A)^[k] (ac_W A) x) = Vs) := by
  have hLB : ac_U A ≤ ac_W A := fun Q => am_U_le_W A Q.2
  have hmaps : ∀ V, ac_U A ≤ V → V ≤ ac_W A → ac_U A ≤ ac_T A V ∧ ac_T A V ≤ ac_W A :=
    fun V h1 h2 => ⟨ac_T_ge_U A h1 h2, ac_T_le_W A h1 h2⟩
  have hmono : ∀ V V', ac_U A ≤ V → V ≤ V' → V' ≤ ac_W A → ac_T A V ≤ ac_T A V' :=
    fun V V' h1 h2 h3 => ac_T_mono A h1 h2 h3
  obtain ⟨Vs, h1, h2, h3, h4⟩ := ac_gfp (ac_T A) hLB hmaps hmono
  obtain ⟨i1, i2, _, i4⟩ := ac_iterate (ac_T A) hLB hmaps hmono h1 h2 h3 h4
  exact ⟨Vs, h1, h2, h3, h4, i1, i2, i4⟩

/-! ### The first-order approach -/

/-- LS, (26.2.16), p. 1091: if `Σ dᵢ[g₀(Yᵢ) − g₁(Yᵢ)] ≥ 0` and `λ' ≥ 0`, the expected repayment
`Σ dᵢ g(Yᵢ, I)` is nondecreasing in investment: its derivative is `λ'(I) Σ dᵢ(g₀ − g₁) ≥ 0`. -/
theorem eq_26_2_16 (A : AtkEnv n) (d : Fin n → ℝ) {I l : ℝ} (hl : HasDerivAt A.lam l I)
    (hl0 : 0 ≤ l) (h16 : 0 ≤ ∑ i, d i * (A.g0 i - A.g1 i)) :
    HasDerivAt (fun J => ∑ i, d i * am_g A J i) (l * ∑ i, d i * (A.g0 i - A.g1 i)) I ∧
      0 ≤ l * ∑ i, d i * (A.g0 i - A.g1 i) :=
  ⟨am_sum_g_hasDerivAt A d hl, mul_nonneg hl0 h16⟩

/-- The derivative of the borrower's objective:
`−(1 − δ)u'(R − I) + δλ'(I) Σ w(g₀ − g₁)`, the left side of the first-order condition on
p. 1091 and in Appendix A. -/
theorem ac_bobj_hasDerivAt (A : AtkEnv n) (w : Fin n → ℝ) {R I u' l : ℝ}
    (hu : HasDerivAt A.u u' (R - I)) (hl : HasDerivAt A.lam l I) :
    HasDerivAt (ac_bobj A w R)
      (-(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i))) I := by
  have hc : HasDerivAt (fun J => A.u (R - J)) (u' * (-1)) I :=
    hu.comp I ((hasDerivAt_id' I).const_sub R)
  have := (hc.const_mul (1 - A.δ)).add ((am_sum_g_hasDerivAt A w hl).const_mul A.δ)
  exact this.congr_deriv (by ring)

/-- **The first-order approach** (LS p. 1091 and footnote 3; Appendix A, step 1). With `u` and `λ`
concave (and `λ` nondecreasing, `u' > 0`), the borrower's incentive constraint (26.2.15e) at an
investment `I ∈ [0, R)` (positive consumption) is *equivalent* to the first-order condition
`−(1 − δ)u'(R − I) + δλ'(I)X ≤ 0, = 0 if I > 0`, where `X = Σ w(g₀ − g₁)` as in (26.A.1). For
`X ≥ 0` the objective is concave; for `X < 0` it is nonincreasing and only `I = 0` qualifies. No
separate validity condition (Rogerson 1985b) is needed. -/
theorem ac_first_order_approach (A : AtkEnv n) (w : Fin n → ℝ) {R I u' l : ℝ}
    (hI : I ∈ Ico 0 R) (hu : HasDerivAt A.u u' (R - I)) (hu' : 0 < u')
    (hl : HasDerivAt A.lam l I) (hl0 : 0 ≤ l) :
    (∀ J ∈ Icc 0 R, ac_bobj A w R J ≤ ac_bobj A w R I) ↔
      (-(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i)) ≤ 0 ∧
        (0 < I → -(1 - A.δ) * u' + A.δ * (l * ∑ i, w i * (A.g0 i - A.g1 i)) = 0)) := by
  have hd := ac_bobj_hasDerivAt A w hu hl
  set X := ∑ i, w i * (A.g0 i - A.g1 i) with hX
  set D := -(1 - A.δ) * u' + A.δ * (l * X) with hD
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  constructor
  · exact fun hmax => am_kkt_of_max hI hd hmax
  · rintro ⟨hD0, hDI⟩ J hJ
    have hsplit : ∀ K, ac_bobj A w R K =
        (1 - A.δ) * A.u (R - K) + A.δ * ∑ i, w i * A.g1 i + A.δ * A.lam K * X := by
      intro K
      unfold ac_bobj
      rw [am_sum_g A w K]
      ring
    rcases le_or_gt 0 X with hX0 | hXn
    · -- concave objective
      have hconc : ConcaveOn ℝ (Icc 0 R) (ac_bobj A w R) := by
        refine ⟨convex_Icc 0 R, fun x hx y hy a b ha hb hab => ?_⟩
        simp only [smul_eq_mul]
        rw [hsplit, hsplit, hsplit]
        have hRx : R - x ∈ Ici (0 : ℝ) := by
          simp only [mem_Ici]
          linarith [hx.2]
        have hRy : R - y ∈ Ici (0 : ℝ) := by
          simp only [mem_Ici]
          linarith [hy.2]
        have hux := A.u_concave.2 hRx hRy ha hb hab
        have hlx := A.lam_concave.2 (show x ∈ Ici (0 : ℝ) from hx.1)
          (show y ∈ Ici (0 : ℝ) from hy.1) ha hb hab
        simp only [smul_eq_mul] at hux hlx
        have hR : a * (R - x) + b * (R - y) = R - (a * x + b * y) := by
          have : b = 1 - a := by linarith
          subst this
          ring
        rw [hR] at hux
        have hb' : b = 1 - a := by linarith
        subst hb'
        nlinarith [mul_le_mul_of_nonneg_left hux h1.le,
          mul_le_mul_of_nonneg_left hlx (mul_nonneg A.δ_pos.le hX0)]
      have ht := am_concave_tangent hconc ⟨hI.1, hI.2.le⟩ hJ hd
      rcases eq_or_lt_of_le hI.1 with h0 | hpos
      · rw [← h0] at ht ⊢
        nlinarith [hJ.1]
      · rw [hDI hpos] at ht
        linarith
    · -- `X < 0`: the objective is nonincreasing, so only `I = 0` satisfies the condition
      have hI0 : I = 0 := by
        rcases eq_or_lt_of_le hI.1 with h0 | hpos
        · exact h0.symm
        · exfalso
          have := hDI hpos
          have : A.δ * (l * X) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos A.δ_pos.le (mul_nonpos_of_nonneg_of_nonpos hl0 hXn.le)
          nlinarith
      rw [hI0, hsplit, hsplit]
      have hRJ : R - J ∈ Ici (0 : ℝ) := by
        simp only [mem_Ici]
        linarith [hJ.2]
      have hR0 : R - 0 ∈ Ici (0 : ℝ) := by
        simp only [mem_Ici]
        linarith [hJ.1, hJ.2]
      have hu1 : A.u (R - J) ≤ A.u (R - 0) :=
        A.u_strictMono.monotoneOn hRJ hR0 (by linarith [hJ.1])
      have hl1 : A.lam 0 ≤ A.lam J := A.lam_mono hJ.1
      have := mul_le_mul_of_nonneg_left hu1 h1.le
      have := mul_le_mul_of_nonpos_right hl1 hXn.le
      nlinarith [A.δ_pos]

/-- LS, Appendix A, p. 1118: "when `X(d) < 0`, `I = 0`": with `X < 0`, `I = 0` maximises the
borrower's objective on `[0, R]`, and is its only maximiser. -/
theorem ac_X_neg (A : AtkEnv n) (w : Fin n → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∑ i, w i * (A.g0 i - A.g1 i) < 0) :
    (∀ J ∈ Icc 0 R, ac_bobj A w R J ≤ ac_bobj A w R 0) ∧
      ∀ J ∈ Ioc 0 R, ac_bobj A w R J < ac_bobj A w R 0 := by
  have h1 : 0 < 1 - A.δ := by linarith [A.δ_lt]
  have hsplit : ∀ K, ac_bobj A w R K = (1 - A.δ) * A.u (R - K) + A.δ * ∑ i, w i * A.g1 i +
      A.δ * A.lam K * ∑ i, w i * (A.g0 i - A.g1 i) := by
    intro K
    unfold ac_bobj
    rw [am_sum_g A w K]
    ring
  have key : ∀ J ∈ Icc 0 R, A.δ * A.lam J * ∑ i, w i * (A.g0 i - A.g1 i) ≤
      A.δ * A.lam 0 * ∑ i, w i * (A.g0 i - A.g1 i) := by
    intro J hJ
    have hl1 : A.lam 0 ≤ A.lam J := A.lam_mono hJ.1
    have := mul_le_mul_of_nonpos_right hl1 hX.le
    nlinarith [A.δ_pos]
  have hR0 : R - 0 ∈ Ici (0 : ℝ) := by
    simp only [mem_Ici]
    linarith
  refine ⟨fun J hJ => ?_, fun J hJ => ?_⟩
  · rw [hsplit, hsplit]
    have hRJ : R - J ∈ Ici (0 : ℝ) := by
      simp only [mem_Ici]
      linarith [hJ.2]
    have hu1 : A.u (R - J) ≤ A.u (R - 0) :=
      A.u_strictMono.monotoneOn hRJ hR0 (by linarith [hJ.1])
    have := mul_le_mul_of_nonneg_left hu1 h1.le
    linarith [key J hJ]
  · rw [hsplit, hsplit]
    have hRJ : R - J ∈ Ici (0 : ℝ) := by
      simp only [mem_Ici]
      linarith [hJ.2]
    have hu1 : A.u (R - J) < A.u (R - 0) :=
      A.u_strictMono hRJ hR0 (by linarith [hJ.1])
    have := mul_lt_mul_of_pos_left hu1 h1
    linarith [key J ⟨hJ.1.le, hJ.2⟩]

/-- LS, Appendix A, p. 1117 (inequality reversed): the printed first-order condition
`−(1 − δ)u' + δλ'X ≥ 0, = 0 if I > 0` fails at the optimum `I = 0` whenever `X < 0` (with
`u' > 0`, `λ' ≥ 0`): there the left side is negative. The correct sign is `≤ 0`, as in (26.2.6). -/
theorem ac_A_foc_printed_false {δ u' l X : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu' : 0 < u')
    (hl0 : 0 ≤ l) (hX : X < 0) :
    -(1 - δ) * u' + δ * (l * X) < 0 ∧ ¬ (0 ≤ -(1 - δ) * u' + δ * (l * X)) := by
  have : δ * (l * X) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hδ0.le (mul_nonpos_of_nonneg_of_nonpos hl0 hX.le)
  have h2 : 0 < (1 - δ) * u' := mul_pos (by linarith) hu'
  constructor <;> nlinarith

/-! ### The Lagrangian and binding participation -/

/-- The Lagrangian (26.2.17), LS p. 1092, as a function of the continuation values `U_d`. -/
noncomputable def ac_J (A : AtkEnv n) (c Q b I : ℝ) (d Ud Uaut Vc gI μ3 μ5 : Fin n → ℝ)
    (μ1 μ2 μ4 u'c : ℝ) : ℝ :=
  (1 - A.δ) * A.u c + A.δ * ∑ i, Ud i * am_g A I i + μ1 * (Q + b - c - I) +
    μ2 * (A.δ * ∑ i, d i * am_g A I i - b) +
    A.δ * ∑ i, μ3 i * am_g A I i * (Ud i - Uaut i) +
    μ4 * (-(1 - A.δ) * u'c + A.δ * ∑ i, Ud i * gI i) +
    A.δ * ∑ i, μ5 i * am_g A I i * (Vc i - Ud i)

/-- LS, (26.2.17)–(26.2.18), p. 1092: the derivative of the Lagrangian in `U_d(Yᵢ)` is
`δg + δμ₃g + μ₄δg_I − δμ₅g` (with `g = g(Yᵢ, I)`, `g_I = g_I(Yᵢ, I)`); setting it to zero gives
`1 + μ₄ g_I/g = μ₅(Yᵢ) − μ₃(Yᵢ)`. -/
theorem eq_26_2_18 (A : AtkEnv n) (c Q b I : ℝ) (d Ud Uaut Vc gI μ3 μ5 : Fin n → ℝ)
    (μ1 μ2 μ4 u'c : ℝ) (i : Fin n) :
    HasDerivAt (fun x => ac_J A c Q b I d (Function.update Ud i x) Uaut Vc gI μ3 μ5 μ1 μ2 μ4 u'c)
      (A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
        A.δ * μ5 i * am_g A I i) (Ud i) ∧
      (A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
          A.δ * μ5 i * am_g A I i = 0 ↔ 1 + μ4 * (gI i / am_g A I i) = μ5 i - μ3 i) := by
  classical
  have hsum : ∀ (f : Fin n → ℝ → ℝ) (c : ℝ), HasDerivAt (f i) c (Ud i) →
      HasDerivAt (fun x => ∑ j, f j (Function.update Ud i x j)) c (Ud i) := by
    intro f c hf
    have h : (fun x => ∑ j, f j (Function.update Ud i x j)) =
        fun x => f i x + ∑ j ∈ Finset.univ.erase i, f j (Ud j) := by
      funext x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl
        (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [h]
    exact hf.add_const _
  have hS1 := hsum (fun j y => y * am_g A I j) _ (hasDerivAt_mul_const (am_g A I i))
  have hS3 := hsum (fun j y => μ3 j * am_g A I j * (y - Uaut j)) _
    (((hasDerivAt_id' (Ud i)).sub_const (Uaut i)).const_mul (μ3 i * am_g A I i))
  have hS4 := hsum (fun j y => y * gI j) _ (hasDerivAt_mul_const (gI i))
  have hS5 := hsum (fun j y => μ5 j * am_g A I j * (Vc j - y)) _
    (((hasDerivAt_id' (Ud i)).const_sub (Vc i)).const_mul (μ5 i * am_g A I i))
  have hd := (((((((hasDerivAt_const (Ud i) ((1 - A.δ) * A.u c)).add (hS1.const_mul A.δ)).add
    (hasDerivAt_const (Ud i) (μ1 * (Q + b - c - I)))).add
    (hasDerivAt_const (Ud i) (μ2 * (A.δ * ∑ j, d j * am_g A I j - b)))).add
    (hS3.const_mul A.δ)).add
    (((hasDerivAt_const (Ud i) (-(1 - A.δ) * u'c)).add (hS4.const_mul A.δ)).const_mul μ4)).add
    (hS5.const_mul A.δ))
  have hg := am_g_pos A I i
  refine ⟨?_, ?_⟩
  · unfold ac_J
    exact hd.congr_deriv (by ring)
  · constructor
    · intro h
      field_simp
      nlinarith [A.δ_pos]
    · intro h
      have hdg : A.δ * am_g A I i ≠ 0 := (mul_pos A.δ_pos hg).ne'
      have : A.δ * am_g A I i * (1 + μ4 * (gI i / am_g A I i) - (μ5 i - μ3 i)) = 0 := by
        rw [h]
        ring
      have e : A.δ * am_g A I i + A.δ * μ3 i * am_g A I i + μ4 * A.δ * gI i -
          A.δ * μ5 i * am_g A I i =
          A.δ * am_g A I i * (1 + μ4 * (gI i / am_g A I i) - (μ5 i - μ3 i)) := by
        field_simp
        ring
      rw [e, this]

/-- LS, p. 1093: all multipliers are nonnegative, so when the left side of (26.2.18) is negative,
`μ₃(Yᵢ) > 0`; with complementary slackness `μ₃(Yᵢ)(U_d(Yᵢ) − U(Yᵢ)) = 0` the participation
constraint (26.2.15d) binds, `U_d(Yᵢ) = U(Yᵢ)`. -/
theorem ac_mu3_pos {μ3 μ4 μ5 s Ud Ua : ℝ} (hμ5 : 0 ≤ μ5) (h18 : 1 + μ4 * s = μ5 - μ3)
    (hneg : 1 + μ4 * s < 0) (hcs : μ3 * (Ud - Ua) = 0) : 0 < μ3 ∧ Ud = Ua := by
  have hμ3 : 0 < μ3 := by linarith
  refine ⟨hμ3, ?_⟩
  rcases mul_eq_zero.1 hcs with h | h
  · linarith
  · linarith

/-! ### Capital outflows -/

/-- LS, (26.2.19)–(26.2.20), p. 1093, corrected: for every admissible action at `Q` with loan
`b`, the borrower's value is at least the autarky value of the resources, `U(Q + b)`
(the weight `1 − δ` on `u(Q + b − I)` is needed for this to be `U(Q + b)`). Hence a fixed point
`V = TV` satisfies `V(Q) ≥ U(Q + b)`. -/
theorem eq_26_2_20 (A : AtkEnv n) {V : ac_X → ℝ} (hW : V ≤ ac_W A) (hfix : ac_T A V = V)
    {Q : ac_X} {I b : ℝ} {d w : Fin n → ℝ}
    (hf : ac_Feas A V Q I b d w) :
    am_U A (Q.1 + b) ≤ ac_bobj A w (Q.1 + b) I ∧ am_U A (Q.1 + b) ≤ V Q := by
  obtain ⟨hI0, hIR, _, _, _, hwU, _, hic⟩ := hf
  have hR : 0 ≤ Q.1 + b := le_trans hI0 hIR
  obtain ⟨J, hJ, hval, _⟩ := eq_26_2_5 A hR
  have h1 : am_U A (Q.1 + b) ≤ ac_bobj A w (Q.1 + b) J := by
    rw [hval]
    unfold ac_bobj
    have : ∑ i, am_U A (A.Y i) * am_g A J i ≤ ∑ i, w i * am_g A J i :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hwU i) (am_g_pos A J i).le)
    have := mul_le_mul_of_nonneg_left this A.δ_pos.le
    linarith
  have h2 := h1.trans (hic J hJ)
  refine ⟨h2, ?_⟩
  rw [← hfix]
  exact h2.trans (le_csSup ⟨am_W A Q.1, ac_S_le_W A hW Q⟩
    ⟨I, b, d, w, ⟨hI0, hIR, ‹_›, ‹_›, ‹_›, hwU, ‹_›, hic⟩, rfl⟩)

/-- LS, (26.2.20), p. 1093, as printed (without the weight `1 − δ`) is false: if `u > 0`, then
`max_I {u(R − I) + δ Σ U(Y')g(Y', I)} > U(R)`, so it is not `≡ U(R)`. The environment
`am_toyEnv` (`u = 1 + √·`) satisfies the hypothesis. -/
theorem ac_eq_26_2_20_printed_false (A : AtkEnv n) (hu : ∀ c, 0 ≤ c → 0 < A.u c) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ I ∈ Icc 0 R, am_U A R < A.u (R - I) + A.δ * ∑ i, am_U A (A.Y i) * am_g A I i := by
  obtain ⟨I, hI, hval, _⟩ := eq_26_2_5 A hR
  refine ⟨I, hI, ?_⟩
  rw [hval]
  have := hu (R - I) (by linarith [hI.2])
  nlinarith [A.δ_pos]

/-- `am_toyEnv` has `u > 0`. -/
theorem ac_toy_u_pos : ∀ c, 0 ≤ c → 0 < am_toyEnv.u c := fun c _ => by
  change 0 < 1 + Real.sqrt c
  positivity

/-- **Capital outflows under distress** (LS, pp. 1092–1093). Let `V = TV` be a contract value with
`V ≤ W` (for instance `V*`). If in state `Yᵢ` the participation constraint binds,
`V(Yᵢ − dᵢ) = U(Yᵢ)`, then every admissible action at the new state `Q' = Yᵢ − dᵢ` has a new loan
`b' ≤ dᵢ`: no capital inflow. -/
theorem ac_capital_outflow (A : AtkEnv n) {V : ac_X → ℝ} (hW : V ≤ ac_W A)
    (hfix : ac_T A V = V) {i : Fin n} {di : ℝ} (hdi : di ≤ A.Y i)
    (hbind : V ⟨A.Y i - di, sub_nonneg.2 hdi⟩ = am_U A (A.Y i)) {I b : ℝ} {d w : Fin n → ℝ}
    (hf : ac_Feas A V ⟨A.Y i - di, sub_nonneg.2 hdi⟩ I b d w) : b ≤ di := by
  have h := (eq_26_2_20 A hW hfix hf).2
  rw [hbind] at h
  have hR : 0 ≤ A.Y i - di + b := le_trans hf.1 hf.2.1
  by_contra hc
  have hlt : A.Y i < A.Y i - di + b := by linarith [not_le.1 hc]
  have := am_U_strictMono A (mem_Ici.2 (A.Y_nonneg i)) (mem_Ici.2 hR) hlt
  change am_U A (A.Y i - di + b) ≤ am_U A (A.Y i) at h
  linarith

/-! ### Appendix A -/

/-- `P/√p = Q/√q ⟺ P²q = Q²p` for `p, q > 0`, `P, Q ≥ 0`. -/
theorem ac_div_sqrt_iff {p q P Qv : ℝ} (hp : 0 < p) (hq : 0 < q) (hP : 0 ≤ P) (hQ : 0 ≤ Qv) :
    P / Real.sqrt p = Qv / Real.sqrt q ↔ P ^ 2 * q = Qv ^ 2 * p := by
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq
  rw [div_eq_div_iff hsp.ne' hsq.ne', ← pow_left_inj₀ (by positivity) (by positivity) two_ne_zero,
    mul_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]

/-- LS, (26.A.2), p. 1118, corrected. With `u(c) = 2c^{1/2}` (`u'(c) = c^{−1/2}`),
`λ(I) = (I/K)^{1/2}` with `K = Yₙ + 2M` (`λ'(I) = 1/(2(KI)^{1/2})`) and `X > 0`, the borrower's
first-order condition `−(1 − δ)u'(R − I) + δλ'(I)X = 0` at `I ∈ (0, R)` holds iff
`I = δ²X²R/(4(1 − δ)²K + δ²X²)`. -/
theorem eq_26_A_2 {δ K X R I : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K) (hX : 0 < X)
    (hI : I ∈ Ioo 0 R) :
    (HasDerivAt (fun c => 2 * Real.sqrt c) (1 / Real.sqrt (R - I)) (R - I) ∧
      HasDerivAt (fun J => Real.sqrt (J / K)) (1 / (2 * Real.sqrt (K * I))) I) ∧
      (-(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (1 / (2 * Real.sqrt (K * I))) * X = 0 ↔
        I = δ ^ 2 * X ^ 2 * R / (4 * (1 - δ) ^ 2 * K + δ ^ 2 * X ^ 2)) := by
  have hc : 0 < R - I := by linarith [hI.2]
  have hKI : 0 < K * I := mul_pos hK hI.1
  have hsc := Real.sqrt_pos.2 hc
  have hsk := Real.sqrt_pos.2 hKI
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := (Real.hasDerivAt_sqrt hc.ne').const_mul 2
    convert this using 1
    field_simp
  · have h1 : HasDerivAt (fun J => J / K) (1 / K) I := by
      simpa using (hasDerivAt_id' I).div_const K
    have := (Real.hasDerivAt_sqrt (div_pos hI.1 hK).ne').comp I h1
    refine this.congr_deriv ?_
    have hsK := Real.sqrt_pos.2 hK
    have hsI := Real.sqrt_pos.2 hI.1
    rw [Real.sqrt_div hI.1.le, Real.sqrt_mul hK.le]
    field_simp
    exact Real.sq_sqrt hK.le
  · have hden : 0 < 4 * (1 - δ) ^ 2 * K + δ ^ 2 * X ^ 2 := by positivity
    rw [show -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (1 / (2 * Real.sqrt (K * I))) * X =
      δ * X / 2 / Real.sqrt (K * I) - (1 - δ) / Real.sqrt (R - I) by ring, sub_eq_zero,
      ac_div_sqrt_iff hKI hc (by positivity) (by linarith), eq_div_iff hden.ne']
    constructor
    · intro h
      linear_combination (-4) * h
    · intro h
      linear_combination (-1 / 4) * h

/-- LS, (26.A.2), p. 1118, as printed, `I = δ²(Yₙ + 2M)X²(Q + b)/(4(1 − δ)² + δ²(Yₙ + 2M)X²)`,
violates the first-order condition: with the book's `δ = 0.9`, `Yₙ = 200`, `M = 100`
(`K = 400`), and `X = 1`, `R = 100`, the printed `I ∈ (0, R)` is not the solution. -/
theorem ac_eq_26_A_2_printed_false :
    let Ip : ℝ :=
      (9 / 10) ^ 2 * 400 * 1 ^ 2 * 100 / (4 * (1 - 9 / 10) ^ 2 + (9 / 10) ^ 2 * 400 * 1 ^ 2)
    Ip ∈ Ioo 0 100 ∧
      -(1 - 9 / 10) * (1 / Real.sqrt (100 - Ip)) +
        9 / 10 * (1 / (2 * Real.sqrt (400 * Ip))) * 1 ≠ 0 := by
  intro Ip
  have hIp : Ip = 810000 / 8101 := by
    simp only [Ip]
    norm_num
  have hmem : Ip ∈ Ioo 0 100 := by
    rw [hIp]
    constructor <;> norm_num
  refine ⟨hmem, fun h => ?_⟩
  have := ((eq_26_A_2 (δ := 9 / 10) (K := 400) (X := 1) (R := 100) (I := Ip) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hmem).2).1 h
  rw [hIp] at this
  norm_num at this

/-- LS, (26.A.2), p. 1118: the printed rule is the first-order condition for
`λ(I) = (IK)^{1/2}` (`λ'(I) = K^{1/2}/(2I^{1/2})`) instead of `λ(I) = (I/K)^{1/2}`. -/
theorem ac_A_2_printed_lambda {δ K X R I : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hK : 0 < K)
    (hX : 0 < X) (hI : I ∈ Ioo 0 R) :
    -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (Real.sqrt K / (2 * Real.sqrt I)) * X = 0 ↔
      I = δ ^ 2 * K * X ^ 2 * R / (4 * (1 - δ) ^ 2 + δ ^ 2 * K * X ^ 2) := by
  have hc : 0 < R - I := by linarith [hI.2]
  have hsK := Real.sqrt_pos.2 hK
  have hden : 0 < 4 * (1 - δ) ^ 2 + δ ^ 2 * K * X ^ 2 := by positivity
  rw [show -(1 - δ) * (1 / Real.sqrt (R - I)) + δ * (Real.sqrt K / (2 * Real.sqrt I)) * X =
    δ * X * Real.sqrt K / 2 / Real.sqrt I - (1 - δ) / Real.sqrt (R - I) by ring, sub_eq_zero,
    ac_div_sqrt_iff hI.1 hc (by positivity) (by linarith), eq_div_iff hden.ne']
  have hKsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK.le
  constructor
  · intro h
    linear_combination (-4) * h + δ ^ 2 * X ^ 2 * (R - I) * hKsq
  · intro h
    linear_combination (-1 / 4) * h + 1 / 4 * δ ^ 2 * X ^ 2 * (R - I) * hKsq

/-- The exponential densities of Appendix A: `gₐ(Yⱼ) = exp(−αYⱼ)/Σₖ exp(−αYₖ)`. -/
noncomputable def ac_gexp (Y : Fin n → ℝ) (α : ℝ) (j : Fin n) : ℝ :=
  Real.exp (-α * Y j) / ∑ k, Real.exp (-α * Y k)

/-- LS, Appendix A, p. 1117: with `α₁ = α₂` the two densities coincide, so `g_I = λ'(g₀ − g₁) = 0`
and `Σ Y(g₀ − g₁) = 0`: (26.2.4) fails and investment has no effect on the distribution (no moral
hazard). -/
theorem ac_A_alpha_equal (Y : Fin n → ℝ) (α l : ℝ) :
    (∀ j, l * (ac_gexp Y α j - ac_gexp Y α j) = 0) ∧
      ∑ j, Y j * (ac_gexp Y α j - ac_gexp Y α j) = 0 := by
  constructor <;> simp

/-- LS, Appendix A: for `α₀ < α₁` and increasing outputs the likelihood ratio `g₀/g₁` of the
exponential densities is strictly increasing (so (26.2.4) holds by `eq_26_2_4`). -/
theorem ac_A_alpha_mlrp [NeZero n] (Y : Fin n → ℝ) (hY : StrictMono Y) {α0 α1 : ℝ}
    (hα : α0 < α1) : StrictMono (fun j => ac_gexp Y α0 j / ac_gexp Y α1 j) := by
  intro i j hij
  have hS0 : 0 < ∑ k, Real.exp (-α0 * Y k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hS1 : 0 < ∑ k, Real.exp (-α1 * Y k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have hr : ∀ m, ac_gexp Y α0 m / ac_gexp Y α1 m =
      (∑ k, Real.exp (-α1 * Y k)) / (∑ k, Real.exp (-α0 * Y k)) *
        Real.exp ((α1 - α0) * Y m) := by
    intro m
    unfold ac_gexp
    have e : Real.exp ((α1 - α0) * Y m) = Real.exp (-α0 * Y m) / Real.exp (-α1 * Y m) := by
      rw [← Real.exp_sub]
      ring_nf
    rw [e]
    field_simp
  simp only [hr]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (div_pos hS1 hS0)
  exact mul_lt_mul_of_pos_left (hY hij) (by linarith)

end LS.InternationalTrade

set_option linter.style.longLine false
#print axioms LS.InternationalTrade.tm_chiT
#print axioms LS.InternationalTrade.tm_L
#print axioms LS.InternationalTrade.tm_chi
#print axioms LS.InternationalTrade.tm_u
#print axioms LS.InternationalTrade.eq_26_3_4
#print axioms LS.InternationalTrade.tm_leisure_deriv
#print axioms LS.InternationalTrade.eq_26_3_5
#print axioms LS.InternationalTrade.eq_26_3_6
#print axioms LS.InternationalTrade.tm_closed_time
#print axioms LS.InternationalTrade.tm_closed_optimal
#print axioms LS.InternationalTrade.tm_autarky_L
#print axioms LS.InternationalTrade.tm_freeTrade_n1L
#print axioms LS.InternationalTrade.tm_freeTrade_clearing
#print axioms LS.InternationalTrade.tm_freeTrade_L_same
#print axioms LS.InternationalTrade.tm_uS
#print axioms LS.InternationalTrade.tm_uL
#print axioms LS.InternationalTrade.tm_uW
#print axioms LS.InternationalTrade.tm_uS_eq
#print axioms LS.InternationalTrade.tm_uL_eq
#print axioms LS.InternationalTrade.eq_26_3_7
#print axioms LS.InternationalTrade.tm_n1L
#print axioms LS.InternationalTrade.tm_n2L
#print axioms LS.InternationalTrade.tm_cL
#print axioms LS.InternationalTrade.eq_26_3_8_good1
#print axioms LS.InternationalTrade.eq_26_3_8_good2
#print axioms LS.InternationalTrade.eq_26_3_8_cons
#print axioms LS.InternationalTrade.eq_26_3_9
#print axioms LS.InternationalTrade.tm_uS_autarky
#print axioms LS.InternationalTrade.tm_uS_zero
#print axioms LS.InternationalTrade.tm_uS_hasDerivAt
#print axioms LS.InternationalTrade.tm_uL_hasDerivAt
#print axioms LS.InternationalTrade.eq_26_3_10a
#print axioms LS.InternationalTrade.eq_26_3_10b
#print axioms LS.InternationalTrade.tm_deriv_uL_eventually
#print axioms LS.InternationalTrade.tm_deriv_uS_eventually
#print axioms LS.InternationalTrade.tm_hasDerivAt_dL
#print axioms LS.InternationalTrade.eq_26_3_10c
#print axioms LS.InternationalTrade.tm_uW_hasDerivAt
#print axioms LS.InternationalTrade.eq_26_3_12a
#print axioms LS.InternationalTrade.tm_hasDerivAt_dW
#print axioms LS.InternationalTrade.eq_26_3_12b
#print axioms LS.InternationalTrade.tm_uL_continuousOn
#print axioms LS.InternationalTrade.tm_uS_continuousOn
#print axioms LS.InternationalTrade.tm_uW_continuousOn
#print axioms LS.InternationalTrade.tm_uL_max
#print axioms LS.InternationalTrade.tm_uL_strictMonoOn
#print axioms LS.InternationalTrade.tm_uS_strictAntiOn
#print axioms LS.InternationalTrade.tm_tN
#print axioms LS.InternationalTrade.eq_26_3_11
#print axioms LS.InternationalTrade.tm_tN_pos
#print axioms LS.InternationalTrade.tm_remark_gain
#print axioms LS.InternationalTrade.tm_remark_no_gain
#print axioms LS.InternationalTrade.tm_freeTrade_S_gains
#print axioms LS.InternationalTrade.tm_uW_strictAntiOn
#print axioms LS.InternationalTrade.tm_uW_strictConcaveOn
#print axioms LS.InternationalTrade.tm_uL_strictConcaveOn
#print axioms LS.InternationalTrade.proposition_26_1
#print axioms LS.InternationalTrade.TGEnv
#print axioms LS.InternationalTrade.TGEnv.mk
#print axioms LS.InternationalTrade.TGEnv.uL
#print axioms LS.InternationalTrade.TGEnv.uS
#print axioms LS.InternationalTrade.TGEnv.τ
#print axioms LS.InternationalTrade.TGEnv.tN
#print axioms LS.InternationalTrade.TGEnv.tN_pos
#print axioms LS.InternationalTrade.TGEnv.tN_le
#print axioms LS.InternationalTrade.TGEnv.uL_le
#print axioms LS.InternationalTrade.TGEnv.uL_strictMonoOn
#print axioms LS.InternationalTrade.TGEnv.uW_antitoneOn
#print axioms LS.InternationalTrade.TGEnv.uW_lt
#print axioms LS.InternationalTrade.TGEnv.uL_cont
#print axioms LS.InternationalTrade.TGEnv.uS_cont
#print axioms LS.InternationalTrade.TGEnv.uL_concave
#print axioms LS.InternationalTrade.TGEnv.uW_concave
#print axioms LS.InternationalTrade.tg_bpEnv
#print axioms LS.InternationalTrade.tg_rL
#print axioms LS.InternationalTrade.tg_rS
#print axioms LS.InternationalTrade.tg_stageNash
#print axioms LS.InternationalTrade.tg_stageNash_char
#print axioms LS.InternationalTrade.tg_DL
#print axioms LS.InternationalTrade.tg_DS
#print axioms LS.InternationalTrade.tg_DL_pos
#print axioms LS.InternationalTrade.tg_DL_lt_DS
#print axioms LS.InternationalTrade.tg_vNL
#print axioms LS.InternationalTrade.tg_vNS
#print axioms LS.InternationalTrade.tg_emin
#print axioms LS.InternationalTrade.tg_emax
#print axioms LS.InternationalTrade.tg_vstar
#print axioms LS.InternationalTrade.tg_vss
#print axioms LS.InternationalTrade.tg_betac
#print axioms LS.InternationalTrade.tg_W
#print axioms LS.InternationalTrade.eq_26_3_17
#print axioms LS.InternationalTrade.eq_26_3_19
#print axioms LS.InternationalTrade.eq_26_3_21
#print axioms LS.InternationalTrade.eq_26_3_22
#print axioms LS.InternationalTrade.eq_26_3_25
#print axioms LS.InternationalTrade.eq_26_3_23
#print axioms LS.InternationalTrade.tg_betac_mem
#print axioms LS.InternationalTrade.eq_26_3_24
#print axioms LS.InternationalTrade.tg_bd
#print axioms LS.InternationalTrade.tg_A
#print axioms LS.InternationalTrade.tg_pay
#print axioms LS.InternationalTrade.tg_prof
#print axioms LS.InternationalTrade.tg_pay_bound
#print axioms LS.InternationalTrade.tg_trans
#print axioms LS.InternationalTrade.tg_out
#print axioms LS.InternationalTrade.tg_nashProf
#print axioms LS.InternationalTrade.tg_coopProf
#print axioms LS.InternationalTrade.tg_grim
#print axioms LS.InternationalTrade.tg_aut_const
#print axioms LS.InternationalTrade.tg_upd0
#print axioms LS.InternationalTrade.tg_upd1
#print axioms LS.InternationalTrade.tg_grim_values
#print axioms LS.InternationalTrade.tg_nash_isSPE
#print axioms LS.InternationalTrade.proposition_26_2_trigger
#print axioms LS.InternationalTrade.proposition_26_2
#print axioms LS.InternationalTrade.gr_Adm
#print axioms LS.InternationalTrade.gr_vL
#print axioms LS.InternationalTrade.gr_vS
#print axioms LS.InternationalTrade.gr_Sust
#print axioms LS.InternationalTrade.gr_P
#print axioms LS.InternationalTrade.gr_summable
#print axioms LS.InternationalTrade.gr_tsum_succ
#print axioms LS.InternationalTrade.gr_tsum_const
#print axioms LS.InternationalTrade.gr_bound
#print axioms LS.InternationalTrade.gr_vL_rec
#print axioms LS.InternationalTrade.gr_vS_rec
#print axioms LS.InternationalTrade.gr_sum_le_W
#print axioms LS.InternationalTrade.gr_W_rec
#print axioms LS.InternationalTrade.gr_vNL_rec
#print axioms LS.InternationalTrade.gr_vNS_rec
#print axioms LS.InternationalTrade.gr_key
#print axioms LS.InternationalTrade.gr_vstar_mul
#print axioms LS.InternationalTrade.gr_vmax
#print axioms LS.InternationalTrade.gr_c
#print axioms LS.InternationalTrade.gr_g
#print axioms LS.InternationalTrade.gr_g_bdd
#print axioms LS.InternationalTrade.gr_le_g
#print axioms LS.InternationalTrade.gr_g_of_le
#print axioms LS.InternationalTrade.gr_tstar_exists
#print axioms LS.InternationalTrade.gr_g_of_tstar
#print axioms LS.InternationalTrade.gr_g_attained
#print axioms LS.InternationalTrade.gr_g_anti
#print axioms LS.InternationalTrade.gr_g_concave
#print axioms LS.InternationalTrade.gr_upper
#print axioms LS.InternationalTrade.gr_vL_ge_vN
#print axioms LS.InternationalTrade.gr_vL_le_vmax
#print axioms LS.InternationalTrade.gr_cons
#print axioms LS.InternationalTrade.gr_vL_cons
#print axioms LS.InternationalTrade.gr_vS_cons
#print axioms LS.InternationalTrade.gr_cons_sust
#print axioms LS.InternationalTrade.gr_stat_sust
#print axioms LS.InternationalTrade.gr_chain
#print axioms LS.InternationalTrade.gr_emin_le_emax
#print axioms LS.InternationalTrade.gr_frontier_policy
#print axioms LS.InternationalTrade.gr_frontier_exists
#print axioms LS.InternationalTrade.gr_regionII_policy
#print axioms LS.InternationalTrade.gr_P_isGreatest
#print axioms LS.InternationalTrade.gr_P_eq
#print axioms LS.InternationalTrade.gr_P_frontier
#print axioms LS.InternationalTrade.gr_P_regionII
#print axioms LS.InternationalTrade.eq_26_3_31
#print axioms LS.InternationalTrade.gr_P_concave
#print axioms LS.InternationalTrade.gr_P_strictAnti
#print axioms LS.InternationalTrade.eq_26_3_26
#print axioms LS.InternationalTrade.gr_uS_not_concave
#print axioms LS.InternationalTrade.rgn_regionI_kkt
#print axioms LS.InternationalTrade.rgn_regionI_y
#print axioms LS.InternationalTrade.eq_26_3_29
#print axioms LS.InternationalTrade.eq_26_3_30
#print axioms LS.InternationalTrade.eq_26_3_32
#print axioms LS.InternationalTrade.eq_26_3_33
#print axioms LS.InternationalTrade.rgn_regionII_slope
#print axioms LS.InternationalTrade.eq_26_3_35
#print axioms LS.InternationalTrade.rgn_regionII_transfers
#print axioms LS.InternationalTrade.rgn_bp_35a
#print axioms LS.InternationalTrade.rgn_bp_uW_deriv
#print axioms LS.InternationalTrade.eq_26_3_36_rank
#print axioms LS.InternationalTrade.eq_26_3_36
#print axioms LS.InternationalTrade.rgn_annuity
#print axioms LS.InternationalTrade.rgn_delta
#print axioms LS.InternationalTrade.eq_26_3_38
#print axioms LS.InternationalTrade.eq_26_3_39
#print axioms LS.InternationalTrade.rgn_regionI_multiplicity
#print axioms LS.InternationalTrade.rgn_regionIII_degenerate
#print axioms LS.InternationalTrade.rgn_regionIII_multiple
#print axioms LS.InternationalTrade.eq_26_3_40
#print axioms LS.InternationalTrade.rgn_regionII_lower_in_III
#print axioms LS.InternationalTrade.ex_uL
#print axioms LS.InternationalTrade.ex_uS
#print axioms LS.InternationalTrade.ex_uS_eq
#print axioms LS.InternationalTrade.ex_env
#print axioms LS.InternationalTrade.exercise_26_1_tN
#print axioms LS.InternationalTrade.exercise_26_1_a
#print axioms LS.InternationalTrade.exercise_26_1_b
#print axioms LS.InternationalTrade.exercise_26_1_b_theta
#print axioms LS.InternationalTrade.exercise_26_1_c
#print axioms LS.InternationalTrade.exercise_26_2
#print axioms LS.InternationalTrade.AtkEnv
#print axioms LS.InternationalTrade.AtkEnv.mk
#print axioms LS.InternationalTrade.AtkEnv.Y
#print axioms LS.InternationalTrade.AtkEnv.g0
#print axioms LS.InternationalTrade.AtkEnv.g1
#print axioms LS.InternationalTrade.AtkEnv.lam
#print axioms LS.InternationalTrade.AtkEnv.u
#print axioms LS.InternationalTrade.AtkEnv.δ
#print axioms LS.InternationalTrade.AtkEnv.M
#print axioms LS.InternationalTrade.AtkEnv.δ_pos
#print axioms LS.InternationalTrade.AtkEnv.δ_lt
#print axioms LS.InternationalTrade.AtkEnv.M_pos
#print axioms LS.InternationalTrade.AtkEnv.Y_nonneg
#print axioms LS.InternationalTrade.AtkEnv.Y_strictMono
#print axioms LS.InternationalTrade.AtkEnv.g0_pos
#print axioms LS.InternationalTrade.AtkEnv.g1_pos
#print axioms LS.InternationalTrade.AtkEnv.g0_sum
#print axioms LS.InternationalTrade.AtkEnv.g1_sum
#print axioms LS.InternationalTrade.AtkEnv.mlrp
#print axioms LS.InternationalTrade.AtkEnv.lam_mem
#print axioms LS.InternationalTrade.AtkEnv.lam_cont
#print axioms LS.InternationalTrade.AtkEnv.lam_mono
#print axioms LS.InternationalTrade.AtkEnv.lam_concave
#print axioms LS.InternationalTrade.AtkEnv.u_cont
#print axioms LS.InternationalTrade.AtkEnv.u_strictMono
#print axioms LS.InternationalTrade.AtkEnv.u_concave
#print axioms LS.InternationalTrade.am_g
#print axioms LS.InternationalTrade.am_g_pos
#print axioms LS.InternationalTrade.am_g_sum
#print axioms LS.InternationalTrade.am_sum_g
#print axioms LS.InternationalTrade.eq_26_2_3
#print axioms LS.InternationalTrade.am_sum_g_hasDerivAt
#print axioms LS.InternationalTrade.am_single_crossing
#print axioms LS.InternationalTrade.eq_26_2_4
#print axioms LS.InternationalTrade.am_score
#print axioms LS.InternationalTrade.am_score_neg_iff
#print axioms LS.InternationalTrade.am_score_mono
#print axioms LS.InternationalTrade.am_score_signs
#print axioms LS.InternationalTrade.am_aobj
#print axioms LS.InternationalTrade.am_aobj_cont
#print axioms LS.InternationalTrade.am_sSup_attained
#print axioms LS.InternationalTrade.am_Phi
#print axioms LS.InternationalTrade.am_Phi_contracting
#print axioms LS.InternationalTrade.am_kstar
#print axioms LS.InternationalTrade.am_U
#print axioms LS.InternationalTrade.am_U_Y
#print axioms LS.InternationalTrade.eq_26_2_5
#print axioms LS.InternationalTrade.am_U_strictMono
#print axioms LS.InternationalTrade.am_deriv_nonpos_of_right
#print axioms LS.InternationalTrade.am_deriv_nonneg_of_left
#print axioms LS.InternationalTrade.am_kkt_of_max
#print axioms LS.InternationalTrade.eq_26_2_6
#print axioms LS.InternationalTrade.eq_26_2_7
#print axioms LS.InternationalTrade.am_PV
#print axioms LS.InternationalTrade.eq_26_2_9
#print axioms LS.InternationalTrade.am_PV_eq
#print axioms LS.InternationalTrade.am_PV_concave
#print axioms LS.InternationalTrade.am_concave_tangent
#print axioms LS.InternationalTrade.am_PV_foc_sufficient
#print axioms LS.InternationalTrade.am_PV_unique
#print axioms LS.InternationalTrade.am_lamC
#print axioms LS.InternationalTrade.am_PV_not_unique
#print axioms LS.InternationalTrade.am_piStar
#print axioms LS.InternationalTrade.am_PV_bdd
#print axioms LS.InternationalTrade.am_PV_le_piStar
#print axioms LS.InternationalTrade.am_piStar_nonneg
#print axioms LS.InternationalTrade.am_W
#print axioms LS.InternationalTrade.am_W_mono
#print axioms LS.InternationalTrade.am_W_bellman
#print axioms LS.InternationalTrade.eq_26_2_13
#print axioms LS.InternationalTrade.am_W_deriv
#print axioms LS.InternationalTrade.am_kstar_le_W
#print axioms LS.InternationalTrade.am_U_le_W
#print axioms LS.InternationalTrade.am_toyEnv
#print axioms LS.InternationalTrade.ac_gfp
#print axioms LS.InternationalTrade.ac_iterate
#print axioms LS.InternationalTrade.ac_X
#print axioms LS.InternationalTrade.ac_bobj
#print axioms LS.InternationalTrade.ac_Feas
#print axioms LS.InternationalTrade.ac_S
#print axioms LS.InternationalTrade.ac_T
#print axioms LS.InternationalTrade.ac_U
#print axioms LS.InternationalTrade.ac_W
#print axioms LS.InternationalTrade.ac_U_mem_S
#print axioms LS.InternationalTrade.ac_S_le_W
#print axioms LS.InternationalTrade.ac_T_ge_U
#print axioms LS.InternationalTrade.ac_T_le_W
#print axioms LS.InternationalTrade.ac_T_mono
#print axioms LS.InternationalTrade.ac_contract
#print axioms LS.InternationalTrade.eq_26_2_16
#print axioms LS.InternationalTrade.ac_bobj_hasDerivAt
#print axioms LS.InternationalTrade.ac_first_order_approach
#print axioms LS.InternationalTrade.ac_X_neg
#print axioms LS.InternationalTrade.ac_A_foc_printed_false
#print axioms LS.InternationalTrade.ac_J
#print axioms LS.InternationalTrade.eq_26_2_18
#print axioms LS.InternationalTrade.ac_mu3_pos
#print axioms LS.InternationalTrade.eq_26_2_20
#print axioms LS.InternationalTrade.ac_eq_26_2_20_printed_false
#print axioms LS.InternationalTrade.ac_toy_u_pos
#print axioms LS.InternationalTrade.ac_capital_outflow
#print axioms LS.InternationalTrade.ac_div_sqrt_iff
#print axioms LS.InternationalTrade.eq_26_A_2
#print axioms LS.InternationalTrade.ac_eq_26_A_2_printed_false
#print axioms LS.InternationalTrade.ac_A_2_printed_lambda
#print axioms LS.InternationalTrade.ac_gexp
#print axioms LS.InternationalTrade.ac_A_alpha_equal
#print axioms LS.InternationalTrade.ac_A_alpha_mlrp
