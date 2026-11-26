/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Timing and persistence of risk: Figures 14.7.1 and 14.7.2

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.7.1, pp. 569–570.

The risk-sensitive recursion (14.7.6), `U_t = c_t − βθ log E_t exp(−U_{t+1}/θ)`, evaluated on
the four three-period plans of Figures 14.7.1–14.7.2 (payoffs `c` above the nodes, every branch
with probability `.5` except the two certain branches of plan D). With `κ = 1/θ`, the operator on
a fair two-point lottery is `trees_T κ x y = −κ⁻¹ log((e^{−κx} + e^{−κy})/2)`; with `θ = +∞` it
is the expectation `(x + y)/2` (`trees_E`).

* `trees_T` is translation invariant and fixes sure outcomes (`trees_T_add`, `trees_T_const`).
* Figure 14.7.1: for `0 < θ < ∞` the consumer strictly prefers early resolution (plan A) to late
  resolution (plan B) (`fig_14_7_1`); with `θ = ∞` he is indifferent (`fig_14_7_1_eu`).
* Figure 14.7.2: for `0 < θ < ∞` he strictly prefers i.i.d. risk (plan C) to persistent risk
  (plan D) (`fig_14_7_2`); with `θ = ∞` he is indifferent (`fig_14_7_2_eu`).
-/

namespace LS.AssetPricingEmpirics

/-- The risk-sensitive operator `−θ log E exp(−U/θ)` (with `κ = 1/θ`) on a fair lottery over
`x` and `y`. -/
noncomputable def trees_T (κ x y : ℝ) : ℝ :=
  -(1 / κ) * Real.log ((Real.exp (-κ * x) + Real.exp (-κ * y)) / 2)

/-- The expected-utility operator (`θ = +∞`) on a fair lottery over `x` and `y`. -/
noncomputable def trees_E (x y : ℝ) : ℝ := (x + y) / 2

/-- A sure outcome is its own risk-sensitive value. -/
theorem trees_T_const {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) : trees_T κ x x = x := by
  unfold trees_T
  rw [add_self_div_two, Real.log_exp]
  field_simp

/-- The risk-sensitive operator is translation invariant: `T(a + x, a + y) = a + T(x, y)`. -/
theorem trees_T_add {κ : ℝ} (hκ : κ ≠ 0) (a x y : ℝ) :
    trees_T κ (a + x) (a + y) = a + trees_T κ x y := by
  unfold trees_T
  have e : (Real.exp (-κ * (a + x)) + Real.exp (-κ * (a + y))) / 2 =
      Real.exp (-κ * a) * ((Real.exp (-κ * x) + Real.exp (-κ * y)) / 2) := by
    rw [mul_add (-κ) a x, mul_add (-κ) a y, Real.exp_add, Real.exp_add]
    ring
  have hpos : 0 < (Real.exp (-κ * x) + Real.exp (-κ * y)) / 2 := by positivity
  rw [e, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  field_simp
  ring

/-- LS, Figure 14.7.1, p. 570: plan A (early resolution) — payoff `1` at `t = 0` and `t = 1`;
at `t = 1` the consumer learns whether `t = 2` pays `2` or `0`. -/
noncomputable def trees_planA (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (1 + β * trees_T κ 2 2) (1 + β * trees_T κ 0 0)

/-- LS, Figure 14.7.1, p. 570: plan B (late resolution) — the same payoffs, but the coin that
decides between `2` and `0` at `t = 2` is tossed only at `t = 2`. -/
noncomputable def trees_planB (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (1 + β * trees_T κ 2 0) (1 + β * trees_T κ 2 0)

/-- LS, p. 569 and Figure 14.7.1: when `0 < θ < +∞` (`κ = 1/θ > 0`), the consumer prefers early
resolution of risk: plan A is strictly better than plan B. -/
theorem fig_14_7_1 {κ β : ℝ} (hκ : 0 < κ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    trees_planB κ β < trees_planA κ β := by
  unfold trees_planA trees_planB
  rw [trees_T_const hκ.ne', trees_T_const hκ.ne', trees_T_const hκ.ne']
  have e1 : 1 + β * 2 = 1 + (2 * β) := by ring
  have e2 : (1 : ℝ) + β * 0 = 1 + 0 := by ring
  rw [e1, e2, trees_T_add hκ.ne']
  refine (add_lt_add_iff_left 1).2 (mul_lt_mul_of_pos_left ?_ hβ0)
  refine (add_lt_add_iff_left 1).2 ?_
  -- `T(2β, 0) > β T(2, 0)` by strict concavity of `t ↦ t^β`
  set a := Real.exp (-κ * 2)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≠ 1 := by
    intro h
    have : -κ * 2 = 0 := by rw [← Real.exp_eq_one_iff]; exact h
    linarith
  have hab : Real.exp (-κ * (2 * β)) = a ^ β := by
    rw [Real.rpow_def_of_pos ha0, Real.log_exp]; congr 1; ring
  have hconc := (Real.strictConcaveOn_rpow hβ0 hβ1).2 (Set.mem_Ici.2 ha0.le)
    (Set.mem_Ici.2 zero_le_one) ha1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hconc
  unfold trees_T
  rw [hab, mul_zero, Real.exp_zero]
  have hq : 0 < (a + 1) / 2 := by positivity
  have hlt : (a ^ β + 1) / 2 < ((a + 1) / 2) ^ β := by
    have : 1 / 2 * a + 1 / 2 * 1 = (a + 1) / 2 := by ring
    rw [this] at hconc
    linarith
  have hlog : Real.log ((a ^ β + 1) / 2) < β * Real.log ((a + 1) / 2) := by
    rw [← Real.log_rpow hq]
    exact Real.log_lt_log (by positivity) hlt
  have hk : 0 < 1 / κ := by positivity
  nlinarith

/-- LS, p. 569: with `θ = +∞` (expected utility), plans A and B have the same value: the
consumer is indifferent to the timing of the resolution of risk. -/
theorem fig_14_7_1_eu (β : ℝ) :
    1 + β * trees_E (1 + β * trees_E 2 2) (1 + β * trees_E 0 0) =
      1 + β * trees_E (1 + β * trees_E 2 0) (1 + β * trees_E 2 0) := by
  unfold trees_E
  ring

/-- LS, Figure 14.7.2, p. 570: plan C (i.i.d. risk) — at `t = 1` and again at `t = 2` the
payoff is `2` or `1` with independent fair coins. -/
noncomputable def trees_planC (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (2 + β * trees_T κ 2 1) (1 + β * trees_T κ 2 1)

/-- LS, Figure 14.7.2, p. 570: plan D (persistent risk) — the `t = 1` payoff (`2` or `1`) is
repeated with certainty at `t = 2`. -/
noncomputable def trees_planD (κ β : ℝ) : ℝ :=
  1 + β * trees_T κ (2 + β * trees_T κ 2 2) (1 + β * trees_T κ 1 1)

/-- LS, p. 569 and Figure 14.7.2: when `0 < θ < +∞`, the consumer dislikes persistence of risk:
plan C is strictly better than plan D. -/
theorem fig_14_7_2 {κ β : ℝ} (hκ : 0 < κ) (hβ0 : 0 < β) :
    trees_planD κ β < trees_planC κ β := by
  unfold trees_planC trees_planD
  rw [trees_T_const hκ.ne', trees_T_const hκ.ne']
  have e : ∀ x : ℝ, x + β * trees_T κ 2 1 = β * trees_T κ 2 1 + x := fun x => by ring
  rw [e 2, e 1, trees_T_add hκ.ne']
  refine (add_lt_add_iff_left 1).2 (mul_lt_mul_of_pos_left ?_ hβ0)
  -- `T((1+β)2, (1+β)1) < (1+β) T(2, 1)` by strict convexity of `t ↦ t^{1+β}`
  set s := 1 + β with hs
  have hs1 : 1 < s := by linarith
  have e2 : (2 : ℝ) + β * 2 = s * 2 := by rw [hs]; ring
  have e1 : (1 : ℝ) + β * 1 = s * 1 := by rw [hs]; ring
  rw [e2, e1]
  have hgoal : β * trees_T κ 2 1 + trees_T κ 2 1 = s * trees_T κ 2 1 := by rw [hs]; ring
  rw [hgoal]
  set b := Real.exp (-κ * 2)
  set c := Real.exp (-κ * 1)
  have hb : 0 < b := Real.exp_pos _
  have hc : 0 < c := Real.exp_pos _
  have hbc : b ≠ c := by
    intro h
    have := Real.exp_injective h
    linarith
  have hbs : Real.exp (-κ * (s * 2)) = b ^ s := by
    rw [Real.rpow_def_of_pos hb, Real.log_exp]; congr 1; ring
  have hcs : Real.exp (-κ * (s * 1)) = c ^ s := by
    rw [Real.rpow_def_of_pos hc, Real.log_exp]; congr 1; ring
  have hconv := (strictConvexOn_rpow hs1).2 (Set.mem_Ici.2 hb.le) (Set.mem_Ici.2 hc.le) hbc
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  unfold trees_T
  rw [hbs, hcs]
  have hq : 0 < (b + c) / 2 := by positivity
  have hlt : ((b + c) / 2) ^ s < (b ^ s + c ^ s) / 2 := by
    have : 1 / 2 * b + 1 / 2 * c = (b + c) / 2 := by ring
    rw [this] at hconv
    linarith
  have hlog : s * Real.log ((b + c) / 2) < Real.log ((b ^ s + c ^ s) / 2) := by
    rw [← Real.log_rpow hq]
    exact Real.log_lt_log (Real.rpow_pos_of_pos hq _) hlt
  have hk : 0 < 1 / κ := by positivity
  nlinarith

/-- LS, p. 569: with `θ = +∞`, plans C and D have the same value: the expected-utility consumer
is indifferent to the persistence of risk. -/
theorem fig_14_7_2_eu (β : ℝ) :
    1 + β * trees_E (2 + β * trees_E 2 1) (1 + β * trees_E 2 1) =
      1 + β * trees_E (2 + β * trees_E 2 2) (1 + β * trees_E 1 1) := by
  unfold trees_E
  ring

end LS.AssetPricingEmpirics
