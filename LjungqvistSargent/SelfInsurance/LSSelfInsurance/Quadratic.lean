/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSOverview.PermanentIncome
import LSOverview.SavingsProblem
import LSSelfInsurance.NaturalLimit

/-!
# Quadratic preferences: the permanent income benchmark

Ljungqvist and Sargent (LS), §17.4, pp. 767–769. Utility is `u(c) = −½(c − γ)²`, so
`u'(c) = γ − c`; `β(1 + r) = 1`, the budget is (17.3.1) at equality,
`c_t + b_t = β b_{t+1} + y_t`, and debt is restricted by (17.4.1), `lim β^t b_t² = 0`.

* `qd_marginal_utility`: `u'(c) = γ − c`.
* `qd_tv_of_sq`: (17.4.1) (pathwise) implies `β^t b_t → 0`; `eq_17_4_2`: then (17.3.1) solved
  forward gives `b_t = ∑_j β^j (y_{t+j} − c_{t+j})` (limit of partial sums).
* `eq_17_4_3`: the Euler equation `u'(c_t) = E_t u'(c_{t+1})` gives `E_t c_{t+1} = c_t`
  (from `LS.Overview.eq_1_3_4`, the Chapter 1 version with `u = −(c − γ)²`).
* `eq_17_4_4`: the permanent income rule `c_t = (r/(1 + r))(−b_t + ∑_j (1 + r)^{−j} E_t y_{t+j})`
  (from `LS.Overview.eq_1_3_5` with assets `A_t = −b_t`), in the abstract conditional
  expectation setting `Miao.RationalExpectations.CondExpSystem` of Chapter 1;
  `qd_instance`: a plan satisfying all its hypotheses.
* `eq_17_4_5`, `eq_17_4_6`: `b_{t+1} = b_t + r h_t − (1 + r) y_t = b_t + (1 + r)(y^p_t − y_t)`
  with human wealth `h_t` and permanent income `y^p_t = (r/(1 + r)) h_t`.
* `qd_cointegration`: `c_t + (r/(1 + r)) b_t = y^p_t`, the cointegrating relation between
  consumption and debt.

**Departures.** (17.4.1) is used pathwise. For (17.4.4) the boundary condition is Chapter 1's
`∑_t β^t ‖b_t‖² < ∞` (in the norm of the space of random variables), which implies (17.4.1) in
mean square; the expectation of the human-wealth series is the limit `∑_j β^j E_t y_{t+j}`,
whose existence is proved rather than assumed.
-/

open Filter Topology MeasureTheory

namespace LS.SelfInsurance

/-- LS, p. 768: `u(c) = −½(c − γ)²` has marginal utility `u'(c) = γ − c`. -/
theorem qd_marginal_utility (γ c : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 / 2) * (x - γ) ^ 2) (γ - c) c := by
  have h := (LS.Overview.overview_quadratic_deriv γ c).const_mul (1 / 2)
  convert h using 1
  · funext x; ring
  · ring

/-- LS, (17.4.1), p. 767: `β^t b_t² → 0` implies `β^t b_t → 0` (for `0 < β ≤ 1`). -/
theorem qd_tv_of_sq {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (b : ℕ → ℝ)
    (h : Tendsto (fun t => β ^ t * b t ^ 2) atTop (𝓝 0)) :
    Tendsto (fun t => β ^ t * b t) atTop (𝓝 0) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp h
  simp only [Real.sqrt_zero] at hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hs
  simp only [Function.comp_apply, Real.norm_eq_abs]
  have hpt : 0 < β ^ t := pow_pos hβ t
  have hp1 : β ^ t ≤ 1 := pow_le_one₀ hβ.le hβ1
  rw [Real.sqrt_mul hpt.le, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hpt]
  have h1 : β ^ t ≤ Real.sqrt (β ^ t) := by
    rw [Real.le_sqrt hpt.le hpt.le]
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- LS, (17.4.2), p. 767: with (17.3.1) at equality and (17.4.1), solving forward gives
`b_t = ∑_j β^j (y_{t+j} − c_{t+j})` (as the limit of the partial sums). -/
theorem eq_17_4_2 {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (b c y : ℕ → ℝ) (t : ℕ)
    (hbud : ∀ j, c (t + j) + b (t + j) = β * b (t + j + 1) + y (t + j))
    (hsq : Tendsto (fun n => β ^ n * b (t + n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, β ^ j * (y (t + j) - c (t + j))) atTop
      (𝓝 (b t)) := by
  have htv := qd_tv_of_sq hβ hβ1 (fun n => b (t + n)) hsq
  have h := (tendsto_const_nhds (x := b t)).sub htv
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [nl_iterate_eq β b c y t hbud n]; ring

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0}

/-- LS, (17.4.3), p. 768: with `u'(c) = γ − c`, `β(1 + r) = 1` and the Euler equation
`β(1 + r) E_t u'(c_{t+1}) = u'(c_t)`, consumption is a martingale: `E_t c_{t+1} = c_t`. -/
theorem eq_17_4_3 (β R γ : ℝ) (hβR : β * R = 1) (c : ℕ → Ω → ℝ) (t : ℕ)
    (hint : Integrable (c (t + 1)) μ)
    (heul : μ[fun ω => β * R * (γ - c (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => γ - c t ω) :
    μ[c (t + 1) | ℱ t] =ᵐ[μ] c t := by
  refine LS.Overview.eq_1_3_4 β R γ hβR c t hint ?_
  have hfun : (fun ω => β * R * (-2 * (c (t + 1) ω - γ))) =
      (2 : ℝ) • fun ω => β * R * (γ - c (t + 1) ω) := by
    funext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun]
  filter_upwards [condExp_smul (2 : ℝ) (fun ω => β * R * (γ - c (t + 1) ω)) (ℱ t), heul]
    with ω h1 h2
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul, h2]
  ring

open Miao.RationalExpectations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- LS, (17.4.4), p. 768: the **permanent income rule**. With `E_t c_{t+1} = c_t` (17.4.3),
the budget `c_t + b_t = (1 + r)⁻¹ b_{t+1} + y_t`, `b_t` known at `t` and the boundary condition,
`c_t = (r/(1 + r))(−b_t + h_t)`, where `h_t = ∑_j (1 + r)^{−j} E_t y_{t+j}`. -/
theorem eq_17_4_4 (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y b : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hb : ∀ t, E.E t (b t) = b t)
    (hbud : ∀ t, c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖b t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h)) :
    c t = (r / (1 + r)) • (-b t + h) := by
  have hR : (1 + r) ≠ 0 := by positivity
  have hA : ∀ t, E.E t (-b t) = -b t := fun t => by rw [map_neg, hb]
  have hbud' : ∀ t, -b (t + 1) = (1 + r) • (-b t + y t - c t) := fun t => by
    have e : b (t + 1) = (1 + r) • (c t + b t - y t) := by
      rw [hbud t]
      simp only [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR, one_smul]
    rw [e]
    module
  have hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖-b t‖ ^ 2 := by simpa using hbd
  have := LS.Overview.eq_1_3_5 E r hr c y (fun t => -b t) hmart hA hbud' hbd' t h hh
  rw [this, add_comm h]

/-- LS, (17.4.4), p. 768: the hypotheses of `eq_17_4_4` are satisfiable: under perfect
foresight, `y_t = 1`, `b_t = 0`, `c_t = 1` satisfy them, with human wealth `(1 + r)/r`. -/
theorem qd_instance (r : ℝ) (hr : 0 < r) :
    let c : ℕ → ℝ := fun _ => 1
    let y : ℕ → ℝ := fun _ => 1
    let b : ℕ → ℝ := fun _ => 0
    (∀ t, LS.Overview.overview_idSystem.E t (c (t + 1)) = c t) ∧
      (∀ t, LS.Overview.overview_idSystem.E t (b t) = b t) ∧
      (∀ t, c t + b t = (1 + r)⁻¹ • b (t + 1) + y t) ∧
      (Summable fun t => (1 + r)⁻¹ ^ t * ‖b t‖ ^ 2) ∧
      Tendsto (fun N => ∑ j ∈ Finset.range N,
        (1 + r)⁻¹ ^ j • LS.Overview.overview_idSystem.E 0 (y (0 + j))) atTop
        (𝓝 ((1 + r) / r)) := by
  intro c y b
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp [b, y, c], by simp [b], ?_⟩
  have hR : (1 + r) ≠ 0 := by positivity
  have hβ0 : 0 ≤ (1 + r)⁻¹ := by positivity
  have hβ1 : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg := (hasSum_geometric_of_lt_one hβ0 hβ1).tendsto_sum_nat
  have he : (1 - (1 + r)⁻¹)⁻¹ = (1 + r) / r := by
    field_simp; ring_nf; field_simp
  rw [he] at hg
  refine hg.congr fun N => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [y, LS.Overview.overview_idSystem]

/-- LS, (17.4.5), p. 768: substituting (17.4.4) into the budget,
`b_{t+1} = b_t + r h_t − (1 + r) y_t`. -/
theorem eq_17_4_5 (r : ℝ) (hr : 0 < r) (c y b : ℕ → V) (h : V) (t : ℕ)
    (hbud : c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    b (t + 1) = b t + r • h - (1 + r) • y t := by
  have hR : (1 + r) ≠ 0 := by positivity
  have e : b (t + 1) = (1 + r) • (c t + b t - y t) := by
    rw [hbud]
    simp only [add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hR, one_smul]
  rw [e, hrule, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hR]
  module

/-- LS, (17.4.6), p. 768: with permanent income `y^p_t = (r/(1 + r)) h_t`,
`b_{t+1} = b_t + (1 + r)(y^p_t − y_t)`. -/
theorem eq_17_4_6 (r : ℝ) (hr : 0 < r) (c y b : ℕ → V) (h : V) (t : ℕ)
    (hbud : c t + b t = (1 + r)⁻¹ • b (t + 1) + y t)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    b (t + 1) = b t + (1 + r) • ((r / (1 + r)) • h - y t) := by
  have hR : (1 + r) ≠ 0 := by positivity
  rw [eq_17_4_5 r hr c y b h t hbud hrule, smul_sub, smul_smul, mul_div_cancel₀ _ hR]
  abel

/-- LS, p. 768: consumption and debt are cointegrated: `c_t + (r/(1 + r)) b_t = y^p_t`. -/
theorem qd_cointegration (r : ℝ) (c b : ℕ → V) (h : V) (t : ℕ)
    (hrule : c t = (r / (1 + r)) • (-b t + h)) :
    c t + (r / (1 + r)) • b t = (r / (1 + r)) • h := by
  rw [hrule]; module

end LS.SelfInsurance
