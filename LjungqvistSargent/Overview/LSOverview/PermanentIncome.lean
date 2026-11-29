/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import RationalExpectations.Basics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The permanent income consumption rule

Ljungqvist and Sargent (LS), §1.3.1, (1.3.5), p. 5. Conditional expectations are an abstract
`Miao.RationalExpectations.CondExpSystem ℝ V` (Miao, Ch 2): continuous linear maps `E_t` on a
normed space of random variables with `‖E_t‖ ≤ 1` and the law of iterated expectations. Mathlib's
conditional expectations on `L¹` are an instance (`condExpSystemL1_real` in that library).

With `R = 1 + r`, `r > 0`, `β = R⁻¹`:

* `overview_condExp_future`: the martingale property (1.3.4) gives `E_t c_{t+j} = c_t`.
* `overview_budget_telescope`: the budget constraints (1.3.2) give
  `∑_{j<N} β^j c_{t+j} = ∑_{j<N} β^j y_{t+j} + A_t − β^N A_{t+N}`.
* `overview_boundary_tendsto`: the boundary condition `∑_t β^t ‖A_t‖² < ∞` (footnote 2's
  `E_0 ∑ β^t A_t² < ∞`, which implies it for the `L¹` and `L²` norms) gives
  `β^N E_t A_{t+N} → 0`.
* `overview_human_wealth_tendsto`, `eq_1_3_5`: the expected present value of income converges and
  `c_t = (r/(1+r)) (∑_j β^j E_t y_{t+j} + A_t)`; `eq_1_3_5_book`: the book's form
  `c_t = (r/(1+r)) (E_t ∑_j β^j y_{t+j} + A_t)` when the income series converges.
* `overview_certainty_equivalence` and `overview_ricardian`: features (3) and (2) of p. 5 —
  consumption depends on income only through conditional forecasts, and only through their
  present value.
* `overview_idSystem`, `overview_eq_1_3_5_instance`: the identity system (perfect foresight) and
  a plan satisfying every hypothesis.

**Departures.** The book writes `E_t ∑_j`; the derivation yields convergence of `∑_j β^j E_t
y_{t+j}` (a consequence, not an assumption), which equals `E_t ∑_j β^j y_{t+j}` whenever that
series converges. Stationarity of `{y_t}` is not needed.
-/

open Filter Topology

namespace LS.Overview

open Miao.RationalExpectations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- LS, (1.3.4), p. 5: if `E_t c_{t+1} = c_t` for all `t`, then `E_t c_{t+j} = c_t` for all
`j` (law of iterated expectations). -/
theorem overview_condExp_future (E : CondExpSystem ℝ V) (c : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (t j : ℕ) : E.E t (c (t + j)) = c t := by
  induction j with
  | zero =>
    calc E.E t (c (t + 0)) = E.E t (E.E t (c (t + 1))) := by rw [hmart t]; rfl
      _ = E.E t (c (t + 1)) := E.idem t _
      _ = c t := hmart t
  | succ j ih =>
    calc E.E t (c (t + (j + 1))) = E.E t (E.E (t + j) (c (t + j + 1))) := by
          rw [E.tower_le_apply (Nat.le_add_right t j)]; rfl
      _ = c t := by rw [hmart (t + j), ih]

/-- LS, (1.3.2), p. 4, iterated (the step to (1.3.5), p. 5): with `A_{t+1} = R(A_t + y_t − c_t)`
and `β = R⁻¹`, `∑_{j<N} β^j c_{t+j} = ∑_{j<N} β^j y_{t+j} + A_t − β^N A_{t+N}`. -/
theorem overview_budget_telescope (R : ℝ) (hR : R ≠ 0) (c y A : ℕ → V)
    (hbud : ∀ t, A (t + 1) = R • (A t + y t - c t)) (t N : ℕ) :
    ∑ j ∈ Finset.range N, (R⁻¹) ^ j • c (t + j) =
      ∑ j ∈ Finset.range N, (R⁻¹) ^ j • y (t + j) + A t - (R⁻¹) ^ N • A (t + N) := by
  have hc : ∀ s, c s = A s + y s - R⁻¹ • A (s + 1) := by
    intro s
    rw [hbud s, smul_smul, inv_mul_cancel₀ hR, one_smul]
    abel
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hc (t + N), pow_succ, mul_smul,
      smul_sub, smul_add, ← add_assoc t N 1]
    abel

omit [NormedSpace ℝ V] in
/-- LS, footnote 2, p. 5: the boundary condition `∑_t β^t ‖A_t‖² < ∞` with `0 < β ≤ 1` gives
`β^N ‖A_{t+N}‖ → 0`. -/
theorem overview_boundary_tendsto (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (A : ℕ → V)
    (hbd : Summable fun t => β ^ t * ‖A t‖ ^ 2) (t : ℕ) :
    Tendsto (fun N => β ^ N * ‖A (t + N)‖) atTop (𝓝 0) := by
  have ha : Tendsto (fun N => β ^ (t + N) * ‖A (t + N)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := hbd.tendsto_atTop_zero
    have hshift : Tendsto (fun N : ℕ => t + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_left n t) tendsto_id
    exact h0.comp hshift
  have hbt : 0 < β ^ t := pow_pos hβ0 t
  have hsq : Tendsto (fun N => (β ^ N * ‖A (t + N)‖) ^ 2) atTop (𝓝 0) := by
    have hup : Tendsto (fun N => β ^ (t + N) * ‖A (t + N)‖ ^ 2 / β ^ t) atTop (𝓝 0) := by
      simpa using ha.div_const (β ^ t)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun N => sq_nonneg _) (fun N => ?_)
    rw [le_div_iff₀ hbt, pow_add]
    have hN : β ^ N ≤ 1 := pow_le_one₀ hβ0.le hβ1
    have hn : 0 ≤ ‖A (t + N)‖ ^ 2 := sq_nonneg _
    have hbN : 0 ≤ β ^ N := (pow_pos hβ0 N).le
    have : (β ^ N * ‖A (t + N)‖) ^ 2 * β ^ t =
        β ^ N * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2) := by ring
    rw [this]
    have hX : 0 ≤ β ^ t * β ^ N * ‖A (t + N)‖ ^ 2 := by positivity
    calc β ^ N * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2)
        ≤ 1 * (β ^ t * β ^ N * ‖A (t + N)‖ ^ 2) := by gcongr
      _ = β ^ t * β ^ N * ‖A (t + N)‖ ^ 2 := one_mul _
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [Real.sqrt_sq (mul_nonneg (pow_pos hβ0 N).le (norm_nonneg _))]

/-- LS, (1.3.5), p. 5, the human-wealth part: under (1.3.4), (1.3.2), `A_t` known at `t` and
the boundary condition, the expected present value of income `∑_{j<N} β^j E_t y_{t+j}`
converges, to `(1 − β)⁻¹ c_t − A_t`. -/
theorem overview_human_wealth_tendsto (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A : ℕ → V) (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 ((1 - (1 + r)⁻¹)⁻¹ • c t - A t)) := by
  set β := (1 + r)⁻¹ with hβdef
  have hR : (1 + r) ≠ 0 := by positivity
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have key : ∀ N, ∑ j ∈ Finset.range N, β ^ j • E.E t (y (t + j)) =
      (∑ j ∈ Finset.range N, β ^ j) • c t - A t + β ^ N • E.E t (A (t + N)) := by
    intro N
    have h := congrArg (E.E t) (overview_budget_telescope (1 + r) hR c y A hbud t N)
    simp only [map_sum, map_sub, map_add, map_smul] at h
    rw [hA t] at h
    simp only [overview_condExp_future E c hmart t] at h
    rw [Finset.sum_smul]
    rw [h]
    abel
  simp_rw [key]
  have hgeom : Tendsto (fun N => ∑ j ∈ Finset.range N, β ^ j) atTop (𝓝 (1 - β)⁻¹) :=
    (hasSum_geometric_of_lt_one hβ0.le hβ1).tendsto_sum_nat
  have hrest : Tendsto (fun N => β ^ N • E.E t (A (t + N))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (overview_boundary_tendsto β hβ0 hβ1.le A hbd t)
    rw [norm_smul, Real.norm_of_nonneg (pow_pos hβ0 N).le]
    exact mul_le_mul_of_nonneg_left (E.norm_apply_le t _) (pow_pos hβ0 N).le
  have := ((hgeom.smul_const (c t)).sub_const (A t)).add hrest
  simpa using this

/-- LS, (1.3.5), p. 5: under the martingale property (1.3.4), the budget constraints (1.3.2),
`A_t` known at `t` and the boundary condition `∑_t β^t ‖A_t‖² < ∞`, the expected present value
of income `h_t = ∑_j (1+r)^{-j} E_t y_{t+j}` exists and `c_t = (r/(1+r)) (h_t + A_t)`. -/
theorem eq_1_3_5 (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y A : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h)) :
    c t = (r / (1 + r)) • (h + A t) := by
  have hlim := overview_human_wealth_tendsto E r hr c y A hmart hA hbud hbd t
  have he := tendsto_nhds_unique hh hlim
  have hR : (1 + r) ≠ 0 := by positivity
  have h1 : 1 - (1 + r)⁻¹ = r / (1 + r) := by field_simp; ring
  have hne : r / (1 + r) ≠ 0 := by positivity
  rw [he, h1, sub_add_cancel, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- LS, (1.3.5), p. 5, in the book's form: if moreover `∑_{j<N} β^j y_{t+j} → Y_t` (human wealth
as a random variable), then `c_t = (r/(1+r)) (E_t Y_t + A_t)`. -/
theorem eq_1_3_5_book (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r) (c y A : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) (t : ℕ) (Y : V)
    (hY : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • y (t + j)) atTop (𝓝 Y)) :
    c t = (r / (1 + r)) • (E.E t Y + A t) := by
  refine eq_1_3_5 E r hr c y A hmart hA hbud hbd t (E.E t Y) ?_
  have := ((E.E t).continuous.tendsto Y).comp hY
  refine this.congr fun N => ?_
  simp [map_sum, map_smul]

/-- LS, p. 5, feature (3), certainty equivalence: two plans satisfying the hypotheses of (1.3.5)
whose incomes have the same conditional forecasts `E_t y_{t+j}` and whose assets agree at `t`
have the same consumption at `t`; higher-order features of the income distribution (such as
conditional variances) do not matter. -/
theorem overview_certainty_equivalence (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A c' y' A' : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2)
    (hmart' : ∀ t, E.E t (c' (t + 1)) = c' t) (hA' : ∀ t, E.E t (A' t) = A' t)
    (hbud' : ∀ t, A' (t + 1) = (1 + r) • (A' t + y' t - c' t))
    (hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖A' t‖ ^ 2) (t : ℕ)
    (hfor : ∀ j, E.E t (y (t + j)) = E.E t (y' (t + j))) (hAt : A t = A' t) : c t = c' t := by
  have h1 := overview_human_wealth_tendsto E r hr c y A hmart hA hbud hbd t
  have h2 := overview_human_wealth_tendsto E r hr c' y' A' hmart' hA' hbud' hbd' t
  have h1' := h1
  simp_rw [hfor] at h1'
  rw [eq_1_3_5 E r hr c y A hmart hA hbud hbd t _ h1,
    eq_1_3_5 E r hr c' y' A' hmart' hA' hbud' hbd' t _ h2, tendsto_nhds_unique h1' h2, hAt]

/-- LS, p. 5, feature (2), Ricardian equivalence: two income processes (e.g. before and after a
redistribution of lump-sum taxes over time) with the same expected present value at `t`, and the
same assets at `t`, give the same consumption at `t`. -/
theorem overview_ricardian (E : CondExpSystem ℝ V) (r : ℝ) (hr : 0 < r)
    (c y A c' y' A' : ℕ → V)
    (hmart : ∀ t, E.E t (c (t + 1)) = c t) (hA : ∀ t, E.E t (A t) = A t)
    (hbud : ∀ t, A (t + 1) = (1 + r) • (A t + y t - c t))
    (hbd : Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2)
    (hmart' : ∀ t, E.E t (c' (t + 1)) = c' t) (hA' : ∀ t, E.E t (A' t) = A' t)
    (hbud' : ∀ t, A' (t + 1) = (1 + r) • (A' t + y' t - c' t))
    (hbd' : Summable fun t => (1 + r)⁻¹ ^ t * ‖A' t‖ ^ 2) (t : ℕ) (h : V)
    (hh : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y (t + j))) atTop
      (𝓝 h))
    (hh' : Tendsto (fun N => ∑ j ∈ Finset.range N, (1 + r)⁻¹ ^ j • E.E t (y' (t + j))) atTop
      (𝓝 h)) (hAt : A t = A' t) : c t = c' t := by
  rw [eq_1_3_5 E r hr c y A hmart hA hbud hbd t h hh,
    eq_1_3_5 E r hr c' y' A' hmart' hA' hbud' hbd' t h hh', hAt]

/-- The identity conditional-expectation system on `ℝ` (perfect foresight), an instance of
`CondExpSystem`. -/
noncomputable def overview_idSystem : CondExpSystem ℝ ℝ where
  E := fun _ => ContinuousLinearMap.id ℝ ℝ
  norm_le := fun _ => ContinuousLinearMap.norm_id_le
  tower_le := fun _ _ _ => ContinuousLinearMap.id_comp _
  tower_ge := fun _ _ _ => ContinuousLinearMap.id_comp _

/-- LS, (1.3.5), p. 5, a concrete instance of the hypotheses: under perfect foresight, income
`y_t = 1`, assets `A_t = 0` and consumption `c_t = 1` satisfy (1.3.4), (1.3.2) and the boundary
condition, and (1.3.5) holds with human wealth `(1 + r)/r`. -/
theorem overview_eq_1_3_5_instance (r : ℝ) (hr : 0 < r) :
    let c : ℕ → ℝ := fun _ => 1
    let y : ℕ → ℝ := fun _ => 1
    let A : ℕ → ℝ := fun _ => 0
    (∀ t, overview_idSystem.E t (c (t + 1)) = c t) ∧ (∀ t, overview_idSystem.E t (A t) = A t) ∧
      (∀ t, A (t + 1) = (1 + r) • (A t + y t - c t)) ∧
      (Summable fun t => (1 + r)⁻¹ ^ t * ‖A t‖ ^ 2) ∧
      ∀ t, c t = (r / (1 + r)) • ((1 + r) / r + A t) := by
  intro c y A
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => by simp [A, y, c], ?_, fun _ => ?_⟩
  · simp [A]
  · have : (1 + r) ≠ 0 := by positivity
    simp only [c, A, smul_eq_mul, add_zero]
    field_simp

end LS.Overview
