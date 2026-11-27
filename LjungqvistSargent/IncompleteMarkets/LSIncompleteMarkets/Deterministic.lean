/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# §18.4: the nonstochastic savings problem when `β(1 + r) < 1`

Ljungqvist and Sargent (LS), §18.3–§18.4, pp. 794–796. With `s_t ≡ s` the household maximises
`∑ β^t u(c_t)` subject to `c_t + a_{t+1} = (1 + r)a_t + ws` (18.3.1b) and `a_{t+1} ≥ −φ`
(18.3.1c), with `β = 1/(1 + ρ)` (p. 794).

* `ds_rate_iff`: `β(1 + r) < 1 ↔ r < ρ` and `β(1 + r) = 1 ↔ r = ρ`.
* `eq_18_4_3`: off the constraint the Euler equation `u′(c_{t+1}) = u′(c_t)/(β(1 + r))` and
  `β(1 + r) < 1` give `u′(c_{t+1}) > u′(c_t)` and `c_{t+1} < c_t` (`u′` strictly decreasing).
* `ds_cons_converges`: a decreasing consumption sequence bounded below (Inada or `c ≥ 0`)
  converges.
* `eq_18_4_4`: at the borrowing limit `a_{t+1} = a_t = −φ`, `c̄ = ws − rφ`.
* `ds_budget_finite`, `eq_18_4_5`: solving (18.3.1b) forward,
  `a₀ = ∑_{t<T}(1 + r)^{−(t+1)}(c_t − ws) + (1 + r)^{−T}a_T`, and if `(1 + r)^{−T}a_T → 0` the
  partial sums of `(1 + r)^{−1}∑(1 + r)^{−t}(c_t − ws)` converge to `a₀`.
* `eq_18_4_6`: nonnegative consumption at the steady state forces `φ ≤ ws/r` (`r > 0`).
* `ds_steady_state_lt`: when `r < ρ` a steady state off the borrowing limit would satisfy the
  Euler equation `u′(c̄) = β(1 + r)u′(c̄)`, impossible; so `ā = −φ`.
* `ds_rollover`: when `β(1 + r) = 1`, constant consumption with the present-value budget gives
  `c = ws + ra₀` and `a_t = a₀` for all `t`: rolling over initial assets is optimal and any `a₀`
  is a stationary value (`ds_rollover_stationary`).
-/

namespace LS.IncompleteMarkets

open Filter Topology Finset

/-- LS, p. 794: with `β = 1/(1 + ρ)`, `ρ > −1` and `1 + r > 0`, `β(1 + r) < 1 ↔ r < ρ` and
`β(1 + r) = 1 ↔ r = ρ`. -/
theorem ds_rate_iff {ρ r : ℝ} (hρ : 0 < 1 + ρ) :
    (1 / (1 + ρ) * (1 + r) < 1 ↔ r < ρ) ∧ (1 / (1 + ρ) * (1 + r) = 1 ↔ r = ρ) := by
  have e : 1 / (1 + ρ) * (1 + r) = (1 + r) / (1 + ρ) := by ring
  rw [e, div_lt_one hρ, div_eq_one_iff_eq hρ.ne']
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **LS, (18.4.3), p. 795**: when `a_{t+1} > −φ` the first-order condition (18.4.2) holds with
equality, `u′(c_{t+1}) = u′(c_t)/(β(1 + r))`; with `0 < β(1 + r) < 1` and `u′(c_t) > 0` this
gives `u′(c_{t+1}) > u′(c_t)`, hence `c_{t+1} < c_t` for `u′` strictly decreasing. -/
theorem eq_18_4_3 {du : ℝ → ℝ} (hdu : StrictAnti du) {β R c c' : ℝ} (hβR : 0 < β * R)
    (hβR1 : β * R < 1) (hpos : 0 < du c) (heuler : du c' = du c / (β * R)) :
    du c < du c' ∧ c' < c := by
  have h1 : du c < du c / (β * R) := by
    rw [lt_div_iff₀ hβR]
    nlinarith
  rw [← heuler] at h1
  exact ⟨h1, hdu.lt_iff_gt.1 h1⟩

/-- LS, p. 795: a monotone decreasing consumption sequence that is bounded below (by an Inada
condition or by `c ≥ 0`) converges. -/
theorem ds_cons_converges {c : ℕ → ℝ} (hc : Antitone c) {b : ℝ} (hb : ∀ t, b ≤ c t) :
    ∃ cbar, b ≤ cbar ∧ Tendsto c atTop (𝓝 cbar) := by
  have hbdd : BddBelow (Set.range c) := ⟨b, by rintro _ ⟨t, rfl⟩; exact hb t⟩
  refine ⟨⨅ t, c t, le_ciInf hb, tendsto_atTop_ciInf hc hbdd⟩

/-- **LS, (18.4.4), p. 795**: at the borrowing limit, `a_{t+1} = a_t = −φ`, the budget (18.3.1b)
gives `c_t = c̄ = ws − rφ`. -/
theorem eq_18_4_4 {c w s r φ : ℝ} (h : c + -φ = w * s + (1 + r) * -φ) : c = w * s - r * φ := by
  linarith

/-- LS, p. 795: solving the budget (18.3.1b) forward `T` periods,
`a₀ = ∑_{t<T} (1 + r)^{−(t+1)}(c_t − ws) + (1 + r)^{−T} a_T`. -/
theorem ds_budget_finite {a c : ℕ → ℝ} {w s r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = w * s + (1 + r) * a t) (T : ℕ) :
    a 0 = ∑ t ∈ range T, ((1 + r) ^ (t + 1))⁻¹ * (c t - w * s) + ((1 + r) ^ T)⁻¹ * a T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ]
    have hT : a T = ((1 + r))⁻¹ * (c T - w * s) + ((1 + r))⁻¹ * a (T + 1) := by
      field_simp
      linarith [hb T]
    rw [hT]
    have hne : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring

/-- **LS, (18.4.5), p. 795**: the present-value budget constraint
`a₀ = (1 + r)^{−1} ∑_{t ≥ 0} (1 + r)^{−t}(c_t − ws)`, the infinite sum being the limit of the
partial sums, valid when `(1 + r)^{−T} a_T → 0`. -/
theorem eq_18_4_5 {a c : ℕ → ℝ} {w s r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = w * s + (1 + r) * a t)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0)) :
    Tendsto (fun T => (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c t - w * s)) atTop
      (𝓝 (a 0)) := by
  have e : ∀ T, (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c t - w * s) =
      a 0 - ((1 + r) ^ T)⁻¹ * a T := by
    intro T
    rw [ds_budget_finite hr hb T, Finset.mul_sum]
    have : ∀ t ∈ range T, (1 + r)⁻¹ * (((1 + r) ^ t)⁻¹ * (c t - w * s)) =
        ((1 + r) ^ (t + 1))⁻¹ * (c t - w * s) := fun t _ => by rw [pow_succ]; field_simp
    rw [Finset.sum_congr rfl this]
    ring
  simp only [e]
  simpa using (tendsto_const_nhds (x := a 0)).sub htv

/-- **LS, (18.4.6), p. 796**: if consumption at the borrowing limit `c̄ = ws − rφ` (18.4.4) must be
nonnegative and `r > 0`, then `φ ≤ ws/r`, the natural debt limit. -/
theorem eq_18_4_6 {w s r φ : ℝ} (hr : 0 < r) (hc : 0 ≤ w * s - r * φ) : φ ≤ w * s / r := by
  rw [le_div_iff₀ hr]
  linarith

/-- LS, p. 796 (converse of (18.4.6)): for `r > 0` every `φ ≤ ws/r` leaves `c̄ = ws − rφ ≥ 0`. -/
theorem ds_natural_iff {w s r φ : ℝ} (hr : 0 < r) : 0 ≤ w * s - r * φ ↔ φ ≤ w * s / r := by
  rw [le_div_iff₀ hr]
  constructor <;> intro h <;> linarith

/-- LS, p. 796: when `β(1 + r) < 1`, a steady state `(ā, c̄)` off the borrowing limit (`ā > −φ`)
would satisfy the Euler equation (18.4.2) with equality, `u′(c̄) = β(1 + r)u′(c̄)`, which is
impossible for `u′(c̄) > 0`; hence the steady-state asset level is `ā = −φ`. -/
theorem ds_steady_state_lt {β R φ abar du : ℝ} (hβR : β * R < 1) (hdu : 0 < du)
    (habar : -φ ≤ abar) (heuler : -φ < abar → du = β * R * du) : abar = -φ := by
  by_contra hne
  have h := heuler (lt_of_le_of_ne habar (Ne.symm hne))
  nlinarith

/-- **LS, p. 796 (the case `β(1 + r) = 1`)**: with `r > 0`, constant consumption `c_t = c`, the
budget (18.3.1b) and the present-value condition `(1 + r)^{−T}a_T → 0`, consumption is
`c = ws + ra₀` and assets are rolled over, `a_t = a₀` for all `t`. -/
theorem ds_rollover {a : ℕ → ℝ} {c w s r : ℝ} (hr : 0 < r)
    (hb : ∀ t, c + a (t + 1) = w * s + (1 + r) * a t)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a T) atTop (𝓝 0)) :
    c = w * s + r * a 0 ∧ ∀ t, a t = a 0 := by
  have hr1 : 0 < 1 + r := by linarith
  have hpv := eq_18_4_5 (c := fun _ => c) hr1 hb htv
  have hgeo : Tendsto (fun T => (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c - w * s))
      atTop (𝓝 ((c - w * s) / r)) := by
    have hq : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hs := (hasSum_geometric_of_lt_one (inv_pos.2 hr1).le hq).tendsto_sum_nat
    have e : ∀ T, (1 + r)⁻¹ * ∑ t ∈ range T, ((1 + r) ^ t)⁻¹ * (c - w * s) =
        (1 + r)⁻¹ * (c - w * s) * ∑ t ∈ range T, (1 + r)⁻¹ ^ t := by
      intro T
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [inv_pow]; ring
    simp only [e]
    have hlim : (1 + r)⁻¹ * (c - w * s) * (1 - (1 + r)⁻¹)⁻¹ = (c - w * s) / r := by
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring_nf
      field_simp
    rw [← hlim]
    exact hs.const_mul _
  have ha0 : a 0 = (c - w * s) / r := tendsto_nhds_unique hpv hgeo
  have hc : c = w * s + r * a 0 := by
    rw [ha0]; field_simp; ring
  refine ⟨hc, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have := hb t
    rw [ih] at this
    linarith

/-- LS, p. 796: when `β(1 + r) = 1`, any `a₀` is a stationary value of assets: the plan
`a_t = a₀`, `c_t = ws + ra₀` satisfies the budget constraint (18.3.1b) at every date. -/
theorem ds_rollover_stationary (a0 w s r : ℝ) (t : ℕ) :
    (w * s + r * a0) + (fun _ : ℕ => a0) (t + 1) = w * s + (1 + r) * (fun _ : ℕ => a0) t := by
  simp only
  ring

end LS.IncompleteMarkets
