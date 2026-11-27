/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSIncompleteMarkets.Deterministic
import IncompleteMarkets.BWHousehold
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# §18.5: natural and ad hoc borrowing limits; cash on hand

Ljungqvist and Sargent (LS), §18.5–§18.5.1, pp. 797–798.

* `bl_budget_finite`: solving the budget `c_t + a_{t+1} = ws_t + (1 + r)a_t` forward,
  `a_t = ∑_{j<T}(1 + r)^{−(j+1)}(c_{t+j} − ws_{t+j}) + (1 + r)^{−T}a_{t+T}`.
* `eq_18_5_1`: with `c ≥ 0` and `(1 + r)^{−T}a_{t+T} → 0`,
  `a_t ≥ −(1 + r)^{−1}∑_j ws_{t+j}(1 + r)^{−j}`.
* `eq_18_5_2`: for every income sequence with `s ≥ s̄₁` the right side is at most `−s̄₁w/r`, with
  equality for the constant sequence `s ≡ s̄₁`; so the bound holds for all sequences iff
  `a_t ≥ −s̄₁w/r` (`bl_natural_iff`).
* `eq_18_5_4`: `φ = min(b, s̄₁w/r)` is at most both the ad hoc and the natural limit; any solution
  of the household's Bellman equation has `rφ ≤ ws(s)` in every state (Miao's
  `bw_natural_limit`, `bl_bellman_natural`).
* `bl_cash_on_hand`, `eq_18_5_5`: `z_t = ws_t + (1 + r)a_t + φ = ws_t + (1 + r)â_t − rφ` with
  `â = a + φ`, and the budget set in `(a, a′ ≥ −φ)` is the budget set (18.5.5a)–(18.5.5b) in
  `(z, â′ ≥ 0)`.
* `eq_18_5_6`: when `P` has identical rows (i.i.d. `s`), the objective of (18.5.6) does not
  depend on `s_t`, so neither do the value function nor the decision rule (`bl_iid_value`).
-/

namespace LS.IncompleteMarkets

open Filter Topology Finset

/-- LS, p. 797: the budget solved forward `T` periods from date `t`. -/
theorem bl_budget_finite {a c y : ℕ → ℝ} {r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = y t + (1 + r) * a t) (t T : ℕ) :
    a t = ∑ j ∈ range T, ((1 + r) ^ (j + 1))⁻¹ * (c (t + j) - y (t + j)) +
      ((1 + r) ^ T)⁻¹ * a (t + T) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [ih, Finset.sum_range_succ]
    have hT : a (t + T) = ((1 + r))⁻¹ * (c (t + T) - y (t + T)) +
        ((1 + r))⁻¹ * a (t + (T + 1)) := by
      rw [← add_assoc]
      field_simp
      linarith [hb (t + T)]
    rw [hT]
    have hne : (1 + r) ^ T ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring

/-- **LS, (18.5.1), p. 797**: imposing `c_t ≥ 0` and solving the budget forward, if
`(1 + r)^{−T}a_{t+T} → 0` and the present value of income `∑_j y_{t+j}(1 + r)^{−j}` (with
`y = ws`) has sum `S`, then `a_t ≥ −S/(1 + r)`. -/
theorem eq_18_5_1 {a c y : ℕ → ℝ} {r : ℝ} (hr : 0 < 1 + r)
    (hb : ∀ t, c t + a (t + 1) = y t + (1 + r) * a t) (hc : ∀ t, 0 ≤ c t) (t : ℕ)
    (htv : Tendsto (fun T => ((1 + r) ^ T)⁻¹ * a (t + T)) atTop (𝓝 0)) {S : ℝ}
    (hS : HasSum (fun j => y (t + j) * ((1 + r) ^ j)⁻¹) S) :
    -(1 / (1 + r)) * S ≤ a t := by
  have hlow : ∀ T, -(1 / (1 + r)) * ∑ j ∈ range T, y (t + j) * ((1 + r) ^ j)⁻¹ +
      ((1 + r) ^ T)⁻¹ * a (t + T) ≤ a t := by
    intro T
    rw [bl_budget_finite hr hb t T, Finset.mul_sum]
    have : ∀ j ∈ range T, -(1 / (1 + r)) * (y (t + j) * ((1 + r) ^ j)⁻¹) ≤
        ((1 + r) ^ (j + 1))⁻¹ * (c (t + j) - y (t + j)) := by
      intro j _
      have hp : 0 < ((1 + r) ^ (j + 1))⁻¹ := inv_pos.2 (pow_pos hr _)
      have e : -(1 / (1 + r)) * (y (t + j) * ((1 + r) ^ j)⁻¹) =
          ((1 + r) ^ (j + 1))⁻¹ * (-y (t + j)) := by rw [pow_succ]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [hc (t + j)]) hp.le
    linarith [Finset.sum_le_sum this]
  have hlim : Tendsto (fun T => -(1 / (1 + r)) * ∑ j ∈ range T, y (t + j) * ((1 + r) ^ j)⁻¹ +
      ((1 + r) ^ T)⁻¹ * a (t + T)) atTop (𝓝 (-(1 / (1 + r)) * S + 0)) :=
    (hS.tendsto_sum_nat.const_mul _).add htv
  rw [add_zero] at hlim
  exact le_of_tendsto' hlim hlow

/-- The present value of the constant income `ws̄₁`, `(1 + r)^{−1}∑_j ws̄₁(1 + r)^{−j} = s̄₁w/r`
(`r > 0`). -/
theorem bl_pv_const {w s1 r : ℝ} (hr : 0 < r) :
    HasSum (fun j : ℕ => w * s1 * ((1 + r) ^ j)⁻¹) (w * s1 * ((1 + r) / r)) := by
  have hq : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (hasSum_geometric_of_lt_one (inv_pos.2 (by linarith : (0 : ℝ) < 1 + r)).le hq).mul_left
    (w * s1)
  have e : (1 - (1 + r)⁻¹)⁻¹ = (1 + r) / r := by
    have : (1 : ℝ) + r ≠ 0 := by linarith
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    ring_nf
    field_simp
  rw [e] at h
  simpa only [inv_pow] using h

/-- **LS, (18.5.2), p. 797**: for every income sequence with `s_{t+j} ≥ s̄₁` (and `w ≥ 0`),
the bound (18.5.1) is at most `−s̄₁w/r`; for the constant sequence `s ≡ s̄₁` it equals
`−s̄₁w/r`. Requiring (18.5.1) for all income sequences is therefore `a_t ≥ −s̄₁w/r`. -/
theorem eq_18_5_2 {w s1 r : ℝ} (hr : 0 < r) (hw : 0 ≤ w) {s : ℕ → ℝ} (hs : ∀ j, s1 ≤ s j)
    {S : ℝ} (hS : HasSum (fun j => w * s j * ((1 + r) ^ j)⁻¹) S) :
    -(1 / (1 + r)) * S ≤ -(s1 * w / r) ∧
      -(1 / (1 + r)) * (w * s1 * ((1 + r) / r)) = -(s1 * w / r) := by
  have hr1 : (0 : ℝ) < 1 + r := by linarith
  have hle : w * s1 * ((1 + r) / r) ≤ S := by
    refine hasSum_le (fun j => ?_) (bl_pv_const hr) hS
    have hp : 0 ≤ ((1 + r) ^ j)⁻¹ := (inv_pos.2 (pow_pos hr1 _)).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs j) hw) hp
  have e : -(1 / (1 + r)) * (w * s1 * ((1 + r) / r)) = -(s1 * w / r) := by
    field_simp
  refine ⟨?_, e⟩
  rw [← e]
  have : 0 < 1 / (1 + r) := by positivity
  nlinarith

/-- LS, p. 797: requiring `a ≥ −(1 + r)^{−1}PV(ws)` for every income sequence with values at
least `s̄₁` is equivalent to the natural limit `a ≥ −s̄₁w/r`. -/
theorem bl_natural_iff {w s1 r a : ℝ} (hr : 0 < r) (hw : 0 ≤ w) :
    (∀ s : ℕ → ℝ, (∀ j, s1 ≤ s j) → ∀ S, HasSum (fun j => w * s j * ((1 + r) ^ j)⁻¹) S →
      -(1 / (1 + r)) * S ≤ a) ↔ -(s1 * w / r) ≤ a := by
  constructor
  · intro h
    have := h (fun _ => s1) (fun _ => le_rfl) _ (bl_pv_const hr)
    rwa [(eq_18_5_2 hr hw (s := fun _ => s1) (fun _ => le_rfl) (bl_pv_const hr)).2] at this
  · intro ha s hs S hS
    exact (eq_18_5_2 hr hw hs hS).1.trans ha

/-- **LS, (18.5.3)–(18.5.4), p. 797**: the debt limit `φ = min(b, s̄₁w/r)` is at most both the
ad hoc limit `b` and the natural limit `s̄₁w/r`, and equals the natural limit when `b` is
large. -/
theorem eq_18_5_4 (b s1 w r : ℝ) :
    min b (s1 * w / r) ≤ b ∧ min b (s1 * w / r) ≤ s1 * w / r ∧
      (s1 * w / r ≤ b → min b (s1 * w / r) = s1 * w / r) :=
  ⟨min_le_left _ _, min_le_right _ _, fun h => min_eq_right h⟩

/-- LS, p. 797 (feasibility of repaying for sure): if the household's Bellman equation (Miao's
form (17.4) with endowment `y(s) = ws(s)`) has a solution with debt limit `φ`, then consumption
at the limit is nonnegative in every state: `rφ ≤ ws(s)`, i.e. `φ ≤ ws̄₁/r` for `r > 0`. -/
theorem bl_bellman_natural {E : Type*} [MeasurableSpace E]
    {H : Miao.IncompleteMarkets.BWEconomy E} {r φ : ℝ} {y : E → ℝ} {V g : ℝ → E → ℝ}
    (h : H.Bellman r φ y V g) (hr : 0 < r) (s : E) : φ ≤ y s / r := by
  rw [le_div_iff₀ hr]
  have := Miao.IncompleteMarkets.bw_natural_limit h s
  linarith

/-- LS, p. 798: cash on hand `z_t = ws_t + (1 + r)a_t + φ` equals `ws_t + (1 + r)â_t − rφ` with
`â_t = a_t + φ`. -/
theorem bl_cash_on_hand (w s r a φ : ℝ) :
    w * s + (1 + r) * a + φ = w * s + (1 + r) * (a + φ) - r * φ := by ring

/-- **LS, (18.5.5a)–(18.5.5b), p. 798**: in terms of `â = a + φ` and `z = ws + (1 + r)â − rφ`
the budget set `c + a′ ≤ (1 + r)a + ws`, `a′ ≥ −φ` is `c + â′ ≤ z`, `â′ ≥ 0`, and next period's
cash on hand is `z′ = ws′ + (1 + r)â′ − rφ`. -/
theorem eq_18_5_5 (w s s' r a a' c φ : ℝ) :
    ((c + a' ≤ (1 + r) * a + w * s ∧ -φ ≤ a') ↔
      (c + (a' + φ) ≤ w * s + (1 + r) * (a + φ) - r * φ ∧ 0 ≤ a' + φ)) ∧
    w * s' + (1 + r) * a' + φ = w * s' + (1 + r) * (a' + φ) - r * φ := by
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩,
    by ring⟩

/-- The objective of the Bellman equation (18.5.6) with `m` employment states:
`u(z − â′) + β∑_j P(i, j)v(ws̄_j + (1 + r)â′ − rφ, j)`. -/
noncomputable def blObjective {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ)
    (P : Fin m → Fin m → ℝ) (v : ℝ → Fin m → ℝ) (z : ℝ) (i : Fin m) (ah : ℝ) : ℝ :=
  u (z - ah) + β * ∑ j, P i j * v (w * sbar j + (1 + r) * ah - r * φ) j

/-- **LS, (18.5.6), p. 798**: if `P` has identical rows (`s` i.i.d.), the objective of the
Bellman equation does not depend on the current employment state: `s_t` is purely an
information variable for `s_{t+1}`. -/
theorem eq_18_5_6 {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ) {P : Fin m → Fin m → ℝ}
    (hiid : ∀ i i', P i = P i') (v : ℝ → Fin m → ℝ) (z : ℝ) (i i' : Fin m) :
    blObjective u β w r φ sbar P v z i = blObjective u β w r φ sbar P v z i' := by
  funext ah
  simp only [blObjective, hiid i i']

/-- LS, p. 798: with i.i.d. `s`, any solution of (18.5.6) (the value is the supremum of the
objective over `â′ ∈ [0, z]`) is independent of `s`, `v(z, s) = v(z, s′)`, and so are the
maximisers (the decision rule `A(z, s)` of (18.5.7)). -/
theorem bl_iid_value {m : ℕ} (u : ℝ → ℝ) (β w r φ : ℝ) (sbar : Fin m → ℝ)
    {P : Fin m → Fin m → ℝ} (hiid : ∀ i i', P i = P i') {v : ℝ → Fin m → ℝ}
    (hv : ∀ z i, v z i = sSup (blObjective u β w r φ sbar P v z i '' Set.Icc 0 z))
    (z : ℝ) (i i' : Fin m) :
    v z i = v z i' ∧ ∀ ah, (blObjective u β w r φ sbar P v z i ah = v z i ↔
      blObjective u β w r φ sbar P v z i' ah = v z i') := by
  have h := eq_18_5_6 u β w r φ sbar hiid v z i i'
  have hv' : v z i = v z i' := by rw [hv z i, hv z i', h]
  exact ⟨hv', fun ah => by rw [h, hv']⟩

end LS.IncompleteMarkets
