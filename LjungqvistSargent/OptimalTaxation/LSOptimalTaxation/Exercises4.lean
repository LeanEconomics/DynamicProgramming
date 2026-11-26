/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Exercises 16.7–16.9: comparing and replicating tax systems (LS, pp. 746–749)

Ljungqvist and Sargent (LS), end-of-chapter exercises of Chapter 16. Throughout, `R_t = r_t + 1 − δ`
is the gross return on capital, `D_t = (1 − τ_t^k)r_t + 1 − δ` its after-tax version.

* **Exercise 16.7**: labour and wealth taxes `{τⁿ, τ^a}` versus consumption and wealth taxes
  `{τ̃^c, τ̃^a}`, with `τ_0 = 0` and `b_0 = 0`. (b) In a steady state of the Ramsey plan the
  wealth tax is zero (`exercise_16_7_b`). (a, c, d) At the respective household prices the
  terms of both households' present-value budgets equal `βᵗ[u_c c − u_ℓ n]/u_c(0)`, so the two
  Ramsey problems have the same implementability condition and the same feasibility constraint,
  hence the same Ramsey allocation (`exercise_16_7_d`). (e) Supporting the same allocation
  requires `τ̃_t^c = τ_tⁿ/(1 − τ_tⁿ)` and
  `1 − τ̃_{t+1}^a = (1 − τ_{t+1}^a)(1 − τ_tⁿ)/(1 − τ_{t+1}ⁿ)` (`exercise_16_7_e`). (f) The
  second economy's prices are `q̃_t = (1 − τ_tⁿ)q_t` and its household budget is, term by term,
  the first economy's (`exercise_16_7_f`); in each economy the government's present-value
  budget is the household's one given feasibility.
* **Exercises 16.8 and 16.9**: with three taxes `{τ^c, τⁿ, τ^k}` the household's conditions
  involve only the wedges `(1 − τ_tⁿ)/(1 + τ_t^c)` and `D_{t+1}(1 + τ_t^c)/(1 + τ_{t+1}^c)`. Any
  path of capital taxes `τ'^k` can therefore replicate a given equilibrium, with
  `1 + τ_t'^c = κ(1 + τ_t^c)∏_{s=1}^t D_s'/D_s`, `1 − τ_t'ⁿ = (1 − τ_tⁿ)(1 + τ_t'^c)/(1 + τ_t^c)`
  and `κ` the ratio of the initial wealths (`exercise_16_8_a`): the Ramsey tax system is not
  unique. With `τ^c = 0`, `τⁿ = τ̂ⁿ`, `τ^k = τ̂^k` and `τ'^k = 0` this is part (b)
  (`exercise_16_8_b`); the replicating consumption tax rises and the labour tax falls every
  period (`exercise_16_8_c`). Conversely, freezing `τ^k = τ̂^k > 0` the Ramsey allocation is
  still implementable (Exercise 16.9(c), `exercise_16_8_a`), but once the Ramsey plan is
  stationary (`τ^k = 0`, constant `τ^c`) the required `1 + τ'^c` falls geometrically to zero
  (`exercise_16_9_c`).

The printed present-value budgets of Exercises 16.8 and 16.9 contain `r_0(1 − τ_t^k)`; the
initial wealth term is `[r_0(1 − τ_0^k) + 1 − δ]k_0 + b_0`.
-/

namespace LS.OptimalTaxation

open Filter Topology

/-- LS, Exercise 16.7(b), p. 747: in a steady state the Ramsey condition (16.5.9a) with constant
`V_c ≠ 0` gives `1 = β(F_k + 1 − δ)`; the household's Euler equation with the wealth tax,
`u_c = βu_c(1 − τ^a)(r + 1 − δ)` with `r = F_k` and `u_c ≠ 0`, then gives `τ^a = 0`. -/
theorem exercise_16_7_b {β δ Vc uc Fk τa : ℝ} (hV : Vc ≠ 0) (huc : uc ≠ 0)
    (h9a : Vc = β * Vc * (Fk + 1 - δ)) (heul : uc = β * uc * ((1 - τa) * (Fk + 1 - δ))) :
    τa = 0 := by
  have e1 : β * (Fk + 1 - δ) = 1 := by
    have : Vc * (β * (Fk + 1 - δ) - 1) = 0 := by linear_combination -h9a
    linarith [(mul_eq_zero.1 this).resolve_left hV]
  have e2 : uc * τa * (β * (Fk + 1 - δ)) = uc * (β * (Fk + 1 - δ)) - uc := by
    linear_combination heul
  rw [e1] at e2
  have : uc * τa = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left huc

/-- LS, Exercise 16.7(a, c, d), pp. 747: in the first economy the household's conditions give
`q_t = βᵗu_c(t)/u_c(0)` and `u_ℓ/u_c = (1 − τ_tⁿ)w_t`; in the second economy
`q̃_t = βᵗu_c(t)/((1 + τ̃_t^c)u_c(0))` (with `τ̃_0^c = 0`) and `u_ℓ/u_c = w_t/(1 + τ̃_t^c)`. For
the same allocation both budget terms equal `βᵗ[u_c c_t − u_ℓ n_t]/u_c(0)`:
`q_t[c_t − (1 − τ_tⁿ)w_t n_t] = q̃_t[(1 + τ̃_t^c)c_t − w_t n_t]`. With `τ_0 = 0`, `b_0 = 0` both
initial wealths are `(r_0 + 1 − δ)k_0`, so the two implementability conditions coincide. -/
theorem exercise_16_7_d {β uc0 uc ul c n w τn τc q q' : ℝ} (t : ℕ) (huc0 : uc0 ≠ 0)
    (huc : uc ≠ 0) (h1 : 1 + τc ≠ 0) (hq : q = β ^ t * uc / uc0)
    (hq' : q' = β ^ t * uc / ((1 + τc) * uc0)) (hw : ul / uc = (1 - τn) * w)
    (hw' : ul / uc = w / (1 + τc)) :
    q * (c - (1 - τn) * w * n) = β ^ t * (uc * c - ul * n) / uc0 ∧
      q' * ((1 + τc) * c - w * n) = β ^ t * (uc * c - ul * n) / uc0 := by
  have hul : ul = uc * ((1 - τn) * w) := by rw [← hw]; field_simp
  have hul' : ul * (1 + τc) = uc * w := by
    have := hw'; field_simp at this; linarith
  constructor
  · rw [hq, hul]; field_simp
  · rw [hq']
    field_simp
    linear_combination (β ^ t * n) * hul'

/-- LS, Exercise 16.7(e), p. 747: if the same allocation and factor prices satisfy the first
economy's conditions `u_ℓ/u_c = (1 − τ_tⁿ)w_t`,
`u_c(t) = βu_c(t+1)(1 − τ_{t+1}^a)R_{t+1}` and the second economy's
`u_ℓ/u_c = w_t/(1 + τ̃_t^c)`,
`u_c(t)/(1 + τ̃_t^c) = βu_c(t+1)(1 − τ̃_{t+1}^a)R_{t+1}/(1 + τ̃_{t+1}^c)`, then
`τ̃_t^c = τ_tⁿ/(1 − τ_tⁿ)` and `1 − τ̃_{t+1}^a = (1 − τ_{t+1}^a)(1 − τ_tⁿ)/(1 − τ_{t+1}ⁿ)`. -/
theorem exercise_16_7_e {β uc uc1 ul ul1 w w1 R1 τn τn1 τa1 τc τc1 τ'a1 : ℝ} (hβ : β ≠ 0)
    (huc1 : uc1 ≠ 0) (hw0 : w ≠ 0) (hw10 : w1 ≠ 0) (hR : R1 ≠ 0)
    (hn : 1 - τn ≠ 0) (hn1 : 1 - τn1 ≠ 0) (h1 : 1 + τc ≠ 0) (h11 : 1 + τc1 ≠ 0)
    (hw : ul / uc = (1 - τn) * w) (hw1 : ul1 / uc1 = (1 - τn1) * w1)
    (hw' : ul / uc = w / (1 + τc)) (hw1' : ul1 / uc1 = w1 / (1 + τc1))
    (heul : uc = β * uc1 * ((1 - τa1) * R1))
    (heul' : uc / (1 + τc) = β * uc1 * ((1 - τ'a1) * R1) / (1 + τc1)) :
    τc = τn / (1 - τn) ∧ 1 - τ'a1 = (1 - τa1) * (1 - τn) / (1 - τn1) := by
  have key : ∀ {x y z : ℝ}, x ≠ 0 → 1 - y ≠ 0 → 1 + z ≠ 0 → (1 - y) * x = x / (1 + z) →
      1 + z = 1 / (1 - y) := by
    intro x y z hx hy hz h
    field_simp at h ⊢
    linarith
  have e0 := key hw0 hn h1 (hw.symm.trans hw')
  have e1 := key hw10 hn1 h11 (hw1.symm.trans hw1')
  constructor
  · rw [eq_div_iff hn]
    have := e0; field_simp at this; linarith
  · rw [e0, e1] at heul'
    rw [heul] at heul'
    field_simp at heul'
    rw [eq_div_iff hn1]
    linarith

/-- LS, Exercise 16.7(f), p. 747: with `q̃_t = (1 − τ_tⁿ)q_t` and `1 + τ̃_t^c = 1/(1 − τ_tⁿ)`, the
second household's budget term equals the first one's:
`q̃_t[(1 + τ̃_t^c)c_t − w_t n_t] = q_t[c_t − (1 − τ_tⁿ)w_t n_t]`. -/
theorem exercise_16_7_f {q q' c n w τn τc : ℝ} (hn : 1 - τn ≠ 0) (hq : q' = (1 - τn) * q)
    (hc : 1 + τc = 1 / (1 - τn)) :
    q' * ((1 + τc) * c - w * n) = q * (c - (1 - τn) * w * n) := by
  rw [hq, hc]
  field_simp

/-- LS, Exercise 16.8(a), p. 748 (and 16.9(c)): replication of an equilibrium by any capital
tax path. Let `D_t = (1 − τ_t^k)r_t + 1 − δ` and `D'_t = (1 − τ_t'^k)r_t + 1 − δ` be nonzero,
`q_t = ∏_{s=1}^t D_s⁻¹` and `q'_t = ∏_{s=1}^t D_s'⁻¹` the Arrow–Debreu prices, and define
`1 + τ_t'^c = κ(1 + τ_t^c)∏_{s=1}^t D'_s/D_s` (`κ ≠ 0`) and
`1 − τ_t'ⁿ = (1 − τ_tⁿ)(1 + τ_t'^c)/(1 + τ_t^c)`. Then the household's conditions under
`(τ^c, τⁿ, τ^k)` hold under `(τ'^c, τ'ⁿ, τ'^k)`, and `q'_t(1 + τ_t'^c) = κq_t(1 + τ_t^c)`, so the
budget `∑q(1 + τ^c)c = ∑q(1 − τⁿ)wn + W_0` becomes `∑q'(1 + τ'^c)c = ∑q'(1 − τ'ⁿ)wn + κW_0`;
with `κ = W_0'/W_0` the right side is the initial wealth under `τ_0'^k`. -/
theorem exercise_16_8_a {β κ W0 C Y : ℝ} {uc ul w c n D D' τc τn τc' τn' q q' : ℕ → ℝ}
    (hκ : κ ≠ 0) (hD : ∀ t, D t ≠ 0) (hD' : ∀ t, D' t ≠ 0) (h1 : ∀ t, 1 + τc t ≠ 0)
    (hc' : ∀ t, 1 + τc' t = κ * (1 + τc t) * ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)))
    (hn' : ∀ t, 1 - τn' t = (1 - τn t) * (1 + τc' t) / (1 + τc t))
    (hq : ∀ t, q t = ∏ i ∈ Finset.range t, (D (i + 1))⁻¹)
    (hq' : ∀ t, q' t = ∏ i ∈ Finset.range t, (D' (i + 1))⁻¹)
    (hintra : ∀ t, ul t / uc t = (1 - τn t) * w t / (1 + τc t))
    (hinter : ∀ t, uc t / (1 + τc t) = β * uc (t + 1) / (1 + τc (t + 1)) * D (t + 1))
    (hC : HasSum (fun t => q t * (1 + τc t) * c t) C)
    (hY : HasSum (fun t => q t * (1 - τn t) * w t * n t) Y) (hbud : C = Y + W0) :
    (∀ t, ul t / uc t = (1 - τn' t) * w t / (1 + τc' t)) ∧
      (∀ t, uc t / (1 + τc' t) = β * uc (t + 1) / (1 + τc' (t + 1)) * D' (t + 1)) ∧
      (∀ t, q' t * (1 + τc' t) = κ * (q t * (1 + τc t))) ∧
      HasSum (fun t => q' t * (1 + τc' t) * c t) (κ * C) ∧
      HasSum (fun t => q' t * (1 - τn' t) * w t * n t) (κ * Y) ∧ κ * C = κ * Y + κ * W0 := by
  have hP : ∀ t, ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)) ≠ 0 := fun t =>
    Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (hD' _) (hD _)
  have h1' : ∀ t, 1 + τc' t ≠ 0 := fun t => by
    rw [hc' t]; exact mul_ne_zero (mul_ne_zero hκ (h1 t)) (hP t)
  have hwedge : ∀ t, (1 - τn' t) / (1 + τc' t) = (1 - τn t) / (1 + τc t) := fun t => by
    rw [hn' t]; field_simp [h1' t, h1 t]
  have hprice : ∀ t, q' t * (1 + τc' t) = κ * (q t * (1 + τc t)) := by
    intro t
    rw [hq' t, hc' t, hq t]
    have e : (∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
        ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)) = ∏ i ∈ Finset.range t, (D (i + 1))⁻¹ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by field_simp [hD' (i + 1), hD (i + 1)]
    calc (∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
          (κ * (1 + τc t) * ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1)))
        = κ * (1 + τc t) * ((∏ i ∈ Finset.range t, (D' (i + 1))⁻¹) *
          ∏ i ∈ Finset.range t, (D' (i + 1) / D (i + 1))) := by ring
      _ = _ := by rw [e]; ring
  refine ⟨fun t => ?_, fun t => ?_, hprice, ?_, ?_, by rw [hbud]; ring⟩
  · rw [hintra t, mul_div_right_comm, mul_div_right_comm (1 - τn' t), hwedge t]
  · have hs : 1 + τc' (t + 1) = (1 + τc' t) * ((1 + τc (t + 1)) / (1 + τc t)) *
        (D' (t + 1) / D (t + 1)) := by
      rw [hc' (t + 1), hc' t, Finset.prod_range_succ]
      field_simp [h1 t]
    rw [hs]
    have e := hinter t
    have hb : uc t = β * uc (t + 1) * (1 + τc t) / (1 + τc (t + 1)) * D (t + 1) := by
      rw [div_eq_iff (h1 t)] at e; rw [e]; field_simp [h1 (t + 1)]
    rw [hb]
    field_simp [h1 t, h1 (t + 1), h1' t, hD (t + 1), hD' (t + 1)]
  · have := hC.mul_left κ
    convert this using 1
    funext t
    rw [hprice t]; ring
  · have := hY.mul_left κ
    convert this using 1
    funext t
    have e : q' t * (1 - τn' t) = κ * (q t * (1 - τn t)) := by
      have h := hprice t
      rw [hn' t]
      field_simp [h1 t] at h ⊢
      linear_combination (1 - τn t) * h
    rw [e]; ring

/-- LS, Exercise 16.8(b), p. 748: from `τ^c = 0`, `τⁿ = τ̂ⁿ`, `τ^k = τ̂^k` to `τ'^k = 0`: the
replicating taxes are `1 + τ_t'^c = κ∏_{s=1}^t R_s/((1 − τ̂^k)r_s + 1 − δ)` and
`1 − τ_t'ⁿ = (1 − τ̂ⁿ)(1 + τ_t'^c)`, and they support the same allocation
(`exercise_16_8_a` with these taxes). -/
theorem exercise_16_8_b {δ κ τnh τkh : ℝ} {r τc' τn' : ℕ → ℝ}
    (hc' : ∀ t, 1 + τc' t = κ * ∏ i ∈ Finset.range t,
      ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)))
    (hn' : ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t)) :
    (∀ t, 1 + τc' t = κ * (1 + 0) * ∏ i ∈ Finset.range t,
      (((1 - 0) * r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ))) ∧
      ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t) / (1 + 0) := by
  constructor
  · intro t; rw [hc' t]; simp
  · intro t; rw [hn' t]; simp

/-- LS, Exercise 16.8(c), p. 748: if `0 < τ̂^k`, `r_t > 0`, `(1 − τ̂^k)r_t + 1 − δ > 0`, `κ > 0` and
`τ̂ⁿ < 1`, the replicating consumption tax strictly rises and the labour tax strictly falls:
a constant capital tax is a growing tax on later consumption relative to earlier. -/
theorem exercise_16_8_c {δ κ τnh τkh : ℝ} {r τc' τn' : ℕ → ℝ} (hκ : 0 < κ) (hτk : 0 < τkh)
    (hτn : τnh < 1) (hr : ∀ t, 0 < r t) (hD : ∀ t, 0 < (1 - τkh) * r t + 1 - δ)
    (hc' : ∀ t, 1 + τc' t = κ * ∏ i ∈ Finset.range t,
      ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)))
    (hn' : ∀ t, 1 - τn' t = (1 - τnh) * (1 + τc' t)) (t : ℕ) :
    τc' t < τc' (t + 1) ∧ τn' (t + 1) < τn' t := by
  have hρ : ∀ i, 1 < (r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ) := fun i => by
    rw [one_lt_div (hD _)]
    nlinarith [hr (i + 1)]
  have hP : 0 < ∏ i ∈ Finset.range t, ((r (i + 1) + 1 - δ) / ((1 - τkh) * r (i + 1) + 1 - δ)) :=
    Finset.prod_pos fun i _ => lt_trans one_pos (hρ i)
  have hlt : 1 + τc' t < 1 + τc' (t + 1) := by
    rw [hc' t, hc' (t + 1), Finset.prod_range_succ]
    have := mul_lt_mul_of_pos_left (hρ t) (mul_pos hκ hP)
    linarith
  refine ⟨by linarith, ?_⟩
  have := mul_lt_mul_of_pos_left hlt (sub_pos.2 hτn)
  have e1 := hn' t
  have e2 := hn' (t + 1)
  linarith

/-- LS, Exercise 16.9(c), p. 749: freezing `τ^k = τ̂^k`, replicate a Ramsey plan that from
date `T` on has `τ^k = 0` and constant `τ^c`. Then
`1 + τ'^c_{T+j} = (1 + τ'^c_T)ρʲ` with `ρ = ((1 − τ̂^k)r + 1 − δ)/(r + 1 − δ)`; for `τ̂^k > 0`,
`r > 0` and `(1 − τ̂^k)r + 1 − δ > 0`, `ρ ∈ (0, 1)` and `1 + τ'^c` falls to zero: implementing
the Ramsey allocation with a frozen positive capital tax requires consumption subsidies
approaching 100%. -/
theorem exercise_16_9_c {δ τkh r : ℝ} {T : ℕ} {τc' : ℕ → ℝ} (hτk : 0 < τkh) (hr : 0 < r)
    (hD : 0 < (1 - τkh) * r + 1 - δ)
    (hrec : ∀ j, 1 + τc' (T + j + 1) =
      (1 + τc' (T + j)) * (((1 - τkh) * r + 1 - δ) / ((1 - 0) * r + 1 - δ))) :
    (∀ j, 1 + τc' (T + j) = (1 + τc' T) * (((1 - τkh) * r + 1 - δ) / (r + 1 - δ)) ^ j) ∧
      Tendsto (fun j => 1 + τc' (T + j)) atTop (𝓝 0) := by
  have hρ0 : 0 < ((1 - τkh) * r + 1 - δ) / (r + 1 - δ) := div_pos hD (by nlinarith)
  have hρ1 : ((1 - τkh) * r + 1 - δ) / (r + 1 - δ) < 1 := by
    rw [div_lt_one (by nlinarith)]; nlinarith
  have hform : ∀ j, 1 + τc' (T + j) =
      (1 + τc' T) * (((1 - τkh) * r + 1 - δ) / (r + 1 - δ)) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hrec j, ih, pow_succ, sub_zero, one_mul]
      ring
  refine ⟨hform, ?_⟩
  simp_rw [hform]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (1 + τc' T)

end LS.OptimalTaxation
