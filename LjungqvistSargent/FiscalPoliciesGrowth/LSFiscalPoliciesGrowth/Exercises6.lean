/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSFiscalPoliciesGrowth.Exercises4

/-!
# Exercise 11.13: the growth model with linear utility (LS, pp. 464–465)

Preferences `∑ βᵗc_t`, `β = 1/(1 + ρ)`, feasibility `c_t + k_{t+1} = f(k_t) + (1 − δ)k_t`,
`c_t ≥ 0`. Write `G(k) = f(k) + (1 − δ)k` and `h(k) = f(k) − (ρ + δ)k`.

* a: with interior consumption the Euler equation is `1 = β(f'(k_{t+1}) + 1 − δ)`, i.e.
  `f'(k̄) = ρ + δ` (`exercise_11_13_a`); for every path,
  `∑_{t<T} βᵗc_t + β^T(1 + ρ)k_T = (1 + ρ)k₀ + ∑_{t<T} βᵗh(k_t)` (`exercise_11_13_value`).
  The most-rapid-approach path `m₀ = k₀`, `m_{t+1} = min(G(m_t), k̄)` (`exMrap`) is feasible
  (`exercise_11_13_mrap_feasible`) and optimal: its discounted consumption is at least that of
  every feasible path (`exercise_11_13_optimal`), because `h(k_t) ≤ h(m_t)` at every date
  (`exercise_11_13_h_le`).
* b: if `G(k₀) ≥ k̄` (in particular if `k₀ > k̄`), capital is `k̄` from `t = 1` on
  (`exercise_11_13_b`);
* c: while `G(m_t) < k̄` the planner consumes nothing (`exercise_11_13_c`);
* d: the saving rate `s_t = (k_{t+1} − (1 − δ)k_t)/f(k_t)` is `1` while `k̄` is out of reach
  (`exercise_11_13_d_one`) and `(k̄ − (1 − δ)k_t)/f(k_t)` once `k_{t+1} = k̄`, which is
  decreasing in `k_t` (`exercise_11_13_d_decreasing`).
-/

namespace LS.FiscalPoliciesGrowth

open Finset Filter Topology

/-- The most-rapid-approach path of Exercise 11.13 (LS, p. 464): `m₀ = k₀`,
`m_{t+1} = min(f(m_t) + (1 − δ)m_t, k̄)`. -/
noncomputable def exMrap (f : ℝ → ℝ) (δ kb k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => min (f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t) kb

/-- **Exercise 11.13a** (LS, p. 464): with `c_t, c_{t+1} > 0` the planner's Euler equation is
`1 = β(f'(k_{t+1}) + 1 − δ)`; with `β = 1/(1 + ρ)` it says `ρ + δ = f'(k_{t+1})`, so interior
consumption is only possible at `k̄`. -/
theorem exercise_11_13_a {ρ δ k : ℝ} {f' : ℝ → ℝ} (hρ : -1 < ρ) :
    1 = 1 / (1 + ρ) * eqGrossCap f' δ 0 k ↔ ρ + δ = f' k :=
  eq_golden_rule hρ

/-- **Exercise 11.13a** (LS, p. 464): for every path, with `c_t = f(k_t) + (1 − δ)k_t − k_{t+1}`
and `β = 1/(1 + ρ)`,
`∑_{t<T} βᵗc_t + β^T(1 + ρ)k_T = (1 + ρ)k₀ + ∑_{t<T} βᵗ(f(k_t) − (ρ + δ)k_t)`. -/
theorem exercise_11_13_value {ρ δ : ℝ} {f : ℝ → ℝ} {k : ℕ → ℝ} (hρ : -1 < ρ) (T : ℕ) :
    ∑ t ∈ range T, (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)) +
        (1 / (1 + ρ)) ^ T * ((1 + ρ) * k T) =
      (1 + ρ) * k 0 + ∑ t ∈ range T, (1 / (1 + ρ)) ^ t * (f (k t) - (ρ + δ) * k t) := by
  have hβR : 1 / (1 + ρ) * (1 + ρ) = 1 := by field_simp [(by linarith : 1 + ρ ≠ 0)]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, sum_range_succ, pow_succ]
    have e : (1 / (1 + ρ)) ^ T * (1 / (1 + ρ)) * ((1 + ρ) * k (T + 1)) =
        (1 / (1 + ρ)) ^ T * k (T + 1) := by
      rw [mul_assoc, ← mul_assoc (1 / (1 + ρ)), hβR, one_mul]
    rw [e]
    unfold eqCons at ih ⊢
    linear_combination ih

/-- The most-rapid-approach path is feasible: `0 ≤ m_t` and `c_t ≥ 0` (LS, Exercise 11.13),
when `f ≥ 0` on `[0, ∞)`, `δ ≤ 1`, `k₀ ≥ 0` and `k̄ ≥ 0`. -/
theorem exercise_11_13_mrap_feasible {δ kb k0 : ℝ} {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hδ : δ ≤ 1) (hk0 : 0 ≤ k0) (hkb : 0 ≤ kb) (t : ℕ) :
    0 ≤ exMrap f δ kb k0 t ∧ 0 ≤ eqCons f δ (exMrap f δ kb k0 t) 0 (exMrap f δ kb k0 (t + 1)) := by
  have hpos : ∀ t, 0 ≤ exMrap f δ kb k0 t := by
    intro t
    induction t with
    | zero => exact hk0
    | succ t ih =>
      simp only [exMrap]
      exact le_min (add_nonneg (hf0 _ ih) (mul_nonneg (by linarith) ih)) hkb
  refine ⟨hpos t, ?_⟩
  unfold eqCons
  have : exMrap f δ kb k0 (t + 1) ≤ f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t := by
    simp only [exMrap]
    exact min_le_left _ _
  linarith

/-- **Exercise 11.13** (LS, p. 464): `h(k_t) ≤ h(m_t)` for every feasible path. Hypotheses:
`f` concave and monotone on `[0, ∞)`, differentiable on `(0, ∞)` with `f' ≥ ρ + δ` on `(0, k̄]`
and `f'(k̄) = ρ + δ`, `k̄ > 0`, `f(k̄) ≥ δk̄`, `δ ≤ 1`; the path has `k₀` given, `k_t ≥ 0` and
`c_t ≥ 0`. -/
theorem exercise_11_13_h_le {ρ δ kb : ℝ} {f f' : ℝ → ℝ} {k : ℕ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hfk : ∀ y, 0 < y → y ≤ kb → ρ + δ ≤ f' y)
    (hss : f' kb = ρ + δ) (hkb : 0 < kb) (hG : kb ≤ f kb + (1 - δ) * kb) (hδ : δ ≤ 1)
    (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) 0 (k (t + 1))) (t : ℕ) :
    f (k t) - (ρ + δ) * k t ≤
      f (exMrap f δ kb (k 0) t) - (ρ + δ) * exMrap f δ kb (k 0) t := by
  set m := exMrap f δ kb (k 0)
  set G : ℝ → ℝ := fun x => f x + (1 - δ) * x
  have hGm : ∀ x y, 0 ≤ x → x ≤ y → G x ≤ G y := fun x y hx hxy => by
    have := hfm (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (hx.trans hxy)) hxy
    simp only [G]
    nlinarith
  have hkG : ∀ t, k (t + 1) ≤ G (k t) := fun t => by
    have := hc t
    unfold eqCons at this
    simp only [G]
    linarith
  -- `k_t ≤ m_t` or `m_t = k̄`
  have hP : ∀ t, k t ≤ m t ∨ m t = kb := by
    intro t
    induction t with
    | zero => exact Or.inl le_rfl
    | succ t ih =>
      have hm : m (t + 1) = min (G (m t)) kb := rfl
      by_cases hlt : G (m t) < kb
      · left
        rw [hm, min_eq_left hlt.le]
        rcases ih with h | h
        · exact (hkG t).trans (hGm _ _ (hk t) h)
        · rw [h] at hlt
          simp only [G] at hlt
          linarith
      · right
        rw [hm, min_eq_right (not_lt.mp hlt)]
  -- `m_t ≤ k̄` for `t ≥ 1`
  have hmle : ∀ t, m (t + 1) ≤ kb := fun t => min_le_right _ _
  -- net output is maximal at `k̄` and increasing below it
  have hmax : ∀ x, 0 ≤ x → f x - (ρ + δ) * x ≤ f kb - (ρ + δ) * kb := fun x hx => by
    have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hkb.le)
      (Set.mem_Ici.mpr hx) (hss ▸ hd kb hkb)
    linarith
  have hmono : ∀ x y, 0 ≤ x → x ≤ y → y ≤ kb →
      f x - (ρ + δ) * x ≤ f y - (ρ + δ) * y := fun x y hx hxy hy => by
    rcases eq_or_lt_of_le hxy with h | h
    · rw [h]
    · have hy0 : 0 < y := hx.trans_lt h
      have := DPExtensions.EulerTransversality.concave_tangent hf (Set.mem_Ici.mpr hy0.le)
        (Set.mem_Ici.mpr hx) (hd y hy0)
      have h2 := hfk y hy0 hy
      nlinarith
  rcases hP t with h | h
  · cases t with
    | zero => exact le_rfl
    | succ t => exact hmono _ _ (hk _) h (hmle t)
  · rw [h]
    exact hmax _ (hk t)

/-- **Exercise 11.13a** (LS, p. 464): the most-rapid-approach path is optimal: under the
hypotheses of `exercise_11_13_h_le`, `f ≥ 0` on `[0, ∞)`, `ρ > 0` and summable discounted
consumption along both paths, `∑ βᵗc_t ≤ ∑ βᵗc^m_t`. -/
theorem exercise_11_13_optimal {ρ δ kb : ℝ} {f f' : ℝ → ℝ} {k : ℕ → ℝ}
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hfm : MonotoneOn f (Set.Ici 0))
    (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hd : ∀ y, 0 < y → HasDerivAt f (f' y) y) (hfk : ∀ y, 0 < y → y ≤ kb → ρ + δ ≤ f' y)
    (hss : f' kb = ρ + δ) (hkb : 0 < kb) (hG : kb ≤ f kb + (1 - δ) * kb) (hδ : δ ≤ 1)
    (hρ : 0 < ρ) (hk : ∀ t, 0 ≤ k t) (hc : ∀ t, 0 ≤ eqCons f δ (k t) 0 (k (t + 1)))
    (hs : Summable fun t => (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)))
    (hsm : Summable fun t => (1 / (1 + ρ)) ^ t *
      eqCons f δ (exMrap f δ kb (k 0) t) 0 (exMrap f δ kb (k 0) (t + 1))) :
    ∑' t, (1 / (1 + ρ)) ^ t * eqCons f δ (k t) 0 (k (t + 1)) ≤
      ∑' t, (1 / (1 + ρ)) ^ t *
        eqCons f δ (exMrap f δ kb (k 0) t) 0 (exMrap f δ kb (k 0) (t + 1)) := by
  set m := exMrap f δ kb (k 0)
  set β : ℝ := 1 / (1 + ρ)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β < 1 := by simp only [β]; rw [div_lt_one (by linarith)]; linarith
  have hm0 : ∀ t, 0 ≤ m t := fun t => (exercise_11_13_mrap_feasible hf0 hδ (hk 0) hkb.le t).1
  have hmb : ∀ t, m t ≤ max (k 0) kb := fun t => by
    cases t with
    | zero => exact le_max_left _ _
    | succ t => exact (min_le_right _ _).trans (le_max_right _ _)
  -- the terminal term of the candidate vanishes
  have hterm : Tendsto (fun T => β ^ T * ((1 + ρ) * m T)) atTop (𝓝 0) := by
    have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const
      ((1 + ρ) * max (k 0) kb)
    rw [zero_mul] at hb
    refine squeeze_zero (fun T => ?_) (fun T => ?_) hb
    · exact mul_nonneg (pow_nonneg hβ0 T) (mul_nonneg (by linarith) (hm0 T))
    · have := hmb T
      have : (1 + ρ) * m T ≤ (1 + ρ) * max (k 0) kb := by nlinarith
      calc β ^ T * ((1 + ρ) * m T) ≤ β ^ T * ((1 + ρ) * max (k 0) kb) :=
            mul_le_mul_of_nonneg_left this (pow_nonneg hβ0 T)
        _ = β ^ T * ((1 + ρ) * max (k 0) kb) := rfl
  have hlimm : Tendsto (fun T => ∑ t ∈ range T, β ^ t * eqCons f δ (m t) 0 (m (t + 1)) +
      β ^ T * ((1 + ρ) * m T)) atTop
      (𝓝 (∑' t, β ^ t * eqCons f δ (m t) 0 (m (t + 1)) + 0)) :=
    hsm.hasSum.tendsto_sum_nat.add hterm
  rw [add_zero] at hlimm
  refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat hlimm (fun T => ?_)
  have h1 := exercise_11_13_value (ρ := ρ) (f := f) (δ := δ) (k := k) (by linarith) T
  have h2 := exercise_11_13_value (ρ := ρ) (f := f) (δ := δ) (k := m) (by linarith) T
  have hm00 : m 0 = k 0 := rfl
  rw [hm00] at h2
  have hsum : ∑ t ∈ range T, β ^ t * (f (k t) - (ρ + δ) * k t) ≤
      ∑ t ∈ range T, β ^ t * (f (m t) - (ρ + δ) * m t) :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (exercise_11_13_h_le hf hfm hd hfk hss hkb hG hδ hk hc t) (pow_nonneg hβ0 t)
  have hkT : 0 ≤ β ^ T * ((1 + ρ) * k T) :=
    mul_nonneg (pow_nonneg hβ0 T) (mul_nonneg (by linarith) (hk T))
  simp only [β] at hsum hkT ⊢
  linarith

/-- **Exercise 11.13b** (LS, p. 464): if `k̄ ≤ f(k₀) + (1 − δ)k₀` (in particular when `k₀ > k̄`,
`f` is monotone and `f(k̄) ≥ δk̄`), the most-rapid-approach path is at `k̄` from `t = 1` on. -/
theorem exercise_11_13_b {δ kb k0 : ℝ} {f : ℝ → ℝ} (h0 : kb ≤ f k0 + (1 - δ) * k0)
    (hG : kb ≤ f kb + (1 - δ) * kb) (t : ℕ) : exMrap f δ kb k0 (t + 1) = kb := by
  induction t with
  | zero => exact min_eq_right h0
  | succ t ih =>
    change min (f (exMrap f δ kb k0 (t + 1)) + (1 - δ) * exMrap f δ kb k0 (t + 1)) kb = kb
    rw [ih]
    exact min_eq_right hG

/-- **Exercise 11.13c** (LS, p. 464): while `f(m_t) + (1 − δ)m_t < k̄` (capital below the
steady state and `k̄` out of reach), the planner consumes nothing: `c_t = 0`. -/
theorem exercise_11_13_c {δ kb k0 : ℝ} {f : ℝ → ℝ} {t : ℕ}
    (hlt : f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t < kb) :
    eqCons f δ (exMrap f δ kb k0 t) 0 (exMrap f δ kb k0 (t + 1)) = 0 := by
  change f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t - 0 -
    min (f (exMrap f δ kb k0 t) + (1 - δ) * exMrap f δ kb k0 t) kb = 0
  rw [min_eq_left hlt.le]
  ring

/-- **Exercise 11.13d** (LS, p. 465): when `k_{t+1} = f(k_t) + (1 − δ)k_t` (no consumption) and
`f(k_t) ≠ 0`, the saving rate is `s_t = 1`. -/
theorem exercise_11_13_d_one {δ kt kt1 : ℝ} {f : ℝ → ℝ} (hf : f kt ≠ 0)
    (h : kt1 = f kt + (1 - δ) * kt) : (kt1 - (1 - δ) * kt) / f kt = 1 := by
  rw [h, add_sub_cancel_right, div_self hf]

/-- **Exercise 11.13d** (LS, p. 465): once `k_{t+1} = k̄`, the saving rate
`s(k) = (k̄ − (1 − δ)k)/f(k)` is decreasing in `k`: for `k ≤ k'`, `δ ≤ 1`,
`0 < f(k) ≤ f(k')` and `k̄ − (1 − δ)k' ≥ 0`, `s(k') ≤ s(k)` (it turns negative once
`(1 − δ)k > k̄`). -/
theorem exercise_11_13_d_decreasing {δ kb k k' : ℝ} {f : ℝ → ℝ} (hδ : δ ≤ 1) (hk : k ≤ k')
    (hf : 0 < f k) (hff : f k ≤ f k') (hn : 0 ≤ kb - (1 - δ) * k') :
    (kb - (1 - δ) * k') / f k' ≤ (kb - (1 - δ) * k) / f k := by
  have hn' : kb - (1 - δ) * k' ≤ kb - (1 - δ) * k := by nlinarith
  calc (kb - (1 - δ) * k') / f k' ≤ (kb - (1 - δ) * k') / f k :=
        div_le_div_of_nonneg_left hn hf hff
    _ ≤ (kb - (1 - δ) * k) / f k := div_le_div_of_nonneg_right hn' hf.le

end LS.FiscalPoliciesGrowth
