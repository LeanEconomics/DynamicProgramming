/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSEconomicGrowth.Exogenous

/-!
# Externality from spillovers

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, §15.4 (pp. 637–638):
Romer (1986)/Frankel (1962) spillovers `X_t = K̄_tL`, `K̄_t = K_t/L`.

* **Equilibrium growth** (15.4.1): with `K̂_t = 1`, (15.2.9) gives a time-invariant growth factor;
  any consumption path satisfying it grows at `[β(f′(1) + 1 − δ)]^{1/σ}` from `t = 0`, with no
  transition dynamics (`eq_15_4_1`). Growth is positive iff `β[f′(1) + 1 − δ] > 1`
  (`spill_growth_pos_iff`); the book's `≥ 1` gives only nonnegative growth
  (`spill_printed_growth_false`).
* **The equilibrium is an equilibrium**: taking the spillover path `K̄_t = k₀γᵗ` as given, the
  agent's choice `k_t = K̄_t` is catching-up optimal in his problem
  `c_t + k_{t+1} = K̄_tf(k_t/K̄_t) + (1 − δ)k_t` (`spill_equilibrium`).
* **Social return** (15.4.2): `dF(K, (K/L)L)/dK = F₁ + F₂ = f(1)` (`eq_15_4_2`), and the
  planner's resource constraint is `C_t + K_{t+1} = [f(1) + 1 − δ]K_t` (`spill_planner_resource`).
* **Planner growth** (15.4.3): the AK path at `[β(f(1) + 1 − δ)]^{1/σ}` is optimal
  (`eq_15_4_3`), and it exceeds equilibrium growth since `f(1) > f′(1)`
  (`spill_planner_gt_equilibrium`).
-/

namespace LS.EconomicGrowth

open Filter Topology

/-- LS, (15.4.1), p. 637: with spillovers `K̂_t = K_t/(K̄_tL) = 1`, and (15.2.9) holding every
period with `σ > 0` and `c_t > 0`, consumption grows at the constant factor
`γ = [β(f′(1) + 1 − δ)]^{1/σ}` from `t = 0`: `c_t = c₀γᵗ`, whatever the initial capital. -/
theorem eq_15_4_1 (T : Tech) {σ β δ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) {K : ℕ → ℝ}
    (hK : ∀ t, 0 < K t) {c : ℕ → ℝ} (hc : ∀ t, 0 < c t)
    (heul : ∀ t, (c (t + 1) / c t) ^ σ =
      β * (T.df (K (t + 1) / (K (t + 1) / L * L)) + 1 - δ)) :
    (∀ t, K t / (K t / L * L) = 1) ∧
      ∀ t, c t = c 0 * ((β * (T.df 1 + 1 - δ)) ^ (1 / σ)) ^ t := by
  have hK1 : ∀ t, K t / (K t / L * L) = 1 := fun t => by
    rw [div_mul_cancel₀ _ hL.ne', div_self (hK t).ne']
  refine ⟨hK1, fun t => ?_⟩
  have hstep : ∀ t, c (t + 1) = c t * (β * (T.df 1 + 1 - δ)) ^ (1 / σ) := fun t => by
    have h := heul t
    rw [hK1] at h
    have hq : 0 < c (t + 1) / c t := div_pos (hc (t + 1)) (hc t)
    have : c (t + 1) / c t = (β * (T.df 1 + 1 - δ)) ^ (1 / σ) := by
      rw [← h, one_div, Real.rpow_rpow_inv hq.le hσ.ne']
    rw [div_eq_iff (hc t).ne'] at this
    linarith [this]
  induction t with
  | zero => simp
  | succ t ih => rw [hstep t, ih, pow_succ]; ring

/-- LS, p. 637: for `x = β[f′(1) + 1 − δ] > 0` and `σ > 0`, the growth factor `x^{1/σ}` exceeds
one iff `x > 1`, and is at least one iff `x ≥ 1`. -/
theorem spill_growth_pos_iff {x σ : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    (1 < x ^ (1 / σ) ↔ 1 < x) ∧ (1 ≤ x ^ (1 / σ) ↔ 1 ≤ x) := by
  have he : 0 < 1 / σ := by positivity
  refine ⟨⟨fun h => ?_, fun h => Real.one_lt_rpow h he⟩,
    ⟨fun h => ?_, fun h => Real.one_le_rpow h he.le⟩⟩
  · by_contra h'
    push Not at h'
    exact absurd h (not_lt.2 (Real.rpow_le_one hx.le h' he.le))
  · by_contra h'
    push Not at h'
    exact absurd h (not_le.2 (Real.rpow_lt_one hx.le h' he))

/-- LS, p. 637, **printed claim corrected**: "to ensure a positive growth rate, we require
`β[f′(1) + 1 − δ] ≥ 1`". At equality growth is zero: with Cobb–Douglas `f(K̂) = K̂^{1/2}`
(`f′(1) = 1/2`), `δ = 0`, `β = 2/3`, `β[f′(1) + 1 − δ] = 1` and the growth factor is exactly `1`
for every `σ`. -/
theorem spill_printed_growth_false (σ : ℝ) :
    let T := cdTech (1 / 2) (by norm_num) (by norm_num)
    1 ≤ (2 / 3 : ℝ) * (T.df 1 + 1 - 0) ∧
      ¬ 1 < ((2 / 3 : ℝ) * (T.df 1 + 1 - 0)) ^ (1 / σ) := by
  intro T
  have h : (2 / 3 : ℝ) * (T.df 1 + 1 - 0) = 1 := by
    simp only [T, (cdTech_f _ _ _).2, Real.one_rpow]
    norm_num
  rw [h, Real.one_rpow]
  exact ⟨le_rfl, lt_irrefl 1⟩

/-- LS, p. 638: **the spillover balanced path is a competitive equilibrium.** Take the spillover
path `K̄_t = k₀γᵗ` (one unit of labour per agent) with `γ^σ = β[f′(1) + 1 − δ]` (15.4.1) and
finite utility `βγ^{1−σ} < 1`. In the agent's problem
`max ∑βᵗu(c_t)`, `c_t = K̄_tf(k_t/K̄_t) + (1 − δ)k_t − k_{t+1} > 0`, with `K̄` taken as given, the
choice `k_t = K̄_t` is feasible and catching-up optimal; so the private return is
`f′(1) + 1 − δ`. -/
theorem spill_equilibrium (T : Tech) {σ β δ γ k0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β) (hγ : 0 < γ)
    (hfin : β * γ ^ (1 - σ) < 1) (heq : γ ^ σ = β * (T.df 1 + 1 - δ)) (hk0 : 0 < k0) :
    let Kbar : ℕ → ℝ := fun t => k0 * γ ^ t * 1
    let G : ℕ → Set (ℝ × ℝ) := fun t =>
      {x | 0 < x.1 ∧ 0 < x.2 ∧ x.2 < crsF T.f x.1 (Kbar t) + (1 - δ) * x.1}
    let F : ℕ → ℝ → ℝ → ℝ := fun t k k' => lsU σ (crsF T.f k (Kbar t) + (1 - δ) * k - k')
    let ks : ℕ → ℝ := fun t => 1 * Kbar t
    (∀ t, (ks t, ks (t + 1)) ∈ G t) ∧
    ∀ x : ℕ → ℝ, x 0 = ks 0 → (∀ t, (x t, x (t + 1)) ∈ G t) → ∀ ε > 0, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.range N, β ^ t * F t (x t) (x (t + 1)) ≤
        ∑ t ∈ Finset.range N, β ^ t * F t (ks t) (ks (t + 1)) + ε :=
  exog_bgp_optimal T hσ hβ hγ hfin one_pos heq hk0 one_pos

/-- LS, (15.4.2), p. 637: **the social return to capital** is
`dF(K, (K/L)L)/dK = F₁(K, K) + F₂(K, K) = f(1)`. -/
theorem eq_15_4_2 (T : Tech) {K L : ℝ} (hK : 0 < K) (hL : 0 < L) :
    HasDerivAt (fun K => crsF T.f K (K / L * L)) (T.f 1) K ∧
      T.df (K / K) + (T.f (K / K) - T.df (K / K) * (K / K)) = T.f 1 := by
  refine ⟨?_, by rw [div_self hK.ne']; ring⟩
  have h : HasDerivAt (fun K : ℝ => K * T.f 1) (T.f 1) K := by
    simpa using (hasDerivAt_id' K).mul_const (T.f 1)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hK] with y hy
  simp only [crsF]
  rw [div_mul_cancel₀ _ hL.ne', div_self hy.ne']

/-- LS, p. 638: the planner's resource constraint with the spillover internalised,
`F(K, (K/L)L) + (1 − δ)K = [f(1) + 1 − δ]K`. -/
theorem spill_planner_resource (T : Tech) {K L δ : ℝ} (hK : 0 < K) (hL : 0 < L) :
    crsF T.f K (K / L * L) + (1 - δ) * K = (T.f 1 + 1 - δ) * K := by
  simp only [crsF]
  rw [div_mul_cancel₀ _ hL.ne', div_self hK.ne']
  ring

/-- LS, (15.4.3), p. 638: **planner growth.** With `R_s = f(1) + 1 − δ > 0`, a growth factor
`γ > 0` with `γ^σ = βR_s` and `γ < R_s` (finite utility), the AK path `K_t = K₀γᵗ` is feasible
and catching-up optimal for `max ∑βᵗu(C_t)`, `C_t = R_sK_t − K_{t+1}`. -/
theorem eq_15_4_3 (T : Tech) {σ β δ γ K0 : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    (hR : 0 < T.f 1 + 1 - δ) (hγ : 0 < γ) (hγσ : γ ^ σ = β * (T.f 1 + 1 - δ))
    (hγR : γ < T.f 1 + 1 - δ) (hK0 : 0 < K0) :
    (∀ t, ((fun t : ℕ => K0 * γ ^ t) t, (fun t : ℕ => K0 * γ ^ t) (t + 1)) ∈
      akG (T.f 1 + 1 - δ) 1) ∧
    DPExtensions.EulerTransversality.CatchingUp (akG (T.f 1 + 1 - δ) 1)
      (akF σ (T.f 1 + 1 - δ) 1) β (fun t : ℕ => K0 * γ ^ t) :=
  basics_ak_optimal hσ hβ hR one_pos hγ (by rw [div_one]; exact hγσ) (by linarith) hK0

/-- LS, p. 638: **the planner grows faster than the market.** Since `f(1) > f′(1)` (the wage
`F₂(1, 1) = f(1) − f′(1)` is positive), `[β(f(1) + 1 − δ)]^{1/σ} > [β(f′(1) + 1 − δ)]^{1/σ}`
whenever `β(f′(1) + 1 − δ) > 0` and `σ > 0`. -/
theorem spill_planner_gt_equilibrium (T : Tech) {σ β δ : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (hpos : 0 < β * (T.df 1 + 1 - δ)) :
    T.df 1 < T.f 1 ∧
      (β * (T.df 1 + 1 - δ)) ^ (1 / σ) < (β * (T.f 1 + 1 - δ)) ^ (1 / σ) := by
  have hw := exog_wage_pos T one_pos
  rw [one_mul] at hw
  refine ⟨by linarith, Real.rpow_lt_rpow hpos.le ?_ (by positivity)⟩
  nlinarith

end LS.EconomicGrowth
