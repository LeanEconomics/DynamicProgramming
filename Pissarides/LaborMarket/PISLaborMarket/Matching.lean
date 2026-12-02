/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import SearchAndMatching.DMMatching
import AKMMContinuousTime.Unemployment
import AKMMContinuousTime.Poisson
import Mathlib.Analysis.Convex.Mul

/-!
# §1.1: trade in the labor market

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §1.1, pp. 6–10. The matching function
`m(u, v)` (1.1) is increasing, concave and homogeneous of degree one; we use Miao's
`DMMatchingFn` (imported, not copied), whose `M u v` is `m(u, v)`, and its job-filling rate
`dm_q MF θ = m(1/θ, 1)`, which is the book's `q(θ) = m(u/v, 1)` (1.2).

* `eq_1_2`: the Poisson rates `m(uL, vL)/vL = q(θ)` and `m(uL, vL)/uL = θq(θ)`, `θ = v/u`.
* `matching_rates_monotone`, `matching_elasticity`: `q` is decreasing and `θq(θ)` increasing; the
  elasticity of `q` lies in `(−1, 0)`, so `η(θ) ∈ (0, 1)`, and the elasticity of `θq(θ)` is
  `1 − η(θ) ≥ 0` (p. 7).
* `matching_durations`: the mean durations of a vacancy and of unemployment are `1/q(θ)` and
  `1/θq(θ)` (exponential waiting times; AKMM `poisson_expected_duration`).
* `eq_1_3_solution`, `eq_1_3_unique`, `eq_1_3_converges`: with `θ` constant the unemployment
  equation `u̇ = λ(1 − u) − θq(θ)u` (1.3) is a linear ODE whose solutions are
  `u(t) = u* + (u(0) − u*)e^{−(λ+θq)t}`; they converge to `u*` (AKMM `Unemployment`, imported).
* `eq_1_5`: the steady state (1.4) holds iff `u = λ/(λ + θq(θ))` (1.5), the unique
  unemployment rate for given `λ` and `θ`, and it lies in `(0, 1)`.
* `matching_beveridge_theta`: in tightness–unemployment space the Beveridge curve (1.5) is
  strictly decreasing and convex; `matching_beveridge_vu`: in vacancy–unemployment space,
  `λ(1 − u) = m(u, v)`, it is downward sloping and convex (Miao `dm_beveridge_anti`,
  `dm_beveridge_convex`).
* `matching_jobFlows`: equating the job creation rate `m/(1 − u)` to the job destruction rate
  `λ` is (1.4) (p. 9).
* `matching_cd`: the Cobb–Douglas instance `m = μu^αv^{1−α}` has `q(θ) = μθ^{−α}`, constant
  `η = α`, and `q(θ) → ∞` as `θ → 0` (used for existence in `Equilibrium`).

Departure: "increasing" is read as strictly increasing and the properties are imposed on the
open orthant (Miao's `DMMatchingFn`); the elasticity statements assume `m` differentiable in `u`.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (1.5), p. 9: the steady-state unemployment rate `u = λ/(λ + θq(θ))` as a function
of tightness `θ`, for a job-filling rate `q` and separation rate `λ`. -/
noncomputable def matching_ssUnemp (q : ℝ → ℝ) (lam θ : ℝ) : ℝ := lam / (lam + θ * q θ)

/-- Pissarides, (1.2), p. 7 (with (1.1), p. 6): by homogeneity the rate at which vacant jobs are
filled, `m(uL, vL)/vL`, is `q(θ)` with `θ = v/u`, and the rate at which the unemployed find jobs,
`m(uL, vL)/uL`, is `θq(θ)` (p. 7). -/
theorem eq_1_2 (MF : DMMatchingFn) {u v L : ℝ} (hu : 0 < u) (hv : 0 < v) (hL : 0 < L) :
    MF.M (u * L) (v * L) / (v * L) = dm_q MF (v / u) ∧
      MF.M (u * L) (v * L) / (u * L) = v / u * dm_q MF (v / u) := by
  have h := eq_18_1 MF (mul_pos hu hL) (mul_pos hv hL)
  have e : v * L / (u * L) = v / u := mul_div_mul_right v u hL.ne'
  rw [e] at h
  exact ⟨h.1, by rw [h.2, mul_comm]⟩

/-- Pissarides, p. 7: firms find workers less easily and workers find jobs more easily in a
tighter market: `q` is strictly decreasing and `θq(θ)` strictly increasing on `θ > 0`, and both
are positive. -/
theorem matching_rates_monotone (MF : DMMatchingFn) :
    StrictAntiOn (dm_q MF) (Set.Ioi 0) ∧ StrictMonoOn (fun θ => θ * dm_q MF θ) (Set.Ioi 0) ∧
      ∀ θ > 0, 0 < dm_q MF θ ∧ 0 < θ * dm_q MF θ :=
  ⟨dm_q_strictAntiOn MF, dm_jobFinding_strictMonoOn MF,
    fun _ hθ => ⟨dm_q_pos MF hθ, mul_pos hθ (dm_q_pos MF hθ)⟩⟩

/-- Pissarides, p. 7: "`q′(θ) ≤ 0` and the elasticity of `q(θ)` is a number between 0 and −1. Its
absolute value is denoted by `η(θ)`"; the job-finding rate `θq(θ)` "has elasticity
`1 − η(θ) ≥ 0`". Here `η = dm_xi MF θ = −θq′(θ)/q(θ)` (with `m` differentiable in `u`). -/
theorem matching_elasticity (MF : DMMatchingFn) {θ d : ℝ} (hθ : 0 < θ)
    (hd : HasDerivAt (fun x => MF.M x 1) d θ⁻¹) :
    deriv (dm_q MF) θ ≤ 0 ∧ 0 < dm_xi MF θ ∧ dm_xi MF θ < 1 ∧
      HasDerivAt (fun x => x * dm_q MF x) (dm_q MF θ * (1 - dm_xi MF θ)) θ ∧
      θ * (dm_q MF θ * (1 - dm_xi MF θ)) / (θ * dm_q MF θ) = 1 - dm_xi MF θ ∧
      0 ≤ 1 - dm_xi MF θ := by
  obtain ⟨h1, -, -⟩ := dm_q_elasticity MF hθ hd
  obtain ⟨h2, h3⟩ := dm_xi_mem MF hθ hd
  have hq := dm_q_hasDerivAt MF hθ.ne' hd
  have hq0 := dm_q_pos MF hθ
  refine ⟨h1.le, h2, h3, dm_jobFinding_hasDerivAt MF hθ hq, ?_, by linarith⟩
  field_simp

/-- Pissarides, p. 7: a vacancy is filled at Poisson rate `q(θ)`, so its mean duration is
`∫_0^∞ t q e^{−qt} dt = 1/q(θ)`; an unemployed worker leaves at rate `θq(θ)`, so the mean
duration of unemployment is `1/θq(θ)` (AKMM `poisson_expected_duration`). -/
theorem matching_durations (MF : DMMatchingFn) {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-dm_q MF θ * t) * dm_q MF θ = 1 / dm_q MF θ ∧
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(θ * dm_q MF θ) * t) * (θ * dm_q MF θ) =
        1 / (θ * dm_q MF θ) :=
  ⟨(AKMM.ContinuousTime.poisson_expected_duration (dm_q_pos MF hθ)).1,
    (AKMM.ContinuousTime.poisson_expected_duration (mul_pos hθ (dm_q_pos MF hθ))).1⟩

/-- Pissarides, (1.3), p. 9: with job-finding rate `f = θq(θ)` constant and `λ + f ≠ 0`,
`u(t) = u* + (u₀ − u*)e^{−(λ+f)t}`, `u* = λ/(λ + f)`, solves `u̇ = λ(1 − u) − f u`
(AKMM `unemployment_solution` with population one). -/
theorem eq_1_3_solution (lam f u₀ t : ℝ) (hs : lam + f ≠ 0) :
    HasDerivAt (fun s => lam / (lam + f) + (u₀ - lam / (lam + f)) * Real.exp (-(lam + f) * s))
      (lam * (1 - (lam / (lam + f) + (u₀ - lam / (lam + f)) * Real.exp (-(lam + f) * t))) -
        f * (lam / (lam + f) + (u₀ - lam / (lam + f)) * Real.exp (-(lam + f) * t))) t := by
  have h := AKMM.ContinuousTime.unemployment_solution 1 lam f u₀ t hs
  rw [mul_one] at h
  convert h using 1
  ring

/-- Pissarides, (1.3), p. 9: every solution of `u̇ = λ(1 − u) − f u` on `[0, ∞)` (constant
`f = θq(θ)`) is `u(t) = u* + (u(0) − u*)e^{−(λ+f)t}`, `u* = λ/(λ + f)` (AKMM
`unemployment_unique`). -/
theorem eq_1_3_unique {lam f : ℝ} {u : ℝ → ℝ} (hs : lam + f ≠ 0)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - f * u t) t) {t : ℝ} (ht : 0 ≤ t) :
    u t = lam / (lam + f) + (u 0 - lam / (lam + f)) * Real.exp (-(lam + f) * t) := by
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u ((1 - u t) * lam - u t * f) t := fun t ht => by
    convert hu t ht using 1; ring
  have h := AKMM.ContinuousTime.unemployment_unique hs hu' ht
  rw [mul_one] at h
  exact h

/-- Pissarides, (1.3), p. 9 (and p. 26, "the equation for the evolution of unemployment is
stable"): for `λ, θq(θ) > 0` every solution converges to `u* = λ/(λ + θq(θ))`, monotonically in
distance (AKMM `unemployment_converges`). -/
theorem eq_1_3_converges {lam f : ℝ} {u : ℝ → ℝ} (hlam : 0 < lam) (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 (lam / (lam + f))) ∧
      AntitoneOn (fun t => |u t - lam / (lam + f)|) (Set.Ici 0) := by
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u ((1 - u t) * lam - u t * f) t := fun t ht => by
    convert hu t ht using 1; ring
  have h := AKMM.ContinuousTime.unemployment_converges hlam hf hu'
  rw [mul_one] at h
  exact h

/-- Pissarides, (1.4)–(1.5), p. 9: the steady-state condition `λ(1 − u) = θq(θ)u` holds iff
`u = λ/(λ + θq(θ))`: "for given `λ` and `θ`, there is a unique equilibrium unemployment rate",
and it lies in `(0, 1)` when `λ, θq(θ) > 0`. -/
theorem eq_1_5 {lam f u : ℝ} (hlam : 0 < lam) (hf : 0 < f) :
    (lam * (1 - u) = f * u ↔ u = lam / (lam + f)) ∧
      0 < lam / (lam + f) ∧ lam / (lam + f) < 1 := by
  have hs : 0 < lam + f := by linarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by positivity, (div_lt_one hs).mpr (by linarith)⟩
  · rw [eq_div_iff hs.ne']; linarith
  · rw [h]; field_simp; ring

/-- Pissarides, p. 9: in tightness–unemployment space the Beveridge curve (1.5),
`θ ↦ λ/(λ + θq(θ))`, is strictly decreasing and convex (`θq(θ) = m(1, θ)` is increasing and
concave). -/
theorem matching_beveridge_theta (MF : DMMatchingFn) {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (matching_ssUnemp (dm_q MF) lam) (Set.Ioi 0) ∧
      ConvexOn ℝ (Set.Ioi 0) (matching_ssUnemp (dm_q MF) lam) := by
  have hf : ∀ θ > 0, θ * dm_q MF θ = MF.M 1 θ := fun θ hθ => dm_jobFinding MF hθ
  have hpos : ∀ θ > 0, 0 < MF.M 1 θ := fun θ hθ => MF.pos 1 θ one_pos hθ
  refine ⟨fun x hx y hy hxy => ?_, convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  · simp only [matching_ssUnemp]
    rw [hf x hx, hf y hy]
    have := MF.mono_v 1 x y one_pos hx hxy
    have := hpos x hx
    exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)
  · have hz : a • x + b • y ∈ Set.Ioi (0 : ℝ) := (convex_Ioi 0) hx hy ha hb hab
    simp only [matching_ssUnemp, smul_eq_mul] at hz ⊢
    rw [hf x hx, hf y hy, hf _ hz]
    -- concavity of `v ↦ m(1, v)`
    have hc := MF.concave.2 (x := (1, x)) (y := (1, y)) ⟨by norm_num, hx⟩ ⟨by norm_num, hy⟩
      ha hb hab
    have e1 : a * 1 + b * 1 = 1 := by rw [mul_one, mul_one, hab]
    simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk, e1] at hc
    have hX := hpos x hx
    have hY := hpos y hy
    -- convexity of `X ↦ (λ + X)⁻¹`
    have hinv := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (x := lam + MF.M 1 x) (y := lam + MF.M 1 y)
      (by simp only [Set.mem_Ioi]; linarith) (by simp only [Set.mem_Ioi]; linarith) ha hb hab
    simp only [smul_eq_mul, zpow_neg, zpow_one] at hinv
    have e2 : a * (lam + MF.M 1 x) + b * (lam + MF.M 1 y) =
        lam + (a * MF.M 1 x + b * MF.M 1 y) := by
      have : a * lam + b * lam = lam := by rw [← add_mul, hab, one_mul]
      linear_combination this
    rw [e2] at hinv
    have hsum : 0 < lam + (a * MF.M 1 x + b * MF.M 1 y) := by
      have := mul_nonneg ha hX.le
      have := mul_nonneg hb hY.le
      linarith
    have hmono : (lam + MF.M 1 (a * x + b * y))⁻¹ ≤ (lam + (a * MF.M 1 x + b * MF.M 1 y))⁻¹ :=
      inv_anti₀ hsum (by linarith)
    have hl : ∀ X : ℝ, lam / (lam + X) = lam * (lam + X)⁻¹ := fun X => div_eq_mul_inv _ _
    rw [hl, hl, hl]
    calc lam * (lam + MF.M 1 (a * x + b * y))⁻¹
        ≤ lam * (a * (lam + MF.M 1 x)⁻¹ + b * (lam + MF.M 1 y)⁻¹) :=
          mul_le_mul_of_nonneg_left (hmono.trans hinv) hlam.le
      _ = a * (lam * (lam + MF.M 1 x)⁻¹) + b * (lam * (lam + MF.M 1 y)⁻¹) := by ring

/-- Pissarides, (1.4), p. 9: by homogeneity the flow `θq(θ)u` out of unemployment is
`m(u, v)` with `v = θu`, so the steady state is `λ(1 − u) = m(u, v)`. -/
theorem matching_flow_eq_m (MF : DMMatchingFn) {u θ : ℝ} (hu : 0 < u) (hθ : 0 < θ) :
    θ * dm_q MF θ * u = MF.M u (θ * u) := by
  have h := MF.homog u 1 θ hu one_pos hθ
  rw [mul_one, mul_comm u θ] at h
  rw [h, ← dm_jobFinding MF hθ]
  ring

/-- Pissarides, p. 9: in vacancy–unemployment space the Beveridge curve `λ(1 − u) = m(u, v)` is
"downward-sloping and convex to the origin" (Miao `dm_beveridge_anti`, `dm_beveridge_convex`). -/
theorem matching_beveridge_vu (MF : DMMatchingFn) {lam : ℝ} (hlam : 0 < lam) :
    (∀ u₁ u₂ v₁ v₂ : ℝ, 0 < u₁ → u₁ < u₂ → 0 < v₁ → lam * (1 - u₁) = MF.M u₁ v₁ →
      lam * (1 - u₂) = MF.M u₂ v₂ → v₂ < v₁) ∧
    ∀ B : ℝ → ℝ, (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < B u ∧ lam * (1 - u) = MF.M u (B u)) →
      ConvexOn ℝ (Set.Ioo 0 1) B :=
  ⟨fun _ _ _ _ hu₁ hu hv₁ h₁ h₂ => dm_beveridge_anti MF hlam hu₁ hu hv₁ h₁ h₂,
    fun _ hB => dm_beveridge_convex MF hB⟩

/-- Pissarides, pp. 9–10: with the job creation rate `m(u, v)/(1 − u)` and the job destruction
rate `λ(1 − u)/(1 − u) = λ`, equating the two is the steady-state condition (1.4). -/
theorem matching_jobFlows (MF : DMMatchingFn) {lam u θ : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hθ : 0 < θ) :
    (MF.M u (θ * u) / (1 - u) = lam ↔ lam * (1 - u) = θ * dm_q MF θ * u) ∧
      lam * (1 - u) / (1 - u) = lam := by
  have h1 : (1 - u) ≠ 0 := by linarith
  rw [matching_flow_eq_m MF hu0 hθ, div_eq_iff h1]
  exact ⟨eq_comm, by field_simp⟩

/-- Pissarides, p. 6 and p. 35 (the Cobb–Douglas matching function of the empirical
literature): for `m(u, v) = μu^αv^{1−α}`, `q(θ) = μθ^{−α}`, the elasticity `η(θ) = α` is constant,
and `q(θ) → ∞` as `θ → 0⁺` (Miao `dm_cd_q`, `dm_cd_xi`). -/
theorem matching_cd {μ α : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ θ > 0, dm_q (dm_cdMatching μ α hμ hα0 hα1) θ = μ * θ ^ (-α) ∧
      dm_xi (dm_cdMatching μ α hμ hα0 hα1) θ = α) ∧
    Tendsto (dm_q (dm_cdMatching μ α hμ hα0 hα1)) (𝓝[>] 0) atTop := by
  refine ⟨fun θ hθ => ⟨dm_cd_q hμ hα0 hα1 hθ, dm_cd_xi hμ hα0 hα1 hθ⟩, ?_⟩
  have h := (tendsto_rpow_neg_nhdsGT_zero (y := -α) (by linarith)).const_mul_atTop hμ
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (dm_cd_q hμ hα0 hα1 hθ).symm

end Pissarides.LaborMarket
