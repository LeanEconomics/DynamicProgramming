import SearchAndMatching.DMMatching
import AKMMContinuousTime.Unemployment
import AKMMContinuousTime.Poisson
import Mathlib.Analysis.Convex.Mul
import SearchAndMatching.JDBasics
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §§1.2–1.3: job creation and workers

Pissarides, §1.2, pp. 10–12, and §1.3, pp. 13–15. In the steady state the asset-value equations
are stationary relations between constants, so each is solved by algebra (decision 4).

* `eq_1_6`, `eq_1_7`: the vacancy value `rV = −pc + q(θ)(J − V)` (1.6); with free entry `V = 0`
  it gives `J = pc/q(θ)` (1.7).
* `eq_1_8`, `values_J_presentValue`: `rJ = p − w − λJ` (1.8) gives `J = (p − w)/(r + λ)`, the
  present value `∫_0^∞ e^{−(r+λ)t}(p − w) dt` of the flow profit of a job that ends at rate `λ`.
* `eq_1_9`, `values_jobCreation_anti`: (1.7) and (1.8) give the job creation condition
  `p − w − (r + λ)pc/q(θ) = 0` (1.9), a downward-sloping curve in `(θ, w)` space.
* `eq_1_12_13`: (1.10)–(1.11) solve to (1.12)–(1.13), with `W − U = (w − z)/(r + λ + θq(θ))`;
  `values_W_ge_U_iff`: `W ≥ U` iff `w ≥ z` (p. 14); `values_rW_gt_rU`: with discounting the
  employed have higher permanent income, `rW − rU = r(w − z)/(r + λ + θq(θ))`;
  `values_no_discounting`: without discounting the two permanent incomes coincide, both equal
  to the time-average income `u*z + (1 − u*)w`, `u* = λ/(λ + θq(θ))` (pp. 14–15).

Throughout `f` stands for the job-finding rate `θq(θ)` and `qθ` for the job-filling rate `q(θ)`.
-/

namespace Pissarides.LaborMarket

open Filter Topology

/-- Pissarides, (1.6), p. 11: the stationary value of a vacancy: `rV = −pc + q(θ)(J − V)` iff
`V = (q(θ)J − pc)/(r + q(θ))` (for `r + q(θ) ≠ 0`). -/
theorem eq_1_6 {r qθ p c J V : ℝ} (h : r + qθ ≠ 0) :
    r * V = -(p * c) + qθ * (J - V) ↔ V = (qθ * J - p * c) / (r + qθ) := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (1.7), p. 11: with free entry, `V = 0`, the vacancy equation (1.6) holds iff
`J = pc/q(θ)`: the expected profit from a new job equals the expected cost of hiring. -/
theorem eq_1_7 {r qθ p c J : ℝ} (hq : 0 < qθ) :
    r * 0 = -(p * c) + qθ * (J - 0) ↔ J = p * c / qθ := by
  rw [eq_div_iff hq.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (1.8), p. 12: the stationary value of a filled job: `rJ = p − w − λJ` iff
`J = (p − w)/(r + λ)` (for `r + λ ≠ 0`). -/
theorem eq_1_8 {r lam p w J : ℝ} (h : r + lam ≠ 0) :
    r * J = p - w - lam * J ↔ J = (p - w) / (r + lam) := by
  rw [eq_div_iff h]
  constructor <;> intro h' <;> linarith

/-- Pissarides, (1.8), p. 12 ("a perfect capital market, an infinite horizon"): the solution
`J = (p − w)/(r + λ)` of (1.8) is the present value at rate `r` of the flow `p − w` received
until the job is destroyed at Poisson rate `λ`, `∫_0^∞ e^{−(r+λ)t}(p − w) dt`. -/
theorem values_J_presentValue {r lam p w : ℝ} (h : 0 < r + lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r + lam) * t) * (p - w) = (p - w) / (r + lam) := by
  have h1 := (AKMM.ContinuousTime.poisson_expected_duration h).2
  rw [MeasureTheory.integral_mul_const] at h1
  rw [MeasureTheory.integral_mul_const]
  have e : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(r + lam) * t) = 1 / (r + lam) := by
    rw [eq_div_iff h.ne']; exact h1
  rw [e]; ring

/-- Pissarides, (1.9), p. 12: substituting `J` from (1.8) into (1.7) gives the job creation
condition `p − w − (r + λ)pc/q(θ) = 0`; conversely (1.9) and `J = pc/q(θ)` give (1.8). -/
theorem eq_1_9 {r lam qθ p c w J : ℝ} (h7 : J = p * c / qθ) :
    r * J = p - w - lam * J ↔ p - w - (r + lam) * (p * c) / qθ = 0 := by
  rw [h7]
  constructor
  · intro h
    have e : (r + lam) * (p * c) / qθ = r * (p * c / qθ) + lam * (p * c / qθ) := by ring
    rw [e]; linarith
  · intro h
    have e : (r + lam) * (p * c) / qθ = r * (p * c / qθ) + lam * (p * c / qθ) := by ring
    rw [e] at h; linarith

/-- Pissarides, p. 12: "(1.9) can be represented by a downward-sloping curve in `θ, w` space":
for `p, c > 0`, `r + λ > 0` and `q` positive and strictly decreasing, the job creation wage
`w(θ) = p − (r + λ)pc/q(θ)` is strictly decreasing in `θ`. -/
theorem values_jobCreation_anti {q : ℝ → ℝ} {r lam p c : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (fun θ => p - (r + lam) * (p * c) / q θ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hqx := hq x hx
  have hqy := hq y hy
  have hlt := hanti hx hy hxy
  have hK : 0 < (r + lam) * (p * c) := by positivity
  simp only
  have : (r + lam) * (p * c) / q x < (r + lam) * (p * c) / q y :=
    div_lt_div_of_pos_left hK hqy hlt
  linarith

/-- Pissarides, (1.12)–(1.13), p. 14: the worker's asset equations `rU = z + f(W − U)` (1.10) and
`rW = w + λ(U − W)` (1.11), `f = θq(θ)`, give `W − U = (w − z)/(r + λ + f)`,
`rU = ((r + λ)z + fw)/(r + λ + f)` and `rW = (λz + (r + f)w)/(r + λ + f)`. -/
theorem eq_1_12_13 {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    W - U = (w - z) / (r + lam + f) ∧
      r * U = ((r + lam) * z + f * w) / (r + lam + f) ∧
      r * W = (lam * z + (r + f) * w) / (r + lam + f) := by
  have hd : W - U = (w - z) / (r + lam + f) := by
    rw [eq_div_iff hs.ne']; linarith
  refine ⟨hd, ?_, ?_⟩
  · rw [h10, hd]; field_simp; ring
  · rw [h11, show U - W = -(W - U) by ring, hd]; field_simp; ring

/-- Pissarides, p. 14: "workers stay in their jobs for as long as `W ≥ U`. The necessary and
sufficient condition for this to hold is `w ≥ z`." -/
theorem values_W_ge_U_iff {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    U ≤ W ↔ z ≤ w := by
  have hd := (eq_1_12_13 hs h10 h11).1
  constructor
  · intro h
    have : 0 ≤ (w - z) / (r + lam + f) := by rw [← hd]; linarith
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · linarith
    · linarith
  · intro h
    have : 0 ≤ (w - z) / (r + lam + f) := div_nonneg (by linarith) hs.le
    linarith

/-- Pissarides, p. 14: "with discounting, employed workers have higher permanent incomes than
unemployed workers": `rW − rU = r(w − z)/(r + λ + f)`, positive when `r > 0` and `w > z`. -/
theorem values_rW_gt_rU {r lam f z w U W : ℝ} (hs : 0 < r + lam + f)
    (h10 : r * U = z + f * (W - U)) (h11 : r * W = w + lam * (U - W)) :
    r * W - r * U = r * (w - z) / (r + lam + f) ∧ (0 < r → z < w → r * U < r * W) := by
  have hd := (eq_1_12_13 hs h10 h11).1
  have e : r * W - r * U = r * (w - z) / (r + lam + f) := by
    rw [← mul_sub, hd]; ring
  refine ⟨e, fun hr hzw => ?_⟩
  have : 0 < r * (w - z) / (r + lam + f) := div_pos (mul_pos hr (by linarith)) hs
  linarith

/-- Pissarides, pp. 14–15: "without discounting, unemployed workers are not worse off than
employed workers in permanent-income terms": at `r = 0` the right-hand sides of (1.12) and (1.13)
coincide, both equal to `u*z + (1 − u*)w` with `u* = λ/(λ + f)`, the time average of income over
spells of unemployment and employment. -/
theorem values_no_discounting {lam f z w : ℝ} (hs : 0 < lam + f) :
    ((0 + lam) * z + f * w) / (0 + lam + f) = (lam * z + (0 + f) * w) / (0 + lam + f) ∧
      (lam * z + (0 + f) * w) / (0 + lam + f) =
        lam / (lam + f) * z + (1 - lam / (lam + f)) * w := by
  simp only [zero_add]
  refine ⟨trivial, ?_⟩
  field_simp
  ring

end Pissarides.LaborMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §1.4: wage determination

Pissarides, §1.4, pp. 15–18.

* `eq_1_14_15`: for a wage `wᵢ`, `rJᵢ = p − wᵢ − λJᵢ` (1.14) and `rWᵢ = wᵢ − λ(Wᵢ − U)` (1.15)
  give `Jᵢ = (p − wᵢ)/(r + λ)` and `Wᵢ − U = (wᵢ − rU)/(r + λ)`.
* `eq_1_16_17`: the generalised Nash solution (1.16), `wᵢ = argmax (Wᵢ − U)^β(Jᵢ − V)^{1−β}` over
  wages giving both sides a nonnegative surplus, is characterised by the sharing rule
  `Wᵢ − U = β(Jᵢ + Wᵢ − V − U)` (1.17): the first-order condition is necessary and sufficient
  (Miao `jd_nash_iff`, imported).
* `eq_1_18`, `eq_1_19`, `eq_1_20`: the flow version `wᵢ = rU + β(p − rU)`, the reservation wage
  `rU = z + β/(1 − β) pcθ` and the aggregate wage equation `w = (1 − β)z + βp(1 + cθ)`;
  `wages_steadyState_system` derives (1.9), (1.19) and (1.20) from the asset equations at once.
* `wages_wageCurve_mono`, `wages_wageCurve_u`: the wage curve is upward sloping in `(θ, w)` space
  and, for given vacancies, downward sloping in unemployment (p. 17).
* `wages_w_ge_z`: `p ≥ z` is sufficient for `w ≥ z` (p. 14); `wages_surplus_requires`: a positive
  `J` in equilibrium requires `p > z` and `β < 1`; `wages_worker_surplus`: the worker's surplus
  `W − U = βJ/(1 − β)` is positive iff `β > 0`, and the total surplus is `J/(1 − β)` (p. 18).

Departure: the Nash problem is solved for `0 < β < 1`, the case the book adopts (p. 16).
-/

namespace Pissarides.LaborMarket

/-- Pissarides, (1.14)–(1.15), pp. 15–16: `rJᵢ = p − wᵢ − λJᵢ` gives `Jᵢ = (p − wᵢ)/(r + λ)` and
`rWᵢ = wᵢ − λ(Wᵢ − U)` gives `Wᵢ − U = (wᵢ − rU)/(r + λ)`. -/
theorem eq_1_14_15 {r lam p wi Ji Wi U : ℝ} (hrl : r + lam ≠ 0)
    (h14 : r * Ji = p - wi - lam * Ji) (h15 : r * Wi = wi - lam * (Wi - U)) :
    Ji = (p - wi) / (r + lam) ∧ Wi - U = (wi - r * U) / (r + lam) := by
  constructor
  · rw [eq_div_iff hrl]; linarith
  · rw [eq_div_iff hrl]; linarith

/-- Pissarides, (1.16)–(1.17), p. 16: with `Wᵢ − U = (wᵢ − rU)/(r + λ)` and
`Jᵢ − V = (p − wᵢ)/(r + λ) − V`, a wage `w` giving both sides nonnegative surpluses maximises the
Nash product `(Wᵢ − U)^β(Jᵢ − V)^{1−β}` over all such wages iff the sharing rule
`W − U = β(J + W − V − U)` (1.17) holds (`0 < β < 1`). -/
theorem eq_1_16_17 {r lam β p rU V w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hW : 0 ≤ (w - rU) / (r + lam)) (hF : 0 ≤ (p - w) / (r + lam) - V) :
    (∀ w', 0 ≤ (w' - rU) / (r + lam) → 0 ≤ (p - w') / (r + lam) - V →
      ((w' - rU) / (r + lam)) ^ β * ((p - w') / (r + lam) - V) ^ (1 - β) ≤
        ((w - rU) / (r + lam)) ^ β * ((p - w) / (r + lam) - V) ^ (1 - β)) ↔
      (w - rU) / (r + lam) = β * (((p - w) / (r + lam) - V) + (w - rU) / (r + lam)) := by
  set k : ℝ := (r + lam)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.mpr hrl
  set c : ℝ := p - (r + lam) * V with hc
  have eW : ∀ w' : ℝ, (w' - rU) / (r + lam) = k * (-rU + 1 * w') := fun w' => by
    rw [hk]; field_simp; ring
  have eF : ∀ w' : ℝ, (p - w') / (r + lam) - V = k * (c - w') := fun w' => by
    rw [hk, hc]; field_simp; ring
  have hkk : k ^ β * k ^ (1 - β) = k := by
    rw [← Real.rpow_add hk0]; simp
  have prod : ∀ w' : ℝ, 0 ≤ -rU + 1 * w' → 0 ≤ c - w' →
      (k * (-rU + 1 * w')) ^ β * (k * (c - w')) ^ (1 - β) =
        k * ((-rU + 1 * w') ^ β * (c - w') ^ (1 - β)) := fun w' h1 h2 => by
    rw [Real.mul_rpow hk0.le h1, Real.mul_rpow hk0.le h2]
    calc k ^ β * (-rU + 1 * w') ^ β * (k ^ (1 - β) * (c - w') ^ (1 - β))
        = (k ^ β * k ^ (1 - β)) * ((-rU + 1 * w') ^ β * (c - w') ^ (1 - β)) := by ring
      _ = _ := by rw [hkk]
  have nW : ∀ w' : ℝ, 0 ≤ (w' - rU) / (r + lam) ↔ 0 ≤ -rU + 1 * w' := fun w' => by
    rw [eW]; exact mul_nonneg_iff_of_pos_left hk0
  have nF : ∀ w' : ℝ, 0 ≤ (p - w') / (r + lam) - V ↔ 0 ≤ c - w' := fun w' => by
    rw [eF]; exact mul_nonneg_iff_of_pos_left hk0
  have key := Miao.SearchAndMatching.jd_nash_iff hβ0 hβ1 one_pos ((nW w).1 hW) ((nF w).1 hF)
  have hfoc : (w - rU) / (r + lam) = β * (((p - w) / (r + lam) - V) + (w - rU) / (r + lam)) ↔
      (1 - β) * (-rU + 1 * w) = β * 1 * (c - w) := by
    rw [eW, eF]
    constructor
    · intro h
      have : k * ((1 - β) * (-rU + 1 * w) - β * 1 * (c - w)) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 hk0.ne'
      · linarith
    · intro h; linear_combination k * h
  rw [hfoc, ← key]
  constructor
  · intro h w' h1 h2
    have := h w' ((nW w').2 h1) ((nF w').2 h2)
    rw [eW, eF, eW, eF, prod w' h1 h2, prod w ((nW w).1 hW) ((nF w).1 hF)] at this
    exact le_of_mul_le_mul_left this hk0
  · intro h w' h1 h2
    rw [eW, eF, eW, eF, prod w' ((nW w').1 h1) ((nF w').1 h2),
      prod w ((nW w).1 hW) ((nF w).1 hF)]
    exact mul_le_mul_of_nonneg_left (h w' ((nW w').1 h1) ((nF w').1 h2)) hk0.le

/-- Pissarides, (1.18), p. 16: substituting `Wᵢ` and `Jᵢ` from (1.15) and (1.14) into (1.17) with
`V = 0` gives the flow version `wᵢ = rU + β(p − rU)`. -/
theorem eq_1_18 {r lam β p wi Ji Wi U : ℝ}
    (h14 : r * Ji = p - wi - lam * Ji) (h15 : r * Wi = wi - lam * (Wi - U))
    (h17 : Wi - U = β * (Ji + Wi - 0 - U)) :
    wi = r * U + β * (p - r * U) := by
  have a1 : (r + lam) * Ji = p - wi := by linarith
  have a2 : (r + lam) * (Wi - U) = wi - r * U := by linarith
  have a3 : (1 - β) * (Wi - U) = β * Ji := by linarith
  have a4 : (1 - β) * (wi - r * U) = β * (p - wi) := by
    rw [← a1, ← a2]; linear_combination (r + lam) * a3
  linarith

/-- Pissarides, (1.19), p. 17: using (1.17) with `V = 0`, `(1 − β)(W − U) = βJ`, and the
equilibrium condition (1.7), `J = pc/q(θ)`, to substitute `W − U` out of (1.10) gives
`rU = z + β/(1 − β) pcθ`. -/
theorem eq_1_19 {r β p c z θ qθ J W U : ℝ} (hβ1 : β < 1) (hq : 0 < qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h17 : W - U = β * (J + W - 0 - U))
    (h7 : J = p * c / qθ) :
    r * U = z + β / (1 - β) * p * c * θ := by
  have h1β : (1 - β) ≠ 0 := by linarith
  have hWU : W - U = β / (1 - β) * J := by
    field_simp
    linarith
  rw [h10, hWU, h7]
  field_simp

/-- Pissarides, (1.20), p. 17: substituting (1.19) into (1.18) gives the aggregate wage equation
`w = (1 − β)z + βp(1 + cθ)`. -/
theorem eq_1_20 {r β p c z θ w U : ℝ} (hβ1 : β < 1) (h18 : w = r * U + β * (p - r * U))
    (h19 : r * U = z + β / (1 - β) * p * c * θ) :
    w = (1 - β) * z + β * p * (1 + c * θ) := by
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [h18, h19]
  field_simp
  ring

/-- Pissarides, pp. 11–17: the steady-state asset equations (1.6) with free entry `V = 0`, (1.8),
(1.10), (1.11) and the sharing rule (1.17) imply the job creation condition (1.9), the reservation
wage (1.19) and the wage equation (1.20). -/
theorem wages_steadyState_system {r lam β p c z θ qθ w J W U : ℝ}
    (hβ1 : β < 1) (hq : 0 < qθ)
    (h6 : r * 0 = -(p * c) + qθ * (J - 0)) (h8 : r * J = p - w - lam * J)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) :
    p - w - (r + lam) * (p * c) / qθ = 0 ∧ r * U = z + β / (1 - β) * p * c * θ ∧
      w = (1 - β) * z + β * p * (1 + c * θ) := by
  have h7 := (eq_1_7 hq).1 h6
  have h15 : r * W = w - lam * (W - U) := by linarith
  have h18 := eq_1_18 h8 h15 h17
  have h19 := eq_1_19 hβ1 hq h10 h17 h7
  exact ⟨(eq_1_9 h7).1 h8, h19, eq_1_20 hβ1 h18 h19⟩

/-- Pissarides, p. 17: the wage curve `θ ↦ (1 − β)z + βp(1 + cθ)` is upward sloping in `(θ, w)`
space (for `β, p, c > 0`): "a higher `θ` ... leads to a higher wage rate". -/
theorem wages_wageCurve_mono {β p c z : ℝ} (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c) :
    StrictMono (fun θ : ℝ => (1 - β) * z + β * p * (1 + c * θ)) := by
  intro x y hxy
  have : 0 < β * p * c := by positivity
  simp only
  nlinarith

/-- Pissarides, p. 17: "for given vacancies, a downward-sloping relation between wages and
unemployment": with `v > 0` fixed, `u ↦ (1 − β)z + βp(1 + cv/u)` is strictly decreasing on
`u > 0`. -/
theorem wages_wageCurve_u {β p c z v : ℝ} (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c) (hv : 0 < v) :
    StrictAntiOn (fun u : ℝ => (1 - β) * z + β * p * (1 + c * (v / u))) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have h1 : v / y < v / x := div_lt_div_of_pos_left hv hx hxy
  have : 0 < β * p * c := by positivity
  simp only
  nlinarith

/-- Pissarides, p. 14: "a sufficient condition for [`w ≥ z`] is `p ≥ z`": under (1.20), with
`θ ≥ 0`, `c ≥ 0`, `p > 0` and `β ≥ 0`, `p ≥ z` implies `w ≥ z`. -/
theorem wages_w_ge_z {β p c z θ : ℝ} (hβ0 : 0 ≤ β) (hp : 0 < p) (hc : 0 ≤ c)
    (hθ : 0 ≤ θ) (hpz : z ≤ p) :
    z ≤ (1 - β) * z + β * p * (1 + c * θ) := by
  have : 0 ≤ β * (p * c * θ) := by positivity
  nlinarith

/-- Pissarides, p. 18: "From (1.14) and (1.20) it follows that the product `p` must be strictly
greater than the worker's nonmarket return, `z`, and labor's share `β` must be strictly less than
1": if the firm's surplus `J = (p − w)/(r + λ)` is positive with `w` given by (1.20), `θ ≥ 0`,
`p, c > 0` and `0 ≤ β ≤ 1`, then `z < p` and `β < 1`. -/
theorem wages_surplus_requires {r lam β p c z θ w J : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hp : 0 < p) (hc : 0 < c) (hθ : 0 ≤ θ) (hJ : 0 < J)
    (h14 : (r + lam) * J = p - w) (h20 : w = (1 - β) * z + β * p * (1 + c * θ)) :
    z < p ∧ β < 1 := by
  have hpos : 0 < (1 - β) * (p - z) - β * (p * c * θ) := by
    have : 0 < (r + lam) * J := mul_pos hrl hJ
    rw [h14, h20] at this; linarith
  have hb : 0 ≤ β * (p * c * θ) := by positivity
  have hβ : β < 1 := by
    rcases hβ1.lt_or_eq with h | h
    · exact h
    · rw [h] at hpos hb; linarith
  refine ⟨?_, hβ⟩
  by_contra hcon
  have : (1 - β) * (p - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Pissarides, pp. 17–18: under the sharing rule (1.17) with `V = 0` and `β < 1`, the worker's
surplus is `W − U = βJ/(1 − β)` and the total surplus is `J + W − U = J/(1 − β)`; with `J > 0`
the worker's surplus is strictly positive iff `β > 0`, and `β = 0` is feasible with `W = U` (the
firm takes the entire surplus). -/
theorem wages_worker_surplus {β J W U : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hJ : 0 < J)
    (h17 : W - U = β * (J + W - 0 - U)) :
    W - U = β / (1 - β) * J ∧ J + (W - U) = J / (1 - β) ∧ (0 < W - U ↔ 0 < β) ∧
      (β = 0 → W = U) := by
  have h1β : 0 < 1 - β := by linarith
  have hWU : W - U = β / (1 - β) * J := by
    field_simp
    linarith
  refine ⟨hWU, ?_, ?_, fun h => ?_⟩
  · rw [hWU]; field_simp; ring
  · rw [hWU]
    constructor
    · intro h
      rcases hβ0.lt_or_eq with hb | hb
      · exact hb
      · rw [← hb] at h; simp at h
    · intro hb; positivity
  · rw [h] at hWU; simp at hWU; linarith

end Pissarides.LaborMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §1.5: steady-state equilibrium, existence and uniqueness

Pissarides, §1.5, pp. 18–20. Equilibrium is a triple `(u, θ, w)` satisfying the Beveridge curve
(1.21), the job creation condition (1.22) and the wage equation (1.23).

* `equilibrium_gap` is the left-hand side of (1.24), written with output `P` and hiring cost `K`
  (the book has `P = p`, `K = pc`; the capital model of §1.6 has `P = p[f(k) − (r + δ)k]`,
  `K = pc`); `eq_1_24`: substituting (1.23) into (1.22) gives (1.24).
* `equilibrium_gap_strictAnti`, `equilibrium_theta_unique`: the left-hand side of (1.24) is
  strictly decreasing in `θ`, so equilibrium tightness is unique (Figure 1.1).
* `equilibrium_theta_exists`: if `q` is continuous, `q(θ) → ∞` as `θ → 0⁺`, `0 < β < 1` and
  `P > z`, a solution exists (the book only says "we will assume that `p` is sufficiently high to
  ensure the existence of a nontrivial equilibrium", p. 18).
* `eq_1_21_23`: the equilibrium triple `(u, θ, w)` exists and is unique.
* `equilibrium_fig_1_2`: for each `θ > 0` the job creation line `v = θu` meets the Beveridge curve
  `λ(1 − u) = m(u, v)` at exactly one `u ∈ (0, 1)` (Figure 1.2).
* `equilibrium_cd`: the hypotheses hold for every matching function with `q(θ) → ∞` at `0`, in
  particular Cobb–Douglas matching, so the existence result is not vacuous.

Departure: the existence conditions (continuity of `q`, `q(0⁺) = ∞`, `β > 0`) are made explicit;
the book assumes existence.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (1.24), p. 19: the left-hand side `(1 − β)(P − z) − (r + λ + βθq(θ))K/q(θ)` of the
equilibrium condition for tightness, with output `P` and hiring cost `K` (in Chapter 1,
`P = p` and `K = pc`). -/
noncomputable def equilibrium_gap (q : ℝ → ℝ) (r lam β P z K θ : ℝ) : ℝ :=
  (1 - β) * (P - z) - (r + lam + β * θ * q θ) / q θ * K

/-- Pissarides, (1.24), p. 19: the gap equals `(1 − β)(P − z) − (r + λ)K/q(θ) − βKθ`. -/
theorem equilibrium_gap_eq {q : ℝ → ℝ} {r lam β P z K θ : ℝ} (hq : q θ ≠ 0) :
    equilibrium_gap q r lam β P z K θ = (1 - β) * (P - z) - (r + lam) * K / q θ - β * K * θ := by
  rw [equilibrium_gap]
  field_simp
  ring

/-- Pissarides, (1.24), p. 19: "substituting wages from (1.23) into (1.22)": the job creation
condition (1.22) and the wage equation (1.23) hold iff (1.23) and (1.24) hold. -/
theorem eq_1_24 {q : ℝ → ℝ} {r lam β p z c θ w : ℝ} (hq : q θ ≠ 0) :
    (p - w - (r + lam) * (p * c) / q θ = 0 ∧ w = (1 - β) * z + β * p * (1 + c * θ)) ↔
      (w = (1 - β) * z + β * p * (1 + c * θ) ∧
        equilibrium_gap q r lam β p z (p * c) θ = 0) := by
  rw [equilibrium_gap_eq hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [h2] at h1; linarith
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [h2]; linarith

/-- Pissarides, p. 19 (Figure 1.1): with `K > 0`, `β ≥ 0`, `r + λ > 0` and `q` positive and
strictly decreasing, the left-hand side of (1.24) is strictly decreasing in `θ > 0`. -/
theorem equilibrium_gap_strictAnti {q : ℝ → ℝ} {r lam β P z K : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hK : 0 < K) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (equilibrium_gap q r lam β P z K) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hqx := hq x hx
  have hqy := hq y hy
  rw [equilibrium_gap_eq hqx.ne', equilibrium_gap_eq hqy.ne']
  have h1 : (r + lam) * K / q x < (r + lam) * K / q y :=
    div_lt_div_of_pos_left (mul_pos hrl hK) hqy (hanti hx hy hxy)
  have h2 : β * K * x ≤ β * K * y :=
    mul_le_mul_of_nonneg_left hxy.le (mul_nonneg hβ hK.le)
  linarith

/-- Pissarides, p. 19: "Equilibrium `(θ, w)` is at the intersection of the two curves and it is
unique": at most one `θ > 0` solves (1.24). -/
theorem equilibrium_theta_unique {q : ℝ → ℝ} {r lam β P z K θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hK : 0 < K) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_gap q r lam β P z K θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β P z K θ₂ = 0) : θ₁ = θ₂ :=
  (equilibrium_gap_strictAnti hrl hβ hK hq hanti).injOn hθ₁ hθ₂ (h₁.trans h₂.symm)

/-- Pissarides, p. 18 ("we will assume that `p` is sufficiently high to ensure the existence of a
nontrivial equilibrium"): if `q` is positive and continuous on `θ > 0` with `q(θ) → ∞` as
`θ → 0⁺`, `0 < β < 1`, `K > 0`, `r + λ > 0` and `P > z`, then (1.24) has a solution `θ > 0`. -/
theorem equilibrium_theta_exists {q : ℝ → ℝ} {r lam β P z K : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hPz : z < P) (hq : ∀ θ > 0, 0 < q θ)
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ θ > 0, equilibrium_gap q r lam β P z K θ = 0 := by
  set L : ℝ := (1 - β) * (P - z) with hL
  have hL0 : 0 < L := mul_pos (by linarith) (by linarith)
  set R : ℝ → ℝ := fun θ => (r + lam) * K / q θ + β * K * θ with hR
  -- `R(θ) → 0` as `θ → 0⁺`
  have hR0 : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun θ => (r + lam) * K * (q θ)⁻¹) (𝓝[>] 0) (𝓝 ((r + lam) * K * 0)) :=
      hinada.inv_tendsto_atTop.const_mul _
    have h2 : Tendsto (fun θ : ℝ => β * K * θ) (𝓝[>] 0) (𝓝 (β * K * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := h1.add h2
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hR, div_eq_mul_inv]
  obtain ⟨a, haR, ha0⟩ := ((hR0.eventually (gt_mem_nhds hL0)).and self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha0
  set b : ℝ := max a (L / (β * K)) + 1 with hb
  have hab : a < b := by have := le_max_left a (L / (β * K)); linarith
  have hb0 : 0 < b := by linarith
  have hbK : L < β * K * b := by
    have h1 : L / (β * K) < b := by have := le_max_right a (L / (β * K)); linarith
    rwa [div_lt_iff₀' (mul_pos hβ0 hK)] at h1
  have hRb : L < R b := by
    have : 0 ≤ (r + lam) * K / q b := div_nonneg (mul_pos hrl hK).le (hq b hb0).le
    simp only [hR]; linarith
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le ha0 hx.1
  have hcF : ContinuousOn (fun θ => L - R θ) (Set.Icc a b) := by
    refine continuousOn_const.sub (ContinuousOn.add ?_ ?_)
    · exact continuousOn_const.div (hcont.mono hsub) fun x hx => (hq x (hsub hx)).ne'
    · exact (continuous_const.mul continuous_id).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (L - R b) (L - R a) := ⟨by linarith, by linarith⟩
  obtain ⟨θ, hθab, hθ⟩ := intermediate_value_Icc' hab.le hcF hmem
  have hθ0 : 0 < θ := hsub hθab
  refine ⟨θ, hθ0, ?_⟩
  rw [equilibrium_gap_eq (hq θ hθ0).ne']
  simp only [hR] at hθ
  linarith

/-- Pissarides, (1.21)–(1.23), pp. 18–19: "Equilibrium is a triple `(u, θ, w)` that satisfies the
flow equilibrium condition (1.5), the job creation condition (1.9), and the wage equation
(1.20)"; under the hypotheses of `equilibrium_theta_exists` (with `P = p`,
`K = pc`) there is exactly one such triple with `θ > 0`. -/
theorem eq_1_21_23 {q : ℝ → ℝ} {r lam β p z c : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧ x.1 = lam / (lam + x.2.1 * q x.2.1) ∧
      p - x.2.2 - (r + lam) * (p * c) / q x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (1 + c * x.2.1) := by
  have hK : 0 < p * c := mul_pos hp hc
  obtain ⟨θ, hθ0, hθ⟩ := equilibrium_theta_exists hrl hβ0 hβ1 hK hpz hq hcont hinada
  set w : ℝ := (1 - β) * z + β * p * (1 + c * θ) with hw
  refine ⟨(lam / (lam + θ * q θ), θ, w), ⟨hθ0, rfl, ?_, rfl⟩, ?_⟩
  · exact ((eq_1_24 (hq θ hθ0).ne').2 ⟨rfl, hθ⟩).1
  · rintro ⟨u', θ', w'⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3
    have hg := ((eq_1_24 (q := q) (r := r) (lam := lam) (hq θ' h0).ne').1 ⟨h2, h3⟩).2
    have he : θ' = θ := equilibrium_theta_unique hrl hβ0.le hK hq hanti h0 hθ0 hg hθ
    subst he
    rw [h1, h3]

/-- Pissarides, p. 20 (Figure 1.2): for given `θ > 0` the job creation line `v = θu` meets the
Beveridge curve `λ(1 − u) = m(u, v)` at exactly one `u ∈ (0, 1)`, namely `u = λ/(λ + θq(θ))`. -/
theorem equilibrium_fig_1_2 (MF : DMMatchingFn) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ lam * (1 - u) = MF.M u (θ * u) := by
  have hf : 0 < θ * dm_q MF θ := mul_pos hθ (dm_q_pos MF hθ)
  obtain ⟨h5, h0, h1⟩ := eq_1_5 (u := 0) hlam hf
  refine ⟨lam / (lam + θ * dm_q MF θ), ⟨h0, h1, ?_⟩, ?_⟩
  · rw [← matching_flow_eq_m MF h0 hθ]
    exact (eq_1_5 hlam hf).1.2 rfl
  · rintro u ⟨hu0, -, hu⟩
    rw [← matching_flow_eq_m MF hu0 hθ] at hu
    exact (eq_1_5 hlam hf).1.1 hu

/-- Pissarides, pp. 18–19: the hypotheses of `eq_1_21_23` hold for the job-filling rate of every
matching function with `q(θ) → ∞` as `θ → 0⁺`, in particular for Cobb–Douglas matching
`m = μu^αv^{1−α}` (so the existence and uniqueness result is not vacuous). -/
theorem equilibrium_cd {μ α r lam β p z c : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧
      x.1 = lam / (lam + x.2.1 * dm_q (dm_cdMatching μ α hμ hα0 hα1) x.2.1) ∧
      p - x.2.2 - (r + lam) * (p * c) / dm_q (dm_cdMatching μ α hμ hα0 hα1) x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (1 + c * x.2.1) :=
  eq_1_21_23 hrl hβ0 hβ1 hp hc hpz (fun _ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _)
    (dm_q_continuousOn _) (matching_cd hμ hα0 hα1).2

end Pissarides.LaborMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §1.5: comparative statics of the steady state

Pissarides, §1.5, pp. 20–23. All comparisons are between two equilibria (solutions `θ > 0` of
(1.24), with `w` from (1.23), `u = λ/(λ + θq(θ))` from (1.21) and vacancies `v = θu`), so no
differentiability is needed. Standing hypotheses: `r + λ > 0`, `λ > 0`, `0 < β < 1`, `p, c > 0`,
`q` positive and strictly decreasing, `θq(θ)` strictly increasing.

* `statics_p`: higher productivity raises `θ`, `w` and `v` and lowers `u`, when `z > 0`;
  `statics_p_z0`: with `z = 0` tightness (hence `u`) does not depend on `p` (pp. 20–21).
* `statics_z`, `statics_beta`: a higher `z` or `β` raises wages and lowers tightness and
  vacancies, raising unemployment (p. 21).
* `statics_r`: a higher interest rate lowers `θ`, `w` and `v` and raises `u` (p. 22).
* `statics_lam`: a higher `λ` lowers `θ` and `w`, shifts the Beveridge curve out and raises `u`;
  `statics_lam_v_up`, `statics_lam_v_down`: its effect on vacancies is ambiguous, both signs occur
  with Cobb–Douglas matching (p. 22).
* `statics_mismatch`: a fall in matching efficiency `A` (`q ↦ Aq`) lowers `θ` and `w`, shifts
  the Beveridge curve out and raises `u` (pp. 22–23); `statics_mismatch_v_up`,
  `statics_mismatch_v_down`: vacancies can move either way (the book's "no apparent change in
  vacancies" is a reading of Figure 1.2, not a property of the model).
* `eq_1_25`, `eq_1_26`, `statics_rho_neutral`, `statics_rho`: with benefits `z = ρw` tightness
  solves (1.26), which does not involve `p`; a higher replacement rate `ρ` lowers `θ` (p. 21).

Departure: "higher labor productivity ... both wages and market tightness increase" (p. 20)
needs `z > 0` for tightness; the text explains on the same page that the effect is due to `z`.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, pp. 20–22 (the comparative-statics argument of Figure 1.1): if `F` is strictly
decreasing on `θ > 0`, `F(b) = 0` and `F(a) < 0`, then `b < a`. -/
theorem statics_lt_of_neg {F : ℝ → ℝ} {a b : ℝ} (hF : StrictAntiOn F (Set.Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) (hFb : F b = 0) (hFa : F a < 0) : b < a := by
  by_contra h
  have := hF.antitoneOn ha hb (not_lt.mp h)
  linarith

/-- Pissarides, pp. 20–22: if `F` is strictly decreasing on `θ > 0`, `F(b) = 0` and `F(a) > 0`,
then `a < b`. -/
theorem statics_lt_of_pos {F : ℝ → ℝ} {a b : ℝ} (hF : StrictAntiOn F (Set.Ioi 0)) (ha : 0 < a)
    (hb : 0 < b) (hFb : F b = 0) (hFa : 0 < F a) : a < b := by
  by_contra h
  have := hF.antitoneOn hb ha (not_lt.mp h)
  linarith

/-- Pissarides, p. 20 (Figure 1.2): along the job creation line vacancies `v = θu`, with
`u = λ/(λ + θq(θ))`, are strictly increasing in `θ` (for `λ > 0` and `q` positive and
decreasing). -/
theorem statics_v_mono {q : ℝ → ℝ} {lam θ₁ θ₂ : ℝ} (hlam : 0 < lam) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (h12 : θ₁ < θ₂) :
    θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans h12
  have e : ∀ θ > 0, θ * matching_ssUnemp q lam θ = lam / (lam / θ + q θ) := fun θ hθ => by
    have := hq θ hθ
    simp only [matching_ssUnemp]
    field_simp
  rw [e θ₁ hθ₁, e θ₂ hθ₂]
  have h1 : lam / θ₂ < lam / θ₁ := div_lt_div_of_pos_left hlam hθ₁ h12
  have h2 := hanti hθ₁ hθ₂ h12
  have h3 : 0 < lam / θ₂ + q θ₂ := by have := hq θ₂ hθ₂; positivity
  exact div_lt_div_of_pos_left hlam h3 (by linarith)

/-- Pissarides, p. 9: if `θq(θ)` is strictly increasing then `u = λ/(λ + θq(θ))` is strictly
decreasing in `θ`. -/
theorem statics_u_anti {q : ℝ → ℝ} {lam θ₁ θ₂ : ℝ} (hlam : 0 < lam) (hq : ∀ θ > 0, 0 < q θ)
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (h12 : θ₁ < θ₂) :
    matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans h12
  have h := hmono hθ₁ hθ₂ h12
  simp only at h
  have := mul_pos hθ₁ (hq θ₁ hθ₁)
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

/-- Pissarides, pp. 20–21: "Higher labor productivity increases `p` ... both wages and market
tightness increase ... increasing vacancies and reducing unemployment", when unemployment income
`z > 0` is fixed: for `p₁ < p₂` the equilibria satisfy `θ₁ < θ₂`, `w₁ < w₂`, `u₂ < u₁` and
`v₁ < v₂`. -/
theorem statics_p {q : ℝ → ℝ} {r lam β z c p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p₁) (hp12 : p₁ < p₂) (hz : 0 < z)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β p₁ z (p₁ * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β p₂ z (p₂ * c) θ₂ = 0) :
    θ₁ < θ₂ ∧ (1 - β) * z + β * p₁ * (1 + c * θ₁) < (1 - β) * z + β * p₂ * (1 + c * θ₂) ∧
      matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ := by
  have hp₂ : 0 < p₂ := hp.trans hp12
  have hq₁ := hq θ₁ hθ₁
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (P := p₂) (z := z)
    hrl hβ0.le (mul_pos hp₂ hc) hq hanti
  have hlt : θ₁ < θ₂ := by
    refine statics_lt_of_pos hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
    obtain ⟨Y, hY⟩ : ∃ Y, Y = (r + lam) * c / q θ₁ := ⟨_, rfl⟩
    have e : ∀ x : ℝ, (r + lam) * (x * c) / q θ₁ = x * Y := fun x => by rw [hY]; ring
    rw [e p₁] at h₁
    rw [e p₂]
    have key : p₁ * ((1 - β) * (p₂ - z) - p₂ * Y - β * (p₂ * c) * θ₁) =
        (1 - β) * z * (p₂ - p₁) := by linear_combination p₂ * h₁
    have hpos : 0 < (1 - β) * z * (p₂ - p₁) :=
      mul_pos (mul_pos (by linarith) hz) (by linarith)
    rw [← key] at hpos
    exact pos_of_mul_pos_right hpos hp.le
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₁ hlt, statics_v_mono hlam hq hanti hθ₁ hlt⟩
  have : β * p₁ * (1 + c * θ₁) < β * p₂ * (1 + c * θ₂) := by
    have h1 : 1 + c * θ₁ < 1 + c * θ₂ := by nlinarith
    have h2 : 0 < 1 + c * θ₁ := by positivity
    have h3 : β * p₁ < β * p₂ := mul_lt_mul_of_pos_left hp12 hβ0
    calc β * p₁ * (1 + c * θ₁) < β * p₂ * (1 + c * θ₁) := mul_lt_mul_of_pos_right h3 h2
      _ ≤ β * p₂ * (1 + c * θ₂) := mul_le_mul_of_nonneg_left h1.le (by positivity)
  linarith

/-- Pissarides, pp. 20–21: "the productivity effect on market tightness and unemployment takes
place because of the fixed income ... of unemployed workers, `z`": with `z = 0` the equilibrium
tightness is the same at every productivity level `p > 0`. -/
theorem statics_p_z0 {q : ℝ → ℝ} {r lam β c p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hc : 0 < c) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β p₁ 0 (p₁ * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β p₂ 0 (p₂ * c) θ₂ = 0) : θ₁ = θ₂ := by
  have hq₁ := hq θ₁ hθ₁
  refine equilibrium_theta_unique hrl hβ0 (mul_pos hp₂ hc) hq hanti hθ₁ hθ₂ ?_ h₂
  rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
  have key : p₁ * ((1 - β) * (p₂ - 0) - (r + lam) * (p₂ * c) / q θ₁ - β * (p₂ * c) * θ₁) =
      p₂ * ((1 - β) * (p₁ - 0) - (r + lam) * (p₁ * c) / q θ₁ - β * (p₁ * c) * θ₁) := by ring
  rw [h₁, mul_zero] at key
  rcases mul_eq_zero.mp key with h | h
  · exact absurd h hp₁.ne'
  · exact h

/-- Pissarides, p. 21: "A higher nonmarket return for workers, shown by a higher `z` ... increases
wages but reduces market tightness ... reducing vacancies and increasing unemployment": for
`z₁ < z₂`, `θ₂ < θ₁`, `w₁ < w₂` (read off the job creation curve (1.22)), `u₁ < u₂` and
`v₂ < v₁`. -/
theorem statics_z {q : ℝ → ℝ} {r lam β p c z₁ z₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hz : z₁ < z₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β p z₁ (p * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β p z₂ (p * c) θ₂ = 0) :
    θ₂ < θ₁ ∧ (1 - β) * z₁ + β * p * (1 + c * θ₁) < (1 - β) * z₂ + β * p * (1 + c * θ₂) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ ∧
      θ₂ * matching_ssUnemp q lam θ₂ < θ₁ * matching_ssUnemp q lam θ₁ := by
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (P := p) (z := z₂)
    hrl hβ0 (mul_pos hp hc) hq hanti
  have hlt : θ₂ < θ₁ := by
    refine statics_lt_of_neg hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
    nlinarith
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₂ hlt, statics_v_mono hlam hq hanti hθ₂ hlt⟩
  -- on the job creation curve `w = p − (r + λ)pc/q(θ)`
  rw [equilibrium_gap_eq hq₁.ne'] at h₁
  rw [equilibrium_gap_eq hq₂.ne'] at h₂
  have hd : (r + lam) * (p * c) / q θ₂ < (r + lam) * (p * c) / q θ₁ :=
    div_lt_div_of_pos_left (by positivity) hq₁ (hanti hθ₂ hθ₁ hlt)
  nlinarith

/-- Pissarides, p. 21: "A higher `β` has similar effects": for `β₁ < β₂` (with `p > z`),
`θ₂ < θ₁`, `w₁ < w₂`, `u₁ < u₂` and `v₂ < v₁`. -/
theorem statics_beta {q : ℝ → ℝ} {r lam p c z β₁ β₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 ≤ β₁) (hβ12 : β₁ < β₂) (hp : 0 < p) (hc : 0 < c) (hpz : z < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β₁ p z (p * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β₂ p z (p * c) θ₂ = 0) :
    θ₂ < θ₁ ∧ (1 - β₁) * z + β₁ * p * (1 + c * θ₁) < (1 - β₂) * z + β₂ * p * (1 + c * θ₂) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ ∧
      θ₂ * matching_ssUnemp q lam θ₂ < θ₁ * matching_ssUnemp q lam θ₁ := by
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (β := β₂) (P := p) (z := z)
    hrl (by linarith)
    (mul_pos hp hc) hq hanti
  have hlt : θ₂ < θ₁ := by
    refine statics_lt_of_neg hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
    have : 0 < (β₂ - β₁) * ((p - z) + p * c * θ₁) :=
      mul_pos (by linarith) (by have : 0 < p * c * θ₁ := by positivity
                                linarith)
    nlinarith
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₂ hlt, statics_v_mono hlam hq hanti hθ₂ hlt⟩
  rw [equilibrium_gap_eq hq₁.ne'] at h₁
  rw [equilibrium_gap_eq hq₂.ne'] at h₂
  have hd : (r + lam) * (p * c) / q θ₂ < (r + lam) * (p * c) / q θ₁ :=
    div_lt_div_of_pos_left (by positivity) hq₁ (hanti hθ₂ hθ₁ hlt)
  nlinarith

/-- Pissarides, p. 22: "A higher real interest rate ... shifts the job creation curve ... to the
left ... lower tightness and wage rate ... The higher interest rate increases unemployment and
reduces vacancies": for `r₁ < r₂`, `θ₂ < θ₁`, `w₂ < w₁`, `u₁ < u₂` and `v₂ < v₁`. -/
theorem statics_r {q : ℝ → ℝ} {lam β p c z r₁ r₂ θ₁ θ₂ : ℝ} (hrl : 0 < r₁ + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hr : r₁ < r₂) (hp : 0 < p) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r₁ lam β p z (p * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r₂ lam β p z (p * c) θ₂ = 0) :
    θ₂ < θ₁ ∧ (1 - β) * z + β * p * (1 + c * θ₂) < (1 - β) * z + β * p * (1 + c * θ₁) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₂ ∧
      θ₂ * matching_ssUnemp q lam θ₂ < θ₁ * matching_ssUnemp q lam θ₁ := by
  have hq₁ := hq θ₁ hθ₁
  have hF := equilibrium_gap_strictAnti (r := r₂) (lam := lam) (P := p) (z := z)
    (by linarith) hβ0.le
    (mul_pos hp hc) hq hanti
  have hlt : θ₂ < θ₁ := by
    refine statics_lt_of_neg hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
    have e : (r₂ + lam) * (p * c) / q θ₁ =
        (r₁ + lam) * (p * c) / q θ₁ + (r₂ - r₁) * (p * c) / q θ₁ := by ring
    have : 0 < (r₂ - r₁) * (p * c) / q θ₁ := div_pos (mul_pos (by linarith) (by positivity)) hq₁
    linarith
  refine ⟨hlt, ?_, statics_u_anti hlam hq hmono hθ₂ hlt, statics_v_mono hlam hq hanti hθ₂ hlt⟩
  have : 0 < β * p * c := by positivity
  nlinarith

/-- Pissarides, p. 22: a higher job destruction rate `λ` lowers tightness and the wage rate, and
"increases unemployment" (it also shifts the Beveridge curve out: `u` rises at given `θ`): for
`λ₁ < λ₂`, `θ₂ < θ₁`, `w₂ < w₁`, `λ₁/(λ₁ + θ₁q(θ₁)) < λ₂/(λ₂ + θ₂q(θ₂))`, and at given `θ`,
`λ₁/(λ₁ + θq(θ)) < λ₂/(λ₂ + θq(θ))`. -/
theorem statics_lam {q : ℝ → ℝ} {r β p c z lam₁ lam₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam₁)
    (hlam : 0 < lam₁) (hβ0 : 0 < β) (hl : lam₁ < lam₂) (hp : 0 < p) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam₁ β p z (p * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam₂ β p z (p * c) θ₂ = 0) :
    θ₂ < θ₁ ∧ (1 - β) * z + β * p * (1 + c * θ₂) < (1 - β) * z + β * p * (1 + c * θ₁) ∧
      matching_ssUnemp q lam₁ θ₁ < matching_ssUnemp q lam₂ θ₂ ∧
      ∀ θ > 0, matching_ssUnemp q lam₁ θ < matching_ssUnemp q lam₂ θ := by
  have hq₁ := hq θ₁ hθ₁
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam₂) (P := p) (z := z)
    (by linarith) hβ0.le
    (mul_pos hp hc) hq hanti
  have hlt : θ₂ < θ₁ := by
    refine statics_lt_of_neg hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq hq₁.ne'] at h₁ ⊢
    have e : (r + lam₂) * (p * c) / q θ₁ =
        (r + lam₁) * (p * c) / q θ₁ + (lam₂ - lam₁) * (p * c) / q θ₁ := by ring
    have : 0 < (lam₂ - lam₁) * (p * c) / q θ₁ :=
      div_pos (mul_pos (by linarith) (by positivity)) hq₁
    linarith
  have hshift : ∀ θ > 0, matching_ssUnemp q lam₁ θ < matching_ssUnemp q lam₂ θ := by
    intro θ hθ
    have hf : 0 < θ * q θ := mul_pos hθ (hq θ hθ)
    simp only [matching_ssUnemp]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hlt, ?_, ?_, hshift⟩
  · have : 0 < β * p * c := by positivity
    nlinarith
  · exact (hshift θ₁ hθ₁).trans (statics_u_anti (by linarith) hq hmono hθ₂ hlt)

/-- Pissarides, p. 22 (Cobb–Douglas example): for `s > 0`, `q(s²) = A/s` when `q(θ) = Aθ^{−1/2}`
(Cobb–Douglas matching `m = Au^{1/2}v^{1/2}`). -/
theorem statics_cd_half {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    dm_q (dm_cdMatching A (1 / 2) hA (by norm_num) (by norm_num)) (s ^ 2) = A / s := by
  rw [dm_cd_q hA (by norm_num) (by norm_num) (by positivity), Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le, div_eq_mul_inv]

/-- Pissarides, p. 22: "The higher job destruction rate ... has uncertain effect on vacancies" —
vacancies can rise: with `q(θ) = θ^{−1/2}`, `β = 1/2`, `p = 1`, `c = 1/100`, `z = 19/25` and
`r = 9/10`, the equilibrium tightness is `16` at `λ = 1/10` and `4` at `λ = 41/10` (each the unique
solution of (1.24)), and vacancies `v = θu` rise from `16/41` to `164/61`. -/
theorem statics_lam_v_up :
    let q := dm_q (dm_cdMatching 1 (1 / 2) one_pos (by norm_num) (by norm_num))
    (∀ θ > 0, equilibrium_gap q (9 / 10) (1 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 16) ∧
    (∀ θ > 0, equilibrium_gap q (9 / 10) (41 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 4) ∧
    16 * matching_ssUnemp q (1 / 10) 16 = 16 / 41 ∧
    4 * matching_ssUnemp q (41 / 10) 4 = 164 / 61 ∧ (16 / 41 : ℝ) < 164 / 61 := by
  intro q
  have q16 : q 16 = 1 / 4 := by
    have := statics_cd_half (A := 1) (s := 4) one_pos (by norm_num); norm_num at this ⊢; exact this
  have q4 : q 4 = 1 / 2 := by
    have := statics_cd_half (A := 1) (s := 2) one_pos (by norm_num); norm_num at this ⊢; exact this
  have hq : ∀ θ > 0, 0 < q θ := fun θ hθ => dm_q_pos _ hθ
  have hanti : StrictAntiOn q (Set.Ioi 0) := dm_q_strictAntiOn _
  have g16 : equilibrium_gap q (9 / 10) (1 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 16 = 0 := by
    rw [equilibrium_gap_eq (by rw [q16]; norm_num), q16]; norm_num
  have g4 : equilibrium_gap q (9 / 10) (41 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 4 = 0 := by
    rw [equilibrium_gap_eq (by rw [q4]; norm_num), q4]; norm_num
  refine ⟨fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g16⟩,
    fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g4⟩, ?_, ?_, by norm_num⟩
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num) hq hanti hθ
      (by norm_num) h g16
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num) hq hanti hθ
      (by norm_num) h g4
  · simp only [matching_ssUnemp, q16]; norm_num
  · simp only [matching_ssUnemp, q4]; norm_num

/-- Pissarides, p. 22: the effect of `λ` on vacancies is uncertain — vacancies can fall: with the
parameters of `statics_lam_v_up` but `r = 1/10`, the equilibrium tightness is `16` at `λ = 9/10`
and `4` at `λ = 49/10`, and vacancies fall from `144/49` to `196/69`. -/
theorem statics_lam_v_down :
    let q := dm_q (dm_cdMatching 1 (1 / 2) one_pos (by norm_num) (by norm_num))
    (∀ θ > 0, equilibrium_gap q (1 / 10) (9 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 16) ∧
    (∀ θ > 0, equilibrium_gap q (1 / 10) (49 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 4) ∧
    16 * matching_ssUnemp q (9 / 10) 16 = 144 / 49 ∧
    4 * matching_ssUnemp q (49 / 10) 4 = 196 / 69 ∧ (196 / 69 : ℝ) < 144 / 49 := by
  intro q
  have q16 : q 16 = 1 / 4 := by
    have := statics_cd_half (A := 1) (s := 4) one_pos (by norm_num); norm_num at this ⊢; exact this
  have q4 : q 4 = 1 / 2 := by
    have := statics_cd_half (A := 1) (s := 2) one_pos (by norm_num); norm_num at this ⊢; exact this
  have hq : ∀ θ > 0, 0 < q θ := fun θ hθ => dm_q_pos _ hθ
  have hanti : StrictAntiOn q (Set.Ioi 0) := dm_q_strictAntiOn _
  have g16 : equilibrium_gap q (1 / 10) (9 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 16 = 0 := by
    rw [equilibrium_gap_eq (by rw [q16]; norm_num), q16]; norm_num
  have g4 : equilibrium_gap q (1 / 10) (49 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 4 = 0 := by
    rw [equilibrium_gap_eq (by rw [q4]; norm_num), q4]; norm_num
  refine ⟨fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g16⟩,
    fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g4⟩, ?_, ?_, by norm_num⟩
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num) hq hanti hθ
      (by norm_num) h g16
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num) hq hanti hθ
      (by norm_num) h g4
  · simp only [matching_ssUnemp, q16]; norm_num
  · simp only [matching_ssUnemp, q4]; norm_num

/-- Pissarides, pp. 22–23: mismatch. A fall in matching efficiency, `q ↦ Aq` with `A` lower,
"reduc[es] wages and equilibrium tightness" and shifts the Beveridge curve out, giving "more
unemployment": for `0 < A₁ < A₂`, the equilibria satisfy `θ₁ < θ₂`, `w₁ < w₂`, and
`u₂ < u₁` with `u = λ/(λ + θAq(θ))`; at given `θ`, `u` is higher at `A₁`. -/
theorem statics_mismatch {q : ℝ → ℝ} {r lam β p c z A₁ A₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hA : 0 < A₁) (hA12 : A₁ < A₂) (hp : 0 < p) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap (fun θ => A₁ * q θ) r lam β p z (p * c) θ₁ = 0)
    (h₂ : equilibrium_gap (fun θ => A₂ * q θ) r lam β p z (p * c) θ₂ = 0) :
    θ₁ < θ₂ ∧ (1 - β) * z + β * p * (1 + c * θ₁) < (1 - β) * z + β * p * (1 + c * θ₂) ∧
      matching_ssUnemp (fun θ => A₂ * q θ) lam θ₂ < matching_ssUnemp (fun θ => A₁ * q θ) lam θ₁ ∧
      ∀ θ > 0, matching_ssUnemp (fun θ => A₂ * q θ) lam θ <
        matching_ssUnemp (fun θ => A₁ * q θ) lam θ := by
  have hA₂ : 0 < A₂ := hA.trans hA12
  have hq₁ := hq θ₁ hθ₁
  have hqA : ∀ θ > 0, 0 < A₂ * q θ := fun θ hθ => mul_pos hA₂ (hq θ hθ)
  have hantiA : StrictAntiOn (fun θ => A₂ * q θ) (Set.Ioi 0) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (hanti hx hy hxy) hA₂
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (P := p) (z := z) hrl hβ0.le
    (mul_pos hp hc) hqA hantiA
  have hlt : θ₁ < θ₂ := by
    refine statics_lt_of_pos hF hθ₁ hθ₂ h₂ ?_
    rw [equilibrium_gap_eq (q := fun θ => A₁ * q θ) (θ := θ₁) (mul_pos hA hq₁).ne'] at h₁
    rw [equilibrium_gap_eq (q := fun θ => A₂ * q θ) (θ := θ₁) (mul_pos hA₂ hq₁).ne']
    have : (r + lam) * (p * c) / (A₂ * q θ₁) < (r + lam) * (p * c) / (A₁ * q θ₁) :=
      div_lt_div_of_pos_left (by positivity) (mul_pos hA hq₁)
        (mul_lt_mul_of_pos_right hA12 hq₁)
    linarith
  have hshift : ∀ θ > 0, matching_ssUnemp (fun θ => A₂ * q θ) lam θ <
      matching_ssUnemp (fun θ => A₁ * q θ) lam θ := by
    intro θ hθ
    have hf : 0 < θ * q θ := mul_pos hθ (hq θ hθ)
    simp only [matching_ssUnemp]
    refine div_lt_div_of_pos_left hlam (by nlinarith) ?_
    nlinarith
  refine ⟨hlt, ?_, ?_, hshift⟩
  · have : 0 < β * p * c := by positivity
    nlinarith
  · have hm := hmono hθ₁ hθ₂ hlt
    simp only at hm
    have hf : 0 < θ₁ * q θ₁ := mul_pos hθ₁ hq₁
    simp only [matching_ssUnemp]
    refine div_lt_div_of_pos_left hlam (by nlinarith) ?_
    nlinarith

/-- Pissarides, p. 23: with lower matching efficiency there is "more unemployment but ... no
apparent change in vacancies"; in fact vacancies can rise: with `q_A(θ) = Aθ^{−1/2}`, `β = 1/2`,
`p = 1`, `c = 1/100`, `z = 19/25`, `r = λ = 1/2`, the equilibrium tightness is `16` at `A = 1` and
`4` at `A = 1/5`, and vacancies rise from `16/9` to `20/9`. -/
theorem statics_mismatch_v_up :
    let q₁ := dm_q (dm_cdMatching 1 (1 / 2) one_pos (by norm_num) (by norm_num))
    let q₂ := dm_q (dm_cdMatching (1 / 5) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (∀ θ > 0, equilibrium_gap q₁ (1 / 2) (1 / 2) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 16) ∧
    (∀ θ > 0, equilibrium_gap q₂ (1 / 2) (1 / 2) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 4) ∧
    16 * matching_ssUnemp q₁ (1 / 2) 16 = 16 / 9 ∧
    4 * matching_ssUnemp q₂ (1 / 2) 4 = 20 / 9 ∧ (16 / 9 : ℝ) < 20 / 9 := by
  intro q₁ q₂
  have q16 : q₁ 16 = 1 / 4 := by
    have := statics_cd_half (A := 1) (s := 4) one_pos (by norm_num); norm_num at this ⊢; exact this
  have q4 : q₂ 4 = 1 / 10 := by
    have := statics_cd_half (A := 1 / 5) (s := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have g16 : equilibrium_gap q₁ (1 / 2) (1 / 2) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 16 = 0 := by
    rw [equilibrium_gap_eq (by rw [q16]; norm_num), q16]; norm_num
  have g4 : equilibrium_gap q₂ (1 / 2) (1 / 2) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 4 = 0 := by
    rw [equilibrium_gap_eq (by rw [q4]; norm_num), q4]; norm_num
  refine ⟨fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g16⟩,
    fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g4⟩, ?_, ?_, by norm_num⟩
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _) hθ (by norm_num) h g16
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _) hθ (by norm_num) h g4
  · simp only [matching_ssUnemp, q16]; norm_num
  · simp only [matching_ssUnemp, q4]; norm_num

/-- Pissarides, p. 23: with lower matching efficiency vacancies can also fall: with the parameters
of `statics_mismatch_v_up` but `r = 1/10`, `λ = 39/10`, the equilibrium tightness is `16` at
`A = 4` and `4` at `A = 4/5`, and vacancies fall from `624/199` to `156/55`. -/
theorem statics_mismatch_v_down :
    let q₁ := dm_q (dm_cdMatching 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    let q₂ := dm_q (dm_cdMatching (4 / 5) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (∀ θ > 0, equilibrium_gap q₁ (1 / 10) (39 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 16) ∧
    (∀ θ > 0, equilibrium_gap q₂ (1 / 10) (39 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) θ = 0 ↔
      θ = 4) ∧
    16 * matching_ssUnemp q₁ (39 / 10) 16 = 624 / 199 ∧
    4 * matching_ssUnemp q₂ (39 / 10) 4 = 156 / 55 ∧ (156 / 55 : ℝ) < 624 / 199 := by
  intro q₁ q₂
  have q16 : q₁ 16 = 1 := by
    have := statics_cd_half (A := 4) (s := 4) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have q4 : q₂ 4 = 2 / 5 := by
    have := statics_cd_half (A := 4 / 5) (s := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; exact this
  have g16 : equilibrium_gap q₁ (1 / 10) (39 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 16 = 0 := by
    rw [equilibrium_gap_eq (by rw [q16]; norm_num), q16]; norm_num
  have g4 : equilibrium_gap q₂ (1 / 10) (39 / 10) (1 / 2) 1 (19 / 25) (1 * (1 / 100)) 4 = 0 := by
    rw [equilibrium_gap_eq (by rw [q4]; norm_num), q4]; norm_num
  refine ⟨fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g16⟩,
    fun θ hθ => ⟨fun h => ?_, fun h => h ▸ g4⟩, ?_, ?_, by norm_num⟩
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _) hθ (by norm_num) h g16
  · exact equilibrium_theta_unique (by norm_num) (by norm_num) (by norm_num)
      (fun θ hθ => dm_q_pos _ hθ) (dm_q_strictAntiOn _) hθ (by norm_num) h g4
  · simp only [matching_ssUnemp, q16]; norm_num
  · simp only [matching_ssUnemp, q4]; norm_num

/-- Pissarides, (1.25), p. 21: with unemployment benefits `z = ρw` (replacement rate `ρ`) the wage
equation (1.20) becomes `w = β(1 + cθ)p/(1 − (1 − β)ρ)`. -/
theorem eq_1_25 {β p c θ ρ w z : ℝ} (hD : 1 - (1 - β) * ρ ≠ 0) (hz : z = ρ * w)
    (h20 : w = (1 - β) * z + β * p * (1 + c * θ)) :
    w = β * (1 + c * θ) / (1 - (1 - β) * ρ) * p := by
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hD]
  rw [hz] at h20
  linear_combination -h20

/-- Pissarides, (1.26), p. 21: with the wage equation (1.25) the job creation condition (1.22)
becomes `1 − β(1 + cθ)/(1 − (1 − β)ρ) − (r + λ)c/q(θ) = 0` (for `p > 0`). -/
theorem eq_1_26 {r lam β p c θ ρ qθ : ℝ} (hp : 0 < p) :
    p - β * (1 + c * θ) / (1 - (1 - β) * ρ) * p - (r + lam) * (p * c) / qθ = 0 ↔
      1 - β * (1 + c * θ) / (1 - (1 - β) * ρ) - (r + lam) * c / qθ = 0 := by
  have e : p - β * (1 + c * θ) / (1 - (1 - β) * ρ) * p - (r + lam) * (p * c) / qθ =
      p * (1 - β * (1 + c * θ) / (1 - (1 - β) * ρ) - (r + lam) * c / qθ) := by ring
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp.ne'
    · exact h
  · intro h; rw [h, mul_zero]

/-- Pissarides, p. 21: "making the equilibrium `θ` independent of productivity. Equilibrium
unemployment is then also independent of the average level of productivity": with `z = ρw`,
`1 − (1 − β)ρ ≠ 0`, the pair `(θ, w)` solves (1.22)–(1.23) at productivity
`p₁ > 0` for some `w` iff it does at `p₂ > 0`. -/
theorem statics_rho_neutral {q : ℝ → ℝ} {r lam β c ρ p₁ p₂ θ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hD : 1 - (1 - β) * ρ ≠ 0) :
    (∃ w, p₁ - w - (r + lam) * (p₁ * c) / q θ = 0 ∧
        w = (1 - β) * (ρ * w) + β * p₁ * (1 + c * θ)) ↔
      (∃ w, p₂ - w - (r + lam) * (p₂ * c) / q θ = 0 ∧
        w = (1 - β) * (ρ * w) + β * p₂ * (1 + c * θ)) := by
  have reduce : ∀ p : ℝ, 0 < p → ((∃ w, p - w - (r + lam) * (p * c) / q θ = 0 ∧
      w = (1 - β) * (ρ * w) + β * p * (1 + c * θ)) ↔
      1 - β * (1 + c * θ) / (1 - (1 - β) * ρ) - (r + lam) * c / q θ = 0) := by
    intro p hp
    constructor
    · rintro ⟨w, h22, h23⟩
      have h25 := eq_1_25 (z := ρ * w) hD rfl h23
      rw [h25] at h22
      exact (eq_1_26 hp).1 h22
    · intro h
      refine ⟨β * (1 + c * θ) / (1 - (1 - β) * ρ) * p, (eq_1_26 hp).2 h, ?_⟩
      field_simp
      ring
  rw [reduce p₁ hp₁, reduce p₂ hp₂]

/-- Pissarides, p. 21: "(or higher `ρ` if the wage equation is (1.25)) ... reduces market
tightness": for `0 ≤ ρ₁ < ρ₂ < 1`, `0 < β < 1`, the solutions of (1.26) satisfy `θ₂ < θ₁`. -/
theorem statics_rho {q : ℝ → ℝ} {r lam β c ρ₁ ρ₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ < ρ₂) (hρ1 : ρ₂ < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : 1 - β * (1 + c * θ₁) / (1 - (1 - β) * ρ₁) - (r + lam) * c / q θ₁ = 0)
    (h₂ : 1 - β * (1 + c * θ₂) / (1 - (1 - β) * ρ₂) - (r + lam) * c / q θ₂ = 0) : θ₂ < θ₁ := by
  have hD₁ : 0 < 1 - (1 - β) * ρ₁ := by nlinarith
  have hD₂ : 0 < 1 - (1 - β) * ρ₂ := by nlinarith
  have hD12 : 1 - (1 - β) * ρ₂ < 1 - (1 - β) * ρ₁ := by nlinarith
  set F : ℝ → ℝ := fun θ => 1 - β * (1 + c * θ) / (1 - (1 - β) * ρ₂) - (r + lam) * c / q θ
  have hF : StrictAntiOn F (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [F]
    have h1 : (r + lam) * c / q x < (r + lam) * c / q y :=
      div_lt_div_of_pos_left (mul_pos hrl hc) (hq y hy) (hanti hx hy hxy)
    have h2 : β * (1 + c * x) / (1 - (1 - β) * ρ₂) < β * (1 + c * y) / (1 - (1 - β) * ρ₂) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by nlinarith) hβ0) hD₂
    linarith
  refine statics_lt_of_neg hF hθ₁ hθ₂ h₂ ?_
  simp only [F]
  have : β * (1 + c * θ₁) / (1 - (1 - β) * ρ₁) < β * (1 + c * θ₁) / (1 - (1 - β) * ρ₂) :=
    div_lt_div_of_pos_left (by positivity) hD₂ hD12
  linarith

end Pissarides.LaborMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §1.6: capital

Pissarides, §1.6, pp. 23–26. The firm rents capital `k` per efficiency unit of labour in a perfect
second-hand market; `f` is output per efficiency unit, concave with derivative `f′`.

* `eq_1_27`: `r(J + pk) = pf(k) − δpk − w − λJ` (1.27) is (1.8) with `p` replaced by
  `p[f(k) − (r + δ)k]`, and gives `J = (p[f(k) − (r + δ)k] − w)/(r + λ)`.
* `eq_1_28`: `k > 0` maximises the job value `J(k)` iff `f′(k) = r + δ` (1.28), for concave `f`;
  `capital_mpl`: then `f(k) − (r + δ)k = f(k) − kf′(k)`, the marginal product of an efficiency
  unit of labour (p. 25).
* `eq_1_29`: with `f′` strictly decreasing (`f″ < 0`) the interest rate determines a unique `k`,
  lower at a higher `r`.
* `eq_1_31`: the asset equations with capital and the sharing rule give the wage equation
  `w = (1 − β)z + βp[f(k) − (r + δ)k + cθ]` (1.31) and the job creation condition (1.30).
* `eq_1_29_32`: the system (1.29)–(1.32) is recursive: given `k`, there is a unique
  `(u, θ, w)` solving (1.30)–(1.32) (p. 25).
* `capital_statics_p`: "the parametric effects ... are not altered by the introduction of
  capital" — the productivity effects of `statics_p` hold with capital.
* `capital_aggregates`: aggregate capital `L(1 − u)pk` and output `L(1 − u)pf(k)` (p. 25, with
  constant returns `F(K, pN) = pN f(K/pN)`).

Departure: the book's "product `p` is multiplied by `[f(k) − (r + δ)k]` in all expressions"
(p. 25) applies to output only; the hiring cost stays `pc`, as in (1.30)–(1.31).
-/

namespace Pissarides.LaborMarket

open Filter Topology

/-- Pissarides, (1.27), p. 24: `r(J + pk) = pf(k) − δpk − w − λJ` iff
`rJ = p[f(k) − (r + δ)k] − w − λJ` ((1.8) with `p` replaced by `p[f(k) − (r + δ)k]`, p. 25),
iff `J = (p[f(k) − (r + δ)k] − w)/(r + λ)`. -/
theorem eq_1_27 {r lam δ p w J k fk : ℝ} (hrl : r + lam ≠ 0) :
    (r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      r * J = p * (fk - (r + δ) * k) - w - lam * J) ∧
    (r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      J = (p * (fk - (r + δ) * k) - w) / (r + lam)) := by
  have h1 : r * (J + p * k) = p * fk - δ * p * k - w - lam * J ↔
      r * J = p * (fk - (r + δ) * k) - w - lam * J := by
    constructor <;> intro h <;> linarith
  refine ⟨h1, ?_⟩
  rw [h1, eq_div_iff hrl]
  constructor <;> intro h <;> linarith

/-- Pissarides, (1.28), p. 25: "The maximization of `J` with respect to `k` gives ...
`f′(k) = r + δ`": for `f` concave on `k > 0` with derivative `f′`, `p > 0` and `r + λ > 0`,
`k* > 0` maximises `J(k) = (p[f(k) − (r + δ)k] − w)/(r + λ)` over `k > 0` iff
`f′(k*) = r + δ`. -/
theorem eq_1_28 {f f' : ℝ → ℝ} {r lam δ p w k₀ : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) f) (hd : ∀ k > 0, HasDerivAt f (f' k) k) (hk₀ : 0 < k₀) :
    (∀ k > 0, (p * (f k - (r + δ) * k) - w) / (r + lam) ≤
        (p * (f k₀ - (r + δ) * k₀) - w) / (r + lam)) ↔ f' k₀ = r + δ := by
  set g : ℝ → ℝ := fun k => f k - (r + δ) * k with hg
  have hgd : ∀ k > 0, HasDerivAt g (f' k - (r + δ)) k := fun k hk => by
    have h := (hd k hk).sub ((hasDerivAt_id k).const_mul (r + δ))
    simp only [id, mul_one] at h
    exact h
  have hgc : ConcaveOn ℝ (Set.Ioi 0) g := by
    have hl : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun k => (r + δ) * k) :=
      (LinearMap.mul ℝ ℝ (r + δ)).convexOn (convex_Ioi 0)
    exact hconc.sub hl
  have hJ : ∀ k k' : ℝ, (p * g k - w) / (r + lam) ≤ (p * g k' - w) / (r + lam) ↔ g k ≤ g k' := by
    intro k k'
    rw [div_le_div_iff_of_pos_right hrl]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hJ' : ∀ k, (p * (f k - (r + δ) * k) - w) / (r + lam) = (p * g k - w) / (r + lam) :=
    fun _ => rfl
  simp only [hJ', hJ]
  constructor
  · intro hmax
    have hloc : IsLocalMax g k₀ := by
      filter_upwards [Ioi_mem_nhds hk₀] with k hk
      exact hmax k hk
    have := hloc.hasDerivAt_eq_zero (hgd k₀ hk₀)
    linarith
  · intro hfoc k hk
    have h0 : HasDerivAt g 0 k₀ := by
      have := hgd k₀ hk₀; rwa [hfoc, sub_self] at this
    rcases lt_trichotomy k k₀ with hlt | heq | hgt
    · have := hgc.le_slope_of_hasDerivAt (Set.mem_Ioi.mpr hk) (Set.mem_Ioi.mpr hk₀) hlt h0
      rw [slope_def_field] at this
      have hpos : 0 < k₀ - k := by linarith
      rw [le_div_iff₀ hpos] at this
      linarith
    · rw [heq]
    · have := hgc.slope_le_of_hasDerivAt (Set.mem_Ioi.mpr hk₀) (Set.mem_Ioi.mpr hk) hgt h0
      rw [slope_def_field] at this
      have hpos : 0 < k - k₀ := by linarith
      rw [div_le_iff₀ hpos] at this
      linarith

/-- Pissarides, p. 25: "with (1.28) holding, the term in the square brackets is the marginal
product of an efficiency unit of labor, `f(k) − kf′(k)`". -/
theorem capital_mpl {r δ k fk f'k : ℝ} (h28 : f'k = r + δ) :
    fk - (r + δ) * k = fk - k * f'k := by
  rw [h28]; ring

/-- Pissarides, (1.29), p. 25: "With knowledge of `r`, equation (1.29) gives the capital-labor
ratio": with `f′` strictly decreasing on `k > 0` (`f″ < 0`) at most one `k > 0` solves
`f′(k) = r + δ`, and a higher interest rate gives a lower `k`. -/
theorem eq_1_29 {f' : ℝ → ℝ} {δ r₁ r₂ k₁ k₂ : ℝ} (hanti : StrictAntiOn f' (Set.Ioi 0))
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (h₁ : f' k₁ = r₁ + δ) (h₂ : f' k₂ = r₂ + δ) :
    (r₁ = r₂ → k₁ = k₂) ∧ (r₁ < r₂ → k₂ < k₁) := by
  refine ⟨fun h => hanti.injOn hk₁ hk₂ (by rw [h₁, h₂, h]), fun h => ?_⟩
  by_contra hc
  have := hanti.antitoneOn hk₁ hk₂ (not_lt.mp hc)
  linarith

/-- Pissarides, (1.30)–(1.31), p. 25: with `y = f(k) − (r + δ)k`, the job value equation
`rJ = py − w − λJ` (the rearranged (1.27)), the worker equations (1.10)–(1.11), free entry
`J = pc/q(θ)` and the sharing rule (1.17) with `V = 0` give the job creation condition
`py − w − (r + λ)pc/q(θ) = 0` (1.30) and the wage equation `w = (1 − β)z + βp[y + cθ]` (1.31):
"the wage bargain is not affected by the introduction of capital". -/
theorem eq_1_31 {r lam β p c z θ qθ y w J W U : ℝ} (hβ1 : β < 1) (hq : 0 < qθ)
    (h27 : r * J = p * y - w - lam * J) (h7 : J = p * c / qθ)
    (h10 : r * U = z + θ * qθ * (W - U)) (h11 : r * W = w + lam * (U - W))
    (h17 : W - U = β * (J + W - 0 - U)) :
    p * y - w - (r + lam) * (p * c) / qθ = 0 ∧ w = (1 - β) * z + β * p * (y + c * θ) := by
  have h15 : r * W = w - lam * (W - U) := by linarith
  have h18 := eq_1_18 h27 h15 h17
  have h19 := eq_1_19 hβ1 hq h10 h17 h7
  have e : (r + lam) * (p * c) / qθ = r * J + lam * J := by rw [h7]; ring
  refine ⟨by linarith, ?_⟩
  have h1β : (1 - β) ≠ 0 := by linarith
  rw [h18, h19]
  field_simp
  ring

/-- Pissarides, (1.29)–(1.32), p. 25: "For given interest rate, the equilibrium system in (1.29)
to (1.32) is recursive": given `k` (from (1.29)) with `y = f(k) − (r + δ)k > 0` and `py > z`,
there is exactly one `(u, θ, w)` with `θ > 0` solving (1.30), (1.31) and (1.32), under the
hypotheses on `q` of `eq_1_21_23`. -/
theorem eq_1_29_32 {q : ℝ → ℝ} {r lam β p z c y : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c) (hpz : z < p * y)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ × ℝ, 0 < x.2.1 ∧ x.1 = lam / (lam + x.2.1 * q x.2.1) ∧
      p * y - x.2.2 - (r + lam) * (p * c) / q x.2.1 = 0 ∧
      x.2.2 = (1 - β) * z + β * p * (y + c * x.2.1) := by
  have hK : 0 < p * c := mul_pos hp hc
  have hred : ∀ θ w, q θ ≠ 0 → w = (1 - β) * z + β * p * (y + c * θ) →
      (p * y - w - (r + lam) * (p * c) / q θ = 0 ↔
        equilibrium_gap q r lam β (p * y) z (p * c) θ = 0) := by
    intro θ w hqθ hw
    rw [equilibrium_gap_eq hqθ, hw]
    constructor <;> intro h <;> linarith
  obtain ⟨θ, hθ0, hθ⟩ := equilibrium_theta_exists hrl hβ0 hβ1 hK hpz hq hcont hinada
  refine ⟨(lam / (lam + θ * q θ), θ, (1 - β) * z + β * p * (y + c * θ)),
    ⟨hθ0, rfl, (hred θ _ (hq θ hθ0).ne' rfl).2 hθ, rfl⟩, ?_⟩
  rintro ⟨u', θ', w'⟩ ⟨h0, h1, h2, h3⟩
  simp only at h0 h1 h2 h3
  have hg := (hred θ' w' (hq θ' h0).ne' h3).1 h2
  have he : θ' = θ := equilibrium_theta_unique hrl hβ0.le hK hq hanti h0 hθ0 hg hθ
  subst he
  rw [h1, h3]

/-- Pissarides, p. 25: "The parametric effects described with the aid of figures 1.1 and 1.2 are
not altered by the introduction of capital": with `y = f(k) − (r + δ)k > 0` fixed and `z > 0`, a
higher productivity `p` raises tightness, wages (1.31) and vacancies and lowers unemployment. -/
theorem capital_statics_p {q : ℝ → ℝ} {r lam β z c y p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hy : 0 < y) (hp : 0 < p₁)
    (hp12 : p₁ < p₂) (hz : 0 < z) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_gap q r lam β (p₁ * y) z (p₁ * c) θ₁ = 0)
    (h₂ : equilibrium_gap q r lam β (p₂ * y) z (p₂ * c) θ₂ = 0) :
    θ₁ < θ₂ ∧ (1 - β) * z + β * p₁ * (y + c * θ₁) < (1 - β) * z + β * p₂ * (y + c * θ₂) ∧
      matching_ssUnemp q lam θ₂ < matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₂ * matching_ssUnemp q lam θ₂ := by
  have e : ∀ x : ℝ, x * c = x * y * (c / y) := fun x => by field_simp
  have ew : ∀ x θ : ℝ, β * x * (y + c * θ) = β * (x * y) * (1 + c / y * θ) := fun x θ => by
    field_simp
  rw [e] at h₁ h₂
  have h := statics_p hrl hlam hβ0 hβ1 (div_pos hc hy) (mul_pos hp hy)
    (mul_lt_mul_of_pos_right hp12 hy) hz hq hanti hmono hθ₁ hθ₂ h₁ h₂
  rw [ew, ew]
  exact h

/-- Pissarides, p. 25: "The equilibrium aggregate capital stock in this economy is `L(1 − u)pk`
and equilibrium employment `L(1 − u)`, so aggregate output is `L(1 − u)pf(k)`": with
`N = L(1 − u)`, `k = K/(pN)`, `f(k) = F(k, 1)` and `F` homogeneous of degree one,
`K = L(1 − u)pk` and `F(K, pN) = L(1 − u)pf(k)`. -/
theorem capital_aggregates {F : ℝ → ℝ → ℝ} {L u p K : ℝ}
    (hF : ∀ t a b : ℝ, 0 < t → F (t * a) (t * b) = t * F a b) (hL : 0 < L) (hu : u < 1)
    (hp : 0 < p) :
    K = L * (1 - u) * p * (K / (p * (L * (1 - u)))) ∧
      F K (p * (L * (1 - u))) = L * (1 - u) * p * F (K / (p * (L * (1 - u)))) 1 := by
  have hN : 0 < p * (L * (1 - u)) := mul_pos hp (mul_pos hL (by linarith))
  have h1u : 1 - u ≠ 0 := by linarith
  refine ⟨by field_simp, ?_⟩
  have h := hF (p * (L * (1 - u))) (K / (p * (L * (1 - u)))) 1 hN
  rw [mul_div_cancel₀ K hN.ne', mul_one] at h
  rw [h]; ring

end Pissarides.LaborMarket

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §1.7: out-of-steady-state dynamics

Pissarides, §1.7, pp. 26–33. Out of the steady state the asset values are functions of time and
the arbitrage equations carry capital gains `V̇`, `J̇`, `U̇`, `Ẇ` (1.33)–(1.38). All results are
proved with Mathlib's `HasDerivAt` on `t ≥ 0`.

* `eq_1_35`, `eq_1_36`: free entry at all times (`V = V̇ = 0`) gives `J = pc/q(θ)` (1.35), and
  (1.34) is `J̇ = (r + λ)J − (p − w)` (1.36).
* `eq_1_20_dynamic`: if the sharing rule (1.17) holds at every date (so also "in rates of
  change"), the arbitrage equations (1.34), (1.37), (1.38) give the wage equation (1.20) out of
  the steady state.
* `dynamics_J_unstable`: with a constant wage every solution of (1.36) is
  `J* + (J(0) − J*)e^{(r+λ)t}`: "all differential equations for asset values are unstable".
* `dynamics_thetaDot`, `dynamics_thetaDot_sign`: substituting (1.35) and (1.20) into (1.36)
  gives `θ̇ = θq(θ)[(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]/(pcη(θ))`, an equation in `θ` alone;
  `θ̇ > 0` iff `θ > θ*`: it is unstable.
* `dynamics_instability`: along any path satisfying (1.35), (1.36) and (1.20),
  `|J(t) − J*| ≥ |J(t₀) − J*|e^{(r+λ)(t−t₀)}`; `eq_1_35_36_unique`: hence the only path with
  bounded tightness is `θ(t) = θ*` (and `w(t) = w*`) for all `t ≥ 0`, "`J̇ = θ̇ = 0`": tightness
  and wages jump to the steady state at once (pp. 28–29); `eq_1_35_36_steady` shows that this
  path does solve the equations.
* `eq_1_39`: the linearisation of `(u̇, θ̇)` at the steady state has the sign pattern
  `(−, −; 0, +)` (1.39), computed as derivatives (`dynamics_cd_derivative`: its hypotheses hold
  for Cobb–Douglas matching); `dynamics_saddle_det`: its determinant is negative and its
  eigenvalues are its diagonal entries, one negative and one positive.
* `dynamics_saddle_path`: from any initial unemployment `u(0)` the unique path with bounded
  tightness has `θ ≡ θ*` and `u(t) = u* + (u(0) − u*)e^{−(λ+θ*q(θ*))t}`, converging to `u*`; the
  saddle path is the `θ`-stationary (Figure 1.3), and `dynamics_saddle_path_exists` shows it is a
  solution.
* `dynamics_vacancies`, `dynamics_ratio`: along it vacancies `v = θ*u` move in the same direction
  as unemployment (Figure 1.4), and pairwise matching alone keeps `v/u` constant only if `θ* = 1`
  (p. 31).
* `dynamics_loop`: after a rise in `p` (with `z > 0`) `θ` and `w` jump up, vacancies jump from `A`
  to `B` above the new steady state `C` and then fall with unemployment to `C`; after the fall
  back they jump down to `D` and rise to `A`: the anticlockwise loop of Figure 1.5 (p. 32).

Departure: "the only rational-expectations solution" is formalised as "the only solution with
bounded tightness"; the linearisation (1.39) assumes `q` continuously differentiable at `θ*`.
-/

namespace Pissarides.LaborMarket

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (1.33) and (1.35), p. 28: if `V(t) = 0` for all `t` (free entry out of the steady
state) then `V̇ = 0` and the arbitrage equation `rV = −pc + V̇ + q(θ)(J − V)` gives
`J = pc/q(θ)`. -/
theorem eq_1_35 {V : ℝ → ℝ} {r p c qθ J Vd t : ℝ} (hV : ∀ s, V s = 0) (hVd : HasDerivAt V Vd t)
    (hq : 0 < qθ) (h33 : r * V t = -(p * c) + Vd + qθ * (J - V t)) : J = p * c / qθ := by
  have hV' : V = fun _ => 0 := funext hV
  have h0 : Vd = 0 := by
    rw [hV'] at hVd
    exact hVd.unique (hasDerivAt_const t 0)
  rw [hV t, h0] at h33
  rw [eq_div_iff hq.ne']
  linarith

/-- Pissarides, (1.34) and (1.36), p. 28: `rJ = p − w + J̇ − λJ` iff `J̇ = (r + λ)J − (p − w)`. -/
theorem eq_1_36 {r lam p w J Jd : ℝ} :
    r * J = p - w + Jd - lam * J ↔ Jd = (r + lam) * J - (p - w) := by
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 28: "Because we allow wages to be renegotiated continually, (1.17) holds also
in rates of change. Going through the same substitutions as for the steady-state wage equation,
we derive the same equation as before, (1.20), which now holds both in and out of the steady
state": if `W − U = β(J + W − U)` at every date, `J = pc/q(θ)`, and the arbitrage equations
(1.34), (1.37), (1.38) hold at `t`, then `w(t) = (1 − β)z + βp(1 + cθ(t))`. -/
theorem eq_1_20_dynamic {J W U : ℝ → ℝ} {r lam β p c z θ qθ w Jd Wd Ud t : ℝ}
    (hq : 0 < qθ) (hJ : HasDerivAt J Jd t) (hW : HasDerivAt W Wd t) (hU : HasDerivAt U Ud t)
    (h17 : ∀ s, W s - U s = β * (J s + W s - 0 - U s)) (h35 : J t = p * c / qθ)
    (h34 : r * J t = p - w + Jd - lam * J t) (h37 : r * U t = z + Ud + θ * qθ * (W t - U t))
    (h38 : r * W t = w + Wd + lam * (U t - W t)) :
    w = (1 - β) * z + β * p * (1 + c * θ) := by
  -- (1.17) in rates of change
  have hzero : (fun s => (1 - β) * (W s - U s) - β * J s) = fun _ => 0 := by
    funext s; have := h17 s; linarith
  have hd : HasDerivAt (fun s => (1 - β) * (W s - U s) - β * J s)
      ((1 - β) * (Wd - Ud) - β * Jd) t := ((hW.sub hU).const_mul (1 - β)).sub (hJ.const_mul β)
  rw [hzero] at hd
  have hrate : (1 - β) * (Wd - Ud) - β * Jd = 0 := hd.unique (hasDerivAt_const t 0)
  have hlev : (1 - β) * (W t - U t) = β * J t := by have := h17 t; linarith
  have hθJ : θ * qθ * J t = p * c * θ := by rw [h35]; field_simp
  have key : (1 - β) * (w - z) - β * (p - w) - β * (θ * qθ * J t) = 0 := by
    linear_combination (-(1 - β)) * h38 + (1 - β) * h37 + β * h34 + (r + lam) * hlev -
      hrate + θ * qθ * hlev
  rw [hθJ] at key
  linarith

/-- Pissarides, p. 28: "All differential equations for asset values are unstable": with a
constant wage, every solution of `J̇ = (r + λ)J − (p − w)` (1.36) on `t ≥ 0` is
`J(t) = J* + (J(0) − J*)e^{(r+λ)t}` with `J* = (p − w)/(r + λ)`, which diverges unless
`J(0) = J*`. -/
theorem dynamics_J_unstable {r lam p w : ℝ} {J : ℝ → ℝ} (hrl : r + lam ≠ 0)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt J ((r + lam) * J t - (p - w)) t) {t : ℝ} (ht : 0 ≤ t) :
    J t = (p - w) / (r + lam) + (J 0 - (p - w) / (r + lam)) * Real.exp ((r + lam) * t) := by
  set Js := (p - w) / (r + lam) with hJs
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun x => J x - Js) ((r + lam) * (J s - Js)) s := by
    intro s hs
    convert (hJ s hs).sub_const Js using 1
    rw [hJs]; field_simp
  have h := SargentStachurski.ContinuousTime.eq_exp_of_hasDerivAt rfl hd ht
  linarith

/-- Pissarides, p. 29: "Substitution of wages and job value `J` from (1.17) and (1.35) into
(1.36) gives an unstable equation in `θ`, with no other unknown in it": if `θ` has derivative
`θ̇` at `t`, `q` has derivative `q′ ≠ 0` at `θ(t)`, and `J = pc/q(θ)` satisfies (1.36) with the
wage (1.20), then `θ̇ = −q(θ)²/(pcq′(θ)) · [(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]`, and the
factor is `θq(θ)/(pcη(θ))` with `η = −θq′/q`. -/
theorem dynamics_thetaDot {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c qd θd t : ℝ} (hp : 0 < p)
    (hc : 0 < c) (hθt : 0 < θ t) (hq0 : q (θ t) ≠ 0) (hqd : qd ≠ 0) (hθd : HasDerivAt θ θd t)
    (hqd' : HasDerivAt q qd (θ t))
    (hJ : HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t) :
    θd = -(q (θ t)) ^ 2 / (p * c * qd) *
        ((r + lam) * (p * c) / q (θ t) - (1 - β) * (p - z) + β * p * c * θ t) ∧
      -(q (θ t)) ^ 2 / (p * c * qd) = θ t * q (θ t) / (p * c * (-(θ t) * qd / q (θ t))) := by
  have h1 : HasDerivAt (fun s => p * c * (q (θ s))⁻¹)
      (p * c * (-(qd * θd) / q (θ t) ^ 2)) t := ((hqd'.comp t hθd).inv hq0).const_mul (p * c)
  have h2 : HasDerivAt (fun s => p * c / q (θ s)) (p * c * (-(qd * θd) / q (θ t) ^ 2)) t :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun s => div_eq_mul_inv _ _)
  have hu := hJ.unique h2
  have hpc : p * c ≠ 0 := (mul_pos hp hc).ne'
  constructor
  · field_simp at hu ⊢
    linear_combination hu
  · field_simp

/-- Pissarides, p. 29: the `θ`-equation is unstable: with `q′ < 0`, the right-hand side of
`dynamics_thetaDot` is positive iff `θ > θ*`, where `θ*` solves (1.24) (for `r + λ > 0`,
`β ≥ 0`, `p, c > 0` and `q` positive and strictly decreasing). -/
theorem dynamics_thetaDot_sign {q : ℝ → ℝ} {r lam β p z c qd θ θs : ℝ} (hrl : 0 < r + lam)
    (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ : 0 < θ) (hθs : 0 < θs) (hqd : qd < 0)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) :
    0 < -(q θ) ^ 2 / (p * c * qd) *
        ((r + lam) * (p * c) / q θ - (1 - β) * (p - z) + β * p * c * θ) ↔ θs < θ := by
  have hF := equilibrium_gap_strictAnti (r := r) (lam := lam) (P := p) (z := z) hrl hβ
    (mul_pos hp hc) hq hanti
  have hqθ := hq θ hθ
  have hfac : 0 < -(q θ) ^ 2 / (p * c * qd) :=
    div_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_pos_of_neg (mul_pos hp hc) hqd)
  have hG : (r + lam) * (p * c) / q θ - (1 - β) * (p - z) + β * p * c * θ =
      -equilibrium_gap q r lam β p z (p * c) θ := by
    rw [equilibrium_gap_eq hqθ.ne']; ring
  rw [hG, mul_pos_iff_of_pos_left hfac, neg_pos]
  constructor
  · intro h
    by_contra hc'
    rcases (not_lt.mp hc').lt_or_eq with hlt | heq'
    · have := hF hθ hθs hlt; linarith
    · rw [heq'] at h; linarith
  · intro h
    have := hF hθs hθ h; linarith

/-- Pissarides, pp. 28–29 (the instability of tightness): if `θ(t) > 0` and `J = pc/q(θ)`
satisfies (1.36) with the wage (1.20) on `t ≥ 0`, and `θ*` solves (1.24) with
`J* = pc/q(θ*)`, then for `0 ≤ t₀ ≤ t`,
`(J(t₀) − J*)²e^{2(r+λ)(t−t₀)} ≤ (J(t) − J*)²`: any deviation grows exponentially. -/
theorem dynamics_instability {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c θs : ℝ}
    (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    (p * c / q (θ t₀) - p * c / q θs) ^ 2 * Real.exp (2 * (r + lam) * (t - t₀)) ≤
      (p * c / q (θ t) - p * c / q θs) ^ 2 := by
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = p * c / q θs := ⟨_, rfl⟩
  rw [← hJs]
  have hqs := hq θs hθs
  -- the job creation condition at `θ*`
  have hJC : (r + lam) * Js = (1 - β) * (p - z) - β * (p * c) * θs := by
    rw [equilibrium_gap_eq hqs.ne'] at heq
    rw [hJs]
    have e : (r + lam) * (p * c / q θs) = (r + lam) * (p * c) / q θs := by ring
    rw [e]; linarith
  -- sign: `(J − J*)(θ − θ*) ≥ 0`
  have hsign : ∀ x > 0, 0 ≤ (p * c / q x - Js) * (x - θs) := by
    intro x hx
    have hqx := hq x hx
    have hpc : 0 < p * c := mul_pos hp hc
    rcases le_total x θs with hle | hle
    · have h1 : q θs ≤ q x := hanti.antitoneOn hx hθs hle
      have h2 : p * c / q x ≤ Js := hJs ▸ div_le_div_of_nonneg_left hpc.le hqs h1
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h1 : q x ≤ q θs := hanti.antitoneOn hθs hx hle
      have h2 : Js ≤ p * c / q x := hJs ▸ div_le_div_of_nonneg_left hpc.le hqx h1
      exact mul_nonneg (by linarith) (by linarith)
  have hgd : ∀ s, 0 ≤ s → HasDerivAt (fun x => (p * c / q (θ x) - Js) *
      (p * c / q (θ x) - Js) * Real.exp (-(2 * (r + lam)) * x))
      (2 * β * (p * c) * ((p * c / q (θ s) - Js) * (θ s - θs)) *
        Real.exp (-(2 * (r + lam)) * s)) s := by
    intro s hs
    have h1 := (hJ s hs).sub_const Js
    have h2 : HasDerivAt (fun x => Real.exp (-(2 * (r + lam)) * x))
        (Real.exp (-(2 * (r + lam)) * s) * (-(2 * (r + lam)) * 1)) s :=
      ((hasDerivAt_id' s).const_mul (-(2 * (r + lam)))).exp
    refine ((h1.mul h1).mul h2).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination 2 * (p * c / q (θ s) - Js) * Real.exp (-(2 * (r + lam)) * s) * hJC
  have hmono : MonotoneOn (fun x => (p * c / q (θ x) - Js) * (p * c / q (θ x) - Js) *
      Real.exp (-(2 * (r + lam)) * x)) (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => 2 * β * (p * c) *
      ((p * c / q (θ s) - Js) * (θ s - θs)) * Real.exp (-(2 * (r + lam)) * s)) (convex_Ici t₀)
      (fun s hs => (hgd s (ht₀.trans hs)).continuousAt.continuousWithinAt) ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hgd s (ht₀.trans hs.le)).hasDerivWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs0 : 0 ≤ s := ht₀.trans hs.le
      have := hsign (θ s) (hθ s hs0)
      have : 0 ≤ 2 * β * (p * c) := by positivity
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only at hle
  have he : Real.exp (2 * (r + lam) * (t - t₀)) =
      Real.exp (-(2 * (r + lam)) * t₀) * Real.exp (2 * (r + lam) * t) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (-(2 * (r + lam)) * t) * Real.exp (2 * (r + lam) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (2 * (r + lam) * t)
  calc (p * c / q (θ t₀) - Js) ^ 2 * Real.exp (2 * (r + lam) * (t - t₀))
      = (p * c / q (θ t₀) - Js) * (p * c / q (θ t₀) - Js) *
          Real.exp (-(2 * (r + lam)) * t₀) * Real.exp (2 * (r + lam) * t) := by rw [he]; ring
    _ ≤ (p * c / q (θ t) - Js) * (p * c / q (θ t) - Js) * Real.exp (-(2 * (r + lam)) * t) *
          Real.exp (2 * (r + lam) * t) := mul_le_mul_of_nonneg_right hle hpos.le
    _ = (p * c / q (θ t) - Js) ^ 2 := by
        rw [mul_assoc, he2]; ring

/-- Pissarides, pp. 28–29: "the dynamic system in (1.35) and (1.36) can have only one rational
expectations solution, `J̇ = θ̇ = 0` ... Whatever the initial conditions in this economy, vacancies
and wages instantaneously jump to the intersection of the two curves": every path with `θ(t) > 0`
bounded above on `t ≥ 0` satisfying (1.35), (1.36) and (1.20) has `θ(t) = θ*` and
`w(t) = w*` for all `t ≥ 0`. -/
theorem eq_1_35_36_unique {q : ℝ → ℝ} {θ : ℝ → ℝ} {r lam β p z c θs B : ℝ}
    (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hq : ∀ x > 0, 0 < q x)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hB : ∀ t, 0 ≤ t → θ t ≤ B)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t) :
    ∀ t, 0 ≤ t → θ t = θs ∧
      (1 - β) * z + β * p * (1 + c * θ t) = (1 - β) * z + β * p * (1 + c * θs) := by
  intro t₀ ht₀
  have hpc : 0 < p * c := mul_pos hp hc
  have hB0 : 0 < B := lt_of_lt_of_le (hθ 0 le_rfl) (hB 0 le_rfl)
  set Js := p * c / q θs with hJs
  have hJs0 : 0 < Js := div_pos hpc (hq θs hθs)
  set M := p * c / q B + Js with hM
  have hbound : ∀ t, 0 ≤ t → (p * c / q (θ t) - Js) ^ 2 ≤ M ^ 2 := by
    intro t ht
    have h0 := hθ t ht
    have h1 : q B ≤ q (θ t) := hanti.antitoneOn h0 hB0 (hB t ht)
    have h2 : p * c / q (θ t) ≤ p * c / q B := div_le_div_of_nonneg_left hpc.le (hq _ hB0) h1
    have h3 : 0 < p * c / q (θ t) := div_pos hpc (hq _ h0)
    have h4 : 0 < p * c / q B := div_pos hpc (hq _ hB0)
    apply sq_le_sq' <;> linarith
  have hJeq : p * c / q (θ t₀) = Js := by
    by_contra hne
    set d := (p * c / q (θ t₀) - Js) ^ 2 with hd
    have hd0 : 0 < d := by positivity
    set T := M ^ 2 / (d * (2 * (r + lam))) with hT
    have hT0 : 0 ≤ T := div_nonneg (sq_nonneg _) (mul_pos hd0 (by linarith)).le
    have hgrow := dynamics_instability hβ hp hc hq hanti hθs heq hθ hJ ht₀
      (by linarith : t₀ ≤ t₀ + T)
    have hexp : 2 * (r + lam) * (t₀ + T - t₀) + 1 ≤ Real.exp (2 * (r + lam) * (t₀ + T - t₀)) :=
      Real.add_one_le_exp _
    have hcalc : 2 * (r + lam) * (t₀ + T - t₀) = M ^ 2 / d := by
      rw [hT]; field_simp; ring
    rw [hcalc] at hexp
    have hb := hbound (t₀ + T) (by linarith)
    have : d * (M ^ 2 / d + 1) ≤ d * Real.exp (M ^ 2 / d) := mul_le_mul_of_nonneg_left hexp hd0.le
    have e : d * (M ^ 2 / d + 1) = M ^ 2 + d := by field_simp
    rw [hcalc] at hgrow
    nlinarith
  have hqeq : q (θ t₀) = q θs := by
    have hq1 := hq _ (hθ t₀ ht₀)
    have hq2 := hq θs hθs
    rw [hJs] at hJeq
    field_simp at hJeq
    nlinarith
  have hθeq : θ t₀ = θs := hanti.injOn (hθ t₀ ht₀) hθs hqeq
  exact ⟨hθeq, by rw [hθeq]⟩

/-- Pissarides, p. 29: the steady state is a rational-expectations path: the constant path
`θ(t) = θ*` (with `J = pc/q(θ*)` constant) satisfies (1.36) with the wage (1.20). -/
theorem eq_1_35_36_steady {q : ℝ → ℝ} {r lam β p z c θs : ℝ} (hqs : 0 < q θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (t : ℝ) :
    HasDerivAt (fun _ : ℝ => p * c / q θs)
      ((r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs)))) t := by
  have h : (r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs))) = 0 := by
    rw [equilibrium_gap_eq hqs.ne'] at heq
    have e : (r + lam) * (p * c / q θs) = (r + lam) * (p * c) / q θs := by ring
    rw [e]; linarith
  rw [h]
  exact hasDerivAt_const t _

/-- Pissarides, p. 29: a product with a vanishing factor: if `G(x₀) = 0`, `G` has derivative `G′`
at `x₀` and `a` is continuous at `x₀`, then `x ↦ a(x)G(x)` has derivative `a(x₀)G′` at `x₀`
(used for the linearisation (1.39) of `θ̇ = a(θ)G(θ)` at the steady state). -/
theorem dynamics_hasDerivAt_mul_of_zero {a G : ℝ → ℝ} {x₀ G' : ℝ} (ha : ContinuousAt a x₀)
    (hG : HasDerivAt G G' x₀) (hG0 : G x₀ = 0) :
    HasDerivAt (fun x => a x * G x) (a x₀ * G') x₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hG ⊢
  have h := (ha.tendsto.mono_left nhdsWithin_le_nhds).mul hG
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field, hG0, mul_zero, sub_zero]
  ring

/-- Pissarides, (1.39), p. 29: the sign pattern of the linearisation of
`u̇ = λ(1 − u) − θq(θ)u`, `θ̇ = −q(θ)²/(pcq′(θ))·[(r + λ)pc/q(θ) − (1 − β)(p − z) + βpcθ]`
(`dynamics_thetaDot`) at the steady state `(u*, θ*)`: `∂u̇/∂u = −(λ + θ*q(θ*)) < 0`,
`∂u̇/∂θ = −u*q(θ*)(1 − η(θ*)) < 0`, `∂θ̇/∂u = 0` (`θ̇` does not involve `u`) and
`∂θ̇/∂θ = r + λ − βq(θ*)²/q′(θ*) > 0`. Here `m` is differentiable in `u`, `q′` is the derivative
of `q` on `θ > 0`, continuous at `θ*`. -/
theorem eq_1_39 (MF : DMMatchingFn) {q' : ℝ → ℝ} {r lam β p z c θs d : ℝ} (hlam : 0 < lam)
    (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c) (hθs : 0 < θs)
    (heq : equilibrium_gap (dm_q MF) r lam β p z (p * c) θs = 0)
    (hq' : ∀ x > 0, HasDerivAt (dm_q MF) (q' x) x) (hq'c : ContinuousAt q' θs)
    (hd : HasDerivAt (fun x => MF.M x 1) d θs⁻¹) :
    HasDerivAt (fun u => lam * (1 - u) - θs * dm_q MF θs * u) (-(lam + θs * dm_q MF θs))
        (lam / (lam + θs * dm_q MF θs)) ∧
      HasDerivAt (fun θ => lam * (1 - lam / (lam + θs * dm_q MF θs)) -
          θ * dm_q MF θ * (lam / (lam + θs * dm_q MF θs)))
        (-(dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs)))) θs ∧
      HasDerivAt (fun θ => -(dm_q MF θ) ^ 2 / (p * c * q' θ) *
          ((r + lam) * (p * c) / dm_q MF θ - (1 - β) * (p - z) + β * p * c * θ))
        (r + lam - β * dm_q MF θs ^ 2 / q' θs) θs ∧
      -(lam + θs * dm_q MF θs) < 0 ∧
      -(dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs))) < 0 ∧
      0 < r + lam - β * dm_q MF θs ^ 2 / q' θs := by
  have hq0 := dm_q_pos MF hθs
  have hf : 0 < θs * dm_q MF θs := mul_pos hθs hq0
  have hus : 0 < lam / (lam + θs * dm_q MF θs) := by positivity
  have hqneg : q' θs < 0 := by
    have := (dm_q_elasticity MF hθs hd).1
    rwa [(hq' θs hθs).deriv] at this
  have hxi := (dm_xi_mem MF hθs hd).2
  refine ⟨?_, ?_, ?_, by linarith, ?_, ?_⟩
  · have h := ((hasDerivAt_id (lam / (lam + θs * dm_q MF θs))).const_sub 1).const_mul lam
    have h2 := (hasDerivAt_id (lam / (lam + θs * dm_q MF θs))).const_mul (θs * dm_q MF θs)
    refine (h.sub h2).congr_deriv ?_
    ring
  · have h := (dm_jobFinding_hasDerivAt MF hθs (hq' θs hθs)).mul_const
      (lam / (lam + θs * dm_q MF θs))
    refine (h.const_sub (lam * (1 - lam / (lam + θs * dm_q MF θs)))).congr_deriv ?_
    ring
  · -- `G` vanishes at `θ*` and has a derivative there
    have hG0 : (r + lam) * (p * c) / dm_q MF θs - (1 - β) * (p - z) + β * p * c * θs = 0 := by
      rw [equilibrium_gap_eq hq0.ne'] at heq; linarith
    have hGd : HasDerivAt (fun θ => (r + lam) * (p * c) / dm_q MF θ - (1 - β) * (p - z) +
        β * p * c * θ) ((r + lam) * (p * c) * (-(q' θs) / dm_q MF θs ^ 2) + β * p * c) θs := by
      have h1 : HasDerivAt (fun θ => (r + lam) * (p * c) * (dm_q MF θ)⁻¹ - (1 - β) * (p - z) +
          β * p * c * θ) ((r + lam) * (p * c) * (-(q' θs) / dm_q MF θs ^ 2) + β * p * c * 1) θs :=
        ((((hq' θs hθs).inv hq0.ne').const_mul ((r + lam) * (p * c))).sub_const
          ((1 - β) * (p - z))).add ((hasDerivAt_id' θs).const_mul (β * p * c))
      rw [mul_one] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun θ => by simp only [div_eq_mul_inv])
    have hac : ContinuousAt (fun θ => -(dm_q MF θ) ^ 2 / (p * c * q' θ)) θs :=
      (((hq' θs hθs).continuousAt.pow 2).neg).div (continuousAt_const.mul hq'c)
        (mul_ne_zero (mul_pos hp hc).ne' hqneg.ne)
    have h := dynamics_hasDerivAt_mul_of_zero hac hGd hG0
    refine h.congr_deriv ?_
    have hq'0 : q' θs ≠ 0 := hqneg.ne
    field_simp
    ring
  · have : 0 < dm_q MF θs * (1 - dm_xi MF θs) * (lam / (lam + θs * dm_q MF θs)) :=
      mul_pos (mul_pos hq0 (by linarith)) hus
    linarith
  · have : β * dm_q MF θs ^ 2 / q' θs ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by positivity) hqneg.le
    linarith

/-- Pissarides, (1.39), p. 29: the differentiability hypotheses of `eq_1_39` hold for
Cobb–Douglas matching: `q(θ) = μθ^{−α}` has derivative `q′(θ) = −αμθ^{−α−1}` on `θ > 0`, which is
continuous there, and `x ↦ m(x, 1) = μx^α` is differentiable at `1/θ`. -/
theorem dynamics_cd_derivative {μ α θs : ℝ} (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθs : 0 < θs) :
    (∀ x > 0, HasDerivAt (dm_q (dm_cdMatching μ α hμ hα0 hα1)) (μ * (-α * x ^ (-α - 1))) x) ∧
      ContinuousAt (fun x => μ * (-α * x ^ (-α - 1))) θs ∧
      HasDerivAt (fun x => (dm_cdMatching μ α hμ hα0 hα1).M x 1)
        (μ * (α * θs⁻¹ ^ (α - 1))) θs⁻¹ := by
  refine ⟨fun x hx => ?_, ?_, dm_cd_hasDerivAt hμ hα0 hα1 hθs⟩
  · have h := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx.ne')).const_mul μ
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact dm_cd_q hμ hα0 hα1 hy
  · exact continuousAt_const.mul (continuousAt_const.mul
      (Real.continuousAt_rpow_const θs _ (Or.inl hθs.ne')))

/-- Pissarides, p. 29: "With negative determinant in (1.39), the necessary and sufficient
conditions for a saddle-point equilibrium are satisfied": a matrix with the sign pattern
`(−, ·; 0, +)` has negative determinant, and its characteristic equation has exactly the roots
`a₁₁ < 0 < a₂₂` — one stable root, matching the one predetermined variable `u` (p. 30). -/
theorem dynamics_saddle_det {a₁₁ a₁₂ a₂₂ : ℝ} (h₁₁ : a₁₁ < 0) (h₂₂ : 0 < a₂₂) :
    Matrix.det !![a₁₁, a₁₂; 0, a₂₂] < 0 ∧
      ∀ μ : ℝ, Matrix.det !![a₁₁ - μ, a₁₂; 0, a₂₂ - μ] = 0 ↔ μ = a₁₁ ∨ μ = a₂₂ := by
  refine ⟨?_, fun μ => ?_⟩
  · rw [Matrix.det_fin_two_of]; nlinarith
  · rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor <;> rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Pissarides, p. 30 (Figure 1.3): "the saddle path is the `θ`-stationary ... Adjustment then
takes place along the saddle path, with `θ` constant and unemployment falling until there is
convergence": every solution `(u, θ)` on `t ≥ 0` of (1.3) and of (1.35)–(1.36) with (1.20), with
`θ` bounded, has `θ(t) = θ*` and `u(t) = u* + (u(0) − u*)e^{−(λ+θ*q(θ*))t}`, which converges to
`u* = λ/(λ + θ*q(θ*))`. -/
theorem dynamics_saddle_path {q : ℝ → ℝ} {θ u : ℝ → ℝ} {r lam β p z c θs B : ℝ}
    (hlam : 0 < lam) (hrl : 0 < r + lam) (hβ : 0 ≤ β) (hp : 0 < p) (hc : 0 < c)
    (hq : ∀ x > 0, 0 < q x) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθs : 0 < θs)
    (heq : equilibrium_gap q r lam β p z (p * c) θs = 0) (hθ : ∀ t, 0 ≤ t → 0 < θ t)
    (hB : ∀ t, 0 ≤ t → θ t ≤ B)
    (hJ : ∀ t, 0 ≤ t → HasDerivAt (fun s => p * c / q (θ s))
      ((r + lam) * (p * c / q (θ t)) - (p - ((1 - β) * z + β * p * (1 + c * θ t)))) t)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θ t * q (θ t) * u t) t) :
    (∀ t, 0 ≤ t → θ t = θs ∧ u t = lam / (lam + θs * q θs) +
        (u 0 - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t)) ∧
      Tendsto u atTop (𝓝 (lam / (lam + θs * q θs))) := by
  have hθeq := fun t ht => (eq_1_35_36_unique hrl hβ hp hc hq hanti hθs heq hθ hB hJ t ht).1
  have hf : 0 < θs * q θs := mul_pos hθs (hq θs hθs)
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θs * q θs * u t) t := by
    intro t ht; rw [← hθeq t ht]; exact hu t ht
  exact ⟨fun t ht => ⟨hθeq t ht, eq_1_3_unique (by linarith) hu' ht⟩,
    (eq_1_3_converges hlam hf hu').1⟩

/-- Pissarides, p. 30: the saddle path exists: the constant tightness `θ*` together with
`u(t) = u* + (u₀ − u*)e^{−(λ+θ*q(θ*))t}` solves (1.3) and (1.36) with (1.20), from any initial
unemployment `u₀`. -/
theorem dynamics_saddle_path_exists {q : ℝ → ℝ} {r lam β p z c θs u₀ : ℝ} (hlam : 0 < lam)
    (hqs : 0 < q θs) (hθs : 0 < θs) (heq : equilibrium_gap q r lam β p z (p * c) θs = 0)
    (t : ℝ) :
    HasDerivAt (fun _ : ℝ => p * c / q θs)
        ((r + lam) * (p * c / q θs) - (p - ((1 - β) * z + β * p * (1 + c * θs)))) t ∧
      HasDerivAt (fun s => lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * s))
        (lam * (1 - (lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t))) -
          θs * q θs * (lam / (lam + θs * q θs) +
          (u₀ - lam / (lam + θs * q θs)) * Real.exp (-(lam + θs * q θs) * t))) t :=
  ⟨eq_1_35_36_steady hqs heq t,
    eq_1_3_solution lam (θs * q θs) u₀ t (by have := mul_pos hθs hqs; linarith)⟩

/-- Pissarides, p. 31 (Figure 1.4): "both unemployment and vacancies change in the same direction
during adjustment": along the saddle path `u(t) = u* + (u₀ − u*)e^{−kt}` (`k > 0`), vacancies
`v(t) = θ*u(t)` satisfy `v(t) − θ*u* = θ*(u₀ − u*)e^{−kt}`; if `u₀ > u*` both are strictly
decreasing, and if `u₀ < u*` both are strictly increasing. -/
theorem dynamics_vacancies {θs us u₀ k : ℝ} (hθs : 0 < θs) (hk : 0 < k) :
    (∀ t, θs * (us + (u₀ - us) * Real.exp (-k * t)) - θs * us =
        θs * (u₀ - us) * Real.exp (-k * t)) ∧
      (us < u₀ → StrictAnti (fun t => us + (u₀ - us) * Real.exp (-k * t)) ∧
        StrictAnti (fun t => θs * (us + (u₀ - us) * Real.exp (-k * t)))) ∧
      (u₀ < us → StrictMono (fun t => us + (u₀ - us) * Real.exp (-k * t)) ∧
        StrictMono (fun t => θs * (us + (u₀ - us) * Real.exp (-k * t)))) := by
  have hexp : StrictAnti (fun t : ℝ => Real.exp (-k * t)) := by
    intro x y hxy
    simp only
    exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨fun t => by ring, fun h => ?_, fun h => ?_⟩
  · have hu : StrictAnti (fun t => us + (u₀ - us) * Real.exp (-k * t)) := by
      intro x y hxy
      have := hexp hxy
      simp only at this ⊢
      nlinarith
    exact ⟨hu, fun x y hxy => by have := hu hxy; simp only at this ⊢; nlinarith⟩
  · have hu : StrictMono (fun t => us + (u₀ - us) * Real.exp (-k * t)) := by
      intro x y hxy
      have := hexp hxy
      simp only at this ⊢
      nlinarith
    exact ⟨hu, fun x y hxy => by have := hu hxy; simp only at this ⊢; nlinarith⟩

/-- Pissarides, p. 31: "the ratio of vacancies to unemployment does not stay the same when
vacancies and workers are matched in pairs, unless ... `θ = 1`": along the saddle path
`v̇ = θ*u̇`, and this equals the pairwise change `u̇` iff `θ* = 1` or `u̇ = 0`. -/
theorem dynamics_ratio {θs ud : ℝ} : θs * ud = ud ↔ θs = 1 ∨ ud = 0 := by
  constructor
  · intro h
    have : (θs - 1) * ud = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr h1
  · rintro (h | h) <;> simp [h]

/-- Pissarides, p. 32 (Figure 1.5): "A rise in `p` ... causing an immediate rise in both market
tightness and wages ... equilibrium jumps to `B` ... toward the new steady-state equilibrium point
`C`. In the case of a fall in `p`, the adjustment dynamics move the economy ... from `C` to `D`
and then up to `A`": with `z > 0`, `p₀ < p₁`, equilibria `θ₀ < θ₁` and wages `w₀ < w₁`; at
`A = (u_A, θ₀u_A)`, `B = (u_A, θ₁u_A)`, `C = (u_C, θ₁u_C)`, `D = (u_C, θ₀u_C)` with `u_A`, `u_C`
the steady-state rates: `u_C < u_A`, `v_A < v_C < v_B` (vacancies overshoot) and `v_D < v_A`,
`v_D < v_C`: the loop `A → B → C → D → A` is anticlockwise. -/
theorem dynamics_loop {q : ℝ → ℝ} {r lam β z c p₀ p₁ θ₀ θ₁ : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p₀) (hp01 : p₀ < p₁)
    (hz : 0 < z) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₀ : 0 < θ₀) (hθ₁ : 0 < θ₁)
    (h₀ : equilibrium_gap q r lam β p₀ z (p₀ * c) θ₀ = 0)
    (h₁ : equilibrium_gap q r lam β p₁ z (p₁ * c) θ₁ = 0) :
    θ₀ < θ₁ ∧ (1 - β) * z + β * p₀ * (1 + c * θ₀) < (1 - β) * z + β * p₁ * (1 + c * θ₁) ∧
      matching_ssUnemp q lam θ₁ < matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₀ < θ₁ * matching_ssUnemp q lam θ₁ ∧
      θ₁ * matching_ssUnemp q lam θ₁ < θ₁ * matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₁ < θ₀ * matching_ssUnemp q lam θ₀ ∧
      θ₀ * matching_ssUnemp q lam θ₁ < θ₁ * matching_ssUnemp q lam θ₁ := by
  obtain ⟨hlt, hw, hu, hv⟩ := statics_p hrl hlam hβ0 hβ1 hc hp hp01 hz hq hanti hmono hθ₀ hθ₁
    h₀ h₁
  have hus : 0 < matching_ssUnemp q lam θ₁ := by
    have := mul_pos hθ₁ (hq θ₁ hθ₁)
    exact div_pos hlam (by linarith)
  exact ⟨hlt, hw, hu, hv, mul_lt_mul_of_pos_left hu hθ₁, mul_lt_mul_of_pos_left hu hθ₀,
    mul_lt_mul_of_pos_right hlt hus⟩

end Pissarides.LaborMarket

set_option linter.style.longLine false
#print axioms Pissarides.LaborMarket.matching_ssUnemp
#print axioms Pissarides.LaborMarket.eq_1_2
#print axioms Pissarides.LaborMarket.matching_rates_monotone
#print axioms Pissarides.LaborMarket.matching_elasticity
#print axioms Pissarides.LaborMarket.matching_durations
#print axioms Pissarides.LaborMarket.eq_1_3_solution
#print axioms Pissarides.LaborMarket.eq_1_3_unique
#print axioms Pissarides.LaborMarket.eq_1_3_converges
#print axioms Pissarides.LaborMarket.eq_1_5
#print axioms Pissarides.LaborMarket.matching_beveridge_theta
#print axioms Pissarides.LaborMarket.matching_flow_eq_m
#print axioms Pissarides.LaborMarket.matching_beveridge_vu
#print axioms Pissarides.LaborMarket.matching_jobFlows
#print axioms Pissarides.LaborMarket.matching_cd
#print axioms Pissarides.LaborMarket.eq_1_6
#print axioms Pissarides.LaborMarket.eq_1_7
#print axioms Pissarides.LaborMarket.eq_1_8
#print axioms Pissarides.LaborMarket.values_J_presentValue
#print axioms Pissarides.LaborMarket.eq_1_9
#print axioms Pissarides.LaborMarket.values_jobCreation_anti
#print axioms Pissarides.LaborMarket.eq_1_12_13
#print axioms Pissarides.LaborMarket.values_W_ge_U_iff
#print axioms Pissarides.LaborMarket.values_rW_gt_rU
#print axioms Pissarides.LaborMarket.values_no_discounting
#print axioms Pissarides.LaborMarket.eq_1_14_15
#print axioms Pissarides.LaborMarket.eq_1_16_17
#print axioms Pissarides.LaborMarket.eq_1_18
#print axioms Pissarides.LaborMarket.eq_1_19
#print axioms Pissarides.LaborMarket.eq_1_20
#print axioms Pissarides.LaborMarket.wages_steadyState_system
#print axioms Pissarides.LaborMarket.wages_wageCurve_mono
#print axioms Pissarides.LaborMarket.wages_wageCurve_u
#print axioms Pissarides.LaborMarket.wages_w_ge_z
#print axioms Pissarides.LaborMarket.wages_surplus_requires
#print axioms Pissarides.LaborMarket.wages_worker_surplus
#print axioms Pissarides.LaborMarket.equilibrium_gap
#print axioms Pissarides.LaborMarket.equilibrium_gap_eq
#print axioms Pissarides.LaborMarket.eq_1_24
#print axioms Pissarides.LaborMarket.equilibrium_gap_strictAnti
#print axioms Pissarides.LaborMarket.equilibrium_theta_unique
#print axioms Pissarides.LaborMarket.equilibrium_theta_exists
#print axioms Pissarides.LaborMarket.eq_1_21_23
#print axioms Pissarides.LaborMarket.equilibrium_fig_1_2
#print axioms Pissarides.LaborMarket.equilibrium_cd
#print axioms Pissarides.LaborMarket.statics_lt_of_neg
#print axioms Pissarides.LaborMarket.statics_lt_of_pos
#print axioms Pissarides.LaborMarket.statics_v_mono
#print axioms Pissarides.LaborMarket.statics_u_anti
#print axioms Pissarides.LaborMarket.statics_p
#print axioms Pissarides.LaborMarket.statics_p_z0
#print axioms Pissarides.LaborMarket.statics_z
#print axioms Pissarides.LaborMarket.statics_beta
#print axioms Pissarides.LaborMarket.statics_r
#print axioms Pissarides.LaborMarket.statics_lam
#print axioms Pissarides.LaborMarket.statics_cd_half
#print axioms Pissarides.LaborMarket.statics_lam_v_up
#print axioms Pissarides.LaborMarket.statics_lam_v_down
#print axioms Pissarides.LaborMarket.statics_mismatch
#print axioms Pissarides.LaborMarket.statics_mismatch_v_up
#print axioms Pissarides.LaborMarket.statics_mismatch_v_down
#print axioms Pissarides.LaborMarket.eq_1_25
#print axioms Pissarides.LaborMarket.eq_1_26
#print axioms Pissarides.LaborMarket.statics_rho_neutral
#print axioms Pissarides.LaborMarket.statics_rho
#print axioms Pissarides.LaborMarket.eq_1_27
#print axioms Pissarides.LaborMarket.eq_1_28
#print axioms Pissarides.LaborMarket.capital_mpl
#print axioms Pissarides.LaborMarket.eq_1_29
#print axioms Pissarides.LaborMarket.eq_1_31
#print axioms Pissarides.LaborMarket.eq_1_29_32
#print axioms Pissarides.LaborMarket.capital_statics_p
#print axioms Pissarides.LaborMarket.capital_aggregates
#print axioms Pissarides.LaborMarket.eq_1_35
#print axioms Pissarides.LaborMarket.eq_1_36
#print axioms Pissarides.LaborMarket.eq_1_20_dynamic
#print axioms Pissarides.LaborMarket.dynamics_J_unstable
#print axioms Pissarides.LaborMarket.dynamics_thetaDot
#print axioms Pissarides.LaborMarket.dynamics_thetaDot_sign
#print axioms Pissarides.LaborMarket.dynamics_instability
#print axioms Pissarides.LaborMarket.eq_1_35_36_unique
#print axioms Pissarides.LaborMarket.eq_1_35_36_steady
#print axioms Pissarides.LaborMarket.dynamics_hasDerivAt_mul_of_zero
#print axioms Pissarides.LaborMarket.eq_1_39
#print axioms Pissarides.LaborMarket.dynamics_cd_derivative
#print axioms Pissarides.LaborMarket.dynamics_saddle_det
#print axioms Pissarides.LaborMarket.dynamics_saddle_path
#print axioms Pissarides.LaborMarket.dynamics_saddle_path_exists
#print axioms Pissarides.LaborMarket.dynamics_vacancies
#print axioms Pissarides.LaborMarket.dynamics_ratio
#print axioms Pissarides.LaborMarket.dynamics_loop
