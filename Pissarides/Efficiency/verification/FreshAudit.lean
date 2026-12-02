import PISLaborMarket.Statics
import LSSearchMatchingLotteries.Matching
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import AKMMContinuousTime.Mangasarian
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PISSearchIntensity.Choice
import PISParticipationHours.Participation
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PISJobDestruction.Equilibrium
import SearchAndMatching.JDSteadyState
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PISSearchIntensity.Equilibrium
import PISStochasticMatchings.Equilibrium
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.1: the planner's job creation problem and the Hosios condition

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.1, pp. 183–188.

The planner maximises `Ω = ∫e^{−rt}[p(1 − u) + zu − pcθu]dt` (8.1) subject to
`u̇ = λ(1 − u) − θq(θ)u` (8.2). The book's costate `μ` is the shadow value of a job, i.e. minus
the usual costate on `u`, and its Hamiltonian is
`H = e^{−rt}[p(1 − u) + zu − pcθu] − μ[λ(1 − u) − θq(θ)u]` (`planner_hamiltonian`).

* `eq_8_3_8_4`: the left-hand sides of the Euler conditions (8.3) and (8.4) are `∂H/∂u − μ̇` and
  `∂H/∂θ` (with `η(θ) = −θq′(θ)/q(θ)`).
* `eq_8_5`: in the steady state (`μ̇ = −rμ`, a constant current-value costate), (8.3)–(8.4)
  give (8.5), stated with Chapter 1's `equilibrium_gap` at the share `η`;
  `planner_costate`: conversely, at a solution of (8.5) the costate `e^{−rt}pc/((1 − η)q)`
  satisfies (8.3) and (8.4) at every date.
* `eq_8_7`: at a solution of (8.5) the private condition (8.6) holds iff `β = η(θ)` (via
  Ljungqvist–Sargent's `mp_hosios`).
* `eq_8_8`: Cobb–Douglas matching has a constant elasticity `η`;
  `planner_eta_elasticity`: `η(θ)` is the elasticity of `m(u, v)` with respect to `u` (p. 185).
* `planner_unemployment`: unemployment is above the efficient rate if `β > η`, below it if
  `β < η` (p. 186; via Chapter 1's `statics_beta`).
* `planner_duration_elasticities`: the four duration elasticities of p. 186.
* `eq_8_9_8_10`, `planner_firm_integrand`: the large firm (8.9)–(8.10): its Hamiltonian
  conditions give the job creation condition `F_N − w = (r + λ)pc/q(θ)`, and the planner's
  integrand is (8.9) with `w` replaced by `z` (p. 187).

Departure: the Euler conditions are not derived as necessary conditions (Mathlib has no
Pontryagin principle); they are identified as the Hamiltonian derivatives, and optimality of
the steady state is proved by Mangasarian sufficiency in `PISEfficiency.Optimality`.
-/

namespace Pissarides.Efficiency

open Miao.SearchAndMatching

/-- Pissarides, (8.1)–(8.2), p. 184: the planner's present-value Hamiltonian in the book's sign
convention, `H = e^{−rt}[p(1 − u) + zu − pcθu] − μ[λ(1 − u) − θq(θ)u]`. -/
noncomputable def planner_hamiltonian (q : ℝ → ℝ) (r p z c lam t u θ μ : ℝ) : ℝ :=
  Real.exp (-r * t) * (p * (1 - u) + z * u - p * c * θ * u) - μ * (lam * (1 - u) - θ * q θ * u)

/-- Pissarides, (8.3)–(8.4), p. 184: the Euler conditions are the Hamiltonian conditions.
`∂H/∂u = −e^{−rt}(p − z + pcθ) + [λ + θq(θ)]μ`, so (8.3) reads `∂H/∂u − μ̇ = 0`; and, with
`η(θ) = −θq′(θ)/q(θ)`, `∂H/∂θ = −e^{−rt}pcu + μuq(θ)[1 − η(θ)]`, the left-hand side of (8.4). -/
theorem eq_8_3_8_4 {q : ℝ → ℝ} {r p z c lam t u θ μ q' η : ℝ} (hq : HasDerivAt q q' θ)
    (hq0 : q θ ≠ 0) (hη : η = -θ * q' / q θ) :
    HasDerivAt (fun x ↦ planner_hamiltonian q r p z c lam t x θ μ)
        (-(Real.exp (-r * t) * (p - z + p * c * θ)) + (lam + θ * q θ) * μ) u ∧
      HasDerivAt (fun x ↦ planner_hamiltonian q r p z c lam t u x μ)
        (-(Real.exp (-r * t) * p * c * u) + μ * u * q θ * (1 - η)) θ := by
  set E := Real.exp (-r * t)
  constructor
  · have h1 : HasDerivAt (fun x : ℝ ↦ p * (1 - x) + z * x - p * c * θ * x)
        (p * -1 + z * 1 - p * c * θ * 1) u :=
      ((((hasDerivAt_id' u).const_sub 1).const_mul p).add ((hasDerivAt_id' u).const_mul z)).sub
        ((hasDerivAt_id' u).const_mul (p * c * θ))
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * (1 - x) - θ * q θ * x)
        (lam * -1 - θ * q θ * 1) u :=
      (((hasDerivAt_id' u).const_sub 1).const_mul lam).sub ((hasDerivAt_id' u).const_mul _)
    have e : -(E * (p - z + p * c * θ)) + (lam + θ * q θ) * μ =
        E * (p * -1 + z * 1 - p * c * θ * 1) - μ * (lam * -1 - θ * q θ * 1) := by ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)
  · have hθq : HasDerivAt (fun x ↦ x * q x) (1 * q θ + θ * q') θ := (hasDerivAt_id' θ).mul hq
    have h1 : HasDerivAt (fun x : ℝ ↦ p * (1 - u) + z * u - p * c * x * u)
        (-(p * c * 1 * u)) θ :=
      (((hasDerivAt_id' θ).const_mul (p * c)).mul_const u).const_sub (p * (1 - u) + z * u)
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * (1 - u) - x * q x * u)
        (-((1 * q θ + θ * q') * u)) θ :=
      (hθq.mul_const u).const_sub (lam * (1 - u))
    have e : -(E * p * c * u) + μ * u * q θ * (1 - η) =
        E * -(p * c * 1 * u) - μ * -((1 * q θ + θ * q') * u) := by
      rw [hη]
      field_simp
      ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)

/-- Pissarides, (8.5), p. 184: "we substitute `μ` from (8.4) into (8.3) and evaluate the outcome
in the steady state": if (8.3) and (8.4) hold at a date with `μ̇ = −rμ` (a constant
current-value costate), `u > 0`, `q(θ) > 0` and `η < 1`, then
`[1 − η](p − z) − (λ + r + ηθq(θ))pc/q(θ) = 0` (Chapter 1's `equilibrium_gap` at share `η`),
and `μ = e^{−rt}pc/((1 − η)q(θ))`. -/
theorem eq_8_5 {q : ℝ → ℝ} {r p z c lam t u θ μ μ' η : ℝ} (hu : 0 < u) (hq : 0 < q θ)
    (hη : η < 1)
    (h83 : -(Real.exp (-r * t) * (p - z + p * c * θ)) + (lam + θ * q θ) * μ - μ' = 0)
    (h84 : -(Real.exp (-r * t) * p * c * u) + μ * u * q θ * (1 - η) = 0)
    (hss : μ' = -r * μ) :
    LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0 ∧
      μ = Real.exp (-r * t) * (p * c) / ((1 - η) * q θ) := by
  have h1η : 0 < 1 - η := by linarith
  have hE := Real.exp_pos (-r * t)
  generalize Real.exp (-r * t) = E at *
  have hμ : μ = E * (p * c) / ((1 - η) * q θ) := by
    have h0 : u * (μ * ((1 - η) * q θ) - E * (p * c)) = 0 := by
      linear_combination h84
    have h1 := (mul_eq_zero.mp h0).resolve_left hu.ne'
    rw [eq_div_iff (by positivity)]
    linarith
  refine ⟨?_, hμ⟩
  rw [hss, hμ] at h83
  unfold LaborMarket.equilibrium_gap
  field_simp at h83 ⊢
  have : E * ((1 - η) * (p - z) * q θ - (r + lam + η * θ * q θ) * (p * c)) = 0 := by
    linear_combination -h83
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hE.ne'
  · linarith

/-- Pissarides, (8.3)–(8.5), p. 184 (the converse): if `θ` solves (8.5), `q(θ) > 0` and
`η < 1`, the costate `μ(t) = e^{−rt}pc/((1 − η)q(θ))` has `μ̇ = −rμ` and satisfies (8.3) and
(8.4) at every date, for every `u`. -/
theorem planner_costate {q : ℝ → ℝ} {r p z c lam θ η : ℝ} (hq : 0 < q θ) (hη : η < 1)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0) (t u : ℝ) :
    let μ : ℝ → ℝ := fun s ↦ Real.exp (-r * s) * (p * c) / ((1 - η) * q θ)
    HasDerivAt μ (-r * μ t) t ∧
      -(Real.exp (-r * t) * (p - z + p * c * θ)) + (lam + θ * q θ) * μ t - (-r * μ t) = 0 ∧
      -(Real.exp (-r * t) * p * c * u) + μ t * u * q θ * (1 - η) = 0 := by
  intro μ
  have h1η : (1 - η) ≠ 0 := by linarith
  have hq0 := hq.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' t).const_mul (-r)).exp.mul_const (p * c)).div_const
      ((1 - η) * q θ)
    convert h using 1
    simp only [μ]
    ring
  · simp only [μ]
    unfold LaborMarket.equilibrium_gap at h85
    generalize Real.exp (-r * t) = E
    field_simp at h85 ⊢
    linear_combination (-E) * h85
  · simp only [μ]
    generalize Real.exp (-r * t) = E
    field_simp
    ring

/-- Pissarides, (8.6)–(8.7), p. 185: comparing the social condition (8.5) with the private
condition (8.6) (Chapter 1's (1.24)), "the two are identical if, and only if, `β = η(θ)`": at a
solution `θ > 0` of (8.5), (8.6) holds iff `β = η` (for `β, η < 1`, `p, c, q(θ) > 0`,
`r + λ > 0`). -/
theorem eq_8_7 {q : ℝ → ℝ} {r p z c lam θ η β : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hq : 0 < q θ) (hβ1 : β < 1) (hη1 : η < 1)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0) :
    LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0 ↔ β = η := by
  have key : ∀ b : ℝ, b < 1 → (LaborMarket.equilibrium_gap q r lam b p z (p * c) θ = 0 ↔
      p - z = (r + lam + b * θ * q θ) * (p * c) / ((1 - b) * q θ)) := by
    intro b hb
    have h1 : 0 < 1 - b := by linarith
    unfold LaborMarket.equilibrium_gap
    rw [eq_div_iff (by positivity)]
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      field_simp
      linarith
  constructor
  · intro h86
    exact LS.SearchMatchingLotteries.mp_hosios hrl (mul_pos hp hc) hθ hq hβ1 hη1
      ((key β hβ1).mp h86) ((key η hη1).mp h85)
  · rintro rfl
    exact h85

/-- Pissarides, (8.8), p. 185: with Cobb–Douglas matching `m = m₀u^ηv^{1−η}` the elasticity
`η(θ)` is constant, and equal to the elasticity of `m` with respect to `u`, at every `θ > 0`. -/
theorem eq_8_8 {m₀ η θ : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1) (hθ : 0 < θ) :
    dm_xi (dm_cdMatching m₀ η hm hη0 hη1) θ = η ∧
      θ⁻¹ * (m₀ * (η * θ⁻¹ ^ (η - 1))) / (dm_cdMatching m₀ η hm hη0 hη1).M θ⁻¹ 1 = η := by
  refine ⟨dm_cd_xi hm hη0 hη1 hθ, ?_⟩
  have hx : 0 < θ⁻¹ := inv_pos.mpr hθ
  simp only [dm_cdMatching, Real.one_rpow, mul_one]
  rw [Real.rpow_sub_one hx.ne']
  have : 0 < θ⁻¹ ^ η := Real.rpow_pos_of_pos hx η
  field_simp

/-- Pissarides, p. 185: "Because of the assumption of constant returns in the job-matching
technology, `η(θ)` is also the elasticity of job matchings, `m(u, v)`, with respect to
unemployment": if `x ↦ m(x, 1)` has derivative `d` at `1/θ`, then
`η(θ) = (1/θ)d/m(1/θ, 1)` (the elasticity at `(u, v) = (1/θ, 1)`, hence along the ray
`v/u = θ`). -/
theorem planner_eta_elasticity (MF : DMMatchingFn) {θ d : ℝ} (hθ : 0 < θ)
    (hd : HasDerivAt (fun x ↦ MF.M x 1) d θ⁻¹) :
    dm_xi MF θ = θ⁻¹ * d / MF.M θ⁻¹ 1 := by
  rw [dm_xi, (dm_q_hasDerivAt MF hθ.ne' hd).deriv]
  have hM : 0 < MF.M θ⁻¹ 1 := MF.pos _ _ (inv_pos.mpr hθ) one_pos
  have hq : dm_q MF θ = MF.M θ⁻¹ 1 := rfl
  rw [hq]
  field_simp

/-- Pissarides, p. 186: "It follows easily from (1.24) and (8.2) that unemployment is higher when
the share of labor in the wage bargain is higher. Hence equilibrium unemployment is above the
socially efficient rate if `β > η(θ)`, and it is below it if `β < η(θ)`." Let `θ* > 0` solve the
planner's (8.5) at `η* = η(θ*)` and `θ > 0` solve (8.6) at `β`. If `η* < β` then `θ < θ*` and
`u* < u`; if `β < η*` then `θ* < θ` and `u < u*` (steady-state unemployment
`u = λ/(λ + θq(θ))`). -/
theorem planner_unemployment {q : ℝ → ℝ} {r p z c lam β η θ θs : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 < lam) (hp : 0 < p) (hc : 0 < c) (hpz : z < p) (hβ0 : 0 ≤ β)
    (hη0 : 0 ≤ η) (hq : ∀ x > 0, 0 < q x) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun x ↦ x * q x) (Set.Ioi 0)) (hθ : 0 < θ) (hθs : 0 < θs)
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θs = 0) :
    (η < β → θ < θs ∧ LaborMarket.matching_ssUnemp q lam θs <
        LaborMarket.matching_ssUnemp q lam θ) ∧
      (β < η → θs < θ ∧ LaborMarket.matching_ssUnemp q lam θ <
        LaborMarket.matching_ssUnemp q lam θs) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := LaborMarket.statics_beta hrl hlam hη0 h hp hc hpz hq hanti hmono
      hθs hθ h85 h86
    exact ⟨h1, h3⟩
  · obtain ⟨h1, -, h3, -⟩ := LaborMarket.statics_beta hrl hlam hβ0 h hp hc hpz hq hanti hmono
      hθ hθs h86 h85
    exact ⟨h1, h3⟩

/-- Pissarides, p. 186: the duration elasticities behind the efficiency rule. With `θ = v/u`,
`q` differentiable at `θ` and `η = −θq′(θ)/q(θ)`: the expected duration of unemployment
`1/(θq(θ))` has elasticity `1 − η` with respect to `u` and `−1 + η` with respect to `v`; the
expected duration of a vacancy `1/q(θ)` has elasticity `η` with respect to `v` and `−η` with
respect to `u`. -/
theorem planner_duration_elasticities {q : ℝ → ℝ} {u v q' η : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hq : HasDerivAt q q' (v / u)) (hq0 : 0 < q (v / u)) (hη : η = -(v / u) * q' / q (v / u)) :
    let Du : ℝ → ℝ := fun x ↦ 1 / ((v / x) * q (v / x))
    let Dv : ℝ → ℝ := fun y ↦ 1 / ((y / u) * q (y / u))
    let Vv : ℝ → ℝ := fun y ↦ 1 / q (y / u)
    let Vu : ℝ → ℝ := fun x ↦ 1 / q (v / x)
    (∃ d, HasDerivAt Du d u ∧ u * d / Du u = 1 - η) ∧
      (∃ d, HasDerivAt Dv d v ∧ v * d / Dv v = -1 + η) ∧
      (∃ d, HasDerivAt Vv d v ∧ v * d / Vv v = η) ∧
      (∃ d, HasDerivAt Vu d u ∧ u * d / Vu u = -η) := by
  intro Du Dv Vv Vu
  set θ := v / u with hθdef
  have hθ : 0 < θ := div_pos hv hu
  have hg : HasDerivAt (fun x ↦ x * q x) (1 * q θ + θ * q') θ := (hasDerivAt_id θ).mul hq
  have hg0 : θ * q θ ≠ 0 := (mul_pos hθ hq0).ne'
  -- θ as a function of `u` (given `v`) and of `v` (given `u`)
  have hθu : HasDerivAt (fun x : ℝ ↦ v / x) (-(v / u ^ 2)) u := by
    have := (hasDerivAt_inv hu.ne').const_mul v
    simpa [div_eq_mul_inv, mul_comm] using this
  have hθv : HasDerivAt (fun y : ℝ ↦ y / u) (1 / u) v := by
    simpa using (hasDerivAt_id v).div_const u
  have hqθ : q θ ≠ 0 := hq0.ne'
  have hDu : HasDerivAt Du (-((1 * q θ + θ * q') * -(v / u ^ 2)) / (θ * q θ) ^ 2) u := by
    have h := (hg.comp u hθu).inv (by exact hg0)
    simpa only [Du, one_div, Function.comp_def, Pi.inv_def] using h
  have hDv : HasDerivAt Dv (-((1 * q θ + θ * q') * (1 / u)) / (θ * q θ) ^ 2) v := by
    have h := (hg.comp v hθv).inv (by exact hg0)
    simpa only [Dv, one_div, Function.comp_def, Pi.inv_def] using h
  have hVv : HasDerivAt Vv (-(q' * (1 / u)) / q θ ^ 2) v := by
    have h := (hq.comp v hθv).inv (by exact hqθ)
    simpa only [Vv, one_div, Function.comp_def, Pi.inv_def] using h
  have hVu : HasDerivAt Vu (-(q' * -(v / u ^ 2)) / q θ ^ 2) u := by
    have h := (hq.comp u hθu).inv (by exact hqθ)
    simpa only [Vu, one_div, Function.comp_def, Pi.inv_def] using h
  have hvθ : v = θ * u := by rw [hθdef]; field_simp
  refine ⟨⟨_, hDu, ?_⟩, ⟨_, hDv, ?_⟩, ⟨_, hVv, ?_⟩, ⟨_, hVu, ?_⟩⟩
  · simp only [Du, ← hθdef]
    rw [hη, hvθ]
    field_simp
    ring
  · simp only [Dv, ← hθdef]
    rw [hη, hvθ]
    field_simp
    ring
  · simp only [Vv, ← hθdef]
    rw [hη, hvθ]
    field_simp
  · simp only [Vu, ← hθdef]
    rw [hη, hvθ]
    field_simp

/-- Pissarides, (8.9)–(8.10), pp. 186–187: the large firm maximises
`∫e^{−rt}[F(K, N) − wN − pcV − K̇ − δK]dt` subject to `Ṅ = q(θ)V − λN`, taking `w` and `θ` as
given. With the Hamiltonian `e^{−rt}[F(K, N) − wN − pcV − I − δK] + ν[q(θ)V − λN]` and
`F(K, ·)` differentiable at `N` with derivative `F_N`, the conditions `∂/∂V = 0` and
`∂/∂N = −ν̇` with a constant current-value costate (`ν̇ = −rν`) give the job creation
condition `F_N − w − (r + λ)pc/q(θ) = 0` (Chapter 1's (1.9) when `F_N = p`). -/
theorem eq_8_9_8_10 {F : ℝ → ℝ → ℝ} {r p c lam w δ K N V I t qθ ν FN : ℝ} (hq : 0 < qθ)
    (hF : HasDerivAt (fun n ↦ F K n) FN N) :
    let Hf : ℝ → ℝ → ℝ := fun n x ↦ Real.exp (-r * t) * (F K n - w * n - p * c * x - I - δ * K) +
      ν * (qθ * x - lam * n)
    HasDerivAt (fun n ↦ Hf n V) (Real.exp (-r * t) * (FN - w) - ν * lam) N ∧
      HasDerivAt (fun x ↦ Hf N x) (-(Real.exp (-r * t) * (p * c)) + ν * qθ) V ∧
      (-(Real.exp (-r * t) * (p * c)) + ν * qθ = 0 →
        Real.exp (-r * t) * (FN - w) - ν * lam = -(-r * ν) →
        FN - w - (r + lam) * (p * c) / qθ = 0) := by
  intro Hf
  refine ⟨?_, ?_, fun hV hN ↦ ?_⟩
  · have h1 : HasDerivAt (fun n ↦ F K n - w * n - p * c * V - I - δ * K) (FN - w * 1) N :=
      ((((hF.sub ((hasDerivAt_id' N).const_mul w)).sub_const _).sub_const _).sub_const _)
    have h2 : HasDerivAt (fun n : ℝ ↦ qθ * V - lam * n) (-(lam * 1)) N :=
      ((hasDerivAt_id' N).const_mul lam).const_sub _
    convert (h1.const_mul (Real.exp (-r * t))).add (h2.const_mul ν) using 1
    ring
  · have h1 : HasDerivAt (fun x ↦ F K N - w * N - p * c * x - I - δ * K) (-(p * c * 1)) V := by
      have := ((((hasDerivAt_id' V).const_mul (p * c)).const_sub (F K N - w * N)).sub_const
        I).sub_const (δ * K)
      simpa using this
    have h2 : HasDerivAt (fun x : ℝ ↦ qθ * x - lam * N) (qθ * 1) V :=
      ((hasDerivAt_id' V).const_mul qθ).sub_const _
    convert (h1.const_mul (Real.exp (-r * t))).add (h2.const_mul ν) using 1
    ring
  · have hE := Real.exp_pos (-r * t)
    generalize Real.exp (-r * t) = E at *
    have hν : ν = E * (p * c) / qθ := by
      rw [eq_div_iff hq.ne']; linarith
    rw [hν] at hN
    field_simp at hN
    rw [sub_eq_zero, eq_div_iff hq.ne']
    linear_combination hN

/-- Pissarides, p. 187: "Comparison of (8.9) with the social welfare function (8.1) when `K` is
ignored makes this obvious": with `N = 1 − u` jobs and `V = θu` vacancies, the planner's
integrand `p(1 − u) + zu − pcθu` is the firm's `pN − wN − pcV` with the wage `w` replaced by the
social cost of employment `z`, plus the constant `z`. -/
theorem planner_firm_integrand (p z c u θ : ℝ) :
    p * (1 - u) + z * u - p * c * θ * u =
      (p * (1 - u) - z * (1 - u) - p * c * (θ * u)) + z := by
  ring

end Pissarides.Efficiency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.1: optimality of the planner's steady state (Mangasarian sufficiency)

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.1, pp. 184–185. The book states
that "the optimal path of unemployment and market tightness satisfies (8.2) and the Euler
conditions" (8.3)–(8.4). Mathlib has no Pontryagin principle, so necessity is not formalised;
instead the sufficiency of the Euler conditions is proved (decision 6 of the proposal).

After the change of control `v = θu` and state `n = 1 − u` (employment), the planner's problem
is `max ∫e^{−rt}[pn + z(1 − n) − pcv]dt` subject to `ṅ = m(1 − n, v) − λn`: the objective is
linear and the dynamics are jointly concave (the matching function is concave), so
Mangasarian's argument applies. AKMM's `mangasarian` covers `ẋ = G(t, x) − c` with a concave
utility of the control; it is generalised here to an objective `f(x, v)` and dynamics
`g(x, v)` with supporting-hyperplane (concavity) inequalities.

* `optimality_support`: a concave function on a convex subset of `ℝ²` with a Fréchet derivative
  `D` at `a` lies below its tangent plane: `f(b) ≤ f(a) + D(b − a)`.
* `optimality_euler`, `optimality_partials_pos`: Euler's theorem `D(x, y) = m(x, y)` for the
  constant-returns matching function, and `m_u, m_v > 0`.
* `optimality_cd_hasFDerivAt`: Cobb–Douglas matching is Fréchet differentiable on the orthant
  (so the differentiability hypotheses below are met).
* `optimality_mangasarian`: Mangasarian sufficiency for one state and one control.
* `optimality_book_coordinates`: in the variables `(u, v)`, with `θ = v/u`, `q = m(u, v)/v`
  and `η = u m_u/m`, `m_v = (1 − η)q`, `m_u = ηθq`, and (8.5) is the stationary costate equation
  `(r + λ + m_u)pc = (p − z)m_v`.
* `optimality_steady_state`: the steady state `(u, θ)` solving (8.2) and (8.5) is
  catching-up optimal against every feasible path from the same initial unemployment.
-/

namespace Pissarides.Efficiency

open Filter Topology Miao.SearchAndMatching MeasureTheory

/-- Pissarides, §8.1, p. 184 (concavity of the planner's problem): a concave function on a
convex set `S ⊆ ℝ²` with Fréchet derivative `D` at `a ∈ S` lies below its tangent plane at every
`b ∈ S`, `f(b) ≤ f(a) + D(b − a)`. -/
theorem optimality_support {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (hf : ConcaveOn ℝ S f) {a b : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hD : HasFDerivAt f D a) :
    f b ≤ f a + D (b - a) := by
  set φ : ℝ → ℝ := fun t ↦ f (a + t • (b - a)) with hφdef
  have hpath : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (b - a)).const_add a
  have hD' : HasFDerivAt f D (a + (0 : ℝ) • (b - a)) := by simpa using hD
  have hφ : HasDerivAt φ (D (b - a)) 0 := hD'.comp_hasDerivAt (0 : ℝ) hpath
  have hlim := hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f b - f a ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hc := hf.2 ha hb (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    have e : (1 - t) • a + t • b = a + t • (b - a) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [e] at hc
    simp only [φ, zero_add, zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [le_inv_mul_iff₀ ht0]
    linarith
  have := ge_of_tendsto hlim hev
  linarith

/-- A continuous linear functional on `ℝ²` is `D(a, b) = aD(1, 0) + bD(0, 1)`. -/
theorem optimality_clm_apply (D : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    D (a, b) = a * D (1, 0) + b * D (0, 1) := by
  have e : ((a, b) : ℝ × ℝ) = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Pissarides, p. 185 ("Because of the assumption of constant returns in the job-matching
technology"): Euler's theorem. If the matching function `m` has Fréchet derivative `D` at
`(x, y)` in the open orthant, then `D(x, y) = x m_x + y m_y = m(x, y)`. -/
theorem optimality_euler (MF : DMMatchingFn) {x y : ℝ} {D : ℝ × ℝ →L[ℝ] ℝ} (hx : 0 < x)
    (hy : 0 < y) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (x, y)) :
    D (x, y) = MF.M x y := by
  have hpath : HasDerivAt (fun t : ℝ ↦ (t * x, t * y)) (x, y) 1 := by
    have h1 := (hasDerivAt_id' (1 : ℝ)).mul_const x
    have h2 := (hasDerivAt_id' (1 : ℝ)).mul_const y
    simpa using h1.prodMk h2
  have hD' : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D
      ((fun t : ℝ ↦ (t * x, t * y)) 1) := by simpa using hD
  have h1 := hD'.comp_hasDerivAt 1 hpath
  have h2 : HasDerivAt (fun t : ℝ ↦ t * MF.M x y) (1 * MF.M x y) 1 :=
    (hasDerivAt_id' 1).mul_const _
  have heq : ((fun w : ℝ × ℝ ↦ MF.M w.1 w.2) ∘ fun t : ℝ ↦ (t * x, t * y)) =ᶠ[𝓝 1]
      fun t ↦ t * MF.M x y := by
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    simp only [Function.comp_apply]
    exact MF.homog t x y ht hx hy
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa using this

/-- Pissarides, p. 185: the partial derivatives of the matching function are positive,
`m_u = D(1, 0) > 0` and `m_v = D(0, 1) > 0` (monotonicity and concavity). -/
theorem optimality_partials_pos (MF : DMMatchingFn) {x y : ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (x, y)) :
    0 < D (1, 0) ∧ 0 < D (0, 1) := by
  have hmem : ∀ a b : ℝ, 0 < a → 0 < b → ((a, b) : ℝ × ℝ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    fun a b ha hb ↦ ⟨ha, hb⟩
  have h1 := optimality_support MF.concave (hmem x y hx hy) (hmem (x + 1) y (by linarith) hy) hD
  have h2 := optimality_support MF.concave (hmem x y hx hy) (hmem x (y + 1) hx (by linarith)) hD
  have e1 : ((x + 1, y) : ℝ × ℝ) - (x, y) = (1, 0) := by ext <;> simp
  have e2 : ((x, y + 1) : ℝ × ℝ) - (x, y) = (0, 1) := by ext <;> simp
  rw [e1] at h1
  rw [e2] at h2
  have m1 := MF.mono_u x (x + 1) y hx (by linarith) hy
  have m2 := MF.mono_v x y (y + 1) hx hy (by linarith)
  constructor <;> linarith

/-- Pissarides, (8.8), p. 185: the Cobb–Douglas matching function `m₀u^αv^{1−α}` is Fréchet
differentiable at every point of the open orthant. -/
theorem optimality_cd_hasFDerivAt {m₀ α : ℝ} (hm : 0 < m₀) (hα0 : 0 < α) (hα1 : α < 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ D : ℝ × ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun w : ℝ × ℝ ↦ (dm_cdMatching m₀ α hm hα0 hα1).M w.1 w.2) D (x, y) := by
  have h1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) _ (x, y) := hasFDerivAt_fst (𝕜 := ℝ)
  have h2 : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) _ (x, y) := hasFDerivAt_snd (𝕜 := ℝ)
  exact ⟨_, ((h1.rpow_const (p := α) (Or.inl hx.ne')).const_mul m₀).mul
    (h2.rpow_const (p := 1 - α) (Or.inl hy.ne'))⟩

/-- Pissarides, §8.1, pp. 184–185 (decision 6): **Mangasarian sufficiency** for
`max ∫e^{−rt}f(x, v)dt` subject to `ẋ = g(x, v)`. Let the candidate `(x, v)` and costate
`μ ≥ 0` satisfy the state equation, the costate equation
`μ̇ = −(e^{−rt}f_x + μg_x)` and the first-order condition `e^{−rt}f_v + μg_v = 0`. If the
competitor `(x′, v′)` starts at the same state, satisfies the state equation, and `f`, `g` lie
below their tangent planes at the candidate (concavity), then for every `T ≥ 0`
`∫_0^T e^{−rt}f(x′, v′) ≤ ∫_0^T e^{−rt}f(x, v) + μ(T)(x(T) − x′(T))`. -/
theorem optimality_mangasarian {r : ℝ} {f g fx fv gx gv : ℝ → ℝ → ℝ} {x v μ x' v' : ℝ → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (g (x t) (v t)) t)
    (hμ : ∀ t, 0 ≤ t → HasDerivAt μ
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t))) t)
    (hfoc : ∀ t, 0 ≤ t → Real.exp (-r * t) * fv (x t) (v t) + μ t * gv (x t) (v t) = 0)
    (hμ0 : ∀ t, 0 ≤ t → 0 ≤ μ t)
    (hx' : ∀ t, 0 ≤ t → HasDerivAt x' (g (x' t) (v' t)) t) (h0 : x' 0 = x 0)
    (hf : ∀ t, 0 ≤ t → f (x' t) (v' t) ≤ f (x t) (v t) + fx (x t) (v t) * (x' t - x t) +
      fv (x t) (v t) * (v' t - v t))
    (hg : ∀ t, 0 ≤ t → g (x' t) (v' t) ≤ g (x t) (v t) + gx (x t) (v t) * (x' t - x t) +
      gv (x t) (v t) * (v' t - v t))
    (hc : ContinuousOn (fun t ↦ f (x t) (v t)) (Set.Ici 0))
    (hc' : ContinuousOn (fun t ↦ f (x' t) (v' t)) (Set.Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x' t) (v' t) ≤
      (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x t) (v t)) + μ T * (x T - x' T) := by
  have hE : Continuous fun t : ℝ ↦ Real.exp (-r * t) := by fun_prop
  have huc : ContinuousOn (fun t ↦ Real.exp (-r * t) * f (x t) (v t)) (Set.Ici 0) :=
    hE.continuousOn.mul hc
  have huc' : ContinuousOn (fun t ↦ Real.exp (-r * t) * f (x' t) (v' t)) (Set.Ici 0) :=
    hE.continuousOn.mul hc'
  set F : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * f (x' t) (v' t) -
    Real.exp (-r * t) * f (x t) (v t) with hFdef
  have hF : ContinuousOn F (Set.Ici 0) := huc'.sub huc
  have hsub : ∀ s : ℝ, 0 ≤ s → Set.uIcc 0 s ⊆ Set.Ici 0 := fun s hs ↦ by
    rw [Set.uIcc_of_le hs]
    exact Set.Icc_subset_Ici_self
  have hint : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable F volume 0 s := fun s hs ↦
    (hF.mono (hsub s hs)).intervalIntegrable
  set Φ : ℝ → ℝ := fun t ↦ (∫ s in (0 : ℝ)..t, F s) + μ t * (x' t - x t) with hΦdef
  have hD : ∀ t, 0 < t → HasDerivAt Φ (F t +
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t)) * (x' t - x t) +
        μ t * (g (x' t) (v' t) - g (x t) (v t)))) t := by
    intro t ht
    have hFo : ContinuousOn F (Set.Ioi 0) := hF.mono Set.Ioi_subset_Ici_self
    have h1 := intervalIntegral.integral_hasDerivAt_right (hint t ht.le)
      (hFo.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hFo.continuousAt (Ioi_mem_nhds ht))
    exact h1.add ((hμ t ht.le).mul ((hx' t ht.le).sub (hx t ht.le)))
  have hneg : ∀ t, 0 < t → F t +
      (-(Real.exp (-r * t) * fx (x t) (v t) + μ t * gx (x t) (v t)) * (x' t - x t) +
        μ t * (g (x' t) (v' t) - g (x t) (v t))) ≤ 0 := by
    intro t ht
    have hE0 := (Real.exp_pos (-r * t)).le
    have h1 := mul_le_mul_of_nonneg_left (hf t ht.le) hE0
    have h2 := mul_le_mul_of_nonneg_left (hg t ht.le) (hμ0 t ht.le)
    have h3 := congrArg (· * (v' t - v t)) (hfoc t ht.le)
    simp only [zero_mul] at h3
    simp only [hFdef]
    nlinarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · have hprim := intervalIntegral.continuousOn_primitive_interval' (hint T hT)
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
      rw [Set.uIcc_of_le hT] at hprim
      refine hprim.add fun t ht ↦ ?_
      exact (((hμ t ht.1).mul ((hx' t ht.1).sub (hx t ht.1))).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hD t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hD t ht.1).deriv]
      exact hneg t ht.1
  have hle := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  simp only [Φ, intervalIntegral.integral_same, zero_add, h0, sub_self, mul_zero] at hle
  have hsplit : ∫ s in (0 : ℝ)..T, F s =
      (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x' t) (v' t)) -
        ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (x t) (v t) :=
    intervalIntegral.integral_sub ((huc'.mono (hsub T hT)).intervalIntegrable)
      ((huc.mono (hsub T hT)).intervalIntegrable)
  rw [hsplit] at hle
  linarith

/-- Pissarides, (8.3)–(8.5), pp. 184–185, in the variables `(u, v)`: with `θ = v/u`,
`q = q(θ) = m(u, v)/v` and `η = u m_u/m(u, v)` (the elasticity of `m` with respect to `u`,
equal to `η(θ)` by `planner_eta_elasticity`), Euler's theorem gives `m_v = (1 − η)q` and
`m_u = ηθq`, and (8.5) is equivalent to the stationary costate equation
`(r + λ + m_u)pc = (p − z)m_v`. -/
theorem optimality_book_coordinates (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ}
    {r p z c lam u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (u, v)) :
    let η := u * D (1, 0) / MF.M u v
    D (0, 1) = (1 - η) * dm_q MF (v / u) ∧ D (1, 0) = η * (v / u) * dm_q MF (v / u) ∧
      (LaborMarket.equilibrium_gap (dm_q MF) r lam η p z (p * c) (v / u) = 0 ↔
        (r + lam + D (1, 0)) * (p * c) = (p - z) * D (0, 1)) := by
  intro η
  have hM : 0 < MF.M u v := MF.pos u v hu hv
  have hq : dm_q MF (v / u) = MF.M u v / v := ((eq_18_1 MF hu hv).1).symm
  have he := optimality_euler MF hu hv hD
  rw [optimality_clm_apply] at he
  have hq0 : 0 < dm_q MF (v / u) := by rw [hq]; positivity
  have h01 : D (0, 1) = (1 - η) * dm_q MF (v / u) := by
    simp only [η]
    rw [hq]
    field_simp
    linarith
  have h10 : D (1, 0) = η * (v / u) * dm_q MF (v / u) := by
    simp only [η]
    rw [hq]
    field_simp
  refine ⟨h01, h10, ?_⟩
  clear_value η
  unfold LaborMarket.equilibrium_gap
  rw [h01, h10]
  generalize dm_q MF (v / u) = q at *
  generalize v / u = θ at *
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- Pissarides, §8.1, pp. 184–185 (decision 6): **the planner's steady state is optimal**. Let
`(u, v)`, `0 < u < 1`, `v > 0`, be a steady state of (8.2), `λ(1 − u) = m(u, v)`, at which
`θ = v/u` solves (8.5) (with `η = u m_u/m`, see `optimality_book_coordinates`), and let `m` be
differentiable at `(u, v)`. Then for every feasible path `(n′, v′)` of employment and vacancies
from employment `1 − u` (`ṅ′ = m(1 − n′, v′) − λn′`, `0 < n′ < 1`, `v′ > 0` continuous), the
welfare (8.1) of the competitor over `[0, T]` is eventually at most that of the steady state
plus any `δ > 0` (catching-up optimality). -/
theorem optimality_steady_state (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ} {r p z c lam u v : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hc : 0 < c) (hu0 : 0 < u) (hu1 : u < 1) (hv : 0 < v)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (u, v))
    (hflow : lam * (1 - u) = MF.M u v)
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (u * D (1, 0) / MF.M u v) p z (p * c)
      (v / u) = 0)
    {n' v' : ℝ → ℝ}
    (hn' : ∀ t, 0 ≤ t → HasDerivAt n' (MF.M (1 - n' t) (v' t) - lam * n' t) t)
    (hn'0 : n' 0 = 1 - u) (hn'b : ∀ t, 0 ≤ t → 0 < n' t ∧ n' t < 1)
    (hv'0 : ∀ t, 0 ≤ t → 0 < v' t) (hv'c : ContinuousOn v' (Set.Ici 0)) :
    ∀ δ > 0, ∀ᶠ T in atTop,
      ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * (p * n' t + z * (1 - n' t) - p * c * v' t) ≤
        (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * (p * (1 - u) + z * u - p * c * v)) + δ := by
  obtain ⟨-, -, hiff⟩ := optimality_book_coordinates (r := r) (p := p) (z := z) (c := c)
    (lam := lam) MF hu0 hv hD
  have hss := hiff.mp h85
  obtain ⟨h10, h01⟩ := optimality_partials_pos MF hu0 hv hD
  set mbar := p * c / D (0, 1) with hmbar
  have hmbar0 : 0 ≤ mbar := by positivity
  -- the problem in Mangasarian form
  set f : ℝ → ℝ → ℝ := fun n w ↦ p * n + z * (1 - n) - p * c * w with hfdef
  set g : ℝ → ℝ → ℝ := fun n w ↦ MF.M (1 - n) w - lam * n with hgdef
  set μ : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * mbar with hμdef
  have key : ∀ T, 0 ≤ T →
      ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f (n' t) (v' t) ≤
        (∫ t in (0 : ℝ)..T, Real.exp (-r * t) * f ((fun _ ↦ 1 - u) t) ((fun _ ↦ v) t)) +
          μ T * ((fun _ : ℝ ↦ 1 - u) T - n' T) := by
    intro T hT
    refine optimality_mangasarian (f := f) (g := g) (fx := fun _ _ ↦ p - z)
      (fv := fun _ _ ↦ -(p * c)) (gx := fun _ _ ↦ -D (1, 0) - lam) (gv := fun _ _ ↦ D (0, 1))
      (μ := μ) ?_ ?_ ?_ ?_ hn' ?_ ?_ ?_ ?_ ?_ hT
    · intro t _
      have : g (1 - u) v = 0 := by simp only [hgdef, sub_sub_cancel]; linarith
      rw [this]
      exact hasDerivAt_const t _
    · intro t _
      have h := ((hasDerivAt_id' t).const_mul (-r)).exp.mul_const mbar
      convert h using 1
      simp only [hμdef, hmbar]
      generalize Real.exp (-r * t) = E
      field_simp
      linear_combination E * hss
    · intro t _
      simp only [hμdef, hmbar]
      field_simp
      ring
    · intro t _
      exact mul_nonneg (Real.exp_pos _).le hmbar0
    · rw [hn'0]
    · intro t _
      simp only [hfdef]
      linarith
    · intro t ht
      obtain ⟨hn1, hn2⟩ := hn'b t ht
      have hs := optimality_support MF.concave (a := (u, v)) (b := (1 - n' t, v' t))
        ⟨hu0, hv⟩ ⟨by simp only [Set.mem_Ioi]; linarith, hv'0 t ht⟩ hD
      have e : ((1 - n' t, v' t) : ℝ × ℝ) - (u, v) = (1 - n' t - u, v' t - v) := by
        ext <;> simp
      rw [e, optimality_clm_apply] at hs
      simp only [hgdef, sub_sub_cancel]
      nlinarith
    · simp only [hfdef]
      exact continuousOn_const
    · have hn'c : ContinuousOn n' (Set.Ici 0) := fun t ht ↦
        (hn' t ht).continuousAt.continuousWithinAt
      simp only [hfdef]
      exact ((continuousOn_const.mul hn'c).add
        (continuousOn_const.mul (continuousOn_const.sub hn'c))).sub
        (continuousOn_const.mul hv'c)
  intro δ hδ
  have hlim : Tendsto (fun T ↦ Real.exp (-r * T) * mbar) atTop (𝓝 0) := by
    simpa using (AKMM.ContinuousTime.mangasarian_exp_neg_tendsto hr).mul_const mbar
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_ge_atTop (0 : ℝ)] with T h1 h2
  have hk := key T h2
  obtain ⟨hn1, -⟩ := hn'b T h2
  have hterm : μ T * ((fun _ : ℝ ↦ 1 - u) T - n' T) ≤ δ := by
    have hE0 : 0 ≤ Real.exp (-r * T) * mbar := mul_nonneg (Real.exp_pos _).le hmbar0
    simp only [hμdef]
    nlinarith
  simp only [hfdef, sub_sub_cancel] at hk hterm
  linarith

end Pissarides.Efficiency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.1 and §8.5: the return to search is maximised at `β = η`

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.1, p. 187 ((8.11)), and §8.5,
pp. 196–197.

"In full equilibrium ... there is a unique `β` that maximizes the expected returns of
unemployed workers, and this is the `β` that satisfies the efficiency condition (8.7)." The
proof is an envelope argument that also organises §§8.2–8.5 (`rts_envelope`): along the
equilibrium locus (8.6), `y = rU` solves `(r + λ)(y − z) = h_y(θ)` with
`h_y(θ) = θq(θ)(p − y) − (r + λ)pcθ` (`rts_identity`), `h_y` falls with `y`, and at the
efficient point `h_{y*}` is maximised (`rts_planner_foc`, concavity of `θq(θ) = m(1, θ)`).

* `rts_envelope`: the abstract envelope lemma.
* `rts_identity`, `rts_planner_foc`, `rts_concave_v`.
* `rts_core`, `rts_max`: for every constant-returns matching function, the equilibrium `rU` at
  any `β` is at most the `rU` at the efficient tightness (where `β = η(θ*)`) — globally, not
  only to first order.
* `rts_max_cd`: with Cobb–Douglas matching the maximum is unique: `rU(β) < rU(η)` for `β ≠ η`.
* `rts_foc`: the book's first-order statement for general `η(θ)`: along a differentiable
  equilibrium path `β ↦ θ(β)` with `θ′ ≠ 0`, `drU/dβ = 0` iff `β = η(θ(β))`.
* `rts_participation`, `rts_participation_cd` (§8.5): with a participation threshold at `rU`
  (Chapter 7's (7.5), `z = 0`), participation is at most its efficient level, strictly below it
  for `β ≠ η` under Cobb–Douglas matching and a strictly increasing participation function.

Departure: the book's "unique maximum" is proved globally and uniquely for Cobb–Douglas
matching; for a general matching function the global weak maximum is proved, and uniqueness is
stated as the first-order condition (as the book does).
-/

namespace Pissarides.Efficiency

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, §8.6, pp. 197–199 (why "the social rule maximizes unemployed workers' expected
returns"): the abstract envelope argument. If `k` is strictly increasing, `h_y(x)` is
nonincreasing in `y`, `y` solves `k(y) = h_y(x)` and `y*` solves `k(y*) = h_{y*}(x*)` with
`h_{y*}(x) ≤ h_{y*}(x*)`, then `y ≤ y*`; and if `y = y*` then `x` also attains `h_{y*}(x*)`. -/
theorem rts_envelope {X : Type*} {h : ℝ → X → ℝ} {k : ℝ → ℝ} (hk : StrictMono k) {y ys : ℝ}
    {x xs : X} (hanti : ∀ a b, a ≤ b → h b x ≤ h a x) (hmax : h ys x ≤ h ys xs)
    (hstar : k ys = h ys xs) (heq : k y = h y x) : y ≤ ys ∧ (y = ys → h ys x = h ys xs) := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hanti ys y hlt.le
    have h2 := hk hlt
    linarith
  · subst hy
    linarith

/-- Pissarides, (8.6) and (8.11), p. 187: on the equilibrium locus, with
`rU = z + β/(1 − β)pcθ`, `(r + λ)(rU − z) = θq(θ)(p − rU) − (r + λ)pcθ`. -/
theorem rts_identity {q : ℝ → ℝ} {r lam β p z c θ : ℝ} (hq : 0 < q θ) (hβ1 : β < 1)
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0) :
    (r + lam) * (z + β / (1 - β) * p * c * θ - z) =
      θ * q θ * (p - (z + β / (1 - β) * p * c * θ)) - (r + lam) * (p * c) * θ := by
  have h1 : 0 < 1 - β := by linarith
  unfold LaborMarket.equilibrium_gap at h86
  field_simp at h86 ⊢
  linear_combination (-θ) * h86

/-- Pissarides, (8.5) and (8.11), pp. 184 and 187: at a solution of (8.5), with
`rU* = z + η/(1 − η)pcθ`, the first-order condition `q(θ)(1 − η)(p − rU*) = (r + λ)pc` holds
(the derivative of `h_{rU*}` vanishes). -/
theorem rts_planner_foc {q : ℝ → ℝ} {r lam η p z c θ : ℝ} (hq : 0 < q θ) (hη1 : η < 1)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0) :
    q θ * (1 - η) * (p - (z + η / (1 - η) * p * c * θ)) = (r + lam) * (p * c) := by
  have h1 : 0 < 1 - η := by linarith
  unfold LaborMarket.equilibrium_gap at h85
  field_simp at h85 ⊢
  linear_combination h85

/-- Pissarides, p. 187 (with (1.1)): `θ ↦ θq(θ) = m(1, θ)` is concave on `θ > 0`. -/
theorem rts_concave_v (MF : DMMatchingFn) : ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ MF.M 1 x) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := MF.concave.2 (x := (1, x)) (y := (1, y)) ⟨by norm_num, hx⟩ ⟨by norm_num, hy⟩ ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] at h
  exact h

/-- Pissarides, p. 187 (concavity of the job-finding rate): if `q` is differentiable at
`θ* > 0`, then `θq(θ) = m(1, θ)` lies below its tangent at `θ*`, whose slope is
`q(θ*)(1 − η(θ*))`: `m(1, θ) ≤ m(1, θ*) + q(θ*)(1 − η(θ*))(θ − θ*)` for `θ > 0`. -/
theorem rts_tangent (MF : DMMatchingFn) {θ θs q' : ℝ} (hθ : 0 < θ) (hθs : 0 < θs)
    (hq' : HasDerivAt (dm_q MF) q' θs) :
    MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - dm_xi MF θs) * (θ - θs) := by
  have hFd : HasDerivAt (fun x ↦ MF.M 1 x) (dm_q MF θs * (1 - dm_xi MF θs)) θs := by
    refine (dm_jobFinding_hasDerivAt MF hθs hq').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hθs] with x hx
    exact (dm_jobFinding MF hx).symm
  have := SearchIntensity.choice_tangent (rts_concave_v MF).neg hθs hθ hFd.neg
  simp only [Pi.neg_apply] at this
  linarith

/-- Pissarides, (8.8), p. 185: with Cobb–Douglas matching `m = m₀u^ηv^{1−η}`,
`m(1, θ) = m₀θ^{1−η}` lies strictly below its tangent at `θ* > 0` at every `θ > 0`, `θ ≠ θ*`:
`m(1, θ) < m(1, θ*) + q(θ*)(1 − η)(θ − θ*)`. -/
theorem rts_tangent_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1) {θ θs : ℝ}
    (hθ : 0 < θ) (hθs : 0 < θs) (hne : θ ≠ θs) :
    (dm_cdMatching m₀ η hm hη0 hη1).M 1 θ < (dm_cdMatching m₀ η hm hη0 hη1).M 1 θs +
      dm_q (dm_cdMatching m₀ η hm hη0 hη1) θs * (1 - η) * (θ - θs) := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hq' := dm_q_hasDerivAt MF hθs.ne' (dm_cd_hasDerivAt hm hη0 hη1 hθs)
  have hxi : dm_xi MF θs = η := dm_cd_xi hm hη0 hη1 hθs
  have hFd : HasDerivAt (fun x ↦ MF.M 1 x) (dm_q MF θs * (1 - η)) θs := by
    rw [← hxi]
    refine (dm_jobFinding_hasDerivAt MF hθs hq').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hθs] with x hx
    exact (dm_jobFinding MF hx).symm
  have hpow : ∀ x, MF.M 1 x = m₀ * x ^ (1 - η) := fun x ↦ by
    simp [MF, dm_cdMatching]
  have hFd' : HasDerivAt (fun x ↦ MF.M 1 x) (m₀ * ((1 - η) * θs ^ (1 - η - 1))) θs := by
    simp only [hpow]
    exact (Real.hasDerivAt_rpow_const (Or.inl hθs.ne')).const_mul m₀
  have hD := hFd.unique hFd'
  have hsc : StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ -(x ^ (1 - η))) :=
    neg_strictConvexOn_iff.mpr ((Real.strictConcaveOn_rpow (by linarith) (by linarith)).subset
      Set.Ioi_subset_Ici_self (convex_Ioi 0))
  have h := SearchIntensity.choice_tangent_strict hsc hθs hθ hne
    ((Real.hasDerivAt_rpow_const (p := 1 - η) (Or.inl hθs.ne')).neg)
  rw [hpow, hpow, hD]
  have := mul_lt_mul_of_pos_left h hm
  nlinarith

/-- Pissarides, (8.11), p. 187, the core of "rU attains a unique maximum at `β = η(θ)`": let
`F(x) = xq(x)` lie below its tangent `F(θ*) + F′(θ − θ*)` at `θ`, with `F′ = q(θ*)(1 − η)`,
`θ*` solve (8.5) at `η` and `θ` solve (8.6) at `β`. Then
`z + β/(1 − β)pcθ ≤ z + η/(1 − η)pcθ*`, and equality forces equality in the tangent inequality. -/
theorem rts_core {q F : ℝ → ℝ} {r lam β η p z c θ θs F' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hq : ∀ x > 0, 0 < q x) (hβ1 : β < 1)
    (hη1 : η < 1) (hF : ∀ x > 0, F x = x * q x) (hF' : F' = q θs * (1 - η))
    (htan : F θ ≤ F θs + F' * (θ - θs))
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ ≤ z + η / (1 - η) * p * c * θs ∧
      (z + β / (1 - β) * p * c * θ = z + η / (1 - η) * p * c * θs →
        F θ = F θs + F' * (θ - θs)) := by
  set ys := z + η / (1 - η) * p * c * θs with hys
  set y := z + β / (1 - β) * p * c * θ with hy
  have hfoc := rts_planner_foc (hq θs hθs) hη1 h85
  rw [← hys] at hfoc
  have hpy : 0 < p - ys := by
    have h0 : 0 < q θs * (1 - η) * (p - ys) := by rw [hfoc]; positivity
    have : 0 < q θs * (1 - η) := mul_pos (hq θs hθs) (by linarith)
    exact pos_of_mul_pos_right h0 this.le
  set hh : ℝ → ℝ → ℝ := fun a x ↦ F x * (p - a) - (r + lam) * (p * c) * x with hhdef
  have heq : (r + lam) * (y - z) = hh y θ := by
    simp only [hhdef, hF θ hθ]
    exact rts_identity (hq θ hθ) hβ1 h86
  have hstar : (r + lam) * (ys - z) = hh ys θs := by
    simp only [hhdef, hF θs hθs]
    exact rts_identity (hq θs hθs) hη1 h85
  have hFθ : 0 < F θ := by rw [hF θ hθ]; exact mul_pos hθ (hq θ hθ)
  have hanti : ∀ a b : ℝ, a ≤ b → hh b θ ≤ hh a θ := by
    intro a b hab
    simp only [hhdef]
    nlinarith
  have hmax : hh ys θ ≤ hh ys θs := by
    simp only [hhdef]
    have := mul_le_mul_of_nonneg_right htan hpy.le
    rw [hF'] at this
    nlinarith
  have hk : StrictMono fun a ↦ (r + lam) * (a - z) := fun a b hab ↦ by
    simp only
    nlinarith
  obtain ⟨h1, h2⟩ := rts_envelope (k := fun a ↦ (r + lam) * (a - z)) hk hanti hmax hstar heq
  refine ⟨h1, fun he ↦ ?_⟩
  have h3 := h2 he
  simp only [hhdef] at h3
  have hm : (F θ - (F θs + F' * (θ - θs))) * (p - ys) = 0 := by
    rw [hF']
    linear_combination h3 - (θ - θs) * hfoc
  rcases mul_eq_zero.mp hm with h | h
  · linarith
  · linarith

/-- Pissarides, (8.11), p. 187: "Maximization of (8.11) with respect to `β`, subject to (8.6),
shows that `rU` attains a unique maximum at `β = η(θ)`" — the global maximum, for every
constant-returns matching function `m`: if `θ* > 0` solves (8.5) at `η* = η(θ*) < 1` (`q`
differentiable at `θ*`) and `θ > 0` solves (8.6) at `β < 1`, then
`rU = z + β/(1 − β)pcθ ≤ z + η*/(1 − η*)pcθ* = rU*`. -/
theorem rts_max (MF : DMMatchingFn) {r lam β p z c θ θs q' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1)
    (hq' : HasDerivAt (dm_q MF) q' θs)
    (h86 : LaborMarket.equilibrium_gap (dm_q MF) r lam β p z (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (dm_xi MF θs) p z (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ ≤ z + dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs := by
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have htan := rts_tangent MF hθ hθs hq'
  exact (rts_core hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1 hF rfl htan h86 h85).1

/-- Pissarides, (8.8) and (8.11), p. 187, uniqueness under Cobb–Douglas matching
`m = m₀u^ηv^{1−η}`: if `θ > 0` solves (8.6) at `β ∈ [0, 1)`, `β ≠ η`, and `θ* > 0` solves (8.6)
at `β = η` (the efficient tightness), then `rU(β) < rU(η)`. -/
theorem rts_max_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {r lam β p z c θ θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (h86 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β p z
      (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η p z
      (p * c) θs = 0) :
    z + β / (1 - β) * p * c * θ < z + η / (1 - η) * p * c * θs := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have hstrict : θ ≠ θs → MF.M 1 θ < MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) :=
    fun hne' ↦ rts_tangent_cd hm hη0 hη1 hθ hθs hne'
  have htan : MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) := by
    by_cases he : θ = θs
    · rw [he]; simp
    · exact (hstrict he).le
  obtain ⟨hle, heq⟩ := rts_core hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1 hF rfl
    htan h86 h85
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have he := heq h
    by_cases hθe : θ = θs
    · subst hθe
      exact hne ((eq_8_7 hrl hp hc hθ (dm_q_pos MF hθ) hβ1 hη1 h85).mp h86)
    · have := hstrict hθe
      linarith

/-- Pissarides, (8.11), p. 187, the first-order statement for a general elasticity `η(θ)`. On
the equilibrium locus (8.6), `rU − z = Ψ(θ) = [θq(θ)(p − z) − (r + λ)pcθ]/(r + λ + θq(θ))`.
If `θ(·)` is a differentiable equilibrium path with `θ′(β) ≠ 0`, and `θq(θ)` has derivative
`q(θ)(1 − η)` at `θ(β)`, then `drU/dβ = Ψ′(θ(β))θ′(β)` and it vanishes iff `β = η`. -/
theorem rts_foc {q θf : ℝ → ℝ} {r lam β p z c η θ' : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θf β) (hq : 0 < q (θf β)) (hβ1 : β < 1) (hη1 : η < 1)
    (hf : HasDerivAt (fun x ↦ x * q x) (q (θf β) * (1 - η)) (θf β))
    (hθf : HasDerivAt θf θ' β) (hθ' : θ' ≠ 0)
    (h86 : LaborMarket.equilibrium_gap q r lam β p z (p * c) (θf β) = 0) :
    let Ψ : ℝ → ℝ := fun x ↦ (x * q x * (p - z) - (r + lam) * (p * c) * x) /
      (r + lam + x * q x)
    z + β / (1 - β) * p * c * θf β = z + Ψ (θf β) ∧
      ∃ d, HasDerivAt (fun b ↦ z + Ψ (θf b)) d β ∧ (d = 0 ↔ β = η) := by
  intro Ψ
  set θ := θf β with hθdef
  have hD : 0 < r + lam + θ * q θ := by have := mul_pos hθ hq; linarith
  have h1β : 0 < 1 - β := by linarith
  refine ⟨?_, ?_⟩
  · have hid := rts_identity hq hβ1 h86
    simp only [Ψ]
    rw [add_right_inj, eq_div_iff hD.ne']
    linear_combination hid
  · have hN : HasDerivAt (fun x ↦ x * q x * (p - z) - (r + lam) * (p * c) * x)
        (q θ * (1 - η) * (p - z) - (r + lam) * (p * c) * 1) θ :=
      (hf.mul_const (p - z)).sub ((hasDerivAt_id' θ).const_mul _)
    have hDd : HasDerivAt (fun x ↦ r + lam + x * q x) (q θ * (1 - η)) θ := hf.const_add _
    have hΨ := hN.div hDd hD.ne'
    have hcomp := (hΨ.comp β hθf).const_add z
    refine ⟨_, hcomp, ?_⟩
    have hgap : (q θ * (1 - η) * (p - z) - (r + lam) * (p * c) * 1) * (r + lam + θ * q θ) -
        (θ * q θ * (p - z) - (r + lam) * (p * c) * θ) * (q θ * (1 - η)) =
        (r + lam) * q θ * LaborMarket.equilibrium_gap q r lam η p z (p * c) θ := by
      unfold LaborMarket.equilibrium_gap
      field_simp
      ring
    constructor
    · intro h0
      rw [mul_eq_zero] at h0
      rcases h0 with h0 | h0
      · rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · rw [hgap] at h0
          have h85 : LaborMarket.equilibrium_gap q r lam η p z (p * c) θ = 0 := by
            rcases mul_eq_zero.mp h0 with h | h
            · exact absurd h (mul_pos hrl hq).ne'
            · exact h
          exact (eq_8_7 hrl hp hc hθ hq hβ1 hη1 h85).mp h86
        · exact absurd h0 (pow_pos hD 2).ne'
      · exact absurd h0 hθ'
    · intro hβη
      rw [hgap, ← hβη, h86]
      simp

/-- Pissarides, §8.5, pp. 196–197: "the participation rate is efficient only when the expected
return from search is efficiently determined ... Thus the equilibrium participation rate is too
low, except for the special case `β = η`." In Chapter 7's model (`z = 0`, job creation (1.22),
wage (1.23), labour force `L = P·H(rU)` (7.5) with `H` monotone), the equilibrium participation
rate `L/P` at any `β < 1` is at most `H(rU*)`, its value at the efficient tightness. -/
theorem rts_participation (MF : DMMatchingFn) {Hp : ℝ → ℝ} (hH : Monotone Hp)
    {r lam β p c θ θs q' w P L : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hθs : 0 < θs) (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1) (hq' : HasDerivAt (dm_q MF) q' θs)
    (h22 : p - w - (r + lam) * (p * c) / dm_q MF θ = 0) (h23 : w = β * p * (1 + c * θ))
    (hP : 0 < P)
    (hL : L = P * Hp (ParticipationHours.participation_rU r lam (θ * dm_q MF θ) w))
    (h85 : LaborMarket.equilibrium_gap (dm_q MF) r lam (dm_xi MF θs) p 0 (p * c) θs = 0) :
    L / P ≤ Hp (dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs) := by
  have hq := dm_q_pos MF hθ
  rw [(ParticipationHours.eq_7_5 hβ1 hp hc hθ hq h22 h23 hP hL).2]
  have h86 := ((LaborMarket.eq_1_24 (z := 0) hq.ne').mp ⟨h22, by rw [h23]; ring⟩).2
  apply hH
  have := rts_max MF hrl hp hc hθ hθs hβ1 hη1 hq' h86 h85
  linarith

/-- Pissarides, §8.5, p. 197, strictly: with Cobb–Douglas matching and a strictly increasing
participation function `H`, participation is strictly below its efficient level at every
`β ≠ η`. -/
theorem rts_participation_cd {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {Hp : ℝ → ℝ} (hH : StrictMono Hp) {r lam β p c θ θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p)
    (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (h86 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β p 0
      (p * c) θ = 0)
    (h85 : LaborMarket.equilibrium_gap (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η p 0
      (p * c) θs = 0) :
    Hp (β / (1 - β) * p * c * θ) < Hp (η / (1 - η) * p * c * θs) := by
  apply hH
  have := rts_max_cd hm hη0 hη1 hrl hp hc hθ hθs hβ1 hne h86 h85
  linarith

end Pissarides.Efficiency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.2: efficiency with endogenous job destruction

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.2, pp. 188–190, and the Beveridge
curve (8.38) of §8.6, pp. 200–201.

The decentralised equilibrium (8.12)–(8.13) is Chapter 2's job creation and job destruction
conditions (`JobDestruction.equilibrium_JC`, `JobDestruction.equilibrium_JD`, with `G` a
probability measure `μ` and `∫_R^1 (s − R)dG = jd_Phi μ R`). The planner maximises
`∫e^{−rt}(y + uz − pcθu)dt` (8.14) subject to (8.15)–(8.16), with states `u`, `y`.

* `destruction_hamiltonian`, `eq_8_17_8_20`: the Euler conditions (8.17)–(8.20) are the
  derivatives of the present-value Hamiltonian; `destruction_leibniz`: with a continuous density
  `g`, `G(R) = ∫_0^R g` has derivative `g(R)` and `∫_R^1 psg(s)ds` has derivative `−pRg(R)`
  (the derivatives used in (8.20)).
* `destruction_option_identity`: `∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]`.
* `eq_8_21_8_22`: in the steady state the Euler conditions give (8.21)–(8.22), i.e.
  Chapter 2's (2.14)–(2.15) at the share `η`.
* `destruction_hosios`: at the efficient `(θ, R)`, (8.12)–(8.13) hold iff `β = η` (`R < 1`).
* `eq_8_23`: (8.13) with (8.11) is `pR + λp/(r + λ)∫_R^1 (s − R)dG = rU`;
  `destruction_lhs_hasDerivAt` (the Leibniz rule, via Miao's `jd_Phi_hasDerivAt`): its
  left-hand side has derivative `p(r + λG(R))/(r + λ)`; `destruction_lhs_strictMono`.
* `destruction_max`, `destruction_max_mf`: for every constant-returns matching function the
  equilibrium `R` and `rU` at any `β` are at most their efficient values ("job destruction is
  always too low"); `destruction_max_cd`: strictly, for `β ≠ η`, under Cobb–Douglas matching.
* `eq_8_38`, `destruction_beveridge`: (8.38), and with `R < R*` the Beveridge curve lies closer
  to the origin (Figure 8.1; via Miao's `jd_beveridge_shift`).

Departure: as in §8.1, the Euler conditions are identified with the Hamiltonian derivatives;
the planner's problem in `(u, y)` is not jointly concave (the term `(1 − u)∫_R^1 ps dG` is
bilinear), and optimality of (8.21)–(8.22) is not proved (see `docs/corrections.md`). The global
comparisons `destruction_max*` do not need it: they compare the equilibrium with the solution of
(8.21)–(8.22).
-/

namespace Pissarides.Efficiency

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (8.14)–(8.16), pp. 188–189: the planner's present-value Hamiltonian for job
creation and destruction, with `G(R)` the destruction probability and
`I(R) = ∫_R^1 ps dG(s)`:
`e^{−rt}(y + uz − pcθu) + μ₁[λG(R)(1 − u) − θq(θ)u] + μ₂[pθq(θ)u + λ(1 − u)I(R) − λy]`. -/
noncomputable def destruction_hamiltonian (q G I : ℝ → ℝ) (r p z c lam t u y θ R μ₁ μ₂ : ℝ) :
    ℝ :=
  Real.exp (-r * t) * (y + u * z - p * c * θ * u) + μ₁ * (lam * G R * (1 - u) - θ * q θ * u) +
    μ₂ * (p * θ * q θ * u + lam * (1 - u) * I R - lam * y)

/-- Pissarides, (8.17)–(8.20), p. 189: the Euler conditions are the Hamiltonian conditions.
`∂H/∂u + μ̇₁ = 0` is (8.17), `∂H/∂y + μ̇₂ = 0` is (8.18), `∂H/∂θ = 0` is (8.19) (with
`η = −θq′/q`) and `∂H/∂R = 0` is (8.20) (with `G′(R) = g` and `I′(R) = −pRg`). -/
theorem eq_8_17_8_20 {q G I : ℝ → ℝ} {r p z c lam t u y θ R μ₁ μ₂ q' g η : ℝ}
    (hq : HasDerivAt q q' θ) (hq0 : q θ ≠ 0) (hη : η = -θ * q' / q θ)
    (hG : HasDerivAt G g R) (hI : HasDerivAt I (-(p * R * g)) R) :
    HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t x y θ R μ₁ μ₂)
        (Real.exp (-r * t) * (z - p * c * θ) - (lam * G R + θ * q θ) * μ₁ +
          μ₂ * (p * θ * q θ - lam * I R)) u ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u x θ R μ₁ μ₂)
        (Real.exp (-r * t) - μ₂ * lam) y ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u y x R μ₁ μ₂)
        (-(Real.exp (-r * t) * p * c * u) - μ₁ * (1 - η) * q θ * u +
          μ₂ * p * (1 - η) * q θ * u) θ ∧
      HasDerivAt (fun x ↦ destruction_hamiltonian q G I r p z c lam t u y θ x μ₁ μ₂)
        (lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂) R := by
  set E := Real.exp (-r * t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ ↦ y + x * z - p * c * θ * x) (1 * z - p * c * θ * 1) u :=
      (((hasDerivAt_id' u).mul_const z).const_add y).sub ((hasDerivAt_id' u).const_mul _)
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * G R * (1 - x) - θ * q θ * x)
        (lam * G R * -1 - θ * q θ * 1) u :=
      (((hasDerivAt_id' u).const_sub 1).const_mul _).sub ((hasDerivAt_id' u).const_mul _)
    have h3 : HasDerivAt (fun x : ℝ ↦ p * θ * q θ * x + lam * (1 - x) * I R - lam * y)
        (p * θ * q θ * 1 + lam * -1 * I R) u :=
      ((((hasDerivAt_id' u).const_mul _).add ((((hasDerivAt_id' u).const_sub 1).const_mul
        lam).mul_const (I R))).sub_const _)
    have e : E * (z - p * c * θ) - (lam * G R + θ * q θ) * μ₁ + μ₂ * (p * θ * q θ - lam * I R) =
        E * (1 * z - p * c * θ * 1) + μ₁ * (lam * G R * -1 - θ * q θ * 1) +
          μ₂ * (p * θ * q θ * 1 + lam * -1 * I R) := by ring
    rw [e]
    exact ((h1.const_mul E).add (h2.const_mul μ₁)).add (h3.const_mul μ₂)
  · have h1 : HasDerivAt (fun x : ℝ ↦ x + u * z - p * c * θ * u) 1 y :=
      ((hasDerivAt_id' y).add_const _).sub_const _
    have h3 : HasDerivAt (fun x : ℝ ↦ p * θ * q θ * u + lam * (1 - u) * I R - lam * x)
        (-(lam * 1)) y :=
      ((hasDerivAt_id' y).const_mul lam).const_sub _
    have e : E - μ₂ * lam = E * 1 + 0 + μ₂ * -(lam * 1) := by ring
    rw [e]
    have h2 : HasDerivAt (fun _ : ℝ ↦ μ₁ * (lam * G R * (1 - u) - θ * q θ * u)) 0 y :=
      hasDerivAt_const _ _
    have := ((h1.const_mul E).add h2).add (h3.const_mul μ₂)
    convert this using 1
    funext x
    simp only [destruction_hamiltonian, Pi.add_apply]
    rfl
  · have hθq : HasDerivAt (fun x ↦ x * q x) (1 * q θ + θ * q') θ := (hasDerivAt_id' θ).mul hq
    have h1 : HasDerivAt (fun x : ℝ ↦ y + u * z - p * c * x * u) (-(p * c * 1 * u)) θ :=
      (((hasDerivAt_id' θ).const_mul (p * c)).mul_const u).const_sub _
    have h2 : HasDerivAt (fun x : ℝ ↦ lam * G R * (1 - u) - x * q x * u)
        (-((1 * q θ + θ * q') * u)) θ :=
      (hθq.mul_const u).const_sub _
    have h3 : HasDerivAt (fun x : ℝ ↦ p * (x * q x) * u + lam * (1 - u) * I R - lam * y)
        (p * (1 * q θ + θ * q') * u) θ := by
      simpa using ((hθq.const_mul p).mul_const u).add_const (lam * (1 - u) * I R - lam * y)
    have e : -(E * p * c * u) - μ₁ * (1 - η) * q θ * u + μ₂ * p * (1 - η) * q θ * u =
        E * -(p * c * 1 * u) + μ₁ * -((1 * q θ + θ * q') * u) +
          μ₂ * (p * (1 * q θ + θ * q') * u) := by
      rw [hη]; field_simp; ring
    rw [e]
    have := ((h1.const_mul E).add (h2.const_mul μ₁)).add (h3.const_mul μ₂)
    convert this using 1
    funext x
    simp only [destruction_hamiltonian, Pi.add_apply]
    ring
  · have h2 : HasDerivAt (fun x ↦ lam * G x * (1 - u) - θ * q θ * u) (lam * g * (1 - u)) R :=
      ((hG.const_mul lam).mul_const (1 - u)).sub_const _
    have h3 : HasDerivAt (fun x ↦ p * θ * q θ * u + lam * (1 - u) * I x - lam * y)
        (lam * (1 - u) * -(p * R * g)) R :=
      ((hI.const_mul (lam * (1 - u))).const_add _).sub_const _
    have h1 : HasDerivAt (fun _ : ℝ ↦ E * (y + u * z - p * c * θ * u)) 0 R := hasDerivAt_const _ _
    have e : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ =
        0 + μ₁ * (lam * g * (1 - u)) + μ₂ * (lam * (1 - u) * -(p * R * g)) := by ring
    rw [e]
    exact (h1.add (h2.const_mul μ₁)).add (h3.const_mul μ₂)

/-- Pissarides, (8.15)–(8.16) and (8.20), p. 189 (the Leibniz rule): for a continuous density
`g`, `G(R) = ∫_0^R g` has derivative `g(R)`, and `I(R) = ∫_R^1 psg(s)ds` has derivative
`−pRg(R)`. -/
theorem destruction_leibniz {g : ℝ → ℝ} (hg : Continuous g) (p R : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g R) R ∧
      HasDerivAt (fun x ↦ ∫ s in x..(1 : ℝ), p * s * g s) (-(p * R * g R)) R := by
  have hf : Continuous fun s ↦ p * s * g s := by fun_prop
  refine ⟨intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 R)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt, ?_⟩
  exact intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable R 1)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Pissarides, (8.16)–(8.17) and (8.22), p. 189: the output of continuing jobs splits as
`∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]` (with `∫_R^1` over `(R, ∞)`). -/
theorem destruction_option_identity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) (p R : ℝ) :
    ∫ s in Set.Ioi R, p * s ∂μ = p * (jd_Phi μ R + R * (1 - jd_G μ R)) := by
  rw [jd_Phi_eq_setIntegral, jd_one_sub_G, integral_const_mul]
  congr 1
  have h1 : IntegrableOn (fun s ↦ s - R) (Set.Ioi R) μ :=
    (hint.sub (integrable_const R)).integrableOn
  have h2 : ∫ s in Set.Ioi R, (s - R) ∂μ + ∫ _s in Set.Ioi R, R ∂μ = ∫ s in Set.Ioi R, s ∂μ := by
    rw [← integral_add h1 (integrable_const R).integrableOn]
    simp
  rw [← h2, setIntegral_const, smul_eq_mul, mul_comm]

/-- Pissarides, (8.21)–(8.22), p. 189: "Evaluating the Euler conditions in the steady state and
getting rid of the co-states `μ₁` and `μ₂`". If (8.17)–(8.20) hold at a date with
`μ̇ᵢ = −rμᵢ` (constant current-value costates), `0 < u < 1`, `G′(R) = g > 0`, `λ > 0`,
`q(θ) > 0`, `η < 1`, and `I = ∫_R^1 ps dG = p[∫_R^1 (s − R)dG + R(1 − G(R))]`, then (8.21)
and (8.22) hold: Chapter 2's job creation and destruction conditions at the share `η`. -/
theorem eq_8_21_8_22 {μ : Measure ℝ} {q : ℝ → ℝ} {r p z c lam t u θ R g I μ₁ μ₂ μ₁' μ₂' η : ℝ}
    (hrl : 0 < r + lam) (hlam : 0 < lam) (hp : 0 < p) (hu0 : 0 < u) (hu1 : u < 1) (hg : 0 < g)
    (hq : 0 < q θ) (hη : η < 1) (hI : I = p * (jd_Phi μ R + R * (1 - jd_G μ R)))
    (h17 : Real.exp (-r * t) * (z - p * c * θ) - (lam * jd_G μ R + θ * q θ) * μ₁ + μ₁' +
      μ₂ * (p * θ * q θ - lam * I) = 0)
    (h18 : Real.exp (-r * t) - μ₂ * lam + μ₂' = 0)
    (h19 : -(Real.exp (-r * t) * p * c * u) - μ₁ * (1 - η) * q θ * u +
      μ₂ * p * (1 - η) * q θ * u = 0)
    (h20 : lam * g * (1 - u) * μ₁ - (1 - u) * lam * p * R * g * μ₂ = 0)
    (hss₁ : μ₁' = -r * μ₁) (hss₂ : μ₂' = -r * μ₂) :
    JobDestruction.equilibrium_JC q r lam η c R θ ∧
      JobDestruction.equilibrium_JD μ r lam η p c z R θ := by
  have hE := Real.exp_pos (-r * t)
  generalize Real.exp (-r * t) = E at *
  subst hss₁ hss₂ hI
  have h1η : 0 < 1 - η := by linarith
  have hμ₂ : μ₂ = E / (r + lam) := by
    rw [eq_div_iff hrl.ne']; linarith
  have hμ₁ : μ₁ = p * R * μ₂ := by
    have h0 : (lam * g * (1 - u)) * (μ₁ - p * R * μ₂) = 0 := by linear_combination h20
    have hne : lam * g * (1 - u) ≠ 0 := by
      have : 0 < 1 - u := by linarith
      positivity
    linarith [(mul_eq_zero.mp h0).resolve_left hne]
  have hJC : (1 - η) * (1 - R) * q θ = c * (r + lam) := by
    have h0 : u * (E * (p * ((1 - η) * (1 - R) * q θ - c * (r + lam)))) = 0 := by
      rw [hμ₁, hμ₂] at h19
      field_simp at h19
      linear_combination h19
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hu0.ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hE.ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hp.ne'
    linarith
  refine ⟨?_, ?_⟩
  · unfold JobDestruction.equilibrium_JC
    rw [div_eq_div_iff hrl.ne' hq.ne']
    linarith
  · unfold JobDestruction.equilibrium_JD
    rw [hμ₁, hμ₂] at h17
    field_simp at h17
    have h0 : E * ((1 - η) * p * (r + lam) * (R * p - z) - η * c * (r + lam) * p * θ * p +
        lam * (1 - η) * p * jd_Phi μ R * p) = 0 := by
      linear_combination (-(1 - η) * p) * h17 + (E * p * θ * p) * hJC
    have hK := (mul_eq_zero.mp h0).resolve_left hE.ne'
    have hpne := hp.ne'
    have h1ηne := h1η.ne'
    have hrlne := hrl.ne'
    have e : R - z / p - η * c / (1 - η) * θ + lam / (r + lam) * jd_Phi μ R =
        ((1 - η) * p * (r + lam) * (R * p - z) - η * c * (r + lam) * p * θ * p +
          lam * (1 - η) * p * jd_Phi μ R * p) / ((1 - η) * p * (r + lam) * p) := by
      field_simp
    rw [e, hK, zero_div]

/-- Pissarides, (8.21)–(8.22) versus (8.12)–(8.13), p. 189: "social efficiency is again feasible
and is obtained if the share of labor is `η(θ)`": at a solution `(θ, R)`, `R < 1`, of
(8.21)–(8.22), the equilibrium conditions (8.12)–(8.13) hold iff `β = η`. -/
theorem destruction_hosios {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β η p c z R θ : ℝ}
    (hrl : 0 < r + lam) (hR : R < 1)
    (hCs : JobDestruction.equilibrium_JC q r lam η c R θ)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z R θ) :
    (JobDestruction.equilibrium_JC q r lam β c R θ ∧
        JobDestruction.equilibrium_JD μ r lam β p c z R θ) ↔ β = η := by
  constructor
  · rintro ⟨hC, -⟩
    unfold JobDestruction.equilibrium_JC at hC hCs
    rw [← hCs, div_left_inj' hrl.ne'] at hC
    have h1R : (1 - R) ≠ 0 := by linarith
    have := mul_right_cancel₀ h1R hC
    linarith
  · rintro rfl
    exact ⟨hCs, hDs⟩

/-- Pissarides, (8.23), p. 190: "we note from (8.13) and (8.11), that the reservation
productivity satisfies `pR + λp/(r + λ)∫_R^1 (s − R)dG(s) = rU`", with
`rU = z + β/(1 − β)pcθ` (`p > 0`). -/
theorem eq_8_23 {μ : Measure ℝ} {r lam β p c z R θ : ℝ} (hp : 0 < p) :
    JobDestruction.equilibrium_JD μ r lam β p c z R θ ↔
      p * R + lam * p / (r + lam) * jd_Phi μ R = z + β / (1 - β) * p * c * θ := by
  have hz : p * (z / p) = z := by field_simp
  have e1 : p * R + lam * p / (r + lam) * jd_Phi μ R =
      p * (R + lam / (r + lam) * jd_Phi μ R) := by ring
  have e2 : z + β / (1 - β) * p * c * θ = p * (z / p + β * c / (1 - β) * θ) := by
    rw [mul_add, hz]; ring
  rw [e1, e2, JobDestruction.equilibrium_JD_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hp.ne' h⟩

/-- Pissarides, (8.23), p. 190 (the Leibniz rule for `∫_R^1 (s − R)dG`, reusing Miao's
`jd_Phi_hasDerivAt`): at a non-atom `R` of `G`, the left-hand side of (8.23) has derivative
`p(r + λG(R))/(r + λ)`. -/
theorem destruction_lhs_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {r lam p R : ℝ} (hrl : 0 < r + lam) (hR : μ {R} = 0) :
    HasDerivAt (fun x ↦ p * x + lam * p / (r + lam) * jd_Phi μ x)
      (p * (r + lam * jd_G μ R) / (r + lam)) R := by
  have h := ((hasDerivAt_id' R).const_mul p).add ((jd_Phi_hasDerivAt hint hR).const_mul
    (lam * p / (r + lam)))
  convert h using 1
  rw [← jd_one_sub_G]
  field_simp
  ring

/-- Pissarides, (8.23), p. 190: for `r > 0`, `λ ≥ 0`, `p > 0` the left-hand side of (8.23),
the expected profit from the marginal job, is strictly increasing in `R` (Chapter 2's
`distribution_D_strictMono`). -/
theorem destruction_lhs_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {r lam p : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) :
    StrictMono (fun x ↦ p * x + lam * p / (r + lam) * jd_Phi μ x) := by
  have ha0 : 0 ≤ lam / (r + lam) := div_nonneg hlam (by linarith)
  have ha1 : lam / (r + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  intro x y hxy
  have h := JobDestruction.distribution_D_strictMono hint ha0 ha1 hxy
  simp only at h ⊢
  have e : ∀ w, p * w + lam * p / (r + lam) * jd_Phi μ w =
      p * (w + lam / (r + lam) * jd_Phi μ w) := fun w ↦ by ring
  rw [e, e]
  exact mul_lt_mul_of_pos_left h hp

/-- Pissarides, p. 190, the core comparison: "the decentralized value of the reservation
productivity is always too low ... at given unemployment, there is always too little job
destruction". Let `F(x) = xq(x)` lie below its tangent at `θ*` with slope `F′ = q(θ*)(1 − η)`,
`(θ*, R*)` solve (8.21)–(8.22) and `(θ, R)` solve (8.12)–(8.13) at `β < 1`. Then `R ≤ R*` and
`rU ≤ rU*`; and `R = R*` forces equality in the tangent inequality. -/
theorem destruction_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {q F : ℝ → ℝ} {r lam β η p c z R θ Rs θs F' : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs)
    (hq : ∀ x > 0, 0 < q x) (hβ1 : β < 1) (hη1 : η < 1) (hF : ∀ x > 0, F x = x * q x)
    (hF' : F' = q θs * (1 - η)) (htan : F θ ≤ F θs + F' * (θ - θs))
    (hC : JobDestruction.equilibrium_JC q r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC q r lam η c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z Rs θs) :
    R ≤ Rs ∧ z + β / (1 - β) * p * c * θ ≤ z + η / (1 - η) * p * c * θs ∧
      (R = Rs → F θ = F θs + F' * (θ - θs)) := by
  have hrl : 0 < r + lam := by linarith
  have hL := destruction_lhs_strictMono hint hr hlam hp
  have hx := (eq_8_23 hp).mp hD
  have hxs := (eq_8_23 hp).mp hDs
  set x := β / (1 - β) * p * c * θ with hxdef
  set xs := η / (1 - η) * p * c * θs with hxsdef
  have hqθ := hq θ hθ
  have hqs := hq θs hθs
  -- the surplus identity `x = p[F(θ)(1 − R)/(r + λ) − cθ]`
  have hid : ∀ b T S, b < 1 → 0 < S → JobDestruction.equilibrium_JC q r lam b c T S →
        b / (1 - b) * p * c * S = p * (S * q S * (1 - T) / (r + lam) - c * S) := by
    intro b T S hb hS hJC
    unfold JobDestruction.equilibrium_JC at hJC
    have h1 : 0 < 1 - b := by linarith
    have hqS := hq S hS
    rw [div_eq_div_iff hrl.ne' hqS.ne'] at hJC
    have e : b / (1 - b) * p * c * S - p * (S * q S * (1 - T) / (r + lam) - c * S) =
        p * S * (c * (r + lam) - (1 - b) * (1 - T) * q S) / ((1 - b) * (r + lam)) := by
      field_simp
      ring
    rw [← sub_eq_zero, e, hJC, sub_self, mul_zero, zero_div]
  have hfoc : F' * (1 - Rs) / (r + lam) = c := by
    unfold JobDestruction.equilibrium_JC at hCs
    rw [hF']
    field_simp at hCs ⊢
    linarith
  have h1Rs : 0 < 1 - Rs := by
    have : 0 < F' * (1 - Rs) / (r + lam) := by rw [hfoc]; exact hc
    have hF'0 : 0 < F' := by rw [hF']; exact mul_pos hqs (by linarith)
    have := (div_pos_iff.mp this)
    rcases this with ⟨h, -⟩ | ⟨-, h⟩
    · exact pos_of_mul_pos_right h hF'0.le
    · linarith
  have hx' := hid β R θ hβ1 hθ hC
  have hxs' := hid η Rs θs hη1 hθs hCs
  rw [← hF θ hθ] at hx'
  rw [← hF θs hθs] at hxs'
  have hFθ : 0 < F θ := by rw [hF θ hθ]; exact mul_pos hθ hqθ
  -- `x − xs ≤ pF(θ)(Rs − R)/(r + λ)`, with the gap from the tangent inequality
  have hkey : x - xs = p * (1 - Rs) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) +
      p * F θ * (Rs - R) / (r + lam) := by
    rw [hxdef, hxsdef, hx', hxs', ← hfoc]
    field_simp
    ring
  have hgap : p * (1 - Rs) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hRle : R ≤ Rs := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := hL hlt
    have h2 : p * F θ * (Rs - R) / (r + lam) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp hFθ) (by linarith)) hrl
    linarith
  refine ⟨hRle, ?_, fun he ↦ ?_⟩
  · have := hL.monotone hRle
    linarith
  · subst he
    have hxe : x = xs := by linarith
    have h3 : p * (1 - R) / (r + lam) * (F θ - (F θs + F' * (θ - θs))) = 0 := by
      rw [sub_self, mul_zero, zero_div, add_zero] at hkey
      linarith
    have hpos : p * (1 - R) / (r + lam) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h3).resolve_left hpos
    linarith

/-- Pissarides, p. 190, for every constant-returns matching function `m` (with `q`
differentiable at `θ*`, `η* = η(θ*) < 1`): the equilibrium reservation productivity and return
to search at any `β < 1` are at most their efficient values, `R ≤ R*` and `rU ≤ rU*`. -/
theorem destruction_max_mf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) (MF : DMMatchingFn) {r lam β p c z R θ Rs θs q' : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs)
    (hβ1 : β < 1) (hη1 : dm_xi MF θs < 1) (hq' : HasDerivAt (dm_q MF) q' θs)
    (hC : JobDestruction.equilibrium_JC (dm_q MF) r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC (dm_q MF) r lam (dm_xi MF θs) c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam (dm_xi MF θs) p c z Rs θs) :
    R ≤ Rs ∧ z + β / (1 - β) * p * c * θ ≤
      z + dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs := by
  obtain ⟨h1, h2, -⟩ := destruction_max hint hr hlam hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1
    hη1 (fun x hx ↦ (dm_jobFinding MF hx).symm) rfl (rts_tangent MF hθ hθs hq') hC hD hCs hDs
  exact ⟨h1, h2⟩

/-- Pissarides, p. 190: "if job creation is not at the efficient level, job destruction is
always too low", strictly, under Cobb–Douglas matching `m = m₀u^ηv^{1−η}`: if `β ≠ η` then
`R < R*` and `rU < rU*`. -/
theorem destruction_max_cd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {r lam β p c z R θ Rs θs : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (hC : JobDestruction.equilibrium_JC (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β c R θ)
    (hD : JobDestruction.equilibrium_JD μ r lam β p c z R θ)
    (hCs : JobDestruction.equilibrium_JC (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η c Rs θs)
    (hDs : JobDestruction.equilibrium_JD μ r lam η p c z Rs θs) :
    R < Rs ∧ z + β / (1 - β) * p * c * θ < z + η / (1 - η) * p * c * θs := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have hF : ∀ x > 0, MF.M 1 x = x * dm_q MF x := fun x hx ↦ (dm_jobFinding MF hx).symm
  have htan : MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) := by
    by_cases he : θ = θs
    · rw [he]; simp
    · exact (rts_tangent_cd hm hη0 hη1 hθ hθs he).le
  obtain ⟨h1, h2, h3⟩ := destruction_max hint hr hlam hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx)
    hβ1 hη1 hF rfl htan hC hD hCs hDs
  have hRne : R ≠ Rs := by
    intro he
    have hteq := h3 he
    have hθe : θ = θs := by
      by_contra hθne
      have := rts_tangent_cd hm hη0 hη1 hθ hθs hθne
      linarith
    subst he hθe
    have hR1 : R < 1 := JobDestruction.equilibrium_R_lt_one (by linarith) hη1 hc
      (dm_q_pos MF hθ) hCs
    exact hne ((destruction_hosios (by linarith) hR1 hCs hDs).mp ⟨hC, hD⟩)
  refine ⟨lt_of_le_of_ne h1 hRne, lt_of_le_of_ne h2 fun he ↦ hRne ?_⟩
  have hx := (eq_8_23 hp).mp hD
  have hxs := (eq_8_23 hp).mp hDs
  exact (destruction_lhs_strictMono hint hr hlam hp).injective (by linarith)

/-- Pissarides, (8.38), p. 200: the steady state of (8.15), `λG(R)(1 − u) = θq(θ)u`, is
`u = λG(R)/(λG(R) + θq(θ))`. -/
theorem eq_8_38 {lam G f u : ℝ} (hpos : 0 < lam * G + f) :
    lam * G * (1 - u) = f * u ↔ u = lam * G / (lam * G + f) := by
  rw [eq_div_iff hpos.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 201 and Figure 8.1: "the Beveridge curve in (8.38) lies too close to the
origin if `β ≠ η`". With `R ≤ R*`, at every tightness steady-state unemployment
`λG(R)/(λG(R) + θq)` is at most its value at `R*`; and if `G(R) < G(R*)` then, in
vacancy–unemployment space, at every unemployment rate the curve at `R` has fewer vacancies than
the curve at `R*` (Miao's `jd_beveridge_shift`). -/
theorem destruction_beveridge {μ : Measure ℝ} [IsFiniteMeasure μ] {q : ℝ → ℝ}
    {lam R Rs f u v v' : ℝ} (hlam : 0 < lam) (hf : 0 < f) (hRR : R ≤ Rs)
    (hmono : StrictMonoOn (fun θ ↦ θ * q θ) (Set.Ioi 0)) (hu0 : 0 < u) (hu1 : u < 1)
    (hv : 0 < v) (hv' : 0 < v') :
    lam * jd_G μ R / (lam * jd_G μ R + f) ≤ lam * jd_G μ Rs / (lam * jd_G μ Rs + f) ∧
      (jd_G μ R < jd_G μ Rs → lam * jd_G μ Rs * (1 - u) = v * q (v / u) →
        lam * jd_G μ R * (1 - u) = v' * q (v' / u) → v' < v) := by
  have hG : jd_G μ R ≤ jd_G μ Rs := measureReal_mono (Set.Iic_subset_Iic.mpr hRR)
  have hG0 : 0 ≤ jd_G μ R := measureReal_nonneg
  refine ⟨?_, fun hlt hBC hBC' ↦ ?_⟩
  · have hd1 : 0 < lam * jd_G μ R + f := add_pos_of_nonneg_of_pos (mul_nonneg hlam.le hG0) hf
    have hd2 : 0 < lam * jd_G μ Rs + f :=
      add_pos_of_nonneg_of_pos (mul_nonneg hlam.le (hG0.trans hG)) hf
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith [mul_le_mul_of_nonneg_left hG (mul_nonneg hlam.le hf.le)]
  · exact jd_beveridge_shift hmono hu0 hu1 hv hv' (mul_lt_mul_of_pos_left hlt hlam) hBC hBC'

end Pissarides.Efficiency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.3: search intensity and job advertising

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.3, pp. 190–195.

The planner maximises `∫e^{−rt}((1 − u)p + u[z − σ(s)] − uθpc(a))dt` (8.24) subject to
`u̇ = λ(1 − u) − θq(s, a, θ)u` (8.25), with `q = m(su, av)/v = m(s/θ, a)` (8.26; Chapter 5's
`matching_q`). The book's costate is again minus the costate on `u`.

* `intensity_hamiltonian`, `eq_8_27_8_28`: the Euler conditions (8.27), (8.28) and (8.4) (with
  `c(a)`) are the derivatives of the Hamiltonian in `s`, `a` and `θ`, where
  `η = (s/θ)m₁/m` at `(s/θ, a)` (Chapter 5's (5.7)).
* `eq_8_31_8_32`: `(∂q/∂s)(s/q) = η` and `(∂q/∂a)(a/q) = 1 − η` (Euler's theorem).
* `eq_8_33`: (8.4) with `c(a)` gives `μ = e^{−rt}pc(a)/((1 − η)q)` — not the printed
  `c(a)/((1 − η)q)`; `intensity_printed_8_33`: the printed costate violates (8.4), and with it
  (8.27) does not give (8.34).
* `eq_8_34`, `eq_8_35`: the social conditions for intensity and advertising.
* `intensity_hosios`: given `a`, the social (8.34) and private (8.29) intensity conditions agree
  iff `β = η`.
* `intensity_advertising`: "the choice of job advertising is always efficient": with a strictly
  convex cost the private rule (8.30) and the social rule (8.35) have the same unique solution,
  for every `β`.
* `intensity_identity`, `intensity_max`: "search intensity is never too high": for every
  constant-returns matching function and convex search cost, the equilibrium return to search
  at any `β` is at most its value at the `β = η` equilibrium, and (strictly convex cost) so is
  the equilibrium intensity. The proof is the envelope argument of `rts_envelope` in
  `(s, θ)`, using the joint concavity of `(s, θ) ↦ m(s, aθ)`.

Departures: (8.28) prints `q_a(c, a, θ)` for `q_a(s, a, θ)` and (8.33) drops the factor
`e^{−rt}p` (`docs/corrections.md`). The ambiguous claims about unemployment (p. 193) are not
precise statements and are not formalised.
-/

namespace Pissarides.Efficiency

open Miao.SearchAndMatching Filter Topology

/-- Pissarides, (8.24)–(8.26), p. 191: the planner's Hamiltonian with search intensity `s` and
advertising `a`, in the book's sign convention:
`e^{−rt}[(1 − u)p + u(z − σ(s)) − uθpc(a)] − μ[λ(1 − u) − θq(s, a, θ)u]`. -/
noncomputable def intensity_hamiltonian (MF : DMMatchingFn) (σ c : ℝ → ℝ)
    (r p z lam t u s a θ μ : ℝ) : ℝ :=
  Real.exp (-r * t) * ((1 - u) * p + u * (z - σ s) - u * θ * p * c a) -
    μ * (lam * (1 - u) - θ * SearchIntensity.matching_q MF s a θ * u)

/-- Pissarides, (8.27), (8.28) and (8.4), pp. 191–192: with `m` differentiable at `(s/θ, a)`
(derivative `D`), `σ′(s) = σ_s` and `c′(a) = c′`, the Hamiltonian has
`∂H/∂s = −e^{−rt}σ_s u + μθq_s u` with `q_s = m₁/θ` (8.27),
`∂H/∂a = −e^{−rt}uθpc′ + μθq_a u` with `q_a = m₂` (8.28), and
`∂H/∂θ = −e^{−rt}pc(a)u + μu(1 − η)q` with `η = (s/θ)m₁/m` (the analogue of (8.4)). -/
theorem eq_8_27_8_28 (MF : DMMatchingFn) {σ c : ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {r p z lam t u s a θ μ σs c' : ℝ} (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (s / θ, a)) (hσ : HasDerivAt σ σs s)
    (hc : HasDerivAt c c' a) :
    HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u x a θ μ)
        (-(Real.exp (-r * t) * σs * u) + μ * θ * (D (1, 0) / θ) * u) s ∧
      HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u s x θ μ)
        (-(Real.exp (-r * t) * u * θ * p * c') + μ * θ * D (0, 1) * u) a ∧
      HasDerivAt (fun x ↦ intensity_hamiltonian MF σ c r p z lam t u s a x μ)
        (-(Real.exp (-r * t) * p * c a * u) +
          μ * u * (1 - s / θ * D (1, 0) / MF.M (s / θ) a) *
            SearchIntensity.matching_q MF s a θ) θ := by
  set E := Real.exp (-r * t)
  have hM : 0 < MF.M (s / θ) a := MF.pos _ _ (div_pos hs hθ) ha
  have heul := optimality_euler MF (div_pos hs hθ) ha hD
  rw [optimality_clm_apply] at heul
  refine ⟨?_, ?_, ?_⟩
  · have hpath : HasDerivAt (fun x : ℝ ↦ (x / θ, a)) ((1 / θ, 0) : ℝ × ℝ) s :=
      ((hasDerivAt_id' s).div_const θ).prodMk (hasDerivAt_const s a)
    have hq0 := hD.comp_hasDerivAt s hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF x a θ) (D (1 / θ, 0)) s := hq0
    rw [optimality_clm_apply] at hq
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ x) - u * θ * p * c a)
        (-(u * σs)) s := by
      simpa using ((hσ.const_sub z).const_mul u).const_add ((1 - u) * p) |>.sub_const
        (u * θ * p * c a)
    have h2 : HasDerivAt (fun x ↦ lam * (1 - u) - θ * SearchIntensity.matching_q MF x a θ * u)
        (-(θ * (1 / θ * D (1, 0) + 0 * D (0, 1)) * u)) s := by
      simpa using ((hq.const_mul θ).mul_const u).const_sub (lam * (1 - u))
    have e : -(E * σs * u) + μ * θ * (D (1, 0) / θ) * u =
        E * -(u * σs) - μ * -(θ * (1 / θ * D (1, 0) + 0 * D (0, 1)) * u) := by
      field_simp
      ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)
  · have hpath : HasDerivAt (fun x : ℝ ↦ (s / θ, x)) ((0, 1) : ℝ × ℝ) a :=
      (hasDerivAt_const a (s / θ)).prodMk (hasDerivAt_id' a)
    have hq0 := hD.comp_hasDerivAt a hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s x θ) (D (0, 1)) a := hq0
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ s) - u * θ * p * c x)
        (-(u * θ * p * c')) a := by
      simpa using (hc.const_mul (u * θ * p)).const_sub ((1 - u) * p + u * (z - σ s))
    have h2 : HasDerivAt (fun x ↦ lam * (1 - u) - θ * SearchIntensity.matching_q MF s x θ * u)
        (-(θ * D (0, 1) * u)) a := by
      simpa using ((hq.const_mul θ).mul_const u).const_sub (lam * (1 - u))
    have e : -(E * u * θ * p * c') + μ * θ * D (0, 1) * u =
        E * -(u * θ * p * c') - μ * -(θ * D (0, 1) * u) := by ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)
  · have hpath : HasDerivAt (fun x : ℝ ↦ (s / x, a)) ((-(s / θ ^ 2), 0) : ℝ × ℝ) θ := by
      have h := (hasDerivAt_inv hθ.ne').const_mul s
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const θ a)
      convert h using 1
      · funext x; simp [div_eq_mul_inv]
      · ring
    have hq0 := hD.comp_hasDerivAt θ hpath
    have hq : HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s a x) (D (-(s / θ ^ 2), 0)) θ :=
      hq0
    rw [optimality_clm_apply] at hq
    have hθq := (hasDerivAt_id' θ).mul hq
    have h1 : HasDerivAt (fun x ↦ (1 - u) * p + u * (z - σ s) - u * x * p * c a)
        (-(u * 1 * p * c a)) θ := by
      simpa using ((((hasDerivAt_id' θ).const_mul u).mul_const p).mul_const (c a)).const_sub
        ((1 - u) * p + u * (z - σ s))
    have h2 : HasDerivAt
        (fun x ↦ lam * (1 - u) - x * SearchIntensity.matching_q MF s a x * u)
        (-((1 * SearchIntensity.matching_q MF s a θ +
          θ * (-(s / θ ^ 2) * D (1, 0) + 0 * D (0, 1))) * u)) θ :=
      (hθq.mul_const u).const_sub (lam * (1 - u))
    have hqdef : SearchIntensity.matching_q MF s a θ = MF.M (s / θ) a := rfl
    have e : -(E * p * c a * u) + μ * u * (1 - s / θ * D (1, 0) / MF.M (s / θ) a) *
        SearchIntensity.matching_q MF s a θ =
        E * -(u * 1 * p * c a) - μ * -((1 * SearchIntensity.matching_q MF s a θ +
          θ * (-(s / θ ^ 2) * D (1, 0) + 0 * D (0, 1))) * u) := by
      rw [hqdef]
      field_simp
      ring
    rw [e]
    exact (h1.const_mul E).sub (h2.const_mul μ)

/-- Pissarides, (8.31)–(8.32), p. 192: "we note from (8.26) that" the elasticities of
`q(s, a, θ) = m(s/θ, a)` are `(∂q/∂s)(s/q) = η` and `(∂q/∂a)(a/q) = 1 − η`, where
`η = (s/θ)m₁/m` at `(s/θ, a)` (Euler's theorem for the constant-returns `m`). -/
theorem eq_8_31_8_32 (MF : DMMatchingFn) {D : ℝ × ℝ →L[ℝ] ℝ} {s a θ : ℝ} (hs : 0 < s)
    (ha : 0 < a) (hθ : 0 < θ) (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (s / θ, a)) :
    let q := SearchIntensity.matching_q MF s a θ
    let η := s / θ * D (1, 0) / MF.M (s / θ) a
    HasDerivAt (fun x ↦ SearchIntensity.matching_q MF x a θ) (D (1, 0) / θ) s ∧
      D (1, 0) / θ * s / q = η ∧
      HasDerivAt (fun x ↦ SearchIntensity.matching_q MF s x θ) (D (0, 1)) a ∧
      D (0, 1) * a / q = 1 - η := by
  intro q η
  have hM : 0 < MF.M (s / θ) a := MF.pos _ _ (div_pos hs hθ) ha
  have hqdef : q = MF.M (s / θ) a := rfl
  have heul := optimality_euler MF (div_pos hs hθ) ha hD
  rw [optimality_clm_apply] at heul
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpath : HasDerivAt (fun x : ℝ ↦ (x / θ, a)) ((1 / θ, 0) : ℝ × ℝ) s :=
      ((hasDerivAt_id' s).div_const θ).prodMk (hasDerivAt_const s a)
    have h := hD.comp_hasDerivAt s hpath
    rw [optimality_clm_apply] at h
    have e : D (1, 0) / θ = 1 / θ * D (1, 0) + 0 * D (0, 1) := by ring
    rw [e]
    exact h
  · simp only [η, hqdef]
    ring
  · have h := hD.comp_hasDerivAt a ((hasDerivAt_const a (s / θ)).prodMk (hasDerivAt_id' a))
    exact h
  · simp only [η, hqdef]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hM.ne']
    linarith

/-- Pissarides, (8.33), p. 192 (corrected): "(8.4) with `c(a)` replacing `c` implies"
`μ = e^{−rt}pc(a)/((1 − η)q)` (for `u, q > 0`, `η < 1`). The book prints `c(a)/((1 − η)q)`. -/
theorem eq_8_33 {E p ca u q η μ : ℝ} (hu : 0 < u) (hq : 0 < q) (hη : η < 1)
    (h84 : -(E * p * ca * u) + μ * u * (1 - η) * q = 0) :
    μ = E * p * ca / ((1 - η) * q) := by
  have h1η : 0 < 1 - η := by linarith
  rw [eq_div_iff (by positivity)]
  have h0 : u * (μ * ((1 - η) * q) - E * p * ca) = 0 := by linear_combination h84
  linarith [(mul_eq_zero.mp h0).resolve_left hu.ne']

/-- Pissarides, (8.33)–(8.34), p. 192: the printed costate `μ = c(a)/((1 − η)q)` is wrong. At
`t = 0` (`e^{−rt} = 1`), `p = 2`, `c(a) = 1`, `η = 1/2`, `q = 1`, `u = θ = s = 1` it violates
(8.4), and with `q_s = ηq/s` (8.31) the condition (8.27) then gives `σ_s = 1`, at which (8.34),
`−sσ_s + η/(1 − η)pc(a)θ = 0`, fails. -/
theorem intensity_printed_8_33 :
    let E : ℝ := Real.exp (-0 * 0)
    let p : ℝ := 2
    let ca : ℝ := 1
    let η : ℝ := 1 / 2
    let q : ℝ := 1
    let u : ℝ := 1
    let θ : ℝ := 1
    let s : ℝ := 1
    let μ : ℝ := ca / ((1 - η) * q)
    let σs : ℝ := 1
    (-(E * p * ca * u) + μ * u * (1 - η) * q ≠ 0) ∧
      -(E * σs * u) + μ * θ * (η * q / s) * u = 0 ∧
      -(s * σs) + η / (1 - η) * p * ca * θ ≠ 0 := by
  intro E p ca η q u θ s μ σs
  have hE : E = 1 := by simp [E]
  simp only [hE, p, ca, η, q, u, θ, s, μ, σs]
  norm_num

/-- Pissarides, (8.34), p. 192: substituting (8.31) and the (corrected) costate (8.33) into
(8.27) gives the social condition for search intensity, `−sσ_s + η/(1 − η)pc(a)θ = 0`. -/
theorem eq_8_34 {E p ca u q η μ σs qs s θ : ℝ} (hE : 0 < E) (hu : 0 < u) (hq : 0 < q)
    (hs : 0 < s) (hη : η < 1) (hμ : μ = E * p * ca / ((1 - η) * q))
    (h827 : -(E * σs * u) + μ * θ * qs * u = 0) (h831 : qs * s / q = η) :
    -(s * σs) + η / (1 - η) * p * ca * θ = 0 := by
  have h1η : 0 < 1 - η := by linarith
  have hqs : qs = η * q / s := by rw [← h831]; field_simp
  rw [hμ, hqs] at h827
  field_simp at h827 ⊢
  have h0 : E * u * (η * p * ca * θ - s * σs * (1 - η)) = 0 := by linear_combination h827
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h (mul_pos hE hu).ne'
  · linarith

/-- Pissarides, (8.35), p. 192: substituting (8.32) and the costate (8.33) into (8.28) gives the
social condition for advertising, `c′(a)a/c(a) = 1`. -/
theorem eq_8_35 {E p ca c' u q η μ qa a θ : ℝ} (hE : 0 < E) (hp : 0 < p) (hu : 0 < u)
    (hq : 0 < q) (ha : 0 < a) (hθ : 0 < θ) (hca : 0 < ca) (hη : η < 1)
    (hμ : μ = E * p * ca / ((1 - η) * q))
    (h828 : -(E * u * θ * p * c') + μ * θ * qa * u = 0) (h832 : qa * a / q = 1 - η) :
    c' * a / ca = 1 := by
  have h1η : 0 < 1 - η := by linarith
  have hqa : qa = (1 - η) * q / a := by rw [← h832]; field_simp
  rw [hμ, hqa] at h828
  field_simp at h828
  rw [div_eq_one_iff_eq hca.ne']
  have h0 : E * u * θ * p * (ca - c' * a) = 0 := by linear_combination h828
  have hne : E * u * θ * p ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h0).resolve_left hne]

/-- Pissarides, p. 192: "Comparison with the private condition (8.29) shows that given `a`, the
condition that equalizes the social and private equilibrium is again (8.7)": if `(s, θ)`
satisfies the social condition (8.34), then it satisfies the private condition (8.29)
(Chapter 5's `equilibrium_sc`) iff `β = η` (for `pc(a)θ > 0`, `β, η < 1`). -/
theorem intensity_hosios {σs : ℝ → ℝ} {β η p ca s θ : ℝ} (hp : 0 < p) (hca : 0 < ca)
    (hθ : 0 < θ) (hβ1 : β < 1) (hη1 : η < 1)
    (h834 : -(s * σs s) + η / (1 - η) * p * ca * θ = 0) :
    SearchIntensity.equilibrium_sc σs β p ca s θ ↔ β = η := by
  unfold SearchIntensity.equilibrium_sc
  constructor
  · intro h
    have heq : β / (1 - β) * (p * ca * θ) = η / (1 - η) * (p * ca * θ) := by
      linear_combination -h - h834
    have hk := mul_right_cancel₀ (by positivity : p * ca * θ ≠ 0) heq
    have h1 : 0 < 1 - β := by linarith
    have h2 : 0 < 1 - η := by linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hk
    linarith
  · rintro rfl
    linarith

/-- Pissarides, pp. 192–193: "The choice of job advertising is always efficient, regardless of
the relation between `β` and `η`": with a strictly convex advertising cost, the private
advertising `a` (Chapter 5's (5.22)/(8.30)) and the planner's `a*` (8.35) coincide, at every
labour share. -/
theorem intensity_advertising {c c' : ℝ → ℝ} (hc : StrictConvexOn ℝ (Set.Ioi 0) c)
    (hd : ∀ x, 0 < x → HasDerivAt c (c' x) x) {a as : ℝ} (ha : 0 < a) (has : 0 < as)
    (hca : 0 < c a) (hcas : 0 < c as) (h830 : c' a * a / c a = 1)
    (h835 : c' as * as / c as = 1) : a = as := by
  rw [div_eq_one_iff_eq hca.ne'] at h830
  rw [div_eq_one_iff_eq hcas.ne'] at h835
  exact SearchIntensity.choice_adv_unique hc hd ha has h830 h835

/-- Pissarides, (8.29) and (8.11), p. 193 (with `z` replaced by `z − σ(s)`): on the equilibrium
block (5.28)–(5.29), the return to search `rU = z − σ(s) + β/(1 − β)pc(a)θ` satisfies
`(r + λ)rU = (r + λ)(z − σ(s)) + m(s, aθ)(p − rU) − (r + λ)pc(a)θ`. -/
theorem intensity_identity (MF : DMMatchingFn) {σ : ℝ → ℝ} {r lam β p z c a s θ : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hθ : 0 < θ) (hβ1 : β < 1)
    (hjc : SearchIntensity.equilibrium_jc σ β p z c r lam (SearchIntensity.matching_q MF s a θ)
      s θ) :
    (r + lam) * (z - σ s + β / (1 - β) * p * c * θ) = (r + lam) * (z - σ s) +
      MF.M s (a * θ) * (p - (z - σ s + β / (1 - β) * p * c * θ)) - (r + lam) * (p * c) * θ := by
  have h1 : 0 < 1 - β := by linarith
  have hq : 0 < SearchIntensity.matching_q MF s a θ := MF.pos _ _ (div_pos hs hθ) ha
  have h56 := SearchIntensity.eq_5_6 MF hs ha hθ
  unfold SearchIntensity.matching_qw at h56
  rw [h56]
  unfold SearchIntensity.equilibrium_jc at hjc
  generalize SearchIntensity.matching_q MF s a θ = q at *
  field_simp at hjc ⊢
  linear_combination (-θ) * hjc

/-- Pissarides, p. 193: "in equilibrium search intensity is never too high". Let `m` be any
constant-returns matching function, differentiable at `(s*, aθ*)` with derivative `D`, and
`η = s*m₁/m(s*, aθ*)` (Chapter 5's (5.7)); let the search cost `σ` be convex with derivative
`σ_s`. If `(s*, θ*)` is the equilibrium (5.28)–(5.29) at `β = η` and `(s, θ)` the equilibrium at
any `β < 1` (same advertising `a`), then `rU(β) ≤ rU(η)`, and if `σ_s` is strictly increasing,
`s ≤ s*`. -/
theorem intensity_max (MF : DMMatchingFn) {σ σs : ℝ → ℝ} {D : ℝ × ℝ →L[ℝ] ℝ}
    {r lam β p z c a s θ ss θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (ha : 0 < a)
    (hs : 0 < s) (hθ : 0 < θ) (hss : 0 < ss) (hθs : 0 < θs) (hβ1 : β < 1)
    (hσ : ConvexOn ℝ (Set.Ioi 0) σ) (hσd : ∀ x, 0 < x → HasDerivAt σ (σs x) x)
    (hD : HasFDerivAt (fun w : ℝ × ℝ ↦ MF.M w.1 w.2) D (ss, a * θs))
    (hη1 : ss * D (1, 0) / MF.M ss (a * θs) < 1)
    (hsc : SearchIntensity.equilibrium_sc σs β p c s θ)
    (hjc : SearchIntensity.equilibrium_jc σ β p z c r lam (SearchIntensity.matching_q MF s a θ)
      s θ)
    (hscs : SearchIntensity.equilibrium_sc σs (ss * D (1, 0) / MF.M ss (a * θs)) p c ss θs)
    (hjcs : SearchIntensity.equilibrium_jc σ (ss * D (1, 0) / MF.M ss (a * θs)) p z c r lam
      (SearchIntensity.matching_q MF ss a θs) ss θs) :
    z - σ s + β / (1 - β) * p * c * θ ≤
        z - σ ss + (ss * D (1, 0) / MF.M ss (a * θs)) /
          (1 - ss * D (1, 0) / MF.M ss (a * θs)) * p * c * θs ∧
      (StrictMonoOn σs (Set.Ioi 0) → s ≤ ss) := by
  set η := ss * D (1, 0) / MF.M ss (a * θs) with hηdef
  set K := r + lam with hK
  set y := z - σ s + β / (1 - β) * p * c * θ with hy
  set ys := z - σ ss + η / (1 - η) * p * c * θs with hys
  have haθs : 0 < a * θs := mul_pos ha hθs
  have hMs : 0 < MF.M ss (a * θs) := MF.pos _ _ hss haθs
  have h1η : 0 < 1 - η := by linarith
  have heul := optimality_euler MF hss haθs hD
  rw [optimality_clm_apply] at heul
  have hid := intensity_identity MF hs ha hθ hβ1 hjc
  have hids := intensity_identity MF hss ha hθs hη1 hjcs
  rw [← hy] at hid
  rw [← hys] at hids
  -- the first-order conditions at the efficient point
  have hD10 : D (1, 0) * ss = η * MF.M ss (a * θs) := by
    simp only [hηdef]; field_simp
  have hD01 : D (0, 1) * (a * θs) = (1 - η) * MF.M ss (a * θs) := by linarith
  have hX : K * (η / (1 - η) * p * c * θs) = MF.M ss (a * θs) * (p - ys) - K * (p * c) * θs := by
    linear_combination hids - K * hys
  have hX2 : K * (η * (p * c * θs)) =
      (1 - η) * (MF.M ss (a * θs) * (p - ys) - K * (p * c) * θs) := by
    rw [← hX]; field_simp
  have hjc' : (1 - η) * (p - ys) * MF.M ss (a * θs) = K * (p * c) * θs := by
    linear_combination (-1 : ℝ) * hX2
  have hpy : 0 < p - ys := by
    have h0 : 0 < (1 - η) * (p - ys) * MF.M ss (a * θs) := by rw [hjc']; positivity
    have h01 : 0 < (1 - η) * MF.M ss (a * θs) := mul_pos h1η hMs
    nlinarith
  have hfocθ : D (0, 1) * a * (p - ys) = K * (p * c) := by
    have : D (0, 1) * a * (p - ys) * θs = K * (p * c) * θs := by
      linear_combination (p - ys) * hD01 + hjc'
    exact mul_right_cancel₀ hθs.ne' this
  have hfocs : D (1, 0) * (p - ys) = K * σs ss := by
    unfold SearchIntensity.equilibrium_sc at hscs
    have hscs' : ss * σs ss * (1 - η) = η * (p * c * θs) := by rw [hscs]; field_simp
    have e1 : (1 - η) * ss * (D (1, 0) * (p - ys) - K * σs ss) = 0 := by
      linear_combination (1 - η) * (p - ys) * hD10 + η * hjc' - K * hscs'
    have e2 := (mul_eq_zero.mp e1).resolve_left (mul_pos h1η hss).ne'
    linarith
  -- the envelope argument in `(s, θ)`
  set hh : ℝ → ℝ × ℝ → ℝ := fun b w ↦
    K * (z - σ w.1) + MF.M w.1 (a * w.2) * (p - b) - K * (p * c) * w.2 with hhdef
  have hk : StrictMono fun b : ℝ ↦ K * b := fun b b' hb ↦ mul_lt_mul_of_pos_left hb hrl
  have hM : 0 < MF.M s (a * θ) := MF.pos _ _ hs (mul_pos ha hθ)
  have hanti : ∀ b b' : ℝ, b ≤ b' → hh b' (s, θ) ≤ hh b (s, θ) := by
    intro b b' hb
    simp only [hhdef]
    nlinarith
  have hmax : hh ys (s, θ) ≤ hh ys (ss, θs) := by
    simp only [hhdef]
    have hsup := optimality_support MF.concave (a := (ss, a * θs)) (b := (s, a * θ))
      ⟨hss, haθs⟩ ⟨hs, mul_pos ha hθ⟩ hD
    have e : ((s, a * θ) : ℝ × ℝ) - (ss, a * θs) = (s - ss, a * (θ - θs)) := by
      ext <;> simp; ring
    rw [e, optimality_clm_apply] at hsup
    have htan := SearchIntensity.choice_tangent hσ hss hs (hσd ss hss)
    have h1 := mul_le_mul_of_nonneg_right hsup hpy.le
    have h2 := mul_le_mul_of_nonneg_left htan hrl.le
    have f1 := congrArg (· * (s - ss)) hfocs
    have f2 := congrArg (· * (θ - θs)) hfocθ
    linarith
  have heq : K * y = hh y (s, θ) := by simp only [hhdef]; linarith
  have hstar : K * ys = hh ys (ss, θs) := by simp only [hhdef]; linarith
  obtain ⟨hyle, -⟩ := rts_envelope hk hanti hmax hstar heq
  refine ⟨hyle, fun hmono ↦ ?_⟩
  by_contra hlt'
  have hlt := not_le.mp hlt'
  unfold SearchIntensity.equilibrium_sc at hsc hscs
  have hσlt := hmono hss hs hlt
  have htan := SearchIntensity.choice_tangent hσ hs hss (hσd s hs)
  have hy' : y = z - σ s + s * σs s := by rw [hy, hsc]
  have hys' : ys = z - σ ss + ss * σs ss := by rw [hys, hscs]
  have hprod := mul_pos hss (sub_pos.mpr hσlt)
  have : ys < y := by
    rw [hy', hys']
    linarith
  linarith

end Pissarides.Efficiency

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §8.4 and §8.6: job acceptance, and the single internalising rule

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §8.4, pp. 195–196, and §8.6,
pp. 197–201.

With stochastic job matchings (Chapter 6) the hiring standard is `α_r = z/p + β/(1 − β)cθ`
(8.36; Chapter 6's `equilibrium_RP`), and the job creation condition is
`(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)` (Chapter 6's `equilibrium_H` = 0).

* `eq_8_36_8_37`: `pα_r = z + β/(1 − β)pcθ = rU` (8.36)–(8.37).
* `acceptance_identity`: on the equilibrium block, `y = pα_r = rU` solves
  `(r + λ)(y − z) = pθq(θ)Φ(y/p) − (r + λ)pcθ` with `Φ(a) = ∫(α − a)⁺dG`.
* `acceptance_max`: for every constant-returns matching function, `α_r(β) ≤ α_r*` and
  `rU(β) ≤ rU*`, where `*` is the equilibrium at `β = η(θ*)`: "the reservation productivity for
  the social problem always exceeds the decentralized value" — there is too much job
  acceptance; `acceptance_max_cd`: strictly for `β ≠ η` under Cobb–Douglas matching.
* `questions_ratio` (§8.6, p. 198): with constant returns and multiplicative intensities, the
  meeting rates per efficiency unit of both sides depend only on `av/su`.

Departures: the planner's problem with stochastic matchings is not written down in the book
(p. 195, "it is straightforward to show"); the efficient benchmark here is the `β = η`
equilibrium, which the book identifies as the social optimum. p. 195 refers to "the job
destruction model of section 8.3", which is §8.2; p. 199 prints `av/cu` (twice) for `av/su`
(`docs/corrections.md`).
-/

namespace Pissarides.Efficiency

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (8.36)–(8.37), p. 195: "by the Nash sharing rules, and as (8.11) shows, the
right-hand side of (8.36) is the reservation wage of unemployed workers, `rU`": with
`α_r = z/p + β/(1 − β)cθ` (Chapter 6's (6.33)), `pα_r = z + β/(1 − β)pcθ` (`p ≠ 0`). -/
theorem eq_8_36_8_37 {β p c z θ : ℝ} (hp : p ≠ 0) :
    p * StochasticMatchings.equilibrium_RP β c (z / p) θ = z + β / (1 - β) * p * c * θ := by
  unfold StochasticMatchings.equilibrium_RP
  field_simp

/-- Pissarides, (8.36)–(8.37) with (6.34), p. 195: on the equilibrium block (`H(θ) = 0` with
`α_r = RP(θ)`), the return to search `y = pα_r` satisfies
`(r + λ)(y − z) = pθq(θ)Φ(y/p) − (r + λ)pcθ`. -/
theorem acceptance_identity {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z θ : ℝ} (hp : 0 < p)
    (hq : 0 < q θ) (hβ1 : β < 1)
    (hH : StochasticMatchings.equilibrium_H μ q r lam β c (z / p) θ = 0) :
    (r + lam) * (p * StochasticMatchings.equilibrium_RP β c (z / p) θ - z) =
      p * (θ * q θ) * jd_Phi μ (p * StochasticMatchings.equilibrium_RP β c (z / p) θ / p) -
        (r + lam) * (p * c) * θ := by
  have h1 : 0 < 1 - β := by linarith
  rw [mul_div_cancel_left₀ _ hp.ne', eq_8_36_8_37 hp.ne']
  unfold StochasticMatchings.equilibrium_H at hH
  have hΦ : jd_Phi μ (StochasticMatchings.equilibrium_RP β c (z / p) θ) =
      (r + lam) * c / (q θ * (1 - β)) := by
    rw [eq_div_iff (mul_pos hq h1).ne']
    have h2 : (1 - β) * jd_Phi μ (StochasticMatchings.equilibrium_RP β c (z / p) θ) =
        (r + lam) * c / q θ := by linarith
    rw [eq_div_iff hq.ne'] at h2
    linarith
  rw [hΦ]
  field_simp
  ring

/-- Pissarides, p. 195, the core comparison: let `F(x) = xq(x)` lie below its tangent at `θ*`
with slope `F′ = q(θ*)(1 − η)`, `θ*` solve Chapter 6's job creation condition at `β = η` and
`θ` solve it at `β < 1`. Then the hiring standard and the return to search satisfy
`α_r(β) ≤ α_r(η)`, and equality forces equality in the tangent inequality. -/
theorem acceptance_core {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {q F : ℝ → ℝ} {r lam β η p c z θ θs F' : ℝ}
    (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs)
    (hq : ∀ x > 0, 0 < q x) (hβ1 : β < 1) (hη1 : η < 1) (hF : ∀ x > 0, F x = x * q x)
    (hF' : F' = q θs * (1 - η)) (htan : F θ ≤ F θs + F' * (θ - θs))
    (hH : StochasticMatchings.equilibrium_H μ q r lam β c (z / p) θ = 0)
    (hHs : StochasticMatchings.equilibrium_H μ q r lam η c (z / p) θs = 0) :
    StochasticMatchings.equilibrium_RP β c (z / p) θ ≤
        StochasticMatchings.equilibrium_RP η c (z / p) θs ∧
      (StochasticMatchings.equilibrium_RP β c (z / p) θ =
          StochasticMatchings.equilibrium_RP η c (z / p) θs →
        F θ = F θs + F' * (θ - θs)) := by
  set α := StochasticMatchings.equilibrium_RP β c (z / p) θ with hα
  set αs := StochasticMatchings.equilibrium_RP η c (z / p) θs with hαs
  have hid := acceptance_identity hp (hq θ hθ) hβ1 hH
  have hids := acceptance_identity hp (hq θs hθs) hη1 hHs
  rw [← hα] at hid
  rw [← hαs] at hids
  rw [← hF θ hθ] at hid
  rw [← hF θs hθs] at hids
  have hpd : ∀ w, p * w / p = w := fun w ↦ by field_simp
  -- the first-order condition `pF′Φ(α*) = (r + λ)pc` and `Φ(α*) > 0`
  have hΦs : (1 - η) * jd_Phi μ αs = (r + lam) * c / q θs := by
    unfold StochasticMatchings.equilibrium_H at hHs
    linarith
  have hfoc : p * F' * jd_Phi μ αs = (r + lam) * (p * c) := by
    rw [hF']
    have hqs := hq θs hθs
    field_simp at hΦs
    linear_combination p * hΦs
  have hΦpos : 0 < jd_Phi μ αs := by
    have h0 : 0 < (1 - η) * jd_Phi μ αs := by rw [hΦs]; have := hq θs hθs; positivity
    exact pos_of_mul_pos_right h0 (by linarith)
  set hh : ℝ → ℝ → ℝ := fun b x ↦ p * F x * jd_Phi μ (b / p) - (r + lam) * (p * c) * x
    with hhdef
  have hk : StrictMono fun b : ℝ ↦ (r + lam) * (b - z) := fun b b' hb ↦ by
    simp only
    nlinarith
  have hFθ : 0 < F θ := by rw [hF θ hθ]; exact mul_pos hθ (hq θ hθ)
  have hanti : ∀ b b' : ℝ, b ≤ b' → hh b' θ ≤ hh b θ := by
    intro b b' hb
    simp only [hhdef]
    have h1 := jd_Phi_antitone hint (div_le_div_of_nonneg_right hb hp.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hp hFθ).le
    linarith
  have hmax : hh (p * αs) θ ≤ hh (p * αs) θs := by
    simp only [hhdef, hpd]
    have h1 := mul_le_mul_of_nonneg_right htan (mul_pos hp hΦpos).le
    nlinarith
  have heq : (r + lam) * (p * α - z) = hh (p * α) θ := by simp only [hhdef]; linarith
  have hstar : (r + lam) * (p * αs - z) = hh (p * αs) θs := by simp only [hhdef]; linarith
  obtain ⟨h1, h2⟩ := rts_envelope hk hanti hmax hstar heq
  refine ⟨le_of_mul_le_mul_left h1 hp, fun he ↦ ?_⟩
  have h3 := h2 (by rw [he])
  simp only [hhdef, hpd] at h3
  have hm : (F θ - (F θs + F' * (θ - θs))) * (p * jd_Phi μ αs) = 0 := by
    linear_combination h3 - (θ - θs) * hfoc
  rcases mul_eq_zero.mp hm with h | h
  · linarith
  · exact absurd h (mul_pos hp hΦpos).ne'

/-- Pissarides, pp. 195–196: "the reservation productivity for the social problem always
exceeds the decentralized value ... In decentralized equilibrium there is generally too much
job acceptance": for every constant-returns matching function (with `q` differentiable at the
efficient `θ*`, `η* = η(θ*) < 1`), `α_r(β) ≤ α_r(η*)`, hence `rU(β) = pα_r(β) ≤ rU*`. -/
theorem acceptance_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) (MF : DMMatchingFn) {r lam β p c z θ θs q' : ℝ}
    (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hθs : 0 < θs) (hβ1 : β < 1)
    (hη1 : dm_xi MF θs < 1) (hq' : HasDerivAt (dm_q MF) q' θs)
    (hH : StochasticMatchings.equilibrium_H μ (dm_q MF) r lam β c (z / p) θ = 0)
    (hHs : StochasticMatchings.equilibrium_H μ (dm_q MF) r lam (dm_xi MF θs) c (z / p) θs = 0) :
    StochasticMatchings.equilibrium_RP β c (z / p) θ ≤
        StochasticMatchings.equilibrium_RP (dm_xi MF θs) c (z / p) θs ∧
      z + β / (1 - β) * p * c * θ ≤ z + dm_xi MF θs / (1 - dm_xi MF θs) * p * c * θs := by
  have h := (acceptance_core hint hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1
    (fun x hx ↦ (dm_jobFinding MF hx).symm) rfl (rts_tangent MF hθ hθs hq') hH hHs).1
  refine ⟨h, ?_⟩
  rw [← eq_8_36_8_37 hp.ne', ← eq_8_36_8_37 hp.ne']
  exact mul_le_mul_of_nonneg_left h hp.le

/-- Pissarides, p. 196, strictly under Cobb–Douglas matching `m = m₀u^ηv^{1−η}`: if `β ≠ η`
then `α_r(β) < α_r(η)` — strictly too much job acceptance. -/
theorem acceptance_max_cd {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s ↦ s) μ) {m₀ η : ℝ} (hm : 0 < m₀) (hη0 : 0 < η) (hη1 : η < 1)
    {r lam β p c z θ θs : ℝ} (hrl : 0 < r + lam) (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hθs : 0 < θs) (hβ1 : β < 1) (hne : β ≠ η)
    (hH : StochasticMatchings.equilibrium_H μ (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam β c
      (z / p) θ = 0)
    (hHs : StochasticMatchings.equilibrium_H μ (dm_q (dm_cdMatching m₀ η hm hη0 hη1)) r lam η c
      (z / p) θs = 0) :
    StochasticMatchings.equilibrium_RP β c (z / p) θ <
      StochasticMatchings.equilibrium_RP η c (z / p) θs := by
  set MF := dm_cdMatching m₀ η hm hη0 hη1
  have htan : MF.M 1 θ ≤ MF.M 1 θs + dm_q MF θs * (1 - η) * (θ - θs) := by
    by_cases he : θ = θs
    · rw [he]; simp
    · exact (rts_tangent_cd hm hη0 hη1 hθ hθs he).le
  obtain ⟨h1, h2⟩ := acceptance_core hint hrl hp hc hθ hθs (fun x hx ↦ dm_q_pos MF hx) hβ1 hη1
    (fun x hx ↦ (dm_jobFinding MF hx).symm) rfl htan hH hHs
  refine lt_of_le_of_ne h1 fun he ↦ hne ?_
  have hθe : θ = θs := by
    by_contra hθne
    have := rts_tangent_cd hm hη0 hη1 hθ hθs hθne
    linarith [h2 he]
  subst hθe
  unfold StochasticMatchings.equilibrium_RP at he
  have hk : β / (1 - β) * (c * θ) = η / (1 - η) * (c * θ) := by linear_combination he
  have := mul_right_cancel₀ (mul_pos hc hθ).ne' hk
  have h1β : 0 < 1 - β := by linarith
  have h1η : 0 < 1 - η := by linarith
  rw [div_eq_div_iff h1β.ne' h1η.ne'] at this
  linarith

/-- Pissarides, §8.6, p. 198: "the externalities arise because the rate at which each agent
meets agents from the other side depends on the ratio `av/su`": with constant returns, the
meeting rate per efficiency unit of search, `m(su, av)/(su)`, and per efficiency unit of
advertising, `m(su, av)/(av)`, are `m(1, av/su)` and `m(su/av, 1)`, functions of `av/su`
alone. -/
theorem questions_ratio (MF : DMMatchingFn) {s u a v : ℝ} (hs : 0 < s) (hu : 0 < u)
    (ha : 0 < a) (hv : 0 < v) :
    MF.M (s * u) (a * v) / (s * u) = MF.M 1 (a * v / (s * u)) ∧
      MF.M (s * u) (a * v) / (a * v) = MF.M ((a * v / (s * u))⁻¹) 1 := by
  have hX : 0 < s * u := mul_pos hs hu
  have hY : 0 < a * v := mul_pos ha hv
  refine ⟨SearchIntensity.matching_M_div MF hX hY, ?_⟩
  have h := MF.homog (a * v) ((a * v / (s * u))⁻¹) 1 hY (by positivity) one_pos
  have e : a * v * (a * v / (s * u))⁻¹ = s * u := by field_simp
  rw [e, mul_one] at h
  rw [h]
  field_simp

end Pissarides.Efficiency

set_option linter.style.longLine false
#print axioms Pissarides.Efficiency.planner_hamiltonian
#print axioms Pissarides.Efficiency.eq_8_3_8_4
#print axioms Pissarides.Efficiency.eq_8_5
#print axioms Pissarides.Efficiency.planner_costate
#print axioms Pissarides.Efficiency.eq_8_7
#print axioms Pissarides.Efficiency.eq_8_8
#print axioms Pissarides.Efficiency.planner_eta_elasticity
#print axioms Pissarides.Efficiency.planner_unemployment
#print axioms Pissarides.Efficiency.planner_duration_elasticities
#print axioms Pissarides.Efficiency.eq_8_9_8_10
#print axioms Pissarides.Efficiency.planner_firm_integrand
#print axioms Pissarides.Efficiency.optimality_support
#print axioms Pissarides.Efficiency.optimality_clm_apply
#print axioms Pissarides.Efficiency.optimality_euler
#print axioms Pissarides.Efficiency.optimality_partials_pos
#print axioms Pissarides.Efficiency.optimality_cd_hasFDerivAt
#print axioms Pissarides.Efficiency.optimality_mangasarian
#print axioms Pissarides.Efficiency.optimality_book_coordinates
#print axioms Pissarides.Efficiency.optimality_steady_state
#print axioms Pissarides.Efficiency.rts_envelope
#print axioms Pissarides.Efficiency.rts_identity
#print axioms Pissarides.Efficiency.rts_planner_foc
#print axioms Pissarides.Efficiency.rts_concave_v
#print axioms Pissarides.Efficiency.rts_tangent
#print axioms Pissarides.Efficiency.rts_tangent_cd
#print axioms Pissarides.Efficiency.rts_core
#print axioms Pissarides.Efficiency.rts_max
#print axioms Pissarides.Efficiency.rts_max_cd
#print axioms Pissarides.Efficiency.rts_foc
#print axioms Pissarides.Efficiency.rts_participation
#print axioms Pissarides.Efficiency.rts_participation_cd
#print axioms Pissarides.Efficiency.destruction_hamiltonian
#print axioms Pissarides.Efficiency.eq_8_17_8_20
#print axioms Pissarides.Efficiency.destruction_leibniz
#print axioms Pissarides.Efficiency.destruction_option_identity
#print axioms Pissarides.Efficiency.eq_8_21_8_22
#print axioms Pissarides.Efficiency.destruction_hosios
#print axioms Pissarides.Efficiency.eq_8_23
#print axioms Pissarides.Efficiency.destruction_lhs_hasDerivAt
#print axioms Pissarides.Efficiency.destruction_lhs_strictMono
#print axioms Pissarides.Efficiency.destruction_max
#print axioms Pissarides.Efficiency.destruction_max_mf
#print axioms Pissarides.Efficiency.destruction_max_cd
#print axioms Pissarides.Efficiency.eq_8_38
#print axioms Pissarides.Efficiency.destruction_beveridge
#print axioms Pissarides.Efficiency.intensity_hamiltonian
#print axioms Pissarides.Efficiency.eq_8_27_8_28
#print axioms Pissarides.Efficiency.eq_8_31_8_32
#print axioms Pissarides.Efficiency.eq_8_33
#print axioms Pissarides.Efficiency.intensity_printed_8_33
#print axioms Pissarides.Efficiency.eq_8_34
#print axioms Pissarides.Efficiency.eq_8_35
#print axioms Pissarides.Efficiency.intensity_hosios
#print axioms Pissarides.Efficiency.intensity_advertising
#print axioms Pissarides.Efficiency.intensity_identity
#print axioms Pissarides.Efficiency.intensity_max
#print axioms Pissarides.Efficiency.eq_8_36_8_37
#print axioms Pissarides.Efficiency.acceptance_identity
#print axioms Pissarides.Efficiency.acceptance_core
#print axioms Pissarides.Efficiency.acceptance_max
#print axioms Pissarides.Efficiency.acceptance_max_cd
#print axioms Pissarides.Efficiency.questions_ratio
