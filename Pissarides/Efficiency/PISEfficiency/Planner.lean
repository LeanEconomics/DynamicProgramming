/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Statics
import LSSearchMatchingLotteries.Matching
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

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
