/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Distribution
import PISLaborMarket.Matching

/-!
# §2.1: job flows, the unemployment equation and the Beveridge curve

Pissarides, §2.1, pp. 39–40, and §2.3, pp. 46–48. Jobs are hit by shocks at rate `λ` and
destroyed when the new productivity is below `R`, so the job destruction flow is
`λG(R)(1 − u)`; the job creation flow is `θq(θ)u`.

* `eq_2_2_solution`, `eq_2_2_unique`, `eq_2_2_converges`: with `R` and `θ` constant the
  unemployment equation `u̇ = λG(R)(1 − u) − θq(θ)u` (2.2) is a linear ODE with solutions
  `u(t) = u* + (u(0) − u*)e^{−(λG(R) + θq(θ))t}`, which converge to `u*` (Chapter 1's
  `eq_1_3_*` with separation rate `λG(R)`, through AKMM `ContinuousTime`).
* `eq_2_3`: the steady state of (2.2) is the Beveridge curve `u = λG(R)/(λG(R) + θq(θ))`, in
  `(0, 1)`.
* `flows_rates`: the job destruction rate (destruction over employment) is `λG(R)`, the job
  creation rate is `θq(θ)u/(1 − u)`, and they are equal exactly in the steady state (p. 47);
  `flows_rate_G_mono`: the job destruction rate rises with `R` and `λ`.
* `flows_job_duration`: a job is destroyed at Poisson rate `λG(R)`, so its expected life is
  `1/(λG(R))`, shorter at higher `R` (p. 43, the slope of the job creation curve).
* `flows_beveridge_effects`, `flows_beveridge_downward`: on the Beveridge curve `u` falls with the
  job-finding rate and rises with the job destruction rate; with endogenous `R(θ)` the curve slopes
  down in `θ` exactly when `λG(R(θ))/(θq(θ))` falls, the book's assumption that "the direct
  effect of `θ` through the matching function dominates" (p. 47), made explicit as a hypothesis.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (2.2), p. 40: with `R` and `θ` constant and `λG(R) + θq(θ) ≠ 0`,
`u(t) = u* + (u₀ − u*)e^{−(λG(R)+θq(θ))t}`, `u* = λG(R)/(λG(R) + θq(θ))`, solves
`u̇ = λG(R)(1 − u) − θq(θ)u`. -/
theorem eq_2_2_solution (lam GR f u₀ t : ℝ) (hs : lam * GR + f ≠ 0) :
    HasDerivAt (fun s => lam * GR / (lam * GR + f) +
        (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * s))
      (lam * GR * (1 - (lam * GR / (lam * GR + f) +
        (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t))) -
        f * (lam * GR / (lam * GR + f) +
          (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t))) t :=
  Pissarides.LaborMarket.eq_1_3_solution (lam * GR) f u₀ t hs

/-- Pissarides, (2.2), p. 40: every solution of `u̇ = λG(R)(1 − u) − θq(θ)u` on `[0, ∞)` (with
`R`, `θ` constant) is `u(t) = u* + (u(0) − u*)e^{−(λG(R)+θq(θ))t}`. -/
theorem eq_2_2_unique {lam GR f : ℝ} {u : ℝ → ℝ} (hs : lam * GR + f ≠ 0)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) {t : ℝ} (ht : 0 ≤ t) :
    u t = lam * GR / (lam * GR + f) +
      (u 0 - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t) :=
  Pissarides.LaborMarket.eq_1_3_unique hs hu ht

/-- Pissarides, (2.2)–(2.3), p. 40: for `λG(R) > 0` and `θq(θ) > 0` every solution of (2.2)
converges to the steady state `λG(R)/(λG(R) + θq(θ))`, monotonically in distance. -/
theorem eq_2_2_converges {lam GR f : ℝ} {u : ℝ → ℝ} (hlG : 0 < lam * GR) (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 (lam * GR / (lam * GR + f))) ∧
      AntitoneOn (fun t => |u t - lam * GR / (lam * GR + f)|) (Set.Ici 0) :=
  Pissarides.LaborMarket.eq_1_3_converges hlG hf hu

/-- Pissarides, (2.3), p. 40: the steady state of (2.2), `λG(R)(1 − u) = θq(θ)u`, holds iff
`u = λG(R)/(λG(R) + θq(θ))` (the Beveridge curve), and this lies in `(0, 1)`. -/
theorem eq_2_3 {lam GR f u : ℝ} (hlG : 0 < lam * GR) (hf : 0 < f) :
    (lam * GR * (1 - u) = f * u ↔ u = lam * GR / (lam * GR + f)) ∧
      0 < lam * GR / (lam * GR + f) ∧ lam * GR / (lam * GR + f) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hlG hf

/-- Pissarides, p. 47: "The empirical job destruction rate, defined as the ratio of total job
destruction to employment, is `λG(R)`, and the job creation rate is ... `θq(θ)u/(1 − u)`.
... in steady state the two rates are equal": for `u < 1` the rates are equal iff
`λG(R)(1 − u) = θq(θ)u`. -/
theorem flows_rates {lam GR f u : ℝ} (hu1 : u < 1) :
    lam * GR * (1 - u) / (1 - u) = lam * GR ∧
      (f * u / (1 - u) = lam * GR ↔ lam * GR * (1 - u) = f * u) := by
  have h1 : (1 - u) ≠ 0 := by linarith
  refine ⟨by field_simp, ?_⟩
  rw [div_eq_iff h1]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Pissarides, pp. 39 and 48: "R is a sufficient statistic for the behavior of the job
destruction rate": `λG(R)` is nondecreasing in `R` and in `λ`, and does not depend on `u`. -/
theorem flows_rate_G_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam lam' R R' : ℝ}
    (hlam : 0 ≤ lam) (hll : lam ≤ lam') (hRR : R ≤ R') :
    lam * jd_G μ R ≤ lam' * jd_G μ R' := by
  have h1 := jd_G_mono μ hRR
  have h2 := (jd_G_mem μ R).1
  nlinarith

/-- Pissarides, p. 43: "in any short interval of time `δt` the job is destroyed with probability
`λG(R)δt`": the life of a job is exponential with rate `λG(R)`, so its expected length is
`1/(λG(R))`, which is shorter at a higher reservation productivity (AKMM
`poisson_expected_duration`). -/
theorem flows_job_duration (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' : ℝ}
    (hlam : 0 < lam) (hG : 0 < jd_G μ R) (hRR : R ≤ R') :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * jd_G μ R) * t) * (lam * jd_G μ R) =
        1 / (lam * jd_G μ R) ∧
      1 / (lam * jd_G μ R') ≤ 1 / (lam * jd_G μ R) := by
  have hs : 0 < lam * jd_G μ R := mul_pos hlam hG
  refine ⟨(AKMM.ContinuousTime.poisson_expected_duration hs).1, ?_⟩
  exact one_div_le_one_div_of_le hs (mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam.le)

/-- Pissarides, p. 47: on the Beveridge curve (2.3) "higher `θ` ... imply more job matchings and
... more job destruction. The former implies a negative slope but the latter a positive one":
`u = d/(d + f)` is strictly decreasing in the job-finding rate `f` and strictly increasing in the
job destruction rate `d` (for `d, f > 0`). -/
theorem flows_beveridge_effects {d d' f f' : ℝ} (hd : 0 < d) (hf : 0 < f) :
    (f < f' → d / (d + f') < d / (d + f)) ∧ (d < d' → d / (d + f) < d' / (d' + f)) := by
  refine ⟨fun h => div_lt_div_of_pos_left hd (by linarith) (by linarith), fun h => ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, p. 47 ("We assume that the direct effect of `θ` through the matching function
dominates the indirect effect through the reservation productivity"): with `R = R(θ)` the
Beveridge curve `u(θ) = λG(R(θ))/(λG(R(θ)) + θq(θ))` is lower at `θ₂` than at `θ₁` iff the ratio
of the job destruction rate to the job-finding rate, `λG(R(θ))/(θq(θ))`, is lower; so the curve
slopes down exactly when that ratio falls with `θ`. -/
theorem flows_beveridge_downward {d₁ d₂ f₁ f₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hf₁ : 0 < f₁)
    (hf₂ : 0 < f₂) : d₂ / (d₂ + f₂) < d₁ / (d₁ + f₁) ↔ d₂ / f₂ < d₁ / f₁ := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith), div_lt_div_iff₀ hf₂ hf₁]
  constructor <;> intro h <;> nlinarith

end Pissarides.JobDestruction
