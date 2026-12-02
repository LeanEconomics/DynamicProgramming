/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Distribution
import SearchAndMatching.DMMatching
import PISLaborMarket.Matching

/-!
# §6.1: job matching with match-specific productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.1, pp. 146–148, (6.1)–(6.5). Contacts
occur at rate `m(u, v)` (6.1) (Miao's `DMMatchingFn`, as in Chapter 1), but only matches with
productivity above the common reservation productivity `α_r` are formed: a fraction
`1 − G(α_r) = ∫_{α_r}^1 dG` (6.2) of contacts.

* `eq_6_2`: `∫_{α_r}^1 dG(α) = 1 − G(α_r)`.
* `eq_6_3`, `eq_6_4`, `matching_qw_eq`: the vacancy-filling rate `[1 − G(α_r)]m(u, v)/v =
  [1 − G(α_r)]q(θ)` and the job-finding rate `[1 − G(α_r)]m(u, v)/u = [1 − G(α_r)]θq(θ)`, with
  `q^w = θq` (p. 148).
* `eq_6_5`, `matching_unemployment_ode`: the steady state `u = λ/(λ + θq(θ)[1 − G(α_r)])`, the
  unique rest point of `u̇ = λ(1 − u) − q^w u`, to which every solution converges (Chapter 1's
  `eq_1_5`, `eq_1_3_converges`, imported).
* `matching_u_mono`: at given `θ`, unemployment is nondecreasing in `α_r`, and strictly
  increasing where `G` increases ("an exogenous rise in the reservation productivity increases
  `G(α_r)`, ... so it increases unemployment").
* `matching_beveridge_shift`: at given vacancies, the steady-state `u` solving
  `λ(1 − u) = [1 − G(α_r)]m(u, v)` rises when `1 − G(α_r)` falls: the Beveridge curve shifts out.
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.2), p. 147: the fraction of acceptable job contacts is
`∫_{α_r}^1 dG(α) = 1 − G(α_r)`. -/
theorem eq_6_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (ar : ℝ) :
    ∫ _ in Set.Ioi ar, (1 : ℝ) ∂μ = 1 - jd_G μ ar := by
  rw [setIntegral_const, smul_eq_mul, mul_one, jd_one_sub_G]

/-- Pissarides, (6.3), p. 147: a vacancy is filled at rate
`q = [1 − G(α_r)]m(u, v)/v = [1 − G(α_r)]q(θ)`, `θ = v/u`. -/
theorem eq_6_3 (MF : DMMatchingFn) (μ : Measure ℝ) {u v L ar : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hL : 0 < L) :
    (1 - jd_G μ ar) * (MF.M (u * L) (v * L) / (v * L)) = (1 - jd_G μ ar) * dm_q MF (v / u) := by
  rw [(Pissarides.LaborMarket.eq_1_2 MF hu hv hL).1]

/-- Pissarides, (6.4), p. 148: workers move into employment at rate
`q^w = [1 − G(α_r)]m(u, v)/u = [1 − G(α_r)]θq(θ)`. -/
theorem eq_6_4 (MF : DMMatchingFn) (μ : Measure ℝ) {u v L ar : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hL : 0 < L) :
    (1 - jd_G μ ar) * (MF.M (u * L) (v * L) / (u * L)) =
      (1 - jd_G μ ar) * (v / u * dm_q MF (v / u)) := by
  rw [(Pissarides.LaborMarket.eq_1_2 MF hu hv hL).2]

/-- Pissarides, p. 148: "the firm's and worker's transition rates satisfy the simple relationship
`q^w = θq`": `[1 − G(α_r)]θq(θ) = θ · [1 − G(α_r)]q(θ)`. -/
theorem matching_qw_eq (q : ℝ → ℝ) (μ : Measure ℝ) (ar θ : ℝ) :
    θ * q θ * (1 - jd_G μ ar) = θ * (q θ * (1 - jd_G μ ar)) := by ring

/-- Pissarides, (6.5), p. 148: with job-finding rate `q^w = θq(θ)[1 − G(α_r)] > 0` the flow
equilibrium `λ(1 − u) = q^w u` holds iff `u = λ/(λ + θq(θ)[1 − G(α_r)])`, which lies in `(0, 1)`
(Chapter 1's `eq_1_5`). -/
theorem eq_6_5 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 < θ * q θ * (1 - jd_G μ ar)) :
    (lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
        u = lam / (lam + θ * q θ * (1 - jd_G μ ar))) ∧
      0 < lam / (lam + θ * q θ * (1 - jd_G μ ar)) ∧
      lam / (lam + θ * q θ * (1 - jd_G μ ar)) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hlam hf

/-- Pissarides, (6.5), p. 148 ("the equilibrium condition for unemployment is also the same as
before"): every solution of `u̇ = λ(1 − u) − q^w u` with constant `q^w = θq(θ)[1 − G(α_r)] > 0`
converges to `λ/(λ + q^w)` (Chapter 1's `eq_1_3_converges`). -/
theorem matching_unemployment_ode {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf : 0 < θ * q θ * (1 - jd_G μ ar))
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θ * q θ * (1 - jd_G μ ar) * u t) t) :
    Tendsto u atTop (𝓝 (lam / (lam + θ * q θ * (1 - jd_G μ ar)))) :=
  (Pissarides.LaborMarket.eq_1_3_converges hlam hf hu).1

/-- Pissarides, p. 148: "An exogenous rise in the reservation productivity increases `G(α_r)`,
the rejection rate, so it increases unemployment": at given `θ`, `a₁ ≤ a₂` gives
`u(a₁) ≤ u(a₂)` for `u(a) = λ/(λ + θq(θ)[1 − G(a)])`, strictly if `G(a₁) < G(a₂)`. -/
theorem matching_u_mono {q : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam θ a₁ a₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ) (ha : a₁ ≤ a₂) :
    lam / (lam + θ * q θ * (1 - jd_G μ a₁)) ≤ lam / (lam + θ * q θ * (1 - jd_G μ a₂)) ∧
      (jd_G μ a₁ < jd_G μ a₂ →
        lam / (lam + θ * q θ * (1 - jd_G μ a₁)) < lam / (lam + θ * q θ * (1 - jd_G μ a₂))) := by
  have hG := jd_G_mono μ ha
  have hG1 := (jd_G_mem μ a₂).2
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hd2 : 0 < lam + θ * q θ * (1 - jd_G μ a₂) := by
    have := mul_nonneg hf.le (sub_nonneg.mpr hG1); linarith
  refine ⟨div_le_div_of_nonneg_left hlam.le hd2 ?_, fun hlt => div_lt_div_of_pos_left hlam hd2 ?_⟩
  · have := mul_le_mul_of_nonneg_left (sub_le_sub_left hG 1) hf.le; linarith
  · have := mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hf; linarith

/-- Pissarides, p. 148: "Diagrammatically, the exogenous rise in `α_r` shifts the Beveridge curve
out": at given vacancies `v > 0`, if `uᵢ ∈ (0, 1)` solves the flow equilibrium
`λ(1 − uᵢ) = sᵢm(uᵢ, v)` with acceptance probabilities `0 < s₂ < s₁` (`sᵢ = 1 − G(α_rᵢ)`), then
`u₁ < u₂`. -/
theorem matching_beveridge_shift (MF : DMMatchingFn) {lam v s₁ s₂ u₁ u₂ : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (hs₂ : 0 < s₂) (hs : s₂ < s₁) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h₁ : lam * (1 - u₁) = s₁ * MF.M u₁ v) (h₂ : lam * (1 - u₂) = s₂ * MF.M u₂ v) :
    u₁ < u₂ := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with hlt | heq
  · have hM := MF.mono_u u₂ u₁ v hu₂ hlt hv
    have hM2 := MF.pos u₂ v hu₂ hv
    have h1 : s₂ * MF.M u₂ v < s₁ * MF.M u₁ v := by
      calc s₂ * MF.M u₂ v < s₁ * MF.M u₂ v := mul_lt_mul_of_pos_right hs hM2
        _ < s₁ * MF.M u₁ v := mul_lt_mul_of_pos_left hM (by linarith)
    nlinarith
  · subst heq
    have hM2 := MF.pos u₂ v hu₂ hv
    have : s₂ * MF.M u₂ v < s₁ * MF.M u₂ v := mul_lt_mul_of_pos_right hs hM2
    linarith

end Pissarides.StochasticMatchings
