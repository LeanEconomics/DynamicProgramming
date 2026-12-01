/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISOnTheJobSearch.Equilibrium

/-!
# §4.4: the cost of search on the job

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.4, pp. 114–119, (4.57)–(4.62). The
comparative statics of the search cost `σ` are proved globally, by comparing two equilibria at
`σ₁ < σ₂` (all else equal), under the hypotheses of `eqm_compare`.

* `eq_4_57`, `eq_4_58`, `eq_4_59`, `eq_4_60`: the steady-state unemployment rate, the fraction of
  employed job seekers, the quit rate, and the fraction in terms of `u`; `cost_fraction_fixed_u`:
  at given `u` the fraction falls with `G(S) − G(R)` falling and `G(R)` rising (p. 117).
* `cost_JC_shift`, `cost_JD_shift`: at given `R` higher `σ` raises `θ` on the job creation curve;
  at given `θ` it raises `R` on the job destruction curve (p. 115, Figure 4.2).
* `cost_theta_R`: `θ` weakly falls and `R` strictly rises; `cost_theta_strict`: `θ` strictly
  falls when jobs in `(R, S)` have positive probability (p. 116).
* `cost_S_falls`: the search reservation productivity `S` strictly falls, for every distribution
  `G` (the book: "we do not know if `S` rises or falls"); `cost_gap_narrows`: hence `S − R`
  narrows (the global form of (4.61)); `eq_4_61`, `eq_4_62`: the book's derivative computation.
* `cost_G_gap`, `cost_quit_falls`, `cost_u_rises`: `G(S) − G(R)` and the job-to-job quit rate
  (4.59) fall, and unemployment (4.57) rises, for every `G`.
* `cost_e_counterexample`: the number of employed job seekers `e` can rise with `σ` (an explicit
  equilibrium pair with a three-point `G`), so the book's "`e` is lower at higher cost" is false
  in general; `cost_e_falls`: it falls when `θq(θ)² ≤ λ²G(R)` at the lower cost.
* `cost_wages`: wages of non-searchers fall and wages of searchers rise with `σ`; the wage gap
  (4.29) narrows (p. 117).
* `cost_beveridge_e`: with `θ = v/(u + e)`, more employed job seekers shift the Beveridge curve
  out (p. 118).

Corrections: (i) `S` falls with `σ` (`cost_S_falls`), so `G(S) − G(R)` and the quit rate fall
for every `G`, which the book's argument (only `S − R` narrows) does not establish; (ii) `e` need
not fall (`cost_e_counterexample`); (iii) (4.61) writes `∂S/∂θ` for the derivative of `S − R`
at fixed `R` (the same number), formalised as `eq_4_62`.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (4.57), p. 115: "The rate of unemployment is given, as before, by
`u = λG(R)/(λG(R) + θq(θ))`" (the steady state of (4.38)). -/
theorem eq_4_57 {lam GR f u : ℝ} (hlG : 0 < lam * GR) (hf : 0 < f) :
    lam * GR * (1 - u) = f * u ↔ u = lam * GR / (lam * GR + f) :=
  (Pissarides.LaborMarket.eq_1_5 hlG hf).1

/-- Pissarides, (4.58), p. 115: "The fraction of employed workers who search is obtained from
(4.37), `e/(1 − u) = λ[G(S) − G(R)]/(λ + θq(θ))`" (for `u < 1`). -/
theorem eq_4_58 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) (hu : u < 1)
    (h37 : e = lam * (GS - GR) / (lam + f) * (1 - u)) :
    e / (1 - u) = lam * (GS - GR) / (lam + f) := by
  rw [h37]
  field_simp [show (1 - u) ≠ 0 by linarith]

/-- Pissarides, (4.59), p. 115: "The number of job-to-job quits is `eθq(θ)`, so the quit rate is
`(e/(1 − u))θq(θ) = λ[G(S) − G(R)]θq(θ)/(λ + θq(θ))`". -/
theorem eq_4_59 {lam f u GR GS e : ℝ} (hlf : 0 < lam + f) (hu : u < 1)
    (h37 : e = lam * (GS - GR) / (lam + f) * (1 - u)) :
    e / (1 - u) * f = lam * (GS - GR) * (f / (lam + f)) := by
  rw [eq_4_58 hlf hu h37]
  ring

/-- Pissarides, (4.60), p. 115: "we use (4.57) to substitute `θ` out of (4.58) and write ... in
terms of the reservation productivities and unemployment only:
`e/(1 − u) = [G(S) − G(R)]u/(u + (1 − u)G(R))`" (for `λG(R) > 0`, `θq(θ) > 0`). -/
theorem eq_4_60 {lam f GR GS : ℝ} (hlam : 0 < lam) (hG : 0 < GR) (hf : 0 < f) :
    lam * (GS - GR) / (lam + f) =
      (GS - GR) * (lam * GR / (lam * GR + f)) /
        (lam * GR / (lam * GR + f) + (1 - lam * GR / (lam * GR + f)) * GR) := by
  have h1 : 0 < lam * GR + f := by positivity
  have h2 : 0 < lam + f := by linarith
  have h3 : lam * GR / (lam * GR + f) + (1 - lam * GR / (lam * GR + f)) * GR =
      GR * (lam + f) / (lam * GR + f) := by
    field_simp
    ring
  rw [h3]
  field_simp

/-- Pissarides, p. 117: "(4.60) implies that for given unemployment, the fraction of workers who
search is lower because the difference `G(S) − G(R)` is lower and the job destruction range
`G(R)` higher": `ΔG·u/(u + (1 − u)G(R))` is monotone in `ΔG ≥ 0` and antitone in `G(R) ≥ 0` for
`0 < u < 1`. -/
theorem cost_fraction_fixed_u {u D₁ D₂ G₁ G₂ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hD : D₂ ≤ D₁)
    (hD2 : 0 ≤ D₂) (hG : G₁ ≤ G₂) (hG1 : 0 ≤ G₁) :
    D₂ * u / (u + (1 - u) * G₂) ≤ D₁ * u / (u + (1 - u) * G₁) := by
  have h1 : 0 < u + (1 - u) * G₁ := by have := mul_nonneg (by linarith : 0 ≤ 1 - u) hG1; linarith
  have h2 : u + (1 - u) * G₁ ≤ u + (1 - u) * G₂ := by
    have := mul_le_mul_of_nonneg_left hG (by linarith : 0 ≤ 1 - u); linarith
  calc D₂ * u / (u + (1 - u) * G₂) ≤ D₂ * u / (u + (1 - u) * G₁) :=
        div_le_div_of_nonneg_left (mul_nonneg hD2 hu0.le) h1 h2
    _ ≤ D₁ * u / (u + (1 - u) * G₁) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD hu0.le) h1.le

/-- Pissarides, p. 115 (Figure 4.2, JC to JC′): "For given `R` the job creation condition (4.47)
implies that `θ` is higher when `σ` is higher": if `(R, θ₁)` and `(R, θ₂)` satisfy (4.47) at
`σ₁ < σ₂` (with `p > 0`), then `θ₁ < θ₂`. -/
theorem cost_JC_shift {q : ℝ → ℝ} {r lam β c p σ₁ σ₂ R θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hβ0 : 0 ≤ β) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R θ₁) (hC₂ : eqm_JC q r lam β c p σ₂ R θ₂) : θ₁ < θ₂ := by
  rw [eqm_JC_tilde hrl] at hC₁ hC₂
  by_contra h
  have h' : θ₂ ≤ θ₁ := not_lt.mp h
  have := (eqm_JC_mono hrl hβ1 hβ0 hc hq hanti hθ₂ hθ₁ h' hC₂ hC₁).1
  have : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  linarith

/-- Pissarides, p. 115 (Figure 4.2, JD to JD′): "higher `σ` raises the reservation productivity,
implying more job destruction at given market tightness": if `R₁` and `R₂` satisfy (4.55) at the
same `θ` and `σ₁ < σ₂` (with `p > 0`, `r > 0`, `λ ≥ 0`), then `R₁ < R₂`; in fact
`R₁ − σ₁/p ≤ R₂ − σ₂/p`. -/
theorem cost_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hp : 0 < p)
    (hθ : 0 < θ) (hq : 0 < q θ) (hσ : σ₁ < σ₂)
    (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ) :
    R₁ - σ₁ / p ≤ R₂ - σ₂ / p ∧ R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  have hR : R₁ - σ₁ / p ≤ R₂ - σ₂ / p := by
    by_contra hcon
    set d := (R₁ - σ₁ / p) - (R₂ - σ₂ / p) with hd
    have hd0 : 0 < d := by linarith
    have hf : 0 < θ * q θ := mul_pos hθ hq
    have hab : 1 / (r + lam + θ * q θ) ≤ 1 / (r + lam) :=
      one_div_le_one_div_of_le hrl (by linarith)
    have hT : (R₁ + eqm_K β c p σ₁ θ) - d ≤ R₂ + eqm_K β c p σ₂ θ := by
      unfold eqm_K; linarith
    have hshift := option_H_le_shift hint (by positivity) le_rfl hab hd0.le
      (by linarith : R₁ - d ≤ R₂) hT
    unfold eqm_JD option_Lam at hD₁ hD₂
    rw [add_div] at hD₁ hD₂
    have hlb : lam * (1 / (r + lam)) < 1 := by rw [mul_one_div, div_lt_one hrl]; linarith
    have := mul_le_mul_of_nonneg_left hshift hlam
    have : lam * (1 / (r + lam) * d) < d := by
      rw [← mul_assoc]; exact mul_lt_of_lt_one_left hd0 hlb
    nlinarith
  exact ⟨hR, by linarith⟩

/-- Pissarides, p. 116: "The reservation productivity is unambiguously higher when the two shifts
are combined ... higher `σ` also implies lower `θ`": for equilibria at `σ₁ < σ₂` (hypotheses of
`eqm_compare`, `p > 0`), `θ₂ ≤ θ₁`, `R₁ − σ₁/p ≤ R₂ − σ₂/p` and `R₁ < R₂`. -/
theorem cost_theta_R {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂) :
    θ₂ ≤ θ₁ ∧ R₁ - σ₁ / p ≤ R₂ - σ₂ / p ∧ R₁ < R₂ := by
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  obtain ⟨h1, h2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₁ hθ₂ le_rfl hs.le
    hC₁ hD₁ hC₂ hD₂
  exact ⟨h1, h2, by linarith⟩

/-- Strict comparison of option values in `R`: if `R₁ < R₂`, `0 < a < b`,
`(b − a)(S − R₂) = b(T − R₂)` and `μ(R₂, S) > 0`, then `Λ(a, R₂, T) < Λ(a, R₁, T)`. -/
theorem cost_H_strict_R {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b R₁ R₂ S T : ℝ} (ha : 0 < a) (hab : a < b)
    (hR : R₁ < R₂) (h44 : (b - a) * (S - R₂) = b * (T - R₂)) (hpos : 0 < μ (Set.Ioo R₂ S)) :
    option_H μ a b R₂ T < option_H μ a b R₁ T := by
  have hpt : ∀ y, option_h a b R₂ T y ≤ option_h a b R₁ T y := fun y => by
    unfold option_h
    refine max_le (max_le ?_ (le_max_of_le_left (le_max_right _ _))) (le_max_right _ _)
    exact le_max_of_le_left (le_max_of_le_left (mul_le_mul_of_nonneg_left (by linarith) ha.le))
  have hFi : Integrable (fun y => option_h a b R₁ T y - option_h a b R₂ T y) μ :=
    (option_h_integrable hint a b R₁ T).sub (option_h_integrable hint a b R₂ T)
  have hF0 : (0 : ℝ → ℝ) ≤ᵐ[μ] fun y => option_h a b R₁ T y - option_h a b R₂ T y :=
    Eventually.of_forall fun y => by simp only [Pi.zero_apply]; linarith [hpt y]
  have hdiff : 0 < ∫ y, (option_h a b R₁ T y - option_h a b R₂ T y) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae hF0 hFi).mpr ?_
    refine lt_of_lt_of_le hpos (measure_mono fun y hy => ?_)
    simp only [Function.mem_support]
    have key : b * (y - T) = a * (y - R₂) + (b - a) * (y - S) := by linear_combination h44
    have h1 : b * (y - T) < a * (y - R₂) := by
      have := mul_neg_of_pos_of_neg (by linarith : 0 < b - a) (by linarith [hy.2] : y - S < 0)
      linarith
    have h2 : 0 < a * (y - R₂) := mul_pos ha (by linarith [hy.1])
    have e2 : option_h a b R₂ T y = a * (y - R₂) := by
      unfold option_h
      rw [max_eq_left h1.le, max_eq_left h2.le]
    have h3 : a * (y - R₂) < a * (y - R₁) := mul_lt_mul_of_pos_left (by linarith) ha
    have h4 : a * (y - R₁) ≤ option_h a b R₁ T y := le_max_of_le_left (le_max_left _ _)
    linarith
  rw [integral_sub (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _)] at hdiff
  unfold option_H
  linarith

/-- Pissarides, p. 116: "Differentiation of (4.44), (4.47), and (4.55) with respect to `σ`
establishes that higher `σ` also implies lower `θ`": strictly, for equilibria at `σ₁ < σ₂`
(hypotheses of `eqm_compare`, `p > 0`, `λ > 0`, `K₂ ≥ 0`), provided jobs in the search range
`(R₂, S₂)` have positive probability. (If no job searches, `σ` does not affect `θ`.) -/
theorem cost_theta_strict {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 < lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hσ : σ₁ < σ₂) (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂)
    (hpos : 0 < μ (Set.Ioo R₂ (eqm_S q r lam β c p σ₂ R₂ θ₂))) : θ₂ < θ₁ := by
  have hrl : 0 < r + lam := by linarith
  obtain ⟨hθ, hRt, hRR⟩ := cost_theta_R hint hr hlam.le hβ0 hβ1 hc hp hq hanti hf hθ₁ hθ₂ hσ
    hC₁ hD₁ hC₂ hD₂
  rcases hθ.lt_or_eq with h | h
  · exact h
  exfalso
  have hq₂ := hq θ₂ hθ₂
  have hRt' : R₂ - σ₂ / p = R₁ - σ₁ / p := by
    rw [eqm_JC_tilde hrl] at hC₁ hC₂
    rw [h] at hC₂
    have : (1 - β) * (1 - (R₂ - σ₂ / p)) = (1 - β) * (1 - (R₁ - σ₁ / p)) := by rw [hC₂, hC₁]
    have := mul_left_cancel₀ (show (1 - β) ≠ 0 by linarith) this
    linarith
  have hT : R₂ + eqm_K β c p σ₂ θ₂ = R₁ + eqm_K β c p σ₁ θ₁ := by
    unfold eqm_K; rw [h]; linarith
  have hf₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ hq₂
  have ha : 0 < 1 / (r + lam + θ₂ * q θ₂) := by positivity
  have hab : 1 / (r + lam + θ₂ * q θ₂) < 1 / (r + lam) :=
    one_div_lt_one_div_of_lt hrl (by linarith)
  have hstrict := cost_H_strict_R hint ha hab hRR (eqm_h44 hrl hθ₂ hq₂) hpos
  rw [hT] at hstrict
  unfold eqm_JD option_Lam at hD₁ hD₂
  rw [hT, h] at hD₂
  rw [h] at hstrict
  rw [add_div] at hD₁ hD₂
  have := mul_lt_mul_of_pos_left hstrict hlam
  linarith

/-- Pissarides, (4.46)–(4.47), p. 111: given the job creation condition, the search reservation
productivity is `S = β + (1 − β)(R − σ/p) + βcθ − (r + λ)(σ/p)/(θq(θ))`. -/
theorem cost_S_formula {q : ℝ → ℝ} {r lam β c p σ R θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hθ : 0 < θ) (hq : 0 < q θ) (hC : eqm_JC q r lam β c p σ R θ) :
    eqm_S q r lam β c p σ R θ =
      β + (1 - β) * (R - σ / p) + β * c * θ - (r + lam) * (σ / p) / (θ * q θ) := by
  rw [eqm_JC_tilde hrl] at hC
  have h1 : (1 - β) ≠ 0 := by linarith
  have hcq : (r + lam) * (c / q θ) = (1 - β) * (1 - (R - σ / p)) - β * c * θ := by linarith
  unfold eqm_S
  have e : (r + lam + θ * q θ) * (β / (1 - β) * c / q θ - σ / p / (θ * q θ)) =
      β / (1 - β) * ((r + lam) * (c / q θ)) + β / (1 - β) * c * θ - (r + lam) * (σ / p) /
        (θ * q θ) - σ / p := by
    field_simp
    ring
  rw [e, hcq]
  field_simp
  ring

/-- Pissarides, p. 117 (corrected): "because `R` increases in `σ`, we do not know if `S` rises or
falls in response to a higher `σ`". In fact `S` strictly falls, for every distribution `G`: for
equilibria at `0 ≤ σ₁ < σ₂` (hypotheses of `eqm_compare`, `p > 0`),
`eqm_S(σ₂, R₂, θ₂) < eqm_S(σ₁, R₁, θ₁)`. -/
theorem cost_S_falls {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z σ₁ σ₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (hC₁ : eqm_JC q r lam β c p σ₁ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p z σ₁ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p σ₂ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p z σ₂ R₂ θ₂) :
    eqm_S q r lam β c p σ₂ R₂ θ₂ < eqm_S q r lam β c p σ₁ R₁ θ₁ := by
  have hrl : 0 < r + lam := by linarith
  obtain ⟨hθ, hRt, hRR⟩ := cost_theta_R hint hr hlam hβ0 hβ1 hc hp hq hanti hf hθ₁ hθ₂ hσ
    hC₁ hD₁ hC₂ hD₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hx₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ hq₁
  have hx₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ hq₂
  have hxx : θ₂ * q θ₂ ≤ θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  rw [cost_S_formula hrl hβ1 hθ₁ hq₁ hC₁, cost_S_formula hrl hβ1 hθ₂ hq₂ hC₂]
  have hs : σ₁ / p < σ₂ / p := div_lt_div_of_pos_right hσ hp
  have hs₁0 : 0 ≤ σ₁ / p := div_nonneg hσ₁ hp.le
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = σ₁ / p := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s, s = σ₂ / p := ⟨_, rfl⟩
  rw [← hs₁, ← hs₂] at hs hRt ⊢
  rw [← hs₁] at hs₁0
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (R₂ - s₂) - (R₁ - s₁) := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by linarith
  -- the job destruction conditions: `Δ = λ(Λ₁ − Λ₂)`
  unfold eqm_JD option_Lam at hD₁ hD₂
  rw [add_div, ← hs₁] at hD₁
  rw [add_div, ← hs₂] at hD₂
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = 1 / (r + lam + θ₁ * q θ₁) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = 1 / (r + lam + θ₂ * q θ₂) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / (r + lam) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T, T = R₁ + eqm_K β c p σ₁ θ₁ := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = R₂ + eqm_K β c p σ₂ θ₂ := ⟨_, rfl⟩
  rw [← ha₁, ← hb, ← hT₁] at hD₁
  rw [← ha₂, ← hb, ← hT₂] at hD₂
  obtain ⟨L₁, hL₁⟩ : ∃ L, L = option_H μ a₁ b R₁ T₁ := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂⟩ : ∃ L, L = option_H μ a₂ b R₂ T₂ := ⟨_, rfl⟩
  rw [← hL₁] at hD₁
  rw [← hL₂] at hD₂
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have haa : a₁ ≤ a₂ := by
    rw [ha₁, ha₂]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hbound : L₁ - L₂ ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
    rw [hL₁, hL₂]; exact option_H_sub_le hint ha₁0 haa hRR.le
  have hT : T₂ - T₁ ≤ Δ := by
    rw [hT₁, hT₂, hΔ, hs₁, hs₂]
    unfold eqm_K
    have : β * c * θ₂ / (1 - β) ≤ β * c * θ₁ / (1 - β) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (mul_nonneg hβ0 hc.le))
        (by linarith)
    linarith
  have hJD : Δ = lam * (L₁ - L₂) := by rw [hΔ]; linarith
  -- the key bound `(r + θ₂q(θ₂))Δ ≤ λ(s₂ − s₁)`
  have hkey : (r + θ₂ * q θ₂) * Δ ≤ lam * (s₂ - s₁) := by
    rcases le_total (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) with hm | hm
    · rw [max_eq_right hm] at hbound
      have h1 : Δ ≤ lam * (b * Δ) := by
        have := mul_le_mul_of_nonneg_left (le_trans hbound (mul_le_mul_of_nonneg_left hT hb0)) hlam
        linarith
      have hlb : lam * b < 1 := by rw [hb, mul_one_div, div_lt_one hrl]; linarith
      have hΔle : Δ ≤ 0 := by
        by_contra hc'
        have : lam * (b * Δ) < Δ := by
          rw [← mul_assoc]; exact mul_lt_of_lt_one_left (by linarith) hlb
        linarith
      have : Δ = 0 := le_antisymm hΔle hΔ0
      rw [this, mul_zero]
      exact mul_nonneg hlam (by linarith)
    · rw [max_eq_left hm] at hbound
      have hR21 : R₂ - R₁ = Δ + (s₂ - s₁) := by rw [hΔ]; ring
      rw [hR21] at hbound
      have h1 : Δ ≤ lam * (a₂ * (Δ + (s₂ - s₁))) := by
        have := mul_le_mul_of_nonneg_left hbound hlam
        linarith
      have hra : (r + lam + θ₂ * q θ₂) * a₂ = 1 := by rw [ha₂]; field_simp
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ r + lam + θ₂ * q θ₂)
      have e : (r + lam + θ₂ * q θ₂) * (lam * (a₂ * (Δ + (s₂ - s₁)))) =
          lam * (Δ + (s₂ - s₁)) := by
        rw [show (r + lam + θ₂ * q θ₂) * (lam * (a₂ * (Δ + (s₂ - s₁)))) =
          lam * (Δ + (s₂ - s₁)) * ((r + lam + θ₂ * q θ₂) * a₂) by ring, hra, mul_one]
      rw [e] at h2
      linarith
  -- conclude
  have hrx : 0 < r + θ₂ * q θ₂ := by linarith
  have hd : 0 < s₂ - s₁ := by linarith
  have h5 : Δ ≤ lam * (s₂ - s₁) / (r + θ₂ * q θ₂) := by
    rw [le_div_iff₀ hrx]; linarith
  have h6 : lam * (s₂ - s₁) / (r + θ₂ * q θ₂) ≤ lam * (s₂ - s₁) / (θ₂ * q θ₂) :=
    div_le_div_of_nonneg_left (mul_nonneg hlam hd.le) hx₂ (by linarith)
  have h7 : lam * (s₂ - s₁) / (θ₂ * q θ₂) < (r + lam) * ((s₂ - s₁) / (θ₂ * q θ₂)) := by
    rw [mul_div_assoc']
    exact div_lt_div_of_pos_right (by nlinarith) hx₂
  have hsx : (s₂ - s₁) / (θ₂ * q θ₂) ≤ s₂ / (θ₂ * q θ₂) - s₁ / (θ₁ * q θ₁) := by
    have : s₁ / (θ₁ * q θ₁) ≤ s₁ / (θ₂ * q θ₂) := div_le_div_of_nonneg_left hs₁0 hx₂ hxx
    rw [sub_div]; linarith
  have h8 := mul_le_mul_of_nonneg_left hsx hrl.le
  have h3 : (1 - β) * Δ ≤ Δ := by nlinarith
  have hβc : β * c * θ₂ ≤ β * c * θ₁ := mul_le_mul_of_nonneg_left hθ (mul_nonneg hβ0 hc.le)
  have e1 : (r + lam) * s₂ / (θ₂ * q θ₂) = (r + lam) * (s₂ / (θ₂ * q θ₂)) := by ring
  have e2 : (r + lam) * s₁ / (θ₁ * q θ₁) = (r + lam) * (s₁ / (θ₁ * q θ₁)) := by ring
  rw [e1, e2]
  have hΔ' : (1 - β) * (R₂ - s₂) = (1 - β) * (R₁ - s₁) + (1 - β) * Δ := by rw [hΔ]; ring
  rw [mul_sub (r + lam)] at h8
  linarith

/-- Pissarides, (4.62), pp. 116–117: with
`S − R = (r + λ + θq(θ))(βc/((1 − β)q(θ)) − (σ/p)/(θq(θ)))` from (4.44) and
`q′(θ) = −ηq(θ)/θ` (`η` the elasticity of `q`),
`∂S/∂θ = (βc/(1 − β))(1 + η(r + λ)/(θq(θ))) + (1 − η)(r + λ)(σ/p)/(θ²q(θ))`, which is positive
for `0 ≤ η ≤ 1`, `c > 0`, `0 < β < 1`, `σ/p ≥ 0`, `r + λ > 0`. (The book writes `∂S/∂θ` for this
derivative of `S − R` at fixed `R`.) -/
theorem eq_4_62 {q : ℝ → ℝ} {r lam β c p σ η θ : ℝ} (hθ : 0 < θ) (hq : 0 < q θ) (hβ1 : β < 1)
    (hp : p ≠ 0) (hd : HasDerivAt q (-(η * q θ / θ)) θ) :
    HasDerivAt (fun t => (r + lam + t * q t) * (β / (1 - β) * c / q t - σ / p / (t * q t)))
      (β * c / (1 - β) * (1 + η * (r + lam) / (θ * q θ)) +
        (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * q θ)) θ := by
  have hx : HasDerivAt (fun t => t * q t) (1 * q θ + θ * (-(η * q θ / θ))) θ :=
    (hasDerivAt_id' θ).mul hd
  have hA := hx.const_add (r + lam)
  have hB1 := (hasDerivAt_const θ (β / (1 - β) * c)).div hd hq.ne'
  have hB2 := (hasDerivAt_const θ (σ / p)).div hx (mul_pos hθ hq).ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : θ ≠ 0 := hθ.ne'
  have h3 : q θ ≠ 0 := hq.ne'
  convert hA.mul (hB1.sub hB2) using 1
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp
  ring

/-- Pissarides, (4.62), p. 116: "`∂S/∂θ > 0`" under `0 ≤ η ≤ 1`, `β ≥ 0`, `c ≥ 0` with `βc > 0`,
`β < 1`, `σ/p ≥ 0`, `r + λ > 0`, `θq(θ) > 0`. -/
theorem eq_4_62_pos {r lam β c p σ η θ qθ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hσ : 0 ≤ σ / p) (hrl : 0 < r + lam) (hθ : 0 < θ) (hq : 0 < qθ) :
    0 < β * c / (1 - β) * (1 + η * (r + lam) / (θ * qθ)) +
      (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * qθ) := by
  have h1 : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have h2 : 0 ≤ η * (r + lam) / (θ * qθ) := by positivity
  have h3 : 0 ≤ (1 - η) * (r + lam) * (σ / p) / (θ ^ 2 * qθ) := by
    have : 0 ≤ 1 - η := by linarith
    positivity
  nlinarith

/-- Pissarides, (4.61), p. 116: "we differentiate (4.44) with respect to `σ` to get
`∂(S − R)/∂σ = (∂S/∂θ)(∂θ/∂σ) − ((r + λ + θq(θ))/(θq(θ)))(1/p)`": along a path `θ(σ)` with
derivative `θ′`, the derivative of `S − R`; it is negative when `θ′ ≤ 0` ("the gap between `S` and
`R`, when `σ` is higher, narrows for two reasons"). -/
theorem eq_4_61 {q θf : ℝ → ℝ} {r lam β c p η σ θ' : ℝ} (hθ : 0 < θf σ) (hq : 0 < q (θf σ))
    (hβ1 : β < 1) (hp : p ≠ 0) (hd : HasDerivAt q (-(η * q (θf σ) / θf σ)) (θf σ))
    (hθd : HasDerivAt θf θ' σ) :
    HasDerivAt (fun s => (r + lam + θf s * q (θf s)) *
        (β / (1 - β) * c / q (θf s) - s / p / (θf s * q (θf s))))
      ((β * c / (1 - β) * (1 + η * (r + lam) / (θf σ * q (θf σ))) +
        (1 - η) * (r + lam) * (σ / p) / (θf σ ^ 2 * q (θf σ))) * θ' -
        (r + lam + θf σ * q (θf σ)) / (θf σ * q (θf σ)) * (1 / p)) σ := by
  have hq2 : HasDerivAt (fun s => q (θf s)) (-(η * q (θf σ) / θf σ) * θ') σ := hd.comp σ hθd
  have hx := hθd.mul hq2
  have hA := hx.const_add (r + lam)
  have hB1 := (hasDerivAt_const σ (β / (1 - β) * c)).div hq2 hq.ne'
  have hB2 := ((hasDerivAt_id' σ).div_const p).div hx (mul_pos hθ hq).ne'
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : θf σ ≠ 0 := hθ.ne'
  have h3 : q (θf σ) ≠ 0 := hq.ne'
  convert hA.mul (hB1.sub hB2) using 1
  simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply]
  field_simp
  ring

/-- Pissarides, (4.61)–(4.62), pp. 116–117, globally: "the gap between `S` and `R`, when `σ` is
higher, narrows": `S₂ − R₂ < S₁ − R₁` (from `cost_S_falls` and `cost_theta_R`). -/
theorem cost_gap_narrows {S₁ S₂ R₁ R₂ : ℝ} (hS : S₂ < S₁) (hR : R₁ < R₂) : S₂ - R₂ < S₁ - R₁ := by
  linarith

/-- Pissarides, p. 117 (corrected): "the difference `G(S) − G(R)` is lower": since `S` falls and `R`
rises, `G(S₂) − G(R₂) ≤ G(S₁) − G(R₁)` for every distribution `G`. -/
theorem cost_G_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] {S₁ S₂ R₁ R₂ : ℝ} (hS : S₂ ≤ S₁)
    (hR : R₁ ≤ R₂) : jd_G μ S₂ - jd_G μ R₂ ≤ jd_G μ S₁ - jd_G μ R₁ := by
  have := jd_G_mono μ hS
  have := jd_G_mono μ hR
  linarith

/-- Pissarides, p. 117: "Finally, and crucially, the job-to-job quit rate, given by (4.59), is
lower": `λΔG·θq(θ)/(λ + θq(θ))` falls when `ΔG = G(S) − G(R) ≥ 0` falls and `θq(θ) > 0` falls
(for `λ ≥ 0`). -/
theorem cost_quit_falls {lam f₁ f₂ D₁ D₂ : ℝ} (hlam : 0 ≤ lam) (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁)
    (hD2 : 0 ≤ D₂) (hD : D₂ ≤ D₁) :
    lam * D₂ * (f₂ / (lam + f₂)) ≤ lam * D₁ * (f₁ / (lam + f₁)) := by
  have h1 : f₂ / (lam + f₂) ≤ f₁ / (lam + f₁) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h0 : 0 ≤ f₂ / (lam + f₂) := div_nonneg hf₂.le (by linarith)
  have := mul_le_mul_of_nonneg_left hD hlam
  calc lam * D₂ * (f₂ / (lam + f₂)) ≤ lam * D₁ * (f₂ / (lam + f₂)) :=
        mul_le_mul_of_nonneg_right this h0
    _ ≤ lam * D₁ * (f₁ / (lam + f₁)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam (le_trans hD2 hD))

/-- Pissarides, p. 117: "Unemployment is higher at higher search costs, by (4.57), because `R` is
higher and `θ` lower": `λG(R)/(λG(R) + θq(θ))` rises when `G(R)` rises and `θq(θ)` falls. -/
theorem cost_u_rises {lam G₁ G₂ f₁ f₂ : ℝ} (hlam : 0 ≤ lam) (hG1 : 0 ≤ G₁) (hG : G₁ ≤ G₂)
    (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁) :
    lam * G₁ / (lam * G₁ + f₁) ≤ lam * G₂ / (lam * G₂ + f₂) := by
  have h1 : 0 ≤ lam * G₁ := mul_nonneg hlam hG1
  have h2 : lam * G₁ ≤ lam * G₂ := mul_le_mul_of_nonneg_left hG hlam
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The steady-state stock of employed job seekers from (4.57)–(4.58):
`e = (1 − u)λ[G(S) − G(R)]/(λ + θq(θ))` with `u = λG(R)/(λG(R) + θq(θ))`. -/
noncomputable def cost_e (μ : Measure ℝ) (lam f R S : ℝ) : ℝ :=
  (1 - lam * jd_G μ R / (lam * jd_G μ R + f)) * (lam * (jd_G μ S - jd_G μ R) / (lam + f))

/-- Pissarides, p. 117 (a sufficient condition for "the number of employees who search on the
job, `e`, is lower at higher cost"): `e = λΔG·f/((λG(R) + f)(λ + f))` falls when `ΔG ≥ 0` falls,
`G(R)` rises and `f = θq(θ) > 0` falls, provided `f₁² ≤ λ²G(R₁)` at the lower cost. -/
theorem cost_e_falls {lam f₁ f₂ D₁ D₂ G₁ G₂ : ℝ} (hlam : 0 < lam) (hG1 : 0 ≤ G₁) (hG : G₁ ≤ G₂)
    (hf₂ : 0 < f₂) (hf : f₂ ≤ f₁) (hD2 : 0 ≤ D₂) (hD : D₂ ≤ D₁)
    (hcond : f₁ ^ 2 ≤ lam ^ 2 * G₁) :
    (1 - lam * G₂ / (lam * G₂ + f₂)) * (lam * D₂ / (lam + f₂)) ≤
      (1 - lam * G₁ / (lam * G₁ + f₁)) * (lam * D₁ / (lam + f₁)) := by
  have hf₁ : 0 < f₁ := by linarith
  have hA : ∀ G f D : ℝ, 0 ≤ G → 0 < f →
      (1 - lam * G / (lam * G + f)) * (lam * D / (lam + f)) =
        lam * D * f / ((lam * G + f) * (lam + f)) := fun G f D hG0 hf0 => by
    have : 0 < lam * G + f := by have := mul_nonneg hlam.le hG0; linarith
    field_simp
    ring
  rw [hA G₂ f₂ D₂ (le_trans hG1 hG) hf₂, hA G₁ f₁ D₁ hG1 hf₁]
  have hp1 : 0 < (lam * G₁ + f₁) * (lam + f₁) := by
    have := mul_nonneg hlam.le hG1; positivity
  have hp2 : 0 < (lam * G₂ + f₂) * (lam + f₂) := by
    have := mul_nonneg hlam.le (le_trans hG1 hG); positivity
  rw [div_le_div_iff₀ hp2 hp1]
  -- `f/((λG + f)(λ + f))` falls in `G` and, when `f₁f₂ ≤ λ²G₁`, rises in `f` on `[f₂, f₁]`
  have hff : f₁ * f₂ ≤ lam ^ 2 * G₁ := by nlinarith
  have key : f₂ * ((lam * G₁ + f₁) * (lam + f₁)) ≤ f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by
    have e : f₁ * ((lam * G₁ + f₂) * (lam + f₂)) - f₂ * ((lam * G₁ + f₁) * (lam + f₁)) =
        (f₁ - f₂) * (lam ^ 2 * G₁ - f₁ * f₂) := by ring
    have h1 : 0 ≤ (f₁ - f₂) * (lam ^ 2 * G₁ - f₁ * f₂) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : f₁ * ((lam * G₁ + f₂) * (lam + f₂)) ≤ f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by
      apply mul_le_mul_of_nonneg_left _ hf₁.le
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_left hG hlam.le
      linarith
    linarith
  have hD' : lam * D₂ ≤ lam * D₁ := mul_le_mul_of_nonneg_left hD hlam.le
  have hD0 : 0 ≤ lam * D₂ := mul_nonneg hlam.le hD2
  calc lam * D₂ * f₂ * ((lam * G₁ + f₁) * (lam + f₁)) =
      lam * D₂ * (f₂ * ((lam * G₁ + f₁) * (lam + f₁))) := by ring
    _ ≤ lam * D₂ * (f₁ * ((lam * G₂ + f₂) * (lam + f₂))) := mul_le_mul_of_nonneg_left key hD0
    _ ≤ lam * D₁ * (f₁ * ((lam * G₂ + f₂) * (lam + f₂))) :=
        mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = lam * D₁ * f₁ * ((lam * G₂ + f₂) * (lam + f₂)) := by ring

/-- The three-point distribution of `cost_e_counterexample`: atoms at `0`, `1/2` and `1` with
probabilities `123/800`, `517/800` and `1/5`. -/
noncomputable def cost_mu : Measure ℝ :=
  ENNReal.ofReal (123 / 800) • Measure.dirac 0 +
    ENNReal.ofReal (517 / 800) • Measure.dirac (1 / 2) + ENNReal.ofReal (1 / 5) • Measure.dirac 1

/-- Integrals against `cost_mu`. -/
theorem cost_mu_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂cost_mu = 123 / 800 * f 0 + 517 / 800 * f (1 / 2) + 1 / 5 * f 1 := by
  have hi : ∀ a w : ℝ, Integrable f (ENNReal.ofReal w • Measure.dirac a) := fun a w =>
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  unfold cost_mu
  rw [integral_add_measure ((hi 0 _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

/-- `cost_mu` is a probability measure on `[0, 1]` with a mean. -/
theorem cost_mu_facts :
    IsProbabilityMeasure cost_mu ∧ cost_mu (Set.Iio 0) = 0 ∧ cost_mu (Set.Ioi 1) = 0 ∧
      Integrable (fun s : ℝ => s) cost_mu := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
      mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, Set.mem_Iio]
    norm_num
  · simp only [cost_mu, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator, Set.mem_Ioi]
    norm_num
  · unfold cost_mu
    exact (((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

/-- The distribution function of `cost_mu`. -/
theorem cost_mu_G (x : ℝ) :
    jd_G cost_mu x = 123 / 800 * (Set.Iic x).indicator 1 0 +
      517 / 800 * (Set.Iic x).indicator 1 (1 / 2) + 1 / 5 * (Set.Iic x).indicator 1 1 := by
  unfold jd_G
  rw [← integral_indicator_one measurableSet_Iic, cost_mu_integral]

/-- Pissarides, p. 117 (a false claim): "The number of employees who search on the job, `e`, is
lower at higher cost, by virtue of (4.57) and (4.58)". Counterexample: `r = 1/100`, `λ = 1/4`,
`β = 1/2`, `c = 1/40`, `p = 1`, `z = 217/512`, `q(θ) = (13/25)/(10 + θ)` (from the matching function
`m = (13/25)uv/(10u + v)`; `q` positive and strictly decreasing, `θq(θ)` increasing), and the
three-point `cost_mu`. At `σ₁ = 0` the equilibrium is `R₁ = 1/4`, `θ₁ = 10` (`S₁ = 3/4`); at
`σ₂ = 1/20` it is `R₂ = 13/40`, `θ₂ = 19/2` (`S₂ = 2143/3040`), both with `S ≥ R`. Both satisfy
(4.47) and (4.55) (unique by `eqm_unique`), and the steady-state stock of employed job seekers
rises from `e₁ = 13442/48705` to `e₂ = 117876/422951`. -/
theorem cost_e_counterexample :
    let q : ℝ → ℝ := fun θ => 13 / 25 / (10 + θ)
    (∀ θ > 0, 0 < q θ) ∧ StrictAntiOn q (Set.Ioi 0) ∧
      MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0) ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) 0 (1 / 4) 10 ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (1 / 20) (13 / 40) (19 / 2) ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) (1 / 20) (13 / 40)
        (19 / 2) ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 = 3 / 4 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (1 / 20) (13 / 40) (19 / 2) = 2143 / 3040 ∧
      cost_e cost_mu (1 / 4) (10 * q 10) (1 / 4) (3 / 4) = 13442 / 48705 ∧
      cost_e cost_mu (1 / 4) (19 / 2 * q (19 / 2)) (13 / 40) (2143 / 3040) = 117876 / 422951 ∧
      (13442 / 48705 : ℝ) < 117876 / 422951 := by
  intro q
  have hL : ∀ x K R : ℝ, option_Lam cost_mu (1 / 100) (1 / 4) x K R =
      123 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 0 +
      517 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) (1 / 2) +
      1 / 5 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 1 :=
    fun x K R => by unfold option_Lam option_H; rw [cost_mu_integral]
  refine ⟨fun θ hθ => by simp only [q]; positivity, fun a ha b hb hab => ?_,
    fun a ha b hb hab => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [q]
    have : (0 : ℝ) < a := ha
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · simp only [q]
    have ha' : (0 : ℝ) < a := ha
    have e : ∀ t : ℝ, t * (13 / 25 / (10 + t)) = 13 / 25 * (t / (10 + t)) := fun t => by ring
    rw [e, e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_S, q]; norm_num
  · simp only [eqm_S, q]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num

/-- Pissarides, p. 117: "When search costs are lower, wages in productivities `x ≥ S`, where there
is no search, rise because of the rise in market tightness. But wages in the productivity range
`R ≤ x < S` are lower by a fraction of the search cost. Thus wage inequality is higher": at
`σ₁ < σ₂` with `θ₂ ≤ θ₁`, `wⁿˢ` (4.27) is weakly higher and `wˢ` (4.28) strictly lower at `σ₁`, and
the gap (4.29) is strictly larger (for `β < 1`, `βpc ≥ 0`). -/
theorem cost_wages {β p c z σ₁ σ₂ θ₁ θ₂ x : ℝ} (hβ1 : β < 1) (hk : 0 ≤ β * p * c)
    (hσ : σ₁ < σ₂) (hθ : θ₂ ≤ θ₁) :
    (1 - β) * z + β * p * (x + c * θ₂) ≤ (1 - β) * z + β * p * (x + c * θ₁) ∧
      (1 - β) * (z + σ₁) + β * p * x < (1 - β) * (z + σ₂) + β * p * x ∧
      β * p * c * θ₂ - (1 - β) * σ₂ < β * p * c * θ₁ - (1 - β) * σ₁ := by
  have h1 : β * p * c * θ₂ ≤ β * p * c * θ₁ := mul_le_mul_of_nonneg_left hθ hk
  have h2 : (1 - β) * σ₁ < (1 - β) * σ₂ := mul_lt_mul_of_pos_left hσ (by linarith)
  refine ⟨by nlinarith, by linarith, by linarith⟩

/-- Pissarides, p. 118: "The Beveridge curve, represented by equation (4.57) with `θ = v/(u + e)`,
... shifts when `e` changes. Higher `e` shifts the Beveridge curve out because the entry of more
employed job seekers in the matching process causes congestion for the unemployed": at given
`v, u > 0`, `e₁ < e₂` lowers `θ = v/(u + e)` and so (with `θq(θ)` nondecreasing) raises the
right-hand side of (4.57). -/
theorem cost_beveridge_e {q : ℝ → ℝ} {lam GR u v e₁ e₂ : ℝ}
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hlG : 0 < lam * GR) (hv : 0 < v)
    (hue : 0 < u + e₁) (he : e₁ < e₂) (hq : 0 < v / (u + e₂) * q (v / (u + e₂))) :
    v / (u + e₂) < v / (u + e₁) ∧
      lam * GR / (lam * GR + v / (u + e₁) * q (v / (u + e₁))) ≤
        lam * GR / (lam * GR + v / (u + e₂) * q (v / (u + e₂))) := by
  have hθ : v / (u + e₂) < v / (u + e₁) := div_lt_div_of_pos_left hv hue (by linarith)
  have h0 : 0 < v / (u + e₂) := div_pos hv (by linarith)
  have hff := hf h0 (lt_trans h0 hθ) hθ.le
  simp only at hff
  refine ⟨hθ, div_le_div_of_nonneg_left hlG.le (by linarith) (by linarith)⟩

end Pissarides.OnTheJobSearch
