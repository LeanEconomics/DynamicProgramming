/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Statics
import PISStochasticMatchings.Wages

/-!
# §6.6: unemployment and vacancies with stochastic job matchings

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.6, pp. 160–163, (6.37)–(6.38) and
Figure 6.3. The job-finding rate is `q^w = θq(θ)[1 − G(α_r)]` and unemployment
`u = λ/(λ + q^w)` (6.32); vacancies are `v = θu`.

* `eq_6_37`: along the `RP` line, `∂q^w/∂θ = q(θ)(1 − η)[1 − G(α_r)] − θq(θ)g(α_r)βc/(1 − β)`.
* `unemp_6_37_ambiguous`: the sign is ambiguous: positive for `G = δ_1`, negative for the uniform
  distribution (both with `q(θ) = 1/(1 + θ)`).
* `unemp_z`, `unemp_p`: higher `z/p` lowers the job-finding rate and raises unemployment
  ("Unemployment unambiguously increases"); higher `p` (with `z > 0`) lowers unemployment.
* `unemp_v_ambiguous`: the effect of `z/p` on vacancies is ambiguous: two explicit economies in
  which a higher `z/p` lowers `v` (`G = δ_1`) and raises it (`G = ½δ_{2/5} + ½δ_1`).
* Wages: `unemp_wage_z` (correction, p. 162): higher `z` raises every wage `w_j` and the mean wage
  `w^e`, so the effect is not ambiguous; `unemp_wage_p` (p. 163): higher `p` raises every `w_j`;
  `unemp_meanwage_p_counterexample` (correction): the mean wage can fall when `p` rises (the
  composition effect through `α^e`).
* `eq_6_38`, `unemp_beta_u`: along a differentiable solution path in `β`,
  `∂q^w/∂β = (∂q^w/∂θ)(∂θ/∂β) − θq(θ)g(α_r)cθ/(1 − β)²`; if `∂q^w/∂θ > 0` (the downward-sloping
  Beveridge curve) then `∂q^w/∂β < 0` and `∂u/∂β > 0`.

Not formalised: the claims that rest on the empirical assumption that the Beveridge curve slopes
down and is "steeper than the curve without stochastic job matchings" (p. 162), and "It is,
however, likely that the direct effect through the wage bargain dominates" (p. 163), which is
not a precise claim (and is superseded by `unemp_wage_z`).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.37), p. 160: "Substituting `α_r` from (6.33) into `G(α_r)` and differentiating
with respect to `θ`": if `q` is differentiable at `θ₀` with `η = −θ₀q′/q(θ₀)` and `G′ = g` at
`RP(θ₀)`, then `θ ↦ θq(θ)[1 − G(RP(θ))]` has derivative
`q(θ₀)(1 − η)[1 − G(RP(θ₀))] − θ₀q(θ₀)g·βc/(1 − β)`. -/
theorem eq_6_37 {μ : Measure ℝ} {q : ℝ → ℝ} {β c x θ₀ q' η g : ℝ} (hqd : HasDerivAt q q' θ₀)
    (hq : q θ₀ ≠ 0) (hη : η = -θ₀ * q' / q θ₀)
    (hg : HasDerivAt (jd_G μ) g (equilibrium_RP β c x θ₀)) :
    HasDerivAt (fun θ => θ * q θ * (1 - jd_G μ (equilibrium_RP β c x θ)))
      (q θ₀ * (1 - η) * (1 - jd_G μ (equilibrium_RP β c x θ₀)) -
        θ₀ * q θ₀ * g * (β * c / (1 - β))) θ₀ := by
  have hRP : HasDerivAt (fun θ => equilibrium_RP β c x θ) (β / (1 - β) * c) θ₀ := by
    unfold equilibrium_RP
    simpa using ((hasDerivAt_id' θ₀).const_mul (β / (1 - β) * c)).const_add x
  have hG : HasDerivAt (fun θ => 1 - jd_G μ (equilibrium_RP β c x θ))
      (-(g * (β / (1 - β) * c))) θ₀ := (hg.comp θ₀ hRP).const_sub 1
  have hf : HasDerivAt (fun θ => θ * q θ) (1 * q θ₀ + θ₀ * q') θ₀ := (hasDerivAt_id' θ₀).mul hqd
  convert hf.mul hG using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, p. 160: "It is apparent from (6.37) that the slope of the Beveridge curve now has
ambiguous sign". With `q(θ) = 1/(1 + θ)` (so `η = 1/2` at `θ = 1`) and `β = 1/2`: for `G = δ_1`,
`c = 1/10`, `z/p = 0` the slope at `θ = 1` is `1/4 > 0`; for the uniform `G` on `[0, 1]`,
`c = 2/5`, `z/p = 1/4` it is `−9/80 < 0`. -/
theorem unemp_6_37_ambiguous :
    HasDerivAt (fun θ => θ * (1 + θ)⁻¹ *
        (1 - jd_G (Measure.dirac (1 : ℝ)) (equilibrium_RP (1 / 2) (1 / 10) 0 θ))) (1 / 4) 1 ∧
      HasDerivAt (fun θ => θ * (1 + θ)⁻¹ *
        (1 - jd_G distribution_uniform (equilibrium_RP (1 / 2) (2 / 5) (1 / 4) θ)))
        (-9 / 80) 1 := by
  have hqd : HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-(1 : ℝ) / (1 + 1) ^ 2) 1 := by
    have := (hasDerivAt_inv (by norm_num : (1 + 1 : ℝ) ≠ 0)).comp 1
      ((hasDerivAt_id' (1 : ℝ)).const_add 1)
    convert this using 1
    · rfl
    · norm_num
  refine ⟨?_, ?_⟩
  · have hRP : equilibrium_RP (1 / 2) (1 / 10) 0 1 = 1 / 10 := by
      unfold equilibrium_RP; norm_num
    have hg : HasDerivAt (jd_G (Measure.dirac (1 : ℝ))) 0
        (equilibrium_RP (1 / 2) (1 / 10) 0 1) := by
      rw [hRP]
      refine (hasDerivAt_const (1 / 10 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (by norm_num : (1 / 10 : ℝ) < 1)] with a ha
      exact Pissarides.JobDestruction.distribution_dirac_G ha
    have h := eq_6_37 (η := 1 / 2) hqd (by norm_num) (by norm_num) hg
    rw [hRP, Pissarides.JobDestruction.distribution_dirac_G (by norm_num)] at h
    convert h using 1
    norm_num
  · have hRP : equilibrium_RP (1 / 2) (2 / 5) (1 / 4) 1 = 13 / 20 := by
      unfold equilibrium_RP; norm_num
    obtain ⟨hg, -⟩ := distribution_uniform_hasDerivAt (a := 13 / 20) (by norm_num) (by norm_num)
    rw [← hRP] at hg
    have h := eq_6_37 (η := 1 / 2) hqd (by norm_num) (by norm_num) hg
    rw [hRP, distribution_uniform_G (by norm_num) (by norm_num)] at h
    convert h using 1
    norm_num

/-- Pissarides, p. 162: "Higher unemployment income `z` ... shifts the Beveridge curve out ...
Unemployment unambiguously increases": if `θq(θ)` is strictly increasing, the equilibria at
`x₁ < x₂` (`x = z/p`) have job-finding rates `q^w₂ < q^w₁` and unemployment `u₁ < u₂`. -/
theorem unemp_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hx : x₁ < x₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) <
        θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) ∧
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))) <
        lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))) := by
  obtain ⟨hθ, hα, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂
  have hs₂ := ((equilibrium_iff_H hint hrl hβ1 hc (hq θ₂ hθ₂)).mpr h₂).1
  have hG := jd_G_mono μ hα.le
  have hf12 : θ₂ * q θ₂ < θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  have hqw : θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) <
      θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) := by
    calc θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))
        < θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) :=
          mul_lt_mul_of_pos_right hf12 hs₂
      _ ≤ θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_pos hθ₁ (hq θ₁ hθ₁)).le
  refine ⟨hqw, div_lt_div_of_pos_left hlam ?_ (by linarith)⟩
  have := mul_pos (mul_pos hθ₂ (hq θ₂ hθ₂)) hs₂
  linarith

/-- Pissarides, p. 163: "Higher general productivity `p` ... shifts the Beveridge curve toward the
origin, reducing unemployment": with `z > 0` and `θq(θ)` strictly increasing, `p₁ < p₂` lowers
unemployment. -/
theorem unemp_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hz : 0 < z) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) :
    lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c (z / p₂) θ₂))) <
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c (z / p₁) θ₁))) :=
  (unemp_z hint hrl hlam hβ0 hβ1 hc hq hanti hf (div_lt_div_of_pos_left hz hp₁ hp) hθ₂ hθ₁ h₂
    h₁).2

/-- Pissarides, pp. 162–163: "the effect on vacancies is in general ambiguous" (for `z`, and "as
with changes in unemployment income" for `p`). Two economies with `β = 1/2`, `r = λ = 1/4`,
`c = 1/10`, `q(θ) = 1/(1 + θ)`, comparing `x = z/p`:
(i) `G = δ_1`: at `x = 0` the equilibrium is `θ = 9/2`, `α_r = 9/20`, `u = 11/47`, `v = 99/94`; at
`x = 1/10` it is `θ = 4`, `α_r = 1/2`, `u = 5/21`, `v = 20/21`: vacancies fall.
(ii) `G = ½δ_{2/5} + ½δ_1`: at `x = 9/50`, `θ = 21/10`, `α_r = 39/100`, `u = 31/115`,
`v = 651/1150`; at `x = 23/100`, `θ = 19/10`, `α_r = 21/50`, `u = 29/67`, `v = 551/670`: vacancies
rise. In both, unemployment rises. -/
theorem unemp_v_ambiguous :
    (equilibrium_H (Measure.dirac 1) (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) 0
        (9 / 2) = 0 ∧ equilibrium_RP (1 / 2) (1 / 10) 0 (9 / 2) = 9 / 20 ∧
      equilibrium_H (Measure.dirac 1) (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10)
        (1 / 10) 4 = 0 ∧ equilibrium_RP (1 / 2) (1 / 10) (1 / 10) 4 = 1 / 2 ∧
      (1 / 4 : ℝ) / (1 / 4 + 9 / 2 * (1 + 9 / 2)⁻¹ *
        (1 - jd_G (Measure.dirac 1) (9 / 20))) = 11 / 47 ∧
      (1 / 4 : ℝ) / (1 / 4 + 4 * (1 + 4)⁻¹ * (1 - jd_G (Measure.dirac 1) (1 / 2))) = 5 / 21 ∧
      (4 : ℝ) * (5 / 21) < 9 / 2 * (11 / 47)) ∧
    (equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 0 ∧
      equilibrium_RP (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 39 / 100 ∧
      equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 0 ∧
      equilibrium_RP (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 21 / 50 ∧
      (1 / 4 : ℝ) / (1 / 4 + 21 / 10 * (1 + 21 / 10)⁻¹ *
        (1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2)) (39 / 100)))
          = 31 / 115 ∧
      (1 / 4 : ℝ) / (1 / 4 + 19 / 10 * (1 + 19 / 10)⁻¹ *
        (1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2)) (21 / 50)))
          = 29 / 67 ∧
      (21 : ℝ) / 10 * (31 / 115) < 19 / 10 * (29 / 67)) := by
  have hd₁ := Pissarides.JobDestruction.distribution_dirac_G (R := 9 / 20) (by norm_num)
  have hd₂ := Pissarides.JobDestruction.distribution_dirac_G (R := 1 / 2) (by norm_num)
  have hP₁ := Pissarides.JobDestruction.distribution_dirac_Phi (9 / 20)
  have hP₂ := Pissarides.JobDestruction.distribution_dirac_Phi (1 / 2)
  obtain ⟨hG₃, hΦ₃, -⟩ := distribution_twoPoint_below (a := 2 / 5) (w := 1 / 2) (R := 39 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hG₄, hΦ₄, -⟩ := distribution_twoPoint_above (a := 2 / 5) (w := 1 / 2) (R := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r₁ : equilibrium_RP (1 / 2) (1 / 10) 0 (9 / 2) = 9 / 20 := by
    unfold equilibrium_RP; norm_num
  have r₂ : equilibrium_RP (1 / 2) (1 / 10) (1 / 10) 4 = 1 / 2 := by
    unfold equilibrium_RP; norm_num
  have r₃ : equilibrium_RP (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 39 / 100 := by
    unfold equilibrium_RP; norm_num
  have r₄ : equilibrium_RP (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 21 / 50 := by
    unfold equilibrium_RP; norm_num
  refine ⟨⟨?_, r₁, ?_, r₂, ?_, ?_, by norm_num⟩, ⟨?_, r₃, ?_, r₄, ?_, ?_, by norm_num⟩⟩
  · unfold equilibrium_H; rw [r₁, hP₁]; norm_num
  · unfold equilibrium_H; rw [r₂, hP₂]; norm_num
  · rw [hd₁]; norm_num
  · rw [hd₂]; norm_num
  · unfold equilibrium_H; rw [r₃, hΦ₃]; norm_num
  · unfold equilibrium_H; rw [r₄, hΦ₄]; norm_num
  · rw [hG₃]; norm_num
  · rw [hG₄]; norm_num

/-- Pissarides, p. 162 (correction to "The effect on wages is ambiguous because of three opposing
influences ... It is, however, likely that the direct effect through the wage bargain
dominates"): the direct effect always dominates. At fixed `p > 0`, if `θᵢ` are the equilibria at
`z₁ < z₂`, then every wage `w(α) = (1 − β)z + βp(α + cθ)` (6.28) rises, because
`w(α) = (1 − β)pα_r + βpα` and `α_r` rises (`statics_x`); and the mean wage (6.31)
`w^e = (1 − β)z + βp(α^e + cθ)` rises too, because `α^e` is nondecreasing in `α_r`. -/
theorem unemp_wage_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z₁ z₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hz : z₁ < z₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z₁ / p) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z₂ / p) θ₂ = 0) :
    (∀ a, (1 - β) * z₁ + β * p * (a + c * θ₁) < (1 - β) * z₂ + β * p * (a + c * θ₂)) ∧
      (1 - β) * z₁ + β * p * (distribution_condMean μ (equilibrium_RP β c (z₁ / p) θ₁) + c * θ₁) <
        (1 - β) * z₂ + β * p * (distribution_condMean μ (equilibrium_RP β c (z₂ / p) θ₂) +
          c * θ₂) := by
  have hx : z₁ / p < z₂ / p := div_lt_div_of_pos_right hz hp
  obtain ⟨-, hα, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂
  have d₁ : ∀ a, (1 - β) * z₁ + β * p * (a + c * θ₁) =
      (1 - β) * p * equilibrium_RP β c (z₁ / p) θ₁ + β * p * a := fun a =>
    wages_decomp hp hβ1 rfl
  have d₂ : ∀ a, (1 - β) * z₂ + β * p * (a + c * θ₂) =
      (1 - β) * p * equilibrium_RP β c (z₂ / p) θ₂ + β * p * a := fun a =>
    wages_decomp hp hβ1 rfl
  have hk : 0 < (1 - β) * p := mul_pos (by linarith) hp
  have hlt := mul_lt_mul_of_pos_left hα hk
  refine ⟨fun a => by rw [d₁, d₂]; linarith, ?_⟩
  rw [d₁, d₂]
  have hs₂ := ((equilibrium_iff_H hint hrl hβ1 hc (hq θ₂ hθ₂)).mpr h₂).1
  rw [jd_one_sub_G] at hs₂
  have hm := distribution_condMean_mono hint hα.le hs₂
  have := mul_le_mul_of_nonneg_left hm (mul_pos hβ0 hp).le
  linarith

/-- Pissarides, p. 163: "Wages now are unambiguously higher, since both the direct effect through
`p` and the indirect effect through tightness are positive": with `z > 0`, if `θᵢ` are the
equilibria at `p₁ < p₂`, then every wage `w(α) = (1 − β)z + βp(α + cθ)` with `α ≥ 0` rises. -/
theorem unemp_wage_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hz : 0 < z)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) {a : ℝ} (ha : 0 ≤ a) :
    (1 - β) * z + β * p₁ * (a + c * θ₁) < (1 - β) * z + β * p₂ * (a + c * θ₂) := by
  obtain ⟨hθ, -⟩ := statics_p hint hrl hβ0 hβ1 hc hq hanti hz hp₁ hp hθ₁ hθ₂ h₁ h₂
  have h1 : a + c * θ₁ < a + c * θ₂ := by nlinarith
  have h2 : 0 < a + c * θ₁ := by have := mul_pos hc hθ₁; linarith
  have h3 : p₁ * (a + c * θ₁) < p₂ * (a + c * θ₂) := by nlinarith
  nlinarith

/-- Pissarides, p. 163 (correction): "Wages now are unambiguously higher" holds for each wage
(`unemp_wage_p`) but not for the mean wage `w^e = (1 − β)z + βp(α^e + cθ)` (6.31), which also
carries the composition effect through `α^e`. With `G = ½δ_{2/5} + ½δ_1`, `β = 1/2`,
`r = λ = 1/4`, `c = 1/10`, `q(θ) = 1/(1 + θ)` and `z = 23/100`: at `p = 1` the equilibrium is
`θ = 19/10`, `α_r = 21/50`, `α^e = 1` and `w^e = 71/100`; at `p = 23/18` it is `θ = 21/10`,
`α_r = 39/100`, `α^e = 7/10` and `w^e = 2507/3600 < 71/100`. -/
theorem unemp_meanwage_p_counterexample :
    equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10) = 0 ∧
      equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) ((23 / 100) / (23 / 18))
          (21 / 10) = 0 ∧
      (1 - 1 / 2) * (23 / 100) + 1 / 2 * 1 *
          (distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
            (equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10)) + 1 / 10 * (19 / 10)) =
        71 / 100 ∧
      (1 - 1 / 2) * (23 / 100) + 1 / 2 * (23 / 18) *
          (distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
            (equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / (23 / 18)) (21 / 10)) +
              1 / 10 * (21 / 10)) = 2507 / 3600 ∧
      (2507 / 3600 : ℝ) < 71 / 100 := by
  obtain ⟨-, hΦ₃, hm₃⟩ := distribution_twoPoint_below (a := 2 / 5) (w := 1 / 2) (R := 39 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, hΦ₄, hm₄⟩ := distribution_twoPoint_above (a := 2 / 5) (w := 1 / 2) (R := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r₃ : equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / (23 / 18)) (21 / 10) = 39 / 100 := by
    unfold equilibrium_RP; norm_num
  have r₄ : equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10) = 21 / 50 := by
    unfold equilibrium_RP; norm_num
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · unfold equilibrium_H; rw [r₄, hΦ₄]; norm_num
  · unfold equilibrium_H; rw [r₃, hΦ₃]; norm_num
  · rw [r₄, hm₄]; norm_num
  · rw [r₃, hm₃]; norm_num

/-- Pissarides, (6.38), p. 163: "Substitution of `α_r` from (6.33) into (6.4) and differentiation
with respect to `β`": along a solution path `θ(s)`, `α(s) = x + s/(1 − s)·cθ(s)` differentiable at
`t < 1`, with `q` differentiable at `θ(t)` (elasticity `η`) and `G′ = g` at `α(t)`, the
job-finding rate `q^w(s) = θ(s)q(θ(s))[1 − G(α(s))]` has derivative
`(∂q^w/∂θ)θ′ − θq(θ)g·cθ/(1 − β)²`, where
`∂q^w/∂θ = q(θ)(1 − η)[1 − G(α_r)] − θq(θ)g·βc/(1 − β)` is (6.37). -/
theorem eq_6_38 {μ : Measure ℝ} {q θ α : ℝ → ℝ} {c x q' θ' η g t : ℝ} (ht1 : t < 1)
    (hθd : HasDerivAt θ θ' t) (hqd : HasDerivAt q q' (θ t)) (hq : q (θ t) ≠ 0)
    (hη : η = -(θ t) * q' / q (θ t)) (hg : HasDerivAt (jd_G μ) g (α t))
    (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s) :
    HasDerivAt (fun s => θ s * q (θ s) * (1 - jd_G μ (α s)))
      ((q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))) * θ' -
        θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2)) t := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have hb : HasDerivAt (fun s => s / (1 - s)) (1 / (1 - t) ^ 2) t := by
    have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h1t
    convert this using 1
    field_simp
    ring
  have hαd : HasDerivAt α (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ') t := by
    have := ((hb.mul_const c).mul hθd).const_add x
    rw [show α = fun s => x + s / (1 - s) * c * θ s from funext hRP]
    convert this using 1
  have hG : HasDerivAt (fun s => 1 - jd_G μ (α s))
      (-(g * (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ'))) t :=
    (hg.comp t hαd).const_sub 1
  have hf : HasDerivAt (fun s => θ s * q (θ s)) (θ' * q (θ t) + θ t * (q' * θ')) t :=
    hθd.mul (hqd.comp t hθd)
  convert hf.mul hG using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, p. 163: "Now the partial with respect to `θ` has been assumed to be positive in
(6.37) ... The effect of `β` on `θ` is always negative, so the first term on the right-hand side
of (6.38) is negative. The second term is also negative, implying that the probability of
leaving unemployment is always lower at higher labor share. Unemployment is therefore always
higher." Under the hypotheses of `eq_6_36` (so `θ′ < 0`), with `G′ = g ≥ 0` at `α_r` and
`∂q^w/∂θ > 0` (6.37), the job-finding rate falls and `u = λ/(λ + q^w)` rises with `β`. -/
theorem unemp_beta_u {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam c x q' θ' α' η g t : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) (hθd : HasDerivAt θ θ' t)
    (hαd : HasDerivAt α α' t) (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 ≤ η) (hg : HasDerivAt (jd_G μ) g (α t)) (hg0 : 0 ≤ g)
    (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s)
    (hJC : ∀ s, (1 - s) * jd_Phi μ (α s) = (r + lam) * c / q (θ s))
    (hslope : 0 < q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))) :
    ∃ dqw dlam, dqw < 0 ∧ 0 < dlam ∧
      HasDerivAt (fun s => θ s * q (θ s) * (1 - jd_G μ (α s))) dqw t ∧
      HasDerivAt (fun s => lam / (lam + θ s * q (θ s) * (1 - jd_G μ (α s)))) dlam t := by
  obtain ⟨-, hθ', -, -⟩ := eq_6_36 hint hrl ht0 ht1 hc hθd hαd hqd hθ hq hatom hpos hη hη0 hRP hJC
  have h38 := eq_6_38 ht1 hθd hqd hq.ne' hη hg hRP
  set S := q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))
  set dqw := S * θ' - θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2) with hdqw
  have h1t : 0 < 1 - t := by linarith
  have hneg : dqw < 0 := by
    have h1 : S * θ' < 0 := mul_neg_of_pos_of_neg hslope hθ'
    have h2 : 0 ≤ θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2) := by positivity
    linarith
  set qw := θ t * q (θ t) * (1 - jd_G μ (α t)) with hqw
  have hqw0 : 0 < qw := by positivity
  have hden : lam + qw ≠ 0 := by linarith
  have hu := (hasDerivAt_const t lam).div ((hasDerivAt_const t lam).add h38) hden
  refine ⟨dqw, (0 * (lam + qw) - lam * (0 + dqw)) / (lam + qw) ^ 2, hneg, ?_, h38, hu⟩
  have : 0 < -(lam * dqw) := by nlinarith
  apply div_pos _ (by positivity)
  linarith

end Pissarides.StochasticMatchings
