/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISOnTheJobSearch.SearchCost

/-!
# §4.5: higher labour productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.5, pp. 119–120. Productivity `p`
enters the block (4.44), (4.47), (4.55) only through `z/p` and `σ/p`.

* `productivity_sigma_zero`: at `σ = 0` the job creation condition does not involve `p` or `z`
  and the job destruction condition involves only `z/p`, so higher `p` has the effects of lower
  `z` (p. 119).
* `productivity_p`: at `σ = 0`, higher `p` (or lower `z`) strictly lowers `R` and raises `θ`;
  `productivity_gap_widens`: the search range `S − R` widens; `productivity_u_falls`:
  unemployment falls (p. 119).
* `productivity_quit_rises`: the quit rate (4.59) rises whenever `G(S) − G(R)` does not fall, in
  particular for the uniform distribution (`productivity_uniform_gap`).
* `productivity_e_counterexample`: the number of employed job seekers `e` can fall when `p`
  rises (an explicit pair of equilibria), so "both the number of workers who search on the job
  and the job-to-job quit rate increase" is false for `e` in general.
* `productivity_wages`: higher `p` raises wages everywhere, more in jobs without search (p. 120).
* `productivity_sigma_pos`: with `σ > 0` higher `p` also lowers `σ/p`, and the effects are
  reinforced: `θ` weakly rises and `R` strictly falls (p. 120).
* `productivity_vacancy_chain`: unemployment depends on `(R, θ)` only, while vacancies
  `v = θ(u + e)` rise one for one with `θ` times the employed job seekers (p. 120).

Not formalised: the remark on the dynamic adjustment path (p. 120), which the book does not
analyse.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, p. 119: "For `σ = 0`, the influence of productivity on equilibrium is the same as
in the model without on-the-job search. It is also the same as the influence of unemployment
income `z`, but in the opposite direction": at `σ = 0`, (4.47) does not involve `p` or `z`, and
(4.55) depends on `z/p` only. -/
theorem productivity_sigma_zero {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ R θ : ℝ}
    (hz : z₁ / p₁ = z₂ / p₂) :
    (eqm_JC q r lam β c p₁ 0 R θ ↔ eqm_JC q r lam β c p₂ 0 R θ) ∧
      (eqm_JD μ q r lam β c p₁ z₁ 0 R θ ↔ eqm_JD μ q r lam β c p₂ z₂ 0 R θ) := by
  have hK : eqm_K β c p₁ 0 θ = eqm_K β c p₂ 0 θ := by unfold eqm_K; simp
  refine ⟨by simp [eqm_JC], ?_⟩
  unfold eqm_JD
  rw [hK, add_zero, add_zero, hz]

/-- Pissarides, p. 119: "For `σ = 0`, either higher `p` or lower `z` shifts the job destruction line
(4.55) down and to the right (figure 4.2). Equilibrium `R` is lower ... and equilibrium `θ` is
higher": for equilibria at `σ = 0` with `z₂/p₂ < z₁/p₁` (hypotheses of `eqm_compare`),
`R₂ < R₁` and `θ₁ < θ₂`. -/
theorem productivity_p {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z₁ z₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hz : z₂ / p₂ < z₁ / p₁)
    (hC₁ : eqm_JC q r lam β c p₁ 0 R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z₁ 0 R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ 0 R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z₂ 0 R₂ θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  obtain ⟨h1, h2⟩ := eqm_compare_strict hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ hz
    (by simp) hC₂ hD₂ hC₁ hD₁
  exact ⟨h2, h1⟩

/-- Pissarides, p. 119: "From (4.44) we also find that the range of productivities over which
search is taking place widens because of the rise in `θ`": at `σ = 0`,
`S − R = (r + λ + θq(θ))βc/((1 − β)q(θ))` is strictly increasing in `θ` (for `q` positive and
strictly decreasing, `θq(θ)` nondecreasing, `0 < β < 1`, `c > 0`, `r + λ > 0`). -/
theorem productivity_gap_widens {q : ℝ → ℝ} {r lam β c p θ₁ θ₂ R₁ R₂ : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    eqm_S q r lam β c p 0 R₁ θ₁ - R₁ < eqm_S q r lam β c p 0 R₂ θ₂ - R₂ := by
  have hθ₂ : 0 < θ₂ := by linarith
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hqq : q θ₂ < q θ₁ := hanti hθ₁ hθ₂ hθ
  have hxx : θ₁ * q θ₁ ≤ θ₂ * q θ₂ := hf hθ₁ hθ₂ hθ.le
  unfold eqm_S
  simp only [zero_div, sub_zero, add_sub_cancel_left]
  have hk : 0 < β / (1 - β) * c := mul_pos (div_pos hβ0 (by linarith)) hc
  have h1 : β / (1 - β) * c / q θ₁ < β / (1 - β) * c / q θ₂ :=
    div_lt_div_of_pos_left hk hq₂ hqq
  have hx₁ : 0 < r + lam + θ₁ * q θ₁ := by have := mul_pos hθ₁ hq₁; linarith
  calc (r + lam + θ₁ * q θ₁) * (β / (1 - β) * c / q θ₁)
      < (r + lam + θ₁ * q θ₁) * (β / (1 - β) * c / q θ₂) := mul_lt_mul_of_pos_left h1 hx₁
    _ ≤ (r + lam + θ₂ * q θ₂) * (β / (1 - β) * c / q θ₂) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hk hq₂).le

/-- Pissarides, p. 119: "Unemployment therefore falls": `λG(R)/(λG(R) + θq(θ))` falls when `G(R)`
falls and `θq(θ)` rises (`cost_u_rises` read in reverse). -/
theorem productivity_u_falls {lam G₁ G₂ f₁ f₂ : ℝ} (hlam : 0 ≤ lam) (hG2 : 0 ≤ G₂)
    (hG : G₂ ≤ G₁) (hf₁ : 0 < f₁) (hf : f₁ ≤ f₂) :
    lam * G₂ / (lam * G₂ + f₂) ≤ lam * G₁ / (lam * G₁ + f₁) :=
  cost_u_rises hlam hG2 hG hf₁ hf

/-- Pissarides, p. 119: "both ... the job-to-job quit rate increase": the quit rate (4.59),
`λ[G(S) − G(R)]θq(θ)/(λ + θq(θ))`, rises when `θq(θ)` rises and `G(S) − G(R) ≥ 0` does not fall. -/
theorem productivity_quit_rises {lam f₁ f₂ D₁ D₂ : ℝ} (hlam : 0 ≤ lam) (hf₁ : 0 < f₁)
    (hf : f₁ ≤ f₂) (hD1 : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    lam * D₁ * (f₁ / (lam + f₁)) ≤ lam * D₂ * (f₂ / (lam + f₂)) :=
  cost_quit_falls hlam hf₁ hf hD1 hD

/-- Pissarides, p. 119, for the uniform distribution on `[0, 1]`: `G(S) − G(R) = S − R` when
`0 ≤ R ≤ S ≤ 1`, so the widening of `S − R` (`productivity_gap_widens`) raises `G(S) − G(R)`, and
then the quit rate rises (`productivity_quit_rises`). -/
theorem productivity_uniform_gap {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) (hS : S ≤ 1) :
    jd_G (volume.restrict (Set.Icc (0 : ℝ) 1)) S - jd_G (volume.restrict (Set.Icc (0 : ℝ) 1)) R =
      S - R := by
  have e : ∀ x : ℝ, x ≤ 1 → Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := fun x h1 => by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h2, h3, -⟩; exact ⟨h3, h2⟩
    · rintro ⟨h2, h3⟩; exact ⟨h3, h2, by linarith⟩
  unfold jd_G
  rw [measureReal_restrict_apply measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
    e S hS, e R (le_trans hRS hS), Real.volume_real_Icc, Real.volume_real_Icc,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- Pissarides, p. 119 (a false claim): "both the number of workers who search on the job and the
job-to-job quit rate increase. Because the rate of employment, `1 − u`, increases, the number of
employed job seekers ... must also be higher". Counterexample with `σ = 0`, the data of
`cost_e_counterexample` and `p = 1`: lowering `z` from `217/512` to `140243/357760` (equivalently,
by `productivity_sigma_zero`, raising `p`) moves the equilibrium from `R₁ = 1/4`, `θ₁ = 10`,
`S₁ = 3/4` to `R₂ = 1/5`, `θ₂ = 11`, `S₂ = 59/80`; no mass of `G` lies between the old and new
thresholds, so `G(S) − G(R)` and `G(R)` are unchanged, the quit rate rises
(`6721/81600 < 73931/877600`) but `e` falls from `13442/48705` to `6210204/22913039`. -/
theorem productivity_e_counterexample :
    let q : ℝ → ℝ := fun θ => 13 / 25 / (10 + θ)
    eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (217 / 512) 0 (1 / 4) 10 ∧
      eqm_JC q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 5) 11 ∧
      eqm_JD cost_mu q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 (140243 / 357760) 0 (1 / 5) 11 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 4) 10 = 3 / 4 ∧
      eqm_S q (1 / 100) (1 / 4) (1 / 2) (1 / 40) 1 0 (1 / 5) 11 = 59 / 80 ∧
      (1 / 4) * (jd_G cost_mu (3 / 4) - jd_G cost_mu (1 / 4)) *
          (10 * q 10 / (1 / 4 + 10 * q 10)) = 6721 / 81600 ∧
      (1 / 4) * (jd_G cost_mu (59 / 80) - jd_G cost_mu (1 / 5)) *
          (11 * q 11 / (1 / 4 + 11 * q 11)) = 73931 / 877600 ∧
      cost_e cost_mu (1 / 4) (10 * q 10) (1 / 4) (3 / 4) = 13442 / 48705 ∧
      cost_e cost_mu (1 / 4) (11 * q 11) (1 / 5) (59 / 80) = 6210204 / 22913039 ∧
      (6721 / 81600 : ℝ) < 73931 / 877600 ∧ (6210204 / 22913039 : ℝ) < 13442 / 48705 := by
  intro q
  have hL : ∀ x K R : ℝ, option_Lam cost_mu (1 / 100) (1 / 4) x K R =
      123 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 0 +
      517 / 800 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) (1 / 2) +
      1 / 5 * option_h (1 / (1 / 100 + 1 / 4 + x)) (1 / (1 / 100 + 1 / 4)) R (R + K) 1 :=
    fun x K R => by unfold option_Lam option_H; rw [cost_mu_integral]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_JC, q]; norm_num
  · unfold eqm_JD; rw [hL]; simp only [q, eqm_K, option_h]; norm_num [max_def]
  · simp only [eqm_S, q]; norm_num
  · simp only [eqm_S, q]; norm_num
  · simp only [cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num
  · simp only [cost_e, cost_mu_G, q, Set.indicator]; norm_num

/-- Pissarides, p. 120: "higher productivity implies higher wages everywhere, with wages in high
productivity jobs increasing by more": with `p₁ < p₂`, `θ₁ ≤ θ₂`, `β > 0`, `c > 0`, `x ≥ 0`,
`θ₁ > 0`, both wages (4.27) and (4.28) rise, and the rise of `wⁿˢ(x)` exceeds that of `wˢ(x)`. -/
theorem productivity_wages {β c z σ p₁ p₂ θ₁ θ₂ x : ℝ} (hβ0 : 0 < β) (hc : 0 < c) (hx : 0 ≤ x)
    (hθ₁ : 0 < θ₁) (hp : p₁ < p₂) (hp₁ : 0 < p₁) (hθ : θ₁ ≤ θ₂) :
    (1 - β) * z + β * p₁ * (x + c * θ₁) < (1 - β) * z + β * p₂ * (x + c * θ₂) ∧
      (1 - β) * (z + σ) + β * p₁ * x ≤ (1 - β) * (z + σ) + β * p₂ * x ∧
      (1 - β) * (z + σ) + β * p₂ * x - ((1 - β) * (z + σ) + β * p₁ * x) <
        (1 - β) * z + β * p₂ * (x + c * θ₂) - ((1 - β) * z + β * p₁ * (x + c * θ₁)) := by
  have h1 : p₁ * θ₁ < p₂ * θ₂ := by nlinarith
  have h2 : 0 < β * c := mul_pos hβ0 hc
  have h3 : p₁ * x ≤ p₂ * x := mul_le_mul_of_nonneg_right hp.le hx
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

/-- Pissarides, p. 120: "when `σ > 0` and the higher productivity reduces the search costs relative
to the rewards from work, the results described here are reinforced": for `p₁ < p₂` with `z ≥ 0`,
`σ > 0` (so `z/p` weakly and `σ/p` strictly fall), `θ₁ ≤ θ₂` and `R₂ < R₁` (hypotheses of
`eqm_compare`). -/
theorem productivity_sigma_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c p₁ p₂ z σ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hz : 0 ≤ z) (hσ : 0 < σ)
    (hC₁ : eqm_JC q r lam β c p₁ σ R₁ θ₁) (hD₁ : eqm_JD μ q r lam β c p₁ z σ R₁ θ₁)
    (hC₂ : eqm_JC q r lam β c p₂ σ R₂ θ₂) (hD₂ : eqm_JD μ q r lam β c p₂ z σ R₂ θ₂) :
    θ₁ ≤ θ₂ ∧ R₂ < R₁ := by
  have hp₂ : 0 < p₂ := by linarith
  have hzp : z / p₂ ≤ z / p₁ := div_le_div_of_nonneg_left hz hp₁ hp.le
  have hsp : σ / p₂ < σ / p₁ := div_lt_div_of_pos_left hσ hp₁ hp
  obtain ⟨h1, h2⟩ := eqm_compare hint hr hlam hβ0 hβ1 hc hq hanti hf hθ₂ hθ₁ hzp hsp.le
    hC₂ hD₂ hC₁ hD₁
  exact ⟨h1, by linarith⟩

/-- Pissarides, p. 120: "because (4.47) and (4.55) are locally independent of `S`, the increased
search activity by the employed ... does not influence the final effect on unemployment (which is
fully determined by `R` and `θ`). It obviously influences the effect that `p` has on vacancies,
because `v = θ(e + u)`": at given `R` and `θ` unemployment (4.57) does not involve `e`, while
vacancies `v = θ(u + e)` rise by `θ` per additional employed job seeker ("vacancy chains"). -/
theorem productivity_vacancy_chain {θ u e₁ e₂ : ℝ} (hθ : 0 < θ) (he : e₁ < e₂) :
    θ * (u + e₂) - θ * (u + e₁) = θ * (e₂ - e₁) ∧ θ * (u + e₁) < θ * (u + e₂) :=
  ⟨by ring, mul_lt_mul_of_pos_left (by linarith) hθ⟩

end Pissarides.OnTheJobSearch
