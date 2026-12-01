/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISEfficiency.ReturnToSearch
import PISStochasticMatchings.Equilibrium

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
