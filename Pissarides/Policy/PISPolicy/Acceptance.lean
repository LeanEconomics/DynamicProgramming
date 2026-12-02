/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Wages
import PISStochasticMatchings.Statics
import PISStochasticMatchings.Matching

/-!
# §9.6: stochastic job matchings with policy

Pissarides, §9.6, pp. 222–225. Match productivity `α` is drawn from `G` (a probability measure
`μ`), matches with `α < α_r` are rejected, and there are an employment subsidy `a`, the wage tax
(9.1) and benefits (no hiring subsidies or firing taxes). With the benefit (9.22) the model is
Chapter 6's with `z/p` replaced by the policy ratio
`x = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ` (`acceptance_x`).

* `eq_9_41_44`, `eq_9_42`: the reservation rules (9.41)–(9.44).
* `eq_9_45`: `α_r = x + βcθ/(1 − β)`, Chapter 6's `RP` line (6.33) at the policy ratio `x`.
* `acceptance_x_mono`: `x` falls with `τ` and `a`, rises with `ρ` (when `p + τ > 0`) and with
  `t` (when `z > 0`) (p. 223).
* `eq_9_46`, `acceptance_JC_printed`: the job creation condition (9.46) is (6.34) at `x`, and is
  derived from free entry.
* `acceptance_statics`: in equilibrium a higher `x` (`ρ`, `t`) lowers `θ` and raises `α_r`; a
  lower `x` (`τ`, `a`) raises `θ` and lowers `α_r` (Chapter 6's `statics_x`).
* `eq_9_47`, `acceptance_u`, `acceptance_beveridge_shift`: the Beveridge curve (9.47); when `x`
  falls unemployment falls strictly; at given `θ` the curve shifts out (weakly) when `x` rises.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.StochasticMatchings

/-- Pissarides, (9.45), p. 223: the policy ratio `x = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ`, which
replaces Chapter 6's `z/p`. -/
noncomputable def acceptance_x (z p t ρ τ a : ℝ) : ℝ :=
  z / (p * (1 - t)) - (a + (1 - ρ) * τ) / p + ρ

/-- Pissarides, (9.42), p. 222: with expected worker surplus `S_W`, the sharing rule with taxes
`(1 − β)S_W = β(1 − t)S_J` and free entry `q(θ)S_J = pc`, (9.6) gives
`rU = z + b + β(1 − t)pcθ/(1 − β)`. -/
theorem eq_9_42 {r β p c z t b θ qθ U SW SJ : ℝ} (hβ1 : β < 1)
    (h6 : r * U = z + b + θ * qθ * SW) (hN : (1 - β) * SW = β * (1 - t) * SJ)
    (hfe : qθ * SJ = p * c) : r * U = z + b + β * (1 - t) / (1 - β) * p * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h6]
  field_simp
  linear_combination θ * qθ * hN + β * (1 - t) * θ * hfe

/-- Pissarides, (9.41)–(9.44), pp. 222–223: the marginal match covers its cost,
`pα_r + a − w(α_r) = 0` (9.41), and pays the reservation wage, `(1 − t)[w(α_r) + τ] = rU` with
`rU` from (9.42) (9.43); hence (9.44) `pα_r = (z + b)/(1 − t) − τ − a + βpcθ/(1 − β)`. -/
theorem eq_9_41_44 {β p c z t b τ a θ αr wr : ℝ} (ht : t < 1) (h41 : p * αr + a - wr = 0)
    (h43 : (1 - t) * (wr + τ) = z + b + β * (1 - t) / (1 - β) * p * c * θ) :
    p * αr = (z + b) / (1 - t) - τ - a + β / (1 - β) * p * c * θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have hw : wr = (z + b) / (1 - t) - τ + β / (1 - β) * p * c * θ := by
    field_simp
    linear_combination h43
  linarith

/-- Pissarides, (9.45), p. 223: "Suppose now that unemployment compensation is defined as in
(9.22) ... we obtain" `α_r = z/(p(1 − t)) − (a + (1 − ρ)τ)/p + ρ + βcθ/(1 − β)`, i.e.
`α_r = RP(θ)` at the policy ratio `x`. -/
theorem eq_9_45 {β p c z t ρ τ a θ αr b : ℝ} (hp : p ≠ 0) (ht : t < 1)
    (h44 : p * αr = (z + b) / (1 - t) - τ - a + β / (1 - β) * p * c * θ)
    (h22 : b = ρ * (1 - t) * (p + τ)) :
    αr = equilibrium_RP β c (acceptance_x z p t ρ τ a) θ := by
  have h1t : (1 - t) ≠ 0 := by linarith
  unfold equilibrium_RP acceptance_x
  rw [h22] at h44
  have e : αr = ((z + ρ * (1 - t) * (p + τ)) / (1 - t) - τ - a +
      β / (1 - β) * p * c * θ) / p := by
    rw [← h44]; field_simp
  rw [e]
  field_simp
  ring

/-- Pissarides, p. 223: "The reservation productivity falls with the tax subsidy `τ` and the
employment subsidy `a` ... The marginal tax rate and unemployment compensation raise the
reservation productivity": the policy ratio `x` strictly falls with `a` and with `τ` (`ρ < 1`),
and strictly rises with `ρ` (when `p + τ > 0`) and with `t` (when `z > 0`, `t' < 1`), for
`p > 0`. -/
theorem acceptance_x_mono {z p t ρ τ a a' τ' ρ' t' : ℝ} (hp : 0 < p) :
    (a < a' → acceptance_x z p t ρ τ a' < acceptance_x z p t ρ τ a) ∧
      (ρ < 1 → τ < τ' → acceptance_x z p t ρ τ' a < acceptance_x z p t ρ τ a) ∧
      (0 < p + τ → ρ < ρ' → acceptance_x z p t ρ τ a < acceptance_x z p t ρ' τ a) ∧
      (0 < z → t < t' → t' < 1 → acceptance_x z p t ρ τ a < acceptance_x z p t' ρ τ a) := by
  unfold acceptance_x
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · have : (a + (1 - ρ) * τ) / p < (a' + (1 - ρ) * τ) / p :=
      div_lt_div_of_pos_right (by linarith) hp
    linarith
  · have : (a + (1 - ρ) * τ) / p < (a + (1 - ρ) * τ') / p :=
      div_lt_div_of_pos_right (by nlinarith) hp
    linarith
  · have e : -((a + (1 - ρ') * τ) / p) + ρ' - (-((a + (1 - ρ) * τ) / p) + ρ) =
        (ρ' - ρ) * (p + τ) / p := by field_simp; ring
    have : 0 < (ρ' - ρ) * (p + τ) / p := div_pos (mul_pos (by linarith) h1) hp
    linarith
  · have : z / (p * (1 - t)) < z / (p * (1 - t')) :=
      div_lt_div_of_pos_left h1 (mul_pos hp (by linarith))
        (mul_lt_mul_of_pos_left (by linarith) hp)
    linarith

/-- Pissarides, (9.46), p. 224: the job creation condition generalising (6.34),
`(1 − β)(α^e + (a + (1 − ρ)τ)/p − ρ − z/(p(1 − t))) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)]) = 0`, is
Chapter 6's `equilibrium_JC` at the policy ratio `x`. -/
theorem acceptance_JC_printed {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c z p t ρ τ a θ αr : ℝ} :
    equilibrium_JC μ q r lam β c (acceptance_x z p t ρ τ a) θ αr =
      (1 - β) * (distribution_condMean μ αr + (a + (1 - ρ) * τ) / p - ρ - z / (p * (1 - t))) -
        β * c * θ - (r + lam) * c / (q θ * (1 - jd_G μ αr)) := by
  unfold equilibrium_JC acceptance_x; ring

/-- Pissarides, (9.46), p. 224, from free entry: if the job value satisfies
`(r + λ)J(α) = pα + a − w(α)`, wages satisfy `w(α) − w(α_r) = βp(α − α_r)`, the marginal match
covers its cost (9.41), and a vacancy breaks even, `q(θ)∫_{α > α_r} J dG = pc`, then
`(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)`; at `α_r = RP(θ)` with `G(α_r) < 1` this is (9.46). -/
theorem eq_9_46 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {J w : ℝ → ℝ} {r lam β p c z t ρ τ a θ : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (hrl : 0 < r + lam) (hq : 0 < q θ)
    (hJ : ∀ α, (r + lam) * J α = p * α + a - w α)
    (hw : ∀ α, w α - w (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) =
      β * p * (α - equilibrium_RP β c (acceptance_x z p t ρ τ a) θ))
    (h41 : p * equilibrium_RP β c (acceptance_x z p t ρ τ a) θ + a -
      w (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) = 0)
    (hfe : q θ * ∫ s in Set.Ioi (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ), J s ∂μ =
      p * c)
    (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ)) :
    equilibrium_JC μ q r lam β c (acceptance_x z p t ρ τ a) θ
      (equilibrium_RP β c (acceptance_x z p t ρ τ a) θ) = 0 := by
  set αr := equilibrium_RP β c (acceptance_x z p t ρ τ a) θ
  have hJα : ∀ α, J α = (1 - β) * p / (r + lam) * (α - αr) := by
    intro α
    have := hJ α
    field_simp
    linear_combination this - hw α + h41
  have hint' : IntegrableOn (fun s => s - αr) (Set.Ioi αr) μ :=
    (hint.sub (integrable_const αr)).integrableOn
  have hI : ∫ s in Set.Ioi αr, J s ∂μ = (1 - β) * p / (r + lam) * jd_Phi μ αr := by
    rw [show (fun s => J s) = fun s => (1 - β) * p / (r + lam) * (s - αr) from funext hJα,
      integral_const_mul, ← jd_Phi_eq_setIntegral]
  rw [hI] at hfe
  refine (equilibrium_integral_form hint (by linarith) hq.ne' hpos).mpr ?_
  have hp' := hp.ne'
  field_simp
  field_simp at hfe
  linear_combination hfe

/-- Pissarides, pp. 223–225: "the replacement rate raises the reservation productivity and the
tax subsidy reduces it ... Employment subsidies reduce the reservation productivity. The marginal
tax rate increases the reservation productivity", and the job creation effects of Figure 9.3. If
`θᵢ > 0` are the equilibria (9.45)–(9.46) (in integral form, `H = 0`) at policy ratios
`x₁ < x₂`, then `θ₂ < θ₁` and `α_r` rises (by less than `x`); `acceptance_x_mono` gives the
instruments that raise or lower `x`. -/
theorem acceptance_statics {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hx : x₁ < x₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0) (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₂ :=
  ⟨(statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂).1,
    (statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂).2.1⟩

/-- Pissarides, (9.47), p. 224: the Beveridge curve `u = λ/(λ + θq(θ)[1 − G(α_r)])` (Chapter 6's
(6.5)). -/
theorem eq_9_47 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 < θ * q θ * (1 - jd_G μ ar)) :
    (lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
        u = lam / (lam + θ * q θ * (1 - jd_G μ ar))) ∧
      0 < lam / (lam + θ * q θ * (1 - jd_G μ ar)) ∧
      lam / (lam + θ * q θ * (1 - jd_G μ ar)) < 1 :=
  eq_6_5 hlam hf

/-- Pissarides, p. 224: "Hence the Beveridge curve shifts out when the replacement rate or tax
rate rise, and it shifts in when the tax subsidy or the employment subsidy rise": at given
`θ`, a higher policy ratio `x` raises `α_r = RP(θ)` and does not lower unemployment in (9.47)
(strictly higher when `G` has mass between the two reservation productivities). -/
theorem acceptance_beveridge_shift {q : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam β c θ x₁ x₂ : ℝ} (hlam : 0 < lam) (hθq : 0 ≤ θ * q θ) (hx : x₁ ≤ x₂) :
    equilibrium_RP β c x₁ θ ≤ equilibrium_RP β c x₂ θ ∧
      lam / (lam + θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₁ θ))) ≤
        lam / (lam + θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ))) := by
  have hRP : equilibrium_RP β c x₁ θ ≤ equilibrium_RP β c x₂ θ := by
    unfold equilibrium_RP; linarith
  refine ⟨hRP, ?_⟩
  have hG := jd_G_mono μ hRP
  have hG₂ := jd_G_mem μ (equilibrium_RP β c x₂ θ)
  have h0 : 0 ≤ θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ)) :=
    mul_nonneg hθq (by linarith)
  have hle : θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₂ θ)) ≤
      θ * q θ * (1 - jd_G μ (equilibrium_RP β c x₁ θ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hθq
  exact div_le_div_of_nonneg_left hlam.le (by linarith) (by linarith)

/-- Pissarides, pp. 224–225: "Unemployment unambiguously falls" with the tax subsidy and with
employment subsidies: if `θᵢ > 0` are the equilibria at `x₂ < x₁` and `θq(θ)` is strictly
increasing, steady-state unemployment (9.47) is strictly lower at `x₂`. -/
theorem acceptance_u {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hlam : 0 < lam) (hrl : 0 < r + lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hx : x₂ < x₁) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))) <
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))) := by
  obtain ⟨hθ, hα⟩ := acceptance_statics hint hrl hβ0 hβ1 hc hq hanti hx hθ₂ hθ₁ h₂ h₁
  have hΦ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  rw [jd_Phi_pos_iff_real hint, ← jd_one_sub_G] at hΦ
  have hG := jd_G_mono μ hα.le
  have hf := hmono hθ₁ hθ₂ hθ
  simp only at hf
  have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  have hlt : θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) <
      θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) := by
    calc θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))
        < θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) :=
          mul_lt_mul_of_pos_right hf hΦ
      _ ≤ θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h0 : 0 < θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) := mul_pos hf₁ hΦ
  exact div_lt_div_of_pos_left hlam (by linarith) (by linarith)

end Pissarides.Policy
