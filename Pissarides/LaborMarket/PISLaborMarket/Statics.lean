/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISLaborMarket.Equilibrium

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
