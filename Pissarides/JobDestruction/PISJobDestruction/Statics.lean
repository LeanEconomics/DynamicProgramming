/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Equilibrium
import PISJobDestruction.Flows

/-!
# §2.3: productivity, unemployment income, additive shifts and mismatch

Pissarides, §2.3, pp. 46–50 and 55–56. These comparative statics are proved globally, by
comparing two equilibria (no differentiability is needed): when only the job destruction curve
moves, `R` and `θ` move in opposite directions; when only the job creation curve moves, they move
in the same direction.

* `statics_JD_shift`, `statics_JD_shift_gen`: a downward shift of the job destruction curve
  (with the job creation curve fixed) lowers `R` and raises `θ`.
* `statics_p`: higher `p` (with `z` fixed) lowers `R`, raises `θ`, lowers the job destruction
  rate `λG(R)`, raises the job creation rate at given `u`, and lowers steady-state unemployment
  (p. 48); `statics_z`: higher `z` has the opposite effects (p. 49).
* `eq_2_20`, `statics_additive`: with productivities `x + h` (2.20) the job creation condition is
  unchanged and the job destruction condition is (2.15) with `z/p − h`; a higher `h` has the
  effects of a higher `p` (p. 50).
* `statics_mismatch`: lower matching efficiency (`q ↦ Aq`, `A` lower) lowers `θ` and `R` and the
  job destruction rate (p. 55).
* `statics_rho`: with `z = ρE[w | x ≥ R]`, a higher replacement rate `ρ` raises `R` and lowers `θ`
  (p. 49), provided the left-hand side of (2.19) is nondecreasing in `R`;
  `statics_rho_instance`: this holds for the point mass at `1`.

Departure: the book's claim for `ρ` ("can easily be derived from the pair of equations (2.19) and
(2.14)") needs the monotonicity of (2.19) in `R`, which can fail
(`equilibrium_eq_2_19_slope_false`).
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, pp. 48–50 (the shift argument of Figure 2.1), in general form: let `(R₁, θ₁)` and
`(R₂, θ₂)` lie on the same job creation curve, with `θ > 0`, and on job destruction curves
`L₁(R₁) = k₁θ₁`, `L₂(R₂) = k₂θ₂`, where `L₂` is nondecreasing on `R < 1`, `L₂ ≤ L₁` at `R₁`, and
`k₁ ≤ k₂` with `0 < k₂` (`L₂`, `k₂` describe a curve shifted up). Then `R₁ < R₂` and
`θ₂ < θ₁`. -/
theorem statics_JD_shift_gen {q : ℝ → ℝ} {L₁ L₂ : ℝ → ℝ} {r lam β c k₁ k₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hR₁ : R₁ < 1)
    (hR₂ : R₂ < 1) (hL : MonotoneOn L₂ (Set.Iio 1)) (hL₁₂ : L₂ R₁ ≤ L₁ R₁) (hk : k₁ ≤ k₂)
    (hk₂ : 0 < k₂) (hshift : L₂ R₁ < L₁ R₁ ∨ k₁ < k₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : L₁ R₁ = k₁ * θ₁) (hD₂ : L₂ R₂ = k₂ * θ₂) : R₁ < R₂ ∧ θ₂ < θ₁ := by
  have hslope := equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₁ hθ₂ hC₁ hC₂
  have hR : R₁ < R₂ := by
    by_contra h
    have h' := not_lt.mp h
    have hθ : θ₁ ≤ θ₂ := by
      rcases h'.lt_or_eq with h'' | h''
      · exact (equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₂ hθ₁ hC₂ hC₁).mp h'' |>.le
      · subst h''
        by_contra hθ
        have := (equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₁ hθ₂ hC₁ hC₂).mpr (not_le.mp hθ)
        exact lt_irrefl _ this
    have hm := hL hR₂ hR₁ h'
    rcases hshift with hs | hs
    · have : k₁ * θ₁ ≤ k₂ * θ₂ := mul_le_mul hk hθ (le_of_lt hθ₁) hk₂.le
      linarith
    · have : k₁ * θ₁ < k₂ * θ₂ := lt_of_lt_of_le (mul_lt_mul_of_pos_right hs hθ₁)
        (mul_le_mul_of_nonneg_left hθ hk₂.le)
      linarith
  exact ⟨hR, hslope.mp hR⟩

/-- Pissarides, pp. 48–50: if `(R₁, θ₁)` and `(R₂, θ₂)` both satisfy the job creation condition
(2.14) and `R + (λ/(r + λ))Φ(R) = aᵢ + βcθ/(1 − β)` with `a₂ < a₁` (the job destruction curve
shifted down), then `R₂ < R₁` and `θ₁ < θ₂`. -/
theorem statics_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c a₁ a₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (ha : a₂ < a₁) (hC₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = a₁ + β * c / (1 - β) * θ₁)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = a₂ + β * c / (1 - β) * θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hR₁ := equilibrium_R_lt_one hrl hβ1 hc (hq θ₁ hθ₁) hC₁
  have hR₂ := equilibrium_R_lt_one hrl hβ1 hc (hq θ₂ hθ₂) hC₂
  have hmono := (distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)).monotone
  have hk : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  exact statics_JD_shift_gen (L₁ := fun R => R + lam / (r + lam) * jd_Phi μ R - a₂)
    (L₂ := fun R => R + lam / (r + lam) * jd_Phi μ R - a₁) (k₁ := β * c / (1 - β))
    (k₂ := β * c / (1 - β)) hrl hβ1 hc hq hanti hθ₂ hθ₁ hR₂ hR₁
    (fun x _ y _ h => by have := hmono h; beta_reduce at this ⊢; linarith)
    (by linarith) le_rfl hk (Or.inl (by linarith)) hC₂ hC₁ (by linarith) (by linarith)

/-- Pissarides, p. 48: "Higher general productivities, shown by higher `p`, shift the job
destruction curve ... down ... This increases market tightness and reduces the reservation
productivity. At given unemployment the job destruction rate decreases, and the job creation rate
increases. ... the steady-state effect ... is to reduce ... unemployment": for `0 < p₁ < p₂`,
`z > 0`, `R₂ < R₁`, `θ₁ < θ₂`, `λG(R₂) ≤ λG(R₁)`, the job creation rate at any `u ∈ (0, 1)` rises,
and steady-state unemployment falls (when `λG(R₁) > 0`). -/
theorem statics_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hz : 0 < z) (hp : 0 < p₁) (hpp : p₁ < p₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p₁ c z R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p₂ c z R₂ θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ ∧ lam * jd_G μ R₂ ≤ lam * jd_G μ R₁ ∧
      (∀ u, 0 < u → u < 1 → θ₁ * q θ₁ * u / (1 - u) < θ₂ * q θ₂ * u / (1 - u)) ∧
      (0 < lam * jd_G μ R₁ → lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂) <
        lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁)) := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : z / p₂ < z / p₁ := div_lt_div_of_pos_left hz hp hpp
  obtain ⟨hR, hθ⟩ := statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₁ hθ₂ ha hC₁ hC₂ hD₁ hD₂
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam
  have hf := hmono hθ₁ hθ₂ hθ
  simp only at hf
  have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  refine ⟨hR, hθ, hG, fun u hu0 hu1 => ?_, fun hd => ?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hf hu0) (by linarith)
  · have hG₂ : 0 ≤ lam * jd_G μ R₂ := mul_nonneg hlam (jd_G_mem μ R₂).1
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Pissarides, p. 49: "changes in `z` have the same effect on equilibrium as changes in `p` but
with opposite sign. Thus higher nonmarket income ... reduces job creation at given unemployment,
and increases job destruction, leading to higher unemployment in the steady state": for
`z₁ < z₂`, `R₁ < R₂`, `θ₂ < θ₁`, the job destruction rate does not fall, and steady-state
unemployment rises (when `λG(R₂) > 0`). -/
theorem statics_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z₁ z₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hzz : z₁ < z₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p c z₁ R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p c z₂ R₂ θ₂) :
    R₁ < R₂ ∧ θ₂ < θ₁ ∧ lam * jd_G μ R₁ ≤ lam * jd_G μ R₂ ∧
      (0 < lam * jd_G μ R₂ → lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁) <
        lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂)) := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : z₁ / p < z₂ / p := div_lt_div_of_pos_right hzz hp
  obtain ⟨hR, hθ⟩ := statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₂ hθ₁ ha hC₂ hC₁ hD₂ hD₁
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam
  have hf := hmono hθ₂ hθ₁ hθ
  simp only at hf
  have hf₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  refine ⟨hR, hθ, hG, fun hd => ?_⟩
  have hG₁ : 0 ≤ lam * jd_G μ R₁ := mul_nonneg hlam (jd_G_mem μ R₁).1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, (2.20), p. 50: "Reworking the job creation and job destruction conditions (2.14)
and (2.15) with `x + h` replacing `x` is straightforward": with output `p(x + h)`, (2.11) at `R`
with `J(R) = 0` and the affine form (2.12) for all `s` give the job destruction condition (2.15)
with `z` replaced by `z − ph`, i.e. `R + h − z/p − βcθ/(1 − β) + (λ/(r + λ))Φ(R) = 0`, while
(2.12) is unchanged, so the job creation condition (2.14) is unchanged. -/
theorem eq_2_20 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R h : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam)
    (h11 : (r + lam) * J R = (1 - β) * (p * (R + h) - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * (p * (s + h) - p * (R + h))) (hJR : J R = 0) :
    equilibrium_JD μ r lam β p c (z - p * h) R θ ∧
      ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) := by
  have h12' : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) := fun s => by rw [h12 s]; ring
  refine ⟨?_, h12'⟩
  rw [values_int_J hrl.ne' h12', hJR, mul_zero] at h11
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold equilibrium_JD
  have e : R - (z - p * h) / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      ((1 - β) * (p * (R + h) - z) - β * p * c * θ +
        lam * ((1 - β) * p / (r + lam) * jd_Phi μ R)) / ((1 - β) * p) := by
    field_simp
    ring
  rw [e, ← h11, zero_div]

/-- Pissarides, p. 50: "the additive shift parameter in the idiosyncratic productivity
distribution has the same effect on job creation and job destruction as higher `p`: It raises
market tightness and reduces the reservation productivity": for `h₁ < h₂`, `R₂ < R₁` and
`θ₁ < θ₂`. -/
theorem statics_additive {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c z p h₁ h₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hhh : h₁ < h₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hC₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (hD₁ : equilibrium_JD μ r lam β p c (z - p * h₁) R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₂ : equilibrium_JD μ r lam β p c (z - p * h₂) R₂ θ₂) : R₂ < R₁ ∧ θ₁ < θ₂ := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : (z - p * h₂) / p < (z - p * h₁) / p :=
    div_lt_div_of_pos_right (by nlinarith) hp
  exact statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₁ hθ₂ ha hC₁ hC₂ hD₁ hD₂

/-- Pissarides, p. 55: "A higher mismatch ... is represented by a negative shift in the aggregate
matching function which reduces the rate of arrival of workers to firms at given market
tightness. In figure 2.1 this shifts the job creation curve to the left, reducing both market
tightness and the reservation productivity. Job destruction falls": with `q` replaced by `Aq`,
`0 < A₂ < A₁`, the equilibria satisfy `θ₂ < θ₁`, `R₂ < R₁` and `λG(R₂) ≤ λG(R₁)`. -/
theorem statics_mismatch {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z A₁ A₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hA : 0 < A₂)
    (hAA : A₂ < A₁) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC (fun θ => A₁ * q θ) r lam β c R₁ θ₁)
    (hD₁ : equilibrium_JD μ r lam β p c z R₁ θ₁)
    (hC₂ : equilibrium_JC (fun θ => A₂ * q θ) r lam β c R₂ θ₂)
    (hD₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    θ₂ < θ₁ ∧ R₂ < R₁ ∧ lam * jd_G μ R₂ ≤ lam * jd_G μ R₁ := by
  have hrl : 0 < r + lam := by linarith
  have hslope := fun (a b : ℝ) (Ra Rb : ℝ) (h1 : equilibrium_JD μ r lam β p c z Ra a)
    (h2 : equilibrium_JD μ r lam β p c z Rb b) =>
    equilibrium_JD_slope hint hr hlam hβ0 hβ1 hc h1 h2
  have hR : R₂ < R₁ := by
    by_contra h
    have h' := not_lt.mp h
    -- then `θ₁ ≤ θ₂` on the common job destruction curve
    have hθ : θ₁ ≤ θ₂ := by
      rcases h'.lt_or_eq with h'' | h''
      · exact ((hslope θ₁ θ₂ R₁ R₂ hD₁ hD₂).mp h'').le
      · subst h''
        by_contra hθ
        exact lt_irrefl _ ((hslope θ₂ θ₁ R₁ R₁ hD₂ hD₁).mpr (not_le.mp hθ))
    unfold equilibrium_JC at hC₁ hC₂
    beta_reduce at hC₁ hC₂
    have hq₁ := hq θ₁ hθ₁
    have hq₂ := hq θ₂ hθ₂
    have hn : 0 ≤ (1 - β) / (r + lam) := div_nonneg (by linarith) hrl.le
    have hle : c / (A₂ * q θ₂) ≤ c / (A₁ * q θ₁) := by
      rw [← hC₁, ← hC₂]
      have e : ∀ R, (1 - β) * (1 - R) / (r + lam) = (1 - β) / (r + lam) * (1 - R) := fun R => by
        ring
      rw [e, e]
      exact mul_le_mul_of_nonneg_left (by linarith) hn
    rw [div_le_div_iff_of_pos_left hc (mul_pos hA hq₂) (mul_pos (by linarith) hq₁)] at hle
    have hqq : q θ₂ ≤ q θ₁ := (hanti.antitoneOn) hθ₁ hθ₂ hθ
    nlinarith
  have hθ := (hslope θ₂ θ₁ R₂ R₁ hD₂ hD₁).mp hR
  exact ⟨hθ, hR, mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam⟩

/-- Pissarides, p. 49: "These effects still operate if unemployment income is proportional to
wages provided that changes in unemployment income are caused by exogenous changes in the
replacement rate `ρ`. This can easily be derived from the pair of equations (2.19) and (2.14)":
with `aᵢ = ρᵢβ/(1 − ρᵢ(1 − β))` and `bᵢ = β/((1 − β)(1 − ρᵢ(1 − β)))`, `a₁ ≤ a₂`, `0 < b₁ < b₂`,
`E(x | x > R) ≥ 0` and the left-hand side `R − a₂E(x | x > R) + (λ/(r + λ))Φ(R)` of (2.19)
nondecreasing on `R < 1`, the equilibria satisfy `R₁ < R₂` and `θ₂ < θ₁`. -/
theorem statics_rho {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c a₁ a₂ b₁ b₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (haa : a₁ ≤ a₂)
    (hb₁ : 0 < b₁) (hbb : b₁ < b₂) (hE : 0 ≤ equilibrium_condMean μ R₁)
    (hL : MonotoneOn (fun R => R - a₂ * equilibrium_condMean μ R + lam / (r + lam) * jd_Phi μ R)
      (Set.Iio 1))
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : R₁ - a₁ * equilibrium_condMean μ R₁ - b₁ * (c * θ₁) +
      lam / (r + lam) * jd_Phi μ R₁ = 0)
    (hD₂ : R₂ - a₂ * equilibrium_condMean μ R₂ - b₂ * (c * θ₂) +
      lam / (r + lam) * jd_Phi μ R₂ = 0) : R₁ < R₂ ∧ θ₂ < θ₁ :=
  statics_JD_shift_gen (L₁ := fun R => R - a₁ * equilibrium_condMean μ R +
      lam / (r + lam) * jd_Phi μ R)
    (L₂ := fun R => R - a₂ * equilibrium_condMean μ R + lam / (r + lam) * jd_Phi μ R)
    (k₁ := b₁ * c) (k₂ := b₂ * c) hrl hβ1 hc hq hanti hθ₁ hθ₂
    (equilibrium_R_lt_one hrl hβ1 hc (hq θ₁ hθ₁) hC₁)
    (equilibrium_R_lt_one hrl hβ1 hc (hq θ₂ hθ₂) hC₂) hL
    (by nlinarith) (by nlinarith) (mul_pos (hb₁.trans hbb) hc)
    (Or.inr (mul_lt_mul_of_pos_right hbb hc)) hC₁ hC₂
    (by linarith) (by linarith)

/-- Pissarides, p. 49 (the hypothesis of `statics_rho` is satisfiable): for the point mass at `1`,
`E(x | x > R) = 1` for `R < 1`, and for `0 ≤ a` and `r > 0`, `λ ≥ 0` the left-hand side of (2.19),
`R − a + (λ/(r + λ))(1 − R)`, is nondecreasing on `R < 1`. -/
theorem statics_rho_instance {a r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    (∀ R : ℝ, R < 1 → equilibrium_condMean (Measure.dirac (1 : ℝ)) R = 1) ∧
      MonotoneOn (fun R => R - a * equilibrium_condMean (Measure.dirac (1 : ℝ)) R +
        lam / (r + lam) * jd_Phi (Measure.dirac (1 : ℝ)) R) (Set.Iio 1) := by
  have hE : ∀ R : ℝ, R < 1 → equilibrium_condMean (Measure.dirac (1 : ℝ)) R = 1 := by
    intro R hR
    have hm : (1 : ℝ) ∈ Set.Ioi R := hR
    rw [equilibrium_condMean, ← integral_indicator measurableSet_Ioi, integral_dirac,
      Set.indicator_of_mem hm, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_mem hm]
    simp
  refine ⟨hE, fun x hx y hy hxy => ?_⟩
  have hrl : 0 < r + lam := by linarith
  have hk : lam / (r + lam) ≤ 1 := (div_le_one hrl).mpr (by linarith)
  simp only
  rw [hE x hx, hE y hy, distribution_dirac_Phi, distribution_dirac_Phi,
    max_eq_left (by linarith [Set.mem_Iio.mp hx]), max_eq_left (by linarith [Set.mem_Iio.mp hy])]
  nlinarith

end Pissarides.JobDestruction
