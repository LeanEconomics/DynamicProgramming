/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Destruction
import PISJobDestruction.Distribution

/-!
# §9.4: comparative statics of policy (Figures 9.1 and 9.2)

Pissarides, §9.4, pp. 216–219. Write (9.30) as `R + (λ/(r + λ))Φ(R) = βcθ/(1 − β) − k/p`
(`statics_JD_form`, `k` = `destruction_k`) and (9.33) as `(1 − β)((1 − R)/(r + λ) + h) = c/q(θ)`
with `h = H − F`. The book differentiates the two equations; here every comparison is global
(two equilibria compared directly), with `G` any probability distribution with a mean.

* `statics_k_mono`: `k` rises with `a`, `τ` (`ρ < 1`) and, when `F = H` rise together, with
  `F` (`r > 0`); it falls with `ρ` (when `p + τ > 0`) and `t` (when `z > 0`).
* `statics_JD_shift`: a higher `k` at the same `h` lowers `R` and raises `θ` (employment
  subsidies, tax subsidies, `F = H`; the opposite for `ρ` and `t`).
* `statics_JC_shift`: a higher `h` at the same `k` raises `θ` and `R` (hiring subsidies).
* `statics_F`: firing taxes lower `R` and do not raise `θ`; `θ` falls strictly when
  `λG(R) > 0` at the new equilibrium (the book's "differentiation ... easily establishes that job
  creation falls as well"); `statics_F_dirac`: without mass below `R` (`G` the point mass at `1`)
  `θ` does not change.
* `statics_unique`: the system (9.30), (9.33) has at most one solution.
* `statics_Phi_sub_le`, `statics_D_gap`: the bound behind `statics_F` (the Leibniz rule
  `Φ′ = −(1 − G)` in integrated form).
* `eq_9_34`, `statics_u_falls`, `statics_u_ambiguous`: the Beveridge curve (9.34); unemployment
  falls when `R` does not rise and `θ` rises (`a`, `τ`, `F = H`), and rises in the opposite case
  (`ρ`, `t`); when both rise (`H`) or both fall (`F`) the sign is not determined.

Departures (`docs/corrections.md`): the effect of `F` on `θ` is strictly negative only when
`λG(R) > 0`; the effects of `ρ` and `t` need `p + τ > 0` and `z > 0`.
-/

namespace Pissarides.Policy

open MeasureTheory Miao.SearchAndMatching Pissarides.JobDestruction

/-- Pissarides, (9.30), p. 216: the job destruction rule is
`R + (λ/(r + λ))Φ(R) = βcθ/(1 − β) − k/p`. -/
theorem statics_JD_form {μ : Measure ℝ} {r lam β p c z t ρ τ a F R θ : ℝ} (hp : p ≠ 0)
    (ht : t < 1) :
    destruction_JD μ r lam β p c z t ρ τ a F R θ ↔
      R + lam / (r + lam) * jd_Phi μ R =
        β * c / (1 - β) * θ - destruction_k r p z t ρ τ a F / p := by
  rw [destruction_JD_iff hp ht, equilibrium_JD_iff, neg_div]
  constructor <;> intro h <;> linarith

/-- Pissarides, pp. 216–219: the policy term `k = a + (1 − ρ)τ − ρp + rpF − z/(1 − t)` of (9.30)
rises with `a`, with `τ` (for `ρ < 1`), and with a common rise of `F` (for `r, p > 0`); it falls
with `ρ` when `p + τ > 0` and with `t` when `z > 0` (`t < 1`). -/
theorem statics_k_mono {r p z t ρ τ a F a' τ' ρ' t' F' : ℝ} :
    (a < a' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ a' F) ∧
      (ρ < 1 → τ < τ' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ' a F) ∧
      (0 < r → 0 < p → F < F' → destruction_k r p z t ρ τ a F < destruction_k r p z t ρ τ a F') ∧
      (0 < p + τ → ρ < ρ' → destruction_k r p z t ρ' τ a F < destruction_k r p z t ρ τ a F) ∧
      (0 < z → t < t' → t' < 1 →
        destruction_k r p z t' ρ τ a F < destruction_k r p z t ρ τ a F) := by
  unfold destruction_k
  refine ⟨fun h => by linarith, fun h1 h2 => by nlinarith, fun h1 h2 h3 => ?_,
    fun h1 h2 => by nlinarith, fun h1 h2 h3 => ?_⟩
  · have := mul_pos (mul_pos h1 h2) (sub_pos.mpr h3); nlinarith
  · have : z / (1 - t) < z / (1 - t') := div_lt_div_of_pos_left h1 (by linarith) (by linarith)
    linarith

/-- `c/q(θ)` is strictly increasing on `θ > 0` when `c > 0` and `q` is positive and strictly
decreasing. -/
theorem statics_cost_strictMono {q : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) : StrictMonoOn (fun θ => c / q θ) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  exact div_lt_div_of_pos_left hc (hq θ₂ h₂) (hanti h₁ h₂ hlt)

/-- Pissarides, pp. 216–218 (Figure 9.1, the job destruction curve shifts): let `(Rᵢ, θᵢ)`,
`θᵢ > 0`, solve (9.30) and (9.33) with policy terms `kᵢ` and the same `h = H − F`. If
`k₁ < k₂` then `R₂ < R₁` and `θ₁ < θ₂`. -/
theorem statics_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c h k₁ k₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hk : k₁ < k₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = β * c / (1 - β) * θ₁ - k₁ / p)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = β * c / (1 - β) * θ₂ - k₂ / p)
    (hC₁ : (1 - β) * ((1 - R₁) / (r + lam) + h) = c / q θ₁)
    (hC₂ : (1 - β) * ((1 - R₂) / (r + lam) + h) = c / q θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hkp : k₁ / p < k₂ / p := div_lt_div_of_pos_right hk hp
  have hJC : ∀ Ra Rb, Ra ≤ Rb → (1 - β) * ((1 - Rb) / (r + lam) + h) ≤
      (1 - β) * ((1 - Ra) / (r + lam) + h) := fun Ra Rb hab =>
    mul_le_mul_of_nonneg_left (by
      have := div_le_div_of_nonneg_right (show 1 - Rb ≤ 1 - Ra by linarith) hrl.le; linarith)
      (by linarith)
  have hR : R₂ < R₁ := by
    by_contra hcon
    have hle : R₁ ≤ R₂ := not_lt.mp hcon
    have hθ : θ₂ ≤ θ₁ := by
      have := hJC R₁ R₂ hle
      rw [hC₁, hC₂] at this
      exact (hcost.le_iff_le hθ₂ hθ₁).mp this
    have := hD.monotone hle
    have := mul_le_mul_of_nonneg_left hθ hκ.le
    linarith
  refine ⟨hR, ?_⟩
  have := hJC R₂ R₁ hR.le
  rw [hC₁, hC₂] at this
  rcases ((hcost.le_iff_le hθ₁ hθ₂).mp this).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    subst h'
    have e := mul_left_cancel₀ (show (1 - β) ≠ 0 by linarith) (hC₁.trans hC₂.symm)
    have e2 : (1 - R₁) / (r + lam) = (1 - R₂) / (r + lam) := by linarith
    rw [div_left_inj' hrl.ne'] at e2
    linarith

/-- Pissarides, pp. 217–218 (Figure 9.1, the job creation curve shifts): let `(Rᵢ, θᵢ)`,
`θᵢ > 0`, solve (9.30) and (9.33) with the same policy term `k` and `hᵢ = Hᵢ − Fᵢ`. If
`h₁ < h₂` ("The hiring subsidy `H` shifts the job creation curve to the right and so increases
both job creation and job destruction"), then `θ₁ < θ₂` and `R₁ < R₂`. -/
theorem statics_JC_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c k h₁ h₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hh : h₁ < h₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = β * c / (1 - β) * θ₁ - k / p)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = β * c / (1 - β) * θ₂ - k / p)
    (hC₁ : (1 - β) * ((1 - R₁) / (r + lam) + h₁) = c / q θ₁)
    (hC₂ : (1 - β) * ((1 - R₂) / (r + lam) + h₂) = c / q θ₂) :
    θ₁ < θ₂ ∧ R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hθ : θ₁ < θ₂ := by
    by_contra hcon
    have hle : θ₂ ≤ θ₁ := not_lt.mp hcon
    have hR : R₂ ≤ R₁ := by
      have := mul_le_mul_of_nonneg_left hle hκ.le
      exact hD.le_iff_le.mp (show R₂ + lam / (r + lam) * jd_Phi μ R₂ ≤
        R₁ + lam / (r + lam) * jd_Phi μ R₁ by linarith)
    have h1 : (1 - R₁) / (r + lam) ≤ (1 - R₂) / (r + lam) :=
      div_le_div_of_nonneg_right (by linarith) hrl.le
    have h2 : (1 - β) * ((1 - R₁) / (r + lam) + h₁) < (1 - β) * ((1 - R₂) / (r + lam) + h₂) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    rw [hC₁, hC₂] at h2
    have := (hcost.lt_iff_lt hθ₁ hθ₂).mp h2
    linarith
  refine ⟨hθ, ?_⟩
  have := mul_lt_mul_of_pos_left hθ hκ
  exact hD.lt_iff_lt.mp (show R₁ + lam / (r + lam) * jd_Phi μ R₁ <
    R₂ + lam / (r + lam) * jd_Phi μ R₂ by linarith)

/-- The integrated Leibniz bound: for `R₂ ≤ R₁`, `Φ(R₂) − Φ(R₁) ≤ (R₁ − R₂)μ(R₂, ∞)`. -/
theorem statics_Phi_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {R₁ R₂ : ℝ} (h : R₂ ≤ R₁) :
    jd_Phi μ R₂ - jd_Phi μ R₁ ≤ (R₁ - R₂) * μ.real (Set.Ioi R₂) := by
  unfold jd_Phi
  rw [← integral_sub (jd_Phi_integrable hint R₂) (jd_Phi_integrable hint R₁)]
  have : ∫ s, (Set.Ioi R₂).indicator (fun _ => R₁ - R₂) s ∂μ =
      (R₁ - R₂) * μ.real (Set.Ioi R₂) := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [← this]
  refine integral_mono ((jd_Phi_integrable hint R₂).sub (jd_Phi_integrable hint R₁))
    ((integrable_const (R₁ - R₂)).indicator measurableSet_Ioi) fun s => ?_
  simp only [Set.indicator, Set.mem_Ioi]
  split_ifs with hs
  · rcases le_total (s - R₁) 0 with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right h1]; linarith
    · rw [max_eq_left (by linarith), max_eq_left h1]; linarith
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp

/-- Pissarides, (9.30), p. 216 (the slope of the job destruction curve, integrated): for
`R₂ ≤ R₁` and `0 ≤ α`, `(R₁ + αΦ(R₁)) − (R₂ + αΦ(R₂)) ≥ (R₁ − R₂)(1 − α(1 − G(R₂)))`. -/
theorem statics_D_gap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {α R₁ R₂ : ℝ} (hα : 0 ≤ α) (h : R₂ ≤ R₁) :
    (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) ≤
      (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) := by
  have h1 := statics_Phi_sub_le hint h
  rw [← jd_one_sub_G] at h1
  have := mul_le_mul_of_nonneg_left h1 hα
  nlinarith

/-- Pissarides, p. 218: "Firing taxes shift the JC curve left and the JD curve down, so job
destruction decreases. The effect on job creation is ambiguous in the diagram, but
differentiation of (9.30) and (9.33) with respect to `F` easily establishes that job creation
falls as well." Let `(Rᵢ, θᵢ)`, `θᵢ > 0`, solve (9.30), (9.33) at firing taxes `F₁ < F₂`, all
else equal. Then `R₂ < R₁` and `θ₂ ≤ θ₁`, and `θ₂ < θ₁` when `λG(R₂) > 0`. -/
theorem statics_F {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β p c z t ρ τ a H F₁ F₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (ht : t < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hF : F₁ < F₂)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F₁ R₁ θ₁)
    (hD₂ : destruction_JD μ r lam β p c z t ρ τ a F₂ R₂ θ₂)
    (hC₁ : destruction_JC q r lam β c F₁ H R₁ θ₁) (hC₂ : destruction_JC q r lam β c F₂ H R₂ θ₂) :
    R₂ < R₁ ∧ θ₂ ≤ θ₁ ∧ (0 < lam * jd_G μ R₂ → θ₂ < θ₁) := by
  rw [statics_JD_form hp.ne' ht] at hD₁ hD₂
  unfold destruction_JC at hC₁ hC₂
  have hrl : 0 < r + lam := by linarith
  set α : ℝ := lam / (r + lam) with hα
  have hα0 : 0 ≤ α := div_nonneg hlam hrl.le
  have hα1 : (r + lam) * (1 - α) = r := by rw [hα]; field_simp; ring
  have hα2 : (r + lam) * α = lam := by rw [hα]; field_simp
  have hDm := distribution_D_strictMono hint hα0 ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hk : destruction_k r p z t ρ τ a F₂ / p - destruction_k r p z t ρ τ a F₁ / p =
      r * (F₂ - F₁) := by
    unfold destruction_k; field_simp; ring
  have hΔ : 0 < F₂ - F₁ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have hR : R₂ < R₁ := by
    by_contra hcon
    have hle : R₁ ≤ R₂ := not_lt.mp hcon
    have h1 : (1 - R₂) / (r + lam) ≤ (1 - R₁) / (r + lam) :=
      div_le_div_of_nonneg_right (by linarith) hrl.le
    have h2 : (1 - β) * ((1 - R₂) / (r + lam) - F₂ + H) <
        (1 - β) * ((1 - R₁) / (r + lam) - F₁ + H) := mul_lt_mul_of_pos_left (by linarith) h1β
    rw [hC₁, hC₂] at h2
    have hθ := (hcost.lt_iff_lt hθ₂ hθ₁).mp h2
    have := hDm.monotone hle
    have := mul_lt_mul_of_pos_left hθ hκ
    have := mul_pos hr hΔ
    linarith
  -- the gap of the JC: `θ₁ ≤ θ₂` forces `R₁ − R₂ ≥ (r + λ)(F₂ − F₁)`
  have hJC : θ₁ ≤ θ₂ → (r + lam) * (F₂ - F₁) ≤ R₁ - R₂ := by
    intro hle
    have := (hcost.le_iff_le hθ₁ hθ₂).mpr hle
    rw [← hC₁, ← hC₂] at this
    have h3 := le_of_mul_le_mul_left this h1β
    have h4 : (1 - R₁) / (r + lam) - (1 - R₂) / (r + lam) =
        -((R₁ - R₂) / (r + lam)) := by ring
    have h5 : (F₂ - F₁) ≤ (R₁ - R₂) / (r + lam) := by linarith
    rwa [le_div_iff₀ hrl, mul_comm] at h5
  have hgap := statics_D_gap hint hα0 hR.le (μ := μ)
  have hGm := jd_G_mem μ R₂
  have hθle : θ₂ ≤ θ₁ := by
    by_contra hcon
    have hlt : θ₁ < θ₂ := not_le.mp hcon
    have hRR := hJC hlt.le
    have := mul_lt_mul_of_pos_left hlt hκ
    -- `D(R₁) − D(R₂) < r(F₂ − F₁)`
    have hDlt : (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) < r * (F₂ - F₁) := by
      linarith
    have hfac : (r + lam) * (F₂ - F₁) * (1 - α) ≤ (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) := by
      have : (1 - α) ≤ 1 - α * (1 - jd_G μ R₂) := by nlinarith
      have h0 : 0 ≤ 1 - α := by
        rw [hα, sub_nonneg, div_le_one hrl]; linarith
      calc (r + lam) * (F₂ - F₁) * (1 - α) ≤ (R₁ - R₂) * (1 - α) :=
            mul_le_mul_of_nonneg_right hRR h0
        _ ≤ (R₁ - R₂) * (1 - α * (1 - jd_G μ R₂)) :=
            mul_le_mul_of_nonneg_left this (by linarith)
    have : (r + lam) * (F₂ - F₁) * (1 - α) = r * (F₂ - F₁) := by
      linear_combination (F₂ - F₁) * hα1
    linarith
  refine ⟨hR, hθle, fun hG => ?_⟩
  rcases hθle.lt_or_eq with h' | h'
  · exact h'
  · exfalso
    have hRR := hJC h'.ge
    have hRR' : R₁ - R₂ ≤ (r + lam) * (F₂ - F₁) := by
      have e := congrArg (fun θ => c / q θ) h'
      rw [← hC₁, ← hC₂] at e
      have e2 := mul_left_cancel₀ h1β.ne' e
      have h4 : R₁ - R₂ = (r + lam) * (F₂ - F₁) := by
        field_simp at e2; linarith
      linarith
    have hEq : R₁ - R₂ = (r + lam) * (F₂ - F₁) := le_antisymm hRR' hRR
    have hDeq : (R₁ + α * jd_Phi μ R₁) - (R₂ + α * jd_Phi μ R₂) = r * (F₂ - F₁) := by
      rw [h'] at hD₂; linarith
    rw [hEq] at hgap
    have : (r + lam) * (F₂ - F₁) * (1 - α * (1 - jd_G μ R₂)) =
        r * (F₂ - F₁) + lam * jd_G μ R₂ * (F₂ - F₁) := by
      have e1 : (r + lam) * (F₂ - F₁) * (1 - α * (1 - jd_G μ R₂)) =
          (r + lam) * (1 - α) * (F₂ - F₁) + (r + lam) * α * jd_G μ R₂ * (F₂ - F₁) := by ring
      rw [e1, hα1, hα2]
    have := mul_pos hG hΔ
    linarith

/-- Pissarides, p. 218 (correction to "job creation falls as well"): with all idiosyncratic
productivity at `x = 1` (`G` the point mass at `1`, so `λG(R) = 0` for `R < 1`), `r = λ = 1`,
`β = 1/2`, `c = p = 1`, `z = 5/8`, `q(θ) = 1/θ` and no other policy, `(R, θ) = (1/2, 1/8)` solves
(9.30), (9.33) at `F = 0` and `(R, θ) = (1/4, 1/8)` solves them at `F = 1/8`: the firing tax
lowers `R` but leaves `θ` unchanged. -/
theorem statics_F_dirac :
    destruction_JD (Measure.dirac (1 : ℝ)) 1 1 (1 / 2) 1 1 (5 / 8) 0 0 0 0 0 (1 / 2) (1 / 8) ∧
      destruction_JC (fun θ => 1 / θ) 1 1 (1 / 2) 1 0 0 (1 / 2) (1 / 8) ∧
      destruction_JD (Measure.dirac (1 : ℝ)) 1 1 (1 / 2) 1 1 (5 / 8) 0 0 0 0 (1 / 8) (1 / 4)
        (1 / 8) ∧
      destruction_JC (fun θ => 1 / θ) 1 1 (1 / 2) 1 (1 / 8) 0 (1 / 4) (1 / 8) ∧
      1 * jd_G (Measure.dirac (1 : ℝ)) (1 / 4) = 0 := by
  unfold destruction_JD destruction_JC
  rw [distribution_dirac_Phi, distribution_dirac_Phi, distribution_dirac_G (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Pissarides, p. 217 ("Equilibrium `R` and `θ` are at the intersection of the two curves"): two
solutions `(Rᵢ, θᵢ)`, `θᵢ > 0`, of the same policy system (9.30), (9.33) coincide. -/
theorem statics_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z t ρ τ a F H R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (ht : t < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hD₁ : destruction_JD μ r lam β p c z t ρ τ a F R₁ θ₁)
    (hD₂ : destruction_JD μ r lam β p c z t ρ τ a F R₂ θ₂)
    (hC₁ : destruction_JC q r lam β c F H R₁ θ₁) (hC₂ : destruction_JC q r lam β c F H R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  rw [statics_JD_form hp.ne' ht] at hD₁ hD₂
  unfold destruction_JC at hC₁ hC₂
  have hrl : 0 < r + lam := by linarith
  have hDm := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)
  have hcost := statics_cost_strictMono hc hq hanti
  have hκ : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have h1β : 0 < 1 - β := by linarith
  have key : ∀ Ra Rb θa θb, 0 < θa → 0 < θb → Ra < Rb →
      (1 - β) * ((1 - Ra) / (r + lam) - F + H) = c / q θa →
      (1 - β) * ((1 - Rb) / (r + lam) - F + H) = c / q θb →
      Ra + lam / (r + lam) * jd_Phi μ Ra =
        β * c / (1 - β) * θa - destruction_k r p z t ρ τ a F / p →
      Rb + lam / (r + lam) * jd_Phi μ Rb =
        β * c / (1 - β) * θb - destruction_k r p z t ρ τ a F / p → False := by
    intro Ra Rb θa θb ha hb hlt hCa hCb hDa hDb
    have h1 : (1 - Rb) / (r + lam) < (1 - Ra) / (r + lam) :=
      div_lt_div_of_pos_right (by linarith) hrl
    have h2 : (1 - β) * ((1 - Rb) / (r + lam) - F + H) <
        (1 - β) * ((1 - Ra) / (r + lam) - F + H) := mul_lt_mul_of_pos_left (by linarith) h1β
    rw [hCa, hCb] at h2
    have hθ := (hcost.lt_iff_lt hb ha).mp h2
    have := hDm hlt
    have := mul_lt_mul_of_pos_left hθ hκ
    linarith
  have hR : R₁ = R₂ := by
    rcases lt_trichotomy R₁ R₂ with h | h | h
    · exact (key _ _ _ _ hθ₁ hθ₂ h hC₁ hC₂ hD₁ hD₂).elim
    · exact h
    · exact (key _ _ _ _ hθ₂ hθ₁ h hC₂ hC₁ hD₂ hD₁).elim
  refine ⟨hR, ?_⟩
  rw [hR] at hD₁
  have := hD₁.symm.trans hD₂
  have : β * c / (1 - β) * θ₁ = β * c / (1 - β) * θ₂ := by linarith
  exact mul_left_cancel₀ hκ.ne' this

/-- Pissarides, (9.34), p. 218: the Beveridge curve `u = λG(R)/(λG(R) + θq(θ))` is the steady state
of `u̇ = λG(R)(1 − u) − θq(θ)u` (Chapter 1's `eq_1_5`). -/
theorem eq_9_34 {μ : Measure ℝ} {lam R θ qθ u : ℝ} (hd : 0 < lam * jd_G μ R) (hf : 0 < θ * qθ) :
    (lam * jd_G μ R * (1 - u) = θ * qθ * u ↔
      u = lam * jd_G μ R / (lam * jd_G μ R + θ * qθ)) ∧
      0 < lam * jd_G μ R / (lam * jd_G μ R + θ * qθ) ∧
      lam * jd_G μ R / (lam * jd_G μ R + θ * qθ) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hd hf

/-- Pissarides, pp. 218–219: "higher subsidies `a` or `τ` shift the Beveridge curve in and rotate
the job creation line counterclockwise, reducing unemployment" (also `F = H`; reversed for `t`
and `ρ`): with `θq(θ)` strictly increasing, if `R₂ ≤ R₁`, `θ₁ < θ₂` and `λG(R₁) > 0`, then
`u₂ < u₁` in (9.34). -/
theorem statics_u_falls {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ → ℝ}
    {lam R₁ R₂ θ₁ θ₂ : ℝ} (hlam : 0 ≤ lam) (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hf₁ : 0 < θ₁ * q θ₁) (hR : R₂ ≤ R₁) (hθ : θ₁ < θ₂)
    (hd : 0 < lam * jd_G μ R₁) :
    lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂) <
      lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁) := by
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR) hlam
  have hG₂ : 0 ≤ lam * jd_G μ R₂ := mul_nonneg hlam (jd_G_mem μ R₂).1
  have hf := hmono hθ₁ (hθ₁.trans hθ) hθ
  simp only at hf
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, pp. 218–219: "The hiring subsidy `H` shifts the Beveridge curve out and rotates
the job creation line counterclockwise, having ambiguous effects on unemployment" (likewise `F`
alone): when both the destruction flow `d = λG(R)` and the job-finding rate `f = θq(θ)` rise,
`u = d/(d + f)` can rise or fall. -/
theorem statics_u_ambiguous :
    (1 : ℝ) < 2 ∧ (1 : ℝ) < 3 ∧ (2 : ℝ) / (2 + 3) < 1 / (1 + 1) ∧
      (1 : ℝ) < 3 / 2 ∧ (1 : ℝ) / (1 + 1) < 2 / (2 + 3 / 2) := by
  norm_num

end Pissarides.Policy
