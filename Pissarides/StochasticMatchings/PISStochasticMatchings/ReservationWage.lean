/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISStochasticMatchings.Distribution
import Mathlib.Topology.Order.IntermediateValue

/-!
# §6.2: the choice of reservation wage

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.2, pp. 148–151, (6.6)–(6.16). In a
partial model an unemployed worker meets jobs at rate `θq(θ)`; a job offers a wage `w_j` drawn
from a wage-offer distribution `F` (a probability measure on `ℝ`, the law of `w(α_j)`); the
worker accepts iff `W_j ≥ U`.

* `eq_6_13`, `reswage_W_strictMono`: `rW_j = w_j + λ(U − W_j)` iff `W_j = (w_j + λU)/(r + λ)`, which
  is strictly increasing in `w_j` ("trivially, `∂W_j/∂w_j > 0`").
* `eq_6_9_10_14`: jobs are accepted (`W_j ≥ U`) iff `w_j ≥ rU`, and `W(w_r) = U` (6.10) holds for
  exactly one wage, the reservation wage `w_r = rU` (6.14).
* `reswage_condExp_6_13`: the conditional expectation of (6.13) over accepted offers,
  `W^e = (w^e + λU)/(r + λ)`.
* `eq_6_15`: (6.12), the conditional expectation of (6.13) and (6.14) give
  `w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)`.
* `eq_6_16`: with `q^w = θq(θ)[1 − F(w_r)]` and `w^e = E(w | w ≥ w_r)`, (6.16) is equivalent to the
  continuous-time McCall equation `(r + λ)(w_r − z) = θq(θ)∫(w − w_r)⁺dF(w)` (which avoids the
  conditional mean).
* `reswage_exists_unique`: the McCall equation has exactly one solution, and `w_r ≥ z`.
* `reswage_compare` and the partial comparative statics of pp. 150–151: the reservation wage rises
  with unemployment income (`reswage_statics_z`), tightness (`reswage_statics_theta`), an additive
  shift of the offer distribution (`reswage_statics_mean`) and a mean-preserving spread
  (`reswage_statics_mps`), and falls with `r` and `λ` (`reswage_statics_rl`).

Not formalised: the reservation hiring standard with a fixed number of jobs (p. 152), which "need
not be derived, to avoid repetition".
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.13), p. 150: with `r + λ > 0`, `rW_j = w_j + λ(U − W_j)` iff
`W_j = (w_j + λU)/(r + λ)`. -/
theorem eq_6_13 {r lam w U W : ℝ} (hrl : 0 < r + lam) :
    r * W = w + lam * (U - W) ↔ W = (w + lam * U) / (r + lam) := by
  rw [eq_div_iff hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 150: "where, trivially, `∂W_j/∂w_j > 0`": `w ↦ (w + λU)/(r + λ)` is strictly
increasing. -/
theorem reswage_W_strictMono {r lam U : ℝ} (hrl : 0 < r + lam) :
    StrictMono fun w => (w + lam * U) / (r + lam) := fun _ _ h =>
  div_lt_div_of_pos_right (by linarith) hrl

/-- Pissarides, (6.9), (6.10) and (6.14), pp. 149–150: the worker accepts a job paying `w`
(`W ≥ U`) iff `w ≥ rU`, and the reservation condition `W(w_r) = U` holds iff `w_r = rU`, so the
reservation wage exists and is unique. -/
theorem eq_6_9_10_14 {r lam U : ℝ} (hrl : 0 < r + lam) :
    (∀ w, U ≤ (w + lam * U) / (r + lam) ↔ r * U ≤ w) ∧
      ∀ wr, (wr + lam * U) / (r + lam) = U ↔ wr = r * U := by
  refine ⟨fun w => ?_, fun wr => ?_⟩
  · rw [le_div_iff₀ hrl]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_iff hrl.ne']
    constructor <;> intro h <;> linarith

/-- Pissarides, p. 150 ("we take conditional expectations of (6.13)"): if every accepted wage
satisfies (6.13), `W(w) = (w + λU)/(r + λ)`, then the conditional mean value of an accepted job is
`W^e = (w^e + λU)/(r + λ)`, `w^e = E(w | w > w_r)`. -/
theorem reswage_condExp_6_13 {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) (r lam U : ℝ) {wr : ℝ} (hpos : 0 < F.real (Set.Ioi wr)) :
    distribution_condAvg F wr (fun w => (w + lam * U) / (r + lam)) =
      (distribution_condMean F wr + lam * U) / (r + lam) := by
  have e : (fun w => (w + lam * U) / (r + lam)) =
      fun w => lam * U / (r + lam) + (r + lam)⁻¹ * w := by
    funext w; ring
  rw [e, distribution_condAvg_affine hint.integrableOn hpos, distribution_condMean]
  ring

/-- Pissarides, (6.15), p. 150: from (6.12) `rU = z + q^w(W^e − U)`, the conditional expectation
of (6.13) `rW^e = w^e + λ(U − W^e)`, and (6.14) `w_r = rU`, the reservation wage is
`w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)`. -/
theorem eq_6_15 {r lam z qw we U We wr : ℝ} (hs : 0 < r + lam + qw)
    (h12 : r * U = z + qw * (We - U)) (h13 : r * We = we + lam * (U - We)) (h14 : wr = r * U) :
    wr = ((r + lam) * z + qw * we) / (r + lam + qw) := by
  have e : (r + lam) * (We - U) = we - r * U := by linarith
  have h : r * U * (r + lam) = z * (r + lam) + qw * (we - r * U) := by
    rw [← e]; linear_combination (r + lam) * h12
  rw [eq_div_iff hs.ne', h14]
  linarith

/-- Pissarides, (6.16), p. 150: with job-finding rate `q^w = θq(θ)[1 − F(w_r)]` (6.4) and
`w^e = E(w | w ≥ w_r)`, the common reservation wage equation
`w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)` is equivalent to the McCall equation
`(r + λ)(w_r − z) = θq(θ)∫(w − w_r)⁺dF(w)` (here `f = θq(θ) ≥ 0` and `F(w_r) < 1`). -/
theorem eq_6_16 {F : Measure ℝ} [IsProbabilityMeasure F] (hint : Integrable (fun s => s) F)
    {r lam z f wr : ℝ} (hrl : 0 < r + lam) (hf : 0 ≤ f) (hpos : 0 < 1 - jd_G F wr) :
    wr = ((r + lam) * z + f * (1 - jd_G F wr) * distribution_condMean F wr) /
        (r + lam + f * (1 - jd_G F wr)) ↔
      (r + lam) * (wr - z) = f * jd_Phi F wr := by
  have hspec := distribution_condMean_spec hint hpos
  have hD : 0 < r + lam + f * (1 - jd_G F wr) := by
    have := mul_nonneg hf hpos.le; linarith
  rw [eq_div_iff hD.ne', ← hspec]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 150 ("the reservation wage rule ... exists and gives a unique reservation
wage"): for `k = θq(θ)/(r + λ) ≥ 0` the McCall equation `w_r − z = kΦ_F(w_r)` has exactly one
solution, and it satisfies `w_r ≥ z`. -/
theorem reswage_exists_unique {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z : ℝ} (hk : 0 ≤ k) :
    (∃! wr, wr - z = k * jd_Phi F wr) ∧ ∀ wr, wr - z = k * jd_Phi F wr → z ≤ wr := by
  set g : ℝ → ℝ := fun w => w - z - k * jd_Phi F w with hg
  have hmono : StrictMono g := by
    intro a b hab
    have := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hab.le) hk
    simp only [hg]; linarith
  have hcont : Continuous g :=
    (continuous_id.sub continuous_const).sub (continuous_const.mul (jd_Phi_continuous hint))
  have hge : ∀ wr, wr - z = k * jd_Phi F wr → z ≤ wr := fun wr h => by
    have := mul_nonneg hk (jd_Phi_nonneg F wr); linarith
  refine ⟨?_, hge⟩
  set b := z + k * jd_Phi F z with hb
  have hzb : z ≤ b := by have := mul_nonneg hk (jd_Phi_nonneg F z); linarith
  have hgz : g z ≤ 0 := by
    have := mul_nonneg hk (jd_Phi_nonneg F z); simp only [hg]; linarith
  have hgb : 0 ≤ g b := by
    have := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hzb) hk
    simp only [hg, hb]; linarith
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc hzb hcont.continuousOn ⟨hgz, hgb⟩
  refine ⟨w, by simp only [hg] at hw; linarith, fun w' hw' => ?_⟩
  exact hmono.injective (by simp only [hg] at hw ⊢; linarith)

/-- Pissarides, pp. 150–151 (the partial comparative statics, in one comparison): if `wᵢ` solves
`wᵢ − zᵢ = kᵢΦᵢ(wᵢ)` with `0 ≤ k₁ ≤ k₂`, `z₁ ≤ z₂` and `Φ₁(w₁) ≤ Φ₂(w₁)`, then `w₁ ≤ w₂`,
strictly if `z₁ < z₂`. -/
theorem reswage_compare {F₁ F₂ : Measure ℝ} [IsProbabilityMeasure F₂]
    (hint₂ : Integrable (fun s => s) F₂) {k₁ k₂ z₁ z₂ w₁ w₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₂)
    (hz : z₁ ≤ z₂) (hΦ : jd_Phi F₁ w₁ ≤ jd_Phi F₂ w₁) (h₁ : w₁ - z₁ = k₁ * jd_Phi F₁ w₁)
    (h₂ : w₂ - z₂ = k₂ * jd_Phi F₂ w₂) : w₁ ≤ w₂ ∧ (z₁ < z₂ → w₁ < w₂) := by
  have hk₂ : 0 ≤ k₂ := hk₁.trans hk
  have hb : k₁ * jd_Phi F₁ w₁ ≤ k₂ * jd_Phi F₂ w₁ :=
    (mul_le_mul_of_nonneg_left hΦ hk₁).trans
      (mul_le_mul_of_nonneg_right hk (jd_Phi_nonneg F₂ w₁))
  refine ⟨?_, fun hz' => ?_⟩
  · by_contra hc
    have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint₂ (not_le.mp hc).le) hk₂
    linarith
  · by_contra hc
    have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint₂ (not_lt.mp hc)) hk₂
    linarith

/-- Pissarides, p. 151: "Higher unemployment income reduces the cost of holding out for a
better-paying offer, so reservation wages again rise": `z₁ < z₂` gives `w_r(z₁) < w_r(z₂)`. -/
theorem reswage_statics_z {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z₁ z₂ w₁ w₂ : ℝ} (hk : 0 ≤ k) (hz : z₁ < z₂)
    (h₁ : w₁ - z₁ = k * jd_Phi F w₁) (h₂ : w₂ - z₂ = k * jd_Phi F w₂) : w₁ < w₂ :=
  (reswage_compare hint hk le_rfl hz.le le_rfl h₁ h₂).2 hz

/-- Pissarides, p. 151: "a higher ratio of vacancies to unemployment ... leads to an increase in
the reservation wage": with `θq(θ)` nondecreasing, `0 < θ₁ ≤ θ₂` gives `w_r(θ₁) ≤ w_r(θ₂)`, where
`w_r(θ)` solves `(r + λ)(w_r − z) = θq(θ)Φ_F(w_r)`. -/
theorem reswage_statics_theta {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {q : ℝ → ℝ} {r lam z θ₁ θ₂ w₁ w₂ : ℝ}
    (hrl : 0 < r + lam) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) (hq : 0 < q θ₁)
    (hmono : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (h₁ : w₁ - z = θ₁ * q θ₁ / (r + lam) * jd_Phi F w₁)
    (h₂ : w₂ - z = θ₂ * q θ₂ / (r + lam) * jd_Phi F w₂) : w₁ ≤ w₂ := by
  have hk₁ : 0 ≤ θ₁ * q θ₁ / (r + lam) := div_nonneg (mul_pos hθ₁ hq).le hrl.le
  have hk : θ₁ * q θ₁ / (r + lam) ≤ θ₂ * q θ₂ / (r + lam) :=
    div_le_div_of_nonneg_right (hmono hθ₁ (lt_of_lt_of_le hθ₁ hθ : (0 : ℝ) < θ₂) hθ) hrl.le
  exact (reswage_compare hint hk₁ hk le_rfl le_rfl h₁ h₂).1

/-- Pissarides, p. 151: "Higher interest rate or rate of job separation reduce the present-
discounted value of a job ... so their reservation wages fall": `r₁ + λ₁ ≤ r₂ + λ₂` gives
`w_r(r₂, λ₂) ≤ w_r(r₁, λ₁)`. -/
theorem reswage_statics_rl {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {f z r₁ r₂ lam₁ lam₂ w₁ w₂ : ℝ} (hf : 0 ≤ f)
    (hrl : 0 < r₁ + lam₁) (hle : r₁ + lam₁ ≤ r₂ + lam₂)
    (h₁ : w₁ - z = f / (r₁ + lam₁) * jd_Phi F w₁)
    (h₂ : w₂ - z = f / (r₂ + lam₂) * jd_Phi F w₂) : w₂ ≤ w₁ :=
  (reswage_compare hint (div_nonneg hf (hrl.trans_le hle).le)
    (div_le_div_of_nonneg_left hf hrl hle) le_rfl le_rfl h₂ h₁).1

/-- Pissarides, pp. 150–151: "Higher average productivity increases the reservation wage because
it increases the expected wage": shifting the offer distribution to the right by `d ≥ 0` (the
law of `w + d`) raises the reservation wage. -/
theorem reswage_statics_mean {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z d w₁ w₂ : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (h₁ : w₁ - z = k * jd_Phi F w₁)
    (h₂ : w₂ - z = k * jd_Phi (F.map fun s => s + d) w₂) : w₁ ≤ w₂ := by
  have hm : Measurable fun s : ℝ => s + d := measurable_add_const d
  have hint₂ : Integrable (fun s => s) (F.map fun s => s + d) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      (hint.add (integrable_const d))
  exact (reswage_compare hint₂ hk le_rfl le_rfl (distribution_shift_Phi_ge hint hd w₁).1 h₁
    h₂).1

/-- Pissarides, p. 151: "Higher dispersion of the productivity distribution ... also increases the
reservation wage": if the offer distribution `ψ` is a mean-preserving spread of `φ`, the
reservation wage under `ψ` is at least that under `φ`. -/
theorem reswage_statics_mps {ψ φ : Measure ℝ} [IsProbabilityMeasure ψ] [IsProbabilityMeasure φ]
    (hiφ : Integrable (fun s => s) φ) (hiψ : Integrable (fun s => s) ψ)
    (h : SargentStachurski.AdditionalApplications.IsMPS ψ φ) {k z w₁ w₂ : ℝ} (hk : 0 ≤ k)
    (h₁ : w₁ - z = k * jd_Phi φ w₁) (h₂ : w₂ - z = k * jd_Phi ψ w₂) : w₁ ≤ w₂ :=
  (reswage_compare hiψ hk le_rfl le_rfl (distribution_mps_Phi hiφ hiψ h w₁) h₁ h₂).1

end Pissarides.StochasticMatchings
