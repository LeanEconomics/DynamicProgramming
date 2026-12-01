/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISPolicy.Wages
import PISSearchIntensity.Equilibrium
import PISSearchIntensity.Unemployment

/-!
# §9.5: search intensity with policy

Pissarides, §9.5, pp. 219–222. Worker `i` searching with `sᵢ` efficiency units meets jobs at rate
(9.35) `qᵢʷ = (sᵢ/(su))m(su, v)` (Chapter 5's `matching_qwi`, no advertising) and pays the
search cost (9.36) `σ(sᵢ, z)`.

* `eq_9_35`: the arrival rate.
* `eq_9_37`: the worker's first-order condition `σ_s = (θq/s)(W − U)`, the sharing rule with
  taxes `W − U = β(1 − t)J/(1 − β)` and free entry `J = pc/q` give
  `sσ_s(s, z) = β(1 − t)pcθ/(1 − β)`, which is Chapter 5's (5.29) at tightness `(1 − t)θ`.
* `eq_9_38_39`: with `σ = zh(s)`, (9.37) becomes (9.39) `szh′(s) = β(1 − t)pcθ/(1 − β)`.
* `intensity_sh_strictMono`, `intensity_unique`: with `h′ > 0` and `h′` nondecreasing
  (`h″ ≥ 0`), (9.39) has at most one solution: "when we control for `θ`, neither the progressivity
  of taxation nor the replacement rate influence intensity" (p. 221).
* `intensity_t`: a higher marginal tax rate lowers intensity at given `θ`.
* `eq_9_40`, `intensity_beveridge_t`: the Beveridge curve (9.40); "A rise in the marginal tax
  rate shifts the Beveridge curve to the right": at given `θ` unemployment rises.

Departure: p. 220 says the cost function "satisfies the usual concavity properties listed in
(5.9)"; the properties used (here and in Chapter 5) are convexity, `h″ ≥ 0`
(`docs/corrections.md`).
-/

namespace Pissarides.Policy

open Miao.SearchAndMatching Pissarides.SearchIntensity

/-- Pissarides, (9.35), p. 220: without advertising, `qᵢʷ = (sᵢ/(su))m(su, v)` (Chapter 5's
(5.2) with `a = 1`). -/
theorem eq_9_35 (MF : DMMatchingFn) (si s u v : ℝ) :
    matching_qwi MF si s 1 u v = si / (s * u) * MF.M (s * u) v := by
  simp [matching_qwi]

/-- Pissarides, (9.37), p. 220: "The equilibrium equation with policy is similar to the one
without policy, (5.26)": from the first-order condition `W − U = σ_s(s)s/(θq)` (Chapter 5's
(5.25)), the sharing rule with taxes `W − U = β(1 − t)J/(1 − β)` and free entry `J = pc/q`,
`sσ_s(s) = β(1 − t)pcθ/(1 − β)`; this is Chapter 5's (5.29) at `(1 − t)θ`. -/
theorem eq_9_37 {β t p c s θ q W U J : ℝ} {σs : ℝ → ℝ} (hβ1 : β < 1) (hq : 0 < q)
    (hθ : 0 < θ) (hN : W - U = β * (1 - t) / (1 - β) * J) (hF : W - U = σs s * s / (θ * q))
    (hJ : J = p * c / q) :
    s * σs s = β * (1 - t) / (1 - β) * p * c * θ ∧ equilibrium_sc σs β p c s ((1 - t) * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have key : s * σs s = β * (1 - t) / (1 - β) * p * c * θ := by
    rw [hF, hJ] at hN
    field_simp at hN
    field_simp
    linear_combination hN
  refine ⟨key, ?_⟩
  unfold equilibrium_sc
  rw [key]; ring

/-- Pissarides, (9.38)–(9.39), p. 220: with `σ(s, z) = zh(s)` the marginal cost is `zh′(s)`, and
(9.37) becomes `szh′(s) = β(1 − t)pcθ/(1 − β)` (Chapter 5's (5.32) at tightness `(1 − t)θ`). -/
theorem eq_9_38_39 {β t p c z s θ : ℝ} {h h' : ℝ → ℝ} (hd : HasDerivAt h (h' s) s) :
    HasDerivAt (fun x => z * h x) (z * h' s) s ∧
      (s * (z * h' s) = β * (1 - t) / (1 - β) * p * c * θ ↔
        z * s * h' s = β / (1 - β) * p * c * ((1 - t) * θ)) := by
  refine ⟨hd.const_mul z, ?_⟩
  rw [← eq_5_32, equilibrium_sc]
  constructor <;> intro hh <;> linear_combination hh

/-- Pissarides, p. 220: with `h′ > 0` and `h′` nondecreasing on `s > 0` (`h″ ≥ 0`),
`s ↦ sh′(s)` is strictly increasing on `s > 0`. -/
theorem intensity_sh_strictMono {h' : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < h' s)
    (hmono : MonotoneOn h' (Set.Ioi 0)) : StrictMonoOn (fun s => s * h' s) (Set.Ioi 0) := by
  intro s₁ h₁ s₂ h₂ hlt
  simp only [Set.mem_Ioi] at h₁ h₂
  have := hmono h₁ h₂ hlt.le
  have := hpos s₁ h₁
  simp only
  nlinarith

/-- Pissarides, p. 221: "under (9.38), intensity depends on the marginal tax rate ... when we
control for `θ`, neither the progressivity of taxation nor the replacement rate influence
intensity": (9.39) involves only `t`, `θ`, `z` and `p`, and has at most one positive solution
(`z > 0`, `h′ > 0` nondecreasing). -/
theorem intensity_unique {β t p c z θ s₁ s₂ : ℝ} {h' : ℝ → ℝ} (hz : 0 < z)
    (hpos : ∀ s, 0 < s → 0 < h' s) (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (h₁ : s₁ * z * h' s₁ = β * (1 - t) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t) / (1 - β) * p * c * θ) : s₁ = s₂ := by
  have hsm := intensity_sh_strictMono hpos hmono
  have e : s₁ * h' s₁ = s₂ * h' s₂ := by
    have : z * (s₁ * h' s₁) = z * (s₂ * h' s₂) := by linear_combination h₁ - h₂
    exact mul_left_cancel₀ hz.ne' this
  exact hsm.injOn hs₁ hs₂ e

/-- Pissarides, p. 221: "Since the marginal tax rate reduces the worker's share, intensity
falls": for `0 < β < 1`, `p, c, θ, z > 0` and `t₁ < t₂ < 1`, the solutions `sᵢ > 0` of (9.39)
satisfy `s₂ < s₁`. -/
theorem intensity_t {β p c z θ t₁ t₂ s₁ s₂ : ℝ} {h' : ℝ → ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ) (hz : 0 < z) (ht : t₁ < t₂)
    (hpos : ∀ s, 0 < s → 0 < h' s) (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁)
    (hs₂ : 0 < s₂) (h₁ : s₁ * z * h' s₁ = β * (1 - t₁) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t₂) / (1 - β) * p * c * θ) : s₂ < s₁ := by
  have hsm := intensity_sh_strictMono hpos hmono
  have hk : 0 < β / (1 - β) * p * c * θ := by
    have : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
    positivity
  have hlt : z * (s₂ * h' s₂) < z * (s₁ * h' s₁) := by
    have e₁ : z * (s₁ * h' s₁) = (1 - t₁) * (β / (1 - β) * p * c * θ) := by
      linear_combination h₁
    have e₂ : z * (s₂ * h' s₂) = (1 - t₂) * (β / (1 - β) * p * c * θ) := by
      linear_combination h₂
    rw [e₁, e₂]
    exact mul_lt_mul_of_pos_right (by linarith) hk
  have := lt_of_mul_lt_mul_left hlt hz.le
  exact (hsm.lt_iff_lt hs₂ hs₁).mp this

/-- Pissarides, (9.40), p. 221: with variable intensity the Beveridge curve is
`u = λ/(λ + θq(s, θ))` (Chapter 5's (5.8) with `a = 1`). -/
theorem eq_9_40 (MF : DMMatchingFn) {lam s θ u : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    (hθ : 0 < θ) :
    (lam * (1 - u) = θ * matching_q MF s 1 θ * u ↔
        u = lam / (lam + θ * matching_q MF s 1 θ)) ∧
      0 < lam / (lam + θ * matching_q MF s 1 θ) ∧ lam / (lam + θ * matching_q MF s 1 θ) < 1 :=
  eq_5_8 MF hlam hs one_pos hθ

/-- Pissarides, p. 221: "A rise in the marginal tax rate shifts the Beveridge curve to the right,
implying more unemployment": at given `θ > 0`, if `sᵢ` solve (9.39) at `t₁ < t₂`, steady-state
unemployment `λ/(λ + qʷ(s, θ))` is strictly higher at `t₂`. -/
theorem intensity_beveridge_t (MF : DMMatchingFn) {lam β p c z θ t₁ t₂ s₁ s₂ : ℝ}
    {h' : ℝ → ℝ} (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hp : 0 < p) (hc : 0 < c)
    (hθ : 0 < θ) (hz : 0 < z) (ht : t₁ < t₂) (hpos : ∀ s, 0 < s → 0 < h' s)
    (hmono : MonotoneOn h' (Set.Ioi 0)) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : s₁ * z * h' s₁ = β * (1 - t₁) / (1 - β) * p * c * θ)
    (h₂ : s₂ * z * h' s₂ = β * (1 - t₂) / (1 - β) * p * c * θ) :
    lam / (lam + matching_qw MF s₁ 1 θ) < lam / (lam + matching_qw MF s₂ 1 θ) := by
  have hs := intensity_t hβ0 hβ1 hp hc hθ hz ht hpos hmono hs₁ hs₂ h₁ h₂
  exact matching_beveridge_shift MF hlam hs₂ one_pos hθ hs.le le_rfl le_rfl (Or.inl hs)

end Pissarides.Policy
