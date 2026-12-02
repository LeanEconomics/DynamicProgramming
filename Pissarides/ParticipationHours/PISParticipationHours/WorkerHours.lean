/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# §7.3: hours of work chosen by the worker

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §7.3, pp. 175–176 and 178. Instantaneous
utility in employment is (7.17) `w·h·φ(1 − h)`, `0 ≤ h ≤ 1`, with `φ′ > 0`, `φ″ ≤ 0`. Throughout,
`φ` has derivative `dφ` everywhere, `φ > 0` on `(0, 1]`, `dφ > 0` on `[0, 1]` and `dφ` is
nonincreasing on `[0, 1]` (the book's `φ″ ≤ 0`); `hours_example_linear` shows `φ(x) = x`
satisfies all of this.

* `hours_elast`: the elasticity `φ′(1 − h)h/φ(1 − h)`; `hours_ratio_strictMono` and
  `hours_elast_strictMono` (p. 178, "by the concavity of `φ(1 − h)`, the elasticity expression in
  (7.31) increases in `h`"): `φ′(1 − h)/φ(1 − h)` and the elasticity are strictly increasing on
  `[0, 1)`.
* (7.18)–(7.19) (`hours_value`): the worker's value `W(h) = (w·hφ(1 − h) + λU)/(r + λ)`.
* (7.20): `eq_7_20` — an interior local maximum of `W` has elasticity `1`; `hours_worker_optimum`
  — conversely elasticity `1` at an interior `h₀` makes `h₀` the unique maximiser of `W` on
  `[0, 1]`; `hours_worker_independent` — the hours chosen do not depend on `w`, `U`, `r`, `λ` or
  `θ` (p. 176).
-/

namespace Pissarides.ParticipationHours

open Set

/-- Pissarides, (7.20), p. 176: the elasticity `φ′(1 − h)h/φ(1 − h)` of the utility of leisure
with respect to hours of work. -/
noncomputable def hours_elast (φ dφ : ℝ → ℝ) (h : ℝ) : ℝ := dφ (1 - h) / φ (1 - h) * h

/-- Pissarides, (7.17), p. 175: with `φ′ > 0` on `[0, 1]`, `φ` is strictly increasing on
`[0, 1]`. -/
theorem hours_phi_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) : StrictMonoOn φ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun x _ => (hφ x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hφ x).deriv]
  exact hd x (Ioo_subset_Icc_self hx)

/-- Pissarides, p. 178: `h ↦ φ′(1 − h)/φ(1 − h)` is strictly increasing on `[0, 1)`
(`φ′(1 − h)` rises with `h` as `φ″ ≤ 0`, and `φ(1 − h) > 0` falls). -/
theorem hours_ratio_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) :
    StrictMonoOn (fun h => dφ (1 - h) / φ (1 - h)) (Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hmem : ∀ x ∈ Ico (0 : ℝ) 1, 1 - x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hφa : 0 < φ (1 - a) := hpos _ ⟨by linarith, by linarith⟩
  have hφb : 0 < φ (1 - b) := hpos _ ⟨by linarith, by linarith⟩
  have hφab : φ (1 - b) < φ (1 - a) :=
    hours_phi_strictMono hφ hd (hmem b ⟨hb0, hb1⟩) (hmem a ⟨ha0, ha1⟩) (by linarith)
  have hdab : dφ (1 - a) ≤ dφ (1 - b) :=
    hconc (hmem b ⟨hb0, hb1⟩) (hmem a ⟨ha0, ha1⟩) (by linarith)
  have hdb : 0 < dφ (1 - b) := hd _ (hmem b ⟨hb0, hb1⟩)
  simp only
  calc dφ (1 - a) / φ (1 - a) ≤ dφ (1 - b) / φ (1 - a) :=
        div_le_div_of_nonneg_right hdab hφa.le
    _ < dφ (1 - b) / φ (1 - b) := div_lt_div_of_pos_left hdb hφb hφab

/-- Pissarides, p. 178: "By the concavity of `φ(1 − h)`, the elasticity expression in (7.31)
increases in `h`": `hours_elast` is strictly increasing on `[0, 1)`. -/
theorem hours_elast_strictMono {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x)
    (hconc : AntitoneOn dφ (Icc 0 1)) : StrictMonoOn (hours_elast φ dφ) (Ico 0 1) := by
  intro a ha b hb hab
  have hG := hours_ratio_strictMono hφ hpos hd hconc ha hb hab
  simp only at hG
  have hGb : 0 < dφ (1 - b) / φ (1 - b) :=
    div_pos (hd _ ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (hpos _ ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  simp only [hours_elast]
  calc dφ (1 - a) / φ (1 - a) * a ≤ dφ (1 - b) / φ (1 - b) * a :=
        mul_le_mul_of_nonneg_right hG.le ha.1
    _ < dφ (1 - b) / φ (1 - b) * b := mul_lt_mul_of_pos_left hab hGb

/-- Pissarides, (7.17), p. 175: `h ↦ hφ(1 − h)` has derivative `φ(1 − h) − hφ′(1 − h)`. -/
theorem hours_g_hasDerivAt {φ dφ : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x) (h : ℝ) :
    HasDerivAt (fun t => t * φ (1 - t)) (φ (1 - h) - h * dφ (1 - h)) h := by
  have h1 : HasDerivAt (fun t => φ (1 - t)) (dφ (1 - h) * (-1)) h :=
    (hφ (1 - h)).comp h ((hasDerivAt_id' h).const_sub 1)
  refine ((hasDerivAt_id' h).mul h1).congr_deriv ?_
  ring

/-- Pissarides, (7.18)–(7.19), p. 176: given `U`, the asset equation
`rW = w·hφ(1 − h) + λ(U − W)` (`r + λ > 0`) has the solution
`W(h) = (w·hφ(1 − h) + λU)/(r + λ)`. -/
theorem hours_value {r lam w h φh U W : ℝ} (hrl : 0 < r + lam)
    (h19 : r * W = w * (h * φh) + lam * (U - W)) :
    W = (w * (h * φh) + lam * U) / (r + lam) := by
  rw [eq_div_iff hrl.ne']; linarith

/-- Pissarides, (7.20), p. 176: "If hours of work are chosen by workers, `h` maximizes `W` for
given `w` and `U`. Hence optimum hours satisfy `φ′(1 − h)h/φ(1 − h) = 1`": at an interior local
maximum `h₀ ∈ (0, 1)` of `W(h) = (w·hφ(1 − h) + λU)/(r + λ)` (`w > 0`, `r + λ > 0`), the
elasticity is `1`. -/
theorem eq_7_20 {φ dφ : ℝ → ℝ} {r lam w U h₀ : ℝ} (hφ : ∀ x, HasDerivAt φ (dφ x) x)
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x) (hrl : 0 < r + lam) (hw : 0 < w)
    (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (fun h => (w * (h * φ (1 - h)) + lam * U) / (r + lam)) h₀) :
    hours_elast φ dφ h₀ = 1 := by
  have hD : HasDerivAt (fun h => (w * (h * φ (1 - h)) + lam * U) / (r + lam))
      (w * (φ (1 - h₀) - h₀ * dφ (1 - h₀)) / (r + lam)) h₀ :=
    (((hours_g_hasDerivAt hφ h₀).const_mul w).add_const (lam * U)).div_const (r + lam)
  have h0 := hmax.hasDerivAt_eq_zero hD
  have hφ0 : 0 < φ (1 - h₀) := hpos _ ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hz : φ (1 - h₀) - h₀ * dφ (1 - h₀) = 0 := by
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hrl.ne') with h | h
    · exact absurd h hw.ne'
    · exact h
  rw [hours_elast, div_mul_eq_mul_div, div_eq_one_iff_eq hφ0.ne']
  linarith

/-- Pissarides, (7.20), p. 176, sufficiency and uniqueness: if `h₀ ∈ (0, 1)` has elasticity `1`,
then `h₀` is the unique maximiser on `[0, 1]` of `W(h) = (w·hφ(1 − h) + λU)/(r + λ)` for every
`w > 0`, `r + λ > 0` and `U` (the derivative `wφ(1 − h)(1 − elasticity)/(r + λ)` is positive
below `h₀` and negative above, by `hours_elast_strictMono`). -/
theorem hours_worker_optimum {φ dφ : ℝ → ℝ} {r lam w U h₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1))
    (hrl : 0 < r + lam) (hw : 0 < w) (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (he : hours_elast φ dφ h₀ = 1) :
    ∀ h ∈ Icc (0 : ℝ) 1, h ≠ h₀ →
      (w * (h * φ (1 - h)) + lam * U) / (r + lam) <
        (w * (h₀ * φ (1 - h₀)) + lam * U) / (r + lam) := by
  have hE := hours_elast_strictMono hφ hpos hd hconc
  set g : ℝ → ℝ := fun t => t * φ (1 - t) with hg
  have hgd : ∀ x, φ (1 - x) ≠ 0 → deriv g x = φ (1 - x) * (1 - hours_elast φ dφ x) :=
    fun x h0 => by
      rw [(hours_g_hasDerivAt hφ x).deriv, hours_elast]
      field_simp
  have hcont : Continuous g :=
    continuous_id.mul ((continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt).comp
      (continuous_const.sub continuous_id))
  have hup : StrictMonoOn g (Icc 0 h₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 h₀) hcont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hx1 : x < 1 := by linarith [hx.2, hh.2]
    have hφx : 0 < φ (1 - x) := hpos _ ⟨by linarith, by linarith [hx.1]⟩
    rw [hgd x hφx.ne']
    have hlt : hours_elast φ dφ x < hours_elast φ dφ h₀ :=
      hE ⟨hx.1.le, hx1⟩ ⟨hh.1.le, hh.2⟩ hx.2
    exact mul_pos hφx (by linarith)
  have hdown : StrictAntiOn g (Icc h₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc h₀ 1) hcont.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hφx : 0 < φ (1 - x) := hpos _ ⟨by linarith [hx.2], by linarith [hx.1, hh.1]⟩
    rw [hgd x hφx.ne']
    have hlt : hours_elast φ dφ h₀ < hours_elast φ dφ x :=
      hE ⟨hh.1.le, hh.2⟩ ⟨by linarith [hx.1, hh.1], hx.2⟩ hx.1
    exact mul_neg_of_pos_of_neg hφx (by linarith)
  intro h hmem hne
  have hlt : g h < g h₀ := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hup ⟨hmem.1, hl.le⟩ ⟨hh.1.le, le_rfl⟩ hl
    · exact hdown ⟨le_rfl, hh.2.le⟩ ⟨hl.le, hmem.2⟩ hl
  simp only [hg] at hlt
  exact div_lt_div_of_pos_right (by nlinarith) hrl

/-- Pissarides, p. 176: "The wage rate does not affect hours ... Labor-market tightness does not
affect hours": if `h₀ ∈ (0, 1)` is a local maximum of the worker's value for one
`(w₁, U₁, r₁, λ₁)` (with `U₁` depending on `θ`), it maximises the worker's value on `[0, 1]` for
every other `(w₂, U₂, r₂, λ₂)` with `w₂ > 0`, `r₂ + λ₂ > 0`. -/
theorem hours_worker_independent {φ dφ : ℝ → ℝ} {r₁ lam₁ w₁ U₁ r₂ lam₂ w₂ U₂ h₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (dφ x) x) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 < dφ x) (hconc : AntitoneOn dφ (Icc 0 1))
    (hrl₁ : 0 < r₁ + lam₁) (hw₁ : 0 < w₁) (hrl₂ : 0 < r₂ + lam₂) (hw₂ : 0 < w₂)
    (hh : h₀ ∈ Ioo (0 : ℝ) 1)
    (hmax : IsLocalMax (fun h => (w₁ * (h * φ (1 - h)) + lam₁ * U₁) / (r₁ + lam₁)) h₀) :
    ∀ h ∈ Icc (0 : ℝ) 1, (w₂ * (h * φ (1 - h)) + lam₂ * U₂) / (r₂ + lam₂) ≤
      (w₂ * (h₀ * φ (1 - h₀)) + lam₂ * U₂) / (r₂ + lam₂) := by
  have he := eq_7_20 hφ hpos hrl₁ hw₁ hh hmax
  intro h hmem
  rcases eq_or_ne h h₀ with rfl | hne
  · exact le_rfl
  · exact (hours_worker_optimum hφ hpos hd hconc hrl₂ hw₂ hh he h hmem hne).le

/-- Pissarides, (7.17) and (7.20), pp. 175–176: the hypotheses on `φ` are satisfiable:
`φ(x) = x` has derivative `1 > 0`, is positive on `(0, 1]` and `φ′` is (constant, hence)
nonincreasing; its elasticity is `h/(1 − h)` and the worker chooses `h = 1/2`. -/
theorem hours_example_linear :
    (∀ x : ℝ, HasDerivAt (fun y : ℝ => y) ((fun _ : ℝ => (1 : ℝ)) x) x) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, 0 < (fun y : ℝ => y) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 < (fun _ : ℝ => (1 : ℝ)) x) ∧
      AntitoneOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) ∧
      (∀ h, h ≠ 1 → hours_elast (fun y => y) (fun _ => 1) h = h / (1 - h)) ∧
      hours_elast (fun y => y) (fun _ => 1) (1 / 2) = 1 := by
  refine ⟨fun x => hasDerivAt_id' x, fun x hx => hx.1, fun _ _ => one_pos,
    fun _ _ _ _ _ => le_rfl, fun h hh => ?_, ?_⟩
  · simp only [hours_elast]
    field_simp
  · simp only [hours_elast]
    norm_num

end Pissarides.ParticipationHours
