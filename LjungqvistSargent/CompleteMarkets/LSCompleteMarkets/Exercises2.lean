/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv

/-!
# Exercise 8.3: existence of a representative consumer

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.3, pp. 305–306.

Consumers have one-period utilities `u`, `w`, increasing, strictly concave and differentiable on
`(0, ∞)`; the planner with weight `θ ∈ (0, 1)` solves
`v_θ(c) = max θ u(c₁) + (1 − θ) w(c₂)` subject to `c₁ + c₂ = c`.

We take an interior Pareto optimal allocation `c ↦ (c₁(c), c − c₁(c))` characterised by the
first-order condition `θ u'(c₁) = (1 − θ) w'(c₂)` (the book's starting point) and prove:

* the first-order condition gives the maximum: `v_θ(c) = θ u(c₁(c)) + (1 − θ) w(c₂(c))`
  (`exercise_8_3_max`, from the tangent-line inequality for concave functions
  `ls_concave_tangent`);
* `v_θ` is concave (`exercise_8_3_concave`);
* `v_θ'(c) = θ u'(c₁(c)) = (1 − θ) w'(c₂(c))` (`exercise_8_3_deriv`): the envelope argument,
  proved by squeezing `v_θ(c + h) − v_θ(c) − v_θ'(c) h` between `0` and a remainder of `u`.

Only concavity (not strict concavity) and differentiability of `u` and `w` are used; strict
concavity makes the maximiser unique but is not needed for the three claims.
-/

namespace LS.CompleteMarkets

open Set Filter Topology Asymptotics

/-- The tangent-line inequality: a concave function lies below its tangent,
`f y ≤ f x + f'(x) (y − x)` for `x, y ∈ S`. -/
theorem ls_concave_tangent {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {x y f' : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f y ≤ f x + f' * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have h := hf.slope_le_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxy)] at h
    linarith
  · simp
  · have h := hf.le_slope_of_hasDerivAt hy hx hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at h
    linarith

/-- The planner's value at the allocation `c₁ = c1 c`, `c₂ = c − c1 c`. -/
noncomputable def ls_repValue (θ : ℝ) (u w c1 : ℝ → ℝ) (c : ℝ) : ℝ :=
  θ * u (c1 c) + (1 - θ) * w (c - c1 c)

variable {θ : ℝ} {u w u' w' c1 : ℝ → ℝ}

/-- LS, Exercise 8.3, p. 305: if `0 < c₁ < c` satisfies `θ u'(c₁) = (1 − θ) w'(c − c₁)`, then
`c₁` maximises `θ u(x) + (1 − θ) w(c − x)` over `0 < x < c`, so the planner's value is
`v_θ(c) = θ u(c₁) + (1 − θ) w(c − c₁)`. -/
theorem exercise_8_3_max (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) {c x : ℝ} (hc1 : 0 < c1 c) (hc2 : 0 < c - c1 c)
    (hdu : HasDerivAt u (u' (c1 c)) (c1 c)) (hdw : HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) (hx : 0 < x) (hxc : 0 < c - x) :
    θ * u x + (1 - θ) * w (c - x) ≤ ls_repValue θ u w c1 c := by
  have e1 := mul_le_mul_of_nonneg_left (ls_concave_tangent hu hc1 hx hdu) hθ0.le
  have e2 := mul_le_mul_of_nonneg_left (ls_concave_tangent hw hc2 (mem_Ioi.mpr hxc) hdw)
    (sub_nonneg.mpr hθ1.le)
  simp only [ls_repValue]
  have : θ * (u' (c1 c) * (x - c1 c)) + (1 - θ) * (w' (c - c1 c) * (c - x - (c - c1 c))) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hfoc]; ring
  nlinarith

/-- LS, Exercise 8.3, p. 305: the representative consumer's utility `v_θ` is concave on
`(0, ∞)`, given an interior Pareto optimal allocation at every `c > 0`. -/
theorem exercise_8_3_concave (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) (hc1 : ∀ c, 0 < c → 0 < c1 c) (hc2 : ∀ c, 0 < c → 0 < c - c1 c)
    (hdu : ∀ c, 0 < c → HasDerivAt u (u' (c1 c)) (c1 c))
    (hdw : ∀ c, 0 < c → HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : ∀ c, 0 < c → θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) :
    ConcaveOn ℝ (Ioi 0) (ls_repValue θ u w c1) := by
  refine ⟨convex_Ioi 0, fun c hc c' hc' a b ha hb hab ↦ ?_⟩
  have hc : (0 : ℝ) < c := hc
  have hc' : (0 : ℝ) < c' := hc'
  have hz : 0 < a • c + b • c' := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' hc) (smul_nonneg hb hc'.le)
  have hx : 0 < a • c1 c + b • c1 c' := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc1 c' hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' (hc1 c hc)) (smul_nonneg hb (hc1 c' hc').le)
  have hy : 0 < a • (c - c1 c) + b • (c' - c1 c') := by
    rcases ha.eq_or_lt with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      simpa using hc2 c' hc'
    · exact add_pos_of_pos_of_nonneg (smul_pos ha' (hc2 c hc))
        (smul_nonneg hb (hc2 c' hc').le)
  have hyc : a • c + b • c' - (a • c1 c + b • c1 c') = a • (c - c1 c) + b • (c' - c1 c') := by
    simp only [smul_eq_mul]; ring
  have hmax := exercise_8_3_max hθ0 hθ1 hu hw (hc1 _ hz) (hc2 _ hz) (hdu _ hz) (hdw _ hz)
    (hfoc _ hz) hx (by rw [hyc]; exact hy)
  have cu := hu.2 (mem_Ioi.mpr (hc1 c hc)) (mem_Ioi.mpr (hc1 c' hc')) ha hb hab
  have cw := hw.2 (mem_Ioi.mpr (hc2 c hc)) (mem_Ioi.mpr (hc2 c' hc')) ha hb hab
  rw [hyc] at hmax
  simp only [ls_repValue, smul_eq_mul] at *
  have h1 := mul_le_mul_of_nonneg_left cu hθ0.le
  have h2 := mul_le_mul_of_nonneg_left cw (sub_nonneg.mpr hθ1.le)
  nlinarith

/-- LS, Exercise 8.3, p. 305: `v_θ'(c) = θ u'(c₁(c)) = (1 − θ) w'(c₂(c))`. -/
theorem exercise_8_3_deriv (hθ0 : 0 < θ) (hθ1 : θ < 1) (hu : ConcaveOn ℝ (Ioi 0) u)
    (hw : ConcaveOn ℝ (Ioi 0) w) (hc1 : ∀ c, 0 < c → 0 < c1 c) (hc2 : ∀ c, 0 < c → 0 < c - c1 c)
    (hdu : ∀ c, 0 < c → HasDerivAt u (u' (c1 c)) (c1 c))
    (hdw : ∀ c, 0 < c → HasDerivAt w (w' (c - c1 c)) (c - c1 c))
    (hfoc : ∀ c, 0 < c → θ * u' (c1 c) = (1 - θ) * w' (c - c1 c)) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (ls_repValue θ u w c1) (θ * u' (c1 c)) c ∧
      θ * u' (c1 c) = (1 - θ) * w' (c - c1 c) := by
  refine ⟨?_, hfoc c hc⟩
  set x := c1 c
  set m := θ * u' x
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hu0 := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hdu c hc))
  refine IsBigO.trans_isLittleO (g := fun h ↦ u (x + h) - u x - h • u' x) ?_ hu0
  refine IsBigO.of_bound θ ?_
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), -x < h := Ioi_mem_nhds (by linarith [hc1 c hc])
  filter_upwards [hev] with h hh
  have hxh : 0 < x + h := by linarith
  have hch : 0 < c + h := by linarith [hc2 c hc]
  -- upper bound: `v(c + h) ≤ v(c) + m h`
  have hup : ls_repValue θ u w c1 (c + h) ≤ ls_repValue θ u w c1 c + m * h := by
    have e1 := mul_le_mul_of_nonneg_left
      (ls_concave_tangent hu (hc1 c hc) (hc1 _ hch) (hdu c hc)) hθ0.le
    have e2 := mul_le_mul_of_nonneg_left
      (ls_concave_tangent hw (hc2 c hc) (mem_Ioi.mpr (hc2 _ hch)) (hdw c hc))
      (sub_nonneg.mpr hθ1.le)
    have hf := hfoc c hc
    simp only [ls_repValue, m]
    have : θ * (u' x * (c1 (c + h) - x)) +
        (1 - θ) * (w' (c - x) * (c + h - c1 (c + h) - (c - x))) = θ * u' x * h := by
      rw [← mul_assoc, ← mul_assoc, hf]; ring
    nlinarith
  -- lower bound: `v(c + h) ≥ θ u(x + h) + (1 − θ) w(c − x)`
  have hlo := exercise_8_3_max hθ0 hθ1 hu hw (hc1 _ hch) (hc2 _ hch) (hdu _ hch) (hdw _ hch)
    (hfoc _ hch) hxh (by linarith [hc2 c hc] : 0 < c + h - (x + h))
  have hsimp : c + h - (x + h) = c - x := by ring
  rw [hsimp] at hlo
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hV : ls_repValue θ u w c1 c = θ * u x + (1 - θ) * w (c - x) := rfl
  have hr := neg_abs_le (u (x + h) - u x - h * u' x)
  rw [abs_of_nonpos (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left hr hθ0.le]

end LS.CompleteMarkets
