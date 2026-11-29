/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Basics: the employed value, convexity tools, the Hopenhayn–Nicolini hazard

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §23.2, pp. 988–989 and
§23.2.5, p. 994.

* (23.2.2): an employed worker's value `V^e = u(w)/(1 − β)` is the discounted sum of `u(w)`
  (`eq_23_2_2`).
* Tools used throughout the chapter: a concave function lies below its tangent line
  (`ui_concave_tangent`); for a convex cost function `C` a strictly smaller derivative means a
  strictly smaller argument (`ui_lt_of_deriv_lt`), and for a strictly convex `C` equal derivatives
  mean equal arguments (`ui_eq_of_deriv_eq`); for a strictly concave utility `u`, a smaller
  `1/u′(c)` means smaller consumption (`ui_lt_of_inv_deriv_lt`).
* The hazard `p(a) = 1 − exp(−ra)` used by Hopenhayn and Nicolini (p. 994) satisfies the
  chapter's assumptions: `p(0) = 0`, `p(a) ∈ [0, 1]` for `a ≥ 0`, `p` strictly increasing and
  strictly concave, `p′(a) = r e^{−ra}` (`ui_hnP_zero`, `ui_hnP_mem`, `ui_hnP_strictMono`,
  `ui_hnP_strictConcave`, `ui_hnP_hasDerivAt`).
-/

namespace LS.UnemploymentInsurance

open Real

/-- The value of an employed worker, (23.2.2): `V^e = u(w)/(1 − β)`. -/
noncomputable def ui_Ve (u : ℝ → ℝ) (w β : ℝ) : ℝ := u w / (1 - β)

/-- LS, (23.2.2), p. 989: once employed the worker sets `a = 0` and earns `u(w)` forever, so
`∑ βᵗ u(w) = u(w)/(1 − β) = V^e`. -/
theorem eq_23_2_2 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u : ℝ → ℝ) (w : ℝ) :
    HasSum (fun t : ℕ => β ^ t * u w) (ui_Ve u w β) := by
  have h := (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right (u w)
  have hne : (1 - β) ≠ 0 := by linarith
  convert h using 1
  rw [ui_Ve]
  field_simp

/-- A concave function lies below its tangent line: `f b ≤ f a + f′(a)(b − a)` for `a, b ∈ S`. -/
theorem ui_concave_tangent {S : Set ℝ} {f : ℝ → ℝ} {d a b : ℝ} (hf : ConcaveOn ℝ S f)
    (ha : a ∈ S) (hb : b ∈ S) (hd : HasDerivAt f d a) : f b ≤ f a + d * (b - a) := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have h := hf.slope_le_of_hasDerivAt ha hb hab hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  · subst hab
    simp
  · have h := hf.le_slope_of_hasDerivAt hb ha hab hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

/-- For a convex differentiable `C` on `S`, `C′(x) < C′(y)` forces `x < y`. -/
theorem ui_lt_of_deriv_lt {S : Set ℝ} {C dC : ℝ → ℝ} (hC : ConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : dC x < dC y) : x < y := by
  by_contra hxy
  have hmono := hC.monotoneOn_deriv (fun z hz => (hd z hz).differentiableAt)
  have := hmono hy hx (not_lt.1 hxy)
  rw [(hd y hy).deriv, (hd x hx).deriv] at this
  linarith

/-- For a strictly convex differentiable `C` on `S`, `C′(x) = C′(y)` forces `x = y`. -/
theorem ui_eq_of_deriv_eq {S : Set ℝ} {C dC : ℝ → ℝ} (hC : StrictConvexOn ℝ S C)
    (hd : ∀ x ∈ S, HasDerivAt C (dC x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : dC x = dC y) : x = y := by
  have hmono := hC.strictMonoOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hmono.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv, h]

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) < 1/u′(y)` forces
`x < y`. -/
theorem ui_lt_of_inv_deriv_lt {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) (hpos : ∀ x ∈ S, 0 < du x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x < 1 / du y) : x < y := by
  have hanti := hu.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  have hlt : du y < du x := by
    have h1 := hpos x hx
    have h2 := hpos y hy
    rwa [one_div_lt_one_div h1 h2] at h
  by_contra hxy
  rcases (not_lt.1 hxy).lt_or_eq with hyx | hyx
  · have := hanti hy hx hyx
    rw [(hd y hy).deriv, (hd x hx).deriv] at this
    linarith
  · subst hyx
    exact lt_irrefl _ hlt

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) = 1/u′(y)` forces
`x = y`. -/
theorem ui_eq_of_inv_deriv_eq {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x = 1 / du y) : x = y := by
  have hanti := hu.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hanti.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv]
  have h' := congrArg (fun z => 1 / z) h
  simpa using h'

/-- For a strictly concave differentiable `u` on `S` with `u′ > 0`, `1/u′(x) ≤ 1/u′(y)` forces
`x ≤ y`. -/
theorem ui_le_of_inv_deriv_le {S : Set ℝ} {u du : ℝ → ℝ} (hu : StrictConcaveOn ℝ S u)
    (hd : ∀ x ∈ S, HasDerivAt u (du x) x) (hpos : ∀ x ∈ S, 0 < du x) {x y : ℝ} (hx : x ∈ S)
    (hy : y ∈ S) (h : 1 / du x ≤ 1 / du y) : x ≤ y := by
  rcases h.lt_or_eq with h | h
  · exact (ui_lt_of_inv_deriv_lt hu hd hpos hx hy h).le
  · exact (ui_eq_of_inv_deriv_eq hu hd hx hy h).le

/-- For a strictly concave differentiable `f` on `S`, `f′(y) < f′(x)` forces `x < y`. -/
theorem ui_lt_of_deriv_gt {S : Set ℝ} {f df : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    (hd : ∀ x ∈ S, HasDerivAt f (df x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : df y < df x) : x < y := by
  have hanti := hf.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  by_contra hxy
  rcases (not_lt.1 hxy).lt_or_eq with hyx | hyx
  · have := hanti hy hx hyx
    rw [(hd y hy).deriv, (hd x hx).deriv] at this
    linarith
  · subst hyx
    exact lt_irrefl _ h

/-- For a strictly concave differentiable `f` on `S`, `f′(x) = f′(y)` forces `x = y`. -/
theorem ui_eq_of_deriv_eq_concave {S : Set ℝ} {f df : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    (hd : ∀ x ∈ S, HasDerivAt f (df x) x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (h : df x = df y) : x = y := by
  have hanti := hf.strictAntiOn_deriv (fun z hz => (hd z hz).differentiableAt)
  refine hanti.injOn hx hy ?_
  rw [(hd x hx).deriv, (hd y hy).deriv, h]

/-- The Hopenhayn–Nicolini hazard `p(a) = 1 − exp(−ra)` (LS, p. 994). -/
noncomputable def ui_hnP (r a : ℝ) : ℝ := 1 - Real.exp (-(r * a))

/-- LS, p. 994: the hazard `p(a) = 1 − exp(−ra)` has `p(0) = 0`. -/
theorem ui_hnP_zero (r : ℝ) : ui_hnP r 0 = 0 := by
  simp [ui_hnP]

/-- LS, p. 994: `p′(a) = r exp(−ra)`. -/
theorem ui_hnP_hasDerivAt (r a : ℝ) :
    HasDerivAt (ui_hnP r) (r * Real.exp (-(r * a))) a := by
  have h : HasDerivAt (fun x => -(r * x)) (-(r * 1)) a :=
    ((hasDerivAt_id a).const_mul r).neg
  have h2 := (h.exp).const_sub 1
  convert h2 using 1
  · rfl
  · ring

/-- LS, p. 988 (assumption on `p`) for the hazard of p. 994: `p(a) ∈ [0, 1]` for `a ≥ 0`
when `r ≥ 0`. -/
theorem ui_hnP_mem {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) :
    0 ≤ ui_hnP r a ∧ ui_hnP r a ≤ 1 := by
  have h1 : Real.exp (-(r * a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h2 : 0 < Real.exp (-(r * a)) := Real.exp_pos _
  unfold ui_hnP
  constructor <;> linarith

/-- LS, p. 988 for the hazard of p. 994: `p` is strictly increasing when `r > 0`. -/
theorem ui_hnP_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (ui_hnP r) := by
  intro x y hxy
  unfold ui_hnP
  have : Real.exp (-(r * y)) < Real.exp (-(r * x)) := by
    rw [Real.exp_lt_exp]
    nlinarith
  linarith

/-- LS, p. 988 for the hazard of p. 994: `p` is strictly concave when `r > 0`. -/
theorem ui_hnP_strictConcave {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ Set.univ (ui_hnP r) := by
  have hcont : Continuous (ui_hnP r) := by
    unfold ui_hnP
    fun_prop
  refine StrictAnti.strictConcaveOn_univ_of_deriv hcont ?_
  intro x y hxy
  rw [(ui_hnP_hasDerivAt r x).deriv, (ui_hnP_hasDerivAt r y).deriv]
  have : Real.exp (-(r * y)) < Real.exp (-(r * x)) := by
    rw [Real.exp_lt_exp]
    nlinarith
  exact mul_lt_mul_of_pos_left this hr

end LS.UnemploymentInsurance
