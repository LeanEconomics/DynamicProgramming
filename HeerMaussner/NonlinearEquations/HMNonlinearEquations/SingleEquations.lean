/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import AKMMComputationalTools.Bisection
import AKMMComputationalTools.Newton
import Mathlib.Order.Monotone.Basic

/-!
# Single equations: bisection, Newton–Raphson and the secant method

HM, §15.3.1, pp. 815–818.

* Bisection: a continuous, *strictly* monotone `f` with `f(a)f(b) ≤ 0` has exactly one zero in
  `[a, b]` (`bisection_unique_root`). Algorithm 15.3.1 is AKMM's `bisect` (its step replaces `a`
  by `p` when `f(a)f(p) > 0`, else `b`, exactly as Step 6): the intervals halve
  (`algorithm_15_3_1_length`), bracket a zero and converge to it (`algorithm_15_3_1_converges`),
  and the parameter test of Step 5 is met after finitely many steps
  (`algorithm_15_3_1_terminates`).
* Newton–Raphson (15.10): the step is the zero of the tangent `g⁰` (`eq_15_10`) and converges
  quadratically near a simple zero of a `C²` function (`eq_15_10_converges`), from AKMM's
  `newton_converges`.
* Secant (15.11): the printed step `xˢ − (x^{s+1} − xˢ)f(xˢ)/(f(x^{s+1}) − f(xˢ))` is the zero of
  the secant through `(xˢ, f(xˢ))` and `(x^{s+1}, f(x^{s+1}))` and equals the usual form based at
  `x^{s+1}` (`eq_15_11`, `eq_15_11_secant_line`).

Departure: the book's uniqueness claim assumes `f` "monotone"; this is false for a merely monotone
`f` (`bisection_monotone_counterexample`: a continuous nondecreasing `f` on `[0, 3]` with
`f(0) < 0 < f(3)` and two zeros), and is proved for strictly monotone `f`.
-/

namespace HM.NonlinearEquations

open Filter Topology AKMM.ComputationalTools

/-- HM, §15.3.1, p. 815, corrected: if `f` is continuous and *strictly* monotone on `[a, b]` and
`f(a)`, `f(b)` are of opposite sign, there is a unique `x* ∈ [a, b]` with `f(x*) = 0`. -/
theorem bisection_unique_root {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hmono : StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b))
    (hfab : f a * f b ≤ 0) : ∃! x, x ∈ Set.Icc a b ∧ f x = 0 := by
  obtain ⟨x, hx, hfx⟩ := bisect_bracket_root hab hf hfab
  refine ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ => ?_⟩
  have hinj : Set.InjOn f (Set.Icc a b) := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact hinj hy hx (hfy.trans hfx.symm)

/-- The function of `bisection_monotone_counterexample`: `min(x − 1, 0) + max(x − 2, 0)`. -/
noncomputable def bisectFlat (x : ℝ) : ℝ := min (x - 1) 0 + max (x - 2) 0

/-- HM, §15.3.1, p. 815, correction: "continuous and monotone" does not give a unique zero.
`bisectFlat` is continuous and nondecreasing with `f(0) = −1 < 0 < 1 = f(3)`, and vanishes at both
`1` and `2`. -/
theorem bisection_monotone_counterexample :
    Continuous bisectFlat ∧ Monotone bisectFlat ∧ bisectFlat 0 < 0 ∧ 0 < bisectFlat 3 ∧
      bisectFlat 1 = 0 ∧ bisectFlat 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bisectFlat
    fun_prop
  · intro x y hxy
    unfold bisectFlat
    have h1 : min (x - 1) 0 ≤ min (y - 1) 0 := min_le_min (by linarith) le_rfl
    have h2 : max (x - 2) 0 ≤ max (y - 2) 0 := max_le_max (by linarith) le_rfl
    linarith
  all_goals norm_num [bisectFlat]

/-- HM, Algorithm 15.3.1, p. 816: after `k` steps the interval has length `(b − a)/2ᵏ`. -/
theorem algorithm_15_3_1_length (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    (bisect f a b k).2 - (bisect f a b k).1 = (b - a) / 2 ^ k :=
  bisect_length f a b k

/-- HM, Algorithm 15.3.1, p. 816, Step 6: the step replaces `a` by `p = a + (b − a)/2` when
`f(a)f(p) > 0`, and `b` by `p` otherwise. -/
theorem algorithm_15_3_1_step (f : ℝ → ℝ) (a b : ℝ) :
    bisectStep f (a, b) =
      if 0 < f a * f (a + (b - a) / 2) then (a + (b - a) / 2, b) else (a, a + (b - a) / 2) := by
  have h : (a + b) / 2 = a + (b - a) / 2 := by ring
  simp only [bisectStep, h]

/-- HM, Algorithm 15.3.1, pp. 815–816: for continuous `f` with `f(a)f(b) ≤ 0` the intervals
`I_j` bracket a zero `x*`, both endpoints converge to it, the error of the left endpoint is at most
`(b − a)/2ᵏ`, and `f` at the left endpoint tends to `0`. -/
theorem algorithm_15_3_1_converges {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfab : f a * f b ≤ 0) :
    ∃ x ∈ Set.Icc a b, f x = 0 ∧
      Tendsto (fun k => (bisect f a b k).1) atTop (𝓝 x) ∧
      Tendsto (fun k => (bisect f a b k).2) atTop (𝓝 x) ∧
      (∀ k, |(bisect f a b k).1 - x| ≤ (b - a) / 2 ^ k) ∧
      Tendsto (fun k => f (bisect f a b k).1) atTop (𝓝 0) :=
  bisect_converges hab hf hfab

/-- HM, Algorithm 15.3.1, p. 816, Step 5: for every `ε₂ > 0` the parameter test
`(b − a)/2 < ε₂` is met after finitely many steps. -/
theorem algorithm_15_3_1_terminates (f : ℝ → ℝ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∃ k : ℕ, ((bisect f a b k).2 - (bisect f a b k).1) / 2 < ε := by
  obtain ⟨k, hk⟩ := bisect_terminates f hab (by linarith : 0 < 2 * ε)
  exact ⟨k, by linarith⟩

/-- HM, (15.10), p. 817: the Newton–Raphson step `x¹ = x⁰ − f(x⁰)/f′(x⁰)` is the zero of the
linear approximation `g⁰(x) = f(x⁰) + f′(x⁰)(x − x⁰)`. -/
theorem eq_15_10 (f : ℝ → ℝ) {x₀ : ℝ} (hd : deriv f x₀ ≠ 0) (x : ℝ) :
    f x₀ + deriv f x₀ * (x - x₀) = 0 ↔ x = newtonStep f x₀ :=
  eq_10_2 f hd x

/-- HM, (15.10), p. 816 and footnote 2, p. 818: for `C²` `f` with a simple zero `x*`, the
iterations (15.10) from any `x⁰` close to `x*` converge to `x*`, halving the error each step, and
quadratically. -/
theorem eq_15_10_converges {f : ℝ → ℝ} {xs : ℝ} (hf : ContDiff ℝ 2 f) (hroot : f xs = 0)
    (hd : deriv f xs ≠ 0) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ x₀, |x₀ - xs| < δ →
      (∀ n, |(newtonStep f)^[n] x₀ - xs| ≤ |x₀ - xs| / 2 ^ n) ∧
      (∀ n, |(newtonStep f)^[n + 1] x₀ - xs| ≤ C * |(newtonStep f)^[n] x₀ - xs| ^ 2) ∧
      Tendsto (fun n => (newtonStep f)^[n] x₀) atTop (𝓝 xs) :=
  newton_converges hf hroot hd

/-- HM, (15.11), p. 818: the secant step from `(xˢ, x^{s+1})`. -/
noncomputable def secantStep (f : ℝ → ℝ) (x0 x1 : ℝ) : ℝ :=
  x0 - (x1 - x0) / (f x1 - f x0) * f x0

/-- HM, (15.11), pp. 817–818: when `f(x^{s+1}) ≠ f(xˢ)`, the printed step based at `xˢ` equals the
step `x^{s+1} − (x^{s+1} − xˢ)f(x^{s+1})/(f(x^{s+1}) − f(xˢ))` based at `x^{s+1}`. -/
theorem eq_15_11 (f : ℝ → ℝ) {x0 x1 : ℝ} (hf : f x1 ≠ f x0) :
    secantStep f x0 x1 = x1 - (x1 - x0) / (f x1 - f x0) * f x1 := by
  unfold secantStep
  have h : f x1 - f x0 ≠ 0 := sub_ne_zero.2 hf
  field_simp
  ring

/-- HM, (15.11), p. 817 and Figure 15.3: the secant line
`ℓ(x) = f(xˢ) + (f(x^{s+1}) − f(xˢ))/(x^{s+1} − xˢ) · (x − xˢ)` passes through both points, and
(for `xˢ ≠ x^{s+1}`, `f(xˢ) ≠ f(x^{s+1})`) its unique zero is the secant step (15.11). -/
theorem eq_15_11_secant_line (f : ℝ → ℝ) {x0 x1 : ℝ} (hx : x1 ≠ x0) (hf : f x1 ≠ f x0) :
    let l := fun x => f x0 + (f x1 - f x0) / (x1 - x0) * (x - x0)
    l x0 = f x0 ∧ l x1 = f x1 ∧ ∀ x, l x = 0 ↔ x = secantStep f x0 x1 := by
  intro l
  have hx' : x1 - x0 ≠ 0 := sub_ne_zero.2 hx
  have hf' : f x1 - f x0 ≠ 0 := sub_ne_zero.2 hf
  refine ⟨by simp [l], by simp only [l]; field_simp; ring, fun x => ?_⟩
  simp only [l, secantStep]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · rintro rfl
    field_simp
    ring

end HM.NonlinearEquations
