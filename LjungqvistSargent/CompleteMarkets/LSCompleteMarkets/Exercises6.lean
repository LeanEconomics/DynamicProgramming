/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Exercises2
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exercise 8.8: optimal taxation (tax smoothing)

Ljungqvist and Sargent (LS), Chapter 8, Exercise 8.8, pp. 311–312.

The government minimises `E₀ Σ βᵗ W(R_t)` subject to the value of revenues covering the value
of purchases, both valued at the exogenous prices `p⁰_t(gᵗ) = βᵗ π_t(gᵗ)`.

* (a)–(b) Over any index set of date–history nodes with weights `w = βᵗπ_t ≥ 0` summing to `Ŵ`,
  if `W` is convex and differentiable with `W'(R̄) ≥ 0`, the constant plan
  `R̄ = (Σ w g)/Ŵ = (1 − β) E₀ Σ βᵗ g_t` minimises the expected dead-weight loss among all plans
  with `Σ w R ≥ Σ w g` (`exercise_8_8_b`). This holds in particular for `W(R) = R²/2`.
* (b) With the book's numbers (`ḡ = (.2, 1)`, `P = [.8 .2; .5 .5]`, `g₀ = .2`), the value of
  purchases `v = g + βPv` is `v = (v₁, v₁ + 8/(10 − 3β))`, `v₁ = (2 + β)/((1 − β)(10 − 3β))`, so
  `R̄ = (1 − β)v₁ = (2 + β)/(10 − 3β)` (`exercise_8_8_b_numbers`).
* (c) The one-period Arrow price at `t` of a claim on `g_{t+1} = g'` is
  `p⁰_{t+1}/p⁰_t = β P(g'|g)` (`exercise_8_8_c`).
* (d)–(e) The government's holdings of Arrow securities entering a state are the value of its
  future deficits `B(g) = v(g) − R̄/(1 − β)`: `B(peace) = 0`, `B(war) = 8/(10 − 3β) > 0`, and the
  sequential budget `B(g) = g − R̄ + β Σ_{g'} P(g'|g) B(g')` holds in both states
  (`exercise_8_8_d`). The government runs a surplus in peace, used to buy claims that pay
  off in war; in war it runs a deficit financed by those claims: it insures against war.

The book writes `B_t(g_t)` for the securities the government *issued*; with that sign convention
`B(war) = −8/(10 − 3β)`.
-/

namespace LS.CompleteMarkets

open Set

/-- The tangent-line inequality for a convex function, `f x + f'(x)(y − x) ≤ f y`. -/
theorem ls_convex_tangent {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f) {x y f' : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hd : HasDerivAt f f' x) : f x + f' * (y - x) ≤ f y := by
  have h := ls_concave_tangent hf.neg hx hy hd.neg
  simp only [Pi.neg_apply] at h
  linarith

/-- LS, Exercise 8.8(a)–(b), p. 312: tax smoothing. Over date–history nodes `H` with weights
`w ≥ 0` (`w = βᵗ π_t`), `Σ w = Ŵ > 0`, let `R̄ = (Σ w g)/Ŵ`. If the dead-weight loss `W` is convex
and differentiable at `R̄` with `W'(R̄) ≥ 0`, then every revenue plan with
`Σ w R ≥ Σ w g` has `Σ w W(R) ≥ Σ w W(R̄)`: the constant plan is optimal. -/
theorem exercise_8_8_b {H : Type*} {w g R : H → ℝ} {W : ℝ → ℝ} {dW Wsum : ℝ}
    (hw : ∀ x, 0 ≤ w x) (sw : HasSum w Wsum) (hW0 : 0 < Wsum)
    (sR : Summable fun x ↦ w x * R x) (sWR : Summable fun x ↦ w x * W (R x))
    (hconv : ConvexOn ℝ univ W) (hd : HasDerivAt W dW ((∑' x, w x * g x) / Wsum))
    (hdW : 0 ≤ dW) (hbud : ∑' x, w x * g x ≤ ∑' x, w x * R x) :
    ∑' x, w x * W ((∑' x, w x * g x) / Wsum) ≤ ∑' x, w x * W (R x) := by
  set Rb := (∑' x, w x * g x) / Wsum
  have hpt : ∀ x, w x * W Rb + dW * (w x * R x - w x * Rb) ≤ w x * W (R x) := by
    intro x
    have e := mul_le_mul_of_nonneg_left (ls_convex_tangent hconv (mem_univ Rb)
      (mem_univ (R x)) hd) (hw x)
    nlinarith
  have s1 : Summable fun x ↦ w x * W Rb + dW * (w x * R x - w x * Rb) :=
    (sw.summable.mul_right _).add ((sR.sub (sw.summable.mul_right Rb)).mul_left dW)
  have h := s1.tsum_le_tsum hpt sWR
  rw [(sw.summable.mul_right _).tsum_add ((sR.sub (sw.summable.mul_right Rb)).mul_left dW),
    (sR.sub (sw.summable.mul_right Rb)).tsum_mul_left, sR.tsum_sub (sw.summable.mul_right Rb)]
    at h
  have c1 : ∑' x, w x * W Rb = Wsum * W Rb := by rw [sw.summable.tsum_mul_right, sw.tsum_eq]
  have c2 : ∑' x, w x * Rb = Wsum * Rb := by rw [sw.summable.tsum_mul_right, sw.tsum_eq]
  rw [c1, c2] at h
  rw [c1]
  have hRb : Wsum * Rb = ∑' x, w x * g x := by simp only [Rb]; field_simp
  have : 0 ≤ dW * (∑' x, w x * R x - Rb * Wsum) := by
    refine mul_nonneg hdW ?_
    rw [mul_comm Rb, hRb]; linarith
  nlinarith

/-- LS, Exercise 8.8(b), p. 312: `W(R) = R²/2` is convex with `W'(R) = R`, so for nonnegative
purchases the hypotheses of `exercise_8_8_b` hold. -/
theorem exercise_8_8_b_quadratic (R : ℝ) :
    ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2 / 2) ∧ HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) R R := by
  refine ⟨?_, by simpa using ((hasDerivAt_pow 2 R).div_const 2)⟩
  have h := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).smul (c := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr fun x _ ↦ ?_
  simp only [smul_eq_mul]; ring

/-- LS, Exercise 8.8(b), p. 312, the book's numbers: with `ḡ = (.2, 1)`, `P = [.8 .2; .5 .5]`,
the value of purchases `v(g) = g + β Σ_{g'} P(g'|g) v(g')` is
`v₁ = (2 + β)/((1 − β)(10 − 3β))`, `v₂ = v₁ + 8/(10 − 3β)`, and from `g₀ = .2` the smoothed tax is
`R̄ = (1 − β) v₁ = (2 + β)/(10 − 3β)`. -/
theorem exercise_8_8_b_numbers {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let v1 := (2 + β) / ((1 - β) * (10 - 3 * β))
    let v2 := v1 + 8 / (10 - 3 * β)
    v1 = 2 / 10 + β * (8 / 10 * v1 + 2 / 10 * v2) ∧ v2 = 1 + β * (5 / 10 * v1 + 5 / 10 * v2) ∧
      (1 - β) * v1 = (2 + β) / (10 - 3 * β) := by
  intro v1 v2
  have h1 : 1 - β ≠ 0 := by linarith
  have h2 : 10 - 3 * β ≠ 0 := by linarith
  have h3 : 10 - β * 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [v2, v1] <;> field_simp <;> ring

/-- LS, Exercise 8.8(c), p. 312: with `p⁰_t(gᵗ) = βᵗ π_t(gᵗ)` and
`π_{t+1}(gᵗ⁺¹) = π_t(gᵗ) P(g'|g_t)`, the one-period Arrow price is `β P(g'|g_t)`. -/
theorem exercise_8_8_c {β pt Pgg : ℝ} (t : ℕ) (hβ : β ≠ 0) (hp : pt ≠ 0) :
    β ^ (t + 1) * (pt * Pgg) / (β ^ t * pt) = β * Pgg := by
  rw [pow_succ]; field_simp

/-- LS, Exercise 8.8(d)–(e), p. 312: the government's Arrow-security holdings entering each
state, `B(peace) = 0` and `B(war) = 8/(10 − 3β) > 0`, satisfy the sequential budget
`B(g) = g − R̄ + β Σ_{g'} P(g'|g) B(g')` in both states, with `R̄ = (2 + β)/(10 − 3β)`. -/
theorem exercise_8_8_d {β : ℝ} (hβ1 : β < 1) :
    let Rb := (2 + β) / (10 - 3 * β)
    let Bw := 8 / (10 - 3 * β)
    (0 : ℝ) = 2 / 10 - Rb + β * (8 / 10 * 0 + 2 / 10 * Bw) ∧
      Bw = 1 - Rb + β * (5 / 10 * 0 + 5 / 10 * Bw) ∧ 0 < Bw ∧
      Rb - 2 / 10 = β * (2 / 10) * Bw ∧ 1 - Rb = Bw - β * (5 / 10) * Bw := by
  intro Rb Bw
  have h2 : 0 < 10 - 3 * β := by linarith
  have h3 : 10 - β * 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, by positivity, ?_, ?_⟩ <;> simp only [Rb, Bw] <;> field_simp <;> ring

end LS.CompleteMarkets
