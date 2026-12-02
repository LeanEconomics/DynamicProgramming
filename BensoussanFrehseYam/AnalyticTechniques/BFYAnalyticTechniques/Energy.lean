/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BFYFiniteStateMFG.ODE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Energy estimates in time: (10.36) and Proposition 12

Bensoussan, Frehse and Yam (2013), Sections 10.3.1–10.3.2, pp. 110–113.

* (10.35) ⇒ (10.36) [level (a)]: if `J(0) = 0`, `J ≥ 0` and `J' + S ≤ R` on `[0, T]` with
  `S, R ≥ 0` continuous, then `J(t) + ∫₀ᵀ S ≤ 2∫₀ᵀ R` for every `t` ("we deduce easily (modifying
  β)", p. 113; the modification is the factor 2) (`eq_10_36`).
* Proposition 12 [level (b)]: the energy estimate (10.29). Testing (10.28) with `φ = m(t)` gives,
  through the Lions–Magenes formula `d/dt‖m‖²_{L²} = 2⟨ṁ, m⟩` (absent from Mathlib) and the
  ellipticity (10.5), the differential inequality
  `e' + 2α d ≤ 2g √e √d` for `e(t) = ‖m(t)‖²_{L²}`, `d(t) = ‖Dm(t)‖²_{L²}`, `g` a bound for
  `|G̃|`. We take this inequality as the hypothesis and prove the conclusion with Grönwall:
  `e(t) ≤ e(0) e^{(g²/α)t}` (the `L^∞(L²)` part) and
  `α∫₀ᵀ d ≤ e(0)(1 + (g²/α)T e^{(g²/α)T})` (the `L²(W^{1,2})` part) (`prop_10_12`).
  Proved instance (`at_prop12_instance`): `m(x, t) = e^{−t} cos x` solves the heat equation
  `m_t = m_xx` on `(0, π)` with the Neumann condition (`a = 1`, `G = 0`), and its energies
  `e(t) = d(t) = (π/2)e^{−2t}` satisfy the hypothesis with `α = 1`, `g = 0`.
-/

namespace BFY.AnalyticTechniques

open Real Set intervalIntegral

/-- A function with nonpositive derivative within `[0, T]` lies below its value at `0` (helper,
from Mathlib's `image_le_of_deriv_right_le_deriv_boundary`). -/
theorem at_le_of_deriv_nonpos {F F' : ℝ → ℝ} {T : ℝ}
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (F' t) (Icc 0 T) t)
    (hF' : ∀ t ∈ Icc 0 T, F' t ≤ 0) : ∀ t ∈ Icc 0 T, F t ≤ F 0 := by
  intro t ht
  exact image_le_of_deriv_right_le_deriv_boundary (f := F) (B := fun _ => F 0)
    (B' := fun _ => 0) (fun s hs => (hF s hs).continuousWithinAt)
    (fun s hs => BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Ici hs (hF s (Ico_subset_Icc_self hs)))
    le_rfl continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun s hs => hF' s (Ico_subset_Icc_self hs)) ht

/-- The derivative of `t ↦ ∫₀ᵗ S` within `[0, T]` for continuous `S` (helper). -/
theorem at_hasDerivWithinAt_integral {S : ℝ → ℝ} (hS : Continuous S) (T t : ℝ) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, S s) (S t) (Icc 0 T) t :=
  (hS.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt

/-- `∫₀ᵗ R ≤ ∫₀ᵀ R` for `R ≥ 0` on `[0, T]`, `t ∈ [0, T]` (helper). -/
theorem at_integral_le_of_nonneg {R : ℝ → ℝ} (hR : Continuous R) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hR0 : ∀ s ∈ Icc 0 T, 0 ≤ R s) : ∫ s in (0 : ℝ)..t, R s ≤ ∫ s in (0 : ℝ)..T, R s := by
  rw [← integral_add_adjacent_intervals (hR.intervalIntegrable 0 t) (hR.intervalIntegrable t T)]
  have : 0 ≤ ∫ s in t..T, R s :=
    integral_nonneg ht.2 fun s hs => hR0 s ⟨ht.1.trans hs.1, hs.2⟩
  linarith

/-- BFY, (10.36), p. 113 [level (a)]: from (10.35). With `J(t) = ∫|π(t)|^p`,
`S(t) = (∫|π(t)|^{pn/(n−2)})^{(n−2)/n}` and `R(t) = βp²∫|π(t)|^{p−2}(1 + |π(t)|²)`: if `J(0) = 0`,
`J ≥ 0`, `S, R ≥ 0` are continuous and `J' + S ≤ R` on `[0, T]` (10.35), then
`J(t) + ∫₀ᵀ S ≤ 2∫₀ᵀ R` for every `t ∈ [0, T]`, i.e. (10.36) with `β` replaced by `2β`. -/
theorem eq_10_36 {J J' S R : ℝ → ℝ} {T : ℝ} (hJ : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt J (J' t) (Icc 0 T) t) (hJ00 : J 0 = 0) (hJ0 : ∀ t ∈ Icc 0 T, 0 ≤ J t)
    (hS : Continuous S) (hR : Continuous R) (hS0 : ∀ t ∈ Icc 0 T, 0 ≤ S t)
    (hR0 : ∀ t ∈ Icc 0 T, 0 ≤ R t) (h35 : ∀ t ∈ Icc 0 T, J' t + S t ≤ R t) :
    ∀ t ∈ Icc 0 T, J t + ∫ s in (0 : ℝ)..T, S s ≤ 2 * ∫ s in (0 : ℝ)..T, R s := by
  set G : ℝ → ℝ := fun u => J u + (∫ s in (0 : ℝ)..u, S s) - ∫ s in (0 : ℝ)..u, R s
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (J' t + S t - R t) (Icc 0 T) t := fun t ht =>
    ((hJ t ht).add (at_hasDerivWithinAt_integral hS T t)).sub
      (at_hasDerivWithinAt_integral hR T t)
  have hle := at_le_of_deriv_nonpos hG fun t ht => by linarith [h35 t ht]
  have hG0 : G 0 = 0 := by simp [G, hJ00]
  have hkey : ∀ t ∈ Icc 0 T, J t + ∫ s in (0 : ℝ)..t, S s ≤ ∫ s in (0 : ℝ)..t, R s :=
    fun t ht => by have := hle t ht; simp only [G, hG0] at this; linarith
  intro t ht
  have hT' : T ∈ Icc 0 T := ⟨ht.1.trans ht.2, le_rfl⟩
  have h1 := hkey t ht
  have h2 := hkey T hT'
  have hSt : 0 ≤ ∫ s in (0 : ℝ)..t, S s :=
    integral_nonneg ht.1 fun s hs => hS0 s ⟨hs.1, hs.2.trans ht.2⟩
  have hRt := at_integral_le_of_nonneg hR ht hR0
  linarith [hJ0 T hT']

/-- BFY, Proposition 12, pp. 110–111 [level (b)]: the energy estimate (10.29). Let
`e(t) = ‖m(t)‖²_{L²}` and `d(t) = ‖Dm(t)‖²_{L²}`. Assume the differential inequality that testing
(10.28) with `φ = m(t)` yields through the Lions–Magenes formula, the ellipticity constant `α` and a
bound `g` for the drift `|G̃|`: `e' + 2αd ≤ 2g√e√d` on `[0, T]`. Then
`‖m(t)‖²_{L²} ≤ ‖m₀‖²_{L²} e^{(g²/α)t}` and `α ∫₀ᵀ ‖Dm‖²_{L²} ≤ ‖m₀‖²(1 + (g²/α)T e^{(g²/α)T})`. -/
theorem prop_10_12 {e e' d : ℝ → ℝ} {α g T : ℝ} (hα : 0 < α) (hT : 0 ≤ T)
    (he : ∀ t ∈ Icc 0 T, HasDerivWithinAt e (e' t) (Icc 0 T) t)
    (he0 : ∀ t ∈ Icc 0 T, 0 ≤ e t) (hd : Continuous d) (hd0 : ∀ t ∈ Icc 0 T, 0 ≤ d t)
    (henergy : ∀ t ∈ Icc 0 T, e' t + 2 * α * d t ≤ 2 * g * √(e t) * √(d t)) :
    (∀ t ∈ Icc 0 T, e t ≤ e 0 * exp (g ^ 2 / α * t)) ∧
      α * ∫ t in (0 : ℝ)..T, d t ≤ e 0 * (1 + g ^ 2 / α * T * exp (g ^ 2 / α * T)) := by
  set k := g ^ 2 / α with hk_def
  have hk : 0 ≤ k := by positivity
  have hαk : α * k = g ^ 2 := by rw [hk_def]; field_simp
  -- Young: `2g√e√d ≤ αd + ke`
  have hY : ∀ t ∈ Icc 0 T, e' t + α * d t ≤ k * e t := by
    intro t ht
    have hse := Real.sq_sqrt (he0 t ht)
    have hsd := Real.sq_sqrt (hd0 t ht)
    have hexp : (α * √(d t) - g * √(e t)) ^ 2 =
        α ^ 2 * d t - α * (2 * g * √(e t) * √(d t)) + g ^ 2 * e t := by
      rw [sub_sq, mul_pow, mul_pow, hse, hsd]; ring
    have h2 : α * (2 * g * √(e t) * √(d t)) ≤ α * (α * d t + k * e t) := by
      have : α * (α * d t + k * e t) = α ^ 2 * d t + g ^ 2 * e t := by
        rw [mul_add, ← mul_assoc α k, hαk]; ring
      nlinarith [sq_nonneg (α * √(d t) - g * √(e t))]
    have h3 := le_of_mul_le_mul_left h2 hα
    linarith [henergy t ht]
  have hbound : ∀ t ∈ Icc 0 T, e t ≤ e 0 * exp (k * t) := by
    have hg := le_gronwallBound_of_liminf_deriv_right_le (f := e) (f' := e') (δ := e 0) (K := k)
      (ε := 0) (a := 0) (b := T) (fun t ht => (he t ht).continuousWithinAt)
      (fun t ht r hr => (BFY.FiniteStateMFG.fsm_hasDerivWithinAt_Ici ht
        (he t (Ico_subset_Icc_self ht))).liminf_right_slope_le hr) le_rfl
      (fun t ht => by
        have := hY t (Ico_subset_Icc_self ht)
        have := hd0 t (Ico_subset_Icc_self ht)
        nlinarith)
    intro t ht
    have := hg t ht
    rwa [gronwallBound_ε0, sub_zero] at this
  refine ⟨hbound, ?_⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set M := k * (e 0 * exp (k * T)) with hM_def
  have hM : ∀ t ∈ Icc 0 T, k * e t ≤ M := fun t ht =>
    mul_le_mul_of_nonneg_left ((hbound t ht).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hk)) (he0 0 hT0))) hk
  set G : ℝ → ℝ := fun u => e u + α * (∫ s in (0 : ℝ)..u, d s) - M * u
  have hG : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (e' t + α * d t - M * 1) (Icc 0 T) t :=
    fun t ht => ((he t ht).add ((at_hasDerivWithinAt_integral hd T t).const_mul α)).sub
      ((hasDerivWithinAt_id t _).const_mul M)
  have hle := at_le_of_deriv_nonpos hG fun t ht => by linarith [hY t ht, hM t ht]
  have h := hle T ⟨hT, le_rfl⟩
  simp only [G, integral_same, mul_zero, sub_zero, add_zero] at h
  have := he0 T ⟨hT, le_rfl⟩
  have e1 : e 0 * (1 + k * T * exp (k * T)) = e 0 + M * T := by rw [hM_def]; ring
  rw [e1]
  linarith

/-- BFY, Proposition 12, p. 110 [level (b)]: a proved instance of the hypotheses of
`prop_10_12`. On `O = (0, π)`, `m(x, t) = e^{−t} cos x` satisfies `∂ₜm = −m = ∂ₓₓm` (the heat
equation, `a = 1`, `G = 0`) and the Neumann condition `∂ₓm = 0` at `x = 0, π`; its energies
`e(t) = ∫₀^π m² = (π/2)e^{−2t}` and `d(t) = ∫₀^π (∂ₓm)² = (π/2)e^{−2t}` satisfy
`e' + 2·1·d ≤ 2·0·√e√d` (with equality), i.e. the hypothesis with `α = 1`, `g = 0`. -/
theorem at_prop12_instance (T : ℝ) :
    (∀ x t : ℝ, HasDerivAt (fun s => exp (-s) * cos x) (-(exp (-t) * cos x)) t) ∧
    (∀ x t : ℝ, HasDerivAt (fun y => exp (-t) * cos y) (-(exp (-t) * sin x)) x) ∧
    (∀ x t : ℝ, HasDerivAt (fun y => -(exp (-t) * sin y)) (-(exp (-t) * cos x)) x) ∧
    (∀ t : ℝ, -(exp (-t) * sin 0) = 0 ∧ -(exp (-t) * sin Real.pi) = 0) ∧
    (fun t => ∫ x in (0 : ℝ)..Real.pi, (exp (-t) * cos x) ^ 2) =
      (fun t => Real.pi / 2 * exp (-2 * t)) ∧
    (fun t => ∫ x in (0 : ℝ)..Real.pi, (-(exp (-t) * sin x)) ^ 2) =
      (fun t => Real.pi / 2 * exp (-2 * t)) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => Real.pi / 2 * exp (-2 * t))
      (-(Real.pi * exp (-2 * t))) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, -(Real.pi * exp (-2 * t)) + 2 * 1 * (Real.pi / 2 * exp (-2 * t)) ≤
      2 * 0 * √(Real.pi / 2 * exp (-2 * t)) * √(Real.pi / 2 * exp (-2 * t))) := by
  have hsq : ∀ t : ℝ, exp (-t) ^ 2 = exp (-2 * t) := fun t => by
    rw [sq, ← exp_add]; ring_nf
  refine ⟨fun x t => ?_, fun x t => ?_, fun x t => ?_, fun t => ?_, ?_, ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · have := ((hasDerivAt_neg t).exp).mul_const (cos x)
    simpa using this
  · have := (hasDerivAt_cos x).const_mul (exp (-t))
    simpa using this
  · have := ((hasDerivAt_sin x).const_mul (exp (-t))).neg
    exact this
  · simp
  · funext t
    simp only [mul_pow, intervalIntegral.integral_const_mul, integral_cos_sq, hsq]
    simp
    ring
  · funext t
    simp only [neg_sq, mul_pow, intervalIntegral.integral_const_mul, integral_sin_sq, hsq]
    simp
    ring
  · have := (((hasDerivAt_id' t).const_mul (-2)).exp).const_mul (Real.pi / 2)
    convert this.hasDerivWithinAt using 1
    ring
  · simp only [zero_mul, mul_zero]
    linarith


end BFY.AnalyticTechniques
