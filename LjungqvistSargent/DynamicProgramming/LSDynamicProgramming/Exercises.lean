/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSDynamicProgramming.Stochastic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exercise 3.1: Howard's policy iteration in the stochastic Brock–Mirman model

Ljungqvist and Sargent, *Recursive Macroeconomic Theory*, 4th edition, Exercise 3.1 (p. 114):
`max E₀ ∑ βᵗ ln c_t` subject to `c_t + k_{t+1} ≤ Ak_t^αθ_t`, with i.i.d. shocks, starting from the
policy `k_{t+1} = h₀Ak_t^αθ_t`, `h₀ ∈ (0, 1)`. Show that policy iteration converges to the optimal
policy in one step.

The state is wealth `y = Ak^αθ`; under `k′ = hy` log wealth follows
`ln y_{t+1} = ln A + α(ln h + ln y_t) + ε_t` with `ε_t = ln θ_{t+1}` (`exLogY`). The shocks are
random variables on a probability space with `E ε_t = 0` and `ε_t` integrable: lognormality and
independence are not needed (the result is stronger than the exercise's).

* (`exercise_3_1_a`) The value of `h`: `J_h(y) = ∑ βᵗ E ln c_t = ln(1 − h)/(1 − β) +
  β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y/(1 − αβ)`; in the exercise's variables,
  `J₀(k, θ) = C + α/(1 − αβ) ln k + 1/(1 − αβ) ln θ` (`exercise_3_1_a_kθ`).
* (`exercise_3_1_b`) `E J₀(k′, θ′) = C₀ + ln A/(1 − αβ) + α/(1 − αβ) ln k′`.
* (`exercise_3_1_c`) The improvement step: whatever `h₀`, the problem
  `max_{0<k′<y} ln(y − k′) + βE J₀(k′, θ′)` has the unique critical point `k′ = αβy`, which is the
  maximum: `h₁ = αβ`.
* (`exercise_3_1_d`) The algorithm has converged: `J_{αβ}` solves the stochastic Bellman
  equation (3.2.3) with maximiser `αβy`, so `h₂ = h₁`.
* (`exercise_3_1_e`) `h₁ = αβ` is optimal among all plans: for every feasible random plan with
  integrable log consumption, `E ∑_{t<T} βᵗ ln c_t ≤ a_T + b_T ln y₀ → J_{αβ}(y₀)`, while the
  policy `αβ` attains `J_{αβ}(y₀)` in the limit. Plans need not be adapted to the shocks.
* (`exercise_3_1_f`) Within the policy class searched, `J_h ≤ J_{αβ}` for every `h ∈ (0, 1)`.

Departure: the exercise's `E₀ ∑ βᵗ ln c_t` is read as `∑ βᵗ E₀ ln c_t`, i.e. the limit of the
expected partial sums, which is what the optimality statement compares.
-/

namespace LS.DynamicProgramming

open MeasureTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Log wealth under the policy `k′ = hy` (LS, Exercise 3.1, p. 114):
`ln y₀` given, `ln y_{t+1} = ln A + α(ln h + ln y_t) + ε_t`, `ε_t = ln θ_{t+1}`. -/
noncomputable def exLogY (A α h y₀ : ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => Real.log y₀
  | t + 1 => fun ω => Real.log A + α * (Real.log h + exLogY A α h y₀ ε t ω) + ε t ω

/-- The value of the policy `k′ = hy` from wealth `y₀` (LS, Exercise 3.1):
`ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y₀/(1 − αβ)`. -/
noncomputable def exJ (A α β h y₀ : ℝ) : ℝ :=
  Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) / ((1 - β) * (1 - α * β)) +
    Real.log y₀ / (1 - α * β)

omit [MeasurableSpace Ω] in
/-- Log wealth unfolds one step. -/
theorem exLogY_succ (A α h y₀ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    exLogY A α h y₀ ε (t + 1) ω = Real.log A + α * (Real.log h + exLogY A α h y₀ ε t ω) + ε t ω :=
  rfl

/-- Log wealth is integrable, and its mean follows `m_{t+1} = ln A + α ln h + αm_t`. -/
theorem exLogY_integral {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) (A α h y₀ : ℝ) (t : ℕ) :
    Integrable (exLogY A α h y₀ ε t) P ∧
      ∫ ω, exLogY A α h y₀ ε (t + 1) ω ∂P =
        (Real.log A + α * Real.log h) + α * ∫ ω, exLogY A α h y₀ ε t ω ∂P := by
  have hI : ∀ t, Integrable (exLogY A α h y₀ ε t) P := by
    intro t
    induction t with
    | zero => exact integrable_const _
    | succ t ih =>
      have : exLogY A α h y₀ ε (t + 1) =
          fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω + ε t ω := by
        funext ω; rw [exLogY_succ]; ring
      rw [this]
      exact ((integrable_const _).add (ih.const_mul α)).add (hint t)
  refine ⟨hI t, ?_⟩
  have : (fun ω => exLogY A α h y₀ ε (t + 1) ω) =
      fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω + ε t ω := by
    funext ω; rw [exLogY_succ]; ring
  have i2 : Integrable (fun ω => α * exLogY A α h y₀ ε t ω) P := (hI t).const_mul α
  have i1 : Integrable (fun ω => (Real.log A + α * Real.log h) + α * exLogY A α h y₀ ε t ω) P :=
    (integrable_const _).add i2
  rw [this, integral_add i1 (hint t), integral_add (integrable_const _) i2, integral_const_mul,
    hmean t, integral_const, probReal_univ, one_smul, add_zero]

/-- LS, Exercise 3.1, p. 114: **the value of the policy `h`.** For `0 < α, β < 1`, `0 < h < 1`,
`A, y₀ > 0`, the discounted expected log consumptions `βᵗE ln c_t`, `c_t = (1 − h)y_t`, sum to
`J_h(y₀) = ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln y₀/(1 − αβ)`. -/
theorem exercise_3_1_a {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) {A α β h y₀ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum (fun t => β ^ t * ∫ ω, (Real.log (1 - h) + exLogY A α h y₀ ε t ω) ∂P)
      (exJ A α β h y₀) := by
  set m : ℕ → ℝ := fun t => ∫ ω, exLogY A α h y₀ ε t ω ∂P with hm
  have hrec : ∀ t, m (t + 1) = (Real.log A + α * Real.log h) + α * m t := fun t =>
    (exLogY_integral hint hmean A α h y₀ t).2
  have hs := bm_hasSum_linrec hα0.le hα1 hβ0.le hβ1 hrec
  have hc := (hasSum_geometric_of_lt_one hβ0.le hβ1).mul_right (Real.log (1 - h))
  have hsum := hc.add hs
  have hE : ∀ t, ∫ ω, (Real.log (1 - h) + exLogY A α h y₀ ε t ω) ∂P =
      Real.log (1 - h) + m t := fun t => by
    rw [integral_add (integrable_const _) (exLogY_integral hint hmean A α h y₀ t).1,
      integral_const, probReal_univ, one_smul]
  have hm0 : m 0 = Real.log y₀ := by simp [hm, exLogY]
  convert hsum using 1
  · funext t; rw [hE]; ring
  · have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    have h1q : 1 - α * β ≠ 0 := by nlinarith
    rw [hm0, exJ]
    field_simp
    ring

/-- LS, Exercise 3.1, p. 114: **`J₀` in the exercise's variables.** With `y = Ak^αθ`,
`J_h(Ak^αθ) = C_h + α/(1 − αβ) ln k + 1/(1 − αβ) ln θ` where
`C_h = ln(1 − h)/(1 − β) + β(ln A + α ln h)/((1 − β)(1 − αβ)) + ln A/(1 − αβ)`. -/
theorem exercise_3_1_a_kθ {A α β h k θ : ℝ} (hA : 0 < A) (hk : 0 < k) (hθ : 0 < θ) :
    exJ A α β h (A * k ^ α * θ) =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) +
        α / (1 - α * β) * Real.log k + 1 / (1 - α * β) * Real.log θ := by
  rw [exJ, Real.log_mul (mul_pos hA (Real.rpow_pos_of_pos hk α)).ne' hθ.ne', bm_log_Ak hA hk]
  ring

/-- LS, Exercise 3.1, p. 114: **`E J₀(k′, θ′)`.** With `θ′ = e^{ε}`, `E ε = 0`,
`E J_h(Ak′^αθ′) = C_h + α/(1 − αβ) ln k′`, `C_h` as in `exercise_3_1_a_kθ`. -/
theorem exercise_3_1_b {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    (hint : Integrable e P) (hmean : ∫ ω, e ω ∂P = 0) {A α β h k' : ℝ} (hA : 0 < A)
    (hk : 0 < k') :
    ∫ ω, exJ A α β h (A * k' ^ α * Real.exp (e ω)) ∂P =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) + α / (1 - α * β) * Real.log k' := by
  have hpt : ∀ ω, exJ A α β h (A * k' ^ α * Real.exp (e ω)) =
      (Real.log (1 - h) / (1 - β) + β * (Real.log A + α * Real.log h) /
        ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β)) +
        α / (1 - α * β) * Real.log k' + 1 / (1 - α * β) * e ω := fun ω => by
    rw [exercise_3_1_a_kθ hA hk (Real.exp_pos _), Real.log_exp]
  simp only [hpt]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hmean,
    integral_const, probReal_univ, one_smul, mul_zero, add_zero]

/-- LS, Exercise 3.1, p. 114: **the improvement step gives `h₁ = αβ` whatever `h₀`.** The
objective `ln(y − k′) + βE J₀(k′, θ′) = ln(y − k′) + β(C₀ + F ln k′)`, `F = α/(1 − αβ)`
(`exercise_3_1_b`), is maximised over `0 < k′ < y` at `k′ = αβy`, and `k′ = αβy` is its only
critical point there. -/
theorem exercise_3_1_c {α β C y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy : 0 < y) :
    (∀ k' ∈ Set.Ioo 0 y, Real.log (y - k') + β * (C + α / (1 - α * β) * Real.log k') ≤
      Real.log (y - α * β * y) + β * (C + α / (1 - α * β) * Real.log (α * β * y))) ∧
    ∀ k' ∈ Set.Ioo 0 y,
      HasDerivAt (fun x => Real.log (y - x) + β * (C + α / (1 - α * β) * Real.log x))
        (-1 / (y - k') + β * (α / (1 - α * β)) / k') k' ∧
      (-1 / (y - k') + β * (α / (1 - α * β)) / k' = 0 ↔ k' = α * β * y) := by
  have hq1 : α * β < 1 := by nlinarith
  have hF : 0 < α / (1 - α * β) := div_pos hα0 (by linarith)
  have hpol : β * (α / (1 - α * β)) / (1 + β * (α / (1 - α * β))) * (y * 1 ^ α) = α * β * y := by
    have h := eq_3_1_14 hq1 y 1
    rw [bmF] at h
    rw [h, Real.one_rpow]; ring
  have e1 : y * (1 : ℝ) ^ α = y := by rw [Real.one_rpow, mul_one]
  refine ⟨fun k' hk' => ?_, fun k' hk' => ?_⟩
  · have := eq_3_1_13_max (A := y) (E := C) (k := 1) hy hβ0 hF one_pos k' (by rw [e1]; exact hk')
    rw [hpol, e1] at this
    exact this
  · have := eq_3_1_13 (A := y) (E := C) (k := 1) hy hβ0 hF one_pos (by rw [e1]; exact hk')
    rw [hpol, e1] at this
    exact this

/-- LS, Exercise 3.1, p. 114: **the algorithm has converged after one step.** `J_{αβ}` solves
the stochastic Bellman equation (3.2.3): for all `y > 0` and `0 < k′ < y`,
`ln(y − k′) + βE J_{αβ}(Ak′^αθ′) ≤ J_{αβ}(y)`, with equality at `k′ = αβy`. Hence the improvement
step applied to `h₁ = αβ` returns `h₂ = αβ` (`exercise_3_1_c`). -/
theorem exercise_3_1_d {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ}
    (hint : Integrable e P) (hmean : ∫ ω, e ω ∂P = 0) {A α β y : ℝ} (hA : 0 < A)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy : 0 < y) :
    (∀ k' ∈ Set.Ioo 0 y, Real.log (y - k') +
        β * ∫ ω, exJ A α β (α * β) (A * k' ^ α * Real.exp (e ω)) ∂P ≤ exJ A α β (α * β) y) ∧
      Real.log (y - α * β * y) +
        β * ∫ ω, exJ A α β (α * β) (A * (α * β * y) ^ α * Real.exp (e ω)) ∂P =
      exJ A α β (α * β) y := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  set C := Real.log (1 - α * β) / (1 - β) + β * (Real.log A + α * Real.log (α * β)) /
    ((1 - β) * (1 - α * β)) + Real.log A / (1 - α * β) with hC
  have hfix : Real.log (y - α * β * y) + β * (C + α / (1 - α * β) * Real.log (α * β * y)) =
      exJ A α β (α * β) y := by
    have e1 : y - α * β * y = (1 - α * β) * y := by ring
    rw [e1, Real.log_mul h1q.ne' hy.ne', Real.log_mul hq.ne' hy.ne', hC, exJ]
    have h1β : (1 : ℝ) - β ≠ 0 := by linarith
    field_simp
    ring
  obtain ⟨hmax, -⟩ := exercise_3_1_c (C := C) hα0 hα1 hβ0 hβ1 hy
  refine ⟨fun k' hk' => ?_, ?_⟩
  · rw [exercise_3_1_b hint hmean hA hk'.1, ← hC, ← hfix]
    exact hmax k' hk'
  · rw [exercise_3_1_b hint hmean hA (by positivity), ← hC, hfix]

/-- LS, Exercise 3.1, p. 114: **`h₁ = αβ` is optimal among all plans.** Let `ε_t` be integrable
with mean zero and let a random plan choose savings `0 < k_t < y_t` with
`y_{t+1} = Ak_t^α e^{ε_t}`, `y₀` given, and integrable log consumption `ln(y_t − k_t)`. Then the
expected partial sums satisfy `E ∑_{t<T} βᵗ ln(y_t − k_t) ≤ a_T + b_T ln y₀`, these bounds
converge to `J_{αβ}(y₀)`, and under the policy `αβ` the expected partial sums converge to
`J_{αβ}(y₀)`. So every plan's expected partial sums are eventually below `J_{αβ}(y₀) + δ`. -/
theorem exercise_3_1_e {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ → Ω → ℝ}
    (hint : ∀ t, Integrable (ε t) P) (hmean : ∀ t, ∫ ω, ε t ω ∂P = 0) {A α β y₀ : ℝ}
    (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hy₀ : 0 < y₀)
    {y kk : ℕ → Ω → ℝ} (hy0 : ∀ ω, y 0 ω = y₀) (hk : ∀ t ω, 0 < kk t ω)
    (hky : ∀ t ω, kk t ω < y t ω) (hy : ∀ t ω, y (t + 1) ω = A * kk t ω ^ α * Real.exp (ε t ω))
    (hlog : ∀ t, Integrable (fun ω => Real.log (y t ω - kk t ω)) P) :
    (∀ T, ∫ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ∂P ≤
        bma A α β T + bmb α β T * Real.log y₀) ∧
      Tendsto (fun T => bma A α β T + bmb α β T * Real.log y₀) atTop
        (𝓝 (exJ A α β (α * β) y₀)) ∧
      Tendsto (fun T => ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
          (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω) ∂P) atTop
        (𝓝 (exJ A α β (α * β) y₀)) ∧
      ∀ δ > 0, ∀ᶠ T in atTop, ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
        Real.log (y t ω - kk t ω) ∂P ≤ exJ A α β (α * β) y₀ + δ := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  -- the bound in expectation
  have hbound : ∀ T, ∫ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ∂P ≤
      bma A α β T + bmb α β T * Real.log y₀ := by
    intro T
    have hpath : ∀ ω, ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω) ≤
        bma A α β T + bmb α β T * Real.log y₀ +
          ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * ε s ω := fun ω => by
      have h := bm_pathwise_bound hA hα0.le hβ0.le T (fun t => y t ω) (fun t => kk t ω)
        (fun t => ε t ω) (by rw [hy0]; exact hy₀) (fun t => hk t ω) (fun t => hky t ω)
        (fun t => hy t ω)
      simpa only [hy0] using h
    have hL : Integrable (fun ω => ∑ t ∈ Finset.range T, β ^ t * Real.log (y t ω - kk t ω)) P :=
      integrable_finsetSum _ fun t _ => (hlog t).const_mul _
    have hR : Integrable (fun ω => bma A α β T + bmb α β T * Real.log y₀ +
        ∑ s ∈ Finset.range T, β ^ (s + 1) * bmb α β (T - 1 - s) * ε s ω) P :=
      (integrable_const _).add (integrable_finsetSum _ fun s _ => (hint s).const_mul _)
    refine (integral_mono hL hR hpath).trans_eq ?_
    rw [integral_add (integrable_const _)
      (integrable_finsetSum _ fun s _ => (hint s).const_mul _), integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun s _ => (hint s).const_mul _]
    simp only [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, add_zero]
  -- the limit of the bounds
  have hlim : Tendsto (fun T => bma A α β T + bmb α β T * Real.log y₀) atTop
      (𝓝 (exJ A α β (α * β) y₀)) := by
    have h := (bma_tendsto (A := A) hα0 hα1 hβ0 hβ1).add
      ((bmb_tendsto hq.le hq1).mul_const (Real.log y₀))
    have hval : (bmg (α * β / (1 - α * β)) + β * ((1 - α * β)⁻¹ * Real.log A)) / (1 - β) +
        (1 - α * β)⁻¹ * Real.log y₀ = exJ A α β (α * β) y₀ := by
      rw [bmg_limit hq1, exJ, Real.log_mul hα0.ne' hβ0.ne']
      have h1β : (1 : ℝ) - β ≠ 0 := by linarith
      field_simp
      ring
    rw [← hval]
    exact h
  -- the policy `αβ`
  have hpol : Tendsto (fun T => ∫ ω, ∑ t ∈ Finset.range T, β ^ t *
      (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω) ∂P) atTop
      (𝓝 (exJ A α β (α * β) y₀)) := by
    have hs := (exercise_3_1_a hint hmean (A := A) (h := α * β) (y₀ := y₀) hα0 hα1 hβ0
      hβ1).tendsto_sum_nat
    have hI' : ∀ t, Integrable (fun ω => β ^ t *
        (Real.log (1 - α * β) + exLogY A α (α * β) y₀ ε t ω)) P := fun t =>
      ((integrable_const _).add (exLogY_integral hint hmean A α (α * β) y₀ t).1).const_mul _
    refine hs.congr fun T => ?_
    rw [integral_finsetSum (Finset.range T) fun t _ => hI' t]
    exact Finset.sum_congr rfl fun t _ => (integral_const_mul _ _).symm
  refine ⟨hbound, hlim, hpol, fun δ hδ => ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))] with T hT
  exact (hbound T).trans hT.le

/-- LS, Exercise 3.1, p. 114: **within the class of policies `k′ = hy` the algorithm searches,
`αβ` is best**: `J_h(y) ≤ J_{αβ}(y)` for every `h ∈ (0, 1)`. -/
theorem exercise_3_1_f {A α β h y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hh0 : 0 < h) (hh1 : h < 1) :
    exJ A α β h y ≤ exJ A α β (α * β) y := by
  have hq : 0 < α * β := mul_pos hα0 hβ0
  have hq1 : α * β < 1 := by nlinarith
  have h1q : 0 < 1 - α * β := by linarith
  have h1β : 0 < 1 - β := by linarith
  -- `ln(1 − h) + c ln h ≤ (1 + c) ln 1 + g(c)` with `c = αβ/(1 − αβ)`, maximised at `h = αβ`
  have hc : 0 ≤ α * β / (1 - α * β) := (div_pos hq h1q).le
  have key := bm_log_max hc one_pos hh0 hh1
  have heq := bm_log_max_eq (div_pos hq h1q) one_pos
  have e1 : α * β / (1 - α * β) * 1 / (1 + α * β / (1 - α * β)) = α * β := by
    field_simp; ring
  rw [e1] at heq
  rw [Real.log_one, mul_zero, zero_add] at key heq
  -- compare the two values
  have hdiff : exJ A α β (α * β) y - exJ A α β h y =
      ((Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) -
        (Real.log (1 - h) + α * β / (1 - α * β) * Real.log h)) / (1 - β) := by
    rw [exJ, exJ]
    field_simp
    ring
  have hnn : 0 ≤ ((Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)) -
      (Real.log (1 - h) + α * β / (1 - α * β) * Real.log h)) / (1 - β) :=
    div_nonneg (by linarith) h1β.le
  linarith

end LS.DynamicProgramming
