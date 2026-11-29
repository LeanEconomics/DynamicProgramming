/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic

/-!
# Differences and the scalar linear difference equation

HM, §16.2.1, pp. 848–849.

* `bdiff`: the first (backward) difference `Δx_t = x_t − x_{t−1}` of a sequence `x : ℤ → ℝ`;
  `bdiff_two`, `bdiff_three`: the printed expansions of `Δ²x_t` and `Δ³x_t`;
  `bdiff_iter_eq_sum`: the general expansion `Δⁿx_t = Σ_{k=0}^n (−1)ᵏ C(n,k) x_{t−k}` (the book
  only displays `n ≤ 3` and the recursion `Δⁿ = Δ(Δⁿ⁻¹)`).
* `eq_16_1`: a solution of `Δx_t = a x_{t−1}` (16.1) is `x_t = λᵗx₀` with `λ = 1 + a`, over
  any field (the book also notes the complex case).
* `eq_16_1_stable_iff`: `x_t → 0` for every initial `x₀` iff `|λ| < 1` (asymptotic stability), in
  any normed field, in particular `ℝ` and `ℂ` (`eq_16_1_stable_iff_real`,
  `eq_16_1_stable_iff_complex`).
-/

namespace HM.DifferenceEquations

open Filter Topology Finset

/-- HM, p. 848: the first difference `Δx_t := x_t − x_{t−1}`. -/
def bdiff (x : ℤ → ℝ) : ℤ → ℝ := fun t => x t - x (t - 1)

/-- HM, p. 848: `Δ²x_t = Δx_t − Δx_{t−1} = x_t − 2x_{t−1} + x_{t−2}`. -/
theorem bdiff_two (x : ℤ → ℝ) (t : ℤ) :
    bdiff (bdiff x) t = x t - 2 * x (t - 1) + x (t - 2) := by
  simp only [bdiff, show t - 1 - 1 = t - 2 by ring]
  ring

/-- HM, p. 848: `Δ³x_t = Δ²x_t − Δ²x_{t−1} = x_t − 3x_{t−1} + 3x_{t−2} − x_{t−3}`. -/
theorem bdiff_three (x : ℤ → ℝ) (t : ℤ) :
    bdiff (bdiff (bdiff x)) t = x t - 3 * x (t - 1) + 3 * x (t - 2) - x (t - 3) := by
  simp only [bdiff, show t - 1 - 1 = t - 2 by ring, show t - 2 - 1 = t - 3 by ring]
  ring

/-- The backward difference iterated `n` times is the forward difference iterated `n` times,
evaluated `n` periods earlier. -/
theorem bdiff_iter_eq_fwdDiff (x : ℤ → ℝ) (n : ℕ) (t : ℤ) :
    bdiff^[n] x t = (fwdDiff 1)^[n] x (t - n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change bdiff^[n] x t - bdiff^[n] x (t - 1) = _
    rw [ih, ih]
    simp only [fwdDiff]
    push_cast
    rw [show t - 1 - (n : ℤ) = t - ((n : ℤ) + 1) by ring,
      show t - ((n : ℤ) + 1) + 1 = t - n by ring]

/-- HM, p. 848, `Δⁿx_t := Δⁿ⁻¹x_t − Δⁿ⁻¹x_{t−1}`, in closed form:
`Δⁿx_t = Σ_{k=0}^n (−1)ᵏ C(n,k) x_{t−k}`. -/
theorem bdiff_iter_eq_sum (x : ℤ → ℝ) (n : ℕ) (t : ℤ) :
    bdiff^[n] x t = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * x (t - k) := by
  rw [bdiff_iter_eq_fwdDiff, fwdDiff_iter_eq_sum_shift]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hk', Nat.choose_symm hk', zsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [Nat.cast_sub hk', show t - (n : ℤ) + ((n : ℤ) - k) = t - k by ring]

/-- **(16.1)** (HM, p. 849): a solution of `x_t − x_{t−1} = a x_{t−1}` is `x_t = λᵗx₀`,
`λ = 1 + a`, for real or complex `a` and `x₀`. -/
theorem eq_16_1 {𝕜 : Type*} [Field 𝕜] (a : 𝕜) (x : ℕ → 𝕜) (h : ∀ t, x (t + 1) - x t = a * x t)
    (t : ℕ) : x t = (1 + a) ^ t * x 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := h t
    rw [pow_succ, show x (t + 1) = (1 + a) * x t by linear_combination this, ih]
    ring

/-- HM, p. 849: "`x` approaches zero for every initial `x₀` if and only if `|λ| < 1`"
(asymptotic stability of (16.1)), in any normed field. -/
theorem eq_16_1_stable_iff {𝕜 : Type*} [NormedField 𝕜] (lam : 𝕜) :
    (∀ x₀ : 𝕜, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ ‖lam‖ < 1 := by
  constructor
  · intro h
    have := h 1
    simp only [mul_one] at this
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 this
  · intro h x₀
    have := (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 h).mul_const x₀
    simpa using this

/-- HM, p. 849, the real case: `λᵗx₀ → 0` for every `x₀ ∈ ℝ` iff `|λ| < 1`. -/
theorem eq_16_1_stable_iff_real (lam : ℝ) :
    (∀ x₀ : ℝ, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ |lam| < 1 := by
  rw [eq_16_1_stable_iff, Real.norm_eq_abs]

/-- HM, p. 849: "this result also applies to complex numbers `a, x₀ ∈ ℂ`". -/
theorem eq_16_1_stable_iff_complex (lam : ℂ) :
    (∀ x₀ : ℂ, Tendsto (fun t : ℕ => lam ^ t * x₀) atTop (𝓝 0)) ↔ ‖lam‖ < 1 :=
  eq_16_1_stable_iff lam

/-- HM, p. 849: the solutions of (16.1) are asymptotically stable iff `|1 + a| < 1`. -/
theorem eq_16_1_solutions_stable_iff {𝕜 : Type*} [NormedField 𝕜] (a : 𝕜) :
    (∀ x : ℕ → 𝕜, (∀ t, x (t + 1) - x t = a * x t) → Tendsto x atTop (𝓝 0)) ↔ ‖1 + a‖ < 1 := by
  rw [← eq_16_1_stable_iff]
  constructor
  · intro h x₀
    refine h (fun t => (1 + a) ^ t * x₀) fun t => ?_
    rw [pow_succ]
    ring
  · intro h x hx
    exact (h (x 0)).congr fun t => (eq_16_1 a x hx t).symm

end HM.DifferenceEquations
