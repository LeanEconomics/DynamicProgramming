/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Line search

HM, §15.3.2, pp. 824–827. To solve `f(x) = 0`, minimise `g(x) = ½ f(x)ᵀf(x)` along the Newton
direction `w`, with `h(λ) = g(xˢ + λw)`.

* (15.18): `∇g = Jᵀf` (`eq_15_18`), and the Newton direction is a descent direction:
  `∇gᵀw = −fᵀf`, negative unless `f = 0` (`newton_descent`).
* (15.19): the Armijo condition `h(λ) ≤ h(0) + αλh′(0)` holds for all small `λ > 0` whenever
  `h′(0) < 0` and `α < 1` (`eq_15_19_small_steps`).
* (15.20): the quadratic fit through `h(0)`, `h′(0)`, `h(1)` (`eq_15_20_fit`) is minimised at
  `λ₂ = −h′(0)/(2(h(1) − h(0) − h′(0)))` (`eq_15_20_min`); `λ₂ < 1/2` if `h(1) > h(0)`
  (`eq_15_20_half`), and `0 < λ₂ < 1/(2(1 − α))` if `λ = 1` fails (15.19)
  (`eq_15_20_bound`).
* (15.21)–(15.22): the cubic fit has unique coefficients (`eq_15_21_unique`, `eq_15_21_exists`),
  (15.22) is its local minimiser (`eq_15_22`), and it is real when `α ≤ 1/4` and the cubic fits a
  step that failed (15.19) (`eq_15_22_real`; Dennis–Schnabel p. 129).
* Algorithm 15.3.3: with `λ₁ = 1` and `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]` the steps fall below every
  `λ_min > 0` (`algorithm_15_3_3_lambda_small`) and, when `h′(0) < 0`, some step satisfies (15.19)
  (`algorithm_15_3_3_terminates`); the threshold `λ_min = ε/Δ` makes every smaller step pass the
  parameter test (15.6) (`lambda_min_spec`).

Departures. (1) The book's "`λ₂ = 1/[2(1 − α)]`" is an inequality: `λ₂ < 1/(2(1 − α))` when the
full step fails (15.19) (`eq_15_20_bound`); the equality fails (`eq_15_20_printed_counterexample`).
(2) "`∆ = arg max{∆ᵢ}`" should be the maximum. (3) The opening claim that the line search "forces
the algorithm to converge to the solution from any starting point" is overstated: Dennis and
Schnabel's Theorem 6.3.3 (global convergence to a stationary point of `g`) is beyond the text and
deferred; proved here is that each line search ends in finitely many steps.
-/

namespace HM.NonlinearEquations

open Filter Topology Matrix

variable {n : ℕ}

/-- HM, (15.18), p. 824: if `f : ℝⁿ → ℝⁿ` has Jacobian matrix `J` at `x`, then
`g(x) = ½ ∑ fᵢ(x)²` is differentiable at `x` with gradient `∇g(x) = J(x)ᵀf(x)`. -/
theorem eq_15_18 {f : (Fin n → ℝ) → Fin n → ℝ} {f' : (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x)
    (hJ : ∀ v, f' v = J *ᵥ v) :
    ∃ g' : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y => (1 / 2 : ℝ) * ∑ i, f y i ^ 2) g' x ∧
      ∀ v, g' v = (Jᵀ *ᵥ f x) ⬝ᵥ v := by
  have hi : ∀ i, HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj i).comp f') x :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x hf
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).pow 2)).const_mul
    (1 / 2 : ℝ)
  refine ⟨_, hsum, fun v => ?_⟩
  rw [mulVec_transpose, ← dotProduct_mulVec, ← hJ v]
  simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

/-- HM, p. 824: the Newton–Raphson step `w = −J⁻¹f` (i.e. `Jw = −f`) is a descent direction for
`g`: `∇gᵀw = (Jᵀf)ᵀw = −fᵀf ≤ 0`, with strict inequality unless `f = 0`. -/
theorem newton_descent {J : Matrix (Fin n) (Fin n) ℝ} {fx w : Fin n → ℝ} (hw : J *ᵥ w = -fx) :
    (Jᵀ *ᵥ fx) ⬝ᵥ w = -(fx ⬝ᵥ fx) ∧ ((Jᵀ *ᵥ fx) ⬝ᵥ w < 0 ↔ fx ≠ 0) := by
  have h : (Jᵀ *ᵥ fx) ⬝ᵥ w = -(fx ⬝ᵥ fx) := by
    rw [mulVec_transpose, ← dotProduct_mulVec, hw, dotProduct_neg]
  refine ⟨h, ?_⟩
  rw [h, neg_lt_zero]
  constructor
  · intro hpos h0
    rw [h0, dotProduct_zero] at hpos
    exact lt_irrefl _ hpos
  · intro hne
    exact lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (fx i)))
      (Ne.symm (fun h0 => hne (dotProduct_self_eq_zero.1 h0)))

/-- HM, (15.19), p. 825: if `h′(0) < 0` and `α < 1`, the sufficient-decrease condition
`h(λ) ≤ h(0) + αλh′(0)` holds for every `λ ∈ (0, λ₀]`, for some `λ₀ > 0`. -/
theorem eq_15_19_small_steps {h : ℝ → ℝ} {d α : ℝ} (hd : HasDerivAt h d 0) (hneg : d < 0)
    (hα : α < 1) : ∃ lam0 > 0, ∀ lam, 0 < lam → lam ≤ lam0 → h lam ≤ h 0 + α * lam * d := by
  have hlt : d < α * d := by nlinarith
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (gt_mem_nhds hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  refine ⟨δ / 2, by linarith, fun lam hl0 hl1 => ?_⟩
  have hmem : dist lam 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl0]; linarith
  have hs := hball hmem (ne_of_gt hl0)
  rw [slope_def_field, sub_zero, div_lt_iff₀ hl0] at hs
  nlinarith

/-- HM, (15.20), p. 825: the parabola `ĥ(λ) = aλ² + bλ + c` with `a = h(1) − h(0) − h′(0)`,
`b = h′(0)`, `c = h(0)` matches `h(0)`, `h′(0)` and `h(1)`. -/
theorem eq_15_20_fit (h0 d h1 : ℝ) :
    let q := fun lam : ℝ => (h1 - h0 - d) * lam ^ 2 + d * lam + h0
    q 0 = h0 ∧ q 1 = h1 ∧ HasDerivAt q d 0 := by
  intro q
  refine ⟨by simp [q], by simp [q], ?_⟩
  have := ((HasDerivAt.const_mul (h1 - h0 - d) (hasDerivAt_pow 2 (0 : ℝ))).add
    (HasDerivAt.const_mul d (hasDerivAt_id (0 : ℝ)))).add_const h0
  convert this using 1
  · rfl
  · simp

/-- HM, (15.20), p. 825: when `a = h(1) − h(0) − h′(0) > 0`, `λ₂ = −h′(0)/(2a)` minimises the
parabola. -/
theorem eq_15_20_min {h0 d h1 : ℝ} (ha : 0 < h1 - h0 - d) (lam : ℝ) :
    (h1 - h0 - d) * (-d / (2 * (h1 - h0 - d))) ^ 2 + d * (-d / (2 * (h1 - h0 - d))) + h0 ≤
      (h1 - h0 - d) * lam ^ 2 + d * lam + h0 := by
  have ha' : (h1 - h0 - d) ≠ 0 := ha.ne'
  have key : (h1 - h0 - d) * lam ^ 2 + d * lam + h0 -
      ((h1 - h0 - d) * (-d / (2 * (h1 - h0 - d))) ^ 2 + d * (-d / (2 * (h1 - h0 - d))) + h0) =
      (h1 - h0 - d) * (lam + d / (2 * (h1 - h0 - d))) ^ 2 := by
    field_simp
    ring
  nlinarith [mul_nonneg ha.le (sq_nonneg (lam + d / (2 * (h1 - h0 - d))))]

/-- HM, p. 825: if `h′(0) < 0` and `h(1) > h(0)`, then `0 < λ₂ < 1/2`. -/
theorem eq_15_20_half {h0 d h1 : ℝ} (hd : d < 0) (h10 : h0 < h1) :
    0 < -d / (2 * (h1 - h0 - d)) ∧ -d / (2 * (h1 - h0 - d)) < 1 / 2 := by
  have ha : 0 < h1 - h0 - d := by linarith
  constructor
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- HM, p. 825, corrected: if `h′(0) < 0`, `α < 1` and `λ = 1` fails (15.19), i.e.
`h(1) > h(0) + αh′(0)`, then `a > 0` and `0 < λ₂ < 1/(2(1 − α))`. -/
theorem eq_15_20_bound {h0 d h1 α : ℝ} (hd : d < 0) (hα : α < 1) (hfail : h0 + α * d < h1) :
    0 < h1 - h0 - d ∧ 0 < -d / (2 * (h1 - h0 - d)) ∧
      -d / (2 * (h1 - h0 - d)) < 1 / (2 * (1 - α)) := by
  have ha : 0 < h1 - h0 - d := by nlinarith
  refine ⟨ha, div_pos (by linarith) (by linarith), ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- HM, p. 825, correction: `λ₂ = 1/(2(1 − α))` is not an identity. With `h(0) = 0`,
`h′(0) = −1`, `h(1) = 1` and `α = 10⁻⁴` (so `λ = 1` fails (15.19)), `λ₂ = 1/4`. -/
theorem eq_15_20_printed_counterexample :
    let h0 : ℝ := 0
    let d : ℝ := -1
    let h1 : ℝ := 1
    let α : ℝ := 1e-4
    h0 + α * d < h1 ∧ -d / (2 * (h1 - h0 - d)) = 1 / 4 ∧
      -d / (2 * (h1 - h0 - d)) ≠ 1 / (2 * (1 - α)) := by
  norm_num

/-- HM, (15.21), p. 825: for distinct nonzero `λ₁, λ₂`, the cubic
`ĥ(λ) = aλ³ + bλ² + h′(0)λ + h(0)` through `(λ₁, h(λ₁))` and `(λ₂, h(λ₂))` exists, with
`a = (r₁/λ₁² − r₂/λ₂²)/(λ₁ − λ₂)`, `b = (λ₁r₂/λ₂² − λ₂r₁/λ₁²)/(λ₁ − λ₂)`,
`rᵢ = h(λᵢ) − h′(0)λᵢ − h(0)`. -/
theorem eq_15_21_exists {l1 l2 : ℝ} (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (h12 : l1 ≠ l2)
    (h0 d v1 v2 : ℝ) :
    let r1 := v1 - d * l1 - h0
    let r2 := v2 - d * l2 - h0
    let a := (r1 / l1 ^ 2 - r2 / l2 ^ 2) / (l1 - l2)
    let b := (l1 * r2 / l2 ^ 2 - l2 * r1 / l1 ^ 2) / (l1 - l2)
    a * l1 ^ 3 + b * l1 ^ 2 + d * l1 + h0 = v1 ∧ a * l2 ^ 3 + b * l2 ^ 2 + d * l2 + h0 = v2 := by
  intro r1 r2 a b
  have h12' : l1 - l2 ≠ 0 := sub_ne_zero.2 h12
  constructor
  · simp only [a, b, r1, r2]; field_simp; ring
  · simp only [a, b, r1, r2]; field_simp; ring

/-- HM, (15.21), p. 825: the coefficients `a, b` of the cubic fit are unique. -/
theorem eq_15_21_unique {l1 l2 : ℝ} (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (h12 : l1 ≠ l2)
    {h0 d v1 v2 a b a' b' : ℝ}
    (ha1 : a * l1 ^ 3 + b * l1 ^ 2 + d * l1 + h0 = v1)
    (ha2 : a * l2 ^ 3 + b * l2 ^ 2 + d * l2 + h0 = v2)
    (hb1 : a' * l1 ^ 3 + b' * l1 ^ 2 + d * l1 + h0 = v1)
    (hb2 : a' * l2 ^ 3 + b' * l2 ^ 2 + d * l2 + h0 = v2) : a = a' ∧ b = b' := by
  have e1 : ((a - a') * l1 + (b - b')) * l1 ^ 2 = 0 := by linear_combination ha1 - hb1
  have e2 : ((a - a') * l2 + (b - b')) * l2 ^ 2 = 0 := by linear_combination ha2 - hb2
  have f1 : (a - a') * l1 + (b - b') = 0 :=
    (mul_eq_zero.1 e1).resolve_right (pow_ne_zero 2 h1)
  have f2 : (a - a') * l2 + (b - b') = 0 :=
    (mul_eq_zero.1 e2).resolve_right (pow_ne_zero 2 h2)
  have g : (a - a') * (l1 - l2) = 0 := by linear_combination f1 - f2
  have ha : a = a' := by
    have := (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 h12)
    linarith
  refine ⟨ha, ?_⟩
  rw [ha] at f1
  linarith

/-- HM, (15.22), p. 826: for `a ≠ 0` and `b² − 3ac ≥ 0`, `λ₃ = (−b + √(b² − 3ac))/(3a)` is a
critical point of `ĥ(λ) = aλ³ + bλ² + cλ + d` with `ĥ″(λ₃) = 2√(b² − 3ac) ≥ 0`. -/
theorem eq_15_22 {a b c : ℝ} (ha : a ≠ 0) (hD : 0 ≤ b ^ 2 - 3 * a * c) :
    let l3 := (-b + Real.sqrt (b ^ 2 - 3 * a * c)) / (3 * a)
    3 * a * l3 ^ 2 + 2 * b * l3 + c = 0 ∧
      6 * a * l3 + 2 * b = 2 * Real.sqrt (b ^ 2 - 3 * a * c) := by
  intro l3
  have hs := Real.sq_sqrt hD
  constructor
  · simp only [l3]
    field_simp
    linear_combination hs
  · simp only [l3]
    field_simp
    ring

/-- HM, p. 826 and footnote 10 (Dennis and Schnabel 1983, p. 129): if `h′(0) = c < 0`,
`α ≤ 1/4`, and the cubic `ĥ` agrees with `h` at a step `λ > 0` that fails (15.19), i.e.
`ĥ(λ) > ĥ(0) + αλc`, then `b² − 3ac ≥ 0`, so (15.22) is real. -/
theorem eq_15_22_real {a b c d α lam : ℝ} (hc : c < 0) (hα : α ≤ 1 / 4) (hl : 0 < lam)
    (hfail : d + α * lam * c < a * lam ^ 3 + b * lam ^ 2 + c * lam + d) :
    0 ≤ b ^ 2 - 3 * a * c := by
  by_contra hneg
  push Not at hneg
  have hq : α * c < a * lam ^ 2 + b * lam + c := by
    have : lam * (α * c) < lam * (a * lam ^ 2 + b * lam + c) := by nlinarith
    exact lt_of_mul_lt_mul_left this hl.le
  have ha : a < 0 := by nlinarith [sq_nonneg b]
  have hαc : c / 4 ≤ α * c := by nlinarith
  -- `4a q(λ) = (2aλ + b)² − (b² − 4ac)` and `a < 0` give `q(λ) ≤ c − b²/(4a) < c/4`
  have hmax : 4 * a * (a * lam ^ 2 + b * lam + c) = (2 * a * lam + b) ^ 2 - b ^ 2 + 4 * a * c := by
    ring
  nlinarith [sq_nonneg (2 * a * lam + b)]

/-- HM, Algorithm 15.3.3, p. 827: with `λ₀ = 1` and `0.1λ_k ≤ λ_{k+1} ≤ 0.5λ_k`, the steps are
positive with `λ_k ≤ (1/2)ᵏ`, so they fall below every `λ_min > 0`. -/
theorem algorithm_15_3_3_lambda_small {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    (∀ k, 0 < lam k ∧ lam k ≤ (1 / 2) ^ k) ∧ ∀ lmin > 0, ∃ k, lam k < lmin := by
  have hb : ∀ k, 0 < lam k ∧ lam k ≤ (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := hstep k
      refine ⟨by linarith [ih.1], h2.trans ?_⟩
      rw [pow_succ]
      linarith [ih.2]
  refine ⟨hb, fun lmin hlmin => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hlmin (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨k, lt_of_le_of_lt (hb k).2 hk⟩

/-- HM, Algorithm 15.3.3, p. 826–827: if `h′(0) < 0` and `α < 1`, the backtracking steps
`λ₀ = 1`, `λ_{k+1} ∈ [0.1λ_k, 0.5λ_k]` reach a step satisfying (15.19) after finitely many
trials. -/
theorem algorithm_15_3_3_terminates {h : ℝ → ℝ} {d α : ℝ} (hd : HasDerivAt h d 0)
    (hneg : d < 0) (hα : α < 1) {lam : ℕ → ℝ} (h0 : lam 0 = 1)
    (hstep : ∀ k, lam k / 10 ≤ lam (k + 1) ∧ lam (k + 1) ≤ lam k / 2) :
    ∃ k, h (lam k) ≤ h 0 + α * lam k * d := by
  obtain ⟨lam0, hlam0, hsmall⟩ := eq_15_19_small_steps hd hneg hα
  obtain ⟨hpos, hk⟩ := algorithm_15_3_3_lambda_small h0 hstep
  obtain ⟨k, hlt⟩ := hk lam0 hlam0
  exact ⟨k, hsmall _ (hpos k).1 hlt.le⟩

/-- HM, p. 826: with `Δᵢ = |wᵢ|/max{|xᵢ|, |x̃ᵢ|}` for the full step `w` and `Δ = maxᵢ Δᵢ > 0`
(the book's "arg max" corrected to max), every step `λ < λ_min = ε/Δ` changes each coordinate
by less than `ε` in the sense of (15.6). -/
theorem lambda_min_spec {x xt w : Fin n → ℝ} {Δ ε lam : ℝ} (hΔ : 0 < Δ)
    (hmax : ∀ i, |w i| / max |x i| |xt i| ≤ Δ) (hl0 : 0 ≤ lam) (hl : lam < ε / Δ) (i : Fin n) :
    |x i - (x i + lam * w i)| / max |x i| |xt i| < ε := by
  have hε : 0 < ε := by
    have := lt_of_le_of_lt hl0 hl
    exact (div_pos_iff_of_pos_right hΔ).1 this
  rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hl0, mul_div_assoc]
  calc lam * (|w i| / max |x i| |xt i|) ≤ lam * Δ := mul_le_mul_of_nonneg_left (hmax i) hl0
    _ < ε / Δ * Δ := mul_lt_mul_of_pos_right hl hΔ
    _ = ε := div_mul_cancel₀ ε hΔ.ne'

end HM.NonlinearEquations
