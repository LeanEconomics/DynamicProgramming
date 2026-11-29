/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.CareerChoice
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian signal extraction and smoothing (LS §6.8, pp. 189–190)

* (6.8.2): with `θ ∼ N(µ, σ₀²)` and `u ∼ N(0, σ_u²)` independent, the joint density of `θ` and
  `y = θ + u` factors as `N(y; µ, σ₀² + σ_u²) · N(θ; m₀, σ₁²)` with
  `m₀ = µ + K₀(y − µ)`, `K₀ = σ₀²/(σ₀² + σ_u²)` and `σ₁² = K₀σ_u²` (`eq_6_8_2`): the posterior of
  `θ` given `y` is `N(m₀, σ₁²)`.
* (6.8.3): `y ∼ N(µ, σ₀² + σ_u²)` (`jov_law_y`, Mathlib's sum of independent Gaussians), so
  `m₀ ∼ N(µ, K₀σ₀²)` (`eq_6_8_3`), and `K₀σ₀² < σ₀²` (`jov_var_lt`).
* Smoothing by a Gaussian kernel: `∫ f dN(m, v) = ∫ f(m + z) dN(0, v)` (`gs_shift`); it preserves
  Lipschitz constants, monotonicity and uniform bounds (`gs_lip`, `gs_mono`, `gs_diff_le`), and
  Gaussians charge every interval (`gs_pos_Ioi`, `gs_pos_Iio`, `gs_pos_Icc`), so
  `∫ (x − a)⁺ dN(m, v) > 0` (`gs_posPart_pos`).
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **(6.8.2)** (LS, p. 190): `N(θ; µ, σ₀²) N(y − θ; 0, σ_u²) =
N(y; µ, σ₀² + σ_u²) N(θ; µ + K₀(y − µ), σ₀²σ_u²/(σ₀² + σ_u²))`, `K₀ = σ₀²/(σ₀² + σ_u²)`: given
`y = θ + u`, `θ` is normal with mean `m₀ = µ + K₀(y − µ)` and variance `σ₁² = K₀σ_u²`. -/
theorem eq_6_8_2 (μ : ℝ) {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) (hu : vu ≠ 0) (θ y : ℝ) :
    gaussianPDFReal μ v0 θ * gaussianPDFReal 0 vu (y - θ) =
      gaussianPDFReal μ (v0 + vu) y *
        gaussianPDFReal (μ + (v0 : ℝ) / (v0 + vu) * (y - μ)) (v0 * vu / (v0 + vu)) θ ∧
      ((v0 * vu / (v0 + vu) : ℝ≥0) : ℝ) = (v0 : ℝ) / (v0 + vu) * vu := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hb : (0 : ℝ) < vu := lt_of_le_of_ne vu.2 (by exact_mod_cast hu.symm)
  have hab : (0 : ℝ) < v0 + vu := add_pos ha hb
  refine ⟨?_, by push_cast; ring⟩
  simp only [gaussianPDFReal]
  push_cast
  have hpi := Real.pi_pos
  have hs : √(2 * Real.pi * v0) * √(2 * Real.pi * vu) =
      √(2 * Real.pi * (v0 + vu)) * √(2 * Real.pi * (v0 * vu / (v0 + vu))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -(θ - μ) ^ 2 / (2 * v0) + -(y - θ - 0) ^ 2 / (2 * vu) =
      -(y - μ) ^ 2 / (2 * (v0 + vu)) +
        -(θ - (μ + v0 / (v0 + vu) * (y - μ))) ^ 2 / (2 * (v0 * vu / (v0 + vu))) := by
    field_simp
    ring
  calc (√(2 * Real.pi * v0))⁻¹ * Real.exp (-(θ - μ) ^ 2 / (2 * v0)) *
        ((√(2 * Real.pi * vu))⁻¹ * Real.exp (-(y - θ - 0) ^ 2 / (2 * vu)))
      = (√(2 * Real.pi * v0) * √(2 * Real.pi * vu))⁻¹ *
          Real.exp (-(θ - μ) ^ 2 / (2 * v0) + -(y - θ - 0) ^ 2 / (2 * vu)) := by
        rw [Real.exp_add, mul_inv]
        ring
    _ = _ := by
        rw [hs, he, Real.exp_add, mul_inv]
        ring

/-- (6.8.3) (LS, p. 190): if `θ ∼ N(µ, σ₀²)` and `u ∼ N(0, σ_u²)` are independent, then
`y = θ + u ∼ N(µ, σ₀² + σ_u²)`. -/
theorem jov_law_y {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ u : Ω → ℝ} (μ : ℝ)
    {v0 vu : ℝ≥0} (hind : IndepFun θ u P) (hθ : HasLaw θ (gaussianReal μ v0) P)
    (hu : HasLaw u (gaussianReal 0 vu) P) : P.map (θ + u) = gaussianReal μ (v0 + vu) := by
  have := gaussianReal_add_gaussianReal_of_indepFun hind hθ hu
  rwa [add_zero] at this

/-- **(6.8.3)** (LS, p. 190): if `y ∼ N(µ, σ₀² + σ_u²)`, then `m₀ = µ + K₀(y − µ) ∼ N(µ, K₀σ₀²)`. -/
theorem eq_6_8_3 (μ : ℝ) {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) :
    (gaussianReal μ (v0 + vu)).map (fun y => μ + (v0 : ℝ) / (v0 + vu) * (y - μ)) =
      gaussianReal μ (v0 / (v0 + vu) * v0) := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hab : (0 : ℝ) < v0 + vu := add_pos_of_pos_of_nonneg ha vu.2
  set K : ℝ := (v0 : ℝ) / (v0 + vu)
  have hf : (fun y => μ + K * (y - μ)) = (fun y => (μ - K * μ) + y) ∘ (fun y => K * y) := by
    funext y
    simp only [Function.comp_apply]
    ring
  rw [hf, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    push_cast
    simp only [K]
    field_simp

/-- LS, p. 190: `K₀σ₀² < σ₀²`, so `m₀` has the mean of `θ` and a smaller variance. -/
theorem jov_var_lt {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) (hu : vu ≠ 0) :
    (v0 : ℝ) / (v0 + vu) * v0 < v0 := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hb : (0 : ℝ) < vu := lt_of_le_of_ne vu.2 (by exact_mod_cast hu.symm)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem gs_integrable_id (m : ℝ) (v : ℝ≥0) : Integrable id (gaussianReal m v) :=
  memLp_one_iff_integrable.1 (by simpa using memLp_id_gaussianReal (μ := m) (v := v) 1)

theorem gs_integrable_lip {m : ℝ} {v : ℝ≥0} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Integrable f (gaussianReal m v) :=
  neal_integrable_of_lipschitz (gs_integrable_id m v) hf

theorem gs_lip_shift {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (m : ℝ) :
    LipschitzWith K fun z => f (m + z) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    have := hf.dist_le_mul (m + z) (m + z')
    rwa [Real.dist_eq, Real.dist_eq, show m + z - (m + z') = z - z' by ring] at this

/-- `∫ f dN(m, v) = ∫ f(m + z) dN(0, v)`. -/
theorem gs_shift {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) (v : ℝ≥0) :
    ∫ x, f x ∂(gaussianReal m v) = ∫ z, f (m + z) ∂(gaussianReal 0 v) := by
  have h := gaussianReal_map_const_add (μ := 0) (v := v) m
  rw [zero_add] at h
  rw [← h, integral_map (measurable_const_add m).aemeasurable hf.aestronglyMeasurable]

/-- Gaussian smoothing preserves a Lipschitz constant. -/
theorem gs_lip {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (v : ℝ≥0) :
    LipschitzWith K fun m => ∫ x, f x ∂(gaussianReal m v) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    rw [gs_shift hf.continuous, gs_shift hf.continuous, Real.dist_eq,
      ← integral_sub (gs_integrable_lip (gs_lip_shift hf m))
        (gs_integrable_lip (gs_lip_shift hf m'))]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |f (m + z) - f (m' + z)| ∂(gaussianReal 0 v)
        ≤ ∫ _, (K : ℝ) * |m - m'| ∂(gaussianReal 0 v) := integral_mono
          ((gs_integrable_lip (gs_lip_shift hf m)).sub
            (gs_integrable_lip (gs_lip_shift hf m'))).abs
          (integrable_const _) fun z => by
            have := hf.dist_le_mul (m + z) (m' + z)
            rw [Real.dist_eq, Real.dist_eq, show m + z - (m' + z) = m - m' by ring] at this
            exact this
      _ = K * dist m m' := by simp [Real.dist_eq]

/-- Gaussian smoothing preserves monotonicity. -/
theorem gs_mono {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (hm : Monotone f) (v : ℝ≥0) :
    Monotone fun m => ∫ x, f x ∂(gaussianReal m v) := fun m m' h => by
  simp only
  rw [gs_shift hf.continuous, gs_shift hf.continuous]
  exact integral_mono (gs_integrable_lip (gs_lip_shift hf m))
    (gs_integrable_lip (gs_lip_shift hf m')) fun z => hm (by linarith)

/-- Gaussian smoothing preserves uniform bounds: `|f − g| ≤ C` gives
`|∫ f dN − ∫ g dN| ≤ C`. -/
theorem gs_diff_le {K K' : ℝ≥0} {f g : ℝ → ℝ} (hf : LipschitzWith K f)
    (hg : LipschitzWith K' g) {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) (m : ℝ) (v : ℝ≥0) :
    |∫ x, f x ∂(gaussianReal m v) - ∫ x, g x ∂(gaussianReal m v)| ≤ C := by
  rw [← integral_sub (gs_integrable_lip hf) (gs_integrable_lip hg)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |f x - g x| ∂(gaussianReal m v) ≤ ∫ _, C ∂(gaussianReal m v) :=
        integral_mono ((gs_integrable_lip hf).sub (gs_integrable_lip hg)).abs
          (integrable_const _) h
    _ = C := by simp

theorem gs_pos_of_volume {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ} (hs : volume s ≠ 0) :
    0 < gaussianReal m v s :=
  pos_iff_ne_zero.2 fun h => hs (gaussianReal_absolutelyContinuous' m hv h)

/-- A Gaussian with positive variance charges every half-line. -/
theorem gs_pos_Ioi {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) : 0 < gaussianReal m v (Ioi a) :=
  gs_pos_of_volume hv (by simp)

theorem gs_pos_Iio {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) : 0 < gaussianReal m v (Iio a) :=
  gs_pos_of_volume hv (by simp)

theorem gs_pos_Icc {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal m v (Icc a b) :=
  gs_pos_of_volume hv (by simp [hab])

/-- `∫ (x − a)⁺ dN(m, v) > 0` for `v ≠ 0`. -/
theorem gs_posPart_pos {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < ∫ x, max (x - a) 0 ∂(gaussianReal m v) := by
  have hI : Integrable (fun x => max (x - a) 0) (gaussianReal m v) :=
    ((gs_integrable_id m v).sub (integrable_const a)).sup (integrable_const 0)
  rw [integral_pos_iff_support_of_nonneg (f := fun x => max (x - a) 0)
    (fun x => le_max_right _ _) hI]
  refine lt_of_lt_of_le (gs_pos_Ioi hv a) (measure_mono fun x hx => ?_)
  simp only [Function.mem_support, mem_Ioi] at hx ⊢
  exact (lt_max_of_lt_left (by linarith)).ne'

end LS.SearchUnemployment
