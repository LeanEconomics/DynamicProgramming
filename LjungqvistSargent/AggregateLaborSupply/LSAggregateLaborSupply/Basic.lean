/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Logarithmic tangent lines and log-affine maximisation

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., Chapter 31,
pp. 1315-1368: tools used throughout the chapter.

Almost every problem in §31.2-31.7 reduces to maximising `K log(a + bR) − BR` over an
interval, because utility is logarithmic and the lifetime budget is affine in career length.

* The tangent-line inequality `log x ≤ log y + (x − y)/y`, strict for `x ≠ y`
  (`basic_log_le_tangent`, `basic_log_lt_tangent`).
* Sufficiency of the first-order condition `Kb = B(a + bR̂)`: `R̂` maximises
  `K log(a + bR) − BR` over all `R` with `a + bR > 0`, strictly when `b ≠ 0`
  (`basic_logAffine_max`, `basic_logAffine_strict`).
* The two corner cases: if the derivative is `≤ 0` at a left endpoint it is the maximum to its
  right, and dually (`basic_logAffine_left_corner`, `basic_logAffine_right_corner`).
* Necessity: at an interior local maximum the first-order condition holds
  (`basic_logAffine_foc`); at a one-sided maximum the one-sided sign condition holds
  (`basic_deriv_nonpos_of_right_max`, `basic_deriv_nonneg_of_left_max`).
-/

namespace LS.AggregateLaborSupply

open Filter Topology

/-- The tangent-line inequality for the logarithm: `log x ≤ log y + (x − y)/y`. -/
theorem basic_log_le_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y + (x - y) / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : x / y - 1 = (x - y) / y := by field_simp
  linarith

/-- The strict tangent-line inequality for the logarithm, `x ≠ y`. -/
theorem basic_log_lt_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Real.log x < Real.log y + (x - y) / y := by
  have hne : x / y ≠ 1 := by
    intro h; exact hxy (by field_simp at h; linarith)
  have h := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne
  rw [Real.log_div hx.ne' hy.ne'] at h
  have : x / y - 1 = (x - y) / y := by field_simp
  linarith

/-- The objective `K log(a + bR) − BR`. -/
noncomputable def logAffine (K a b B R : ℝ) : ℝ := K * Real.log (a + b * R) - B * R

/-- The tangent bound for the log-affine objective:
`f(R) ≤ f(R₀) + (Kb/(a + bR₀) − B)(R − R₀)`. -/
theorem basic_logAffine_tangent {K a b B R₀ R : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₀)
    (h : 0 < a + b * R) :
    logAffine K a b B R ≤
      logAffine K a b B R₀ + (K * b / (a + b * R₀) - B) * (R - R₀) := by
  unfold logAffine
  have ht := mul_le_mul_of_nonneg_left (basic_log_le_tangent h h0) hK
  have : K * ((a + b * R - (a + b * R₀)) / (a + b * R₀)) =
      K * b / (a + b * R₀) * (R - R₀) := by field_simp; ring
  nlinarith

/-- **Sufficiency of the first-order condition.** If `Kb = B(a + bR̂)` with `a + bR̂ > 0`, then
`R̂` maximises `K log(a + bR) − BR` over every `R` with `a + bR > 0`. -/
theorem basic_logAffine_max {K a b B Rh : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * Rh)
    (hfoc : K * b = B * (a + b * Rh)) {R : ℝ} (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B Rh := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : K * b / (a + b * Rh) - B = 0 := by
    rw [hfoc]; field_simp; ring
  rw [this, zero_mul, add_zero] at ht
  exact ht

/-- The maximiser of the first-order condition is strict when `K > 0` and `b ≠ 0`. -/
theorem basic_logAffine_strict {K a b B Rh : ℝ} (hK : 0 < K) (hb : b ≠ 0) (h0 : 0 < a + b * Rh)
    (hfoc : K * b = B * (a + b * Rh)) {R : ℝ} (h : 0 < a + b * R) (hR : R ≠ Rh) :
    logAffine K a b B R < logAffine K a b B Rh := by
  unfold logAffine
  have hne : a + b * R ≠ a + b * Rh := by
    intro he; exact hR (mul_left_cancel₀ hb (by linarith))
  have ht := mul_lt_mul_of_pos_left (basic_log_lt_tangent h h0 hne) hK
  have : K * ((a + b * R - (a + b * Rh)) / (a + b * Rh)) = B * (R - Rh) := by
    field_simp
    linear_combination (R - Rh) * hfoc
  nlinarith

/-- **The left corner.** If `Kb ≤ B(a + bR₀)`, then `R₀` is the maximum over `R ≥ R₀`. -/
theorem basic_logAffine_left_corner {K a b B R₀ : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₀)
    (hd : K * b ≤ B * (a + b * R₀)) {R : ℝ} (hR : R₀ ≤ R) (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B R₀ := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : K * b / (a + b * R₀) - B ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ h0]; linarith
  nlinarith

/-- **The right corner.** If `Kb ≥ B(a + bR₁)`, then `R₁` is the maximum over `R ≤ R₁`. -/
theorem basic_logAffine_right_corner {K a b B R₁ : ℝ} (hK : 0 ≤ K) (h0 : 0 < a + b * R₁)
    (hd : B * (a + b * R₁) ≤ K * b) {R : ℝ} (hR : R ≤ R₁) (h : 0 < a + b * R) :
    logAffine K a b B R ≤ logAffine K a b B R₁ := by
  have ht := basic_logAffine_tangent (B := B) hK h0 h
  have : 0 ≤ K * b / (a + b * R₁) - B := by
    rw [sub_nonneg, le_div_iff₀ h0]; linarith
  nlinarith

/-- The derivative of the log-affine objective. -/
theorem basic_logAffine_hasDerivAt {K a b B R : ℝ} (h : 0 < a + b * R) :
    HasDerivAt (logAffine K a b B) (K * b / (a + b * R) - B) R := by
  have h1 : HasDerivAt (fun R => a + b * R) b R := by
    simpa using ((hasDerivAt_id R).const_mul b).const_add a
  have h2 := ((h1.log h.ne').const_mul K).sub ((hasDerivAt_id R).const_mul B)
  convert h2 using 1
  · funext y; simp [logAffine]
  · ring

/-- **Necessity of the first-order condition** at an interior local maximum. -/
theorem basic_logAffine_foc {K a b B Rh : ℝ} (h0 : 0 < a + b * Rh)
    (hmax : IsLocalMax (logAffine K a b B) Rh) : K * b = B * (a + b * Rh) := by
  have := hmax.hasDerivAt_eq_zero (basic_logAffine_hasDerivAt (K := K) (B := B) h0)
  field_simp at this
  linarith

/-- **A one-sided maximum on the right**: if `g′(x) = d` and `g(y) ≤ g(x)` on `(x, x + ε)`,
then `d ≤ 0`. -/
theorem basic_deriv_nonpos_of_right_max {g : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAt g d x)
    (hε : 0 < ε) (hmax : ∀ y ∈ Set.Ioo x (x + ε), g y ≤ g x) : d ≤ 0 := by
  by_contra h
  push Not at h
  have ht : Tendsto (slope g x) (𝓝[>] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hd.hasDerivWithinAt
  have h1 : ∀ᶠ y in 𝓝[>] x, 0 < slope g x y := ht.eventually (lt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[>] x, y ∈ Set.Ioo x (x + ε) := Ioo_mem_nhdsGT (by linarith)
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  rw [slope_def_field] at hy1
  have hyx : 0 < y - x := by linarith [hy2.1]
  have := (div_pos_iff_of_pos_right hyx).1 hy1
  linarith [hmax y hy2]

/-- **A one-sided maximum on the left**: if `g′(x) = d` and `g(y) ≤ g(x)` on `(x − ε, x)`,
then `0 ≤ d`. -/
theorem basic_deriv_nonneg_of_left_max {g : ℝ → ℝ} {x d ε : ℝ} (hd : HasDerivAt g d x)
    (hε : 0 < ε) (hmax : ∀ y ∈ Set.Ioo (x - ε) x, g y ≤ g x) : 0 ≤ d := by
  by_contra h
  push Not at h
  have ht : Tendsto (slope g x) (𝓝[<] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Set.Iio x)).1 hd.hasDerivWithinAt
  have h1 : ∀ᶠ y in 𝓝[<] x, slope g x y < 0 := ht.eventually (gt_mem_nhds h)
  have h2 : ∀ᶠ y in 𝓝[<] x, y ∈ Set.Ioo (x - ε) x := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  rw [slope_def_field] at hy1
  have hyx : y - x < 0 := by linarith [hy2.2]
  have := (div_neg_iff.1 hy1)
  rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
  · linarith [hmax y hy2]
  · linarith

end LS.AggregateLaborSupply
