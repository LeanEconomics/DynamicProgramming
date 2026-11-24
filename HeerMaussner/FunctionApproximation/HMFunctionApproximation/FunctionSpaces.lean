/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Function spaces

HM, §13.2, pp. 748–749. On the continuous functions `f : [a, b] → ℝ`:

* (13.1) the `L¹` norm `‖f‖₁ = ∫ₐᵇ |f|` (`fsL1Norm`) is a norm: nonnegative, absolutely
  homogeneous, subadditive and definite on continuous functions (`eq_13_1_norm`);
* (13.2) the sup norm of `C([a, b], ℝ)` is attained, so it is a maximum (`eq_13_2`), and
  convergence in it is uniform convergence (`eq_13_2_uniform`);
* (13.3) continuous functions are square integrable (`eq_13_3`);
* (13.4) the least-squares norm `‖f‖₂ = √(∫ₐᵇ f²)` (`fsL2Norm`): Cauchy–Schwarz
  (`fs_cauchy_schwarz`), the triangle inequality (`fs_l2_triangle`), homogeneity and definiteness
  (`eq_13_4_norm`).

Correction: (13.4) prints `‖f‖₂ = √(∫ f(x) g(x) dx)`, which depends on a second function `g`;
`eq_13_4_printed_counterexample` shows the printed expression changes with `g` for the same `f`,
and that it equals the corrected norm when `g = f`.
-/

namespace HM.FunctionApproximation

open intervalIntegral MeasureTheory

/-- HM, (13.1), p. 748: the `L¹` norm `∫ₐᵇ |f(x)| dx`. -/
noncomputable def fsL1Norm (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in a..b, |f x|

/-- HM, (13.4), p. 749 (corrected): the least-squares norm `√(∫ₐᵇ f(x)² dx)`. -/
noncomputable def fsL2Norm (a b : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (∫ x in a..b, f x ^ 2)

/-- HM, p. 749: the inner product `⟨f, g⟩ = ∫ₐᵇ f(x) g(x) dx`. -/
noncomputable def fsInner (a b : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ x in a..b, f x * g x

/-- HM, (13.4), p. 749, as printed: `√(∫ₐᵇ f(x) g(x) dx)`. -/
noncomputable def fsPrintedL2 (a b : ℝ) (f g : ℝ → ℝ) : ℝ := Real.sqrt (∫ x in a..b, f x * g x)

/-- A nonnegative continuous function with zero integral vanishes: if
`h ≥ 0` is continuous on `[a, b]`, `a < b` and `∫ₐᵇ h = 0`, then `h = 0` on `[a, b]`. -/
theorem fs_eq_zero_of_integral_eq_zero {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hc : ContinuousOn h (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ h x)
    (h0 : ∫ x in a..b, h x = 0) : ∀ x ∈ Set.Icc a b, h x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < ∫ x in a..b, h x :=
    intervalIntegral.integral_pos hab hc (fun y hy => hnn y (Set.Ioc_subset_Icc_self hy))
      ⟨x, hx, lt_of_le_of_ne (hnn x hx) (Ne.symm hne)⟩
  linarith

/-- **HM, (13.1)**, p. 748: `‖f‖₁ = ∫ₐᵇ |f|` is a norm on `C⁰([a, b], ℝ)`: it is nonnegative,
`‖c f‖₁ = |c| ‖f‖₁`, `‖f + g‖₁ ≤ ‖f‖₁ + ‖g‖₁`, and `‖f‖₁ = 0` only for `f = 0` on `[a, b]`. -/
theorem eq_13_1_norm {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (c : ℝ) :
    0 ≤ fsL1Norm a b f ∧ fsL1Norm a b (fun x => c * f x) = |c| * fsL1Norm a b f ∧
      fsL1Norm a b (fun x => f x + g x) ≤ fsL1Norm a b f + fsL1Norm a b g ∧
      (fsL1Norm a b f = 0 → ∀ x ∈ Set.Icc a b, f x = 0) := by
  have hfa : ContinuousOn (fun x => |f x|) (Set.Icc a b) := hf.abs
  have hga : ContinuousOn (fun x => |g x|) (Set.Icc a b) := hg.abs
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hab.le (fun x _ => abs_nonneg _)
  · unfold fsL1Norm
    simp_rw [abs_mul]
    exact intervalIntegral.integral_const_mul _ _
  · unfold fsL1Norm
    rw [← intervalIntegral.integral_add (hfa.intervalIntegrable_of_Icc hab.le)
      (hga.intervalIntegrable_of_Icc hab.le)]
    exact intervalIntegral.integral_mono_on hab.le
      ((hf.add hg).abs.intervalIntegrable_of_Icc hab.le)
      ((hfa.add hga).intervalIntegrable_of_Icc hab.le) (fun x _ => abs_add_le _ _)
  · intro h0 x hx
    exact abs_eq_zero.mp (fs_eq_zero_of_integral_eq_zero hab hfa (fun _ _ => abs_nonneg _) h0 x hx)

/-- **HM, (13.2)**, p. 749: the sup norm of `f ∈ C([a, b], ℝ)` is a maximum: some `x̄ ∈ [a, b]`
has `‖f‖∞ = |f(x̄)|`, and `|f(x)| ≤ ‖f‖∞` for every `x`. -/
theorem eq_13_2 {a b : ℝ} (hab : a ≤ b) (f : C(Set.Icc a b, ℝ)) :
    ∃ x₀, ‖f‖ = |f x₀| ∧ ∀ x, |f x| ≤ ‖f‖ := by
  have hne : (Set.univ : Set (Set.Icc a b)).Nonempty := ⟨⟨a, le_rfl, hab⟩, trivial⟩
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn hne
    (continuous_abs.comp f.continuous).continuousOn
  refine ⟨x₀, le_antisymm ?_ ?_, fun x => f.norm_coe_le_norm x⟩
  · exact (ContinuousMap.norm_le f (abs_nonneg _)).mpr (fun x => hx₀ (Set.mem_univ x))
  · exact f.norm_coe_le_norm x₀

/-- **HM, p. 749**: `fₙ → f` uniformly (for every `ε > 0` there is `N` with `‖fₙ − f‖∞ < ε` for
`n > N`) exactly when `fₙ` converges to `f` uniformly on `[a, b]`. -/
theorem eq_13_2_uniform {a b : ℝ} (F : ℕ → C(Set.Icc a b, ℝ)) (f : C(Set.Icc a b, ℝ)) :
    (∀ ε > 0, ∃ N, ∀ n > N, ‖F n - f‖ < ε) ↔
      TendstoUniformly (fun n x => F n x) f Filter.atTop := by
  rw [← ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendsto_atTop]
  simp only [dist_eq_norm]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N + 1, fun n hn => hN n (by omega)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => hN n hn.le⟩

/-- **HM, (13.3)**, p. 749: a continuous function on `[a, b]` is square integrable. -/
theorem eq_13_3 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable (fun x => |f x| ^ 2) volume a b :=
  (hf.abs.pow 2).intervalIntegrable_of_Icc hab

/-- The expansion `∫(f + t g)² = ∫f² + 2t⟨f, g⟩ + t²∫g²` for continuous `f`, `g`. -/
theorem fs_integral_add_smul_sq {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) (t : ℝ) :
    ∫ x in a..b, (f x + t * g x) ^ 2 =
      (∫ x in a..b, f x ^ 2) + 2 * t * fsInner a b f g + t ^ 2 * ∫ x in a..b, g x ^ 2 := by
  have e : (fun x => (f x + t * g x) ^ 2) =
      fun x => (f x ^ 2 + (2 * t) * (f x * g x)) + t ^ 2 * g x ^ 2 := by
    funext x; ring
  have i1 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable (fun x => 2 * t * (f x * g x)) volume a b :=
    ((hf.mul hg).intervalIntegrable_of_Icc hab).const_mul (2 * t)
  have i3 : IntervalIntegrable (fun x => t ^ 2 * g x ^ 2) volume a b :=
    ((hg.pow 2).intervalIntegrable_of_Icc hab).const_mul (t ^ 2)
  rw [e, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- **Cauchy–Schwarz** for the inner product of HM p. 749:
`⟨f, g⟩² ≤ (∫ₐᵇ f²)(∫ₐᵇ g²)` for continuous `f`, `g`. -/
theorem fs_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    fsInner a b f g ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x in a..b, g x ^ 2) * (t * t) + 2 * fsInner a b f g * t +
      ∫ x in a..b, f x ^ 2 := by
    intro t
    have := fs_integral_add_smul_sq hab hf hg t
    have hnn : 0 ≤ ∫ x in a..b, (f x + t * g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    nlinarith
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

/-- **HM, (13.4)**, p. 749 (corrected), the triangle inequality `‖f + g‖₂ ≤ ‖f‖₂ + ‖g‖₂`. -/
theorem fs_l2_triangle {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    fsL2Norm a b (fun x => f x + g x) ≤ fsL2Norm a b f + fsL2Norm a b g := by
  set A := ∫ x in a..b, f x ^ 2 with hA
  set B := ∫ x in a..b, g x ^ 2 with hB
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hexp := fs_integral_add_smul_sq hab hf hg 1
  simp only [one_mul, one_pow, mul_one] at hexp
  have hcs := fs_cauchy_schwarz hab hf hg
  have hsa := Real.sq_sqrt hA0
  have hsb := Real.sq_sqrt hB0
  have hsa0 := Real.sqrt_nonneg A
  have hsb0 := Real.sqrt_nonneg B
  have hinner : fsInner a b f g ≤ Real.sqrt A * Real.sqrt B := by
    have : fsInner a b f g ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      rw [mul_pow, hsa, hsb]; exact hcs
    exact abs_le_of_sq_le_sq' this (mul_nonneg hsa0 hsb0) |>.2
  unfold fsL2Norm
  rw [hexp, ← hA, ← hB]
  calc Real.sqrt (A + 2 * fsInner a b f g + B)
      ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := by
        apply Real.sqrt_le_sqrt; nlinarith
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (add_nonneg hsa0 hsb0)

/-- **HM, (13.4)**, p. 749 (corrected): `‖f‖₂ = √(∫ₐᵇ f²)` is nonnegative, absolutely homogeneous
and definite on `C⁰([a, b], ℝ)` (subadditivity is `fs_l2_triangle`). -/
theorem eq_13_4_norm {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (c : ℝ) : 0 ≤ fsL2Norm a b f ∧ fsL2Norm a b (fun x => c * f x) = |c| * fsL2Norm a b f ∧
      (fsL2Norm a b f = 0 → ∀ x ∈ Set.Icc a b, f x = 0) := by
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · unfold fsL2Norm
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  · intro h0 x hx
    have hi : ∫ x in a..b, f x ^ 2 = 0 := by
      have hnn : 0 ≤ ∫ x in a..b, f x ^ 2 :=
        intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
      unfold fsL2Norm at h0
      rwa [Real.sqrt_eq_zero hnn] at h0
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (fs_eq_zero_of_integral_eq_zero hab (hf.pow 2) (fun _ _ => sq_nonneg _) hi x hx)

/-- **HM, (13.4)**, p. 749, as printed, is not a norm of `f`: on `[0, 1]` with `f = 1`, the printed
expression `√(∫ f g)` is `1` for `g = 1` and `0` for `g = 0`; with `g = f` it is the corrected
norm `√(∫ f²)`. -/
theorem eq_13_4_printed_counterexample :
    fsPrintedL2 0 1 (fun _ => 1) (fun _ => 1) = 1 ∧ fsPrintedL2 0 1 (fun _ => 1) (fun _ => 0) = 0 ∧
      ∀ a b (f : ℝ → ℝ), fsPrintedL2 a b f f = fsL2Norm a b f := by
  refine ⟨by simp [fsPrintedL2], by simp [fsPrintedL2], fun a b f => ?_⟩
  simp [fsPrintedL2, fsL2Norm, sq]

end HM.FunctionApproximation
