import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Sort
import NumericalMethods.NIRunge
import Mathlib.Analysis.Convex.Slope
import NumericalMethods.NISplines
import NumericalMethods.NICubicSpline
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import NumericalMethods.NIInterpolation
import NumericalMethods.NIHermite
import NumericalMethods.NIChebyshev
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Taylor's theorem

HM, §13.3, pp. 749–752.

* **Theorem 13.3.1** (`theorem_13_3_1`): the one-variable Lagrange form
  `f(x̄ + h) = ∑_{i ≤ k} f⁽ⁱ⁾(x̄) hⁱ/i! + f⁽ᵏ⁺¹⁾(ξ) hᵏ⁺¹/(k + 1)!` with `ξ` strictly between `x̄`
  and `x̄ + h`, for `f` of class `Cᵏ⁺¹` on an open set containing the segment.
* **Theorem 13.3.2** (`taylor_line`, `theorem_13_3_2`): the `n`-variable version
  `f(x + h) = ∑_{j ≤ k} Dʲf(x)(h, …, h)/j! + Dᵏ⁺¹f(x + λh)(h, …, h)/(k + 1)!` with `λ ∈ (0, 1)`,
  in any normed space, and on `ℝⁿ` in the book's form with the sums over `i₁, …, iⱼ` of
  `∂ʲf/∂x_{i₁}⋯∂x_{iⱼ} · h_{i₁}⋯h_{iⱼ}` (`taylor_multilinear_expand`).
* (13.5)–(13.6): the Hessian form `D²f(x)(h, h) = hᵀH(x)h` (`eq_13_5`) and the quadratic
  approximation with error `o(‖h‖²)` (`eq_13_6`); (13.7): the linear approximation with error
  `o(‖h‖)` (`eq_13_7`); (13.9)–(13.10): the Jacobian matrix, its entries `∂fⁱ/∂xⱼ` and the linear
  approximation of a map `ℝⁿ → ℝᵐ` (`eq_13_10_entry`, `eq_13_9`).

Departures. Theorem 13.3.1 prints the last term of the polynomial as `f⁽ⁿ⁾(x̄)hᵏ/k!`; it is
`f⁽ᵏ⁾(x̄)hᵏ/k!`. The book's `λ ∈ [0, 1]` is sharpened to `λ ∈ (0, 1)`. Both theorems assume `f` of
class `Cᵏ⁺¹` on an open set containing the closed segment `[x, x + h]`, as the book's setting `U`
open provides. The partial derivative `∂ʲf/∂x_{i₁}⋯∂x_{iⱼ}(x)` is read as the `j`-th Fréchet
derivative applied to the unit vectors `e_{i₁}, …, e_{iⱼ}`.
-/

namespace HM.FunctionApproximation

open Finset Nat Filter Topology Asymptotics

/-- **Theorem 13.3.1** (HM, p. 750): if `f` is `k + 1` times continuously differentiable on an
open set containing the segment from `x̄` to `x̄ + h`, `h ≠ 0`, then for some `ξ` strictly between
`x̄` and `x̄ + h`,
`f(x̄ + h) = ∑_{i=0}^{k} f⁽ⁱ⁾(x̄) hⁱ/i! + f⁽ᵏ⁺¹⁾(ξ) hᵏ⁺¹/(k + 1)!`. -/
theorem theorem_13_3_1 {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {k : ℕ}
    (hf : ContDiffOn ℝ (k + 1) f U) {x h : ℝ} (hh : h ≠ 0) (hseg : Set.uIcc x (x + h) ⊆ U) :
    ∃ ξ ∈ Set.uIoo x (x + h), f (x + h) =
      (∑ i ∈ range (k + 1), iteratedDeriv i f x * h ^ i / i !) +
        iteratedDeriv (k + 1) f ξ * h ^ (k + 1) / (k + 1)! := by
  have hne : x ≠ x + h := by intro e; apply hh; linarith
  obtain ⟨ξ, hξ, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hseg)
  refine ⟨ξ, hξ, ?_⟩
  rw [taylor_within_apply] at hT
  have hxU : x ∈ U := hseg Set.left_mem_uIcc
  have key : ∑ i ∈ range (k + 1), ((i ! : ℝ)⁻¹ * (x + h - x) ^ i) •
      iteratedDerivWithin i f (Set.uIcc x (x + h)) x =
      ∑ i ∈ range (k + 1), iteratedDeriv i f x * h ^ i / i ! := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hik : i ≤ k + 1 := by simp only [Finset.mem_range] at hi; omega
    have hcd : ContDiffAt ℝ i f x :=
      (hf.contDiffAt (hU.mem_nhds hxU)).of_le (by exact_mod_cast hik)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hcd Set.left_mem_uIcc,
      smul_eq_mul, add_sub_cancel_left]
    ring
  rw [key, add_sub_cancel_left] at hT
  linarith

/-- The `j`-th derivative of `t ↦ f(x + t h)` on the open set where `x + t h ∈ U` is
`Dʲf(x + t h)(h, …, h)`. -/
theorem taylor_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) {k : ℕ} (hf : ContDiffOn ℝ k f U) (x h : E)
    {t : ℝ} (ht : x + t • h ∈ U) {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (fun s : ℝ => f (x + s • h)) t =
      iteratedFDeriv ℝ j f (x + t • h) (fun _ => h) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight h with hL
  have hLt : ∀ s, L s = s • h := fun s => rfl
  set V : Set E := {z | x + z ∈ U} with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  set g₀ : E → ℝ := fun z => f (x + z) with hg0
  have hg0c : ContDiffOn ℝ k g₀ V :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hT : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have htT : t ∈ L ⁻¹' V := by change x + L t ∈ U; rw [hLt]; exact ht
  have hcomp : (fun s : ℝ => f (x + s • h)) = g₀ ∘ L := by funext s; simp [hg0, hLt]
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ← iteratedFDerivWithin_of_isOpen j hT htT,
    L.iteratedFDerivWithin_comp_right hg0c hVo.uniqueDiffOn hT.uniqueDiffOn htT
      (by exact_mod_cast hj),
    iteratedFDerivWithin_of_isOpen j hVo htT, hg0, iteratedFDeriv_comp_add_left]
  simp [hLt]

/-- **Theorem 13.3.2** (HM, p. 750), coordinate-free: if `f : E → ℝ` is `k + 1` times continuously
differentiable on an open `U` containing `x + t h` for all `t ∈ [0, 1]`, then for some
`λ ∈ (0, 1)`, `f(x + h) = ∑_{j ≤ k} Dʲf(x)(h, …, h)/j! + Dᵏ⁺¹f(x + λh)(h, …, h)/(k + 1)!`. -/
theorem taylor_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) {k : ℕ} (hf : ContDiffOn ℝ (k + 1) f U) (x h : E)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, f (x + h) =
      (∑ j ∈ range (k + 1), iteratedFDeriv ℝ j f x (fun _ => h) / j !) +
        iteratedFDeriv ℝ (k + 1) f (x + lam • h) (fun _ => h) / (k + 1)! := by
  set g : ℝ → ℝ := fun s => f (x + s • h) with hg
  set T : Set ℝ := {s | x + s • h ∈ U} with hTdef
  have hTo : IsOpen T :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hgc : ContDiffOn ℝ (k + 1) g T :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun s hs => hs)
  have hseg' : Set.uIcc (0 : ℝ) (0 + 1) ⊆ T := by
    rw [zero_add, Set.uIcc_of_le zero_le_one]; exact fun s hs => hseg s hs
  obtain ⟨lam, hlam, heq⟩ := theorem_13_3_1 hTo hgc one_ne_zero hseg'
  rw [zero_add, Set.uIoo_of_le zero_le_one] at hlam
  refine ⟨lam, hlam, ?_⟩
  have hg1 : g (0 + 1) = f (x + h) := by simp [hg]
  rw [hg1] at heq
  rw [heq]
  have hd : ∀ {s : ℝ} (hs : x + s • h ∈ U) {j : ℕ}, j ≤ k + 1 →
      iteratedDeriv j g s = iteratedFDeriv ℝ j f (x + s • h) (fun _ => h) :=
    fun hs _ hj => taylor_iteratedDeriv_line hU hf x h hs hj
  have h0 : x + (0 : ℝ) • h ∈ U := hseg 0 ⟨le_rfl, zero_le_one⟩
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjk : j ≤ k + 1 := by simp only [Finset.mem_range] at hj; omega
    rw [hd h0 hjk]
    simp
  · rw [hd (hseg lam ⟨hlam.1.le, hlam.2.le⟩) le_rfl]
    simp

/-- HM, p. 750, the multi-index form: on `ℝⁿ`, a `j`-linear map applied to `(h, …, h)` is
`∑_{i₁, …, iⱼ} h_{i₁}⋯h_{iⱼ} · M(e_{i₁}, …, e_{iⱼ})`. -/
theorem taylor_multilinear_expand {n j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin n → ℝ) ℝ) (h : Fin n → ℝ) :
    M (fun _ => h) = ∑ i : Fin j → Fin n, (∏ l, h (i l)) * M (fun l => Pi.single (i l) 1) := by
  have hh : h = ∑ a, h a • (Pi.single a 1 : Fin n → ℝ) := by
    funext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hh]
  rw [M.map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [M.map_smul_univ, smul_eq_mul]

/-- The partial derivative `∂ʲf(x)/∂x_{i₁}⋯∂x_{iⱼ}` of HM p. 750, the `j`-th derivative of `f`
at `x` applied to the unit vectors `e_{i₁}, …, e_{iⱼ}`. -/
noncomputable def taylorPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : ℕ) (x : Fin n → ℝ)
    (i : Fin j → Fin n) : ℝ :=
  iteratedFDeriv ℝ j f x (fun l => Pi.single (i l) 1)

/-- **Theorem 13.3.2** (HM, p. 750), in the book's form on `ℝⁿ`: for `f` of class `Cᵏ⁺¹` on an
open `X` containing the segment from `x` to `x + h` there is `λ ∈ (0, 1)` with
`f(x + h) = ∑_{j ≤ k} (1/j!) ∑_{i₁…iⱼ} ∂ʲf(x)/∂x_{i₁}⋯∂x_{iⱼ} h_{i₁}⋯h_{iⱼ}`
`+ (1/(k + 1)!) ∑_{i₁…i_{k+1}} ∂ᵏ⁺¹f(x + λh)/∂x_{i₁}⋯∂x_{i_{k+1}} h_{i₁}⋯h_{i_{k+1}}`. -/
theorem theorem_13_3_2 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {X : Set (Fin n → ℝ)} (hX : IsOpen X)
    {k : ℕ} (hf : ContDiffOn ℝ (k + 1) f X) (x h : Fin n → ℝ)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ X) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1, f (x + h) =
      (∑ j ∈ range (k + 1), (1 / (j ! : ℝ)) *
        ∑ i : Fin j → Fin n, taylorPartial f j x i * ∏ l, h (i l)) +
      (1 / ((k + 1)! : ℝ)) * ∑ i : Fin (k + 1) → Fin n,
        taylorPartial f (k + 1) (x + lam • h) i * ∏ l, h (i l) := by
  obtain ⟨lam, hlam, heq⟩ := taylor_line hX hf x h hseg
  refine ⟨lam, hlam, ?_⟩
  rw [heq, taylor_multilinear_expand]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [taylor_multilinear_expand, div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [taylorPartial, mul_comm]
  · rw [div_eq_mul_one_div, mul_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [taylorPartial, mul_comm]

/-- HM, (13.5), p. 751: with the Hessian `H(x)ᵢⱼ = ∂²f(x)/∂xᵢ∂xⱼ`, the second-order term is the
quadratic form `D²f(x)(h, h) = ∑ᵢ ∑ⱼ hᵢ H(x)ᵢⱼ hⱼ = hᵀH(x)h`. -/
theorem eq_13_5 {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x h : Fin n → ℝ) :
    iteratedFDeriv ℝ 2 f x (fun _ => h) =
      ∑ a, ∑ b, h a * taylorPartial f 2 x ![a, b] * h b := by
  rw [taylor_multilinear_expand, ← Fintype.sum_prod_type',
    ← (piFinTwoEquiv fun _ => Fin n).symm.sum_comp]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hp : ((piFinTwoEquiv fun _ => Fin n).symm p) = ![p.1, p.2] := by
    funext i; fin_cases i <;> rfl
  rw [hp, taylorPartial, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have : (fun l : Fin 2 => (Pi.single (![p.1, p.2] l) (1 : ℝ) : Fin n → ℝ)) =
      fun l => Pi.single (![p.1, p.2] l) 1 := rfl
  rw [this]
  ring

/-- HM, (13.6), p. 751: the quadratic approximation. If `f` is twice continuously differentiable
on an open set containing `x`, the error
`φ(h) = f(x + h) − f(x) − ∇f(x)ᵀh − ½ D²f(x)(h, h)` is `o(‖h‖²)` as `h → 0`. -/
theorem eq_13_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U) :
    (fun h => f (x + h) - f x - fderiv ℝ f x h - iteratedFDeriv ℝ 2 f x (fun _ => h) / 2)
      =o[𝓝 0] fun h => ‖h‖ ^ 2 := by
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 f) x := by
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ 2 f U) U :=
      hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ 2 f) U :=
      h1.congr (fun y hy => (iteratedFDerivWithin_of_isOpen 2 hU hy).symm)
    exact h2.continuousAt (hU.mem_nhds hx)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hev := Metric.continuousAt_iff.mp hcont (2 * c) (by positivity)
  obtain ⟨δ', hδ', hδ'c⟩ := hev
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ δ', lt_min hδ hδ', fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    calc t * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact ht.2
      _ < δ := by rw [one_mul]; exact lt_of_lt_of_le hh (min_le_left _ _)
  have hf2 : ContDiffOn ℝ ((1 : ℕ) + 1) f U := by
    rw [Nat.cast_one, one_add_one_eq_two]; exact hf
  obtain ⟨lam, hlam, heq⟩ := taylor_line hU hf2 x h hseg
  have hs : ∑ j ∈ range (1 + 1), iteratedFDeriv ℝ j f x (fun _ => h) / (j ! : ℝ) =
      f x + fderiv ℝ f x h := by
    simp [Finset.sum_range_succ, iteratedFDeriv_one_apply]
  rw [hs] at heq
  have hR : f (x + h) - f x - fderiv ℝ f x h - iteratedFDeriv ℝ 2 f x (fun _ => h) / 2 =
      (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h) / 2 := by
    rw [heq, show (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h) =
      iteratedFDeriv ℝ 2 f (x + lam • h) (fun _ => h) - iteratedFDeriv ℝ 2 f x (fun _ => h)
      from rfl]
    norm_num
    ring
  have hnn : 0 ≤ ‖h‖ ^ 2 := by positivity
  rw [hR, norm_div, Real.norm_two, Real.norm_of_nonneg hnn]
  have hclose : ‖iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x‖ < 2 * c := by
    rw [← dist_eq_norm]
    apply hδ'c
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam.1]
    calc lam * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hlam.2.le
      _ < δ' := by rw [one_mul]; exact lt_of_lt_of_le hh (min_le_right _ _)
  have hop := (iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x).le_opNorm
    (fun _ => h)
  rw [Fin.prod_const] at hop
  calc ‖(iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x) (fun _ => h)‖ / 2
      ≤ ‖iteratedFDeriv ℝ 2 f (x + lam • h) - iteratedFDeriv ℝ 2 f x‖ * ‖h‖ ^ 2 / 2 := by
        gcongr
    _ ≤ 2 * c * ‖h‖ ^ 2 / 2 := by gcongr
    _ = c * ‖h‖ ^ 2 := by ring

/-- HM, (13.7), p. 751: the linear approximation. If `f` is differentiable at `x`, the error
`φ(h) = f(x + h) − f(x) − ∇f(x)ᵀh` is `o(‖h‖)` as `h → 0`. -/
theorem eq_13_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    (fun h => f (x + h) - f x - fderiv ℝ f x h) =o[𝓝 0] fun h => h :=
  hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt

/-- The Jacobian matrix of HM (13.10), p. 752: the matrix of the derivative of `f : ℝⁿ → ℝᵐ`. -/
noncomputable def jacobian {n m : ℕ} (f : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ f x : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)

/-- HM, (13.10), p. 752: the `(i, j)` entry of the Jacobian is the partial derivative
`∂fⁱ(x)/∂xⱼ`. -/
theorem eq_13_10_entry {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) (j : Fin n) :
    jacobian f x i j = fderiv ℝ (fun y => f y i) x (Pi.single j 1) := by
  have hc := (hasFDerivAt_apply i (f x)).comp x hf.hasFDerivAt
  have hd : fderiv ℝ (fun y => f y i) x =
      (ContinuousLinearMap.proj i).comp (fderiv ℝ f x) := hc.fderiv
  rw [hd, jacobian, LinearMap.toMatrix'_apply]
  simp

/-- HM, (13.9), p. 751: the linear approximation of a map `f : ℝⁿ → ℝᵐ`,
`f(x + h) ≈ f(x) + J(x)h`, with error `o(‖h‖)`. -/
theorem eq_13_9 {n m : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (fun h => f (x + h) - f x - Matrix.mulVec (jacobian f x) h) =o[𝓝 0] fun h => h := by
  have := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
  refine this.congr_left (fun h => ?_)
  rw [jacobian, LinearMap.toMatrix'_mulVec]
  rfl

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The implicit function theorem

HM, §13.4, pp. 752–753. For `g : ℝⁿ × ℝᵐ → ℝᵐ` of class `Cᵖ`, `p ≥ 1`, with `g(x̄, ȳ) = 0` and
invertible partial Jacobian `D_y g(x̄, ȳ)`:

* **Theorem 13.4.1** (`theorem_13_4_1`): there are a ball `B` about `x̄` and a map `f` with
  `f(x̄) = ȳ`, `g(x, f(x)) = 0` on `B`, `f` continuous and `Cᵖ` at every point of `B`, and `f`
  unique: near `(x̄, ȳ)`, `g(x, y) = 0` only for `y = f(x)`.
* **(13.12)** (`eq_13_12`, `eq_13_12_matrix`): `f′(x̄) = −D_y⁻¹ D_x`, as linear maps and as
  matrices (`D_y J = −D_x` and `J = −D_y⁻¹ D_x` for the Jacobian `J` of `f`).

The proofs rest on Mathlib's implicit function theorem (`ContDiffAt.implicitFunction`).

Correction: the theorem prints `D_y(g(x̄, ȳ)) ∈ ℝ^{m×n}`; an invertible matrix is square, and the
text below the theorem has it right: `D_y` is `m × m` (here it is a map `ℝᵐ → ℝᵐ`).
-/

namespace HM.FunctionApproximation

open Filter Topology

/-- **Theorem 13.4.1** (Implicit Function Theorem, HM, p. 752). Let `g : ℝⁿ × ℝᵐ → ℝᵐ` be `p`
times continuously differentiable at `(x̄, ȳ)` (`p ≥ 1`), `g(x̄, ȳ) = 0`, and let `D_y g(x̄, ȳ)` be
invertible. Then there are `r > 0` and `f` with `f(x̄) = ȳ`, `g(x, f(x)) = 0` and `f` of class `Cᵖ`
at every `x` of the ball `B(x̄, r)`, `f` continuous on `B`, and, for some `s > 0`, every zero
`g(x, y) = 0` with `x ∈ B` and `‖y − ȳ‖ < s` has `y = f(x)`. -/
theorem theorem_13_4_1 {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u) (h0 : g u = 0)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    ∃ f : (Fin n → ℝ) → Fin m → ℝ, f u.1 = u.2 ∧ ∃ r > 0,
      (∀ x ∈ Metric.ball u.1 r, g (x, f x) = 0 ∧ ContDiffAt ℝ p f x) ∧
      ContinuousOn f (Metric.ball u.1 r) ∧
      ∃ s > 0, ∀ x ∈ Metric.ball u.1 r, ∀ y ∈ Metric.ball u.2 s, g (x, y) = 0 → y = f x := by
  have pn : (p : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hp
  set f := hg.implicitFunction pn hinv with hf
  have hself : f u.1 = u.2 := hg.implicitFunction_apply_self pn hinv
  have hev1 := hg.eventually_apply_implicitFunction pn hinv
  have hev2 := (hg.contDiffAt_implicitFunction pn hinv).eventually (by simp)
  have hev3 := hg.eventually_apply_eq_iff_implicitFunction pn hinv
  obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
  obtain ⟨r₂, hr₂, h3⟩ := Metric.eventually_nhds_iff_ball.mp hev3
  refine ⟨f, hself, min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, r₂, hr₂, ?_⟩
  · intro x hx
    have := h1 x (Metric.ball_subset_ball (min_le_left _ _) hx)
    exact ⟨by rw [this.1, h0], this.2⟩
  · intro x hx
    exact (h1 x (Metric.ball_subset_ball (min_le_left _ _) hx)).2.continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have hmem : (x, y) ∈ Metric.ball u r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _), Metric.mem_ball.mp hy⟩
    exact ((h3 (x, y) hmem).mp (by rw [hxy, h0])).symm

/-- **HM, (13.12)**, p. 753: the implicit function of Theorem 13.4.1 has derivative
`f′(x̄) = −D_y g(x̄, ȳ)⁻¹ D_x g(x̄, ȳ)`. -/
theorem eq_13_12 {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    HasFDerivAt (hg.implicitFunction (by exact_mod_cast hp) hinv)
      (-(fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ _ _).inverse ∘L
        (fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ _ _)) u.1 :=
  (hg.hasStrictFDerivAt_implicitFunction _ hinv).hasFDerivAt

/-- **HM, (13.12)**, p. 753, in matrix form: with `D_x`, `D_y` the matrices of the partial
derivatives of `g` at `(x̄, ȳ)` and `J` the Jacobian of `f` at `x̄`, differentiating
`g(x, f(x)) = 0` gives `D_y J = −D_x`, hence `J = −D_y⁻¹ D_x`. -/
theorem eq_13_12_matrix {n m p : ℕ} (hp : p ≠ 0)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ} {u : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : ContDiffAt ℝ p g u)
    (hinv : (fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).IsInvertible) :
    let Dx := LinearMap.toMatrix'
      ((fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ))
    let Dy := LinearMap.toMatrix'
      ((fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ))
    let J := LinearMap.toMatrix'
      ((fderiv ℝ (hg.implicitFunction (by exact_mod_cast hp) hinv) u.1 :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ))
    Dy * J = -Dx ∧ J = -(Dy⁻¹ * Dx) := by
  intro Dx Dy J
  have pn : (p : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hp
  set f := hg.implicitFunction pn hinv with hf
  have hself : f u.1 = u.2 := hg.implicitFunction_apply_self pn hinv
  have hfd : HasFDerivAt f (fderiv ℝ f u.1) u.1 :=
    (hg.hasStrictFDerivAt_implicitFunction pn hinv).hasFDerivAt.differentiableAt.hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g u) (u.1, f u.1) := by
    rw [hself]
    exact (hg.differentiableAt pn).hasFDerivAt
  have hcomp := hgd.comp u.1 ((hasFDerivAt_id u.1).prodMk hfd)
  have hzero : HasFDerivAt (fun x => g (x, f x)) (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) u.1 := by
    have hev := hg.eventually_apply_implicitFunction pn hinv
    have hconst : HasFDerivAt (fun _ : Fin n → ℝ => g u)
        (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) u.1 := hasFDerivAt_const _ _
    exact hconst.congr_of_eventuallyEq hev
  have huniq := hcomp.unique hzero
  have hlin : ((fderiv ℝ g u ∘L ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin m → ℝ) →ₗ[ℝ] Fin m → ℝ) ∘ₗ (fderiv ℝ f u.1 : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)) =
      -((fderiv ℝ g u ∘L ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ) :
        (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have hv := congrArg (fun L : (Fin n → ℝ) →L[ℝ] Fin m → ℝ => L v i) huniq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq] at hv
    rw [← (fderiv ℝ g u).comp_inl_add_comp_inr (v, fderiv ℝ f u.1 v)] at hv
    simp only [Pi.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply] at hv
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      LinearMap.neg_apply, Pi.neg_apply, ContinuousLinearMap.coe_comp]
    have h00 : (0 : (Fin n → ℝ) →L[ℝ] Fin m → ℝ) v i = 0 := rfl
    rw [h00] at hv
    linarith
  have h1 : Dy * J = -Dx := by
    simp only [Dy, J, Dx]
    rw [← LinearMap.toMatrix'_comp, hlin, map_neg]
  refine ⟨h1, ?_⟩
  have hdet : IsUnit Dy.det := by
    obtain ⟨e, he⟩ := hinv
    simp only [Dy]
    rw [LinearMap.det_toMatrix', ← he]
    exact LinearEquiv.isUnit_det' e.toLinearEquiv
  calc J = (Dy⁻¹ * Dy) * J := by rw [Matrix.nonsing_inv_mul Dy hdet, Matrix.one_mul]
    _ = Dy⁻¹ * (Dy * J) := by rw [Matrix.mul_assoc]
    _ = -(Dy⁻¹ * Dx) := by rw [h1, Matrix.mul_neg]

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Lagrange interpolation

HM, §13.5, pp. 753–758.

* **Theorem 13.5.1** (Weierstrass, `theorem_13_5_1`): a continuous function on `[a, b]` is the
  uniform limit of a sequence of polynomials.
* (13.14)–(13.15): for distinct nodes the Vandermonde system `X c = y` has the unique solution
  `c = X⁻¹ y` (`eq_13_15`), and the polynomial with these coefficients interpolates
  (`eq_13_14_interpolates`).
* (13.16): the line through `(x₀, y₀)`, `(x₁, y₁)`: its coefficients (`eq_13_16_coeffs`) and the
  Lagrange form `y₀ L₁,₀ + y₁ L₁,₁` (`eq_13_16`); it is monotone for increasing data and concave
  (affine) (`eq_13_16_shape`).
* (13.17)–(13.18): the Lagrange polynomials as products (`eq_13_17`), `L_{n,k}(x_i) = δ_{ik}`
  (`eq_13_17_nodes`), the Lagrange form interpolates and has degree `≤ n` (`eq_13_18`), and it is
  the same polynomial as the Vandermonde solution (`eq_13_18_eq_vandermonde`).
* The interpolation error, HM p. 756 (`lagrange_error`):
  `f(x) − pₙ(x) = f⁽ⁿ⁺¹⁾(ξ)/(n + 1)! · ∏ᵢ (x − xᵢ)` with `ξ ∈ (a, b)`, for any `x ∈ [a, b]` and
  any interpolating polynomial of degree `≤ n`, proved by the generalised Rolle theorem
  (`lagrange_rolle_iter`).
* Runge's phenomenon, p. 756: interpolation on equally spaced nodes need not converge uniformly
  (`lagrange_equispaced_not_convergent`, from Miao's `NumericalMethods`).

Departures. The error formula assumes `f` of class `Cⁿ⁺¹` on `ℝ` (the book: on `[a, b]`) and
`a < b`. The 2 × 2 system printed on p. 754 has `y₁ = c₀ + c₂x₁`; it is `c₀ + c₁x₁`.
-/

namespace HM.FunctionApproximation

open Polynomial Finset Nat

/-- **Theorem 13.5.1** (Weierstrass Approximation Theorem, HM, p. 753): a continuous `f` on
`[a, b]` is uniformly approximated by polynomials: there are polynomials `pₙ` such that for every
`ε > 0` some `N` has `|f(x) − pₙ(x)| < ε` for all `n ≥ N` and `x ∈ [a, b]`. -/
theorem theorem_13_5_1 {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ p : ℕ → ℝ[X], ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |f x - (p n).eval x| < ε := by
  have h : ∀ n : ℕ, ∃ q : ℝ[X], ∀ x ∈ Set.Icc a b, |q.eval x - f x| < 1 / (n + 1) :=
    fun n => exists_polynomial_near_of_continuousOn a b f hf _ (by positivity)
  choose p hp using h
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn x hx => ?_⟩
  rw [abs_sub_comm]
  calc |(p n).eval x - f x| < 1 / (n + 1) := hp n x hx
    _ ≤ 1 / (N + 1) := by gcongr
    _ < ε := hN

/-- HM, (13.14)–(13.15), p. 754: for distinct nodes `x₀, …, xₙ` the Vandermonde system
`X c = y`, `X_{ij} = x_iʲ`, has exactly one solution, `c = X⁻¹ y`. -/
theorem eq_13_15 {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    ∃! c, Matrix.mulVec (Matrix.vandermonde x) c = y ∧
      c = Matrix.mulVec (Matrix.vandermonde x)⁻¹ y := by
  have hdet : IsUnit (Matrix.vandermonde x).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx)
  refine ⟨Matrix.mulVec (Matrix.vandermonde x)⁻¹ y, ⟨?_, rfl⟩, fun c hc => hc.2⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- HM, (13.14), p. 754: the polynomial `pₙ(x) = ∑ⱼ cⱼ xʲ` with coefficients solving `X c = y`
passes through the data: `pₙ(xᵢ) = yᵢ`. -/
theorem eq_13_14_interpolates {n : ℕ} (x c y : Fin (n + 1) → ℝ)
    (hc : Matrix.mulVec (Matrix.vandermonde x) c = y) (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), C (c j) * X ^ (j : ℕ)).eval (x i) = y i := by
  rw [← hc]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Matrix.mulVec, dotProduct,
    Matrix.vandermonde_apply]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- HM, p. 754–755: for `x₀ ≠ x₁` the system `y₀ = c₀ + c₁x₀`, `y₁ = c₀ + c₁x₁` holds exactly
when `c₁ = (y₁ − y₀)/(x₁ − x₀)` and `c₀ = y₀ − c₁x₀`. -/
theorem eq_13_16_coeffs {x₀ x₁ y₀ y₁ : ℝ} (h : x₀ ≠ x₁) (c₀ c₁ : ℝ) :
    (y₀ = c₀ + c₁ * x₀ ∧ y₁ = c₀ + c₁ * x₁) ↔
      (c₁ = (y₁ - y₀) / (x₁ - x₀) ∧ c₀ = y₀ - (y₁ - y₀) / (x₁ - x₀) * x₀) := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  constructor
  · rintro ⟨h0, h1⟩
    have hc1 : c₁ = (y₁ - y₀) / (x₁ - x₀) := by
      rw [eq_div_iff hne]; rw [h0, h1]; ring
    exact ⟨hc1, by rw [← hc1]; linarith⟩
  · rintro ⟨h1, h0⟩
    rw [h0, h1]
    constructor
    · ring
    · field_simp; ring

/-- **HM, (13.16)**, p. 755: the linear interpolant
`f̂(x) = f(x₀) + (f(x₁) − f(x₀))/(x₁ − x₀)·(x − x₀)`
`= y₀ (x₁ − x)/(x₁ − x₀) + y₁ (x − x₀)/(x₁ − x₀)`,
with `L₁,₀(x₀) = L₁,₁(x₁) = 1` and `L₁,₀(x₁) = L₁,₁(x₀) = 0`. -/
theorem eq_13_16 {x₀ x₁ : ℝ} (h : x₀ ≠ x₁) (y₀ y₁ x : ℝ) :
    y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀) =
      y₀ * ((x₁ - x) / (x₁ - x₀)) + y₁ * ((x - x₀) / (x₁ - x₀)) ∧
    (x₁ - x₀) / (x₁ - x₀) = 1 ∧ (x₁ - x₁) / (x₁ - x₀) = 0 ∧ (x₀ - x₀) / (x₁ - x₀) = 0 := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨by field_simp; ring, div_self hne, by simp, by simp⟩

/-- HM, p. 755, shape preservation of (13.16): if `x₀ < x₁` and `y₀ ≤ y₁` (e.g. data of an
increasing `f`), the linear interpolant is monotone; it is affine, hence concave. -/
theorem eq_13_16_shape {x₀ x₁ y₀ y₁ : ℝ} (h : x₀ < x₁) (hy : y₀ ≤ y₁) :
    Monotone (fun x => y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀)) ∧
      ConcaveOn ℝ Set.univ (fun x => y₀ + (y₁ - y₀) / (x₁ - x₀) * (x - x₀)) := by
  have hs : 0 ≤ (y₁ - y₀) / (x₁ - x₀) := div_nonneg (by linarith) (by linarith)
  refine ⟨fun u v huv => by simp only; nlinarith, ?_⟩
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  nlinarith

/-- **HM, (13.17)**, p. 755: the `k`-th Lagrange polynomial evaluates as
`L_{n,k}(x) = ∏_{i ≠ k} (x − xᵢ)/(x_k − xᵢ)`. -/
theorem eq_13_17 {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) (t : ℝ) :
    (Lagrange.basis univ x k).eval t = ∏ i ∈ univ.erase k, (t - x i) / (x k - x i) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [div_eq_inv_mul]

/-- HM, p. 756: for distinct nodes, `L_{n,k}(x_k) = 1` and `L_{n,k}(x_i) = 0` for `i ≠ k`. -/
theorem eq_13_17_nodes {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (k i : Fin (n + 1)) : (Lagrange.basis univ x k).eval (x i) = if i = k then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (hx.injOn) (mem_univ _)
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)

/-- **HM, (13.18)**, p. 756: `pₙ = ∑ₖ L_{n,k} yₖ` passes through the `n + 1` points `(xᵢ, yᵢ)` and
has degree at most `n`. -/
theorem eq_13_18 {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    (∀ i, (∑ k, C (y k) * Lagrange.basis univ x k).eval (x i) = y i) ∧
      (∑ k, C (y k) * Lagrange.basis univ x k).degree < (n + 1 : ℕ) := by
  have he : (∑ k, C (y k) * Lagrange.basis univ x k) = Lagrange.interpolate univ x y := by
    rw [Lagrange.interpolate_apply]
  rw [he]
  refine ⟨fun i => Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ i), ?_⟩
  have := Lagrange.degree_interpolate_lt (s := univ) (r := y) hx.injOn
  simpa using this

/-- HM, p. 756: the monomial form (13.13) with coefficients (13.15) and the Lagrange form (13.18)
are the same polynomial. -/
theorem eq_13_18_eq_vandermonde {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x)
    (y : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), C (Matrix.mulVec (Matrix.vandermonde x)⁻¹ y j) * X ^ (j : ℕ)) =
      ∑ k, C (y k) * Lagrange.basis univ x k := by
  rw [show (∑ k, C (y k) * Lagrange.basis univ x k) = Lagrange.interpolate univ x y by
    rw [Lagrange.interpolate_apply]]
  apply Lagrange.eq_interpolate_of_eval_eq _ hx.injOn
  · rw [Finset.card_univ, Fintype.card_fin]; exact degree_sum_fin_lt _
  · intro i _
    obtain ⟨c, ⟨hc1, hc2⟩, -⟩ := eq_13_15 hx y
    subst hc2
    exact eq_13_14_interpolates x _ y hc1 i

/-- The iterated derivatives of a polynomial function are those of the polynomial. -/
theorem lagrange_iteratedDeriv_eval (q : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun x => q.eval x) = fun x => (derivative^[k] q).eval x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show deriv (fun x => q.eval x) = fun x => q.derivative.eval x from
      funext fun x => q.deriv, ih, Function.iterate_succ_apply]

/-- Polynomial functions are smooth. -/
theorem lagrange_contDiff_eval (q : ℝ[X]) (k : ℕ) : ContDiff ℝ k (fun x => q.eval x) := by
  simpa using q.contDiff_aeval (𝕜 := ℝ) k

/-- The `(n + 1)`-th derivative of the node polynomial `∏ᵢ (X − xᵢ)` (`n + 1` factors) is the
constant `(n + 1)!`. -/
theorem lagrange_nodePoly_iterate {n : ℕ} (x : Fin (n + 1) → ℝ) :
    derivative^[n + 1] (∏ i, (X - C (x i))) = C ((n + 1)! : ℝ) := by
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hm : ω.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))
  have hd : ω.natDegree = n + 1 := by
    rw [hω, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
    simp
  have hq : (derivative^[n + 1] ω).natDegree ≤ 0 := by
    have := natDegree_iterate_derivative ω (n + 1)
    omega
  rw [eq_C_of_natDegree_le_zero hq, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hd, hm.coeff_natDegree, nsmul_eq_mul, mul_one]

/-- The generalised Rolle theorem: if `G` is `Cᵐ⁺¹` and vanishes at `m + 2` increasing points
`z₀ < ⋯ < z_{m+1}`, then `G⁽ᵐ⁺¹⁾` vanishes at some `ξ ∈ (z₀, z_{m+1})`. -/
theorem lagrange_rolle_iter : ∀ (m : ℕ) {G : ℝ → ℝ}, ContDiff ℝ (m + 1) G →
    ∀ z : Fin (m + 2) → ℝ, StrictMono z → (∀ i, G (z i) = 0) →
      ∃ ξ ∈ Set.Ioo (z 0) (z (Fin.last (m + 1))), iteratedDeriv (m + 1) G ξ = 0 := by
  intro m
  induction m with
  | zero =>
    intro G hG z hz hzero
    have hlt : z 0 < z (Fin.last 1) := hz (by decide)
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hlt hG.continuous.continuousOn
      (by rw [hzero, hzero])
    exact ⟨c, hc, by rw [iteratedDeriv_one]; exact hd⟩
  | succ m ih =>
    intro G hG z hz hzero
    have hdiff : Differentiable ℝ G := hG.differentiable (by simp)
    have hG' : ContDiff ℝ (m + 1) (deriv G) := by
      have h2 : ContDiff ℝ ((m + 1 : ℕ) + 1) G := by exact_mod_cast hG
      exact_mod_cast (contDiff_succ_iff_deriv.mp h2).2.2
    have hroll : ∀ i : Fin (m + 2), ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv G c = 0 :=
      fun i => exists_deriv_eq_zero (hz Fin.castSucc_lt_succ) hdiff.continuous.continuousOn
        (by rw [hzero, hzero])
    choose w hw hw0 using hroll
    have hwmono : StrictMono w := by
      refine Fin.strictMono_iff_lt_succ.mpr (fun i => ?_)
      have h1 := (hw i.castSucc).2
      have h2 := (hw i.succ).1
      rw [Fin.succ_castSucc] at h1
      exact h1.trans h2
    obtain ⟨ξ, hξ, hξ0⟩ := ih hG' w hwmono hw0
    refine ⟨ξ, ⟨?_, ?_⟩, ?_⟩
    · have := (hw 0).1
      simp only [Fin.castSucc_zero] at this
      exact this.trans hξ.1
    · have := (hw (Fin.last (m + 1))).2
      simp only [Fin.succ_last] at this
      exact hξ.2.trans this
    · rw [iteratedDeriv_succ']; exact hξ0

/-- **HM, p. 756**, the interpolation error. Let `f` be `n + 1` times continuously differentiable,
`a < b`, `x₀, …, xₙ ∈ [a, b]` distinct, and `p` a polynomial of degree `≤ n` with `p(xᵢ) = f(xᵢ)`.
Then for every `x ∈ [a, b]` there is `ξ ∈ (a, b)` with
`f(x) − p(x) = f⁽ⁿ⁺¹⁾(ξ)/(n + 1)! · ∏ᵢ (x − xᵢ)`. -/
theorem lagrange_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {a b : ℝ} (hab : a < b)
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) (hxab : ∀ i, x i ∈ Set.Icc a b)
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (hpi : ∀ i, p.eval (x i) = f (x i)) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ∃ ξ ∈ Set.Ioo a b, f t - p.eval t = iteratedDeriv (n + 1) f ξ / (n + 1)! * ∏ i, (t - x i) := by
  set ω : ℝ[X] := ∏ i, (X - C (x i)) with hω
  have hωe : ∀ s, ω.eval s = ∏ i, (s - x i) := fun s => by simp [hω, eval_prod]
  by_cases htn : ∃ i, t = x i
  · obtain ⟨i, rfl⟩ := htn
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hpi, sub_self, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), mul_zero]
  push Not at htn
  have hω0 : ω.eval t ≠ 0 := by
    rw [hωe]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (htn i))
  set c := (f t - p.eval t) / ω.eval t with hc
  set G : ℝ → ℝ := fun s => (f s - p.eval s) - c * ω.eval s with hG
  set S : Finset ℝ := insert t (univ.image x) with hS
  have hcard : S.card = n + 2 := by
    rw [hS, card_insert_of_notMem, card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    simp only [mem_image, mem_univ, true_and, not_exists]
    exact fun i h => htn i h.symm
  set z := S.orderEmbOfFin hcard with hz
  have hzS : ∀ i, z i ∈ S := fun i => S.orderEmbOfFin_mem hcard i
  have hSab : ∀ s ∈ S, s ∈ Set.Icc a b := by
    intro s hs
    rw [hS, mem_insert, mem_image] at hs
    rcases hs with rfl | ⟨i, -, rfl⟩
    · exact ht
    · exact hxab i
  have hzero : ∀ i, G (z i) = 0 := by
    intro i
    have := hzS i
    rw [hS, mem_insert, mem_image] at this
    rcases this with h | ⟨j, -, h⟩
    · rw [hG]; simp only; rw [h, hc]; field_simp; ring
    · rw [hG]; simp only
      rw [← h, hpi, hωe, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)]
      ring
  have hGc : ContDiff ℝ (n + 1) G :=
    (hf.sub (lagrange_contDiff_eval p (n + 1))).sub
      (contDiff_const.mul (lagrange_contDiff_eval ω (n + 1)))
  obtain ⟨ξ, hξ, hξ0⟩ := lagrange_rolle_iter n hGc z z.strictMono hzero
  refine ⟨ξ, ⟨lt_of_le_of_lt (hSab _ (hzS 0)).1 hξ.1,
    lt_of_lt_of_le hξ.2 (hSab _ (hzS _)).2⟩, ?_⟩
  have hfA : ContDiffAt ℝ (n + 1 : ℕ) f ξ := by exact_mod_cast hf.contDiffAt
  have hpA : ContDiffAt ℝ (n + 1 : ℕ) (fun s => p.eval s) ξ :=
    (lagrange_contDiff_eval p (n + 1)).contDiffAt
  have hωA : ContDiffAt ℝ (n + 1 : ℕ) (fun s => c * ω.eval s) ξ :=
    (contDiff_const.mul (lagrange_contDiff_eval ω (n + 1))).contDiffAt
  have hdG : iteratedDeriv (n + 1) G ξ =
      iteratedDeriv (n + 1) f ξ - c * (n + 1)! := by
    rw [hG, iteratedDeriv_fun_sub (hfA.sub hpA) hωA, iteratedDeriv_fun_sub hfA hpA,
      iteratedDeriv_const_mul_field, lagrange_iteratedDeriv_eval, lagrange_iteratedDeriv_eval,
      iterate_derivative_eq_zero (by omega), hω, lagrange_nodePoly_iterate]
    simp
  rw [hdG] at hξ0
  have hcv : c = iteratedDeriv (n + 1) f ξ / (n + 1)! := by
    rw [eq_div_iff (by positivity)]; linarith
  rw [← hcv, ← hωe, hc]
  field_simp

/-- HM, p. 756 (Runge's phenomenon): interpolation at equally spaced nodes need not converge;
some continuous `f` on `[−1, 1]` is not the uniform limit of its interpolants at the nodes
`xₖ = −1 + 2k/N`. -/
theorem lagrange_equispaced_not_convergent :
    ∃ f : C(Set.Icc (-1 : ℝ) 1, ℝ), ¬ Filter.Tendsto
      (fun n : ℕ => Miao.NumericalMethods.ni_uniformInterp (n + 1) f) Filter.atTop (nhds f) :=
  Miao.NumericalMethods.ni_uniform_interp_not_convergent

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Spline interpolation

HM, §13.6, pp. 758–762. Nodes `x₀ < x₁ < ⋯ < xₙ`, data `yᵢ`, steps `hᵢ = xᵢ₊₁ − xᵢ`, slopes
`sᵢ = (yᵢ₊₁ − yᵢ)/hᵢ`.

* **Linear splines** (§13.6.1): with `pᵢ(x) = aᵢ + bᵢ(x − xᵢ)`, interpolation at both ends of
  every piece holds exactly when `aᵢ = yᵢ` and `bᵢ = sᵢ` (`spline_linear_coeffs`); the spline is
  continuous and interpolates (`spline_linear_interp`); it preserves monotonicity
  (`spline_linear_monotone`) and convexity (`spline_linear_convex`), and the data of a convex `f`
  have nondecreasing slopes (`spline_slopes_of_convex`).
* **Quadratic splines**: the `3n − 1` conditions on `3n` coefficients (`spline_quadratic_count`)
  leave exactly one free parameter: for every initial slope `b₀ = β` there is exactly one
  quadratic spline (`spline_quadratic_iff`); a slope prescribed at `xₙ` instead also fixes it
  (`spline_quadratic_end_slope`), but slopes at both ends are in general inconsistent
  (`spline_quadratic_both_ends`).
* **Cubic splines** (§13.6.2): `4n − 2` conditions on `4n` coefficients
  (`spline_cubic_count`); in the local form the conditions reduce to the tridiagonal system in
  the `cᵢ` (`spline_cubic_tridiagonal`); existence and uniqueness of the clamped, secant Hermite,
  natural and not-a-knot splines (`spline_cubic_clamped`, `spline_cubic_secant_hermite`,
  `spline_cubic_natural`, `spline_cubic_notAKnot`), the last needing `n ≥ 3`
  (`spline_cubic_notAKnot_two`). The cubic results reuse Miao's `NumericalMethods` (pieces
  written in powers of `x` rather than `x − xᵢ`, which spans the same functions).

Corrections. (1) §13.6.1 states the linear-spline conditions as interpolation at `xᵢ`,
`i = 0, …, n − 1`, and agreement at the `n − 1` interior nodes: `2n − 1` conditions on `2n`
coefficients, which leave the last slope `b_{n−1}` free (`spline_linear_printed_counterexample`).
The missing condition is `p_{n−1}(xₙ) = yₙ`; with it the coefficients are the printed ones. The
coefficient formulas are stated "for `i = 0, 1, …, n`"; they hold for `i = 0, …, n − 1`.
(2) §13.6.2 indexes the pieces `p₀, …, p_{n−1}` but writes the end conditions with `p₁` and
`pₙ` (pieces counted from one).
-/

namespace HM.FunctionApproximation

open Finset Miao.NumericalMethods

/-- HM, §13.6.1, p. 759, the linear-spline conditions as printed: `pᵢ(xᵢ) = yᵢ` for
`i = 0, …, n − 1` and `pᵢ(xᵢ₊₁) = pᵢ₊₁(xᵢ₊₁)` at the `n − 1` interior nodes. -/
def splineLinPrinted (n : ℕ) (x y a b : ℕ → ℝ) : Prop :=
  (∀ i < n, a i = y i) ∧ ∀ i, i + 1 < n → a i + b i * (x (i + 1) - x i) = a (i + 1)

/-- HM, §13.6.1, p. 759, the conditions with the missing one, `p_{n−1}(xₙ) = yₙ`. -/
def splineLinCorrected (n : ℕ) (x y a b : ℕ → ℝ) : Prop :=
  splineLinPrinted n x y a b ∧ (0 < n → a (n - 1) + b (n - 1) * (x n - x (n - 1)) = y n)

/-- **HM, p. 759** (corrected): the conditions determine the linear spline:
`aᵢ = yᵢ` and `bᵢ = (yᵢ₊₁ − yᵢ)/(xᵢ₊₁ − xᵢ)` for `i = 0, …, n − 1`. -/
theorem spline_linear_coeffs {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) (y a b : ℕ → ℝ) :
    splineLinCorrected n x y a b ↔ ∀ i < n, a i = y i ∧ b i = ni_slope x y i := by
  have hh : ∀ i, x (i + 1) - x i ≠ 0 := fun i => (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
  have key : ∀ i, a i = y i → (a i + b i * (x (i + 1) - x i) = y (i + 1) ↔
      b i = ni_slope x y i) := by
    intro i hai
    rw [ni_slope, eq_div_iff (hh i), hai]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨ha, hc⟩, hend⟩ i hi
    refine ⟨ha i hi, (key i (ha i hi)).mp ?_⟩
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
    · rw [hc i h, ha (i + 1) h]
    · have hi' : i = n - 1 := by omega
      subst hi'
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact hend (by omega)
  · intro h
    refine ⟨⟨fun i hi => (h i hi).1, fun i hi => ?_⟩, fun hn => ?_⟩
    · rw [(key i (h i (by omega)).1).mpr (h i (by omega)).2, (h (i + 1) hi).1]
    · have := (key (n - 1) (h (n - 1) (by omega)).1).mpr (h (n - 1) (by omega)).2
      rwa [Nat.sub_add_cancel hn] at this

/-- **HM, p. 759** (correction): the printed conditions do not determine the linear spline. With
one piece on `[0, 1]` and zero data, `p₀ = 0` and `p₀(x) = x` both satisfy them. -/
theorem spline_linear_printed_counterexample :
    splineLinPrinted 1 (fun i => i) (fun _ => 0) (fun _ => 0) (fun _ => 0) ∧
      splineLinPrinted 1 (fun i => i) (fun _ => 0) (fun _ => 0) (fun _ => 1) ∧
      (fun _ : ℕ => (0 : ℝ)) ≠ fun _ => 1 := by
  refine ⟨⟨fun _ _ => rfl, fun i hi => by omega⟩, ⟨fun _ _ => rfl, fun i hi => by omega⟩, ?_⟩
  intro h
  have := congrFun h 0
  norm_num at this

/-- HM, p. 759–760: the linear spline is continuous, interpolates, and on `[xᵢ, xᵢ₊₁]` equals
`aᵢ + bᵢ(x − xᵢ)` with `aᵢ = yᵢ`, `bᵢ = sᵢ`. -/
theorem spline_linear_interp {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ) :
    Continuous (ni_linSpline n x y) ∧ (∀ i ≤ n, ni_linSpline n x y (x i) = y i) ∧
      ∀ i < n, ∀ t ∈ Set.Icc (x i) (x (i + 1)),
        ni_linSpline n x y t = y i + ni_slope x y i * (t - x i) := by
  refine ⟨by unfold ni_linSpline; fun_prop, (ni_linear_spline_exists hn hx y).2,
    fun i hi t ht => ni_linSpline_piece hx y hi ht⟩

/-- **HM, p. 760**: linear splines preserve monotonicity: increasing data give an increasing
spline. -/
theorem spline_linear_monotone {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) {y : ℕ → ℝ}
    (hy : ∀ i < n, y i ≤ y (i + 1)) : Monotone (ni_linSpline n x y) := by
  intro u v huv
  unfold ni_linSpline
  gcongr with i hi
  · have hi' := Finset.mem_range.mp hi
    exact div_nonneg (by linarith [hy i hi']) (by linarith [hx (Nat.lt_succ_self i)])

/-- The clamp `max(xᵢ, min(t, xᵢ₊₁)) − xᵢ` is `(t − xᵢ)⁺ − (t − xᵢ₊₁)⁺`. -/
theorem spline_clamp_eq {u v t : ℝ} (huv : u ≤ v) :
    max u (min t v) - u = max (t - u) 0 - max (t - v) 0 := by
  rcases le_total t u with h | h <;> rcases le_total t v with h' | h' <;>
    simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Abel summation for the clamps:
`∑ᵢ sᵢ (Pᵢ − Pᵢ₊₁) = s₀P₀ + ∑_{1 ≤ i < n} (sᵢ − sᵢ₋₁)Pᵢ − s_{n−1}Pₙ`. -/
theorem spline_abel (s P : ℕ → ℝ) : ∀ n, 0 < n →
    ∑ i ∈ range n, s i * (P i - P (i + 1)) =
      s 0 * P 0 + (∑ i ∈ Ico 1 n, (s i - s (i - 1)) * P i) - s (n - 1) * P n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [mul_sub]
    rw [sum_range_succ, ih hpos, sum_Ico_succ_top (by omega : 1 ≤ n)]
    simp only [Nat.add_sub_cancel]
    ring

/-- A finite sum of convex functions on `ℝ` is convex. -/
theorem spline_convexOn_sum (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ i ∈ s, ConvexOn ℝ Set.univ (g i)) :
    ConvexOn ℝ Set.univ (fun t => ∑ i ∈ s, g i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | insert j s hj ih =>
    have h1 := hg j (mem_insert_self j s)
    have h2 := ih (fun i hi => hg i (mem_insert_of_mem hi))
    have := h1.add h2
    refine this.congr (fun t _ => ?_)
    simp [sum_insert hj]

/-- Affine functions are convex. -/
theorem spline_convexOn_affine (c d : ℝ) : ConvexOn ℝ Set.univ (fun t => c * t + d) := by
  refine ⟨convex_univ, fun u _ v _ a b _ _ hab => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  ring

/-- **HM, p. 760**: linear splines preserve convexity: if the slopes `sᵢ` are nondecreasing
(convex data), the spline is convex on `[x₀, xₙ]`. -/
theorem spline_linear_convex {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} (hx : StrictMono x) {y : ℕ → ℝ}
    (hs : ∀ i, i + 1 < n → ni_slope x y i ≤ ni_slope x y (i + 1)) :
    ConvexOn ℝ (Set.Icc (x 0) (x n)) (ni_linSpline n x y) := by
  set s := ni_slope x y
  set G : ℝ → ℝ := fun t => (s 0 * t + (y 0 - s 0 * x 0)) +
    ∑ i ∈ Ico 1 n, (s i - s (i - 1)) * max (t - x i) 0 with hG
  have hGc : ConvexOn ℝ Set.univ G := by
    refine (spline_convexOn_affine _ _).add (spline_convexOn_sum _ _ (fun i hi => ?_))
    have hi := Finset.mem_Ico.mp hi
    have hnn : 0 ≤ s i - s (i - 1) := by
      have := hs (i - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      linarith
    have hm : ConvexOn ℝ Set.univ (fun t => max (t - x i) 0) := by
      have := (spline_convexOn_affine 1 (-x i)).sup (convexOn_const (0 : ℝ) convex_univ)
      refine this.congr (fun t _ => ?_)
      simp only [Pi.sup_apply]
      change max (1 * t + -x i) 0 = max (t - x i) 0
      rw [one_mul, ← sub_eq_add_neg]
    exact hm.smul hnn
  refine (hGc.subset (Set.subset_univ _) (convex_Icc _ _)).congr (fun t ht => ?_)
  simp only [hG, ni_linSpline]
  have hclamp : ∀ i ∈ range n, s i * (max (x i) (min t (x (i + 1))) - x i) =
      s i * (max (t - x i) 0 - max (t - x (i + 1)) 0) :=
    fun i _ => by rw [spline_clamp_eq (hx (Nat.lt_succ_self i)).le]
  rw [sum_congr rfl hclamp, spline_abel s (fun i => max (t - x i) 0) n hn]
  have h0 : max (t - x 0) 0 = t - x 0 := max_eq_left (by linarith [ht.1])
  have hN : max (t - x n) 0 = 0 := max_eq_right (by linarith [ht.2])
  simp only [h0, hN]
  ring

/-- HM, p. 760: the data `yᵢ = f(xᵢ)` of a function `f` convex on `[x₀, xₙ]` have nondecreasing
slopes, so its linear spline is convex (`spline_linear_convex`). -/
theorem spline_slopes_of_convex {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (x 0) (x n)) f) (i : ℕ) (hi : i + 1 < n) :
    ni_slope x (fun j => f (x j)) i ≤ ni_slope x (fun j => f (x j)) (i + 1) := by
  have hmem : ∀ j ≤ n, x j ∈ Set.Icc (x 0) (x n) :=
    fun j hj => ⟨hx.monotone (Nat.zero_le j), hx.monotone hj⟩
  unfold ni_slope
  exact hf.slope_mono_adjacent (hmem i (by omega)) (hmem (i + 2) (by omega))
    (hx (Nat.lt_succ_self i)) (hx (Nat.lt_succ_self (i + 1)))

/-- HM, p. 760, quadratic splines: the `n + n` interpolation conditions and the `n − 1` derivative
conditions are `3n − 1` conditions on the `3n` coefficients `aᵢ, bᵢ, cᵢ`. -/
theorem spline_quadratic_count (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin (n - 1)) = 3 * n - 1 ∧
      Fintype.card (Fin n × Fin 3) = 3 * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- HM, p. 760, the quadratic-spline conditions on `pᵢ(x) = aᵢ + bᵢ(x − xᵢ) + cᵢ(x − xᵢ)²`:
`pᵢ(xᵢ) = yᵢ`, `pᵢ(xᵢ₊₁) = yᵢ₊₁` (`i < n`) and `bᵢ + 2cᵢ(xᵢ₊₁ − xᵢ) = bᵢ₊₁` (`i + 1 < n`). -/
def splineQuad (n : ℕ) (x y a b c : ℕ → ℝ) : Prop :=
  (∀ i < n, a i = y i ∧
    a i + b i * (x (i + 1) - x i) + c i * (x (i + 1) - x i) ^ 2 = y (i + 1)) ∧
  ∀ i, i + 1 < n → b i + 2 * c i * (x (i + 1) - x i) = b (i + 1)

/-- The slope sequence of the quadratic spline with initial slope `β`: `b₀ = β`,
`bᵢ₊₁ = 2sᵢ − bᵢ`. -/
noncomputable def splineQuadSlope (x y : ℕ → ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => β
  | i + 1 => 2 * ni_slope x y i - splineQuadSlope x y β i

/-- **HM, p. 760**: the quadratic spline has exactly one free parameter. Its coefficients satisfy
the conditions with `b₀ = β` exactly when `aᵢ = yᵢ`, `bᵢ = βᵢ` and `cᵢ = (sᵢ − βᵢ)/hᵢ`, where
`β₀ = β`, `βᵢ₊₁ = 2sᵢ − βᵢ`. -/
theorem spline_quadratic_iff {n : ℕ} {x : ℕ → ℝ} (hx : StrictMono x) (y a b c : ℕ → ℝ) (β : ℝ)
    (hn : 0 < n) :
    (splineQuad n x y a b c ∧ b 0 = β) ↔ ∀ i < n, a i = y i ∧ b i = splineQuadSlope x y β i ∧
      c i = (ni_slope x y i - splineQuadSlope x y β i) / (x (i + 1) - x i) := by
  have hh : ∀ i, x (i + 1) - x i ≠ 0 := fun i => (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
  have hc : ∀ i, a i = y i → (a i + b i * (x (i + 1) - x i) + c i * (x (i + 1) - x i) ^ 2 =
      y (i + 1) ↔ c i = (ni_slope x y i - b i) / (x (i + 1) - x i)) := by
    intro i hai
    rw [ni_slope, eq_div_iff (hh i), hai, eq_sub_iff_add_eq, eq_div_iff (hh i)]
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  constructor
  · rintro ⟨⟨hI, hD⟩, hb0⟩
    have hb : ∀ i < n, b i = splineQuadSlope x y β i := by
      intro i hi
      induction i with
      | zero => exact hb0
      | succ i ih =>
        rw [← hD i hi, (hc i (hI i (by omega)).1).mp (hI i (by omega)).2, ih (by omega),
          splineQuadSlope]
        field_simp [hh i]
        ring
    intro i hi
    refine ⟨(hI i hi).1, hb i hi, ?_⟩
    rw [(hc i (hI i hi).1).mp (hI i hi).2, hb i hi]
  · intro h
    refine ⟨⟨fun i hi => ⟨(h i hi).1, (hc i (h i hi).1).mpr (by rw [(h i hi).2.2, (h i hi).2.1])⟩,
      fun i hi => ?_⟩, by rw [(h 0 hn).2.1]; rfl⟩
    rw [(h i (by omega)).2.2, (h i (by omega)).2.1, (h (i + 1) hi).2.1, splineQuadSlope]
    field_simp [hh i]
    ring

/-- HM, p. 760: a derivative prescribed at `xₙ` instead of `x₀` also fixes the quadratic spline:
the end slope `p_{n−1}′(xₙ) = β_n` is `±β` plus a constant, so `β ↦ βₙ` is a bijection. -/
theorem spline_quadratic_end_slope (x y : ℕ → ℝ) (n : ℕ) :
    ∃ κ : ℝ, ∀ β, splineQuadSlope x y β n = (-1) ^ n * β + κ := by
  induction n with
  | zero => exact ⟨0, fun β => by simp [splineQuadSlope]⟩
  | succ n ih =>
    obtain ⟨κ, hκ⟩ := ih
    exact ⟨2 * ni_slope x y n - κ, fun β => by rw [splineQuadSlope, hκ, pow_succ]; ring⟩

/-- **HM, p. 760**: "one can supply a condition for the derivative at `x₀` or at `xₙ` but not for
both": with one piece on `[0, 1]` and data `0, 1`, no quadratic spline has `p′(0) = 0` and
`p′(1) = 0`. -/
theorem spline_quadratic_both_ends :
    ¬ ∃ a b c : ℕ → ℝ, splineQuad 1 (fun i => i) (fun i => i) a b c ∧ b 0 = 0 ∧
      b 0 + 2 * c 0 * ((1 : ℝ) - 0) = 0 := by
  rintro ⟨a, b, c, ⟨hI, -⟩, hb0, hb1⟩
  obtain ⟨ha, hp⟩ := hI 0 (by omega)
  simp only [Nat.cast_zero, Nat.cast_one, zero_add] at ha hp
  rw [hb0] at hb1 hp
  nlinarith

/-- HM, p. 761, cubic splines: the conditions 1)–3) are `(n + 1) + 3(n − 1) = 4n − 2` linear
equations in the `4n` coefficients. -/
theorem spline_cubic_count (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (Fin (n + 1) ⊕ Fin (n - 1) × Fin 3) = 4 * n - 2 ∧
      Fintype.card (Fin n × Fin 4) = 4 * n :=
  ni_cubic_condition_count n hn

/-- **HM, p. 761**, the tridiagonal system. With pieces `aⱼ + bⱼ(x − xⱼ) + cⱼ(x − xⱼ)² +
dⱼ(x − xⱼ)³`, the continuity conditions at `xᵢ` and `xᵢ₊₁`, the first-derivative condition at
`xᵢ` and the second-derivative conditions `c_{j+1} = cⱼ + 3dⱼhⱼ` at `xᵢ` and `xᵢ₊₁` imply
`h_{i−1}c_{i−1} + 2(h_{i−1} + hᵢ)cᵢ + hᵢcᵢ₊₁ = 3((aᵢ₊₁ − aᵢ)/hᵢ − (aᵢ − aᵢ₋₁)/h_{i−1})`. -/
theorem spline_cubic_tridiagonal {a₀ a₁ a₂ b₀ b₁ c₀ c₁ c₂ d₀ d₁ H h : ℝ} (hH : H ≠ 0)
    (hh : h ≠ 0) (e1 : a₀ + b₀ * H + c₀ * H ^ 2 + d₀ * H ^ 3 = a₁)
    (e2 : a₁ + b₁ * h + c₁ * h ^ 2 + d₁ * h ^ 3 = a₂)
    (e3 : b₁ = b₀ + 2 * c₀ * H + 3 * d₀ * H ^ 2) (e4 : c₁ = c₀ + 3 * d₀ * H)
    (e5 : c₂ = c₁ + 3 * d₁ * h) :
    H * c₀ + 2 * (H + h) * c₁ + h * c₂ = 3 * ((a₂ - a₁) / h - (a₁ - a₀) / H) := by
  field_simp
  linear_combination (3 * H) * e2 + (-3 * h) * e1 + (-3 * H * h) * e3 +
    (H * h ^ 2) * e5 + (2 * H ^ 2 * h) * e4

/-- HM, p. 761 (clamped spline): given `f′(x₀)` and `f′(xₙ)`, exactly one cubic spline
interpolates and has these end slopes. -/
theorem spline_cubic_clamped {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ)
    (s₀ sₙ : ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub1 (ni_piece q 0) (x 0) = s₀ ∧ ni_cub1 (ni_piece q (n - 1)) (x n) = sₙ :=
  ni_clamped_spline_existsUnique hn hx y s₀ sₙ

/-- HM, p. 761 (secant Hermite spline): with the end slopes replaced by the secants
`(y₁ − y₀)/(x₁ − x₀)` and `(yₙ − y_{n−1})/(xₙ − x_{n−1})`, exactly one cubic spline
interpolates. -/
theorem spline_cubic_secant_hermite {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x)
    (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub1 (ni_piece q 0) (x 0) = (y 1 - y 0) / (x 1 - x 0) ∧
      ni_cub1 (ni_piece q (n - 1)) (x n) = (y n - y (n - 1)) / (x n - x (n - 1)) :=
  ni_clamped_spline_existsUnique hn hx y _ _

/-- HM, p. 761 (natural spline): exactly one cubic spline interpolates and has zero second
derivative at both ends. -/
theorem spline_cubic_natural {n : ℕ} (hn : 1 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x) (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub2 (ni_piece q 0) (x 0) = 0 ∧ ni_cub2 (ni_piece q (n - 1)) (x n) = 0 :=
  ni_natural_spline_existsUnique hn hx y

/-- HM, p. 761 (not-a-knot spline): for `n ≥ 3` exactly one cubic spline interpolates and has a
continuous third derivative at `x₁` and `x_{n−1}`. -/
theorem spline_cubic_notAKnot {n : ℕ} (hn : 3 ≤ n) {x : ℕ → ℝ} (hx : StrictMono x)
    (y : ℕ → ℝ) :
    ∃! q : Fin n → Fin 4 → ℝ, ni_CubicInterp x y q ∧ ni_CubicSmooth x q ∧
      ni_cub3 (ni_piece q 0) = ni_cub3 (ni_piece q 1) ∧
        ni_cub3 (ni_piece q (n - 2)) = ni_cub3 (ni_piece q (n - 1)) :=
  ni_notAKnot_spline_existsUnique hn hx y

/-- HM, p. 761 (precision): with two pieces the not-a-knot conditions do not determine the
spline, so the not-a-knot spline needs `n ≥ 3`. -/
theorem spline_cubic_notAKnot_two :
    ¬ ∃! q : Fin 2 → Fin 4 → ℝ, ni_CubicInterp (fun i => (i : ℝ)) (fun _ => 0) q ∧
      ni_CubicSmooth (fun i => (i : ℝ)) q ∧
      ni_cub3 (ni_piece q 0) = ni_cub3 (ni_piece q 1) ∧
        ni_cub3 (ni_piece q (2 - 2)) = ni_cub3 (ni_piece q (2 - 1)) :=
  ni_notAKnot_not_unique_two

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Orthogonal polynomials

HM, §13.7, pp. 762–766.

* §13.7.1: `cos θ ‖x‖ ‖y‖ = xᵀy` and orthogonality as a right angle (`orth_cos_angle`,
  `orth_right_angle`); least squares: the normal equations `X′(y − Xb) = 0` and optimality
  (`orth_normal_equations`).
* §13.7.2, continuous least squares for a measure `μ` (a weight `w(x) dx` on `[a, b]` is the case
  `μ = w · Lebesgue`): the objective (13.19) is the quadratic
  `∫f² − 2∑ₖγₖbₖ + ∑ⱼ∑ₖγⱼγₖaⱼₖ` (`orth_ls_expand`); `γ` minimises (13.19) exactly when the
  first-order conditions (13.20) hold (`eq_13_20`); for an orthogonal family (13.21)
  (`OrthFamily`) the solution is `γₖ = bₖ/cₖ` (`eq_13_20_orthogonal`).
* §13.7.4, the three-term recurrence (13.22): any family `φₖ` of exact degree `k`, orthogonal for
  a symmetric bilinear form with `⟨Xp, q⟩ = ⟨p, Xq⟩`, satisfies
  `φₖ₊₂ = (aX + b)φₖ₊₁ − cφₖ` (`eq_13_22`), proved via the facts that `φ₀, …, φₘ` span the
  polynomials of degree `≤ m` (`orth_span`) and `φₖ` is orthogonal to all of lower degree
  (`orth_low`). Instance: the Chebyshev polynomials with the weight `(1 − x²)^{−1/2}`
  (`orth_chebyshev_recurrence`).

Theorem 13.7.1 (Erdős–Turán: interpolation at the zeros of orthogonal polynomials converges in
`L²_w`) is cited from Mason and Handscomb; it is beyond the text and deferred.

Departures: the weight is replaced by a general measure and the book's standing assumption that
the integrals are finite becomes integrability hypotheses. The printed `ẑ = γ₁x + γy` and
`∑ γᵢ ϕₖ` are read as `γ₁x + γ₂y` and `∑ γₖ ϕₖ`.
-/

namespace HM.FunctionApproximation

open Polynomial Finset MeasureTheory

/-- HM, p. 762: `cos θ ‖x‖₂ ‖y‖₂ = xᵀy` for the angle `θ` between `x` and `y`. -/
theorem orth_cos_angle {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    Real.cos (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = inner ℝ x y :=
  InnerProductGeometry.cos_angle_mul_norm_mul_norm x y

/-- HM, p. 762: two vectors are orthogonal, `xᵀy = 0`, exactly when the angle is `90°`. -/
theorem orth_right_angle {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = 0 ↔ InnerProductGeometry.angle x y = Real.pi / 2 :=
  InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two x y

open Matrix in
/-- HM, p. 763: the least-squares estimator `b = (X′X)⁻¹X′y` satisfies the normal equations
`X′(y − Xb) = 0` and minimises the sum of squared residuals. -/
theorem orth_normal_equations {m n : ℕ} (Φ : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (h : IsUnit (Φᵀ * Φ).det) :
    Φᵀ.mulVec (y - Φ.mulVec ((Φᵀ * Φ)⁻¹.mulVec (Φᵀ.mulVec y))) = 0 ∧
      ∀ c, Miao.NumericalMethods.ni_ssr Φ y ((Φᵀ * Φ)⁻¹.mulVec (Φᵀ.mulVec y)) ≤
        Miao.NumericalMethods.ni_ssr Φ y c :=
  ⟨Miao.NumericalMethods.ni_normal_equations Φ y h,
    Miao.NumericalMethods.ni_leastSquares_optimal Φ y h⟩

/-- The Gram entries `aⱼₖ = ∫ φⱼ φₖ dμ` of HM (13.20). -/
noncomputable def orthGram {K : ℕ} (μ : Measure ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (j k : Fin (K + 1)) : ℝ := ∫ x, φ j x * φ k x ∂μ

/-- The right sides `bₖ = ∫ f φₖ dμ` of HM (13.20). -/
noncomputable def orthRhs {K : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (k : Fin (K + 1)) : ℝ := ∫ x, f x * φ k x ∂μ

/-- HM, (13.19), p. 764: the weighted sum of squared errors `∫ (f − ∑ₖ γₖφₖ)² dμ`. -/
noncomputable def orthObj {K : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ) (φ : Fin (K + 1) → ℝ → ℝ)
    (γ : Fin (K + 1) → ℝ) : ℝ := ∫ x, (f x - ∑ k, γ k * φ k x) ^ 2 ∂μ

/-- HM, (13.19), p. 764: the objective is the quadratic
`∫ f² dμ − 2 ∑ₖ γₖ bₖ + ∑ⱼ ∑ₖ γⱼ γₖ aⱼₖ`. -/
theorem orth_ls_expand {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ : Fin (K + 1) → ℝ) :
    orthObj μ f φ γ = (∫ x, f x ^ 2 ∂μ) - 2 * ∑ k, γ k * orthRhs μ f φ k +
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k := by
  have hpt : ∀ x, (f x - ∑ k, γ k * φ k x) ^ 2 = f x ^ 2 - 2 * ∑ k, γ k * (f x * φ k x) +
      ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x) := by
    intro x
    have e1 : f x * ∑ k, γ k * φ k x = ∑ k, γ k * (f x * φ k x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    have e2 : (∑ k, γ k * φ k x) * (∑ k, γ k * φ k x) =
        ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    calc (f x - ∑ k, γ k * φ k x) ^ 2
        = f x ^ 2 - 2 * (f x * ∑ k, γ k * φ k x) +
          (∑ k, γ k * φ k x) * (∑ k, γ k * φ k x) := by ring
      _ = _ := by rw [e1, e2]
  have i1 : Integrable (fun x => 2 * ∑ k, γ k * (f x * φ k x)) μ :=
    (integrable_finsetSum _ (fun k _ => (hfφ k).const_mul (γ k))).const_mul 2
  have i2 : Integrable (fun x => ∑ j, ∑ k, γ j * γ k * (φ j x * φ k x)) μ :=
    integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k)))
  have i3 : Integrable (fun x => f x ^ 2 - 2 * ∑ k, γ k * (f x * φ k x)) μ := hf.sub i1
  unfold orthObj
  simp_rw [hpt]
  have hA : ∑ k, ∫ x, γ k * (f x * φ k x) ∂μ = ∑ k, γ k * orthRhs μ f φ k :=
    Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  have hB : ∑ j, ∫ x, ∑ k, γ j * γ k * (φ j x * φ k x) ∂μ =
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k))]
    exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  rw [integral_add i3 i2, integral_sub hf i1, integral_const_mul,
    integral_finsetSum _ (fun k _ => (hfφ k).const_mul (γ k)),
    integral_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => (hφ j k).const_mul (γ j * γ k))), hA, hB]

/-- The change of the objective along `δ`: `I(γ + δ) = I(γ) − 2∑ₖδₖ(bₖ − ∑ⱼγⱼaⱼₖ) + ∑∑δⱼδₖaⱼₖ`. -/
theorem orth_ls_step {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ δ : Fin (K + 1) → ℝ) :
    orthObj μ f φ (γ + δ) = orthObj μ f φ γ -
      2 * ∑ k, δ k * (orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k) +
      ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
  have hsym : ∀ j k, orthGram μ φ j k = orthGram μ φ k j :=
    fun j k => by unfold orthGram; exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => mul_comm _ _))
  rw [orth_ls_expand hf hfφ hφ, orth_ls_expand hf hfφ hφ]
  have hcross : ∑ j, ∑ k, (γ + δ) j * (γ + δ) k * orthGram μ φ j k =
      ∑ j, ∑ k, γ j * γ k * orthGram μ φ j k +
      2 * ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k + ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
    have h1 : ∑ j, ∑ k, δ j * γ k * orthGram μ φ j k = ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k :=
      by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hsym j k]; ring
    have h2 : ∑ j, ∑ k, γ j * δ k * orthGram μ φ j k = ∑ k, δ k * ∑ j, γ j * orthGram μ φ j k :=
      by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hexp : ∑ j, ∑ k, (γ + δ) j * (γ + δ) k * orthGram μ φ j k =
        ∑ j, ∑ k, (γ j * γ k * orthGram μ φ j k + δ j * γ k * orthGram μ φ j k +
          γ j * δ k * orthGram μ φ j k + δ j * δ k * orthGram μ φ j k) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by
        simp only [Pi.add_apply]; ring))
    rw [hexp]
    simp only [Finset.sum_add_distrib]
    rw [h1, h2]
    ring
  rw [hcross]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **HM, (13.20)**, p. 764: `γ` minimises the weighted sum of squared errors (13.19) exactly when
the first-order conditions `∫ f φₖ dμ = ∑ⱼ γⱼ ∫ φⱼ φₖ dμ` hold for all `k`. -/
theorem eq_13_20 {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (γ : Fin (K + 1) → ℝ) :
    (∀ γ', orthObj μ f φ γ ≤ orthObj μ f φ γ') ↔
      ∀ k, orthRhs μ f φ k = ∑ j, γ j * orthGram μ φ j k := by
  have hQ : ∀ δ : Fin (K + 1) → ℝ, 0 ≤ ∑ j, ∑ k, δ j * δ k * orthGram μ φ j k := by
    intro δ
    have h0 := orth_ls_expand (f := fun _ => 0) (by simp) (fun k => by simp) hφ δ
    have hnn : 0 ≤ orthObj μ (fun _ => 0) φ δ := integral_nonneg (fun x => sq_nonneg _)
    simp only [orthRhs, zero_mul, integral_zero, mul_zero, Finset.sum_const_zero, sub_zero,
      zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
    linarith
  constructor
  · intro hmin k
    set r := orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k with hr
    have hq : ∀ t : ℝ, 0 ≤ orthGram μ φ k k * (t * t) + (-2 * r) * t + 0 := by
      intro t
      have hstep := orth_ls_step hf hfφ hφ γ (Pi.single k t : Fin (K + 1) → ℝ)
      have hle := hmin (γ + (Pi.single k t : Fin (K + 1) → ℝ))
      have hs1 : ∑ i, (Pi.single k t : Fin (K + 1) → ℝ) i *
          (orthRhs μ f φ i - ∑ j, γ j * orthGram μ φ j i) =
          t * r := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp [hr]
      have hs2 : ∑ i, ∑ l, (Pi.single k t : Fin (K + 1) → ℝ) i *
          (Pi.single k t : Fin (K + 1) → ℝ) l * orthGram μ φ i l =
          t * t * orthGram μ φ k k := by
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp
      rw [hs1, hs2] at hstep
      nlinarith
    have hd := discrim_le_zero hq
    unfold discrim at hd
    have : r ^ 2 ≤ 0 := by nlinarith
    have hr0 : r = 0 := by nlinarith [sq_nonneg r]
    linarith
  · intro hfoc γ'
    have hstep := orth_ls_step hf hfφ hφ γ (γ' - γ)
    simp only [add_sub_cancel] at hstep
    have hz : ∑ k, (γ' - γ) k * (orthRhs μ f φ k - ∑ j, γ j * orthGram μ φ j k) = 0 :=
      Finset.sum_eq_zero (fun k _ => by rw [hfoc k, sub_self, mul_zero])
    rw [hz] at hstep
    linarith [hQ (γ' - γ)]

/-- HM, (13.21), p. 765: the family `φ₀, φ₁, …` is orthogonal for `μ`:
`∫ φₖ φⱼ dμ = 0` for `k ≠ j`. -/
def OrthFamily {K : ℕ} (μ : Measure ℝ) (φ : Fin (K + 1) → ℝ → ℝ) : Prop :=
  ∀ j k, j ≠ k → ∫ x, φ j x * φ k x ∂μ = 0

/-- **HM, p. 765**: for an orthogonal family with `cₖ = ∫ φₖ² dμ ≠ 0`, the first-order conditions
(13.20) give `γₖ = (1/cₖ) ∫ f φₖ dμ`, and this `γ` minimises (13.19). -/
theorem eq_13_20_orthogonal {K : ℕ} {μ : Measure ℝ} {f : ℝ → ℝ} {φ : Fin (K + 1) → ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hfφ : ∀ k, Integrable (fun x => f x * φ k x) μ)
    (hφ : ∀ j k, Integrable (fun x => φ j x * φ k x) μ) (horth : OrthFamily μ φ)
    (hc : ∀ k, orthGram μ φ k k ≠ 0) :
    ∀ γ', orthObj μ f φ (fun k => orthRhs μ f φ k / orthGram μ φ k k) ≤ orthObj μ f φ γ' := by
  rw [eq_13_20 hf hfφ hφ]
  intro k
  rw [Finset.sum_eq_single k (fun j _ hj => by
      rw [show orthGram μ φ j k = 0 from horth j k hj, mul_zero])
    (by simp), div_mul_cancel₀ _ (hc k)]

/-- Every polynomial of degree `≤ m` is a combination of `φ₀, …, φₘ` when `φᵢ` has exact
degree `i`. -/
theorem orth_span {φ : ℕ → ℝ[X]} (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0) :
    ∀ m (p : ℝ[X]), p.natDegree ≤ m → ∃ d : ℕ → ℝ, p = ∑ i ∈ range (m + 1), C (d i) * φ i := by
  intro m
  induction m with
  | zero =>
    intro p hp
    set c0 := (φ 0).coeff 0 with hc0def
    have h0 : φ 0 = C c0 := eq_C_of_natDegree_eq_zero (hdeg 0)
    have hc0 : c0 ≠ 0 := by
      intro h; apply hne 0; rw [h0, h, C_0]
    refine ⟨fun _ => p.coeff 0 / c0, ?_⟩
    rw [sum_range_one, h0, ← C_mul, div_mul_cancel₀ _ hc0]
    exact eq_C_of_natDegree_le_zero hp
  | succ m ih =>
    intro p hp
    set α := p.coeff (m + 1) / (φ (m + 1)).leadingCoeff with hα
    have hlead : (φ (m + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne _)
    have hq : (p - C α * φ (m + 1)).natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hN) with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt
          (by rw [hdeg]; omega)]
        ring
      · rw [← h, hα, leadingCoeff, hdeg, div_mul_cancel₀ _ (by rwa [leadingCoeff, hdeg] at hlead)]
        ring
    obtain ⟨d, hd⟩ := ih _ hq
    refine ⟨fun i => if i = m + 1 then α else d i, ?_⟩
    rw [sum_range_succ]
    have hlast : (fun i => if i = m + 1 then α else d i) (m + 1) = α := by simp
    have : ∑ i ∈ range (m + 1), C ((fun i => if i = m + 1 then α else d i) i) * φ i =
        ∑ i ∈ range (m + 1), C (d i) * φ i :=
      sum_congr rfl (fun i hi => by
        simp only [mem_range] at hi
        simp [show i ≠ m + 1 by omega])
    rw [hlast, this, ← hd]
    ring

/-- A polynomial `φₖ` of an orthogonal family of exact degrees is orthogonal to every polynomial
of lower degree. -/
theorem orth_low (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) {φ : ℕ → ℝ[X]}
    (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0)
    (horth : ∀ j k, j ≠ k → B (φ j) (φ k) = 0) (k : ℕ) (p : ℝ[X]) (hp : p.natDegree < k) :
    B (φ k) p = 0 := by
  obtain ⟨d, hd⟩ := orth_span hdeg hne (k - 1) p (by omega)
  rw [hd, map_sum]
  refine sum_eq_zero (fun i hi => ?_)
  rw [← smul_eq_C_mul, map_smul, horth k i (by simp only [mem_range] at hi; omega), smul_zero]

/-- **HM, (13.22)**, p. 766: the three-term recurrence. Let `⟨·, ·⟩` be a symmetric bilinear
form on polynomials with `⟨Xp, q⟩ = ⟨p, Xq⟩` (e.g. `∫ p q w dx`), and `φₖ` polynomials of exact
degree `k`, mutually orthogonal. Then `φₖ₊₂ = (aₖx + bₖ)φₖ₊₁ − cₖφₖ` for some constants. -/
theorem eq_13_22 (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (hsymm : ∀ p q, B p q = B q p)
    (hX : ∀ p q, B (X * p) q = B p (X * q)) {φ : ℕ → ℝ[X]}
    (hdeg : ∀ k, (φ k).natDegree = k) (hne : ∀ k, φ k ≠ 0)
    (horth : ∀ j k, j ≠ k → B (φ j) (φ k) = 0) (hnorm : ∀ k, B (φ k) (φ k) ≠ 0) (k : ℕ) :
    ∃ a b c : ℝ, φ (k + 2) = (C a * X + C b) * φ (k + 1) - C c * φ k := by
  set A := (φ (k + 2)).leadingCoeff / (φ (k + 1)).leadingCoeff with hA
  have hl1 : (φ (k + 1)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hne _)
  set r := φ (k + 2) - C A * (X * φ (k + 1)) with hr
  have hrdeg : r.natDegree ≤ k + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hr, coeff_sub, coeff_C_mul]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hN) with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]
      ring
    · rw [← h, show k + 1 + 1 = k + 2 from rfl, coeff_X_mul, hA]
      have e1 : (φ (k + 2)).coeff (k + 2) = (φ (k + 2)).leadingCoeff := by
        rw [leadingCoeff, hdeg]
      have e2 : (φ (k + 1)).coeff (k + 1) = (φ (k + 1)).leadingCoeff := by
        rw [leadingCoeff, hdeg]
      rw [e1, e2, div_mul_cancel₀ _ hl1, sub_self]
  obtain ⟨d, hd⟩ := orth_span hdeg hne (k + 1) r hrdeg
  have hdz : ∀ j < k, d j = 0 := by
    intro j hj
    have h1 : B (φ j) r = d j * B (φ j) (φ j) := by
      rw [hd, map_sum, sum_eq_single j]
      · rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
      · intro i _ hij
        rw [← smul_eq_C_mul, map_smul, horth j i (Ne.symm hij), smul_zero]
      · intro hj'; simp only [mem_range] at hj'; omega
    have h2 : B (φ j) r = 0 := by
      rw [hr, map_sub, horth j (k + 2) (by omega), ← smul_eq_C_mul, map_smul, ← hX, hsymm,
        orth_low B hdeg hne horth (k + 1) _ ?_, smul_zero, sub_zero]
      rw [natDegree_X_mul (hne j), hdeg]; omega
    have := hnorm j
    rw [h2] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h this
  have hr2 : r = C (d (k + 1)) * φ (k + 1) + C (d k) * φ k := by
    rw [hd, sum_range_succ, sum_range_succ, sum_eq_zero (fun i hi => by
      rw [hdz i (by simp only [mem_range] at hi; omega), C_0, zero_mul])]
    ring
  refine ⟨A, d (k + 1), -d k, ?_⟩
  have : φ (k + 2) = r + C A * (X * φ (k + 1)) := by rw [hr]; ring
  rw [this, hr2, C_neg]
  ring

/-- The Chebyshev inner product `⟨p, q⟩ = ∫₋₁¹ p(x) q(x) (1 − x²)^{−1/2} dx` as a bilinear form
on polynomials. -/
noncomputable def orthChebForm : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q => ∫ x, p.eval x * q.eval x ∂Polynomial.Chebyshev.measureT)
    (fun p p' q => by
      simp only [eval_add, add_mul]
      exact integral_add
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop)))
    (fun c p q => by
      simp only [eval_smul, smul_eq_mul, mul_assoc]
      exact integral_const_mul _ _)
    (fun p q q' => by
      simp only [eval_add, mul_add]
      exact integral_add
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop))
        (Polynomial.Chebyshev.integrable_measureT (by fun_prop)))
    (fun c p q => by
      simp only [eval_smul, smul_eq_mul, mul_left_comm _ c]
      exact integral_const_mul _ _)

/-- HM, (13.22) and (13.26c), pp. 766–767: the hypotheses of `eq_13_22` hold for the Chebyshev
polynomials and their weight, so they satisfy a three-term recurrence. -/
theorem orth_chebyshev_recurrence (k : ℕ) :
    ∃ a b c : ℝ, Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      (C a * X + C b) * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) -
        C c * Polynomial.Chebyshev.T ℝ (k : ℤ) := by
  have hdeg : ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ (n : ℤ)).natDegree = n := fun n => by
    rw [Polynomial.Chebyshev.natDegree_T]; simp
  have hne : ∀ n : ℕ, Polynomial.Chebyshev.T ℝ (n : ℤ) ≠ 0 := fun n h => by
    have := Polynomial.Chebyshev.degree_T ℝ (n : ℤ)
    rw [h, degree_zero] at this
    exact WithBot.bot_ne_coe this
  refine eq_13_22 orthChebForm (fun p q => ?_) (fun p q => ?_) hdeg hne (fun j k hjk => ?_)
    (fun n => ?_) k
  · change ∫ x, p.eval x * q.eval x ∂_ = ∫ x, q.eval x * p.eval x ∂_
    simp_rw [mul_comm]
  · change ∫ x, (X * p).eval x * q.eval x ∂_ = ∫ x, p.eval x * (X * q).eval x ∂_
    simp only [eval_mul, eval_X]
    simp_rw [mul_comm _ (p.eval _), mul_assoc]
  · exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hjk
  · change ∫ x, _ ∂_ ≠ 0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero]
      exact Real.pi_ne_zero
    · rw [Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
      positivity

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Hermite polynomials

HM, §13.7.4, p. 766. The (physicists') Hermite polynomials are Miao's `ni_hermite`, defined by
Rodrigues' formula `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`.

* (13.23) (`eq_13_23`): `H₀ = 1`, `H₁ = 2x`, `Hₖ = 2xHₖ₋₁ − 2(k − 1)Hₖ₋₂`, from
  `Hₙ₊₁ = 2xHₙ − Hₙ′` (`hermite_succ`) and `Hₙ₊₁′ = 2(n + 1)Hₙ` (`hermite_derivative`).
* (13.24) (`eq_13_24`): `∫ e^{−x²} Hₖ Hⱼ dx = √π 2ʲ j!` for `k = j` and `0` otherwise; the norm
  uses `Hⱼ⁽ʲ⁾ = 2ʲ j!` (`hermite_iterate_derivative`) and the Gaussian integral.
-/

namespace HM.FunctionApproximation

open Polynomial MeasureTheory Real Nat Miao.NumericalMethods

/-- `Hₙ₊₁ = 2xHₙ − Hₙ′`. -/
theorem hermite_succ (n : ℕ) :
    ni_hermite (n + 1) = 2 * X * ni_hermite n - derivative (ni_hermite n) := by
  simp only [ni_hermite, Function.iterate_succ_apply', ni_hermOp, derivative_mul,
    derivative_C, zero_mul, zero_add, pow_succ, C_mul, C_neg, C_1]
  ring

/-- `Hₙ₊₁′ = 2(n + 1)Hₙ`. -/
theorem hermite_derivative (n : ℕ) :
    derivative (ni_hermite (n + 1)) = C (2 * (n + 1 : ℝ)) * ni_hermite n := by
  induction n with
  | zero =>
    rw [hermite_succ, ni_hermite_zero]
    simp only [mul_one, derivative_one, sub_zero, derivative_mul, derivative_X, derivative_ofNat]
    simp only [zero_mul, zero_add, mul_one, Nat.cast_zero]
    rfl
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_mul, ih,
      derivative_mul, derivative_C, hermite_succ n]
    simp only [derivative_X, derivative_ofNat, zero_mul, zero_add, mul_one]
    push_cast
    rw [show C (2 * ((n : ℝ) + 1 + 1)) = C 2 + C (2 * ((n : ℝ) + 1)) by
      rw [← C_add]; ring_nf]
    rw [show (C 2 : ℝ[X]) = 2 by rfl]
    ring

/-- **HM, (13.23)**, p. 766: `H₀ = 1`, `H₁ = 2x` and `Hₖ₊₂ = 2xHₖ₊₁ − 2(k + 1)Hₖ`. -/
theorem eq_13_23 :
    ni_hermite 0 = 1 ∧ ni_hermite 1 = 2 * X ∧
      ∀ k : ℕ, ni_hermite (k + 2) =
        2 * X * ni_hermite (k + 1) - C (2 * (k + 1 : ℝ)) * ni_hermite k := by
  refine ⟨ni_hermite_zero, ?_, fun k => ?_⟩
  · rw [hermite_succ, ni_hermite_zero]; simp
  · rw [hermite_succ (k + 1), hermite_derivative]

/-- The `j`-th derivative of `Hⱼ` is the constant `2ʲ j!`. -/
theorem hermite_iterate_derivative (j : ℕ) :
    derivative^[j] (ni_hermite j) = C ((2 : ℝ) ^ j * j !) := by
  induction j with
  | zero => simp [ni_hermite_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, hermite_derivative, iterate_derivative_C_mul, ih, ← C_mul]
    congr 1
    push_cast [Nat.factorial_succ]
    ring

/-- **HM, (13.24)**, p. 766: the Hermite polynomials are orthogonal for the weight `e^{−x²}` on
`ℝ`: `∫ e^{−x²} Hₖ(x) Hⱼ(x) dx = √π 2ʲ j!` if `k = j` and `0` otherwise. -/
theorem eq_13_24 (k j : ℕ) :
    ∫ x, exp (-x ^ 2) * (ni_hermite k).eval x * (ni_hermite j).eval x =
      if k = j then √π * 2 ^ j * j ! else 0 := by
  split_ifs with hkj
  · subst hkj
    have e : ∀ x, exp (-x ^ 2) * (ni_hermite k).eval x * (ni_hermite k).eval x =
        (-1 : ℝ) ^ k * ((ni_hermite k).eval x * (ni_hermOp^[k] 1).eval x * exp (-x ^ 2)) := by
      intro x
      simp only [ni_hermite, eval_mul, eval_C]
      ring
    simp_rw [e]
    rw [integral_const_mul, ni_hermite_parts k, hermite_iterate_derivative]
    simp only [eval_C]
    rw [integral_const_mul]
    have hg : ∫ x : ℝ, exp (-x ^ 2) = √π := by
      have := integral_gaussian 1
      simp only [neg_mul, one_mul, div_one] at this
      exact this
    rw [hg, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
    ring
  · rcases lt_or_gt_of_ne hkj with h | h
    · have := ni_hermite_orthogonal_low j (ni_hermite k) ((ni_hermite_natDegree_le k).trans_lt h)
      rw [← this]
      congr 1; funext x; ring
    · have := ni_hermite_orthogonal_low k (ni_hermite j) ((ni_hermite_natDegree_le j).trans_lt h)
      rw [← this]
      congr 1; funext x; ring

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chebyshev polynomials

HM, §13.8.1–13.8.3, pp. 766–771. The Chebyshev polynomials of the first kind are Mathlib's
`Polynomial.Chebyshev.T ℝ n`.

* (13.25)–(13.27): `Tₙ(z) = cos(n arccos z)` on `[−1, 1]` (`eq_13_25`), `T₀ = 1`, `T₁ = z`,
  `Tₙ₊₁ = 2zTₙ − Tₙ₋₁` (`eq_13_26`), and the book's derivation of the recurrence from the
  addition formulas (`eq_13_27`); `|Tₙ| ≤ 1` on `[−1, 1]` and `T₂` has its vertex at `(0, −1)`
  (`cheb_bounded`, `cheb_T2_vertex`).
* (13.28): `ξ(z) = a + (1 + z)(b − a)/2` and `ξ⁻¹(x) = 2(x − a)/(b − a) − 1` are mutually inverse
  bijections between `[−1, 1]` and `[a, b]` (`eq_13_28`).
* (13.29)–(13.30): the zeros `z⁰ₖ = cos((2k − 1)π/(2n))`, `k = 1, …, n` (`eq_13_29`); the extrema
  `z̄ₖ = cos(kπ/n)`, `k = 0, …, n`, with `Tₙ(z̄ₖ) = (−1)ᵏ` (`eq_13_30`, `eq_13_30_extrema`).
* (13.31)–(13.33): continuous orthogonality for the weight `(1 − z²)^{−1/2}` (`eq_13_31`);
  discrete orthogonality on the zeros (`eq_13_32`); discrete orthogonality on the extrema
  (Gauss–Lobatto points) with the weights `1/cₖ` (`eq_13_33`), proved here from the sum
  `∑ₖ cos(kmπ/n)/cₖ = 0` for `0 < m < 2n` (`cheb_lobatto_cos_sum`).

Corrections. (13.33) defines `cₖ = 1` "for `k = 2, …, n − 1`"; it is `k = 1, …, n − 1`
(`cₖ` is otherwise undefined at `k = 1`). (13.32) is stated for `i, j < n − 1`; it holds for
`i, j < n` (`eq_13_32`), so the printed hypothesis is needlessly strong.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- **HM, (13.25)**, p. 766: `Tₙ(z) = cos(n θ(z))`, `θ(z) = cos⁻¹ z`, for `z ∈ [−1, 1]`. -/
theorem eq_13_25 (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ n).eval z = cos (n * arccos z) :=
  Miao.NumericalMethods.ni_cheb_arccos n hz

/-- **HM, (13.26a–c)**, p. 767: `T₀ = 1`, `T₁(z) = z` and `Tₙ₊₁ = 2zTₙ − Tₙ₋₁`. -/
theorem eq_13_26 :
    T ℝ 0 = 1 ∧ T ℝ 1 = X ∧
      ∀ n : ℕ, T ℝ ((n + 2 : ℕ) : ℤ) = 2 * X * T ℝ ((n + 1 : ℕ) : ℤ) - T ℝ (n : ℤ) := by
  obtain ⟨h0, h1, -, h3⟩ := Miao.NumericalMethods.ni_cheb_recursion
  exact ⟨h0, h1, h3⟩

/-- **HM, (13.27a,b)**, p. 768: adding `cos((n + 1)θ) = cos nθ cos θ − sin nθ sin θ` and
`cos((n − 1)θ) = cos nθ cos θ + sin nθ sin θ` gives `Tₙ₊₁(z) + Tₙ₋₁(z) = 2zTₙ(z)` on
`[−1, 1]`. -/
theorem eq_13_27 (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (T ℝ ((n + 2 : ℕ) : ℤ)).eval z + (T ℝ (n : ℤ)).eval z =
      2 * z * (T ℝ ((n + 1 : ℕ) : ℤ)).eval z := by
  have h2 := eq_13_25 (n + 2) hz
  have h0 := eq_13_25 n hz
  have h1 := eq_13_25 (n + 1) hz
  rw [h0, h1, h2]
  set θ := arccos z
  have hzθ : z = cos θ := (cos_arccos hz.1 hz.2).symm
  have ea : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
  have eb : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
  rw [ea, eb, cos_add, cos_sub, hzθ]
  ring

/-- HM, p. 769: the Chebyshev polynomials oscillate between `−1` and `1` on `[−1, 1]`. -/
theorem cheb_bounded (n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |(T ℝ n).eval z| ≤ 1 :=
  abs_eval_T_real_le_one n (abs_le.mpr hz)

/-- HM, p. 769: `T₂` is a parabola with vertex `(0, −1)`: `T₂(z) = 2z² − 1 ≥ −1 = T₂(0)`. -/
theorem cheb_T2_vertex (z : ℝ) : (T ℝ 2).eval z = 2 * z ^ 2 - 1 ∧ -1 ≤ (T ℝ 2).eval z ∧
    (T ℝ 2).eval 0 = -1 := by
  have h : ∀ w : ℝ, (T ℝ 2).eval w = 2 * w ^ 2 - 1 := fun w => by simp [T_two]
  refine ⟨h z, by rw [h]; nlinarith [sq_nonneg z], by rw [h]; norm_num⟩

/-- HM, (13.28a), p. 769: `ξ(z) = a + (1 + z)(b − a)/2`. -/
noncomputable def chebXi (a b z : ℝ) : ℝ := a + (1 + z) * (b - a) / 2

/-- HM, (13.28b), p. 769: `ξ⁻¹(x) = 2(x − a)/(b − a) − 1`. -/
noncomputable def chebXiInv (a b x : ℝ) : ℝ := 2 * (x - a) / (b - a) - 1

/-- **HM, (13.28)**, p. 769: for `a < b`, `ξ` maps `[−1, 1]` onto `[a, b]`, `ξ⁻¹` maps `[a, b]`
onto `[−1, 1]`, and they are mutually inverse. -/
theorem eq_13_28 {a b : ℝ} (hab : a < b) :
    Set.MapsTo (chebXi a b) (Set.Icc (-1) 1) (Set.Icc a b) ∧
      Set.MapsTo (chebXiInv a b) (Set.Icc a b) (Set.Icc (-1) 1) ∧
      (∀ z, chebXiInv a b (chebXi a b z) = z) ∧ (∀ x, chebXi a b (chebXiInv a b x) = x) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hpos : 0 < b - a := sub_pos.mpr hab
  refine ⟨fun z hz => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun z => ?_, fun x => ?_⟩
  · unfold chebXi; nlinarith [hz.1]
  · unfold chebXi; nlinarith [hz.2]
  · unfold chebXiInv
    have : 0 ≤ 2 * (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hpos.le
    linarith
  · unfold chebXiInv
    have : 2 * (x - a) / (b - a) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith [hx.2]
    linarith
  · unfold chebXi chebXiInv; field_simp; ring
  · unfold chebXi chebXiInv; field_simp; ring

/-- **HM, (13.29)**, p. 769: the zeros of `Tₙ` are `z⁰ₖ = cos((2k − 1)π/(2n))`, `k = 1, …, n`. -/
theorem eq_13_29 (n : ℕ) (z : ℝ) :
    (T ℝ n).eval z = 0 ↔ ∃ k ∈ Finset.Icc 1 n, z = cos ((2 * k - 1) * π / (2 * n)) := by
  rw [Miao.NumericalMethods.ni_cheb_roots]
  simp only [Miao.NumericalMethods.ni_chebNode]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [show π * (2 * k - 1) / (2 * n) = (2 * k - 1) * π / (2 * n) by ring]

/-- **HM, (13.30)**, p. 769: `Tₙ(z̄ₖ) = (−1)ᵏ` at `z̄ₖ = cos(kπ/n)`. -/
theorem eq_13_30 {n : ℕ} (hn : n ≠ 0) (k : ℕ) : (T ℝ n).eval (cos (k * π / n)) = (-1) ^ k := by
  rw [show (k : ℝ) * π / n = π * k / n by ring]
  exact Miao.NumericalMethods.ni_cheb_extrema_value hn k

/-- HM, (13.30), p. 769: on `[−1, 1]` the extrema of `Tₙ` (`n ≥ 1`) are exactly the `n + 1`
points `z̄ₖ = cos(kπ/n)`, `k = 0, …, n`. -/
theorem eq_13_30_extrema {n : ℕ} (hn : n ≠ 0) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    IsLocalExtrOn (T ℝ n).eval (Set.Icc (-1) 1) z ↔ ∃ k ≤ n, z = cos (k * π / n) := by
  rw [Miao.NumericalMethods.ni_cheb_isLocalExtrOn_iff hn hz]
  refine exists_congr (fun k => and_congr_right (fun _ => ?_))
  rw [show π * k / n = (k : ℝ) * π / n by ring]

/-- **HM, (13.31)**, p. 770: `∫₋₁¹ Tᵢ(z)Tⱼ(z)/√(1 − z²) dz` is `π` for `i = j = 0`, `π/2` for
`i = j ≥ 1` and `0` for `i ≠ j`. -/
theorem eq_13_31 (i j : ℕ) :
    ∫ z in (-1 : ℝ)..1, (T ℝ i).eval z * (T ℝ j).eval z / √(1 - z ^ 2) =
      if i ≠ j then 0 else if i = 0 then π else π / 2 := by
  have h := integral_measureT (fun z => (T ℝ i).eval z * (T ℝ j).eval z)
  simp only [Real.sqrt_inv, div_eq_mul_inv] at h ⊢
  rw [← h]
  split_ifs with h1 h2
  · exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne h1
  · push Not at h1; subst h1 h2
    exact integral_eval_T_real_mul_self_measureT_zero
  · push Not at h1; subst h1
    exact integral_T_real_mul_self_measureT_of_ne_zero h2

/-- **HM, (13.32)**, p. 770: for the `n` zeros `z⁰ₖ` of `Tₙ` and `i, j < n`,
`∑ₖ Tᵢ(z⁰ₖ)Tⱼ(z⁰ₖ)` is `n` for `i = j = 0`, `n/2` for `i = j ≥ 1` and `0` for `i ≠ j`. -/
theorem eq_13_32 {n i j : ℕ} (hi : i < n) (hj : j < n) :
    ∑ k ∈ Finset.Icc 1 n, (T ℝ i).eval (cos ((2 * k - 1) * π / (2 * n))) *
        (T ℝ j).eval (cos ((2 * k - 1) * π / (2 * n))) =
      if i ≠ j then 0 else if i = 0 then (n : ℝ) else n / 2 := by
  rw [← Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Miao.NumericalMethods.ni_chebNode]
  rw [show π * (2 * k - 1) / (2 * n) = (2 * k - 1) * π / (2 * n) by ring]

/-- The weights `cₖ` of HM (13.33): `2` at `k = 0, n` and `1` otherwise. -/
noncomputable def chebLobC (n k : ℕ) : ℝ := if k = 0 ∨ k = n then 2 else 1

/-- The weighted sum `∑_{k=0}^{N+1} aₖ/cₖ` is the trapezoid sum `½ ∑_{k ≤ N} (aₖ + aₖ₊₁)`. -/
theorem cheb_lobatto_trapezoid (N : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ range (N + 2), a k / chebLobC (N + 1) k =
      (∑ k ∈ range (N + 1), (a k + a (k + 1))) / 2 := by
  rw [sum_range_succ, sum_range_succ', sum_add_distrib, sum_range_succ', sum_range_succ]
  have hmid : ∑ k ∈ range N, a (k + 1) / chebLobC (N + 1) (k + 1) = ∑ k ∈ range N, a (k + 1) :=
    sum_congr rfl (fun k hk => by
      simp only [mem_range] at hk
      simp only [chebLobC, show ¬ (k + 1 = 0 ∨ k + 1 = N + 1) by omega, ↓reduceIte, div_one])
  rw [hmid]
  simp only [chebLobC, true_or, or_true, ↓reduceIte]
  ring

/-- The telescoping step: `(cos kx + cos (k + 1)x) sin(x/2) = cos(x/2)(sin (k + 1)x − sin kx)`. -/
theorem cheb_cos_telescope (k x : ℝ) :
    (cos (k * x) + cos ((k + 1) * x)) * sin (x / 2) =
      cos (x / 2) * (sin ((k + 1) * x) - sin (k * x)) := by
  have e1 : k * x = (k + 1 / 2) * x - x / 2 := by ring
  have e2 : (k + 1) * x = (k + 1 / 2) * x + x / 2 := by ring
  rw [e1, e2, cos_sub, cos_add, sin_add, sin_sub]
  ring

/-- The cosine sum behind (13.33): for `0 < m < 2n`, `∑_{k=0}^{n} cos(m kπ/n)/cₖ = 0`. -/
theorem cheb_lobatto_cos_sum {n m : ℕ} (hm : 0 < m) (hmn : m < 2 * n) :
    ∑ k ∈ range (n + 1), cos ((m : ℝ) * (k * π / n)) / chebLobC n k = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  set x : ℝ := m * π / (N + 1 : ℕ) with hx
  have hterm : ∀ k : ℕ, cos ((m : ℝ) * (k * π / (N + 1 : ℕ))) = cos (k * x) := fun k => by
    rw [hx]; congr 1; ring
  simp only [hterm]
  rw [cheb_lobatto_trapezoid]
  have hsin : 0 < sin (x / 2) := by
    apply sin_pos_of_pos_of_lt_pi
    · rw [hx]; positivity
    · rw [hx, div_div, div_lt_iff₀ (by positivity)]
      have : (m : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hmn
      nlinarith [pi_pos]
  have htel : (∑ k ∈ range (N + 1), (cos (k * x) + cos ((k + 1 : ℕ) * x))) * sin (x / 2) =
      cos (x / 2) * sin ((N + 1 : ℕ) * x) := by
    rw [sum_mul]
    have := sum_range_sub (fun k : ℕ => cos (x / 2) * sin (k * x)) (N + 1)
    simp only [Nat.cast_zero, zero_mul, sin_zero, mul_zero, sub_zero] at this
    rw [← this]
    refine sum_congr rfl (fun k _ => ?_)
    push_cast
    rw [cheb_cos_telescope]
    ring
  have hsn : sin ((N + 1 : ℕ) * x) = 0 := by
    rw [hx, show ((N + 1 : ℕ) : ℝ) * (m * π / (N + 1 : ℕ)) = m * π by field_simp]
    exact sin_nat_mul_pi m
  rw [hsn, mul_zero] at htel
  have hz : ∑ k ∈ range (N + 1), (cos (k * x) + cos ((k + 1 : ℕ) * x)) = 0 := by
    rcases mul_eq_zero.mp htel with h | h
    · exact h
    · exact absurd h hsin.ne'
  have hz' : ∑ k ∈ range (N + 1), (cos ((k : ℕ) * x) + cos (((k + 1 : ℕ) : ℝ) * x)) = 0 := hz
  rw [hz', zero_div]

/-- The weighted count `∑_{k=0}^{n} 1/cₖ = n` and `∑_{k=0}^{n} cos(2nkπ/n)/cₖ = n`. -/
theorem cheb_lobatto_cos_sum_zero {n : ℕ} (hn : 0 < n) (m : ℕ) (hm : m = 0 ∨ m = 2 * n) :
    ∑ k ∈ range (n + 1), cos ((m : ℝ) * (k * π / n)) / chebLobC n k = n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hone : ∀ k : ℕ, cos ((m : ℝ) * (k * π / (N + 1 : ℕ))) = 1 := by
    intro k
    rcases hm with rfl | rfl
    · simp
    · rw [show ((2 * (N + 1) : ℕ) : ℝ) * (k * π / (N + 1 : ℕ)) = (k : ℕ) * (2 * π) by
        push_cast; field_simp]
      exact cos_nat_mul_two_pi k
  simp only [hone]
  rw [cheb_lobatto_trapezoid]
  simp

/-- **HM, (13.33)**, p. 771 (corrected weights): for the `n + 1` extrema `z̄ₖ = cos(kπ/n)` of `Tₙ`
(`n ≥ 1`) and `i, j ≤ n`, `∑_{k=0}^{n} Tᵢ(z̄ₖ)Tⱼ(z̄ₖ)/cₖ` is `n` for `i = j ∈ {0, n}`, `n/2` for
`i = j ∈ {1, …, n − 1}` and `0` for `i ≠ j`, where `cₖ = 2` for `k ∈ {0, n}` and `1` otherwise. -/
theorem eq_13_33 {n i j : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    ∑ k ∈ range (n + 1), (T ℝ i).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) /
        chebLobC n k =
      if i ≠ j then 0 else if i = 0 ∨ i = n then (n : ℝ) else n / 2 := by
  set S : ℝ → ℝ := fun m => ∑ k ∈ range (n + 1), cos (m * (k * π / n)) / chebLobC n k with hS
  have hprod : ∀ k : ℕ, (T ℝ i).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) /
      chebLobC n k = (cos (((i + j : ℕ) : ℝ) * (k * π / n)) / chebLobC n k +
        cos (((i : ℝ) - j) * (k * π / n)) / chebLobC n k) / 2 := by
    intro k
    rw [Miao.NumericalMethods.ni_cheb_cos, Miao.NumericalMethods.ni_cheb_cos]
    push_cast
    rw [add_mul, sub_mul, cos_add, cos_sub]
    ring
  simp only [hprod]
  rw [← sum_div, sum_add_distrib]
  change (S ((i + j : ℕ) : ℝ) + S ((i : ℝ) - j)) / 2 = _
  have hneg : ∀ m, S (-m) = S m := fun m => by
    simp only [hS, neg_mul, cos_neg]
  have hdiff : ∀ a b : ℕ, a ≤ n → b ≤ n → a ≠ b → S ((a : ℝ) - b) = 0 := by
    intro a b ha hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · rw [show (a : ℝ) - b = -((b - a : ℕ) : ℝ) by push_cast [h.le]; ring, hneg]
      exact cheb_lobatto_cos_sum (by omega) (by omega)
    · rw [show (a : ℝ) - b = ((a - b : ℕ) : ℝ) by push_cast [h.le]; ring]
      exact cheb_lobatto_cos_sum (by omega) (by omega)
  have hS0 : S 0 = n := by
    have := cheb_lobatto_cos_sum_zero hn 0 (Or.inl rfl)
    simp only [Nat.cast_zero] at this
    exact this
  have hSm : ∀ m : ℕ, 0 < m → m < 2 * n → S m = 0 := fun m h1 h2 => cheb_lobatto_cos_sum h1 h2
  have hS2n : S ((2 * n : ℕ) : ℝ) = n := cheb_lobatto_cos_sum_zero hn _ (Or.inr rfl)
  split_ifs with h1 h2
  · rw [hdiff i j hi hj h1, hSm (i + j) (by omega) (by omega)]
    ring
  · push Not at h1; subst h1
    rw [sub_self, hS0]
    rcases h2 with h | h
    · rw [h, show ((0 + 0 : ℕ) : ℝ) = 0 by simp, hS0]; ring
    · rw [show i + i = 2 * n by omega, hS2n]; ring
  · push Not at h1 h2; subst h1
    rw [sub_self, hS0, hSm (i + i) (by omega) (by omega)]
    ring

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chebyshev regression

HM, §13.8.4, pp. 771–774. Zeros `z⁰ⱼ = cos((2j − 1)π/(2m))`, `j = 1, …, m`, of `Tₘ`
(`chebZ m j`, indexed by `j : Fin m`), and `cₖ = 1` for `k = 0`, `2` for `k > 0`.

* The continuous problem: for continuous `f` on `[−1, 1]` the minimiser of
  `I(γ) = ∫₋₁¹ (f − p_K)²/√(1 − z²) dz` has `γ₀ = b₀/π`, `γₖ = 2bₖ/π` (`cheb_ls_coeffs`).
* The Gauss–Chebyshev step: `bₖ = ∫ f Tₖ w` equals `(π/m)∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` for polynomial `f`
  with `deg f + k < 2m` (`cheb_gauss_rhs`).
* (13.35) (`chebCoef`): exactness, `γₖ = αₖ` whenever `f = ∑_{i ≤ K} αᵢTᵢ` and `m ≥ K + 1`
  (`eq_13_35_exact`); for `m = K + 1` the polynomial `p_K` interpolates `f` at the zeros
  (`eq_13_35_interp`).
* (13.36) (`chebLobCoef`): the Gauss–Lobatto version is exact for `f = ∑_{i < m} αᵢTᵢ`
  (`eq_13_36_exact`).
* **Algorithm 13.8.1** (`chebRegression`) on `[a, b]` through `ξ`: exact for polynomials of
  degree `≤ K` and interpolating for `m = K + 1` (`algorithm_13_8_1_exact`,
  `algorithm_13_8_1_interp`); (13.37)–(13.39), `γ = D T_{K,m} y` (`eq_13_39`).
* **Theorem 13.8.1** (truncation, `theorem_13_8_1`): if `f(z) = ∑ₖ γₖTₖ(z)` with `∑|γₖ| < ∞`,
  then `|f(z) − f_K(z)| ≤ ∑_{i > K} |γᵢ|` on `[−1, 1]`.

Correction: Theorem 13.8.1 claims the bound "for all `f(z)`". It needs `f` to equal its
Chebyshev series; with the coefficients `γₖ = (cₖ/π)∫ f Tₖ w` the indicator of `{0}` has all
`γₖ = 0` but `f(0) = 1` (`theorem_13_8_1_counterexample`).
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset MeasureTheory

/-- The zeros `z⁰ⱼ = cos((2j − 1)π/(2m))`, `j = 1, …, m`, of `Tₘ` (HM (13.29)), indexed by
`j : Fin m`. -/
noncomputable def chebZ (m : ℕ) (j : Fin m) : ℝ := Miao.NumericalMethods.ni_chebNode m (j + 1)

/-- The weight `cₖ` of HM (13.35): `1` for `k = 0`, `2` for `k > 0`. -/
noncomputable def chebCk (k : ℕ) : ℝ := if k = 0 then 1 else 2

/-- HM (13.32) over `j : Fin m`. -/
theorem cheb_orth_fin {m i k : ℕ} (hi : i < m) (hk : k < m) :
    ∑ j : Fin m, (T ℝ i).eval (chebZ m j) * (T ℝ k).eval (chebZ m j) =
      if i ≠ k then 0 else if i = 0 then (m : ℝ) else m / 2 := by
  rw [← Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hk]
  simp only [chebZ]
  rw [Fin.sum_univ_eq_sum_range (fun j => (T ℝ i).eval (Miao.NumericalMethods.ni_chebNode m
    (j + 1)) * (T ℝ k).eval (Miao.NumericalMethods.ni_chebNode m (j + 1))) m,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => (T ℝ i).eval
      (Miao.NumericalMethods.ni_chebNode m j) * (T ℝ k).eval
      (Miao.NumericalMethods.ni_chebNode m j)) 0 m 1]
  rfl

/-- `cₖ/m · (m or m/2) = 1`: the normalisation of (13.35). -/
theorem cheb_ck_norm {m k : ℕ} (hm : 0 < m) :
    chebCk k / m * (if k = 0 then (m : ℝ) else m / 2) = 1 := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold chebCk
  split_ifs <;> field_simp

/-- **HM, (13.35)**, p. 772: the Chebyshev coefficients `γₖ = (cₖ/m) ∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` on the
`m` zeros of `Tₘ`. -/
noncomputable def chebCoef (m : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / m * ∑ j : Fin m, f (chebZ m j) * (T ℝ k).eval (chebZ m j)

/-- HM, p. 771: for continuous `f` on `[−1, 1]`, `γ₀ = (1/π)∫ f T₀ w`, `γₖ = (2/π)∫ f Tₖ w`
minimises `I(γ) = ∫₋₁¹ (f(z) − ∑ₖ γₖTₖ(z))²/√(1 − z²) dz` (with `w = (1 − z²)^{−1/2}`). -/
theorem cheb_ls_coeffs {K : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (γ' : Fin (K + 1) → ℝ) :
    orthObj measureT f (fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z)
        (fun k => chebCk k / π * ∫ z, f z * (T ℝ (k : ℕ)).eval z ∂measureT) ≤
      orthObj measureT f (fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z) γ' := by
  have hT : ∀ k : ℕ, ContinuousOn (fun z => (T ℝ k).eval z) (Set.Icc (-1) 1) :=
    fun k => (T ℝ k).continuous.continuousOn
  have h := eq_13_20_orthogonal (μ := measureT) (f := f)
    (φ := fun (k : Fin (K + 1)) z => (T ℝ (k : ℕ)).eval z)
    (integrable_measureT (hf.pow 2)) (fun k => integrable_measureT (hf.mul (hT k)))
    (fun j k => integrable_measureT ((hT j).mul (hT k)))
    (fun j k hjk => integral_eval_T_real_mul_eval_T_real_measureT_of_ne
      (fun h => hjk (Fin.ext h)))
    (fun k => by
      unfold orthGram
      dsimp only
      rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hpos
      · rw [h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
        exact pi_ne_zero
      · rw [integral_T_real_mul_self_measureT_of_ne_zero (by omega)]; positivity) γ'
  convert h using 2
  funext k
  unfold orthRhs orthGram chebCk
  dsimp only
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | hpos
  · rw [h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
    simp only [↓reduceIte]
    ring
  · rw [integral_T_real_mul_self_measureT_of_ne_zero (by omega)]
    simp only [show (k : ℕ) ≠ 0 by omega, ↓reduceIte]
    field_simp

/-- HM, p. 772, the Gauss–Chebyshev step: for a polynomial `f` with `deg f + k < 2m`,
`bₖ = ∫ f Tₖ w = (π/m) ∑ⱼ f(z⁰ⱼ)Tₖ(z⁰ⱼ)` exactly. -/
theorem cheb_gauss_rhs {m k : ℕ} (hm : m ≠ 0) {P : ℝ[X]} (hP : (P * T ℝ k).degree < 2 * m) :
    ∫ z, P.eval z * (T ℝ k).eval z ∂measureT =
      π / m * ∑ i ∈ range m, P.eval (cos ((2 * i + 1) / (2 * m) * π)) *
        (T ℝ k).eval (cos ((2 * i + 1) / (2 * m) * π)) := by
  have := integral_eq_sumZeroes hm hP
  simp only [eval_mul] at this
  rw [this, sumZeroes]
  simp only [eval_mul]

/-- **HM, (13.35)**, p. 772, exactness: if `f = ∑_{i ≤ K} αᵢTᵢ` and `m ≥ K + 1`, the coefficients
(13.35) recover `γₖ = αₖ` for every `k ≤ K`. -/
theorem eq_13_35_exact {K m : ℕ} (hKm : K + 1 ≤ m) (α : ℕ → ℝ) {k : ℕ} (hk : k ≤ K) :
    chebCoef m (fun z => ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) k = α k := by
  unfold chebCoef
  have hsum : ∑ j : Fin m, (∑ i ∈ range (K + 1), α i * (T ℝ i).eval (chebZ m j)) *
      (T ℝ k).eval (chebZ m j) =
      α k * (if k = 0 then (m : ℝ) else m / 2) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, cheb_orth_fin (by omega) (by omega)]
      simp
    · intro i hi hik
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, cheb_orth_fin (by simp only [mem_range] at hi; omega) (by omega)]
      simp [hik]
    · intro h; simp only [mem_range] at h; omega
  rw [hsum, mul_comm (α k), ← mul_assoc, cheb_ck_norm (by omega), one_mul]

/-- **HM, (13.35)**, p. 772, interpolation: with `m = K + 1` nodes, `p_K = ∑_{k ≤ K} γₖTₖ`
reproduces `f` at every zero `z⁰ⱼ` of `Tₘ`. -/
theorem eq_13_35_interp {m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) (l : Fin m) :
    ∑ k ∈ range m, chebCoef m f k * (T ℝ k).eval (chebZ m l) = f (chebZ m l) := by
  set A : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun k j => chebCk k / m * (T ℝ (k : ℕ)).eval (chebZ m j) with hA
  set B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun j k => (T ℝ (k : ℕ)).eval (chebZ m j) with hB
  have hAB : A * B = 1 := by
    ext k i
    simp only [hA, hB, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, cheb_orth_fin k.isLt i.isLt]
    by_cases hki : k = i
    · subst hki; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact cheb_ck_norm hm
    · have : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
      simp [this, hki]
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  rw [← Fin.sum_univ_eq_sum_range (fun k => chebCoef m f k * (T ℝ k).eval (chebZ m l)) m]
  unfold chebCoef
  have : ∀ k : Fin m, chebCk k / m * (∑ j : Fin m, f (chebZ m j) * (T ℝ (k : ℕ)).eval
      (chebZ m j)) * (T ℝ (k : ℕ)).eval (chebZ m l) =
      ∑ j : Fin m, f (chebZ m j) * (B l k * A k j) := by
    intro k
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hA, hB, Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_comm]
  have h2 : ∀ j : Fin m, ∑ k : Fin m, f (chebZ m j) * (B l k * A k j) =
      f (chebZ m j) * (B * A) l j := by
    intro j; rw [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => h2 j), hBA]
  simp [Matrix.one_apply]

/-- **HM, (13.36)**, p. 772: the Gauss–Lobatto coefficients
`γ̄ₖ = (cₖ/m) ∑_{j=0}^{m} f(z̄ⱼ)Tₖ(z̄ⱼ)/dⱼ` with `z̄ⱼ = cos(jπ/m)`, `dⱼ = 2` for `j ∈ {0, m}`, `1`
otherwise. -/
noncomputable def chebLobCoef (m : ℕ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / m * ∑ j ∈ range (m + 1),
    f (cos (j * π / m)) * (T ℝ k).eval (cos (j * π / m)) / chebLobC m j

/-- HM, (13.36), p. 772, exactness: if `f = ∑_{i < m} αᵢTᵢ`, then `γ̄ₖ = αₖ` for every `k < m`. -/
theorem eq_13_36_exact {m : ℕ} (hm : 0 < m) (α : ℕ → ℝ) {k : ℕ} (hk : k < m) :
    chebLobCoef m (fun z => ∑ i ∈ range m, α i * (T ℝ i).eval z) k = α k := by
  unfold chebLobCoef
  have hsum : ∑ j ∈ range (m + 1), (∑ i ∈ range m, α i * (T ℝ i).eval (cos (j * π / m))) *
      (T ℝ k).eval (cos (j * π / m)) / chebLobC m j =
      α k * (if k = 0 then (m : ℝ) else m / 2) := by
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    have hterm : ∀ i, ∑ j ∈ range (m + 1), α i * (T ℝ i).eval (cos (j * π / m)) *
        (T ℝ k).eval (cos (j * π / m)) / chebLobC m j = α i * ∑ j ∈ range (m + 1),
        (T ℝ i).eval (cos (j * π / m)) * (T ℝ k).eval (cos (j * π / m)) / chebLobC m j :=
      fun i => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_eq_single k]
    · rw [eq_13_33 hm hk.le hk.le]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, show k ≠ m by omega, or_false]
    · intro i hi hik
      rw [eq_13_33 hm (by simp only [mem_range] at hi; omega) hk.le]
      simp [hik]
    · intro h; simp only [mem_range] at h; omega
  rw [hsum, mul_comm (α k), ← mul_assoc, cheb_ck_norm hm, one_mul]

/-- **Algorithm 13.8.1** (Chebyshev regression, HM, p. 772): for `f : [a, b] → ℝ`, degree `K` and
`m ≥ K + 1` zeros, `γₖ = (cₖ/m) ∑ⱼ f(ξ(z⁰ⱼ))Tₖ(z⁰ⱼ)`, `k = 0, …, K`. -/
noncomputable def chebRegression (a b : ℝ) (f : ℝ → ℝ) (K m : ℕ) (k : Fin (K + 1)) : ℝ :=
  chebCoef m (fun z => f (chebXi a b z)) k

/-- HM, Algorithm 13.8.1, p. 772: the algorithm is exact for polynomials of degree `≤ K`: if
`f(ξ(z)) = ∑_{i ≤ K} αᵢTᵢ(z)` on `[−1, 1]`, it returns `α₀, …, α_K`. -/
theorem algorithm_13_8_1_exact {a b : ℝ} {f : ℝ → ℝ} {K m : ℕ} (hKm : K + 1 ≤ m)
    (α : ℕ → ℝ) (hf : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      f (chebXi a b z) = ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) (k : Fin (K + 1)) :
    chebRegression a b f K m k = α k := by
  have hz : ∀ j : Fin m, chebZ m j ∈ Set.Icc (-1 : ℝ) 1 :=
    fun j => ⟨neg_one_le_cos _, cos_le_one _⟩
  have : chebRegression a b f K m k =
      chebCoef m (fun z => ∑ i ∈ range (K + 1), α i * (T ℝ i).eval z) k := by
    unfold chebRegression chebCoef
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by dsimp only; rw [hf _ (hz j)])
  rw [this, eq_13_35_exact hKm α (by omega)]

/-- HM, Algorithm 13.8.1, p. 772: with `m = K + 1`, the approximation
`f̂(x) = ∑ₖ γₖTₖ(ξ⁻¹(x))` interpolates `f` at the nodes `ξ(z⁰ⱼ)` (for `a < b`). -/
theorem algorithm_13_8_1_interp {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (K : ℕ)
    (l : Fin (K + 1)) :
    ∑ k : Fin (K + 1), chebRegression a b f K (K + 1) k *
        (T ℝ (k : ℕ)).eval (chebXiInv a b (chebXi a b (chebZ (K + 1) l))) =
      f (chebXi a b (chebZ (K + 1) l)) := by
  rw [(eq_13_28 hab).2.2.1]
  have := eq_13_35_interp (Nat.succ_pos K) (fun z => f (chebXi a b z)) l
  rw [← Fin.sum_univ_eq_sum_range (fun k => chebCoef (K + 1) (fun z => f (chebXi a b z)) k *
    (T ℝ k).eval (chebZ (K + 1) l)) (K + 1)] at this
  exact this

/-- HM, (13.37): the matrix `T_{K,m}` of `Tₖ(z⁰ⱼ)`, `k = 0, …, K`, `j = 1, …, m`. -/
noncomputable def chebTMatrix (K m : ℕ) : Matrix (Fin (K + 1)) (Fin m) ℝ :=
  Matrix.of fun k j => (T ℝ (k : ℕ)).eval (chebZ m j)

/-- HM, (13.38): `D = diag(1/m, 2/m, …, 2/m)`. -/
noncomputable def chebD (K m : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.diagonal fun k => chebCk k / m

/-- **HM, (13.39)**, p. 773: the coefficients of Algorithm 13.8.1 are `γ = D T_{K,m} y` with
`yⱼ = f(ξ(z⁰ⱼ))`. -/
theorem eq_13_39 (a b : ℝ) (f : ℝ → ℝ) (K m : ℕ) :
    chebRegression a b f K m =
      (chebD K m).mulVec ((chebTMatrix K m).mulVec fun j => f (chebXi a b (chebZ m j))) := by
  funext k
  rw [chebD, Matrix.mulVec_diagonal]
  simp only [chebRegression, chebCoef, chebTMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => mul_comm (f (chebXi a b (chebZ m j))) _)

/-- **Theorem 13.8.1** (Chebyshev Truncation Theorem, HM, p. 773): if `f(z) = ∑ₖ γₖTₖ(z)` on
`[−1, 1]` with `∑ₖ |γₖ| < ∞`, then `|f(z) − ∑_{k ≤ K} γₖTₖ(z)| ≤ ∑_{i > K} |γᵢ|`. -/
theorem theorem_13_8_1 {γ : ℕ → ℝ} (hγ : Summable fun k => |γ k|) {f : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) (hf : f z = ∑' k, γ k * (T ℝ k).eval z) (K : ℕ) :
    |f z - ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z| ≤ ∑' i, |γ (i + (K + 1))| := by
  have hTb : ∀ k : ℕ, |(T ℝ k).eval z| ≤ 1 := fun k => cheb_bounded k hz
  have hs : Summable fun k => γ k * (T ℝ k).eval z := by
    refine Summable.of_norm_bounded hγ (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hTb k)
  have hsplit := hs.sum_add_tsum_nat_add (K + 1)
  have htail : f z - ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z =
      ∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z := by
    rw [hf, ← hsplit]; ring
  rw [htail]
  have hγt : Summable fun i => |γ (i + (K + 1))| :=
    (summable_nat_add_iff (f := fun k => |γ k|) (K + 1)).mpr hγ
  have hnt : Summable fun i => ‖γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hγt
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hTb _)
  calc |∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z|
      = ‖∑' i, γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, ‖γ (i + (K + 1)) * (T ℝ (i + (K + 1) : ℕ)).eval z‖ := norm_tsum_le_tsum_norm hnt
    _ ≤ ∑' i, |γ (i + (K + 1))| := by
        refine hnt.tsum_le_tsum (fun i => ?_) hγt
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hTb _)

/-- The Chebyshev coefficients of HM (13.34)–(13.35) in integral form,
`γₖ(f) = (cₖ/π) ∫₋₁¹ f(z)Tₖ(z)/√(1 − z²) dz`. -/
noncomputable def chebIntCoef (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  chebCk k / π * ∫ z in (-1 : ℝ)..1, f z * (T ℝ k).eval z / √(1 - z ^ 2)

/-- **HM, Theorem 13.8.1**, p. 774, as printed ("for all `f(z)`") is false: the indicator `f` of
`{0}` has every coefficient `γₖ(f) = 0`, so the bound would give `|f(0) − f₀(0)| ≤ 0`, but
`f(0) = 1`. -/
theorem theorem_13_8_1_counterexample :
    ¬ ∀ (f : ℝ → ℝ) (K : ℕ) (z : ℝ), z ∈ Set.Icc (-1 : ℝ) 1 →
      |f z - ∑ k ∈ range (K + 1), chebIntCoef f k * (T ℝ k).eval z| ≤
        ∑' i, |chebIntCoef f (i + (K + 1))| := by
  intro h
  set f : ℝ → ℝ := Set.indicator {0} (fun _ => 1) with hf
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton)
  have hc : ∀ k, chebIntCoef f k = 0 := by
    intro k
    unfold chebIntCoef
    rw [intervalIntegral.integral_zero_ae, mul_zero]
    filter_upwards [hae] with x hx _
    rw [show f x = 0 from Set.indicator_of_notMem hx _]
    simp
  have := h f 0 0 ⟨by norm_num, by norm_num⟩
  simp only [hc, zero_mul, Finset.sum_const_zero, sub_zero, abs_zero, tsum_zero] at this
  simp [hf] at this
  norm_num at this

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Chebyshev evaluation and the Clenshaw algorithm

HM, §13.8.5, pp. 774–775. Both printed algorithms are wrong; the corrected versions are proved
to return `p_K(z) = ∑_{k=0}^{K} γₖTₖ(z)` and Lean counterexamples refute the printed ones.

* **Algorithm 13.8.2** (corrected, `chebEvalY`, `algorithm_13_8_2`): `y₁ = 1`, `y₂ = z`,
  `y_{k+1} = 2z y_k − y_{k−1}` for `k = 2, …, K`, and `p_K(z) = ∑_{k=0}^{K} γₖ y_{k+1}`; then
  `y_{k+1} = Tₖ(z)`. As printed the loop stops at `k = K − 1` and Step 3 returns
  `∑_{k=0}^{K} γₖ yₖ`, which uses an undefined `y₀` and is off by one
  (`algorithm_13_8_2_printed_counterexample`: `K = 1`, `γ = (0, 1)`, `z = 0` gives `1`, not `0`,
  whatever `y₀` is).
* **Algorithm 13.8.3** (Clenshaw, corrected, `clenshawY`, `algorithm_13_8_3`): `y_K = γ_K`,
  `y_{K+1} = y_{K+2} = 0`, `y_k = γₖ + 2z y_{k+1} − y_{k+2}` for `k = K − 1, …, 1`, and
  `p_K(z) = (γ₀ − y₂) + y₁ z`; proved via the invariant
  `p_K(z) = ∑_{j<k} γⱼTⱼ(z) + y_k T_k(z) − y_{k+1}T_{k−1}(z)` (`clenshaw_invariant`). As printed
  (`γ_{k+1}` for `γₖ`, starting at `k = K − 2`) it returns `γ₀ − γ₂` at `K = 2` for every `z`
  (`algorithm_13_8_3_printed`), so it fails at `γ = (0, 1, 0)`, `z = 1/2`
  (`algorithm_13_8_3_printed_counterexample`).

The FLOP counts are implementation claims and are not formalised.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Finset

/-- HM, Algorithm 13.8.2 (corrected), 0-based: `y_{k+1}` of the book is `chebEvalY z k`, with
`y₁ = 1`, `y₂ = z`, `y_{k+1} = 2z yₖ − y_{k−1}`. -/
noncomputable def chebEvalY (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | k + 2 => 2 * z * chebEvalY z (k + 1) - chebEvalY z k

/-- The recursion of Algorithm 13.8.2 produces `y_{k+1} = Tₖ(z)` (by (13.26c)). -/
theorem chebEvalY_eq (z : ℝ) : ∀ k : ℕ, chebEvalY z k = (T ℝ k).eval z
  | 0 => by simp [chebEvalY]
  | 1 => by simp [chebEvalY]
  | k + 2 => by
    rw [chebEvalY, chebEvalY_eq z (k + 1), chebEvalY_eq z k]
    push_cast
    rw [T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]

/-- **HM, Algorithm 13.8.2** (corrected), p. 774: Step 3 returns
`∑_{k=0}^{K} γₖ y_{k+1} = ∑_{k=0}^{K} γₖ Tₖ(z) = p_K(z)`. -/
theorem algorithm_13_8_2 (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) :
    ∑ k ∈ range (K + 1), γ k * chebEvalY z k = ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z :=
  sum_congr rfl (fun k _ => by rw [chebEvalY_eq])

/-- HM, Algorithm 13.8.2 as printed (1-based `y`): `y₀ = c` is undefined (any value),
`y₁ = 1`, `y₂ = z`, `y_{k+1} = 2z yₖ − y_{k−1}` only for `k ≤ K − 1`, other entries `0`. -/
noncomputable def chebEvalYPrinted (K : ℕ) (z c : ℝ) : ℕ → ℝ
  | 0 => c
  | 1 => 1
  | 2 => z
  | k + 3 => if k + 3 ≤ K then
      2 * z * chebEvalYPrinted K z c (k + 2) - chebEvalYPrinted K z c (k + 1) else 0

/-- **HM, Algorithm 13.8.2** as printed is wrong: for `K = 1`, `γ = (0, 1)` and `z = 0`, Step 3
returns `∑_{k=0}^{1} γₖ yₖ = 1` whatever the undefined `y₀` is, but `p₁(0) = T₁(0) = 0`. -/
theorem algorithm_13_8_2_printed_counterexample (c : ℝ) :
    ∑ k ∈ range 2, (if k = 1 then (1 : ℝ) else 0) * chebEvalYPrinted 1 0 c k = 1 ∧
      ∑ k ∈ range 2, (if k = 1 then (1 : ℝ) else 0) * (T ℝ k).eval 0 = 0 := by
  constructor
  · simp [chebEvalYPrinted]
  · simp

/-- HM, Algorithm 13.8.3 (corrected): `y_k = 0` for `k > K`, `y_K = γ_K`, and
`y_k = γₖ + 2z y_{k+1} − y_{k+2}` for `k < K`. -/
noncomputable def clenshawY (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  if K < k then 0 else if k = K then γ K else
    γ k + 2 * z * clenshawY γ K z (k + 1) - clenshawY γ K z (k + 2)
termination_by K + 1 - k

theorem clenshawY_gt {γ : ℕ → ℝ} {K : ℕ} {z : ℝ} {k : ℕ} (hk : K < k) :
    clenshawY γ K z k = 0 := by
  rw [clenshawY]; simp [hk]

theorem clenshawY_top (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) : clenshawY γ K z K = γ K := by
  rw [clenshawY]; simp

theorem clenshawY_step {γ : ℕ → ℝ} {K : ℕ} {z : ℝ} {k : ℕ} (hk : k < K) :
    clenshawY γ K z k = γ k + 2 * z * clenshawY γ K z (k + 1) - clenshawY γ K z (k + 2) := by
  rw [clenshawY]; simp [show ¬ K < k by omega, show k ≠ K by omega]

/-- The Clenshaw invariant (HM, p. 775): for `1 ≤ k ≤ K`,
`∑_{j ≤ K} γⱼTⱼ(z) = ∑_{j < k} γⱼTⱼ(z) + y_k T_k(z) − y_{k+1}T_{k−1}(z)`. -/
theorem clenshaw_invariant (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) :
    ∀ d k : ℕ, k + 1 + d = K →
      ∑ j ∈ range (K + 1), γ j * (T ℝ j).eval z =
        ∑ j ∈ range (k + 1), γ j * (T ℝ j).eval z +
          clenshawY γ K z (k + 1) * (T ℝ ((k + 1 : ℕ) : ℤ)).eval z -
          clenshawY γ K z (k + 2) * (T ℝ (k : ℤ)).eval z := by
  intro d
  induction d with
  | zero =>
    intro k hk
    subst hk
    rw [clenshawY_top, clenshawY_gt (by omega), sum_range_succ]
    ring
  | succ d ih =>
    intro k hk
    rw [ih (k + 1) (by omega), clenshawY_step (show k + 1 < K by omega), sum_range_succ]
    have hT : (T ℝ ((k + 1 + 1 : ℕ) : ℤ)).eval z =
        2 * z * (T ℝ ((k + 1 : ℕ) : ℤ)).eval z - (T ℝ (k : ℤ)).eval z := by
      rw [show ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
      push_cast
      ring_nf
    rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at *
    rw [show ((k + 2 : ℕ) : ℤ) = ((k + 1 + 1 : ℕ) : ℤ) by rfl, hT]
    ring

/-- **HM, Algorithm 13.8.3** (Clenshaw, corrected), p. 775: for `K ≥ 1`, Step 3 returns
`(γ₀ − y₂) + y₁ z = ∑_{k=0}^{K} γₖTₖ(z) = p_K(z)`. -/
theorem algorithm_13_8_3 (γ : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) (z : ℝ) :
    (γ 0 - clenshawY γ K z 2) + clenshawY γ K z 1 * z =
      ∑ k ∈ range (K + 1), γ k * (T ℝ k).eval z := by
  rw [clenshaw_invariant γ K z (K - 1) 0 (by omega)]
  simp
  ring

/-- HM, Algorithm 13.8.3 as printed: `y_K = γ_K`, the loop `k = K − 2, …, 1` sets
`y_k = γ_{k+1} + 2z y_{k+1} − y_{k+2}`, and every other entry is `0`. -/
noncomputable def clenshawYPrinted (γ : ℕ → ℝ) (K : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  if K < k then 0 else if k = K then γ K else if k + 2 ≤ K ∧ 1 ≤ k then
    γ (k + 1) + 2 * z * clenshawYPrinted γ K z (k + 1) - clenshawYPrinted γ K z (k + 2)
  else 0
termination_by K + 1 - k

/-- HM, Algorithm 13.8.3 as printed: at `K = 2` it returns `γ₀ − γ₂` for every `z`. -/
theorem algorithm_13_8_3_printed (γ : ℕ → ℝ) (z : ℝ) :
    (γ 0 - clenshawYPrinted γ 2 z 2) + clenshawYPrinted γ 2 z 1 * z = γ 0 - γ 2 := by
  have h1 : clenshawYPrinted γ 2 z 1 = 0 := by rw [clenshawYPrinted]; simp
  have h2 : clenshawYPrinted γ 2 z 2 = γ 2 := by rw [clenshawYPrinted]; simp
  rw [h1, h2]
  ring

/-- **HM, Algorithm 13.8.3** as printed is wrong: at `K = 2`, `γ = (0, 1, 0)` and `z = 1/2` it
returns `0`, but `p₂(1/2) = T₁(1/2) = 1/2`. -/
theorem algorithm_13_8_3_printed_counterexample :
    ((fun k : ℕ => if k = 1 then (1 : ℝ) else 0) 0 -
        clenshawYPrinted (fun k => if k = 1 then 1 else 0) 2 (1 / 2) 2) +
        clenshawYPrinted (fun k => if k = 1 then 1 else 0) 2 (1 / 2) 1 * (1 / 2) = 0 ∧
      ∑ k ∈ range 3, (if k = 1 then (1 : ℝ) else 0) * (T ℝ k).eval (1 / 2) = 1 / 2 := by
  constructor
  · rw [algorithm_13_8_3_printed (fun k => if k = 1 then (1 : ℝ) else 0) (1 / 2)]; simp
  · simp

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Multivariate extensions

HM, §13.9.1–13.9.3, pp. 777–783.

* §13.9.1: the tensor product basis (13.41) has `(1 + K)ᵈ` members (`multi_tensor_card`); the
  complete set `P_K^d` (exponents with `∑ kᵢ ≤ K`) has `C(d + K, K)` members
  (`multi_complete_card`), so `1 + d + d(d + 1)/2` for `K = 2` (`multi_complete_card_two`); for
  `d = K = 2` the sets have `6` and `9` members (`multi_example_counts`).
* §13.9.2, bilinear interpolation (13.42) (`bilinear`): it is the two-step tensor product of
  linear interpolations (`eq_13_42_two_step`), reproduces `f` at the four corners
  (`eq_13_42_corners`) and is the polynomial `c₀ + c₁(x₁ − x₁ᵢ) + c₂(x₂ − x₂ⱼ) +
  c₃(x₁ − x₁ᵢ)(x₂ − x₂ⱼ)` (`eq_13_42_coeffs`).
* §13.9.3: the Gram matrix of the 2-D least-squares problem is diagonal with `π²`, `π²/2`
  (exactly one index `0`) and `π²/4` (`cheb2_gram`); the coefficients (13.43) are exact for
  tensor polynomials of degree `≤ K` in each variable (`eq_13_43_exact`); (13.44)
  `Γ = D T F T′ D` (`eq_13_44`); the `d`-dimensional formula (13.45) is exact on the tensor basis
  and its combinations (`eq_13_45_basis`, `eq_13_45_exact`).

Corrections. The Gram diagonal is printed as `π²/2` for `i = j = 2, …, 3 + K` and `π²/4` for
`i = j = 4 + K, …, (1 + K)²` with `i = 1 + r₂ + r₁(1 + K)`; the `π²/2` entries are those with
exactly one of `r₁, r₂` zero, which are not contiguous: at `K = 1` the index `4 ≤ 3 + K` is
`(r₁, r₂) = (1, 1)`, whose entry is `π²/4` (`cheb2_gram_printed_counterexample`). The count
`C(d + K, K)` for general `K` is not in the book (it cites Judd for `K = 2`).
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- **HM, p. 778**: the tensor product basis (13.41) with `K + 1` polynomials in each of `d`
variables has `(1 + K)ᵈ` members. -/
theorem multi_tensor_card (d K : ℕ) : Fintype.card (Fin d → Fin (K + 1)) = (1 + K) ^ d := by
  simp [add_comm]

/-- HM, p. 778: the exponent vectors `(k₁, …, k_d)` of the complete set of polynomials
`P_K^d`, `∑ kᵢ ≤ K`. -/
def multiComplete (d K : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ => range (K + 1)).filter fun k => ∑ i, k i ≤ K

/-- HM, p. 778: the complete set `P_K^d` has `C(d + K, K)` members (by stars and bars, via the
slack variable `K − ∑ kᵢ`). -/
theorem multi_complete_card (d K : ℕ) : (multiComplete d K).card = (d + K).choose K := by
  have hpi : (piAntidiag (univ : Finset (Fin (d + 1))) K).card = (d + K).choose K := by
    have h1 := card_finsuppAntidiag_nat_eq_choose (s := (univ : Finset (Fin (d + 1)))) K
    rw [finsuppAntidiag, card_map, card_attach] at h1
    rw [h1, card_univ, Fintype.card_fin]
    congr 1; omega
  rw [← hpi]
  refine card_bij' (fun k _ => Fin.snoc k (K - ∑ i, k i)) (fun g _ => Fin.init g) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [multiComplete, mem_filter] at hk
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega
  · intro g hg
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hg
    rw [Fin.sum_univ_castSucc] at hg
    simp only [multiComplete, mem_filter, Fintype.mem_piFinset, mem_range, Fin.init]
    refine ⟨fun i => ?_, by omega⟩
    have : g i.castSucc ≤ ∑ j : Fin d, g j.castSucc :=
      single_le_sum (f := fun j : Fin d => g j.castSucc) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    omega
  · intro k _
    exact Fin.init_snoc _ _
  · intro g hg
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hg
    rw [Fin.sum_univ_castSucc] at hg
    have hlast : K - ∑ i, Fin.init g i = g (Fin.last d) := by
      simp only [Fin.init]; omega
    rw [hlast]
    exact Fin.snoc_init_self g

/-- **HM, p. 778**: for `K = 2` the complete set has `1 + d + d(d + 1)/2` members. -/
theorem multi_complete_card_two (d : ℕ) :
    (multiComplete d 2).card = 1 + d + d * (d + 1) / 2 := by
  rw [multi_complete_card, Nat.choose_two_right]
  have h : (d + 2) * (d + 2 - 1) = d * (d + 1) + 2 * (d + 1) := by
    rw [show d + 2 - 1 = d + 1 by omega]; ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]
  omega

/-- HM, p. 778: for `d = K = 2` the complete set `P₂²` has 6 members and the tensor product set
`Φ` has 9. -/
theorem multi_example_counts :
    (multiComplete 2 2).card = 6 ∧ Fintype.card (Fin 2 → Fin 3) = 9 := by
  refine ⟨by rw [multi_complete_card_two], by simp⟩

/-- HM, (13.42), p. 780: the bilinear interpolant on `[x₁ᵢ, x₁ᵢ₊₁] × [x₂ⱼ, x₂ⱼ₊₁]` with corner
values `f₀₀ = f(x₁ᵢ, x₂ⱼ)`, `f₁₀ = f(x₁ᵢ₊₁, x₂ⱼ)`, `f₀₁ = f(x₁ᵢ, x₂ⱼ₊₁)`,
`f₁₁ = f(x₁ᵢ₊₁, x₂ⱼ₊₁)`. -/
noncomputable def bilinear (u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) : ℝ :=
  (u₁ - x₁) / (u₁ - u₀) * ((v₁ - x₂) / (v₁ - v₀)) * f₀₀ +
    (x₁ - u₀) / (u₁ - u₀) * ((v₁ - x₂) / (v₁ - v₀)) * f₁₀ +
    (u₁ - x₁) / (u₁ - u₀) * ((x₂ - v₀) / (v₁ - v₀)) * f₀₁ +
    (x₁ - u₀) / (u₁ - u₀) * ((x₂ - v₀) / (v₁ - v₀)) * f₁₁

/-- HM, p. 780: (13.42) is the interpolation in `x₂` of the two interpolations in `x₁`,
`f̂(x₁, x₂) = L₂,₀(x₂) f̂(x₁, x₂ⱼ) + L₂,₁(x₂) f̂(x₁, x₂ⱼ₊₁)`. -/
theorem eq_13_42_two_step (u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ =
      (v₁ - x₂) / (v₁ - v₀) * ((u₁ - x₁) / (u₁ - u₀) * f₀₀ + (x₁ - u₀) / (u₁ - u₀) * f₁₀) +
      (x₂ - v₀) / (v₁ - v₀) * ((u₁ - x₁) / (u₁ - u₀) * f₀₁ + (x₁ - u₀) / (u₁ - u₀) * f₁₁) := by
  unfold bilinear; ring

/-- HM, p. 780: the bilinear interpolant reproduces `f` at the four corners. -/
theorem eq_13_42_corners {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₀ v₀ = f₀₀ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₁ v₀ = f₁₀ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₀ v₁ = f₀₁ ∧
      bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ u₁ v₁ = f₁₁ := by
  have hu' : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hv' : v₁ - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold bilinear
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [div_self hu', div_self hv']

/-- HM, p. 779: (13.42) is the bilinear polynomial
`p₂ⁱʲ(x) = c₀ + c₁(x₁ − x₁ᵢ) + c₂(x₂ − x₂ⱼ) + c₃(x₁ − x₁ᵢ)(x₂ − x₂ⱼ)` with `c₀ = f₀₀`,
`c₁ = (f₁₀ − f₀₀)/h₁`, `c₂ = (f₀₁ − f₀₀)/h₂`, `c₃ = (f₁₁ − f₁₀ − f₀₁ + f₀₀)/(h₁h₂)`. -/
theorem eq_13_42_coeffs {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ : ℝ) :
    bilinear u₀ u₁ v₀ v₁ f₀₀ f₁₀ f₀₁ f₁₁ x₁ x₂ =
      f₀₀ + (f₁₀ - f₀₀) / (u₁ - u₀) * (x₁ - u₀) + (f₀₁ - f₀₀) / (v₁ - v₀) * (x₂ - v₀) +
        (f₁₁ - f₁₀ - f₀₁ + f₀₀) / ((u₁ - u₀) * (v₁ - v₀)) * (x₁ - u₀) * (x₂ - v₀) := by
  have hu' : u₁ - u₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hv' : v₁ - v₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  unfold bilinear
  field_simp
  ring

/-- The one-dimensional Chebyshev Gram entry `∫₋₁¹ T_r T_k /√(1 − z²) dz` of HM p. 782. -/
noncomputable def chebGram1 (r k : ℕ) : ℝ :=
  ∫ z in (-1 : ℝ)..1, (T ℝ r).eval z * (T ℝ k).eval z / √(1 - z ^ 2)

/-- HM, p. 782: the entry `a_{ij} = ∫ T_{r₁}T_{k₁}/√(1 − z₁²) (∫ T_{r₂}T_{k₂}/√(1 − z₂²) dz₂) dz₁`
of the 2-D normal equations, `i = 1 + r₂ + r₁(1 + K)`, `j = 1 + k₂ + k₁(1 + K)`. -/
noncomputable def chebGram2 (r₁ r₂ k₁ k₂ : ℕ) : ℝ :=
  ∫ z₁ in (-1 : ℝ)..1, (T ℝ r₁).eval z₁ * (T ℝ k₁).eval z₁ / √(1 - z₁ ^ 2) *
    ∫ z₂ in (-1 : ℝ)..1, (T ℝ r₂).eval z₂ * (T ℝ k₂).eval z₂ / √(1 - z₂ ^ 2)

/-- **HM, p. 782** (corrected): the 2-D Gram matrix is diagonal, with entry `π²` at
`r₁ = r₂ = 0`, `π²/2` when exactly one of `r₁, r₂` is `0`, and `π²/4` when neither is. -/
theorem cheb2_gram (r₁ r₂ k₁ k₂ : ℕ) :
    chebGram2 r₁ r₂ k₁ k₂ = if r₁ ≠ k₁ ∨ r₂ ≠ k₂ then 0 else
      if r₁ = 0 ∧ r₂ = 0 then π ^ 2 else if r₁ = 0 ∨ r₂ = 0 then π ^ 2 / 2 else π ^ 2 / 4 := by
  have hprod : chebGram2 r₁ r₂ k₁ k₂ = chebGram1 r₁ k₁ * chebGram1 r₂ k₂ := by
    unfold chebGram2 chebGram1; exact intervalIntegral.integral_mul_const _ _
  rw [hprod]
  unfold chebGram1
  rw [eq_13_31, eq_13_31]
  rcases eq_or_ne r₁ k₁ with h1 | h1 <;> rcases eq_or_ne r₂ k₂ with h2 | h2
  · subst h1 h2
    by_cases a : r₁ = 0 <;> by_cases b : r₂ = 0 <;> simp [a, b] <;> ring
  · simp [h2]
  · simp [h1]
  · simp [h1]

/-- **HM, p. 782**, the printed index ranges are wrong: at `K = 1` the index
`i = 1 + r₂ + r₁(1 + K) = 4` lies in the printed range `2, …, 3 + K` of `π²/2`, but it is
`(r₁, r₂) = (1, 1)` and its entry is `π²/4`. -/
theorem cheb2_gram_printed_counterexample :
    (1 + 1 + 1 * (1 + 1) = 4 ∧ 2 ≤ 4 ∧ 4 ≤ 3 + 1) ∧ chebGram2 1 1 1 1 = π ^ 2 / 4 ∧
      π ^ 2 / 4 ≠ π ^ 2 / 2 := by
  refine ⟨by norm_num, by rw [cheb2_gram]; simp, ?_⟩
  have : 0 < π ^ 2 := by positivity
  intro h; linarith

/-- The weight `c_r` of HM (13.43): `2` for `r = 0`, `1` otherwise. -/
noncomputable def chebC43 (r : ℕ) : ℝ := if r = 0 then 2 else 1

/-- **HM, (13.43)**, p. 782: the 2-D Chebyshev coefficients
`γ_{r₁r₂} = 4/(c_{r₁}c_{r₂}m²) ∑_{k₁}∑_{k₂} T_{r₁}(z⁰_{k₁})T_{r₂}(z⁰_{k₂}) f(z⁰_{k₁}, z⁰_{k₂})`. -/
noncomputable def cheb2Coef (m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : ℕ) : ℝ :=
  4 / (chebC43 r₁ * chebC43 r₂ * m ^ 2) * ∑ k₁ : Fin m, ∑ k₂ : Fin m,
    (T ℝ r₁).eval (chebZ m k₁) * (T ℝ r₂).eval (chebZ m k₂) * f (chebZ m k₁) (chebZ m k₂)

/-- (13.43) as two one-dimensional coefficients (13.35), the inner in `z₂`. -/
theorem cheb2Coef_nested (m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : ℕ) :
    cheb2Coef m f r₁ r₂ = chebCoef m (fun z₁ => chebCoef m (fun z₂ => f z₁ z₂) r₂) r₁ := by
  have hc : 4 / (chebC43 r₁ * chebC43 r₂ * (m : ℝ) ^ 2) = chebCk r₁ / m * (chebCk r₂ / m) := by
    unfold chebC43 chebCk
    split_ifs <;> ring
  unfold cheb2Coef chebCoef
  dsimp only
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k₁ _ => ?_)
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k₂ _ => ?_)
  ring

/-- **HM, (13.43)**, p. 782, exactness: if `f(z₁, z₂) = ∑_{i₁, i₂ ≤ K} α_{i₁i₂}T_{i₁}(z₁)T_{i₂}(z₂)`
and `m ≥ K + 1`, then `γ_{r₁r₂} = α_{r₁r₂}` for `r₁, r₂ ≤ K`. -/
theorem eq_13_43_exact {K m : ℕ} (hKm : K + 1 ≤ m) (α : ℕ → ℕ → ℝ) {r₁ r₂ : ℕ}
    (h₁ : r₁ ≤ K) (h₂ : r₂ ≤ K) :
    cheb2Coef m (fun z₁ z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
      α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) r₁ r₂ = α r₁ r₂ := by
  rw [cheb2Coef_nested]
  have hinner : ∀ z₁ : ℝ, chebCoef m (fun z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
      α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) r₂ =
      ∑ i₁ ∈ range (K + 1), α i₁ r₂ * (T ℝ i₁).eval z₁ := by
    intro z₁
    have e : (fun z₂ => ∑ i₁ ∈ range (K + 1), ∑ i₂ ∈ range (K + 1),
        α i₁ i₂ * (T ℝ i₁).eval z₁ * (T ℝ i₂).eval z₂) =
        fun z₂ => ∑ i₂ ∈ range (K + 1), (∑ i₁ ∈ range (K + 1), α i₁ i₂ * (T ℝ i₁).eval z₁) *
          (T ℝ i₂).eval z₂ := by
      funext z₂
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i₂ _ => by rw [Finset.sum_mul])
    rw [e, eq_13_35_exact hKm _ h₂]
  simp_rw [hinner]
  exact eq_13_35_exact hKm (fun i₁ => α i₁ r₂) h₁

/-- **HM, (13.44)**, p. 783: with `F_{k₁k₂} = f(z⁰_{k₁}, z⁰_{k₂})`, the coefficient matrix of
(13.43) is `Γ = D T_{K,m} F T_{K,m}′ D`. -/
theorem eq_13_44 (K m : ℕ) (f : ℝ → ℝ → ℝ) (r₁ r₂ : Fin (K + 1)) :
    (chebD K m * chebTMatrix K m * Matrix.of (fun k₁ k₂ => f (chebZ m k₁) (chebZ m k₂)) *
      (chebTMatrix K m).transpose * chebD K m) r₁ r₂ = cheb2Coef m f r₁ r₂ := by
  rw [cheb2Coef_nested]
  have hDT : chebD K m * chebTMatrix K m =
      Matrix.of (fun (k : Fin (K + 1)) (j : Fin m) =>
        chebCk (k : ℕ) / m * (T ℝ (k : ℕ)).eval (chebZ m j)) := by
    ext k j
    simp [chebD, chebTMatrix, Matrix.diagonal_mul]
  rw [hDT, chebD, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, chebTMatrix, chebCoef]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
  ring

/-- **HM, (13.45)**, p. 783: the `d`-dimensional coefficients
`γ_r = 2ᵈ/(c_{r₁}⋯c_{r_d} mᵈ) ∑_{k} T_{r₁}(z⁰_{k₁})⋯T_{r_d}(z⁰_{k_d}) f(z⁰_{k₁}, …, z⁰_{k_d})`,
written with `2ᵈ/(c_{r₁}⋯c_{r_d}) = ∏ⱼ chebCk(rⱼ)`. -/
noncomputable def chebDCoef (d m : ℕ) (f : (Fin d → ℝ) → ℝ) (r : Fin d → ℕ) : ℝ :=
  (∏ j, chebCk (r j)) / (m : ℝ) ^ d * ∑ k : Fin d → Fin m,
    (∏ j, (T ℝ (r j)).eval (chebZ m (k j))) * f fun j => chebZ m (k j)

/-- **HM, (13.45)**, p. 783, on the tensor basis: for `s` with all `sⱼ < m` and `r` with all
`rⱼ < m`, the coefficient of `∏ⱼ T_{sⱼ}(zⱼ)` is `1` at `r = s` and `0` otherwise. -/
theorem eq_13_45_basis {d m : ℕ} (hm : 0 < m) {r s : Fin d → ℕ} (hr : ∀ j, r j < m)
    (hs : ∀ j, s j < m) :
    chebDCoef d m (fun z => ∏ j, (T ℝ (s j)).eval (z j)) r = if r = s then 1 else 0 := by
  unfold chebDCoef
  have hsum : ∑ k : Fin d → Fin m, (∏ j, (T ℝ (r j)).eval (chebZ m (k j))) *
      ∏ j, (T ℝ (s j)).eval (chebZ m (k j)) =
      ∏ j, ∑ k : Fin m, (T ℝ (r j)).eval (chebZ m k) * (T ℝ (s j)).eval (chebZ m k) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← Finset.prod_mul_distrib]
  rw [hsum]
  simp_rw [fun j => cheb_orth_fin (hr j) (hs j)]
  have hp : (m : ℝ) ^ d = ∏ _j : Fin d, (m : ℝ) := by simp
  rw [div_eq_mul_inv, hp, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  split_ifs with hrs
  · subst hrs
    refine Finset.prod_eq_one (fun j _ => ?_)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [← div_eq_mul_inv]
    exact cheb_ck_norm hm
  · obtain ⟨j, hj⟩ : ∃ j, r j ≠ s j := by
      by_contra h; push Not at h; exact hrs (funext h)
    exact Finset.prod_eq_zero (mem_univ j) (by simp [hj])

/-- **HM, (13.45)**, p. 783, exactness: if `f(z) = ∑_{s} α_s ∏ⱼ T_{sⱼ}(zⱼ)` over exponents
`sⱼ ≤ K`, `m ≥ K + 1`, then `γ_r = α_r` for every `r` with `rⱼ ≤ K`. -/
theorem eq_13_45_exact {d K m : ℕ} (hKm : K + 1 ≤ m) (α : (Fin d → Fin (K + 1)) → ℝ)
    (r : Fin d → Fin (K + 1)) :
    chebDCoef d m (fun z => ∑ s, α s * ∏ j, (T ℝ (s j : ℕ)).eval (z j))
      (fun j => (r j : ℕ)) = α r := by
  have hlin : chebDCoef d m (fun z => ∑ s, α s * ∏ j, (T ℝ (s j : ℕ)).eval (z j))
      (fun j => (r j : ℕ)) = ∑ s, α s *
        chebDCoef d m (fun z => ∏ j, (T ℝ (s j : ℕ)).eval (z j)) (fun j => (r j : ℕ)) := by
    unfold chebDCoef
    dsimp only
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  rw [hlin, Finset.sum_eq_single r]
  · rw [eq_13_45_basis (by omega) (fun j => by omega) (fun j => by omega)]; simp
  · intro s _ hs
    rw [eq_13_45_basis (by omega) (fun j => by omega) (fun j => by omega)]
    have : (fun j => (r j : ℕ)) ≠ fun j => (s j : ℕ) := by
      intro h; apply hs; funext j; exact Fin.ext (congrFun h j).symm
    simp [this]
  · intro h; exact absurd (mem_univ r) h

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Smolyak polynomial

HM, §13.9.4, pp. 783–787.

* The grid: `m₁ = 1`, `mᵢ = 2^{i−1} + 1` (13.46) (`smolM`, `smolyak_m_values`); `Gⁱ`, the
  extrema of `T_{mᵢ−1}` (`smolG`), has `mᵢ` points (`smolyak_G_card`); `G¹ = {0}`,
  `G² = {−1, 0, 1}`, `G³ = {−1, −√2/2, 0, √2/2, 1}` (`smolyak_G1`, `smolyak_G2`, `smolyak_G3`);
  the grids are nested, `Gⁱ ⊆ Gⁱ⁺¹` (`smolyak_G_nested`), because every `Gⁱ` is a set of
  extrema of a finer level (`smolyak_G_eq_level`).
* (13.48): `H^{d,λ}` (`smolH`); `H^{1,λ} = G^{1+λ}` (`smolyak_H1`); for `d = λ = 2` the index
  vectors are `(1, 3), (2, 2), (3, 1)` (`smolyak_H22_indices`) and (13.49) has 13 points, against
  25 for `G³ × G³` (`eq_13_49`).
* (13.51): the weights `(−1)^{d+λ−|i|} C(d − 1, d + λ − |i|)` are `−1` for `|i| = 3` and `1` for
  `|i| = 4` at `d = λ = 2` (`eq_13_51_weights`); combining the five tensor polynomials
  `pⁱ` (13.50) with these weights leaves each of the 13 terms `T_{l₁}T_{l₂}` listed on p. 787 once
  and cancels every other (`eq_13_51_terms`).
* (13.53): the 13 × 13 system on `H^{2,2}` is uniquely solvable (`eq_13_53_unisolvent`,
  `eq_13_53`), proved from the discrete orthogonality on the Gauss–Lobatto points
  (`smolyak_lobatto_unisolvent`); the 13 terms contain every `T_aT_b` with `a + b ≤ 2`, so the
  Smolyak interpolant reproduces those (`smolyak_exact_two`), the `d = λ = 2` instance of
  Barthelmann–Novak–Ritter, Theorem 4 (general case beyond the text, not formalised).

Corrections (all in the worked example). `i₂ = 2` gives `m_{i₂} = 3`, not `2`; `(i₁, i₂) = (2, 2)`
gives `m = 3, 3`, not `1, 3`; `(3, 1)` gives `5, 1`, not `1, 1` (`smolyak_m_values`). In `p^{2,1}`
the term `γ₂,₀T₂(z₁)T₁(z₂)` is `γ₂,₀T₂(z₁)T₀(z₂)`, and in `p^{2,2}` the term `γ₁,₂T₁(z₁)T₁(z₂)` is
`γ₁,₂T₁(z₁)T₂(z₂)` (`smolyak_p_indices`). In (13.50) the last sum starts at `l_d = 0`, not `1`.
"For `d = 1`, `H^{1,λ} = G^{m_{1+λ}}`" should read `G^{1+λ}`.
-/

namespace HM.FunctionApproximation

open Polynomial Polynomial.Chebyshev Real Finset

/-- HM, (13.46), p. 783: `m₁ = 1` and `mᵢ = 2^{i−1} + 1` for `i ≥ 2`. -/
def smolM (i : ℕ) : ℕ := if i ≤ 1 then 1 else 2 ^ (i - 1) + 1

/-- HM, p. 783–784, the worked example: `m₁ = 1`, `m₂ = 3`, `m₃ = 5`, `m₄ = 9`. -/
theorem smolyak_m_values : smolM 1 = 1 ∧ smolM 2 = 3 ∧ smolM 3 = 5 ∧ smolM 4 = 9 := by decide

/-- HM, (13.47), p. 784: `G¹ = {0}` and, for `i ≥ 2`, `Gⁱ` is the set of the `mᵢ` extrema
`cos(kπ/(mᵢ − 1))` of `T_{mᵢ−1}`. -/
noncomputable def smolG (i : ℕ) : Finset ℝ :=
  if i ≤ 1 then {0} else
    (range (smolM i)).image fun k : ℕ => cos ((k : ℝ) * π / (smolM i - 1 : ℕ))

/-- The indices on level `L` (the grid `cos(kπ/2^{L−1})`, `k = 0, …, 2^{L−1}`) of the points of
`Gⁱ`, `i ≤ L`. -/
def smolIdx (L i : ℕ) : Finset ℕ :=
  if i ≤ 1 then {2 ^ (L - 2)} else (range (smolM i)).image fun k => k * 2 ^ (L - i)

/-- The level-`L` grid point `cos(kπ/2^{L−1})`. -/
noncomputable def smolPt (L k : ℕ) : ℝ := cos (k * π / (2 ^ (L - 1) : ℕ))

/-- HM, p. 784: each `Gⁱ` (`1 ≤ i ≤ L`, `L ≥ 2`) consists of points of the level-`L` grid. -/
theorem smolyak_G_eq_level {L i : ℕ} (hL : 2 ≤ L) (hi : 1 ≤ i) (hiL : i ≤ L) :
    smolG i = (smolIdx L i).image (smolPt L) := by
  unfold smolG smolIdx
  split_ifs with h
  · have hi1 : i = 1 := by omega
    rw [image_singleton]
    congr 1
    unfold smolPt
    rw [show ((2 ^ (L - 2) : ℕ) : ℝ) * π / ((2 ^ (L - 1) : ℕ) : ℝ) = π / 2 by
      rw [show L - 1 = (L - 2) + 1 by omega]
      push_cast
      field_simp
      ring, cos_pi_div_two]
  · rw [image_image]
    refine image_congr (fun k _ => ?_)
    unfold smolPt smolM
    simp only [h, ↓reduceIte, Nat.add_sub_cancel, Function.comp_apply]
    congr 1
    rw [show L - 1 = (L - i) + (i - 1) by omega]
    push_cast
    rw [pow_add]
    field_simp

/-- **HM, p. 784**: the grids are nested, `Gⁱ ⊆ Gⁱ⁺¹` (`i ≥ 1`). -/
theorem smolyak_G_nested {i : ℕ} (hi : 1 ≤ i) : smolG i ⊆ smolG (i + 1) := by
  rw [smolyak_G_eq_level (L := i + 1) (by omega) hi (by omega),
    smolyak_G_eq_level (L := i + 1) (by omega) (by omega) le_rfl]
  apply image_subset_image
  intro k hk
  unfold smolIdx at hk ⊢
  simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
    image_id', mem_range] at hk ⊢
  unfold smolM
  simp only [show ¬ (i + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
  split_ifs at hk with h
  · rw [mem_singleton] at hk
    subst hk
    have : 2 ^ (i + 1 - 2) < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · obtain ⟨k', hk', rfl⟩ := mem_image.mp hk
    rw [mem_range] at hk'
    unfold smolM at hk'
    simp only [h, ↓reduceIte] at hk'
    rw [show i + 1 - i = 1 by omega, pow_one]
    have : 2 ^ i = 2 ^ (i - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega

/-- HM, p. 784: `Gⁱ` has `mᵢ` points (an odd number). -/
theorem smolyak_G_card (i : ℕ) : (smolG i).card = smolM i := by
  unfold smolG
  split_ifs with h
  · simp [smolM, h]
  · rw [card_image_of_injOn, card_range]
    have hn : smolM i - 1 ≠ 0 := by unfold smolM; simp [h]
    have hinj := Miao.NumericalMethods.ni_cheb_extrema_injOn hn
    have hr : smolM i - 1 + 1 = smolM i := by unfold smolM; simp [h]
    rw [hr] at hinj
    intro a ha b hb hab
    apply hinj ha hb
    simp only at hab ⊢
    rw [show π * a / ((smolM i - 1 : ℕ) : ℝ) = a * π / ((smolM i - 1 : ℕ) : ℝ) by ring,
      show π * b / ((smolM i - 1 : ℕ) : ℝ) = b * π / ((smolM i - 1 : ℕ) : ℝ) by ring]
    exact hab

/-- HM, p. 784: `G¹ = {0}`. -/
theorem smolyak_G1 : smolG 1 = {0} := by simp [smolG]

/-- HM, p. 784: `G² = {−1, 0, 1}`. -/
theorem smolyak_G2 (x : ℝ) : x ∈ smolG 2 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  simp only [smolG, smolM, show ¬ (2 ≤ 1) by norm_num, ↓reduceIte, mem_image, mem_range]
  norm_num
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · right; right; simp
    · right; left; simp
    · left; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨0, by norm_num, by simp⟩

/-- HM, p. 784: `G³ = {−1, −√2/2, 0, √2/2, 1}`. -/
theorem smolyak_G3 (x : ℝ) :
    x ∈ smolG 3 ↔ x = -1 ∨ x = -(√2 / 2) ∨ x = 0 ∨ x = √2 / 2 ∨ x = 1 := by
  simp only [smolG, smolM, show ¬ (3 ≤ 1) by norm_num, ↓reduceIte, mem_image, mem_range]
  norm_num
  have c3 : cos (3 * π / 4) = -(√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · simp
    · simp [cos_pi_div_four]
    · simp [show 2 * π / 4 = π / 2 by ring]
    · simp [c3]
    · simp [show 4 * π / 4 = π by ring]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨4, by norm_num, by simp [show 4 * π / 4 = π by ring]⟩
    · exact ⟨3, by norm_num, by simpa using c3⟩
    · exact ⟨2, by norm_num, by simp [show 2 * π / 4 = π / 2 by ring]⟩
    · exact ⟨1, by norm_num, by simp [cos_pi_div_four]⟩
    · exact ⟨0, by norm_num, by simp⟩

/-- HM, (13.48), p. 784: the Smolyak grid
`H^{d,λ} = ⋃_{|i| = d+λ} G^{i₁} × ⋯ × G^{i_d}` (indices `iⱼ ≥ 1`). -/
noncomputable def smolH (d lam : ℕ) : Finset (Fin d → ℝ) :=
  ((Fintype.piFinset fun _ => Icc 1 (lam + 1)).filter fun i => ∑ j, i j = d + lam).biUnion
    fun i => Fintype.piFinset fun j => smolG (i j)

/-- HM, p. 784 (corrected): `H^{1,λ} = G^{1+λ}`. -/
theorem smolyak_H1 (lam : ℕ) (x : Fin 1 → ℝ) : x ∈ smolH 1 lam ↔ x 0 ∈ smolG (1 + lam) := by
  simp only [smolH, mem_biUnion, mem_filter, Fintype.mem_piFinset, mem_Icc, Fin.sum_univ_one,
    Fin.forall_fin_one]
  constructor
  · rintro ⟨i, ⟨-, hi⟩, hx⟩
    rwa [← hi]
  · intro hx
    exact ⟨fun _ => 1 + lam, by simp [add_comm], hx⟩

/-- HM, p. 784: for `d = λ = 2` the index vectors of (13.48) are `(1, 3)`, `(2, 2)`, `(3, 1)`. -/
theorem smolyak_H22_indices :
    (Fintype.piFinset fun _ : Fin 2 => Icc 1 3).filter (fun i => ∑ j, i j = 2 + 2) =
      {![1, 3], ![2, 2], ![3, 1]} := by
  decide

/-- The index form of (13.49) on the level-3 grid `cos(kπ/4)`. -/
def smolH22Idx : Finset (ℕ × ℕ) :=
  (smolIdx 3 1 ×ˢ smolIdx 3 3) ∪ (smolIdx 3 2 ×ˢ smolIdx 3 2) ∪ (smolIdx 3 3 ×ˢ smolIdx 3 1)

theorem smolyak_pt_injOn : Set.InjOn (smolPt 3) (range 5 : Set ℕ) := by
  have h := Miao.NumericalMethods.ni_cheb_extrema_injOn (n := 4) (by norm_num)
  intro a ha b hb hab
  apply h ha hb
  simp only [smolPt] at hab
  norm_num at hab ⊢
  rw [show π * a / 4 = a * π / 4 by ring, show π * b / 4 = b * π / 4 by ring]
  exact hab

/-- **HM, (13.49)**, p. 785: `H^{2,2} = G¹ × G³ ∪ G² × G² ∪ G³ × G¹` has 13 points, the tensor
grid `G³ × G³` has 25. -/
theorem eq_13_49 :
    ((smolG 1 ×ˢ smolG 3) ∪ (smolG 2 ×ˢ smolG 2) ∪ (smolG 3 ×ˢ smolG 1)).card = 13 ∧
      (smolG 3 ×ˢ smolG 3).card = 25 := by
  have e1 := smolyak_G_eq_level (L := 3) (i := 1) (by norm_num) le_rfl (by norm_num)
  have e2 := smolyak_G_eq_level (L := 3) (i := 2) (by norm_num) (by norm_num) (by norm_num)
  have e3 := smolyak_G_eq_level (L := 3) (i := 3) (by norm_num) (by norm_num) le_rfl
  have hinj : Set.InjOn (Prod.map (smolPt 3) (smolPt 3)) (range 5 ×ˢ range 5 : Finset _) := by
    intro p hp q hq hpq
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hq
    simp only [Prod.map, Prod.mk.injEq] at hpq
    exact Prod.ext (smolyak_pt_injOn hp.1 hq.1 hpq.1) (smolyak_pt_injOn hp.2 hq.2 hpq.2)
  rw [e1, e2, e3, ← prodMap_image_product, ← prodMap_image_product, ← prodMap_image_product,
    ← image_union, ← image_union, ← prodMap_image_product]
  constructor
  · rw [card_image_of_injOn (hinj.mono (by
      intro p hp
      simp only [mem_coe] at hp ⊢
      revert p
      decide))]
    decide
  · rw [card_image_of_injOn (hinj.mono (by
      intro p hp
      simp only [mem_coe] at hp ⊢
      revert p
      decide))]
    decide

/-- HM, (13.51), p. 786: the weight `(−1)^{d+λ−|i|} C(d − 1, d + λ − |i|)` of `pⁱ`. -/
def smolW (d lam n : ℕ) : ℤ := (-1) ^ (d + lam - n) * ((d - 1).choose (d + lam - n) : ℤ)

/-- **HM, (13.51)**, p. 786: at `d = λ = 2` the sum runs over `3 = max{d, 1 + λ} ≤ |i| ≤ 4` with
weights `−1` (`|i| = 3`) and `1` (`|i| = 4`). -/
theorem eq_13_51_weights :
    max 2 (1 + 2) = 3 ∧ smolW 2 2 3 = -1 ∧ smolW 2 2 4 = 1 := by decide

/-- HM, (13.50), p. 786 (corrected lower limits): the tensor indices `(l₁, l₂)` of `p^{i₁,i₂}`,
`0 ≤ lⱼ < m_{iⱼ}`. -/
def smolPIdx (i₁ i₂ : ℕ) : Finset (ℕ × ℕ) := range (smolM i₁) ×ˢ range (smolM i₂)

/-- HM, p. 787 (corrected): `p^{2,1}` has the terms `T₀T₀, T₁T₀, T₂T₀` (not `T₂T₁`), and `p^{2,2}`
contains `T₁(z₁)T₂(z₂)`. -/
theorem smolyak_p_indices :
    smolPIdx 2 1 = {(0, 0), (1, 0), (2, 0)} ∧ (2, 1) ∉ smolPIdx 2 1 ∧ (1, 2) ∈ smolPIdx 2 2 := by
  decide

/-- The 13 terms `T_{l₁}(z₁)T_{l₂}(z₂)` of the Smolyak polynomial `p^{2,2}`, HM p. 787. -/
def smolS13 : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2),
    (3, 0), (4, 0)}

/-- **HM, (13.51)**, p. 787: the weighted sum
`−p^{1,2} − p^{2,1} + p^{1,3} + p^{2,2} + p^{3,1}` contains each `T_{l₁}T_{l₂}` of `smolS13` once
and every other term zero times. -/
theorem eq_13_51_terms : ∀ l₁ < 5, ∀ l₂ < 5,
    smolW 2 2 3 * ((if (l₁, l₂) ∈ smolPIdx 1 2 then 1 else 0) +
        (if (l₁, l₂) ∈ smolPIdx 2 1 then 1 else 0)) +
      smolW 2 2 4 * ((if (l₁, l₂) ∈ smolPIdx 1 3 then 1 else 0) +
        (if (l₁, l₂) ∈ smolPIdx 2 2 then 1 else 0) + (if (l₁, l₂) ∈ smolPIdx 3 1 then 1 else 0)) =
      if (l₁, l₂) ∈ smolS13 then 1 else 0 := by
  decide

/-- HM, p. 787: `H^{2,2}` and the term set both have 13 elements. -/
theorem smolyak_counts : smolS13.card = 13 ∧ smolH22Idx.card = 13 := by decide

/-- Interpolation at the `n + 1` Gauss–Lobatto points is unisolvent: if
`∑_{b ≤ n} e_b T_b(cos(kπ/n)) = 0` for `k = 0, …, n`, then every `e_b = 0` (from (13.33)). -/
theorem smolyak_lobatto_unisolvent {n : ℕ} (hn : 0 < n) (e : ℕ → ℝ)
    (h : ∀ k ≤ n, ∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n)) = 0) :
    ∀ j ≤ n, e j = 0 := by
  intro j hj
  have hsum : ∑ k ∈ range (n + 1), (∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n))) *
      (T ℝ j).eval (cos (k * π / n)) / chebLobC n k = 0 :=
    sum_eq_zero (fun k hk => by
      rw [h k (by simp only [mem_range] at hk; omega), zero_mul, zero_div])
  have hexp : ∑ k ∈ range (n + 1), (∑ b ∈ range (n + 1), e b * (T ℝ b).eval (cos (k * π / n))) *
      (T ℝ j).eval (cos (k * π / n)) / chebLobC n k =
      ∑ b ∈ range (n + 1), e b * ∑ k ∈ range (n + 1),
        (T ℝ b).eval (cos (k * π / n)) * (T ℝ j).eval (cos (k * π / n)) / chebLobC n k := by
    simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun b _ => sum_congr rfl (fun k _ => by ring))
  rw [hexp, sum_eq_single j] at hsum
  · rw [eq_13_33 hn hj hj] at hsum
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hsum
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    split_ifs at hsum
    · exact (mul_eq_zero.mp hsum).resolve_right hn'
    · exact (mul_eq_zero.mp hsum).resolve_right (by positivity)
  · intro b hb hbj
    rw [eq_13_33 hn (by simp only [mem_range] at hb; omega) hj]
    simp [hbj]
  · intro h'; simp only [mem_range] at h'; omega

/-- The points `cos(kπ/4)`, `k = 0, …, 4`, of `G³`. -/
noncomputable def smolZ (k : ℕ) : ℝ := cos (k * π / (4 : ℕ))

/-- A polynomial `∑_{a, b ≤ 4} c_{ab} T_a(x) T_b(y)`. -/
noncomputable def smolPoly (c : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ a ∈ range 5, ∑ b ∈ range 5, c a b * (T ℝ a).eval x * (T ℝ b).eval y

theorem smolZ_eval (a k : ℕ) : (T ℝ a).eval (smolZ k) = cos (a * (k * π / 4)) := by
  rw [smolZ, Miao.NumericalMethods.ni_cheb_cos]; norm_num

/-- **HM, (13.53)**, p. 787, unisolvence: a combination of the 13 terms of `p^{2,2}` that
vanishes at the 13 points of `H^{2,2}` is zero. -/
theorem eq_13_53_unisolvent (c : ℕ → ℕ → ℝ) (hsupp : ∀ a b, (a, b) ∉ smolS13 → c a b = 0)
    (h : ∀ p ∈ smolH22Idx, smolPoly c (smolZ p.1) (smolZ p.2) = 0) : ∀ a b, c a b = 0 := by
  -- values of `T_a` at `z₂ = 0`, `z₀ = 1`, `z₄ = −1`
  have v2 : ∀ a : ℕ, (T ℝ a).eval (smolZ 2) = cos (a * (π / 2)) := fun a => by
    rw [smolZ_eval]; congr 1; push_cast; ring
  have c0 : cos ((0 : ℕ) * (π / 2)) = 1 := by simp
  have c1 : cos ((1 : ℕ) * (π / 2)) = 0 := by simp
  have c2 : cos ((2 : ℕ) * (π / 2)) = -1 := by
    rw [show ((2 : ℕ) : ℝ) * (π / 2) = π by push_cast; ring, cos_pi]
  have c3 : cos ((3 : ℕ) * (π / 2)) = 0 := by
    rw [show ((3 : ℕ) : ℝ) * (π / 2) = π / 2 + π by push_cast; ring, cos_add_pi, cos_pi_div_two,
      neg_zero]
  have c4 : cos ((4 : ℕ) * (π / 2)) = 1 := by
    rw [show ((4 : ℕ) : ℝ) * (π / 2) = (1 : ℕ) * (2 * π) by push_cast; ring, cos_nat_mul_two_pi]
  have v0 : ∀ a : ℕ, (T ℝ a).eval (smolZ 0) = 1 := fun a => by rw [smolZ_eval]; simp
  have v4 : ∀ a : ℕ, (T ℝ a).eval (smolZ 4) = (-1) ^ a := fun a => by
    rw [smolZ_eval, show (a : ℝ) * ((4 : ℕ) * π / 4) = a * π by push_cast; ring, cos_nat_mul_pi]
  -- the points of `H^{2,2}` used
  have hrow : ∀ k < 5, (2, k) ∈ smolH22Idx := by decide
  have hcol : ∀ k < 5, (k, 2) ∈ smolH22Idx := by decide
  have hcor : (0, 0) ∈ smolH22Idx ∧ (0, 4) ∈ smolH22Idx ∧ (4, 0) ∈ smolH22Idx ∧
      (4, 4) ∈ smolH22Idx := by decide
  -- step 1: the line `z₁ = 0`
  have step1 := smolyak_lobatto_unisolvent (n := 4) (by norm_num)
    (fun b => ∑ a ∈ range 5, c a b * (T ℝ a).eval (smolZ 2)) (fun k hk => by
      have := h (2, k) (hrow k (by omega))
      unfold smolPoly at this
      rw [Finset.sum_comm] at this
      rw [← this]
      refine sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun a _ => ?_)
      simp only [smolZ])
  -- step 2: the line `z₂ = 0`
  have step2 := smolyak_lobatto_unisolvent (n := 4) (by norm_num)
    (fun a => ∑ b ∈ range 5, c a b * (T ℝ b).eval (smolZ 2)) (fun k hk => by
      have := h (k, 2) (hcol k (by omega))
      unfold smolPoly at this
      rw [← this]
      refine sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun b _ => ?_)
      simp only [smolZ]
      ring)
  have e0 := step1 0 (by norm_num); have e1 := step1 1 (by norm_num)
  have e2 := step1 2 (by norm_num); have e3 := step1 3 (by norm_num)
  have e4 := step1 4 (by norm_num)
  have f0 := step2 0 (by norm_num); have f1 := step2 1 (by norm_num)
  have f2 := step2 2 (by norm_num); have f3 := step2 3 (by norm_num)
  have f4 := step2 4 (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, v2, c0, c1, c2, c3, c4] at e0 e1 e2 e3 e4
  simp only [sum_range_succ, sum_range_zero, zero_add, v2, c0, c1, c2, c3, c4] at f0 f1 f2 f3 f4
  -- step 3: the corners
  have k00 := h (0, 0) hcor.1
  have k04 := h (0, 4) hcor.2.1
  have k40 := h (4, 0) hcor.2.2.1
  have k44 := h (4, 4) hcor.2.2.2
  simp only [smolPoly, sum_range_succ, sum_range_zero, zero_add, v0, v4] at k00 k04 k40 k44
  norm_num at k00 k04 k40 k44 e0 e1 e2 e3 e4 f0 f1 f2 f3 f4
  -- the support
  have z : ∀ a b, (a, b) ∉ smolS13 → c a b = 0 := hsupp
  have z13 := z 1 3 (by decide); have z14 := z 1 4 (by decide); have z23 := z 2 3 (by decide)
  have z24 := z 2 4 (by decide); have z31 := z 3 1 (by decide); have z32 := z 3 2 (by decide)
  have z33 := z 3 3 (by decide); have z34 := z 3 4 (by decide); have z41 := z 4 1 (by decide)
  have z42 := z 4 2 (by decide); have z43 := z 4 3 (by decide); have z44 := z 4 4 (by decide)
  intro a b
  by_cases hab : (a, b) ∈ smolS13
  · simp only [smolS13, mem_insert, mem_singleton, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · exact hsupp a b hab

/-- The 13 × 13 matrix of (13.53): rows the points of `H^{2,2}`, columns the 13 terms. -/
noncomputable def smolMatrix : Matrix smolH22Idx smolS13 ℝ :=
  Matrix.of fun p s => (T ℝ s.1.1).eval (smolZ p.1.1) * (T ℝ s.1.2).eval (smolZ p.1.2)

/-- **HM, (13.53)**, p. 787: for any data `f` on `H^{2,2}` there is exactly one coefficient
vector `γ` (indexed by the 13 terms of `p^{2,2}`) solving the linear system. -/
theorem eq_13_53 (y : smolH22Idx → ℝ) : ∃! γ : smolS13 → ℝ, smolMatrix.mulVec γ = y := by
  have hinj : Function.Injective smolMatrix.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro γ hγ
    set c : ℕ → ℕ → ℝ := fun a b => if hab : (a, b) ∈ smolS13 then γ ⟨(a, b), hab⟩ else 0
      with hc
    have hsupp : ∀ a b, (a, b) ∉ smolS13 → c a b = 0 := fun a b hab => by simp [hc, hab]
    have hpoly : ∀ p : smolH22Idx, smolPoly c (smolZ p.1.1) (smolZ p.1.2) =
        smolMatrix.mulVec γ p := by
      intro p
      unfold smolPoly
      rw [← Finset.sum_product' (s := range 5) (t := range 5)
        (f := fun a b => c a b * (T ℝ a).eval (smolZ p.1.1) * (T ℝ b).eval (smolZ p.1.2))]
      rw [← Finset.sum_subset (s₁ := smolS13) (by decide) (fun q _ hq => by
        simp [hc, hq])]
      rw [← Finset.sum_coe_sort smolS13]
      simp only [Matrix.mulVec, dotProduct, smolMatrix, Matrix.of_apply]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [hc, s.2, ↓reduceDIte]
      ring
    have hzero := eq_13_53_unisolvent c hsupp (fun p hp => by
      rw [hpoly ⟨p, hp⟩]
      have := congrFun hγ ⟨p, hp⟩
      simpa using this)
    funext s
    have := hzero s.1.1 s.1.2
    simp only [hc, s.2, ↓reduceDIte] at this
    exact this
  have hdim : Module.finrank ℝ (smolS13 → ℝ) = Module.finrank ℝ (smolH22Idx → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    rw [smolyak_counts.1, smolyak_counts.2]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨γ, hγ⟩ := hsurj y
  exact ⟨γ, hγ, fun γ' hγ' => hinj (by
    change smolMatrix.mulVec γ' = smolMatrix.mulVec γ
    rw [hγ']; exact hγ.symm)⟩

/-- HM, p. 784 (Barthelmann et al., Theorem 4, at `d = λ = 2`): the 13 terms contain every
`T_a(z₁)T_b(z₂)` of total degree `a + b ≤ 2`, so by `eq_13_53` the Smolyak interpolant
reproduces every polynomial of degree at most `λ = 2`. -/
theorem smolyak_exact_two : ∀ a < 3, ∀ b < 3, a + b ≤ 2 → (a, b) ∈ smolS13 := by decide

end HM.FunctionApproximation

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Neural networks

HM, §13.9.5, pp. 788–789. The text defines the networks and the sigmoid and makes no claim
beyond the remark that networks are efficient functional forms (cited from the literature); no
approximation or convergence result is claimed, so only the definitions and the elementary
properties of the sigmoid are formalised.

* The single-layer network `Φ(a, x) = h(∑ᵢ aᵢ g(xᵢ))` (`nnSingle`) and the single hidden-layer
  feed-forward network `Φ(a, b, x) = h(∑ⱼ bⱼ G(∑ᵢ aᵢⱼ g(xᵢ)))` (`nnHidden`); with one hidden unit,
  `b = 1` and `G = id` the latter is the former (`nn_hidden_one`).
* The sigmoid `G(x) = 1/(1 + e^{−x})` (`nnSigmoid`): values in `(0, 1)` (`nn_sigmoid_mem`),
  `G(−x) = 1 − G(x)` (`nn_sigmoid_neg`), `G′ = G(1 − G)` (`nn_sigmoid_deriv`), strictly
  increasing (`nn_sigmoid_strictMono`), `G(0) = 1/2` (`nn_sigmoid_zero`).
-/

namespace HM.FunctionApproximation

open Real

/-- HM, p. 788: the single-layer network `Φ(a, x) = h(∑ᵢ aᵢ g(xᵢ))`. -/
noncomputable def nnSingle {n : ℕ} (h g : ℝ → ℝ) (a x : Fin n → ℝ) : ℝ :=
  h (∑ i, a i * g (x i))

/-- HM, p. 788: the single hidden-layer feed-forward network
`Φ(a, b, x) = h(∑ⱼ bⱼ G(∑ᵢ aᵢⱼ g(xᵢ)))`. -/
noncomputable def nnHidden {n m : ℕ} (h g G : ℝ → ℝ) (a : Fin n → Fin m → ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  h (∑ j, b j * G (∑ i, a i j * g (x i)))

/-- With one hidden unit, weight `b = 1` and `G = id`, the hidden-layer network is the
single-layer network. -/
theorem nn_hidden_one {n : ℕ} (h g : ℝ → ℝ) (a : Fin n → ℝ) (x : Fin n → ℝ) :
    nnHidden h g id (fun i _ => a i) (fun _ : Fin 1 => 1) x = nnSingle h g a x := by
  simp [nnHidden, nnSingle]

/-- HM, p. 788: the sigmoid activation `G(x) = 1/(1 + e^{−x})`. -/
noncomputable def nnSigmoid (x : ℝ) : ℝ := 1 / (1 + exp (-x))

/-- The sigmoid takes values in `(0, 1)`. -/
theorem nn_sigmoid_mem (x : ℝ) : nnSigmoid x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : 0 < exp (-x) := exp_pos _
  unfold nnSigmoid
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith

/-- `G(−x) = 1 − G(x)`. -/
theorem nn_sigmoid_neg (x : ℝ) : nnSigmoid (-x) = 1 - nnSigmoid x := by
  have h : 0 < exp (-x) := exp_pos _
  have hx : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  unfold nnSigmoid
  rw [neg_neg]
  field_simp
  nlinarith [exp_pos x]

/-- `G(0) = 1/2`. -/
theorem nn_sigmoid_zero : nnSigmoid 0 = 1 / 2 := by norm_num [nnSigmoid]

/-- `G′(x) = G(x)(1 − G(x))`. -/
theorem nn_sigmoid_deriv (x : ℝ) :
    HasDerivAt nnSigmoid (nnSigmoid x * (1 - nnSigmoid x)) x := by
  have h : 0 < 1 + exp (-x) := by positivity
  have hd : HasDerivAt (fun y => 1 + exp (-y)) (-exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_add 1
    simpa using this
  have := hd.inv h.ne'
  have e : nnSigmoid = fun y => (1 + exp (-y))⁻¹ := by funext y; simp [nnSigmoid]
  rw [e]
  convert this using 1
  field_simp
  ring

/-- The sigmoid is strictly increasing. -/
theorem nn_sigmoid_strictMono : StrictMono nnSigmoid := by
  intro x y hxy
  unfold nnSigmoid
  have hx : 0 < 1 + exp (-x) := by positivity
  have hy : 0 < 1 + exp (-y) := by positivity
  have : exp (-y) < exp (-x) := exp_lt_exp.mpr (by linarith)
  rw [div_lt_div_iff₀ hx hy]
  linarith

end HM.FunctionApproximation

set_option linter.style.longLine false
#print axioms HM.FunctionApproximation.fsL1Norm
#print axioms HM.FunctionApproximation.fsL2Norm
#print axioms HM.FunctionApproximation.fsInner
#print axioms HM.FunctionApproximation.fsPrintedL2
#print axioms HM.FunctionApproximation.fs_eq_zero_of_integral_eq_zero
#print axioms HM.FunctionApproximation.eq_13_1_norm
#print axioms HM.FunctionApproximation.eq_13_2
#print axioms HM.FunctionApproximation.eq_13_2_uniform
#print axioms HM.FunctionApproximation.eq_13_3
#print axioms HM.FunctionApproximation.fs_integral_add_smul_sq
#print axioms HM.FunctionApproximation.fs_cauchy_schwarz
#print axioms HM.FunctionApproximation.fs_l2_triangle
#print axioms HM.FunctionApproximation.eq_13_4_norm
#print axioms HM.FunctionApproximation.eq_13_4_printed_counterexample
#print axioms HM.FunctionApproximation.theorem_13_3_1
#print axioms HM.FunctionApproximation.taylor_iteratedDeriv_line
#print axioms HM.FunctionApproximation.taylor_line
#print axioms HM.FunctionApproximation.taylor_multilinear_expand
#print axioms HM.FunctionApproximation.taylorPartial
#print axioms HM.FunctionApproximation.theorem_13_3_2
#print axioms HM.FunctionApproximation.eq_13_5
#print axioms HM.FunctionApproximation.eq_13_6
#print axioms HM.FunctionApproximation.eq_13_7
#print axioms HM.FunctionApproximation.jacobian
#print axioms HM.FunctionApproximation.eq_13_10_entry
#print axioms HM.FunctionApproximation.eq_13_9
#print axioms HM.FunctionApproximation.theorem_13_4_1
#print axioms HM.FunctionApproximation.eq_13_12
#print axioms HM.FunctionApproximation.eq_13_12_matrix
#print axioms HM.FunctionApproximation.theorem_13_5_1
#print axioms HM.FunctionApproximation.eq_13_15
#print axioms HM.FunctionApproximation.eq_13_14_interpolates
#print axioms HM.FunctionApproximation.eq_13_16_coeffs
#print axioms HM.FunctionApproximation.eq_13_16
#print axioms HM.FunctionApproximation.eq_13_16_shape
#print axioms HM.FunctionApproximation.eq_13_17
#print axioms HM.FunctionApproximation.eq_13_17_nodes
#print axioms HM.FunctionApproximation.eq_13_18
#print axioms HM.FunctionApproximation.eq_13_18_eq_vandermonde
#print axioms HM.FunctionApproximation.lagrange_iteratedDeriv_eval
#print axioms HM.FunctionApproximation.lagrange_contDiff_eval
#print axioms HM.FunctionApproximation.lagrange_nodePoly_iterate
#print axioms HM.FunctionApproximation.lagrange_rolle_iter
#print axioms HM.FunctionApproximation.lagrange_error
#print axioms HM.FunctionApproximation.lagrange_equispaced_not_convergent
#print axioms HM.FunctionApproximation.splineLinPrinted
#print axioms HM.FunctionApproximation.splineLinCorrected
#print axioms HM.FunctionApproximation.spline_linear_coeffs
#print axioms HM.FunctionApproximation.spline_linear_printed_counterexample
#print axioms HM.FunctionApproximation.spline_linear_interp
#print axioms HM.FunctionApproximation.spline_linear_monotone
#print axioms HM.FunctionApproximation.spline_clamp_eq
#print axioms HM.FunctionApproximation.spline_abel
#print axioms HM.FunctionApproximation.spline_convexOn_sum
#print axioms HM.FunctionApproximation.spline_convexOn_affine
#print axioms HM.FunctionApproximation.spline_linear_convex
#print axioms HM.FunctionApproximation.spline_slopes_of_convex
#print axioms HM.FunctionApproximation.spline_quadratic_count
#print axioms HM.FunctionApproximation.splineQuad
#print axioms HM.FunctionApproximation.splineQuadSlope
#print axioms HM.FunctionApproximation.spline_quadratic_iff
#print axioms HM.FunctionApproximation.spline_quadratic_end_slope
#print axioms HM.FunctionApproximation.spline_quadratic_both_ends
#print axioms HM.FunctionApproximation.spline_cubic_count
#print axioms HM.FunctionApproximation.spline_cubic_tridiagonal
#print axioms HM.FunctionApproximation.spline_cubic_clamped
#print axioms HM.FunctionApproximation.spline_cubic_secant_hermite
#print axioms HM.FunctionApproximation.spline_cubic_natural
#print axioms HM.FunctionApproximation.spline_cubic_notAKnot
#print axioms HM.FunctionApproximation.spline_cubic_notAKnot_two
#print axioms HM.FunctionApproximation.orth_cos_angle
#print axioms HM.FunctionApproximation.orth_right_angle
#print axioms HM.FunctionApproximation.orth_normal_equations
#print axioms HM.FunctionApproximation.orthGram
#print axioms HM.FunctionApproximation.orthRhs
#print axioms HM.FunctionApproximation.orthObj
#print axioms HM.FunctionApproximation.orth_ls_expand
#print axioms HM.FunctionApproximation.orth_ls_step
#print axioms HM.FunctionApproximation.eq_13_20
#print axioms HM.FunctionApproximation.OrthFamily
#print axioms HM.FunctionApproximation.eq_13_20_orthogonal
#print axioms HM.FunctionApproximation.orth_span
#print axioms HM.FunctionApproximation.orth_low
#print axioms HM.FunctionApproximation.eq_13_22
#print axioms HM.FunctionApproximation.orthChebForm
#print axioms HM.FunctionApproximation.orth_chebyshev_recurrence
#print axioms HM.FunctionApproximation.hermite_succ
#print axioms HM.FunctionApproximation.hermite_derivative
#print axioms HM.FunctionApproximation.eq_13_23
#print axioms HM.FunctionApproximation.hermite_iterate_derivative
#print axioms HM.FunctionApproximation.eq_13_24
#print axioms HM.FunctionApproximation.eq_13_25
#print axioms HM.FunctionApproximation.eq_13_26
#print axioms HM.FunctionApproximation.eq_13_27
#print axioms HM.FunctionApproximation.cheb_bounded
#print axioms HM.FunctionApproximation.cheb_T2_vertex
#print axioms HM.FunctionApproximation.chebXi
#print axioms HM.FunctionApproximation.chebXiInv
#print axioms HM.FunctionApproximation.eq_13_28
#print axioms HM.FunctionApproximation.eq_13_29
#print axioms HM.FunctionApproximation.eq_13_30
#print axioms HM.FunctionApproximation.eq_13_30_extrema
#print axioms HM.FunctionApproximation.eq_13_31
#print axioms HM.FunctionApproximation.eq_13_32
#print axioms HM.FunctionApproximation.chebLobC
#print axioms HM.FunctionApproximation.cheb_lobatto_trapezoid
#print axioms HM.FunctionApproximation.cheb_cos_telescope
#print axioms HM.FunctionApproximation.cheb_lobatto_cos_sum
#print axioms HM.FunctionApproximation.cheb_lobatto_cos_sum_zero
#print axioms HM.FunctionApproximation.eq_13_33
#print axioms HM.FunctionApproximation.chebZ
#print axioms HM.FunctionApproximation.chebCk
#print axioms HM.FunctionApproximation.cheb_orth_fin
#print axioms HM.FunctionApproximation.cheb_ck_norm
#print axioms HM.FunctionApproximation.chebCoef
#print axioms HM.FunctionApproximation.cheb_ls_coeffs
#print axioms HM.FunctionApproximation.cheb_gauss_rhs
#print axioms HM.FunctionApproximation.eq_13_35_exact
#print axioms HM.FunctionApproximation.eq_13_35_interp
#print axioms HM.FunctionApproximation.chebLobCoef
#print axioms HM.FunctionApproximation.eq_13_36_exact
#print axioms HM.FunctionApproximation.chebRegression
#print axioms HM.FunctionApproximation.algorithm_13_8_1_exact
#print axioms HM.FunctionApproximation.algorithm_13_8_1_interp
#print axioms HM.FunctionApproximation.chebTMatrix
#print axioms HM.FunctionApproximation.chebD
#print axioms HM.FunctionApproximation.eq_13_39
#print axioms HM.FunctionApproximation.theorem_13_8_1
#print axioms HM.FunctionApproximation.chebIntCoef
#print axioms HM.FunctionApproximation.theorem_13_8_1_counterexample
#print axioms HM.FunctionApproximation.chebEvalY
#print axioms HM.FunctionApproximation.chebEvalY_eq
#print axioms HM.FunctionApproximation.algorithm_13_8_2
#print axioms HM.FunctionApproximation.chebEvalYPrinted
#print axioms HM.FunctionApproximation.algorithm_13_8_2_printed_counterexample
#print axioms HM.FunctionApproximation.clenshawY
#print axioms HM.FunctionApproximation.clenshawY_gt
#print axioms HM.FunctionApproximation.clenshawY_top
#print axioms HM.FunctionApproximation.clenshawY_step
#print axioms HM.FunctionApproximation.clenshaw_invariant
#print axioms HM.FunctionApproximation.algorithm_13_8_3
#print axioms HM.FunctionApproximation.clenshawYPrinted
#print axioms HM.FunctionApproximation.algorithm_13_8_3_printed
#print axioms HM.FunctionApproximation.algorithm_13_8_3_printed_counterexample
#print axioms HM.FunctionApproximation.multi_tensor_card
#print axioms HM.FunctionApproximation.multiComplete
#print axioms HM.FunctionApproximation.multi_complete_card
#print axioms HM.FunctionApproximation.multi_complete_card_two
#print axioms HM.FunctionApproximation.multi_example_counts
#print axioms HM.FunctionApproximation.bilinear
#print axioms HM.FunctionApproximation.eq_13_42_two_step
#print axioms HM.FunctionApproximation.eq_13_42_corners
#print axioms HM.FunctionApproximation.eq_13_42_coeffs
#print axioms HM.FunctionApproximation.chebGram1
#print axioms HM.FunctionApproximation.chebGram2
#print axioms HM.FunctionApproximation.cheb2_gram
#print axioms HM.FunctionApproximation.cheb2_gram_printed_counterexample
#print axioms HM.FunctionApproximation.chebC43
#print axioms HM.FunctionApproximation.cheb2Coef
#print axioms HM.FunctionApproximation.cheb2Coef_nested
#print axioms HM.FunctionApproximation.eq_13_43_exact
#print axioms HM.FunctionApproximation.eq_13_44
#print axioms HM.FunctionApproximation.chebDCoef
#print axioms HM.FunctionApproximation.eq_13_45_basis
#print axioms HM.FunctionApproximation.eq_13_45_exact
#print axioms HM.FunctionApproximation.smolM
#print axioms HM.FunctionApproximation.smolyak_m_values
#print axioms HM.FunctionApproximation.smolG
#print axioms HM.FunctionApproximation.smolIdx
#print axioms HM.FunctionApproximation.smolPt
#print axioms HM.FunctionApproximation.smolyak_G_eq_level
#print axioms HM.FunctionApproximation.smolyak_G_nested
#print axioms HM.FunctionApproximation.smolyak_G_card
#print axioms HM.FunctionApproximation.smolyak_G1
#print axioms HM.FunctionApproximation.smolyak_G2
#print axioms HM.FunctionApproximation.smolyak_G3
#print axioms HM.FunctionApproximation.smolH
#print axioms HM.FunctionApproximation.smolyak_H1
#print axioms HM.FunctionApproximation.smolyak_H22_indices
#print axioms HM.FunctionApproximation.smolH22Idx
#print axioms HM.FunctionApproximation.smolyak_pt_injOn
#print axioms HM.FunctionApproximation.eq_13_49
#print axioms HM.FunctionApproximation.smolW
#print axioms HM.FunctionApproximation.eq_13_51_weights
#print axioms HM.FunctionApproximation.smolPIdx
#print axioms HM.FunctionApproximation.smolyak_p_indices
#print axioms HM.FunctionApproximation.smolS13
#print axioms HM.FunctionApproximation.eq_13_51_terms
#print axioms HM.FunctionApproximation.smolyak_counts
#print axioms HM.FunctionApproximation.smolyak_lobatto_unisolvent
#print axioms HM.FunctionApproximation.smolZ
#print axioms HM.FunctionApproximation.smolPoly
#print axioms HM.FunctionApproximation.smolZ_eval
#print axioms HM.FunctionApproximation.eq_13_53_unisolvent
#print axioms HM.FunctionApproximation.smolMatrix
#print axioms HM.FunctionApproximation.eq_13_53
#print axioms HM.FunctionApproximation.smolyak_exact_two
#print axioms HM.FunctionApproximation.nnSingle
#print axioms HM.FunctionApproximation.nnHidden
#print axioms HM.FunctionApproximation.nn_hidden_one
#print axioms HM.FunctionApproximation.nnSigmoid
#print axioms HM.FunctionApproximation.nn_sigmoid_mem
#print axioms HM.FunctionApproximation.nn_sigmoid_neg
#print axioms HM.FunctionApproximation.nn_sigmoid_zero
#print axioms HM.FunctionApproximation.nn_sigmoid_deriv
#print axioms HM.FunctionApproximation.nn_sigmoid_strictMono
