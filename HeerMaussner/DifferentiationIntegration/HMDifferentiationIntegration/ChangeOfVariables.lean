/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.GaussChebyshev
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables and Gauss–Chebyshev rules on boxes

HM, §14.3.2, pp. 800–801, (14.21)–(14.23).

* (14.21): the change of variables formula `∫_{h(X)} f(y) dy = ∫_X f(h(x)) |det J(h)(x)| dx` for
  `h` injective and differentiable on a measurable `X ⊆ ℝⁿ` (`eq_14_21`, Mathlib's
  `integral_image_eq_integral_abs_det_fderiv_smul`).
* p. 801: with `ψ = ξ` of (13.28a), `ψ′ = (b − a)/2` and `∫ₐᵇ f = ((b − a)/2) ∫₋₁¹ f(ψ(z)) dz`
  (`gcv_interval`).
* (14.22), corrected: if `f(ψ(z))√(1 − z²)` is a polynomial of degree `< 2K` on `(−1, 1)`, then
  `∫ₐᵇ f = π(b − a)/(2K) ∑ₖ f(ψ(z⁰ₖ))√(1 − (z⁰ₖ)²)` (`eq_14_22`); the printed prefactor
  `π(b − a)/(2n)` is right only for `n = K` (`eq_14_22_printed`).
* (14.23): the product rule on `[a₁, b₁] × ⋯ × [a_d, b_d]` is exact for products
  `∏ᵢ fᵢ(xᵢ)` of functions each satisfying the hypothesis of (14.22) (`eq_14_23`).

**Departures.** The book requires `X, Y` bounded and `J(h)` nonsingular; Mathlib's formula needs
neither. The box integral is the integral against the product of the Lebesgue measures on the
`(aᵢ, bᵢ]` (the endpoints are null).
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real

/-- HM, (14.21), p. 800: for `h` injective on a measurable `X ⊆ ℝⁿ` with derivative `J(h)(x)`
within `X`, `∫_{h(X)} f(y) dy = ∫_X |det J(h)(x)| f(h(x)) dx` (every `f`). -/
theorem eq_14_21 {n : ℕ} {X : Set (Fin n → ℝ)} (hX : MeasurableSet X)
    {h : (Fin n → ℝ) → Fin n → ℝ} {J : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] Fin n → ℝ}
    (hJ : ∀ x ∈ X, HasFDerivWithinAt h (J x) X x) (hinj : Set.InjOn h X)
    (f : (Fin n → ℝ) → ℝ) :
    ∫ y in h '' X, f y = ∫ x in X, |(J x).det| * f (h x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hX hJ hinj f]
  rfl

/-- HM, p. 801: with `ψ(z) = a + (1 + z)(b − a)/2` (13.28a), `ψ′(z) = (b − a)/2` and
`∫ₐᵇ f(x) dx = ((b − a)/2) ∫₋₁¹ f(ψ(z)) dz`. -/
theorem gcv_interval {a b : ℝ} (hab : a ≠ b) (f : ℝ → ℝ) :
    HasDerivAt (HM.FunctionApproximation.chebXi a b) ((b - a) / 2) 0 ∧
      ∫ x in a..b, f x =
        (b - a) / 2 * ∫ z in (-1 : ℝ)..1, f (HM.FunctionApproximation.chebXi a b z) := by
  have hc : (b - a) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm) two_ne_zero
  have hψ : ∀ z, HM.FunctionApproximation.chebXi a b z = (b - a) / 2 * z + (a + b) / 2 := by
    intro z; rw [HM.FunctionApproximation.chebXi]; ring
  constructor
  · have : HM.FunctionApproximation.chebXi a b = fun z => (b - a) / 2 * z + (a + b) / 2 :=
      funext hψ
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((b - a) / 2)).add_const ((a + b) / 2)
  · simp_rw [hψ]
    rw [intervalIntegral.integral_comp_mul_add (fun x => f x) hc, smul_eq_mul]
    have e1 : (b - a) / 2 * -1 + (a + b) / 2 = a := by ring
    have e2 : (b - a) / 2 * 1 + (a + b) / 2 = b := by ring
    rw [e1, e2]
    field_simp

/-- The Gauss–Chebyshev nodes lie in `(−1, 1)`. -/
theorem gcv_node_mem {K : ℕ} (k : Fin K) :
    Miao.NumericalMethods.nqChebNode K k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Fin.pos k
  have h1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast k.isLt
  set θ := (2 * (k : ℝ) + 1) * π / (2 * K) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < π := by rw [hθ, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  rw [Miao.NumericalMethods.nqChebNode, ← hθ]
  constructor
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le le_rfl hθπ
    rwa [Real.cos_pi] at this
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
    rwa [Real.cos_zero] at this

/-- HM, (14.22), p. 801 (corrected prefactor `π(b − a)/(2K)`): if `f(ψ(z))√(1 − z²) = q(z)` on
`(−1, 1)` for a polynomial `q` of degree `< 2K`, then
`∫ₐᵇ f(x) dx = π(b − a)/(2K) ∑ₖ f(ψ(z⁰ₖ)) √(1 − (z⁰ₖ)²)`. -/
theorem eq_14_22 {K : ℕ} (hK : 0 < K) {a b : ℝ} (hab : a ≠ b) {f : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree < 2 * K)
    (hfq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, f (HM.FunctionApproximation.chebXi a b z) * √(1 - z ^ 2) =
      q.eval z) :
    ∫ x in a..b, f x = π * (b - a) / (2 * K) *
      ∑ k : Fin K, f (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
        √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) := by
  rw [(gcv_interval hab f).2]
  have hI : ∫ z in (-1 : ℝ)..1, f (HM.FunctionApproximation.chebXi a b z) =
      ∫ z in Set.Icc (-1) 1, q.eval z * (√(1 - z ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
    rw [← hfq z hz]
    field_simp
  rw [hI, Miao.NumericalMethods.nq_chebyshev_exact hK hq, Miao.NumericalMethods.nqQuad,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hfq _ (gcv_node_mem k)]
  ring

/-- HM, (14.22), p. 801, as printed: with `f(x) = (1 − ψ⁻¹(x)²)^{−1/2}` (so `f(ψ(z))√(1 − z²) = 1`)
the formula with prefactor `π(b − a)/(2n)` and `K` nodes equals `∫ₐᵇ f` if and only if `n = K`. -/
theorem eq_14_22_printed {K n : ℕ} (hK : 0 < K) (hn : 0 < n) {a b : ℝ} (hab : a < b) :
    π * (b - a) / (2 * n) *
        ∑ k : Fin K, (fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹)
          (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
          √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) =
      ∫ x in a..b, (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹ ↔ n = K := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hinv : ∀ z, HM.FunctionApproximation.chebXiInv a b
      (HM.FunctionApproximation.chebXi a b z) = z := by
    intro z
    rw [HM.FunctionApproximation.chebXiInv, HM.FunctionApproximation.chebXi]
    field_simp
    ring
  have hone : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (√(1 - HM.FunctionApproximation.chebXiInv a b (HM.FunctionApproximation.chebXi a b z) ^ 2))⁻¹
        * √(1 - z ^ 2) = (1 : ℝ[X]).eval z := by
    intro z hz
    rw [hinv, eval_one]
    have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])
    field_simp
  have hex := eq_14_22 hK hab.ne
    (f := fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹) (q := 1)
    (by rw [natDegree_one]; omega) hone
  have hsum : ∑ k : Fin K, (fun x => (√(1 - HM.FunctionApproximation.chebXiInv a b x ^ 2))⁻¹)
      (HM.FunctionApproximation.chebXi a b (Miao.NumericalMethods.nqChebNode K k)) *
        √(1 - Miao.NumericalMethods.nqChebNode K k ^ 2) = K := by
    rw [Finset.sum_congr rfl fun k _ => by rw [hone _ (gcv_node_mem k), eval_one]]
    simp
  rw [hex, hsum]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpba : 0 < π * (b - a) := mul_pos pi_pos (by linarith)
  constructor
  · intro h
    field_simp at h
    have : (K : ℝ) = n := by nlinarith
    exact_mod_cast this.symm
  · intro h; rw [h]

/-- HM, (14.23), p. 801: on the box `[a₁, b₁] × ⋯ × [a_d, b_d]` the Gauss–Chebyshev product rule
`π^d ∏ᵢ(bᵢ − aᵢ)/(2m)^d ∑_{k₁…k_d} f(ψ(z⁰_{k₁}), …) ∏ᵢ √(1 − (z⁰_{kᵢ})²)` is exact for
`f(x) = ∏ᵢ fᵢ(xᵢ)` when each `fᵢ(ψᵢ(z))√(1 − z²)` is a polynomial of degree `< 2m` on `(−1, 1)`. -/
theorem eq_14_23 {d m : ℕ} (hm : 0 < m) {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {f : Fin d → ℝ → ℝ} {q : Fin d → ℝ[X]} (hq : ∀ i, (q i).natDegree < 2 * m)
    (hfq : ∀ i, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      f i (HM.FunctionApproximation.chebXi (a i) (b i) z) * √(1 - z ^ 2) = (q i).eval z) :
    ∫ x, ∏ i, f i (x i) ∂(Measure.pi fun i => volume.restrict (Set.Ioc (a i) (b i))) =
      π ^ d * (∏ i, (b i - a i)) / (2 * m) ^ d *
        ∑ k : Fin d → Fin m, ∏ i, (f i (HM.FunctionApproximation.chebXi (a i) (b i)
          (Miao.NumericalMethods.nqChebNode m (k i))) *
            √(1 - Miao.NumericalMethods.nqChebNode m (k i) ^ 2)) := by
  rw [integral_fintype_prod_eq_prod]
  have h1 : ∀ i, ∫ x, f i x ∂(volume.restrict (Set.Ioc (a i) (b i))) =
      π * (b i - a i) / (2 * m) * ∑ k : Fin m, f i (HM.FunctionApproximation.chebXi (a i) (b i)
        (Miao.NumericalMethods.nqChebNode m k)) *
          √(1 - Miao.NumericalMethods.nqChebNode m k ^ 2) := by
    intro i
    rw [← eq_14_22 hm (hab i).ne (hq i) (hfq i), intervalIntegral.integral_of_le (hab i).le]
  have hc : ∏ i, π * (b i - a i) / (2 * m) = π ^ d * (∏ i, (b i - a i)) / (2 * m) ^ d := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ, hc]

end HM.DifferentiationIntegration
