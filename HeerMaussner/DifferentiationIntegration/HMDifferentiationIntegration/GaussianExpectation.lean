/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import NumericalMethods.NQHermite
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Expectations of functions of Gaussian vectors

HM, §14.4.1, pp. 803–804, (14.27)–(14.29). For `x ~ N(µ, Σ)` with `Σ = ΩΩᵀ`, `Ω` nonsingular,
the density is `f(x) = (2π)^{−n/2} |Σ|^{−1/2} exp(−½ (x − µ)ᵀ Σ⁻¹ (x − µ))` (`geDensity`).

* `ge_quad`, `eq_14_28_standardise`: with `x = µ + √2 Ω z`, the exponent is `−zᵀz` and
  `|Σ|^{−1/2} = |Ω|⁻¹` (p. 804).
* `ge_gauss_integral`: `∫_{ℝⁿ} e^{−zᵀz} dz = π^{n/2}`.
* `eq_14_29`: `E g(x) = π^{−n/2} ∫ g(√2 Ωz + µ) e^{−zᵀz} dz` for every `g` (the change of
  variables (14.21) with Jacobian `√2 Ω`).
* `eq_14_27_mass`: the corrected density integrates to one; `eq_14_27_printed`: the printed
  constant `π^{−n/2}` gives total mass `2^{n/2} ≠ 1`.

**Departures.** (14.27) is printed with `π^{−n/2}`; the constant is `(2π)^{−n/2}` (the later
(14.29) with `π^{−n/2}` is correct, the `2^{n/2}` of the Jacobian cancels the 2). The book's
`var(x) := E(xxᵀ)` is `E[(x − µ)(x − µ)ᵀ]` (see `GaussHermite.gh_second_moment`). The integrals are
Bochner integrals over `ℝⁿ`; the existence of `Ω` (Cholesky or Jordan factor, Chapter 12) is
assumed.
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real

/-- HM, (14.27), p. 803 (corrected constant): the density of `N(µ, ΩΩᵀ)`,
`(2π)^{−n/2} |ΩΩᵀ|^{−1/2} exp(−½ (x − µ)ᵀ (ΩΩᵀ)⁻¹ (x − µ))`. -/
noncomputable def geDensity {n : ℕ} (m : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ((√(2 * π)) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹ *
    Real.exp (-((x - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (x - m))) / 2)

/-- HM, (14.27), p. 803, as printed: the constant `π^{−n/2}` in place of `(2π)^{−n/2}`. -/
noncomputable def geDensityPrinted {n : ℕ} (m : Fin n → ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ((√π) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹ *
    Real.exp (-((x - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (x - m))) / 2)

/-- HM, p. 804: `(cΩz)ᵀ (ΩΩᵀ)⁻¹ (cΩz) = c² zᵀz` for nonsingular `Ω`. -/
theorem ge_quad {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det) (c : ℝ)
    (z : Fin n → ℝ) :
    ((c • Ω) *ᵥ z) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ ((c • Ω) *ᵥ z)) = c ^ 2 * (z ⬝ᵥ z) := by
  have hT : IsUnit Ωᵀ.det := by rwa [det_transpose]
  have key : Ωᵀ * ((Ω * Ωᵀ)⁻¹ * Ω) = 1 := by
    rw [Matrix.mul_inv_rev]
    calc Ωᵀ * (Ωᵀ⁻¹ * Ω⁻¹ * Ω) = (Ωᵀ * Ωᵀ⁻¹) * (Ω⁻¹ * Ω) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hT, nonsing_inv_mul _ hΩ, Matrix.one_mul]
  have h1 : (Ω *ᵥ z) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (Ω *ᵥ z)) = z ⬝ᵥ z := by
    rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, key,
      one_mulVec]
  rw [smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, h1, smul_eq_mul, smul_eq_mul]
  ring

/-- HM, p. 804 (standardisation): with `z = Ω⁻¹(x − µ)/√2`, i.e. `x − µ = √2 Ωz`,
`−½ (x − µ)ᵀ Σ⁻¹ (x − µ) = −zᵀz` and `|Σ|^{−1/2} = |Ω|⁻¹` for `Σ = ΩΩᵀ`. -/
theorem eq_14_28_standardise {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det)
    (m z : Fin n → ℝ) :
    -((((√2 • Ω) *ᵥ z + m) - m) ⬝ᵥ ((Ω * Ωᵀ)⁻¹ *ᵥ (((√2 • Ω) *ᵥ z + m) - m))) / 2 =
        -(z ⬝ᵥ z) ∧ (√|(Ω * Ωᵀ).det|)⁻¹ = |Ω.det|⁻¹ := by
  constructor
  · rw [add_sub_cancel_right, ge_quad hΩ, Real.sq_sqrt (by norm_num)]
    ring
  · rw [det_mul, det_transpose, ← sq, abs_sq, Real.sqrt_sq_eq_abs]

/-- `∫_{ℝⁿ} e^{−zᵀz} dz = π^{n/2}`. -/
theorem ge_gauss_integral (n : ℕ) : ∫ z : Fin n → ℝ, Real.exp (-(z ⬝ᵥ z)) = (√π) ^ n := by
  have e : ∀ z : Fin n → ℝ, Real.exp (-(z ⬝ᵥ z)) = ∏ k, Real.exp (-(z k) ^ 2) := by
    intro z
    rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  simp_rw [e]
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => Real.exp (-x ^ 2))]
  simp_rw [Miao.NumericalMethods.nq_integral_exp_neg_sq]
  simp

/-- **(14.29)** (HM, p. 804): for `x ~ N(µ, ΩΩᵀ)` with `Ω` nonsingular and every `g`,
`E g(x) = π^{−n/2} ∫ g(√2 Ωz + µ) e^{−zᵀz} dz`. -/
theorem eq_14_29 {n : ℕ} (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : IsUnit Ω.det)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ x, g x * geDensity m Ω x =
      ((√π) ^ n)⁻¹ * ∫ z, g ((√2 • Ω) *ᵥ z + m) * Real.exp (-(z ⬝ᵥ z)) := by
  set A : Matrix (Fin n) (Fin n) ℝ := √2 • Ω with hA
  have hs2 : (√2 : ℝ) ≠ 0 := by positivity
  have hdetA : A.det = √2 ^ n * Ω.det := by rw [hA, det_smul, Fintype.card_fin]
  have hAu : IsUnit A.det := by
    rw [hdetA]; exact (IsUnit.mk0 _ (pow_ne_zero _ hs2)).mul hΩ
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hL : ∀ z, L z = A *ᵥ z := fun z => by simp [L]
  set T : (Fin n → ℝ) → (Fin n → ℝ) := fun z => L z + m with hT
  have hderiv : ∀ z ∈ Set.univ, HasFDerivWithinAt T L Set.univ z :=
    fun z _ => (L.hasFDerivAt.add_const m).hasFDerivWithinAt
  have hinj : Set.InjOn T Set.univ := by
    intro a _ b _ h
    have h' : A *ᵥ a = A *ᵥ b := by
      have := h; simp only [hT, hL] at this; exact add_right_cancel this
    exact (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr hAu)) h'
  have himg : T '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨A⁻¹ *ᵥ (x - m), Set.mem_univ _, ?_⟩
    simp only [hT, hL, mulVec_mulVec, mul_nonsing_inv _ hAu, one_mulVec, sub_add_cancel]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hderiv
    hinj (fun x => g x * geDensity m Ω x)
  rw [himg] at h
  simp only [Measure.restrict_univ] at h
  rw [h]
  have hdet : L.det = A.det := by
    simp [L, ContinuousLinearMap.det, LinearMap.det_toLin']
  have hpt : ∀ z, |L.det| • (g (T z) * geDensity m Ω (T z)) =
      (|A.det| * ((√(2 * π)) ^ n)⁻¹ * (√|(Ω * Ωᵀ).det|)⁻¹) *
        (g (A *ᵥ z + m) * Real.exp (-(z ⬝ᵥ z))) := by
    intro z
    have hq := (eq_14_28_standardise hΩ m z).1
    rw [smul_eq_mul, hdet, geDensity]
    simp only [hT, hL]
    rw [← hA] at hq
    rw [hq]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hdetΩ : Ω.det ≠ 0 := hΩ.ne_zero
  rw [(eq_14_28_standardise hΩ m 0).2, hdetA, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < √2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  have hpi : (√π : ℝ) ≠ 0 := by positivity
  have habs : |Ω.det| ≠ 0 := abs_ne_zero.mpr hdetΩ
  field_simp

/-- HM, (14.27), p. 803: the (corrected) density integrates to one. -/
theorem eq_14_27_mass {n : ℕ} (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) : ∫ x, geDensity m Ω x = 1 := by
  have h := eq_14_29 m hΩ (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ge_gauss_integral]
  have : (√π : ℝ) ^ n ≠ 0 := by positivity
  field_simp

/-- HM, (14.27), p. 803, as printed: with the constant `π^{−n/2}` the "density" has total mass
`2^{n/2}`, which is not one for `n ≥ 1`. -/
theorem eq_14_27_printed {n : ℕ} (hn : 1 ≤ n) (m : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) :
    ∫ x, geDensityPrinted m Ω x = (√2) ^ n ∧ ∫ x, geDensityPrinted m Ω x ≠ 1 := by
  have e : ∀ x, geDensityPrinted m Ω x = (√2) ^ n * geDensity m Ω x := by
    intro x
    rw [geDensityPrinted, geDensity, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    have : (√2 : ℝ) ^ n ≠ 0 := by positivity
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  simp_rw [e]
  rw [integral_const_mul, eq_14_27_mass m hΩ, mul_one]
  refine ⟨rfl, ?_⟩
  have h1 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (one_lt_pow₀ h1 (by omega)).ne'

end HM.DifferentiationIntegration
