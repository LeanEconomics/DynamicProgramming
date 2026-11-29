/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.QuadraticSums

/-!
# Population regression

Ljungqvist and Sargent (LS), §2.5, pp. 53–55.

`X : Ω → κ → ℝ` (the regressors, a `p`-vector) and `Y : Ω → ι → ℝ` are square-integrable random
vectors; second moments are `var_mom` (`EXY'`), as in the rest of the chapter. The regression is
without a constant, as in the book (`βX` estimates `Y`).

* The mean-squared-error matrix `E(Y − βX)(Y − βX)' = Σ_yy − βΣ_xy − Σ_yxβ' + βΣ_xxβ'`
  (`reg_mse`), and completing the square (`reg_complete_square`):
  `= (Σ_yy − Σ_yxΣ_xx⁻¹Σ_xy) + (β − β*)Σ_xx(β − β*)'` with `β* = Σ_yxΣ_xx⁻¹`.
* (2.5.1)–(2.5.3) and (2.5.5)–(2.5.6): `β* = (EYX')(EXX')⁻¹` minimises the mean squared error of
  every component of `Y` (`eq_2_5_3`), uniquely (`reg_unique`); the normal equations (2.5.2),
  i.e. the orthogonality `Eε X' = 0` of the residual `ε = Y − β*X` of (2.5.4) (`eq_2_5_2`,
  `eq_2_5_4`).
* Footnote 12: `EXX'` is positive semidefinite, so the second-order conditions hold
  (`reg_fn12`).

**Departures.** `EXX'` is assumed invertible (the book divides by it). Footnote 12 writes
`EX'X`; the moment matrix is `EXX'`.
-/

namespace LS.TimeSeries

open Matrix MeasureTheory
open Miao.PartialInformation

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq κ] in
/-- LS, (2.5.1), p. 53: the mean-squared-error matrix of the estimator `βX`,
`E(Y − βX)(Y − βX)' = EYY' − β EXY' − EYX' β' + β EXX' β'`. -/
theorem reg_mse {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (β : Matrix ι κ ℝ) :
    var_mom μ (Y - kf_app β X) (Y - kf_app β X) =
      var_mom μ Y Y - β * var_mom μ X Y - var_mom μ Y X * βᵀ + β * var_mom μ X X * βᵀ := by
  have hbX := kf_L2_app hX β
  rw [kf_mom_sub_left hY hbX (kf_L2_sub hY hbX), kf_mom_sub_right hY hbX hY,
    kf_mom_sub_right hY hbX hbX, kf_mom_app_left hX hY, kf_mom_app_left hX hbX,
    kf_mom_app_right hX hY, kf_mom_app_right hX hX]
  simp only [Matrix.mul_assoc]
  abel

omit [Fintype ι] in
/-- Completing the square (proof of (2.5.3)): with `Σ_xx` symmetric and invertible,
`Σ_xy = Σ_yx'` and `β* = Σ_yxΣ_xx⁻¹`,
`Σ_yy − βΣ_xy − Σ_yxβ' + βΣ_xxβ' = (Σ_yy − β*Σ_xy) + (β − β*)Σ_xx(β − β*)'`. -/
theorem reg_complete_square {Sxx : Matrix κ κ ℝ} {Sxy : Matrix κ ι ℝ} {Syx : Matrix ι κ ℝ}
    (Syy : Matrix ι ι ℝ) (hsym : Sxxᵀ = Sxx) (hxy : Sxy = Syxᵀ) (hinv : IsUnit Sxx.det)
    (β : Matrix ι κ ℝ) :
    Syy - β * Sxy - Syx * βᵀ + β * Sxx * βᵀ =
      (Syy - Syx * Sxx⁻¹ * Sxy) + (β - Syx * Sxx⁻¹) * Sxx * (β - Syx * Sxx⁻¹)ᵀ := by
  have hti : (Sxx⁻¹)ᵀ = Sxx⁻¹ := by rw [transpose_nonsing_inv, hsym]
  have h1 : Sxx⁻¹ * Sxx = 1 := Matrix.nonsing_inv_mul _ hinv
  have h2 : Sxx * Sxx⁻¹ = 1 := Matrix.mul_nonsing_inv _ hinv
  simp only [transpose_sub, transpose_mul, hti, Matrix.sub_mul, Matrix.mul_sub, hxy]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Sxx⁻¹ Sxx, h1, ← Matrix.mul_assoc Sxx Sxx⁻¹, h2, Matrix.one_mul]
  abel

omit [Fintype ι] [DecidableEq κ] in
omit [Fintype κ] in
/-- LS, footnote 12, p. 54: the moment matrix `EXX'` is positive semidefinite, so the
second-order conditions for (2.5.1) hold. -/
theorem reg_fn12 [Finite κ] {X : Ω → κ → ℝ} (hX : kf_L2 μ X) : (var_mom μ X X).PosSemidef := by
  classical
  exact kf_mom_self_psd hX

omit [Fintype ι] in
/-- LS, (2.5.2), (2.5.4), (2.5.6), pp. 54–55: with `β* = E(YX')[E(XX')]⁻¹`, the residual
`ε = Y − β*X` satisfies the least-squares normal equations `E(Y − β*X)X' = 0`. -/
theorem eq_2_5_2 {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) :
    var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) X = 0 := by
  rw [kf_mom_lin_sub hY hX hX, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv, Matrix.mul_one,
    sub_self]

omit [Fintype ι] in
/-- LS, (2.5.4), p. 54: the population regression equation `Y = β*X + ε` with `EεX' = 0`. -/
theorem eq_2_5_4 {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) :
    ∃ ε : Ω → ι → ℝ, Y = kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X + ε ∧ var_mom μ ε X = 0 :=
  ⟨_, by abel, eq_2_5_2 hX hY hinv⟩

omit [Fintype ι] in
/-- LS, (2.5.1)–(2.5.3) and (2.5.5)–(2.5.6), pp. 53–55: `β* = E(YX')[E(XX')]⁻¹` minimises the
mean squared error `E(Y_i − (βX)_i)²` of every component of `Y`, over all `β`. -/
theorem eq_2_5_3 [Finite ι] {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) (β : Matrix ι κ ℝ) (i : ι) :
    var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X)
        (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) i i ≤
      var_mom μ (Y - kf_app β X) (Y - kf_app β X) i i := by
  classical
  have hsym : (var_mom μ X X)ᵀ = var_mom μ X X := by rw [← kf_mom_transpose]
  have hxy : var_mom μ X Y = (var_mom μ Y X)ᵀ := kf_mom_transpose Y X
  rw [reg_mse hX hY, reg_mse hX hY,
    reg_complete_square _ hsym hxy hinv (var_mom μ Y X * (var_mom μ X X)⁻¹),
    reg_complete_square _ hsym hxy hinv β]
  simp only [sub_self, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero]
  have hpsd := (reg_fn12 hX).mul_mul_conjTranspose_same (β - var_mom μ Y X * (var_mom μ X X)⁻¹)
  have := hpsd.diag_nonneg (i := i)
  simp only [conjTranspose_eq_transpose_of_trivial] at this
  linarith

omit [Fintype ι] in
/-- LS, p. 54: the minimiser of (2.5.1) is unique when `EXX'` is invertible: a `β` with the same
mean squared error as `β*` in every component equals `β*`. -/
theorem reg_unique {X : Ω → κ → ℝ} {Y : Ω → ι → ℝ} (hX : kf_L2 μ X) (hY : kf_L2 μ Y)
    (hinv : IsUnit (var_mom μ X X).det) (β : Matrix ι κ ℝ)
    (hβ : ∀ i, var_mom μ (Y - kf_app β X) (Y - kf_app β X) i i =
      var_mom μ (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X)
        (Y - kf_app (var_mom μ Y X * (var_mom μ X X)⁻¹) X) i i) :
    β = var_mom μ Y X * (var_mom μ X X)⁻¹ := by
  have hsym : (var_mom μ X X)ᵀ = var_mom μ X X := by rw [← kf_mom_transpose]
  have hxy : var_mom μ X Y = (var_mom μ Y X)ᵀ := kf_mom_transpose Y X
  set D := β - var_mom μ Y X * (var_mom μ X X)⁻¹ with hD
  have hzero : ∀ i, (D * var_mom μ X X * Dᵀ) i i = 0 := by
    intro i
    have h := hβ i
    rw [reg_mse hX hY, reg_mse hX hY, reg_complete_square _ hsym hxy hinv β,
      reg_complete_square _ hsym hxy hinv (var_mom μ Y X * (var_mom μ X X)⁻¹)] at h
    simp only [sub_self, Matrix.zero_mul, Matrix.add_apply, Matrix.zero_apply, add_zero] at h
    linarith
  have hrow : ∀ i, var_mom μ X X *ᵥ (fun j => D i j) = 0 := by
    intro i
    refine ((reg_fn12 hX).dotProduct_mulVec_zero_iff).1 ?_
    have hq : (D * var_mom μ X X * Dᵀ) i i =
        (fun j => D i j) ⬝ᵥ (var_mom μ X X *ᵥ fun j => D i j) := by
      simp only [mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [star_trivial, ← hq]
    exact hzero i
  have hD0 : D = 0 := by
    ext i j
    have h := congrFun (hrow i) j
    have hinj := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hinv))
    have := hinj (a₁ := fun j => D i j) (a₂ := 0) (by rw [hrow i, mulVec_zero])
    exact congrFun this j
  rw [hD] at hD0
  exact sub_eq_zero.1 hD0

end LS.TimeSeries
