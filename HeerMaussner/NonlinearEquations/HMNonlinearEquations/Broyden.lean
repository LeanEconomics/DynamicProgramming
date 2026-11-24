/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Group.Real

/-!
# Broyden's secant update

HM, §15.3.2, pp. 822–823. With `w = x^{s+1} − xˢ` and `y = f(x^{s+1}) − f(xˢ)`:

* the secant condition (15.14) `A^{s+1}w = y` leaves an affine space of solutions whose
  direction `{D : Dw = 0}` has dimension `n(n − 1)` (`broyden_secant_dim`);
* the update (15.16) `A^{s+1} = Aˢ + (y − Aˢw)wᵀ/(wᵀw)` (`broydenUpdate`) satisfies (15.14)
  (`eq_15_14`) and (15.15) (`eq_15_15`), and is the only matrix that does
  (`eq_15_16_unique`); it is also the matrix closest to `Aˢ` in the Frobenius norm among all
  solutions of (15.14) (`broyden_frobenius_min`, Dennis–Schnabel pp. 170f.);
* the inverse update (15.17), from the Sherman–Morrison formula (`sherman_morrison`,
  `eq_15_17`).

Not formalised: the superlinear convergence of Broyden's method (Dennis–Schnabel Theorem 8.2.2),
beyond the text and deferred.
-/

namespace HM.NonlinearEquations

open Matrix

variable {n : ℕ}

/-- The outer product acts by `(abᵀ)x = (b·x)a`. -/
theorem broyden_outer_mulVec (a b x : Fin n → ℝ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- HM, (15.16), p. 823: Broyden's update `A + (y − Aw)wᵀ/(wᵀw)`. -/
noncomputable def broydenUpdate (A : Matrix (Fin n) (Fin n) ℝ) (w y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + (1 / (w ⬝ᵥ w)) • vecMulVec (y - A *ᵥ w) w

/-- The update acts by `A⁺x = Ax + (w·x)/(w·w) (y − Aw)`. -/
theorem broydenUpdate_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (w y x : Fin n → ℝ) :
    broydenUpdate A w y *ᵥ x = A *ᵥ x + ((w ⬝ᵥ x) / (w ⬝ᵥ w)) • (y - A *ᵥ w) := by
  rw [broydenUpdate, add_mulVec, smul_mulVec, broyden_outer_mulVec, smul_smul]
  congr 2
  ring

/-- `w·w ≠ 0` for `w ≠ 0`. -/
theorem broyden_dot_self_ne {w : Fin n → ℝ} (hw : w ≠ 0) : w ⬝ᵥ w ≠ 0 := by
  intro h
  exact hw (dotProduct_self_eq_zero.1 h)

/-- HM, (15.14), p. 822: Broyden's update satisfies the secant condition `A^{s+1}w = y`. -/
theorem eq_15_14 (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0) (y : Fin n → ℝ) :
    broydenUpdate A w y *ᵥ w = y := by
  rw [broydenUpdate_mulVec, div_self (broyden_dot_self_ne hw), one_smul]
  abel

/-- HM, (15.15), p. 822: Broyden's update leaves `Az` unchanged for `z ⊥ w`. -/
theorem eq_15_15 (A : Matrix (Fin n) (Fin n) ℝ) (w y : Fin n → ℝ) {z : Fin n → ℝ}
    (hz : w ⬝ᵥ z = 0) : broydenUpdate A w y *ᵥ z = A *ᵥ z := by
  rw [broydenUpdate_mulVec, hz, zero_div, zero_smul, add_zero]

/-- HM, p. 823: (15.14) and (15.15) determine `A^{s+1}` uniquely: it is the update (15.16). -/
theorem eq_15_16_unique (A A' : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) (hsec : A' *ᵥ w = y) (horth : ∀ z, w ⬝ᵥ z = 0 → A' *ᵥ z = A *ᵥ z) :
    A' = broydenUpdate A w y := by
  have hww := broyden_dot_self_ne hw
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  set c := (w ⬝ᵥ v) / (w ⬝ᵥ w)
  have hz : w ⬝ᵥ (v - c • w) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [c]
    field_simp
    ring
  have hv : v = c • w + (v - c • w) := by abel
  have h1 : A' *ᵥ v = c • y + A *ᵥ (v - c • w) := by
    conv_lhs => rw [hv]
    rw [mulVec_add, mulVec_smul, hsec, horth _ hz]
  have h2 : broydenUpdate A w y *ᵥ v = c • y + A *ᵥ (v - c • w) := by
    rw [broydenUpdate_mulVec, mulVec_sub, mulVec_smul]
    simp only [c, smul_sub]
    abel
  rw [h1, h2]

/-- HM, p. 822 (Dennis and Schnabel 1983, pp. 170f.): among all `A'` with `A'w = y`, Broyden's
update is closest to `A` in the Frobenius norm. -/
theorem broyden_frobenius_min (A A' : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) (hsec : A' *ᵥ w = y) :
    ∑ i, ∑ j, (broydenUpdate A w y - A) i j ^ 2 ≤ ∑ i, ∑ j, (A' - A) i j ^ 2 := by
  have hww := broyden_dot_self_ne hw
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))) (Ne.symm hww)
  refine Finset.sum_le_sum (fun i _ => ?_)
  set c := (y - A *ᵥ w) i
  set r : Fin n → ℝ := fun j => (A' - A) i j
  have hrw : r ⬝ᵥ w = c := by
    have := congrFun (show (A' - A) *ᵥ w = y - A *ᵥ w by rw [sub_mulVec, hsec]) i
    simpa [mulVec, r, c] using this
  have hB : ∀ j, (broydenUpdate A w y - A) i j = c / (w ⬝ᵥ w) * w j := by
    intro j
    simp only [broydenUpdate, add_sub_cancel_left, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, c]
    ring
  have hlhs : ∑ j, (broydenUpdate A w y - A) i j ^ 2 = c ^ 2 / (w ⬝ᵥ w) := by
    simp only [hB, mul_pow]
    rw [← Finset.mul_sum]
    have : ∑ j, w j ^ 2 = w ⬝ᵥ w := by simp [dotProduct, sq]
    rw [this]
    field_simp
  have hsq : 0 ≤ ∑ j, (r j - c / (w ⬝ᵥ w) * w j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hexp : ∑ j, (r j - c / (w ⬝ᵥ w) * w j) ^ 2 =
      ∑ j, r j ^ 2 - 2 * (c / (w ⬝ᵥ w)) * (r ⬝ᵥ w) + (c / (w ⬝ᵥ w)) ^ 2 * (w ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hexp, hrw] at hsq
  rw [hlhs]
  have : c ^ 2 / (w ⬝ᵥ w) = 2 * (c / (w ⬝ᵥ w)) * c - (c / (w ⬝ᵥ w)) ^ 2 * (w ⬝ᵥ w) := by
    field_simp
    ring
  rw [this]
  change _ ≤ ∑ j, r j ^ 2
  linarith

/-- HM, p. 822: the linear map `D ↦ Dw`, whose kernel is the direction of the affine space of
solutions of the secant condition (15.14). -/
noncomputable def secantMap (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Fin n → ℝ where
  toFun D := D *ᵥ w
  map_add' D D' := add_mulVec D D' w
  map_smul' c D := smul_mulVec c D w

/-- HM, p. 822: for `w ≠ 0` the solutions of (15.14) are `A^{s+1} + D` with `Dw = 0`, and the
space of such `D` has dimension `n(n − 1)`. -/
theorem broyden_secant_dim (A : Matrix (Fin n) (Fin n) ℝ) {w : Fin n → ℝ} (hw : w ≠ 0)
    (y : Fin n → ℝ) :
    (∀ A' : Matrix (Fin n) (Fin n) ℝ,
      A' *ᵥ w = y ↔ A' - broydenUpdate A w y ∈ LinearMap.ker (secantMap w)) ∧
    Module.finrank ℝ (LinearMap.ker (secantMap w)) = n * (n - 1) := by
  refine ⟨fun A' => ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    change A' *ᵥ w = y ↔ (A' - broydenUpdate A w y) *ᵥ w = 0
    rw [sub_mulVec, eq_15_14 A hw y, sub_eq_zero]
  · have hww := broyden_dot_self_ne hw
    have hsurj : LinearMap.range (secantMap w) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro v
      refine ⟨(1 / (w ⬝ᵥ w)) • vecMulVec v w, ?_⟩
      change ((1 / (w ⬝ᵥ w)) • vecMulVec v w) *ᵥ w = v
      rw [smul_mulVec, broyden_outer_mulVec, smul_smul, one_div_mul_cancel hww, one_smul]
    have h := LinearMap.finrank_range_add_finrank_ker (secantMap w)
    rw [hsurj, finrank_top, Module.finrank_matrix, Module.finrank_fin_fun,
      Module.finrank_self] at h
    simp only [Fintype.card_fin, mul_one] at h
    rw [Nat.mul_sub, mul_one]
    exact Nat.eq_sub_of_add_eq' h

/-- HM, p. 823, footnote 8: the Sherman–Morrison formula. If `A` is invertible and
`1 + vᵀA⁻¹u ≠ 0`, then `(A + uvᵀ)⁻¹ = A⁻¹ − (A⁻¹u)(vᵀA⁻¹)/(1 + vᵀA⁻¹u)`. -/
theorem sherman_morrison {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) (u v : Fin n → ℝ)
    (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹ =
      A⁻¹ - (1 / (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  set d := 1 + v ⬝ᵥ (A⁻¹ *ᵥ u)
  have hAA : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hAu : A *ᵥ (A⁻¹ *ᵥ u) = u := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hdot : (v ᵥ* A⁻¹) ⬝ᵥ x = v ⬝ᵥ (A⁻¹ *ᵥ x) := (dotProduct_mulVec v A⁻¹ x).symm
  set p := v ⬝ᵥ (A⁻¹ *ᵥ x)
  set q := v ⬝ᵥ (A⁻¹ *ᵥ u)
  have hCx : (A⁻¹ - (1 / d) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹)) *ᵥ x =
      A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u) := by
    rw [sub_mulVec, smul_mulVec, broyden_outer_mulVec, hdot, smul_smul, one_div_mul_eq_div]
  have hAC : A *ᵥ (A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u)) = x - (p / d) • u := by
    rw [mulVec_sub, mulVec_smul, hAA, hAu]
  have hvC : v ⬝ᵥ (A⁻¹ *ᵥ x - (p / d) • (A⁻¹ *ᵥ u)) = p - p / d * q := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hcoef : p - p / d * q - p / d = 0 := by
    have hdq : d = 1 + q := rfl
    rw [hdq] at hd ⊢
    field_simp
    ring
  rw [hCx, add_mulVec, broyden_outer_mulVec, hAC, hvC]
  calc x - (p / d) • u + (p - p / d * q) • u = x + (p - p / d * q - p / d) • u := by module
    _ = x := by rw [hcoef, zero_smul, add_zero]

/-- HM, (15.17), p. 823: the inverse of Broyden's update. If `A` is invertible, `w ≠ 0` and
`wᵀA⁻¹y ≠ 0`, then `(A^{s+1})⁻¹ = A⁻¹ + (w − A⁻¹y)(wᵀA⁻¹)/(wᵀA⁻¹y)`. -/
theorem eq_15_17 {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det) {w : Fin n → ℝ}
    (hw : w ≠ 0) (y : Fin n → ℝ) (hd : w ⬝ᵥ (A⁻¹ *ᵥ y) ≠ 0) :
    (broydenUpdate A w y)⁻¹ =
      A⁻¹ + (1 / (w ⬝ᵥ (A⁻¹ *ᵥ y))) • vecMulVec (w - A⁻¹ *ᵥ y) (w ᵥ* A⁻¹) := by
  have hww := broyden_dot_self_ne hw
  refine inv_eq_right_inv ?_
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec]
  have hAA : A *ᵥ (A⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hAy : A *ᵥ (A⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hdot : (w ᵥ* A⁻¹) ⬝ᵥ x = w ⬝ᵥ (A⁻¹ *ᵥ x) := (dotProduct_mulVec w A⁻¹ x).symm
  set t := (w ⬝ᵥ (A⁻¹ *ᵥ x)) / (w ⬝ᵥ (A⁻¹ *ᵥ y))
  have hCx : (A⁻¹ + (1 / (w ⬝ᵥ (A⁻¹ *ᵥ y))) • vecMulVec (w - A⁻¹ *ᵥ y) (w ᵥ* A⁻¹)) *ᵥ x =
      A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y) := by
    rw [add_mulVec, smul_mulVec, broyden_outer_mulVec, hdot, smul_smul, one_div_mul_eq_div]
  have hAC : A *ᵥ (A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y)) = x + t • (A *ᵥ w - y) := by
    rw [mulVec_add, mulVec_smul, mulVec_sub, hAA, hAy]
  have hwC : w ⬝ᵥ (A⁻¹ *ᵥ x + t • (w - A⁻¹ *ᵥ y)) = t * (w ⬝ᵥ w) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    simp only [t]
    field_simp
    ring
  rw [hCx, broydenUpdate_mulVec, hAC, hwC, mul_div_assoc, div_self hww, mul_one]
  module

end HM.NonlinearEquations
