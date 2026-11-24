/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Basic.Real.Basic

/-!
# The inverse of a partitioned matrix

HM, (12.12)–(12.14), p. 733. For `A = [A₁₁ A₁₂; A₂₁ A₂₂]` with inverse
`A⁻¹ = [A¹¹ A¹²; A²¹ A²²]` (blocks `A^{ij} = toBlocksᵢⱼ A⁻¹`):

* `eq_12_13`: if `A` and `A₁₁` are invertible, then `A²² = (A₂₂ − A₂₁A₁₁⁻¹A₁₂)⁻¹`,
  `A¹¹ = A₁₁⁻¹ + A₁₁⁻¹A₁₂A²²A₂₁A₁₁⁻¹`, `A¹² = −A₁₁⁻¹A₁₂A²²`, `A²¹ = −A²²A₂₁A₁₁⁻¹`.
* `eq_12_14`: if `A` and `A₂₂` are invertible, then `A¹¹ = (A₁₁ − A₁₂A₂₂⁻¹A₂₁)⁻¹`,
  `A¹² = −A¹¹A₁₂A₂₂⁻¹`, `A²¹ = −A₂₂⁻¹A₂₁A¹¹`, `A²² = A₂₂⁻¹ + A₂₂⁻¹A₂₁A¹¹A₁₂A₂₂⁻¹`.
* `pi_det_eq_schur₁₁`, `pi_det_eq_schur₂₂`: `|A| = |A₁₁||A₂₂ − A₂₁A₁₁⁻¹A₁₂|` and its mirror, so
  the Schur complements are invertible exactly when `A` is.

**Corrections.** The last line of (12.13) is printed `A²² = A₂₂ − A₂₁A₁₁⁻¹A₁₂`, without the
inverse (`eq_12_13_printed_false`). The last line of (12.14) is printed
`A²² = A₂₂⁻¹ + A₂₂⁻¹A₁₂A¹¹A₁₂A₂₂⁻¹`, with `A₁₂` in place of `A₂₁`; the product is not even
defined unless the two blocks have the same size, and then it is false
(`eq_12_14_printed_false`).
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, p. 733: with `A₁₁` invertible, `|A| = |A₁₁| · |A₂₂ − A₂₁A₁₁⁻¹A₁₂|`. -/
theorem pi_det_eq_schur₁₁ {K : Type*} [Field K] {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) K) (A₁₂ : Matrix (Fin n₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) K) (A₂₂ : Matrix (Fin n₂) (Fin n₂) K) (h₁₁ : A₁₁.det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det = A₁₁.det * (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂).det := by
  have : Invertible A₁₁ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h₁₁)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- HM, p. 733: with `A₂₂` invertible, `|A| = |A₂₂| · |A₁₁ − A₁₂A₂₂⁻¹A₂₁|`. -/
theorem pi_det_eq_schur₂₂ {K : Type*} [Field K] {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) K) (A₁₂ : Matrix (Fin n₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) K) (A₂₂ : Matrix (Fin n₂) (Fin n₂) K) (h₂₂ : A₂₂.det ≠ 0) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det = A₂₂.det * (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁).det := by
  have : Invertible A₂₂ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h₂₂)
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

/-- **(12.13)** (HM, p. 733), corrected: if `A` and `A₁₁` are invertible, the blocks of `A⁻¹`
are `A²² = (A₂₂ − A₂₁A₁₁⁻¹A₁₂)⁻¹`, `A¹¹ = A₁₁⁻¹ + A₁₁⁻¹A₁₂A²²A₂₁A₁₁⁻¹`, `A¹² = −A₁₁⁻¹A₁₂A²²`
and `A²¹ = −A²²A₂₁A₁₁⁻¹`. -/
theorem eq_12_13 {K : Type*} [Field K] {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) K) (A₁₂ : Matrix (Fin n₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) K) (A₂₂ : Matrix (Fin n₂) (Fin n₂) K) (h₁₁ : A₁₁.det ≠ 0)
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det ≠ 0) :
    let Ai := (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹
    Ai.toBlocks₂₂ = (A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂)⁻¹ ∧
      Ai.toBlocks₁₁ = A₁₁⁻¹ + A₁₁⁻¹ * A₁₂ * Ai.toBlocks₂₂ * A₂₁ * A₁₁⁻¹ ∧
      Ai.toBlocks₁₂ = -(A₁₁⁻¹ * A₁₂ * Ai.toBlocks₂₂) ∧
      Ai.toBlocks₂₁ = -(Ai.toBlocks₂₂ * A₂₁ * A₁₁⁻¹) := by
  intro Ai
  have : Invertible A₁₁ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h₁₁)
  have hS : (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂).det ≠ 0 := by
    intro h0
    rw [det_fromBlocks₁₁, h0, mul_zero] at hA
    exact hA rfl
  have : Invertible (A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hS)
  have : Invertible (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hA)
  have h := invOf_fromBlocks₁₁_eq A₁₁ A₁₂ A₂₁ A₂₂
  simp only [invOf_eq_nonsing_inv] at h
  simp [Ai, h]

/-- **(12.14)** (HM, p. 733), corrected: if `A` and `A₂₂` are invertible, the blocks of `A⁻¹`
are `A¹¹ = (A₁₁ − A₁₂A₂₂⁻¹A₂₁)⁻¹`, `A¹² = −A¹¹A₁₂A₂₂⁻¹`, `A²¹ = −A₂₂⁻¹A₂₁A¹¹` and
`A²² = A₂₂⁻¹ + A₂₂⁻¹A₂₁A¹¹A₁₂A₂₂⁻¹` (the book prints `A₁₂` for the `A₂₁` here). -/
theorem eq_12_14 {K : Type*} [Field K] {n₁ n₂ : ℕ}
    (A₁₁ : Matrix (Fin n₁) (Fin n₁) K) (A₁₂ : Matrix (Fin n₁) (Fin n₂) K)
    (A₂₁ : Matrix (Fin n₂) (Fin n₁) K) (A₂₂ : Matrix (Fin n₂) (Fin n₂) K) (h₂₂ : A₂₂.det ≠ 0)
    (hA : (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det ≠ 0) :
    let Ai := (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹
    Ai.toBlocks₁₁ = (A₁₁ - A₁₂ * A₂₂⁻¹ * A₂₁)⁻¹ ∧
      Ai.toBlocks₁₂ = -(Ai.toBlocks₁₁ * A₁₂ * A₂₂⁻¹) ∧
      Ai.toBlocks₂₁ = -(A₂₂⁻¹ * A₂₁ * Ai.toBlocks₁₁) ∧
      Ai.toBlocks₂₂ = A₂₂⁻¹ + A₂₂⁻¹ * A₂₁ * Ai.toBlocks₁₁ * A₁₂ * A₂₂⁻¹ := by
  intro Ai
  have : Invertible A₂₂ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 h₂₂)
  have hS : (A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁).det ≠ 0 := by
    intro h0
    rw [det_fromBlocks₂₂, h0, mul_zero] at hA
    exact hA rfl
  have : Invertible (A₁₁ - A₁₂ * ⅟A₂₂ * A₂₁) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hS)
  have : Invertible (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :=
    invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hA)
  have h := invOf_fromBlocks₂₂_eq A₁₁ A₁₂ A₂₁ A₂₂
  simp only [invOf_eq_nonsing_inv] at h
  simp [Ai, h]

/-- HM, (12.13), p. 733, as printed, is false: with `A₁₁ = 1`, `A₁₂ = A₂₁ = 0`, `A₂₂ = 2`
(`1 × 1` blocks), `A²² = 1/2`, not `A₂₂ − A₂₁A₁₁⁻¹A₁₂ = 2`. -/
theorem eq_12_13_printed_false :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin 1) (Fin 1) ℝ), A₁₁.det ≠ 0 ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det ≠ 0 ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₂₂ ≠ A₂₂ - A₂₁ * A₁₁⁻¹ * A₁₂ := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by simp
  have h2 : (2 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by
    simp [Matrix.ofNat_apply]
  have hA : (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (2 : Matrix (Fin 1) (Fin 1) ℝ)).det ≠ 0 := by
    rw [pi_det_eq_schur₁₁ _ _ _ _ h1]
    simpa using h2
  refine ⟨1, 0, 0, 2, h1, hA, ?_⟩
  rw [(eq_12_13 _ _ _ _ h1 hA).1]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
  intro h
  have h3 : (2 : Matrix (Fin 1) (Fin 1) ℝ) * 2⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h2)
  rw [h] at h3
  have := congrFun (congrFun h3 0) 0
  norm_num [Matrix.mul_apply, Matrix.ofNat_apply] at this

/-- HM, (12.14), p. 733, as printed, is false: with `A₁₁ = A₁₂ = A₂₂ = 1`, `A₂₁ = 0` (`1 × 1`
blocks), `A²² = 1`, while the printed `A₂₂⁻¹ + A₂₂⁻¹A₁₂A¹¹A₁₂A₂₂⁻¹ = 2`. -/
theorem eq_12_14_printed_false :
    ∃ (A₁₁ A₁₂ A₂₁ A₂₂ : Matrix (Fin 1) (Fin 1) ℝ), A₂₂.det ≠ 0 ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).det ≠ 0 ∧
      (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₂₂ ≠
        A₂₂⁻¹ + A₂₂⁻¹ * A₁₂ * (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)⁻¹.toBlocks₁₁ * A₁₂ * A₂₂⁻¹ := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0 := by simp
  have hA : (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)).det ≠ 0 := by
    rw [pi_det_eq_schur₂₂ _ _ _ _ h1]
    simp
  refine ⟨1, 1, 0, 1, h1, hA, ?_⟩
  obtain ⟨h11, -, -, h22⟩ := eq_12_14 _ _ _ _ h1 hA
  rw [h22, h11]
  simp only [inv_one, Matrix.mul_zero, sub_zero, add_zero, Matrix.mul_one]
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num at this

end HM.LinearAlgebra
