/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The Stackelberg problem: the model

Ljungqvist and Sargent (LS), §19.2, pp. 840–842.

The state is `y = (z, x)`: `z ∈ ℝ^Z` the natural, predetermined state and `x ∈ ℝ^W` the
forward-looking variables. A vector on `Z ⊕ W` is written `Sum.elim z x`, a block matrix
`fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`, and a matrix with row blocks `fromRows B₁ B₂`.

* The matrix on the left of (19.2.3) has determinant `det G₂₂`, so it is invertible iff `G₂₂` is
  (`model_lhs_det`, `model_lhs_isUnit`).
* (19.2.3) blockwise: its first block is `z' = Â₁₁z + Â₁₂x + B̂₁u`, its second block
  `G₂₁z' + G₂₂x' = Â₂₁z + Â₂₂x + B̂₂u` (`eq_19_2_3`).
* (19.2.4)–(19.2.5): multiplying by the inverse of the left matrix gives `y' = Ay + Bu` with
  `A = L⁻¹Â`, `B = L⁻¹B̂` (`eq_19_2_4`).
* (19.2.6): when `Â₂₂` is invertible the second block is
  `x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` with `φ₀ = Â₂₂⁻¹G₂₂`, `φ₁ = −Â₂₂⁻¹Â₂₁`,
  `φ₂ = Â₂₂⁻¹G₂₁`, `φ₃ = −Â₂₂⁻¹B̂₂` (`eq_19_2_6`).

**Departure.** The book writes `φ₀ = Â₂₂⁻¹G₂₂` without stating that `Â₂₂` is invertible; it is
an explicit hypothesis here. The book's `φ₁, φ₂, φ₃` are not written out; they are given above.
-/

namespace LS.DynamicStackelberg

open Matrix

variable {Z W U : Type*} [Fintype Z] [Fintype W] [Fintype U] [DecidableEq Z] [DecidableEq W]

/-- LS, (19.2.3), p. 841: the matrix `[[I, 0], [G₂₁, G₂₂]]` on the left of (19.2.3) has
determinant `det G₂₂`. -/
theorem model_lhs_det (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) :
    (fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22).det = G22.det := by
  rw [det_fromBlocks_zero₁₂, det_one, one_mul]

/-- LS, p. 841: "the matrix on the left is invertible" holds iff `G₂₂` is invertible. -/
theorem model_lhs_isUnit (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) :
    IsUnit (fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22).det ↔ IsUnit G22.det := by
  rw [model_lhs_det]

omit [DecidableEq W] in
/-- LS, (19.2.3), p. 841, blockwise: with `y = (z, x)`, `y' = (z', x')`,
`B̂ = [B̂₁; B̂₂]`, system (19.2.3) says `z' = Â₁₁z + Â₁₂x + B̂₁u` (the natural state) and
`G₂₁z' + G₂₂x' = Â₂₁z + Â₂₂x + B̂₂u` (the followers' block). -/
theorem eq_19_2_3 (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) (A11 : Matrix Z Z ℝ)
    (A12 : Matrix Z W ℝ) (A21 : Matrix W Z ℝ) (A22 : Matrix W W ℝ) (B1 : Matrix Z U ℝ)
    (B2 : Matrix W U ℝ) (z z' : Z → ℝ) (x x' : W → ℝ) (u : U → ℝ) :
    fromBlocks (1 : Matrix Z Z ℝ) 0 G21 G22 *ᵥ Sum.elim z' x' =
        fromBlocks A11 A12 A21 A22 *ᵥ Sum.elim z x + fromRows B1 B2 *ᵥ u ↔
      z' = A11 *ᵥ z + A12 *ᵥ x + B1 *ᵥ u ∧
        G21 *ᵥ z' + G22 *ᵥ x' = A21 *ᵥ z + A22 *ᵥ x + B2 *ᵥ u := by
  rw [fromBlocks_mulVec, fromBlocks_mulVec, fromRows_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, add_zero]
  constructor
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h (Sum.inl i)
    · simpa using congrFun h (Sum.inr i)
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · simp [h1]
    · simpa using congrFun h2 i

/-- LS, (19.2.4)–(19.2.5), p. 841: if the left matrix `L` of (19.2.3) is invertible, then
`L y' = Ây + B̂u` iff `y' = Ay + Bu` with `A = L⁻¹Â` and `B = L⁻¹B̂`. -/
theorem eq_19_2_4 {L Ahat : Matrix (Z ⊕ W) (Z ⊕ W) ℝ} (Bhat : Matrix (Z ⊕ W) U ℝ)
    (hL : IsUnit L.det) (y y' : Z ⊕ W → ℝ) (u : U → ℝ) :
    L *ᵥ y' = Ahat *ᵥ y + Bhat *ᵥ u ↔ y' = (L⁻¹ * Ahat) *ᵥ y + (L⁻¹ * Bhat) *ᵥ u := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  constructor
  · intro h
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hL, one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]

omit [DecidableEq Z] in
/-- LS, (19.2.6), p. 842: if `Â₂₂` is invertible, the second block of (19.2.3),
`G₂₁z_{t+1} + G₂₂x_{t+1} = Â₂₁z_t + Â₂₂x_t + B̂₂u_t`, is equivalent to
`x_t = φ₁z_t + φ₂z_{t+1} + φ₃u_t + φ₀x_{t+1}` with `φ₀ = Â₂₂⁻¹G₂₂`, `φ₁ = −Â₂₂⁻¹Â₂₁`,
`φ₂ = Â₂₂⁻¹G₂₁` and `φ₃ = −Â₂₂⁻¹B̂₂`. -/
theorem eq_19_2_6 (G21 : Matrix W Z ℝ) (G22 : Matrix W W ℝ) (A21 : Matrix W Z ℝ)
    {A22 : Matrix W W ℝ} (hA : IsUnit A22.det) (B2 : Matrix W U ℝ) (z z' : Z → ℝ)
    (x x' : W → ℝ) (u : U → ℝ) :
    G21 *ᵥ z' + G22 *ᵥ x' = A21 *ᵥ z + A22 *ᵥ x + B2 *ᵥ u ↔
      x = (-(A22⁻¹ * A21)) *ᵥ z + (A22⁻¹ * G21) *ᵥ z' + (-(A22⁻¹ * B2)) *ᵥ u +
        (A22⁻¹ * G22) *ᵥ x' := by
  simp only [neg_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have hx : A22 *ᵥ x = G21 *ᵥ z' + G22 *ᵥ x' - A21 *ᵥ z - B2 *ᵥ u := by
      rw [h]
      abel
    have : x = A22⁻¹ *ᵥ (A22 *ᵥ x) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
    rw [this, hx, mulVec_sub, mulVec_sub, mulVec_add]
    abel
  · intro h
    have hx : A22 *ᵥ x = -(A21 *ᵥ z) + G21 *ᵥ z' - B2 *ᵥ u + G22 *ᵥ x' := by
      rw [h]
      simp only [mulVec_add, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hA,
        Matrix.one_mul]
      abel
    rw [hx]
    abel

end LS.DynamicStackelberg
