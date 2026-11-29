/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic

/-!
# Matrix algebra

HM, §12.6, pp. 730–734: matrix addition and multiplication (12.4)–(12.7), determinants
(12.8)–(12.10), rank, transpose and Hermitian transpose, the inverse and its cofactor formula
(12.11), symmetric, orthogonal and unitary matrices, the transpose rules (12.15) and the trace
(12.16)–(12.17). All are re-proved here in the book's form over an arbitrary field `K` (or a
commutative ring, where that is all that is needed), mostly from Mathlib.

* `eq_12_4`, `eq_12_5a`, `eq_12_5b`, `eq_12_6`, `eq_12_7a`–`eq_12_7c`; `mul_not_comm`:
  multiplication is not commutative.
* `eq_12_8` (the `2 × 2` determinant), `eq_12_9_row`, `eq_12_9_col` (Laplace expansion along
  any row or column), `eq_12_10a`, `eq_12_10b`.
* `rank_row_eq_col`: the row rank equals the column rank.
* `eq_12_11`: `aⁱʲ = (−1)^{i+j}|Aⱼᵢ|/|A|`; `inv_unique`: the inverse is unique;
  `no_inverse_of_det_zero`; `det_zero_of_zero_row`, `det_zero_of_dependent_rows`,
  `det_zero_of_dependent_cols`: matrices with a zero row or dependent rows or columns are
  singular.
* `eq_12_15a`–`eq_12_15d`, `conjTranspose_apply'` (the Hermitian transpose).
* `orthogonal_inv`, `unitary_inv`: `AᵀA = I` gives `A⁻¹ = Aᵀ` and `AAᵀ = I` (and similarly for
  `Aᴴ`).
* `eq_12_16`, `eq_12_17a`–`eq_12_17c` (`tr(AB) = tr(BA)` for rectangular `A`, `B`).
-/

namespace HM.LinearAlgebra

open Matrix

/-- **(12.4)** (HM, p. 731): `C = A + dB` is computed elementwise, `cᵢⱼ = aᵢⱼ + d bᵢⱼ`. -/
theorem eq_12_4 {K : Type*} [Field K] {n m : ℕ} (A B : Matrix (Fin n) (Fin m) K) (d : K)
    (i : Fin n) (j : Fin m) : (A + d • B) i j = A i j + d * B i j := rfl

/-- **(12.5a)** (HM, p. 731): `A + B = B + A`. -/
theorem eq_12_5a {K : Type*} [Field K] {n m : ℕ} (A B : Matrix (Fin n) (Fin m) K) :
    A + B = B + A := add_comm A B

/-- **(12.5b)** (HM, p. 731): `A + (B + C) = (A + B) + C`. -/
theorem eq_12_5b {K : Type*} [Field K] {n m : ℕ} (A B C : Matrix (Fin n) (Fin m) K) :
    A + (B + C) = (A + B) + C := (add_assoc A B C).symm

/-- **(12.6)** (HM, p. 731): `cᵢⱼ = Σₗ aᵢₗ bₗⱼ`. -/
theorem eq_12_6 {K : Type*} [Field K] {n m k : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) (i : Fin n) (j : Fin k) :
    (A * B) i j = ∑ l, A i l * B l j := rfl

/-- **(12.7a)** (HM, p. 731): `A(B + C) = AB + AC`. -/
theorem eq_12_7a {K : Type*} [Field K] {n m k : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B C : Matrix (Fin m) (Fin k) K) : A * (B + C) = A * B + A * C := Matrix.mul_add A B C

/-- **(12.7b)** (HM, p. 731): `A(BC) = (AB)C`. -/
theorem eq_12_7b {K : Type*} [Field K] {n m k l : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin l) K) :
    A * (B * C) = (A * B) * C := (Matrix.mul_assoc A B C).symm

/-- **(12.7c)** (HM, p. 731): `A(B + C)D = ABD + ACD`. -/
theorem eq_12_7c {K : Type*} [Field K] {n m k l : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B C : Matrix (Fin m) (Fin k) K) (D : Matrix (Fin k) (Fin l) K) :
    A * (B + C) * D = A * B * D + A * C * D := by
  rw [Matrix.mul_add, Matrix.add_mul]

/-- HM, p. 731: matrix multiplication is not commutative, `AB ≠ BA` in general. -/
theorem mul_not_comm : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **(12.8)** (HM, p. 732): `|A| = a₁₁a₂₂ − a₁₂a₂₁` for a `2 × 2` matrix. -/
theorem eq_12_8 {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := det_fin_two A

/-- **(12.9)** (HM, p. 732), expansion along row `i`: `|A| = Σⱼ aᵢⱼ(−1)^{i+j}|Aᵢⱼ|`, where `Aᵢⱼ`
deletes row `i` and column `j`. -/
theorem eq_12_9_row {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) :
    A.det = ∑ j, A i j * (-1) ^ (i + j : ℕ) * (A.submatrix i.succAbove j.succAbove).det := by
  rw [det_succ_row A i]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **(12.9)** (HM, p. 732), expansion along column `j`: `|A| = Σᵢ aᵢⱼ(−1)^{i+j}|Aᵢⱼ|`. -/
theorem eq_12_9_col {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (j : Fin (n + 1)) :
    A.det = ∑ i, A i j * (-1) ^ (i + j : ℕ) * (A.submatrix i.succAbove j.succAbove).det := by
  rw [det_succ_column A j]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **(12.10a)** (HM, p. 732): `|cA| = cⁿ|A|`. -/
theorem eq_12_10a {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : K) :
    (c • A).det = c ^ n * A.det := by
  rw [det_smul, Fintype.card_fin]

/-- **(12.10b)** (HM, p. 732): `|AB| = |A||B|`. -/
theorem eq_12_10b {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).det = A.det * B.det := det_mul A B

/-- HM, p. 732: the maximal number of linearly independent rows of `A` equals the maximal number
of linearly independent columns. -/
theorem rank_row_eq_col {K : Type*} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    Module.finrank K (Submodule.span K (Set.range A.row)) =
      Module.finrank K (Submodule.span K (Set.range A.col)) := by
  rw [← rank_eq_finrank_span_row, rank_eq_finrank_span_cols]

/-- HM, p. 732: the Hermitian transpose, `(Aᴴ)ᵢⱼ = āⱼᵢ`. -/
theorem conjTranspose_apply' {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (i : Fin m) (j : Fin n) :
    Aᴴ i j = (starRingEnd ℂ) (A j i) := rfl

/-- **(12.11)** (HM, p. 733): if `|A| ≠ 0`, the inverse is `aⁱʲ = (−1)^{i+j}|Aⱼᵢ|/|A|`, where
`Aⱼᵢ` deletes row `j` and column `i`, and it solves `AA⁻¹ = I`. -/
theorem eq_12_11 {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hA : A.det ≠ 0) (i j : Fin (n + 1)) :
    A⁻¹ i j = (-1) ^ (i + j : ℕ) * (A.submatrix j.succAbove i.succAbove).det / A.det ∧
      A * A⁻¹ = 1 := by
  refine ⟨?_, mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)⟩
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix,
    smul_eq_mul, Nat.add_comm (j : ℕ)]
  ring

/-- HM, p. 733: if it exists, the inverse is unique: `AB = I` forces `B = A⁻¹`. -/
theorem inv_unique {K : Type*} [Field K] {n : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (h : A * B = 1) : B = A⁻¹ := (inv_eq_right_inv h).symm

/-- HM, p. 733: if `|A| = 0` the inverse does not exist. -/
theorem no_inverse_of_det_zero {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : A.det = 0) : ¬ ∃ B, A * B = 1 := by
  rintro ⟨B, hB⟩
  exact det_ne_zero_of_right_inverse hB hA

/-- HM, p. 733: a matrix with a row of zeros has `|A| = 0`, so no inverse. -/
theorem det_zero_of_zero_row {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (i : Fin n) (h : ∀ j, A i j = 0) : A.det = 0 := det_eq_zero_of_row_eq_zero i h

/-- HM, p. 733: a matrix with linearly dependent rows has `|A| = 0`. -/
theorem det_zero_of_dependent_rows {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : ¬ LinearIndependent K (fun i => A i)) : A.det = 0 :=
  det_eq_zero_of_not_linearIndependent_rows h

/-- HM, p. 733: a matrix with linearly dependent columns has `|A| = 0`. -/
theorem det_zero_of_dependent_cols {K : Type*} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : ¬ LinearIndependent K (fun i => Aᵀ i)) : A.det = 0 :=
  det_eq_zero_of_not_linearIndependent_cols h

/-- **(12.15a)** (HM, p. 734): `(A′)′ = A`. -/
theorem eq_12_15a {K : Type*} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K) : Aᵀᵀ = A :=
  transpose_transpose A

/-- **(12.15b)** (HM, p. 734): `(A + B)′ = A′ + B′`. -/
theorem eq_12_15b {K : Type*} [Field K] {n m : ℕ} (A B : Matrix (Fin n) (Fin m) K) :
    (A + B)ᵀ = Aᵀ + Bᵀ := transpose_add A B

/-- **(12.15c)** (HM, p. 734): `(AB)′ = B′A′`. -/
theorem eq_12_15c {K : Type*} [Field K] {n m k : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) : (A * B)ᵀ = Bᵀ * Aᵀ := transpose_mul A B

/-- **(12.15d)** (HM, p. 734): `(A⁻¹)′ = (A′)⁻¹`. -/
theorem eq_12_15d {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A⁻¹ᵀ = Aᵀ⁻¹ := transpose_nonsing_inv A

/-- HM, p. 734: an orthogonal matrix, `AᵀA = I`, has `A⁻¹ = Aᵀ` and also `AAᵀ = I`. -/
theorem orthogonal_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ * A = 1) :
    A⁻¹ = Aᵀ ∧ A * Aᵀ = 1 :=
  ⟨inv_eq_left_inv h, mul_eq_one_comm.1 h⟩

/-- HM, p. 734: a unitary matrix, `AᴴA = I`, has `A⁻¹ = Aᴴ` and also `AAᴴ = I`. -/
theorem unitary_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (h : Aᴴ * A = 1) :
    A⁻¹ = Aᴴ ∧ A * Aᴴ = 1 :=
  ⟨inv_eq_left_inv h, mul_eq_one_comm.1 h⟩

/-- **(12.16)** (HM, p. 734): `tr A = Σᵢ aᵢᵢ`. -/
theorem eq_12_16 {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    A.trace = ∑ i, A i i := rfl

/-- **(12.17a)** (HM, p. 734): `tr(A + B) = tr A + tr B`. -/
theorem eq_12_17a {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    (A + B).trace = A.trace + B.trace := trace_add A B

/-- **(12.17b)** (HM, p. 734): `tr(AB) = tr(BA)` whenever `AB` is square (`A` is `n × m`, `B` is
`m × n`). -/
theorem eq_12_17b {K : Type*} [Field K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) : (A * B).trace = (B * A).trace := trace_mul_comm A B

/-- **(12.17c)** (HM, p. 734): `tr(Aᵀ) = tr A`. -/
theorem eq_12_17c {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Aᵀ.trace = A.trace := trace_transpose A

end HM.LinearAlgebra
