/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Kronecker product and the vec operator

HM, (12.18)–(12.21), pp. 734–735, over a commutative ring `K`. The Kronecker product `A ⊗ B` is
Mathlib's `A ⊗ₖ B`, indexed by pairs; `vec A` stacks the columns of `A` (Mathlib's `Matrix.vec`,
indexed by (column, row) pairs, in the book's column-major order).

* `eq_12_18`: the `(i, k), (j, l)` entry of `A ⊗ B` is `aᵢⱼ bₖₗ`, the blocks `aᵢⱼB`.
* `eq_12_19a`–`eq_12_19e`: `(A ⊗ B)′ = A′ ⊗ B′`, `A ⊗ (B + C) = A ⊗ B + A ⊗ C`,
  `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`, `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹`, `tr(A ⊗ B) = tr A tr B`.
* `eq_12_20`: the entries of `vec A`; `eq_12_21a`, `eq_12_21b_left`, `eq_12_21b_right`,
  `eq_12_21c_left`, `eq_12_21c_mid`, `eq_12_21c_right`: the three vec rules in all five printed
  forms.

The printed (12.18) has `sn2 B` for `an2 B` in its last row (a typesetting slip).
-/

namespace HM.LinearAlgebra

open Matrix
open scoped Kronecker

/-- **(12.18)** (HM, p. 734): `A ⊗ B` is the block matrix with blocks `aᵢⱼB`: its entry in row
`(i, k)` and column `(j, l)` is `aᵢⱼ bₖₗ`. -/
theorem eq_12_18 {K : Type*} [CommRing K] {n m p q : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin p) (Fin q) K) (i : Fin n) (j : Fin m) (k : Fin p) (l : Fin q) :
    (A ⊗ₖ B) (i, k) (j, l) = A i j * B k l := kronecker_apply A B i k j l

/-- **(12.19a)** (HM, p. 734): `(A ⊗ B)ᵀ = Aᵀ ⊗ Bᵀ`. -/
theorem eq_12_19a {K : Type*} [CommRing K] {n m p q : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin p) (Fin q) K) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (kroneckerMap_transpose _ A B).symm

/-- **(12.19b)** (HM, p. 734): `A ⊗ (B + C) = A ⊗ B + A ⊗ C`. -/
theorem eq_12_19b {K : Type*} [CommRing K] {n m p q : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B C : Matrix (Fin p) (Fin q) K) : A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C :=
  kronecker_add A B C

/-- **(12.19c)** (HM, p. 734): `(A ⊗ B)(C ⊗ D) = AC ⊗ BD`. -/
theorem eq_12_19c {K : Type*} [CommRing K] {n m k p q r : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin p) (Fin q) K) (C : Matrix (Fin m) (Fin k) K) (D : Matrix (Fin q) (Fin r) K) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) :=
  (mul_kronecker_mul A C B D).symm

/-- **(12.19d)** (HM, p. 734): `(A ⊗ B)⁻¹ = A⁻¹ ⊗ B⁻¹`. -/
theorem eq_12_19d {K : Type*} [CommRing K] {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin p) (Fin p) K) : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ :=
  inv_kronecker A B

/-- **(12.19e)** (HM, p. 734): `tr(A ⊗ B) = tr(A) tr(B)`. -/
theorem eq_12_19e {K : Type*} [CommRing K] {n p : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin p) (Fin p) K) : (A ⊗ₖ B).trace = A.trace * B.trace :=
  trace_kronecker A B

/-- **(12.20)** (HM, p. 735): `vec A` stacks the columns of `A`; its entry at position
`(j, i)` (column `j`, row `i`) is `aᵢⱼ`. -/
theorem eq_12_20 {K : Type*} [CommRing K] {n m : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (i : Fin n) (j : Fin m) : vec A (j, i) = A i j := rfl

/-- **(12.21a)** (HM, p. 735): `vec(A + B) = vec A + vec B`. -/
theorem eq_12_21a {K : Type*} [CommRing K] {n m : ℕ} (A B : Matrix (Fin n) (Fin m) K) :
    vec (A + B) = vec A + vec B := vec_add A B

/-- **(12.21b)** (HM, p. 735), first form: `vec(AB) = (I ⊗ A) vec B`. -/
theorem eq_12_21b_left {K : Type*} [CommRing K] {n m k : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) : vec (A * B) = ((1 : Matrix (Fin k) (Fin k) K) ⊗ₖ A) *ᵥ vec B :=
  vec_mul_eq_mulVec A B

/-- **(12.21b)** (HM, p. 735), second form: `vec(AB) = (B′ ⊗ I) vec A`. -/
theorem eq_12_21b_right {K : Type*} [CommRing K] {n m k : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) :
    vec (A * B) = (Bᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) *ᵥ vec A := by
  rw [kronecker_mulVec_vec, transpose_transpose, Matrix.one_mul]

/-- **(12.21c)** (HM, p. 735), first form: `vec(ABC) = (C′ ⊗ A) vec B`. -/
theorem eq_12_21c_left {K : Type*} [CommRing K] {n m k l : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin l) K) :
    vec (A * B * C) = (Cᵀ ⊗ₖ A) *ᵥ vec B := by
  rw [kronecker_mulVec_vec, transpose_transpose]

/-- **(12.21c)** (HM, p. 735), second form: `vec(ABC) = (I ⊗ AB) vec C`. -/
theorem eq_12_21c_mid {K : Type*} [CommRing K] {n m k l : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin l) K) :
    vec (A * B * C) = ((1 : Matrix (Fin l) (Fin l) K) ⊗ₖ (A * B)) *ᵥ vec C :=
  vec_mul_eq_mulVec (A * B) C

/-- **(12.21c)** (HM, p. 735), third form: `vec(ABC) = (C′B′ ⊗ I) vec A`. -/
theorem eq_12_21c_right {K : Type*} [CommRing K] {n m k l : ℕ} (A : Matrix (Fin n) (Fin m) K)
    (B : Matrix (Fin m) (Fin k) K) (C : Matrix (Fin k) (Fin l) K) :
    vec (A * B * C) = ((Cᵀ * Bᵀ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) K)) *ᵥ vec A := by
  rw [kronecker_mulVec_vec, ← transpose_mul, transpose_transpose, Matrix.one_mul,
    Matrix.mul_assoc]

end HM.LinearAlgebra
