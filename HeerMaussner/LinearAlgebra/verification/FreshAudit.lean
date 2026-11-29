import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import DifferenceEquations.Spectral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Basic
import DifferenceEquations.QZ
import Mathlib.Order.WithBot
import AKMMQuantitativeMethods.Cholesky
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Logic.Equiv.Fintype
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Complex numbers

HM, §12.2, pp. 727–729. A complex number `c = α + iβ`, its modulus `r = √(α² + β²)`, its
conjugate, sums and products, polar coordinates `c = r(cos θ + i sin θ)`, De Moivre's formula
(12.1) and the limit (12.2).

* `cn_modulus`: `|c| = √(α² + β²)`; `cn_polar`: every `c` is `|c|(cos θ + i sin θ)` with
  `θ = arg c`.
* `cn_add`, `cn_mul`, `cn_conj`: the component formulas for `c₁ + c₂`, `c₁c₂` and `c̄`.
* `cn_polar_mul`: `c₁c₂ = r₁r₂[cos(θ₁ + θ₂) + i sin(θ₁ + θ₂)]` (footnote 1).
* `eq_12_1`: De Moivre, `cᵗ = rᵗ[cos(tθ) + i sin(tθ)]`.
* `eq_12_2`: `|cᵗ| = rᵗ → 0` for `r ∈ (0, 1)`; `cn_pow_tendsto_zero_iff`: `cᵗ → 0` iff `c` lies
  inside the unit circle, the claim of the paragraph after (12.2).
-/

namespace HM.LinearAlgebra

open Complex Filter Topology

/-- HM, p. 728: the modulus of `c = α + iβ` is `r = √(α² + β²)`. -/
theorem cn_modulus (α β : ℝ) : ‖(α : ℂ) + β * I‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- HM, p. 727, Figure 12.1: polar coordinates, `c = r(cos θ + i sin θ)` with `r = |c|` and
`θ = arg c`. -/
theorem cn_polar (c : ℂ) : c = ‖c‖ * (cos (arg c) + sin (arg c) * I) :=
  (norm_mul_cos_add_sin_mul_I c).symm

/-- HM, p. 728: `c₁ + c₂ = α₁ + α₂ + i(β₁ + β₂)`. -/
theorem cn_add (α₁ β₁ α₂ β₂ : ℝ) :
    ((α₁ : ℂ) + β₁ * I) + ((α₂ : ℂ) + β₂ * I) = ((α₁ + α₂ : ℝ) : ℂ) + ((β₁ + β₂ : ℝ) : ℂ) * I := by
  push_cast; ring

/-- HM, p. 728: `c₁c₂ = (α₁α₂ − β₁β₂) + i(α₁β₂ + α₂β₁)`. -/
theorem cn_mul (α₁ β₁ α₂ β₂ : ℝ) :
    ((α₁ : ℂ) + β₁ * I) * ((α₂ : ℂ) + β₂ * I) =
      ((α₁ * α₂ - β₁ * β₂ : ℝ) : ℂ) + ((α₁ * β₂ + α₂ * β₁ : ℝ) : ℂ) * I := by
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- HM, p. 728: the conjugate of `α + iβ` is `α − iβ`. -/
theorem cn_conj (α β : ℝ) : (starRingEnd ℂ) ((α : ℂ) + β * I) = (α : ℂ) - β * I := by
  simp [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- HM, p. 728 and footnote 1: in polar coordinates,
`c₁c₂ = r₁r₂[cos(θ₁ + θ₂) + i sin(θ₁ + θ₂)]`. -/
theorem cn_polar_mul (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : ℂ) * (cos θ₁ + sin θ₁ * I)) * ((r₂ : ℂ) * (cos θ₂ + sin θ₂ * I)) =
      (r₁ * r₂ : ℂ) * (cos ((θ₁ + θ₂ : ℝ) : ℂ) + sin ((θ₁ + θ₂ : ℝ) : ℂ) * I) := by
  push_cast
  rw [cos_add, sin_add]
  ring_nf
  rw [I_sq]
  ring

/-- **(12.1)** (HM, p. 728), De Moivre: `cᵗ = rᵗ[cos(tθ) + i sin(tθ)]` for every `t ∈ ℕ`. -/
theorem eq_12_1 (r θ : ℝ) (t : ℕ) :
    ((r : ℂ) * (cos θ + sin θ * I)) ^ t = (r : ℂ) ^ t * (cos (t * θ) + sin (t * θ) * I) := by
  rw [mul_pow, cos_add_sin_mul_I_pow]

/-- HM, p. 728: `|cᵗ| = rᵗ` for `c = r(cos θ + i sin θ)` with `r ≥ 0`. -/
theorem cn_norm_pow (r θ : ℝ) (hr : 0 ≤ r) (t : ℕ) :
    ‖((r : ℂ) * (cos θ + sin θ * I)) ^ t‖ = r ^ t := by
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  have h1 : ‖cos (θ : ℂ) + sin θ * I‖ = 1 := by
    rw [← ofReal_cos, ← ofReal_sin, cn_modulus, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [h1, mul_one]

/-- **(12.2)** (HM, p. 729): for `r ∈ (0, 1)`, `lim |cᵗ| = lim rᵗ = 0`. -/
theorem eq_12_2 (r θ : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun t : ℕ => ‖((r : ℂ) * (cos θ + sin θ * I)) ^ t‖) atTop (𝓝 0) := by
  simp only [cn_norm_pow r θ hr0.le]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1

/-- HM, p. 729: the sequence `cᵗ` converges to the origin exactly when `c` lies inside the unit
circle, `|c| < 1`. -/
theorem cn_pow_tendsto_zero_iff (c : ℂ) :
    Tendsto (fun t : ℕ => c ^ t) atTop (𝓝 0) ↔ ‖c‖ < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Vectors, norms and linear independence

HM, §§12.3–12.5, pp. 729–730, and the matrix norm of §12.6, p. 731.

* `vec_axpy`: `z = y + bx` componentwise (§12.3).
* `eq_12_3`: the three norm axioms (12.3), for any real normed space.
* `norm_sup_eq`: on `ℝⁿ` with Mathlib's product norm, `‖x‖∞ = max_i |xᵢ|` (the maximum is
  attained and bounds every `|xᵢ|`); `norm_two_eq`: `‖x‖₂ = (Σ xᵢ²)^{1/2}`.
* `linIndep_iff_book`: the book's definition of linear independence;
  `basis_representation`: `n` linearly independent vectors of `ℝⁿ` form a basis, every `x` is a
  combination `Σ aᵢvᵢ`, and the coefficients are unique (§12.5).
* `matrix_norm_two_eq`: the `ℓ²` norm of a matrix is the `ℓ²` norm of the 'long' vector of its
  stacked columns (`vec A`, p. 731).
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, §12.3, p. 729: vector addition and scalar multiplication are componentwise,
`zᵢ = yᵢ + b xᵢ`. -/
theorem vec_axpy {n : ℕ} (y x : Fin n → ℝ) (b : ℝ) (i : Fin n) : (y + b • x) i = y i + b * x i :=
  rfl

/-- **(12.3)** (HM, p. 729): a norm satisfies (1) `‖x‖ ≥ 0` with `‖x‖ = 0` iff `x = 0`,
(2) `‖ax‖ = |a|‖x‖`, (3) the triangle inequality. -/
theorem eq_12_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (a : ℝ) :
    (0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧ ‖a • x‖ = |a| * ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨⟨norm_nonneg x, norm_eq_zero⟩, by rw [norm_smul, Real.norm_eq_abs], norm_add_le x y⟩

/-- HM, p. 730: the `ℓ∞` (sup) norm `‖x‖∞ = max_{1≤i≤n} |xᵢ|`, Mathlib's norm on `ℝⁿ`: it bounds
every `|xᵢ|` and equals one of them. -/
theorem norm_sup_eq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∀ i, |x i| ≤ ‖x‖) ∧ ∃ i, ‖x‖ = |x i| := by
  refine ⟨fun i => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i, ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact hi j (Finset.mem_univ j)
  · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i

/-- HM, p. 730: the `ℓ²` (Euclidean) norm `‖x‖₂ = (Σᵢ xᵢ²)^{1/2}`. -/
theorem norm_two_eq {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp

/-- HM, §12.5, p. 730: vectors `x₁, …, xₙ` are linearly independent iff `0 = Σ aᵢxᵢ` has only
the solution `a = 0`. -/
theorem linIndep_iff_book {n m : ℕ} (v : Fin n → Fin m → ℝ) :
    LinearIndependent ℝ v ↔ ∀ a : Fin n → ℝ, ∑ i, a i • v i = 0 → ∀ i, a i = 0 :=
  Fintype.linearIndependent_iff

/-- HM, §12.5, p. 730: `n` linearly independent vectors `v₁, …, vₙ` of `ℝⁿ` form a basis: every
`x` is a linear combination `x = Σ aᵢvᵢ`, with unique coefficients. -/
theorem basis_representation {n : ℕ} (v : Fin n → Fin n → ℝ) (hv : LinearIndependent ℝ v)
    (x : Fin n → ℝ) : ∃! a : Fin n → ℝ, x = ∑ i, a i • v i := by
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ (Fin n → ℝ) := by simp
  set b := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  refine ⟨fun i => b.repr x i, ?_, ?_⟩
  · have h := b.sum_repr x
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] at h
    exact h.symm
  · intro a ha
    funext i
    have h1 : x = ∑ i, (b.repr x i) • v i := by
      have h := b.sum_repr x
      simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank'] at h
      exact h.symm
    have h2 : ∑ i, (a i - b.repr x i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← ha, ← h1, sub_self]
    have := Fintype.linearIndependent_iff.1 hv _ h2 i
    linarith

/-- HM, p. 731: the `ℓ²` norm of a matrix, `‖A‖ = (Σⱼ Σᵢ aᵢⱼ²)^{1/2}`, is the `ℓ²` norm of the
'long' vector `vec A` of its stacked columns. -/
theorem matrix_norm_two_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ‖WithLp.toLp 2 (vec A)‖ = Real.sqrt (∑ j, ∑ i, A i j ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  rfl

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Linear and quadratic forms

HM, §12.7, pp. 735–736. On `ℝⁿ` (the type `Fin n → ℝ`), the gradient `∇f(x)` of a
differentiable `f` is the vector `g` with `Df(x)h = g′h`; `gradCLM g` is the functional
`h ↦ g′h`.

* `eq_12_22`, `eq_12_23`, `eq_12_24`: the linear form `z(x) = a′x = x′a` has gradient `a`.
* `eq_12_25a`, `eq_12_25b`: `∂(u′Bx)/∂x = B′u` and `∂(u′Bx)/∂u = Bx`.
* `eq_12_26_expand`: `q(x) = x′Ax = Σᵢ Σⱼ aᵢⱼ xᵢ xⱼ = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j ≠ i} aᵢⱼ xᵢ xⱼ`,
  `eq_12_26_upper`: `= Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j > i} (aᵢⱼ + aⱼᵢ) xᵢ xⱼ`.
* `qf_symmetrise`: `Ã = (A + A′)/2` is symmetric and represents the same quadratic form.
* `eq_12_27`: `∇q(x) = (A + A′)x = 2Ãx`.
* The definitions of (semi)definiteness, `IsPSDQ`, `IsPDQ`, `IsNSDQ`, `IsNDQ` (for any square
  `A`, as in the book); `qf_pd_iff_posDef`: for symmetric `A` they agree with Mathlib's
  `Matrix.PosDef`.
* `btb_psd`: `B′B` is positive semidefinite; `btb_pd_iff`: it is positive definite iff
  `Bx = 0 ⇒ x = 0`, iff `rank B = n`.

**Correction.** The book says that `A := B′B` "is clearly positive definite". It is only
positive semidefinite: `B = 0` gives `x′B′Bx = 0` for all `x` (`btb_pd_printed_false`).
-/

namespace HM.LinearAlgebra

open Matrix

/-- The functional `h ↦ g′h` on `ℝⁿ`: `g` is the gradient of a map whose derivative is this. -/
noncomputable def gradCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, g i • ContinuousLinearMap.proj i

theorem gradCLM_apply {n : ℕ} (g h : Fin n → ℝ) : gradCLM g h = g ⬝ᵥ h := by
  simp [gradCLM, dotProduct]

/-- **(12.22)** (HM, p. 735): the linear form `z(x) = a′x = Σᵢ aᵢxᵢ`. -/
theorem eq_12_22 {n : ℕ} (a x : Fin n → ℝ) : a ⬝ᵥ x = ∑ i, a i * x i := rfl

/-- **(12.23)** (HM, p. 735): `∇(a′x) = a`. -/
theorem eq_12_23 {n : ℕ} (a x : Fin n → ℝ) : HasFDerivAt (fun x => a ⬝ᵥ x) (gradCLM a) x := by
  have h : (fun x => a ⬝ᵥ x) = fun x => gradCLM a x := funext fun x => (gradCLM_apply a x).symm
  rw [h]
  exact (gradCLM a).hasFDerivAt

/-- **(12.24)** (HM, p. 736): `∂(x′a)/∂x = a`. -/
theorem eq_12_24 {n : ℕ} (a x : Fin n → ℝ) : HasFDerivAt (fun x => x ⬝ᵥ a) (gradCLM a) x := by
  have h : (fun x => x ⬝ᵥ a) = fun x => a ⬝ᵥ x := funext fun x => dotProduct_comm x a
  rw [h]
  exact eq_12_23 a x

/-- **(12.25a)** (HM, p. 736): `∂(u′Bx)/∂x = (u′B)′ = B′u`, for `u ∈ ℝᵐ`, `B ∈ ℝ^{m×n}`. -/
theorem eq_12_25a {m n : ℕ} (u : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => u ⬝ᵥ (B *ᵥ x)) (gradCLM (Bᵀ *ᵥ u)) x := by
  have h : (fun x => u ⬝ᵥ (B *ᵥ x)) = fun x => (Bᵀ *ᵥ u) ⬝ᵥ x := by
    funext x
    rw [dotProduct_mulVec, mulVec_transpose]
  rw [h]
  exact eq_12_23 _ x

/-- **(12.25b)** (HM, p. 736): `∂(u′Bx)/∂u = Bx`. -/
theorem eq_12_25b {m n : ℕ} (u : Fin m → ℝ) (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun u => u ⬝ᵥ (B *ᵥ x)) (gradCLM (B *ᵥ x)) u :=
  eq_12_24 (B *ᵥ x) u

/-- **(12.26)** (HM, p. 736): the quadratic form `q(x) = x′Ax` written as
`Σᵢ Σⱼ aᵢⱼxᵢxⱼ = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j ≠ i} aᵢⱼxᵢxⱼ`. -/
theorem eq_12_26_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j ∧
      x ⬝ᵥ (A *ᵥ x) = ∑ i, A i i * x i ^ 2 +
        ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), A i j * x i * x j := by
  have h1 : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨h1, ?_⟩
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j = i)]
  simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
  ring

/-- **(12.26)** (HM, p. 736), last form: `q(x) = Σᵢ aᵢᵢxᵢ² + Σᵢ Σ_{j > i} (aᵢⱼ + aⱼᵢ)xᵢxⱼ`. -/
theorem eq_12_26_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, A i i * x i ^ 2 +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (A i j + A j i) * x i * x j := by
  rw [(eq_12_26_expand A x).2]
  congr 1
  have hsplit : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), A i j * x i * x j =
      ∑ j ∈ Finset.univ.filter (fun j => i < j), A i j * x i * x j +
        ∑ j ∈ Finset.univ.filter (fun j => j < i), A i j * x i * x j := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
  simp only [hsplit, Finset.sum_add_distrib, add_mul]
  congr 1
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.univ.filter fun i => j < i)]
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro i j
    simp

/-- HM, p. 736: the symmetrised matrix `Ã = (A + A′)/2` is symmetric and represents the same
quadratic form, `x′Ax = x′Ãx`. -/
theorem qf_symmetrise {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (A + Aᵀ))ᵀ = (1 / 2 : ℝ) • (A + Aᵀ) ∧
      ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
  refine ⟨by rw [transpose_smul, transpose_add, transpose_transpose, add_comm], fun x => ?_⟩
  have h : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h, smul_eq_mul]
  ring

/-- **(12.27)** (HM, p. 736): `∇(x′Ax) = (A + A′)x = 2Ãx`. -/
theorem eq_12_27 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => x ⬝ᵥ (A *ᵥ x)) (gradCLM ((A + Aᵀ) *ᵥ x)) x ∧
      (A + Aᵀ) *ᵥ x = (2 : ℝ) • (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ x) := by
  refine ⟨?_, by rw [smul_mulVec, smul_smul]; norm_num⟩
  have hf : (fun x => x ⬝ᵥ (A *ᵥ x)) = fun x => ∑ i, ∑ j, A i j * (x i * x j) := by
    funext x
    rw [(eq_12_26_expand A x).1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hf]
  have hd : HasFDerivAt (fun x : Fin n → ℝ => ∑ i, ∑ j, A i j * (x i * x j))
      (∑ i, ∑ j, A i j • (x i • (ContinuousLinearMap.proj j : (Fin n → ℝ) →L[ℝ] ℝ) +
        x j • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) x := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact ((hasFDerivAt_apply i x).mul (hasFDerivAt_apply j x)).const_mul (A i j)
  convert hd using 1
  ext h
  simp only [gradCLM_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, add_mulVec, Pi.add_apply, mulVec,
    transpose_apply]
  simp only [add_mul, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- HM, p. 736: `A` is positive semidefinite, `x′Ax ≥ 0` for all `x`. -/
def IsPSDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- HM, p. 736: `A` is positive definite, `x′Ax > 0` for all `x ≠ 0`. -/
def IsPDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

/-- HM, p. 736: `A` is negative semidefinite, `x′Ax ≤ 0` for all `x`. -/
def IsNSDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ 0

/-- HM, p. 736: `A` is negative definite, `x′Ax < 0` for all `x ≠ 0`. -/
def IsNDQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ x, x ≠ 0 → x ⬝ᵥ (A *ᵥ x) < 0

/-- HM, p. 736: `A` is negative (semi)definite iff `−A` is positive (semi)definite. -/
theorem qf_neg_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsNSDQ A ↔ IsPSDQ (-A)) ∧ (IsNDQ A ↔ IsPDQ (-A)) := by
  simp only [IsNSDQ, IsPSDQ, IsNDQ, IsPDQ, neg_mulVec, dotProduct_neg, neg_nonneg, neg_pos]
  exact ⟨trivial, trivial⟩

/-- For symmetric `A`, the book's positive (semi)definiteness is Mathlib's. -/
theorem qf_pd_iff_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    (IsPDQ A ↔ A.PosDef) ∧ (IsPSDQ A ↔ A.PosSemidef) := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [posDef_iff_dotProduct_mulVec, posSemidef_iff_dotProduct_mulVec]
  simp only [IsPDQ, IsPSDQ, star_trivial]
  exact ⟨⟨fun h => ⟨hH, h⟩, fun h => h.2⟩, ⟨fun h => ⟨hH, h⟩, fun h => h.2⟩⟩

/-- HM, p. 736: `x′B′Bx = v′v = Σᵢ vᵢ² ≥ 0` with `v = Bx`, so `B′B` is positive semidefinite. -/
theorem btb_psd {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x, x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x)) ∧ IsPSDQ (Bᵀ * B) := by
  have h : ∀ x, x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := fun x => by
    rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  exact ⟨h, fun x => by rw [h]; exact dotProduct_self_star_nonneg _⟩

/-- HM, p. 736, corrected: `B′B` is positive definite iff `Bx = 0` only for `x = 0`, i.e. iff
`B` has full column rank `n`. -/
theorem btb_pd_iff {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (IsPDQ (Bᵀ * B) ↔ ∀ x, B *ᵥ x = 0 → x = 0) ∧
      ((∀ x, B *ᵥ x = 0 → x = 0) ↔ B.rank = n) := by
  refine ⟨⟨fun h x hx => ?_, fun h x hx => ?_⟩, ?_⟩
  · by_contra hx0
    have := h x hx0
    rw [(btb_psd B).1, hx, dotProduct_zero] at this
    exact lt_irrefl 0 this
  · rw [(btb_psd B).1]
    have hB : B *ᵥ x ≠ 0 := fun h0 => hx (h x h0)
    exact dotProduct_star_self_pos_iff.2 hB
  · rw [← ker_mulVecLin_eq_bot_iff, LinearMap.ker_eq_bot]
    change Function.Injective B.mulVec ↔ _
    rw [mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_cols,
      Fintype.card_fin, Set.finrank, eq_comm]

/-- HM, p. 736, as printed, is false: `B′B` need not be positive definite (`B = 0`). -/
theorem btb_pd_printed_false {m n : ℕ} :
    ¬ IsPDQ ((0 : Matrix (Fin m) (Fin (n + 1)) ℝ)ᵀ * (0 : Matrix (Fin m) (Fin (n + 1)) ℝ)) := by
  intro h
  have := h (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) (by simp)
  simp at this

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Eigenvalues and eigenvectors

HM, §12.8, pp. 737–738, for a complex square matrix `A` (a real matrix enters through
`A.map (↑)`).

* `eq_12_28`: `Av = λv ⇔ (A − λI)v = 0`; `left_eigvec_iff`: a left eigenvector `v′A = λv′` is a
  right eigenvector of `A′`.
* `eig_iff_det`: (12.28) has a solution `v ≠ 0` iff `|A − λI| = 0`; `eig_det_eq_charpoly`:
  `|A − λI| = (−1)ⁿ p_A(λ)` for the characteristic polynomial `p_A` of degree `n`
  (`eig_charpoly_degree`); `eig_exists`: by the Fundamental Theorem of Algebra an eigenvalue exists;
  `eig_card_roots`: counted with multiplicity there are exactly `n` roots (footnote 7).
* `eig_smul`: nonzero multiples of eigenvectors are eigenvectors; `eig_normalize`: they can be
  normalised to unit length.
* `eig_unitary_norm`: every eigenvalue of a unitary matrix has `|λ| = 1`.
* `eq_12_29a`, `eq_12_29b`: `Σλᵢ = tr A` and `Πλᵢ = |A|`, the roots counted with multiplicity.
* `IsGenEigvec`: `v` is a generalised eigenvector of rank `m`; `genEigvec_rank_one`: rank one
  means eigenvector; `genEigvec_mem`: generalised eigenvectors lie in the generalised eigenspace,
  and `genEigenspaces_span`: these span `ℂⁿ`.
* `stableE`, `centerE`, `unstableE`: the stable, centre and unstable eigenspaces `Eˢ`, `Eᶜ`, `Eᵘ`
  (eigenvalues inside, on and outside the unit circle); `eigenspace_partition`:
  `ℂⁿ = Eˢ ⊕ Eᶜ ⊕ Eᵘ`; `eig_subspace_invariant`: each is `A`-invariant;
  `stableE_tendsto_iff` and `stableE_finrank` (from Miao): `Aᵗv → 0` exactly on `Eˢ`, whose
  dimension is the number of roots inside the unit circle.
-/

namespace HM.LinearAlgebra

open Matrix Polynomial Filter Topology

/-- **(12.28)** (HM, p. 737): `Av = λv ⇔ (A − λI)v = 0`. -/
theorem eq_12_28 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    A *ᵥ v = lam • v ↔ (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = 0 := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- HM, p. 737: a left eigenvector, `v′A = λv′`, is a right eigenvector of `A′`. -/
theorem left_eigvec_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    v ᵥ* A = lam • v ↔ Aᵀ *ᵥ v = lam • v := by
  rw [mulVec_transpose]

/-- HM, p. 737: (12.28) has a nontrivial solution iff `|A − λI| = 0`. -/
theorem eig_iff_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (∃ v ≠ 0, A *ᵥ v = lam • v) ↔ (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp only [eq_12_28]

/-- HM, p. 737: `|A − λI| = (−1)ⁿ p_A(λ)`, a polynomial in `λ`. -/
theorem eig_det_eq_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).det = (-1) ^ n * A.charpoly.eval lam := by
  rw [eval_charpoly]
  have h : A - lam • (1 : Matrix (Fin n) (Fin n) ℂ) = (-1 : ℂ) • (scalar (Fin n) lam - A) := by
    simp only [scalar_apply, neg_smul, one_smul, neg_sub]
    rw [smul_one_eq_diagonal]
  rw [h, det_smul, Fintype.card_fin]

/-- HM, p. 737: the characteristic polynomial has degree `n`. -/
theorem eig_charpoly_degree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.natDegree = n := by
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- HM, p. 737: by the Fundamental Theorem of Algebra, `|A − λI| = 0` has a root, so `A` has an
eigenvalue (`n ≥ 1`). -/
theorem eig_exists {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∃ lam : ℂ, ∃ v ≠ 0, A *ᵥ v = lam • v := by
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root A.charpoly
    (by rw [degree_eq_natDegree (charpoly_monic A).ne_zero, eig_charpoly_degree]
        exact_mod_cast Nat.succ_ne_zero n)
  refine ⟨lam, (eig_iff_det A lam).2 ?_⟩
  rw [eig_det_eq_charpoly, hlam.eq_zero, mul_zero]

/-- HM, p. 737 and footnote 7: counted with multiplicity, `|A − λI| = 0` has exactly `n` roots,
and every root is an eigenvalue. -/
theorem eig_card_roots {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly.roots.card = n ∧ ∀ lam ∈ A.charpoly.roots, ∃ v ≠ 0, A *ᵥ v = lam • v := by
  refine ⟨by rw [IsAlgClosed.card_roots_eq_natDegree, eig_charpoly_degree], fun lam hlam => ?_⟩
  refine (eig_iff_det A lam).2 ?_
  rw [eig_det_eq_charpoly, ((mem_roots (charpoly_monic A).ne_zero).1 hlam).eq_zero, mul_zero]

/-- HM, p. 737: if `v` solves (12.28), so does `cv`. -/
theorem eig_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam c : ℂ) {v : Fin n → ℂ}
    (hv : A *ᵥ v = lam • v) : A *ᵥ (c • v) = lam • (c • v) := by
  rw [mulVec_smul, hv, smul_comm]

/-- HM, p. 737: an eigenvector can be normalised to unit length. -/
theorem eig_normalize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) {v : Fin n → ℂ}
    (hv : A *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    ∃ w : Fin n → ℂ, A *ᵥ w = lam • w ∧ ‖WithLp.toLp 2 w‖ = 1 := by
  have hn : ‖WithLp.toLp 2 v‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h => hv0 (congrArg WithLp.ofLp h)
  refine ⟨((‖WithLp.toLp 2 v‖⁻¹ : ℝ) : ℂ) • v, eig_smul A lam _ hv, ?_⟩
  rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_cancel₀ hn]

open ComplexOrder in
/-- HM, p. 737: all eigenvalues of a unitary matrix (`AᴴA = I`) have absolute value one. -/
theorem eig_unitary_norm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ * A = 1) {lam : ℂ}
    {v : Fin n → ℂ} (hv0 : v ≠ 0) (hv : A *ᵥ v = lam • v) : ‖lam‖ = 1 := by
  have h1 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hA, vecMul_one]
  rw [hv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at h1
  have hvv : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.1 h)
  have h2 : star lam * lam = 1 := by
    have := h1
    rw [smul_eq_mul] at this
    have h3 : (star lam * lam - 1) * (star v ⬝ᵥ v) = 0 := by rw [sub_mul, this, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hvv)
  have h4 : (‖lam‖ : ℂ) ^ 2 = 1 := by
    rw [← Complex.conj_mul', ← h2]
    rfl
  have h5 : ‖lam‖ ^ 2 = 1 := by exact_mod_cast h4
  nlinarith [norm_nonneg lam, sq_nonneg (‖lam‖ - 1)]

/-- **(12.29a)** (HM, p. 737): the sum of the eigenvalues (with multiplicity) is `tr A`. -/
theorem eq_12_29a {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.sum = A.trace :=
  (trace_eq_sum_roots_charpoly A).symm

/-- **(12.29b)** (HM, p. 737): the product of the eigenvalues (with multiplicity) is `|A|`. -/
theorem eq_12_29b {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.prod = A.det :=
  (det_eq_prod_roots_charpoly A).symm

/-- HM, p. 737: `v` is a generalised right eigenvector of rank `m ≥ 1` for `λ`:
`(A − λI)ᵐv = 0` but `(A − λI)^{m−1}v ≠ 0`. -/
def IsGenEigvec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (m : ℕ) (v : Fin n → ℂ) :
    Prop :=
  1 ≤ m ∧ ((A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ v = 0 ∧
    ((A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (m - 1)) *ᵥ v ≠ 0

/-- HM, p. 737: (12.28) is the case `m = 1`: a generalised eigenvector of rank one is an
eigenvector. -/
theorem genEigvec_rank_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (v : Fin n → ℂ) :
    IsGenEigvec A lam 1 v ↔ v ≠ 0 ∧ A *ᵥ v = lam • v := by
  simp only [IsGenEigvec, le_refl, pow_one, tsub_self, pow_zero, one_mulVec, true_and, eq_12_28]
  exact And.comm

/-- Matrix powers act as powers of the operator `toLin' A`. -/
theorem eig_toLin'_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (v : Fin n → ℂ) :
    ((toLin' M) ^ k) v = (M ^ k) *ᵥ v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, toLin'_apply, mulVec_mulVec, ← pow_succ]

/-- HM, p. 738: a generalised eigenvector lies in the generalised eigenspace of `λ`. -/
theorem genEigvec_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (m : ℕ)
    (v : Fin n → ℂ) (hv : IsGenEigvec A lam m v) :
    v ∈ Module.End.maxGenEigenspace (toLin' A) lam := by
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨m, ?_⟩
  have h : toLin' A - lam • (1 : Module.End ℂ (Fin n → ℂ)) =
      toLin' (A - lam • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    rw [map_sub, map_smul, toLin'_one]
    rfl
  rw [h, eig_toLin'_pow]
  exact hv.2.1

/-- HM, p. 738: the generalised eigenvectors span `ℂⁿ`. -/
theorem genEigenspaces_span {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ⨆ lam, Module.End.maxGenEigenspace (toLin' A) lam = ⊤ :=
  Module.End.iSup_maxGenEigenspace_eq_top _

/-- HM, p. 738: the stable eigenspace `Eˢ`, spanned by the generalised eigenvectors of the
eigenvalues with modulus less than one. -/
noncomputable def stableE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | ‖μ‖ < 1}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the centre eigenspace `Eᶜ` (modulus equal to one). -/
noncomputable def centerE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | ‖μ‖ = 1}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the unstable eigenspace `Eᵘ` (modulus greater than one). -/
noncomputable def unstableE {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ ∈ {μ : ℂ | 1 < ‖μ‖}, Module.End.maxGenEigenspace (toLin' A) μ

/-- HM, p. 738: the eigenspace is partitioned into the stable, centre and unstable subspaces:
`ℂⁿ = Eˢ ⊕ Eᶜ ⊕ Eᵘ`. -/
theorem eigenspace_partition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    stableE A ⊔ centerE A ⊔ unstableE A = ⊤ ∧ Disjoint (stableE A) (centerE A ⊔ unstableE A) ∧
      Disjoint (centerE A) (unstableE A) := by
  set f : Module.End ℂ (Fin n → ℂ) := toLin' A
  have hind := Module.End.independent_maxGenEigenspace f
  refine ⟨?_, ?_, ?_⟩
  · refine eq_top_iff.2 ((Module.End.iSup_maxGenEigenspace_eq_top f).symm.le.trans
      (iSup_le fun μ => ?_))
    rcases lt_trichotomy ‖μ‖ 1 with h | h | h
    · exact le_sup_of_le_left (le_sup_of_le_left
        (le_biSup (fun μ => Module.End.maxGenEigenspace f μ) (show μ ∈ {μ : ℂ | ‖μ‖ < 1} from h)))
    · exact le_sup_of_le_left (le_sup_of_le_right
        (le_biSup (fun μ => Module.End.maxGenEigenspace f μ) (show μ ∈ {μ : ℂ | ‖μ‖ = 1} from h)))
    · exact le_sup_of_le_right (le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
        (show μ ∈ {μ : ℂ | 1 < ‖μ‖} from h))
  · have hle : centerE A ⊔ unstableE A ≤
        ⨆ μ ∈ {μ : ℂ | 1 ≤ ‖μ‖}, Module.End.maxGenEigenspace f μ :=
      sup_le (iSup₂_le fun μ hμ => le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
          (show μ ∈ {μ : ℂ | 1 ≤ ‖μ‖} from (Set.mem_ofPred.1 hμ).ge))
        (iSup₂_le fun μ hμ => le_biSup (fun μ => Module.End.maxGenEigenspace f μ)
          (show μ ∈ {μ : ℂ | 1 ≤ ‖μ‖} from (Set.mem_ofPred.1 hμ).le))
    refine Disjoint.mono_right hle (hind.disjoint_biSup_biSup ?_)
    exact Set.disjoint_left.2 fun μ h1 h2 => by
      simp only [Set.mem_ofPred] at h1 h2; linarith
  · exact hind.disjoint_biSup_biSup (Set.disjoint_left.2 fun μ h1 h2 => by
      simp only [Set.mem_ofPred] at h1 h2; linarith)

/-- HM, p. 738: a span of generalised eigenspaces, such as `Eˢ`, `Eᶜ` or `Eᵘ`, is mapped into
itself by `A`. -/
theorem eig_subspace_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ)
    {v : Fin n → ℂ} (hv : v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ) :
    A *ᵥ v ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ := by
  have : (⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ) ≤
      (⨆ μ ∈ S, Module.End.maxGenEigenspace (toLin' A) μ).comap (toLin' A) :=
    iSup₂_le fun μ hμ w hw =>
      (le_biSup (fun μ => Module.End.maxGenEigenspace (toLin' A) μ) hμ)
      (Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (toLin' A)) μ hw)
  have h := this hv
  rwa [Submodule.mem_comap, toLin'_apply] at h

/-- HM, p. 738 (with Miao, `tendsto_iff_mem_stable`): `Aᵗv → 0` exactly for `v ∈ Eˢ`. -/
theorem stableE_tendsto_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Tendsto (fun t => (A ^ t) *ᵥ v) atTop (𝓝 0) ↔ v ∈ stableE A := by
  have h := Miao.DifferenceEquations.tendsto_iff_mem_stable (toLin' A) v
  simp only [eig_toLin'_pow] at h
  exact h

/-- HM, p. 738 (with Miao, `finrank_stableSubspace`): `dim Eˢ` is the number of characteristic
roots, with multiplicity, inside the unit circle. -/
theorem stableE_finrank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (stableE A) = (A.charpoly.roots.filter fun μ => ‖μ‖ < 1).card := by
  have h := Miao.DifferenceEquations.finrank_stableSubspace (toLin' A)
  rw [Matrix.charpoly_toLin'] at h
  exact h

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Diagonalisation, matrix roots and the symmetric factorisation

HM, §12.9.1, pp. 738–740.

* `diag_of_distinct`: if `A` has `n` distinct eigenvalues `λ₁, …, λₙ` with eigenvectors
  `v₁, …, vₙ`, then `V = [v₁, …, vₙ]` is invertible and `Λ = V⁻¹AV` is diagonal;
  `diag_exists_of_distinct`: such a `V` exists as soon as the `λᵢ` are distinct roots of
  `|A − λI| = 0`.
* `not_diagonalisable`: "it may not be possible to diagonalise `A`" — if `(A − cI)² = 0` and
  `A ≠ cI` no `V` diagonalises `A`; `jordan_example`: `[[1, 1], [0, 1]]` is such a matrix.
* `real_jordan_block_eig`: the real Jordan block `[[α, −β], [β, α]]` has the eigenvalues
  `α ± iβ`.
* `eq_12_31`: for diagonalisable `A = VΛV⁻¹` with `λᵢ ≥ 0`, `A^{1/r} := VΛ^{1/r}V⁻¹` satisfies
  `(A^{1/r})ʳ = A` for every `r = 1, 2, …` (`r = 2` is the book's `A^{1/2}A^{1/2} = A`).
* `eq_12_32`: a symmetric positive semidefinite `A` is `VΛV′` with `VV′ = V′V = I` and `λᵢ ≥ 0`,
  so `A = PP′` with `P := VΛ^{1/2}`.

**Corrections.** (i) The book calls a matrix with real nonnegative eigenvalues "positive
semidefinite". That is false for nonsymmetric matrices: `[[1, −4], [0, 1]]` has the eigenvalue
`1` twice but `x′Ax = −2` at `x = (1, 1)` (`psd_printed_false`). (ii) The root formula `(12.31)`
silently assumes that `A` is diagonalisable (that the eigenvector matrix `V` exists and is
invertible); the same matrix is not diagonalisable (`psd_example_not_diagonalisable`).

The Jordan canonical form (12.30), the uniqueness and ordering of its blocks, and the real
Jordan form are beyond the text and deferred (not in Mathlib).
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, p. 738: with `n` distinct eigenvalues `λᵢ` and eigenvectors `vᵢ`, the matrix
`V = [v₁, …, vₙ]` (columns `vᵢ`) is invertible and `V⁻¹AV = Λ = diag(λ₁, …, λₙ)`. -/
theorem diag_of_distinct {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (lam : Fin n → K) (hlam : Function.Injective lam) (v : Fin n → Fin n → K)
    (hv0 : ∀ i, v i ≠ 0) (hv : ∀ i, A *ᵥ v i = lam i • v i) :
    (of fun r c => v c r).det ≠ 0 ∧
      (of fun r c => v c r)⁻¹ * A * (of fun r c => v c r) = diagonal lam := by
  set V : Matrix (Fin n) (Fin n) K := of fun r c => v c r
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' (toLin' A) lam hlam v fun i =>
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply]; exact hv i), hv0 i⟩
  have hcol : V.col = v := by funext c r; rfl
  have hV : IsUnit V := linearIndependent_cols_iff_isUnit.1 (by rw [hcol]; exact hli)
  have hdet : V.det ≠ 0 := (isUnit_iff_isUnit_det V).1 hV |>.ne_zero
  refine ⟨hdet, ?_⟩
  have hAV : A * V = V * diagonal lam := by
    ext r c
    rw [mul_diagonal]
    have := congrFun (hv c) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_apply, V, of_apply, this]
    ring
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, nonsing_inv_mul V ((isUnit_iff_isUnit_det V).1 hV),
    Matrix.one_mul]

/-- HM, p. 738: if `λ₁, …, λₙ` are `n` distinct roots of `|A − λI| = 0`, there is an invertible
`V` with `V⁻¹AV = diag(λ₁, …, λₙ)`. -/
theorem diag_exists_of_distinct {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (lam : Fin n → K) (hlam : Function.Injective lam)
    (hroot : ∀ i, (A - lam i • (1 : Matrix (Fin n) (Fin n) K)).det = 0) :
    ∃ V : Matrix (Fin n) (Fin n) K, V.det ≠ 0 ∧ V⁻¹ * A * V = diagonal lam := by
  have hv : ∀ i, ∃ w ≠ 0, A *ᵥ w = lam i • w := fun i => by
    obtain ⟨w, hw, hw0⟩ := exists_mulVec_eq_zero_iff.2 (hroot i)
    refine ⟨w, hw, ?_⟩
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw0
  choose v hv0 hvA using hv
  exact ⟨_, diag_of_distinct A lam hlam v hv0 hvA⟩

/-- HM, p. 738: in general `A` cannot be diagonalised: if `(A − cI)² = 0` but `A ≠ cI`, there
is no invertible `V` with `V⁻¹AV` diagonal. -/
theorem not_diagonalisable {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : K)
    (h2 : (A - c • 1) * (A - c • 1) = 0) (hne : A ≠ c • 1) :
    ¬ ∃ (V : Matrix (Fin n) (Fin n) K) (d : Fin n → K), V.det ≠ 0 ∧ V⁻¹ * A * V = diagonal d := by
  rintro ⟨V, d, hV, hd⟩
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 hV
  have hconj : V⁻¹ * (A - c • 1) * V = diagonal d - c • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      nonsing_inv_mul V hu]
  have hsq : (diagonal d - c • 1) * (diagonal d - c • 1) = 0 := by
    rw [← hconj]
    calc V⁻¹ * (A - c • 1) * V * (V⁻¹ * (A - c • 1) * V)
        = V⁻¹ * (A - c • 1) * (V * V⁻¹) * (A - c • 1) * V := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [mul_nonsing_inv V hu, Matrix.mul_one, Matrix.mul_assoc (V⁻¹), h2]; simp
  have hdi : ∀ i, d i = c := fun i => by
    have := congrFun (congrFun hsq i) i
    rw [smul_one_eq_diagonal, diagonal_sub, diagonal_mul_diagonal, diagonal_apply_eq,
      Matrix.zero_apply] at this
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  apply hne
  have hD : diagonal d = c • (1 : Matrix (Fin n) (Fin n) K) := by
    rw [smul_one_eq_diagonal]; congr 1; funext i; exact hdi i
  have hA : A = V * diagonal d * V⁻¹ := by
    rw [← hd]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv V hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv V hu, Matrix.mul_one]
  rw [hA, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv V hu]

/-- HM, p. 738: the Jordan block `[[1, 1], [0, 1]]` cannot be diagonalised. -/
theorem jordan_example :
    ¬ ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ), V.det ≠ 0 ∧
      V⁻¹ * !![1, 1; 0, 1] * V = diagonal d := by
  refine not_diagonalisable _ 1 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, one_apply]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this

/-- HM, p. 739: the real Jordan block `[[α, −β], [β, α]]` represents the complex pair `α ± iβ`:
both are roots of its characteristic equation. -/
theorem real_jordan_block_eig (α β : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (!![(α : ℂ), -β; β, α] - ((α : ℂ) + s * β * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
      = 0 := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    smul_eq_mul, mul_one, mul_zero, sub_zero,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  ring_nf
  rw [Complex.I_sq, hs2]
  ring

/-- Conjugation commutes with powers: `(VDV⁻¹)ᵏ = VDᵏV⁻¹`. -/
theorem jordan_conj_pow {K : Type*} [Field K] {n : ℕ} (V D : Matrix (Fin n) (Fin n) K)
    (hV : V.det ≠ 0) (k : ℕ) : (V * D * V⁻¹) ^ k = V * D ^ k * V⁻¹ := by
  induction k with
  | zero => simp [mul_nonsing_inv V (isUnit_iff_ne_zero.2 hV)]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc V * D ^ k * V⁻¹ * (V * D * V⁻¹) = V * D ^ k * (V⁻¹ * V) * D * V⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = V * (D ^ k * D) * V⁻¹ := by
          rw [nonsing_inv_mul V (isUnit_iff_ne_zero.2 hV)]; simp only [Matrix.mul_one,
            Matrix.mul_assoc]

/-- **(12.31)** (HM, p. 739): if `A = VΛV⁻¹` is diagonalisable with eigenvalues `λᵢ ≥ 0`, then
`A^{1/r} := VΛ^{1/r}V⁻¹`, `Λ^{1/r} = diag(λᵢ^{1/r})`, is an `r`-th root of `A`:
`(A^{1/r})ʳ = A`, for every `r = 1, 2, …`. -/
theorem eq_12_31 {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (hV : V.det ≠ 0)
    (hlam : ∀ i, 0 ≤ lam i) (hA : A = V * diagonal lam * V⁻¹) (r : ℕ) (hr : r ≠ 0) :
    (V * diagonal (fun i => lam i ^ ((r : ℝ)⁻¹)) * V⁻¹) ^ r = A := by
  rw [jordan_conj_pow V _ hV, diagonal_pow, hA]
  congr 3
  funext i
  exact Real.rpow_inv_natCast_pow (hlam i) hr

/-- HM, p. 739: the case `r = 2`, `A^{1/2}A^{1/2} = VΛ^{1/2}V⁻¹VΛ^{1/2}V⁻¹ = VΛV⁻¹ = A`. -/
theorem eq_12_31_sqrt {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hV : V.det ≠ 0) (hlam : ∀ i, 0 ≤ lam i) (hA : A = V * diagonal lam * V⁻¹) :
    (V * diagonal (fun i => lam i ^ ((2 : ℕ) : ℝ)⁻¹) * V⁻¹) *
      (V * diagonal (fun i => lam i ^ ((2 : ℕ) : ℝ)⁻¹) * V⁻¹) = A := by
  rw [← sq]
  exact eq_12_31 A V lam hV hlam hA 2 two_ne_zero

/-- HM, p. 739, as printed, is false: a matrix whose eigenvalues are all real and nonnegative
need not be positive semidefinite. `A = [[1, −4], [0, 1]]` has `|A − λI| = (1 − λ)²`, so its only
eigenvalue is `1`, yet `x′Ax = −2` at `x = (1, 1)`. -/
theorem psd_printed_false :
    (∀ lam : ℝ, (!![(1 : ℝ), -4; 0, 1] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (1 - lam) ^ 2) ∧ ¬ IsPSDQ !![(1 : ℝ), -4; 0, 1] := by
  refine ⟨fun lam => ?_, fun h => ?_⟩
  · rw [det_fin_two]; simp [one_apply]; ring
  · have := h ![1, 1]
    simp [mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith

/-- HM, p. 739: the matrix `[[1, −4], [0, 1]]` is not diagonalisable either, so (12.31) does not
apply to it. -/
theorem psd_example_not_diagonalisable :
    ¬ ∃ (V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ), V.det ≠ 0 ∧
      V⁻¹ * !![1, -4; 0, 1] * V = diagonal d := by
  refine not_diagonalisable _ 1 ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, one_apply]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this

/-- **(12.32)** (HM, p. 740): a symmetric positive semidefinite `A` is `VΛV′` with `VV′ = V′V = I`
and `λᵢ ≥ 0`, so that `A = PP′` with `P := VΛ^{1/2}`. -/
theorem eq_12_32 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hsym : Aᵀ = A) (hpsd : IsPSDQ A) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), V * Vᵀ = 1 ∧ Vᵀ * V = 1 ∧
      (∀ i, 0 ≤ lam i) ∧ A = V * diagonal lam * Vᵀ ∧
      A = (V * diagonal (fun i => Real.sqrt (lam i))) *
        (V * diagonal (fun i => Real.sqrt (lam i)))ᵀ := by
  have hP : A.PosSemidef := ((qf_pd_iff_posDef A hsym).2).1 hpsd
  have hH : A.IsHermitian := hP.1
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : U * Uᵀ = 1 := by rw [← hstar]; exact Unitary.coe_mul_star_self _
  have h2 : Uᵀ * U = 1 := by rw [← hstar]; exact Unitary.coe_star_mul_self _
  have hspec : A = U * diagonal hH.eigenvalues * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    convert this using 3
    simp
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hP.eigenvalues_nonneg i
  refine ⟨U, hH.eigenvalues, h1, h2, hnn, hspec, ?_⟩
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal, ← Matrix.mul_assoc]
  convert hspec using 3
  congr 1
  funext i
  exact Real.mul_self_sqrt (hnn i)

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The Schur factorisation, with the eigenvalues in any order

HM, §12.9.2, (12.33), p. 740: `A = TST⁻¹` with `T` unitary (`T⁻¹ = Tᴴ`) and `S` upper triangular
with the eigenvalues of `A` on its diagonal, and "it is possible to choose `T` such that the
eigenvalues appear in any desired order along the diagonal of `S`". The book gives no proof and
Mathlib has no Schur form; it is proved here, including the arbitrary order (a beyond-the-text
result in scope: QZ/Schur reordering).

* `schur_charpoly_deflate`: if the first column of `M` is `(λ, 0, …, 0)`, then
  `p_M = (X − λ) p_{M'}` for the trailing block `M'`.
* `schur_any_order`: for every listing `l₁, …, lₙ` of the characteristic roots of `A` (with
  multiplicity, in any order) there is a unitary `U` with `UᴴAU` upper triangular and diagonal
  `l₁, …, lₙ`. Proof: induction on `n`, deflating with a unit eigenvector of `l₁` completed to a
  unitary matrix (Miao's `exists_unitary_col`, `blockOne`, `assemble_upper`).
* `eq_12_33`: the book's form `A = TST⁻¹`, `T⁻¹ = Tᴴ`, any prescribed order.
* `schur_diag_eq_roots`: in every Schur form the diagonal of `S` lists the eigenvalues with
  multiplicity.
-/

namespace HM.LinearAlgebra

open Matrix Polynomial Miao.DifferenceEquations

/-- Laplace expansion of the characteristic matrix along a first column `(λ, 0, …, 0)`:
`p_M = (X − λ) p_{M'}`, `M'` the trailing `n × n` block. -/
theorem schur_charpoly_deflate {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hM : ∀ i : Fin n, M i.succ 0 = 0) :
    M.charpoly = (X - C (M 0 0)) * (M.submatrix Fin.succ Fin.succ).charpoly := by
  rw [charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin n, charmatrix M i.succ 0 = 0 := fun i => by
    rw [charmatrix_apply, diagonal_apply_ne _ (Fin.succ_ne_zero i), hM i]; simp
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, charmatrix_apply_eq, Fin.succAbove_zero]
  congr 2
  ext i j
  simp only [submatrix_apply, charmatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ ((Fin.succ_injective n).ne hij)]

/-- The multiset of values of `l : Fin (n + 1) → ℂ` is `l 0` together with those of `l ∘ succ`. -/
theorem schur_map_univ_succ {n : ℕ} (l : Fin (n + 1) → ℂ) :
    Multiset.map l Finset.univ.val =
      l 0 ::ₘ Multiset.map (fun i : Fin n => l i.succ) Finset.univ.val := by
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ]
  rfl

/-- **Schur factorisation with any order** (HM, (12.33), p. 740): for every listing
`l₁, …, lₙ` of the characteristic roots of `A` with multiplicity, there is a unitary `U` with
`UᴴAU` upper triangular and `(UᴴAU)ᵢᵢ = lᵢ`. -/
theorem schur_any_order :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℂ),
      Multiset.map l Finset.univ.val = A.charpoly.roots →
      ∃ U ∈ unitaryGroup (Fin n) ℂ, (star U * A * U).IsUpperTriangular ∧
        ∀ i, (star U * A * U) i i = l i := by
  intro n
  induction n with
  | zero =>
    intro A l _
    exact ⟨1, one_mem _, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A l hl
    -- an eigenvector for `l 0`
    have hroot : l 0 ∈ A.charpoly.roots := by
      rw [← hl]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val 0)
    obtain ⟨z, hz0, hz⟩ := (eig_card_roots A).2 (l 0) hroot
    obtain ⟨W, hW, r, hr, hzr⟩ := exists_unitary_col (0 : Fin (n + 1)) hz0
    have hWe : W *ᵥ Pi.single 0 1 = r⁻¹ • z := by
      rw [hzr, smul_smul, inv_mul_cancel₀ hr, one_smul]
    set M := star W * A * W with hMdef
    have hWW : star W * W = 1 := mem_unitaryGroup_iff'.1 hW
    have hcol : M *ᵥ Pi.single 0 1 = l 0 • Pi.single (0 : Fin (n + 1)) (1 : ℂ) := by
      rw [hMdef, ← mulVec_mulVec, hWe, mulVec_smul, ← mulVec_mulVec, hz, mulVec_smul,
        smul_comm, ← mulVec_smul, ← hWe, mulVec_mulVec, hWW, one_mulVec]
    have hM0 : ∀ i, M i 0 = l 0 * (Pi.single (0 : Fin (n + 1)) (1 : ℂ) : Fin (n + 1) → ℂ) i :=
      fun i => by
        have := congrFun hcol i
        rw [mulVec_single_one, col_apply] at this
        rw [this, Pi.smul_apply, smul_eq_mul]
    have hMs : ∀ i : Fin n, M i.succ 0 = 0 := fun i => by
      rw [hM0]; simp [Fin.succ_ne_zero]
    have hM00 : M 0 0 = l 0 := by rw [hM0]; simp
    -- the deflated block has the remaining roots
    have hcp : M.charpoly = A.charpoly := by
      rw [hMdef, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
        mul_eq_one_comm.1 hWW, Matrix.mul_one]
    set M' := M.submatrix Fin.succ Fin.succ
    have hdefl := schur_charpoly_deflate M hMs
    have hne : M'.charpoly ≠ 0 := (charpoly_monic M').ne_zero
    have hroots : A.charpoly.roots = l 0 ::ₘ M'.charpoly.roots := by
      rw [← hcp, hdefl, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hne), roots_X_sub_C, hM00]
      rfl
    have hl' : Multiset.map (fun i : Fin n => l i.succ) Finset.univ.val = M'.charpoly.roots := by
      rw [schur_map_univ_succ, hroots] at hl
      exact (Multiset.cons_inj_right _).1 hl
    obtain ⟨Q', hQ', hupper, hdiag⟩ := ih M' (fun i : Fin n => l i.succ) hl'
    -- assemble
    refine ⟨W * blockOne Q', mul_mem hW (blockOne_mem hQ'), ?_⟩
    have heq : star (W * blockOne Q') * A * (W * blockOne Q') =
        blockOne (star Q') * M * blockOne Q' := by
      rw [star_mul, star_blockOne, hMdef]
      simp only [Matrix.mul_assoc]
    rw [heq]
    obtain ⟨h00, -, hss⟩ := assemble_apply (star Q') Q' M hMs
    refine ⟨assemble_upper (star Q') Q' M hMs hupper, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => rw [h00, hM00]
    | succ i => rw [hss, hdiag]

/-- The characteristic roots of `A`, with multiplicity, can be listed in any order: for every
list `L` that is a rearrangement of them there is `l : Fin n → ℂ` reading off `L`. -/
theorem schur_listing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (L : List ℂ)
    (hL : (L : Multiset ℂ) = A.charpoly.roots) :
    ∃ h : L.length = n, Multiset.map (fun i : Fin n => L.get (Fin.cast h.symm i))
      Finset.univ.val = A.charpoly.roots := by
  have hlen : L.length = n := by
    have := congrArg Multiset.card hL
    rw [Multiset.coe_card] at this
    rw [this, (eig_card_roots A).1]
  refine ⟨hlen, ?_⟩
  rw [Fin.univ_val_map, ← hL]
  congr 1
  subst hlen
  exact List.ofFn_get L

/-- **(12.33)** (HM, p. 740): `A = TST⁻¹` with `T` unitary (`T⁻¹ = Tᴴ`) and `S` upper
triangular, the eigenvalues of `A` on the diagonal of `S` in any desired order (any
rearrangement `L` of the characteristic roots). -/
theorem eq_12_33 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (L : List ℂ)
    (hL : (L : Multiset ℂ) = A.charpoly.roots) :
    ∃ (T S : Matrix (Fin n) (Fin n) ℂ) (h : L.length = n), Tᴴ * T = 1 ∧ T⁻¹ = Tᴴ ∧
      A = T * S * T⁻¹ ∧ S.IsUpperTriangular ∧ ∀ i, S i i = L.get (Fin.cast h.symm i) := by
  obtain ⟨h, hmap⟩ := schur_listing A L hL
  obtain ⟨U, hU, hup, hdiag⟩ := schur_any_order n A _ hmap
  have h1 : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h2 : U * star U = 1 := mem_unitaryGroup_iff.1 hU
  have hinv : U⁻¹ = Uᴴ := inv_eq_left_inv h1
  refine ⟨U, star U * A * U, h, h1, hinv, ?_, hup, hdiag⟩
  rw [hinv, ← star_eq_conjTranspose]
  simp only [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [Matrix.mul_assoc, h2, Matrix.mul_one]

/-- HM, p. 740: in any Schur form `S = UᴴAU` (`U` unitary, `S` upper triangular) the diagonal of
`S` lists the eigenvalues of `A` with multiplicity. -/
theorem schur_diag_eq_roots {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (hS : (star U * A * U).IsUpperTriangular) :
    Multiset.map (fun i => (star U * A * U) i i) Finset.univ.val = A.charpoly.roots := by
  have hcp : (star U * A * U).charpoly = A.charpoly := by
    rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
      mul_eq_one_comm.1 (mem_unitaryGroup_iff'.1 hU), Matrix.mul_one]
  rw [← hcp, charpoly_of_isUpperTriangular _ hS, roots_prod _ _ (by
    rw [Finset.prod_ne_zero_iff]; exact fun i _ => X_sub_C_ne_zero _)]
  simp only [roots_X_sub_C]
  rw [Multiset.bind_singleton]

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The QZ (generalised Schur) factorisation, sorted by modulus

HM, §12.9.3, (12.34), pp. 740–741. For the pencil `A − λB` (`A`, `B` complex `n × n`) the
generalised eigenvalues solve `|A − λB| = 0`, and the QZ factorisation is `S = UᴴBV`,
`T = UᴴAV` with `S`, `T` upper triangular and `U`, `V` unitary; the eigenvalues are
`λᵢ = tᵢᵢ/sᵢᵢ` (`sᵢᵢ ≠ 0`), a pair with `sᵢᵢ = 0` is an infinite eigenvalue, and the factors
can be chosen with the eigenvalues in ascending order of modulus.

Existence for a regular pencil and the eigenvalue formula are Miao's Theorem 1.4.4 (in Miao's
convention, `(A, B)` there is `(B, A)` here). Miao proves only a two-block ordering; the full
ascending order is proved here (`qz_sorted`), by the same deflation induction, deflating at
each step with an eigenpair of minimal modulus.

* `qzKey s t ∈ [0, ∞]`: the modulus `|t/s|` of the eigenvalue of a diagonal pair, `∞` when
  `s = 0`; `qzKey_smul`: it depends only on the ratio.
* `qz_min_eigenpair`: a regular pencil has a generalised eigenvector whose eigenvalue has
  minimal modulus among all eigenvalues.
* `qz_sorted`: unitary `Q`, `Z` with `QAZ`, `QBZ` upper triangular and the diagonal pairs in
  ascending order of `qzKey`.
* `eq_12_34`: the book's statement, for a regular pencil (`|A − λB| ≢ 0`).
* `qz_reverse_eigenvalue`, `qz_infinite_eigenvalue`: if `tᵢᵢ ≠ 0`, then `μ = sᵢᵢ/tᵢᵢ` solves
  `|μA − B| = 0`; for `sᵢᵢ = 0` this is `μ = 0`, the infinite eigenvalue `λ`.

**Correction.** The eigenvalue formula needs a regular pencil, which the book does not state:
for `A = B = 0` every `λ` solves `|A − λB| = 0`, but `S = T = 0` has no `sᵢᵢ ≠ 0`
(`qz_singular_pencil`).
-/

namespace HM.LinearAlgebra

open Matrix Miao.DifferenceEquations

/-- The modulus `|t/s| ∈ [0, ∞]` of the generalised eigenvalue `t/s` of a diagonal pair
`(s, t)`; `∞` (an infinite eigenvalue) when `s = 0`. -/
noncomputable def qzKey (s t : ℂ) : WithTop ℝ := if s = 0 then ⊤ else ((‖t‖ / ‖s‖ : ℝ) : WithTop ℝ)

/-- For `s ≠ 0`, `qzKey s t = |t/s|`. -/
theorem qzKey_of_ne {s : ℂ} (hs : s ≠ 0) (t : ℂ) : qzKey s t = ((‖t / s‖ : ℝ) : WithTop ℝ) := by
  simp [qzKey, hs]

/-- `qzKey` depends only on the ratio `t/s`. -/
theorem qzKey_smul {c : ℂ} (hc : c ≠ 0) (s t : ℂ) : qzKey (c * s) (c * t) = qzKey s t := by
  by_cases hs : s = 0
  · simp [qzKey, hs]
  · simp only [qzKey, mul_eq_zero, hc, hs, or_self, ↓reduceIte, norm_mul]
    rw [mul_div_mul_left _ _ (norm_ne_zero_iff.2 hc)]

/-- A regular pencil of size `n + 1` has a generalised eigenvector `z`, `s Bz = t Az` with
`(s, t) ≠ 0`, whose eigenvalue has minimal modulus among all generalised eigenvalues. -/
theorem qz_min_eigenpair {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hreg : IsRegular A B) :
    ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ s • (B *ᵥ z) = t • (A *ᵥ z) ∧
      ∀ σ τ : ℂ, (σ ≠ 0 ∨ τ ≠ 0) → (σ • B - τ • A).det = 0 → qzKey s t ≤ qzKey σ τ := by
  obtain ⟨Q, hQ, Z, hZ, hS, hT, -⟩ :=
    exists_qz_ordered (fun _ _ => True) (fun _ _ _ _ => Iff.rfl) (n + 1) A B hreg
  set S := Q * A * Z
  set T := Q * B * Z
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => qzKey (S i i) (T i i))
    Finset.univ_nonempty
  have hdet : ∀ σ τ : ℂ, (σ • B - τ • A).det = 0 ↔ ∃ j, σ * T j j - τ * S j j = 0 := by
    intro σ τ
    have h := det_conj_lincomb Q Z B A σ τ
    rw [det_upper_lincomb hS hT] at h
    have hp : (∃ j, σ * T j j - τ * S j j = 0) ↔ ∏ j, (σ * T j j - τ * S j j) = 0 := by
      simp [Finset.prod_eq_zero_iff]
    rw [hp, h]
    simp [det_ne_zero_of_unitary hQ, det_ne_zero_of_unitary hZ]
  have hst := diag_ne_zero_of_regular hreg hQ hZ hS hT i₀
  have h0 : (S i₀ i₀ • B - T i₀ i₀ • A).det = 0 := (hdet _ _).2 ⟨i₀, by ring⟩
  obtain ⟨z, hz, hz0⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine ⟨z, hz, S i₀ i₀, T i₀ i₀, hst, ?_, fun σ τ hστ hd => ?_⟩
  · rwa [sub_mulVec, smul_mulVec, smul_mulVec, sub_eq_zero] at hz0
  · obtain ⟨j, hj⟩ := (hdet σ τ).1 hd
    obtain ⟨c, hc, hSj, hTj⟩ := proportional_of_cross hστ
      (diag_ne_zero_of_regular hreg hQ hZ hS hT j) (by linear_combination hj)
    have hSj' : S j j = c * σ := hSj
    have hTj' : T j j = c * τ := hTj
    have := hmin j (Finset.mem_univ j)
    rwa [hSj', hTj', qzKey_smul hc] at this

/-- **Sorted QZ** (beyond the text; HM, p. 741): a regular pencil has unitary `Q`, `Z` with
`QAZ` and `QBZ` upper triangular and the diagonal pairs in ascending order of the modulus of
their eigenvalues (infinite eigenvalues last). -/
theorem qz_sorted :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ), IsRegular A B →
      ∃ Q ∈ unitaryGroup (Fin n) ℂ, ∃ Z ∈ unitaryGroup (Fin n) ℂ,
        (Q * A * Z).IsUpperTriangular ∧ (Q * B * Z).IsUpperTriangular ∧
        ∀ i j : Fin n, i ≤ j →
          qzKey ((Q * A * Z) i i) ((Q * B * Z) i i) ≤
            qzKey ((Q * A * Z) j j) ((Q * B * Z) j j) := by
  intro n
  induction n with
  | zero =>
    intro A B _
    exact ⟨1, one_mem _, 1, one_mem _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A B hreg
    obtain ⟨z, hz, s, t, hst, he, hmin⟩ := qz_min_eigenpair hreg
    obtain ⟨V, hV, W, hW, hMc, hNc, hprop, hnz⟩ := deflate hreg hz hst he
    set M := V * A * W with hMdef
    set N := V * B * W with hNdef
    set A' := M.submatrix Fin.succ Fin.succ
    set B' := N.submatrix Fin.succ Fin.succ
    have hdefl : ∀ a b : ℂ,
        (a • N - b • M).det = (a * N 0 0 - b * M 0 0) * (a • B' - b • A').det := by
      intro a b
      rw [det_of_col_zero _ (fun i => by simp [hMc i, hNc i])]
      rfl
    have hreg' : IsRegular A' B' := by
      obtain ⟨α, hα⟩ := hreg
      refine ⟨α, fun h0 => hα ?_⟩
      have h1 : (α • M - N).det = (α * M 0 0 - N 0 0) * (α • A' - B').det := by
        rw [det_of_col_zero _ (fun i => by simp [hMc i, hNc i])]
        rfl
      have h2 := det_conj_lincomb V W A B α 1
      rw [one_smul, one_smul, ← hMdef, ← hNdef, h1, h0, mul_zero] at h2
      simpa [det_ne_zero_of_unitary hV, det_ne_zero_of_unitary hW] using h2.symm
    obtain ⟨Q', hQ', Z', hZ', hS', hT', hsort'⟩ := ih A' B' hreg'
    have hS := assemble_apply Q' Z' M hMc
    have hT := assemble_apply Q' Z' N hNc
    have hassoc : ∀ X, blockOne Q' * V * X * (W * blockOne Z') =
        blockOne Q' * (V * X * W) * blockOne Z' := fun X => by simp only [Matrix.mul_assoc]
    refine ⟨blockOne Q' * V, mul_mem (blockOne_mem hQ') hV, W * blockOne Z',
      mul_mem hW (blockOne_mem hZ'), ?_⟩
    rw [hassoc A, hassoc B, ← hMdef, ← hNdef]
    refine ⟨assemble_upper Q' Z' M hMc hS', assemble_upper Q' Z' N hNc hT', ?_⟩
    -- the leading pair has the minimal modulus
    obtain ⟨c, hc, hM0, hN0⟩ := proportional_of_cross hst hnz hprop
    have hlead : ∀ i : Fin n,
        qzKey (M 0 0) (N 0 0) ≤ qzKey ((Q' * A' * Z') i i) ((Q' * B' * Z') i i) := by
      intro i
      rw [hM0, hN0, qzKey_smul hc]
      set σ := (Q' * A' * Z') i i with hσ
      set τ := (Q' * B' * Z') i i with hτ
      have hne : σ ≠ 0 ∨ τ ≠ 0 := diag_ne_zero_of_regular hreg' hQ' hZ' hS' hT' i
      have hdet' : (σ • B' - τ • A').det = 0 := by
        have h1 := det_conj_lincomb Q' Z' B' A' σ τ
        rw [det_upper_lincomb hS' hT',
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hσ, ← hτ]; ring)] at h1
        simpa [det_ne_zero_of_unitary hQ', det_ne_zero_of_unitary hZ'] using h1.symm
      have hdetMN : (σ • N - τ • M).det = 0 := by rw [hdefl, hdet', mul_zero]
      have hdetAB : (σ • B - τ • A).det = 0 := by
        have h1 := det_conj_lincomb V W B A σ τ
        rw [← hMdef, ← hNdef, hdetMN] at h1
        simpa [det_ne_zero_of_unitary hV, det_ne_zero_of_unitary hW] using h1.symm
      exact hmin σ τ hne hdetAB
    intro i j hij
    induction j using Fin.cases with
    | zero =>
      have hi : i = 0 := le_antisymm hij (Fin.zero_le _)
      rw [hi]
    | succ j =>
      rw [hS.2.2, hT.2.2]
      induction i using Fin.cases with
      | zero => rw [hS.1, hT.1]; exact hlead j
      | succ i =>
        rw [hS.2.2, hT.2.2]
        exact hsort' i j (Fin.succ_le_succ_iff.1 hij)

/-- `|αB − A| = (−1)ⁿ|A − αB|`: the pencil `A − λB` is regular in the book's sense iff `(B, A)`
is regular in Miao's. -/
theorem qz_regular_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ lam : ℂ, (A - lam • B).det ≠ 0) ↔ IsRegular B A := by
  have h : ∀ lam : ℂ, (lam • B - A).det = (-1) ^ n * (A - lam • B).det := fun lam => by
    rw [← neg_sub, ← neg_one_smul ℂ (A - lam • B), det_smul, Fintype.card_fin]
  have hpow : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · rintro ⟨lam, hlam⟩
    exact ⟨lam, by rw [h]; exact mul_ne_zero hpow hlam⟩
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, fun h0 => hlam ?_⟩
    rw [h, h0, mul_zero]

/-- **(12.34)** (HM, p. 740), for a regular pencil `A − λB`: there are unitary `U`, `V`
(`UᴴU = VᴴV = I`) such that `S = UᴴBV` and `T = UᴴAV` are upper triangular, `sᵢᵢ`, `tᵢᵢ` are
never both zero, the solutions of `|A − λB| = 0` are exactly `λᵢ = tᵢᵢ/sᵢᵢ` (`sᵢᵢ ≠ 0`), and the
`λᵢ` appear in ascending order of modulus (infinite eigenvalues, `sᵢᵢ = 0`, last). -/
theorem eq_12_34 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hreg : ∃ lam : ℂ, (A - lam • B).det ≠ 0) :
    ∃ U V : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      (Uᴴ * B * V).IsUpperTriangular ∧ (Uᴴ * A * V).IsUpperTriangular ∧
      (∀ i, (Uᴴ * B * V) i i ≠ 0 ∨ (Uᴴ * A * V) i i ≠ 0) ∧
      {lam : ℂ | (A - lam • B).det = 0} =
        {lam | ∃ i, (Uᴴ * B * V) i i ≠ 0 ∧ lam = (Uᴴ * A * V) i i / (Uᴴ * B * V) i i} ∧
      ∀ i j, i ≤ j → qzKey ((Uᴴ * B * V) i i) ((Uᴴ * A * V) i i) ≤
        qzKey ((Uᴴ * B * V) j j) ((Uᴴ * A * V) j j) := by
  have hr := (qz_regular_iff A B).1 hreg
  obtain ⟨Q, hQ, Z, hZ, hS, hT, hsort⟩ := qz_sorted n B A hr
  have hUH : (star Q)ᴴ = Q := by rw [← star_eq_conjTranspose, star_star]
  refine ⟨star Q, Z, ?_, ?_, ?_⟩
  · rw [hUH]; exact mem_unitaryGroup_iff.1 hQ
  · rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hZ
  rw [hUH]
  refine ⟨hS, hT, diag_ne_zero_of_regular hr hQ hZ hS hT, ?_, hsort⟩
  rw [← genEigenvalues_eq_diag hr hQ hZ hS hT]
  ext lam
  change _ ↔ IsGenEigenvalue B A lam
  rw [isGenEigenvalue_iff_det]
  rfl

/-- HM, pp. 740–741: if `tᵢᵢ ≠ 0`, then `μ = sᵢᵢ/tᵢᵢ` solves `|μA − B| = 0`, for any unitary `U`,
`V` making `S = UᴴBV`, `T = UᴴAV` upper triangular. -/
theorem qz_reverse_eigenvalue {n : ℕ} (A B U V : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hS : (Uᴴ * B * V).IsUpperTriangular) (hT : (Uᴴ * A * V).IsUpperTriangular)
    (i : Fin n) (ht : (Uᴴ * A * V) i i ≠ 0) :
    (((Uᴴ * B * V) i i / (Uᴴ * A * V) i i) • A - B).det = 0 := by
  set μ := (Uᴴ * B * V) i i / (Uᴴ * A * V) i i
  have h := det_conj_lincomb Uᴴ V A B μ 1
  rw [det_upper_lincomb hS hT, Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp only [μ]; field_simp; ring), one_smul] at h
  have hUd : Uᴴ.det ≠ 0 := det_ne_zero_of_left_inverse (mul_eq_one_comm.1 hU)
  have hVd : V.det ≠ 0 := det_ne_zero_of_right_inverse (mul_eq_one_comm.1 hV)
  rcases mul_eq_zero.1 h.symm with h1 | h1
  · exact (mul_eq_zero.1 h1).resolve_left hUd
  · exact absurd h1 hVd

/-- HM, pp. 740–741: if `sᵢᵢ = 0` and `tᵢᵢ ≠ 0`, the eigenvalue `μᵢ = sᵢᵢ/tᵢᵢ = 0` of
`|μA − B| = 0` is defined and equal to zero: `λᵢ` is an 'infinite eigenvalue'. -/
theorem qz_infinite_eigenvalue {n : ℕ} (A B U V : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (hV : Vᴴ * V = 1) (hS : (Uᴴ * B * V).IsUpperTriangular) (hT : (Uᴴ * A * V).IsUpperTriangular)
    (i : Fin n) (hs : (Uᴴ * B * V) i i = 0) (ht : (Uᴴ * A * V) i i ≠ 0) :
    ((0 : ℂ) • A - B).det = 0 := by
  have h := qz_reverse_eigenvalue A B U V hU hV hS hT i ht
  rwa [hs, zero_div] at h

/-- HM, p. 740, as printed, needs a regular pencil: for `A = B = 0` (`1 × 1`), with `U = V = I`
and `S = T = 0` upper triangular, every `λ` solves `|A − λB| = 0` but no `sᵢᵢ ≠ 0` exists. -/
theorem qz_singular_pencil :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 1) ℂ := 0
    let U : Matrix (Fin 1) (Fin 1) ℂ := 1
    let V : Matrix (Fin 1) (Fin 1) ℂ := 1
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (Uᴴ * B * V).IsUpperTriangular ∧
      (Uᴴ * A * V).IsUpperTriangular ∧
      {lam : ℂ | (A - lam • B).det = 0} ≠
        {lam | ∃ i, (Uᴴ * B * V) i i ≠ 0 ∧ lam = (Uᴴ * A * V) i i / (Uᴴ * B * V) i i} := by
  intro A B U V
  refine ⟨by simp [U], by simp [V], fun i j h => by simp [B], fun i j h => by simp [A], ?_⟩
  intro h
  have h0 : (0 : ℂ) ∈ {lam : ℂ | (A - lam • B).det = 0} := by simp [A, B]
  rw [h] at h0
  obtain ⟨i, hi, -⟩ := h0
  exact hi (by simp [B])

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The LU and Cholesky factorisations; forward and back substitution

HM, §12.9.4, (12.35)–(12.37), pp. 741–742, over a field `K`.

* `IsUnitLower L`: `L` lower triangular with unit diagonal, the `L` of (12.36).
* `lu_lead_mul`: the leading `k × k` block of `LU` is the product of the leading blocks.
* `lu_exists`: if all proper leading principal minors of `A` are nonzero, `A = LU` with `L` unit
  lower and `U` upper triangular (induction on `n`, bordering the leading block).
* `eq_12_36`: for nonsingular `A`, `A = LU` exists iff every leading principal minor is nonzero;
  `lu_unique`: the factors are then unique.
* `eq_12_37`: a symmetric positive definite `A` has a unique lower triangular `L` with positive
  diagonal and `LL′ = A` (AKMM's `ch_exists`, `ch_unique`); `cholesky_sign`: without the sign
  condition `L` is not unique (`L` and `−L` for `A = I`).
* `fwdSub`, `fwd_sub_formula`, `fwd_sub_solves`: forward substitution
  `x̃ᵢ = (bᵢ − Σ_{j<i} lᵢⱼx̃ⱼ)/lᵢᵢ` solves `Lx̃ = b` (`fwd_sub_unit`: with a unit diagonal, the
  book's `x̃ᵢ = bᵢ − Σ_{j<i} lᵢⱼx̃ⱼ`); `backSub`, `back_sub_formula`, `back_sub_solves`: back
  substitution `xᵢ = (x̃ᵢ − Σ_{j>i} uᵢⱼxⱼ)/uᵢᵢ` solves `Ux = x̃`.
* `lu_solve`, `cholesky_solve`: the two substitutions solve `Ax = b` (12.35) from `A = LU` or
  `A = LL′`.

**Correction.** The book says that for `A` of full rank "it is possible to factorize `A = LU`"
with `L` unit lower triangular. That is false: `[[0, 1], [1, 0]]` is nonsingular but has no such
factorisation (`lu_printed_false`); it needs a row permutation (`lu_permuted_example`). The
correct condition is `eq_12_36`. The Cholesky factor is unique only with a positive diagonal.
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, p. 741: `L` is lower triangular with ones on the diagonal. -/
def IsUnitLower {K : Type*} [Field K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K) : Prop :=
  L.IsLowerTriangular ∧ ∀ i, L i i = 1

/-- The leading `k × k` principal submatrix. -/
def leadBlock {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin k) (Fin k) K :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- The diagonal of a product of lower triangular matrices. -/
theorem lu_lower_mul_diag {K : Type*} [Field K] {n : ℕ} {L M : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular) (i : Fin n) :
    (L * M) i i = L i i * M i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hM (by simpa using h), mul_zero]
    · rw [hL (by simpa using h), zero_mul]
  · simp

/-- The leading block of `LU` (`L` lower, `U` upper triangular) is the product of the leading
blocks (only the triangularity of `L` is needed). -/
theorem lu_lead_mul {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n) {L U : Matrix (Fin n) (Fin n) K}
    (hL : L.IsLowerTriangular) :
    leadBlock hk (L * U) = leadBlock hk L * leadBlock hk U := by
  ext i j
  simp only [leadBlock, submatrix_apply, mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hk)))]
  · rw [Finset.sum_map]; rfl
  · intro l _ hl
    have hlk : k ≤ l.val := by
      by_contra h
      exact hl (Finset.mem_map.2 ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hil : Fin.castLE hk i < l := by
      rw [Fin.lt_def]; simp only [Fin.val_castLE]; have := i.2; omega
    rw [hL (by simpa using hil), zero_mul]

/-- Upper triangular: the determinant of the leading block is the product of its diagonal. -/
theorem lu_lead_det_upper {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    {U : Matrix (Fin n) (Fin n) K} (hU : U.IsUpperTriangular) :
    (leadBlock hk U).det = ∏ i : Fin k, U (Fin.castLE hk i) (Fin.castLE hk i) := by
  rw [det_of_isUpperTriangular]
  · rfl
  · intro i j hij
    exact hU (show Fin.castLE hk j < Fin.castLE hk i from hij)

/-- Unit lower: the leading block has determinant one. -/
theorem lu_lead_det_lower {K : Type*} [Field K] {n k : ℕ} (hk : k ≤ n)
    {L : Matrix (Fin n) (Fin n) K} (hL : IsUnitLower L) : (leadBlock hk L).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [leadBlock, hL.2]
  · intro i j hij
    exact hL.1 (show Fin.castLE hk i < Fin.castLE hk j from hij)

/-- **LU existence**: if every proper leading principal minor of `A` is nonzero, then `A = LU`
with `L` unit lower and `U` upper triangular. -/
theorem lu_exists {K : Type*} [Field K] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K), (∀ k (hk : k < n), (leadBlock hk.le A).det ≠ 0) →
      ∃ L U : Matrix (Fin n) (Fin n) K, IsUnitLower L ∧ U.IsUpperTriangular ∧ A = L * U := by
  intro n
  induction n with
  | zero =>
    intro A _
    exact ⟨1, 1, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro A hA
    set A' := A.submatrix Fin.castSucc Fin.castSucc with hA'
    have hlead : ∀ k (hk : k ≤ n), leadBlock hk A' = leadBlock (hk.trans n.le_succ) A := by
      intro k hk; rfl
    obtain ⟨L', U', hL', hU', hLU'⟩ := ih A' fun k hk => by
      rw [hlead k hk.le]; exact hA k (by omega)
    have hdetA' : A'.det ≠ 0 := by
      have := hA n (by omega)
      rwa [← hlead n le_rfl] at this
    have hdetL' : L'.det = 1 := by
      have := lu_lead_det_lower le_rfl hL'
      rwa [show leadBlock le_rfl L' = L' from rfl] at this
    have hdetU' : U'.det ≠ 0 := by
      rw [hLU', det_mul, hdetL', one_mul] at hdetA'; exact hdetA'
    have huL : IsUnit L'.det := by rw [hdetL']; exact isUnit_one
    have huU : IsUnit U'.det := isUnit_iff_ne_zero.2 hdetU'
    set b : Fin n → K := fun i => A i.castSucc (Fin.last n)
    set c : Fin n → K := fun j => A (Fin.last n) j.castSucc
    set u : Fin n → K := L'⁻¹ *ᵥ b
    set w : Fin n → K := c ᵥ* U'⁻¹
    set δ : K := A (Fin.last n) (Fin.last n) - w ⬝ᵥ u
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun i j =>
      Fin.lastCases (Fin.lastCases 1 (fun j' => w j') j)
        (fun i' => Fin.lastCases 0 (fun j' => L' i' j') j) i
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) K := of fun i j =>
      Fin.lastCases (Fin.lastCases δ (fun _ => 0) j)
        (fun i' => Fin.lastCases (u i') (fun j' => U' i' j') j) i
    have hLcc : ∀ i j : Fin n, L i.castSucc j.castSucc = L' i j := fun i j => by simp [L]
    have hLcl : ∀ i : Fin n, L i.castSucc (Fin.last n) = 0 := fun i => by simp [L]
    have hLlc : ∀ j : Fin n, L (Fin.last n) j.castSucc = w j := fun j => by simp [L]
    have hLll : L (Fin.last n) (Fin.last n) = 1 := by simp [L]
    have hUcc : ∀ i j : Fin n, U i.castSucc j.castSucc = U' i j := fun i j => by simp [U]
    have hUcl : ∀ i : Fin n, U i.castSucc (Fin.last n) = u i := fun i => by simp [U]
    have hUlc : ∀ j : Fin n, U (Fin.last n) j.castSucc = 0 := fun j => by simp [U]
    have hUll : U (Fin.last n) (Fin.last n) = δ := by simp [U]
    refine ⟨L, U, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      change i < j at hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last j))
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact hLcl i
        | cast j => rw [hLcc]; exact hL'.1 (by simpa using hij)
    · intro i
      induction i using Fin.lastCases with
      | last => exact hLll
      | cast i => rw [hLcc]; exact hL'.2 i
    · intro i j hij
      change j < i at hij
      induction j using Fin.lastCases with
      | last => exact absurd hij (not_lt.2 (Fin.le_last i))
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact hUlc j
        | cast i => rw [hUcc]; exact hU' (by simpa using hij)
    · ext i j
      rw [mul_apply, Fin.sum_univ_castSucc]
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          simp only [hLlc, hUcl, hLll, hUll, δ, one_mul]
          change _ = w ⬝ᵥ u + _
          ring
        | cast j =>
          simp only [hLlc, hUcc, hLll, hUlc, mul_zero, add_zero]
          have h1 : (w ᵥ* U') j = c j := by
            simp only [w, vecMul_vecMul, nonsing_inv_mul U' huU, vecMul_one]
          exact h1.symm
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [hLcc, hUcl, hLcl, zero_mul, add_zero]
          have h1 : (L' *ᵥ u) i = b i := by
            simp only [u, mulVec_mulVec, mul_nonsing_inv L' huL, one_mulVec]
          exact h1.symm
        | cast j =>
          simp only [hLcc, hUcc, hLcl, zero_mul, add_zero]
          have := congrFun (congrFun hLU' i) j
          rw [mul_apply] at this
          rw [← this]
          rfl

/-- **(12.36)** (HM, p. 741), corrected: a nonsingular `A` factors as `A = LU`, `L` unit lower
and `U` upper triangular, iff all its leading principal minors are nonzero. -/
theorem eq_12_36 {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    (∃ L U : Matrix (Fin n) (Fin n) K, IsUnitLower L ∧ U.IsUpperTriangular ∧ A = L * U) ↔
      ∀ k (hk : k ≤ n), (leadBlock hk A).det ≠ 0 := by
  constructor
  · rintro ⟨L, U, hL, hU, rfl⟩ k hk
    rw [lu_lead_mul hk hL.1, det_mul, lu_lead_det_lower hk hL, one_mul,
      lu_lead_det_upper hk hU]
    rw [det_mul, det_of_isLowerTriangular L hL.1, det_of_isUpperTriangular hU] at hA
    simp only [hL.2, Finset.prod_const_one, one_mul] at hA
    rw [Finset.prod_ne_zero_iff] at hA ⊢
    exact fun i _ => hA _ (Finset.mem_univ _)
  · intro h
    exact lu_exists n A fun k hk => h k hk.le

/-- HM, p. 741: for nonsingular `A`, the factors `L` (unit lower) and `U` (upper) are unique. -/
theorem lu_unique {K : Type*} [Field K] {n : ℕ} {A L₁ U₁ L₂ U₂ : Matrix (Fin n) (Fin n) K}
    (hA : A.det ≠ 0) (hL₁ : IsUnitLower L₁) (hU₁ : U₁.IsUpperTriangular) (h₁ : A = L₁ * U₁)
    (hL₂ : IsUnitLower L₂) (hU₂ : U₂.IsUpperTriangular) (h₂ : A = L₂ * U₂) :
    L₁ = L₂ ∧ U₁ = U₂ := by
  have hdL : ∀ L : Matrix (Fin n) (Fin n) K, IsUnitLower L → L.det = 1 := fun L hL => by
    rw [det_of_isLowerTriangular L hL.1]; simp [hL.2]
  have hU₁d : U₁.det ≠ 0 := by rw [h₁, det_mul, hdL L₁ hL₁, one_mul] at hA; exact hA
  have huU₁ : IsUnit U₁.det := isUnit_iff_ne_zero.2 hU₁d
  have huL₂ : IsUnit L₂.det := by rw [hdL L₂ hL₂]; exact isUnit_one
  have : Invertible L₂ := invertibleOfIsUnitDet _ huL₂
  have : Invertible U₁ := invertibleOfIsUnitDet _ huU₁
  set M := L₂⁻¹ * L₁ with hM
  have hMeq : M = U₂ * U₁⁻¹ := by
    rw [hM]
    have : L₁ * U₁ = L₂ * U₂ := h₁.symm.trans h₂
    calc L₂⁻¹ * L₁ = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv U₁ huU₁, Matrix.mul_one]
      _ = U₂ * U₁⁻¹ := by
          rw [this, ← Matrix.mul_assoc, nonsing_inv_mul L₂ huL₂, Matrix.one_mul]
  have hinvL : L₂⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hL₂.1
  have hinvU : U₁⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hU₁
  have hMl : M.IsLowerTriangular := hinvL.mul hL₁.1
  have hMu : M.IsUpperTriangular := by rw [hMeq]; exact hU₂.mul hinvU
  have hdiag : ∀ i, L₂⁻¹ i i = 1 := fun i => by
    have := lu_lower_mul_diag hinvL hL₂.1 i
    rw [nonsing_inv_mul L₂ huL₂, one_apply_eq, hL₂.2, mul_one] at this
    exact this.symm
  have hM1 : M = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hMl (by simpa using h), one_apply_ne h.ne]
    · rw [hM, lu_lower_mul_diag hinvL hL₁.1, hdiag, hL₁.2, mul_one, one_apply_eq]
    · rw [hMu h, one_apply_ne h.ne']
  have hL : L₁ = L₂ := by
    have := congrArg (L₂ * ·) hM1
    simp only [hM, ← Matrix.mul_assoc, mul_nonsing_inv L₂ huL₂, Matrix.one_mul,
      Matrix.mul_one] at this
    exact this
  refine ⟨hL, ?_⟩
  have huL₁ : IsUnit L₁.det := by rw [hdL L₁ hL₁]; exact isUnit_one
  have := h₁.symm.trans h₂
  rw [hL] at this
  have h' := congrArg (L₂⁻¹ * ·) this
  simpa only [← Matrix.mul_assoc, nonsing_inv_mul L₂ huL₂, Matrix.one_mul] using h'

/-- HM, p. 741, as printed, is false: `A = [[0, 1], [1, 0]]` has full rank but no factorisation
`A = LU` with `L` unit lower and `U` upper triangular. -/
theorem lu_printed_false :
    (!![(0 : ℝ), 1; 1, 0]).det ≠ 0 ∧
      ¬ ∃ L U : Matrix (Fin 2) (Fin 2) ℝ, IsUnitLower L ∧ U.IsUpperTriangular ∧
        !![(0 : ℝ), 1; 1, 0] = L * U := by
  refine ⟨by simp [det_fin_two], ?_⟩
  rintro ⟨L, U, hL, hU, h⟩
  have hL01 : L 0 1 = 0 := hL.1 (by decide)
  have hU10 : U 1 0 = 0 := hU (by decide)
  have e00 : (L * U) 0 0 = U 0 0 := by
    rw [mul_apply, Fin.sum_univ_two, hL.2, hL01, zero_mul, one_mul, add_zero]
  have e10 : (L * U) 1 0 = L 1 0 * U 0 0 := by
    rw [mul_apply, Fin.sum_univ_two, hL.2, hU10, mul_zero, add_zero]
  rw [← h] at e00 e10
  have h1 : U 0 0 = 0 := e00.symm.trans rfl
  have h2 : (1 : ℝ) = L 1 0 * U 0 0 := (show (1 : ℝ) = !![(0 : ℝ), 1; 1, 0] 1 0 from rfl).trans e10
  rw [h1, mul_zero] at h2
  exact one_ne_zero h2

/-- HM, p. 741: the counterexample needs a row interchange: `PA = I = I · I` for the
permutation `P` swapping the two rows. -/
theorem lu_permuted_example :
    !![(0 : ℝ), 1; 1, 0] * !![(0 : ℝ), 1; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

/-- **(12.37)** (HM, p. 741): a symmetric positive definite `A` has a Cholesky factor: a lower
triangular `L` with positive diagonal and `LL′ = A`, and it is unique (AKMM, `ch_exists`,
`ch_unique`). -/
theorem eq_12_37 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hsym : Aᵀ = A) (hpd : IsPDQ A) :
    ∃! L : Matrix (Fin n) (Fin n) ℝ, L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = A := by
  have hP : A.PosDef := ((qf_pd_iff_posDef A hsym).1).1 hpd
  obtain ⟨L, hL, hpos, hLL⟩ := AKMM.QuantitativeMethods.ch_exists hP
  refine ⟨L, ⟨hL, hpos, hLL⟩, fun L' ⟨hL', hpos', hLL'⟩ => ?_⟩
  exact AKMM.QuantitativeMethods.ch_unique hL' hL hpos' hpos (hLL'.trans hLL.symm)

/-- HM, p. 741: without the sign condition the lower triangular solution of `LL′ = A` is not
unique: `L = I` and `L = −I` both solve `LL′ = I`. -/
theorem cholesky_sign {n : ℕ} :
    ((-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).IsLowerTriangular ∧
      (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * (-1)ᵀ = 1 ∧
      (-1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ≠ 1 := by
  refine ⟨(blockTriangular_one).neg, by simp, fun h => ?_⟩
  have := congrFun (congrFun h 0) 0
  norm_num at this

/-- HM, p. 741: forward substitution for a lower triangular `L`,
`x̃ᵢ = (bᵢ − Σ_{j<i} lᵢⱼx̃ⱼ)/lᵢᵢ`. -/
noncomputable def fwdSub {K : Type*} [Field K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) (i : Fin n) : K :=
  (b i - ∑ j : Fin n, if _h : j < i then L i j * fwdSub L b j else 0) / L i i
termination_by i.val
decreasing_by assumption

/-- HM, p. 742: back substitution for an upper triangular `U`,
`xᵢ = (x̃ᵢ − Σ_{j>i} uᵢⱼxⱼ)/uᵢᵢ`. -/
noncomputable def backSub {K : Type*} [Field K] {n : ℕ} (U : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (i : Fin n) : K :=
  (c i - ∑ j : Fin n, if _h : i < j then U i j * backSub U c j else 0) / U i i
termination_by n - i.val
decreasing_by have := j.2; have : i.val < j.val := _h; omega

/-- HM, p. 741: the forward substitution formula. -/
theorem fwd_sub_formula {K : Type*} [Field K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
    (b : Fin n → K) (i : Fin n) :
    fwdSub L b i = (b i - ∑ j : Fin n, if j < i then L i j * fwdSub L b j else 0) / L i i := by
  rw [fwdSub]
  simp only [dite_eq_ite]

/-- HM, p. 742: the back substitution formula. -/
theorem back_sub_formula {K : Type*} [Field K] {n : ℕ} (U : Matrix (Fin n) (Fin n) K)
    (c : Fin n → K) (i : Fin n) :
    backSub U c i = (c i - ∑ j : Fin n, if i < j then U i j * backSub U c j else 0) / U i i := by
  rw [backSub]
  simp only [dite_eq_ite]

/-- HM, p. 741: with a unit diagonal (the `L` of (12.36)) forward substitution is the book's
`x̃ᵢ = bᵢ − Σ_{j<i} lᵢⱼx̃ⱼ`, so `x̃₁ = b₁`, `x̃₂ = b₂ − l₂₁x̃₁`, …. -/
theorem fwd_sub_unit {K : Type*} [Field K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
    (hL : IsUnitLower L) (b : Fin n → K) (i : Fin n) :
    fwdSub L b i = b i - ∑ j : Fin n, if j < i then L i j * fwdSub L b j else 0 := by
  rw [fwd_sub_formula, hL.2, div_one]

/-- A row of a triangular system split at the diagonal. -/
theorem lu_row_split {K : Type*} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) (i : Fin n) :
    (M *ᵥ x) i = (∑ j, if j < i then M i j * x j else 0) + M i i * x i +
      ∑ j, if i < j then M i j * x j else 0 := by
  have hpt : ∀ j, M i j * x j = ((if j < i then M i j * x j else 0) +
      (if j = i then M i j * x j else 0)) + (if i < j then M i j * x j else 0) := fun j => by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

/-- HM, p. 741: forward substitution solves `Lx̃ = b` for lower triangular `L` with nonzero
diagonal. -/
theorem fwd_sub_solves {K : Type*} [Field K] {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
    (hL : L.IsLowerTriangular) (hd : ∀ i, L i i ≠ 0) (b : Fin n → K) :
    L *ᵥ fwdSub L b = b := by
  funext i
  rw [lu_row_split]
  have hup : (∑ j, if i < j then L i j * fwdSub L b j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · rw [hL (by simpa using h), zero_mul]
      · rfl
  rw [hup, add_zero, fwd_sub_formula L b i, mul_div_cancel₀ _ (hd i)]
  ring

/-- HM, p. 742: back substitution solves `Ux = x̃` for upper triangular `U` with nonzero
diagonal. -/
theorem back_sub_solves {K : Type*} [Field K] {n : ℕ} (U : Matrix (Fin n) (Fin n) K)
    (hU : U.IsUpperTriangular) (hd : ∀ i, U i i ≠ 0) (c : Fin n → K) :
    U *ᵥ backSub U c = c := by
  funext i
  rw [lu_row_split]
  have hlow : (∑ j, if j < i then U i j * backSub U c j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      split_ifs with h
      · rw [hU h, zero_mul]
      · rfl
  rw [hlow, zero_add, back_sub_formula U c i, mul_div_cancel₀ _ (hd i)]
  ring

/-- HM, (12.35)–(12.36), pp. 741–742: from `A = LU` (`U` with nonzero diagonal), `x̃ := Ux` is
found from `Lx̃ = b` by forward substitution and `x` from `Ux = x̃` by back substitution; the
result solves `Ax = b`. -/
theorem lu_solve {K : Type*} [Field K] {n : ℕ} {A L U : Matrix (Fin n) (Fin n) K}
    (hL : IsUnitLower L) (hU : U.IsUpperTriangular) (hd : ∀ i, U i i ≠ 0) (hA : A = L * U)
    (b : Fin n → K) : A *ᵥ backSub U (fwdSub L b) = b := by
  rw [hA, ← mulVec_mulVec, back_sub_solves U hU hd,
    fwd_sub_solves L hL.1 (fun i => by rw [hL.2]; exact one_ne_zero)]

/-- HM, p. 741: the Cholesky factorisation `A = LL′` solves `Ax = b` the same way. -/
theorem cholesky_solve {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsLowerTriangular)
    (hpos : ∀ i, 0 < L i i) (hA : A = L * Lᵀ) (b : Fin n → ℝ) :
    A *ᵥ backSub Lᵀ (fwdSub L b) = b := by
  have hLt : Lᵀ.IsUpperTriangular := fun i j h => by
    rw [transpose_apply]; exact hL (by simpa using h)
  rw [hA, ← mulVec_mulVec, back_sub_solves Lᵀ hLt (fun i => by
    rw [transpose_apply]; exact (hpos i).ne'), fwd_sub_solves L hL (fun i => (hpos i).ne')]

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The QR factorisation

HM, §12.9.5, (12.38), p. 742.

* `IsUpperTrap R`: `rᵢⱼ = 0` for `j < i`, an upper triangular `n × m` matrix.
* `qr_exists`: every real `A ∈ ℝ^{n×m}` is `A = QR` with `Q` orthogonal (`QᵀQ = I`) and `R`
  upper triangular `n × m` (Gram–Schmidt on the columns, padded with zeros:
  Mathlib's `gramSchmidtOrthonormalBasis`); then also `QᵀA = R`.
* `qr_solve`: for square nonsingular `A`, `Ax = b` iff `Rx = Qᵀb =: c`, and back substitution on
  `Rx = c` gives the solution.
* `eq_12_38`: for `rank A = n ≤ m` there is a permutation `P` of the columns (`AP` has columns
  `a_{σ(1)}, …, a_{σ(m)}`), an orthogonal `Q` and `QᵀAP = [R₁ R₂]` with `R₁ ∈ ℝ^{n×n}` upper
  triangular and nonsingular.
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, p. 742: `R ∈ ℝ^{n×m}` is upper triangular: `rᵢⱼ = 0` whenever `j < i`. -/
def IsUpperTrap {n m : ℕ} (R : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin m), j.val < i.val → R i j = 0

/-- **QR factorisation** (HM, p. 742): every `A ∈ ℝ^{n×m}` is `A = QR` with `Q ∈ ℝ^{n×n}`
orthogonal and `R ∈ ℝ^{n×m}` upper triangular; moreover `QᵀA = R`. -/
theorem qr_exists {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin m) ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ IsUpperTrap R ∧ A = Q * R ∧ Qᵀ * A = R := by
  set f : Fin n → EuclideanSpace ℝ (Fin n) := fun k =>
    if h : k.val < m then WithLp.toLp 2 (fun r => A r ⟨k.val, h⟩) else 0
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  set b := InnerProductSpace.gramSchmidtOrthonormalBasis hdim f
  set Q : Matrix (Fin n) (Fin n) ℝ := of fun r k => b k r
  have hinner : ∀ k l, (Qᵀ * Q) k l = inner ℝ (b k) (b l) := fun k l => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [mul_apply, transpose_apply, Q, of_apply, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hQ : Qᵀ * Q = 1 := by
    ext k l
    rw [hinner, orthonormal_iff_ite.1 b.orthonormal k l, one_apply]
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  refine ⟨Q, Qᵀ * A, hQ, hQ', ?_, by rw [← Matrix.mul_assoc, hQ', Matrix.one_mul], rfl⟩
  intro i j hji
  have hk : j.val < n := lt_trans hji i.2
  have hf : f ⟨j.val, hk⟩ = WithLp.toLp 2 (fun r => A r j) := by
    simp only [f, j.2, ↓reduceDIte]
  have h0 := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hdim f
    (show (⟨j.val, hk⟩ : Fin n) < i from hji)
  rw [hf, EuclideanSpace.inner_eq_star_dotProduct] at h0
  rw [← h0]
  simp only [mul_apply, transpose_apply, Q, of_apply, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- HM, p. 742: for square nonsingular `A = QR`, the system `Ax = b` is `Rx = Qᵀb =: c`, and back
substitution on `Rx = c` solves it. -/
theorem qr_solve {n : ℕ} {A Q R : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (hQ : Qᵀ * Q = 1)
    (hR : IsUpperTrap R) (hAQR : A = Q * R) (b x : Fin n → ℝ) :
    (A *ᵥ x = b ↔ R *ᵥ x = Qᵀ *ᵥ b) ∧ A *ᵥ backSub R (Qᵀ *ᵥ b) = b := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.1 hQ
  have hRu : R.IsUpperTriangular := fun i j h => hR i j h
  have hRd : ∀ i, R i i ≠ 0 := by
    have h1 : R.det ≠ 0 := by
      intro h0; rw [hAQR, det_mul, h0, mul_zero] at hA; exact hA rfl
    rw [det_of_isUpperTriangular hRu, Finset.prod_ne_zero_iff] at h1
    exact fun i => h1 i (Finset.mem_univ i)
  have key : ∀ x, A *ᵥ x = b ↔ R *ᵥ x = Qᵀ *ᵥ b := fun x => by
    constructor
    · intro h
      rw [← h, hAQR, mulVec_mulVec, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
    · intro h
      rw [hAQR, ← mulVec_mulVec, h, mulVec_mulVec, hQ', one_mulVec]
  exact ⟨key x, (key _).2 (back_sub_solves R hRu hRd _)⟩

/-- **(12.38)** (HM, p. 742; Golub and Van Loan, p. 271): if `A ∈ ℝ^{n×m}` has
`rank A = n ≤ m`, there are a permutation `σ` of the columns (`AP` has columns
`a_{σ(1)}, …, a_{σ(m)}`), an orthogonal `Q`, and `QᵀAP = R = [R₁ R₂]` with `R₁` (the first `n`
columns) upper triangular and nonsingular. -/
theorem eq_12_38 {n m : ℕ} (hnm : n ≤ m) (A : Matrix (Fin n) (Fin m) ℝ) (hrank : A.rank = n) :
    ∃ (σ : Equiv.Perm (Fin m)) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin m) ℝ),
      Qᵀ * Q = 1 ∧ Qᵀ * A.submatrix id σ = R ∧
      (R.submatrix id (Fin.castLE hnm)).IsUpperTriangular ∧
      (R.submatrix id (Fin.castLE hnm)).det ≠ 0 := by
  classical
  -- `n` linearly independent columns
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hli, hspan, ← rank_eq_finrank_span_cols, hrank]
  set e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  set g : Fin n → Fin m := a ∘ e
  have hg : Function.Injective g := ha.comp e.injective
  have hgli : LinearIndependent ℝ (A.col ∘ g) := hli.comp e e.injective
  -- a permutation putting them first
  set e₁ : {x : Fin m // x.val < n} ≃ Fin n :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨Fin.castLE hnm i, i.2⟩
      left_inv := fun x => rfl
      right_inv := fun i => rfl }
  set e' : {x : Fin m // x.val < n} ≃ {x : Fin m // x ∈ Set.range g} :=
    e₁.trans (Equiv.ofInjective g hg)
  set σ : Equiv.Perm (Fin m) := e'.extendSubtype
  have hσ : ∀ i : Fin n, σ (Fin.castLE hnm i) = g i := fun i => by
    rw [Equiv.extendSubtype_apply_of_mem e' _ (show (Fin.castLE hnm i).val < n from i.2)]
    rfl
  obtain ⟨Q, R, hQ, -, hR, -, hQR⟩ := qr_exists (A.submatrix id σ)
  refine ⟨σ, Q, R, hQ, hQR, fun i j h => hR i _ h, ?_⟩
  have hsub : R.submatrix id (Fin.castLE hnm) = Qᵀ * A.submatrix id g := by
    rw [← hQR]
    ext i j
    simp only [submatrix_apply, id, mul_apply, hσ]
  rw [hsub, det_mul]
  have hQd : Qᵀ.det ≠ 0 := det_ne_zero_of_right_inverse hQ
  have hAd : (A.submatrix id g).det ≠ 0 := by
    have hcol : (A.submatrix id g).col = A.col ∘ g := by funext j r; rfl
    have hu : IsUnit (A.submatrix id g) :=
      linearIndependent_cols_iff_isUnit.1 (by rw [hcol]; exact hgli)
    exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero
  exact mul_ne_zero hQd hAd

end HM.LinearAlgebra

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The singular value decomposition and least squares

HM, §12.9.6, (12.39)–(12.40), pp. 743–744, for `X ∈ ℝ^{N×K}`, `N ≥ K`.

The existence of the full SVD (12.39) for an arbitrary matrix is beyond the text and deferred
(Mathlib has no matrix SVD). What the book derives from it is proved here, for an SVD supplied as
data, and the *thin* SVD of a full-column-rank `X` is constructed from the spectral theorem
(`svd_thin_exists`), so the hypotheses are met.

* `svdD σ`: the `N × K` matrix `D = [Σ; 0]`; `svd_full_to_thin`: `X = UDVᵀ` gives
  `X = U₁ΣVᵀ` with `U₁` the first `K` columns of `U` and `U₁ᵀU₁ = I`.
* `svd_thin_exists`: a full-column-rank `X` is `U₁ΣVᵀ` with `U₁ᵀU₁ = I`, `V` orthogonal and
  `σᵢ > 0`, where `σᵢ²` are the eigenvalues of `XᵀX`.
* `svd_gram`: `XᵀX = VΣᵀΣVᵀ = V diag(σᵢ²) Vᵀ`; `svd_eigen`: the columns of `V` are eigenvectors
  of `XᵀX` for `σᵢ²`; `svd_eigen_only`: every eigenvalue of `XᵀX` is some `σᵢ²`;
  `svd_sigma_sqrt`: `σᵢ = √(σᵢ²)`, the nonnegative square roots of the eigenvalues.
* `svd_ls`: the least squares solution `b = (XᵀX)⁻¹Xᵀy = VΣ⁻¹U₁ᵀy`.
* `svd_principal_components`: `Z = XV = U₁Σ`, so `zᵢⱼ = σⱼuᵢⱼ`; `svd_trunc_gram`: the first `r`
  columns satisfy `Z_rᵀZ_r = diag(σ₁², …, σ_r²)`; `eq_12_40`: the truncated estimator
  `b_r = VΣ_r⁻¹U₁ᵀy` is `V[d_r; 0]` with `d_r` the least squares coefficients of `y` on `Z_r`
  (`Z_rᵀZ_r d_r = Z_rᵀy`); `eq_12_40_full`: `r = K` gives `b`.
* `svd_cond_gram`: for `σ₁ ≥ ⋯ ≥ σ_K > 0` the eigenvalues of `XᵀX` lie in `[σ_K², σ₁²]` and both
  ends are attained, so the ratio of the largest to the smallest is `(σ₁/σ_K)²`.

**Corrections.** (i) The text measures the condition of `XᵀX` by `σ₁/σ_K`; that is the condition
number of `X`, while for `XᵀX` the ratio is `(σ₁/σ_K)²` (`svd_cond_printed_false`:
`X = diag(2, 1)` gives `4`, not `2`). (ii) "The entries of `Σ` are the positive square roots of
the eigenvalues of `AᵀA`": they are the nonnegative roots; a rank-deficient `A` has zero singular
values (`svd_zero_sigma`). (iii) "Using (12.9.6)" refers to equation (12.39).
-/

namespace HM.LinearAlgebra

open Matrix

/-- HM, (12.39), p. 743: the `N × K` matrix `D = [Σ; 0]` with `Σ = diag(σ₁, …, σ_K)`. -/
def svdD {N K : ℕ} (σ : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  of fun i j => if i.val = j.val then σ j else 0

/-- The first `K` columns `U₁` of `U`. -/
def svdU1 {N K : ℕ} (hKN : K ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  U.submatrix id (Fin.castLE hKN)

/-- `UD = U₁Σ`. -/
theorem svd_UD {N K : ℕ} (hKN : K ≤ N) (U : Matrix (Fin N) (Fin N) ℝ) (σ : Fin K → ℝ) :
    U * svdD σ = svdU1 hKN U * diagonal σ := by
  ext r j
  rw [mul_apply, mul_diagonal, Finset.sum_eq_single (Fin.castLE hKN j)]
  · simp [svdD, svdU1]
  · intro i _ hi
    have : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [svdD, this]
  · simp

/-- HM, p. 743: a full SVD `X = UDVᵀ` (`UᵀU = I`) gives the thin form `X = U₁ΣVᵀ` with
`U₁ᵀU₁ = I`. -/
theorem svd_full_to_thin {N K : ℕ} (hKN : K ≤ N) {X : Matrix (Fin N) (Fin K) ℝ}
    {U : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ}
    (hU : Uᵀ * U = 1) (hX : X = U * svdD σ * Vᵀ) :
    X = svdU1 hKN U * diagonal σ * Vᵀ ∧ (svdU1 hKN U)ᵀ * svdU1 hKN U = 1 := by
  refine ⟨by rw [hX, svd_UD hKN], ?_⟩
  ext j k
  have := congrFun (congrFun hU (Fin.castLE hKN j)) (Fin.castLE hKN k)
  simp only [mul_apply, transpose_apply, svdU1, submatrix_apply, id] at this ⊢
  rw [this]
  simp [one_apply, Fin.ext_iff]

/-- HM, p. 743: `XᵀX = VΣᵀΣVᵀ = V diag(σᵢ²) Vᵀ`. -/
theorem svd_gram {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hX : X = U₁ * diagonal σ * Vᵀ) :
    Xᵀ * X = V * diagonal (fun j => σ j ^ 2) * Vᵀ := by
  rw [hX]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U₁ᵀ, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal σ),
    diagonal_mul_diagonal]
  congr 3
  funext j; ring

/-- HM, p. 743: the columns `vⱼ` of `V` are eigenvectors of `XᵀX` for `σⱼ²`. -/
theorem svd_eigen {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (j : Fin K) : (Xᵀ * X) *ᵥ V.col j = (σ j ^ 2) • V.col j := by
  rw [svd_gram hU hX]
  have h : V * diagonal (fun j => σ j ^ 2) * Vᵀ * V = V * diagonal (fun j => σ j ^ 2) := by
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hc : (V * diagonal (fun j => σ j ^ 2) * Vᵀ) *ᵥ V.col j =
      ((V * diagonal (fun j => σ j ^ 2) * Vᵀ) * V).col j := by
    funext r; simp [mulVec, dotProduct, mul_apply, col_apply]
  rw [hc, h]
  funext r
  simp [col_apply, mul_diagonal, mul_comm]

/-- HM, p. 743: every eigenvalue of `XᵀX` is one of the `σⱼ²`. -/
theorem svd_eigen_only {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    {μ : ℝ} {v : Fin K → ℝ} (hv0 : v ≠ 0) (hv : (Xᵀ * X) *ᵥ v = μ • v) : ∃ j, μ = σ j ^ 2 := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set w := Vᵀ *ᵥ v
  have hw0 : w ≠ 0 := fun h => hv0 (by
    have : V *ᵥ w = v := by simp only [w, mulVec_mulVec, hV', one_mulVec]
    rw [← this, h, mulVec_zero])
  have hdw : diagonal (fun j => σ j ^ 2) *ᵥ w = μ • w := by
    have h1 := congrArg (Vᵀ *ᵥ ·) hv
    simp only [svd_gram hU hX, mulVec_mulVec, mulVec_smul] at h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul] at h1
    rw [← h1, mulVec_mulVec]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
  refine ⟨j, ?_⟩
  have := congrFun hdw j
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_right_cancel₀ hj this).symm

/-- HM, p. 743: the `σⱼ ≥ 0` are the nonnegative square roots of the eigenvalues `σⱼ²`. -/
theorem svd_sigma_sqrt (s : ℝ) (hs : 0 ≤ s) : s = Real.sqrt (s ^ 2) :=
  (Real.sqrt_sq hs).symm

/-- HM, p. 743: the singular values need not be positive: in any SVD of the zero matrix, `Σ = 0`. -/
theorem svd_zero_sigma {N K : ℕ} (hKN : K ≤ N) {U : Matrix (Fin N) (Fin N) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hX : (0 : Matrix (Fin N) (Fin K) ℝ) = U * svdD σ * Vᵀ) (j : Fin K) : σ j = 0 := by
  have hD : (svdD σ : Matrix (Fin N) (Fin K) ℝ) =
      Uᵀ * (U * (svdD σ : Matrix (Fin N) (Fin K) ℝ) * Vᵀ) * V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hV,
      Matrix.mul_one]
  rw [← hX, Matrix.mul_zero, Matrix.zero_mul] at hD
  have := congrFun (congrFun hD (Fin.castLE hKN j)) j
  simpa [svdD] using this

/-- **Thin SVD** of a full-column-rank `X`: `X = U₁ΣVᵀ` with `U₁ᵀU₁ = I`, `VᵀV = VVᵀ = I`, and
`σⱼ > 0` the square roots of the eigenvalues of `XᵀX` (spectral theorem for `XᵀX`). -/
theorem svd_thin_exists {N K : ℕ} (X : Matrix (Fin N) (Fin K) ℝ)
    (hX : ∀ x, X *ᵥ x = 0 → x = 0) :
    ∃ (U₁ : Matrix (Fin N) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
      U₁ᵀ * U₁ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧ (∀ j, 0 < σ j) ∧ X = U₁ * diagonal σ * Vᵀ := by
  have hsym : (Xᵀ * X)ᵀ = Xᵀ * X := by rw [transpose_mul, transpose_transpose]
  have hpd : IsPDQ (Xᵀ * X) := (btb_pd_iff X).1.2 hX
  have hP : (Xᵀ * X).PosDef := ((qf_pd_iff_posDef _ hsym).1).1 hpd
  have hH : (Xᵀ * X).IsHermitian := hP.1
  set V : Matrix (Fin K) (Fin K) ℝ := (hH.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  set μ := hH.eigenvalues
  have hstar : star V = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : V * Vᵀ = 1 := by rw [← hstar]; exact Unitary.coe_mul_star_self _
  have h2 : Vᵀ * V = 1 := by rw [← hstar]; exact Unitary.coe_star_mul_self _
  have hspec : Xᵀ * X = V * diagonal μ * Vᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [← hstar]
    convert this using 3
    simp [μ]
  have hpos : ∀ j, 0 < μ j := fun j => hP.eigenvalues_pos j
  set σ : Fin K → ℝ := fun j => Real.sqrt (μ j)
  have hσ : ∀ j, 0 < σ j := fun j => Real.sqrt_pos.2 (hpos j)
  set U₁ := X * V * diagonal (fun j => (σ j)⁻¹)
  refine ⟨U₁, V, σ, ?_, h2, h1, hσ, ?_⟩
  · have hVXXV : Vᵀ * (Xᵀ * X) * V = diagonal μ := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc,
        h2, Matrix.mul_one]
    simp only [U₁, transpose_mul, diagonal_transpose]
    calc diagonal (fun j => (σ j)⁻¹) * (Vᵀ * Xᵀ) * (X * V * diagonal fun j => (σ j)⁻¹)
        = diagonal (fun j => (σ j)⁻¹) * (Vᵀ * (Xᵀ * X) * V) * diagonal (fun j => (σ j)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hVXXV, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
          congr 1
          funext j
          have hs : σ j * σ j = μ j := Real.mul_self_sqrt (hpos j).le
          field_simp [(hσ j).ne']
          rw [← hs]; ring
  · simp only [U₁, Matrix.mul_assoc, diagonal_mul_diagonal]
    rw [show (fun j => (σ j)⁻¹ * σ j) = fun _ => (1 : ℝ) from
      funext fun j => inv_mul_cancel₀ (hσ j).ne', diagonal_one, Matrix.one_mul, h1,
      Matrix.mul_one]

/-- HM, p. 743: the least squares solution through the SVD, `b = (XᵀX)⁻¹Xᵀy = VΣ⁻¹U₁ᵀy`
(all `σⱼ ≠ 0`). -/
theorem svd_ls {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (hσ : ∀ j, σ j ≠ 0) : (Xᵀ * X)⁻¹ * Xᵀ = V * diagonal (fun j => (σ j)⁻¹) * U₁ᵀ := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.1 hV
  set H := V * diagonal (fun j => ((σ j) ^ 2)⁻¹) * Vᵀ
  have hGH : (Xᵀ * X) * H = 1 := by
    rw [svd_gram hU hX]
    calc V * diagonal (fun j => σ j ^ 2) * Vᵀ * (V * diagonal (fun j => (σ j ^ 2)⁻¹) * Vᵀ)
        = V * (diagonal (fun j => σ j ^ 2) * (Vᵀ * V) * diagonal (fun j => (σ j ^ 2)⁻¹)) * Vᵀ :=
          by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hV, Matrix.mul_one, diagonal_mul_diagonal]
          rw [show (fun j => σ j ^ 2 * (σ j ^ 2)⁻¹) = fun _ => (1 : ℝ) from
            funext fun j => mul_inv_cancel₀ (pow_ne_zero 2 (hσ j)), diagonal_one,
            Matrix.mul_one, hV']
  rw [inv_eq_right_inv hGH, hX]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, H, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  congr 3
  funext j
  field_simp [hσ j]

/-- HM, p. 744: the principal components `Z = XV = U₁Σ`, so `zᵢⱼ = σⱼuᵢⱼ`. -/
theorem svd_principal_components {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) :
    X * V = U₁ * diagonal σ ∧ ∀ i j, (X * V) i j = σ j * U₁ i j := by
  have h : X * V = U₁ * diagonal σ := by rw [hX, Matrix.mul_assoc, hV, Matrix.mul_one]
  refine ⟨h, fun i j => ?_⟩
  rw [h, mul_diagonal, mul_comm]

/-- HM, p. 744: the first `r` principal components `Z_r` satisfy
`Z_rᵀZ_r = diag(σ₁², …, σ_r²)`, so `Z_r` has the singular values `σ₁, …, σ_r` (condition number
`σ₁/σ_r`). -/
theorem svd_trunc_gram {N K r : ℕ} (hr : r ≤ K) {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) :
    ((X * V).submatrix id (Fin.castLE hr))ᵀ * (X * V).submatrix id (Fin.castLE hr) =
      diagonal (fun k => σ (Fin.castLE hr k) ^ 2) := by
  have hZ := (svd_principal_components hV hX).2
  ext k l
  have hu := congrFun (congrFun hU (Fin.castLE hr k)) (Fin.castLE hr l)
  simp only [mul_apply, transpose_apply] at hu
  rw [mul_apply]
  simp only [transpose_apply, submatrix_apply, id, hZ]
  have : ∑ i, σ (Fin.castLE hr k) * U₁ i (Fin.castLE hr k) * (σ (Fin.castLE hr l) *
      U₁ i (Fin.castLE hr l)) = σ (Fin.castLE hr k) * σ (Fin.castLE hr l) *
        ∑ i, U₁ i (Fin.castLE hr k) * U₁ i (Fin.castLE hr l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hu]
  by_cases hkl : k = l
  · subst hkl; simp; ring
  · have : Fin.castLE hr k ≠ Fin.castLE hr l := fun h => hkl (Fin.castLE_injective hr h)
    simp [one_apply_ne this, diagonal_apply_ne _ hkl]

/-- **(12.40)** (HM, p. 744): the truncated estimator `b_r = VΣ_r⁻¹U₁ᵀy`, with `Σ_r⁻¹` the
diagonal of `1/σ₁, …, 1/σ_r, 0, …, 0`, is `V[d_r; 0]` where `d_r` is the least squares
coefficient vector of `y` on the first `r` principal components: `Z_rᵀZ_r d_r = Z_rᵀy`. -/
theorem eq_12_40 {N K r : ℕ} (hr : r ≤ K) {X U₁ : Matrix (Fin N) (Fin K) ℝ}
    {V : Matrix (Fin K) (Fin K) ℝ} {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1)
    (hX : X = U₁ * diagonal σ * Vᵀ) (hσ : ∀ j, σ j ≠ 0) (y : Fin N → ℝ) :
    let dr : Fin r → ℝ := fun k => (U₁ᵀ *ᵥ y) (Fin.castLE hr k) / σ (Fin.castLE hr k)
    let Zr := (X * V).submatrix id (Fin.castLE hr)
    (Zrᵀ * Zr) *ᵥ dr = Zrᵀ *ᵥ y ∧
      (V * diagonal (fun j => if j.val < r then (σ j)⁻¹ else 0) * U₁ᵀ) *ᵥ y =
        V *ᵥ (fun j => if h : j.val < r then dr ⟨j.val, h⟩ else 0) := by
  intro dr Zr
  have hZ := (svd_principal_components hV hX).2
  refine ⟨?_, ?_⟩
  · funext k
    rw [svd_trunc_gram hr hU hV hX, mulVec_diagonal]
    simp only [dr, Zr, mulVec, dotProduct, transpose_apply, submatrix_apply, id, hZ]
    rw [show (fun x => σ (Fin.castLE hr k) * U₁ x (Fin.castLE hr k) * y x) =
      fun x => σ (Fin.castLE hr k) * (U₁ x (Fin.castLE hr k) * y x) from
        funext fun x => by ring, ← Finset.mul_sum]
    field_simp [hσ (Fin.castLE hr k)]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    funext j
    rw [mulVec_diagonal]
    by_cases hj : j.val < r
    · simp only [hj, ↓reduceIte, ↓reduceDIte, dr]
      rw [div_eq_inv_mul]
      rfl
    · simp [hj]

/-- HM, p. 744: with `r = K` the truncated estimator is the least squares solution `b`. -/
theorem eq_12_40_full {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin K) ℝ} {V : Matrix (Fin K) (Fin K) ℝ}
    {σ : Fin K → ℝ} (hU : U₁ᵀ * U₁ = 1) (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ)
    (hσ : ∀ j, σ j ≠ 0) :
    V * diagonal (fun j : Fin K => if j.val < K then (σ j)⁻¹ else 0) * U₁ᵀ =
      (Xᵀ * X)⁻¹ * Xᵀ := by
  rw [svd_ls hU hV hX hσ]
  congr 3
  funext j
  simp [j.2]

/-- HM, p. 744, corrected: for `σ₁ ≥ ⋯ ≥ σ_K > 0` every eigenvalue of `XᵀX` lies in
`[σ_K², σ₁²]`, both ends are eigenvalues, and their ratio is `(σ₁/σ_K)²`, the square of the
book's `σ₁/σ_K`. -/
theorem svd_cond_gram {N K : ℕ} {X U₁ : Matrix (Fin N) (Fin (K + 1)) ℝ}
    {V : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ} {σ : Fin (K + 1) → ℝ} (hU : U₁ᵀ * U₁ = 1)
    (hV : Vᵀ * V = 1) (hX : X = U₁ * diagonal σ * Vᵀ) (hanti : Antitone σ)
    (hpos : 0 < σ (Fin.last K)) :
    (∀ (μ : ℝ) (v : Fin (K + 1) → ℝ), v ≠ 0 → (Xᵀ * X) *ᵥ v = μ • v →
        σ (Fin.last K) ^ 2 ≤ μ ∧ μ ≤ σ 0 ^ 2) ∧
      (Xᵀ * X) *ᵥ V.col 0 = (σ 0 ^ 2) • V.col 0 ∧
      (Xᵀ * X) *ᵥ V.col (Fin.last K) = (σ (Fin.last K) ^ 2) • V.col (Fin.last K) ∧
      σ 0 ^ 2 / σ (Fin.last K) ^ 2 = (σ 0 / σ (Fin.last K)) ^ 2 := by
  refine ⟨fun μ v hv0 hv => ?_, svd_eigen hU hV hX 0, svd_eigen hU hV hX _, by ring⟩
  obtain ⟨j, rfl⟩ := svd_eigen_only hU hV hX hv0 hv
  have h1 : σ (Fin.last K) ≤ σ j := hanti (Fin.le_last j)
  have h2 : σ j ≤ σ 0 := hanti (Fin.zero_le j)
  have h3 : 0 ≤ σ j := hpos.le.trans h1
  exact ⟨pow_le_pow_left₀ hpos.le h1 2, pow_le_pow_left₀ h3 h2 2⟩

/-- HM, p. 744, as printed, the condition of `XᵀX` is not `σ₁/σ_K`: for `X = diag(2, 1)`
(`U₁ = V = I`, `σ = (2, 1)`) the eigenvalues of `XᵀX` are `4` and `1`, ratio `4 ≠ 2 = σ₁/σ₂`. -/
theorem svd_cond_printed_false :
    let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
    (Xᵀ * X) *ᵥ ![1, 0] = (4 : ℝ) • ![1, 0] ∧ (Xᵀ * X) *ᵥ ![0, 1] = (1 : ℝ) • ![0, 1] ∧
      (4 : ℝ) / 1 ≠ 2 / 1 := by
  intro X
  refine ⟨?_, ?_, by norm_num⟩ <;>
  · funext i; fin_cases i <;>
      simp [X, mulVec, dotProduct, mul_apply, diagonal_apply] <;> norm_num

end HM.LinearAlgebra

set_option linter.style.longLine false
#print axioms HM.LinearAlgebra.cn_modulus
#print axioms HM.LinearAlgebra.cn_polar
#print axioms HM.LinearAlgebra.cn_add
#print axioms HM.LinearAlgebra.cn_mul
#print axioms HM.LinearAlgebra.cn_conj
#print axioms HM.LinearAlgebra.cn_polar_mul
#print axioms HM.LinearAlgebra.eq_12_1
#print axioms HM.LinearAlgebra.cn_norm_pow
#print axioms HM.LinearAlgebra.eq_12_2
#print axioms HM.LinearAlgebra.cn_pow_tendsto_zero_iff
#print axioms HM.LinearAlgebra.vec_axpy
#print axioms HM.LinearAlgebra.eq_12_3
#print axioms HM.LinearAlgebra.norm_sup_eq
#print axioms HM.LinearAlgebra.norm_two_eq
#print axioms HM.LinearAlgebra.linIndep_iff_book
#print axioms HM.LinearAlgebra.basis_representation
#print axioms HM.LinearAlgebra.matrix_norm_two_eq
#print axioms HM.LinearAlgebra.eq_12_4
#print axioms HM.LinearAlgebra.eq_12_5a
#print axioms HM.LinearAlgebra.eq_12_5b
#print axioms HM.LinearAlgebra.eq_12_6
#print axioms HM.LinearAlgebra.eq_12_7a
#print axioms HM.LinearAlgebra.eq_12_7b
#print axioms HM.LinearAlgebra.eq_12_7c
#print axioms HM.LinearAlgebra.mul_not_comm
#print axioms HM.LinearAlgebra.eq_12_8
#print axioms HM.LinearAlgebra.eq_12_9_row
#print axioms HM.LinearAlgebra.eq_12_9_col
#print axioms HM.LinearAlgebra.eq_12_10a
#print axioms HM.LinearAlgebra.eq_12_10b
#print axioms HM.LinearAlgebra.rank_row_eq_col
#print axioms HM.LinearAlgebra.conjTranspose_apply'
#print axioms HM.LinearAlgebra.eq_12_11
#print axioms HM.LinearAlgebra.inv_unique
#print axioms HM.LinearAlgebra.no_inverse_of_det_zero
#print axioms HM.LinearAlgebra.det_zero_of_zero_row
#print axioms HM.LinearAlgebra.det_zero_of_dependent_rows
#print axioms HM.LinearAlgebra.det_zero_of_dependent_cols
#print axioms HM.LinearAlgebra.eq_12_15a
#print axioms HM.LinearAlgebra.eq_12_15b
#print axioms HM.LinearAlgebra.eq_12_15c
#print axioms HM.LinearAlgebra.eq_12_15d
#print axioms HM.LinearAlgebra.orthogonal_inv
#print axioms HM.LinearAlgebra.unitary_inv
#print axioms HM.LinearAlgebra.eq_12_16
#print axioms HM.LinearAlgebra.eq_12_17a
#print axioms HM.LinearAlgebra.eq_12_17b
#print axioms HM.LinearAlgebra.eq_12_17c
#print axioms HM.LinearAlgebra.pi_det_eq_schur₁₁
#print axioms HM.LinearAlgebra.pi_det_eq_schur₂₂
#print axioms HM.LinearAlgebra.eq_12_13
#print axioms HM.LinearAlgebra.eq_12_14
#print axioms HM.LinearAlgebra.eq_12_13_printed_false
#print axioms HM.LinearAlgebra.eq_12_14_printed_false
#print axioms HM.LinearAlgebra.eq_12_18
#print axioms HM.LinearAlgebra.eq_12_19a
#print axioms HM.LinearAlgebra.eq_12_19b
#print axioms HM.LinearAlgebra.eq_12_19c
#print axioms HM.LinearAlgebra.eq_12_19d
#print axioms HM.LinearAlgebra.eq_12_19e
#print axioms HM.LinearAlgebra.eq_12_20
#print axioms HM.LinearAlgebra.eq_12_21a
#print axioms HM.LinearAlgebra.eq_12_21b_left
#print axioms HM.LinearAlgebra.eq_12_21b_right
#print axioms HM.LinearAlgebra.eq_12_21c_left
#print axioms HM.LinearAlgebra.eq_12_21c_mid
#print axioms HM.LinearAlgebra.eq_12_21c_right
#print axioms HM.LinearAlgebra.gradCLM
#print axioms HM.LinearAlgebra.gradCLM_apply
#print axioms HM.LinearAlgebra.eq_12_22
#print axioms HM.LinearAlgebra.eq_12_23
#print axioms HM.LinearAlgebra.eq_12_24
#print axioms HM.LinearAlgebra.eq_12_25a
#print axioms HM.LinearAlgebra.eq_12_25b
#print axioms HM.LinearAlgebra.eq_12_26_expand
#print axioms HM.LinearAlgebra.eq_12_26_upper
#print axioms HM.LinearAlgebra.qf_symmetrise
#print axioms HM.LinearAlgebra.eq_12_27
#print axioms HM.LinearAlgebra.IsPSDQ
#print axioms HM.LinearAlgebra.IsPDQ
#print axioms HM.LinearAlgebra.IsNSDQ
#print axioms HM.LinearAlgebra.IsNDQ
#print axioms HM.LinearAlgebra.qf_neg_iff
#print axioms HM.LinearAlgebra.qf_pd_iff_posDef
#print axioms HM.LinearAlgebra.btb_psd
#print axioms HM.LinearAlgebra.btb_pd_iff
#print axioms HM.LinearAlgebra.btb_pd_printed_false
#print axioms HM.LinearAlgebra.eq_12_28
#print axioms HM.LinearAlgebra.left_eigvec_iff
#print axioms HM.LinearAlgebra.eig_iff_det
#print axioms HM.LinearAlgebra.eig_det_eq_charpoly
#print axioms HM.LinearAlgebra.eig_charpoly_degree
#print axioms HM.LinearAlgebra.eig_exists
#print axioms HM.LinearAlgebra.eig_card_roots
#print axioms HM.LinearAlgebra.eig_smul
#print axioms HM.LinearAlgebra.eig_normalize
#print axioms HM.LinearAlgebra.eig_unitary_norm
#print axioms HM.LinearAlgebra.eq_12_29a
#print axioms HM.LinearAlgebra.eq_12_29b
#print axioms HM.LinearAlgebra.IsGenEigvec
#print axioms HM.LinearAlgebra.genEigvec_rank_one
#print axioms HM.LinearAlgebra.eig_toLin'_pow
#print axioms HM.LinearAlgebra.genEigvec_mem
#print axioms HM.LinearAlgebra.genEigenspaces_span
#print axioms HM.LinearAlgebra.stableE
#print axioms HM.LinearAlgebra.centerE
#print axioms HM.LinearAlgebra.unstableE
#print axioms HM.LinearAlgebra.eigenspace_partition
#print axioms HM.LinearAlgebra.eig_subspace_invariant
#print axioms HM.LinearAlgebra.stableE_tendsto_iff
#print axioms HM.LinearAlgebra.stableE_finrank
#print axioms HM.LinearAlgebra.diag_of_distinct
#print axioms HM.LinearAlgebra.diag_exists_of_distinct
#print axioms HM.LinearAlgebra.not_diagonalisable
#print axioms HM.LinearAlgebra.jordan_example
#print axioms HM.LinearAlgebra.real_jordan_block_eig
#print axioms HM.LinearAlgebra.jordan_conj_pow
#print axioms HM.LinearAlgebra.eq_12_31
#print axioms HM.LinearAlgebra.eq_12_31_sqrt
#print axioms HM.LinearAlgebra.psd_printed_false
#print axioms HM.LinearAlgebra.psd_example_not_diagonalisable
#print axioms HM.LinearAlgebra.eq_12_32
#print axioms HM.LinearAlgebra.schur_charpoly_deflate
#print axioms HM.LinearAlgebra.schur_map_univ_succ
#print axioms HM.LinearAlgebra.schur_any_order
#print axioms HM.LinearAlgebra.schur_listing
#print axioms HM.LinearAlgebra.eq_12_33
#print axioms HM.LinearAlgebra.schur_diag_eq_roots
#print axioms HM.LinearAlgebra.qzKey
#print axioms HM.LinearAlgebra.qzKey_of_ne
#print axioms HM.LinearAlgebra.qzKey_smul
#print axioms HM.LinearAlgebra.qz_min_eigenpair
#print axioms HM.LinearAlgebra.qz_sorted
#print axioms HM.LinearAlgebra.qz_regular_iff
#print axioms HM.LinearAlgebra.eq_12_34
#print axioms HM.LinearAlgebra.qz_reverse_eigenvalue
#print axioms HM.LinearAlgebra.qz_infinite_eigenvalue
#print axioms HM.LinearAlgebra.qz_singular_pencil
#print axioms HM.LinearAlgebra.IsUnitLower
#print axioms HM.LinearAlgebra.leadBlock
#print axioms HM.LinearAlgebra.lu_lower_mul_diag
#print axioms HM.LinearAlgebra.lu_lead_mul
#print axioms HM.LinearAlgebra.lu_lead_det_upper
#print axioms HM.LinearAlgebra.lu_lead_det_lower
#print axioms HM.LinearAlgebra.lu_exists
#print axioms HM.LinearAlgebra.eq_12_36
#print axioms HM.LinearAlgebra.lu_unique
#print axioms HM.LinearAlgebra.lu_printed_false
#print axioms HM.LinearAlgebra.lu_permuted_example
#print axioms HM.LinearAlgebra.eq_12_37
#print axioms HM.LinearAlgebra.cholesky_sign
#print axioms HM.LinearAlgebra.fwdSub
#print axioms HM.LinearAlgebra.backSub
#print axioms HM.LinearAlgebra.fwd_sub_formula
#print axioms HM.LinearAlgebra.back_sub_formula
#print axioms HM.LinearAlgebra.fwd_sub_unit
#print axioms HM.LinearAlgebra.lu_row_split
#print axioms HM.LinearAlgebra.fwd_sub_solves
#print axioms HM.LinearAlgebra.back_sub_solves
#print axioms HM.LinearAlgebra.lu_solve
#print axioms HM.LinearAlgebra.cholesky_solve
#print axioms HM.LinearAlgebra.IsUpperTrap
#print axioms HM.LinearAlgebra.qr_exists
#print axioms HM.LinearAlgebra.qr_solve
#print axioms HM.LinearAlgebra.eq_12_38
#print axioms HM.LinearAlgebra.svdD
#print axioms HM.LinearAlgebra.svdU1
#print axioms HM.LinearAlgebra.svd_UD
#print axioms HM.LinearAlgebra.svd_full_to_thin
#print axioms HM.LinearAlgebra.svd_gram
#print axioms HM.LinearAlgebra.svd_eigen
#print axioms HM.LinearAlgebra.svd_eigen_only
#print axioms HM.LinearAlgebra.svd_sigma_sqrt
#print axioms HM.LinearAlgebra.svd_zero_sigma
#print axioms HM.LinearAlgebra.svd_thin_exists
#print axioms HM.LinearAlgebra.svd_ls
#print axioms HM.LinearAlgebra.svd_principal_components
#print axioms HM.LinearAlgebra.svd_trunc_gram
#print axioms HM.LinearAlgebra.eq_12_40
#print axioms HM.LinearAlgebra.eq_12_40_full
#print axioms HM.LinearAlgebra.svd_cond_gram
#print axioms HM.LinearAlgebra.svd_cond_printed_false
