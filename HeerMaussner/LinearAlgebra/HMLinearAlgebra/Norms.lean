/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Vec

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
