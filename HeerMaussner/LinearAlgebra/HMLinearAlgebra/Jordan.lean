/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.QuadraticForms
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Eigenspace.Basic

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
