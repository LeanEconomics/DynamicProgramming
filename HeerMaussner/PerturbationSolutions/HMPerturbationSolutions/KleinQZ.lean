/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMPerturbationSolutions.Klein
import HMLinearAlgebra.QZ

/-!
# Klein's method from a sorted QZ factorisation

HM, §3.2.2, (3.3)–(3.6), pp. 121–122, in the book's setting: `A`, `B` are `(n(w) + n(y))`-square,
the QZ factorisation `S = UᴴBV`, `T = UᴴAV` (3.3) has `U`, `V` unitary and `S`, `T` upper
triangular (it exists, sorted by modulus, for a regular pencil: `HM.LinearAlgebra.eq_12_34`), and
the first `n(w)` pairs are the stable ones, `|tᵢᵢ| < |sᵢᵢ|`, the others unstable,
`|sᵢᵢ| < |tᵢᵢ|`. Splitting `Fin (n(w) + n(y))` as `Fin n(w) ⊕ Fin n(y)` (`finSumFinEquiv`):

* `qz_blocks`: an upper triangular matrix is block upper triangular with upper triangular
  diagonal blocks;
* `klein_qz` (the book's claims of p. 122): if `V_ww` is invertible, `h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹`,
  `h^y_w = V_ywV_ww⁻¹` is a stable solution; every stable solution has `V_ww` invertible and
  equals these formulas (so "otherwise no solution exists", and the solution does not depend on
  the choice of the QZ factorisation).
-/

namespace HM.PerturbationSolutions

open Matrix

/-- HM, p. 122: an upper triangular matrix on `Fin (a + b)`, re-indexed by `Fin a ⊕ Fin b`, is
`[[M₁₁, M₁₂], [0, M₂₂]]` with `M₁₁`, `M₂₂` upper triangular and the same diagonal entries. -/
theorem qz_blocks {a b : ℕ} {M : Matrix (Fin (a + b)) (Fin (a + b)) ℂ}
    (hM : M.IsUpperTriangular) :
    M.submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁
          (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂ 0
          (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ ∧
      (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁.IsUpperTriangular ∧
      (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂.IsUpperTriangular ∧
      (∀ i, (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁ i i =
        M (Fin.castAdd b i) (Fin.castAdd b i)) ∧
      ∀ i, (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ i i =
        M (Fin.natAdd a i) (Fin.natAdd a i) := by
  refine ⟨?_, fun i j h => ?_, fun i j h => ?_, fun i => ?_, fun i => ?_⟩
  · conv_lhs => rw [← fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)]
    congr
    ext i j
    simp only [toBlocks₂₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, Matrix.zero_apply]
    refine hM ?_
    simp only [id, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · simp only [toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
    refine hM ?_
    change (j : ℕ) < (i : ℕ)
    exact h
  · simp only [toBlocks₂₂, of_apply, submatrix_apply, finSumFinEquiv_apply_right]
    refine hM ?_
    change a + (j : ℕ) < a + (i : ℕ)
    exact Nat.add_lt_add_left h a
  · simp only [toBlocks₁₁, of_apply, submatrix_apply, finSumFinEquiv_apply_left]
  · simp only [toBlocks₂₂, of_apply, submatrix_apply, finSumFinEquiv_apply_right]

/-- **HM, (3.3)–(3.6)**, pp. 121–122 (Klein 2000; uniqueness beyond the text, Heiberger et al.
2015). Let `UᴴU = VᴴV = I`, `S = UᴴBV`, `T = UᴴAV` upper triangular, the first `n(w)` diagonal
pairs stable (`|tᵢᵢ| < |sᵢᵢ|`) and the last `n(y)` unstable (`|sᵢᵢ| < |tᵢᵢ|`). In the
variables split as `(w, y)`: (i) if `V_ww` is invertible, `h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` and
`h^y_w = V_ywV_ww⁻¹` solve `B[I; h^y_w]h^w_w = A[I; h^y_w]` with `h^w_w` stable; (ii) every
solution with a stable `h^w_w` has `V_ww` invertible and is given by these formulas. -/
theorem klein_qz {a b : ℕ} {A B U V : Matrix (Fin (a + b)) (Fin (a + b)) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hS : (Uᴴ * B * V).IsUpperTriangular)
    (hT : (Uᴴ * A * V).IsUpperTriangular)
    (hstab : ∀ i : Fin a,
      ‖(Uᴴ * A * V) (Fin.castAdd b i) (Fin.castAdd b i)‖ <
        ‖(Uᴴ * B * V) (Fin.castAdd b i) (Fin.castAdd b i)‖)
    (hunst : ∀ i : Fin b,
      ‖(Uᴴ * B * V) (Fin.natAdd a i) (Fin.natAdd a i)‖ <
        ‖(Uᴴ * A * V) (Fin.natAdd a i) (Fin.natAdd a i)‖) :
    let e := (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
    let V' := V.submatrix e e
    let S11 := ((Uᴴ * B * V).submatrix e e).toBlocks₁₁
    let T11 := ((Uᴴ * A * V).submatrix e e).toBlocks₁₁
    (IsUnit V'.toBlocks₁₁.det →
        B.submatrix e e * fromRows (1 : Matrix (Fin a) (Fin a) ℂ)
            (V'.toBlocks₂₁ * V'.toBlocks₁₁⁻¹) *
          (V'.toBlocks₁₁ * S11⁻¹ * T11 * V'.toBlocks₁₁⁻¹) =
        A.submatrix e e * fromRows (1 : Matrix (Fin a) (Fin a) ℂ)
          (V'.toBlocks₂₁ * V'.toBlocks₁₁⁻¹) ∧
        IsStableMat (V'.toBlocks₁₁ * S11⁻¹ * T11 * V'.toBlocks₁₁⁻¹)) ∧
      ∀ (h : Matrix (Fin a) (Fin a) ℂ) (hy : Matrix (Fin b) (Fin a) ℂ),
        B.submatrix e e * fromRows (1 : Matrix (Fin a) (Fin a) ℂ) hy * h =
          A.submatrix e e * fromRows (1 : Matrix (Fin a) (Fin a) ℂ) hy →
        IsStableMat h →
        IsUnit V'.toBlocks₁₁.det ∧ hy = V'.toBlocks₂₁ * V'.toBlocks₁₁⁻¹ ∧
          h = V'.toBlocks₁₁ * S11⁻¹ * T11 * V'.toBlocks₁₁⁻¹ := by
  intro e V' S11 T11
  obtain ⟨hSb, hS11u, hS22u, hS11d, hS22d⟩ := qz_blocks hS
  obtain ⟨hTb, hT11u, hT22u, hT11d, hT22d⟩ := qz_blocks hT
  have hprod : ∀ M : Matrix (Fin (a + b)) (Fin (a + b)) ℂ,
      Uᴴ.submatrix e e * M.submatrix e e * V' = (Uᴴ * M * V).submatrix e e := fun M => by
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have hSe : Uᴴ.submatrix e e * B.submatrix e e * V' =
      fromBlocks S11 ((Uᴴ * B * V).submatrix e e).toBlocks₁₂ 0
        ((Uᴴ * B * V).submatrix e e).toBlocks₂₂ := by rw [hprod]; exact hSb
  have hTe : Uᴴ.submatrix e e * A.submatrix e e * V' =
      fromBlocks T11 ((Uᴴ * A * V).submatrix e e).toBlocks₁₂ 0
        ((Uᴴ * A * V).submatrix e e).toBlocks₂₂ := by rw [hprod]; exact hTb
  have hPl : U.submatrix e e * Uᴴ.submatrix e e = 1 := by
    rw [submatrix_mul_equiv, mul_eq_one_comm.1 hU, submatrix_one_equiv]
  have hVu : IsUnit V'.det := by
    rw [det_submatrix_equiv_self]
    exact isUnit_det_of_left_inverse hV
  have hdW : ∀ i, ‖T11 i i‖ < ‖S11 i i‖ := fun i => by
    have := hstab i
    rw [← hS11d, ← hT11d] at this
    exact this
  have hdY : ∀ i, ‖((Uᴴ * B * V).submatrix e e).toBlocks₂₂ i i‖ <
      ‖((Uᴴ * A * V).submatrix e e).toBlocks₂₂ i i‖ := fun i => by
    have := hunst i
    rw [← hS22d, ← hT22d] at this
    exact this
  have hS11 : IsUnit S11.det := fn_2 hS11u hdW
  refine ⟨fun hV11 => ⟨eq_3_6 hPl hSe hTe hV11 hS11, klein_stable hS11u hT11u hdW hV11⟩,
    fun h hy hsol hst => ?_⟩
  obtain ⟨h1, h2, h3⟩ := klein_unique hSe hTe hVu hS22u hT22u hdY hsol hst
  exact ⟨h1, h2, h3 hS11⟩

end HM.PerturbationSolutions
