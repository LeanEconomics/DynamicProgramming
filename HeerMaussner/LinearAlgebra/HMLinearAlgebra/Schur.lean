/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.Eigenvalues
import DifferenceEquations.QZ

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
