/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.LUCholesky
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fintype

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
