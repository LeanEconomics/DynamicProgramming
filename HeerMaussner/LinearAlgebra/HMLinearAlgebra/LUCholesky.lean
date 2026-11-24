/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.QuadraticForms
import AKMMQuantitativeMethods.Cholesky
import Mathlib.LinearAlgebra.Matrix.Block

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
