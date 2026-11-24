/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Data.Prod.Lex
import HMPerturbationSolutions.SecondOrder
import HMPerturbationSolutions.Sylvester

/-!
# Unique solvability of the second- and third-order systems

HM, (3.42), (3.45), (3.55a), (3.59), pp. 134–142, beyond the text (proposal decision 5): the
book solves these linear systems but never states when they have a unique solution. Stacking
the unknowns as `R = [h^y_ww; h^x_ww]` (rows indexed by `(Y ⊕ X) × W`), (3.42) reads
`(G₁ ⊗ I)R + (G₂ ⊗ C₂ᵀ)RC₂ = −A₁` with `G₁ = [g_y, g_x' + g_y'h^y_x]`, `G₂ = [g_y', 0]`
(`eq_3_42_stacked`), and (3.55a) the same with `C₂ᵀ ⊗ C₂ᵀ` in place of `C₂ᵀ`.

* A row recursion for orders given by an injective map into a well-founded linear order
  (`gsylb_homog`), and the Kronecker product of block triangular matrices is block triangular
  for the lexicographic order (`kron_blockTriangular`).
* **Solvability through Kronecker spectra** (`kron_sylvester_injective`,
  `kron_sylvester_bijective`): if `PG₁V = T`, `PG₂V = S` are triangular (a QZ form),
  `M⁻¹KM = K'` and `N⁻¹C₂N = T_C` are triangular, and `sᵢᵢk'ₐₐ(T_C)_cc + tᵢᵢ ≠ 0` for all
  `i, a, c`, then `R ↦ (G₁ ⊗ I)R + (G₂ ⊗ K)RC₂` is bijective.
* In terms of eigenvalues (`kron_sylvester_eigen`): with `K = C₂ᵀ`, the system (3.42) has a unique
  solution if `sᵢᵢλμ + tᵢᵢ ≠ 0` for every diagonal pair `(sᵢᵢ, tᵢᵢ)` of a QZ form of `(G₂, G₁)` and
  all eigenvalues `λ`, `μ` of `C₂ = h^w_w` (`eq_3_42_unique`); for (3.55a) the condition is
  `sᵢᵢλμν + tᵢᵢ ≠ 0` (`eq_3_55_unique`).
-/

namespace HM.PerturbationSolutions

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

/-- HM, p. 130 (general order): if `S`, `T` are block triangular for an injective `b` into a
well-founded linear order and every `sᵢᵢR − tᵢᵢI` is invertible, `SΦR − TΦ = 0` forces
`Φ = 0`. -/
theorem gsylb_homog {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [LinearOrder α]
    [WellFoundedGT α] {b : ι → α} (hb : Function.Injective b) {S T : Matrix ι ι K}
    (hS : S.BlockTriangular b) (hT : T.BlockTriangular b) {R : Matrix κ κ K}
    (hunit : ∀ i, IsUnit (S i i • R - T i i • (1 : Matrix κ κ K))) {Φ : Matrix ι κ K}
    (h : S * Φ * R - T * Φ = 0) : Φ = 0 := by
  have key : ∀ a : α, ∀ i, b i = a → Φ i = 0 := by
    intro a
    induction a using WellFoundedGT.induction with
    | _ a ih =>
      intro i hi
      have hrow : (S * Φ * R - T * Φ) i = Φ i ᵥ* (S i i • R - T i i • (1 : Matrix κ κ K)) := by
        funext l
        rw [vecMul_sub, vecMul_smul, vecMul_smul, vecMul_one]
        simp only [Matrix.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_apply]
        rw [show (∑ j, (∑ m, S i m * Φ m j) * R j l) = ∑ m, S i m * (Φ m ᵥ* R) l by
          simp only [vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rcases lt_or_gt_of_ne (fun h' => hji (hb h')) with hlt | hgt
          · rw [hS hlt, hT hlt, zero_mul, zero_mul, sub_zero]
          · rw [ih (b j) (hi ▸ hgt) j rfl]
            simp
        · intro hi'
          exact absurd (Finset.mem_univ i) hi'
      rw [h] at hrow
      exact gsyl_vecMul_eq_zero (hunit i) hrow.symm
  funext i
  exact key (b i) i rfl

/-- The Kronecker product of block triangular matrices is block triangular for the lexicographic
order of the pairs. -/
theorem kron_blockTriangular {ι κ α β : Type*} [LinearOrder α] [LinearOrder β] {b1 : ι → α}
    {b2 : κ → β} {A : Matrix ι ι K} {B : Matrix κ κ K} (hA : A.BlockTriangular b1)
    (hB : B.BlockTriangular b2) :
    (A ⊗ₖ B).BlockTriangular fun p => toLex (b1 p.1, b2 p.2) := by
  rintro ⟨i, a⟩ ⟨j, c⟩ h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rw [kronecker_apply]
  rcases h with h | ⟨h1, h2⟩
  · rw [hA h, zero_mul]
  · rw [hB h2, mul_zero]

/-- **Solvability through Kronecker spectra** (beyond the text; HM, (3.42) and (3.55a)): if
`PG₁V = T` and `PG₂V = S` are block triangular, `M⁻¹K M = K'` is block triangular,
`N⁻¹C₂N = T_C` is upper triangular, and `sᵢᵢk'ₐₐ(T_C)_cc + tᵢᵢ ≠ 0` for all `i`, `a`, `c`, then
`R ↦ (G₁ ⊗ I)R + (G₂ ⊗ K)RC₂` is injective. -/
theorem kron_sylvester_injective {ι κ ω α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ω] [DecidableEq ω] [LinearOrder ω] [LinearOrder α] [Finite α]
    [LinearOrder β] [Finite β] {b1 : ι → α} {b2 : κ → β} (hb1 : Function.Injective b1)
    (hb2 : Function.Injective b2) {G1 G2 P V T S : Matrix ι ι K} {Km M Kt : Matrix κ κ K}
    {C2 N Tc : Matrix ω ω K} (hV : IsUnit V.det) (hM : IsUnit M.det)
    (hN : IsUnit N.det) (hT : P * G1 * V = T) (hS : P * G2 * V = S) (hK : M⁻¹ * Km * M = Kt)
    (hC : N⁻¹ * C2 * N = Tc) (hTb : T.BlockTriangular b1) (hSb : S.BlockTriangular b1)
    (hKb : Kt.BlockTriangular b2) (hTc : Tc.IsUpperTriangular)
    (hcond : ∀ i a c, S i i * Kt a a * Tc c c + T i i ≠ 0) :
    Function.Injective fun R : Matrix (ι × κ) ω K =>
      (G1 ⊗ₖ (1 : Matrix κ κ K)) * R + (G2 ⊗ₖ Km) * R * C2 := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  intro R1 R2 h12
  set R := R1 - R2 with hRdef
  have h12' : (G1 ⊗ₖ (1 : Matrix κ κ K)) * R1 + (G2 ⊗ₖ Km) * R1 * C2 =
      (G1 ⊗ₖ (1 : Matrix κ κ K)) * R2 + (G2 ⊗ₖ Km) * R2 * C2 := h12
  have h0 : (G1 ⊗ₖ (1 : Matrix κ κ K)) * R + (G2 ⊗ₖ Km) * R * C2 = 0 := by
    rw [← sub_eq_zero] at h12'
    rw [hRdef, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, ← h12']
    abel
  -- the transformed unknown
  set Rt := (V⁻¹ ⊗ₖ M⁻¹) * R * N with hRt
  have hVM : (V ⊗ₖ M) * (V⁻¹ ⊗ₖ M⁻¹) = 1 := by
    rw [← mul_kronecker_mul, mul_nonsing_inv _ hV, mul_nonsing_inv _ hM, one_kronecker_one]
  have hR : R = (V ⊗ₖ M) * Rt * N⁻¹ := by
    rw [hRt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVM, Matrix.one_mul, Matrix.mul_assoc,
      mul_nonsing_inv _ hN, Matrix.mul_one]
  have e1 : (P ⊗ₖ M⁻¹) * (G1 ⊗ₖ (1 : Matrix κ κ K)) * (V ⊗ₖ M) = T ⊗ₖ (1 : Matrix κ κ K) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hT, Matrix.mul_one, nonsing_inv_mul _ hM]
  have e2 : (P ⊗ₖ M⁻¹) * (G2 ⊗ₖ Km) * (V ⊗ₖ M) = S ⊗ₖ Kt := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hS, hK]
  have a1 : (T ⊗ₖ (1 : Matrix κ κ K)) * Rt =
      (P ⊗ₖ M⁻¹) * (G1 ⊗ₖ (1 : Matrix κ κ K)) * R * N := by
    rw [← e1, hRt]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V ⊗ₖ M) (V⁻¹ ⊗ₖ M⁻¹), hVM, Matrix.one_mul]
  have a2 : (S ⊗ₖ Kt) * Rt * Tc = (P ⊗ₖ M⁻¹) * (G2 ⊗ₖ Km) * R * C2 * N := by
    conv_rhs => rw [hR]
    rw [← e2, ← hC]
    simp only [Matrix.mul_assoc]
  have htr : (S ⊗ₖ Kt) * Rt * Tc - (-(T ⊗ₖ (1 : Matrix κ κ K))) * Rt = 0 := by
    rw [Matrix.neg_mul, sub_neg_eq_add, a1, a2]
    calc (P ⊗ₖ M⁻¹) * (G2 ⊗ₖ Km) * R * C2 * N + (P ⊗ₖ M⁻¹) * (G1 ⊗ₖ (1 : Matrix κ κ K)) * R * N
        = (P ⊗ₖ M⁻¹) * ((G1 ⊗ₖ (1 : Matrix κ κ K)) * R + (G2 ⊗ₖ Km) * R * C2) * N := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hb : Function.Injective fun p : ι × κ => toLex (b1 p.1, b2 p.2) := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    simp only [toLex_inj, Prod.mk.injEq] at h
    rw [hb1 h.1, hb2 h.2]
  have hunit : ∀ x : ι × κ, IsUnit ((S ⊗ₖ Kt) x x • Tc -
      (-(T ⊗ₖ (1 : Matrix κ κ K))) x x • (1 : Matrix ω ω K)) := by
    rintro ⟨i, a⟩
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have htri : ((S ⊗ₖ Kt) (i, a) (i, a) • Tc -
        (-(T ⊗ₖ (1 : Matrix κ κ K))) (i, a) (i, a) • (1 : Matrix ω ω K)).IsUpperTriangular :=
      fun c d hcd => by
        have hne : c ≠ d := (ne_of_lt (show d < c from hcd)).symm
        simp [Matrix.sub_apply, Matrix.one_apply_ne hne, hTc hcd]
    rw [det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    intro c _
    simp only [Matrix.sub_apply, Matrix.smul_apply, kronecker_apply, Matrix.neg_apply,
      one_apply_eq, mul_one, smul_eq_mul, sub_neg_eq_add]
    exact hcond i a c
  have hz := gsylb_homog hb (kron_blockTriangular hSb hKb)
    (kron_blockTriangular hTb blockTriangular_one).neg hunit htr
  have hR0 : R = 0 := by rw [hR, hz, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.1 hR0

/-- HM, (3.42) and (3.55a): the operator `R ↦ (G₁ ⊗ I)R + (G₂ ⊗ K)RC₂` as a linear map. -/
def kronOp {ι κ ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ω]
    (G1 G2 : Matrix ι ι K) (Km : Matrix κ κ K) (C2 : Matrix ω ω K) :
    Matrix (ι × κ) ω K →ₗ[K] Matrix (ι × κ) ω K where
  toFun R := (G1 ⊗ₖ (1 : Matrix κ κ K)) * R + (G2 ⊗ₖ Km) * R * C2
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add]

/-- **Solvability through Kronecker spectra** (beyond the text): under the conditions of
`kron_sylvester_injective` the system `(G₁ ⊗ I)R + (G₂ ⊗ K)RC₂ = C` has exactly one solution for
every right-hand side `C`. -/
theorem kron_sylvester_bijective {ι κ ω α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ω] [DecidableEq ω] [LinearOrder ω] [LinearOrder α] [Finite α]
    [LinearOrder β] [Finite β] {b1 : ι → α} {b2 : κ → β} (hb1 : Function.Injective b1)
    (hb2 : Function.Injective b2) {G1 G2 P V T S : Matrix ι ι K} {Km M Kt : Matrix κ κ K}
    {C2 N Tc : Matrix ω ω K} (hV : IsUnit V.det) (hM : IsUnit M.det) (hN : IsUnit N.det)
    (hT : P * G1 * V = T) (hS : P * G2 * V = S) (hK : M⁻¹ * Km * M = Kt)
    (hC : N⁻¹ * C2 * N = Tc) (hTb : T.BlockTriangular b1) (hSb : S.BlockTriangular b1)
    (hKb : Kt.BlockTriangular b2) (hTc : Tc.IsUpperTriangular)
    (hcond : ∀ i a c, S i i * Kt a a * Tc c c + T i i ≠ 0) :
    Function.Bijective (kronOp G1 G2 Km C2) := by
  have hinj : Function.Injective (kronOp G1 G2 Km C2) :=
    kron_sylvester_injective hb1 hb2 hV hM hN hT hS hK hC hTb hSb hKb hTc hcond
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A diagonal entry of `M⁻¹AM` (upper triangular) is an eigenvalue of `A`. -/
theorem kron_diag_eig {m : ℕ} {A M Tt : Matrix (Fin m) (Fin m) ℂ} (hM : IsUnit M.det)
    (h : M⁻¹ * A * M = Tt) (hTt : Tt.IsUpperTriangular) (a : Fin m) :
    (Tt a a • (1 : Matrix (Fin m) (Fin m) ℂ) - A).det = 0 := by
  have hA : A = M * Tt * M⁻¹ := by
    rw [← h]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.one_mul]
    rw [Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
  exact syl_schur_diag_eig ((isUnit_iff_isUnit_det M).2 hM) hA hTt a

/-- An eigenvalue of `Aᵀ` is an eigenvalue of `A`. -/
theorem kron_eig_transpose {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {lam : ℂ}
    (h : (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - Aᵀ).det = 0) :
    (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - A).det = 0 := by
  rw [← det_transpose, transpose_sub, transpose_smul, transpose_one]
  exact h

/-- **HM, (3.42)**, p. 134 (beyond the text): the second-order system, in the stacked form
`(G₁ ⊗ I)R + (G₂ ⊗ C₂ᵀ)RC₂ = −A₁` (`eq_3_42_stacked`), has exactly one solution if, for a QZ
form `PG₁V = T`, `PG₂V = S` and every pair of eigenvalues `λ`, `μ` of `C₂ = h^w_w`,
`sᵢᵢλμ + tᵢᵢ ≠ 0`. -/
theorem eq_3_42_unique {n m : ℕ} {G1 G2 P V T S : Matrix (Fin n) (Fin n) ℂ}
    {C2 M N Tm Tc : Matrix (Fin m) (Fin m) ℂ} (hV : IsUnit V.det) (hM : IsUnit M.det)
    (hN : IsUnit N.det) (hT : P * G1 * V = T) (hS : P * G2 * V = S) (hK : M⁻¹ * C2ᵀ * M = Tm)
    (hC : N⁻¹ * C2 * N = Tc) (hTu : T.IsUpperTriangular) (hSu : S.IsUpperTriangular)
    (hTm : Tm.IsUpperTriangular) (hTc : Tc.IsUpperTriangular)
    (hspec : ∀ i (lam mu : ℂ), (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - C2).det = 0 →
      (mu • (1 : Matrix (Fin m) (Fin m) ℂ) - C2).det = 0 → S i i * lam * mu + T i i ≠ 0) :
    Function.Bijective (kronOp G1 G2 C2ᵀ C2) :=
  kron_sylvester_bijective (b1 := id) (b2 := id) Function.injective_id Function.injective_id
    hV hM hN hT hS hK hC hTu hSu hTm hTc fun i a c =>
      hspec i _ _ (kron_eig_transpose (kron_diag_eig hM hK hTm a)) (kron_diag_eig hN hC hTc c)

/-- **HM, (3.55a)**, p. 139 (beyond the text): the third-order system, stacked as
`(G₁ ⊗ I)R + (G₂ ⊗ C₂ᵀ ⊗ C₂ᵀ)RC₂ = −∑Pᵢ`, has exactly one solution if `sᵢᵢλμν + tᵢᵢ ≠ 0` for
every diagonal pair of a QZ form of `(G₂, G₁)` and all eigenvalues `λ`, `μ`, `ν` of `C₂`. -/
theorem eq_3_55_unique {n m : ℕ} {G1 G2 P V T S : Matrix (Fin n) (Fin n) ℂ}
    {C2 M N Tm Tc : Matrix (Fin m) (Fin m) ℂ} (hV : IsUnit V.det) (hM : IsUnit M.det)
    (hN : IsUnit N.det) (hT : P * G1 * V = T) (hS : P * G2 * V = S) (hK : M⁻¹ * C2ᵀ * M = Tm)
    (hC : N⁻¹ * C2 * N = Tc) (hTu : T.IsUpperTriangular) (hSu : S.IsUpperTriangular)
    (hTm : Tm.IsUpperTriangular) (hTc : Tc.IsUpperTriangular)
    (hspec : ∀ i (lam mu nu : ℂ), (lam • (1 : Matrix (Fin m) (Fin m) ℂ) - C2).det = 0 →
      (mu • (1 : Matrix (Fin m) (Fin m) ℂ) - C2).det = 0 →
      (nu • (1 : Matrix (Fin m) (Fin m) ℂ) - C2).det = 0 → S i i * (lam * mu) * nu + T i i ≠ 0) :
    Function.Bijective (kronOp G1 G2 (C2ᵀ ⊗ₖ C2ᵀ) C2) := by
  have hMM : (M⁻¹ ⊗ₖ M⁻¹) * (M ⊗ₖ M) = 1 := by
    rw [← mul_kronecker_mul, nonsing_inv_mul _ hM, one_kronecker_one]
  have hMMu : IsUnit (M ⊗ₖ M).det := isUnit_det_of_left_inverse hMM
  have hinv : (M ⊗ₖ M)⁻¹ = M⁻¹ ⊗ₖ M⁻¹ := inv_eq_left_inv hMM
  have hK2 : (M ⊗ₖ M)⁻¹ * (C2ᵀ ⊗ₖ C2ᵀ) * (M ⊗ₖ M) = Tm ⊗ₖ Tm := by
    rw [hinv, ← mul_kronecker_mul, ← mul_kronecker_mul, hK]
  refine kron_sylvester_bijective (b1 := id) (b2 := fun p => toLex (p.1, p.2))
    Function.injective_id (fun p q h => by simpa using h) hV hMMu hN hT hS hK2 hC hTu hSu
    (kron_blockTriangular hTm hTm) hTc fun i a c => ?_
  rw [kronecker_apply]
  exact hspec i _ _ _ (kron_eig_transpose (kron_diag_eig hM hK hTm a.1))
    (kron_eig_transpose (kron_diag_eig hM hK hTm a.2)) (kron_diag_eig hN hC hTc c)

/-- **HM, (3.42) and (3.45a)**, p. 134: stacking `R = [h^y_ww; h^x_ww]` (rows `(Y ⊕ X) × W`),
`B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww = (G₁ ⊗ I)R + (G₂ ⊗ C₂ᵀ)RC₂` with
`G₁ = [g_y, g_x' + g_y'h^y_x]` and `G₂ = [g_y', 0]`. -/
theorem eq_3_42_stacked {X Y E W : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype W]
    [DecidableEq W]
    (gy gy' : Matrix E Y ℝ) (gx' : Matrix E X ℝ) (hyx : Matrix Y X ℝ) (C2 : Matrix W W ℝ)
    (Hy : Matrix (Y × W) W ℝ) (Hx : Matrix (X × W) W ℝ) :
    (fromCols gy (gx' + gy' * hyx) ⊗ₖ (1 : Matrix W W ℝ)) *
        (fromRows Hy Hx).submatrix (Equiv.sumProdDistrib Y X W) id +
      (fromCols gy' (0 : Matrix E X ℝ) ⊗ₖ C2ᵀ) *
        (fromRows Hy Hx).submatrix (Equiv.sumProdDistrib Y X W) id * C2 =
      (gy ⊗ₖ (1 : Matrix W W ℝ)) * Hy +
        (gy' ⊗ₖ (1 : Matrix W W ℝ)) * (((1 : Matrix Y Y ℝ) ⊗ₖ C2ᵀ) * Hy * C2) +
        ((gx' ⊗ₖ (1 : Matrix W W ℝ)) + (gy' ⊗ₖ (1 : Matrix W W ℝ)) * (hyx ⊗ₖ (1 : Matrix W W ℝ))) *
          Hx := by
  have hsplit : ∀ (A : Matrix E Y ℝ) (B : Matrix E X ℝ) (D : Matrix W W ℝ),
      (fromCols A B ⊗ₖ D) * (fromRows Hy Hx).submatrix (Equiv.sumProdDistrib Y X W) id =
        (A ⊗ₖ D) * Hy + (B ⊗ₖ D) * Hx := fun A B D => by
    ext ⟨e, j⟩ k
    simp only [mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, kronecker_apply,
      submatrix_apply, id, Matrix.add_apply, fromCols_apply_inl, fromCols_apply_inr,
      Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right, fromRows_apply_inl,
      fromRows_apply_inr]
  rw [hsplit, hsplit, zero_kronecker, Matrix.zero_mul, add_zero,
    show gy' ⊗ₖ C2ᵀ = (gy' ⊗ₖ (1 : Matrix W W ℝ)) * ((1 : Matrix Y Y ℝ) ⊗ₖ C2ᵀ) by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    show (gx' + gy' * hyx) ⊗ₖ (1 : Matrix W W ℝ) =
      gx' ⊗ₖ (1 : Matrix W W ℝ) + (gy' ⊗ₖ (1 : Matrix W W ℝ)) * (hyx ⊗ₖ (1 : Matrix W W ℝ)) by
      rw [add_kronecker, ← mul_kronecker_mul, Matrix.mul_one]]
  simp only [Matrix.mul_assoc]
  abel

end HM.PerturbationSolutions
