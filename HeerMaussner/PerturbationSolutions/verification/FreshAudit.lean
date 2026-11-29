import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import HMLinearAlgebra.Schur
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecificLimits.Normed
import HMLinearAlgebra.QZ
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import HMLinearAlgebra.QR
import Mathlib.Basic.Real.Basic
import HMPerturbationTools.ChainRules
import HMPerturbationTools.Canonical
import Mathlib.Data.Prod.Lex
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Sylvester equations and the row recursion (3.29)

HM, §3.2.4, (3.22) and (3.28)–(3.29), pp. 128–130. The equations that determine the stochastic
part `Φ` of the first-order solution, and (as the same algebra) the uniqueness argument behind
Klein's method in `Klein.lean`.

* `IsStableMat H`: every root `μ` of `|μI − H| = 0` lies inside the unit circle
  (`isStableMat_zero`: a concrete instance).
* The generalised equation `SΦR − TΦ = Q` (3.28) with `S`, `T` upper triangular (`gsylOp`):
  row `i` reads `φᵢ(sᵢᵢR − tᵢᵢI) + ∑_{j>i}(sᵢⱼφⱼR − tᵢⱼφⱼ)` (`gsyl_row`); if every
  `sᵢᵢR − tᵢᵢI` is invertible the equation has exactly one solution (`gsyl_injective`,
  `gsyl_existsUnique`), given row by row from the last row upwards by (3.29) (`eq_3_29`).
* The condition: the book asks only that `sᵢᵢ`, `tᵢᵢ` are not both zero, which does not suffice
  (`eq_3_29_printed_condition_false`); under the maintained assumptions `|tᵢᵢ| > |sᵢᵢ|` and
  `R` stable it holds (`gsyl_unit_of_stable`).
* The Sylvester equation (3.22): the derivation gives `ΦR = S̄_vvΦ + Q̄_v` (`eq_3_22`); the
  printed `RΦ = S̄_vvΦ + Q̄_v` is a different equation (`eq_3_22_printed_false`); the vec form
  `(Rᵀ ⊗ I − I ⊗ S̄_vv) vec Φ = vec Q̄_v` (`eq_3_22_vec`) and that of (3.28)
  (`eq_3_28_vec`);
  with `S̄_vv` invertible (3.28) is a Sylvester equation (`eq_3_28_sylvester`).
* Solvability through spectra (beyond the text): `ΦR − SΦ = Q` has a unique solution for every
  `Q` iff `S` and `R` have no common eigenvalue (`sylvester_bijective_iff`), equivalently iff
  the Kronecker matrix `Rᵀ ⊗ I − I ⊗ S` is invertible (`sylvester_kron_isUnit_iff`).

**Corrections.** (3.22) prints `RΦ` for `ΦR`; the MATLAB call `sylvester(R,Svv,Qv)` solves
`RX + XS̄_vv = Q̄_v`, not (3.22). The solvability condition of the recursion (3.29) is that every
`sᵢᵢR − tᵢᵢI` is invertible, not merely `(sᵢᵢ, tᵢᵢ) ≠ (0, 0)`.
-/

namespace HM.PerturbationSolutions

open Matrix
open scoped Kronecker

/-- HM, p. 122: a square matrix `H` is stable if every root `μ` of `|μI − H| = 0` lies inside
the unit circle. -/
def IsStableMat {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : Prop :=
  ∀ μ : ℂ, (μ • (1 : Matrix n n ℂ) - H).det = 0 → ‖μ‖ < 1

/-- The zero matrix is stable (a concrete instance of `IsStableMat`). -/
theorem isStableMat_zero {n : Type*} [Fintype n] [DecidableEq n] :
    IsStableMat (0 : Matrix n n ℂ) := by
  intro μ h
  rw [sub_zero, det_smul, det_one, mul_one] at h
  rw [eq_zero_of_pow_eq_zero h, norm_zero]
  exact zero_lt_one

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
  [DecidableEq κ]

/-- HM, (3.28), p. 129: the generalised Sylvester operator `Φ ↦ SΦR − TΦ`. -/
def gsylOp (S T : Matrix ι ι K) (R : Matrix κ κ K) : Matrix ι κ K →ₗ[K] Matrix ι κ K where
  toFun Φ := S * Φ * R - T * Φ
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

omit [Fintype κ] [DecidableEq κ] in
/-- A sum over a linear order whose terms below `i` vanish splits into the term `i` and the
terms above `i`. -/
theorem gsyl_sum_split {M : Type*} [AddCommMonoid M] (f : ι → M) (i : ι)
    (hf : ∀ j, j < i → f j = 0) :
    ∑ j, f j = f i + ∑ j ∈ Finset.univ.filter (fun j => i < j), f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ne_of_gt hj
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj'
    exact hf j (lt_of_le_of_ne hj' hj)

/-- HM, p. 130: row `i` of `SΦR − TΦ` for upper triangular `S`, `T` is
`φᵢ(sᵢᵢR − tᵢᵢI) + ∑_{j>i}(sᵢⱼφⱼR − tᵢⱼφⱼ)`. -/
theorem gsyl_row {S T : Matrix ι ι K} (hS : S.IsUpperTriangular) (hT : T.IsUpperTriangular)
    (R : Matrix κ κ K) (Φ : Matrix ι κ K) (i : ι) :
    (S * Φ * R - T * Φ) i = Φ i ᵥ* (S i i • R - T i i • (1 : Matrix κ κ K)) +
      ∑ j ∈ Finset.univ.filter (fun j => i < j), (S i j • (Φ j ᵥ* R) - T i j • Φ j) := by
  have hsplit := gsyl_sum_split (fun j => S i j • (Φ j ᵥ* R) - T i j • Φ j) i
    (fun j hj => by simp [hS hj, hT hj])
  have hrow : (S * Φ * R - T * Φ) i = ∑ j, (S i j • (Φ j ᵥ* R) - T i j • Φ j) := by
    funext l
    rw [Matrix.sub_apply, Finset.sum_apply]
    simp only [Matrix.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [hrow, hsplit, vecMul_sub, vecMul_smul, vecMul_smul, vecMul_one]

/-- Invertible `M`: `vM = 0` forces `v = 0`. -/
theorem gsyl_vecMul_eq_zero {M : Matrix κ κ K} (hM : IsUnit M) {v : κ → K}
    (h : v ᵥ* M = 0) : v = 0 := by
  have hd : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM
  calc v = v ᵥ* M ᵥ* M⁻¹ := by rw [vecMul_vecMul, mul_nonsing_inv M hd, vecMul_one]
    _ = 0 := by rw [h, zero_vecMul]

/-- HM, p. 130: if every `sᵢᵢR − tᵢᵢI` is invertible, `SΦR − TΦ = 0` forces `Φ = 0`
(induction from the last row upwards). -/
theorem gsyl_homog {S T : Matrix ι ι K} (hS : S.IsUpperTriangular) (hT : T.IsUpperTriangular)
    {R : Matrix κ κ K} (hunit : ∀ i, IsUnit (S i i • R - T i i • (1 : Matrix κ κ K)))
    {Φ : Matrix ι κ K} (h : S * Φ * R - T * Φ = 0) : Φ = 0 := by
  have key : ∀ i, Φ i = 0 := by
    intro i
    induction i using WellFoundedGT.induction with
    | _ x ih =>
      have hr := gsyl_row hS hT R Φ x
      rw [h] at hr
      have hsum : ∑ j ∈ Finset.univ.filter (fun j => x < j),
          (S x j • (Φ j ᵥ* R) - T x j • Φ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [ih j hj, zero_vecMul, smul_zero, smul_zero, sub_zero]
      rw [hsum, add_zero] at hr
      exact gsyl_vecMul_eq_zero (hunit x) hr.symm
  funext i
  exact key i

/-- HM, p. 130: under the invertibility of every `sᵢᵢR − tᵢᵢI`, the operator `Φ ↦ SΦR − TΦ` is
injective. -/
theorem gsyl_injective {S T : Matrix ι ι K} (hS : S.IsUpperTriangular)
    (hT : T.IsUpperTriangular) {R : Matrix κ κ K}
    (hunit : ∀ i, IsUnit (S i i • R - T i i • (1 : Matrix κ κ K))) :
    Function.Injective (gsylOp S T R) := by
  intro A B hAB
  have h : gsylOp S T R (A - B) = 0 := by rw [map_sub, hAB, sub_self]
  exact sub_eq_zero.1 (gsyl_homog hS hT hunit h)

/-- **HM, (3.28)–(3.29)**, p. 130: if every `sᵢᵢR − tᵢᵢI` is invertible, the equation
`SΦR − TΦ = Q` has exactly one solution `Φ` for every `Q`. -/
theorem gsyl_existsUnique {S T : Matrix ι ι K} (hS : S.IsUpperTriangular)
    (hT : T.IsUpperTriangular) {R : Matrix κ κ K}
    (hunit : ∀ i, IsUnit (S i i • R - T i i • (1 : Matrix κ κ K))) (Q : Matrix ι κ K) :
    ∃! Φ : Matrix ι κ K, S * Φ * R - T * Φ = Q := by
  have hinj := gsyl_injective hS hT hunit
  obtain ⟨Φ, hΦ⟩ := LinearMap.injective_iff_surjective.1 hinj Q
  exact ⟨Φ, hΦ, fun Ψ hΨ => hinj (hΨ.trans hΦ.symm)⟩

/-- **HM, (3.29)**, p. 130: the solution of `SΦR − TΦ = Q` satisfies, row by row,
`φᵢ = (qᵢ + ∑_{j>i}(tᵢⱼφⱼ − sᵢⱼφⱼR))(sᵢᵢR − tᵢᵢI)⁻¹`. -/
theorem eq_3_29 {S T : Matrix ι ι K} (hS : S.IsUpperTriangular) (hT : T.IsUpperTriangular)
    {R : Matrix κ κ K} (hunit : ∀ i, IsUnit (S i i • R - T i i • (1 : Matrix κ κ K)))
    {Φ Q : Matrix ι κ K} (h : S * Φ * R - T * Φ = Q) (i : ι) :
    Φ i = (Q i + ∑ j ∈ Finset.univ.filter (fun j => i < j), (T i j • Φ j - S i j • (Φ j ᵥ* R)))
      ᵥ* (S i i • R - T i i • (1 : Matrix κ κ K))⁻¹ := by
  have hr := gsyl_row hS hT R Φ i
  rw [h] at hr
  have hd : IsUnit (S i i • R - T i i • (1 : Matrix κ κ K)).det :=
    (isUnit_iff_isUnit_det _).1 (hunit i)
  have hsum : Q i + ∑ j ∈ Finset.univ.filter (fun j => i < j),
      (T i j • Φ j - S i j • (Φ j ᵥ* R)) = Φ i ᵥ* (S i i • R - T i i • (1 : Matrix κ κ K)) := by
    rw [hr, add_assoc, ← Finset.sum_add_distrib]
    simp only [sub_add_sub_cancel', sub_self, Finset.sum_const_zero, add_zero]
  rw [hsum, vecMul_vecMul, mul_nonsing_inv _ hd, vecMul_one]

/-- HM, p. 130, as printed: "not both `sₙₙ` and `tₙₙ` equal to zero" does not make (3.28)
solvable: with `s = 1`, `t = 1/2`, `R = 1/2` (`1 × 1`) the equation `SΦR − TΦ = 1` has no
solution. -/
theorem eq_3_29_printed_condition_false :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let T : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    (S 0 0 ≠ 0 ∨ T 0 0 ≠ 0) ∧ ¬ ∃ Φ : Matrix (Fin 1) (Fin 1) ℝ, S * Φ * R - T * Φ = 1 := by
  intro S T R
  refine ⟨Or.inl (by simp [S]), ?_⟩
  rintro ⟨Φ, hΦ⟩
  simp only [S, T, R, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    sub_self] at hΦ
  have h := congrFun (congrFun hΦ 0) 0
  simp at h

/-- HM, p. 130: under the maintained assumptions of §3.2.4 (`|tᵢᵢ| > |sᵢᵢ|`: an unstable or
infinite eigenvalue, and `R` stable), `sᵢᵢR − tᵢᵢI` is invertible. -/
theorem gsyl_unit_of_stable {R : Matrix κ κ ℂ} (hR : IsStableMat R) {s t : ℂ}
    (hst : ‖s‖ < ‖t‖) : IsUnit (s • R - t • (1 : Matrix κ κ ℂ)) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMv
  by_cases hs : s = 0
  · rw [hs, zero_smul] at hMv
    have ht : t ≠ 0 := by
      intro ht
      rw [hs, ht, norm_zero] at hst
      exact lt_irrefl _ hst
    exact hv ((smul_eq_zero.1 hMv.symm).resolve_left ht)
  · have hRv : R *ᵥ v = (t / s) • v := by
      rw [div_eq_inv_mul, mul_smul, ← hMv, smul_smul, inv_mul_cancel₀ hs, one_smul]
    have hdet' : ((t / s) • (1 : Matrix κ κ ℂ) - R).det = 0 := by
      refine exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
      rw [sub_mulVec, smul_mulVec, one_mulVec, hRv, sub_self]
    have h1 := hR _ hdet'
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs)] at h1
    exact lt_asymm hst h1

/-- **HM, (3.22)**, p. 128: `v_t = Φz_t` solves `E_tṽ_{t+1} = S̄_vvṽ_t + Q̄_vz_t` with
`E_tz_{t+1} = Rz_t`, i.e. `ΦRz = S̄_vvΦz + Q̄_vz` for every `z`, iff `ΦR = S̄_vvΦ + Q̄_v`. -/
theorem eq_3_22 {V Z : Type*} [Fintype V] [Fintype Z] (R : Matrix Z Z K)
    (S : Matrix V V K) (Φ Q : Matrix V Z K) :
    (∀ z : Z → K, Φ *ᵥ (R *ᵥ z) = S *ᵥ (Φ *ᵥ z) + Q *ᵥ z) ↔ Φ * R = S * Φ + Q := by
  classical
  constructor
  · intro h
    refine Matrix.toLin'.injective (LinearMap.ext fun z => ?_)
    simp only [Matrix.toLin'_apply, add_mulVec, ← mulVec_mulVec]
    exact h z
  · intro h z
    rw [mulVec_mulVec, h, add_mulVec, mulVec_mulVec]

/-- HM, (3.22), p. 128, as printed: `RΦ = S̄_vvΦ + Q̄_v` is not the equation derived above it:
`Φ = [[0, 1/2], [0, 0]]` solves `ΦR = S̄_vvΦ + Q̄_v` for `R = diag(1, 2)`, `S̄_vv = 0`,
`Q̄_v = [[0, 1], [0, 0]]`, but not the printed one. -/
theorem eq_3_22_printed_false :
    ∃ R S Q Φ : Matrix (Fin 2) (Fin 2) ℝ, Φ * R = S * Φ + Q ∧ R * Φ ≠ S * Φ + Q := by
  refine ⟨!![1, 0; 0, 2], 0, !![0, 1; 0, 0], !![0, 1 / 2; 0, 0], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [mul_apply, Fin.sum_univ_two] at this

/-- **HM, p. 128** (the vec form of (3.22), via (12.21c)):
`vec(ΦR − S̄_vvΦ) = (Rᵀ ⊗ I − I ⊗ S̄_vv) vec Φ`. -/
theorem eq_3_22_vec {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    (R : Matrix Z Z K) (S : Matrix V V K) (Φ : Matrix V Z K) :
    vec (Φ * R - S * Φ) =
      (Rᵀ ⊗ₖ (1 : Matrix V V K) - (1 : Matrix Z Z K) ⊗ₖ S) *ᵥ vec Φ := by
  rw [sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose,
    transpose_one, Matrix.one_mul, Matrix.mul_one, vec_sub]

/-- HM, (3.28), p. 129, in vec form: `vec(S̄_vvΦR − T̄_vvΦ) = (Rᵀ ⊗ S̄_vv − I ⊗ T̄_vv) vec Φ`. -/
theorem eq_3_28_vec {V Z : Type*} [Fintype V] [Fintype Z] [DecidableEq Z]
    (R : Matrix Z Z K) (S T : Matrix V V K) (Φ : Matrix V Z K) :
    vec (S * Φ * R - T * Φ) = (Rᵀ ⊗ₖ S - (1 : Matrix Z Z K) ⊗ₖ T) *ᵥ vec Φ := by
  rw [sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose,
    transpose_one, Matrix.mul_one, vec_sub]

/-- HM, p. 129 (corrected): if `S̄_vv` is invertible, (3.28) `S̄_vvΦR − T̄_vvΦ = Q̄_v` is the
Sylvester equation `ΦR − S̄_vv⁻¹T̄_vvΦ = S̄_vv⁻¹Q̄_v`
(printed as `ΦR − S_vv⁻¹T̄_yy = S_vv⁻¹Q̄_v`). -/
theorem eq_3_28_sylvester {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z]
    {S : Matrix V V K} (hS : IsUnit S.det) (T : Matrix V V K) (R : Matrix Z Z K)
    (Φ Q : Matrix V Z K) :
    S * Φ * R - T * Φ = Q ↔ Φ * R - S⁻¹ * T * Φ = S⁻¹ * Q := by
  constructor
  · intro h
    rw [← h, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hS,
      Matrix.one_mul, Matrix.mul_assoc S⁻¹ T]
  · intro h
    rw [← mul_nonsing_inv_cancel_left S Q hS, ← h, Matrix.mul_sub]
    simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.one_mul]

/-- HM, (3.22), p. 128: the Sylvester operator `Φ ↦ ΦR − SΦ`. -/
def sylOp {V Z : Type*} [Fintype V] [Fintype Z] (S : Matrix V V K) (R : Matrix Z Z K) :
    Matrix V Z K →ₗ[K] Matrix V Z K where
  toFun Φ := Φ * R - S * Φ
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- A diagonal entry of a Schur form `S = USchU⁻¹` is an eigenvalue of `S`. -/
theorem syl_schur_diag_eig {n : ℕ} {S U Sch : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnit U)
    (hS : S = U * Sch * U⁻¹) (hup : Sch.IsUpperTriangular) (i : Fin n) :
    (Sch i i • (1 : Matrix (Fin n) (Fin n) ℂ) - S).det = 0 := by
  have h1 : Sch i i • (1 : Matrix (Fin n) (Fin n) ℂ) - S =
      U * (Sch i i • (1 : Matrix (Fin n) (Fin n) ℂ) - Sch) * U⁻¹ := by
    have hU' : IsUnit U.det := (isUnit_iff_isUnit_det U).1 hU
    rw [hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      mul_nonsing_inv _ hU']
  have htri : (Sch i i • (1 : Matrix (Fin n) (Fin n) ℂ) - Sch).IsUpperTriangular :=
    fun a b hab => by
      have hne : a ≠ b := (ne_of_lt (show b < a from hab)).symm
      simp [Matrix.sub_apply, Matrix.one_apply_ne hne, hup hab]
  rw [h1, det_conj hU, det_of_isUpperTriangular htri]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- **Sylvester's theorem** (beyond the text; HM, p. 128): `ΦR − SΦ = Q` has a unique solution
for every `Q` iff `S` and `R` have no common eigenvalue. -/
theorem sylvester_bijective_iff {n : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Matrix (Fin n) (Fin n) ℂ) (R : Matrix Z Z ℂ) :
    Function.Bijective (sylOp S R) ↔
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - S).det = 0 →
        (μ • (1 : Matrix Z Z ℂ) - R).det ≠ 0 := by
  constructor
  · intro hb μ hS hR
    obtain ⟨u, hu, hSu⟩ := exists_mulVec_eq_zero_iff.2 hS
    obtain ⟨w, hw, hwR⟩ := exists_vecMul_eq_zero_iff.2 hR
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hSu
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at hwR
    have h0 : sylOp S R (vecMulVec u w) = sylOp S R 0 := by
      change vecMulVec u w * R - S * vecMulVec u w =
        (0 : Matrix (Fin n) Z ℂ) * R - S * (0 : Matrix (Fin n) Z ℂ)
      rw [vecMulVec_mul, mul_vecMulVec, ← hwR, ← hSu, Matrix.zero_mul, Matrix.mul_zero,
        sub_zero, sub_eq_zero]
      ext i j
      simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    have h1 := congrFun (congrFun (hb.1 h0) i) j
    rw [vecMulVec_apply] at h1
    exact mul_ne_zero hi hj h1
  · intro hdisj
    obtain ⟨U, Sch, hlen, hUU, hinv, hS, hup, -⟩ :=
      HM.LinearAlgebra.eq_12_33 S S.charpoly.roots.toList (Multiset.coe_toList _)
    have hU : IsUnit U := by
      have h : U⁻¹ * U = 1 := by rw [hinv, hUU]
      exact (isUnit_iff_isUnit_det U).2 (isUnit_det_of_left_inverse h)
    have hUd : IsUnit U.det := (isUnit_iff_isUnit_det U).1 hU
    have hinj : Function.Injective (sylOp S R) := by
      intro A B hAB
      have h0 : (U⁻¹ * (A - B)) * R - Sch * (U⁻¹ * (A - B)) = 0 := by
        have h1 : (A - B) * R - S * (A - B) = 0 := by
          have := congrArg (fun X => X) hAB
          change A * R - S * A = B * R - S * B at this
          rw [Matrix.sub_mul, Matrix.mul_sub, sub_sub_sub_comm, this, sub_self]
        have h2 : U⁻¹ * ((A - B) * R - S * (A - B)) = 0 := by rw [h1, Matrix.mul_zero]
        rw [hS, Matrix.mul_sub] at h2
        simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hUd, Matrix.one_mul] at h2
        rw [← h2]
        simp only [Matrix.mul_assoc]
      have hunit : ∀ i, IsUnit ((1 : Matrix (Fin n) (Fin n) ℂ) i i • R -
          Sch i i • (1 : Matrix Z Z ℂ)) := by
        intro i
        rw [one_apply_eq, one_smul, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        intro h
        refine hdisj (Sch i i) (syl_schur_diag_eig hU hS hup i) ?_
        rw [← neg_sub, det_neg, h, mul_zero]
      have h3 := gsyl_homog blockTriangular_one hup hunit (Φ := U⁻¹ * (A - B))
        (by rw [Matrix.one_mul]; exact h0)
      have h4 : A - B = U * (U⁻¹ * (A - B)) := by
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hUd, Matrix.one_mul]
      rw [h3, Matrix.mul_zero] at h4
      exact sub_eq_zero.1 h4
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **HM, p. 128** (beyond the text): the vec system of (3.22) has an invertible coefficient
matrix `Rᵀ ⊗ I − I ⊗ S` iff `S` and `R` have no common eigenvalue. -/
theorem sylvester_kron_isUnit_iff {n : ℕ} {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Matrix (Fin n) (Fin n) ℂ) (R : Matrix Z Z ℂ) :
    IsUnit (Rᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - (1 : Matrix Z Z ℂ) ⊗ₖ S) ↔
      ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - S).det = 0 →
        (μ • (1 : Matrix Z Z ℂ) - R).det ≠ 0 := by
  rw [← sylvester_bijective_iff, ← mulVec_injective_iff_isUnit]
  set M := Rᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) - (1 : Matrix Z Z ℂ) ⊗ₖ S
  have hvec : ∀ Φ : Matrix (Fin n) Z ℂ, M *ᵥ vec Φ = vec (sylOp S R Φ) := fun Φ =>
    (eq_3_22_vec R S Φ).symm
  have hsurj : Function.Surjective (vec : Matrix (Fin n) Z ℂ → Z × Fin n → ℂ) :=
    fun v => ⟨fun i j => v (j, i), rfl⟩
  constructor
  · intro hM
    have hinj : Function.Injective (sylOp S R) := by
      intro A B h
      refine vec_inj.1 (hM ?_)
      rw [hvec, hvec, h]
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · intro hb v w hvw
    obtain ⟨A, rfl⟩ := hsurj v
    obtain ⟨B, rfl⟩ := hsurj w
    rw [hvec, hvec] at hvw
    rw [hb.1 (vec_inj.1 hvw)]

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The BA model and Klein's QZ solution

HM, §3.2.1–§3.2.2, (3.1)–(3.6), pp. 120–122, and the Schur variant (3.10)–(3.13), pp. 124–125.

The linearised canonical model is `B E_t[w̄_{t+1}; ȳ_{t+1}] = A[w̄_t; ȳ_t]` (3.2). A first-order
solution `w̄_{t+1} = h^w_w w̄_t`, `ȳ_t = h^y_w w̄_t` solves it iff `B X h^w_w = A X` with
`X = [I; h^y_w]` (`ba_policy_iff`). Variables `w` and `y` are indexed by finite linear orders `W`,
`Y`; matrices on `W ⊕ Y` are split with `fromBlocks`. The QZ factorisation (3.3) enters through
`P = Uᴴ` and `V` with `PBV = [[S_ww, S_wy], [0, S_yy]]`, `PAV = [[T_ww, T_wy], [0, T_yy]]`.

* (3.2) from the linearised equations and the VAR (`eq_3_2`); the `z`-rows of `h^w_w` are
  `[0 R]`, so its first `n(x)` rows are `h^x_w` (`ba_z_rows`).
* Existence (3.6): if `V_ww` and `S_ww` are invertible, `h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` and
  `h^y_w = V_ywV_ww⁻¹` solve the model (`eq_3_6`).
* Footnote 2: `|sᵢᵢ| > |tᵢᵢ|` on the `w`-block makes `S_ww` invertible (`fn_2`); then `h^w_w` is
  stable (`klein_stable`).
* Footnote 3: a scalar `y_{t+1} = λy_t` with `|λ| > 1` has only the bounded solution `0`
  (`fn_3`).
* Uniqueness and nonexistence (pp. 122, beyond the text: Heiberger et al. 2015): if the
  `y`-block has `|tᵢᵢ| > |sᵢᵢ|` (unstable or infinite eigenvalues), every stable solution has
  `V_ww` invertible and equals the formulas (`klein_unique`); so if `V_ww` is singular there is
  no stable solution (`klein_no_solution`), and two QZ factorisations give the same solution
  (`klein_qz_independent`).
* Schur variant (3.10)–(3.13) for `E_t[w̄_{t+1}; v̄_{t+1}] = W[w̄_t; v̄_t]`:
  `h^w_w = T_wwS_wwT_ww⁻¹`,
  `h^v_w = T_vwT_ww⁻¹` (`eq_3_13`).
-/

namespace HM.PerturbationSolutions

open Matrix

variable {W Y Rw : Type*} [Fintype W] [DecidableEq W] [LinearOrder W] [Fintype Y]
  [DecidableEq Y] [LinearOrder Y] [Fintype Rw]

omit [LinearOrder W] [DecidableEq Y] [LinearOrder Y] [Fintype Rw] in
/-- HM, (3.1)–(3.2), pp. 120–121: the linear policy `w̄_{t+1} = h^w_w w̄_t`, `ȳ_t = h^y_w w̄_t`
solves `B[w̄_{t+1}; ȳ_{t+1}] = A[w̄_t; ȳ_t]` for every `w̄_t` iff
`B[I; h^y_w]h^w_w = A[I; h^y_w]`. -/
theorem ba_policy_iff (A B : Matrix Rw (W ⊕ Y) ℂ) (h : Matrix W W ℂ) (hy : Matrix Y W ℂ) :
    (∀ w : W → ℂ, B *ᵥ Sum.elim (h *ᵥ w) (hy *ᵥ (h *ᵥ w)) = A *ᵥ Sum.elim w (hy *ᵥ w)) ↔
      B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy := by
  have key : ∀ (M : Matrix Rw (W ⊕ Y) ℂ) (v : W → ℂ),
      M *ᵥ Sum.elim v (hy *ᵥ v) = (M * fromRows (1 : Matrix W W ℂ) hy) *ᵥ v := fun M v => by
    rw [← mulVec_mulVec, fromRows_mulVec, one_mulVec]
  constructor
  · intro hall
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← mulVec_mulVec, ← key, ← key]
    exact hall w
  · intro heq w
    rw [key, key, mulVec_mulVec, heq]

omit [Fintype W] [DecidableEq W] [LinearOrder W] [Fintype Y] [DecidableEq Y] [LinearOrder Y]
  [Fintype Rw] in
/-- Two `Sum.elim` functions agree iff both parts agree. -/
theorem ba_sum_elim_eq {α β γ : Type*} (a c : α → γ) (b d : β → γ) :
    Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d :=
  ⟨fun h => ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩,
    fun h => by rw [h.1, h.2]⟩

omit [DecidableEq W] [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- **HM, (3.2)**, p. 121: with `w = (x, z)`, the BA model
`B[x'; z'; y'] = A[x; z; y]`, `A = [[−g_x, −g_z, −g_y], [0, R, 0]]`,
`B = [[g_x', g_z', g_y'], [0, I, 0]]`, holds iff the linearised equations
`g_x'x' + g_z'z' + g_y'y' + g_x x + g_z z + g_y y = 0` hold and `z' = Rz` (`z' = E_t z_{t+1}`). -/
theorem eq_3_2 {X Z E : Type*} [Fintype X] [Fintype Z] [DecidableEq Z]
    (gx' gx : Matrix E X ℂ) (gz' gz : Matrix E Z ℂ) (gy' gy : Matrix E Y ℂ) (R : Matrix Z Z ℂ)
    (x' x : X → ℂ) (z' z : Z → ℂ) (y' y : Y → ℂ) :
    fromBlocks (fromCols gx' gz') gy' (fromCols 0 (1 : Matrix Z Z ℂ)) 0 *ᵥ
        Sum.elim (Sum.elim x' z') y' =
        fromBlocks (fromCols (-gx) (-gz)) (-gy) (fromCols 0 R) 0 *ᵥ Sum.elim (Sum.elim x z) y ↔
      gx' *ᵥ x' + gz' *ᵥ z' + gy' *ᵥ y' + gx *ᵥ x + gz *ᵥ z + gy *ᵥ y = 0 ∧ z' = R *ᵥ z := by
  rw [fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, zero_mulVec,
    one_mulVec, zero_add, add_zero, neg_mulVec, ba_sum_elim_eq]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h1
    rw [h1]
    abel
  · intro h1
    rw [← sub_eq_zero, ← h1]
    abel

omit [DecidableEq W] [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- HM, p. 122: in a solution of the BA model the `z`-rows of `h^w_w` are `[0 R]`, since the
second part of `w̄_{t+1}` is `E_tz_{t+1} = Rz_t`; the first `n(x)` rows form `h^x_w`. -/
theorem ba_z_rows {X Z E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (gx' gx : Matrix E X ℂ) (gz' gz : Matrix E Z ℂ) (gy' gy : Matrix E Y ℂ) (R : Matrix Z Z ℂ)
    (h : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) (hy : Matrix Y (X ⊕ Z) ℂ)
    (hsol : fromBlocks (fromCols gx' gz') gy' (fromCols 0 (1 : Matrix Z Z ℂ)) 0 *
      fromRows (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) hy * h =
      fromBlocks (fromCols (-gx) (-gz)) (-gy) (fromCols 0 R) 0 *
        fromRows (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) hy) :
    h.toRows₂ = fromCols 0 R := by
  have h2 := congrArg toRows₂ hsol
  rw [fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromRows_mul] at h2
  simp only [toRows₂_fromRows, Matrix.zero_mul, add_zero] at h2
  have e1 : (fromCols (0 : Matrix Z X ℂ) (1 : Matrix Z Z ℂ)) * (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ) *
      h = h.toRows₂ := by
    rw [Matrix.mul_one]
    ext i j
    simp [mul_apply, Fintype.sum_sum_type, toRows₂, fromCols, one_apply]
  rw [e1] at h2
  rw [h2, Matrix.mul_one]

omit [LinearOrder W] [DecidableEq Y] [LinearOrder Y] in
/-- **HM, (3.4)–(3.6)**, pp. 121–122 (Klein 2000): let `P` have a left inverse (`P = Uᴴ`) and
`PBV`, `PAV` be block upper triangular. If `V_ww` and `S_ww` are invertible, then
`h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` and `h^y_w = V_ywV_ww⁻¹` solve `B[I; h^y_w]h^w_w = A[I; h^y_w]`. -/
theorem eq_3_6 [DecidableEq Rw] {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {Pl : Matrix Rw (W ⊕ Y) ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hPl : Pl * P = 1) (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV11 : IsUnit V.toBlocks₁₁.det)
    (hS11 : IsUnit S11.det) :
    B * fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V.toBlocks₁₁⁻¹) *
        (V.toBlocks₁₁ * S11⁻¹ * T11 * V.toBlocks₁₁⁻¹) =
      A * fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V.toBlocks₁₁⁻¹) := by
  set V11 := V.toBlocks₁₁
  have hX : fromRows (1 : Matrix W W ℂ) (V.toBlocks₂₁ * V11⁻¹) =
      V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) := by
    conv_rhs => rw [← fromBlocks_toBlocks V]
    rw [fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero,
      mul_nonsing_inv _ hV11]
  have hcancel : ∀ M N : Matrix Rw W ℂ, P * M = P * N → M = N := fun M N h => by
    rw [← Matrix.one_mul M, ← Matrix.one_mul N, ← hPl, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have hBY : P * B * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) = fromRows (S11 * V11⁻¹) 0 := by
    rw [hS, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
  have hAY : P * A * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) = fromRows (T11 * V11⁻¹) 0 := by
    rw [hT, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul]
  refine hcancel _ _ ?_
  rw [hX]
  have e1 : P * (B * (V * fromRows V11⁻¹ (0 : Matrix Y W ℂ)) *
      (V11 * S11⁻¹ * T11 * V11⁻¹)) =
      P * B * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) * (V11 * S11⁻¹ * T11 * V11⁻¹) := by
    simp only [Matrix.mul_assoc]
  have e2 : P * (A * (V * fromRows V11⁻¹ (0 : Matrix Y W ℂ))) =
      P * A * V * fromRows V11⁻¹ (0 : Matrix Y W ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [e1, e2, hBY, hAY, fromRows_mul, Matrix.zero_mul]
  congr 1
  rw [show S11 * V11⁻¹ * (V11 * S11⁻¹ * T11 * V11⁻¹) =
      S11 * (V11⁻¹ * V11) * S11⁻¹ * T11 * V11⁻¹ by simp only [Matrix.mul_assoc],
    nonsing_inv_mul _ hV11, Matrix.mul_one, mul_nonsing_inv _ hS11, Matrix.one_mul]

/-- **HM, footnote 2**, p. 122: if `|sᵢᵢ| > |tᵢᵢ|` for every diagonal entry of the upper
triangular `S_ww`, then `|S_ww| ≠ 0`. -/
theorem fn_2 {S T : Matrix W W ℂ} (hS : S.IsUpperTriangular)
    (hdiag : ∀ i, ‖T i i‖ < ‖S i i‖) : IsUnit S.det := by
  rw [det_of_isUpperTriangular hS, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _ h0
  have := hdiag i
  rw [h0, norm_zero] at this
  exact (norm_nonneg _).not_gt this

/-- **HM, p. 122**: with `S_ww`, `T_ww` upper triangular and `|tᵢᵢ| < |sᵢᵢ|`, the solution
`h^w_w = V_wwS_ww⁻¹T_wwV_ww⁻¹` is stable: its eigenvalues `tᵢᵢ/sᵢᵢ` lie inside the unit
circle. -/
theorem klein_stable {S T V11 : Matrix W W ℂ} (hS : S.IsUpperTriangular)
    (hT : T.IsUpperTriangular) (hdiag : ∀ i, ‖T i i‖ < ‖S i i‖) (hV : IsUnit V11.det) :
    IsStableMat (V11 * S⁻¹ * T * V11⁻¹) := by
  intro μ hμ
  have hSd := fn_2 hS hdiag
  have h1 : μ • (1 : Matrix W W ℂ) - V11 * S⁻¹ * T * V11⁻¹ =
      V11 * (S⁻¹ * (μ • S - T)) * V11⁻¹ := by
    rw [Matrix.mul_sub, Matrix.mul_smul, nonsing_inv_mul _ hSd, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_nonsing_inv _ hV, ← Matrix.mul_assoc]
  have htri : (μ • S - T).IsUpperTriangular := fun a b hab => by
    simp [Matrix.sub_apply, hS hab, hT hab]
  rw [h1, det_conj ((isUnit_iff_isUnit_det V11).2 hV), det_mul,
    det_of_isUpperTriangular htri] at hμ
  rcases mul_eq_zero.1 hμ with h | h
  · exact absurd h (isUnit_iff_ne_zero.1 (isUnit_nonsing_inv_det S hSd))
  · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_zero] at hi
    have hs : S i i ≠ 0 := fun h0 => by
      have := hdiag i
      rw [h0, norm_zero] at this
      exact (norm_nonneg _).not_gt this
    have h2 := hdiag i
    rw [← hi, norm_mul] at h2
    exact (mul_lt_iff_lt_one_left (norm_pos_iff.2 hs)).1 h2

/-- **HM, footnote 3**, p. 122: if `ỹ_{t+1} = λỹ_t` with `|λ| > 1`, the only bounded solution is
`ỹ_t = 0`; this is why the unstable block is set to zero. -/
theorem fn_3 {lam : ℂ} (hlam : 1 < ‖lam‖) {y : ℕ → ℂ} (hy : ∀ t, y (t + 1) = lam * y t)
    {M : ℝ} (hM : ∀ t, ‖y t‖ ≤ M) : ∀ t, y t = 0 := by
  have hyt : ∀ t, y t = lam ^ t * y 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hy, ih, pow_succ]; ring
  intro t0
  by_contra ht0
  have h0 : y 0 ≠ 0 := fun h => ht0 (by rw [hyt, h, mul_zero])
  have hpos : 0 < ‖y 0‖ := norm_pos_iff.2 h0
  obtain ⟨t, ht⟩ := (tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_gt_atTop
    (M / ‖y 0‖) |>.exists
  have h1 := hM t
  rw [hyt, norm_mul, norm_pow] at h1
  rw [div_lt_iff₀ hpos] at ht
  linarith

omit [LinearOrder W] in
/-- **HM, p. 122** (beyond the text: Heiberger, Klarl and Maußner 2015): let `PBV`, `PAV` be
block upper triangular with `V` invertible and the `y`-block upper triangular with
`|tᵢᵢ| > |sᵢᵢ|` (unstable or infinite eigenvalues). Then every solution `(h, h^y)` of
`B[I; h^y]h = A[I; h^y]` with `h` stable has `V_ww` invertible, `h^y = V_ywV_ww⁻¹`, and, if
`S_ww` is invertible, `h = V_wwS_ww⁻¹T_wwV_ww⁻¹`. -/
theorem klein_unique {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) {h : Matrix W W ℂ} {hy : Matrix Y W ℂ}
    (hsol : B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy)
    (hstab : IsStableMat h) :
    IsUnit V.toBlocks₁₁.det ∧ hy = V.toBlocks₂₁ * V.toBlocks₁₁⁻¹ ∧
      (IsUnit S11.det → h = V.toBlocks₁₁ * S11⁻¹ * T11 * V.toBlocks₁₁⁻¹) := by
  set X := fromRows (1 : Matrix W W ℂ) hy
  set Yt := V⁻¹ * X
  have hXY : X = V * Yt := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hV, Matrix.one_mul]
  have hYt : Yt = fromRows Yt.toRows₁ Yt.toRows₂ := (fromRows_toRows Yt).symm
  have heq : fromBlocks S11 S12 0 S22 * Yt * h = fromBlocks T11 T12 0 T22 * Yt := by
    rw [← hS, ← hT]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Yt h, ← hXY, ← Matrix.mul_assoc B X h, hsol]
  rw [hYt, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, fromRows_mul] at heq
  obtain ⟨e1, e2⟩ := fromRows_inj heq
  simp only [Matrix.zero_mul, zero_add] at e2
  have hY2 : Yt.toRows₂ = 0 := by
    refine gsyl_homog hS22 hT22 (fun i => gsyl_unit_of_stable hstab (hdiag i)) ?_
    rw [e2, sub_self]
  rw [hY2] at e1
  simp only [Matrix.mul_zero, add_zero] at e1
  have hX2 : X = fromRows (V.toBlocks₁₁ * Yt.toRows₁) (V.toBlocks₂₁ * Yt.toRows₁) := by
    rw [hXY, hYt, hY2]
    conv_lhs => rw [← fromBlocks_toBlocks V]
    rw [fromBlocks_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_zero, add_zero,
      toRows₁_fromRows]
  obtain ⟨f1, f2⟩ := fromRows_inj hX2
  have hinvR : V.toBlocks₁₁ * Yt.toRows₁ = 1 := f1.symm
  have hV11 : IsUnit V.toBlocks₁₁.det := isUnit_det_of_right_inverse hinvR
  have hY1 : V.toBlocks₁₁⁻¹ = Yt.toRows₁ := inv_eq_right_inv hinvR
  refine ⟨hV11, by rw [f2, hY1], fun hS11 => ?_⟩
  rw [hY1]
  have hinvL : Yt.toRows₁ * V.toBlocks₁₁ = 1 := mul_eq_one_comm.1 hinvR
  calc h = V.toBlocks₁₁ * S11⁻¹ * (S11 * Yt.toRows₁ * h) * V.toBlocks₁₁ * Yt.toRows₁ := by
        simp only [Matrix.mul_assoc]
        rw [hinvR, Matrix.mul_one, ← Matrix.mul_assoc S11⁻¹, nonsing_inv_mul _ hS11,
          Matrix.one_mul, ← Matrix.mul_assoc, hinvR, Matrix.one_mul]
    _ = V.toBlocks₁₁ * S11⁻¹ * T11 * Yt.toRows₁ := by
        rw [e1]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Yt.toRows₁, hinvL, Matrix.one_mul]

omit [LinearOrder W] in
/-- **HM, p. 122**: "this solution requires that `V_ww` be invertible. Otherwise no solution
exists": if `V_ww` is singular, the model has no solution with a stable `h^w_w`. -/
theorem klein_no_solution {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) (hV11 : V.toBlocks₁₁.det = 0) :
    ¬ ∃ (h : Matrix W W ℂ) (hy : Matrix Y W ℂ),
      B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy ∧
        IsStableMat h := by
  rintro ⟨h, hy, hsol, hstab⟩
  have := (klein_unique hS hT hV hS22 hT22 hdiag hsol hstab).1
  rw [hV11] at this
  exact not_isUnit_zero this

omit [LinearOrder W] in
/-- **HM, p. 122** ("if a solution does exist, it is unique, despite that the QZ factorization is
not unique"): two stable solutions coincide, whatever factorisation produced them. -/
theorem klein_qz_independent {A B : Matrix Rw (W ⊕ Y) ℂ} {P : Matrix (W ⊕ Y) Rw ℂ}
    {V : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 T11 : Matrix W W ℂ} {S12 T12 : Matrix W Y ℂ}
    {S22 T22 : Matrix Y Y ℂ} (hS : P * B * V = fromBlocks S11 S12 0 S22)
    (hT : P * A * V = fromBlocks T11 T12 0 T22) (hV : IsUnit V.det)
    (hS22 : S22.IsUpperTriangular) (hT22 : T22.IsUpperTriangular)
    (hdiag : ∀ i, ‖S22 i i‖ < ‖T22 i i‖) (hS11 : IsUnit S11.det) {h h' : Matrix W W ℂ}
    {hy hy' : Matrix Y W ℂ}
    (hsol : B * fromRows (1 : Matrix W W ℂ) hy * h = A * fromRows (1 : Matrix W W ℂ) hy)
    (hstab : IsStableMat h)
    (hsol' : B * fromRows (1 : Matrix W W ℂ) hy' * h' = A * fromRows (1 : Matrix W W ℂ) hy')
    (hstab' : IsStableMat h') : h = h' ∧ hy = hy' := by
  obtain ⟨-, e1, e2⟩ := klein_unique hS hT hV hS22 hT22 hdiag hsol hstab
  obtain ⟨-, f1, f2⟩ := klein_unique hS hT hV hS22 hT22 hdiag hsol' hstab'
  exact ⟨(e2 hS11).trans (f2 hS11).symm, e1.trans f1.symm⟩

omit [LinearOrder W] [LinearOrder Y] in
/-- **HM, (3.10)–(3.13)**, pp. 124–125 (Schur factorisation): if `TᴴWT = [[S_ww, S_wv], [0, S_vv]]`
with `T` unitary and `T_ww` invertible, then `h^w_w = T_wwS_wwT_ww⁻¹` and `h^v_w = T_vwT_ww⁻¹`
solve `E_t[w̄_{t+1}; v̄_{t+1}] = W[w̄_t; v̄_t]`, i.e. `[I; h^v_w]h^w_w = W[I; h^v_w]`. -/
theorem eq_3_13 {Wm T : Matrix (W ⊕ Y) (W ⊕ Y) ℂ} {S11 : Matrix W W ℂ} {S12 : Matrix W Y ℂ}
    {S22 : Matrix Y Y ℂ} (hT : Tᴴ * T = 1) (hS : Tᴴ * Wm * T = fromBlocks S11 S12 0 S22)
    (hT11 : IsUnit T.toBlocks₁₁.det) :
    fromRows (1 : Matrix W W ℂ) (T.toBlocks₂₁ * T.toBlocks₁₁⁻¹) *
        (T.toBlocks₁₁ * S11 * T.toBlocks₁₁⁻¹) =
      Wm * fromRows (1 : Matrix W W ℂ) (T.toBlocks₂₁ * T.toBlocks₁₁⁻¹) := by
  have hB : Tᴴ * (1 : Matrix (W ⊕ Y) (W ⊕ Y) ℂ) * T = fromBlocks 1 0 0 1 := by
    rw [Matrix.mul_one, hT, fromBlocks_one]
  have h := eq_3_6 (Pl := T) (mul_eq_one_comm.1 hT) hB hS hT11
    (by rw [det_one]; exact isUnit_one)
  rw [inv_one, Matrix.mul_one, Matrix.one_mul] at h
  exact h

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# System reduction: static and dynamic equations

HM, §3.2.3, (3.7)–(3.9) and (3.14)–(3.16), pp. 123–126. The first `n(u)` equations of the
linearised model are static (only period-`t` variables); solving them for `ū_t` reduces the model
to a smaller pencil `(Ã, B̃)` in `(w̄, v̄)`.

Generic layout over a field `K`: `s` is the vector of remaining variables (`s = (x̄, z, v̄)` in
(3.9)), `u` the variables solved from the static block `C_uū_t = −C_ss_t` (`C_s = [C_x C_z C_v]`),
and the dynamic block, with the process (2.21b) appended, is
`D_sE_ts_{t+1} + F_ss_t = −D_uE_tū_{t+1} − F_uū_t` (3.8b), where in the book
`D_s = [[D_x, D_z, D_v], [0, I, 0]]`, `F_s = [[F_x, F_z, F_v], [0, −R, 0]]`, `D_u = [D_u; 0]`,
`F_u = [F_u; 0]`.

* (3.7): the partition of the linearised equations into the static and the dynamic block
  (`eq_3_7`).
* (3.8a): `ū_t = −C_u⁻¹C_ss_t` (`eq_3_8a`).
* (3.9): substituting (3.8a) at `t` and `t + 1` turns (3.8b) into `B̃E_ts_{t+1} = Ãs_t` with
  `B̃ = D_s − D_uC_u⁻¹C_s`, `Ã = −F_s + F_uC_u⁻¹C_s` (`eq_3_9`).
* (3.14)–(3.15): `h^u_w = −C_u⁻¹(C_w + C_vh^v_w)` (`eq_3_14`).
* (3.16): reordering by an orthogonal `Q` and a permutation `P` gives an equivalent system
  (`eq_3_16`), the solution maps back as `h^y_w = Ph̃^y_w` (`eq_3_16d`), and a full-row-rank
  `C_y` admits `P`, `Q` with `C̃_u` invertible (`eq_3_16a_exists`, from (12.38)).

**Correction.** (3.9b) and (3.9c) are printed with the wrong signs on the correction terms,
`B̃ = D_s + D_uC_u⁻¹C_s` and `Ã = −F_s − F_uC_u⁻¹C_s`; substituting (3.8a) gives
`B̃ = D_s − D_uC_u⁻¹C_s`, `Ã = −F_s + F_uC_u⁻¹C_s` (as in (3.18b)–(3.18c)). The printed reduced
system is not equivalent to (3.8) (`eq_3_9_printed_false`).
-/

namespace HM.PerturbationSolutions

open Matrix

variable {K : Type*} [Field K] {U Sv Rd : Type*} [Fintype U] [DecidableEq U] [Fintype Sv]

omit [Fintype U] [DecidableEq U] in
/-- **HM, (3.7)**, p. 123: with the static equations first, the Jacobian rows are
`[0 0 0 C_x C_z C_y]` and `[D_x D_z D_y F_x F_z F_y]`, and the linearised system is
`C_yȳ_t = −C_xx̄_t − C_zz_t` (3.7a) together with
`D_xx̄_{t+1} + D_zz_{t+1} + F_xx̄_t + F_zz_t = −D_yȳ_{t+1} − F_yȳ_t` (3.7b). -/
theorem eq_3_7 {X Z Yv Ed : Type*} [Fintype X] [Fintype Z] [Fintype Yv]
    (Cx : Matrix U X K) (Cz : Matrix U Z K) (Cy : Matrix U Yv K) (Dx Fx : Matrix Ed X K)
    (Dz Fz : Matrix Ed Z K) (Dy Fy : Matrix Ed Yv K) (x' x : X → K) (z' z : Z → K)
    (y' y : Yv → K) :
    fromRows 0 Dx *ᵥ x' + fromRows 0 Dz *ᵥ z' + fromRows 0 Dy *ᵥ y' + fromRows Cx Fx *ᵥ x +
        fromRows Cz Fz *ᵥ z + fromRows Cy Fy *ᵥ y = 0 ↔
      Cy *ᵥ y = -(Cx *ᵥ x) - Cz *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z = -(Dy *ᵥ y') - Fy *ᵥ y := by
  simp only [fromRows_mulVec, zero_mulVec]
  constructor
  · intro h
    have h1 : ∀ i, (Cx *ᵥ x) i + (Cz *ᵥ z) i + (Cy *ᵥ y) i = 0 := fun i => by
      have := congrFun h (Sum.inl i)
      simpa [add_assoc] using this
    have h2 : ∀ i, (Dx *ᵥ x') i + (Dz *ᵥ z') i + (Dy *ᵥ y') i + (Fx *ᵥ x) i + (Fz *ᵥ z) i +
        (Fy *ᵥ y) i = 0 := fun i => by
      have := congrFun h (Sum.inr i)
      simpa using this
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simp only [Pi.sub_apply, Pi.neg_apply]
      linear_combination h1 i
    · simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
      linear_combination h2 i
  · rintro ⟨h1, h2⟩
    funext i
    rcases i with i | i
    · have := congrFun h1 i
      simp only [Pi.sub_apply, Pi.neg_apply] at this
      simp only [Pi.add_apply, Sum.elim_inl, Pi.zero_apply]
      linear_combination this
    · have := congrFun h2 i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at this
      simp only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply]
      linear_combination this

/-- **HM, (3.8a)**, p. 124: with `C_u` invertible, the static block `C_uū_t = −C_ss_t` is
`ū_t = −C_u⁻¹C_ss_t`. -/
theorem eq_3_8a {Cu : Matrix U U K} (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K) (u : U → K)
    (s : Sv → K) : Cu *ᵥ u = -(Cs *ᵥ s) ↔ u = -((Cu⁻¹ * Cs) *ᵥ s) := by
  constructor
  · intro h
    calc u = Cu⁻¹ *ᵥ (Cu *ᵥ u) := by rw [mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
      _ = -((Cu⁻¹ * Cs) *ᵥ s) := by rw [h, mulVec_neg, mulVec_mulVec]
  · intro h
    rw [h, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hCu,
      Matrix.one_mul]

/-- **HM, (3.9)**, p. 124 (corrected): if the static block holds at `t` and `t + 1`, the
dynamic block (3.8b) `D_ss' + F_ss = −D_uū' − F_uū` holds iff `B̃s' = Ãs` with
`B̃ = D_s − D_uC_u⁻¹C_s` and `Ã = −F_s + F_uC_u⁻¹C_s`. -/
theorem eq_3_9 {Cu : Matrix U U K} (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K)
    (Ds Fs : Matrix Rd Sv K) (Du Fu : Matrix Rd U K) {u' u : U → K} {s' s : Sv → K}
    (hu' : Cu *ᵥ u' = -(Cs *ᵥ s')) (hu : Cu *ᵥ u = -(Cs *ᵥ s)) :
    Ds *ᵥ s' + Fs *ᵥ s = -(Du *ᵥ u') - Fu *ᵥ u ↔
      (Ds - Du * Cu⁻¹ * Cs) *ᵥ s' = (-Fs + Fu * Cu⁻¹ * Cs) *ᵥ s := by
  rw [eq_3_8a hCu] at hu' hu
  rw [hu', hu]
  simp only [sub_mulVec, add_mulVec, neg_mulVec, mulVec_neg, mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

/-- HM, (3.9b)–(3.9c), p. 124, as printed: with `B̃ = D_s + D_uC_u⁻¹C_s` and
`Ã = −F_s − F_uC_u⁻¹C_s` the reduced system is not equivalent to (3.8): for `1 × 1` data
`D_s = D_u = C_u = C_s = 1`, `F_s = F_u = 0`, the vectors `s = 0`, `s' = 1`, `ū = 0`, `ū' = −1`
satisfy (3.8) but `B̃s' ≠ Ãs`. -/
theorem eq_3_9_printed_false :
    let Cu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cs : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ds : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Du : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Fs : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Fu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let s' : Fin 1 → ℝ := fun _ => 1
    let s : Fin 1 → ℝ := 0
    let u' : Fin 1 → ℝ := fun _ => -1
    let u : Fin 1 → ℝ := 0
    Cu *ᵥ u' = -(Cs *ᵥ s') ∧ Cu *ᵥ u = -(Cs *ᵥ s) ∧
      Ds *ᵥ s' + Fs *ᵥ s = -(Du *ᵥ u') - Fu *ᵥ u ∧
      (Ds + Du * Cu⁻¹ * Cs) *ᵥ s' ≠ (-Fs - Fu * Cu⁻¹ * Cs) *ᵥ s := by
  intro Cu Cs Ds Du Fs Fu s' s u' u
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simp [Cu, Cs, u', s']
  · funext i
    simp [Cu, Cs, u, s]
  · funext i
    simp [Ds, Fs, Du, Fu, u', u, s', s]
  · intro h
    have := congrFun h 0
    simp [Ds, Du, Cu, Cs, Fs, Fu, s', s] at this
    norm_num at this

/-- **HM, (3.14)–(3.15)**, p. 125: if `v̄_t = h^v_ww̄_t` and the static block
`C_uū_t = −C_ww̄_t − C_vv̄_t` holds, then `ū_t = h^u_ww̄_t` with
`h^u_w = −C_u⁻¹(C_w + C_vh^v_w)` (`= C_u⁻¹[−C_x −C_z −C_v][I; h^v_w]`), so
`h^y_w = [h^u_w; h^v_w]`. -/
theorem eq_3_14 {Wv V : Type*} [Fintype Wv] [Fintype V] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cw : Matrix U Wv K) (Cv : Matrix U V K) (hv : Matrix V Wv K)
    (w : Wv → K) (u : U → K) (hstat : Cu *ᵥ u = -(Cw *ᵥ w) - Cv *ᵥ (hv *ᵥ w)) :
    u = (-(Cu⁻¹ * (Cw + Cv * hv))) *ᵥ w ∧
      Sum.elim u (hv *ᵥ w) = fromRows (-(Cu⁻¹ * (Cw + Cv * hv))) hv *ᵥ w := by
  have hu : u = -((Cu⁻¹ * (Cw + Cv * hv)) *ᵥ w) := by
    refine (eq_3_8a hCu (Cw + Cv * hv) u w).1 ?_
    rw [hstat, add_mulVec, ← mulVec_mulVec, neg_add]
    abel
  rw [neg_mulVec, ← hu]
  exact ⟨rfl, by rw [fromRows_mulVec, neg_mulVec, ← hu]⟩

/-- **HM, (3.16a)–(3.16c)**, p. 126: for an invertible `Q` and `P` with `PPᵀ = I`, the static and
dynamic blocks hold for `ȳ_t` iff they hold, with `QᵀC_yP`, `QᵀC_x`, `QᵀC_z`, `D_yP`, `F_yP`,
for the reordered variables `Pᵀȳ_t`. -/
theorem eq_3_16 {X Z Yv Ed : Type*} [Fintype X] [Fintype Z] [Fintype Yv] [DecidableEq Yv]
    {Q : Matrix U U K} (hQ : IsUnit Q.det) {P : Matrix Yv Yv K} (hP : P * Pᵀ = 1)
    (Cx : Matrix U X K) (Cz : Matrix U Z K) (Cy : Matrix U Yv K) (Dx Fx : Matrix Ed X K)
    (Dz Fz : Matrix Ed Z K) (Dy Fy : Matrix Ed Yv K) (x' x : X → K) (z' z : Z → K)
    (y' y : Yv → K) :
    (Cy *ᵥ y = -(Cx *ᵥ x) - Cz *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z = -(Dy *ᵥ y') - Fy *ᵥ y) ↔
      ((Qᵀ * Cy * P) *ᵥ (Pᵀ *ᵥ y) = -((Qᵀ * Cx) *ᵥ x) - (Qᵀ * Cz) *ᵥ z ∧
        Dx *ᵥ x' + Dz *ᵥ z' + Fx *ᵥ x + Fz *ᵥ z =
          -((Dy * P) *ᵥ (Pᵀ *ᵥ y')) - (Fy * P) *ᵥ (Pᵀ *ᵥ y)) := by
  have hPy : ∀ v : Yv → K, P *ᵥ (Pᵀ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, hP, one_mulVec]
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  simp only [← mulVec_mulVec, hPy]
  refine and_congr ⟨fun h => by rw [h, mulVec_sub, mulVec_neg], fun h => ?_⟩ Iff.rfl
  have h2 := congrArg (fun v => Qᵀ⁻¹ *ᵥ v) h
  simp only [mulVec_sub, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hQt,
    Matrix.one_mul] at h2
  exact h2

/-- **HM, (3.16d)**, p. 126: if the reordered jump variables follow `Pᵀȳ_t = h̃^y_ww̄_t`, then
`ȳ_t = h^y_ww̄_t` with `h^y_w = Ph̃^y_w`. -/
theorem eq_3_16d {Yv Wv : Type*} [Fintype Yv] [DecidableEq Yv] [Fintype Wv] {P : Matrix Yv Yv K}
    (hP : P * Pᵀ = 1) (ht : Matrix Yv Wv K) (y : Yv → K) (w : Wv → K)
    (hy : Pᵀ *ᵥ y = ht *ᵥ w) : y = (P * ht) *ᵥ w := by
  rw [← mulVec_mulVec, ← hy, mulVec_mulVec, hP, one_mulVec]

/-- **HM, (3.16a)**, p. 126, with footnote 6 ((12.38)): if `C_y` (`n(u) × n(y)`) has full row
rank `n(u)`, there are a column permutation `P` and an orthogonal `Q` such that the first `n(u)`
columns `C̃_u` of `QᵀC_yP` form an invertible matrix. -/
theorem eq_3_16a_exists {nu ny : ℕ} (hle : nu ≤ ny) (Cy : Matrix (Fin nu) (Fin ny) ℝ)
    (hrank : Cy.rank = nu) :
    ∃ (σ : Equiv.Perm (Fin ny)) (Q : Matrix (Fin nu) (Fin nu) ℝ), Qᵀ * Q = 1 ∧
      ((Qᵀ * Cy.submatrix id σ).submatrix id (Fin.castLE hle)).det ≠ 0 := by
  obtain ⟨σ, Q, R, hQ, hQR, -, hdet⟩ := HM.LinearAlgebra.eq_12_38 hle Cy hrank
  exact ⟨σ, Q, hQ, by rw [hQR]; exact hdet⟩

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Deterministic and stochastic components solved separately

HM, §3.2.4, (3.17)–(3.30), pp. 126–130. The model is reduced to
`B̄E_t[x̄_{t+1}; v̄_{t+1}] = Ā[x̄_t; v̄_t] + C̄z_t` (3.18), and the policy
`v̄_t = h^v_x x̄_t + h^v_z z_t`, `x̄_{t+1} = h^x_x x̄_t + h^x_z z_t` is computed with the stochastic
part `Φ` from a Sylvester equation, either through the Schur factorisation of `W̄ = B̄⁻¹Ā`
(3.19)–(3.24) or through the QZ factorisation of `(Ā, B̄)` (3.27)–(3.30).

Over a field `K`, with states `X`, jumps `V` and shocks `Z`. A policy is the pair of block
matrices (columns `(x̄_t, z_t)`): `[x̄_t; v̄_t] = [[I, 0], [h^v_x, h^v_z]]` and
`E_t[x̄_{t+1}; v̄_{t+1}] = [[h^x_x, h^x_z], [h^v_xh^x_x, h^v_xh^x_z + h^v_zR]]`.

* (3.17)–(3.18): elimination of `ū` gives `B̄`, `Ā`, `C̄` (`eq_3_18`).
* (3.23): `T̄^{vx}x̄_t + T̄^{vv}v̄_t = Φz_t` iff `v̄_t = h^v_x x̄_t + h^v_z z_t` (`eq_3_23`);
  `T̄^{vv}` is invertible when `T̄_xx` is (`sep_tvv_unit`).
* (3.24): with `T̄ᴴW̄T̄` block upper triangular and `ΦR = S̄_vvΦ + Q̄_v` (the corrected (3.22)),
  `h^x_x = T̄_xxS̄_xxT̄_xx⁻¹` and the policy solves (3.19) (`eq_3_24`).
* (3.25): `ū_t = h^u_x x̄_t + h^u_z z_t` (`eq_3_25`), with the corrected sign
  (`eq_3_25_printed_false`).
* (3.26): the unreduced system `B̂E_t[x̄'; ȳ'] = Â[x̄; ȳ] + Ĉz` (`eq_3_26`).
* (3.27)–(3.30): with the QZ factorisation and `S̄_vvΦR − T̄_vvΦ = Q̄_v` (3.28), the policy
  (3.30a)–(3.30b) solves (3.18) (`eq_3_30`).

**Corrections.** (3.25) prints `C_u⁻¹C_z` for `−C_u⁻¹C_z` in `h^u_z`, and refers to (3.18a) for
(3.17a). The Sylvester form after (3.28) misprints `S̄_vv⁻¹T̄_yy` for `S̄_vv⁻¹T̄_vvΦ`.
-/

namespace HM.PerturbationSolutions

open Matrix

variable {K : Type*} [Field K] {X V Z : Type*} [Fintype X] [DecidableEq X] [Fintype V]
  [DecidableEq V] [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.17)–(3.18)**, p. 127: if the static block `C_uū = −C_ss − C_zz` holds at `t` and (in
expectation, with `E_tz_{t+1} = Rz_t`) at `t + 1`, the dynamic block
`D_sE_ts_{t+1} + D_zRz_t + F_ss_t + F_zz_t = −D_uE_tū_{t+1} − F_uū_t` holds iff
`B̄E_ts_{t+1} = Ās_t + C̄z_t` with `B̄ = D_s − D_uC_u⁻¹C_s`, `Ā = −(F_s − F_uC_u⁻¹C_s)`,
`C̄ = −(D_z − D_uC_u⁻¹C_z)R − (F_z − F_uC_u⁻¹C_z)`. -/
theorem eq_3_18 {U Sv Rd : Type*} [Fintype U] [DecidableEq U] [Fintype Sv] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cs : Matrix U Sv K) (Cz : Matrix U Z K) (Ds Fs : Matrix Rd Sv K)
    (Dz Fz : Matrix Rd Z K) (Du Fu : Matrix Rd U K) (R : Matrix Z Z K) {u' u : U → K}
    {s' s : Sv → K} {z : Z → K} (hu' : Cu *ᵥ u' = -(Cs *ᵥ s') - Cz *ᵥ (R *ᵥ z))
    (hu : Cu *ᵥ u = -(Cs *ᵥ s) - Cz *ᵥ z) :
    Ds *ᵥ s' + Dz *ᵥ (R *ᵥ z) + Fs *ᵥ s + Fz *ᵥ z = -(Du *ᵥ u') - Fu *ᵥ u ↔
      (Ds - Du * Cu⁻¹ * Cs) *ᵥ s' = (-(Fs - Fu * Cu⁻¹ * Cs)) *ᵥ s +
        (-((Dz - Du * Cu⁻¹ * Cz) * R) - (Fz - Fu * Cu⁻¹ * Cz)) *ᵥ z := by
  have hinv : ∀ (a : U → K) (b : U → K), Cu *ᵥ a = b → a = Cu⁻¹ *ᵥ b := fun a b h => by
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  rw [hinv _ _ hu', hinv _ _ hu]
  simp only [sub_mulVec, neg_mulVec, mulVec_sub, mulVec_neg, ← mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · intro h
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel

omit [DecidableEq X] [DecidableEq Z] in
/-- **HM, (3.23)**, p. 128: with `T̄^{vv}` invertible, `T̄^{vx}x̄_t + T̄^{vv}v̄_t = Φz_t`
(the second line of (3.20) with `ṽ_t = Φz_t`) iff `v̄_t = h^v_x x̄_t + h^v_z z_t`,
`h^v_x = −(T̄^{vv})⁻¹T̄^{vx}`, `h^v_z = (T̄^{vv})⁻¹Φ`. -/
theorem eq_3_23 {Ivx : Matrix V X K} {Ivv : Matrix V V K} (hI : IsUnit Ivv.det)
    (Φ : Matrix V Z K)
    (x : X → K) (v : V → K) (z : Z → K) :
    Ivx *ᵥ x + Ivv *ᵥ v = Φ *ᵥ z ↔ v = (-(Ivv⁻¹ * Ivx)) *ᵥ x + (Ivv⁻¹ * Φ) *ᵥ z := by
  constructor
  · intro h
    have h1 : v = Ivv⁻¹ *ᵥ (Ivv *ᵥ v) := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hI, one_mulVec]
    rw [h1, show Ivv *ᵥ v = Φ *ᵥ z - Ivx *ᵥ x by rw [← h]; abel, mulVec_sub, neg_mulVec,
      mulVec_mulVec, mulVec_mulVec]
    abel
  · intro h
    rw [h, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_neg, mul_nonsing_inv_cancel_left _ _ hI, neg_mulVec]
    abel

omit [Fintype Z] [DecidableEq Z] in
/-- HM, p. 128: if `T̄ᴴ` is the inverse of `T̄` and `T̄_xx` is invertible, then so is
`T̄^{vv}`, the `vv`-block of `T̄ᴴ`. -/
theorem sep_tvv_unit {T11 I11 : Matrix X X K} {T12 I12 : Matrix X V K} {T21 I21 : Matrix V X K}
    {T22 I22 : Matrix V V K}
    (hIT : fromBlocks I11 I12 I21 I22 * fromBlocks T11 T12 T21 T22 = 1)
    (hT11 : IsUnit T11.det) : IsUnit I22.det := by
  rw [fromBlocks_multiply, ← fromBlocks_one] at hIT
  obtain ⟨-, -, h21, h22⟩ := fromBlocks_inj.1 hIT
  have h1 : I21 * T11 = -(I22 * T21) := eq_neg_of_add_eq_zero_left h21
  have hI21 : I21 = -(I22 * T21 * T11⁻¹) := by
    calc I21 = I21 * T11 * T11⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hT11, Matrix.mul_one]
      _ = -(I22 * T21 * T11⁻¹) := by rw [h1, Matrix.neg_mul]
  refine isUnit_det_of_right_inverse (B := T22 - T21 * T11⁻¹ * T12) ?_
  rw [Matrix.mul_sub, ← h22, hI21]
  simp only [Matrix.neg_mul, Matrix.mul_assoc]
  abel

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
/-- Left cancellation by a square matrix with nonzero determinant. -/
theorem sep_cancel {A : Matrix V V K} (hA : IsUnit A.det) {M N : Matrix V Z K}
    (h : A * M = A * N) : M = N := by
  rw [← nonsing_inv_mul_cancel_left A M hA, h, nonsing_inv_mul_cancel_left A N hA]

/-- **HM, (3.19)–(3.24)**, pp. 127–129 (Schur route). Let `T̄ = [[T_xx, T_xv], [T_vx, T_vv]]`
have the inverse `T̄ᴴ = [[T^{xx}, T^{xv}], [T^{vx}, T^{vv}]]`, let
`T̄ᴴW̄T̄ = [[S̄_xx, S̄_xv], [0, S̄_vv]]` and `T̄ᴴV̄ = [Q̄_x; Q̄_v]`, and let `Φ` solve
`ΦR = S̄_vvΦ + Q̄_v`. With `T_xx`, `T^{vv}` invertible, the policy `h^v_x = −(T^{vv})⁻¹T^{vx}`,
`h^v_z = (T^{vv})⁻¹Φ` (3.23), `h^x_x = T_xxS̄_xxT_xx⁻¹`, `h^x_z = V̄_x + W̄_xvh^v_z` (3.24) solves
`E_t[x̄_{t+1}; v̄_{t+1}] = W̄[x̄_t; v̄_t] + V̄z_t` (3.19). -/
theorem eq_3_24 {W11 T11 I11 Sxx : Matrix X X K} {W12 T12 I12 Sxv : Matrix X V K}
    {W21 T21 I21 : Matrix V X K} {W22 T22 I22 Svv : Matrix V V K} {V1 Qx : Matrix X Z K}
    {V2 Qv Φ : Matrix V Z K} {R : Matrix Z Z K}
    (hTI : fromBlocks T11 T12 T21 T22 * fromBlocks I11 I12 I21 I22 = 1)
    (hIT : fromBlocks I11 I12 I21 I22 * fromBlocks T11 T12 T21 T22 = 1)
    (hS : fromBlocks I11 I12 I21 I22 * fromBlocks W11 W12 W21 W22 * fromBlocks T11 T12 T21 T22 =
      fromBlocks Sxx Sxv 0 Svv)
    (hQ : fromBlocks I11 I12 I21 I22 * fromRows V1 V2 = fromRows Qx Qv)
    (hΦ : Φ * R = Svv * Φ + Qv) (hT11 : IsUnit T11.det) (hI22 : IsUnit I22.det) :
    fromBlocks (T11 * Sxx * T11⁻¹) (V1 + W12 * (I22⁻¹ * Φ))
        (-(I22⁻¹ * I21) * (T11 * Sxx * T11⁻¹))
        (-(I22⁻¹ * I21) * (V1 + W12 * (I22⁻¹ * Φ)) + I22⁻¹ * Φ * R) =
      fromBlocks W11 W12 W21 W22 * fromBlocks 1 0 (-(I22⁻¹ * I21)) (I22⁻¹ * Φ) +
        fromRows V1 V2 * fromCols (0 : Matrix Z X K) (1 : Matrix Z Z K) := by
  -- block equations
  have hWT : fromBlocks W11 W12 W21 W22 * fromBlocks T11 T12 T21 T22 =
      fromBlocks T11 T12 T21 T22 * fromBlocks Sxx Sxv 0 Svv := by
    rw [← hS]
    simp only [← Matrix.mul_assoc]
    rw [hTI, Matrix.one_mul]
  have hIW : fromBlocks I11 I12 I21 I22 * fromBlocks W11 W12 W21 W22 =
      fromBlocks Sxx Sxv 0 Svv * fromBlocks I11 I12 I21 I22 := by
    rw [← hS, Matrix.mul_assoc _ (fromBlocks T11 T12 T21 T22), hTI, Matrix.mul_one]
  rw [fromBlocks_multiply, fromBlocks_multiply] at hWT hIW
  rw [fromBlocks_multiply, ← fromBlocks_one] at hIT
  rw [fromBlocks_mul_fromRows] at hQ
  obtain ⟨e11, -, e21, -⟩ := fromBlocks_inj.1 hWT
  obtain ⟨-, -, f21, -⟩ := fromBlocks_inj.1 hIT
  obtain ⟨-, -, -, g22⟩ := fromBlocks_inj.1 hIW
  obtain ⟨-, q2⟩ := fromRows_inj hQ
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at e11 e21 g22
  have hvx : -(I22⁻¹ * I21) = T21 * T11⁻¹ := by
    have h1 : I22 * T21 = -(I21 * T11) := eq_neg_of_add_eq_zero_right f21
    calc -(I22⁻¹ * I21) = -(I22⁻¹ * (I21 * T11) * T11⁻¹) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hT11, Matrix.mul_one]
      _ = I22⁻¹ * (I22 * T21) * T11⁻¹ := by rw [h1, Matrix.mul_neg, Matrix.neg_mul]
      _ = T21 * T11⁻¹ := by rw [nonsing_inv_mul_cancel_left _ _ hI22]
  rw [fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add, hvx]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e11, Matrix.add_mul, Matrix.mul_assoc W11, mul_nonsing_inv _ hT11, Matrix.mul_one,
      Matrix.mul_assoc]
  · abel
  · rw [show T21 * T11⁻¹ * (T11 * Sxx * T11⁻¹) = T21 * Sxx * T11⁻¹ by
      simp only [Matrix.mul_assoc]; rw [nonsing_inv_mul_cancel_left _ _ hT11], ← e21,
      Matrix.add_mul, Matrix.mul_assoc W21, mul_nonsing_inv _ hT11, Matrix.mul_one,
      Matrix.mul_assoc]
  · rw [← hvx]
    refine sep_cancel hI22 ?_
    have g22' : I22 * W22 = Svv * I22 - I21 * W12 := by rw [← g22]; abel
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.mul_assoc, mul_nonsing_inv _ hI22, Matrix.one_mul]
    rw [hΦ, g22', ← q2]
    simp only [Matrix.sub_mul, mul_nonsing_inv_cancel_right _ _ hI22]
    abel

omit [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.25)**, p. 129 (corrected): if `C_uū_t = −C_xx̄_t − C_vv̄_t − C_zz_t` ((3.17a)) and
`v̄_t = h^v_x x̄_t + h^v_z z_t`, then `ū_t = h^u_x x̄_t + h^u_z z_t` with
`h^u_x = −C_u⁻¹(C_x + C_vh^v_x)` and `h^u_z = −C_u⁻¹C_z − C_u⁻¹C_vh^v_z`. -/
theorem eq_3_25 {U : Type*} [Fintype U] [DecidableEq U] {Cu : Matrix U U K}
    (hCu : IsUnit Cu.det) (Cx : Matrix U X K) (Cv : Matrix U V K) (Cz : Matrix U Z K)
    (hvx : Matrix V X K) (hvz : Matrix V Z K) (x : X → K) (z : Z → K) (u : U → K)
    (hstat : Cu *ᵥ u = -(Cx *ᵥ x) - Cv *ᵥ (hvx *ᵥ x + hvz *ᵥ z) - Cz *ᵥ z) :
    u = (-(Cu⁻¹ * (Cx + Cv * hvx))) *ᵥ x + (-(Cu⁻¹ * Cz) - Cu⁻¹ * Cv * hvz) *ᵥ z := by
  have h1 : u = Cu⁻¹ *ᵥ (Cu *ᵥ u) := by rw [mulVec_mulVec, nonsing_inv_mul _ hCu, one_mulVec]
  rw [h1, hstat]
  simp only [mulVec_sub, mulVec_neg, mulVec_add, sub_mulVec, neg_mulVec, add_mulVec,
    mulVec_mulVec, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- HM, (3.25), p. 129, as printed: `h^u_z = C_u⁻¹C_z − C_u⁻¹[C_x C_v][0; h^v_z]` is wrong in
the sign of its first term: with `C_u = C_z = 1`, `C_x = C_v = 0` (`1 × 1`), `x̄ = 0`, `z = 1`,
(3.17a) gives `ū = −1`, while the printed formula gives `1`. -/
theorem eq_3_25_printed_false :
    let Cu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cz : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cv : Matrix (Fin 1) (Fin 1) ℝ := 0
    let hvz : Matrix (Fin 1) (Fin 1) ℝ := 0
    let z : Fin 1 → ℝ := fun _ => 1
    let u : Fin 1 → ℝ := fun _ => -1
    Cu *ᵥ u = -(Cz *ᵥ z) ∧ u ≠ (Cu⁻¹ * Cz - Cu⁻¹ * Cv * hvz) *ᵥ z := by
  intro Cu Cz Cv hvz z u
  refine ⟨funext fun i => by simp [Cu, Cz, u, z], fun h => ?_⟩
  have := congrFun h 0
  simp [Cu, Cz, Cv, hvz, u, z] at this
  norm_num at this

omit [Fintype X] [DecidableEq X] [DecidableEq V] [DecidableEq Z] in
/-- **HM, (3.26)**, p. 129: with `E_tz_{t+1} = Rz_t`, the linearised equations
`g_x'x̄' + g_y'ȳ' + g_z'Rz + g_xx̄ + g_yȳ + g_zz = 0` are `B̂[x̄'; ȳ'] = Â[x̄; ȳ] + Ĉz` with
`Â = −[g_x g_y]`, `B̂ = [g_x' g_y']`, `Ĉ = −g_z'R − g_z`. -/
theorem eq_3_26 {E : Type*} [Fintype X] (gx' gx : Matrix E X K) (gy' gy : Matrix E V K)
    (gz' gz : Matrix E Z K) (R : Matrix Z Z K) (x' x : X → K) (y' y : V → K) (z : Z → K) :
    gx' *ᵥ x' + gy' *ᵥ y' + gz' *ᵥ (R *ᵥ z) + gx *ᵥ x + gy *ᵥ y + gz *ᵥ z = 0 ↔
      fromCols gx' gy' *ᵥ Sum.elim x' y' =
        fromCols (-gx) (-gy) *ᵥ Sum.elim x y + (-(gz' * R) - gz) *ᵥ z := by
  rw [fromCols_mulVec_sumElim, fromCols_mulVec_sumElim]
  simp only [neg_mulVec, sub_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    rw [← sub_eq_zero, ← h]
    abel
  · intro h
    rw [← sub_eq_zero.2 h]
    abel

omit [DecidableEq V] in
/-- **HM, (3.27)–(3.30)**, pp. 129–130 (QZ route). Let `P` have a left inverse (`P = Uᴴ`),
`PB̄V̄ = [[S̄_xx, S̄_xv], [0, S̄_vv]]`, `PĀV̄ = [[T̄_xx, T̄_xv], [0, T̄_vv]]`, `PC̄ = [Q̄_x; Q̄_v]`,
and let `Φ` solve `S̄_vvΦR − T̄_vvΦ = Q̄_v` (3.28). With `V̄_xx` and `S̄_xx` invertible, the policy
(3.30a)–(3.30b), `h^v_x = V̄_vxV̄_xx⁻¹`, `h^v_z = (V̄_vv − V̄_vxV̄_xx⁻¹V̄_xv)Φ`,
`h^x_x = V̄_xxS̄_xx⁻¹T̄_xxV̄_xx⁻¹`, `h^x_z = V̄_xxS̄_xx⁻¹(T̄_xvΦ − S̄_xvΦR + Q̄_x) + V̄_xvΦR −
V̄_xxS̄_xx⁻¹T̄_xxV̄_xx⁻¹V̄_xvΦ`, solves `B̄E_t[x̄_{t+1}; v̄_{t+1}] = Ā[x̄_t; v̄_t] + C̄z_t`. -/
theorem eq_3_30 {Rw : Type*} [Fintype Rw] [DecidableEq Rw] {Ab Bb : Matrix Rw (X ⊕ V) K}
    {Cb : Matrix Rw Z K} {P : Matrix (X ⊕ V) Rw K} {Pl : Matrix Rw (X ⊕ V) K}
    {V11 Sxx Txx : Matrix X X K} {V12 Sxv Txv : Matrix X V K} {V21 : Matrix V X K}
    {V22 Svv Tvv : Matrix V V K} {Qx : Matrix X Z K} {Qv Φ : Matrix V Z K} {R : Matrix Z Z K}
    (hPl : Pl * P = 1) (hS : P * Bb * fromBlocks V11 V12 V21 V22 = fromBlocks Sxx Sxv 0 Svv)
    (hT : P * Ab * fromBlocks V11 V12 V21 V22 = fromBlocks Txx Txv 0 Tvv)
    (hQ : P * Cb = fromRows Qx Qv) (hΦ : Svv * Φ * R - Tvv * Φ = Qv) (hV11 : IsUnit V11.det)
    (hS11 : IsUnit Sxx.det) :
    Bb * fromBlocks (V11 * Sxx⁻¹ * Txx * V11⁻¹)
        (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ)
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * Txx * V11⁻¹))
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ) + (V22 - V21 * V11⁻¹ * V12) * Φ * R) =
      Ab * fromBlocks 1 0 (V21 * V11⁻¹) ((V22 - V21 * V11⁻¹ * V12) * Φ) +
        Cb * fromCols (0 : Matrix Z X K) (1 : Matrix Z Z K) := by
  set J := Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) - Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ with hJ
  -- the policy in the transformed variables
  have hPc : fromBlocks 1 0 (V21 * V11⁻¹) ((V22 - V21 * V11⁻¹ * V12) * Φ) =
      fromBlocks V11 V12 V21 V22 * fromBlocks V11⁻¹ (-(V11⁻¹ * V12 * Φ)) 0 Φ := by
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_zero, add_zero, mul_nonsing_inv _ hV11]
    · simp only [Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hV11]
      abel
    · rw [Matrix.mul_zero, add_zero]
    · simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
      abel
  have hPn : fromBlocks (V11 * Sxx⁻¹ * Txx * V11⁻¹)
        (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ)
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * Txx * V11⁻¹))
        (V21 * V11⁻¹ * (V11 * Sxx⁻¹ * (Txv * Φ - Sxv * Φ * R + Qx) + V12 * Φ * R -
          V11 * Sxx⁻¹ * Txx * V11⁻¹ * V12 * Φ) + (V22 - V21 * V11⁻¹ * V12) * Φ * R) =
      fromBlocks V11 V12 V21 V22 * fromBlocks (Sxx⁻¹ * Txx * V11⁻¹) J 0 (Φ * R) := by
    rw [fromBlocks_multiply]
    refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    · rw [hJ]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
      abel
    · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hV11]
    · rw [hJ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc,
        nonsing_inv_mul_cancel_left _ _ hV11]
      abel
  have hcancel : ∀ M N : Matrix Rw (X ⊕ Z) K, P * M = P * N → M = N := fun M N h => by
    rw [← Matrix.one_mul M, ← Matrix.one_mul N, ← hPl, Matrix.mul_assoc, Matrix.mul_assoc, h]
  refine hcancel _ _ ?_
  rw [hPn, hPc, Matrix.mul_add]
  simp only [← Matrix.mul_assoc]
  rw [hS, hT, hQ, fromBlocks_multiply, fromBlocks_multiply, fromRows_mul_fromCols, fromBlocks_add]
  refine fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hS11]
  · rw [hJ]
    simp only [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hS11]
    abel
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
  · rw [← hΦ]
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_one, Matrix.mul_assoc]
    abel

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Second order: the coefficients of the state variables

HM, §3.3.1–§3.3.2, (3.31)–(3.45), pp. 131–135. The second-order coefficients `h^x_ww`, `h^y_ww`
solve the linear system (3.42), obtained by differentiating the equilibrium conditions
`g(f(w)) = 0` twice with the chain rule (2.34) (`HM.PerturbationTools.eq_2_34`).

Setting (`σ` a parameter, set to `0` as in §3.3.2, so that the expectation drops out): states
`x ∈ ℝ^X`, shocks `z ∈ ℝ^Z`, jumps `y ∈ ℝ^Y`, `w = (x, z)`, equations indexed by `E`; the
arguments of `g` are `s = (x', z', y', x, z, y)` (type `soState`); policy functions
`h^x : ℝ^W → ℝ^X`, `h^y : ℝ^W → ℝ^Y` (`C²`); `u(w) = (h^x(w), Rz)` (3.33) (`soU`) and
`f(w) = (h^x(w), Rz, h^y(u(w)), x, z, h^y(w))` (3.32b) (`soF`). Derivatives are those of
`HM.PerturbationTools` (`crJac`, `crHess`, in the layouts (2.33)). The stationary point `w̄`
satisfies `u(w̄) = w̄`.

* (3.35): the block rows of `f_w` (`eq_3_35`).
* (3.36): `u_w = [[h^x_x, h^x_z], [0, R]]` (`eq_3_36`), and the chain rule
  `(h^y ∘ u)_w = h^y_wu_w` (`eq_3_36_chain`).
* (3.38): `u_ww = [h^x_ww; 0]` (`eq_3_38_x`, `eq_3_38_z`).
* (3.37): `(h^y ∘ u)_ww = (I ⊗ u_wᵀ)h^y_wwu_w + (h^y_x ⊗ I)h^x_ww` (`eq_3_37`).
* (3.39): the blocks of `f_ww` (`eq_3_39_xprime`, `eq_3_39_lin`, `eq_3_39_yprime`, `eq_3_39_y`).
* (3.34) and (3.40)–(3.42): `g ∘ f ≡ 0` implies
  `−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww` (`eq_3_42`).
* (3.43): its vec form (`eq_3_43`); (3.44)–(3.45): as a generalised Sylvester equation
  `AR − LB = C`, `DR − LE = F` (`eq_3_45`); the sizes quoted on p. 135 (`eq_3_43_sizes`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

variable {X Z Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y]
  [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- HM, (3.32a), p. 132: the arguments `s = (x', z', y', x, z, y)` of `g`. -/
abbrev soState (X Z Y : Type*) : Type _ := (X ⊕ Z ⊕ Y) ⊕ (X ⊕ Z ⊕ Y)

/-- **HM, (3.33)**, p. 132 (at `σ = 0`): `u(w) = (h^x(w), Rz)`. -/
def soU (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) : X ⊕ Z → ℝ :=
  Sum.elim (hx w) (R *ᵥ fun m => w (Sum.inr m))

/-- **HM, (3.32b)**, p. 132 (at `σ = 0`): `f(w) = (h^x(w), Rz, h^y(u(w)), x, z, h^y(w))`. -/
def soF (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ)
    (w : X ⊕ Z → ℝ) : soState X Z Y → ℝ :=
  Sum.elim (Sum.elim (hx w) (Sum.elim (R *ᵥ fun m => w (Sum.inr m)) (hy (soU hx R w))))
    (Sum.elim (fun i => w (Sum.inl i)) (Sum.elim (fun m => w (Sum.inr m)) (hy w)))

omit [Fintype X] [Fintype Z] in
/-- The partial derivative of a continuous linear functional is its value on the unit vector. -/
theorem so_pd_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd j (fun w => L w) w = L (Pi.single j 1) := by
  simp only [crPd, ContinuousLinearMap.fderiv]

omit [Fintype X] [Fintype Z] in
/-- A continuous linear functional has zero second partial derivatives. -/
theorem so_pd2_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j k : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd k (crPd j (fun w => L w)) w = 0 := by
  have h : crPd j (fun w => L w) = fun _ => L (Pi.single j 1) := funext (so_pd_clm L j)
  rw [h]
  simp only [crPd, fderiv_const_apply, _root_.zero_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq Z] in
/-- The `z`-component `w ↦ (Rz)_m` of `u` as a continuous linear functional. -/
theorem so_lin_R (R : Matrix Z Z ℝ) (m : Z) :
    (fun w : X ⊕ Z → ℝ => (R *ᵥ fun k => w (Sum.inr k)) m) =
      fun w => (∑ k, R m k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
        (Sum.inr k)) w := by
  funext w
  simp [mulVec, dotProduct]

omit [DecidableEq X] [DecidableEq Z] in
/-- The policy map `u` of (3.33) is `Cⁿ` when `h^x` is. -/
theorem so_soU_contDiff {n : WithTop ℕ∞} {hx : (X ⊕ Z → ℝ) → X → ℝ} (hhx : ContDiff ℝ n hx)
    (R : Matrix Z Z ℝ) : ContDiff ℝ n (soU hx R) := by
  refine contDiff_pi.2 fun r => ?_
  rcases r with i | m
  · exact contDiff_pi.1 hhx i
  · simp only [soU, Sum.elim_inr]
    rw [so_lin_R R m]
    exact ContinuousLinearMap.contDiff _

omit [DecidableEq Y] [DecidableEq X] [DecidableEq Z] in
/-- The map `f` of (3.32b) is `Cⁿ` when `h^x`, `h^y` are. -/
theorem so_soF_contDiff {n : WithTop ℕ∞} {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ n hx) (hhy : ContDiff ℝ n hy) (R : Matrix Z Z ℝ) :
    ContDiff ℝ n (soF hx hy R) := by
  refine contDiff_pi.2 fun r => ?_
  rcases r with (i | m | y) | (i | m | y)
  · exact contDiff_pi.1 hhx i
  · simp only [soF, Sum.elim_inl, Sum.elim_inr]
    rw [so_lin_R R m]
    exact ContinuousLinearMap.contDiff _
  · exact (contDiff_pi.1 hhy y).comp (so_soU_contDiff hhx R)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inl i)).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inr m)).contDiff
  · exact contDiff_pi.1 hhy y

omit [Fintype X] in
/-- **HM, (3.36)**, p. 133: `u_w = [[h^x_x, h^x_z], [0, R]]`: the `x`-rows of `u_w` are those of
`h^x_w`, the `z`-rows are `[0 R]`. -/
theorem eq_3_36 (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    (∀ i j, crJac (soU hx R) w (Sum.inl i) j = crJac hx w i j) ∧
      (∀ m i, crJac (soU hx R) w (Sum.inr m) (Sum.inl i) = 0) ∧
      ∀ m k, crJac (soU hx R) w (Sum.inr m) (Sum.inr k) = R m k := by
  classical
  refine ⟨fun i j => rfl, fun m i => ?_, fun m k => ?_⟩
  · simp only [crJac, soU, Sum.elim_inr]
    rw [so_lin_R R m, so_pd_clm]
    simp
  · simp only [crJac, soU, Sum.elim_inr]
    rw [so_lin_R R m, so_pd_clm]
    simp [Pi.single_apply]

omit [DecidableEq Y] in
/-- **HM, (3.36)**, p. 133: `(h^y ∘ u)_w = h^y_w u_w`, the third block row of `f_w` (3.35). -/
theorem eq_3_36_chain {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    crJac (fun w => hy (soU hx R w)) w = crJac hy (soU hx R w) * crJac (soU hx R) w := by
  ext y j
  simp only [crJac, mul_apply]
  exact eq_2_27 ((contDiff_pi.1 hhy y).differentiable (by norm_num)).differentiableAt
    ((so_soU_contDiff hhx R).differentiable (by simp)).differentiableAt j

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.35)**, p. 133: the block rows of `f_w`: `h^x_w`, `[0 R]` (the `z`-rows of `u_w`),
`(h^y ∘ u)_w`, `[I 0]`, `[0 I]`, `h^y_w`. -/
theorem eq_3_35 (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ)
    (w : X ⊕ Z → ℝ) :
    (∀ i j, crJac (soF hx hy R) w (Sum.inl (Sum.inl i)) j = crJac hx w i j) ∧
      (∀ m j, crJac (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inl m))) j =
        crJac (soU hx R) w (Sum.inr m) j) ∧
      (∀ y j, crJac (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inr y))) j =
        crJac (fun w => hy (soU hx R w)) w y j) ∧
      (∀ i j, crJac (soF hx hy R) w (Sum.inr (Sum.inl i)) j = (Pi.single j 1 : X ⊕ Z → ℝ)
        (Sum.inl i)) ∧
      (∀ m j, crJac (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inl m))) j =
        (Pi.single j 1 : X ⊕ Z → ℝ) (Sum.inr m)) ∧
      ∀ y j, crJac (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inr y))) j = crJac hy w y j :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun i j => so_pd_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inl i)) j w,
    fun m j => so_pd_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inr m)) j w, fun _ _ => rfl⟩

omit [Fintype X] in
/-- **HM, (3.38)**, p. 133: the `x`-rows of `u_ww` are `h^x_ww`. -/
theorem eq_3_38_x (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (i : X)
    (j k : X ⊕ Z) : crHess (soU hx R) w (Sum.inl i, j) k = crHess hx w (i, j) k := rfl

omit [Fintype X] in
/-- **HM, (3.38)**, p. 133: the `z`-rows of `u_ww` are zero. -/
theorem eq_3_38_z (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (m : Z)
    (j k : X ⊕ Z) : crHess (soU hx R) w (Sum.inr m, j) k = 0 := by
  simp only [crHess, soU, Sum.elim_inr]
  rw [so_lin_R R m]
  exact so_pd2_clm _ j k w

/-- **HM, (3.37)–(3.38)**, p. 133: at a point with `u(w̄) = w̄`,
`(h^y ∘ u)_ww = (I ⊗ u_wᵀ)h^y_wwu_w + (h^y_x ⊗ I)h^x_ww`. -/
theorem eq_3_37 {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 2 hx) (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) {w : X ⊕ Z → ℝ}
    (hfix : soU hx R w = w) :
    crHess (fun w => hy (soU hx R w)) w =
      ((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ) * crHess hy w * crJac (soU hx R) w +
        ((crJac hy w).submatrix id Sum.inl ⊗ₖ (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          crHess hx w := by
  rw [eq_2_34 hhy (so_soU_contDiff hhx R) w, hfix]
  congr 1
  ext ⟨y, j⟩ k
  rw [cr_entry_BI, cr_entry_BI, Fintype.sum_sum_type]
  simp only [eq_3_38_z, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [Fintype X] [Fintype Z] [Fintype E] [DecidableEq E] in
/-- If `F` vanishes identically, its Hessian matrix vanishes. -/
theorem so_crHess_zero {F : (X ⊕ Z → ℝ) → E → ℝ} (hF : ∀ w, F w = 0) (w : X ⊕ Z → ℝ) :
    crHess F w = 0 := by
  have h : F = fun _ => 0 := funext hF
  have h1 : ∀ j : X ⊕ Z, crPd j (fun _ : X ⊕ Z → ℝ => (0 : ℝ)) = fun _ => 0 :=
    fun j => funext fun v => by simp [crPd]
  ext ⟨e, j⟩ k
  simp only [crHess, Matrix.zero_apply]
  rw [h]
  change crPd k (crPd j (fun _ : X ⊕ Z → ℝ => (0 : ℝ))) w = 0
  rw [h1]
  simp [crPd]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `x'`-rows of `f_ww` are `h^x_ww`. -/
theorem eq_3_39_xprime (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (i : X) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inl (Sum.inl i), j) k = crHess hx w (i, j) k := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `y`-rows of `f_ww` are `h^y_ww`. -/
theorem eq_3_39_y (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (y : Y) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inr y)), j) k = crHess hy w (y, j) k := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
/-- **HM, (3.39)**, p. 134: the `y'`-rows of `f_ww` are `(h^y ∘ u)_ww`. -/
theorem eq_3_39_yprime (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (y : Y) (j k : X ⊕ Z) :
    crHess (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inr y)), j) k =
      crHess (fun w => hy (soU hx R w)) w (y, j) k := rfl

omit [Fintype Y] [DecidableEq Y] [Fintype X] in
/-- **HM, (3.39)**, p. 134: the `z'`-, `x`- and `z`-rows of `f_ww` are zero
(`f^i_ww = 0` for the linear components). -/
theorem eq_3_39_lin (hx : (X ⊕ Z → ℝ) → X → ℝ) (hy : (X ⊕ Z → ℝ) → Y → ℝ)
    (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (j k : X ⊕ Z) :
    (∀ m, crHess (soF hx hy R) w (Sum.inl (Sum.inr (Sum.inl m)), j) k = 0) ∧
      (∀ i, crHess (soF hx hy R) w (Sum.inr (Sum.inl i), j) k = 0) ∧
      ∀ m, crHess (soF hx hy R) w (Sum.inr (Sum.inr (Sum.inl m)), j) k = 0 := by
  refine ⟨fun m => ?_, fun i => ?_, fun m => ?_⟩
  · simp only [crHess, soF, Sum.elim_inl, Sum.elim_inr]
    rw [so_lin_R R m]
    exact so_pd2_clm _ j k w
  · exact so_pd2_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inl i)) j k w
  · exact so_pd2_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ)
      (Sum.inr m)) j k w

/-- **HM, (3.34) and (3.40)–(3.42)**, pp. 133–134: if the policy functions solve the
(deterministic, `σ = 0`) equilibrium conditions, `g(f(w)) = 0` for all `w`, and `u(w̄) = w̄`, then
at `w̄`, with `A₁ = (I ⊗ f_wᵀ)g_ssf_w`, `B₁ = g_y ⊗ I`, `B₂ = g_x' ⊗ I`, `B₃ = g_y' ⊗ I`,
`C₁ = I ⊗ C₂ᵀ`, `C₂ = u_w`, `C₃ = h^y_x ⊗ I`:
`−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + (B₂ + B₃C₃)h^x_ww`. -/
theorem eq_3_42 {g : (soState X Z Y → ℝ) → E → ℝ} (hg : ContDiff ℝ 2 g)
    {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ} (hhx : ContDiff ℝ 2 hx)
    (hhy : ContDiff ℝ 2 hy) (R : Matrix Z Z ℝ) (heq : ∀ w, g (soF hx hy R w) = 0)
    {w : X ⊕ Z → ℝ} (hfix : soU hx R w = w) :
    -(((1 : Matrix E E ℝ) ⊗ₖ (crJac (soF hx hy R) w)ᵀ) * crHess g (soF hx hy R w) *
        crJac (soF hx hy R) w) =
      ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) * crHess hy w +
        ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          (((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ) * crHess hy w *
            crJac (soU hx R) w) +
        ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ
          (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ) +
          ((crJac g (soF hx hy R w)).submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
            (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ)) *
          ((crJac hy w).submatrix id Sum.inl ⊗ₖ (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℝ))) *
          crHess hx w := by
  have h0 := eq_2_34 hg (so_soF_contDiff hhx hhy R) w
  rw [so_crHess_zero heq w] at h0
  rw [← eq_neg_of_add_eq_zero_right h0.symm]
  have hyp := eq_3_37 hhx hhy R hfix
  ext ⟨e, j⟩ k
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_mul, Matrix.add_apply,
    Matrix.mul_assoc _ _ (crHess hx w), cr_entry_BI, cr_entry_BI, cr_entry_BI, cr_entry_BI,
    cr_entry_BI]
  obtain ⟨l1, l2, l3⟩ := eq_3_39_lin hx hy R w j k
  simp only [Fintype.sum_sum_type, eq_3_39_xprime, eq_3_39_y, eq_3_39_yprime, hyp,
    Matrix.add_apply, submatrix_apply, id, mul_add, Finset.sum_add_distrib, l1, l2, l3,
    mul_zero, Finset.sum_const_zero, zero_add]
  ring

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] in
/-- **HM, (3.43)**, p. 134: with (12.21c), the system (3.42)
`B₁h^y_ww + B₃C₁h^y_wwC₂ + Dh^x_ww` (`D = B₂ + B₃C₃`) in vec form is
`[I ⊗ B₁ + C₂ᵀ ⊗ B₃C₁, I ⊗ D][vec h^y_ww; vec h^x_ww]`. -/
theorem eq_3_43 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (B1 B3C1 : Matrix P Q ℝ) (D : Matrix P Qx ℝ) (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ)
    (C2 : Matrix Wd Wd ℝ) :
    vec (B1 * Hy + B3C1 * Hy * C2 + D * Hx) =
      fromCols ((1 : Matrix Wd Wd ℝ) ⊗ₖ B1 + C2ᵀ ⊗ₖ B3C1) ((1 : Matrix Wd Wd ℝ) ⊗ₖ D) *ᵥ
        Sum.elim (vec Hy) (vec Hx) := by
  rw [fromCols_mulVec_sumElim, add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    kronecker_mulVec_vec, transpose_one, transpose_transpose, Matrix.mul_one, Matrix.mul_one,
    vec_add, vec_add]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y]
  [Fintype E] [DecidableEq E] in
/-- **HM, (3.44)–(3.45)**, p. 135: (3.42), `−A₁ = B₁h^y_ww + B₃C₁h^y_wwC₂ + Dh^x_ww`, is the
generalised Sylvester equation (Kågström and Poromaa) `AR − LB = C`, `DR − LE = F` (3.44) with
`A = [B₁, D]`, `R = [h^y_ww; h^x_ww]`, `B = −C₂`, `C = −A₁`, `D = [B₃C₁, 0]`, `E = I`, `F = 0`:
the second equation defines `L`. -/
theorem eq_3_45 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (B1 B3C1 : Matrix P Q ℝ) (D : Matrix P Qx ℝ) (A1 : Matrix P Wd ℝ) (Hy : Matrix Q Wd ℝ)
    (Hx : Matrix Qx Wd ℝ) (C2 : Matrix Wd Wd ℝ) :
    -A1 = B1 * Hy + B3C1 * Hy * C2 + D * Hx ↔
      ∃ L : Matrix P Wd ℝ, fromCols B1 D * fromRows Hy Hx - L * (-C2) = -A1 ∧
        fromCols B3C1 (0 : Matrix P Qx ℝ) * fromRows Hy Hx - L * (1 : Matrix Wd Wd ℝ) = 0 := by
  simp only [fromCols_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_neg,
    sub_neg_eq_add, sub_eq_zero]
  constructor
  · intro h
    exact ⟨B3C1 * Hy, by rw [h]; abel, rfl⟩
  · rintro ⟨L, h1, h2⟩
    rw [← h1, ← h2]
    abel

omit [DecidableEq X] [DecidableEq Z] [DecidableEq Y] [Fintype E] [DecidableEq E] in
/-- HM, p. 135: the vec system (3.43) has `(n(x) + n(y))n(w)²` equations (rows indexed by
`w × (e × w)`), while `A` in (3.45) is `(n(x) + n(y))n(w)` square. -/
theorem eq_3_43_card :
    Fintype.card ((X ⊕ Z) × ((X ⊕ Y) × (X ⊕ Z))) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) ^ 2 ∧
      Fintype.card ((X ⊕ Y) × (X ⊕ Z)) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) := by
  constructor
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring
  · simp only [Fintype.card_prod, Fintype.card_sum]

/-- HM, p. 135: the sizes quoted for Example 1.6.1 (`n(x) = n(z) = 1`, `n(y) = 7`: `32 × 32`
and `16 × 16`) and the Smets–Wouters model (`n(x) = 9`, `n(z) = 6`, `n(y) = 24`: `7425 × 7425`
and `495 × 495`), and the memory factor `225`. -/
theorem eq_3_43_sizes :
    (1 + 7) * (1 + 1) ^ 2 = 32 ∧ (1 + 7) * (1 + 1) = 16 ∧ (9 + 24) * (9 + 6) ^ 2 = 7425 ∧
      (9 + 24) * (9 + 6) = 495 ∧ 7425 ^ 2 = 225 * 495 ^ 2 := by
  norm_num

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Second order: the coefficients of the perturbation parameter

HM, §3.3.3, (3.46)–(3.53), pp. 135–138. The shock `ε` takes the value `e k` with probability
`p k`, with `E ε = 0` and `E εεᵀ = I` (`HM.PerturbationTools.IsCanonShock`); `η = Ωε`; expectations
are the finite sums `∑ₖ pₖ (·)`.

* The trace step on p. 138: `E[ηᵀMη] = tr(MΩΩᵀ)` (`so_trace_expect`), from `E ηηᵀ = ΩΩᵀ`
  (`so_cov`), and `E[(Nη)ᵀG(Nη)] = tr(NᵀGNΩΩᵀ)` (`so_quad_expect`).
* (3.52): the block-trace operator `trm` (`trm`) and its expectation form
  `E[(ηᵀX₁η, …, ηᵀX_mη)] = trm(XΩΩᵀ)` (`trm_expect`); `E M₁₁ = trm((I ⊗ ΩΩᵀ)h^y_zz)`
  (`eq_3_51_expect`).
* (3.48)–(3.51): `f_σ = NΩε` with `N` (`soN`, `eq_3_48`) and
  `f_σσ = (h^x_σσ, 0, M, 0, 0, h^y_σσ)` (`soFss`).
* (3.53): from the expectation of (3.46),
  `−trm((I ⊗ Nᵀ)g_ssNΩΩᵀ) − g_y'trm((I ⊗ ΩΩᵀ)h^y_zz)`
  `= (g_y + g_y')h^y_σσ + (g_x' + g_y'h^y_x)h^x_σσ` (`eq_3_53`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

/-- **HM, (3.52)**, p. 138 (Gomme and Klein 2011): the block-trace operator: for `X` made of `m`
square blocks `X₁, …, X_m` stacked vertically, `trm X = (tr X₁, …, tr X_m)`. -/
def trm {m n : Type*} [Fintype n] (A : Matrix (m × n) n ℝ) : m → ℝ :=
  fun i => ∑ j, A (i, j) j

/-- HM, p. 94: `E[(Ωε)ₐ(Ωε)_b] = (ΩΩᵀ)ₐ_b` for a shock with `E εεᵀ = I`. -/
theorem so_cov {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e)
    (Om : Matrix (Fin nz) (Fin nz) ℝ) (a b : Fin nz) :
    ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) = (Om * Omᵀ) a b := by
  have h1 : ∀ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) =
      ∑ s, ∑ r, Om a s * Om b r * (p k * (e k s * e k r)) := fun k => by
    rw [canon_prod2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  calc ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)
      = ∑ k, ∑ s, ∑ r, Om a s * Om b r * (p k * (e k s * e k r)) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ s, ∑ r, Om a s * Om b r * ∑ k, p k * (e k s * e k r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ s, Om a s * Om b s := by
        simp_rw [hε.cov_id]
        simp [mul_ite]
    _ = (Om * Omᵀ) a b := by simp [mul_apply]

/-- **HM, p. 138**: `E[ηᵀMη] = tr(MΩΩᵀ)` for `η = Ωε`, `E εεᵀ = I`. -/
theorem so_trace_expect {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om M : Matrix (Fin nz) (Fin nz) ℝ) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k))) = (M * (Om * Omᵀ)).trace := by
  have h0 : ∀ (q : ℝ) (v : Fin nz → ℝ), q * (v ⬝ᵥ (M *ᵥ v)) =
      ∑ a, ∑ b, M a b * (q * (v a * v b)) := fun q v => by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h1 : ∀ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k))) =
      ∑ a, ∑ b, M a b * (p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)) := fun k => h0 _ _
  have hsym : ∀ a b, (Om * Omᵀ) a b = (Om * Omᵀ) b a := fun a b => by
    simp only [mul_apply, transpose_apply, mul_comm]
  calc ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ (M *ᵥ (Om *ᵥ e k)))
      = ∑ k, ∑ a, ∑ b, M a b * (p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b)) :=
        Finset.sum_congr rfl fun k _ => h1 k
    _ = ∑ a, ∑ b, M a b * ∑ k, p k * ((Om *ᵥ e k) a * (Om *ᵥ e k) b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, M a b * (Om * Omᵀ) b a := by simp_rw [so_cov hε Om, hsym]
    _ = (M * (Om * Omᵀ)).trace := by simp only [Matrix.trace, Matrix.diag, mul_apply]

/-- **HM, p. 138**: `E[(NΩε)ᵀG(NΩε)] = tr(NᵀGNΩΩᵀ)`. -/
theorem so_quad_expect {nz K : ℕ} {S : Type*} [Fintype S] {p : Fin K → ℝ}
    {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (N : Matrix S (Fin nz) ℝ) (G : Matrix S S ℝ) :
    ∑ k, p k * ((N *ᵥ (Om *ᵥ e k)) ⬝ᵥ (G *ᵥ (N *ᵥ (Om *ᵥ e k)))) =
      (Nᵀ * G * N * (Om * Omᵀ)).trace := by
  rw [← so_trace_expect hε Om (Nᵀ * G * N)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (Om *ᵥ e k) Nᵀ, vecMul_transpose]

/-- **HM, (3.52)**, p. 138: `E[(ηᵀX₁η, …, ηᵀX_mη)] = trm(XΩΩᵀ)` for `η = Ωε`. -/
theorem trm_expect {nz K : ℕ} {m : Type*} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (X : Matrix (m × Fin nz) (Fin nz) ℝ) (i : m) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => X (i, a) b) *ᵥ (Om *ᵥ e k))) =
      trm (X * (Om * Omᵀ)) i :=
  so_trace_expect hε Om _

/-- HM, p. 138: `trm((I ⊗ A)H) = trm(HA)`: the blocks `AHᵢ` and `HᵢA` have equal traces. -/
theorem trm_kron_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (A : Matrix n n ℝ)
    (H : Matrix (m × n) n ℝ) : trm (((1 : Matrix m m ℝ) ⊗ₖ A) * H) = trm (H * A) := by
  funext i
  have hent : ∀ j b, (((1 : Matrix m m ℝ) ⊗ₖ A) * H) (i, j) b = ∑ c, A j c * H (i, c) b := by
    intro j b
    simp [mul_apply, Fintype.sum_prod_type, one_apply]
  simp only [trm, hent, mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
    mul_comm (A j c) (H (i, c) j)

/-- **HM, (3.51)**, p. 138: `E M₁₁ = (tr(h^{y₁}_zzΩΩᵀ), …) = trm((I ⊗ ΩΩᵀ)h^y_zz)`, where
`M₁₁ = (ηᵀh^{yᵢ}_zzη)ᵢ`. -/
theorem eq_3_51_expect {nz K : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] {p : Fin K → ℝ}
    {e : Fin K → Fin nz → ℝ} (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (Hzz : Matrix (Y × Fin nz) (Fin nz) ℝ) (i : Y) :
    ∑ k, p k * ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (i, a) b) *ᵥ (Om *ᵥ e k))) =
      trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) i := by
  rw [trm_kron_comm, trm_expect hε]

/-- **HM, (3.48)**, p. 136: `f_σ = NΩε_{t+1}` with `N = [0; I; h^y_z; 0; 0; 0]` (rows
`x', z', y', x, z, y`). -/
def soN {X Y : Type*} {nz : ℕ} (hyz : Matrix Y (Fin nz) ℝ) :
    Matrix (soState X (Fin nz) Y) (Fin nz) ℝ :=
  fromRows (fromRows 0 (fromRows 1 hyz)) (fromRows 0 (fromRows 0 0))

/-- **HM, (3.47)–(3.48)**, p. 136: with `h^x_σ = 0`, `h^y_σ = 0` ((2.32a)), the vector
`f_σ = (h^x_σ, η, h^y_xh^x_σ + h^y_zη + h^y_σ, 0, 0, h^y_σ)` of (3.47) is `Nη`, `η = Ωε_{t+1}`. -/
theorem eq_3_48 {X Y : Type*} [Fintype X] {nz : ℕ} (hyx : Matrix Y X ℝ)
    (hyz : Matrix Y (Fin nz) ℝ) {hxs : X → ℝ} {hys : Y → ℝ} (hxs0 : hxs = 0) (hys0 : hys = 0)
    (η : Fin nz → ℝ) :
    (Sum.elim (Sum.elim hxs (Sum.elim η (hyx *ᵥ hxs + hyz *ᵥ η + hys)))
      (Sum.elim 0 (Sum.elim 0 hys)) : soState X (Fin nz) Y → ℝ) = soN hyz *ᵥ η := by
  subst hxs0 hys0
  simp only [soN, fromRows_mulVec, zero_mulVec, one_mulVec, mulVec_zero, zero_add, add_zero]

/-- **HM, (3.49)**, p. 136: `f_σσ = (h^x_σσ, 0, M, 0, 0, h^y_σσ)`. -/
def soFss {X Y : Type*} {nz : ℕ} (hxss : X → ℝ) (Mv hyss : Y → ℝ) :
    soState X (Fin nz) Y → ℝ :=
  Sum.elim (Sum.elim hxss (Sum.elim 0 Mv)) (Sum.elim 0 (Sum.elim 0 hyss))

/-- The block `i` of `(I ⊗ Nᵀ)GN` is `NᵀGᵢN`. -/
theorem so_block_IAH {S E Z : Type*} [Fintype S] [Fintype E] [DecidableEq E]
    (N : Matrix S Z ℝ) (G : Matrix (E × S) S ℝ) (i : E) :
    (Matrix.of fun a b => (((1 : Matrix E E ℝ) ⊗ₖ Nᵀ) * G * N) (i, a) b) =
      Nᵀ * (Matrix.of fun r1 r2 => G (i, r1) r2) * N := by
  ext a b
  rw [of_apply, cr_entry_IAH]
  simp only [mul_apply, transpose_apply, of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => by ring

/-- HM, p. 137: `g_sf_σσ = g_x'h^x_σσ + g_y'M + g_yh^y_σσ` (the other blocks of `f_σσ` are zero). -/
theorem so_gs_fss {X Y E : Type*} [Fintype X] [Fintype Y] {nz : ℕ}
    (gs : Matrix E (soState X (Fin nz) Y) ℝ) (hxss : X → ℝ) (Mv hyss : Y → ℝ) :
    gs *ᵥ soFss hxss Mv hyss =
      gs.submatrix id (fun j => Sum.inl (Sum.inl j)) *ᵥ hxss +
        gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ Mv +
        gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) *ᵥ hyss := by
  funext i
  simp only [mulVec, dotProduct, soFss, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.add_apply,
    submatrix_apply, id]

/-- **HM, (3.46)–(3.53)**, pp. 135–138: if the expectation of the second `σ`-derivative (3.46)
vanishes for each equation `i`,
`E[(f_σ)ᵀgⁱ_ssf_σ + (g_sf_σσ)ᵢ] = 0` with `f_σ = NΩε` (3.48) and
`f_σσ = (h^x_σσ, 0, M₁₁ + h^y_σσ + h^y_xh^x_σσ, 0, 0, h^y_σσ)` (3.49)–(3.51), then
`−trm((I ⊗ Nᵀ)g_ssNΩΩᵀ) − g_y'trm((I ⊗ ΩΩᵀ)h^y_zz)`
`= (g_y + g_y')h^y_σσ + (g_x' + g_y'h^y_x)h^x_σσ`. -/
theorem eq_3_53 {X Y E : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype E]
    [DecidableEq E] {nz K : ℕ} {p : Fin K → ℝ} {e : Fin K → Fin nz → ℝ}
    (hε : IsCanonShock p e) (Om : Matrix (Fin nz) (Fin nz) ℝ)
    (gs : Matrix E (soState X (Fin nz) Y) ℝ)
    (gss : Matrix (E × soState X (Fin nz) Y) (soState X (Fin nz) Y) ℝ)
    (hyz : Matrix Y (Fin nz) ℝ) (hyx : Matrix Y X ℝ) (Hzz : Matrix (Y × Fin nz) (Fin nz) ℝ)
    (hxss : X → ℝ) (hyss : Y → ℝ)
    (h346 : ∀ i, ∑ k, p k *
      ((soN hyz *ᵥ (Om *ᵥ e k)) ⬝ᵥ
          ((Matrix.of fun a b => gss (i, a) b) *ᵥ (soN hyz *ᵥ (Om *ᵥ e k))) +
        (gs *ᵥ soFss hxss
          ((fun j => (Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k))) + hyss +
            hyx *ᵥ hxss) hyss) i) = 0) :
    -trm (((1 : Matrix E E ℝ) ⊗ₖ (soN (X := X) hyz)ᵀ) * gss * soN hyz * (Om * Omᵀ)) -
        gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ
          trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) =
      (gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) +
          gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j)))) *ᵥ hyss +
        (gs.submatrix id (fun j => Sum.inl (Sum.inl j)) +
          gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) * hyx) *ᵥ hxss := by
  funext i
  have h := h346 i
  simp only [mul_add, Finset.sum_add_distrib] at h
  rw [so_quad_expect hε Om, ← so_block_IAH] at h
  have hq : ∀ Xm : Matrix (E × Fin nz) (Fin nz) ℝ,
      ((Matrix.of fun a b => Xm (i, a) b) * (Om * Omᵀ)).trace = trm (Xm * (Om * Omᵀ)) i :=
    fun Xm => rfl
  rw [hq] at h
  have hM := eq_3_51_expect hε Om Hzz
  have hlin : ∑ k, p k * (gs *ᵥ soFss hxss
      ((fun j => (Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k))) + hyss +
        hyx *ᵥ hxss) hyss) i =
      (gs.submatrix id (fun j => Sum.inl (Sum.inl j)) *ᵥ hxss) i +
        (gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ
          (trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) + hyss + hyx *ᵥ hxss)) i +
        (gs.submatrix id (fun j => Sum.inr (Sum.inr (Sum.inr j))) *ᵥ hyss) i := by
    simp_rw [so_gs_fss, mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hε.sum_one, one_mul]
    have hrow : ∀ v : Y → ℝ, (gs.submatrix id (fun j => Sum.inl (Sum.inr (Sum.inr j))) *ᵥ v) i =
        ∑ j, gs (i) (Sum.inl (Sum.inr (Sum.inr j))) * v j := fun v => rfl
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hkey : ∑ j, ∑ k, p k * (gs i (Sum.inl (Sum.inr (Sum.inr j))) *
        ((Om *ᵥ e k) ⬝ᵥ ((Matrix.of fun a b => Hzz (j, a) b) *ᵥ (Om *ᵥ e k)))) =
        ∑ j, gs i (Sum.inl (Sum.inr (Sum.inr j))) *
          trm (((1 : Matrix Y Y ℝ) ⊗ₖ (Om * Omᵀ)) * Hzz) j :=
      Finset.sum_congr rfl fun j _ => by
        rw [← hM j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [hkey]
  rw [hlin] at h
  simp only [Pi.add_apply, mulVec_add] at h
  simp only [Pi.sub_apply, Pi.neg_apply, add_mulVec, Pi.add_apply, ← mulVec_mulVec]
  linarith

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Third order: the linear systems and the role of the third moments

HM, §3.4, (3.54)–(3.61), pp. 139–143, and Appendix A.6, pp. 152–154.

* (3.58)–(3.59): the system (3.55a) for `h^y_www`, `h^x_www` has the structure of (3.42); its vec
  form and its generalised Sylvester form are those of (3.43) and (3.45) with `n(w)²` in place of
  `n(w)` (`eq_3_58`, `eq_3_59`); the sizes `m₁`, `m₂` of (3.59b) (`eq_3_59_sizes`).
* (A.6.2): `E[(ηᵀ ⊗ ηᵀ)Mη] = tr(MS)` with `S = E[η(ηᵀ ⊗ ηᵀ)]` (2.21e) (`thirdMoment`,
  `eq_A_6_2_expect`); the book applies it to `M = (Nᵀ ⊗ Nᵀ)gⁱ_sssN` after (12.19c)
  (`HM.LinearAlgebra.eq_12_19c`).
* (A.6.6): `E[u_σᵀh^{yᵢ}_uuu_σσ] = 0` because `E η = 0` and `h^y_σx = 0` (`eq_A_6_6_zero`).
* (3.61): every term of `A` is linear in `S`; if `S = 0` the system is homogeneous and, when its
  coefficient matrix is nonsingular, `h_σσσ = 0` (`eq_3_61_S_zero`); symmetric innovations give
  `S = 0` (`HM.PerturbationTools.eq_2_22_third_moments_zero`).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

/-- **HM, (3.58)**, p. 141: the vec form of (3.55a),
`−vec(∑Pᵢ) = [I ⊗ Q₃ + R₂ᵀ ⊗ Q₂R₁, I ⊗ (Q₁ + Q₂R₃)][vec h^y_www; vec h^x_www]`
(with `R₁, R₂, R₃` the `S₁, S₂, S₃` of (3.55e)–(3.55g)). -/
theorem eq_3_58 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (Q3 Q2R1 : Matrix P Q ℝ) (Q1Q2R3 : Matrix P Qx ℝ) (Psum : Matrix P Wd ℝ)
    (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ) (R2 : Matrix Wd Wd ℝ)
    (h : -Psum = Q3 * Hy + Q2R1 * Hy * R2 + Q1Q2R3 * Hx) :
    -vec Psum = fromCols ((1 : Matrix Wd Wd ℝ) ⊗ₖ Q3 + R2ᵀ ⊗ₖ Q2R1)
      ((1 : Matrix Wd Wd ℝ) ⊗ₖ Q1Q2R3) *ᵥ Sum.elim (vec Hy) (vec Hx) := by
  rw [← eq_3_43, ← h]
  rfl

/-- **HM, (3.59)**, pp. 141–142: (3.55a) is the generalised Sylvester equation `AR − LB = C`,
`DR − LE = F` with `A = [Q₃, Q₁ + Q₂R₃]`, `R = [h^y_www; h^x_www]`, `B = −R₂`, `C = −∑Pᵢ`,
`D = [Q₂R₁, 0]`, `E = I`, `F = 0`. -/
theorem eq_3_59 {P Q Qx Wd : Type*} [Fintype Q] [Fintype Qx] [Fintype Wd] [DecidableEq Wd]
    (Q3 Q2R1 : Matrix P Q ℝ) (Q1Q2R3 : Matrix P Qx ℝ) (Psum : Matrix P Wd ℝ)
    (Hy : Matrix Q Wd ℝ) (Hx : Matrix Qx Wd ℝ) (R2 : Matrix Wd Wd ℝ) :
    -Psum = Q3 * Hy + Q2R1 * Hy * R2 + Q1Q2R3 * Hx ↔
      ∃ L : Matrix P Wd ℝ, fromCols Q3 Q1Q2R3 * fromRows Hy Hx - L * (-R2) = -Psum ∧
        fromCols Q2R1 (0 : Matrix P Qx ℝ) * fromRows Hy Hx - L * (1 : Matrix Wd Wd ℝ) = 0 :=
  eq_3_45 Q3 Q2R1 Q1Q2R3 Psum Hy Hx R2

/-- HM, (3.59b), p. 142: `m₁ = [n(x) + n(y)]n(w)²` rows and `m₂ = n(x)n(w)²` columns of the zero
block: the row count of `h^x_www`, `h^y_www` stacked. -/
theorem eq_3_59_sizes {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y] :
    Fintype.card ((X ⊕ Y) × (X ⊕ Z) × (X ⊕ Z)) =
        (Fintype.card X + Fintype.card Y) * (Fintype.card X + Fintype.card Z) ^ 2 ∧
      Fintype.card (X × (X ⊕ Z) × (X ⊕ Z)) =
        Fintype.card X * (Fintype.card X + Fintype.card Z) ^ 2 := by
  constructor
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring
  · simp only [Fintype.card_prod, Fintype.card_sum]
    ring

/-- **HM, (2.21e)**, p. 94: the third-moment matrix `S = E[η(ηᵀ ⊗ ηᵀ)]` of a finitely supported
`η` (value `η k` with probability `p k`): row `c`, column `(a, b)` holds `E[η_cη_aη_b]`. -/
def thirdMoment {K : ℕ} {Z : Type*} (p : Fin K → ℝ) (η : Fin K → Z → ℝ) : Matrix Z (Z × Z) ℝ :=
  fun c ab => ∑ k, p k * (η k c * η k ab.1 * η k ab.2)

/-- **HM, (A.6.2)**, p. 152: `E[(ηᵀ ⊗ ηᵀ)Mη] = tr(MS)` (the third and fourth steps of (A.6.2):
(12.17b) and the definition of `S`). -/
theorem eq_A_6_2_expect {K : ℕ} {Z : Type*} [Fintype Z] (p : Fin K → ℝ) (η : Fin K → Z → ℝ)
    (M : Matrix (Z × Z) Z ℝ) :
    ∑ k, p k * ∑ ab : Z × Z, η k ab.1 * η k ab.2 * (M *ᵥ η k) ab =
      (M * thirdMoment p η).trace := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, thirdMoment, mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring

/-- **HM, (A.6.6)**, p. 154: with `u_σ = (0, η, 1)`, `u_σσ = (h^x_σσ, 0, 0)` and `h^{yᵢ}_σx = 0`
((2.32)), `E[u_σᵀh^{yᵢ}_uuu_σσ] = 0` since `E η = 0`. -/
theorem eq_A_6_6_zero {K : ℕ} {X Z : Type*} [Fintype X] [Fintype Z] (p : Fin K → ℝ)
    (η : Fin K → Z → ℝ) (hmean : ∑ k, p k • η k = 0) (H : Matrix (X ⊕ Z ⊕ Unit) (X ⊕ Z ⊕ Unit) ℝ)
    (hσx : ∀ i, H (Sum.inr (Sum.inr ())) (Sum.inl i) = 0) (hxss : X → ℝ) :
    ∑ k, p k * (Sum.elim 0 (Sum.elim (η k) (fun _ => 1)) ⬝ᵥ (H *ᵥ Sum.elim hxss 0)) = 0 := by
  set c : Z → ℝ := fun z => ∑ x, H (Sum.inr (Sum.inl z)) (Sum.inl x) * hxss x with hc
  have hval : ∀ k, Sum.elim 0 (Sum.elim (η k) (fun _ => 1)) ⬝ᵥ (H *ᵥ Sum.elim hxss 0) =
      ∑ z, η k z * c z := fun k => by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, mul_zero, add_zero, hσx, hc]
  have h1 : ∀ z, ∑ k, p k * η k z = 0 := fun z => by
    have := congrFun hmean z
    simpa [Finset.sum_apply] using this
  simp_rw [hval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [show ∑ k, p k * (η k z * c z) = (∑ k, p k * η k z) * c z by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring, h1 z, zero_mul]

/-- **HM, (3.61)**, p. 143: the right-hand side `A` of (3.61) is a sum of terms linear in the
third-moment matrix `S`. If `S = 0` (e.g. symmetric independent innovations, (2.22)), the system
`−A = Ch_σσσ` is homogeneous, and if `C = [g_y + g_y', g_x' + g_y'h^y_x]` is nonsingular its
solution is `h_σσσ = 0`. -/
theorem eq_3_61_S_zero {E Y Z V : Type*} [Fintype Y] [Fintype Z] [DecidableEq Y] [Fintype V]
    {M1 M2 : Matrix (E × (Z × Z)) Z ℝ} {gy' : Matrix E Y ℝ}
    {hzzz : Matrix (Y × (Z × Z)) Z ℝ} {C : Matrix E V ℝ} {S : Matrix Z (Z × Z) ℝ}
    {v : V → ℝ}
    (hsys : -(trm (M1 * S) + (3 : ℝ) • trm (M2 * S) +
      gy' *ᵥ trm (((1 : Matrix Y Y ℝ) ⊗ₖ S) * hzzz)) = C *ᵥ v)
    (hS : S = 0) (hC : Function.Injective C.mulVec) : v = 0 := by
  subst hS
  refine hC ?_
  rw [← hsys, mulVec_zero]
  have hE : trm (0 : Matrix (E × (Z × Z)) (Z × Z) ℝ) = 0 := funext fun i => by simp [trm]
  have hY : trm (0 : Matrix (Y × Z) Z ℝ) = 0 := funext fun i => by simp [trm]
  simp [Matrix.mul_zero, hE, hY]

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Third order: the coefficients of the state variables

HM, §3.4.2, (3.55)–(3.57), pp. 139–141. Differentiating `g(f(w)) = 0` three times with Binning's
chain rule (2.35) (`HM.PerturbationTools.eq_2_35`), in the setting of `SecondOrder.lean`
(`σ = 0`, `f` of (3.32b), `u` of (3.33), a stationary point `u(w̄) = w̄`).

* `tsFirst`, `tsMid`: the first term and the sum of the second to fourth terms of (2.35), so
  that (2.35) reads `p_www = tsFirst + tsMid + (g_s ⊗ I_{n(w)²})f_www` (`ts_chain`).
* (3.57): `P₆ = (h^y ∘ u)_www = S₁h^y_wwwS₂ + [terms 2–4] + S₃h^x_www` with
  `S₁ = I ⊗ S₂ᵀ ⊗ S₂ᵀ`, `S₂ = u_w`, `S₃ = h^y_x ⊗ I_{n(w)²}` (`eq_3_57`).
* (3.56): `(g_s ⊗ I_{n(w)²})f_www = Q₁h^x_www + Q₂P₆ + Q₃h^y_www` (`eq_3_56`).
* (3.55a): `−∑ᵢ₌₁⁵ Pᵢ = Q₃h^y_www + Q₂S₁h^y_wwwS₂ + (Q₁ + Q₂S₃)h^x_www` (`eq_3_55a`), with
  `P₁ = tsFirst`, `P₂ + P₃ + P₄ = tsMid` for `g ∘ f` and `P₅ = Q₂·tsMid` for `h^y ∘ u`.

The index pairs `(i, (j, k))` of the Kronecker products with `I_{n(w)²}` are re-associated to
`((i, j), k)` by `Equiv.prodAssoc`, as in `eq_2_35`. The book's notation in (3.56)–(3.59) is
garbled (`I_{n(w)w}` for `I_{n(w)²}`, `Δ` for `P₆`, `S₁`, `S₂` reused in (3.57), `R₁`–`R₃` for
`S₁`–`S₃` in (3.58)–(3.59)); the statements here use the definitions of (3.55e)–(3.55g).
-/

namespace HM.PerturbationSolutions

open Matrix HM.PerturbationTools
open scoped Kronecker

variable {X Z Y E : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y]
  [DecidableEq Y] [Fintype E] [DecidableEq E]

/-- HM, (2.35), p. 104: the first term `(I ⊗ f_wᵀ ⊗ f_wᵀ)g_sssf_w` of the third-order chain
rule for `G ∘ f`. -/
noncomputable def tsFirst {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] (G : (κ → ℝ) → ν → ℝ) (f : (ι → ℝ) → κ → ℝ)
    (w : ι → ℝ) : Matrix ((ν × ι) × ι) ι ℝ :=
  ((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ ⊗ₖ (crJac f w)ᵀ) * crThird G (f w) * crJac f w

/-- HM, (2.35), p. 104: the second to fourth terms of the third-order chain rule for `G ∘ f`. -/
noncomputable def tsMid {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Fintype ν] [DecidableEq ν] (G : (κ → ℝ) → ν → ℝ) (f : (ι → ℝ) → κ → ℝ)
    (w : ι → ℝ) : Matrix ((ν × ι) × ι) ι ℝ :=
  ((1 : Matrix ν ν ℝ) ⊗ₖ (crHessTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι) id *
      crHess G (f w) * crJac f w +
    (((1 : Matrix ν ν ℝ) ⊗ₖ (crJac f w)ᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) *
      (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w +
    ((1 : Matrix ν ν ℝ) ⊗ₖ (crJacTilde f w)ᵀ).submatrix (Equiv.prodAssoc ν ι ι)
      (Equiv.prodAssoc ν κ ι) * (crHess G (f w) ⊗ₖ (1 : Matrix ι ι ℝ)) * crHess f w

/-- HM, (3.55b)–(3.55d), (3.55g), p. 139: `B ⊗ I_{n(w)²}` with the index pairs re-associated. -/
def tsKron {ι κ ν : Type*} [DecidableEq ι] (B : Matrix ν κ ℝ) :
    Matrix ((ν × ι) × ι) ((κ × ι) × ι) ℝ :=
  (B ⊗ₖ (1 : Matrix (ι × ι) (ι × ι) ℝ)).submatrix (Equiv.prodAssoc ν ι ι)
    (Equiv.prodAssoc κ ι ι)

/-- **HM, (2.35)**, p. 104, regrouped: `p_www = tsFirst + tsMid + (g_s ⊗ I_{n(w)²})f_www`. -/
theorem ts_chain {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {G : (κ → ℝ) → ν → ℝ} {f : (ι → ℝ) → κ → ℝ}
    (hG : ContDiff ℝ 3 G) (hf : ContDiff ℝ 3 f) (w : ι → ℝ) :
    crThird (fun w => G (f w)) w =
      tsFirst G f w + tsMid G f w + tsKron (crJac G (f w)) * crThird f w := by
  rw [eq_2_35 hG hf w, tsFirst, tsMid, tsKron]
  abel

omit [Fintype X] [Fintype Z] in
/-- A continuous linear functional has zero third partial derivatives. -/
theorem ts_pd3_clm (L : (X ⊕ Z → ℝ) →L[ℝ] ℝ) (j k l : X ⊕ Z) (w : X ⊕ Z → ℝ) :
    crPd l (crPd k (crPd j (fun w => L w))) w = 0 := by
  have h : crPd k (crPd j (fun w => L w)) = fun _ => 0 := funext (so_pd2_clm L j k)
  rw [h]
  simp [crPd]

omit [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] [Fintype Z] in
/-- If `F` vanishes identically, so does its third-order derivative matrix. -/
theorem ts_crThird_zero {F : (X ⊕ Z → ℝ) → E → ℝ} (hF : ∀ w, F w = 0) (w : X ⊕ Z → ℝ) :
    crThird F w = 0 := by
  have h : F = fun _ => 0 := funext hF
  ext ⟨⟨e, j⟩, k⟩ l
  simp only [crThird, Matrix.zero_apply]
  rw [h]
  exact ts_pd3_clm 0 j k l w

omit [Fintype Y] [DecidableEq Y] [Fintype E] [DecidableEq E] [Fintype X] in
/-- **HM, p. 141**: `u_www = [h^x_www; 0]`: the `z`-rows of `u_www` vanish. -/
theorem ts_u_third_z (hx : (X ⊕ Z → ℝ) → X → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) (m : Z)
    (j k l : X ⊕ Z) : crThird (soU hx R) w ((Sum.inr m, j), k) l = 0 := by
  simp only [crThird, soU, Sum.elim_inr]
  rw [so_lin_R R m]
  exact ts_pd3_clm _ j k l w

omit [Fintype E] [DecidableEq E] in
/-- **HM, (3.57)**, p. 141: at a point with `u(w̄) = w̄`,
`P₆ = (h^y ∘ u)_www = S₁h^y_wwwS₂ + [terms 2–4 of (2.35)] + S₃h^x_www`. -/
theorem eq_3_57 {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ}
    (hhx : ContDiff ℝ 3 hx) (hhy : ContDiff ℝ 3 hy) (R : Matrix Z Z ℝ) {w : X ⊕ Z → ℝ}
    (hfix : soU hx R w = w) :
    crThird (fun w => hy (soU hx R w)) w =
      ((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ ⊗ₖ (crJac (soU hx R) w)ᵀ) *
          crThird hy w * crJac (soU hx R) w +
        tsMid hy (soU hx R) w + tsKron ((crJac hy w).submatrix id Sum.inl) * crThird hx w := by
  rw [ts_chain hhy (so_soU_contDiff hhx R) w, tsFirst]
  rw [hfix]
  congr 1
  ext ⟨⟨y, j⟩, k⟩ l
  rw [tsKron, tsKron, cr_entry_BII, cr_entry_BII, Fintype.sum_sum_type]
  simp only [ts_u_third_z, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

omit [Fintype E] [DecidableEq E] in
/-- **HM, (3.56)**, p. 140: `(g_s ⊗ I_{n(w)²})f_www = Q₁h^x_www + Q₂P₆ + Q₃h^y_www` with
`Q₁ = g_x' ⊗ I`, `Q₂ = g_y' ⊗ I`, `Q₃ = g_y ⊗ I`, `P₆ = (h^y ∘ u)_www`; the `z'`-, `x`- and
`z`-rows of `f_www` vanish. -/
theorem eq_3_56 (g : (soState X Z Y → ℝ) → E → ℝ) (hx : (X ⊕ Z → ℝ) → X → ℝ)
    (hy : (X ⊕ Z → ℝ) → Y → ℝ) (R : Matrix Z Z ℝ) (w : X ⊕ Z → ℝ) :
    tsKron (crJac g (soF hx hy R w)) * crThird (soF hx hy R) w =
      tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inl i)) *
          crThird hx w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          crThird (fun w => hy (soU hx R w)) w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inr (Sum.inr (Sum.inr i))) *
          crThird hy w := by
  ext ⟨⟨e, j⟩, k⟩ l
  simp only [Matrix.add_apply, tsKron]
  rw [cr_entry_BII, cr_entry_BII, cr_entry_BII, cr_entry_BII]
  have hz' : ∀ m, crThird (soF hx hy R) w ((Sum.inl (Sum.inr (Sum.inl m)), j), k) l = 0 :=
    fun m => by
      simp only [crThird, soF, Sum.elim_inl, Sum.elim_inr]
      rw [so_lin_R R m]
      exact ts_pd3_clm _ j k l w
  have hx0 : ∀ i, crThird (soF hx hy R) w ((Sum.inr (Sum.inl i), j), k) l = 0 := fun i =>
    ts_pd3_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inl i)) j k l w
  have hz0 : ∀ m, crThird (soF hx hy R) w ((Sum.inr (Sum.inr (Sum.inl m)), j), k) l = 0 :=
    fun m =>
      ts_pd3_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Z => ℝ) (Sum.inr m)) j k l w
  simp only [Fintype.sum_sum_type, hz', hx0, hz0, mul_zero, Finset.sum_const_zero,
    zero_add, submatrix_apply, id]
  rfl

/-- **HM, (3.55a)**, p. 139 (Binning 2013): if `g(f(w)) = 0` for all `w` and `u(w̄) = w̄`, then
at `w̄` `−(P₁ + P₂ + P₃ + P₄ + P₅) = Q₃h^y_www + Q₂S₁h^y_wwwS₂ + (Q₁ + Q₂S₃)h^x_www`, with
`P₁ = tsFirst`, `P₂ + P₃ + P₄ = tsMid` (for `g ∘ f`), `P₅ = Q₂·tsMid` (for `h^y ∘ u`),
`S₁ = I ⊗ S₂ᵀ ⊗ S₂ᵀ`, `S₂ = u_w`, `S₃ = h^y_x ⊗ I_{n(w)²}`. -/
theorem eq_3_55a {g : (soState X Z Y → ℝ) → E → ℝ} (hg : ContDiff ℝ 3 g)
    {hx : (X ⊕ Z → ℝ) → X → ℝ} {hy : (X ⊕ Z → ℝ) → Y → ℝ} (hhx : ContDiff ℝ 3 hx)
    (hhy : ContDiff ℝ 3 hy) (R : Matrix Z Z ℝ) (heq : ∀ w, g (soF hx hy R w) = 0)
    {w : X ⊕ Z → ℝ} (hfix : soU hx R w = w) :
    -(tsFirst g (soF hx hy R) w + tsMid g (soF hx hy R) w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          tsMid hy (soU hx R) w) =
      tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inr (Sum.inr (Sum.inr i))) *
          crThird hy w +
        tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inr (Sum.inr i))) *
          (((1 : Matrix Y Y ℝ) ⊗ₖ (crJac (soU hx R) w)ᵀ ⊗ₖ (crJac (soU hx R) w)ᵀ) *
            crThird hy w * crJac (soU hx R) w) +
        (tsKron ((crJac g (soF hx hy R w)).submatrix id fun i => Sum.inl (Sum.inl i)) +
          tsKron ((crJac g (soF hx hy R w)).submatrix id fun i =>
              Sum.inl (Sum.inr (Sum.inr i))) *
            tsKron ((crJac hy w).submatrix id Sum.inl)) * crThird hx w := by
  have h0 := ts_chain hg (so_soF_contDiff hhx hhy R) w
  rw [ts_crThird_zero heq w, eq_3_56, eq_3_57 hhx hhy R hfix] at h0
  rw [eq_neg_of_add_eq_zero_left h0.symm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, neg_add, neg_neg]
  abel

end HM.PerturbationSolutions

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Third order: state-dependent uncertainty

HM, §3.4.3, (3.60), pp. 142–143, and Appendix A.5, (A.5.1)–(A.5.16), pp. 146–151. Vectors with
entries indexed by `(variable, w-coordinate)` pairs are functions on `· × W`; `I_{n(w)}`-Kronecker
products act on them by `mulVec`.

* `soPlace a b c`: the vector `f_σσw = (h^x_σσw, 0, H, 0, 0, h^y_σσw)` of (A.5.9).
* The last display of A.5: `(g_s ⊗ I)f_σσw = (g_x' ⊗ I)h^x_σσw + (g_y' ⊗ I)H + (g_y ⊗ I)h^y_σσw`
  (`eq_A_5_split`).
* (A.5.12): `H₁ = (h^y_u ⊗ I)u_σσw = (h^y_x ⊗ I)h^x_σσw`, since only the `x`-rows of `u_σσw` are
  nonzero (`eq_A_5_12`).
* (3.60a): substituting (A.5.16), `E H = (h^y_x ⊗ I)h^x_σσw + V₁ + Uh^y_σσw + V₂`, into (A.5.1)
  and collecting terms gives `−A = B₁h^y_σσw + B₂h^x_σσw` (`eq_3_60`).

The expectations (A.5.7), (A.5.8) and `E(H₄)` are block-trace identities `E[(I ⊗ ηᵀ)Xη] =
trm(XΩΩᵀ)`, `trm_expect` in `SigmaOrder.lean`.
-/

namespace HM.PerturbationSolutions

open Matrix
open scoped Kronecker

variable {X Z Y E W : Type*} [Fintype X] [Fintype Z] [Fintype Y] [Fintype W] [DecidableEq W]

/-- **HM, (A.5.9)**, p. 148: the vector `f_σσw = (h^x_σσw, 0, H, 0, 0, h^y_σσw)`, entries indexed
by `(s, w)` pairs. -/
def soPlace (a : X × W → ℝ) (b c : Y × W → ℝ) : soState X Z Y × W → ℝ :=
  fun p => Sum.elim (Sum.elim (fun x => a (x, p.2)) (Sum.elim 0 fun y => b (y, p.2)))
    (Sum.elim 0 (Sum.elim 0 fun y => c (y, p.2))) p.1

/-- **HM, p. 150** (the last display of A.5): `(g_s ⊗ I)f_σσw = (g_x' ⊗ I)h^x_σσw + (g_y' ⊗ I)H +
(g_y ⊗ I)h^y_σσw`. -/
theorem eq_A_5_split (gs : Matrix E (soState X Z Y) ℝ) (a : X × W → ℝ) (b c : Y × W → ℝ) :
    (gs ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ soPlace a b c =
      (gs.submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ a +
        (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ b +
        (gs.submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ c := by
  funext ⟨e, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, kronecker_apply,
    one_apply, soPlace, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
    zero_add, submatrix_apply, id, ite_mul, zero_mul]

omit [Fintype Y] in
/-- **HM, (A.5.12)**, p. 149: `H₁ = (h^y_u ⊗ I)u_σσw = (h^y_x ⊗ I)h^x_σσw`, because
`u_σσw = (h^x_σσw, 0, 0)`. -/
theorem eq_A_5_12 (hyu : Matrix Y (X ⊕ (Z ⊕ Unit)) ℝ) (a : X × W → ℝ) :
    (hyu ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ (fun p => Sum.elim (fun x => a (x, p.2)) 0 p.1) =
      (hyu.submatrix id Sum.inl ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ a := by
  funext ⟨y, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, kronecker_apply,
    one_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    add_zero, submatrix_apply, id]

/-- **HM, (3.60a)**, p. 142, from (A.5.1) and (A.5.16): if
`0 = (g_s ⊗ I)E f_σσw + A₁ + A₂ + A₃` with `E f_σσw = (h^x_σσw, 0, E H, 0, 0, h^y_σσw)` and
`E H = (h^y_x ⊗ I)h^x_σσw + V₁ + Uh^y_σσw + V₂` (`V₁ = (I ⊗ u_wᵀ)h^y_wxh^x_σσ`,
`U = I ⊗ u_wᵀ`, `V₂` the `trm` term), then `−A = B₁h^y_σσw + B₂h^x_σσw` with
`A = A₁ + A₂ + A₃ + (g_y' ⊗ I)V₁ + (g_y' ⊗ I)V₂`, `B₁ = g_y ⊗ I + (g_y' ⊗ I)U`,
`B₂ = g_x' ⊗ I + (g_y' ⊗ I)(h^y_x ⊗ I)`. -/
theorem eq_3_60 (gs : Matrix E (soState X Z Y) ℝ) (hyx : Matrix Y X ℝ)
    (U : Matrix (Y × W) (Y × W) ℝ) (hxw : X × W → ℝ) (hyw EH V1 V2 : Y × W → ℝ)
    (A123 : E × W → ℝ)
    (hA51 : (gs ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ soPlace hxw EH hyw + A123 = 0)
    (hH : EH = (hyx ⊗ₖ (1 : Matrix W W ℝ)) *ᵥ hxw + V1 + U *ᵥ hyw + V2) :
    -(A123 + (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix W W ℝ)) *ᵥ V1 +
        (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ
          (1 : Matrix W W ℝ)) *ᵥ V2) =
      ((gs.submatrix id (fun i => Sum.inr (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) +
          (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *
            U) *ᵥ hyw +
        ((gs.submatrix id (fun i => Sum.inl (Sum.inl i)) ⊗ₖ (1 : Matrix W W ℝ)) +
          (gs.submatrix id (fun i => Sum.inl (Sum.inr (Sum.inr i))) ⊗ₖ (1 : Matrix W W ℝ)) *
            (hyx ⊗ₖ (1 : Matrix W W ℝ))) *ᵥ hxw := by
  rw [eq_A_5_split, hH] at hA51
  simp only [add_mulVec, mulVec_add, ← mulVec_mulVec] at hA51 ⊢
  funext p
  have h := congrFun hA51 p
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

end HM.PerturbationSolutions

set_option linter.style.longLine false
#print axioms HM.PerturbationSolutions.IsStableMat
#print axioms HM.PerturbationSolutions.isStableMat_zero
#print axioms HM.PerturbationSolutions.gsylOp
#print axioms HM.PerturbationSolutions.gsyl_sum_split
#print axioms HM.PerturbationSolutions.gsyl_row
#print axioms HM.PerturbationSolutions.gsyl_vecMul_eq_zero
#print axioms HM.PerturbationSolutions.gsyl_homog
#print axioms HM.PerturbationSolutions.gsyl_injective
#print axioms HM.PerturbationSolutions.gsyl_existsUnique
#print axioms HM.PerturbationSolutions.eq_3_29
#print axioms HM.PerturbationSolutions.eq_3_29_printed_condition_false
#print axioms HM.PerturbationSolutions.gsyl_unit_of_stable
#print axioms HM.PerturbationSolutions.eq_3_22
#print axioms HM.PerturbationSolutions.eq_3_22_printed_false
#print axioms HM.PerturbationSolutions.eq_3_22_vec
#print axioms HM.PerturbationSolutions.eq_3_28_vec
#print axioms HM.PerturbationSolutions.eq_3_28_sylvester
#print axioms HM.PerturbationSolutions.sylOp
#print axioms HM.PerturbationSolutions.syl_schur_diag_eig
#print axioms HM.PerturbationSolutions.sylvester_bijective_iff
#print axioms HM.PerturbationSolutions.sylvester_kron_isUnit_iff
#print axioms HM.PerturbationSolutions.ba_policy_iff
#print axioms HM.PerturbationSolutions.ba_sum_elim_eq
#print axioms HM.PerturbationSolutions.eq_3_2
#print axioms HM.PerturbationSolutions.ba_z_rows
#print axioms HM.PerturbationSolutions.eq_3_6
#print axioms HM.PerturbationSolutions.fn_2
#print axioms HM.PerturbationSolutions.klein_stable
#print axioms HM.PerturbationSolutions.fn_3
#print axioms HM.PerturbationSolutions.klein_unique
#print axioms HM.PerturbationSolutions.klein_no_solution
#print axioms HM.PerturbationSolutions.klein_qz_independent
#print axioms HM.PerturbationSolutions.eq_3_13
#print axioms HM.PerturbationSolutions.qz_blocks
#print axioms HM.PerturbationSolutions.klein_qz
#print axioms HM.PerturbationSolutions.eq_3_7
#print axioms HM.PerturbationSolutions.eq_3_8a
#print axioms HM.PerturbationSolutions.eq_3_9
#print axioms HM.PerturbationSolutions.eq_3_9_printed_false
#print axioms HM.PerturbationSolutions.eq_3_14
#print axioms HM.PerturbationSolutions.eq_3_16
#print axioms HM.PerturbationSolutions.eq_3_16d
#print axioms HM.PerturbationSolutions.eq_3_16a_exists
#print axioms HM.PerturbationSolutions.eq_3_18
#print axioms HM.PerturbationSolutions.eq_3_23
#print axioms HM.PerturbationSolutions.sep_tvv_unit
#print axioms HM.PerturbationSolutions.sep_cancel
#print axioms HM.PerturbationSolutions.eq_3_24
#print axioms HM.PerturbationSolutions.eq_3_25
#print axioms HM.PerturbationSolutions.eq_3_25_printed_false
#print axioms HM.PerturbationSolutions.eq_3_26
#print axioms HM.PerturbationSolutions.eq_3_30
#print axioms HM.PerturbationSolutions.soState
#print axioms HM.PerturbationSolutions.soU
#print axioms HM.PerturbationSolutions.soF
#print axioms HM.PerturbationSolutions.so_pd_clm
#print axioms HM.PerturbationSolutions.so_pd2_clm
#print axioms HM.PerturbationSolutions.so_lin_R
#print axioms HM.PerturbationSolutions.so_soU_contDiff
#print axioms HM.PerturbationSolutions.so_soF_contDiff
#print axioms HM.PerturbationSolutions.eq_3_36
#print axioms HM.PerturbationSolutions.eq_3_36_chain
#print axioms HM.PerturbationSolutions.eq_3_35
#print axioms HM.PerturbationSolutions.eq_3_38_x
#print axioms HM.PerturbationSolutions.eq_3_38_z
#print axioms HM.PerturbationSolutions.eq_3_37
#print axioms HM.PerturbationSolutions.so_crHess_zero
#print axioms HM.PerturbationSolutions.eq_3_39_xprime
#print axioms HM.PerturbationSolutions.eq_3_39_y
#print axioms HM.PerturbationSolutions.eq_3_39_yprime
#print axioms HM.PerturbationSolutions.eq_3_39_lin
#print axioms HM.PerturbationSolutions.eq_3_42
#print axioms HM.PerturbationSolutions.eq_3_43
#print axioms HM.PerturbationSolutions.eq_3_45
#print axioms HM.PerturbationSolutions.eq_3_43_card
#print axioms HM.PerturbationSolutions.eq_3_43_sizes
#print axioms HM.PerturbationSolutions.trm
#print axioms HM.PerturbationSolutions.so_cov
#print axioms HM.PerturbationSolutions.so_trace_expect
#print axioms HM.PerturbationSolutions.so_quad_expect
#print axioms HM.PerturbationSolutions.trm_expect
#print axioms HM.PerturbationSolutions.trm_kron_comm
#print axioms HM.PerturbationSolutions.eq_3_51_expect
#print axioms HM.PerturbationSolutions.soN
#print axioms HM.PerturbationSolutions.eq_3_48
#print axioms HM.PerturbationSolutions.soFss
#print axioms HM.PerturbationSolutions.so_block_IAH
#print axioms HM.PerturbationSolutions.so_gs_fss
#print axioms HM.PerturbationSolutions.eq_3_53
#print axioms HM.PerturbationSolutions.eq_3_58
#print axioms HM.PerturbationSolutions.eq_3_59
#print axioms HM.PerturbationSolutions.eq_3_59_sizes
#print axioms HM.PerturbationSolutions.thirdMoment
#print axioms HM.PerturbationSolutions.eq_A_6_2_expect
#print axioms HM.PerturbationSolutions.eq_A_6_6_zero
#print axioms HM.PerturbationSolutions.eq_3_61_S_zero
#print axioms HM.PerturbationSolutions.gsylb_homog
#print axioms HM.PerturbationSolutions.kron_blockTriangular
#print axioms HM.PerturbationSolutions.kron_sylvester_injective
#print axioms HM.PerturbationSolutions.kronOp
#print axioms HM.PerturbationSolutions.kron_sylvester_bijective
#print axioms HM.PerturbationSolutions.kron_diag_eig
#print axioms HM.PerturbationSolutions.kron_eig_transpose
#print axioms HM.PerturbationSolutions.eq_3_42_unique
#print axioms HM.PerturbationSolutions.eq_3_55_unique
#print axioms HM.PerturbationSolutions.eq_3_42_stacked
#print axioms HM.PerturbationSolutions.tsFirst
#print axioms HM.PerturbationSolutions.tsMid
#print axioms HM.PerturbationSolutions.tsKron
#print axioms HM.PerturbationSolutions.ts_chain
#print axioms HM.PerturbationSolutions.ts_pd3_clm
#print axioms HM.PerturbationSolutions.ts_crThird_zero
#print axioms HM.PerturbationSolutions.ts_u_third_z
#print axioms HM.PerturbationSolutions.eq_3_57
#print axioms HM.PerturbationSolutions.eq_3_56
#print axioms HM.PerturbationSolutions.eq_3_55a
#print axioms HM.PerturbationSolutions.soPlace
#print axioms HM.PerturbationSolutions.eq_A_5_split
#print axioms HM.PerturbationSolutions.eq_A_5_12
#print axioms HM.PerturbationSolutions.eq_3_60
