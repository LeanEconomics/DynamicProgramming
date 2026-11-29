/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import HMLinearAlgebra.Schur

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
