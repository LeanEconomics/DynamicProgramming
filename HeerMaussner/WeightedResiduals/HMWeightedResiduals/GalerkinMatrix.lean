/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMFunctionApproximation
import HMDifferentiationIntegration

/-!
# The matrix form of the tensor-product Galerkin conditions

HM, §5.5 (pp. 261–262) and §5.6.3 (pp. 270–272). With `T_{K,L} = (T_k(z_l))` the
`(K + 1) × L` matrix of Chebyshev polynomials at the `L` zeros of `T_L` and `Γ = (γ_{k₁,k₂})`
the coefficient matrix (5.25):

* `H = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂}` is the tensor polynomial (5.22) on the node grid
  (`eq_5_25`);
* the Galerkin conditions (5.24), with any nonzero prefactor such as
  `π²(k̄ − k)(ln Z̄ − ln Z)/(4L₁L₂)`,
  are `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0` (`eq_5_24`);
* discrete orthogonality (13.32): `T_{K,L}T_{K,L}ᵀ = diag(L, L/2, …, L/2)` for `K < L`
  (`gm_orthogonality`);
* p. 271: for the residual `R = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂} − RHS` of the search model the Galerkin
  conditions are equivalent to the fixed-point form `Γ = D₁ T_{K₁,L₁} RHS T_{K₂,L₂}ᵀ D₂`,
  `Dᵢ = diag(1/Lᵢ, 2/Lᵢ, …, 2/Lᵢ)` (`gm_galerkin_fixed_point`).

Correction: the zero matrix of the conditions is `(K₁ + 1) × (K₂ + 1)`, not `K₁ × K₂` as printed
on pp. 262 and 271 (the polynomial degrees run from `0` to `Kᵢ`).
-/

namespace HM.WeightedResiduals

open Polynomial Polynomial.Chebyshev

/-- The matrix `T_{K,L}` of (5.25): `T_k(z_l)` at the zeros `z_l = cos((2l + 1)π/(2L))` of
`T_L`. -/
noncomputable def gmT (K L : ℕ) : Matrix (Fin (K + 1)) (Fin L) ℝ :=
  fun k l => (T ℝ (k : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l)

/-- **HM, (5.25)**, p. 262: the entries of `H = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂}` are the values
`∑_{k₁,k₂} γ_{k₁,k₂} T_{k₁}(z_{l₁}) T_{k₂}(z_{l₂})` of the tensor polynomial (5.22) on the
`L₁ × L₂` grid of integration nodes. -/
theorem eq_5_25 {K₁ K₂ L₁ L₂ : ℕ} (Γ : Matrix (Fin (K₁ + 1)) (Fin (K₂ + 1)) ℝ)
    (l₁ : Fin L₁) (l₂ : Fin L₂) :
    ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂) l₁ l₂ =
      ∑ k₁, ∑ k₂, Γ k₁ k₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
        (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_congr rfl fun k₁ _ => ?_
  ring

/-- **HM, (5.24)**, p. 262: for any nonzero prefactor `c` (in the book
`π²(k̄ − k)(ln Z̄ − ln Z)/(4L₁L₂)`), the Galerkin conditions
`c ∑_{l₁,l₂} R(l₁, l₂) T_{k₁}(z_{l₁}) T_{k₂}(z_{l₂}) = 0` for all `k₁ ≤ K₁`, `k₂ ≤ K₂` are the
matrix equation `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0`, a `(K₁ + 1) × (K₂ + 1)` system. -/
theorem eq_5_24 {K₁ K₂ L₁ L₂ : ℕ} {c : ℝ} (hc : c ≠ 0) (R : Matrix (Fin L₁) (Fin L₂) ℝ) :
    (∀ k₁ : Fin (K₁ + 1), ∀ k₂ : Fin (K₂ + 1),
        c * ∑ l₁, ∑ l₂, R l₁ l₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
          (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) = 0) ↔
      gmT K₁ L₁ * R * (gmT K₂ L₂).transpose = 0 := by
  have hentry : ∀ k₁ k₂, (gmT K₁ L₁ * R * (gmT K₂ L₂).transpose) k₁ k₂ =
      ∑ l₁, ∑ l₂, R l₁ l₂ * (T ℝ (k₁ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₁ l₁) *
        (T ℝ (k₂ : ℕ)).eval (Miao.NumericalMethods.nqChebNode L₂ l₂) := by
    intro k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => ?_
    ring
  constructor
  · intro h
    ext k₁ k₂
    rw [hentry, Matrix.zero_apply]
    exact (mul_eq_zero.mp (h k₁ k₂)).resolve_left hc
  · intro h k₁ k₂
    rw [← hentry, h, Matrix.zero_apply, mul_zero]

/-- HM, (13.32) as used on p. 271: for `K < L` the rows of `T_{K,L}` are orthogonal,
`T_{K,L} T_{K,L}ᵀ = diag(L, L/2, …, L/2)`. -/
theorem gm_orthogonality {K L : ℕ} (hKL : K + 1 ≤ L) :
    gmT K L * (gmT K L).transpose =
      Matrix.diagonal fun k : Fin (K + 1) => if (k : ℕ) = 0 then (L : ℝ) else L / 2 := by
  ext i j
  have hi : (i : ℕ) < L := by omega
  have hj : (j : ℕ) < L := by omega
  have h := Miao.NumericalMethods.ni_cheb_discrete_orthogonality hi hj
  have hsum : ∑ k ∈ Finset.Icc 1 L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.ni_chebNode L k) *
      (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.ni_chebNode L k) =
      ∑ l : Fin L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) *
        (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) := by
    have e : ∑ l : Fin L, (T ℝ (i : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) *
        (T ℝ (j : ℕ)).eval (Miao.NumericalMethods.nqChebNode L l) =
        ∑ l ∈ Finset.range L, (T ℝ (i : ℕ)).eval
          (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) * (T ℝ (j : ℕ)).eval
            (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) :=
      Fin.sum_univ_eq_sum_range (fun l : ℕ => (T ℝ (i : ℕ)).eval
          (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L))) * (T ℝ (j : ℕ)).eval
            (Real.cos ((2 * (l : ℝ) + 1) * Real.pi / (2 * L)))) L
    rw [e]
    have hI : Finset.Icc 1 L = Finset.Ico (0 + 1) (L + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [Finset.range_eq_Ico, hI, ← Finset.sum_Ico_add']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Miao.NumericalMethods.ni_chebNode_succ]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gmT, Matrix.diagonal_apply]
  rw [← hsum, h]
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    simp [hij, hij']

/-- The diagonal matrix `D = diag(1/L, 2/L, …, 2/L)` of p. 271. -/
noncomputable def gmD (K L : ℕ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  Matrix.diagonal fun k => if (k : ℕ) = 0 then 1 / (L : ℝ) else 2 / L

/-- **HM, p. 271**: with `R = T_{K₁,L₁}ᵀ Γ T_{K₂,L₂} − RHS` (the residual of the search model on
the node grid) and `Kᵢ < Lᵢ`, the Galerkin conditions `T_{K₁,L₁} R T_{K₂,L₂}ᵀ = 0` hold iff
`Γ = D₁ T_{K₁,L₁} RHS T_{K₂,L₂}ᵀ D₂`: at each step of the solver only the right-hand side of the
Euler equation must be computed. -/
theorem gm_galerkin_fixed_point {K₁ K₂ L₁ L₂ : ℕ} (h₁ : K₁ + 1 ≤ L₁) (h₂ : K₂ + 1 ≤ L₂)
    (Γ : Matrix (Fin (K₁ + 1)) (Fin (K₂ + 1)) ℝ) (RHS : Matrix (Fin L₁) (Fin L₂) ℝ) :
    gmT K₁ L₁ * ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂ - RHS) * (gmT K₂ L₂).transpose = 0 ↔
      Γ = gmD K₁ L₁ * gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose * gmD K₂ L₂ := by
  have hDG : ∀ {K L : ℕ}, K + 1 ≤ L → gmD K L * (gmT K L * (gmT K L).transpose) = 1 := by
    intro K L hKL
    have hL : (L : ℝ) ≠ 0 := by
      have : 0 < L := by omega
      exact_mod_cast this.ne'
    rw [gm_orthogonality hKL, gmD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    split_ifs <;> field_simp
  have hGD : ∀ {K L : ℕ}, K + 1 ≤ L → (gmT K L * (gmT K L).transpose) * gmD K L = 1 := by
    intro K L hKL
    have hL : (L : ℝ) ≠ 0 := by
      have : 0 < L := by omega
      exact_mod_cast this.ne'
    rw [gm_orthogonality hKL, gmD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    split_ifs <;> field_simp
  set G₁ := gmT K₁ L₁ * (gmT K₁ L₁).transpose
  set G₂ := gmT K₂ L₂ * (gmT K₂ L₂).transpose
  have hexp : gmT K₁ L₁ * ((gmT K₁ L₁).transpose * Γ * gmT K₂ L₂ - RHS) *
      (gmT K₂ L₂).transpose = G₁ * Γ * G₂ - gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose := by
    simp only [G₁, G₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hexp, sub_eq_zero]
  constructor
  · intro h
    calc Γ = (gmD K₁ L₁ * G₁) * Γ * (G₂ * gmD K₂ L₂) := by
          rw [hDG h₁, hGD h₂, Matrix.one_mul, Matrix.mul_one]
      _ = gmD K₁ L₁ * (G₁ * Γ * G₂) * gmD K₂ L₂ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc]
  · intro h
    rw [h]
    calc G₁ * (gmD K₁ L₁ * gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose * gmD K₂ L₂) * G₂ =
        (G₁ * gmD K₁ L₁) * (gmT K₁ L₁ * RHS * (gmT K₂ L₂).transpose) * (gmD K₂ L₂ * G₂) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          have h1 : G₁ * gmD K₁ L₁ = 1 := hGD h₁
          have h2 : gmD K₂ L₂ * G₂ = 1 := hDG h₂
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

end HM.WeightedResiduals
