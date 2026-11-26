/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMLinearAlgebra.QuadraticForms
import HMPerturbationSolutions.Sylvester

/-!
# Matrix formulas (Appendix A of Chapter 5)

Ljungqvist and Sargent (LS), Chapter 5, Appendix A, p. 144, and footnote 1, p. 130.

* The differentiation rules: `∂(a'x)/∂x = a`, `∂(x'Ax)/∂x = (A + A')x`, `∂(y'Bz)/∂y = Bz`,
  `∂(y'Bz)/∂z = B'y` (through Heer and Maußner's gradients, `appA_grad_linear`,
  `appA_grad_quad`, `appA_grad_bilinear_y`, `appA_grad_bilinear_z`); the Hessian
  `∂²(x'Ax)/∂x∂x' = A + A'` (`appA_hessian`); and the matrix derivatives `∂(x'Ax)/∂A = xx'`,
  `∂(y'Bz)/∂B = yz'`, entry by entry (`appA_deriv_A`, `appA_deriv_B`).
* The discrete Sylvester equation `A'VD + C = V` has a unique solution for every `C` iff
  `λᵢδⱼ ≠ 1` for all eigenvalues `λᵢ` of `A` and `δⱼ` of `D` (`appA_sylvester`, through Heer and
  Maußner's spectral solvability theorem), and so does the discrete Lyapunov equation
  `A'VA + C = V` iff `λᵢλⱼ ≠ 1` (`appA_lyapunov`).

**Departure.** The Sylvester criterion is proved for invertible `D` (and the Lyapunov one for
invertible `A`), over `ℂ` (the eigenvalues of real matrices are complex in general).
-/

namespace LS.LinearQuadraticDP

open Matrix

/-! ### Differentiation rules -/

/-- LS, Appendix A, p. 144: `∂(a'x)/∂x = a`. -/
theorem appA_grad_linear {n : ℕ} (a x : Fin n → ℝ) :
    HasFDerivAt (fun x => a ⬝ᵥ x) (HM.LinearAlgebra.gradCLM a) x :=
  HM.LinearAlgebra.eq_12_23 a x

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(x'Ax)/∂x = (A + A')x`. -/
theorem appA_grad_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => x ⬝ᵥ (A *ᵥ x)) (HM.LinearAlgebra.gradCLM ((A + Aᵀ) *ᵥ x)) x :=
  (HM.LinearAlgebra.eq_12_27 A x).1

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(y'Bz)/∂y = Bz`. -/
theorem appA_grad_bilinear_y {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun y => y ⬝ᵥ (B *ᵥ z)) (HM.LinearAlgebra.gradCLM (B *ᵥ z)) y :=
  HM.LinearAlgebra.eq_12_25b y B z

/-- LS, Appendix A, p. 144 and footnote 1, p. 130: `∂(y'Bz)/∂z = B'y`. -/
theorem appA_grad_bilinear_z {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (z : Fin n → ℝ) :
    HasFDerivAt (fun z => y ⬝ᵥ (B *ᵥ z)) (HM.LinearAlgebra.gradCLM (Bᵀ *ᵥ y)) z :=
  HM.LinearAlgebra.eq_12_25a y B z

/-- LS, Appendix A, p. 144: `∂²(x'Ax)/∂x∂x' = A + A'`: the gradient map `x ↦ (A + A')x` has
derivative `A + A'` everywhere. -/
theorem appA_hessian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun x => (A + Aᵀ) *ᵥ x)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A + Aᵀ))) x :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A + Aᵀ))).hasFDerivAt

/-- LS, Appendix A, p. 144: `∂(x'Ax)/∂A = xx'`, entry by entry: the derivative of
`s ↦ x'(A + sEᵢⱼ)x` is `xᵢxⱼ`. -/
theorem appA_deriv_A {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => x ⬝ᵥ ((A + s • Matrix.single i j 1) *ᵥ x)) (x i * x j) 0 := by
  have h : (fun s : ℝ => x ⬝ᵥ ((A + s • Matrix.single i j 1) *ᵥ x)) =
      fun s => x ⬝ᵥ (A *ᵥ x) + s * (x i * x j) := by
    funext s
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x i * x j)).const_add (x ⬝ᵥ (A *ᵥ x))

/-- LS, Appendix A, p. 144: `∂(y'Bz)/∂B = yz'`, entry by entry: the derivative of
`s ↦ y'(B + sEᵢⱼ)z` is `yᵢzⱼ`. -/
theorem appA_deriv_B {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (z : Fin n → ℝ)
    (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s : ℝ => y ⬝ᵥ ((B + s • Matrix.single i j 1) *ᵥ z)) (y i * z j) 0 := by
  have h : (fun s : ℝ => y ⬝ᵥ ((B + s • Matrix.single i j 1) *ᵥ z)) =
      fun s => y ⬝ᵥ (B *ᵥ z) + s * (y i * z j) := by
    funext s
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
  rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y i * z j)).const_add (y ⬝ᵥ (B *ᵥ z))

/-! ### Discrete Lyapunov and Sylvester equations -/

/-- The eigenvalues of `D⁻¹` are the inverses of those of `D`: for invertible `D` and `μ ≠ 0`,
`det(μI − D⁻¹) = 0` iff `det(μ⁻¹I − D) = 0`; and `0` is not an eigenvalue of `D⁻¹`. -/
theorem appA_inv_eigen {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {D : Matrix ι ι K} (hD : IsUnit D.det) (μ : K) :
    (μ • (1 : Matrix ι ι K) - D⁻¹).det = 0 ↔ μ ≠ 0 ∧ (μ⁻¹ • (1 : Matrix ι ι K) - D).det = 0 := by
  have hDi : IsUnit D⁻¹.det := by rw [det_nonsing_inv]; exact hD.ringInverse
  by_cases hμ : μ = 0
  · subst hμ
    simp only [zero_smul, zero_sub, det_neg, ne_eq, not_true_eq_false, false_and, iff_false]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hDi.ne_zero
  · have hfac : μ • (1 : Matrix ι ι K) - D⁻¹ = -(μ • D⁻¹) * (μ⁻¹ • 1 - D) := by
      rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul, mul_inv_cancel₀ hμ, one_smul, Matrix.smul_mul, nonsing_inv_mul _ hD, neg_sub]
    have hne : (-(μ • D⁻¹)).det ≠ 0 := by
      rw [det_neg, det_smul]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (mul_ne_zero (pow_ne_zero _ hμ) hDi.ne_zero)
    rw [hfac, det_mul]
    simp only [mul_eq_zero, hne, false_or, ne_eq, hμ, not_false_eq_true, true_and]

/-- LS, Appendix A, p. 144: the discrete Sylvester equation `A'VD + C = V` has a unique solution
`V` for every `C` iff the eigenvalues `λᵢ` of `A` and `δⱼ` of `D` satisfy `λᵢδⱼ ≠ 1` (for
invertible `D`; complex matrices). -/
theorem appA_sylvester {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {D : Matrix (Fin k) (Fin k) ℂ}
    (hD : IsUnit D.det) :
    Function.Bijective (fun V : Matrix (Fin n) (Fin k) ℂ => V - Aᵀ * V * D) ↔
      ∀ lam del : ℂ, (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 →
        (del • (1 : Matrix (Fin k) (Fin k) ℂ) - D).det = 0 → lam * del ≠ 1 := by
  have hcomp : (HM.PerturbationSolutions.sylOp Aᵀ D⁻¹ : Matrix (Fin n) (Fin k) ℂ → _) =
      (fun W => W * D⁻¹) ∘ fun V => V - Aᵀ * V * D := by
    funext V
    change V * D⁻¹ - Aᵀ * V = (V - Aᵀ * V * D) * D⁻¹
    rw [Matrix.sub_mul, Matrix.mul_assoc (Aᵀ * V), mul_nonsing_inv _ hD, Matrix.mul_one]
  have hright : Function.Bijective fun W : Matrix (Fin n) (Fin k) ℂ => W * D⁻¹ := by
    refine ⟨fun W W' h => ?_, fun W => ⟨W * D, ?_⟩⟩
    · have := congrArg (· * D) h
      simpa only [Matrix.mul_assoc, nonsing_inv_mul _ hD, Matrix.mul_one] using this
    · simp only [Matrix.mul_assoc, mul_nonsing_inv _ hD, Matrix.mul_one]
  rw [← hright.of_comp_iff', ← hcomp, HM.PerturbationSolutions.sylvester_bijective_iff]
  have hT : ∀ μ : ℂ, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᵀ).det =
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det := fun μ => by
    rw [← det_transpose, transpose_sub, transpose_transpose, transpose_smul, transpose_one]
  constructor
  · intro h lam del hl hd hld
    have hdel : del ≠ 0 := by
      rintro rfl
      simp at hld
    have hlam : lam = del⁻¹ := by
      field_simp
      exact hld
    refine h lam (by rw [hT]; exact hl) ?_
    rw [appA_inv_eigen hD, hlam, inv_inv]
    exact ⟨inv_ne_zero hdel, hd⟩
  · intro h μ hμA hμD
    rw [appA_inv_eigen hD] at hμD
    refine h μ μ⁻¹ (by rw [← hT]; exact hμA) hμD.2 ?_
    exact mul_inv_cancel₀ hμD.1

/-- LS, Appendix A, p. 144: for invertible `A`, the discrete Lyapunov equation `A'VA + C = V` has
a unique solution for every `C` iff `λᵢλⱼ ≠ 1` for all eigenvalues of `A`. -/
theorem appA_lyapunov {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det) :
    (∀ C : Matrix (Fin n) (Fin n) ℂ, ∃! V : Matrix (Fin n) (Fin n) ℂ, Aᵀ * V * A + C = V) ↔
      ∀ lam del : ℂ, (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 →
        (del • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 → lam * del ≠ 1 := by
  rw [← appA_sylvester A hA]
  have heq : ∀ C V : Matrix (Fin n) (Fin n) ℂ, Aᵀ * V * A + C = V ↔ V - Aᵀ * V * A = C :=
    fun C V => by rw [sub_eq_iff_eq_add', eq_comm]
  simp only [heq]
  constructor
  · intro h
    refine ⟨fun V W hVW => ?_, fun C => (h C).exists⟩
    exact (h (V - Aᵀ * V * A)).unique rfl hVW.symm
  · intro h C
    obtain ⟨V, hV⟩ := h.2 C
    exact ⟨V, hV, fun W hW => h.1 (hW.trans hV.symm)⟩

end LS.LinearQuadraticDP
