import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import BFYFiniteStateMFG.ODE
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Matrix Riccati differential equations: the field, uniqueness, symmetry, local existence

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). The linear–quadratic chapters (Ch. 6, (6.9), (6.21), (6.29),
(6.36), pp. 46–51, and Ch. 8, (8.71), p. 84) solve matrix Riccati equations
`dP/dt + P A₁ + A₂ᵀ P - P N P + Q = 0`, `P(T) = Q_T`, with `N = B R⁻¹ Bᵀ`; the symmetric
equation has `A₁ = A₂`, the nonsymmetric one (6.21) has `A₁ = A + Ā`, `A₂ = A`. This module
sets up the equation on `Matrix ι ι ℝ` (`ι` finite) and proves what holds for every
coefficient choice.

* Matrices are compared through their entries `ric_vec P : ι × ι → ℝ` with the sup norm, and
  `‖ric_vec (P * P')‖ ≤ #ι ‖ric_vec P‖ ‖ric_vec P'‖` (`ric_norm_mul_le`).
* The Riccati field is Lipschitz on every ball (`ric_vfield_lipschitzOnWith`) but not globally:
  solutions can blow up in finite time (see `BFYRiccatiODE.Scalar`).
* Uniqueness of solutions of the terminal value problem (`ric_unique`), by Grönwall on a ball
  containing both solutions.
* Symmetry: with symmetric data the solution is symmetric (`ric_symm`).
* Local existence near `T` for arbitrary data (`ric_local_exists`): the field composed with the
  clamp `fsm_clamp` of the finite-state tool project is globally Lipschitz, the backward
  existence theorem `fsm_ode_exists_backward` solves the clamped equation on `[0, T]`, and near
  `T` the clamp is inactive.
* Linear (affine) ODEs `ẏ = M(t) y + f(t)` with continuous coefficients have global forward
  solutions on `[t₀, T]` (`ric_linear_exists`), by `fsm_ode_exists` after a shift of time.

Solutions are written with derivatives within `Icc s T` at every point of `Icc s T`, as in the
finite-state tool project.
-/

namespace BFY.RiccatiODE

open Set Matrix Filter Topology Metric
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- The entries of a matrix as a vector on `ι × ι` (with the sup norm). -/
def ric_vec (P : Matrix ι ι ℝ) : ι × ι → ℝ := fun p => P p.1 p.2

/-- The Riccati field: `dP/dt = -(P A₁ + A₂ᵀ P - P N P + Q)`. -/
def ric_field (A₁ A₂ N Q P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  -(P * A₁ + A₂ᵀ * P - P * N * P + Q)

/-- The Riccati field acting on entry vectors. -/
def ric_vfield (A₁ A₂ N Q : Matrix ι ι ℝ) (w : ι × ι → ℝ) : ι × ι → ℝ :=
  ric_vec (ric_field A₁ A₂ N Q (Matrix.of fun i j => w (i, j)))

/-- `P` solves the Riccati equation `dP/dt = ric_field A₁ A₂ N Q P` on `[s, T]` (derivatives
within `[s, T]`, entrywise). -/
def ric_IsSol (A₁ A₂ N Q : Matrix ι ι ℝ) (s T : ℝ) (P : ℝ → Matrix ι ι ℝ) : Prop :=
  ∀ t ∈ Icc s T, HasDerivWithinAt (fun τ => ric_vec (P τ))
    (ric_vec (ric_field A₁ A₂ N Q (P t))) (Icc s T) t

omit [Fintype ι] in
/-- `ric_vec` is injective. -/
theorem ric_vec_injective : Function.Injective (ric_vec (ι := ι)) := fun P P' h => by
  ext i j
  exact congrFun h (i, j)

omit [Fintype ι] in
/-- `ric_vec` is additive. -/
theorem ric_vec_add (P P' : Matrix ι ι ℝ) : ric_vec (P + P') = ric_vec P + ric_vec P' := rfl

omit [Fintype ι] in
/-- `ric_vec` commutes with subtraction. -/
theorem ric_vec_sub (P P' : Matrix ι ι ℝ) : ric_vec (P - P') = ric_vec P - ric_vec P' := rfl

omit [Fintype ι] in
/-- `ric_vec` commutes with negation. -/
theorem ric_vec_neg (P : Matrix ι ι ℝ) : ric_vec (-P) = -ric_vec P := rfl

/-- An entry is bounded by the sup norm of the entries. -/
theorem ric_abs_entry_le (P : Matrix ι ι ℝ) (i j : ι) : |P i j| ≤ ‖ric_vec P‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (ric_vec P) (i, j)

/-- The entrywise sup norm is submultiplicative up to the factor `#ι`. -/
theorem ric_norm_mul_le (P P' : Matrix ι ι ℝ) :
    ‖ric_vec (P * P')‖ ≤ Fintype.card ι * ‖ric_vec P‖ * ‖ric_vec P'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
  rw [Real.norm_eq_abs]
  change |(P * P') p.1 p.2| ≤ _
  rw [Matrix.mul_apply]
  calc |∑ k, P p.1 k * P' k p.2| ≤ ∑ k, |P p.1 k * P' k p.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, ‖ric_vec P‖ * ‖ric_vec P'‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (ric_abs_entry_le _ _ _) (ric_abs_entry_le _ _ _) (abs_nonneg _)
          (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The matrix–vector bound `‖M y‖ ≤ #ι ‖M‖ ‖y‖` (sup norms). -/
theorem ric_norm_mulVec_le (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    ‖M *ᵥ y‖ ≤ Fintype.card ι * ‖ric_vec M‖ * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ k, M i k * y k| ≤ ∑ k, |M i k * y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, ‖ric_vec M‖ * ‖y‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        refine mul_le_mul (ric_abs_entry_le _ _ _) ?_ (abs_nonneg _) (norm_nonneg _)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm y k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The dot product bound `|u ⬝ w| ≤ #ι ‖u‖ ‖w‖` (sup norms). -/
theorem ric_abs_dot_le (u w : ι → ℝ) : |u ⬝ᵥ w| ≤ Fintype.card ι * ‖u‖ * ‖w‖ := by
  rw [dotProduct]
  calc |∑ k, u k * w k| ≤ ∑ k, |u k * w k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, ‖u‖ * ‖w‖ := Finset.sum_le_sum fun k _ => by
        rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
        exact mul_le_mul (norm_le_pi_norm u k) (norm_le_pi_norm w k) (norm_nonneg _)
          (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The Lipschitz constant of the Riccati field on the ball of radius `ρ`. -/
noncomputable def ric_lip (A₁ A₂ N : Matrix ι ι ℝ) (ρ : ℝ) : ℝ :=
  Fintype.card ι * ‖ric_vec A₁‖ + Fintype.card ι * ‖ric_vec A₂ᵀ‖
    + 2 * (Fintype.card ι : ℝ) ^ 2 * ‖ric_vec N‖ * ρ

/-- The Lipschitz constant on a ball is nonnegative. -/
theorem ric_lip_nonneg (A₁ A₂ N : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ ric_lip A₁ A₂ N ρ := by
  unfold ric_lip
  positivity

/-- The difference of the Riccati field at two matrices. -/
theorem ric_field_sub (A₁ A₂ N Q P P' : Matrix ι ι ℝ) :
    ric_field A₁ A₂ N Q P - ric_field A₁ A₂ N Q P' =
      -((P - P') * A₁ + A₂ᵀ * (P - P') - ((P - P') * N * P + P' * N * (P - P'))) := by
  unfold ric_field
  noncomm_ring

/-- **The Riccati field is Lipschitz on balls**: on `‖P‖, ‖P'‖ ≤ ρ` it is
`ric_lip A₁ A₂ N ρ`-Lipschitz. -/
theorem ric_field_lipschitz (A₁ A₂ N Q : Matrix ι ι ℝ) {ρ : ℝ} {P P' : Matrix ι ι ℝ}
    (hP : ‖ric_vec P‖ ≤ ρ) (hP' : ‖ric_vec P'‖ ≤ ρ) :
    ‖ric_vec (ric_field A₁ A₂ N Q P) - ric_vec (ric_field A₁ A₂ N Q P')‖ ≤
      ric_lip A₁ A₂ N ρ * ‖ric_vec P - ric_vec P'‖ := by
  set c : ℝ := (Fintype.card ι : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  set D := P - P' with hD
  rw [← ric_vec_sub, ric_field_sub, ← hD, ric_vec_neg, norm_neg, ric_vec_sub, ric_vec_add,
    ric_vec_add]
  have h1 := ric_norm_mul_le D A₁
  have h2 := ric_norm_mul_le A₂ᵀ D
  have h3 : ‖ric_vec (D * N * P)‖ ≤ c * (c * ‖ric_vec D‖ * ‖ric_vec N‖) * ρ :=
    (ric_norm_mul_le _ _).trans (by gcongr; exact ric_norm_mul_le _ _)
  have h4 : ‖ric_vec (P' * N * D)‖ ≤ c * (c * ρ * ‖ric_vec N‖) * ‖ric_vec D‖ :=
    (ric_norm_mul_le _ _).trans (by gcongr; exact (ric_norm_mul_le _ _).trans (by gcongr))
  have hDn := norm_nonneg (ric_vec D)
  have hNn := norm_nonneg (ric_vec N)
  calc ‖ric_vec (D * A₁) + ric_vec (A₂ᵀ * D) - (ric_vec (D * N * P) + ric_vec (P' * N * D))‖
      ≤ ‖ric_vec (D * A₁)‖ + ‖ric_vec (A₂ᵀ * D)‖
          + (‖ric_vec (D * N * P)‖ + ‖ric_vec (P' * N * D)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ c * ‖ric_vec D‖ * ‖ric_vec A₁‖ + c * ‖ric_vec A₂ᵀ‖ * ‖ric_vec D‖
          + (c * (c * ‖ric_vec D‖ * ‖ric_vec N‖) * ρ
            + c * (c * ρ * ‖ric_vec N‖) * ‖ric_vec D‖) := by gcongr
    _ = ric_lip A₁ A₂ N ρ * ‖ric_vec D‖ := by unfold ric_lip; ring

/-- The entry-vector field at `ric_vec P` is the entry vector of the matrix field. -/
theorem ric_vfield_vec (A₁ A₂ N Q P : Matrix ι ι ℝ) :
    ric_vfield A₁ A₂ N Q (ric_vec P) = ric_vec (ric_field A₁ A₂ N Q P) := rfl

/-- The entry-vector field is Lipschitz on every closed ball. -/
theorem ric_vfield_lipschitzOnWith (A₁ A₂ N Q : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzOnWith ⟨ric_lip A₁ A₂ N ρ, ric_lip_nonneg A₁ A₂ N hρ⟩ (ric_vfield A₁ A₂ N Q)
      (closedBall 0 ρ) := by
  refine LipschitzOnWith.of_dist_le_mul fun v hv w hw => ?_
  rw [mem_closedBall, dist_zero_right] at hv hw
  rw [dist_eq_norm, dist_eq_norm]
  exact ric_field_lipschitz A₁ A₂ N Q (P := Matrix.of fun i j => v (i, j))
    (P' := Matrix.of fun i j => w (i, j)) hv hw

/-- The clamped field `w ↦ F(clamp_ρ w)` is globally Lipschitz. -/
theorem ric_vfield_clamp_lipschitz (A₁ A₂ N Q : Matrix ι ι ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    LipschitzWith ⟨ric_lip A₁ A₂ N ρ, ric_lip_nonneg A₁ A₂ N hρ⟩
      (fun w => ric_vfield A₁ A₂ N Q (BFY.FiniteStateMFG.fsm_clamp ρ w)) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have hmem : ∀ u : ι × ι → ℝ, BFY.FiniteStateMFG.fsm_clamp ρ u ∈ closedBall 0 ρ := fun u => by
    rw [mem_closedBall, dist_zero_right]
    exact BFY.FiniteStateMFG.fsm_norm_clamp_le hρ u
  refine ((ric_vfield_lipschitzOnWith A₁ A₂ N Q hρ).dist_le_mul _ (hmem v) _ (hmem w)).trans ?_
  have := (BFY.FiniteStateMFG.fsm_clamp_lipschitz (X := ι × ι) ρ).dist_le_mul v w
  rw [NNReal.coe_one, one_mul] at this
  exact mul_le_mul_of_nonneg_left this (ric_lip_nonneg A₁ A₂ N hρ)

omit [Fintype ι] in
/-- An entry of a solution has the corresponding entry of the field as derivative. -/
theorem ric_hasDerivWithinAt_entry {P : ℝ → Matrix ι ι ℝ} {P' : Matrix ι ι ℝ} {S : Set ℝ}
    {t : ℝ} (h : HasDerivWithinAt (fun τ => ric_vec (P τ)) (ric_vec P') S t) (i j : ι) :
    HasDerivWithinAt (fun τ => P τ i j) (P' i j) S t :=
  hasDerivWithinAt_pi.1 h (i, j)

/-- Product rule for a matrix times a vector. -/
theorem ric_hasDerivWithinAt_mulVec {P : ℝ → Matrix ι ι ℝ} {P' : Matrix ι ι ℝ}
    {y : ℝ → ι → ℝ} {y' : ι → ℝ} {S : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt (fun τ => ric_vec (P τ)) (ric_vec P') S t)
    (hy : HasDerivWithinAt y y' S t) :
    HasDerivWithinAt (fun τ => P τ *ᵥ y τ) (P' *ᵥ y t + P t *ᵥ y') S t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (ric_hasDerivWithinAt_entry hP i j).mul (hasDerivWithinAt_pi.1 hy j)
  simp only [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact h

/-- Derivative of a constant matrix times a vector. -/
theorem ric_hasDerivWithinAt_const_mulVec (M : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} {y' : ι → ℝ}
    {S : Set ℝ} {t : ℝ} (hy : HasDerivWithinAt y y' S t) :
    HasDerivWithinAt (fun τ => M *ᵥ y τ) (M *ᵥ y') S t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivWithinAt_pi.1 hy j).const_mul (M i j)
  simp only [mulVec, dotProduct]
  exact h

/-- Product rule for a dot product. -/
theorem ric_hasDerivWithinAt_dot {u w : ℝ → ι → ℝ} {u' w' : ι → ℝ} {S : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' S t) (hw : HasDerivWithinAt w w' S t) :
    HasDerivWithinAt (fun τ => u τ ⬝ᵥ w τ) (u' ⬝ᵥ w t + u t ⬝ᵥ w') S t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivWithinAt_pi.1 hu j).mul (hasDerivWithinAt_pi.1 hw j)
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact h

/-- Continuity of `τ ↦ M(τ) y(τ)`. -/
theorem ric_continuousOn_mulVec {M : ℝ → Matrix ι ι ℝ} {y : ℝ → ι → ℝ} {S : Set ℝ}
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) S) (hy : ContinuousOn y S) :
    ContinuousOn (fun τ => M τ *ᵥ y τ) S := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun j _ =>
    (continuousOn_pi.1 hM (i, j)).mul (continuousOn_pi.1 hy j)

/-- Continuity of `τ ↦ u(τ) ⬝ w(τ)`. -/
theorem ric_continuousOn_dot {u w : ℝ → ι → ℝ} {S : Set ℝ} (hu : ContinuousOn u S)
    (hw : ContinuousOn w S) : ContinuousOn (fun τ => u τ ⬝ᵥ w τ) S := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun j _ => (continuousOn_pi.1 hu j).mul (continuousOn_pi.1 hw j)

/-- A solution of the Riccati equation is continuous. -/
theorem ric_IsSol.continuousOn {A₁ A₂ N Q : Matrix ι ι ℝ} {s T : ℝ} {P : ℝ → Matrix ι ι ℝ}
    (h : ric_IsSol A₁ A₂ N Q s T P) : ContinuousOn (fun τ => ric_vec (P τ)) (Icc s T) :=
  fun t ht => (h t ht).continuousWithinAt

/-- A solution on `[s, T]` restricts to a solution on `[s', T]` for `s ≤ s'`. -/
theorem ric_IsSol.mono {A₁ A₂ N Q : Matrix ι ι ℝ} {s s' T : ℝ} {P : ℝ → Matrix ι ι ℝ}
    (h : ric_IsSol A₁ A₂ N Q s T P) (hs : s ≤ s') : ric_IsSol A₁ A₂ N Q s' T P :=
  fun t ht => (h t ⟨hs.trans ht.1, ht.2⟩).mono (Icc_subset_Icc hs le_rfl)

/-- **Uniqueness.** Two solutions of the Riccati equation on `[s, T]` with the same terminal
value agree on `[s, T]` (the field is only locally Lipschitz; both solutions lie in one ball). -/
theorem ric_unique {A₁ A₂ N Q : Matrix ι ι ℝ} {s T : ℝ} {P P' : ℝ → Matrix ι ι ℝ}
    (hP : ric_IsSol A₁ A₂ N Q s T P) (hP' : ric_IsSol A₁ A₂ N Q s T P') (hT : P T = P' T) :
    ∀ t ∈ Icc s T, P t = P' t := by
  obtain ⟨ρ₁, hρ₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨ρ₂, hρ₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hP'.continuousOn
  set ρ := max (max ρ₁ ρ₂) 0
  have hρ : 0 ≤ ρ := le_max_right _ _
  have hb : ∀ t ∈ Icc s T, ric_vec (P t) ∈ closedBall 0 ρ ∧ ric_vec (P' t) ∈ closedBall 0 ρ :=
    fun t ht => by
      rw [mem_closedBall, dist_zero_right, mem_closedBall, dist_zero_right]
      exact ⟨(hρ₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (hρ₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hleft : ∀ {R : ℝ → Matrix ι ι ℝ}, ric_IsSol A₁ A₂ N Q s T R → ∀ t ∈ Ioc s T,
      HasDerivWithinAt (fun τ => ric_vec (R τ)) (ric_vfield A₁ A₂ N Q (ric_vec (R t))) (Iic t) t :=
    fun hR t ht => (hR t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2⟩)
  have h := ODE_solution_unique_of_mem_Icc_left (v := fun _ => ric_vfield A₁ A₂ N Q)
    (s := fun _ => closedBall 0 ρ) (K := ⟨ric_lip A₁ A₂ N ρ, ric_lip_nonneg A₁ A₂ N hρ⟩)
    (fun _ _ => ric_vfield_lipschitzOnWith A₁ A₂ N Q hρ) hP.continuousOn (hleft hP)
    (fun t ht => (hb t (Ioc_subset_Icc_self ht)).1) hP'.continuousOn (hleft hP')
    (fun t ht => (hb t (Ioc_subset_Icc_self ht)).2) (by rw [hT])
  exact fun t ht => ric_vec_injective (h ht)

/-- The transpose of the Riccati field at `Pᵀ` (symmetric data). -/
theorem ric_field_transpose {A N Q : Matrix ι ι ℝ} (hN : Nᵀ = N) (hQ : Qᵀ = Q)
    (P : Matrix ι ι ℝ) : ric_field A A N Q Pᵀ = (ric_field A A N Q P)ᵀ := by
  unfold ric_field
  simp only [transpose_neg, transpose_add, transpose_sub, transpose_mul, transpose_transpose, hN,
    hQ, Matrix.mul_assoc]
  abel

/-- **Symmetry.** With symmetric `N`, `Q`, `Q_T` and `A₁ = A₂ = A`, the solution of the
Riccati equation with `P(T) = Q_T` is symmetric on `[s, T]`. -/
theorem ric_symm {A N Q QT : Matrix ι ι ℝ} (hN : Nᵀ = N) (hQ : Qᵀ = Q) (hQT : QTᵀ = QT)
    {s T : ℝ} {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A N Q s T P) (hPT : P T = QT) :
    ∀ t ∈ Icc s T, (P t)ᵀ = P t := by
  have hPt : ric_IsSol A A N Q s T (fun τ => (P τ)ᵀ) := fun t ht => by
    rw [ric_field_transpose hN hQ]
    exact hasDerivWithinAt_pi.2 fun p => hasDerivWithinAt_pi.1 (hP t ht) p.swap
  exact ric_unique hPt hP (by rw [hPT, hQT])

/-- **Linear ODEs.** For continuous `M` and `f` on `[t₀, T]`, `ẏ = M(t) y + f(t)`,
`y(t₀) = x`, has a solution on `[t₀, T]`. -/
theorem ric_linear_exists {M : ℝ → Matrix ι ι ℝ} {f : ℝ → ι → ℝ} {t₀ T : ℝ} (hT : t₀ ≤ T)
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) (Icc t₀ T)) (hf : ContinuousOn f (Icc t₀ T))
    (x : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y t₀ = x ∧
      ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (M τ *ᵥ y τ + f τ) (Icc t₀ T) τ := by
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb t₀ ⟨le_rfl, hT⟩)
  set K : ℝ := Fintype.card ι * Mb
  have hK : 0 ≤ K := by positivity
  set F : ℝ → (ι → ℝ) → (ι → ℝ) := fun s w => M (t₀ + s) *ᵥ w + f (t₀ + s) with hF
  have hmaps : MapsTo (fun s : ℝ => t₀ + s) (Icc 0 (T - t₀)) (Icc t₀ T) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hshift : ContinuousOn (fun s : ℝ => t₀ + s) (Icc 0 (T - t₀)) :=
    (continuous_const.add continuous_id).continuousOn
  have hcont : ∀ w, ContinuousOn (F · w) (Icc 0 (T - t₀)) := fun w =>
    (ric_continuousOn_mulVec (hM.comp hshift hmaps) continuousOn_const).add (hf.comp hshift hmaps)
  have hlip : ∀ s ∈ Icc 0 (T - t₀), LipschitzWith ⟨K, hK⟩ (F s) := fun s hs => by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm, hF]
    simp only [add_sub_add_right_eq_sub, ← mulVec_sub]
    refine (ric_norm_mulVec_le _ _).trans ?_
    change _ ≤ (Fintype.card ι : ℝ) * Mb * _
    gcongr
    exact hMb _ (hmaps hs)
  obtain ⟨α, hα0, hα⟩ := BFY.FiniteStateMFG.fsm_ode_exists (sub_nonneg.2 hT) hcont hlip x
  refine ⟨fun τ => α (τ - t₀), by simpa using hα0, fun τ hτ => ?_⟩
  have hmem : τ - t₀ ∈ Icc 0 (T - t₀) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmaps' : MapsTo (fun τ : ℝ => τ - t₀) (Icc t₀ T) (Icc 0 (T - t₀)) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hlin : HasDerivWithinAt (fun τ : ℝ => τ - t₀) 1 (Icc t₀ T) τ :=
    (hasDerivWithinAt_id τ _).sub_const t₀
  have := (hα (τ - t₀) hmem).scomp τ hlin hmaps'
  simpa [hF, Function.comp_def] using this

/-- **Local existence.** For any data and `0 < T`, the Riccati equation with `P(T) = Q_T` has
a solution on some `[s, T]` with `0 ≤ s < T`. -/
theorem ric_local_exists (A₁ A₂ N Q QT : Matrix ι ι ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ s ∈ Ico 0 T, ∃ P : ℝ → Matrix ι ι ℝ, P T = QT ∧ ric_IsSol A₁ A₂ N Q s T P := by
  set ρ : ℝ := ‖ric_vec QT‖ + 1
  have hρ : 0 ≤ ρ := by positivity
  set G : ℝ → (ι × ι → ℝ) → (ι × ι → ℝ) :=
    fun _ w => ric_vfield A₁ A₂ N Q (BFY.FiniteStateMFG.fsm_clamp ρ w)
  obtain ⟨α, hαT, hα⟩ := BFY.FiniteStateMFG.fsm_ode_exists_backward hT.le
    (F := G) (fun _ => continuousOn_const) (fun _ _ => ric_vfield_clamp_lipschitz A₁ A₂ N Q hρ)
    (ric_vec QT)
  have hc := (hα T ⟨hT.le, le_rfl⟩).continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδb⟩ := hc 1 one_pos
  set s := max 0 (T - δ / 2)
  have hs : s ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hball : ∀ τ ∈ Icc s T, ‖α τ‖ ≤ ρ := fun τ hτ => by
    have hτ0 : τ ∈ Icc 0 T := ⟨(le_max_left _ _).trans hτ.1, hτ.2⟩
    have hd : dist τ T < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.2, le_max_right 0 (T - δ / 2), hτ.1]
    have h1 := hδb hτ0 hd
    rw [dist_eq_norm, hαT] at h1
    have := norm_le_norm_sub_add (α τ) (ric_vec QT)
    linarith
  refine ⟨s, hs, fun τ => Matrix.of fun i j => α τ (i, j), ?_, fun t ht => ?_⟩
  · ext i j
    simp [hαT, ric_vec]
  · have ht0 : t ∈ Icc 0 T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have h := (hα t ht0).mono (Icc_subset_Icc (le_max_left 0 (T - δ / 2)) le_rfl)
    rw [show G t (α t) = ric_vfield A₁ A₂ N Q (α t) by
      simp only [G, BFY.FiniteStateMFG.fsm_clamp_eq (hball t ht)]] at h
    exact h

end BFY.RiccatiODE

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# The linear–quadratic verification theorem (completion of squares)

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). In the LQ chapters (Ch. 6, (6.6)–(6.14), pp. 46–47; Ch. 8,
(8.70)–(8.73), pp. 83–84) the value function is the quadratic `½ xᵀP(t)x + xᵀr(t) + s(t)` with
`P` the Riccati solution and `r`, `s` solutions of linear companion equations. This module
proves the deterministic form of that statement by completing the square.

For the dynamics `ẏ = A y + B v + c(t)` and the cost
`∫ₜ₀ᵀ (½ yᵀQy + ½ vᵀRv + q(t)ᵀy + k(t)) dt + ½ y(T)ᵀQ_T y(T) + q_Tᵀ y(T) + k_T`
(`ric_cost`), if `P` solves `dP/dt + PA + AᵀP - P N P + Q = 0` with `N = B R⁻¹ Bᵀ`,
`P(T) = Q_T`, and `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`,
`-ds/dt = rᵀc - ½ rᵀN r + k`, `s(T) = k_T`, then (`ric_verification`)

`cost(v) = ½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀) + ∫ ½ wᵀR w`,
`w = v + R⁻¹Bᵀ(P y + r)`.

Consequences: for `R ≻ 0` every control costs at least the quadratic value
(`ric_value_le_cost`), the feedback `v = -R⁻¹Bᵀ(P y + r)` attains it (`ric_cost_feedback`), and
the closed loop has a solution (`ric_closedLoop_exists`), so the value is attained
(`ric_value_attained`). With `Q, Q_T ⪰ 0` the Riccati solution is positive semidefinite
(`ric_posSemidef`). The pointwise identity behind all this is `ric_square`.

Departures: the book's (6.14) and (8.73) carry the diffusion term `tr(a P)` in `ds/dt`; this
module is deterministic (`σ = 0`), and a constant term in `s` changes nothing else.
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- A symmetric matrix moves across the dot product. -/
theorem ric_dot_mulVec_symm {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (a b : ι → ℝ) :
    a ⬝ᵥ (P *ᵥ b) = (P *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP]

omit [DecidableEq κ] in
/-- A rectangular matrix moves across the dot product as its transpose. -/
theorem ric_dot_mulVec_rect (B : Matrix ι κ ℝ) (a : ι → ℝ) (v : κ → ℝ) :
    a ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ a) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

omit [Fintype κ] [DecidableEq κ] in
/-- A transpose moves across the dot product. -/
theorem ric_dot_transpose (M : Matrix ι ι ℝ) (a b : ι → ℝ) :
    a ⬝ᵥ (Mᵀ *ᵥ b) = (M *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- **Completing the square** (pointwise form). With `N = B R⁻¹ Bᵀ`, `P` and `R` symmetric
and `R` invertible, the running cost plus the derivative of `½ yᵀPy + yᵀr + s` along
`ẏ = A y + B v + c` (with `Ṗ`, `ṙ`, `ṡ` given by the Riccati and companion equations) is
`½ wᵀR w`, `w = v + R⁻¹Bᵀ(P y + r)`. -/
theorem ric_square (A Q P : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (R : Matrix κ κ ℝ) (hP : Pᵀ = P)
    (hR : Rᵀ = R) (hRu : IsUnit R.det)
    (y c q r : ι → ℝ) (v : κ → ℝ) (k : ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (Q *ᵥ y)) + (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + q ⬝ᵥ y + k
      + ((1 / 2 : ℝ) * ((A *ᵥ y + B *ᵥ v + c) ⬝ᵥ (P *ᵥ y)
          + y ⬝ᵥ (ric_field A A (B * R⁻¹ * Bᵀ) Q P *ᵥ y + P *ᵥ (A *ᵥ y + B *ᵥ v + c)))
        + ((A *ᵥ y + B *ᵥ v + c) ⬝ᵥ r
          + y ⬝ᵥ (-((A - B * R⁻¹ * Bᵀ * P)ᵀ *ᵥ r + P *ᵥ c + q)))
        + -(r ⬝ᵥ c - (1 / 2 : ℝ) * (r ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r)) + k))
    = (1 / 2 : ℝ) * ((v + R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))) ⬝ᵥ
        (R *ᵥ (v + R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))))) := by
  set G := R⁻¹ with hGdef
  have hG : Gᵀ = G := by rw [hGdef, transpose_nonsing_inv, hR]
  have hRG : ∀ z, R *ᵥ (G *ᵥ z) = z := fun z => by
    rw [mulVec_mulVec, hGdef, mul_nonsing_inv _ hRu, one_mulVec]
  set a1 := Bᵀ *ᵥ (P *ᵥ y) with ha1
  set a2 := Bᵀ *ᵥ r with ha2
  have hN : ∀ z, (B * G * Bᵀ) *ᵥ z = B *ᵥ (G *ᵥ (Bᵀ *ᵥ z)) := fun z => by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hRHS : (1 / 2 : ℝ) * ((v + G *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))) ⬝ᵥ
        (R *ᵥ (v + G *ᵥ (Bᵀ *ᵥ (P *ᵥ y + r))))) = (1 / 2 : ℝ) * (v ⬝ᵥ (R *ᵥ v)) + a1 ⬝ᵥ v
        + a2 ⬝ᵥ v + (1 / 2 : ℝ) * (a1 ⬝ᵥ (G *ᵥ a1)) + a1 ⬝ᵥ (G *ᵥ a2)
        + (1 / 2 : ℝ) * (a2 ⬝ᵥ (G *ᵥ a2)) := by
    rw [show Bᵀ *ᵥ (P *ᵥ y + r) = a1 + a2 from mulVec_add _ _ _]
    have u1 : ∀ a, (G *ᵥ a) ⬝ᵥ (R *ᵥ v) = a ⬝ᵥ v := fun a => by
      rw [ric_dot_mulVec_symm hR, hRG]
    have u2 : (G *ᵥ a1) ⬝ᵥ a2 = a1 ⬝ᵥ (G *ᵥ a2) := by
      rw [dotProduct_comm, ric_dot_mulVec_symm hG]
      exact dotProduct_comm _ _
    simp only [mulVec_add, hRG, dotProduct_add, add_dotProduct, u1, u2]
    rw [dotProduct_comm v a1, dotProduct_comm v a2, dotProduct_comm (G *ᵥ a1) a1,
      dotProduct_comm (G *ᵥ a2) a2, dotProduct_comm (G *ᵥ a2) a1]
    ring
  have hF : y ⬝ᵥ (ric_field A A (B * G * Bᵀ) Q P *ᵥ y) =
      -(2 * ((A *ᵥ y) ⬝ᵥ (P *ᵥ y)) - a1 ⬝ᵥ (G *ᵥ a1) + y ⬝ᵥ (Q *ᵥ y)) := by
    unfold ric_field
    simp only [neg_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_neg,
      dotProduct_add, dotProduct_sub, hN]
    have t1 : y ⬝ᵥ P *ᵥ (A *ᵥ y) = (A *ᵥ y) ⬝ᵥ (P *ᵥ y) := by
      rw [ric_dot_mulVec_symm hP, dotProduct_comm]
    have t2 : y ⬝ᵥ Aᵀ *ᵥ (P *ᵥ y) = (A *ᵥ y) ⬝ᵥ (P *ᵥ y) := ric_dot_transpose _ _ _
    have t3 : y ⬝ᵥ P *ᵥ (B *ᵥ (G *ᵥ (Bᵀ *ᵥ (P *ᵥ y)))) = a1 ⬝ᵥ (G *ᵥ a1) := by
      rw [ric_dot_mulVec_symm hP, ric_dot_mulVec_rect]
    rw [t1, t2, t3]
    ring
  have hPe : ∀ z, y ⬝ᵥ (P *ᵥ z) = z ⬝ᵥ (P *ᵥ y) := fun z => by
    rw [ric_dot_mulVec_symm hP, dotProduct_comm]
  have hBv : ∀ z, (B *ᵥ v) ⬝ᵥ z = (Bᵀ *ᵥ z) ⬝ᵥ v := fun z => by
    rw [dotProduct_comm, ric_dot_mulVec_rect]
  have hT : y ⬝ᵥ ((A - B * G * Bᵀ * P)ᵀ *ᵥ r) = (A *ᵥ y) ⬝ᵥ r - a1 ⬝ᵥ (G *ᵥ a2) := by
    rw [ric_dot_transpose, sub_mulVec, sub_dotProduct, ← mulVec_mulVec, hN,
      dotProduct_comm (B *ᵥ (G *ᵥ (Bᵀ *ᵥ (P *ᵥ y)))) r, ric_dot_mulVec_rect B r, ← ha2, ← ha1,
      ric_dot_mulVec_symm hG, dotProduct_comm (G *ᵥ a2) a1]
  have hNr : r ⬝ᵥ ((B * G * Bᵀ) *ᵥ r) = a2 ⬝ᵥ (G *ᵥ a2) := by
    rw [hN, ric_dot_mulVec_rect]
  rw [hRHS, dotProduct_add y, hF, hPe, dotProduct_neg, dotProduct_add, dotProduct_add, hT, hNr,
    hPe c, add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct, hBv, hBv, ← ha1,
    ← ha2, dotProduct_comm y q, dotProduct_comm r c]
  ring
/-- Continuity of `τ ↦ M y(τ)` for a constant (possibly rectangular) matrix `M`. -/
theorem ric_continuousOn_const_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    {y : ℝ → n → ℝ} {S : Set ℝ} (hy : ContinuousOn y S) : ContinuousOn (fun τ => M *ᵥ y τ) S := by
  refine continuousOn_pi.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pi.1 hy j)

omit [Fintype κ] [DecidableEq κ] in
/-- Continuity of `τ ↦ M P(τ)` (entrywise) for a constant matrix `M`. -/
theorem ric_continuousOn_const_mul (M : Matrix ι ι ℝ) {P : ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hP : ContinuousOn (fun τ => ric_vec (P τ)) S) :
    ContinuousOn (fun τ => ric_vec (M * P τ)) S := by
  refine continuousOn_pi.2 fun p => ?_
  simp only [ric_vec, Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pi.1 hP (j, p.2))

omit [DecidableEq κ] in
/-- The LQ cost of the pair `(y, v)` on `[t₀, T]`: running cost
`½ yᵀQy + ½ vᵀRv + qᵀy + k` and terminal cost `½ yᵀQ_T y + q_Tᵀy + k_T`. -/
noncomputable def ric_cost (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (QT : Matrix ι ι ℝ)
    (q : ℝ → ι → ℝ) (k : ℝ → ℝ) (qT : ι → ℝ) (kT t₀ T : ℝ) (y : ℝ → ι → ℝ)
    (v : ℝ → κ → ℝ) : ℝ :=
  (∫ τ in t₀..T, ((1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) + (1 / 2 : ℝ) * (v τ ⬝ᵥ (R *ᵥ v τ))
      + q τ ⬝ᵥ y τ + k τ))
    + ((1 / 2 : ℝ) * (y T ⬝ᵥ (QT *ᵥ y T)) + qT ⬝ᵥ y T + kT)

omit [Fintype ι] in
/-- `N = B R⁻¹ Bᵀ` is symmetric when `R` is. -/
theorem ric_N_symm {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ} (hR : Rᵀ = R) :
    (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hR,
    Matrix.mul_assoc]

/-- BFY, (6.6)–(6.14), pp. 46–47, and (8.70)–(8.73), pp. 83–84, deterministic form [level (a)]: **LQ
verification theorem** (completion of squares). If `P` solves the Riccati equation with `P(T) =
Q_T`, and `r`, `s` solve the companion equations, then along any trajectory of `ẏ = A y + B v + c`
the cost equals the quadratic value at `(t₀, y(t₀))` plus `∫ ½ wᵀR w`, `w = v + R⁻¹Bᵀ(P y + r)`. -/
theorem ric_verification {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) :
    ric_cost Q R QT q k qT kT t₀ T y v =
      (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ +
        ∫ τ in t₀..T, (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
          (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) := by
  have hPsym : ∀ τ ∈ Icc t₀ T, (P τ)ᵀ = P τ := ric_symm (ric_N_symm hR) hQ hQT hP hPT
  set L : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) + (1 / 2 : ℝ) * (v τ ⬝ᵥ (R *ᵥ v τ))
      + q τ ⬝ᵥ y τ + k τ with hL
  set sq : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
      (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) with hsq
  set φ : ℝ → ℝ := fun τ => (1 / 2 : ℝ) * (y τ ⬝ᵥ (P τ *ᵥ y τ)) + y τ ⬝ᵥ r τ + s τ with hφdef
  have hyc : ContinuousOn y (Icc t₀ T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have hrc : ContinuousOn r (Icc t₀ T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  have hLc : ContinuousOn L (Icc t₀ T) :=
    (((continuousOn_const.mul (ric_continuousOn_dot hyc (ric_continuousOn_const_mulVec Q hyc))).add
      (continuousOn_const.mul (ric_continuousOn_dot hv (ric_continuousOn_const_mulVec R hv)))).add
      (ric_continuousOn_dot hq hyc)).add hk
  have hw : ContinuousOn (fun τ => v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) (Icc t₀ T) :=
    hv.add (ric_continuousOn_const_mulVec _ (ric_continuousOn_const_mulVec _
      ((ric_continuousOn_mulVec hP.continuousOn hyc).add hrc)))
  have hsqc : ContinuousOn sq (Icc t₀ T) :=
    continuousOn_const.mul (ric_continuousOn_dot hw (ric_continuousOn_const_mulVec R hw))
  have hφ : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt φ (sq τ - L τ) (Icc t₀ T) τ := fun τ hτ => by
    have h1 := ric_hasDerivWithinAt_dot (hy τ hτ) (ric_hasDerivWithinAt_mulVec (hP τ hτ) (hy τ hτ))
    have h2 := ric_hasDerivWithinAt_dot (hy τ hτ) (hr τ hτ)
    have h := ((h1.const_mul (1 / 2 : ℝ)).add h2).add (hs τ hτ)
    refine h.congr_deriv ?_
    have := ric_square A Q (P τ) B R (hPsym τ hτ) hR hRu (y τ) (c τ) (q τ) (r τ) (v τ) (k τ)
    rw [hsq, hL]
    linarith
  have hφc : ContinuousOn φ (Icc t₀ T) := fun τ hτ => (hφ τ hτ).continuousWithinAt
  have hint := integral_eq_sub_of_hasDeriv_right_of_le ht₀ hφc
    (fun τ hτ => ((hφ τ (Ioo_subset_Icc_self hτ)).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
    ((hsqc.sub hLc).intervalIntegrable_of_Icc ht₀)
  rw [integral_sub (hsqc.intervalIntegrable_of_Icc ht₀) (hLc.intervalIntegrable_of_Icc ht₀)]
    at hint
  simp only [hφdef, hPT, hrT, hsT] at hint
  unfold ric_cost
  rw [dotProduct_comm qT (y T)]
  linarith

omit [Fintype ι] in
/-- A real Hermitian matrix is symmetric. -/
theorem ric_transpose_of_isHermitian {M : Matrix ι ι ℝ} (h : M.IsHermitian) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.eq

/-- A positive definite matrix has a unit determinant. -/
theorem ric_isUnit_det {R : Matrix κ κ ℝ} (hR : R.PosDef) : IsUnit R.det :=
  (isUnit_iff_isUnit_det R).1 hR.isUnit

/-- **Every control costs at least the quadratic value** (`R ≻ 0`). Under the hypotheses of
`ric_verification`, `cost(v) ≥ ½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀)`. -/
theorem ric_value_le_cost {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : R.PosDef)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) :
    (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ ≤
      ric_cost Q R QT q k qT kT t₀ T y v := by
  rw [ric_verification hQ hQT (ric_transpose_of_isHermitian hR.isHermitian) (ric_isUnit_det hR)
    ht₀ hP hPT hr hrT hs hsT hy hv hq hk]
  refine le_add_of_nonneg_right (integral_nonneg ht₀ fun τ _ => ?_)
  have := hR.posSemidef.dotProduct_mulVec_nonneg
    (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))
  rw [star_trivial] at this
  positivity

/-- **The feedback attains the value.** Along a trajectory driven by the feedback
`v = -R⁻¹Bᵀ(P y + r)` the cost equals `½ y(t₀)ᵀP(t₀)y(t₀) + y(t₀)ᵀr(t₀) + s(t₀)`. -/
theorem ric_cost_feedback {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) {y : ℝ → ι → ℝ} {v : ℝ → κ → ℝ}
    (hy : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ)
    (hv : ContinuousOn v (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T))
    (hfb : ∀ τ ∈ Icc t₀ T, v τ = -(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))) :
    ric_cost Q R QT q k qT kT t₀ T y v =
      (1 / 2 : ℝ) * (y t₀ ⬝ᵥ (P t₀ *ᵥ y t₀)) + y t₀ ⬝ᵥ r t₀ + s t₀ := by
  rw [ric_verification hQ hQT hR hRu ht₀ hP hPT hr hrT hs hsT hy hv hq hk]
  have h0 : ∫ τ in t₀..T, (1 / 2 : ℝ) * ((v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) ⬝ᵥ
      (R *ᵥ (v τ + R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))))) = ∫ _τ in t₀..T, (0 : ℝ) := by
    refine integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht₀] at hτ
    simp only [hfb τ hτ, neg_add_cancel, zero_dotProduct, mul_zero]
  rw [h0, intervalIntegral.integral_zero, add_zero]

/-- **The closed loop exists.** If `P` solves the Riccati equation and `r`, `c` are continuous
on `[t₀, T]`, the closed-loop equation `ẏ = A y + B v + c` with `v = -R⁻¹Bᵀ(P y + r)` has a
solution from any `y(t₀) = x`. -/
theorem ric_closedLoop_exists {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {t₀ T : ℝ} (ht₀ : t₀ ≤ T) {P : ℝ → Matrix ι ι ℝ}
    (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) {r c : ℝ → ι → ℝ}
    (hr : ContinuousOn r (Icc t₀ T)) (hc : ContinuousOn c (Icc t₀ T)) (x : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y t₀ = x ∧ ∀ τ ∈ Icc t₀ T, HasDerivWithinAt y
      (A *ᵥ y τ + B *ᵥ (-(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ)))) + c τ) (Icc t₀ T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (A - B * R⁻¹ * Bᵀ * P τ)) (Icc t₀ T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hP.continuousOn)
  have hf : ContinuousOn (fun τ => c τ - (B * R⁻¹ * Bᵀ) *ᵥ r τ) (Icc t₀ T) :=
    hc.sub (ric_continuousOn_const_mulVec _ hr)
  obtain ⟨y, hy0, hy⟩ := ric_linear_exists ht₀ hM hf x
  refine ⟨y, hy0, fun τ hτ => (hy τ hτ).congr_deriv ?_⟩
  simp only [sub_mulVec, mulVec_neg, mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc]
  abel

/-- **The value is attained**: from any `(t₀, x)` the feedback `v = -R⁻¹Bᵀ(P y + r)` gives an
admissible (continuous) control whose cost is `½ xᵀP(t₀)x + xᵀr(t₀) + s(t₀)`. -/
theorem ric_value_attained {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Qᵀ = Q) (hQT : QTᵀ = QT) (hR : Rᵀ = R) (hRu : IsUnit R.det)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} {qT : ι → ℝ} {kT t₀ T : ℝ} (ht₀ : t₀ ≤ T)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT)
    {r : ℝ → ι → ℝ} (hr : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc t₀ T) τ) (hrT : r T = qT)
    {s : ℝ → ℝ} (hs : ∀ τ ∈ Icc t₀ T, HasDerivWithinAt s
      (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc t₀ T) τ)
    (hsT : s T = kT) (hc : ContinuousOn c (Icc t₀ T)) (hq : ContinuousOn q (Icc t₀ T))
    (hk : ContinuousOn k (Icc t₀ T)) (x : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, ∃ v : ℝ → κ → ℝ, y t₀ = x ∧
      (∀ τ ∈ Icc t₀ T, HasDerivWithinAt y (A *ᵥ y τ + B *ᵥ v τ + c τ) (Icc t₀ T) τ) ∧
      ContinuousOn v (Icc t₀ T) ∧
      ric_cost Q R QT q k qT kT t₀ T y v = (1 / 2 : ℝ) * (x ⬝ᵥ (P t₀ *ᵥ x)) + x ⬝ᵥ r t₀ + s t₀ := by
  have hrc : ContinuousOn r (Icc t₀ T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  obtain ⟨y, hy0, hy⟩ := ric_closedLoop_exists ht₀ hP hrc hc x
  set v : ℝ → κ → ℝ := fun τ => -(R⁻¹ *ᵥ (Bᵀ *ᵥ (P τ *ᵥ y τ + r τ))) with hvdef
  have hyc : ContinuousOn y (Icc t₀ T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have hv : ContinuousOn v (Icc t₀ T) :=
    (ric_continuousOn_const_mulVec _ (ric_continuousOn_const_mulVec _
      ((ric_continuousOn_mulVec hP.continuousOn hyc).add hrc))).neg
  refine ⟨y, v, hy0, hy, hv, ?_⟩
  rw [← hy0]
  exact ric_cost_feedback hQ hQT hR hRu ht₀ hP hPT hr hrT hs hsT hy hv hq hk fun _ _ => rfl

/-- The homogeneous companion solutions: `r = 0`, `s = 0` when `c = q = 0`, `k = 0`. -/
theorem ric_companion_zero {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {P : ℝ → Matrix ι ι ℝ} {t₀ T : ℝ} :
    (∀ τ ∈ Icc t₀ T, HasDerivWithinAt (fun _ => (0 : ι → ℝ))
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ (fun _ => (0 : ι → ℝ)) τ
        + P τ *ᵥ (fun _ => (0 : ι → ℝ)) τ + (fun _ => (0 : ι → ℝ)) τ)) (Icc t₀ T) τ) ∧
    (∀ τ ∈ Icc t₀ T, HasDerivWithinAt (fun _ => (0 : ℝ))
      (-((fun _ => (0 : ι → ℝ)) τ ⬝ᵥ (fun _ => (0 : ι → ℝ)) τ - (1 / 2 : ℝ) *
        ((fun _ => (0 : ι → ℝ)) τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ (fun _ => (0 : ι → ℝ)) τ))
          + (fun _ => (0 : ℝ)) τ)) (Icc t₀ T) τ) := by
  refine ⟨fun τ _ => ?_, fun τ _ => ?_⟩
  · simpa only [mulVec_zero, add_zero, neg_zero] using hasDerivWithinAt_const τ _ (0 : ι → ℝ)
  · simpa only [zero_dotProduct, mul_zero, sub_zero, add_zero, neg_zero] using
      hasDerivWithinAt_const τ _ (0 : ℝ)

/-- **Positive semidefiniteness.** If `Q, Q_T ⪰ 0` and `R ≻ 0`, the solution of the
symmetric Riccati equation with `P(T) = Q_T` is positive semidefinite on `[t₀, T]`:
`½ xᵀP(t)x` is the cost of the optimal closed loop from `(t, x)`, which is `≥ 0`. -/
theorem ric_posSemidef {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {t₀ T : ℝ}
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q t₀ T P) (hPT : P T = QT) :
    ∀ t ∈ Icc t₀ T, (P t).PosSemidef := by
  intro t ht
  have hQs : Qᵀ = Q := ric_transpose_of_isHermitian hQ.isHermitian
  have hQTs : QTᵀ = QT := ric_transpose_of_isHermitian hQT.isHermitian
  have hPt := hP.mono ht.1
  have hRs : Rᵀ = R := ric_transpose_of_isHermitian hR.isHermitian
  have hsym := ric_symm (ric_N_symm hRs) hQs hQTs hP hPT t ht
  refine PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x => ?_
  rw [star_trivial]
  obtain ⟨hr, hs⟩ := ric_companion_zero (A := A) (B := B) (R := R) (P := P) (t₀ := t) (T := T)
  obtain ⟨y, v, hy0, hy, hv, hcost⟩ :=
    ric_value_attained hQs hQTs hRs (ric_isUnit_det hR) ht.2 hPt hPT hr rfl hs rfl
      continuousOn_const continuousOn_const continuousOn_const x
  simp only [dotProduct_zero, add_zero] at hcost
  have hnn : 0 ≤ ric_cost Q R QT (fun _ => 0) (fun _ => 0) 0 0 t T y v := by
    unfold ric_cost
    refine add_nonneg (integral_nonneg ht.2 fun τ _ => ?_) ?_
    · have h1 := hQ.dotProduct_mulVec_nonneg (y τ)
      have h2 := hR.posSemidef.dotProduct_mulVec_nonneg (v τ)
      rw [star_trivial] at h1 h2
      simp only [zero_dotProduct, add_zero]
      positivity
    · have h1 := hQT.dotProduct_mulVec_nonneg (y T)
      rw [star_trivial] at h1
      simp only [zero_dotProduct, add_zero]
      positivity
  linarith

end BFY.RiccatiODE

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Global existence of the symmetric Riccati solution

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). The book states after (6.9), p. 46, that "this Riccati equation
has a unique positive symmetric solution" and uses the same equation in (6.29), (6.36) and
(8.71). This module proves it on `[0, T]` for `Q ⪰ 0`, `Q_T ⪰ 0`, `R ≻ 0`.

* The a priori bound (`ric_apriori`): any solution on `[s, T]` (`0 ≤ s`) is positive
  semidefinite (`ric_posSemidef`) and `xᵀP(t)x ≤ 2 · cost of the zero control from (t, x)`
  (`ric_value_le_cost`); the zero-control trajectory grows at most like `e^{#ι ‖A‖ t}`
  (Grönwall, `ric_zero_control_norm`), so every entry of `P(t)` is bounded by
  `ric_bound A Q QT T = #ι² (T ‖Q‖ + ‖Q_T‖) e^{2 #ι ‖A‖ T}` (`ric_entry_bound`).
* Global existence (`ric_global_exists`): the clamped field at radius `ric_bound + 1` is
  globally Lipschitz; its backward solution on `[0, T]` cannot leave the ball, since on the
  last interval where it stays within the clamp radius it solves the Riccati equation and the
  a priori bound applies.
* Existence, uniqueness, symmetry, positivity and the bound together (`ric_exists_unique`), and
  the book's instances (6.9)/(6.29) (`ric_eq_6_9`), (6.36) under (6.35) (`ric_eq_6_36`), and
  (8.71) (`ric_eq_8_71`).

Departure: "positive" in the book must be read as positive *semidefinite*: with `Q = 0` and
`Q_T = 0` (allowed in (8.71)) the solution is `P ≡ 0` (`ric_zero_solution`). Without the sign
conditions the solution can blow up (see `BFYRiccatiODE.Scalar`).
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The quadratic form at `a e_i + b e_j`. -/
theorem ric_quad_single [DecidableEq ι] (P : Matrix ι ι ℝ) (i j : ι) (a b : ℝ) :
    (Pi.single i a + Pi.single j b) ⬝ᵥ (P *ᵥ (Pi.single i a + Pi.single j b)) =
      a * a * P i i + a * b * P i j + b * a * P j i + b * b * P j j := by
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, mulVec_single]
  simp
  ring

/-- `‖a e_i + b e_j‖ ≤ 1` for `i ≠ j` and `|a|, |b| ≤ 1`. -/
theorem ric_norm_single_add_le [DecidableEq ι] {i j : ι} (hij : i ≠ j) {a b : ℝ} (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) : ‖(Pi.single i a + Pi.single j b : ι → ℝ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [Real.norm_eq_abs, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) hij
  · simpa using ha
  · simpa using hb
  · simp

/-- **Entry bound from the quadratic form.** If `P` is symmetric, `xᵀPx ≥ 0`, and
`xᵀPx ≤ C` for `‖x‖ ≤ 1`, then every entry of `P` is at most `C` in absolute value. -/
theorem ric_entry_bound {P : Matrix ι ι ℝ} (hsym : Pᵀ = P) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x))
    {C : ℝ} (hC : 0 ≤ C) (hub : ∀ x : ι → ℝ, ‖x‖ ≤ 1 → x ⬝ᵥ (P *ᵥ x) ≤ C) :
    ‖ric_vec P‖ ≤ C := by
  classical
  have hdiag : ∀ k, 0 ≤ P k k ∧ P k k ≤ C := fun k => by
    have hq : (Pi.single k 1 : ι → ℝ) ⬝ᵥ (P *ᵥ Pi.single k 1) = P k k := by simp
    have hn : ‖(Pi.single k 1 : ι → ℝ)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
      rw [Real.norm_eq_abs, Pi.single_apply]
      split_ifs <;> simp
    exact ⟨hq ▸ hpsd _, hq ▸ hub _ hn⟩
  refine (pi_norm_le_iff_of_nonneg hC).2 fun p => ?_
  rw [Real.norm_eq_abs]
  change |P p.1 p.2| ≤ C
  obtain ⟨i, j⟩ := p
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hdiag i).1]
    exact (hdiag i).2
  have hji : P j i = P i j := by
    have := congrFun (congrFun hsym i) j
    rwa [transpose_apply] at this
  have h1 := hub _ (ric_norm_single_add_le hij (a := 1) (b := 1) (by simp) (by simp))
  have h2 := hub _ (ric_norm_single_add_le hij (a := 1) (b := -1) (by simp) (by simp))
  rw [ric_quad_single, hji] at h1 h2
  have hi := (hdiag i).1
  have hj := (hdiag j).1
  rw [abs_le]
  constructor <;> nlinarith

/-- The constant of the a priori bound: `#ι² (T ‖Q‖ + ‖Q_T‖) e^{2 #ι ‖A‖ T}`. -/
noncomputable def ric_bound (A Q QT : Matrix ι ι ℝ) (T : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) ^ 2 * (T * ‖ric_vec Q‖ + ‖ric_vec QT‖) *
    Real.exp (2 * ((Fintype.card ι : ℝ) * ‖ric_vec A‖) * T)

/-- The a priori bound constant is nonnegative. -/
theorem ric_bound_nonneg (A Q QT : Matrix ι ι ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ ric_bound A Q QT T := by
  unfold ric_bound
  positivity

/-- The quadratic form bound `|xᵀMx| ≤ #ι² ‖M‖ ‖x‖²`. -/
theorem ric_abs_quad_le (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ (Fintype.card ι : ℝ) ^ 2 * ‖ric_vec M‖ * (‖x‖ * ‖x‖) := by
  refine (ric_abs_dot_le _ _).trans ?_
  have := ric_norm_mulVec_le M x
  have hx := norm_nonneg x
  calc (Fintype.card ι : ℝ) * ‖x‖ * ‖M *ᵥ x‖
      ≤ (Fintype.card ι : ℝ) * ‖x‖ * ((Fintype.card ι : ℝ) * ‖ric_vec M‖ * ‖x‖) := by gcongr
    _ = _ := by ring

/-- The terminal matrix satisfies the a priori bound. -/
theorem ric_norm_QT_le (A Q : Matrix ι ι ℝ) {QT : Matrix ι ι ℝ} (hQT : QT.PosSemidef)
    {T : ℝ} (hT : 0 ≤ T) : ‖ric_vec QT‖ ≤ ric_bound A Q QT T := by
  refine ric_entry_bound (ric_transpose_of_isHermitian hQT.isHermitian)
    (fun x => by simpa using hQT.dotProduct_mulVec_nonneg x) (ric_bound_nonneg A Q QT hT)
    fun x hx => ?_
  refine (le_abs_self _).trans ((ric_abs_quad_le QT x).trans ?_)
  have hx1 : ‖x‖ * ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
  have he : 1 ≤ Real.exp (2 * ((Fintype.card ι : ℝ) * ‖ric_vec A‖) * T) :=
    Real.one_le_exp (by positivity)
  unfold ric_bound
  have hQn := norm_nonneg (ric_vec Q)
  have hQTn := norm_nonneg (ric_vec QT)
  calc (Fintype.card ι : ℝ) ^ 2 * ‖ric_vec QT‖ * (‖x‖ * ‖x‖)
      ≤ (Fintype.card ι : ℝ) ^ 2 * (T * ‖ric_vec Q‖ + ‖ric_vec QT‖) * 1 := by
        gcongr
        nlinarith
    _ ≤ _ := by gcongr

/-- **Grönwall for the uncontrolled flow**: `ẏ = A y` gives `‖y(τ)‖ ≤ ‖y(t)‖ e^{#ι‖A‖(τ-t)}`. -/
theorem ric_zero_control_norm {A : Matrix ι ι ℝ} {t T : ℝ} {y : ℝ → ι → ℝ}
    (hy : ∀ τ ∈ Icc t T, HasDerivWithinAt y (A *ᵥ y τ) (Icc t T) τ) :
    ∀ τ ∈ Icc t T,
      ‖y τ‖ ≤ ‖y t‖ * Real.exp ((Fintype.card ι : ℝ) * ‖ric_vec A‖ * (τ - t)) := by
  have hc : ContinuousOn y (Icc t T) := fun τ hτ => (hy τ hτ).continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := (Fintype.card ι : ℝ) * ‖ric_vec A‖) (ε := 0) (δ := ‖y t‖) hc
    (fun τ hτ => (hy τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hτ.1, hτ.2⟩)) le_rfl
    (fun τ _ => by rw [add_zero]; exact ric_norm_mulVec_le A (y τ))
  intro τ hτ
  have := h τ hτ
  rwa [gronwallBound_ε0] at this

/-- **A priori bound.** If `Q, Q_T ⪰ 0`, `R ≻ 0` and `P` solves the symmetric Riccati
equation on `[s, T]` with `0 ≤ s` and `P(T) = Q_T`, then for `t ∈ [s, T]`, `P(t) ⪰ 0` and
every entry of `P(t)` is bounded by `ric_bound A Q QT T`. -/
theorem ric_apriori {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {s T : ℝ} (hs : 0 ≤ s)
    {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q s T P) (hPT : P T = QT) :
    ∀ t ∈ Icc s T, (P t).PosSemidef ∧ ‖ric_vec (P t)‖ ≤ ric_bound A Q QT T := by
  intro t ht
  have hpsd := ric_posSemidef hQ hQT hR hP hPT t ht
  refine ⟨hpsd, ?_⟩
  have hT : 0 ≤ T := hs.trans (ht.1.trans ht.2)
  have hQs : Qᵀ = Q := ric_transpose_of_isHermitian hQ.isHermitian
  have hQTs : QTᵀ = QT := ric_transpose_of_isHermitian hQT.isHermitian
  refine ric_entry_bound (ric_transpose_of_isHermitian hpsd.isHermitian)
    (fun x => by simpa using hpsd.dotProduct_mulVec_nonneg x) (ric_bound_nonneg A Q QT hT)
    fun x hx => ?_
  -- the zero control from `(t, x)`
  obtain ⟨y, hy0, hy⟩ := ric_linear_exists (M := fun _ => A) (f := fun _ => 0) ht.2
    continuousOn_const continuousOn_const x
  have hy' : ∀ τ ∈ Icc t T, HasDerivWithinAt y
      (A *ᵥ y τ + B *ᵥ (fun _ => (0 : κ → ℝ)) τ + (fun _ => (0 : ι → ℝ)) τ) (Icc t T) τ :=
    fun τ hτ => by simpa using hy τ hτ
  have hyA : ∀ τ ∈ Icc t T, HasDerivWithinAt y (A *ᵥ y τ) (Icc t T) τ :=
    fun τ hτ => by simpa using hy τ hτ
  obtain ⟨hr, hs'⟩ := ric_companion_zero (A := A) (B := B) (R := R) (P := P) (t₀ := t) (T := T)
  have hle := ric_value_le_cost hQs hQTs hR ht.2 (hP.mono ht.1) hPT hr rfl hs' rfl hy'
    continuousOn_const continuousOn_const continuousOn_const
  rw [hy0] at hle
  simp only [dotProduct_zero, add_zero] at hle
  -- bound the cost of the zero control
  set c : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := c * ‖ric_vec A‖
  have hK : 0 ≤ K := by positivity
  set E : ℝ := Real.exp (K * T)
  have hE2 : E * E = Real.exp (2 * K * T) := by
    rw [← Real.exp_add]
    ring_nf
  have hyb : ∀ τ ∈ Icc t T, ‖y τ‖ ≤ E := fun τ hτ => by
    refine (ric_zero_control_norm hyA τ hτ).trans ?_
    rw [hy0]
    calc ‖x‖ * Real.exp (K * (τ - t)) ≤ 1 * Real.exp (K * T) := by
          gcongr
          linarith [hτ.2, hs.trans ht.1]
      _ = E := one_mul _
  have hquad : ∀ (M : Matrix ι ι ℝ), ∀ τ ∈ Icc t T,
      y τ ⬝ᵥ (M *ᵥ y τ) ≤ c ^ 2 * ‖ric_vec M‖ * (E * E) := fun M τ hτ => by
    refine (le_abs_self _).trans ((ric_abs_quad_le M (y τ)).trans ?_)
    have h := hyb τ hτ
    have hn := norm_nonneg (y τ)
    gcongr
  have hint : ∫ τ in t..T, (1 / 2 : ℝ) * (y τ ⬝ᵥ (Q *ᵥ y τ)) ≤
      (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E)) * T := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (a := t) (b := T)
      (C := (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E))) fun τ hτ => ?_).trans ?_
    · rw [uIoc_of_le ht.2] at hτ
      have hτ' : τ ∈ Icc t T := Ioc_subset_Icc_self hτ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      exact (ric_abs_quad_le Q (y τ)).trans (by
        have h := hyb τ hτ'
        have hn := norm_nonneg (y τ)
        gcongr)
    · rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
      have : 0 ≤ (1 / 2 : ℝ) * (c ^ 2 * ‖ric_vec Q‖ * (E * E)) := by positivity
      nlinarith [hs.trans ht.1]
  have hterm := hquad QT T ⟨ht.2, le_rfl⟩
  unfold ric_cost at hle
  simp only [zero_dotProduct, add_zero, mul_zero] at hle
  unfold ric_bound
  rw [← hE2]
  nlinarith

/-- **Global existence on `[0, T]`** (the main theorem). If `Q ⪰ 0`, `Q_T ⪰ 0`, `R ≻ 0` and
`0 ≤ T`, the symmetric Riccati equation `dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q = 0`,
`P(T) = Q_T`, has a solution on `[0, T]`. -/
theorem ric_global_exists {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P := by
  set N := B * R⁻¹ * Bᵀ
  set C := ric_bound A Q QT T
  have hC : 0 ≤ C := ric_bound_nonneg A Q QT hT
  set ρ : ℝ := C + 1
  have hρ : 0 ≤ ρ := by positivity
  set G : ℝ → (ι × ι → ℝ) → (ι × ι → ℝ) :=
    fun _ w => ric_vfield A A N Q (BFY.FiniteStateMFG.fsm_clamp ρ w) with hG
  obtain ⟨α, hαT, hα⟩ := BFY.FiniteStateMFG.fsm_ode_exists_backward hT (F := G)
    (fun _ => continuousOn_const) (fun _ _ => ric_vfield_clamp_lipschitz A A N Q hρ) (ric_vec QT)
  set Pα : ℝ → Matrix ι ι ℝ := fun τ => Matrix.of fun i j => α τ (i, j) with hPα
  have hPαT : Pα T = QT := by
    ext i j
    simp [hPα, hαT, ric_vec]
  have hsolve : ∀ a ∈ Icc 0 T, (∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ) → ric_IsSol A A N Q a T Pα :=
    fun a ha hb t ht => by
      have h := (hα t ⟨ha.1.trans ht.1, ht.2⟩).mono (Icc_subset_Icc ha.1 le_rfl)
      rw [show G t (α t) = ric_vfield A A N Q (α t) by
        simp only [hG, BFY.FiniteStateMFG.fsm_clamp_eq (hb t ht)]] at h
      exact h
  have hbound : ∀ a ∈ Icc 0 T, (∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ) → ∀ τ ∈ Icc a T, ‖α τ‖ ≤ C :=
    fun a ha hb τ hτ => (ric_apriori hQ hQT hR ha.1 (hsolve a ha hb) hPαT τ hτ).2
  have hc : ContinuousOn α (Icc 0 T) := hα.continuousOn
  have hαTC : ‖α T‖ ≤ C := by
    rw [hαT]
    exact ric_norm_QT_le A Q hQT hT
  have hall : ∀ τ ∈ Icc 0 T, ‖α τ‖ ≤ C := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨τ1, hτ1, hτ1C⟩ := hcon
    set ε := min (‖α τ1‖ - C) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    set S := Icc 0 T ∩ {τ | C + ε ≤ ‖α τ‖}
    have hSc : IsClosed S :=
      hc.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hτ1S : τ1 ∈ S := ⟨hτ1, by
      change C + ε ≤ ‖α τ1‖
      linarith [min_le_left (‖α τ1‖ - C) (1 / 2)]⟩
    have hSbdd : BddAbove S := ⟨T, fun x hx => hx.1.2⟩
    set a := sSup S
    have haS : a ∈ S := hSc.csSup_mem ⟨τ1, hτ1S⟩ hSbdd
    have haC : C + ε ≤ ‖α a‖ := haS.2
    have habove : ∀ τ ∈ Ioc a T, ‖α τ‖ < C + ε := fun τ hτ => by
      by_contra h
      rw [not_lt] at h
      have : τ ≤ a := le_csSup hSbdd ⟨⟨haS.1.1.trans hτ.1.le, hτ.2⟩, h⟩
      linarith [hτ.1]
    have haT : a < T := lt_of_le_of_ne haS.1.2 fun h => by
      rw [h] at haC
      linarith
    obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (hc a haS.1) (1 / 2) (by norm_num)
    set τ' := min (a + δ / 2) T
    have hτ'1 : a < τ' := lt_min (by linarith) haT
    have hτ'2 : τ' ≤ T := min_le_right _ _
    have hτ'a : dist τ' a < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (a + δ / 2) T]
    have h1 := hδb ⟨haS.1.1.trans hτ'1.le, hτ'2⟩ hτ'a
    have h2 := habove τ' ⟨hτ'1, hτ'2⟩
    have hαa : ‖α a‖ ≤ ρ := by
      have h3 := norm_le_norm_sub_add (α a) (α τ')
      rw [← dist_eq_norm, dist_comm] at h3
      linarith
    have hb : ∀ τ ∈ Icc a T, ‖α τ‖ ≤ ρ := fun τ hτ => by
      rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h]
        exact hαa
      · linarith [habove τ ⟨h, hτ.2⟩]
    have := hbound a haS.1 hb a ⟨le_rfl, haT.le⟩
    linarith
  exact ⟨Pα, hPαT, hsolve 0 ⟨le_rfl, hT⟩ fun τ hτ => (hall τ hτ).trans (by linarith)⟩

/-- BFY, p. 46 after (6.9) [level (a)]: **existence, uniqueness, symmetry, positivity and the
bound.** For `Q ⪰ 0`, `Q_T ⪰ 0`,
`R ≻ 0`, `0 ≤ T`, the symmetric Riccati equation with `P(T) = Q_T` has a solution on `[0, T]`;
it is symmetric, positive semidefinite and bounded by `ric_bound A Q QT T`, and every solution
on `[0, T]` with the same terminal value coincides with it. -/
theorem ric_exists_unique {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef ∧ ‖ric_vec (P t)‖ ≤ ric_bound A Q QT T) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = QT → ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP⟩ := ric_global_exists (A := A) (B := B) hQ hQT hR hT
  refine ⟨P, hPT, hP, fun t ht => ⟨?_, ric_apriori hQ hQT hR le_rfl hP hPT t ht⟩,
    fun P' hP'T hP' => ric_unique hP' hP (by rw [hP'T, hPT])⟩
  exact ric_symm (ric_N_symm (ric_transpose_of_isHermitian hR.isHermitian))
    (ric_transpose_of_isHermitian hQ.isHermitian) (ric_transpose_of_isHermitian hQT.isHermitian)
    hP hPT t ht

/-- BFY, (6.9), p. 46, and (6.29), p. 49 [level (a)]: the Riccati equation
`dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q + Q̄ = 0`, `P(T) = Q_T + Q̄_T`, "has a unique positive
symmetric solution" on `[0, T]` — proved for `Q + Q̄ ⪰ 0`, `Q_T + Q̄_T ⪰ 0`, `R ≻ 0`, with
"positive" meaning positive semidefinite (`ric_zero_solution`). -/
theorem ric_eq_6_9 {A Q Qbar QT QbarT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : (Q + Qbar).PosSemidef) (hQT : (QT + QbarT).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = QT + QbarT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = QT + QbarT →
        ric_IsSol A A (B * R⁻¹ * Bᵀ) (Q + Qbar) 0 T P' → ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := ric_exists_unique (A := A) (B := B) hQ hQT hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

/-- BFY, (6.36), p. 51 [level (a)]: under (6.35), `Q + (I - S)ᵀQ̄(I - S) ⪰ 0` and
`Q_T + (I - S_T)ᵀQ̄_T(I - S_T) ⪰ 0`, with `R ≻ 0`, the symmetric Riccati equation
`dΣ/dt + Σ(A + Ā) + (A + Ā)ᵀΣ - Σ B R⁻¹ Bᵀ Σ + Q + (I - S)ᵀQ̄(I - S) = 0`,
`Σ(T) = Q_T + (I - S_T)ᵀQ̄_T(I - S_T)`, has a unique solution on `[0, T]`, symmetric and
positive semidefinite. -/
theorem ric_eq_6_36 [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, Sig T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) ∧
      ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig ∧
      (∀ t ∈ Icc 0 T, (Sig t)ᵀ = Sig t ∧ (Sig t).PosSemidef) ∧
      ∀ Sig' : ℝ → Matrix ι ι ℝ, Sig' T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) →
        ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig' →
          ∀ t ∈ Icc 0 T, Sig' t = Sig t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ := ric_exists_unique (A := A + Abar) (B := B) h635 h635T hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

/-- BFY, (8.71), p. 84 [level (a)]: the Riccati equation `dP/dt + PA + AᵀP - P B R⁻¹ Bᵀ P + Q = 0`
with `P(T) = 0` has a unique solution on `[0, T]` for `Q ⪰ 0`, `R ≻ 0`; it is symmetric and
positive semidefinite. -/
theorem ric_eq_8_71 {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix ι ι ℝ, P T = 0 ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧
      (∀ t ∈ Icc 0 T, (P t)ᵀ = P t ∧ (P t).PosSemidef) ∧
      ∀ P' : ℝ → Matrix ι ι ℝ, P' T = 0 → ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P' →
        ∀ t ∈ Icc 0 T, P' t = P t := by
  obtain ⟨P, hPT, hP, hb, hu⟩ :=
    ric_exists_unique (A := A) (B := B) (QT := 0) hQ PosSemidef.zero hR hT
  exact ⟨P, hPT, hP, fun t ht => ⟨(hb t ht).1, (hb t ht).2.1⟩, hu⟩

omit [Fintype κ] [DecidableEq κ] in
/-- "Positive" means positive semidefinite: with `Q = 0` and `Q_T = 0` the Riccati solution is
`P ≡ 0`, which is not positive definite when `ι` is nonempty. -/
theorem ric_zero_solution (A N : Matrix ι ι ℝ) (T : ℝ) :
    ric_IsSol A A N 0 0 T (fun _ => 0) ∧ ([Nonempty ι] → ¬ (0 : Matrix ι ι ℝ).PosDef) := by
  refine ⟨fun t _ => ?_, fun h => ?_⟩
  · have h0 : ric_field A A N 0 (0 : Matrix ι ι ℝ) = 0 := by simp [ric_field]
    rw [h0]
    exact hasDerivWithinAt_const t _ (ric_vec (0 : Matrix ι ι ℝ))
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 := (posDef_iff_dotProduct_mulVec.1 h).2 (x := fun _ => 1)
      (fun h0 => one_ne_zero (congrFun h0 i))
    simp at h1

end BFY.RiccatiODE

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Companion equations, the Riccati reduction of forward–backward systems, and the cost of means

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013).

* The affine companion equations of the LQ value function (BFY (6.12)–(6.14), p. 47; (8.72)–
  (8.73), p. 84, deterministic part): `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`, and
  `-ds/dt = rᵀc - ½ rᵀN r + k`, `s(T) = k_T`, have solutions on `[0, T]` for continuous data
  (`ric_companion_r_exists`, `ric_companion_s_exists`), by the backward linear existence
  theorem `ric_linear_exists_backward` (reusing `fsm_ode_exists_backward`). Together with the
  global Riccati solution this supplies every hypothesis of `ric_verification`
  (`ric_lq_solution`).
* The Riccati reduction of a linear forward–backward system (BFY (6.17)/(6.20)–(6.21), p. 48,
  and (6.34)/(6.36), pp. 50–51): if `Σ` solves `dΣ/dt + Σ A₁ + A₂ᵀ Σ - Σ N Σ + Q' = 0` and
  `dX̄/dt = (A₁ - NΣ) X̄`, then `Ȳ = Σ X̄` satisfies `dX̄/dt = A₁ X̄ - N Ȳ`,
  `-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`, `Ȳ(T) = Σ(T) X̄(T)` (`ric_reduction`, `ric_reduction_exists`). The
  symmetric case (6.36) always has a solution under (6.35) (`ric_mftc_mean_system_exists`).
* The cost of means (the mean-field use of the verification theorem, Ch. 6 §6.3): for a finite
  population with weights summing to one, the mean-tracking cost splits into the cost of the
  deviations plus the cost of the mean, `Σ wₖ (xₖ - S z)ᵀQ̄(xₖ - S z) =
  Σ wₖ (xₖ - z)ᵀQ̄(xₖ - z) + ((I - S) z)ᵀ Q̄ ((I - S) z)` (`ric_mean_cost_split`); the mean of
  linearly controlled agents follows the mean dynamics `ż = (A + Ā) z + B v̄ + c`
  (`ric_mean_dynamics`); and the LQ problem for the means with the matrices of (6.36) has value
  `½ x̄₀ᵀΣ(0)x̄₀`, a lower bound for every mean control and attained by `v̄ = -R⁻¹BᵀΣ z`
  (`ric_mean_problem`).
-/

namespace BFY.RiccatiODE

open Set Matrix MeasureTheory intervalIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- **Backward linear ODEs.** For continuous `M` and `f` on `[0, T]`, `ẏ = M(t) y + f(t)`,
`y(T) = y_T`, has a solution on `[0, T]`. -/
theorem ric_linear_exists_backward {M : ℝ → Matrix ι ι ℝ} {f : ℝ → ι → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (yT : ι → ℝ) :
    ∃ y : ℝ → ι → ℝ, y T = yT ∧
      ∀ τ ∈ Icc 0 T, HasDerivWithinAt y (M τ *ᵥ y τ + f τ) (Icc 0 T) τ := by
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 ⟨le_rfl, hT⟩)
  set K : ℝ := Fintype.card ι * Mb
  have hK : 0 ≤ K := by positivity
  have hcont : ∀ w, ContinuousOn (fun τ => M τ *ᵥ w + f τ) (Icc 0 T) := fun w =>
    (ric_continuousOn_mulVec hM continuousOn_const).add hf
  have hlip : ∀ s ∈ Icc 0 T, LipschitzWith ⟨K, hK⟩ (fun w => M s *ᵥ w + f s) := fun s hs => by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [add_sub_add_right_eq_sub, ← mulVec_sub]
    refine (ric_norm_mulVec_le _ _).trans ?_
    change _ ≤ (Fintype.card ι : ℝ) * Mb * _
    gcongr
    exact hMb _ hs
  exact BFY.FiniteStateMFG.fsm_ode_exists_backward hT hcont hlip yT

omit [Fintype ι] in
/-- Continuity of the transpose (entrywise). -/
theorem ric_continuousOn_transpose {M : ℝ → Matrix ι ι ℝ} {S : Set ℝ}
    (hM : ContinuousOn (fun τ => ric_vec (M τ)) S) :
    ContinuousOn (fun τ => ric_vec (M τ)ᵀ) S :=
  continuousOn_pi.2 fun p => continuousOn_pi.1 hM p.swap

/-- BFY, (6.12)–(6.13), p. 47, and (8.72), p. 84, deterministic part [level (a)]: **the companion
equation for `r`**. Given a solution `P` of the Riccati equation on `[0, T]` and continuous `c`,
`q`, the linear equation `-dr/dt = (A - N P)ᵀ r + P c + q`, `r(T) = q_T`, has a solution on `[0,
T]`. -/
theorem ric_companion_r_exists {A Q : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    {T : ℝ} (hT : 0 ≤ T) {P : ℝ → Matrix ι ι ℝ} (hP : ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P)
    {c q : ℝ → ι → ℝ} (hc : ContinuousOn c (Icc 0 T)) (hq : ContinuousOn q (Icc 0 T))
    (qT : ι → ℝ) :
    ∃ r : ℝ → ι → ℝ, r T = qT ∧ ∀ τ ∈ Icc 0 T, HasDerivWithinAt r
      (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc 0 T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (-(A - B * R⁻¹ * Bᵀ * P τ)ᵀ)) (Icc 0 T) := by
    simp only [ric_vec_neg]
    refine (ric_continuousOn_transpose (M := fun τ => A - B * R⁻¹ * Bᵀ * P τ) ?_).neg
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hP.continuousOn)
  have hf : ContinuousOn (fun τ => -(P τ *ᵥ c τ + q τ)) (Icc 0 T) :=
    ((ric_continuousOn_mulVec hP.continuousOn hc).add hq).neg
  obtain ⟨r, hrT, hr⟩ := ric_linear_exists_backward hT hM hf qT
  refine ⟨r, hrT, fun τ hτ => (hr τ hτ).congr_deriv ?_⟩
  rw [neg_mulVec]
  abel

omit [Fintype ι] in
/-- BFY, (6.14), p. 47, and (8.73), p. 84, deterministic part [level (a)]: **the companion equation
for `s`**. For continuous `g` on `[0, T]`, `-ds/dt = g`, `s(T) = k_T` has a solution on `[0, T]`. -/
theorem ric_companion_s_exists {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hg : ContinuousOn g (Icc 0 T))
    (kT : ℝ) :
    ∃ s : ℝ → ℝ, s T = kT ∧ ∀ τ ∈ Icc 0 T, HasDerivWithinAt s (-g τ) (Icc 0 T) τ := by
  obtain ⟨y, hyT, hy⟩ := ric_linear_exists_backward (ι := Unit) (M := fun _ => 0)
    (f := fun τ _ => -g τ) hT continuousOn_const (continuousOn_pi.2 fun _ => hg.neg) fun _ => kT
  refine ⟨fun τ => y τ (), congrFun hyT (), fun τ hτ => ?_⟩
  have h := hasDerivWithinAt_pi.1 (hy τ hτ) ()
  simpa using h

/-- **All hypotheses of the verification theorem are satisfiable.** For `Q, Q_T ⪰ 0`, `R ≻ 0`
and continuous `c`, `q`, `k`, there are `P`, `r`, `s` on `[0, T]` solving the Riccati and
companion equations with the terminal data `Q_T`, `q_T`, `k_T`. -/
theorem ric_lq_solution {A Q QT : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (hQ : Q.PosSemidef) (hQT : QT.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T)
    {c q : ℝ → ι → ℝ} {k : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 T))
    (hq : ContinuousOn q (Icc 0 T)) (hk : ContinuousOn k (Icc 0 T)) (qT : ι → ℝ) (kT : ℝ) :
    ∃ P : ℝ → Matrix ι ι ℝ, ∃ r : ℝ → ι → ℝ, ∃ s : ℝ → ℝ,
      P T = QT ∧ ric_IsSol A A (B * R⁻¹ * Bᵀ) Q 0 T P ∧ r T = qT ∧
      (∀ τ ∈ Icc 0 T, HasDerivWithinAt r
        (-((A - B * R⁻¹ * Bᵀ * P τ)ᵀ *ᵥ r τ + P τ *ᵥ c τ + q τ)) (Icc 0 T) τ) ∧ s T = kT ∧
      ∀ τ ∈ Icc 0 T, HasDerivWithinAt s
        (-(r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ)) + k τ)) (Icc 0 T) τ := by
  obtain ⟨P, hPT, hP⟩ := ric_global_exists (A := A) (B := B) hQ hQT hR hT
  obtain ⟨r, hrT, hr⟩ := ric_companion_r_exists hT hP hc hq qT
  have hrc : ContinuousOn r (Icc 0 T) := fun τ hτ => (hr τ hτ).continuousWithinAt
  have hg : ContinuousOn (fun τ => r τ ⬝ᵥ c τ - (1 / 2 : ℝ) * (r τ ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ r τ))
      + k τ) (Icc 0 T) :=
    ((ric_continuousOn_dot hrc hc).sub (continuousOn_const.mul
      (ric_continuousOn_dot hrc (ric_continuousOn_const_mulVec _ hrc)))).add hk
  obtain ⟨s, hsT, hs⟩ := ric_companion_s_exists hT hg kT
  exact ⟨P, r, s, hPT, hP, hrT, hr, hsT, hs⟩

omit [Fintype κ] [DecidableEq κ] in
/-- BFY, (6.20)–(6.22), p. 48, and (6.36), p. 51 [level (a)]: **Riccati reduction of a linear
forward–backward system**. If `Σ` solves `dΣ/dt + Σ A₁ + A₂ᵀ Σ - Σ N Σ + Q' = 0` on `[s, T]` and
`dX̄/dt = (A₁ - N Σ) X̄`, then `Ȳ = Σ X̄` satisfies `dX̄/dt = A₁ X̄ - N Ȳ` and
`-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`. -/
theorem ric_reduction {A₁ A₂ N Q' : Matrix ι ι ℝ} {s T : ℝ} {Sig : ℝ → Matrix ι ι ℝ}
    (hSig : ric_IsSol A₁ A₂ N Q' s T Sig) {X : ℝ → ι → ℝ}
    (hX : ∀ τ ∈ Icc s T, HasDerivWithinAt X ((A₁ - N * Sig τ) *ᵥ X τ) (Icc s T) τ) :
    ∀ τ ∈ Icc s T,
      HasDerivWithinAt X (A₁ *ᵥ X τ - N *ᵥ (Sig τ *ᵥ X τ)) (Icc s T) τ ∧
      HasDerivWithinAt (fun t => Sig t *ᵥ X t) (-(A₂ᵀ *ᵥ (Sig τ *ᵥ X τ) + Q' *ᵥ X τ))
        (Icc s T) τ := by
  intro τ hτ
  refine ⟨(hX τ hτ).congr_deriv (by rw [sub_mulVec, mulVec_mulVec]), ?_⟩
  refine (ric_hasDerivWithinAt_mulVec (hSig τ hτ) (hX τ hτ)).congr_deriv ?_
  have key : ric_field A₁ A₂ N Q' (Sig τ) + Sig τ * (A₁ - N * Sig τ) = -(A₂ᵀ * Sig τ + Q') := by
    unfold ric_field
    noncomm_ring
  rw [mulVec_mulVec, ← add_mulVec, key, neg_mulVec, add_mulVec, mulVec_mulVec]

omit [Fintype κ] [DecidableEq κ] in
/-- **The reduced forward–backward system has a solution** whenever the Riccati equation has
one on `[0, T]`: for every `x̄₀` there are `X̄`, `Ȳ = Σ X̄` with `X̄(0) = x̄₀`,
`dX̄/dt = A₁ X̄ - N Ȳ`, `-dȲ/dt = A₂ᵀ Ȳ + Q' X̄`, `Ȳ(T) = Σ(T) X̄(T)`. -/
theorem ric_reduction_exists {A₁ A₂ N Q' : Matrix ι ι ℝ} {T : ℝ} (hT : 0 ≤ T)
    {Sig : ℝ → Matrix ι ι ℝ} (hSig : ric_IsSol A₁ A₂ N Q' 0 T Sig) (x₀ : ι → ℝ) :
    ∃ X Y : ℝ → ι → ℝ, X 0 = x₀ ∧ Y T = Sig T *ᵥ X T ∧ ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt X (A₁ *ᵥ X τ - N *ᵥ Y τ) (Icc 0 T) τ ∧
      HasDerivWithinAt Y (-(A₂ᵀ *ᵥ Y τ + Q' *ᵥ X τ)) (Icc 0 T) τ := by
  have hM : ContinuousOn (fun τ => ric_vec (A₁ - N * Sig τ)) (Icc 0 T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hSig.continuousOn)
  obtain ⟨X, hX0, hX⟩ := ric_linear_exists (f := fun _ => 0) hT hM continuousOn_const x₀
  have hX' : ∀ τ ∈ Icc 0 T, HasDerivWithinAt X ((A₁ - N * Sig τ) *ᵥ X τ) (Icc 0 T) τ :=
    fun τ hτ => by simpa using hX τ hτ
  exact ⟨X, fun t => Sig t *ᵥ X t, hX0, rfl, fun τ hτ => ric_reduction hSig hX' τ hτ⟩

/-- BFY, (6.34)–(6.36), pp. 50–51 [level (a)]: under (6.35) and `R ≻ 0` the mean system of the
mean field type control problem, `dX̄/dt = (A + Ā) X̄ - B R⁻¹ Bᵀ Ȳ`, `X̄(0) = x̄₀`,
`-dȲ/dt = (A + Ā)ᵀ Ȳ + (Q + (I - S)ᵀQ̄(I - S)) X̄`, `Ȳ(T) = (Q_T + (I - S_T)ᵀQ̄_T(I - S_T)) X̄(T)`,
always has a solution, with `Ȳ = Σ X̄`. -/
theorem ric_mftc_mean_system_exists [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ι → ℝ) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, ∃ X Y : ℝ → ι → ℝ, X 0 = x₀ ∧
      Y T = (QT + (1 - ST)ᵀ * QbarT * (1 - ST)) *ᵥ X T ∧ (∀ t, Y t = Sig t *ᵥ X t) ∧
      ∀ τ ∈ Icc 0 T,
        HasDerivWithinAt X ((A + Abar) *ᵥ X τ - (B * R⁻¹ * Bᵀ) *ᵥ Y τ) (Icc 0 T) τ ∧
        HasDerivWithinAt Y (-((A + Abar)ᵀ *ᵥ Y τ + (Q + (1 - S)ᵀ * Qbar * (1 - S)) *ᵥ X τ))
          (Icc 0 T) τ := by
  obtain ⟨Sig, hSigT, hSig, -, -⟩ := ric_eq_6_36 (A := A) (Abar := Abar) (B := B) h635 h635T hR hT
  have hM : ContinuousOn (fun τ => ric_vec ((A + Abar) - B * R⁻¹ * Bᵀ * Sig τ)) (Icc 0 T) := by
    simp only [ric_vec_sub]
    exact continuousOn_const.sub (ric_continuousOn_const_mul _ hSig.continuousOn)
  obtain ⟨X, hX0, hX⟩ := ric_linear_exists (f := fun _ => 0) hT hM continuousOn_const x₀
  have hX' : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt X (((A + Abar) - B * R⁻¹ * Bᵀ * Sig τ) *ᵥ X τ) (Icc 0 T) τ :=
    fun τ hτ => by simpa using hX τ hτ
  refine ⟨Sig, X, fun t => Sig t *ᵥ X t, hX0, by simp only [hSigT], fun _ => rfl,
    fun τ hτ => ric_reduction hSig hX' τ hτ⟩

/-- BFY, §6.3, (6.25)–(6.36), pp. 49–51 [level (a)]: **the cost of means**. For a finite population
with weights `w` summing to one and mean `z = Σ wₖ xₖ`, the mean-tracking cost splits into the cost
of the deviations and the cost of the mean: `Σ wₖ (xₖ - S z)ᵀQ̄(xₖ - S z) = Σ wₖ (xₖ - z)ᵀQ̄(xₖ - z)
+ ((I-S)z)ᵀQ̄((I-S)z)` (written with `z - S z`). -/
theorem ric_mean_cost_split {Ω : Type*} [Fintype Ω] {Qbar S : Matrix ι ι ℝ} (hQ : Qbarᵀ = Qbar)
    (w : Ω → ℝ) (hw : ∑ k, w k = 1) (x : Ω → ι → ℝ) :
    ∑ k, w k * ((x k - S *ᵥ (∑ l, w l • x l)) ⬝ᵥ (Qbar *ᵥ (x k - S *ᵥ (∑ l, w l • x l)))) =
      ∑ k, w k * ((x k - ∑ l, w l • x l) ⬝ᵥ (Qbar *ᵥ (x k - ∑ l, w l • x l))) +
        ((∑ l, w l • x l) - S *ᵥ (∑ l, w l • x l)) ⬝ᵥ
          (Qbar *ᵥ ((∑ l, w l • x l) - S *ᵥ (∑ l, w l • x l))) := by
  set z := ∑ l, w l • x l with hz
  set e := z - S *ᵥ z with he
  have hsplit : ∀ k, x k - S *ᵥ z = (x k - z) + e := fun k => by rw [he]; abel
  have hcross : ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) = 0 := by
    have h1 : ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) = (∑ k, w k • (x k - z)) ⬝ᵥ (Qbar *ᵥ e) := by
      rw [sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul]
    have h2 : ∑ k, w k • (x k - z) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, ← hz,
        sub_self]
    rw [h1, h2, zero_dotProduct]
  have hexp : ∀ k, ((x k - z) + e) ⬝ᵥ (Qbar *ᵥ ((x k - z) + e)) =
      (x k - z) ⬝ᵥ (Qbar *ᵥ (x k - z)) + 2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) + e ⬝ᵥ (Qbar *ᵥ e) :=
    fun k => by
      rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        ric_dot_mulVec_symm hQ e (x k - z), dotProduct_comm (Qbar *ᵥ e)]
      ring
  simp only [hsplit, hexp, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw, one_mul]
  have h3 : ∑ k, w k * (2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e))) = 0 := by
    have h4 : ∑ k, w k * (2 * ((x k - z) ⬝ᵥ (Qbar *ᵥ e))) =
        2 * ∑ k, w k * ((x k - z) ⬝ᵥ (Qbar *ᵥ e)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h4, hcross, mul_zero]
  rw [h3, add_zero]

omit [DecidableEq κ] in
/-- BFY, (6.7), p. 46, for a finite population [level (a)]: **the mean follows the mean
dynamics.** If each agent `k` of a finite population with
weights summing to one follows `ẏₖ = A yₖ + Ā z + B vₖ + c` with `z = Σ wₗ yₗ` the mean, then
`ż = (A + Ā) z + B v̄ + c`, `v̄ = Σ wₗ vₗ`. -/
theorem ric_mean_dynamics {Ω : Type*} [Fintype Ω] {A Abar : Matrix ι ι ℝ} {B : Matrix ι κ ℝ}
    (w : Ω → ℝ) (hw : ∑ k, w k = 1) {y : Ω → ℝ → ι → ℝ} {v : Ω → ℝ → κ → ℝ} {c : ℝ → ι → ℝ}
    {S : Set ℝ} {t : ℝ}
    (hy : ∀ k, HasDerivWithinAt (y k) (A *ᵥ y k t + Abar *ᵥ (∑ l, w l • y l t) + B *ᵥ v k t
      + c t) S t) :
    HasDerivWithinAt (fun τ => ∑ l, w l • y l τ)
      ((A + Abar) *ᵥ (∑ l, w l • y l t) + B *ᵥ (∑ l, w l • v l t) + c t) S t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ => (hy k).const_smul (w k)
  refine h.congr_deriv ?_
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul, add_mulVec,
    mulVec_sum, mulVec_smul]

/-- BFY, §6.3, (6.34)–(6.36), pp. 50–51 [level (a)]: **the LQ problem of the means** (through the
cost of means `ric_mean_cost_split`). Under (6.35) and `R ≻ 0`, let `Σ` solve (6.36). For the mean
dynamics `ż = (A + Ā) z + B v̄`, `z(0) = x̄₀`, and the cost of means with `Q + (I - S)ᵀQ̄(I - S)`,
`Q_T + (I - S_T)ᵀQ̄_T(I - S_T)`, every continuous mean control costs at least `½ x̄₀ᵀΣ(0)x̄₀`, and
the feedback `v̄ = -R⁻¹BᵀΣ z` attains it. -/
theorem ric_mean_problem [DecidableEq ι] {A Abar Q Qbar S QT QbarT ST : Matrix ι ι ℝ}
    {B : Matrix ι κ ℝ} {R : Matrix κ κ ℝ}
    (h635 : (Q + (1 - S)ᵀ * Qbar * (1 - S)).PosSemidef)
    (h635T : (QT + (1 - ST)ᵀ * QbarT * (1 - ST)).PosSemidef) (hR : R.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : ι → ℝ) :
    ∃ Sig : ℝ → Matrix ι ι ℝ, Sig T = QT + (1 - ST)ᵀ * QbarT * (1 - ST) ∧
      ric_IsSol (A + Abar) (A + Abar) (B * R⁻¹ * Bᵀ) (Q + (1 - S)ᵀ * Qbar * (1 - S)) 0 T Sig ∧
      (∀ (z : ℝ → ι → ℝ) (vbar : ℝ → κ → ℝ), z 0 = x₀ →
        (∀ τ ∈ Icc 0 T, HasDerivWithinAt z
          ((A + Abar) *ᵥ z τ + B *ᵥ vbar τ + (fun _ => (0 : ι → ℝ)) τ) (Icc 0 T) τ) →
        ContinuousOn vbar (Icc 0 T) →
        (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Sig 0 *ᵥ x₀)) ≤
          ric_cost (Q + (1 - S)ᵀ * Qbar * (1 - S)) R (QT + (1 - ST)ᵀ * QbarT * (1 - ST))
            (fun _ => 0) (fun _ => 0) 0 0 0 T z vbar) ∧
      ∃ (z : ℝ → ι → ℝ) (vbar : ℝ → κ → ℝ), z 0 = x₀ ∧
        (∀ τ ∈ Icc 0 T, HasDerivWithinAt z
          ((A + Abar) *ᵥ z τ + B *ᵥ vbar τ + (fun _ => (0 : ι → ℝ)) τ) (Icc 0 T) τ) ∧
        ContinuousOn vbar (Icc 0 T) ∧
        ric_cost (Q + (1 - S)ᵀ * Qbar * (1 - S)) R (QT + (1 - ST)ᵀ * QbarT * (1 - ST))
          (fun _ => 0) (fun _ => 0) 0 0 0 T z vbar = (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Sig 0 *ᵥ x₀)) := by
  obtain ⟨Sig, hSigT, hSig, -, -⟩ := ric_eq_6_36 (A := A) (Abar := Abar) (B := B) h635 h635T hR hT
  have hQs := ric_transpose_of_isHermitian h635.isHermitian
  have hQTs := ric_transpose_of_isHermitian h635T.isHermitian
  have hRs := ric_transpose_of_isHermitian hR.isHermitian
  obtain ⟨hr, hs⟩ := ric_companion_zero (A := A + Abar) (B := B) (R := R) (P := Sig) (t₀ := 0)
    (T := T)
  refine ⟨Sig, hSigT, hSig, fun z vbar hz0 hz hv => ?_, ?_⟩
  · have h := ric_value_le_cost hQs hQTs hR hT hSig hSigT hr rfl hs rfl hz hv continuousOn_const
      continuousOn_const
    rw [hz0] at h
    simpa only [dotProduct_zero, add_zero] using h
  · obtain ⟨z, vbar, hz0, hz, hv, hcost⟩ := ric_value_attained hQs hQTs hRs (ric_isUnit_det hR)
      hT hSig hSigT hr rfl hs rfl continuousOn_const continuousOn_const continuousOn_const x₀
    refine ⟨z, vbar, hz0, hz, hv, ?_⟩
    simpa only [dotProduct_zero, add_zero] using hcost

/-- BFY, (6.32), p. 50 [level (a)], corrected: with the drift coefficient of `EX` taken as
`-(Q̄S + SᵀQ̄(I - S))` (the book prints `-(Q̄S - SᵀQ̄(I - S))`), taking expectations gives the
coefficient `Q + (I - S)ᵀQ̄(I - S)` of (6.34)–(6.36): `Q + Q̄ - (Q̄S + SᵀQ̄(I - S)) =
Q + (I - S)ᵀQ̄(I - S)`. The printed sign is refuted by `ric_eq_6_32_printed`. -/
theorem ric_eq_6_32_coeff [DecidableEq ι] (Q Qbar S : Matrix ι ι ℝ) :
    Q + Qbar - (Qbar * S + Sᵀ * Qbar * (1 - S)) = Q + (1 - S)ᵀ * Qbar * (1 - S) := by
  rw [transpose_sub, transpose_one]
  noncomm_ring

end BFY.RiccatiODE

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Scalar Riccati equations: closed forms, blow-up, and the nonsymmetric equation (6.21)

Tool project beyond the text of Bensoussan, Frehse and Yam, *Mean Field Games and Mean Field
Type Control Theory* (2013). One-dimensional instances (`1 × 1` matrices over `Unit`,
`ric_sc a`) of the matrix theory, with closed forms.

* The scalar equation: `ric_IsSol` for `1 × 1` data is the scalar ODE
  `dp/dt = -(p a₁ + a₂ p - p n p + q)` (`ric_sc_isSol_iff`, `ric_sc_entry_deriv`).
* Closed forms on `[0, T]`: `p(t) = λ tanh(λ(T - t))` solves `dp/dt = p² - λ²`, `p(T) = 0`
  (`ric_scalar_tanh`); `p(t) = coth(T - t + c)`, `c > 0`, solves `dp/dt = p² - 1`,
  `p(T) = coth c` (`ric_scalar_coth`); `p(t) = 1/(d + T - t)`, `d > 0`, solves `dp/dt = p²`,
  `p(T) = 1/d` (`ric_scalar_rational`). The first is the global solution of
  `ric_exists_unique` for `A = 0`, `B = R = 1`, `Q = λ²`, `Q_T = 0` (`ric_scalar_tanh_unique`).
* Blow-up: `dp/dt = p²`, `p(T) = -1` has the solution `1/(T - 1 - t)` on every `[s, T]` with
  `s > T - 1` (`ric_scalar_blowup_local`), unbounded as `t ↓ T - 1`, and no solution on `[0, T]`
  when `T ≥ 1` (`ric_scalar_no_solution`): the sign conditions of the global theorem cannot be
  dropped (`ric_indefinite_blowup`: `Q = 0`, `Q_T = -1`).
* The nonsymmetric Riccati equation (6.21) of the mean field game: for the scalar data
  `A = Ā = 0`, `B = R = 1`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`, `Q̄_T = 1`, `S_T = 2` (all costs
  convex, (6.35) holds), (6.21) has a solution on `[0, T]` iff `T < 1` (`ric_eq_6_21_iff`),
  while the symmetric (6.36) has the solution `1/(1 + T - t)` for every `T`
  (`ric_eq_6_36_instance`): "the mean field type control problem has solutions more generally
  than the mean field game problem" (p. 51).
* Correction to p. 48, "the existence of a solution of (6.17) is equivalent to finding a
  solution of (6.21)": for the same data and `T = 2`, (6.17) has a solution for every initial
  mean `x̄₀` (`ric_eq_6_17_solvable`), while (6.21) has none on `[0, 2]`.
-/

namespace BFY.RiccatiODE

open Set Matrix

/-- The `1 × 1` matrix with entry `a`. -/
def ric_sc (a : ℝ) : Matrix Unit Unit ℝ := Matrix.of fun _ _ => a

/-- Sum of `1 × 1` matrices. -/
theorem ric_sc_add (a b : ℝ) : ric_sc a + ric_sc b = ric_sc (a + b) := by
  ext
  simp [ric_sc]

/-- Difference of `1 × 1` matrices. -/
theorem ric_sc_sub (a b : ℝ) : ric_sc a - ric_sc b = ric_sc (a - b) := by
  ext
  simp [ric_sc]

/-- Product of `1 × 1` matrices. -/
theorem ric_sc_mul (a b : ℝ) : ric_sc a * ric_sc b = ric_sc (a * b) := by
  ext
  simp [ric_sc, Matrix.mul_apply]

/-- Transpose of a `1 × 1` matrix. -/
theorem ric_sc_transpose (a : ℝ) : (ric_sc a)ᵀ = ric_sc a := by
  ext
  simp [ric_sc]

/-- The identity is `ric_sc 1`. -/
theorem ric_sc_one : (1 : Matrix Unit Unit ℝ) = ric_sc 1 := by
  ext
  simp [ric_sc]

/-- The inverse of `ric_sc 1` is itself. -/
theorem ric_sc_one_inv : (ric_sc 1)⁻¹ = ric_sc 1 := by
  rw [← ric_sc_one, inv_one]

/-- `ric_sc a ⪰ 0` for `a ≥ 0`. -/
theorem ric_sc_posSemidef {a : ℝ} (ha : 0 ≤ a) : (ric_sc a).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext
    simp [ric_sc]
  · simp only [star_trivial, ric_sc, dotProduct, mulVec, Finset.univ_unique,
      Finset.sum_singleton, of_apply]
    nlinarith [sq_nonneg (x ())]

/-- `ric_sc a ≻ 0` for `a > 0`. -/
theorem ric_sc_posDef {a : ℝ} (ha : 0 < a) : (ric_sc a).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext
    simp [ric_sc]
  · have hx0 : x () ≠ 0 := fun h => hx (funext fun u => by cases u; exact h)
    simp only [star_trivial, ric_sc, dotProduct, mulVec, Finset.univ_unique,
      Finset.sum_singleton, of_apply]
    have := mul_pos ha (mul_self_pos.2 hx0)
    nlinarith

/-- The Riccati field for `1 × 1` data. -/
theorem ric_field_sc (a₁ a₂ n q p : ℝ) :
    ric_field (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) (ric_sc p) =
      ric_sc (-(p * a₁ + a₂ * p - p * n * p + q)) := by
  ext
  simp [ric_field, ric_sc, Matrix.mul_apply]

/-- The entry of the Riccati field for `1 × 1` coefficients at any `1 × 1` matrix. -/
theorem ric_field_sc_apply (a₁ a₂ n q : ℝ) (P : Matrix Unit Unit ℝ) :
    ric_field (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) P () () =
      -(P () () * a₁ + a₂ * P () () - P () () * n * P () () + q) := by
  simp [ric_field, ric_sc, Matrix.mul_apply]

/-- **Scalar form of the Riccati equation.** For `1 × 1` data and `P = ric_sc ∘ p`,
`ric_IsSol` is the scalar ODE `dp/dt = -(p a₁ + a₂ p - p n p + q)`. -/
theorem ric_sc_isSol_iff (a₁ a₂ n q : ℝ) {s T : ℝ} (p : ℝ → ℝ) :
    ric_IsSol (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) s T (fun t => ric_sc (p t)) ↔
      ∀ t ∈ Icc s T,
        HasDerivWithinAt p (-(p t * a₁ + a₂ * p t - p t * n * p t + q)) (Icc s T) t := by
  constructor
  · intro h t ht
    have := ric_hasDerivWithinAt_entry (h t ht) () ()
    rwa [ric_field_sc] at this
  · intro h t ht
    rw [ric_field_sc]
    exact hasDerivWithinAt_pi.2 fun _ => h t ht

/-- The `(1,1)` entry of any `1 × 1` solution solves the scalar equation. -/
theorem ric_sc_entry_deriv {a₁ a₂ n q s T : ℝ} {P : ℝ → Matrix Unit Unit ℝ}
    (hP : ric_IsSol (ric_sc a₁) (ric_sc a₂) (ric_sc n) (ric_sc q) s T P) :
    ∀ t ∈ Icc s T, HasDerivWithinAt (fun τ => P τ () ())
      (-(P t () () * a₁ + a₂ * P t () () - P t () () * n * P t () () + q)) (Icc s T) t :=
  fun t ht => by
    have := ric_hasDerivWithinAt_entry (hP t ht) () ()
    rwa [ric_field_sc_apply] at this

/-- A `1 × 1` matrix acts on vectors by scalar multiplication. -/
theorem ric_sc_mulVec (a : ℝ) (v : Unit → ℝ) : ric_sc a *ᵥ v = a • v := by
  ext
  simp [ric_sc, mulVec, dotProduct]

/-- The derivative of `λ tanh(λ(T - t))` is `(λ tanh(λ(T - t)))² - λ²`. -/
theorem ric_scalar_tanh_deriv (lam T t : ℝ) :
    HasDerivAt (fun τ => lam * Real.tanh (lam * (T - τ)))
      ((lam * Real.tanh (lam * (T - t))) ^ 2 - lam ^ 2) t := by
  have hf : (fun τ => lam * Real.tanh (lam * (T - τ))) =
      fun τ => lam * (Real.sinh (lam * (T - τ)) / Real.cosh (lam * (T - τ))) := by
    funext τ
    rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf, Real.tanh_eq_sinh_div_cosh]
  have hu : HasDerivAt (fun τ => lam * (T - τ)) (-lam) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul lam
  have hs := (Real.hasDerivAt_sinh _).comp t hu
  have hc := (Real.hasDerivAt_cosh _).comp t hu
  have hq := (hs.div hc (Real.cosh_pos _).ne').const_mul lam
  refine hq.congr_deriv ?_
  have hcp := (Real.cosh_pos (lam * (T - t))).ne'
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The `tanh` closed form.** `p(t) = λ tanh(λ(T - t))` solves `dp/dt = p² - λ²`, `p(T) = 0`,
on `[0, T]`: the Riccati equation with `A = 0`, `N = 1`, `Q = λ²`, `Q_T = 0`. -/
theorem ric_scalar_tanh (lam T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc (lam ^ 2)) 0 T
      (fun t => ric_sc (lam * Real.tanh (lam * (T - t)))) ∧
    ric_sc (lam * Real.tanh (lam * (T - T))) = ric_sc 0 := by
  refine ⟨(ric_sc_isSol_iff 0 0 1 (lam ^ 2) _).2 fun t _ =>
    (ric_scalar_tanh_deriv lam T t).hasDerivWithinAt.congr_deriv (by ring), by simp⟩

/-- The `tanh` closed form is the global solution of `ric_exists_unique` for `A = 0`,
`B = R = 1`, `Q = λ² ⪰ 0`, `Q_T = 0`: every solution on `[0, T]` is `λ tanh(λ(T - t))`. -/
theorem ric_scalar_tanh_unique (lam : ℝ) {T : ℝ} {P : ℝ → Matrix Unit Unit ℝ}
    (hP : ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
      (ric_sc (lam ^ 2)) 0 T P) (hPT : P T = ric_sc 0) :
    ∀ t ∈ Icc 0 T, P t = ric_sc (lam * Real.tanh (lam * (T - t))) := by
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one] at hP
  obtain ⟨h, hT⟩ := ric_scalar_tanh lam T
  exact ric_unique hP h (by rw [hPT, hT])

/-- **The `coth` closed form.** For `c > 0`, `p(t) = coth(T - t + c)` solves
`dp/dt = p² - 1` (`A = 0`, `N = 1`, `Q = 1`) on `[0, T]`, with `p(T) = coth c > 1`. -/
theorem ric_scalar_coth {c : ℝ} (hc : 0 < c) (T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 1) 0 T
      (fun t => ric_sc (Real.cosh (T - t + c) / Real.sinh (T - t + c))) := by
  refine (ric_sc_isSol_iff 0 0 1 1 _).2 fun t ht => ?_
  have hpos : 0 < T - t + c := by linarith [ht.2]
  have hsp := (Real.sinh_pos_iff.2 hpos).ne'
  have hu : HasDerivAt (fun τ => T - τ + c) (-1) t := by
    simpa using ((hasDerivAt_id t).const_sub T).add_const c
  have hs := (Real.hasDerivAt_sinh _).comp t hu
  have hco := (Real.hasDerivAt_cosh _).comp t hu
  refine (hco.div hs hsp).hasDerivWithinAt.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The rational closed form.** For `d > 0`, `p(t) = 1/(d + T - t)` solves `dp/dt = p²`
(`A = 0`, `N = 1`, `Q = 0`) on `[0, T]`, with `p(T) = 1/d`. -/
theorem ric_scalar_rational {d : ℝ} (hd : 0 < d) (T : ℝ) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 0) 0 T
      (fun t => ric_sc (1 / (d + T - t))) := by
  refine (ric_sc_isSol_iff 0 0 1 0 _).2 fun t ht => ?_
  have hpos : 0 < d + T - t := by linarith [ht.2]
  have hu : HasDerivAt (fun τ => d + T - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (d + T)
  refine ((hu.inv hpos.ne').const_mul 1).hasDerivWithinAt.congr_deriv ?_
  field_simp
  ring

/-- **Local solution that blows up.** For `T - 1 < s ≤ T`, `p(t) = 1/(T - 1 - t)` solves
`dp/dt = p²`, `p(T) = -1`, on `[s, T]`. -/
theorem ric_scalar_blowup_local {s T : ℝ} (hs : T - 1 < s) :
    ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1) (ric_sc 0) s T
      (fun t => ric_sc (1 / (T - 1 - t))) ∧ ric_sc (1 / (T - 1 - T)) = ric_sc (-1) := by
  refine ⟨(ric_sc_isSol_iff 0 0 1 0 _).2 fun t ht => ?_, by norm_num⟩
  have hneg : T - 1 - t < 0 := by linarith [ht.1]
  have hu : HasDerivAt (fun τ => T - 1 - τ) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (T - 1)
  refine ((hu.inv hneg.ne).const_mul 1).hasDerivWithinAt.congr_deriv ?_
  field_simp
  ring

/-- The local solution `1/(T - 1 - t)` is unbounded as `t ↓ T - 1`. -/
theorem ric_scalar_blowup_unbounded (T : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ t ∈ Ioc (T - 1) T, M < |1 / (T - 1 - t)| := by
  have hM1 : (0 : ℝ) < 1 / (M + 1) := by positivity
  refine ⟨T - 1 + 1 / (M + 1), ⟨by linarith, ?_⟩, ?_⟩
  · have : 1 / (M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · have h : T - 1 - (T - 1 + 1 / (M + 1)) = -(1 / (M + 1)) := by ring
    rw [h, one_div_neg_eq_neg_one_div, one_div_one_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < M + 1)]
    linarith

/-- **No solution on `[0, T]` for `T ≥ 1`.** `dp/dt = p²`, `p(T) = -1` has no solution on
`[0, T]` when `T ≥ 1`. Proof: `h(t) = p(t)(T - 1 - t) - 1` satisfies `dh/dt = p h`, `h(T) = 0`,
so `h ≡ 0` by uniqueness, but `h(T - 1) = -1`. -/
theorem ric_scalar_no_solution {T : ℝ} (hT : 1 ≤ T) {p : ℝ → ℝ}
    (hp : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (p t ^ 2) (Icc 0 T) t) (hpT : p T = -1) : False := by
  set h : ℝ → ℝ := fun t => p t * (T - 1 - t) - 1 with hhdef
  have hh : ∀ t ∈ Icc 0 T, HasDerivWithinAt h (p t * h t) (Icc 0 T) t := fun t ht => by
    have hl : HasDerivWithinAt (fun τ : ℝ => T - 1 - τ) (-1) (Icc 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub (T - 1)
    refine (((hp t ht).mul hl).sub_const 1).congr_deriv ?_
    rw [hhdef]
    ring
  have hpc : ContinuousOn p (Icc 0 T) := fun t ht => (hp t ht).continuousWithinAt
  have hhc : ContinuousOn h (Icc 0 T) := fun t ht => (hh t ht).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hpc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, by linarith⟩)
  have hlip : ∀ t ∈ Ioc 0 T, LipschitzOnWith ⟨K, hK0⟩ (fun x => p t * x) univ :=
    fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have := hK t (Ioc_subset_Icc_self ht)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have heq := ODE_solution_unique_of_mem_Icc_left (v := fun t x => p t * x)
    (s := fun _ => univ) hlip hhc
    (fun t ht => (hh t (Ioc_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLE_of_mem ⟨ht.1, ht.2⟩)) (fun _ _ => trivial)
    (continuousOn_const (c := (0 : ℝ)))
    (fun t _ => (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr_deriv (mul_zero _).symm)
    (fun _ _ => trivial) (by rw [hhdef]; simp only [hpT]; ring)
  have h1 := heq (show T - 1 ∈ Icc 0 T from ⟨by linarith, by linarith⟩)
  rw [hhdef] at h1
  simp at h1

/-- **The sign conditions cannot be dropped.** With `A = 0`, `B = R = 1`, `Q = 0` but the
indefinite terminal value `Q_T = -1`, the Riccati equation has no solution on `[0, T]` for
`T ≥ 1` (while `ric_local_exists` gives one near `T`, here `1/(T - 1 - t)`). -/
theorem ric_indefinite_blowup {T : ℝ} (hT : 1 ≤ T) :
    ¬ ∃ P : ℝ → Matrix Unit Unit ℝ, P T = ric_sc (-1) ∧
      ric_IsSol (ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ) (ric_sc 0) 0 T P := by
  rintro ⟨P, hPT, hP⟩
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one] at hP
  refine ric_scalar_no_solution hT (p := fun t => P t () ()) (fun t ht => ?_) (by
    rw [hPT]
    rfl)
  refine (ric_sc_entry_deriv hP t ht).congr_deriv ?_
  ring

/-- The `N` matrix of the scalar example: `B R⁻¹ Bᵀ = 1` for `B = R = 1`. -/
theorem ric_sc_N_one : ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ = ric_sc 1 := by
  simp only [ric_sc_one_inv, ric_sc_transpose, ric_sc_mul, mul_one]

/-- The data of the scalar example in the form of (6.21): `A + Ā = 0`, `Q + Q̄(I - S) = 0`,
`Q_T + Q̄_T(I - S_T) = -1` for `A = Ā = 0`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`, `Q̄_T = 1`,
`S_T = 2`. -/
theorem ric_sc_data_6_21 :
    ric_sc 0 + ric_sc 0 = ric_sc 0 ∧ ric_sc 0 + ric_sc 0 * (1 - ric_sc 0) = ric_sc 0 ∧
      ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) = ric_sc (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [ric_sc_one, ric_sc_sub, ric_sc_mul, ric_sc_add]
    norm_num

/-- BFY, (6.21), p. 48 [level (a)]: **the nonsymmetric Riccati equation of the mean field game
can blow up.** For the scalar data `A = Ā = 0`, `B = R = 1`, `Q = Q̄ = 0`, `S = 0`, `Q_T = 0`,
`Q̄_T = 1`, `S_T = 2`, the equation `dΣ/dt + Σ(A + Ā) + AᵀΣ - Σ B R⁻¹ Bᵀ Σ + Q + Q̄(I - S) = 0`,
`Σ(T) = Q_T + Q̄_T(I - S_T)`, has a solution on `[0, T]` iff `T < 1` (it is `1/(T - 1 - t)`). -/
theorem ric_eq_6_21_iff {T : ℝ} :
    (∃ Sig : ℝ → Matrix Unit Unit ℝ, Sig T = ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) ∧
      ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
        (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) 0 T Sig) ↔ T < 1 := by
  obtain ⟨h1, h2, h3⟩ := ric_sc_data_6_21
  rw [h1, h2, h3]
  constructor
  · rintro ⟨Sig, hT, hS⟩
    by_contra hT1
    rw [not_lt] at hT1
    exact ric_indefinite_blowup hT1 ⟨Sig, hT, hS⟩
  · intro hT1
    obtain ⟨hS, hST⟩ := ric_scalar_blowup_local (s := 0) (T := T) (by linarith)
    rw [ric_sc_N_one]
    exact ⟨fun t => ric_sc (1 / (T - 1 - t)), hST, hS⟩

/-- BFY, (6.35)–(6.36), p. 51 [level (a)]: for the same scalar data as `ric_eq_6_21_iff` (all
cost matrices `⪰ 0`, `R ≻ 0`), condition (6.35) holds and the symmetric Riccati equation (6.36)
has the solution `Σ(t) = 1/(1 + T - t)` on `[0, T]` for every `T ≥ 0`. -/
theorem ric_eq_6_36_instance (T : ℝ) :
    (ric_sc 0).PosSemidef ∧ (ric_sc 1).PosSemidef ∧ (ric_sc 1).PosDef ∧
    (ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0)).PosSemidef ∧
    (ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2)).PosSemidef ∧
    ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0 + ric_sc 0)
      (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
      (ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0)) 0 T
      (fun t => ric_sc (1 / (1 + T - t))) ∧
    ric_sc (1 / (1 + T - T)) = ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) := by
  have e1 : ric_sc 0 + (1 - ric_sc 0)ᵀ * ric_sc 0 * (1 - ric_sc 0) = ric_sc 0 := by
    rw [ric_sc_one]
    simp only [ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
    norm_num
  have e2 : ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) = ric_sc 1 := by
    rw [ric_sc_one]
    simp only [ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
    norm_num
  rw [e1, e2, ric_sc_N_one, ric_sc_data_6_21.1]
  refine ⟨ric_sc_posSemidef le_rfl, ric_sc_posSemidef zero_le_one, ric_sc_posDef one_pos,
    ric_sc_posSemidef le_rfl, ric_sc_posSemidef zero_le_one, ric_scalar_rational one_pos T,
    by norm_num⟩

/-- BFY, p. 48, after (6.22) [level (a)]: **correction** ("the existence of a solution of (6.17) is
equivalent to finding a solution of (6.21)"). For the scalar data of `ric_eq_6_21_iff` and `T = 2`,
the mean system (6.17), `dX̄/dt = (A + Ā)X̄ - B R⁻¹ BᵀȲ`, `X̄(0) = x̄₀`, `-dȲ/dt = AᵀȲ + (Q + Q̄(I -
S))X̄`, `Ȳ(T) = (Q_T + Q̄_T(I - S_T))X̄(T)`, has a solution for every `x̄₀` (namely `X̄(t) = (1 -
t)x̄₀`, `Ȳ ≡ x̄₀`), although (6.21) has no solution on `[0, 2]`. -/
theorem ric_eq_6_17_solvable :
    (∀ x₀ : Unit → ℝ, ∃ X Y : ℝ → Unit → ℝ, X 0 = x₀ ∧
      Y 2 = (ric_sc 0 + ric_sc 1 * (1 - ric_sc 2)) *ᵥ X 2 ∧ ∀ τ ∈ Icc (0 : ℝ) 2,
        HasDerivWithinAt X ((ric_sc 0 + ric_sc 0) *ᵥ X τ
          - (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ) *ᵥ Y τ) (Icc 0 2) τ ∧
        HasDerivWithinAt Y (-((ric_sc 0)ᵀ *ᵥ Y τ
          + (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) *ᵥ X τ)) (Icc 0 2) τ) ∧
    ¬ ∃ Sig : ℝ → Matrix Unit Unit ℝ, Sig 2 = ric_sc 0 + ric_sc 1 * (1 - ric_sc 2) ∧
      ric_IsSol (ric_sc 0 + ric_sc 0) (ric_sc 0) (ric_sc 1 * (ric_sc 1)⁻¹ * (ric_sc 1)ᵀ)
        (ric_sc 0 + ric_sc 0 * (1 - ric_sc 0)) 0 2 Sig := by
  refine ⟨fun x₀ => ?_, fun h => by have := ric_eq_6_21_iff.1 h; norm_num at this⟩
  obtain ⟨h1, h2, h3⟩ := ric_sc_data_6_21
  rw [h1, h2, h3, ric_sc_N_one, ric_sc_transpose]
  refine ⟨fun t => (1 - t) • x₀, fun _ => x₀, by simp, ?_, fun τ _ => ⟨?_, ?_⟩⟩
  · rw [ric_sc_mulVec]
    ext
    simp
    ring
  · refine (((hasDerivAt_id τ).const_sub 1).smul_const x₀).hasDerivWithinAt.congr_deriv ?_
    rw [ric_sc_mulVec, ric_sc_mulVec]
    ext
    simp
  · refine (hasDerivWithinAt_const τ _ x₀).congr_deriv ?_
    rw [ric_sc_mulVec, ric_sc_mulVec]
    simp

/-- BFY, (6.32), p. 50 [level (a)]: **the printed sign is wrong.** For `Q = 0`, `Q̄ = 1`, `S = 2`
the printed coefficient `Q + Q̄ - (Q̄S - SᵀQ̄(I - S)) = -3` differs from the coefficient
`Q + (I - S)ᵀQ̄(I - S) = 1` of (6.34); the corrected sign gives it (`ric_eq_6_32_coeff`). -/
theorem ric_eq_6_32_printed :
    ric_sc 0 + ric_sc 1 - (ric_sc 1 * ric_sc 2 - (ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2)) ≠
      ric_sc 0 + (1 - ric_sc 2)ᵀ * ric_sc 1 * (1 - ric_sc 2) := by
  simp only [ric_sc_one, ric_sc_sub, ric_sc_transpose, ric_sc_mul, ric_sc_add]
  intro h
  have := congrFun (congrFun h ()) ()
  simp only [ric_sc, of_apply] at this
  norm_num at this

end BFY.RiccatiODE

set_option linter.style.longLine false
#print axioms BFY.RiccatiODE.ric_vec
#print axioms BFY.RiccatiODE.ric_field
#print axioms BFY.RiccatiODE.ric_vfield
#print axioms BFY.RiccatiODE.ric_IsSol
#print axioms BFY.RiccatiODE.ric_vec_injective
#print axioms BFY.RiccatiODE.ric_vec_add
#print axioms BFY.RiccatiODE.ric_vec_sub
#print axioms BFY.RiccatiODE.ric_vec_neg
#print axioms BFY.RiccatiODE.ric_abs_entry_le
#print axioms BFY.RiccatiODE.ric_norm_mul_le
#print axioms BFY.RiccatiODE.ric_norm_mulVec_le
#print axioms BFY.RiccatiODE.ric_abs_dot_le
#print axioms BFY.RiccatiODE.ric_lip
#print axioms BFY.RiccatiODE.ric_lip_nonneg
#print axioms BFY.RiccatiODE.ric_field_sub
#print axioms BFY.RiccatiODE.ric_field_lipschitz
#print axioms BFY.RiccatiODE.ric_vfield_vec
#print axioms BFY.RiccatiODE.ric_vfield_lipschitzOnWith
#print axioms BFY.RiccatiODE.ric_vfield_clamp_lipschitz
#print axioms BFY.RiccatiODE.ric_hasDerivWithinAt_entry
#print axioms BFY.RiccatiODE.ric_hasDerivWithinAt_mulVec
#print axioms BFY.RiccatiODE.ric_hasDerivWithinAt_const_mulVec
#print axioms BFY.RiccatiODE.ric_hasDerivWithinAt_dot
#print axioms BFY.RiccatiODE.ric_continuousOn_mulVec
#print axioms BFY.RiccatiODE.ric_continuousOn_dot
#print axioms BFY.RiccatiODE.ric_IsSol.continuousOn
#print axioms BFY.RiccatiODE.ric_IsSol.mono
#print axioms BFY.RiccatiODE.ric_unique
#print axioms BFY.RiccatiODE.ric_field_transpose
#print axioms BFY.RiccatiODE.ric_symm
#print axioms BFY.RiccatiODE.ric_linear_exists
#print axioms BFY.RiccatiODE.ric_local_exists
#print axioms BFY.RiccatiODE.ric_dot_mulVec_symm
#print axioms BFY.RiccatiODE.ric_dot_mulVec_rect
#print axioms BFY.RiccatiODE.ric_dot_transpose
#print axioms BFY.RiccatiODE.ric_square
#print axioms BFY.RiccatiODE.ric_continuousOn_const_mulVec
#print axioms BFY.RiccatiODE.ric_continuousOn_const_mul
#print axioms BFY.RiccatiODE.ric_cost
#print axioms BFY.RiccatiODE.ric_N_symm
#print axioms BFY.RiccatiODE.ric_verification
#print axioms BFY.RiccatiODE.ric_transpose_of_isHermitian
#print axioms BFY.RiccatiODE.ric_isUnit_det
#print axioms BFY.RiccatiODE.ric_value_le_cost
#print axioms BFY.RiccatiODE.ric_cost_feedback
#print axioms BFY.RiccatiODE.ric_closedLoop_exists
#print axioms BFY.RiccatiODE.ric_value_attained
#print axioms BFY.RiccatiODE.ric_companion_zero
#print axioms BFY.RiccatiODE.ric_posSemidef
#print axioms BFY.RiccatiODE.ric_quad_single
#print axioms BFY.RiccatiODE.ric_norm_single_add_le
#print axioms BFY.RiccatiODE.ric_entry_bound
#print axioms BFY.RiccatiODE.ric_bound
#print axioms BFY.RiccatiODE.ric_bound_nonneg
#print axioms BFY.RiccatiODE.ric_abs_quad_le
#print axioms BFY.RiccatiODE.ric_norm_QT_le
#print axioms BFY.RiccatiODE.ric_zero_control_norm
#print axioms BFY.RiccatiODE.ric_apriori
#print axioms BFY.RiccatiODE.ric_global_exists
#print axioms BFY.RiccatiODE.ric_exists_unique
#print axioms BFY.RiccatiODE.ric_eq_6_9
#print axioms BFY.RiccatiODE.ric_eq_6_36
#print axioms BFY.RiccatiODE.ric_eq_8_71
#print axioms BFY.RiccatiODE.ric_zero_solution
#print axioms BFY.RiccatiODE.ric_linear_exists_backward
#print axioms BFY.RiccatiODE.ric_continuousOn_transpose
#print axioms BFY.RiccatiODE.ric_companion_r_exists
#print axioms BFY.RiccatiODE.ric_companion_s_exists
#print axioms BFY.RiccatiODE.ric_lq_solution
#print axioms BFY.RiccatiODE.ric_reduction
#print axioms BFY.RiccatiODE.ric_reduction_exists
#print axioms BFY.RiccatiODE.ric_mftc_mean_system_exists
#print axioms BFY.RiccatiODE.ric_mean_cost_split
#print axioms BFY.RiccatiODE.ric_mean_dynamics
#print axioms BFY.RiccatiODE.ric_mean_problem
#print axioms BFY.RiccatiODE.ric_eq_6_32_coeff
#print axioms BFY.RiccatiODE.ric_sc
#print axioms BFY.RiccatiODE.ric_sc_add
#print axioms BFY.RiccatiODE.ric_sc_sub
#print axioms BFY.RiccatiODE.ric_sc_mul
#print axioms BFY.RiccatiODE.ric_sc_transpose
#print axioms BFY.RiccatiODE.ric_sc_one
#print axioms BFY.RiccatiODE.ric_sc_one_inv
#print axioms BFY.RiccatiODE.ric_sc_posSemidef
#print axioms BFY.RiccatiODE.ric_sc_posDef
#print axioms BFY.RiccatiODE.ric_field_sc
#print axioms BFY.RiccatiODE.ric_field_sc_apply
#print axioms BFY.RiccatiODE.ric_sc_isSol_iff
#print axioms BFY.RiccatiODE.ric_sc_entry_deriv
#print axioms BFY.RiccatiODE.ric_sc_mulVec
#print axioms BFY.RiccatiODE.ric_scalar_tanh_deriv
#print axioms BFY.RiccatiODE.ric_scalar_tanh
#print axioms BFY.RiccatiODE.ric_scalar_tanh_unique
#print axioms BFY.RiccatiODE.ric_scalar_coth
#print axioms BFY.RiccatiODE.ric_scalar_rational
#print axioms BFY.RiccatiODE.ric_scalar_blowup_local
#print axioms BFY.RiccatiODE.ric_scalar_blowup_unbounded
#print axioms BFY.RiccatiODE.ric_scalar_no_solution
#print axioms BFY.RiccatiODE.ric_indefinite_blowup
#print axioms BFY.RiccatiODE.ric_sc_N_one
#print axioms BFY.RiccatiODE.ric_sc_data_6_21
#print axioms BFY.RiccatiODE.ric_eq_6_21_iff
#print axioms BFY.RiccatiODE.ric_eq_6_36_instance
#print axioms BFY.RiccatiODE.ric_eq_6_17_solvable
#print axioms BFY.RiccatiODE.ric_eq_6_32_printed
