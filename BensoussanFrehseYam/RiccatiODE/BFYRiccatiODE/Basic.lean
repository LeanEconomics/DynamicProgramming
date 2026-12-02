/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Matrix.Mul
import BFYFiniteStateMFG.ODE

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
