/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BlackwellOptimality.Discount
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Policy values are rational in the discount factor

For a stationary policy `σ`, Cramer's rule on `A_σ(β) = I − β P_σ` gives
`v_σ(β) = N_σ(β) / D_σ(β)`, with `D_σ = det A_σ` and `N_σ = adj(A_σ) r_σ` polynomial in `β`.
-/

open Finset Matrix Polynomial

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- `A_σ = I − X P_σ` as a matrix of polynomials. -/
noncomputable def Aσ (σ : X → A) : Matrix X X ℝ[X] :=
  1 - (Polynomial.X : ℝ[X]) • (M.Pσ σ).map (Polynomial.C : ℝ → ℝ[X])

/-- `D_σ = det A_σ`. -/
noncomputable def Dσ (σ : X → A) : ℝ[X] := (M.Aσ σ).det

/-- `N_σ = adj(A_σ) r_σ`, via Cramer's rule. -/
noncomputable def Nσ (σ : X → A) : X → ℝ[X] :=
  (M.Aσ σ).cramer fun x => (Polynomial.C : ℝ → ℝ[X]) (M.rσ σ x)

theorem Aσ_eval (σ : X → A) (β : ℝ) :
    (M.Aσ σ).map (Polynomial.eval β) = 1 - (β : ℝ) • M.Pσ σ := by
  ext i j
  simp only [Aσ, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, eval_sub, eval_mul, eval_C, eval_X]
  split_ifs <;> simp [eval_one, eval_zero]

theorem Dσ_eval (σ : X → A) (β : ℝ) :
    (M.Dσ σ).eval β = (1 - β • M.Pσ σ).det := by
  rw [Dσ, ← coe_evalRingHom β, RingHom.map_det, RingHom.mapMatrix_apply]
  simp only [coe_evalRingHom, Aσ_eval]

theorem Nσ_eval (σ : X → A) (β : ℝ) (i : X) :
    (M.Nσ σ i).eval β = ((1 - β • M.Pσ σ).cramer (M.rσ σ)) i := by
  rw [Nσ, cramer_apply, cramer_apply, ← coe_evalRingHom β, RingHom.map_det, RingHom.mapMatrix_apply,
    Matrix.map_updateCol]
  simp only [coe_evalRingHom, Aσ_eval]
  congr 1
  ext j
  simp [Function.comp_def, eval_C]

/-- `I − γ P` is invertible for a Markov matrix and `γ ∈ [0, 1)`. -/
theorem isUnit_one_sub_smul_markov {P : Matrix X X ℝ} (hP : IsMarkov P) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : IsUnit (1 - γ • P) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hd : (1 - γ • P) *ᵥ (u - v) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 huv
  rw [sub_mulVec, one_mulVec, sub_eq_zero, smul_mulVec] at hd
  have hnorm : ‖u - v‖ ≤ γ * ‖u - v‖ := by
    calc
      ‖u - v‖ = ‖γ • (P *ᵥ (u - v))‖ := by rw [← hd]
      _ = γ * ‖P *ᵥ (u - v)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      _ ≤ γ * ‖u - v‖ := mul_le_mul_of_nonneg_left (hP.norm_mulVec_le _) hγ0
  have : ‖u - v‖ ≤ 0 := by nlinarith [norm_nonneg (u - v)]
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm this (norm_nonneg _)))

theorem Dσ_eval_pos (σ : X → A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    0 < (M.Dσ σ).eval γ := by
  have hne : ∀ t, 0 ≤ t → t < 1 → (M.Dσ σ).eval t ≠ 0 := by
    intro t ht0 ht1
    rw [Dσ_eval]
    exact IsUnit.ne_zero ((isUnit_iff_isUnit_det _).1
      (isUnit_one_sub_smul_markov (M.isMarkov_Pσ σ) ht0 ht1))
  have h0 : (M.Dσ σ).eval 0 = 1 := by rw [Dσ_eval]; simp
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact hne γ hγ0 hγ1 heq
  · have hmem : (0 : ℝ) ∈ Set.Ioo ((M.Dσ σ).eval γ) ((M.Dσ σ).eval 0) := by
      rw [h0]; exact ⟨hlt, zero_lt_one⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo' hγ0 (M.Dσ σ).continuousOn hmem
    exact hne t ht.1.le (ht.2.trans hγ1) ht0

theorem cramer_eq_det_smul_vσ (σ : X → A) :
    (1 - M.β • M.Pσ σ).cramer (M.rσ σ) = (1 - M.β • M.Pσ σ).det • M.vσ σ := by
  set A := 1 - M.β • M.Pσ σ
  have hAv : A *ᵥ M.vσ σ = M.rσ σ := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_iff_eq_add]
    exact M.vσ_eq σ
  calc
    A.cramer (M.rσ σ) = A.adjugate *ᵥ M.rσ σ := cramer_eq_adjugate_mulVec _ _
    _ = A.adjugate *ᵥ (A *ᵥ M.vσ σ) := by rw [hAv]
    _ = (A.adjugate * A) *ᵥ M.vσ σ := by rw [mulVec_mulVec]
    _ = (A.det • (1 : Matrix X X ℝ)) *ᵥ M.vσ σ := by rw [adjugate_mul]
    _ = A.det • M.vσ σ := by rw [smul_mulVec, one_mulVec]

/-- `v_σ(x) = N_σ(β)(x) / D_σ(β)`. -/
theorem vσ_eq_div (σ : X → A) (x : X) :
    M.vσ σ x = (M.Nσ σ x).eval M.β / (M.Dσ σ).eval M.β := by
  have hdet : (M.Dσ σ).eval M.β ≠ 0 := (M.Dσ_eval_pos σ M.β_pos.le M.β_lt_one).ne'
  rw [eq_div_iff hdet, Nσ_eval, Dσ_eval]
  have h := congrFun (M.cramer_eq_det_smul_vσ σ) x
  rw [mul_comm]
  simpa [Pi.smul_apply, smul_eq_mul] using h.symm

theorem vσ_withDiscount {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : X → A) (x : X) :
    (M.withDiscount β h0 h1).vσ σ x = (M.Nσ σ x).eval β / (M.Dσ σ).eval β :=
  (M.withDiscount β h0 h1).vσ_eq_div σ x

end SargentStachurski.MarkovDecisionProcesses.MDP
