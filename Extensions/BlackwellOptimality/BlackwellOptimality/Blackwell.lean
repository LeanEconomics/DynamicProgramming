/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BlackwellOptimality.Bellman
import BlackwellOptimality.Threshold
import Mathlib.Basic.Sign.Basic

/-!
# Blackwell optimality for stationary policies

Blackwell's printed Theorem 5 compares a policy with every policy, including nonstationary ones.
This formalisation is **Partial**: both the candidate and the comparator range only over
stationary deterministic feasible policies (`M.Policy`).
-/

open SignType

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- `σ` is Blackwell optimal against stationary deterministic feasible policies when its value
dominates every such policy for all discounts sufficiently close to 1.

Blackwell's printed Theorem 5 quantifies over all policies, including nonstationary ones. This
definition is Partial: `σ` and `τ` are stationary deterministic feasible policies (`M.Policy`)
only. -/
def IsBlackwellOptimal (σ : M.Policy) : Prop :=
  ∃ β0 : ℝ, β0 < 1 ∧ ∀ β : ℝ, β0 < β → ∀ hβ1 : β < 1, ∀ hβ : 0 < β,
    ∀ τ : M.Policy, ∀ x : X,
      (M.withDiscount β hβ hβ1).vσ τ x ≤ (M.withDiscount β hβ hβ1).vσ σ x

/-- Part (ii): one threshold `β̄ < 1` works for every stationary policy. A policy that is optimal
against every stationary feasible policy at a single discount in `(β̄, 1)` stays optimal on the
whole interval. -/
theorem blackwell_uniform_threshold :
    M.βbar < 1 ∧ ∀ σ : X → A, M.IsFeasible σ →
      ∀ (βStar : ℝ) (hStar : M.βbar < βStar) (hStar1 : βStar < 1),
        (∀ τ : X → A, M.IsFeasible τ → ∀ x : X,
          (M.withDiscount βStar (lt_of_le_of_lt M.βbar_nonneg hStar) hStar1).vσ τ x ≤
            (M.withDiscount βStar (lt_of_le_of_lt M.βbar_nonneg hStar) hStar1).vσ σ x) →
        ∀ (β : ℝ) (hβ : M.βbar < β) (hβ1 : β < 1) (τ : X → A), M.IsFeasible τ → ∀ x : X,
          (M.withDiscount β (lt_of_le_of_lt M.βbar_nonneg hβ) hβ1).vσ τ x ≤
            (M.withDiscount β (lt_of_le_of_lt M.βbar_nonneg hβ) hβ1).vσ σ x := by
  refine ⟨M.βbar_lt_one, ?_⟩
  intro σ hσ βStar hStar hStar1 hopt β hβ hβ1 τ hτ x
  let h0s : 0 < βStar := lt_of_le_of_lt M.βbar_nonneg hStar
  let h0 : 0 < β := lt_of_le_of_lt M.βbar_nonneg hβ
  have hsign := M.sign_const σ τ hσ hτ x hβ hβ1 hStar hStar1
  have hge : 0 ≤ (M.withDiscount βStar h0s hStar1).vσ σ x -
      (M.withDiscount βStar h0s hStar1).vσ τ x := sub_nonneg.mpr (hopt τ hτ x)
  have hsign_ge : sign ((M.withDiscount βStar h0s hStar1).vσ σ x -
      (M.withDiscount βStar h0s hStar1).vσ τ x) ≠ -1 := by
    intro hs
    exact (sign_eq_neg_one_iff.mp hs).not_ge hge
  rw [← hsign] at hsign_ge
  have hnot : ¬ (M.withDiscount β h0 hβ1).vσ σ x - (M.withDiscount β h0 hβ1).vσ τ x < 0 := by
    intro hlt
    exact hsign_ge (sign_eq_neg_one_iff.mpr hlt)
  exact sub_nonneg.mp (not_lt.mp hnot)

omit [DecidableEq X] in
/-- Part (i): some stationary deterministic feasible policy is Blackwell optimal.

Blackwell's printed Theorem 5 asserts existence among all policies, including nonstationary
ones. This statement is Partial: the witness and every comparator are stationary deterministic
feasible policies (`M.Policy`). -/
theorem exists_isBlackwellOptimal : ∃ σ : M.Policy, M.IsBlackwellOptimal σ := by
  let _ : DecidableEq X := Classical.typeDecidableEq X
  let _ : DecidableEq A := Classical.typeDecidableEq A
  let β : ℝ := (M.βbar + 1) / 2
  have hbar : M.βbar < β := by
    have hβ : β = (M.βbar + 1) / 2 := rfl
    linarith [M.βbar_lt_one, hβ]
  have h1 : β < 1 := by
    have hβ : β = (M.βbar + 1) / 2 := rfl
    linarith [M.βbar_lt_one, hβ]
  have h0 : 0 < β := lt_of_le_of_lt M.βbar_nonneg hbar
  obtain ⟨σ, hopt⟩ := (M.withDiscount β h0 h1).exists_isOptimal
  have hσ : M.IsFeasible σ := hopt.1
  refine ⟨⟨σ, hσ⟩, M.βbar, M.βbar_lt_one, ?_⟩
  intro β' hβ' hβ'1 hβ'0 τ x
  have hopt' : ∀ τ' : X → A, M.IsFeasible τ' → ∀ x' : X,
      (M.withDiscount β h0 h1).vσ τ' x' ≤ (M.withDiscount β h0 h1).vσ σ x' := by
    intro τ' hτ' x'
    exact (((M.withDiscount β h0 h1).isOptimal_iff σ).mp hopt).2 ⟨τ', hτ'⟩ x'
  have hineq := (M.blackwell_uniform_threshold).2 σ hσ β hbar h1 hopt' β' hβ' hβ'1 τ.1 τ.2 x
  rw [M.vσ_withDiscount_indep hβ'0 (lt_of_le_of_lt M.βbar_nonneg hβ') hβ'1 hβ'1,
    M.vσ_withDiscount_indep hβ'0 (lt_of_le_of_lt M.βbar_nonneg hβ') hβ'1 hβ'1]
  exact hineq

end SargentStachurski.MarkovDecisionProcesses.MDP
