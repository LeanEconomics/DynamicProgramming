/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BlackwellOptimality.MDP

/-!
# Replacing the discount factor

`withDiscount` is the same decision process with a new discount in `(0, 1)`. Feasibility does not
mention `β`, so policies are unchanged.
-/

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [Fintype A]

/-- The same rewards, transitions and feasible sets, with discount `β`. -/
def withDiscount (M : MDP X A) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) : MDP X A where
  Γ := M.Γ
  Γ_nonempty := M.Γ_nonempty
  β := β
  β_pos := hβ
  β_lt_one := hβ1
  r := M.r
  P := M.P
  P_nonneg := M.P_nonneg
  P_rowsum := M.P_rowsum

variable (M : MDP X A) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)

theorem IsFeasible_withDiscount : (M.withDiscount β hβ hβ1).IsFeasible = M.IsFeasible := rfl

theorem Policy_withDiscount : (M.withDiscount β hβ hβ1).Policy = M.Policy := rfl

/-- `v_σ` depends on the discount only through its value: the positivity proofs are irrelevant. -/
theorem vσ_withDiscount_indep {β : ℝ} (h0 h0' : 0 < β) (h1 h1' : β < 1) (σ : X → A) :
    (M.withDiscount β h0 h1).vσ σ = (M.withDiscount β h0' h1').vσ σ :=
  (M.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ ((M.withDiscount β h0' h1').isFixedPt_vσ σ)

end SargentStachurski.MarkovDecisionProcesses.MDP
