/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import MarkovDecisionProcesses.Bellman
import Mathlib.Data.Fin.VecNotation

/-!
# The stopping rule of value function iteration (HM, §7.2, p. 373; Algorithms 7.2.2, 7.3.1)

Heer and Maußner stop value function iteration when `‖v^{s+1} − v^s‖∞ < ε(1 − β)` and write
(p. 373): "then the error in accepting `h^s` and `v^s` as solution is smaller than `ε`, i.e.
`‖v^s − v*‖∞ < ε`". For any finite Markov decision process (Sargent–Stachurski, Vol. 1, Ch. 5)
we prove:

* the claim about `v^s` (`stopping_rule_value`), and the sharper `‖v^{s+1} − v*‖ < βε`;
* the claim about the policy is false as printed: the policy `h^s`, greedy with respect to
  `v^s`, only satisfies `‖v_{h^s} − v*‖ ≤ 2βε/(1 − β)` (`stopping_rule_policy`, from the bound
  `(1 − β)‖v_σ − v*‖ ≤ 2β‖v − v*‖` for `v`-greedy `σ`), and a two-state example has
  `‖Tv − v‖ < ε(1 − β)` but `‖v_σ − v*‖ ≥ ε` (`stopping_rule_policy_counterexample`).
-/

namespace HM.ValueFunctionIteration

open Finset
open SargentStachurski.MarkovDecisionProcesses

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] (M : MDP X A)

/-- The a-posteriori bound behind the stopping rule: `(1 − β)‖v − v*‖ ≤ ‖Tv − v‖`. -/
theorem stopping_rule_aposteriori (v : X → ℝ) :
    (1 - M.β) * ‖v - M.vstar‖ ≤ ‖M.T v - v‖ := by
  have hc : ‖M.T v - M.vstar‖ ≤ M.β * ‖v - M.vstar‖ := by
    have h := M.norm_iterate_T_sub_vstar_le v 1
    simp only [pow_one, Function.iterate_one] at h
    exact h
  have htri : ‖v - M.vstar‖ ≤ ‖M.T v - v‖ + ‖M.T v - M.vstar‖ := by
    calc ‖v - M.vstar‖ = ‖-(M.T v - v) + (M.T v - M.vstar)‖ := by congr 1; abel
      _ ≤ ‖-(M.T v - v)‖ + ‖M.T v - M.vstar‖ := norm_add_le _ _
      _ = ‖M.T v - v‖ + ‖M.T v - M.vstar‖ := by rw [norm_neg]
  linarith

/-- HM, p. 373 (Algorithm 7.2.2, Step 4): if `‖v^{s+1} − v^s‖∞ < ε(1 − β)` with
`v^{s+1} = Tv^s`, then `‖v^s − v*‖∞ < ε`. -/
theorem stopping_rule_value (v : X → ℝ) {ε : ℝ} (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖v - M.vstar‖ < ε := by
  have ha := stopping_rule_aposteriori M v
  have h1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  by_contra hcon
  push Not at hcon
  nlinarith

/-- HM, p. 373: under the stopping rule the accepted iterate `v^{s+1} = Tv^s` is even within
`βε` of `v*`. -/
theorem stopping_rule_next (v : X → ℝ) {ε : ℝ} (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖M.T v - M.vstar‖ < M.β * ε := by
  have hc : ‖M.T v - M.vstar‖ ≤ M.β * ‖v - M.vstar‖ := by
    have h' := M.norm_iterate_T_sub_vstar_le v 1
    simp only [pow_one, Function.iterate_one] at h'
    exact h'
  have := stopping_rule_value M v h
  nlinarith [M.β_pos]

/-- The loss from a greedy policy: if `σ` is `v`-greedy then
`(1 − β)‖v_σ − v*‖ ≤ 2β‖v − v*‖` (Williams–Baird; Puterman, Prop. 6.3.1). -/
theorem stopping_rule_greedy_loss {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) :
    (1 - M.β) * ‖M.vσ σ - M.vstar‖ ≤ 2 * M.β * ‖v - M.vstar‖ := by
  have hfix : M.Tσ σ (M.vσ σ) = M.vσ σ := M.isFixedPt_vσ σ
  have hT : M.Tσ σ v = M.T v := M.Tσ_eq_T_of_isGreedy hσ
  have hstar : M.T M.vstar = M.vstar := M.isFixedPt_T_vstar
  have h1 : ‖M.Tσ σ (M.vσ σ) - M.Tσ σ v‖ ≤ M.β * ‖M.vσ σ - v‖ := by
    have := (M.isContractionOn_Tσ σ).norm_sub_le (M.vσ σ) (Set.mem_univ _) v (Set.mem_univ _)
    exact this
  have h2 : ‖M.T v - M.T M.vstar‖ ≤ M.β * ‖v - M.vstar‖ :=
    M.isContractionOn_T.norm_sub_le v (Set.mem_univ _) M.vstar (Set.mem_univ _)
  rw [hfix, hT] at h1
  rw [hstar] at h2
  have h3 : ‖M.vσ σ - v‖ ≤ ‖M.vσ σ - M.vstar‖ + ‖v - M.vstar‖ := by
    calc ‖M.vσ σ - v‖ = ‖(M.vσ σ - M.vstar) - (v - M.vstar)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h4 : ‖M.vσ σ - M.vstar‖ ≤ ‖M.vσ σ - M.T v‖ + ‖M.T v - M.vstar‖ := by
    calc ‖M.vσ σ - M.vstar‖ = ‖(M.vσ σ - M.T v) + (M.T v - M.vstar)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  nlinarith [M.β_pos]

/-- HM, p. 373, corrected: under the stopping rule `‖v^{s+1} − v^s‖ < ε(1 − β)`, the policy
`h^s` (greedy for `v^s`) satisfies `‖v_{h^s} − v*‖ ≤ 2βε/(1 − β)`, not `< ε`. -/
theorem stopping_rule_policy {v : X → ℝ} {σ : X → A} (hσ : M.IsGreedy v σ) {ε : ℝ}
    (h : ‖M.T v - v‖ < ε * (1 - M.β)) :
    ‖M.vσ σ - M.vstar‖ ≤ 2 * M.β * ε / (1 - M.β) := by
  have h1 : 0 < 1 - M.β := by linarith [M.β_lt_one]
  have hl := stopping_rule_greedy_loss M hσ
  have hv := stopping_rule_value M v h
  rw [le_div_iff₀ h1]
  nlinarith [M.β_pos]

/-- The two-state counterexample: state `0` can move to the absorbing state `1` (action `0`) or
stay (action `1`), both with reward `0`; state `1` pays `1` per period; `β = 3/4`. -/
noncomputable def stoppingExample : MDP (Fin 2) (Fin 2) where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := 3 / 4
  β_pos := by norm_num
  β_lt_one := by norm_num
  r x _ := if x = 1 then 1 else 0
  P x a x' := if x = 0 ∧ a = 1 then (if x' = 0 then 1 else 0) else (if x' = 1 then 1 else 0)
  P_nonneg _ _ _ := by split_ifs <;> norm_num
  P_rowsum x a := by
    rw [Fin.sum_univ_two]
    split_ifs <;> simp_all

/-- HM, p. 373, the claim about `h^s` is false: in `stoppingExample` the vector `v = (2, 2)`
passes the stopping test with `ε = 3` (`‖Tv − v‖ = 1/2 < ε(1 − β) = 3/4`), the policy "stay"
is `v`-greedy, and its value is `ε = 3` below `v*` in state `0`. -/
theorem stopping_rule_policy_counterexample :
    ∃ (v : Fin 2 → ℝ) (σ : Fin 2 → Fin 2) (ε : ℝ), stoppingExample.IsGreedy v σ ∧
      ‖stoppingExample.T v - v‖ < ε * (1 - stoppingExample.β) ∧
      ε ≤ ‖stoppingExample.vσ σ - stoppingExample.vstar‖ := by
  set M := stoppingExample with hM
  have hβ : M.β = 3 / 4 := rfl
  have hB : ∀ (w : Fin 2 → ℝ) x a, M.B w x a =
      (if x = 1 then 1 else 0) + 3 / 4 * (if x = 0 ∧ a = 1 then w 0 else w 1) := by
    intro w x a
    simp only [MDP.B, hM, stoppingExample, Fin.sum_univ_two]
    split_ifs <;> simp_all
  refine ⟨fun _ => 2, fun _ => 1, 3, ⟨fun _ => mem_univ _, fun x a _ => ?_⟩, ?_, ?_⟩
  · rw [hB, hB]
    split_ifs <;> simp_all
  · -- `Tv = (3/2, 5/2)`
    have hT : M.T (fun _ => 2) = ![3 / 2, 5 / 2] := by
      funext x
      change (M.Γ x).sup' (M.Γ_nonempty x) (M.B (fun _ => 2) x) = _
      refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
      · rw [hB]
        fin_cases x <;> simp <;> norm_num
      · refine le_trans ?_ (Finset.le_sup' _ (mem_univ (0 : Fin 2)))
        rw [hB]
        fin_cases x <;> simp <;> norm_num
    have hd : (![3 / 2, 5 / 2] : Fin 2 → ℝ) - (fun _ => 2) = ![-(1 / 2), 1 / 2] := by
      funext x
      fin_cases x <;> norm_num
    rw [hT, hβ, hd]
    have : ‖(![-(1 / 2), 1 / 2] : Fin 2 → ℝ)‖ = 1 / 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun x => ?_) ?_
      · fin_cases x <;> norm_num [Real.norm_eq_abs]
      · have := norm_le_pi_norm (![-(1 / 2), 1 / 2] : Fin 2 → ℝ) 1
        norm_num [Real.norm_eq_abs] at this
        linarith
    rw [this]
    norm_num
  · -- `v_stay = (0, 4)` and `v_move = (3, 4) ≤ v*`
    have hstay : M.vσ (fun _ => 1) = ![0, 4] := by
      refine (M.eq_vσ_of_isFixedPt _ ?_).symm
      funext x
      change M.B _ x _ = _
      rw [hB]
      fin_cases x <;> norm_num
    have hmove : M.vσ (fun _ => 0) = ![3, 4] := by
      refine (M.eq_vσ_of_isFixedPt _ ?_).symm
      funext x
      change M.B _ x _ = _
      rw [hB]
      fin_cases x <;> norm_num
    have hle : (3 : ℝ) ≤ M.vstar 0 := by
      have := M.vσ_le_vstar ⟨fun _ => 0, fun _ => mem_univ _⟩ 0
      rw [hmove] at this
      simpa using this
    have h0 := norm_le_pi_norm (M.vσ (fun _ => 1) - M.vstar) 0
    rw [hstay] at h0
    simp only [Pi.sub_apply, Matrix.cons_val_zero, zero_sub, norm_neg, Real.norm_eq_abs] at h0
    rw [hstay]
    have : (3 : ℝ) ≤ |M.vstar 0| := le_trans hle (le_abs_self _)
    linarith

end HM.ValueFunctionIteration
