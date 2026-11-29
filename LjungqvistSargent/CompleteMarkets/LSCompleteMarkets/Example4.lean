/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Recursive
import LSCompleteMarkets.Equivalence

/-!
# Example 4 and its sequential-trading equilibrium

Ljungqvist and Sargent (LS), §8.6.5, p. 262, and §8.9.4, pp. 279.

The events are `S = {0, 1}` (`true` stands for `1`), `s₀ = 1`, `π₁(s₁ = 1|s₀ = 1) = 1`,
`π₂(s₂ = 1|s₁ = 1) = π₂(s₂ = 0|s₁ = 1) = 1/2`, and the state is absorbing from date 3 on
(`ls_ex4P`, `ls_ex4Prob`). Endowments are `y¹_t = y²_t = 1/2` for `t = 0, 1` and `y¹_t = s_t`,
`y²_t = 1 − s_t` for `t ≥ 2` (`ls_ex4y`).

* The two surviving histories each have probability `1/2` at every `t ≥ 2` (`ls_ex4_pr_path`).
* The endowment of each consumer has mean `1/2` at every date (`ls_ex4_mean`); its value at
  the prices `q⁰_t = βᵗ π_t` is `0.5/(1 − β)` (`ls_ex4_endowment_value`).
* The allocation `cⁱ_t(sᵗ) = 1/2` with the prices `q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` is an Arrow–Debreu
  equilibrium, for any felicity functions satisfying the assumptions of §8.2
  (`ls_ex4_equilibrium`); the printed prices `q⁰₁(1,1) = β`, `q⁰₂ = .5β²`, `q⁰_t = .5βᵗ`
  (`ls_ex4_prices`). A concrete economy: `ls_ex4Economy`; its sequential-trading equilibrium
  (`ls_ex4_sequential`).
* §8.9.4: the Arrow prices `Q₀(1|1) = β`, `Q₀(0|1) = 0`, `Q₁(s₂|s₁ = 1) = .5β` for both `s₂`,
  `Q_t(s|s) = β` for `t ≥ 2` (`ls_ex4_arrow_prices`); wealth `Υⁱ_t = 0` for `t = 0, 1` and
  `Υ¹_t = ∓.5/(1 − β)`, `Υ²_t = ±.5/(1 − β)` for `t ≥ 2` (`ls_ex4_wealth`, `ls_ex4_wealth_early`),
  which are the period-1 portfolios and are rolled over forever.

Corrections (§8.9.4): the printed `Q₁(s₂ = 0|s₁ = 0) = .5β` should be `Q₁(s₂ = 0|s₁ = 1) = .5β`
(`s₁ = 1` with certainty), and the second consumer's holding printed `a¹₂(s₂ = 0)` is
`a²₂(s₂ = 0) = −.5/(1 − β)`. In §8.6.5 the histories are written newest first
(`π_t(0, 0, …, 0, 1, 1)`), contrary to the convention `sᵗ = [s₀, …, s_t]` of §8.2; here histories
are lists newest first throughout, and the surviving histories are `ls_ex4Node`.
-/

namespace LS.CompleteMarkets

open Miao.CompleteMarkets

/-- LS, §8.6.5, p. 262: the time-varying transition probabilities of Example 4,
`P t x s = Prob(s_t = s | s_{t−1} = x)`: a fair coin at `t = 2` after `s₁ = 1`, otherwise the
state stays put. -/
noncomputable def ls_ex4P : ℕ → Bool → Bool → ℝ :=
  fun t x s => if t = 2 ∧ x = true then 1 / 2 else if s = x then 1 else 0

theorem ls_ex4P_nonneg (t : ℕ) (x s : Bool) : 0 ≤ ls_ex4P t x s := by
  unfold ls_ex4P
  split_ifs <;> norm_num

theorem ls_ex4P_sum (t : ℕ) (x : Bool) : ∑ s, ls_ex4P t x s = 1 := by
  unfold ls_ex4P
  by_cases h : t = 2 ∧ x = true
  · simp only [h, and_self, ↓reduceIte, Fintype.sum_bool]
    norm_num
  · cases x <;> simp

/-- LS, §8.6.5: the event tree of Example 4, `π(s₀ = 1) = 1`. -/
noncomputable def ls_ex4Prob : POProb Bool :=
  ls_markovProb ls_ex4P true ls_ex4P_nonneg ls_ex4P_sum

/-- LS, §8.6.5: the endowments of Example 4: `1/2` each at `t = 0, 1`, then `y¹_t = s_t` and
`y²_t = 1 − s_t`. -/
noncomputable def ls_ex4y : Fin 2 → List Bool → ℝ :=
  fun i h => if i = 0 then (if h.length ≤ 1 then 1 / 2 else if h.headD true then 1 else 0)
    else 1 - (if h.length ≤ 1 then 1 / 2 else if h.headD true then 1 else 0)

/-- LS, §8.6.5: the surviving histories at date `k + 2`: `s₁ = 1` and `s₂ = ⋯ = s_{k+2} = b`
(newest first). -/
def ls_ex4Node (b : Bool) (k : ℕ) : List Bool :=
  List.replicate (k + 1) b ++ [true]

/-- LS, §8.6.5, p. 262 ("`π_t(1, 1, …, 1, 1, 1) = .5` and `π_t(0, 0, …, 0, 1, 1) = .5` for all
`t > 2`", with the histories written oldest first): each surviving history has probability `1/2`
at every date `t ≥ 2`. -/
theorem ls_ex4_pr_path (b : Bool) (k : ℕ) : ls_ex4Prob.pr (ls_ex4Node b k) = 1 / 2 := by
  change ls_markovPr ls_ex4P true (ls_ex4Node b k) = 1 / 2
  induction k with
  | zero => cases b <;> norm_num [ls_ex4Node, ls_markovPr, ls_ex4P]
  | succ k ih =>
    have hrep : ls_ex4Node b (k + 1) = b :: ls_ex4Node b k := rfl
    have hlen : (ls_ex4Node b k).length = k + 2 := by simp [ls_ex4Node]
    have hhead : (ls_ex4Node b k).headD true = b := by simp [ls_ex4Node, List.replicate_succ]
    rw [hrep, ls_markovPr, ih, hlen, hhead]
    simp [ls_ex4P]

/-- Example 4 after date 2: from a node at date `≥ 2` the state stays put, so the subtree sums of
a function of the current state reduce to the node. -/
theorem ls_ex4_subtree (F : Bool → ℝ) (h : List Bool) (hh : 2 ≤ h.length) (j : ℕ) :
    ∑ f : Fin j → Bool, ls_ex4Prob.pr (List.ofFn f ++ h) * F ((List.ofFn f ++ h).headD true) =
      ls_ex4Prob.pr h * F (h.headD true) := by
  change ∑ f : Fin j → Bool, ls_markovPr ls_ex4P true (List.ofFn f ++ h) *
      F ((List.ofFn f ++ h).headD true) = ls_markovPr ls_ex4P true h * F (h.headD true)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.cons_append, ls_markovPr, List.headD_cons]
    rw [← ih]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hlen : (List.ofFn f ++ h).length + 1 ≠ 2 := by
      simp only [List.length_append, List.length_ofFn]
      omega
    simp only [ls_ex4P, hlen, false_and, ↓reduceIte, Fintype.sum_bool]
    cases ((List.ofFn f ++ h).headD true) <;> simp

/-- LS, §8.6.5: each consumer's endowment has mean `1/2` at every date. -/
theorem ls_ex4_mean (i : Fin 2) (t : ℕ) :
    ∑ f : Fin t → Bool, ls_ex4Prob.pr (List.ofFn f) * ls_ex4y i (List.ofFn f) = 1 / 2 := by
  have hsum := ls_markovPr_sum ls_ex4P true ls_ex4P_sum
  have hm : ∀ t, 2 ≤ t → ∑ f : Fin t → Bool, ls_markovPr ls_ex4P true (List.ofFn f) *
      (if (List.ofFn f).headD true then 1 else 0) = 1 / 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [ls_markov_marginal ls_ex4P true (fun b => if b then (1 : ℝ) else 0) 1]
      rw [Fintype.sum_eq_single (fun _ => true) (fun f hf => by
        have : f = fun _ => false := by
          funext k
          have hk : k = 0 := Subsingleton.elim _ _
          subst hk
          cases hb : f 0
          · rfl
          · exact absurd (funext fun k => by rw [Subsingleton.elim k 0, hb]) hf
        subst this
        simp [ls_markovPr, ls_ex4P])]
      simp [ls_markovPr, ls_ex4P]
    | succ t ht ih =>
      rw [ls_markov_marginal ls_ex4P true (fun b => if b then (1 : ℝ) else 0) t, ← ih]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hne : t + 1 ≠ 2 := by omega
      simp only [ls_ex4P, hne, false_and, ↓reduceIte, Fintype.sum_bool]
      cases ((List.ofFn f).headD true) <;> simp
  change ∑ f : Fin t → Bool, ls_markovPr ls_ex4P true (List.ofFn f) *
      ls_ex4y i (List.ofFn f) = 1 / 2
  by_cases ht : t ≤ 1
  · have : ∀ f : Fin t → Bool, ls_ex4y i (List.ofFn f) = 1 / 2 := by
      intro f
      fin_cases i <;> norm_num [ls_ex4y, ht]
    simp only [this, ← Finset.sum_mul, hsum, one_mul]
  · have ht2 : 2 ≤ t := by omega
    fin_cases i
    · simp only [ls_ex4y, List.length_ofFn, ht, ↓reduceIte, Fin.zero_eta, Fin.isValue]
      exact hm t ht2
    · simp only [ls_ex4y, List.length_ofFn, ht, ↓reduceIte, Fin.mk_one, Fin.isValue,
        one_ne_zero, mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hm t ht2]
      norm_num

/-- The endowments of Example 4 lie in `L∞₊`. -/
theorem ls_ex4y_mem (i : Fin 2) : ls_ex4y i ∈ po_Lplus Bool := by
  refine ⟨fun h => ?_, 1, ?_⟩
  · fin_cases i <;> simp only [ls_ex4y] <;> split_ifs <;> norm_num
  · rintro _ ⟨h, rfl⟩
    fin_cases i <;> simp only [ls_ex4y] <;> split_ifs <;> norm_num

/-- LS, §8.6.5, p. 262: at the prices `q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` the value of each consumer's
endowment is `Σ_t βᵗ · .5 = .5/(1 − β)`. -/
theorem ls_ex4_endowment_value (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (i : Fin 2) : po_cost (po_w E) (ls_ex4y i) = 1 / 2 * (1 - E.β)⁻¹ := by
  have hs := eq_13_5 (ls_w_L1 E) (po_Lplus_subset_Linfty (ls_ex4y_mem i))
  unfold po_cost
  rw [ls_tsum_dates hs]
  have : ∀ t, ∑ f : Fin t → Bool, po_w E (List.ofFn f) * ls_ex4y i (List.ofFn f) =
      E.β ^ t * (1 / 2) := by
    intro t
    simp only [po_w, List.length_ofFn, hP, mul_assoc, ← Finset.mul_sum, ls_ex4_mean]
  simp only [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one E.β_pos.le E.β_lt_one, mul_comm]

/-- LS, §8.6.5, p. 262: the constant allocation `cⁱ_t(sᵗ) = .5` with the prices
`q⁰_t(sᵗ) = βᵗ π_t(sᵗ)` is a competitive equilibrium of Example 4 (any felicity functions
satisfying the assumptions of §8.2). -/
theorem ls_ex4_equilibrium (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (hu : ∀ i, ls_Assumption (E.u i)) :
    po_ADEquilibrium E ls_ex4y (po_w E) (fun _ _ => 1 / 2) := by
  have hc : po_Feasible ls_ex4y (fun _ _ => (1 : ℝ) / 2) := by
    refine ⟨fun _ => ⟨fun _ => by norm_num, 1, by rintro _ ⟨_, rfl⟩; norm_num⟩, fun h => ?_⟩
    simp [ls_ex4y]
  refine ls_negishi_fixed_point E hu hc (fun _ _ => by norm_num) (ls_w_L1 E)
    (μ := fun i => deriv (E.u i) (1 / 2)) (fun i => ls_deriv_pos (hu i) (by norm_num))
    (fun i h => by simp only [po_w]; ring) (fun i => ?_)
  rw [ls_ex4_endowment_value E hP i]
  unfold po_cost
  rw [tsum_mul_right, ls_tsum_w, mul_comm]

/-- LS, §8.6.5, p. 262: the printed equilibrium prices, `q⁰₁(1, 1) = β`, `q⁰₂(·, 1, 1) = .5β²`
and `q⁰_t = .5βᵗ` on the two surviving histories for `t > 2`. -/
theorem ls_ex4_prices (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (b : Bool) (k : ℕ) :
    po_w E [true] = E.β ∧ po_w E (ls_ex4Node b k) = 1 / 2 * E.β ^ (k + 2) := by
  refine ⟨?_, ?_⟩
  · simp only [po_w, hP, List.length_singleton, pow_one]
    change E.β * ls_markovPr ls_ex4P true [true] = E.β
    simp [ls_markovPr, ls_ex4P]
  · simp only [po_w, hP, ls_ex4_pr_path]
    simp [ls_ex4Node]
    ring

/-- A concrete economy for Example 4: `β = 1/2` and `uⁱ(c) = √c`. -/
noncomputable def ls_ex4Economy : POEconomy (Fin 2) Bool where
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  P := ls_ex4Prob
  u _ := fun c => √c
  u_mono _ := ls_assumption_sqrt.1

/-- The concrete economy satisfies the hypotheses, so Example 4 has an equilibrium. -/
theorem ls_ex4Economy_equilibrium :
    po_ADEquilibrium ls_ex4Economy ls_ex4y (po_w ls_ex4Economy) (fun _ _ => 1 / 2) :=
  ls_ex4_equilibrium ls_ex4Economy rfl fun _ => ls_assumption_sqrt

/-- The one-step price ratio at a node of positive probability: `q⁰(s, h)/q⁰(h) = β P(t+1, s_t, s)`.
-/
theorem ls_ex4_ratio (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (h : List Bool)
    (hh : 0 < E.P.pr h) (s : Bool) :
    ls_Qtilde (po_w E) h s = E.β * ls_ex4P (h.length + 1) (h.headD true) s := by
  unfold ls_Qtilde
  have hw := (ls_w_pos E hh).ne'
  rw [hP] at hh
  have hh' : 0 < ls_markovPr ls_ex4P true h := hh
  simp only [po_w, hP, List.length_cons, pow_succ]
  change E.β ^ h.length * E.β * ls_markovPr ls_ex4P true (s :: h) /
      (E.β ^ h.length * ls_markovPr ls_ex4P true h) = _
  rw [ls_markovPr]
  have hb := (pow_pos E.β_pos h.length).ne'
  field_simp

/-- LS, §8.9.4, p. 279, corrected: the Arrow prices of Example 4, `Q₀(s₁ = 1|s₀ = 1) = β`,
`Q₀(s₁ = 0|s₀ = 1) = 0`, `Q₁(s₂ = 1|s₁ = 1) = Q₁(s₂ = 0|s₁ = 1) = .5β` (printed with
`s₁ = 0`), and `Q_t(s_{t+1} = s|s_t = s) = β`, `Q_t(s_{t+1} ≠ s|s_t = s) = 0` for `t ≥ 2`. -/
theorem ls_ex4_arrow_prices (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (b : Bool)
    (k : ℕ) :
    ls_Qtilde (po_w E) [] true = E.β ∧ ls_Qtilde (po_w E) [] false = 0 ∧
      ls_Qtilde (po_w E) [true] true = 1 / 2 * E.β ∧
      ls_Qtilde (po_w E) [true] false = 1 / 2 * E.β ∧
      ls_Qtilde (po_w E) (ls_ex4Node b k) b = E.β ∧
      ls_Qtilde (po_w E) (ls_ex4Node b k) (!b) = 0 := by
  have h0 : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  have h1 : 0 < E.P.pr [true] := by
    rw [hP]; change 0 < ls_markovPr ls_ex4P true [true]; simp [ls_markovPr, ls_ex4P]
  have h2 : 0 < E.P.pr (ls_ex4Node b k) := by rw [hP, ls_ex4_pr_path]; norm_num
  have hlen : (ls_ex4Node b k).length + 1 ≠ 2 := by simp [ls_ex4Node]
  have hhead : (ls_ex4Node b k).headD true = b := by simp [ls_ex4Node, List.replicate_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ls_ex4_ratio E hP [] h0]; simp [ls_ex4P]
  · rw [ls_ex4_ratio E hP [] h0]; simp [ls_ex4P]
  · rw [ls_ex4_ratio E hP [true] h1]; simp [ls_ex4P]; ring
  · rw [ls_ex4_ratio E hP [true] h1]; simp [ls_ex4P]; ring
  · rw [ls_ex4_ratio E hP _ h2, hhead]; simp [ls_ex4P, hlen]
  · rw [ls_ex4_ratio E hP _ h2, hhead]; simp [ls_ex4P, hlen]

/-- LS, §8.9.4, p. 279: at a node `h` of positive probability at a date `t ≥ 2`, consumer 1's
financial wealth is `Υ¹_t = Σ_{τ≥t} β^{τ−t}(.5 − s_t) = (.5 − s_t)/(1 − β)` and consumer 2's is
`Υ²_t = (s_t − .5)/(1 − β)`: `−.5/(1 − β)` and `.5/(1 − β)` in state 1, the reverse in state 0. -/
theorem ls_ex4_wealth (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) (h : List Bool)
    (hh : 0 < E.P.pr h) (h2 : 2 ≤ h.length) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) h =
        (1 / 2 - if h.headD true then 1 else 0) / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) h =
        ((if h.headD true then 1 else 0) - 1 / 2) / (1 - E.β) := by
  have hw := ls_w_pos E hh
  have hb1 : (1 - E.β) ≠ 0 := by linarith [E.β_lt_one]
  have key : ∀ i : Fin 2, ∀ F : Bool → ℝ, (∀ g : List Bool, 2 ≤ g.length →
      (1 / 2 - ls_ex4y i g) = F (g.headD true)) →
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) h = F (h.headD true) / (1 - E.β) := by
    intro i F hF
    unfold ls_Upsilon
    rw [ls_tail_dates (ls_summable_qsub (ls_w_L1 E)
      ⟨fun _ => by norm_num, 1, by rintro _ ⟨_, rfl⟩; norm_num⟩ (ls_ex4y_mem i)) h]
    have hterm : ∀ j, ∑ f : Fin j → Bool, po_w E (List.ofFn f ++ h) *
        (1 / 2 - ls_ex4y i (List.ofFn f ++ h)) =
        E.β ^ j * (po_w E h * F (h.headD true)) := by
      intro j
      have hl : ∀ f : Fin j → Bool, 2 ≤ (List.ofFn f ++ h).length := fun f => by
        simp only [List.length_append, List.length_ofFn]; omega
      simp only [fun f => hF _ (hl f), po_w, List.length_append, List.length_ofFn, pow_add,
        hP]
      have := ls_ex4_subtree F h h2 j
      calc ∑ f : Fin j → Bool, E.β ^ j * E.β ^ h.length * ls_ex4Prob.pr (List.ofFn f ++ h) *
            F ((List.ofFn f ++ h).headD true)
          = E.β ^ j * E.β ^ h.length * ∑ f : Fin j → Bool,
              ls_ex4Prob.pr (List.ofFn f ++ h) * F ((List.ofFn f ++ h).headD true) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
        _ = _ := by rw [this]; ring
    simp only [hterm]
    rw [tsum_mul_right, tsum_geometric_of_lt_one E.β_pos.le E.β_lt_one]
    field_simp
  refine ⟨key 0 (fun b => 1 / 2 - if b then 1 else 0) fun g hg => ?_,
    key 1 (fun b => (if b then 1 else 0) - 1 / 2) fun g hg => ?_⟩
  · have : ¬ g.length ≤ 1 := by omega
    simp [ls_ex4y, this]
  · have : ¬ g.length ≤ 1 := by omega
    simp [ls_ex4y, this]
    ring

/-- LS, §8.9.4, p. 279 ("`Υⁱ_t(sᵗ) = 0` for `i = 1, 2` and `t = 0, 1`"): financial wealth is zero
at the root and after `s₁ = 1`. -/
theorem ls_ex4_wealth_early (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob)
    (hu : ∀ i, ls_Assumption (E.u i)) (i : Fin 2) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) [] = 0 ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y i) [true] = 0 := by
  have hE := ls_ex4_equilibrium E hP hu
  have hq0 : po_w E [] = 1 := po_w_root E
  have hpos : ∀ (k : Fin 2) (h : List Bool), (0 : ℝ) < (fun _ _ => 1 / 2) k h :=
    fun _ _ => by norm_num
  have h0 : 0 < E.P.pr [] := by rw [E.P.root]; exact one_pos
  have hroot := ls_Upsilon_root E ls_ex4y_mem hE hq0 i
  refine ⟨hroot, ?_⟩
  have e := eq_8_8_10 E ls_ex4y_mem hE hq0 hu hpos i h0
  have ar := ls_ex4_arrow_prices E hP true 0
  rw [Fintype.sum_bool, ar.1, ar.2.1, hroot] at e
  have hy0 : ls_ex4y i [] = 1 / 2 := by fin_cases i <;> norm_num [ls_ex4y]
  simp only [hy0, sub_self, mul_zero, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right E.β_pos.ne'

/-- LS, §8.9.4, p. 279, corrected: the Arrow-security holdings chosen in period 1 are
`a¹₂(s₂ = 1) = −.5/(1 − β)`, `a¹₂(s₂ = 0) = .5/(1 − β)`, `a²₂(s₂ = 1) = .5/(1 − β)` and
`a²₂(s₂ = 0) = −.5/(1 − β)` (the last printed as `a¹₂(s₂ = 0)`); from period 2 on the same
holdings are rolled over (`ls_ex4_wealth` at every later date). -/
theorem ls_ex4_portfolios (E : POEconomy (Fin 2) Bool) (hP : E.P = ls_ex4Prob) :
    ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) [true, true] = -(1 / 2) / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 0) [false, true] = 1 / 2 / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) [true, true] = 1 / 2 / (1 - E.β) ∧
      ls_Upsilon (po_w E) (fun _ => 1 / 2) (ls_ex4y 1) [false, true] = -(1 / 2) / (1 - E.β) := by
  have hp : ∀ b : Bool, 0 < E.P.pr [b, true] := fun b => by
    have := ls_ex4_pr_path b 0
    have hn : ls_ex4Node b 0 = [b, true] := rfl
    rw [hP, ← hn, this]
    norm_num
  have h1 := ls_ex4_wealth E hP [true, true] (hp true) (by simp)
  have h0 := ls_ex4_wealth E hP [false, true] (hp false) (by simp)
  simp only [List.headD_cons, ↓reduceIte, Bool.false_eq_true] at h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1]; ring
  · rw [h0.1]; ring
  · rw [h1.2]; ring
  · rw [h0.2]; ring

/-- LS, §8.9.4, p. 279: the concrete Example 4 economy has a competitive equilibrium with
sequential trading of Arrow securities, synthesized from its Arrow–Debreu equilibrium (so the
definition `ls_SequentialEquilibrium` is not vacuous). -/
theorem ls_ex4_sequential :
    ls_SequentialEquilibrium ls_ex4Economy ls_ex4y (ls_Qtilde (po_w ls_ex4Economy))
      (fun i => ls_debtLimit (po_w ls_ex4Economy) (ls_ex4y i)) (fun _ => 0) (fun _ _ => 1 / 2)
      (fun i => ls_Upsilon (po_w ls_ex4Economy) (fun _ => 1 / 2) (ls_ex4y i)) :=
  ls_equivalence ls_ex4Economy ls_ex4y_mem ls_ex4Economy_equilibrium (po_w_root _)
    (fun _ => ls_assumption_sqrt) (fun _ _ => by norm_num)

end LS.CompleteMarkets
