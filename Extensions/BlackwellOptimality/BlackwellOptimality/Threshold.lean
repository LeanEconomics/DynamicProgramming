/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BlackwellOptimality.Rational
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp

/-!
# The ordering of stationary policies is eventually constant

`v_σ(β, x) − v_τ(β, x)` is rational in `β`. On `(0, 1)` the denominator does not change sign, so
the sign is the sign of a polynomial. That polynomial has a last root `β̄ < 1` in `(0, 1)`, and
past the maximum of those roots over policy pairs and states the sign no longer changes.
-/

open Finset Matrix Polynomial SignType

namespace SargentStachurski.MarkovDecisionProcesses.MDP

variable {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] (M : MDP X A)

/-- Numerator of `v_σ(β, x) − v_τ(β, x)`. -/
noncomputable def Rnum (σ τ : X → A) (x : X) : ℝ[X] :=
  M.Nσ σ x * M.Dσ τ - M.Nσ τ x * M.Dσ σ

theorem diff_eq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ τ : X → A) (x : X) :
    (M.withDiscount β h0 h1).vσ σ x - (M.withDiscount β h0 h1).vσ τ x =
      (M.Rnum σ τ x).eval β / ((M.Dσ σ).eval β * (M.Dσ τ).eval β) := by
  rw [vσ_withDiscount, vσ_withDiscount, Rnum, eval_sub, eval_mul, eval_mul]
  have hσ : (M.Dσ σ).eval β ≠ 0 := (M.Dσ_eval_pos σ h0.le h1).ne'
  have hτ : (M.Dσ τ).eval β ≠ 0 := (M.Dσ_eval_pos τ h0.le h1).ne'
  field_simp [hσ, hτ]

/-- On `(0, 1)` the sign of `v_σ − v_τ` is the sign of `Rnum`. -/
theorem sign_eq {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ τ : X → A) (x : X) :
    sign ((M.withDiscount β h0 h1).vσ σ x - (M.withDiscount β h0 h1).vσ τ x) =
      sign ((M.Rnum σ τ x).eval β) := by
  rw [M.diff_eq h0 h1 σ τ x]
  set a := (M.Rnum σ τ x).eval β
  set b := (M.Dσ σ).eval β * (M.Dσ τ).eval β
  have hb : 0 < b := mul_pos (M.Dσ_eval_pos σ h0.le h1) (M.Dσ_eval_pos τ h0.le h1)
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg (div_neg_of_neg_of_pos ha hb), sign_neg ha]
  · simp [ha, zero_div, sign_zero]
  · rw [sign_pos (div_pos ha hb), sign_pos ha]

/-- Roots of `p` that lie in `(0, 1)`. -/
noncomputable def unitRoots (p : ℝ[X]) : Finset ℝ :=
  open Classical in
  p.roots.toFinset.filter fun t => 0 < t ∧ t < 1

/-- The greatest root of `p` in `(0, 1)`, or `0` when there is none. -/
noncomputable def lastRoot (p : ℝ[X]) : ℝ :=
  open Classical in
  if h : (unitRoots p).Nonempty then (unitRoots p).max' h else 0

theorem mem_unitRoots {p : ℝ[X]} {t : ℝ} :
    t ∈ unitRoots p ↔ p ≠ 0 ∧ p.IsRoot t ∧ 0 < t ∧ t < 1 := by
  classical
  simp only [unitRoots, mem_filter, Multiset.mem_toFinset, mem_roots', and_assoc]

theorem lastRoot_lt_one (p : ℝ[X]) : lastRoot p < 1 := by
  classical
  unfold lastRoot
  split_ifs with h
  · have hm := (unitRoots p).max'_mem h
    rw [mem_unitRoots] at hm
    exact hm.2.2.2
  · exact zero_lt_one

theorem lastRoot_nonneg (p : ℝ[X]) : 0 ≤ lastRoot p := by
  classical
  unfold lastRoot
  split_ifs with h
  · have hm := (unitRoots p).max'_mem h
    rw [mem_unitRoots] at hm
    exact hm.2.2.1.le
  · exact le_rfl

theorem le_lastRoot_of_isRoot {p : ℝ[X]} (hp : p ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hroot : p.IsRoot t) : t ≤ lastRoot p := by
  classical
  have ht : t ∈ unitRoots p := by rw [mem_unitRoots]; exact ⟨hp, hroot, ht0, ht1⟩
  have hne : (unitRoots p).Nonempty := ⟨t, ht⟩
  rw [lastRoot, dite_eq_left hne]
  exact le_max' _ t ht

theorem eval_sign_const (p : ℝ[X]) {s t : ℝ} (hs : lastRoot p < s) (hs1 : s < 1)
    (ht : lastRoot p < t) (ht1 : t < 1) : sign (p.eval s) = sign (p.eval t) := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hspos : 0 < s := lt_of_le_of_lt (lastRoot_nonneg p) hs
  have htpos : 0 < t := lt_of_le_of_lt (lastRoot_nonneg p) ht
  have hsne : p.eval s ≠ 0 := fun hz =>
    (not_le_of_gt hs) (le_lastRoot_of_isRoot hp hspos hs1 hz)
  have htne : p.eval t ≠ 0 := fun hz =>
    (not_le_of_gt ht) (le_lastRoot_of_isRoot hp htpos ht1 hz)
  have hmul : 0 ≤ p.eval s * p.eval t := by
    by_contra hlt
    push Not at hlt
    rcases le_or_gt s t with hst | hts
    · have hltst : s < t := lt_of_le_of_ne hst (by
        intro heq
        rw [heq] at hlt
        exact not_lt.mpr (mul_self_nonneg (p.eval t)) hlt)
      rcases mul_neg_iff.mp hlt with ⟨hsp, htn⟩ | ⟨hsn, htp⟩
      · have himg := intermediate_value_Ioo' hltst.le p.continuousOn ⟨htn, hsp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (hs.trans hz.1))
          (le_lastRoot_of_isRoot hp (hspos.trans hz.1) (hz.2.trans ht1) hz0)
      · have himg := intermediate_value_Ioo hltst.le p.continuousOn ⟨hsn, htp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (hs.trans hz.1))
          (le_lastRoot_of_isRoot hp (hspos.trans hz.1) (hz.2.trans ht1) hz0)
    · rcases mul_neg_iff.mp hlt with ⟨hsp, htn⟩ | ⟨hsn, htp⟩
      · have himg := intermediate_value_Ioo hts.le p.continuousOn ⟨htn, hsp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (ht.trans hz.1))
          (le_lastRoot_of_isRoot hp (htpos.trans hz.1) (hz.2.trans hs1) hz0)
      · have himg := intermediate_value_Ioo' hts.le p.continuousOn ⟨hsn, htp⟩
        rw [Set.mem_image] at himg
        obtain ⟨z, hz, hz0⟩ := himg
        exact (not_le_of_gt (ht.trans hz.1))
          (le_lastRoot_of_isRoot hp (htpos.trans hz.1) (hz.2.trans hs1) hz0)
  rcases lt_trichotomy (p.eval s) 0 with hs0 | hs0 | hs0
  · rw [sign_neg hs0, sign_neg (lt_of_le_of_ne (by nlinarith [hmul, hs0]) htne)]
  · exact absurd hs0 hsne
  · rw [sign_pos hs0, sign_pos (lt_of_le_of_ne (by nlinarith [hmul, hs0]) (Ne.symm htne))]

/-- Feasible policy pairs, with a state. -/
noncomputable def feasibleTriples : Finset ((X → A) × (X → A) × X) :=
  open Classical in
  Finset.univ.filter fun q => M.IsFeasible q.1 ∧ M.IsFeasible q.2.1

/-- The index of `Finset.sup'` is nonempty when a state exists.

The two policies are `M.defaultPolicy`. That policy exists because `Γ_nonempty` gives every
state a feasible action, which is `M.policy_nonempty`. A state is a separate fact: each triple
contains one, so `Nonempty X` cannot be removed. If `X` is empty, `βbar` is defined to be `0`
and this lemma is not used. -/
theorem feasibleTriples_nonempty (hX : Nonempty X) : M.feasibleTriples.Nonempty := by
  classical
  refine ⟨(M.defaultPolicy.1, M.defaultPolicy.1, Classical.choice hX), ?_⟩
  unfold feasibleTriples
  rw [mem_filter]
  exact ⟨mem_univ _, M.defaultPolicy.2, M.defaultPolicy.2⟩

/-- `β̄`, the supremum of the last roots over stationary feasible policies and states.

`ℝ` has no bottom element, so the value is `Finset.sup'` rather than `Finset.sup`. When a state
exists, nonemptiness is `feasibleTriples_nonempty`, from `M.defaultPolicy` and that state. If
`X` is empty the set of triples is empty and `β̄` is `0`. -/
noncomputable def βbar : ℝ :=
  open Classical in
  if hX : Nonempty X then
    M.feasibleTriples.sup' (M.feasibleTriples_nonempty hX)
      fun q => lastRoot (M.Rnum q.1 q.2.1 q.2.2)
  else 0

theorem βbar_lt_one : M.βbar < 1 := by
  classical
  by_cases hX : Nonempty X
  · rw [βbar, dite_eq_left hX, sup'_lt_iff]
    intro _ _
    exact lastRoot_lt_one _
  · rw [βbar, dite_eq_right hX]
    exact zero_lt_one

theorem βbar_nonneg : 0 ≤ M.βbar := by
  classical
  by_cases hX : Nonempty X
  · rw [βbar, dite_eq_left hX, le_sup'_iff]
    refine ⟨(M.defaultPolicy.1, M.defaultPolicy.1, Classical.choice hX), ?_, lastRoot_nonneg _⟩
    unfold feasibleTriples
    rw [mem_filter]
    exact ⟨mem_univ _, M.defaultPolicy.2, M.defaultPolicy.2⟩
  · rw [βbar, dite_eq_right hX]

theorem lastRoot_le_βbar {σ τ : X → A} {x : X} (hσ : M.IsFeasible σ) (hτ : M.IsFeasible τ) :
    lastRoot (M.Rnum σ τ x) ≤ M.βbar := by
  classical
  have hX : Nonempty X := ⟨x⟩
  rw [βbar, dite_eq_left hX, le_sup'_iff]
  refine ⟨(σ, τ, x), ?_, le_rfl⟩
  unfold feasibleTriples
  rw [mem_filter]
  exact ⟨mem_univ _, hσ, hτ⟩

/-- On `(β̄, 1)` the sign of `v_σ(·, x) − v_τ(·, x)` does not depend on the discount. -/
theorem sign_const (σ τ : X → A) (hσ : M.IsFeasible σ) (hτ : M.IsFeasible τ) (x : X)
    {β₁ β₂ : ℝ} (h1 : M.βbar < β₁) (h1u : β₁ < 1) (h2 : M.βbar < β₂) (h2u : β₂ < 1) :
    sign ((M.withDiscount β₁ (lt_of_le_of_lt M.βbar_nonneg h1) h1u).vσ σ x -
        (M.withDiscount β₁ (lt_of_le_of_lt M.βbar_nonneg h1) h1u).vσ τ x) =
      sign ((M.withDiscount β₂ (lt_of_le_of_lt M.βbar_nonneg h2) h2u).vσ σ x -
        (M.withDiscount β₂ (lt_of_le_of_lt M.βbar_nonneg h2) h2u).vσ τ x) := by
  rw [M.sign_eq (lt_of_le_of_lt M.βbar_nonneg h1) h1u σ τ x,
    M.sign_eq (lt_of_le_of_lt M.βbar_nonneg h2) h2u σ τ x]
  exact eval_sign_const (M.Rnum σ τ x)
    (lt_of_le_of_lt (M.lastRoot_le_βbar hσ hτ) h1) h1u
    (lt_of_le_of_lt (M.lastRoot_le_βbar hσ hτ) h2) h2u

end SargentStachurski.MarkovDecisionProcesses.MDP
