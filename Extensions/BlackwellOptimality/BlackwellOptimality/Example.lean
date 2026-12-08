/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import BlackwellOptimality.Blackwell

/-!
# A two-state threshold

A concrete stationary problem in which the optimal policy changes with the discount and one
policy is Blackwell optimal. The printed numerical data of Blackwell's Example 1 could not be
recovered, so this is a check of the same phenomenon, not a transcription of that example.

Two states, `true` (good) and `false`. In the good state, `true` (patient) pays 2 and stays;
`false` (impatient) pays 3 and moves to the bad state. The bad state pays 0 and returns to the
good state. The patient and impatient values cross at discount `1 / 2`.
-/

open Finset Function

namespace SargentStachurski.MarkovDecisionProcesses.MDP

def exR : Bool → Bool → ℝ
  | true, true => 2
  | true, false => 3
  | false, _ => 0

def exP : Bool → Bool → Bool → ℝ
  | true, true, true => 1
  | true, true, false => 0
  | true, false, true => 0
  | true, false, false => 1
  | false, _, true => 1
  | false, _, false => 0

noncomputable def ex : MDP Bool Bool where
  Γ _ := univ
  Γ_nonempty _ := univ_nonempty
  β := 1 / 2
  β_pos := by norm_num
  β_lt_one := by norm_num
  r := exR
  P := exP
  P_nonneg := by intro x a y; cases x <;> cases a <;> cases y <;> norm_num [exP]
  P_rowsum := by
    intro x a
    cases x <;> cases a <;> simp [exP]

theorem ex_feasible (σ : Bool → Bool) : ex.IsFeasible σ := fun _ => mem_univ _

/-- Patient in the good state: reward 2 and stay. -/
def patient : Bool → Bool := fun _ => true

/-- Impatient in the good state: reward 3, then a period of 0. -/
def impatient : Bool → Bool := fun _ => false

noncomputable def patientVal (β : ℝ) : Bool → ℝ
  | true => 2 / (1 - β)
  | false => 2 * β / (1 - β)

noncomputable def impatientVal (β : ℝ) : Bool → ℝ
  | true => 3 / (1 - β ^ 2)
  | false => 3 * β / (1 - β ^ 2)

theorem vσ_patient {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : Bool → Bool) (hσ : σ true = true) :
    (ex.withDiscount β h0 h1).vσ σ = patientVal β := by
  symm
  apply (ex.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ
  rw [IsFixedPt]
  ext x
  rw [Tσ_apply]
  have hne : 1 - β ≠ 0 := by linarith
  cases x <;>
    simp only [withDiscount, ex, exR, exP, patientVal, hσ, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring

theorem vσ_impatient {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (σ : Bool → Bool) (hσ : σ true = false) :
    (ex.withDiscount β h0 h1).vσ σ = impatientVal β := by
  symm
  apply (ex.withDiscount β h0 h1).eq_vσ_of_isFixedPt σ
  rw [IsFixedPt]
  ext x
  rw [Tσ_apply]
  have hne : 1 - β ^ 2 ≠ 0 := by nlinarith
  cases x <;>
    simp only [withDiscount, ex, exR, exP, impatientVal, hσ, Fintype.sum_bool] <;>
    field_simp [hne] <;> ring

theorem patientVal_ge (β : ℝ) (hβ : 1 / 2 ≤ β) (h1 : β < 1) (x : Bool) :
    impatientVal β x ≤ patientVal β x := by
  have hden1 : 0 < 1 - β := by linarith
  have hden2 : 0 < 1 - β ^ 2 := by nlinarith
  cases x
  · change 3 * β / (1 - β ^ 2) ≤ 2 * β / (1 - β)
    refine (div_le_div_iff₀ hden2 hden1).2 ?_
    have h3 : 3 ≤ 2 * (1 + β) := by linarith
    have hnn : 0 ≤ β * (1 - β) := by nlinarith
    calc
      3 * β * (1 - β) = 3 * (β * (1 - β)) := by ring
      _ ≤ (2 * (1 + β)) * (β * (1 - β)) := mul_le_mul_of_nonneg_right h3 hnn
      _ = 2 * β * (1 - β ^ 2) := by ring
  · change 3 / (1 - β ^ 2) ≤ 2 / (1 - β)
    refine (div_le_div_iff₀ hden2 hden1).2 ?_
    have h3 : 3 ≤ 2 * (1 + β) := by linarith
    have hnn : 0 ≤ 1 - β := by linarith
    calc
      3 * (1 - β) ≤ (2 * (1 + β)) * (1 - β) := mul_le_mul_of_nonneg_right h3 hnn
      _ = 2 * (1 - β ^ 2) := by ring

theorem impatient_better_below (β : ℝ) (h0 : 0 < β) (hβ : β < 1 / 2) :
    patientVal β true < impatientVal β true := by
  have hden1 : 0 < 1 - β := by linarith
  have hden2 : 0 < 1 - β ^ 2 := by nlinarith
  change 2 / (1 - β) < 3 / (1 - β ^ 2)
  refine (div_lt_div_iff₀ hden1 hden2).2 ?_
  have h2 : 2 * (1 + β) < 3 := by linarith
  calc
    2 * (1 - β ^ 2) = (2 * (1 + β)) * (1 - β) := by ring
    _ < 3 * (1 - β) := mul_lt_mul_of_pos_right h2 hden1

/-- The patient policy is Blackwell optimal, with threshold `1 / 2`. -/
theorem patient_isBlackwellOptimal : ex.IsBlackwellOptimal patient := by
  refine ⟨ex_feasible patient, 1 / 2, by norm_num, ?_⟩
  intro β hβ hβ1 hβ0 τ _ x
  rcases Bool.eq_false_or_eq_true (τ true) with ht | ht
  · rw [vσ_patient hβ0 hβ1 τ ht, vσ_patient hβ0 hβ1 patient rfl]
  · rw [vσ_impatient hβ0 hβ1 τ ht, vσ_patient hβ0 hβ1 patient rfl]
    exact patientVal_ge β (le_of_lt hβ) hβ1 x

end SargentStachurski.MarkovDecisionProcesses.MDP
