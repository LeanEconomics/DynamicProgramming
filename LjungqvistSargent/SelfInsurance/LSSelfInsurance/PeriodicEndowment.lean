/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.Proposition1
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sufficiency, the record-date counterexample, and the periodic endowment

Ljungqvist and Sargent (LS), §17.3.1–§17.3.2, pp. 766–767.

* `nb_sufficiency`, `nb_sufficiency_tan`: a feasible plan whose consumption is nondecreasing,
  rises only when the
  no-borrowing constraint binds, and has `β^t s_t → 0` is optimal (for `u` differentiable with
  strictly decreasing positive derivative). This gives concrete instances of `nbOptimal`.
* `nb_record_not_jump`: with `β = 1/2` and `y = (1, 0, 4, 4, …)` the optimal plan is
  `c = (2/3, 2/3, 4, 4, …)`; `x₀ = 3/2 < x₁ = 2`, so date `1` is a record date of `x_t`, yet
  consumption does not jump at date `1`. The book's claim that the jump dates "coincide with the
  dates at which `x_t` attains new highs" (p. 766) is therefore false in the direction
  record ⇒ jump (correction; the true direction is `nb_jump_is_record`).
* §17.3.2: `eq_17_3_13` (`x_even = (1 − β)∑ β^{2j} = 1/(1 + β)`, `x_odd = β/(1 + β)`),
  `nb_periodic_optimal` (constant consumption `1/(1 + β)` is optimal from date `0`),
  `nb_periodic_assets` (assets alternate between `1` and `1/(1 + β)`), `nb_periodic_limit`
  (`c̄ = sup_t x_t = 1/(1 + β)`, as Proposition 1 predicts).
-/

open Filter Topology

namespace LS.SelfInsurance

variable {u du : ℝ → ℝ}

/-- **Sufficiency** for the no-borrowing problem: a feasible plan with `c_t ≤ c_{t+1}`, which
rises only when the constraint binds (`s_t = 0`), and with `β^t s_t → 0`, is optimal. -/
theorem nb_sufficiency (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β a0 : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ}
    (hfeas : nbFeasible β a0 y c) (hmono : ∀ t, c t ≤ c (t + 1))
    (hbind : ∀ t, c t < c (t + 1) → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0)) :
    nbOptimal β a0 y u c := by
  refine ⟨hfeas, fun c' hfeas' => nb_no_improve hβ hfeas u (fun t => du (c t))
    (fun t => (hdu0 _).le) (fun t => hdu.antitone (hmono t)) (fun t h => ?_) htv c' hfeas'
    (fun t => nl_tangent u du hu hdu.antitone (c t) (c' t))⟩
  refine hbind t ((hmono t).lt_of_ne fun heq => ?_)
  rw [heq] at h
  exact lt_irrefl _ h

/-- **Sufficiency** for utilities defined on `[0, ∞)` (for instance with an Inada condition):
if `u` lies below its tangent lines `u(c) + u'(c)(x − c)` at every `c > 0` for `x ≥ 0`, with `u'`
positive and strictly decreasing on `(0, ∞)`, a feasible positive plan with nondecreasing
consumption that rises only when the constraint binds and with `β^t s_t → 0` is optimal. -/
theorem nb_sufficiency_tan (u du : ℝ → ℝ)
    (htan : ∀ c, 0 < c → ∀ x, 0 ≤ x → u x ≤ u c + du c * (x - c))
    (hdu : StrictAntiOn du (Set.Ioi 0)) (hdu0 : ∀ c, 0 < c → 0 < du c) {β a0 : ℝ} (hβ : 0 < β)
    {y c : ℕ → ℝ} (hfeas : nbFeasible β a0 y c) (hpos : ∀ t, 0 < c t)
    (hmono : ∀ t, c t ≤ c (t + 1)) (hbind : ∀ t, c t < c (t + 1) → nbSav β a0 y c t = 0)
    (htv : Tendsto (fun t => β ^ t * nbSav β a0 y c t) atTop (𝓝 0)) :
    nbOptimal β a0 y u c := by
  refine ⟨hfeas, fun c' hfeas' => nb_no_improve hβ hfeas u (fun t => du (c t))
    (fun t => (hdu0 _ (hpos t)).le)
    (fun t => hdu.antitoneOn (Set.mem_Ioi.2 (hpos t)) (Set.mem_Ioi.2 (hpos (t + 1))) (hmono t))
    (fun t h => ?_) htv c' hfeas' (fun t => htan (c t) (hpos t) (c' t) (hfeas' t).1)⟩
  refine hbind t ((hmono t).lt_of_ne fun heq => ?_)
  rw [heq] at h
  exact lt_irrefl _ h

/-- The endowment `(1, 0, 4, 4, …)` of the counterexample. -/
def nbCexIncome (t : ℕ) : ℝ := if t = 0 then 1 else if t = 1 then 0 else 4

/-- The consumption plan `(2/3, 2/3, 4, 4, …)` of the counterexample. -/
noncomputable def nbCexCons (t : ℕ) : ℝ := if t ≤ 1 then 2 / 3 else 4

theorem nb_cex_sav (t : ℕ) : nbSav (1 / 2) (nbCexIncome 0) nbCexIncome nbCexCons (t + 1) = 0 := by
  induction t with
  | zero => simp [nbSav, nbCexIncome, nbCexCons]; norm_num
  | succ t ih =>
    rw [nb_sav_succ, ih]
    have h3 : ¬ t + 1 + 1 ≤ 1 := by omega
    simp [nbCexIncome, nbCexCons, h3]

theorem nb_cex_debtLimit :
    nlDebtLimit (1 / 2) nbCexIncome 0 = 3 ∧ nlDebtLimit (1 / 2) nbCexIncome 1 = 4 := by
  have hy0 : ∀ t, 0 ≤ nbCexIncome t := fun t => by
    unfold nbCexIncome; split_ifs <;> norm_num
  have hyY : ∀ t, nbCexIncome t ≤ 4 := fun t => by
    unfold nbCexIncome; split_ifs <;> norm_num
  have h2 : nlDebtLimit (1 / 2) nbCexIncome 2 = 8 := by
    unfold nlDebtLimit
    have : ∀ j : ℕ, (1 / 2 : ℝ) ^ j * nbCexIncome (2 + j) = (1 / 2) ^ j * 4 := fun j => by
      have h2 : 2 + j ≠ 1 := by omega
      simp [nbCexIncome, h2]
    rw [tsum_congr this, tsum_mul_right, tsum_geometric_two]
    norm_num
  have e1 := eq_17_3_3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy0 hyY 1
  have e0 := eq_17_3_3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hy0 hyY 0
  rw [h2] at e1
  simp only [nbCexIncome, one_ne_zero, ↓reduceIte] at e1
  rw [e1] at e0
  simp only [nbCexIncome, ↓reduceIte] at e0
  refine ⟨?_, ?_⟩
  · rw [e0]; norm_num
  · rw [e1]; norm_num

/-- LS, p. 766, corrected: **record dates need not be jump dates.** With `β = 1/2` and
`y = (1, 0, 4, 4, …)`, the plan `c = (2/3, 2/3, 4, 4, …)` is optimal for every admissible `u`;
`x₁ = 2 > x₀ = 3/2` (so date `1` is a record date of `x_t`), but `c₀ = c₁`. -/
theorem nb_record_not_jump (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) :
    nbOptimal (1 / 2) (nbCexIncome 0) nbCexIncome u nbCexCons ∧
      nbAnnuity (1 / 2) nbCexIncome 0 < nbAnnuity (1 / 2) nbCexIncome 1 ∧
      nbCexCons 0 = nbCexCons 1 := by
  have hsav : ∀ t, nbSav (1 / 2) (nbCexIncome 0) nbCexIncome nbCexCons t =
      if t = 0 then 1 / 3 else 0 := fun t => by
    cases t with
    | zero => simp [nbSav, nbCexIncome, nbCexCons]; norm_num
    | succ t => rw [nb_cex_sav]; simp
  refine ⟨nb_sufficiency hu hdu hdu0 (by norm_num) (fun t => ⟨?_, ?_⟩) (fun t => ?_)
    (fun t h => ?_) ?_, ?_, ?_⟩
  · unfold nbCexCons; split_ifs <;> norm_num
  · rw [hsav]; split_ifs <;> norm_num
  · unfold nbCexCons; split_ifs <;> first | omega | norm_num
  · rw [hsav]
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp [nbCexCons] at h
    · simp [h0.ne']
  · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    simp only [hsav, show t ≠ 0 by omega, ↓reduceIte, mul_zero]
  · unfold nbAnnuity; rw [nb_cex_debtLimit.1, nb_cex_debtLimit.2]; norm_num
  · simp [nbCexCons]

/-- The periodic endowment of LS §17.3.2: `1` in even periods, `0` in odd periods. -/
noncomputable def nbPeriodic (t : ℕ) : ℝ := if Even t then 1 else 0

theorem nb_periodic_debtLimit {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (k : ℕ) :
    nlDebtLimit β nbPeriodic (2 * k) = 1 / (1 - β ^ 2) ∧
      nlDebtLimit β nbPeriodic (2 * k + 1) = β / (1 - β ^ 2) := by
  have hy0 : ∀ t, 0 ≤ nbPeriodic t := fun t => by unfold nbPeriodic; split_ifs <;> norm_num
  have hyY : ∀ t, nbPeriodic t ≤ 1 := fun t => by unfold nbPeriodic; split_ifs <;> norm_num
  have hper : ∀ t, nlDebtLimit β nbPeriodic (t + 2) = nlDebtLimit β nbPeriodic t := fun t => by
    unfold nlDebtLimit
    refine tsum_congr fun j => ?_
    unfold nbPeriodic
    have : Even (t + 2 + j) ↔ Even (t + j) := by
      rw [show t + 2 + j = t + j + 2 by ring, Nat.even_add]; simp
    simp only [this]
  have hrec := eq_17_3_3 hβ.le hβ1 hy0 hyY
  have hD0 : nlDebtLimit β nbPeriodic 0 = 1 / (1 - β ^ 2) := by
    have e0 := hrec 0
    have e1 := hrec 1
    rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, hper 0] at e1
    have hy0' : nbPeriodic 0 = 1 := by simp [nbPeriodic]
    have hy1' : nbPeriodic 1 = 0 := by simp [nbPeriodic]
    rw [hy1', zero_add] at e1
    rw [hy0', show (0 : ℕ) + 1 = 1 by rfl, e1] at e0
    have h2 : 1 - β ^ 2 ≠ 0 := by nlinarith
    field_simp
    linarith
  have hD1 : nlDebtLimit β nbPeriodic 1 = β / (1 - β ^ 2) := by
    have e1 := hrec 1
    rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, hper 0, hD0] at e1
    simp only [nbPeriodic, Nat.not_even_one, ↓reduceIte, zero_add] at e1
    rw [e1]; ring
  induction k with
  | zero => exact ⟨by simpa using hD0, by simpa using hD1⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, hper]; exact ih.1
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, hper]; exact ih.2

/-- LS, (17.3.13a,b), p. 767: for the periodic endowment `x_t = 1/(1 + β)` in even periods,
which is `(1 − β)∑_j β^{2j}`, and `x_t = β/(1 + β)` in odd periods. -/
theorem eq_17_3_13 {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (t : ℕ) :
    (1 - β) * ∑' j : ℕ, β ^ (2 * j) = 1 / (1 + β) ∧
      nbAnnuity β nbPeriodic t = if Even t then 1 / (1 + β) else β / (1 + β) := by
  have h1 : 1 + β ≠ 0 := by linarith
  have h2 : 1 - β ≠ 0 := by linarith
  have h3 : 1 - β ^ 2 ≠ 0 := by nlinarith
  have hfac : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
  refine ⟨?_, ?_⟩
  · have : ∀ j : ℕ, β ^ (2 * j) = (β ^ 2) ^ j := fun j => by rw [pow_mul]
    rw [tsum_congr this, tsum_geometric_of_lt_one (by positivity) (by nlinarith), hfac]
    field_simp
  · unfold nbAnnuity
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
    · have he : Even (2 * k) := even_two_mul k
      rw [(nb_periodic_debtLimit hβ hβ1 k).1, hfac]
      simp only [he, ↓reduceIte]
      field_simp
    · have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)
      rw [(nb_periodic_debtLimit hβ hβ1 k).2, hfac]
      simp only [he, ↓reduceIte]
      field_simp

theorem nb_periodic_sav {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * k) = β / (1 + β) ∧
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * k + 1) = 0 := by
  have h1 : 1 + β ≠ 0 := by linarith
  have hb : β ≠ 0 := hβ.ne'
  have hodd : ∀ j, nbPeriodic (2 * j + 1) = 0 := fun j => by
    simp [nbPeriodic, Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)]
  have hev : ∀ j, nbPeriodic (2 * j) = 1 := fun j => by simp [nbPeriodic]
  have hstep : ∀ j, nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * j) =
      β / (1 + β) →
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * j + 1) = 0 := fun j h => by
    rw [nb_sav_succ, h, hodd]
    field_simp
    ring
  induction k with
  | zero =>
    have h0 : nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) 0 = β / (1 + β) := by
      have hz : Even (0 : ℕ) := ⟨0, rfl⟩
      simp only [nbSav, nbPeriodic, hz, ↓reduceIte]
      field_simp
      ring
    exact ⟨by simpa using h0, hstep 0 (by simpa using h0)⟩
  | succ k ih =>
    have h : nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) (2 * (k + 1)) =
        β / (1 + β) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, nb_sav_succ, ih.2,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hev]
      field_simp
      ring
    exact ⟨h, hstep (k + 1) h⟩

/-- LS, §17.3.2, p. 767: for the periodic endowment the constant plan `c̄ = 1/(1 + β)` from date
`0` on is optimal. -/
theorem nb_periodic_optimal (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du)
    (hdu0 : ∀ c, 0 < du c) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    nbOptimal β (nbPeriodic 0) nbPeriodic u (fun _ => 1 / (1 + β)) := by
  have hs : ∀ t, 0 ≤ nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t ∧
      nbSav β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t ≤ 1 := fun t => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
    · rw [(nb_periodic_sav hβ k).1]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    · rw [(nb_periodic_sav hβ k).2]; norm_num
  refine nb_sufficiency hu hdu hdu0 hβ (fun t => ⟨by positivity, (hs t).1⟩) (fun t => le_rfl)
    (fun t h => absurd h (lt_irrefl _)) ?_
  refine squeeze_zero (fun t => mul_nonneg (pow_pos hβ t).le (hs t).1) (fun t => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1)
  have := mul_le_mul_of_nonneg_left (hs t).2 (pow_pos hβ t).le
  linarith

/-- LS, §17.3.2, p. 767: under the optimal plan assets `a_t` alternate between `1` (even
periods) and `1/(1 + β)` (odd periods). -/
theorem nb_periodic_assets {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    nbAssets β (nbPeriodic 0) nbPeriodic (fun _ => 1 / (1 + β)) t =
      if Even t then 1 else 1 / (1 + β) := by
  have h1 : 1 + β ≠ 0 := by linarith
  unfold nbAssets
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' t
  · rw [(nb_periodic_sav hβ k).1]
    simp only [even_two_mul k, ↓reduceIte]
    field_simp
    ring
  · rw [(nb_periodic_sav hβ k).2]
    simp only [Nat.not_even_iff_odd.2 (odd_two_mul_add_one k), ↓reduceIte]
    ring

/-- LS, §17.3.2, p. 767: `c̄ = sup_t x_t = 1/(1 + β)`, in agreement with Proposition 1. -/
theorem nb_periodic_limit {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) :
    (⨆ t, nbAnnuity β nbPeriodic t) = 1 / (1 + β) := by
  have h1 : 0 < 1 + β := by linarith
  have hle : ∀ t, nbAnnuity β nbPeriodic t ≤ 1 / (1 + β) := fun t => by
    rw [(eq_17_3_13 hβ hβ1 t).2]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right hβ1.le h1.le
  refine le_antisymm (ciSup_le hle) ?_
  have h0 := (eq_17_3_13 hβ hβ1 0).2
  have hz : Even (0 : ℕ) := ⟨0, rfl⟩
  simp only [hz, ↓reduceIte] at h0
  rw [← h0]
  exact le_ciSup ⟨_, by rintro _ ⟨t, rfl⟩; exact hle t⟩ 0

end LS.SelfInsurance
