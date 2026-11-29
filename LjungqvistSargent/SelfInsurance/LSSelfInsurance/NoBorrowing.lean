/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.NaturalLimit
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The no-borrowing constraint under certainty: Proposition 1

Ljungqvist and Sargent (LS), §17.2 and §17.3.1–§17.3.2, pp. 760, 763–767. The endowment
`y_t ∈ [0, Y]` is known, `β ∈ (0, 1)`, `1 + r = β⁻¹`, assets including current income evolve
as `a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` (17.2.2), `a₀ = y₀`, and the consumer must keep
`0 ≤ c_t ≤ a_t`. A plan is described by its consumption sequence; its end-of-period savings
`s_t = a_t − c_t` are `nbSav` (with `s_t ≥ 0` the no-borrowing constraint).

Optimality (`nbOptimal`) is the weakest notion the book's arguments use: no feasible plan that
changes consumption at finitely many dates raises `∑_{t<T} β^t u(c_t)` (`nbImproves`). Every
plan optimal in a stronger sense (larger total discounted utility) is optimal in this sense, so
the necessity results below apply to them.

* `eq_17_2_2`: the asset recursion; `nb_budget_sum`: (17.2.2) solved forward.
* `eq_17_3_8`, `nb_conditions_ab`: the first-order conditions (17.3.8) and conditions (a)/(b):
  consumption never falls, and it rises only when the no-borrowing constraint binds, in which
  case next period's assets equal next period's income (by two-date perturbations).
* `nb_sav_small`: the book's `c^ε` construction: savings cannot stay above `ε(1 + r)^{t−τ}`.
* `eq_17_3_9`, `eq_17_3_10`: the present-value identities `∑_j β^j c_{t+j} = a_t + ∑_{j≥1}
  β^j y_{t+j}`, and `= ∑_{j≥0} β^j y_{t+j}` at dates with `a_t = y_t`.
* `nbAnnuity`, `eq_17_3_11`: `x_t`, the annuity value of the income tail.
* **Proposition 1** (`proposition_1`): optimal consumption is nondecreasing, bounded by
  `x̄ = sup_t x_t`, and converges to `x̄`.
* `nb_jump_is_record`: every date at which consumption jumps is a date at which `x_t` attains a
  new high; `nb_record_not_jump`: the converse, printed on p. 766, is false.
* `nb_no_improve`, `nb_sufficiency`: a feasible plan with nondecreasing consumption that rises
  only when the constraint binds and with `β^t s_t → 0` is optimal (the converse used to
  verify the examples).
* §17.3.2 (`eq_17_3_13`, `nb_periodic_optimal`, `nb_periodic_assets`): the periodic endowment,
  `x_even = 1/(1 + β)`, `x_odd = β/(1 + β)`, `c̄ = 1/(1 + β)` from date `0` on, with assets
  alternating between `1` and `1/(1 + β)`.

**Departures.** (1) `u : ℝ → ℝ` is differentiable on `ℝ` with strictly decreasing positive
derivative (the case where `c ≥ 0` is imposed; an Inada condition is not needed). (2) The book's
statement that the jump dates "coincide with" the record dates of `x_t` holds in one direction
only (`nb_jump_is_record`, `nb_record_not_jump`). (3) The book's proof of `c̄ ≤ x̄` iterates the
budget to a finite date; here it is (17.3.10) at the last binding date, which needs the
transversality `liminf β^t s_t = 0` proved in `nb_sav_small`.
-/

open Filter Topology

namespace LS.SelfInsurance

/-- End-of-period savings `s_t = a_t − c_t` of the consumption plan `c` with initial assets
`a₀`: `s₀ = a₀ − c₀`, `s_{t+1} = β⁻¹ s_t + y_{t+1} − c_{t+1}`. -/
noncomputable def nbSav (β a0 : ℝ) (y c : ℕ → ℝ) : ℕ → ℝ
  | 0 => a0 - c 0
  | t + 1 => β⁻¹ * nbSav β a0 y c t + y (t + 1) - c (t + 1)

/-- Beginning-of-period assets including current income, `a_t = s_t + c_t`. -/
noncomputable def nbAssets (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) : ℝ := nbSav β a0 y c t + c t

/-- A plan is feasible if `c_t ≥ 0` and savings `a_t − c_t` are nonnegative at every date. -/
def nbFeasible (β a0 : ℝ) (y c : ℕ → ℝ) : Prop := ∀ t, 0 ≤ c t ∧ 0 ≤ nbSav β a0 y c t

/-- `c'` improves on `c` by changing consumption at finitely many dates. -/
def nbImproves (β : ℝ) (u : ℝ → ℝ) (c c' : ℕ → ℝ) : Prop :=
  ∃ T, (∀ t, T ≤ t → c' t = c t) ∧
    ∑ t ∈ Finset.range T, β ^ t * u (c t) < ∑ t ∈ Finset.range T, β ^ t * u (c' t)

/-- An optimal plan: feasible, and no feasible plan improves on it. -/
def nbOptimal (β a0 : ℝ) (y : ℕ → ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) : Prop :=
  nbFeasible β a0 y c ∧ ∀ c', nbFeasible β a0 y c' → ¬ nbImproves β u c c'

/-- The annuity value `x_t = (1 − β) ∑_j β^j y_{t+j}` of the income tail, LS (17.3.11). -/
noncomputable def nbAnnuity (β : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ := (1 - β) * nlDebtLimit β y t

/-- LS, (17.2.2), p. 760: `a₀` is the initial asset level and
`a_{t+1} = (1 + r)(a_t − c_t) + y_{t+1}` with `1 + r = β⁻¹`. -/
theorem eq_17_2_2 (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbAssets β a0 y c 0 = a0 ∧
      nbAssets β a0 y c (t + 1) = β⁻¹ * (nbAssets β a0 y c t - c t) + y (t + 1) := by
  refine ⟨by simp [nbAssets, nbSav], ?_⟩
  simp only [nbAssets, nbSav]
  ring

/-- LS, (17.3.11), p. 765: with `β(1 + r) = 1`, the book's
`x_t = (r/(1 + r)) ∑_{j ≥ t} (1 + r)^{t − j} y_j` is `nbAnnuity`. -/
theorem eq_17_3_11 {β r : ℝ} (hr : -1 < r) (hβr : β * (1 + r) = 1) (y : ℕ → ℝ) (t : ℕ) :
    r / (1 + r) * ∑' j, ((1 + r)⁻¹) ^ j * y (t + j) = nbAnnuity β y t := by
  have h1 : (1 + r) ≠ 0 := by linarith
  have hβ : β = (1 + r)⁻¹ := eq_inv_of_mul_eq_one_left hβr
  have h2 : r / (1 + r) = 1 - β := by rw [hβ]; field_simp; ring
  unfold nbAnnuity nlDebtLimit
  rw [h2, ← hβ]

theorem nb_sav_succ (β a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbSav β a0 y c (t + 1) = β⁻¹ * nbSav β a0 y c t + y (t + 1) - c (t + 1) := rfl

/-- At a date `t + 1` the constraint bound at `t` (`s_t = 0`) exactly when `a_{t+1} = y_{t+1}`
(for `β > 0`). -/
theorem nb_assets_eq_income_iff {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (t : ℕ) :
    nbAssets β a0 y c (t + 1) = y (t + 1) ↔ nbSav β a0 y c t = 0 := by
  simp only [nbAssets, nbSav]
  constructor
  · intro h
    have : β⁻¹ * nbSav β a0 y c t = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (inv_ne_zero hβ.ne')
    · exact h1
  · intro h; rw [h]; ring

/-- (17.2.2) solved forward: `∑_{j ≤ n} β^j c_{t+j} = a_t + ∑_{j<n} β^{j+1} y_{t+j+1} −
β^n s_{t+n}`. -/
theorem nb_budget_sum {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (t n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), β ^ j * c (t + j) = nbAssets β a0 y c t +
      ∑ j ∈ Finset.range n, β ^ (j + 1) * y (t + j + 1) - β ^ n * nbSav β a0 y c (t + n) := by
  induction n with
  | zero => simp [nbAssets]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, show t + (n + 1) = t + n + 1 by ring,
      nb_sav_succ]
    have hb : β ≠ 0 := hβ.ne'
    rw [pow_succ]
    field_simp
    ring

/-- Savings differences: `s'_{t+1} − s_{t+1} = β⁻¹(s'_t − s_t) − (c'_{t+1} − c_{t+1})`. -/
theorem nb_sav_diff_succ (β a0 : ℝ) (y c c' : ℕ → ℝ) (t : ℕ) :
    nbSav β a0 y c' (t + 1) - nbSav β a0 y c (t + 1) =
      β⁻¹ * (nbSav β a0 y c' t - nbSav β a0 y c t) - (c' (t + 1) - c (t + 1)) := by
  simp only [nbSav]; ring

/-- The two-date perturbation of the plan `c`: consume `ε` less at `τ` and `β⁻¹ε` more at
`τ + 1`. -/
noncomputable def nbTwoDate (β : ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  if t = τ then c t - ε else if t = τ + 1 then c t + β⁻¹ * ε else c t

/-- The two-date perturbation raises savings by `ε` at `τ` and leaves them unchanged otherwise. -/
theorem nb_twoDate_sav {β : ℝ} (hβ : 0 < β) (a0 : ℝ) (y c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) :
    nbSav β a0 y (nbTwoDate β c τ ε) t = nbSav β a0 y c t + if t = τ then ε else 0 := by
  have hb : β ≠ 0 := hβ.ne'
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simp only [nbSav, nbTwoDate, ↓reduceIte]; ring
    · have h0 : (0 : ℕ) ≠ τ := by omega
      simp [nbSav, nbTwoDate, h0]
  | succ t ih =>
    have hd := nb_sav_diff_succ β a0 y c (nbTwoDate β c τ ε) t
    have key : nbSav β a0 y (nbTwoDate β c τ ε) (t + 1) - nbSav β a0 y c (t + 1) =
        if t + 1 = τ then ε else 0 := by
      rw [hd, ih]
      by_cases h1 : t + 1 = τ
      · have h2 : t ≠ τ := by omega
        have e : nbTwoDate β c τ ε (t + 1) = c (t + 1) - ε := by
          simp only [nbTwoDate, h1, ↓reduceIte]
        rw [e]
        simp only [h1, h2, ↓reduceIte]
        ring
      · by_cases h3 : t = τ
        · have h5 : τ + 1 ≠ τ := by omega
          subst h3
          have e : nbTwoDate β c t ε (t + 1) = c (t + 1) + β⁻¹ * ε := by
            simp only [nbTwoDate, h5, ↓reduceIte]
          rw [e]
          simp only [h5, ↓reduceIte]
          ring
        · have h4 : t + 1 ≠ τ + 1 := by omega
          have e : nbTwoDate β c τ ε (t + 1) = c (t + 1) := by
            simp only [nbTwoDate, h1, h4, ↓reduceIte]
          rw [e]
          simp only [h1, h3, ↓reduceIte]
          ring
    linarith

/-- The utility gain of the two-date perturbation over the first `τ + 2` periods. -/
theorem nb_twoDate_gain (β : ℝ) (u : ℝ → ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) :
    ∑ t ∈ Finset.range (τ + 2), β ^ t * u (nbTwoDate β c τ ε t) -
        ∑ t ∈ Finset.range (τ + 2), β ^ t * u (c t) =
      β ^ τ * (u (c τ - ε) - u (c τ)) + β ^ (τ + 1) * (u (c (τ + 1) + β⁻¹ * ε) - u (c (τ + 1)))
      := by
  have hrest : ∑ t ∈ Finset.range τ, β ^ t * u (nbTwoDate β c τ ε t) =
      ∑ t ∈ Finset.range τ, β ^ t * u (c t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : t ≠ τ := by have := Finset.mem_range.1 ht; omega
    have h2 : t ≠ τ + 1 := by have := Finset.mem_range.1 ht; omega
    simp [nbTwoDate, h1, h2]
  have e1 : nbTwoDate β c τ ε τ = c τ - ε := by simp [nbTwoDate]
  have e2 : nbTwoDate β c τ ε (τ + 1) = c (τ + 1) + β⁻¹ * ε := by simp [nbTwoDate]
  rw [show τ + 2 = τ + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, hrest, e1, e2]
  ring

/-- The two-date perturbation agrees with `c` from `τ + 2` on. -/
theorem nb_twoDate_eq (β : ℝ) (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) (ht : τ + 2 ≤ t) :
    nbTwoDate β c τ ε t = c t := by
  have h1 : t ≠ τ := by omega
  have h2 : t ≠ τ + 1 := by omega
  simp [nbTwoDate, h1, h2]

/-- Standing hypotheses on utility used in this module: `u` differentiable on `ℝ` with
derivative `du`, which is strictly decreasing and positive. -/
theorem nb_utility_example :
    (∀ c, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-c)) c) ∧
      StrictAnti (fun c => Real.exp (-c)) ∧ ∀ c, 0 < Real.exp (-c) := by
  refine ⟨fun c => ?_, fun a b hab => Real.exp_lt_exp.2 (by linarith), fun c => Real.exp_pos _⟩
  convert ((hasDerivAt_neg c).exp).neg using 1
  ring

variable {u du : ℝ → ℝ}

/-- LS, p. 764: **consumption never falls** along an optimal path (a two-date perturbation
`c_t − ε`, `c_{t+1} + (1 + r)ε` improves on a falling path). -/
theorem nb_cons_mono (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) : c t ≤ c (t + 1) := by
  by_contra hlt
  push Not at hlt
  have hc1 := (hopt.1 (t + 1)).1
  set ε := (c t - c (t + 1)) / (2 * (β⁻¹ + 1)) with hε
  have hb1 : 0 < β⁻¹ := inv_pos.2 hβ
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  have hεk : (β⁻¹ + 1) * ε = (c t - c (t + 1)) / 2 := by
    rw [hε]; field_simp
  have hεle : ε ≤ (c t - c (t + 1)) / 2 := by nlinarith
  refine hopt.2 (nbTwoDate β c t ε) (fun s => ⟨?_, ?_⟩) ⟨t + 2, nb_twoDate_eq β c t ε, ?_⟩
  · by_cases h1 : s = t
    · subst h1; simp only [nbTwoDate, ↓reduceIte]; linarith
    · by_cases h2 : s = t + 1
      · subst h2; simp only [nbTwoDate, h1, ↓reduceIte]
        have := mul_pos hb1 hεpos; linarith
      · simp only [nbTwoDate, h1, h2, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_twoDate_sav hβ]
    have := (hopt.1 s).2
    split_ifs <;> linarith
  · have hg := nb_twoDate_gain β u c t ε
    have t1 := nl_tangent u du hu hdu.antitone (c t - ε) (c t)
    have t2 := nl_tangent u du hu hdu.antitone (c (t + 1) + β⁻¹ * ε) (c (t + 1))
    have hlt2 : c (t + 1) + β⁻¹ * ε < c t - ε := by nlinarith
    have hd := hdu hlt2
    have hβt : 0 < β ^ t := pow_pos hβ t
    have hpow : β ^ (t + 1) * β⁻¹ = β ^ t := by rw [pow_succ]; field_simp
    have key : 0 < β ^ t * (u (c t - ε) - u (c t)) +
        β ^ (t + 1) * (u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1))) := by
      have e1 : u (c t) - u (c t - ε) ≤ du (c t - ε) * ε := by nlinarith
      have e2 : du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε) ≤
          u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1)) := by nlinarith
      have e3 : β ^ (t + 1) * (du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε)) =
          β ^ t * (du (c (t + 1) + β⁻¹ * ε) * ε) := by
        rw [← hpow]; ring
      have e4 : β ^ (t + 1) * (du (c (t + 1) + β⁻¹ * ε) * (β⁻¹ * ε)) ≤
          β ^ (t + 1) * (u (c (t + 1) + β⁻¹ * ε) - u (c (t + 1))) :=
        mul_le_mul_of_nonneg_left e2 (pow_pos hβ _).le
      have e5 : β ^ t * (u (c t) - u (c t - ε)) ≤ β ^ t * (du (c t - ε) * ε) :=
        mul_le_mul_of_nonneg_left e1 hβt.le
      have e6 : 0 < β ^ t * ((du (c (t + 1) + β⁻¹ * ε) - du (c t - ε)) * ε) :=
        mul_pos hβt (mul_pos (by linarith) hεpos)
      nlinarith
    linarith

/-- LS, p. 764: consumption rises from `t` to `t + 1` only if the no-borrowing constraint
binds at `t` (`s_t = 0`); otherwise the reverse perturbation improves on the path. -/
theorem nb_sav_zero_of_lt (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ)
    (hlt : c t < c (t + 1)) : nbSav β a0 y c t = 0 := by
  have hs0 := (hopt.1 t).2
  by_contra hne
  have hspos : 0 < nbSav β a0 y c t := lt_of_le_of_ne hs0 (Ne.symm hne)
  have hct := (hopt.1 t).1
  have hb1 : 0 < β⁻¹ := inv_pos.2 hβ
  set δ := (c (t + 1) - c t) / (2 * (β⁻¹ + 1)) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  have hδk : (β⁻¹ + 1) * δ = (c (t + 1) - c t) / 2 := by rw [hδ]; field_simp
  set ε := min (nbSav β a0 y c t) δ with hεdef
  have hεpos : 0 < ε := lt_min hspos hδpos
  have hεs : ε ≤ nbSav β a0 y c t := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hεk : (β⁻¹ + 1) * ε ≤ (c (t + 1) - c t) / 2 := by
    rw [← hδk]; exact mul_le_mul_of_nonneg_left hεδ (by positivity)
  refine hopt.2 (nbTwoDate β c t (-ε)) (fun s => ⟨?_, ?_⟩)
    ⟨t + 2, nb_twoDate_eq β c t (-ε), ?_⟩
  · by_cases h1 : s = t
    · subst h1; simp only [nbTwoDate, ↓reduceIte]; linarith
    · by_cases h2 : s = t + 1
      · subst h2; simp only [nbTwoDate, h1, ↓reduceIte]
        nlinarith
      · simp only [nbTwoDate, h1, h2, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_twoDate_sav hβ]
    have := (hopt.1 s).2
    split_ifs with h
    · subst h; linarith
    · linarith
  · have hg := nb_twoDate_gain β u c t (-ε)
    have t1 := nl_tangent u du hu hdu.antitone (c t + ε) (c t)
    have t2 := nl_tangent u du hu hdu.antitone (c (t + 1) - β⁻¹ * ε) (c (t + 1))
    have hlt2 : c t + ε < c (t + 1) - β⁻¹ * ε := by nlinarith
    have hd := hdu hlt2
    have hβt : 0 < β ^ t := pow_pos hβ t
    have hpow : β ^ (t + 1) * β⁻¹ = β ^ t := by rw [pow_succ]; field_simp
    have e0 : c t - -ε = c t + ε := by ring
    have e0' : c (t + 1) + β⁻¹ * -ε = c (t + 1) - β⁻¹ * ε := by ring
    rw [e0, e0'] at hg
    have key : 0 < β ^ t * (u (c t + ε) - u (c t)) +
        β ^ (t + 1) * (u (c (t + 1) - β⁻¹ * ε) - u (c (t + 1))) := by
      have e1 : du (c t + ε) * ε ≤ u (c t + ε) - u (c t) := by nlinarith
      have e2 : u (c (t + 1)) - u (c (t + 1) - β⁻¹ * ε) ≤
          du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε) := by nlinarith
      have e3 : β ^ (t + 1) * (du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε)) =
          β ^ t * (du (c (t + 1) - β⁻¹ * ε) * ε) := by
        rw [← hpow]; ring
      have e4 : β ^ (t + 1) * (u (c (t + 1)) - u (c (t + 1) - β⁻¹ * ε)) ≤
          β ^ (t + 1) * (du (c (t + 1) - β⁻¹ * ε) * (β⁻¹ * ε)) :=
        mul_le_mul_of_nonneg_left e2 (pow_pos hβ _).le
      have e5 : β ^ t * (du (c t + ε) * ε) ≤ β ^ t * (u (c t + ε) - u (c t)) :=
        mul_le_mul_of_nonneg_left e1 hβt.le
      have e6 : 0 < β ^ t * ((du (c t + ε) - du (c (t + 1) - β⁻¹ * ε)) * ε) :=
        mul_pos hβt (mul_pos (by linarith) hεpos)
      nlinarith
    linarith

/-- LS, (17.3.8), p. 763: along an optimal path `u'(c_t) ≥ u'(c_{t+1})`, with equality if
`c_t < a_t`. -/
theorem eq_17_3_8 (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    du (c (t + 1)) ≤ du (c t) ∧ (c t < nbAssets β a0 y c t → du (c t) = du (c (t + 1))) := by
  have hm := nb_cons_mono hu hdu hβ hopt t
  refine ⟨hdu.antitone hm, fun hlt => ?_⟩
  rcases hm.lt_or_eq with h | h
  · have := nb_sav_zero_of_lt hu hdu hβ hopt t h
    simp only [nbAssets, this, zero_add] at hlt
    exact absurd hlt (lt_irrefl _)
  · rw [h]

/-- LS, p. 764, conditions (a)/(b): along an optimal path, either `c_t = c_{t+1}`, or
`c_t < c_{t+1}` with `c_t = a_t` and hence `a_{t+1} = y_{t+1}`. -/
theorem nb_conditions_ab (hu : ∀ c, HasDerivAt u (du c) c) (hdu : StrictAnti du) {β a0 : ℝ}
    (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (t : ℕ) :
    c t = c (t + 1) ∨ (c t < c (t + 1) ∧ c t = nbAssets β a0 y c t ∧
      nbAssets β a0 y c (t + 1) = y (t + 1)) := by
  rcases (nb_cons_mono hu hdu hβ hopt t).lt_or_eq with h | h
  · have hs := nb_sav_zero_of_lt hu hdu hβ hopt t h
    refine Or.inr ⟨h, by simp [nbAssets, hs], (nb_assets_eq_income_iff hβ a0 y c t).2 hs⟩
  · exact Or.inl h

/-- The one-date perturbation: consume `ε` more at `τ`. -/
noncomputable def nbBump (c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) : ℝ :=
  if t = τ then c t + ε else c t

/-- The one-date perturbation lowers savings by `ε β^{-(t−τ)}` from `τ` on. -/
theorem nb_bump_sav {β : ℝ} (a0 : ℝ) (y c : ℕ → ℝ) (τ : ℕ) (ε : ℝ) (t : ℕ) :
    nbSav β a0 y (nbBump c τ ε) t =
      nbSav β a0 y c t - if τ ≤ t then ε * (β⁻¹) ^ (t - τ) else 0 := by
  induction t with
  | zero =>
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simp only [nbSav, nbBump, ↓reduceIte, le_refl, Nat.sub_self, pow_zero]; ring
    · have h0 : (0 : ℕ) ≠ τ := by omega
      have h' : ¬ τ ≤ 0 := by omega
      simp [nbSav, nbBump, h0, h']
  | succ t ih =>
    have hd := nb_sav_diff_succ β a0 y c (nbBump c τ ε) t
    have key : nbSav β a0 y (nbBump c τ ε) (t + 1) - nbSav β a0 y c (t + 1) =
        -(if τ ≤ t + 1 then ε * (β⁻¹) ^ (t + 1 - τ) else 0) := by
      rw [hd, ih]
      by_cases h1 : t + 1 = τ
      · have h2 : ¬ τ ≤ t := by omega
        have h3 : τ ≤ t + 1 := by omega
        have e : nbBump c τ ε (t + 1) = c (t + 1) + ε := by simp only [nbBump, h1, ↓reduceIte]
        rw [e, show t + 1 - τ = 0 by omega]
        simp only [h2, h3, ↓reduceIte]
        ring
      · have e : nbBump c τ ε (t + 1) = c (t + 1) := by simp only [nbBump, h1, ↓reduceIte]
        rw [e]
        by_cases h2 : τ ≤ t
        · have h3 : τ ≤ t + 1 := by omega
          simp only [h2, h3, ↓reduceIte]
          rw [show t + 1 - τ = (t - τ) + 1 by omega, pow_succ]
          ring
        · have h3 : ¬ τ ≤ t + 1 := by omega
          simp only [h2, h3, ↓reduceIte]
          ring
    linarith

/-- LS, p. 766, the construction of `c^ε`: along an optimal path, savings cannot stay above
`ε(1 + r)^{t−τ}` at all dates `t ≥ τ` (else consuming `ε` more at `τ` is feasible and better). -/
theorem nb_sav_small (hu : ∀ c, HasDerivAt u (du c) c) (hdu0 : ∀ c, 0 < du c)
    {β a0 : ℝ} (hβ : 0 < β) {y c : ℕ → ℝ} (hopt : nbOptimal β a0 y u c) (τ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t, τ ≤ t ∧ nbSav β a0 y c t < ε * (β⁻¹) ^ (t - τ) := by
  by_contra hcon
  push Not at hcon
  have hstrict : StrictMono u := strictMono_of_hasDerivAt_pos hu hdu0
  refine hopt.2 (nbBump c τ ε) (fun s => ⟨?_, ?_⟩) ⟨τ + 1, fun t ht => ?_, ?_⟩
  · by_cases h : s = τ
    · subst h; simp only [nbBump, ↓reduceIte]; linarith [(hopt.1 s).1]
    · simp only [nbBump, h, ↓reduceIte]; exact (hopt.1 s).1
  · rw [nb_bump_sav]
    split_ifs with h
    · linarith [hcon s h]
    · linarith [(hopt.1 s).2]
  · have : t ≠ τ := by omega
    simp [nbBump, this]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ t ∈ Finset.range τ, β ^ t * u (nbBump c τ ε t) =
        ∑ t ∈ Finset.range τ, β ^ t * u (c t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have : t ≠ τ := by have := Finset.mem_range.1 ht; omega
      simp [nbBump, this]
    rw [hrest]
    have e : nbBump c τ ε τ = c τ + ε := by simp [nbBump]
    rw [e]
    have := hstrict (lt_add_of_pos_right (c τ) hε)
    have hp : 0 < β ^ τ := pow_pos hβ τ
    nlinarith

end LS.SelfInsurance
