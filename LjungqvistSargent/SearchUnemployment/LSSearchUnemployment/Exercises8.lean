/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises7
import LSSearchUnemployment.CareerChoice
import Mathlib.Data.Matrix.Mul

/-!
# Exercises 6.25–6.27: Markov wages and Neal's model (LS, pp. 220–222)

* Exercise 6.25: with Markov offers, `v(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}` is the fixed
  point of a `β`-contraction (`ex625_contracting`, `exercise_6_25_a`). (b) The reservation
  property is not guaranteed: for the book's own data of part (c) (`β = .95`, `c = 1`,
  `w = (1, …, 5)`), the exact value function is `v = (215/6, 40, 1164900/18839,
  9077975/113034, 100)` (`exercise_6_25_c`), the worker accepts `w = 2` and `w = 5` and rejects
  `w = 1, 3, 4`, so no reservation wage exists (`exercise_6_25_b`); the matrix is not
  stochastically monotone (`ex625_not_monotone`). (d) With `β = .99` the exact solution accepts
  only `w = 5`, a reservation policy (`exercise_6_25_d`).
* Exercise 6.26: in Neal's model the states "new life" (1), "new job" (2), "stay" (3) as
  functions of `(θ, ε)` (`ex626State`): from state 2 the next state is never 1, and the set of
  jobs `ε′` leading to state 3 is the same for every retained career, so `P₂₃` does not depend
  on `θ` (`exercise_6_26_a`). For the resulting upper-triangular `P`, `e₃` is the unique
  invariant distribution when `P₁₂ + P₁₃ > 0` and `P₂₃ > 0` (`exercise_6_26_b`); the chain is
  not irreducible (state 3 is absorbing), and `Prob(sₜ = 1) = (1 − P₁₂ − P₁₃)ᵗ`
  (`exercise_6_26_c`).
* Exercise 6.27: Neal's model with unemployment `c` during any change. For a value `R` of a
  new pair, `M(θ, R)` solves `M = c + β∫ max{(θ + ε)/(1 − β), M, R} dG` (`ex627M`), and `R` is
  the fixed point of the `β`-contraction `R ↦ ∫M(θ, R) dF` (`ex627Phi_contracting`). Then
  `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, R), R}` solves the Bellman equation
  (`exercise_6_27_a`); the policy: stay iff `ε ≥ ε̄(θ) = (1 − β)max{M(θ), R} − θ`, otherwise
  keep the career iff `M(θ) ≥ R`, and `M` is nondecreasing in `θ` so retained careers are an
  upper set (`exercise_6_27_b`).

Not formalised: Exercise 6.25(e) (discussion) and 6.26(d) (estimation from panel data).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (fixedPoint_ge_of_le)

/-! ## Exercise 6.25 -/

/-- Exercise 6.25: `T(v)(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}`. -/
noncomputable def ex625T {n : ℕ} (w : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (c β : ℝ)
    (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (w i / (1 - β)) (c + β * ∑ j, P i j * v j)

/-- LS, Exercise 6.25(a), p. 220: for a stochastic matrix the Bellman map is a
`β`-contraction. -/
theorem ex625_contracting {n : ℕ} (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex625T w P c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, ex625T, ex625T]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [mul_nonneg hβ0 dist_nonneg]) ?_)
  have h := ex617_row (hP0 i) (hP1 i) (fun _ => 0) v v' hβ0 fun j => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist v v' j
  simp only [zero_add] at h
  rw [add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum]
  convert h using 3 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 6.25(a), p. 220: the value function is the unique solution of
`v(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}`. -/
theorem exercise_6_25_a {n : ℕ} (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v : Fin n → ℝ} (hv : ex625T w P c β v = v) :
    v = ContractingWith.fixedPoint _ (ex625_contracting w hP0 hP1 c hβ0 hβ1) :=
  ContractingWith.fixedPoint_unique _ hv

/-- The book's transition matrix in Exercise 6.25(c). -/
noncomputable def ex625P : Fin 5 → Fin 5 → ℝ :=
  ![![4 / 5, 1 / 5, 0, 0, 0], ![9 / 50, 4 / 5, 1 / 50, 0, 0], ![1 / 4, 1 / 4, 0, 1 / 4, 1 / 4],
    ![0, 0, 1 / 50, 4 / 5, 9 / 50], ![0, 0, 0, 1 / 5, 4 / 5]]

/-- The book's wages in Exercise 6.25(c). -/
noncomputable def ex625w : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

/-- The exact value function for `β = .95`, `c = 1`. -/
noncomputable def ex625v95 : Fin 5 → ℝ :=
  ![215 / 6, 40, 1164900 / 18839, 9077975 / 113034, 100]

/-- The exact value function for `β = .99`, `c = 1`. -/
noncomputable def ex625v99 : Fin 5 → ℝ :=
  ![1352947860500 / 6034889129, 1390799322500 / 6034889129, 2129094000500 / 6034889129,
    2816824864100 / 6034889129, 500]

theorem ex625P_stoch : (∀ i j, 0 ≤ ex625P i j) ∧ ∀ i, ∑ j, ex625P i j = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex625P]
  · fin_cases i <;> norm_num [ex625P, Fin.sum_univ_five]

/-- LS, Exercise 6.25(b), p. 220: the matrix is not stochastically monotone: the probability of
a next wage `≥ 2` is `41/50` from `w = 2` but `3/4` from `w = 3`. -/
theorem ex625_not_monotone :
    ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 1 ≤ j), ex625P 2 j <
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 1 ≤ j), ex625P 1 j := by
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num [ex625P]

/-- LS, Exercise 6.25(c), p. 221: for `β = .95`, `c = 1`, the value function is
`v = (215/6, 40, 1164900/18839, 9077975/113034, 100)`. -/
theorem exercise_6_25_c :
    ex625T ex625w ex625P 1 (19 / 20) ex625v95 = ex625v95 ∧
      ex625v95 = ContractingWith.fixedPoint _ (ex625_contracting ex625w ex625P_stoch.1
        ex625P_stoch.2 1 (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)) := by
  have h : ex625T ex625w ex625P 1 (19 / 20) ex625v95 = ex625v95 := by
    funext i
    fin_cases i <;> norm_num [ex625T, ex625w, ex625P, ex625v95, Fin.sum_univ_five, max_def]
  exact ⟨h, exercise_6_25_a ex625w ex625P_stoch.1 ex625P_stoch.2 1 (by norm_num) (by norm_num) h⟩

/-- LS, Exercise 6.25(b), p. 220: the reservation property fails. For the data of part (c) the
worker accepts `w = 2` but rejects `w = 3` (and accepts `w = 5`, rejects `w = 1, 4`), so no
reservation wage `w̄` has "accept iff `w ≥ w̄`". -/
theorem exercise_6_25_b :
    let acc := fun i : Fin 5 =>
      1 + 19 / 20 * ∑ j, ex625P i j * ex625v95 j ≤ ex625w i / (1 - 19 / 20)
    acc 1 ∧ acc 4 ∧ ¬ acc 0 ∧ ¬ acc 2 ∧ ¬ acc 3 ∧ ¬ ∃ wb : ℝ, ∀ i, acc i ↔ wb ≤ ex625w i := by
  intro acc
  have h1 : acc 1 := by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five]
  have h2 : ¬ acc 2 := by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five]
  refine ⟨h1, by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five],
    by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five], h2,
    by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five], ?_⟩
  rintro ⟨wb, hwb⟩
  have a := (hwb 1).1 h1
  have b := mt (hwb 2).2 h2
  simp only [ex625w] at a b
  norm_num at a b
  linarith

/-- LS, Exercise 6.25(d), p. 221: for `β = .99` the exact value function is `ex625v99`, and the
worker accepts only `w = 5`: here the policy is a reservation wage `w̄ = 5`. -/
theorem exercise_6_25_d :
    ex625T ex625w ex625P 1 (99 / 100) ex625v99 = ex625v99 ∧
      ∀ i, 1 + 99 / 100 * ∑ j, ex625P i j * ex625v99 j ≤ ex625w i / (1 - 99 / 100) ↔
        5 ≤ ex625w i := by
  refine ⟨?_, fun i => ?_⟩
  · funext i
    fin_cases i <;> norm_num [ex625T, ex625w, ex625P, ex625v99, Fin.sum_univ_five, max_def]
  · fin_cases i <;> norm_num [ex625w, ex625P, ex625v99, Fin.sum_univ_five]

/-! ## Exercise 6.26 -/

variable {μF μG : Measure ℝ} [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]

/-- Exercise 6.26: Neal's states, `0` = new life, `1` = new job, `2` = stay. -/
noncomputable def ex626State (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ e : ℝ) : Fin 3 :=
  if max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) then 2
  else if nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ then 1 else 0

/-- LS, Exercise 6.26(a), p. 221: from state 2 (keep `θ`, draw a new job; so `C(θ) ≥ Q`) the
next state, with the same `θ` and a new `ε′`, is never 1 (`P₂₁ = 0`); and for any two retained
careers (`C(θ) ≥ Q`) the jobs `ε′` leading to state 3 are the same, so `P₂₃ = G{ε′ : s = 3}`
does not depend on `θ` and the states form a Markov chain. State 3 keeps `(θ, ε)`, so it is
absorbing. -/
theorem exercise_6_26_a (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    (∀ θ e, ex626State μF μG hF hG hβ0 hβ1 θ e = 1 →
      ∀ e', ex626State μF μG hF hG hβ0 hβ1 θ e' ≠ 0) ∧
    ∀ θ₁ θ₂, nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₁ →
      nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₂ →
        {e | ex626State μF μG hF hG hβ0 hβ1 θ₁ e = 2} =
          {e | ex626State μF μG hF hG hβ0 hβ1 θ₂ e = 2} := by
  have h2 : ∀ θ e, ex626State μF μG hF hG hβ0 hβ1 θ e = 2 ↔
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
        ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) ≤ e := fun θ e => by
    rw [← neal_epsbar hF hG hβ0 hβ1 θ e]
    unfold ex626State
    split_ifs with h1 h3
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  refine ⟨fun θ e h e' => ?_, fun θ₁ θ₂ h₁ h₂ => ?_⟩
  · have hQ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ := by
      unfold ex626State at h
      split_ifs at h with h1 h3
      · exact absurd h (by decide)
      · exact h3
      · exact absurd h (by decide)
    unfold ex626State
    split_ifs <;> simp_all
  · ext e
    change ex626State μF μG hF hG hβ0 hβ1 θ₁ e = 2 ↔ ex626State μF μG hF hG hβ0 hβ1 θ₂ e = 2
    rw [h2, h2, (neal_epsbar_indep hF hG hβ0 hβ1 h₁ h₂).2]

/-- Exercise 6.26: the transition matrix `P` of part (a). -/
noncomputable def ex626P (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - a - b, a, b], ![0, 1 - d, d], ![0, 0, 1]]

/-- LS, Exercise 6.26(b), p. 222: if `P₁₂ + P₁₃ > 0` and `P₂₃ > 0`, the unique invariant
distribution is `e₃ = (0, 0, 1)`: eventually everyone stays put. -/
theorem exercise_6_26_b {a b d : ℝ} (hab : 0 < a + b) (hd : 0 < d) (π' : Fin 3 → ℝ)
    (hπ1 : ∑ i, π' i = 1) :
    (∀ j, ∑ i, π' i * ex626P a b d i j = π' j) ↔ π' = ![0, 0, 1] := by
  simp only [Fin.sum_univ_three] at hπ1 ⊢
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.isValue, ex626P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val] at h0 h1
    have e0 : π' 0 = 0 := by nlinarith
    have e1 : π' 1 = 0 := by
      rw [e0] at h1
      nlinarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · norm_num
      linarith
  · rintro rfl j
    fin_cases j <;> simp [ex626P]

/-- LS, Exercise 6.26(c), p. 222: the chain is not irreducible: from state 3 states 1 and 2 are
never reached (`(Pᵗ)₃₁ = (Pᵗ)₃₂ = 0`); from `s₀ = 1`, `Prob(sₜ = 1) = (1 − P₁₂ − P₁₃)ᵗ → 0`. So
the chain is not ergodic in the sense of irreducibility, though every path is absorbed in state
3 with probability one in the limit when `P₂₃ > 0`. -/
theorem exercise_6_26_c {a b d : ℝ} (hab : 0 < a + b) (hab1 : a + b ≤ 1) :
    (∀ t : ℕ, (ex626P a b d ^ t) 2 0 = 0 ∧ (ex626P a b d ^ t) 2 1 = 0 ∧
      (ex626P a b d ^ t) 0 0 = (1 - a - b) ^ t) ∧
      Tendsto (fun t : ℕ => (ex626P a b d ^ t) 0 0) atTop (𝓝 0) := by
  have hall : ∀ t : ℕ, (ex626P a b d ^ t) 2 0 = 0 ∧ (ex626P a b d ^ t) 2 1 = 0 ∧
      (ex626P a b d ^ t) 0 0 = (1 - a - b) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i1, i2]
        simp [ex626P]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i1, i2]
        simp [ex626P]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i3]
        simp [ex626P, pow_succ]
  refine ⟨hall, ?_⟩
  simp_rw [fun t => (hall t).2.2]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-! ## Exercise 6.27 -/

/-- Exercise 6.27: `A(N) = c + β∫ max{(θ + ε)/(1 − β), max{N, R}} dG(ε)`. -/
noncomputable def ex627A (μG : Measure ℝ) (c β θ R N : ℝ) : ℝ :=
  c + β * ∫ e, max ((θ + e) / (1 - β)) (max N R) ∂μG

theorem ex627A_diff (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' R R' N N' : ℝ) :
    |ex627A μG c β θ R N - ex627A μG c β θ' R' N'| ≤
      β * max (|θ - θ'| / (1 - β)) (max |N - N'| |R - R'|) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hid : Integrable (fun e : ℝ => e) μG := hG
  have hI : ∀ t K, Integrable (fun e => max ((t + e) / (1 - β)) K) μG := fun t K =>
    (((integrable_const t).add hid).div_const _).sup (integrable_const _)
  rw [ex627A, ex627A, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left (ex_abs_integral_sub_le (hI θ _) (hI θ' _) fun e => ?_) hβ0
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (le_of_eq ?_)
    (abs_max_sub_max_le_max _ _ _ _))
  rw [← sub_div, abs_div, abs_of_pos hp, show θ + e - (θ' + e) = θ - θ' by ring]

/-- If `x ≤ β max{y, x}` with `0 ≤ x, y`, `0 ≤ β < 1`, then `x ≤ βy`. -/
theorem ex627_absorb {β x y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ β * max y x) : x ≤ β * y := by
  rcases le_total y x with hyx | hyx
  · rw [max_eq_right hyx] at h
    have : x = 0 := by nlinarith
    rw [this]
    nlinarith
  · rwa [max_eq_left hyx] at h

theorem ex627_contracting (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ R : ℝ) : ContractingWith ⟨β, hβ0⟩ (ex627A μG c β θ R) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun N N' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine (ex627A_diff hG c hβ0 hβ1 θ θ R R N N').trans (le_of_eq ?_)
  simp

/-- Exercise 6.27: `M(θ, R)`, the value of not staying (the better of a new job and a new
pair), the fixed point of `A`. -/
noncomputable def ex627M (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ R : ℝ) : ℝ :=
  ContractingWith.fixedPoint _ (ex627_contracting hG c hβ0 hβ1 θ R)

theorem ex627M_eq (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ R : ℝ) : ex627A μG c β θ R (ex627M μG hG c hβ0 hβ1 θ R) = ex627M μG hG c hβ0 hβ1 θ R :=
  ContractingWith.fixedPoint_isFixedPt _

theorem ex627M_lip (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' R R' : ℝ) :
    |ex627M μG hG c hβ0 hβ1 θ R - ex627M μG hG c hβ0 hβ1 θ' R'| ≤
      β * max (|θ - θ'| / (1 - β)) |R - R'| := by
  set m := |ex627M μG hG c hβ0 hβ1 θ R - ex627M μG hG c hβ0 hβ1 θ' R'|
  have h := ex627A_diff hG c hβ0 hβ1 θ θ' R R' (ex627M μG hG c hβ0 hβ1 θ R)
    (ex627M μG hG c hβ0 hβ1 θ' R')
  rw [ex627M_eq, ex627M_eq] at h
  have h' : m ≤ β * max (max (|θ - θ'| / (1 - β)) |R - R'|) m := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hβ0)
    refine max_le ((le_max_left _ _).trans (le_max_left _ _)) (max_le (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)))
  exact ex627_absorb hβ0 hβ1 (abs_nonneg _) (le_max_of_le_right (abs_nonneg _)) h'

theorem ex627M_lipschitz (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (R : ℝ) : LipschitzWith ⟨1 / (1 - β), by have := sub_pos.2 hβ1; positivity⟩
      (fun θ => ex627M μG hG c hβ0 hβ1 θ R) := LipschitzWith.of_dist_le_mul fun θ θ' => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ 1 / (1 - β) * _
  refine (ex627M_lip hG c hβ0 hβ1 θ θ' R R).trans ?_
  rw [sub_self, abs_zero, max_eq_left (by positivity), div_eq_mul_inv, one_div, mul_comm]
  nlinarith [mul_nonneg (inv_nonneg.2 hp.le) (abs_nonneg (θ - θ'))]

/-- Exercise 6.27: `Φ(R) = ∫ M(θ, R) dF(θ)`. -/
noncomputable def ex627Phi (μF μG : Measure ℝ) [IsProbabilityMeasure μG]
    (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (R : ℝ) : ℝ :=
  ∫ θ, ex627M μG hG c hβ0 hβ1 θ R ∂μF

/-- LS, Exercise 6.27(a), p. 222: `Φ` is a `β`-contraction. -/
theorem ex627Phi_contracting (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex627Phi μF μG hG c hβ0 hβ1) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun R R' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine ex_abs_integral_sub_le (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R))
    (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R')) fun θ => ?_
  refine (ex627M_lip hG c hβ0 hβ1 θ θ R R').trans (le_of_eq ?_)
  rw [sub_self, abs_zero, zero_div, max_eq_right (abs_nonneg _)]

/-- Exercise 6.27: the value of a new career-job pair, `R = c + β∫∫v dG dF`. -/
noncomputable def ex627R (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ℝ :=
  ContractingWith.fixedPoint _ (ex627Phi_contracting hF hG c hβ0 hβ1)

/-- Exercise 6.27: `v(θ, ε) = max{(θ + ε)/(1 − β), max{M(θ, R), R}}`. -/
noncomputable def ex627V (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) : ℝ :=
  max ((θ + e) / (1 - β)) (max (ex627M μG hG c hβ0 hβ1 θ (ex627R μF μG hF hG c hβ0 hβ1))
    (ex627R μF μG hF hG c hβ0 hβ1))

/-- LS, Exercise 6.27(a), p. 222: `v` solves the Bellman equation
`v(θ, ε) = max{θ + ε + βv(θ, ε), c + β∫v(θ, ε′) dG, c + β∫∫v(θ′, ε′) dG dF}`: stay, unemployed
then a new job, unemployed then a new pair. -/
theorem exercise_6_27_a (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ e : ℝ) :
    ex627V μF μG hF hG c hβ0 hβ1 θ e = max (max (θ + e + β * ex627V μF μG hF hG c hβ0 hβ1 θ e)
      (c + β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ e' ∂μG))
      (c + β * ∫ θ', ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ' e' ∂μG ∂μF) := by
  set R := ex627R μF μG hF hG c hβ0 hβ1 with hR
  have hM : ∀ t, c + β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 t e' ∂μG =
      ex627M μG hG c hβ0 hβ1 t R := fun t => ex627M_eq hG c hβ0 hβ1 t R
  have hRfix : ex627Phi μF μG hG c hβ0 hβ1 R = R :=
    ContractingWith.fixedPoint_isFixedPt (ex627Phi_contracting hF hG c hβ0 hβ1)
  have hQ : c + β * ∫ θ', ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ' e' ∂μG ∂μF = R := by
    rw [← integral_const_mul]
    have : ∀ t, β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 t e' ∂μG =
        ex627M μG hG c hβ0 hβ1 t R - c := fun t => by rw [← hM t]; ring
    simp_rw [this]
    rw [integral_sub (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R))
      (integrable_const c)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hP : ∫ t, ex627M μG hG c hβ0 hβ1 t R ∂μF = R := hRfix
    linarith
  rw [hM θ, hQ, max_assoc]
  exact (fire_scalar hβ1).2 rfl

/-- LS, Exercise 6.27(b), p. 222: the optimal policy. Stay in `(θ, ε)` iff
`ε ≥ ε̄(θ) = (1 − β)max{M(θ), R} − θ`; otherwise become unemployed and draw a new job iff
`M(θ) ≥ R`, a new pair otherwise. `M(θ)` is nondecreasing in `θ`, so the careers retained form an
upper set: a reservation career `θ̄`. -/
theorem exercise_6_27_b (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let R := ex627R μF μG hF hG c hβ0 hβ1
    (∀ θ e, max (ex627M μG hG c hβ0 hβ1 θ R) R ≤ (θ + e) / (1 - β) ↔
      (1 - β) * max (ex627M μG hG c hβ0 hβ1 θ R) R - θ ≤ e) ∧
      Monotone (fun θ => ex627M μG hG c hβ0 hβ1 θ R) ∧
      ∀ θ θ', θ ≤ θ' → R ≤ ex627M μG hG c hβ0 hβ1 θ R → R ≤ ex627M μG hG c hβ0 hβ1 θ' R := by
  intro R
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hmono : Monotone (fun θ => ex627M μG hG c hβ0 hβ1 θ R) := fun θ θ' hθ =>
    fixedPoint_ge_of_le (ex627_contracting hG c hβ0 hβ1 θ' R)
      (fun N N' hN => add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        fun e => max_le_max le_rfl (max_le_max hN le_rfl)) hβ0))
      (fun N => add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
        ((((integrable_const θ).add hG).div_const _).sup (integrable_const _))
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        fun e => max_le_max (div_le_div_of_nonneg_right (by
          change θ + e ≤ θ' + e
          linarith) hp.le) le_rfl) hβ0))
      (ex627M_eq hG c hβ0 hβ1 θ R)
  refine ⟨fun θ e => ?_, hmono, fun θ θ' h hR => hR.trans (hmono h)⟩
  rw [le_div_iff₀ hp]
  constructor <;> intro h <;> nlinarith

end LS.SearchUnemployment
