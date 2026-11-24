/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDistributionDynamics.Applications
import HMDifferenceEquations.Discretization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen

/-!
# Problems 9.1–9.5 (HM pp. 541–542)

Heer and Maußner (HM), end-of-chapter Problems, pp. 541–542. All five problems ask for
computations; the analytic parts are formalised here.

* Problem 9.1.3: with utility (9.14) and `θ = 0.5`, interior labour supply is
  `l = (ω − y/2)/(1.5ω)` (`problem_9_1_3_labour`), decreasing in wealth.
* Problem 9.2.2: `z_t = 0.9z_{t−1} + η_t`, `η_t ∼ N(0, 0.01)` (variance `0.01`): the
  unconditional variance is `0.01/(1 − 0.81) = 1/19` (`problem_9_2_2_variance`); Tauchen's
  matrices with 5 and 9 states are Markov matrices (`problem_9_2_2_tauchen`), and Rouwenhorst's
  chains with 5 and 9 states have conditional variance exactly `0.01` in every state
  (`problem_9_2_2_rouwenhorst`).
* Problem 9.3: the printed `Π(β′|β)` has invariant distribution `(1/4, 1/2, 1/4)`
  (`problem_9_3_stationary`), not the stated `(0.1, 0.8, 0.1)`
  (`problem_9_3_printed_not_stationary`). In the family `[1 − a, a, 0; b, 1 − 2b, b; 0, a, 1 − a]`
  the invariant distribution is `(b, a, b)/(a + 2b)` (`problem_9_3_family`); `b = a/8` gives
  `(0.1, 0.8, 0.1)`, e.g. `a = 0.02`, `b = 0.0025` (`problem_9_3_corrected`).
* Problem 9.4.2: CRRA utility `c^{1−η}/(1 − η)`, `η > 0`, `η ≠ 1`, is strictly increasing and
  concave on `(0, ∞)` (`problem_9_4_crra`); with perfect insurance each agent consumes mean
  income `ȳ_Z`, and the consumption-equivalent gain `λ` from replacing `ȳ_Z` by its mean
  (`Σw u((1 + λ)ȳ_Z) = u(Σwȳ_Z)`) is nonnegative (`problem_9_4_ce_nonneg`,
  `problem_9_4_perfect_insurance`).
* Problem 9.5: the printed restrictions `π((ε′, Z^g)|(ε, Z^b)) = π((ε′, Z^b)|(ε, Z^b))` make the
  rows of the joint matrix sum to `2π(Z^b|Z^b) = 1.9444` (`problem_9_5_printed`). Read as
  equal employment transitions conditional on `(Z, Z′)`, next period's unemployment after a
  switch from bad to good times is `u q_uu + (1 − u)q_eu` with the bad-times probabilities
  (`problem_9_5_recursion`): it depends on current employment, `L′ = L′(L, Z, Z′)`, and from
  `u_b` it stays at `u_b ≠ u_g` (`problem_9_5_not_function_of_Z`).
-/

namespace HM.DistributionDynamics

open Finset Matrix Real

/-- **Problem 9.1.3** (HM, p. 541): with utility (9.14) and `θ = 0.5`, the interior labour
supply solving `ω(1 − l) = θ(y + ωl)` is `l = (ω − y/2)/(1.5ω)`. -/
theorem problem_9_1_3_labour {y ω l : ℝ} (hω : ω ≠ 0) :
    ω * (1 - l) = 0.5 * (y + ω * l) ↔ l = (ω - 0.5 * y) / (1.5 * ω) := by
  have := eq_9_14_labour_supply (θ := 0.5) (y := y) (l := l) hω (by norm_num)
  norm_num at this ⊢
  exact this

/-- **Problem 9.2.2** (HM, p. 541): for `z_t = 0.9z_{t−1} + η_t` with `Var(η) = 0.01`, the
unconditional variance is `σ_Y² = 0.01/(1 − 0.9²) = 1/19`. -/
theorem problem_9_2_2_variance : HM.DifferenceEquations.sigmaY 0.9 0.1 ^ 2 = 1 / 19 := by
  unfold HM.DifferenceEquations.sigmaY
  rw [div_pow, sq_sqrt (by norm_num)]
  norm_num

/-- **Problem 9.2.2** (HM, p. 541): Tauchen's method (Algorithm 16.4.1, `λ = 3`) with 5 and with
9 states gives Markov matrices for `ρ = 0.9`, `σ = 0.1`. -/
theorem problem_9_2_2_tauchen :
    SargentStachurski.MarkovDynamics.IsMarkov
        (HM.DifferenceEquations.hmTauchen 0.9 0.1 3 5 (by norm_num)
          (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num) (by norm_num)).P ∧
      SargentStachurski.MarkovDynamics.IsMarkov
        (HM.DifferenceEquations.hmTauchen 0.9 0.1 3 9 (by norm_num)
          (by rw [abs_of_pos (by norm_num)]; norm_num) (by norm_num) (by norm_num)).P :=
  ⟨HM.DifferenceEquations.algorithm_16_4_1_markov,
    HM.DifferenceEquations.algorithm_16_4_1_markov⟩

/-- **Problem 9.2.2** (HM, p. 541): Rouwenhorst's chains with 5 (`n = 4`) and 9 (`n = 8`) states
for `ρ = 0.9`, `σ = 0.1` have conditional variance `0.01` in every state. -/
theorem problem_9_2_2_rouwenhorst :
    (∀ i ≤ 4, ∑ j ∈ range (4 + 1), HM.DifferenceEquations.hmRouwenhorst ((1 + 0.9) / 2)
      ((1 + 0.9) / 2) 4 i j * (HM.DifferenceEquations.rwGridHM 0.9 0.1 4 j -
        0.9 * HM.DifferenceEquations.rwGridHM 0.9 0.1 4 i) ^ 2 = 0.01) ∧
    ∀ i ≤ 8, ∑ j ∈ range (8 + 1), HM.DifferenceEquations.hmRouwenhorst ((1 + 0.9) / 2)
      ((1 + 0.9) / 2) 8 i j * (HM.DifferenceEquations.rwGridHM 0.9 0.1 8 j -
        0.9 * HM.DifferenceEquations.rwGridHM 0.9 0.1 8 i) ^ 2 = 0.01 := by
  have hρ : |(0.9 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  constructor
  · intro i hi
    rw [HM.DifferenceEquations.algorithm_16_4_2_cond_var hρ 0.1 (by norm_num) hi]; norm_num
  · intro i hi
    rw [HM.DifferenceEquations.algorithm_16_4_2_cond_var hρ 0.1 (by norm_num) hi]; norm_num

/-- HM, Problem 9.3, p. 542: the printed matrix `Π(β′|β)`. -/
noncomputable def p93_Pi : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0.98, 0.02, 0; 0.01, 0.98, 0.01; 0, 0.02, 0.98]

/-- **Problem 9.3** (HM, p. 542): the printed `Π(β′|β)` is a Markov matrix with no transition
between the extreme values, and its invariant distribution is `(1/4, 1/2, 1/4)`. -/
theorem problem_9_3_stationary :
    (∀ i, ∑ j, p93_Pi i j = 1) ∧ p93_Pi 0 2 = 0 ∧ p93_Pi 2 0 = 0 ∧
      vecMul ![1 / 4, 1 / 2, 1 / 4] p93_Pi = ![1 / 4, 1 / 2, 1 / 4] := by
  refine ⟨fun i => ?_, by simp [p93_Pi], by simp [p93_Pi], ?_⟩
  · fin_cases i <;> simp [p93_Pi, Fin.sum_univ_three] <;> norm_num
  · ext j; fin_cases j <;> simp [p93_Pi, vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Problem 9.3** (HM, p. 542), printed: `(0.1, 0.8, 0.1)` is not invariant for the printed
`Π(β′|β)`: the first component maps to `0.106`. -/
theorem problem_9_3_printed_not_stationary :
    vecMul ![0.1, 0.8, 0.1] p93_Pi 0 = 0.106 ∧
      vecMul ![0.1, 0.8, 0.1] p93_Pi ≠ ![0.1, 0.8, 0.1] := by
  have h : vecMul ![0.1, 0.8, 0.1] p93_Pi 0 = 0.106 := by
    simp [p93_Pi, vecMul, dotProduct, Fin.sum_univ_three]; norm_num
  refine ⟨h, fun h' => ?_⟩
  have := congrFun h' 0
  rw [h] at this
  norm_num at this

/-- **Problem 9.3** (HM, p. 542): the symmetric tridiagonal family
`[1 − a, a, 0; b, 1 − 2b, b; 0, a, 1 − a]` has invariant distribution `(b, a, b)/(a + 2b)`. -/
theorem problem_9_3_family {a b : ℝ} (hab : a + 2 * b ≠ 0) :
    vecMul ![b / (a + 2 * b), a / (a + 2 * b), b / (a + 2 * b)]
        !![1 - a, a, 0; b, 1 - 2 * b, b; 0, a, 1 - a] =
      ![b / (a + 2 * b), a / (a + 2 * b), b / (a + 2 * b)] := by
  ext j
  fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- **Problem 9.3** (HM, p. 542), corrected: to have the stated invariant distribution
`(0.1, 0.8, 0.1)` the middle row must be `(0.0025, 0.995, 0.0025)` when the outer rows are
`(0.98, 0.02, 0)`, `(0, 0.02, 0.98)`. -/
theorem problem_9_3_corrected :
    vecMul (![0.1, 0.8, 0.1] : Fin 3 → ℝ)
        !![0.98, 0.02, 0; 0.0025, 0.995, 0.0025; 0, 0.02, 0.98] = ![0.1, 0.8, 0.1] := by
  ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Problem 9.4.2** (HM, p. 542): CRRA utility `u(c) = c^{1−η}/(1 − η)` with `η > 0`, `η ≠ 1`
is strictly increasing and concave on `(0, ∞)`. -/
theorem problem_9_4_crra {η : ℝ} (hη0 : 0 < η) (hη1 : η ≠ 1) :
    StrictMonoOn (fun c : ℝ => c ^ (1 - η) / (1 - η)) (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun c : ℝ => c ^ (1 - η) / (1 - η)) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη1)
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun c : ℝ => c ^ (1 - η) / (1 - η)) (x ^ (-η)) x := fun x hx => by
    have := (hasDerivAt_rpow_const (p := 1 - η) (Or.inl (ne_of_gt hx))).div_const (1 - η)
    convert this using 1
    rw [show 1 - η - 1 = -η by ring]
    field_simp
  have hc : ContinuousOn (fun c : ℝ => c ^ (1 - η) / (1 - η)) (Set.Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (fun c : ℝ => c ^ (1 - η) / (1 - η)) x = x ^ (-η) :=
    fun x hx => (hd x hx).deriv
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hc fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [hder x hx]
    exact rpow_pos_of_pos hx _
  · refine AntitoneOn.concaveOn_of_deriv (convex_Ioi 0) hc ?_ ?_
    · rw [interior_Ioi]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx y hy hxy
      rw [hder x hx, hder y hy]
      exact rpow_le_rpow_of_nonpos hx hxy (by linarith)

/-- **Problem 9.4.2** (HM, p. 542): for a strictly increasing concave utility on `(0, ∞)`,
weights `w ≥ 0` summing to one and incomes `ȳ_Z > 0`, if `λ` (with `1 + λ > 0`) equates
`Σ w u((1 + λ)ȳ_Z)` to `u(Σ w ȳ_Z)`, then `λ ≥ 0`: removing aggregate fluctuations in mean
income never lowers welfare. -/
theorem problem_9_4_ce_nonneg {ι : Type*} (s : Finset ι) {u : ℝ → ℝ}
    (hmono : StrictMonoOn u (Set.Ioi 0)) (hconc : ConcaveOn ℝ (Set.Ioi 0) u) {w y : ι → ℝ}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hy : ∀ i ∈ s, 0 < y i) {l : ℝ}
    (hl : 0 < 1 + l) (hce : ∑ i ∈ s, w i * u ((1 + l) * y i) = u (∑ i ∈ s, w i * y i)) :
    0 ≤ l := by
  by_contra hneg
  push Not at hneg
  have hj := hconc.le_map_sum hw0 hw1 (p := y) (fun i hi => hy i hi)
  simp only [smul_eq_mul] at hj
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, sum_empty] at hw1
    exact zero_ne_one hw1
  have hlt : ∑ i ∈ s, w i * u ((1 + l) * y i) < ∑ i ∈ s, w i * u (y i) := by
    have hle : ∀ i ∈ s, w i * u ((1 + l) * y i) ≤ w i * u (y i) := fun i hi =>
      mul_le_mul_of_nonneg_left ((hmono.lt_iff_lt (mul_pos hl (hy i hi)) (hy i hi)).2
        (by nlinarith [hy i hi])).le (hw0 i hi)
    obtain ⟨j, hjs, hwj⟩ : ∃ j ∈ s, 0 < w j := by
      by_contra h
      push Not at h
      have : ∑ i ∈ s, w i ≤ 0 := sum_nonpos h
      linarith
    refine sum_lt_sum hle ⟨j, hjs, ?_⟩
    exact mul_lt_mul_of_pos_left ((hmono.lt_iff_lt (mul_pos hl (hy j hjs)) (hy j hjs)).2
      (by nlinarith [hy j hjs])) hwj
  linarith

/-- **Problem 9.4.2** (HM, p. 542): with perfect insurance and CRRA utility (`η > 0`, `η ≠ 1`;
the book's `η = 1.5`), the consumption-equivalent gain from eliminating fluctuations of mean
income `ȳ_Z` is nonnegative. -/
theorem problem_9_4_perfect_insurance {ι : Type*} (s : Finset ι) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≠ 1) {w y : ι → ℝ} (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hy : ∀ i ∈ s, 0 < y i) {l : ℝ} (hl : 0 < 1 + l)
    (hce : ∑ i ∈ s, w i * (((1 + l) * y i) ^ (1 - η) / (1 - η)) =
      (∑ i ∈ s, w i * y i) ^ (1 - η) / (1 - η)) : 0 ≤ l :=
  problem_9_4_ce_nonneg s (problem_9_4_crra hη0 hη1).1 (problem_9_4_crra hη0 hη1).2 hw0 hw1 hy
    hl hce

/-- **Problem 9.5** (HM, p. 542), printed: if `π((ε′, Z^g)|(ε, Z^b)) = π((ε′, Z^b)|(ε, Z^b))` for
both `ε′` and the `(Z^b, Z^b)` block rows sum to `π(Z^b|Z^b) = 0.9722`, the row of `(ε, Z^b)`
sums to `1.9444`: the printed matrix is not stochastic. -/
theorem problem_9_5_printed {p : Bool × Bool → Bool × Bool → ℝ} {ε : Bool}
    (hcopy : ∀ ε', p (false, ε) (true, ε') = p (false, ε) (false, ε'))
    (hrow : p (false, ε) (false, true) + p (false, ε) (false, false) = 0.9722) :
    p (false, ε) (true, true) + p (false, ε) (true, false) + p (false, ε) (false, true) +
      p (false, ε) (false, false) = 1.9444 := by
  rw [hcopy, hcopy]; linarith

/-- **Problem 9.5** (HM, p. 542), read as equal employment transitions conditional on `(Z, Z′)`:
if `π((ε′, Z^g)|(ε, Z^b)) = q(ε′|ε)π(Z^g|Z^b)` with the bad-times probabilities `q`, then after
a switch to good times unemployment is `u q_uu + (1 − u)q_eu`, a function of current employment:
`L′ = L′(L, Z, Z′)`. -/
theorem problem_9_5_recursion {p : Bool × Bool → Bool × Bool → ℝ} {pZ : Bool → Bool → ℝ}
    {quu qeu u : ℝ} (hp : pZ false true ≠ 0)
    (huu : p (false, false) (true, false) = quu * pZ false true)
    (heu : p (false, true) (true, false) = qeu * pZ false true) :
    ar_nextU p pZ u false true = u * quu + (1 - u) * qeu := by
  unfold ar_nextU
  rw [huu, heu, div_eq_iff hp]
  ring

/-- **Problem 9.5** (HM, p. 542): under the modified calibration, if `u_b` is the stationary
unemployment rate of the bad-times transitions, then after a switch to good times unemployment
stays at `u_b`; when `u_b ≠ u_g` the restriction (9.24) fails for `(Z^b, Z^g)`, so aggregate
employment is no longer a function of `Z′` alone. -/
theorem problem_9_5_not_function_of_Z {p : Bool × Bool → Bool × Bool → ℝ}
    {pZ : Bool → Bool → ℝ} {quu qeu ub ug : ℝ} (hp : pZ false true ≠ 0)
    (huu : p (false, false) (true, false) = quu * pZ false true)
    (heu : p (false, true) (true, false) = qeu * pZ false true)
    (hstat : ub * quu + (1 - ub) * qeu = ub) (hne : ub ≠ ug) :
    ar_nextU p pZ ub false true = ub ∧ ar_nextU p pZ ub false true ≠ ug := by
  rw [problem_9_5_recursion hp huu heu, hstat]
  exact ⟨rfl, hne⟩

end HM.DistributionDynamics
