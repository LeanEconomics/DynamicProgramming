/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The productivity process of the business-cycle simulations

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §30.3, p. 1283.

The simulations of §30.3 are numerical and not formalised. What is exact is the five-state
Markov chain for productivity: `π₁₂ = π₄₅ = 2(1 − ρ)`, `π₂₃ = π₃₄ = 3(1 − ρ)`, symmetric, with the
diagonal making the rows sum to one (`simPi`).

* It is a stochastic matrix iff `5/6 ≤ ρ ≤ 1` (`sim_stochastic_iff`), and it is symmetric
  (`sim_symm`).
* The uniform distribution is stationary (`sim_uniform_stationary`).
* The centred grid `x = (−2, −1, 0, 1, 2)` is an eigenvector with eigenvalue `ρ`
  (`sim_eigen`), so for any uniformly spaced grid `y_k = μ + h x_k`, `h ≠ 0`, the stationary
  mean is `μ` and the first-order autocorrelation is exactly `ρ`, as the book states
  (`sim_autocorr`).
* The printed interval `[0.9935, 1.00565]` is not centred on one; `[0.9935, 1.0065]` is
  (`sim_grid_slip`).
-/

namespace LS.MatchingMechanics

/-- The off-diagonal probability between states `k + 1` and `k + 2` (1-based):
`π₁₂ = π₄₅ = 2(1 − ρ)` and `π₂₃ = π₃₄ = 3(1 − ρ)`. -/
def simOff (ρ : ℝ) (k : ℕ) : ℝ := if k = 0 ∨ k = 3 then 2 * (1 - ρ) else 3 * (1 - ρ)

/-- LS, p. 1283: the transition matrix of the five-state productivity process (states indexed
`0, …, 4`): tridiagonal and symmetric with off-diagonal entries `simOff`, and the diagonal equal
to one minus the off-diagonal entries of the row. -/
def simPi (ρ : ℝ) (i j : Fin 5) : ℝ :=
  if j.val = i.val + 1 then simOff ρ i.val
  else if i.val = j.val + 1 then simOff ρ j.val
  else if i.val = j.val then
    1 - (if i.val = 0 then 0 else simOff ρ (i.val - 1)) - (if i.val = 4 then 0 else simOff ρ i.val)
  else 0

/-- The centred productivity grid `(−2, −1, 0, 1, 2)`. -/
def simX (i : Fin 5) : ℝ := (i.val : ℝ) - 2

/-- LS, p. 1283: the matrix is symmetric ("the upper triangle … symmetrical to the lower"). -/
theorem sim_symm (ρ : ℝ) (i j : Fin 5) : simPi ρ i j = simPi ρ j i := by
  fin_cases i <;> fin_cases j <;> simp [simPi, simOff]

/-- LS, p. 1283: every row sums to one, and all entries are nonnegative iff `5/6 ≤ ρ ≤ 1`. -/
theorem sim_stochastic_iff (ρ : ℝ) :
    (∀ i, ∑ j, simPi ρ i j = 1) ∧ ((∀ i j, 0 ≤ simPi ρ i j) ↔ 5 / 6 ≤ ρ ∧ ρ ≤ 1) := by
  refine ⟨fun i ↦ ?_, ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ i j ↦ ?_⟩⟩
  · fin_cases i <;> simp [simPi, simOff, Fin.sum_univ_five] <;> ring
  · have a := h 2 2
    have b := h 0 1
    simp [simPi, simOff] at a b
    constructor <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [simPi, simOff] <;> linarith

/-- LS, p. 1283: the uniform distribution `(1/5, …, 1/5)` is stationary. -/
theorem sim_uniform_stationary (ρ : ℝ) (j : Fin 5) : ∑ i, (1 / 5) * simPi ρ i j = 1 / 5 := by
  fin_cases j <;> simp [simPi, simOff, Fin.sum_univ_five] <;> ring

/-- LS, p. 1283: `Πx = ρx` for the centred grid `x = (−2, −1, 0, 1, 2)`. -/
theorem sim_eigen (ρ : ℝ) (i : Fin 5) : ∑ j, simPi ρ i j * simX j = ρ * simX i := by
  fin_cases i <;> simp [simPi, simOff, simX, Fin.sum_univ_five] <;> ring

/-- LS, p. 1283: for productivities `y_k = μ + h x_k` uniformly spaced around `μ` (`h ≠ 0`), the
stationary mean is `μ`, and `Cov(y_t, y_{t+1}) = ρ Var(y_t)`, so the serial correlation of `y`
is exactly `ρ`. -/
theorem sim_autocorr (ρ μ h : ℝ) (hh : h ≠ 0) :
    ∑ i, (1 / 5 : ℝ) * (μ + h * simX i) = μ ∧
    (∑ i, ∑ j, (1 / 5 : ℝ) * simPi ρ i j * ((μ + h * simX i) - μ) * ((μ + h * simX j) - μ)) /
      (∑ i, (1 / 5 : ℝ) * ((μ + h * simX i) - μ) ^ 2) = ρ := by
  refine ⟨by simp [simX, Fin.sum_univ_five]; ring, ?_⟩
  have hv : ∑ i, (1 / 5 : ℝ) * ((μ + h * simX i) - μ) ^ 2 = 2 * h ^ 2 := by
    simp [simX, Fin.sum_univ_five]; ring
  rw [hv, div_eq_iff (by positivity)]
  simp [simPi, simOff, simX, Fin.sum_univ_five]
  ring

/-- LS, p. 1283 (printed slip): the interval `[0.9935, 1.00565]` has midpoint `0.999575 ≠ 1`, so
it is not "uniformly spaced around a mean of one"; `[0.9935, 1.0065]` has midpoint one, with grid
step `0.00325`. -/
theorem sim_grid_slip :
    ((0.9935 : ℝ) + 1.00565) / 2 = 0.999575 ∧ ((0.9935 : ℝ) + 1.00565) / 2 ≠ 1 ∧
    ((0.9935 : ℝ) + 1.0065) / 2 = 1 ∧ ((1.0065 : ℝ) - 0.9935) / 4 = 0.00325 := by
  norm_num

end LS.MatchingMechanics
