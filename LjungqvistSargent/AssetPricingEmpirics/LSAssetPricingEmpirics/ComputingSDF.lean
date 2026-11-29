/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Computing stochastic discount factors

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Appendix B of Chapter 14,
pp. 601–602.

Consumption is a function of a Markov state; from state `i` next period's state is `j` with
probability `P_ij`. Next period's consumptions are `c' : X → ℝ` and the continuation values
are `U(x_j) = log c'_j + R_j`, `R_j` not depending on `c'`.

* Time-separable log utility `U_t = log C_t + β∑_j P_ij U(x_j)`: `∂U_t/∂C_t = 1/C_t` and
  `∂U_t/∂C_{t+1,j} = βP_ij/C_{t+1,j}` (`appB_ts_deriv_now`, `appB_ts_deriv_next`); the marginal
  rate of substitution divided by `P_ij` is `m_{t+1,j} = β C_t/C_{t+1,j}` (`appB_ts_sdf`).
* Risk-sensitive `U_t = log C_t − βθ log ∑_j P_ij exp(−θ^{−1}U(x_j))`:
  `∂U_t/∂C_{t+1,j} = β exp(−θ^{−1}U(x_j)) P_ij /(∑_k exp(−θ^{−1}U(x_k))P_ik · C_{t+1,j})`
  (`appB_rs_deriv_next`) and `m_{t+1,j} = β(C_t/C_{t+1,j}) exp(−θ^{−1}U(x_j))/E_t exp(−θ^{−1}U)`
  (`appB_rs_sdf`), which is (14.7.12).
-/

namespace LS.AssetPricingEmpirics

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- LS, App. B, p. 601: `∂U_t/∂C_t = 1/C_t` for `U_t = log C_t + β∑_j P_ij U(x_j)`. -/
theorem appB_ts_deriv_now {C₀ : ℝ} (hC : 0 < C₀) (β : ℝ) (p R c' : X → ℝ) :
    HasDerivAt (fun x => Real.log x + β * ∑ k, p k * (Real.log (c' k) + R k)) (1 / C₀) C₀ := by
  have := (Real.hasDerivAt_log hC.ne').add_const (β * ∑ k, p k * (Real.log (c' k) + R k))
  simpa [one_div] using this

/-- LS, App. B, p. 601: `∂U_t/∂C_{t+1,j} = βP_ij/C_{t+1,j}`. -/
theorem appB_ts_deriv_next {c' : X → ℝ} (j : X) (hc : 0 < c' j) (C₀ β : ℝ) (p R : X → ℝ) :
    HasDerivAt (fun x => Real.log C₀ + β * ∑ k, p k * (Real.log (Function.update c' j x k) + R k))
      (β * (p j / c' j)) (c' j) := by
  have hsum : HasDerivAt (fun x => ∑ k, p k * (Real.log (Function.update c' j x k) + R k))
      (∑ k, if k = j then p j / c' j else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have := ((Real.hasDerivAt_log hc.ne').add_const (R k)).const_mul (p k)
      simpa [div_eq_mul_inv] using this
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  exact (hsum.const_mul β).const_add _

/-- LS, App. B, p. 601: dividing the marginal rate of substitution `(∂U_t/∂C_{t+1,j})/(∂U_t/∂C_t)`
by `P_ij` gives `m_{t+1,j} = βC_t/C_{t+1,j}`. -/
theorem appB_ts_sdf {C₀ c β p : ℝ} (hC : 0 < C₀) (hc : 0 < c) (hp : 0 < p) :
    β * (p / c) / (1 / C₀) / p = β * (C₀ / c) := by
  field_simp

/-- LS, App. B, pp. 601–602: for the risk-sensitive recursion
`U_t = log C_t − βθ log ∑_k P_ik exp(−θ^{−1}(log C_{t+1,k} + R_k))`,
`∂U_t/∂C_{t+1,j} = β exp(−θ^{−1}U(x_j)) P_ij /((∑_k P_ik exp(−θ^{−1}U(x_k))) C_{t+1,j})`. -/
theorem appB_rs_deriv_next {c' : X → ℝ} (j : X) (hc : 0 < c' j) {θ : ℝ} (hθ : θ ≠ 0)
    (C₀ β : ℝ) {p : X → ℝ} (hp : ∀ k, 0 ≤ p k) (hpj : 0 < p j) (R : X → ℝ) :
    HasDerivAt (fun x => Real.log C₀ - β * θ * Real.log (∑ k, p k *
        Real.exp (-(Real.log (Function.update c' j x k) + R k) / θ)))
      (β * (Real.exp (-(Real.log (c' j) + R j) / θ) * p j /
        ((∑ k, p k * Real.exp (-(Real.log (c' k) + R k) / θ)) * c' j))) (c' j) := by
  set S := ∑ k, p k * Real.exp (-(Real.log (c' k) + R k) / θ)
  have hS : 0 < S := by
    refine lt_of_lt_of_le (mul_pos hpj (Real.exp_pos (-(Real.log (c' j) + R j) / θ))) ?_
    exact Finset.single_le_sum (f := fun k => p k * Real.exp (-(Real.log (c' k) + R k) / θ))
      (fun k _ => mul_nonneg (hp k) (Real.exp_pos _).le) (Finset.mem_univ j)
  have hval : (∑ k, p k * Real.exp (-(Real.log (Function.update c' j (c' j) k) + R k) / θ)) = S :=
    by simp [S]
  have hsum : HasDerivAt (fun x => ∑ k, p k *
      Real.exp (-(Real.log (Function.update c' j x k) + R k) / θ))
      (∑ k, if k = j then p j * (Real.exp (-(Real.log (c' j) + R j) / θ) *
        (-(1 / c' j) / θ)) else 0) (c' j) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp only [Function.update_self, ↓reduceIte]
      have h1 : HasDerivAt (fun x => -(Real.log x + R k) / θ) (-(1 / c' k) / θ) (c' k) := by
        have := (((Real.hasDerivAt_log hc.ne').add_const (R k)).neg).div_const θ
        simpa [one_div] using this
      exact (h1.exp).const_mul (p k)
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  rw [Finset.sum_ite_eq' Finset.univ j] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have hlog := hsum.log (by rw [hval]; exact hS.ne')
  rw [hval] at hlog
  have := (hlog.const_mul (β * θ)).const_sub (Real.log C₀)
  convert this using 1
  field_simp

/-- LS, App. B, p. 602: dividing the marginal rate of substitution by `P_ij` gives the
risk-sensitive discount factor
`m_{t+1,j} = β(C_t/C_{t+1,j}) exp(−θ^{−1}U(x_j))/∑_k P_ik exp(−θ^{−1}U(x_k))`, i.e. (14.7.12). -/
theorem appB_rs_sdf {C₀ c e S β p : ℝ} (hC : 0 < C₀) (hc : 0 < c) (hS : 0 < S) (hp : 0 < p) :
    β * (e * p / (S * c)) / (1 / C₀) / p = β * (C₀ / c) * (e / S) := by
  field_simp

end LS.AssetPricingEmpirics
