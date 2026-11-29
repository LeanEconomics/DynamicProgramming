/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSTimeSeries.Regression
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Gaussian likelihoods and Bayes' law

Ljungqvist and Sargent (LS), footnote 4 (p. 42), §2.6 (pp. 55–56) and §2.8 (pp. 61–62).

* The multivariate normal density of footnote 4 (`lik_gaussDensity`), positive when `det Σ > 0`
  (`lik_gaussDensity_pos`), and its logarithm (`lik_log_gaussDensity`):
  `log f(z) = −.5n log(2π) − .5 log det Σ − .5(z − µ)'Σ⁻¹(z − µ)`.
* (2.6.3) (`eq_2_6_3`): the conditional log density of `x_{t+1}` given `x_t` in (2.4.1) with
  Gaussian shocks; (2.8.3) (`eq_2_8_3`): the conditional log density of `y_t` given `y^{t−1}`
  from the Kalman filter's `Gx̂_t, Ω_t`.
* The factorisations (2.6.1)–(2.6.2) and (2.8.2): a likelihood built recursively from positive
  conditional densities (`lik_joint`) satisfies `f_{T+1} = f(·|·) f_T` (`eq_2_6_2`) and its log
  is the sum of the conditional log densities (`lik_log_joint`).
* Bayes' law (p. 62): the posterior `f(y|θ)p̃(θ)/∫f(y|θ)p̃(θ)dθ` is a probability density
  (`lik_posterior_integral`, `lik_posterior_nonneg`), and its discrete form used in
  Exercise 2.3 (`lik_posterior_discrete`).
-/

namespace LS.TimeSeries

open Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- LS, footnote 4, p. 42: the density of `N(µ, Σ)` on `ℝⁿ`,
`f(z) = (2π)^{−.5n} |Σ|^{−.5} exp(−.5(z − µ)'Σ⁻¹(z − µ))`. -/
noncomputable def lik_gaussDensity (m : n → ℝ) (S : Matrix n n ℝ) (z : n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 / 2 : ℝ) * Fintype.card n) * S.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2) * ((z - m) ⬝ᵥ (S⁻¹ *ᵥ (z - m))))

/-- The normal density is positive when `det Σ > 0`. -/
theorem lik_gaussDensity_pos (m : n → ℝ) {S : Matrix n n ℝ} (hS : 0 < S.det) (z : n → ℝ) :
    0 < lik_gaussDensity m S z := by
  unfold lik_gaussDensity
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  positivity

/-- LS, footnote 4 and (2.6.3), p. 56: the log of the normal density,
`log f(z) = −.5n log(2π) − .5 log det Σ − .5(z − µ)'Σ⁻¹(z − µ)`. -/
theorem lik_log_gaussDensity (m : n → ℝ) {S : Matrix n n ℝ} (hS : 0 < S.det) (z : n → ℝ) :
    Real.log (lik_gaussDensity m S z) = -(1 / 2) * Fintype.card n * Real.log (2 * Real.pi) -
      (1 / 2) * Real.log S.det - (1 / 2) * ((z - m) ⬝ᵥ (S⁻¹ *ᵥ (z - m))) := by
  unfold lik_gaussDensity
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h2, Real.log_rpow hS, Real.log_exp]
  ring

/-- LS, (2.6.3), p. 56: with Gaussian shocks the conditional distribution of `x_{t+1}` given
`x_t` is `N(Ax_t, CC')`, so (when `det CC' > 0`)
`log f(x_{t+1} | x_t) = −.5n log(2π) − .5 log det(CC') − .5e'(CC')⁻¹e`,
`e = x_{t+1} − Ax_t`. -/
theorem eq_2_6_3 {k : Type*} [Fintype k] (A : Matrix n n ℝ) (C : Matrix n k ℝ)
    (hC : 0 < (C * Cᵀ).det) (x x' : n → ℝ) :
    Real.log (lik_gaussDensity (A *ᵥ x) (C * Cᵀ) x') =
      -(1 / 2) * Fintype.card n * Real.log (2 * Real.pi) - (1 / 2) * Real.log (C * Cᵀ).det -
        (1 / 2) * ((x' - A *ᵥ x) ⬝ᵥ ((C * Cᵀ)⁻¹ *ᵥ (x' - A *ᵥ x))) :=
  lik_log_gaussDensity _ hC x'

omit [DecidableEq n] in
/-- LS, (2.8.3), p. 61: `y_t | y^{t−1} ∼ N(Gx̂_t, Ω_t)`, so with the innovation
`a_t = y_t − Gx̂_t`, `log f(y_t | y^{t−1}) = −.5m log(2π) − .5 log det Ω_t − .5a_t'Ω_t⁻¹a_t`. -/
theorem eq_2_8_3 {m : Type*} [Fintype m] [DecidableEq m] (G : Matrix m n ℝ) (xhat : n → ℝ)
    {Om : Matrix m m ℝ} (hOm : 0 < Om.det) (y : m → ℝ) :
    Real.log (lik_gaussDensity (G *ᵥ xhat) Om y) =
      -(1 / 2) * Fintype.card m * Real.log (2 * Real.pi) - (1 / 2) * Real.log Om.det -
        (1 / 2) * ((y - G *ᵥ xhat) ⬝ᵥ (Om⁻¹ *ᵥ (y - G *ᵥ xhat))) :=
  lik_log_gaussDensity _ hOm y

/-! ### The factorisations (2.6.1)–(2.6.2) and (2.8.2) -/

/-- LS, (2.6.1)–(2.6.2) and (2.8.2): the likelihood of `(x₀, …, x_T)` built from the initial
density `f(x₀)` and the conditional densities `f(x_{t+1} | x_t, …)` (here `c t`). -/
def lik_joint (f0 : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ := f0 * ∏ t ∈ Finset.range T, c t

/-- LS, (2.6.2), p. 56: the recursive form
`f(x_{T+1}, …, x₀) = f(x_{T+1} | x_T, …) f(x_T, …, x₀)`. -/
theorem eq_2_6_2 (f0 : ℝ) (c : ℕ → ℝ) (T : ℕ) :
    lik_joint f0 c (T + 1) = c T * lik_joint f0 c T := by
  simp only [lik_joint, Finset.prod_range_succ]
  ring

/-- LS, (2.6.2) and (2.8.2)–(2.8.3), pp. 56 and 61: with positive densities, the log likelihood is
the sum of the conditional log densities, `log f = log f(x₀) + Σ_t log f(x_{t+1} | ·)`. -/
theorem lik_log_joint {f0 : ℝ} {c : ℕ → ℝ} (h0 : 0 < f0) (hc : ∀ t, 0 < c t) (T : ℕ) :
    Real.log (lik_joint f0 c T) = Real.log f0 + ∑ t ∈ Finset.range T, Real.log (c t) := by
  rw [lik_joint, Real.log_mul h0.ne' (Finset.prod_ne_zero_iff.2 fun t _ => (hc t).ne'),
    Real.log_prod fun t _ => (hc t).ne']

/-! ### Bayes' law (p. 62) -/

/-- LS, p. 62 (Bayes' law): if `0 < ∫ f(y|θ)p̃(θ)dθ`, the posterior
`p̃(θ|y) = f(y|θ)p̃(θ)/∫f(y|θ)p̃(θ)dθ` integrates to one. -/
theorem lik_posterior_integral {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) (g : Θ → ℝ)
    (hpos : 0 < ∫ θ, g θ ∂ν) : ∫ θ, g θ / ∫ θ', g θ' ∂ν ∂ν = 1 := by
  rw [integral_div]
  exact div_self hpos.ne'

/-- LS, p. 62: the posterior is nonnegative when the likelihood and the prior are. -/
theorem lik_posterior_nonneg {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) {f p : Θ → ℝ}
    (hf : ∀ θ, 0 ≤ f θ) (hp : ∀ θ, 0 ≤ p θ) (θ : Θ) :
    0 ≤ f θ * p θ / ∫ θ', f θ' * p θ' ∂ν :=
  div_nonneg (mul_nonneg (hf θ) (hp θ)) (integral_nonneg fun θ' => mul_nonneg (hf θ') (hp θ'))

/-- LS, p. 62, and Exercise 2.3(d): Bayes' law over finitely many models,
`Prob(Mᵢ | data) = Prob(data | Mᵢ)Prob(Mᵢ) / Σⱼ Prob(data | Mⱼ)Prob(Mⱼ)`, is a probability
distribution when the marginal probability of the data is positive. -/
theorem lik_posterior_discrete {M : Type*} [Fintype M] (L p : M → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hp : ∀ i, 0 ≤ p i) (hpos : 0 < ∑ j, L j * p j) :
    (∀ i, 0 ≤ L i * p i / ∑ j, L j * p j) ∧ ∑ i, L i * p i / ∑ j, L j * p j = 1 := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hL i) (hp i)) hpos.le, ?_⟩
  rw [← Finset.sum_div]
  exact div_self hpos.ne'

end LS.TimeSeries
