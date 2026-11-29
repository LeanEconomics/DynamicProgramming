/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Tallarini

/-!
# Exercises 14.15–14.18: reverse engineering; incomplete markets with personal SDFs

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.15–14.18,
pp. 621–624.

* Exercise 14.15: with `c' − c = µ + σ_cε'`, `log m' = −δ − (c' − c) + wε' − w²/2`,
  `w = σ_c(1 − γ)`, and `log R_j' = η_j + α_jε' + σ_ju_j' − (α_j² + σ_j²)/2`, `u_j' ⊥ ε'`:
  (a) `E(m'R_j') = 1` iff `η_j = δ + µ − σ_c²(2γ − 1)/2 + γσ_cα_j` (`exercise_14_15_a`);
  (b) `η₁` (`α₁ = 0`) is the log risk-free rate (`exercise_14_15_b`); (c)
  `η_j − η₁ = (γσ_c)α_j`: the risk price of `ε` is `γσ_c`, the `u_j` risk is unpriced
  (`exercise_14_15_c`); (d) `m'` is Tallarini's discount factor (14.7.17) with `β = e^{−δ}` and
  `θ` from (14.7.5) (`exercise_14_15_d`); (e) at `γ = 1`, `w = 0` and `m' = β(C/C')`, time-separable
  log utility (`exercise_14_15_e`).
* Exercises 14.16–14.18: `log Y^i' = log Y^i + g + sε^i'`, CRRA `γ`, `β = e^{−ρ}`. The personal
  discount factor at no trade is `m^i' = β exp(−γ(g + sε^i'))` (`exercise_14_16_a`); it differs
  across consumers exactly when their shocks differ (`exercise_14_16_a_differ`); both price the
  bond at `R = exp(r)`, `r = ρ + γg − s²γ²/2` (`ex1416_Em`, `exercise_14_16_b`), and the
  no-trade allocation clears the bond market. Many discount factors, one price of the payoff `1`
  (`exercise_14_16_c`). With `g = µ + x_t`, `r_t = ρ + γ(µ + x_t) − ½σ²γ²` rises with expected
  growth (`exercise_14_17_a`, `exercise_14_17_b`); with `s = σ_t`, `r_t = ρ + γµ − ½σ_t²γ²` is low
  in volatile periods (`exercise_14_18_a`, `exercise_14_18_b`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.15(a), p. 622: with independent `ε' = ξ₀`, `u_j' = ξ₁`, the Euler equation
(2) `E(m'R_j') = 1` holds iff `η_j = δ + µ − σ_c²(2γ − 1)/2 + γσ_cα_j`. -/
theorem exercise_14_15_a {ξ : Fin 2 → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (δ μ σc γ η α σj : ℝ) :
    ∫ ω, Real.exp (-δ - (μ + σc * ξ 0 ω) + σc * (1 - γ) * ξ 0 ω - (σc * (1 - γ)) ^ 2 / 2) *
        Real.exp (η + α * ξ 0 ω + σj * ξ 1 ω - (α ^ 2 + σj ^ 2) / 2) ∂P = 1 ↔
      η = δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * α := by
  have h := lognormal_integral_exp_shocks hind hlaw
    (-δ - μ - (σc * (1 - γ)) ^ 2 / 2 + η - (α ^ 2 + σj ^ 2) / 2) ![-γ * σc + α, σj]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have e : ∀ ω, Real.exp (-δ - (μ + σc * ξ 0 ω) + σc * (1 - γ) * ξ 0 ω - (σc * (1 - γ)) ^ 2 / 2) *
      Real.exp (η + α * ξ 0 ω + σj * ξ 1 ω - (α ^ 2 + σj ^ 2) / 2) =
      Real.exp ((-δ - μ - (σc * (1 - γ)) ^ 2 / 2 + η - (α ^ 2 + σj ^ 2) / 2) +
        ((-γ * σc + α) * ξ 0 ω + σj * ξ 1 ω)) := by
    intro ω; rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [h, Real.exp_eq_one_iff]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 14.15(b), p. 622: `η₁` (`α₁ = 0`) is the log risk-free rate:
`E m' = exp(−η₁)` with `η₁ = δ + µ − σ_c²(2γ − 1)/2`. -/
theorem exercise_14_15_b {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (δ μ σc γ : ℝ) :
    ∫ ω, Real.exp (-δ - (μ + σc * ε ω) + σc * (1 - γ) * ε ω - (σc * (1 - γ)) ^ 2 / 2) ∂P =
      Real.exp (-(δ + μ - σc ^ 2 * (2 * γ - 1) / 2)) := by
  have e : ∀ ω, -δ - (μ + σc * ε ω) + σc * (1 - γ) * ε ω - (σc * (1 - γ)) ^ 2 / 2 =
      (-δ - μ - (σc * (1 - γ)) ^ 2 / 2) + (-γ * σc) * ε ω := fun ω => by ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε]
  congr 1
  ring

/-- LS, Exercise 14.15(c), p. 622: `η_j = η₁ + (γσ_c)α_j`: the excess expected log return is the
exposure `α_j` times the risk price `γσ_c`; the exposure `σ_j` to `u_j` earns nothing. -/
theorem exercise_14_15_c (δ μ σc γ α : ℝ) :
    (δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * α) -
        (δ + μ - σc ^ 2 * (2 * γ - 1) / 2 + γ * σc * 0) = (γ * σc) * α := by
  ring

/-- LS, Exercise 14.15(d), p. 622: the discount factor (1) is Tallarini's
`m' = β exp(−(c' − c)) exp(wε' − w²/2)` with `β = e^{−δ}` and
`w = σ_c(1 − γ) = −σ_c/(θ(1 − β))`, `θ = −1/((1 − β)(1 − γ))` (14.7.5): the preferences of a
representative consumer with the risk-sensitive recursion (14.7.6). -/
theorem exercise_14_15_d {δ γ : ℝ} (hδ : δ ≠ 0) (hγ : γ ≠ 1) (μ σc e : ℝ) :
    Real.exp (-δ - (μ + σc * e) + σc * (1 - γ) * e - (σc * (1 - γ)) ^ 2 / 2) =
      Real.exp (-δ) * Real.exp (-(μ + σc * e)) *
        lognormal_lr (-σc / (tallarini_theta (Real.exp (-δ)) γ * (1 - Real.exp (-δ)))) e := by
  have hβ : Real.exp (-δ) ≠ 1 := by
    intro h
    rw [Real.exp_eq_one_iff, neg_eq_zero] at h
    exact hδ h
  rw [eq_14_7_16 hβ hγ, lognormal_lr, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- LS, Exercise 14.15(e), p. 622: at `γ = 1`, `w = 0`, the likelihood ratio is one and
`m' = e^{−δ}C/C'`: time-separable log utility. -/
theorem exercise_14_15_e (δ μ σc e : ℝ) :
    Real.exp (-δ - (μ + σc * e) + σc * (1 - 1) * e - (σc * (1 - 1)) ^ 2 / 2) =
      Real.exp (-δ) * Real.exp (-(μ + σc * e)) ∧ lognormal_lr 0 e = 1 := by
  refine ⟨?_, by simp [lognormal_lr]⟩
  rw [← Real.exp_add]
  congr 1
  ring

/-- LS, Exercise 14.16(a), p. 623: at the no-trade allocation `C^i = Y^i` the personal discount
factor of consumer `i` is `β(Y^i'/Y^i)^{−γ} = β exp(−γ(g + sε^i'))`. -/
theorem exercise_14_16_a (β γ g s y e : ℝ) :
    β * (Real.exp (y + g + s * e) / Real.exp y) ^ (-γ) = β * Real.exp (-γ * (g + s * e)) := by
  rw [← Real.exp_sub, ← Real.exp_mul]
  congr 2
  ring

/-- LS, Exercise 14.16(a): the personal discount factors of the two consumers agree in a state iff
their endowment shocks agree there (`β > 0`, `γs ≠ 0`). -/
theorem exercise_14_16_a_differ {β γ s : ℝ} (hβ : 0 < β) (hγs : γ * s ≠ 0) (g e₁ e₂ : ℝ) :
    β * Real.exp (-γ * (g + s * e₁)) = β * Real.exp (-γ * (g + s * e₂)) ↔ e₁ = e₂ := by
  constructor
  · intro h
    have h' := Real.exp_injective (mul_left_cancel₀ hβ.ne' h)
    have : γ * s * (e₁ - e₂) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hγs
    · linarith
  · rintro rfl; rfl

/-- LS, Exercises 14.16–14.18: for `ε' ∼ N(0, 1)`, `E[e^{−ρ}exp(−γ(g + sε'))] = exp(−r)` with
`r = ρ + γg − s²γ²/2`. -/
theorem ex1416_Em {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ g s : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (g + s * ε ω)) ∂P =
      Real.exp (-(ρ + γ * g - s ^ 2 * γ ^ 2 / 2)) := by
  have e : ∀ ω, Real.exp (-ρ) * Real.exp (-γ * (g + s * ε ω)) =
      Real.exp ((-ρ - γ * g) + (-γ * s) * ε ω) := fun ω => by
    rw [← Real.exp_add]; congr 1; ring
  simp only [e]
  rw [lognormal_integral_exp_affine hε]
  congr 1
  ring

/-- LS, Exercise 14.16(b), p. 623: with `β = e^{−ρ}` and `r = ρ + γµ − ½σ²γ²`, each consumer's
Euler equation for the bond, `R_tE_t m^i' = 1`, holds at `C^i = Y^i`, `b^i = 0` (at which the
budget constraints hold with equality and the bond market clears). -/
theorem exercise_14_16_b {ε₁ ε₂ : Ω → ℝ} (h₁ : HasLaw ε₁ (gaussianReal 0 1) P)
    (h₂ : HasLaw ε₂ (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    Real.exp (ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) *
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₁ ω)) ∂P = 1 ∧
      Real.exp (ρ + γ * μ - σ ^ 2 * γ ^ 2 / 2) *
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₂ ω)) ∂P = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [ex1416_Em (by assumption), ← Real.exp_add]
    simp

/-- LS, Exercise 14.16(c), p. 623: the economy has many stochastic discount factors (one per
consumer, different whenever the shocks differ) but they all assign the same price
`exp(−r)` to the one traded payoff, the bond. -/
theorem exercise_14_16_c {ε₁ ε₂ : Ω → ℝ} (h₁ : HasLaw ε₁ (gaussianReal 0 1) P)
    (h₂ : HasLaw ε₂ (gaussianReal 0 1) P) (ρ γ μ σ : ℝ) :
    ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₁ ω)) ∂P =
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σ * ε₂ ω)) ∂P := by
  rw [ex1416_Em h₁, ex1416_Em h₂]

/-- LS, Exercise 14.17(a), p. 623: with `log Y^i' = log Y^i + µ + x_t + σε^i'`, the no-trade
allocation is supported by `r_t = ρ + γ(µ + x_t) − ½σ²γ²`: `exp(r_t)E_tm^i' = 1`. -/
theorem exercise_14_17_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σ x : ℝ) :
    Real.exp (ρ + γ * (μ + x) - σ ^ 2 * γ ^ 2 / 2) *
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * ((μ + x) + σ * ε ω)) ∂P = 1 := by
  rw [ex1416_Em hε, ← Real.exp_add]
  simp

/-- LS, Exercise 14.17(b), p. 624: the risk-free rate moves with the predictable component of
endowment growth: `r_t` is strictly increasing in `x_t` (`γ > 0`): the intertemporal-substitution
motive. -/
theorem exercise_14_17_b {γ : ℝ} (hγ : 0 < γ) (ρ μ σ : ℝ) :
    StrictMono fun x => ρ + γ * (μ + x) - σ ^ 2 * γ ^ 2 / 2 := by
  intro x y hxy
  simp only
  nlinarith

/-- LS, Exercise 14.18(a), p. 624: with `log Y^i' = log Y^i + µ + σ_tε^i'`, the no-trade allocation
is supported by `r_t = ρ + γµ − ½σ_t²γ²` (the law of `log σ_t²` does not enter the one-period
rate). -/
theorem exercise_14_18_a {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (ρ γ μ σt : ℝ) :
    Real.exp (ρ + γ * μ - σt ^ 2 * γ ^ 2 / 2) *
      ∫ ω, Real.exp (-ρ) * Real.exp (-γ * (μ + σt * ε ω)) ∂P = 1 := by
  rw [ex1416_Em hε, ← Real.exp_add]
  simp

/-- LS, Exercise 14.18(b), p. 624: risk-free rates are low when volatility is high: `r_t` is
strictly decreasing in `σ_t²` (`γ ≠ 0`), the precautionary-saving motive. -/
theorem exercise_14_18_b {γ : ℝ} (hγ : γ ≠ 0) (ρ μ : ℝ) :
    StrictAnti fun v => ρ + γ * μ - v * γ ^ 2 / 2 := by
  intro x y hxy
  have : 0 < γ ^ 2 := by positivity
  simp only
  nlinarith

end LS.AssetPricingEmpirics
