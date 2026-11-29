/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises1
import LSAssetPricingEmpirics.Exercises5

/-!
# Exercise 14.11: stochastic volatility

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.11,
pp. 619–620. Consumption `c_{t+1} = µ + c_t + σ_c(s_t)ε_{t+1}`, `s_t` a two-state chain with
`σ_c(0) = σ_L < σ_H = σ_c(1)`, transition matrix `[[π₀, 1 − π₀], [1 − π₁, π₁]]`.

* (a)–(b) `m' = β(C'/C)^{−γ} = β exp(−γ(µ + σ_c(s)ε'))` (`exercise_14_11_b`).
* (c) `E_tm' = q₁(s) = β exp(−γµ + γ²σ_c(s)²/2)` (`exercise_14_11_c`); the bond is dearer, the
  short rate lower, in the volatile state: a precautionary effect (`exercise_14_11_c_vol`).
* (d) `E_t(m'm'') = q₁(s)∑_{s'}P(s, s')q₁(s')` (`exercise_14_11_d`).
* (e) the two-period bond is dearer in the volatile state too:
  `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0` (`exercise_14_11_e`).
* (f) with `s_t` hidden, the price is the belief-weighted `∑_sπ̃_t(s)q₁(s)`
  (`exercise_14_11_f_price`), and the belief is updated by Bayes' law on the observed growth and
  then propagated by `P` (the Hamilton filter), which yields a probability vector
  (`exercise_14_11_f_filter`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.11(c): the one-period bond price `q₁(σ) = β exp(−γµ + γ²σ²/2)` in a state
with volatility `σ`. -/
noncomputable def ex1411_q1 (β γ μ σ : ℝ) : ℝ := β * Real.exp (-γ * μ + γ ^ 2 * σ ^ 2 / 2)

/-- LS, Exercise 14.11(a)–(b), p. 619: `m' = β(C'/C)^{−γ} = β exp(−γ(µ + σ_c(s)ε'))`. -/
theorem exercise_14_11_b (β γ μ σ c e : ℝ) :
    β * (Real.exp (μ + c + σ * e) / Real.exp c) ^ (-γ) = β * Real.exp (-γ * (μ + σ * e)) := by
  have h := exercise_14_9_a β γ μ 0 σ c e
  simp only [add_zero] at h
  exact h

/-- LS, Exercise 14.11(c), p. 619: `E_tm' = β exp(−γµ + γ²σ_c(s_t)²/2)`. -/
theorem exercise_14_11_c {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P) (β γ μ σ : ℝ) :
    ∫ ω, β * Real.exp (-γ * (μ + σ * ε ω)) ∂P = ex1411_q1 β γ μ σ := by
  have h := exercise_14_9_b hε β γ μ 0 σ
  simp only [add_zero] at h
  exact h

/-- LS, Exercise 14.11(c): with `γ ≠ 0`, `β > 0` and `0 ≤ σ_L < σ_H`, `q₁(σ_L) < q₁(σ_H)`:
the risk-free rate is lower in the high-volatility state. -/
theorem exercise_14_11_c_vol {β γ σL σH : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hL : 0 ≤ σL)
    (hLH : σL < σH) (μ : ℝ) : ex1411_q1 β γ μ σL < ex1411_q1 β γ μ σH := by
  unfold ex1411_q1
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
  have h1 : σL ^ 2 < σH ^ 2 := pow_lt_pow_left₀ hLH hL two_ne_zero
  have h2 : 0 < γ ^ 2 := by positivity
  nlinarith

/-- LS, Exercise 14.11(d): the two-period price
`q₂(s) = ∑_{s'}P(s, s')E[m'm'' | s, s']`, `(ε', ε'') ∼ N(0, 1) ⊗ N(0, 1)`. -/
noncomputable def ex1411_q2 (β γ μ π₀ π₁ : ℝ) (σ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑ j, ex142_P π₀ π₁ i j * ∫ p : ℝ × ℝ, β * Real.exp (-γ * (μ + σ i * p.1)) *
    (β * Real.exp (-γ * (μ + σ j * p.2))) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))

/-- LS, Exercise 14.11(d), p. 620: `E_t(m_{t+1}m_{t+2}) = q₁(s_t)∑_{s'}P(s_t, s')q₁(s')`. -/
theorem exercise_14_11_d (β γ μ π₀ π₁ : ℝ) (σ : Fin 2 → ℝ) (i : Fin 2) :
    ex1411_q2 β γ μ π₀ π₁ σ i =
      ex1411_q1 β γ μ (σ i) * ∑ j, ex142_P π₀ π₁ i j * ex1411_q1 β γ μ (σ j) := by
  rw [ex1411_q2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : ∀ s : ℝ, ∫ x, β * Real.exp (-γ * (μ + s * x)) ∂(gaussianReal 0 1) =
      ex1411_q1 β γ μ s := by
    intro s
    have e : (fun x => β * Real.exp (-γ * (μ + s * x))) =
        fun x => β * Real.exp (-γ * μ + (-γ * s) * x) := by
      funext x; congr 2; ring
    rw [e, integral_const_mul, ex142_integral_exp, ex1411_q1]
    congr 2
    push_cast
    ring
  rw [integral_prod_mul (fun x => β * Real.exp (-γ * (μ + σ i * x)))
    (fun y => β * Real.exp (-γ * (μ + σ j * y))), hq, hq]
  ring

/-- LS, Exercise 14.11(e), p. 620: two-period bonds are also dearer (long rates lower) in the
volatile state: `q₂(1) − q₂(0) = (q₁(1) − q₁(0))(π₁q₁(1) + π₀q₁(0)) > 0`. -/
theorem exercise_14_11_e {β γ σL σH π₀ π₁ : ℝ} (hβ : 0 < β) (hγ : γ ≠ 0) (hL : 0 ≤ σL)
    (hLH : σL < σH) (h₀ : 0 < π₀) (h₁ : 0 < π₁) (μ : ℝ) :
    ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 - ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 =
      (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
        (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) ∧
    ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 < ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 := by
  have hd := exercise_14_11_c_vol hβ hγ hL hLH μ
  have ha : 0 < ex1411_q1 β γ μ σL := mul_pos hβ (Real.exp_pos _)
  have key : ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 1 - ex1411_q2 β γ μ π₀ π₁ ![σL, σH] 0 =
      (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
        (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) := by
    rw [exercise_14_11_d, exercise_14_11_d, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [ex142_P]
    ring
  refine ⟨key, ?_⟩
  have : 0 < (ex1411_q1 β γ μ σH - ex1411_q1 β γ μ σL) *
      (π₁ * ex1411_q1 β γ μ σH + π₀ * ex1411_q1 β γ μ σL) := by
    apply mul_pos (by linarith)
    have := mul_pos h₁ (ha.trans hd)
    have := mul_pos h₀ ha
    linarith
  linarith

/-- LS, Exercise 14.11(f), p. 620: if the consumer holds belief `π̃(s)` about the hidden state,
the expectation of `m'` is the belief-weighted mixture of the full-information expectations:
`∑_sπ̃(s)E[m' | s] = ∑_sπ̃(s)q₁(σ_c(s))`. -/
theorem exercise_14_11_f_price (β γ μ : ℝ) (σ πt : Fin 2 → ℝ) :
    ∑ s, πt s * ∫ x, β * Real.exp (-γ * (μ + σ s * x)) ∂(gaussianReal 0 1) =
      ∑ s, πt s * ex1411_q1 β γ μ (σ s) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have e : (fun x => β * Real.exp (-γ * (μ + σ s * x))) =
      fun x => β * Real.exp (-γ * μ + (-γ * σ s) * x) := by
    funext x; congr 2; ring
  rw [e, integral_const_mul, ex142_integral_exp, ex1411_q1]
  congr 2
  push_cast
  ring

/-- LS, Exercise 14.11(f): one step of the Hamilton filter: after observing growth `g`,
`π̃'(s') = ∑_sπ̃(s)f_s(g)P(s, s')/∑_sπ̃(s)f_s(g)`, `f_s` the `N(µ, σ_c(s)²)` density. -/
noncomputable def ex1411_filter (π₀ π₁ μ : ℝ) (σ πt : Fin 2 → ℝ) (g : ℝ) (s' : Fin 2) : ℝ :=
  (∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g * ex142_P π₀ π₁ s s') /
    ∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g

/-- LS, Exercise 14.11(f): the filtered belief is a probability vector (for a prior belief that is
one, with `σ_c(s) ≠ 0` and `π₀, π₁ ∈ [0, 1]`). -/
theorem exercise_14_11_f_filter {π₀ π₁ : ℝ} (h₀ : 0 ≤ π₀) (h₀' : π₀ ≤ 1) (h₁ : 0 ≤ π₁)
    (h₁' : π₁ ≤ 1) (μ : ℝ) {σ πt : Fin 2 → ℝ} (hσ : ∀ s, σ s ≠ 0) (hπ : ∀ s, 0 ≤ πt s)
    (hπ1 : ∑ s, πt s = 1) (g : ℝ) :
    (∀ s', 0 ≤ ex1411_filter π₀ π₁ μ σ πt g s') ∧ ∑ s', ex1411_filter π₀ π₁ μ σ πt g s' = 1 := by
  have hf : ∀ s, 0 < gaussianPDFReal μ (σ s ^ 2).toNNReal g := fun s =>
    gaussianPDFReal_pos _ _ _ (by
      intro h
      rw [Real.toNNReal_eq_zero] at h
      have := hσ s
      have : 0 < σ s ^ 2 := by positivity
      linarith)
  have hP : ∀ s s', 0 ≤ ex142_P π₀ π₁ s s' := fun s s' => by
    fin_cases s <;> fin_cases s' <;> simp [ex142_P] <;> linarith
  have hD : 0 < ∑ s, πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g := by
    obtain ⟨s, hs⟩ : ∃ s, 0 < πt s := by
      by_contra h
      simp only [not_exists, not_lt] at h
      have : ∑ s, πt s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (h s) (hπ s)
      rw [hπ1] at this
      exact one_ne_zero this
    refine lt_of_lt_of_le (mul_pos hs (hf s)) ?_
    exact Finset.single_le_sum (f := fun k => πt k * gaussianPDFReal μ (σ k ^ 2).toNNReal g)
      (fun k _ => mul_nonneg (hπ k) (hf k).le) (Finset.mem_univ s)
  refine ⟨fun s' => div_nonneg (Finset.sum_nonneg fun s _ =>
    mul_nonneg (mul_nonneg (hπ s) (hf s).le) (hP s s')) hD.le, ?_⟩
  simp only [ex1411_filter]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hrow : ∀ s, ∑ s', πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g * ex142_P π₀ π₁ s s' =
      πt s * gaussianPDFReal μ (σ s ^ 2).toNNReal g := by
    intro s
    rw [← Finset.mul_sum, Fin.sum_univ_two]
    fin_cases s <;> simp [ex142_P]
  rw [Finset.sum_congr rfl fun s _ => hrow s, div_self hD.ne']

end LS.AssetPricingEmpirics
