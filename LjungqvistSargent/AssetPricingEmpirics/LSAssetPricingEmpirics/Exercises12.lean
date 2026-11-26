/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises1
import LSAssetPricingEmpirics.AffineRiskPrices
import LSAssetPricingEmpirics.CRRAFailure

/-!
# Exercises 14.23–14.24: reverse engineering an Arrow kernel; unpriced risk

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.23–14.24,
pp. 628–630.

* Exercise 14.23. As printed, the kernel (1) has `+(x' − x − µ)²/(2σ_x²)` in the exponent and
  is not integrable for any parameters (`exercise_14_23_printed_not_integrable`); with the sign
  corrected and read as a density in `x' = log X'`,
  `Q(x, x') = exp(−ρ − γ(x' − x))φ(x'; x + µ, σ_x²)` (`ex1423_Q`). (a) It is the Arrow kernel of a
  representative consumer with CRRA `γ`, `β = e^{−ρ}`, endowment `X` with `log X` a random walk with
  drift `µ` and innovations `N(0, σ_x²)` (`exercise_14_23_a`). (c) The one-period risk-free
  claim costs `exp(−r)`, `r = ρ + γµ − γ²σ_x²/2` (`exercise_14_23_c`). (d) Given that physical
  law, the discount factor is `m = Q/φ = exp(−ρ − γ(x' − x))` (`exercise_14_23_d`), but `Q` alone
  does not identify the pair: it is also `exp(−r)` times the risk-neutral density
  `φ(x'; x + µ − γσ_x², σ_x²)` (`exercise_14_23_d_not_unique`). (e) The market price of risk is
  `(exp(γ²σ_x²) − 1)^{1/2}` (`exercise_14_23_e`), increasing in `γ ≥ 0`
  (`crra_market_price_strictMono`).
* Exercise 14.24 (with the printed `α_z(j)` in `η_t(j)` read as `η_z(j)` and `u_{t+j}` as
  `u_{t+1}`): the shocks are `ε' = ξ(inl ·)` and `u' = ξ(inr ·)`, all independent `N(0, 1)`.
  (a) `E_tR_j' = exp(ν_t(j))` (`exercise_14_24_a`); (b) `E_t(m'R_j') = 1` iff
  `ν_t(j) = r_t + α_t(j)·λ_t` (`exercise_14_24_b`); (c)–(d) the exposure `α_t(j)` to the priced
  shocks earns `α_t(j)·λ_t`, while the exposure `η_t(j)` to `u'`, orthogonal to `m'`, earns
  nothing: the pricing condition does not depend on `η_t(j)` (`exercise_14_24_d`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, Exercise 14.23(1), corrected: `Q(x, x') = exp(−ρ − γ(x' − x))φ(x'; x + µ, σ_x²)`, a
density in `x' = log X'`. -/
noncomputable def ex1423_Q (ρ γ μ σ x x' : ℝ) : ℝ :=
  Real.exp (-ρ - γ * (x' - x)) * gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x'

/-- LS, Exercise 14.23, p. 628, printed: with `+(x' − x − µ)²/(2σ_x²)` in the exponent the
kernel is not integrable over `x'`, so no claim has a finite price. -/
theorem exercise_14_23_printed_not_integrable {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x : ℝ) :
    ¬ Integrable (fun x' : ℝ => (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2))) := by
  intro h
  have hσ2 : 0 < σ ^ 2 := by positivity
  set c := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-ρ - γ * μ - γ ^ 2 * σ ^ 2 / 2)
  have hc : 0 < c := by positivity
  have hlow : ∀ x' : ℝ, c ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2)) := by
    intro x'
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have key : -ρ - γ * (x' - x) + (x' - x - μ) ^ 2 / (2 * σ ^ 2) -
        (-ρ - γ * μ - γ ^ 2 * σ ^ 2 / 2) = (x' - x - μ - γ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by
      field_simp; ring
    have : 0 ≤ (x' - x - μ - γ * σ ^ 2) ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  have hconst : Integrable (fun _ : ℝ => c) :=
    h.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun x' => by
      rw [Real.norm_eq_abs, abs_of_pos hc]; exact hlow x')
  rcases integrable_const_iff.1 hconst with h0 | hfin
  · exact hc.ne' h0
  · have := hfin.measure_univ_lt_top
    rw [Real.volume_univ] at this
    exact lt_irrefl _ this

/-- LS, Exercise 14.23(a), p. 629: `Q(x, x') = e^{−ρ}(X'/X)^{−γ}φ(x'; x + µ, σ_x²)`: the Arrow
kernel of a representative consumer with CRRA `γ` and `β = e^{−ρ}` who consumes the endowment
`X`, `log X' = log X + µ + σ_xε'`, `ε' ∼ N(0, 1)`. -/
theorem exercise_14_23_a (ρ γ μ σ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' = Real.exp (-ρ) * (Real.exp x' / Real.exp x) ^ (-γ) *
      gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' := by
  rw [ex1423_Q, ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  ring

/-- LS, Exercise 14.23(c), p. 629: the one-period risk-free claim costs
`∫Q(x, x')dx' = exp(−r)`, so its yield is `r = ρ + γµ − γ²σ_x²/2`. -/
theorem exercise_14_23_c {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x : ℝ) :
    ∫ x', ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) ∧
      -Real.log (∫ x', ex1423_Q ρ γ μ σ x x') = ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2 := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  have h : ∫ x', ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) := by
    have e : (fun x' => ex1423_Q ρ γ μ σ x x') = fun x' =>
        gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' • Real.exp ((-ρ + γ * x) + (-γ) * x') := by
      funext x'
      rw [ex1423_Q, smul_eq_mul, mul_comm]
      congr 2
      ring
    rw [e, ← integral_gaussianReal_eq_integral_smul hv, ex142_integral_exp,
      Real.coe_toNNReal _ (sq_nonneg σ)]
    congr 1
    ring
  exact ⟨h, by rw [h, Real.log_exp, neg_neg]⟩

/-- LS, Exercise 14.23(d), p. 629: given the physical density `φ(x'; x + µ, σ_x²)`, the
stochastic discount factor is `m(x, x') = Q(x, x')/φ(x'; x + µ, σ_x²) = exp(−ρ − γ(x' − x))`. -/
theorem exercise_14_23_d {σ : ℝ} (hσ : σ ≠ 0) (ρ γ μ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' / gaussianPDFReal (x + μ) (σ ^ 2).toNNReal x' =
      Real.exp (-ρ - γ * (x' - x)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  rw [ex1423_Q, mul_div_assoc, div_self (gaussianPDFReal_pos _ _ _ hv).ne', mul_one]

/-- LS, Exercise 14.23(d): the kernel alone does not pin down the pair (discount factor,
physical law): `Q(x, x') = exp(−r)φ(x'; x + µ − γσ_x², σ_x²)` with the constant discount factor
`exp(−r)` and the risk-neutral density. -/
theorem exercise_14_23_d_not_unique (ρ γ μ σ x x' : ℝ) :
    ex1423_Q ρ γ μ σ x x' = Real.exp (-(ρ + γ * μ - γ ^ 2 * σ ^ 2 / 2)) *
      gaussianPDFReal (x + μ - γ * σ ^ 2) (σ ^ 2).toNNReal x' := by
  rw [ex1423_Q]
  simp only [gaussianPDFReal]
  rw [Real.coe_toNNReal _ (sq_nonneg σ)]
  rcases eq_or_ne σ 0 with h | h
  · subst h; simp
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 h
  rw [mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- LS, Exercise 14.23(e), p. 629: for `m = e^{−ρ}exp(−γµ − γσ_xε')`, `σ(m) = E(m)(exp(σ_x²γ²) −
1)^{1/2}`: the market price of risk `(exp(σ_x²γ²) − 1)^{1/2} ≈ γσ_x`, which reaches the
Hansen–Jagannathan bounds only for large `γσ_x`. -/
theorem exercise_14_23_e [IsProbabilityMeasure P] {ε : Ω → ℝ} (hε : HasLaw ε (gaussianReal 0 1) P)
    (ρ γ μ σ : ℝ) :
    Real.sqrt Var[fun ω => Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * ε ω); P] /
        ∫ ω, Real.exp (-ρ) * Real.exp (-γ * μ - γ * σ * ε ω) ∂P =
      Real.sqrt (Real.exp (σ ^ 2 * γ ^ 2) - 1) := by
  rw [eq_14_6_7 hε (Real.exp_pos _), eq_14_6_6 hε]
  have : 0 < Real.exp (-ρ) * Real.exp (-γ * μ + σ ^ 2 * γ ^ 2 / 2) := by positivity
  field_simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `a·ξ` for `a = (α, η)` on `ι ⊕ κ` splits as `α·ε + η·u`. -/
theorem ex1424_dot (α : ι → ℝ) (η : κ → ℝ) (ξ : ι ⊕ κ → ℝ) :
    Sum.elim α η ⬝ᵥ ξ = α ⬝ᵥ (fun k => ξ (Sum.inl k)) + η ⬝ᵥ (fun j => ξ (Sum.inr j)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- LS, Exercise 14.24(a), p. 630: `E_tR_j' = exp(ν)` for
`R_j' = exp(ν − ½α·α − ½η·η + α·ε' + η·u')`. -/
theorem exercise_14_24_a {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (ν : ℝ) (α : ι → ℝ) (η : κ → ℝ) :
    ∫ ω, Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
      η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = Real.exp ν := by
  have h := affine_integral_exp hind hlaw (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2) (Sum.elim α η)
  simp only [ex1424_dot, Sum.elim_inl, Sum.elim_inr] at h
  have e : ∀ ω, ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
      η ⬝ᵥ (fun j => ξ (Sum.inr j) ω) = ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 +
        (α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) + η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) := fun ω => by ring
  simp only [e]
  rw [h]
  congr 1
  ring

/-- LS, Exercise 14.24(b), p. 630: with `m' = exp(−r − ½λ·λ − λ·ε')`, `E_t(m'R_j') = 1` iff
`ν = r + α·λ`. -/
theorem exercise_14_24_b {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (r ν : ℝ) (lam α : ι → ℝ) (η : κ → ℝ) :
    ∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1 ↔ ν = r + α ⬝ᵥ lam := by
  have h := affine_integral_exp hind hlaw (-r - lam ⬝ᵥ lam / 2 + ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2)
    (Sum.elim (α - lam) η)
  simp only [ex1424_dot, Sum.elim_inl, Sum.elim_inr] at h
  have e : ∀ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
      Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
        η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) =
      Real.exp ((-r - lam ⬝ᵥ lam / 2 + ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2) +
        ((α - lam) ⬝ᵥ (fun k => ξ (Sum.inl k) ω) + η ⬝ᵥ (fun j => ξ (Sum.inr j) ω))) := by
    intro ω
    rw [← Real.exp_add, sub_dotProduct]
    congr 1
    ring
  simp only [e]
  rw [h, Real.exp_eq_one_iff]
  have hq : (α - lam) ⬝ᵥ (α - lam) = α ⬝ᵥ α - 2 * (α ⬝ᵥ lam) + lam ⬝ᵥ lam := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm lam α]
    ring
  rw [hq]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 14.24(c)–(d), p. 630: `ν` depends on `α` through the priced exposure `α·λ` and
not at all on `η`: the pricing condition holds for one loading `η` on the unpriced shock iff it
holds for any other `η'`. -/
theorem exercise_14_24_d {ξ : ι ⊕ κ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hlaw : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P) (r ν : ℝ) (lam α : ι → ℝ) (η η' : κ → ℝ) :
    (∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η ⬝ᵥ η / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1) ↔
      (∫ ω, Real.exp (-r - lam ⬝ᵥ lam / 2 - lam ⬝ᵥ (fun k => ξ (Sum.inl k) ω)) *
        Real.exp (ν - α ⬝ᵥ α / 2 - η' ⬝ᵥ η' / 2 + α ⬝ᵥ (fun k => ξ (Sum.inl k) ω) +
          η' ⬝ᵥ (fun j => ξ (Sum.inr j) ω)) ∂P = 1) := by
  rw [exercise_14_24_b hind hlaw, exercise_14_24_b hind hlaw]

end LS.AssetPricingEmpirics
