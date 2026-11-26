/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.RiskNeutral
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Exercise 14.19: relative entropy of a Gaussian likelihood ratio

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercise 14.19,
pp. 624–625. The shock `ε' ∼ N(0, I)` is a finite family of independent `N(0, 1)` variables.

* (a) `x' = µ + φx + Cε'` has the moment generating function of `N(µ + φx, CC′)`
  (`exercise_14_19_a`, from `rn_physical_mgf`); a real variable whose moment generating function
  is that of `N(m, v)` has law `N(m, v)` (`ex1419_hasLaw_of_mgf`, by Mathlib's uniqueness of the
  complex moment generating function).
* (b) `l(ε'; λ) = exp(−λ·λ/2 − λ·ε')`, `λ = λ₀ + λ₁′x`, is positive, lognormal and has mean one
  (`exercise_14_19_b`); (c) it is therefore the density of a probability measure, the twisted
  law, with respect to the physical one (`exercise_14_19_c`).
* (d) under the twisted law `x' ∼ N(µ + φx − Cλ, CC′)` (`exercise_14_19_d`, from
  `rn_twist_mgf`); (e) under it `ε' ∼ N(−λ, I)` (`exercise_14_19_e_twist`), and the relative
  entropy is `E[l log l] = λ·λ/2` (`exercise_14_19_e`), from `E[Y e^{−Y}] = −v e^{v/2}` for
  `Y = λ·ε'`, `v = λ·λ`, the derivative of the moment generating function
  (`ex1419_integral_mul_exp`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- A real random variable whose moment generating function is `t ↦ exp(mt + vt²/2)` for all
`t` has law `N(m, v)`. -/
theorem ex1419_hasLaw_of_mgf [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {m : ℝ} {v : NNReal} (h : ∀ t, ∫ ω, Real.exp (t * Y ω) ∂P = Real.exp (m * t + v * t ^ 2 / 2)) :
    HasLaw Y (gaussianReal m v) P := by
  have hmgf : mgf Y P = mgf id (gaussianReal m v) := by
    rw [mgf_id_gaussianReal]
    funext t
    simp only [mgf]
    exact h t
  have hset : integrableExpSet Y P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact Integrable.of_integral_ne_zero (by rw [h t]; exact (Real.exp_pos _).ne')
  have hc := eqOn_complexMGF_of_mgf hmgf
  rw [hset, interior_univ] at hc
  have hc' : complexMGF Y P = complexMGF id (gaussianReal m v) := funext fun z => hc trivial
  have := Measure.ext_of_complexMGF_eq hY aemeasurable_id hc'
  exact ⟨hY, by rw [this, Measure.map_id]⟩

/-- LS, Exercise 14.19(a), p. 624: `x' = µ + φx + Cε'`, `ε' ∼ N(0, I)`, has the conditional
moment generating function of `N(µ + φx, CC′)`: `E exp(b·x') = exp(b·(µ + φx) + ½b·CC′b)`. -/
theorem exercise_14_19_a {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (x b : ι → ℝ) :
    ∫ ω, Real.exp (b ⬝ᵥ affine_next μ φ C x fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ x) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  rn_physical_mgf hind hlaw μ φ C x b

/-- LS, Exercise 14.19(b), p. 624: `l(ε'; λ_t) = exp(−λ_t·λ_t/2 − λ_t·ε')`,
`λ_t = λ₀ + λ₁′x_t`, is positive, its log is affine in `ε'` (so it is lognormal), and
`E_t l = 1`. -/
theorem exercise_14_19_b {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam₀ x : ι → ℝ) (lam₁ : Matrix ι ι ℝ) :
    ∫ ω, rn_lr (lam₀ + lam₁ᵀ *ᵥ x) (fun k => ε k ω) ∂P = 1 ∧
      ∀ e, 0 < rn_lr (lam₀ + lam₁ᵀ *ᵥ x) e ∧ Real.log (rn_lr (lam₀ + lam₁ᵀ *ᵥ x) e) =
        -((lam₀ + lam₁ᵀ *ᵥ x) ⬝ᵥ (lam₀ + lam₁ᵀ *ᵥ x)) / 2 - (lam₀ + lam₁ᵀ *ᵥ x) ⬝ᵥ e :=
  ⟨eq_14_12_1 hind hlaw _, fun _ => ⟨Real.exp_pos _, by rw [rn_lr, Real.log_exp]⟩⟩

/-- LS, Exercise 14.19(c), p. 624: `l` is a likelihood ratio: the measure with density `l` with
respect to the physical conditional law (the denominator) is a probability measure, the twisted
law (the numerator). -/
theorem exercise_14_19_c {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    P.withDensity (fun ω => ENNReal.ofReal (rn_lr lam fun k => ε k ω)) Set.univ = 1 := by
  have h1 := eq_14_12_1 hind hlaw lam
  have hint : Integrable (fun ω => rn_lr lam fun k => ε k ω) P :=
    Integrable.of_integral_ne_zero (by rw [h1]; exact one_ne_zero)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), h1, ENNReal.ofReal_one]

/-- LS, Exercise 14.19(d), p. 625: multiplying the physical density by `l` gives
`x' ∼ N(µ + φx − Cλ, CC′)` (in moment-generating-function form). -/
theorem exercise_14_19_d {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (x lam b : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C x fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ x - C *ᵥ lam) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  rn_twist_mgf hind hlaw μ φ C x lam b

/-- LS, Exercise 14.19(e), p. 625: under the twisted law `lφ`, `ε' ∼ N(−λ, I)`:
`E[l exp(b·ε')] = exp(−b·λ + b·b/2)`. -/
theorem exercise_14_19_e_twist {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam b : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ fun k => ε k ω) ∂P =
      Real.exp (-(b ⬝ᵥ lam) + b ⬝ᵥ b / 2) := by
  have e : ∀ ω, rn_lr lam (fun k => ε k ω) * Real.exp (b ⬝ᵥ fun k => ε k ω) =
      Real.exp (-(lam ⬝ᵥ lam) / 2 + (b - lam) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [rn_lr, ← Real.exp_add, sub_dotProduct]
    ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm lam b]
  ring

/-- For `Y = λ·ε'`, `E exp(tY) = exp(t²λ·λ/2)` for every `t`. -/
theorem ex1419_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) (t : ℝ) :
    ∫ ω, Real.exp (t * (lam ⬝ᵥ fun k => ε k ω)) ∂P = Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2) := by
  have h := affine_integral_exp hind hlaw 0 (t • lam)
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_add] at h
  rw [h]
  congr 1
  ring

/-- For `Y = λ·ε'` and `v = λ·λ`: `E[Y e^{−Y}] = −v e^{v/2}` (the derivative at `−1` of the
moment generating function `t ↦ exp(t²v/2)`), and `Y e^{−Y}` is integrable. -/
theorem ex1419_integral_mul_exp {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    Integrable (fun ω => (lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) P ∧
      ∫ ω, (lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω)) ∂P =
        -(lam ⬝ᵥ lam) * Real.exp ((lam ⬝ᵥ lam) / 2) := by
  set Y : Ω → ℝ := fun ω => lam ⬝ᵥ fun k => ε k ω
  have hm := ex1419_mgf hind hlaw lam
  have hset : integrableExpSet Y P = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    exact Integrable.of_integral_ne_zero (by rw [hm t]; exact (Real.exp_pos _).ne')
  have hint : (-1 : ℝ) ∈ interior (integrableExpSet Y P) := by
    rw [hset, interior_univ]; trivial
  refine ⟨?_, ?_⟩
  · have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint 1
    simpa using this
  · have hd := hasDerivAt_mgf hint
    have hmgf : mgf Y P = fun t => Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2) := by
      funext t; simp only [mgf]; exact hm t
    rw [hmgf] at hd
    have hd' : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 * (lam ⬝ᵥ lam) / 2))
        (Real.exp ((-1) ^ 2 * (lam ⬝ᵥ lam) / 2) * (2 * (-1) ^ 1 * (lam ⬝ᵥ lam) / 2)) (-1) := by
      have := (((hasDerivAt_pow 2 (-1 : ℝ)).mul_const (lam ⬝ᵥ lam)).div_const 2).exp
      simpa using this
    have := hd.unique hd'
    rw [this]
    ring_nf

/-- LS, Exercise 14.19(e), p. 625: the entropy of the twisted density relative to the physical
one is `E[l log l] = λ·λ/2`. -/
theorem exercise_14_19_e {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (lam : ι → ℝ) :
    ∫ ω, rn_lr lam (fun k => ε k ω) * Real.log (rn_lr lam fun k => ε k ω) ∂P =
      (lam ⬝ᵥ lam) / 2 := by
  set v := lam ⬝ᵥ lam
  obtain ⟨hI, hE⟩ := ex1419_integral_mul_exp hind hlaw lam
  have hm := ex1419_mgf hind hlaw lam (-1)
  have hI0 : Integrable (fun ω => Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) P :=
    Integrable.of_integral_ne_zero (by rw [hm]; exact (Real.exp_pos _).ne')
  have e : (fun ω => rn_lr lam (fun k => ε k ω) * Real.log (rn_lr lam fun k => ε k ω)) =
      fun ω => (Real.exp (-v / 2) * (-v / 2)) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω)) +
        (-Real.exp (-v / 2)) *
          ((lam ⬝ᵥ fun k => ε k ω) * Real.exp (-1 * (lam ⬝ᵥ fun k => ε k ω))) := by
    funext ω
    rw [rn_lr, Real.log_exp, show -(lam ⬝ᵥ lam) / 2 - (lam ⬝ᵥ fun k => ε k ω) =
      -v / 2 + -1 * (lam ⬝ᵥ fun k => ε k ω) by simp only [v]; ring, Real.exp_add]
    ring
  rw [e, integral_add (hI0.const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul,
    hm, hE]
  have h1 : Real.exp (-v / 2) * Real.exp ((-1) ^ 2 * v / 2) = 1 := by
    rw [← Real.exp_add]; simp only [v]; ring_nf; exact Real.exp_zero
  have h2 : Real.exp (-v / 2) * Real.exp (v / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination (-v / 2) * h1 + v * h2

end LS.AssetPricingEmpirics
