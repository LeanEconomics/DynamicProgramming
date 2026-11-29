/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.AffineRiskPrices

/-!
# Risk-neutral probabilities and distorted beliefs

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.12–§14.13, pp. 595–598.

The setting of §14.11: `z' = µ + φz + Cε'` with independent `N(0, 1)` shocks. For a vector `κ`,
`ξ(κ) = exp(−½κ·κ − κ·ε')` (`rn_lr`) is a lognormal likelihood ratio with mean one
(`eq_14_12_1`). A multivariate normal law is identified here by its moment generating function:
`N(a, V)` has `E exp(b·z') = exp(b·a + ½b·Vb)`.

* Under the physical measure `z' ∼ N(µ + φz, CC′)` (`rn_physical_mgf`); twisting by `ξ(κ)` shifts
  the mean to `µ + φz − Cκ` (`rn_twist_mgf`). With `κ = λ = λ₀ + λ_z z` this is the risk-neutral
  law `N(µ − Cλ₀ + (φ − Cλ_z)z, CC′)` (14.12.2) (`eq_14_12_2`).
* §14.12.1: `m' = ξ(λ) e^{−r}` (`rn_sdf_factor`), so `E^P(m'R') = 1` iff `E^Q R' = e^r` with
  `E^Q R' = E^P[ξ(λ)R']` (`rn_nutshell`).
* §14.13: the subjective law with `κ = κ₀ + κ_z z` is `N(µ − Cκ₀ + (φ − Cκ_z)z, CC′)`
  (`eq_14_13_2`); the subjective pricing kernel times the belief distortion is an exponential
  quadratic kernel with risk prices `λ* + κ` and short rate `r = r* − λ*·κ` (14.13.4)
  (`eq_14_13_4`), so the rational-expectations econometrician's `λ` is `λ* + κ`
  (`rn_econometrician`); the product of two likelihood ratios has mean `exp(λ*·κ)` and is a
  likelihood ratio iff `λ*·κ = 0` (fn. 47, `rn_fn47`).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]

/-- LS, (14.12.1), p. 595: the likelihood ratio `ξ' / ξ = exp(−½κ·κ − κ·ε')`. -/
noncomputable def rn_lr (κ e : ι → ℝ) : ℝ := Real.exp (-(κ ⬝ᵥ κ) / 2 - κ ⬝ᵥ e)

/-- LS, (14.12.1), p. 595, and fn. 46, p. 597: `ξ(κ)` is lognormal with mean one. -/
theorem eq_14_12_1 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (κ : ι → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) ∂P = 1 := by
  have e : ∀ ω, rn_lr κ (fun k => ε k ω) = Real.exp (-(κ ⬝ᵥ κ) / 2 + (-κ) ⬝ᵥ fun k => ε k ω) :=
    fun ω => by rw [rn_lr, neg_dotProduct]; ring_nf
  simp only [e]
  rw [affine_integral_exp hind hlaw, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [show -(κ ⬝ᵥ κ) / 2 + κ ⬝ᵥ κ / 2 = 0 by ring, Real.exp_zero]

/-- LS, (14.12.1)–(14.12.2), p. 595: twisting by `ξ(κ)` gives
`E[ξ(κ) exp(b·z')] = exp(b·(µ + φz − Cκ) + ½b·CC′b)`: under the twisted measure
`z' ∼ N(µ + φz − Cκ, CC′)`. -/
theorem rn_twist_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (z κ b : ι → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ z - C *ᵥ κ) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  have e : ∀ ω, rn_lr κ (fun k => ε k ω) *
      Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) =
      Real.exp ((-(κ ⬝ᵥ κ) / 2 + b ⬝ᵥ (μ + φ *ᵥ z)) + (Cᵀ *ᵥ b - κ) ⬝ᵥ fun k => ε k ω) := by
    intro ω
    rw [rn_lr, ← Real.exp_add]
    congr 1
    simp only [affine_next, dotProduct_add, sub_dotProduct]
    rw [mulVec_transpose, ← dotProduct_mulVec]
    ring
  simp only [e]
  rw [affine_integral_exp hind hlaw]
  congr 1
  have h1 : (Cᵀ *ᵥ b) ⬝ᵥ (Cᵀ *ᵥ b) = b ⬝ᵥ ((C * Cᵀ) *ᵥ b) := by
    rw [← mulVec_mulVec, dotProduct_mulVec b C (Cᵀ *ᵥ b), ← mulVec_transpose]
  have h2 : (Cᵀ *ᵥ b) ⬝ᵥ κ = b ⬝ᵥ (C *ᵥ κ) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  simp only [sub_dotProduct, dotProduct_sub]
  rw [h1, h2, dotProduct_comm κ (Cᵀ *ᵥ b), h2]
  ring

/-- LS, p. 595: under the physical measure, `z' ∼ N(µ + φz, CC′)`:
`E exp(b·z') = exp(b·(µ + φz) + ½b·CC′b)`. -/
theorem rn_physical_mgf {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ : ι → ℝ) (φ C : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ + φ *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  have h := rn_twist_mgf hind hlaw μ φ C z 0 b
  simp only [rn_lr, dotProduct_zero, neg_zero, zero_div, sub_zero, mulVec_zero] at h
  simpa using h

/-- `µ + φz − C(κ₀ + κ_z z) = µ − Cκ₀ + (φ − Cκ_z)z`. -/
theorem rn_mean_shift (μ κ₀ z : ι → ℝ) (φ C κz : Matrix ι ι ℝ) :
    μ + φ *ᵥ z - C *ᵥ (κ₀ + κz *ᵥ z) = μ - C *ᵥ κ₀ + (φ - C * κz) *ᵥ z := by
  rw [mulVec_add, sub_mulVec, mulVec_mulVec]
  abel

/-- LS, (14.12.2), p. 595: the risk-neutral conditional law is
`z' ∼ N(µ − Cλ₀ + (φ − Cλ_z)z, CC′)`. -/
theorem eq_14_12_2 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ lam₀ : ι → ℝ) (φ C lamz : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) *
        Real.exp (b ⬝ᵥ affine_next μ φ C z fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ - C *ᵥ lam₀ + (φ - C * lamz) *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) := by
  rw [rn_twist_mgf hind hlaw, rn_mean_shift]

/-- LS, §14.12.1, p. 596: the exponential quadratic discount factor (14.11.4) is
`m' = (ξ'/ξ) exp(−r)`. -/
theorem rn_sdf_factor (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z e : ι → ℝ) :
    Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z e) =
      rn_lr (lam₀ + lamz *ᵥ z) e * Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
  rw [rn_lr, ← Real.exp_add, affine_logm]
  congr 1
  ring

/-- LS, §14.12.1, p. 596: asset pricing in a nutshell: `E^P(m'R') = 1` iff
`E^Q R' = exp(r)`, where `E^Q R' = E^P[(ξ'/ξ)R']` is the risk-neutral expectation. -/
theorem rn_nutshell (δ₀ : ℝ) (δ₁ lam₀ : ι → ℝ) (lamz : Matrix ι ι ℝ) (z : ι → ℝ)
    (ε : ι → Ω → ℝ) (R : Ω → ℝ) :
    ∫ ω, Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) * R ω ∂P = 1 ↔
      ∫ ω, rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) * R ω ∂P = Real.exp (δ₀ + δ₁ ⬝ᵥ z) := by
  have e : (fun ω => Real.exp (affine_logm δ₀ δ₁ lam₀ lamz z fun k => ε k ω) * R ω) =
      fun ω => (rn_lr (lam₀ + lamz *ᵥ z) (fun k => ε k ω) * R ω) *
        Real.exp (-(δ₀ + δ₁ ⬝ᵥ z)) := by
    funext ω
    rw [rn_sdf_factor]
    ring
  rw [e, integral_mul_const, Real.exp_neg, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Real.exp_pos _).ne']

/-- LS, (14.13.2), p. 597: the experts' subjective conditional law, obtained by twisting with
`ξ^S = exp(−½κ·κ − κ·ε')`, `κ = κ₀ + κ_z z`, is `N(µ − Cκ₀ + (φ − Cκ_z)z, CC′)`. -/
theorem eq_14_13_2 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (μ κ₀ : ι → ℝ) (φ C κz : Matrix ι ι ℝ)
    (z b : ι → ℝ) :
    ∫ ω, rn_lr (κ₀ + κz *ᵥ z) (fun k => ε k ω) * Real.exp (b ⬝ᵥ affine_next μ φ C z
        fun k => ε k ω) ∂P =
      Real.exp (b ⬝ᵥ (μ - C *ᵥ κ₀ + (φ - C * κz) *ᵥ z) + b ⬝ᵥ ((C * Cᵀ) *ᵥ b) / 2) :=
  eq_14_12_2 hind hlaw μ κ₀ φ C κz z b

/-- LS, (14.13.4), p. 598: the subjective kernel `exp(−r*)exp(−λ*·ε' − ½λ*·λ*)` times the belief
distortion `exp(−κ·ε' − ½κ·κ)` is `exp(−r)exp(−(λ* + κ)·ε' − ½(λ* + κ)·(λ* + κ))` with
`r = r* − λ*·κ`. -/
theorem eq_14_13_4 (rs : ℝ) (ls κ e : ι → ℝ) :
    Real.exp (-rs) * rn_lr ls e * rn_lr κ e =
      Real.exp (-(rs - ls ⬝ᵥ κ)) * rn_lr (ls + κ) e := by
  simp only [rn_lr, ← Real.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm κ ls]
  ring

/-- LS, p. 598: the subjective pricing equation `E^S(m*R') = 1` (14.13.3), written under the
physical measure, is the rational-expectations equation with risk prices `λ = λ* + κ` and short
rate `r = r* − λ*·κ`: what the econometrician estimates as `λ` is `λ* + κ`. -/
theorem rn_econometrician (rs : ℝ) (ls κ : ι → ℝ) (ε : ι → Ω → ℝ) (R : Ω → ℝ) :
    ∫ ω, rn_lr κ (fun k => ε k ω) * (Real.exp (-rs) * rn_lr ls (fun k => ε k ω)) * R ω ∂P =
      ∫ ω, Real.exp (-(rs - ls ⬝ᵥ κ)) * rn_lr (ls + κ) (fun k => ε k ω) * R ω ∂P := by
  congr 1
  funext ω
  rw [← eq_14_13_4]
  ring

/-- LS, fn. 47, p. 598: the product of the two likelihood ratios has mean `exp(λ*·κ)`; it is a
likelihood ratio iff `λ*·κ = 0`. -/
theorem rn_fn47 {ε : ι → Ω → ℝ} (hind : iIndepFun ε P)
    (hlaw : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (ls κ : ι → ℝ) :
    ∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P = Real.exp (ls ⬝ᵥ κ) ∧
      (∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P = 1 ↔ ls ⬝ᵥ κ = 0) := by
  have h : ∫ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) ∂P =
      Real.exp (ls ⬝ᵥ κ) := by
    have e : ∀ ω, rn_lr ls (fun k => ε k ω) * rn_lr κ (fun k => ε k ω) =
        Real.exp (ls ⬝ᵥ κ) * rn_lr (ls + κ) (fun k => ε k ω) := by
      intro ω
      have := eq_14_13_4 0 ls κ (fun k => ε k ω)
      simp only [neg_zero, Real.exp_zero, one_mul, zero_sub, neg_neg] at this
      exact this
    simp only [e]
    rw [integral_const_mul, eq_14_12_1 hind hlaw, mul_one]
  exact ⟨h, by rw [h, Real.exp_eq_one_iff]⟩

end LS.AssetPricingEmpirics
