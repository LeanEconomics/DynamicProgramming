/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.MonomialRules
import HMDifferentiationIntegration.GaussianExpectation
import NumericalMethods.NIHermite

/-!
# Monomial rules for Gaussian expectations

HM, §14.4.3, pp. 806–809, (14.34)–(14.41) (Stroud (1971), pp. 315–317). The weight is
`w(z) = e^{−zᵀz}` on `ℝⁿ` and `I(g) = ∫ g(z) e^{−zᵀz} dz` (`gaussInt`). The integral of a
monomial is `∏ₖ G(αₖ)` with `G(k) = ∫ zᵏ e^{−z²} dz` (`gauss_mono_integral`): `G(0) = √π`,
`G(2) = √π/2`, `G(4) = 3√π/4`, `G(6) = 15√π/8`, `G(odd) = 0` (`gauss_moment_*`).

* (14.34): `(π^{n/2}/(2n)) ∑ᵢ [g(√(n/2) eᵢ) + g(−√(n/2) eᵢ)]` has degree 3 (`eq_14_34`);
  (14.35) is its expectation form (`eq_14_35`).
* (14.36): `(π^{n/2}/2ⁿ) ∑_{v ∈ V} g(v/√2)` has degree 3 (`eq_14_36`); (14.37) (`eq_14_37`).
* (14.38), corrected `s = √(n + 2)/2`: degree 5 with `2n² + 1` nodes (`eq_14_38`,
  `eq_14_38_card`); with the printed `s = √((n + 2)/2)` the rule is not even exact for `z₁²`
  when `n ≥ 2` (`eq_14_38_printed_counterexample`); (14.39) (`eq_14_39`).
* (14.40) (`n ≥ 3`): degree 5 with `2n + 2ⁿ` nodes (`eq_14_40`); (14.41) with the corrected
  weight `(n − 2)²/(2ⁿ(n + 2)²)` (`eq_14_41`); with the printed weight `(n − 2)/(2ⁿ(n + 2)²)` the
  rule fails for `g = 1` when `n ≥ 4` (`eq_14_41_printed_counterexample`).

Each expectation form is `π^{−n/2}` times the `I(z)` rule applied to `z ↦ g(√2Ωz + µ)`, so by
(14.29) it is exact for every `g` with `g(√2Ωz + µ)` a monomial of degree `≤ d` (`eq_14_35`, …).
-/

namespace HM.DifferentiationIntegration

open MeasureTheory Matrix Real Finset

/-- HM, p. 807: `I(g) = ∫_{ℝⁿ} g(z) e^{−zᵀz} dz`. -/
noncomputable def gaussInt {n : ℕ} (g : (Fin n → ℝ) → ℝ) : ℝ :=
  ∫ z, g z * Real.exp (-(z ⬝ᵥ z))

/-- The one-dimensional moments `G(k) = ∫ zᵏ e^{−z²} dz`. -/
noncomputable def gaussMoment (k : ℕ) : ℝ := ∫ z : ℝ, z ^ k * Real.exp (-z ^ 2)

/-- `G(k + 2) = (k + 1)/2 · G(k)` (integration by parts, Miao's `ni_integral_hermOp`). -/
theorem gauss_moment_rec (k : ℕ) : gaussMoment (k + 2) = (k + 1) / 2 * gaussMoment k := by
  have h := Miao.NumericalMethods.ni_integral_hermOp (Polynomial.X ^ (k + 1))
  have e : ∀ x : ℝ, (Miao.NumericalMethods.ni_hermOp (Polynomial.X ^ (k + 1))).eval x *
      Real.exp (-x ^ 2) = (k + 1) * (x ^ k * Real.exp (-x ^ 2)) -
        2 * (x ^ (k + 2) * Real.exp (-x ^ 2)) := by
    intro x
    simp [Miao.NumericalMethods.ni_hermOp]
    ring
  simp_rw [e] at h
  rw [integral_sub ((Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq k).const_mul _)
    ((Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq (k + 2)).const_mul _),
    integral_const_mul, integral_const_mul] at h
  rw [gaussMoment, gaussMoment]
  linarith

/-- Odd moments vanish. -/
theorem gauss_moment_odd {k : ℕ} (hk : Odd k) : gaussMoment k = 0 :=
  Miao.NumericalMethods.nq_integral_odd_eq_zero (g := fun z => z ^ k * Real.exp (-z ^ 2))
    (fun z => by simp [hk.neg_pow])

/-- The even moments used by the rules. -/
theorem gauss_moment_values :
    gaussMoment 0 = √π ∧ gaussMoment 2 = √π / 2 ∧ gaussMoment 4 = 3 * √π / 4 ∧
      gaussMoment 6 = 15 * √π / 8 := by
  have h0 : gaussMoment 0 = √π := by
    rw [gaussMoment]; simpa using Miao.NumericalMethods.nq_integral_exp_neg_sq
  have h2 : gaussMoment 2 = √π / 2 := by rw [gauss_moment_rec 0, h0]; norm_num; ring
  have h4 : gaussMoment 4 = 3 * √π / 4 := by rw [gauss_moment_rec 2, h2]; norm_num; ring
  exact ⟨h0, h2, h4, by rw [gauss_moment_rec 4, h4]; norm_num; ring⟩

/-- HM, p. 807: the integral of a monomial against `e^{−zᵀz}` is `∏ₖ G(αₖ)`. -/
theorem gauss_mono_integral {n : ℕ} (α : Fin n → ℕ) :
    gaussInt (msMono α) = ∏ k, gaussMoment (α k) := by
  have e : ∀ z : Fin n → ℝ, msMono α z * Real.exp (-(z ⬝ᵥ z)) =
      ∏ k, (z k ^ α k * Real.exp (-(z k) ^ 2)) := by
    intro z
    rw [msMono, dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  rw [gaussInt]
  simp_rw [e]
  rw [volume_pi]
  exact integral_fintype_prod_eq_prod (fun _ (x : ℝ) => x ^ _ * Real.exp (-x ^ 2))

/-- The weight sums `(√π)ⁿ = G(0)ⁿ`, `G(2)G(0)ⁿ⁻¹ = (√π)ⁿ/2`, and so on, for `n ≥ 1`. -/
theorem gauss_moment_pow {n : ℕ} (hn : 1 ≤ n) :
    gaussMoment 2 * gaussMoment 0 ^ (n - 1) = (√π) ^ n / 2 ∧
      gaussMoment 4 * gaussMoment 0 ^ (n - 1) = 3 * (√π) ^ n / 4 ∧
      gaussMoment 6 * gaussMoment 0 ^ (n - 1) = 15 * (√π) ^ n / 8 := by
  obtain ⟨h0, h2, h4, h6⟩ := gauss_moment_values
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, h0, h2, h4, h6, pow_succ]
  refine ⟨by ring, by ring, by ring⟩

/-- `G(2)²G(0)ⁿ⁻² = (√π)ⁿ/4` for `n ≥ 2`. -/
theorem gauss_moment_pow22 {n : ℕ} (hn : 2 ≤ n) :
    gaussMoment 2 * gaussMoment 2 * gaussMoment 0 ^ (n - 2) = (√π) ^ n / 4 := by
  obtain ⟨h0, h2, -, -⟩ := gauss_moment_values
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, h0, h2, pow_succ]
  ring

/-- `(√2Ω)(c eⱼ) = (√2 c) Ω eⱼ`. -/
theorem mg_axis_map {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (c : ℝ) :
    (√2 • Ω) *ᵥ Pi.single j c = (√2 * c) • (Ω *ᵥ Pi.single j 1) := by
  have : (Pi.single j c : Fin n → ℝ) = c • Pi.single j 1 := by
    ext i; by_cases h : i = j <;> simp [h]
  rw [this, smul_mulVec, mulVec_smul, smul_smul]

/-- `(√2Ω)(t v) = (√2 t) Ω v` for the vertex `v` of `{−1, 1}ⁿ`. -/
theorem mg_vertex_map {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (σ : Fin n → Bool) :
    (√2 • Ω) *ᵥ msVertex t σ = (√2 * t) • (Ω *ᵥ msVertex 1 σ) := by
  have : msVertex t σ = t • msVertex 1 σ := by ext i; simp [msVertex]
  rw [this, smul_mulVec, mulVec_smul, smul_smul]

/-- **(14.34)** (HM, p. 807; Stroud, p. 315): for `n ≥ 1` the rule
`(π^{n/2}/(2n)) ∑ᵢ [g(√(n/2) eᵢ) + g(−√(n/2) eᵢ)]` has degree 3 for `I`. -/
theorem eq_14_34 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0 (msMono α))
      (fun α => gaussInt (msMono α)) 3 := by
  obtain ⟨h0, h2, h4, -⟩ := gauss_moment_values
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hr2 : √((n : ℝ) / 2) ^ 2 = n / 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral]
    refine ms_exact3 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [(gauss_moment_pow hn).1, hr2]; field_simp; ring
  · by_cases h1 : n = 1
    · subst h1
      refine ⟨Pi.single 0 4, by simp, ?_⟩
      beta_reduce
      rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
        ms_prod_single, h4]
      have hr4 : √((1 : ℕ) / 2 : ℝ) ^ 4 = 1 / 4 := by
        rw [show √((1 : ℕ) / 2 : ℝ) ^ 4 = (√((1 : ℕ) / 2 : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]; norm_num
      rw [hr4]
      have : (0 : ℝ) < √π := by positivity
      norm_num
      intro h; nlinarith
    · have hn2 : 2 ≤ n := by omega
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      refine ⟨Pi.single ⟨0, by omega⟩ 2 + Pi.single ⟨1, by omega⟩ 2, ?_, ?_⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [Finset.sum_pi_single', Finset.sum_pi_single']; simp
      · beta_reduce
        rw [ms_rule_pair22 _ _ _ _ _ _ _ h01, gauss_mono_integral, ms_prod_pair _ h01,
          gauss_moment_pow22 hn2]
        have : (0 : ℝ) < (√π) ^ n := by positivity
        intro h; nlinarith

/-- HM, (14.35), p. 807: the expectation form
`(1/(2n)) ∑ⱼ [g(√n Ωeⱼ + µ) + g(−√n Ωeⱼ + µ)]`. -/
noncomputable def mgRule35 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  1 / (2 * n) * ∑ j, (g (√n • (Ω *ᵥ Pi.single j 1) + mu) + g ((-√n) • (Ω *ᵥ Pi.single j 1) + mu))

/-- **(14.35)** (HM, p. 807): (14.35) is `π^{−n/2}` times (14.34) applied to `g(√2Ωz + µ)`; hence
for `x ~ N(µ, ΩΩᵀ)` it gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 3`. -/
theorem eq_14_35 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule35 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0
        (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule35 Ω mu g := by
  have hs : √2 * √((n : ℝ) / 2) = √n := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hform : mgRule35 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 ((√π) ^ n / (2 * n)) √(n / 2) 0 0 0 0
      (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule35, msRule, msAxisSum]
    simp only [zero_mul, zero_add, add_zero]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mg_axis_map, mg_axis_map, hs, show √2 * -√((n : ℝ) / 2) = -√n by rw [mul_neg, hs]]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_34 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

/-- **(14.36)** (HM, p. 807; Stroud, p. 316): for `n ≥ 1` the rule
`(π^{n/2}/2ⁿ) ∑_{v ∈ V} g(v √(1/2))` has degree 3 for `I` (the book writes `f` for `g`). -/
theorem eq_14_36 {n : ℕ} (hn : 1 ≤ n) :
    msHasDegree (n := n) (fun α => msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0 (msMono α))
      (fun α => gaussInt (msMono α)) 3 := by
  obtain ⟨h0, -, -, -⟩ := gauss_moment_values
  have ht2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ht4 : (1 / √2 : ℝ) ^ 4 = 1 / 4 := by
    rw [show (1 / √2 : ℝ) ^ 4 = ((1 / √2) ^ 2) ^ 2 by ring, ht2]; norm_num
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor
  · intro α hα
    beta_reduce
    rw [gauss_mono_integral]
    refine ms_exact3 gaussMoment (fun k hk => gauss_moment_odd hk) ?_ ?_ α hα
    · rw [h0]; field_simp; ring
    · rw [(gauss_moment_pow hn).1, ht2]; field_simp; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨Pi.single 0 4, by simp, ?_⟩
    beta_reduce
    rw [ms_rule_single _ _ _ _ _ _ _ 0 (by norm_num) (by decide), gauss_mono_integral,
      ms_prod_single, (gauss_moment_pow hn).2.1, ht4]
    have : (0 : ℝ) < (√π) ^ (m + 1) := by positivity
    field_simp
    intro h; nlinarith

/-- HM, (14.37), p. 807: the expectation form `(1/2ⁿ) ∑_{v ∈ V} g(Ωv + µ)`. -/
noncomputable def mgRule37 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℝ)
    (g : (Fin n → ℝ) → ℝ) : ℝ :=
  1 / 2 ^ n * ∑ σ : Fin n → Bool, g (Ω *ᵥ msVertex 1 σ + mu)

/-- **(14.37)** (HM, p. 807): (14.37) is `π^{−n/2}` times (14.36) applied to `g(√2Ωz + µ)`, and
gives `E g(x)` exactly whenever `g(√2Ωz + µ) = z^α` with `|α| ≤ 3`. -/
theorem eq_14_37 {n : ℕ} (hn : 1 ≤ n) (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) (g : (Fin n → ℝ) → ℝ) :
    mgRule37 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0
        (fun z => g ((√2 • Ω) *ᵥ z + mu)) ∧
      ∀ α : Fin n → ℕ, ∑ k, α k ≤ 3 → (∀ z, g ((√2 • Ω) *ᵥ z + mu) = msMono α z) →
        ∫ x, g x * geDensity mu Ω x = mgRule37 Ω mu g := by
  have hform : mgRule37 Ω mu g = ((√π) ^ n)⁻¹ * msRule 0 0 0 ((√π) ^ n / 2 ^ n) (1 / √2) 0 0
      (fun z => g ((√2 • Ω) *ᵥ z + mu)) := by
    rw [mgRule37, msRule, msVertexSum]
    simp only [zero_mul, zero_add, add_zero]
    simp_rw [mg_vertex_map, show √2 * (1 / √2 : ℝ) = 1 by field_simp, one_smul]
    have : (√π : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  refine ⟨hform, fun α hα hg => ?_⟩
  rw [eq_14_29 mu hΩ g, hform]
  congr 1
  have h := (eq_14_36 hn).1 α hα
  simp only at h
  rw [show (fun z => g ((√2 • Ω) *ᵥ z + mu)) = msMono α from funext hg, h, gaussInt]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [hg])

end HM.DifferentiationIntegration
