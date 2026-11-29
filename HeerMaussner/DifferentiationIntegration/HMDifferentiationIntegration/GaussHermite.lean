/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import HMDifferentiationIntegration.GaussRemainder
import HMDifferentiationIntegration.GaussianExpectation
import HMFunctionApproximation.Hermite

/-!
# Gauss–Hermite integration

HM, §14.4.2, pp. 804–806, (14.30), (14.31), (14.33). The weight is `e^{−z²}` on `ℝ` and the
Hermite polynomials `Hₘ` are those of §13.7.4 (Miao's `ni_hermite`).

* `gh_hermite_coeff`, `gh_hermite_natDegree`: `Hₘ` has degree `m` and leading coefficient `2ᵐ`.
* `gh_exists`: the `m`-point Gauss–Hermite rule exists: nodes the `m` zeros of `Hₘ`, positive
  weights, exact for degree `≤ 2m − 1` ((14.30), "the remainder vanishes").
* `gh_hermite_eq_prod`: `Hₘ = 2ᵐ ∏ₖ (X − zₖ)`.
* `eq_14_30`: for `g ∈ C²ᵐ` with `g e^{−z²}` integrable,
  `∫ g e^{−z²} dz − ∑ₖ ωₖ g(zₖ) = m! √π/(2ᵐ (2m)!) g⁽²ᵐ⁾(ξ)` for some `ξ ∈ ℝ`.
* `eq_14_31`: for `x ~ N(µ, σ²)`, `E g(x) = π^{−1/2} ∫ g(µ + √2σz) e^{−z²} dz` for every `g`, and
  `E p(x) = ∑ₖ ω̃ₖ p(µ + √2σzₖ)`, `ω̃ₖ = ωₖ/√π`, for polynomials of degree `≤ 2m − 1`.
* `gh_second_moment`: `E x² = σ² + µ²`, so the book's `var(x) := E(xxᵀ)` holds only for `µ = 0`
  (`gh_var_printed_counterexample`).
* `eq_14_33`: the product Gauss–Hermite rule for `x ~ N(µ, ΩΩᵀ)` is exact for every `g` with
  `g(√2Ωz + µ) = ∏ₖ pₖ(zₖ)`, `deg pₖ ≤ 2n_GH − 1`.
-/

namespace HM.DifferentiationIntegration

open Polynomial MeasureTheory Finset Real Matrix
open Miao.NumericalMethods (ni_hermite)

/-- `Hₙ` has coefficient `2ⁿ` at `Xⁿ`. -/
theorem gh_hermite_coeff (n : ℕ) : (ni_hermite n).coeff n = 2 ^ n := by
  induction n with
  | zero => simp [Miao.NumericalMethods.ni_hermite_zero]
  | succ n ih =>
    rw [HM.FunctionApproximation.hermite_succ, coeff_sub, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (p := ni_hermite n) (n := n + 1 + 1)
        (by have := Miao.NumericalMethods.ni_hermite_natDegree_le n; omega),
      zero_mul, sub_zero, show (2 : ℝ[X]) * X * ni_hermite n = C 2 * (X * ni_hermite n) by
        rw [← mul_assoc]; rfl, coeff_C_mul, coeff_X_mul, ih, pow_succ]
    ring

/-- `Hₙ` has degree `n`. -/
theorem gh_hermite_natDegree (n : ℕ) : (ni_hermite n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (Miao.NumericalMethods.ni_hermite_natDegree_le n)
    (by rw [gh_hermite_coeff]; positivity)

/-- The Gauss–Hermite weight has finite moments. -/
theorem gh_moments (k : ℕ) : Integrable (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) :=
  Miao.NumericalMethods.ni_integrable_pow_mul_exp_neg_sq k

/-- The Gauss–Hermite moment functional is positive. -/
theorem gh_positive : gqPositive volume (fun y : ℝ => Real.exp (-y ^ 2)) :=
  gq_positive_of_Ioo gh_moments (fun y => (Real.exp_pos _).le) (by norm_num : (0 : ℝ) < 1)
    (fun y _ => Real.exp_pos _) (fun A => measure_mono Set.inter_subset_left)

/-- `Hₘ` is orthogonal to every polynomial of lower degree. -/
theorem gh_orth (m : ℕ) : gqOrth volume (fun y : ℝ => Real.exp (-y ^ 2)) (ni_hermite m) := by
  intro q hq
  rw [gh_hermite_natDegree] at hq
  have h := Miao.NumericalMethods.ni_hermite_orthogonal_low m q hq
  rw [← h]
  congr 1; funext y; ring

/-- HM, (14.30), p. 805 (existence and exactness): the `m`-point Gauss–Hermite rule exists: its
nodes `z₁ < ⋯ < z_m` are the zeros of `Hₘ`, its weights are positive, and it is exact for every
polynomial of degree `≤ 2m − 1`. -/
theorem gh_exists (m : ℕ) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ k, (ni_hermite m).eval (z k) = 0) ∧
      (∀ k, 0 < gqWeight volume (fun y => Real.exp (-y ^ 2)) z k) ∧
      Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2))
        (gqWeight volume (fun y => Real.exp (-y ^ 2)) z) z := by
  refine gq_exists gh_moments gh_positive ?_ (gh_hermite_natDegree m) (gh_orth m)
  intro h
  have := gh_hermite_coeff m
  rw [h, coeff_zero] at this
  exact (pow_ne_zero m two_ne_zero) this.symm

/-- `Hₘ = 2ᵐ ∏ₖ (X − zₖ)` for distinct zeros `z₁, …, z_m` of `Hₘ`. -/
theorem gh_hermite_eq_prod {m : ℕ} {z : Fin m → ℝ} (hz : Function.Injective z)
    (hroot : ∀ k, (ni_hermite m).eval (z k) = 0) :
    ni_hermite m = C ((2 : ℝ) ^ m) * ∏ k, (X - C (z k)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Miao.NumericalMethods.ni_hermite_zero]
  set Q : ℝ[X] := ∏ k, (X - C (z k)) with hQ
  have hQm : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQd : Q.natDegree = m := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hHl : (ni_hermite m).leadingCoeff = 2 ^ m := by
    rw [leadingCoeff, gh_hermite_natDegree, gh_hermite_coeff]
  have hH0 : ni_hermite m ≠ 0 := by
    intro h; have := hHl; rw [h, leadingCoeff_zero] at this
    exact (pow_ne_zero m two_ne_zero) this.symm
  set D : ℝ[X] := ni_hermite m - C ((2 : ℝ) ^ m) * Q with hD
  have hD0 : D = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero D hz (fun k => ?_) ?_
    · simp only [hD, eval_sub, eval_mul, eval_C, hroot k, hQ, eval_prod, eval_X]
      rw [Finset.prod_eq_zero (mem_univ k) (sub_self _)]
      ring
    · rw [Fintype.card_fin]
      by_cases hDz : D = 0
      · rw [hDz, natDegree_zero]; exact hm
      · have hdeg : (C ((2 : ℝ) ^ m) * Q).degree = (ni_hermite m).degree := by
          rw [degree_C_mul (by positivity), degree_eq_natDegree hQm.ne_zero,
            degree_eq_natDegree hH0, hQd, gh_hermite_natDegree]
        have hlc : (ni_hermite m).leadingCoeff = (C ((2 : ℝ) ^ m) * Q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, hQm.leadingCoeff, mul_one, hHl]
        have hlt := degree_sub_lt_left hdeg.symm hH0 hlc
        rw [← gh_hermite_natDegree m]
        exact natDegree_lt_natDegree hDz hlt
  rw [hD, sub_eq_zero] at hD0
  exact hD0

/-- **(14.30)** (HM, p. 805): for the Gauss–Hermite rule with `m = n + 1` points and every
`g ∈ C²ᵐ` with `g e^{−z²}` integrable,
`∫ g(z) e^{−z²} dz = ∑ₖ ωₖ g(zₖ) + m! √π/(2ᵐ (2m)!) g⁽²ᵐ⁾(ξ)` for some `ξ ∈ ℝ`. -/
theorem eq_14_30 (n : ℕ) :
    ∃ z ω : Fin (n + 1) → ℝ, StrictMono z ∧ (∀ k, (ni_hermite (n + 1)).eval (z k) = 0) ∧
      (∀ k, 0 < ω k) ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ (2 * n + 2) g → Integrable (fun y => g y * Real.exp (-y ^ 2)) →
        ∃ ξ : ℝ, ∫ y, g y * Real.exp (-y ^ 2) = ∑ k, ω k * g (z k) +
          (n + 1).factorial * √π / (2 ^ (n + 1) * (2 * n + 2).factorial) *
            iteratedDeriv (2 * n + 2) g ξ := by
  obtain ⟨z, hmono, hroot, hpos, hG⟩ := gh_exists (n + 1)
  refine ⟨z, _, hmono, hroot, hpos, fun g hg hgi => ?_⟩
  obtain ⟨ξ, -, e⟩ := gr_remainder gh_moments (fun y => (Real.exp_pos _).le) gh_positive
    hmono.injective hG Set.ordConnected_univ (fun _ => Set.mem_univ _)
    (ae_of_all _ fun _ => Set.mem_univ _) hg hgi
  refine ⟨ξ, ?_⟩
  have hprod : ∀ y, ∏ k, (y - z k) = (ni_hermite (n + 1)).eval y / 2 ^ (n + 1) := by
    intro y
    rw [gh_hermite_eq_prod hmono.injective hroot, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    field_simp
  have hK : ∫ y, (∏ k, (y - z k)) ^ 2 * Real.exp (-y ^ 2) =
      √π * (n + 1).factorial / 2 ^ (n + 1) := by
    simp_rw [hprod]
    have h := HM.FunctionApproximation.eq_13_24 (n + 1) (n + 1)
    simp only [↓reduceIte] at h
    have e2 : ∀ y : ℝ, ((ni_hermite (n + 1)).eval y / 2 ^ (n + 1)) ^ 2 * Real.exp (-y ^ 2) =
        (4 ^ (n + 1))⁻¹ * (Real.exp (-y ^ 2) * (ni_hermite (n + 1)).eval y *
          (ni_hermite (n + 1)).eval y) := by
      intro y
      rw [div_pow, ← pow_mul, show (4 : ℝ) ^ (n + 1) = 2 ^ ((n + 1) * 2) by
        rw [pow_mul']; norm_num]
      ring
    simp_rw [e2]
    rw [integral_const_mul, h, show (4 : ℝ) ^ (n + 1) = 2 ^ (n + 1) * 2 ^ (n + 1) by
      rw [← mul_pow]; norm_num]
    field_simp
  rw [hK] at e
  have : (2 * n + 2).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [← sub_eq_iff_eq_add', e]
  field_simp

/-- **(14.31)** (HM, p. 805): for `x ~ N(µ, σ²)`, `σ > 0`,
`E g(x) = π^{−1/2} ∫ g(µ + √2σz) e^{−z²} dz` for every `g`; and with an `m`-point Gauss–Hermite
rule `(zₖ, ωₖ)`, `E p(x) = ∑ₖ ω̃ₖ p(µ + √2σzₖ)` with `ω̃ₖ = ωₖ/√π` for every polynomial `p` of
degree `≤ 2m − 1`. -/
theorem eq_14_31 (mu : ℝ) {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ) {m : ℕ} {ω z : Fin m → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2)) ω z) :
    (∫ x, g x ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) =
      (√π)⁻¹ * ∫ y, g (√2 * σ * y + mu) * Real.exp (-y ^ 2)) ∧
    ∀ p : ℝ[X], p.natDegree < 2 * m →
      ∫ x, p.eval x ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) =
        ∑ k, ω k / √π * p.eval (mu + √2 * σ * z k) := by
  refine ⟨Miao.NumericalMethods.nq_normal_expectation_hermite mu hσ g, fun p hp => ?_⟩
  rw [Miao.NumericalMethods.nq_normal_expectation_gauss_hermite hG mu hσ hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm mu]; ring

/-- For `x ~ N(µ, σ²)`, `E x² = σ² + µ²`. -/
theorem gh_second_moment (mu : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal mu (Real.toNNReal (σ ^ 2))) = σ ^ 2 + mu ^ 2 := by
  rw [Miao.NumericalMethods.nq_normal_expectation_hermite mu hσ (fun x => x ^ 2)]
  have e : ∀ y : ℝ, (√2 * σ * y + mu) ^ 2 * Real.exp (-y ^ 2) =
      (2 * σ ^ 2) * (y ^ 2 * Real.exp (-y ^ 2)) + (2 * √2 * σ * mu) * (y * Real.exp (-y ^ 2)) +
        mu ^ 2 * Real.exp (-y ^ 2) := by
    intro y
    have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [this]; ring
  simp_rw [e]
  have i2 := (gh_moments 2).const_mul (2 * σ ^ 2)
  have i1 : Integrable (fun y : ℝ => (2 * √2 * σ * mu) * (y * Real.exp (-y ^ 2))) := by
    have := (gh_moments 1).const_mul (2 * √2 * σ * mu); simpa using this
  have i0 : Integrable (fun y : ℝ => mu ^ 2 * Real.exp (-y ^ 2)) := by
    have := (gh_moments 0).const_mul (mu ^ 2); simpa using this
  have hodd : ∫ y : ℝ, y * Real.exp (-y ^ 2) = 0 :=
    Miao.NumericalMethods.nq_integral_odd_eq_zero (g := fun y => y * Real.exp (-y ^ 2))
      (fun y => by simp)
  rw [integral_add (i2.fun_add i1) i0, integral_add i2 i1, integral_const_mul, integral_const_mul,
    integral_const_mul, Miao.NumericalMethods.nq_integral_sq_mul_exp_neg_sq,
    Miao.NumericalMethods.nq_integral_exp_neg_sq, hodd]
  have : (√π : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- HM, p. 803, as printed: `var(x) := E(xxᵀ)` is false: for `x ~ N(1, 1)`,
`E x² = 2 ≠ 1 = var(x)`. -/
theorem gh_var_printed_counterexample :
    ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal 1 (Real.toNNReal (1 ^ 2))) ≠ 1 := by
  rw [gh_second_moment 1 one_pos]; norm_num

/-- **(14.33)** (HM, p. 806): for `x ~ N(µ, ΩΩᵀ)` and a one-dimensional Gauss–Hermite rule
`(z, ω)` with `n_GH` points, the product rule
`π^{−n/2} ∑_{i₁…iₙ} ω_{i₁} ⋯ ω_{iₙ} g(√2Ω(z_{i₁}, …, z_{iₙ})ᵀ + µ)` equals `E g(x)` whenever
`g(√2Ωz + µ) = ∏ₖ pₖ(zₖ)` with `deg pₖ ≤ 2n_GH − 1`. -/
theorem eq_14_33 {n nGH : ℕ} (mu : Fin n → ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ}
    (hΩ : IsUnit Ω.det) {ω z : Fin nGH → ℝ}
    (hG : Miao.NumericalMethods.nqIsGaussRule volume (fun y => Real.exp (-y ^ 2)) ω z)
    {g : (Fin n → ℝ) → ℝ} (p : Fin n → ℝ[X]) (hp : ∀ k, (p k).natDegree < 2 * nGH)
    (hgp : ∀ y, g ((√2 • Ω) *ᵥ y + mu) = ∏ k, (p k).eval (y k)) :
    ∫ x, g x * geDensity mu Ω x =
      ((√π) ^ n)⁻¹ * ∑ i : Fin n → Fin nGH,
        (∏ k, ω (i k)) * g ((√2 • Ω) *ᵥ (fun k => z (i k)) + mu) := by
  rw [eq_14_29 mu hΩ g]
  congr 1
  have e : ∀ y : Fin n → ℝ, g ((√2 • Ω) *ᵥ y + mu) * Real.exp (-(y ⬝ᵥ y)) =
      (∏ k, (p k).eval (y k)) * ∏ k, Real.exp (-(y k) ^ 2) := by
    intro y
    rw [hgp, dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by ring_nf
  simp_rw [e]
  rw [volume_pi]
  have h := Miao.NumericalMethods.nq_prod_gauss_exact (μ := fun _ : Fin n => (volume : Measure ℝ))
    (ω := fun _ y => Real.exp (-y ^ 2)) (w := fun _ => ω) (x := fun _ => z) (fun _ => hG) p hp
  rw [h, Miao.NumericalMethods.nqProdQuad]
  exact Finset.sum_congr rfl fun i _ => by rw [hgp]

end HM.DifferentiationIntegration
