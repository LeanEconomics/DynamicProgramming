/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Lognormal
import Mathlib.Probability.StrongLaw

/-!
# Reverse-engineered consumption heterogeneity (Constantinides–Duffie)

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), §14.10, pp. 587–591.

Aggregate consumption growth is `G = C'/C > 0`; consumer `i`'s share evolves as
`δ' = exp(ηy − y²/2)δ` (14.10.4) with `η ∼ N(0, 1)` independent across consumers, so
`C^{i\prime}/C^i = exp(ηy − y²/2)G`.

* (14.10.3): the factorisation of `mR` (`eq_14_10_3`).
* (14.10.4): `E[δ'/δ | y] = 1` (`cd_share_mean`); p. 589: `E exp(−γ(ηy − y²/2)) =
  exp(γ(γ+1)y²/2)` (`cd_gaussian_identity`).
* (14.10.6)–(14.10.7): choosing `y² = 2/(γ(γ+1)) (log m − log β + γ log G)` makes (14.10.6) hold
  (`eq_14_10_7`); such a `y` exists iff `log m − log β + γ log G ≥ 0` (fn. 39, `cd_fn39`).
* (14.10.5): then every consumer's own discount factor `β(C^{i\prime}/C^i)^{−γ}` prices every
  return priced by `m`: the cross-sectional expectation of `β(C^{i\prime}/C^i)^{−γ}` is `m`
  in every aggregate state (`cd_cross_section_mean`), hence (`eq_14_10_5`).
* (14.10.8)–(14.10.10): with `y² = a + b log G`, `E_η β(C^{i\prime}/C^i)^{−γ} = β̂G^{−γ̂}` with
  `log β̂ = log β + γ(γ+1)a/2`, `γ̂ = γ − γ(γ+1)b/2` (`eq_14_10_10`), so the aggregate Euler
  equation (14.10.9) holds (`eq_14_10_9`); if `b < 0` then `γ̂ > γ` (`cd_gamma_hat_gt`).
* fn. 40: with constant volatility `y ≠ 0` and i.i.d. `η_t`, the share `δ_t → 0` almost
  surely (`cd_fn40`).

The cross-sectional average is the expectation over `η ∼ N(0, 1)`, taken inside the expectation
over the aggregate state (an iterated integral).
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

/-- LS, (14.10.3), p. 588: with `C^i = δC`, the Euler equation's integrand factors as
`mR = [m/(β(C'/C)^{−γ}(δ'/δ)^{−γ})] · β(C^{i\prime}/C^i)^{−γ} R`. -/
theorem eq_14_10_3 {m R β γ G d : ℝ} (hβ : 0 < β) (hG : 0 < G) (hd : 0 < d) :
    m * R = m / (β * G ^ (-γ) * d ^ (-γ)) * (β * (d * G) ^ (-γ)) * R := by
  rw [Real.mul_rpow hd.le hG.le]
  have h1 := Real.rpow_pos_of_pos hG (-γ)
  have h2 := Real.rpow_pos_of_pos hd (-γ)
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- LS, (14.10.4), p. 589: `E[δ'/δ | y] = E exp(ηy − y²/2) = 1`: the share is a geometric random
walk with mean one. -/
theorem cd_share_mean {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) (y : ℝ) :
    ∫ ω, Real.exp (η ω * y - y ^ 2 / 2) ∂P = 1 := by
  have e : (fun ω => Real.exp (η ω * y - y ^ 2 / 2)) =
      fun ω => Real.exp (-(y ^ 2 / 2) + y * η ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hη]
  simp

/-- LS, p. 589: `E exp(−γ(ηy − y²/2)) = exp(γ(γ+1)y²/2)`. -/
theorem cd_gaussian_identity {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) (γ y : ℝ) :
    ∫ ω, Real.exp (-γ * (η ω * y - y ^ 2 / 2)) ∂P = Real.exp (γ * (γ + 1) / 2 * y ^ 2) := by
  have e : (fun ω => Real.exp (-γ * (η ω * y - y ^ 2 / 2))) =
      fun ω => Real.exp (γ * y ^ 2 / 2 + (-γ * y) * η ω) := by
    funext ω; congr 1; ring
  rw [e, lognormal_integral_exp_affine hη]
  congr 1
  ring

/-- LS, (14.10.6)–(14.10.7), pp. 589–590: if
`y² = 2/(γ(γ+1)) (log m − log β + γ log G)` then `exp(γ(γ+1)y²/2) = (m/β)G^γ`. -/
theorem eq_14_10_7 {m β γ G y : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G)
    (hy : y ^ 2 = 2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)) :
    Real.exp (γ * (γ + 1) / 2 * y ^ 2) = m / β * G ^ γ := by
  have hγ1 : γ * (γ + 1) ≠ 0 := by positivity
  have e : γ * (γ + 1) / 2 * y ^ 2 = Real.log (m / β * G ^ γ) := by
    rw [hy, Real.log_mul (div_pos hm hβ).ne' (Real.rpow_pos_of_pos hG _).ne',
      Real.log_div hm.ne' hβ.ne', Real.log_rpow hG]
    field_simp
  rw [e, Real.exp_log (mul_pos (div_pos hm hβ) (Real.rpow_pos_of_pos hG _))]

/-- LS, fn. 39, p. 588: a volatility `y` solving (14.10.6) exists iff
`log m − log β + γ log G ≥ 0` (Constantinides and Duffie's assumption). -/
theorem cd_fn39 {m β γ G : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G) :
    (∃ y : ℝ, Real.exp (γ * (γ + 1) / 2 * y ^ 2) = m / β * G ^ γ) ↔
      0 ≤ Real.log m - Real.log β + γ * Real.log G := by
  have hγ1 : 0 < γ * (γ + 1) := by positivity
  constructor
  · rintro ⟨y, hy⟩
    have hl := congrArg Real.log hy
    rw [Real.log_exp, Real.log_mul (div_pos hm hβ).ne' (Real.rpow_pos_of_pos hG _).ne',
      Real.log_div hm.ne' hβ.ne', Real.log_rpow hG] at hl
    rw [← hl]
    positivity
  · intro h
    refine ⟨Real.sqrt (2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)), ?_⟩
    exact eq_14_10_7 hm hβ hγ hG (Real.sq_sqrt (by positivity))

/-- LS, (14.10.5)–(14.10.6), p. 589: with `y` from (14.10.7), the cross-sectional mean of
consumer `i`'s discount factor `β(C^{i\prime}/C^i)^{−γ} = β(exp(ηy − y²/2)G)^{−γ}` is `m`. -/
theorem cd_cross_section_mean {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P)
    {m β γ G y : ℝ} (hm : 0 < m) (hβ : 0 < β) (hγ : 0 < γ) (hG : 0 < G)
    (hy : y ^ 2 = 2 / (γ * (γ + 1)) * (Real.log m - Real.log β + γ * Real.log G)) :
    ∫ ω, β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ) ∂P = m := by
  have e : (fun ω => β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ)) =
      fun ω => β * G ^ (-γ) * Real.exp (-γ * (η ω * y - y ^ 2 / 2)) := by
    funext ω
    rw [Real.mul_rpow (Real.exp_pos _).le hG.le, ← Real.exp_mul]
    rw [show (η ω * y - y ^ 2 / 2) * -γ = -γ * (η ω * y - y ^ 2 / 2) by ring]
    ring
  rw [e, integral_const_mul, cd_gaussian_identity hη, eq_14_10_7 hm hβ hγ hG hy,
    Real.rpow_neg hG.le]
  have := Real.rpow_pos_of_pos hG γ
  field_simp

/-- LS, (14.10.5), p. 589: if `E(mR) = 1` and the volatility `y(ω)` follows (14.10.7) in every
aggregate state `ω`, then every consumer's Euler equation holds:
`E_ω E_η[β(C^{i\prime}/C^i)^{−γ} R] = 1`. -/
theorem eq_14_10_5 {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {η : Ξ → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) Q) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    {m G R y : Ω → ℝ} (hm : ∀ ω, 0 < m ω) (hG : ∀ ω, 0 < G ω)
    (hy : ∀ ω, y ω ^ 2 = 2 / (γ * (γ + 1)) *
      (Real.log (m ω) - Real.log β + γ * Real.log (G ω)))
    (hE : ∫ ω, m ω * R ω ∂P = 1) :
    ∫ ω, (∫ ξ, β * (Real.exp (η ξ * y ω - y ω ^ 2 / 2) * G ω) ^ (-γ) ∂Q) * R ω ∂P = 1 := by
  rw [← hE]
  congr 1
  funext ω
  rw [cd_cross_section_mean hη (hm ω) hβ hγ (hG ω) (hy ω)]

/-- LS, (14.10.8)–(14.10.10), p. 591: with `y² = a + b log G`, the cross-sectional mean of
consumer `i`'s discount factor is `β̂G^{−γ̂}` with `log β̂ = log β + γ(γ+1)a/2` (14.10.10a) and
`γ̂ = γ − γ(γ+1)b/2` (14.10.10b). -/
theorem eq_14_10_10 {η : Ω → ℝ} (hη : HasLaw η (gaussianReal 0 1) P) {β γ G a b y : ℝ}
    (hG : 0 < G) (hy : y ^ 2 = a + b * Real.log G) :
    ∫ ω, β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ) ∂P =
      (β * Real.exp (γ * (γ + 1) / 2 * a)) * G ^ (-(γ - γ * (γ + 1) / 2 * b)) := by
  have e : (fun ω => β * (Real.exp (η ω * y - y ^ 2 / 2) * G) ^ (-γ)) =
      fun ω => β * G ^ (-γ) * Real.exp (-γ * (η ω * y - y ^ 2 / 2)) := by
    funext ω
    rw [Real.mul_rpow (Real.exp_pos _).le hG.le, ← Real.exp_mul]
    rw [show (η ω * y - y ^ 2 / 2) * -γ = -γ * (η ω * y - y ^ 2 / 2) by ring]
    ring
  rw [e, integral_const_mul, cd_gaussian_identity hη, hy]
  rw [Real.rpow_def_of_pos hG, Real.rpow_def_of_pos hG]
  rw [show γ * (γ + 1) / 2 * (a + b * Real.log G) =
    γ * (γ + 1) / 2 * a + Real.log G * (γ * (γ + 1) / 2 * b) by ring, Real.exp_add]
  have e2 : Real.exp (Real.log G * -(γ - γ * (γ + 1) / 2 * b)) =
      Real.exp (Real.log G * -γ) * Real.exp (Real.log G * (γ * (γ + 1) / 2 * b)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e2]
  ring

/-- LS, (14.10.9), p. 591: if every consumer's Euler equation holds (the iterated expectation is
one), then the aggregate Euler equation `E[R β̂ (C'/C)^{−γ̂}] = 1` holds with (14.10.10). -/
theorem eq_14_10_9 {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {η : Ξ → ℝ}
    (hη : HasLaw η (gaussianReal 0 1) Q) {β γ a b : ℝ} {G R y : Ω → ℝ} (hG : ∀ ω, 0 < G ω)
    (hy : ∀ ω, y ω ^ 2 = a + b * Real.log (G ω))
    (hE : ∫ ω, (∫ ξ, β * (Real.exp (η ξ * y ω - y ω ^ 2 / 2) * G ω) ^ (-γ) ∂Q) * R ω ∂P = 1) :
    ∫ ω, R ω * ((β * Real.exp (γ * (γ + 1) / 2 * a)) * G ω ^ (-(γ - γ * (γ + 1) / 2 * b))) ∂P
      = 1 := by
  refine Eq.trans ?_ hE
  congr 1
  funext ω
  rw [eq_14_10_10 hη (hG ω) (hy ω), mul_comm]

/-- LS, p. 591: if cross-section dispersion rises in downturns (`b < 0`), then `γ̂ > γ`:
estimates of `γ` from aggregate data are biased upwards. -/
theorem cd_gamma_hat_gt {γ b : ℝ} (hγ : 0 < γ) (hb : b < 0) :
    γ < γ - γ * (γ + 1) / 2 * b := by
  have : 0 < γ * (γ + 1) / 2 := by positivity
  nlinarith

/-- LS, fn. 40, p. 589: with constant cross-section volatility `y ≠ 0` and i.i.d. `η_t ∼ N(0, 1)`,
the share `δ_t = δ₀ ∏_{s<t} exp(η_s y − y²/2)` converges to zero almost surely
(by the strong law of large numbers). -/
theorem cd_fn40 [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ}
    (hlaw : HasLaw (η 0) (gaussianReal 0 1) P)
    (hindep : Pairwise fun i j => IndepFun (η i) (η j) P)
    (hident : ∀ i, IdentDistrib (η i) (η 0) P P) {y : ℝ} (hy : y ≠ 0) (δ₀ : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => δ₀ * Real.exp (∑ i ∈ Finset.range n,
      (η i ω * y - y ^ 2 / 2))) atTop (𝓝 0) := by
  set X : ℕ → Ω → ℝ := fun i ω => η i ω * y - y ^ 2 / 2 with hX
  have hf : Measurable fun x : ℝ => x * y - y ^ 2 / 2 := by fun_prop
  have hint : Integrable (X 0) P := by
    have : Integrable (η 0) P :=
      hlaw.integrable_comp (memLp_one_iff_integrable.1
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top))
    exact (this.mul_const y).sub (integrable_const _)
  have hind : Pairwise fun i j => IndepFun (X i) (X j) P :=
    fun i j hij => (hindep hij).comp hf hf
  have hid : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (hident i).comp hf
  have hmean : ∫ ω, X 0 ω ∂P = -(y ^ 2 / 2) := by
    simp only [hX]
    rw [integral_sub (by
      exact (hlaw.integrable_comp (memLp_one_iff_integrable.1
        (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top))).mul_const y)
      (integrable_const _), integral_mul_const, hlaw.integral_eq, integral_id_gaussianReal]
    simp
  have hslln := strong_law_ae X hint hind hid
  filter_upwards [hslln] with ω hω
  rw [hmean] at hω
  have hneg : -(y ^ 2 / 2) < 0 := by
    have : 0 < y ^ 2 := by positivity
    linarith
  have hsum : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, X i ω) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 := h1.atTop_mul_neg hneg hω
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [smul_eq_mul]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have := (Real.tendsto_exp_atBot.comp hsum).const_mul δ₀
  rw [mul_zero] at this
  exact this

end LS.AssetPricingEmpirics
