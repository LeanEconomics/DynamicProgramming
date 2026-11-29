/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAssetPricingEmpirics.Exercises1
import LSTimeSeries.Jovanovic

/-!
# Exercises 14.12–14.13: learning about growth

Ljungqvist and Sargent, *Recursive Macroeconomic Theory* (4th ed.), Exercises 14.12–14.13,
pp. 620–621. Log utility, so `m_{t+1} = βC_t/C_{t+1} = β exp(−(c_{t+1} − c_t))` whatever the
consumer believes (`exercise_14_12_a`); learning enters through the conditional law of growth.

* Exercise 14.12 (`c_{t+1} − c_t = µ + σ_cε_{t+1}`; the printed `z_t` belongs to 14.13): Gaussian
  conjugate updating, as an identity of densities, prior × likelihood = predictive × posterior
  (`exercise_14_12_conjugate`); the posterior variances are LSTimeSeries' Jovanovic recursion
  `Σ_{t+1} = Σ_tσ_c²/(Σ_t + σ_c²)` (`LS.TimeSeries.jov_Sigma`), with
  `Σ_t = σ_µ²σ_c²/(σ_c² + tσ_µ²)` (`LS.TimeSeries.jov_closed`), strictly decreasing
  (`ex1412_Sigma_strictAnti`) to zero (`LS.TimeSeries.jov_tendsto_zero`). Under the predictive law
  `N(µ̂_t, σ_c² + Σ_t)`, `E_tm' = β exp(−µ̂_t + (σ_c² + Σ_t)/2)` (`exercise_14_12_a`), so the gross
  risk-free rate is `β^{−1}exp(µ̂_t − (σ_c² + Σ_t)/2)` (`exercise_14_12_b`). The posterior mean is
  a martingale under the consumer's predictive law (`exercise_14_12_b_martingale`), so the log
  rate is expected to rise, by `(Σ_t − Σ_{t+1})/2 > 0` (`exercise_14_12_b_drift`).
* Exercise 14.13 (hidden `z_t`, unknown `µ`, the same shock in both equations): the Kalman step
  for the state `(µ, z)` with correlated noise; with prior error covariance `Σ`, the innovation
  `e = y' − µ̂ − ẑ` has variance `Ω = Σ₁₁ + 2Σ₁₂ + Σ₂₂ + σ_c²`; the gain
  `K = ((Σ₁₁ + Σ₁₂)/Ω, (ρ(Σ₁₂ + Σ₂₂) + σ_zσ_c)/Ω)` makes the updated errors orthogonal to the
  innovation (`exercise_14_13_orth`), and their covariance is
  `AΣA′ + CC′ − KΩK′` (`exercise_14_13_riccati`). Under the predictive law `N(µ̂ + ẑ, Ω)`,
  `E_tm' = β exp(−(µ̂_t + ẑ_t) + Ω_t/2)` (`exercise_14_13_a`). Part (b) is a simulation and is not
  formalised.
-/

namespace LS.AssetPricingEmpirics

open MeasureTheory ProbabilityTheory Filter Topology

/-- LS, Exercise 14.12, p. 620, conjugate updating: for prior `µ ∼ N(m, v)` and observation
`y = µ + σ_cε`, `σ_c² = s`, the joint density factors as
`N(m, v)(µ) N(µ, s)(y) = N(m, v + s)(y) N((sm + vy)/(v + s), vs/(v + s))(µ)`: the predictive law of
`y` is `N(m, v + s)` and the posterior of `µ` is `N((sm + vy)/(v + s), vs/(v + s))`. -/
theorem exercise_14_12_conjugate {v s : NNReal} (hv : 0 < v) (hs : 0 < s) (m μ y : ℝ) :
    gaussianPDFReal m v μ * gaussianPDFReal μ s y =
      gaussianPDFReal m (v + s) y *
        gaussianPDFReal ((s * m + v * y) / (v + s)) (v * s / (v + s)) μ := by
  have hv' : (0 : ℝ) < v := hv
  have hs' : (0 : ℝ) < s := hs
  have hvs : (0 : ℝ) < v + s := by positivity
  simp only [gaussianPDFReal, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div]
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v + s)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (v * s / (v + s))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(μ - m) ^ 2 / (2 * v)) *
        ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * s)))
      = ((Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.sqrt (2 * Real.pi * s))⁻¹) *
          Real.exp (-(μ - m) ^ 2 / (2 * v) + -(y - μ) ^ 2 / (2 * s)) := by
        rw [Real.exp_add]; ring
    _ = ((Real.sqrt (2 * Real.pi * (v + s)))⁻¹ *
          (Real.sqrt (2 * Real.pi * (v * s / (v + s))))⁻¹) *
          Real.exp (-(y - m) ^ 2 / (2 * (v + s)) +
            -(μ - (s * m + v * y) / (v + s)) ^ 2 / (2 * (v * s / (v + s)))) := by
        rw [hc]
        congr 2
        field_simp
        ring
    _ = _ := by rw [Real.exp_add]; ring

/-- LS, Exercise 14.12(a)–(b): the posterior mean after observing growth `y`,
`µ̂' = µ̂ + Σ/(Σ + σ_c²)(y − µ̂)`, the conjugate posterior mean `(σ_c²µ̂ + Σy)/(Σ + σ_c²)`. -/
noncomputable def ex1412_mean (R S m y : ℝ) : ℝ := m + S / (S + R) * (y - m)

/-- The Kalman form of the posterior mean is the conjugate one. -/
theorem ex1412_mean_eq {R S : ℝ} (h : S + R ≠ 0) (m y : ℝ) :
    ex1412_mean R S m y = (R * m + S * y) / (S + R) := by
  rw [ex1412_mean]
  field_simp
  ring

/-- LS, Exercise 14.12: the posterior variances `Σ_t` fall strictly with `t`
(`σ_c² > 0`, `σ_µ² > 0`). -/
theorem ex1412_Sigma_strictAnti {R S0 : ℝ} (hR : 0 < R) (hS0 : 0 < S0) (t : ℕ) :
    LS.TimeSeries.jov_Sigma R S0 (t + 1) < LS.TimeSeries.jov_Sigma R S0 t := by
  rw [LS.TimeSeries.jov_closed hR hS0.le, LS.TimeSeries.jov_closed hR hS0.le]
  apply div_lt_div_of_pos_left (mul_pos hS0 hR) (by positivity)
  push_cast
  linarith

/-- LS, Exercise 14.12(a), p. 620: with log utility `m' = βC/C' = β exp(−(c' − c))`, and under the
predictive law `c' − c ∼ N(µ̂_t, σ_c² + Σ_t)`, `E_tm' = β exp(−µ̂_t + (σ_c² + Σ_t)/2)`. -/
theorem exercise_14_12_a (β c c' : ℝ) (mh : ℝ) (V : NNReal) :
    β * Real.exp c / Real.exp c' = β * Real.exp (-(c' - c)) ∧
      ∫ y, β * Real.exp (-y) ∂(gaussianReal mh V) = β * Real.exp (-mh + V / 2) := by
  refine ⟨by rw [neg_sub, Real.exp_sub]; ring, ?_⟩
  have e : (fun y => β * Real.exp (-y)) = fun y => β * Real.exp (0 + (-1) * y) := by
    funext y; congr 2; ring
  rw [e, integral_const_mul, ex142_integral_exp]
  congr 2
  ring

/-- LS, Exercise 14.12(b), p. 620: the gross risk-free return
`R_t = 1/E_tm' = β^{−1}exp(µ̂_t − (σ_c² + Σ_t)/2)`; its log is
`−log β + µ̂_t − (σ_c² + Σ_t)/2`. -/
theorem exercise_14_12_b {β : ℝ} (hβ : 0 < β) (mh R S : ℝ) :
    1 / (β * Real.exp (-mh + (R + S) / 2)) = β⁻¹ * Real.exp (mh - (R + S) / 2) ∧
      Real.log (1 / (β * Real.exp (-mh + (R + S) / 2))) = -Real.log β + mh - (R + S) / 2 := by
  constructor
  · rw [one_div, mul_inv, ← Real.exp_neg]; ring_nf
  · rw [one_div, Real.log_inv, Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

/-- `∫ (a + by) dN(m, v) = a + bm`. -/
theorem ex1412_integral_affine (m : ℝ) (v : NNReal) (a b : ℝ) :
    ∫ y, a + b * y ∂(gaussianReal m v) = a + b * m := by
  have hint : Integrable (fun y : ℝ => y) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_add (integrable_const a) (hint.const_mul b), integral_const_mul,
    integral_id_gaussianReal]
  simp

/-- LS, Exercise 14.12(b): the posterior mean is a martingale under the consumer's predictive
law `y ∼ N(µ̂, σ_c² + Σ)`: `E µ̂' = µ̂`. -/
theorem exercise_14_12_b_martingale (R S mh : ℝ) (V : NNReal) :
    ∫ y, ex1412_mean R S mh y ∂(gaussianReal mh V) = mh := by
  have e : (fun y => ex1412_mean R S mh y) =
      fun y => (mh - S / (S + R) * mh) + S / (S + R) * y := by
    funext y; rw [ex1412_mean]; ring
  rw [e, ex1412_integral_affine]
  ring

/-- LS, Exercise 14.12(b): the expected change of the log risk-free rate,
`E_t log R_{t+1} − log R_t = (Σ_t − Σ_{t+1})/2`, is positive: the rate is expected to rise as the
consumer learns `µ` and the precautionary term `Σ_t` vanishes. -/
theorem exercise_14_12_b_drift {R S0 β : ℝ} (hR : 0 < R) (hS0 : 0 < S0) (mh : ℝ) (t : ℕ) :
    let S := LS.TimeSeries.jov_Sigma R S0 t
    let S' := LS.TimeSeries.jov_Sigma R S0 (t + 1)
    ∫ y, (-Real.log β + ex1412_mean R S mh y - (R + S') / 2)
        ∂(gaussianReal mh (R + S).toNNReal) - (-Real.log β + mh - (R + S) / 2) =
      (S - S') / 2 ∧ 0 < (S - S') / 2 := by
  intro S S'
  have e : (fun y => -Real.log β + ex1412_mean R S mh y - (R + S') / 2) =
      fun y => (-Real.log β - (R + S') / 2 + mh - S / (S + R) * mh) + S / (S + R) * y := by
    funext y; rw [ex1412_mean]; ring
  constructor
  · rw [e, ex1412_integral_affine]
    ring
  · have := ex1412_Sigma_strictAnti hR hS0 t
    simp only [S, S']
    linarith

/-- LS, Exercise 14.13: the innovation variance `Ω = Σ₁₁ + 2Σ₁₂ + Σ₂₂ + σ_c²` of
`y' = µ + z + σ_cε'` given the prior error covariance `Σ` of `(µ, z)`. -/
noncomputable def ex1413_Omega (S11 S12 S22 σc : ℝ) : ℝ := S11 + 2 * S12 + S22 + σc ^ 2

/-- The covariance `a′Mb` of two linear combinations `a·(u₁, u₂, ε)`, `b·(u₁, u₂, ε)` of the
prior errors `u = (µ − µ̂, z − ẑ)` (covariance `Σ`) and the shock `ε ∼ (0, 1)` uncorrelated with
them. -/
def ex1413_cov (S11 S12 S22 : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 * S11 + (a 0 * b 1 + a 1 * b 0) * S12 + a 1 * b 1 * S22 + a 2 * b 2

/-- LS, Exercise 14.13: the Kalman gains `K₁ = (Σ₁₁ + Σ₁₂)/Ω` (for `µ`) and
`K₂ = (ρ(Σ₁₂ + Σ₂₂) + σ_zσ_c)/Ω` (for `z'`). -/
noncomputable def ex1413_K (S11 S12 S22 ρ σc σz : ℝ) : Fin 2 → ℝ :=
  ![(S11 + S12) / ex1413_Omega S11 S12 S22 σc,
    (ρ * (S12 + S22) + σz * σc) / ex1413_Omega S11 S12 S22 σc]

/-- The coefficients on `(u₁, u₂, ε)` of the innovation `e = u₁ + u₂ + σ_cε` and of the updated
errors `µ − µ̂ − K₁e` and `z' − ρẑ − K₂e = ρu₂ + σ_zε − K₂e`. -/
noncomputable def ex1413_err (S11 S12 S22 ρ σc σz : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, σc],
    ![1 - ex1413_K S11 S12 S22 ρ σc σz 0, -ex1413_K S11 S12 S22 ρ σc σz 0,
      -(ex1413_K S11 S12 S22 ρ σc σz 0 * σc)],
    ![-ex1413_K S11 S12 S22 ρ σc σz 1, ρ - ex1413_K S11 S12 S22 ρ σc σz 1,
      σz - ex1413_K S11 S12 S22 ρ σc σz 1 * σc]]

/-- LS, Exercise 14.13(a): the innovation has variance `Ω`, and the gains make both updated
errors uncorrelated with the innovation (for jointly Gaussian variables, the updated estimates are
then the conditional means). -/
theorem exercise_14_13_orth {S11 S12 S22 σc : ℝ} (hΩ : ex1413_Omega S11 S12 S22 σc ≠ 0)
    (ρ σz : ℝ) :
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 0) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      ex1413_Omega S11 S12 S22 σc ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      0 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 2) (ex1413_err S11 S12 S22 ρ σc σz 0) =
      0 := by
  simp only [ex1413_cov, ex1413_err, ex1413_K]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', mul_one, one_mul, Matrix.cons_val, neg_mul]
  refine ⟨by unfold ex1413_Omega; ring, ?_, ?_⟩
  · field_simp
    unfold ex1413_Omega
    ring
  · field_simp
    unfold ex1413_Omega
    ring

/-- LS, Exercise 14.13(a): the covariances of the updated errors are the Riccati form
`AΣA′ + CC′ − KΩK′`, `A = diag(1, ρ)`, `C = (0, σ_z)′`. -/
theorem exercise_14_13_riccati {S11 S12 S22 σc : ℝ} (hΩ : ex1413_Omega S11 S12 S22 σc ≠ 0)
    (ρ σz : ℝ) :
    let K := ex1413_K S11 S12 S22 ρ σc σz
    let Om := ex1413_Omega S11 S12 S22 σc
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1)
        (ex1413_err S11 S12 S22 ρ σc σz 1) = S11 - K 0 * Om * K 0 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 1)
        (ex1413_err S11 S12 S22 ρ σc σz 2) = ρ * S12 - K 0 * Om * K 1 ∧
    ex1413_cov S11 S12 S22 (ex1413_err S11 S12 S22 ρ σc σz 2)
        (ex1413_err S11 S12 S22 ρ σc σz 2) = ρ ^ 2 * S22 + σz ^ 2 - K 1 * Om * K 1 := by
  intro K Om
  simp only [K, Om, ex1413_cov, ex1413_err, ex1413_K]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val', mul_neg, neg_mul, neg_neg, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩ <;>
  · field_simp
    unfold ex1413_Omega
    ring

/-- LS, Exercise 14.13(a), p. 621: with `m' = β exp(−(c' − c))` and the predictive law
`c' − c ∼ N(µ̂_t + ẑ_t, Ω_t)`, `E_tm' = β exp(−(µ̂_t + ẑ_t) + Ω_t/2)`. -/
theorem exercise_14_13_a (β mh zh : ℝ) {S11 S12 S22 σc : ℝ}
    (hΩ : 0 ≤ ex1413_Omega S11 S12 S22 σc) :
    ∫ y, β * Real.exp (-y) ∂(gaussianReal (mh + zh) (ex1413_Omega S11 S12 S22 σc).toNNReal) =
      β * Real.exp (-(mh + zh) + ex1413_Omega S11 S12 S22 σc / 2) := by
  rw [(exercise_14_12_a β 0 0 (mh + zh) _).2, Real.coe_toNNReal _ hΩ]

end LS.AssetPricingEmpirics
