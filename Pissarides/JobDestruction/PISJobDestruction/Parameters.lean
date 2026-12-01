/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISJobDestruction.Shifts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# §2.3: the interest rate, the shock arrival rate and labour's share

Pissarides, §2.3, pp. 53–56, (2.32)–(2.41). As in `Shifts`, each comparative static is split
into the derivative identities along a differentiable solution path of (2.14)–(2.15)
(`eq_2_32_33`, `eq_2_35_36`, `eq_2_39_40`, with satisfiable hypotheses shown by
`parameters_instance_r`, `parameters_instance_lam`, `parameters_instance_beta`) and the signs of
the solution of the resulting linear system (`shifts_linear`).

* The interest rate: `parameters_r_theta_neg` (`∂θ/∂r < 0`), `eq_2_34` (the sign of `∂R/∂r` is
  that of (2.34)), `parameters_eq_2_34_cases` ((2.34) equals the option value minus
  `βcθ/((1 − β)η)`, so it is positive in slack markets and negative for small `η`; at `η = 1` it
  is `z/p − R`).
* The arrival rate of shocks: `eq_2_37`, `eq_2_38`, `parameters_lam_theta_neg` (`∂θ/∂λ < 0`),
  `parameters_lam_R_neg` (`∂R/∂λ < 0`).
* Labour's share: `parameters_beta_signs` (`∂θ/∂β < 0`; the sign of `∂R/∂β` is that of
  `η(θ) − β`), `eq_2_41` (at `η = β`, `∂R/∂β = 0` and `∂θ/∂β = −θ/((1 − β)η)`), and the global
  result `parameters_beta_max`, `parameters_beta_max_cd`: with Cobb–Douglas matching (constant
  `η`) the equilibrium `R` is uniquely maximised at `β = η`.

Departures: the "weighted average of two numbers less than 1" in (2.38) needs `G(R) > 0`
(some shocks lead to destruction); the claim "`R` reaches a unique maximum at `β = η(θ)`" is
proved for constant `η` (the book's benchmark), globally, by comparing equilibria.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (2.32)–(2.33), p. 54: "differentiate (2.14) and (2.15) with respect to `r` to get
`(cη(θ)/(θq(θ)))∂θ/∂r = −((1 − β)/(r + λ))((1 − R)/(r + λ) + ∂R/∂r)` and
`[1 − (λ/(r + λ))(1 − G(R))]∂R/∂r = (λ/(r + λ)²)∫_R^1 (s − R)dG(s) + (βc/(1 − β))∂θ/∂r`", for a
solution path `(R(t), θ(t))` of (2.14)–(2.15) in the interest rate `t`, differentiable at `r`. -/
theorem eq_2_32_33 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q R θ : ℝ → ℝ} {r lam β p c z R' θ' q' η : ℝ} (hrl : r + lam ≠ 0)
    (hR : HasDerivAt R R' r) (hθ : HasDerivAt θ θ' r) (hq : HasDerivAt q q' (θ r))
    (hq0 : q (θ r) ≠ 0) (hθ0 : θ r ≠ 0) (hη : η = -(θ r) * q' / q (θ r)) (hatom : μ {R r} = 0)
    (hJC : ∀ᶠ t in 𝓝 r, (1 - β) * (1 - R t) / (t + lam) = c / q (θ t))
    (hJD : ∀ᶠ t in 𝓝 r, R t - z / p - β * c / (1 - β) * θ t +
      lam / (t + lam) * jd_Phi μ (R t) = 0) :
    c * η / (θ r * q (θ r)) * θ' = -((1 - β) / (r + lam)) * ((1 - R r) / (r + lam) + R') ∧
      (1 - lam / (r + lam) * (1 - jd_G μ (R r))) * R' =
        lam / (r + lam) ^ 2 * jd_Phi μ (R r) + β * c / (1 - β) * θ' := by
  have hP := shifts_Phi_hasDerivAt hint hR hatom
  have hC := shifts_cost_hasDerivAt (c := c) hθ hq hq0 hθ0 hη
  have hden : HasDerivAt (fun t : ℝ => t + lam) 1 r := (hasDerivAt_id' r).add_const lam
  constructor
  · have hj : HasDerivAt (fun t => (1 - β) * (1 - R t) / (t + lam))
        (((1 - β) * -R' * (r + lam) - (1 - β) * (1 - R r) * 1) / (r + lam) ^ 2) r :=
      ((hR.const_sub 1).const_mul (1 - β)).div hden hrl
    have hd := hj.sub hC
    have h0 := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => (1 - β) * (1 - R t) / (t + lam) - c / q (θ t)) (by
        filter_upwards [hJC] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) -this
    field_simp
    ring
  · have hk : HasDerivAt (fun t => lam / (t + lam)) ((0 * (r + lam) - lam * 1) / (r + lam) ^ 2) r :=
      (hasDerivAt_const r lam).div hden hrl
    have hd := ((hR.sub_const (z / p)).sub (hθ.const_mul (β * c / (1 - β)))).add (hk.mul hP)
    have h0 := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => R t - z / p - β * c / (1 - β) * θ t + lam / (t + lam) * jd_Phi μ (R t))
      (by
        filter_upwards [hJD] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) this
    field_simp
    ring

/-- Pissarides, p. 54: "The effect of these shifts on market tightness is unambiguously
negative": for a solution of (2.32)–(2.33) with `R < 1`, `Φ(R) ≥ 0`,
`1 − (λ/(r + λ))(1 − G(R)) > 0`, `cη/(θq) > 0`, `r + λ > 0`, `0 ≤ β < 1`, `c ≥ 0`, `λ ≥ 0`,
`∂θ/∂r < 0`. -/
theorem parameters_r_theta_neg {r lam β c η θ qθ R G Φ R' θ' : ℝ} (hrl : 0 < r + lam)
    (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 ≤ c) (hR : R < 1) (hΦ : 0 ≤ Φ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - G)) (hm : 0 < c * η / (θ * qθ))
    (h32 : c * η / (θ * qθ) * θ' = -((1 - β) / (r + lam)) * ((1 - R) / (r + lam) + R'))
    (h33 : (1 - lam / (r + lam) * (1 - G)) * R' = lam / (r + lam) ^ 2 * Φ +
      β * c / (1 - β) * θ') : θ' < 0 := by
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β * c / (1 - β) := div_nonneg (mul_nonneg hβ0 hc) (by linarith)
  obtain ⟨e1, -⟩ := (shifts_linear (Ω := lam / (r + lam) ^ 2 * Φ) (a := -((1 - R) / (r + lam)))
    hD hm hn hk).1 R' θ' h33 (by linear_combination h32)
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β * c / (1 - β)) := by positivity
  have hneg : (1 - lam / (r + lam) * (1 - G)) * -((1 - R) / (r + lam)) -
      lam / (r + lam) ^ 2 * Φ < 0 := by
    have : 0 < (1 - lam / (r + lam) * (1 - G)) * ((1 - R) / (r + lam)) :=
      mul_pos hD (div_pos (by linarith) hrl)
    have : 0 ≤ lam / (r + lam) ^ 2 * Φ := by positivity
    linarith
  by_contra h
  have : 0 ≤ (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β * c / (1 - β))) * θ' := mul_nonneg hdet.le (not_lt.mp h)
  rw [e1] at this
  have := mul_neg_of_pos_of_neg hn hneg
  linarith

/-- Pissarides, (2.34), p. 54: "Getting rid of the unambiguous `∂θ/∂r` from these expressions and
making use of the original equations (2.14) and (2.15) ... the sign of `∂R/∂r` is the same as the
sign of `z/p + βcθ/(1 − β) − R − βcθ/((1 − β)η(θ))`", at an equilibrium with `θ, q, c, η > 0`. -/
theorem eq_2_34 {μ : Measure ℝ} {r lam β p c z η θ qθ R R' θ' : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ) (hq : 0 < qθ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R))
    (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ) (hJD : equilibrium_JD μ r lam β p c z R θ)
    (h32 : c * η / (θ * qθ) * θ' = -((1 - β) / (r + lam)) * ((1 - R) / (r + lam) + R'))
    (h33 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = lam / (r + lam) ^ 2 * jd_Phi μ R +
      β * c / (1 - β) * θ') :
    (0 < R' ↔ 0 < z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β * c / (1 - β) := div_nonneg (mul_nonneg hβ0 hc.le) (by linarith)
  have hm : 0 < c * η / (θ * qθ) := by positivity
  obtain ⟨-, e2⟩ := (shifts_linear (Ω := lam / (r + lam) ^ 2 * jd_Phi μ R)
    (a := -((1 - R) / (r + lam))) hD hm hn hk).1 R' θ' h33 (by linear_combination h32)
  rw [equilibrium_JD_iff] at hJD
  have hJC' : (1 - R) / (r + lam) = c / ((1 - β) * qθ) := by
    rw [div_mul_eq_div_div_swap, ← hJC]; field_simp
  have hJD' : lam / (r + lam) ^ 2 * jd_Phi μ R =
      (z / p + β * c / (1 - β) * θ - R) / (r + lam) := by
    rw [← hJD]; field_simp; ring
  have e3 : c * η / (θ * qθ) * (lam / (r + lam) ^ 2 * jd_Phi μ R) +
      (1 - β) / (r + lam) * (β * c / (1 - β)) * -((1 - R) / (r + lam)) =
      c * η / (θ * qθ) / (r + lam) *
        (z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η)) := by
    rw [hJD', hJC']
    field_simp
    ring
  rw [e3] at e2
  have hm' : 0 < c * η / (θ * qθ) / (r + lam) := div_pos hm hrl
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - jd_G μ R)) +
      (1 - β) / (r + lam) * (β * c / (1 - β)) := by positivity
  constructor
  · intro h
    have : 0 < c * η / (θ * qθ) / (r + lam) *
        (z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η)) := by
      rw [← e2]; positivity
    exact pos_of_mul_pos_right this hm'.le
  · intro h
    have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - jd_G μ R)) +
        (1 - β) / (r + lam) * (β * c / (1 - β))) * R' := by rw [e2]; positivity
    exact pos_of_mul_pos_right this hdet.le

/-- Pissarides, p. 54: "This expression is generally of ambiguous sign": by (2.15), (2.34) equals
the option value `(λ/(r + λ))Φ(R)` minus `βcθ/((1 − β)η)`; so it is positive iff
`βcθ/(1 − β) < η(λ/(r + λ))Φ(R)` (for instance when `θ` is close to zero), negative when `η` is
small enough, and "if `η(θ)` is close to its upper value of 1, (2.34) approximates `z/p − R`"
(at `η = 1` it equals `z/p − R`). -/
theorem parameters_eq_2_34_cases {μ : Measure ℝ} {r lam β p c z η θ R : ℝ} (hβ1 : β < 1)
    (hη : 0 < η) (hJD : equilibrium_JD μ r lam β p c z R θ) :
    z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η) =
        lam / (r + lam) * jd_Phi μ R - β * c * θ / ((1 - β) * η) ∧
      (0 < z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η) ↔
        β * c * θ / (1 - β) < η * (lam / (r + lam) * jd_Phi μ R)) ∧
      (η = 1 → z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η) = z / p - R) := by
  rw [equilibrium_JD_iff] at hJD
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : z / p + β * c * θ / (1 - β) - R - β * c * θ / ((1 - β) * η) =
      lam / (r + lam) * jd_Phi μ R - β * c * θ / ((1 - β) * η) := by
    have : β * c * θ / (1 - β) = β * c / (1 - β) * θ := by ring
    rw [this]; linarith
  refine ⟨e, ?_, fun h => by rw [h, mul_one]; ring⟩
  rw [e, sub_pos, div_mul_eq_div_div, div_lt_iff₀ hη]
  constructor <;> intro h <;> linarith

/-- Pissarides, (2.35)–(2.36), p. 55: differentiating (2.14) and (2.15) with respect to `λ` gives
`(cη(θ)/(θq(θ)))∂θ/∂λ = −((1 − β)/(r + λ)²)(1 − R) − ((1 − β)/(r + λ))∂R/∂λ` and
`[1 − (λ/(r + λ))(1 − G(R))]∂R/∂λ = −(r/(r + λ)²)∫_R^1 (s − R)dG(s) + (βc/(1 − β))∂θ/∂λ`, for a
solution path in the arrival rate `t`, differentiable at `λ`. -/
theorem eq_2_35_36 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q R θ : ℝ → ℝ} {r lam β p c z R' θ' q' η : ℝ} (hrl : r + lam ≠ 0)
    (hR : HasDerivAt R R' lam) (hθ : HasDerivAt θ θ' lam) (hq : HasDerivAt q q' (θ lam))
    (hq0 : q (θ lam) ≠ 0) (hθ0 : θ lam ≠ 0) (hη : η = -(θ lam) * q' / q (θ lam))
    (hatom : μ {R lam} = 0)
    (hJC : ∀ᶠ t in 𝓝 lam, (1 - β) * (1 - R t) / (r + t) = c / q (θ t))
    (hJD : ∀ᶠ t in 𝓝 lam, R t - z / p - β * c / (1 - β) * θ t +
      t / (r + t) * jd_Phi μ (R t) = 0) :
    c * η / (θ lam * q (θ lam)) * θ' =
        -((1 - β) / (r + lam) ^ 2) * (1 - R lam) - (1 - β) / (r + lam) * R' ∧
      (1 - lam / (r + lam) * (1 - jd_G μ (R lam))) * R' =
        -(r / (r + lam) ^ 2) * jd_Phi μ (R lam) + β * c / (1 - β) * θ' := by
  have hP := shifts_Phi_hasDerivAt hint hR hatom
  have hC := shifts_cost_hasDerivAt (c := c) hθ hq hq0 hθ0 hη
  have hden : HasDerivAt (fun t : ℝ => r + t) 1 lam := (hasDerivAt_id' lam).const_add r
  constructor
  · have hj : HasDerivAt (fun t => (1 - β) * (1 - R t) / (r + t))
        (((1 - β) * -R' * (r + lam) - (1 - β) * (1 - R lam) * 1) / (r + lam) ^ 2) lam :=
      ((hR.const_sub 1).const_mul (1 - β)).div hden hrl
    have hd := hj.sub hC
    have h0 := (hasDerivAt_const lam (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => (1 - β) * (1 - R t) / (r + t) - c / q (θ t)) (by
        filter_upwards [hJC] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) -this
    field_simp
    ring
  · have hk : HasDerivAt (fun t => t / (r + t)) ((1 * (r + lam) - lam * 1) / (r + lam) ^ 2) lam :=
      (hasDerivAt_id' lam).div hden hrl
    have hd := ((hR.sub_const (z / p)).sub (hθ.const_mul (β * c / (1 - β)))).add (hk.mul hP)
    have h0 := (hasDerivAt_const lam (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => R t - z / p - β * c / (1 - β) * θ t + t / (r + t) * jd_Phi μ (R t))
      (by
        filter_upwards [hJD] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) this
    field_simp
    ring

/-- Pissarides, (2.37), p. 55: "It follows by substitution that
`[[1 − (λ/(r + λ))(1 − G(R))](r + λ)cη(θ)/((1 − β)θq(θ)) + βc/(1 − β)]∂θ/∂λ =
(r/(r + λ)²)∫_R^1 (s − R)dG(s) − [1 − (λ/(r + λ))(1 − G(R))](1 − R)/(r + λ)`". -/
theorem eq_2_37 {r lam β c η θ qθ R G Φ R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 ≤ c) (hD : 0 < 1 - lam / (r + lam) * (1 - G))
    (hm : 0 < c * η / (θ * qθ))
    (h35 : c * η / (θ * qθ) * θ' = -((1 - β) / (r + lam) ^ 2) * (1 - R) -
      (1 - β) / (r + lam) * R')
    (h36 : (1 - lam / (r + lam) * (1 - G)) * R' = -(r / (r + lam) ^ 2) * Φ +
      β * c / (1 - β) * θ') :
    ((1 - lam / (r + lam) * (1 - G)) * ((r + lam) * c * η / ((1 - β) * θ * qθ)) +
        β * c / (1 - β)) * θ' =
      r / (r + lam) ^ 2 * Φ - (1 - lam / (r + lam) * (1 - G)) * ((1 - R) / (r + lam)) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β * c / (1 - β) := div_nonneg (mul_nonneg hβ0 hc) (by linarith)
  obtain ⟨e1, -⟩ := (shifts_linear (Ω := -(r / (r + lam) ^ 2) * Φ)
    (a := -((1 - R) / (r + lam))) hD hm hn hk).1 R' θ' h36 (by rw [h35]; field_simp)
  have e : ((1 - lam / (r + lam) * (1 - G)) * ((r + lam) * c * η / ((1 - β) * θ * qθ)) +
      β * c / (1 - β)) * θ' = (r + lam) / (1 - β) *
      ((c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β * c / (1 - β))) * θ') := by
    field_simp
  rw [e, e1]
  field_simp
  ring

/-- Pissarides, (2.38), p. 55: "The right-hand side of this equation is negative because it is
equal to `−((1 − R)/(r + λ))[1 − (λ/(r + λ))(1 − G(R)) − (r/(r + λ))∫_R^1 ((s − R)/(1 − R))dG(s)]`"
(for `R < 1`). -/
theorem eq_2_38 (μ : Measure ℝ) {r lam R G : ℝ} (hrl : 0 < r + lam) (hR : R < 1) :
    r / (r + lam) ^ 2 * jd_Phi μ R - (1 - lam / (r + lam) * (1 - G)) * ((1 - R) / (r + lam)) =
      -((1 - R) / (r + lam)) * (1 - lam / (r + lam) * (1 - G) -
        r / (r + lam) * ∫ s in Set.Ioi R, (s - R) / (1 - R) ∂μ) := by
  have h1 : (1 - R) ≠ 0 := by linarith
  rw [integral_div, ← jd_Phi_eq_setIntegral]
  field_simp
  ring

/-- Pissarides, p. 55: "the last two terms in the square brackets are the weighted average of two
numbers less than 1. Thus market tightness falls with `λ`": with support in `[0, 1]`, `r > 0`,
`λ ≥ 0`, `R < 1` and `G(R) > 0`, the bracket of (2.38) is positive, so a solution of
(2.35)–(2.36) has `∂θ/∂λ < 0`. -/
theorem parameters_lam_theta_neg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ)
    {r lam β c η θ qθ R R' θ' : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hc : 0 ≤ c) (hR : R < 1) (hG : 0 < jd_G μ R) (hm : 0 < c * η / (θ * qθ))
    (h35 : c * η / (θ * qθ) * θ' = -((1 - β) / (r + lam) ^ 2) * (1 - R) -
      (1 - β) / (r + lam) * R')
    (h36 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = -(r / (r + lam) ^ 2) * jd_Phi μ R +
      β * c / (1 - β) * θ') : θ' < 0 := by
  have hrl : 0 < r + lam := by linarith
  have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
  have hk1 : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
  have hG1 := (jd_G_mem μ R).2
  have hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R) := by nlinarith
  have e37 := eq_2_37 hrl hβ0 hβ1 hc hD hm h35 h36
  rw [eq_2_38 μ hrl hR] at e37
  -- the bracket of (2.38) is at least `G(R) > 0`
  have hPle := distribution_Phi_le h1 hint R
  have hint' : ∫ s in Set.Ioi R, (s - R) / (1 - R) ∂μ = jd_Phi μ R / (1 - R) := by
    rw [integral_div, ← jd_Phi_eq_setIntegral]
  have hB : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R) -
      r / (r + lam) * ∫ s in Set.Ioi R, (s - R) / (1 - R) ∂μ := by
    rw [hint']
    have hRp : 0 < 1 - R := by linarith
    have hq : jd_Phi μ R / (1 - R) ≤ 1 - jd_G μ R := by
      rw [div_le_iff₀ hRp]; linarith
    have e : 1 - lam / (r + lam) * (1 - jd_G μ R) = r / (r + lam) + lam / (r + lam) * jd_G μ R := by
      field_simp; ring
    rw [e]
    have hr' : 0 < r / (r + lam) := div_pos hr hrl
    nlinarith
  have hrhs : -((1 - R) / (r + lam)) * (1 - lam / (r + lam) * (1 - jd_G μ R) -
      r / (r + lam) * ∫ s in Set.Ioi R, (s - R) / (1 - R) ∂μ) < 0 := by
    have : 0 < (1 - R) / (r + lam) := div_pos (by linarith) hrl
    nlinarith
  have hcoef : 0 < (1 - lam / (r + lam) * (1 - jd_G μ R)) *
      ((r + lam) * c * η / ((1 - β) * θ * qθ)) + β * c / (1 - β) := by
    have e : (r + lam) * c * η / ((1 - β) * θ * qθ) =
        (r + lam) / (1 - β) * (c * η / (θ * qθ)) := by
      field_simp
    rw [e]
    have : 0 < (r + lam) / (1 - β) := div_pos hrl (by linarith)
    have : 0 ≤ β * c / (1 - β) := div_nonneg (mul_nonneg hβ0 hc) (by linarith)
    positivity
  by_contra h
  have := mul_nonneg hcoef.le (not_lt.mp h)
  linarith

/-- Pissarides, p. 54: "The two effects unambiguously imply a lower reservation productivity":
from (2.36), with `∂θ/∂λ < 0`, `β, c > 0`, `r ≥ 0`, `Φ(R) ≥ 0` and
`1 − (λ/(r + λ))(1 − G(R)) > 0`, `∂R/∂λ < 0`. -/
theorem parameters_lam_R_neg {r lam β c G Φ R' θ' : ℝ} (hr : 0 ≤ r) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hΦ : 0 ≤ Φ) (hD : 0 < 1 - lam / (r + lam) * (1 - G)) (hθ' : θ' < 0)
    (h36 : (1 - lam / (r + lam) * (1 - G)) * R' = -(r / (r + lam) ^ 2) * Φ +
      β * c / (1 - β) * θ') : R' < 0 := by
  have hk : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have h1 : 0 ≤ r / (r + lam) ^ 2 * Φ := mul_nonneg (div_nonneg hr (sq_nonneg _)) hΦ
  have h2 : β * c / (1 - β) * θ' < 0 := mul_neg_of_pos_of_neg hk hθ'
  by_contra h
  have := mul_nonneg hD.le (not_lt.mp h)
  linarith

/-- Pissarides, (2.39)–(2.40), p. 56: "Differentiation of (2.15) with respect to `β` gives
`[1 − (λ/(r + λ))(1 − G(R))]∂R/∂β = (1/(1 − β))[cθ/(1 − β) + βc∂θ/∂β]`" and "Differentiation of
(2.14) gives `(cη(θ)/(θq(θ)))∂θ/∂β = −(1 − R)/(r + λ) − ((1 − β)/(r + λ))∂R/∂β`", for a solution
path in labour's share `t`, differentiable at `β < 1`. -/
theorem eq_2_39_40 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q R θ : ℝ → ℝ} {r lam β p c z R' θ' q' η : ℝ} (hrl : r + lam ≠ 0) (hβ1 : β < 1)
    (hR : HasDerivAt R R' β) (hθ : HasDerivAt θ θ' β) (hq : HasDerivAt q q' (θ β))
    (hq0 : q (θ β) ≠ 0) (hθ0 : θ β ≠ 0) (hη : η = -(θ β) * q' / q (θ β)) (hatom : μ {R β} = 0)
    (hJC : ∀ᶠ t in 𝓝 β, (1 - t) * (1 - R t) / (r + lam) = c / q (θ t))
    (hJD : ∀ᶠ t in 𝓝 β, R t - z / p - t * c / (1 - t) * θ t +
      lam / (r + lam) * jd_Phi μ (R t) = 0) :
    (1 - lam / (r + lam) * (1 - jd_G μ (R β))) * R' =
        1 / (1 - β) * (c * θ β / (1 - β) + β * c * θ') ∧
      c * η / (θ β * q (θ β)) * θ' = -((1 - R β) / (r + lam)) - (1 - β) / (r + lam) * R' := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hP := shifts_Phi_hasDerivAt hint hR hatom
  have hC := shifts_cost_hasDerivAt (c := c) hθ hq hq0 hθ0 hη
  have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) β := by
    simpa using (hasDerivAt_id' β).const_sub 1
  constructor
  · have hk : HasDerivAt (fun t => t * c / (1 - t))
        ((1 * c * (1 - β) - β * c * -1) / (1 - β) ^ 2) β :=
      ((hasDerivAt_id' β).mul_const c).div hs h1
    have hd := ((hR.sub_const (z / p)).sub (hk.mul hθ)).add (hP.const_mul (lam / (r + lam)))
    have h0 := (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => R t - z / p - t * c / (1 - t) * θ t + lam / (r + lam) * jd_Phi μ (R t))
      (by
        filter_upwards [hJD] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) this
    field_simp
    ring
  · have hj : HasDerivAt (fun t => (1 - t) * (1 - R t) / (r + lam))
        ((-1 * (1 - R β) + (1 - β) * -R') / (r + lam)) β :=
      (hs.mul (hR.const_sub 1)).div_const (r + lam)
    have hd := hj.sub hC
    have h0 := (hasDerivAt_const β (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun t => (1 - t) * (1 - R t) / (r + lam) - c / q (θ t)) (by
        filter_upwards [hJC] with t ht
        linear_combination ht)
    have := hd.unique h0
    linear_combination (norm := skip) -this
    field_simp
    ring

/-- Pissarides, p. 56: "The net effect is to reduce market tightness ... but it has ambiguous
effects on the reservation productivity. Interestingly substitution of `∂θ/∂β` from (2.40) into
(2.39) shows that the sign of `∂R/∂β` is the same as the sign of `η(θ) − β`": for a solution of
(2.39)–(2.40) at a point of the job creation curve (2.14), with `R < 1`, `θ, q, c, η > 0`,
`0 ≤ β < 1`, `∂θ/∂β < 0` and `∂R/∂β` has the sign of `η − β`. -/
theorem parameters_beta_signs {r lam β c η θ qθ R G R' θ' : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ) (hq : 0 < qθ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - G)) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ)
    (h39 : (1 - lam / (r + lam) * (1 - G)) * R' = 1 / (1 - β) * (c * θ / (1 - β) + β * c * θ'))
    (h40 : c * η / (θ * qθ) * θ' = -((1 - R) / (r + lam)) - (1 - β) / (r + lam) * R') :
    θ' < 0 ∧ (0 < R' ↔ β < η) ∧ (R' = 0 ↔ β = η) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hR : R < 1 := by
    have : 0 < (1 - β) * (1 - R) / (r + lam) := by rw [hJC]; positivity
    have : 0 < (1 - β) * (1 - R) := by
      by_contra h'; have := div_nonpos_of_nonpos_of_nonneg (not_lt.mp h') hrl.le; linarith
    by_contra h'; nlinarith
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β * c / (1 - β) := div_nonneg (mul_nonneg hβ0 hc.le) (by linarith)
  have hm : 0 < c * η / (θ * qθ) := by positivity
  have h39' : (1 - lam / (r + lam) * (1 - G)) * R' =
      c * θ / (1 - β) ^ 2 + β * c / (1 - β) * θ' := by
    rw [h39]; field_simp
  have h40' : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (-((1 - R) / (1 - β)) - R') := by
    rw [h40]; field_simp
  obtain ⟨e1, e2⟩ := (shifts_linear (Ω := c * θ / (1 - β) ^ 2) (a := -((1 - R) / (1 - β)))
    hD hm hn hk).1 R' θ' h39' h40'
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β * c / (1 - β)) := by positivity
  have hJC' : (1 - R) / (r + lam) = c / ((1 - β) * qθ) := by
    rw [div_mul_eq_div_div_swap, ← hJC]; field_simp
  have e3 : c * η / (θ * qθ) * (c * θ / (1 - β) ^ 2) +
      (1 - β) / (r + lam) * (β * c / (1 - β)) * -((1 - R) / (1 - β)) =
      c ^ 2 / ((1 - β) ^ 2 * qθ) * (η - β) := by
    have e4 : (1 - β) / (r + lam) * (β * c / (1 - β)) * -((1 - R) / (1 - β)) =
        -(β * c / (1 - β)) * ((1 - R) / (r + lam)) := by field_simp
    rw [e4, hJC']
    field_simp
    ring
  rw [e3] at e2
  have hK : 0 < c ^ 2 / ((1 - β) ^ 2 * qθ) := by positivity
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hneg :
        (1 - lam / (r + lam) * (1 - G)) * -((1 - R) / (1 - β)) - c * θ / (1 - β) ^ 2 < 0 := by
      have : 0 < (1 - lam / (r + lam) * (1 - G)) * ((1 - R) / (1 - β)) :=
        mul_pos hD (div_pos (by linarith) (by linarith))
      have : 0 < c * θ / (1 - β) ^ 2 := by positivity
      linarith
    by_contra h
    have := mul_nonneg hdet.le (not_lt.mp h)
    rw [e1] at this
    have := mul_neg_of_pos_of_neg hn hneg
    linarith
  · have : 0 < c ^ 2 / ((1 - β) ^ 2 * qθ) * (η - β) := by rw [← e2]; positivity
    have := pos_of_mul_pos_right this hK.le
    linarith
  · have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β * c / (1 - β))) * R' := by
      rw [e2]; exact mul_pos hK (by linarith)
    exact pos_of_mul_pos_right this hdet.le
  · rw [h, mul_zero] at e2
    have := (mul_eq_zero.mp e2.symm).resolve_left hK.ne'
    linarith
  · have hz : η - β = 0 := by rw [h]; ring
    rw [hz, mul_zero] at e2
    exact (mul_eq_zero.mp e2).resolve_left hdet.ne'

/-- Pissarides, (2.41), p. 56: "Under this restriction [a constant `η` equal to `β`] the
reservation productivity is independent of labor's share, and the net effect of labor's share on
market tightness becomes `∂θ/∂β = −θ/((1 − β)η)`": for a solution of (2.39)–(2.40) at a point of
(2.14) with `η = β`, `∂R/∂β = 0` and `∂θ/∂β = −θ/((1 − β)η)`. -/
theorem eq_2_41 {r lam β c η θ qθ R G R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ) (hq : 0 < qθ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - G)) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ)
    (hηβ : η = β)
    (h39 : (1 - lam / (r + lam) * (1 - G)) * R' = 1 / (1 - β) * (c * θ / (1 - β) + β * c * θ'))
    (h40 : c * η / (θ * qθ) * θ' = -((1 - R) / (r + lam)) - (1 - β) / (r + lam) * R') :
    R' = 0 ∧ θ' = -θ / ((1 - β) * η) := by
  have hR0 := ((parameters_beta_signs hrl hβ0 hβ1 hc hη hθ hq hD hJC h39 h40).2.2).mpr hηβ.symm
  refine ⟨hR0, ?_⟩
  rw [hR0, mul_zero, sub_zero] at h40
  have h1 : (1 - β) ≠ 0 := by linarith
  have hJC' : (1 - R) / (r + lam) = c / ((1 - β) * qθ) := by
    rw [div_mul_eq_div_div_swap, ← hJC]; field_simp
  rw [hJC'] at h40
  field_simp at h40 ⊢
  linear_combination h40

/-- Pissarides, p. 56 (with constant elasticity): if `q(θ) = Aθ^{−η}` and `(R, θ)` with `θ > 0`
solves (2.14)–(2.15) at labour share `β ∈ (0, 1)`, then with `H(R) = R + (λ/(r + λ))Φ(R) − z/p`,
`H(R)^η/(1 − R) = (Ac^η/(c(r + λ)))·β^η(1 − β)^{1−η}`. -/
theorem parameters_beta_identity {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z A η R θ : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hA : 0 < A) (hθ : 0 < θ)
    (hR : R < 1) (hq : q θ = A * θ ^ (-η)) (hJC : equilibrium_JC q r lam β c R θ)
    (hJD : equilibrium_JD μ r lam β p c z R θ) :
    (R + lam / (r + lam) * jd_Phi μ R - z / p) ^ η / (1 - R) =
      A * c ^ η / (c * (r + lam)) * (β ^ η * (1 - β) ^ (1 - η)) := by
  rw [equilibrium_JD_iff] at hJD
  unfold equilibrium_JC at hJC
  have h1 : 0 < 1 - β := by linarith
  have hR1 : 0 < 1 - R := by linarith
  have hH : R + lam / (r + lam) * jd_Phi μ R - z / p = β * c / (1 - β) * θ := by linarith
  have hθη : θ ^ η = A * (1 - β) * (1 - R) / (c * (r + lam)) := by
    rw [hq, Real.rpow_neg hθ.le] at hJC
    have hp : 0 < θ ^ η := Real.rpow_pos_of_pos hθ η
    field_simp at hJC ⊢
    linear_combination -hJC
  rw [hH, Real.mul_rpow (by positivity) hθ.le, Real.div_rpow (by positivity) h1.le,
    Real.mul_rpow hβ0.le hc.le, hθη, Real.rpow_sub h1, Real.rpow_one]
  have : 0 < (1 - β) ^ η := Real.rpow_pos_of_pos h1 η
  field_simp

/-- Pissarides, p. 56: for `0 < η < 1`, `β ↦ β^η(1 − β)^{1−η}` on `(0, 1)` has its unique maximum
at `β = η` (`log x < x − 1` for `x ≠ 1`). -/
theorem parameters_phi_lt {β η : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hne : β ≠ η) : β ^ η * (1 - β) ^ (1 - η) < η ^ η * (1 - η) ^ (1 - η) := by
  have h1 : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - η := by linarith
  have p1 := Real.rpow_pos_of_pos hβ0 η
  have p2 := Real.rpow_pos_of_pos h1 (1 - η)
  have p3 := Real.rpow_pos_of_pos hη0 η
  have p4 := Real.rpow_pos_of_pos h2 (1 - η)
  rw [← Real.log_lt_log_iff (mul_pos p1 p2) (mul_pos p3 p4), Real.log_mul p1.ne' p2.ne',
    Real.log_mul p3.ne' p4.ne', Real.log_rpow hβ0, Real.log_rpow h1, Real.log_rpow hη0,
    Real.log_rpow h2]
  have ha := Real.log_lt_sub_one_of_pos (div_pos hβ0 hη0)
    (fun h => hne (by field_simp at h; linarith))
  have hb := Real.log_lt_sub_one_of_pos (div_pos h1 h2)
    (fun h => hne (by field_simp at h; linarith))
  rw [Real.log_div hβ0.ne' hη0.ne'] at ha
  rw [Real.log_div h1.ne' h2.ne'] at hb
  have e1 : η * (β / η - 1) = β - η := by field_simp
  have e2 : (1 - η) * ((1 - β) / (1 - η) - 1) = η - β := by field_simp; ring
  nlinarith

/-- Pissarides, p. 56: "So `R` reaches a unique maximum at `β = η(θ)`", for a constant
elasticity: if `q(θ) = Aθ^{−η}` with `0 < η < 1`, `(R₁, θ₁)` is an equilibrium (2.14)–(2.15) at
labour share `β₁ ∈ (0, 1)`, `β₁ ≠ η`, and `(R₂, θ₂)` is an equilibrium at `β = η`, then
`R₁ < R₂`. -/
theorem parameters_beta_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam p c z A η β₁ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hc : 0 < c) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1)
    (hq : ∀ θ > 0, q θ = A * θ ^ (-η)) (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (hne : β₁ ≠ η)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β₁ c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β₁ p c z R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam η c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam η p c z R₂ θ₂) :
    R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  have hqp : ∀ θ > 0, 0 < q θ := fun θ hθ => by rw [hq θ hθ]; positivity
  have hR₁ := equilibrium_R_lt_one hrl hβ1 hc (hqp θ₁ hθ₁) hC₁
  have hR₂ := equilibrium_R_lt_one hrl hη1 hc (hqp θ₂ hθ₂) hC₂
  have hT₁ := parameters_beta_identity hrl hβ0 hβ1 hc hA hθ₁ hR₁ (hq θ₁ hθ₁) hC₁ hD₁
  have hT₂ := parameters_beta_identity hrl hη0 hη1 hc hA hθ₂ hR₂ (hq θ₂ hθ₂) hC₂ hD₂
  have hφ := parameters_phi_lt hβ0 hβ1 hη0 hη1 hne
  have hK : 0 < A * c ^ η / (c * (r + lam)) := by positivity
  have hlt : (R₁ + lam / (r + lam) * jd_Phi μ R₁ - z / p) ^ η / (1 - R₁) <
      (R₂ + lam / (r + lam) * jd_Phi μ R₂ - z / p) ^ η / (1 - R₂) := by
    rw [hT₁, hT₂]; exact mul_lt_mul_of_pos_left hφ hK
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have hH₂ : 0 < R₂ + lam / (r + lam) * jd_Phi μ R₂ - z / p := by
    have : 0 < η * c / (1 - η) * θ₂ := by
      have : 0 < 1 - η := by linarith
      positivity
    linarith
  by_contra h
  have h' := not_lt.mp h
  have hD := (distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)).monotone h'
  have hpow : (R₂ + lam / (r + lam) * jd_Phi μ R₂ - z / p) ^ η ≤
      (R₁ + lam / (r + lam) * jd_Phi μ R₁ - z / p) ^ η :=
    Real.rpow_le_rpow hH₂.le (by linarith) hη0.le
  have hden : 1 - R₁ ≤ 1 - R₂ := by linarith
  have hH₁ : 0 ≤ (R₁ + lam / (r + lam) * jd_Phi μ R₁ - z / p) ^ η :=
    Real.rpow_nonneg (by linarith) η
  have : (R₂ + lam / (r + lam) * jd_Phi μ R₂ - z / p) ^ η / (1 - R₂) ≤
      (R₁ + lam / (r + lam) * jd_Phi μ R₁ - z / p) ^ η / (1 - R₁) :=
    calc _ ≤ (R₁ + lam / (r + lam) * jd_Phi μ R₁ - z / p) ^ η / (1 - R₂) :=
          div_le_div_of_nonneg_right hpow (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left hH₁ (by linarith) hden
  linarith

/-- Pissarides, p. 56, for Cobb–Douglas matching `m = Au^αv^{1−α}` (`q(θ) = Aθ^{−α}`, constant
`η = α`): for every productivity distribution with support in `[0, 1]`, `r > 0`, `λ ≥ 0`, `c > 0`
and `z < p`, the equilibrium reservation productivity, as a function of labour's share
`β ∈ (0, 1)`, is uniquely maximised at `β = α`. -/
theorem parameters_beta_max_cd {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {r lam p c z : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hc : 0 < c) (hzp : z / p < 1) :
    ∃ Rmax θmax : ℝ, 0 < θmax ∧
      equilibrium_JC (dm_q (dm_cdMatching A α hA hα0 hα1)) r lam α c Rmax θmax ∧
      equilibrium_JD μ r lam α p c z Rmax θmax ∧
      ∀ β R θ : ℝ, 0 < β → β < 1 → β ≠ α → 0 < θ →
        equilibrium_JC (dm_q (dm_cdMatching A α hA hα0 hα1)) r lam β c R θ →
        equilibrium_JD μ r lam β p c z R θ → R < Rmax := by
  obtain ⟨⟨Rm, θm⟩, ⟨hθm, hCm, hDm⟩, -⟩ := equilibrium_cd hA hα0 hα1 h1 hint hr hlam hα0 hα1 hc hzp
  refine ⟨Rm, θm, hθm, hCm, hDm, fun β R θ hβ0 hβ1 hne hθ hC hD => ?_⟩
  exact parameters_beta_max hint hr hlam hc hA hα0 hα1 (fun θ hθ => dm_cd_q hA hα0 hα1 hθ)
    hβ0 hβ1 hne hθ hθm hC hD hCm hDm

/-- Pissarides, p. 54 (the hypotheses of `eq_2_32_33` are satisfiable): for the point mass at
`1`, `q(θ) = 1/θ`, `λ = 1`, `β = 1/2`, `c = 1`, `z/p = 1/2`, the path `R(t) = t/(2t + 1)`,
`θ(t) = 1/(2(2t + 1))` in the interest rate solves (2.14)–(2.15) near `r = 1`. -/
theorem parameters_instance_r :
    let R : ℝ → ℝ := fun t => t / (2 * t + 1)
    let θ : ℝ → ℝ := fun t => 1 / (2 * (2 * t + 1))
    let q : ℝ → ℝ := fun x => x⁻¹
    DifferentiableAt ℝ R 1 ∧ DifferentiableAt ℝ θ 1 ∧ DifferentiableAt ℝ q (θ 1) ∧
      q (θ 1) ≠ 0 ∧ θ 1 ≠ 0 ∧ Measure.dirac (1 : ℝ) {R 1} = 0 ∧
      (∀ᶠ t in 𝓝 1, (1 - 1 / 2) * (1 - R t) / (t + 1) = 1 / q (θ t)) ∧
      (∀ᶠ t in 𝓝 1, R t - 1 / 2 - 1 / 2 * 1 / (1 - 1 / 2) * θ t +
        1 / (t + 1) * jd_Phi (Measure.dirac (1 : ℝ)) (R t) = 0) := by
  intro R θ q
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num [q, θ], by norm_num [θ], ?_, ?_, ?_⟩
  · simp only [R]; fun_prop (disch := norm_num)
  · simp only [θ]; fun_prop (disch := norm_num)
  · simp only [q, θ]; fun_prop (disch := norm_num)
  · simp only [R]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h1 : (2 * t + 1) ≠ 0 := by linarith
    have h2 : (t + 1) ≠ 0 := by linarith
    simp only [R, q, θ]
    field_simp
    ring
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h1 : 0 < 2 * t + 1 := by linarith
    have h2 : (t + 1) ≠ 0 := by linarith
    have hR1 : t / (2 * t + 1) ≤ 1 := by rw [div_le_one h1]; linarith
    simp only [R, θ]
    rw [distribution_dirac_Phi, max_eq_left (by linarith)]
    field_simp
    ring

/-- Pissarides, p. 55 (the hypotheses of `eq_2_35_36` are satisfiable): for the point mass at
`1`, `q(θ) = 1/θ`, `r = 1`, `β = 1/2`, `c = 1`, `z/p = 1/2`, the path `R(t) = (2 − t)/3`,
`θ(t) = 1/6` in the arrival rate solves (2.14)–(2.15) near `λ = 1`. -/
theorem parameters_instance_lam :
    let R : ℝ → ℝ := fun t => (2 - t) / 3
    let θ : ℝ → ℝ := fun _ => 1 / 6
    let q : ℝ → ℝ := fun x => x⁻¹
    DifferentiableAt ℝ R 1 ∧ DifferentiableAt ℝ θ 1 ∧ DifferentiableAt ℝ q (θ 1) ∧
      q (θ 1) ≠ 0 ∧ θ 1 ≠ 0 ∧ Measure.dirac (1 : ℝ) {R 1} = 0 ∧
      (∀ᶠ t in 𝓝 1, (1 - 1 / 2) * (1 - R t) / (1 + t) = 1 / q (θ t)) ∧
      (∀ᶠ t in 𝓝 1, R t - 1 / 2 - 1 / 2 * 1 / (1 - 1 / 2) * θ t +
        t / (1 + t) * jd_Phi (Measure.dirac (1 : ℝ)) (R t) = 0) := by
  intro R θ q
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), t ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num [q, θ], by norm_num [θ], ?_, ?_, ?_⟩
  · simp only [R]; fun_prop
  · simp only [θ]; fun_prop
  · simp only [q, θ]; fun_prop (disch := norm_num)
  · simp only [R]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h2 : (1 + t) ≠ 0 := by linarith
    simp only [R, q, θ]
    field_simp
    ring
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h2 : (1 + t) ≠ 0 := by linarith
    simp only [R, θ]
    rw [distribution_dirac_Phi, max_eq_left (by linarith)]
    field_simp
    ring

/-- Pissarides, p. 56 (the hypotheses of `eq_2_39_40` are satisfiable): for the point mass at
`1`, `q(θ) = 1/θ`, `r = λ = 1`, `c = 1`, `z/p = 1/2`, the path `R(t) = t/(1 + t)`,
`θ(t) = (1 − t)/(2(1 + t))` in labour's share solves (2.14)–(2.15) near `β = 1/2`. -/
theorem parameters_instance_beta :
    let R : ℝ → ℝ := fun t => t / (1 + t)
    let θ : ℝ → ℝ := fun t => (1 - t) / (2 * (1 + t))
    let q : ℝ → ℝ := fun x => x⁻¹
    DifferentiableAt ℝ R (1 / 2) ∧ DifferentiableAt ℝ θ (1 / 2) ∧
      DifferentiableAt ℝ q (θ (1 / 2)) ∧ q (θ (1 / 2)) ≠ 0 ∧ θ (1 / 2) ≠ 0 ∧
      Measure.dirac (1 : ℝ) {R (1 / 2)} = 0 ∧
      (∀ᶠ t in 𝓝 (1 / 2), (1 - t) * (1 - R t) / (1 + 1) = 1 / q (θ t)) ∧
      (∀ᶠ t in 𝓝 (1 / 2), R t - 1 / 2 - t * 1 / (1 - t) * θ t +
        1 / (1 + 1) * jd_Phi (Measure.dirac (1 : ℝ)) (R t) = 0) := by
  intro R θ q
  have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), t ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num [q, θ], by norm_num [θ], ?_, ?_, ?_⟩
  · simp only [R]; fun_prop (disch := norm_num)
  · simp only [θ]; fun_prop (disch := norm_num)
  · simp only [q, θ]; fun_prop (disch := norm_num)
  · simp only [R]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    simp only [R, q, θ]
    field_simp
    ring
  · filter_upwards [hev] with t ht
    obtain ⟨ht1, ht2⟩ := ht
    have h1 : 0 < 1 + t := by linarith
    have h2 : (1 - t) ≠ 0 := by linarith
    have hR1 : t / (1 + t) ≤ 1 := by rw [div_le_one h1]; linarith
    simp only [R, θ]
    rw [distribution_dirac_Phi, max_eq_left (by linarith)]
    field_simp
    ring

end Pissarides.JobDestruction
