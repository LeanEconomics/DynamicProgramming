/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination

/-!
# The feedback coefficient `λ₂(γ)` (LS §11.10.6, (11.10.16), pp. 424–425)

With CRRA utility, `f(k) = k^α` and no taxes, the linearised Euler equation has
`λ₁λ₂ = 1/β` and `λ₁ + λ₂ = S(γ) = 1 + 1/β + K/γ`, where `K = −βc̄f''(k̄) > 0`
(`lin_crra_sum`). So `λ₂` is the smaller root of `x² − S(γ)x + 1/β`. We prove the closed form

`λ₂(γ) = γ / (a₁γ + a₂ + (a₃γ + a₄γ² + a₅)^{1/2})`

with `a₁ = (1 + β)/2`, `a₂ = βK/2`, `a₃ = βK(1 + β)/2`, `a₄ = (1 − β)²/4`, `a₅ = β²K²/4`
(`lam2_root`, `eq_11_10_16`), and the claims of p. 425: `0 < λ₂ < 1`, the split
`βλ₂² < 1 < βλ₁²` with `λ₁ = 1/(βλ₂)` (`lam2_split`), `λ₂` strictly increasing in `γ`
(`lam2_strictMonoOn`), `λ₂ → 0` as `γ → 0` (`lam2_tendsto_zero`) and `λ₂ → 1` as `γ → ∞`
(`lam2_tendsto_one`).

**Correction.** The printed (11.10.16) is `γ/[a₁γ⁻¹ + a₂ + a₃(γ⁻¹ + a₄γ⁻² + a₅)^{1/2}]`. With the
printed coefficients it gives `λ₂(2) > 1` (`eq_11_10_16_printed_false`), impossible for the stable
root (`lam2_lt_one`), and it diverges as `γ → ∞`. The book's `a₁ = .975 = (1 + β)/2` and
`a₄ = .00063 ≈ (1 − β)²/4` at `β = .95` agree with the corrected form.
-/

namespace LS.FiscalPoliciesGrowth

open Filter Topology

/-- The corrected closed form (11.10.16) (LS, p. 424). -/
noncomputable def lam2 (β K γ : ℝ) : ℝ :=
  γ / ((1 + β) / 2 * γ + β * K / 2 +
    Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4))

/-- The sum of the roots, `S(γ) = 1 + 1/β + K/γ` (LS, p. 424). -/
noncomputable def lamSum (β K γ : ℝ) : ℝ := 1 + 1 / β + K / γ

/-- The denominator of `lam2` is positive. -/
theorem lam2_den_pos {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    0 < (1 + β) / 2 * γ + β * K / 2 +
      Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) := by
  have := Real.sqrt_nonneg (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4)
  positivity

/-- `λ₂(γ) > 0`. -/
theorem lam2_pos {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) : 0 < lam2 β K γ :=
  div_pos hγ (lam2_den_pos hβ hK hγ)

/-- **(11.10.16)**, corrected (LS, p. 424): `λ₂(γ)` is a root of `x² − S(γ)x + 1/β`. -/
theorem lam2_root {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam2 β K γ ^ 2 - lamSum β K γ * lam2 β K γ + 1 / β = 0 := by
  set Q := β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4
  set r := Real.sqrt Q
  have hQ : 0 ≤ Q := by positivity
  have hr : r ^ 2 = Q := Real.sq_sqrt hQ
  set den := (1 + β) / 2 * γ + β * K / 2 + r
  have hden : 0 < den := lam2_den_pos hβ hK hγ
  have key : β * γ ^ 2 - (β * γ + γ + β * K) * den + den ^ 2 = 0 := by
    simp only [den]
    linear_combination hr
  have hl : lam2 β K γ = γ / den := rfl
  have : (γ / den) ^ 2 - (1 + 1 / β + K / γ) * (γ / den) + 1 / β =
      (β * γ ^ 2 - (β * γ + γ + β * K) * den + den ^ 2) / (β * den ^ 2) := by
    field_simp
  rw [hl, lamSum, this, key, zero_div]

/-- The companion root `λ₁ = 1/(βλ₂)`. -/
noncomputable def lam1 (β K γ : ℝ) : ℝ := 1 / (β * lam2 β K γ)

/-- LS, p. 421 and p. 424: `λ₁ + λ₂ = S(γ)` and `λ₁λ₂ = 1/β`, so
`φ(L) = φ₀(1 − λ₁L)(1 − λ₂L)` with `φ₁ = −φ₀S(γ)`, `φ₂ = φ₀/β`. -/
theorem lam_sum_prod {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam1 β K γ + lam2 β K γ = lamSum β K γ ∧ lam1 β K γ * lam2 β K γ = 1 / β := by
  have hl := lam2_pos hβ hK hγ
  have hroot := lam2_root hβ hK hγ
  constructor
  · unfold lam1
    field_simp
    field_simp at hroot
    linarith
  · unfold lam1
    field_simp

/-- `λ₂(γ) < 1` for every `γ > 0` (LS, Figure 11.10.1, p. 425). -/
theorem lam2_lt_one {β K γ : ℝ} (hβ0 : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    lam2 β K γ < 1 := by
  have hden := lam2_den_pos hβ0 hK hγ
  unfold lam2
  rw [div_lt_one hden]
  have hQ : (1 - β) / 2 * γ ≤ Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2
      + β ^ 2 * K ^ 2 / 4) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_pos hβ0 hK, mul_pos (mul_pos hβ0 hK) hγ]
  nlinarith [mul_pos hβ0 hK]

/-- LS, p. 421 with p. 424: `βλ₂² < 1 < βλ₁²` (the roots split around `β^{−1/2}`) and
`λ₂ < λ₁`. -/
theorem lam2_split {β K γ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hγ : 0 < γ) :
    β * lam2 β K γ ^ 2 < 1 ∧ 1 < β * lam1 β K γ ^ 2 ∧ lam2 β K γ < lam1 β K γ := by
  have hl := lam2_pos hβ0 hK hγ
  have hl1 := lam2_lt_one hβ0 hK hγ
  have hsq : β * lam2 β K γ ^ 2 < 1 := by nlinarith
  have hl1' : lam1 β K γ = 1 / (β * lam2 β K γ) := rfl
  have hpos : 0 < β * lam2 β K γ := mul_pos hβ0 hl
  refine ⟨hsq, ?_, ?_⟩
  · rw [hl1', div_pow, one_pow, mul_one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [hl1', lt_div_iff₀ hpos]
    nlinarith

/-- **(11.10.16)** (LS, p. 424): if `λ₁ + λ₂ = S(γ)`, `λ₁λ₂ = 1/β` and `λ₂ ≤ λ₁`, then
`λ₂ = λ₂(γ)`, the corrected closed form. -/
theorem eq_11_10_16 {β K γ l1 l2 : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) (hγ : 0 < γ)
    (hsum : l1 + l2 = lamSum β K γ) (hprod : l1 * l2 = 1 / β) (hle : l2 ≤ l1) :
    l2 = lam2 β K γ := by
  obtain ⟨hs, hp⟩ := lam_sum_prod hβ0 hK hγ
  obtain ⟨-, -, hlt⟩ := lam2_split hβ0 hβ1 hK hγ
  have hfac : (l2 - lam2 β K γ) * (l2 - lam1 β K γ) = 0 := by
    have : l1 = lamSum β K γ - l2 := by linarith
    rw [this] at hprod
    linear_combination (-l2) * hs + hp - hprod
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have : l1 = lam2 β K γ := by linarith
    linarith

/-- `1/λ₂(γ) = a₁ + a₂/γ + (a₃/γ + a₄ + a₅/γ²)^{1/2}` for `γ > 0`. -/
theorem lam2_inv_eq {β K γ : ℝ} (hβ : 0 < β) (hK : 0 < K) (hγ : 0 < γ) :
    (lam2 β K γ)⁻¹ = (1 + β) / 2 + β * K / 2 / γ +
      Real.sqrt (β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2) := by
  have hs : Real.sqrt (β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2) =
      Real.sqrt (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) / γ := by
    have hA : β * K * (1 + β) / 2 / γ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 / γ ^ 2 =
        (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 + β ^ 2 * K ^ 2 / 4) / γ ^ 2 := by
      field_simp
    rw [hA, Real.sqrt_div (by positivity), Real.sqrt_sq hγ.le]
  rw [hs]
  unfold lam2
  rw [inv_div]
  field_simp

/-- LS, p. 425: `λ₂(γ)` is strictly increasing in `γ > 0`. -/
theorem lam2_strictMonoOn {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    StrictMonoOn (lam2 β K) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hinv : (lam2 β K y)⁻¹ < (lam2 β K x)⁻¹ := by
    rw [lam2_inv_eq hβ hK hx0, lam2_inv_eq hβ hK hy0]
    have h1 : β * K / 2 / y < β * K / 2 / x := div_lt_div_of_pos_left (by positivity) hx0 hxy
    have h2 : β * K * (1 + β) / 2 / y ≤ β * K * (1 + β) / 2 / x :=
      div_le_div_of_nonneg_left (by positivity) hx0 hxy.le
    have h3 : β ^ 2 * K ^ 2 / 4 / y ^ 2 ≤ β ^ 2 * K ^ 2 / 4 / x ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx0.le hxy.le 2)
    have h4 := Real.sqrt_le_sqrt (show β * K * (1 + β) / 2 / y + (1 - β) ^ 2 / 4 +
      β ^ 2 * K ^ 2 / 4 / y ^ 2 ≤ β * K * (1 + β) / 2 / x + (1 - β) ^ 2 / 4 +
        β ^ 2 * K ^ 2 / 4 / x ^ 2 by linarith)
    linarith
  exact (inv_lt_inv₀ (lam2_pos hβ hK hy0) (lam2_pos hβ hK hx0)).mp hinv

/-- LS, p. 424: as `γ → 0⁺`, `λ₂ → 0`: with linear utility the return to the steady state is
immediate. -/
theorem lam2_tendsto_zero {β K : ℝ} (hβ : 0 < β) (hK : 0 < K) :
    Tendsto (lam2 β K) (𝓝[>] 0) (𝓝 0) := by
  have hup : Tendsto (fun γ : ℝ => γ / (β * K / 2)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun γ : ℝ => γ / (β * K / 2)) (𝓝 0) (𝓝 (0 / (β * K / 2))) :=
      (continuous_id.div_const _).tendsto 0
    rw [zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (lam2_pos hβ hK hγ).le
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ0 : 0 < γ := hγ
    unfold lam2
    apply div_le_div_of_nonneg_left hγ0.le (by positivity)
    have := Real.sqrt_nonneg (β * K * (1 + β) / 2 * γ + (1 - β) ^ 2 / 4 * γ ^ 2 +
      β ^ 2 * K ^ 2 / 4)
    nlinarith

/-- LS, p. 425: as `γ → ∞`, `λ₂ → 1`, the root of `λ² − (1 + R)λ + R` with `R = 1/β`. -/
theorem lam2_tendsto_one {β K : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hK : 0 < K) :
    Tendsto (lam2 β K) atTop (𝓝 1) := by
  have hinv0 : Tendsto (fun γ : ℝ => γ⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hsq0 : Tendsto (fun γ : ℝ => (γ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hlim : Tendsto (fun γ : ℝ => (1 + β) / 2 + β * K / 2 * γ⁻¹ +
      Real.sqrt (β * K * (1 + β) / 2 * γ⁻¹ + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * (γ ^ 2)⁻¹))
      atTop (𝓝 ((1 + β) / 2 + β * K / 2 * 0 +
        Real.sqrt (β * K * (1 + β) / 2 * 0 + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * 0))) := by
    refine (tendsto_const_nhds.add (hinv0.const_mul _)).add ?_
    exact (Real.continuous_sqrt.tendsto _).comp
      (((hinv0.const_mul _).add tendsto_const_nhds).add (hsq0.const_mul _))
  have hval : (1 + β) / 2 + β * K / 2 * 0 +
      Real.sqrt (β * K * (1 + β) / 2 * 0 + (1 - β) ^ 2 / 4 + β ^ 2 * K ^ 2 / 4 * 0) = 1 := by
    have : (1 - β) ^ 2 / 4 = ((1 - β) / 2) ^ 2 := by ring
    simp only [mul_zero, zero_add, add_zero]
    rw [this, Real.sqrt_sq (by linarith)]
    ring
  rw [hval] at hlim
  have h := hlim.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with γ hγ
  rw [← inv_inv (lam2 β K γ), lam2_inv_eq hβ0 hK hγ]
  simp only [div_eq_mul_inv]

/-- The printed (11.10.16) (LS, p. 424) with the printed coefficients `a₁ = .975`, `a₂ = .0329`,
`a₃ = .0642`, `a₄ = .00063`, `a₅ = .0011`. -/
noncomputable def lam2Printed (γ : ℝ) : ℝ :=
  γ / (0.975 * γ⁻¹ + 0.0329 + 0.0642 * Real.sqrt (γ⁻¹ + 0.00063 * (γ ^ 2)⁻¹ + 0.0011))

/-- **(11.10.16) is false as printed** (LS, p. 424): at `γ = 2` the printed formula exceeds 1,
whereas the stable root always lies in `(0, 1)` (`lam2_lt_one`). -/
theorem eq_11_10_16_printed_false : 1 < lam2Printed 2 := by
  unfold lam2Printed
  have hs : Real.sqrt ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011) ≤ 1 := by
    rw [Real.sqrt_le_one]
    norm_num
  have hs0 := Real.sqrt_nonneg ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011)
  set r := Real.sqrt ((2 : ℝ)⁻¹ + 0.00063 * ((2 : ℝ) ^ 2)⁻¹ + 0.0011)
  have hden : 0 < 0.975 * (2 : ℝ)⁻¹ + 0.0329 + 0.0642 * r := by positivity
  rw [one_lt_div hden]
  norm_num
  linarith

end LS.FiscalPoliciesGrowth
