/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import SearchAndMatching.JDDistribution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The distribution of idiosyncratic productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §2.1, p. 38, and §2.3, pp. 50–52. When
an idiosyncratic shock arrives the job's productivity `x` is redrawn from a distribution `G` with
support in `[0, 1]`. Here `G` is a probability measure `μ` on `ℝ` with `μ(−∞, 0) = 0` and
`μ(1, ∞) = 0` and an integrable identity; the distribution function is Miao's `jd_G μ R = μ(−∞, R]`
and the option-value integral `∫_R^1 (s − R) dG(s)` of (2.13) and (2.15) is Miao's
`jd_Phi μ R = ∫ max(s − R, 0) dμ` (imported from `SearchAndMatching.JDDistribution`, which proves
it is nonnegative, antitone, `1`-Lipschitz and continuous, with derivative `−(1 − G(R))` at
non-atoms). Jobs continue on `(R, 1]` and are destroyed on `[0, R]`.

* `distribution_ae_le_one`, `distribution_Phi_eq_zero`, `distribution_Phi_of_nonpos`,
  `distribution_G_of_neg`, `distribution_G_of_one_le`, `distribution_G_add`: the support
  facts: `Φ(R) = 0` for `R ≥ 1`, `Φ(R) = x̄ − R` for `R ≤ 0`, `G(R) = 0` for `R < 0`.
* `eq_2_29`: `1 − x̄ = ∫_0^1 (1 − s) dG(s)`.
* `distribution_int_one_sub`, `distribution_Phi_le`: `∫_R^1 (1 − s) dG = (1 − R)(1 − G(R)) − Φ(R)`,
  hence `Φ(R) ≤ (1 − R)(1 − G(R))`.
* `distribution_eq_2_28_pos`: `1 − x̄ − (λ/(r + λ))∫_R^1 (1 − s) dG > 0` when `r > 0` and `x̄ < 1`
  (the positivity of (2.28)).
* `distribution_D_gap`, `distribution_D_strictMono`: `R ↦ R + aΦ(R)` is strictly increasing with
  slope at least `1 − a` for `0 ≤ a < 1` (the left-hand side of the job destruction condition).
* `distribution_D_le`: `R + aΦ(R) ≤ 1 + aΦ(0)` for `R ≤ 1`.
* `distribution_dirac_*`: the point mass at `1` (the job of Chapter 1, which never changes).
* `distribution_twoPoint`: the two-point distribution `(1 − w)δ_a + wδ_1`, its integrals, `G` and
  `Φ` (used for the counterexamples of `Equilibrium`, `Shifts` and `Capital`).

Departure: the book's `∫_R^1` is read as the integral over `(R, 1]` and `G(R)` as `μ[0, R]`, so a
job exactly at `R` (where `J(R) = 0` and the firm is indifferent) is destroyed; for a distribution
without an atom at `R` the two readings coincide.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, p. 38 (support `0 ≤ x ≤ 1`): if `μ(1, ∞) = 0` then `s ≤ 1` almost surely. -/
theorem distribution_ae_le_one {μ : Measure ℝ} (h1 : μ (Set.Ioi 1) = 0) : ∀ᵐ s ∂μ, s ≤ 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with s hs
  simpa using hs

/-- Pissarides, p. 38: `G(R) + μ(R, 1] = 1` (the probabilities of destruction and continuation
after a shock add up to one). -/
theorem distribution_G_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) :
    jd_G μ R + μ.real (Set.Ioi R) = 1 := by
  have := jd_one_sub_G μ R
  linarith

/-- Pissarides, (2.15), p. 44: with support in `[0, 1]` the option value vanishes at the top,
`∫_R^1 (s − R) dG(s) = 0` for `R ≥ 1`. -/
theorem distribution_Phi_eq_zero {μ : Measure ℝ} (h1 : μ (Set.Ioi 1) = 0) {R : ℝ}
    (hR : 1 ≤ R) : jd_Phi μ R = 0 := by
  unfold jd_Phi
  refine integral_eq_zero_of_ae ?_
  filter_upwards [distribution_ae_le_one h1] with s hs
  simp only [Pi.zero_apply]
  exact max_eq_right (by linarith)

/-- Pissarides, p. 38: with support in `[0, 1]`, for `R ≤ 0` the option value is
`∫ (s − R) dG(s) = x̄ − R`. -/
theorem distribution_Phi_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable (fun s => s) μ) {R : ℝ} (hR : R ≤ 0) :
    jd_Phi μ R = (∫ s, s ∂μ) - R := by
  unfold jd_Phi
  have hae : (fun s => max (s - R) 0) =ᵐ[μ] fun s => s - R := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with s hs
    simp only [Set.mem_Iio, not_lt] at hs
    exact max_eq_left (by linarith)
  rw [integral_congr_ae hae, integral_sub hint (integrable_const R)]
  simp

/-- Pissarides, p. 38: with support in `[0, 1]`, `G(R) = 0` for `R < 0`. -/
theorem distribution_G_of_neg {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) {R : ℝ} (hR : R < 0) :
    jd_G μ R = 0 := by
  unfold jd_G
  have h : μ (Set.Iic R) = 0 := measure_mono_null (Set.Iic_subset_Iio.mpr hR) h0
  rw [measureReal_def, h, ENNReal.toReal_zero]

/-- Pissarides, p. 38: with support in `[0, 1]`, `G(R) = 1` for `R ≥ 1`. -/
theorem distribution_G_of_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) {R : ℝ} (hR : 1 ≤ R) : jd_G μ R = 1 := by
  have e := jd_one_sub_G μ R
  have h : μ (Set.Ioi R) = 0 := measure_mono_null (Set.Ioi_subset_Ioi hR) h1
  rw [measureReal_def, h, ENNReal.toReal_zero] at e
  linarith

/-- Pissarides, (2.29), p. 52: `1 − x̄ = ∫_0^1 (1 − s) dG(s)`, where `x̄ = ∫ s dG(s)` is the mean
of the productivity distribution. -/
theorem eq_2_29 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ) :
    1 - ∫ s, s ∂μ = ∫ s, (1 - s) ∂μ := by
  rw [integral_sub (integrable_const 1) hint]
  simp

/-- Pissarides, (2.27)–(2.28), p. 52 ("collecting terms"): `∫_R^1 (1 − s) dG(s) =
(1 − R)(1 − G(R)) − ∫_R^1 (s − R) dG(s)`. -/
theorem distribution_int_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (R : ℝ) :
    ∫ s in Set.Ioi R, (1 - s) ∂μ = (1 - R) * (1 - jd_G μ R) - jd_Phi μ R := by
  rw [jd_Phi_eq_setIntegral, jd_one_sub_G]
  have e : (fun s : ℝ => 1 - s) = fun s => (1 - R) - (s - R) := by funext s; ring
  have hg : IntegrableOn (fun s : ℝ => s - R) (Set.Ioi R) μ :=
    (hint.sub (integrable_const R)).integrableOn
  rw [e, integral_sub (integrable_const _) hg, setIntegral_const, smul_eq_mul, mul_comm]

/-- Pissarides, (2.38), p. 55: with support in `[0, 1]`, `∫_R^1 (s − R) dG(s) ≤ (1 − R)(1 − G(R))`
(the integrand `s − R` is at most `1 − R` on `(R, 1]`). -/
theorem distribution_Phi_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) (R : ℝ) : jd_Phi μ R ≤ (1 - R) * (1 - jd_G μ R) := by
  have h := distribution_int_one_sub hint R
  have hnn : 0 ≤ ∫ s in Set.Ioi R, (1 - s) ∂μ := by
    refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [distribution_ae_le_one h1] with s hs
    simp only [Pi.zero_apply]
    linarith
  linarith

/-- Pissarides, (2.28)–(2.29), p. 52: "which is unambiguously positive because
`1 − x̄ = ∫_0^1 (1 − s) dG(s)`": for `r > 0`, `λ ≥ 0` and a nondegenerate distribution (`x̄ < 1`),
`1 − x̄ − (λ/(r + λ))∫_R^1 (1 − s) dG(s) > 0`. -/
theorem distribution_eq_2_28_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {r lam R : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hx : ∫ s, s ∂μ < 1) :
    0 < 1 - (∫ s, s ∂μ) - lam / (r + lam) * ∫ s in Set.Ioi R, (1 - s) ∂μ := by
  have hi : Integrable (fun s : ℝ => 1 - s) μ := (integrable_const 1).sub hint
  have hsplit := integral_add_compl (measurableSet_Ioi (a := R)) hi
  rw [Set.compl_Ioi] at hsplit
  have h29 := eq_2_29 hint
  have hle : ∀ᵐ s ∂μ, 0 ≤ 1 - s := by
    filter_upwards [distribution_ae_le_one h1] with s hs
    linarith
  have hA : 0 ≤ ∫ s in Set.Iic R, (1 - s) ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (by simpa using hle))
  have hB : 0 ≤ ∫ s in Set.Ioi R, (1 - s) ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (by simpa using hle))
  set A := ∫ s in Set.Iic R, (1 - s) ∂μ
  set B := ∫ s in Set.Ioi R, (1 - s) ∂μ
  have hrl : 0 < r + lam := by linarith
  have hk : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
  have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
  have hAB : 0 < A + B := by linarith
  have : (1 - lam / (r + lam)) * (A + B) ≤ A + (1 - lam / (r + lam)) * B := by nlinarith
  have : 0 < (1 - lam / (r + lam)) * (A + B) := mul_pos (by linarith) hAB
  linarith

/-- Pissarides, (2.15), p. 44 (the job destruction curve): for `0 ≤ a < 1` and `R₁ ≤ R₂`,
`(R₂ + aΦ(R₂)) − (R₁ + aΦ(R₁)) ≥ (1 − a)(R₂ − R₁)` (Miao's `jd_Phi_sub_le`). -/
theorem distribution_D_gap {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a R₁ R₂ : ℝ} (ha0 : 0 ≤ a) (h : R₁ ≤ R₂) :
    (1 - a) * (R₂ - R₁) ≤ (R₂ + a * jd_Phi μ R₂) - (R₁ + a * jd_Phi μ R₁) := by
  have := jd_Phi_sub_le hint h
  nlinarith

/-- Pissarides, (2.15), p. 44: for `0 ≤ a < 1`, `R ↦ R + aΦ(R)` is strictly increasing. -/
theorem distribution_D_strictMono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    StrictMono (fun R => R + a * jd_Phi μ R) := by
  intro R₁ R₂ h
  have := distribution_D_gap hint ha0 h.le
  have : 0 < (1 - a) * (R₂ - R₁) := mul_pos (by linarith) (by linarith)
  simp only
  linarith

/-- Pissarides, (2.15), p. 44 (a bound used for existence): for `0 ≤ a ≤ 1` and `R ≤ 1`,
`R + aΦ(R) ≤ 1 + aΦ(0)`. -/
theorem distribution_D_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a R : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hR : R ≤ 1) :
    R + a * jd_Phi μ R ≤ 1 + a * jd_Phi μ 0 := by
  rcases le_total 0 R with h | h
  · have := jd_Phi_antitone hint h
    nlinarith
  · have := jd_Phi_sub_le hint h
    have : (1 - a) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    nlinarith

/-- Pissarides, p. 38 (the job of Chapter 1): for the point mass at `1`,
`Φ(R) = max(1 − R, 0)`. -/
theorem distribution_dirac_Phi (R : ℝ) : jd_Phi (Measure.dirac (1 : ℝ)) R = max (1 - R) 0 := by
  simp [jd_Phi]

/-- Pissarides, p. 38: for the point mass at `1`, `G(R) = 0` for `R < 1`. -/
theorem distribution_dirac_G {R : ℝ} (hR : R < 1) : jd_G (Measure.dirac (1 : ℝ)) R = 0 := by
  have : (1 : ℝ) ∉ Set.Iic R := by simp [hR]
  simp [jd_G, Measure.real, Measure.dirac_apply' _ measurableSet_Iic, this]

/-- Pissarides, p. 38: the point mass at `1` is supported in `[0, 1]`, has mean `1`, and has no
atom at any `R ≠ 1`. -/
theorem distribution_dirac_facts :
    Measure.dirac (1 : ℝ) (Set.Iio 0) = 0 ∧ Measure.dirac (1 : ℝ) (Set.Ioi 1) = 0 ∧
      Integrable (fun s : ℝ => s) (Measure.dirac (1 : ℝ)) ∧ ∫ s, s ∂Measure.dirac (1 : ℝ) = 1 ∧
      ∀ R : ℝ, R ≠ 1 → Measure.dirac (1 : ℝ) {R} = 0 := by
  refine ⟨?_, ?_, integrable_dirac enorm_lt_top, by simp, fun R hR => ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Iio]; simp
  · rw [Measure.dirac_apply' _ measurableSet_Ioi]; simp
  · rw [Measure.dirac_apply' _ (measurableSet_singleton R)]
    simp [Ne.symm hR]

/-- The two-point distribution `(1 − w)δ_a + wδ_1` (a job is redrawn at `a` with probability
`1 − w` and at the top productivity `1` with probability `w`). -/
noncomputable def distribution_twoPoint (a w : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - w) • Measure.dirac a + ENNReal.ofReal w • Measure.dirac 1

/-- For `0 ≤ w ≤ 1` the two-point distribution is a probability measure. -/
theorem distribution_twoPoint_isProb {a w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsProbabilityMeasure (distribution_twoPoint a w) := by
  constructor
  simp only [distribution_twoPoint, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hw0]
  simp

/-- Integrals against the two-point distribution: `∫ f d((1 − w)δ_a + wδ_1) =
(1 − w)f(a) + wf(1)`. -/
theorem distribution_twoPoint_integral {a w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂distribution_twoPoint a w = (1 - w) * f a + w * f 1 := by
  unfold distribution_twoPoint
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hw0, smul_eq_mul,
    smul_eq_mul]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Set integrals against the two-point distribution. -/
theorem distribution_twoPoint_setIntegral {a w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂distribution_twoPoint a w = (1 - w) * s.indicator f a + w * s.indicator f 1 := by
  rw [← integral_indicator hs, distribution_twoPoint_integral hw0 hw1]

/-- The two-point distribution `(1 − w)δ_a + wδ_1` with `0 ≤ a < 1`: it is supported in
`[0, 1]`, has mean `(1 − w)a + w`, and for `a ≤ R < 1` it has `G(R) = 1 − w`,
`μ(R, 1] = w`, `Φ(R) = w(1 − R)`, `∫_R^1 s dG(s) = w`, and no atom at `R` if `a < R`. -/
theorem distribution_twoPoint_facts {a w R : ℝ} (ha0 : 0 ≤ a) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (haR : a ≤ R) (hR1 : R < 1) :
    distribution_twoPoint a w (Set.Iio 0) = 0 ∧ distribution_twoPoint a w (Set.Ioi 1) = 0 ∧
      Integrable (fun s : ℝ => s) (distribution_twoPoint a w) ∧
      ∫ s, s ∂distribution_twoPoint a w = (1 - w) * a + w ∧
      jd_G (distribution_twoPoint a w) R = 1 - w ∧
      (distribution_twoPoint a w).real (Set.Ioi R) = w ∧
      jd_Phi (distribution_twoPoint a w) R = w * (1 - R) ∧
      ∫ s in Set.Ioi R, s ∂distribution_twoPoint a w = w ∧
      (a < R → distribution_twoPoint a w {R} = 0) := by
  have hP := distribution_twoPoint_isProb (a := a) hw0 hw1
  have hreal : ∀ s : Set ℝ, MeasurableSet s →
      (distribution_twoPoint a w).real s = (1 - w) * s.indicator 1 a + w * s.indicator 1 1 :=
    fun s hs => by
      rw [← integral_indicator_one hs, distribution_twoPoint_integral hw0 hw1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [distribution_twoPoint, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iio, Set.indicator, Set.mem_Iio]
    simp [not_lt.mpr ha0]
  · simp only [distribution_twoPoint, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Ioi, Set.indicator, Set.mem_Ioi]
    have ha1 : ¬ (1 : ℝ) < a := by linarith
    simp [ha1]
  · unfold distribution_twoPoint
    exact ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
  · rw [distribution_twoPoint_integral hw0 hw1]; ring
  · rw [jd_G, hreal _ measurableSet_Iic]
    simp [Set.indicator, haR, not_le.mpr hR1]
  · rw [hreal _ measurableSet_Ioi]
    simp [Set.indicator, not_lt.mpr haR, hR1]
  · rw [jd_Phi, distribution_twoPoint_integral hw0 hw1]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [distribution_twoPoint_setIntegral hw0 hw1 measurableSet_Ioi]
    simp [Set.indicator, not_lt.mpr haR, hR1]
  · intro haR'
    simp only [distribution_twoPoint, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton R), Set.indicator, Set.mem_singleton_iff]
    simp [haR'.ne, hR1.ne']

end Pissarides.JobDestruction
