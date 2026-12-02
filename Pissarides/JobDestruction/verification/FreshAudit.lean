import SearchAndMatching.JDDistribution
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import PISLaborMarket.Matching
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PISLaborMarket.Capital
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.2: asset values, the sharing rule, wages and the reservation productivity

Pissarides, §2.1–2.2, pp. 39–44. A job with idiosyncratic productivity `x` produces `px`; shocks
arrive at rate `λ` and redraw `x` from `G`; jobs continue on `(R, 1]`. The steady-state value
equations are

* (2.4) `rJ(x) = px − w(x) + λ∫_R^1 J(s)dG(s) − λJ(x)`,
* (2.5) `rW(x) = w(x) + λ∫_R^1 W(s)dG(s) + λG(R)U − λW(x)`,
* (2.6) `W(x) − U = β[J(x) + W(x) − V − U]`, (2.7) `rV = −pc + q(θ)[J(1) − V]`.

They are the stationary forms of the continuous-time asset (Bellman) equations and are taken as
hypotheses, as in the book. The output of a job is written `Y x` in the general lemmas
(`values_*_gen`); the book has `Y x = px`, and §§2.3–2.4 use `p(x + h)`, `p((1 + h)x − hx̄)` and
`px[f(k) − (r + δ)k]`.

* `values_J_affine`: from (2.4)–(2.6), `(r + λ)(J(x) − J(y)) = (1 − β)(Y(x) − Y(y))`, so `J` is
  affine and increasing (`J′ = (1 − β)p/(r + λ) ≥ 0`, p. 41); `eq_2_1`: the reservation property
  (2.1), `J(x) ≥ 0 ↔ x ≥ R`, and `J` is continuous.
* `eq_2_8`, `eq_2_9`, `eq_2_10`: free entry `J(1) = pc/q(θ)`, `rU = z + βpcθ/(1 − β)`, and the
  wage `w(x) = (1 − β)z + βp(x + cθ)`.
* `values_private_efficiency`, `values_W_lt_U`, `values_W_R_eq_U`: `J(x) ≥ 0 ↔ W(x) ≥ U`, so all
  separations are privately efficient; `W(x) < U` for `x < R` and `W(R) = U` (p. 42).
* `eq_2_11`, `eq_2_12`, `eq_2_13`, `eq_2_14`, `eq_2_15`: substituting the wage gives (2.11), the
  affine form (2.12), the option-value form (2.13), the job creation condition (2.14) and the job
  destruction condition (2.15).
* `values_solution_exists`: conversely, if `(R, θ)` satisfies (2.15) the value system (2.4)–(2.6),
  (2.9) has the solution `J(x) = (1 − β)p(x − R)/(r + λ)` with the wage (2.10), so the
  hypotheses above are satisfiable.

Correction (p. 42): the book writes "at all productivities `x < R`, `W(R) < U`"; the true statement
is `W(x) < U` (`values_W_lt_U`), and `W(R) < U` is false since `W(R) = U` (`values_W_R_eq_U`).
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (2.6), p. 41: with `V = 0` and `β < 1` the sharing rule
`W − U = β[J + W − V − U]` is `(1 − β)(W − U) = βJ`, i.e. `W − U = βJ/(1 − β)`. -/
theorem eq_2_6 {β J W U : ℝ} (hβ1 : β < 1) :
    (W - U = β * (J + W - 0 - U) ↔ (1 - β) * (W - U) = β * J) ∧
      (W - U = β * (J + W - 0 - U) ↔ W - U = β / (1 - β) * J) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff h1]; linarith
  · rw [div_mul_eq_mul_div, eq_div_iff h1] at h; linarith

/-- Pissarides, p. 41: "Since `U` and `V` are both independent of `x`, it follows immediately from
(2.4), (2.5), and (2.6) that `J′(x) ≥ 0`": for output `Y`, `(r + λ)(J(x) − J(y)) =
(1 − β)(Y(x) − Y(y))`. -/
theorem values_J_affine {μ : Measure ℝ} {J W w Y : ℝ → ℝ} {r lam β R U V : ℝ}
    (h4 : ∀ x, r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : ∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U -
      lam * W x)
    (h6 : ∀ x, W x - U = β * (J x + W x - V - U)) (x y : ℝ) :
    (r + lam) * (J x - J y) = (1 - β) * (Y x - Y y) := by
  have e4x := h4 x
  have e4y := h4 y
  have e5x := h5 x
  have e5y := h5 y
  have e6x := h6 x
  have e6y := h6 y
  linear_combination (1 - β) * e4x - (1 - β) * e4y + (1 - β) * e5x - (1 - β) * e5y -
    (r + lam) * e6x + (r + lam) * e6y

/-- Pissarides, (2.1), p. 39: with output `px`, `p > 0`, `β < 1` and `r + λ > 0`, the value
equations (2.4)–(2.6) make `J` continuous and strictly increasing, so the job destruction rule
satisfies the reservation property: with `J(R) = 0`, `J(x) ≥ 0` iff `x ≥ R` (and `J(x) < 0` iff
`x < R`). -/
theorem eq_2_1 {μ : Measure ℝ} {J W w : ℝ → ℝ} {r lam β p R U V : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam)
    (h4 : ∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : ∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U -
      lam * W x)
    (h6 : ∀ x, W x - U = β * (J x + W x - V - U)) (hJR : J R = 0) :
    (∀ x, J x = (1 - β) * p / (r + lam) * (x - R)) ∧ StrictMono J ∧ Continuous J ∧
      ∀ x, (0 ≤ J x ↔ R ≤ x) ∧ (J x < 0 ↔ x < R) := by
  have hk : 0 < (1 - β) * p / (r + lam) := div_pos (mul_pos (by linarith) hp) hrl
  have hJ : ∀ x, J x = (1 - β) * p / (r + lam) * (x - R) := fun x => by
    have h := values_J_affine (Y := fun x => p * x) h4 h5 h6 x R
    rw [hJR] at h
    field_simp
    linarith
  have hfun : J = fun x => (1 - β) * p / (r + lam) * (x - R) := funext hJ
  refine ⟨hJ, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro x y hxy
    rw [hJ, hJ]
    exact mul_lt_mul_of_pos_left (by linarith) hk
  · rw [hfun]; fun_prop
  · rw [hJ]
    constructor
    · intro h; by_contra hc; have hc' := not_le.mp hc; nlinarith
    · intro h; exact mul_nonneg hk.le (by linarith)
  · rw [hJ]
    constructor
    · intro h; by_contra hc; have hc' := not_lt.mp hc; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hk (by linarith)

/-- Pissarides, (2.7)–(2.8), p. 41: with `V = 0` the vacancy equation `rV = −pc + q(θ)[J(1) − V]`
holds iff `J(1) = pc/q(θ)`. -/
theorem eq_2_8 {r p c qθ J₁ : ℝ} (hq : qθ ≠ 0) :
    r * 0 = -(p * c) + qθ * (J₁ - 0) ↔ J₁ = p * c / qθ := by
  rw [eq_div_iff hq]
  constructor <;> intro h <;> linarith

/-- Pissarides, (2.9), p. 42: `rU = z + θq(θ)[W(1) − U]`, the sharing rule (2.6) at `x = 1`
(with `V = 0`) and free entry (2.8) give `rU = z + βpcθ/(1 − β)`. -/
theorem eq_2_9 {r β p c z θ qθ U J₁ W₁ : ℝ} (hβ1 : β < 1) (hq : qθ ≠ 0)
    (hU : r * U = z + θ * qθ * (W₁ - U)) (h6 : W₁ - U = β * (J₁ + W₁ - 0 - U))
    (h8 : J₁ = p * c / qθ) : r * U = z + β / (1 - β) * p * c * θ := by
  rw [hU, ((eq_2_6 hβ1).2.1 h6), h8]
  field_simp

/-- The steady-state integral of the worker's value: if `(1 − β)(W(s) − U) = βJ(s)` for all `s`
(the sharing rule with `V = 0`) then `(1 − β)∫_R^1 W dG = (1 − β)Uμ(R, 1] + β∫_R^1 J dG`. -/
theorem values_int_W {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W : ℝ → ℝ} {β R U : ℝ}
    (hJ : IntegrableOn J (Set.Ioi R) μ) (h6 : ∀ s, (1 - β) * (W s - U) = β * J s) :
    (1 - β) * ∫ s in Set.Ioi R, W s ∂μ =
      (1 - β) * U * μ.real (Set.Ioi R) + β * ∫ s in Set.Ioi R, J s ∂μ := by
  rw [← integral_const_mul]
  have e : (fun s => (1 - β) * W s) = fun s => (1 - β) * U + β * J s := by
    funext s; linear_combination h6 s
  rw [e, integral_add (integrable_const _) (hJ.const_mul β), setIntegral_const,
    integral_const_mul, smul_eq_mul]
  ring

/-- Pissarides, (2.10), p. 42, for a general output `Y`: multiplying (2.4) by `β` and (2.5) by
`1 − β`, subtracting, and using (2.6) with `V = 0` and (2.9) gives
`w(x) = (1 − β)z + β(Y(x) + pcθ)`. -/
theorem values_wage_gen {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w Y : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h4 : r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * (Y x + p * c * θ) := by
  have h6' : ∀ s, (1 - β) * (W s - U) = β * J s := fun s => (eq_2_6 hβ1).1.1 (h6 s)
  have hI := values_int_W hJ h6'
  have hG := distribution_G_add μ R
  have h1 : (1 - β) ≠ 0 := by linarith
  have h9' : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by
    rw [h9]; field_simp
  linear_combination β * h4 - (1 - β) * h5 + (r + lam) * h6' x - lam * hI -
    lam * (1 - β) * U * hG + h9'

/-- Pissarides, (2.10), p. 42: "Multiplying the asset equation for the firm, (2.4), by `β` and the
one for the worker, (2.5), by `1 − β`, then subtracting one from the other and making use of the
sharing rule (2.6), the zero-profit condition `V = 0`, and equation (2.9), gives
`w(x) = (1 − β)z + βp(x + cθ)`." -/
theorem eq_2_10 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z θ R U x : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h4 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * p * (x + c * θ) := by
  rw [values_wage_gen (Y := fun x => p * x) hβ1 hJ h4 h5 h6 h9]
  ring

/-- Pissarides, p. 42: "by the nature of the sharing rule (2.6), the firm and worker agree about
the jobs that should be destroyed": with `V = 0` and `0 < β < 1`, `J ≥ 0 ↔ W ≥ U`,
`J = 0 ↔ W = U` and `J < 0 ↔ W < U`. -/
theorem values_private_efficiency {β J W U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h6 : W - U = β * (J + W - 0 - U)) :
    (0 ≤ J ↔ U ≤ W) ∧ (J = 0 ↔ W = U) ∧ (J < 0 ↔ W < U) := by
  have h := (eq_2_6 hβ1).1.1 h6
  have h1 : 0 < 1 - β := by linarith
  refine ⟨⟨fun hJ => ?_, fun hW => ?_⟩, ⟨fun hJ => ?_, fun hW => ?_⟩, ⟨fun hJ => ?_, fun hW => ?_⟩⟩
  · nlinarith
  · nlinarith
  · rw [hJ, mul_zero] at h
    have := (mul_eq_zero.mp h).resolve_left h1.ne'
    linarith
  · rw [hW, sub_self, mul_zero] at h
    exact ((mul_eq_zero.mp h.symm).resolve_left hβ0.ne')
  · nlinarith
  · nlinarith

/-- Pissarides, p. 42 (corrected): "at all productivities `x < R`, `W(x) < U`" and `W(R) = U`: if
`J` is strictly increasing with `J(R) = 0` and the sharing rule holds with `V = 0`, the worker
wants to quit exactly where the firm wants to close. -/
theorem values_W_lt_U {J W : ℝ → ℝ} {β R U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hJ : StrictMono J) (hJR : J R = 0) (h6 : ∀ x, W x - U = β * (J x + W x - 0 - U)) :
    W R = U ∧ (∀ x, x < R → W x < U) ∧ ∀ x, R ≤ x → U ≤ W x := by
  refine ⟨(values_private_efficiency hβ0 hβ1 (h6 R)).2.1.mp hJR, fun x hx => ?_, fun x hx => ?_⟩
  · have := hJ hx
    rw [hJR] at this
    exact (values_private_efficiency hβ0 hβ1 (h6 x)).2.2.mp this
  · have := hJ.monotone hx
    rw [hJR] at this
    exact (values_private_efficiency hβ0 hβ1 (h6 x)).1.mp this

/-- Pissarides, p. 42 (the misprint "at all productivities `x < R`, `W(R) < U`"): `W(R) < U` is
false; at the reservation productivity the worker is indifferent, `W(R) = U`. -/
theorem values_W_R_eq_U {β J W U : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hJR : J = 0)
    (h6 : W - U = β * (J + W - 0 - U)) : ¬ W < U :=
  fun h => absurd ((values_private_efficiency hβ0 hβ1 h6).2.1.mp hJR) h.ne

/-- Pissarides, (2.11), p. 43, for a general output `Y`: substituting the wage into (2.4) gives
`(r + λ)J(x) = (1 − β)(Y(x) − z) − βpcθ + λ∫_R^1 J dG`. -/
theorem values_eq_2_11_gen {μ : Measure ℝ} {J w Y : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (h4 : r * J x = Y x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h10 : w x = (1 - β) * z + β * (Y x + p * c * θ)) :
    (r + lam) * J x = (1 - β) * (Y x - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ := by
  rw [h10] at h4
  linarith

/-- Pissarides, (2.11), p. 43: "Substitution of the wage equation into (2.4) gives
`(r + λ)J(x) = (1 − β)(px − z) − βpcθ + λ∫_R^1 J(s)dG(s)`." -/
theorem eq_2_11 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (h4 : r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h10 : w x = (1 - β) * z + β * p * (x + c * θ)) :
    (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ :=
  values_eq_2_11_gen (Y := fun x => p * x) h4 (by rw [h10]; ring)

/-- Pissarides, (2.12), p. 43, for a general output `Y`: subtracting (2.11) at `x = R`, where
`J(R) = 0`, gives `(r + λ)J(x) = (1 − β)(Y(x) − Y(R))`. -/
theorem values_eq_2_12_gen {μ : Measure ℝ} {J Y : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (hx : (r + lam) * J x = (1 - β) * (Y x - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hR : (r + lam) * J R = (1 - β) * (Y R - z) - β * p * c * θ + lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hJR : J R = 0) : (r + lam) * J x = (1 - β) * (Y x - Y R) := by
  rw [hJR, mul_zero] at hR
  linarith

/-- Pissarides, (2.12), p. 43: "Evaluating now (2.11) at `x = R` and subtracting the resulting
equation from (2.11) after noting that `J(R) = 0` ... `(r + λ)J(x) = (1 − β)p(x − R)`." -/
theorem eq_2_12 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R x : ℝ}
    (hx : (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hR : (r + lam) * J R = (1 - β) * (p * R - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (hJR : J R = 0) : (r + lam) * J x = (1 - β) * p * (x - R) := by
  rw [values_eq_2_12_gen (Y := fun x => p * x) hx hR hJR]
  ring

/-- Pissarides, (2.13), p. 43 (the integral step): if `(r + λ)J(s) = (1 − β)A(s − R)` for all `s`
(with `r + λ ≠ 0`) then `∫_R^1 J(s)dG(s) = (1 − β)A/(r + λ) · ∫_R^1 (s − R)dG(s)`. -/
theorem values_int_J {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β A R : ℝ} (hrl : r + lam ≠ 0)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * A * (s - R)) :
    ∫ s in Set.Ioi R, J s ∂μ = (1 - β) * A / (r + lam) * jd_Phi μ R := by
  have e : J = fun s => (1 - β) * A / (r + lam) * (s - R) := by
    funext s
    rw [div_mul_eq_mul_div, eq_div_iff hrl]
    linarith [h12 s]
  rw [e, integral_const_mul, jd_Phi_eq_setIntegral]

/-- Pissarides, (2.13), p. 43: "Substitution now of `J(x)` from (2.12) into the integral
expression of (2.11), gives `(r + λ)J(x) = (1 − β)(px − z) − βpcθ +
(λ(1 − β)p/(r + λ))∫_R^1 (s − R)dG(s)`." -/
theorem eq_2_13 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R x : ℝ} (hrl : r + lam ≠ 0)
    (h11 : (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R)) :
    (r + lam) * J x = (1 - β) * (p * x - z) - β * p * c * θ +
      lam * (1 - β) * p / (r + lam) * jd_Phi μ R := by
  rw [h11, values_int_J hrl h12]
  ring

/-- Pissarides, (2.14), p. 43: (2.12) at `x = 1` and free entry (2.8) give the job creation
condition `(1 − β)(1 − R)/(r + λ) = c/q(θ)`. -/
theorem eq_2_14 {J₁ r lam β p c R qθ : ℝ} (hp : p ≠ 0) (hrl : r + lam ≠ 0) (hq : qθ ≠ 0)
    (h12 : (r + lam) * J₁ = (1 - β) * p * (1 - R)) (h8 : J₁ = p * c / qθ) :
    (1 - β) * (1 - R) / (r + lam) = c / qθ := by
  rw [h8] at h12
  field_simp
  field_simp at h12
  linear_combination -h12

/-- Pissarides, (2.15), p. 44: (2.13) at `x = R` with `J(R) = 0` gives the job destruction
condition `R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`. -/
theorem eq_2_15 {μ : Measure ℝ} {r lam β p c z θ R : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hrl : r + lam ≠ 0)
    (h13 : (r + lam) * 0 = (1 - β) * (p * R - z) - β * p * c * θ +
      lam * (1 - β) * p / (r + lam) * jd_Phi μ R) :
    R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      ((1 - β) * (p * R - z) - β * p * c * θ + lam * (1 - β) * p / (r + lam) * jd_Phi μ R) /
        ((1 - β) * p) := by
    field_simp
  rw [e, ← h13, mul_zero, zero_div]

/-- Pissarides, pp. 41–44 (the four equations "uniquely solve" the steady state): if `(R, θ)`
satisfies the job destruction condition (2.15), `r > 0`, `r + λ > 0`, `β < 1` and `p ≠ 0`, then
`J(x) = (1 − β)p(x − R)/(r + λ)`, `w(x)` from (2.10), `rU = z + βpcθ/(1 − β)` and `W` from the
sharing rule solve the value equations (2.4)–(2.6) with `V = 0` and `J(R) = 0`. -/
theorem values_solution_exists {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z θ R : ℝ} (hr : 0 < r)
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hp : p ≠ 0)
    (h15 : R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0) :
    ∃ J W w : ℝ → ℝ, ∃ U : ℝ,
      (∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x) ∧
      (∀ x, r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x) ∧
      (∀ x, W x - U = β * (J x + W x - 0 - U)) ∧ r * U = z + β / (1 - β) * p * c * θ ∧
      J R = 0 ∧ (∀ x, w x = (1 - β) * z + β * p * (x + c * θ)) ∧
      IntegrableOn J (Set.Ioi R) μ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  set k : ℝ := (1 - β) * p / (r + lam) with hk
  set U : ℝ := (z + β / (1 - β) * p * c * θ) / r with hU
  set J : ℝ → ℝ := fun x => k * (x - R) with hJ
  set w : ℝ → ℝ := fun x => (1 - β) * z + β * p * (x + c * θ) with hw
  set W : ℝ → ℝ := fun x => U + β / (1 - β) * J x with hW
  have hJint : Integrable J μ := (hint.sub (integrable_const R)).const_mul k
  have hIJ : ∫ s in Set.Ioi R, J s ∂μ = k * jd_Phi μ R := by
    rw [hJ, integral_const_mul, jd_Phi_eq_setIntegral]
  have hIW : ∫ s in Set.Ioi R, W s ∂μ =
      U * μ.real (Set.Ioi R) + β / (1 - β) * (k * jd_Phi μ R) := by
    rw [hW, integral_add (integrable_const _) (hJint.integrableOn.const_mul _), setIntegral_const,
      integral_const_mul, hIJ, smul_eq_mul, mul_comm]
  have hG := distribution_G_add μ R
  have hrU : r * U = z + β / (1 - β) * p * c * θ := by rw [hU]; field_simp
  -- the job destruction condition, cleared of denominators
  have hJD : (1 - β) * p * R = (1 - β) * z + β * p * c * θ - lam * k * jd_Phi μ R := by
    have e : (1 - β) * p * (R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R) =
        (1 - β) * p * R - ((1 - β) * z + β * p * c * θ - lam * k * jd_Phi μ R) := by
      rw [hk]; field_simp; ring
    rw [h15, mul_zero] at e
    linarith
  have h4 : ∀ x, r * J x = p * x - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x := by
    intro x
    rw [hIJ]
    have hkr : (r + lam) * k = (1 - β) * p := by rw [hk]; field_simp
    simp only [hJ, hw]
    linear_combination (x - R) * hkr - hJD
  refine ⟨J, W, w, U, h4, fun x => ?_, fun x => ?_, hrU, by simp [hJ], fun x => rfl,
    hJint.integrableOn⟩
  · rw [hIW]
    have e4 := h4 x
    rw [hIJ] at e4
    simp only [hW]
    have hwa : (1 + β / (1 - β)) * w x = z + β / (1 - β) * p * c * θ + β / (1 - β) * p * x := by
      simp only [hw]; field_simp; ring
    linear_combination hrU + (β / (1 - β)) * e4 - hwa - lam * U * hG
  · simp only [hW]
    field_simp
    ring

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.1: job flows, the unemployment equation and the Beveridge curve

Pissarides, §2.1, pp. 39–40, and §2.3, pp. 46–48. Jobs are hit by shocks at rate `λ` and
destroyed when the new productivity is below `R`, so the job destruction flow is
`λG(R)(1 − u)`; the job creation flow is `θq(θ)u`.

* `eq_2_2_solution`, `eq_2_2_unique`, `eq_2_2_converges`: with `R` and `θ` constant the
  unemployment equation `u̇ = λG(R)(1 − u) − θq(θ)u` (2.2) is a linear ODE with solutions
  `u(t) = u* + (u(0) − u*)e^{−(λG(R) + θq(θ))t}`, which converge to `u*` (Chapter 1's
  `eq_1_3_*` with separation rate `λG(R)`, through AKMM `ContinuousTime`).
* `eq_2_3`: the steady state of (2.2) is the Beveridge curve `u = λG(R)/(λG(R) + θq(θ))`, in
  `(0, 1)`.
* `flows_rates`: the job destruction rate (destruction over employment) is `λG(R)`, the job
  creation rate is `θq(θ)u/(1 − u)`, and they are equal exactly in the steady state (p. 47);
  `flows_rate_G_mono`: the job destruction rate rises with `R` and `λ`.
* `flows_job_duration`: a job is destroyed at Poisson rate `λG(R)`, so its expected life is
  `1/(λG(R))`, shorter at higher `R` (p. 43, the slope of the job creation curve).
* `flows_beveridge_effects`, `flows_beveridge_downward`: on the Beveridge curve `u` falls with the
  job-finding rate and rises with the job destruction rate; with endogenous `R(θ)` the curve slopes
  down in `θ` exactly when `λG(R(θ))/(θq(θ))` falls, the book's assumption that "the direct
  effect of `θ` through the matching function dominates" (p. 47), made explicit as a hypothesis.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (2.2), p. 40: with `R` and `θ` constant and `λG(R) + θq(θ) ≠ 0`,
`u(t) = u* + (u₀ − u*)e^{−(λG(R)+θq(θ))t}`, `u* = λG(R)/(λG(R) + θq(θ))`, solves
`u̇ = λG(R)(1 − u) − θq(θ)u`. -/
theorem eq_2_2_solution (lam GR f u₀ t : ℝ) (hs : lam * GR + f ≠ 0) :
    HasDerivAt (fun s => lam * GR / (lam * GR + f) +
        (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * s))
      (lam * GR * (1 - (lam * GR / (lam * GR + f) +
        (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t))) -
        f * (lam * GR / (lam * GR + f) +
          (u₀ - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t))) t :=
  Pissarides.LaborMarket.eq_1_3_solution (lam * GR) f u₀ t hs

/-- Pissarides, (2.2), p. 40: every solution of `u̇ = λG(R)(1 − u) − θq(θ)u` on `[0, ∞)` (with
`R`, `θ` constant) is `u(t) = u* + (u(0) − u*)e^{−(λG(R)+θq(θ))t}`. -/
theorem eq_2_2_unique {lam GR f : ℝ} {u : ℝ → ℝ} (hs : lam * GR + f ≠ 0)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) {t : ℝ} (ht : 0 ≤ t) :
    u t = lam * GR / (lam * GR + f) +
      (u 0 - lam * GR / (lam * GR + f)) * Real.exp (-(lam * GR + f) * t) :=
  Pissarides.LaborMarket.eq_1_3_unique hs hu ht

/-- Pissarides, (2.2)–(2.3), p. 40: for `λG(R) > 0` and `θq(θ) > 0` every solution of (2.2)
converges to the steady state `λG(R)/(λG(R) + θq(θ))`, monotonically in distance. -/
theorem eq_2_2_converges {lam GR f : ℝ} {u : ℝ → ℝ} (hlG : 0 < lam * GR) (hf : 0 < f)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * GR * (1 - u t) - f * u t) t) :
    Tendsto u atTop (𝓝 (lam * GR / (lam * GR + f))) ∧
      AntitoneOn (fun t => |u t - lam * GR / (lam * GR + f)|) (Set.Ici 0) :=
  Pissarides.LaborMarket.eq_1_3_converges hlG hf hu

/-- Pissarides, (2.3), p. 40: the steady state of (2.2), `λG(R)(1 − u) = θq(θ)u`, holds iff
`u = λG(R)/(λG(R) + θq(θ))` (the Beveridge curve), and this lies in `(0, 1)`. -/
theorem eq_2_3 {lam GR f u : ℝ} (hlG : 0 < lam * GR) (hf : 0 < f) :
    (lam * GR * (1 - u) = f * u ↔ u = lam * GR / (lam * GR + f)) ∧
      0 < lam * GR / (lam * GR + f) ∧ lam * GR / (lam * GR + f) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hlG hf

/-- Pissarides, p. 47: "The empirical job destruction rate, defined as the ratio of total job
destruction to employment, is `λG(R)`, and the job creation rate is ... `θq(θ)u/(1 − u)`.
... in steady state the two rates are equal": for `u < 1` the rates are equal iff
`λG(R)(1 − u) = θq(θ)u`. -/
theorem flows_rates {lam GR f u : ℝ} (hu1 : u < 1) :
    lam * GR * (1 - u) / (1 - u) = lam * GR ∧
      (f * u / (1 - u) = lam * GR ↔ lam * GR * (1 - u) = f * u) := by
  have h1 : (1 - u) ≠ 0 := by linarith
  refine ⟨by field_simp, ?_⟩
  rw [div_eq_iff h1]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Pissarides, pp. 39 and 48: "R is a sufficient statistic for the behavior of the job
destruction rate": `λG(R)` is nondecreasing in `R` and in `λ`, and does not depend on `u`. -/
theorem flows_rate_G_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam lam' R R' : ℝ}
    (hlam : 0 ≤ lam) (hll : lam ≤ lam') (hRR : R ≤ R') :
    lam * jd_G μ R ≤ lam' * jd_G μ R' := by
  have h1 := jd_G_mono μ hRR
  have h2 := (jd_G_mem μ R).1
  nlinarith

/-- Pissarides, p. 43: "in any short interval of time `δt` the job is destroyed with probability
`λG(R)δt`": the life of a job is exponential with rate `λG(R)`, so its expected length is
`1/(λG(R))`, which is shorter at a higher reservation productivity (AKMM
`poisson_expected_duration`). -/
theorem flows_job_duration (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' : ℝ}
    (hlam : 0 < lam) (hG : 0 < jd_G μ R) (hRR : R ≤ R') :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(lam * jd_G μ R) * t) * (lam * jd_G μ R) =
        1 / (lam * jd_G μ R) ∧
      1 / (lam * jd_G μ R') ≤ 1 / (lam * jd_G μ R) := by
  have hs : 0 < lam * jd_G μ R := mul_pos hlam hG
  refine ⟨(AKMM.ContinuousTime.poisson_expected_duration hs).1, ?_⟩
  exact one_div_le_one_div_of_le hs (mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam.le)

/-- Pissarides, p. 47: on the Beveridge curve (2.3) "higher `θ` ... imply more job matchings and
... more job destruction. The former implies a negative slope but the latter a positive one":
`u = d/(d + f)` is strictly decreasing in the job-finding rate `f` and strictly increasing in the
job destruction rate `d` (for `d, f > 0`). -/
theorem flows_beveridge_effects {d d' f f' : ℝ} (hd : 0 < d) (hf : 0 < f) :
    (f < f' → d / (d + f') < d / (d + f)) ∧ (d < d' → d / (d + f) < d' / (d' + f)) := by
  refine ⟨fun h => div_lt_div_of_pos_left hd (by linarith) (by linarith), fun h => ?_⟩
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, p. 47 ("We assume that the direct effect of `θ` through the matching function
dominates the indirect effect through the reservation productivity"): with `R = R(θ)` the
Beveridge curve `u(θ) = λG(R(θ))/(λG(R(θ)) + θq(θ))` is lower at `θ₂` than at `θ₁` iff the ratio
of the job destruction rate to the job-finding rate, `λG(R(θ))/(θq(θ))`, is lower; so the curve
slopes down exactly when that ratio falls with `θ`. -/
theorem flows_beveridge_downward {d₁ d₂ f₁ f₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hf₁ : 0 < f₁)
    (hf₂ : 0 < f₂) : d₂ / (d₂ + f₂) < d₁ / (d₁ + f₁) ↔ d₂ / f₂ < d₁ / f₁ := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith), div_lt_div_iff₀ hf₂ hf₁]
  constructor <;> intro h <;> nlinarith

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.2: the steady-state equilibrium `(R, θ)`

Pissarides, §2.2, pp. 43–46. The reduced-form block is the job creation condition (2.14),
`(1 − β)(1 − R)/(r + λ) = c/q(θ)` (`equilibrium_JC`), and the job destruction condition (2.15),
`R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0` (`equilibrium_JD`).

* `equilibrium_JC_slope`, `equilibrium_JD_slope`: in `(θ, R)` space the job creation curve slopes
  down and the job destruction curve slopes up (Figure 2.1).
* `equilibrium_unique`, `equilibrium_exists`, `equilibrium_existsUnique`: "Figure 2.1 shows that
  the equilibrium `θ` and `R` are unique" (p. 46); existence under explicit boundary conditions:
  `q` positive and continuous with `q(θ) → ∞` as `θ → 0⁺`, `r > 0`, `0 < β < 1`, `z < p`.
  `equilibrium_R_lt_one`, `equilibrium_R_pos`: every equilibrium has `R < 1`, and `R > 0` when
  `z/p ≥ (λ/(r + λ))x̄`. `equilibrium_cd`: Cobb–Douglas matching satisfies all hypotheses.
* `equilibrium_labourHoarding`: `pR = rU − pλΦ(R)/(r + λ) ≤ rU`, strictly when jobs above `R`
  have positive probability (p. 44); `equilibrium_optionValue`: the option value rises with `λ` and
  falls with `r` (p. 45).
* At given `θ`, `R` rises with `z`, `β` and `r` and falls with `λ` and `p`
  (`equilibrium_R_z`, `equilibrium_R_beta`, `equilibrium_R_r`, `equilibrium_R_lam`,
  `equilibrium_R_p`); at given `R`, `θ` falls with `β`, `r + λ` and mismatch, and does not depend
  on `p` (`equilibrium_JC_beta`, `equilibrium_JC_discount`, `equilibrium_JC_mismatch`,
  `equilibrium_JC_p`) (pp. 43–45).
* `eq_2_17`, `eq_2_18`, `eq_2_19`, `equilibrium_eq_2_19_p_free`: with `z = ρE[w | x ≥ R]` the job
  destruction condition becomes (2.19), which does not involve `p` (pp. 45–46);
  `equilibrium_eq_2_18_rho`: `z` rises with the replacement rate.
* `equilibrium_eq_2_19_slope`: the (2.19) curve slopes up when `ρβ/(1 − ρ(1 − β))` times the
  growth of `E(x | x > R)` is below `(r/(r + λ))` times the growth of `R`;
  `equilibrium_eq_2_19_slope_false`: in general it does not (a counterexample).

Departures: existence is not in the book (it reads uniqueness off Figure 2.1); its boundary
conditions are made explicit. The book's claim that "the positive slope of the job destruction
curve ... is not affected by these substitutions" (p. 46) is false in general; see `docs`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (2.14), p. 43: the job creation condition `(1 − β)(1 − R)/(r + λ) = c/q(θ)`. -/
def equilibrium_JC (q : ℝ → ℝ) (r lam β c R θ : ℝ) : Prop :=
  (1 - β) * (1 - R) / (r + lam) = c / q θ

/-- Pissarides, (2.15), p. 44: the job destruction condition
`R − z/p − βcθ/(1 − β) + (λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`. -/
def equilibrium_JD (μ : Measure ℝ) (r lam β p c z R θ : ℝ) : Prop :=
  R - z / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R = 0

/-- Pissarides, (2.15), p. 44: the job destruction condition in the form
`R + (λ/(r + λ))Φ(R) = z/p + βcθ/(1 − β)`. -/
theorem equilibrium_JD_iff {μ : Measure ℝ} {r lam β p c z R θ : ℝ} :
    equilibrium_JD μ r lam β p c z R θ ↔
      R + lam / (r + lam) * jd_Phi μ R = z / p + β * c / (1 - β) * θ := by
  unfold equilibrium_JD
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 43 (Figure 2.1, "drawn ... as a downward-sloping curve"): along the job
creation curve, `R₁ < R₂` iff `θ₂ < θ₁` (for `q` positive and strictly decreasing, `β < 1`,
`r + λ > 0`, `c > 0`). -/
theorem equilibrium_JC_slope {q : ℝ → ℝ} {r lam β c R₁ R₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (h₂ : equilibrium_JC q r lam β c R₂ θ₂) : R₁ < R₂ ↔ θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have e : ∀ R, (1 - β) * (1 - R) / (r + lam) = (1 - β) / (r + lam) * (1 - R) := fun R => by
    ring
  rw [e] at h₁ h₂
  constructor
  · intro h
    have : c / q θ₂ < c / q θ₁ := by
      rw [← h₁, ← h₂]; exact mul_lt_mul_of_pos_left (by linarith) hn
    have hqq : q θ₁ < q θ₂ := (div_lt_div_iff_of_pos_left hc hq₂ hq₁).mp this
    by_contra hc'
    rcases (not_lt.mp hc').lt_or_eq with h' | h'
    · exact absurd (hanti hθ₁ hθ₂ h') (not_lt.mpr hqq.le)
    · rw [h'] at hqq; exact lt_irrefl _ hqq
  · intro h
    have hqq : q θ₁ < q θ₂ := hanti hθ₂ hθ₁ h
    have : c / q θ₂ < c / q θ₁ := div_lt_div_of_pos_left hc hq₁ hqq
    rw [← h₁, ← h₂] at this
    have := lt_of_mul_lt_mul_left this hn.le
    linarith

/-- Pissarides, p. 44 (Figure 2.1, the job destruction curve "slopes up because at higher `θ`,
the worker's outside opportunities are better"): along the job destruction curve, `R₁ < R₂` iff
`θ₁ < θ₂` (for `r > 0`, `λ ≥ 0`, `0 < β < 1`, `c > 0`). -/
theorem equilibrium_JD_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (h₁ : equilibrium_JD μ r lam β p c z R₁ θ₁) (h₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    R₁ < R₂ ↔ θ₁ < θ₂ := by
  rw [equilibrium_JD_iff] at h₁ h₂
  have hrl : 0 < r + lam := by linarith
  have hD := distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hk : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  have hD' : R₁ < R₂ ↔ R₁ + lam / (r + lam) * jd_Phi μ R₁ < R₂ + lam / (r + lam) * jd_Phi μ R₂ :=
    hD.lt_iff_lt.symm
  rw [hD', h₁, h₂]
  constructor
  · intro h; exact lt_of_mul_lt_mul_left (by linarith) hk.le
  · intro h; nlinarith

/-- Pissarides, p. 46: "Figure 2.1 shows that the equilibrium `θ` and `R` are unique": two
solutions `(R, θ)` of (2.14)–(2.15) with `θ > 0` coincide. -/
theorem equilibrium_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p c z R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    R₁ = R₂ ∧ θ₁ = θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hC := fun (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (Ra Rb : ℝ)
    (h1 : equilibrium_JC q r lam β c Ra a) (h2 : equilibrium_JC q r lam β c Rb b) =>
    equilibrium_JC_slope hrl hβ1 hc hq hanti ha hb h1 h2
  have hD := fun (a b Ra Rb : ℝ) (h1 : equilibrium_JD μ r lam β p c z Ra a)
    (h2 : equilibrium_JD μ r lam β p c z Rb b) =>
    equilibrium_JD_slope hint hr hlam hβ0 hβ1 hc h1 h2
  have hR : R₁ = R₂ := by
    rcases lt_trichotomy R₁ R₂ with h | h | h
    · have a1 := (hC θ₁ θ₂ hθ₁ hθ₂ R₁ R₂ hC₁ hC₂).mp h
      have a2 := (hD θ₁ θ₂ R₁ R₂ hD₁ hD₂).mp h
      linarith
    · exact h
    · have a1 := (hC θ₂ θ₁ hθ₂ hθ₁ R₂ R₁ hC₂ hC₁).mp h
      have a2 := (hD θ₂ θ₁ R₂ R₁ hD₂ hD₁).mp h
      linarith
  refine ⟨hR, ?_⟩
  rcases lt_trichotomy θ₁ θ₂ with h | h | h
  · have := (hD θ₁ θ₂ R₁ R₂ hD₁ hD₂).mpr h; rw [hR] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := (hD θ₂ θ₁ R₂ R₁ hD₂ hD₁).mpr h; rw [hR] at this; exact absurd this (lt_irrefl _)

/-- Pissarides, (2.14), p. 43: every solution of the job creation condition with `q(θ) > 0`,
`c > 0`, `β < 1` and `r + λ > 0` has `R < 1`. -/
theorem equilibrium_R_lt_one {q : ℝ → ℝ} {r lam β c R θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hc : 0 < c) (hqθ : 0 < q θ) (h : equilibrium_JC q r lam β c R θ) : R < 1 := by
  unfold equilibrium_JC at h
  have : 0 < (1 - β) * (1 - R) / (r + lam) := by rw [h]; exact div_pos hc hqθ
  have h2 : 0 < (1 - β) * (1 - R) := by
    by_contra hc'
    have : (1 - β) * (1 - R) / (r + lam) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (not_lt.mp hc') hrl.le
    linarith
  by_contra hc'
  have : (1 - β) * (1 - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- Pissarides, p. 44 (the reservation productivity is interior): with support in `[0, 1]`, if
`z/p ≥ (λ/(r + λ))x̄` then every solution of (2.15) with `θ > 0` has `R > 0`. -/
theorem equilibrium_R_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0)
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hθ : 0 < θ)
    (hz : lam / (r + lam) * ∫ s, s ∂μ ≤ z / p) (h : equilibrium_JD μ r lam β p c z R θ) :
    0 < R := by
  rw [equilibrium_JD_iff] at h
  by_contra hR
  have hR' := not_lt.mp hR
  have hrl : 0 < r + lam := by linarith
  have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
  have hk1 : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
  rw [distribution_Phi_of_nonpos h0 hint hR'] at h
  have hk : 0 < β * c / (1 - β) * θ := mul_pos (div_pos (mul_pos hβ0 hc) (by linarith)) hθ
  nlinarith

/-- Pissarides, p. 46 (existence, which the book takes from Figure 2.1): with support in `[0, 1]`,
`r > 0`, `λ ≥ 0`, `0 < β < 1`, `c, p > 0`, `z < p`, and `q` positive and continuous on `θ > 0`
with `q(θ) → ∞` as `θ → 0⁺`, the system (2.14)–(2.15) has a solution with `θ > 0` and `R < 1`. -/
theorem equilibrium_exists {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hcont : ContinuousOn q (Set.Ioi 0))
    (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃ R θ : ℝ, 0 < θ ∧ R < 1 ∧ equilibrium_JC q r lam β c R θ ∧
      equilibrium_JD μ r lam β p c z R θ := by
  have hrl : 0 < r + lam := by linarith
  set a : ℝ := lam / (r + lam) with ha
  have ha0 : 0 ≤ a := div_nonneg hlam hrl.le
  have ha1 : a < 1 := (div_lt_one hrl).mpr (by linarith)
  set k : ℝ := β * c / (1 - β) with hk
  have hk0 : 0 < k := div_pos (mul_pos hβ0 hc) (by linarith)
  set n : ℝ := (r + lam) * c / (1 - β) with hn
  have hn0 : 0 < n := div_pos (mul_pos hrl hc) (by linarith)
  set Rjc : ℝ → ℝ := fun θ => 1 - n / q θ with hRjc
  set D : ℝ → ℝ := fun R => R + a * jd_Phi μ R with hD
  set F : ℝ → ℝ := fun θ => D (Rjc θ) - z / p - k * θ with hF
  have hDc : Continuous D := continuous_id.add (continuous_const.mul (jd_Phi_continuous hint))
  have hJC : ∀ θ > 0, equilibrium_JC q r lam β c (Rjc θ) θ := fun θ hθ => by
    have := hq θ hθ
    have h1' : (1 - β) ≠ 0 := by linarith
    unfold equilibrium_JC
    simp only [hRjc, hn]
    field_simp
    ring
  have hRlt : ∀ θ > 0, Rjc θ < 1 := fun θ hθ => by
    have := div_pos hn0 (hq θ hθ)
    simp only [hRjc]; linarith
  have hFle : ∀ θ > 0, F θ ≤ 1 + a * jd_Phi μ 0 - z / p - k * θ := fun θ hθ => by
    have := distribution_D_le hint ha0 ha1.le (hRlt θ hθ).le
    simp only [hF, hD]; linarith
  -- `F(θ) → 1 − z/p > 0` as `θ → 0⁺`
  have hRlim : Tendsto Rjc (𝓝[>] 0) (𝓝 1) := by
    have h := (hinada.inv_tendsto_atTop.const_mul n).const_sub 1
    simp only [mul_zero, sub_zero] at h
    refine h.congr' (Eventually.of_forall fun θ => ?_)
    simp only [hRjc, Pi.inv_apply, div_eq_mul_inv]
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 (1 - z / p)) := by
    have h1' : Tendsto (fun θ => D (Rjc θ)) (𝓝[>] 0) (𝓝 (D 1)) :=
      (hDc.tendsto 1).comp hRlim
    have hD1 : D 1 = 1 := by simp [hD, distribution_Phi_eq_zero h1 le_rfl]
    rw [hD1] at h1'
    have h2' : Tendsto (fun θ : ℝ => k * θ) (𝓝[>] 0) (𝓝 (k * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := (h1'.sub_const (z / p)).sub h2'
    simp only [mul_zero, sub_zero] at h3
    exact h3
  obtain ⟨θl, hFl, hθl⟩ :=
    ((hFlim.eventually (lt_mem_nhds (show (0 : ℝ) < 1 - z / p by linarith))).and
      self_mem_nhdsWithin).exists
  have hθl : 0 < θl := hθl
  set θh : ℝ := max θl ((1 + a * jd_Phi μ 0 - z / p) / k) + 1 with hθh
  have hlh : θl < θh := by have := le_max_left θl ((1 + a * jd_Phi μ 0 - z / p) / k); linarith
  have hθh0 : 0 < θh := by linarith
  have hFh : F θh < 0 := by
    have h1' : (1 + a * jd_Phi μ 0 - z / p) / k < θh := by
      have := le_max_right θl ((1 + a * jd_Phi μ 0 - z / p) / k); linarith
    rw [div_lt_iff₀ hk0] at h1'
    have := hFle θh hθh0
    linarith
  have hsub : Set.Icc θl θh ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hθl hx.1
  have hFc : ContinuousOn F (Set.Icc θl θh) := by
    have hRc : ContinuousOn Rjc (Set.Icc θl θh) :=
      continuousOn_const.sub (continuousOn_const.div (hcont.mono hsub)
        fun x hx => (hq x (hsub hx)).ne')
    exact ((hDc.comp_continuousOn hRc).sub continuousOn_const).sub
      (continuous_const.mul continuous_id).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (F θh) (F θl) := ⟨hFh.le, hFl.le⟩
  obtain ⟨θ, hθI, hθ⟩ := intermediate_value_Icc' hlh.le hFc hmem
  have hθ0 : 0 < θ := hsub hθI
  refine ⟨Rjc θ, θ, hθ0, hRlt θ hθ0, hJC θ hθ0, ?_⟩
  rw [equilibrium_JD_iff]
  simp only [hF, hD] at hθ
  rw [← ha, ← hk]
  linarith

/-- Pissarides, pp. 42–46 ("The two equations will form a self-contained block that will give a
unique solution for `R` and `θ`"): under the hypotheses of `equilibrium_exists` and `q` strictly
decreasing, there is exactly one `(R, θ)` with `θ > 0` solving (2.14)–(2.15); it has `R < 1`. -/
theorem equilibrium_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hzp : z / p < 1)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ equilibrium_JC q r lam β c x.1 x.2 ∧
      equilibrium_JD μ r lam β p c z x.1 x.2 := by
  obtain ⟨R, θ, hθ, -, hC, hD⟩ :=
    equilibrium_exists h1 hint hr hlam hβ0 hβ1 hc hzp hq hcont hinada
  refine ⟨(R, θ), ⟨hθ, hC, hD⟩, ?_⟩
  rintro ⟨R', θ'⟩ ⟨hθ', hC', hD'⟩
  obtain ⟨e1, e2⟩ := equilibrium_unique hint hr hlam hβ0 hβ1 hc hq hanti hθ' hθ hC' hD' hC hD
  simp only at e1 e2
  rw [e1, e2]

/-- Pissarides, pp. 6–7 and 43–46: Cobb–Douglas matching `m = Au^αv^{1−α}` (so
`q(θ) = Aθ^{−α}`) satisfies the hypotheses of `equilibrium_existsUnique`, for every productivity
distribution supported in `[0, 1]` (for example the point mass at `1`). -/
theorem equilibrium_cd {A α : ℝ} (hA : 0 < A) (hα0 : 0 < α) (hα1 : α < 1) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ)
    {r lam β p c z : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hzp : z / p < 1) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ equilibrium_JC (dm_q (dm_cdMatching A α hA hα0 hα1)) r lam β c x.1 x.2 ∧
      equilibrium_JD μ r lam β p c z x.1 x.2 :=
  equilibrium_existsUnique h1 hint hr hlam hβ0 hβ1 hc hzp (fun _ hθ => dm_q_pos _ hθ)
    (dm_q_strictAntiOn _) (dm_q_continuousOn _) (Pissarides.LaborMarket.matching_cd hA hα0 hα1).2

/-- Pissarides, p. 44 ("By equation (2.9), the reservation productivity is less than the
reservation wage of unemployed workers, `rU`"): with `rU = z + βpcθ/(1 − β)` and (2.15),
`pR = rU − pλΦ(R)/(r + λ)`, so `pR ≤ rU`, strictly iff `μ(R, 1] > 0` (labour hoarding: the
option value of an occupied job is positive). -/
theorem equilibrium_labourHoarding {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ U : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hrl : 0 < r + lam) (h9 : r * U = z + β / (1 - β) * p * c * θ)
    (h : equilibrium_JD μ r lam β p c z R θ) :
    p * R = r * U - p * (lam / (r + lam)) * jd_Phi μ R ∧ p * R ≤ r * U ∧
      (p * R < r * U ↔ 0 < μ.real (Set.Ioi R)) := by
  rw [equilibrium_JD_iff] at h
  have e : p * R = r * U - p * (lam / (r + lam)) * jd_Phi μ R := by
    rw [h9]
    have : p * (R + lam / (r + lam) * jd_Phi μ R) = p * (z / p + β * c / (1 - β) * θ) := by
      rw [h]
    field_simp at this ⊢
    linarith
  have hk : 0 < p * (lam / (r + lam)) := mul_pos hp (div_pos hlam hrl)
  have hP := jd_Phi_nonneg μ R
  refine ⟨e, by nlinarith, ⟨fun hlt => ?_, fun hpos => ?_⟩⟩
  · have : 0 < jd_Phi μ R := by
      by_contra hc
      have : jd_Phi μ R = 0 := le_antisymm (not_lt.mp hc) hP
      rw [this, mul_zero, sub_zero] at e
      linarith
    exact (jd_Phi_pos_iff_real hint R).mp this
  · have := (jd_Phi_pos_iff_real hint R).mpr hpos
    nlinarith

/-- Pissarides, p. 45: "if productivities change more frequently (higher `λ`), the option value
of keeping a worker is higher. The option value is also higher if the discount rate is lower":
`(λ/(r + λ))Φ(R)` is increasing in `λ` and decreasing in `r` (for `r > 0`, `λ ≥ 0`). -/
theorem equilibrium_optionValue {μ : Measure ℝ} {r r' lam lam' R : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) :
    (lam ≤ lam' → lam / (r + lam) * jd_Phi μ R ≤ lam' / (r + lam') * jd_Phi μ R) ∧
      (r ≤ r' → lam / (r' + lam) * jd_Phi μ R ≤ lam / (r + lam) * jd_Phi μ R) := by
  have hP := jd_Phi_nonneg μ R
  refine ⟨fun h => mul_le_mul_of_nonneg_right ?_ hP, fun h => mul_le_mul_of_nonneg_right ?_ hP⟩
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · exact div_le_div_of_nonneg_left hlam (by linarith) (by linarith)

/-- The comparison principle behind the statics of (2.15) at given `θ`: for `0 ≤ a < 1`,
`R₁ + aΦ(R₁) ≤ R₂ + aΦ(R₂)` iff `R₁ ≤ R₂`, and strictly. -/
theorem equilibrium_D_compare {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a R₁ R₂ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (R₁ + a * jd_Phi μ R₁ ≤ R₂ + a * jd_Phi μ R₂ ↔ R₁ ≤ R₂) ∧
      (R₁ + a * jd_Phi μ R₁ < R₂ + a * jd_Phi μ R₂ ↔ R₁ < R₂) :=
  ⟨(distribution_D_strictMono hint ha0 ha1).le_iff_le,
    (distribution_D_strictMono hint ha0 ha1).lt_iff_lt⟩

/-- Pissarides, p. 45: "at given `θ`, the reservation productivity is higher when unemployment
income is higher": `z₁ < z₂` gives `R₁ < R₂` (for `p > 0`, `r > 0`, `λ ≥ 0`). -/
theorem equilibrium_R_z {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z₁ z₂ R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p) (hz : z₁ < z₂) (h₁ : equilibrium_JD μ r lam β p c z₁ R₁ θ)
    (h₂ : equilibrium_JD μ r lam β p c z₂ R₂ θ) : R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have := div_lt_div_of_pos_right hz hp
  linarith

/-- Pissarides, p. 45: "the reservation productivity is lower when productivities in all jobs
increase by the same proportion, represented by an increase `p`": at given `θ`, `p₁ < p₂` gives
`R₂ < R₁` (for `z > 0`). -/
theorem equilibrium_R_p {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p₁ p₂ c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hp : 0 < p₁) (hpp : p₁ < p₂) (hz : 0 < z)
    (h₁ : equilibrium_JD μ r lam β p₁ c z R₁ θ) (h₂ : equilibrium_JD μ r lam β p₂ c z R₂ θ) :
    R₂ < R₁ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have := div_lt_div_of_pos_left hz hp hpp
  linarith

/-- Pissarides, p. 45: "the reservation productivity is higher ... when labor's share of profits,
`β`, is higher": at given `θ > 0`, `β₁ < β₂ < 1` gives `R₁ < R₂` (for `c > 0`). -/
theorem equilibrium_R_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β₁ β₂ p c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hββ : β₁ < β₂) (hβ1 : β₂ < 1) (hc : 0 < c) (hθ : 0 < θ)
    (h₁ : equilibrium_JD μ r lam β₁ p c z R₁ θ) (h₂ : equilibrium_JD μ r lam β₂ p c z R₂ θ) :
    R₁ < R₂ := by
  have hrl : 0 < r + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  refine ((equilibrium_D_compare hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))).2).mp ?_
  rw [h₁, h₂]
  have : β₁ * c / (1 - β₁) < β₂ * c / (1 - β₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  nlinarith

/-- Pissarides, p. 45: "The reservation productivity is also higher ... when the interest rate is
higher": at given `θ`, `r₁ < r₂` gives `R₁ ≤ R₂`, strictly when `λ > 0` and `Φ(R₁) > 0`. -/
theorem equilibrium_R_r {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r₁ r₂ lam β p c z R₁ R₂ θ : ℝ} (hr : 0 < r₁)
    (hrr : r₁ < r₂) (hlam : 0 ≤ lam) (h₁ : equilibrium_JD μ r₁ lam β p c z R₁ θ)
    (h₂ : equilibrium_JD μ r₂ lam β p c z R₂ θ) :
    R₁ ≤ R₂ ∧ (0 < lam → 0 < jd_Phi μ R₁ → R₁ < R₂) := by
  have hrl : 0 < r₂ + lam := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  have hc := equilibrium_D_compare (R₁ := R₁) (R₂ := R₂) hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hP := jd_Phi_nonneg μ R₁
  have hmono : lam / (r₂ + lam) ≤ lam / (r₁ + lam) :=
    div_le_div_of_nonneg_left hlam (by linarith) (by linarith)
  refine ⟨hc.1.mp (by nlinarith), fun hl hΦ => hc.2.mp ?_⟩
  have : lam / (r₂ + lam) < lam / (r₁ + lam) :=
    div_lt_div_of_pos_left hl (by linarith) (by linarith)
  nlinarith

/-- Pissarides, p. 45: "The reservation productivity is also higher when the rate of arrival of
idiosyncratic shocks is lower": at given `θ`, `λ₁ < λ₂` gives `R₂ ≤ R₁`, strictly when
`Φ(R₂) > 0`. -/
theorem equilibrium_R_lam {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam₁ lam₂ β p c z R₁ R₂ θ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam₁) (hll : lam₁ < lam₂) (h₁ : equilibrium_JD μ r lam₁ β p c z R₁ θ)
    (h₂ : equilibrium_JD μ r lam₂ β p c z R₂ θ) :
    R₂ ≤ R₁ ∧ (0 < jd_Phi μ R₂ → R₂ < R₁) := by
  have hrl : 0 < r + lam₁ := by linarith
  rw [equilibrium_JD_iff] at h₁ h₂
  have hc := equilibrium_D_compare (R₁ := R₂) (R₂ := R₁) hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith))
  have hP := jd_Phi_nonneg μ R₂
  have hlt : lam₁ / (r + lam₁) < lam₂ / (r + lam₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨hc.1.mp (by nlinarith), fun hΦ => hc.2.mp (by nlinarith)⟩

/-- Pissarides, pp. 43–44 (the shifts of the job creation curve at given `R`): with `q` positive
and strictly decreasing, `c > 0`, if `c/q(θ₁) < c/q(θ₂)` then `θ₁ < θ₂`. -/
theorem equilibrium_theta_of_cost {q : ℝ → ℝ} {c θ₁ θ₂ : ℝ} (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h : c / q θ₁ < c / q θ₂) : θ₁ < θ₂ := by
  have hqq : q θ₂ < q θ₁ := (div_lt_div_iff_of_pos_left hc (hq θ₁ hθ₁) (hq θ₂ hθ₂)).mp h
  by_contra hc'
  rcases (not_lt.mp hc').lt_or_eq with h' | h'
  · exact absurd (hanti hθ₂ hθ₁ h') (not_lt.mpr hqq.le)
  · rw [h'] at hqq; exact lt_irrefl _ hqq

/-- Pissarides, p. 43: "General productivity `p` does not enter this expression because both the
firm's expected revenues and costs are proportional to `p`": (2.14) is (2.8) with (2.12) at
`x = 1` for every `p ≠ 0`, `(1 − β)p(1 − R)/(r + λ) = pc/q(θ)` iff (2.14). -/
theorem equilibrium_JC_p {q : ℝ → ℝ} {r lam β p c R θ : ℝ} (hp : p ≠ 0) :
    (1 - β) * p * (1 - R) / (r + lam) = p * c / q θ ↔ equilibrium_JC q r lam β c R θ := by
  unfold equilibrium_JC
  constructor
  · intro h
    have e1 : (1 - β) * p * (1 - R) / (r + lam) = p * ((1 - β) * (1 - R) / (r + lam)) := by ring
    have e2 : p * c / q θ = p * (c / q θ) := by ring
    rw [e1, e2] at h
    exact mul_left_cancel₀ hp h
  · intro h
    have e1 : (1 - β) * p * (1 - R) / (r + lam) = p * ((1 - β) * (1 - R) / (r + lam)) := by ring
    rw [e1, h]; ring

/-- Pissarides, p. 43: "Higher `β` leads to less job creation": at given `R < 1`, `β₁ < β₂`
gives `θ₂ < θ₁` on the job creation curve. -/
theorem equilibrium_JC_beta {q : ℝ → ℝ} {r lam β₁ β₂ c R θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hββ : β₁ < β₂) (hR : R < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC q r lam β₁ c R θ₁) (h₂ : equilibrium_JC q r lam β₂ c R θ₂) :
    θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  refine equilibrium_theta_of_cost hc hq hanti hθ₂ hθ₁ ?_
  rw [← h₁, ← h₂]
  exact div_lt_div_of_pos_right (by nlinarith) hrl

/-- Pissarides, pp. 43–44: "Higher `r` or `λ` also decrease job creation because the future
returns from new jobs are discounted at higher rates": at given `R < 1`, a higher `r + λ` gives a
lower `θ` on the job creation curve. -/
theorem equilibrium_JC_discount {q : ℝ → ℝ} {r₁ r₂ lam₁ lam₂ β c R θ₁ θ₂ : ℝ}
    (hrl : 0 < r₁ + lam₁) (hrr : r₁ + lam₁ < r₂ + lam₂) (hβ1 : β < 1) (hR : R < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC q r₁ lam₁ β c R θ₁) (h₂ : equilibrium_JC q r₂ lam₂ β c R θ₂) :
    θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  refine equilibrium_theta_of_cost hc hq hanti hθ₂ hθ₁ ?_
  rw [← h₁, ← h₂]
  exact div_lt_div_of_pos_left (mul_pos (by linarith) (by linarith)) hrl hrr

/-- Pissarides, p. 44: "higher mismatch, in the sense of lower arrival rate of workers at given
tightness, also reduces job creation": with `q` replaced by `Aq` (matching efficiency `A`), at
given `R`, `A₂ < A₁` gives `θ₂ < θ₁`. -/
theorem equilibrium_JC_mismatch {q : ℝ → ℝ} {r lam β c R A₁ A₂ θ₁ θ₂ : ℝ}
    (hc : 0 < c) (hA : 0 < A₂) (hAA : A₂ < A₁)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_JC (fun θ => A₁ * q θ) r lam β c R θ₁)
    (h₂ : equilibrium_JC (fun θ => A₂ * q θ) r lam β c R θ₂) : θ₂ < θ₁ := by
  unfold equilibrium_JC at h₁ h₂
  have hq₁ := hq θ₁ hθ₁
  have hq₂ := hq θ₂ hθ₂
  have e : c / (A₁ * q θ₁) = c / (A₂ * q θ₂) := by rw [← h₁, ← h₂]
  rw [div_eq_div_iff (mul_pos (by linarith) hq₁).ne' (mul_pos hA hq₂).ne'] at e
  have hc' : A₂ * q θ₂ = A₁ * q θ₁ := mul_left_cancel₀ hc.ne' (by linarith)
  have : q θ₁ < q θ₂ := by nlinarith
  by_contra hc''
  rcases (not_lt.mp hc'').lt_or_eq with h' | h'
  · exact absurd (hanti hθ₁ hθ₂ h') (not_lt.mpr this.le)
  · rw [h'] at this; exact lt_irrefl _ this

/-- Pissarides, p. 45: the conditional mean `E(x | x ≥ R) = ∫_R^1 s dG(s) / (1 − G(R))`. -/
noncomputable def equilibrium_condMean (μ : Measure ℝ) (R : ℝ) : ℝ :=
  (∫ s in Set.Ioi R, s ∂μ) / μ.real (Set.Ioi R)

/-- Pissarides, (2.17), p. 45: "from (2.10), `E[w(x) | x ≥ R] = (1 − β)z + βp[E(x | x ≥ R) +
cθ]`" (when `μ(R, 1] > 0`). -/
theorem eq_2_17 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {w : ℝ → ℝ} {β p c z θ R : ℝ} (hm : 0 < μ.real (Set.Ioi R))
    (h10 : ∀ x, w x = (1 - β) * z + β * p * (x + c * θ)) :
    (∫ s in Set.Ioi R, w s ∂μ) / μ.real (Set.Ioi R) =
      (1 - β) * z + β * p * (equilibrium_condMean μ R + c * θ) := by
  have e : w = fun s => ((1 - β) * z + β * p * c * θ) + β * p * s := by
    funext s; rw [h10]; ring
  rw [e, integral_add (integrable_const _) (hint.integrableOn.const_mul _), setIntegral_const,
    integral_const_mul, equilibrium_condMean, smul_eq_mul]
  field_simp
  ring

/-- Pissarides, (2.16)–(2.18), pp. 45–46: if `z = ρE[w | x ≥ R]` and (2.17) holds, with
`1 − ρ(1 − β) ≠ 0`, then `z = ρβ/(1 − ρ(1 − β)) · p[E(x | x ≥ R) + cθ]`. -/
theorem eq_2_18 {β p c z θ ρ E Ew : ℝ} (hD : 1 - ρ * (1 - β) ≠ 0) (h16 : z = ρ * Ew)
    (h17 : Ew = (1 - β) * z + β * p * (E + c * θ)) :
    z = ρ * β / (1 - ρ * (1 - β)) * p * (E + c * θ) := by
  rw [h17] at h16
  field_simp
  linarith

/-- Pissarides, p. 46: "unemployment income is higher when the replacement rate ... [is] higher":
for `0 ≤ ρ₁ < ρ₂ ≤ 1` and `β > 0`, `ρβ/(1 − ρ(1 − β))` is strictly increasing in `ρ`, and it
is at most `1`. -/
theorem equilibrium_eq_2_18_rho {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β) (hρ0 : 0 ≤ ρ₁)
    (hρρ : ρ₁ < ρ₂) (hρ1 : ρ₂ ≤ 1) :
    ρ₁ * β / (1 - ρ₁ * (1 - β)) < ρ₂ * β / (1 - ρ₂ * (1 - β)) ∧
      ρ₂ * β / (1 - ρ₂ * (1 - β)) ≤ 1 := by
  have h1 : 0 < 1 - ρ₁ * (1 - β) := by nlinarith
  have h2 : 0 < 1 - ρ₂ * (1 - β) := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ h1 h2]; nlinarith
  · rw [div_le_one h2]; nlinarith

/-- Pissarides, (2.19), p. 46: "Substitution of `z` from (2.18) into (2.15) gives the new job
destruction condition `R − ρβE(x | x ≥ R)/(1 − ρ(1 − β)) − βcθ/((1 − β)(1 − ρ(1 − β))) +
(λ/(r + λ))∫_R^1 (s − R)dG(s) = 0`." -/
theorem eq_2_19 {μ : Measure ℝ} {r lam β p c θ ρ R : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (hD : 1 - ρ * (1 - β) ≠ 0) :
    equilibrium_JD μ r lam β p c
        (ρ * β / (1 - ρ * (1 - β)) * p * (equilibrium_condMean μ R + c * θ)) R θ ↔
      R - ρ * β / (1 - ρ * (1 - β)) * equilibrium_condMean μ R -
        β / (1 - β) * (c * θ / (1 - ρ * (1 - β))) + lam / (r + lam) * jd_Phi μ R = 0 := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold equilibrium_JD
  have e : R - ρ * β / (1 - ρ * (1 - β)) * p * (equilibrium_condMean μ R + c * θ) / p -
      β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      R - ρ * β / (1 - ρ * (1 - β)) * equilibrium_condMean μ R -
        β / (1 - β) * (c * θ / (1 - ρ * (1 - β))) + lam / (r + lam) * jd_Phi μ R := by
    field_simp
    ring
  rw [e]

/-- Pissarides, p. 46: "The reservation productivity is now independent of `p`": with
`z = ρE[w | x ≥ R]` (that is, `z` from (2.18)), `(R, θ)` satisfies the job destruction condition
at productivity `p₁` iff it does at `p₂` (and the job creation condition (2.14) does not involve
`p`). -/
theorem equilibrium_eq_2_19_p_free {μ : Measure ℝ} {r lam β p₁ p₂ c θ ρ R : ℝ} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (hβ1 : β < 1) (hD : 1 - ρ * (1 - β) ≠ 0) :
    equilibrium_JD μ r lam β p₁ c
        (ρ * β / (1 - ρ * (1 - β)) * p₁ * (equilibrium_condMean μ R + c * θ)) R θ ↔
      equilibrium_JD μ r lam β p₂ c
        (ρ * β / (1 - ρ * (1 - β)) * p₂ * (equilibrium_condMean μ R + c * θ)) R θ := by
  rw [eq_2_19 hp₁ hβ1 hD, eq_2_19 hp₂ hβ1 hD]

/-- Pissarides, p. 46 (corrected): the job destruction curve of (2.19) slopes up in `(θ, R)`
space provided `a·(E(x | x > R₂) − E(x | x > R₁)) < (r/(r + λ))(R₂ − R₁)` for `R₁ < R₂`, where
`a = ρβ/(1 − ρ(1 − β))`: then two points `(R₁, θ₁)`, `(R₂, θ₂)` of the curve with `R₁ < R₂` have
`θ₁ < θ₂`. -/
theorem equilibrium_eq_2_19_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam a b R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hb : 0 < b) (hR : R₁ < R₂)
    (hE : a * (equilibrium_condMean μ R₂ - equilibrium_condMean μ R₁) <
      r / (r + lam) * (R₂ - R₁))
    (h₁ : R₁ - a * equilibrium_condMean μ R₁ - b * θ₁ + lam / (r + lam) * jd_Phi μ R₁ = 0)
    (h₂ : R₂ - a * equilibrium_condMean μ R₂ - b * θ₂ + lam / (r + lam) * jd_Phi μ R₂ = 0) :
    θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hgap := distribution_D_gap hint (div_nonneg hlam hrl.le) hR.le (μ := μ)
  have e : 1 - lam / (r + lam) = r / (r + lam) := by field_simp; ring
  rw [e] at hgap
  have : b * θ₁ < b * θ₂ := by linarith
  exact lt_of_mul_lt_mul_left this hb.le

/-- Pissarides, p. 46 ("The positive slope of the job destruction curve in figure 2.1 is not
affected by these substitutions"), counterexample: with `G = ½δ_{1/2} + ½δ_1`, `β = 1/2`,
`ρ = 2/3`, `r = λ = 1` and `c = 1`, the points `(R, θ) = (2/5, 2/15)` and `(1/2, 1/12)` both
satisfy (2.19) (with `E(x | x > R)` the conditional mean), so the (2.19) curve has a decreasing
stretch. -/
theorem equilibrium_eq_2_19_slope_false :
    let μ := distribution_twoPoint (1 / 2) (1 / 2)
    let a : ℝ := (2 / 3) * (1 / 2) / (1 - (2 / 3) * (1 - 1 / 2))
    let b : ℝ := (1 / 2) / (1 - 1 / 2) * (1 / (1 - (2 / 3) * (1 - 1 / 2)))
    (2 / 5 : ℝ) - a * equilibrium_condMean μ (2 / 5) - b * (2 / 15) +
        1 / (1 + 1) * jd_Phi μ (2 / 5) = 0 ∧
      (1 / 2 : ℝ) - a * equilibrium_condMean μ (1 / 2) - b * (1 / 12) +
        1 / (1 + 1) * jd_Phi μ (1 / 2) = 0 ∧
      (2 / 5 : ℝ) < 1 / 2 ∧ (1 / 12 : ℝ) < 2 / 15 := by
  intro μ a b
  have hw0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hw1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hreal : ∀ R : ℝ, μ.real (Set.Ioi R) =
      (1 - 1 / 2) * (Set.Ioi R).indicator 1 (1 / 2) + 1 / 2 * (Set.Ioi R).indicator 1 1 :=
    fun R => by
      rw [← integral_indicator_one measurableSet_Ioi, distribution_twoPoint_integral hw0 hw1]
  have hE : ∀ R : ℝ, equilibrium_condMean μ R =
      ((1 - 1 / 2) * (Set.Ioi R).indicator (fun s => s) (1 / 2) +
        1 / 2 * (Set.Ioi R).indicator (fun s => s) 1) /
      ((1 - 1 / 2) * (Set.Ioi R).indicator 1 (1 / 2) + 1 / 2 * (Set.Ioi R).indicator 1 1) :=
    fun R => by
      rw [equilibrium_condMean, hreal, distribution_twoPoint_setIntegral hw0 hw1 measurableSet_Ioi]
  have hP : ∀ R : ℝ, jd_Phi μ R = (1 - 1 / 2) * max (1 / 2 - R) 0 + 1 / 2 * max (1 - R) 0 :=
    fun R => by rw [jd_Phi, distribution_twoPoint_integral hw0 hw1]
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [hE, hP]
    simp only [a, b, Set.indicator, Set.mem_Ioi]
    norm_num
  · rw [hE, hP]
    simp only [a, b, Set.indicator, Set.mem_Ioi]
    norm_num

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.3: productivity, unemployment income, additive shifts and mismatch

Pissarides, §2.3, pp. 46–50 and 55–56. These comparative statics are proved globally, by
comparing two equilibria (no differentiability is needed): when only the job destruction curve
moves, `R` and `θ` move in opposite directions; when only the job creation curve moves, they move
in the same direction.

* `statics_JD_shift`, `statics_JD_shift_gen`: a downward shift of the job destruction curve
  (with the job creation curve fixed) lowers `R` and raises `θ`.
* `statics_p`: higher `p` (with `z` fixed) lowers `R`, raises `θ`, lowers the job destruction
  rate `λG(R)`, raises the job creation rate at given `u`, and lowers steady-state unemployment
  (p. 48); `statics_z`: higher `z` has the opposite effects (p. 49).
* `eq_2_20`, `statics_additive`: with productivities `x + h` (2.20) the job creation condition is
  unchanged and the job destruction condition is (2.15) with `z/p − h`; a higher `h` has the
  effects of a higher `p` (p. 50).
* `statics_mismatch`: lower matching efficiency (`q ↦ Aq`, `A` lower) lowers `θ` and `R` and the
  job destruction rate (p. 55).
* `statics_rho`: with `z = ρE[w | x ≥ R]`, a higher replacement rate `ρ` raises `R` and lowers `θ`
  (p. 49), provided the left-hand side of (2.19) is nondecreasing in `R`;
  `statics_rho_instance`: this holds for the point mass at `1`.

Departure: the book's claim for `ρ` ("can easily be derived from the pair of equations (2.19) and
(2.14)") needs the monotonicity of (2.19) in `R`, which can fail
(`equilibrium_eq_2_19_slope_false`).
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, pp. 48–50 (the shift argument of Figure 2.1), in general form: let `(R₁, θ₁)` and
`(R₂, θ₂)` lie on the same job creation curve, with `θ > 0`, and on job destruction curves
`L₁(R₁) = k₁θ₁`, `L₂(R₂) = k₂θ₂`, where `L₂` is nondecreasing on `R < 1`, `L₂ ≤ L₁` at `R₁`, and
`k₁ ≤ k₂` with `0 < k₂` (`L₂`, `k₂` describe a curve shifted up). Then `R₁ < R₂` and
`θ₂ < θ₁`. -/
theorem statics_JD_shift_gen {q : ℝ → ℝ} {L₁ L₂ : ℝ → ℝ} {r lam β c k₁ k₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hR₁ : R₁ < 1)
    (hR₂ : R₂ < 1) (hL : MonotoneOn L₂ (Set.Iio 1)) (hL₁₂ : L₂ R₁ ≤ L₁ R₁) (hk : k₁ ≤ k₂)
    (hk₂ : 0 < k₂) (hshift : L₂ R₁ < L₁ R₁ ∨ k₁ < k₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : L₁ R₁ = k₁ * θ₁) (hD₂ : L₂ R₂ = k₂ * θ₂) : R₁ < R₂ ∧ θ₂ < θ₁ := by
  have hslope := equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₁ hθ₂ hC₁ hC₂
  have hR : R₁ < R₂ := by
    by_contra h
    have h' := not_lt.mp h
    have hθ : θ₁ ≤ θ₂ := by
      rcases h'.lt_or_eq with h'' | h''
      · exact (equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₂ hθ₁ hC₂ hC₁).mp h'' |>.le
      · subst h''
        by_contra hθ
        have := (equilibrium_JC_slope hrl hβ1 hc hq hanti hθ₁ hθ₂ hC₁ hC₂).mpr (not_le.mp hθ)
        exact lt_irrefl _ this
    have hm := hL hR₂ hR₁ h'
    rcases hshift with hs | hs
    · have : k₁ * θ₁ ≤ k₂ * θ₂ := mul_le_mul hk hθ (le_of_lt hθ₁) hk₂.le
      linarith
    · have : k₁ * θ₁ < k₂ * θ₂ := lt_of_lt_of_le (mul_lt_mul_of_pos_right hs hθ₁)
        (mul_le_mul_of_nonneg_left hθ hk₂.le)
      linarith
  exact ⟨hR, hslope.mp hR⟩

/-- Pissarides, pp. 48–50: if `(R₁, θ₁)` and `(R₂, θ₂)` both satisfy the job creation condition
(2.14) and `R + (λ/(r + λ))Φ(R) = aᵢ + βcθ/(1 − β)` with `a₂ < a₁` (the job destruction curve
shifted down), then `R₂ < R₁` and `θ₁ < θ₂`. -/
theorem statics_JD_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c a₁ a₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (ha : a₂ < a₁) (hC₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : R₁ + lam / (r + lam) * jd_Phi μ R₁ = a₁ + β * c / (1 - β) * θ₁)
    (hD₂ : R₂ + lam / (r + lam) * jd_Phi μ R₂ = a₂ + β * c / (1 - β) * θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ := by
  have hrl : 0 < r + lam := by linarith
  have hR₁ := equilibrium_R_lt_one hrl hβ1 hc (hq θ₁ hθ₁) hC₁
  have hR₂ := equilibrium_R_lt_one hrl hβ1 hc (hq θ₂ hθ₂) hC₂
  have hmono := (distribution_D_strictMono hint (div_nonneg hlam hrl.le)
    ((div_lt_one hrl).mpr (by linarith)) (μ := μ)).monotone
  have hk : 0 < β * c / (1 - β) := div_pos (mul_pos hβ0 hc) (by linarith)
  exact statics_JD_shift_gen (L₁ := fun R => R + lam / (r + lam) * jd_Phi μ R - a₂)
    (L₂ := fun R => R + lam / (r + lam) * jd_Phi μ R - a₁) (k₁ := β * c / (1 - β))
    (k₂ := β * c / (1 - β)) hrl hβ1 hc hq hanti hθ₂ hθ₁ hR₂ hR₁
    (fun x _ y _ h => by have := hmono h; beta_reduce at this ⊢; linarith)
    (by linarith) le_rfl hk (Or.inl (by linarith)) hC₂ hC₁ (by linarith) (by linarith)

/-- Pissarides, p. 48: "Higher general productivities, shown by higher `p`, shift the job
destruction curve ... down ... This increases market tightness and reduces the reservation
productivity. At given unemployment the job destruction rate decreases, and the job creation rate
increases. ... the steady-state effect ... is to reduce ... unemployment": for `0 < p₁ < p₂`,
`z > 0`, `R₂ < R₁`, `θ₁ < θ₂`, `λG(R₂) ≤ λG(R₁)`, the job creation rate at any `u ∈ (0, 1)` rises,
and steady-state unemployment falls (when `λG(R₁) > 0`). -/
theorem statics_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hz : 0 < z) (hp : 0 < p₁) (hpp : p₁ < p₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p₁ c z R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p₂ c z R₂ θ₂) :
    R₂ < R₁ ∧ θ₁ < θ₂ ∧ lam * jd_G μ R₂ ≤ lam * jd_G μ R₁ ∧
      (∀ u, 0 < u → u < 1 → θ₁ * q θ₁ * u / (1 - u) < θ₂ * q θ₂ * u / (1 - u)) ∧
      (0 < lam * jd_G μ R₁ → lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂) <
        lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁)) := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : z / p₂ < z / p₁ := div_lt_div_of_pos_left hz hp hpp
  obtain ⟨hR, hθ⟩ := statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₁ hθ₂ ha hC₁ hC₂ hD₁ hD₂
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam
  have hf := hmono hθ₁ hθ₂ hθ
  simp only at hf
  have hf₁ : 0 < θ₁ * q θ₁ := mul_pos hθ₁ (hq θ₁ hθ₁)
  refine ⟨hR, hθ, hG, fun u hu0 hu1 => ?_, fun hd => ?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hf hu0) (by linarith)
  · have hG₂ : 0 ≤ lam * jd_G μ R₂ := mul_nonneg hlam (jd_G_mem μ R₂).1
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Pissarides, p. 49: "changes in `z` have the same effect on equilibrium as changes in `p` but
with opposite sign. Thus higher nonmarket income ... reduces job creation at given unemployment,
and increases job destruction, leading to higher unemployment in the steady state": for
`z₁ < z₂`, `R₁ < R₂`, `θ₂ < θ₁`, the job destruction rate does not fall, and steady-state
unemployment rises (when `λG(R₂) > 0`). -/
theorem statics_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z₁ z₂ R₁ R₂ θ₁ θ₂ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hzz : z₁ < z₂)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hmono : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hD₁ : equilibrium_JD μ r lam β p c z₁ R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂) (hD₂ : equilibrium_JD μ r lam β p c z₂ R₂ θ₂) :
    R₁ < R₂ ∧ θ₂ < θ₁ ∧ lam * jd_G μ R₁ ≤ lam * jd_G μ R₂ ∧
      (0 < lam * jd_G μ R₂ → lam * jd_G μ R₁ / (lam * jd_G μ R₁ + θ₁ * q θ₁) <
        lam * jd_G μ R₂ / (lam * jd_G μ R₂ + θ₂ * q θ₂)) := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : z₁ / p < z₂ / p := div_lt_div_of_pos_right hzz hp
  obtain ⟨hR, hθ⟩ := statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₂ hθ₁ ha hC₂ hC₁ hD₂ hD₁
  have hG := mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam
  have hf := hmono hθ₂ hθ₁ hθ
  simp only at hf
  have hf₂ : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  refine ⟨hR, hθ, hG, fun hd => ?_⟩
  have hG₁ : 0 ≤ lam * jd_G μ R₁ := mul_nonneg hlam (jd_G_mem μ R₁).1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, (2.20), p. 50: "Reworking the job creation and job destruction conditions (2.14)
and (2.15) with `x + h` replacing `x` is straightforward": with output `p(x + h)`, (2.11) at `R`
with `J(R) = 0` and the affine form (2.12) for all `s` give the job destruction condition (2.15)
with `z` replaced by `z − ph`, i.e. `R + h − z/p − βcθ/(1 − β) + (λ/(r + λ))Φ(R) = 0`, while
(2.12) is unchanged, so the job creation condition (2.14) is unchanged. -/
theorem eq_2_20 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R h : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam)
    (h11 : (r + lam) * J R = (1 - β) * (p * (R + h) - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s = (1 - β) * (p * (s + h) - p * (R + h))) (hJR : J R = 0) :
    equilibrium_JD μ r lam β p c (z - p * h) R θ ∧
      ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) := by
  have h12' : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) := fun s => by rw [h12 s]; ring
  refine ⟨?_, h12'⟩
  rw [values_int_J hrl.ne' h12', hJR, mul_zero] at h11
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold equilibrium_JD
  have e : R - (z - p * h) / p - β * c / (1 - β) * θ + lam / (r + lam) * jd_Phi μ R =
      ((1 - β) * (p * (R + h) - z) - β * p * c * θ +
        lam * ((1 - β) * p / (r + lam) * jd_Phi μ R)) / ((1 - β) * p) := by
    field_simp
    ring
  rw [e, ← h11, zero_div]

/-- Pissarides, p. 50: "the additive shift parameter in the idiosyncratic productivity
distribution has the same effect on job creation and job destruction as higher `p`: It raises
market tightness and reduces the reservation productivity": for `h₁ < h₂`, `R₂ < R₁` and
`θ₁ < θ₂`. -/
theorem statics_additive {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c z p h₁ h₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p)
    (hhh : h₁ < h₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hC₁ : equilibrium_JC q r lam β c R₁ θ₁)
    (hD₁ : equilibrium_JD μ r lam β p c (z - p * h₁) R₁ θ₁)
    (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₂ : equilibrium_JD μ r lam β p c (z - p * h₂) R₂ θ₂) : R₂ < R₁ ∧ θ₁ < θ₂ := by
  rw [equilibrium_JD_iff] at hD₁ hD₂
  have ha : (z - p * h₂) / p < (z - p * h₁) / p :=
    div_lt_div_of_pos_right (by nlinarith) hp
  exact statics_JD_shift hint hr hlam hβ0 hβ1 hc hq hanti hθ₁ hθ₂ ha hC₁ hC₂ hD₁ hD₂

/-- Pissarides, p. 55: "A higher mismatch ... is represented by a negative shift in the aggregate
matching function which reduces the rate of arrival of workers to firms at given market
tightness. In figure 2.1 this shifts the job creation curve to the left, reducing both market
tightness and the reservation productivity. Job destruction falls": with `q` replaced by `Aq`,
`0 < A₂ < A₁`, the equilibria satisfy `θ₂ < θ₁`, `R₂ < R₁` and `λG(R₂) ≤ λG(R₁)`. -/
theorem statics_mismatch {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z A₁ A₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hr : 0 < r) (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hA : 0 < A₂)
    (hAA : A₂ < A₁) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : equilibrium_JC (fun θ => A₁ * q θ) r lam β c R₁ θ₁)
    (hD₁ : equilibrium_JD μ r lam β p c z R₁ θ₁)
    (hC₂ : equilibrium_JC (fun θ => A₂ * q θ) r lam β c R₂ θ₂)
    (hD₂ : equilibrium_JD μ r lam β p c z R₂ θ₂) :
    θ₂ < θ₁ ∧ R₂ < R₁ ∧ lam * jd_G μ R₂ ≤ lam * jd_G μ R₁ := by
  have hrl : 0 < r + lam := by linarith
  have hslope := fun (a b : ℝ) (Ra Rb : ℝ) (h1 : equilibrium_JD μ r lam β p c z Ra a)
    (h2 : equilibrium_JD μ r lam β p c z Rb b) =>
    equilibrium_JD_slope hint hr hlam hβ0 hβ1 hc h1 h2
  have hR : R₂ < R₁ := by
    by_contra h
    have h' := not_lt.mp h
    -- then `θ₁ ≤ θ₂` on the common job destruction curve
    have hθ : θ₁ ≤ θ₂ := by
      rcases h'.lt_or_eq with h'' | h''
      · exact ((hslope θ₁ θ₂ R₁ R₂ hD₁ hD₂).mp h'').le
      · subst h''
        by_contra hθ
        exact lt_irrefl _ ((hslope θ₂ θ₁ R₁ R₁ hD₂ hD₁).mpr (not_le.mp hθ))
    unfold equilibrium_JC at hC₁ hC₂
    beta_reduce at hC₁ hC₂
    have hq₁ := hq θ₁ hθ₁
    have hq₂ := hq θ₂ hθ₂
    have hn : 0 ≤ (1 - β) / (r + lam) := div_nonneg (by linarith) hrl.le
    have hle : c / (A₂ * q θ₂) ≤ c / (A₁ * q θ₁) := by
      rw [← hC₁, ← hC₂]
      have e : ∀ R, (1 - β) * (1 - R) / (r + lam) = (1 - β) / (r + lam) * (1 - R) := fun R => by
        ring
      rw [e, e]
      exact mul_le_mul_of_nonneg_left (by linarith) hn
    rw [div_le_div_iff_of_pos_left hc (mul_pos hA hq₂) (mul_pos (by linarith) hq₁)] at hle
    have hqq : q θ₂ ≤ q θ₁ := (hanti.antitoneOn) hθ₁ hθ₂ hθ
    nlinarith
  have hθ := (hslope θ₂ θ₁ R₂ R₁ hD₂ hD₁).mp hR
  exact ⟨hθ, hR, mul_le_mul_of_nonneg_left (jd_G_mono μ hR.le) hlam⟩

/-- Pissarides, p. 49: "These effects still operate if unemployment income is proportional to
wages provided that changes in unemployment income are caused by exogenous changes in the
replacement rate `ρ`. This can easily be derived from the pair of equations (2.19) and (2.14)":
with `aᵢ = ρᵢβ/(1 − ρᵢ(1 − β))` and `bᵢ = β/((1 − β)(1 − ρᵢ(1 − β)))`, `a₁ ≤ a₂`, `0 < b₁ < b₂`,
`E(x | x > R) ≥ 0` and the left-hand side `R − a₂E(x | x > R) + (λ/(r + λ))Φ(R)` of (2.19)
nondecreasing on `R < 1`, the equilibria satisfy `R₁ < R₂` and `θ₂ < θ₁`. -/
theorem statics_rho {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c a₁ a₂ b₁ b₂ R₁ R₂ θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (haa : a₁ ≤ a₂)
    (hb₁ : 0 < b₁) (hbb : b₁ < b₂) (hE : 0 ≤ equilibrium_condMean μ R₁)
    (hL : MonotoneOn (fun R => R - a₂ * equilibrium_condMean μ R + lam / (r + lam) * jd_Phi μ R)
      (Set.Iio 1))
    (hC₁ : equilibrium_JC q r lam β c R₁ θ₁) (hC₂ : equilibrium_JC q r lam β c R₂ θ₂)
    (hD₁ : R₁ - a₁ * equilibrium_condMean μ R₁ - b₁ * (c * θ₁) +
      lam / (r + lam) * jd_Phi μ R₁ = 0)
    (hD₂ : R₂ - a₂ * equilibrium_condMean μ R₂ - b₂ * (c * θ₂) +
      lam / (r + lam) * jd_Phi μ R₂ = 0) : R₁ < R₂ ∧ θ₂ < θ₁ :=
  statics_JD_shift_gen (L₁ := fun R => R - a₁ * equilibrium_condMean μ R +
      lam / (r + lam) * jd_Phi μ R)
    (L₂ := fun R => R - a₂ * equilibrium_condMean μ R + lam / (r + lam) * jd_Phi μ R)
    (k₁ := b₁ * c) (k₂ := b₂ * c) hrl hβ1 hc hq hanti hθ₁ hθ₂
    (equilibrium_R_lt_one hrl hβ1 hc (hq θ₁ hθ₁) hC₁)
    (equilibrium_R_lt_one hrl hβ1 hc (hq θ₂ hθ₂) hC₂) hL
    (by nlinarith) (by nlinarith) (mul_pos (hb₁.trans hbb) hc)
    (Or.inr (mul_lt_mul_of_pos_right hbb hc)) hC₁ hC₂
    (by linarith) (by linarith)

/-- Pissarides, p. 49 (the hypothesis of `statics_rho` is satisfiable): for the point mass at `1`,
`E(x | x > R) = 1` for `R < 1`, and for `0 ≤ a` and `r > 0`, `λ ≥ 0` the left-hand side of (2.19),
`R − a + (λ/(r + λ))(1 − R)`, is nondecreasing on `R < 1`. -/
theorem statics_rho_instance {a r lam : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) :
    (∀ R : ℝ, R < 1 → equilibrium_condMean (Measure.dirac (1 : ℝ)) R = 1) ∧
      MonotoneOn (fun R => R - a * equilibrium_condMean (Measure.dirac (1 : ℝ)) R +
        lam / (r + lam) * jd_Phi (Measure.dirac (1 : ℝ)) R) (Set.Iio 1) := by
  have hE : ∀ R : ℝ, R < 1 → equilibrium_condMean (Measure.dirac (1 : ℝ)) R = 1 := by
    intro R hR
    have hm : (1 : ℝ) ∈ Set.Ioi R := hR
    rw [equilibrium_condMean, ← integral_indicator measurableSet_Ioi, integral_dirac,
      Set.indicator_of_mem hm, Measure.real, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_mem hm]
    simp
  refine ⟨hE, fun x hx y hy hxy => ?_⟩
  have hrl : 0 < r + lam := by linarith
  have hk : lam / (r + lam) ≤ 1 := (div_le_one hrl).mpr (by linarith)
  simp only
  rw [hE x hx, hE y hy, distribution_dirac_Phi, distribution_dirac_Phi,
    max_eq_left (by linarith [Set.mem_Iio.mp hx]), max_eq_left (by linarith [Set.mem_Iio.mp hy])]
  nlinarith

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.3: a multiplicative (mean-preserving) shift of the productivity distribution

Pissarides, §2.3, pp. 50–53, (2.21)–(2.31). Productivities become `x(h) = x + h(x − x̄)` (2.21);
the effects of `h` are evaluated at `h = 0` by implicit differentiation of the reworked
job creation and job destruction conditions (2.22)–(2.23).

The comparative statics are split in two steps.

1. *Derivatives along a solution path* (`eq_2_24_25`): if `R(h)`, `θ(h)` solve (2.22)–(2.23) near
   `h = 0` and are differentiable at `0`, `q` is differentiable at `θ(0)` and `G` has no atom at
   `R(0)`, then `(R′, θ′)` satisfies the linear equations (2.24)–(2.25), with the elasticity
   `η(θ) = −θq′(θ)/q(θ)` of (2.26). `shifts_instance`: these hypotheses hold together in an
   example (point mass at `1`, `q(θ) = 1/θ`).
2. *Signs from the linear system* (`shifts_linear`, used also in `Parameters`): the system
   `DR′ = Ω + kθ′`, `mθ′ = n(a − R′)` with `D, m, n > 0`, `k ≥ 0` has exactly one solution, with
   `(mD + nk)θ′ = n(Da − Ω)` and `(mD + nk)R′ = mΩ + nka`. Then `eq_2_27`, `eq_2_28` and
   `shifts_theta_pos` give `∂θ/∂h > 0`, and `eq_2_30`, `eq_2_31`, `shifts_R_pos` give
   `∂R/∂h > 0` under `z ≤ px̄`.

Also: `shifts_condMean_ge`: in equilibrium `z ≤ pE(x | x ≥ R)` (p. 50);
`eq_2_21_23` derives (2.22)–(2.23) from the value equations with output
`p((1 + h)x − hx̄)`; `shifts_JC_h`: higher `h` raises `θ` at given `R` (p. 51);
`shifts_JD_shift`: at given `θ` the job destruction curve shifts up iff `x̄ > rU/p`;
`shifts_JD_shift_counterexample`: the book's condition `x̄ ≥ rU` does not ensure it.

Corrections: p. 51 prints "`x̄ ≥ rU`, the reservation wage of the unemployed" where `x̄ ≥ rU/p` is
meant (units); the positivity of (2.28) needs a nondegenerate distribution (`x̄ < 1`) and `r > 0`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The derivative of the option value along a path: at a non-atom `R(t)` of `G`,
`d/dt ∫_{R(t)}^1 (s − R(t))dG(s) = −(1 − G(R(t)))R′(t)` (Miao `jd_Phi_hasDerivAt`). -/
theorem shifts_Phi_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {R : ℝ → ℝ} {R' t : ℝ} (hR : HasDerivAt R R' t)
    (hatom : μ {R t} = 0) :
    HasDerivAt (fun s => jd_Phi μ (R s)) (-(1 - jd_G μ (R t)) * R') t := by
  rw [jd_one_sub_G]
  exact (jd_Phi_hasDerivAt hint hatom).comp t hR

/-- Pissarides, (2.25)–(2.26), p. 51: the derivative of the expected hiring cost along a path,
`d/dt c/q(θ(t)) = (cη(θ)/(θq(θ)))θ′`, with the elasticity `η(θ) = −θq′(θ)/q(θ)` (2.26). -/
theorem shifts_cost_hasDerivAt {q θ : ℝ → ℝ} {q' θ' c η t : ℝ} (hθ : HasDerivAt θ θ' t)
    (hq : HasDerivAt q q' (θ t)) (hq0 : q (θ t) ≠ 0) (hθ0 : θ t ≠ 0)
    (hη : η = -(θ t) * q' / q (θ t)) :
    HasDerivAt (fun s => c / q (θ s)) (c * η / (θ t * q (θ t)) * θ') t := by
  have h1 : HasDerivAt (fun s => c / q (θ s)) ((0 * q (θ t) - c * (q' * θ')) / q (θ t) ^ 2) t :=
    (hasDerivAt_const t c).div (hq.comp t hθ) hq0
  convert h1 using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, (2.21)–(2.23), p. 51: "Reworking the job creation and job destruction conditions
for `x(h)` as defined in (2.21) gives (2.22) and (2.23)": with output
`p((1 + h)x − hx̄)`, the affine form (2.12) for all `s`, (2.11) at `x = R` with `J(R) = 0`, and
`J(1) = pc/q(θ)` give `(1 − β)(1 + h)(1 − R)/(r + λ) = c/q(θ)` (2.22) and
`(1 + h)R − hx̄ + ((1 + h)λ/(r + λ))∫_R^1 (s − R)dG(s) = z/p + βcθ/(1 − β)` (2.23). -/
theorem eq_2_21_23 {μ : Measure ℝ} {J : ℝ → ℝ} {r lam β p c z θ R h xbar qθ : ℝ} (hp : 0 < p)
    (hβ1 : β < 1) (hrl : 0 < r + lam) (hq : qθ ≠ 0)
    (h11 : (r + lam) * J R = (1 - β) * (p * ((1 + h) * R - h * xbar) - z) - β * p * c * θ +
      lam * ∫ s in Set.Ioi R, J s ∂μ)
    (h12 : ∀ s, (r + lam) * J s =
      (1 - β) * (p * ((1 + h) * s - h * xbar) - p * ((1 + h) * R - h * xbar)))
    (hJR : J R = 0) (h8 : J 1 = p * c / qθ) :
    (1 - β) * (1 + h) * (1 - R) / (r + lam) = c / qθ ∧
      (1 + h) * R - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ R =
        z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have h12' : ∀ s, (r + lam) * J s = (1 - β) * (p * (1 + h)) * (s - R) := fun s => by
    rw [h12 s]; ring
  refine ⟨?_, ?_⟩
  · have e := h12' 1
    rw [h8] at e
    field_simp
    field_simp at e
    linear_combination -e
  · rw [values_int_J hrl.ne' h12', hJR, mul_zero] at h11
    have e : (1 + h) * R - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ R -
        (z / p + β / (1 - β) * c * θ) =
        ((1 - β) * (p * ((1 + h) * R - h * xbar) - z) - β * p * c * θ +
          lam * ((1 - β) * (p * (1 + h)) / (r + lam) * jd_Phi μ R)) / ((1 - β) * p) := by
      field_simp
      ring
    rw [← h11, zero_div] at e
    linarith

/-- Pissarides, (2.24)–(2.25), p. 51: "Differentiation of (2.23) gives
`[1 − (λ/(r + λ))(1 − G(R))]∂R/∂h = x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + (β/(1 − β))c∂θ/∂h`"
and "Differentiation also of (2.22) with respect to `h` gives
`(cη(θ)/(θq(θ)))∂θ/∂h = ((1 − β)/(r + λ))[1 − R − ∂R/∂h]`", at `h = 0`, for a solution path
`(R(h), θ(h))` of (2.22)–(2.23) differentiable at `0`. -/
theorem eq_2_24_25 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q R θ : ℝ → ℝ} {r lam β p c z xbar R' θ' q' η : ℝ} (hrl : r + lam ≠ 0)
    (hR : HasDerivAt R R' 0) (hθ : HasDerivAt θ θ' 0) (hq : HasDerivAt q q' (θ 0))
    (hq0 : q (θ 0) ≠ 0) (hθ0 : θ 0 ≠ 0) (hη : η = -(θ 0) * q' / q (θ 0))
    (hatom : μ {R 0} = 0)
    (hJC : ∀ᶠ h in 𝓝 0, (1 - β) * (1 + h) * (1 - R h) / (r + lam) = c / q (θ h))
    (hJD : ∀ᶠ h in 𝓝 0, (1 + h) * R h - h * xbar + (1 + h) * lam / (r + lam) * jd_Phi μ (R h) =
      z / p + β / (1 - β) * c * θ h) :
    (1 - lam / (r + lam) * (1 - jd_G μ (R 0))) * R' =
        xbar - R 0 - lam / (r + lam) * jd_Phi μ (R 0) + β / (1 - β) * c * θ' ∧
      c * η / (θ 0 * q (θ 0)) * θ' = (1 - β) / (r + lam) * (1 - R 0 - R') := by
  have hP := shifts_Phi_hasDerivAt hint hR hatom
  have hC := shifts_cost_hasDerivAt (c := c) hθ hq hq0 hθ0 hη
  have hid : HasDerivAt (fun h : ℝ => 1 + h) 1 0 := (hasDerivAt_id' 0).const_add 1
  constructor
  · have hd := ((((hid.mul hR).sub ((hasDerivAt_id' 0).mul_const xbar)).add
      ((hid.mul_const (lam / (r + lam))).mul hP)).sub
      ((hθ.const_mul (β / (1 - β) * c)).const_add (z / p)))
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun h => (1 + h) * R h - h * xbar + (1 + h) * (lam / (r + lam)) * jd_Phi μ (R h) -
        (z / p + β / (1 - β) * c * θ h)) (by
        filter_upwards [hJD] with h hh
        linear_combination hh)
    have := hd.unique h0
    linear_combination this
  · have hd := (((hid.const_mul (1 - β)).mul (hR.const_sub 1)).div_const (r + lam)).sub hC
    have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (f₁ := fun h => (1 - β) * (1 + h) * (1 - R h) / (r + lam) - c / q (θ h)) (by
        filter_upwards [hJC] with h hh
        linear_combination hh)
    have := hd.unique h0
    field_simp at this ⊢
    linear_combination -this

/-- Pissarides, pp. 51–56 (the implicit-function step common to (2.24)–(2.25), (2.32)–(2.33),
(2.35)–(2.36) and (2.39)–(2.40)): for `D, m, n > 0` and `k ≥ 0` every solution of
`DR′ = Ω + kθ′`, `mθ′ = n(a − R′)` satisfies `(mD + nk)θ′ = n(Da − Ω)` and
`(mD + nk)R′ = mΩ + nka`, and exactly one solution exists. -/
theorem shifts_linear {D m n k Ω a : ℝ} (hD : 0 < D) (hm : 0 < m) (hn : 0 < n) (hk : 0 ≤ k) :
    (∀ R' θ', D * R' = Ω + k * θ' → m * θ' = n * (a - R') →
      (m * D + n * k) * θ' = n * (D * a - Ω) ∧ (m * D + n * k) * R' = m * Ω + n * k * a) ∧
      ∃! x : ℝ × ℝ, D * x.1 = Ω + k * x.2 ∧ m * x.2 = n * (a - x.1) := by
  have hdet : 0 < m * D + n * k := by positivity
  have key : ∀ R' θ', D * R' = Ω + k * θ' → m * θ' = n * (a - R') →
      (m * D + n * k) * θ' = n * (D * a - Ω) ∧ (m * D + n * k) * R' = m * Ω + n * k * a :=
    fun R' θ' h1 h2 => ⟨by linear_combination D * h2 - n * h1,
      by linear_combination m * h1 + k * h2⟩
  refine ⟨key, ⟨((m * Ω + n * k * a) / (m * D + n * k), n * (D * a - Ω) / (m * D + n * k)),
    ⟨?_, ?_⟩, ?_⟩⟩
  · field_simp; ring
  · field_simp; ring
  · rintro ⟨R', θ'⟩ ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := key R' θ' h1 h2
    simp only [Prod.mk.injEq]
    constructor
    · rw [eq_div_iff hdet.ne']; linarith
    · rw [eq_div_iff hdet.ne']; linarith

/-- Pissarides, (2.27), p. 52: "Substitution of `∂R/∂h` from (2.24) into (2.25) reveals that the
sign of `∂θ/∂h` is the same as the sign of
`[1 − (λ/(r + λ))(1 − G(R))](1 − R) − x̄ + R + (λ/(r + λ))∫_R^1 (s − R)dG(s)`" (when
`1 − (λ/(r + λ))(1 − G(R)) > 0`, `cη/(θq) > 0`, `r + λ > 0`, `0 ≤ β < 1`, `c ≥ 0`). -/
theorem eq_2_27 {r lam β c η θ qθ R G Φ xbar R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 ≤ c) (hD : 0 < 1 - lam / (r + lam) * (1 - G))
    (hm : 0 < c * η / (θ * qθ))
    (h24 : (1 - lam / (r + lam) * (1 - G)) * R' = xbar - R - lam / (r + lam) * Φ +
      β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) :
    (0 < θ' ↔ 0 < (1 - lam / (r + lam) * (1 - G)) * (1 - R) - xbar + R +
      lam / (r + lam) * Φ) := by
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β / (1 - β) * c := mul_nonneg (div_nonneg hβ0 (by linarith)) hc
  obtain ⟨e1, -⟩ := (shifts_linear (Ω := xbar - R - lam / (r + lam) * Φ) (a := 1 - R) hD hm hn hk).1
    R' θ' (by linear_combination h24) h25
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) := by positivity
  constructor
  · intro h
    have : 0 < (1 - β) / (r + lam) * ((1 - lam / (r + lam) * (1 - G)) * (1 - R) -
        (xbar - R - lam / (r + lam) * Φ)) := by rw [← e1]; positivity
    have := pos_of_mul_pos_right this hn.le
    linarith
  · intro h
    have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β / (1 - β) * c)) * θ' := by
      rw [e1]; exact mul_pos hn (by linarith)
    exact pos_of_mul_pos_right this hdet.le

/-- Pissarides, (2.28), p. 52: "Collecting terms, we find that the sign of (2.27) is the same as
the sign of `1 − x̄ − (λ/(r + λ))∫_R^1 (1 − s)dG(s)`": the two expressions are equal. -/
theorem eq_2_28 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    (r lam R : ℝ) :
    (1 - lam / (r + lam) * (1 - jd_G μ R)) * (1 - R) - (∫ s, s ∂μ) + R +
        lam / (r + lam) * jd_Phi μ R =
      1 - (∫ s, s ∂μ) - lam / (r + lam) * ∫ s in Set.Ioi R, (1 - s) ∂μ := by
  rw [distribution_int_one_sub hint]
  ring

/-- Pissarides, pp. 51–52: "Hence the effect of higher `h` on `θ` is positive": for a solution
`(∂R/∂h, ∂θ/∂h)` of (2.24)–(2.25), with support in `[0, 1]`, `x̄ < 1`, `r > 0`, `λ ≥ 0`,
`0 ≤ β < 1`, `c ≥ 0` and `cη/(θq) > 0`, `∂θ/∂h > 0`. -/
theorem shifts_theta_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {r lam β c η θ qθ R R' θ' : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 ≤ c) (hx : ∫ s, s ∂μ < 1)
    (hm : 0 < c * η / (θ * qθ))
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = (∫ s, s ∂μ) - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) : 0 < θ' := by
  have hrl : 0 < r + lam := by linarith
  have hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R) := by
    have hk : lam / (r + lam) < 1 := (div_lt_one hrl).mpr (by linarith)
    have hk0 : 0 ≤ lam / (r + lam) := div_nonneg hlam hrl.le
    have := jd_G_mem μ R
    nlinarith
  refine (eq_2_27 hrl hβ0 hβ1 hc hD hm h24 h25).mpr ?_
  rw [eq_2_28 hint]
  exact distribution_eq_2_28_pos h1 hint hr hlam hx

/-- Pissarides, (2.30), p. 52: "we substitute `∂θ/∂h` from (2.25) into (2.24) and find that the
sign of `∂R/∂h` is the same as the sign of
`x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + (βθq(θ)/η(θ))(1 − R)/(r + λ)`": with
`m = cη/(θq)`, `(mD + nk)∂R/∂h = m·(2.30)`, so the signs agree. -/
theorem eq_2_30 {r lam β c η θ qθ R G Φ xbar R' θ' : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ) (hq : 0 < qθ)
    (hD : 0 < 1 - lam / (r + lam) * (1 - G))
    (h24 : (1 - lam / (r + lam) * (1 - G)) * R' = xbar - R - lam / (r + lam) * Φ +
      β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) :
    (0 < R' ↔ 0 < xbar - R - lam / (r + lam) * Φ + β * θ * qθ / η * ((1 - R) / (r + lam))) := by
  have hn : 0 < (1 - β) / (r + lam) := div_pos (by linarith) hrl
  have hk : 0 ≤ β / (1 - β) * c := mul_nonneg (div_nonneg hβ0 (by linarith)) hc.le
  have hm : 0 < c * η / (θ * qθ) := by positivity
  obtain ⟨-, e2⟩ := (shifts_linear (Ω := xbar - R - lam / (r + lam) * Φ) (a := 1 - R) hD hm hn hk).1
    R' θ' (by linear_combination h24) h25
  have h1 : (1 - β) ≠ 0 := by linarith
  have e3 : c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) * (1 - R) =
      c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ +
        β * θ * qθ / η * ((1 - R) / (r + lam))) := by
    field_simp
  rw [e3] at e2
  have hdet : 0 < c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
      (1 - β) / (r + lam) * (β / (1 - β) * c) := by positivity
  constructor
  · intro h
    have : 0 < c * η / (θ * qθ) * (xbar - R - lam / (r + lam) * Φ +
        β * θ * qθ / η * ((1 - R) / (r + lam))) := by rw [← e2]; positivity
    exact pos_of_mul_pos_right this hm.le
  · intro h
    have : 0 < (c * η / (θ * qθ) * (1 - lam / (r + lam) * (1 - G)) +
        (1 - β) / (r + lam) * (β / (1 - β) * c)) * R' := by rw [e2]; positivity
    exact pos_of_mul_pos_right this hdet.le

/-- Pissarides, (2.31), p. 52: "Making use of the job creation condition (2.14) to get rid of
`1 − R` from the last term", (2.30) equals
`x̄ − R − (λ/(r + λ))∫_R^1 (s − R)dG(s) + βcθ/((1 − β)η(θ))`. -/
theorem eq_2_31 {r lam β c η θ qθ R Φ xbar : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (hη : η ≠ 0) (hq : qθ ≠ 0) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ) :
    xbar - R - lam / (r + lam) * Φ + β * θ * qθ / η * ((1 - R) / (r + lam)) =
      xbar - R - lam / (r + lam) * Φ + β / ((1 - β) * η) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have e : (1 - R) / (r + lam) = c / qθ / (1 - β) := by
    rw [← hJC]; field_simp
  rw [e]
  field_simp

/-- Pissarides, pp. 52–53: "(2.31) ... is unambiguously positive under the restriction
`x̄ ≥ z/p`, given the job destruction condition (2.15) and the fact that `0 ≤ η(θ) ≤ 1`": for a
solution of (2.24)–(2.25) at an equilibrium `(R, θ)` (2.14)–(2.15) with `θ > 0`, `0 < η < 1`,
`0 < β < 1`, `c, p > 0`, `x̄ ≥ z/p`, `∂R/∂h > 0`. -/
theorem shifts_R_pos {μ : Measure ℝ} {r lam β p c z η θ qθ R xbar R' θ' : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1)
    (hθ : 0 < θ) (hq : 0 < qθ) (hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R))
    (hx : z / p ≤ xbar) (hJC : (1 - β) * (1 - R) / (r + lam) = c / qθ)
    (hJD : equilibrium_JD μ r lam β p c z R θ)
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = xbar - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * θ')
    (h25 : c * η / (θ * qθ) * θ' = (1 - β) / (r + lam) * (1 - R - R')) : 0 < R' := by
  refine (eq_2_30 hrl hβ0.le hβ1 hc hη0 hθ hq hD h24 h25).mpr ?_
  rw [eq_2_31 hrl hβ1 hη0.ne' hq.ne' hJC]
  rw [equilibrium_JD_iff] at hJD
  have h1 : 0 < 1 - β := by linarith
  have hk : β / ((1 - β) * η) * c * θ - β * c / (1 - β) * θ > 0 := by
    have e : β / ((1 - β) * η) * c * θ - β * c / (1 - β) * θ =
        β * c * θ / (1 - β) * ((1 - η) / η) := by field_simp
    rw [e]
    exact mul_pos (by positivity) (div_pos (by linarith) hη0)
  linarith

/-- Pissarides, p. 51 (corrected): at given `θ` (`∂θ/∂h = 0`), (2.24) shifts the job destruction
curve by `[1 − (λ/(r + λ))(1 − G(R))]∂R/∂h = x̄ − R − (λ/(r + λ))Φ(R)`, and with (2.15) and
`rU = z + βpcθ/(1 − β)` (2.9) this is `x̄ − rU/p`: the curve shifts up iff `x̄ > rU/p` (the book
prints "`x̄ ≥ rU`"). -/
theorem shifts_JD_shift {μ : Measure ℝ} {r lam β p c z θ R U xbar R' : ℝ} (hp : 0 < p)
    (hD : 0 < 1 - lam / (r + lam) * (1 - jd_G μ R)) (h9 : r * U = z + β / (1 - β) * p * c * θ)
    (hJD : equilibrium_JD μ r lam β p c z R θ)
    (h24 : (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' = xbar - R -
      lam / (r + lam) * jd_Phi μ R + β / (1 - β) * c * 0) :
    xbar - R - lam / (r + lam) * jd_Phi μ R = xbar - r * U / p ∧ (0 < R' ↔ r * U / p < xbar) := by
  rw [equilibrium_JD_iff] at hJD
  have e : xbar - R - lam / (r + lam) * jd_Phi μ R = xbar - r * U / p := by
    rw [h9]
    have : (z + β / (1 - β) * p * c * θ) / p = z / p + β * c / (1 - β) * θ := by
      field_simp
    rw [this]
    linarith
  refine ⟨e, ?_⟩
  rw [mul_zero, add_zero, e] at h24
  constructor
  · intro h
    have : 0 < (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' := mul_pos hD h
    linarith
  · intro h
    have : 0 < (1 - lam / (r + lam) * (1 - jd_G μ R)) * R' := by linarith
    exact pos_of_mul_pos_right this hD.le

/-- Pissarides, p. 51 ("it would shift it up if the restriction was strengthened to `x̄ ≥ rU`"),
counterexample: with `G = ½δ_{1/2} + ½δ_1` (`x̄ = 3/4`), `r = λ = 1`, `β = 1/2`, `p = 4/5`,
`c = 1`, `z = 29/50`, the pair `(R, θ) = (9/10, 1/5)` satisfies (2.15), `rU = 37/50 ≤ x̄`, yet
`x̄ − R − (λ/(r + λ))Φ(R) = −7/40 < 0`: at given `θ` the job destruction curve shifts down. -/
theorem shifts_JD_shift_counterexample :
    let μ := distribution_twoPoint (1 / 2) (1 / 2)
    equilibrium_JD μ 1 1 (1 / 2) (4 / 5) 1 (29 / 50) (9 / 10) (1 / 5) ∧
      (1 : ℝ) * (37 / 50) = 29 / 50 + (1 / 2) / (1 - 1 / 2) * (4 / 5) * 1 * (1 / 5) ∧
      (1 : ℝ) * (37 / 50) ≤ ∫ s, s ∂μ ∧
      (∫ s, s ∂μ) - 9 / 10 - 1 / (1 + 1) * jd_Phi μ (9 / 10) = -7 / 40 := by
  intro μ
  obtain ⟨-, -, -, hmean, -, -, hP, -, -⟩ := distribution_twoPoint_facts (a := 1 / 2) (w := 1 / 2)
    (R := 9 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · unfold equilibrium_JD
    rw [hP]; norm_num
  · rw [hmean]; norm_num
  · rw [hmean, hP]; norm_num

/-- Pissarides, p. 50: the restriction `z ≤ px̄` "is always satisfied by the conditional
productivity mean, `z ≤ pE(x | x ≥ R)`": at a solution of (2.15) with `θ ≥ 0`, `r > 0`, `λ ≥ 0`,
`0 ≤ β < 1`, `c ≥ 0`, `p > 0` and `μ(R, 1] > 0`, `z/p ≤ E(x | x > R)`. -/
theorem shifts_condMean_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {r lam β p c z R θ : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 ≤ c) (hθ : 0 ≤ θ) (hm : 0 < μ.real (Set.Ioi R))
    (hJD : equilibrium_JD μ r lam β p c z R θ) : z / p ≤ equilibrium_condMean μ R := by
  rw [equilibrium_JD_iff] at hJD
  have hrl : 0 < r + lam := by linarith
  have hI : ∫ s in Set.Ioi R, s ∂μ = R * μ.real (Set.Ioi R) + jd_Phi μ R := by
    rw [jd_Phi_eq_setIntegral, integral_sub hint.integrableOn (integrable_const R),
      setIntegral_const, smul_eq_mul]
    ring
  have hP := jd_Phi_nonneg μ R
  have hm1 : μ.real (Set.Ioi R) ≤ 1 := measureReal_le_one
  have hk1 : lam / (r + lam) ≤ 1 := (div_le_one hrl).mpr (by linarith)
  have hk : 0 ≤ β * c / (1 - β) * θ :=
    mul_nonneg (div_nonneg (mul_nonneg hβ0 hc) (by linarith)) hθ
  have hE : R + jd_Phi μ R ≤ equilibrium_condMean μ R := by
    rw [equilibrium_condMean, hI, le_div_iff₀ hm]
    nlinarith
  nlinarith

/-- Pissarides, p. 51: "higher `h` shifts to the right the job creation curve in figure 2.1,
implying more job creation at given `R`": at given `R < 1`, `h₁ < h₂` (with `1 + h₁ > 0`) gives
`θ₁ < θ₂` on (2.22). -/
theorem shifts_JC_h {q : ℝ → ℝ} {r lam β c R h₁ h₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hR : R < 1) (hc : 0 < c) (hhh : h₁ < h₂) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : (1 - β) * (1 + h₁) * (1 - R) / (r + lam) = c / q θ₁)
    (h₂ : (1 - β) * (1 + h₂) * (1 - R) / (r + lam) = c / q θ₂) : θ₁ < θ₂ := by
  refine equilibrium_theta_of_cost hc hq hanti hθ₁ hθ₂ ?_
  rw [← h₁, ← h₂]
  refine div_lt_div_of_pos_right ?_ hrl
  have : 0 < (1 - β) * (1 - R) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Pissarides, pp. 51–52 (the hypotheses of `eq_2_24_25` are satisfiable): for the point mass
at `1`, `q(θ) = 1/θ`, `r = λ = 1`, `β = 1/2`, `c = 1`, `z/p = 1/2`, the path
`R(h) = (1 + 3h)/(3(1 + h))`, `θ(h) = 1/6` solves (2.22)–(2.23) near `h = 0`, is differentiable,
and `R(0) = 1/3` is not an atom. -/
theorem shifts_instance :
    let R : ℝ → ℝ := fun h => (1 + 3 * h) / (3 * (1 + h))
    let θ : ℝ → ℝ := fun _ => 1 / 6
    let q : ℝ → ℝ := fun x => x⁻¹
    HasDerivAt R (2 / 3) 0 ∧ HasDerivAt θ 0 0 ∧ HasDerivAt q (-36) (θ 0) ∧ q (θ 0) ≠ 0 ∧
      θ 0 ≠ 0 ∧ Measure.dirac (1 : ℝ) {R 0} = 0 ∧
      (∀ᶠ h in 𝓝 0, (1 - 1 / 2) * (1 + h) * (1 - R h) / (1 + 1) = 1 / q (θ h)) ∧
      (∀ᶠ h in 𝓝 0, (1 + h) * R h - h * 1 + (1 + h) * 1 / (1 + 1) *
        jd_Phi (Measure.dirac (1 : ℝ)) (R h) = 1 / 2 + (1 / 2) / (1 - 1 / 2) * 1 * θ h) := by
  intro R θ q
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨?_, hasDerivAt_const _ _, ?_, by simp [q, θ], by simp [θ], ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun h : ℝ => 1 + 3 * h) 3 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 3).const_add 1
    have h2 : HasDerivAt (fun h : ℝ => 3 * (1 + h)) 3 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add 1).const_mul 3
    have := h1.div h2 (by norm_num)
    convert this using 1
    norm_num
  · have := hasDerivAt_inv (show (1 / 6 : ℝ) ≠ 0 by norm_num)
    simp only [θ, q]
    convert this using 1
    norm_num
  · simp only [R]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    norm_num
  · filter_upwards [hev] with h hh
    obtain ⟨hh1, hh2⟩ := hh
    have hp : (1 + h) ≠ 0 := by linarith
    simp only [R, q, θ]
    field_simp
    ring
  · filter_upwards [hev] with h hh
    obtain ⟨hh1, hh2⟩ := hh
    have hp : 0 < 1 + h := by linarith
    have hR1 : (1 + 3 * h) / (3 * (1 + h)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    simp only [R, θ]
    rw [distribution_dirac_Phi, max_eq_left (by linarith)]
    field_simp
    ring

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.4: capital, and the cross-section of employed jobs

Pissarides, §2.4, pp. 57–58, (2.42)–(2.50). A job with productivity `x` has `px` efficiency
units and rents capital `pxk`; with a perfect second-hand market the job's net output is
`px[f(k) − (r + δ)k]`.

* `eq_2_42`, `eq_2_43`: the value equation (2.42) is the no-capital equation with output
  `px[f(k) − (r + δ)k]`, and maximising the job value over `k` gives `f′(k) = r + δ`
  (Chapter 1's `eq_1_28`).
* `eq_2_44`, `eq_2_45`, `eq_2_46`, `eq_2_47`, `eq_2_48`: the wage, the affine and option-value
  forms of the job value, and the job creation and job destruction conditions with capital.
* `capital_JCJD_iff`, `capital_existsUnique`: (2.47)–(2.48) are (2.14)–(2.15) with `c` replaced by
  `c/y` and `p` by `py`, `y = f(k) − (r + δ)k`; so the `(R, θ)` block has a unique solution
  ("the properties of the key block of equations ... are still the same as in figure 2.1").
* `capital_crossSection`, `capital_stationary_iff`: the steady-state distribution of
  idiosyncratic productivity across employed jobs. New jobs start at `x = 1` and a shock redraws
  `x` from `G`; the flow balance of every set `B` of productivities is stationary iff the
  employed jobs have mass `G(R)(1 − u)` at `x = 1` (jobs not yet hit by a shock) plus
  `(1 − u)G` restricted to `(R, 1]`.
* `capital_crossSection_integral`, `capital_crossSection_mass`: integrals against it; total
  employment is `1 − u`.
* `eq_2_49_corrected`, `eq_2_50_corrected`: aggregate capital and output are
  `K = L(1 − u)pk[G(R) + ∫_R^1 x dG(x)]` and `Y = L(1 − u)pf(k)[G(R) + ∫_R^1 x dG(x)]`;
  `eq_2_49_50_printed_false`, `eq_2_49_counterexample`: the printed (2.49)–(2.50), without the
  term `G(R)`, are wrong whenever `G(R) > 0`.

Correction: (2.49)–(2.50) omit the atom `G(R)(1 − u)` of jobs at `x = 1`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (2.42), p. 57: `r[J(x) + pxk] = px[f(k) − δk] − w(x) + λ∫J dG − λJ(x)` iff
`rJ(x) = px[f(k) − (r + δ)k] − w(x) + λ∫J dG − λJ(x)` (the no-capital equation (2.4) with output
`px[f(k) − (r + δ)k]`). -/
theorem eq_2_42 {r lam δ p x k fk w J IJ : ℝ} :
    r * (J + p * x * k) = p * x * (fk - δ * k) - w + lam * IJ - lam * J ↔
      r * J = p * x * (fk - (r + δ) * k) - w + lam * IJ - lam * J := by
  constructor <;> intro h <;> linarith

/-- Pissarides, (2.43), p. 57: "Maximization of job value with respect to capital gives the
familiar condition `f′(k) = r + δ`": for `f` concave with derivative `f′` on `k > 0`, `px > 0`
and `r + λ > 0`, `k₀ > 0` maximises `J = (px[f(k) − (r + δ)k] − w + λ∫J dG)/(r + λ)` iff
`f′(k₀) = r + δ` (Chapter 1's `eq_1_28`). -/
theorem eq_2_43 {f f' : ℝ → ℝ} {r lam δ p x w IJ k₀ : ℝ} (hrl : 0 < r + lam) (hpx : 0 < p * x)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) f) (hd : ∀ k > 0, HasDerivAt f (f' k) k) (hk₀ : 0 < k₀) :
    (∀ k > 0, (p * x * (f k - (r + δ) * k) - w + lam * IJ) / (r + lam) ≤
        (p * x * (f k₀ - (r + δ) * k₀) - w + lam * IJ) / (r + lam)) ↔ f' k₀ = r + δ := by
  have h := Pissarides.LaborMarket.eq_1_28 (δ := δ) (w := w - lam * IJ) hrl hpx hconc hd hk₀
  have e : ∀ a : ℝ, a - w + lam * IJ = a - (w - lam * IJ) := fun a => by ring
  simp only [e]
  exact h

/-- Pissarides, (2.44), p. 57: "the wage-sharing rule gives the wage equation
`w(x) = (1 − β)z + βpx[f(k) − (r + δ)k] + βpcθ`" (from (2.42), (2.5), (2.6) with `V = 0` and
(2.9)). -/
theorem eq_2_44 {μ : Measure ℝ} [IsProbabilityMeasure μ] {J W w : ℝ → ℝ}
    {r lam β p c z θ R U x y : ℝ} (hβ1 : β < 1) (hJ : IntegrableOn J (Set.Ioi R) μ)
    (h42 : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (h5 : r * W x = w x + lam * ∫ s in Set.Ioi R, W s ∂μ + lam * jd_G μ R * U - lam * W x)
    (h6 : ∀ s, W s - U = β * (J s + W s - 0 - U)) (h9 : r * U = z + β / (1 - β) * p * c * θ) :
    w x = (1 - β) * z + β * p * x * y + β * p * c * θ := by
  rw [values_wage_gen (Y := fun x => p * x * y) hβ1 hJ h42 h5 h6 h9]
  ring

/-- Pissarides, (2.45), p. 57: "When this is substituted into (2.42) and use is made of the job
destruction condition, we get `(r + λ)J(x) = (1 − β)p(x − R)[f(k) − (r + δ)k]`." -/
theorem eq_2_45 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x y : ℝ}
    (hx : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (hR : r * J R = p * R * y - w R + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J R)
    (hwx : w x = (1 - β) * z + β * p * x * y + β * p * c * θ)
    (hwR : w R = (1 - β) * z + β * p * R * y + β * p * c * θ) (hJR : J R = 0) :
    (r + lam) * J x = (1 - β) * p * (x - R) * y := by
  have e1 := values_eq_2_11_gen (Y := fun x => p * x * y) (β := β) (p := p) (c := c) (z := z)
    (θ := θ) hx (by rw [hwx]; ring)
  have e2 := values_eq_2_11_gen (Y := fun x => p * x * y) (β := β) (p := p) (c := c) (z := z)
    (θ := θ) hR (by rw [hwR]; ring)
  rw [values_eq_2_12_gen (Y := fun x => p * x * y) e1 e2 hJR]
  ring

/-- Pissarides, (2.46), p. 58: "Therefore (2.42) becomes `(r + λ)J(x) =
(1 − β)p[f(k) − (r + δ)k][x + (λ/(r + λ))∫_R^1 (s − R)dG(s)] − (1 − β)z − βpcθ`" (from (2.42)
with the wage (2.44) and (2.45) for all `s`). -/
theorem eq_2_46 {μ : Measure ℝ} {J w : ℝ → ℝ} {r lam β p c z θ R x y : ℝ} (hrl : r + lam ≠ 0)
    (hx : r * J x = p * x * y - w x + lam * ∫ s in Set.Ioi R, J s ∂μ - lam * J x)
    (hwx : w x = (1 - β) * z + β * p * x * y + β * p * c * θ)
    (h45 : ∀ s, (r + lam) * J s = (1 - β) * p * (s - R) * y) :
    (r + lam) * J x = (1 - β) * p * y * (x + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z -
      β * p * c * θ := by
  have h45' : ∀ s, (r + lam) * J s = (1 - β) * (p * y) * (s - R) := fun s => by
    rw [h45 s]; ring
  rw [values_int_J hrl h45', hwx] at hx
  linear_combination hx

/-- Pissarides, (2.47), p. 58: "The job creation condition, which as before satisfies (2.8), is
derived from (2.45), and it is `(1 − β)((1 − R)/(r + λ))[f(k) − (r + δ)k] = c/q(θ)`." -/
theorem eq_2_47 {J₁ r lam β p c R qθ y : ℝ} (hp : p ≠ 0) (hrl : r + lam ≠ 0) (hq : qθ ≠ 0)
    (h45 : (r + lam) * J₁ = (1 - β) * p * (1 - 1 * R) * y) (h8 : J₁ = p * c / qθ) :
    (1 - β) * ((1 - R) / (r + lam)) * y = c / qθ := by
  rw [h8] at h45
  field_simp
  field_simp at h45
  linear_combination -h45

/-- Pissarides, (2.48), p. 58: "The job destruction condition is derived from (2.46):
`[f(k) − (r + δ)k][R + (λ/(r + λ))∫_R^1 (s − R)dG(s)] = z/p + βcθ/(1 − β)`." -/
theorem eq_2_48 {μ : Measure ℝ} {r lam β p c z θ R y : ℝ} (hp : p ≠ 0) (hβ1 : β < 1)
    (h46 : (r + lam) * 0 = (1 - β) * p * y * (R + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z -
      β * p * c * θ) :
    y * (R + lam / (r + lam) * jd_Phi μ R) = z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [mul_zero] at h46
  have e : y * (R + lam / (r + lam) * jd_Phi μ R) - (z / p + β / (1 - β) * c * θ) =
      ((1 - β) * p * y * (R + lam / (r + lam) * jd_Phi μ R) - (1 - β) * z - β * p * c * θ) /
        ((1 - β) * p) := by
    field_simp
    ring
  rw [← h46, zero_div] at e
  linarith

/-- Pissarides, p. 58: "comparison with (2.15) shows that the only generalization is that
productivity is multiplied by `f(k) − (r + δ)k`": with `y = f(k) − (r + δ)k > 0` and `p > 0`,
(2.47)–(2.48) hold iff (2.14)–(2.15) hold with hiring cost `c/y` and productivity `py`. -/
theorem capital_JCJD_iff {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z R θ y : ℝ} (hp : 0 < p)
    (hy : 0 < y) (hβ1 : β < 1) :
    ((1 - β) * ((1 - R) / (r + lam)) * y = c / q θ ∧
        y * (R + lam / (r + lam) * jd_Phi μ R) = z / p + β / (1 - β) * c * θ) ↔
      (equilibrium_JC q r lam β (c / y) R θ ∧ equilibrium_JD μ r lam β (p * y) (c / y) z R θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [equilibrium_JD_iff]
  unfold equilibrium_JC
  constructor
  · rintro ⟨h1', h2'⟩
    constructor
    · rw [div_div, mul_comm y, ← div_div, ← h1']; field_simp
    · have : R + lam / (r + lam) * jd_Phi μ R = (z / p + β / (1 - β) * c * θ) / y := by
        rw [← h2']; field_simp
      rw [this]; field_simp
  · rintro ⟨h1', h2'⟩
    constructor
    · rw [show c / q θ = c / y / q θ * y by field_simp, ← h1']; ring
    · rw [h2']; field_simp

/-- Pissarides, p. 58: "the properties of the key block of equations, for job creation and job
destruction, are still the same as in figure 2.1": under the hypotheses of
`equilibrium_existsUnique` (with `z < py`), with `y = f(k) − (r + δ)k > 0`, (2.47)–(2.48) have
exactly one solution `(R, θ)` with `θ > 0`. -/
theorem capital_existsUnique {μ : Measure ℝ} [IsProbabilityMeasure μ] (h1 : μ (Set.Ioi 1) = 0)
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β p c z y : ℝ} (hr : 0 < r)
    (hlam : 0 ≤ lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hp : 0 < p) (hy : 0 < y)
    (hzp : z / (p * y) < 1) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Filter.Tendsto q (nhdsWithin 0 (Set.Ioi 0))
      Filter.atTop) :
    ∃! x : ℝ × ℝ, 0 < x.2 ∧ (1 - β) * ((1 - x.1) / (r + lam)) * y = c / q x.2 ∧
      y * (x.1 + lam / (r + lam) * jd_Phi μ x.1) = z / p + β / (1 - β) * c * x.2 := by
  obtain ⟨x, hx, hu⟩ := equilibrium_existsUnique (p := p * y) (z := z) h1 hint hr hlam hβ0 hβ1
    (div_pos hc hy) hzp hq hanti hcont hinada
  refine ⟨x, ⟨hx.1, (capital_JCJD_iff hp hy hβ1).mpr hx.2⟩, fun x' hx' => hu x' ?_⟩
  exact ⟨hx'.1, (capital_JCJD_iff hp hy hβ1).mp hx'.2⟩

/-- Pissarides, p. 58 (the employed jobs behind (2.49)–(2.50)): the steady-state measure of
idiosyncratic productivity across employed jobs, `(1 − u)G(R)δ_1 + (1 − u)G|_{(R, 1]}`. -/
noncomputable def capital_crossSection (μ : Measure ℝ) (R u : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - u) * jd_G μ R) • Measure.dirac 1 +
    ENNReal.ofReal (1 - u) • μ.restrict (Set.Ioi R)

/-- Pissarides, pp. 38–40 and 58 (stationarity of the cross-section): new jobs (flow `θq(θ)u`)
start at `x = 1`; every employed job is hit at rate `λ` and redrawn from `G`, continuing iff the
new `x` exceeds `R`. A measure `ν` of employed jobs has stationary flows into and out of every set
`B` of productivities, `θq(θ)u·δ_1(B) + λ(1 − u)μ(B ∩ (R, 1]) = λν(B)`, iff `ν` is
`capital_crossSection μ R u`, when `u` is the steady state `θq(θ)u = λG(R)(1 − u)` (with
`λ > 0`). -/
theorem capital_stationary_iff {μ : Measure ℝ} {ν : Measure ℝ} {lam f R u : ℝ} (hlam : 0 < lam)
    (hss : f * u = lam * jd_G μ R * (1 - u)) :
    (∀ B : Set ℝ, MeasurableSet B → ENNReal.ofReal (f * u) * Measure.dirac 1 B +
        ENNReal.ofReal (lam * (1 - u)) * μ (B ∩ Set.Ioi R) = ENNReal.ofReal lam * ν B) ↔
      ν = capital_crossSection μ R u := by
  have hG : 0 ≤ jd_G μ R := measureReal_nonneg
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simp [hlam]
  have key : ∀ B : Set ℝ, MeasurableSet B → ENNReal.ofReal (f * u) * Measure.dirac 1 B +
      ENNReal.ofReal (lam * (1 - u)) * μ (B ∩ Set.Ioi R) =
      ENNReal.ofReal lam * capital_crossSection μ R u B := by
    intro B hB
    rw [capital_crossSection, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply hB, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hlam.le, ← ENNReal.ofReal_mul hlam.le, hss]
    congr 2
    ring_nf
  constructor
  · intro h
    ext B hB
    have := (h B hB).symm.trans (key B hB)
    exact (ENNReal.mul_right_inj hl0 ENNReal.ofReal_ne_top).mp this
  · rintro rfl
    exact key

/-- Integrals against the cross-section: for `f` integrable for `G` and `u ≤ 1`,
`∫ f dν = (1 − u)G(R)f(1) + (1 − u)∫_R^1 f dG`. -/
theorem capital_crossSection_integral {μ : Measure ℝ} {R u : ℝ} (hu1 : u ≤ 1) {f : ℝ → ℝ}
    (hf : Integrable f μ) :
    ∫ x, f x ∂capital_crossSection μ R u =
      (1 - u) * jd_G μ R * f 1 + (1 - u) * ∫ x in Set.Ioi R, f x ∂μ := by
  have hG : 0 ≤ jd_G μ R := measureReal_nonneg
  unfold capital_crossSection
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) hG), ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]
  · exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  · exact hf.integrableOn.smul_measure ENNReal.ofReal_ne_top

/-- Pissarides, p. 58: total employment in the cross-section is `1 − u`
(`G(R)(1 − u)` at `x = 1` plus `(1 − G(R))(1 − u)` on `(R, 1]`). -/
theorem capital_crossSection_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] {R u : ℝ}
    (hu1 : u ≤ 1) : (capital_crossSection μ R u).real Set.univ = 1 - u := by
  have h := capital_crossSection_integral (μ := μ) (R := R) hu1 (f := fun _ => (1 : ℝ))
    (integrable_const 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h]
  have := distribution_G_add μ R
  linear_combination (1 - u) * this

/-- Pissarides, (2.49), p. 58, corrected: with capital `pxk` in a job of productivity `x`,
aggregate capital over the steady-state cross-section of employed jobs (labour force `L`) is
`K = L(1 − u)pk[G(R) + ∫_R^1 x dG(x)]`. -/
theorem eq_2_49_corrected {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {L R u p k : ℝ}
    (hu1 : u ≤ 1) :
    L * ∫ x, p * x * k ∂capital_crossSection μ R u =
      L * (1 - u) * p * k * (jd_G μ R + ∫ x in Set.Ioi R, x ∂μ) := by
  have hf : Integrable (fun x => p * x * k) μ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hint.const_mul (p * k)
  rw [capital_crossSection_integral hu1 hf]
  have e : ∫ x in Set.Ioi R, p * x * k ∂μ = p * k * ∫ x in Set.Ioi R, x ∂μ := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [e]
  ring

/-- Pissarides, (2.50), p. 58, corrected: aggregate output over the cross-section of employed
jobs is `Y = L(1 − u)pf(k)[G(R) + ∫_R^1 x dG(x)]`. -/
theorem eq_2_50_corrected {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {L R u p fk : ℝ}
    (hu1 : u ≤ 1) :
    L * ∫ x, p * x * fk ∂capital_crossSection μ R u =
      L * (1 - u) * p * fk * (jd_G μ R + ∫ x in Set.Ioi R, x ∂μ) :=
  eq_2_49_corrected hint hu1

/-- Pissarides, (2.49)–(2.50), p. 58, as printed: `K = L(1 − u)pk∫_R^1 x dG(x)` and
`Y = L(1 − u)pf(k)∫_R^1 x dG(x)` differ from the aggregates over the cross-section by
`L(1 − u)pkG(R)` (resp. `L(1 − u)pf(k)G(R)`), so they are wrong whenever `L, p, k > 0`,
`u < 1` and `G(R) > 0` (the jobs still at `x = 1` are omitted). -/
theorem eq_2_49_50_printed_false {μ : Measure ℝ} (hint : Integrable (fun s => s) μ)
    {L R u p k : ℝ} (hL : 0 < L) (hu1 : u < 1) (hp : 0 < p) (hk : 0 < k) (hG : 0 < jd_G μ R) :
    L * (1 - u) * p * k * ∫ x in Set.Ioi R, x ∂μ ≠
      L * ∫ x, p * x * k ∂capital_crossSection μ R u := by
  rw [eq_2_49_corrected hint hu1.le]
  intro h
  have : 0 < L * (1 - u) * p * k * jd_G μ R := by
    have : 0 < 1 - u := by linarith
    positivity
  nlinarith

/-- Pissarides, (2.49), p. 58, counterexample: with `G = ½δ_{1/2} + ½δ_1` and `R = 3/4`, every
employed job has `x = 1`, so `K = L(1 − u)pk`; the printed formula gives `L(1 − u)pk/2`. -/
theorem eq_2_49_counterexample {L u p k : ℝ} (hu1 : u ≤ 1) :
    L * ∫ x, p * x * k ∂capital_crossSection (distribution_twoPoint (1 / 2) (1 / 2)) (3 / 4) u =
        L * (1 - u) * p * k ∧
      L * (1 - u) * p * k *
        ∫ x in Set.Ioi (3 / 4), x ∂distribution_twoPoint (1 / 2) (1 / 2) =
          L * (1 - u) * p * k / 2 := by
  obtain ⟨-, -, hint, -, hG, -, -, hI, -⟩ := distribution_twoPoint_facts (a := 1 / 2) (w := 1 / 2)
    (R := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [eq_2_49_corrected hint hu1, hG, hI]; ring
  · rw [hI]; ring

end Pissarides.JobDestruction

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §2.5: out-of-steady-state dynamics (reduced form)

Pissarides, §2.5, pp. 59–63. The book asserts, without derivation ("an exercise not pursued
here", p. 60), that after an unanticipated parameter change `R`, `θ` and `w(x)` jump to their new
steady-state values. The full dynamics, with the cross-sectional distribution of productivity as
a state variable and the transversality argument behind the jump, are beyond the text and are
deferred. Here the book's assertion is a hypothesis (`R(t) = R′`, `θ(t) = θ′` for `t ≥ 0`), with a
proved instance (`dynamics_jump_instance`), and its reduced-form consequences are proved.

* `dynamics_destroyed`: starting from the steady-state cross-section of employed jobs
  (`capital_crossSection`), a new reservation productivity `R′ < 1` destroys at once the jobs on
  `(R, R′]`, of mass `(1 − u)[G(max(R, R′)) − G(R)]`.
* `dynamics_jump`, `dynamics_no_jump`, `dynamics_asymmetry`: if `R′ > R` the mass
  `[G(R′) − G(R)](1 − u)` is destroyed on impact; if `R′ ≤ R` nothing jumps (p. 60).
* `dynamics_u_path`: under the assertion, unemployment then follows (2.2) with job destruction
  rate `λG(R′)` and job-finding rate `θ′q(θ′)` from its post-impact value, converges to the new
  steady state, and the job creation rate converges to the new job destruction rate `λG(R′)`.
* `dynamics_ratio_mono`, `dynamics_impact_p_up`, `dynamics_impact_p_down`, `dynamics_impact_mps`,
  `dynamics_impact_mps_neg`: the impact responses of Figure 2.3 (pp. 61–63).

Correction (p. 60): the interval written "`(R′, R)`" (twice), with `R′ > R`, is `(R, R′)`.
-/

namespace Pissarides.JobDestruction

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, p. 60: starting from the steady-state cross-section of employed jobs, a new
reservation productivity `R′ < 1` (with `R < 1`) destroys at once the jobs with productivity at
most `R′`, of mass `(1 − u)[G(max(R, R′)) − G(R)]`. -/
theorem dynamics_destroyed (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hR' : R' < 1)
    (hu1 : u ≤ 1) :
    (capital_crossSection μ R u).real (Set.Iic R') =
      (1 - u) * (jd_G μ (max R R') - jd_G μ R) := by
  have hi : Integrable ((Set.Iic R').indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [← integral_indicator_one measurableSet_Iic, capital_crossSection_integral hu1 hi,
    setIntegral_indicator measurableSet_Iic]
  have h1 : (1 : ℝ) ∉ Set.Iic R' := by simp [hR']
  simp only [Set.indicator_of_notMem h1, mul_zero, zero_add, Pi.one_apply, integral_const,
    smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [Set.Ioi_inter_Iic]
  rcases le_total R R' with h | h
  · rw [max_eq_right h]
    have hU : Set.Iic R ∪ Set.Ioc R R' = Set.Iic R' := Set.Iic_union_Ioc_eq_Iic h
    have hD : Disjoint (Set.Iic R) (Set.Ioc R R') :=
      Set.disjoint_left.mpr fun x hx hx' => absurd hx (not_le.mpr hx'.1)
    have := measureReal_union hD measurableSet_Ioc (μ := μ)
    rw [hU] at this
    unfold jd_G
    rw [this]
    ring
  · rw [max_eq_left h, Set.Ioc_eq_empty (not_lt.mpr h)]
    simp

/-- Pissarides, p. 60: "Suppose that a parametric change increases the equilibrium reservation
productivity from `R` to some other value `R′`. ... the jobs with idiosyncratic productivity `x`
in the range `R ≤ x < R′` become unprofitable and close down. If initially the economy was in a
steady state, the set of jobs that close down has nontrivial mass `[G(R′) − G(R)](1 − u)`. The
job destruction flow and the unemployment rate immediately increase by this number": for
`R < R′ < 1` the destroyed mass is `(1 − u)[G(R′) − G(R)]`, and unemployment jumps to
`u + (1 − u)[G(R′) − G(R)]`. -/
theorem dynamics_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hRR : R < R')
    (hR' : R' < 1) (hu1 : u ≤ 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (1 - u) * (jd_G μ R' - jd_G μ R) ∧
      u + (capital_crossSection μ R u).real (Set.Iic R') =
        u + (jd_G μ R' - jd_G μ R) * (1 - u) := by
  rw [dynamics_destroyed μ hR' hu1, max_eq_right hRR.le]
  exact ⟨rfl, by ring⟩

/-- Pissarides, p. 60: "The jump in unemployment is asymmetric, in the sense that it does not
take place if the reservation productivity falls": for `R′ ≤ R` (and `R′ < 1`) no job of the
steady-state cross-section is destroyed on impact. -/
theorem dynamics_no_jump (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hRR : R' ≤ R)
    (hR' : R' < 1) (hu1 : u ≤ 1) : (capital_crossSection μ R u).real (Set.Iic R') = 0 := by
  rw [dynamics_destroyed μ hR' hu1, max_eq_left hRR, sub_self, mul_zero]

/-- Pissarides, pp. 60 and 63 ("there is an asymmetry in the behavior of the job destruction
rate, with a bigger initial jump when the change is positive"): for `u < 1` and `R′ < 1`, the
mass destroyed on impact is positive iff `R < R′` and `G(R) < G(R′)`. -/
theorem dynamics_asymmetry (μ : Measure ℝ) [IsProbabilityMeasure μ] {R R' u : ℝ} (hR' : R' < 1)
    (hu1 : u < 1) :
    0 < (capital_crossSection μ R u).real (Set.Iic R') ↔ R < R' ∧ jd_G μ R < jd_G μ R' := by
  rw [dynamics_destroyed μ hR' hu1.le]
  have hu : 0 < 1 - u := by linarith
  constructor
  · intro h
    have hG : jd_G μ R < jd_G μ (max R R') := by
      by_contra hc
      have hc' := not_lt.mp hc
      have := mul_nonpos_of_nonneg_of_nonpos hu.le
        (show jd_G μ (max R R') - jd_G μ R ≤ 0 by linarith)
      linarith
    rcases le_total R R' with h' | h'
    · rcases h'.lt_or_eq with h'' | h''
      · rw [max_eq_right h''.le] at hG; exact ⟨h'', hG⟩
      · rw [h'', max_self] at hG; exact absurd hG (lt_irrefl _)
    · rw [max_eq_left h'] at hG; exact absurd hG (lt_irrefl _)
  · rintro ⟨h1, h2⟩
    rw [max_eq_right h1.le]
    exact mul_pos hu (by linarith)

/-- Pissarides, pp. 59–60 (the reduced form of the dynamics): under the book's assertion that `R`
and `θ` are at their new steady-state values `R′`, `θ′` for all `t ≥ 0`, unemployment follows
(2.2), `u̇ = λG(R′)(1 − u) − θ′q(θ′)u`, from its post-impact value; then
`u(t) = u* + (u(0) − u*)e^{−(λG(R′) + θ′q(θ′))t}`, `u(t) → u* = λG(R′)/(λG(R′) + θ′q(θ′))`, and the
job creation rate `θ′q(θ′)u(t)/(1 − u(t))` converges to the job destruction rate `λG(R′)`
("Slower dynamic adjustments in unemployment follow this jump ... according to equation
(2.2)"). -/
theorem dynamics_u_path (μ : Measure ℝ) {q Rp θp u : ℝ → ℝ} {lam R' θ' : ℝ}
    (hlG : 0 < lam * jd_G μ R') (hf : 0 < θ' * q θ')
    (hjump : ∀ t, 0 ≤ t → Rp t = R' ∧ θp t = θ')
    (hu : ∀ t, 0 ≤ t → HasDerivAt u
      (lam * jd_G μ (Rp t) * (1 - u t) - θp t * q (θp t) * u t) t) :
    (∀ t, 0 ≤ t → u t = lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') +
      (u 0 - lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ')) *
        Real.exp (-(lam * jd_G μ R' + θ' * q θ') * t)) ∧
      Tendsto u atTop (𝓝 (lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ'))) ∧
      Tendsto (fun t => θ' * q θ' * u t / (1 - u t)) atTop (𝓝 (lam * jd_G μ R')) := by
  have hu' : ∀ t, 0 ≤ t → HasDerivAt u
      (lam * jd_G μ R' * (1 - u t) - θ' * q θ' * u t) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hjump t ht
    have := hu t ht
    rw [h1, h2] at this
    exact this
  have hs : lam * jd_G μ R' + θ' * q θ' ≠ 0 := by linarith
  have hconv := (eq_2_2_converges (GR := jd_G μ R') hlG hf hu').1
  refine ⟨fun t ht => eq_2_2_unique hs hu' ht, hconv, ?_⟩
  set us := lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') with hus
  have hus1 : 1 - us ≠ 0 := by
    have := (eq_2_3 (u := 0) hlG hf).2.2
    rw [← hus] at this
    linarith
  have hlim := (hconv.const_mul (θ' * q θ')).div (tendsto_const_nhds.sub hconv) hus1
  have e : θ' * q θ' * us / (1 - us) = lam * jd_G μ R' := by
    rw [div_eq_iff hus1, hus]
    field_simp
    ring
  rw [e] at hlim
  exact hlim

/-- Pissarides, pp. 59–60 (the assertion of `dynamics_u_path` has an instance): if `(R′, θ′)` is
an equilibrium (2.14)–(2.15) with `λG(R′) + θ′q(θ′) ≠ 0`, then for any post-impact unemployment
`u₁` the constant paths `R(t) = R′`, `θ(t) = θ′` satisfy (2.14)–(2.15) at every `t ≥ 0`, and the
solution of (2.2) from `u₁` satisfies all hypotheses of `dynamics_u_path`. -/
theorem dynamics_jump_instance (μ : Measure ℝ) {q : ℝ → ℝ} {r lam β p c z R' θ' u₁ : ℝ}
    (hs : lam * jd_G μ R' + θ' * q θ' ≠ 0) (hC : equilibrium_JC q r lam β c R' θ')
    (hD : equilibrium_JD μ r lam β p c z R' θ') :
    ∃ Rp θp u : ℝ → ℝ, (∀ t, 0 ≤ t → Rp t = R' ∧ θp t = θ') ∧
      (∀ t, 0 ≤ t → equilibrium_JC q r lam β c (Rp t) (θp t) ∧
        equilibrium_JD μ r lam β p c z (Rp t) (θp t)) ∧ u 0 = u₁ ∧
      ∀ t, 0 ≤ t → HasDerivAt u (lam * jd_G μ (Rp t) * (1 - u t) - θp t * q (θp t) * u t) t := by
  refine ⟨fun _ => R', fun _ => θ', fun s => lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ') +
    (u₁ - lam * jd_G μ R' / (lam * jd_G μ R' + θ' * q θ')) *
      Real.exp (-(lam * jd_G μ R' + θ' * q θ') * s),
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨hC, hD⟩, by simp, fun t _ => ?_⟩
  exact eq_2_2_solution lam (jd_G μ R') (θ' * q θ') u₁ t hs

/-- Pissarides, p. 61 (the job creation rate at given employment): `u ↦ u/(1 − u)` is strictly
increasing on `(−∞, 1)`, so for `0 ≤ f ≤ f′` and `0 ≤ u ≤ u′ < 1`,
`fu/(1 − u) ≤ f′u′/(1 − u′)`. -/
theorem dynamics_ratio_mono {f f' u u' : ℝ} (hf : 0 ≤ f) (hff : f ≤ f') (hu : 0 ≤ u)
    (huu : u ≤ u') (hu' : u' < 1) : f * u / (1 - u) ≤ f' * u' / (1 - u') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : f * u ≤ f' * u' := mul_le_mul hff huu hu (by linarith)
  have h2 : 0 ≤ f' * u' := by nlinarith
  nlinarith

/-- Pissarides, p. 61 and Figure 2.3, panel a (a rise in `p`): `R` falls to `R′ ≤ R` and the
job-finding rate rises from `f = θq(θ)` to `f′ = θ′q(θ′) > f`. On impact no jobs are destroyed, the
job destruction rate does not rise, `λG(R′) ≤ λG(R)`, and the job creation rate at the given
`u ∈ (0, 1)` jumps up, `fu/(1 − u) < f′u/(1 − u)` ("from its initial value A to a new value B");
starting from the old steady state, the new steady-state unemployment is lower. -/
theorem dynamics_impact_p_up (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R' ≤ R) (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1) (hf : 0 < f)
    (hff : f < f') (hlG : 0 < lam * jd_G μ R)
    (hss : u = lam * jd_G μ R / (lam * jd_G μ R + f)) :
    (capital_crossSection μ R u).real (Set.Iic R') = 0 ∧ lam * jd_G μ R' ≤ lam * jd_G μ R ∧
      f * u / (1 - u) < f' * u / (1 - u) ∧
      lam * jd_G μ R' / (lam * jd_G μ R' + f') < u := by
  have hG : lam * jd_G μ R' ≤ lam * jd_G μ R :=
    mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam
  have hG' : 0 ≤ lam * jd_G μ R' := mul_nonneg hlam (jd_G_mem μ R').1
  refine ⟨dynamics_no_jump μ hRR hR' hu1.le, hG,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith), ?_⟩
  rw [hss, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Pissarides, pp. 61–62 and Figure 2.3, panel b (a fall in `p`): `R` rises to `R′ ∈ (R, 1)`
and the job-finding rate falls to `f′`. On impact the mass `[G(R′) − G(R)](1 − u)` is destroyed
and unemployment jumps to `u₁ = u + [G(R′) − G(R)](1 − u) ≥ u`; the job destruction rate then
stays at `λG(R′) ≥ λG(R)`; and because `u₁ ≥ u` the job creation rate `f′u₁/(1 − u₁)` "does not
fall by the full amount that would have fallen at given `u`" (when `G(R′) < 1`). -/
theorem dynamics_impact_p_down (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R < R') (hR' : R' < 1) (hu0 : 0 ≤ u) (hu1 : u < 1) (hf' : 0 ≤ f')
    (hG1 : jd_G μ R' < 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (jd_G μ R' - jd_G μ R) * (1 - u) ∧
    u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) ∧ u + (jd_G μ R' - jd_G μ R) * (1 - u) < 1 ∧
      lam * jd_G μ R ≤ lam * jd_G μ R' ∧
      f' * u / (1 - u) ≤ f' * (u + (jd_G μ R' - jd_G μ R) * (1 - u)) /
        (1 - (u + (jd_G μ R' - jd_G μ R) * (1 - u))) := by
  have hGG := jd_G_mono μ hRR.le
  have hG0 := (jd_G_mem μ R).1
  have h1 : u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) := by nlinarith
  have h2 : u + (jd_G μ R' - jd_G μ R) * (1 - u) < 1 := by nlinarith
  refine ⟨?_, h1, h2, mul_le_mul_of_nonneg_left hGG hlam,
    dynamics_ratio_mono hf' le_rfl hu0 h1 h2⟩
  rw [(dynamics_jump μ hRR hR' hu1.le).1]
  ring

/-- Pissarides, pp. 61–63 (a mean-preserving spread): "After the spread, both the reservation
productivity and market tightness increase. On impact, a mass of jobs is destroyed ... the job
creation rate first rises": with `R < R′ < 1`, `f < f′`, `G(R′) < 1`, unemployment rises on impact
to `u₁ ≥ u`, the job destruction rate does not fall, and the job creation rate rises,
`fu/(1 − u) < f′u₁/(1 − u₁)`. -/
theorem dynamics_impact_mps (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R < R') (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1) (hf : 0 ≤ f)
    (hff : f < f') (hG1 : jd_G μ R' < 1) :
    (capital_crossSection μ R u).real (Set.Iic R') = (jd_G μ R' - jd_G μ R) * (1 - u) ∧
    u ≤ u + (jd_G μ R' - jd_G μ R) * (1 - u) ∧ lam * jd_G μ R ≤ lam * jd_G μ R' ∧
      f * u / (1 - u) < f' * (u + (jd_G μ R' - jd_G μ R) * (1 - u)) /
        (1 - (u + (jd_G μ R' - jd_G μ R) * (1 - u))) := by
  obtain ⟨h0, h1, h2, h3, -⟩ :=
    dynamics_impact_p_down μ hlam hRR hR' hu0.le hu1 (hf.trans hff.le) hG1
  refine ⟨h0, h1, h3, lt_of_lt_of_le ?_ (dynamics_ratio_mono (hf.trans hff.le) le_rfl hu0.le h1 h2)⟩
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith)

/-- Pissarides, p. 63: "If the distribution of idiosyncratic productivities takes a negative
mean-preserving spread both the job destruction and job creation rates fall": with `R′ ≤ R`,
`R′ < 1` and `f′ < f`, nothing is destroyed on impact, `λG(R′) ≤ λG(R)`, and the job creation
rate at the given `u ∈ (0, 1)` falls. -/
theorem dynamics_impact_mps_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] {lam R R' u f f' : ℝ}
    (hlam : 0 ≤ lam) (hRR : R' ≤ R) (hR' : R' < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hff : f' < f) :
    (capital_crossSection μ R u).real (Set.Iic R') = 0 ∧ lam * jd_G μ R' ≤ lam * jd_G μ R ∧
      f' * u / (1 - u) < f * u / (1 - u) :=
  ⟨dynamics_no_jump μ hRR hR' hu1.le, mul_le_mul_of_nonneg_left (jd_G_mono μ hRR) hlam,
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hff hu0) (by linarith)⟩

end Pissarides.JobDestruction

set_option linter.style.longLine false
#print axioms Pissarides.JobDestruction.distribution_ae_le_one
#print axioms Pissarides.JobDestruction.distribution_G_add
#print axioms Pissarides.JobDestruction.distribution_Phi_eq_zero
#print axioms Pissarides.JobDestruction.distribution_Phi_of_nonpos
#print axioms Pissarides.JobDestruction.distribution_G_of_neg
#print axioms Pissarides.JobDestruction.distribution_G_of_one_le
#print axioms Pissarides.JobDestruction.eq_2_29
#print axioms Pissarides.JobDestruction.distribution_int_one_sub
#print axioms Pissarides.JobDestruction.distribution_Phi_le
#print axioms Pissarides.JobDestruction.distribution_eq_2_28_pos
#print axioms Pissarides.JobDestruction.distribution_D_gap
#print axioms Pissarides.JobDestruction.distribution_D_strictMono
#print axioms Pissarides.JobDestruction.distribution_D_le
#print axioms Pissarides.JobDestruction.distribution_dirac_Phi
#print axioms Pissarides.JobDestruction.distribution_dirac_G
#print axioms Pissarides.JobDestruction.distribution_dirac_facts
#print axioms Pissarides.JobDestruction.distribution_twoPoint
#print axioms Pissarides.JobDestruction.distribution_twoPoint_isProb
#print axioms Pissarides.JobDestruction.distribution_twoPoint_integral
#print axioms Pissarides.JobDestruction.distribution_twoPoint_setIntegral
#print axioms Pissarides.JobDestruction.distribution_twoPoint_facts
#print axioms Pissarides.JobDestruction.eq_2_6
#print axioms Pissarides.JobDestruction.values_J_affine
#print axioms Pissarides.JobDestruction.eq_2_1
#print axioms Pissarides.JobDestruction.eq_2_8
#print axioms Pissarides.JobDestruction.eq_2_9
#print axioms Pissarides.JobDestruction.values_int_W
#print axioms Pissarides.JobDestruction.values_wage_gen
#print axioms Pissarides.JobDestruction.eq_2_10
#print axioms Pissarides.JobDestruction.values_private_efficiency
#print axioms Pissarides.JobDestruction.values_W_lt_U
#print axioms Pissarides.JobDestruction.values_W_R_eq_U
#print axioms Pissarides.JobDestruction.values_eq_2_11_gen
#print axioms Pissarides.JobDestruction.eq_2_11
#print axioms Pissarides.JobDestruction.values_eq_2_12_gen
#print axioms Pissarides.JobDestruction.eq_2_12
#print axioms Pissarides.JobDestruction.values_int_J
#print axioms Pissarides.JobDestruction.eq_2_13
#print axioms Pissarides.JobDestruction.eq_2_14
#print axioms Pissarides.JobDestruction.eq_2_15
#print axioms Pissarides.JobDestruction.values_solution_exists
#print axioms Pissarides.JobDestruction.eq_2_2_solution
#print axioms Pissarides.JobDestruction.eq_2_2_unique
#print axioms Pissarides.JobDestruction.eq_2_2_converges
#print axioms Pissarides.JobDestruction.eq_2_3
#print axioms Pissarides.JobDestruction.flows_rates
#print axioms Pissarides.JobDestruction.flows_rate_G_mono
#print axioms Pissarides.JobDestruction.flows_job_duration
#print axioms Pissarides.JobDestruction.flows_beveridge_effects
#print axioms Pissarides.JobDestruction.flows_beveridge_downward
#print axioms Pissarides.JobDestruction.equilibrium_JC
#print axioms Pissarides.JobDestruction.equilibrium_JD
#print axioms Pissarides.JobDestruction.equilibrium_JD_iff
#print axioms Pissarides.JobDestruction.equilibrium_JC_slope
#print axioms Pissarides.JobDestruction.equilibrium_JD_slope
#print axioms Pissarides.JobDestruction.equilibrium_unique
#print axioms Pissarides.JobDestruction.equilibrium_R_lt_one
#print axioms Pissarides.JobDestruction.equilibrium_R_pos
#print axioms Pissarides.JobDestruction.equilibrium_exists
#print axioms Pissarides.JobDestruction.equilibrium_existsUnique
#print axioms Pissarides.JobDestruction.equilibrium_cd
#print axioms Pissarides.JobDestruction.equilibrium_labourHoarding
#print axioms Pissarides.JobDestruction.equilibrium_optionValue
#print axioms Pissarides.JobDestruction.equilibrium_D_compare
#print axioms Pissarides.JobDestruction.equilibrium_R_z
#print axioms Pissarides.JobDestruction.equilibrium_R_p
#print axioms Pissarides.JobDestruction.equilibrium_R_beta
#print axioms Pissarides.JobDestruction.equilibrium_R_r
#print axioms Pissarides.JobDestruction.equilibrium_R_lam
#print axioms Pissarides.JobDestruction.equilibrium_theta_of_cost
#print axioms Pissarides.JobDestruction.equilibrium_JC_p
#print axioms Pissarides.JobDestruction.equilibrium_JC_beta
#print axioms Pissarides.JobDestruction.equilibrium_JC_discount
#print axioms Pissarides.JobDestruction.equilibrium_JC_mismatch
#print axioms Pissarides.JobDestruction.equilibrium_condMean
#print axioms Pissarides.JobDestruction.eq_2_17
#print axioms Pissarides.JobDestruction.eq_2_18
#print axioms Pissarides.JobDestruction.equilibrium_eq_2_18_rho
#print axioms Pissarides.JobDestruction.eq_2_19
#print axioms Pissarides.JobDestruction.equilibrium_eq_2_19_p_free
#print axioms Pissarides.JobDestruction.equilibrium_eq_2_19_slope
#print axioms Pissarides.JobDestruction.equilibrium_eq_2_19_slope_false
#print axioms Pissarides.JobDestruction.statics_JD_shift_gen
#print axioms Pissarides.JobDestruction.statics_JD_shift
#print axioms Pissarides.JobDestruction.statics_p
#print axioms Pissarides.JobDestruction.statics_z
#print axioms Pissarides.JobDestruction.eq_2_20
#print axioms Pissarides.JobDestruction.statics_additive
#print axioms Pissarides.JobDestruction.statics_mismatch
#print axioms Pissarides.JobDestruction.statics_rho
#print axioms Pissarides.JobDestruction.statics_rho_instance
#print axioms Pissarides.JobDestruction.shifts_Phi_hasDerivAt
#print axioms Pissarides.JobDestruction.shifts_cost_hasDerivAt
#print axioms Pissarides.JobDestruction.eq_2_21_23
#print axioms Pissarides.JobDestruction.eq_2_24_25
#print axioms Pissarides.JobDestruction.shifts_linear
#print axioms Pissarides.JobDestruction.eq_2_27
#print axioms Pissarides.JobDestruction.eq_2_28
#print axioms Pissarides.JobDestruction.shifts_theta_pos
#print axioms Pissarides.JobDestruction.eq_2_30
#print axioms Pissarides.JobDestruction.eq_2_31
#print axioms Pissarides.JobDestruction.shifts_R_pos
#print axioms Pissarides.JobDestruction.shifts_JD_shift
#print axioms Pissarides.JobDestruction.shifts_JD_shift_counterexample
#print axioms Pissarides.JobDestruction.shifts_condMean_ge
#print axioms Pissarides.JobDestruction.shifts_JC_h
#print axioms Pissarides.JobDestruction.shifts_instance
#print axioms Pissarides.JobDestruction.eq_2_32_33
#print axioms Pissarides.JobDestruction.parameters_r_theta_neg
#print axioms Pissarides.JobDestruction.eq_2_34
#print axioms Pissarides.JobDestruction.parameters_eq_2_34_cases
#print axioms Pissarides.JobDestruction.eq_2_35_36
#print axioms Pissarides.JobDestruction.eq_2_37
#print axioms Pissarides.JobDestruction.eq_2_38
#print axioms Pissarides.JobDestruction.parameters_lam_theta_neg
#print axioms Pissarides.JobDestruction.parameters_lam_R_neg
#print axioms Pissarides.JobDestruction.eq_2_39_40
#print axioms Pissarides.JobDestruction.parameters_beta_signs
#print axioms Pissarides.JobDestruction.eq_2_41
#print axioms Pissarides.JobDestruction.parameters_beta_identity
#print axioms Pissarides.JobDestruction.parameters_phi_lt
#print axioms Pissarides.JobDestruction.parameters_beta_max
#print axioms Pissarides.JobDestruction.parameters_beta_max_cd
#print axioms Pissarides.JobDestruction.parameters_instance_r
#print axioms Pissarides.JobDestruction.parameters_instance_lam
#print axioms Pissarides.JobDestruction.parameters_instance_beta
#print axioms Pissarides.JobDestruction.eq_2_42
#print axioms Pissarides.JobDestruction.eq_2_43
#print axioms Pissarides.JobDestruction.eq_2_44
#print axioms Pissarides.JobDestruction.eq_2_45
#print axioms Pissarides.JobDestruction.eq_2_46
#print axioms Pissarides.JobDestruction.eq_2_47
#print axioms Pissarides.JobDestruction.eq_2_48
#print axioms Pissarides.JobDestruction.capital_JCJD_iff
#print axioms Pissarides.JobDestruction.capital_existsUnique
#print axioms Pissarides.JobDestruction.capital_crossSection
#print axioms Pissarides.JobDestruction.capital_stationary_iff
#print axioms Pissarides.JobDestruction.capital_crossSection_integral
#print axioms Pissarides.JobDestruction.capital_crossSection_mass
#print axioms Pissarides.JobDestruction.eq_2_49_corrected
#print axioms Pissarides.JobDestruction.eq_2_50_corrected
#print axioms Pissarides.JobDestruction.eq_2_49_50_printed_false
#print axioms Pissarides.JobDestruction.eq_2_49_counterexample
#print axioms Pissarides.JobDestruction.dynamics_destroyed
#print axioms Pissarides.JobDestruction.dynamics_jump
#print axioms Pissarides.JobDestruction.dynamics_no_jump
#print axioms Pissarides.JobDestruction.dynamics_asymmetry
#print axioms Pissarides.JobDestruction.dynamics_u_path
#print axioms Pissarides.JobDestruction.dynamics_jump_instance
#print axioms Pissarides.JobDestruction.dynamics_ratio_mono
#print axioms Pissarides.JobDestruction.dynamics_impact_p_up
#print axioms Pissarides.JobDestruction.dynamics_impact_p_down
#print axioms Pissarides.JobDestruction.dynamics_impact_mps
#print axioms Pissarides.JobDestruction.dynamics_impact_mps_neg
