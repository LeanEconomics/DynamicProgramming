import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import AdditionalApplications.ContinuationValues
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Module
import AKMMFrictionalLaborMarkets.Lake
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.Data.Matrix.Mul
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Nonnegative random variables (LS §6.2.1, pp. 158–159)

A random variable `p` with c.d.f. `F(P) = Prob{p ≤ P}` and values in `[0, B]` is a probability
measure `μ` on `ℝ` with `μ`-almost every point in `[0, B]`; its c.d.f. is `lsCdf μ`.

* (6.2.2): `Ep = ∫₀ᴮ [1 − F(p)] dp = B − ∫₀ᴮ F(p) dp` (`eq_6_2_2`), from a layer-cake formula for
  any `[0, B]`-valued function (`nrv_integral_eq`).
* (6.2.3)–(6.2.4): for `n` independent draws the maximum has c.d.f. `Fⁿ`
  (`nrv_maxDraw_cdf`), so `Mₙ = E max(p₁, …, pₙ) = B − ∫₀ᴮ F(p)ⁿ dp` (`eq_6_2_4`, `eq_6_2_3`),
  and `Mₙ` is increasing in `n` (`nrv_Mn_mono`).

Departure: the text computes `Prob{max(p₁, p₂) < p} = F(p)²`. With `F(P) = Prob{p ≤ P}` this needs
`≤`: with an atom it fails (`nrv_strict_event_counterexample`). The book's formulas (6.2.3)–(6.2.4)
are nevertheless right, and are proved here with the event `{max ≤ p}`.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set

/-- The c.d.f. `F(P) = Prob{p ≤ P}` of a measure on `ℝ`. -/
noncomputable def lsCdf (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

theorem lsCdf_mono (μ : Measure ℝ) [IsFiniteMeasure μ] : Monotone (lsCdf μ) := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.2 h)

theorem lsCdf_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ lsCdf μ x := measureReal_nonneg

theorem lsCdf_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : lsCdf μ x ≤ 1 :=
  measureReal_le_one

/-- The layer-cake formula on `[0, B]`: if `0 ≤ f ≤ B` almost everywhere, then
`∫ f = ∫₀ᴮ μ{f > t} dt = B − ∫₀ᴮ μ{f ≤ t} dt`. -/
theorem nrv_integral_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB0 : 0 ≤ B) (hfB : ∀ᵐ x ∂μ, f x ∈ Icc 0 B) :
    ∫ x, f x ∂μ = ∫ t in (0)..B, μ.real {x | t < f x} ∧
      ∫ x, f x ∂μ = B - ∫ t in (0)..B, μ.real {x | f x ≤ t} := by
  have hint : Integrable f μ := by
    refine Integrable.mono' (integrable_const B) hf.aestronglyMeasurable ?_
    filter_upwards [hfB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hnn : 0 ≤ᵐ[μ] f := by filter_upwards [hfB] with x hx using hx.1
  have hle : f ≤ᵐ[μ] fun _ => B := by filter_upwards [hfB] with x hx using hx.2
  have h1 : ∫ x, f x ∂μ = ∫ t in (0)..B, μ.real {x | t < f x} := by
    rw [hint.integral_eq_integral_Ioc_meas_le hnn hle, intervalIntegral.integral_of_le hB0]
    refine integral_congr_ae ?_
    have hae := meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc 0 B)) f
    filter_upwards [hae] with t ht
    simp only [measureReal_def]
    rw [ht]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hcompl : ∀ t, μ.real {x | t < f x} = 1 - μ.real {x | f x ≤ t} := fun t => by
    have hm : MeasurableSet {x | f x ≤ t} := measurableSet_le hf measurable_const
    have : {x | t < f x} = {x | f x ≤ t}ᶜ := by ext x; simp
    rw [this, probReal_compl_eq_one_sub hm]
  simp_rw [hcompl]
  have hmono : Monotone fun t => μ.real {x | f x ≤ t} := fun s t hst =>
    measureReal_mono fun x hx => le_trans (show f x ≤ s from hx) hst
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hmono.intervalIntegrable)]
  simp

/-- **(6.2.2)** (LS, p. 158): for a random variable with values in `[0, B]`,
`Ep = ∫₀ᴮ [1 − F(p)] dp = B − ∫₀ᴮ F(p) dp`. -/
theorem eq_6_2_2 {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
    ∫ x, x ∂μ = ∫ t in (0)..B, (1 - lsCdf μ t) ∧ ∫ x, x ∂μ = B - ∫ t in (0)..B, lsCdf μ t := by
  obtain ⟨h1, h2⟩ := nrv_integral_eq (μ := μ) measurable_id hB0 hB
  refine ⟨?_, h2⟩
  change ∫ x, id x ∂μ = _
  rw [h1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have : {x : ℝ | t < id x} = (Iic t)ᶜ := by ext x; simp
  simp only [this, lsCdf]
  rw [probReal_compl_eq_one_sub measurableSet_Iic]

/-- The maximum `max(p₁, …, pₙ)` of `n ≥ 1` draws. -/
noncomputable def maxDraw {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) x

theorem measurable_maxDraw {n : ℕ} (hn : 0 < n) : Measurable (maxDraw hn) := by
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n)))
    (f := fun i (x : Fin n → ℝ) => x i)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) (fun i _ => measurable_pi_apply i)
  convert h using 1
  funext x
  rw [maxDraw, Finset.sup'_apply]

/-- (6.2.3)–(6.2.4) (LS, p. 159): for `n` independent draws from `F`,
`Prob{max(p₁, …, pₙ) ≤ p} = F(p)ⁿ`. -/
theorem nrv_maxDraw_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {x | maxDraw hn x ≤ t} = lsCdf μ t ^ n := by
  have : {x | maxDraw hn x ≤ t} = Set.pi univ fun _ : Fin n => Iic t := by
    ext x
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
    exact ⟨fun h i => (Finset.le_sup' x (Finset.mem_univ i)).trans h,
      fun h => Finset.sup'_le _ _ fun i _ => h i⟩
  rw [this, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp [lsCdf, measureReal_def]

/-- **(6.2.4)** (LS, p. 159): `Mₙ = E max(p₁, …, pₙ) = B − ∫₀ᴮ F(p)ⁿ dp`. -/
theorem eq_6_2_4 {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, x ∈ Icc 0 B) {n : ℕ} (hn : 0 < n) :
    ∫ x, maxDraw hn x ∂(Measure.pi fun _ : Fin n => μ) = B - ∫ t in (0)..B, lsCdf μ t ^ n := by
  have hall : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), ∀ i, x i ∈ Icc 0 B := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually hB
  have hfB : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), maxDraw hn x ∈ Icc 0 B := by
    filter_upwards [hall] with x hx
    refine ⟨(hx ⟨0, hn⟩).1.trans (Finset.le_sup' x (Finset.mem_univ _)), ?_⟩
    exact Finset.sup'_le _ _ fun i _ => (hx i).2
  rw [(nrv_integral_eq (measurable_maxDraw hn) hB0 hfB).2]
  simp_rw [nrv_maxDraw_cdf μ hn]

/-- **(6.2.3)** (LS, p. 159): `E max(p₁, p₂) = B − ∫₀ᴮ F(p)² dp`. -/
theorem eq_6_2_3 {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, x ∈ Icc 0 B) :
    ∫ x, maxDraw two_pos x ∂(Measure.pi fun _ : Fin 2 => μ) = B - ∫ t in (0)..B, lsCdf μ t ^ 2 :=
  eq_6_2_4 hB0 hB two_pos

/-- LS, p. 159: `Mₙ` is increasing in the number of draws `n`, since `Fⁿ⁺¹ ≤ Fⁿ`. -/
theorem nrv_Mn_mono {μ : Measure ℝ} [IsProbabilityMeasure μ] {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, x ∈ Icc 0 B) {n : ℕ} (hn : 0 < n) :
    ∫ x, maxDraw hn x ∂(Measure.pi fun _ : Fin n => μ) ≤
      ∫ x, maxDraw (Nat.succ_pos n) x ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  rw [eq_6_2_4 hB0 hB hn, eq_6_2_4 hB0 hB (Nat.succ_pos n)]
  have hm : ∀ k : ℕ, Monotone fun t => lsCdf μ t ^ k := fun k s t hst =>
    pow_le_pow_left₀ (lsCdf_nonneg μ s) (lsCdf_mono μ hst) k
  have : ∫ t in (0)..B, lsCdf μ t ^ (n + 1) ≤ ∫ t in (0)..B, lsCdf μ t ^ n :=
    intervalIntegral.integral_mono_on hB0 ((hm _).intervalIntegrable) ((hm _).intervalIntegrable)
      fun t _ => pow_le_pow_of_le_one (lsCdf_nonneg μ t) (lsCdf_le_one μ t) (Nat.le_succ n)
  linarith

/-- Correction (LS, p. 158): `Prob{p₁ < p ∧ p₂ < p} = F(p)²` fails with an atom: for `p ≡ 1`
and `p = 1` the left side is `0` and `F(1)² = 1`. -/
theorem nrv_strict_event_counterexample :
    (Measure.pi fun _ : Fin 2 => Measure.dirac (1 : ℝ)).real {x | ∀ i, x i < 1} = 0 ∧
      lsCdf (Measure.dirac (1 : ℝ)) 1 ^ 2 = 1 := by
  constructor
  · have : {x : Fin 2 → ℝ | ∀ i, x i < 1} = Set.pi univ fun _ => Iio 1 := by ext x; simp
    rw [this, measureReal_def, Measure.pi_pi]
    simp
  · simp [lsCdf, measureReal_def]

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Mean-preserving spreads (LS §6.2.2, pp. 159–161)

Distributions on `[0, B]` are compared through their c.d.f.s `F(θ, r₁)`, `F(θ, r₂)`, here two
functions `F₁ F₂ : ℝ → ℝ`.

* (i) identical means (`IdenticalMeans`), (ii) the single-crossing property as printed
  (`SingleCrossing`), (iii) `∫₀ʸ [F₂ − F₁] ≥ 0` (`IntegralCondition`); a mean-preserving spread
  is (i) and (iii) (`IsMPSCdf`).
* (i) and (ii) imply (iii) (`mps_iii_of_i_ii`).
* Footnote 2: (i) and (iii) define a transitive order (`mps_trans`), but (i) and (ii) do not:
  three step c.d.f.s with `F₂` a single-crossing spread of `F₁` and `F₃` of `F₂`, while `F₃` and
  `F₁` cross twice, so (ii) fails even in the weakest form (`footnote_2`).
* (iv)–(v), the differential versions of Diamond and Stiglitz: if `r ↦ ∫₀ʸ F(θ, r) dθ` has
  derivative `∫₀ʸ F_r(θ, r) dθ`, then (iv) and (v) make every increment `r₁ ≤ r₂` a
  mean-preserving spread (`mps_of_iv_v`); the mixture family `(1 − r)F₁ + rF₂` is an instance
  (`mps_mixture_iv_v`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set

/-- (i) (LS, p. 159): identical means, `∫₀ᴮ [F(θ, r₁) − F(θ, r₂)] dθ = 0`. -/
def IdenticalMeans (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∫ θ in (0)..B, (F₁ θ - F₂ θ) = 0

/-- (ii) (LS, p. 159), as printed: there is `0 < θ̂ < B` with `F(θ, r₂) − F(θ, r₁) ≤ 0` for
`θ ≥ θ̂` and `≥ 0` for `θ ≤ θ̂` (on `[0, B]`). -/
def SingleCrossing (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ θh, 0 < θh ∧ θh < B ∧ (∀ θ ∈ Icc 0 B, θh ≤ θ → F₂ θ - F₁ θ ≤ 0) ∧
    ∀ θ ∈ Icc 0 B, θ ≤ θh → 0 ≤ F₂ θ - F₁ θ

/-- The weakest form of (ii): a sign change at `θ̂` with nothing required at `θ̂` itself. -/
def WeakSingleCrossing (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ θh, (∀ θ ∈ Icc 0 B, θh < θ → F₂ θ - F₁ θ ≤ 0) ∧ ∀ θ ∈ Icc 0 B, θ < θh → 0 ≤ F₂ θ - F₁ θ

/-- (iii) (LS, p. 160): `∫₀ʸ [F(θ, r₂) − F(θ, r₁)] dθ ≥ 0` for `0 ≤ y ≤ B`. -/
def IntegralCondition (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ y ∈ Icc 0 B, 0 ≤ ∫ θ in (0)..y, (F₂ θ - F₁ θ)

/-- LS, p. 160: `F₂` is obtained from `F₁` by a mean-preserving spread, (i) and (iii). -/
def IsMPSCdf (F₁ F₂ : ℝ → ℝ) (B : ℝ) : Prop :=
  IdenticalMeans F₁ F₂ B ∧ IntegralCondition F₁ F₂ B

/-- LS, p. 160: properties (i) and (ii) imply property (iii). -/
theorem mps_iii_of_i_ii {F₁ F₂ : ℝ → ℝ} {B : ℝ} (h₁ : IntervalIntegrable F₁ volume 0 B)
    (h₂ : IntervalIntegrable F₂ volume 0 B) (hi : IdenticalMeans F₁ F₂ B)
    (hii : SingleCrossing F₁ F₂ B) : IntegralCondition F₁ F₂ B := by
  obtain ⟨θh, hθ0, hθB, hge, hle⟩ := hii
  intro y hy
  have hD : IntervalIntegrable (fun θ => F₂ θ - F₁ θ) volume 0 B := h₂.sub h₁
  have hsub : ∀ a b, a ∈ uIcc 0 B → b ∈ uIcc 0 B →
      IntervalIntegrable (fun θ => F₂ θ - F₁ θ) volume a b := fun a b ha hb =>
    hD.mono_set (uIcc_subset_uIcc ha hb)
  have hB0 : 0 ≤ B := hθ0.le.trans hθB.le
  have hy' : y ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact hy
  have h0 : (0 : ℝ) ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact ⟨le_rfl, hB0⟩
  have hBm : B ∈ uIcc 0 B := by rw [uIcc_of_le hB0]; exact ⟨hB0, le_rfl⟩
  rcases le_total y θh with hyθ | hyθ
  · exact intervalIntegral.integral_nonneg hy.1 fun θ hθ =>
      hle θ ⟨hθ.1, hθ.2.trans hy.2⟩ (hθ.2.trans hyθ)
  · have htot : ∫ θ in (0)..B, (F₂ θ - F₁ θ) = 0 := by
      have : ∫ θ in (0)..B, (F₂ θ - F₁ θ) = -∫ θ in (0)..B, (F₁ θ - F₂ θ) := by
        rw [← intervalIntegral.integral_neg]
        congr 1
        funext θ
        ring
      rw [this, hi, neg_zero]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hsub 0 y h0 hy')
      (hsub y B hy' hBm)
    have htail : ∫ θ in y..B, (F₂ θ - F₁ θ) ≤ 0 := by
      have := intervalIntegral.integral_nonneg (μ := volume) (f := fun θ => -(F₂ θ - F₁ θ))
        hy.2 fun θ hθ =>
        neg_nonneg.2 (hge θ ⟨hy.1.trans hθ.1, hθ.2⟩ (hyθ.trans hθ.1))
      rw [intervalIntegral.integral_neg] at this
      linarith
    linarith

/-- LS, p. 160, footnote 2: a mean-preserving spread in the sense of (i) and (iii) is a
transitive relation. -/
theorem mps_trans {F₁ F₂ F₃ : ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (h₁ : IntervalIntegrable F₁ volume 0 B) (h₂ : IntervalIntegrable F₂ volume 0 B)
    (h₃ : IntervalIntegrable F₃ volume 0 B) (h12 : IsMPSCdf F₁ F₂ B) (h23 : IsMPSCdf F₂ F₃ B) :
    IsMPSCdf F₁ F₃ B := by
  have hsub : ∀ {G : ℝ → ℝ}, IntervalIntegrable G volume 0 B → ∀ y ∈ Icc 0 B,
      IntervalIntegrable G volume 0 y := fun hG y hy =>
    hG.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hB0]; exact ⟨le_rfl, hB0⟩)
      (by rw [uIcc_of_le hB0]; exact hy))
  constructor
  · have e : ∫ θ in (0)..B, (F₁ θ - F₃ θ) =
        (∫ θ in (0)..B, (F₁ θ - F₂ θ)) + ∫ θ in (0)..B, (F₂ θ - F₃ θ) := by
      rw [← intervalIntegral.integral_add (h₁.sub h₂) (h₂.sub h₃)]
      congr 1
      funext θ
      ring
    rw [IdenticalMeans, e, h12.1, h23.1, add_zero]
  · intro y hy
    have e : ∫ θ in (0)..y, (F₃ θ - F₁ θ) =
        (∫ θ in (0)..y, (F₂ θ - F₁ θ)) + ∫ θ in (0)..y, (F₃ θ - F₂ θ) := by
      rw [← intervalIntegral.integral_add ((hsub h₂ y hy).sub (hsub h₁ y hy))
        ((hsub h₃ y hy).sub (hsub h₂ y hy))]
      congr 1
      funext θ
      ring
    rw [e]
    exact add_nonneg (h12.2 y hy) (h23.2 y hy)

/-- The unit step `θ ↦ 1{a ≤ θ}`, the c.d.f. of a point mass at `a`. -/
noncomputable def mpsStep (a θ : ℝ) : ℝ := if a ≤ θ then 1 else 0

theorem mpsStep_mono (a : ℝ) : Monotone (mpsStep a) := fun x y hxy => by
  unfold mpsStep
  by_cases h1 : a ≤ x
  · simp [h1, h1.trans hxy]
  · by_cases h2 : a ≤ y
    · simp [h1, h2]
    · simp [h1, h2]

theorem mpsStep_integrable (a b c : ℝ) : IntervalIntegrable (mpsStep a) volume b c :=
  (mpsStep_mono a).intervalIntegrable

theorem mpsStep_integral {a B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) :
    ∫ θ in (0)..B, mpsStep a θ = B - a := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (mpsStep_integrable a 0 a)
    (mpsStep_integrable a a B)
  have h1 : ∫ θ in (0)..a, mpsStep a θ = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    rw [setIntegral_congr_ae measurableSet_Ioc (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · have : ∀ᵐ θ : ℝ ∂volume, θ ≠ a := by
        simpa using (Set.countable_singleton a).measure_zero volume |>
          measure_eq_zero_iff_ae_notMem.1
      filter_upwards [this] with θ hθa hθ
      simp [mpsStep, not_le.2 (lt_of_le_of_ne hθ.2 hθa)]
  have h2 : ∫ θ in a..B, mpsStep a θ = B - a := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
    · simp
    · intro θ hθ
      rw [uIcc_of_le haB] at hθ
      simp [mpsStep, hθ.1]
  linarith

/-- The three step c.d.f.s of footnote 2 on `[0, 7]`: `F₁` puts `1/4` on each of `2, 3, 5, 6`,
`F₂` on each of `2, 3, 4, 7`, and `F₃` puts `1/4` on `1`, `1/2` on `4` and `1/4` on `7`. All have
mean `4`. -/
noncomputable def fn2F₁ (θ : ℝ) : ℝ :=
  (mpsStep 2 θ + mpsStep 3 θ + mpsStep 5 θ + mpsStep 6 θ) / 4

noncomputable def fn2F₂ (θ : ℝ) : ℝ :=
  (mpsStep 2 θ + mpsStep 3 θ + mpsStep 4 θ + mpsStep 7 θ) / 4

noncomputable def fn2F₃ (θ : ℝ) : ℝ := (mpsStep 1 θ + 2 * mpsStep 4 θ + mpsStep 7 θ) / 4

theorem fn2_isCdf : (Monotone fn2F₁ ∧ fn2F₁ 0 = 0 ∧ fn2F₁ 7 = 1) ∧
    (Monotone fn2F₂ ∧ fn2F₂ 0 = 0 ∧ fn2F₂ 7 = 1) ∧
      (Monotone fn2F₃ ∧ fn2F₃ 0 = 0 ∧ fn2F₃ 7 = 1) := by
  have m := mpsStep_mono
  refine ⟨⟨fun x y h => ?_, ?_, ?_⟩, ⟨fun x y h => ?_, ?_, ?_⟩, ⟨fun x y h => ?_, ?_, ?_⟩⟩
  · unfold fn2F₁
    linarith [m 2 h, m 3 h, m 5 h, m 6 h]
  · norm_num [fn2F₁, mpsStep]
  · norm_num [fn2F₁, mpsStep]
  · unfold fn2F₂
    linarith [m 2 h, m 3 h, m 4 h, m 7 h]
  · norm_num [fn2F₂, mpsStep]
  · norm_num [fn2F₂, mpsStep]
  · unfold fn2F₃
    linarith [m 1 h, m 4 h, m 7 h]
  · norm_num [fn2F₃, mpsStep]
  · norm_num [fn2F₃, mpsStep]

/-- **Footnote 2** (LS, p. 160): properties (i) and (ii) are not transitive. `F₂` is obtained
from `F₁`, and `F₃` from `F₂`, by spreads satisfying (i) and (ii) as printed, but `F₃` and `F₁`
fail (ii) even in its weakest form: `F₃ − F₁` is `−1/4` at `3` and `+1/4` at `4`. -/
theorem footnote_2 :
    (IdenticalMeans fn2F₁ fn2F₂ 7 ∧ SingleCrossing fn2F₁ fn2F₂ 7) ∧
      (IdenticalMeans fn2F₂ fn2F₃ 7 ∧ SingleCrossing fn2F₂ fn2F₃ 7) ∧
        IdenticalMeans fn2F₁ fn2F₃ 7 ∧ ¬ WeakSingleCrossing fn2F₁ fn2F₃ 7 := by
  have I := mpsStep_integrable
  have E : ∀ a : ℝ, 0 ≤ a → a ≤ 7 → ∫ θ in (0)..7, mpsStep a θ = 7 - a := fun a h1 h2 =>
    mpsStep_integral h1 h2
  have hF₁ : ∫ θ in (0)..7, fn2F₁ θ = 3 := by
    unfold fn2F₁
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (((I 2 0 7).add (I 3 0 7)).add (I 5 0 7)) (I 6 0 7), intervalIntegral.integral_add
      ((I 2 0 7).add (I 3 0 7)) (I 5 0 7), intervalIntegral.integral_add (I 2 0 7) (I 3 0 7),
      E 2 (by norm_num) (by norm_num), E 3 (by norm_num) (by norm_num),
      E 5 (by norm_num) (by norm_num), E 6 (by norm_num) (by norm_num)]
    norm_num
  have hF₂ : ∫ θ in (0)..7, fn2F₂ θ = 3 := by
    unfold fn2F₂
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (((I 2 0 7).add (I 3 0 7)).add (I 4 0 7)) (I 7 0 7), intervalIntegral.integral_add
      ((I 2 0 7).add (I 3 0 7)) (I 4 0 7), intervalIntegral.integral_add (I 2 0 7) (I 3 0 7),
      E 2 (by norm_num) (by norm_num), E 3 (by norm_num) (by norm_num),
      E 4 (by norm_num) (by norm_num), E 7 (by norm_num) (by norm_num)]
    norm_num
  have hF₃ : ∫ θ in (0)..7, fn2F₃ θ = 3 := by
    unfold fn2F₃
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((I 1 0 7).add ((I 4 0 7).const_mul 2)) (I 7 0 7), intervalIntegral.integral_add
      (I 1 0 7) ((I 4 0 7).const_mul 2), intervalIntegral.integral_const_mul,
      E 1 (by norm_num) (by norm_num), E 4 (by norm_num) (by norm_num),
      E 7 (by norm_num) (by norm_num)]
    norm_num
  have i1 : IntervalIntegrable fn2F₁ volume 0 7 :=
    (((((I 2 0 7).add (I 3 0 7)).add (I 5 0 7)).add (I 6 0 7)).div_const 4)
  have i2 : IntervalIntegrable fn2F₂ volume 0 7 :=
    (((((I 2 0 7).add (I 3 0 7)).add (I 4 0 7)).add (I 7 0 7)).div_const 4)
  have i3 : IntervalIntegrable fn2F₃ volume 0 7 :=
    ((((I 1 0 7).add ((I 4 0 7).const_mul 2)).add (I 7 0 7)).div_const 4)
  have IM : ∀ {F G : ℝ → ℝ}, IntervalIntegrable F volume 0 7 → IntervalIntegrable G volume 0 7 →
      ∫ θ in (0)..7, F θ = 3 → ∫ θ in (0)..7, G θ = 3 → IdenticalMeans F G 7 :=
    fun hF hG eF eG => by
      rw [IdenticalMeans, intervalIntegral.integral_sub hF hG, eF, eG, sub_self]
  refine ⟨⟨IM i1 i2 hF₁ hF₂, 11 / 2, by norm_num, by norm_num, fun θ _ hθ => ?_,
    fun θ _ hθ => ?_⟩, ⟨IM i2 i3 hF₂ hF₃, 5 / 2, by norm_num, by norm_num, fun θ _ hθ => ?_,
    fun θ _ hθ => ?_⟩, IM i1 i3 hF₁ hF₃, ?_⟩
  · simp only [fn2F₁, fn2F₂, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₁, fn2F₂, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₂, fn2F₃, mpsStep]
    split_ifs <;> linarith
  · simp only [fn2F₂, fn2F₃, mpsStep]
    split_ifs <;> linarith
  · rintro ⟨θh, hgt, hlt⟩
    have h3 : fn2F₃ 3 - fn2F₁ 3 = -1 / 4 := by norm_num [fn2F₁, fn2F₃, mpsStep]
    have h4 : fn2F₃ 4 - fn2F₁ 4 = 1 / 4 := by norm_num [fn2F₁, fn2F₃, mpsStep]
    rcases lt_or_ge 3 θh with h | h
    · have := hlt 3 ⟨by norm_num, by norm_num⟩ h
      linarith
    · have := hgt 4 ⟨by norm_num, by norm_num⟩ (by linarith)
      linarith

/-- (iv) (LS, p. 161): `∫₀ᴮ F_r(θ, r) dθ = 0`. -/
def DiamondStiglitzIV (Fr : ℝ → ℝ → ℝ) (B r : ℝ) : Prop := ∫ θ in (0)..B, Fr θ r = 0

/-- (v) (LS, p. 161): `∫₀ʸ F_r(θ, r) dθ ≥ 0` for `0 ≤ y ≤ B`. -/
def DiamondStiglitzV (Fr : ℝ → ℝ → ℝ) (B r : ℝ) : Prop :=
  ∀ y ∈ Icc 0 B, 0 ≤ ∫ θ in (0)..y, Fr θ r

/-- (iv)–(v) (LS, p. 161): if `r ↦ ∫₀ʸ F(θ, r) dθ` has derivative `∫₀ʸ F_r(θ, r) dθ` for each
`y ∈ [0, B]`, and every `r` satisfies (iv) and (v), then each increment `r₁ ≤ r₂` is a
mean-preserving spread, (i) and (iii). -/
theorem mps_of_iv_v {F Fr : ℝ → ℝ → ℝ} {B : ℝ}
    (hint : ∀ r, ∀ y ∈ Icc 0 B, IntervalIntegrable (fun θ => F θ r) volume 0 y)
    (hderiv : ∀ y ∈ Icc 0 B, ∀ r,
      HasDerivAt (fun s => ∫ θ in (0)..y, F θ s) (∫ θ in (0)..y, Fr θ r) r)
    (hiv : ∀ r, DiamondStiglitzIV Fr B r) (hv : ∀ r, DiamondStiglitzV Fr B r) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (hB0 : 0 ≤ B) : IsMPSCdf (fun θ => F θ r₁) (fun θ => F θ r₂) B := by
  have hBm : B ∈ Icc 0 B := ⟨hB0, le_rfl⟩
  constructor
  · have hconst : ∀ s t, ∫ θ in (0)..B, F θ s = ∫ θ in (0)..B, F θ t := fun s t =>
      is_const_of_deriv_eq_zero (fun r => (hderiv B hBm r).differentiableAt)
        (fun r => by rw [(hderiv B hBm r).deriv]; exact hiv r) s t
    rw [IdenticalMeans, intervalIntegral.integral_sub (hint r₁ B hBm) (hint r₂ B hBm),
      hconst r₁ r₂, sub_self]
  · intro y hy
    have hmono : Monotone fun s => ∫ θ in (0)..y, F θ s :=
      monotone_of_deriv_nonneg (fun r => (hderiv y hy r).differentiableAt)
        fun r => by rw [(hderiv y hy r).deriv]; exact hv r y hy
    rw [intervalIntegral.integral_sub (hint r₂ y hy) (hint r₁ y hy)]
    exact sub_nonneg.2 (hmono hr)

/-- Non-vacuity of `mps_of_iv_v` (LS, p. 161): the mixture `F(θ, r) = (1 − r)F₁(θ) + rF₂(θ)`
has `F_r = F₂ − F₁`, and satisfies the derivative hypothesis, and (iv)–(v) when `F₂` is a
mean-preserving spread of `F₁`. -/
theorem mps_mixture_iv_v {F₁ F₂ : ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (h₁ : ∀ y ∈ Icc 0 B, IntervalIntegrable F₁ volume 0 y)
    (h₂ : ∀ y ∈ Icc 0 B, IntervalIntegrable F₂ volume 0 y) (h : IsMPSCdf F₁ F₂ B) :
    (∀ y ∈ Icc 0 B, ∀ r, HasDerivAt (fun s => ∫ θ in (0)..y, ((1 - s) * F₁ θ + s * F₂ θ))
      (∫ θ in (0)..y, (F₂ θ - F₁ θ)) r) ∧
      (∀ r : ℝ, DiamondStiglitzIV (fun θ _ => F₂ θ - F₁ θ) B r) ∧
        ∀ r : ℝ, DiamondStiglitzV (fun θ _ => F₂ θ - F₁ θ) B r := by
  refine ⟨fun y hy r => ?_, fun r => ?_, fun r => h.2⟩
  · have e : (fun s => ∫ θ in (0)..y, ((1 - s) * F₁ θ + s * F₂ θ)) =
        fun s => (∫ θ in (0)..y, F₁ θ) + s * ∫ θ in (0)..y, (F₂ θ - F₁ θ) := by
      funext s
      have e2 : (fun θ => (1 - s) * F₁ θ + s * F₂ θ) = fun θ => F₁ θ + s * (F₂ θ - F₁ θ) := by
        funext θ
        ring
      rw [e2, intervalIntegral.integral_add (h₁ y hy) (((h₂ y hy).sub (h₁ y hy)).const_mul s),
        intervalIntegral.integral_const_mul]
    rw [e]
    simpa using ((hasDerivAt_id r).mul_const (∫ θ in (0)..y, (F₂ θ - F₁ θ))).const_add
      (∫ θ in (0)..y, F₁ θ)
  · have hBm : B ∈ Icc 0 B := ⟨hB0, le_rfl⟩
    have := h.1
    rw [IdenticalMeans, intervalIntegral.integral_sub (h₁ B hBm) (h₂ B hBm)] at this
    rw [DiamondStiglitzIV, intervalIntegral.integral_sub (h₂ B hBm) (h₁ B hBm)]
    linarith

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# McCall's model of intertemporal job search (LS §6.3–6.3.2, pp. 161–166)

The offer distribution `F` is a probability measure `φ` on `ℝ` with an integrable mean; where
the text needs it, `φ` lives on `[0, B]`. The continuation value `h*` and the reservation wage
`w̄ = (1 − β)h*` are Sargent–Stachurski's `hstar` and `wstar` (`AdditionalApplications`), the
unique fixed points of `g(h) = c + β∫ max{w/(1 − β), h} dF` and of
`f(w) = c(1 − β) + β∫ max{w', w} dF`.

* (6.3.1)–(6.3.2): `v(w) = max{w/(1 − β), h*}` solves the Bellman equation (`eq_6_3_1`), is its
  only integrable solution (`mc_bellman_unique`), and has the reservation form (`eq_6_3_2`).
* (6.3.3): `w̄ − c = β/(1 − β) ∫_{w̄}^B (w′ − w̄) dF` (`eq_6_3_3`), whose only root is `w̄`
  (`mc_eq_6_3_3_iff`).
* (6.3.4): `h(0) = βEw/(1 − β)`, `h(B) = 0`, `h` decreasing and convex, `h′ = −β/(1 − β)[1 − F]`
  where `F` is continuous, `h″ = βF′/(1 − β)` (`mc_h_zero`, `mc_h_B`, `mc_h_antitone`,
  `mc_h_convex`, `mc_h_deriv`, `mc_h_deriv2`).
* (6.3.5)–(6.3.6): `w̄ − c = β(Ew − c) + βg(w̄)`, `g(s) = ∫₀ˢ F` (`eq_6_3_5`,
  `mc_eq_6_3_5_iff`), with `g(0) = 0`, `g ≥ 0`, `g′ = F` where `F` is continuous, `g` convex
  (`eq_6_3_6`).
* `0 < c < B` gives `c ≤ w̄`, `0 < w̄ < B` (`mc_wstar_bounds`).
* §6.3.2: `w̄` is strictly increasing in `c` (`mc_wstar_strictMono`); a mean-preserving spread in
  the sense (i) and (iii) raises `w̄` and the value (`mc_mps_wstar`), and so does `c`
  (`mc_val_mono_c`).

Departures. The text asserts `h″ = βF′/(1 − β) > 0`, `g′(s) = F(s) > 0` and `g″ = F′ > 0` for
`s > 0`. They need a positive density; for a point mass at `1`, `F = 0` on `(0, 1)`
(`mc_g_counterexample`). With atoms `h` and `g` are not differentiable everywhere, so the
derivative formulas are proved at continuity points of `F`.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (gfun hstar wstar hstar_eq hstar_unique ffun
  ffun_contracting ffun_mono wstar_eq_fixedPoint fixedPoint_ge_of_le example_8_1_1)

variable {φ : Measure ℝ} [IsProbabilityMeasure φ]

/-- The value function (6.3.2), `v(w) = max{w/(1 − β), h*}`. -/
noncomputable def mcVal (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) : ℝ :=
  max (w / (1 - β)) (hstar φ hi c hβ0 hβ1)

theorem mc_hstar_eq (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    hstar φ hi c hβ0 hβ1 = c + β * ∫ x, max (x / (1 - β)) (hstar φ hi c hβ0 hβ1) ∂φ :=
  (hstar_eq φ hi c hβ0 hβ1).symm

/-- **(6.3.1)** (LS, p. 161): `v(w) = max{w/(1 − β), c + β∫v dF}`. -/
theorem eq_6_3_1 (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    mcVal φ hi c hβ0 hβ1 w = max (w / (1 - β)) (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ) := by
  unfold mcVal
  rw [← mc_hstar_eq]

/-- LS, p. 162: the Bellman equation (6.3.1) has no other integrable solution. -/
theorem mc_bellman_unique (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {v : ℝ → ℝ} (hb : ∀ w, v w = max (w / (1 - β)) (c + β * ∫ x, v x ∂φ)) :
    v = mcVal φ hi c hβ0 hβ1 := by
  set k := c + β * ∫ x, v x ∂φ with hk
  have hv : v = fun w => max (w / (1 - β)) k := funext hb
  have hfix : gfun φ id c β k = k := by
    rw [gfun]
    conv_rhs => rw [hk, hv]
    rfl
  have := hstar_unique φ hi c hβ0 hβ1 hfix
  rw [hv]
  funext w
  rw [mcVal, ← this]

/-- **(6.3.2)** (LS, p. 162): the value function has the reservation form: with
`w̄ = (1 − β)h*`, `v(w) = w̄/(1 − β) = c + β∫v dF` for `w ≤ w̄` and `v(w) = w/(1 − β)` for
`w ≥ w̄`. -/
theorem eq_6_3_2 (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w ≤ wstar φ hi c hβ0 hβ1, mcVal φ hi c hβ0 hβ1 w = wstar φ hi c hβ0 hβ1 / (1 - β) ∧
      wstar φ hi c hβ0 hβ1 / (1 - β) = c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ) ∧
      ∀ w ≥ wstar φ hi c hβ0 hβ1, mcVal φ hi c hβ0 hβ1 w = w / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hw : wstar φ hi c hβ0 hβ1 / (1 - β) = hstar φ hi c hβ0 hβ1 := by
    rw [wstar, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨fun w hw' => ⟨?_, ?_⟩, fun w hw' => ?_⟩
  · rw [mcVal, hw]
    exact max_eq_right (by rw [← hw]; exact div_le_div_of_nonneg_right hw' hp.le)
  · rw [hw, mc_hstar_eq hi c hβ0 hβ1]
    rfl
  · rw [mcVal, ← hw]
    exact max_eq_left (div_le_div_of_nonneg_right hw' hp.le)

theorem mc_max_split {β : ℝ} (hβ1 : β < 1) (a h : ℝ) :
    max (a / (1 - β)) h = h + max (a - (1 - β) * h) 0 / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rcases le_total (a / (1 - β)) h with hle | hle
  · rw [max_eq_right hle]
    have : a - (1 - β) * h ≤ 0 := by
      rw [div_le_iff₀ hp] at hle
      linarith
    rw [max_eq_right this]
    ring
  · rw [max_eq_left hle]
    have : 0 ≤ a - (1 - β) * h := by
      rw [le_div_iff₀ hp] at hle
      linarith
    rw [max_eq_left this]
    field_simp
    ring

theorem mc_integrable_posPart (hi : Integrable id φ) (w : ℝ) :
    Integrable (fun x => max (x - w) 0) φ :=
  (hi.sub (integrable_const w)).sup (integrable_const 0)

/-- **(6.3.3)** (LS, p. 163): `w̄ − c = β/(1 − β) ∫ (w′ − w̄)⁺ dF(w′)`. -/
theorem eq_6_3_3 (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    wstar φ hi c hβ0 hβ1 - c =
      β / (1 - β) * ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h := mc_hstar_eq hi c hβ0 hβ1
  rw [wstar]
  set hs := hstar φ hi c hβ0 hβ1
  have hsplit : ∫ x, max (x / (1 - β)) hs ∂φ =
      hs + (∫ x, max (x - (1 - β) * hs) 0 ∂φ) / (1 - β) := by
    simp_rw [mc_max_split hβ1 _ hs]
    rw [integral_add (integrable_const _) ((mc_integrable_posPart hi _).div_const _),
      integral_div]
    simp
  rw [hsplit] at h
  set I := ∫ x, max (x - (1 - β) * hs) 0 ∂φ
  have e1 : β * (hs + I / (1 - β)) = β * hs + β / (1 - β) * I := by ring
  linarith

/-- LS, p. 163: the reservation wage is the only root of (6.3.3). -/
theorem mc_eq_6_3_3_iff (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (w : ℝ) : w - c = β / (1 - β) * ∫ x, max (x - w) 0 ∂φ ↔ w = wstar φ hi c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hf : ∀ w, ffun φ id c β w = c * (1 - β) + β * (w + ∫ x, max (x - w) 0 ∂φ) := fun w => by
    rw [ffun]
    congr 2
    have : ∀ x : ℝ, max (id x) w = w + max (x - w) 0 := fun x => by
      rcases le_total x w with h | h
      · rw [id, max_eq_right h, max_eq_right (by linarith)]
        ring
      · rw [id, max_eq_left h, max_eq_left (by linarith)]
        ring
    simp_rw [this]
    rw [integral_add (integrable_const _) (mc_integrable_posPart hi w)]
    simp
  rw [wstar_eq_fixedPoint hi c hβ0 hβ1]
  constructor
  · intro h
    refine ContractingWith.fixedPoint_unique _ ?_
    change ffun φ id c β w = w
    rw [hf]
    field_simp at h
    linarith
  · intro h
    have hfix := ContractingWith.fixedPoint_isFixedPt (ffun_contracting hi c hβ0 hβ1)
    rw [← h] at hfix
    change ffun φ id c β w = w at hfix
    rw [hf] at hfix
    field_simp
    linarith

/-- The function (6.3.4), `h(w) = β/(1 − β) ∫_w^B (w′ − w) dF(w′)`. -/
noncomputable def mcH (φ : Measure ℝ) (β w : ℝ) : ℝ := β / (1 - β) * ∫ x, max (x - w) 0 ∂φ

omit [IsProbabilityMeasure φ] in
/-- LS, p. 163: `h(0) = Ew β/(1 − β)` for nonnegative offers. -/
theorem mc_h_zero {β : ℝ} (hnn : ∀ᵐ x ∂φ, 0 ≤ x) :
    mcH φ β 0 = β / (1 - β) * ∫ x, x ∂φ := by
  rw [mcH]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  simp [hx]

omit [IsProbabilityMeasure φ] in
/-- LS, p. 163: `h(B) = 0` for offers bounded by `B`. -/
theorem mc_h_B {β B : ℝ} (hB : ∀ᵐ x ∂φ, x ≤ B) : mcH φ β B = 0 := by
  rw [mcH]
  have : ∫ x, max (x - B) 0 ∂φ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards [hB] with x hx
      simp [hx]
  rw [this, mul_zero]

/-- LS, p. 163: `h` is decreasing. -/
theorem mc_h_antitone (hi : Integrable id φ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Antitone (mcH φ β) := fun w w' hww => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine mul_le_mul_of_nonneg_left (integral_mono (mc_integrable_posPart hi w')
    (mc_integrable_posPart hi w) fun x => max_le_max (by linarith) le_rfl) (div_nonneg hβ0 hp.le)

/-- LS, p. 164: `h` is convex. -/
theorem mc_h_convex (hi : Integrable id φ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ConvexOn ℝ univ (mcH φ β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab => ?_⟩
  simp only [mcH, smul_eq_mul]
  have hpt : ∀ x, max (x - (a * w₁ + b * w₂)) 0 ≤ a * max (x - w₁) 0 + b * max (x - w₂) 0 :=
    fun x => max_le (by
      have := mul_le_mul_of_nonneg_left (le_max_left (x - w₁) 0) ha
      have := mul_le_mul_of_nonneg_left (le_max_left (x - w₂) 0) hb
      have : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
      linarith) (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hI : ∫ x, max (x - (a * w₁ + b * w₂)) 0 ∂φ ≤
      ∫ x, (a * max (x - w₁) 0 + b * max (x - w₂) 0) ∂φ :=
    integral_mono (mc_integrable_posPart hi (a * w₁ + b * w₂))
      (((mc_integrable_posPart hi w₁).const_mul a).add
        ((mc_integrable_posPart hi w₂).const_mul b)) hpt
  rw [integral_add ((mc_integrable_posPart hi w₁).const_mul a)
    ((mc_integrable_posPart hi w₂).const_mul b), integral_const_mul, integral_const_mul] at hI
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 hp.le
  nlinarith [mul_le_mul_of_nonneg_left hI hk]

/-- The function (6.3.6), `g(s) = ∫₀ˢ F(p) dp`. -/
noncomputable def mcG (φ : Measure ℝ) (s : ℝ) : ℝ := ∫ t in (0)..s, lsCdf φ t

/-- LS, p. 165 (integration by parts): `∫ (w − w′)⁺ dF(w′) = g(w)` for `w ≥ 0` and nonnegative
offers. -/
theorem mc_integral_posPart_left {w : ℝ} (hw : 0 ≤ w) (hnn : ∀ᵐ x ∂φ, 0 ≤ x) :
    ∫ x, max (w - x) 0 ∂φ = mcG φ w := by
  have hmeas : Measurable fun x : ℝ => max (w - x) 0 :=
    (measurable_const.sub measurable_id).max measurable_const
  have hbd : ∀ᵐ x ∂φ, max (w - x) 0 ∈ Icc 0 w := by
    filter_upwards [hnn] with x hx
    exact ⟨le_max_right _ _, max_le (by linarith) hw⟩
  have hint : Integrable (fun x : ℝ => max (w - x) 0) φ := by
    refine Integrable.mono' (integrable_const w) hmeas.aestronglyMeasurable ?_
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  rw [hint.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun x => le_max_right _ _)
    (by filter_upwards [hbd] with x hx using hx.2)]
  rw [← intervalIntegral.integral_of_le hw]
  have : ∀ t ∈ uIcc 0 w, t ≠ 0 →
      φ.real {a | t ≤ max (w - a) 0} = lsCdf φ (w - t) := fun t ht ht0 => by
    rw [uIcc_of_le hw] at ht
    have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have : {a : ℝ | t ≤ max (w - a) 0} = Iic (w - t) := by
      ext a
      change t ≤ max (w - a) 0 ↔ a ≤ w - t
      rw [le_max_iff]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h
        left
        linarith
    rw [this, lsCdf]
  rw [intervalIntegral.integral_congr_ae (g := fun t => lsCdf φ (w - t)) ?_]
  · rw [intervalIntegral.integral_comp_sub_left (fun t => lsCdf φ t) w, sub_self, sub_zero]
    rfl
  · have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      simpa using (Set.countable_singleton (0 : ℝ)).measure_zero volume |>
        measure_eq_zero_iff_ae_notMem.1
    filter_upwards [h0] with t ht htI
    rw [uIoc_of_le hw] at htI
    exact this t (by rw [uIcc_of_le hw]; exact ⟨htI.1.le, htI.2⟩) ht

/-- LS, p. 165: `∫ (w′ − w)⁺ dF(w′) = Ew − w + g(w)` for `w ≥ 0` and nonnegative offers. -/
theorem mc_integral_posPart_right (hi : Integrable id φ) {w : ℝ} (hw : 0 ≤ w)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) :
    ∫ x, max (x - w) 0 ∂φ = (∫ x, x ∂φ) - w + mcG φ w := by
  have hpt : ∀ x : ℝ, max (x - w) 0 = (x - w) + max (w - x) 0 := fun x => by
    rcases le_total x w with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have hi' : Integrable (fun x : ℝ => max (w - x) 0) φ :=
    ((integrable_const w).sub hi).sup (integrable_const 0)
  simp_rw [hpt]
  have hi'' : Integrable (fun x : ℝ => x - w) φ := hi.sub (integrable_const w)
  have hid : Integrable (fun x : ℝ => x) φ := hi
  rw [integral_add hi'' hi', integral_sub hid (integrable_const w),
    mc_integral_posPart_left hw hnn]
  simp

theorem mc_lsCdf_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (lsCdf φ) volume a b :=
  (lsCdf_mono φ).intervalIntegrable

theorem mc_lsCdf_measurable : Measurable (lsCdf φ) := (lsCdf_mono φ).measurable

/-- **(6.3.6)** (LS, p. 165): `g(0) = 0`, `g(s) ≥ 0` for `s ≥ 0`, `g′(s) = F(s)` where `F` is
continuous, and `g` is convex on `[0, ∞)`. -/
theorem eq_6_3_6 (hi : Integrable id φ) (hnn : ∀ᵐ x ∂φ, 0 ≤ x) :
    mcG φ 0 = 0 ∧ (∀ s, 0 ≤ s → 0 ≤ mcG φ s) ∧
      (∀ s, ContinuousAt (lsCdf φ) s → HasDerivAt (mcG φ) (lsCdf φ s) s) ∧
        ConvexOn ℝ (Ici 0) (mcG φ) := by
  refine ⟨by simp [mcG], fun s hs => intervalIntegral.integral_nonneg hs fun t _ =>
    lsCdf_nonneg φ t, fun s hs => ?_, ?_⟩
  · exact intervalIntegral.integral_hasDerivAt_right (mc_lsCdf_intervalIntegrable 0 s)
      mc_lsCdf_measurable.stronglyMeasurable.stronglyMeasurableAtFilter hs
  · refine ⟨convex_Ici 0, fun w₁ hw₁ w₂ hw₂ a b ha hb hab => ?_⟩
    have hw : 0 ≤ a * w₁ + b * w₂ := add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)
    simp only [smul_eq_mul]
    rw [← mc_integral_posPart_left hw₁ hnn, ← mc_integral_posPart_left hw₂ hnn,
      ← mc_integral_posPart_left hw hnn]
    have hI : ∀ w : ℝ, Integrable (fun x : ℝ => max (w - x) 0) φ := fun w =>
      ((integrable_const w).sub hi).sup (integrable_const 0)
    have hpt : ∀ x, max (a * w₁ + b * w₂ - x) 0 ≤ a * max (w₁ - x) 0 + b * max (w₂ - x) 0 :=
      fun x => max_le (by
        have := mul_le_mul_of_nonneg_left (le_max_left (w₁ - x) 0) ha
        have := mul_le_mul_of_nonneg_left (le_max_left (w₂ - x) 0) hb
        have : x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        linarith) (add_nonneg (mul_nonneg ha (le_max_right _ _))
          (mul_nonneg hb (le_max_right _ _)))
    have : ∫ x, max (a * w₁ + b * w₂ - x) 0 ∂φ ≤
        ∫ x, (a * max (w₁ - x) 0 + b * max (w₂ - x) 0) ∂φ :=
      integral_mono (hI _) (((hI w₁).const_mul a).add ((hI w₂).const_mul b)) hpt
    rwa [integral_add ((hI w₁).const_mul a) ((hI w₂).const_mul b), integral_const_mul,
      integral_const_mul] at this

/-- LS, p. 163: `h′(w) = −β/(1 − β)[1 − F(w)]` (by Leibniz's rule, footnote 3) at every `w > 0`
where `F` is continuous. -/
theorem mc_h_deriv (hi : Integrable id φ) {β : ℝ} (hnn : ∀ᵐ x ∂φ, 0 ≤ x) {w : ℝ} (hw : 0 < w)
    (hF : ContinuousAt (lsCdf φ) w) :
    HasDerivAt (mcH φ β) (-(β / (1 - β)) * (1 - lsCdf φ w)) w := by
  have hg := (eq_6_3_6 hi hnn).2.2.1 w hF
  have hR : HasDerivAt (fun u => β / (1 - β) * ((∫ x, x ∂φ) - u + mcG φ u))
      (β / (1 - β) * (-1 + lsCdf φ w)) w :=
    ((((hasDerivAt_id w).neg).const_add (∫ x, x ∂φ)).add hg).const_mul (β / (1 - β))
  have heq : mcH φ β =ᶠ[𝓝 w] fun u => β / (1 - β) * ((∫ x, x ∂φ) - u + mcG φ u) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hw) fun u hu => by
      rw [mcH, mc_integral_posPart_right hi (le_of_lt hu) hnn]
  convert hR.congr_of_eventuallyEq heq using 1
  ring

/-- LS, p. 164: `h″(w) = β F′(w)/(1 − β)` at `w > 0` when `F` is continuous and differentiable
at `w`. -/
theorem mc_h_deriv2 (hi : Integrable id φ) {β : ℝ} (hnn : ∀ᵐ x ∂φ, 0 ≤ x)
    (hFc : Continuous (lsCdf φ)) {w f : ℝ} (hw : 0 < w) (hf : HasDerivAt (lsCdf φ) f w) :
    HasDerivAt (deriv (mcH φ β)) (β / (1 - β) * f) w := by
  have heq : deriv (mcH φ β) =ᶠ[𝓝 w] fun u => -(β / (1 - β)) * (1 - lsCdf φ u) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hw) fun u hu =>
      (mc_h_deriv hi hnn hu hFc.continuousAt).deriv
  have hR : HasDerivAt (fun u => -(β / (1 - β)) * (1 - lsCdf φ u)) (-(β / (1 - β)) * (0 - f)) w :=
    ((hasDerivAt_const w (1 : ℝ)).sub hf).const_mul _
  convert hR.congr_of_eventuallyEq heq using 1
  ring

/-- Correction (LS, p. 165): `g′(s) = F(s) > 0` and `g″(s) = F′(s) > 0` for `s > 0` fail
without a positive density. For a point mass at `1`, at `s = 1/2`: `F(1/2) = 0`, `g′(1/2) = 0`
and `F′(1/2) = 0`. -/
theorem mc_g_counterexample :
    lsCdf (Measure.dirac (1 : ℝ)) (1 / 2) = 0 ∧
      HasDerivAt (mcG (Measure.dirac (1 : ℝ))) 0 (1 / 2) ∧
        HasDerivAt (lsCdf (Measure.dirac (1 : ℝ))) 0 (1 / 2) := by
  have hz : ∀ s : ℝ, s < 1 → lsCdf (Measure.dirac (1 : ℝ)) s = 0 := fun s hs => by
    simp [lsCdf, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, not_le.2 hs]
  have hev : lsCdf (Measure.dirac (1 : ℝ)) =ᶠ[𝓝 (1 / 2)] fun _ => 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) fun s hs => hz s hs
  have hd : HasDerivAt (lsCdf (Measure.dirac (1 : ℝ))) 0 (1 / 2) :=
    (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq hev
  have hnn : ∀ᵐ x ∂(Measure.dirac (1 : ℝ)), 0 ≤ x :=
    (ae_dirac_iff (p := fun x : ℝ => 0 ≤ x) measurableSet_Ici).2 (by norm_num)
  have hi : Integrable id (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hg := (eq_6_3_6 hi hnn).2.2.1 (1 / 2) hd.continuousAt
  rw [hz _ (by norm_num)] at hg
  exact ⟨hz _ (by norm_num), hg, hd⟩

/-- **(6.3.5)** (LS, p. 165): `w̄ − c = β(Ew − c) + β∫₀^w̄ F(w′) dw′`, for `c ≥ 0` and
nonnegative offers. -/
theorem eq_6_3_5 (hi : Integrable id φ) {c : ℝ} (hc : 0 ≤ c) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hnn : ∀ᵐ x ∂φ, 0 ≤ x) :
    wstar φ hi c hβ0 hβ1 - c =
      β * ((∫ x, x ∂φ) - c) + β * mcG φ (wstar φ hi c hβ0 hβ1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h := eq_6_3_3 hi c hβ0 hβ1
  have hcw : c ≤ wstar φ hi c hβ0 hβ1 := by
    have : 0 ≤ β / (1 - β) * ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ :=
      mul_nonneg (div_nonneg hβ0 hp.le) (integral_nonneg fun _ => le_max_right _ _)
    linarith
  rw [mc_integral_posPart_right hi (hc.trans hcw) hnn, div_mul_eq_mul_div,
    eq_div_iff hp.ne'] at h
  linarith

/-- LS, p. 165: for `w ≥ 0`, (6.3.5) holds exactly at the reservation wage. -/
theorem mc_eq_6_3_5_iff (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) {w : ℝ} (hw : 0 ≤ w) :
    w - c = β * ((∫ x, x ∂φ) - c) + β * mcG φ w ↔ w = wstar φ hi c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [← mc_eq_6_3_3_iff hi c hβ0 hβ1 w, mc_integral_posPart_right hi hw hnn,
    div_mul_eq_mul_div, eq_div_iff hp.ne']
  constructor <;> intro h <;> linarith

/-- LS, p. 164: if `0 < c < B` and offers lie in `[0, B]`, then `c ≤ w̄`, so `0 < w̄`, and
`w̄ < B`. -/
theorem mc_wstar_bounds (hi : Integrable id φ) {c B : ℝ} (hc0 : 0 < c) (hcB : c < B) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hB : ∀ᵐ x ∂φ, x ≤ B) :
    c ≤ wstar φ hi c hβ0 hβ1 ∧ 0 < wstar φ hi c hβ0 hβ1 ∧ wstar φ hi c hβ0 hβ1 < B := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h := eq_6_3_3 hi c hβ0 hβ1
  have hcw : c ≤ wstar φ hi c hβ0 hβ1 := by
    have : 0 ≤ β / (1 - β) * ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ :=
      mul_nonneg (div_nonneg hβ0 hp.le) (integral_nonneg fun _ => le_max_right _ _)
    linarith
  refine ⟨hcw, hc0.trans_le hcw, ?_⟩
  by_contra hlt
  have hle : B ≤ wstar φ hi c hβ0 hβ1 := not_lt.1 hlt
  have h0 : ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    · filter_upwards [hB] with x hx
      simp [hx.trans hle]
  rw [h0, mul_zero, sub_eq_zero] at h
  linarith

/-- LS, p. 165 (Figure 6.3.3): the reservation wage is strictly increasing in unemployment
compensation `c`. -/
theorem mc_wstar_strictMono (hi : Integrable id φ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    StrictMono fun c => wstar φ hi c hβ0 hβ1 := fun c₁ c₂ hc => by
  have h₁ := eq_6_3_3 hi c₁ hβ0 hβ1
  have h₂ := eq_6_3_3 hi c₂ hβ0 hβ1
  change _ = mcH φ β _ at h₁ h₂
  by_contra hle
  have hle' : wstar φ hi c₂ hβ0 hβ1 ≤ wstar φ hi c₁ hβ0 hβ1 := not_lt.1 hle
  have hanti := mc_h_antitone hi hβ0 hβ1 hle'
  linarith

/-- §6.3.2 (LS, p. 165): a mean-preserving spread in the sense (i) and (iii) raises the
reservation wage and the value of an unemployed worker: `w̄₁ ≤ w̄₂` and `v₁ ≤ v₂`. -/
theorem mc_mps_wstar {φ₁ φ₂ : Measure ℝ} [IsProbabilityMeasure φ₁] [IsProbabilityMeasure φ₂]
    (hi₁ : Integrable id φ₁) (hi₂ : Integrable id φ₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ᵐ x ∂φ₁, x ∈ Icc 0 B) (hB₂ : ∀ᵐ x ∂φ₂, x ∈ Icc 0 B)
    (hM : IsMPSCdf (lsCdf φ₁) (lsCdf φ₂) B) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    wstar φ₁ hi₁ c hβ0 hβ1 ≤ wstar φ₂ hi₂ c hβ0 hβ1 ∧
      ∀ w, mcVal φ₁ hi₁ c hβ0 hβ1 w ≤ mcVal φ₂ hi₂ c hβ0 hβ1 w := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hn₁ : ∀ᵐ x ∂φ₁, 0 ≤ x := by filter_upwards [hB₁] with x hx using hx.1
  have hn₂ : ∀ᵐ x ∂φ₂, 0 ≤ x := by filter_upwards [hB₂] with x hx using hx.1
  have hE : ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂ := by
    have h1 := (eq_6_2_2 hB0 hB₁).2
    have h2 := (eq_6_2_2 hB0 hB₂).2
    have := hM.1
    rw [IdenticalMeans, intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 B)
      (mc_lsCdf_intervalIntegrable 0 B)] at this
    linarith
  have hsplit : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], Integrable id ψ →
      (∀ᵐ x ∂ψ, 0 ≤ x) → ∀ w, 0 ≤ w → ∫ x, max x w ∂ψ = (∫ x, x ∂ψ) + mcG ψ w := by
    intro ψ _ hi hn w hw
    have hpt : ∀ x : ℝ, max x w = x + max (w - x) 0 := fun x => by
      rcases le_total x w with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    simp_rw [hpt]
    have hid : Integrable (fun x : ℝ => x) ψ := hi
    have hI2 : Integrable (fun x : ℝ => max (w - x) 0) ψ :=
      ((integrable_const w).sub hi).sup (integrable_const 0)
    rw [integral_add hid hI2, mc_integral_posPart_left hw hn]
  have hkey : ∀ w, ∫ x, max x w ∂φ₁ ≤ ∫ x, max x w ∂φ₂ := fun w => by
    rcases le_total w 0 with hw | hw
    · have e : ∀ {ψ : Measure ℝ}, (∀ᵐ x ∂ψ, 0 ≤ x) → ∫ x, max x w ∂ψ = ∫ x, x ∂ψ :=
        fun hn => integral_congr_ae (by
          filter_upwards [hn] with x hx using max_eq_left (hw.trans hx))
      rw [e hn₁, e hn₂, hE]
    rcases le_total w B with hwB | hwB
    · rw [hsplit hi₁ hn₁ w hw, hsplit hi₂ hn₂ w hw, hE]
      have := hM.2 w ⟨hw, hwB⟩
      rw [intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 w)
        (mc_lsCdf_intervalIntegrable 0 w)] at this
      simp only [mcG]
      linarith
    · have e : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], (∀ᵐ x ∂ψ, x ∈ Icc 0 B) →
          ∫ x, max x w ∂ψ = w := fun hb => by
        rw [integral_congr_ae (g := fun _ => w) (by
          filter_upwards [hb] with x hx using max_eq_right (hx.2.trans hwB))]
        simp
      rw [e hB₁, e hB₂]
  have hw : wstar φ₁ hi₁ c hβ0 hβ1 ≤ wstar φ₂ hi₂ c hβ0 hβ1 := by
    rw [wstar_eq_fixedPoint hi₂ c hβ0 hβ1]
    refine fixedPoint_ge_of_le (g₁ := ffun φ₁ id c β) (ffun_contracting hi₂ c hβ0 hβ1)
      (ffun_mono hi₂ c hβ0) (fun w => add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hkey w) hβ0)) ?_
    rw [wstar_eq_fixedPoint hi₁ c hβ0 hβ1]
    exact ContractingWith.fixedPoint_isFixedPt _
  refine ⟨hw, fun w => max_le_max le_rfl ?_⟩
  have e : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ] (hi : Integrable id ψ),
      hstar ψ hi c hβ0 hβ1 = wstar ψ hi c hβ0 hβ1 / (1 - β) := fun hi => by
    rw [wstar, mul_div_cancel_left₀ _ hp.ne']
  rw [e hi₁, e hi₂]
  exact div_le_div_of_nonneg_right hw hp.le

/-- LS, p. 166: a higher unemployment compensation raises the value of an unemployed worker. -/
theorem mc_val_mono_c (hi : Integrable id φ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (w : ℝ) : mcVal φ hi c₁ hβ0 hβ1 w ≤ mcVal φ hi c₂ hβ0 hβ1 w :=
  max_le_max le_rfl (example_8_1_1 hi hβ0 hβ1 hc).1

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Allowing quits (LS §6.3.3, p. 167)

With the McCall value function `v` and reservation wage `w̄`,
`w̄/(1 − β) = c + β∫v dF` (`eq_6_3_7`). An offer `w` in hand can be

* A1, accepted forever: `w/(1 − β)`;
* A2, accepted and quit after `t` periods:
  `(w − βᵗw)/(1 − β) + βᵗ(c + β∫v dF) = w/(1 − β) − βᵗ(w − w̄)/(1 − β)` (`quit_A2_eq`), the
  present value of `t` wages followed by search (`quit_A2_sum`);
* A3, rejected: `c + β∫v dF = w̄/(1 − β)`.

For `t ≥ 1` and `0 < β < 1`: `A1 < A2 < A3` if `w < w̄`, `A1 > A2 > A3` if `w > w̄`, and all are
equal at `w = w̄` (`quit_order`), so a worker who has accepted never quits.
-/

namespace LS.SearchUnemployment

open MeasureTheory
open SargentStachurski.AdditionalApplications (hstar wstar)

variable {φ : Measure ℝ} [IsProbabilityMeasure φ]

/-- **(6.3.7)** (LS, p. 167): `v(w̄) = w̄/(1 − β) = c + β∫v(w′) dF(w′)`. -/
theorem eq_6_3_7 (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    mcVal φ hi c hβ0 hβ1 (wstar φ hi c hβ0 hβ1) = wstar φ hi c hβ0 hβ1 / (1 - β) ∧
      wstar φ hi c hβ0 hβ1 / (1 - β) = c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ :=
  (eq_6_3_2 hi c hβ0 hβ1).1 _ le_rfl

/-- The value A2 of accepting `w` and quitting after `t` periods (LS, p. 167). -/
noncomputable def quitA2 (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) (w : ℝ) : ℝ :=
  (w - β ^ t * w) / (1 - β) + β ^ t * (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ)

/-- A2 (LS, p. 167): `A2 = w/(1 − β) − βᵗ(w − w̄)/(1 − β)`. -/
theorem quit_A2_eq (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ)
    (w : ℝ) : quitA2 φ hi c hβ0 hβ1 t w =
      w / (1 - β) - β ^ t * ((w - wstar φ hi c hβ0 hβ1) / (1 - β)) := by
  rw [quitA2, ← (eq_6_3_7 hi c hβ0 hβ1).2]
  ring

/-- A2 (LS, p. 167) is the present value `∑_{s<t} βˢw + βᵗ(c + β∫v dF)`. -/
theorem quit_A2_sum (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ)
    (w : ℝ) : quitA2 φ hi c hβ0 hβ1 t w =
      (∑ s ∈ Finset.range t, β ^ s * w) + β ^ t * (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ) := by
  have hp : (1 : ℝ) - β ≠ 0 := (sub_pos.2 hβ1).ne'
  rw [quitA2, ← Finset.sum_mul, geom_sum_eq (by intro h; rw [h] at hβ1; exact lt_irrefl _ hβ1)]
  have hq : β - 1 ≠ 0 := by intro h; rw [sub_eq_zero] at h; rw [h] at hβ1; exact lt_irrefl _ hβ1
  congr 1
  rw [div_mul_eq_mul_div, div_eq_div_iff hp hq]
  ring

/-- LS, p. 167: for `t ≥ 1`, `A1 ≺ A2 ≺ A3` if `w < w̄`, `A1 ≻ A2 ≻ A3` if `w > w̄`, and the three
coincide at `w = w̄`. -/
theorem quit_order (hi : Integrable id φ) (c : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℕ}
    (ht : 1 ≤ t) (w : ℝ) :
    let A1 := w / (1 - β)
    let A2 := quitA2 φ hi c hβ0.le hβ1 t w
    let A3 := c + β * ∫ x, mcVal φ hi c hβ0.le hβ1 x ∂φ
    (w < wstar φ hi c hβ0.le hβ1 → A1 < A2 ∧ A2 < A3) ∧
      (wstar φ hi c hβ0.le hβ1 < w → A2 < A1 ∧ A3 < A2) ∧
        (w = wstar φ hi c hβ0.le hβ1 → A1 = A2 ∧ A2 = A3) := by
  intro A1 A2 A3
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hbt0 : 0 < β ^ t := pow_pos hβ0 t
  have hbt1 : β ^ t < 1 := pow_lt_one₀ hβ0.le hβ1 (by omega)
  have e2 : A2 = w / (1 - β) - β ^ t * ((w - wstar φ hi c hβ0.le hβ1) / (1 - β)) :=
    quit_A2_eq hi c hβ0.le hβ1 t w
  have e3 : A3 = wstar φ hi c hβ0.le hβ1 / (1 - β) := (eq_6_3_7 hi c hβ0.le hβ1).2.symm
  set ws := wstar φ hi c hβ0.le hβ1
  have key : A2 - A3 = (1 - β ^ t) * ((w - ws) / (1 - β)) := by
    rw [e2, e3]
    field_simp
    ring
  have key1 : A1 - A2 = β ^ t * ((w - ws) / (1 - β)) := by
    rw [e2]
    ring
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hneg : (w - ws) / (1 - β) < 0 := div_neg_of_neg_of_pos (by linarith) hp
    constructor
    · nlinarith
    · nlinarith
  · have hpos : 0 < (w - ws) / (1 - β) := div_pos (by linarith) hp
    constructor
    · nlinarith
    · nlinarith
  · have h0 : (w - ws) / (1 - β) = 0 := by rw [h, sub_self, zero_div]
    rw [h0, mul_zero] at key key1
    constructor <;> linarith

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Waiting times (LS §6.3.4, pp. 168–169)

Let `λ = F(w̄)` be the probability that an offer is rejected.

* With independent offers (the product measure on `ℕ → ℝ`), the event that the first `n` offers
  are rejected and offer `n` is accepted has probability `λⁿ(1 − λ)`, i.e.
  `Prob{N = j} = (1 − λ)λ^{j−1}` (`wait_prob_first_accept`); these probabilities sum to one
  (`wait_prob_sum`).
* `N̄ = ∑ j(1 − λ)λ^{j−1} = (1 − λ)⁻¹` (`wait_mean`), and the recursive argument
  `N̄ = (1 − λ)·1 + λ(1 + N̄)` gives the same (`wait_recursive`).
* Footnote 4: the `z`-transform `∑ (1 − λ)λ^{j−1}zʲ = (1 − λ)z/(1 − λz)` (`footnote_4`) has
  derivative `1/(1 − λ)` at `z = 1` (`footnote_4_deriv`).
* The exercise on p. 169: `N̄` is weakly increasing in `c` (`wait_mean_mono_c`). It is not
  strictly increasing: with offers `0` or `10` with probability `1/2` each, `N̄ = 2` for
  `c = 1` and `c = 2` (`wait_mean_not_strictMono`). Sargent–Stachurski's
  `exercise_8_1_11` gives the pathwise version.

An offer is accepted when `w > w̄` (the text's `λ = ∫₀^w̄ dF` counts `w = w̄` as a rejection).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (wstar example_8_1_1)

/-- LS, p. 168: with independent offers, the first `n` offers are rejected (`ωᵢ ≤ w̄`) and offer
`n` is accepted with probability `λⁿ(1 − λ)`, `λ = F(w̄)`: `Prob{N = n + 1} = (1 − λ)λⁿ`. -/
theorem wait_prob_first_accept (φ : Measure ℝ) [IsProbabilityMeasure φ] (wb : ℝ) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => φ).real
        (Set.pi (↑(Finset.range (n + 1))) fun i => if i < n then Iic wb else Ioi wb) =
      lsCdf φ wb ^ n * (1 - lsCdf φ wb) := by
  rw [measureReal_def, Measure.infinitePi_pi (μ := fun _ : ℕ => φ) (fun i _ => by
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi), Finset.prod_range_succ]
  have h1 : ∏ i ∈ Finset.range n, φ (if i < n then Iic wb else Ioi wb) = φ (Iic wb) ^ n := by
    rw [Finset.prod_congr (g := fun _ => φ (Iic wb)) rfl
      (fun i hi => by simp only [Finset.mem_range.1 hi, ↓reduceIte]),
      Finset.prod_const, Finset.card_range]
  simp only [lt_irrefl, ↓reduceIte]
  rw [h1, ENNReal.toReal_mul, ENNReal.toReal_pow]
  have h2 : (φ (Ioi wb)).toReal = 1 - lsCdf φ wb := by
    have : Ioi wb = (Iic wb)ᶜ := by ext; simp
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic, lsCdf]
  rw [h2, lsCdf, measureReal_def]

/-- LS, p. 168: `∑_{j ≥ 1} (1 − λ)λ^{j−1} = 1` for `0 ≤ λ < 1`. -/
theorem wait_prob_sum {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun n : ℕ => (1 - lam) * lam ^ n) 1 := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - lam)
  rwa [mul_inv_cancel₀ (sub_pos.2 h1).ne'] at this

/-- LS, p. 168: the mean waiting time `N̄ = ∑_{j ≥ 1} j(1 − λ)λ^{j−1} = (1 − λ)⁻¹`. -/
theorem wait_mean {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((1 - lam) * lam ^ n)) (1 - lam)⁻¹ := by
  have hn : ‖lam‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    (hasSum_geometric_of_lt_one h0 h1)).mul_left (1 - lam)
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  convert h using 1
  · funext n
    ring
  · field_simp
    ring

/-- LS, p. 169: the recursion `N̄ = (1 − λ)·1 + λ(1 + N̄)` has the unique solution
`N̄ = (1 − λ)⁻¹`. -/
theorem wait_recursive {lam N : ℝ} (h1 : lam < 1) :
    N = (1 - lam) * 1 + lam * (1 + N) ↔ N = (1 - lam)⁻¹ := by
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left (by linarith)
  · intro h
    rw [h]
    field_simp
    ring

/-- **Footnote 4** (LS, p. 168): the `z`-transform of `(1 − λ)λ^{j−1}`, `j ≥ 1`, is
`(1 − λ)z/(1 − λz)` for `|λz| < 1`. -/
theorem footnote_4 {lam z : ℝ} (hz : |lam * z| < 1) :
    HasSum (fun n : ℕ => (1 - lam) * lam ^ n * z ^ (n + 1))
      ((1 - lam) * z / (1 - lam * z)) := by
  have hn : ‖lam * z‖ < 1 := by rw [Real.norm_eq_abs]; exact hz
  have h := (hasSum_geometric_of_norm_lt_one hn).mul_left ((1 - lam) * z)
  have hp : 1 - lam * z ≠ 0 := by
    have := (abs_lt.1 hz).2
    linarith
  convert h using 1
  · funext n
    rw [mul_pow, pow_succ]
    ring
  · field_simp

/-- Footnote 4 (LS, p. 168): `h′(1) = 1/(1 − λ)`, the mean waiting time. -/
theorem footnote_4_deriv {lam : ℝ} (h1 : lam < 1) :
    HasDerivAt (fun z => (1 - lam) * z / (1 - lam * z)) (1 / (1 - lam)) 1 := by
  have hp : 1 - lam ≠ 0 := (sub_pos.2 h1).ne'
  have hd : HasDerivAt (fun z => 1 - lam * z) (-lam) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul lam).const_sub 1
  have h : HasDerivAt (fun z => (1 - lam) * z / (1 - lam * z))
      (((1 - lam) * 1 * (1 - lam * 1) - (1 - lam) * 1 * -lam) / (1 - lam * 1) ^ 2) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).const_mul (1 - lam)).div hd (by simpa using hp)
  convert h using 1
  field_simp
  ring

/-- The mean waiting time `N̄ = 1/(1 − F(w̄))` as a function of `c`. -/
noncomputable def waitMean (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  (1 - lsCdf φ (wstar φ hi c hβ0 hβ1))⁻¹

/-- LS, p. 169 (left to the reader): the mean waiting time is (weakly) increasing in `c`. -/
theorem wait_mean_mono_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (hlt : lsCdf φ (wstar φ hi c₂ hβ0 hβ1) < 1) :
    waitMean φ hi c₁ hβ0 hβ1 ≤ waitMean φ hi c₂ hβ0 hβ1 := by
  have hF := lsCdf_mono φ (example_8_1_1 hi hβ0 hβ1 hc).2
  exact inv_anti₀ (sub_pos.2 hlt) (by linarith)

/-- The offer distribution of `wait_mean_not_strictMono`: `0` or `10`, each with probability
`1/2`. -/
noncomputable def waitEx : Measure ℝ :=
  (2 : ENNReal)⁻¹ • Measure.dirac 0 + (2 : ENNReal)⁻¹ • Measure.dirac 10

theorem waitEx_isProb : IsProbabilityMeasure waitEx := ⟨by
  simp [waitEx, ENNReal.inv_two_add_inv_two]⟩

theorem waitEx_integrable : Integrable id waitEx :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

/-- Correction (LS, p. 169): the mean waiting time need not increase strictly with `c`. With
offers `0` or `10`, `F(w̄) = 1/2` whenever `0 ≤ w̄ < 10`, so `N̄ = 2` at `c = 1` and `c = 2`. -/
theorem wait_mean_not_strictMono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    @waitMean waitEx waitEx_isProb waitEx_integrable 1 β hβ0 hβ1 = 2 ∧
      @waitMean waitEx waitEx_isProb waitEx_integrable 2 β hβ0 hβ1 = 2 := by
  have := waitEx_isProb
  have hB : ∀ᵐ x ∂waitEx, x ≤ 10 := by
    rw [waitEx, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ≤ 10) measurableSet_Iic).2
      (by norm_num)) _, Measure.ae_smul_measure ((ae_dirac_iff (p := fun x : ℝ => x ≤ 10)
        measurableSet_Iic).2 le_rfl) _⟩
  have hF : ∀ w : ℝ, 0 ≤ w → w < 10 → lsCdf waitEx w = 1 / 2 := fun w h0 h10 => by
    simp only [lsCdf, waitEx, measureReal_def, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
    simp [h0, not_le.2 h10]
  have key : ∀ c : ℝ, 0 < c → c < 10 →
      @waitMean waitEx waitEx_isProb waitEx_integrable c β hβ0 hβ1 = 2 := fun c h0 h10 => by
    obtain ⟨h1, h2, h3⟩ := mc_wstar_bounds waitEx_integrable h0 h10 hβ0 hβ1 hB
    rw [waitMean, hF _ h2.le h3]
    norm_num
  exact ⟨key 1 (by norm_num) (by norm_num), key 2 (by norm_num) (by norm_num)⟩

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Firing (LS §6.3.5, pp. 169–171)

Each period after the first on a job, the worker is fired with probability `α ∈ (0, 1)`. With
`k = c + βEv̂`, the Bellman equation is
`v̂(w) = max{w + β(1 − α)v̂(w) + βαk, k}`.

* The scalar equation `x = max{a + γx, b}`, `0 ≤ γ < 1`, has the unique solution
  `max{a/(1 − γ), b}` (`fire_scalar`). So for each `w`,
  `v̂(w) = max{(w + βαk)/(1 − β(1 − α)), k}`, the form in the text, and footnote 5's variant `ṽ`
  has the analogous form (`footnote_5`).
* `k` is the unique fixed point of the `β`-contraction
  `G(k) = c + β∫ max{(w + βαk)/(1 − β(1 − α)), k} dF` (`fireG_contracting`, `fireK`); the
  resulting `v̂` solves the Bellman equation (`fire_bellman`) and is its only integrable solution
  (`fire_bellman_unique`).
* (6.3.8): the reservation wage `w̄ = (1 − β)k` satisfies `(w̄ + βαk)/(1 − β(1 − α)) = k`, i.e.
  `w̄/(1 − β) = c + β∫v̂ dF`; `v̂` has the reservation form (`eq_6_3_8`) and is nondecreasing
  (`footnote_6`).
* `v̂ ≤ v` and the reservation wage is lower with firing (`fire_le`); strictly, `v̂ < v`
  everywhere and `w̄_fire < w̄`, when `β > 0` and offers above the no-firing reservation wage have
  positive probability (`fire_lt`).

Departure. The text says `v̂ < v` everywhere and the reservation wage is strictly lower without
qualification. That needs a positive probability of acceptable offers: if every offer is `0`,
the worker never works and `v̂ = v`, `w̄_fire = w̄` (`fire_not_strict`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (gfun hstar wstar hstar_eq hstar_unique
  gfun_contracting gfun_mono fixedPoint_ge_of_le)

/-- The scalar equation `x = max{a + γx, b}` with `0 ≤ γ < 1` has the unique solution
`x = max{a/(1 − γ), b}`. -/
theorem fire_scalar {a b γ x : ℝ} (hγ1 : γ < 1) :
    x = max (a + γ * x) b ↔ x = max (a / (1 - γ)) b := by
  have hp : 0 < 1 - γ := sub_pos.2 hγ1
  constructor
  · intro h
    rcases le_total (a + γ * x) b with hab | hab
    · rw [max_eq_right hab] at h
      have : a / (1 - γ) ≤ b := by
        rw [div_le_iff₀ hp]
        subst h
        linarith
      rw [max_eq_right this, h]
    · rw [max_eq_left hab] at h
      have hx : x = a / (1 - γ) := by
        rw [eq_div_iff hp.ne']
        linarith
      rw [hx, max_eq_left]
      rw [← hx]
      linarith
  · intro h
    rcases le_total (a / (1 - γ)) b with hab | hab
    · rw [max_eq_right hab] at h
      subst h
      rw [div_le_iff₀ hp] at hab
      rw [max_eq_right (by linarith)]
    · rw [max_eq_left hab] at h
      have : a + γ * x = x := by
        rw [h]
        field_simp
        ring
      rw [this, max_eq_left (by rw [h]; exact hab)]

variable {φ : Measure ℝ} [IsProbabilityMeasure φ]

/-- The map `G(k) = c + β∫ max{(w + βαk)/(1 − β(1 − α)), k} dF` whose fixed point is
`k = c + βEv̂`. -/
noncomputable def fireG (φ : Measure ℝ) (c β α k : ℝ) : ℝ :=
  c + β * ∫ x, max ((x + β * α * k) / (1 - β * (1 - α))) k ∂φ

theorem fire_integrable (hi : Integrable id φ) (β α k : ℝ) :
    Integrable (fun x => max ((x + β * α * k) / (1 - β * (1 - α))) k) φ :=
  ((hi.add (integrable_const _)).div_const _).sup (integrable_const k)

theorem fire_D_pos {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) :
    0 < 1 - β * (1 - α) := by
  nlinarith

/-- LS, p. 170: `G` is a `β`-contraction. -/
theorem fireG_contracting (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : ContractingWith ⟨β, hβ0⟩ (fireG φ c β α) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, fireG, fireG, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0, ← integral_sub (fire_integrable hi β α k) (fire_integrable hi β α k')]
  refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans ?_) hβ0
  have hcoef : β * α / (1 - β * (1 - α)) ≤ 1 := by
    rw [div_le_one hD]
    nlinarith
  calc ∫ x, |max ((x + β * α * k) / (1 - β * (1 - α))) k -
        max ((x + β * α * k') / (1 - β * (1 - α))) k'| ∂φ
      ≤ ∫ _, |k - k'| ∂φ := integral_mono
        ((fire_integrable hi β α k).sub (fire_integrable hi β α k')).abs
        (integrable_const _) fun x => by
          refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ le_rfl)
          have : (x + β * α * k) / (1 - β * (1 - α)) - (x + β * α * k') / (1 - β * (1 - α)) =
              β * α / (1 - β * (1 - α)) * (k - k') := by
            field_simp
            ring
          rw [this, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hβ0 hα0) hD.le)]
          exact mul_le_of_le_one_left (abs_nonneg _) hcoef
    _ = |k - k'| := by simp

theorem fireG_mono (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : Monotone (fireG φ c β α) := fun k k' hk => by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
    (fire_integrable hi β α k) (fire_integrable hi β α k') fun x => max_le_max ?_ hk) hβ0)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hβ0 hα0]) hD.le

/-- The value of search with firing, `k = c + βEv̂`, the fixed point of `G`. -/
noncomputable def fireK (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) : ℝ :=
  ContractingWith.fixedPoint _ (fireG_contracting hi c hβ0 hβ1 hα0)

/-- The value function with firing, `v̂(w) = max{(w + βαk)/(1 − β(1 − α)), k}`. -/
noncomputable def fireVal (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (w : ℝ) : ℝ :=
  max ((w + β * α * fireK φ hi c hβ0 hβ1 hα0) / (1 - β * (1 - α)))
    (fireK φ hi c hβ0 hβ1 hα0)

theorem fireK_eq (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    fireK φ hi c hβ0 hβ1 hα0 = c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ :=
  (ContractingWith.fixedPoint_isFixedPt (fireG_contracting hi c hβ0 hβ1 hα0)).symm

/-- LS, p. 170: `v̂` solves the Bellman equation
`v̂(w) = max{w + β(1 − α)v̂(w) + βα[c + βEv̂], c + βEv̂}`. -/
theorem fire_bellman (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) (w : ℝ) :
    fireVal φ hi c hβ0 hβ1 hα0 w =
      max (w + β * (1 - α) * fireVal φ hi c hβ0 hβ1 hα0 w +
        β * α * (c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ))
        (c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ) := by
  rw [← fireK_eq]
  have h := (fire_scalar (a := w + β * α * fireK φ hi c hβ0 hβ1 hα0)
    (b := fireK φ hi c hβ0 hβ1 hα0) (x := fireVal φ hi c hβ0 hβ1 hα0 w)
    (by nlinarith)).2 rfl
  refine h.trans ?_
  congr 1
  ring

/-- LS, p. 170: the Bellman equation with firing has no other integrable solution. -/
theorem fire_bellman_unique (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 ≤ α) {v : ℝ → ℝ}
    (hb : ∀ w, v w = max (w + β * (1 - α) * v w + β * α * (c + β * ∫ x, v x ∂φ))
      (c + β * ∫ x, v x ∂φ)) : v = fireVal φ hi c hβ0 hβ1 hα0 := by
  set k := c + β * ∫ x, v x ∂φ with hk
  have hγ1 : β * (1 - α) < 1 := by nlinarith
  have hv : v = fun w => max ((w + β * α * k) / (1 - β * (1 - α))) k := funext fun w => by
    have h := hb w
    rw [show w + β * (1 - α) * v w + β * α * k = (w + β * α * k) + β * (1 - α) * v w by ring]
      at h
    exact (fire_scalar (a := w + β * α * k) (b := k) (x := v w) hγ1).1 h
  have hfix : fireG φ c β α k = k := by
    rw [fireG]
    conv_rhs => rw [hk, hv]
  have hkK : k = fireK φ hi c hβ0 hβ1 hα0 :=
    ContractingWith.fixedPoint_unique (fireG_contracting hi c hβ0 hβ1 hα0) hfix
  rw [hv]
  funext w
  rw [fireVal, ← hkK]

/-- **(6.3.8)** (LS, p. 170): with `w̄ = (1 − β)k`, `(w̄ + βα[c + βEv̂])/(1 − β(1 − α)) = c + βEv̂`,
i.e. `w̄/(1 − β) = c + β∫v̂ dF`; and `v̂(w) = (w + βα[c + βEv̂])/(1 − β(1 − α))` for `w ≥ w̄`,
`v̂(w) = c + βEv̂` for `w ≤ w̄`. -/
theorem eq_6_3_8 (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    let k := fireK φ hi c hβ0 hβ1 hα0
    let wb := (1 - β) * k
    (wb + β * α * k) / (1 - β * (1 - α)) = k ∧
      wb / (1 - β) = c + β * ∫ x, fireVal φ hi c hβ0 hβ1 hα0 x ∂φ ∧
        (∀ w, wb ≤ w → fireVal φ hi c hβ0 hβ1 hα0 w = (w + β * α * k) / (1 - β * (1 - α))) ∧
          ∀ w, w ≤ wb → fireVal φ hi c hβ0 hβ1 hα0 w = k := by
  intro k wb
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : (wb + β * α * k) / (1 - β * (1 - α)) = k := by
    rw [div_eq_iff hD.ne']
    ring
  refine ⟨h1, ?_, fun w hw => max_eq_left ?_, fun w hw => max_eq_right ?_⟩
  · rw [mul_div_cancel_left₀ _ hp.ne']
    exact fireK_eq hi c hβ0 hβ1 hα0
  · calc k = (wb + β * α * k) / (1 - β * (1 - α)) := h1.symm
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hD.le
  · calc (w + β * α * k) / (1 - β * (1 - α)) ≤ (wb + β * α * k) / (1 - β * (1 - α)) :=
        div_le_div_of_nonneg_right (by linarith) hD.le
      _ = k := h1

/-- **Footnote 6** (LS, p. 170): `v̂` is nondecreasing in `w`. -/
theorem footnote_6 (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) : Monotone (fireVal φ hi c hβ0 hβ1 hα0) := fun w w' h =>
  max_le_max (div_le_div_of_nonneg_right (by linarith) (fire_D_pos hβ0 hβ1 hα0).le) le_rfl

/-- **Footnote 5** (LS, p. 170): if a fired worker draws a new offer at once, the Bellman equation
`ṽ(w) = max{w + β(1 − α)ṽ(w) + βα∫ṽ dF, c + β∫ṽ dF}` is solved pointwise by
`ṽ(w) = max{(w + βα∫ṽ dF)/(1 − β(1 − α)), c + β∫ṽ dF}`. -/
theorem footnote_5 {β α m c x w : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) :
    x = max (w + β * (1 - α) * x + β * α * m) (c + β * m) ↔
      x = max ((w + β * α * m) / (1 - β * (1 - α))) (c + β * m) := by
  rw [← fire_scalar (by nlinarith)]
  constructor <;> intro h <;> refine h.trans ?_ <;> congr 1 <;> ring

/-- The firing map lies below the no-firing map: `(w + βαk)/(1 − β(1 − α))` is a convex
combination of `w/(1 − β)` and `k`. -/
theorem fire_comb_le {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α)
    (w k : ℝ) : max ((w + β * α * k) / (1 - β * (1 - α))) k ≤ max (w / (1 - β)) k := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine max_le ?_ (le_max_right _ _)
  rw [div_le_iff₀ hD]
  rcases le_total (w / (1 - β)) k with h | h
  · have hw : w ≤ (1 - β) * k := by rw [div_le_iff₀ hp] at h; linarith
    have := le_max_right (w / (1 - β)) k
    nlinarith
  · have hw : (1 - β) * k ≤ w := by rw [le_div_iff₀ hp] at h; linarith
    have e : w / (1 - β) * (1 - β * (1 - α)) = w + β * α * (w / (1 - β)) := by
      field_simp
      ring
    have := le_max_left (w / (1 - β)) k
    nlinarith [mul_nonneg hβ0 hα0]

/-- LS, pp. 170–171: with firing the value is lower, `v̂ ≤ v`, and so is the reservation wage,
`(1 − β)k ≤ w̄`. -/
theorem fire_le (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) :
    fireK φ hi c hβ0 hβ1 hα0 ≤ hstar φ hi c hβ0 hβ1 ∧
      (1 - β) * fireK φ hi c hβ0 hβ1 hα0 ≤ wstar φ hi c hβ0 hβ1 ∧
        ∀ w, fireVal φ hi c hβ0 hβ1 hα0 w ≤ mcVal φ hi c hβ0 hβ1 w := by
  have hk : fireK φ hi c hβ0 hβ1 hα0 ≤ hstar φ hi c hβ0 hβ1 :=
    fixedPoint_ge_of_le (g₁ := fireG φ c β α) (gfun_contracting hi c hβ0 hβ1)
      (gfun_mono hi c hβ0) (fun k => add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (integral_mono (fire_integrable hi β α k) ((hi.div_const _).sup (integrable_const k))
          fun x => fire_comb_le hβ0 hβ1 hα0 x k) hβ0))
      (ContractingWith.fixedPoint_isFixedPt _)
  refine ⟨hk, mul_le_mul_of_nonneg_left hk (sub_pos.2 hβ1).le, fun w => ?_⟩
  exact (fire_comb_le hβ0 hβ1 hα0 w _).trans (max_le_max le_rfl hk)

/-- LS, pp. 170–171: if `β > 0`, `α > 0` and offers above the no-firing reservation wage `w̄`
have positive probability, then `k < h*`, the reservation wage is strictly lower with firing,
and `v̂ < v` everywhere. -/
theorem fire_lt (hi : Integrable id φ) (c : ℝ) {β α : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα0 : 0 < α) (hpos : φ (Ioi (wstar φ hi c hβ0.le hβ1)) ≠ 0) :
    fireK φ hi c hβ0.le hβ1 hα0.le < hstar φ hi c hβ0.le hβ1 ∧
      (1 - β) * fireK φ hi c hβ0.le hβ1 hα0.le < wstar φ hi c hβ0.le hβ1 ∧
        ∀ w, fireVal φ hi c hβ0.le hβ1 hα0.le w < mcVal φ hi c hβ0.le hβ1 w := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hD := fire_D_pos hβ0.le hβ1 hα0.le
  obtain ⟨hle, -, -⟩ := fire_le hi c hβ0.le hβ1 hα0.le
  set h := hstar φ hi c hβ0.le hβ1
  set k := fireK φ hi c hβ0.le hβ1 hα0.le
  have hstrict : ∀ x, h < x / (1 - β) →
      max ((x + β * α * h) / (1 - β * (1 - α))) h < max (x / (1 - β)) h := fun x hx => by
    rw [max_eq_left hx.le]
    refine max_lt ?_ hx
    rw [div_lt_iff₀ hD]
    have e : x / (1 - β) * (1 - β * (1 - α)) = x + β * α * (x / (1 - β)) := by
      field_simp
      ring
    rw [e]
    have := mul_lt_mul_of_pos_left hx (mul_pos hβ0 hα0)
    linarith
  have hk : k < h := by
    refine lt_of_le_of_ne hle fun hkh => ?_
    have hfixK : fireG φ c β α k = k := ContractingWith.fixedPoint_isFixedPt _
    rw [hkh] at hfixK
    have hfixH : gfun φ id c β h = h := hstar_eq φ hi c hβ0.le hβ1
    have hlt : ∫ x, max ((x + β * α * h) / (1 - β * (1 - α))) h ∂φ <
        ∫ x, max (x / (1 - β)) h ∂φ := by
      have hf := fire_integrable hi β α h
      have hg : Integrable (fun x => max (x / (1 - β)) h) φ :=
        (hi.div_const _).sup (integrable_const h)
      have hnn : 0 ≤ᵐ[φ] fun x => max (x / (1 - β)) h -
          max ((x + β * α * h) / (1 - β * (1 - α))) h :=
        Filter.Eventually.of_forall fun x => sub_nonneg.2 (fire_comb_le hβ0.le hβ1 hα0.le x h)
      have hpos' := (integral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)).2 (by
        refine lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono fun x hx => ?_)
        have hx' : h < x / (1 - β) := by
          rw [lt_div_iff₀ hp]
          have : wstar φ hi c hβ0.le hβ1 = (1 - β) * h := rfl
          rw [mem_Ioi, this] at hx
          linarith
        exact sub_ne_zero.2 (hstrict x hx').ne')
      rw [integral_sub hg hf] at hpos'
      linarith
    have := mul_lt_mul_of_pos_left hlt hβ0
    rw [fireG] at hfixK
    rw [gfun] at hfixH
    change c + β * ∫ x, max (x / (1 - β)) h ∂φ = h at hfixH
    linarith
  refine ⟨hk, mul_lt_mul_of_pos_left hk hp, fun w => ?_⟩
  rw [fireVal, mcVal]
  refine max_lt ?_ (hk.trans_le (le_max_right _ _))
  rcases le_or_gt (w / (1 - β)) k with hw | hw
  · refine lt_of_le_of_lt ?_ (hk.trans_le (le_max_right _ _))
    have := (max_le_iff.1 ((fire_comb_le hβ0.le hβ1 hα0.le w k).trans
      (max_eq_right hw).le)).1
    exact this
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [div_lt_iff₀ hD]
    have e : w / (1 - β) * (1 - β * (1 - α)) = w + β * α * (w / (1 - β)) := by
      field_simp
      ring
    rw [e]
    have := mul_lt_mul_of_pos_left hw (mul_pos hβ0 hα0)
    linarith

/-- Correction (LS, p. 171): without acceptable offers, firing changes nothing. If every offer is
`0` and `c = 1`, then `k = h* = 1/(1 − β)`, the two reservation wages coincide and
`v̂(0) = v(0)`. -/
theorem fire_not_strict {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α)
    (hi : Integrable id (Measure.dirac (0 : ℝ))) :
    fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = hstar (Measure.dirac 0) hi 1 hβ0 hβ1 ∧
      (1 - β) * fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = wstar (Measure.dirac 0) hi 1 hβ0 hβ1 ∧
        fireVal (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 0 = mcVal (Measure.dirac 0) hi 1 hβ0 hβ1 0 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hD := fire_D_pos hβ0 hβ1 hα0
  set k0 := 1 / (1 - β)
  have hk0 : 0 < k0 := by positivity
  have e : (1 - β) * k0 = 1 := by simp only [k0]; field_simp
  have hh : hstar (Measure.dirac 0) hi 1 hβ0 hβ1 = k0 := by
    refine (hstar_unique _ hi 1 hβ0 hβ1 ?_).symm
    rw [gfun, integral_dirac]
    simp only [id, zero_div]
    rw [max_eq_right hk0.le]
    linear_combination (-1 : ℝ) * e
  have hk : fireK (Measure.dirac 0) hi 1 hβ0 hβ1 hα0 = k0 := by
    refine (ContractingWith.fixedPoint_unique (fireG_contracting hi 1 hβ0 hβ1 hα0) ?_).symm
    change fireG (Measure.dirac 0) 1 β α k0 = k0
    rw [fireG, integral_dirac, zero_add]
    have : β * α * k0 / (1 - β * (1 - α)) ≤ k0 := by
      rw [div_le_iff₀ hD]
      nlinarith
    rw [max_eq_right this]
    linear_combination (-1 : ℝ) * e
  refine ⟨hk.trans hh.symm, by rw [hk, wstar, hh], ?_⟩
  rw [fireVal, mcVal, hk, hh, zero_div]
  rw [zero_add, max_eq_right (by rw [div_le_iff₀ hD]; nlinarith), max_eq_right hk0.le]

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A lake model (LS §6.4, pp. 171–172)

With separation rate `α` and job-finding rate `1 − F(w̄)` (here `f = F(w̄)`), the unemployment rate
obeys `U_{t+1} = α(1 − U_t) + F(w̄)U_t`. This is AKMM's lake model `lakeNext` with
`λ = 1 − F(w̄)` and `σ = α` (`lake_next_eq`).

* (6.4.1): the stationary rate is `U = α/(α + 1 − F(w̄))` (`eq_6_4_1`), the ratio of the mean
  unemployment duration `[1 − F(w̄)]⁻¹` to the sum of the mean durations of unemployment and
  employment `α⁻¹` (`eq_6_4_1_duration`).
* From any `U₀`, `U_t → U` (`lake_tendsto_U`), by AKMM's `lake_tendsto`.
-/

namespace LS.SearchUnemployment

open Filter Topology

/-- LS, p. 171: the law of motion `U_{t+1} = α(1 − U_t) + F(w̄)U_t`. -/
def lakeU (α f U : ℝ) : ℝ := α * (1 - U) + f * U

/-- LS, p. 171: `U_{t+1}` is AKMM's lake map with `λ = 1 − F(w̄)` and `σ = α`. -/
theorem lake_next_eq (α f U : ℝ) :
    lakeU α f U = AKMM.FrictionalLaborMarkets.lakeNext (1 - f) α U := by
  rw [lakeU, AKMM.FrictionalLaborMarkets.lakeNext]
  ring

/-- **(6.4.1)** (LS, p. 171): if `α + 1 − F(w̄) > 0`, the unique stationary unemployment rate is
`U = α/(α + 1 − F(w̄))`. -/
theorem eq_6_4_1 {α f : ℝ} (h : 0 < α + 1 - f) (U : ℝ) :
    lakeU α f U = U ↔ U = α / (α + 1 - f) := by
  rw [lake_next_eq, AKMM.FrictionalLaborMarkets.eq_20_2 (by linarith)]
  constructor <;> intro hU <;> rw [hU] <;> congr 1 <;> ring

/-- **(6.4.1)** (LS, p. 171), duration form: with `0 < α` and `F(w̄) < 1`,
`U = [1 − F(w̄)]⁻¹/([1 − F(w̄)]⁻¹ + α⁻¹)`. -/
theorem eq_6_4_1_duration {α f : ℝ} (hα : 0 < α) (hf : f < 1) :
    α / (α + 1 - f) = (1 - f)⁻¹ / ((1 - f)⁻¹ + α⁻¹) := by
  have h1 : 1 - f ≠ 0 := (sub_pos.2 hf).ne'
  have h2 : α + 1 - f ≠ 0 := (by linarith : 0 < α + 1 - f).ne'
  have h3 : (1 - f)⁻¹ + α⁻¹ ≠ 0 := (add_pos (inv_pos.2 (sub_pos.2 hf)) (inv_pos.2 hα)).ne'
  rw [div_eq_div_iff h2 h3]
  field_simp
  ring

/-- LS, p. 171: for `0 < α < 1` and `0 < F(w̄) < 1`, the unemployment rate converges to the
stationary rate (6.4.1) from any initial rate. -/
theorem lake_tendsto_U {α f : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hf0 : 0 < f) (hf1 : f < 1)
    {U : ℕ → ℝ} (hU : ∀ t, U (t + 1) = lakeU α f (U t)) :
    Tendsto U atTop (𝓝 (α / (α + 1 - f))) := by
  have h := AKMM.FrictionalLaborMarkets.lake_tendsto (lam := 1 - f) (σ := α) (by linarith)
    (by linarith) hα0 hα1 (u := U) fun t => by rw [hU t, lake_next_eq]
  have e : α / (1 - f + α) = α / (α + 1 - f) := by congr 1; ring
  rwa [e] at h

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A model of career choice (LS §6.5, pp. 173–177)

Neal's model: careers `θ ∼ F` and jobs `ε ∼ G` (probability measures `μF`, `μG` on `ℝ` with
integrable means), earnings `θ + ε`, and the Bellman equation (6.5.1)
`v(θ, ε) = max{θ + ε + βv(θ, ε), C(θ), Q}` with
`C(θ) = θ + ∫[ε′ + βv(θ, ε′)] dG` (new job) and `Q = ∫∫[θ′ + ε′ + βv(θ′, ε′)] dG dF` (new life).

The solution is built from two scalar fixed points, which is how the text reasons about `C`
and `Q`.

* For fixed `θ` and `Q`, the value `M(θ, Q) = max{C(θ), Q}` of not staying is the fixed point of
  the `β`-contraction `M ↦ max{θ + ∫[ε′ + β max{(θ + ε′)/(1 − β), M}] dG, Q}` (`nealM`); it is
  `1`-Lipschitz in `Q`, Lipschitz and nondecreasing in `θ`.
* `Q` is the fixed point of the `β`-contraction `Q ↦ ∫ C_Q(θ′) dF` (`nealQ`), and
  `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, Q)}` (`nealV`) solves (6.5.1) (`eq_6_5_1`), is its only
  solution (`neal_bellman_unique`), and is nondecreasing in `θ` and in `ε` (`neal_v_mono`).
* (6.5.2): staying put is optimal iff `(θ + ε)/(1 − β) ≥ max{C(θ), Q}`, and then
  `v = (θ + ε)/(1 − β)` (`eq_6_5_2`); equivalently `ε ≥ ε̄(θ) =
  max{(1 − β)C(θ) − θ, (1 − β)Q − θ}` (`neal_epsbar`). In the new-life region `v = Q`
  (`neal_newlife`).
* (6.5.3)–(6.5.4): `C` is continuous and strictly increasing (`neal_C_strictMono`,
  `neal_C_continuous`), so the careers retained, `C(θ) ≥ Q`, are those `θ ≥ θ̄` with
  `C(θ̄) = Q` (`eq_6_5_4`), and `θ̄` exists when `C` crosses `Q` (`neal_thetabar_exists`).
* (6.5.5): `J(ε) = max{ε/(1 − β), ε + β∫J dG}` has at most one integrable solution
  (`neal_J_unique`); for every retained career, `J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]` solves it,
  `C(θ) = θ/(1 − β) + ∫J dG` and `ε̄(θ) = (1 − β)∫J dG` (`eq_6_5_5`), so the reservation job
  `ε̄` does not depend on `θ ≥ θ̄` (`neal_epsbar_indep`).

Departure. The text solves (6.5.4) for `θ̄` without conditions; a root needs `C` to cross `Q`
(`C` is continuous and strictly increasing, so the root is unique when it exists).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (fixedPoint_ge_of_le)

variable {μF μG : Measure ℝ} [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]

/-- The value of drawing a new job while keeping `θ`, given the value `M` of not staying:
`a(θ, M) = θ + ∫[ε′ + β max{(θ + ε′)/(1 − β), M}] dG`. -/
noncomputable def nealA (μG : Measure ℝ) (β θ M : ℝ) : ℝ :=
  θ + ∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG

theorem neal_integrable (hG : Integrable id μG) (β θ M : ℝ) :
    Integrable (fun e => e + β * max ((θ + e) / (1 - β)) M) μG :=
  hG.add (((((integrable_const θ).add hG).div_const _).sup (integrable_const M)).const_mul β)

theorem neal_A_diff (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' M M' : ℝ) :
    |nealA μG β θ M - nealA μG β θ' M'| ≤ |θ - θ'| / (1 - β) + β * |M - M'| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hI : |∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG -
      ∫ e, (e + β * max ((θ' + e) / (1 - β)) M') ∂μG| ≤
        β * (|θ - θ'| / (1 - β) + |M - M'|) := by
    rw [← integral_sub (neal_integrable hG β θ M) (neal_integrable hG β θ' M')]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ e, |e + β * max ((θ + e) / (1 - β)) M - (e + β * max ((θ' + e) / (1 - β)) M')| ∂μG
        ≤ ∫ _, β * (|θ - θ'| / (1 - β) + |M - M'|) ∂μG := integral_mono
          ((neal_integrable hG β θ M).sub (neal_integrable hG β θ' M')).abs
          (integrable_const _) fun e => by
            have e1 : e + β * max ((θ + e) / (1 - β)) M - (e + β * max ((θ' + e) / (1 - β)) M')
                = β * (max ((θ + e) / (1 - β)) M - max ((θ' + e) / (1 - β)) M') := by ring
            rw [e1, abs_mul, abs_of_nonneg hβ0]
            refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans ?_) hβ0
            have e2 : (θ + e) / (1 - β) - (θ' + e) / (1 - β) = (θ - θ') / (1 - β) := by ring
            rw [e2, abs_div, abs_of_pos hp]
            exact max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hp.le))
      _ = β * (|θ - θ'| / (1 - β) + |M - M'|) := by simp
  have e3 : nealA μG β θ M - nealA μG β θ' M' = (θ - θ') +
      (∫ e, (e + β * max ((θ + e) / (1 - β)) M) ∂μG -
        ∫ e, (e + β * max ((θ' + e) / (1 - β)) M') ∂μG) := by
    rw [nealA, nealA]
    ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have e4 : |θ - θ'| + β * (|θ - θ'| / (1 - β) + |M - M'|) =
      |θ - θ'| / (1 - β) + β * |M - M'| := by
    field_simp
    ring
  linarith

theorem neal_A_mono (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ θ' M M' : ℝ}
    (hθ : θ ≤ θ') (hM : M ≤ M') : nealA μG β θ M ≤ nealA μG β θ' M' := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine add_le_add hθ (integral_mono (neal_integrable hG β θ M) (neal_integrable hG β θ' M')
    fun e => add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max ?_ hM) hβ0))
  exact div_le_div_of_nonneg_right (by linarith) hp.le

/-- The map `M ↦ max{a(θ, M), Q}` is a `β`-contraction. -/
theorem neal_contracting (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (Q θ : ℝ) : ContractingWith ⟨β, hβ0⟩ (fun M => max (nealA μG β θ M) Q) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun M M' => by
    rw [Real.dist_eq, Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := neal_A_diff hG hβ0 hβ1 θ θ M M'
    simp only [sub_self, abs_zero, zero_div, zero_add] at this
    exact this⟩

/-- `M(θ, Q) = max{C(θ), Q}`, the value of not staying put. -/
noncomputable def nealM (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) : ℝ :=
  ContractingWith.fixedPoint _ (neal_contracting hG hβ0 hβ1 Q θ)

theorem nealM_eq (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) :
    max (nealA μG β θ (nealM μG hG hβ0 hβ1 Q θ)) Q = nealM μG hG hβ0 hβ1 Q θ :=
  ContractingWith.fixedPoint_isFixedPt (neal_contracting hG hβ0 hβ1 Q θ)

theorem nealM_unique (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {Q θ M : ℝ}
    (h : max (nealA μG β θ M) Q = M) : M = nealM μG hG hβ0 hβ1 Q θ :=
  ContractingWith.fixedPoint_unique (neal_contracting hG hβ0 hβ1 Q θ) h

/-- `M(θ, ·)` is `1`-Lipschitz. -/
theorem nealM_lip_Q (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q Q' θ : ℝ) :
    |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| ≤ |Q - Q'| := by
  have h1 : |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| ≤
      max (β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ|) |Q - Q'| := by
    conv_lhs => rw [← nealM_eq hG hβ0 hβ1 Q θ, ← nealM_eq hG hβ0 hβ1 Q' θ]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max ?_ le_rfl)
    have := neal_A_diff hG hβ0 hβ1 θ θ (nealM μG hG hβ0 hβ1 Q θ) (nealM μG hG hβ0 hβ1 Q' θ)
    simpa using this
  by_contra hlt
  have hlt' := not_le.1 hlt
  rcases le_total (β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ|) |Q - Q'| with h | h
  · rw [max_eq_right h] at h1
    linarith
  · rw [max_eq_left h] at h1
    have : 0 < |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q' θ| :=
      lt_of_le_of_lt (abs_nonneg _) hlt'
    nlinarith

/-- `M(·, Q)` is Lipschitz with constant `1/(1 − β)²`. -/
theorem nealM_lip_θ (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ θ' : ℝ) :
    |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤ |θ - θ'| / (1 - β) ^ 2 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤ |θ - θ'| / (1 - β) +
      β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| := by
    conv_lhs => rw [← nealM_eq hG hβ0 hβ1 Q θ, ← nealM_eq hG hβ0 hβ1 Q θ']
    exact (abs_max_sub_max_le_abs _ _ _).trans (neal_A_diff hG hβ0 hβ1 θ θ' _ _)
  have h2 : (1 - β) * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤
      |θ - θ'| / (1 - β) := by linarith
  rw [le_div_iff₀ (pow_pos hp 2)]
  have := mul_le_mul_of_nonneg_left h2 hp.le
  have e : (1 - β) * (|θ - θ'| / (1 - β)) = |θ - θ'| := by field_simp
  nlinarith

theorem nealM_mono_θ (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) :
    Monotone (nealM μG hG hβ0 hβ1 Q) := fun θ θ' hθ =>
  fixedPoint_ge_of_le (neal_contracting hG hβ0 hβ1 Q θ')
    (fun _ _ hM => max_le_max (neal_A_mono hG hβ0 hβ1 le_rfl hM) le_rfl)
    (fun _ => max_le_max (neal_A_mono hG hβ0 hβ1 hθ le_rfl) le_rfl) (nealM_eq hG hβ0 hβ1 Q θ)

/-- The value of a new job with career `θ`, `C_Q(θ) = a(θ, M(θ, Q))`. -/
noncomputable def nealCQ (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q θ : ℝ) : ℝ :=
  nealA μG β θ (nealM μG hG hβ0 hβ1 Q θ)

theorem nealCQ_lip (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) :
    LipschitzWith ⟨2 / (1 - β) ^ 2, by have := sub_pos.2 hβ1; positivity⟩
      (nealCQ μG hG hβ0 hβ1 Q) := LipschitzWith.of_dist_le_mul fun θ θ' => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ 2 / (1 - β) ^ 2 * |θ - θ'|
  refine (neal_A_diff hG hβ0 hβ1 θ θ' _ _).trans ?_
  have h1 := nealM_lip_θ hG hβ0 hβ1 Q θ θ'
  have h2 : |θ - θ'| / (1 - β) ≤ |θ - θ'| / (1 - β) ^ 2 := by
    refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hp 2) ?_
    nlinarith
  have h3 : β * |nealM μG hG hβ0 hβ1 Q θ - nealM μG hG hβ0 hβ1 Q θ'| ≤
      |θ - θ'| / (1 - β) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hβ0
    have h4 : β * (|θ - θ'| / (1 - β) ^ 2) ≤ |θ - θ'| / (1 - β) ^ 2 :=
      mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (pow_pos hp 2).le) hβ1.le
    linarith
  have e : 2 / (1 - β) ^ 2 * |θ - θ'| = |θ - θ'| / (1 - β) ^ 2 + |θ - θ'| / (1 - β) ^ 2 := by
    ring
  linarith

theorem neal_integrable_of_lipschitz {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {K : NNReal} {f : ℝ → ℝ} (hf : LipschitzWith K f) : Integrable f μ := by
  refine Integrable.mono' (g := fun x => |f 0| + K * |x|)
    ((integrable_const _).add (hi.abs.const_mul _))
    hf.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have := hf.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
  rw [Real.norm_eq_abs]
  have h := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- The map `Q ↦ ∫ C_Q(θ′) dF(θ′)` whose fixed point is the value of a new life. -/
noncomputable def nealPhi (μF μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (Q : ℝ) : ℝ :=
  ∫ θ, nealCQ μG hG hβ0 hβ1 Q θ ∂μF

theorem nealPhi_contracting (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (nealPhi μF μG hG hβ0 hβ1) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq, nealPhi, nealPhi,
      ← integral_sub (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q))
        (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q'))]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ θ, |nealCQ μG hG hβ0 hβ1 Q θ - nealCQ μG hG hβ0 hβ1 Q' θ| ∂μF
        ≤ ∫ _, β * |Q - Q'| ∂μF := integral_mono
          ((neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q)).sub
            (neal_integrable_of_lipschitz hF (nealCQ_lip hG hβ0 hβ1 Q'))).abs
          (integrable_const _) fun θ => by
            refine (neal_A_diff hG hβ0 hβ1 θ θ _ _).trans ?_
            simpa using mul_le_mul_of_nonneg_left (nealM_lip_Q hG hβ0 hβ1 Q Q' θ) hβ0
      _ = β * |Q - Q'| := by simp
      _ = _ := rfl⟩

/-- The value of drawing a new career-job pair, `Q`. -/
noncomputable def nealQ (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  ContractingWith.fixedPoint _ (nealPhi_contracting hF hG hβ0 hβ1)

/-- The value function `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, Q)}`. -/
noncomputable def nealV (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ e : ℝ) : ℝ :=
  max ((θ + e) / (1 - β)) (nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ)

/-- `C(θ) = θ + ∫[ε′ + βv(θ, ε′)] dG(ε′)`, the value of keeping `θ` and drawing a new job. -/
noncomputable def nealC (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : ℝ) : ℝ :=
  θ + ∫ e, (e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG

theorem nealC_eq (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ : ℝ) :
    nealC μF μG hF hG hβ0 hβ1 θ = nealCQ μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ := rfl

theorem nealM_eq_max (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ : ℝ) :
    nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ =
      max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) :=
  (nealM_eq hG hβ0 hβ1 _ θ).symm

theorem nealQ_eq (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    nealQ μF μG hF hG hβ0 hβ1 = ∫ θ, ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG ∂μF := by
  have h : nealPhi μF μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) = nealQ μF μG hF hG hβ0 hβ1 :=
    ContractingWith.fixedPoint_isFixedPt (nealPhi_contracting hF hG hβ0 hβ1)
  rw [← h, nealPhi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  change θ + ∫ e, (e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG =
    ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG
  have hI : Integrable (fun e => e + β * nealV μF μG hF hG hβ0 hβ1 θ e) μG :=
    neal_integrable hG β θ (nealM μG hG hβ0 hβ1 (nealQ μF μG hF hG hβ0 hβ1) θ)
  have : ∫ e, (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) ∂μG =
      ∫ e, (θ + (e + β * nealV μF μG hF hG hβ0 hβ1 θ e)) ∂μG := by
    congr 1
    funext e
    ring
  rw [this, integral_add (integrable_const θ) hI]
  simp

/-- **(6.5.1)** (LS, p. 173): `v` solves Neal's Bellman equation
`v(θ, ε) = max{θ + ε + βv(θ, ε), θ + ∫[ε′ + βv(θ, ε′)] dG, ∫∫[θ′ + ε′ + βv(θ′, ε′)] dG dF}`. -/
theorem eq_6_5_1 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    nealV μF μG hF hG hβ0 hβ1 θ e =
      max (max (θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e) (nealC μF μG hF hG hβ0 hβ1 θ))
        (∫ θ', ∫ e', (θ' + e' + β * nealV μF μG hF hG hβ0 hβ1 θ' e') ∂μG ∂μF) := by
  rw [← nealQ_eq, max_assoc, ← nealM_eq_max]
  exact (fire_scalar hβ1).2 rfl

/-- LS, p. 173: (6.5.1) has no other solution: any `v` satisfying it equals `nealV`. -/
theorem neal_bellman_unique (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {v : ℝ → ℝ → ℝ}
    (hb : ∀ θ e, v θ e = max (max (θ + e + β * v θ e) (θ + ∫ e', (e' + β * v θ e') ∂μG))
      (∫ θ', ∫ e', (θ' + e' + β * v θ' e') ∂μG ∂μF)) :
    v = nealV μF μG hF hG hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set Q := ∫ θ', ∫ e', (θ' + e' + β * v θ' e') ∂μG ∂μF
  set Cv : ℝ → ℝ := fun θ => θ + ∫ e', (e' + β * v θ e') ∂μG
  have hform : ∀ θ e, v θ e = max ((θ + e) / (1 - β)) (max (Cv θ) Q) := fun θ e => by
    have := hb θ e
    rw [max_assoc] at this
    exact (fire_scalar hβ1).1 this
  have hM : ∀ θ, max (Cv θ) Q = nealM μG hG hβ0 hβ1 Q θ := fun θ => by
    refine nealM_unique hG hβ0 hβ1 ?_
    congr 1
    change θ + ∫ e', (e' + β * max ((θ + e') / (1 - β)) (max (Cv θ) Q)) ∂μG = Cv θ
    simp only [Cv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    change _ = e + β * v θ e
    rw [hform θ e]
  have hv : ∀ θ e, v θ e = max ((θ + e) / (1 - β)) (nealM μG hG hβ0 hβ1 Q θ) := fun θ e => by
    rw [hform, hM]
  have hC : ∀ θ, Cv θ = nealCQ μG hG hβ0 hβ1 Q θ := fun θ => by
    simp only [Cv, nealCQ, nealA]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun e => ?_)
    change e + β * v θ e = _
    rw [hv]
  have hQ : nealPhi μF μG hG hβ0 hβ1 Q = Q := by
    rw [nealPhi]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_))
    change nealCQ μG hG hβ0 hβ1 Q θ = ∫ e', (θ + e' + β * v θ e') ∂μG
    rw [← hC]
    have hI : Integrable (fun e' => e' + β * v θ e') μG := by
      have := neal_integrable hG β θ (nealM μG hG hβ0 hβ1 Q θ)
      refine this.congr (Filter.Eventually.of_forall fun e => ?_)
      change _ = e + β * v θ e
      rw [hv]
    have : ∫ e', (θ + e' + β * v θ e') ∂μG = ∫ e', (θ + (e' + β * v θ e')) ∂μG := by
      congr 1
      funext e
      ring
    rw [this, integral_add (integrable_const θ) hI]
    simp [Cv]
  have hQQ : Q = nealQ μF μG hF hG hβ0 hβ1 :=
    ContractingWith.fixedPoint_unique (nealPhi_contracting hF hG hβ0 hβ1) hQ
  funext θ e
  rw [hv, nealV, ← hQQ]

/-- LS, p. 173: the value function is nondecreasing in `θ` and in `ε`. -/
theorem neal_v_mono (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    (∀ e, Monotone fun θ => nealV μF μG hF hG hβ0 hβ1 θ e) ∧
      ∀ θ, Monotone (nealV μF μG hF hG hβ0 hβ1 θ) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun e θ θ' h => max_le_max (div_le_div_of_nonneg_right (by linarith) hp.le)
    (nealM_mono_θ hG hβ0 hβ1 _ h), fun θ e e' h =>
      max_le_max (div_le_div_of_nonneg_right (by linarith) hp.le) le_rfl⟩

theorem neal_v_form (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    nealV μF μG hF hG hβ0 hβ1 θ e = max ((θ + e) / (1 - β))
      (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1)) := by
  rw [nealV, nealM_eq_max]

/-- **(6.5.2)** (LS, p. 174): staying put is optimal, `θ + ε + βv(θ, ε) ≥ max{C(θ), Q}`, iff
`(θ + ε)/(1 − β) ≥ max{C(θ), Q}`, and then `v(θ, ε) = (θ + ε)/(1 − β)`. -/
theorem eq_6_5_2 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤
        θ + e + β * nealV μF μG hF hG hβ0 hβ1 θ e ↔
      max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β)) ∧
      (max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) →
        nealV μF μG hF hG hβ0 hβ1 θ e = (θ + e) / (1 - β)) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set m := max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1)
  have hv := neal_v_form hF hG hβ0 hβ1 θ e
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => by rw [hv, max_eq_left h]⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    rw [max_eq_right hlt.le] at hv
    rw [hv] at h
    rw [div_lt_iff₀ hp] at hlt
    nlinarith
  · rw [hv, max_eq_left h]
    have : θ + e + β * ((θ + e) / (1 - β)) = (θ + e) / (1 - β) := by
      field_simp
      ring
    rw [this]
    exact h

/-- LS, p. 175: stay put iff `ε ≥ ε̄(θ) = max{(1 − β)C(θ) − θ, (1 − β)Q − θ}`. -/
theorem neal_epsbar (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) :
    max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) ↔
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
        ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) ≤ e := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [max_le_iff, max_le_iff, le_div_iff₀ hp, le_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- LS, p. 176: in the new-life region, `Q ≥ max{(θ + ε)/(1 − β), C(θ)}`, the value is the
constant `Q`. -/
theorem neal_newlife (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ e : ℝ}
    (h : max ((θ + e) / (1 - β)) (nealC μF μG hF hG hβ0 hβ1 θ) ≤ nealQ μF μG hF hG hβ0 hβ1) :
    nealV μF μG hF hG hβ0 hβ1 θ e = nealQ μF μG hF hG hβ0 hβ1 := by
  rw [neal_v_form, ← max_assoc]
  exact max_eq_right h

/-- (6.5.3) (LS, p. 175): `C` is strictly increasing. -/
theorem neal_C_strictMono (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : StrictMono (nealC μF μG hF hG hβ0 hβ1) := fun θ θ' h => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [nealC_eq, nealC_eq, nealCQ, nealCQ, nealA, nealA]
  refine add_lt_add_of_lt_of_le h (integral_mono (neal_integrable hG β θ _)
    (neal_integrable hG β θ' _) fun e => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (max_le_max ?_ (nealM_mono_θ hG hβ0 hβ1 _ h.le)) hβ0))
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem neal_C_continuous (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Continuous (nealC μF μG hF hG hβ0 hβ1) :=
  (nealCQ_lip hG hβ0 hβ1 _).continuous

/-- **(6.5.4)** (LS, p. 176): if `C(θ̄) = Q`, the careers retained, `C(θ) ≥ Q` (6.5.3), are
exactly those with `θ ≥ θ̄`, independently of `ε`. -/
theorem eq_6_5_4 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θb : ℝ} (hθb : nealC μF μG hF hG hβ0 hβ1 θb = nealQ μF μG hF hG hβ0 hβ1)
    (θ : ℝ) : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ ↔ θb ≤ θ := by
  rw [← hθb]
  exact (neal_C_strictMono hF hG hβ0 hβ1).le_iff_le

/-- LS, p. 176: `θ̄` exists when `C` crosses `Q`: if `C(a) ≤ Q ≤ C(b)` with `a ≤ b`, then
`C(θ̄) = Q` for some `θ̄ ∈ [a, b]`. -/
theorem neal_thetabar_exists (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a b : ℝ} (hab : a ≤ b)
    (ha : nealC μF μG hF hG hβ0 hβ1 a ≤ nealQ μF μG hF hG hβ0 hβ1)
    (hb : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 b) :
    ∃ θb ∈ Icc a b, nealC μF μG hF hG hβ0 hβ1 θb = nealQ μF μG hF hG hβ0 hβ1 :=
  intermediate_value_Icc hab (neal_C_continuous hF hG hβ0 hβ1).continuousOn ⟨ha, hb⟩

/-- LS, p. 176: the Bellman equation (6.5.5), `J(ε) = max{ε/(1 − β), ε + β∫J dG}`, has at most
one integrable solution. -/
theorem neal_J_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {J₁ J₂ : ℝ → ℝ}
    (hi₁ : Integrable J₁ μG) (hi₂ : Integrable J₂ μG)
    (h₁ : ∀ e, J₁ e = max (e / (1 - β)) (e + β * ∫ x, J₁ x ∂μG))
    (h₂ : ∀ e, J₂ e = max (e / (1 - β)) (e + β * ∫ x, J₂ x ∂μG)) : J₁ = J₂ := by
  set K₁ := ∫ x, J₁ x ∂μG
  set K₂ := ∫ x, J₂ x ∂μG
  have hpt : ∀ e, |J₁ e - J₂ e| ≤ β * |K₁ - K₂| := fun e => by
    rw [h₁ e, h₂ e]
    refine (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  have hK : |K₁ - K₂| ≤ β * |K₁ - K₂| := by
    calc |K₁ - K₂| = |∫ x, (J₁ x - J₂ x) ∂μG| := by rw [integral_sub hi₁ hi₂]
      _ ≤ ∫ x, |J₁ x - J₂ x| ∂μG := abs_integral_le_integral_abs
      _ ≤ ∫ _, β * |K₁ - K₂| ∂μG := integral_mono (hi₁.sub hi₂).abs (integrable_const _) hpt
      _ = β * |K₁ - K₂| := by simp
  have h0 : |K₁ - K₂| = 0 := by
    have := abs_nonneg (K₁ - K₂)
    nlinarith
  funext e
  have := hpt e
  rw [h0, mul_zero] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- `J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]`, the value of a worker who keeps `θ` forever and has
just drawn job `ε`. -/
noncomputable def nealJ (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ e : ℝ) : ℝ :=
  e + β * (nealV μF μG hF hG hβ0 hβ1 θ e - θ / (1 - β))

/-- **(6.5.5)** (LS, p. 176): for a retained career, `C(θ) ≥ Q`, the function
`J(ε) = ε + β[v(θ, ε) − θ/(1 − β)]` solves `J(ε) = max{ε/(1 − β), ε + β∫J dG}`,
`C(θ) = θ/(1 − β) + ∫J dG`, and the stay-put cutoff is `ε̄(θ) = (1 − β)∫J dG`, the reservation
job of (6.5.5): `J(ε) = ε/(1 − β)` iff `ε ≥ ε̄`. -/
theorem eq_6_5_5 (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {θ : ℝ}
    (hθ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ) :
    let J := nealJ μF μG hF hG hβ0 hβ1 θ
    Integrable J μG ∧ (∀ e, J e = max (e / (1 - β)) (e + β * ∫ x, J x ∂μG)) ∧
      nealC μF μG hF hG hβ0 hβ1 θ = θ / (1 - β) + ∫ x, J x ∂μG ∧
        max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) = (1 - β) * ∫ x, J x ∂μG := by
  intro J
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set C := nealC μF μG hF hG hβ0 hβ1 θ
  have hv : ∀ e, nealV μF μG hF hG hβ0 hβ1 θ e = max ((θ + e) / (1 - β)) C := fun e => by
    rw [neal_v_form, max_eq_left hθ]
  have hJ : ∀ e, J e = e + β * max (e / (1 - β)) (C - θ / (1 - β)) := fun e => by
    change e + β * (nealV μF μG hF hG hβ0 hβ1 θ e - θ / (1 - β)) = _
    rw [hv, ← max_sub_sub_right,
      show (θ + e) / (1 - β) - θ / (1 - β) = e / (1 - β) by ring]
  have hI : Integrable J μG := by
    refine ((hG.add (((hG.div_const (1 - β)).sup (integrable_const (C - θ / (1 - β)))).const_mul
      β))).congr (Filter.Eventually.of_forall fun e => ?_)
    rw [hJ]
    rfl
  have hK : ∫ x, J x ∂μG = C - θ / (1 - β) := by
    have hI2 : Integrable (fun e => e + β * nealV μF μG hF hG hβ0 hβ1 θ e) μG := by
      refine (neal_integrable hG β θ C).congr (Filter.Eventually.of_forall fun e => ?_)
      change _ = e + β * nealV μF μG hF hG hβ0 hβ1 θ e
      rw [hv]
    have : ∫ x, J x ∂μG =
        ∫ x, ((x + β * nealV μF μG hF hG hβ0 hβ1 θ x) - β * (θ / (1 - β))) ∂μG := by
      congr 1
      funext x
      change x + β * (nealV μF μG hF hG hβ0 hβ1 θ x - θ / (1 - β)) = _
      ring
    rw [this, integral_sub hI2 (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    have hC : C = θ + ∫ x, (x + β * nealV μF μG hF hG hβ0 hβ1 θ x) ∂μG := rfl
    have e2 : θ / (1 - β) = θ + β * (θ / (1 - β)) := by field_simp; ring
    linarith
  refine ⟨hI, fun e => ?_, by rw [hK]; ring, ?_⟩
  · rw [hJ, hK]
    rcases le_total (e / (1 - β)) (C - θ / (1 - β)) with h | h
    · rw [max_eq_right h, max_eq_right]
      have : e + β * (e / (1 - β)) = e / (1 - β) := by field_simp; ring
      linarith [mul_le_mul_of_nonneg_left h hβ0]
    · rw [max_eq_left h, max_eq_left]
      · field_simp
        ring
      · have : e + β * (e / (1 - β)) = e / (1 - β) := by field_simp; ring
        linarith [mul_le_mul_of_nonneg_left h hβ0]
  · rw [hK, max_eq_left (by nlinarith)]
    field_simp

/-- LS, p. 176: the reservation job `ε̄` is the same for all retained careers `θ ≥ θ̄`, and so is
`J`: the absence of `θ` from (6.5.5). -/
theorem neal_epsbar_indep (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {θ₁ θ₂ : ℝ}
    (h₁ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₁)
    (h₂ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₂) :
    nealJ μF μG hF hG hβ0 hβ1 θ₁ = nealJ μF μG hF hG hβ0 hβ1 θ₂ ∧
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ₁ - θ₁)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ₁) =
        max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ₂ - θ₂)
          ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ₂) := by
  obtain ⟨hi₁, hb₁, -, he₁⟩ := eq_6_5_5 hF hG hβ0 hβ1 h₁
  obtain ⟨hi₂, hb₂, -, he₂⟩ := eq_6_5_5 hF hG hβ0 hβ1 h₂
  have hJ := neal_J_unique hβ0 hβ1 hi₁ hi₂ hb₁ hb₂
  refine ⟨hJ, ?_⟩
  rw [he₁, he₂, hJ]

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Offer distribution unknown (LS §6.6, pp. 177–182)

Offers have density `f` or `g` with respect to a measure `ν`; the worker attaches probability
`q` to `f`. (The text writes `π` for this probability.)

* Bayes' law: the posterior `q′ = qf(w)/(qf(w) + (1 − q)g(w))` (`learnPost`) equals the ratio form
  (6.6.1) (`eq_6_6_1`) and lies in `[0, 1]` (`learn_post_mem`); the predictive density (6.6.2)
  `h(w; q) = qf(w) + (1 − q)g(w)` is a density (`eq_6_6_2`).
* `E(q_t | q_{t−1}) = ∫ q′(w) h(w; q) dν(w) = q` (`learn_martingale`): the computation on p. 178.
* Along a history, the posterior is `q Πf(w_s)/(q Πf(w_s) + (1 − q)Πg(w_s))`
  (`learn_closed_form`), and the joint subjective density factors as
  `p_{t+1}(wᵗ, w) = p_t(wᵗ) h(w; q_t)` (`learn_predictive`): `h(·; q_t)` is the density of the
  next draw given the history, as (6.6.2) says, and so `q_t` is a martingale.
* A martingale with values in `[0, 1]` converges almost surely to a limit in `[0, 1]`
  (`learn_ae_tendsto`, by Mathlib's martingale convergence theorem): the conclusion on p. 178.
* (6.6.3): any solution `v(w, q)` of the Bellman equation has the reservation-wage form,
  `v(w, q) = max{w/(1 − β), K(q)}`, accepting iff `w ≥ w̄(q) = (1 − β)K(q)` (`eq_6_6_3`).

The monotonicity of `w̄(q)` in Figure 6.6.2 and the simulations of Figure 6.6.3 are numerical.
The subjective measure on infinite histories is not constructed; the martingale property is
proved as the conditional-density identity above.
-/

namespace LS.SearchUnemployment

open MeasureTheory Filter Topology

/-- (6.6.2) (LS, p. 178): the predictive density `h(w; q) = qf(w) + (1 − q)g(w)`. -/
def learnH (q : ℝ) (f g : ℝ → ℝ) (w : ℝ) : ℝ := q * f w + (1 - q) * g w

/-- Bayes' law (LS, p. 178): the posterior probability of `f` after drawing `w`. -/
noncomputable def learnPost (q : ℝ) (f g : ℝ → ℝ) (w : ℝ) : ℝ := q * f w / learnH q f g w

/-- **(6.6.1)** (LS, p. 178): `q′ = q f(w)/g(w) / (q f(w)/g(w) + (1 − q))` when `g(w) > 0`. -/
theorem eq_6_6_1 {q : ℝ} {f g : ℝ → ℝ} {w : ℝ} (hg : 0 < g w) :
    q * (f w / g w) / (q * (f w / g w) + (1 - q)) = learnPost q f g w := by
  rw [learnPost, learnH]
  have hg' : g w ≠ 0 := hg.ne'
  rw [show q * (f w / g w) + (1 - q) = (q * f w + (1 - q) * g w) / g w by field_simp,
    show q * (f w / g w) = q * f w / g w by ring, div_div_div_cancel_right₀ hg']

theorem learn_post_mem {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (w : ℝ) : learnPost q f g w ∈ Set.Icc 0 1 := by
  have h1 : 0 ≤ q * f w := mul_nonneg hq.1 (hf w)
  have h2 : 0 ≤ (1 - q) * g w := mul_nonneg (by linarith [hq.2]) (hg w)
  rw [learnPost, learnH]
  exact ⟨div_nonneg h1 (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- `q′(w) h(w; q) = q f(w)` (the first line of the computation on p. 178). -/
theorem learn_post_mul_h {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) (w : ℝ) : learnPost q f g w * learnH q f g w = q * f w := by
  rw [learnPost]
  by_cases h : learnH q f g w = 0
  · have h1 : 0 ≤ q * f w := mul_nonneg hq.1 (hf w)
    have h2 : 0 ≤ (1 - q) * g w := mul_nonneg (by linarith [hq.2]) (hg w)
    rw [learnH] at h
    rw [learnH, h, div_zero, zero_mul]
    linarith
  · exact div_mul_cancel₀ _ h

/-- **(6.6.2)** (LS, p. 178): `h(·; q)` is a probability density for `q ∈ [0, 1]`. -/
theorem eq_6_6_2 {ν : Measure ℝ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hfi : Integrable f ν) (hgi : Integrable g ν)
    (hf1 : ∫ w, f w ∂ν = 1) (hg1 : ∫ w, g w ∂ν = 1) :
    (∀ w, 0 ≤ learnH q f g w) ∧ ∫ w, learnH q f g w ∂ν = 1 := by
  refine ⟨fun w => add_nonneg (mul_nonneg hq.1 (hf w))
    (mul_nonneg (by linarith [hq.2]) (hg w)), ?_⟩
  simp only [learnH]
  rw [integral_add (hfi.const_mul q) (hgi.const_mul (1 - q)), integral_const_mul,
    integral_const_mul, hf1, hg1]
  ring

/-- LS, p. 178: `E(q_t | q_{t−1}) = ∫ q′(w) h(w; q) dν(w) = q`: the posterior is a martingale
under the subjective predictive density. -/
theorem learn_martingale {ν : Measure ℝ} {q : ℝ} (hq : q ∈ Set.Icc 0 1) {f g : ℝ → ℝ}
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hf1 : ∫ w, f w ∂ν = 1) :
    ∫ w, learnPost q f g w * learnH q f g w ∂ν = q := by
  simp_rw [learn_post_mul_h hq hf hg]
  rw [integral_const_mul, hf1, mul_one]

/-- The posterior after the draws `w₀, …, w_t`: `q₀ = q′(w₀)` and `q_{t+1} = q_t′(w_{t+1})`. -/
noncomputable def learnSeq (q : ℝ) (f g : ℝ → ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => learnPost q f g (w 0)
  | t + 1 => learnPost (learnSeq q f g w t) f g (w (t + 1))

/-- LS, p. 178: with positive densities along the history and `q ∈ (0, 1)`,
`q_t = q Π_{s ≤ t} f(w_s)/(q Π_{s ≤ t} f(w_s) + (1 − q) Π_{s ≤ t} g(w_s))`. -/
theorem learn_closed_form {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {f g : ℝ → ℝ} {w : ℕ → ℝ}
    (hf : ∀ s, 0 < f (w s)) (hg : ∀ s, 0 < g (w s)) (t : ℕ) :
    learnSeq q f g w t = q * (∏ s ∈ Finset.range (t + 1), f (w s)) /
      (q * (∏ s ∈ Finset.range (t + 1), f (w s)) +
        (1 - q) * ∏ s ∈ Finset.range (t + 1), g (w s)) := by
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  induction t with
  | zero =>
    simp [learnSeq, learnPost, learnH]
  | succ t ih =>
    rw [learnSeq, ih, learnPost, learnH]
    set A := ∏ s ∈ Finset.range (t + 1), f (w s)
    set G := ∏ s ∈ Finset.range (t + 1), g (w s)
    have hA : 0 < A := Finset.prod_pos fun s _ => hf s
    have hG : 0 < G := Finset.prod_pos fun s _ => hg s
    have hD : 0 < q * A + (1 - q) * G := by nlinarith [hq.1]
    rw [Finset.prod_range_succ (fun s => f (w s)) (t + 1),
      Finset.prod_range_succ (fun s => g (w s)) (t + 1)]
    have hf' := hf (t + 1)
    have hg' := hg (t + 1)
    field_simp
    ring

/-- (6.6.2) (LS, p. 178): the subjective joint density of the draws factors as
`q A f(w) + (1 − q) G g(w) = (qA + (1 − q)G) h(w; q_t)` with `q_t = qA/(qA + (1 − q)G)`,
`A = Πf(w_s)`, `G = Πg(w_s)`: given the history, the next draw has density `h(·; q_t)`. -/
theorem learn_predictive {q A G : ℝ} (hD : q * A + (1 - q) * G ≠ 0) (f g : ℝ → ℝ) (w : ℝ) :
    q * A * f w + (1 - q) * G * g w =
      (q * A + (1 - q) * G) * learnH (q * A / (q * A + (1 - q) * G)) f g w := by
  rw [learnH]
  field_simp
  ring

/-- LS, p. 178: a martingale with values in `[0, 1]` converges almost surely, to a random
variable in `[0, 1]` (Mathlib's martingale convergence theorem). -/
theorem learn_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : Martingale X ℱ P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc 0 1) :
    ∀ᵐ ω ∂P, ∃ L ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => X n ω) atTop (𝓝 L) := by
  have hbdd : ∀ n, eLpNorm (X n) 1 P ≤ (1 : NNReal) := fun n => by
    refine (eLpNorm_le_of_ae_bound (C := 1) ((hX.1 n).mono (ℱ.le n)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(h01 n ω).1], (h01 n ω).2⟩
    · simp
  filter_upwards [hX.submartingale.ae_tendsto_limitProcess hbdd] with ω hω
  exact ⟨_, isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n => h01 n ω), hω⟩

/-- **(6.6.3)** (LS, p. 179): if `v(w, q) = max{w/(1 − β), K(q)}` with
`K(q) = c + β∫ v(w′, q′(w′)) h(w′; q) dν(w′)`, the optimal policy is a reservation wage
`w̄(q) = (1 − β)K(q)`: accept iff `w ≥ w̄(q)`, and then `v(w, q) = w/(1 − β)`. -/
theorem eq_6_6_3 {ν : Measure ℝ} {f g : ℝ → ℝ} {c β : ℝ} (hβ1 : β < 1) {v : ℝ → ℝ → ℝ}
    (hb : ∀ w q, v w q = max (w / (1 - β))
      (c + β * ∫ w', v w' (learnPost q f g w') * learnH q f g w' ∂ν)) (w q : ℝ) :
    let K := c + β * ∫ w', v w' (learnPost q f g w') * learnH q f g w' ∂ν
    (K ≤ w / (1 - β) ↔ (1 - β) * K ≤ w) ∧ ((1 - β) * K ≤ w → v w q = w / (1 - β)) ∧
      (w ≤ (1 - β) * K → v w q = K) := by
  intro K
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hK : K ≤ w / (1 - β) ↔ (1 - β) * K ≤ w := by rw [le_div_iff₀ hp, mul_comm]
  refine ⟨hK, fun h => ?_, fun h => ?_⟩
  · rw [hb]
    exact max_eq_left (hK.2 h)
  · rw [hb]
    refine max_eq_right ?_
    rw [div_le_iff₀ hp]
    linarith

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# An equilibrium price distribution (LS §6.7, pp. 182–187)

Burdett and Judd's noisy search: each round, at cost `c`, a buyer gets one offer with probability
`q` and two with probability `1 − q`, from a price c.d.f. `G`.

* (6.7.1): the lower of two offers has c.d.f. `1 − (1 − G)²` (`bj_min_cdf`), so a round's best
  offer has c.d.f. `H = qG + (1 − q)[1 − (1 − G)²]` (`bjH`), a c.d.f. when `G` is (`eq_6_7_1`).
* (6.7.2)–(6.7.3): `v(p) = min{p, p̃}` solves the Bellman equation iff
  `p̃ = c + ∫ min{p′, p̃} dH` (`eq_6_7_2`), iff `c = ∫ H` (`eq_6_7_3`); with offers below `p̃` this
  is `p̃ = c + Ep` (`bj_ptilde_mean`).
* (6.7.4)–(6.7.5): `q̂ = q/(2 − q)` is the share of offers received by one-offer buyers
  (`eq_6_7_4`); the acceptance probability is `Q(p) = q̂ + (1 − q̂)(1 − G(p))` (`bjQ`).
* (6.7.6)–(6.7.8): with `p̲ = q̂p̃` and `G` of (6.7.7), `G(p̲) = 0`, `G(p̃) = 1`, `G` is
  nondecreasing, continuous and strictly increasing on `[p̲, p̃]` (`eq_6_7_7`), `Q(p) = p̃q̂/p`
  and `pQ(p) = q̂p̃` there (`eq_6_7_8`), and every price in `[p̲, p̃]` maximises expected profit
  (`bj_profit_max`). With `c = ∫_{p̲}^{p̃} H > 0` this is an equilibrium in the sense of the
  Definition on p. 186 (`BJEquilibrium`, `bj_equilibrium`).
* §6.7.5 special cases: `q = 1` collapses the distribution to `p̲ = p̃` (`bj_case_q1`); `q = 0`
  gives `p̲ = 0` and `G = 1` on `(0, p̃]` (`bj_case_q0`); `q ∈ (0, 1)` gives `0 < p̲ < p̃`
  (`bj_case_interior`).
* Footnote 16: if `G` has an atom at `p′ > 0` and `q̂ < 1`, a slightly lower price earns strictly
  more (`footnote_16`), so an equilibrium `G` has no atoms in `(0, p̃)`.

Corrections. Footnote 15 writes `p̃ = c + ∫_{p̃}^B v(p′) dH(p)`; the integral is over all offers
(from `p̲`), as in `eq_6_7_2`. The text's `Ep = ∫_{p̲}^{p̃}(1 − H(p)) dp` holds only for `p̲ = 0`:
in general `Ep = p̲ + ∫_{p̲}^{p̃}(1 − H)` (`bj_mean_formula`, `bj_mean_counterexample`); the
conclusion `p̃ = c + Ep` is right. Special case 3's "`q` strictly in the interior of `[p̲, p̃]`"
should read `q ∈ (0, 1)`.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set

/-- (6.7.1) (LS, p. 184): `Prob{min(p₁, p₂) ≤ p} = 1 − (1 − G(p))²` for independent draws. -/
theorem bj_min_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ) :
    (Measure.pi fun _ : Fin 2 => μ).real {x | min (x 0) (x 1) ≤ p} = 1 - (1 - lsCdf μ p) ^ 2 := by
  have hc : {x : Fin 2 → ℝ | min (x 0) (x 1) ≤ p} = (Set.pi univ fun _ => Ioi p)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_compl_iff, mem_pi, mem_univ, mem_Ioi, true_implies,
      Fin.forall_fin_two, min_le_iff, not_and_or, not_lt]
  have hm : MeasurableSet (Set.pi univ fun _ : Fin 2 => Ioi p) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  rw [hc, probReal_compl_eq_one_sub hm, measureReal_def, Measure.pi_pi]
  have h2 : (μ (Ioi p)).toReal = 1 - lsCdf μ p := by
    have : Ioi p = (Iic p)ᶜ := by ext; simp
    rw [this, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic, lsCdf]
  simp [ENNReal.toReal_mul, h2, sq]

/-- (6.7.1): the c.d.f. of the best offer in a round, `H = qG + (1 − q)[1 − (1 − G)²]`. -/
def bjH (q : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := q * G p + (1 - q) * (1 - (1 - G p) ^ 2)

/-- **(6.7.1)** (LS, p. 184): if `G` is a nondecreasing `[0, 1]`-valued function and
`q ∈ [0, 1]`, so is `H`; `H = 0` where `G = 0` and `H = 1` where `G = 1`. -/
theorem eq_6_7_1 {q : ℝ} (hq : q ∈ Icc 0 1) {G : ℝ → ℝ} (hG : Monotone G)
    (hG01 : ∀ p, G p ∈ Icc 0 1) :
    Monotone (bjH q G) ∧ (∀ p, bjH q G p ∈ Icc 0 1) ∧ (∀ p, G p = 0 → bjH q G p = 0) ∧
      ∀ p, G p = 1 → bjH q G p = 1 := by
  have hq1 : 0 ≤ 1 - q := by linarith [hq.2]
  refine ⟨fun x y hxy => ?_, fun p => ?_, fun p h => by simp [bjH, h], fun p h => by simp [bjH, h]⟩
  · have h1 := hG hxy
    have hx := hG01 x
    have hy := hG01 y
    simp only [bjH]
    have : (1 - (1 - G x) ^ 2) ≤ 1 - (1 - G y) ^ 2 := by nlinarith [hx.2, hy.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq.1, mul_le_mul_of_nonneg_left this hq1]
  · have hp := hG01 p
    simp only [bjH]
    constructor
    · nlinarith [hp.1, hp.2, mul_nonneg hq.1 hp.1, mul_nonneg hq1 (by nlinarith [hp.1, hp.2] :
        (0 : ℝ) ≤ 1 - (1 - G p) ^ 2)]
    · nlinarith [hp.1, hp.2, mul_le_mul_of_nonneg_left hp.2 hq.1,
        mul_le_mul_of_nonneg_left (by nlinarith [hp.1] : 1 - (1 - G p) ^ 2 ≤ 1) hq1]

/-- **(6.7.2)** (LS, p. 184): `v(p) = min{p, p̃}` solves `v(p) = min{p, c + ∫ v dH}` for every `p`
iff the reservation price satisfies `p̃ = c + ∫ min{p′, p̃} dH(p′)` (the integral over all
offers; footnote 15's lower limit `p̃` is a misprint). -/
theorem eq_6_7_2 {η : Measure ℝ} {c pt : ℝ} :
    (∀ p, min p pt = min p (c + ∫ x, min x pt ∂η)) ↔ pt = c + ∫ x, min x pt ∂η := by
  constructor
  · intro h
    have := h (max pt (c + ∫ x, min x pt ∂η))
    rwa [min_eq_right (le_max_left _ _), min_eq_right (le_max_right _ _)] at this
  · intro h p
    rw [← h]

/-- **(6.7.3)** (LS, p. 184): for nonnegative prices and `p̃ ≥ 0`,
`p̃ = c + ∫ min{p′, p̃} dH(p′)` iff `c = ∫₀^p̃ H(p) dp`. -/
theorem eq_6_7_3 {η : Measure ℝ} [IsProbabilityMeasure η] (hi : Integrable id η)
    (hnn : ∀ᵐ x ∂η, 0 ≤ x) {c pt : ℝ} (hpt : 0 ≤ pt) :
    pt = c + ∫ x, min x pt ∂η ↔ c = ∫ p in (0)..pt, lsCdf η p := by
  have hpt' : ∀ x : ℝ, min x pt = pt - max (pt - x) 0 := fun x => by
    rcases le_total x pt with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  have hI : Integrable (fun x : ℝ => max (pt - x) 0) η :=
    ((integrable_const pt).sub hi).sup (integrable_const 0)
  simp_rw [hpt']
  rw [integral_sub (integrable_const pt) hI, mc_integral_posPart_left hpt hnn]
  simp only [integral_const, probReal_univ, one_smul, mcG]
  constructor <;> intro h <;> linarith

/-- LS, p. 184: if all offers are at most `p̃`, the reservation condition is `p̃ = c + Ep`. -/
theorem bj_ptilde_mean {η : Measure ℝ} {c pt : ℝ} (hle : ∀ᵐ x ∂η, x ≤ pt) :
    pt = c + ∫ x, min x pt ∂η ↔ pt = c + ∫ x, x ∂η := by
  rw [integral_congr_ae (g := fun x => x) (by
    filter_upwards [hle] with x hx using min_eq_left hx)]

/-- Correction (LS, p. 184): for prices in `[p̲, p̃]` with `0 ≤ p̲`,
`Ep = p̲ + ∫_{p̲}^{p̃} [1 − H(p)] dp`. -/
theorem bj_mean_formula {η : Measure ℝ} [IsProbabilityMeasure η] {pl pt : ℝ} (hpl : 0 ≤ pl)
    (hplt : pl ≤ pt) (hs : ∀ᵐ x ∂η, x ∈ Icc pl pt) :
    ∫ x, x ∂η = pl + ∫ p in pl..pt, (1 - lsCdf η p) := by
  have hs0 : ∀ᵐ x ∂η, x ∈ Icc 0 pt := by
    filter_upwards [hs] with x hx using ⟨hpl.trans hx.1, hx.2⟩
  rw [(eq_6_2_2 (hpl.trans hplt) hs0).1]
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun p => 1 - lsCdf η p) volume a b := fun a b =>
    intervalIntegrable_const.sub (mc_lsCdf_intervalIntegrable a b)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 pl) (hI pl pt)]
  congr 1
  have hz : ∀ t, t < pl → lsCdf η t = 0 := fun t ht => by
    rw [lsCdf, measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hs] with x hx
    simp only [mem_Iic, not_le]
    linarith [hx.1]
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
  · simp
  · have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ pl := by
      simpa using (Set.countable_singleton pl).measure_zero volume |>
        measure_eq_zero_iff_ae_notMem.1
    filter_upwards [h0] with t ht htI
    rw [uIoc_of_le hpl] at htI
    rw [hz t (lt_of_le_of_ne htI.2 ht), sub_zero]

/-- Correction (LS, p. 184): the printed `Ep = ∫_{p̲}^{p̃} [1 − H(p)] dp` fails for `p̲ > 0`: with a
point mass at `p̲ = p̃ = 1`, `Ep = 1` but the integral is `0`. -/
theorem bj_mean_counterexample :
    ∫ x, x ∂(Measure.dirac (1 : ℝ)) = 1 ∧
      ∫ p in (1 : ℝ)..1, (1 - lsCdf (Measure.dirac (1 : ℝ)) p) = 0 := by
  simp

/-- `q̂ = q/(2 − q)`. -/
noncomputable def bjQhat (q : ℝ) : ℝ := q / (2 - q)

/-- **(6.7.4)** (LS, p. 185): of the `ν(q + 2(1 − q)) = ν(2 − q)` offers, a fraction
`νq/(ν(2 − q)) = q̂` goes to one-offer buyers, and `1 − q̂ = 2(1 − q)/(2 − q)`. -/
theorem eq_6_7_4 {q ν : ℝ} (hν : 0 < ν) (hq : q < 2) :
    ν * q / (ν * (q + 2 * (1 - q))) = bjQhat q ∧ 1 - bjQhat q = 2 * (1 - q) / (2 - q) := by
  have h2 : 2 - q ≠ 0 := (sub_pos.2 hq).ne'
  constructor
  · rw [bjQhat, show q + 2 * (1 - q) = 2 - q by ring, mul_div_mul_left _ _ hν.ne']
  · rw [bjQhat]
    field_simp
    ring

theorem bj_qhat_mem {q : ℝ} (hq : q ∈ Ioo 0 1) : bjQhat q ∈ Ioo 0 1 := by
  have h2 : 0 < 2 - q := by linarith [hq.2]
  rw [bjQhat]
  exact ⟨div_pos hq.1 h2, (div_lt_one h2).2 (by linarith [hq.2])⟩

/-- (6.7.5) (LS, p. 186): the probability that a buyer accepts an offer `p`. -/
noncomputable def bjQ (q : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := bjQhat q + (1 - bjQhat q) * (1 - G p)

/-- Expected profit per customer at price `p`: `pQ(p)`, and `0` above the reservation price. -/
noncomputable def bjProfit (q pt : ℝ) (G : ℝ → ℝ) (p : ℝ) : ℝ := if p ≤ pt then p * bjQ q G p else 0

/-- The formula of (6.7.7) on `[p̲, p̃]`, `1 − (p̃ − p)/p · q̂/(1 − q̂)`. -/
noncomputable def bjF (q pt p : ℝ) : ℝ := 1 - (pt - p) / p * (bjQhat q / (1 - bjQhat q))

/-- (6.7.6)–(6.7.7) (LS, p. 186): the guessed price distribution, with `p̲ = q̂p̃`. -/
noncomputable def bjG (q pt p : ℝ) : ℝ :=
  if p ≤ bjQhat q * pt then 0 else if p ≤ pt then bjF q pt p else 1

theorem bjF_strictMonoOn {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    StrictMonoOn (bjF q pt) (Ioi 0) := fun x hx y hy hxy => by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hk : 0 < bjQhat q / (1 - bjQhat q) := div_pos h0 (by linarith)
  have hx' : (pt - x) / x = pt / x - 1 := by field_simp [(mem_Ioi.1 hx).ne']
  have hy' : (pt - y) / y = pt / y - 1 := by field_simp [(mem_Ioi.1 hy).ne']
  simp only [bjF, hx', hy']
  have : pt / y < pt / x := div_lt_div_of_pos_left hpt hx hxy
  nlinarith

theorem bjF_pl {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) : bjF q pt (bjQhat q * pt) = 0 := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have : 1 - bjQhat q ≠ 0 := by linarith
  rw [bjF]
  field_simp
  ring

theorem bjF_pt (q pt : ℝ) : bjF q pt pt = 1 := by simp [bjF]

/-- **(6.7.7)** (LS, p. 186): for `q ∈ (0, 1)` and `p̃ > 0`, `G(p̲) = 0`, `G(p̃) = 1`, `G` is
nondecreasing with values in `[0, 1]`, strictly increasing and continuous on `[p̲, p̃]`. -/
theorem eq_6_7_7 {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    bjG q pt (bjQhat q * pt) = 0 ∧ bjG q pt pt = 1 ∧ Monotone (bjG q pt) ∧
      (∀ p, bjG q pt p ∈ Icc 0 1) ∧ StrictMonoOn (bjG q pt) (Icc (bjQhat q * pt) pt) ∧
        ContinuousOn (bjG q pt) (Icc (bjQhat q * pt) pt) := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  set pl := bjQhat q * pt
  have hpl0 : 0 < pl := mul_pos h0 hpt
  have hplt : pl < pt := by
    have := mul_lt_mul_of_pos_right h1 hpt
    simpa [pl] using this
  have hFm := bjF_strictMonoOn hq hpt
  have hFpl : bjF q pt pl = 0 := bjF_pl hq hpt
  have hFpt := bjF_pt q pt
  have heqOn : EqOn (bjG q pt) (bjF q pt) (Icc pl pt) := fun p hp => by
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h, hFpl]
      simp [bjG, pl]
    · simp [bjG, pl, not_le.2 h, hp.2]
  have hmono : Monotone (bjG q pt) := fun x y hxy => by
    unfold bjG
    by_cases hx1 : x ≤ pl
    · by_cases hy1 : y ≤ pl
      · simp [pl, hx1, hy1]
      · by_cases hy2 : y ≤ pt
        · simp only [pl] at hx1 hy1
          simp only [hx1, hy1, hy2, ↓reduceIte]
          rw [← hFpl]
          exact hFm.monotoneOn (mem_Ioi.2 hpl0) (mem_Ioi.2 (hpl0.trans (not_le.1 hy1)))
            (not_le.1 hy1).le
        · simp only [pl] at hx1 hy1
          simp [hx1, hy1, hy2]
    · have hy1 : ¬ y ≤ pl := fun h => hx1 (hxy.trans h)
      simp only [pl] at hx1 hy1
      by_cases hx2 : x ≤ pt
      · by_cases hy2 : y ≤ pt
        · simp only [hx1, hy1, hx2, hy2, ↓reduceIte]
          exact hFm.monotoneOn (mem_Ioi.2 (hpl0.trans (not_le.1 hx1)))
            (mem_Ioi.2 (hpl0.trans (not_le.1 hy1))) hxy
        · simp only [hx1, hy1, hx2, hy2, ↓reduceIte]
          rw [← hFpt]
          exact hFm.monotoneOn (mem_Ioi.2 (hpl0.trans (not_le.1 hx1))) (mem_Ioi.2 hpt) hx2
      · have hy2 : ¬ y ≤ pt := fun h => hx2 (hxy.trans h)
        simp [hx1, hy1, hx2, hy2]
  have hGpl : bjG q pt pl = 0 := by simp [bjG, pl]
  have hGpt : bjG q pt pt = 1 := by
    rw [heqOn ⟨hplt.le, le_rfl⟩, hFpt]
  refine ⟨hGpl, hGpt, hmono, fun p => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← hGpl]
    rcases le_total p pl with h | h
    · simp [bjG, pl, show p ≤ bjQhat q * pt from h]
    · exact hmono h
  · rw [← hGpt]
    rcases le_total p pt with h | h
    · exact hmono h
    · by_cases hp : p = pt
      · rw [hp]
      · have h' : ¬ p ≤ pt := fun h'' => hp (le_antisymm h'' h)
        have h'' : ¬ p ≤ bjQhat q * pt := fun h3 => h' (h3.trans hplt.le)
        simp [bjG, h', h'', show ¬ pt ≤ bjQhat q * pt from not_le.2 hplt, hFpt]
  · refine (hFm.mono fun p hp => mem_Ioi.2 (hpl0.trans_le hp.1)).congr ?_
    exact fun p hp => (heqOn hp).symm
  · refine ContinuousOn.congr ?_ heqOn
    refine ContinuousOn.sub continuousOn_const (ContinuousOn.mul ?_ continuousOn_const)
    exact (continuousOn_const.sub continuousOn_id).div continuousOn_id fun p hp =>
      (hpl0.trans_le hp.1).ne'

/-- **(6.7.8)** (LS, pp. 186–187): on `[p̲, p̃]`, `Q(p) = p̃q̂/p` and the expected profit per
customer `pQ(p) = q̂p̃` does not depend on `p`. -/
theorem eq_6_7_8 {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) {p : ℝ}
    (hp : p ∈ Icc (bjQhat q * pt) pt) :
    bjQ q (bjG q pt) p = pt * bjQhat q / p ∧ p * bjQ q (bjG q pt) p = bjQhat q * pt := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hp0 : 0 < p := (mul_pos h0 hpt).trans_le hp.1
  have hG : bjG q pt p = bjF q pt p := by
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h, bjF_pl hq hpt]
      simp [bjG]
    · simp [bjG, not_le.2 h, hp.2]
  have h1' : 1 - bjQhat q ≠ 0 := by linarith
  have hQ : bjQ q (bjG q pt) p = pt * bjQhat q / p := by
    rw [bjQ, hG, bjF]
    field_simp
    ring
  refine ⟨hQ, ?_⟩
  rw [hQ]
  field_simp

/-- LS, p. 187: every price in `[p̲, p̃]` maximises expected profit per customer: below `p̲` all
buyers accept and profit is `p < q̂p̃`, above `p̃` no buyer accepts. -/
theorem bj_profit_max {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) (p : ℝ) :
    bjProfit q pt (bjG q pt) p ≤ bjQhat q * pt ∧
      (p ∈ Icc (bjQhat q * pt) pt → bjProfit q pt (bjG q pt) p = bjQhat q * pt) := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hpl0 : 0 < bjQhat q * pt := mul_pos h0 hpt
  refine ⟨?_, fun hp => by
    simp only [bjProfit, hp.2, ↓reduceIte]
    exact (eq_6_7_8 hq hpt hp).2⟩
  unfold bjProfit
  split_ifs with hle
  · rcases le_total p (bjQhat q * pt) with h | h
    · have hG : bjG q pt p = 0 := by simp [bjG, h]
      rw [bjQ, hG]
      simp only [sub_zero, mul_one, add_sub_cancel, mul_one]
      linarith
    · exact (eq_6_7_8 hq hpt ⟨h, hle⟩).2.le
  · exact hpl0.le

/-- The Definition on p. 186: an equilibrium of the Burdett–Judd model is a price c.d.f. `G` on
`[p̲, p̃]`, the per-round c.d.f. `H`, and a reservation price `p̃` with (i) `H` given by (6.7.1),
(ii) `c = ∫_{p̲}^{p̃} H`, and (iii) firms indifferent among, and optimising at, all prices in
`[p̲, p̃]`. -/
structure BJEquilibrium (q c pt pl : ℝ) (G H : ℝ → ℝ) : Prop where
  cdf : Monotone G ∧ G pl = 0 ∧ G pt = 1
  eq_H : ∀ p, H p = bjH q G p
  reservation : c = ∫ p in pl..pt, H p
  indifferent : ∀ p ∈ Icc pl pt, ∀ p', bjProfit q pt G p' ≤ bjProfit q pt G p

/-- LS, pp. 186–187 (guess and verify, footnote 17): for `q ∈ (0, 1)` and `p̃ > 0`, the guess
(6.7.6)–(6.7.7) with `c = ∫_{p̲}^{p̃} H` is an equilibrium, and `c > 0`. -/
theorem bj_equilibrium {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    BJEquilibrium q (∫ p in (bjQhat q * pt)..pt, bjH q (bjG q pt) p) pt (bjQhat q * pt)
        (bjG q pt) (bjH q (bjG q pt)) ∧
      0 < ∫ p in (bjQhat q * pt)..pt, bjH q (bjG q pt) p := by
  obtain ⟨hG0, hG1, hmono, hG01, hstrict, -⟩ := eq_6_7_7 hq hpt
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  have hplt : bjQhat q * pt < pt := by
    have := mul_lt_mul_of_pos_right h1 hpt
    simpa using this
  refine ⟨⟨⟨hmono, hG0, hG1⟩, fun _ => rfl, rfl, fun p hp p' => ?_⟩, ?_⟩
  · rw [(bj_profit_max hq hpt p).2 hp]
    exact (bj_profit_max hq hpt p').1
  · have hH := eq_6_7_1 ⟨hq.1.le, hq.2.le⟩ hmono hG01
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hH.1.intervalIntegrable
      (fun p hp => ?_) hplt
    have hGp : 0 < bjG q pt p := by
      rw [← hG0]
      exact hstrict ⟨le_rfl, hplt.le⟩ ⟨hp.1.le, hp.2.le⟩ hp.1
    have hGp1 := (hG01 p).2
    simp only [bjH]
    nlinarith [mul_pos hq.1 hGp, mul_nonneg (by linarith [hq.2] : (0 : ℝ) ≤ 1 - q)
      (by nlinarith : (0 : ℝ) ≤ 1 - (1 - bjG q pt p) ^ 2)]

/-- §6.7.5, case 1 (LS, p. 187): `q = 1` gives `q̂ = 1` and `p̲ = p̃`, a collapsed distribution. -/
theorem bj_case_q1 (pt : ℝ) : bjQhat 1 = 1 ∧ bjQhat 1 * pt = pt := by
  norm_num [bjQhat]

/-- §6.7.5, case 2 (LS, p. 187): `q = 0` gives `q̂ = 0`, `p̲ = 0` and `G = 1` on `(0, p̃]`:
Bertrand pricing at marginal cost. -/
theorem bj_case_q0 (pt : ℝ) : bjQhat 0 = 0 ∧ bjQhat 0 * pt = 0 ∧
    ∀ p ∈ Ioc 0 pt, bjG 0 pt p = 1 := by
  refine ⟨by simp [bjQhat], by simp [bjQhat], fun p hp => ?_⟩
  simp [bjG, bjQhat, not_le.2 hp.1, hp.2, bjF]

/-- §6.7.5, case 3 (LS, p. 187): `q ∈ (0, 1)` gives `q̂ ∈ (0, 1)` and a nondegenerate price
distribution, `0 < p̲ < p̃`. -/
theorem bj_case_interior {q pt : ℝ} (hq : q ∈ Ioo 0 1) (hpt : 0 < pt) :
    bjQhat q ∈ Ioo 0 1 ∧ 0 < bjQhat q * pt ∧ bjQhat q * pt < pt := by
  obtain ⟨h0, h1⟩ := bj_qhat_mem hq
  refine ⟨⟨h0, h1⟩, mul_pos h0 hpt, ?_⟩
  have := mul_lt_mul_of_pos_right h1 hpt
  simpa using this

/-- **Footnote 16** (LS, p. 185): with ties split equally, the profit at `p` against a price
distribution `ν` is `p(q̂ + (1 − q̂)[ν(p, ∞) + ν{p}/2])`. If `ν` has an atom at `p′ > 0` and
`q̂ < 1`, a slightly lower price earns strictly more, so no equilibrium `G` has an atom. -/
theorem footnote_16 {ν : Measure ℝ} [IsProbabilityMeasure ν] {qh p' : ℝ} (hqh0 : 0 ≤ qh)
    (hqh1 : qh < 1) (hp' : 0 < p') (hatom : 0 < ν.real {p'}) :
    ∃ p'' < p', p' * (qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'} / 2)) <
      p'' * (qh + (1 - qh) * (ν.real (Ioi p'') + ν.real {p''} / 2)) := by
  set A := qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'} / 2) with hAdef
  set D := (1 - qh) * (ν.real {p'} / 2) with hDdef
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  have hA : 0 ≤ A := add_nonneg hqh0 (mul_nonneg (by linarith)
    (add_nonneg measureReal_nonneg (div_nonneg measureReal_nonneg (by norm_num))))
  set δ := p' * D / (2 * (A + D))
  have hδ : 0 < δ := div_pos (mul_pos hp' hD) (by linarith)
  have hδp : δ < p' := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨p' - δ, by linarith, ?_⟩
  have hsub : ν.real (Ioi p') + ν.real {p'} ≤ ν.real (Ioi (p' - δ)) := by
    rw [← measureReal_union (Set.disjoint_left.2 fun x hx hx' => by
      simp only [mem_Ioi, mem_singleton_iff] at hx hx'
      linarith) (measurableSet_singleton p')]
    exact measureReal_mono (fun x hx => by
      rcases hx with hx | hx
      · exact mem_Ioi.2 (by simp only [mem_Ioi] at hx; linarith)
      · rw [mem_singleton_iff] at hx
        rw [hx]
        exact mem_Ioi.2 (by linarith))
  have hQ : A + D ≤ qh + (1 - qh) * (ν.real (Ioi (p' - δ)) + ν.real {p' - δ} / 2) := by
    have h2 : 0 ≤ ν.real {p' - δ} / 2 := div_nonneg measureReal_nonneg (by norm_num)
    have : A + D = qh + (1 - qh) * (ν.real (Ioi p') + ν.real {p'}) := by
      rw [hAdef, hDdef]
      ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hsub (by linarith : (0 : ℝ) ≤ 1 - qh),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - qh) h2]
  have key : p' * A < (p' - δ) * (A + D) := by
    have e : δ * (A + D) = p' * D / 2 := by
      simp only [δ]
      field_simp
    nlinarith
  calc p' * A < (p' - δ) * (A + D) := key
    _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by linarith)

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Gaussian signal extraction and smoothing (LS §6.8, pp. 189–190)

* (6.8.2): with `θ ∼ N(µ, σ₀²)` and `u ∼ N(0, σ_u²)` independent, the joint density of `θ` and
  `y = θ + u` factors as `N(y; µ, σ₀² + σ_u²) · N(θ; m₀, σ₁²)` with
  `m₀ = µ + K₀(y − µ)`, `K₀ = σ₀²/(σ₀² + σ_u²)` and `σ₁² = K₀σ_u²` (`eq_6_8_2`): the posterior of
  `θ` given `y` is `N(m₀, σ₁²)`.
* (6.8.3): `y ∼ N(µ, σ₀² + σ_u²)` (`jov_law_y`, Mathlib's sum of independent Gaussians), so
  `m₀ ∼ N(µ, K₀σ₀²)` (`eq_6_8_3`), and `K₀σ₀² < σ₀²` (`jov_var_lt`).
* Smoothing by a Gaussian kernel: `∫ f dN(m, v) = ∫ f(m + z) dN(0, v)` (`gs_shift`); it preserves
  Lipschitz constants, monotonicity and uniform bounds (`gs_lip`, `gs_mono`, `gs_diff_le`), and
  Gaussians charge every interval (`gs_pos_Ioi`, `gs_pos_Iio`, `gs_pos_Icc`), so
  `∫ (x − a)⁺ dN(m, v) > 0` (`gs_posPart_pos`).
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **(6.8.2)** (LS, p. 190): `N(θ; µ, σ₀²) N(y − θ; 0, σ_u²) =
N(y; µ, σ₀² + σ_u²) N(θ; µ + K₀(y − µ), σ₀²σ_u²/(σ₀² + σ_u²))`, `K₀ = σ₀²/(σ₀² + σ_u²)`: given
`y = θ + u`, `θ` is normal with mean `m₀ = µ + K₀(y − µ)` and variance `σ₁² = K₀σ_u²`. -/
theorem eq_6_8_2 (μ : ℝ) {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) (hu : vu ≠ 0) (θ y : ℝ) :
    gaussianPDFReal μ v0 θ * gaussianPDFReal 0 vu (y - θ) =
      gaussianPDFReal μ (v0 + vu) y *
        gaussianPDFReal (μ + (v0 : ℝ) / (v0 + vu) * (y - μ)) (v0 * vu / (v0 + vu)) θ ∧
      ((v0 * vu / (v0 + vu) : ℝ≥0) : ℝ) = (v0 : ℝ) / (v0 + vu) * vu := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hb : (0 : ℝ) < vu := lt_of_le_of_ne vu.2 (by exact_mod_cast hu.symm)
  have hab : (0 : ℝ) < v0 + vu := add_pos ha hb
  refine ⟨?_, by push_cast; ring⟩
  simp only [gaussianPDFReal]
  push_cast
  have hpi := Real.pi_pos
  have hs : √(2 * Real.pi * v0) * √(2 * Real.pi * vu) =
      √(2 * Real.pi * (v0 + vu)) * √(2 * Real.pi * (v0 * vu / (v0 + vu))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : -(θ - μ) ^ 2 / (2 * v0) + -(y - θ - 0) ^ 2 / (2 * vu) =
      -(y - μ) ^ 2 / (2 * (v0 + vu)) +
        -(θ - (μ + v0 / (v0 + vu) * (y - μ))) ^ 2 / (2 * (v0 * vu / (v0 + vu))) := by
    field_simp
    ring
  calc (√(2 * Real.pi * v0))⁻¹ * Real.exp (-(θ - μ) ^ 2 / (2 * v0)) *
        ((√(2 * Real.pi * vu))⁻¹ * Real.exp (-(y - θ - 0) ^ 2 / (2 * vu)))
      = (√(2 * Real.pi * v0) * √(2 * Real.pi * vu))⁻¹ *
          Real.exp (-(θ - μ) ^ 2 / (2 * v0) + -(y - θ - 0) ^ 2 / (2 * vu)) := by
        rw [Real.exp_add, mul_inv]
        ring
    _ = _ := by
        rw [hs, he, Real.exp_add, mul_inv]
        ring

/-- (6.8.3) (LS, p. 190): if `θ ∼ N(µ, σ₀²)` and `u ∼ N(0, σ_u²)` are independent, then
`y = θ + u ∼ N(µ, σ₀² + σ_u²)`. -/
theorem jov_law_y {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ u : Ω → ℝ} (μ : ℝ)
    {v0 vu : ℝ≥0} (hind : IndepFun θ u P) (hθ : HasLaw θ (gaussianReal μ v0) P)
    (hu : HasLaw u (gaussianReal 0 vu) P) : P.map (θ + u) = gaussianReal μ (v0 + vu) := by
  have := gaussianReal_add_gaussianReal_of_indepFun hind hθ hu
  rwa [add_zero] at this

/-- **(6.8.3)** (LS, p. 190): if `y ∼ N(µ, σ₀² + σ_u²)`, then `m₀ = µ + K₀(y − µ) ∼ N(µ, K₀σ₀²)`. -/
theorem eq_6_8_3 (μ : ℝ) {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) :
    (gaussianReal μ (v0 + vu)).map (fun y => μ + (v0 : ℝ) / (v0 + vu) * (y - μ)) =
      gaussianReal μ (v0 / (v0 + vu) * v0) := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hab : (0 : ℝ) < v0 + vu := add_pos_of_pos_of_nonneg ha vu.2
  set K : ℝ := (v0 : ℝ) / (v0 + vu)
  have hf : (fun y => μ + K * (y - μ)) = (fun y => (μ - K * μ) + y) ∘ (fun y => K * y) := by
    funext y
    simp only [Function.comp_apply]
    ring
  rw [hf, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · ring
  · ext
    push_cast
    simp only [K]
    field_simp

/-- LS, p. 190: `K₀σ₀² < σ₀²`, so `m₀` has the mean of `θ` and a smaller variance. -/
theorem jov_var_lt {v0 vu : ℝ≥0} (h0 : v0 ≠ 0) (hu : vu ≠ 0) :
    (v0 : ℝ) / (v0 + vu) * v0 < v0 := by
  have ha : (0 : ℝ) < v0 := lt_of_le_of_ne v0.2 (by exact_mod_cast h0.symm)
  have hb : (0 : ℝ) < vu := lt_of_le_of_ne vu.2 (by exact_mod_cast hu.symm)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem gs_integrable_id (m : ℝ) (v : ℝ≥0) : Integrable id (gaussianReal m v) :=
  memLp_one_iff_integrable.1 (by simpa using memLp_id_gaussianReal (μ := m) (v := v) 1)

theorem gs_integrable_lip {m : ℝ} {v : ℝ≥0} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) :
    Integrable f (gaussianReal m v) :=
  neal_integrable_of_lipschitz (gs_integrable_id m v) hf

theorem gs_lip_shift {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (m : ℝ) :
    LipschitzWith K fun z => f (m + z) :=
  LipschitzWith.of_dist_le_mul fun z z' => by
    have := hf.dist_le_mul (m + z) (m + z')
    rwa [Real.dist_eq, Real.dist_eq, show m + z - (m + z') = z - z' by ring] at this

/-- `∫ f dN(m, v) = ∫ f(m + z) dN(0, v)`. -/
theorem gs_shift {f : ℝ → ℝ} (hf : Continuous f) (m : ℝ) (v : ℝ≥0) :
    ∫ x, f x ∂(gaussianReal m v) = ∫ z, f (m + z) ∂(gaussianReal 0 v) := by
  have h := gaussianReal_map_const_add (μ := 0) (v := v) m
  rw [zero_add] at h
  rw [← h, integral_map (measurable_const_add m).aemeasurable hf.aestronglyMeasurable]

/-- Gaussian smoothing preserves a Lipschitz constant. -/
theorem gs_lip {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (v : ℝ≥0) :
    LipschitzWith K fun m => ∫ x, f x ∂(gaussianReal m v) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    rw [gs_shift hf.continuous, gs_shift hf.continuous, Real.dist_eq,
      ← integral_sub (gs_integrable_lip (gs_lip_shift hf m))
        (gs_integrable_lip (gs_lip_shift hf m'))]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |f (m + z) - f (m' + z)| ∂(gaussianReal 0 v)
        ≤ ∫ _, (K : ℝ) * |m - m'| ∂(gaussianReal 0 v) := integral_mono
          ((gs_integrable_lip (gs_lip_shift hf m)).sub
            (gs_integrable_lip (gs_lip_shift hf m'))).abs
          (integrable_const _) fun z => by
            have := hf.dist_le_mul (m + z) (m' + z)
            rw [Real.dist_eq, Real.dist_eq, show m + z - (m' + z) = m - m' by ring] at this
            exact this
      _ = K * dist m m' := by simp [Real.dist_eq]

/-- Gaussian smoothing preserves monotonicity. -/
theorem gs_mono {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f) (hm : Monotone f) (v : ℝ≥0) :
    Monotone fun m => ∫ x, f x ∂(gaussianReal m v) := fun m m' h => by
  simp only
  rw [gs_shift hf.continuous, gs_shift hf.continuous]
  exact integral_mono (gs_integrable_lip (gs_lip_shift hf m))
    (gs_integrable_lip (gs_lip_shift hf m')) fun z => hm (by linarith)

/-- Gaussian smoothing preserves uniform bounds: `|f − g| ≤ C` gives
`|∫ f dN − ∫ g dN| ≤ C`. -/
theorem gs_diff_le {K K' : ℝ≥0} {f g : ℝ → ℝ} (hf : LipschitzWith K f)
    (hg : LipschitzWith K' g) {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) (m : ℝ) (v : ℝ≥0) :
    |∫ x, f x ∂(gaussianReal m v) - ∫ x, g x ∂(gaussianReal m v)| ≤ C := by
  rw [← integral_sub (gs_integrable_lip hf) (gs_integrable_lip hg)]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |f x - g x| ∂(gaussianReal m v) ≤ ∫ _, C ∂(gaussianReal m v) :=
        integral_mono ((gs_integrable_lip hf).sub (gs_integrable_lip hg)).abs
          (integrable_const _) h
    _ = C := by simp

theorem gs_pos_of_volume {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ} (hs : volume s ≠ 0) :
    0 < gaussianReal m v s :=
  pos_iff_ne_zero.2 fun h => hs (gaussianReal_absolutelyContinuous' m hv h)

/-- A Gaussian with positive variance charges every half-line. -/
theorem gs_pos_Ioi {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) : 0 < gaussianReal m v (Ioi a) :=
  gs_pos_of_volume hv (by simp)

theorem gs_pos_Iio {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) : 0 < gaussianReal m v (Iio a) :=
  gs_pos_of_volume hv (by simp)

theorem gs_pos_Icc {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal m v (Icc a b) :=
  gs_pos_of_volume hv (by simp [hab])

/-- `∫ (x − a)⁺ dN(m, v) > 0` for `v ≠ 0`. -/
theorem gs_posPart_pos {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    0 < ∫ x, max (x - a) 0 ∂(gaussianReal m v) := by
  have hI : Integrable (fun x => max (x - a) 0) (gaussianReal m v) :=
    ((gs_integrable_id m v).sub (integrable_const a)).sup (integrable_const 0)
  rw [integral_pos_iff_support_of_nonneg (f := fun x => max (x - a) 0)
    (fun x => le_max_right _ _) hI]
  refine lt_of_lt_of_le (gs_pos_Ioi hv a) (measure_mono fun x hx => ?_)
  simp only [Function.mem_support, mem_Ioi] at hx ⊢
  exact (lt_max_of_lt_left (by linarith)).ne'

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Jovanovic's matching model: recursive formulation (LS §6.8.1, pp. 191–195)

Here `F(·|m₀, σ₁²) = N(m₀, σ₁²)` (variance `s1`) and `G(·|µ, K₀σ₀²) = N(µ, K₀σ₀²)` (variance
`sG`), as derived in (6.8.2)–(6.8.3).

* (6.8.4)–(6.8.5): `J(θ) = max{θ/(1 − β), βQ}` is the unique solution of
  `J(θ) = max{θ + βJ(θ), βQ}` (`eq_6_8_4`), with reservation match `θ̄ = β(1 − β)Q`
  (`eq_6_8_5`).
* (6.8.6)–(6.8.8): `V(m₀) = max{m₀ + β∫J dF(·|m₀, σ₁²), βQ}` (`jovV`); the first term `A` is
  continuous and strictly increasing (`jov_A_strictMono`), so there is a unique reservation wage
  `m̄₀` with `A(m̄₀) = βQ` (`eq_6_8_8`) and `V` has the form (6.8.7) (`eq_6_8_7`).
* (6.8.11)–(6.8.12): `θ̄ − m̄₀ = β/(1 − β) ∫_{θ̄}^∞ (θ′ − θ̄) dF(θ′|m̄₀, σ₁²)` (`eq_6_8_11`), so
  `θ̄ > m̄₀` (`eq_6_8_12`); (6.8.10) is the identity `eq_6_8_10`.
* (6.8.13): `Q = ∫V dG` has a unique solution, the fixed point of a `β`-contraction
  (`jovPhi_contracting`, `jovQ`); (6.8.14)–(6.8.17) then hold together (`eq_6_8_14_17`).
* The functional equation `V = TV` of p. 194 (`jovT`): `T` is monotone and satisfies
  `T(V + c) ≤ TV + βc` (`jov_T_mono`, `jov_T_disc`), Blackwell's conditions. But its fixed point
  is unbounded (`jov_Vstar_unbounded`), so Blackwell's theorem on bounded functions does not
  apply. Instead `T` is a contraction in the weighted sup norm `sup |V(m)|/(κ + |m|)`: if
  `|V − V′| ≤ D(κ + |m|)` then `|TV − TV′| ≤ ρD(κ + |m|)` with `ρ = β(κ + E|m₀|)/κ`, and `ρ < 1`
  once `κ > βE|m₀|/(1 − β)` (`jov_T_weighted`, `jov_rho_lt_one`). Successive approximations
  converge to `V*` at rate `ρⁿ` in that norm (`jov_T_iterate`), and `V*` is the unique
  integrable fixed point (`jov_T_fixed`, `jov_T_unique`).

Correction (p. 195). The text invokes Blackwell's conditions for "a unique continuous solution";
`V` grows linearly in `m₀ ∈ ℝ`, so the weighted norm is needed (decision 5 of the proposal).
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

/-- (6.8.4): `J(θ) = max{θ/(1 − β), βQ}`. -/
noncomputable def jovJ (β Q θ : ℝ) : ℝ := max (θ / (1 - β)) (β * Q)

/-- `A(m₀) = m₀ + β∫J(θ′) dF(θ′|m₀, σ₁²)`, the value of accepting `m₀`. -/
noncomputable def jovA (β : ℝ) (s1 : ℝ≥0) (Q m : ℝ) : ℝ :=
  m + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m s1)

/-- (6.8.7): `V(m₀) = max{A(m₀), βQ}`. -/
noncomputable def jovV (β : ℝ) (s1 : ℝ≥0) (Q m : ℝ) : ℝ := max (jovA β s1 Q m) (β * Q)

/-- **(6.8.4)** (LS, p. 191): `J` is the unique solution of `J(θ) = max{θ + βJ(θ), βQ}`. -/
theorem eq_6_8_4 {β : ℝ} (hβ1 : β < 1) (Q θ x : ℝ) :
    x = max (θ + β * x) (β * Q) ↔ x = jovJ β Q θ :=
  fire_scalar hβ1

/-- **(6.8.5)** (LS, p. 191): with `θ̄ = β(1 − β)Q`, `θ̄/(1 − β) = βQ`, and `J(θ) = θ/(1 − β)` for
`θ ≥ θ̄`, `J(θ) = βQ` for `θ ≤ θ̄`. -/
theorem eq_6_8_5 {β : ℝ} (hβ1 : β < 1) (Q : ℝ) :
    β * (1 - β) * Q / (1 - β) = β * Q ∧
      (∀ θ, β * (1 - β) * Q ≤ θ → jovJ β Q θ = θ / (1 - β)) ∧
        ∀ θ, θ ≤ β * (1 - β) * Q → jovJ β Q θ = β * Q := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have h1 : β * (1 - β) * Q / (1 - β) = β * Q := by field_simp
  refine ⟨h1, fun θ h => max_eq_left ?_, fun θ h => max_eq_right ?_⟩
  · rw [← h1]
    exact div_le_div_of_nonneg_right h hp.le
  · rw [← h1]
    exact div_le_div_of_nonneg_right h hp.le

theorem jov_J_lip {β : ℝ} (hβ1 : β < 1) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovJ β Q) :=
  LipschitzWith.of_dist_le_mul fun θ θ' => by
    have hp : 0 < 1 - β := sub_pos.2 hβ1
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), jovJ, jovJ]
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    rw [← sub_div, abs_div, abs_of_pos hp]
    ring

theorem jov_J_mono {β : ℝ} (hβ1 : β < 1) (Q : ℝ) : Monotone (jovJ β Q) := fun _ _ h =>
  max_le_max (div_le_div_of_nonneg_right h (sub_pos.2 hβ1).le) le_rfl

theorem jov_J_Q {β : ℝ} (hβ0 : 0 ≤ β) (Q Q' θ : ℝ) :
    |jovJ β Q θ - jovJ β Q' θ| ≤ β * |Q - Q'| := by
  rw [jovJ, jovJ, max_comm, max_comm (θ / (1 - β))]
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

theorem jov_A_lip {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovA β s1 Q) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    have hp : 0 < 1 - β := sub_pos.2 hβ1
    have h := (gs_lip (jov_J_lip hβ1 Q) s1).dist_le_mul m m'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), jovA, jovA]
    have e : m + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m s1) -
        (m' + β * ∫ θ, jovJ β Q θ ∂(gaussianReal m' s1)) = (m - m') + β *
          (∫ θ, jovJ β Q θ ∂(gaussianReal m s1) - ∫ θ, jovJ β Q θ ∂(gaussianReal m' s1)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hβ0]
    have e2 : 1 / (1 - β) * |m - m'| = |m - m'| + β * (1 / (1 - β) * |m - m'|) := by
      field_simp
      ring
    rw [e2]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hβ0)

/-- LS, p. 192: both terms of `A` increase with `m₀`, so `A` is strictly increasing. -/
theorem jov_A_strictMono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    StrictMono (jovA β s1 Q) := fun m m' h => by
  have := gs_mono (jov_J_lip hβ1 Q) (jov_J_mono hβ1 Q) s1 h.le
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left this hβ0)

theorem jov_A_Q {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q Q' m : ℝ) :
    |jovA β s1 Q m - jovA β s1 Q' m| ≤ β * (β * |Q - Q'|) := by
  rw [jovA, jovA, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  exact mul_le_mul_of_nonneg_left (gs_diff_le (jov_J_lip hβ1 Q) (jov_J_lip hβ1 Q')
    (jov_J_Q hβ0 Q Q') m s1) hβ0

theorem jov_V_Q {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q Q' m : ℝ) :
    |jovV β s1 Q m - jovV β s1 Q' m| ≤ β * |Q - Q'| := by
  rw [jovV, jovV]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (jov_A_Q hβ0 hβ1 s1 Q Q' m).trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hβ0 (abs_nonneg _)) hβ1.le
  · rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

theorem jov_V_lip {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    LipschitzWith (1 / (1 - β)).toNNReal (jovV β s1 Q) :=
  LipschitzWith.of_dist_le_mul fun m m' => by
    rw [Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq]
    exact (jov_A_lip hβ0 hβ1 s1 Q).dist_le_mul m m'

/-- **(6.8.8)** (LS, p. 192): there is a unique reservation wage `m̄₀` with
`m̄₀ + β∫J dF(·|m̄₀, σ₁²) = βQ`. -/
theorem eq_6_8_8 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (Q : ℝ) :
    ∃! mb, jovA β s1 Q mb = β * Q := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hcont : Continuous (jovA β s1 Q) := (jov_A_lip hβ0 hβ1 s1 Q).continuous
  -- lower bound: `J ≥ βQ`
  have hlow : ∀ m, m + β * (β * Q) ≤ jovA β s1 Q m := fun m => by
    rw [jovA]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const (β * Q)) (gs_integrable_lip (m := m) (v := s1)
      (jov_J_lip hβ1 Q)) fun θ => le_max_right (θ / (1 - β)) (β * Q)
    simpa using this
  -- upper bound for `m ≤ 0`
  set C := ∫ z, (max z 0 / (1 - β) + |β * Q|) ∂(gaussianReal 0 s1)
  have hup : ∀ m ≤ 0, jovA β s1 Q m ≤ m + β * C := fun m hm => by
    rw [jovA, gs_shift (jov_J_lip hβ1 Q).continuous]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    refine integral_mono (gs_integrable_lip (gs_lip_shift (jov_J_lip hβ1 Q) m))
      ((((gs_integrable_id 0 s1).sup (integrable_const 0)).div_const _).add
        (integrable_const _)) fun z => ?_
    simp only [jovJ]
    refine max_le ?_ ?_
    · have : (m + z) / (1 - β) ≤ max z 0 / (1 - β) :=
        div_le_div_of_nonneg_right ((by linarith : m + z ≤ z).trans (le_max_left _ _)) hp.le
      linarith [abs_nonneg (β * Q)]
    · have : 0 ≤ max z 0 / (1 - β) := div_nonneg (le_max_right _ _) hp.le
      linarith [le_abs_self (β * Q)]
  set a := min 0 (β * Q - β * C)
  set b := β * Q - β * (β * Q)
  have ha : jovA β s1 Q a ≤ β * Q := by
    have := hup a (min_le_left _ _)
    have : a ≤ β * Q - β * C := min_le_right _ _
    linarith
  have hb : β * Q ≤ jovA β s1 Q b := by
    have := hlow b
    simp only [b] at this ⊢
    linarith
  obtain ⟨mb, -, hmb⟩ := intermediate_value_uIcc hcont.continuousOn
    (show β * Q ∈ uIcc (jovA β s1 Q a) (jovA β s1 Q b) from by
      rw [uIcc_of_le (ha.trans hb)]
      exact ⟨ha, hb⟩)
  exact ⟨mb, hmb, fun y hy => (jov_A_strictMono hβ0 hβ1 s1 Q).injective (hy.trans hmb.symm)⟩

/-- **(6.8.7)** (LS, p. 192): `V(m₀) = A(m₀)` for `m₀ ≥ m̄₀` and `V(m₀) = βQ` for `m₀ ≤ m̄₀`. -/
theorem eq_6_8_7 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) :
    (∀ m, mb ≤ m → jovV β s1 Q m = jovA β s1 Q m) ∧ ∀ m, m ≤ mb → jovV β s1 Q m = β * Q := by
  have hm := (jov_A_strictMono hβ0 hβ1 s1 Q).monotone
  refine ⟨fun m h => max_eq_left ?_, fun m h => max_eq_right ?_⟩
  · rw [← hmb]
    exact hm h
  · rw [← hmb]
    exact hm h

/-- (6.8.10) (LS, p. 193): `θ̄ = θ̄F + (1/(1 − β) − β/(1 − β))θ̄(1 − F)` for any value `F`. -/
theorem eq_6_8_10 {β : ℝ} (hβ1 : β < 1) (θb F : ℝ) :
    θb = θb * F + (1 / (1 - β) - β / (1 - β)) * (θb * (1 - F)) := by
  have hp : (1 : ℝ) - β ≠ 0 := (sub_pos.2 hβ1).ne'
  field_simp
  ring

/-- **(6.8.11)** (LS, p. 193): at the reservation wage,
`θ̄ − m̄₀ = β/(1 − β) ∫ (θ′ − θ̄)⁺ dF(θ′|m̄₀, σ₁²)`, `θ̄ = β(1 − β)Q`. -/
theorem eq_6_8_11 {β : ℝ} (hβ1 : β < 1) (s1 : ℝ≥0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) :
    β * (1 - β) * Q - mb =
      β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hsplit : ∀ θ, jovJ β Q θ = β * Q + max (θ - β * (1 - β) * Q) 0 / (1 - β) := fun θ => by
    rw [jovJ, mc_max_split hβ1]
    ring_nf
  have hI : Integrable (fun θ => max (θ - β * (1 - β) * Q) 0) (gaussianReal mb s1) :=
    ((gs_integrable_id mb s1).sub (integrable_const _)).sup (integrable_const 0)
  rw [jovA] at hmb
  simp_rw [hsplit] at hmb
  rw [integral_add (integrable_const _) (hI.div_const _), integral_div] at hmb
  simp only [integral_const, probReal_univ, one_smul] at hmb
  set I := ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1)
  have e : β * (β * Q + I / (1 - β)) = β * (β * Q) + β / (1 - β) * I := by ring
  linarith

/-- **(6.8.12)** (LS, p. 193): for `β > 0` and `σ₁² > 0`, `θ̄ > m̄₀`: the worker becomes choosier
with tenure. -/
theorem eq_6_8_12 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {s1 : ℝ≥0} (hs1 : s1 ≠ 0) {Q mb : ℝ}
    (hmb : jovA β s1 Q mb = β * Q) : mb < β * (1 - β) * Q := by
  have h := eq_6_8_11 hβ1 s1 hmb
  have hpos := gs_posPart_pos (m := mb) hs1 (β * (1 - β) * Q)
  have : 0 < β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) :=
    mul_pos (div_pos hβ0 (sub_pos.2 hβ1)) hpos
  linarith

/-- (6.8.13): `Q ↦ ∫ V_Q dG(·|µ, K₀σ₀²)`. -/
noncomputable def jovPhi (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (Q : ℝ) : ℝ :=
  ∫ m, jovV β s1 Q m ∂(gaussianReal μ sG)

/-- LS, p. 194: the map (6.8.13) is a `β`-contraction. -/
theorem jovPhi_contracting {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    ContractingWith ⟨β, hβ0⟩ (jovPhi β s1 μ sG) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact gs_diff_le (jov_V_lip hβ0 hβ1 s1 Q) (jov_V_lip hβ0 hβ1 s1 Q')
      (jov_V_Q hβ0 hβ1 s1 Q Q') μ sG⟩

/-- The value `Q` of an unemployed worker, the unique solution of (6.8.13). -/
noncomputable def jovQ {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) : ℝ :=
  ContractingWith.fixedPoint _ (jovPhi_contracting hβ0 hβ1 s1 μ sG)

/-- **(6.8.14)–(6.8.17)** (LS, p. 194): with `Q` the fixed point of (6.8.13), `θ̄ = β(1 − β)Q` and
`m̄₀` the root of (6.8.8), `J` solves (6.8.14), `V` has the form (6.8.15), (6.8.16) holds, and
`Q = ∫V dG`; and `Q` is the only value for which (6.8.17) holds. -/
theorem eq_6_8_14_17 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    let Q := jovQ hβ0 hβ1 s1 μ sG
    ∃ mb, jovA β s1 Q mb = β * Q ∧
      (∀ θ, jovJ β Q θ = max (θ + β * jovJ β Q θ) (β * Q)) ∧
      (∀ m, mb ≤ m → jovV β s1 Q m = jovA β s1 Q m) ∧
      (∀ m, m ≤ mb → jovV β s1 Q m = β * Q) ∧
      β * (1 - β) * Q - mb =
        β / (1 - β) * ∫ θ, max (θ - β * (1 - β) * Q) 0 ∂(gaussianReal mb s1) ∧
      Q = ∫ m, jovV β s1 Q m ∂(gaussianReal μ sG) ∧
      ∀ Q', Q' = ∫ m, jovV β s1 Q' m ∂(gaussianReal μ sG) → Q' = Q := by
  intro Q
  obtain ⟨mb, hmb, -⟩ := eq_6_8_8 hβ0 hβ1 s1 Q
  obtain ⟨h7a, h7b⟩ := eq_6_8_7 hβ0 hβ1 s1 hmb
  refine ⟨mb, hmb, fun θ => (eq_6_8_4 hβ1 Q θ _).2 rfl, h7a, h7b, eq_6_8_11 hβ1 s1 hmb,
    (ContractingWith.fixedPoint_isFixedPt (jovPhi_contracting hβ0 hβ1 s1 μ sG)).symm,
    fun Q' h => ContractingWith.fixedPoint_unique (jovPhi_contracting hβ0 hβ1 s1 μ sG) h.symm⟩

/-- The operator `T` of p. 194:
`(TV)(m₀) = max{m₀ + β∫ max{θ/(1 − β), β∫V dG} dF(θ|m₀, σ₁²), β∫V dG}`. -/
noncomputable def jovT (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (V : ℝ → ℝ) (m : ℝ) : ℝ :=
  jovV β s1 (∫ x, V x ∂(gaussianReal μ sG)) m

theorem jovT_apply (β : ℝ) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) (V : ℝ → ℝ) (m : ℝ) :
    jovT β s1 μ sG V m = max (m + β * ∫ θ, max (θ / (1 - β))
      (β * ∫ x, V x ∂(gaussianReal μ sG)) ∂(gaussianReal m s1))
        (β * ∫ x, V x ∂(gaussianReal μ sG)) := rfl

/-- LS, p. 195, Blackwell's condition (1): `T` is monotone. -/
theorem jov_T_mono {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V V' : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG)) (hV' : Integrable V' (gaussianReal μ sG))
    (h : ∀ m, V m ≤ V' m) (m : ℝ) : jovT β s1 μ sG V m ≤ jovT β s1 μ sG V' m := by
  have hQ := integral_mono hV hV' h
  have hJ : ∀ θ, jovJ β (∫ x, V x ∂(gaussianReal μ sG)) θ ≤
      jovJ β (∫ x, V' x ∂(gaussianReal μ sG)) θ := fun θ =>
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hQ hβ0)
  refine max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono (gs_integrable_lip (jov_J_lip hβ1 _)) (gs_integrable_lip (jov_J_lip hβ1 _)) hJ)
    hβ0)) (mul_le_mul_of_nonneg_left hQ hβ0)

/-- LS, p. 195, Blackwell's condition (2): `T(V + c) ≤ TV + βc` for `c ≥ 0`. -/
theorem jov_T_disc {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG)) {c : ℝ} (hc : 0 ≤ c) (m : ℝ) :
    jovT β s1 μ sG (fun x => V x + c) m ≤ jovT β s1 μ sG V m + β * c := by
  set Q := ∫ x, V x ∂(gaussianReal μ sG)
  have hQ : ∫ x, (V x + c) ∂(gaussianReal μ sG) = Q + c := by
    rw [integral_add hV (integrable_const c)]
    simp [Q]
  rw [jovT, jovT, hQ]
  have h := jov_V_Q hβ0 hβ1 s1 (Q + c) Q m
  rw [add_sub_cancel_left, abs_of_nonneg hc] at h
  linarith [le_abs_self (jovV β s1 (Q + c) m - jovV β s1 Q m)]

/-- The solution `V*` of the functional equation. -/
noncomputable def jovVstar {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    (m : ℝ) : ℝ :=
  jovV β s1 (jovQ hβ0 hβ1 s1 μ sG) m

/-- LS, p. 195: `V*` is a continuous fixed point of `T`. -/
theorem jov_T_fixed {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    jovT β s1 μ sG (jovVstar hβ0 hβ1 s1 μ sG) = jovVstar hβ0 hβ1 s1 μ sG ∧
      Continuous (jovVstar hβ0 hβ1 s1 μ sG) := by
  refine ⟨funext fun m => ?_, (jov_V_lip hβ0 hβ1 s1 _).continuous⟩
  have h : jovPhi β s1 μ sG (jovQ hβ0 hβ1 s1 μ sG) = jovQ hβ0 hβ1 s1 μ sG :=
    ContractingWith.fixedPoint_isFixedPt (jovPhi_contracting hβ0 hβ1 s1 μ sG)
  rw [jovT, jovVstar]
  congr 1

/-- LS, p. 195: `V*` is the only fixed point of `T` among functions integrable against `G`. -/
theorem jov_T_unique {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {V : ℝ → ℝ} (hV : jovT β s1 μ sG V = V) : V = jovVstar hβ0 hβ1 s1 μ sG := by
  set Q := ∫ x, V x ∂(gaussianReal μ sG)
  have hfix : jovPhi β s1 μ sG Q = Q := by
    rw [jovPhi]
    conv_rhs => rw [show Q = ∫ x, V x ∂(gaussianReal μ sG) from rfl, ← hV]
    rfl
  have hQ : Q = jovQ hβ0 hβ1 s1 μ sG :=
    ContractingWith.fixedPoint_unique (jovPhi_contracting hβ0 hβ1 s1 μ sG) hfix
  rw [← hV]
  funext m
  rw [jovT, jovVstar, ← hQ]

/-- Correction (LS, p. 195): `V*` is unbounded above, so it does not lie in the space of bounded
functions on which Blackwell's theorem gives a unique solution. -/
theorem jov_Vstar_unbounded {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0) :
    ¬ BddAbove (Set.range (jovVstar hβ0 hβ1 s1 μ sG)) := by
  rintro ⟨M, hM⟩
  set Q := jovQ hβ0 hβ1 s1 μ sG
  have hlow : ∀ m, m + β * (β * Q) ≤ jovVstar hβ0 hβ1 s1 μ sG m := fun m => by
    refine le_trans ?_ (le_max_left _ _)
    rw [jovA]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const (β * Q)) (gs_integrable_lip (m := m) (v := s1)
      (jov_J_lip hβ1 Q)) fun θ => le_max_right (θ / (1 - β)) (β * Q)
    simpa using this
  have := hM ⟨M - β * (β * Q) + 1, rfl⟩
  have := hlow (M - β * (β * Q) + 1)
  linarith

/-- **Weighted-norm contraction** (decision 5): with weight `κ + |m|`, `κ > 0`, if
`|V(m) − V′(m)| ≤ D(κ + |m|)` for all `m`, then
`|TV(m) − TV′(m)| ≤ ρD(κ + |m|)` with `ρ = β(κ + ∫|x| dG)/κ`. -/
theorem jov_T_weighted {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {κ D : ℝ} (hκ : 0 < κ) {V V' : ℝ → ℝ} (hV : Integrable V (gaussianReal μ sG))
    (hV' : Integrable V' (gaussianReal μ sG)) (hD : ∀ m, |V m - V' m| ≤ D * (κ + |m|)) (m : ℝ) :
    |jovT β s1 μ sG V m - jovT β s1 μ sG V' m| ≤
      β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * (κ + |m|) := by
  have hE : 0 ≤ ∫ x, |x| ∂(gaussianReal μ sG) := integral_nonneg fun _ => abs_nonneg _
  have hD0 : 0 ≤ D := by
    have := (abs_nonneg _).trans (hD 0)
    simp only [abs_zero, add_zero] at this
    exact nonneg_of_mul_nonneg_left this hκ
  have hint : |∫ x, V x ∂(gaussianReal μ sG) - ∫ x, V' x ∂(gaussianReal μ sG)| ≤
      D * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) := by
    rw [← integral_sub hV hV']
    refine (abs_integral_le_integral_abs).trans ?_
    have hb : Integrable (fun x => D * (κ + |x|)) (gaussianReal μ sG) :=
      ((integrable_const κ).add (gs_integrable_id μ sG).abs).const_mul D
    calc ∫ x, |V x - V' x| ∂(gaussianReal μ sG) ≤ ∫ x, D * (κ + |x|) ∂(gaussianReal μ sG) :=
          integral_mono (hV.sub hV').abs hb hD
      _ = D * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) := by
          have habs : Integrable (fun x : ℝ => |x|) (gaussianReal μ sG) :=
            (gs_integrable_id μ sG).abs
          rw [integral_const_mul, integral_add (integrable_const κ) habs]
          simp
  have h1 := jov_V_Q hβ0 hβ1 s1 (∫ x, V x ∂(gaussianReal μ sG))
    (∫ x, V' x ∂(gaussianReal μ sG)) m
  rw [jovT, jovT]
  refine h1.trans ?_
  have h2 : β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * (κ + |m|) ≥
      β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * κ :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg m])
      (mul_nonneg (div_nonneg (mul_nonneg hβ0 (by linarith)) hκ.le) hD0)
  have h3 : β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ * D * κ =
      β * (D * (κ + ∫ x, |x| ∂(gaussianReal μ sG))) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hint hβ0]

/-- The weighted contraction modulus `ρ = β(κ + E|m₀|)/κ` is below one once
`κ > βE|m₀|/(1 − β)`. -/
theorem jov_rho_lt_one {β κ E : ℝ} (hβ1 : β < 1) (hκ : 0 < κ) (hκE : β * E / (1 - β) < κ) :
    β * (κ + E) / κ < 1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [div_lt_one hκ]
  rw [div_lt_iff₀ hp] at hκE
  linarith

/-- LS, p. 195 (successive approximations in the weighted norm): if `V₀` is integrable against
`G` and `|V₀ − V*| ≤ D(κ + |m|)`, then `|TⁿV₀ − V*| ≤ ρⁿD(κ + |m|)`, so with `ρ < 1` the
iterates converge to `V*`. -/
theorem jov_T_iterate {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s1 : ℝ≥0) (μ : ℝ) (sG : ℝ≥0)
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∀ {V : ℝ → ℝ} {D : ℝ}, Integrable V (gaussianReal μ sG) →
      (∀ m, |V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤ D * (κ + |m|)) →
        ∀ m, |(jovT β s1 μ sG)^[n] V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤
          (β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ) ^ n * D * (κ + |m|) := by
  set ρ := β * (κ + ∫ x, |x| ∂(gaussianReal μ sG)) / κ
  have hVs : Integrable (jovVstar hβ0 hβ1 s1 μ sG) (gaussianReal μ sG) :=
    gs_integrable_lip (jov_V_lip hβ0 hβ1 s1 _)
  induction n with
  | zero => intro V D _ hD m; simpa using hD m
  | succ n ih =>
    intro V D hV hD m
    rw [Function.iterate_succ_apply]
    have hTV : Integrable (jovT β s1 μ sG V) (gaussianReal μ sG) :=
      gs_integrable_lip (jov_V_lip hβ0 hβ1 s1 _)
    have hstep : ∀ m, |jovT β s1 μ sG V m - jovVstar hβ0 hβ1 s1 μ sG m| ≤ (ρ * D) * (κ + |m|) :=
      fun m => by
        have := jov_T_weighted hβ0 hβ1 s1 μ sG hκ hV hVs hD m
        rw [(jov_T_fixed hβ0 hβ1 s1 μ sG).1] at this
        calc _ ≤ ρ * D * (κ + |m|) := this
          _ = _ := by ring
    have := ih hTV hstep m
    calc _ ≤ ρ ^ n * (ρ * D) * (κ + |m|) := this
      _ = ρ ^ (n + 1) * D * (κ + |m|) := by ring

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Jovanovic's model: endogenous statistics (LS §6.8.2, pp. 195–197)

The first-period wage is `m₀ ∼ G = N(µ, K₀σ₀²)` and, given `m₀`, the match is
`θ = m₀ + e` with `e ∼ N(0, σ₁²)` independent: the joint law is the product measure `jovP` on
`ℝ × ℝ`, and the conditional law of `θ` given `m₀` is `F(·|m₀, σ₁²) = N(m₀, σ₁²)`.

* Acceptance splits into accept-and-quit and accept-and-stay (`jovStat_accept_split`), both of
  positive probability (`jovStat_quit_pos`, `jovStat_stay_pos`).
* `E[θ; m₀ ≥ m̄₀] = E[m₀; m₀ ≥ m̄₀]` (`jovStat_mean_theta`): the substitution
  `m₀ = ∫θ dF(θ|m₀, σ₁²)` on p. 196.
* (6.8.18)–(6.8.19): `w̄₂ > w̄₁`, wages rise with tenure (`eq_6_8_18_19`), from a general fact:
  removing the lower tail `θ < θ̄` raises a conditional mean (`jovStat_condMean_lt`).
* The quit probability `F(θ̄|m₀, σ₁²)` is strictly decreasing in the first-period wage `m₀`
  (`jovStat_quit_antitone`).
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Removing a lower tail raises a conditional mean: if `A ∩ {f < t}` and `A ∩ {f ≥ t}` both
have positive probability, `E[f | A] < E[f | A ∩ {f ≥ t}]`. -/
theorem jovStat_condMean_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (hfi : Integrable f P) {A : Set Ω} (hA : MeasurableSet A)
    {t : ℝ} (hC : 0 < P.real (A ∩ {x | f x < t})) (hB : 0 < P.real (A ∩ {x | t ≤ f x})) :
    (∫ x in A, f x ∂P) / P.real A <
      (∫ x in A ∩ {x | t ≤ f x}, f x ∂P) / P.real (A ∩ {x | t ≤ f x}) := by
  set B := A ∩ {x | t ≤ f x}
  set C := A ∩ {x | f x < t}
  have hBm : MeasurableSet B := hA.inter (measurableSet_le measurable_const hf)
  have hCm : MeasurableSet C := hA.inter (measurableSet_lt hf measurable_const)
  have hdisj : Disjoint C B := Set.disjoint_left.2 fun x hx hx' => by
    have := hx.2
    have := hx'.2
    simp only [Set.mem_ofPred_eq] at *
    linarith
  have hAeq : A = C ∪ B := by
    ext x
    constructor
    · intro hx
      rcases lt_or_ge (f x) t with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  have hsplit : ∫ x in A, f x ∂P = (∫ x in C, f x ∂P) + ∫ x in B, f x ∂P := by
    rw [hAeq, setIntegral_union hdisj hBm hfi.integrableOn hfi.integrableOn]
  have hPA : P.real A = P.real C + P.real B := by
    rw [hAeq, measureReal_union hdisj hBm]
  have hCint : ∫ x in C, f x ∂P < t * P.real C := by
    have hnn : 0 ≤ᵐ[P.restrict C] fun x => t - f x := by
      filter_upwards [ae_restrict_mem hCm] with x hx
      exact sub_nonneg.2 hx.2.le
    have hint : Integrable (fun x => t - f x) (P.restrict C) :=
      (integrable_const t).sub hfi.integrableOn
    have hpos := (integral_pos_iff_support_of_nonneg_ae hnn hint).2 (by
      rw [Measure.restrict_apply' hCm]
      refine lt_of_lt_of_le ?_ (measure_mono fun x hx => ⟨?_, hx⟩)
      · rw [measureReal_def] at hC
        exact ENNReal.toReal_pos_iff.1 hC |>.1
      · simp only [Function.mem_support]
        exact (sub_pos.2 hx.2).ne')
    rw [integral_sub (integrable_const t) hfi.integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm] at hpos
    linarith
  have hBint : t * P.real B ≤ ∫ x in B, f x ∂P := by
    have := setIntegral_ge_of_const_le (c := t) hBm (measure_ne_top P B) (fun x hx => hx.2)
      hfi.integrableOn
    simpa [measureReal_def, mul_comm] using this
  have hPApos : 0 < P.real A := by rw [hPA]; linarith
  rw [div_lt_div_iff₀ hPApos hB, hsplit, hPA]
  set w2 := (∫ x in B, f x ∂P) / P.real B
  have hw2 : ∫ x in B, f x ∂P = w2 * P.real B := by
    simp only [w2]
    field_simp
  have ht : t ≤ w2 := by
    rw [le_div_iff₀ hB]
    exact hBint
  rw [hw2]
  nlinarith

/-- The joint law of `(m₀, e)`: `N(µ, K₀σ₀²) ⊗ N(0, σ₁²)`; the match is `θ = m₀ + e`. -/
noncomputable abbrev jovP (μ : ℝ) (sG s1 : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal μ sG).prod (gaussianReal 0 s1)

/-- LS, p. 191: given `m₀`, the match `θ = m₀ + e` has law `F(·|m₀, σ₁²) = N(m₀, σ₁²)`. -/
theorem jovStat_cond_law (m : ℝ) (s1 : ℝ≥0) :
    (gaussianReal 0 s1).map (fun e => m + e) = gaussianReal m s1 := by
  have := gaussianReal_map_const_add (μ := 0) (v := s1) m
  rwa [zero_add] at this

/-- LS, p. 195: `Prob{m₀ ≥ m̄₀}` is the sum of the probabilities of accepting and quitting,
`θ < θ̄`, and of accepting and staying, `θ ≥ θ̄`. -/
theorem jovStat_accept_split (μ : ℝ) (sG s1 : ℝ≥0) (mb θb : ℝ) :
    (jovP μ sG s1).real {x | mb ≤ x.1} =
      (jovP μ sG s1).real ({x | mb ≤ x.1} ∩ {x | x.1 + x.2 < θb}) +
        (jovP μ sG s1).real ({x | mb ≤ x.1} ∩ {x | θb ≤ x.1 + x.2}) := by
  have hm : MeasurableSet {x : ℝ × ℝ | x.1 + x.2 < θb} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  have hc : {x : ℝ × ℝ | θb ≤ x.1 + x.2} = {x | x.1 + x.2 < θb}ᶜ := by ext; simp
  rw [hc, ← Set.sdiff_eq, measureReal_inter_add_sdiff (s := {x : ℝ × ℝ | mb ≤ x.1}) hm]

theorem jovStat_rect_pos {μ : ℝ} {sG s1 : ℝ≥0} {S T : Set ℝ}
    (hS : 0 < gaussianReal μ sG S) (hT : 0 < gaussianReal 0 s1 T) :
    0 < (jovP μ sG s1) (S ×ˢ T) := by
  rw [jovP, Measure.prod_prod]
  exact ENNReal.mul_pos hS.ne' hT.ne'

/-- LS, p. 195: for positive variances, accepting and then quitting has positive probability. -/
theorem jovStat_quit_pos {μ : ℝ} {sG s1 : ℝ≥0} (hG : sG ≠ 0) (h1 : s1 ≠ 0) (mb θb : ℝ) :
    0 < (jovP μ sG s1).real ({x | mb ≤ x.1} ∩ {x | x.1 + x.2 < θb}) := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos (lt_of_lt_of_le (jovStat_rect_pos (gs_pos_Icc hG
    (lt_add_one mb)) (gs_pos_Iio h1 (θb - mb - 1))) (measure_mono fun x hx => ?_)).ne'
    (measure_ne_top _ _)
  obtain ⟨⟨h1x, h2x⟩, h3x⟩ := hx
  simp only [mem_Iio] at h3x
  exact ⟨h1x, by simp only [Set.mem_ofPred_eq]; linarith⟩

/-- LS, p. 195: for positive variances, accepting and staying has positive probability. -/
theorem jovStat_stay_pos {μ : ℝ} {sG s1 : ℝ≥0} (hG : sG ≠ 0) (h1 : s1 ≠ 0) (mb θb : ℝ) :
    0 < (jovP μ sG s1).real ({x | mb ≤ x.1} ∩ {x | θb ≤ x.1 + x.2}) := by
  rw [measureReal_def]
  refine ENNReal.toReal_pos (lt_of_lt_of_le (jovStat_rect_pos (gs_pos_Icc hG
    (lt_add_one mb)) (gs_pos_Ioi h1 (θb - mb))) (measure_mono fun x hx => ?_)).ne'
    (measure_ne_top _ _)
  obtain ⟨⟨h1x, h2x⟩, h3x⟩ := hx
  simp only [mem_Ioi] at h3x
  exact ⟨h1x, by simp only [Set.mem_ofPred_eq]; linarith⟩

/-- LS, p. 196: `E[θ; m₀ ≥ m̄₀] = E[m₀; m₀ ≥ m̄₀]`, since `E[e] = 0`. -/
theorem jovStat_mean_theta (μ : ℝ) (sG s1 : ℝ≥0) (mb : ℝ) :
    ∫ x in {x : ℝ × ℝ | mb ≤ x.1}, (x.1 + x.2) ∂(jovP μ sG s1) =
      ∫ m in Ici mb, m ∂(gaussianReal μ sG) := by
  have hA : {x : ℝ × ℝ | mb ≤ x.1} = Ici mb ×ˢ univ := by ext; simp
  rw [hA, jovP, ← Measure.restrict_univ (μ := gaussianReal 0 s1), ← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  have h1 : Integrable (fun x : ℝ × ℝ => x.1)
      (((gaussianReal μ sG).restrict (Ici mb)).prod (gaussianReal 0 s1)) :=
    ((gs_integrable_id μ sG).restrict).comp_fst _
  have h2 : Integrable (fun x : ℝ × ℝ => x.2)
      (((gaussianReal μ sG).restrict (Ici mb)).prod (gaussianReal 0 s1)) :=
    (gs_integrable_id 0 s1).comp_snd _
  rw [integral_add h1 h2, integral_fun_fst (fun m : ℝ => m), integral_fun_snd (fun e : ℝ => e),
    integral_id_gaussianReal]
  simp

/-- **(6.8.18)–(6.8.19)** (LS, pp. 195–196): for positive variances, any thresholds `m̄₀`, `θ̄`,
the mean wage `w̄₂` of workers in their second period of tenure exceeds the mean first-period
wage `w̄₁`: wages rise with tenure. -/
theorem eq_6_8_18_19 {μ : ℝ} {sG s1 : ℝ≥0} (hG : sG ≠ 0) (h1 : s1 ≠ 0) (mb θb : ℝ) :
    (∫ m in Ici mb, m ∂(gaussianReal μ sG)) / (gaussianReal μ sG).real (Ici mb) <
      (∫ x in {x : ℝ × ℝ | mb ≤ x.1} ∩ {x | θb ≤ x.1 + x.2}, (x.1 + x.2) ∂(jovP μ sG s1)) /
        (jovP μ sG s1).real ({x : ℝ × ℝ | mb ≤ x.1} ∩ {x | θb ≤ x.1 + x.2}) := by
  have hPA : (jovP μ sG s1).real {x : ℝ × ℝ | mb ≤ x.1} = (gaussianReal μ sG).real (Ici mb) := by
    have hA : {x : ℝ × ℝ | mb ≤ x.1} = Ici mb ×ˢ univ := by ext; simp
    rw [hA, measureReal_def, jovP, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  rw [← jovStat_mean_theta μ sG s1 mb, ← hPA]
  have hf : Measurable fun x : ℝ × ℝ => x.1 + x.2 := measurable_fst.add measurable_snd
  have hfi : Integrable (fun x : ℝ × ℝ => x.1 + x.2) (jovP μ sG s1) :=
    ((gs_integrable_id μ sG).comp_fst _).add ((gs_integrable_id 0 s1).comp_snd _)
  exact jovStat_condMean_lt hf hfi (measurableSet_le measurable_const measurable_fst)
    (jovStat_quit_pos hG h1 mb θb) (jovStat_stay_pos hG h1 mb θb)

/-- LS, pp. 196–197: the probability of a subsequent quit, `F(θ̄|m₀, σ₁²)`, is strictly
decreasing in the first-period wage `m₀`. -/
theorem jovStat_quit_antitone {s1 : ℝ≥0} (h1 : s1 ≠ 0) (θb : ℝ) :
    StrictAnti fun m => (gaussianReal m s1).real (Iio θb) := fun m m' hm => by
  have e : ∀ m, (gaussianReal m s1).real (Iio θb) = (gaussianReal 0 s1).real (Iio (θb - m)) :=
    fun m => by
      rw [← jovStat_cond_law m s1, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_const_add m) measurableSet_Iio]
      congr 2
      ext e
      simp only [mem_preimage, mem_Iio]
      constructor <;> intro h <;> linarith
  simp only
  rw [e m, e m']
  have hsub : Iio (θb - m') ⊆ Iio (θb - m) := Iio_subset_Iio (by linarith)
  have hdiff : 0 < (gaussianReal 0 s1) (Ico (θb - m') (θb - m)) :=
    gs_pos_of_volume h1 (by simp [hm])
  rw [measureReal_def, measureReal_def, ← Iio_union_Ico_eq_Iio (by linarith : θb - m' ≤ θb - m),
    measure_union (Set.disjoint_left.2 fun x hx hx' => by
      simp only [mem_Iio, mem_Ico] at hx hx'
      linarith) measurableSet_Ico, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have := ENNReal.toReal_pos hdiff.ne' (measure_ne_top _ _)
  linarith

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# A longer horizon version of Jovanovic's model (LS §6.9, pp. 197–199)

* (6.9.1): the scalar Kalman filter `K_t = Σ_t/(Σ_t + R)`, `Σ_{t+1} = Σ_tR/(Σ_t + R)`
  (`lhSigma`): `Σ_t > 0`, `1/Σ_{t+1} = 1/R + 1/Σ_t` with `R = σ_u²` (`lh_sigma_inv`; the text
  prints `σ_a²`), `Σ_t = Σ₀R/(R + tΣ₀)` (`lh_sigma_closed`), so `Σ_t` decreases strictly to `0`
  (`lh_sigma_strictAnti`, `lh_sigma_tendsto`). The estimates `m_t = (1 − K_t)m_{t−1} + K_ty_t`
  are the precision-weighted averages `Σ_{t+1}(µ/Σ₀ + Σ_{s ≤ t} y_s/R)` (`lh_mean_closed`), and
  `K_{t+1}Σ_{t+1} = Σ_{t+1} − Σ_{t+2}`, the variance of `m_{t+1}` given `yᵗ` (`lh_var_decomp`).
* (6.9.2)–(6.9.4): backward induction `v_{T+1} = J`, `v_t(m) = max{m + β∫v_{t+1} dN(m, s_t), βQ}`
  (`lhW`, `lhW_succ`), for any variances `s_t` (the text's `Σ_{T+1}` and `K_{t+1}Σ_{t+1}`,
  `lhVar`). Each `v_t` is nondecreasing, `1/(1 − β)`-Lipschitz, at least `βQ`, and
  `β`-Lipschitz in `Q` (`lhW_props`).
* (6.9.6): each period has a unique reservation wage `m̄_t`, for every `t = 0, …, T`
  (`eq_6_9_6`), and `m̄_{T+1} = θ̄ = β(1 − β)Q` (`eq_6_8_5`).
* (6.9.5) and the algorithm on p. 199: `Q ↦ ∫ v₀ dN(µ, K₀Σ₀)` is a `β`-contraction
  (`lh_Qmap_contracting`), so `Q` exists and is unique; the relaxed iteration
  `Q_{i+1} = gQ_i + (1 − g)Q̃_i`, `g ∈ [0, 1)`, is a `(g + (1 − g)β)`-contraction with the same
  fixed point, and converges to it (`lh_algorithm`).

Corrections. Step c of the algorithm should evaluate (6.9.5) with `v₀`, not `v₁` (the map above
uses `v₀`). (6.9.6) should run over `t = 0, …, T − 1` (`m̄₀` is needed). The recursion for the
precision is `(Σ_{t+1})⁻¹ = (σ_u²)⁻¹ + (Σ_t)⁻¹`.
-/

namespace LS.SearchUnemployment

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

/-- (6.9.1c): `Σ₀` given, `Σ_{t+1} = Σ_tR/(Σ_t + R)`. -/
noncomputable def lhSigma (S0 R : ℝ) : ℕ → ℝ
  | 0 => S0
  | t + 1 => lhSigma S0 R t * R / (lhSigma S0 R t + R)

/-- (6.9.1b): the Kalman gain `K_t = Σ_t/(Σ_t + R)`. -/
noncomputable def lhGain (S0 R : ℝ) (t : ℕ) : ℝ := lhSigma S0 R t / (lhSigma S0 R t + R)

theorem lh_sigma_pos {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) : 0 < lhSigma S0 R t := by
  induction t with
  | zero => exact h0
  | succ t ih => exact div_pos (mul_pos ih hR) (add_pos ih hR)

/-- LS, p. 199 (corrected): `(Σ_{t+1})⁻¹ = R⁻¹ + (Σ_t)⁻¹` with `R = σ_u²`. -/
theorem lh_sigma_inv {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    (lhSigma S0 R (t + 1))⁻¹ = R⁻¹ + (lhSigma S0 R t)⁻¹ := by
  have h := lh_sigma_pos h0 hR t
  rw [lhSigma]
  field_simp

/-- LS, p. 199: `Σ_t = Σ₀R/(R + tΣ₀)`. -/
theorem lh_sigma_closed {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    lhSigma S0 R t = S0 * R / (R + t * S0) := by
  induction t with
  | zero => simp [lhSigma, hR.ne']
  | succ t ih =>
    rw [lhSigma, ih]
    have h1 : 0 < R + t * S0 := by positivity
    have h2 : 0 < R + (t + 1) * S0 := by positivity
    push_cast
    field_simp
    ring

/-- LS, p. 199: `Σ_{t+1} < Σ_t`. -/
theorem lh_sigma_strictAnti {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) :
    StrictAnti (lhSigma S0 R) := strictAnti_nat_of_succ_lt fun t => by
  have h := lh_sigma_pos h0 hR t
  rw [lhSigma, div_lt_iff₀ (add_pos h hR)]
  nlinarith

/-- LS, p. 199: `Σ_t → 0`: the match is eventually learned. -/
theorem lh_sigma_tendsto {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) :
    Tendsto (lhSigma S0 R) atTop (𝓝 0) := by
  have e : lhSigma S0 R = fun t : ℕ => S0 * R / (R + t * S0) :=
    funext (lh_sigma_closed h0 hR)
  rw [e]
  have h : Tendsto (fun t : ℕ => R + t * S0) atTop atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop).atTop_mul_const h0)
  simpa [div_eq_mul_inv] using h.inv_tendsto_atTop.const_mul (S0 * R)

/-- (6.9.1a): `m_{−1} = µ` (index `0`) and `m_t = (1 − K_t)m_{t−1} + K_ty_t` (index `t + 1`). -/
noncomputable def lhMean (S0 R μ : ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => μ
  | t + 1 => (1 - lhGain S0 R t) * lhMean S0 R μ y t + lhGain S0 R t * y t

/-- (6.9.1a) (LS, p. 197): the recursive estimate is the precision-weighted average,
`m_{t−1} = Σ_t(µ/Σ₀ + ∑_{s < t} y_s/R)`. -/
theorem lh_mean_closed {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (μ : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    lhMean S0 R μ y t =
      lhSigma S0 R t * (μ / S0 + (∑ s ∈ Finset.range t, y s) / R) := by
  induction t with
  | zero =>
    simp only [lhMean, lhSigma, Finset.range_zero, Finset.sum_empty, zero_div, add_zero]
    field_simp
  | succ t ih =>
    have h := lh_sigma_pos h0 hR t
    rw [lhMean, ih, lhGain, Finset.sum_range_succ, lhSigma]
    field_simp
    ring

/-- LS, p. 198: `m_{t+1} ∼ N(m_t, K_{t+1}Σ_{t+1})` given `yᵗ`: the variance is
`K_{t+1}Σ_{t+1} = Σ_{t+1} − Σ_{t+2}`, the drop in the conditional variance of `θ`. -/
theorem lh_var_decomp {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (t : ℕ) :
    lhGain S0 R (t + 1) * lhSigma S0 R (t + 1) = lhSigma S0 R (t + 1) - lhSigma S0 R (t + 2) := by
  have h := lh_sigma_pos h0 hR (t + 1)
  have e : lhSigma S0 R (t + 2) = lhSigma S0 R (t + 1) * R / (lhSigma S0 R (t + 1) + R) := rfl
  rw [lhGain, e]
  field_simp
  ring

/-- The variances of the text: `Σ_{T+1}` for `v_T` (step `0`) and `K_{t+1}Σ_{t+1}` for `v_t`,
`t = T − j` (step `j ≥ 1`). -/
noncomputable def lhVar (S0 R : ℝ) (T j : ℕ) : ℝ≥0 :=
  if j = 0 then (lhSigma S0 R (T + 1)).toNNReal
  else (lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1)).toNNReal

/-- LS, p. 198: for `Σ₀, R > 0` the variances are the Kalman values: `Σ_{T+1}` at step `0` and
`K_{t+1}Σ_{t+1}`, `t = T − j`, at step `j ≥ 1`, all positive. -/
theorem lh_var_coe {S0 R : ℝ} (h0 : 0 < S0) (hR : 0 < R) (T : ℕ) :
    ((lhVar S0 R T 0 : ℝ) = lhSigma S0 R (T + 1) ∧ 0 < lhSigma S0 R (T + 1)) ∧
      ∀ j, j ≠ 0 → (lhVar S0 R T j : ℝ) = lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1) ∧
        0 < lhGain S0 R (T - j + 1) * lhSigma S0 R (T - j + 1) := by
  have hpos : ∀ t, 0 < lhGain S0 R t * lhSigma S0 R t := fun t => by
    have h := lh_sigma_pos h0 hR t
    exact mul_pos (div_pos h (add_pos h hR)) h
  refine ⟨⟨?_, lh_sigma_pos h0 hR _⟩, fun j hj => ⟨?_, hpos _⟩⟩
  · simp [lhVar, (lh_sigma_pos h0 hR (T + 1)).le]
  · simp [lhVar, hj, (hpos (T - j + 1)).le]

/-- (6.9.2)–(6.9.4): `lhW s Q 0 = v_{T+1} = J` and
`lhW s Q (j + 1) = v_{T−j}`, `v(m) = max{m + β∫v′ dN(m, s_j), βQ}`. -/
noncomputable def lhW (β : ℝ) (s : ℕ → ℝ≥0) (Q : ℝ) : ℕ → ℝ → ℝ
  | 0 => jovJ β Q
  | j + 1 => fun m => max (m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j))) (β * Q)

theorem lhW_succ (β : ℝ) (s : ℕ → ℝ≥0) (Q : ℝ) (j : ℕ) (m : ℝ) :
    lhW β s Q (j + 1) m = max (m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j))) (β * Q) :=
  rfl

/-- (6.9.2)–(6.9.4): every `v_t` is `1/(1 − β)`-Lipschitz, nondecreasing, at least `βQ`, and
`β`-Lipschitz in `Q`. -/
theorem lhW_props {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (j : ℕ) :
    ∀ Q, LipschitzWith (1 / (1 - β)).toNNReal (lhW β s Q j) ∧ Monotone (lhW β s Q j) ∧
      (∀ m, β * Q ≤ lhW β s Q j m) ∧ ∀ Q' m, |lhW β s Q j m - lhW β s Q' j m| ≤ β * |Q - Q'| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  induction j with
  | zero =>
    intro Q
    exact ⟨jov_J_lip hβ1 Q, jov_J_mono hβ1 Q, fun m => le_max_right _ _,
      fun Q' m => jov_J_Q hβ0 Q Q' m⟩
  | succ j ih =>
    intro Q
    obtain ⟨hL, hM, -, -⟩ := ih Q
    refine ⟨LipschitzWith.of_dist_le_mul fun m m' => ?_, fun m m' h => ?_,
      fun m => le_max_right _ _, fun Q' m => ?_⟩
    · have h := (gs_lip hL (s j)).dist_le_mul m m'
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at h
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), lhW_succ, lhW_succ]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have e : m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) -
          (m' + β * ∫ x, lhW β s Q j x ∂(gaussianReal m' (s j))) = (m - m') + β *
            (∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) -
              ∫ x, lhW β s Q j x ∂(gaussianReal m' (s j))) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hβ0]
      have e2 : 1 / (1 - β) * |m - m'| = |m - m'| + β * (1 / (1 - β) * |m - m'|) := by
        field_simp
        ring
      rw [e2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h hβ0)
    · rw [lhW_succ, lhW_succ]
      exact max_le_max (add_le_add h (mul_le_mul_of_nonneg_left (gs_mono hL hM (s j) h) hβ0))
        le_rfl
    · obtain ⟨hL', -, -, -⟩ := ih Q'
      obtain ⟨-, -, -, hQ⟩ := ih Q
      rw [lhW_succ, lhW_succ]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
        refine (mul_le_mul_of_nonneg_left (gs_diff_le hL hL' (hQ Q') m (s j)) hβ0).trans ?_
        exact mul_le_of_le_one_left (mul_nonneg hβ0 (abs_nonneg _)) hβ1.le
      · rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]

/-- A root lemma: if `f` is Lipschitz, nondecreasing and `f ≥ b`, then
`A(m) = m + β∫f dN(m, s)` takes every value exactly once. -/
theorem lh_root {β : ℝ} (hβ0 : 0 ≤ β) {s : ℝ≥0} {K : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith K f)
    (hm : Monotone f) {b : ℝ} (hb : ∀ x, b ≤ f x) (target : ℝ) :
    ∃! mb, mb + β * ∫ x, f x ∂(gaussianReal mb s) = target := by
  set A := fun m => m + β * ∫ x, f x ∂(gaussianReal m s)
  have hsm : StrictMono A := fun m m' h =>
    add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (gs_mono hf hm s h.le) hβ0)
  have hcont : Continuous A :=
    continuous_id.add (continuous_const.mul (gs_lip hf s).continuous)
  have hlow : ∀ m, m + β * b ≤ A m := fun m => by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    have := integral_mono (integrable_const b) (gs_integrable_lip (m := m) (v := s) hf) hb
    simpa using this
  set C := ∫ z, f z ∂(gaussianReal 0 s)
  have hup : ∀ m ≤ 0, A m ≤ m + β * C := fun m hm0 => by
    simp only [A]
    rw [gs_shift hf.continuous]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
    exact integral_mono (gs_integrable_lip (gs_lip_shift hf m)) (gs_integrable_lip hf)
      fun z => hm (by linarith)
  set a := min 0 (target - β * C)
  set c := target - β * b
  have ha : A a ≤ target := by
    have := hup a (min_le_left _ _)
    have : a ≤ target - β * C := min_le_right _ _
    linarith
  have hc : target ≤ A c := by
    have := hlow c
    simp only [c] at this ⊢
    linarith
  obtain ⟨mb, -, hmb⟩ := intermediate_value_uIcc hcont.continuousOn
    (show target ∈ uIcc (A a) (A c) from by
      rw [uIcc_of_le (ha.trans hc)]
      exact ⟨ha, hc⟩)
  exact ⟨mb, hmb, fun y hy => hsm.injective (hy.trans hmb.symm)⟩

/-- **(6.9.6)** (LS, p. 198): every period `t = 0, …, T` (step `j = T − t`) has a unique
reservation wage `m̄_t` with `m̄_t + β∫v_{t+1} dN(m̄_t, s_t) = βQ`, and `v_t(m) = βQ` below it,
`v_t(m) = m + β∫v_{t+1} dN(m, s_t)` above it. -/
theorem eq_6_9_6 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (Q : ℝ) (j : ℕ) :
    ∃ mb, (mb + β * ∫ x, lhW β s Q j x ∂(gaussianReal mb (s j)) = β * Q ∧
      ∀ y, y + β * ∫ x, lhW β s Q j x ∂(gaussianReal y (s j)) = β * Q → y = mb) ∧
      (∀ m, m ≤ mb → lhW β s Q (j + 1) m = β * Q) ∧
      ∀ m, mb ≤ m → lhW β s Q (j + 1) m = m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) := by
  obtain ⟨hL, hM, hb, -⟩ := lhW_props hβ0 hβ1 s j Q
  obtain ⟨mb, hmb, huniq⟩ := lh_root hβ0 (s := s j) hL hM hb (β * Q)
  have hmono : Monotone fun m => m + β * ∫ x, lhW β s Q j x ∂(gaussianReal m (s j)) :=
    fun m m' h => add_le_add h (mul_le_mul_of_nonneg_left (gs_mono hL hM (s j) h) hβ0)
  refine ⟨mb, ⟨hmb, huniq⟩, fun m h => max_eq_right ?_, fun m h => max_eq_left ?_⟩
  · rw [← hmb]
    exact hmono h
  · rw [← hmb]
    exact hmono h

/-- (6.9.5): `Q̃(Q) = ∫ v₀ dN(µ, K₀Σ₀)`, with `v₀ = lhW s Q (T + 1)`. -/
noncomputable def lhQmap (β : ℝ) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ) (sG : ℝ≥0) (Q : ℝ) : ℝ :=
  ∫ m, lhW β s Q (T + 1) m ∂(gaussianReal μ sG)

/-- **(6.9.5)** (LS, p. 198): `Q ↦ ∫ v₀ dN(µ, K₀Σ₀)` is a `β`-contraction, so (6.9.2)–(6.9.5)
have a unique solution `Q`. -/
theorem lh_Qmap_contracting {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ)
    (sG : ℝ≥0) : ContractingWith ⟨β, hβ0⟩ (lhQmap β s T μ sG) :=
  ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => by
    rw [Real.dist_eq, Real.dist_eq]
    exact gs_diff_le (lhW_props hβ0 hβ1 s (T + 1) Q).1 (lhW_props hβ0 hβ1 s (T + 1) Q').1
      ((lhW_props hβ0 hβ1 s (T + 1) Q).2.2.2 Q') μ sG⟩

/-- The algorithm on p. 199: for a relaxation parameter `g ∈ [0, 1)`, the map
`Q ↦ gQ + (1 − g)Q̃(Q)` is a `(g + (1 − g)β)`-contraction whose fixed points are those of `Q̃`,
and its iterates converge to the unique solution `Q` from any guess. -/
theorem lh_algorithm {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ≥0) (T : ℕ) (μ : ℝ)
    (sG : ℝ≥0) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    (∀ Q Q', |(g * Q + (1 - g) * lhQmap β s T μ sG Q) - (g * Q' + (1 - g) * lhQmap β s T μ sG Q')|
      ≤ (g + (1 - g) * β) * |Q - Q'|) ∧ g + (1 - g) * β < 1 ∧
      (∀ Q, g * Q + (1 - g) * lhQmap β s T μ sG Q = Q ↔ lhQmap β s T μ sG Q = Q) ∧
      ∀ Q₁, Tendsto (fun i => (fun Q => g * Q + (1 - g) * lhQmap β s T μ sG Q)^[i] Q₁) atTop
        (𝓝 (ContractingWith.fixedPoint _ (lh_Qmap_contracting hβ0 hβ1 s T μ sG))) := by
  have hc := lh_Qmap_contracting hβ0 hβ1 s T μ sG
  have hlip : ∀ Q Q', |(g * Q + (1 - g) * lhQmap β s T μ sG Q) -
      (g * Q' + (1 - g) * lhQmap β s T μ sG Q')| ≤ (g + (1 - g) * β) * |Q - Q'| := fun Q Q' => by
    have h := hc.2.dist_le_mul Q Q'
    rw [Real.dist_eq, Real.dist_eq] at h
    change _ ≤ β * _ at h
    have e : (g * Q + (1 - g) * lhQmap β s T μ sG Q) - (g * Q' + (1 - g) * lhQmap β s T μ sG Q') =
        g * (Q - Q') + (1 - g) * (lhQmap β s T μ sG Q - lhQmap β s T μ sG Q') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - g)]
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - g)]
  have hρ : g + (1 - g) * β < 1 := by nlinarith
  have hρ0 : 0 ≤ g + (1 - g) * β := by nlinarith
  have hfix : ∀ Q, g * Q + (1 - g) * lhQmap β s T μ sG Q = Q ↔ lhQmap β s T μ sG Q = Q :=
    fun Q => by
      have h1 : (1 : ℝ) - g ≠ 0 := by linarith
      constructor
      · intro h
        have : (1 - g) * (lhQmap β s T μ sG Q - Q) = 0 := by linarith
        rcases mul_eq_zero.1 this with h2 | h2
        · exact absurd h2 h1
        · linarith
      · intro h
        rw [h]
        ring
  refine ⟨hlip, hρ, hfix, fun Q₁ => ?_⟩
  have hc' : ContractingWith ⟨g + (1 - g) * β, hρ0⟩
      (fun Q => g * Q + (1 - g) * lhQmap β s T μ sG Q) :=
    ⟨hρ, LipschitzWith.of_dist_le_mul fun Q Q' => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hlip Q Q'⟩
  have hsame : ContractingWith.fixedPoint _ hc' = ContractingWith.fixedPoint _ hc := by
    refine ContractingWith.fixedPoint_unique hc ?_
    exact (hfix _).1 (ContractingWith.fixedPoint_isFixedPt hc')
  rw [← hsame]
  exact ContractingWith.tendsto_iterate_fixedPoint hc' Q₁

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# More numerical dynamic programming (LS Appendix 6.A, pp. 201–204)

## 6.A.1 Search with Markov wages

Wages `w̃ᵢ` follow a Markov chain `P` on `n` states and `v = max{w̃/(1 − β), βPv}`.

* The Bellman operator is a `β`-contraction on `ℝⁿ` (`appx_contracting`), so the Bellman
  equation has a unique solution.
* With independent offers (all rows of `P` equal) the policy has the reservation-wage form
  (`appx_iid_reservation`).
* Correction: the text says that restrictions making `w` positively serially correlated give the
  reservation form. They do not, even when the rows of `P` are stochastically monotone: with
  `w̃ = (1, 2, 10)`, `β = 9/10` and rows `δ₁, δ₃, δ₃`, the wage is positively autocorrelated under
  the stationary distribution `(1/2, 0, 1/2)`, yet the worker accepts `w̃₁` and `w̃₃` and rejects
  `w̃₂` (`appx_counterexample`).

## 6.A.2 A Jovanovic model

* (6.A.1): the rows of the tridiagonal `P_t` are probability vectors for `qᵗ ≤ 1/2`
  (`eq_6_A_1`).
* (6.A.2b): `v_{T+1} = max{w̃ + β(1 − λ)v_{T+1} + βλQ, βQ + c}` holds iff
  `v_{T+1} = max{(w̃ + βλQ)/(1 − β(1 − λ)), βQ + c}` (`eq_6_A_2b`).
* Wage distributions: `δ_k` is a probability vector on the accepted wages (`appx_delta`),
  `γ_{k+1} = Σᵢ P_k(i, ·)δ_k(i)` is one too (`appx_gamma`), and the separation probability is
  `Q(j) = Σ_{h<ρ(j)} γ_j(h) = 1 − Σ_{h ≥ ρ(j)} γ_j(h)` (`appx_separation`).

The figures are numerical.
-/

namespace LS.SearchUnemployment

open Finset

variable {n : ℕ}

/-- The Bellman operator `v ↦ max{w̃/(1 − β), βPv}` of 6.A.1. -/
noncomputable def appxT (w : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (β : ℝ) (v : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  max (w i / (1 - β)) (β * ∑ j, P i j * v j)

/-- LS, p. 201: for a stochastic matrix `P`, the Bellman operator is a `β`-contraction. -/
theorem appx_contracting (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ} (hP0 : ∀ i j, 0 ≤ P i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (appxT w P β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, appxT, appxT]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ0, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  calc |∑ j, (P i j * v j - P i j * v' j)| ≤ ∑ j, |P i j * v j - P i j * v' j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * dist v v' := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 i j)]
        exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist v v' j)
          (hP0 i j)
    _ = dist v v' := by rw [← Finset.sum_mul, hP1 i, one_mul]

/-- LS, p. 201: with independent offers, `P(i, ·) = µ` for all `i`, any solution of the Bellman
equation has the reservation-wage form: accept `w̃ᵢ` iff `w̃ᵢ ≥ w̄`. -/
theorem appx_iid_reservation (w : Fin n → ℝ) (μ : Fin n → ℝ) {β : ℝ} (hβ1 : β < 1)
    (v : Fin n → ℝ) :
    ∃ wb, ∀ i, β * ∑ j, μ j * v j ≤ w i / (1 - β) ↔ wb ≤ w i :=
  ⟨(1 - β) * (β * ∑ j, μ j * v j), fun i => by
    rw [le_div_iff₀ (sub_pos.2 hβ1), mul_comm]⟩

/-- The wages, the matrix and the values of the counterexample in `appx_counterexample`. -/
def appxW : Fin 3 → ℝ := ![1, 2, 10]

def appxP : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 1], ![0, 0, 1]]

def appxVex : Fin 3 → ℝ := ![10, 90, 100]

/-- Correction (LS, p. 201): positive serial correlation, even with stochastically monotone rows,
does not give a reservation wage. With `w̃ = (1, 2, 10)`, `β = 9/10` and rows `δ₁, δ₃, δ₃`:
`P` is stochastic with rows increasing in first-order stochastic dominance, `(1/2, 0, 1/2)` is
stationary with `Cov(w_t, w_{t+1}) = 81/4 > 0`, `v = (10, 90, 100)` solves the Bellman equation
(so is its unique solution), and the worker accepts `w̃₁`, rejects `w̃₂` and accepts `w̃₃`; so
no `w̄` makes "accept iff `w̃ᵢ ≥ w̄`" optimal. -/
theorem appx_counterexample :
    (∀ i j, 0 ≤ appxP i j) ∧ (∀ i, ∑ j, appxP i j = 1) ∧
      (∀ k : Fin 3, ∀ i i' : Fin 3, i ≤ i' →
        ∑ j ∈ univ.filter (k ≤ ·), appxP i j ≤ ∑ j ∈ univ.filter (k ≤ ·), appxP i' j) ∧
      StrictMono appxW ∧
      (∀ j, ∑ i, ![1 / 2, 0, 1 / 2] i * appxP i j = ![(1 : ℝ) / 2, 0, 1 / 2] j) ∧
      (∑ i, ![(1 : ℝ) / 2, 0, 1 / 2] i * appxW i * ∑ j, appxP i j * appxW j) -
          (∑ i, ![(1 : ℝ) / 2, 0, 1 / 2] i * appxW i) ^ 2 = 81 / 4 ∧
      appxT appxW appxP (9 / 10) appxVex = appxVex ∧
      (9 / 10 * ∑ j, appxP 0 j * appxVex j ≤ appxW 0 / (1 - 9 / 10)) ∧
      (appxW 1 / (1 - 9 / 10) < 9 / 10 * ∑ j, appxP 1 j * appxVex j) ∧
      (9 / 10 * ∑ j, appxP 2 j * appxVex j ≤ appxW 2 / (1 - 9 / 10)) ∧
      ¬ ∃ wb, ∀ i, (9 / 10 * ∑ j, appxP i j * appxVex j ≤ appxW i / (1 - 9 / 10) ↔
        wb ≤ appxW i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [appxP]
  · intro i
    fin_cases i <;> simp [appxP, Fin.sum_univ_three]
  · intro k i i' h
    fin_cases k <;> fin_cases i <;> fin_cases i' <;>
      simp_all [appxP, Finset.sum_filter, Fin.sum_univ_three, Fin.le_def]
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> norm_num [appxW]
  · intro j
    fin_cases j <;> simp [appxP, Fin.sum_univ_three]
  · simp [appxP, appxW, Fin.sum_univ_three]
    norm_num
  · funext i
    fin_cases i <;> simp [appxT, appxP, appxW, appxVex, Fin.sum_univ_three] <;> norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · simp [appxP, appxW, appxVex, Fin.sum_univ_three]
    norm_num
  · rintro ⟨wb, hwb⟩
    have h0 := (hwb 0).1 (by simp [appxP, appxW, appxVex, Fin.sum_univ_three]; norm_num)
    have h1 : ¬ wb ≤ appxW 1 := fun h => by
      have := (hwb 1).2 h
      simp [appxP, appxW, appxVex, Fin.sum_univ_three] at this
      norm_num at this
    exact h1 (h0.trans (by simp [appxW]))

/-- **(6.A.1)** (LS, p. 202): with `p = qᵗ ∈ [0, 1/2]`, the interior rows `(p, 1 − 2p, p)` and the
end rows `(1 − p, p)` of `P_t` are probability vectors. -/
theorem eq_6_A_1 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    (0 ≤ p ∧ 0 ≤ 1 - 2 * p ∧ p + (1 - 2 * p) + p = 1) ∧ (0 ≤ 1 - p ∧ (1 - p) + p = 1) := by
  refine ⟨⟨h0, by linarith, by ring⟩, ⟨by linarith, by ring⟩⟩

/-- **(6.A.2b)** (LS, p. 202): `x = max{w + β(1 − λ)x + βλQ, βQ + c}` iff
`x = max{(w + βλQ)/(1 − β(1 − λ)), βQ + c}`, for `0 ≤ β < 1` and `0 ≤ λ`. -/
theorem eq_6_A_2b {β lam w Q c x : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 ≤ lam) :
    x = max (w + β * (1 - lam) * x + β * lam * Q) (β * Q + c) ↔
      x = max ((w + β * lam * Q) / (1 - β * (1 - lam))) (β * Q + c) := by
  rw [← fire_scalar (by nlinarith)]
  constructor <;> intro h <;> refine h.trans ?_ <;> congr 1 <;> ring

/-- The conditional wage distribution `δ(i) = γ(i)/Σ_{h ≥ ρ} γ(h)` on the accepted wages
`i ≥ ρ`. -/
noncomputable def appxDelta (γ : Fin n → ℝ) (ρ : Fin n) (i : Fin n) : ℝ :=
  if ρ ≤ i then γ i / ∑ h ∈ univ.filter (ρ ≤ ·), γ h else 0

/-- LS, p. 203: `δ_k` is a probability vector supported on `i ≥ ρ(k)`. -/
theorem appx_delta {γ : Fin n → ℝ} (hγ : ∀ i, 0 ≤ γ i) {ρ : Fin n}
    (hpos : 0 < ∑ h ∈ univ.filter (ρ ≤ ·), γ h) :
    (∀ i, 0 ≤ appxDelta γ ρ i) ∧ ∑ i, appxDelta γ ρ i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold appxDelta
    split_ifs
    · exact div_nonneg (hγ i) hpos.le
    · exact le_rfl
  · have : ∑ i, appxDelta γ ρ i = ∑ i ∈ univ.filter (ρ ≤ ·), γ i /
        ∑ h ∈ univ.filter (ρ ≤ ·), γ h := by
      rw [Finset.sum_filter]
      rfl
    rw [this, ← Finset.sum_div, div_self hpos.ne']

/-- LS, p. 203: `γ_{k+1}(j) = Σᵢ P_k(i, j)δ_k(i)` is a probability vector when `P_k` is
stochastic and `δ_k` is a probability vector. -/
theorem appx_gamma {P : Fin n → Fin n → ℝ} (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    {δ : Fin n → ℝ} (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∑ i, δ i = 1) :
    (∀ j, 0 ≤ ∑ i, P i j * δ i) ∧ ∑ j, ∑ i, P i j * δ i = 1 := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hP0 i j) (hδ0 i), ?_⟩
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hP1, one_mul, hδ1]

/-- LS, p. 204: the probability of separating at tenure `j`,
`Q(j) = Σ_{h<ρ(j)} γ_j(h) = 1 − Σ_{h ≥ ρ(j)} γ_j(h)`. -/
theorem appx_separation {γ : Fin n → ℝ} (hγ1 : ∑ h, γ h = 1) (ρ : Fin n) :
    ∑ h ∈ univ.filter (· < ρ), γ h = 1 - ∑ h ∈ univ.filter (ρ ≤ ·), γ h := by
  rw [← hγ1, ← Finset.sum_filter_add_sum_filter_not univ (· < ρ)]
  have : univ.filter (fun h : Fin n => ¬ h < ρ) = univ.filter (ρ ≤ ·) := by
    ext h
    simp
  rw [this]
  ring

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.1–6.3 and 6.15: McCall's model with other offer laws (LS, pp. 204–207, 214)

In each of these exercises the worker, when she decides, holds a *best offer* `w` whose law `ψ`
is built from the single-offer law `φ`; the McCall machinery of `McCall.lean` applied to `ψ`
then gives the Bellman equation, its solution `v(w) = max{w/(1 − β), h*}` and the reservation
wage `w̄ = (1 − β)h*`.

* A comparison principle: if `∫(x − w)⁺ dψ₁ ≤ ∫(x − w)⁺ dψ₂` for every `w ≥ c`, then
  `w̄(ψ₁) ≤ w̄(ψ₂)` (`ex_wstar_le_of_posPart_le`).
* Exercise 6.1: with probability `q` no offer (an offer of `0`): `ψ = qδ₀ + (1 − q)F`. Bellman
  equation (`exercise_6_1`), reservation-wage equation
  `w̄ − c = β(1 − q)/(1 − β)∫(w′ − w̄)⁺ dF` (`exercise_6_1_reservation`), and `w̄` falls as `q`
  rises (`exercise_6_1_mono`).
* Exercise 6.2: two offers, `ψ₂` the law of `max(w₁, w₂)`. Bellman equation (`exercise_6_2_a`);
  the reservation wage is at least that with one offer (`exercise_6_2_b`), not strictly in
  general (`exercise_6_2_b_not_strict`).
* Exercise 6.3: `n` offers with probability `πₙ`: the best offer has c.d.f. `∑ πₙFⁿ`
  (`exercise_6_3_cdf`) and the Bellman equation (`exercise_6_3`).
* Exercise 6.15: one offer in odd periods, two in even periods. The pair of continuation values
  is the fixed point of a `β`-contraction on `ℝ²` (`ex615_contracting`); the policy is a pair of
  reservation wages, the one in odd periods (when next period brings two offers) at least the
  one in even periods (`exercise_6_15`).

Departure. Exercise 6.2(b) says the reservation wage is *higher* with two offers; it is only
weakly higher: with a degenerate offer distribution the two coincide.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (hstar wstar)

/-- Comparison of reservation wages (used in Exercises 6.1, 6.2, 6.20): if the option values
`∫(x − w)⁺` are ordered for every `w ≥ c`, so are the reservation wages. -/
theorem ex_wstar_le_of_posPart_le {ψ₁ ψ₂ : Measure ℝ} [IsProbabilityMeasure ψ₁]
    [IsProbabilityMeasure ψ₂] (hi₁ : Integrable id ψ₁) (hi₂ : Integrable id ψ₂) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : ∀ w, c ≤ w → ∫ x, max (x - w) 0 ∂ψ₁ ≤ ∫ x, max (x - w) 0 ∂ψ₂) :
    wstar ψ₁ hi₁ c hβ0 hβ1 ≤ wstar ψ₂ hi₂ c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e₁ := eq_6_3_3 hi₁ c hβ0 hβ1
  have e₂ := eq_6_3_3 hi₂ c hβ0 hβ1
  set w₁ := wstar ψ₁ hi₁ c hβ0 hβ1
  set w₂ := wstar ψ₂ hi₂ c hβ0 hβ1
  have hk : 0 ≤ β / (1 - β) := div_nonneg hβ0 hp.le
  have hc₁ : c ≤ w₁ := by
    have : 0 ≤ ∫ x, max (x - w₁) 0 ∂ψ₁ := integral_nonneg fun _ => le_max_right _ _
    nlinarith [mul_nonneg hk this]
  by_contra hlt
  have hlt' : w₂ < w₁ := not_le.1 hlt
  have h1 := h w₁ hc₁
  have h2 : ∫ x, max (x - w₁) 0 ∂ψ₂ ≤ ∫ x, max (x - w₂) 0 ∂ψ₂ :=
    integral_mono (mc_integrable_posPart hi₂ w₁) (mc_integrable_posPart hi₂ w₂)
      fun x => max_le_max (by linarith) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hk]

/-- `k ↦ ∫ max{g, k} dμ` is `1`-Lipschitz for a probability measure `μ`. -/
theorem ex_integral_max_lip {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : Integrable g μ) (k k' : ℝ) :
    |∫ x, max (g x) k ∂μ - ∫ x, max (g x) k' ∂μ| ≤ |k - k'| := by
  have hk : Integrable (fun x => max (g x) k) μ := hg.sup (integrable_const k)
  have hk' : Integrable (fun x => max (g x) k') μ := hg.sup (integrable_const k')
  rw [← integral_sub hk hk']
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ x, |max (g x) k - max (g x) k'| ∂μ ≤ ∫ _x, |k - k'| ∂μ :=
    integral_mono ((hk.sub hk').abs)
      (integrable_const _) fun x => by
        rw [max_comm (g x) k, max_comm (g x) k']
        exact abs_max_sub_max_le_abs _ _ _
  simpa using this

/-! ## Exercise 6.1 -/

/-- Exercise 6.1: the offer law `qδ₀ + (1 − q)F` (no offer, i.e. a zero offer, with
probability `q`). -/
noncomputable def ex61Law (φ : Measure ℝ) [IsProbabilityMeasure φ] {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • φ, ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.2 hq1)]
    simp⟩⟩

theorem ex61_integrable {φ : Measure ℝ} [IsProbabilityMeasure φ] {f : ℝ → ℝ}
    (hf : Integrable f φ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable f (ex61Law φ hq0 hq1 : Measure ℝ) := by
  change Integrable f (ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • φ)
  refine Integrable.add_measure (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    (hf.smul_measure ENNReal.ofReal_ne_top)
  exact integrable_dirac (by simp)

/-- Exercise 6.1: `∫ f d(qδ₀ + (1 − q)F) = q f(0) + (1 − q)∫ f dF`. -/
theorem ex61_integral {φ : Measure ℝ} [IsProbabilityMeasure φ] {f : ℝ → ℝ}
    (hf : Integrable f φ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ x, f x ∂(ex61Law φ hq0 hq1 : Measure ℝ) = q * f 0 + (1 - q) * ∫ x, f x ∂φ := by
  change ∫ x, f x ∂(ENNReal.ofReal q • Measure.dirac 0 + ENNReal.ofReal (1 - q) • φ) = _
  rw [integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp))
      ENNReal.ofReal_ne_top) (hf.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.2 hq1)]
  simp only [smul_eq_mul]

/-- LS, Exercise 6.1, p. 204: with `q` the probability of no offer, the Bellman equation is
`v(w) = max{w/(1 − β), c + β[q v(0) + (1 − q)∫ v dF]}`, solved by `v = max{w/(1 − β), h*}`. -/
theorem exercise_6_1 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    mcVal _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1 w = max (w / (1 - β))
      (c + β * (q * mcVal _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1 0 +
        (1 - q) * ∫ x, mcVal _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1 x ∂φ)) := by
  rw [eq_6_3_1 _ c hβ0 hβ1 w, ex61_integral (f := mcVal _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1)
    ((hi.div_const _).sup (integrable_const _))]

/-- LS, Exercise 6.1, p. 204: for `c ≥ 0` the reservation wage solves
`w̄ − c = β(1 − q)/(1 − β) ∫ (w′ − w̄)⁺ dF(w′)`; the zero offer is never accepted. -/
theorem exercise_6_1_reservation {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {c : ℝ} (hc : 0 ≤ c) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    wstar _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1 - c = β * (1 - q) / (1 - β) *
      ∫ x, max (x - wstar _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1) 0 ∂φ := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e := eq_6_3_3 (ex61_integrable hi hq0 hq1) c hβ0 hβ1
  set w := wstar _ (ex61_integrable hi hq0 hq1) c hβ0 hβ1
  rw [ex61_integral (mc_integrable_posPart hi w)] at e
  have hcw : c ≤ w := by
    have : 0 ≤ q * max (0 - w) 0 + (1 - q) * ∫ x, max (x - w) 0 ∂φ :=
      add_nonneg (mul_nonneg hq0 (le_max_right _ _))
        (mul_nonneg (sub_nonneg.2 hq1) (integral_nonneg fun _ => le_max_right _ _))
    nlinarith [mul_nonneg (div_nonneg hβ0 hp.le) this]
  have h0 : max (0 - w) 0 = 0 := max_eq_right (by linarith)
  rw [h0, mul_zero, zero_add] at e
  rw [e]
  field_simp

/-- LS, Exercise 6.1, p. 204: for `c ≥ 0` the reservation wage is nonincreasing in the
probability `q` of no offer. -/
theorem exercise_6_1_mono {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {q₁ q₂ : ℝ} (hq₁0 : 0 ≤ q₁) (hq₂1 : q₂ ≤ 1) (hq : q₁ ≤ q₂) {c : ℝ} (hc : 0 ≤ c) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    wstar _ (ex61_integrable hi (hq₁0.trans hq) hq₂1) c hβ0 hβ1 ≤
      wstar _ (ex61_integrable hi hq₁0 (hq.trans hq₂1)) c hβ0 hβ1 := by
  refine ex_wstar_le_of_posPart_le _ _ c hβ0 hβ1 fun w hw => ?_
  rw [ex61_integral (mc_integrable_posPart hi w), ex61_integral (mc_integrable_posPart hi w)]
  have h0 : max (0 - w) 0 = 0 := max_eq_right (by linarith)
  rw [h0]
  have : 0 ≤ ∫ x, max (x - w) 0 ∂φ := integral_nonneg fun _ => le_max_right _ _
  nlinarith

/-! ## Exercise 6.2 -/

theorem ex62_measurable : Measurable fun p : ℝ × ℝ => max p.1 p.2 :=
  measurable_fst.max measurable_snd

/-- Exercise 6.2: the law of the better of two independent offers. -/
noncomputable def ex62Law (φ : Measure ℝ) [IsProbabilityMeasure φ] : ProbabilityMeasure ℝ :=
  ⟨(φ.prod φ).map fun p => max p.1 p.2, inferInstance⟩

theorem ex62_integral {φ : Measure ℝ} [IsProbabilityMeasure φ] {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (ex62Law φ : Measure ℝ)) :
    ∫ x, f x ∂(ex62Law φ : Measure ℝ) = ∫ p, f (max p.1 p.2) ∂(φ.prod φ) :=
  integral_map ex62_measurable.aemeasurable hf

theorem ex62_integrable {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) :
    Integrable id (ex62Law φ : Measure ℝ) := by
  refine (integrable_map_measure aestronglyMeasurable_id ex62_measurable.aemeasurable).2 ?_
  exact (hi.comp_fst φ).sup (hi.comp_snd φ)

/-- The better of two offers dominates one offer: `∫ g dF ≤ ∫ g dψ₂` for nondecreasing `g`. -/
theorem ex62_integral_mono {φ : Measure ℝ} [IsProbabilityMeasure φ] {g : ℝ → ℝ}
    (hg : Monotone g) (hgi : Integrable g φ) (hgi₂ : Integrable g (ex62Law φ : Measure ℝ)) :
    ∫ x, g x ∂φ ≤ ∫ x, g x ∂(ex62Law φ : Measure ℝ) := by
  rw [ex62_integral hgi₂.aestronglyMeasurable]
  have h1 : ∫ p, g p.1 ∂(φ.prod φ) = ∫ x, g x ∂φ := by
    rw [integral_fun_fst]
    simp
  rw [← h1]
  exact integral_mono (hgi.comp_fst φ)
    ((integrable_map_measure hgi₂.aestronglyMeasurable ex62_measurable.aemeasurable).1 hgi₂)
    fun p => hg (le_max_left _ _)

/-- LS, Exercise 6.2(a), p. 206: with two offers a period the Bellman equation is
`v(w) = max{w/(1 − β), c + β∫∫ v(max(w₁, w₂)) dF dF}`, solved by `v = max{w/(1 − β), h*}`. -/
theorem exercise_6_2_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    mcVal _ (ex62_integrable hi) c hβ0 hβ1 w = max (w / (1 - β))
      (c + β * ∫ p, mcVal _ (ex62_integrable hi) c hβ0 hβ1 (max p.1 p.2) ∂(φ.prod φ)) := by
  rw [eq_6_3_1 _ c hβ0 hβ1 w, ex62_integral]
  exact (((ex62_integrable hi).div_const _).sup (integrable_const _)).aestronglyMeasurable

/-- LS, Exercise 6.2(b), p. 207: the reservation wage with two offers a period is at least the
reservation wage with one offer. -/
theorem exercise_6_2_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    wstar φ hi c hβ0 hβ1 ≤ wstar _ (ex62_integrable hi) c hβ0 hβ1 :=
  ex_wstar_le_of_posPart_le _ _ c hβ0 hβ1 fun w _ =>
    ex62_integral_mono (fun _ _ h => max_le_max (by linarith) le_rfl)
      (mc_integrable_posPart hi w) (mc_integrable_posPart (ex62_integrable hi) w)

/-- Correction to LS, Exercise 6.2(b), p. 207: the reservation wage need not be strictly higher;
for a degenerate offer at `1` the best of two offers is the same offer. -/
theorem exercise_6_2_b_not_strict (hi : Integrable id (Measure.dirac (1 : ℝ))) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    wstar (Measure.dirac (1 : ℝ)) hi c hβ0 hβ1 =
      wstar _ (ex62_integrable hi) c hβ0 hβ1 := by
  have hψ : (ex62Law (Measure.dirac (1 : ℝ)) : Measure ℝ) = Measure.dirac 1 := by
    change ((Measure.dirac (1 : ℝ)).prod (Measure.dirac 1)).map _ = _
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' ex62_measurable]
    simp
  refine (mc_eq_6_3_3_iff (ex62_integrable hi) c hβ0 hβ1 _).1 ?_
  rw [hψ]
  exact eq_6_3_3 hi c hβ0 hβ1

/-! ## Exercise 6.3 -/

/-- Exercise 6.3: the law of the best offer when `n + 1` offers arrive with probability
`π (n + 1)`, `n < N`. -/
noncomputable def ex63Law (φ : Measure ℝ) [IsProbabilityMeasure φ] (N : ℕ) (π' : ℕ → ℝ) :
    Measure ℝ :=
  ∑ n ∈ Finset.range N, ENNReal.ofReal (π' (n + 1)) •
    (Measure.pi fun _ : Fin (n + 1) => φ).map (maxDraw (Nat.succ_pos n))

theorem ex63_apply (φ : Measure ℝ) [IsProbabilityMeasure φ] (N : ℕ) (π' : ℕ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ex63Law φ N π' s = ∑ n ∈ Finset.range N, ENNReal.ofReal (π' (n + 1)) *
      (Measure.pi fun _ : Fin (n + 1) => φ) (maxDraw (Nat.succ_pos n) ⁻¹' s) := by
  rw [ex63Law, Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_maxDraw _) hs, smul_eq_mul]

/-- LS, Exercise 6.3, p. 207: the best offer is a probability law with c.d.f.
`Prob{best ≤ t} = ∑ₙ πₙ F(t)ⁿ`. -/
theorem exercise_6_3_cdf (φ : Measure ℝ) [IsProbabilityMeasure φ] (N : ℕ) {π' : ℕ → ℝ}
    (hπ0 : ∀ n, 0 ≤ π' n) (hπ1 : ∑ n ∈ Finset.range N, π' (n + 1) = 1) :
    IsProbabilityMeasure (ex63Law φ N π') ∧ ∀ t,
      (ex63Law φ N π').real (Iic t) = ∑ n ∈ Finset.range N, π' (n + 1) * lsCdf φ t ^ (n + 1) := by
  refine ⟨⟨?_⟩, fun t => ?_⟩
  · rw [ex63_apply φ N π' MeasurableSet.univ]
    simp only [preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hπ0 _, hπ1, ENNReal.ofReal_one]
  · rw [measureReal_def, ex63_apply φ N π' measurableSet_Iic, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ0 _), ← nrv_maxDraw_cdf φ (Nat.succ_pos n),
        measureReal_def]
      rfl
    · exact fun n _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem ex63_integral (φ : Measure ℝ) [IsProbabilityMeasure φ] (N : ℕ) {π' : ℕ → ℝ}
    (hπ0 : ∀ n, 0 ≤ π' n) {f : ℝ → ℝ} (hf : Integrable f (ex63Law φ N π'))
    (hfm : Measurable f) :
    ∫ x, f x ∂(ex63Law φ N π') = ∑ n ∈ Finset.range N, π' (n + 1) *
      ∫ x, f (maxDraw (Nat.succ_pos n) x) ∂(Measure.pi fun _ => φ) := by
  rw [ex63Law] at hf ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hf)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hπ0 _), smul_eq_mul,
    integral_map (measurable_maxDraw _).aemeasurable hfm.aestronglyMeasurable]

/-- LS, Exercise 6.3, p. 207: with a random number of offers the Bellman equation is
`v(w) = max{w/(1 − β), c + β ∑ₙ πₙ ∫ v(max(w₁, …, wₙ)) dFⁿ}`, solved by
`v = max{w/(1 − β), h*}` for the law of the best offer. -/
theorem exercise_6_3 (φ : Measure ℝ) [IsProbabilityMeasure φ] (N : ℕ) {π' : ℕ → ℝ}
    (hπ0 : ∀ n, 0 ≤ π' n) [IsProbabilityMeasure (ex63Law φ N π')]
    (hi : Integrable id (ex63Law φ N π')) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (w : ℝ) :
    mcVal _ hi c hβ0 hβ1 w = max (w / (1 - β)) (c + β * ∑ n ∈ Finset.range N, π' (n + 1) *
      ∫ x, mcVal _ hi c hβ0 hβ1 (maxDraw (Nat.succ_pos n) x) ∂(Measure.pi fun _ => φ)) := by
  rw [eq_6_3_1 hi c hβ0 hβ1 w, ex63_integral φ N hπ0 (f := mcVal _ hi c hβ0 hβ1)
    ((hi.div_const _).sup (integrable_const _))
    ((continuous_id.div_const _).max continuous_const).measurable]

/-! ## Exercise 6.15 -/

/-- Exercise 6.15: the map of continuation values `(Q_odd, Q_even)`, each the value of an
unemployed worker just before the period's draw(s):
`Q_odd = ∫ max{w/(1 − β), c + βQ_even} dF`, `Q_even = ∫ max{w/(1 − β), c + βQ_odd} dF₂`. -/
noncomputable def ex615S (φ : Measure ℝ) [IsProbabilityMeasure φ] (c β : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  (∫ x, max (x / (1 - β)) (c + β * p.2) ∂φ,
    ∫ x, max (x / (1 - β)) (c + β * p.1) ∂(ex62Law φ : Measure ℝ))

/-- LS, Exercise 6.15(a), p. 214: the seasonal Bellman map is a `β`-contraction on `ℝ²`. -/
theorem ex615_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex615S φ c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  have h1 := ex_integral_max_lip (hi.div_const (1 - β)) (c + β * p.2) (c + β * p'.2)
  have h2 := ex_integral_max_lip ((ex62_integrable hi).div_const (1 - β)) (c + β * p.1)
    (c + β * p'.1)
  have e : ∀ a b : ℝ, |c + β * a - (c + β * b)| = β * |a - b| := fun a b => by
    rw [show c + β * a - (c + β * b) = β * (a - b) by ring, abs_mul, abs_of_nonneg hβ0]
  rw [e] at h1 h2
  simp only [Prod.dist_eq, Real.dist_eq, ex615S]
  refine max_le (h1.trans ?_) (h2.trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0

/-- LS, Exercise 6.15, p. 214: the seasonal fixed point `(Q_odd, Q_even)` exists and is unique
(`ex615_contracting`), and the optimal policy is a pair of reservation wages: in odd periods
accept iff `w ≥ w̄_odd = (1 − β)(c + βQ_even)`, in even periods iff
`w ≥ w̄_even = (1 − β)(c + βQ_odd)`. Since next period's two offers are worth more,
`Q_odd ≤ Q_even` and `w̄_even ≤ w̄_odd`. -/
theorem exercise_6_15 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let Q := ContractingWith.fixedPoint _ (ex615_contracting hi c hβ0 hβ1)
    ex615S φ c β Q = Q ∧
      (∀ w, c + β * Q.2 ≤ w / (1 - β) ↔ (1 - β) * (c + β * Q.2) ≤ w) ∧
      (∀ w, c + β * Q.1 ≤ w / (1 - β) ↔ (1 - β) * (c + β * Q.1) ≤ w) ∧
      Q.1 ≤ Q.2 ∧ (1 - β) * (c + β * Q.1) ≤ (1 - β) * (c + β * Q.2) := by
  intro Q
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hfix : ex615S φ c β Q = Q :=
    ContractingWith.fixedPoint_isFixedPt (ex615_contracting hi c hβ0 hβ1)
  have hQ12 : Q.1 ≤ Q.2 := by
    by_contra hlt
    have hlt' : Q.2 < Q.1 := not_le.1 hlt
    have e1 : Q.1 = ∫ x, max (x / (1 - β)) (c + β * Q.2) ∂φ := by
      conv_lhs => rw [← hfix]
      rfl
    have e2 : Q.2 = ∫ x, max (x / (1 - β)) (c + β * Q.1) ∂(ex62Law φ : Measure ℝ) := by
      conv_lhs => rw [← hfix]
      rfl
    have i1 : ∫ x, max (x / (1 - β)) (c + β * Q.2) ∂φ ≤
        ∫ x, max (x / (1 - β)) (c + β * Q.1) ∂φ :=
      integral_mono ((hi.div_const _).sup (integrable_const _))
        ((hi.div_const _).sup (integrable_const _)) fun x =>
          max_le_max le_rfl (by nlinarith)
    have i2 := ex62_integral_mono (g := fun x => max (x / (1 - β)) (c + β * Q.1))
      (fun a b h => max_le_max (div_le_div_of_nonneg_right h hp.le) le_rfl)
      ((hi.div_const _).sup (integrable_const _))
      (((ex62_integrable hi).div_const _).sup (integrable_const _))
    linarith
  refine ⟨hfix, fun w => ?_, fun w => ?_, hQ12, ?_⟩
  · rw [le_div_iff₀ hp, mul_comm]
  · rw [le_div_iff₀ hp, mul_comm]
  · exact mul_le_mul_of_nonneg_left (by nlinarith) hp.le

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.4–6.7: Markov offers, choosing the number of offers, the Mortensen externality,
and variable labor supply (LS, pp. 207–209)

* Exercise 6.4: the number of offers follows a Markov chain `P` on `N` states and the best of
  `n` offers has law `ψₙ`. The continuation values `Q(n)` are the fixed point of a
  `β`-contraction on `ℝᴺ` (`ex64_contracting`); `v(w, n) = max{w/(1 − β), Q(n)}` solves the
  Bellman equation (`exercise_6_4_a`), and the policy is a reservation wage
  `w̄(n) = (1 − β)Q(n)` depending on the current number of offers (`exercise_6_4_b`).
* Exercise 6.5: choosing `n` at cost `k(n)` from a finite menu. The value
  `Q = maxₙ{−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}` is the fixed point of a `β`-contraction
  (`ex65_contracting`); an optimal `n` exists and offers are accepted iff
  `w ≥ (1 − β)(c + βQ)`, whatever `n` was chosen (`exercise_6_5`).
* Exercise 6.6: with `B(s)` the expected value of a match given total search resources
  `s = c₁ + c₂`, the Nash first-order condition is `B′(s) = 1` (`exercise_6_6_a`), the planner's
  is `B′(s) = λ` (`exercise_6_6_b`); with `B′` strictly decreasing the Nash equilibrium devotes
  strictly fewer resources to search (`exercise_6_6_c`).
* Exercise 6.7: once employed at `w`, the worker faces the same static problem
  `U(w) = max_{l ∈ [0, 1]} u(w(1 − l), l)` every period: a constant plan at a static maximiser is
  optimal, with value `U(w)/(1 − β)`, and when the maximiser is unique every optimal plan works the
  same hours each period (`exercise_6_7_hours`); `U` is nondecreasing, so the acceptance set is
  an upper set: the reservation-wage property (`exercise_6_7_reservation`).

Departures. In Exercise 6.6 the book asks to "argue"; the argument is made precise for the
reduced problem in which `B` collects the continuation values (the dynamic Bellman equations of
parts a and b reduce to it once the values are fixed), assuming `B` differentiable and strictly
concave, which the book leaves implicit. In Exercise 6.5 the menu of `n` is finite.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology

/-! ## Exercise 6.4 -/

/-- Exercise 6.4: `T(Q)(n) = c + β ∑ₘ Pₙₘ ∫ max{w/(1 − β), Q(m)} dψₘ`. -/
noncomputable def ex64T {N : ℕ} (ψ : Fin N → Measure ℝ) (P : Fin N → Fin N → ℝ) (c β : ℝ)
    (Q : Fin N → ℝ) (n : Fin N) : ℝ :=
  c + β * ∑ m, P n m * ∫ x, max (x / (1 - β)) (Q m) ∂(ψ m)

/-- LS, Exercise 6.4(a), p. 207: for a stochastic matrix `P` the Bellman map is a
`β`-contraction. -/
theorem ex64_contracting {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex64T ψ P c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun n => ?_
  rw [Real.dist_eq, ex64T, ex64T, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
    abs_of_nonneg hβ0, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m, |P n m * ∫ x, max (x / (1 - β)) (Q m) ∂(ψ m) -
        P n m * ∫ x, max (x / (1 - β)) (Q' m) ∂(ψ m)|
      ≤ ∑ m, P n m * dist Q Q' := Finset.sum_le_sum fun m _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hP0 n m)]
        refine mul_le_mul_of_nonneg_left ?_ (hP0 n m)
        refine (ex_integral_max_lip ((hi m).div_const _) _ _).trans ?_
        rw [← Real.dist_eq]
        exact dist_le_pi_dist Q Q' m
    _ = dist Q Q' := by rw [← Finset.sum_mul, hP1, one_mul]

/-- Exercise 6.4: the continuation values `Q(n)`. -/
noncomputable def ex64Q {N : ℕ} (ψ : Fin N → Measure ℝ) [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : Fin N → ℝ :=
  ContractingWith.fixedPoint _ (ex64_contracting hi hP0 hP1 c hβ0 hβ1)

/-- LS, Exercise 6.4(a), p. 207: `v(w, n) = max{w/(1 − β), Q(n)}` solves the Bellman equation
`v(w, n) = max{w/(1 − β), c + β ∑ₘ Pₙₘ ∫ v(w′, m) dψₘ(w′)}`. -/
theorem exercise_6_4_a {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ)
    (n : Fin N) :
    let v := fun (w : ℝ) (m : Fin N) => max (w / (1 - β)) (ex64Q ψ hi hP0 hP1 c hβ0 hβ1 m)
    v w n = max (w / (1 - β)) (c + β * ∑ m, P n m * ∫ x, v x m ∂(ψ m)) := by
  intro v
  have h := ContractingWith.fixedPoint_isFixedPt (ex64_contracting hi hP0 hP1 c hβ0 hβ1)
  have hn : ex64T ψ P c β (ex64Q ψ hi hP0 hP1 c hβ0 hβ1) n = ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n :=
    congrFun h n
  change max _ _ = max _ _
  rw [← hn]
  rfl

/-- LS, Exercise 6.4(b), p. 207: the optimal policy is a reservation wage
`w̄(n) = (1 − β)Q(n)` that depends on the number of offers received this period. -/
theorem exercise_6_4_b {N : ℕ} {ψ : Fin N → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) {P : Fin N → Fin N → ℝ} (hP0 : ∀ n m, 0 ≤ P n m)
    (hP1 : ∀ n, ∑ m, P n m = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ)
    (n : Fin N) :
    (c + β * ∑ m, P n m * ∫ x, max (x / (1 - β)) (ex64Q ψ hi hP0 hP1 c hβ0 hβ1 m) ∂(ψ m) ≤
        w / (1 - β) ↔ (1 - β) * ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n ≤ w) := by
  have h := ContractingWith.fixedPoint_isFixedPt (ex64_contracting hi hP0 hP1 c hβ0 hβ1)
  have hn : ex64T ψ P c β (ex64Q ψ hi hP0 hP1 c hβ0 hβ1) n = ex64Q ψ hi hP0 hP1 c hβ0 hβ1 n :=
    congrFun h n
  rw [ex64T] at hn
  rw [hn, le_div_iff₀ (sub_pos.2 hβ1), mul_comm]

/-! ## Exercise 6.5 -/

/-- Exercise 6.5: `T(Q) = maxₙ {−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}` over a finite menu. -/
noncomputable def ex65T {M : ℕ} (ψ : Fin (M + 1) → Measure ℝ) (k : Fin (M + 1) → ℝ)
    (c β Q : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n => -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)

/-- LS, Exercise 6.5, p. 208: the Bellman map for choosing the number of offers is a
`β`-contraction. -/
theorem ex65_contracting {M : ℕ} {ψ : Fin (M + 1) → Measure ℝ}
    [∀ m, IsProbabilityMeasure (ψ m)] (hi : ∀ m, Integrable id (ψ m)) (k : Fin (M + 1) → ℝ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex65T ψ k c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  have hb : ∀ n (a b : ℝ), -k n + ∫ x, max (x / (1 - β)) (c + β * a) ∂(ψ n) ≤
      -k n + ∫ x, max (x / (1 - β)) (c + β * b) ∂(ψ n) + β * |a - b| := fun n a b => by
    have h := ex_integral_max_lip (g := fun x => x / (1 - β)) ((hi n).div_const (1 - β))
      (c + β * a) (c + β * b)
    rw [show c + β * a - (c + β * b) = β * (a - b) by ring, abs_mul, abs_of_nonneg hβ0] at h
    linarith [le_abs_self (∫ x, max (x / (1 - β)) (c + β * a) ∂(ψ n) -
      ∫ x, max (x / (1 - β)) (c + β * b) ∂(ψ n))]
  have h1 : ex65T ψ k c β Q ≤ ex65T ψ k c β Q' + β * |Q - Q'| :=
    Finset.sup'_le _ _ fun n _ => (hb n Q Q').trans
      (add_le_add (Finset.le_sup' (fun n => -k n +
        ∫ x, max (x / (1 - β)) (c + β * Q') ∂(ψ n)) (Finset.mem_univ n)) le_rfl)
  have h2 : ex65T ψ k c β Q' ≤ ex65T ψ k c β Q + β * |Q - Q'| := by
    rw [abs_sub_comm]
    exact Finset.sup'_le _ _ fun n _ => (hb n Q' Q).trans
      (add_le_add (Finset.le_sup' (fun n => -k n +
        ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)) (Finset.mem_univ n)) le_rfl)
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- LS, Exercise 6.5, p. 208: the value `Q` of an unemployed worker who has not yet chosen the
number of offers is the unique solution of
`Q = maxₙ {−k(n) + ∫ max{w/(1 − β), c + βQ} dψₙ}`; some `n` attains the maximum, and offers are
accepted iff `w ≥ (1 − β)(c + βQ)`, whatever `n` was chosen. -/
theorem exercise_6_5 {M : ℕ} {ψ : Fin (M + 1) → Measure ℝ} [∀ m, IsProbabilityMeasure (ψ m)]
    (hi : ∀ m, Integrable id (ψ m)) (k : Fin (M + 1) → ℝ) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    let Q := ContractingWith.fixedPoint _ (ex65_contracting hi k c hβ0 hβ1)
    ex65T ψ k c β Q = Q ∧ (∀ Q', ex65T ψ k c β Q' = Q' → Q' = Q) ∧
      (∃ n, Q = -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)) ∧
        ∀ w, c + β * Q ≤ w / (1 - β) ↔ (1 - β) * (c + β * Q) ≤ w := by
  intro Q
  have hfix : ex65T ψ k c β Q = Q :=
    ContractingWith.fixedPoint_isFixedPt (ex65_contracting hi k c hβ0 hβ1)
  refine ⟨hfix, fun Q' h => ContractingWith.fixedPoint_unique _ h, ?_, fun w => ?_⟩
  · obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (M + 1)))
      fun n => -k n + ∫ x, max (x / (1 - β)) (c + β * Q) ∂(ψ n)
    exact ⟨n, hfix.symm.trans hn⟩
  · rw [le_div_iff₀ (sub_pos.2 hβ1), mul_comm]

/-! ## Exercise 6.6 -/

/-- LS, Exercise 6.6(a), p. 208: in the Nash equilibrium party 1 maximises
`−c₁ + B(c₁ + c₂)` taking `c₂` as given; at an interior optimum `B′(c₁ + c₂) = 1`. -/
theorem exercise_6_6_a {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) {c₁ c₂ : ℝ}
    (hmax : IsLocalMax (fun c => -c + B (c + c₂)) c₁) : B' (c₁ + c₂) = 1 := by
  have hd : HasDerivAt (fun c => -c + B (c + c₂)) (-1 + B' (c₁ + c₂)) c₁ :=
    (hasDerivAt_neg c₁).add (HasDerivAt.comp_add_const c₁ c₂ (hB (c₁ + c₂)))
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.6(b), p. 208: the planner maximises
`λ(−c₁ + B(c₁ + c₂)) + (1 − λ)(−c₂ + B(c₁ + c₂))`; at an interior optimum in `c₁`,
`B′(c₁ + c₂) = λ`. -/
theorem exercise_6_6_b {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) {lam c₁ c₂ : ℝ}
    (hmax : IsLocalMax (fun c => lam * (-c + B (c + c₂)) + (1 - lam) * (-c₂ + B (c + c₂))) c₁) :
    B' (c₁ + c₂) = lam := by
  have hB1 : HasDerivAt (fun c => B (c + c₂)) (B' (c₁ + c₂)) c₁ := by
    exact HasDerivAt.comp_add_const c₁ c₂ (hB (c₁ + c₂))
  have hd : HasDerivAt (fun c => lam * (-c + B (c + c₂)) + (1 - lam) * (-c₂ + B (c + c₂)))
      (lam * (-1 + B' (c₁ + c₂)) + (1 - lam) * (0 + B' (c₁ + c₂))) c₁ :=
    (((hasDerivAt_neg c₁).add hB1).const_mul lam).add
      (((hasDerivAt_const c₁ (-c₂)).add hB1).const_mul (1 - lam))
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.6(c), p. 209: with `B′` strictly decreasing (strictly concave match value) and
`λ < 1`, total search in the Nash equilibrium is strictly below the planner's: each party
ignores the benefit its search confers on the other. -/
theorem exercise_6_6_c {B B' : ℝ → ℝ} (hB : ∀ s, HasDerivAt B (B' s) s) (hB' : StrictAnti B')
    {lam : ℝ} (hlam : lam < 1) {c₁ c₂ d₁ d₂ : ℝ}
    (hnash : IsLocalMax (fun c => -c + B (c + c₂)) c₁)
    (hplan : IsLocalMax (fun c => lam * (-c + B (c + d₂)) + (1 - lam) * (-d₂ + B (c + d₂))) d₁) :
    c₁ + c₂ < d₁ + d₂ := by
  have h1 := exercise_6_6_a hB hnash
  have h2 := exercise_6_6_b hB hplan
  by_contra hle
  have := hB'.antitone (not_lt.1 hle)
  linarith

/-! ## Exercise 6.7 -/

/-- Exercise 6.7: the static value of a job at wage `w`,
`U(w) = sup_{l ∈ [0, 1]} u(w(1 − l), l)`. -/
noncomputable def ex67U (u : ℝ → ℝ → ℝ) (w : ℝ) : ℝ :=
  sSup ((fun l => u (w * (1 - l)) l) '' Icc 0 1)

theorem ex67_bdd {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2) (w : ℝ) :
    BddAbove ((fun l => u (w * (1 - l)) l) '' Icc 0 1) :=
  (isCompact_Icc.image (hu.comp ((continuous_const.mul (continuous_const.sub continuous_id)).prodMk
    continuous_id))).bddAbove

/-- LS, Exercise 6.7, p. 209: hours are the same in every period. If `l⋆` maximises the static
payoff `u(w(1 − l), l)` on `[0, 1]`, then every leisure plan `(lₜ)` yields at most
`∑ βᵗ u(w(1 − l⋆), l⋆) = U(w)/(1 − β)`, the value of the constant plan; if `l⋆` is the unique
maximiser, every plan attaining this value has `lₜ = l⋆` for all `t`. -/
theorem exercise_6_7_hours {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (w : ℝ) {ls : ℝ} (hls : ls ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ l ∈ Icc (0 : ℝ) 1, u (w * (1 - l)) l ≤ u (w * (1 - ls)) ls)
    (l : ℕ → ℝ) (hl : ∀ t, l t ∈ Icc (0 : ℝ) 1) :
    (∑' t, β ^ t * u (w * (1 - l t)) (l t) ≤ ∑' t, β ^ t * u (w * (1 - ls)) ls) ∧
      ∑' t, β ^ t * u (w * (1 - ls)) ls = ex67U u w / (1 - β) ∧
      ((∀ l' ∈ Icc (0 : ℝ) 1, u (w * (1 - l')) l' = u (w * (1 - ls)) ls → l' = ls) →
        ∑' t, β ^ t * u (w * (1 - l t)) (l t) = ∑' t, β ^ t * u (w * (1 - ls)) ls →
          ∀ t, l t = ls) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  obtain ⟨K, hK⟩ := (isCompact_Icc.image (hu.comp ((continuous_const.mul
    (continuous_const.sub continuous_id)).prodMk continuous_id))).isBounded.exists_norm_le
  have hbd : ∀ t, ‖β ^ t * u (w * (1 - l t)) (l t)‖ ≤ K * β ^ t := fun t => by
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hβ0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _ ⟨l t, hl t, rfl⟩) (pow_nonneg hβ0.le t)
  have hgeo : Summable fun t : ℕ => K * β ^ t :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_left K
  have hs₁ : Summable fun t => β ^ t * u (w * (1 - l t)) (l t) :=
    Summable.of_norm_bounded hgeo hbd
  have hs₂ : Summable fun t : ℕ => β ^ t * u (w * (1 - ls)) ls :=
    (summable_geometric_of_lt_one hβ0.le hβ1).mul_right _
  have hterm : ∀ t, β ^ t * u (w * (1 - l t)) (l t) ≤ β ^ t * u (w * (1 - ls)) ls := fun t =>
    mul_le_mul_of_nonneg_left (hmax _ (hl t)) (pow_nonneg hβ0.le t)
  refine ⟨hs₁.tsum_le_tsum hterm hs₂, ?_, fun huniq heq t => ?_⟩
  · have hU : ex67U u w = u (w * (1 - ls)) ls :=
      le_antisymm (csSup_le ⟨_, ls, hls, rfl⟩ fun y ⟨l', hl', hy⟩ => hy ▸ hmax l' hl')
        (le_csSup (ex67_bdd hu w) ⟨ls, hls, rfl⟩)
    rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0.le hβ1, hU, div_eq_inv_mul]
  · by_contra hne
    have hlt : u (w * (1 - l t)) (l t) < u (w * (1 - ls)) ls :=
      lt_of_le_of_ne (hmax _ (hl t)) fun h => hne (huniq _ (hl t) h)
    have := hs₁.tsum_lt_tsum hterm (mul_lt_mul_of_pos_left hlt (pow_pos hβ0 t)) hs₂
    linarith

/-- LS, Exercise 6.7, p. 209: the reservation-wage property. If `u` is nondecreasing in income,
`U` is nondecreasing, so a worker who accepts `w` (value `U(w)/(1 − β)` at least the
value `Q` of continuing to search) accepts every `w′ ≥ w`. -/
theorem exercise_6_7_reservation {u : ℝ → ℝ → ℝ} (hu : Continuous fun p : ℝ × ℝ => u p.1 p.2)
    (humono : ∀ l, Monotone fun y => u y l) {β : ℝ} (hβ1 : β < 1) {Q w w' : ℝ}
    (hww : w ≤ w') (hacc : Q ≤ ex67U u w / (1 - β)) : Q ≤ ex67U u w' / (1 - β) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hU : ex67U u w ≤ ex67U u w' :=
    csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun y ⟨l, hl, hy⟩ => by
      rw [← hy]
      refine (humono l (mul_le_mul_of_nonneg_right hww (sub_nonneg.2 hl.2))).trans ?_
      exact le_csSup (ex67_bdd hu w') ⟨l, hl, rfl⟩
  exact hacc.trans (div_le_div_of_nonneg_right hU hp.le)

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.8–6.10, 6.12 and 6.23: wage growth, finite horizons, financial income and a
career ladder (LS, pp. 209–212, 219)

* Linear acceptance values. When accepting `w` is worth `a·w` (`a > 0`), the problem is McCall's
  for the offer law of `a(1 − β)w` (`exScale`): `v(w) = max{a w, h}` solves
  `v(w) = max{a w, c + β∫v dF}` (`ex_lin_bellman`), and the reservation wage `w̄ₐ` is the unique
  root of `(1 − β)w − c/a = β∫(x − w)⁺ dF` (`ex_lin_reservation_iff`). For `c > 0` it is
  strictly decreasing in `a` (`ex_lin_antitone`); for `c = 0` it does not depend on `a`
  (`ex_lin_const`).
* Exercise 6.8: wage growth `φ` makes accepting `w` worth `w/(1 − βφ)` (`exercise_6_8_accept`);
  the Bellman equation (`exercise_6_8`); a higher growth rate gives a strictly smaller reservation
  wage when `c > 0` (`exercise_6_8_mono`).
* Exercise 6.23: with promotions `w ↦ γw` at rate `α`, the employed value is `κw`,
  `κ = 1/(1 − β(1 − α) − βαγ)` (`exercise_6_23_a`), the only solution of linear growth
  (`exercise_6_23_a_unique`); the unemployed worker's Bellman equation and reservation wage
  (`exercise_6_23_b`, `exercise_6_23_c`).
* Exercise 6.9: two periods: reservation wages `w̄₂ = c` and
  `w̄₁ = (c + β∫max{w, c} dF)/(1 + β) ≥ w̄₂` (`exercise_6_9`).
* Exercise 6.10: `T + 1` periods; with `k` periods to go after the current one the value of
  rejecting is `R₀ = c`, `R_{k+1} = c + β∫max{aₖw, Rₖ} dF`, `aₖ = ∑_{j ≤ k} βʲ`, and
  `w̄ₖ = Rₖ/aₖ` (`ex610R`). Under a mean-preserving spread (book's (i) and (iii)) the spread
  distribution gives a weakly higher reservation wage at every date (`exercise_6_10_b`); with
  `c = 0` the two coincide at `T` and `T − 1` (`exercise_6_10_a`); with `c > 0` they can differ
  at `T − 1` (`exercise_6_10_c`).
* Exercise 6.12: with financial income `ε` the continuation value is the fixed point of a
  `β`-contraction (`ex612_contracting`), and the policy is a reservation wage
  `w̄(ε) = (1 − β)(c + (1 − φ)ε + βQ) − βφEε`, strictly increasing in `ε` (`exercise_6_12`).

Departures. Exercise 6.8's "smaller reservation wage" needs `c > 0`: with `c = 0` the reservation
wage does not depend on the growth rate (`ex_lin_const`). Exercise 6.10(b)'s "higher" is weak
(degenerate case: offers above all reservation wages), and 6.10(c)'s "no longer holds" is shown
by an explicit mean-preserving spread with a strictly higher reservation wage at `T − 1`.
Exercise 6.9's "decreases" is weak (it is an equality when offers never exceed `c`).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (hstar wstar)

/-! ## Linear acceptance values -/

/-- The law of `s·w` when `w ∼ φ`. -/
noncomputable abbrev exScale (φ : Measure ℝ) (s : ℝ) : Measure ℝ := φ.map fun x => s * x

theorem exScale_measurable (s : ℝ) : Measurable fun x : ℝ => s * x := measurable_const.mul
  measurable_id

theorem exScale_integral {φ : Measure ℝ} {s : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(exScale φ s) = ∫ x, f (s * x) ∂φ :=
  integral_map (exScale_measurable s).aemeasurable hf.aestronglyMeasurable

theorem exScale_integrable {φ : Measure ℝ} (hi : Integrable id φ) (s : ℝ) :
    Integrable id (exScale φ s) :=
  (integrable_map_measure aestronglyMeasurable_id (exScale_measurable s).aemeasurable).2
    (hi.const_mul s)

/-- The value `v(w) = max{a w, h}` for an acceptance value `a w`. -/
noncomputable def exLinVal (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (a c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) : ℝ :=
  mcVal (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 (a * (1 - β) * w)

/-- The reservation wage `w̄ₐ` for an acceptance value `a w`. -/
noncomputable def exLinRes (φ : Measure ℝ) [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (a c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ℝ :=
  wstar (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 / (a * (1 - β))

theorem ex_lin_val_eq {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {a : ℝ}
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi a c hβ0 hβ1 w =
      max (a * w) (hstar (exScale φ (a * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [exLinVal, mcVal]
  congr 1
  field_simp

/-- Linear acceptance values: `v(w) = max{a w, c + β∫v dF}`. -/
theorem ex_lin_bellman {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (a c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi a c hβ0 hβ1 w = max (a * w) (c + β * ∫ x, exLinVal φ hi a c hβ0 hβ1 x ∂φ) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [exLinVal, eq_6_3_1 _ c hβ0 hβ1, exScale_integral (f := mcVal _ _ c hβ0 hβ1)
    ((continuous_id.div_const _).max continuous_const).measurable]
  congr 1
  field_simp

/-- Linear acceptance values: for `a > 0` the reservation wage is the unique root of
`(1 − β)w − c/a = β∫(x − w)⁺ dF`. -/
theorem ex_lin_reservation_iff {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    (1 - β) * w - c / a = β * ∫ x, max (x - w) 0 ∂φ ↔ w = exLinRes φ hi a c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hs : 0 < a * (1 - β) := mul_pos ha hp
  have key := mc_eq_6_3_3_iff (exScale_integrable hi (a * (1 - β))) c hβ0 hβ1 (a * (1 - β) * w)
  rw [exScale_integral (f := fun x => max (x - a * (1 - β) * w) 0)
    ((measurable_id.sub_const _).max measurable_const)] at key
  have hpt : ∀ x, max (a * (1 - β) * x - a * (1 - β) * w) 0 = a * (1 - β) * max (x - w) 0 :=
    fun x => by rw [← mul_sub, mul_max_of_nonneg _ _ hs.le, mul_zero]
  simp_rw [hpt] at key
  rw [integral_const_mul] at key
  set I := ∫ x, max (x - w) 0 ∂φ
  have e2 : β / (1 - β) * (a * (1 - β) * I) = a * β * I := by field_simp
  rw [e2] at key
  have e1 : (1 - β) * w - c / a = β * I ↔ a * (1 - β) * w - c = a * β * I := by
    rw [← mul_right_inj' ha.ne']
    have : a * ((1 - β) * w - c / a) = a * (1 - β) * w - c := by field_simp
    rw [this, ← mul_assoc]
  rw [e1, key, exLinRes, eq_div_iff hs.ne', mul_comm w]

theorem ex_lin_root {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {a : ℝ}
    (ha : 0 < a) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) * exLinRes φ hi a c hβ0 hβ1 - c / a =
      β * ∫ x, max (x - exLinRes φ hi a c hβ0 hβ1) 0 ∂φ :=
  (ex_lin_reservation_iff hi ha c hβ0 hβ1 _).2 rfl

/-- Linear acceptance values: for `c > 0` the reservation wage is strictly decreasing in `a`. -/
theorem ex_lin_antitone {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a₁ a₂ : ℝ} (ha₂ : 0 < a₂)
    (ha : a₂ < a₁) : exLinRes φ hi a₁ c hβ0 hβ1 < exLinRes φ hi a₂ c hβ0 hβ1 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have e₁ := ex_lin_root hi (ha₂.trans ha) c hβ0 hβ1
  have e₂ := ex_lin_root hi ha₂ c hβ0 hβ1
  have hca : c / a₁ < c / a₂ := div_lt_div_of_pos_left hc ha₂ ha
  by_contra hle
  have hle' := not_lt.1 hle
  have hI : ∫ x, max (x - exLinRes φ hi a₁ c hβ0 hβ1) 0 ∂φ ≤
      ∫ x, max (x - exLinRes φ hi a₂ c hβ0 hβ1) 0 ∂φ :=
    integral_mono (mc_integrable_posPart hi _) (mc_integrable_posPart hi _) fun x =>
      max_le_max (by linarith) le_rfl
  nlinarith [mul_le_mul_of_nonneg_left hI hβ0, mul_le_mul_of_nonneg_left hle' hp.le]

/-- Linear acceptance values: for `c = 0` the reservation wage does not depend on `a`. -/
theorem ex_lin_const {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    exLinRes φ hi a₁ 0 hβ0 hβ1 = exLinRes φ hi a₂ 0 hβ0 hβ1 := by
  refine (ex_lin_reservation_iff hi ha₂ 0 hβ0 hβ1 _).1 ?_
  have := ex_lin_root hi ha₁ 0 hβ0 hβ1
  rw [zero_div] at this ⊢
  exact this

/-! ## Exercise 6.8 -/

/-- LS, Exercise 6.8, p. 209: with wages growing at rate `φ` on the job, `0 ≤ βφ < 1`, accepting
`w` is worth `∑ βᵗφᵗw = w/(1 − βφ)`. -/
theorem exercise_6_8_accept {β φg : ℝ} (h0 : 0 ≤ β * φg) (h1 : β * φg < 1) (w : ℝ) :
    ∑' t : ℕ, β ^ t * (φg ^ t * w) = w / (1 - β * φg) := by
  have : ∀ t : ℕ, β ^ t * (φg ^ t * w) = (β * φg) ^ t * w := fun t => by rw [mul_pow]; ring
  simp_rw [this]
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1, div_eq_inv_mul]

/-- LS, Exercise 6.8, p. 209: the Bellman equation `v(w) = max{w/(1 − βφ), c + β∫v dF}`, solved
by `v(w) = max{w/(1 − βφ), h}` with reservation wage `w̄(φ) = exLinRes (1/(1 − βφ))`. -/
theorem exercise_6_8 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β φg : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    exLinVal φ hi (1 / (1 - β * φg)) c hβ0 hβ1 w = max (w / (1 - β * φg))
      (c + β * ∫ x, exLinVal φ hi (1 / (1 - β * φg)) c hβ0 hβ1 x ∂φ) := by
  rw [ex_lin_bellman hi _ c hβ0 hβ1 w, one_div_mul_eq_div]

/-- LS, Exercise 6.8, p. 210: if `φ₁ > φ₂` with `βφ₁ < 1` and `c > 0`, the economy with the
higher wage growth has the strictly smaller reservation wage. -/
theorem exercise_6_8_mono {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {c : ℝ}
    (hc : 0 < c) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {φ₁ φ₂ : ℝ} (hφ : φ₂ < φ₁)
    (h1 : β * φ₁ < 1) :
    exLinRes φ hi (1 / (1 - β * φ₁)) c hβ0.le hβ1 <
      exLinRes φ hi (1 / (1 - β * φ₂)) c hβ0.le hβ1 := by
  have h2 : β * φ₂ < β * φ₁ := mul_lt_mul_of_pos_left hφ hβ0
  refine ex_lin_antitone hi hc hβ0.le hβ1 (by have := sub_pos.2 (h2.trans h1); positivity) ?_
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-! ## Exercise 6.23 -/

/-- LS, Exercise 6.23(a), p. 219: with promotion `w ↦ γw` at rate `α` and
`ρ = β(1 − α + αγ) < 1`, the employed value `E(w) = κw`, `κ = 1/(1 − β(1 − α) − βαγ)`, solves
`E(w) = w + β[αE(γw) + (1 − α)E(w)]`. -/
theorem exercise_6_23_a {β α γ : ℝ} (hρ : β * (1 - α + α * γ) < 1) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    κ * w = w + β * (α * (κ * (γ * w)) + (1 - α) * (κ * w)) := by
  intro κ
  have hD : 1 - β * (1 - α) - β * α * γ ≠ 0 := by nlinarith
  simp only [κ]
  field_simp
  ring

/-- LS, Exercise 6.23(a), p. 219: the employed value is the only solution with
`|E(w)| ≤ K|w|`, for `0 ≤ α ≤ 1`, `γ > 0`, `0 ≤ β`. -/
theorem exercise_6_23_a_unique {β α γ : ℝ} (hβ0 : 0 ≤ β) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hγ : 0 < γ) (hρ : β * (1 - α + α * γ) < 1) {E₁ E₂ : ℝ → ℝ} {K : ℝ}
    (h₁ : ∀ w, E₁ w = w + β * (α * E₁ (γ * w) + (1 - α) * E₁ w))
    (h₂ : ∀ w, E₂ w = w + β * (α * E₂ (γ * w) + (1 - α) * E₂ w))
    (hK : ∀ w, |E₁ w - E₂ w| ≤ K * |w|) : E₁ = E₂ := by
  set ρ := β * (1 - α + α * γ) with hρdef
  have hρ0 : 0 ≤ ρ := mul_nonneg hβ0 (by nlinarith)
  have hstep : ∀ n : ℕ, ∀ w, |E₁ w - E₂ w| ≤ ρ ^ n * K * |w| := by
    intro n
    induction n with
    | zero => simpa using hK
    | succ n ih =>
      intro w
      have hd : E₁ w - E₂ w = β * (α * (E₁ (γ * w) - E₂ (γ * w)) + (1 - α) * (E₁ w - E₂ w)) := by
        linear_combination h₁ w - h₂ w
      rw [hd, abs_mul, abs_of_nonneg hβ0]
      have t1 : |α * (E₁ (γ * w) - E₂ (γ * w))| ≤ α * (ρ ^ n * K * (γ * |w|)) := by
        rw [abs_mul, abs_of_nonneg hα0]
        refine mul_le_mul_of_nonneg_left ?_ hα0
        have := ih (γ * w)
        rwa [abs_mul, abs_of_pos hγ] at this
      have t2 : |(1 - α) * (E₁ w - E₂ w)| ≤ (1 - α) * (ρ ^ n * K * |w|) := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (ih w) (by linarith)
      calc β * |α * (E₁ (γ * w) - E₂ (γ * w)) + (1 - α) * (E₁ w - E₂ w)|
          ≤ β * (α * (ρ ^ n * K * (γ * |w|)) + (1 - α) * (ρ ^ n * K * |w|)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add t1 t2)) hβ0
        _ = ρ ^ (n + 1) * K * |w| := by rw [hρdef, pow_succ]; ring
  funext w
  have hlim : Tendsto (fun n : ℕ => ρ ^ n * K * |w|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).mul_const (K * |w|)
    simpa [mul_assoc] using this
  have : |E₁ w - E₂ w| ≤ 0 := ge_of_tendsto' hlim fun n => hstep n w
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- LS, Exercise 6.23(b), p. 219: an unemployed worker's Bellman equation
`v(w) = max{κw, c + β∫v dF}`, solved by `v(w) = max{κw, h}`. -/
theorem exercise_6_23_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β α γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    exLinVal φ hi κ c hβ0 hβ1 w = max (κ * w) (c + β * ∫ x, exLinVal φ hi κ c hβ0 hβ1 x ∂φ) :=
  ex_lin_bellman hi _ c hβ0 hβ1 w

/-- LS, Exercise 6.23(c), p. 219: an unemployed worker accepts `w` iff `w ≥ w̄`, where `w̄`
solves `(1 − β)w̄ − c/κ = β∫(x − w̄)⁺ dF`; a previously employed worker has no decision (6.23(d)):
quits are not available and his wage only rises. Better promotion prospects (larger `κ`) lower
`w̄` when `c > 0`. -/
theorem exercise_6_23_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {c : ℝ}
    {β α γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hκ : 0 < 1 - β * (1 - α) - β * α * γ) (w : ℝ) :
    let κ := 1 / (1 - β * (1 - α) - β * α * γ)
    (hstar (exScale φ (κ * (1 - β))) (exScale_integrable hi _) c hβ0 hβ1 ≤ κ * w ↔
      exLinRes φ hi κ c hβ0 hβ1 ≤ w) := by
  intro κ
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hk : 0 < κ := by positivity
  rw [exLinRes, wstar, div_le_iff₀ (mul_pos hk hp)]
  constructor <;> intro h <;> nlinarith

/-! ## Exercise 6.9 -/

/-- LS, Exercise 6.9, p. 210: in the last period the worker accepts iff `w ≥ w̄₂ = c`; in the
first, accepting `w` is worth `(1 + β)w` and rejecting `c + β∫max{w′, c} dF`, so she accepts iff
`w ≥ w̄₁ = (c + β∫max{w′, c} dF)/(1 + β)`; and `w̄₁ ≥ w̄₂`: the reservation wage decreases. -/
theorem exercise_6_9 {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) :
    let wb₁ := (c + β * ∫ x, max x c ∂φ) / (1 + β)
    (∀ w, c ≤ w ↔ c ≤ w) ∧ (∀ w, c + β * ∫ x, max x c ∂φ ≤ (1 + β) * w ↔ wb₁ ≤ w) ∧
      c ≤ wb₁ := by
  intro wb₁
  have hb : 0 < 1 + β := by linarith
  refine ⟨fun _ => Iff.rfl, fun w => ?_, ?_⟩
  · rw [div_le_iff₀ hb, mul_comm w (1 + β)]
  · have : c ≤ ∫ x, max x c ∂φ := by
      have := integral_mono (integrable_const c) (hi.sup (integrable_const c))
        fun x => le_max_right x c
      simpa using this
    rw [le_div_iff₀ hb]
    nlinarith

/-! ## Exercise 6.10 -/

/-- The annuity factor `aₖ = ∑_{j ≤ k} βʲ`. -/
noncomputable def ex610a (β : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), β ^ j

/-- Exercise 6.10: the value `Rₖ` of rejecting with `k` periods to go after the current one:
`R₀ = c`, `R_{k+1} = c + β∫max{aₖw, Rₖ} dF`. -/
noncomputable def ex610R (φ : Measure ℝ) (c β : ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => c + β * ∫ x, max (ex610a β k * x) (ex610R φ c β k) ∂φ

theorem ex610a_pos {β : ℝ} (hβ0 : 0 ≤ β) (k : ℕ) : 0 < ex610a β k := by
  rw [ex610a, Finset.sum_range_succ']
  simp only [pow_zero]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => pow_nonneg hβ0 _) one_pos

/-- The book's mean-preserving spread (i) and (iii) on `[0, B]` gives equal means and
`∫ max{x, w} dF₁ ≤ ∫ max{x, w} dF₂` for every `w`, `F₂` the spread. -/
theorem ex_mps_max_le {φ₁ φ₂ : Measure ℝ} [IsProbabilityMeasure φ₁] [IsProbabilityMeasure φ₂]
    (hi₁ : Integrable id φ₁) (hi₂ : Integrable id φ₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ᵐ x ∂φ₁, x ∈ Icc 0 B) (hB₂ : ∀ᵐ x ∂φ₂, x ∈ Icc 0 B)
    (hM : IsMPSCdf (lsCdf φ₁) (lsCdf φ₂) B) :
    ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂ ∧ ∀ w, ∫ x, max x w ∂φ₁ ≤ ∫ x, max x w ∂φ₂ := by
  have hn₁ : ∀ᵐ x ∂φ₁, 0 ≤ x := by filter_upwards [hB₁] with x hx using hx.1
  have hn₂ : ∀ᵐ x ∂φ₂, 0 ≤ x := by filter_upwards [hB₂] with x hx using hx.1
  have hE : ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂ := by
    have h1 := (eq_6_2_2 hB0 hB₁).2
    have h2 := (eq_6_2_2 hB0 hB₂).2
    have := hM.1
    rw [IdenticalMeans, intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 B)
      (mc_lsCdf_intervalIntegrable 0 B)] at this
    linarith
  have hsplit : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], Integrable id ψ →
      (∀ᵐ x ∂ψ, 0 ≤ x) → ∀ w, 0 ≤ w → ∫ x, max x w ∂ψ = (∫ x, x ∂ψ) + mcG ψ w := by
    intro ψ _ hi hn w hw
    have hpt : ∀ x : ℝ, max x w = x + max (w - x) 0 := fun x => by
      rcases le_total x w with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    simp_rw [hpt]
    have hid : Integrable (fun x : ℝ => x) ψ := hi
    have hI2 : Integrable (fun x : ℝ => max (w - x) 0) ψ :=
      ((integrable_const w).sub hi).sup (integrable_const 0)
    rw [integral_add hid hI2, mc_integral_posPart_left hw hn]
  refine ⟨hE, fun w => ?_⟩
  rcases le_total w 0 with hw | hw
  · have e : ∀ {ψ : Measure ℝ}, (∀ᵐ x ∂ψ, 0 ≤ x) → ∫ x, max x w ∂ψ = ∫ x, x ∂ψ :=
      fun hn => integral_congr_ae (by
        filter_upwards [hn] with x hx using max_eq_left (hw.trans hx))
    rw [e hn₁, e hn₂, hE]
  rcases le_total w B with hwB | hwB
  · rw [hsplit hi₁ hn₁ w hw, hsplit hi₂ hn₂ w hw, hE]
    have := hM.2 w ⟨hw, hwB⟩
    rw [intervalIntegral.integral_sub (mc_lsCdf_intervalIntegrable 0 w)
      (mc_lsCdf_intervalIntegrable 0 w)] at this
    simp only [mcG]
    linarith
  · have e : ∀ {ψ : Measure ℝ} [IsProbabilityMeasure ψ], (∀ᵐ x ∂ψ, x ∈ Icc 0 B) →
        ∫ x, max x w ∂ψ = w := fun hb => by
      rw [integral_congr_ae (g := fun _ => w) (by
        filter_upwards [hb] with x hx using max_eq_right (hx.2.trans hwB))]
      simp
    rw [e hB₁, e hB₂]

theorem ex610_scale {φ : Measure ℝ} {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∫ x, max (a * x) R ∂φ = a * ∫ x, max x (R / a) ∂φ := by
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [mul_max_of_nonneg _ _ ha.le, mul_div_cancel₀ _ ha.ne']

/-- LS, Exercise 6.10(b), p. 210: if `F₂` is a mean-preserving spread of `F₁` (book's (i) and
(iii); in the book's labels the spread is called `F₁`), the value of rejecting and hence the
reservation wage `Rₖ/aₖ` is at least as high under the spread at every date; this holds for any
`c`. -/
theorem exercise_6_10_b {φ₁ φ₂ : Measure ℝ} [IsProbabilityMeasure φ₁] [IsProbabilityMeasure φ₂]
    (hi₁ : Integrable id φ₁) (hi₂ : Integrable id φ₂) {B : ℝ} (hB0 : 0 ≤ B)
    (hB₁ : ∀ᵐ x ∂φ₁, x ∈ Icc 0 B) (hB₂ : ∀ᵐ x ∂φ₂, x ∈ Icc 0 B)
    (hM : IsMPSCdf (lsCdf φ₁) (lsCdf φ₂) B) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (k : ℕ) :
    ex610R φ₁ c β k ≤ ex610R φ₂ c β k ∧
      ex610R φ₁ c β k / ex610a β k ≤ ex610R φ₂ c β k / ex610a β k := by
  have hkey := (ex_mps_max_le hi₁ hi₂ hB0 hB₁ hB₂ hM).2
  have hR : ∀ k, ex610R φ₁ c β k ≤ ex610R φ₂ c β k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [ex610R]
      have ha := ex610a_pos hβ0 k
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hβ0)
      rw [ex610_scale ha, ex610_scale ha]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      exact (integral_mono (hi₁.sup (integrable_const _)) (hi₁.sup (integrable_const _))
        fun x => max_le_max le_rfl (div_le_div_of_nonneg_right ih ha.le)).trans (hkey _)
  exact ⟨hR k, div_le_div_of_nonneg_right (hR k) (ex610a_pos hβ0 k).le⟩

/-- LS, Exercise 6.10(a), p. 210: with `c = 0` and equal means, the reservation wages coincide at
`t = T` (`k = 0`) and `t = T − 1` (`k = 1`). -/
theorem exercise_6_10_a {φ₁ φ₂ : Measure ℝ} (hn₁ : ∀ᵐ x ∂φ₁, 0 ≤ x) (hn₂ : ∀ᵐ x ∂φ₂, 0 ≤ x)
    (hE : ∫ x, x ∂φ₁ = ∫ x, x ∂φ₂) (β : ℝ) :
    ex610R φ₁ 0 β 0 / ex610a β 0 = ex610R φ₂ 0 β 0 / ex610a β 0 ∧
      ex610R φ₁ 0 β 1 / ex610a β 1 = ex610R φ₂ 0 β 1 / ex610a β 1 := by
  have e : ∀ {ψ : Measure ℝ}, (∀ᵐ x ∂ψ, 0 ≤ x) → ex610R ψ 0 β 1 = β * ∫ x, x ∂ψ := fun hn => by
    simp only [ex610R, ex610a, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_mul]
    congr 1
    exact integral_congr_ae (by filter_upwards [hn] with x hx using max_eq_left hx)
  refine ⟨rfl, ?_⟩
  rw [e hn₁, e hn₂, hE]

/-- LS, Exercise 6.10(c), p. 210: with `c > 0` part (a) fails at `T − 1`. For `c = 1/2`, `β > 0`,
the offer `1` and its mean-preserving spread `½δ₀ + ½δ₂` (book's (i) and (iii) on `[0, 2]`) give
`R₁ = c + β` and `R₁ = c + 5β/4`: the spread has the strictly higher reservation wage. -/
theorem exercise_6_10_c {β : ℝ} (hβ0 : 0 < β) :
    let φ₂ : Measure ℝ := (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 2
    IsMPSCdf (lsCdf (Measure.dirac (1 : ℝ))) (lsCdf φ₂) 2 ∧
      ex610R (Measure.dirac 1) (1 / 2) β 1 / ex610a β 1 < ex610R φ₂ (1 / 2) β 1 / ex610a β 1 := by
  intro φ₂
  have hcd : ∀ a t : ℝ, lsCdf (Measure.dirac a) t = mpsStep a t := fun a t => by
    rw [lsCdf, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, mpsStep]
    by_cases h : a ≤ t
    · simp [h, Set.indicator, Set.mem_Iic]
    · simp [h, Set.indicator, Set.mem_Iic]
  have hc2 : ∀ t, lsCdf φ₂ t = (mpsStep 0 t + mpsStep 2 t) / 2 := fun t => by
    rw [lsCdf, measureReal_def]
    simp only [φ₂, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    rw [← lsCdf, ← lsCdf, hcd, hcd]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    ring
  have I := mpsStep_integrable
  have hint : ∀ a y : ℝ, 0 ≤ a → 0 ≤ y → ∫ θ in (0)..y, mpsStep a θ = max (y - a) 0 := by
    intro a y ha hy
    rcases le_or_gt a y with hay | hay
    · rw [mpsStep_integral ha hay, max_eq_left (by linarith)]
    · rw [max_eq_right (by linarith), intervalIntegral.integral_of_le hy]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) fun θ hθ => ?_]
      · simp
      · have : ¬ a ≤ θ := by linarith [hθ.2]
        simp [mpsStep, this]
  refine ⟨⟨?_, fun y hy => ?_⟩, ?_⟩
  · rw [IdenticalMeans]
    simp_rw [hc2, hcd]
    rw [intervalIntegral.integral_sub (I 1 0 2) (((I 0 0 2).add (I 2 0 2)).div_const 2),
      intervalIntegral.integral_div, intervalIntegral.integral_add (I 0 0 2) (I 2 0 2),
      hint 1 2 zero_le_one zero_le_two, hint 0 2 le_rfl zero_le_two,
      hint 2 2 zero_le_two zero_le_two]
    norm_num
  · simp_rw [hc2, hcd]
    rw [intervalIntegral.integral_sub (((I 0 0 y).add (I 2 0 y)).div_const 2) (I 1 0 y),
      intervalIntegral.integral_div, intervalIntegral.integral_add (I 0 0 y) (I 2 0 y),
      hint 1 y zero_le_one hy.1, hint 0 y le_rfl hy.1, hint 2 y zero_le_two hy.1]
    rcases le_total y 1 with h1 | h1
    · rw [max_eq_right (by linarith : y - 1 ≤ 0), max_eq_right (by linarith : y - 2 ≤ 0),
        max_eq_left (by linarith [hy.1] : 0 ≤ y - 0)]
      linarith [hy.1]
    · rw [max_eq_left (by linarith : 0 ≤ y - 1), max_eq_right (by linarith [hy.2] : y - 2 ≤ 0),
        max_eq_left (by linarith : 0 ≤ y - 0)]
      linarith [hy.2]
  · have ha : 0 < ex610a β 1 := ex610a_pos hβ0.le 1
    refine div_lt_div_of_pos_right ?_ ha
    simp only [ex610R, ex610a, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_mul]
    simp only [φ₂]
    rw [integral_add_measure (by
        exact (integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      integral_dirac]
    norm_num
    nlinarith

/-! ## Exercise 6.12 -/

/-- Exercise 6.12: the value of accepting `w` when current financial income is `ε`,
`(w + φε) + β(w + φEε)/(1 − β)`. -/
noncomputable def ex612A (β φf μ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 + φf * p.2 + β * (p.1 + φf * μ) / (1 - β)

/-- Exercise 6.12: `T(Q) = ∫∫ max{A(w, ε), c + ε + βQ} dF dG`. -/
noncomputable def ex612T (F G : Measure ℝ) (c β φf : ℝ) (Q : ℝ) : ℝ :=
  ∫ p, max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q) ∂(F.prod G)

theorem ex612_integrable {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c β φf Q : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q)) (F.prod G) := by
  have h1 : Integrable (fun p : ℝ × ℝ => p.1) (F.prod G) := hF.comp_fst G
  have h2 : Integrable (fun p : ℝ × ℝ => p.2) (F.prod G) := hG.comp_snd F
  refine Integrable.sup ?_ (((integrable_const c).add h2).add (integrable_const _))
  exact (h1.add (h2.const_mul φf)).add (((h1.add (integrable_const _)).const_mul β).div_const _)

/-- LS, Exercise 6.12, p. 212: the Bellman map is a `β`-contraction. -/
theorem ex612_contracting {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (φf : ℝ) : ContractingWith ⟨β, hβ0⟩ (ex612T F G c β φf) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun Q Q' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq, ex612T, ex612T,
    ← integral_sub (ex612_integrable hF hG c β φf Q) (ex612_integrable hF hG c β φf Q')]
  change _ ≤ β * _
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ p, |max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q) -
      max (ex612A β φf (∫ e, e ∂G) p) (c + p.2 + β * Q')| ∂(F.prod G) ≤
      ∫ _p, β * |Q - Q'| ∂(F.prod G) :=
    integral_mono (((ex612_integrable hF hG c β φf Q).sub
      (ex612_integrable hF hG c β φf Q')).abs) (integrable_const _) fun p => by
      rw [max_comm (ex612A β φf _ p), max_comm (ex612A β φf _ p)]
      refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
      rw [show c + p.2 + β * Q - (c + p.2 + β * Q') = β * (Q - Q') by ring, abs_mul,
        abs_of_nonneg hβ0]
  simpa using this

/-- LS, Exercise 6.12, p. 212: with `Q` the fixed point (the value before the draws), the worker
holding offer `w` and financial income `ε` accepts iff
`w ≥ w̄(ε) = (1 − β)(c + (1 − φ)ε + βQ) − βφEε`, and for `φ < 1` the reservation wage is
strictly increasing in financial income `ε`. -/
theorem exercise_6_12 {F G : Measure ℝ} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {φf : ℝ} (hφ : φf < 1) :
    let Q := ContractingWith.fixedPoint _ (ex612_contracting hF hG c hβ0 hβ1 φf)
    let wb := fun ε : ℝ => (1 - β) * (c + (1 - φf) * ε + β * Q) - β * φf * ∫ e, e ∂G
    ex612T F G c β φf Q = Q ∧
      (∀ w ε, c + ε + β * Q ≤ ex612A β φf (∫ e, e ∂G) (w, ε) ↔ wb ε ≤ w) ∧ StrictMono wb := by
  intro Q wb
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨ContractingWith.fixedPoint_isFixedPt _, fun w ε => ?_, fun ε ε' h => ?_⟩
  · simp only [ex612A, wb]
    have e : w + φf * ε + β * (w + φf * ∫ e, e ∂G) / (1 - β) =
        (w + β * φf * (∫ e, e ∂G) + (1 - β) * φf * ε) / (1 - β) := by
      field_simp
      ring
    rw [e, le_div_iff₀ hp]
    constructor <;> intro h <;> nlinarith
  · simp only [wb]
    have : (1 - φf) * ε < (1 - φf) * ε' := mul_lt_mul_of_pos_left h (by linarith)
    nlinarith

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.11, 6.14, 6.16 and 6.22: effort and taxes, temporary insurance, seasonal firing,
reclassification (LS, pp. 211–219)

* Exercise 6.11 (Pissarides): with net wage `n(w) = w − T(w)`, firing rate `α` and value `U` of
  unemployment, the employed value is `E(w) = (n(w) + βαU)/(1 − β(1 − α))`
  (`exercise_6_11_a_employed`); the acceptance decision `E(w) ≥ 1 + z + βU` does not involve the
  effort `e`, and is an upper set when `n` is nondecreasing (`exercise_6_11_a_accept`); the
  interior effort condition is `π′(e)∫(E(w) − R)⁺ dF = 1` (`exercise_6_11_a_foc`). For
  `T(w) = t(w − a)`: the reservation wage falls with `a`, the surplus `∫(E − R)⁺` rises with `a`,
  and so effort rises (`exercise_6_11_b`, `exercise_6_11_b_effort`); a rise in `t` raises the
  reservation wage iff the reservation wage exceeds `a` (`exercise_6_11_c`).
* Exercise 6.14: temporary compensation `γ` in the first period of unemployment. Without quits
  the values are McCall's with `c = 0` and the reservation wages are
  `w̄₁ = w̄₊ + (1 − β)γ > w̄₊` (`exercise_6_14_a`, `exercise_6_14_b`), so the hazard of leaving
  unemployment rises after the first period (`exercise_6_14_c`). With quits, the pair (value of
  quitting `A`, value `Q₊` of the ineligible unemployed) is the fixed point of a
  `β`-contraction (`ex614_contracting`); `vᵉ(w) = max{w/(1 − β), A}` solves the employed Bellman
  equation (`exercise_6_14_d`); the three reservation wages satisfy
  `w^{u+} ≤ w^{u1} ≤ wᵉ = (1 − β)A` (`exercise_6_14_e`).
* Exercise 6.16: firing with probability `π` at the start of odd periods only. The employed
  values are affine and increasing in `w` (`exercise_6_16_a`); the pair of unemployed values is
  the fixed point of a `β`-contraction (`ex616_contracting`); the policy is a pair of
  reservation wages, one for odd and one for even periods (`exercise_6_16_b`).
* Exercise 6.22: reclassification at rate `α` (a new draw that may be refused by quitting). The
  continuation value is the fixed point of a `β`-contraction (`ex622_contracting`); the employed
  value is `E(w) = (w + βαm)/(1 − β(1 − α))` (`exercise_6_22_a`); the same reservation wage
  governs acceptance by the unemployed and quitting by reclassified workers
  (`exercise_6_22_bc`), and the per-period quit probability is `αF(w̄⁻)` (`exercise_6_22_d`).

Departures. Exercise 6.11(b)–(c): the comparative statics are proved holding the value of
unemployment `U` fixed (the effect through the reservation-wage and surplus equations), as in the
book's suggested argument; the general-equilibrium response of `U` is not signed.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set
open SargentStachurski.AdditionalApplications (hstar wstar)

/-- Integrals of functions within `K` of each other are within `K`. -/
theorem ex_abs_integral_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {K : ℝ}
    (h : ∀ x, |f x - g x| ≤ K) : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ K := by
  rw [← integral_sub hf hg]
  refine (abs_integral_le_integral_abs).trans ?_
  have := integral_mono (f := fun x => |f x - g x|) (hf.sub hg).abs (integrable_const K) h
  simpa using this

/-! ## Exercise 6.11 -/

/-- Exercise 6.11: the value of employment at `w`, `E(w) = (n(w) + βαU)/(1 − β(1 − α))`. -/
noncomputable def ex611E (n : ℝ → ℝ) (β α U w : ℝ) : ℝ := (n w + β * α * U) / (1 - β * (1 - α))

/-- LS, Exercise 6.11(a), p. 211: `E(w) = n(w) + β[(1 − α)E(w) + αU]`. -/
theorem exercise_6_11_a_employed (n : ℝ → ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hα0 : 0 ≤ α) (U w : ℝ) :
    ex611E n β α U w = n w + β * ((1 - α) * ex611E n β α U w + α * U) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  rw [ex611E]
  field_simp
  ring

/-- LS, Exercise 6.11(a), p. 211: accepting (worth `−e + E(w)`) beats rejecting (worth
`1 − e + z + βU`) iff `E(w) ≥ R = 1 + z + βU`, whatever the effort `e`; for a nondecreasing net
wage the acceptance set is an upper set (the reservation-wage property). -/
theorem exercise_6_11_a_accept {n : ℝ → ℝ} (hn : Monotone n) {β α : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hα0 : 0 ≤ α) (U z e : ℝ) :
    (∀ w, 1 - e + z + β * U ≤ -e + ex611E n β α U w ↔ 1 + z + β * U ≤ ex611E n β α U w) ∧
      Monotone (ex611E n β α U) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  refine ⟨fun w => ⟨fun h => by linarith, fun h => by linarith⟩, fun w w' h => ?_⟩
  exact div_le_div_of_nonneg_right (by linarith [hn h]) hD.le

/-- LS, Exercise 6.11(a), p. 211: at an interior optimum, effort solves
`π′(e) S = 1` with `S = ∫ (E(w) − R)⁺ dF` the expected surplus of an offer. -/
theorem exercise_6_11_a_foc {π' dπ : ℝ → ℝ} (hπ : ∀ e, HasDerivAt π' (dπ e) e) {R S e₀ : ℝ}
    (hmax : IsLocalMax (fun e => -e + R + π' e * S) e₀) : dπ e₀ * S = 1 := by
  have hd : HasDerivAt (fun e => -e + R + π' e * S) (-1 + 0 + dπ e₀ * S) e₀ :=
    (((hasDerivAt_neg e₀).add (hasDerivAt_const e₀ R))).add ((hπ e₀).mul_const S)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.11(b), p. 211: with `T(w) = t(w − a)`, `0 < t < 1`, the reservation wage
solving `(1 − t)w̄ + ta = K` (`K = (1 − β(1 − α))R − βαU`) is strictly decreasing in `a`, and
the surplus `S(a) = ∫ (E(w) − R)⁺ dF` is nondecreasing in `a`. -/
theorem exercise_6_11_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {β α t : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (ht1 : t < 1) (ht0 : 0 < t)
    (K U R : ℝ) :
    (∀ a, (1 - t) * ((K - t * a) / (1 - t)) + t * a = K) ∧
      StrictAnti (fun a => (K - t * a) / (1 - t)) ∧
      Monotone (fun a => ∫ w, max (ex611E (fun w => (1 - t) * w + t * a) β α U w - R) 0 ∂φ) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have ht : 0 < 1 - t := sub_pos.2 ht1
  refine ⟨fun a => by field_simp; ring, fun a a' h => ?_, fun a a' h => ?_⟩
  · exact div_lt_div_of_pos_right (by nlinarith) ht
  · have hI : ∀ b, Integrable (fun w => max (ex611E (fun w => (1 - t) * w + t * b) β α U w - R) 0)
        φ := fun b => by
      simp only [ex611E]
      exact (((((hi.const_mul (1 - t)).add (integrable_const _)).add
        (integrable_const _)).div_const _).sub (integrable_const R)).sup (integrable_const 0)
    refine integral_mono (hI a) (hI a') fun w => max_le_max ?_ le_rfl
    simp only [ex611E]
    have := mul_le_mul_of_nonneg_left h ht0.le
    have := div_le_div_of_nonneg_right (by linarith : (1 - t) * w + t * a + β * α * U ≤
      (1 - t) * w + t * a' + β * α * U) hD.le
    linarith

/-- LS, Exercise 6.11(b), p. 211: with `π′` strictly decreasing (`π″ < 0`), a larger surplus
`S` gives strictly larger effort: if `π′(e₁)S₁ = 1 = π′(e₂)S₂` and `0 < S₁ < S₂` then `e₁ < e₂`.
Higher effort and a lower reservation wage both raise the probability of accepting employment. -/
theorem exercise_6_11_b_effort {dπ : ℝ → ℝ} (hd : StrictAnti dπ) {S₁ S₂ e₁ e₂ : ℝ}
    (hS₁ : 0 < S₁) (hS : S₁ < S₂) (h₁ : dπ e₁ * S₁ = 1) (h₂ : dπ e₂ * S₂ = 1) : e₁ < e₂ := by
  by_contra hle
  have h := hd.antitone (not_lt.1 hle)
  have hp : 0 < dπ e₁ := by
    by_contra hneg
    nlinarith [not_lt.1 hneg]
  nlinarith

/-- LS, Exercise 6.11(c), p. 211: the reservation wage `(K − ta)/(1 − t)` rises with the tax
rate `t` iff `K > a`, i.e. iff the reservation wage exceeds `a`: then a rise in `t` has the
opposite effect to a rise in `a`. -/
theorem exercise_6_11_c {K a t₁ t₂ : ℝ} (ht : t₁ < t₂) (ht₂ : t₂ < 1) :
    (K - t₁ * a) / (1 - t₁) < (K - t₂ * a) / (1 - t₂) ↔ a < K := by
  have h1 : 0 < 1 - t₁ := by linarith
  have h2 : 0 < 1 - t₂ := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-! ## Exercise 6.14 -/

/-- LS, Exercise 6.14(a), p. 213: without quits, the ineligible unemployed worker has McCall's
value with `c = 0`, `v₊(w) = max{w/(1 − β), β∫v₊ dF}`, and the eligible one has
`v₁(w) = max{w/(1 − β), γ + β∫v₊ dF}`; each policy is a reservation wage, `w̄₊ = (1 − β)h₊` and
`w̄₁ = (1 − β)(γ + h₊)` with `h₊ = β∫v₊`: a time-varying reservation-wage strategy. -/
theorem exercise_6_14_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (γ : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    mcVal φ hi 0 hβ0 hβ1 w = max (w / (1 - β)) (β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ) ∧
      (β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ ≤ w / (1 - β) ↔ wstar φ hi 0 hβ0 hβ1 ≤ w) ∧
      (γ + β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ ≤ w / (1 - β) ↔
        (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) ≤ w) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hh : β * ∫ x, mcVal φ hi 0 hβ0 hβ1 x ∂φ = hstar φ hi 0 hβ0 hβ1 := by
    rw [mc_hstar_eq hi 0 hβ0 hβ1, zero_add]
    rfl
  refine ⟨by rw [eq_6_3_1 hi 0 hβ0 hβ1 w, zero_add], ?_, ?_⟩
  · rw [hh, wstar, le_div_iff₀ hp, mul_comm]
  · rw [hh, le_div_iff₀ hp, mul_comm]

/-- LS, Exercise 6.14(b), p. 213: the reservation wage is `w̄₁ = w̄₊ + (1 − β)γ` in the first
period of unemployment and `w̄₊` thereafter: it falls with duration, then stays constant. -/
theorem exercise_6_14_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {γ : ℝ}
    (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) = wstar φ hi 0 hβ0 hβ1 + (1 - β) * γ ∧
      wstar φ hi 0 hβ0 hβ1 < (1 - β) * (γ + hstar φ hi 0 hβ0 hβ1) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨by rw [wstar]; ring, ?_⟩
  rw [wstar]
  nlinarith

/-- LS, Exercise 6.14(c), p. 213: the hazard of leaving unemployment (the probability of an
acceptable offer) is weakly higher after the first period. -/
theorem exercise_6_14_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) {γ : ℝ}
    (hγ : 0 < γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    φ (Ici ((1 - β) * (γ + hstar φ hi 0 hβ0 hβ1))) ≤ φ (Ici (wstar φ hi 0 hβ0 hβ1)) :=
  measure_mono (Ici_subset_Ici.2 (exercise_6_14_b hi hγ hβ0 hβ1).2.le)

/-- Exercise 6.14(d): the value of accepting `w′` when quits are allowed,
`w′ + β max{w′/(1 − β), A}`. -/
noncomputable def ex614g (β A x : ℝ) : ℝ := x + β * max (x / (1 - β)) A

/-- Exercise 6.14(d): the map `(A, Q₊) ↦ (∫ max{g, γ + βQ₊} dF, ∫ max{g, βQ₊} dF)`. -/
noncomputable def ex614S (φ : Measure ℝ) (γ β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ, ∫ x, max (ex614g β p.1 x) (β * p.2) ∂φ)

theorem ex614g_integrable {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (β A : ℝ) : Integrable (ex614g β A) φ :=
  hi.add (((hi.div_const _).sup (integrable_const A)).const_mul β)

theorem ex614g_lip {β : ℝ} (hβ0 : 0 ≤ β) (A A' x : ℝ) :
    |ex614g β A x - ex614g β A' x| ≤ β * |A - A'| := by
  rw [ex614g, ex614g, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left ?_ hβ0
  rw [max_comm _ A, max_comm _ A']
  exact abs_max_sub_max_le_abs _ _ _

/-- LS, Exercise 6.14(d), p. 213: the map of the two scalar values is a `β`-contraction. -/
theorem ex614_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (γ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex614S φ γ β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, ex614S]
  change max _ _ ≤ β * _
  have hm : ∀ b b' : ℝ, |b - b'| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| → ∀ x,
      |max (ex614g β p.1 x) b - max (ex614g β p'.1 x) b'| ≤
        β * max |p.1 - p'.1| |p.2 - p'.2| := fun b b' hb x =>
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((ex614g_lip hβ0 _ _ x).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0)) hb)
  have h2 : |β * p.2 - β * p'.2| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0
  have h1 : |γ + β * p.2 - (γ + β * p'.2)| ≤ β * max |p.1 - p'.1| |p.2 - p'.2| := by
    rw [add_sub_add_left_eq_sub]
    exact h2
  refine max_le (ex_abs_integral_sub_le ?_ ?_ (hm _ _ h1))
    (ex_abs_integral_sub_le ?_ ?_ (hm _ _ h2))
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)
  · exact (ex614g_integrable hi β _).sup (integrable_const _)

/-- LS, Exercise 6.14(d), p. 213: with `(A, Q₊)` the fixed point, `vᵉ(w) = max{w/(1 − β), A}`,
`v₁ᵘ(w′) = max{w′ + βvᵉ(w′), γ + βQ₊}` and `v₊ᵘ(w′) = max{w′ + βvᵉ(w′), βQ₊}` solve the Bellman
equations `vᵉ(w) = max{w + βvᵉ(w), ∫v₁ᵘ dF}`, `Q₊ = ∫v₊ᵘ dF`. -/
theorem exercise_6_14_d {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (γ : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let p := ContractingWith.fixedPoint _ (ex614_contracting hi γ hβ0 hβ1)
    let ve := fun w : ℝ => max (w / (1 - β)) p.1
    (∀ w, ve w = max (w + β * ve w) (∫ x, max (x + β * ve x) (γ + β * p.2) ∂φ)) ∧
      p.2 = ∫ x, max (x + β * ve x) (β * p.2) ∂φ := by
  intro p ve
  have hfix : ex614S φ γ β p = p :=
    ContractingWith.fixedPoint_isFixedPt (ex614_contracting hi γ hβ0 hβ1)
  have hA : ∫ x, max (x + β * ve x) (γ + β * p.2) ∂φ = p.1 := by
    conv_rhs => rw [← hfix]
    rfl
  refine ⟨fun w => ?_, ?_⟩
  · rw [hA]
    exact (fire_scalar hβ1).2 rfl
  · conv_lhs => rw [← hfix]
    rfl

/-- LS, Exercise 6.14(e), p. 214: the three reservation wages. An employed worker stays iff
`w ≥ wᵉ = (1 − β)A`; acceptance by the unemployed is an upper set (the acceptance value
`w′ + βvᵉ(w′)` is increasing); an eligible unemployed worker accepts `wᵉ`, and whatever she
accepts an ineligible one accepts: `w^{u+} ≤ w^{u1} ≤ wᵉ`. The value of quitting is at least
`γ + βQ₊`. -/
theorem exercise_6_14_e {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let p := ContractingWith.fixedPoint _ (ex614_contracting hi γ hβ0 hβ1)
    (∀ w, p.1 ≤ w / (1 - β) ↔ (1 - β) * p.1 ≤ w) ∧ StrictMono (ex614g β p.1) ∧
      γ + β * p.2 ≤ ex614g β p.1 ((1 - β) * p.1) ∧
      (∀ x, γ + β * p.2 ≤ ex614g β p.1 x → β * p.2 ≤ ex614g β p.1 x) ∧ γ + β * p.2 ≤ p.1 := by
  intro p
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hfix : ex614S φ γ β p = p :=
    ContractingWith.fixedPoint_isFixedPt (ex614_contracting hi γ hβ0 hβ1)
  have hA : p.1 = ∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ := by
    conv_lhs => rw [← hfix]
    rfl
  have hAge : γ + β * p.2 ≤ p.1 := by
    have h := integral_mono (integrable_const (γ + β * p.2))
      ((ex614g_integrable hi β p.1).sup (integrable_const _))
      fun x => le_max_right (ex614g β p.1 x) (γ + β * p.2)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    change γ + β * p.2 ≤ ∫ x, max (ex614g β p.1 x) (γ + β * p.2) ∂φ at h
    linarith
  refine ⟨fun w => by rw [le_div_iff₀ hp, mul_comm], fun x y h => ?_, ?_,
    fun x h => le_trans (by linarith) h, hAge⟩
  · simp only [ex614g]
    have := mul_le_mul_of_nonneg_left
      (max_le_max (div_le_div_of_nonneg_right h.le hp.le) (le_refl p.1)) hβ0
    linarith
  · have e : ex614g β p.1 ((1 - β) * p.1) = p.1 := by
      simp only [ex614g]
      rw [mul_div_cancel_left₀ _ hp.ne', max_self]
      ring
    rw [e]
    exact hAge

/-! ## Exercise 6.16 -/

/-- Exercise 6.16: `D = 1 − β²(1 − π)`. -/
noncomputable def ex616D (β π' : ℝ) : ℝ := 1 - β ^ 2 * (1 - π')

/-- Exercise 6.16: the employed value at the start of an even period (no firing this period),
`Jₑ(w) = (w(1 + β(1 − π)) + βπUₒ)/D`. -/
noncomputable def ex616Je (β π' Uo w : ℝ) : ℝ :=
  (w * (1 + β * (1 - π')) + β * π' * Uo) / ex616D β π'

/-- Exercise 6.16: the employed value in an odd period after surviving the firing draw,
`Jₒ(w) = w + βJₑ(w)`. -/
noncomputable def ex616Jo (β π' Uo w : ℝ) : ℝ := w + β * ex616Je β π' Uo w

theorem ex616D_pos {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') :
    0 < ex616D β π' := by
  rw [ex616D]
  nlinarith [mul_nonneg (mul_nonneg hβ0 hβ0) hπ0]

/-- LS, Exercise 6.16(a), p. 214: the employed values solve
`Jₒ(w) = w + βJₑ(w)` and `Jₑ(w) = w + β[(1 − π)Jₒ(w) + πUₒ]`, where `Uₒ` is the value of an
unemployed worker at the start of an odd period (a fired worker draws at once). -/
theorem exercise_6_16_a {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (Uo w : ℝ) :
    ex616Jo β π' Uo w = w + β * ex616Je β π' Uo w ∧
      ex616Je β π' Uo w = w + β * ((1 - π') * ex616Jo β π' Uo w + π' * Uo) := by
  have hD := ex616D_pos hβ0 hβ1 hπ0
  refine ⟨rfl, ?_⟩
  simp only [ex616Jo, ex616Je]
  rw [ex616D] at hD ⊢
  field_simp
  ring

/-- Exercise 6.16: the map of the unemployed values at the start of odd and even periods,
`Uₒ = ∫ max{Jₒ, c + βUₑ} dF`, `Uₑ = ∫ max{Jₑ, c + βUₒ} dF`. -/
noncomputable def ex616S (φ : Measure ℝ) (c β π' : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (∫ x, max (ex616Jo β π' p.1 x) (c + β * p.2) ∂φ, ∫ x, max (ex616Je β π' p.1 x) (c + β * p.1) ∂φ)

/-- LS, Exercise 6.16(a), p. 214: the seasonal-firing Bellman map is a `β`-contraction. -/
theorem ex616_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (hπ1 : π' ≤ 1) :
    ContractingWith ⟨β, hβ0⟩ (ex616S φ c β π') := by
  have hD := ex616D_pos hβ0 hβ1 hπ0
  have hke : β * π' / ex616D β π' ≤ β := by
    rw [div_le_iff₀ hD, ex616D]
    have hb2 : 0 ≤ 1 - β ^ 2 := by nlinarith
    nlinarith [mul_nonneg hβ0 (mul_nonneg (sub_nonneg.2 hπ1) hb2)]
  have hkn : 0 ≤ β * π' / ex616D β π' := div_nonneg (mul_nonneg hβ0 hπ0) hD.le
  have hJe : ∀ U U' x, |ex616Je β π' U x - ex616Je β π' U' x| ≤ β * |U - U'| := fun U U' x => by
    have : ex616Je β π' U x - ex616Je β π' U' x = β * π' / ex616D β π' * (U - U') := by
      simp only [ex616Je]
      field_simp
      ring
    rw [this, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right hke (abs_nonneg _)
  have hJo : ∀ U U' x, |ex616Jo β π' U x - ex616Jo β π' U' x| ≤ β * |U - U'| := fun U U' x => by
    rw [ex616Jo, ex616Jo, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
    calc β * |ex616Je β π' U x - ex616Je β π' U' x| ≤ 1 * (β * |U - U'|) :=
          mul_le_mul (by linarith) (hJe U U' x) (abs_nonneg _) zero_le_one
      _ = β * |U - U'| := one_mul _
  have hIe : ∀ U, Integrable (ex616Je β π' U) φ := fun U =>
    ((hi.mul_const _).add (integrable_const _)).div_const _
  have hIo : ∀ U, Integrable (ex616Jo β π' U) φ := fun U => hi.add ((hIe U).const_mul β)
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, ex616S]
  change max _ _ ≤ β * _
  have hc : ∀ a a' : ℝ, |c + β * a - (c + β * a')| = β * |a - a'| := fun a a' => by
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  set m := max |p.1 - p'.1| |p.2 - p'.2|
  have b1 : β * |p.1 - p'.1| ≤ β * m := mul_le_mul_of_nonneg_left (le_max_left _ _) hβ0
  have b2 : β * |p.2 - p'.2| ≤ β * m := mul_le_mul_of_nonneg_left (le_max_right _ _) hβ0
  refine max_le (ex_abs_integral_sub_le ((hIo _).sup (integrable_const _))
    ((hIo _).sup (integrable_const _)) fun x => ?_) (ex_abs_integral_sub_le
    ((hIe _).sup (integrable_const _)) ((hIe _).sup (integrable_const _)) fun x => ?_)
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((hJo _ _ x).trans b1)
      ((hc _ _).le.trans b2))
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le ((hJe _ _ x).trans b1)
      ((hc _ _).le.trans b1))

/-- An affine function with positive slope crosses a level once. -/
theorem ex_affine_iff {s t b w : ℝ} (hs : 0 < s) : b ≤ s * w + t ↔ (b - t) / s ≤ w := by
  rw [div_le_iff₀ hs]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 6.16(b), p. 215: the optimal policy is a pair of reservation wages: with
`(Uₒ, Uₑ)` the fixed point, an odd-period offer is accepted iff `w ≥ w̄ₒ` and an even-period
offer iff `w ≥ w̄ₑ`, where `w̄ₒ`, `w̄ₑ` are the crossing points of the increasing affine values
`Jₒ`, `Jₑ` with `c + βUₑ`, `c + βUₒ`. -/
theorem exercise_6_16_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β π' : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hπ0 : 0 ≤ π') (hπ1 : π' ≤ 1) :
    let p := ContractingWith.fixedPoint _ (ex616_contracting hi c hβ0 hβ1 hπ0 hπ1)
    ex616S φ c β π' p = p ∧ ∃ wo we : ℝ, ∀ w,
      (c + β * p.2 ≤ ex616Jo β π' p.1 w ↔ wo ≤ w) ∧
        (c + β * p.1 ≤ ex616Je β π' p.1 w ↔ we ≤ w) := by
  intro p
  have hD := ex616D_pos hβ0 hβ1 hπ0
  have hse : 0 < (1 + β * (1 - π')) / ex616D β π' :=
    div_pos (by nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hπ1)]) hD
  have hso : 0 < 1 + β * ((1 + β * (1 - π')) / ex616D β π') :=
    by nlinarith [mul_nonneg hβ0 hse.le]
  have ee : ∀ w, ex616Je β π' p.1 w =
      (1 + β * (1 - π')) / ex616D β π' * w + β * π' * p.1 / ex616D β π' := fun w => by
    simp only [ex616Je]
    field_simp
  have eo : ∀ w, ex616Jo β π' p.1 w = (1 + β * ((1 + β * (1 - π')) / ex616D β π')) * w +
      β * (β * π' * p.1 / ex616D β π') := fun w => by
    rw [ex616Jo, ee]
    ring
  refine ⟨ContractingWith.fixedPoint_isFixedPt _,
    (c + β * p.2 - β * (β * π' * p.1 / ex616D β π')) /
      (1 + β * ((1 + β * (1 - π')) / ex616D β π')),
    (c + β * p.1 - β * π' * p.1 / ex616D β π') / ((1 + β * (1 - π')) / ex616D β π'),
    fun w => ⟨?_, ?_⟩⟩
  · rw [eo]
    exact ex_affine_iff hso
  · rw [ee]
    exact ex_affine_iff hse

/-! ## Exercise 6.22 -/

/-- Exercise 6.22: `G(m) = ∫ max{(w + βαm)/(1 − β(1 − α)), c + βm} dF`, the value of an
unemployed worker (or of a reclassified one) before the draw. -/
noncomputable def ex622G (φ : Measure ℝ) (c β α m : ℝ) : ℝ :=
  ∫ x, max ((x + β * α * m) / (1 - β * (1 - α))) (c + β * m) ∂φ

/-- LS, Exercise 6.22(a), p. 218: for `0 ≤ α ≤ 1`, `G` is a `β`-contraction. -/
theorem ex622_contracting {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ContractingWith ⟨β, hβ0⟩ (ex622G φ c β α) := by
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hk : β * α / (1 - β * (1 - α)) ≤ β := by
    rw [div_le_iff₀ hD]
    nlinarith [mul_nonneg hβ0 (mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hβ1.le))]
  have hk0 : 0 ≤ β * α / (1 - β * (1 - α)) := div_nonneg (mul_nonneg hβ0 hα0) hD.le
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun m m' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine ex_abs_integral_sub_le (((hi.add (integrable_const _)).div_const _).sup
    (integrable_const _)) (((hi.add (integrable_const _)).div_const _).sup
    (integrable_const _)) fun x => (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · change |(x + β * α * m) / (1 - β * (1 - α)) - (x + β * α * m') / (1 - β * (1 - α))| ≤ _
    have : (x + β * α * m) / (1 - β * (1 - α)) - (x + β * α * m') / (1 - β * (1 - α)) =
        β * α / (1 - β * (1 - α)) * (m - m') := by
      field_simp
      ring
    rw [this, abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]

/-- LS, Exercise 6.22(a), p. 218: with `m` the fixed point, the employed value
`E(w) = (w + βαm)/(1 − β(1 − α))` solves `E(w) = w + β[(1 − α)E(w) + α∫ max{E(w′), c + βm} dF]`,
and the unemployed value `v(w) = max{E(w), c + βm}` has `∫ v dF = m`. -/
theorem exercise_6_22_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let m := ContractingWith.fixedPoint _ (ex622_contracting hi c hβ0 hβ1 hα0 hα1)
    let E := fun w : ℝ => (w + β * α * m) / (1 - β * (1 - α))
    (∫ x, max (E x) (c + β * m) ∂φ = m) ∧
      ∀ w, E w = w + β * ((1 - α) * E w + α * ∫ x, max (E x) (c + β * m) ∂φ) := by
  intro m E
  have hD := fire_D_pos hβ0 hβ1 hα0
  have hm : ∫ x, max (E x) (c + β * m) ∂φ = m :=
    ContractingWith.fixedPoint_isFixedPt (ex622_contracting hi c hβ0 hβ1 hα0 hα1)
  refine ⟨hm, fun w => ?_⟩
  rw [hm]
  simp only [E]
  field_simp
  ring

/-- LS, Exercise 6.22(b)–(c), p. 219: a previously unemployed worker accepts `w` iff
`w ≥ w̄ = (1 − β(1 − α))(c + βm) − βαm`, and a reclassified worker offered `w′` stays iff
`w′ ≥ w̄`: the same comparison `E(w) ≥ c + βm`. -/
theorem exercise_6_22_bc {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (c m w : ℝ) :
    c + β * m ≤ (w + β * α * m) / (1 - β * (1 - α)) ↔
      (1 - β * (1 - α)) * (c + β * m) - β * α * m ≤ w := by
  rw [le_div_iff₀ (fire_D_pos hβ0 hβ1 hα0)]
  constructor <;> intro h <;> linarith

/-- LS, Exercise 6.22(d), p. 219: a previously employed worker quits next period iff he is
reclassified (probability `α`) and draws `w′ < w̄`; the set of such draws is `(−∞, w̄)`, so the
quit probability is `αF(w̄⁻) = α φ((−∞, w̄))`. -/
theorem exercise_6_22_d {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hα0 : 0 ≤ α) (c m : ℝ) :
    {w : ℝ | (w + β * α * m) / (1 - β * (1 - α)) < c + β * m} =
      Iio ((1 - β * (1 - α)) * (c + β * m) - β * α * m) := by
  ext w
  change (w + β * α * m) / (1 - β * (1 - α)) < c + β * m ↔ w < _
  rw [← not_le, exercise_6_22_bc hβ0 hβ1 hα0, not_le]

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercise 6.19: value function iteration and policy improvement (LS, p. 217)

McCall's model with offers in `[0, ∞)`.

* (a) The Bellman equation, the reservation form and the reservation-wage equation are
  `eq_6_3_1`, `eq_6_3_2` and `eq_6_3_3` of `McCall.lean`, collected in `exercise_6_19_a`.
* (b) Value function iteration: every iterate has the reservation form; if `vₙ` has reservation
  wage `wₙ`, then `vₙ₊₁` has `wₙ₊₁ = f(wₙ) = c(1 − β) + β∫max{w′, wₙ} dF`; and
  `|wₙ − w*| ≤ βⁿ|w₀ − w*|`: convergence at rate `β` (`exercise_6_19_b`).
* (c) Howard's policy improvement: evaluating the policy "accept iff `w ≥ wₙ`" gives the value
  of rejecting `V = (c + β/(1 − β)∫_{w ≥ wₙ} w dF)/(1 − βF(wₙ⁻))` (`exercise_6_19_c_eval`); the
  improved policy is again a reservation wage, `wₙ₊₁ = (1 − β)V`. With no atom at `wₙ` this is
  exactly the Newton step `wₙ − k(wₙ)/k′(wₙ)` for `k(w) = w − f(w)`, `k′(w) = 1 − βF(w)`
  (`exercise_6_19_c_newton`, `ex619_k_deriv`). If `F` is `L`-Lipschitz (a density bounded by `L`)
  and `c > 0`, the step satisfies `|wₙ₊₁ − w*| ≤ βL/(1 − β) · (wₙ − w*)²`: local quadratic
  convergence (`exercise_6_19_c`).

Departure. The book's "`wₙ₊₁ − w* ≅ K(wₙ − w*)²`" is proved as the inequality
`|wₙ₊₁ − w*| ≤ K(wₙ − w*)²` with the explicit `K = βL/(1 − β)`, under a Lipschitz c.d.f. (the
book's Taylor argument needs `F` differentiable).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (hstar wstar ffun ffun_contracting
  wstar_eq_fixedPoint)

/-- LS, Exercise 6.19(a), p. 217: the Bellman equation, its reservation-wage solution and the
reservation-wage equation (from §6.3). -/
theorem exercise_6_19_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ w, mcVal φ hi c hβ0 hβ1 w =
      max (w / (1 - β)) (c + β * ∫ x, mcVal φ hi c hβ0 hβ1 x ∂φ)) ∧
    (∀ w ≥ wstar φ hi c hβ0 hβ1, mcVal φ hi c hβ0 hβ1 w = w / (1 - β)) ∧
    wstar φ hi c hβ0 hβ1 - c = β / (1 - β) * ∫ x, max (x - wstar φ hi c hβ0 hβ1) 0 ∂φ :=
  ⟨eq_6_3_1 hi c hβ0 hβ1, (eq_6_3_2 hi c hβ0 hβ1).2, eq_6_3_3 hi c hβ0 hβ1⟩

theorem ex619_fixed {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ffun φ id c β (wstar φ hi c hβ0 hβ1) = wstar φ hi c hβ0 hβ1 := by
  rw [wstar_eq_fixedPoint hi c hβ0 hβ1]
  exact ContractingWith.fixedPoint_isFixedPt _

/-- LS, Exercise 6.19(b), p. 217: value function iteration. For any integrable `v`, the iterate
`Tv(w) = max{w/(1 − β), c + β∫v dF}` accepts iff `w ≥ (1 − β)(c + β∫v dF)`; if `v` has the
reservation form with wage `wₙ`, `Tv` has the reservation form with
`wₙ₊₁ = f(wₙ) = c(1 − β) + β∫max{w′, wₙ} dF`; and `|fⁿ(w₀) − w*| ≤ βⁿ|w₀ − w*|`. -/
theorem exercise_6_19_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (c : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ (v : ℝ → ℝ) (w : ℝ), c + β * ∫ x, v x ∂φ ≤ w / (1 - β) ↔
      (1 - β) * (c + β * ∫ x, v x ∂φ) ≤ w) ∧
    (∀ wn w : ℝ, max (w / (1 - β)) (c + β * ∫ x, max (x / (1 - β)) (wn / (1 - β)) ∂φ) =
      max (w / (1 - β)) (ffun φ id c β wn / (1 - β))) ∧
    ∀ (w₀ : ℝ) (n : ℕ), |(ffun φ id c β)^[n] w₀ - wstar φ hi c hβ0 hβ1| ≤
      β ^ n * |w₀ - wstar φ hi c hβ0 hβ1| := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  refine ⟨fun v w => by rw [le_div_iff₀ hp, mul_comm], fun wn w => ?_, fun w₀ n => ?_⟩
  · congr 1
    have : ∀ x, max (x / (1 - β)) (wn / (1 - β)) = max x wn / (1 - β) := fun x =>
      (max_div_div_right hp.le x wn)
    simp_rw [this]
    rw [integral_div, ffun]
    field_simp
    rfl
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ex619_fixed hi c hβ0 hβ1, pow_succ]
      have h := (ffun_contracting hi c hβ0 hβ1).2.dist_le_mul ((ffun φ id c β)^[n] w₀)
        (wstar φ hi c hβ0 hβ1)
      rw [Real.dist_eq, Real.dist_eq] at h
      have h' : |ffun φ id c β ((ffun φ id c β)^[n] w₀) -
          ffun φ id c β (wstar φ hi c hβ0 hβ1)| ≤ β * |(ffun φ id c β)^[n] w₀ -
            wstar φ hi c hβ0 hβ1| := h
      rw [ex619_fixed hi c hβ0 hβ1] at h' ⊢
      calc _ ≤ β * |(ffun φ id c β)^[n] w₀ - wstar φ hi c hβ0 hβ1| := h'
        _ ≤ β * (β ^ n * |w₀ - wstar φ hi c hβ0 hβ1|) := mul_le_mul_of_nonneg_left ih hβ0
        _ = _ := by ring

/-- Exercise 6.19(c): policy evaluation for the reservation wage `w`: the value of rejecting,
`V = (c + β/(1 − β)∫_{x ≥ w} x dF)/(1 − βF(w⁻))`. -/
noncomputable def ex619V (φ : Measure ℝ) (c β w : ℝ) : ℝ :=
  (c + β / (1 - β) * ∫ x in Ici w, x ∂φ) / (1 - β * φ.real (Iio w))

/-- LS, Exercise 6.19(c), p. 217: policy evaluation. With `V = ex619V`, the value of the policy
"accept iff `x ≥ w`", `v^π(x) = x/(1 − β)` for `x ≥ w` and `V` otherwise, satisfies
`V = c + β∫v^π dF`; the improved policy accepts iff `x ≥ (1 − β)V`, again a reservation wage. -/
theorem exercise_6_19_c_eval {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (w : ℝ) :
    let V := ex619V φ c β w
    V = c + β * ∫ x, (if w ≤ x then x / (1 - β) else V) ∂φ ∧
      ∀ x, V ≤ x / (1 - β) ↔ (1 - β) * V ≤ x := by
  intro V
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hq : 0 < 1 - β * φ.real (Iio w) := by
    have : φ.real (Iio w) ≤ 1 := measureReal_le_one
    nlinarith
  have hsplit : (fun x => if w ≤ x then x / (1 - β) else V) =
      fun x => (Ici w).indicator (fun x => x / (1 - β)) x + (Iio w).indicator (fun _ => V) x := by
    funext x
    by_cases h : w ≤ x
    · simp [h, Set.indicator]
    · simp [h, Set.indicator, not_le.1 h]
  have hint : ∫ x, (if w ≤ x then x / (1 - β) else V) ∂φ =
      (∫ x in Ici w, x ∂φ) / (1 - β) + φ.real (Iio w) * V := by
    rw [hsplit, integral_add (f := (Ici w).indicator fun x => x / (1 - β))
      (g := (Iio w).indicator fun _ => V) ((hi.div_const _).indicator measurableSet_Ici)
      ((integrable_const V).indicator measurableSet_Iio), integral_indicator measurableSet_Ici,
      integral_indicator measurableSet_Iio, setIntegral_const, integral_div, smul_eq_mul]
  refine ⟨?_, fun x => by rw [le_div_iff₀ hp, mul_comm]⟩
  rw [hint]
  change ex619V φ c β w = c + β * ((∫ x in Ici w, x ∂φ) / (1 - β) + φ.real (Iio w) * ex619V φ c β w)
  rw [ex619V]
  field_simp
  ring

/-- Exercise 6.19: `k(w) = w − f(w) = w − c(1 − β) − β∫max{x, w} dF`. -/
noncomputable def ex619k (φ : Measure ℝ) (c β w : ℝ) : ℝ := w - ffun φ id c β w

theorem ex619_max_split {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (w : ℝ) :
    ∫ x, max x w ∂φ = w * φ.real (Iic w) + ∫ x in Ioi w, x ∂φ := by
  have hs : (fun x => max x w) = fun x => (Iic w).indicator (fun _ => w) x +
      (Ioi w).indicator (fun x => x) x := by
    funext x
    by_cases h : x ≤ w
    · simp [h, Set.indicator]
    · simp [h, Set.indicator, max_eq_left (not_le.1 h).le, not_le.1 h]
  rw [hs, integral_add (f := (Iic w).indicator fun _ => w) (g := (Ioi w).indicator fun x => x)
    ((integrable_const w).indicator measurableSet_Iic)
    (Integrable.indicator hi measurableSet_Ioi), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]

/-- LS, Exercise 6.19(c), p. 217: policy improvement is Newton's method. If `F` has no atom at
`w`, the improved reservation wage `(1 − β)V(w)` equals `w − k(w)/(1 − βF(w))`. -/
theorem exercise_6_19_c_newton {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {w : ℝ} (hw : φ {w} = 0) :
    (1 - β) * ex619V φ c β w = w - ex619k φ c β w / (1 - β * lsCdf φ w) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hF : φ.real (Iio w) = lsCdf φ w := measureReal_congr (Iio_ae_eq_Iic' hw)
  have hI : ∫ x in Ici w, x ∂φ = ∫ x in Ioi w, x ∂φ :=
    setIntegral_congr_set (Ioi_ae_eq_Ici' hw).symm
  have hq : 0 < 1 - β * lsCdf φ w := by
    have : lsCdf φ w ≤ 1 := lsCdf_le_one φ w
    nlinarith
  have hk : ex619k φ c β w = w - (c * (1 - β) + β * (w * lsCdf φ w + ∫ x in Ioi w, x ∂φ)) := by
    rw [ex619k, ffun]
    change w - (c * (1 - β) + β * ∫ x, max x w ∂φ) = _
    rw [ex619_max_split hi w]
    rfl
  rw [ex619V, hF, hI, hk]
  field_simp
  ring

/-- LS, Exercise 6.19(c), p. 217: for nonnegative offers and `t > 0` where `F` is continuous,
`k′(t) = 1 − βF(t)`. -/
theorem ex619_k_deriv {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) (c β : ℝ) {t : ℝ} (ht : 0 < t) (hF : ContinuousAt (lsCdf φ) t) :
    HasDerivAt (ex619k φ c β) (1 - β * lsCdf φ t) t := by
  have he : ex619k φ c β = fun s => s - (c * (1 - β) + β * (s + mcH φ (1 / 2) s)) := by
    funext s
    have hsplit : ∫ x, max x s ∂φ = s + ∫ x, max (x - s) 0 ∂φ := by
      have : (fun x => max x s) = fun x => s + max (x - s) 0 := by
        funext x
        rcases le_total x s with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_left (by linarith)]
          ring
      rw [this, integral_add (integrable_const s) (mc_integrable_posPart hi s)]
      simp
    rw [ex619k, ffun, mcH]
    change s - (c * (1 - β) + β * ∫ x, max x s ∂φ) = _
    rw [hsplit]
    norm_num
  rw [he]
  have hd := mc_h_deriv (β := 1 / 2) hi hnn ht hF
  refine ((hasDerivAt_id' t).sub ((((hasDerivAt_id' t).add hd).const_mul β).const_add
    (c * (1 - β)))).congr_deriv ?_
  norm_num

/-- LS, Exercise 6.19(c), p. 217: local quadratic convergence of policy improvement. For
nonnegative offers, `c > 0` and an `L`-Lipschitz c.d.f. `F`, every `w > 0` satisfies
`|N(w) − w*| ≤ βL/(1 − β) · (w − w*)²`, where `N(w) = w − k(w)/(1 − βF(w))` is the
policy-improvement (Newton) step. -/
theorem exercise_6_19_c {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (hnn : ∀ᵐ x ∂φ, 0 ≤ x) {L : NNReal} (hL : LipschitzWith L (lsCdf φ)) {c : ℝ} (hc : 0 < c)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {w : ℝ} (hw : 0 < w) :
    |w - ex619k φ c β w / (1 - β * lsCdf φ w) - wstar φ hi c hβ0 hβ1| ≤
      β * L / (1 - β) * (w - wstar φ hi c hβ0 hβ1) ^ 2 := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  set ws := wstar φ hi c hβ0 hβ1 with hws
  have hws0 : 0 < ws := by
    have e := eq_6_3_3 hi c hβ0 hβ1
    have : 0 ≤ β / (1 - β) * ∫ x, max (x - ws) 0 ∂φ :=
      mul_nonneg (div_nonneg hβ0 hp.le) (integral_nonneg fun _ => le_max_right _ _)
    linarith
  have hk0 : ex619k φ c β ws = 0 := by rw [ex619k, ex619_fixed hi c hβ0 hβ1, sub_self]
  have hFle : lsCdf φ w ≤ 1 := lsCdf_le_one φ w
  have hq : 1 - β ≤ 1 - β * lsCdf φ w := by nlinarith
  have hq0 : 0 < 1 - β * lsCdf φ w := hp.trans_le hq
  set kw := 1 - β * lsCdf φ w with hkw
  set h : ℝ → ℝ := fun t => ex619k φ c β t - kw * t
  have hpos : ∀ t ∈ uIcc w ws, 0 < t := fun t ht =>
    lt_of_lt_of_le (lt_min hw hws0) ht.1
  have hderiv : ∀ t ∈ uIcc w ws, HasDerivWithinAt h (β * (lsCdf φ w - lsCdf φ t)) (uIcc w ws) t :=
    fun t ht => by
      refine (((ex619_k_deriv hi hnn c β (hpos t ht) hL.continuous.continuousAt).sub
        ((hasDerivAt_id' t).const_mul kw)).congr_deriv ?_).hasDerivWithinAt
      rw [hkw]
      ring
  have hbound : ∀ t ∈ uIcc w ws, ‖β * (lsCdf φ w - lsCdf φ t)‖ ≤ β * L * |ws - w| :=
    fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hβ0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      have h1 := hL.dist_le_mul w t
      rw [Real.dist_eq, Real.dist_eq] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
      rw [abs_sub_comm]
      exact Set.abs_sub_left_of_mem_uIcc ht
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc w ws)
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hnum : w - ex619k φ c β w / kw - ws = (h ws - h w) / kw := by
    simp only [h, hk0]
    field_simp
    ring
  rw [hnum, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have hsq : |ws - w| * |ws - w| = (w - ws) ^ 2 := by
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    ring
  calc |h ws - h w| ≤ β * L * |ws - w| * |ws - w| := hmvt
    _ = β * L * (w - ws) ^ 2 := by rw [mul_assoc, hsq]
    _ = β * L / (1 - β) * (w - ws) ^ 2 * (1 - β) := by field_simp
    _ ≤ β * L / (1 - β) * (w - ws) ^ 2 * kw :=
      mul_le_mul_of_nonneg_left hq (by positivity)

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.13, 6.17, 6.18 and 6.24: assets, two-armed bandits, on-the-job search and human
capital (LS, pp. 212–220)

* Exercise 6.13: the Bellman equations are built from the consumption-savings value
  `C_W(y) = sup_{0 ≤ c ≤ y} {u(c) + v(l) + β∫W(R(y − c)) dH(R)}` (`ex613C`): an employed worker
  at `w` with assets `a` has `max{C_{W_e(·, w)}(a + w) with l = 0, C_{W_u}(a + z) with l = 1}`, a
  previously unemployed worker `∫ max{W_e(a, w), C_{W_u}(a + z)} dF(w)`. The map `W ↦ C_W`
  satisfies Blackwell's conditions: it is monotone (`exercise_6_13_mono`) and discounts,
  `C_{W + k} = C_W + βk` (`exercise_6_13_disc`).
* Exercise 6.17: with last states `(i, I)` on jobs A and B, the value
  `V(i, I) = max{∑ⱼ Aᵢⱼ(w_a(j) + βV(j, I)), ∑_J B_{IJ}(w_b(J) + βV(i, J))}` is the fixed point of
  a `β`-contraction (`ex617_contracting`, `exercise_6_17_a`); for a new worker, `v_a` (never on
  job B) is the fixed point of a `β`-contraction given `V` (`ex617a_contracting`,
  `exercise_6_17_b`); `v_b` is symmetric.
* Exercise 6.18: the continuation value is `V(x′) + π(s)∫(V(μ′) − V(x′))⁺ dF`
  (`exercise_6_18_a`); interior search effort solves `x = βπ′(s)∫(V(μ′) − V(x′))⁺ dF`
  (`exercise_6_18_a_foc`); for increasing `V` an offer `μ′` is accepted iff `μ′ ≥ x′ = G(x, φ)`
  (`exercise_6_18_b`).
* Exercise 6.24: on a finite wage grid with probabilities `f`, the pair (stay values `S(k, i)`,
  values `R(i)` of a period of unemployment) is the fixed point of a `β`-contraction
  (`ex624_contracting`); the employed value is `max{S(k, i), U(i)}` with
  `U(i) = ∑ₖ fₖ max{S(k, i), R(i)}`, the worker quits iff `S(k, i) < U(i)`, and value iteration
  converges from any start with the a-priori error bound (`exercise_6_24`): the algorithm of
  part (c).

Departures. Exercise 6.24 is formalised with a finite set of wage offers (as an algorithm
uses); Exercise 6.13's Bellman equation is formalised through its consumption-savings operator,
with the integrability and boundedness of the continuation values as explicit hypotheses.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology

/-! ## Exercise 6.13 -/

/-- Exercise 6.13: `C_W(y) = sup_{0 ≤ c ≤ y} {u(c) + v_l + β∫W(R(y − c)) dH(R)}`. -/
noncomputable def ex613C (H : Measure ℝ) (u : ℝ → ℝ) (vl β y : ℝ) (W : ℝ → ℝ) : ℝ :=
  ⨆ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, W (R * (y - c)) ∂H

/-- LS, Exercise 6.13, p. 213: the consumption-savings part of the Bellman operator is monotone
in the continuation value. -/
theorem exercise_6_13_mono {H : Measure ℝ} (u : ℝ → ℝ) (vl : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) {y : ℝ}
    (hy : 0 ≤ y) {W W' : ℝ → ℝ} (hW : ∀ x, W x ≤ W' x)
    (hi : ∀ s, Integrable (fun R => W (R * s)) H) (hi' : ∀ s, Integrable (fun R => W' (R * s)) H)
    (hb : BddAbove (range fun c : Icc (0 : ℝ) y => u c + vl + β * ∫ R, W' (R * (y - c)) ∂H)) :
    ex613C H u vl β y W ≤ ex613C H u vl β y W' := by
  have : Nonempty (Icc (0 : ℝ) y) := ⟨⟨0, le_rfl, hy⟩⟩
  exact ciSup_mono hb fun c => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (integral_mono (hi _) (hi' _) fun R => hW _) hβ0)

/-- LS, Exercise 6.13, p. 213: discounting, `C_{W + k} = C_W + βk`, for a probability law `H` of
returns. -/
theorem exercise_6_13_disc {H : Measure ℝ} [IsProbabilityMeasure H] (u : ℝ → ℝ) (vl β : ℝ)
    {y : ℝ} (hy : 0 ≤ y) {W : ℝ → ℝ} (hi : ∀ s, Integrable (fun R => W (R * s)) H) (k : ℝ)
    (hb : BddAbove (range fun c : Icc (0 : ℝ) y => u c + vl + β * ∫ R, W (R * (y - c)) ∂H)) :
    ex613C H u vl β y (fun x => W x + k) = ex613C H u vl β y W + β * k := by
  have : Nonempty (Icc (0 : ℝ) y) := ⟨⟨0, le_rfl, hy⟩⟩
  have hterm : ∀ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, (W (R * (y - c)) + k) ∂H =
      (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k := fun c => by
    rw [integral_add (hi _) (integrable_const k)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [ex613C, ex613C]
  simp_rw [hterm]
  have hb' : BddAbove (range fun c : Icc (0 : ℝ) y =>
      (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨M + β * k, by
      rintro _ ⟨c, rfl⟩
      exact add_le_add (hM ⟨c, rfl⟩) le_rfl⟩
  refine le_antisymm (ciSup_le fun c => add_le_add (le_ciSup hb c) le_rfl) ?_
  have : (⨆ c : Icc (0 : ℝ) y, u c + vl + β * ∫ R, W (R * (y - c)) ∂H) ≤
      (⨆ c : Icc (0 : ℝ) y, (u c + vl + β * ∫ R, W (R * (y - c)) ∂H) + β * k) - β * k :=
    ciSup_le fun c => le_sub_iff_add_le.2 (le_ciSup hb' c)
  linarith

/-! ## Exercise 6.17 -/

/-- A stochastic row averages functions `β`-Lipschitzly. -/
theorem ex617_row {n : ℕ} {p : Fin n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    (r f f' : Fin n → ℝ) {β d : ℝ} (hβ0 : 0 ≤ β) (hd : ∀ j, |f j - f' j| ≤ d) :
    |∑ j, p j * (r j + β * f j) - ∑ j, p j * (r j + β * f' j)| ≤ β * d := by
  rw [← Finset.sum_sub_distrib]
  have e : ∀ j, p j * (r j + β * f j) - p j * (r j + β * f' j) = β * (p j * (f j - f' j)) :=
    fun j => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ0
  calc ∑ j, |p j * (f j - f' j)| ≤ ∑ j, p j * d := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hp0 j)]
        exact mul_le_mul_of_nonneg_left (hd j) (hp0 j)
    _ = d := by rw [← Finset.sum_mul, hp1, one_mul]

/-- Exercise 6.17: the two-armed bandit Bellman map on last states `(i, I)`. -/
noncomputable def ex617T {n : ℕ} (wa wb : Fin n → ℝ) (A B : Fin n → Fin n → ℝ) (β : ℝ)
    (V : Fin n × Fin n → ℝ) (q : Fin n × Fin n) : ℝ :=
  max (∑ j, A q.1 j * (wa j + β * V (j, q.2))) (∑ J, B q.2 J * (wb J + β * V (q.1, J)))

/-- LS, Exercise 6.17(a), p. 215: for stochastic matrices `A`, `B` the bandit Bellman map is a
`β`-contraction. -/
theorem ex617_contracting {n : ℕ} (wa wb : Fin n → ℝ) {A B : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (hB0 : ∀ i j, 0 ≤ B i j)
    (hB1 : ∀ i, ∑ j, B i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex617T wa wb A B β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun q => ?_
  rw [Real.dist_eq, ex617T, ex617T]
  have hd : ∀ q', |V q' - V' q'| ≤ dist V V' := fun q' => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist V V' q'
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (ex617_row (hA0 q.1) (hA1 q.1) wa _ _ hβ0 fun j => hd _)
    (ex617_row (hB0 q.2) (hB1 q.2) wb _ _ hβ0 fun J => hd _))

/-- LS, Exercise 6.17(a), p. 215: the value `V` of a worker who has worked both jobs is the
unique solution of `V(i, I) = max{∑ⱼ Aᵢⱼ(w_a(j) + βV(j, I)), ∑_J B_{IJ}(w_b(J) + βV(i, J))}`. -/
theorem exercise_6_17_a {n : ℕ} (wa wb : Fin n → ℝ) {A B : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (hB0 : ∀ i j, 0 ≤ B i j)
    (hB1 : ∀ i, ∑ j, B i j = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let V := ContractingWith.fixedPoint _ (ex617_contracting wa wb hA0 hA1 hB0 hB1 hβ0 hβ1)
    (∀ i I, V (i, I) = max (∑ j, A i j * (wa j + β * V (j, I)))
      (∑ J, B I J * (wb J + β * V (i, J)))) ∧ ∀ V', ex617T wa wb A B β V' = V' → V' = V := by
  intro V
  have h := ContractingWith.fixedPoint_isFixedPt (ex617_contracting wa wb hA0 hA1 hB0 hB1 hβ0 hβ1)
  exact ⟨fun i I => (congrFun h (i, I)).symm, fun V' h' => ContractingWith.fixedPoint_unique _ h'⟩

/-- Exercise 6.17(b): the map for `v_a`, a worker last in state `i` on job A who has never
worked job B. -/
noncomputable def ex617Ta {n : ℕ} (wa wb : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (πb : Fin n → ℝ)
    (β : ℝ) (V : Fin n × Fin n → ℝ) (va : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (∑ j, A i j * (wa j + β * va j)) (∑ J, πb J * (wb J + β * V (i, J)))

/-- LS, Exercise 6.17(b), p. 216: given `V`, the map for `v_a` is a `β`-contraction. -/
theorem ex617a_contracting {n : ℕ} (wa wb : Fin n → ℝ) {A : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (πb : Fin n → ℝ)
    (V : Fin n × Fin n → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex617Ta wa wb A πb β V) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, ex617Ta, ex617Ta]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (ex617_row (hA0 i) (hA1 i) wa _ _ hβ0 fun j => ?_) (by simp [mul_nonneg hβ0 dist_nonneg]))
  rw [← Real.dist_eq]
  exact dist_le_pi_dist v v' j

/-- LS, Exercise 6.17(b), p. 216: a new worker's value `v_a` is the unique solution of
`v_a(i) = max{∑ⱼ Aᵢⱼ(w_a(j) + βv_a(j)), ∑_J π_b(J)(w_b(J) + βV(i, J))}`; symmetrically for
`v_b`, and the new worker chooses
`max{∑ᵢ π_a(i)(w_a(i) + βv_a(i)), ∑_I π_b(I)(w_b(I) + βv_b(I))}`. -/
theorem exercise_6_17_b {n : ℕ} (wa wb : Fin n → ℝ) {A : Fin n → Fin n → ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (πb : Fin n → ℝ)
    (V : Fin n × Fin n → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let va := ContractingWith.fixedPoint _ (ex617a_contracting wa wb hA0 hA1 πb V hβ0 hβ1)
    (∀ i, va i = max (∑ j, A i j * (wa j + β * va j)) (∑ J, πb J * (wb J + β * V (i, J)))) ∧
      ∀ v, ex617Ta wa wb A πb β V v = v → v = va := by
  intro va
  have h := ContractingWith.fixedPoint_isFixedPt (ex617a_contracting wa wb hA0 hA1 πb V hβ0 hβ1)
  exact ⟨fun i => (congrFun h i).symm, fun v h' => ContractingWith.fixedPoint_unique _ h'⟩

/-! ## Exercise 6.18 -/

/-- LS, Exercise 6.18(a), p. 216: with `x′ = G(x, φ)` and offer probability `π(s)`, the
continuation value in the Bellman equation
`V(x) = max_{φ, s} {x(1 − φ − s) + β[π(s)∫max{V(μ′), V(x′)} dF + (1 − π(s))V(x′)]}` equals
`V(x′) + π(s)∫(V(μ′) − V(x′))⁺ dF`: the option value of search. -/
theorem exercise_6_18_a {F : Measure ℝ} [IsProbabilityMeasure F] {V : ℝ → ℝ}
    (hV : Integrable V F) (p x' : ℝ) :
    p * ∫ μ', max (V μ') (V x') ∂F + (1 - p) * V x' = V x' + p * ∫ μ', max (V μ' - V x') 0 ∂F := by
  have e : ∀ μ', max (V μ') (V x') = V x' + max (V μ' - V x') 0 := fun μ' => by
    rcases le_total (V μ') (V x') with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  simp_rw [e]
  rw [integral_add (f := fun _ => V x') (g := fun μ' => max (V μ' - V x') 0) (integrable_const _)
    ((hV.sub (integrable_const _)).sup (integrable_const 0))]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- LS, Exercise 6.18(a), p. 216: at an interior optimum the search effort `s` (forgone output
`x s`) satisfies `x = βπ′(s) S`, `S = ∫(V(μ′) − V(x′))⁺ dF`. -/
theorem exercise_6_18_a_foc {π' dπ : ℝ → ℝ} (hπ : ∀ s, HasDerivAt π' (dπ s) s) {x β S K s₀ : ℝ}
    (hmax : IsLocalMax (fun s => -(x * s) + K + β * (π' s * S)) s₀) : x = β * (dπ s₀ * S) := by
  have hd : HasDerivAt (fun s => -(x * s) + K + β * (π' s * S)) (-(x * 1) + 0 + β * (dπ s₀ * S))
      s₀ :=
    ((((hasDerivAt_id' s₀).const_mul x).neg.add (hasDerivAt_const s₀ K))).add
      (((hπ s₀).mul_const S).const_mul β)
  have := hmax.hasDerivAt_eq_zero hd
  linarith

/-- LS, Exercise 6.18(b), p. 216: a new offer `μ′` is accepted iff `V(μ′) ≥ V(x′)`; if `V` is
strictly increasing this is the reservation rule `μ′ ≥ x′ = G(x, φ)`: switch iff the new match
starts with more job-specific capital than the current job will have. -/
theorem exercise_6_18_b {V : ℝ → ℝ} (hV : StrictMono V) (μ' x' : ℝ) : V x' ≤ V μ' ↔ x' ≤ μ' :=
  hV.le_iff_le

/-! ## Exercise 6.24 -/

/-- Exercise 6.24: the value of quitting with human capital `i`,
`U(i) = ∑ₖ fₖ max{S(k, i), R(i)}`. -/
noncomputable def ex624U {m n : ℕ} (f : Fin m → ℝ) (S : Fin m × Fin n → ℝ) (R : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  ∑ k, f k * max (S (k, i)) (R i)

/-- Exercise 6.24: the Bellman map on (stay values `S(k, i)`, values `R(i)` of a period of
unemployment): `S(k, i) = wₖhᵢ + β∑ⱼ Hᵉᵢⱼ max{S(k, j), U(j)}`,
`R(i) = c + β∑ⱼ Hᵘᵢⱼ U(j)`. -/
noncomputable def ex624T {m n : ℕ} (w : Fin m → ℝ) (f : Fin m → ℝ) (hl : Fin n → ℝ)
    (He Hu : Fin n → Fin n → ℝ) (c β : ℝ) (X : (Fin m × Fin n → ℝ) × (Fin n → ℝ)) :
    (Fin m × Fin n → ℝ) × (Fin n → ℝ) :=
  (fun q => w q.1 * hl q.2 + β * ∑ j, He q.2 j * max (X.1 (q.1, j)) (ex624U f X.1 X.2 j),
    fun i => c + β * ∑ j, Hu i j * ex624U f X.1 X.2 j)

theorem ex624U_lip {m n : ℕ} {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hf1 : ∑ k, f k = 1)
    (X X' : (Fin m × Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    |ex624U f X.1 X.2 j - ex624U f X'.1 X'.2 j| ≤ dist X X' := by
  have hX : dist X X' = max (dist X.1 X'.1) (dist X.2 X'.2) := Prod.dist_eq
  have h := ex617_row (β := 1) (d := dist X X') hf0 hf1 (fun _ => 0)
    (fun k => max (X.1 (k, j)) (X.2 j)) (fun k => max (X'.1 (k, j)) (X'.2 j)) zero_le_one
    fun k => (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist X.1 X'.1 (k, j)).trans ((le_max_left _ _).trans hX.ge)) (by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist X.2 X'.2 j).trans ((le_max_right _ _).trans hX.ge)))
  simpa [ex624U] using h

/-- LS, Exercise 6.24(c), p. 220: for stochastic `Hᵉ`, `Hᵘ` and offer probabilities `f`, the
Bellman map is a `β`-contraction. -/
theorem ex624_contracting {m n : ℕ} (w : Fin m → ℝ) {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∑ k, f k = 1) (hl : Fin n → ℝ) {He Hu : Fin n → Fin n → ℝ}
    (hHe0 : ∀ i j, 0 ≤ He i j) (hHe1 : ∀ i, ∑ j, He i j = 1) (hHu0 : ∀ i j, 0 ≤ Hu i j)
    (hHu1 : ∀ i, ∑ j, Hu i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ContractingWith ⟨β, hβ0⟩ (ex624T w f hl He Hu c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun X X' => ?_⟩
  change dist (ex624T w f hl He Hu c β X) (ex624T w f hl He Hu c β X') ≤ β * dist X X'
  rw [Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun q => ?_)
    ((dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_)
  · rw [Real.dist_eq]
    have hrow := ex617_row (d := dist X X') (hHe0 q.2) (hHe1 q.2) (fun _ => 0)
      (fun j => max (X.1 (q.1, j)) (ex624U f X.1 X.2 j))
      (fun j => max (X'.1 (q.1, j)) (ex624U f X'.1 X'.2 j)) hβ0 fun j =>
        (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist X.1 X'.1 (q.1, j)).trans ((le_max_left _ _).trans
            (Prod.dist_eq (x := X) (y := X')).ge)) (ex624U_lip hf0 hf1 X X' j))
    refine le_trans (le_of_eq ?_) hrow
    simp only [ex624T, zero_add]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Real.dist_eq]
    have hrow := ex617_row (d := dist X X') (hHu0 i) (hHu1 i) (fun _ => 0)
      (fun j => ex624U f X.1 X.2 j) (fun j => ex624U f X'.1 X'.2 j) hβ0
      fun j => ex624U_lip hf0 hf1 X X' j
    refine le_trans (le_of_eq ?_) hrow
    simp only [ex624T, zero_add]
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 6.24, p. 220: with `(S, R)` the fixed point, the employed value
`E(k, i) = max{S(k, i), U(i)}` satisfies `E(k, i) = max{wₖhᵢ + β∑ⱼ Hᵉᵢⱼ E(k, j), U(i)}` and the
quit value `U(i) = ∑ₖ fₖ max{S(k, i), c + β∑ⱼ Hᵘᵢⱼ U(j)}`; an employed worker quits iff
`S(k, i) < U(i)`. Value iteration from any `X₀` converges to the fixed point, with
`dist(Tⁿ X₀, X*) ≤ dist(X₀, T X₀) βⁿ/(1 − β)` (part c). -/
theorem exercise_6_24 {m n : ℕ} (w : Fin m → ℝ) {f : Fin m → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∑ k, f k = 1) (hl : Fin n → ℝ) {He Hu : Fin n → Fin n → ℝ}
    (hHe0 : ∀ i j, 0 ≤ He i j) (hHe1 : ∀ i, ∑ j, He i j = 1) (hHu0 : ∀ i j, 0 ≤ Hu i j)
    (hHu1 : ∀ i, ∑ j, Hu i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let hT := ex624_contracting w hf0 hf1 hl hHe0 hHe1 hHu0 hHu1 c hβ0 hβ1
    let X := ContractingWith.fixedPoint _ hT
    let U := ex624U f X.1 X.2
    let E := fun q : Fin m × Fin n => max (X.1 q) (U q.2)
    (∀ k i, E (k, i) = max (w k * hl i + β * ∑ j, He i j * E (k, j)) (U i)) ∧
      (∀ i, U i = ∑ k, f k * max (X.1 (k, i)) (c + β * ∑ j, Hu i j * U j)) ∧
      (∀ X₀, Tendsto (fun N => (ex624T w f hl He Hu c β)^[N] X₀) atTop (𝓝 X)) ∧
      ∀ X₀ N, dist ((ex624T w f hl He Hu c β)^[N] X₀) X ≤
        dist X₀ (ex624T w f hl He Hu c β X₀) * β ^ N / (1 - β) := by
  intro hT X U E
  have hfix : ex624T w f hl He Hu c β X = X := ContractingWith.fixedPoint_isFixedPt hT
  have h1 : ∀ q, X.1 q = w q.1 * hl q.2 + β * ∑ j, He q.2 j * max (X.1 (q.1, j)) (U j) :=
    fun q => by
      conv_lhs => rw [← hfix]
      rfl
  have h2 : ∀ i, X.2 i = c + β * ∑ j, Hu i j * U j := fun i => by
    conv_lhs => rw [← hfix]
    rfl
  refine ⟨fun k i => ?_, fun i => ?_, fun X₀ => hT.tendsto_iterate_fixedPoint X₀,
    fun X₀ N => hT.apriori_dist_iterate_fixedPoint_le X₀ N⟩
  · simp only [E]
    rw [← h1 (k, i)]
  · change ∑ k, f k * max (X.1 (k, i)) (X.2 i) = _
    rw [h2 i]

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.20 and 6.21: offer laws with atoms, and searching for the lowest price
(LS, pp. 217–218)

* Exercise 6.20: `F_α` is the law of `T_α(u)`, `u` uniform on `(0, B]`, where `T_α` sends
  `u ≤ αB` to `0`, `u ≥ B − αB` to `B` and keeps the middle (`ex620Law`); its c.d.f. is the
  book's `F_α` (`exercise_6_20_cdf`), and `F₀` is the uniform c.d.f. `w/B`
  (`ex620_uniform_cdf`). (a) The worker's Bellman equation and its time-invariant reservation
  wage (`exercise_6_20_a`). (b) For every `α ∈ [0, 1/2)`, in particular `α = 0.3`, the option
  values `∫(x − w)⁺ dF_α` dominate those of the uniform, by reflecting `u ↦ B − u` and convexity
  (`ex620_posPart_le`), so the `α`-worker has the (weakly) higher reservation wage
  (`exercise_6_20_b`).
* Exercise 6.21: with search cost `c > 0` per draw, the expected total cost `V` solves
  `V = c + ∫ min{p, V} dF` iff `c = ∫(V − p)⁺ dF` (`exercise_6_21_a`); this has a unique root
  `p̃` (`exercise_6_21_exists`, `exercise_6_21_unique`): buy at the first price `≤ p̃`; and
  `c = ∫_{B̲}^{p̃} F(p) dp` (`exercise_6_21_cdf`). (b) The expected price plus expected search
  costs, `(c + ∫_{p ≤ p̃} p dF)/F(p̃)`, equals `p̃` (`exercise_6_21_b`).

Not formalised: Exercise 6.20(c) asks which type one would *expect* to find a job more quickly;
the acceptance probabilities `1 − F_α(w̄_α⁻)` are not ordered without further parameter values.
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (hstar wstar)

/-! ## Exercise 6.20 -/

/-- The uniform law on `(0, B]`. -/
noncomputable def ex620U (B : ℝ) : Measure ℝ := ENNReal.ofReal (1 / B) • volume.restrict (Ioc 0 B)

theorem ex620U_prob {B : ℝ} (hB : 0 < B) : IsProbabilityMeasure (ex620U B) := ⟨by
  rw [ex620U, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    one_div_mul_cancel hB.ne', ENNReal.ofReal_one]⟩

theorem ex620U_integral {B : ℝ} (hB : 0 < B) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ex620U B) = 1 / B * ∫ x in (0)..B, f x := by
  rw [ex620U, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le hB.le]

/-- Exercise 6.20: `T_α(u) = 0` for `u ≤ αB`, `u` for `αB < u < B − αB`, `B` otherwise. -/
noncomputable def ex620T (α B u : ℝ) : ℝ := if u ≤ α * B then 0 else if u < B - α * B then u else B

theorem ex620T_measurable (α B : ℝ) : Measurable (ex620T α B) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_id
      measurable_const)

theorem ex620T_mono {α B : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hB : 0 < B) :
    Monotone (ex620T α B) := fun x y hxy => by
  have h0 : 0 ≤ α * B := mul_nonneg hα0 hB.le
  have h1 : α * B < B - α * B := by nlinarith
  unfold ex620T
  split_ifs <;> linarith

theorem ex620T_bound {α B : ℝ} (hα0 : 0 ≤ α) (hB : 0 < B) (u : ℝ) : |ex620T α B u| ≤ B := by
  have h0 : 0 ≤ α * B := mul_nonneg hα0 hB.le
  unfold ex620T
  split_ifs with h1 h2
  · simp [hB.le]
  · rw [abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos hB]

/-- Exercise 6.20: the offer law `F_α`, the law of `T_α(u)` for `u` uniform on `(0, B]`. -/
noncomputable def ex620Law (α B : ℝ) : Measure ℝ := (ex620U B).map (ex620T α B)

theorem ex620Law_integral {α B : ℝ} (hB : 0 < B) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(ex620Law α B) = 1 / B * ∫ u in (0)..B, f (ex620T α B u) := by
  rw [ex620Law, integral_map (ex620T_measurable α B).aemeasurable hf.aestronglyMeasurable,
    ex620U_integral hB]

theorem ex620Law_integrable {α B : ℝ} (hα0 : 0 ≤ α) (hB : 0 < B) :
    Integrable id (ex620Law α B) := by
  have := ex620U_prob hB
  refine (integrable_map_measure aestronglyMeasurable_id
    (ex620T_measurable α B).aemeasurable).2 ?_
  exact Integrable.of_bound (ex620T_measurable α B).aestronglyMeasurable B
    (Eventually.of_forall fun u => ex620T_bound hα0 hB u)

theorem ex620_vol {B a : ℝ} (hB : 0 < B) (s : Set ℝ) (hs : MeasurableSet s)
    (h : s ∩ Ioc 0 B = Ioc 0 a) :
    lsCdf ((ex620U B).map id) 0 = lsCdf ((ex620U B).map id) 0 ∧
      (ex620U B) s = ENNReal.ofReal (a / B) := by
  refine ⟨rfl, ?_⟩
  rw [ex620U, Measure.smul_apply, Measure.restrict_apply hs, h, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- LS, Exercise 6.20, p. 217: the law of `T_α(u)` has the book's c.d.f.: `F_α(w) = α` on
`[0, αB]`, `w/B` on `(αB, B − αB)`, `1 − α` on `[B − αB, B)` and `1` at `B`. -/
theorem exercise_6_20_cdf {α B : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hB : 0 < B) :
    (∀ w, 0 ≤ w → w ≤ α * B → lsCdf (ex620Law α B) w = α) ∧
      (∀ w, α * B < w → w < B - α * B → lsCdf (ex620Law α B) w = w / B) ∧
      (∀ w, B - α * B ≤ w → w < B → lsCdf (ex620Law α B) w = 1 - α) ∧
      lsCdf (ex620Law α B) B = 1 := by
  have h0 : 0 ≤ α * B := mul_nonneg hα0 hB.le
  have h1 : α * B < B - α * B := by nlinarith
  have hpre : ∀ w, MeasurableSet (ex620T α B ⁻¹' Iic w) := fun w =>
    ex620T_measurable α B measurableSet_Iic
  have key : ∀ w a, 0 ≤ a → ex620T α B ⁻¹' Iic w ∩ Ioc 0 B = Ioc 0 a →
      lsCdf (ex620Law α B) w = a / B := fun w a ha h => by
    rw [lsCdf, measureReal_def, ex620Law, Measure.map_apply (ex620T_measurable α B)
      measurableSet_Iic, (ex620_vol hB _ (hpre w) h).2, ENNReal.toReal_ofReal (by positivity)]
  have hI : ∀ w a, ex620T α B ⁻¹' Iic w ∩ Ioc 0 B = Ioo 0 a → 0 ≤ a →
      lsCdf (ex620Law α B) w = a / B := fun w a h ha => by
    rw [lsCdf, measureReal_def, ex620Law, Measure.map_apply (ex620T_measurable α B)
      measurableSet_Iic, ex620U, Measure.smul_apply, Measure.restrict_apply (hpre w), h,
      Real.volume_Ioo, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  refine ⟨fun w hw hwa => ?_, fun w hw1 hw2 => ?_, fun w hw1 hw2 => ?_, ?_⟩
  · rw [key w (α * B) h0, mul_div_cancel_right₀ _ hB.ne']
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, ex620T]
    constructor
    · rintro ⟨h, hu0, huB⟩
      refine ⟨hu0, ?_⟩
      by_contra hc
      have hc' : α * B < u := not_le.1 hc
      by_cases h2 : u < B - α * B
      · simp only [hc, h2, ↓reduceIte] at h
        linarith
      · simp only [hc, h2, ↓reduceIte] at h
        linarith
    · rintro ⟨hu0, hua⟩
      refine ⟨?_, hu0, by linarith⟩
      simp only [hua, ↓reduceIte]
      exact hw
  · rw [key w w (by linarith)]
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, ex620T]
    constructor
    · rintro ⟨h, hu0, huB⟩
      refine ⟨hu0, ?_⟩
      by_cases ha : u ≤ α * B
      · linarith
      by_cases h2 : u < B - α * B
      · simp only [ha, h2, ↓reduceIte] at h
        exact h
      · simp only [ha, h2, ↓reduceIte] at h
        linarith
    · rintro ⟨hu0, huw⟩
      refine ⟨?_, hu0, by linarith⟩
      by_cases ha : u ≤ α * B
      · simp only [ha, ↓reduceIte]
        linarith
      · have h2 : u < B - α * B := by linarith
        simp only [ha, h2, ↓reduceIte]
        exact huw
  · rw [hI w (B - α * B) ?_ (by linarith)]
    · field_simp
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo, ex620T]
    constructor
    · rintro ⟨h, hu0, huB⟩
      refine ⟨hu0, ?_⟩
      by_contra hc
      have ha : ¬ u ≤ α * B := by linarith [not_lt.1 hc]
      simp only [ha, hc, ↓reduceIte] at h
      linarith
    · rintro ⟨hu0, hub⟩
      refine ⟨?_, hu0, by linarith⟩
      by_cases ha : u ≤ α * B
      · simp only [ha, ↓reduceIte]
        linarith
      · simp only [ha, hub, ↓reduceIte]
        linarith
  · rw [key B B hB.le, div_self hB.ne']
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, ex620T]
    constructor
    · rintro ⟨_, hu⟩
      exact hu
    · rintro ⟨hu0, huB⟩
      refine ⟨?_, hu0, huB⟩
      split_ifs <;> linarith

/-- LS, Exercise 6.20, p. 217: `F₀` is the uniform c.d.f. `w/B` on `[0, B]`. -/
theorem ex620_uniform_cdf {B : ℝ} (hB : 0 < B) {w : ℝ} (hw0 : 0 ≤ w) (hwB : w ≤ B) :
    lsCdf (ex620U B) w = w / B := by
  have hs : Iic w ∩ Ioc 0 B = Ioc 0 w := by
    ext u
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨h, hu, _⟩
      exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩
      exact ⟨h, hu, h.trans hwB⟩
  rw [lsCdf, measureReal_def, (ex620_vol hB (Iic w) measurableSet_Iic hs).2,
    ENNReal.toReal_ofReal (by positivity)]

/-- LS, Exercise 6.20(a), p. 218: the Bellman equation `v(w) = max{w/(1 − β), c + β∫v dF_α}`
and its time-invariant reservation wage. -/
theorem exercise_6_20_a {α B : ℝ} (hα0 : 0 ≤ α) (hB : 0 < B) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) [IsProbabilityMeasure (ex620Law α B)] :
    (∀ w, mcVal _ (ex620Law_integrable hα0 hB) c hβ0 hβ1 w = max (w / (1 - β))
      (c + β * ∫ x, mcVal _ (ex620Law_integrable hα0 hB) c hβ0 hβ1 x ∂(ex620Law α B))) ∧
    ∀ w ≥ wstar _ (ex620Law_integrable hα0 hB) c hβ0 hβ1,
      mcVal _ (ex620Law_integrable hα0 hB) c hβ0 hβ1 w = w / (1 - β) :=
  ⟨eq_6_3_1 _ c hβ0 hβ1, (eq_6_3_2 _ c hβ0 hβ1).2⟩

/-- For `0 ≤ u ≤ B`: `(u − w)⁺ + (B − u − w)⁺ ≤ (0 − w)⁺ + (B − w)⁺` (convexity). -/
theorem ex620_key {u B : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) (w : ℝ) :
    max (u - w) 0 + max (B - u - w) 0 ≤ max (0 - w) 0 + max (B - w) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

/-- LS, Exercise 6.20(b), p. 218: for `α ∈ [0, 1/2)`, `∫(x − w)⁺ dF_α ≥ ∫(x − w)⁺ dF₀`. -/
theorem ex620_posPart_le {α B : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hB : 0 < B) (w : ℝ) :
    ∫ x, max (x - w) 0 ∂(ex620U B) ≤ ∫ x, max (x - w) 0 ∂(ex620Law α B) := by
  have h0 : 0 ≤ α * B := mul_nonneg hα0 hB.le
  have h1 : α * B < B - α * B := by nlinarith
  rw [ex620U_integral hB, ex620Law_integral (f := fun x => max (x - w) 0) hB
    ((measurable_id.sub_const w).max measurable_const)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set g : ℝ → ℝ := fun u => max (ex620T α B u - w) 0
  set h : ℝ → ℝ := fun u => max (u - w) 0
  have hgm : Monotone g := fun x y hxy =>
    max_le_max (by linarith [ex620T_mono hα0 hα hB hxy]) le_rfl
  have hhm : Monotone h := fun x y hxy => max_le_max (by linarith) le_rfl
  have hgi : IntervalIntegrable g volume 0 B := hgm.intervalIntegrable
  have hhi : IntervalIntegrable h volume 0 B := hhm.intervalIntegrable
  have hgri : IntervalIntegrable (fun u => g (B - u)) volume 0 B :=
    (hgm.comp_antitone fun x y hxy => by linarith).intervalIntegrable
  have hhri : IntervalIntegrable (fun u => h (B - u)) volume 0 B :=
    (hhm.comp_antitone fun x y hxy => by linarith).intervalIntegrable
  have rg : ∫ u in (0)..B, g (B - u) = ∫ u in (0)..B, g u := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have rh : ∫ u in (0)..B, h (B - u) = ∫ u in (0)..B, h u := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hpt : ∀ u ∈ Icc 0 B, h u + h (B - u) ≤ g u + g (B - u) := fun u hu => by
    have k := ex620_key hu.1 hu.2 w
    simp only [g, h, ex620T]
    split_ifs <;> linarith
  have := intervalIntegral.integral_mono_on hB.le (hhi.add hhri) (hgi.add hgri) hpt
  rw [intervalIntegral.integral_add hhi hhri, intervalIntegral.integral_add hgi hgri, rg, rh]
    at this
  change ∫ u in (0)..B, h u ≤ ∫ u in (0)..B, g u
  linarith

/-- LS, Exercise 6.20(b), p. 218: the worker of type `α ∈ [0, 1/2)` (e.g. `α = 0.3`) has a
reservation wage at least that of the type `α = 0` (uniform offers): `F_α` is a mean-preserving
spread of `F₀`. -/
theorem exercise_6_20_b {α B : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hB : 0 < B) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) [IsProbabilityMeasure (ex620U B)]
    [IsProbabilityMeasure (ex620Law α B)] (hiU : Integrable id (ex620U B)) :
    wstar (ex620U B) hiU c hβ0 hβ1 ≤ wstar _ (ex620Law_integrable hα0 hB) c hβ0 hβ1 :=
  ex_wstar_le_of_posPart_le _ _ c hβ0 hβ1 fun w _ => ex620_posPart_le hα0 hα hB w

/-! ## Exercise 6.21 -/

/-- LS, Exercise 6.21(a), p. 218: the expected total cost `V` of a buyer who searches at cost
`c` per draw and buys at the first price `p ≤ V` solves `V = c + ∫ min{p, V} dF` iff
`c = ∫(V − p)⁺ dF`. -/
theorem exercise_6_21_a {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    (c V : ℝ) : V = c + ∫ p, min p V ∂φ ↔ c = ∫ p, max (V - p) 0 ∂φ := by
  have hid : Integrable (fun p : ℝ => p) φ := hi
  have hI : ∀ K, Integrable (fun p => max (K - p) 0) φ := fun K =>
    ((integrable_const K).sub hid).sup (integrable_const 0)
  have hS : ∀ K, Integrable (fun p => K - p) φ := fun K => (integrable_const K).sub hid
  have e : ∀ p, min p V = V - max (V - p) 0 := fun p => by
    rcases le_total p V with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  simp_rw [e]
  rw [integral_sub (integrable_const V) (hI V)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  constructor <;> intro h <;> linarith

theorem ex621_lip {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ) (V V' : ℝ) :
    |∫ p, max (V - p) 0 ∂φ - ∫ p, max (V' - p) 0 ∂φ| ≤ |V - V'| := by
  have hid : Integrable (fun p : ℝ => p) φ := hi
  have hI : ∀ K, Integrable (fun p => max (K - p) 0) φ := fun K =>
    ((integrable_const K).sub hid).sup (integrable_const 0)
  have hS : ∀ K, Integrable (fun p => K - p) φ := fun K => (integrable_const K).sub hid
  refine ex_abs_integral_sub_le (hI V) (hI V') fun p => ?_
  refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
  ring_nf

/-- LS, Exercise 6.21(a), p. 218: for prices in `[B̲, B̄]` and `c > 0` there is a reservation
price `p̃ ∈ [B̲, B̲ + c + Ep]` with `c = ∫(p̃ − p)⁺ dF`. -/
theorem exercise_6_21_exists {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {Bl : ℝ} (hBl : ∀ᵐ p ∂φ, Bl ≤ p) {c : ℝ} (hc : 0 < c) :
    ∃ pt ∈ Icc Bl (c + ∫ p, p ∂φ), c = ∫ p, max (pt - p) 0 ∂φ := by
  have hcont : Continuous fun V => ∫ p, max (V - p) 0 ∂φ :=
    (LipschitzWith.of_dist_le_mul fun V V' => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact ex621_lip hi V V').continuous
  have hE : Bl ≤ ∫ p, p ∂φ := by
    have := integral_mono_ae (integrable_const Bl) hi hBl
    simpa using this
  have hlo : ∫ p, max (Bl - p) 0 ∂φ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [hBl] with p hp using max_eq_right (by linarith))]
    simp
  have hid : Integrable (fun p : ℝ => p) φ := hi
  have hI : ∀ K, Integrable (fun p => max (K - p) 0) φ := fun K =>
    ((integrable_const K).sub hid).sup (integrable_const 0)
  have hS : ∀ K, Integrable (fun p => K - p) φ := fun K => (integrable_const K).sub hid
  have hhi : c ≤ ∫ p, max (c + ∫ q, q ∂φ - p) 0 ∂φ := by
    have := integral_mono (hS (c + ∫ q, q ∂φ)) (hI (c + ∫ q, q ∂φ)) fun p =>
        le_max_left (c + ∫ q, q ∂φ - p) 0
    rw [integral_sub (integrable_const _) hid] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    change c ≤ _
    linarith
  obtain ⟨pt, hpt, h⟩ := intermediate_value_Icc (by linarith) hcont.continuousOn
    (show c ∈ Icc (∫ p, max (Bl - p) 0 ∂φ) (∫ p, max (c + ∫ q, q ∂φ - p) 0 ∂φ) from
      ⟨by rw [hlo]; exact hc.le, hhi⟩)
  exact ⟨pt, hpt, h.symm⟩

/-- LS, Exercise 6.21(a), p. 218: for `c > 0` the reservation price is unique. -/
theorem exercise_6_21_unique {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {c : ℝ} (hc : 0 < c) {V V' : ℝ} (h : c = ∫ p, max (V - p) 0 ∂φ)
    (h' : c = ∫ p, max (V' - p) 0 ∂φ) : V = V' := by
  have hI : ∀ V, Integrable (fun p => max (V - p) 0) φ := fun V =>
    ((integrable_const V).sub hi).sup (integrable_const 0)
  have hgap : ∀ a b : ℝ, a < b → c = ∫ p, max (a - p) 0 ∂φ →
      ∫ p, max (a - p) 0 ∂φ < ∫ p, max (b - p) 0 ∂φ := fun a b hab ha => by
    have hle : ∀ p, max (a - p) 0 ≤ max (b - p) 0 := fun p => max_le_max (by linarith) le_rfl
    have hlt : ∀ p, 0 < max (a - p) 0 → max (a - p) 0 < max (b - p) 0 := fun p hp => by
      have hap : 0 < a - p := by
        by_contra hn
        rw [max_eq_right (not_lt.1 hn)] at hp
        exact lt_irrefl 0 hp
      rw [max_eq_left hap.le]
      exact lt_max_of_lt_left (by linarith)
    by_contra hn
    have heq : ∫ p, max (b - p) 0 ∂φ - ∫ p, max (a - p) 0 ∂φ = 0 :=
      le_antisymm (by linarith [not_lt.1 hn]) (sub_nonneg.2 (integral_mono (hI a) (hI b) hle))
    rw [← integral_sub (hI b) (hI a)] at heq
    have hz := (integral_eq_zero_iff_of_nonneg (fun p => sub_nonneg.2 (hle p))
      ((hI b).sub (hI a))).1 heq
    have hz' : ∀ᵐ p ∂φ, max (a - p) 0 = 0 := by
      filter_upwards [hz] with p hp
      by_contra hne
      have hpos : max (a - p) 0 > 0 := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
      have := hlt p hpos
      simp only [Pi.zero_apply] at hp
      linarith
    rw [integral_congr_ae hz'] at ha
    simp at ha
    linarith
  rcases lt_trichotomy V V' with hlt | heq | hgt
  · exact absurd (hgap V V' hlt h) (by rw [← h, ← h']; exact lt_irrefl c)
  · exact heq
  · exact absurd (hgap V' V hgt h') (by rw [← h, ← h']; exact lt_irrefl c)

/-- LS, Exercise 6.21(a), p. 218: for prices in `[B̲, ∞)` with `B̲ ≥ 0` and `p̃ ≥ B̲`,
`∫(p̃ − p)⁺ dF = ∫_{B̲}^{p̃} F(p) dp`, so the reservation price solves `c = ∫_{B̲}^{p̃} F`. -/
theorem exercise_6_21_cdf {φ : Measure ℝ} [IsProbabilityMeasure φ] {Bl : ℝ} (hBl0 : 0 ≤ Bl)
    (hBl : ∀ᵐ p ∂φ, Bl ≤ p) {pt : ℝ} (hpt : Bl ≤ pt) :
    ∫ p, max (pt - p) 0 ∂φ = ∫ t in Bl..pt, lsCdf φ t := by
  have hnn : ∀ᵐ p ∂φ, 0 ≤ p := by filter_upwards [hBl] with p hp using hBl0.trans hp
  rw [mc_integral_posPart_left (hBl0.trans hpt) hnn, mcG,
    ← intervalIntegral.integral_add_adjacent_intervals (mc_lsCdf_intervalIntegrable 0 Bl)
      (mc_lsCdf_intervalIntegrable Bl pt)]
  have hz : ∫ t in (0)..Bl, lsCdf φ t = 0 := by
    rw [intervalIntegral.integral_of_le hBl0, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      (by simp)
    rw [lsCdf, measureReal_def]
    have : φ (Iic t) = 0 := by
      rw [← nonpos_iff_eq_zero]
      calc φ (Iic t) ≤ φ {p | ¬ Bl ≤ p} := measure_mono fun p hp => not_le.2 (lt_of_le_of_lt
            (mem_Iic.1 hp) ht.2)
        _ = 0 := ae_iff.1 hBl
    simp [this]
  rw [hz, zero_add]

/-- LS, Exercise 6.21(b), p. 218: with reservation price `p̃` and `q = F(p̃) > 0`, the expected
purchase price plus expected search costs, `(c + ∫_{p ≤ p̃} p dF)/q` (`c/q` the expected cost of
the geometric number of draws, `∫_{p ≤ p̃} p dF / q` the expected accepted price), equals `p̃`. -/
theorem exercise_6_21_b {φ : Measure ℝ} [IsProbabilityMeasure φ] (hi : Integrable id φ)
    {c pt : ℝ} (hc : c = ∫ p, max (pt - p) 0 ∂φ) (hq : 0 < φ.real (Iic pt)) :
    (c + ∫ p in Iic pt, p ∂φ) / φ.real (Iic pt) = pt := by
  have hs : (fun p => max (pt - p) 0) = (Iic pt).indicator fun p => pt - p := by
    funext p
    by_cases h : p ≤ pt
    · simp [h, Set.indicator]
    · simp [h, Set.indicator, max_eq_right (by linarith [not_le.1 h] : pt - p ≤ 0)]
  have hid : Integrable (fun p : ℝ => p) φ := hi
  rw [hs, integral_indicator measurableSet_Iic, integral_sub (integrable_const _).integrableOn
    hid.integrableOn, setIntegral_const, smul_eq_mul] at hc
  rw [hc, div_eq_iff hq.ne']
  ring

end LS.SearchUnemployment

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# Exercises 6.25–6.27: Markov wages and Neal's model (LS, pp. 220–222)

* Exercise 6.25: with Markov offers, `v(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}` is the fixed
  point of a `β`-contraction (`ex625_contracting`, `exercise_6_25_a`). (b) The reservation
  property is not guaranteed: for the book's own data of part (c) (`β = .95`, `c = 1`,
  `w = (1, …, 5)`), the exact value function is `v = (215/6, 40, 1164900/18839,
  9077975/113034, 100)` (`exercise_6_25_c`), the worker accepts `w = 2` and `w = 5` and rejects
  `w = 1, 3, 4`, so no reservation wage exists (`exercise_6_25_b`); the matrix is not
  stochastically monotone (`ex625_not_monotone`). (d) With `β = .99` the exact solution accepts
  only `w = 5`, a reservation policy (`exercise_6_25_d`).
* Exercise 6.26: in Neal's model the states "new life" (1), "new job" (2), "stay" (3) as
  functions of `(θ, ε)` (`ex626State`): from state 2 the next state is never 1, and the set of
  jobs `ε′` leading to state 3 is the same for every retained career, so `P₂₃` does not depend
  on `θ` (`exercise_6_26_a`). For the resulting upper-triangular `P`, `e₃` is the unique
  invariant distribution when `P₁₂ + P₁₃ > 0` and `P₂₃ > 0` (`exercise_6_26_b`); the chain is
  not irreducible (state 3 is absorbing), and `Prob(sₜ = 1) = (1 − P₁₂ − P₁₃)ᵗ`
  (`exercise_6_26_c`).
* Exercise 6.27: Neal's model with unemployment `c` during any change. For a value `R` of a
  new pair, `M(θ, R)` solves `M = c + β∫ max{(θ + ε)/(1 − β), M, R} dG` (`ex627M`), and `R` is
  the fixed point of the `β`-contraction `R ↦ ∫M(θ, R) dF` (`ex627Phi_contracting`). Then
  `v(θ, ε) = max{(θ + ε)/(1 − β), M(θ, R), R}` solves the Bellman equation
  (`exercise_6_27_a`); the policy: stay iff `ε ≥ ε̄(θ) = (1 − β)max{M(θ), R} − θ`, otherwise
  keep the career iff `M(θ) ≥ R`, and `M` is nondecreasing in `θ` so retained careers are an
  upper set (`exercise_6_27_b`).

Not formalised: Exercise 6.25(e) (discussion) and 6.26(d) (estimation from panel data).
-/

namespace LS.SearchUnemployment

open MeasureTheory Set Filter Topology
open SargentStachurski.AdditionalApplications (fixedPoint_ge_of_le)

/-! ## Exercise 6.25 -/

/-- Exercise 6.25: `T(v)(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}`. -/
noncomputable def ex625T {n : ℕ} (w : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (c β : ℝ)
    (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (w i / (1 - β)) (c + β * ∑ j, P i j * v j)

/-- LS, Exercise 6.25(a), p. 220: for a stochastic matrix the Bellman map is a
`β`-contraction. -/
theorem ex625_contracting {n : ℕ} (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex625T w P c β) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun v v' => ?_⟩
  refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq, ex625T, ex625T]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp [mul_nonneg hβ0 dist_nonneg]) ?_)
  have h := ex617_row (hP0 i) (hP1 i) (fun _ => 0) v v' hβ0 fun j => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist v v' j
  simp only [zero_add] at h
  rw [add_sub_add_left_eq_sub, Finset.mul_sum, Finset.mul_sum]
  convert h using 3 <;> exact Finset.sum_congr rfl fun j _ => by ring

/-- LS, Exercise 6.25(a), p. 220: the value function is the unique solution of
`v(i) = max{wᵢ/(1 − β), c + β∑ⱼ Pᵢⱼv(j)}`. -/
theorem exercise_6_25_a {n : ℕ} (w : Fin n → ℝ) {P : Fin n → Fin n → ℝ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {v : Fin n → ℝ} (hv : ex625T w P c β v = v) :
    v = ContractingWith.fixedPoint _ (ex625_contracting w hP0 hP1 c hβ0 hβ1) :=
  ContractingWith.fixedPoint_unique _ hv

/-- The book's transition matrix in Exercise 6.25(c). -/
noncomputable def ex625P : Fin 5 → Fin 5 → ℝ :=
  ![![4 / 5, 1 / 5, 0, 0, 0], ![9 / 50, 4 / 5, 1 / 50, 0, 0], ![1 / 4, 1 / 4, 0, 1 / 4, 1 / 4],
    ![0, 0, 1 / 50, 4 / 5, 9 / 50], ![0, 0, 0, 1 / 5, 4 / 5]]

/-- The book's wages in Exercise 6.25(c). -/
noncomputable def ex625w : Fin 5 → ℝ := ![1, 2, 3, 4, 5]

/-- The exact value function for `β = .95`, `c = 1`. -/
noncomputable def ex625v95 : Fin 5 → ℝ :=
  ![215 / 6, 40, 1164900 / 18839, 9077975 / 113034, 100]

/-- The exact value function for `β = .99`, `c = 1`. -/
noncomputable def ex625v99 : Fin 5 → ℝ :=
  ![1352947860500 / 6034889129, 1390799322500 / 6034889129, 2129094000500 / 6034889129,
    2816824864100 / 6034889129, 500]

theorem ex625P_stoch : (∀ i j, 0 ≤ ex625P i j) ∧ ∀ i, ∑ j, ex625P i j = 1 := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [ex625P]
  · fin_cases i <;> norm_num [ex625P, Fin.sum_univ_five]

/-- LS, Exercise 6.25(b), p. 220: the matrix is not stochastically monotone: the probability of
a next wage `≥ 2` is `41/50` from `w = 2` but `3/4` from `w = 3`. -/
theorem ex625_not_monotone :
    ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 1 ≤ j), ex625P 2 j <
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => 1 ≤ j), ex625P 1 j := by
  simp only [Finset.sum_filter, Fin.sum_univ_five]
  norm_num [ex625P]

/-- LS, Exercise 6.25(c), p. 221: for `β = .95`, `c = 1`, the value function is
`v = (215/6, 40, 1164900/18839, 9077975/113034, 100)`. -/
theorem exercise_6_25_c :
    ex625T ex625w ex625P 1 (19 / 20) ex625v95 = ex625v95 ∧
      ex625v95 = ContractingWith.fixedPoint _ (ex625_contracting ex625w ex625P_stoch.1
        ex625P_stoch.2 1 (by norm_num : (0 : ℝ) ≤ 19 / 20) (by norm_num)) := by
  have h : ex625T ex625w ex625P 1 (19 / 20) ex625v95 = ex625v95 := by
    funext i
    fin_cases i <;> norm_num [ex625T, ex625w, ex625P, ex625v95, Fin.sum_univ_five, max_def]
  exact ⟨h, exercise_6_25_a ex625w ex625P_stoch.1 ex625P_stoch.2 1 (by norm_num) (by norm_num) h⟩

/-- LS, Exercise 6.25(b), p. 220: the reservation property fails. For the data of part (c) the
worker accepts `w = 2` but rejects `w = 3` (and accepts `w = 5`, rejects `w = 1, 4`), so no
reservation wage `w̄` has "accept iff `w ≥ w̄`". -/
theorem exercise_6_25_b :
    let acc := fun i : Fin 5 =>
      1 + 19 / 20 * ∑ j, ex625P i j * ex625v95 j ≤ ex625w i / (1 - 19 / 20)
    acc 1 ∧ acc 4 ∧ ¬ acc 0 ∧ ¬ acc 2 ∧ ¬ acc 3 ∧ ¬ ∃ wb : ℝ, ∀ i, acc i ↔ wb ≤ ex625w i := by
  intro acc
  have h1 : acc 1 := by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five]
  have h2 : ¬ acc 2 := by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five]
  refine ⟨h1, by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five],
    by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five], h2,
    by norm_num [acc, ex625P, ex625v95, ex625w, Fin.sum_univ_five], ?_⟩
  rintro ⟨wb, hwb⟩
  have a := (hwb 1).1 h1
  have b := mt (hwb 2).2 h2
  simp only [ex625w] at a b
  norm_num at a b
  linarith

/-- LS, Exercise 6.25(d), p. 221: for `β = .99` the exact value function is `ex625v99`, and the
worker accepts only `w = 5`: here the policy is a reservation wage `w̄ = 5`. -/
theorem exercise_6_25_d :
    ex625T ex625w ex625P 1 (99 / 100) ex625v99 = ex625v99 ∧
      ∀ i, 1 + 99 / 100 * ∑ j, ex625P i j * ex625v99 j ≤ ex625w i / (1 - 99 / 100) ↔
        5 ≤ ex625w i := by
  refine ⟨?_, fun i => ?_⟩
  · funext i
    fin_cases i <;> norm_num [ex625T, ex625w, ex625P, ex625v99, Fin.sum_univ_five, max_def]
  · fin_cases i <;> norm_num [ex625w, ex625P, ex625v99, Fin.sum_univ_five]

/-! ## Exercise 6.26 -/

variable {μF μG : Measure ℝ} [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]

/-- Exercise 6.26: Neal's states, `0` = new life, `1` = new job, `2` = stay. -/
noncomputable def ex626State (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    [IsProbabilityMeasure μG] (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ e : ℝ) : Fin 3 :=
  if max (nealC μF μG hF hG hβ0 hβ1 θ) (nealQ μF μG hF hG hβ0 hβ1) ≤ (θ + e) / (1 - β) then 2
  else if nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ then 1 else 0

/-- LS, Exercise 6.26(a), p. 221: from state 2 (keep `θ`, draw a new job; so `C(θ) ≥ Q`) the
next state, with the same `θ` and a new `ε′`, is never 1 (`P₂₁ = 0`); and for any two retained
careers (`C(θ) ≥ Q`) the jobs `ε′` leading to state 3 are the same, so `P₂₃ = G{ε′ : s = 3}`
does not depend on `θ` and the states form a Markov chain. State 3 keeps `(θ, ε)`, so it is
absorbing. -/
theorem exercise_6_26_a (hF : Integrable id μF) (hG : Integrable id μG) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    (∀ θ e, ex626State μF μG hF hG hβ0 hβ1 θ e = 1 →
      ∀ e', ex626State μF μG hF hG hβ0 hβ1 θ e' ≠ 0) ∧
    ∀ θ₁ θ₂, nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₁ →
      nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ₂ →
        {e | ex626State μF μG hF hG hβ0 hβ1 θ₁ e = 2} =
          {e | ex626State μF μG hF hG hβ0 hβ1 θ₂ e = 2} := by
  have h2 : ∀ θ e, ex626State μF μG hF hG hβ0 hβ1 θ e = 2 ↔
      max ((1 - β) * nealC μF μG hF hG hβ0 hβ1 θ - θ)
        ((1 - β) * nealQ μF μG hF hG hβ0 hβ1 - θ) ≤ e := fun θ e => by
    rw [← neal_epsbar hF hG hβ0 hβ1 θ e]
    unfold ex626State
    split_ifs with h1 h3
    · exact ⟨fun _ => h1, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
  refine ⟨fun θ e h e' => ?_, fun θ₁ θ₂ h₁ h₂ => ?_⟩
  · have hQ : nealQ μF μG hF hG hβ0 hβ1 ≤ nealC μF μG hF hG hβ0 hβ1 θ := by
      unfold ex626State at h
      split_ifs at h with h1 h3
      · exact absurd h (by decide)
      · exact h3
      · exact absurd h (by decide)
    unfold ex626State
    split_ifs <;> simp_all
  · ext e
    change ex626State μF μG hF hG hβ0 hβ1 θ₁ e = 2 ↔ ex626State μF μG hF hG hβ0 hβ1 θ₂ e = 2
    rw [h2, h2, (neal_epsbar_indep hF hG hβ0 hβ1 h₁ h₂).2]

/-- Exercise 6.26: the transition matrix `P` of part (a). -/
noncomputable def ex626P (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 - a - b, a, b], ![0, 1 - d, d], ![0, 0, 1]]

/-- LS, Exercise 6.26(b), p. 222: if `P₁₂ + P₁₃ > 0` and `P₂₃ > 0`, the unique invariant
distribution is `e₃ = (0, 0, 1)`: eventually everyone stays put. -/
theorem exercise_6_26_b {a b d : ℝ} (hab : 0 < a + b) (hd : 0 < d) (π' : Fin 3 → ℝ)
    (hπ1 : ∑ i, π' i = 1) :
    (∀ j, ∑ i, π' i * ex626P a b d i j = π' j) ↔ π' = ![0, 0, 1] := by
  simp only [Fin.sum_univ_three] at hπ1 ⊢
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.isValue, ex626P, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val] at h0 h1
    have e0 : π' 0 = 0 := by nlinarith
    have e1 : π' 1 = 0 := by
      rw [e0] at h1
      nlinarith
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · norm_num
      linarith
  · rintro rfl j
    fin_cases j <;> simp [ex626P]

/-- LS, Exercise 6.26(c), p. 222: the chain is not irreducible: from state 3 states 1 and 2 are
never reached (`(Pᵗ)₃₁ = (Pᵗ)₃₂ = 0`); from `s₀ = 1`, `Prob(sₜ = 1) = (1 − P₁₂ − P₁₃)ᵗ → 0`. So
the chain is not ergodic in the sense of irreducibility, though every path is absorbed in state
3 with probability one in the limit when `P₂₃ > 0`. -/
theorem exercise_6_26_c {a b d : ℝ} (hab : 0 < a + b) (hab1 : a + b ≤ 1) :
    (∀ t : ℕ, (ex626P a b d ^ t) 2 0 = 0 ∧ (ex626P a b d ^ t) 2 1 = 0 ∧
      (ex626P a b d ^ t) 0 0 = (1 - a - b) ^ t) ∧
      Tendsto (fun t : ℕ => (ex626P a b d ^ t) 0 0) atTop (𝓝 0) := by
  have hall : ∀ t : ℕ, (ex626P a b d ^ t) 2 0 = 0 ∧ (ex626P a b d ^ t) 2 1 = 0 ∧
      (ex626P a b d ^ t) 0 0 = (1 - a - b) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i1, i2]
        simp [ex626P]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i1, i2]
        simp [ex626P]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, i3]
        simp [ex626P, pow_succ]
  refine ⟨hall, ?_⟩
  simp_rw [fun t => (hall t).2.2]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-! ## Exercise 6.27 -/

/-- Exercise 6.27: `A(N) = c + β∫ max{(θ + ε)/(1 − β), max{N, R}} dG(ε)`. -/
noncomputable def ex627A (μG : Measure ℝ) (c β θ R N : ℝ) : ℝ :=
  c + β * ∫ e, max ((θ + e) / (1 - β)) (max N R) ∂μG

theorem ex627A_diff (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' R R' N N' : ℝ) :
    |ex627A μG c β θ R N - ex627A μG c β θ' R' N'| ≤
      β * max (|θ - θ'| / (1 - β)) (max |N - N'| |R - R'|) := by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hid : Integrable (fun e : ℝ => e) μG := hG
  have hI : ∀ t K, Integrable (fun e => max ((t + e) / (1 - β)) K) μG := fun t K =>
    (((integrable_const t).add hid).div_const _).sup (integrable_const _)
  rw [ex627A, ex627A, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ0]
  refine mul_le_mul_of_nonneg_left (ex_abs_integral_sub_le (hI θ _) (hI θ' _) fun e => ?_) hβ0
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (le_of_eq ?_)
    (abs_max_sub_max_le_max _ _ _ _))
  rw [← sub_div, abs_div, abs_of_pos hp, show θ + e - (θ' + e) = θ - θ' by ring]

/-- If `x ≤ β max{y, x}` with `0 ≤ x, y`, `0 ≤ β < 1`, then `x ≤ βy`. -/
theorem ex627_absorb {β x y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ β * max y x) : x ≤ β * y := by
  rcases le_total y x with hyx | hyx
  · rw [max_eq_right hyx] at h
    have : x = 0 := by nlinarith
    rw [this]
    nlinarith
  · rwa [max_eq_left hyx] at h

theorem ex627_contracting (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ R : ℝ) : ContractingWith ⟨β, hβ0⟩ (ex627A μG c β θ R) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun N N' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine (ex627A_diff hG c hβ0 hβ1 θ θ R R N N').trans (le_of_eq ?_)
  simp

/-- Exercise 6.27: `M(θ, R)`, the value of not staying (the better of a new job and a new
pair), the fixed point of `A`. -/
noncomputable def ex627M (μG : Measure ℝ) [IsProbabilityMeasure μG] (hG : Integrable id μG)
    (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ R : ℝ) : ℝ :=
  ContractingWith.fixedPoint _ (ex627_contracting hG c hβ0 hβ1 θ R)

theorem ex627M_eq (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ R : ℝ) : ex627A μG c β θ R (ex627M μG hG c hβ0 hβ1 θ R) = ex627M μG hG c hβ0 hβ1 θ R :=
  ContractingWith.fixedPoint_isFixedPt _

theorem ex627M_lip (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ θ' R R' : ℝ) :
    |ex627M μG hG c hβ0 hβ1 θ R - ex627M μG hG c hβ0 hβ1 θ' R'| ≤
      β * max (|θ - θ'| / (1 - β)) |R - R'| := by
  set m := |ex627M μG hG c hβ0 hβ1 θ R - ex627M μG hG c hβ0 hβ1 θ' R'|
  have h := ex627A_diff hG c hβ0 hβ1 θ θ' R R' (ex627M μG hG c hβ0 hβ1 θ R)
    (ex627M μG hG c hβ0 hβ1 θ' R')
  rw [ex627M_eq, ex627M_eq] at h
  have h' : m ≤ β * max (max (|θ - θ'| / (1 - β)) |R - R'|) m := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hβ0)
    refine max_le ((le_max_left _ _).trans (le_max_left _ _)) (max_le (le_max_right _ _)
      ((le_max_right _ _).trans (le_max_left _ _)))
  exact ex627_absorb hβ0 hβ1 (abs_nonneg _) (le_max_of_le_right (abs_nonneg _)) h'

theorem ex627M_lipschitz (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (R : ℝ) : LipschitzWith ⟨1 / (1 - β), by have := sub_pos.2 hβ1; positivity⟩
      (fun θ => ex627M μG hG c hβ0 hβ1 θ R) := LipschitzWith.of_dist_le_mul fun θ θ' => by
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ 1 / (1 - β) * _
  refine (ex627M_lip hG c hβ0 hβ1 θ θ' R R).trans ?_
  rw [sub_self, abs_zero, max_eq_left (by positivity), div_eq_mul_inv, one_div, mul_comm]
  nlinarith [mul_nonneg (inv_nonneg.2 hp.le) (abs_nonneg (θ - θ'))]

/-- Exercise 6.27: `Φ(R) = ∫ M(θ, R) dF(θ)`. -/
noncomputable def ex627Phi (μF μG : Measure ℝ) [IsProbabilityMeasure μG]
    (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (R : ℝ) : ℝ :=
  ∫ θ, ex627M μG hG c hβ0 hβ1 θ R ∂μF

/-- LS, Exercise 6.27(a), p. 222: `Φ` is a `β`-contraction. -/
theorem ex627Phi_contracting (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) : ContractingWith ⟨β, hβ0⟩ (ex627Phi μF μG hG c hβ0 hβ1) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun R R' => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  change _ ≤ β * _
  refine ex_abs_integral_sub_le (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R))
    (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R')) fun θ => ?_
  refine (ex627M_lip hG c hβ0 hβ1 θ θ R R').trans (le_of_eq ?_)
  rw [sub_self, abs_zero, zero_div, max_eq_right (abs_nonneg _)]

/-- Exercise 6.27: the value of a new career-job pair, `R = c + β∫∫v dG dF`. -/
noncomputable def ex627R (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ℝ :=
  ContractingWith.fixedPoint _ (ex627Phi_contracting hF hG c hβ0 hβ1)

/-- Exercise 6.27: `v(θ, ε) = max{(θ + ε)/(1 − β), max{M(θ, R), R}}`. -/
noncomputable def ex627V (μF μG : Measure ℝ) [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (θ e : ℝ) : ℝ :=
  max ((θ + e) / (1 - β)) (max (ex627M μG hG c hβ0 hβ1 θ (ex627R μF μG hF hG c hβ0 hβ1))
    (ex627R μF μG hF hG c hβ0 hβ1))

/-- LS, Exercise 6.27(a), p. 222: `v` solves the Bellman equation
`v(θ, ε) = max{θ + ε + βv(θ, ε), c + β∫v(θ, ε′) dG, c + β∫∫v(θ′, ε′) dG dF}`: stay, unemployed
then a new job, unemployed then a new pair. -/
theorem exercise_6_27_a (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (θ e : ℝ) :
    ex627V μF μG hF hG c hβ0 hβ1 θ e = max (max (θ + e + β * ex627V μF μG hF hG c hβ0 hβ1 θ e)
      (c + β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ e' ∂μG))
      (c + β * ∫ θ', ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ' e' ∂μG ∂μF) := by
  set R := ex627R μF μG hF hG c hβ0 hβ1 with hR
  have hM : ∀ t, c + β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 t e' ∂μG =
      ex627M μG hG c hβ0 hβ1 t R := fun t => ex627M_eq hG c hβ0 hβ1 t R
  have hRfix : ex627Phi μF μG hG c hβ0 hβ1 R = R :=
    ContractingWith.fixedPoint_isFixedPt (ex627Phi_contracting hF hG c hβ0 hβ1)
  have hQ : c + β * ∫ θ', ∫ e', ex627V μF μG hF hG c hβ0 hβ1 θ' e' ∂μG ∂μF = R := by
    rw [← integral_const_mul]
    have : ∀ t, β * ∫ e', ex627V μF μG hF hG c hβ0 hβ1 t e' ∂μG =
        ex627M μG hG c hβ0 hβ1 t R - c := fun t => by rw [← hM t]; ring
    simp_rw [this]
    rw [integral_sub (neal_integrable_of_lipschitz hF (ex627M_lipschitz hG c hβ0 hβ1 R))
      (integrable_const c)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hP : ∫ t, ex627M μG hG c hβ0 hβ1 t R ∂μF = R := hRfix
    linarith
  rw [hM θ, hQ, max_assoc]
  exact (fire_scalar hβ1).2 rfl

/-- LS, Exercise 6.27(b), p. 222: the optimal policy. Stay in `(θ, ε)` iff
`ε ≥ ε̄(θ) = (1 − β)max{M(θ), R} − θ`; otherwise become unemployed and draw a new job iff
`M(θ) ≥ R`, a new pair otherwise. `M(θ)` is nondecreasing in `θ`, so the careers retained form an
upper set: a reservation career `θ̄`. -/
theorem exercise_6_27_b (hF : Integrable id μF) (hG : Integrable id μG) (c : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    let R := ex627R μF μG hF hG c hβ0 hβ1
    (∀ θ e, max (ex627M μG hG c hβ0 hβ1 θ R) R ≤ (θ + e) / (1 - β) ↔
      (1 - β) * max (ex627M μG hG c hβ0 hβ1 θ R) R - θ ≤ e) ∧
      Monotone (fun θ => ex627M μG hG c hβ0 hβ1 θ R) ∧
      ∀ θ θ', θ ≤ θ' → R ≤ ex627M μG hG c hβ0 hβ1 θ R → R ≤ ex627M μG hG c hβ0 hβ1 θ' R := by
  intro R
  have hp : 0 < 1 - β := sub_pos.2 hβ1
  have hmono : Monotone (fun θ => ex627M μG hG c hβ0 hβ1 θ R) := fun θ θ' hθ =>
    fixedPoint_ge_of_le (ex627_contracting hG c hβ0 hβ1 θ' R)
      (fun N N' hN => add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        fun e => max_le_max le_rfl (max_le_max hN le_rfl)) hβ0))
      (fun N => add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
        ((((integrable_const θ).add hG).div_const _).sup (integrable_const _))
        ((((integrable_const θ').add hG).div_const _).sup (integrable_const _))
        fun e => max_le_max (div_le_div_of_nonneg_right (by
          change θ + e ≤ θ' + e
          linarith) hp.le) le_rfl) hβ0))
      (ex627M_eq hG c hβ0 hβ1 θ R)
  refine ⟨fun θ e => ?_, hmono, fun θ θ' h hR => hR.trans (hmono h)⟩
  rw [le_div_iff₀ hp]
  constructor <;> intro h <;> nlinarith

end LS.SearchUnemployment

set_option linter.style.longLine false
#print axioms LS.SearchUnemployment.lsCdf
#print axioms LS.SearchUnemployment.lsCdf_mono
#print axioms LS.SearchUnemployment.lsCdf_nonneg
#print axioms LS.SearchUnemployment.lsCdf_le_one
#print axioms LS.SearchUnemployment.nrv_integral_eq
#print axioms LS.SearchUnemployment.eq_6_2_2
#print axioms LS.SearchUnemployment.maxDraw
#print axioms LS.SearchUnemployment.measurable_maxDraw
#print axioms LS.SearchUnemployment.nrv_maxDraw_cdf
#print axioms LS.SearchUnemployment.eq_6_2_4
#print axioms LS.SearchUnemployment.eq_6_2_3
#print axioms LS.SearchUnemployment.nrv_Mn_mono
#print axioms LS.SearchUnemployment.nrv_strict_event_counterexample
#print axioms LS.SearchUnemployment.IdenticalMeans
#print axioms LS.SearchUnemployment.SingleCrossing
#print axioms LS.SearchUnemployment.WeakSingleCrossing
#print axioms LS.SearchUnemployment.IntegralCondition
#print axioms LS.SearchUnemployment.IsMPSCdf
#print axioms LS.SearchUnemployment.mps_iii_of_i_ii
#print axioms LS.SearchUnemployment.mps_trans
#print axioms LS.SearchUnemployment.mpsStep
#print axioms LS.SearchUnemployment.mpsStep_mono
#print axioms LS.SearchUnemployment.mpsStep_integrable
#print axioms LS.SearchUnemployment.mpsStep_integral
#print axioms LS.SearchUnemployment.fn2F₁
#print axioms LS.SearchUnemployment.fn2F₂
#print axioms LS.SearchUnemployment.fn2F₃
#print axioms LS.SearchUnemployment.fn2_isCdf
#print axioms LS.SearchUnemployment.footnote_2
#print axioms LS.SearchUnemployment.DiamondStiglitzIV
#print axioms LS.SearchUnemployment.DiamondStiglitzV
#print axioms LS.SearchUnemployment.mps_of_iv_v
#print axioms LS.SearchUnemployment.mps_mixture_iv_v
#print axioms LS.SearchUnemployment.mcVal
#print axioms LS.SearchUnemployment.mc_hstar_eq
#print axioms LS.SearchUnemployment.eq_6_3_1
#print axioms LS.SearchUnemployment.mc_bellman_unique
#print axioms LS.SearchUnemployment.eq_6_3_2
#print axioms LS.SearchUnemployment.mc_max_split
#print axioms LS.SearchUnemployment.mc_integrable_posPart
#print axioms LS.SearchUnemployment.eq_6_3_3
#print axioms LS.SearchUnemployment.mc_eq_6_3_3_iff
#print axioms LS.SearchUnemployment.mcH
#print axioms LS.SearchUnemployment.mc_h_zero
#print axioms LS.SearchUnemployment.mc_h_B
#print axioms LS.SearchUnemployment.mc_h_antitone
#print axioms LS.SearchUnemployment.mc_h_convex
#print axioms LS.SearchUnemployment.mcG
#print axioms LS.SearchUnemployment.mc_integral_posPart_left
#print axioms LS.SearchUnemployment.mc_integral_posPart_right
#print axioms LS.SearchUnemployment.mc_lsCdf_intervalIntegrable
#print axioms LS.SearchUnemployment.mc_lsCdf_measurable
#print axioms LS.SearchUnemployment.eq_6_3_6
#print axioms LS.SearchUnemployment.mc_h_deriv
#print axioms LS.SearchUnemployment.mc_h_deriv2
#print axioms LS.SearchUnemployment.mc_g_counterexample
#print axioms LS.SearchUnemployment.eq_6_3_5
#print axioms LS.SearchUnemployment.mc_eq_6_3_5_iff
#print axioms LS.SearchUnemployment.mc_wstar_bounds
#print axioms LS.SearchUnemployment.mc_wstar_strictMono
#print axioms LS.SearchUnemployment.mc_mps_wstar
#print axioms LS.SearchUnemployment.mc_val_mono_c
#print axioms LS.SearchUnemployment.eq_6_3_7
#print axioms LS.SearchUnemployment.quitA2
#print axioms LS.SearchUnemployment.quit_A2_eq
#print axioms LS.SearchUnemployment.quit_A2_sum
#print axioms LS.SearchUnemployment.quit_order
#print axioms LS.SearchUnemployment.wait_prob_first_accept
#print axioms LS.SearchUnemployment.wait_prob_sum
#print axioms LS.SearchUnemployment.wait_mean
#print axioms LS.SearchUnemployment.wait_recursive
#print axioms LS.SearchUnemployment.footnote_4
#print axioms LS.SearchUnemployment.footnote_4_deriv
#print axioms LS.SearchUnemployment.waitMean
#print axioms LS.SearchUnemployment.wait_mean_mono_c
#print axioms LS.SearchUnemployment.waitEx
#print axioms LS.SearchUnemployment.waitEx_isProb
#print axioms LS.SearchUnemployment.waitEx_integrable
#print axioms LS.SearchUnemployment.wait_mean_not_strictMono
#print axioms LS.SearchUnemployment.fire_scalar
#print axioms LS.SearchUnemployment.fireG
#print axioms LS.SearchUnemployment.fire_integrable
#print axioms LS.SearchUnemployment.fire_D_pos
#print axioms LS.SearchUnemployment.fireG_contracting
#print axioms LS.SearchUnemployment.fireG_mono
#print axioms LS.SearchUnemployment.fireK
#print axioms LS.SearchUnemployment.fireVal
#print axioms LS.SearchUnemployment.fireK_eq
#print axioms LS.SearchUnemployment.fire_bellman
#print axioms LS.SearchUnemployment.fire_bellman_unique
#print axioms LS.SearchUnemployment.eq_6_3_8
#print axioms LS.SearchUnemployment.footnote_6
#print axioms LS.SearchUnemployment.footnote_5
#print axioms LS.SearchUnemployment.fire_comb_le
#print axioms LS.SearchUnemployment.fire_le
#print axioms LS.SearchUnemployment.fire_lt
#print axioms LS.SearchUnemployment.fire_not_strict
#print axioms LS.SearchUnemployment.lakeU
#print axioms LS.SearchUnemployment.lake_next_eq
#print axioms LS.SearchUnemployment.eq_6_4_1
#print axioms LS.SearchUnemployment.eq_6_4_1_duration
#print axioms LS.SearchUnemployment.lake_tendsto_U
#print axioms LS.SearchUnemployment.nealA
#print axioms LS.SearchUnemployment.neal_integrable
#print axioms LS.SearchUnemployment.neal_A_diff
#print axioms LS.SearchUnemployment.neal_A_mono
#print axioms LS.SearchUnemployment.neal_contracting
#print axioms LS.SearchUnemployment.nealM
#print axioms LS.SearchUnemployment.nealM_eq
#print axioms LS.SearchUnemployment.nealM_unique
#print axioms LS.SearchUnemployment.nealM_lip_Q
#print axioms LS.SearchUnemployment.nealM_lip_θ
#print axioms LS.SearchUnemployment.nealM_mono_θ
#print axioms LS.SearchUnemployment.nealCQ
#print axioms LS.SearchUnemployment.nealCQ_lip
#print axioms LS.SearchUnemployment.neal_integrable_of_lipschitz
#print axioms LS.SearchUnemployment.nealPhi
#print axioms LS.SearchUnemployment.nealPhi_contracting
#print axioms LS.SearchUnemployment.nealQ
#print axioms LS.SearchUnemployment.nealV
#print axioms LS.SearchUnemployment.nealC
#print axioms LS.SearchUnemployment.nealC_eq
#print axioms LS.SearchUnemployment.nealM_eq_max
#print axioms LS.SearchUnemployment.nealQ_eq
#print axioms LS.SearchUnemployment.eq_6_5_1
#print axioms LS.SearchUnemployment.neal_bellman_unique
#print axioms LS.SearchUnemployment.neal_v_mono
#print axioms LS.SearchUnemployment.neal_v_form
#print axioms LS.SearchUnemployment.eq_6_5_2
#print axioms LS.SearchUnemployment.neal_epsbar
#print axioms LS.SearchUnemployment.neal_newlife
#print axioms LS.SearchUnemployment.neal_C_strictMono
#print axioms LS.SearchUnemployment.neal_C_continuous
#print axioms LS.SearchUnemployment.eq_6_5_4
#print axioms LS.SearchUnemployment.neal_thetabar_exists
#print axioms LS.SearchUnemployment.neal_J_unique
#print axioms LS.SearchUnemployment.nealJ
#print axioms LS.SearchUnemployment.eq_6_5_5
#print axioms LS.SearchUnemployment.neal_epsbar_indep
#print axioms LS.SearchUnemployment.learnH
#print axioms LS.SearchUnemployment.learnPost
#print axioms LS.SearchUnemployment.eq_6_6_1
#print axioms LS.SearchUnemployment.learn_post_mem
#print axioms LS.SearchUnemployment.learn_post_mul_h
#print axioms LS.SearchUnemployment.eq_6_6_2
#print axioms LS.SearchUnemployment.learn_martingale
#print axioms LS.SearchUnemployment.learnSeq
#print axioms LS.SearchUnemployment.learn_closed_form
#print axioms LS.SearchUnemployment.learn_predictive
#print axioms LS.SearchUnemployment.learn_ae_tendsto
#print axioms LS.SearchUnemployment.eq_6_6_3
#print axioms LS.SearchUnemployment.bj_min_cdf
#print axioms LS.SearchUnemployment.bjH
#print axioms LS.SearchUnemployment.eq_6_7_1
#print axioms LS.SearchUnemployment.eq_6_7_2
#print axioms LS.SearchUnemployment.eq_6_7_3
#print axioms LS.SearchUnemployment.bj_ptilde_mean
#print axioms LS.SearchUnemployment.bj_mean_formula
#print axioms LS.SearchUnemployment.bj_mean_counterexample
#print axioms LS.SearchUnemployment.bjQhat
#print axioms LS.SearchUnemployment.eq_6_7_4
#print axioms LS.SearchUnemployment.bj_qhat_mem
#print axioms LS.SearchUnemployment.bjQ
#print axioms LS.SearchUnemployment.bjProfit
#print axioms LS.SearchUnemployment.bjF
#print axioms LS.SearchUnemployment.bjG
#print axioms LS.SearchUnemployment.bjF_strictMonoOn
#print axioms LS.SearchUnemployment.bjF_pl
#print axioms LS.SearchUnemployment.bjF_pt
#print axioms LS.SearchUnemployment.eq_6_7_7
#print axioms LS.SearchUnemployment.eq_6_7_8
#print axioms LS.SearchUnemployment.bj_profit_max
#print axioms LS.SearchUnemployment.BJEquilibrium
#print axioms LS.SearchUnemployment.BJEquilibrium.mk
#print axioms LS.SearchUnemployment.BJEquilibrium.cdf
#print axioms LS.SearchUnemployment.BJEquilibrium.eq_H
#print axioms LS.SearchUnemployment.BJEquilibrium.reservation
#print axioms LS.SearchUnemployment.BJEquilibrium.indifferent
#print axioms LS.SearchUnemployment.bj_equilibrium
#print axioms LS.SearchUnemployment.bj_case_q1
#print axioms LS.SearchUnemployment.bj_case_q0
#print axioms LS.SearchUnemployment.bj_case_interior
#print axioms LS.SearchUnemployment.footnote_16
#print axioms LS.SearchUnemployment.eq_6_8_2
#print axioms LS.SearchUnemployment.jov_law_y
#print axioms LS.SearchUnemployment.eq_6_8_3
#print axioms LS.SearchUnemployment.jov_var_lt
#print axioms LS.SearchUnemployment.gs_integrable_id
#print axioms LS.SearchUnemployment.gs_integrable_lip
#print axioms LS.SearchUnemployment.gs_lip_shift
#print axioms LS.SearchUnemployment.gs_shift
#print axioms LS.SearchUnemployment.gs_lip
#print axioms LS.SearchUnemployment.gs_mono
#print axioms LS.SearchUnemployment.gs_diff_le
#print axioms LS.SearchUnemployment.gs_pos_of_volume
#print axioms LS.SearchUnemployment.gs_pos_Ioi
#print axioms LS.SearchUnemployment.gs_pos_Iio
#print axioms LS.SearchUnemployment.gs_pos_Icc
#print axioms LS.SearchUnemployment.gs_posPart_pos
#print axioms LS.SearchUnemployment.jovJ
#print axioms LS.SearchUnemployment.jovA
#print axioms LS.SearchUnemployment.jovV
#print axioms LS.SearchUnemployment.eq_6_8_4
#print axioms LS.SearchUnemployment.eq_6_8_5
#print axioms LS.SearchUnemployment.jov_J_lip
#print axioms LS.SearchUnemployment.jov_J_mono
#print axioms LS.SearchUnemployment.jov_J_Q
#print axioms LS.SearchUnemployment.jov_A_lip
#print axioms LS.SearchUnemployment.jov_A_strictMono
#print axioms LS.SearchUnemployment.jov_A_Q
#print axioms LS.SearchUnemployment.jov_V_Q
#print axioms LS.SearchUnemployment.jov_V_lip
#print axioms LS.SearchUnemployment.eq_6_8_8
#print axioms LS.SearchUnemployment.eq_6_8_7
#print axioms LS.SearchUnemployment.eq_6_8_10
#print axioms LS.SearchUnemployment.eq_6_8_11
#print axioms LS.SearchUnemployment.eq_6_8_12
#print axioms LS.SearchUnemployment.jovPhi
#print axioms LS.SearchUnemployment.jovPhi_contracting
#print axioms LS.SearchUnemployment.jovQ
#print axioms LS.SearchUnemployment.eq_6_8_14_17
#print axioms LS.SearchUnemployment.jovT
#print axioms LS.SearchUnemployment.jovT_apply
#print axioms LS.SearchUnemployment.jov_T_mono
#print axioms LS.SearchUnemployment.jov_T_disc
#print axioms LS.SearchUnemployment.jovVstar
#print axioms LS.SearchUnemployment.jov_T_fixed
#print axioms LS.SearchUnemployment.jov_T_unique
#print axioms LS.SearchUnemployment.jov_Vstar_unbounded
#print axioms LS.SearchUnemployment.jov_T_weighted
#print axioms LS.SearchUnemployment.jov_rho_lt_one
#print axioms LS.SearchUnemployment.jov_T_iterate
#print axioms LS.SearchUnemployment.jovStat_condMean_lt
#print axioms LS.SearchUnemployment.jovP
#print axioms LS.SearchUnemployment.jovStat_cond_law
#print axioms LS.SearchUnemployment.jovStat_accept_split
#print axioms LS.SearchUnemployment.jovStat_rect_pos
#print axioms LS.SearchUnemployment.jovStat_quit_pos
#print axioms LS.SearchUnemployment.jovStat_stay_pos
#print axioms LS.SearchUnemployment.jovStat_mean_theta
#print axioms LS.SearchUnemployment.eq_6_8_18_19
#print axioms LS.SearchUnemployment.jovStat_quit_antitone
#print axioms LS.SearchUnemployment.lhSigma
#print axioms LS.SearchUnemployment.lhGain
#print axioms LS.SearchUnemployment.lh_sigma_pos
#print axioms LS.SearchUnemployment.lh_sigma_inv
#print axioms LS.SearchUnemployment.lh_sigma_closed
#print axioms LS.SearchUnemployment.lh_sigma_strictAnti
#print axioms LS.SearchUnemployment.lh_sigma_tendsto
#print axioms LS.SearchUnemployment.lhMean
#print axioms LS.SearchUnemployment.lh_mean_closed
#print axioms LS.SearchUnemployment.lh_var_decomp
#print axioms LS.SearchUnemployment.lhVar
#print axioms LS.SearchUnemployment.lh_var_coe
#print axioms LS.SearchUnemployment.lhW
#print axioms LS.SearchUnemployment.lhW_succ
#print axioms LS.SearchUnemployment.lhW_props
#print axioms LS.SearchUnemployment.lh_root
#print axioms LS.SearchUnemployment.eq_6_9_6
#print axioms LS.SearchUnemployment.lhQmap
#print axioms LS.SearchUnemployment.lh_Qmap_contracting
#print axioms LS.SearchUnemployment.lh_algorithm
#print axioms LS.SearchUnemployment.appxT
#print axioms LS.SearchUnemployment.appx_contracting
#print axioms LS.SearchUnemployment.appx_iid_reservation
#print axioms LS.SearchUnemployment.appxW
#print axioms LS.SearchUnemployment.appxP
#print axioms LS.SearchUnemployment.appxVex
#print axioms LS.SearchUnemployment.appx_counterexample
#print axioms LS.SearchUnemployment.eq_6_A_1
#print axioms LS.SearchUnemployment.eq_6_A_2b
#print axioms LS.SearchUnemployment.appxDelta
#print axioms LS.SearchUnemployment.appx_delta
#print axioms LS.SearchUnemployment.appx_gamma
#print axioms LS.SearchUnemployment.appx_separation
#print axioms LS.SearchUnemployment.ex_wstar_le_of_posPart_le
#print axioms LS.SearchUnemployment.ex_integral_max_lip
#print axioms LS.SearchUnemployment.ex61Law
#print axioms LS.SearchUnemployment.ex61_integrable
#print axioms LS.SearchUnemployment.ex61_integral
#print axioms LS.SearchUnemployment.exercise_6_1
#print axioms LS.SearchUnemployment.exercise_6_1_reservation
#print axioms LS.SearchUnemployment.exercise_6_1_mono
#print axioms LS.SearchUnemployment.ex62_measurable
#print axioms LS.SearchUnemployment.ex62Law
#print axioms LS.SearchUnemployment.ex62_integral
#print axioms LS.SearchUnemployment.ex62_integrable
#print axioms LS.SearchUnemployment.ex62_integral_mono
#print axioms LS.SearchUnemployment.exercise_6_2_a
#print axioms LS.SearchUnemployment.exercise_6_2_b
#print axioms LS.SearchUnemployment.exercise_6_2_b_not_strict
#print axioms LS.SearchUnemployment.ex63Law
#print axioms LS.SearchUnemployment.ex63_apply
#print axioms LS.SearchUnemployment.exercise_6_3_cdf
#print axioms LS.SearchUnemployment.ex63_integral
#print axioms LS.SearchUnemployment.exercise_6_3
#print axioms LS.SearchUnemployment.ex615S
#print axioms LS.SearchUnemployment.ex615_contracting
#print axioms LS.SearchUnemployment.exercise_6_15
#print axioms LS.SearchUnemployment.ex64T
#print axioms LS.SearchUnemployment.ex64_contracting
#print axioms LS.SearchUnemployment.ex64Q
#print axioms LS.SearchUnemployment.exercise_6_4_a
#print axioms LS.SearchUnemployment.exercise_6_4_b
#print axioms LS.SearchUnemployment.ex65T
#print axioms LS.SearchUnemployment.ex65_contracting
#print axioms LS.SearchUnemployment.exercise_6_5
#print axioms LS.SearchUnemployment.exercise_6_6_a
#print axioms LS.SearchUnemployment.exercise_6_6_b
#print axioms LS.SearchUnemployment.exercise_6_6_c
#print axioms LS.SearchUnemployment.ex67U
#print axioms LS.SearchUnemployment.ex67_bdd
#print axioms LS.SearchUnemployment.exercise_6_7_hours
#print axioms LS.SearchUnemployment.exercise_6_7_reservation
#print axioms LS.SearchUnemployment.exScale
#print axioms LS.SearchUnemployment.exScale_measurable
#print axioms LS.SearchUnemployment.exScale_integral
#print axioms LS.SearchUnemployment.exScale_integrable
#print axioms LS.SearchUnemployment.exLinVal
#print axioms LS.SearchUnemployment.exLinRes
#print axioms LS.SearchUnemployment.ex_lin_val_eq
#print axioms LS.SearchUnemployment.ex_lin_bellman
#print axioms LS.SearchUnemployment.ex_lin_reservation_iff
#print axioms LS.SearchUnemployment.ex_lin_root
#print axioms LS.SearchUnemployment.ex_lin_antitone
#print axioms LS.SearchUnemployment.ex_lin_const
#print axioms LS.SearchUnemployment.exercise_6_8_accept
#print axioms LS.SearchUnemployment.exercise_6_8
#print axioms LS.SearchUnemployment.exercise_6_8_mono
#print axioms LS.SearchUnemployment.exercise_6_23_a
#print axioms LS.SearchUnemployment.exercise_6_23_a_unique
#print axioms LS.SearchUnemployment.exercise_6_23_b
#print axioms LS.SearchUnemployment.exercise_6_23_c
#print axioms LS.SearchUnemployment.exercise_6_9
#print axioms LS.SearchUnemployment.ex610a
#print axioms LS.SearchUnemployment.ex610R
#print axioms LS.SearchUnemployment.ex610a_pos
#print axioms LS.SearchUnemployment.ex_mps_max_le
#print axioms LS.SearchUnemployment.ex610_scale
#print axioms LS.SearchUnemployment.exercise_6_10_b
#print axioms LS.SearchUnemployment.exercise_6_10_a
#print axioms LS.SearchUnemployment.exercise_6_10_c
#print axioms LS.SearchUnemployment.ex612A
#print axioms LS.SearchUnemployment.ex612T
#print axioms LS.SearchUnemployment.ex612_integrable
#print axioms LS.SearchUnemployment.ex612_contracting
#print axioms LS.SearchUnemployment.exercise_6_12
#print axioms LS.SearchUnemployment.ex_abs_integral_sub_le
#print axioms LS.SearchUnemployment.ex611E
#print axioms LS.SearchUnemployment.exercise_6_11_a_employed
#print axioms LS.SearchUnemployment.exercise_6_11_a_accept
#print axioms LS.SearchUnemployment.exercise_6_11_a_foc
#print axioms LS.SearchUnemployment.exercise_6_11_b
#print axioms LS.SearchUnemployment.exercise_6_11_b_effort
#print axioms LS.SearchUnemployment.exercise_6_11_c
#print axioms LS.SearchUnemployment.exercise_6_14_a
#print axioms LS.SearchUnemployment.exercise_6_14_b
#print axioms LS.SearchUnemployment.exercise_6_14_c
#print axioms LS.SearchUnemployment.ex614g
#print axioms LS.SearchUnemployment.ex614S
#print axioms LS.SearchUnemployment.ex614g_integrable
#print axioms LS.SearchUnemployment.ex614g_lip
#print axioms LS.SearchUnemployment.ex614_contracting
#print axioms LS.SearchUnemployment.exercise_6_14_d
#print axioms LS.SearchUnemployment.exercise_6_14_e
#print axioms LS.SearchUnemployment.ex616D
#print axioms LS.SearchUnemployment.ex616Je
#print axioms LS.SearchUnemployment.ex616Jo
#print axioms LS.SearchUnemployment.ex616D_pos
#print axioms LS.SearchUnemployment.exercise_6_16_a
#print axioms LS.SearchUnemployment.ex616S
#print axioms LS.SearchUnemployment.ex616_contracting
#print axioms LS.SearchUnemployment.ex_affine_iff
#print axioms LS.SearchUnemployment.exercise_6_16_b
#print axioms LS.SearchUnemployment.ex622G
#print axioms LS.SearchUnemployment.ex622_contracting
#print axioms LS.SearchUnemployment.exercise_6_22_a
#print axioms LS.SearchUnemployment.exercise_6_22_bc
#print axioms LS.SearchUnemployment.exercise_6_22_d
#print axioms LS.SearchUnemployment.exercise_6_19_a
#print axioms LS.SearchUnemployment.ex619_fixed
#print axioms LS.SearchUnemployment.exercise_6_19_b
#print axioms LS.SearchUnemployment.ex619V
#print axioms LS.SearchUnemployment.exercise_6_19_c_eval
#print axioms LS.SearchUnemployment.ex619k
#print axioms LS.SearchUnemployment.ex619_max_split
#print axioms LS.SearchUnemployment.exercise_6_19_c_newton
#print axioms LS.SearchUnemployment.ex619_k_deriv
#print axioms LS.SearchUnemployment.exercise_6_19_c
#print axioms LS.SearchUnemployment.ex613C
#print axioms LS.SearchUnemployment.exercise_6_13_mono
#print axioms LS.SearchUnemployment.exercise_6_13_disc
#print axioms LS.SearchUnemployment.ex617_row
#print axioms LS.SearchUnemployment.ex617T
#print axioms LS.SearchUnemployment.ex617_contracting
#print axioms LS.SearchUnemployment.exercise_6_17_a
#print axioms LS.SearchUnemployment.ex617Ta
#print axioms LS.SearchUnemployment.ex617a_contracting
#print axioms LS.SearchUnemployment.exercise_6_17_b
#print axioms LS.SearchUnemployment.exercise_6_18_a
#print axioms LS.SearchUnemployment.exercise_6_18_a_foc
#print axioms LS.SearchUnemployment.exercise_6_18_b
#print axioms LS.SearchUnemployment.ex624U
#print axioms LS.SearchUnemployment.ex624T
#print axioms LS.SearchUnemployment.ex624U_lip
#print axioms LS.SearchUnemployment.ex624_contracting
#print axioms LS.SearchUnemployment.exercise_6_24
#print axioms LS.SearchUnemployment.ex620U
#print axioms LS.SearchUnemployment.ex620U_prob
#print axioms LS.SearchUnemployment.ex620U_integral
#print axioms LS.SearchUnemployment.ex620T
#print axioms LS.SearchUnemployment.ex620T_measurable
#print axioms LS.SearchUnemployment.ex620T_mono
#print axioms LS.SearchUnemployment.ex620T_bound
#print axioms LS.SearchUnemployment.ex620Law
#print axioms LS.SearchUnemployment.ex620Law_integral
#print axioms LS.SearchUnemployment.ex620Law_integrable
#print axioms LS.SearchUnemployment.ex620_vol
#print axioms LS.SearchUnemployment.exercise_6_20_cdf
#print axioms LS.SearchUnemployment.ex620_uniform_cdf
#print axioms LS.SearchUnemployment.exercise_6_20_a
#print axioms LS.SearchUnemployment.ex620_key
#print axioms LS.SearchUnemployment.ex620_posPart_le
#print axioms LS.SearchUnemployment.exercise_6_20_b
#print axioms LS.SearchUnemployment.exercise_6_21_a
#print axioms LS.SearchUnemployment.ex621_lip
#print axioms LS.SearchUnemployment.exercise_6_21_exists
#print axioms LS.SearchUnemployment.exercise_6_21_unique
#print axioms LS.SearchUnemployment.exercise_6_21_cdf
#print axioms LS.SearchUnemployment.exercise_6_21_b
#print axioms LS.SearchUnemployment.ex625T
#print axioms LS.SearchUnemployment.ex625_contracting
#print axioms LS.SearchUnemployment.exercise_6_25_a
#print axioms LS.SearchUnemployment.ex625P
#print axioms LS.SearchUnemployment.ex625w
#print axioms LS.SearchUnemployment.ex625v95
#print axioms LS.SearchUnemployment.ex625v99
#print axioms LS.SearchUnemployment.ex625P_stoch
#print axioms LS.SearchUnemployment.ex625_not_monotone
#print axioms LS.SearchUnemployment.exercise_6_25_c
#print axioms LS.SearchUnemployment.exercise_6_25_b
#print axioms LS.SearchUnemployment.exercise_6_25_d
#print axioms LS.SearchUnemployment.ex626State
#print axioms LS.SearchUnemployment.exercise_6_26_a
#print axioms LS.SearchUnemployment.ex626P
#print axioms LS.SearchUnemployment.exercise_6_26_b
#print axioms LS.SearchUnemployment.exercise_6_26_c
#print axioms LS.SearchUnemployment.ex627A
#print axioms LS.SearchUnemployment.ex627A_diff
#print axioms LS.SearchUnemployment.ex627_absorb
#print axioms LS.SearchUnemployment.ex627_contracting
#print axioms LS.SearchUnemployment.ex627M
#print axioms LS.SearchUnemployment.ex627M_eq
#print axioms LS.SearchUnemployment.ex627M_lip
#print axioms LS.SearchUnemployment.ex627M_lipschitz
#print axioms LS.SearchUnemployment.ex627Phi
#print axioms LS.SearchUnemployment.ex627Phi_contracting
#print axioms LS.SearchUnemployment.ex627R
#print axioms LS.SearchUnemployment.ex627V
#print axioms LS.SearchUnemployment.exercise_6_27_a
#print axioms LS.SearchUnemployment.exercise_6_27_b
