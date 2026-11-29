/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Notation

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
