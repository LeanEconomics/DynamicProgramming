/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Jovanovic
import Mathlib.MeasureTheory.Integral.Prod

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
