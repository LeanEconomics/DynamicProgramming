/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.Exercises6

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
