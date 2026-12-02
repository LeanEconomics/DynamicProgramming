/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import PISOnTheJobSearch.Search

/-!
# §4.3: the option value of a job with on-the-job search

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §4.3, pp. 112–113, (4.48)–(4.56). With
`f = θq(θ)`, `a = 1/(r + λ + f)`, `b = 1/(r + λ)` and the net normalised gain from search
`K = βcθ/(1 − β) − σ/p`, the job values on `(R, 1]` are `Jˢ(s) = (1 − β)p·a(s − R)` (4.43) and
`Jⁿˢ(s) = (1 − β)p·b(s − R − K)` (4.49), so the normalised option value of (4.51) is
`Λ = ∫ max(a(s − R), b(s − R − K), 0) dG(s)` (`option_H`, `option_Lam`). The pointwise maximum is
taken over the two linear values, which is the book's `max(Jⁿˢ, Jˢ)` inside the integral.

* `option_h_eq`, `eq_4_51`: when `(b − a)(S − R) = bK` (this is (4.44)) and `S ≥ R`, the integrand
  is `a(s − R)⁺ + (b − a)(s − S)⁺`, so `Λ = aΦ(R) + (b − a)Φ(S)` with Chapter 2's (Miao's)
  `Φ(c) = ∫_c^1 (s − c)dG(s)`; `eq_4_48`: `λ∫_R^1 max(Jⁿˢ, Jˢ)dG = λ(1 − β)pΛ`, and the integral
  splits as `∫_R^S Jˢ dG + ∫_S^1 Jⁿˢ dG`.
* `eq_4_50`, `option_envelope_max`, `option_envelope_deriv`: the printed (4.50), as a function
  `F(S′)` of the split point, equals `aΦ(R) + (b − a)Φ(S′) + ((b − a)(S′ − R) − bK)(1 − G(S′))`;
  it is maximised at the `S` of (4.44), where it equals `Λ`, and its derivative there is zero at
  a non-atom of `G` (the envelope step, "`Λ(.)` is locally independent of `S`").
* `eq_4_52`: `Λ` is antitone in `θ`, strictly when jobs above `R` have positive probability;
  `eq_4_53`, `eq_4_54`, `eq_4_56`: the derivatives in `R` and `σ` (at non-atoms of `G`), and the
  positive slope `1 + λ∂Λ/∂R > 0` of the job destruction curve.
* `option_H_le_shift`, `option_H_sub_le`: the comparison bounds used for uniqueness and the
  comparative statics.

Departure: (4.51) reuses the symbol `Λ` for the normalised option value `Λ/(λ(1 − β)p)`; here
the latter is `option_Lam`. The integral `∫_R^1` is over `(R, ∞)` against a probability measure.
-/

namespace Pissarides.OnTheJobSearch

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The integrand of the normalised option value: `max(a(s − R), b(s − T), 0)`, where `a(s − R)`
and `b(s − T)` are the normalised values of a job at `s` with and without search. -/
def option_h (a b R T s : ℝ) : ℝ := max (max (a * (s - R)) (b * (s - T))) 0

/-- The normalised option value `∫ max(a(s − R), b(s − T), 0) dG(s)`. -/
noncomputable def option_H (μ : Measure ℝ) (a b R T : ℝ) : ℝ := ∫ s, option_h a b R T s ∂μ

/-- Pissarides, (4.51), p. 112: the normalised option value `Λ(R, θ, σ)`, with `f = θq(θ)` and
`K = βcθ/(1 − β) − σ/p`. -/
noncomputable def option_Lam (μ : Measure ℝ) (r lam f K R : ℝ) : ℝ :=
  option_H μ (1 / (r + lam + f)) (1 / (r + lam)) R (R + K)

/-- The integrand is nonnegative. -/
theorem option_h_nonneg (a b R T s : ℝ) : 0 ≤ option_h a b R T s := le_max_right _ _

/-- The integrand is integrable when the productivity distribution has a mean. -/
theorem option_h_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (a b R T : ℝ) :
    Integrable (fun s => option_h a b R T s) μ := by
  have hA : Integrable (fun s => a * (s - R)) μ := (hint.sub (integrable_const R)).const_mul a
  have hB : Integrable (fun s => b * (s - T)) μ := (hint.sub (integrable_const T)).const_mul b
  refine Integrable.mono' (hA.abs.add hB.abs) ?_ (Eventually.of_forall fun s => ?_)
  · unfold option_h
    exact (((continuous_const.mul (continuous_id.sub continuous_const)).max
      (continuous_const.mul (continuous_id.sub continuous_const))).max
      continuous_const).aestronglyMeasurable
  · simp only [option_h, Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le (max_le ?_ ?_) (by positivity)
    · have := le_abs_self (a * (s - R)); have := abs_nonneg (b * (s - T)); linarith
    · have := le_abs_self (b * (s - T)); have := abs_nonneg (a * (s - R)); linarith

/-- Pissarides, (4.48)–(4.50), p. 112: when `(b − a)(S − R) = b(T − R)` (the search condition
(4.44)), `0 ≤ a ≤ b` and `R ≤ S`, the integrand is `a(s − R)⁺ + (b − a)(s − S)⁺`: the job is worth
more with search on `(R, S]` and without it above `S`. -/
theorem option_h_eq {a b R S T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S)
    (h44 : (b - a) * (S - R) = b * (T - R)) (s : ℝ) :
    option_h a b R T s = a * max (s - R) 0 + (b - a) * max (s - S) 0 := by
  have key : b * (s - T) = a * (s - R) + (b - a) * (s - S) := by linear_combination h44
  unfold option_h
  rw [key]
  rcases le_total s R with h1 | h1
  · have e1 : max (s - R) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (s - S) 0 = 0 := max_eq_right (by linarith)
    have hA : a * (s - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
    have hB : (b - a) * (s - S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [e1, e2, max_eq_right (max_le hA (by linarith))]
    ring
  · rcases le_total s S with h2 | h2
    · have e1 : max (s - R) 0 = s - R := max_eq_left (by linarith)
      have e2 : max (s - S) 0 = 0 := max_eq_right (by linarith)
      have hA : 0 ≤ a * (s - R) := mul_nonneg ha (by linarith)
      have hB : (b - a) * (s - S) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [e1, e2, max_eq_left (by linarith : a * (s - R) + (b - a) * (s - S) ≤ a * (s - R)),
        max_eq_left hA]
      ring
    · have e1 : max (s - R) 0 = s - R := max_eq_left (by linarith)
      have e2 : max (s - S) 0 = s - S := max_eq_left (by linarith)
      have hA : 0 ≤ a * (s - R) := mul_nonneg ha (by linarith)
      have hB : 0 ≤ (b - a) * (s - S) := mul_nonneg (by linarith) (by linarith)
      rw [e1, e2, max_eq_right (by linarith : a * (s - R) ≤ a * (s - R) + (b - a) * (s - S)),
        max_eq_left (by linarith)]

/-- Pissarides, (4.50)–(4.51), p. 112: under the search condition (4.44),
`Λ = a∫_R^1 (s − R)dG + (b − a)∫_S^1 (s − S)dG = aΦ(R) + (b − a)Φ(S)`. -/
theorem eq_4_51 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b R S T : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S)
    (h44 : (b - a) * (S - R) = b * (T - R)) :
    option_H μ a b R T = a * jd_Phi μ R + (b - a) * jd_Phi μ S := by
  unfold option_H
  simp only [option_h_eq ha hab hRS h44]
  rw [integral_add ((jd_Phi_integrable hint R).const_mul a)
    ((jd_Phi_integrable hint S).const_mul (b - a)), integral_const_mul, integral_const_mul]
  rfl

/-- Pissarides, (4.48), p. 112: with `Jˢ(s) = κa(s − R)` (4.43) and `Jⁿˢ(s) = κb(s − T)` (4.49),
`κ = (1 − β)p ≥ 0`, `T ≥ R` and `a ≥ 0`: `∫_R^1 max(Jⁿˢ(s), Jˢ(s))dG(s) = κΛ`, and under the search
condition (4.44) (`0 ≤ a ≤ b`, `R ≤ S`) the integral splits as
`∫_R^S Jˢ(s)dG(s) + ∫_S^1 Jⁿˢ(s)dG(s)`. -/
theorem eq_4_48 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {κ a b R S T : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hab : a ≤ b) (hRS : R ≤ S) (hRT : R ≤ T)
    (h44 : (b - a) * (S - R) = b * (T - R)) :
    ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ = κ * option_H μ a b R T ∧
      ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ =
        (∫ s in Set.Ioc R S, κ * (a * (s - R)) ∂μ) + ∫ s in Set.Ioi S, κ * (b * (s - T)) ∂μ := by
  have hI : ∀ s, max (κ * (b * (s - T))) (κ * (a * (s - R))) =
      κ * max (a * (s - R)) (b * (s - T)) := fun s => by
    rw [mul_max_of_nonneg _ _ hκ, max_comm]
  have hzero : ∀ s ∉ Set.Ioi R, κ * option_h a b R T s = 0 := fun s hs => by
    simp only [Set.mem_Ioi, not_lt] at hs
    unfold option_h
    rw [max_eq_right]; · ring
    refine max_le (mul_nonpos_of_nonneg_of_nonpos ha (by linarith)) ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h1 : ∫ s in Set.Ioi R, max (κ * (b * (s - T))) (κ * (a * (s - R))) ∂μ =
      κ * option_H μ a b R T := by
    unfold option_H
    rw [← integral_const_mul]
    have e : (fun s => κ * option_h a b R T s) =
        (Set.Ioi R).indicator (fun s => κ * option_h a b R T s) := by
      funext s
      by_cases hs : s ∈ Set.Ioi R
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs, hzero s hs]
    rw [e, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [hI]
    unfold option_h
    rw [max_eq_left (le_max_of_le_left (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hs))))]
  refine ⟨h1, ?_⟩
  -- the split at `S`
  have hiA : Integrable (fun s => κ * (a * (s - R))) μ :=
    ((hint.sub (integrable_const R)).const_mul a).const_mul κ
  have hiB : Integrable (fun s => κ * (b * (s - T))) μ :=
    ((hint.sub (integrable_const T)).const_mul b).const_mul κ
  have hiM : Integrable (fun s => max (κ * (b * (s - T))) (κ * (a * (s - R)))) μ :=
    hiB.sup hiA
  rw [← Set.Ioc_union_Ioi_eq_Ioi hRS, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hiM.integrableOn hiM.integrableOn]
  have key : ∀ s, b * (s - T) = a * (s - R) + (b - a) * (s - S) := fun s => by
    linear_combination h44
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have : κ * (b * (s - T)) ≤ κ * (a * (s - R)) := by
      rw [key]
      exact mul_le_mul_of_nonneg_left (by
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ b - a)
          (by linarith [hs.2] : s - S ≤ 0)
        linarith) hκ
    exact max_eq_right this
  · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have : κ * (a * (s - R)) ≤ κ * (b * (s - T)) := by
      rw [key]
      exact mul_le_mul_of_nonneg_left (by
        have := mul_nonneg (by linarith : 0 ≤ b - a) (by linarith [hs.out] : 0 ≤ s - S)
        linarith) hκ
    exact max_eq_left this

/-- A bound complementing Miao's `jd_Phi_gap`: for `c′ ≤ c`,
`Φ(c′) − Φ(c) ≤ (c − c′)μ(c′, ∞)`. -/
theorem option_Phi_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {c c' : ℝ} (h : c' ≤ c) :
    jd_Phi μ c' - jd_Phi μ c ≤ (c - c') * μ.real (Set.Ioi c') := by
  unfold jd_Phi
  rw [← integral_sub (jd_Phi_integrable hint c') (jd_Phi_integrable hint c)]
  have e : ∫ z, (Set.Ioi c').indicator (fun _ => c - c') z ∂μ = (c - c') * μ.real (Set.Ioi c') := by
    rw [integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, mul_comm]
  rw [← e]
  refine integral_mono ((jd_Phi_integrable hint c').sub (jd_Phi_integrable hint c))
    ((integrable_const _).indicator measurableSet_Ioi) fun z => ?_
  by_cases hz : z ∈ Set.Ioi c'
  · rw [Set.indicator_of_mem hz]
    simp only [Set.mem_Ioi] at hz
    rcases le_total (z - c) 0 with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right h1]; linarith
    · rw [max_eq_left (by linarith), max_eq_left h1]; linarith
  · rw [Set.indicator_of_notMem hz]
    simp only [Set.mem_Ioi, not_lt] at hz
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp

/-- `∫_{S′}^1 (s − R)dG(s) = Φ(S′) + (S′ − R)(1 − G(S′))`. -/
theorem option_int_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (R S' : ℝ) :
    ∫ s in Set.Ioi S', (s - R) ∂μ = jd_Phi μ S' + (S' - R) * μ.real (Set.Ioi S') := by
  rw [jd_Phi_eq_setIntegral]
  have e : (fun s : ℝ => s - R) = fun s => (s - S') + (S' - R) := by funext s; ring
  have h1 : Integrable (fun s : ℝ => s - S') (μ.restrict (Set.Ioi S')) :=
    (hint.sub (integrable_const S')).integrableOn
  rw [e, integral_add (f := fun s => s - S') (g := fun _ => S' - R) h1 (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm]

/-- Pissarides, (4.50), p. 112, as a function of the split point `S′`: the normalised option
value `a∫_R^{S′}(s − R)dG + b∫_{S′}^1 (s − R)dG − bK(1 − G(S′))` (divided by `λ(1 − β)p`). -/
noncomputable def option_F (μ : Measure ℝ) (a b K R S' : ℝ) : ℝ :=
  a * (∫ s in Set.Ioc R S', (s - R) ∂μ) + b * (∫ s in Set.Ioi S', (s - R) ∂μ) -
    b * K * μ.real (Set.Ioi S')

/-- Pissarides, (4.50), p. 112: for `R ≤ S′`, the printed expression equals
`aΦ(R) + (b − a)Φ(S′) + ((b − a)(S′ − R) − bK)(1 − G(S′))`. -/
theorem eq_4_50 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b K R S' : ℝ} (hRS : R ≤ S') :
    option_F μ a b K R S' = a * jd_Phi μ R + (b - a) * jd_Phi μ S' +
      ((b - a) * (S' - R) - b * K) * μ.real (Set.Ioi S') := by
  have hi : IntegrableOn (fun s : ℝ => s - R) Set.univ μ :=
    (hint.sub (integrable_const R)).integrableOn
  have hsplit : ∫ s in Set.Ioi R, (s - R) ∂μ =
      (∫ s in Set.Ioc R S', (s - R) ∂μ) + ∫ s in Set.Ioi S', (s - R) ∂μ := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hRS, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hi.mono_set (Set.subset_univ _)) (hi.mono_set (Set.subset_univ _))]
  have hR : jd_Phi μ R = ∫ s in Set.Ioi R, (s - R) ∂μ := jd_Phi_eq_setIntegral μ R
  have hS := option_int_Ioi hint R S'
  unfold option_F
  rw [hS]
  have : ∫ s in Set.Ioc R S', (s - R) ∂μ =
      jd_Phi μ R - (jd_Phi μ S' + (S' - R) * μ.real (Set.Ioi S')) := by
    rw [hR, hsplit, hS]; ring
  rw [this]
  ring

/-- Pissarides, p. 112 ("Noting (4.44), we establish that `Λ(.)` is locally independent of `S`, by
the envelope theorem"): when `S` satisfies the search condition (4.44), `(b − a)(S − R) = bK`, with
`0 ≤ a ≤ b` and `R ≤ S`, the expression (4.50) is maximised over split points `S′ ≥ R` at `S`, where
it equals `Λ = aΦ(R) + (b − a)Φ(S)`. -/
theorem option_envelope_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b K R S S' : ℝ} (hab : a ≤ b) (hRS : R ≤ S)
    (hRS' : R ≤ S') (h44 : (b - a) * (S - R) = b * K) :
    option_F μ a b K R S = a * jd_Phi μ R + (b - a) * jd_Phi μ S ∧
      option_F μ a b K R S' ≤ option_F μ a b K R S := by
  rw [eq_4_50 hint hRS, eq_4_50 hint hRS', h44]
  refine ⟨by ring, ?_⟩
  have hba : 0 ≤ b - a := by linarith
  have key : jd_Phi μ S' + (S' - S) * μ.real (Set.Ioi S') ≤ jd_Phi μ S := by
    rcases le_total S S' with h | h
    · have := jd_Phi_gap hint h; linarith
    · have := option_Phi_sub_le hint h; linarith
  have e : (b - a) * (S' - R) - b * K = (b - a) * (S' - S) := by linear_combination h44
  rw [e]
  have := mul_le_mul_of_nonneg_left key hba
  nlinarith

/-- The tail probability `μ(S′, ∞)` is continuous at a point `S` without an atom. -/
theorem option_tail_continuousAt {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : ℝ}
    (hS : μ {S} = 0) : Tendsto (fun r => μ.real (Set.Icc (S - r) (S + r))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r => Set.Icc (S - r) (S + r))
    (a := (0 : ℝ)) (fun r _ => measurableSet_Icc.nullMeasurableSet)
    (fun i j _ hij => Set.Icc_subset_Icc (by linarith) (by linarith))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hint' : (⋂ r > (0 : ℝ), Set.Icc (S - r) (S + r)) = {S} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro hz
      by_contra hne
      have hpos : 0 < |z - S| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have := hz (|z - S| / 2) (by linarith)
      rcases le_total 0 (z - S) with h1 | h1
      · rw [abs_of_nonneg h1] at hpos this; linarith [this.2]
      · rw [abs_of_nonpos h1] at hpos this; linarith [this.1]
    · rintro rfl r hr
      constructor <;> linarith
  rw [hint', hS] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h2

/-- Pissarides, p. 112 (the envelope theorem): at a point `S` without an atom, the derivative of
(4.50) with respect to the split point vanishes at the `S` of (4.44): `F′(S) = 0`. (The bound
`0 ≤ F(S) − F(S + h) ≤ (b − a)|h|μ[S − |h|, S + |h|]` is second order.) -/
theorem option_envelope_deriv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a b K R S : ℝ} (hab : a ≤ b) (hRS : R < S)
    (h44 : (b - a) * (S - R) = b * K) (hS : μ {S} = 0) :
    HasDerivAt (fun S' => option_F μ a b K R S') 0 S := by
  set g : ℝ → ℝ := fun r => μ.real (Set.Icc (S - r) (S + r)) with hg
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := option_tail_continuousAt hS
  have hba : 0 ≤ b - a := by linarith
  -- the second-order bound
  have hbound : ∀ h : ℝ, R ≤ S + h →
      |option_F μ a b K R (S + h) - option_F μ a b K R S| ≤ (b - a) * (|h| * g |h|) := by
    intro h hRh
    rw [eq_4_50 hint hRh, eq_4_50 hint hRS.le]
    have e : (b - a) * (S + h - R) - b * K = (b - a) * h := by linear_combination h44
    have e2 : (b - a) * (S - R) - b * K = 0 := by linear_combination h44
    rw [e, e2]
    have hD : a * jd_Phi μ R + (b - a) * jd_Phi μ (S + h) + (b - a) * h * μ.real (Set.Ioi (S + h)) -
        (a * jd_Phi μ R + (b - a) * jd_Phi μ S + 0 * μ.real (Set.Ioi S)) =
        (b - a) * (jd_Phi μ (S + h) - jd_Phi μ S + h * μ.real (Set.Ioi (S + h))) := by ring
    rw [hD, abs_mul, abs_of_nonneg hba]
    refine mul_le_mul_of_nonneg_left ?_ hba
    have hgm : ∀ {u v : ℝ}, S - |h| ≤ u → v ≤ S + |h| → μ.real (Set.Ioc u v) ≤ g |h| :=
      fun hu hv => measureReal_mono (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rcases le_total 0 h with h0 | h0
    · -- `h ≥ 0`
      have hl := jd_Phi_gap hint (by linarith : S ≤ S + h)
      have hu := option_Phi_sub_le hint (by linarith : S ≤ S + h)
      have hsplit : μ.real (Set.Ioi S) = μ.real (Set.Ioc S (S + h)) + μ.real (Set.Ioi (S + h)) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : S ≤ S + h),
          measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
      have hgm' := hgm (u := S) (v := S + h) (by linarith [abs_nonneg h])
        (by rw [abs_of_nonneg h0])
      have hG0 : 0 ≤ μ.real (Set.Ioc S (S + h)) := measureReal_nonneg
      have hp := mul_le_mul_of_nonneg_left hgm' h0
      generalize g |h| = G at hp ⊢
      rw [abs_of_nonneg h0, abs_le]
      have : 0 ≤ h * μ.real (Set.Ioc S (S + h)) := mul_nonneg h0 hG0
      constructor
      · nlinarith
      · nlinarith
    · -- `h ≤ 0`
      have hl := jd_Phi_gap hint (by linarith : S + h ≤ S)
      have hu := option_Phi_sub_le hint (by linarith : S + h ≤ S)
      have hsplit : μ.real (Set.Ioi (S + h)) =
          μ.real (Set.Ioc (S + h) S) + μ.real (Set.Ioi S) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : S + h ≤ S),
          measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
      have hgm' := hgm (u := S + h) (v := S) (by rw [abs_of_nonpos h0]; linarith)
        (by linarith [abs_nonneg h])
      have hG0 : 0 ≤ μ.real (Set.Ioc (S + h) S) := measureReal_nonneg
      have hp := mul_le_mul_of_nonneg_left hgm' (neg_nonneg.mpr h0)
      generalize g |h| = G at hp ⊢
      rw [abs_of_nonpos h0, abs_le]
      have : 0 ≤ -h * μ.real (Set.Ioc (S + h) S) := mul_nonneg (neg_nonneg.mpr h0) hG0
      constructor
      · nlinarith
      · nlinarith
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hbe : 0 < (b - a) + 1 := by linarith
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / ((b - a) + 1) by positivity))
  obtain ⟨r₀, hr₀, hr₀pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr₀pos : (0 : ℝ) < r₀ := hr₀pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hr₀pos (sub_pos.mpr hRS))] with h hh
  have hh' : |h| < min r₀ (S - R) := by simpa [Real.dist_eq] using hh
  have hRh : R ≤ S + h := by
    have := neg_abs_le h
    have := min_le_right r₀ (S - R)
    linarith
  have hgle : g |h| ≤ g r₀ := measureReal_mono (Set.Icc_subset_Icc
    (by linarith [min_le_left r₀ (S - R)]) (by linarith [min_le_left r₀ (S - R)]))
  have hg0 : 0 ≤ g |h| := measureReal_nonneg
  have hgr : g r₀ < ε / ((b - a) + 1) := hr₀
  rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |option_F μ a b K R (S + h) - option_F μ a b K R S| ≤ (b - a) * (|h| * g |h|) :=
        hbound h hRh
    _ ≤ ((b - a) + 1) * (|h| * (ε / ((b - a) + 1))) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (by linarith)
          (abs_nonneg h)) (by positivity) hbe.le
    _ = ε * |h| := by field_simp

/-- Pissarides, (4.52), p. 112: `∂Λ/∂θ < 0`. Globally: if the arrival rate of jobs rises
(`a′ ≤ a`, i.e. `θq(θ)` rises) and the gain from search rises (`T ≤ T′`, i.e. `K` rises), the
option value falls; strictly if `a′ < a`, `T < T′`, `b > 0` and `μ(R, ∞) > 0`. -/
theorem eq_4_52 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a a' b R T T' : ℝ} (ha' : 0 ≤ a') (haa : a' ≤ a) (hb : 0 ≤ b) (hT : T ≤ T') :
    option_H μ a' b R T' ≤ option_H μ a b R T ∧
      (a' < a → T < T' → 0 < b → 0 < μ (Set.Ioi R) →
        option_H μ a' b R T' < option_H μ a b R T) := by
  have hpt : ∀ s, option_h a' b R T' s ≤ option_h a b R T s := fun s => by
    unfold option_h
    refine max_le (max_le ?_ ?_) (le_max_right _ _)
    · rcases le_total s R with h | h
      · exact le_max_of_le_right (mul_nonpos_of_nonneg_of_nonpos ha' (by linarith))
      · exact le_max_of_le_left (le_max_of_le_left
          (mul_le_mul_of_nonneg_right haa (by linarith)))
    · exact le_max_of_le_left (le_max_of_le_right
        (mul_le_mul_of_nonneg_left (by linarith) hb))
  refine ⟨integral_mono (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _) hpt,
    fun hlt hTT hb0 hpos => ?_⟩
  have hFi : Integrable (fun s => option_h a b R T s - option_h a' b R T' s) μ :=
    (option_h_integrable hint a b R T).sub (option_h_integrable hint a' b R T')
  have hF0 : (0 : ℝ → ℝ) ≤ᵐ[μ] fun s => option_h a b R T s - option_h a' b R T' s :=
    Eventually.of_forall fun s => by simp only [Pi.zero_apply]; linarith [hpt s]
  have hdiff : 0 < ∫ s, (option_h a b R T s - option_h a' b R T' s) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae hF0 hFi).mpr ?_
    refine lt_of_lt_of_le hpos (measure_mono fun s hs => ?_)
    simp only [Set.mem_Ioi] at hs
    simp only [Function.mem_support]
    have h0 : 0 < a * (s - R) := by
      have : 0 < a := lt_of_le_of_lt ha' hlt
      exact mul_pos this (by linarith)
    have hle : a * (s - R) ≤ option_h a b R T s := le_max_of_le_left (le_max_left _ _)
    have hlt' : option_h a' b R T' s < option_h a b R T s := by
      unfold option_h
      refine max_lt (max_lt ?_ ?_) (by unfold option_h at hle; linarith)
      · unfold option_h at hle
        have := mul_lt_mul_of_pos_right hlt (by linarith : 0 < s - R)
        linarith
      · have := mul_lt_mul_of_pos_left (by linarith : s - T' < s - T) hb0
        exact lt_of_lt_of_le this (le_max_of_le_left (le_max_right _ _))
    linarith
  rw [integral_sub (option_h_integrable hint _ _ _ _) (option_h_integrable hint _ _ _ _)] at hdiff
  unfold option_H
  linarith

/-- Pissarides, (4.53), p. 112: at fixed `θ` and `σ` the search condition (4.44) fixes `S − R = D`,
so `Λ(R) = aΦ(R) + (b − a)Φ(R + D)`; at non-atoms `R` and `S = R + D` of `G`,
`∂Λ/∂R = −(1 − G(S))/(r + λ) − (G(S) − G(R))/(r + λ + θq(θ)) < 0` (here `b = 1/(r + λ)`,
`a = 1/(r + λ + θq(θ))`, written with `1 − G(c) = μ(c, ∞)`). -/
theorem eq_4_53 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {a b D R : ℝ} (hR : μ {R} = 0) (hS : μ {R + D} = 0) :
    HasDerivAt (fun R' => a * jd_Phi μ R' + (b - a) * jd_Phi μ (R' + D))
      (-(b * (1 - jd_G μ (R + D))) - a * (jd_G μ (R + D) - jd_G μ R)) R := by
  have h1 := (jd_Phi_hasDerivAt hint hR).const_mul a
  have h2 : HasDerivAt (fun y => jd_Phi μ (y + D)) (-μ.real (Set.Ioi (R + D))) R :=
    (jd_Phi_hasDerivAt hint hS).comp_add_const R D
  convert h1.add (h2.const_mul (b - a)) using 1
  rw [← jd_one_sub_G μ R, ← jd_one_sub_G μ (R + D)]
  ring

/-- Pissarides, (4.53), p. 112, the sign: `∂Λ/∂R < 0` when `0 < a ≤ b`, given that
`G(S) ≤ 1` and `G(R) < 1` (some shocks lead to continuing jobs). -/
theorem option_dLam_dR_neg {a b GR GS : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS1 : GS ≤ 1) (hR1 : GR < 1) : -(b * (1 - GS)) - a * (GS - GR) < 0 := by
  have h1 : a * (1 - GS) ≤ b * (1 - GS) := mul_le_mul_of_nonneg_right hab (by linarith)
  have h2 : 0 < a * (1 - GR) := mul_pos ha (by linarith)
  nlinarith

/-- Pissarides, (4.54), p. 112: "Also trivially `∂Λ/∂σ = (1 − G(S))/((r + λ)p) > 0`": at fixed `R`
and `θ`, (4.44) gives `S(σ) = R + (r + λ + θq(θ))(βc/((1 − β)q(θ)) − σ/(pθq(θ)))`, and at a non-atom
`S` of `G`, `d/dσ [aΦ(R) + (b − a)Φ(S(σ))] = (1 − G(S))/((r + λ)p)` (with `f = θq(θ) > 0`,
`a = 1/(r + λ + f)`, `b = 1/(r + λ)`). -/
theorem eq_4_54 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {r lam f p k R σ : ℝ} (hrl : 0 < r + lam) (hf : 0 < f) (hp : p ≠ 0)
    (hS : μ {R + (r + lam + f) * (k - σ / p / f)} = 0) :
    HasDerivAt (fun σ' => 1 / (r + lam + f) * jd_Phi μ R +
        (1 / (r + lam) - 1 / (r + lam + f)) * jd_Phi μ (R + (r + lam + f) * (k - σ' / p / f)))
      ((1 - jd_G μ (R + (r + lam + f) * (k - σ / p / f))) / ((r + lam) * p)) σ := by
  have hlin : HasDerivAt (fun σ' => R + (r + lam + f) * (k - σ' / p / f))
      (-((r + lam + f) / (p * f))) σ := by
    have h0 : HasDerivAt (fun σ' : ℝ => σ' / p / f) (1 / p / f) σ :=
      ((hasDerivAt_id σ).div_const p).div_const f
    have := ((h0.const_sub k).const_mul (r + lam + f)).const_add R
    convert this using 1
    field_simp
  have h2 := (jd_Phi_hasDerivAt hint hS).comp σ hlin
  refine ((hasDerivAt_const σ (1 / (r + lam + f) * jd_Phi μ R)).add
    (h2.const_mul (1 / (r + lam) - 1 / (r + lam + f)))).congr_deriv ?_
  rw [← jd_one_sub_G]
  have h3 : 0 < r + lam + f := by linarith
  field_simp
  ring

/-- Pissarides, (4.56), p. 113: "The job destruction condition (4.55) is upward-sloping because by
substitution, `1 + λ∂Λ/∂R > 0`": with `∂Λ/∂R` from (4.53), `λ ≥ 0`, `r > 0`. -/
theorem eq_4_56 {r lam f GR GS : ℝ} (hr : 0 < r) (hlam : 0 ≤ lam) (hf : 0 ≤ f) (hRS : GR ≤ GS)
    (hR0 : 0 ≤ GR) :
    0 < 1 + lam * (-(1 / (r + lam) * (1 - GS)) - 1 / (r + lam + f) * (GS - GR)) := by
  have hrl : 0 < r + lam := by linarith
  have hrf : 0 < r + lam + f := by linarith
  have ha : 1 / (r + lam + f) ≤ 1 / (r + lam) := one_div_le_one_div_of_le hrl (by linarith)
  have hb : lam * (1 / (r + lam)) < 1 := by
    rw [mul_one_div, div_lt_one hrl]; linarith
  have hsum : 1 / (r + lam) * (1 - GS) + 1 / (r + lam + f) * (GS - GR) ≤ 1 / (r + lam) := by
    have := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ GS - GR)
    have : 0 ≤ 1 / (r + lam) * GR := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left hsum hlam
  linarith

/-- The comparison bound behind uniqueness and the comparative statics: if `0 ≤ a′ ≤ a ≤ b`,
`d ≥ 0`, `R − d ≤ R′` and `T − d ≤ T′`, then `Λ(a′, R′, T′) ≤ Λ(a, R, T) + bd` (moving both
thresholds down by at most `d` raises the option value by at most `bd`). -/
theorem option_H_le_shift {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a a' b d R R' T T' : ℝ} (ha' : 0 ≤ a') (haa : a' ≤ a)
    (hab : a ≤ b) (hd : 0 ≤ d) (hR : R - d ≤ R') (hT : T - d ≤ T') :
    option_H μ a' b R' T' ≤ option_H μ a b R T + b * d := by
  have hpt : ∀ s, option_h a' b R' T' s ≤ option_h a b R T s + b * d := fun s => by
    have hb0 : 0 ≤ b := by linarith
    have hbd : 0 ≤ b * d := mul_nonneg hb0 hd
    have hmax : max (a * (s - R)) 0 ≤ option_h a b R T s :=
      max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
    unfold option_h at hmax ⊢
    refine max_le (max_le ?_ ?_) (by linarith [le_max_right (max (a * (s - R)) (b * (s - T))) 0])
    · rcases le_total (s - R') 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ha' h
        linarith [le_max_right (max (a * (s - R)) (b * (s - T))) 0]
      · have h1 : a' * (s - R') ≤ a * (s - R') := mul_le_mul_of_nonneg_right haa h
        have h2 : a * (s - R') ≤ a * (s - R) + a * d := by nlinarith
        have h3 : a * d ≤ b * d := mul_le_mul_of_nonneg_right hab hd
        have h4 : a * (s - R) ≤ max (a * (s - R)) 0 := le_max_left _ _
        linarith
    · have : b * (s - T') ≤ b * (s - T) + b * d := by nlinarith
      linarith [le_max_right (a * (s - R)) (b * (s - T)),
        le_max_left (max (a * (s - R)) (b * (s - T))) 0]
  unfold option_H
  have := integral_mono (f := fun s => option_h a' b R' T' s)
    (g := fun s => option_h a b R T s + b * d) (option_h_integrable hint a' b R' T')
    ((option_h_integrable hint a b R T).add (integrable_const (b * d))) hpt
  have e : ∫ s, (option_h a b R T s + b * d) ∂μ = ∫ s, option_h a b R T s ∂μ + b * d := by
    rw [integral_add (option_h_integrable hint _ _ _ _) (integrable_const _)]
    simp
  linarith

/-- The bound behind "`S` falls" (`SearchCost`): if `0 ≤ a₁ ≤ a₂` and `R₁ ≤ R₂`, then
`Λ(a₁, R₁, T₁) − Λ(a₂, R₂, T₂) ≤ max(a₂(R₂ − R₁), b(T₂ − T₁))`. -/
theorem option_H_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a₁ a₂ b R₁ R₂ T₁ T₂ : ℝ} (ha₁ : 0 ≤ a₁) (haa : a₁ ≤ a₂)
    (hR : R₁ ≤ R₂) :
    option_H μ a₁ b R₁ T₁ - option_H μ a₂ b R₂ T₂ ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
  have hM0 : 0 ≤ max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) :=
    le_max_of_le_left (mul_nonneg (by linarith) (by linarith))
  have hpt : ∀ s, option_h a₁ b R₁ T₁ s ≤
      option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := fun s => by
    have h2a : a₂ * (s - R₂) ≤ option_h a₂ b R₂ T₂ s := le_max_of_le_left (le_max_left _ _)
    have h2b : b * (s - T₂) ≤ option_h a₂ b R₂ T₂ s := le_max_of_le_left (le_max_right _ _)
    have h20 : 0 ≤ option_h a₂ b R₂ T₂ s := le_max_right _ _
    have hMa := le_max_left (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))
    have hMb := le_max_right (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))
    unfold option_h at h2a h2b h20 ⊢
    refine max_le (max_le ?_ ?_) (by linarith)
    · rcases le_total (s - R₁) 0 with h | h
      · have := mul_nonpos_of_nonneg_of_nonpos ha₁ h; linarith
      · have h1 : a₁ * (s - R₁) ≤ a₂ * (s - R₁) := mul_le_mul_of_nonneg_right haa h
        have h3 : a₂ * (s - R₁) = a₂ * (s - R₂) + a₂ * (R₂ - R₁) := by ring
        linarith
    · have : b * (s - T₁) = b * (s - T₂) + b * (T₂ - T₁) := by ring
      linarith
  unfold option_H
  have := integral_mono (f := fun s => option_h a₁ b R₁ T₁ s)
    (g := fun s => option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)))
    (option_h_integrable hint a₁ b R₁ T₁)
    ((option_h_integrable hint a₂ b R₂ T₂).add (integrable_const _)) hpt
  have e : ∫ s, (option_h a₂ b R₂ T₂ s + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁))) ∂μ =
      ∫ s, option_h a₂ b R₂ T₂ s ∂μ + max (a₂ * (R₂ - R₁)) (b * (T₂ - T₁)) := by
    rw [integral_add (option_h_integrable hint _ _ _ _) (integrable_const _)]
    simp
  linarith

end Pissarides.OnTheJobSearch
