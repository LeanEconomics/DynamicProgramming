/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import SearchAndMatching.JDDistribution
import PISJobDestruction.Distribution
import AKMMFrictionalLaborMarkets.MeanPreserving

/-!
# The distribution of match-specific productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.1, p. 146, §6.2, p. 149, and §6.3,
p. 152. Each job-worker meeting draws a match productivity `α` from a distribution `G` "with
finite range normalized to `0 ≤ α ≤ 1`". As in Chapter 2 (`PISJobDestruction.Distribution`), `G`
is a probability measure `μ` on `ℝ` with an integrable identity; `jd_G μ a = μ(−∞, a]` is the
distribution function and `jd_Phi μ a = ∫ max(s − a, 0) dμ` is the option-value integral
`∫_a^1 (s − a) dG(s)` (both Miao's, imported).

The chapter's conditional means `α^e = E(α | α ≥ α_r)` ((6.11), (6.17)) are
`distribution_condAvg μ a f = (∫_{(a,∞)} f dμ)/μ(a, ∞)` and `distribution_condMean μ a` (`f = id`).

* `distribution_setIntegral_id`, `distribution_condMean_spec`: `∫_a^1 s dG = Φ(a) + a(1 − G(a))`,
  hence `(1 − G(a))(α^e(a) − a) = Φ(a)`, the identity that turns every condition of the chapter
  stated with `α^e` into one stated with `Φ`.
* `distribution_condMean_ge`, `distribution_condMean_mono`: `α^e(a) ≥ a`, and `α^e` is
  nondecreasing in the truncation point `a`.
* `distribution_condAvg_affine`, `distribution_condAvg_linear`: conditional means of affine and
  linear combinations (taking "conditional expectations" of a linear value equation, as the book
  does for (6.15), (6.18) and (6.31)).
* `distribution_shift_Phi`, `distribution_shift_Phi_ge`: an additive shift `α ↦ α + d` of `G`
  gives `Φ(a − d) ≥ Φ(a)`.
* `distribution_mps_Phi`: a mean-preserving spread (Sargent–Stachurski's `IsMPS`, via AKMM's
  `eq_20_56_of_mps` and `mps_mean`, imported) raises `Φ(a)` at every `a`.
* `distribution_twoPoint_below`, `distribution_twoPoint_above`: `G`, `Φ` and `α^e` for Chapter 2's
  two-point distribution `(1 − w)δ_a + wδ_1` (used for the examples and counterexamples).
* `distribution_uniform_G`, `distribution_uniform_hasDerivAt`: the uniform distribution on
  `[0, 1]` has `G(a) = a` and density `1` on `(0, 1)` (used for an example in §6.6).

Departure: the book's `α ≥ α_r` is read as `α > α_r` (integrals over `(α_r, ∞)`,
`G(α_r) = μ[0, α_r]`); the two readings differ only at an atom of `G` at `α_r`, where the firm
and worker are indifferent.
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.11) and (6.17), pp. 149 and 152: the conditional mean
`E(f(α) | α ≥ a) = (∫_{(a,∞)} f dμ)/μ(a, ∞)` of a function of match productivity. -/
noncomputable def distribution_condAvg (μ : Measure ℝ) (a : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ s in Set.Ioi a, f s ∂μ) / μ.real (Set.Ioi a)

/-- Pissarides, (6.17), p. 152: the conditional mean productivity `α^e = E(α | α ≥ a)`. -/
noncomputable def distribution_condMean (μ : Measure ℝ) (a : ℝ) : ℝ :=
  distribution_condAvg μ a (fun s => s)

/-- Pissarides, (6.34), p. 156: `∫_a^1 s dG(s) = Φ(a) + a(1 − G(a))`. -/
theorem distribution_setIntegral_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) (a : ℝ) :
    ∫ s in Set.Ioi a, s ∂μ = jd_Phi μ a + a * (1 - jd_G μ a) := by
  rw [jd_Phi_eq_setIntegral, jd_one_sub_G]
  have hg : IntegrableOn (fun s : ℝ => s) (Set.Ioi a) μ := hint.integrableOn
  rw [integral_sub hg (integrable_const a), setIntegral_const, smul_eq_mul]
  ring

/-- Pissarides, (6.34), p. 156: when acceptable matches have positive probability,
`(1 − G(a))(α^e(a) − a) = Φ(a) = ∫_a^1 (s − a) dG(s)`. -/
theorem distribution_condMean_spec {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a : ℝ} (hpos : 0 < 1 - jd_G μ a) :
    (1 - jd_G μ a) * (distribution_condMean μ a - a) = jd_Phi μ a := by
  have h := distribution_setIntegral_id hint a
  unfold distribution_condMean distribution_condAvg
  rw [← jd_one_sub_G]
  field_simp
  linarith

/-- Pissarides, p. 149: the conditional mean of the accepted productivities is at least the
reservation productivity, `α^e(a) ≥ a`. -/
theorem distribution_condMean_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a : ℝ} (hpos : 0 < 1 - jd_G μ a) :
    a ≤ distribution_condMean μ a := by
  have h := distribution_condMean_spec hint hpos
  have h0 := jd_Phi_nonneg μ a
  by_contra hc
  have : (1 - jd_G μ a) * (distribution_condMean μ a - a) < 0 :=
    mul_neg_of_pos_of_neg hpos (by linarith)
  linarith

/-- Pissarides, p. 162 (the loss of low-wage jobs when the reservation productivity rises): the
conditional mean `α^e(a) = E(α | α > a)` is nondecreasing in the truncation point, `a ≤ a′` and
`μ(a′, ∞) > 0` give `α^e(a) ≤ α^e(a′)`. -/
theorem distribution_condMean_mono {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {a a' : ℝ} (haa : a ≤ a')
    (hpos : 0 < μ.real (Set.Ioi a')) :
    distribution_condMean μ a ≤ distribution_condMean μ a' := by
  set P := μ.real (Set.Ioi a) with hP
  set P' := μ.real (Set.Ioi a') with hP'
  set I := ∫ s in Set.Ioi a, s ∂μ with hI
  set I' := ∫ s in Set.Ioi a', s ∂μ with hI'
  have hunion : Set.Ioi a = Set.Ioc a a' ∪ Set.Ioi a' := (Set.Ioc_union_Ioi_eq_Ioi haa).symm
  have hdisj : Disjoint (Set.Ioc a a') (Set.Ioi a') :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx')
  have hPsplit : P = μ.real (Set.Ioc a a') + P' := by
    rw [hP, hP', hunion, measureReal_union hdisj measurableSet_Ioi]
  have hIsplit : I = (∫ s in Set.Ioc a a', s ∂μ) + I' := by
    rw [hI, hI', hunion, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn
      hint.integrableOn]
  have hbound : ∫ s in Set.Ioc a a', s ∂μ ≤ a' * μ.real (Set.Ioc a a') := by
    have h := setIntegral_mono_on (s := Set.Ioc a a') hint.integrableOn
      (integrableOn_const (C := a') (measure_ne_top _ _)) measurableSet_Ioc
      (fun x (hx : x ∈ Set.Ioc a a') => hx.2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h
  have hge : a' * P' ≤ I' := by
    have h := distribution_setIntegral_id hint a'
    rw [jd_one_sub_G] at h
    have := jd_Phi_nonneg μ a'
    rw [hI', hP']; linarith
  have hPpos : 0 < P := by
    rw [hPsplit]; have := measureReal_nonneg (μ := μ) (s := Set.Ioc a a'); linarith
  have hQ : 0 ≤ μ.real (Set.Ioc a a') := measureReal_nonneg
  unfold distribution_condMean distribution_condAvg
  rw [← hP, ← hP', ← hI, ← hI', div_le_div_iff₀ hPpos hpos]
  have h1 : I * P' ≤ (a' * μ.real (Set.Ioc a a') + I') * P' := by
    rw [hIsplit]; exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have h2 : a' * μ.real (Set.Ioc a a') * P' ≤ I' * μ.real (Set.Ioc a a') := by
    have := mul_le_mul_of_nonneg_right hge hQ
    linarith
  rw [hPsplit]
  nlinarith

/-- Pissarides, (6.15), (6.18) and (6.31), pp. 150–156 ("taking conditional expectations" of a
linear relation): if `μ(a, ∞) > 0` and `f` is integrable on `(a, ∞)`, the conditional mean of
`c₀ + c₁f` is `c₀ + c₁E(f | α > a)`. -/
theorem distribution_condAvg_affine {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi a) μ) (hpos : 0 < μ.real (Set.Ioi a))
    (c₀ c₁ : ℝ) :
    distribution_condAvg μ a (fun s => c₀ + c₁ * f s) =
      c₀ + c₁ * distribution_condAvg μ a f := by
  unfold distribution_condAvg
  rw [integral_add (integrable_const c₀) (hf.const_mul c₁), integral_const_mul,
    setIntegral_const, smul_eq_mul]
  field_simp

/-- Pissarides, (6.18), p. 152 (taking conditional expectations of (6.19)): the conditional mean
is linear, `E(c₁f + c₂g | α > a) = c₁E(f | α > a) + c₂E(g | α > a)`. -/
theorem distribution_condAvg_linear {μ : Measure ℝ} {a : ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioi a) μ) (hg : IntegrableOn g (Set.Ioi a) μ) (c₁ c₂ : ℝ) :
    distribution_condAvg μ a (fun s => c₁ * f s + c₂ * g s) =
      c₁ * distribution_condAvg μ a f + c₂ * distribution_condAvg μ a g := by
  unfold distribution_condAvg
  rw [integral_add (hf.const_mul c₁) (hg.const_mul c₂), integral_const_mul, integral_const_mul]
  ring

/-- Pissarides, p. 159 ("additive shifts in the distribution of productivities"): if `G` is
shifted to the right by `d` (the law of `α + d`), the option value at `a` is the old option value
at `a − d`. -/
theorem distribution_shift_Phi (μ : Measure ℝ) (d a : ℝ) :
    jd_Phi (μ.map (fun s => s + d)) a = jd_Phi μ (a - d) := by
  unfold jd_Phi
  have hm : Measurable fun z : ℝ => max (z - a) 0 :=
    (measurable_id.sub_const a).max measurable_const
  rw [integral_map (measurable_add_const d).aemeasurable hm.aestronglyMeasurable]
  congr 1
  funext s
  congr 1
  ring

/-- Pissarides, p. 159: an additive shift to the right (`d ≥ 0`) raises the option value at every
reservation productivity, `Φ_{G+d}(a) ≥ Φ_G(a)`, strictly if `Φ_G(a) > 0` and `d > 0`. -/
theorem distribution_shift_Phi_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {d : ℝ} (hd : 0 ≤ d) (a : ℝ) :
    jd_Phi μ a ≤ jd_Phi (μ.map (fun s => s + d)) a ∧
      (0 < d → 0 < jd_Phi μ a → jd_Phi μ a < jd_Phi (μ.map (fun s => s + d)) a) := by
  rw [distribution_shift_Phi]
  refine ⟨jd_Phi_antitone hint (by linarith), fun hd' hP => ?_⟩
  have hlt : a - d < a := by linarith
  have h := jd_Phi_antitone hint hlt.le
  exact jd_Phi_strictAnti_of_pos hint hlt (lt_of_lt_of_le hP h)

/-- Pissarides, p. 159: a mean-preserving spread `ψ` of `φ` (Sargent–Stachurski's `IsMPS`) raises
the option value `Φ(a) = ∫_a^1 (s − a) dG(s)` at every `a` (AKMM `eq_20_56_of_mps`, `mps_mean`). -/
theorem distribution_mps_Phi {ψ φ : Measure ℝ} [IsProbabilityMeasure ψ] [IsProbabilityMeasure φ]
    (hiφ : Integrable (fun s => s) φ) (hiψ : Integrable (fun s => s) ψ)
    (h : SargentStachurski.AdditionalApplications.IsMPS ψ φ) (a : ℝ) :
    jd_Phi φ a ≤ jd_Phi ψ a := by
  have h56 := AKMM.FrictionalLaborMarkets.eq_20_56_of_mps hiφ hiψ h a
  have hmean := AKMM.FrictionalLaborMarkets.mps_mean h
  have e57 := fun (ν : Measure ℝ) (hν : IsProbabilityMeasure ν) (hi : Integrable id ν) =>
    AKMM.FrictionalLaborMarkets.eq_20_57 (μ := ν) hi a
  have eφ := e57 φ inferInstance hiφ
  have eψ := e57 ψ inferInstance hiψ
  rw [← jd_Phi_eq_setIntegral] at eφ eψ
  rw [eφ, eψ, hmean]
  linarith

/-- The two-point distribution `(1 − w)δ_a + wδ_1` of Chapter 2 (`distribution_twoPoint`) below
its lower atom: for `R < a ≤ 1` and `0 ≤ w ≤ 1`, every match is acceptable, `1 − G(R) = 1`,
`Φ(R) = (1 − w)(a − R) + w(1 − R)` and `α^e(R) = (1 − w)a + w`. -/
theorem distribution_twoPoint_below {a w R : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hRa : R < a)
    (ha1 : a ≤ 1) :
    1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint a w) R = 1 ∧
      jd_Phi (Pissarides.JobDestruction.distribution_twoPoint a w) R =
        (1 - w) * (a - R) + w * (1 - R) ∧
      distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint a w) R =
        (1 - w) * a + w := by
  have := Pissarides.JobDestruction.distribution_twoPoint_isProb (a := a) hw0 hw1
  have hR1 : R < 1 := lt_of_lt_of_le hRa ha1
  have hreal : (Pissarides.JobDestruction.distribution_twoPoint a w).real (Set.Ioi R) = 1 := by
    rw [← integral_indicator_one measurableSet_Ioi,
      Pissarides.JobDestruction.distribution_twoPoint_integral hw0 hw1]
    simp [Set.indicator, hRa, hR1]
  refine ⟨by rw [jd_one_sub_G, hreal], ?_, ?_⟩
  · rw [jd_Phi, Pissarides.JobDestruction.distribution_twoPoint_integral hw0 hw1,
      max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [distribution_condMean, distribution_condAvg, hreal, div_one,
      Pissarides.JobDestruction.distribution_twoPoint_setIntegral hw0 hw1 measurableSet_Ioi]
    simp [Set.indicator, hRa, hR1]

/-- The two-point distribution `(1 − w)δ_a + wδ_1` at or above its lower atom: for
`0 ≤ a ≤ R < 1` and `0 < w ≤ 1`, `1 − G(R) = w`, `Φ(R) = w(1 − R)` and `α^e(R) = 1` (Chapter 2's
`distribution_twoPoint_facts`). -/
theorem distribution_twoPoint_above {a w R : ℝ} (ha0 : 0 ≤ a) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (haR : a ≤ R) (hR1 : R < 1) :
    1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint a w) R = w ∧
      jd_Phi (Pissarides.JobDestruction.distribution_twoPoint a w) R = w * (1 - R) ∧
      distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint a w) R = 1 := by
  obtain ⟨-, -, -, -, hG, hreal, hPhi, hint, -⟩ :=
    Pissarides.JobDestruction.distribution_twoPoint_facts ha0 hw0.le hw1 haR hR1
  refine ⟨by rw [hG]; ring, hPhi, ?_⟩
  rw [distribution_condMean, distribution_condAvg, hreal, hint, div_self hw0.ne']

/-- The uniform distribution on `[0, 1]`. -/
noncomputable def distribution_uniform : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- The uniform distribution on `[0, 1]` is a probability measure supported in `[0, 1]`, with an
integrable identity. -/
theorem distribution_uniform_facts :
    IsProbabilityMeasure distribution_uniform ∧ distribution_uniform (Set.Ioi 1) = 0 ∧
      Integrable (fun s : ℝ => s) distribution_uniform := by
  refine ⟨⟨by simp [distribution_uniform]⟩, ?_, ?_⟩
  · rw [distribution_uniform, Measure.restrict_apply measurableSet_Ioi]
    have : Set.Ioi (1 : ℝ) ∩ Set.Icc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]; intro h _; linarith
    rw [this, measure_empty]
  · exact (continuous_id.integrableOn_Icc (μ := volume)).congr_fun (fun _ _ => rfl)
      measurableSet_Icc

/-- The uniform distribution on `[0, 1]` has distribution function `G(a) = a` for `0 ≤ a ≤ 1`. -/
theorem distribution_uniform_G {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    jd_G distribution_uniform a = a := by
  rw [jd_G, distribution_uniform, measureReal_restrict_apply measurableSet_Iic]
  have : Set.Iic a ∩ Set.Icc 0 1 = Set.Icc 0 a := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans ha1⟩
  rw [this, Real.volume_real_Icc_of_le ha0, sub_zero]

/-- The uniform distribution on `[0, 1]` has density `g(a) = G′(a) = 1` on `(0, 1)`, and no
atoms. -/
theorem distribution_uniform_hasDerivAt {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt (jd_G distribution_uniform) 1 a ∧ distribution_uniform {a} = 0 := by
  refine ⟨?_, ?_⟩
  · refine (hasDerivAt_id a).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ha0 ha1] with x hx
    exact distribution_uniform_G hx.1.le hx.2.le
  · rw [distribution_uniform, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton

end Pissarides.StochasticMatchings
