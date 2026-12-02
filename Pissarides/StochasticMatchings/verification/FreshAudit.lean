import SearchAndMatching.JDDistribution
import PISJobDestruction.Distribution
import AKMMFrictionalLaborMarkets.MeanPreserving
import SearchAndMatching.DMMatching
import PISLaborMarket.Matching
import Mathlib.Topology.Order.IntermediateValue
import PISLaborMarket.Wages
import Mathlib.Analysis.Calculus.Deriv.Mul
import PISJobDestruction.Shifts
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
set_option autoImplicit false

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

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

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.1: job matching with match-specific productivity

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.1, pp. 146–148, (6.1)–(6.5). Contacts
occur at rate `m(u, v)` (6.1) (Miao's `DMMatchingFn`, as in Chapter 1), but only matches with
productivity above the common reservation productivity `α_r` are formed: a fraction
`1 − G(α_r) = ∫_{α_r}^1 dG` (6.2) of contacts.

* `eq_6_2`: `∫_{α_r}^1 dG(α) = 1 − G(α_r)`.
* `eq_6_3`, `eq_6_4`, `matching_qw_eq`: the vacancy-filling rate `[1 − G(α_r)]m(u, v)/v =
  [1 − G(α_r)]q(θ)` and the job-finding rate `[1 − G(α_r)]m(u, v)/u = [1 − G(α_r)]θq(θ)`, with
  `q^w = θq` (p. 148).
* `eq_6_5`, `matching_unemployment_ode`: the steady state `u = λ/(λ + θq(θ)[1 − G(α_r)])`, the
  unique rest point of `u̇ = λ(1 − u) − q^w u`, to which every solution converges (Chapter 1's
  `eq_1_5`, `eq_1_3_converges`, imported).
* `matching_u_mono`: at given `θ`, unemployment is nondecreasing in `α_r`, and strictly
  increasing where `G` increases ("an exogenous rise in the reservation productivity increases
  `G(α_r)`, ... so it increases unemployment").
* `matching_beveridge_shift`: at given vacancies, the steady-state `u` solving
  `λ(1 − u) = [1 − G(α_r)]m(u, v)` rises when `1 − G(α_r)` falls: the Beveridge curve shifts out.
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.2), p. 147: the fraction of acceptable job contacts is
`∫_{α_r}^1 dG(α) = 1 − G(α_r)`. -/
theorem eq_6_2 (μ : Measure ℝ) [IsProbabilityMeasure μ] (ar : ℝ) :
    ∫ _ in Set.Ioi ar, (1 : ℝ) ∂μ = 1 - jd_G μ ar := by
  rw [setIntegral_const, smul_eq_mul, mul_one, jd_one_sub_G]

/-- Pissarides, (6.3), p. 147: a vacancy is filled at rate
`q = [1 − G(α_r)]m(u, v)/v = [1 − G(α_r)]q(θ)`, `θ = v/u`. -/
theorem eq_6_3 (MF : DMMatchingFn) (μ : Measure ℝ) {u v L ar : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hL : 0 < L) :
    (1 - jd_G μ ar) * (MF.M (u * L) (v * L) / (v * L)) = (1 - jd_G μ ar) * dm_q MF (v / u) := by
  rw [(Pissarides.LaborMarket.eq_1_2 MF hu hv hL).1]

/-- Pissarides, (6.4), p. 148: workers move into employment at rate
`q^w = [1 − G(α_r)]m(u, v)/u = [1 − G(α_r)]θq(θ)`. -/
theorem eq_6_4 (MF : DMMatchingFn) (μ : Measure ℝ) {u v L ar : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hL : 0 < L) :
    (1 - jd_G μ ar) * (MF.M (u * L) (v * L) / (u * L)) =
      (1 - jd_G μ ar) * (v / u * dm_q MF (v / u)) := by
  rw [(Pissarides.LaborMarket.eq_1_2 MF hu hv hL).2]

/-- Pissarides, p. 148: "the firm's and worker's transition rates satisfy the simple relationship
`q^w = θq`": `[1 − G(α_r)]θq(θ) = θ · [1 − G(α_r)]q(θ)`. -/
theorem matching_qw_eq (q : ℝ → ℝ) (μ : Measure ℝ) (ar θ : ℝ) :
    θ * q θ * (1 - jd_G μ ar) = θ * (q θ * (1 - jd_G μ ar)) := by ring

/-- Pissarides, (6.5), p. 148: with job-finding rate `q^w = θq(θ)[1 − G(α_r)] > 0` the flow
equilibrium `λ(1 − u) = q^w u` holds iff `u = λ/(λ + θq(θ)[1 − G(α_r)])`, which lies in `(0, 1)`
(Chapter 1's `eq_1_5`). -/
theorem eq_6_5 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 < θ * q θ * (1 - jd_G μ ar)) :
    (lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
        u = lam / (lam + θ * q θ * (1 - jd_G μ ar))) ∧
      0 < lam / (lam + θ * q θ * (1 - jd_G μ ar)) ∧
      lam / (lam + θ * q θ * (1 - jd_G μ ar)) < 1 :=
  Pissarides.LaborMarket.eq_1_5 hlam hf

/-- Pissarides, (6.5), p. 148 ("the equilibrium condition for unemployment is also the same as
before"): every solution of `u̇ = λ(1 − u) − q^w u` with constant `q^w = θq(θ)[1 − G(α_r)] > 0`
converges to `λ/(λ + q^w)` (Chapter 1's `eq_1_3_converges`). -/
theorem matching_unemployment_ode {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hf : 0 < θ * q θ * (1 - jd_G μ ar))
    (hu : ∀ t, 0 ≤ t → HasDerivAt u (lam * (1 - u t) - θ * q θ * (1 - jd_G μ ar) * u t) t) :
    Tendsto u atTop (𝓝 (lam / (lam + θ * q θ * (1 - jd_G μ ar)))) :=
  (Pissarides.LaborMarket.eq_1_3_converges hlam hf hu).1

/-- Pissarides, p. 148: "An exogenous rise in the reservation productivity increases `G(α_r)`,
the rejection rate, so it increases unemployment": at given `θ`, `a₁ ≤ a₂` gives
`u(a₁) ≤ u(a₂)` for `u(a) = λ/(λ + θq(θ)[1 − G(a)])`, strictly if `G(a₁) < G(a₂)`. -/
theorem matching_u_mono {q : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {lam θ a₁ a₂ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) (hq : 0 < q θ) (ha : a₁ ≤ a₂) :
    lam / (lam + θ * q θ * (1 - jd_G μ a₁)) ≤ lam / (lam + θ * q θ * (1 - jd_G μ a₂)) ∧
      (jd_G μ a₁ < jd_G μ a₂ →
        lam / (lam + θ * q θ * (1 - jd_G μ a₁)) < lam / (lam + θ * q θ * (1 - jd_G μ a₂))) := by
  have hG := jd_G_mono μ ha
  have hG1 := (jd_G_mem μ a₂).2
  have hf : 0 < θ * q θ := mul_pos hθ hq
  have hd2 : 0 < lam + θ * q θ * (1 - jd_G μ a₂) := by
    have := mul_nonneg hf.le (sub_nonneg.mpr hG1); linarith
  refine ⟨div_le_div_of_nonneg_left hlam.le hd2 ?_, fun hlt => div_lt_div_of_pos_left hlam hd2 ?_⟩
  · have := mul_le_mul_of_nonneg_left (sub_le_sub_left hG 1) hf.le; linarith
  · have := mul_lt_mul_of_pos_left (sub_lt_sub_left hlt 1) hf; linarith

/-- Pissarides, p. 148: "Diagrammatically, the exogenous rise in `α_r` shifts the Beveridge curve
out": at given vacancies `v > 0`, if `uᵢ ∈ (0, 1)` solves the flow equilibrium
`λ(1 − uᵢ) = sᵢm(uᵢ, v)` with acceptance probabilities `0 < s₂ < s₁` (`sᵢ = 1 − G(α_rᵢ)`), then
`u₁ < u₂`. -/
theorem matching_beveridge_shift (MF : DMMatchingFn) {lam v s₁ s₂ u₁ u₂ : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (hs₂ : 0 < s₂) (hs : s₂ < s₁) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h₁ : lam * (1 - u₁) = s₁ * MF.M u₁ v) (h₂ : lam * (1 - u₂) = s₂ * MF.M u₂ v) :
    u₁ < u₂ := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with hlt | heq
  · have hM := MF.mono_u u₂ u₁ v hu₂ hlt hv
    have hM2 := MF.pos u₂ v hu₂ hv
    have h1 : s₂ * MF.M u₂ v < s₁ * MF.M u₁ v := by
      calc s₂ * MF.M u₂ v < s₁ * MF.M u₂ v := mul_lt_mul_of_pos_right hs hM2
        _ < s₁ * MF.M u₁ v := mul_lt_mul_of_pos_left hM (by linarith)
    nlinarith
  · subst heq
    have hM2 := MF.pos u₂ v hu₂ hv
    have : s₂ * MF.M u₂ v < s₁ * MF.M u₂ v := mul_lt_mul_of_pos_right hs hM2
    linarith

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.2: the choice of reservation wage

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.2, pp. 148–151, (6.6)–(6.16). In a
partial model an unemployed worker meets jobs at rate `θq(θ)`; a job offers a wage `w_j` drawn
from a wage-offer distribution `F` (a probability measure on `ℝ`, the law of `w(α_j)`); the
worker accepts iff `W_j ≥ U`.

* `eq_6_13`, `reswage_W_strictMono`: `rW_j = w_j + λ(U − W_j)` iff `W_j = (w_j + λU)/(r + λ)`, which
  is strictly increasing in `w_j` ("trivially, `∂W_j/∂w_j > 0`").
* `eq_6_9_10_14`: jobs are accepted (`W_j ≥ U`) iff `w_j ≥ rU`, and `W(w_r) = U` (6.10) holds for
  exactly one wage, the reservation wage `w_r = rU` (6.14).
* `reswage_condExp_6_13`: the conditional expectation of (6.13) over accepted offers,
  `W^e = (w^e + λU)/(r + λ)`.
* `eq_6_15`: (6.12), the conditional expectation of (6.13) and (6.14) give
  `w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)`.
* `eq_6_16`: with `q^w = θq(θ)[1 − F(w_r)]` and `w^e = E(w | w ≥ w_r)`, (6.16) is equivalent to the
  continuous-time McCall equation `(r + λ)(w_r − z) = θq(θ)∫(w − w_r)⁺dF(w)` (which avoids the
  conditional mean).
* `reswage_exists_unique`: the McCall equation has exactly one solution, and `w_r ≥ z`.
* `reswage_compare` and the partial comparative statics of pp. 150–151: the reservation wage rises
  with unemployment income (`reswage_statics_z`), tightness (`reswage_statics_theta`), an additive
  shift of the offer distribution (`reswage_statics_mean`) and a mean-preserving spread
  (`reswage_statics_mps`), and falls with `r` and `λ` (`reswage_statics_rl`).

Not formalised: the reservation hiring standard with a fixed number of jobs (p. 152), which "need
not be derived, to avoid repetition".
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.13), p. 150: with `r + λ > 0`, `rW_j = w_j + λ(U − W_j)` iff
`W_j = (w_j + λU)/(r + λ)`. -/
theorem eq_6_13 {r lam w U W : ℝ} (hrl : 0 < r + lam) :
    r * W = w + lam * (U - W) ↔ W = (w + lam * U) / (r + lam) := by
  rw [eq_div_iff hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 150: "where, trivially, `∂W_j/∂w_j > 0`": `w ↦ (w + λU)/(r + λ)` is strictly
increasing. -/
theorem reswage_W_strictMono {r lam U : ℝ} (hrl : 0 < r + lam) :
    StrictMono fun w => (w + lam * U) / (r + lam) := fun _ _ h =>
  div_lt_div_of_pos_right (by linarith) hrl

/-- Pissarides, (6.9), (6.10) and (6.14), pp. 149–150: the worker accepts a job paying `w`
(`W ≥ U`) iff `w ≥ rU`, and the reservation condition `W(w_r) = U` holds iff `w_r = rU`, so the
reservation wage exists and is unique. -/
theorem eq_6_9_10_14 {r lam U : ℝ} (hrl : 0 < r + lam) :
    (∀ w, U ≤ (w + lam * U) / (r + lam) ↔ r * U ≤ w) ∧
      ∀ wr, (wr + lam * U) / (r + lam) = U ↔ wr = r * U := by
  refine ⟨fun w => ?_, fun wr => ?_⟩
  · rw [le_div_iff₀ hrl]
    constructor <;> intro h <;> nlinarith
  · rw [div_eq_iff hrl.ne']
    constructor <;> intro h <;> linarith

/-- Pissarides, p. 150 ("we take conditional expectations of (6.13)"): if every accepted wage
satisfies (6.13), `W(w) = (w + λU)/(r + λ)`, then the conditional mean value of an accepted job is
`W^e = (w^e + λU)/(r + λ)`, `w^e = E(w | w > w_r)`. -/
theorem reswage_condExp_6_13 {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) (r lam U : ℝ) {wr : ℝ} (hpos : 0 < F.real (Set.Ioi wr)) :
    distribution_condAvg F wr (fun w => (w + lam * U) / (r + lam)) =
      (distribution_condMean F wr + lam * U) / (r + lam) := by
  have e : (fun w => (w + lam * U) / (r + lam)) =
      fun w => lam * U / (r + lam) + (r + lam)⁻¹ * w := by
    funext w; ring
  rw [e, distribution_condAvg_affine hint.integrableOn hpos, distribution_condMean]
  ring

/-- Pissarides, (6.15), p. 150: from (6.12) `rU = z + q^w(W^e − U)`, the conditional expectation
of (6.13) `rW^e = w^e + λ(U − W^e)`, and (6.14) `w_r = rU`, the reservation wage is
`w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)`. -/
theorem eq_6_15 {r lam z qw we U We wr : ℝ} (hs : 0 < r + lam + qw)
    (h12 : r * U = z + qw * (We - U)) (h13 : r * We = we + lam * (U - We)) (h14 : wr = r * U) :
    wr = ((r + lam) * z + qw * we) / (r + lam + qw) := by
  have e : (r + lam) * (We - U) = we - r * U := by linarith
  have h : r * U * (r + lam) = z * (r + lam) + qw * (we - r * U) := by
    rw [← e]; linear_combination (r + lam) * h12
  rw [eq_div_iff hs.ne', h14]
  linarith

/-- Pissarides, (6.16), p. 150: with job-finding rate `q^w = θq(θ)[1 − F(w_r)]` (6.4) and
`w^e = E(w | w ≥ w_r)`, the common reservation wage equation
`w_r = ((r + λ)z + q^w w^e)/(r + λ + q^w)` is equivalent to the McCall equation
`(r + λ)(w_r − z) = θq(θ)∫(w − w_r)⁺dF(w)` (here `f = θq(θ) ≥ 0` and `F(w_r) < 1`). -/
theorem eq_6_16 {F : Measure ℝ} [IsProbabilityMeasure F] (hint : Integrable (fun s => s) F)
    {r lam z f wr : ℝ} (hrl : 0 < r + lam) (hf : 0 ≤ f) (hpos : 0 < 1 - jd_G F wr) :
    wr = ((r + lam) * z + f * (1 - jd_G F wr) * distribution_condMean F wr) /
        (r + lam + f * (1 - jd_G F wr)) ↔
      (r + lam) * (wr - z) = f * jd_Phi F wr := by
  have hspec := distribution_condMean_spec hint hpos
  have hD : 0 < r + lam + f * (1 - jd_G F wr) := by
    have := mul_nonneg hf hpos.le; linarith
  rw [eq_div_iff hD.ne', ← hspec]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 150 ("the reservation wage rule ... exists and gives a unique reservation
wage"): for `k = θq(θ)/(r + λ) ≥ 0` the McCall equation `w_r − z = kΦ_F(w_r)` has exactly one
solution, and it satisfies `w_r ≥ z`. -/
theorem reswage_exists_unique {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z : ℝ} (hk : 0 ≤ k) :
    (∃! wr, wr - z = k * jd_Phi F wr) ∧ ∀ wr, wr - z = k * jd_Phi F wr → z ≤ wr := by
  set g : ℝ → ℝ := fun w => w - z - k * jd_Phi F w with hg
  have hmono : StrictMono g := by
    intro a b hab
    have := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hab.le) hk
    simp only [hg]; linarith
  have hcont : Continuous g :=
    (continuous_id.sub continuous_const).sub (continuous_const.mul (jd_Phi_continuous hint))
  have hge : ∀ wr, wr - z = k * jd_Phi F wr → z ≤ wr := fun wr h => by
    have := mul_nonneg hk (jd_Phi_nonneg F wr); linarith
  refine ⟨?_, hge⟩
  set b := z + k * jd_Phi F z with hb
  have hzb : z ≤ b := by have := mul_nonneg hk (jd_Phi_nonneg F z); linarith
  have hgz : g z ≤ 0 := by
    have := mul_nonneg hk (jd_Phi_nonneg F z); simp only [hg]; linarith
  have hgb : 0 ≤ g b := by
    have := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hzb) hk
    simp only [hg, hb]; linarith
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc hzb hcont.continuousOn ⟨hgz, hgb⟩
  refine ⟨w, by simp only [hg] at hw; linarith, fun w' hw' => ?_⟩
  exact hmono.injective (by simp only [hg] at hw ⊢; linarith)

/-- Pissarides, pp. 150–151 (the partial comparative statics, in one comparison): if `wᵢ` solves
`wᵢ − zᵢ = kᵢΦᵢ(wᵢ)` with `0 ≤ k₁ ≤ k₂`, `z₁ ≤ z₂` and `Φ₁(w₁) ≤ Φ₂(w₁)`, then `w₁ ≤ w₂`,
strictly if `z₁ < z₂`. -/
theorem reswage_compare {F₁ F₂ : Measure ℝ} [IsProbabilityMeasure F₂]
    (hint₂ : Integrable (fun s => s) F₂) {k₁ k₂ z₁ z₂ w₁ w₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₂)
    (hz : z₁ ≤ z₂) (hΦ : jd_Phi F₁ w₁ ≤ jd_Phi F₂ w₁) (h₁ : w₁ - z₁ = k₁ * jd_Phi F₁ w₁)
    (h₂ : w₂ - z₂ = k₂ * jd_Phi F₂ w₂) : w₁ ≤ w₂ ∧ (z₁ < z₂ → w₁ < w₂) := by
  have hk₂ : 0 ≤ k₂ := hk₁.trans hk
  have hb : k₁ * jd_Phi F₁ w₁ ≤ k₂ * jd_Phi F₂ w₁ :=
    (mul_le_mul_of_nonneg_left hΦ hk₁).trans
      (mul_le_mul_of_nonneg_right hk (jd_Phi_nonneg F₂ w₁))
  refine ⟨?_, fun hz' => ?_⟩
  · by_contra hc
    have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint₂ (not_le.mp hc).le) hk₂
    linarith
  · by_contra hc
    have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint₂ (not_lt.mp hc)) hk₂
    linarith

/-- Pissarides, p. 151: "Higher unemployment income reduces the cost of holding out for a
better-paying offer, so reservation wages again rise": `z₁ < z₂` gives `w_r(z₁) < w_r(z₂)`. -/
theorem reswage_statics_z {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z₁ z₂ w₁ w₂ : ℝ} (hk : 0 ≤ k) (hz : z₁ < z₂)
    (h₁ : w₁ - z₁ = k * jd_Phi F w₁) (h₂ : w₂ - z₂ = k * jd_Phi F w₂) : w₁ < w₂ :=
  (reswage_compare hint hk le_rfl hz.le le_rfl h₁ h₂).2 hz

/-- Pissarides, p. 151: "a higher ratio of vacancies to unemployment ... leads to an increase in
the reservation wage": with `θq(θ)` nondecreasing, `0 < θ₁ ≤ θ₂` gives `w_r(θ₁) ≤ w_r(θ₂)`, where
`w_r(θ)` solves `(r + λ)(w_r − z) = θq(θ)Φ_F(w_r)`. -/
theorem reswage_statics_theta {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {q : ℝ → ℝ} {r lam z θ₁ θ₂ w₁ w₂ : ℝ}
    (hrl : 0 < r + lam) (hθ₁ : 0 < θ₁) (hθ : θ₁ ≤ θ₂) (hq : 0 < q θ₁)
    (hmono : MonotoneOn (fun θ => θ * q θ) (Set.Ioi 0))
    (h₁ : w₁ - z = θ₁ * q θ₁ / (r + lam) * jd_Phi F w₁)
    (h₂ : w₂ - z = θ₂ * q θ₂ / (r + lam) * jd_Phi F w₂) : w₁ ≤ w₂ := by
  have hk₁ : 0 ≤ θ₁ * q θ₁ / (r + lam) := div_nonneg (mul_pos hθ₁ hq).le hrl.le
  have hk : θ₁ * q θ₁ / (r + lam) ≤ θ₂ * q θ₂ / (r + lam) :=
    div_le_div_of_nonneg_right (hmono hθ₁ (lt_of_lt_of_le hθ₁ hθ : (0 : ℝ) < θ₂) hθ) hrl.le
  exact (reswage_compare hint hk₁ hk le_rfl le_rfl h₁ h₂).1

/-- Pissarides, p. 151: "Higher interest rate or rate of job separation reduce the present-
discounted value of a job ... so their reservation wages fall": `r₁ + λ₁ ≤ r₂ + λ₂` gives
`w_r(r₂, λ₂) ≤ w_r(r₁, λ₁)`. -/
theorem reswage_statics_rl {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {f z r₁ r₂ lam₁ lam₂ w₁ w₂ : ℝ} (hf : 0 ≤ f)
    (hrl : 0 < r₁ + lam₁) (hle : r₁ + lam₁ ≤ r₂ + lam₂)
    (h₁ : w₁ - z = f / (r₁ + lam₁) * jd_Phi F w₁)
    (h₂ : w₂ - z = f / (r₂ + lam₂) * jd_Phi F w₂) : w₂ ≤ w₁ :=
  (reswage_compare hint (div_nonneg hf (hrl.trans_le hle).le)
    (div_le_div_of_nonneg_left hf hrl hle) le_rfl le_rfl h₂ h₁).1

/-- Pissarides, pp. 150–151: "Higher average productivity increases the reservation wage because
it increases the expected wage": shifting the offer distribution to the right by `d ≥ 0` (the
law of `w + d`) raises the reservation wage. -/
theorem reswage_statics_mean {F : Measure ℝ} [IsProbabilityMeasure F]
    (hint : Integrable (fun s => s) F) {k z d w₁ w₂ : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (h₁ : w₁ - z = k * jd_Phi F w₁)
    (h₂ : w₂ - z = k * jd_Phi (F.map fun s => s + d) w₂) : w₁ ≤ w₂ := by
  have hm : Measurable fun s : ℝ => s + d := measurable_add_const d
  have hint₂ : Integrable (fun s => s) (F.map fun s => s + d) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      (hint.add (integrable_const d))
  exact (reswage_compare hint₂ hk le_rfl le_rfl (distribution_shift_Phi_ge hint hd w₁).1 h₁
    h₂).1

/-- Pissarides, p. 151: "Higher dispersion of the productivity distribution ... also increases the
reservation wage": if the offer distribution `ψ` is a mean-preserving spread of `φ`, the
reservation wage under `ψ` is at least that under `φ`. -/
theorem reswage_statics_mps {ψ φ : Measure ℝ} [IsProbabilityMeasure ψ] [IsProbabilityMeasure φ]
    (hiφ : Integrable (fun s => s) φ) (hiψ : Integrable (fun s => s) ψ)
    (h : SargentStachurski.AdditionalApplications.IsMPS ψ φ) {k z w₁ w₂ : ℝ} (hk : 0 ≤ k)
    (h₁ : w₁ - z = k * jd_Phi φ w₁) (h₂ : w₂ - z = k * jd_Phi ψ w₂) : w₁ ≤ w₂ :=
  (reswage_compare hiψ hk le_rfl le_rfl (distribution_mps_Phi hiφ hiψ h w₁) h₁ h₂).1

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.3: the choice of hiring standards

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.3, pp. 152–154, (6.17)–(6.25), for
the case in which the number of jobs is variable and set by free entry. A firm that applies the
hiring standard `α_f` fills its vacancy at rate `q_f = q(θ)[1 − G(α_f)]` (6.21).

* `eq_6_19`: `rJ_j = pα_j − w(α_j) − λJ_j` iff `J_j = (pα_j − w(α_j))/(r + λ)`.
* `eq_6_17_18`: taking conditional expectations of (6.19) over `α > α_f` gives (6.18),
  `rJ^e_f = pα^e_f − w^e_f − λJ^e_f`.
* `eq_6_20_22`: with free entry (`V = 0`), (6.20) gives `J^e_f = pc/q_f` (6.22).
* `eq_6_23`, `eq_6_24`: if `J` is strictly increasing and `J(α_f) = 0` then exactly the matches
  `α ≥ α_f` yield nonnegative profit and are accepted; `J(α_f) = 0` iff `pα_f = w(α_f)`.
* `eq_6_25`: (6.18) and (6.22) give the job creation condition
  `pα^e_f − w^e_f − (r + λ)pc/q_f = 0`.

Not formalised: the case of a fixed number of jobs, which the book describes only verbally and
says "need not be derived" (p. 152).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.19), p. 153: with `r + λ > 0`, `rJ_j = pα_j − w(α_j) − λJ_j` iff
`J_j = (pα_j − w(α_j))/(r + λ)`. -/
theorem eq_6_19 {r lam p a w J : ℝ} (hrl : 0 < r + lam) :
    r * J = p * a - w - lam * J ↔ J = (p * a - w) / (r + lam) := by
  rw [eq_div_iff hrl.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (6.17)–(6.18), p. 152: if every match satisfies (6.19),
`J(α) = (pα − w(α))/(r + λ)`, then the conditional means over acceptable matches
`α^e_f = E(α | α ≥ α_f)`, `w^e_f = E(w(α) | α ≥ α_f)` and `J^e_f = E(J(α) | α ≥ α_f)` satisfy
`rJ^e_f = pα^e_f − w^e_f − λJ^e_f` (6.18). -/
theorem eq_6_17_18 {μ : Measure ℝ} (hint : Integrable (fun s => s) μ) {wage : ℝ → ℝ}
    {af r lam p : ℝ} (hw : IntegrableOn wage (Set.Ioi af) μ) (hrl : 0 < r + lam) :
    r * distribution_condAvg μ af (fun a => (p * a - wage a) / (r + lam)) =
      p * distribution_condMean μ af - distribution_condAvg μ af wage -
        lam * distribution_condAvg μ af (fun a => (p * a - wage a) / (r + lam)) := by
  have e : (fun a => (p * a - wage a) / (r + lam)) =
      fun a => p / (r + lam) * a + (-1 / (r + lam)) * wage a := by
    funext a; ring
  rw [e, distribution_condAvg_linear hint.integrableOn hw, distribution_condMean]
  field_simp
  ring

/-- Pissarides, (6.20)–(6.22), p. 153: if `rV = −pc + q_f(J^e_f − V)` (6.20) with `q_f > 0` and
"in profit-maximizing equilibrium `V = 0`", then `J^e_f = pc/q_f` (6.22). -/
theorem eq_6_20_22 {r p c qf Je V : ℝ} (hq : 0 < qf) (h20 : r * V = -(p * c) + qf * (Je - V))
    (hV : V = 0) : Je = p * c / qf := by
  subst hV
  rw [eq_div_iff hq.ne']
  linarith

/-- Pissarides, (6.21), p. 153 (with (6.2)): the rate at which vacancies are filled,
`q_f = q(θ)[1 − G(α_f)] = q(θ)μ(α_f, ∞)`, is positive when acceptable matches have positive
probability. -/
theorem eq_6_21 {q : ℝ → ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ] {θ af : ℝ} (hq : 0 < q θ)
    (hpos : 0 < μ.real (Set.Ioi af)) :
    q θ * (1 - jd_G μ af) = q θ * μ.real (Set.Ioi af) ∧ 0 < q θ * (1 - jd_G μ af) := by
  rw [jd_one_sub_G]
  exact ⟨rfl, mul_pos hq hpos⟩

/-- Pissarides, (6.23), p. 153: "If `J(α)` is a monotonically increasing function of `α` ... there
is a reservation productivity `α_f` such that all `α_j ≥ α_f` are accepted": if `J` is strictly
increasing and `J(α_f) = 0` (= `V`), a match yields nonnegative profit iff `α ≥ α_f`. -/
theorem eq_6_23 {J : ℝ → ℝ} (hJ : StrictMono J) {af : ℝ} (h23 : J af = 0) (a : ℝ) :
    0 ≤ J a ↔ af ≤ a := by
  rw [← h23]
  exact hJ.le_iff_le

/-- Pissarides, (6.24), p. 153: from (6.19), `J(α_f) = 0` iff `pα_f − w(α_f) = 0` ("condition
(6.24) equates marginal product to the wage rate"). -/
theorem eq_6_24 {r lam p af w : ℝ} (hrl : 0 < r + lam) :
    (p * af - w) / (r + lam) = 0 ↔ p * af - w = 0 := by
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hrl.ne', Or.inl⟩

/-- Pissarides, (6.25), p. 154: combining (6.18) and (6.22), the job creation condition for given
wages is `pα^e_f − w^e_f − (r + λ)pc/q_f = 0`. -/
theorem eq_6_25 {r lam p c qf ae we Je : ℝ} (h18 : r * Je = p * ae - we - lam * Je)
    (h22 : Je = p * c / qf) : p * ae - we - (r + lam) * (p * c / qf) = 0 := by
  rw [← h22]
  linarith

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.4: wage determination

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.4, pp. 154–156, (6.26)–(6.30), and the
average wage (6.31), p. 156. A firm and worker who meet and find match productivity `α_j` split
the surplus by Nash bargaining with worker share `β`.

* `eq_6_26_27`: a wage maximises the Nash product `(W_j − U)^β(J_j − V)^{1−β}` (6.26) iff
  `W_j − U = β/(1 − β)(J_j − V)` (6.27) (Chapter 1's `eq_1_16_17`, imported, with output `pα_j`).
* `wages_agree`: by (6.27) the worker accepts (`W_j ≥ U`) iff the firm accepts (`J_j ≥ V`): "the
  firm and the worker will agree on which job matches to form".
* `wages_rU`, `eq_6_28`: with (6.12), (6.22), `q^w = θq_f` and `V = 0`,
  `rU = z + β/(1 − β)pcθ` and `w_j = (1 − β)z + βp(α_j + cθ)`.
* `wages_J_strictMono`: with the wage (6.28), `∂J_j/∂α_j = (1 − β)p/(r + λ) > 0`.
* `eq_6_29`, `eq_6_30`, `wages_reservation_consistent`: `pα_r = w(α_r)` iff
  `α_r = z/p + β/(1 − β)cθ`, and then `rU = pα_r = z + βpcθ/(1 − β) = w(α_r)`; the worker's
  reservation wage (6.14) and the firm's hiring standard (6.24) pick the same `α_r`.
* `wages_option_value`, `wages_beta_half`: the option value `rU − z = βpcθ/(1 − β)`, without
  which `pα_r = z`; with `β = 1/2`, `α_r = z/p + cθ`.
* `wages_partial_statics`: at given `θ`, `α_r` increases in `z`, `c`, `β` and `θ` and decreases
  in `p` (p. 156).
* `eq_6_31`: the conditional expectation of (6.28), `w^e = (1 − β)z + βp(α^e + cθ)`.
* `wages_decomp`: by (6.29), `w_j = (1 − β)pα_r + βpα_j` (used for the wage statics of §6.6).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching

/-- Pissarides, (6.26)–(6.27), p. 154: with `W_j − U = (w − rU)/(r + λ)` (6.13) and
`J_j − V = (pα_j − w)/(r + λ) − V` (6.19), a wage `w` giving both sides nonnegative surpluses
maximises `(W_j − U)^β(J_j − V)^{1−β}` over all such wages iff `W_j − U = β/(1 − β)(J_j − V)`. -/
theorem eq_6_26_27 {r lam β p a rU V w : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hW : 0 ≤ (w - rU) / (r + lam)) (hF : 0 ≤ (p * a - w) / (r + lam) - V) :
    (∀ w', 0 ≤ (w' - rU) / (r + lam) → 0 ≤ (p * a - w') / (r + lam) - V →
      ((w' - rU) / (r + lam)) ^ β * ((p * a - w') / (r + lam) - V) ^ (1 - β) ≤
        ((w - rU) / (r + lam)) ^ β * ((p * a - w) / (r + lam) - V) ^ (1 - β)) ↔
      (w - rU) / (r + lam) = β / (1 - β) * ((p * a - w) / (r + lam) - V) := by
  rw [Pissarides.LaborMarket.eq_1_16_17 hrl hβ0 hβ1 hW hF]
  have h1 : (1 - β) ≠ 0 := by linarith
  set X := (w - rU) / (r + lam)
  set Y := (p * a - w) / (r + lam) - V
  rw [div_mul_eq_mul_div, eq_div_iff h1]
  constructor <;> intro h <;> linarith

/-- Pissarides, p. 154: "Condition (6.27) immediately implies that the firm and the worker will
agree on which job matches to form": with `0 < β < 1` and (6.27), `W_j ≥ U` iff `J_j ≥ V`. -/
theorem wages_agree {β W U J V : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (h27 : W - U = β / (1 - β) * (J - V)) : U ≤ W ↔ V ≤ J := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  constructor
  · intro h
    by_contra hc
    have := mul_neg_of_pos_of_neg hb (sub_neg.mpr (not_le.mp hc))
    linarith
  · intro h
    have := mul_nonneg hb.le (sub_nonneg.mpr h)
    linarith

/-- Pissarides, (6.12), (6.22) and (6.27), pp. 150–155: if `rU = z + q^w(W^e − U)`, the
conditional mean of (6.27) gives `W^e − U = β/(1 − β)J^e`, `J^e = pc/q_f` (6.22) and
`q^w = θq_f`, then `rU = z + β/(1 − β)pcθ`. -/
theorem wages_rU {r z β p c θ qf qw We U Je : ℝ} (hq : qf ≠ 0)
    (h12 : r * U = z + qw * (We - U)) (h27e : We - U = β / (1 - β) * Je) (h22 : Je = p * c / qf)
    (hqw : qw = θ * qf) : r * U = z + β / (1 - β) * p * c * θ := by
  rw [h12, h27e, h22, hqw]
  field_simp

/-- Pissarides, (6.28), p. 155: substituting (6.13), (6.19) and `V = 0` into (6.27), with
`rU = z + β/(1 − β)pcθ` (`wages_rU`), "the result is, perhaps surprisingly,"
`w_j = (1 − β)z + βp(α_j + cθ)`. -/
theorem eq_6_28 {r lam β p c z θ a w U W J : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1)
    (h13 : r * W = w + lam * (U - W)) (h19 : r * J = p * a - w - lam * J)
    (h27 : W - U = β / (1 - β) * (J - 0)) (hU : r * U = z + β / (1 - β) * p * c * θ) :
    w = (1 - β) * z + β * p * (a + c * θ) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have eW : (r + lam) * (W - U) = w - r * U := by linarith
  have eJ : (r + lam) * J = p * a - w := by linarith
  have key : (1 - β) * (w - r * U) = β * (p * a - w) := by
    rw [← eW, ← eJ, h27, sub_zero]
    field_simp
  have hU' : (1 - β) * (r * U) = (1 - β) * z + β * p * c * θ := by
    rw [hU]; field_simp
  linarith

/-- Pissarides, p. 155: "Since `β < 1`, we find from (6.19) and (6.28) that `∂J_j/∂α_j > 0`":
`α ↦ (pα − (1 − β)z − βp(α + cθ))/(r + λ)` is strictly increasing for `p > 0`. -/
theorem wages_J_strictMono {r lam β p c z θ : ℝ} (hrl : 0 < r + lam) (hβ1 : β < 1) (hp : 0 < p) :
    StrictMono fun a => (p * a - ((1 - β) * z + β * p * (a + c * θ))) / (r + lam) := by
  intro a b hab
  apply div_lt_div_of_pos_right _ hrl
  have : (1 - β) * p * a < (1 - β) * p * b := mul_lt_mul_of_pos_left hab (by nlinarith)
  nlinarith

/-- Pissarides, (6.29), p. 155: substituting the wage (6.28) into (6.24), `pα_r − w(α_r) = 0` iff
`α_r = z/p + β/(1 − β)cθ`. -/
theorem eq_6_29 {β p c z θ ar : ℝ} (hp : 0 < p) (hβ1 : β < 1) :
    p * ar - ((1 - β) * z + β * p * (ar + c * θ)) = 0 ↔ ar = z / p + β / (1 - β) * c * θ := by
  have h1 : (1 - β) ≠ 0 := by linarith
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Pissarides, (6.30), p. 155: "From (6.24) and (6.14) we derive `rU = pα_r = z + β/(1 − β)pcθ`":
if `α_r = z/p + β/(1 − β)cθ` and `rU = z + β/(1 − β)pcθ` then `rU = pα_r`. -/
theorem eq_6_30 {r β p c z θ ar U : ℝ} (hp : 0 < p) (h29 : ar = z / p + β / (1 - β) * c * θ)
    (hU : r * U = z + β / (1 - β) * p * c * θ) :
    r * U = p * ar ∧ p * ar = z + β / (1 - β) * p * c * θ := by
  have e : p * ar = z + β / (1 - β) * p * c * θ := by
    rw [h29]; field_simp
  exact ⟨hU.trans e.symm, e⟩

/-- Pissarides, p. 155 ("the common `α_r` satisfies both the reservation wage formula (6.16) ...
and the hiring standard formula (6.24)"): at `α_r = z/p + β/(1 − β)cθ` the wage (6.28) equals the
worker's reservation wage `rU = z + β/(1 − β)pcθ` (6.14), and it equals `pα_r` (6.24). -/
theorem wages_reservation_consistent {β p c z θ ar : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (h29 : ar = z / p + β / (1 - β) * c * θ) :
    (1 - β) * z + β * p * (ar + c * θ) = z + β / (1 - β) * p * c * θ ∧
      (1 - β) * z + β * p * (ar + c * θ) = p * ar := by
  have h := (eq_6_29 hp hβ1).mpr h29
  have h1 : (1 - β) ≠ 0 := by linarith
  refine ⟨?_, by linarith⟩
  rw [h29]
  field_simp
  ring

/-- Pissarides, p. 155: "If unemployment had no option value, the unemployed worker's net worth
would be simply `z/r` ... the reservation productivity `pα_r` would be `z`"; in equilibrium the
option value is `rU − z = βpcθ/(1 − β)`. Here: if `rU = pα_r` (6.30) and `rU = z` then
`pα_r = z`, and in general `rU − z = βpcθ/(1 − β)`. -/
theorem wages_option_value {r β p c z θ ar U : ℝ} (h30 : r * U = p * ar)
    (hU : r * U = z + β / (1 - β) * p * c * θ) :
    r * U - z = β * p * c * θ / (1 - β) ∧ (r * U = z → p * ar = z) := by
  refine ⟨?_, fun h => by rw [← h30, h]⟩
  rw [hU]; ring

/-- Pissarides, p. 156: "If firms and workers share the surplus from a job equally (`β = 1/2`),
then the reservation productivity just covers the loss of income of the worker and the firm's
average hiring cost for each unemployed worker": `α_r = z/p + cθ` (`cθ = cv/u`). -/
theorem wages_beta_half {p c z θ : ℝ} :
    z / p + (1 / 2 : ℝ) / (1 - 1 / 2) * c * θ = z / p + c * θ := by
  norm_num

/-- Pissarides, p. 156: "For given market tightness, the common reservation productivity
increases in unemployment income, the firm's recruitment costs, the share of labor in the wage
bargain, and in tightness itself. It decreases in average productivity `p`": for
`RP(z, p, c, β, θ) = z/p + β/(1 − β)cθ` with `p, c, θ > 0`, `0 < β < 1` (and `z > 0` for `p`). -/
theorem wages_partial_statics {p c z θ β : ℝ} (hp : 0 < p) (hc : 0 < c) (hθ : 0 < θ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ z', z < z' → z / p + β / (1 - β) * c * θ < z' / p + β / (1 - β) * c * θ) ∧
      (∀ c', c < c' → z / p + β / (1 - β) * c * θ < z / p + β / (1 - β) * c' * θ) ∧
      (∀ β', β < β' → β' < 1 → z / p + β / (1 - β) * c * θ < z / p + β' / (1 - β') * c * θ) ∧
      (∀ θ', θ < θ' → z / p + β / (1 - β) * c * θ < z / p + β / (1 - β) * c * θ') ∧
      (0 < z → ∀ p', p < p' → z / p' + β / (1 - β) * c * θ < z / p + β / (1 - β) * c * θ) := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  refine ⟨fun z' hz => ?_, fun c' hc' => ?_, fun β' hβ hβ' => ?_, fun θ' hθ' => ?_,
    fun hz p' hp' => ?_⟩
  · have := div_lt_div_of_pos_right hz hp; linarith
  · have := mul_lt_mul_of_pos_left hc' hb
    nlinarith
  · have h : β / (1 - β) < β' / (1 - β') := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have := mul_lt_mul_of_pos_right h (mul_pos hc hθ)
    nlinarith
  · have := mul_lt_mul_of_pos_left hθ' (mul_pos hb hc)
    nlinarith
  · have := div_lt_div_of_pos_left hz hp hp'; linarith

/-- Pissarides, (6.31), p. 156: "simply found by taking the conditional expectation of (6.28)":
`w^e = E((1 − β)z + βp(α + cθ) | α ≥ α_r) = (1 − β)z + βp(α^e + cθ)`. -/
theorem eq_6_31 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {β p c z θ ar : ℝ} (hpos : 0 < μ.real (Set.Ioi ar)) :
    distribution_condAvg μ ar (fun a => (1 - β) * z + β * p * (a + c * θ)) =
      (1 - β) * z + β * p * (distribution_condMean μ ar + c * θ) := by
  have e : (fun a => (1 - β) * z + β * p * (a + c * θ)) =
      fun a => ((1 - β) * z + β * p * c * θ) + β * p * a := by
    funext a; ring
  rw [e, distribution_condAvg_affine hint.integrableOn hpos, distribution_condMean]
  ring

/-- Pissarides, (6.28)–(6.29), pp. 155–163: at the equilibrium reservation productivity
`α_r = z/p + β/(1 − β)cθ` every wage is `w_j = (1 − β)pα_r + βpα_j`. -/
theorem wages_decomp {β p c z θ ar a : ℝ} (hp : 0 < p) (hβ1 : β < 1)
    (h29 : ar = z / p + β / (1 - β) * c * θ) :
    (1 - β) * z + β * p * (a + c * θ) = (1 - β) * p * ar + β * p * a := by
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [h29]
  field_simp
  ring

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.5: equilibrium

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.5, pp. 156–157, (6.32)–(6.34) and
Figure 6.1. Writing `x = z/p`, the equilibrium block is the reservation productivity line
`RP(θ) = x + β/(1 − β)cθ` (6.33) (`equilibrium_RP`) and the job creation condition (6.34),

  `(1 − β)(α^e − x) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)]) = 0`  (`equilibrium_JC`),

with `α^e = E(α | α ≥ α_r)`.

* `eq_6_32`: `u = λ/(λ + θq(θ)[1 − G(α_r)])` once `θ` and `α_r` are known (the system is recursive).
* `eq_6_34`: (6.25) with the average wage (6.31) and `q_f = q(θ)[1 − G(α_r)]`, divided by `p`, is
  (6.34).
* `equilibrium_JC_mul`, `equilibrium_integral_form`: the key identity
  `[1 − G(a)]·JC(θ, a) = (1 − β)Φ(a) + (1 − β)(a − RP(θ))[1 − G(a)] − (r + λ)c/q(θ)`, so on the
  `RP` line (6.34) is `(1 − β)∫(α − α_r)⁺dG = (r + λ)c/q(θ)`, free of the conditional mean.
* `equilibrium_iff_H`, `equilibrium_Phi_pos`: an equilibrium is a zero of `H` below, and then
  `Φ(α_r) > 0`.
* `equilibrium_H`, `equilibrium_H_strictAnti`: `H(θ) = (1 − β)Φ(RP(θ)) − (r + λ)c/q(θ)` is strictly
  decreasing.
* `equilibrium_exists_unique`: under `0 < β < 1`, `c > 0`, `r + λ > 0`, support in `[0, 1]`,
  `G(z/p) < 1` (some matches beat `z/p`) and `q` positive, strictly decreasing, continuous with
  `q(θ) → ∞` as `θ → 0⁺`, there is exactly one `(θ, α_r)` with `θ > 0` solving (6.33)–(6.34)
  (with `G(α_r) < 1`).
* The envelope property (p. 156): `equilibrium_K_hasDerivAt`, `equilibrium_JC_hasDerivAt`:
  `∂JC/∂α_r = g(α_r)/[1 − G(α_r)]·(JC − (1 − β)(α_r − RP(θ)))` at a non-atom where `G′ = g`;
  `equilibrium_envelope`: on the `RP` line this is `g/(1 − G)·JC`, hence `0` at the equilibrium.
* Corrections (p. 157, "(6.34) is a vertical line ... independent of `α_r`"):
  `equilibrium_locus_slope`: on the locus `JC = 0` the slope in `α_r` is
  `−(1 − β)(α_r − RP(θ))g/(1 − G)`, nonzero off the `RP` line wherever `g > 0`;
  `equilibrium_not_vertical`: an explicit economy (two-point `G`) and `θ` with
  `JC(θ, 7/10) = 0 ≠ JC(θ, 3/10)`. Uniqueness is unaffected (`equilibrium_exists_unique`).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.33), p. 156: the reservation productivity line `RP(θ) = z/p + β/(1 − β)cθ`,
with `x = z/p`. -/
noncomputable def equilibrium_RP (β c x θ : ℝ) : ℝ := x + β / (1 - β) * c * θ

/-- Pissarides, (6.34), p. 156: the left-hand side of the job creation condition,
`(1 − β)(α^e − z/p) − βcθ − (r + λ)c/(q(θ)[1 − G(α_r)])`, at tightness `θ` and reservation
productivity `a`, with `x = z/p`. -/
noncomputable def equilibrium_JC (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c x θ a : ℝ) : ℝ :=
  (1 - β) * (distribution_condMean μ a - x) - β * c * θ - (r + lam) * c / (q θ * (1 - jd_G μ a))

/-- Pissarides, (6.33)–(6.34), p. 156: the job creation condition along the `RP` line in integral
form, `H(θ) = (1 − β)∫(α − RP(θ))⁺dG − (r + λ)c/q(θ)`. -/
noncomputable def equilibrium_H (μ : Measure ℝ) (q : ℝ → ℝ) (r lam β c x θ : ℝ) : ℝ :=
  (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) - (r + lam) * c / q θ

/-- Pissarides, (6.32), p. 156: the system is recursive: given `θ` and `α_r`, the flow
equilibrium `λ(1 − u) = θq(θ)[1 − G(α_r)]u` gives `u = λ/(λ + θq(θ)[1 − G(α_r)])`. -/
theorem eq_6_32 {q : ℝ → ℝ} {μ : Measure ℝ} {lam θ ar u : ℝ} (hlam : 0 < lam)
    (hf : 0 ≤ θ * q θ * (1 - jd_G μ ar)) :
    lam * (1 - u) = θ * q θ * (1 - jd_G μ ar) * u ↔
      u = lam / (lam + θ * q θ * (1 - jd_G μ ar)) := by
  have hs : 0 < lam + θ * q θ * (1 - jd_G μ ar) := by linarith
  rw [eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

/-- Pissarides, (6.34), p. 156: "after substituting wages from (6.31) into the condition for job
creation, (6.25)": with `w^e = (1 − β)z + βp(α^e + cθ)` and `q_f = q(θ)[1 − G(α_r)] ≠ 0`,
`pα^e − w^e − (r + λ)pc/q_f = 0` iff (6.34) holds (`p > 0`). -/
theorem eq_6_34 {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β p c z θ ar : ℝ} (hp : 0 < p) :
    p * distribution_condMean μ ar -
        ((1 - β) * z + β * p * (distribution_condMean μ ar + c * θ)) -
          (r + lam) * (p * c / (q θ * (1 - jd_G μ ar))) = 0 ↔
      equilibrium_JC μ q r lam β c (z / p) θ ar = 0 := by
  unfold equilibrium_JC
  have e : p * distribution_condMean μ ar -
        ((1 - β) * z + β * p * (distribution_condMean μ ar + c * θ)) -
          (r + lam) * (p * c / (q θ * (1 - jd_G μ ar))) =
      p * ((1 - β) * (distribution_condMean μ ar - z / p) - β * c * θ -
        (r + lam) * c / (q θ * (1 - jd_G μ ar))) := by
    field_simp
    ring
  rw [e, mul_eq_zero]
  exact ⟨fun h => h.resolve_left hp.ne', Or.inr⟩

/-- Pissarides, (6.34), p. 156 (the identity behind the envelope property): if `1 − G(a) > 0`,
`q(θ) ≠ 0` and `β ≠ 1`, then
`[1 − G(a)]·JC(θ, a) = (1 − β)Φ(a) + (1 − β)(a − RP(θ))[1 − G(a)] − (r + λ)c/q(θ)`. -/
theorem equilibrium_JC_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a) :
    (1 - jd_G μ a) * equilibrium_JC μ q r lam β c x θ a =
      (1 - β) * jd_Phi μ a + (1 - β) * (a - equilibrium_RP β c x θ) * (1 - jd_G μ a) -
        (r + lam) * c / q θ := by
  have hspec := distribution_condMean_spec hint hpos
  have h1 : (1 - β) ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  unfold equilibrium_JC equilibrium_RP
  rw [← hspec]
  field_simp
  ring

/-- Pissarides, (6.33)–(6.34), p. 156 (the integral form): on the `RP` line `a = RP(θ)`, with
`1 − G(a) > 0` and `q(θ) ≠ 0`, the job creation condition (6.34) holds iff
`(1 − β)∫(α − α_r)⁺dG(α) = (r + λ)c/q(θ)`. -/
theorem equilibrium_integral_form {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ)) :
    equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 ↔
      (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
  have h := equilibrium_JC_mul (c := c) (x := x) (r := r) (lam := lam) hint hβ1 hq hpos
  rw [sub_self, mul_zero, zero_mul, add_zero] at h
  constructor
  · intro h0; rw [h0, mul_zero] at h; linarith
  · intro h0
    have : (1 - jd_G μ (equilibrium_RP β c x θ)) *
        equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 := by rw [h]; linarith
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'

/-- Pissarides, p. 156 ("(6.34) can be solved uniquely for `θ`, as in chapter 1"): with
`0 ≤ β < 1`, `c > 0`, `r + λ > 0` and `q` positive and strictly decreasing on `θ > 0`, the
integral form `H(θ) = (1 − β)Φ(RP(θ)) − (r + λ)c/q(θ)` is strictly decreasing on `θ > 0`. -/
theorem equilibrium_H_strictAnti {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x : ℝ} (hrl : 0 < r + lam)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) :
    StrictAntiOn (equilibrium_H μ q r lam β c x) (Set.Ioi 0) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have hb : 0 ≤ β / (1 - β) := div_nonneg hβ0 (by linarith)
  have hRP : equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_left hlt.le (mul_nonneg hb hc.le)
    nlinarith
  have hΦ := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hRP) (by linarith : 0 ≤ 1 - β)
  have hcost : (r + lam) * c / q θ₁ < (r + lam) * c / q θ₂ :=
    div_lt_div_of_pos_left (mul_pos hrl hc) (hq θ₂ h₂) (hanti h₁ h₂ hlt)
  unfold equilibrium_H
  linarith

/-- Pissarides, (6.33)–(6.34), p. 156: with `β < 1`, `c > 0`, `r + λ > 0` and `q(θ) > 0`, the
pair `(θ, RP(θ))` solves (6.34) with `G(RP(θ)) < 1` iff `H(θ) = 0`. -/
theorem equilibrium_iff_H {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : 0 < q θ) :
    (0 < 1 - jd_G μ (equilibrium_RP β c x θ) ∧
      equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0) ↔
      equilibrium_H μ q r lam β c x θ = 0 := by
  constructor
  · rintro ⟨hpos, hJC⟩
    have := (equilibrium_integral_form hint hβ1.ne hq.ne' hpos).mp hJC
    unfold equilibrium_H; linarith
  · intro hH
    have hH' : (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
      unfold equilibrium_H at hH; linarith
    have hΦpos : 0 < jd_Phi μ (equilibrium_RP β c x θ) := by
      have : 0 < (r + lam) * c / q θ := div_pos (mul_pos hrl hc) hq
      rw [← hH'] at this
      exact pos_of_mul_pos_right this (by linarith)
    have hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ) := by
      rw [jd_one_sub_G]; exact (jd_Phi_pos_iff_real hint _).mp hΦpos
    exact ⟨hpos, (equilibrium_integral_form hint hβ1.ne hq.ne' hpos).mpr hH'⟩

/-- Pissarides, p. 156: at an equilibrium (`H(θ) = 0`) the option value is positive,
`Φ(RP(θ)) = (r + λ)c/((1 − β)q(θ)) > 0`. -/
theorem equilibrium_Phi_pos {μ : Measure ℝ} {q : ℝ → ℝ} {r lam β c x θ : ℝ} (hrl : 0 < r + lam)
    (hβ1 : β < 1) (hc : 0 < c) (hq : 0 < q θ) (hH : equilibrium_H μ q r lam β c x θ = 0) :
    0 < jd_Phi μ (equilibrium_RP β c x θ) := by
  have hH' : (1 - β) * jd_Phi μ (equilibrium_RP β c x θ) = (r + lam) * c / q θ := by
    unfold equilibrium_H at hH; linarith
  have : 0 < (r + lam) * c / q θ := div_pos (mul_pos hrl hc) hq
  rw [← hH'] at this
  exact pos_of_mul_pos_right this (by linarith)

/-- Pissarides, pp. 156–157 ("Hence, with knowledge of `r`, (6.34) can be solved uniquely for `θ`
... Then, with knowledge of `θ`, equation (6.33) gives the reservation productivity";
"Equilibrium is given by the intersection of the two lines and is unique"): with
`0 < β < 1`, `c > 0`, `r + λ > 0`, `G` supported in `[0, 1]`, `G(z/p) < 1` and `q` positive,
strictly decreasing and continuous on `θ > 0` with `q(θ) → ∞` as `θ → 0⁺`, there is exactly one
pair `(θ, α_r)` with `θ > 0`, `α_r = RP(θ)` (6.33), `G(α_r) < 1` and (6.34). -/
theorem equilibrium_exists_unique {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : μ (Set.Ioi 1) = 0) (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hx : 0 < μ.real (Set.Ioi x)) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hcont : ContinuousOn q (Set.Ioi 0)) (hinada : Tendsto q (𝓝[>] 0) atTop) :
    ∃! y : ℝ × ℝ, 0 < y.1 ∧ y.2 = equilibrium_RP β c x y.1 ∧ 0 < 1 - jd_G μ y.2 ∧
      equilibrium_JC μ q r lam β c x y.1 y.2 = 0 := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hiff : ∀ θ > 0, (0 < 1 - jd_G μ (equilibrium_RP β c x θ) ∧
      equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0) ↔
      equilibrium_H μ q r lam β c x θ = 0 := fun θ hθ =>
    equilibrium_iff_H hint hrl hβ1 hc (hq θ hθ)
  have hHanti := equilibrium_H_strictAnti (x := x) hint hrl hβ0.le hβ1 hc hq hanti
  -- existence by the intermediate value theorem
  have hΦx : 0 < jd_Phi μ x := (jd_Phi_pos_iff_real hint x).mpr hx
  set L : ℝ := (1 - β) * jd_Phi μ x with hL
  have hL0 : 0 < L := mul_pos (by linarith) hΦx
  have hRPcont : Continuous fun θ => equilibrium_RP β c x θ := by
    unfold equilibrium_RP; fun_prop
  have hlim : Tendsto (equilibrium_H μ q r lam β c x) (𝓝[>] 0) (𝓝 L) := by
    have h1' : Tendsto (fun θ => (1 - β) * jd_Phi μ (equilibrium_RP β c x θ)) (𝓝[>] 0)
        (𝓝 ((1 - β) * jd_Phi μ (equilibrium_RP β c x 0))) :=
      ((continuous_const.mul ((jd_Phi_continuous hint).comp hRPcont)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h2' : Tendsto (fun θ => (r + lam) * c * (q θ)⁻¹) (𝓝[>] 0) (𝓝 ((r + lam) * c * 0)) :=
      hinada.inv_tendsto_atTop.const_mul _
    have h3 := h1'.sub h2'
    have e0 : equilibrium_RP β c x 0 = x := by unfold equilibrium_RP; ring
    rw [e0, mul_zero, sub_zero] at h3
    refine h3.congr' (Eventually.of_forall fun θ => ?_)
    simp only [equilibrium_H, div_eq_mul_inv]
  obtain ⟨a, haH, ha0⟩ := ((hlim.eventually (lt_mem_nhds hL0)).and self_mem_nhdsWithin).exists
  have ha0 : 0 < a := ha0
  set b : ℝ := max a ((1 - x) / (β / (1 - β) * c)) + 1 with hbdef
  have hab : a < b := by have := le_max_left a ((1 - x) / (β / (1 - β) * c)); linarith
  have hb0 : 0 < b := by linarith
  have hRPb : 1 ≤ equilibrium_RP β c x b := by
    have h2 : (1 - x) / (β / (1 - β) * c) < b := by
      have := le_max_right a ((1 - x) / (β / (1 - β) * c)); linarith
    rw [div_lt_iff₀ (mul_pos hb hc)] at h2
    unfold equilibrium_RP; nlinarith
  have hHb : equilibrium_H μ q r lam β c x b < 0 := by
    unfold equilibrium_H
    rw [Pissarides.JobDestruction.distribution_Phi_eq_zero h1 hRPb, mul_zero, zero_sub,
      neg_lt_zero]
    exact div_pos (mul_pos hrl hc) (hq b hb0)
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun y hy => lt_of_lt_of_le ha0 hy.1
  have hHcont : ContinuousOn (equilibrium_H μ q r lam β c x) (Set.Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (continuous_const.mul ((jd_Phi_continuous hint).comp hRPcont)).continuousOn
    · exact continuousOn_const.div (hcont.mono hsub) fun y hy => (hq y (hsub hy)).ne'
  obtain ⟨θ, hθab, hθ⟩ := intermediate_value_Icc' hab.le hHcont ⟨hHb.le, haH.le⟩
  have hθ0 : 0 < θ := hsub hθab
  obtain ⟨hpos, hJC⟩ := (hiff θ hθ0).mpr hθ
  refine ⟨(θ, equilibrium_RP β c x θ), ⟨hθ0, rfl, hpos, hJC⟩, ?_⟩
  rintro ⟨θ', a'⟩ ⟨hθ', ha', hpos', hJC'⟩
  simp only at hθ' ha' hpos' hJC'
  subst ha'
  have hH' := (hiff θ' hθ').mp ⟨hpos', hJC'⟩
  have : θ' = θ := hHanti.injOn hθ' hθ0 (hH'.trans hθ.symm)
  subst this
  rfl

/-- Pissarides, p. 156 (the envelope property): at a non-atom `a₀` of `G` where `G′(a₀) = g`, the
numerator `K(a) = (1 − β)Φ(a) + (1 − β)(a − R)[1 − G(a)]` of `[1 − G(a)]·JC(θ, a)` has derivative
`−(1 − β)(a₀ − R)g` (`R = RP(θ)`): the effects of `a` through `Φ` and through `1 − G` cancel
except for the term `(a − R)`. -/
theorem equilibrium_K_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {β R a₀ g : ℝ} (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) :
    HasDerivAt (fun a => (1 - β) * jd_Phi μ a + (1 - β) * (a - R) * (1 - jd_G μ a))
      (-(1 - β) * (a₀ - R) * g) a₀ := by
  have hΦ := jd_Phi_hasDerivAt hint hatom
  rw [← jd_one_sub_G] at hΦ
  have h1 := hΦ.const_mul (1 - β)
  have hlin : HasDerivAt (fun a => (1 - β) * (a - R)) (1 - β) a₀ := by
    simpa using ((hasDerivAt_id a₀).sub_const R).const_mul (1 - β)
  have h2 := hlin.mul (hg.const_sub 1)
  convert h1.add h2 using 1
  ring

/-- Pissarides, p. 156: the derivative of the left-hand side of (6.34) with respect to the
reservation productivity. At a non-atom `a₀` with `G′(a₀) = g`, `1 − G(a₀) > 0`, `q(θ) ≠ 0` and
`β ≠ 1`, `∂JC/∂a = g/[1 − G(a₀)]·(JC(θ, a₀) − (1 − β)(a₀ − RP(θ)))`. -/
theorem equilibrium_JC_hasDerivAt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a₀ g : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a₀) (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (g / (1 - jd_G μ a₀) * (equilibrium_JC μ q r lam β c x θ a₀ -
        (1 - β) * (a₀ - equilibrium_RP β c x θ))) a₀ := by
  set R := equilibrium_RP β c x θ with hR
  set K : ℝ → ℝ := fun a => (1 - β) * jd_Phi μ a + (1 - β) * (a - R) * (1 - jd_G μ a) -
    (r + lam) * c / q θ with hK
  have hKd : HasDerivAt K (-(1 - β) * (a₀ - R) * g) a₀ := by
    have := (equilibrium_K_hasDerivAt (β := β) (R := R) hint hatom hg).sub_const
      ((r + lam) * c / q θ)
    exact this
  have hDd : HasDerivAt (fun a => 1 - jd_G μ a) (-g) a₀ := hg.const_sub 1
  have hquot := hKd.div hDd hpos.ne'
  have hev : ∀ᶠ a in 𝓝 a₀, 0 < 1 - jd_G μ a :=
    hDd.continuousAt.eventually (lt_mem_nhds hpos)
  have heq : (fun a => equilibrium_JC μ q r lam β c x θ a) =ᶠ[𝓝 a₀]
      fun a => K a / (1 - jd_G μ a) := by
    filter_upwards [hev] with a ha
    rw [eq_div_iff ha.ne', mul_comm]
    exact equilibrium_JC_mul hint hβ1 hq ha
  have hK0 : K a₀ = (1 - jd_G μ a₀) * equilibrium_JC μ q r lam β c x θ a₀ :=
    (equilibrium_JC_mul hint hβ1 hq hpos).symm
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hK0]
  field_simp
  ring

/-- Pissarides, p. 156: "By differentiating equation (6.34) with respect to the reservation
productivity, we find that the two effects that `α_r` has on it, through `α^e` and through
`G(α_r)`, cancel each other out ... (an envelope property implied by the optimality of `α_r`)":
on the `RP` line `∂JC/∂α_r = g/[1 − G(α_r)]·JC`, which is `0` at an equilibrium (`JC = 0`). -/
theorem equilibrium_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ g : ℝ} (hβ1 : β ≠ 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ (equilibrium_RP β c x θ))
    (hatom : μ {equilibrium_RP β c x θ} = 0)
    (hg : HasDerivAt (jd_G μ) g (equilibrium_RP β c x θ)) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (g / (1 - jd_G μ (equilibrium_RP β c x θ)) *
        equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ)) (equilibrium_RP β c x θ) ∧
      (equilibrium_JC μ q r lam β c x θ (equilibrium_RP β c x θ) = 0 →
        HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a) 0
          (equilibrium_RP β c x θ)) := by
  have h := equilibrium_JC_hasDerivAt (c := c) (r := r) (lam := lam) (x := x) hint hβ1 hq hpos
    hatom hg
  rw [sub_self, mul_zero, sub_zero] at h
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, mul_zero] at h
  exact h

/-- Pissarides, p. 157 (correction to "The equation for tightness, (6.34), is a vertical line"):
on the locus `JC(θ, a₀) = 0` the slope of `JC` in the reservation productivity is
`−(1 − β)(a₀ − RP(θ))g/[1 − G(a₀)]`, which is nonzero whenever `a₀ ≠ RP(θ)`, `g > 0` and `β < 1`;
the locus is vertical only where it crosses the `RP` line. -/
theorem equilibrium_locus_slope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun s => s) μ) {q : ℝ → ℝ} {r lam β c x θ a₀ g : ℝ} (hβ1 : β < 1)
    (hq : q θ ≠ 0) (hpos : 0 < 1 - jd_G μ a₀) (hatom : μ {a₀} = 0)
    (hg : HasDerivAt (jd_G μ) g a₀) (h0 : equilibrium_JC μ q r lam β c x θ a₀ = 0) :
    HasDerivAt (fun a => equilibrium_JC μ q r lam β c x θ a)
      (-(1 - β) * (a₀ - equilibrium_RP β c x θ) * g / (1 - jd_G μ a₀)) a₀ ∧
      (0 < g → a₀ ≠ equilibrium_RP β c x θ →
        -(1 - β) * (a₀ - equilibrium_RP β c x θ) * g / (1 - jd_G μ a₀) ≠ 0) := by
  have h := equilibrium_JC_hasDerivAt (c := c) (r := r) (lam := lam) (x := x) hint hβ1.ne hq
    hpos hatom hg
  rw [h0, zero_sub] at h
  refine ⟨h.congr_deriv (by field_simp), fun hg0 hne => ?_⟩
  have h1 : (1 - β) ≠ 0 := by linarith
  have h2 : a₀ - equilibrium_RP β c x θ ≠ 0 := sub_ne_zero.mpr hne
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) hg0.ne') hpos.ne'

/-- Pissarides, p. 157 (correction, an explicit economy): "(6.34) is a vertical line" and
"(6.34) is independent of `α_r`" fail away from the `RP` line. With `G = ½δ_{1/2} + ½δ_1`,
`q(θ) = 1/(1 + θ)`, `β = 1/2`, `r = 1/2`, `λ = 1/4`, `c = 1/15`, `z/p = 0` and `θ = 3`,
`JC(3, 7/10) = 0` but `JC(3, 3/10) = 3/40 ≠ 0`. -/
theorem equilibrium_not_vertical :
    equilibrium_JC (Pissarides.JobDestruction.distribution_twoPoint (1 / 2) (1 / 2))
        (fun θ => 1 / (1 + θ)) (1 / 2) (1 / 4) (1 / 2) (1 / 15) 0 3 (7 / 10) = 0 ∧
      equilibrium_JC (Pissarides.JobDestruction.distribution_twoPoint (1 / 2) (1 / 2))
        (fun θ => 1 / (1 + θ)) (1 / 2) (1 / 4) (1 / 2) (1 / 15) 0 3 (3 / 10) = 3 / 40 := by
  obtain ⟨hG₁, -, hm₁⟩ := distribution_twoPoint_above (a := 1 / 2) (w := 1 / 2) (R := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hG₂, -, hm₂⟩ := distribution_twoPoint_below (a := 1 / 2) (w := 1 / 2) (R := 3 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold equilibrium_JC
  rw [hG₁, hm₁, hG₂, hm₂]
  norm_num

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.5: comparative statics of the equilibrium block

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.5, pp. 157–160, (6.35)–(6.36) and
Figure 6.2. An equilibrium is a `θ > 0` with `H(θ) = 0` and `α_r = RP(θ)` (`equilibrium_iff_H`).
Most results are proved globally (comparing two equilibria, using that `H` is strictly
decreasing); (6.35) and (6.36) are proved by implicit differentiation along a differentiable
solution path, as in Chapter 2.

* `statics_root_le`: the comparison principle for zeros of strictly decreasing functions.
* `z/p` (pp. 158–159): `statics_x`: a higher `z/p` lowers `θ` and raises `α_r`, by less than the
  rise in `z/p` (the global form of `0 < ∂α_r/∂(z/p) < 1`); `statics_p`: higher `p` raises `θ`
  and lowers `α_r` (`z > 0`); `statics_z_proportional`; `eq_6_35`: the derivative formula (6.35)
  with `0 < ∂α_r/∂(z/p) < 1` and `∂θ/∂(z/p) < 0`.
* Distribution shifts (p. 159): `statics_Phi_le` (a distribution with a larger option value at the
  equilibrium has weakly higher `θ` and `α_r`), `statics_shift` (additive shifts raise both,
  strictly) and `statics_mps` (mean-preserving spreads raise both, weakly).
* Correction (p. 159): `statics_mps_condMean_counterexample`: a mean-preserving spread can lower
  the conditional mean `α^e` (`G = ½δ_{1/5} + ½δ_{9/10}`, `α_r = 2/5`: `9/10 → 99/130`) while
  `1 − G(α_r)` rises (`1/2 → 13/18`) and the option value rises (`1/4 → 47/180`); the book's
  argument fails but its conclusion (`statics_mps`) holds.
* The share `β` (pp. 159–160): `statics_beta` (higher `β` lowers `θ`); `eq_6_36`: the derivative
  formula (6.36), whose sign is that of `η − β` (`α_r` maximal at `β = η`), and `∂θ/∂β < 0`.
* `statics_c` (correction, p. 160): higher hiring cost `c` lowers `θ` and, whenever the job-finding
  rate `θq(θ)` is increasing (every constant-returns matching function), also `α_r`; the book
  calls the effect on `α_r` ambiguous.
* `statics_rl` (p. 160): higher `r` or `λ` lowers both `θ` and `α_r`.
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- The comparison principle used for all global comparative statics: if `H₂` is strictly
decreasing on `θ > 0`, `H₁(θ₁) = 0 = H₂(θ₂)` and `H₂(θ₁) ≤ H₁(θ₁)`, then `θ₂ ≤ θ₁`; if
`H₂(θ₁) < H₁(θ₁)` then `θ₂ < θ₁`. -/
theorem statics_root_le {H₁ H₂ : ℝ → ℝ} {θ₁ θ₂ : ℝ} (hanti : StrictAntiOn H₂ (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : H₁ θ₁ = 0) (h₂ : H₂ θ₂ = 0) :
    (H₂ θ₁ ≤ H₁ θ₁ → θ₂ ≤ θ₁) ∧ (H₂ θ₁ < H₁ θ₁ → θ₂ < θ₁) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have := hanti hθ₁ hθ₂ (not_le.mp hc)
    linarith
  · by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with hlt | heq
    · have := hanti hθ₁ hθ₂ hlt; linarith
    · subst heq; linarith

/-- Pissarides, p. 158 and Figure 6.2: "Higher ratio of unemployment income to productivity, `z/p`,
shifts the `RP` line ... up and the `θ` line to the left ... market tightness falls"; by (6.35)
"the reservation productivity increases", with `∂α_r/∂(z/p) < 1`. Globally: if `θᵢ > 0` are the
equilibria at `x₁ < x₂` (`x = z/p`), then `θ₂ < θ₁`, `α_r` rises, and it rises by less than `x`. -/
theorem statics_x {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hx : x₁ < x₂)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₂ ∧
      equilibrium_RP β c x₂ θ₂ - equilibrium_RP β c x₁ θ₁ < x₂ - x₁ := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hΦ₁ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  have hlt : equilibrium_RP β c x₁ θ₁ < equilibrium_RP β c x₂ θ₁ := by
    unfold equilibrium_RP; linarith
  have hΦ := jd_Phi_strictAnti_of_pos hint hlt hΦ₁
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint hrl hβ0.le hβ1 hc hq hanti) hθ₁ hθ₂
      h₁ h₂).2 ?_
    unfold equilibrium_H
    have := mul_lt_mul_of_pos_left hΦ (by linarith : (0 : ℝ) < 1 - β)
    linarith
  have hdiff : equilibrium_RP β c x₂ θ₂ - equilibrium_RP β c x₁ θ₁ < x₂ - x₁ := by
    unfold equilibrium_RP
    have := mul_lt_mul_of_pos_left hθ (mul_pos hb hc)
    nlinarith
  refine ⟨hθ, ?_, hdiff⟩
  -- `q(θ₂) > q(θ₁)`, so `Φ(α₂) < Φ(α₁)`, so `α₂ > α₁`
  have hq12 := hanti hθ₂ hθ₁ hθ
  have e₁ : (1 - β) * jd_Phi μ (equilibrium_RP β c x₁ θ₁) = (r + lam) * c / q θ₁ := by
    unfold equilibrium_H at h₁; linarith
  have e₂ : (1 - β) * jd_Phi μ (equilibrium_RP β c x₂ θ₂) = (r + lam) * c / q θ₂ := by
    unfold equilibrium_H at h₂; linarith
  have hcost : (r + lam) * c / q θ₂ < (r + lam) * c / q θ₁ :=
    div_lt_div_of_pos_left (mul_pos hrl hc) (hq θ₁ hθ₁) hq12
  by_contra hcon
  have h := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint (not_lt.mp hcon))
    (by linarith : (0 : ℝ) ≤ 1 - β)
  linarith

/-- Pissarides, p. 163 (and p. 157, "`z` and `p` ... enter in ratio form and have a similar—but
with opposite sign—influence"): with `z > 0`, higher productivity `p₁ < p₂` raises tightness and
lowers the reservation productivity. -/
theorem statics_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hz : 0 < z)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) :
    θ₁ < θ₂ ∧ equilibrium_RP β c (z / p₂) θ₂ < equilibrium_RP β c (z / p₁) θ₁ := by
  have hx : z / p₂ < z / p₁ := div_lt_div_of_pos_left hz hp₁ hp
  obtain ⟨h1, h2, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₂ hθ₁ h₂ h₁
  exact ⟨h1, h2⟩

/-- Pissarides, p. 158: "if unemployment income was proportional to average productivity ... both
these effects would disappear": with `z = ρp` the equilibrium block depends on `z/p = ρ` only. -/
theorem statics_z_proportional {ρ p : ℝ} (hp : p ≠ 0) : ρ * p / p = ρ := by
  field_simp

/-- Pissarides, (6.35), p. 158: implicit differentiation of (6.33)–(6.34) with respect to
`x = z/p`. Let `θ(s)`, `α(s)` solve `α(s) = s + β/(1 − β)cθ(s)` and
`(1 − β)Φ(α(s)) = (r + λ)c/q(θ(s))` for all `s`, be differentiable at `t`, `q` differentiable at
`θ(t)` with elasticity `η = −θq′/q > 0`, and `G` without atom at `α(t)`. Then
`α′ = (r + λ)η/((r + λ)η + βθq(θ)[1 − G(α_r)])`, which lies in `(0, 1)`, and `θ′ < 0`. -/
theorem eq_6_35 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam β c q' θ' α' η t : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hθd : HasDerivAt θ θ' t) (hαd : HasDerivAt α α' t)
    (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 < η) (hRP : ∀ s, α s = s + β / (1 - β) * c * θ s)
    (hJC : ∀ s, (1 - β) * jd_Phi μ (α s) = (r + lam) * c / q (θ s)) :
    α' = (r + lam) * η / ((r + lam) * η + β * θ t * q (θ t) * (1 - jd_G μ (α t))) ∧
      0 < α' ∧ α' < 1 ∧ θ' < 0 := by
  have h1b : (1 - β) ≠ 0 := by linarith
  -- differentiate (6.33)
  have hR : HasDerivAt α (1 + β / (1 - β) * c * θ') t := by
    have := (hasDerivAt_id' t).add (hθd.const_mul (β / (1 - β) * c))
    rw [show α = fun s => s + β / (1 - β) * c * θ s from funext hRP]
    exact this
  have e1 : α' = 1 + β / (1 - β) * c * θ' := hαd.unique hR
  -- differentiate (6.34) in integral form
  have hL : HasDerivAt (fun s => (1 - β) * jd_Phi μ (α s))
      ((1 - β) * (-(1 - jd_G μ (α t)) * α')) t := by
    have := Pissarides.JobDestruction.shifts_Phi_hasDerivAt hint hαd hatom
    exact this.const_mul (1 - β)
  have hRt : HasDerivAt (fun s => (r + lam) * c / q (θ s))
      ((r + lam) * c * η / (θ t * q (θ t)) * θ') t :=
    Pissarides.JobDestruction.shifts_cost_hasDerivAt hθd hqd hq.ne' hθ.ne' hη
  have e2 : (1 - β) * (-(1 - jd_G μ (α t)) * α') =
      (r + lam) * c * η / (θ t * q (θ t)) * θ' := by
    have hfun : (fun s => (1 - β) * jd_Phi μ (α s)) = fun s => (r + lam) * c / q (θ s) :=
      funext hJC
    rw [hfun] at hL
    exact hL.unique hRt
  set A := 1 - jd_G μ (α t) with hA
  set Q := θ t * q (θ t) with hQ
  have hQ0 : 0 < Q := mul_pos hθ hq
  set D := (r + lam) * η + β * Q * A with hD
  have hD0 : 0 < D := by
    have := mul_pos (mul_pos hβ0 hQ0) hpos
    have := mul_pos hrl hη0
    linarith
  have key : α' * D = (r + lam) * η := by
    have e2' : (1 - β) * A * α' * Q = -((r + lam) * c * η * θ') := by
      have h3 : (r + lam) * c * η / Q * θ' * Q = (r + lam) * c * η * θ' := by field_simp
      have := congrArg (· * Q) e2
      linear_combination -this - h3
    have e1' : (1 - β) * α' = (1 - β) + β * c * θ' := by
      rw [e1]; field_simp
    have h0 : (1 - β) * (α' * D - (r + lam) * η) = 0 := by
      rw [hD]; linear_combination β * e2' + (r + lam) * η * e1'
    have := (mul_eq_zero.mp h0).resolve_left h1b
    linarith
  have hα : α' = (r + lam) * η / D := by
    rw [eq_div_iff hD0.ne']; exact key
  have hα' : α' = (r + lam) * η / ((r + lam) * η + β * θ t * q (θ t) * A) := by
    rw [hα, hD, hQ]; ring
  have hα0 : 0 < α' := by rw [hα]; exact div_pos (mul_pos hrl hη0) hD0
  have hα1 : α' < 1 := by
    rw [hα, div_lt_one hD0]
    have := mul_pos (mul_pos hβ0 hQ0) hpos
    linarith
  refine ⟨hα', hα0, hα1, ?_⟩
  have e1' : β * c * θ' = (1 - β) * (α' - 1) := by
    rw [e1]; field_simp; ring
  have : β * c * θ' < 0 := by rw [e1']; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  by_contra hcon
  have := mul_nonneg (mul_pos hβ0 hc).le (not_lt.mp hcon)
  linarith

/-- Pissarides, p. 159 (the general principle behind the distribution shifts): if `θ₁` and `θ₂`
are the equilibria under distributions `μ₁`, `μ₂` (other parameters equal) and the option value
at the first equilibrium is at least as large under `μ₂`, `Φ₁(α₁) ≤ Φ₂(α₁)`, then `θ₁ ≤ θ₂` and
`α₁ ≤ α₂`; if `Φ₁(α₁) < Φ₂(α₁)` both inequalities are strict. -/
theorem statics_Phi_le {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₂]
    (hint₂ : Integrable (fun s => s) μ₂) {q : ℝ → ℝ} {r lam β c x θ₁ θ₂ : ℝ}
    (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ₁ q r lam β c x θ₁ = 0) (h₂ : equilibrium_H μ₂ q r lam β c x θ₂ = 0)
    (hΦ : jd_Phi μ₁ (equilibrium_RP β c x θ₁) ≤ jd_Phi μ₂ (equilibrium_RP β c x θ₁)) :
    (θ₁ ≤ θ₂ ∧ equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂) ∧
      (jd_Phi μ₁ (equilibrium_RP β c x θ₁) < jd_Phi μ₂ (equilibrium_RP β c x θ₁) →
        θ₁ < θ₂ ∧ equilibrium_RP β c x θ₁ < equilibrium_RP β c x θ₂) := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hanti₂ := equilibrium_H_strictAnti (x := x) hint₂ hrl hβ0.le hβ1 hc hq hanti
  have hcmp := statics_root_le (H₁ := equilibrium_H μ₂ q r lam β c x)
    (H₂ := equilibrium_H μ₂ q r lam β c x) hanti₂ hθ₂ hθ₁ h₂
  have hRP : ∀ {a b : ℝ}, a ≤ b → equilibrium_RP β c x a ≤ equilibrium_RP β c x b :=
    fun hab => by
      unfold equilibrium_RP
      have := mul_le_mul_of_nonneg_left hab (mul_pos hb hc).le
      nlinarith
  have hRPs : ∀ {a b : ℝ}, a < b → equilibrium_RP β c x a < equilibrium_RP β c x b :=
    fun hab => by
      unfold equilibrium_RP
      have := mul_lt_mul_of_pos_left hab (mul_pos hb hc)
      nlinarith
  -- `H₂(θ₁) ≥ H₁(θ₁) = 0`
  have hH : 0 ≤ equilibrium_H μ₂ q r lam β c x θ₁ := by
    unfold equilibrium_H at h₁ ⊢
    have := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 - β)
    linarith
  have hle : θ₁ ≤ θ₂ := by
    by_contra hcon
    have := hanti₂ hθ₂ hθ₁ (not_le.mp hcon)
    linarith
  refine ⟨⟨hle, hRP hle⟩, fun hlt => ?_⟩
  have hH' : 0 < equilibrium_H μ₂ q r lam β c x θ₁ := by
    unfold equilibrium_H at h₁ ⊢
    have := mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 1 - β)
    linarith
  have hlt' : θ₁ < θ₂ := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · subst h; linarith
  exact ⟨hlt', hRPs hlt'⟩

/-- Pissarides, p. 159: "Additive shifts in the distribution of productivities `G(α)` ... shift
the `θ` line ... to the right. This increases both market tightness and, through it, the
reservation productivity": shifting `G` to the right by `d > 0` strictly raises the equilibrium
`θ` and `α_r`. -/
theorem statics_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x d θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hd : 0 < d)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x θ₁ = 0)
    (h₂ : equilibrium_H (μ.map fun s => s + d) q r lam β c x θ₂ = 0) :
    θ₁ < θ₂ ∧ equilibrium_RP β c x θ₁ < equilibrium_RP β c x θ₂ := by
  have hm : Measurable fun s : ℝ => s + d := measurable_add_const d
  have hint₂ : Integrable (fun s => s) (μ.map fun s => s + d) :=
    (integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).mpr
      (hint.add (integrable_const d))
  have hΦ₁ := equilibrium_Phi_pos hrl hβ1 hc (hq θ₁ hθ₁) h₁
  have hsh := distribution_shift_Phi_ge hint hd.le (equilibrium_RP β c x θ₁)
  exact (statics_Phi_le hint₂ hrl hβ0 hβ1 hc hq hanti hθ₁ hθ₂ h₁ h₂ hsh.1).2 (hsh.2 hd hΦ₁)

/-- Pissarides, p. 159: "The `θ` line in figure 6.1 shifts to the right, increasing both
labor-market tightness and the reservation productivity": if `ψ` is a mean-preserving spread of
`φ`, the equilibrium `θ` and `α_r` under `ψ` are at least those under `φ` (via the integral form
of (6.34): the spread raises `∫(α − α_r)⁺dG`). -/
theorem statics_mps {ψ φ : Measure ℝ} [IsProbabilityMeasure ψ] [IsProbabilityMeasure φ]
    (hiφ : Integrable (fun s => s) φ) (hiψ : Integrable (fun s => s) ψ)
    (hmps : SargentStachurski.AdditionalApplications.IsMPS ψ φ) {q : ℝ → ℝ}
    {r lam β c x θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H φ q r lam β c x θ₁ = 0)
    (h₂ : equilibrium_H ψ q r lam β c x θ₂ = 0) :
    θ₁ ≤ θ₂ ∧ equilibrium_RP β c x θ₁ ≤ equilibrium_RP β c x θ₂ :=
  (statics_Phi_le hiψ hrl hβ0 hβ1 hc hq hanti hθ₁ hθ₂ h₁ h₂
    (distribution_mps_Phi hiφ hiψ hmps _)).1

/-- A distribution with three atoms, `w₁δ_{a₁} + w₂δ_{a₂} + w₃δ_{a₃}`. -/
noncomputable def statics_threePoint (w₁ a₁ w₂ a₂ w₃ a₃ : ℝ) : Measure ℝ :=
  ENNReal.ofReal w₁ • Measure.dirac a₁ + ENNReal.ofReal w₂ • Measure.dirac a₂ +
    ENNReal.ofReal w₃ • Measure.dirac a₃

/-- Integrals against a three-point distribution with nonnegative weights. -/
theorem statics_threePoint_integral {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (h₃ : 0 ≤ w₃) (f : ℝ → ℝ) :
    Integrable f (statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃) ∧
      ∫ s, f s ∂statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃ = w₁ * f a₁ + w₂ * f a₂ + w₃ * f a₃ := by
  have i₁ : Integrable f (ENNReal.ofReal w₁ • Measure.dirac a₁) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i₂ : Integrable f (ENNReal.ofReal w₂ • Measure.dirac a₂) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have i₃ : Integrable f (ENNReal.ofReal w₃ • Measure.dirac a₃) :=
    (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(i₁.add_measure i₂).add_measure i₃, ?_⟩
  unfold statics_threePoint
  rw [integral_add_measure (i₁.add_measure i₂) i₃, integral_add_measure i₁ i₂,
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h₁, ENNReal.toReal_ofReal h₂,
    ENNReal.toReal_ofReal h₃, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Set integrals against a three-point distribution with nonnegative weights. -/
theorem statics_threePoint_setIntegral {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂)
    (h₃ : 0 ≤ w₃) {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃ =
      w₁ * s.indicator f a₁ + w₂ * s.indicator f a₂ + w₃ * s.indicator f a₃ := by
  rw [← integral_indicator hs, (statics_threePoint_integral h₁ h₂ h₃ _).2]

/-- The image of a three-point distribution under a measurable map. -/
theorem statics_threePoint_map {w₁ a₁ w₂ a₂ w₃ a₃ : ℝ} {f : ℝ → ℝ} (hf : Measurable f) :
    (statics_threePoint w₁ a₁ w₂ a₂ w₃ a₃).map f =
      statics_threePoint w₁ (f a₁) w₂ (f a₂) w₃ (f a₃) := by
  unfold statics_threePoint
  rw [Measure.map_add _ _ hf, Measure.map_add _ _ hf, Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' hf, Measure.map_dirac' hf, Measure.map_dirac' hf]
  all_goals exact hf.aemeasurable

/-- Pissarides, p. 159 (correction): "a mean-preserving spread increases [`α^e`]" is false in
general, and so is "(6.34) ... influences the equilibrium `θ` only through ... `α^e`". Let
`φ = ½δ_{1/5} + ½δ_{9/10}` (written with the atom at `1/5` split as `5/18 + 2/9`) and let `ψ`
spread the atom at `1/5` to `0` (weight `5/18`) and `9/20` (weight `2/9`). Then `ψ` is a
mean-preserving spread of `φ` (Sargent–Stachurski's `IsMPS`), and at `α_r = 2/5` the conditional
mean falls from `9/10` to `99/130`, while `1 − G(α_r)` rises from `1/2` to `13/18` and the option
value `∫(α − α_r)⁺dG` rises from `1/4` to `47/180` (as `statics_mps` requires). -/
theorem statics_mps_condMean_counterexample :
    statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10) =
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 5 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (9 / 10 : ℝ) ∧
    SargentStachurski.AdditionalApplications.IsMPS
      (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10))
      (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)) ∧
    distribution_condMean (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10))
      (2 / 5) = 9 / 10 ∧
    distribution_condMean (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10))
      (2 / 5) = 99 / 130 ∧
    (99 / 130 : ℝ) < 9 / 10 ∧
    (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)).real (Set.Ioi (2 / 5))
      = 1 / 2 ∧
    (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10)).real (Set.Ioi (2 / 5))
      = 13 / 18 ∧
    jd_Phi (statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10)) (2 / 5) = 1 / 4 ∧
    jd_Phi (statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10)) (2 / 5) =
      47 / 180 := by
  set φ := statics_threePoint (5 / 18) (1 / 5) (2 / 9) (1 / 5) (1 / 2) (9 / 10) with hφ
  set ψ := statics_threePoint (5 / 18) 0 (2 / 9) (9 / 20) (1 / 2) (9 / 10) with hψ
  have w₁ : (0 : ℝ) ≤ 5 / 18 := by norm_num
  have w₂ : (0 : ℝ) ≤ 2 / 9 := by norm_num
  have w₃ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hrealφ : φ.real (Set.Ioi (2 / 5)) = 1 / 2 := by
    rw [← integral_indicator_one measurableSet_Ioi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num [Set.indicator]
  have hrealψ : ψ.real (Set.Ioi (2 / 5)) = 13 / 18 := by
    rw [← integral_indicator_one measurableSet_Ioi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num [Set.indicator]
  -- the coupling: `W` maps `ψ` to `φ`, `Z = id − W`
  set W : ℝ → ℝ := fun s => if s < 3 / 5 then 1 / 5 else s with hW
  have hWm : Measurable W := Measurable.ite measurableSet_Iio measurable_const measurable_id
  set Z : ℝ → ℝ := fun s => s - W s with hZ
  have hZm : Measurable Z := measurable_id.sub hWm
  have hmps : SargentStachurski.AdditionalApplications.IsMPS ψ φ := by
    have hP : IsProbabilityMeasure ψ := by
      constructor
      simp only [hψ, statics_threePoint, Measure.add_apply, Measure.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hm : MeasurableSpace.comap W (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace ℝ) := hWm.comap_le
    refine ⟨ℝ, inferInstance, ψ, hP, W, Z, hWm, hZm, (statics_threePoint_integral w₁ w₂ w₃ W).1,
      (statics_threePoint_integral w₁ w₂ w₃ Z).1, ?_, ?_, ?_⟩
    · rw [hψ, statics_threePoint_map hWm]
      norm_num [hW]
      rfl
    · have : W + Z = fun s => s := by funext s; simp [hZ]
      rw [this, Measure.map_id']
    · refine (ae_eq_condExp_of_forall_setIntegral_eq hm
        (statics_threePoint_integral w₁ w₂ w₃ Z).1 (fun s _ _ => integrableOn_zero)
        (fun s hs _ => ?_) aestronglyMeasurable_const).symm
      obtain ⟨t, ht, rfl⟩ := hs
      rw [integral_zero, statics_threePoint_setIntegral w₁ w₂ w₃ (hWm ht) Z]
      have hW0 : W 0 = 1 / 5 := by norm_num [hW]
      have hW1 : W (9 / 20) = 1 / 5 := by norm_num [hW]
      have hZ2 : Z (9 / 10) = 0 := by norm_num [hZ, hW]
      have hiff : (9 / 20 : ℝ) ∈ W ⁻¹' t ↔ (0 : ℝ) ∈ W ⁻¹' t := by
        simp only [Set.mem_preimage, hW0, hW1]
      simp only [Set.indicator, hZ2]
      split_ifs <;> first | (exfalso; tauto) | norm_num [hZ, hW]
  refine ⟨?_, hmps, ?_, ?_, by norm_num, hrealφ, hrealψ, ?_, ?_⟩
  · rw [hφ, statics_threePoint, ← add_smul, ← ENNReal.ofReal_add w₁ w₂]
    norm_num
  · rw [distribution_condMean, distribution_condAvg, hrealφ,
      statics_threePoint_setIntegral w₁ w₂ w₃ measurableSet_Ioi]
    norm_num [Set.indicator]
  · rw [distribution_condMean, distribution_condAvg, hrealψ,
      statics_threePoint_setIntegral w₁ w₂ w₃ measurableSet_Ioi]
    norm_num [Set.indicator]
  · rw [jd_Phi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num
  · rw [jd_Phi, (statics_threePoint_integral w₁ w₂ w₃ _).2]
    norm_num

/-- Pissarides, p. 159: "Higher `β` shifts the `θ` line in figure 6.1 to the left, unambiguously
reducing market tightness": for `0 < β₁ < β₂ < 1`, the equilibria satisfy `θ₂ < θ₁`. -/
theorem statics_beta {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam c x β₁ β₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β₁) (hβ : β₁ < β₂)
    (hβ1 : β₂ < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β₁ c x θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β₂ c x θ₂ = 0) : θ₂ < θ₁ := by
  have hΦ₁ := equilibrium_Phi_pos hrl (hβ.trans hβ1) hc (hq θ₁ hθ₁) h₁
  have hb : β₁ / (1 - β₁) ≤ β₂ / (1 - β₂) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hRP : equilibrium_RP β₁ c x θ₁ ≤ equilibrium_RP β₂ c x θ₁ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_right hb (mul_pos hc hθ₁).le
    nlinarith
  have hΦ := jd_Phi_antitone hint hRP
  refine (statics_root_le (equilibrium_H_strictAnti hint hrl (hβ0.trans hβ).le hβ1 hc hq hanti)
    hθ₁ hθ₂ h₁ h₂).2 ?_
  unfold equilibrium_H
  have h1 := mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 - β₂)
  have h2 := mul_lt_mul_of_pos_right (by linarith : 1 - β₂ < 1 - β₁) hΦ₁
  linarith

/-- Pissarides, (6.36), p. 159: implicit differentiation of (6.33)–(6.34) with respect to `β`. Let
`θ(s)`, `α(s)` solve `α(s) = x + s/(1 − s)·cθ(s)` and `(1 − s)Φ(α(s)) = (r + λ)c/q(θ(s))` for all
`s`, be differentiable at `t ∈ (0, 1)`, `q` differentiable at `θ(t)` with elasticity
`η = −θq′/q ≥ 0`, and `G` without atom at `α(t)`. Then
`α′ = (r + λ)cθ/(1 − β)² · (η − β)/(βθq(θ)[1 − G(α_r)] + (r + λ)η)`, so `α_r` rises with `β` iff
`β < η` and falls iff `β > η` ("reaches a maximum at the point `β = η(θ)`"), and `θ′ < 0`. -/
theorem eq_6_36 {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam c x q' θ' α' η t : ℝ} (hrl : 0 < r + lam) (ht0 : 0 < t) (ht1 : t < 1)
    (hc : 0 < c) (hθd : HasDerivAt θ θ' t) (hαd : HasDerivAt α α' t)
    (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 ≤ η) (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s)
    (hJC : ∀ s, (1 - s) * jd_Phi μ (α s) = (r + lam) * c / q (θ s)) :
    α' = (r + lam) * c * θ t / (1 - t) ^ 2 *
        ((η - t) / (t * θ t * q (θ t) * (1 - jd_G μ (α t)) + (r + lam) * η)) ∧
      θ' < 0 ∧ (0 < α' ↔ t < η) ∧ (α' < 0 ↔ η < t) := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have h1t' : 0 < 1 - t := by linarith
  -- derivative of `s/(1 − s)`
  have hb : HasDerivAt (fun s => s / (1 - s)) (1 / (1 - t) ^ 2) t := by
    have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h1t
    convert this using 1
    field_simp
    ring
  -- differentiate (6.33)
  have hR : HasDerivAt α (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ') t := by
    have := ((hb.mul_const c).mul hθd).const_add x
    rw [show α = fun s => x + s / (1 - s) * c * θ s from funext hRP]
    convert this using 1
  have e1 : α' = 1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ' := hαd.unique hR
  -- differentiate (6.34) in integral form
  have hL : HasDerivAt (fun s => (1 - s) * jd_Phi μ (α s))
      ((0 - 1) * jd_Phi μ (α t) + (1 - t) * (-(1 - jd_G μ (α t)) * α')) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul
      (Pissarides.JobDestruction.shifts_Phi_hasDerivAt hint hαd hatom)
  have hRt : HasDerivAt (fun s => (r + lam) * c / q (θ s))
      ((r + lam) * c * η / (θ t * q (θ t)) * θ') t :=
    Pissarides.JobDestruction.shifts_cost_hasDerivAt hθd hqd hq.ne' hθ.ne' hη
  have e2 : (0 - 1) * jd_Phi μ (α t) + (1 - t) * (-(1 - jd_G μ (α t)) * α') =
      (r + lam) * c * η / (θ t * q (θ t)) * θ' := by
    rw [show (fun s => (1 - s) * jd_Phi μ (α s)) = fun s => (r + lam) * c / q (θ s) from
      funext hJC] at hL
    exact hL.unique hRt
  have e3 := hJC t
  set A := 1 - jd_G μ (α t) with hA
  set P := jd_Phi μ (α t) with hP
  set Q := θ t * q (θ t) with hQ
  have hQ0 : 0 < Q := mul_pos hθ hq
  have hP0 : 0 < P := by
    have : 0 < (r + lam) * c / q (θ t) := div_pos (mul_pos hrl hc) hq
    rw [← e3] at this
    exact pos_of_mul_pos_right this h1t'.le
  set D := t * Q * A + (r + lam) * η with hD
  have hD0 : 0 < D := by
    have := mul_pos (mul_pos ht0 hQ0) hpos
    have := mul_nonneg hrl.le hη0
    linarith
  have e1' : (1 - t) ^ 2 * α' = c * θ t + t * (1 - t) * c * θ' := by
    rw [e1]; field_simp
  have e2' : -(P * Q) - (1 - t) * A * α' * Q = (r + lam) * c * η * θ' := by
    have h3 : (r + lam) * c * η / Q * θ' * Q = (r + lam) * c * η * θ' := by field_simp
    have := congrArg (· * Q) e2
    linear_combination this + h3
  have e3' : (1 - t) * P * Q = (r + lam) * c * θ t := by
    have := congrArg (· * Q) e3
    rw [this, hQ]
    field_simp
  have key : (1 - t) ^ 2 * α' * D = (r + lam) * c * θ t * (η - t) := by
    rw [hD]
    linear_combination (r + lam) * η * e1' - t * (1 - t) * e2' - t * e3'
  have hα : α' = (r + lam) * c * θ t / (1 - t) ^ 2 * ((η - t) / D) := by
    field_simp
    linear_combination key
  have hα' : α' = (r + lam) * c * θ t / (1 - t) ^ 2 *
      ((η - t) / (t * θ t * q (θ t) * A + (r + lam) * η)) := by
    rw [hα, hD, hQ]; ring_nf
  have hK : 0 < (r + lam) * c * θ t / (1 - t) ^ 2 := by positivity
  have hθ' : θ' < 0 := by
    by_contra hcon
    have hθ'0 : 0 ≤ θ' := not_lt.mp hcon
    have hα0 : 0 < α' := by
      have : 0 < (1 - t) ^ 2 * α' := by
        rw [e1']; have := mul_nonneg (mul_nonneg (mul_nonneg ht0.le h1t'.le) hc.le) hθ'0
        have := mul_pos hc hθ; linarith
      exact pos_of_mul_pos_right this (by positivity)
    have h1 : 0 ≤ (r + lam) * c * η * θ' :=
      mul_nonneg (mul_nonneg (mul_pos hrl hc).le hη0) hθ'0
    have h2 : 0 < (1 - t) * A * α' * Q := by positivity
    have h3 : 0 < P * Q := mul_pos hP0 hQ0
    linarith
  refine ⟨hα', hθ', ?_, ?_⟩
  · rw [hα]
    constructor
    · intro h
      by_contra hc'
      have : (η - t) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hD0.le
      have := mul_nonpos_of_nonneg_of_nonpos hK.le this
      linarith
    · intro h
      exact mul_pos hK (div_pos (by linarith) hD0)
  · rw [hα]
    constructor
    · intro h
      by_contra hc'
      have : 0 ≤ (η - t) / D := div_nonneg (by linarith) hD0.le
      have := mul_nonneg hK.le this
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hK (div_neg_of_neg_of_pos (by linarith) hD0)

/-- Pissarides, p. 160 (correction): "Higher recruitment costs for firms shift the `θ` line to the
left and the `RP` line up, with ambiguous effects on the reservation productivity". Tightness falls,
and the effect on `α_r` is not ambiguous: whenever the job-finding rate `θq(θ)` is strictly
increasing (as for every constant-returns matching function, Chapter 1's
`matching_rates_monotone`), `c₁ < c₂` lowers `α_r` too. (Along `RP`, `α_r − z/p` is proportional to
`cθ`, and `c/q(θ) = cθ/(θq(θ))`; if `α_r` rose, `cθ` would rise and `θq(θ)` fall, so the expected
hiring cost `c/q(θ)` would rise, forcing `∫(α − α_r)⁺dG` up and `α_r` down.) -/
theorem statics_c {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β x c₁ c₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c₁ x θ₁ = 0) (h₂ : equilibrium_H μ q r lam β c₂ x θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c₂ x θ₂ < equilibrium_RP β c₁ x θ₁ := by
  have hc₂ : 0 < c₂ := hc₁.trans hc
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hRP : equilibrium_RP β c₁ x θ₁ ≤ equilibrium_RP β c₂ x θ₁ := by
    unfold equilibrium_RP
    have := mul_le_mul_of_nonneg_right hc.le (mul_pos hb hθ₁).le
    nlinarith
  have hΦ := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hRP) (by linarith : (0 : ℝ) ≤ 1 - β)
  have hcost : (r + lam) * c₁ / q θ₁ < (r + lam) * c₂ / q θ₁ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hc hrl) (hq θ₁ hθ₁)
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint hrl hβ0.le hβ1 hc₂ hq hanti) hθ₁ hθ₂
      h₁ h₂).2 ?_
    unfold equilibrium_H
    linarith
  refine ⟨hθ, ?_⟩
  by_contra hcon
  have hle : equilibrium_RP β c₁ x θ₁ ≤ equilibrium_RP β c₂ x θ₂ := not_lt.mp hcon
  have hcθ : c₁ * θ₁ ≤ c₂ * θ₂ := by
    unfold equilibrium_RP at hle
    have : β / (1 - β) * (c₁ * θ₁) ≤ β / (1 - β) * (c₂ * θ₂) := by nlinarith
    exact le_of_mul_le_mul_left this hb
  have e₁ : (1 - β) * jd_Phi μ (equilibrium_RP β c₁ x θ₁) = (r + lam) * c₁ / q θ₁ := by
    unfold equilibrium_H at h₁; linarith
  have e₂ : (1 - β) * jd_Phi μ (equilibrium_RP β c₂ x θ₂) = (r + lam) * c₂ / q θ₂ := by
    unfold equilibrium_H at h₂; linarith
  have hΦ' := mul_le_mul_of_nonneg_left (jd_Phi_antitone hint hle) (by linarith : (0 : ℝ) ≤ 1 - β)
  -- `c₁/q(θ₁) < c₂/q(θ₂)`
  have hf12 : θ₂ * q θ₂ < θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  have hf2 : 0 < θ₂ * q θ₂ := mul_pos hθ₂ (hq θ₂ hθ₂)
  have hlt : c₁ / q θ₁ < c₂ / q θ₂ := by
    have ea : c₁ / q θ₁ = c₁ * θ₁ / (θ₁ * q θ₁) := by
      field_simp [(hq θ₁ hθ₁).ne', hθ₁.ne']
    have eb : c₂ / q θ₂ = c₂ * θ₂ / (θ₂ * q θ₂) := by
      field_simp [(hq θ₂ hθ₂).ne', hθ₂.ne']
    rw [ea, eb]
    calc c₁ * θ₁ / (θ₁ * q θ₁) < c₁ * θ₁ / (θ₂ * q θ₂) :=
          div_lt_div_of_pos_left (mul_pos hc₁ hθ₁) hf2 hf12
      _ ≤ c₂ * θ₂ / (θ₂ * q θ₂) := div_le_div_of_nonneg_right hcθ hf2.le
  have : (r + lam) * c₁ / q θ₁ < (r + lam) * c₂ / q θ₂ := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_left hlt hrl
  linarith

/-- Pissarides, p. 160: "Higher interest rate or job destruction rate shifts only the `θ` line to
the left, giving rise to a fall in both `θ` and the reservation productivity": if
`r₁ + λ₁ < r₂ + λ₂`, the equilibria satisfy `θ₂ < θ₁` and `α_r` falls. -/
theorem statics_rl {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {β c x r₁ r₂ lam₁ lam₂ θ₁ θ₂ : ℝ} (hrl : 0 < r₁ + lam₁)
    (hlt : r₁ + lam₁ < r₂ + lam₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r₁ lam₁ β c x θ₁ = 0)
    (h₂ : equilibrium_H μ q r₂ lam₂ β c x θ₂ = 0) :
    θ₂ < θ₁ ∧ equilibrium_RP β c x θ₂ < equilibrium_RP β c x θ₁ := by
  have hb : 0 < β / (1 - β) := div_pos hβ0 (by linarith)
  have hθ : θ₂ < θ₁ := by
    refine (statics_root_le (equilibrium_H_strictAnti hint (hrl.trans hlt) hβ0.le hβ1 hc hq
      hanti) hθ₁ hθ₂ h₁ h₂).2 ?_
    unfold equilibrium_H
    have : (r₁ + lam₁) * c / q θ₁ < (r₂ + lam₂) * c / q θ₁ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hc) (hq θ₁ hθ₁)
    linarith
  refine ⟨hθ, ?_⟩
  unfold equilibrium_RP
  have := mul_lt_mul_of_pos_left hθ (mul_pos hb hc)
  nlinarith

end Pissarides.StochasticMatchings

/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/

/-!
# §6.6: unemployment and vacancies with stochastic job matchings

Pissarides, *Equilibrium Unemployment Theory* (2nd ed.), §6.6, pp. 160–163, (6.37)–(6.38) and
Figure 6.3. The job-finding rate is `q^w = θq(θ)[1 − G(α_r)]` and unemployment
`u = λ/(λ + q^w)` (6.32); vacancies are `v = θu`.

* `eq_6_37`: along the `RP` line, `∂q^w/∂θ = q(θ)(1 − η)[1 − G(α_r)] − θq(θ)g(α_r)βc/(1 − β)`.
* `unemp_6_37_ambiguous`: the sign is ambiguous: positive for `G = δ_1`, negative for the uniform
  distribution (both with `q(θ) = 1/(1 + θ)`).
* `unemp_z`, `unemp_p`: higher `z/p` lowers the job-finding rate and raises unemployment
  ("Unemployment unambiguously increases"); higher `p` (with `z > 0`) lowers unemployment.
* `unemp_v_ambiguous`: the effect of `z/p` on vacancies is ambiguous: two explicit economies in
  which a higher `z/p` lowers `v` (`G = δ_1`) and raises it (`G = ½δ_{2/5} + ½δ_1`).
* Wages: `unemp_wage_z` (correction, p. 162): higher `z` raises every wage `w_j` and the mean wage
  `w^e`, so the effect is not ambiguous; `unemp_wage_p` (p. 163): higher `p` raises every `w_j`;
  `unemp_meanwage_p_counterexample` (correction): the mean wage can fall when `p` rises (the
  composition effect through `α^e`).
* `eq_6_38`, `unemp_beta_u`: along a differentiable solution path in `β`,
  `∂q^w/∂β = (∂q^w/∂θ)(∂θ/∂β) − θq(θ)g(α_r)cθ/(1 − β)²`; if `∂q^w/∂θ > 0` (the downward-sloping
  Beveridge curve) then `∂q^w/∂β < 0` and `∂u/∂β > 0`.

Not formalised: the claims that rest on the empirical assumption that the Beveridge curve slopes
down and is "steeper than the curve without stochastic job matchings" (p. 162), and "It is,
however, likely that the direct effect through the wage bargain dominates" (p. 163), which is
not a precise claim (and is superseded by `unemp_wage_z`).
-/

namespace Pissarides.StochasticMatchings

open MeasureTheory Miao.SearchAndMatching Filter Topology

/-- Pissarides, (6.37), p. 160: "Substituting `α_r` from (6.33) into `G(α_r)` and differentiating
with respect to `θ`": if `q` is differentiable at `θ₀` with `η = −θ₀q′/q(θ₀)` and `G′ = g` at
`RP(θ₀)`, then `θ ↦ θq(θ)[1 − G(RP(θ))]` has derivative
`q(θ₀)(1 − η)[1 − G(RP(θ₀))] − θ₀q(θ₀)g·βc/(1 − β)`. -/
theorem eq_6_37 {μ : Measure ℝ} {q : ℝ → ℝ} {β c x θ₀ q' η g : ℝ} (hqd : HasDerivAt q q' θ₀)
    (hq : q θ₀ ≠ 0) (hη : η = -θ₀ * q' / q θ₀)
    (hg : HasDerivAt (jd_G μ) g (equilibrium_RP β c x θ₀)) :
    HasDerivAt (fun θ => θ * q θ * (1 - jd_G μ (equilibrium_RP β c x θ)))
      (q θ₀ * (1 - η) * (1 - jd_G μ (equilibrium_RP β c x θ₀)) -
        θ₀ * q θ₀ * g * (β * c / (1 - β))) θ₀ := by
  have hRP : HasDerivAt (fun θ => equilibrium_RP β c x θ) (β / (1 - β) * c) θ₀ := by
    unfold equilibrium_RP
    simpa using ((hasDerivAt_id' θ₀).const_mul (β / (1 - β) * c)).const_add x
  have hG : HasDerivAt (fun θ => 1 - jd_G μ (equilibrium_RP β c x θ))
      (-(g * (β / (1 - β) * c))) θ₀ := (hg.comp θ₀ hRP).const_sub 1
  have hf : HasDerivAt (fun θ => θ * q θ) (1 * q θ₀ + θ₀ * q') θ₀ := (hasDerivAt_id' θ₀).mul hqd
  convert hf.mul hG using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, p. 160: "It is apparent from (6.37) that the slope of the Beveridge curve now has
ambiguous sign". With `q(θ) = 1/(1 + θ)` (so `η = 1/2` at `θ = 1`) and `β = 1/2`: for `G = δ_1`,
`c = 1/10`, `z/p = 0` the slope at `θ = 1` is `1/4 > 0`; for the uniform `G` on `[0, 1]`,
`c = 2/5`, `z/p = 1/4` it is `−9/80 < 0`. -/
theorem unemp_6_37_ambiguous :
    HasDerivAt (fun θ => θ * (1 + θ)⁻¹ *
        (1 - jd_G (Measure.dirac (1 : ℝ)) (equilibrium_RP (1 / 2) (1 / 10) 0 θ))) (1 / 4) 1 ∧
      HasDerivAt (fun θ => θ * (1 + θ)⁻¹ *
        (1 - jd_G distribution_uniform (equilibrium_RP (1 / 2) (2 / 5) (1 / 4) θ)))
        (-9 / 80) 1 := by
  have hqd : HasDerivAt (fun θ : ℝ => (1 + θ)⁻¹) (-(1 : ℝ) / (1 + 1) ^ 2) 1 := by
    have := (hasDerivAt_inv (by norm_num : (1 + 1 : ℝ) ≠ 0)).comp 1
      ((hasDerivAt_id' (1 : ℝ)).const_add 1)
    convert this using 1
    · rfl
    · norm_num
  refine ⟨?_, ?_⟩
  · have hRP : equilibrium_RP (1 / 2) (1 / 10) 0 1 = 1 / 10 := by
      unfold equilibrium_RP; norm_num
    have hg : HasDerivAt (jd_G (Measure.dirac (1 : ℝ))) 0
        (equilibrium_RP (1 / 2) (1 / 10) 0 1) := by
      rw [hRP]
      refine (hasDerivAt_const (1 / 10 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (by norm_num : (1 / 10 : ℝ) < 1)] with a ha
      exact Pissarides.JobDestruction.distribution_dirac_G ha
    have h := eq_6_37 (η := 1 / 2) hqd (by norm_num) (by norm_num) hg
    rw [hRP, Pissarides.JobDestruction.distribution_dirac_G (by norm_num)] at h
    convert h using 1
    norm_num
  · have hRP : equilibrium_RP (1 / 2) (2 / 5) (1 / 4) 1 = 13 / 20 := by
      unfold equilibrium_RP; norm_num
    obtain ⟨hg, -⟩ := distribution_uniform_hasDerivAt (a := 13 / 20) (by norm_num) (by norm_num)
    rw [← hRP] at hg
    have h := eq_6_37 (η := 1 / 2) hqd (by norm_num) (by norm_num) hg
    rw [hRP, distribution_uniform_G (by norm_num) (by norm_num)] at h
    convert h using 1
    norm_num

/-- Pissarides, p. 162: "Higher unemployment income `z` ... shifts the Beveridge curve out ...
Unemployment unambiguously increases": if `θq(θ)` is strictly increasing, the equilibria at
`x₁ < x₂` (`x = z/p`) have job-finding rates `q^w₂ < q^w₁` and unemployment `u₁ < u₂`. -/
theorem unemp_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c x₁ x₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam) (hβ0 : 0 < β)
    (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0)) (hx : x₁ < x₂) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (h₁ : equilibrium_H μ q r lam β c x₁ θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c x₂ θ₂ = 0) :
    θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) <
        θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) ∧
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁))) <
        lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))) := by
  obtain ⟨hθ, hα, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂
  have hs₂ := ((equilibrium_iff_H hint hrl hβ1 hc (hq θ₂ hθ₂)).mpr h₂).1
  have hG := jd_G_mono μ hα.le
  have hf12 : θ₂ * q θ₂ < θ₁ * q θ₁ := hf hθ₂ hθ₁ hθ
  have hqw : θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) <
      θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) := by
    calc θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂))
        < θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₂ θ₂)) :=
          mul_lt_mul_of_pos_right hf12 hs₂
      _ ≤ θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c x₁ θ₁)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_pos hθ₁ (hq θ₁ hθ₁)).le
  refine ⟨hqw, div_lt_div_of_pos_left hlam ?_ (by linarith)⟩
  have := mul_pos (mul_pos hθ₂ (hq θ₂ hθ₂)) hs₂
  linarith

/-- Pissarides, p. 163: "Higher general productivity `p` ... shifts the Beveridge curve toward the
origin, reducing unemployment": with `z > 0` and `θq(θ)` strictly increasing, `p₁ < p₂` lowers
unemployment. -/
theorem unemp_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ)
    (hanti : StrictAntiOn q (Set.Ioi 0)) (hf : StrictMonoOn (fun θ => θ * q θ) (Set.Ioi 0))
    (hz : 0 < z) (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) :
    lam / (lam + θ₂ * q θ₂ * (1 - jd_G μ (equilibrium_RP β c (z / p₂) θ₂))) <
      lam / (lam + θ₁ * q θ₁ * (1 - jd_G μ (equilibrium_RP β c (z / p₁) θ₁))) :=
  (unemp_z hint hrl hlam hβ0 hβ1 hc hq hanti hf (div_lt_div_of_pos_left hz hp₁ hp) hθ₂ hθ₁ h₂
    h₁).2

/-- Pissarides, pp. 162–163: "the effect on vacancies is in general ambiguous" (for `z`, and "as
with changes in unemployment income" for `p`). Two economies with `β = 1/2`, `r = λ = 1/4`,
`c = 1/10`, `q(θ) = 1/(1 + θ)`, comparing `x = z/p`:
(i) `G = δ_1`: at `x = 0` the equilibrium is `θ = 9/2`, `α_r = 9/20`, `u = 11/47`, `v = 99/94`; at
`x = 1/10` it is `θ = 4`, `α_r = 1/2`, `u = 5/21`, `v = 20/21`: vacancies fall.
(ii) `G = ½δ_{2/5} + ½δ_1`: at `x = 9/50`, `θ = 21/10`, `α_r = 39/100`, `u = 31/115`,
`v = 651/1150`; at `x = 23/100`, `θ = 19/10`, `α_r = 21/50`, `u = 29/67`, `v = 551/670`: vacancies
rise. In both, unemployment rises. -/
theorem unemp_v_ambiguous :
    (equilibrium_H (Measure.dirac 1) (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) 0
        (9 / 2) = 0 ∧ equilibrium_RP (1 / 2) (1 / 10) 0 (9 / 2) = 9 / 20 ∧
      equilibrium_H (Measure.dirac 1) (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10)
        (1 / 10) 4 = 0 ∧ equilibrium_RP (1 / 2) (1 / 10) (1 / 10) 4 = 1 / 2 ∧
      (1 / 4 : ℝ) / (1 / 4 + 9 / 2 * (1 + 9 / 2)⁻¹ *
        (1 - jd_G (Measure.dirac 1) (9 / 20))) = 11 / 47 ∧
      (1 / 4 : ℝ) / (1 / 4 + 4 * (1 + 4)⁻¹ * (1 - jd_G (Measure.dirac 1) (1 / 2))) = 5 / 21 ∧
      (4 : ℝ) * (5 / 21) < 9 / 2 * (11 / 47)) ∧
    (equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 0 ∧
      equilibrium_RP (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 39 / 100 ∧
      equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 0 ∧
      equilibrium_RP (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 21 / 50 ∧
      (1 / 4 : ℝ) / (1 / 4 + 21 / 10 * (1 + 21 / 10)⁻¹ *
        (1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2)) (39 / 100)))
          = 31 / 115 ∧
      (1 / 4 : ℝ) / (1 / 4 + 19 / 10 * (1 + 19 / 10)⁻¹ *
        (1 - jd_G (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2)) (21 / 50)))
          = 29 / 67 ∧
      (21 : ℝ) / 10 * (31 / 115) < 19 / 10 * (29 / 67)) := by
  have hd₁ := Pissarides.JobDestruction.distribution_dirac_G (R := 9 / 20) (by norm_num)
  have hd₂ := Pissarides.JobDestruction.distribution_dirac_G (R := 1 / 2) (by norm_num)
  have hP₁ := Pissarides.JobDestruction.distribution_dirac_Phi (9 / 20)
  have hP₂ := Pissarides.JobDestruction.distribution_dirac_Phi (1 / 2)
  obtain ⟨hG₃, hΦ₃, -⟩ := distribution_twoPoint_below (a := 2 / 5) (w := 1 / 2) (R := 39 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hG₄, hΦ₄, -⟩ := distribution_twoPoint_above (a := 2 / 5) (w := 1 / 2) (R := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r₁ : equilibrium_RP (1 / 2) (1 / 10) 0 (9 / 2) = 9 / 20 := by
    unfold equilibrium_RP; norm_num
  have r₂ : equilibrium_RP (1 / 2) (1 / 10) (1 / 10) 4 = 1 / 2 := by
    unfold equilibrium_RP; norm_num
  have r₃ : equilibrium_RP (1 / 2) (1 / 10) (9 / 50) (21 / 10) = 39 / 100 := by
    unfold equilibrium_RP; norm_num
  have r₄ : equilibrium_RP (1 / 2) (1 / 10) (23 / 100) (19 / 10) = 21 / 50 := by
    unfold equilibrium_RP; norm_num
  refine ⟨⟨?_, r₁, ?_, r₂, ?_, ?_, by norm_num⟩, ⟨?_, r₃, ?_, r₄, ?_, ?_, by norm_num⟩⟩
  · unfold equilibrium_H; rw [r₁, hP₁]; norm_num
  · unfold equilibrium_H; rw [r₂, hP₂]; norm_num
  · rw [hd₁]; norm_num
  · rw [hd₂]; norm_num
  · unfold equilibrium_H; rw [r₃, hΦ₃]; norm_num
  · unfold equilibrium_H; rw [r₄, hΦ₄]; norm_num
  · rw [hG₃]; norm_num
  · rw [hG₄]; norm_num

/-- Pissarides, p. 162 (correction to "The effect on wages is ambiguous because of three opposing
influences ... It is, however, likely that the direct effect through the wage bargain
dominates"): the direct effect always dominates. At fixed `p > 0`, if `θᵢ` are the equilibria at
`z₁ < z₂`, then every wage `w(α) = (1 − β)z + βp(α + cθ)` (6.28) rises, because
`w(α) = (1 − β)pα_r + βpα` and `α_r` rises (`statics_x`); and the mean wage (6.31)
`w^e = (1 − β)z + βp(α^e + cθ)` rises too, because `α^e` is nondecreasing in `α_r`. -/
theorem unemp_wage_z {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c p z₁ z₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hp : 0 < p) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0))
    (hz : z₁ < z₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z₁ / p) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z₂ / p) θ₂ = 0) :
    (∀ a, (1 - β) * z₁ + β * p * (a + c * θ₁) < (1 - β) * z₂ + β * p * (a + c * θ₂)) ∧
      (1 - β) * z₁ + β * p * (distribution_condMean μ (equilibrium_RP β c (z₁ / p) θ₁) + c * θ₁) <
        (1 - β) * z₂ + β * p * (distribution_condMean μ (equilibrium_RP β c (z₂ / p) θ₂) +
          c * θ₂) := by
  have hx : z₁ / p < z₂ / p := div_lt_div_of_pos_right hz hp
  obtain ⟨-, hα, -⟩ := statics_x hint hrl hβ0 hβ1 hc hq hanti hx hθ₁ hθ₂ h₁ h₂
  have d₁ : ∀ a, (1 - β) * z₁ + β * p * (a + c * θ₁) =
      (1 - β) * p * equilibrium_RP β c (z₁ / p) θ₁ + β * p * a := fun a =>
    wages_decomp hp hβ1 rfl
  have d₂ : ∀ a, (1 - β) * z₂ + β * p * (a + c * θ₂) =
      (1 - β) * p * equilibrium_RP β c (z₂ / p) θ₂ + β * p * a := fun a =>
    wages_decomp hp hβ1 rfl
  have hk : 0 < (1 - β) * p := mul_pos (by linarith) hp
  have hlt := mul_lt_mul_of_pos_left hα hk
  refine ⟨fun a => by rw [d₁, d₂]; linarith, ?_⟩
  rw [d₁, d₂]
  have hs₂ := ((equilibrium_iff_H hint hrl hβ1 hc (hq θ₂ hθ₂)).mpr h₂).1
  rw [jd_one_sub_G] at hs₂
  have hm := distribution_condMean_mono hint hα.le hs₂
  have := mul_le_mul_of_nonneg_left hm (mul_pos hβ0 hp).le
  linarith

/-- Pissarides, p. 163: "Wages now are unambiguously higher, since both the direct effect through
`p` and the indirect effect through tightness are positive": with `z > 0`, if `θᵢ` are the
equilibria at `p₁ < p₂`, then every wage `w(α) = (1 − β)z + βp(α + cθ)` with `α ≥ 0` rises. -/
theorem unemp_wage_p {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q : ℝ → ℝ} {r lam β c z p₁ p₂ θ₁ θ₂ : ℝ} (hrl : 0 < r + lam) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) (hq : ∀ θ > 0, 0 < q θ) (hanti : StrictAntiOn q (Set.Ioi 0)) (hz : 0 < z)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h₁ : equilibrium_H μ q r lam β c (z / p₁) θ₁ = 0)
    (h₂ : equilibrium_H μ q r lam β c (z / p₂) θ₂ = 0) {a : ℝ} (ha : 0 ≤ a) :
    (1 - β) * z + β * p₁ * (a + c * θ₁) < (1 - β) * z + β * p₂ * (a + c * θ₂) := by
  obtain ⟨hθ, -⟩ := statics_p hint hrl hβ0 hβ1 hc hq hanti hz hp₁ hp hθ₁ hθ₂ h₁ h₂
  have h1 : a + c * θ₁ < a + c * θ₂ := by nlinarith
  have h2 : 0 < a + c * θ₁ := by have := mul_pos hc hθ₁; linarith
  have h3 : p₁ * (a + c * θ₁) < p₂ * (a + c * θ₂) := by nlinarith
  nlinarith

/-- Pissarides, p. 163 (correction): "Wages now are unambiguously higher" holds for each wage
(`unemp_wage_p`) but not for the mean wage `w^e = (1 − β)z + βp(α^e + cθ)` (6.31), which also
carries the composition effect through `α^e`. With `G = ½δ_{2/5} + ½δ_1`, `β = 1/2`,
`r = λ = 1/4`, `c = 1/10`, `q(θ) = 1/(1 + θ)` and `z = 23/100`: at `p = 1` the equilibrium is
`θ = 19/10`, `α_r = 21/50`, `α^e = 1` and `w^e = 71/100`; at `p = 23/18` it is `θ = 21/10`,
`α_r = 39/100`, `α^e = 7/10` and `w^e = 2507/3600 < 71/100`. -/
theorem unemp_meanwage_p_counterexample :
    equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10) = 0 ∧
      equilibrium_H (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
        (fun θ => (1 + θ)⁻¹) (1 / 4) (1 / 4) (1 / 2) (1 / 10) ((23 / 100) / (23 / 18))
          (21 / 10) = 0 ∧
      (1 - 1 / 2) * (23 / 100) + 1 / 2 * 1 *
          (distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
            (equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10)) + 1 / 10 * (19 / 10)) =
        71 / 100 ∧
      (1 - 1 / 2) * (23 / 100) + 1 / 2 * (23 / 18) *
          (distribution_condMean (Pissarides.JobDestruction.distribution_twoPoint (2 / 5) (1 / 2))
            (equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / (23 / 18)) (21 / 10)) +
              1 / 10 * (21 / 10)) = 2507 / 3600 ∧
      (2507 / 3600 : ℝ) < 71 / 100 := by
  obtain ⟨-, hΦ₃, hm₃⟩ := distribution_twoPoint_below (a := 2 / 5) (w := 1 / 2) (R := 39 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, hΦ₄, hm₄⟩ := distribution_twoPoint_above (a := 2 / 5) (w := 1 / 2) (R := 21 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r₃ : equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / (23 / 18)) (21 / 10) = 39 / 100 := by
    unfold equilibrium_RP; norm_num
  have r₄ : equilibrium_RP (1 / 2) (1 / 10) ((23 / 100) / 1) (19 / 10) = 21 / 50 := by
    unfold equilibrium_RP; norm_num
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · unfold equilibrium_H; rw [r₄, hΦ₄]; norm_num
  · unfold equilibrium_H; rw [r₃, hΦ₃]; norm_num
  · rw [r₄, hm₄]; norm_num
  · rw [r₃, hm₃]; norm_num

/-- Pissarides, (6.38), p. 163: "Substitution of `α_r` from (6.33) into (6.4) and differentiation
with respect to `β`": along a solution path `θ(s)`, `α(s) = x + s/(1 − s)·cθ(s)` differentiable at
`t < 1`, with `q` differentiable at `θ(t)` (elasticity `η`) and `G′ = g` at `α(t)`, the
job-finding rate `q^w(s) = θ(s)q(θ(s))[1 − G(α(s))]` has derivative
`(∂q^w/∂θ)θ′ − θq(θ)g·cθ/(1 − β)²`, where
`∂q^w/∂θ = q(θ)(1 − η)[1 − G(α_r)] − θq(θ)g·βc/(1 − β)` is (6.37). -/
theorem eq_6_38 {μ : Measure ℝ} {q θ α : ℝ → ℝ} {c x q' θ' η g t : ℝ} (ht1 : t < 1)
    (hθd : HasDerivAt θ θ' t) (hqd : HasDerivAt q q' (θ t)) (hq : q (θ t) ≠ 0)
    (hη : η = -(θ t) * q' / q (θ t)) (hg : HasDerivAt (jd_G μ) g (α t))
    (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s) :
    HasDerivAt (fun s => θ s * q (θ s) * (1 - jd_G μ (α s)))
      ((q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))) * θ' -
        θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2)) t := by
  have h1t : (1 - t) ≠ 0 := by linarith
  have hb : HasDerivAt (fun s => s / (1 - s)) (1 / (1 - t) ^ 2) t := by
    have := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h1t
    convert this using 1
    field_simp
    ring
  have hαd : HasDerivAt α (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ') t := by
    have := ((hb.mul_const c).mul hθd).const_add x
    rw [show α = fun s => x + s / (1 - s) * c * θ s from funext hRP]
    convert this using 1
  have hG : HasDerivAt (fun s => 1 - jd_G μ (α s))
      (-(g * (1 / (1 - t) ^ 2 * c * θ t + t / (1 - t) * c * θ'))) t :=
    (hg.comp t hαd).const_sub 1
  have hf : HasDerivAt (fun s => θ s * q (θ s)) (θ' * q (θ t) + θ t * (q' * θ')) t :=
    hθd.mul (hqd.comp t hθd)
  convert hf.mul hG using 1
  rw [hη]
  field_simp
  ring

/-- Pissarides, p. 163: "Now the partial with respect to `θ` has been assumed to be positive in
(6.37) ... The effect of `β` on `θ` is always negative, so the first term on the right-hand side
of (6.38) is negative. The second term is also negative, implying that the probability of
leaving unemployment is always lower at higher labor share. Unemployment is therefore always
higher." Under the hypotheses of `eq_6_36` (so `θ′ < 0`), with `G′ = g ≥ 0` at `α_r` and
`∂q^w/∂θ > 0` (6.37), the job-finding rate falls and `u = λ/(λ + q^w)` rises with `β`. -/
theorem unemp_beta_u {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun s => s) μ)
    {q θ α : ℝ → ℝ} {r lam c x q' θ' α' η g t : ℝ} (hrl : 0 < r + lam) (hlam : 0 < lam)
    (ht0 : 0 < t) (ht1 : t < 1) (hc : 0 < c) (hθd : HasDerivAt θ θ' t)
    (hαd : HasDerivAt α α' t) (hqd : HasDerivAt q q' (θ t)) (hθ : 0 < θ t) (hq : 0 < q (θ t))
    (hatom : μ {α t} = 0) (hpos : 0 < 1 - jd_G μ (α t)) (hη : η = -(θ t) * q' / q (θ t))
    (hη0 : 0 ≤ η) (hg : HasDerivAt (jd_G μ) g (α t)) (hg0 : 0 ≤ g)
    (hRP : ∀ s, α s = x + s / (1 - s) * c * θ s)
    (hJC : ∀ s, (1 - s) * jd_Phi μ (α s) = (r + lam) * c / q (θ s))
    (hslope : 0 < q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))) :
    ∃ dqw dlam, dqw < 0 ∧ 0 < dlam ∧
      HasDerivAt (fun s => θ s * q (θ s) * (1 - jd_G μ (α s))) dqw t ∧
      HasDerivAt (fun s => lam / (lam + θ s * q (θ s) * (1 - jd_G μ (α s)))) dlam t := by
  obtain ⟨-, hθ', -, -⟩ := eq_6_36 hint hrl ht0 ht1 hc hθd hαd hqd hθ hq hatom hpos hη hη0 hRP hJC
  have h38 := eq_6_38 ht1 hθd hqd hq.ne' hη hg hRP
  set S := q (θ t) * (1 - η) * (1 - jd_G μ (α t)) - θ t * q (θ t) * g * (t * c / (1 - t))
  set dqw := S * θ' - θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2) with hdqw
  have h1t : 0 < 1 - t := by linarith
  have hneg : dqw < 0 := by
    have h1 : S * θ' < 0 := mul_neg_of_pos_of_neg hslope hθ'
    have h2 : 0 ≤ θ t * q (θ t) * g * (c * θ t / (1 - t) ^ 2) := by positivity
    linarith
  set qw := θ t * q (θ t) * (1 - jd_G μ (α t)) with hqw
  have hqw0 : 0 < qw := by positivity
  have hden : lam + qw ≠ 0 := by linarith
  have hu := (hasDerivAt_const t lam).div ((hasDerivAt_const t lam).add h38) hden
  refine ⟨dqw, (0 * (lam + qw) - lam * (0 + dqw)) / (lam + qw) ^ 2, hneg, ?_, h38, hu⟩
  have : 0 < -(lam * dqw) := by nlinarith
  apply div_pos _ (by positivity)
  linarith

end Pissarides.StochasticMatchings

set_option linter.style.longLine false
#print axioms Pissarides.StochasticMatchings.distribution_condAvg
#print axioms Pissarides.StochasticMatchings.distribution_condMean
#print axioms Pissarides.StochasticMatchings.distribution_setIntegral_id
#print axioms Pissarides.StochasticMatchings.distribution_condMean_spec
#print axioms Pissarides.StochasticMatchings.distribution_condMean_ge
#print axioms Pissarides.StochasticMatchings.distribution_condMean_mono
#print axioms Pissarides.StochasticMatchings.distribution_condAvg_affine
#print axioms Pissarides.StochasticMatchings.distribution_condAvg_linear
#print axioms Pissarides.StochasticMatchings.distribution_shift_Phi
#print axioms Pissarides.StochasticMatchings.distribution_shift_Phi_ge
#print axioms Pissarides.StochasticMatchings.distribution_mps_Phi
#print axioms Pissarides.StochasticMatchings.distribution_twoPoint_below
#print axioms Pissarides.StochasticMatchings.distribution_twoPoint_above
#print axioms Pissarides.StochasticMatchings.distribution_uniform
#print axioms Pissarides.StochasticMatchings.distribution_uniform_facts
#print axioms Pissarides.StochasticMatchings.distribution_uniform_G
#print axioms Pissarides.StochasticMatchings.distribution_uniform_hasDerivAt
#print axioms Pissarides.StochasticMatchings.eq_6_2
#print axioms Pissarides.StochasticMatchings.eq_6_3
#print axioms Pissarides.StochasticMatchings.eq_6_4
#print axioms Pissarides.StochasticMatchings.matching_qw_eq
#print axioms Pissarides.StochasticMatchings.eq_6_5
#print axioms Pissarides.StochasticMatchings.matching_unemployment_ode
#print axioms Pissarides.StochasticMatchings.matching_u_mono
#print axioms Pissarides.StochasticMatchings.matching_beveridge_shift
#print axioms Pissarides.StochasticMatchings.eq_6_13
#print axioms Pissarides.StochasticMatchings.reswage_W_strictMono
#print axioms Pissarides.StochasticMatchings.eq_6_9_10_14
#print axioms Pissarides.StochasticMatchings.reswage_condExp_6_13
#print axioms Pissarides.StochasticMatchings.eq_6_15
#print axioms Pissarides.StochasticMatchings.eq_6_16
#print axioms Pissarides.StochasticMatchings.reswage_exists_unique
#print axioms Pissarides.StochasticMatchings.reswage_compare
#print axioms Pissarides.StochasticMatchings.reswage_statics_z
#print axioms Pissarides.StochasticMatchings.reswage_statics_theta
#print axioms Pissarides.StochasticMatchings.reswage_statics_rl
#print axioms Pissarides.StochasticMatchings.reswage_statics_mean
#print axioms Pissarides.StochasticMatchings.reswage_statics_mps
#print axioms Pissarides.StochasticMatchings.eq_6_19
#print axioms Pissarides.StochasticMatchings.eq_6_17_18
#print axioms Pissarides.StochasticMatchings.eq_6_20_22
#print axioms Pissarides.StochasticMatchings.eq_6_21
#print axioms Pissarides.StochasticMatchings.eq_6_23
#print axioms Pissarides.StochasticMatchings.eq_6_24
#print axioms Pissarides.StochasticMatchings.eq_6_25
#print axioms Pissarides.StochasticMatchings.eq_6_26_27
#print axioms Pissarides.StochasticMatchings.wages_agree
#print axioms Pissarides.StochasticMatchings.wages_rU
#print axioms Pissarides.StochasticMatchings.eq_6_28
#print axioms Pissarides.StochasticMatchings.wages_J_strictMono
#print axioms Pissarides.StochasticMatchings.eq_6_29
#print axioms Pissarides.StochasticMatchings.eq_6_30
#print axioms Pissarides.StochasticMatchings.wages_reservation_consistent
#print axioms Pissarides.StochasticMatchings.wages_option_value
#print axioms Pissarides.StochasticMatchings.wages_beta_half
#print axioms Pissarides.StochasticMatchings.wages_partial_statics
#print axioms Pissarides.StochasticMatchings.eq_6_31
#print axioms Pissarides.StochasticMatchings.wages_decomp
#print axioms Pissarides.StochasticMatchings.equilibrium_RP
#print axioms Pissarides.StochasticMatchings.equilibrium_JC
#print axioms Pissarides.StochasticMatchings.equilibrium_H
#print axioms Pissarides.StochasticMatchings.eq_6_32
#print axioms Pissarides.StochasticMatchings.eq_6_34
#print axioms Pissarides.StochasticMatchings.equilibrium_JC_mul
#print axioms Pissarides.StochasticMatchings.equilibrium_integral_form
#print axioms Pissarides.StochasticMatchings.equilibrium_H_strictAnti
#print axioms Pissarides.StochasticMatchings.equilibrium_iff_H
#print axioms Pissarides.StochasticMatchings.equilibrium_Phi_pos
#print axioms Pissarides.StochasticMatchings.equilibrium_exists_unique
#print axioms Pissarides.StochasticMatchings.equilibrium_K_hasDerivAt
#print axioms Pissarides.StochasticMatchings.equilibrium_JC_hasDerivAt
#print axioms Pissarides.StochasticMatchings.equilibrium_envelope
#print axioms Pissarides.StochasticMatchings.equilibrium_locus_slope
#print axioms Pissarides.StochasticMatchings.equilibrium_not_vertical
#print axioms Pissarides.StochasticMatchings.statics_root_le
#print axioms Pissarides.StochasticMatchings.statics_x
#print axioms Pissarides.StochasticMatchings.statics_p
#print axioms Pissarides.StochasticMatchings.statics_z_proportional
#print axioms Pissarides.StochasticMatchings.eq_6_35
#print axioms Pissarides.StochasticMatchings.statics_Phi_le
#print axioms Pissarides.StochasticMatchings.statics_shift
#print axioms Pissarides.StochasticMatchings.statics_mps
#print axioms Pissarides.StochasticMatchings.statics_threePoint
#print axioms Pissarides.StochasticMatchings.statics_threePoint_integral
#print axioms Pissarides.StochasticMatchings.statics_threePoint_setIntegral
#print axioms Pissarides.StochasticMatchings.statics_threePoint_map
#print axioms Pissarides.StochasticMatchings.statics_mps_condMean_counterexample
#print axioms Pissarides.StochasticMatchings.statics_beta
#print axioms Pissarides.StochasticMatchings.eq_6_36
#print axioms Pissarides.StochasticMatchings.statics_c
#print axioms Pissarides.StochasticMatchings.statics_rl
#print axioms Pissarides.StochasticMatchings.eq_6_37
#print axioms Pissarides.StochasticMatchings.unemp_6_37_ambiguous
#print axioms Pissarides.StochasticMatchings.unemp_z
#print axioms Pissarides.StochasticMatchings.unemp_p
#print axioms Pissarides.StochasticMatchings.unemp_v_ambiguous
#print axioms Pissarides.StochasticMatchings.unemp_wage_z
#print axioms Pissarides.StochasticMatchings.unemp_wage_p
#print axioms Pissarides.StochasticMatchings.unemp_meanwage_p_counterexample
#print axioms Pissarides.StochasticMatchings.eq_6_38
#print axioms Pissarides.StochasticMatchings.unemp_beta_u
