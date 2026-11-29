/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.McCall
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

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
