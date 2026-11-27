/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSelfInsurance.IIDPath
import LSOverview.SavingsProblem
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost sure divergence of assets and consumption when `β(1 + r) = 1`

Ljungqvist and Sargent (LS), §17.5, pp. 769–771. On a probability space `(Ω, P)` with
i.i.d. income `y_t` of law `μ` (the model's law, supported in `[y_min, y_max]`), the optimal
asset path `a_t` (`iidPath`) is adapted to the income filtration `ℱ_t = σ(y₀, …, y_t)`
(`iidFiltration`, `iid_path_measurable`).

* `iid_setIntegral_step`, `iid_supermartingale` (LS, p. 769): with `β(1 + r) = 1`, `V'(a_t)` is
  a nonnegative supermartingale. The step `E[V'(a_{t+1}) | ℱ_t] ≤ V'(a_t)` is computed from the
  independence of `y_{t+1}` and `ℱ_t` (Fubini on the joint law) and the Euler inequality
  (17.5.2).
* `iid_marginal_converges`: by the supermartingale convergence theorem (LS, appendix, through
  `LS.Overview.overview_marginal_utility_converges`), `V'(a_t)` converges almost surely.
* `iid_frequently`: by the second Borel–Cantelli lemma, every income event of positive
  probability recurs infinitely often, almost surely.
* `iid_divergence` (LS, pp. 770–771; beyond the text's level of rigour): if income is
  non-degenerate in the sense that it falls within `δ` of `y_min`, and within `δ` of `y_max`,
  with positive probability (`2δ < y_max − y_min`; for LS's finite distribution, `δ = 0` and
  both extreme values have positive probability), then almost surely `a_t → ∞`, `c_t → ∞` and
  `V'(a_t) = u'(c_t) → 0`.
* `iid_canonical`: the canonical i.i.d. sequence (coordinates on `ℝ^ℕ` under the product
  measure) satisfies the probabilistic hypotheses.

The theorem holds for every borrowing limit `b` of Miao's model (`b < y_min / r`), so it also
gives LS Exercise 17.3(c) for every limit tighter than the natural one.
-/

open MeasureTheory Filter Topology ProbabilityTheory

namespace LS.SelfInsurance

open Miao.IncompleteMarkets

variable {M : SIModel} (S : M.Solution)
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The income filtration `ℱ_t = σ(y₀, …, y_t)`. -/
def iidFiltration (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) : Filtration ℕ mΩ :=
  Filtration.natural Y fun t => (hY t).stronglyMeasurable

theorem iid_income_adapted (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable[iidFiltration Y hY t] (Y t) :=
  (Filtration.stronglyAdapted_natural (fun t => (hY t).stronglyMeasurable) t).measurable

theorem iid_continuous_step :
    Continuous fun p : ℝ × ℝ => M.next (iidSavM S p.1) (iidClamp M p.2) := by
  have h : (fun p : ℝ × ℝ => M.next (iidSavM S p.1) (iidClamp M p.2)) =
      fun p => M.R * iidSavM S p.1 + iidClamp M p.2 - M.r * M.b := rfl
  rw [h]
  exact ((continuous_const.mul ((iid_continuous_savM S).comp continuous_fst)).add
    (iid_continuous_clamp.comp continuous_snd)).sub continuous_const

/-- The optimal asset path is adapted to the income filtration. -/
theorem iid_path_measurable (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (t : ℕ) :
    Measurable[iidFiltration Y hY t] (iidPath S Y t) := by
  induction t with
  | zero =>
    have hc : Continuous fun y => M.next 0 (iidClamp M y) :=
      (M.continuous_next_y 0).comp iid_continuous_clamp
    exact hc.measurable.comp (iid_income_adapted Y hY 0)
  | succ t ih =>
    have ih' : Measurable[iidFiltration Y hY (t + 1)] (iidPath S Y t) :=
      ih.mono ((iidFiltration Y hY).mono (Nat.le_succ t)) le_rfl
    exact (iid_continuous_step S).measurable.comp (ih'.prodMk (iid_income_adapted Y hY (t + 1)))

theorem iid_dVM_bounds (x : ℝ) : 0 ≤ iidDVM S x ∧ iidDVM S x ≤ S.dV M.xmin :=
  ⟨S.dV_nonneg (le_max_right _ _), S.dV_strictAnti.antitoneOn (Set.mem_Ici.2 le_rfl)
    (Set.mem_Ici.2 (le_max_right _ _)) (le_max_right _ _)⟩

theorem iid_marginal_eq (Y : ℕ → Ω → ℝ) (t : ℕ) :
    (fun ω => S.dV (iidPath S Y t ω)) = fun ω => iidDVM S (iidPath S Y t ω) :=
  funext fun ω => (iid_dVM_eq S (iid_path_ge S Y t ω)).symm

/-- The clamp of a weight into `[0, 1]`. -/
def iidUnit (z : ℝ) : ℝ := max 0 (min 1 z)

theorem iid_unit_bounds (z : ℝ) : 0 ≤ iidUnit z ∧ iidUnit z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem iid_continuous_unit : Continuous iidUnit :=
  continuous_const.max (continuous_const.min continuous_id)

/-- A set integral over `s` as an integral weighted by the clamped indicator of `s`. -/
theorem iid_setIntegral_eq {s : Set Ω} (hs : MeasurableSet s) (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂P = ∫ ω, iidUnit (s.indicator (fun _ => (1 : ℝ)) ω) * f ω ∂P := by
  rw [← integral_indicator hs]
  congr 1
  funext ω
  by_cases h : ω ∈ s
  · simp [h, iidUnit]
  · simp [h, iidUnit]

/-- LS, p. 769: **the supermartingale step.** With `β(1 + r) = 1`, i.i.d. income of the model's
law, and `s ∈ ℱ_t`, `∫_s V'(a_{t+1}) dP ≤ ∫_s V'(a_t) dP`. -/
theorem iid_setIntegral_step [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) (t : ℕ) (s : Set Ω)
    (hs : MeasurableSet[iidFiltration Y hY t] s) :
    ∫ ω in s, S.dV (iidPath S Y (t + 1) ω) ∂P ≤ ∫ ω in s, S.dV (iidPath S Y t ω) ∂P := by
  set ℱ := iidFiltration Y hY
  have hXt := iid_path_measurable S Y hY t
  have hX0 : Measurable (iidPath S Y t) := hXt.mono (ℱ.le t) le_rfl
  have hs0 : MeasurableSet s := ℱ.le t s hs
  set ind : Ω → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hindm : Measurable[ℱ t] ind := measurable_const.indicator hs
  set W : Ω → ℝ × ℝ := fun ω => (iidPath S Y t ω, ind ω)
  have hW : Measurable[ℱ t] W := hXt.prodMk hindm
  have hW0 : Measurable W := hW.mono (ℱ.le t) le_rfl
  have hY' : Measurable (Y (t + 1)) := hY (t + 1)
  have hindep : IndepFun W (Y (t + 1)) P := by
    rw [IndepFun_iff_Indep]
    have h1 := hind.indep_comap_natural_of_lt (fun t => (hY t).stronglyMeasurable)
      (Nat.lt_succ_self t)
    exact indep_of_indep_of_le_left h1.symm hW.comap_le
  set φ : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    iidUnit p.1.2 * iidDVM S (M.next (iidSavM S p.1.1) (iidClamp M p.2))
  have hφc : Continuous φ :=
    (iid_continuous_unit.comp (continuous_snd.comp continuous_fst)).mul
      ((iid_continuous_dVM S).comp ((iid_continuous_step S).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  have hφb : ∀ p, ‖φ p‖ ≤ S.dV M.xmin := fun p => by
    have h1 := iid_unit_bounds p.1.2
    have h2 := iid_dVM_bounds S (M.next (iidSavM S p.1.1) (iidClamp M p.2))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
    nlinarith
  -- the left side as an integral of `φ(W, y_{t+1})`
  have hLHS : ∫ ω in s, S.dV (iidPath S Y (t + 1) ω) ∂P = ∫ ω, φ (W ω, Y (t + 1) ω) ∂P := by
    rw [iid_setIntegral_eq hs0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change iidUnit (ind ω) * S.dV (iidPath S Y (t + 1) ω) =
      iidUnit (ind ω) * iidDVM S (iidPath S Y (t + 1) ω)
    rw [iid_dVM_eq S (iid_path_ge S Y (t + 1) ω)]
  have hmap : P.map (fun ω => (W ω, Y (t + 1) ω)) = (P.map W).prod (P.map (Y (t + 1))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW0.aemeasurable hY'.aemeasurable).1 hindep
  have hφint : Integrable φ ((P.map W).prod (P.map (Y (t + 1)))) :=
    Integrable.of_bound hφc.aestronglyMeasurable (S.dV M.xmin) (Eventually.of_forall hφb)
  have hcomp : ∫ ω, φ (W ω, Y (t + 1) ω) ∂P = ∫ w, ∫ y, φ (w, y) ∂M.law ∂(P.map W) := by
    rw [← integral_map (hW0.prodMk hY').aemeasurable hφc.aestronglyMeasurable, hmap,
      integral_prod φ hφint, hlaw (t + 1)]
  have hinner : ∀ w : ℝ × ℝ, ∫ y, φ (w, y) ∂M.law = iidUnit w.2 * S.D (iidSavM S w.1) := by
    intro w
    simp only [φ]
    rw [integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [M.supp] with y hy
    rw [iid_clamp_eq hy, iid_dVM_eq S (M.next_ge (iid_savM_nonneg S _) hy.1)]
  have hDc : Continuous fun x => S.D (iidSavM S x) :=
    S.D_continuousOn.comp_continuous (iid_continuous_savM S)
      fun x => Set.mem_Ici.2 (iid_savM_nonneg S x)
  have hψ : Continuous fun w : ℝ × ℝ => iidUnit w.2 * S.D (iidSavM S w.1) :=
    (iid_continuous_unit.comp continuous_snd).mul (hDc.comp continuous_fst)
  have hback : ∫ w, iidUnit w.2 * S.D (iidSavM S w.1) ∂(P.map W) =
      ∫ ω, iidUnit (ind ω) * S.D (iidSavM S (iidPath S Y t ω)) ∂P :=
    integral_map hW0.aemeasurable hψ.aestronglyMeasurable
  have hRHS : ∫ ω in s, S.dV (iidPath S Y t ω) ∂P =
      ∫ ω, iidUnit (ind ω) * iidDVM S (iidPath S Y t ω) ∂P := by
    rw [iid_setIntegral_eq hs0]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change iidUnit (ind ω) * S.dV (iidPath S Y t ω) = iidUnit (ind ω) * iidDVM S (iidPath S Y t ω)
    rw [iid_dVM_eq S (iid_path_ge S Y t ω)]
  rw [hLHS, hcomp, integral_congr_ae (Eventually.of_forall hinner), hback, hRHS]
  have hDb : ∀ x, ‖S.D (iidSavM S x)‖ ≤ S.dV M.xmin := fun x => by
    have h0 := iid_savM_nonneg S x
    rw [Real.norm_eq_abs, abs_of_nonneg (S.D_nonneg h0)]
    exact S.D_le h0
  refine integral_mono ?_ ?_ fun ω => ?_
  · refine Integrable.of_bound ((iid_continuous_unit.measurable.comp
      (hindm.mono (ℱ.le t) le_rfl)).mul (hDc.measurable.comp hX0)).aestronglyMeasurable
      (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h1 := iid_unit_bounds (ind ω)
    rw [norm_mul, Real.norm_of_nonneg h1.1]
    have := hDb (iidPath S Y t ω)
    nlinarith [norm_nonneg (S.D (iidSavM S (iidPath S Y t ω)))]
  · refine Integrable.of_bound ((iid_continuous_unit.measurable.comp
      (hindm.mono (ℱ.le t) le_rfl)).mul
        ((iid_continuous_dVM S).measurable.comp hX0)).aestronglyMeasurable
      (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h1 := iid_unit_bounds (ind ω)
    have h2 := iid_dVM_bounds S (iidPath S Y t ω)
    rw [norm_mul, Real.norm_of_nonneg h1.1, Real.norm_of_nonneg h2.1]
    nlinarith
  · have hx := iid_path_ge S Y t ω
    have h1 := iid_unit_bounds (ind ω)
    refine mul_le_mul_of_nonneg_left ?_ h1.1
    rw [iid_savM_eq S hx, iid_dVM_eq S hx]
    exact iid_supermartingale_step S hβR hx

/-- LS, p. 769: with `β(1 + r) = 1`, `V'(a_t)` is a supermartingale with respect to the income
filtration. -/
theorem iid_supermartingale [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) :
    Supermartingale (fun t ω => S.dV (iidPath S Y t ω)) (iidFiltration Y hY) P := by
  refine supermartingale_of_setIntegral_succ_le (fun t => ?_) (fun t => ?_)
    (fun t s hs => iid_setIntegral_step S hβR Y hY hind hlaw t s hs)
  · rw [iid_marginal_eq S Y t]
    exact ((iid_continuous_dVM S).measurable.comp
      (iid_path_measurable S Y hY t)).stronglyMeasurable
  · rw [iid_marginal_eq S Y t]
    refine Integrable.of_bound ((iid_continuous_dVM S).measurable.comp
      ((iid_path_measurable S Y hY t).mono ((iidFiltration Y hY).le t) le_rfl)
      ).aestronglyMeasurable (S.dV M.xmin) (Eventually.of_forall fun ω => ?_)
    have h := iid_dVM_bounds S (iidPath S Y t ω)
    rw [Real.norm_of_nonneg h.1]
    exact h.2

/-- LS, p. 769: by the supermartingale convergence theorem, `V'(a_t)` converges almost surely. -/
theorem iid_marginal_converges [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) :
    ∀ᵐ ω ∂P, ∃ L, Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 L) :=
  LS.Overview.overview_marginal_utility_converges _ (iid_supermartingale S hβR Y hY hind hlaw)
    fun t ω => S.dV_nonneg (iid_path_ge S Y t ω)

/-- The second Borel–Cantelli lemma for i.i.d. income: an event `{y ∈ B}` of positive probability
occurs infinitely often, almost surely. -/
theorem iid_frequently [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t))
    (hind : iIndepFun Y P) (hlaw : ∀ t, P.map (Y t) = M.law) {B : Set ℝ}
    (hB : MeasurableSet B) (hpos : 0 < M.law B) :
    ∀ᵐ ω ∂P, ∃ᶠ t in atTop, Y (t + 1) ω ∈ B := by
  set s : ℕ → Set Ω := fun n => Y (n + 1) ⁻¹' B
  have hsm : ∀ n, MeasurableSet (s n) := fun n => hY (n + 1) hB
  have hsi : iIndepSet s P := by
    rw [iIndepSet_iff_iIndep]
    refine iIndep_of_iIndep_of_le (m₂ := fun n => MeasurableSpace.comap (Y (n + 1)) inferInstance)
      ?_ fun n => ?_
    · exact (iIndepFun_iff_iIndep _ _ _).1 (hind.precomp Nat.succ_injective)
    · refine MeasurableSpace.generateFrom_le fun u hu => ?_
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact ⟨B, hB, rfl⟩
  have hmeas : ∀ n, P (s n) = M.law B := fun n => by
    rw [← hlaw (n + 1), Measure.map_apply (hY (n + 1)) hB]
  have hsum : ∑' n, P (s n) = ⊤ := by
    simp only [hmeas]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have h1 := measure_limsup_eq_one hsm hsi hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    have hc : P (limsup s atTop)ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.measurableSet_limsup hsm) (measure_ne_top _ _), h1,
        measure_univ, tsub_self]
    exact ae_iff.2 hc
  filter_upwards [hae] with ω hω
  exact Filter.mem_limsup_iff_frequently_mem.1 hω

/-- **Divergence of assets and consumption** (LS, §17.5, pp. 770–771). With `β(1 + r) = 1`,
i.i.d. income of the model's law, and income non-degenerate (`P(y ≤ y_min + δ) > 0` and
`P(y ≥ y_max − δ) > 0` for some `δ ≥ 0` with `2δ < y_max − y_min`), almost surely
`a_t → ∞`, `c_t → ∞`, and `V'(a_t) = u'(c_t) → 0`. -/
theorem iid_divergence [IsProbabilityMeasure P] (hβR : M.β * M.R = 1)
    (Y : ℕ → Ω → ℝ) (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun Y P)
    (hlaw : ∀ t, P.map (Y t) = M.law) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : 2 * δ < M.ymax - M.ymin)
    (hlow : 0 < M.law (Set.Iic (M.ymin + δ))) (hhigh : 0 < M.law (Set.Ici (M.ymax - δ))) :
    ∀ᵐ ω ∂P, Tendsto (fun t => iidPath S Y t ω) atTop atTop ∧
      Tendsto (fun t => S.cons (iidPath S Y t ω)) atTop atTop ∧
      Tendsto (fun t => S.dV (iidPath S Y t ω)) atTop (𝓝 0) := by
  filter_upwards [iid_marginal_converges S hβR Y hY hind hlaw,
    iid_frequently Y hY hind hlaw measurableSet_Iic hlow,
    iid_frequently Y hY hind hlaw measurableSet_Ici hhigh] with ω hL hlo hhi
  obtain ⟨L, hL⟩ := hL
  have hlow' : ∃ᶠ t in atTop, iidClamp M (Y (t + 1) ω) ≤ M.ymin + δ :=
    hlo.mono fun t ht => max_le (by linarith) ((min_le_right _ _).trans ht)
  have hhigh' : ∃ᶠ t in atTop, M.ymax - δ ≤ iidClamp M (Y (t + 1) ω) :=
    hhi.mono fun t ht => le_max_of_le_right (le_min (by linarith) ht)
  have hx := iid_path_diverges S (x := fun t => iidPath S Y t ω)
    (yt := fun t => iidClamp M (Y t ω)) (fun t => iid_path_ge S Y t ω)
    (fun t => iid_path_succ S Y t ω) hδ hlow' hhigh' hL
  have hc := (iid_cons_tendsto S hβR).comp hx
  refine ⟨hx, hc, ?_⟩
  refine (M.inada_top.comp hc).congr fun t => ?_
  simp only [Function.comp_apply]
  rw [S.envelope _ (iid_path_ge S Y t ω), SIModel.Solution.cons_eq]

/-- The hypotheses of `iid_divergence` on the income process are satisfiable: the coordinates of
`ℝ^ℕ` under the product of copies of the model's law are measurable, independent, and have the
model's law. -/
theorem iid_canonical :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => M.law
    (∀ t, Measurable fun ω : ℕ → ℝ => ω t) ∧ iIndepFun (fun t (ω : ℕ → ℝ) => ω t) P ∧
      ∀ t, P.map (fun ω : ℕ → ℝ => ω t) = M.law := by
  intro P
  exact ⟨fun t => measurable_pi_apply t,
    iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id,
    fun t => Measure.infinitePi_map_eval _ t⟩

end LS.SelfInsurance
