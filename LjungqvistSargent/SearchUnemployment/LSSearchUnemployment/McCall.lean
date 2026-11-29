/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSSearchUnemployment.NonnegativeRV
import LSSearchUnemployment.MeanPreservingSpread
import AdditionalApplications.ContinuationValues
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
