/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSUnemploymentInsurance.Basics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Uniform wage offers: tools for Exercise 23.3

LS, Exercise 23.3, p. 1006. Offers are uniform on `[w_L, w_H]` with `w_L < w_H`; `F(x) =
(x − w_L)/(w_H − w_L)` is the probability of an offer at most `x`. The worker accepts an offer
`w` for good and gets `u(w)/(1 − β)`.

* `wo_F`, `wo_E` (`E(x) = ∫_x^{w_H} u(w)/(1 − β) dF(w)`, the expected value from accepting an
  offer above `x`) and their derivatives (`wo_F_hasDerivAt`, `wo_E_hasDerivAt`).
* The reservation-wage function `wo_G(x) = u(x) − u(b) − β/((1 − β)(w_H − w_L)) ∫_x^{w_H}
  (u(w) − u(x)) dw`: it is continuous (`wo_G_continuousOn`) and strictly increasing
  (`wo_G_strictMonoOn`) on `[w_L, w_H]`.
* Splitting the expected value of `max{u(w)/(1 − β), Q}` at the reservation wage
  (`wo_integral_max_split`).
-/

namespace LS.UnemploymentInsurance

open MeasureTheory intervalIntegral

/-- The uniform distribution function on `[w_L, w_H]`. -/
noncomputable def wo_F (wL wH x : ℝ) : ℝ := (x - wL) / (wH - wL)

/-- The expected value of accepting offers above `x`: `∫_x^{w_H} u(w)/(1 − β) dF(w)`. -/
noncomputable def wo_E (u : ℝ → ℝ) (β wL wH x : ℝ) : ℝ :=
  (∫ w in x..wH, u w) / ((1 - β) * (wH - wL))

/-- The reservation-wage function of Exercise 23.3(a). -/
noncomputable def wo_G (u : ℝ → ℝ) (β wL wH b x : ℝ) : ℝ :=
  u x - u b - β / ((1 - β) * (wH - wL)) * ∫ w in x..wH, (u w - u x)

/-- `F′(x) = 1/(w_H − w_L)`. -/
theorem wo_F_hasDerivAt (wL wH x : ℝ) : HasDerivAt (wo_F wL wH) (1 / (wH - wL)) x := by
  unfold wo_F
  exact (((hasDerivAt_id x).sub_const wL).div_const (wH - wL)).congr_deriv (by simp)

/-- `E′(x) = −u(x)/((1 − β)(w_H − w_L))` at an interior offer `x ∈ (w_L, w_H)`, for `u`
continuous on `[w_L, w_H]`. -/
theorem wo_E_hasDerivAt {u : ℝ → ℝ} {β wL wH x : ℝ} (hu : ContinuousOn u (Set.Icc wL wH))
    (hx : x ∈ Set.Ioo wL wH) :
    HasDerivAt (wo_E u β wL wH) (-u x / ((1 - β) * (wH - wL))) x := by
  have hint : IntervalIntegrable u volume x wH :=
    (hu.mono (Set.uIcc_subset_Icc ⟨hx.1.le, hx.2.le⟩
      ⟨hx.1.le.trans hx.2.le, le_rfl⟩)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter u (nhds x) volume :=
    (hu.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hcont : ContinuousAt u x := hu.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h := (integral_hasDerivAt_left hint hmeas hcont).div_const ((1 - β) * (wH - wL))
  unfold wo_E
  exact h

/-- `∫_x^{w_H} (u(w) − u(x)) dw = ∫_x^{w_H} u − (w_H − x)u(x)`. -/
theorem wo_integral_sub {u : ℝ → ℝ} {wL wH x : ℝ} (hu : ContinuousOn u (Set.Icc wL wH))
    (hx : x ∈ Set.Icc wL wH) :
    ∫ w in x..wH, (u w - u x) = (∫ w in x..wH, u w) - (wH - x) * u x := by
  have hint : IntervalIntegrable u volume x wH :=
    (hu.mono (Set.uIcc_subset_Icc hx ⟨hx.1.trans hx.2, le_rfl⟩)).intervalIntegrable
  rw [integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]

/-- The reservation-wage function is continuous on `[w_L, w_H]`. -/
theorem wo_G_continuousOn {u : ℝ → ℝ} {β wL wH b : ℝ} (hle : wL ≤ wH)
    (hu : ContinuousOn u (Set.Icc wL wH)) : ContinuousOn (wo_G u β wL wH b) (Set.Icc wL wH) := by
  have hI : ContinuousOn (fun x => ∫ w in wH..x, u w) (Set.Icc wL wH) := by
    have h := continuousOn_primitive_interval' (μ := volume)
      (hu.mono (Set.uIcc_subset_Icc ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩)).intervalIntegrable
      (Set.right_mem_uIcc (a := wL) (b := wH))
    rwa [Set.uIcc_of_le hle] at h
  have heq : Set.EqOn (wo_G u β wL wH b) (fun x => u x - u b - β / ((1 - β) * (wH - wL)) *
      (-(∫ w in wH..x, u w) - (wH - x) * u x)) (Set.Icc wL wH) := by
    intro x hx
    simp only [wo_G]
    rw [wo_integral_sub hu hx, integral_symm]
  refine ContinuousOn.congr ?_ heq
  exact ((hu.sub continuousOn_const).sub (continuousOn_const.mul
    (hI.neg.sub ((continuousOn_const.sub continuousOn_id).mul hu))))

/-- The reservation-wage function is strictly increasing on `[w_L, w_H]` when `u` is strictly
increasing and continuous there and `β ∈ [0, 1)`: the accepted offers' surplus
`∫_x^{w_H}(u(w) − u(x)) dw` falls as `x` rises. -/
theorem wo_G_strictMonoOn {u : ℝ → ℝ} {β wL wH b : ℝ} (hlt : wL < wH) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hu : ContinuousOn u (Set.Icc wL wH)) (hum : StrictMonoOn u (Set.Icc wL wH)) :
    StrictMonoOn (wo_G u β wL wH b) (Set.Icc wL wH) := by
  intro x hx y hy hxy
  have hk : 0 ≤ β / ((1 - β) * (wH - wL)) :=
    div_nonneg hβ0 (mul_nonneg (by linarith) (by linarith))
  have huxy := hum hx hy hxy
  have hint : ∀ s ∈ Set.Icc wL wH, ∀ t ∈ Set.Icc wL wH, ∀ c : ℝ,
      IntervalIntegrable (fun w => u w - c) volume s t := by
    intro s hs t ht c
    exact ((hu.sub continuousOn_const).mono (Set.uIcc_subset_Icc hs ht)).intervalIntegrable
  have hwH : wH ∈ Set.Icc wL wH := ⟨hlt.le, le_rfl⟩
  have hsplit : ∫ w in x..wH, (u w - u x) =
      (∫ w in x..y, (u w - u x)) + ∫ w in y..wH, (u w - u x) :=
    (integral_add_adjacent_intervals (hint x hx y hy _) (hint y hy wH hwH _)).symm
  have h1 : 0 ≤ ∫ w in x..y, (u w - u x) := by
    refine integral_nonneg hxy.le fun w hw => ?_
    have hwI : w ∈ Set.Icc wL wH := ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩
    have := hum.monotoneOn hx hwI hw.1
    linarith
  have h2 : ∫ w in y..wH, (u w - u y) ≤ ∫ w in y..wH, (u w - u x) := by
    refine integral_mono_on hy.2 (hint y hy wH hwH _) (hint y hy wH hwH _) fun w _ => ?_
    linarith
  have hbr : ∫ w in y..wH, (u w - u y) ≤ ∫ w in x..wH, (u w - u x) := by linarith
  simp only [wo_G]
  have := mul_le_mul_of_nonneg_left hbr hk
  linarith

/-- Splitting at the reservation wage: for `x̄ ∈ [w_L, w_H]` and `Q = u(x̄)/(1 − β)`,
`∫_{w_L}^{w_H} max{u(w)/(1 − β), Q} dw = (x̄ − w_L)Q + ∫_{x̄}^{w_H} u(w)/(1 − β) dw`, since
offers below `x̄` are worth `Q` (rejected) and offers above are accepted. -/
theorem wo_integral_max_split {u : ℝ → ℝ} {β wL wH xb : ℝ} (hβ1 : β < 1)
    (hu : ContinuousOn u (Set.Icc wL wH)) (hum : MonotoneOn u (Set.Icc wL wH))
    (hxb : xb ∈ Set.Icc wL wH) :
    ∫ w in wL..wH, max (u w / (1 - β)) (u xb / (1 - β)) =
      (xb - wL) * (u xb / (1 - β)) + (∫ w in xb..wH, u w) / (1 - β) := by
  have hpos : 0 < 1 - β := by linarith
  have hcont : ContinuousOn (fun w => max (u w / (1 - β)) (u xb / (1 - β))) (Set.Icc wL wH) :=
    (hu.div_const _).sup continuousOn_const
  have hwL : wL ∈ Set.Icc wL wH := ⟨le_rfl, hxb.1.trans hxb.2⟩
  have hwH : wH ∈ Set.Icc wL wH := ⟨hxb.1.trans hxb.2, le_rfl⟩
  rw [← integral_add_adjacent_intervals (b := xb)
    ((hcont.mono (Set.uIcc_subset_Icc hwL hxb)).intervalIntegrable)
    ((hcont.mono (Set.uIcc_subset_Icc hxb hwH)).intervalIntegrable)]
  have e1 : ∫ w in wL..xb, max (u w / (1 - β)) (u xb / (1 - β)) =
      ∫ _ in wL..xb, u xb / (1 - β) := by
    refine integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hxb.1] at hw
    have hwI : w ∈ Set.Icc wL wH := ⟨hw.1, hw.2.trans hxb.2⟩
    have := hum hwI hxb hw.2
    exact max_eq_right (div_le_div_of_nonneg_right this hpos.le)
  have e2 : ∫ w in xb..wH, max (u w / (1 - β)) (u xb / (1 - β)) =
      ∫ w in xb..wH, u w / (1 - β) := by
    refine integral_congr fun w hw => ?_
    rw [Set.uIcc_of_le hxb.2] at hw
    have hwI : w ∈ Set.Icc wL wH := ⟨hxb.1.trans hw.1, hw.2⟩
    have := hum hxb hwI hw.1
    exact max_eq_left (div_le_div_of_nonneg_right this hpos.le)
  rw [e1, e2, intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]

end LS.UnemploymentInsurance
