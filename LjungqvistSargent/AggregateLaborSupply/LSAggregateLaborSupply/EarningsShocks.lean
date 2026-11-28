/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSAggregateLaborSupply.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# An unanticipated permanent earnings shock

Ljungqvist and Sargent (LS), *Recursive Macroeconomic Theory*, 4th ed., §31.7,
pp. 1343-1346. Log utility, no discounting, a flat profile and `B > 1`: the agent consumes
`c̄ = w/B` and works on `[t₀, R̄]`, `R̄ = t₀ + 1/B` (31.7.1), `t₀ ∈ (0, 1 − 1/B)`.

* (31.7.2): assets `A(t) = w(t − t₀) − (w/B)t` on `[t₀, R̄]` (`eq_31_7_2`).
* (31.7.3): debt is repaid at `t̄ = Bt₀/(B − 1) ∈ (t₀, R̄)` (`eq_31_7_3`), and `A(t) > 0` iff
  `t > t̄` (`es_A_pos_iff`).
* (31.7.4): wealth after a shock to `ŵ` at `t̂` (`eq_31_7_4`); the post-shock objective
  `(1 − t̂)log((A(t̂) + ŵ(R − t̂))/(1 − t̂)) − B(R − t̂)` is a log-affine function of `R`
  (`es_obj_eq`).
* (31.7.5): the three cases of the first-order condition (`eq_31_7_5_interior`,
  `eq_31_7_5_left`, `eq_31_7_5_right`).
* **(31.7.6)**: the interior retirement age is
  `R̂ = R̄ + ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)` and it is optimal (`eq_31_7_6`).
* **The sign theorem** (p. 1345): `R̂ − R̄` has the sign of `(ŵ − w)(t̂ − t̄)`, equivalently of
  `(ŵ − w)A(t̂)` (`es_sign`, `es_sign_assets`).
-/

namespace LS.AggregateLaborSupply

open Set

/-- Assets on `[t₀, R̄]`: `A(t) = w(t − t₀) − (w/B)t`. -/
noncomputable def esA (t0 B w t : ℝ) : ℝ := w * (t - t0) - w / B * t

/-- The debt-repayment date `t̄ = Bt₀/(B − 1)`. -/
noncomputable def esTbar (t0 B : ℝ) : ℝ := B * t0 / (B - 1)

/-- **(31.7.2)**, LS p. 1343: `A(t) = ∫₀^{t₀} −c̄ ds + ∫_{t₀}^t (w − c̄) ds = w(t − t₀) − (w/B)t`
with `c̄ = w/B`. -/
theorem eq_31_7_2 (t0 B w t : ℝ) :
    (∫ _ in (0 : ℝ)..t0, -(w / B)) + (∫ _ in t0..t, (w - w / B)) = esA t0 B w t := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, esA]
  ring

/-- **(31.7.3)**, LS p. 1344: for `B > 1`, `A(t̄) = 0` iff `t̄ = Bt₀/(B − 1)`, and for
`t₀ ∈ (0, 1 − 1/B)`, `t₀ < t̄ < R̄ = t₀ + 1/B`. -/
theorem eq_31_7_3 {t0 B w : ℝ} (hB : 1 < B) (hw : 0 < w) (ht0 : 0 < t0) (ht1 : t0 < 1 - 1 / B)
    (t : ℝ) : (esA t0 B w t = 0 ↔ t = esTbar t0 B) ∧ t0 < esTbar t0 B ∧
      esTbar t0 B < t0 + 1 / B := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold esA esTbar
    rw [eq_div_iff hB1.ne']
    constructor
    · intro h
      field_simp at h
      nlinarith
    · intro h
      field_simp
      nlinarith
  · unfold esTbar
    rw [lt_div_iff₀ hB1]; nlinarith
  · unfold esTbar
    rw [div_lt_iff₀ hB1]
    have e : (t0 + 1 / B) * (B - 1) = t0 * B - t0 + (1 - 1 / B) := by field_simp
    rw [e]; linarith

/-- `A(t) > 0` iff `t > t̄` (`B > 1`): assets turn positive at `t̄`. -/
theorem es_A_pos_iff {t0 B w t : ℝ} (hB : 1 < B) (hw : 0 < w) :
    0 < esA t0 B w t ↔ esTbar t0 B < t := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have e : esA t0 B w t = w * (B - 1) / B * (t - esTbar t0 B) := by
    unfold esA esTbar; field_simp; ring
  rw [e]
  have hc : 0 < w * (B - 1) / B := by positivity
  constructor
  · intro h; by_contra h'; push Not at h'
    nlinarith
  · intro h; exact mul_pos hc (by linarith)

/-- **(31.7.4)**, LS p. 1344: financial plus non-financial wealth at `t̂` when working until
`R` at the new wage `ŵ`: `A(t̂) + ∫_{t̂}^R ŵ ds = w(t̂ − t₀) − (w/B)t̂ + ŵ(R − t̂)`. -/
theorem eq_31_7_4 (t0 B w wh th R : ℝ) :
    esA t0 B w th + ∫ _ in th..R, wh = w * (th - t0) - w / B * th + wh * (R - th) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, esA]; ring

/-- The post-shock objective `(1 − t̂)log((A(t̂) + ŵ(R − t̂))/(1 − t̂)) − B(R − t̂)`. -/
noncomputable def esObj (t0 B w wh th R : ℝ) : ℝ :=
  (1 - th) * Real.log ((esA t0 B w th + wh * (R - th)) / (1 - th)) - B * (R - th)

/-- The post-shock objective is log-affine in `R`, up to a constant. -/
theorem es_obj_eq {t0 B w wh th R : ℝ} (hth : th < 1)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R = logAffine (1 - th) (esA t0 B w th - wh * th) wh B R -
      (1 - th) * Real.log (1 - th) + B * th := by
  unfold esObj logAffine
  rw [Real.log_div hR.ne' (by linarith)]
  ring_nf

/-- **(31.7.5), interior case**, LS p. 1344: if `(1 − t̂)ŵ = B(A(t̂) + ŵ(R̂ − t̂))`, then `R̂`
maximises the post-shock objective over every `R` with positive consumption. -/
theorem eq_31_7_5_interior {t0 B w wh th Rh : ℝ} (hth : th < 1)
    (h0 : 0 < esA t0 B w th + wh * (Rh - th))
    (hfoc : (1 - th) * wh = B * (esA t0 B w th + wh * (Rh - th))) {R : ℝ}
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th Rh := by
  rw [es_obj_eq hth hR, es_obj_eq hth h0]
  have := basic_logAffine_max (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh) (B := B)
    (Rh := Rh) (by linarith) (by linarith) (by linarith) (R := R) (by linarith)
  linarith

/-- **(31.7.5), corner `R̂ = t̂`**, LS p. 1344: if `A(t̂) > 0` and `(1 − t̂)ŵ/A(t̂) − B ≤ 0`,
retiring at once is optimal among `R ≥ t̂`. -/
theorem eq_31_7_5_left {t0 B w wh th : ℝ} (hth : th < 1) (hA : 0 < esA t0 B w th)
    (hd : (1 - th) * wh / esA t0 B w th - B ≤ 0) {R : ℝ} (hRt : th ≤ R)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th th := by
  have h0 : 0 < esA t0 B w th + wh * (th - th) := by simpa using hA
  rw [es_obj_eq hth hR, es_obj_eq hth h0]
  have hd' : (1 - th) * wh ≤ B * (esA t0 B w th - wh * th + wh * th) := by
    rw [sub_nonpos, div_le_iff₀ hA] at hd; linarith
  have := basic_logAffine_left_corner (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh)
    (B := B) (R₀ := th) (by linarith) (by linarith) hd' hRt (by linarith)
  linarith

/-- **(31.7.5), corner `R̂ = 1`**, LS p. 1344: if `(1 − t̂)ŵ/(A(t̂) + ŵ(1 − t̂)) − B ≥ 0`,
working to the end of life is optimal among `R ≤ 1`. -/
theorem eq_31_7_5_right {t0 B w wh th : ℝ} (hth : th < 1)
    (h1 : 0 < esA t0 B w th + wh * (1 - th))
    (hd : 0 ≤ (1 - th) * wh / (esA t0 B w th + wh * (1 - th)) - B) {R : ℝ} (hR1 : R ≤ 1)
    (hR : 0 < esA t0 B w th + wh * (R - th)) :
    esObj t0 B w wh th R ≤ esObj t0 B w wh th 1 := by
  rw [es_obj_eq hth hR, es_obj_eq hth h1]
  have hd' : B * (esA t0 B w th - wh * th + wh * 1) ≤ (1 - th) * wh := by
    rw [sub_nonneg, le_div_iff₀ h1] at hd; linarith
  have := basic_logAffine_right_corner (K := 1 - th) (a := esA t0 B w th - wh * th) (b := wh)
    (B := B) (R₁ := 1) (by linarith) (by linarith) hd' hR1 (by linarith)
  linarith

/-- The interior post-shock retirement age (31.7.6). -/
noncomputable def esRhat (t0 B w wh th : ℝ) : ℝ :=
  t0 + 1 / B + (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B)

/-- **(31.7.6)**, LS p. 1345: `R̂ = R̄ + ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)` satisfies the interior
first-order condition, `A(t̂) + ŵ(R̂ − t̂) = ŵ(1 − t̂)/B`, and so maximises the post-shock
objective over every `R` with positive consumption (in particular over `[t̂, 1]` when
`R̂ ∈ [t̂, 1]`). -/
theorem eq_31_7_6 {t0 B w wh th : ℝ} (hB : 1 < B) (hwh : 0 < wh) (hth : th < 1) :
    esA t0 B w th + wh * (esRhat t0 B w wh th - th) = wh * (1 - th) / B ∧
    ∀ R, 0 < esA t0 B w th + wh * (R - th) →
      esObj t0 B w wh th R ≤ esObj t0 B w wh th (esRhat t0 B w wh th) := by
  have hB0 : 0 < B := by linarith
  have hB1 : 0 < B - 1 := by linarith
  have key : esA t0 B w th + wh * (esRhat t0 B w wh th - th) = wh * (1 - th) / B := by
    unfold esA esRhat esTbar
    field_simp
    ring
  refine ⟨key, fun R hR => ?_⟩
  have h0 : 0 < esA t0 B w th + wh * (esRhat t0 B w wh th - th) := by
    rw [key]; have : 0 < 1 - th := by linarith
    positivity
  exact eq_31_7_5_interior hth h0 (by rw [key]; field_simp) hR

/-- **The sign theorem**, LS p. 1345: `R̂ − R̄ = ((ŵ − w)/ŵ)((B − 1)/B)(t̂ − t̄)`, so for `B > 1`
a negative shock lowers (raises) the retirement age when `t̂ > t̄` (`t̂ < t̄`), and a positive
shock raises (lowers) it when `t̂ > t̄` (`t̂ < t̄`). -/
theorem es_sign {t0 B w wh th : ℝ} (hB : 1 < B) (hwh : 0 < wh) :
    (wh < w → esTbar t0 B < th → esRhat t0 B w wh th < t0 + 1 / B) ∧
    (wh < w → th < esTbar t0 B → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → esTbar t0 B < th → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → th < esTbar t0 B → esRhat t0 B w wh th < t0 + 1 / B) := by
  have hB0 : 0 < B := by linarith
  have hc : 0 < (B - 1) / B := div_pos (by linarith) hB0
  have e : esRhat t0 B w wh th - (t0 + 1 / B) =
      (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) := by unfold esRhat; ring
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have : (wh - w) / wh < 0 := div_neg_of_neg_of_pos (by linarith) hwh
    have : (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos this hc) (by linarith)
    linarith
  · have : (wh - w) / wh < 0 := div_neg_of_neg_of_pos (by linarith) hwh
    have : 0 < (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) :=
      mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos this hc) (by linarith)
    linarith
  · have : 0 < (wh - w) / wh := div_pos (by linarith) hwh
    have : 0 < (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) :=
      mul_pos (mul_pos this hc) (by linarith)
    linarith
  · have : 0 < (wh - w) / wh := div_pos (by linarith) hwh
    have : (wh - w) / wh * ((B - 1) / B) * (th - esTbar t0 B) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos this hc) (by linarith)
    linarith

/-- **The sign theorem in terms of assets** (LS p. 1345): for `B > 1`, `w > 0`, the revision
`R̂ − R̄` has the sign of `(ŵ − w)A(t̂)`: positive assets and a negative shock shorten the career,
negative assets and a negative shock lengthen it, and conversely for a positive shock. -/
theorem es_sign_assets {t0 B w wh th : ℝ} (hB : 1 < B) (hw : 0 < w) (hwh : 0 < wh) :
    (wh < w → 0 < esA t0 B w th → esRhat t0 B w wh th < t0 + 1 / B) ∧
    (wh < w → esA t0 B w th < 0 → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → 0 < esA t0 B w th → t0 + 1 / B < esRhat t0 B w wh th) ∧
    (w < wh → esA t0 B w th < 0 → esRhat t0 B w wh th < t0 + 1 / B) := by
  have hs := es_sign (t0 := t0) (w := w) (th := th) hB hwh
  have hlt : esA t0 B w th < 0 → th < esTbar t0 B := fun h => by
    by_contra h'; push Not at h'
    rcases h'.eq_or_lt with h'' | h''
    · have : esA t0 B w th = 0 := by
        unfold esA; rw [← h'']; unfold esTbar
        have : (B - 1) ≠ 0 := by linarith
        field_simp; ring
      linarith
    · linarith [(es_A_pos_iff hB hw).2 h'']
  exact ⟨fun h1 h2 => hs.1 h1 ((es_A_pos_iff hB hw).1 h2), fun h1 h2 => hs.2.1 h1 (hlt h2),
    fun h1 h2 => hs.2.2.1 h1 ((es_A_pos_iff hB hw).1 h2), fun h1 h2 => hs.2.2.2 h1 (hlt h2)⟩

end LS.AggregateLaborSupply
