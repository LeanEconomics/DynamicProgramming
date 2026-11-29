/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSNoCommitment.FOC
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A two-state example: amnesia overwhelms memory

LS, §22.10, pp. 959–965. Endowments `{1 − y, y}` with `y ∈ (½, 1)`, each with probability `½`,
`v_aut = ½[u(y) + u(1 − y)]/(1 − β)`. In the stationary allocation the household whose
participation constraint binds consumes `c` and the other `1 − c`.

Proved: (22.10.1), the two promise-keeping constraints force `v⁺ = v⁻ = v`
(`eq_22_10_1`); the welfare `u(1 − c) + βv(c)` of the low-endowment household is strictly
decreasing in `c ∈ [½, 1)` for strictly increasing concave `u` (`ts_welfare_strictAnti`), so the
optimal `c` in (22.10.2) is the least sustainable `c ∈ [½, y]` (`eq_22_10_2`); (22.10.6),
`P(v_max) = v_aut` and `c⁺ = y`
(`eq_22_10_6`); (22.10.7) (`eq_22_10_7`); the slope `dP(v̂)/dv̂ = −u'(1 − c⁺)/u'(c⁺)` obtained by
totally differentiating (22.10.3a,b) (`ts_dP_dv`); the kink at `v̄`, one-sided slopes
`−u'(1 − c)/u'(c) < −1 < −u'(c)/u'(1 − c)` (`ts_kink`); and footnote 11, `x₂ = 0`
(`ts_footnote_11`).

Not formalised: the numerical value `c = .536` (Figures 22.10.1–22.10.2, computed); see the
corrections file for footnote 14.
-/

namespace LS.NoCommitment

/-- LS, (22.10.1), p. 960: the promise-keeping constraints
`v⁺ = ½[u(c) + βv⁺] + ½[u(1 − c) + βv⁻]` and `v⁻ = ½[u(c) + βv⁺] + ½[u(1 − c) + βv⁻]` give
`v⁺ = v⁻ = v = ½[u(c) + u(1 − c)]/(1 − β)`. -/
theorem eq_22_10_1 {β vp vm uc u1c : ℝ} (hβ1 : β < 1)
    (hp : vp = 1 / 2 * (uc + β * vp) + 1 / 2 * (u1c + β * vm))
    (hm : vm = 1 / 2 * (uc + β * vp) + 1 / 2 * (u1c + β * vm)) :
    vp = vm ∧ vp = 1 / 2 / (1 - β) * (uc + u1c) := by
  have he : vp = vm := by rw [hp, ← hm]
  refine ⟨he, ?_⟩
  have h1 : (1 - β) ≠ 0 := by linarith
  rw [← he] at hp
  field_simp
  linarith

/-- The sum `u(c) + u(1 − c)` is nonincreasing on `[½, 1]` for concave `u` (used in (22.10.2)). -/
theorem ts_sum_antitone {u : ℝ → ℝ} (hu : ConcaveOn ℝ (Set.Icc 0 1) u) {c c' : ℝ}
    (hc : 1 / 2 ≤ c) (hcc : c ≤ c') (hc' : c' ≤ 1) : u c' + u (1 - c') ≤ u c + u (1 - c) := by
  rcases eq_or_lt_of_le hcc with h | h
  · rw [h]
  have hd : 0 < 2 * c' - 1 := by linarith
  set l := (c + c' - 1) / (2 * c' - 1) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hm1 : c' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hc'⟩
  have hm2 : 1 - c' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hne : 2 * c' - 1 ≠ 0 := hd.ne'
  have hl' : l * (2 * c' - 1) = c + c' - 1 := by rw [hl]; exact div_mul_cancel₀ _ hne
  have e1 : l * c' + (1 - l) * (1 - c') = c := by linear_combination hl'
  have e2 : (1 - l) * c' + l * (1 - c') = 1 - c := by linear_combination -hl'
  have k1 := hu.2 hm1 hm2 hl0 (by linarith) (by ring : l + (1 - l) = 1)
  have k2 := hu.2 hm1 hm2 (by linarith) hl0 (by ring : (1 - l) + l = 1)
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  nlinarith

/-- LS, (22.10.2) and Figure 22.10.1, p. 961: the welfare `u(1 − c) + βv(c)` of the household
with the low endowment, `v(c) = ½[u(c) + u(1 − c)]/(1 − β)`, is strictly decreasing in
`c ∈ [½, 1]`. -/
theorem ts_welfare_strictAnti {u : ℝ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmono : StrictMonoOn u (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) :
    StrictAntiOn (fun c => u (1 - c) + β * (1 / 2 / (1 - β) * (u c + u (1 - c))))
      (Set.Icc (1 / 2) 1) := by
  intro c hc c' hc' hcc
  have h1 : u (1 - c') < u (1 - c) :=
    hmono ⟨by linarith [hc'.2], by linarith [hc'.1]⟩ ⟨by linarith [hc.2], by linarith [hc.1]⟩
      (by linarith)
  have h2 := ts_sum_antitone hconc hc.1 hcc.le hc'.2
  have hk : 0 ≤ β * (1 / 2 / (1 - β)) := mul_nonneg hβ0 (div_nonneg (by norm_num) (by linarith))
  have := mul_le_mul_of_nonneg_left h2 hk
  simp only
  nlinarith

/-- LS, (22.10.2), p. 961: the best sustainable `c` is the least `c ∈ [½, y]` satisfying the
participation constraint (22.10.2b) (a set containing `c = y`, autarky). -/
theorem eq_22_10_2 {u : ℝ → ℝ} {β y : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hy : y ≤ 1)
    (hmono : StrictMonoOn u (Set.Icc 0 1)) (hconc : ConcaveOn ℝ (Set.Icc 0 1) u) {cstar : ℝ}
    (hstar : cstar ∈ Set.Icc (1 / 2) y)
    (hleast : ∀ c ∈ Set.Icc (1 / 2) y, 0 ≤ u c + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) -
      (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y)))) → cstar ≤ c) :
    ∀ c ∈ Set.Icc (1 / 2) y, 0 ≤ u c + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) -
        (u y + β * (1 / 2 / (1 - β) * (u y + u (1 - y)))) →
        u (1 - c) + β * (1 / 2 / (1 - β) * (u c + u (1 - c))) ≤
          u (1 - cstar) + β * (1 / 2 / (1 - β) * (u cstar + u (1 - cstar))) := by
  intro c hc hpc
  have hle := hleast c hc hpc
  exact (ts_welfare_strictAnti hβ0 hβ1 hmono hconc).antitoneOn
    ⟨hstar.1, hstar.2.trans hy⟩ ⟨hc.1, hc.2.trans hy⟩ hle

/-- LS, (22.10.6), p. 963: from (22.10.3b), (22.10.5) and the binding participation constraint
of the high-endowment household in the stationary allocation, `u(c) + βv = u(y) + βv_aut`,
`P(v_max) = ½[u(1 − y) + βv_aut] + ½[u(c) + βv] = v_aut`; then (22.10.5) gives
`u(1 − c⁺) = u(1 − y)`, so `c⁺ = y` for injective `u`. -/
theorem eq_22_10_6 {u : ℝ → ℝ} {β y c cp v vaut Pv : ℝ}
    (hvaut : vaut = 1 / 2 / (1 - β) * (u y + u (1 - y))) (hβ1 : β < 1)
    (h3b : Pv = 1 / 2 * (u (1 - cp) + β * Pv) + 1 / 2 * (u c + β * v))
    (h5 : u (1 - cp) + β * Pv = u (1 - y) + β * vaut) (hpc : u c + β * v = u y + β * vaut)
    (hinj : Set.InjOn u (Set.Icc 0 1)) (hcp : cp ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Pv = 1 / 2 * (u (1 - y) + β * vaut) + 1 / 2 * (u c + β * v) ∧ Pv = vaut ∧ cp = y := by
  have h6 : Pv = 1 / 2 * (u (1 - y) + β * vaut) + 1 / 2 * (u c + β * v) := by
    rw [← h5]; exact h3b
  have h1 : (1 - β) ≠ 0 := by linarith
  have hP : Pv = vaut := by
    rw [h6, hpc, hvaut]
    field_simp
    ring
  refine ⟨h6, hP, ?_⟩
  rw [hP] at h5
  have h7 : u (1 - cp) = u (1 - y) := by linarith
  have := hinj ⟨by linarith [hcp.2], by linarith [hcp.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    h7
  linarith

/-- LS, (22.10.7), p. 963: solving (22.10.3a) with `c⁺ = y`,
`v_max = [u(y) + u(1 − c) + βv]/(2 − β)`. -/
theorem eq_22_10_7 {u : ℝ → ℝ} {β y c v vmax : ℝ} (hβ1 : β < 1)
    (h3a : vmax = 1 / 2 * (u y + β * vmax) + 1 / 2 * (u (1 - c) + β * v)) :
    vmax = 1 / (2 - β) * (u y + u (1 - c) + β * v) := by
  have h1 : (2 - β) ≠ 0 := by linarith
  field_simp
  linarith

/-- LS, p. 963: totally differentiating (22.10.3a,b) in `c⁺`: with
`v̂(c⁺) = [½u(c⁺) + K₁]/(1 − β/2)` and `P(c⁺) = [½u(1 − c⁺) + K₂]/(1 − β/2)` (the solutions of
(22.10.3a,b)), `dP(v̂)/dv̂ = −u'(1 − c⁺)/u'(c⁺)`. -/
theorem ts_dP_dv {u : ℝ → ℝ} {du1 duc β K₁ K₂ cp : ℝ} (hβ1 : β < 1)
    (hdc : HasDerivAt u duc cp) (hd1 : HasDerivAt u du1 (1 - cp)) :
    HasDerivAt (fun x => (1 / 2 * u x + K₁) / (1 - β / 2)) (1 / 2 * duc / (1 - β / 2)) cp ∧
      HasDerivAt (fun x => (1 / 2 * u (1 - x) + K₂) / (1 - β / 2))
        (1 / 2 * (-du1) / (1 - β / 2)) cp ∧
      (1 / 2 * (-du1) / (1 - β / 2)) / (1 / 2 * duc / (1 - β / 2)) = -du1 / duc := by
  have hden : (1 - β / 2) ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := ((hdc.const_mul (1 / 2)).add (hasDerivAt_const cp K₁)).div_const (1 - β / 2)
    simpa using this
  · have h1 : HasDerivAt (fun x => u (1 - x)) (du1 * (-1)) cp := by
      have := HasDerivAt.comp cp hd1 (HasDerivAt.const_sub 1 (hasDerivAt_id cp))
      simpa [Function.comp_def] using this
    have := ((h1.const_mul (1 / 2)).add (hasDerivAt_const cp K₂)).div_const (1 - β / 2)
    simpa [mul_neg] using this
  · rw [div_div_div_cancel_right₀ hden]
    by_cases hd : duc = 0
    · simp [hd]
    · field_simp

/-- LS, pp. 963–964, the kink at `v̄`: for `c ∈ (½, 1)` and `u'` positive and strictly
decreasing, the right slope `−u'(1 − c)/u'(c)` is below `−1` and the left slope
`−u'(c)/u'(1 − c)` is above `−1`. -/
theorem ts_kink {du : ℝ → ℝ} (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < du x)
    (hanti : StrictAntiOn du (Set.Ioo 0 1)) {c : ℝ} (hc : 1 / 2 < c) (hc1 : c < 1) :
    -du (1 - c) / du c < -1 ∧ -1 < -du c / du (1 - c) := by
  have m1 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hc1⟩
  have m2 : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := hanti m2 m1 (by linarith)
  have p1 := hpos c m1
  have p2 := hpos _ m2
  constructor
  · rw [neg_div, neg_lt_neg_iff, one_lt_div p1]; exact h
  · rw [neg_div, neg_lt_neg_iff, div_lt_one p2]; exact h

/-- LS, footnote 11, p. 965: in Thomas and Worrall's formulation the stationary state vector has
`x₂ = u(c) − u(y) + β(v − v_aut) = 0` (type 1's participation constraint binds in state 2). -/
theorem ts_footnote_11 {u : ℝ → ℝ} {β y c v vaut : ℝ} (hpc : u c + β * v = u y + β * vaut) :
    u c - u y + β * (v - vaut) = 0 := by
  linarith

end LS.NoCommitment
