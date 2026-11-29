/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# §18.12: exchange rate indeterminacy (Kareken–Wallace)

Ljungqvist and Sargent (LS), §18.12, pp. 813–814. Two Bewley economies share one good; residents
hold either currency; `p_{1,t} = e_t p_{2,t}`; country `i` finances `G_i` by printing money, and
`ā_i` denotes real balances of currency `i`.

* `xr_equal_returns`: equal rates of return `p_{i,t−1}/p_{i,t}` force `e_t = e_{t−1}`.
* `eq_18_12_1`: summing the stationary budgets (18.12.1)–(18.12.2) gives
  `ā₁ + ā₂ = (G₁ + G₂)/(−r)`.
* `eq_18_12_3`, `xr_summed`: the time-0 budgets (18.12.3) summed with `p_{1,0} = ep_{2,0}` give
  `(ā₁ + ā₂) − (G₁ + G₂) = (M_{1,0} + eM_{2,0})/p_{1,0}`, and this single equation has a solution
  `p_{1,0}` for every `e > 0` (`xr_summed_indeterminate`).

**Correction.** The book's inference from the summed equation is invalid as printed: with each
country's real balances stationary, (18.12.1) alone gives `ā₁ = G₁/(−r)` and (18.12.2) gives
`ā₂ = G₂/(−r)`, and then each (18.12.3) pins its own `p_{i,0}`, so `e = p_{1,0}/p_{2,0}` is
**determined** (`xr_determinate`; counterexample to "a solution for any `e`":
`xr_book_claim_false`). The indeterminacy does hold for the world economy, whose households
care only about total real balances: the composition `ā_{1,t} = G₁/(−r) + k(1 + r)^t`,
`ā_{2,t} = G₂/(−r) − k(1 + r)^t` satisfies both governments' budgets at every date with constant
world balances `(G₁ + G₂)/(−r)`, and as `k` varies the exchange rate takes every value in
`(0, ∞)` (`xr_indeterminate`). With zero deficits and `r = 0` the stationary construction itself
works for every `e` (`xr_indeterminate_zero_deficit`).
-/

namespace LS.IncompleteMarkets

/-- LS, p. 813: equality of rates of return `p_{1,t−1}/p_{1,t} = p_{2,t−1}/p_{2,t}` with
`p_{1,s} = e_s p_{2,s}` implies `e_t = e_{t−1}`. -/
theorem xr_equal_returns {p1 p1' p2 p2' e e' : ℝ} (hp2 : 0 < p2) (hp2' : 0 < p2')
    (he' : 0 < e') (h1 : p1 = e * p2) (h1' : p1' = e' * p2')
    (hret : p1 / p1' = p2 / p2') : e' = e := by
  rw [h1, h1'] at hret
  field_simp at hret
  linarith

/-- **LS, (18.12.1)–(18.12.2), p. 814**: the stationary budgets `ā_i = ā_i(1 + r) + G_i` summed
give `ā₁ + ā₂ = (G₁ + G₂)/(−r)` (`r ≠ 0`). -/
theorem eq_18_12_1 {a1 a2 r G1 G2 : ℝ} (hr : r ≠ 0) (h1 : a1 = a1 * (1 + r) + G1)
    (h2 : a2 = a2 * (1 + r) + G2) : a1 + a2 = (G1 + G2) / (-r) := by
  rw [eq_div_iff (neg_ne_zero.2 hr)]
  linarith

/-- **LS, (18.12.3), p. 814**: the time-0 budget `M_{i,1}/p_{i,0} = M_{i,0}/p_{i,0} + G_i` is
`ā_i = M_{i,0}/p_{i,0} + G_i` with `ā_i = M_{i,1}/p_{i,0}`. -/
theorem eq_18_12_3 {M1 M0 p G a : ℝ} (ha : a = M1 / p) (h : M1 / p = M0 / p + G) :
    a = M0 / p + G := ha.trans h

/-- LS, p. 814: adding the two (18.12.3) and using `p_{1,0} = ep_{2,0}`,
`(ā₁ + ā₂) − (G₁ + G₂) = (M_{1,0} + eM_{2,0})/p_{1,0}`. -/
theorem xr_summed {a1 a2 G1 G2 M10 M20 p10 p20 e : ℝ} (hp : 0 < p20) (he : 0 < e)
    (hpe : p10 = e * p20) (h1 : a1 = M10 / p10 + G1) (h2 : a2 = M20 / p20 + G2) :
    (a1 + a2) - (G1 + G2) = (M10 + e * M20) / p10 := by
  rw [h1, h2, hpe]
  field_simp
  ring

/-- LS, p. 814 (the book's claim about the summed equation): if `(ā₁ + ā₂) − (G₁ + G₂) > 0` and
`M_{1,0} + eM_{2,0} > 0` for all `e > 0`, then for every `e > 0` the summed equation has a
solution `p_{1,0} > 0`. -/
theorem xr_summed_indeterminate {A G M10 M20 e : ℝ} (hA : 0 < A - G) (hM10 : 0 < M10)
    (hM20 : 0 < M20) (he : 0 < e) :
    ∃ p10, 0 < p10 ∧ A - G = (M10 + e * M20) / p10 := by
  refine ⟨(M10 + e * M20) / (A - G), by positivity, ?_⟩
  have h : M10 + e * M20 ≠ 0 := by positivity
  field_simp

/-- **Correction to LS, p. 814**: with each country's real balances stationary, (18.12.1),
(18.12.2) and the two time-0 budgets (18.12.3) determine the exchange rate,
`e = p_{1,0}/p_{2,0} = (M_{1,0}/M_{2,0})·(ā₂ − G₂)/(ā₁ − G₁)` with `ā_i = G_i/(−r)`. -/
theorem xr_determinate {a1 a2 r G1 G2 M10 M20 p10 p20 : ℝ} (hr : r ≠ 0)
    (h1 : a1 = a1 * (1 + r) + G1) (h2 : a2 = a2 * (1 + r) + G2) (hp10 : 0 < p10)
    (hp20 : 0 < p20) (h01 : a1 = M10 / p10 + G1) (h02 : a2 = M20 / p20 + G2)
    (hd1 : a1 - G1 ≠ 0) (hM20 : M20 ≠ 0) :
    a1 = G1 / (-r) ∧ a2 = G2 / (-r) ∧ p10 / p20 = M10 / M20 * ((a2 - G2) / (a1 - G1)) := by
  have hnr : -r ≠ 0 := neg_ne_zero.2 hr
  refine ⟨by rw [eq_div_iff hnr]; linarith, by rw [eq_div_iff hnr]; linarith, ?_⟩
  have e1 : a1 - G1 = M10 / p10 := by linarith
  have e2 : a2 - G2 = M20 / p20 := by linarith
  rw [e1, e2]
  have hM10 : M10 ≠ 0 := by
    intro h; rw [h, zero_div] at e1; exact hd1 e1
  field_simp

/-- **Counterexample to LS, p. 814** ("if there is a solution for some `e`, there is a solution
for any other `e`") under the book's stationary budgets: with `G₁ = G₂ = 1`, `r = −1/2`,
`M_{1,0} = M_{2,0} = 1`, the system (18.12.1)–(18.12.3) has the solution `e = 1`
(`ā_i = 2`, `p_{i,0} = 1`) but no solution with `e = 2`. -/
theorem xr_book_claim_false :
    (∃ a1 a2 p10 p20 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = 1 * p20 ∧
      a1 = a1 * (1 + -1 / 2) + 1 ∧ a2 = a2 * (1 + -1 / 2) + 1 ∧
      a1 = 1 / p10 + 1 ∧ a2 = 1 / p20 + 1) ∧
    ¬ ∃ a1 a2 p10 p20 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = 2 * p20 ∧
      a1 = a1 * (1 + -1 / 2) + 1 ∧ a2 = a2 * (1 + -1 / 2) + 1 ∧
      a1 = 1 / p10 + 1 ∧ a2 = 1 / p20 + 1 := by
  refine ⟨⟨2, 2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨a1, a2, p10, p20, hp10, hp20, he, h1, h2, h01, h02⟩
  have ha1 : a1 = 2 := by linarith
  have ha2 : a2 = 2 := by linarith
  rw [ha1] at h01
  rw [ha2] at h02
  have hp1 : p10 = 1 := by
    field_simp at h01; linarith
  have hp2 : p20 = 1 := by
    field_simp at h02; linarith
  rw [hp1, hp2] at he
  norm_num at he

/-- **LS, p. 814, corrected (Kareken–Wallace indeterminacy).** Let `G₁, G₂ > 0`, `−1 < r < 0`
and `M_{1,0}, M_{2,0} > 0`. For every `e > 0` there is a composition
`ā_{1,t} = G₁/(−r) + k(1 + r)^t`, `ā_{2,t} = G₂/(−r) − k(1 + r)^t` of world real balances and
initial prices `p_{1,0} = ep_{2,0} > 0` such that both governments' budgets hold at every date,
`ā_{i,t+1} = ā_{i,t}(1 + r) + G_i`, world balances are constant `(G₁ + G₂)/(−r)`, the time-0
budgets `ā_{i,0} = M_{i,0}/p_{i,0} + G_i` hold, and real balances stay positive. -/
theorem xr_indeterminate {G1 G2 r M10 M20 e : ℝ} (hG1 : 0 < G1) (hG2 : 0 < G2)
    (hr1 : -1 < r) (hr0 : r < 0) (hM10 : 0 < M10) (hM20 : 0 < M20) (he : 0 < e) :
    ∃ (k p10 p20 : ℝ), 0 < p10 ∧ 0 < p20 ∧ p10 = e * p20 ∧
      (∀ t : ℕ, G1 / (-r) + k * (1 + r) ^ (t + 1) =
        (G1 / (-r) + k * (1 + r) ^ t) * (1 + r) + G1) ∧
      (∀ t : ℕ, G2 / (-r) - k * (1 + r) ^ (t + 1) =
        (G2 / (-r) - k * (1 + r) ^ t) * (1 + r) + G2) ∧
      (∀ t : ℕ, (G1 / (-r) + k * (1 + r) ^ t) + (G2 / (-r) - k * (1 + r) ^ t) =
        (G1 + G2) / (-r)) ∧
      G1 / (-r) + k = M10 / p10 + G1 ∧ G2 / (-r) - k = M20 / p20 + G2 ∧
      (∀ t : ℕ, 0 < G1 / (-r) + k * (1 + r) ^ t ∧ 0 < G2 / (-r) - k * (1 + r) ^ t) := by
  have hnr : 0 < -r := by linarith
  have h1r : 0 < 1 + r := by linarith
  have hrne : r ≠ 0 := hr0.ne
  set c1 := G1 * (1 + r) / (-r) with hc1
  set c2 := G2 * (1 + r) / (-r) with hc2
  have hc1p : 0 < c1 := by positivity
  have hc2p : 0 < c2 := by positivity
  set q := e * M20 / M10 with hq
  have hqp : 0 < q := by positivity
  set k := (c2 - q * c1) / (1 + q) with hk
  have hA1 : G1 / (-r) + k - G1 = (c1 + c2) / (1 + q) := by
    rw [hk, hc1, hc2]; field_simp; ring
  have hA2 : G2 / (-r) - k - G2 = q * (c1 + c2) / (1 + q) := by
    rw [hk, hc1, hc2]; field_simp; ring
  have hA1p : 0 < G1 / (-r) + k - G1 := by rw [hA1]; positivity
  have hA2p : 0 < G2 / (-r) - k - G2 := by rw [hA2]; positivity
  set p10 := M10 / (G1 / (-r) + k - G1) with hp10
  set p20 := M20 / (G2 / (-r) - k - G2) with hp20
  have hp10p : 0 < p10 := by positivity
  have hp20p : 0 < p20 := by positivity
  refine ⟨k, p10, p20, hp10p, hp20p, ?_, fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_,
    fun t => ?_⟩
  · rw [hp10, hp20, hA1, hA2, hq]
    field_simp
  · rw [pow_succ]; field_simp; ring
  · rw [pow_succ]; field_simp; ring
  · field_simp; ring
  · rw [hp10]; field_simp; ring
  · rw [hp20]; field_simp; ring
  · have hx0 : 0 < (1 + r) ^ t := pow_pos h1r t
    have hx1 : (1 + r) ^ t ≤ 1 := pow_le_one₀ h1r.le (by linarith)
    have hG1r : 0 < G1 / (-r) := by positivity
    have hG2r : 0 < G2 / (-r) := by positivity
    constructor
    · rcases le_or_gt 0 k with hk0 | hk0
      · have := mul_nonneg hk0 hx0.le; linarith
      · have : k ≤ k * (1 + r) ^ t := by nlinarith
        linarith
    · rcases le_or_gt k 0 with hk0 | hk0
      · have := mul_nonpos_of_nonpos_of_nonneg hk0 hx0.le; linarith
      · have : k * (1 + r) ^ t ≤ k := by nlinarith
        linarith

/-- LS, p. 814 (zero deficits): with `G₁ = G₂ = 0` and `r = 0`, every split of world real
balances `ā > 0` is stationary, and for every `e > 0` the prices `p_{1,0} = (M_{1,0} +
eM_{2,0})/ā`, `p_{2,0} = p_{1,0}/e` and balances `ā_i = M_{i,0}/p_{i,0}` satisfy (18.12.1)–(18.12.3)
with `ā₁ + ā₂ = ā`: the exchange rate is indeterminate. -/
theorem xr_indeterminate_zero_deficit {A M10 M20 e : ℝ} (hA : 0 < A) (hM10 : 0 < M10)
    (hM20 : 0 < M20) (he : 0 < e) :
    ∃ p10 p20 a1 a2 : ℝ, 0 < p10 ∧ 0 < p20 ∧ p10 = e * p20 ∧
      a1 = a1 * (1 + 0) + 0 ∧ a2 = a2 * (1 + 0) + 0 ∧
      a1 = M10 / p10 + 0 ∧ a2 = M20 / p20 + 0 ∧ a1 + a2 = A := by
  set p10 := (M10 + e * M20) / A
  have hp10 : 0 < p10 := by positivity
  refine ⟨p10, p10 / e, M10 / p10, M20 / (p10 / e), hp10, by positivity, by field_simp,
    by ring, by ring, by ring, by ring, ?_⟩
  have hne : M10 + e * M20 ≠ 0 := by positivity
  simp only [p10]
  field_simp

end LS.IncompleteMarkets
