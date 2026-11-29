/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.Pareto
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Appendix A: heterogeneous discounting

Ljungqvist and Sargent (LS), Chapter 8, Appendix A, pp. 289–290.

Consumer `i` discounts at `βᵢ`, `1 > β₁ ≥ β₂ ≥ ⋯ ≥ β_I > 0`. The planner's first-order conditions
at a node `sᵗ` of positive probability are `λᵢ βᵢᵗ uᵢ'(cⁱ_t) π_t = θ_t`.

* (8.A.1): `(βᵢ/β₁)ᵗ uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁/λᵢ` (`eq_8_A_1`); with the continuation weights
  `λᵢᵗ = (βᵢ/β₁)ᵗ λᵢ` and `λ₁ᵗ = λ₁`, `uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁ᵗ/λᵢᵗ` (`ls_continuation_weights`).
* `λᵢᵗ → 0` when `βᵢ < β₁` (`ls_weight_tendsto_zero`).
* Efficient immiserization: along any sequence of nodes with bounded aggregate endowment, a less
  patient consumer's consumption tends to zero (`ls_impatient_consumption_tendsto_zero`), and if
  consumer 1 is strictly the most patient it eventually consumes everything
  (`ls_most_patient_consumes_all`).
-/

namespace LS.CompleteMarkets

open Filter Topology

/-- LS, (8.A.1), p. 289: dividing the first-order conditions `λᵢ βᵢᵗ uᵢ'(cⁱ_t) π_t = θ_t` and
`λ₁ β₁ᵗ u₁'(c¹_t) π_t = θ_t` gives `(βᵢ/β₁)ᵗ uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁/λᵢ`. -/
theorem eq_8_A_1 {βi β1 lami lam1 di d1 p θ : ℝ} {t : ℕ} (hβ1 : 0 < β1) (hlami : 0 < lami)
    (hd1 : 0 < d1) (hp : 0 < p) (hi : lami * βi ^ t * di * p = θ)
    (h1 : lam1 * β1 ^ t * d1 * p = θ) : (βi / β1) ^ t * (di / d1) = lam1 / lami := by
  have hb := (pow_pos hβ1 t).ne'
  rw [div_pow, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hb hd1.ne') hlami.ne']
  have : lami * βi ^ t * di * p = lam1 * β1 ^ t * d1 * p := by rw [hi, h1]
  have := mul_right_cancel₀ hp.ne' this
  linarith

/-- LS, Appendix A, p. 289: with the continuation Pareto weights `λᵢᵗ = (βᵢ/β₁)ᵗ λᵢ` (and
`λ₁ᵗ = λ₁`), (8.A.1) reads `uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁ᵗ/λᵢᵗ`: the ratios of marginal utilities are
those of a remainder Pareto problem with weights `λᵗ`. -/
theorem ls_continuation_weights {βi β1 lami lam1 di d1 : ℝ} {t : ℕ} (hβi : 0 < βi)
    (hβ1 : 0 < β1) (hd1 : 0 < d1)
    (h : (βi / β1) ^ t * (di / d1) = lam1 / lami) :
    di / d1 = lam1 / ((βi / β1) ^ t * lami) := by
  have hq : (βi / β1) ^ t ≠ 0 := (pow_pos (div_pos hβi hβ1) t).ne'
  rw [div_mul_eq_div_div_swap, ← h]
  field_simp

/-- LS, p. 290 ("For a consumer `i` with `βᵢ < β₁`, `λᵢᵗ` converges to zero"). -/
theorem ls_weight_tendsto_zero {βi β1 lami : ℝ} (hβi : 0 < βi) (hlt : βi < β1) :
    Tendsto (fun t : ℕ => (βi / β1) ^ t * lami) atTop (𝓝 0) := by
  have hβ1 : 0 < β1 := hβi.trans hlt
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hβi hβ1).le
    ((div_lt_one hβ1).mpr hlt)
  simpa using h.mul_const lami

/-- LS, Appendix A, p. 289 ("less patient consumers choose to consume almost nothing as time
approaches infinity"): along a sequence of nodes where (8.A.1) holds, consumer 1's consumption is
positive and bounded by `Ȳ`, and `βᵢ < β₁`, consumer `i`'s consumption tends to zero. -/
theorem ls_impatient_consumption_tendsto_zero {ui u1 : ℝ → ℝ} (hui : ls_Assumption ui)
    (hu1 : ls_Assumption u1) {βi β1 lami lam1 Ybar : ℝ} (hβi : 0 < βi) (hlt : βi < β1)
    (hlami : 0 < lami) (hlam1 : 0 < lam1) {ci c1 : ℕ → ℝ} (hci : ∀ t, 0 < ci t)
    (hc1 : ∀ t, 0 < c1 t) (hc1Y : ∀ t, c1 t ≤ Ybar)
    (hfoc : ∀ t, (βi / β1) ^ t * (deriv ui (ci t) / deriv u1 (c1 t)) = lam1 / lami) :
    Tendsto ci atTop (𝓝 0) := by
  have hβ1 : 0 < β1 := hβi.trans hlt
  have hY : 0 < Ybar := (hc1 0).trans_le (hc1Y 0)
  have hm : 0 < deriv u1 Ybar := ls_deriv_pos hu1 hY
  -- marginal utility of consumer `i` is at least `λ₁/λᵢ (β₁/βᵢ)ᵗ u₁'(Ȳ)`
  have hlow : ∀ t, lam1 / lami * deriv u1 Ybar ≤ (βi / β1) ^ t * deriv ui (ci t) := by
    intro t
    have hd1 := ls_deriv_pos hu1 (hc1 t)
    have hmono : deriv u1 Ybar ≤ deriv u1 (c1 t) := by
      rcases (hc1Y t).lt_or_eq with h | h
      · exact ((ls_strictAntiOn_deriv hu1) (Set.mem_Ioi.mpr (hc1 t)) (Set.mem_Ioi.mpr hY)
          h).le
      · rw [h]
    have e := hfoc t
    rw [mul_div_assoc', div_eq_iff hd1.ne'] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hmono (div_pos hlam1 hlami).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hk : 0 < lam1 / lami * deriv u1 Ybar := mul_pos (div_pos hlam1 hlami) hm
  have hdε := ls_deriv_pos hui hε
  have hlim := ls_weight_tendsto_zero (lami := 1) hβi hlt
  simp only [mul_one] at hlim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (lam1 / lami * deriv u1 Ybar /
    (|deriv ui ε| + 1)) (by positivity)
  refine ⟨N, fun t ht => ?_⟩
  have hpow := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos (div_pos hβi hβ1) t)] at hpow
  rw [Real.dist_eq, sub_zero, abs_of_pos (hci t)]
  by_contra hge
  push Not at hge
  have hdle : deriv ui (ci t) ≤ deriv ui ε := by
    rcases hge.lt_or_eq with h | h
    · exact ((ls_strictAntiOn_deriv hui) (Set.mem_Ioi.mpr hε) (Set.mem_Ioi.mpr (hci t)) h).le
    · rw [h]
  have hp := pow_pos (div_pos hβi hβ1) t
  have h1 : (βi / β1) ^ t * deriv ui (ci t) ≤ (βi / β1) ^ t * (|deriv ui ε| + 1) :=
    mul_le_mul_of_nonneg_left (hdle.trans ((le_abs_self _).trans (by linarith))) hp.le
  have h2 : (βi / β1) ^ t * (|deriv ui ε| + 1) < lam1 / lami * deriv u1 Ybar := by
    rwa [lt_div_iff₀ (by positivity)] at hpow
  linarith [hlow t]

/-- LS, p. 290 ("The most patient type of consumer eventually consumes everything"): if
consumer 1 is strictly more patient than every other consumer and the aggregate endowment `Y_t`
is bounded by `Ȳ`, then along a sequence of nodes where (8.A.1) holds the other consumers'
consumption tends to zero and `c¹_t − Y_t → 0`. -/
theorem ls_most_patient_consumes_all {ι : Type*} [Fintype ι] {u : ι → ℝ → ℝ}
    (hu : ∀ i, ls_Assumption (u i)) {β lam : ι → ℝ} (i₁ : ι) (hβ : ∀ i, 0 < β i)
    (hlt : ∀ i, i ≠ i₁ → β i < β i₁) (hlam : ∀ i, 0 < lam i) {c : ι → ℕ → ℝ} {Y : ℕ → ℝ}
    {Ybar : ℝ} (hc : ∀ i t, 0 < c i t) (hY : ∀ t, Y t ≤ Ybar)
    (hfeas : ∀ t, ∑ i, c i t = Y t)
    (hfoc : ∀ i t, (β i / β i₁) ^ t * (deriv (u i) (c i t) / deriv (u i₁) (c i₁ t)) =
      lam i₁ / lam i) :
    (∀ i, i ≠ i₁ → Tendsto (c i) atTop (𝓝 0)) ∧
      Tendsto (fun t => c i₁ t - Y t) atTop (𝓝 0) := by
  classical
  have hc1Y : ∀ t, c i₁ t ≤ Ybar := fun t => by
    have : c i₁ t ≤ ∑ i, c i t :=
      Finset.single_le_sum (f := fun i => c i t) (fun i _ => (hc i t).le) (Finset.mem_univ i₁)
    linarith [hY t, hfeas t]
  have hothers : ∀ i, i ≠ i₁ → Tendsto (c i) atTop (𝓝 0) := fun i hi =>
    ls_impatient_consumption_tendsto_zero (hu i) (hu i₁) (hβ i) (hlt i hi) (hlam i) (hlam i₁)
      (hc i) (hc i₁) hc1Y (hfoc i)
  refine ⟨hothers, ?_⟩
  have hsum : Tendsto (fun t => ∑ i ∈ Finset.univ.erase i₁, c i t) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ.erase i₁) fun i hi =>
      hothers i (Finset.ne_of_mem_erase hi)
    simpa using this
  have e : ∀ t, c i₁ t - Y t = -∑ i ∈ Finset.univ.erase i₁, c i t := by
    intro t
    rw [← hfeas t, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
    ring
  simp only [e]
  simpa using hsum.neg

end LS.CompleteMarkets
