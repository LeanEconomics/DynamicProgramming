/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import LSCompleteMarkets.PathLLN
import LSCompleteMarkets.RelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Appendix B: heterogeneous beliefs (Blume–Easley survival)

Ljungqvist and Sargent (LS), Chapter 8, Appendix B, pp. 290–295.

Consumer `i` evaluates consumption with personal probabilities `πⁱ_t(sᵗ)` (8.B.1).

* (8.B.2): dividing the planner's first-order conditions `λᵢ βᵗ uᵢ'(cⁱ_t) πⁱ_t = θ_t` gives
  `(πⁱ_t/π¹_t) uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁/λᵢ` (`eq_8_B_2`). With the continuation weights
  `λᵢᵗ = (πⁱ_t/π¹_t) λᵢ`, `uᵢ'/u₁' = λ₁ᵗ/λᵢᵗ` (`ls_belief_continuation_weights`), and the
  continuation planner's first-order conditions at every later node are the original ones
  rescaled by the common factor `1/π¹_t(sᵗ)` (`ls_belief_continuation_foc`), so continuation
  allocations are continuations of the original allocation.
* §8.B.5: the Arrow–Debreu first-order conditions `βᵗ πⁱ_t uᵢ' = μᵢ q⁰_t` are the planner's with
  `λᵢ = μᵢ⁻¹` and `θ = q⁰`, and conversely (`ls_belief_AD_iff_planner`).
* (8.B.3): with i.i.d. events, `uᵢ'/u₁' = (λ₁/λᵢ) Π_{τ≤t} π¹(s_τ)/πⁱ(s_τ)
  = (λ₁/λᵢ) Π (π/πⁱ) / Π (π/π¹)` (`eq_8_B_3`), and its logarithmic form (`eq_8_B_3_log`).
* The law of large numbers `(1/t) Σ_{τ≤t} log(π/πⁱ)(s_τ) → ent(π, πⁱ)` almost surely
  (`ls_lln_loglik`), hence (8.B.4): `(1/t) log(uᵢ'(cⁱ_t)/u₁'(c¹_t)) → ent(π, πⁱ) − ent(π, π¹)`
  almost surely (`eq_8_B_4`).
* The survival result: if `ent(π, πⁱ) > ent(π, π¹)`, marginal utilities are decreasing and
  consumer 1's consumption is bounded, then almost surely `uᵢ'(cⁱ_t) → ∞` and `cⁱ_t → 0`
  (`ls_blume_easley`); if consumer 1 has strictly the smallest relative entropy and the allocation
  is feasible, consumer 1 eventually consumes the whole endowment (`ls_best_beliefs_consumes_all`).
* An instance: with logarithmic utility the allocation `cⁱ_t = Y_t λᵢπⁱ_t / Σⱼ λⱼπʲ_t` satisfies
  (8.B.2) and feasibility (`ls_logAlloc_foc`, `ls_logAlloc_feasible`), so a consumer with wrong
  beliefs facing a consumer with correct beliefs vanishes almost surely
  (`ls_logAlloc_wrong_beliefs_vanish`).

The book writes `cⁱ_t(sᵗ) → 0`; we prove it along almost every path of the i.i.d. product
measure, which is the meaning of the text's appeal to the law of large numbers.
-/

namespace LS.CompleteMarkets

open MeasureTheory Filter Topology Finset Real

/-- LS, Appendix B.1, p. 293: under i.i.d. personal beliefs `p`, the probability of the history
`sᵗ = (s₀, …, s_t)` is `Π_{τ=0}^t p(s_τ)`. -/
noncomputable def ls_histProb {S : Type*} (p : S → ℝ) (t : ℕ) (ω : ℕ → S) : ℝ :=
  ∏ τ ∈ range (t + 1), p (ω τ)

theorem ls_histProb_pos {S : Type*} {p : S → ℝ} (hp : ∀ s, 0 < p s) (t : ℕ) (ω : ℕ → S) :
    0 < ls_histProb p t ω :=
  prod_pos fun τ _ ↦ hp (ω τ)

/-- The log of a ratio of i.i.d. history probabilities is a sum of log-likelihood ratios. -/
theorem ls_log_histProb_ratio {S : Type*} {p q : S → ℝ} (hp : ∀ s, 0 < p s)
    (hq : ∀ s, 0 < q s) (t : ℕ) (ω : ℕ → S) :
    log (ls_histProb p t ω / ls_histProb q t ω) =
      ∑ τ ∈ range (t + 1), log (p (ω τ) / q (ω τ)) := by
  rw [ls_histProb, ls_histProb, ← prod_div_distrib, log_prod]
  exact fun τ _ ↦ (div_pos (hp _) (hq _)).ne'

/-- LS, (8.B.2), p. 291: the planner's first-order conditions `λᵢ βᵗ uᵢ'(cⁱ_t) πⁱ_t = θ_t` and
`λ₁ βᵗ u₁'(c¹_t) π¹_t = θ_t` give `(πⁱ_t/π¹_t)(uᵢ'(cⁱ_t)/u₁'(c¹_t)) = λ₁/λᵢ`. -/
theorem eq_8_B_2 {lami lam1 bt pi p1 di d1 θ : ℝ} (hlami : 0 < lami) (hbt : 0 < bt)
    (hp1 : 0 < p1) (hd1 : 0 < d1) (hi : lami * bt * di * pi = θ)
    (h1 : lam1 * bt * d1 * p1 = θ) : (pi / p1) * (di / d1) = lam1 / lami := by
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hp1.ne' hd1.ne') hlami.ne']
  have : lami * bt * di * pi = lam1 * bt * d1 * p1 := by rw [hi, h1]
  have h := mul_left_cancel₀ hbt.ne' (by linarith : bt * (pi * di * lami) = bt * (lam1 * (p1 * d1)))
  linarith

/-- LS, p. 291–292: with continuation Pareto weights `λᵢᵗ = (πⁱ_t/π¹_t) λᵢ` (and `λ₁ᵗ = λ₁`),
the first-order conditions (8.B.2) read `uᵢ'(cⁱ_t)/u₁'(c¹_t) = λ₁ᵗ/λᵢᵗ`. -/
theorem ls_belief_continuation_weights {lami lam1 pi p1 di d1 : ℝ} (hlami : 0 < lami)
    (hpi : 0 < pi) (hp1 : 0 < p1) (h : (pi / p1) * (di / d1) = lam1 / lami) :
    di / d1 = lam1 / (pi / p1 * lami) := by
  have hr : 0 < pi / p1 := div_pos hpi hp1
  rw [eq_div_iff (mul_pos hr hlami).ne', ← mul_assoc, mul_comm (di / d1), h,
    div_mul_cancel₀ _ hlami.ne']

/-- LS, p. 292: the continuation planner at `sᵗ` with weights `λᵢᵗ = (πⁱ_t/π¹_t) λᵢ` and
conditional beliefs `πⁱ_τ(s^τ | sᵗ) = πⁱ_τ(s^τ)/πⁱ_t(sᵗ)` has, at every node `s^τ` after `sᵗ`,
first-order condition `λᵢᵗ β^τ uᵢ' πⁱ_τ(s^τ|sᵗ) = θ/π¹_t(sᵗ)` exactly when the original planner has
`λᵢ β^τ uᵢ' πⁱ_τ(s^τ) = θ`. Hence the continuation allocation is the continuation of the original
allocation. -/
theorem ls_belief_continuation_foc {lami bτ di piτ pit p1t θ : ℝ} (hpit : 0 < pit)
    (hp1t : 0 < p1t) :
    (pit / p1t * lami) * bτ * di * (piτ / pit) = θ / p1t ↔ lami * bτ * di * piτ = θ := by
  have e : (pit / p1t * lami) * bτ * di * (piτ / pit) = (lami * bτ * di * piτ) / p1t := by
    field_simp
  rw [e, div_left_inj' hp1t.ne']

/-- LS, §8.B.5, p. 295: with heterogeneous beliefs the Arrow–Debreu first-order conditions
`βᵗ πⁱ_t uᵢ'(cⁱ_t) = μᵢ q⁰_t` are the planner's first-order conditions
`λᵢ βᵗ uᵢ'(cⁱ_t) πⁱ_t = θ_t` with `λᵢ = μᵢ⁻¹` and `θ_t = q⁰_t`. -/
theorem ls_belief_AD_iff_planner {mu bt di pi q : ℝ} (hmu : 0 < mu) :
    bt * pi * di = mu * q ↔ mu⁻¹ * bt * di * pi = q := by
  constructor
  · intro h
    rw [show mu⁻¹ * bt * di * pi = mu⁻¹ * (bt * pi * di) by ring, h, ← mul_assoc,
      inv_mul_cancel₀ hmu.ne', one_mul]
  · intro h
    rw [← h]
    field_simp

/-- LS, (8.B.3), p. 293: with i.i.d. beliefs, (8.B.2) gives
`uᵢ'(cⁱ_t)/u₁'(c¹_t) = (λ₁/λᵢ) Π_{τ≤t} π¹(s_τ)/πⁱ(s_τ)`, and multiplying and dividing by
`π_t(sᵗ) = Π π(s_τ)`, `= (λ₁/λᵢ) Π (π/πⁱ) / Π (π/π¹)`. -/
theorem eq_8_B_3 {S : Type*} {pr p1 pi : S → ℝ} (hpr : ∀ s, 0 < pr s) (hp1 : ∀ s, 0 < p1 s)
    (hpi : ∀ s, 0 < pi s) {lam1 lami di d1 : ℝ} (t : ℕ) (ω : ℕ → S)
    (h : (ls_histProb pi t ω / ls_histProb p1 t ω) * (di / d1) = lam1 / lami) :
    di / d1 = lam1 / lami * ∏ τ ∈ range (t + 1), (p1 (ω τ) / pi (ω τ)) ∧
      di / d1 = lam1 / lami * ((∏ τ ∈ range (t + 1), (pr (ω τ) / pi (ω τ))) /
        ∏ τ ∈ range (t + 1), (pr (ω τ) / p1 (ω τ))) := by
  have hPi := ls_histProb_pos hpi t ω
  have hP1 := ls_histProb_pos hp1 t ω
  have e1 : di / d1 = lam1 / lami * (ls_histProb p1 t ω / ls_histProb pi t ω) := by
    rw [← h]; field_simp
  have e2 : ls_histProb p1 t ω / ls_histProb pi t ω =
      ∏ τ ∈ range (t + 1), (p1 (ω τ) / pi (ω τ)) := by
    rw [ls_histProb, ls_histProb, prod_div_distrib]
  have e3 : (∏ τ ∈ range (t + 1), (pr (ω τ) / pi (ω τ))) /
      ∏ τ ∈ range (t + 1), (pr (ω τ) / p1 (ω τ)) =
      ∏ τ ∈ range (t + 1), (p1 (ω τ) / pi (ω τ)) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun τ _ ↦ ?_
    have := hpr (ω τ); have := hp1 (ω τ); have := hpi (ω τ)
    field_simp
  refine ⟨by rw [e1, e2], by rw [e1, e2, e3]⟩

/-- LS, p. 293: the logarithm of (8.B.3) divided by `t`:
`(1/t) log(uᵢ'/u₁') = (1/t) log(λ₁/λᵢ) + (1/t) Σ_{τ≤t} [log(π/πⁱ)(s_τ) − log(π/π¹)(s_τ)]`. -/
theorem eq_8_B_3_log {S : Type*} {pr p1 pi : S → ℝ} (hpr : ∀ s, 0 < pr s)
    (hp1 : ∀ s, 0 < p1 s) (hpi : ∀ s, 0 < pi s) {lam1 lami di d1 : ℝ} (hlam1 : 0 < lam1)
    (hlami : 0 < lami) (t : ℕ) (ω : ℕ → S)
    (h : (ls_histProb pi t ω / ls_histProb p1 t ω) * (di / d1) = lam1 / lami) :
    (t : ℝ)⁻¹ * log (di / d1) = (t : ℝ)⁻¹ * log (lam1 / lami) +
      (t : ℝ)⁻¹ * ∑ τ ∈ range (t + 1),
        (log (pr (ω τ) / pi (ω τ)) - log (pr (ω τ) / p1 (ω τ))) := by
  have hPi := ls_histProb_pos hpi t ω
  have hP1 := ls_histProb_pos hp1 t ω
  have e1 : di / d1 = lam1 / lami * (ls_histProb p1 t ω / ls_histProb pi t ω) := by
    rw [← h]; field_simp
  rw [e1, log_mul (div_pos hlam1 hlami).ne' (div_pos hP1 hPi).ne',
    ls_log_histProb_ratio hp1 hpi, mul_add]
  congr 2
  refine sum_congr rfl fun τ _ ↦ ?_
  have := hpr (ω τ); have := hp1 (ω τ); have := hpi (ω τ)
  rw [← log_div (div_pos (hpr _) (hpi _)).ne' (div_pos (hpr _) (hp1 _)).ne']
  congr 1
  field_simp

/-- If `a_n / n → L`, then `a_{t+1} / t → L` (the book's sums over `τ = 0, …, t` divided by
`t`). -/
theorem ls_avg_succ {a : ℕ → ℝ} {L : ℝ} (h : Tendsto (fun n : ℕ ↦ a n / n) atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ a (t + 1) / t) atTop (𝓝 L) := by
  have h1 : Tendsto (fun t : ℕ ↦ a (t + 1) / ((t + 1 : ℕ) : ℝ)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr h
  have h2 : Tendsto (fun t : ℕ ↦ 1 + 1 / (t : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at h2
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have : (t : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

variable {S : Type*} [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- LS, Appendix B.1, p. 293: the log-likelihood ratios `log(π/πⁱ)(s_τ)` are i.i.d., so by the law
of large numbers `(1/t) Σ_{τ=0}^t log(π(s_τ)/πⁱ(s_τ)) → ent(π, πⁱ)` almost surely. -/
theorem ls_lln_loglik (μ : Measure S) [IsProbabilityMeasure μ] (pi : S → ℝ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ τ ∈ range (t + 1),
        log (μ.real {ω τ} / pi (ω τ))) atTop (𝓝 (ls_ent (fun s ↦ μ.real {s}) pi)) := by
  filter_upwards [ls_path_lln μ fun s ↦ log (μ.real {s} / pi s)] with ω hω
  have := ls_avg_succ hω
  refine this.congr fun t ↦ ?_
  rw [div_eq_inv_mul]

/-- LS, (8.B.4), p. 293: if the planner's first-order conditions (8.B.2) hold at every history,
then almost surely `(1/t) log(uᵢ'(cⁱ_t)/u₁'(c¹_t)) → ent(π, πⁱ) − ent(π, π¹)`. Here `pi`, `p1` are
the personal (i.i.d.) beliefs of consumers `i` and `1`, `di t ω`, `d1 t ω` their marginal
utilities at the history `ω|_{0..t}`, and the true law of each `s_τ` is `μ`. -/
theorem eq_8_B_4 (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∀ s, 0 < μ.real {s})
    {p1 pi : S → ℝ} (hp1 : ∀ s, 0 < p1 s) (hpi : ∀ s, 0 < pi s) {lam1 lami : ℝ}
    (hlam1 : 0 < lam1) (hlami : 0 < lami) (di d1 : ℕ → (ℕ → S) → ℝ)
    (hfoc : ∀ t ω, (ls_histProb pi t ω / ls_histProb p1 t ω) * (di t ω / d1 t ω) =
      lam1 / lami) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * log (di t ω / d1 t ω)) atTop
        (𝓝 (ls_ent (fun s ↦ μ.real {s}) pi - ls_ent (fun s ↦ μ.real {s}) p1)) := by
  filter_upwards [ls_lln_loglik μ pi, ls_lln_loglik μ p1] with ω hi h1
  have h0 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * log (lam1 / lami)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using this.mul_const (log (lam1 / lami))
  have hsum := h0.add (hi.sub h1)
  rw [zero_add] at hsum
  refine hsum.congr fun t ↦ ?_
  rw [eq_8_B_3_log hμ hp1 hpi hlam1 hlami t ω (hfoc t ω), sum_sub_distrib, mul_sub]

/-- LS, Appendix B.1, pp. 293–294 (the Blume–Easley example). Consumers `ι`, consumer `1 = i₀`;
beliefs `bel i` are i.i.d. and positive; `du i` is consumer `i`'s marginal utility, positive and
decreasing on `(0, ∞)`; the allocation `c` is positive, consumer 1's consumption is bounded by
`Ȳ` (finite aggregate endowment), and the planner's first-order conditions (8.B.2) hold at every
history. If consumer `i`'s beliefs are farther from the truth than consumer 1's,
`ent(π, πⁱ) > ent(π, π¹)`, then almost surely `uᵢ'(cⁱ_t) → ∞` and `cⁱ_t → 0`. -/
theorem ls_blume_easley {ι : Type*} (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) (i₀ : ι) (bel : ι → S → ℝ) (hbel : ∀ i s, 0 < bel i s)
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (du : ι → ℝ → ℝ)
    (hdu : ∀ i c, 0 < c → 0 < du i c) (hanti : ∀ i, AntitoneOn (du i) (Set.Ioi 0))
    (c : ι → ℕ → (ℕ → S) → ℝ) (hc : ∀ i t ω, 0 < c i t ω) {Ybar : ℝ}
    (hc1 : ∀ t ω, c i₀ t ω ≤ Ybar)
    (hfoc : ∀ i t ω, (ls_histProb (bel i) t ω / ls_histProb (bel i₀) t ω) *
      (du i (c i t ω) / du i₀ (c i₀ t ω)) = lam i₀ / lam i)
    (i : ι) (hent : ls_ent (fun s ↦ μ.real {s}) (bel i₀) < ls_ent (fun s ↦ μ.real {s}) (bel i)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ du i (c i t ω)) atTop atTop ∧
        Tendsto (fun t ↦ c i t ω) atTop (𝓝 0) := by
  set f : S → ℝ := fun s ↦ log (bel i₀ s / bel i s)
  have hmean : 0 < ∑ s, μ.real {s} * f s := by
    rw [ls_ent_sub hμ (hbel i₀) (hbel i)]; linarith
  filter_upwards [ls_path_sum_atTop μ f hmean] with ω hω
  have hYbar : 0 < Ybar := (hc i₀ 0 ω).trans_le (hc1 0 ω)
  set m := du i₀ Ybar
  have hm : 0 < m := hdu i₀ Ybar hYbar
  have hlow : ∀ t, m ≤ du i₀ (c i₀ t ω) := fun t ↦
    hanti i₀ (hc i₀ t ω) (Set.mem_Ioi.mpr hYbar) (hc1 t ω)
  -- the ratio of history probabilities diverges
  have hratio : Tendsto (fun t ↦ ls_histProb (bel i₀) t ω / ls_histProb (bel i) t ω)
      atTop atTop := by
    have hs : Tendsto (fun t ↦ ∑ τ ∈ range (t + 1), f (ω τ)) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr hω
    refine (tendsto_exp_atTop.comp hs).congr fun t ↦ ?_
    simp only [Function.comp_apply, f]
    rw [← ls_log_histProb_ratio (hbel i₀) (hbel i),
      exp_log (div_pos (ls_histProb_pos (hbel i₀) t ω) (ls_histProb_pos (hbel i) t ω))]
  have hdu_eq : ∀ t, du i (c i t ω) = lam i₀ / lam i *
      (ls_histProb (bel i₀) t ω / ls_histProb (bel i) t ω) * du i₀ (c i₀ t ω) := by
    intro t
    have hPi := ls_histProb_pos (hbel i) t ω
    have hP1 := ls_histProb_pos (hbel i₀) t ω
    have hd1 := hdu i₀ _ (hc i₀ t ω)
    have h := hfoc i t ω
    rw [← h]; field_simp
  have hdiv : Tendsto (fun t ↦ du i (c i t ω)) atTop atTop := by
    have hk : 0 < lam i₀ / lam i * m := mul_pos (div_pos (hlam i₀) (hlam i)) hm
    refine tendsto_atTop_mono (fun t ↦ ?_) (hratio.atTop_mul_const hk)
    rw [hdu_eq t]
    have hr := (div_pos (ls_histProb_pos (hbel i₀) t ω) (ls_histProb_pos (hbel i) t ω)).le
    have hl := (div_pos (hlam i₀) (hlam i)).le
    nlinarith [mul_le_mul_of_nonneg_left (hlow t) (mul_nonneg hl hr)]
  refine ⟨hdiv, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv) (du i ε + 1) |> eventually_atTop.mp
  refine ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (hc i t ω)]
  by_contra hge
  push Not at hge
  have := hanti i (Set.mem_Ioi.mpr hε) (Set.mem_Ioi.mpr (hc i t ω)) hge
  linarith [hN t ht]

/-- LS, Appendix B.1, p. 293 ("the consumer whose probability specification is closest to nature's
will eventually consume the entire aggregate endowment"): with finitely many consumers, if
consumer 1 has strictly the smallest relative entropy and the allocation is feasible,
`Σᵢ cⁱ_t = Y(s_t)`, then almost surely `Y(s_t) − c¹_t → 0`. -/
theorem ls_best_beliefs_consumes_all {ι : Type*} [Fintype ι]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ∀ s, 0 < μ.real {s}) (i₀ : ι) (bel : ι → S → ℝ) (hbel : ∀ i s, 0 < bel i s)
    (lam : ι → ℝ) (hlam : ∀ i, 0 < lam i) (du : ι → ℝ → ℝ)
    (hdu : ∀ i c, 0 < c → 0 < du i c) (hanti : ∀ i, AntitoneOn (du i) (Set.Ioi 0))
    (c : ι → ℕ → (ℕ → S) → ℝ) (hc : ∀ i t ω, 0 < c i t ω) (Y : S → ℝ)
    (hfeas : ∀ t ω, ∑ i, c i t ω = Y (ω t))
    (hfoc : ∀ i t ω, (ls_histProb (bel i) t ω / ls_histProb (bel i₀) t ω) *
      (du i (c i t ω) / du i₀ (c i₀ t ω)) = lam i₀ / lam i)
    (hent : ∀ i ≠ i₀,
      ls_ent (fun s ↦ μ.real {s}) (bel i₀) < ls_ent (fun s ↦ μ.real {s}) (bel i)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ Y (ω t) - c i₀ t ω) atTop (𝓝 0) := by
  classical
  obtain ⟨Ybar, hYbar⟩ : ∃ Ybar, ∀ s, Y s ≤ Ybar :=
    ⟨∑ s, |Y s|, fun s ↦ (le_abs_self _).trans
      (single_le_sum (fun s _ ↦ abs_nonneg (Y s)) (mem_univ s))⟩
  have hc1 : ∀ t ω, c i₀ t ω ≤ Ybar := fun t ω ↦ by
    have := single_le_sum (fun i _ ↦ (hc i t ω).le) (mem_univ i₀)
    rw [hfeas t ω] at this
    exact this.trans (hYbar _)
  have hall : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      ∀ i, i ≠ i₀ → Tendsto (fun t ↦ c i t ω) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro i
    by_cases hne : i = i₀
    · exact Eventually.of_forall fun ω h ↦ absurd hne h
    filter_upwards [ls_blume_easley μ hμ i₀ bel hbel lam hlam du hdu hanti c hc hc1 hfoc i
      (hent i hne)] with ω hω
    exact fun _ ↦ hω.2
  filter_upwards [hall] with ω hω
  have hsum : Tendsto (fun t ↦ ∑ i ∈ univ.erase i₀, c i t ω) atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ.erase i₀) fun i hi ↦ hω i (mem_erase.mp hi).1
    simpa using this
  refine hsum.congr fun t ↦ ?_
  rw [← hfeas t ω, ← add_sum_erase _ _ (mem_univ i₀)]
  ring

/-- The logarithmic-utility allocation `cⁱ_t = Y(s_t) λᵢπⁱ_t / Σⱼ λⱼπʲ_t` (an instance of the
hypotheses of `ls_blume_easley`). -/
noncomputable def ls_logAlloc {ι : Type*} [Fintype ι] (lam : ι → ℝ) (bel : ι → S → ℝ)
    (Y : S → ℝ) (i : ι) (t : ℕ) (ω : ℕ → S) : ℝ :=
  Y (ω t) * (lam i * ls_histProb (bel i) t ω) / ∑ j, lam j * ls_histProb (bel j) t ω

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem ls_logAlloc_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {bel : ι → S → ℝ} (hbel : ∀ i s, 0 < bel i s) {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (i : ι)
    (t : ℕ) (ω : ℕ → S) : 0 < ls_logAlloc lam bel Y i t ω := by
  have hi := mul_pos (hlam i) (ls_histProb_pos (hbel i) t ω)
  have hsum : 0 < ∑ j, lam j * ls_histProb (bel j) t ω :=
    hi.trans_le (single_le_sum (fun j _ ↦ (mul_pos (hlam j)
      (ls_histProb_pos (hbel j) t ω)).le) (mem_univ i))
  exact div_pos (mul_pos (hY _) hi) hsum

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- The logarithmic allocation is feasible: `Σᵢ cⁱ_t = Y(s_t)`. -/
theorem ls_logAlloc_feasible {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i) {bel : ι → S → ℝ} (hbel : ∀ i s, 0 < bel i s) (Y : S → ℝ)
    (t : ℕ) (ω : ℕ → S) : ∑ i, ls_logAlloc lam bel Y i t ω = Y (ω t) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsum : 0 < ∑ j, lam j * ls_histProb (bel j) t ω :=
    (mul_pos (hlam i) (ls_histProb_pos (hbel i) t ω)).trans_le (single_le_sum
      (fun j _ ↦ (mul_pos (hlam j) (ls_histProb_pos (hbel j) t ω)).le) (mem_univ i))
  simp only [ls_logAlloc]
  rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hsum.ne', mul_one]

omit [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
/-- With logarithmic utility (`uᵢ'(c) = 1/c`), the allocation `ls_logAlloc` satisfies the
planner's first-order conditions (8.B.2) at every history. -/
theorem ls_logAlloc_foc {ι : Type*} [Fintype ι] {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {bel : ι → S → ℝ} (hbel : ∀ i s, 0 < bel i s) {Y : S → ℝ} (hY : ∀ s, 0 < Y s)
    (i₀ i : ι) (t : ℕ) (ω : ℕ → S) :
    (ls_histProb (bel i) t ω / ls_histProb (bel i₀) t ω) *
      ((ls_logAlloc lam bel Y i t ω)⁻¹ / (ls_logAlloc lam bel Y i₀ t ω)⁻¹) =
        lam i₀ / lam i := by
  have hPi := ls_histProb_pos (hbel i) t ω
  have hP1 := ls_histProb_pos (hbel i₀) t ω
  have hsum : 0 < ∑ j, lam j * ls_histProb (bel j) t ω :=
    (mul_pos (hlam i) hPi).trans_le (single_le_sum
      (fun j _ ↦ (mul_pos (hlam j) (ls_histProb_pos (hbel j) t ω)).le) (mem_univ i))
  have := hY (ω t); have := hlam i; have := hlam i₀
  simp only [ls_logAlloc]
  field_simp

/-- LS, Appendix B.1, p. 294, in the logarithmic economy: if consumer 1 holds the true beliefs
`π¹ = π` and consumer `i` holds any other beliefs `πⁱ ≠ π`, then almost surely `cⁱ_t → 0`
(relative entropy is strictly positive off the truth, footnote 17). -/
theorem ls_logAlloc_wrong_beliefs_vanish {ι : Type*} [Fintype ι] (μ : Measure S)
    [IsProbabilityMeasure μ] (hμ : ∀ s, 0 < μ.real {s}) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {bel : ι → S → ℝ} (hbel : ∀ i s, 0 < bel i s) (hbel1 : ∀ i, ∑ s, bel i s = 1)
    {Y : S → ℝ} (hY : ∀ s, 0 < Y s) (i₀ : ι) (htrue : bel i₀ = fun s ↦ μ.real {s})
    (i : ι) (hwrong : bel i ≠ fun s ↦ μ.real {s}) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ),
      Tendsto (fun t ↦ ls_logAlloc lam bel Y i t ω) atTop (𝓝 0) := by
  have hμ1 : ∑ s, μ.real {s} = 1 := by
    rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun s _ ↦ measurableSet_singleton s)]
    simp [Set.iUnion_of_singleton]
  have hent : ls_ent (fun s ↦ μ.real {s}) (bel i₀) < ls_ent (fun s ↦ μ.real {s}) (bel i) := by
    rw [htrue, ls_ent_self hμ]
    exact ls_ent_pos hμ (hbel i) hμ1 (hbel1 i) hwrong
  obtain ⟨Ybar, hYbar⟩ : ∃ Ybar, ∀ s, Y s ≤ Ybar :=
    ⟨∑ s, |Y s|, fun s ↦ (le_abs_self _).trans
      (single_le_sum (fun s _ ↦ abs_nonneg (Y s)) (mem_univ s))⟩
  have hc1 : ∀ t ω, ls_logAlloc lam bel Y i₀ t ω ≤ Ybar := by
    intro t ω
    have : Nonempty ι := ⟨i₀⟩
    have h := single_le_sum (fun j _ ↦ (ls_logAlloc_pos hlam hbel hY j t ω).le) (mem_univ i₀)
    rw [ls_logAlloc_feasible hlam hbel Y t ω] at h
    exact h.trans (hYbar _)
  have hanti : ∀ j : ι, AntitoneOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi 0) := fun _ x hx y hy hxy ↦
    inv_anti₀ hx hxy
  filter_upwards [ls_blume_easley μ hμ i₀ bel hbel lam hlam (fun _ x ↦ x⁻¹)
    (fun _ x hx ↦ inv_pos.mpr hx) hanti (ls_logAlloc lam bel Y)
    (ls_logAlloc_pos hlam hbel hY) hc1 (ls_logAlloc_foc hlam hbel hY i₀) i hent] with ω hω
  exact hω.2

end LS.CompleteMarkets
