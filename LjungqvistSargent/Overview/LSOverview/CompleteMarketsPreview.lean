/-
Copyright (c) 2026 Robert Kirkby. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Kirkby
-/
import CompleteMarkets.BPAssetPricing

/-!
# Complete markets, insurance and the distribution of wealth

Ljungqvist and Sargent (LS), §1.3.3, pp. 7–8, with footnotes 5–6. The Markov state takes values
in a finite set `S` with transition probabilities `π(s'|s)`; `Q(s'|s)` is the price of one unit
of consumption next period in state `s'`. Conditional expectations at a node are Miao's
`bp_E` (Miao, Ch 13) under the conditional distribution `π(·|s)`.

* `eq_1_3_6`: the household's first-order condition for an Arrow security,
  `Q(s'|s) = β u'(c_{t+1}(s'))/u'(c_t(s)) π(s'|s)`, derived from optimality along the one-security
  perturbation (Miao's `bp_ccapm_euler`).
* `eq_1_3_6_sum`: summing (1.3.6) over `s'` gives the Euler equation (1.3.3) at equality, with
  risk-free return `R = 1/∑_{s'} Q(s'|s)` (footnote 5: `R` is known at `t`).
* `overview_fn6`: with `Q = βπ`, the risk-free price is `β` and `R = β⁻¹` (footnote 6).
* `eq_1_3_7`, `eq_1_3_7_constant`: with finitely many households whose first-order conditions
  (1.3.6) all hold, strictly decreasing positive marginal utility and no aggregate risk
  (aggregate consumption the same today and tomorrow), the prices are `Q = βπ` and every
  household's consumption is constant across time and states. `eq_1_3_7_instance`: a two-household
  instance.

**Departures.** The book has a continuum of households (`∫ c^i di`); the argument is the same with
finitely many, which is what is formalised. "It can be shown" (p. 7) is proved: if `Q/(βπ)` were
above (below) one, every household's consumption would fall (rise), contradicting constant
aggregate consumption.
-/

namespace LS.Overview

open Miao.CompleteMarkets

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- LS, (1.3.6), p. 7: if buying `ε` units of the Arrow security for state `s'` (price
`Q(s'|s)`, paying one unit in `s'`) is locally optimal at `ε = 0`, then
`Q(s'|s) u'(c_t) = β π(s'|s) u'(c_{t+1}(s'))`, and so
`Q(s'|s) = β u'(c_{t+1}(s'))/u'(c_t) π(s'|s)` when `u'(c_t) ≠ 0`. -/
theorem eq_1_3_6 (π : S → S → ℝ) (u u' : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (u' x) x) (β : ℝ)
    (Q : S → S → ℝ) (s s' : S) (c : ℝ) (c' : S → ℝ) (hc : u' c ≠ 0)
    (hmax : IsLocalMax (fun ε => u (c - Q s s' * ε) +
      β * bp_E (π s) (fun ω => u (c' ω + (if ω = s' then 1 else 0) * ε))) 0) :
    Q s s' = β * (u' (c' s') / u' c) * π s s' := by
  have h := bp_ccapm_euler (π s) u u' hu β c (Q s s') c' (fun ω => if ω = s' then 1 else 0) hmax
  have hsum : bp_E (π s) (fun ω => u' (c' ω) * (if ω = s' then 1 else 0)) =
      π s s' * u' (c' s') := by
    unfold bp_E
    simp [Finset.sum_ite_eq']
  rw [hsum] at h
  field_simp
  linarith

omit [DecidableEq S] in
/-- LS, p. 7 and footnote 5: summing (1.3.6) over `s'` gives the Euler equation (1.3.3) at
equality, `β E_t[R u'(c_{t+1})/u'(c_t)] = 1`, for the risk-free return
`R = 1/∑_{s'} Q(s'|s)`, which is known at `t`. -/
theorem eq_1_3_6_sum (π : S → S → ℝ) (u' : ℝ → ℝ) (β : ℝ) (Q : S → S → ℝ) (s : S) (c : ℝ)
    (c' : S → ℝ) (hfoc : ∀ s', Q s s' = β * (u' (c' s') / u' c) * π s s')
    (hQ : ∑ s', Q s s' ≠ 0) :
    β * bp_E (π s) (fun s' => (1 / ∑ s'', Q s s'') * (u' (c' s') / u' c)) = 1 := by
  unfold bp_E
  have : ∑ s', Q s s' = β * ∑ s', π s s' * (u' (c' s') / u' c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by rw [hfoc s']; ring
  have h2 : β * ∑ x, π s x * ((1 / ∑ s'', Q s s'') * (u' (c' x) / u' c)) =
      (1 / ∑ s'', Q s s'') * (β * ∑ s', π s s' * (u' (c' s') / u' c)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, ← this]
  field_simp

omit [DecidableEq S] in
/-- LS, footnote 6, p. 8: with `Q(s'|s) = βπ(s'|s)` the price of a risk-free claim is
`∑_{s'} Q(s'|s) = β`, so the risk-free gross return is `R = β⁻¹`. -/
theorem overview_fn6 (π : S → S → ℝ) (hπ : ∀ s, ∑ s', π s s' = 1) (β : ℝ) (Q : S → S → ℝ)
    (hQ : ∀ s s', Q s s' = β * π s s') (s : S) :
    ∑ s', Q s s' = β ∧ 1 / ∑ s', Q s s' = β⁻¹ := by
  have h : ∑ s', Q s s' = β := by
    simp_rw [hQ, ← Finset.mul_sum, hπ s, mul_one]
  exact ⟨h, by rw [h, one_div]⟩

/-- LS, (1.3.7), p. 7, and p. 8: with finitely many households, each satisfying (1.3.6) in
state `s'`, `β, π(s'|s) > 0`, a common marginal utility `u'` that is positive and strictly
decreasing on `(0, ∞)`, positive consumptions and no aggregate risk
(`∑_i c^i_{t+1}(s') = ∑_i c^i_t(s)`), the price is `Q(s'|s) = βπ(s'|s)` and
`c^i_{t+1}(s') = c^i_t(s)` for every household. -/
theorem eq_1_3_7 {ι : Type*} [Fintype ι] [Nonempty ι] (u' : ℝ → ℝ)
    (hanti : StrictAntiOn u' (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < u' x) (β q p : ℝ)
    (hβ : 0 < β) (hp : 0 < p) (c c' : ι → ℝ) (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i)
    (hfoc : ∀ i, q = β * (u' (c' i) / u' (c i)) * p) (hagg : ∑ i, c' i = ∑ i, c i) :
    q = β * p ∧ ∀ i, c' i = c i := by
  set L := q / (β * p) with hLdef
  have hbp : 0 < β * p := mul_pos hβ hp
  have hratio : ∀ i, u' (c' i) = L * u' (c i) := by
    intro i
    have h1 := (hpos _ (hc i)).ne'
    rw [hLdef, hfoc i]
    field_simp
  rcases lt_trichotomy L 1 with hL | hL | hL
  · exfalso
    have hlt : ∀ i, c i < c' i := by
      intro i
      by_contra hge
      push Not at hge
      have h1 := hanti.antitoneOn (hc' i) (hc i) hge
      have h2 := hpos _ (hc i)
      rw [hratio i] at h1
      nlinarith
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    linarith
  · have hq : q = β * p := by
      rw [hLdef, div_eq_one_iff_eq hbp.ne'] at hL
      exact hL
    refine ⟨hq, fun i => ?_⟩
    have h1 := hratio i
    rw [hL, one_mul] at h1
    exact hanti.injOn (hc' i) (hc i) h1
  · exfalso
    have hlt : ∀ i, c' i < c i := by
      intro i
      by_contra hge
      push Not at hge
      have h1 := hanti.antitoneOn (hc i) (hc' i) hge
      have h2 := hpos _ (hc i)
      rw [hratio i] at h1
      nlinarith
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
    linarith

omit [Fintype S] [DecidableEq S] in
/-- LS, p. 8: with no aggregate risk and the first-order conditions (1.3.6) in every successor
state, `Q(s'|s) = βπ(s'|s)` for all `s'` and every household's consumption is the same in every
successor state as today: all idiosyncratic risk is insured away. -/
theorem eq_1_3_7_constant {ι : Type*} [Fintype ι] [Nonempty ι] (π : S → S → ℝ) (u' : ℝ → ℝ)
    (hanti : StrictAntiOn u' (Set.Ioi 0)) (hpos : ∀ x, 0 < x → 0 < u' x) (β : ℝ) (hβ : 0 < β)
    (Q : S → S → ℝ) (s : S) (hπ : ∀ s', 0 < π s s') (c : ι → ℝ) (c' : ι → S → ℝ)
    (hc : ∀ i, 0 < c i) (hc' : ∀ i s', 0 < c' i s')
    (hfoc : ∀ i s', Q s s' = β * (u' (c' i s') / u' (c i)) * π s s')
    (hagg : ∀ s', ∑ i, c' i s' = ∑ i, c i) :
    (∀ s', Q s s' = β * π s s') ∧ ∀ i s', c' i s' = c i :=
  ⟨fun s' => (eq_1_3_7 u' hanti hpos β (Q s s') (π s s') hβ (hπ s') c (fun i => c' i s') hc
      (fun i => hc' i s') (fun i => hfoc i s') (hagg s')).1,
    fun i s' => (eq_1_3_7 u' hanti hpos β (Q s s') (π s s') hβ (hπ s') c (fun j => c' j s') hc
      (fun j => hc' j s') (fun j => hfoc j s') (hagg s')).2 i⟩

/-- LS, (1.3.7), p. 7, an instance of the hypotheses: two households with `u'(x) = 1/x` (log
utility) consuming `1` and `2` in both periods, `β = 1/2`, `π = 1/2` and `Q = βπ = 1/4`. -/
theorem eq_1_3_7_instance :
    StrictAntiOn (fun x : ℝ => 1 / x) (Set.Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 < 1 / x) ∧
      ∀ i : Fin 2, (1 / 4 : ℝ) = 1 / 2 * ((1 / ((i : ℝ) + 1)) / (1 / ((i : ℝ) + 1))) * (1 / 2) := by
  refine ⟨fun x hx y hy hxy => ?_, fun x hx => by positivity, fun i => ?_⟩
  · simp only [one_div]
    exact inv_strictAntiOn hx hy hxy
  · have : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    norm_num

end LS.Overview
